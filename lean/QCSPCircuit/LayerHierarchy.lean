import QCSPCircuit.SparseSearch

namespace QCSPCircuit

set_option backward.isDefEq.respectTransparency false

def layerCard : (h : Nat) → (Fin h → Nat) → Nat
  | 0,_ => 1
  | h+1,p => p 0 * layerCard h (p ∘ Fin.succ)

def layerBijection : (h : Nat) → (p : Fin h → Nat) → Bijection (LayeredDom p) (Fin (layerCard h p))
  | 0,_ => ⟨fun _ => (0 : Fin 1),fun _ j => j.elim0,fun _ => funext (fun j => j.elim0),fun j => Fin.ext (by have := j.isLt; change j.val < 1 at this; omega)⟩
  | h+1,p =>
    let tail := layerBijection h (p ∘ Fin.succ)
    let pair := inputBanks (p 0) (layerCard h (p ∘ Fin.succ))
    let join (a : Fin (p 0) × Fin (layerCard h (p ∘ Fin.succ))) : LayeredDom p :=
      Fin.cases a.1 (tail.backward a.2)
    let split (x : LayeredDom p) := (x 0,tail.forward (fun j => x j.succ))
    have left (x : LayeredDom p) : join (split x) = x := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun (tail.leftInv _) i
    have right (a : Fin (p 0) × Fin (layerCard h (p ∘ Fin.succ))) : split (join a) = a :=
      by
        refine Prod.ext (x := split (join a)) (y := a) rfl ?_
        have hit : (fun j : Fin h => join a j.succ) = tail.backward a.2 := funext (fun _ => rfl)
        exact (congrArg tail.forward hit).trans (tail.rightInv _)
    ⟨pair.forward ∘ split,join ∘ pair.backward,
      fun x => (congrArg join (pair.leftInv _)).trans (left x),
      fun y => (congrArg pair.forward (right _)).trans (pair.rightInv y)⟩

theorem d232_twelve_elements : Nonempty (Bijection (LayeredDom (altPrimes 3)) (Fin 12)) :=
  ⟨layerBijection 3 _⟩

private theorem card_positive (h : Nat) (p : Fin h → Nat) (pos : ∀ i, 0 < p i) : 0 < layerCard h p := by
  induction h with
  | zero => exact Nat.zero_lt_succ 0
  | succ h ih => exact Nat.mul_pos (pos 0) (ih _ (fun i => pos i.succ))

theorem altCard_two (h : Nat) (nonempty : 0 < h) : 2 ≤ layerCard h (altPrimes h) := by
  cases h with
  | zero => contradiction
  | succ h =>
    have pos := card_positive h (altPrimes (h+1) ∘ Fin.succ) (fun i => Nat.lt_of_lt_of_le (by decide) (alt_ge_two _ _))
    exact Nat.le_trans (alt_ge_two _ 0) (Nat.le_mul_of_pos_right _ pos)

def layerTemplate (h : Nat) := W (transportAlg (layerBijection h (altPrimes h)) (DAlt h))

private def coordinateTests (I : IdentityList (DAlt h) U) :=
  I.pairs.flatMap fun (a,b) => List.ofFn fun j : Fin h =>
    let project (r : Ref I.circuit) : Gate (DAlt (h+2)) (Ref (layerExtension I.circuit)) :=
      .app (.proj (j.castAdd 2)) (fun _ => r)
    (project a,project b)

def retractList (I : IdentityList (DAlt h) U) :=
  addTests (layerExtension I.circuit) (coordinateTests I) []

private theorem project_inj (p : Fin h → Nat) (hp : ∀ j, 2 ≤ p j) (j : Fin h) (x y : LayeredDom p) :
    layerProject hp j x = layerProject hp j y ↔ x j = y j := by
  have coord z : layerProject hp j z j = z j := axisRead_entry hp _ _
  exact ⟨fun e => (coord _).symm.trans ((congrFun e j).trans (coord _)),
    fun e => congrArg (fun a => axisRead hp (axisEntry j a)) e⟩

theorem layer_list_retraction_iff (I : IdentityList (DAlt h) U) : I.Valid ↔ (retractList I).Valid := by
  let C := layerExtension I.circuit
  have row (x : U → LayeredDom (altPrimes (h+2))) :
      (∀ p ∈ (retractList I).pairs, refValue (retractList I).circuit x p.1 = refValue (retractList I).circuit x p.2) ↔
      ∀ p ∈ I.pairs, refValue I.circuit (truncateLayers ∘ x) p.1 = refValue I.circuit (truncateLayers ∘ x) p.2 := by
    apply (addTests_spec C (coordinateTests I) [] x).trans
    have ofFn {X : Type} (f : Fin h → X) (P : X → Prop) : (∀ x ∈ List.ofFn f, P x) ↔ ∀ j, P (f j) :=
      ⟨fun a j => a _ (List.mem_ofFn.mpr ⟨j,rfl⟩),by rintro a x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact a j⟩
    simp only [List.not_mem_nil,false_implies,implies_true,and_true,coordinateTests,List.forall_mem_flatMap,ofFn]
    apply forall_congr'
    intro pair
    apply forall_congr'
    intro _
    obtain ⟨a,b⟩ := pair
    change (∀ j : Fin h, layerProject (alt_ge_two _) (j.castAdd 2) (refValue C x a) =
      layerProject (alt_ge_two _) (j.castAdd 2) (refValue C x b)) ↔ _
    simp only [project_inj]
    change (∀ j, truncateLayers (refValue C x a) j = truncateLayers (refValue C x b) j) ↔ _
    rw [extension_ref,extension_ref]
    exact ⟨funext,congrFun⟩
  constructor
  · intro win x; exact (row x).mpr (win _)
  · intro win x
    have eq : truncateLayers ∘ (padLayers ∘ x) = x := funext (fun i => truncate_pad (x i))
    change ∀ p ∈ I.pairs, refValue I.circuit x p.1 = refValue I.circuit x p.2
    simpa only [eq] using (row (padLayers ∘ x)).mp (win _)

theorem layer_list_retraction_size (I : IdentityList (DAlt h) U) :
    (retractList I).circuit.nodes = I.circuit.nodes + 2*(I.pairs.length*h) ∧
    (retractList I).pairs.length = I.pairs.length*h := by
  have count (xs : List (Ref I.circuit × Ref I.circuit)) : (coordinateTests ⟨I.circuit,xs⟩).length = xs.length*h := by
    induction xs with
    | nil => simp [coordinateTests]
    | cons x xs ih =>
      obtain ⟨a,b⟩ := x
      simp only [coordinateTests,List.flatMap_cons,List.length_append,List.length_ofFn,List.length_cons,Nat.succ_mul] at ih ⊢
      rw [ih,Nat.add_comm]
  simpa only [retractList,List.length_nil,Nat.zero_add,count I.pairs] using
    addTests_size (layerExtension I.circuit) (coordinateTests I) []

def unlabelList (e : Bijection X Y) {A : FinAlg X} (I : IdentityList (transportAlg e A) U) : IdentityList A U :=
  ⟨unlabelCircuit e I.circuit,I.pairs⟩

theorem unlabelList_iff (e : Bijection X Y) {A : FinAlg X} (I : IdentityList (transportAlg e A) U) :
    (unlabelList e I).Valid ↔ I.Valid := by
  constructor
  · intro yes u p hp
    let v := e.backward ∘ u
    have right : e.forward ∘ v = u := funext (fun i => e.rightInv _)
    have eq := congrArg e.forward (yes v p hp)
    change e.forward (refValue (unlabelCircuit e I.circuit) v p.1) = e.forward (refValue (unlabelCircuit e I.circuit) v p.2) at eq
    change refValue I.circuit u p.1 = refValue I.circuit u p.2
    simpa only [unlabelRef,right] using eq
  · intro yes v p hp
    have eq := yes (e.forward ∘ v) p hp
    change refValue I.circuit (e.forward ∘ v) p.1 = refValue I.circuit (e.forward ∘ v) p.2 at eq
    rw [← unlabelRef,← unlabelRef] at eq
    exact (e.leftInv _).symm.trans ((congrArg e.backward eq).trans (e.leftInv _))

private def sameInputs (U : Type) : Bijection U U := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def liftLayerGame (hh : 0 < h) (φ : Sentence (layerTemplate h)) : Sentence (layerTemplate (h+2)) :=
  let I := prefixToCircuits (altCard_two h hh) φ
  let J := retractList (unlabelList (layerBijection h _) I)
  let K := relabelIdentities (layerBijection (h+2) _) (sameInputs _) J
  (circuitsToQCSP K.circuit K.pairs).toSentence

theorem layer_game_reduction_iff (hh : 0 < h) (φ : Sentence (layerTemplate h)) :
    QCSPHolds φ ↔ QCSPHolds (liftLayerGame hh φ) :=
  (prefixToCircuits_iff (altCard_two h hh) φ).trans ((unlabelList_iff _ _).symm.trans
    ((layer_list_retraction_iff _).trans ((relabelIdentities_iff _ _ _).symm.trans
      (circuitsToQCSP_game_iff (altCard_two (h+2) (by omega)) _ _))))

end QCSPCircuit
