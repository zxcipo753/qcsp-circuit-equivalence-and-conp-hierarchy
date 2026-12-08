import QCSPCircuit.LayerHierarchy

namespace QCSPCircuit

set_option backward.isDefEq.respectTransparency false

abbrev AltAxis (h : Nat) := AxisDom (altPrimes h)

def embedAxis : AltAxis h → AltAxis (h+2)
  | none => none
  | some ⟨j,v⟩ => some ⟨j.castAdd 2,v⟩

def cutAxis : AltAxis (h+2) → AltAxis h
  | none => none
  | some ⟨j,v⟩ => if b : j.val < h then some ⟨⟨j.val,b⟩,v⟩ else none

def maskAxis (n : Nat) : AltAxis h → AltAxis h
  | none => none
  | some ⟨j,v⟩ => if j.val < n then some ⟨j,v⟩ else none

theorem axis_cut_embed (x : AltAxis h) : cutAxis (embedAxis x) = x := by
  rcases x with _|⟨j,v⟩
  · rfl
  · simp [cutAxis,embedAxis,j.isLt]

private theorem embed_cut (x : AltAxis (h+2)) : embedAxis (cutAxis x) = maskAxis h x := by
  rcases x with _|⟨j,v⟩
  · rfl
  · by_cases hj : j.val < h <;> simp [maskAxis,embedAxis,cutAxis,hj]

private theorem mask_cut (x : AltAxis (h+2)) (n : Nat) :
    cutAxis (maskAxis n x) = maskAxis n (cutAxis x : AltAxis h) := by
  rcases x with _|⟨j,v⟩
  · rfl
  · by_cases a : j.val < h <;> by_cases b : j.val < n <;> simp [cutAxis,maskAxis,a,b]

private theorem cut_entry (j : Fin h) (v : Fin (altPrimes h j)) :
    cutAxis (axisEntry (p := altPrimes (h+2)) (j.castAdd 2) v) = axisEntry j v := by
  by_cases z : v.val = 0 <;> simp [axisEntry,z,cutAxis,j.isLt]

private theorem cut_read (x : AltAxis (h+2)) (i : Fin h) :
    axisRead (alt_ge_two h) (cutAxis x) i = axisRead (alt_ge_two (h+2)) x (i.castAdd 2) := by
  rcases x with _|⟨j,v⟩
  · rfl
  · by_cases hj : j.val < h
    · let k : Fin h := ⟨j.val,hj⟩
      have bound : k.castAdd 2 = j := Fin.ext rfl
      by_cases eq : k = i
      · subst i; simp [cutAxis,hj,axisRead,k,bound]
      · have ne : j ≠ i.castAdd 2 := fun he => eq (Fin.ext (congrArg (fun t : Fin (h+2) => t.val) he))
        simp [cutAxis,hj,axisRead,eq,ne,k] <;> rfl
    · have ne : j ≠ i.castAdd 2 := fun he => hj (by rw [he]; exact i.isLt)
      simp [cutAxis,hj,axisRead,ne,layerZero]

/-- Additional unary symbols are the listed initial-segment projections. -/
abbrev AxisWithCuts (h : Nat) (cuts : List Nat) : FinAlg (AltAxis h) where
  Sym := AxisOp h ⊕ Fin cuts.length
  ops := (AxisAlg (alt_ge_two h)).ops.map Sum.inl ++ (List.finRange cuts.length).map Sum.inr
  complete s := by
    cases s with
    | inl s => exact List.mem_append_left _ (List.mem_map.mpr ⟨s,(AxisAlg (alt_ge_two h)).complete s,rfl⟩)
    | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  arity
    | .inl j => (AxisAlg (alt_ge_two h)).arity j
    | .inr _ => 1
  op
    | .inl op,x => (AxisAlg (alt_ge_two h)).op op x
    | .inr q,x => maskAxis cuts[q] (x (0 : Fin 1))

variable {cuts : List Nat}

private def extendAxisGate : Gate (AxisWithCuts h cuts) X → Gate (AxisWithCuts (h+2) (h::cuts)) X
  | .const x => .const (embedAxis x)
  | .wire r => .wire r
  | .app (.inl (.add j)) f => .app (.inl (.add (j.castAdd 2))) f
  | .app (.inl (.neg j)) f => .app (.inl (.neg (j.castAdd 2))) f
  | .app (.inl (.proj j)) f => .app (.inl (.proj (j.castAdd 2))) f
  | .app (.inl (.transfer j)) f => .app (.inl (.transfer ⟨j.val,by have := j.isLt; omega⟩)) f
  | .app (.inr j) f => .app (.inr j.succ) f

private theorem extendAxis_value (g : Gate (AxisWithCuts h cuts) X) (x : X → AltAxis (h+2)) :
    cutAxis ((extendAxisGate g).eval x) = g.eval (cutAxis ∘ x) := by
  cases g with
  | wire => rfl
  | const c => exact axis_cut_embed c
  | app s f =>
    cases s with
    | inr j => exact mask_cut _ cuts[j]
    | inl s =>
      cases s with
      | add j =>
        apply (cut_entry j _).trans
        apply congrArg (axisEntry j)
        simp only [Function.comp_apply,cut_read]
      | neg j =>
        apply (cut_entry j _).trans
        apply congrArg (axisEntry j)
        simp only [Function.comp_apply,cut_read]
      | proj j =>
        apply (cut_entry j _).trans
        exact congrArg (axisEntry j) (cut_read _ _).symm
      | transfer j =>
        apply (cut_entry (lowerIndex j) _).trans
        apply congrArg (axisEntry (lowerIndex j))
        apply Fin.ext
        change (if (axisRead _ (x (f (0 : Fin 1))) ((upperIndex j).castAdd 2)).val = 0 then 0 else 1) =
          (if (axisRead _ (cutAxis (x (f (0 : Fin 1)))) (upperIndex j)).val = 0 then 0 else 1)
        rw [cut_read]

private abbrev extendAxisDAG (C : Circuit (AxisWithCuts h cuts) U) : Circuit (AxisWithCuts (h+2) (h::cuts)) U :=
  ⟨C.nodes,fun i => extendAxisGate (C.gates i)⟩

private theorem extendAxis_eval (C : Circuit (AxisWithCuts h cuts) U) (x : U → AltAxis (h+2)) (i : Fin C.nodes) :
    cutAxis (evalCircuit (extendAxisDAG C) x i) = evalCircuit C (cutAxis ∘ x) i := by
  rw [evalCircuit.eq_def (C := extendAxisDAG C),evalCircuit.eq_def (C := C)]
  apply (extendAxis_value (C.gates i) _).trans
  apply congrArg (C.gates i).eval
  funext r
  cases r with
  | inl => rfl
  | inr j => exact extendAxis_eval C x ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
termination_by i.val
decreasing_by exact j.isLt

private theorem extendAxis_ref (C : Circuit (AxisWithCuts h cuts) U) (x : U → AltAxis (h+2)) (r : Ref C) :
    cutAxis (refValue (extendAxisDAG C) x r) = refValue C (cutAxis ∘ x) r := by
  cases r with
  | inl => rfl
  | inr i => exact extendAxis_eval C x i

def retractAxisList (I : IdentityList (AxisWithCuts h cuts) U) :=
  let D := extendAxisDAG I.circuit
  let gate (r : Ref I.circuit) : Gate (AxisWithCuts (h+2) (h::cuts)) (Ref D) := .app (.inr 0) (fun _ => r)
  addTests D (I.pairs.map (Prod.map gate gate)) []

theorem axis_retraction_reduction (I : IdentityList (AxisWithCuts h cuts) U) :
    I.Valid ↔ (retractAxisList I).Valid := by
  let D := extendAxisDAG I.circuit
  let gate (r : Ref I.circuit) : Gate (AxisWithCuts (h+2) (h::cuts)) (Ref D) := .app (.inr 0) (fun _ => r)
  have row (x : U → AltAxis (h+2)) : (∀ p ∈ (retractAxisList I).pairs,
      refValue (retractAxisList I).circuit x p.1 = refValue (retractAxisList I).circuit x p.2) ↔
      ∀ p ∈ I.pairs, refValue I.circuit (cutAxis ∘ x) p.1 = refValue I.circuit (cutAxis ∘ x) p.2 := by
    apply (addTests_spec D (I.pairs.map (Prod.map gate gate)) [] x).trans
    simp only [List.not_mem_nil,false_implies,implies_true,and_true,List.forall_mem_map]
    apply forall_congr'; intro p
    apply forall_congr'; intro _
    change maskAxis h (refValue D x p.1) = maskAxis h (refValue D x p.2) ↔ _
    rw [← embed_cut,← embed_cut,extendAxis_ref,extendAxis_ref]
    exact ⟨fun e => by simpa only [axis_cut_embed] using congrArg cutAxis e,congrArg embedAxis⟩
  constructor
  · intro win x; exact (row x).mpr (win _)
  · intro win x
    have eq : cutAxis ∘ (embedAxis ∘ x) = x := funext (fun _ => axis_cut_embed _)
    change ∀ p ∈ I.pairs, refValue I.circuit x p.1 = refValue I.circuit x p.2
    simpa only [eq] using (row (embedAxis ∘ x)).mp (win _)

theorem axis_retraction_size (I : IdentityList (AxisWithCuts h cuts) U) :
    (retractAxisList I).circuit.nodes = I.circuit.nodes+2*I.pairs.length ∧
    (retractAxisList I).pairs.length = I.pairs.length := by
  let D := extendAxisDAG I.circuit
  let gate (r : Ref I.circuit) : Gate (AxisWithCuts (h+2) (h::cuts)) (Ref D) := .app (.inr 0) (fun _ => r)
  simpa only [retractAxisList,List.length_map,List.length_nil,Nat.zero_add] using
    addTests_size D (I.pairs.map (Prod.map gate gate)) []

def axisTemplate (h : Nat) (masks : List Nat) :=
  W (transportAlg (altAxisBijection h) (AxisWithCuts h masks))

private theorem enoughAxes (h : Nat) (hh : 0 < h) : 2 ≤ 1+3*h/2 := by omega

def liftAxisGame (hh : 0 < h) (φ : Sentence (axisTemplate h cuts)) : Sentence (axisTemplate (h+2) (h::cuts)) :=
  let I := prefixToCircuits (enoughAxes h hh) φ
  let J := retractAxisList (unlabelList (altAxisBijection h) I)
  let K := relabelIdentities (altAxisBijection (h+2)) ⟨id,id,fun _ => rfl,fun _ => rfl⟩ J
  (circuitsToQCSP K.circuit K.pairs).toSentence

theorem axis_game_retraction_iff (hh : 0 < h) (φ : Sentence (axisTemplate h cuts)) :
    QCSPHolds φ ↔ QCSPHolds (liftAxisGame hh φ) :=
  (prefixToCircuits_iff (enoughAxes h hh) φ).trans ((unlabelList_iff _ _).symm.trans
    ((axis_retraction_reduction _).trans ((relabelIdentities_iff _ _ _).symm.trans
      (circuitsToQCSP_game_iff (enoughAxes (h+2) (by omega)) _ _))))

end QCSPCircuit
