import QCSPCircuit.LayerHierarchy

namespace QCSPCircuit

section
variable {p : Fin h → Nat} (hp : ∀ j, 2 ≤ p j)

private def noGates (A : FinAlg K) (X : Type) : Circuit A X := ⟨0,fun i => i.elim0⟩

private def layerAddGate : Gate (LayerAlg hp) (Ref (noGates (LayerAlg hp) Bool)) :=
  .app .add (fun i => .inl (i.val == 1))

private def layerNegGate : Gate (LayerAlg hp) (Ref (noGates (LayerAlg hp) Bool)) :=
  .app .neg (fun _ => .inl true)

private def finishDiff : Gate (LayerAlg hp) (Ref ((noGates (LayerAlg hp) Bool).push (layerNegGate hp))) :=
  .app .add (fun i => if i.val = 0 then .inl false else .inr (Fin.last 0))

/-- Coordinate addition uses one gate. Subtraction uses negation followed by addition. -/
def layerAbelian : AbelianBasis (LayerAlg hp) where
  zero := layerZero hp
  plus x y j := x j+y j
  minus x y j := x j-y j
  leftZero x := by
    funext j; haveI : NeZero (p j) := ⟨by have := hp j; omega⟩
    exact Fin.zero_add (x j)
  rightZero x := by
    funext j; haveI : NeZero (p j) := ⟨by have := hp j; omega⟩
    exact Fin.add_zero (x j)
  comm x y := by funext j; grind
  assoc x y z := by funext j; grind
  diffZero x y := by
    constructor
    · intro eq
      funext j
      haveI : NeZero (p j) := ⟨by have := hp j; omega⟩
      have eqj : x j-y j = 0 := congrFun eq j
      grind
    · rintro rfl
      funext j
      haveI : NeZero (p j) := ⟨by have := hp j; omega⟩
      exact Fin.sub_self
  addCircuit := (noGates (LayerAlg hp) Bool).push (layerAddGate hp)
  addOut := .inr (Fin.last 0)
  diffCircuit := ((noGates (LayerAlg hp) Bool).push (layerNegGate hp)).push (finishDiff hp)
  diffOut := .inr (Fin.last 1)
  addSpec u := push_last _ _ u
  diffSpec u := by
    apply Eq.trans (push_last _ (finishDiff hp) u)
    have neg := push_last (noGates (LayerAlg hp) Bool) (layerNegGate hp) u
    change evalCircuit ((noGates (LayerAlg hp) Bool).push (layerNegGate hp)) u (Fin.last 0) = (fun j => -(u true j)) at neg
    funext j
    change u false j + (evalCircuit ((noGates (LayerAlg hp) Bool).push (layerNegGate hp)) u (Fin.last 0)) j = u false j-u true j
    rw [neg,Fin.sub_eq_add_neg]

end

private def blockCount {A : FinAlg K} : List (Equation A) → Nat
  | [] => 0
  | q::qs => q.inputs + blockCount qs

private def blockIndex {A : FinAlg K} : (qs : List (Equation A)) → InputBlock qs → Fin (blockCount qs)
  | [],x => nomatch x
  | _::qs,.inl i => i.castAdd (blockCount qs)
  | q::qs,.inr i => (blockIndex qs i).natAdd q.inputs

private def indexBlock {A : FinAlg K} : (qs : List (Equation A)) → Fin (blockCount qs) → InputBlock qs
  | [],i => i.elim0
  | _::qs,i => Fin.addCases Sum.inl (Sum.inr ∘ indexBlock qs) i

private theorem readBlock {A : FinAlg K} (qs : List (Equation A)) (x : InputBlock qs) :
    indexBlock qs (blockIndex qs x) = x := by
  induction qs with
  | nil => exact nomatch x
  | cons q qs ih =>
    cases x with
    | inl i => exact Fin.addCases_left ..
    | inr i =>
      apply Eq.trans (Fin.addCases_right (motive := fun _ => InputBlock (q::qs)) (left := Sum.inl) (right := Sum.inr ∘ indexBlock qs) (blockIndex qs i))
      exact congrArg Sum.inr (ih i)

private def packed {A : FinAlg K} (qs : List (Equation A)) (Q : SingleIdentity A (InputBlock qs)) : Equation A :=
  let E := noGates A (Fin (blockCount qs))
  let input (x : InputBlock qs) : Ref E := .inl (blockIndex qs x)
  ⟨blockCount qs,E.splice Q.circuit input,spliceRight E Q.circuit input Q.lhs,spliceRight E Q.circuit input Q.rhs⟩

private theorem singleton_exact {A : FinAlg K} (C : Circuit A U) (x y : Ref C) :
    CEQVSingle C x y ↔ ∀ u, refValue C u x = refValue C u y :=
  ⟨fun h u => h u _ (.head _),by rintro h u p hp; obtain rfl := List.mem_singleton.mp hp; exact h u⟩

private theorem packed_exact {A : FinAlg K} (qs : List (Equation A)) (Q : SingleIdentity A (InputBlock qs)) :
    CEQVSingle Q.circuit Q.lhs Q.rhs ↔
    CEQVSingle (packed qs Q).circuit (packed qs Q).lhs (packed qs Q).rhs := by
  rw [singleton_exact,singleton_exact]
  simp only [packed,spliceRight_value]
  change (∀ u, refValue Q.circuit u Q.lhs = refValue Q.circuit u Q.rhs) ↔
    ∀ v, refValue Q.circuit (v ∘ blockIndex qs) Q.lhs = refValue Q.circuit (v ∘ blockIndex qs) Q.rhs
  refine ⟨fun yes v => yes _,fun yes u => ?_⟩
  have e : (u ∘ indexBlock qs) ∘ blockIndex qs = u := funext (fun x => congrArg u (readBlock qs x))
  simpa only [e] using yes (u ∘ indexBlock qs)

def layerGameEquation (pos : 0 < h) (φ : Sentence (layerTemplate h)) : Equation (DAlt h) :=
  let I := unlabelList (layerBijection h _) (prefixToCircuits (altCard_two h pos) φ)
  let qs := separateEquations I
  packed qs (combineAbelian (layerAbelian (alt_ge_two h)) qs)

theorem layer_game_single_equation (pos : 0 < h) (φ : Sentence (layerTemplate h)) :
    let q := layerGameEquation pos φ
    QCSPHolds φ ↔ CEQVSingle q.circuit q.lhs q.rhs := by
  let I := unlabelList (layerBijection h _) (prefixToCircuits (altCard_two h pos) φ)
  exact (prefixToCircuits_iff (altCard_two h pos) φ).trans ((unlabelList_iff _ _).symm.trans
    ((shared_abelian_single_iff (layerAbelian (alt_ge_two h)) I).trans (packed_exact _ _)))

theorem layer_game_equation_nodes (pos : 0 < h) (φ : Sentence (layerTemplate h)) :
    let I := prefixToCircuits (altCard_two h pos) φ
    (layerGameEquation pos φ).circuit.nodes ≤ 2+I.pairs.length*I.circuit.nodes+3*I.pairs.length := by
  let I := unlabelList (layerBijection h _) (prefixToCircuits (altCard_two h pos) φ)
  have bound := shared_abelian_single_size (layerAbelian (alt_ge_two h)) I
  change 0+(combineAbelian _ _).circuit.nodes ≤ 2+I.pairs.length*I.circuit.nodes+3*I.pairs.length
  rw [Nat.zero_add]
  exact bound

def layerEquationGame (q : Equation (DAlt h)) : Sentence (layerTemplate h) :=
  let I : IdentityList (DAlt h) (Fin q.inputs) := ⟨q.circuit,[(q.lhs,q.rhs)]⟩
  let J := relabelIdentities (layerBijection h _) ⟨id,id,fun _ => rfl,fun _ => rfl⟩ I
  (circuitsToQCSP J.circuit J.pairs).toSentence

theorem layer_equation_game (pos : 0 < h) (q : Equation (DAlt h)) :
    CEQVSingle q.circuit q.lhs q.rhs ↔ QCSPHolds (layerEquationGame q) := by
  let I : IdentityList (DAlt h) (Fin q.inputs) := ⟨q.circuit,[(q.lhs,q.rhs)]⟩
  let e : Bijection (Fin q.inputs) (Fin q.inputs) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  exact (relabelIdentities_iff (layerBijection h _) e I).symm.trans
    (circuitsToQCSP_game_iff (altCard_two h pos) _ _)

end QCSPCircuit
