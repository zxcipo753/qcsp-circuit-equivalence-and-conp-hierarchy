import QCSPCircuit.LayeredAlgebra
import QCSPCircuit.PrefixCircuits

namespace QCSPCircuit

section LayerTranslation
variable {p : Fin h → Nat} (hp : ∀ j, 2 ≤ p j)

private def firstOp : Gate (AxisAlg hp) X → Gate (LayerAlg hp) X
  | .const c => .const (axisRead hp c)
  | .wire x => .wire x
  | .app (.add _) f => .app .add f
  | .app (.neg _) f => .app .neg f
  | .app (.proj j) f => .app (.proj j) f
  | .app (.transfer j) f => .app (.transfer j) f

private def secondOp (g : Gate (AxisAlg hp) X) (x : Y) : Gate (LayerAlg hp) Y := match g with
  | .app (.add j) _ | .app (.neg j) _ => .app (.proj j) (fun _ => x)
  | _ => .wire x

private theorem opValue (g : Gate (AxisAlg hp) X) (v : X → LayeredDom p) (w : Y → LayeredDom p)
    (j : Y) (eq : w j = (firstOp hp g).eval v) :
    (secondOp hp g j).eval w = liftAxisGate hp g v := by
  cases g with
  | const | wire => exact eq
  | app s f =>
    cases s <;> first | exact eq | exact congrArg (layerProject hp _) eq

private structure LiftState (p : Fin h → Nat) (hp : ∀ j, 2 ≤ p j) (m n : Nat) where
  dag : Circuit (LayerAlg hp) (Fin m)
  ref : Fin m ⊕ Fin n → Ref dag

private def projectedInputs (axes : Fin m → Fin h) : LiftState p hp m 0 where
  dag := ⟨m, fun i => .app (.proj (axes i)) (fun _ => .inl i)⟩
  ref := Sum.elim Sum.inr Fin.elim0

private def stepLift (prev : LiftState p hp m n) (g : Gate (AxisAlg hp) (Fin m ⊕ Fin n)) :
    LiftState p hp m (n+1) :=
  let first := (firstOp hp g).map prev.ref
  let D := prev.dag.push first
  let second := secondOp hp g (Sum.inr (Fin.last _) : Ref D)
  let keep := oldRef D second ∘ oldRef prev.dag first ∘ prev.ref
  ⟨D.push second,Sum.elim (keep ∘ Sum.inl) (Fin.lastCases (.inr (Fin.last _)) (keep ∘ Sum.inr))⟩

private def liftedPrefix (axes : Fin m → Fin h) (C : Circuit (AxisAlg hp) (Fin m)) :
    (n : Nat) → n ≤ C.nodes → LiftState p hp m n
  | 0,_ => projectedInputs hp axes
  | n+1,hn => stepLift hp (liftedPrefix axes C n (by omega)) (C.gates ⟨n,hn⟩)

private theorem liftedLength (axes : Fin m → Fin h) (C : Circuit (AxisAlg hp) (Fin m))
    (n) (hn : n ≤ C.nodes) : (liftedPrefix hp axes C n hn).dag.nodes = m+2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (liftedPrefix hp axes C n _).dag.nodes+1+1 = _
    rw [ih]; omega

set_option backward.isDefEq.respectTransparency false in
private theorem prefixValues (axes : Fin m → Fin h) (C : Circuit (AxisAlg hp) (Fin m)) (y : Fin m → LayeredDom p)
    (n : Nat) (hn : n ≤ C.nodes) (r : Fin m ⊕ Fin n) :
    let st := liftedPrefix hp axes C n hn
    refValue st.dag y (st.ref r) = liftedValue hp C (fun i => layerProject hp (axes i) (y i))
      (r.map id (fun j => ⟨j.val,Nat.lt_of_lt_of_le j.isLt hn⟩)) := by
  induction n with
  | zero =>
    rcases r with i|i
    · exact evalCircuit.eq_def _ _ _
    · exact i.elim0
  | succ n ih =>
    let prev := liftedPrefix hp axes C n (by omega)
    let g := C.gates ⟨n,hn⟩
    let a := (firstOp hp g).map prev.ref
    let b := secondOp hp g (Sum.inr (Fin.last _) : Ref (prev.dag.push a))
    have old (r : Fin m ⊕ Fin n) : refValue ((prev.dag.push a).push b) y
        (oldRef _ b (oldRef _ a (prev.ref r))) = refValue prev.dag y (prev.ref r) :=
      (old_value ..).trans (old_value ..)
    cases r with
    | inl i => exact (old (.inl i)).trans (ih _ _)
    | inr i =>
      induction i using Fin.lastCases with
      | cast i =>
        change refValue _ _ (Fin.lastCases _ _ i.castSucc) = _
        rw [Fin.lastCases_castSucc]
        exact (old (.inr i)).trans (ih _ _)
      | last =>
        change refValue _ _ (Fin.lastCases _ _ (Fin.last n)) = _
        rw [Fin.lastCases_last]
        change evalCircuit ((prev.dag.push a).push b) y (Fin.last _) = evalLifted hp C _ _
        rw [push_last,evalLifted.eq_def]
        have va : refValue (prev.dag.push a) y (.inr (Fin.last _)) = (firstOp hp g).eval (refValue prev.dag y ∘ prev.ref) :=
          (push_last prev.dag a y).trans (Gate.eval_map ..)
        apply (opValue hp g _ _ _ va).trans
        apply congrArg (liftAxisGate hp g)
        funext x
        cases x <;> exact ih (by omega) _

private def diffGate (xs : Fin 2 → X) : Gate (LayerAlg hp) X := .app .add xs

/-- Compute t-s using addition and negation and compare it with the chosen target. -/
def sparseEquation (C : Circuit (AxisAlg hp) (Fin m)) (t s : Ref C) (axes : Fin m → Fin h) (d : LayeredDom p) :
    SingleIdentity (LayerAlg hp) (Fin m) :=
  let st := liftedPrefix hp axes C C.nodes (Nat.le_refl _)
  let neg : Gate (LayerAlg hp) (Ref st.dag) := .app .neg (fun _ => st.ref s)
  let D := st.dag.push neg
  let add := diffGate hp (Fin.cases (oldRef _ neg (st.ref t)) (fun _ => .inr (Fin.last _)))
  let E := D.push add
  ⟨E.push (.const d),oldRef E (.const d) (.inr (Fin.last _)),.inr (Fin.last _)⟩

theorem sparseEquation_size (C : Circuit (AxisAlg hp) (Fin m)) (t s : Ref C) (axes) (d) :
    (sparseEquation hp C t s axes d).circuit.nodes = m+2*C.nodes+3 := by
  change (liftedPrefix hp axes C C.nodes _).dag.nodes+1+1+1 = _
  rw [liftedLength]

set_option backward.isDefEq.respectTransparency false in
private theorem equation_value (C : Circuit (AxisAlg hp) (Fin m)) (t s : Ref C) (axes) (d) (y : Fin m → LayeredDom p) :
    let E := sparseEquation hp C t s axes d
    refValue E.circuit y E.lhs = refValue E.circuit y E.rhs ↔
    ∀ j, liftedValue hp C (fun i => layerProject hp (axes i) (y i)) t j -
      liftedValue hp C (fun i => layerProject hp (axes i) (y i)) s j = d j := by
  let st := liftedPrefix hp axes C C.nodes (Nat.le_refl _)
  let neg : Gate (LayerAlg hp) (Ref st.dag) := .app .neg (fun _ => st.ref s)
  let D := st.dag.push neg
  let add := diffGate hp (Fin.cases (oldRef _ neg (st.ref t)) (fun _ => .inr (Fin.last _)))
  let E := D.push add
  change refValue (E.push (.const d)) y (oldRef E (.const d) (.inr (Fin.last D.nodes))) = evalCircuit (E.push (.const d)) y (Fin.last _) ↔ _
  rw [old_value,push_last]
  change evalCircuit (D.push add) y (Fin.last _) = d ↔ _
  rw [push_last]
  have val (r : Ref C) : refValue st.dag y (st.ref r) =
      liftedValue hp C (fun i => layerProject hp (axes i) (y i)) r := by
    have h := prefixValues hp axes C y C.nodes (Nat.le_refl _) r
    cases r <;> exact h
  have negv : refValue D y (.inr (Fin.last _)) = fun j => -(refValue st.dag y (st.ref s) j) := push_last ..
  change (fun j => refValue D y (oldRef _ neg (st.ref t)) j + refValue D y (.inr (Fin.last _)) j) = d ↔ _
  rw [old_value,negv,val,val]
  simp only [Fin.sub_eq_add_neg]
  exact ⟨congrFun,funext⟩

/-- The sparse-equation hypothesis from IKK, stated for shared circuits and arbitrary targets
encoded as the two outputs of an equation. Size counts inputs, gates, and a fixed delimiter. -/
def SESH_SparseWitness (power c : Nat) := ∀ (m : Nat) (C : Circuit (LayerAlg hp) (Fin m)) (r s : Ref C),
  (∃ y, refValue C y r = refValue C y s) →
  ∃ y, hamming (layerZero hp) y ≤ c*(Nat.log2 (2+m+C.nodes))^power ∧ refValue C y r = refValue C y s

theorem sparse_axis_counterexample (nonempty : 0 < h) (c power : Nat) (sesh : SESH_SparseWitness hp power c)
    (C : Circuit (AxisAlg hp) (Fin m)) (t s : Ref C) (bad : ¬CEQVSingle C t s) :
    ∃ x, hamming none x ≤ c*(Nat.log2 (5+2*m+2*C.nodes))^power ∧ refValue C x t ≠ refValue C x s := by
  classical
  have ex : ∃ x, refValue C x t ≠ refValue C x s := Classical.byContradiction (fun h =>
    bad (by intro x z hz; obtain rfl := List.mem_singleton.mp hz; exact Classical.byContradiction (fun e => h ⟨x,e⟩)))
  obtain ⟨x,badX⟩ := ex
  let axes (i : Fin m) : Fin h := (x i).elim ⟨0,nonempty⟩ Sigma.fst
  let y := axisRead hp ∘ x
  have support (i : Fin m) : layerProject hp (axes i) (y i) = y i := by
    cases e : x i with
    | none => simp [axes,y,e,layerProject,axisEntry,axisRead,layerZero]
    | some v =>
      obtain ⟨j,b⟩ := v
      have z : axisEntry j (axisRead hp (some ⟨j,b⟩) j) = some ⟨j,b⟩ := by simp [axisEntry,axisRead]
      change axisRead hp (axisEntry (axes i) (y i (axes i))) = y i
      have ax : axes i = j := by unfold axes; rw [e]; rfl
      have yy : y i = axisRead hp (some ⟨j,b⟩) := congrArg (axisRead hp) e
      rw [ax,yy,z]
  have ev (r : Ref C) : liftedValue hp C (fun i => layerProject hp (axes i) (y i)) r = axisRead hp (refValue C x r) := by
    rw [funext support]; cases r with
    | inl => rfl
    | inr j => exact evalLifted_exact hp C x j
  let d (j : Fin h) := axisRead hp (refValue C x t) j - axisRead hp (refValue C x s) j
  have nz : d ≠ layerZero hp := by
    intro e
    apply badX (axisRead_injective hp _ _ ?_)
    funext j
    haveI : NeZero (p j) := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hp j))⟩
    have eq : axisRead hp (refValue C x t) j - axisRead hp (refValue C x s) j = 0 := congrFun e j
    let a := axisRead hp (refValue C x t) j
    let b := axisRead hp (refValue C x s) j
    have zero : (a-b).val = 0 := congrArg Fin.val eq
    change a = b
    apply Fin.ext
    by_cases ab : b ≤ a
    · rw [Fin.sub_val_of_le ab] at zero
      have le : b.val ≤ a.val := ab
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (show a < b from by change a.val < b.val; change ¬ b.val ≤ a.val at ab; omega)] at zero
      have := b.isLt
      omega
  let E := sparseEquation hp C t s axes d
  obtain ⟨z,hz,he⟩ := sesh m E.circuit E.lhs E.rhs ⟨y,(equation_value hp C t s axes d y).mpr (by simp [ev,d])⟩
  have sz : 2+m+E.circuit.nodes = 5+2*m+2*C.nodes := by simp [E,sparseEquation_size]; omega
  rw [sz] at hz
  apply axis_sparse_witness_transfer hp C t s axes d nz _ ⟨z,hz,?_⟩
  intro j
  rw [(equation_value hp C t s axes d z).mp he j]
  haveI : NeZero (p j) := ⟨by have := hp j; omega⟩
  exact Fin.sub_self

end LayerTranslation

private def editRow (v : Fin m → K) (e : Option (Fin m × K)) (i : Fin m) := match e with
  | none => v i
  | some (j,a) => if i = j then a else v i

private def rowEdits (m : Nat) (values : List K) : List (Option (Fin m × K)) :=
  none :: (List.finRange m).flatMap (fun j => values.map (fun v => some (j,v)))

private theorem flat_length (xs : List X) (f : X → List Y) (h : ∀ x ∈ xs, (f x).length = n) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,h _ (.head _),
      ih (fun i hi => h _ (.tail _ hi)),Nat.add_comm]

private theorem edits_length (m : Nat) (values : List K) : (rowEdits m values).length = 1 + m*values.length := by
  simp only [rowEdits,List.length_cons,flat_length _ _ (fun _ _ => List.length_map ..),List.length_finRange,Nat.add_comm]

def sparseRows (m : Nat) (zero : K) (values : List K) : Nat → List (Fin m → K)
  | 0 => [fun _ => zero]
  | w+1 => (sparseRows m zero values w).flatMap fun x => (rowEdits m values).map (editRow x)

theorem sparseRows_count (m : Nat) (zero : K) (values : List K) (w : Nat) :
    (sparseRows m zero values w).length = (1 + m*values.length)^w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [sparseRows,flat_length _ _ (fun _ _ => List.length_map ..),ih,edits_length,Nat.pow_succ]

theorem sparseRows_complete [DecidableEq K] (values : List K) (all : ∀ x : K, x ∈ values)
    (zero : K) (v : Fin m → K) (w : Nat) (bound : hamming zero v ≤ w) : v ∈ sparseRows m zero values w := by
  let support := (List.finRange m).filter fun i => decide (v i ≠ zero)
  let part (xs : List (Fin m)) (i : Fin m) := if i ∈ xs then v i else zero
  have small (xs : List (Fin m)) : part xs ∈ sparseRows m zero values xs.length := by
    induction xs with
    | nil => simp [sparseRows,part]
    | cons j js ih =>
      apply List.mem_flatMap.mpr
      refine ⟨part js,ih,List.mem_map.mpr ⟨some (j,v j),?_,?_⟩⟩
      · exact List.Mem.tail _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨v j,all _,rfl⟩⟩)
      · funext i
        by_cases e : i = j <;> simp [editRow,part,e]
  have hit : v ∈ sparseRows m zero values support.length := by
    have e : part support = v := by funext i; by_cases hi : v i = zero <;> simp [part,support,hi]
    exact e ▸ small support
  have same : (List.ofFn id : List (Fin m)) = List.finRange m := rfl
  change ((List.ofFn id : List (Fin m)).filter _).length ≤ w at bound
  rw [same] at bound
  change support.length ≤ w at bound
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le bound
  clear bound
  induction d with
  | zero => exact hit
  | succ w ih => exact List.mem_flatMap.mpr ⟨v,ih,List.mem_map.mpr ⟨none,.head _,rfl⟩⟩

/-- An ordinary assignment to the compiled inputs certifies failure of any wildcard game.
The checker evaluates the shared gates once in their dependency order. -/
theorem wildcard_losing_certificate {A : FinAlg (Fin k)} (hk : 2 ≤ k) (φ : Sentence (W A)) :
    ¬ QCSPHolds φ ↔ ∃ x : Fin (prefixWidth φ.blocks+1) → Fin k, checkRow (prefixToCircuits hk φ) x = false := by
  let I := prefixToCircuits hk φ
  rw [prefixToCircuits_iff hk φ]
  change (¬ ∀ x, ∀ p ∈ I.pairs, refValue I.circuit x p.1 = refValue I.circuit x p.2) ↔ _
  rw [Classical.not_forall]
  apply exists_congr; intro x
  rw [← checkRow_exact]
  cases checkRow I x <;> decide

private def unlabelGate (e : Bijection X Y) {A : FinAlg X} : Gate (transportAlg e A) V → Gate A V
  | .const y => .const (e.backward y)
  | .wire r => .wire r
  | .app i f => .app i f

def unlabelCircuit (e : Bijection X Y) {A : FinAlg X} (C : Circuit (transportAlg e A) U) : Circuit A U :=
  ⟨C.nodes,fun i => unlabelGate e (C.gates i)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem unlabelValue (e : Bijection X Y) {A : FinAlg X} (C : Circuit (transportAlg e A) U)
    (u : U → X) (i : Fin C.nodes) :
    e.forward (evalCircuit (unlabelCircuit e C) u i) = evalCircuit C (e.forward ∘ u) i := by
  rw [evalCircuit.eq_def (C := unlabelCircuit e C),evalCircuit.eq_def C]
  let lhs := Sum.elim u (fun j : Fin i.val => evalCircuit (unlabelCircuit e C) u ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩)
  let rhs := Sum.elim (e.forward ∘ u) (fun j : Fin i.val => evalCircuit C (e.forward ∘ u) ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩)
  have links (j) : e.forward (lhs j) = rhs j := by
    cases j with
    | inl => rfl
    | inr j => exact unlabelValue e C u ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
  change e.forward ((unlabelGate e (C.gates i)).eval lhs) = (C.gates i).eval rhs
  cases C.gates i with
  | const y => exact e.rightInv y
  | wire x => exact links x
  | app s args =>
    apply congrArg e.forward
    apply congrArg (A.op s)
    funext i
    exact (e.leftInv _).symm.trans (congrArg e.backward (links (args i)))
termination_by i.val
decreasing_by exact j.isLt

theorem unlabelRef (e : Bijection X Y) {A : FinAlg X} (C : Circuit (transportAlg e A) U)
    (u : U → X) (r : Ref C) :
    e.forward (refValue (unlabelCircuit e C) u r) = refValue C (e.forward ∘ u) r := by
  cases r with
  | inl => rfl
  | inr j => exact unlabelValue e C u j

abbrev SixAlg := transportAlg (altAxisBijection 3) (AxisAlg (alt_ge_two 3))

def sixSearchBudget (c m nodes : Nat) := c*(Nat.log2 (5+2*m+2*nodes))^2

set_option backward.isDefEq.respectTransparency false in
theorem six_sparse_list (c : Nat) (sesh : SESH_SparseWitness (alt_ge_two 3) 2 c)
    (I : IdentityList SixAlg (Fin m)) (bad : ¬I.Valid) :
    ∃ x, hamming ((altAxisBijection 3).forward none) x ≤ sixSearchBudget c m I.circuit.nodes ∧ checkRow I x = false := by
  classical
  let e := altAxisBijection 3
  let C := unlabelCircuit e I.circuit
  have one : ∃ p ∈ I.pairs, ¬CEQVSingle C p.1 p.2 := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro u p hp
    have iden : CEQVSingle C p.1 p.2 := Classical.byContradiction (fun fail => no ⟨p,hp,fail⟩)
    let v := e.backward ∘ u
    have right : e.forward ∘ v = u := funext (fun i => e.rightInv _)
    have hit := congrArg e.forward (iden v (p.1,p.2) (.head _))
    change e.forward (refValue C v p.1) = e.forward (refValue C v p.2) at hit
    change refValue I.circuit u p.1 = refValue I.circuit u p.2
    simpa only [C,unlabelRef,right] using hit
  obtain ⟨p,hp,badp⟩ := one
  obtain ⟨x,hx,fail⟩ := sparse_axis_counterexample (alt_ge_two 3) (by decide) c 2 sesh C p.1 p.2 badp
  refine ⟨e.forward ∘ x,?_ ,?_⟩
  · have z (j) : (e.forward ∘ x) j ≠ e.forward none ↔ x j ≠ none := not_congr
      ⟨fun h => (e.leftInv _).symm.trans ((congrArg e.backward h).trans (e.leftInv _)),congrArg e.forward⟩
    have same : (fun i => decide ((e.forward ∘ x) i ≠ e.forward none)) = fun i => decide (x i ≠ none) :=
      funext fun i => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using z i)
    change ((List.ofFn id : List (Fin m)).filter (fun i => decide ((e.forward ∘ x) i ≠ e.forward none))).length ≤ _
    rw [same]
    exact hx
  · apply Bool.eq_false_iff.mpr
    intro yes
    have eq := (checkRow_exact ..).mp yes p hp
    rw [← unlabelRef,← unlabelRef] at eq
    exact fail ((e.leftInv _).symm.trans ((congrArg e.backward eq).trans (e.leftInv _)))

def searchSixList (c : Nat) (I : IdentityList SixAlg (Fin m)) :=
  (sparseRows m ((altAxisBijection 3).forward none) (List.finRange 5) (sixSearchBudget c m I.circuit.nodes)).all (checkRow I)

theorem six_sparse_search_iff (c : Nat) (sesh : SESH_SparseWitness (alt_ge_two 3) 2 c)
    (φ : Sentence B₃) : QCSPHolds φ ↔ searchSixList c (prefixToCircuits (by decide) φ) = true := by
  rw [prefixToCircuits_iff (by decide)]
  let I := prefixToCircuits (by decide) φ
  constructor
  · intro h
    exact List.all_eq_true.mpr (fun u _ => (checkRow_exact I u).mpr (h u))
  · intro yes
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,hu,fail⟩ := six_sparse_list c sesh I bad
    have mem := sparseRows_complete (List.finRange 5) List.mem_finRange _ u _ hu
    have h := List.all_eq_true.mp (show searchSixList c I = true from yes) u mem
    simp [fail] at h


def gameSize {B : RelTemplate D} (φ : Sentence B) :=
  2 + prefixWidth φ.blocks + φ.blocks.length + φ.matrix.length

private theorem compiledSearchScale (φ : Sentence B₃) :
    let I := prefixToCircuits (A := SixAlg) (by decide) φ
    5+2*(prefixWidth φ.blocks+1)+2*I.circuit.nodes ≤ 24*(gameSize φ)^2 := by
  let n := gameSize φ
  have a : prefixWidth φ.blocks + 1 ≤ n := by simp [n,gameSize]; omega
  have b : φ.blocks.length+1 ≤ n := by simp [n,gameSize]; omega
  have c : φ.matrix.length ≤ n := by simp [n,gameSize]
  have d := Nat.mul_le_mul b (Nat.le_trans (Nat.le_add_right _ 1) a)
  have f := Nat.mul_le_mul b c
  have g := (prefixToCircuits_size (by decide) φ).1
  have nn : 2 ≤ n := by simp [n,gameSize]; omega
  have nn' : n ≤ n*n := Nat.le_mul_of_pos_left _ (by omega)
  change _ ≤ 24*n^2
  rw [Nat.pow_two]
  omega

theorem six_sparse_search_count (c : Nat) (φ : Sentence B₃) :
    let m := prefixWidth φ.blocks+1
    let I := prefixToCircuits (A := SixAlg) (by decide) φ
    (sparseRows m ((altAxisBijection 3).forward none) (List.finRange 5) (sixSearchBudget c m I.circuit.nodes)).length ≤
      2 ^ (196*c*(1+(gameSize φ).log2)^3) := by
  let m := prefixWidth φ.blocks+1
  let I := prefixToCircuits (A := SixAlg) (by decide) φ
  let N := gameSize φ
  let L := 1+N.log2
  let S := 5+2*m+2*I.circuit.nodes
  have power : N ≤ 2^L := Nat.le_of_lt (by simpa only [L,Nat.add_comm 1] using Nat.lt_log2_self (n := N))
  have Lpos : 1 ≤ L := by simp [L]
  have scale : S ≤ 24*N^2 := compiledSearchScale φ
  have mN : m ≤ N := by simp [m,N,gameSize]; omega
  have a : 1 + m*5 ≤ 2^(4*L) := by
    have z : 1 ≤ 2^L := Nat.two_pow_pos _
    calc 1+m*5 ≤ 8*2^L := by omega
         _ = 2^(3+L) := (Nat.pow_add 2 3 L).symm
         _ ≤ 2^(4*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : S.log2 ≤ 7*L := by
    have bound : S ≤ 2^(7*L) := by
      calc S ≤ 24*N^2 := scale
           _ ≤ 32*(2^L)^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left power _)
           _ = 2^(5+L*2) := by rw [Nat.pow_add 2 5 (L*2),Nat.pow_mul 2 L 2]
           _ ≤ 2^(7*L) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans (Nat.log2_self_le (by simp [S])) bound)
  change (sparseRows m _ _ _).length ≤ 2^(196*c*L^3)
  rw [sparseRows_count,List.length_finRange]
  change (1+m*5)^(c*S.log2^2) ≤ _
  calc _ ≤ (2^(4*L))^(c*S.log2^2) := Nat.pow_le_pow_left a _
       _ = 2^((4*L)*(c*S.log2^2)) := (Nat.pow_mul ..).symm
       _ ≤ 2^((4*L)*(c*(7*L)^2)) := Nat.pow_le_pow_right (by decide)
         (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)))
       _ = _ := by
         apply congrArg (2^·)
         simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
         ac_rfl

end QCSPCircuit
