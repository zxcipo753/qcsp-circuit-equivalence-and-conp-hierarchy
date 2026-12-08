import QCSPCircuit.PrefixCollapse

namespace QCSPCircuit

structure FinAlg (K : Type) where
  Sym : Type
  ops : List Sym
  complete : ∀ i, i ∈ ops
  arity : Sym → Nat
  op : (i : Sym) → (Fin (arity i) → K) → K

/-- The implication imposes no restriction if at least one input is a wildcard. -/
def WildGate (f : (Fin r → K) → K) (x : Fin r → Option K) (z : Option K) :=
  ∀ v, (∀ i, x i = some (v i)) → z = some (f v)

abbrev WildSymbol (A : FinAlg (Fin k)) := Sum (A.Sym) (Option (Fin k))

def W (A : FinAlg (Fin k)) : RelTemplate (Option (Fin k)) where
  Symbol := WildSymbol A
  symbols := (A.ops.map Sum.inl) ++
    .inr none :: (List.ofFn fun i : Fin k => Sum.inr (some i))
  complete x := by
    rcases x with i | (_ | i) <;> simp [List.mem_ofFn,A.complete]
  arity
    | .inl j => A.arity j + 1
    | .inr _ => 1
  rel
    | .inl j, x => WildGate (A.op j) (x ∘ Fin.succ) (x 0)
    | .inr c, x => x 0 = c

private theorem wild_meet [DecidableEq K] (f : (Fin r → K) → K) {x y : Fin r → Option K}
    (hx : WildGate f x z) (hy : WildGate f y w) :
    WildGate f (fun i => flatMeet (x i) (y i)) (flatMeet z w) := by
  intro v h
  have e := fun i => (flatMeet_some_iff ..).mp (h i)
  exact (flatMeet_some_iff ..).mpr ⟨hx v (fun i => (e i).1), hy v (fun i => (e i).2)⟩

private theorem wild_p (f : (Fin r → K) → K) {x y : Fin r → Option K}
    (hx : WildGate f x z) (hy : WildGate f y w) :
    WildGate f (fun i => wildcardP (x i) (y i)) (wildcardP z w) := by
  intro v h
  have ordinary (i) : ∃ b, y i = some b ∧ x i = some (v i) := by
    specialize h i
    cases e : y i with
    | none => simp [e,wildcardP] at h
    | some b => exact ⟨b,rfl,by simpa [e,wildcardP] using h⟩
  have hw := hy (fun i => (ordinary i).choose) (fun i => (ordinary i).choose_spec.1)
  rw [hw]
  exact hx v (fun i => (ordinary i).choose_spec.2)

theorem wildcard_preserves_flatMeet_and_p (A : FinAlg (Fin k)) :
    Preserves (W A) flatMeet ∧ Preserves (W A) wildcardP := by
  have one (f : Option (Fin k) → Option (Fin k) → Option (Fin k))
      (hf : ∀ x, f x x = x)
      (hg : ∀ j x y z w, WildGate (A.op j) x z → WildGate (A.op j) y w →
        WildGate (A.op j) (fun i => f (x i) (y i)) (f z w)) : Preserves (W A) f := by
    intro i
    cases i with
    | inl j =>
      exact fun x y hx hy => hg j _ _ _ _ hx hy
    | inr j =>
      intro x y hx hy
      change x (0 : Fin 1) = j at hx
      change y (0 : Fin 1) = j at hy
      change f (x (0 : Fin 1)) (y (0 : Fin 1)) = j
      rw [hx,hy,hf]
  exact ⟨one _ (by simp [flatMeet]) (fun _ _ _ _ _ => wild_meet _),
    one _ (fun x => by cases x <;> rfl) (fun _ _ _ _ _ => wild_p _)⟩

def wildcardIdentity (x y : Option K) := WildGate (r := 1) (fun v => v 0) (fun _ => x) y

theorem wildcard_identity_pair (x y : Option K) :
    wildcardIdentity x y ∧ wildcardIdentity y x ↔ x = y := by
  constructor
  · rintro ⟨h,g⟩
    cases x with
    | some a => exact (h (fun _ => a) (fun _ => rfl)).symm
    | none => cases y with
      | none => rfl
      | some b => exact g (fun _ => b) (fun _ => rfl)
  · rintro rfl
    exact ⟨fun _ h => h 0, fun _ h => h 0⟩

inductive Gate (A : FinAlg K) (X : Type)
  | const (v : K)
  | wire (x : X)
  | app (j : A.Sym) (args : Fin (A.arity j) → X)

def Gate.eval {A : FinAlg K} (v : X → K) : Gate A X → K
  | .const c => c
  | .wire x => v x
  | .app j args => A.op j (v ∘ args)

def Gate.map {A : FinAlg K} (f : X → Y) : Gate A X → Gate A Y
  | .const c => .const c
  | .wire x => .wire (f x)
  | .app j args => .app j (f ∘ args)

theorem Gate.eval_map {A : FinAlg K} (f : X → Y) (g : Gate A X) (v : Y → K) :
    (g.map f).eval v = g.eval (v ∘ f) := by cases g <;> rfl

/-- Inputs and earlier gate outputs can be used arbitrarily many times. -/
structure Circuit (A : FinAlg K) (U : Type) where
  nodes : Nat
  gates : (i : Fin nodes) → Gate A (Sum U (Fin i.val))

def evalCircuit {A : FinAlg K} (C : Circuit A U) (u : U → K) (i : Fin C.nodes) : K :=
  (C.gates i).eval (Sum.elim u fun j => evalCircuit C u ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩)
termination_by i.val
decreasing_by exact j.isLt

abbrev Ref {A : FinAlg K} (C : Circuit A U) : Type := Sum U (Fin C.nodes)

def CEQVList {A : FinAlg K} (C : Circuit A U) (L : List (Ref C × Ref C)) :=
  ∀ u : U → K, ∀ pair ∈ L,
    Sum.elim u (evalCircuit C u) pair.1 = Sum.elim u (evalCircuit C u) pair.2

def CEQVSingle {A : FinAlg K} (C : Circuit A U) (x y : Ref C) := CEQVList C [(x,y)]

private def forgetTime {A : FinAlg K} (C : Circuit A U) (i : Fin C.nodes) :
    Sum U (Fin i.val) → Ref C := Sum.map id (fun j => ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩)

def gateConstraint (A : FinAlg (Fin k)) (g : Gate A X) (out : X) : Atom (W A) X :=
  match g with
  | .const v =>
    .rel (.inr (some v)) (fun _ => out)
  | .wire x => .eq out x
  | .app j args => .rel (.inl j) (Fin.cases out args)

private theorem gateConstraint_iff (A : FinAlg (Fin k)) (g : Gate A X) (out : X)
    (w : X → Option (Fin k)) :
    (gateConstraint A g out).Holds w ↔
    match g with
    | .const c => w out = some c
    | .wire x => w out = w x
    | .app j args => WildGate (A.op j) (w ∘ args) (w out) := by
  cases g with
  | const c => rfl
  | wire _ => rfl
  | app j args => rfl

def circuitsToQCSP {A : FinAlg (Fin k)} (C : Circuit A U) (L : List (Ref C × Ref C)) :
    TwoBlock (W A) U (Fin C.nodes) :=
  ⟨List.ofFn (fun i => gateConstraint A ((C.gates i).map (forgetTime C i)) (.inr i)) ++
    L.map (fun p => .eq p.1 p.2)⟩

theorem circuitsToQCSP_size {A : FinAlg (Fin k)} (C : Circuit A U) (L : List (Ref C × Ref C)) :
    (circuitsToQCSP C L).atoms.length = C.nodes + L.length := by simp [circuitsToQCSP]

private theorem constraints_iff {A : FinAlg (Fin k)} (C : Circuit A U) (L : List (Ref C × Ref C))
    (v : Ref C → Option (Fin k)) :
    MatrixHolds (circuitsToQCSP C L).atoms v ↔
      (∀ i, (gateConstraint A ((C.gates i).map (forgetTime C i)) (.inr i)).Holds v) ∧
      ∀ p ∈ L, v p.1 = v p.2 := by
  constructor
  · intro h
    exact ⟨fun i => h _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)),
      fun p hp => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))⟩
  · rintro ⟨hg,hl⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact hg i
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact hl p hp

private theorem forced {A : FinAlg (Fin k)} (g : Gate A X) (out : X) (w : X → Option (Fin k))
    (v : X → Fin k) (used : ∀ x, w x = some (v x)) :
    (gateConstraint A g out).Holds w ↔ w out = some (g.eval v) := by
  rw [gateConstraint_iff]
  cases g with
  | const => rfl
  | wire x => simp [used,Gate.eval]
  | app j args =>
    change WildGate _ _ _ ↔ _
    constructor
    · exact fun h => h _ (fun i => used (args i))
    · intro h t ht
      have e : v ∘ args = t := funext fun i => Option.some.inj ((used _).symm.trans (ht i))
      exact e ▸ h

private theorem ordinary_fibre {A : FinAlg (Fin k)} (C : Circuit A U)
    (L : List (Ref C × Ref C)) (u : U → Fin k) :
    (∃ e, MatrixHolds (circuitsToQCSP C L).atoms (Sum.elim (some ∘ u) e)) ↔
    ∀ pair ∈ L, Sum.elim u (evalCircuit C u) pair.1 = Sum.elim u (evalCircuit C u) pair.2 := by
  let v := Sum.elim u (evalCircuit C u)
  have evaluate (i) : ((C.gates i).map (forgetTime C i)).eval v = evalCircuit C u i := by
    rw [Gate.eval_map,evalCircuit.eq_def]
    apply congrArg (C.gates i).eval
    funext x
    cases x <;> rfl
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨hg,hL⟩ := (constraints_iff ..).mp he
    let w := Sum.elim (some ∘ u) e
    let rec eq (i : Fin C.nodes) : e i = some (evalCircuit C u i) := by
      have earlier (x : Sum U (Fin i.val)) : w (forgetTime C i x) = some (v (forgetTime C i x)) := by
        cases x with
        | inl => rfl
        | inr j => exact eq ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
      have h := (gateConstraint_iff ..).mp (hg i)
      rw [← evaluate i, Gate.eval_map]
      generalize ge : C.gates i = g at h ⊢
      cases g with
      | const c => exact h
      | wire x => exact h.trans (earlier x)
      | app j args => exact h _ (fun t => earlier (args t))
    termination_by i.val
    decreasing_by exact j.isLt
    have onRef (x : Ref C) : w x = some (v x) := by cases x with
      | inl => rfl
      | inr i => exact eq i
    intro p hp
    exact Option.some.inj (((onRef _).symm.trans (hL p hp)).trans (onRef _))
  · intro h
    let w := Sum.elim (some ∘ u) (some ∘ evalCircuit C u)
    have onRef (x : Ref C) : w x = some (v x) := by cases x <;> rfl
    refine ⟨some ∘ evalCircuit C u,(constraints_iff C L w).mpr ⟨?_,?_⟩⟩
    · intro i
      apply (forced _ _ w v onRef).mpr
      rw [evaluate]
      rfl
    · intro p hp
      exact ((onRef _).trans (congrArg some (h p hp))).trans (onRef _).symm

theorem ordinary_full_iff {B : RelTemplate (Option (Fin k))} (φ : TwoBlock B U E)
    (hmeet : Preserves B flatMeet) (a b : Fin k) (hab : a ≠ b) :
    TwoBlockFull φ ↔ ∀ v : U → Fin k, ∃ e, MatrixHolds φ.atoms (Sum.elim (some ∘ v) e) := by
  constructor
  · exact fun h v => h (some ∘ v)
  · intro h u
    obtain ⟨x,hx⟩ := h (fun i => (u i).getD a)
    obtain ⟨y,hy⟩ := h (fun i => (u i).getD b)
    have both := matrix_preserved hmeet hx hy
    refine ⟨fun i => flatMeet (x i) (y i),?_⟩
    apply Eq.mp (congrArg (MatrixHolds φ.atoms) ?_) both
    funext i
    cases i with
    | inr => rfl
    | inl i => cases h : u i <;> simp [flatMeet,Function.comp_def,h,hab]

theorem circuitsToQCSP_iff {A : FinAlg (Fin k)} (hk : 2 ≤ k) (C : Circuit A U)
    (L : List (Ref C × Ref C)) : CEQVList C L ↔ TwoBlockFull (circuitsToQCSP C L) := by
  rw [ordinary_full_iff _ (wildcard_preserves_flatMeet_and_p A).1
    (⟨0,by omega⟩ : Fin k) ⟨1,by omega⟩ (by intro e; have := congrArg Fin.val e; contradiction)]
  exact forall_congr' fun u => (ordinary_fibre C L u).symm

def refValue {A : FinAlg K} (C : Circuit A U) (u : U → K) : Ref C → K := Sum.elim u (evalCircuit C u)

abbrev Circuit.push {A : FinAlg K} (C : Circuit A U) (g : Gate A (Ref C)) : Circuit A U where
  nodes := C.nodes + 1
  gates i := if hi : i.val < C.nodes then C.gates ⟨i.val,hi⟩ else
    g.map (Sum.map id fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_not_gt hi)⟩)

def oldRef {A : FinAlg K} (C : Circuit A U) (g : Gate A (Ref C)) : Ref C → Ref (C.push g) :=
  Sum.map id Fin.castSucc

private theorem push_old {A : FinAlg K} (C : Circuit A U) (g : Gate A (Ref C)) (u : U → K)
    (i : Fin C.nodes) : evalCircuit (C.push g) u i.castSucc = evalCircuit C u i := by
  rw [evalCircuit.eq_def,evalCircuit.eq_def (C := C)]
  simp only [Circuit.push, Fin.val_castSucc, dite_eq_left i.isLt]
  apply congrArg (C.gates i).eval
  funext x
  cases x with
  | inl => rfl
  | inr j => exact push_old C g u ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
termination_by i.val
decreasing_by exact j.isLt

theorem old_value {A : FinAlg K} (C : Circuit A U) (g : Gate A (Ref C)) (u : U → K)
    (r : Ref C) : refValue (C.push g) u (oldRef C g r) = refValue C u r := by
  cases r with
  | inl => rfl
  | inr i => exact push_old C g u i

theorem push_last {A : FinAlg K} (C : Circuit A U) (g : Gate A (Ref C)) (u : U → K) :
    evalCircuit (C.push g) u (Fin.last _) = g.eval (refValue C u) := by
  rw [evalCircuit.eq_def]
  simp only [Circuit.push,Fin.val_last,Nat.lt_irrefl,dite_false,Gate.eval_map]
  apply congrArg g.eval
  funext x
  cases x with
  | inl => rfl
  | inr j => exact push_old C g u j

structure IdentityList (A : FinAlg K) (U : Type) where
  circuit : Circuit A U
  pairs : List (Ref circuit × Ref circuit)

def IdentityList.Valid {A : FinAlg K} (I : IdentityList A U) := CEQVList I.circuit I.pairs

/-- A single forward pass stores every node, including shared intermediates. -/
def evaluatePrefix {A : FinAlg K} (C : Circuit A U) (u : U → K) : (n : Nat) → n ≤ C.nodes → Vector K n
  | 0,_ => #v[]
  | n+1,bound =>
    let old := evaluatePrefix C u n (by omega)
    old.push ((C.gates ⟨n,bound⟩).eval (Sum.elim u old.get))

theorem evaluatePrefix_exact {A : FinAlg K} (C : Circuit A U) (u : U → K) (n : Nat) (hn : n ≤ C.nodes) (i : Fin n) :
    (evaluatePrefix C u n hn).get i = evalCircuit C u ⟨i.val,Nat.lt_of_lt_of_le i.isLt hn⟩ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    let vals := evaluatePrefix C u n (by omega)
    let g := C.gates ⟨n,hn⟩
    let value := g.eval (Sum.elim u vals.get)
    change (vals.push value).get i = _
    induction i using Fin.lastCases with
    | cast i =>
      change (vals.push value)[i.val] = _
      rw [Vector.getElem_push_lt (by exact i.isLt)]
      exact ih _ _
    | last =>
      change (vals.push value)[n] = _
      rw [Vector.getElem_push_eq,evalCircuit.eq_def]
      apply congrArg g.eval
      funext j; cases j with
      | inl => rfl
      | inr i => exact ih _ i

def cachedValues {A : FinAlg K} (C : Circuit A U) (u : U → K) : Ref C → K :=
  Sum.elim u (evaluatePrefix C u _ (Nat.le_refl _)).get

theorem cachedValues_eq {A : FinAlg K} (C : Circuit A U) (u : U → K) :
    cachedValues C u = refValue C u := by
  funext i; cases i with
  | inl => rfl
  | inr i => exact evaluatePrefix_exact ..

def checkRow {A : FinAlg K} [DecidableEq K] (I : IdentityList A U) (u : U → K) :=
  let result := cachedValues I.circuit u
  I.pairs.all fun pair => decide (result pair.1 = result pair.2)

theorem checkRow_exact {A : FinAlg K} [DecidableEq K] (I : IdentityList A U) (u : U → K) :
    checkRow I u = true ↔ ∀ pair ∈ I.pairs, refValue I.circuit u pair.1 = refValue I.circuit u pair.2 := by
  simp [checkRow,cachedValues_eq]

/-- Add a layer of equality tests to a shared gate pool. -/
def addTests {A : FinAlg K} (C : Circuit A U)
    (xs : List (Gate A (Ref C) × Gate A (Ref C))) (acc : List (Ref C × Ref C)) : IdentityList A U :=
  match xs with
  | [] => ⟨C,acc⟩
  | (g,t) :: rest =>
    let C₁ := C.push g
    let t' := t.map (oldRef C g)
    let advance := oldRef C₁ t' ∘ oldRef C g
    let pair := (oldRef C₁ t' (.inr (Fin.last _)), Sum.inr (Fin.last C₁.nodes))
    addTests (C₁.push t') (rest.map fun (x,y) => (x.map advance,y.map advance))
      (pair :: acc.map (Prod.map advance advance))
termination_by xs.length

theorem addTests_spec {A : FinAlg K} (C : Circuit A U)
    (xs : List (Gate A (Ref C) × Gate A (Ref C))) (acc : List (Ref C × Ref C)) (u : U → K) :
    let I := addTests C xs acc
    (∀ p ∈ I.pairs, refValue I.circuit u p.1 = refValue I.circuit u p.2) ↔
    (∀ p ∈ xs, p.1.eval (refValue C u) = p.2.eval (refValue C u)) ∧
    (∀ p ∈ acc, refValue C u p.1 = refValue C u p.2) := by
  cases xs with
  | nil => rw [addTests]; simp
  | cons p rest =>
    obtain ⟨g,t⟩ := p
    rw [addTests]
    dsimp only
    apply Iff.trans (addTests_spec _ _ _ u)
    have newval {C' : Circuit A U} (q : Gate A (Ref C')) :
        refValue (C'.push q) u (.inr (Fin.last _)) = q.eval (refValue C' u) := push_last ..
    have mapped {C' : Circuit A U} (q : Gate A (Ref C')) :
        refValue (C'.push q) u ∘ oldRef C' q = refValue C' u := funext (old_value C' q u)
    have twice : refValue ((C.push g).push (t.map (oldRef C g))) u ∘
        (oldRef (C.push g) (t.map (oldRef C g)) ∘ oldRef C g) = refValue C u :=
      funext fun x => (old_value _ _ _ _).trans (old_value C g u x)
    simp only [List.forall_mem_cons, List.forall_mem_map, Prod.forall, Prod.map_apply,
      Gate.eval_map, twice, mapped, Function.comp_apply, old_value, newval]
    exact ⟨fun ⟨r,h,a⟩ => ⟨⟨h,r⟩,a⟩, fun ⟨⟨h,r⟩,a⟩ => ⟨r,h,a⟩⟩
termination_by xs.length

theorem addTests_size {A : FinAlg K} (C : Circuit A U) (xs) (acc) :
    (addTests C xs acc).circuit.nodes = C.nodes + 2 * xs.length ∧
    (addTests C xs acc).pairs.length = acc.length + xs.length := by
  cases xs with
  | nil => rw [addTests]; simp
  | cons p rest =>
    obtain ⟨g,t⟩ := p
    rw [addTests]
    obtain ⟨h,k⟩ := addTests_size (C := (C.push g).push (t.map (oldRef C g))) _ _
    rw [h,k]
    simp [Circuit.push]
    omega
termination_by xs.length

namespace Gate

abbrev ports {A : FinAlg K} : Gate A V → Nat
  | .const _ => 0
  | .wire _ => 1
  | .app i _ => A.arity i

def arg {A : FinAlg K} : (g : Gate A V) → Fin g.ports → V
  | .const _, i => i.elim0
  | .wire v, _ => v
  | .app _ args, i => args i

def action {A : FinAlg K} : (g : Gate A V) → (Fin g.ports → K) → K
  | .const c, _ => c
  | .wire _, v => v (0 : Fin 1)
  | .app j _, v => A.op j v

def rewire {A : FinAlg K} : (g : Gate A V) → (Fin g.ports → X) → Gate A X
  | .const c, _ => .const c
  | .wire _, v => .wire (v (0 : Fin 1))
  | .app j _, v => .app j v

theorem eval_rewire {A : FinAlg K} (g : Gate A V) (f : Fin g.ports → X) (v : X → K) :
    (g.rewire f).eval v = g.action (v ∘ f) := by cases g <;> rfl

end Gate

structure Rule (A : FinAlg K) (V : Type) where
  term : Gate A V
  out : V

def Rule.Holds {A : FinAlg K} (r : Rule A V) (w : V → Option K) :=
  WildGate r.term.action (w ∘ r.term.arg) (w r.out)

private def rulesOf {A : FinAlg (Fin k)} : Atom (W A) V → List (Rule A V)
  | .eq x y => [⟨.wire x,y⟩,⟨.wire y,x⟩]
  | .rel (.inl j) f => [⟨.app j (f ∘ Fin.succ), f (0 : Fin (A.arity j+1))⟩]
  | .rel (.inr (some c)) f => [⟨.const c,f (0 : Fin 1)⟩]
  | .rel (.inr none) _ => []

private def starsOf {A : FinAlg (Fin k)} : Atom (W A) V → List V
  | .rel (.inr none) f => [f (0 : Fin 1)]
  | _ => []

private theorem normalize_atom {A : FinAlg (Fin k)} (a : Atom (W A) V) (w : V → Option (Fin k)) :
    a.Holds w ↔ (∀ r ∈ rulesOf a, r.Holds w) ∧ ∀ v ∈ starsOf a, w v = none := by
  cases a with
  | eq x y =>
    simp [rulesOf,starsOf]
    exact (wildcard_identity_pair (w x) (w y)).symm
  | rel j args =>
    rcases j with op | (_ | c)
    · simp [rulesOf,starsOf]; rfl
    · simp [rulesOf,starsOf]; rfl
    · simp [rulesOf,starsOf]
      exact ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun i => i.elim0)⟩

private structure Marking (A : FinAlg K) (U V : Type) where
  circuit : Circuit A U
  mark : V → Option (Ref circuit)

private def Ready {A : FinAlg K} (m : Marking A U V) (g : Gate A V) :=
  ∀ i, (m.mark (g.arg i)).isSome = true

private instance {A : FinAlg K} (m : Marking A U V) (g : Gate A V) : Decidable (Ready m g) :=
  inferInstanceAs (Decidable (∀ i, (m.mark (g.arg i)).isSome = true))

private def resolved {A : FinAlg K} (m : Marking A U V) (g : Gate A V) (h : Ready m g) :=
  g.rewire fun i => (m.mark (g.arg i)).get (h i)

private def extendMark {A : FinAlg K} [DecidableEq V] (m : Marking A U V) (r : Rule A V)
    (ready : Ready m r.term) : Marking A U V :=
  let g := resolved m r.term ready
  ⟨m.circuit.push g, fun v => if v = r.out then some (.inr (Fin.last _))
    else (m.mark v).map (oldRef m.circuit g)⟩

private def Sound {A : FinAlg K} (m : Marking A U V) (w : V → Option K) (u : U → K) :=
  ∀ v a, m.mark v = some a → w v = some (refValue m.circuit u a)

private theorem resolved_forced {A : FinAlg K} (m : Marking A U V) (r : Rule A V)
    (h : Ready m r.term) (hw : Sound m w u) (hr : r.Holds w) :
    w r.out = some ((resolved m r.term h).eval (refValue m.circuit u)) := by
  rw [resolved,Gate.eval_rewire]
  apply hr
  intro i
  exact hw _ _ (Option.some_get (h i)).symm

private theorem extend_sound {A : FinAlg K} [DecidableEq V] (m : Marking A U V) (r : Rule A V)
    (h : Ready m r.term) (hw : Sound m w u) (hr : r.Holds w) : Sound (extendMark m r h) w u := by
  intro v a eq
  by_cases hv : v = r.out
  · subst v
    have ea := Option.some.inj (show some (.inr (Fin.last _) : Ref (m.circuit.push (resolved m r.term h))) = some a from by simpa [extendMark] using eq)
    subst a
    exact (resolved_forced m r h hw hr).trans (congrArg some (push_last ..).symm)
  · simp [extendMark,hv] at eq
    obtain ⟨b,hm,eb⟩ := Option.map_eq_some_iff.mp eq
    subst a
    exact (hw _ _ hm).trans (congrArg some (old_value ..).symm)

private def available {A : FinAlg K} (m : Marking A U V) (r : Rule A V) :=
  (m.mark r.out).isNone && decide (Ready m r.term)

private def saturate {A : FinAlg K} [DecidableEq V] (rules : List (Rule A V))
    (fuel : Nat) (m : Marking A U V) : Marking A U V :=
  match fuel with
  | 0 => m
  | n+1 =>
    match hf : rules.find? (available m) with
    | none => m
    | some r =>
      have h := List.find?_some hf
      saturate rules n (extendMark m r (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2))

private theorem stop_marking {A : FinAlg K} [DecidableEq V] {rules : List (Rule A V)}
    {m : Marking A U V} (h : rules.find? (available m) = none) (n : Nat) :
    saturate rules (n+1) m = m := by
  unfold saturate
  split <;> simp_all

private theorem step_marking {A : FinAlg K} [DecidableEq V] {rules : List (Rule A V)}
    {m : Marking A U V} {r : Rule A V} (h : rules.find? (available m) = some r)
    (ready : Ready m r.term) (n : Nat) :
    saturate rules (n+1) m = saturate rules n (extendMark m r ready) := by
  unfold saturate
  split
  · simp_all
  · rename_i q he
    obtain rfl := Option.some.inj (he.symm.trans h)
    cases n <;> rfl

private theorem saturate_sound {A : FinAlg K} [DecidableEq V] (rules : List (Rule A V))
    (fuel) (m : Marking A U V) (hm : Sound m w u) (hr : ∀ r ∈ rules, r.Holds w) :
    Sound (saturate rules fuel m) w u := by
  induction fuel generalizing m with
  | zero => exact hm
  | succ n ih =>
    unfold saturate
    split
    · exact hm
    · rename_i r eq
      exact ih _ (extend_sound m r _ hm (hr r (List.mem_of_find?_eq_some eq)))

private theorem saturate_size {A : FinAlg K} [DecidableEq V] (rules : List (Rule A V)) (fuel)
    (m : Marking A U V) : (saturate rules fuel m).circuit.nodes ≤ m.circuit.nodes + fuel := by
  induction fuel generalizing m with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold saturate
    split
    · omega
    · exact Nat.le_trans (ih _) (by simp [extendMark,Circuit.push]; omega)

private def missing {A : FinAlg K} (m : Marking A U V) (vs : List V) :=
  vs.countP fun v => (m.mark v).isNone

private theorem missing_step {A : FinAlg K} [DecidableEq V] (m : Marking A U V) (r : Rule A V)
    (h : Ready m r.term) (hm : m.mark r.out = none) (vs : List V) :
    missing (extendMark m r h) vs + vs.count r.out = missing m vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases eq : v = r.out
    · subst v
      simpa [missing,List.countP_cons,List.count_cons,extendMark,hm,Nat.add_assoc] using
        congrArg Nat.succ ih
    · have he : ((extendMark m r h).mark v).isNone = (m.mark v).isNone := by
        simp [extendMark,eq]
      unfold missing at ih ⊢
      simp only [List.countP_cons,List.count_cons,beq_eq_false_iff_ne.mpr eq,he,Bool.false_eq_true,
        ↓reduceIte,Nat.add_zero]
      split <;> omega

private theorem saturate_closed {A : FinAlg K} [DecidableEq V] (rules : List (Rule A V)) (fuel)
    (m : Marking A U V) (vs : List V) (all : ∀ v, v ∈ vs) (bound : missing m vs ≤ fuel) :
    ∀ r ∈ rules, Ready (saturate rules fuel m) r.term →
      ((saturate rules fuel m).mark r.out).isSome = true := by
  induction fuel generalizing m with
  | zero =>
    intro r _ _
    change (m.mark r.out).isSome = true
    cases eq : m.mark r.out with
    | some => rfl
    | none =>
      have pos : 0 < missing m vs := List.countP_pos_iff.mpr ⟨r.out,all _,by simp [eq]⟩
      omega
  | succ n ih =>
    cases eq : rules.find? (available m) with
    | none =>
      rw [stop_marking eq]
      intro r hr hd
      have no := List.find?_eq_none.mp eq r hr
      cases h : m.mark r.out <;> simp_all [available]
    | some r =>
      have ha' : available m r = true := List.find?_some eq
      have ha := Bool.and_eq_true_iff.mp (show ((m.mark r.out).isNone && decide (Ready m r.term)) = true from ha')
      rw [step_marking eq (of_decide_eq_true ha.2)]
      apply ih
      have inc := missing_step m r (of_decide_eq_true ha.2) (Option.isNone_iff_eq_none.mp ha.1) vs
      have pos := List.count_pos_iff.mpr (all r.out)
      omega

private def initial (A : FinAlg K) (U E : Type) : Marking A U (Sum U E) :=
  ⟨⟨0,fun i => i.elim0⟩, Sum.elim (fun u => some (.inl u)) (fun _ => none)⟩

private theorem saturate_keep {A : FinAlg K} [DecidableEq V] (rules : List (Rule A V)) (fuel)
    (m : Marking A U V) {v : V} {i : U} (h : m.mark v = some (.inl i)) :
    (saturate rules fuel m).mark v = some (.inl i) := by
  induction fuel generalizing m with
  | zero => exact h
  | succ n ih =>
    cases eq : rules.find? (available m) with
    | none => rw [stop_marking eq]; exact h
    | some r =>
      have yes : available m r = true := List.find?_some eq
      have ha := (Bool.and_eq_true_iff.mp (show ((m.mark r.out).isNone && decide (Ready m r.term)) = true from yes)).1
      have ne : v ≠ r.out := by
        rintro rfl
        simp [h] at ha
      have hd : Ready m r.term := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2
      rw [step_marking eq hd]
      apply ih
      simp [extendMark,ne,h,oldRef]

private def testsFor {A : FinAlg K} (m : Marking A U V) (r : Rule A V) :
    List (Gate A (Ref m.circuit) × Gate A (Ref m.circuit)) :=
  if h : Ready m r.term then
    (m.mark r.out).toList.map fun x => (resolved m r.term h,.wire x)
  else []

private def starTests {A : FinAlg K} (m : Marking A U V) (a b : K) (v : V) :
    List (Gate A (Ref m.circuit) × Gate A (Ref m.circuit)) :=
  if (m.mark v).isSome then [(.const a,.const b)] else []

private def allVars (u e : Nat) : List (Sum (Fin u) (Fin e)) :=
  List.ofFn Sum.inl ++ List.ofFn Sum.inr

private theorem mem_allVars (v : Sum (Fin u) (Fin e)) : v ∈ allVars u e := by
  cases v <;> simp [allVars,List.mem_ofFn]

private def marked {A : FinAlg (Fin k)} (φ : TwoBlock (W A) (Fin u) (Fin e)) :=
  saturate (φ.atoms.flatMap rulesOf) (u+e) (initial A (Fin u) (Fin e))

private theorem marked_closed {A : FinAlg (Fin k)} (φ : TwoBlock (W A) (Fin u) (Fin e)) :
    ∀ r ∈ φ.atoms.flatMap rulesOf, Ready (marked φ) r.term → ((marked φ).mark r.out).isSome = true := by
  apply saturate_closed _ _ _ (allVars u e) mem_allVars
  simpa [allVars,missing] using List.countP_le_length (l := allVars u e)
    (p := fun v => ((initial A (Fin u) (Fin e)).mark v).isNone)

private def tests {A : FinAlg (Fin k)} (φ : TwoBlock (W A) (Fin u) (Fin e)) (a b : Fin k) :=
  (φ.atoms.flatMap rulesOf).flatMap (testsFor (marked φ)) ++
    (φ.atoms.flatMap starsOf).flatMap (starTests (marked φ) a b)

/-- Saturate syntactic sources, then compare every enabled definition with its output wire. -/
def qcspToCircuits {A : FinAlg (Fin k)} (hk : 2 ≤ k) (φ : TwoBlock (W A) (Fin u) (Fin e)) :
    IdentityList A (Fin u) :=
  addTests (marked φ).circuit (tests φ ⟨0,by omega⟩ ⟨1,by omega⟩) []

private theorem matrix_rules {A : FinAlg (Fin k)} (φ : TwoBlock (W A) U E) (w : Sum U E → Option (Fin k)) :
    MatrixHolds φ.atoms w ↔ (∀ r ∈ φ.atoms.flatMap rulesOf, r.Holds w) ∧
    ∀ v ∈ φ.atoms.flatMap starsOf, w v = none := by
  unfold MatrixHolds
  simp only [normalize_atom, List.forall_mem_flatMap, forall_and]

private theorem tests_iff {A : FinAlg (Fin k)} (φ : TwoBlock (W A) (Fin u) (Fin e))
    (a b : Fin k) (ab : a ≠ b) (x : Fin u → Fin k) :
    (∀ p ∈ tests φ a b, p.1.eval (refValue (marked φ).circuit x) =
      p.2.eval (refValue (marked φ).circuit x)) ↔
    (∀ r ∈ φ.atoms.flatMap rulesOf, ∀ h : Ready (marked φ) r.term, ∀ t,
      (marked φ).mark r.out = some t →
      (resolved (marked φ) r.term h).eval (refValue (marked φ).circuit x) =
        refValue (marked φ).circuit x t) ∧
    ∀ v ∈ φ.atoms.flatMap starsOf, (marked φ).mark v = none := by
  simp only [tests,List.forall_mem_append,List.forall_mem_flatMap]
  apply and_congr
  · apply forall_congr'
    intro atom
    apply forall_congr'
    intro _
    apply forall_congr'
    intro r
    apply forall_congr'
    intro _
    by_cases h : Ready (marked φ) r.term
    · cases eq : (marked φ).mark r.out <;> simp [testsFor,h,eq,Gate.eval]
    · simp [testsFor,h]
  · apply forall_congr'
    intro atom
    apply forall_congr'
    intro _
    apply forall_congr'
    intro v
    apply forall_congr'
    intro _
    cases h : (marked φ).mark v <;> simp [starTests,h,Gate.eval,ab]

private theorem reverse_fibre {A : FinAlg (Fin k)} (φ : TwoBlock (W A) (Fin u) (Fin e))
    (a b : Fin k) (ab : a ≠ b) (x : Fin u → Fin k) :
    (∃ y, MatrixHolds φ.atoms (Sum.elim (some ∘ x) y)) ↔
      ∀ p ∈ tests φ a b, p.1.eval (refValue (marked φ).circuit x) =
        p.2.eval (refValue (marked φ).circuit x) := by
  rw [tests_iff φ a b ab]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hr,hv⟩ := (matrix_rules ..).mp hy
    have start : Sound (initial A (Fin u) (Fin e)) (Sum.elim (some ∘ x) y) x := by
      rintro (i | i) t h
      · change some (.inl i) = some t at h
        cases Option.some.inj h
        rfl
      · simp [initial] at h
    have sound := saturate_sound _ (u+e) _ start hr
    constructor
    · intro r hm hd t ht
      exact Option.some.inj (((resolved_forced (marked φ) r hd sound (hr _ hm)).symm).trans
        (sound r.out t ht))
    · intro v hm
      cases he : (marked φ).mark v with
      | none => rfl
      | some t => have contra := (hv v hm).symm.trans (sound v t he); contradiction
  · rintro ⟨ht,hs⟩
    let m := marked φ
    let w v := (m.mark v).map (refValue m.circuit x)
    have left (i : Fin u) : w (.inl i) = some (x i) := by
      have h : m.mark (.inl i) = some (.inl i) := saturate_keep _ _ _ rfl
      simp [w,h,refValue]
    refine ⟨fun i => w (.inr i),?_⟩
    have eq : Sum.elim (some ∘ x) (fun i => w (.inr i)) = w := by
      funext i
      cases i with
      | inl i => exact (left i).symm
      | inr i => rfl
    rw [eq,matrix_rules]
    refine ⟨?_,fun v hv => by simp [w,m,hs v hv]⟩
    intro r hr vals ordinary
    have hd : Ready m r.term := by
      intro i
      have e := ordinary i
      change (m.mark (r.term.arg i)).map _ = some _ at e
      obtain ⟨t,hm,_⟩ := Option.map_eq_some_iff.mp e
      simp [hm]
    have out := marked_closed φ r hr hd
    have he := ht r hr hd _ (Option.some_get out).symm
    change (m.mark r.out).map _ = some _
    rw [← Option.some_get out,Option.map_some,← he,resolved,Gate.eval_rewire]
    apply congrArg (fun f => some (r.term.action f))
    funext i
    have e := ordinary i
    change (m.mark (r.term.arg i)).map _ = some _ at e
    rw [← Option.some_get (hd i), Option.map_some] at e
    exact Option.some.inj e

theorem qcspToCircuits_row_iff {A : FinAlg (Fin k)} (hk : 2 ≤ k) (φ : TwoBlock (W A) (Fin u) (Fin e))
    (x : Fin u → Fin k) :
    (∃ y, MatrixHolds φ.atoms (Sum.elim (some ∘ x) y)) ↔
      ∀ p ∈ (qcspToCircuits hk φ).pairs, refValue (qcspToCircuits hk φ).circuit x p.1 =
        refValue (qcspToCircuits hk φ).circuit x p.2 := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have ab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact (reverse_fibre φ a b ab x).trans (by
    change _ ↔ ∀ p ∈ (addTests (marked φ).circuit (tests φ a b) []).pairs, _
    simpa [qcspToCircuits,a,b,refValue] using
      (addTests_spec (marked φ).circuit (tests φ a b) [] x).symm)

theorem qcspToCircuits_iff {A : FinAlg (Fin k)} (hk : 2 ≤ k) (φ : TwoBlock (W A) (Fin u) (Fin e)) :
    TwoBlockFull φ ↔ (qcspToCircuits hk φ).Valid := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have ab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  rw [ordinary_full_iff φ (wildcard_preserves_flatMeet_and_p A).1 a b ab]
  exact forall_congr' (qcspToCircuits_row_iff hk φ)

private theorem flatMap_bound (xs : List X) (f : X → List Y) (k : Nat) (h : ∀ x, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := h x
    omega

theorem qcspToCircuits_size {A : FinAlg (Fin k)} (hk : 2 ≤ k) (φ : TwoBlock (W A) (Fin u) (Fin e)) :
    (qcspToCircuits hk φ).circuit.nodes ≤ u + e + 6 * φ.atoms.length ∧
    (qcspToCircuits hk φ).pairs.length ≤ 3 * φ.atoms.length := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have nr := flatMap_bound φ.atoms rulesOf 2 (by
    intro atom
    cases atom with
    | eq => simp [rulesOf]
    | rel j _ => rcases j with j | (_ | c) <;> simp [rulesOf])
  have ns := flatMap_bound φ.atoms starsOf 1 (by
    intro atom
    cases atom with
    | eq => simp [starsOf]
    | rel j _ => rcases j with j | (_ | c) <;> simp [starsOf])
  have tr := flatMap_bound (φ.atoms.flatMap rulesOf) (testsFor (marked φ)) 1 (by
    intro r
    unfold testsFor
    split
    · cases (marked φ).mark r.out <;> simp
    · simp)
  have ts := flatMap_bound (φ.atoms.flatMap starsOf) (starTests (marked φ) a b) 1 (by
    intro v
    unfold starTests
    split <;> simp)
  have total : (tests φ a b).length ≤ 3 * φ.atoms.length := by
    simp only [tests,List.length_append]
    omega
  have hn := saturate_size (φ.atoms.flatMap rulesOf) (u+e) (initial A (Fin u) (Fin e))
  change (marked φ).circuit.nodes ≤ 0 + (u+e) at hn
  obtain ⟨g,c⟩ := addTests_size (marked φ).circuit (tests φ a b) []
  change (addTests _ (tests φ a b) []).circuit.nodes ≤ _ ∧
    (addTests _ (tests φ a b) []).pairs.length ≤ _
  rw [g,c]
  simp only [List.length_nil,Nat.zero_add]
  omega

def TwoBlock.toSentence {B : RelTemplate D} (φ : TwoBlock B (Fin u) (Fin e)) : Sentence B :=
  ⟨[⟨.all,u⟩,⟨.ex,e⟩],φ.atoms.map (Atom.rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)))⟩

theorem twoBlock_game_iff {B : RelTemplate D} (φ : TwoBlock B (Fin u) (Fin e)) :
    QCSPHolds φ.toSentence ↔ TwoBlockFull φ := by
  apply forall_congr'
  intro x
  apply exists_congr
  intro y
  let f : Fin u ⊕ Fin e → Positions [⟨.all,u⟩,⟨.ex,e⟩] := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let row : Row D [⟨.all,u⟩,⟨.ex,e⟩] := (x,y,⟨⟩)
  change MatrixHolds (φ.atoms.map (Atom.rename f)) row.get ↔ MatrixHolds φ.atoms (Sum.elim x y)
  have mapping {W V : Type} (f : V → W) (atoms : List (Atom B V)) (v : W → D) :
      MatrixHolds (atoms.map (Atom.rename f)) v ↔ MatrixHolds atoms (v ∘ f) := by
    simp only [MatrixHolds,List.forall_mem_map,Atom.rename_holds]
  rw [mapping]
  have eq : row.get ∘ f = Sum.elim x y := by funext i; cases i <;> rfl
  rw [eq]

theorem circuitsToQCSP_game_iff {A : FinAlg (Fin k)} (hk : 2 ≤ k) (C : Circuit A (Fin n))
    (L : List (Ref C × Ref C)) : CEQVList C L ↔ QCSPHolds (circuitsToQCSP C L).toSentence :=
  (circuitsToQCSP_iff hk C L).trans (twoBlock_game_iff _).symm

/-- Attach a DAG, wiring each external input to an existing input or gate. -/
abbrev Circuit.splice {A : FinAlg K} (C : Circuit A U) (D : Circuit A V) (f : V → Ref C) : Circuit A U where
  nodes := C.nodes + D.nodes
  gates := Fin.addCases (motive := fun i => Gate A (Sum U (Fin i.val))) C.gates (fun i =>
    (D.gates i).map (Sum.elim
      (fun v => (f v).map id (Fin.castAdd i.val)) (Sum.inr ∘ Fin.natAdd C.nodes)))

def spliceLeft {A : FinAlg K} (C : Circuit A U) (D : Circuit A V) (f : V → Ref C) :
    Ref C → Ref (C.splice D f) := Sum.map id (Fin.castAdd D.nodes)

def spliceRight {A : FinAlg K} (C : Circuit A U) (D : Circuit A V) (f : V → Ref C) :
    Ref D → Ref (C.splice D f) := Sum.elim (spliceLeft C D f ∘ f) (Sum.inr ∘ Fin.natAdd C.nodes)

private theorem splice_eval_left {A : FinAlg K} (C : Circuit A U) (D : Circuit A V) (f : V → Ref C)
    (u : U → K) (i : Fin C.nodes) :
    evalCircuit (C.splice D f) u (i.castAdd _) = evalCircuit C u i := by
  rw [evalCircuit.eq_def (C.splice D f),evalCircuit.eq_def C]
  simp only [Circuit.splice,Fin.addCases_left]
  apply congrArg (C.gates i).eval
  funext z
  cases z with
  | inl => rfl
  | inr j => exact splice_eval_left C D f u ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
termination_by i.val
decreasing_by exact j.isLt

theorem spliceLeft_value {A : FinAlg K} (C : Circuit A U) (D : Circuit A V) (f : V → Ref C)
    (u : U → K) (r : Ref C) : refValue (C.splice D f) u (spliceLeft C D f r) = refValue C u r := by
  cases r with
  | inl => rfl
  | inr i => exact splice_eval_left C D f u i

private theorem splice_eval_right {A : FinAlg K} (C : Circuit A U) (D : Circuit A V) (f : V → Ref C)
    (u : U → K) (i : Fin D.nodes) :
    evalCircuit (C.splice D f) u (Fin.natAdd C.nodes i) = evalCircuit D (refValue C u ∘ f) i := by
  rw [evalCircuit.eq_def (C.splice D f),evalCircuit.eq_def D]
  simp only [Circuit.splice,Fin.addCases_right,Gate.eval_map]
  apply congrArg (D.gates i).eval
  funext z
  cases z with
  | inl v =>
    cases hv : f v with
    | inl w => simp [Function.comp_def,hv,refValue]
    | inr j =>
      simp only [Function.comp_apply,Sum.elim_inl,hv,Sum.map_inr,Sum.elim_inr,refValue]
      exact splice_eval_left C D f u j
  | inr j => exact splice_eval_right C D f u ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
termination_by i.val
decreasing_by exact j.isLt

theorem spliceRight_value {A : FinAlg K} (C : Circuit A U) (D : Circuit A V) (f : V → Ref C)
    (u : U → K) (r : Ref D) : refValue (C.splice D f) u (spliceRight C D f r) =
    refValue D (refValue C u ∘ f) r := by
  cases r with
  | inl v => exact spliceLeft_value C D f u _
  | inr i => exact splice_eval_right C D f u i

structure Equation (A : FinAlg K) where
  inputs : Nat
  circuit : Circuit A (Fin inputs)
  lhs : Ref circuit
  rhs : Ref circuit

/-- Group addition and difference may themselves be fixed circuits over the signature. -/
structure AbelianBasis (A : FinAlg K) where
  zero : K
  plus : K → K → K
  minus : K → K → K
  leftZero : ∀ x, plus zero x = x
  rightZero : ∀ x, plus x zero = x
  comm : ∀ x y, plus x y = plus y x
  assoc : ∀ x y z, plus (plus x y) z = plus x (plus y z)
  diffZero : ∀ x y, minus x y = zero ↔ x = y
  addCircuit : Circuit A Bool
  addOut : Ref addCircuit
  diffCircuit : Circuit A Bool
  diffOut : Ref diffCircuit
  addSpec : ∀ u, refValue addCircuit u addOut = plus (u false) (u true)
  diffSpec : ∀ u, refValue diffCircuit u diffOut = minus (u false) (u true)

def InputBlock {A : FinAlg K} : List (Equation A) → Type
  | [] => Empty
  | q :: qs => Sum (Fin q.inputs) (InputBlock qs)

private structure Output (A : FinAlg K) (U : Type) where
  circuit : Circuit A U
  out : Ref circuit

private def emptyCircuit (A : FinAlg K) (U : Type) : Circuit A U := ⟨0,fun i => i.elim0⟩

private def sumOutputs {A : FinAlg K} (G : AbelianBasis A) : (qs : List (Equation A)) → Output A (InputBlock qs)
  | [] => ⟨(emptyCircuit A Empty).push (.const G.zero), .inr (Fin.last _)⟩
  | q :: qs =>
    let tail := sumOutputs G qs
    let E := emptyCircuit A (InputBlock (q::qs))
    let left (i : Fin q.inputs) : Ref E := .inl (.inl i)
    let C := E.splice q.circuit left
    let diff (b : Bool) := spliceRight E q.circuit left (if b then q.rhs else q.lhs)
    let D := C.splice G.diffCircuit diff
    let right (i : InputBlock qs) : Ref D := .inl (.inr i)
    let T := D.splice tail.circuit right
    let add (b : Bool) := if b then spliceRight D tail.circuit right tail.out else
      spliceLeft D tail.circuit right (spliceRight C G.diffCircuit diff G.diffOut)
    ⟨T.splice G.addCircuit add, spliceRight T G.addCircuit add G.addOut⟩

private def difference {A : FinAlg K} (G : AbelianBasis A) (q : Equation A) (x : Fin q.inputs → K) :=
  G.minus (refValue q.circuit x q.lhs) (refValue q.circuit x q.rhs)

private def sumValues {A : FinAlg K} (G : AbelianBasis A) :
    (qs : List (Equation A)) → (InputBlock qs → K) → K
  | [], _ => G.zero
  | q :: qs, x => G.plus (difference G q (x ∘ Sum.inl)) (sumValues G qs (x ∘ Sum.inr))

private theorem sumOutputs_eval {A : FinAlg K} (G : AbelianBasis A) (qs : List (Equation A))
    (x : InputBlock qs → K) :
    refValue (sumOutputs G qs).circuit x (sumOutputs G qs).out = sumValues G qs x := by
  induction qs with
  | nil => exact push_last ..
  | cons q qs ih =>
    simp only [sumOutputs,spliceRight_value,G.addSpec,Function.comp_apply,Bool.false_eq_true,
      ↓reduceIte,spliceLeft_value,G.diffSpec,sumValues]
    exact congrArg (G.plus (difference G q (x ∘ Sum.inl))) (ih (x ∘ Sum.inr))

private theorem sum_zero {A : FinAlg K} (G : AbelianBasis A) (qs : List (Equation A))
    (h : ∀ q ∈ qs, difference G q (fun _ => G.zero) = G.zero) :
    sumValues G qs (fun _ => G.zero) = G.zero := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp h
    exact (congrArg₂Group head (ih rest)).trans (G.leftZero _)
where
  congrArg₂Group {a b c d : K} (ha : a = b) (hc : c = d) :
      G.plus a c = G.plus b d := by rw [ha,hc]

private theorem isolate {A : FinAlg K} (G : AbelianBasis A) (qs : List (Equation A))
    (h0 : ∀ q ∈ qs, difference G q (fun _ => G.zero) = G.zero) :
    (∀ x, sumValues G qs x = G.zero) ↔ ∀ q ∈ qs, ∀ x, difference G q x = G.zero := by
  induction qs with
  | nil => simp [sumValues]
  | cons q qs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp h0
    rw [List.forall_mem_cons]
    constructor
    · intro yes
      constructor
      · intro x
        have hh := yes (Sum.elim x (fun _ => G.zero))
        change G.plus (difference G q x) (sumValues G qs (fun _ => G.zero)) = _ at hh
        simpa only [sum_zero G qs rest,G.rightZero] using hh
      · apply (ih rest).mp
        intro y
        have hh := yes (Sum.elim (fun _ => G.zero) y)
        change G.plus (difference G q (fun _ => G.zero)) (sumValues G qs y) = _ at hh
        simpa only [head,G.leftZero] using hh
    · rintro ⟨h,g⟩ x
      exact (congrArg (fun z => G.plus z _) (h (x ∘ Sum.inl))).trans
        ((G.leftZero _).trans ((ih rest).mpr g (x ∘ Sum.inr)))

structure SingleIdentity (A : FinAlg K) (U : Type) where
  circuit : Circuit A U
  lhs : Ref circuit
  rhs : Ref circuit

private def zeroValue {A : FinAlg K} (G : AbelianBasis A) (q : Equation A) :=
  let v := cachedValues q.circuit (fun _ => G.zero)
  G.minus (v q.lhs) (v q.rhs)

private theorem zeroValue_exact {A : FinAlg K} (G : AbelianBasis A) (q : Equation A) :
    zeroValue G q = difference G q (fun _ => G.zero) := by simp [zeroValue,cachedValues_eq,difference]

private def failedAtZero {A : FinAlg K} [DecidableEq K] (G : AbelianBasis A) (q : Equation A) :=
  decide (zeroValue G q ≠ G.zero)

/-- A failed zero-input test returns the two unequal evaluated outputs as constants. -/
def combineAbelian {A : FinAlg K} [DecidableEq K] (G : AbelianBasis A) (qs : List (Equation A)) :
    SingleIdentity A (InputBlock qs) :=
  match qs.find? (failedAtZero G) with
  | some q =>
    let c := zeroValue G q
    let E := emptyCircuit A (InputBlock qs)
    let C := E.push (.const c)
    ⟨C.push (.const G.zero), oldRef C (.const G.zero) (.inr (Fin.last _)), .inr (Fin.last _)⟩
  | none =>
    let S := sumOutputs G qs
    ⟨S.circuit.push (.const G.zero), oldRef _ _ S.out, .inr (Fin.last _)⟩

private theorem sumOutputs_size {A : FinAlg K} (G : AbelianBasis A) (qs : List (Equation A)) :
    (sumOutputs G qs).circuit.nodes = 1 + (qs.map fun q => q.circuit.nodes).sum +
      (G.addCircuit.nodes + G.diffCircuit.nodes)*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change 0 + q.circuit.nodes + G.diffCircuit.nodes + (sumOutputs G qs).circuit.nodes +
      G.addCircuit.nodes = _
    simp only [ih,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem abelian_single_identity_size {A : FinAlg K} [DecidableEq K] (G : AbelianBasis A)
    (qs : List (Equation A)) :
    (combineAbelian G qs).circuit.nodes ≤ 2 + (qs.map fun q => q.circuit.nodes).sum +
      (G.addCircuit.nodes + G.diffCircuit.nodes)*qs.length := by
  unfold combineAbelian
  split
  · change 2 ≤ _
    omega
  · change (sumOutputs G qs).circuit.nodes + 1 ≤ _
    rw [sumOutputs_size]
    omega

private theorem single_iff {A : FinAlg K} (C : Circuit A U) (r s : Ref C) :
    CEQVSingle C r s ↔ ∀ x, refValue C x r = refValue C x s := by
  simp [CEQVSingle,CEQVList,refValue]

theorem abelian_single_identity_iff {A : FinAlg K} [DecidableEq K] (G : AbelianBasis A)
    (qs : List (Equation A)) :
    (∀ q ∈ qs, CEQVSingle q.circuit q.lhs q.rhs) ↔
    CEQVSingle (combineAbelian G qs).circuit (combineAbelian G qs).lhs (combineAbelian G qs).rhs := by
  have input : (∀ q ∈ qs, CEQVSingle q.circuit q.lhs q.rhs) ↔ ∀ q ∈ qs, ∀ x, difference G q x = G.zero := by
    simp only [single_iff,difference,G.diffZero]
  rw [input,single_iff]
  unfold combineAbelian
  generalize eq : qs.find? (failedAtZero G) = result
  have lastConst (C : Circuit A (InputBlock qs)) (k : K) (x) :
      refValue (C.push (.const k)) x (.inr (Fin.last _)) = k := push_last ..
  cases result with
  | some q =>
    have yes : failedAtZero G q = true := List.find?_some eq
    have h : difference G q (fun _ => G.zero) ≠ G.zero := by simpa only [failedAtZero,zeroValue_exact,decide_eq_true_eq] using yes
    have mem := List.mem_of_find?_eq_some eq
    simp only [old_value,lastConst,zeroValue_exact]
    constructor
    · intro yes
      exact (h (yes q mem _)).elim
    · intro yes
      have w := yes (fun _ => G.zero)
      exact (h w).elim
  | none =>
    have h0 : ∀ q ∈ qs, difference G q (fun _ => G.zero) = G.zero := by
      intro q h
      simpa [failedAtZero,zeroValue_exact] using List.find?_eq_none.mp eq q h
    simp only [old_value,sumOutputs_eval,lastConst]
    exact (isolate G qs h0).symm

/-- Disjoint input blocks for a single input DAG with several output comparisons. -/
def separateEquations {A : FinAlg K} (I : IdentityList A (Fin n)) : List (Equation A) :=
  I.pairs.map (fun p => ⟨n,I.circuit,p.1,p.2⟩)

theorem shared_abelian_single_iff {A : FinAlg K} [DecidableEq K] (G : AbelianBasis A) (I : IdentityList A (Fin n)) :
    let Q := combineAbelian G (separateEquations I)
    I.Valid ↔ CEQVSingle Q.circuit Q.lhs Q.rhs := by
  apply Iff.trans _ (abelian_single_identity_iff G (separateEquations I))
  constructor
  · intro h q hq x p hp
    obtain ⟨pair,inside,rfl⟩ := List.mem_map.mp hq
    obtain rfl := List.mem_singleton.mp hp
    exact h x pair inside
  · intro h x pair hp
    exact h _ (List.mem_map.mpr ⟨pair,hp,rfl⟩) x _ (.head _)

theorem shared_abelian_single_size {A : FinAlg K} [DecidableEq K] (G : AbelianBasis A) (I : IdentityList A (Fin n)) :
    (combineAbelian G (separateEquations I)).circuit.nodes ≤ 2 +
      I.pairs.length*I.circuit.nodes + (G.addCircuit.nodes+G.diffCircuit.nodes)*I.pairs.length := by
  have sum (xs : List (Ref I.circuit × Ref I.circuit)) :
      ((xs.map (fun p => (⟨n,I.circuit,p.1,p.2⟩ : Equation A))).map fun q => q.circuit.nodes).sum = xs.length*I.circuit.nodes := by
    induction xs with
    | nil => simp
    | cons pair xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih,Nat.add_comm]
  simpa only [separateEquations,List.length_map,sum] using abelian_single_identity_size G (separateEquations I)

end QCSPCircuit
