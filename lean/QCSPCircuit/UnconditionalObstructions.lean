import QCSPCircuit.WildcardBridge
import QCSPCircuit.PrimitivePositive

namespace QCSPCircuit

def powerTemplate (B : RelTemplate D) (I : Type) : RelTemplate (I → D) where
  Symbol := B.Symbol
  symbols := B.symbols
  complete := B.complete
  arity := B.arity
  rel i xs := ∀ h, B.rel i (fun j => xs j h)

def Atom.inPower {B : RelTemplate D} (I : Type) : Atom B X → Atom (powerTemplate B I) X
  | .eq x y => .eq x y
  | .rel i args => .rel i args

private theorem atom_power {B : RelTemplate D} (a : Atom B X) (v : X → I → D) :
    (a.inPower I).Holds v ↔ ∀ h, a.Holds (fun x => v x h) := by
  cases a with
  | eq x y => exact ⟨congrFun,funext⟩
  | rel => rfl

def PPRow {B : RelTemplate D} (φ : TwoBlock B U E) (s : U → D) :=
  ∃ e, MatrixHolds φ.atoms (Sum.elim s e)

def powerMatrix {B : RelTemplate D} (φ : TwoBlock B U E) (I : Type) : TwoBlock (powerTemplate B I) U E :=
  ⟨φ.atoms.map (Atom.inPower I)⟩

theorem column_normalization_iff {B : RelTemplate D} (φ : TwoBlock B U E) (s : U → D) :
    PPRow (powerMatrix φ (D → D)) (fun u h => h (s u)) ↔ ∀ h : D → D, PPRow φ (h ∘ s) := by
  have coord (v : E → (D → D) → D) (h : D → D) :
      (fun x => Sum.elim (fun u g => g (s u)) v x h) = Sum.elim (h ∘ s) (fun x => v x h) := by
    funext x; cases x <;> rfl
  constructor
  · rintro ⟨v,hv⟩ h
    refine ⟨fun x => v x h,fun a ha => ?_⟩
    have e := (atom_power a _).mp (hv _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) h
    rwa [coord] at e
  · intro hh
    let v (e : E) (h : D → D) := (hh h).choose e
    refine ⟨v,?_⟩
    intro a ha
    obtain ⟨a,hin,rfl⟩ := List.mem_map.mp (show _ ∈ φ.atoms.map (Atom.inPower (D → D)) from ha)
    apply (atom_power a _).mpr
    intro h
    rw [coord]
    exact (hh h).choose_spec a hin

/-- Closure under an arbitrary family of basic operations. -/
inductive Generated {D I : Type} {arity : I → Nat}
    (ops : (i : I) → (Fin (arity i) → D) → D) (S : D → Prop) : D → Prop
  | generator {x} : S x → Generated ops S x
  | apply (i : I) (v : Fin (arity i) → D) : (∀ j, Generated ops S (v j)) → Generated ops S (ops i v)

def powerOps {arity : I → Nat} (ops : (i : I) → (Fin (arity i) → D) → D) (n : Nat)
    (i : I) (v : Fin (arity i) → Fin n → D) (j : Fin n) := ops i (fun k => v k j)

def powerSet (S : D → Prop) (x : Fin n → D) := ∀ i, S (x i)

theorem subalgebra_power_eq {arity : I → Nat} (ops : (i : I) → (Fin (arity i) → D) → D)
    (idem : ∀ i x, ops i (fun _ => x) = x) (S : D → Prop) (_nonempty : ∃ x, S x)
    (n : Nat) (row : Fin n → D) :
    Generated (powerOps ops n) (powerSet S) row ↔ ∀ j, Generated ops S (row j) := by
  constructor
  · intro h
    induction h with
    | generator h => exact fun i => .generator (h i)
    | apply i v _ ih => exact fun j => .apply i _ (fun k => ih k j)
  · induction n with
    | zero => exact fun _ => .generator (fun i => i.elim0)
    | succ n ih =>
      intro h
      let tail := row ∘ Fin.succ
      have ht : Generated (powerOps ops n) (powerSet S) tail := ih _ (fun i => h i.succ)
      have insert (a : D) (ha : S a) (y : Fin n → D)
          (hy : Generated (powerOps ops n) (powerSet S) y) :
          Generated (powerOps ops (n+1)) (powerSet S) (Fin.cases a y) := by
        induction hy with
        | generator hs => exact .generator (Fin.cases ha (fun j => hs j))
        | apply i vs _ hy =>
          have eq : powerOps ops (n+1) i (fun k => Fin.cases a (vs k)) =
              Fin.cases a (powerOps ops n i vs) := by
            apply funext
            exact Fin.cases (idem i a) (fun _ => rfl)
          rw [← eq]
          exact .apply i _ hy
      have build (a : D) (ha : Generated ops S a) :
          Generated (powerOps ops (n+1)) (powerSet S) (Fin.cases a tail) := by
        induction ha with
        | generator hs => exact insert _ hs tail ht
        | apply i v _ hy =>
          have eq : powerOps ops (n+1) i (fun k => Fin.cases (v k) tail) =
              Fin.cases (ops i v) tail := by
            apply funext
            exact Fin.cases rfl (fun j => idem i (tail j))
          rw [← eq]
          exact .apply i _ hy
      have eq : Fin.cases (row 0) tail = row := funext (Fin.cases rfl (fun _ => rfl))
      exact eq ▸ build _ (h 0)

inductive B4Symbol | andGate | naeGate | accept | pin (x : Fin 4)

def strictGateAt [DecidableEq D] (a c : D) (x : Fin n → D) (z ordinary : D) : Prop :=
  if ∃ i, x i = a then z = a else (∃ i, x i = c) ∨ z = ordinary

abbrev strictGate {n : Nat} (x : Fin n → Fin 4) (z ordinary : Fin 4) := strictGateAt 3 2 x z ordinary

def B4 : RelTemplate (Fin 4) where
  Symbol := B4Symbol
  symbols := [.andGate,.naeGate,.accept] ++ List.ofFn .pin
  complete i := by cases i <;> simp <;> decide +revert
  arity
    | .andGate => 3
    | .naeGate => 4
    | _ => 1
  rel
    | .andGate, x => strictGate (n := 2) (x ∘ Fin.succ) (x 0)
        (if x 1 ≠ 0 ∧ x 2 ≠ 0 then 1 else 0)
    | .naeGate, x => strictGate (n := 3) (x ∘ Fin.succ) (x 0)
        (if x 1 = x 2 ∧ x 2 = x 3 then 0 else 1)
    | .accept, x => x 0 ≠ 1
    | .pin c, x => x 0 = c

def gStable [DecidableEq D] (a c x y : D) := if x = a ∨ y ≠ c then x else c
def fStable [DecidableEq D] (a c x y z : D) := if x = y ∨ (y = a ∧ z = a) then x else c

def Preserves₃ (B : RelTemplate D) (t : D → D → D → D) := ∀ i x y z,
  B.rel i x → B.rel i y → B.rel i z → B.rel i (fun j => t (x j) (y j) (z j))

/-- The strict-marker lift. The ordinary operation is consulted only on inputs avoiding both markers. -/
private def strictLift [DecidableEq D] (a c : D) (f : (Fin n → D) → D) (x : Fin n → D) (z : D) :=
  strictGateAt a c x z (f x)

private theorem strict_polys [DecidableEq D] (a c : D) (ac : a ≠ c) (f : (Fin n → D) → D)
    (hf : ∀ x, f x ≠ c) (x y z : Fin n → D) (u v w : D)
    (hx : strictLift a c f x u) (hy : strictLift a c f y v) (hz : strictLift a c f z w) :
    strictLift a c f (fun i => stableAt a c (x i) (y i)) (stableAt a c u v) ∧
    strictLift a c f (fun i => gStable a c (x i) (y i)) (gStable a c u v) ∧
    strictLift a c f (fun i => fStable a c (x i) (y i) (z i)) (fStable a c u v w) := by
  have three (t : Fin n → D) (b : D) (h : strictLift a c f t b) (i) (he : t i = a) : b = a := by
    simpa [strictLift,strictGateAt,show ∃ j, t j = a from ⟨i,he⟩] using h
  have ordinary (t : Fin n → D) (b : D) (h : strictLift a c f t b)
      (ht : ∀ i, t i ≠ c ∧ t i ≠ a) : b = f t := by
    simpa [strictLift,strictGateAt,fun i => (ht i).1,fun i => (ht i).2] using h
  have reduce (t : Fin n → D) (b : D) (E : ∀ i, t i = a → b = a)
      (O : (∀ i, t i ≠ c ∧ t i ≠ a) → b = f t) : strictLift a c f t b := by
    unfold strictLift strictGateAt
    split
    · obtain ⟨i,e⟩ := ‹∃ i, t i = a›
      exact E _ e
    · by_cases q : ∃ i, t i = c
      · exact Or.inl q
      · exact Or.inr (O (fun i => ⟨fun e => q ⟨i,e⟩,fun e => ‹¬∃ i, t i = a› ⟨i,e⟩⟩))
  refine ⟨reduce _ _ ?_ ?_, reduce _ _ ?_ ?_, reduce _ _ ?_ ?_⟩
  · intro i h
    have e : x i = a ∧ y i = a := by unfold stableAt at h; split at h <;> grind
    simp [stableAt,three x u hx i e.1,three y v hy i e.2]
  · intro h
    have he (i) : (x i = y i ∨ y i = a) ∧ x i ≠ c ∧ x i ≠ a := by
      have p := h i
      unfold stableAt at p
      split at p <;> grind
    have e : (fun i => stableAt a c (x i) (y i)) = x := funext fun i => by simp [stableAt,(he i).1]
    have ux := ordinary x u hx (fun i => (he i).2)
    rw [e]
    by_cases same : x = y
    · subst y
      simp [stableAt,ux,ordinary x v hy (fun i => (he i).2)]
    · have ex : ∃ i, x i ≠ y i := Classical.byContradiction fun no =>
        same (funext fun i => Classical.byContradiction fun ne => no ⟨i,ne⟩)
      obtain ⟨i,ne⟩ := ex
      simp [stableAt,three y v hy i ((he i).1.resolve_left ne),ux]
  · intro i h
    have e : x i = a := by unfold gStable at h; split at h <;> grind
    simp [gStable,three x u hx i e]
  · intro h
    have he (i) : y i ≠ c ∧ x i ≠ c ∧ x i ≠ a := by
      have p := h i
      unfold gStable at p
      split at p <;> grind
    have e : (fun i => gStable a c (x i) (y i)) = x := funext fun i => by simp [gStable,(he i).1]
    have vn : v ≠ c := by
      by_cases yes : ∃ i, y i = a
      · obtain ⟨i,hi⟩ := yes
        exact (three y v hy i hi) ▸ ac
      · have eq := ordinary y v hy (fun i => ⟨(he i).1,fun e => yes ⟨i,e⟩⟩)
        exact eq ▸ hf y
    rw [e]
    simpa [gStable,vn] using ordinary x u hx (fun i => (he i).2)
  · intro i h
    have e : x i = a ∧ y i = a := by unfold fStable at h; split at h <;> grind
    simp [fStable,three x u hx i e.1,three y v hy i e.2]
  · intro h
    have he (i) : (x i = y i ∨ (y i = a ∧ z i = a)) ∧ x i ≠ c ∧ x i ≠ a := by
      have p := h i
      unfold fStable at p
      split at p <;> grind
    have eq : (fun i => fStable a c (x i) (y i) (z i)) = x :=
      funext fun i => by simp [fStable,(he i).1]
    rw [eq]
    have ux := ordinary x u hx (fun i => (he i).2)
    by_cases same : x = y
    · subst y
      simp [fStable,ux,ordinary x v hy (fun i => (he i).2)]
    · have ex : ∃ i, x i ≠ y i := Classical.byContradiction fun no =>
        same (funext fun i => Classical.byContradiction fun ne => no ⟨i,ne⟩)
      obtain ⟨i,ne⟩ := ex
      obtain ⟨ey,ez⟩ := (he i).1.resolve_left ne
      simp [fStable,three y v hy i ey,three z w hz i ez,ux]

theorem b4_preserves_s_g_f :
    Preserves B4 (stableAt 3 2) ∧ Preserves B4 (gStable 3 2) ∧
    Preserves₃ B4 (fStable 3 2) ∧ Preserves B4 (flatAt 2) := by
  have both (i : B4Symbol) (x y z : Fin (B4.arity i) → Fin 4) (hx : B4.rel i x)
      (hy : B4.rel i y) (hz : B4.rel i z) :
      B4.rel i (fun j => stableAt 3 2 (x j) (y j)) ∧
      B4.rel i (fun j => gStable 3 2 (x j) (y j)) ∧
      B4.rel i (fun j => fStable 3 2 (x j) (y j) (z j)) := by
    cases i with
    | andGate =>
      let f (v : Fin 2 → Fin 4) : Fin 4 := if v 0 ≠ 0 ∧ v 1 ≠ 0 then 1 else 0
      exact strict_polys (3 : Fin 4) 2 (by decide) f (fun _ => by unfold f; split <;> decide)
        (x ∘ Fin.succ) (y ∘ Fin.succ) (z ∘ Fin.succ) _ _ _ hx hy hz
    | naeGate =>
      let f (v : Fin 3 → Fin 4) : Fin 4 := if v 0 = v 1 ∧ v 1 = v 2 then 0 else 1
      exact strict_polys (3 : Fin 4) 2 (by decide) f (fun _ => by unfold f; split <;> decide)
        (x ∘ Fin.succ) (y ∘ Fin.succ) (z ∘ Fin.succ) _ _ _ hx hy hz
    | accept =>
      change x (0 : Fin 1) ≠ 1 at hx
      change stableAt 3 2 _ _ ≠ 1 ∧ gStable 3 2 _ _ ≠ 1 ∧ fStable 3 2 _ _ _ ≠ 1
      unfold stableAt gStable fStable
      grind
    | pin c =>
      change x (0 : Fin 1) = c at hx
      change y (0 : Fin 1) = c at hy
      change z (0 : Fin 1) = c at hz
      change stableAt 3 2 _ _ = c ∧ gStable 3 2 _ _ = c ∧ fStable 3 2 _ _ _ = c
      rw [hx,hy,hz]
      simp [stableAt,gStable,fStable]
      grind
  have ps : Preserves B4 (stableAt 3 2) := fun i x y hx hy => (both i x y y hx hy hy).1
  refine ⟨ps, fun i x y hx hy => (both i x y y hx hy hy).2.1,
    fun i x y z hx hy hz => (both i x y z hx hy hz).2.2,?_⟩
  intro i x y hx hy
  have hh := ps i x _ hx (ps i y x hy hx)
  have rep := (stableAt_hypotheses (3 : Fin 4) 2 (by decide)).2.2
  simpa only [← rep] using hh


private def three (a b c : X) : Fin 3 → X := Fin.cases a (Fin.cases b (fun _ => c))
private def four (a b c d : X) : Fin 4 → X := Fin.cases a (three b c d)

private abbrev Signal (B : RelTemplate D) (V : Type) := PP B (Option V)
private def admits {B : RelTemplate D} (s : Signal B V) (u : V → D) (d : D) :=
  s.eval (fun t => t.elim d u)

private def lhsPort : Option V → Option (Option (Option V))
  | none => some none
  | some v => some (some (some v))

private def rhsPort : Option V → Option (Option (Option V))
  | none => none
  | some v => some (some (some v))

private def binarySignal {B : RelTemplate D} (gate : Atom B (Fin 3)) (s t : Signal B V) : Signal B V :=
  .bind (.bind ((s.rename lhsPort).and ((t.rename rhsPort).and
    (.atom (gate.rename (three (some (some none)) (some none) none))))))

private theorem binarySignal_iff {B : RelTemplate D} (gate : Atom B (Fin 3)) (s t : Signal B V)
    (u : V → D) (d : D) :
    admits (binarySignal gate s t) u d ↔ ∃ a b,
      admits s u a ∧ admits t u b ∧ gate.Holds (three d a b) := by
  unfold admits binarySignal
  simp only [PP.eval,PP.eval_rename,Atom.rename_holds]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  let val (i : Option (Option (Option V))) :=
    i.elim b (fun j => j.elim a (fun k => k.elim d u))
  have hl : val ∘ lhsPort = fun y => y.elim a u := by funext j; cases j <;> rfl
  have hr : val ∘ rhsPort = fun y => y.elim b u := by funext j; cases j <;> rfl
  have hg : val ∘ three (some (some none)) (some none) none = three d a b := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  change s.eval (val ∘ lhsPort) ∧ t.eval (val ∘ rhsPort) ∧ gate.Holds (val ∘ _) ↔ _
  rw [hl,hr,hg]

private def b4And : Atom B4 (Fin 3) := .rel .andGate id
private def b4One : Signal B4 V := .atom (.rel (.pin 1) (fun _ => none))
private def b4Accept (s : Signal B4 V) : PP B4 V :=
  .bind (s.and (.atom (.rel .accept (fun _ => none))))

private def flag (S : Fin 4 → Prop) (good : Prop) :=
  (good → ∀ d, S d → d = 1) ∧ ∃ d, S d ∧ d ≠ 2 ∧ (d = 1 ↔ good)

private theorem flag_and {S T : Fin 4 → Prop} (hs : flag S p) (ht : flag T q) :
    flag (fun d => ∃ a b, S a ∧ T b ∧ b4And.Holds (three d a b)) (p ∧ q) := by
  have forced : ∀ d, b4And.Holds (three d 1 1) → d = 1 := by
    have e : ∀ d : Fin 4, strictGate (n := 2) (three d 1 1 ∘ Fin.succ) d (1 : Fin 4) → d = 1 := by
      unfold strictGate strictGateAt; decide +kernel
    exact e
  constructor
  · rintro ⟨hp,hq⟩ d ⟨a,b,ha,hb,hg⟩
    rw [hs.1 hp a ha,ht.1 hq b hb] at hg
    exact forced d hg
  · obtain ⟨a,ha,an,ap⟩ := hs.2
    obtain ⟨b,hb,bn,bq⟩ := ht.2
    have data : ∀ a b : Fin 4, a ≠ 2 → b ≠ 2 → ∃ d : Fin 4,
        strictGate (n := 2) (three d a b ∘ Fin.succ) d (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) ∧
        d ≠ 2 ∧ (d = 1 ↔ a = 1 ∧ b = 1) := by
      unfold strictGate strictGateAt; decide +kernel
    obtain ⟨d,hg,hd,e⟩ := data a b an bn
    exact ⟨d,⟨a,b,ha,hb,hg⟩,hd,e.trans (and_congr ap bq)⟩

private def andList : List (Signal B4 V) → Signal B4 V
  | [] => b4One
  | s :: ss => binarySignal b4And s (andList ss)

private theorem accepts_iff (s : Signal B4 V) (u : V → Fin 4) (h : flag (admits s u) p) :
    (b4Accept s).eval u ↔ ¬p := by
  constructor
  · rintro ⟨d,hs,hd⟩ hp
    exact hd (h.1 hp _ hs)
  · intro no
    obtain ⟨d,hd,_,eq⟩ := h.2
    exact ⟨d,hd,fun e => no (eq.mp e)⟩

structure Triple (V : Type) where
  a : V
  b : V
  c : V

private def naeSignal (e : Triple V) : Signal B4 V :=
  .atom (.rel .naeGate (four none (some e.a) (some e.b) (some e.c)))

private def OrdinaryNAE (a b c : Fin 4) :=
  a.val < 2 ∧ b.val < 2 ∧ c.val < 2 ∧ ¬(a = b ∧ b = c)

private theorem nae_flag (e : Triple V) (u : V → Fin 4) :
    flag (admits (naeSignal e) u) (OrdinaryNAE (u e.a) (u e.b) (u e.c)) := by
  let S (a b c d : Fin 4) := strictGate (three a b c) d (if a = b ∧ b = c then 0 else 1)
  have finite : ∀ a b c : Fin 4, flag (S a b c) (OrdinaryNAE a b c) := by
    unfold flag S OrdinaryNAE strictGate strictGateAt
    decide +kernel
  have eq : admits (naeSignal e) u = S (u e.a) (u e.b) (u e.c) := by
    funext d
    change strictGate _ _ _ = strictGate _ _ _
    apply congrArg (fun v => strictGate v d (if u e.a = u e.b ∧ u e.b = u e.c then 0 else 1))
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  rw [eq]
  exact finite ..

private theorem fold_flags (l : List X) (leaf : X → Signal B4 V) (u : V → Fin 4)
    (P : X → Prop) (hf : ∀ x, flag (admits (leaf x) u) (P x)) :
    flag (admits (andList (l.map leaf)) u) (∀ x ∈ l, P x) := by
  induction l with
  | nil => exact ⟨fun _ _ e => e,⟨1,rfl,by decide,by simp⟩⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons]
    exact (funext (fun d => propext (binarySignal_iff b4And (leaf x) (andList (xs.map leaf)) u d))).symm ▸
      flag_and (hf x) ih

def hypergraphPP (edges : List (Triple V)) := b4Accept (andList (edges.map naeSignal))

private theorem hypergraph_eval (edges : List (Triple V)) (u : V → Fin 4) :
    (hypergraphPP edges).eval u ↔ ¬∀ e ∈ edges, OrdinaryNAE (u e.a) (u e.b) (u e.c) :=
  accepts_iff _ _ (fold_flags edges naeSignal u _ (fun e => nae_flag e u))

def TwoColourable (edges : List (Triple V)) := ∃ f : V → Bool,
  ∀ e ∈ edges, ¬(f e.a = f e.b ∧ f e.b = f e.c)

theorem b4_coNAE3SAT_reduction (edges : List (Triple V)) :
    ¬TwoColourable edges ↔ TwoBlockFull (hypergraphPP edges).flatten.body := by
  constructor
  · intro no u
    apply ((hypergraphPP edges).flatten_exact u).mp
    apply (hypergraph_eval edges u).mpr
    intro proper
    apply no
    refine ⟨fun i => decide (u i = 1),?_⟩
    intro e he hh
    obtain ⟨ha,hb,hc,ne⟩ := proper e he
    have inj (x y : Fin 4) (xa : x.val < 2) (ya : y.val < 2)
        (eq : decide (x = 1) = decide (y = 1)) : x = y := by
      revert x y
      decide
    exact ne ⟨inj _ _ ha hb hh.1,inj _ _ hb hc hh.2⟩
  · rintro yes ⟨f,hf⟩
    let u (v : V) : Fin 4 := if f v then 1 else 0
    apply (hypergraph_eval edges u).mp (((hypergraphPP edges).flatten_exact u).mpr (yes u))
    intro e he
    have localData : ∀ a b c : Bool, ¬(a = b ∧ b = c) →
        OrdinaryNAE (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) := by
      unfold OrdinaryNAE; decide
    exact localData _ _ _ (hf e he)

private theorem fold_size (xs : List X) (leaf : X → Signal B4 V) (n : Nat)
    (hf : ∀ x, (leaf x).size = n) :
    (andList (xs.map leaf)).size = 1 + (n+1)*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,andList,binarySignal,PP.size,PP.size_rename,hf,ih,List.length_cons,Nat.mul_succ]
    omega

theorem b4_coNAE3SAT_size (edges : List (Triple V)) :
    (hypergraphPP edges).flatten.body.atoms.length = 2 + 2*edges.length := by
  rw [PP.flatten_size]
  change (andList (edges.map naeSignal)).size + 1 = _
  rw [fold_size edges naeSignal 1 (fun _ => rfl)]
  omega

private def bit4 (x : Bool) : Fin 4 := if x then 1 else 0

private def matchSignal (i : V) (w : Bool) : Signal B4 V := .bind
  ((PP.atom (B := B4) (.rel (.pin (bit4 (!w))) (fun _ => none))).and
    (.atom (.rel .naeGate (four (some none) (some (some i)) none none))))

private theorem match_flag (i : V) (b : Bool) (u : V → Fin 4) :
    flag (admits (matchSignal i b) u) (u i = bit4 b) := by
  let c := bit4 (!b)
  let vals : Fin 3 → Fin 4 := three (u i) c c
  let e : Triple (Fin 3) := ⟨0,1,2⟩
  have same : admits (matchSignal i b) u = admits (naeSignal e) vals := by
    funext d
    apply propext
    constructor
    · rintro ⟨x,hp,hx⟩
      change x = c at hp
      subst x
      change strictGate (n := 3) _ _ _ at hx
      change strictGate (n := 3) _ _ _
      apply Eq.mp _ hx
      apply congrArg (fun t => strictGate t d (if u i = c ∧ c = c then 0 else 1))
      funext j
      exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) j
    · intro h
      refine ⟨c,rfl,?_⟩
      change strictGate (n := 3) _ _ _ at h
      change strictGate (n := 3) _ _ _
      apply Eq.mp _ h
      apply congrArg (fun t => strictGate t d (if u i = c ∧ c = c then 0 else 1))
      funext j
      exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) j
  have which : ∀ (x : Fin 4) (w : Bool), OrdinaryNAE x (bit4 (!w)) (bit4 (!w)) ↔ x = bit4 w := by
    unfold OrdinaryNAE bit4; decide
  rw [same,← which (u i) b]
  exact nae_flag e vals

def singleHolePP (w : Fin n → Bool) :=
  b4Accept (andList ((List.finRange n).map fun i => matchSignal i (w i)))

theorem b4_single_hole_EGP (w : Fin n → Bool) (u : Fin n → Fin 4) :
    PPRow (singleHolePP w).flatten.body u ↔ u ≠ bit4 ∘ w := by
  apply ((singleHolePP w).flatten_exact u).symm.trans
  apply (accepts_iff _ _ (fold_flags _ (fun i => matchSignal i (w i)) u
    (fun i => u i = bit4 (w i)) (fun i => match_flag i (w i) u))).trans
  simp only [List.mem_finRange,forall_const]
  exact not_congr ⟨funext,congrFun⟩

theorem b4_single_hole_size (w : Fin n → Bool) : (singleHolePP w).flatten.body.atoms.length = 2 + 3*n := by
  rw [PP.flatten_size]
  change (andList _).size + 1 = _
  rw [fold_size _ _ 2 (fun _ => rfl),List.length_finRange]
  omega


inductive ColourOp | both | either | equal deriving DecidableEq

private def colourBit (hq : 2 ≤ q) (b : Bool) : Fin q := if b then ⟨1,by omega⟩ else ⟨0,by omega⟩

private def colourTest (op : ColourOp) (a b : Fin q) : Bool := match op with
  | .both => decide (a.val ≠ 0 ∧ b.val ≠ 0)
  | .either => decide (a.val ≠ 0 ∨ b.val ≠ 0)
  | .equal => decide (a = b ∧ a.val ≠ 0)

def ColourAlg (hq : 2 ≤ q) : FinAlg (Fin q) where
  Sym := ColourOp
  ops := [.both,.either,.equal]
  complete i := by cases i <;> simp
  arity _ := 2
  op i x := colourBit hq (colourTest i (x 0) (x 1))

abbrev Bq (hq : 2 ≤ q) := W (ColourAlg hq)

private def colourTable (hq : 2 ≤ q) (op : ColourOp) (z x y : Option (Fin q)) :=
  ∀ a b, x = some a → y = some b → z = some (colourBit hq (colourTest op a b))

private def colourAtom (hq : 2 ≤ q) (op : ColourOp) : Atom (Bq hq) (Fin 3) := .rel (.inl op) id

private theorem colourTable_iff (hq : 2 ≤ q) (op : ColourOp) (z x y : Option (Fin q)) :
    (colourAtom hq op).Holds (three z x y) ↔ colourTable hq op z x y := by
  constructor
  · intro h a b ha hb
    exact h (Fin.cases a (fun _ => b)) (Fin.cases ha (fun i => by exact Fin.cases hb (fun j => j.elim0) i))
  · intro h v hv
    exact h (v (0 : Fin 2)) (v (1 : Fin 2)) (hv (0 : Fin 2)) (hv (1 : Fin 2))

private theorem erased_colour (hq : 2 ≤ q) (op : ColourOp) (a b a' b' : Fin q)
    (ha : a' = a ∨ a'.val = 0) (hb : b' = b ∨ b'.val = 0) :
    colourBit hq (colourTest op a' b') = colourBit hq (colourTest op a b) ∨
    colourBit hq (colourTest op a' b') = colourBit hq false := by
  have lift : colourTest op a' b' = true → colourTest op a b = true := by
    cases op <;> simp [colourTest] <;> grind
  cases hx : colourTest op a' b' with
  | false => exact Or.inr rfl
  | true => simp [lift hx]

theorem bq_preserves_flatMeet_and_s0 (hq : 2 ≤ q) :
    Preserves (Bq hq) flatMeet ∧ Preserves (Bq hq) (stableAt (some (colourBit hq false)) none) := by
  refine ⟨(wildcard_preserves_flatMeet_and_p (ColourAlg hq)).1,?_⟩
  intro sym x y hx hy
  rcases sym with op | pin
  · intro v hv
    let erase := colourBit hq false
    have input (i : Fin 2) : x i.succ = some (v i) ∧
        ∃ b, y i.succ = some b ∧ (b = v i ∨ b.val = 0) := by
      have e := hv i
      change stableAt (some erase) none (x i.succ) (y i.succ) = some (v i) at e
      unfold stableAt at e
      split at e
      next h =>
        refine ⟨e,?_⟩
        rcases h with eq | eq
        · exact ⟨_,eq.symm.trans e,Or.inl rfl⟩
        · exact ⟨_,eq,Or.inr rfl⟩
      next => contradiction
    let w (i : Fin 2) := (input i).2.choose
    have xval := hx v (fun i => (input i).1)
    have yval := hy w (fun i => (input i).2.choose_spec.1)
    change stableAt (some erase) none (x (0 : Fin 3)) (y (0 : Fin 3)) = some (colourBit hq (colourTest op (v (0 : Fin 2)) (v (1 : Fin 2))))
    change x (0 : Fin 3) = some (colourBit hq (colourTest op (v (0 : Fin 2)) (v (1 : Fin 2)))) at xval
    change y (0 : Fin 3) = some (colourBit hq (colourTest op (w 0) (w 1))) at yval
    rw [xval,yval]
    have e := erased_colour hq op (v (0 : Fin 2)) (v (1 : Fin 2)) (w 0) (w 1) (input 0).2.choose_spec.2 (input 1).2.choose_spec.2
    change stableAt (some erase) none (some (colourBit hq (colourTest op (v (0 : Fin 2)) (v (1 : Fin 2)))))
      (some (colourBit hq (colourTest op (w 0) (w 1)))) = _
    rcases e with e | e <;> simp [e,stableAt,erase]
  · change x (0 : Fin 1) = pin at hx
    change y (0 : Fin 1) = pin at hy
    change stableAt _ _ (x (0 : Fin 1)) (y (0 : Fin 1)) = pin
    simp [hx,hy,stableAt]

private def markBit (hq : 2 ≤ q) (low pass : Bool) := some (colourBit hq (low == pass))

private def passFlag (hq : 2 ≤ q) (low : Bool) (S : Option (Fin q) → Prop) (P : Prop) :=
  (P → ∀ d, S d → d = markBit hq low true) ∧
  ∃ b : Bool, S (markBit hq low b) ∧ (b = true ↔ P)

private def leafGate (low : Bool) : ColourOp := if low then .either else .equal
private def foldGate (low : Bool) : ColourOp := if low then .both else .either

private def edgePass (low : Bool) (x y : Option (Fin q)) :=
  ∃ a b, x = some a ∧ y = some b ∧ colourTest (leafGate low) a b = low

private def colourEdge (hq : 2 ≤ q) (low : Bool) (e : V × V) : Signal (Bq hq) V :=
  .atom (.rel (.inl (leafGate low)) (three none (some e.1) (some e.2)))

private theorem edgeFlag (hq : 2 ≤ q) (low : Bool) (e : V × V) (u : V → Option (Fin q)) :
    passFlag hq low (admits (colourEdge hq low e) u) (edgePass low (u e.1) (u e.2)) := by
  have tab (d) : admits (colourEdge hq low e) u d ↔
      colourTable hq (leafGate low) d (u e.1) (u e.2) := by
    apply Iff.trans _ (colourTable_iff ..)
    apply Iff.of_eq
    change WildGate _ _ _ = WildGate _ _ _
    apply congrArg (fun args => WildGate ((ColourAlg hq).op (leafGate low)) args d)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
  constructor
  · rintro ⟨a,b,ea,eb,ok⟩ d hd
    have s := (tab d).mp hd a b ea eb
    rw [s,ok]
    cases low <;> rfl
  · cases ea : u e.1 with
    | none => exact ⟨false,(tab _).mpr (by simp [colourTable,ea]),by simp [edgePass]⟩
    | some a =>
      cases eb : u e.2 with
      | none => exact ⟨false,(tab _).mpr (by simp [colourTable,eb]),by simp [edgePass]⟩
      | some b =>
        let z := colourTest (leafGate low) a b
        refine ⟨low == z,(tab _).mpr ?_,?_⟩
        · intro a' b' aa bb
          have eq1 := Option.some.inj (ea.symm.trans aa)
          have eq2 := Option.some.inj (eb.symm.trans bb)
          subst a'; subst b'
          change some (colourBit hq (low == (low == z))) = some (colourBit hq z)
          cases low <;> cases z <;> rfl
        · simp only [edgePass,Option.some.injEq,beq_iff_eq]
          exact ⟨fun t => ⟨a,b,rfl,rfl,t.symm⟩,by rintro ⟨_,_,rfl,rfl,t⟩; exact t.symm⟩

private theorem combineBits (hq : 2 ≤ q) (low b c : Bool) :
    colourBit hq (colourTest (foldGate low) (colourBit hq (low == b)) (colourBit hq (low == c))) =
    colourBit hq (low == (b && c)) := by cases low <;> cases b <;> cases c <;> rfl

private theorem foldFlag (hq : 2 ≤ q) (low : Bool) (s t : Signal (Bq hq) V) (u : V → Option (Fin q))
    (hs : passFlag hq low (admits s u) P) (ht : passFlag hq low (admits t u) Q) :
    passFlag hq low (admits (binarySignal (colourAtom hq (foldGate low)) s t) u) (P ∧ Q) := by
  let gate := colourAtom hq (foldGate low)
  constructor
  · rintro ⟨hp,hq'⟩ d hd
    obtain ⟨a,b,ha,hb,hg⟩ := (binarySignal_iff gate s t u d).mp hd
    rw [hs.1 hp a ha,ht.1 hq' b hb] at hg
    exact ((colourTable_iff ..).mp hg _ _ rfl rfl).trans (congrArg some (combineBits hq low true true))
  · obtain ⟨b,hb,eb⟩ := hs.2
    obtain ⟨c,hc,ec⟩ := ht.2
    refine ⟨b && c,(binarySignal_iff gate s t u _).mpr ⟨_,_,hb,hc,(colourTable_iff ..).mpr ?_⟩,?_⟩
    · intro a d ea ed
      obtain rfl := Option.some.inj ea
      obtain rfl := Option.some.inj ed
      exact congrArg some (combineBits hq low b c).symm
    · simp [Bool.and_eq_true,eb,ec]

private def colourChain (hq : 2 ≤ q) (low : Bool) : List (V × V) → Signal (Bq hq) V
  | [] => .atom (.rel (.inr (markBit hq low true)) (fun _ => none))
  | e :: es => binarySignal (colourAtom hq (foldGate low)) (colourEdge hq low e) (colourChain hq low es)

private theorem chainFlag (hq : 2 ≤ q) (low : Bool) (es : List (V × V)) (u : V → Option (Fin q)) :
    passFlag hq low (admits (colourChain hq low es) u) (∀ e ∈ es, edgePass low (u e.1) (u e.2)) := by
  induction es with
  | nil => exact ⟨fun _ _ h => h,⟨true,rfl,by simp⟩⟩
  | cons e es ih => rw [List.forall_mem_cons]; exact foldFlag hq low _ _ _ (edgeFlag hq low e u) ih

def colourGraphPP (hq : 2 ≤ q) (es : List (V × V)) : PP (Bq hq) V :=
  .bind (.bind (((colourChain hq true es).rename (fun t => t.elim (some none) (fun v => some (some v)))).and
    (((colourChain hq false es).rename (fun t => t.elim none (fun v => some (some v)))).and
      (.atom (.rel (.inl .both) (three (some none) (some none) none))))))

private theorem graph_eval (hq : 2 ≤ q) (es : List (V × V)) (u : V → Option (Fin q)) :
    (colourGraphPP hq es).eval u ↔
    ∃ l r, admits (colourChain hq true es) u l ∧ admits (colourChain hq false es) u r ∧ colourTable hq .both l l r := by
  unfold colourGraphPP
  simp only [PP.eval,PP.eval_rename]
  apply exists_congr
  intro l
  apply exists_congr
  intro r
  let val (v : Option (Option V)) := v.elim r (fun x => x.elim l u)
  have a : val ∘ (fun t : Option V => t.elim (some none) (fun v => some (some v))) = fun t => t.elim l u := by
    funext t; cases t <;> rfl
  have b : val ∘ (fun t : Option V => t.elim none (fun v => some (some v))) = fun t => t.elim r u := by
    funext t; cases t <;> rfl
  change (colourChain ..).eval (val ∘ _) ∧ (colourChain ..).eval (val ∘ _) ∧ _ ↔ _
  rw [a,b]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply Iff.trans _ (colourTable_iff hq .both l l r)
  apply Iff.of_eq
  change WildGate _ _ _ = WildGate _ _ _
  apply congrArg (fun args => WildGate ((ColourAlg hq).op .both) args l)
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i

def ProperEdge (a b : Option (Fin q)) := ∃ x y, a = some x ∧ b = some y ∧ x ≠ y

private theorem proper_edge_iff (a b : Option (Fin q)) :
    ProperEdge a b ↔ edgePass true a b ∧ edgePass false a b := by
  cases a <;> cases b <;> simp [ProperEdge,edgePass,leafGate,colourTest] <;> grind [Fin.ext]

theorem bq_graph_exact_holes (hq : 2 ≤ q) (es : List (V × V)) (u : V → Option (Fin q)) :
    ¬ PPRow (colourGraphPP hq es).flatten.body u ↔ ∀ e ∈ es, ProperEdge (u e.1) (u e.2) := by
  classical
  have l := chainFlag hq true es u
  have r := chainFlag hq false es u
  rw [show PPRow (colourGraphPP hq es).flatten.body u ↔ _ from ((colourGraphPP hq es).flatten_exact u).symm,graph_eval]
  have ok (b c : Bool) : colourTable hq .both (markBit hq true b) (markBit hq true b) (markBit hq false c) ↔
      ¬ (b = true ∧ c = true) := by
    cases b <;> cases c <;> simp [colourTable,markBit,colourBit,colourTest]
  constructor
  · intro no e he
    obtain ⟨b,hb,eb⟩ := l.2
    obtain ⟨c,hc,ec⟩ := r.2
    have both : b = true ∧ c = true := Classical.byContradiction fun hn => no ⟨_,_,hb,hc,(ok b c).mpr hn⟩
    exact (proper_edge_iff ..).mpr ⟨eb.mp both.1 e he,ec.mp both.2 e he⟩
  · rintro h ⟨a,b,ha,hb,tab⟩
    rw [l.1 (fun e he => ((proper_edge_iff ..).mp (h e he)).1) _ ha,
      r.1 (fun e he => ((proper_edge_iff ..).mp (h e he)).2) _ hb] at tab
    exact (ok true true).mp tab ⟨rfl,rfl⟩

theorem bq_graph_size (hq : 2 ≤ q) (es : List (V × V)) :
    (colourGraphPP hq es).flatten.body.atoms.length = 3 + 4*es.length := by
  have size (low : Bool) : (colourChain hq low es).size = 1 + 2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [colourChain,binarySignal,PP.size,PP.size_rename,colourEdge,ih]; omega
  rw [PP.flatten_size]
  simp [colourGraphPP,PP.size,PP.size_rename,size]; omega

theorem bq_clique_min_support (hq : 2 ≤ q) (es : List (Fin q × Fin q))
    (clique : ∀ i j, i ≠ j → (i,j) ∈ es) (s : Fin q → Option (Fin q))
    (fails : ¬ PPRow (powerMatrix (colourGraphPP hq es).flatten.body (Option (Fin q) → Option (Fin q))) (fun u h => h (s u))) :
    ∀ i j, s i = s j → i = j := by
  classical
  rw [column_normalization_iff] at fails
  obtain ⟨h,bad⟩ := Classical.not_forall.mp fails
  have proper := (bq_graph_exact_holes hq es _).mp bad
  intro i j same
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,y,hx,hy,nxy⟩ := proper (i,j) (clique i j ne)
  exact nxy (Option.some.inj ((hx.symm.trans (congrArg h same)).trans hy))


/-- Two distinct new points extend the ordinary carrier. -/
abbrev LiftDom (k : Nat) := Option (Option (Fin k))

inductive LiftSym (S D : Type) | test (s : S) | same | both | accept | pin (v : D)

private def ordinaryValue (x : Fin k) : LiftDom k := some (some x)
private def decodeOrd (z : Fin k) (x : LiftDom k) := (x.getD none).getD z
private def goodOrd (x : LiftDom k) := ∃ a, x = ordinaryValue a

section Lift
variable {k : Nat} (hk : 2 ≤ k) (H : RelTemplate (Fin k)) [∀ i x, Decidable (H.rel i x)]

private def signalValue (b : Bool) : LiftDom k := ordinaryValue (colourBit hk b)

private def liftTest (P : (Fin n → Fin k) → Prop) [DecidablePred P]
    (x : Fin n → LiftDom k) := signalValue hk (decide (P (decodeOrd (colourBit hk false) ∘ x)))

def liftedTemplate : RelTemplate (LiftDom k) where
  Symbol := LiftSym H.Symbol (LiftDom k)
  symbols := H.symbols.map .test ++ [.same,.both,.accept,.pin none,.pin (some none)] ++
    List.ofFn fun i : Fin k => .pin (ordinaryValue i)
  complete s := by
    cases s with
    | test s => simp [H.complete]
    | same | both | accept => simp
    | pin v => rcases v with _ | (_ | v) <;> simp [ordinaryValue,List.mem_ofFn]
  arity
    | .test s => H.arity s+1
    | .same | .both => 3
    | _ => 1
  rel
    | .test s, x => strictLift none (some none) (liftTest hk (H.rel s)) (x ∘ Fin.succ) (x 0)
    | .same, x => strictLift none (some none) (liftTest hk (fun v : Fin 2 → Fin k => v 0 = v 1))
        (x ∘ Fin.succ) (x 0)
    | .both, x => strictLift none (some none) (liftTest hk (fun v : Fin 2 → Fin k => v 0 ≠ colourBit hk false ∧
        v 1 ≠ colourBit hk false)) (x ∘ Fin.succ) (x 0)
    | .accept,x => x 0 ≠ signalValue hk true
    | .pin d,x => x 0 = d

theorem liftedTemplate_preserves :
    Preserves (liftedTemplate hk H) (flatAt (some none)) ∧
    Preserves (liftedTemplate hk H) (stableAt none (some none)) := by
  have ps : Preserves (liftedTemplate hk H) (stableAt none (some none)) := by
    intro i x y hx hy
    cases i with
    | test s | same | both =>
      exact (strict_polys none (some none) (by simp) _ (fun _ => by
        simp [liftTest,signalValue,ordinaryValue]) _ _ _ _ _ _ hx hy hy).1
    | accept =>
      change x (0 : Fin 1) ≠ signalValue hk true at hx
      change stableAt _ _ (x (0 : Fin 1)) (y (0 : Fin 1)) ≠ _
      unfold stableAt
      split <;> first | exact hx | simp [signalValue,ordinaryValue]
    | pin d =>
      change x (0 : Fin 1) = d at hx
      change y (0 : Fin 1) = d at hy
      change stableAt _ _ (x (0 : Fin 1)) (y (0 : Fin 1)) = d
      simp [hx,hy,stableAt]
  refine ⟨?_,ps⟩
  intro i x y hx hy
  have z := ps i x _ hx (ps i y x hy hx)
  have rep := (stableAt_hypotheses (none : LiftDom k) (some none) (by simp)).2.2
  simpa only [← rep] using z

private def liftFlag (S : LiftDom k → Prop) (P : Prop) :=
  (P → ∀ d, S d → d = signalValue hk true) ∧
  ∃ d, S d ∧ (d = none ∨ d = signalValue hk false ∨ d = signalValue hk true) ∧ (d = signalValue hk true ↔ P)

private theorem gateFlag {n} (test : (Fin n → Fin k) → Prop) [DecidablePred test] (x : Fin n → LiftDom k) :
    liftFlag hk (strictLift none (some none) (liftTest hk test) x)
      ((∀ i, goodOrd (x i)) ∧ test (decodeOrd (colourBit hk false) ∘ x)) := by
  have nz : signalValue hk false ≠ signalValue hk true := by
    intro e
    have := congrArg Fin.val (Option.some.inj (Option.some.inj e))
    contradiction
  have ordinary (h : ∀ i, goodOrd (x i)) :
      ¬(∃ i, x i = none) ∧ ¬(∃ i, x i = some none) := by
    constructor <;> rintro ⟨i,eq⟩ <;> obtain ⟨v,hv⟩ := h i <;> rw [eq] at hv <;> simp [ordinaryValue] at hv
  constructor
  · rintro ⟨h,ok⟩ d hd
    simpa [strictLift,strictGateAt,(ordinary h).1,(ordinary h).2,liftTest,ok] using hd
  · by_cases h : ∀ i, goodOrd (x i)
    · by_cases ok : test (decodeOrd (colourBit hk false) ∘ x)
      · refine ⟨signalValue hk true,?_,Or.inr (Or.inr rfl),by simp [h,ok]⟩
        simp [strictLift,strictGateAt,(ordinary h).1,(ordinary h).2,liftTest,ok]
      · refine ⟨signalValue hk false,?_,Or.inr (Or.inl rfl),by simp [nz,ok]⟩
        simp [strictLift,strictGateAt,(ordinary h).1,(ordinary h).2,liftTest,ok]
    · refine ⟨none,?_,Or.inl rfl,by simp [signalValue,ordinaryValue,h]⟩
      obtain ⟨i,hi⟩ := Classical.not_forall.mp h
      unfold strictLift strictGateAt
      split
      · rfl
      · left
        cases eq : x i with
        | none => exact False.elim (‹¬∃ j, x j = none› ⟨i,eq⟩)
        | some w =>
          cases w with
          | none => exact ⟨i,eq⟩
          | some a => exact False.elim (hi ⟨a,eq⟩)

private def liftLeaf (a : Atom H V) : Signal (liftedTemplate hk H) V := match a with
  | .eq v w => .atom (.rel .same (three none (some v) (some w)))
  | .rel i f => .atom (.rel (.test i) (Fin.cases none (some ∘ f)))

private def leafGood (a : Atom H V) (v : V → LiftDom k) := match a with
  | .eq x y => (goodOrd (v x) ∧ goodOrd (v y)) ∧ decodeOrd (colourBit hk false) (v x) = decodeOrd (colourBit hk false) (v y)
  | .rel i f => (∀ j, goodOrd (v (f j))) ∧ H.rel i (decodeOrd (colourBit hk false) ∘ v ∘ f)

private theorem liftLeaf_flag (a : Atom H V) (v : V → LiftDom k) :
    liftFlag hk (admits (liftLeaf hk H a) v) (leafGood hk H a v) := by
  cases a with
  | rel i f =>
    let xs := v ∘ f
    exact gateFlag hk (H.rel i) xs
  | eq x y =>
    let xs : Fin 2 → LiftDom k := Fin.cases (v x) (fun _ => v y)
    have sel : (∀ i, goodOrd (xs i)) ↔ goodOrd (v x) ∧ goodOrd (v y) :=
      ⟨fun h => ⟨h 0,h 1⟩,fun h => Fin.cases h.1 (fun _ => h.2)⟩
    have p := gateFlag hk (fun t : Fin 2 → Fin k => t 0 = t 1) xs
    rw [sel] at p
    have same (d : LiftDom k) : admits (liftLeaf hk H (.eq x y)) v d =
        strictLift none (some none) (liftTest hk (fun t : Fin 2 → Fin k => t 0 = t 1)) xs d := by
      change strictLift _ _ _ _ _ = strictLift _ _ _ _ _
      apply congrArg (fun args => strictLift none (some none) (liftTest hk (fun t : Fin 2 → Fin k => t 0 = t 1)) args d)
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
    rw [funext same]
    exact p

private def liftedAnd : Atom (liftedTemplate hk H) (Fin 3) := .rel .both id

private theorem liftAnd_flag (s t : Signal (liftedTemplate hk H) V) (v : V → LiftDom k)
    (hs : liftFlag hk (admits s v) P) (ht : liftFlag hk (admits t v) Q) :
    liftFlag hk (admits (binarySignal (liftedAnd hk H) s t) v) (P ∧ Q) := by
  let zero := signalValue hk false
  let one := signalValue hk true
  let g := liftedAnd hk H
  have ev (a b d) : g.Holds (three d a b) ↔
      strictGateAt none (some none) (Fin.cases a (fun _ : Fin 1 => b)) d
        (signalValue hk (decide (decodeOrd (colourBit hk false) a ≠ colourBit hk false ∧
          decodeOrd (colourBit hk false) b ≠ colourBit hk false))) := by
    apply Iff.of_eq
    change strictGateAt _ _ _ _ _ = strictGateAt _ _ _ _ _
    apply congrArg (fun xs => strictGateAt none (some none) xs d _)
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have on01 (a b : LiftDom k) (ha : a = none ∨ a = zero ∨ a = one) (hb : b = none ∨ b = zero ∨ b = one) :
      ∃ d, g.Holds (three d a b) ∧ (d = none ∨ d = zero ∨ d = one) ∧ (d = one ↔ a = one ∧ b = one) := by
    have cv (a b z : LiftDom k) : (∃ i : Fin 2, Fin.cases a (fun _ : Fin 1 => b) i = z) ↔ a = z ∨ b = z :=
      ⟨by rintro ⟨i,e⟩; revert e; exact Fin.cases Or.inl (fun _ => Or.inr) i,
        by rintro (e|e); exact ⟨0,e⟩; exact ⟨1,e⟩⟩
    have diff : colourBit hk true ≠ colourBit hk false := fun e => Nat.one_ne_zero (congrArg Fin.val e)
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [ev,strictGateAt,cv,zero,one,signalValue,ordinaryValue,decodeOrd,diff,Ne.symm diff]
  constructor
  · rintro ⟨hp,hq⟩ d hd
    obtain ⟨a,b,ha,hb,hg⟩ := (binarySignal_iff g s t v d).mp hd
    rw [hs.1 hp _ ha,ht.1 hq _ hb,ev] at hg
    have hh (i : Fin 2) : (Fin.cases one (fun _ : Fin 1 => one) i) = one := Fin.cases rfl (fun _ => rfl) i
    have diff : colourBit hk true ≠ colourBit hk false := fun e => Nat.one_ne_zero (congrArg Fin.val e)
    change strictGateAt none (some none) (Fin.cases one (fun _ : Fin 1 => one)) d _ at hg
    rw [show (Fin.cases (signalValue hk true) (fun _ : Fin 1 => signalValue hk true)) = (fun _ => one) from funext hh] at hg
    simpa [strictGateAt,one,signalValue,ordinaryValue,decodeOrd,diff] using hg
  · obtain ⟨a,ha,da,ea⟩ := hs.2
    obtain ⟨b,hb,db,eb⟩ := ht.2
    obtain ⟨d,hd,dd,ed⟩ := on01 a b da db
    exact ⟨d,(binarySignal_iff g s t v d).mpr ⟨a,b,ha,hb,hd⟩,dd,ed.trans (and_congr ea eb)⟩

private def liftedChain : List (Atom H V) → Signal (liftedTemplate hk H) V
  | [] => .atom (.rel (.pin (signalValue hk true)) (fun _ => none))
  | a :: as => binarySignal (liftedAnd hk H) (liftLeaf hk H a) (liftedChain as)

private theorem liftedChain_flag (xs : List (Atom H V)) (v : V → LiftDom k) :
    liftFlag hk (admits (liftedChain hk H xs) v) (∀ a ∈ xs, leafGood hk H a v) := by
  induction xs with
  | nil => exact ⟨fun _ _ e => e,⟨_,rfl,Or.inr (Or.inr rfl),by simp [signalValue,ordinaryValue]⟩⟩
  | cons a as ih => rw [List.forall_mem_cons]; exact liftAnd_flag hk H _ _ v (liftLeaf_flag hk H a v) ih

def coCSPInstance (xs : List (Atom H V)) : PP (liftedTemplate hk H) V :=
  .bind ((liftedChain hk H xs).and (.atom (.rel .accept (fun _ => none))))

theorem general_coCSP_embedding (xs : List (Atom H V)) :
    (¬ ∃ v, MatrixHolds xs v) ↔ TwoBlockFull (coCSPInstance hk H xs).flatten.body := by
  have row (v : V → LiftDom k) : (coCSPInstance hk H xs).eval v ↔ ¬ ∀ a ∈ xs, leafGood hk H a v := by
    have f := liftedChain_flag hk H xs v
    exact ⟨fun ⟨d,h,ne⟩ good => ne (f.1 good d h),fun bad =>
      let ⟨d,h,_,e⟩ := f.2
      ⟨d,h,fun same => bad (e.mp same)⟩⟩
  constructor
  · intro no v
    apply ((coCSPInstance hk H xs).flatten_exact v).mp
    apply (row v).mpr
    intro h
    apply no
    refine ⟨decodeOrd (colourBit hk false) ∘ v,?_⟩
    intro a ha
    cases a <;> exact (h _ ha).2
  · rintro full ⟨v,hv⟩
    let w := ordinaryValue ∘ v
    apply (row w).mp (((coCSPInstance hk H xs).flatten_exact w).mpr (full w))
    intro a ha
    cases a with
    | eq x y => exact ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,hv _ ha⟩
    | rel i f => exact ⟨fun _ => ⟨_,rfl⟩,hv _ ha⟩

theorem general_coCSP_size (xs : List (Atom H V)) :
    (coCSPInstance hk H xs).flatten.body.atoms.length = 2+2*xs.length := by
  have h : (liftedChain hk H xs).size = 1+2*xs.length := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      have leaf : (liftLeaf hk H a).size = 1 := by cases a <;> rfl
      simp [liftedChain,binarySignal,PP.size,PP.size_rename,leaf,ih]; omega
  rw [PP.flatten_size]
  change (liftedChain hk H xs).size + 1 = _
  omega

end Lift


def Polymorphism (B : RelTemplate D) (op : (Fin r → D) → D) :=
  ∀ i (xs : Fin r → Fin (B.arity i) → D), (∀ j, B.rel i (xs j)) →
    B.rel i (fun x => op (fun j => xs j x))

theorem ppRow_preserved {B : RelTemplate D} (op : (Fin r → D) → D) (poly : Polymorphism B op)
    (φ : TwoBlock B U E) (xs : Fin r → U → D) (hx : ∀ j, PPRow φ (xs j)) :
    PPRow φ (fun i => op (fun j => xs j i)) := by
  let e j := (hx j).choose
  let v j := Sum.elim (xs j) (e j)
  refine ⟨fun i => op (fun j => e j i),?_⟩
  have eq : Sum.elim (fun i => op (fun j => xs j i)) (fun i => op (fun j => e j i)) =
      fun i => op (fun j => v j i) := by funext i; cases i <;> rfl
  rw [eq]
  intro a ha
  have h j : a.Holds (v j) := (hx j).choose_spec a ha
  cases a with
  | eq i j => exact congrArg op (funext h)
  | rel i args => exact poly i (fun j => v j ∘ args) h

theorem b4_generators_contain_binary_cube {arity : I → Nat} (ops : (i : I) → (Fin (arity i) → Fin 4) → Fin 4)
    (poly : ∀ i, Polymorphism B4 (ops i)) (S : (Fin n → Fin 4) → Prop)
    (generates : ∀ row, Generated (powerOps ops n) S row) (w : Fin n → Bool) : S (bit4 ∘ w) := by
  apply Classical.byContradiction
  intro absent
  have closed (x : Fin n → Fin 4) (h : Generated (powerOps ops n) S x) : PPRow (singleHolePP w).flatten.body x := by
    induction h with
    | generator mem => exact (b4_single_hole_EGP w _).mpr (fun e => absent (e ▸ mem))
    | apply i v _ recs => exact ppRow_preserved _ (poly i) _ v recs
  exact (b4_single_hole_EGP w _).mp (closed _ (generates _)) rfl

def triangleEdges : List (Fin 3 × Fin 3) := [(0,1),(1,2),(2,0)]
private abbrev triangle := (colourGraphPP (q := 3) (by decide) triangleEdges).flatten.body
private abbrev column (d : Option (Fin 3)) := fun h : Option (Fin 3) → Option (Fin 3) => h d

theorem triangle_two_column_subalgebras {arity : I → Nat}
    (ops : (i : I) → (Fin (arity i) → ((Option (Fin 3) → Option (Fin 3)) → Option (Fin 3))) →
      (Option (Fin 3) → Option (Fin 3)) → Option (Fin 3))
    (idem : ∀ i x, ops i (fun _ => x) = x) (poly : ∀ i, Polymorphism (powerTemplate (Bq (q := 3) (by decide))
      (Option (Fin 3) → Option (Fin 3))) (ops i)) (a b : Option (Fin 3)) :
    (∀ v : Fin 3 → _, (∀ j, Generated ops (fun x => x = column a ∨ x = column b) (v j)) →
      PPRow (powerMatrix triangle _) v) ∧
    ¬PPRow (powerMatrix triangle _) (fun i => column (some i)) := by
  classical
  have repeatedEdge (f : Fin 3 → Bool) : ∃ e ∈ triangleEdges, f e.1 = f e.2 := by
    have h : ∀ x y z : Bool, x = y ∨ y = z ∨ z = x := by decide
    rcases h (f 0) (f 1) (f 2) with hh | hh | hh
    · exact ⟨(0,1),by decide,hh⟩
    · exact ⟨(1,2),by decide,hh⟩
    · exact ⟨(2,0),by decide,hh⟩
  constructor
  · intro v hv
    have gen := (subalgebra_power_eq ops idem _ ⟨column a,Or.inl rfl⟩ 3 v).mpr hv
    clear hv
    induction gen with
    | @generator row mem =>
      let bit (i : Fin 3) := decide (row i = column a)
      let labels (i : Fin 3) := if bit i then a else b
      have eq : row = fun i => column (labels i) := by
        funext i
        by_cases h : row i = column a
        · simp [labels,bit,h]
        · simpa [labels,bit,h] using (mem i).resolve_left h
      rw [eq,column_normalization_iff]
      intro f
      apply Classical.byContradiction
      intro bad
      have proper := (bq_graph_exact_holes (q := 3) (by decide) triangleEdges _).mp bad
      obtain ⟨e,he,same⟩ := repeatedEdge bit
      obtain ⟨x,y,hx,hy,diff⟩ := proper e he
      have lab : labels e.1 = labels e.2 := by simp only [labels,same]
      exact diff (Option.some.inj ((hx.symm.trans (congrArg f lab)).trans hy))
    | apply i vs _ ih => exact ppRow_preserved _ (poly i) _ vs ih
  · intro yes
    have h := (column_normalization_iff triangle (fun i => some i)).mp yes id
    apply (bq_graph_exact_holes (q := 3) (by decide) triangleEdges (fun i => some i)).mpr _ h
    intro e he
    exact ⟨e.1,e.2,rfl,rfl,by simp [triangleEdges] at he; rcases he with rfl | rfl | rfl <;> decide⟩


def inducedTemplate (B : RelTemplate D) (keep : D → Prop) : RelTemplate (Subtype keep) where
  Symbol := B.Symbol
  symbols := B.symbols
  complete := B.complete
  arity := B.arity
  rel i x := B.rel i (Subtype.val ∘ x)

private def inducedAtom {B : RelTemplate D} (keep : D → Prop) : Atom B V → Atom (inducedTemplate B keep) V
  | .rel i f => .rel i f
  | .eq x y => .eq x y

def inducedMatrix {B : RelTemplate D} (keep : D → Prop) (φ : TwoBlock B U E) : TwoBlock (inducedTemplate B keep) U E :=
  ⟨φ.atoms.map (inducedAtom keep)⟩

private theorem induced_atom {B : RelTemplate D} (keep : D → Prop) (a : Atom B V) (v : V → Subtype keep) :
    (inducedAtom keep a).Holds v ↔ a.Holds (Subtype.val ∘ v) := by
  cases a with
  | rel => rfl
  | eq => exact ⟨congrArg Subtype.val,Subtype.ext⟩

theorem core_column_normalization_iff {B : RelTemplate D} (φ : TwoBlock B U E) (s : U → D)
    (keep : ((D → D) → D) → Prop) (col : ∀ a, keep (fun h => h a))
    (ret : ((D → D) → D) → Subtype keep) (fixed : ∀ x : Subtype keep, ret x.val = x)
    (hom : ∀ i (v : Fin (B.arity i) → (D → D) → D), (∀ h, B.rel i (fun j => v j h)) →
      ∀ h, B.rel i (fun j => (ret (v j)).val h)) :
    PPRow (inducedMatrix keep (powerMatrix φ (D → D))) (fun u => ⟨fun h => h (s u),col _⟩) ↔
      ∀ h : D → D, PPRow φ (h ∘ s) := by
  apply Iff.trans _ (column_normalization_iff φ s)
  let P := powerMatrix φ (D → D)
  let v (u) : Subtype keep := ⟨fun h => h (s u),col _⟩
  constructor
  · rintro ⟨e,he⟩
    refine ⟨Subtype.val ∘ e,?_⟩
    intro a ha
    have hit := (induced_atom keep a _).mp (he _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    have eq : Subtype.val ∘ Sum.elim v e = Sum.elim (fun u h => h (s u)) (Subtype.val ∘ e) := by
      funext t; cases t <;> rfl
    exact eq ▸ hit
  · rintro ⟨e,he⟩
    refine ⟨ret ∘ e,?_⟩
    intro a ha
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp (show a ∈ P.atoms.map (inducedAtom keep) from ha)
    apply (induced_atom keep a _).mpr
    let w := Sum.elim (fun u h => h (s u)) e
    have eq : Subtype.val ∘ Sum.elim v (ret ∘ e) = (Subtype.val ∘ ret) ∘ w := by
      funext p
      cases p with
      | inl i => exact congrArg Subtype.val (fixed (v i)).symm
      | inr i => rfl
    rw [eq]
    have base : a.Holds w := he a mem
    cases a with
    | eq x y => exact congrArg (Subtype.val ∘ ret) base
    | rel i f => exact hom i (w ∘ f) base

theorem b4_full_prefix_collapse (φ : Sentence B4) : QCSPHolds φ ↔ TwoBlockFull (compileToTwoBlock φ) := by
  obtain ⟨hm,hs,_⟩ := stableAt_hypotheses (3 : Fin 4) 2 (by decide)
  obtain ⟨ps,_,_,pm⟩ := b4_preserves_s_g_f
  exact semilattice_prefix_collapse φ hm hs pm ps

theorem bq_full_prefix_collapse (hq : 2 ≤ q) (φ : Sentence (Bq hq)) :
    QCSPHolds φ ↔ TwoBlockFull (compileToTwoBlock φ) := by
  obtain ⟨hm,hs⟩ := flatMeet_and_p_hypotheses (colourBit hq false)
  obtain ⟨pm,ps⟩ := wildcard_preserves_flatMeet_and_p (ColourAlg hq)
  exact finite_prefix_collapse φ (none :: List.ofFn (fun i : Fin q => some i))
    (fun x => by cases x <;> simp [List.mem_ofFn]) hm hs pm ps

theorem liftedTemplate_full_prefix_collapse (hk : 2 ≤ k) (H : RelTemplate (Fin k)) [∀ i x, Decidable (H.rel i x)]
    (φ : Sentence (liftedTemplate hk H)) : QCSPHolds φ ↔ TwoBlockFull (compileToTwoBlock φ) := by
  obtain ⟨hm,hs,_⟩ := stableAt_hypotheses (none : LiftDom k) (some none) (by simp)
  obtain ⟨pm,ps⟩ := liftedTemplate_preserves hk H
  exact finite_prefix_collapse φ (none :: some none :: List.ofFn (fun i : Fin k => some (some i)))
    (fun x => by rcases x with _|(_|x) <;> simp [List.mem_ofFn]) hm hs pm ps

end QCSPCircuit
