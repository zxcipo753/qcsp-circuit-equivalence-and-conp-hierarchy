import Std

namespace QCSPCircuit

/-- A finite relational signature interpreted on a carrier. -/
structure RelTemplate (D : Type) where
  Symbol : Type
  symbols : List Symbol
  complete : ∀ i, i ∈ symbols
  arity : Symbol → Nat
  rel : (i : Symbol) → (Fin (arity i) → D) → Prop

inductive Atom (B : RelTemplate D) (V : Type)
  | rel (i : B.Symbol) (args : Fin (B.arity i) → V)
  | eq (x y : V)

def Atom.Holds {B : RelTemplate D} (v : V → D) : Atom B V → Prop
  | .rel i args => B.rel i (v ∘ args)
  | .eq x y => v x = v y

def MatrixHolds {B : RelTemplate D} (atoms : List (Atom B V)) (v : V → D) :=
  ∀ a ∈ atoms, a.Holds v

def Preserves (B : RelTemplate D) (f : D → D → D) :=
  ∀ i x y, B.rel i x → B.rel i y → B.rel i (fun j => f (x j) (y j))

theorem matrix_preserved {B : RelTemplate D} (hf : Preserves B f)
    {atoms : List (Atom B V)} {x y : V → D} (hx : MatrixHolds atoms x)
    (hy : MatrixHolds atoms y) : MatrixHolds atoms (fun j => f (x j) (y j)) := by
  intro a ha
  specialize hx a ha
  specialize hy a ha
  cases a with
  | rel i args => exact hf i _ _ hx hy
  | eq v w => change f (x v) (y v) = f (x w) (y w)
              rw [show x v = x w from hx, show y v = y w from hy]

structure MeetLaws (meet : D → D → D) : Prop where
  idem : ∀ x, meet x x = x
  comm : ∀ x y, meet x y = meet y x
  assoc : ∀ x y z, meet (meet x y) z = meet x (meet y z)

structure DefaultLaws (meet s : D → D → D) (a : D) : Prop where
  right : ∀ x, s x a = x
  below : ∀ x y, meet x y = y → s x y = y

theorem DefaultLaws.idem {meet s : D → D → D} {a : D} (hm : MeetLaws meet) (hs : DefaultLaws meet s a) (x : D) :
    s x x = x := hs.below x x (hm.idem x)

inductive Quant | all | ex deriving DecidableEq

structure Block where
  quant : Quant
  width : Nat
  deriving DecidableEq

abbrev Move (D : Type) (b : Block) := Fin b.width → D

def Row (D : Type) : List Block → Type
  | [] => PUnit
  | b :: bs => Move D b × Row D bs

def Positions : List Block → Type
  | [] => Empty
  | b :: bs => Sum (Fin b.width) (Positions bs)

def Row.get : {bs : List Block} → Row D bs → Positions bs → D
  | [], _, p => nomatch p
  | _ :: _, r, .inl i => r.1 i
  | _ :: _, r, .inr i => Row.get r.2 i

def zipRow (f : D → D → D) : (bs : List Block) → Row D bs → Row D bs → Row D bs
  | [], _, _ => ⟨⟩
  | _ :: bs, x, y => (fun i => f (x.1 i) (y.1 i), zipRow f bs x.2 y.2)

theorem zipRow_get (f : D → D → D) (bs : List Block) (x y : Row D bs) (p : Positions bs) :
    (zipRow f bs x y).get p = f (x.get p) (y.get p) := by
  induction bs with
  | nil => exact nomatch p
  | cons b bs ih => cases p with
    | inl _ => rfl
    | inr p => exact ih _ _ p

def Closed (f : D → D → D) {bs : List Block} (R : Row D bs → Prop) :=
  ∀ x y, R x → R y → R (zipRow f bs x y)

structure Sentence (B : RelTemplate D) where
  blocks : List Block
  matrix : List (Atom B (Positions blocks))

def Sentence.Sat {B : RelTemplate D} (φ : Sentence B) (x : Row D φ.blocks) :=
  MatrixHolds φ.matrix x.get

theorem Sentence.closed {B : RelTemplate D} (φ : Sentence B) (hf : Preserves B f) :
    Closed f φ.Sat := by
  intro x y hx hy
  unfold Sat
  have h := matrix_preserved hf hx hy
  simpa only [funext (zipRow_get f φ.blocks x y)] using h

/-- Quantifying each entire move before recursing enforces causal block strategies. -/
def Game (D : Type) : (bs : List Block) → (Row D bs → Prop) → Prop
  | [], R => R ⟨⟩
  | ⟨.all, _⟩ :: bs, R => ∀ v, Game D bs (fun t => R (v, t))
  | ⟨.ex, _⟩ :: bs, R => ∃ v, Game D bs (fun t => R (v, t))

def QCSPHolds {B : RelTemplate D} (φ : Sentence B) := Game D φ.blocks φ.Sat

def DefaultRow (a : D) : (bs : List Block) → Row D bs → Prop
  | [], _ => True
  | ⟨.all, _⟩ :: bs, t => (∀ i, t.1 i = a) ∧ DefaultRow a bs t.2
  | ⟨.ex, _⟩ :: bs, t => DefaultRow a bs t.2

def Feasible (a : D) {bs : List Block} (R : Row D bs → Prop) :=
  ∃ t, DefaultRow a bs t ∧ R t

def IsGreedy (meet : D → D → D) (a : D) {b : Block} {bs : List Block}
    (R : Row D (b :: bs) → Prop) (g : Move D b) :=
  Feasible a (fun t => R (g, t)) ∧
    ∀ v, Feasible a (fun t => R (v, t)) → ∀ i, meet (v i) (g i) = g i

def GreedyGame (meet : D → D → D) (a : D) :
    (bs : List Block) → (Row D bs → Prop) → Prop
  | [], R => R ⟨⟩
  | ⟨.all, _⟩ :: bs, R => ∀ v, GreedyGame meet a bs (fun t => R (v, t))
  | ⟨.ex, _⟩ :: bs, R => ∃ v, IsGreedy meet a R v ∧ GreedyGame meet a bs (fun t => R (v, t))

def GreedyWins {B : RelTemplate D} (φ : Sentence B) (meet : D → D → D) (a : D) :=
  GreedyGame meet a φ.blocks φ.Sat

def vectors (values : List D) : (n : Nat) → List (Fin n → D)
  | 0 => [Fin.elim0]
  | n+1 => values.flatMap fun v => (vectors values n).map (Fin.cases v)

theorem vectors_complete (hv : ∀ x : D, x ∈ values) (v : Fin n → D) : v ∈ vectors values n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext (fun i => i.elim0))
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨v 0, hv _, List.mem_map.mpr ⟨fun i => v i.succ, ih _, ?_⟩⟩
    exact funext (Fin.cases rfl (fun _ => rfl))

private theorem finite_min {S : X → Prop} {m : X → X → X} (hm : MeetLaws m)
    (hc : ∀ x y, S x → S y → S (m x y)) (start : X) (h : S start) (xs : List X) :
    ∃ g, S g ∧ ∀ x ∈ xs, S x → m x g = g := by
  classical
  induction xs with
  | nil => exact ⟨start, h, by simp⟩
  | cons y ys ih =>
    obtain ⟨g, hg, hmin⟩ := ih
    by_cases hy : S y
    · refine ⟨m g y, hc _ _ hg hy, ?_⟩
      intro x hx hs
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hm.comm g x, ← hm.assoc, hm.idem]
      · rw [← hm.assoc, hmin x hx hs]
    · exact ⟨g, hg, fun x hx hs => hmin x ((List.mem_cons.mp hx).resolve_left
        (fun e => hy (e ▸ hs))) hs⟩

private theorem default_zip {f : D → D → D} {a : D} (hi : f a a = a) (bs : List Block) (x y : Row D bs)
    (hx : DefaultRow a bs x) (hy : DefaultRow a bs y) :
    DefaultRow a bs (zipRow f bs x y) := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨q, w⟩ := b
    cases q with
    | all => exact ⟨fun i => by change f (x.1 i) (y.1 i) = a; rw [hx.1 i, hy.1 i, hi], ih _ _ hx.2 hy.2⟩
    | ex => exact ih _ _ hx hy

private theorem greedy_exists {m : D → D → D} {a : D} {bs : List Block} {b : Block}
    {R : Row D (b :: bs) → Prop} (hm : MeetLaws m) (hc : Closed m R)
    {values : List D} (hv : ∀ x : D, x ∈ values) {v : Move D b} (hw : Feasible (bs := bs) a (fun t => R (v,t))) :
    ∃ g, IsGreedy (b := b) (bs := bs) m a R g := by
  let op (x y : Move D b) := fun i => m (x i) (y i)
  have laws : MeetLaws op :=
    ⟨fun _ => funext fun _ => hm.idem _, fun _ _ => funext fun _ => hm.comm _ _,
      fun _ _ _ => funext fun _ => hm.assoc _ _ _⟩
  let S (x : Move D b) := Feasible (bs := bs) a (fun t => R (x,t))
  have c : ∀ x y, S x → S y → S (op x y) := by
    rintro x y ⟨t, ht, hr⟩ ⟨u, hu, hs⟩
    exact ⟨_, default_zip (hm.idem a) bs _ _ ht hu, hc (x,t) (y,u) hr hs⟩
  obtain ⟨g,hg,hmin⟩ := finite_min laws c v hw (vectors values b.width)
  exact ⟨g, hg, fun w hs i => congrFun (hmin w (vectors_complete hv w) hs) i⟩

private theorem closed_tail {f : D → D → D} (hi : ∀ x, f x x = x) {R : Row D (b :: bs) → Prop}
    (hc : Closed f R) (v : Move D b) : Closed (bs := bs) f (fun t => R (v,t)) := by
  intro x y hx hy
  have h := hc (v,x) (v,y) hx hy
  change R ((fun i => f (v i) (v i)), _) at h
  simpa only [hi] using h

private theorem game_default (a : D) (bs : List Block) {R : Row D bs → Prop}
    (win : Game D bs R) : Feasible a R := by
  induction bs with
  | nil => exact ⟨⟨⟩, trivial, win⟩
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    cases q with
    | all =>
      obtain ⟨t,ht,hr⟩ := ih (win (fun _ => a))
      exact ⟨(_,t), ⟨fun _ => rfl, ht⟩, hr⟩
    | ex =>
      obtain ⟨v,h⟩ := win
      obtain ⟨t,ht,hr⟩ := ih h
      exact ⟨(v,t), ht, hr⟩

private theorem transport_game (f : D → D → D) (ha : ∀ x, f x a = x)
    (bs : List Block) (t : Row D bs) (ht : DefaultRow a bs t)
    {R S : Row D bs → Prop} (h : ∀ x, R x → S (zipRow f bs x t))
    (win : Game D bs R) : Game D bs S := by
  induction bs with
  | nil => exact h ⟨⟩ win
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    cases q with
    | all =>
      intro v
      apply ih t.2 ht.2 _ (win v)
      intro x hx
      have z := h (v,x) hx
      change S ((fun i => f (v i) (t.1 i)), _) at z
      simpa only [ht.1, ha] using z
    | ex =>
      obtain ⟨v,hv⟩ := win
      exact ⟨fun i => f (v i) (t.1 i), ih t.2 ht (fun x hx => h (v,x) hx) hv⟩

private theorem game_greedy {m s : D → D → D} {a : D} (hm : MeetLaws m) (hs : DefaultLaws m s a)
    {values : List D} (hv : ∀ x : D, x ∈ values) (bs : List Block) {R : Row D bs → Prop}
    (cm : Closed m R) (cs : Closed s R) :
    Game D bs R ↔ GreedyGame m a bs R := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    have next := fun v => ih (closed_tail hm.idem cm v) (closed_tail (hs.idem hm) cs v)
    cases q with
    | all => exact forall_congr' fun v => next v
    | ex =>
      constructor
      · rintro ⟨v,win⟩
        have hv' := game_default a bs win
        obtain ⟨g,hg⟩ := greedy_exists hm cm hv hv'
        obtain ⟨t,ht,hr⟩ := hg.1
        refine ⟨g,hg,(next g).mp (transport_game s hs.right bs t ht ?_ win)⟩
        intro x hx
        have z := cs (v,x) (g,t) hx hr
        change R ((fun i => s (v i) (g i)), _) at z
        have e : (fun i => s (v i) (g i)) = g := funext fun i => hs.below _ _ (hg.2 v hv' i)
        simpa only [e] using z
      · rintro ⟨g,_,h⟩
        exact ⟨g,(next g).mpr h⟩

theorem semilattice_greedy_iff {B : RelTemplate (Fin n)} (φ : Sentence B)
    (hm : MeetLaws meet) (hs : DefaultLaws meet s a)
    (pm : Preserves B meet) (ps : Preserves B s) :
    QCSPHolds φ ↔ GreedyWins φ meet a :=
  game_greedy hm hs (values := List.ofFn (fun i : Fin n => i))
    (fun x => List.mem_ofFn.mpr ⟨x,rfl⟩) _ (φ.closed pm) (φ.closed ps)


/-- One default-suffix witness at each existential cut, and the actual matrix at the leaf. -/
def CutChecks (a : D) : (bs : List Block) → (Row D bs → Prop) → Row D bs → Prop
  | [], R, _ => R ⟨⟩
  | ⟨.all, _⟩ :: bs, R, r => CutChecks a bs (fun x => R (r.1,x)) r.2
  | ⟨.ex, _⟩ :: bs, R, r =>
    Feasible a (fun x => R (r.1,x)) ∧ CutChecks a bs (fun x => R (r.1,x)) r.2

def Agrees (D : Type) : (bs : List Block) → Row D bs → Row D bs → Prop
  | [], _, _ => True
  | ⟨.all, _⟩ :: bs, x,y => x.1 = y.1 ∧ Agrees D bs x.2 y.2
  | ⟨.ex, _⟩ :: bs, x,y => Agrees D bs x.2 y.2

def constantRow (a : D) : (bs : List Block) → Row D bs
  | [] => ⟨⟩
  | _ :: bs => (fun _ => a, constantRow a bs)

def CutsFull (a : D) (bs : List Block) (R : Row D bs → Prop) :=
  ∀ u, ∃ r, Agrees D bs u r ∧ CutChecks a bs R r

private theorem game_cuts (a : D) (bs : List Block) {R : Row D bs → Prop}
    (h : Game D bs R) : CutsFull a bs R := by
  induction bs with
  | nil => exact fun _ => ⟨⟨⟩, trivial, h⟩
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    intro u
    cases q with
    | all =>
      obtain ⟨r,ha,hc⟩ := ih (h u.1) u.2
      exact ⟨(u.1,r), ⟨rfl,ha⟩, hc⟩
    | ex =>
      obtain ⟨v,hv⟩ := h
      obtain ⟨r,ha,hc⟩ := ih hv u.2
      exact ⟨(v,r), ha, game_default a bs hv, hc⟩

private theorem cuts_map {s : D → D → D} {a : D} (ha : ∀ x, s x a = x)
    (bs : List Block) {R S : Row D bs → Prop} (t : Row D bs) (ht : DefaultRow a bs t)
    (h : ∀ r, R r → S (zipRow s bs r t)) (r : Row D bs) (hc : CutChecks a bs R r) :
    CutChecks a bs S (zipRow s bs r t) := by
  induction bs with
  | nil => exact h ⟨⟩ hc
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    cases q with
    | all => exact ih t.2 ht.2 (fun x hx => h (r.1,x) hx) r.2 hc
    | ex =>
      obtain ⟨v,hv,hr⟩ := hc.1
      exact ⟨⟨_, default_zip (ha a) bs _ _ hv ht, h (r.1,v) hr⟩,
        ih t.2 ht (fun x hx => h (r.1,x) hx) r.2 hc.2⟩

private theorem agrees_map {s : D → D → D} {a : D} (ha : ∀ x, s x a = x)
    (bs : List Block) (u r t : Row D bs) (ht : DefaultRow a bs t) (h : Agrees D bs u r) :
    Agrees D bs u (zipRow s bs r t) := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    cases q with
    | all => exact ⟨h.1.trans (funext fun i => by change r.1 i = s (r.1 i) (t.1 i); rw [ht.1 i, ha]), ih _ _ _ ht.2 h.2⟩
    | ex => exact ih _ _ _ ht h

private theorem cuts_game {m s : D → D → D} {a : D} (hm : MeetLaws m)
    (hs : DefaultLaws m s a) {values : List D} (hv : ∀ x : D, x ∈ values)
    (bs : List Block) {R : Row D bs → Prop} (cm : Closed m R) (cs : Closed s R)
    (h : CutsFull a bs R) : Game D bs R := by
  induction bs with
  | nil => exact (h ⟨⟩).choose_spec.2
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    have next := fun v => ih (closed_tail hm.idem cm v) (closed_tail (hs.idem hm) cs v)
    cases q with
    | all =>
      intro v
      apply next v
      intro u
      obtain ⟨⟨w,r⟩, ⟨rfl,ha⟩,hc⟩ := h (v,u)
      exact ⟨r,ha,hc⟩
    | ex =>
      obtain ⟨r,_,hc⟩ := h (constantRow a _)
      obtain ⟨g,hg⟩ := greedy_exists hm cm hv hc.1
      obtain ⟨t,ht,hr⟩ := hg.1
      refine ⟨g, next g ?_⟩
      intro u
      obtain ⟨⟨v,r⟩,ha,hc'⟩ := h (fun _ => a,u)
      refine ⟨_,agrees_map hs.right bs _ _ _ ht ha,cuts_map hs.right bs t ht ?_ r hc'.2⟩
      intro x hx
      have z := cs (v,x) (g,t) hx hr
      change R ((fun i => s (v i) (g i)), _) at z
      have e : (fun i => s (v i) (g i)) = g := funext fun i => hs.below _ _ (hg.2 v hc'.1 i)
      simpa only [e] using z

/-- The outer and inner variable sorts of an ordinary two-block pp instance. -/
structure TwoBlock (B : RelTemplate D) (U E : Type) where
  atoms : List (Atom B (Sum U E))

def TwoBlockFull {B : RelTemplate D} (φ : TwoBlock B U E) :=
  ∀ u : U → D, ∃ e : E → D, MatrixHolds φ.atoms (Sum.elim u e)

def Atom.rename {B : RelTemplate D} (f : V → W) : Atom B V → Atom B W
  | .rel i args => .rel i (f ∘ args)
  | .eq x y => .eq (f x) (f y)

theorem Atom.rename_holds {B : RelTemplate D} (f : V → W) (v : W → D) (a : Atom B V) :
    (a.rename f).Holds v ↔ a.Holds (v ∘ f) := by cases a <;> rfl

def positionBlock : {bs : List Block} → Positions bs → Nat
  | _ :: _, .inl _ => 0
  | _ :: _, .inr p => positionBlock p + 1

def positionQuant : {bs : List Block} → Positions bs → Quant
  | b :: _, .inl _ => b.quant
  | _ :: _, .inr p => positionQuant p

/-- The additional universal plays the shared default. This also works without named pins. -/
abbrev Outer (bs : List Block) := Option {p : Positions bs // positionQuant p = .all}
abbrev Inner (bs : List Block) := Option (Fin bs.length) × {p : Positions bs // positionQuant p = .ex}

def copyName (bs : List Block) (cut : Option (Fin bs.length)) (p : Positions bs) :
    Sum (Outer bs) (Inner bs) :=
  let later := cut.any fun k => k.val < positionBlock p
  if h : positionQuant p = .all then .inl (if later then none else some ⟨p,h⟩)
  else .inr (if later then cut else none, ⟨p, by cases he : positionQuant p <;> simp_all⟩)

def cuts (bs : List Block) : List (Fin bs.length) :=
  (List.ofFn id).filter fun i => decide (bs[i].quant = .ex)

def compileToTwoBlock {B : RelTemplate D} (φ : Sentence B) : TwoBlock B (Outer φ.blocks) (Inner φ.blocks) :=
  ⟨(none :: (cuts φ.blocks).map some).flatMap fun cut =>
    φ.matrix.map (Atom.rename (copyName φ.blocks cut))⟩

theorem compileToTwoBlock_size {B : RelTemplate D} (φ : Sentence B) :
    (compileToTwoBlock φ).atoms.length ≤ (φ.blocks.length + 1) * φ.matrix.length := by
  have h : (cuts φ.blocks).length ≤ φ.blocks.length := by
    simpa only [cuts, List.length_ofFn] using List.length_filter_le
      (fun (i : Fin φ.blocks.length) => decide (φ.blocks[i].quant = .ex)) (List.ofFn id)
  have len (xs : List (Option (Fin φ.blocks.length))) :
      (xs.flatMap fun c => φ.matrix.map (Atom.rename (copyName φ.blocks c))).length =
      xs.length * φ.matrix.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  unfold compileToTwoBlock
  rw [len]
  simp only [List.length_cons, List.length_map]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)


def rowOf (bs : List Block) (f : Positions bs → D) : Row D bs :=
  match bs with
  | [] => ⟨⟩
  | _ :: bs => (f ∘ Sum.inl, rowOf bs (f ∘ Sum.inr))

@[simp] theorem rowOf_get (bs : List Block) (f : Positions bs → D) (p : Positions bs) :
    (rowOf bs f).get p = f p := by
  induction bs with
  | nil => exact nomatch p
  | cons b bs ih => cases p with
    | inl _ => rfl
    | inr i => exact ih _ i

private theorem default_iff (bs : List Block) (r : Row D bs) :
    DefaultRow a bs r ↔ ∀ p, positionQuant p = .all → r.get p = a := by
  induction bs with
  | nil => exact ⟨(fun _ p => nomatch p), fun _ => trivial⟩
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    cases q with
    | all =>
      constructor
      · intro h p hp
        cases p with
        | inl i => exact h.1 i
        | inr i => exact (ih _).mp h.2 i hp
      · exact fun h => ⟨fun i => h (.inl i) rfl, (ih _).mpr fun i => h (.inr i)⟩
    | ex =>
      constructor
      · intro h p hp
        cases p with
        | inl _ => contradiction
        | inr i => exact (ih _).mp h i hp
      · exact fun h => (ih _).mpr fun i => h (.inr i)

private theorem agrees_iff (bs : List Block) (u r : Row D bs) :
    Agrees D bs u r ↔ ∀ p, positionQuant p = .all → u.get p = r.get p := by
  induction bs with
  | nil => exact ⟨(fun _ p => nomatch p), fun _ => trivial⟩
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    cases q with
    | all =>
      constructor
      · intro h p hp
        cases p with
        | inl i => exact congrFun h.1 i
        | inr i => exact (ih _ _).mp h.2 i hp
      · exact fun h => ⟨funext fun i => h (.inl i) rfl, (ih _ _).mpr fun i => h (.inr i)⟩
    | ex =>
      constructor
      · intro h p hp
        cases p with
        | inl _ => contradiction
        | inr i => exact (ih _ _).mp h i hp
      · exact fun h => (ih _ _).mpr fun i => h (.inr i)

/-- Entries through the cut are shared. Later universal entries take the default. -/
private def AtCut (a : D) (bs : List Block) (k : Nat) (r t : Row D bs) :=
  ∀ p, (positionBlock p ≤ k → t.get p = r.get p) ∧
    (k < positionBlock p → positionQuant p = .all → t.get p = a)

private theorem atCut_zero (a : D) (r t : Row D (b :: bs)) :
    AtCut a (b :: bs) 0 r t ↔ t.1 = r.1 ∧ DefaultRow a bs t.2 := by
  constructor
  · exact fun h => ⟨funext fun i => (h (.inl i)).1 (Nat.zero_le _),
      (default_iff _ _).mpr fun i => (h (.inr i)).2 (Nat.zero_lt_succ _)⟩
  · rintro ⟨he,hd⟩ (i | i)
    · exact ⟨fun _ => congrFun he i, fun h => (Nat.lt_irrefl _ h).elim⟩
    · exact ⟨fun h => (Nat.not_succ_le_zero _ h).elim, fun _ => (default_iff _ _).mp hd i⟩

private theorem atCut_succ (a : D) (r t : Row D (b :: bs)) (k : Nat) :
    AtCut a (b :: bs) (k+1) r t ↔ t.1 = r.1 ∧ AtCut a bs k r.2 t.2 := by
  constructor
  · intro h
    exact ⟨funext fun i => (h (.inl i)).1 (Nat.zero_le _), fun i =>
      ⟨fun e => (h (.inr i)).1 (Nat.succ_le_succ e),
       fun e => (h (.inr i)).2 (Nat.succ_lt_succ e)⟩⟩
  · rintro ⟨he,hd⟩ (i | i)
    · exact ⟨fun _ => congrFun he i, fun h => (Nat.not_lt_zero _ h).elim⟩
    · exact ⟨fun e => (hd i).1 (Nat.le_of_succ_le_succ e),
             fun e => (hd i).2 (Nat.lt_of_succ_lt_succ e)⟩

private theorem cutChecks_iff (a : D) (bs : List Block) (R : Row D bs → Prop) (r : Row D bs) :
    CutChecks a bs R r ↔ R r ∧ ∀ k : Fin bs.length, bs[k].quant = .ex →
      ∃ t, R t ∧ AtCut a bs k r t := by
  induction bs with
  | nil => exact ⟨fun h => ⟨h,fun k => nomatch k⟩, And.left⟩
  | cons b bs ih =>
    have tail := ih (fun t => R (r.1,t)) r.2
    have lift (k : Fin bs.length) :
        (∃ t, R (r.1,t) ∧ AtCut a bs k r.2 t) ↔
        ∃ t, R t ∧ AtCut a (b :: bs) k.succ r t := by
      constructor
      · rintro ⟨t,hr,hc⟩
        exact ⟨(r.1,t),hr,(atCut_succ ..).mpr ⟨rfl,hc⟩⟩
      · rintro ⟨⟨v,t⟩,hr,hc⟩
        obtain ⟨eq,hd⟩ := (atCut_succ ..).mp hc
        exact ⟨t, by simpa only [← eq] using hr, hd⟩
    have base :
        Feasible (bs := bs) a (fun t => R (r.1,t)) ↔
        ∃ t, R t ∧ AtCut a (b :: bs) 0 r t := by
      constructor
      · rintro ⟨t,hd,hr⟩
        exact ⟨(r.1,t),hr,(atCut_zero ..).mpr ⟨rfl,hd⟩⟩
      · rintro ⟨⟨v,t⟩,hr,hc⟩
        obtain ⟨eq,hd⟩ := (atCut_zero ..).mp hc
        exact ⟨t,hd,by simpa only [← eq] using hr⟩
    obtain ⟨q,w⟩ := b
    cases q with
    | all =>
      constructor
      · intro h
        obtain ⟨hr,hh⟩ := tail.mp h
        exact ⟨hr,Fin.cases (fun e => by contradiction) (fun k e => (lift k).mp (hh k e))⟩
      · exact fun ⟨hr,hp⟩ => tail.mpr ⟨hr,fun k e => (lift k).mpr (hp k.succ e)⟩
    | ex =>
      constructor
      · rintro ⟨hf,h⟩
        obtain ⟨hr,hh⟩ := tail.mp h
        exact ⟨hr,Fin.cases (fun _ => base.mp hf) (fun k e => (lift k).mp (hh k e))⟩
      · exact fun ⟨hr,hp⟩ => ⟨base.mpr (hp 0 rfl),
          tail.mpr ⟨hr,fun k e => (lift k).mpr (hp k.succ e)⟩⟩

private theorem compiled_iff {B : RelTemplate D} (φ : Sentence B) (u : Outer φ.blocks → D)
    (e : Inner φ.blocks → D) :
    MatrixHolds (compileToTwoBlock φ).atoms (Sum.elim u e) ↔
    ∀ c ∈ none :: (cuts φ.blocks).map some,
      φ.Sat (rowOf _ (Sum.elim u e ∘ copyName _ c)) := by
  unfold MatrixHolds compileToTwoBlock Sentence.Sat MatrixHolds
  simp only [List.mem_flatMap, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h c hc v hv
    have z := h _ c hc v hv rfl
    rw [Atom.rename_holds] at z
    simpa only [funext (rowOf_get φ.blocks (Sum.elim u e ∘ copyName _ c))] using z
  · intro h _ c hc v hv eq
    subst_vars
    rw [Atom.rename_holds]
    simpa only [funext (rowOf_get φ.blocks (Sum.elim u e ∘ copyName _ c))] using h c hc v hv

private theorem cut_mem (bs : List Block) (i : Fin bs.length) :
    i ∈ cuts bs ↔ bs[i].quant = .ex := by
  simp [cuts, List.mem_ofFn]

private theorem build_copies {B : RelTemplate D} (φ : Sentence B) (u : Outer φ.blocks → D)
    (h : CutsFull (u none) φ.blocks φ.Sat) :
    ∃ e, MatrixHolds (compileToTwoBlock φ).atoms (Sum.elim u e) := by
  classical
  let universal (p : Positions φ.blocks) := if h : positionQuant p = .all then
    u (some ⟨p,h⟩) else u none
  obtain ⟨r,ha,hc⟩ := h (rowOf _ universal)
  obtain ⟨hr,aux⟩ := (cutChecks_iff ..).mp hc
  have agree (p) (hp : positionQuant p = .all) : u (some ⟨p,hp⟩) = r.get p := by
    simpa [universal, hp] using (agrees_iff ..).mp ha p hp
  let t (k : Fin φ.blocks.length) := if hk : φ.blocks[k].quant = .ex then (aux k hk).choose else r
  have spec (k : Fin φ.blocks.length) (hk : φ.blocks[k].quant = .ex) : φ.Sat (t k) ∧ AtCut (u none) _ k r (t k) := by
    simp only [t, dite_eq_left hk]; exact (aux k hk).choose_spec
  let e : Inner φ.blocks → D := fun (tag,p) => match tag with
    | none => r.get p.val
    | some k => (t k).get p.val
  refine ⟨e,(compiled_iff φ u e).mpr ?_⟩
  intro c hc
  have replace (v : Row D φ.blocks)
      (eq : ∀ p, Sum.elim u e (copyName _ c p) = v.get p) (hv : φ.Sat v) :
      φ.Sat (rowOf _ (Sum.elim u e ∘ copyName _ c)) := by
    unfold Sentence.Sat
    rw [funext (rowOf_get φ.blocks (Sum.elim u e ∘ copyName _ c))]
    rw [show (Sum.elim u e ∘ copyName _ c) = v.get from funext eq]
    exact hv
  cases c with
  | none =>
    apply replace r _ hr
    intro p
    cases hp : positionQuant p with
    | all => simpa [copyName,hp] using agree p hp
    | ex => simp [copyName,hp,e]
  | some k =>
    have hk : φ.blocks[k].quant = .ex := (cut_mem ..).mp (by simpa using hc)
    obtain ⟨ht,hc'⟩ := spec k hk
    apply replace (t k) _ ht
    intro p
    by_cases hl : k.val < positionBlock p
    · cases hp : positionQuant p with
      | all => simpa [copyName,hp,hl] using ((hc' p).2 hl hp).symm
      | ex => simp [copyName,hp,hl,e]
    · have eq := ((hc' p).1 (Nat.le_of_not_gt hl)).symm
      cases hp : positionQuant p with
      | all => simpa [copyName,hp,hl] using (agree p hp).trans eq
      | ex => simpa [copyName,hp,hl,e] using eq

private theorem read_copies {B : RelTemplate D} (φ : Sentence B) (a : D)
    (h : TwoBlockFull (compileToTwoBlock φ)) : CutsFull a φ.blocks φ.Sat := by
  intro v
  let u : Outer φ.blocks → D := fun
    | none => a
    | some p => v.get p.val
  obtain ⟨e,he⟩ := h u
  let r (c) := rowOf φ.blocks (Sum.elim u e ∘ copyName _ c)
  have ok := (compiled_iff φ u e).mp he
  refine ⟨r none, (agrees_iff ..).mpr ?_, (cutChecks_iff ..).mpr ⟨ok none (by simp),?_⟩⟩
  · intro p hp
    simp [r,copyName,hp,u]
  · intro k hk
    have mem := (cut_mem ..).mpr hk
    refine ⟨r (some k),ok _ (by simp [mem]),?_⟩
    intro p
    constructor
    · intro le
      have hl := Nat.not_lt.mpr le
      cases hp : positionQuant p <;> simp [r,copyName,hp,hl]
    · intro hl hp
      simp [r,copyName,hl,hp,u]

theorem finite_prefix_collapse {B : RelTemplate D} (φ : Sentence B) (values : List D)
    (complete : ∀ x : D, x ∈ values) (hm : MeetLaws meet) (hs : DefaultLaws meet s a)
    (pm : Preserves B meet) (ps : Preserves B s) :
    QCSPHolds φ ↔ TwoBlockFull (compileToTwoBlock φ) := by
  constructor
  · exact fun win u => build_copies φ u (game_cuts (u none) _ win)
  · exact fun h => cuts_game hm hs complete _ (φ.closed pm) (φ.closed ps) (read_copies φ a h)

theorem semilattice_prefix_collapse {B : RelTemplate (Fin n)} (φ : Sentence B)
    (hm : MeetLaws meet) (hs : DefaultLaws meet s a)
    (pm : Preserves B meet) (ps : Preserves B s) :
    QCSPHolds φ ↔ TwoBlockFull (compileToTwoBlock φ) :=
  finite_prefix_collapse φ (List.ofFn (fun i : Fin n => i))
    (fun x => List.mem_ofFn.mpr ⟨x,rfl⟩) hm hs pm ps


def flatMeet [DecidableEq D] (x y : Option D) : Option D := if x = y then x else none

def wildcardP (x : Option D) : Option D → Option D
  | some _ => x
  | none => none

theorem flatMeet_some_iff [DecidableEq D] (x y : Option D) (v : D) :
    flatMeet x y = some v ↔ x = some v ∧ y = some v := by
  by_cases h : x = y <;> simp_all [flatMeet] <;> grind

theorem flatMeet_and_p_hypotheses [DecidableEq D] (a : D) :
    MeetLaws (flatMeet (D := D)) ∧ DefaultLaws flatMeet wildcardP (some a) := by
  constructor
  · refine ⟨by simp [flatMeet], ?_, ?_⟩
    · intro x y
      by_cases x = y <;> simp_all [flatMeet, eq_comm]
    · intro x y z
      by_cases e : x = y <;> by_cases f : y = z <;> simp_all [flatMeet] <;> split <;> simp_all
  · refine ⟨fun _ => rfl, ?_⟩
    intro x y h
    cases y with
    | none => rfl
    | some v => exact ((flatMeet_some_iff ..).mp h).1

def flatAt [DecidableEq D] (c x y : D) := if x = y then x else c

def stableAt [DecidableEq D] (a c x y : D) := if x = y ∨ y = a then x else c

theorem stableAt_hypotheses [DecidableEq D] (a c : D) (hac : a ≠ c) :
    MeetLaws (flatAt c) ∧ DefaultLaws (flatAt c) (stableAt a c) a ∧
    ∀ x y, flatAt c x y = stableAt a c x (stableAt a c y x) := by
  refine ⟨⟨by simp [flatAt], ?_, ?_⟩, ⟨by simp [stableAt], ?_⟩, ?_⟩
  · intro x y
    by_cases x = y <;> simp_all [flatAt, eq_comm]
  · intro x y z
    by_cases x = y <;> by_cases y = z <;> simp_all [flatAt] <;> split <;> simp_all
  · intro x y
    by_cases x = y <;> by_cases y = a <;> simp_all [flatAt,stableAt] <;> grind
  · intro x y
    by_cases x = y <;> by_cases x = a <;> by_cases y = a <;>
      simp_all [stableAt,flatAt,eq_comm] <;> split <;> simp_all

end QCSPCircuit
