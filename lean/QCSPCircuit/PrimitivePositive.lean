import QCSPCircuit.PrefixCollapse

namespace QCSPCircuit

/-- A pp expression with local existential binders. -/
inductive PP (B : RelTemplate D) : Type → Type 1
  | atom : Atom B V → PP B V
  | and : PP B V → PP B V → PP B V
  | bind : PP B (Option V) → PP B V

def PP.eval {B : RelTemplate D} : {V : Type} → PP B V → (V → D) → Prop
  | _, .atom a, v => a.Holds v
  | _, .and p q, v => p.eval v ∧ q.eval v
  | _, .bind p, v => ∃ d, p.eval (fun x => x.elim d v)

def PP.rename {B : RelTemplate D} : {V W : Type} → (V → W) → PP B V → PP B W
  | _, _, f, .atom a => .atom (a.rename f)
  | _, _, f, .and p q => .and (p.rename f) (q.rename f)
  | _, _, f, .bind p => .bind (p.rename (Option.map f))

theorem PP.eval_rename {B : RelTemplate D} (p : PP B V) (f : V → W) (v : W → D) :
    (p.rename f).eval v ↔ p.eval (v ∘ f) := by
  induction p generalizing W with
  | atom a => exact a.rename_holds f v
  | and p q hp hq => exact and_congr (hp _ _) (hq _ _)
  | bind p ih =>
    apply exists_congr
    intro d
    apply (ih _ _).trans
    have eq : (fun (x : Option W) => x.elim d v) ∘ Option.map f =
        fun (x : Option _) => x.elim d (v ∘ f) := by funext x; cases x <;> rfl
    rw [eq]

def PP.size {B : RelTemplate D} : PP B V → Nat
  | .atom _ => 1
  | .and p q => p.size + q.size
  | .bind p => p.size

theorem PP.size_rename {B : RelTemplate D} (p : PP B V) (f : V → W) :
    (p.rename f).size = p.size := by
  induction p generalizing W with
  | atom => rfl
  | and p q hp hq => simp only [rename,size,hp,hq]
  | bind p ih => exact ih _

structure FlatPP (B : RelTemplate D) (V : Type) where
  locals : Type
  body : TwoBlock B V locals

private def bindName : Option V ⊕ E → V ⊕ Option E
  | .inl none => .inr none
  | .inl (some x) => .inl x
  | .inr y => .inr (some y)

def PP.flatten {D : Type} {B : RelTemplate D} {V : Type} (term : PP B V) : FlatPP B V := match term with
  | .atom a => ⟨Empty,⟨[a.rename Sum.inl]⟩⟩
  | .and p q =>
    let P := p.flatten
    let Q := q.flatten
    ⟨Sum P.locals Q.locals,⟨P.body.atoms.map (Atom.rename (Sum.map id Sum.inl)) ++
      Q.body.atoms.map (Atom.rename (Sum.map id Sum.inr))⟩⟩
  | .bind p =>
    let P := p.flatten
    ⟨Option P.locals,⟨P.body.atoms.map (Atom.rename bindName)⟩⟩
termination_by structural term

theorem PP.flatten_size {B : RelTemplate D} (p : PP B V) : p.flatten.body.atoms.length = p.size := by
  induction p with
  | atom => rfl
  | and p q hp hq => simp only [flatten,List.length_append,List.length_map,size,hp,hq]
  | bind p ih => simpa only [flatten,List.length_map,size] using ih

private theorem renaming_matrix {B : RelTemplate D} (atoms : List (Atom B V)) (f : V → W) (v : W → D) :
    MatrixHolds (atoms.map (Atom.rename f)) v ↔ MatrixHolds atoms (v ∘ f) := by
  simp only [MatrixHolds,List.forall_mem_map,Atom.rename_holds]

theorem PP.flatten_exact {B : RelTemplate D} (p : PP B V) (v : V → D) :
    p.eval v ↔ ∃ u, MatrixHolds p.flatten.body.atoms (Sum.elim v u) := by
  induction p with
  | atom a =>
    constructor
    · intro h
      refine ⟨Empty.elim,?_⟩
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact (Atom.rename_holds ..).mpr h
    · rintro ⟨u,hu⟩
      exact (Atom.rename_holds Sum.inl (Sum.elim v u) a).mp (hu _ (.head _))
  | and p q hp hq =>
    have test (u : p.flatten.locals ⊕ q.flatten.locals → D) :
        MatrixHolds (p.and q).flatten.body.atoms (Sum.elim v u) ↔
        MatrixHolds p.flatten.body.atoms (Sum.elim v (u ∘ Sum.inl)) ∧
        MatrixHolds q.flatten.body.atoms (Sum.elim v (u ∘ Sum.inr)) := by
      apply List.forall_mem_append.trans
      apply (and_congr (renaming_matrix p.flatten.body.atoms (Sum.map id Sum.inl) (Sum.elim v u))
        (renaming_matrix q.flatten.body.atoms (Sum.map id Sum.inr) (Sum.elim v u))).trans
      have side {Y : Type} (f : Y → _) : Sum.elim v u ∘ Sum.map id f = Sum.elim v (u ∘ f) := by
        funext x
        cases x <;> rfl
      rw [side,side]
    change p.eval v ∧ q.eval v ↔ _
    rw [hp,hq]
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      exact ⟨Sum.elim x y,(test _).mpr ⟨hx,hy⟩⟩
    · rintro ⟨u,hu⟩
      obtain ⟨hx,hy⟩ := (test _).mp hu
      exact ⟨⟨_,hx⟩,⟨_,hy⟩⟩
  | bind p ih =>
    have test (u : Option p.flatten.locals → D) :
        MatrixHolds (PP.bind p).flatten.body.atoms (Sum.elim v u) ↔
        MatrixHolds p.flatten.body.atoms (Sum.elim (fun x => x.elim (u none) v) (u ∘ some)) := by
      apply (renaming_matrix _ _ _).trans
      apply Iff.of_eq
      apply congrArg (MatrixHolds p.flatten.body.atoms)
      funext x
      rcases x with (_ | x) | y <;> rfl
    constructor
    · rintro ⟨d,hd⟩
      obtain ⟨w,hw⟩ := (ih _).mp hd
      exact ⟨fun x => x.elim d w,(test _).mpr hw⟩
    · rintro ⟨u,hu⟩
      exact ⟨u none,(ih _).mpr ⟨_,(test _).mp hu⟩⟩

end QCSPCircuit
