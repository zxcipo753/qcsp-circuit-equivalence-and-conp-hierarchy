import QCSPCircuit.WildcardBridge

namespace QCSPCircuit

def prefixWidth : List Block → Nat
  | [] => 0
  | b :: bs => b.width + prefixWidth bs

def prefixPosition : (bs : List Block) → Positions bs → Fin (prefixWidth bs)
  | _ :: bs, .inl i => i.castAdd (prefixWidth bs)
  | b :: bs, .inr i => (prefixPosition bs i).natAdd b.width

theorem prefixPosition_inj (bs : List Block) (x y : Positions bs)
    (h : prefixPosition bs x = prefixPosition bs y) : x = y := by
  induction bs with
  | nil => exact nomatch x
  | cons b bs ih =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Fin.ext (congrArg (fun t : Fin (prefixWidth (b::bs)) => t.val) h))
      | inr y => have e := congrArg Fin.val h; simp [prefixPosition] at e; omega
    | inr x =>
      cases y with
      | inl y => have e := congrArg Fin.val h; simp [prefixPosition] at e; omega
      | inr y =>
        apply congrArg Sum.inr
        apply ih
        apply Fin.ext
        have e := congrArg Fin.val h
        simpa [prefixPosition] using e

private def numberOption (f : V → Fin n) : Option V → Fin (n+1)
  | none => 0
  | some x => (f x).succ

private theorem numberOption_inj (f : V → Fin n) (hf : ∀ x y, f x = f y → x = y)
    (x y : Option V) (h : numberOption f x = numberOption f y) : x = y := by
  cases x <;> cases y <;> simp_all [numberOption] <;> first | exact hf _ _ h | have e := congrArg Fin.val h; simp at e

private def outer (bs : List Block) : Outer bs → Fin (prefixWidth bs+1) :=
  numberOption (fun x => prefixPosition bs x.val)

private def inner (bs : List Block) (x : Inner bs) : Fin ((bs.length+1)*prefixWidth bs) :=
  let k := numberOption id x.1
  let i := prefixPosition bs x.2.val
  ⟨i.val + prefixWidth bs*k.val, by
    calc i.val + prefixWidth bs*k.val < prefixWidth bs + prefixWidth bs*k.val := Nat.add_lt_add_right i.isLt _
         _ = prefixWidth bs*(k.val+1) := by rw [Nat.mul_succ,Nat.add_comm]
         _ ≤ prefixWidth bs*(bs.length+1) := Nat.mul_le_mul_left _ k.isLt
         _ = _ := Nat.mul_comm ..⟩

private theorem inner_inj (bs : List Block) (x y : Inner bs) (h : inner bs x = inner bs y) : x = y := by
  let n := prefixWidth bs
  let i := prefixPosition bs x.2.val
  let j := prefixPosition bs y.2.val
  let c := numberOption id x.1
  let d := numberOption id y.1
  have e : i.val+n*c.val = j.val+n*d.val := congrArg Fin.val h
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have r := congrArg (· % n) e
  have z := congrArg (· / n) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at r
  simp only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,Nat.zero_add] at z
  exact Prod.ext (numberOption_inj id (fun _ _ eq => eq) _ _ (Fin.ext z))
    (Subtype.ext (prefixPosition_inj bs _ _ (Fin.ext r)))

def numberedCopies {B : RelTemplate D} (φ : Sentence B) :
    TwoBlock B (Fin (prefixWidth φ.blocks + 1)) (Fin ((φ.blocks.length+1)*prefixWidth φ.blocks)) :=
  ⟨(compileToTwoBlock φ).atoms.map (Atom.rename (Sum.map (outer φ.blocks) (inner φ.blocks)))⟩

private theorem extendValues (d : D) (f : X → Y) (hf : ∀ x y, f x = f y → x = y) (v : X → D) :
    ∃ w : Y → D, ∀ x, w (f x) = v x := by
  classical
  refine ⟨fun y => if h : ∃ x, f x = y then v h.choose else d,?_⟩
  intro x
  have h : ∃ z, f z = f x := ⟨x,rfl⟩
  simp [hf _ _ h.choose_spec]

theorem numberedCopies_iff {B : RelTemplate D} (φ : Sentence B) (d : D) :
    TwoBlockFull (numberedCopies φ) ↔ TwoBlockFull (compileToTwoBlock φ) := by
  let f := outer φ.blocks
  let g := inner φ.blocks
  have lifted (v) (w) :
      MatrixHolds (numberedCopies φ).atoms (Sum.elim v w) ↔
      MatrixHolds (compileToTwoBlock φ).atoms (Sum.elim (v ∘ f) (w ∘ g)) := by
    have e : Sum.elim v w ∘ Sum.map f g = Sum.elim (v ∘ f) (w ∘ g) := by
      funext x; cases x <;> rfl
    simp only [numberedCopies,MatrixHolds,List.forall_mem_map,Atom.rename_holds]
    exact (congrArg (MatrixHolds (compileToTwoBlock φ).atoms) e).to_iff
  constructor
  · intro yes u
    obtain ⟨v,hv⟩ := extendValues d f (numberOption_inj _ (fun _ _ e => Subtype.ext (prefixPosition_inj _ _ _ e))) u
    obtain ⟨w,hw⟩ := yes v
    exact ⟨w ∘ g,(funext hv : v ∘ f = u) ▸ (lifted v w).mp hw⟩
  · intro yes v
    obtain ⟨e,he⟩ := yes (v ∘ f)
    obtain ⟨w,hw⟩ := extendValues d g (inner_inj _) e
    exact ⟨w,(lifted v w).mpr ((funext hw : w ∘ g = e) ▸ he)⟩

theorem wildcard_prefix_collapse (hk : 2 ≤ k) (A : FinAlg (Fin k)) (φ : Sentence (W A)) :
    QCSPHolds φ ↔ TwoBlockFull (numberedCopies φ) := by
  let a : Fin k := ⟨0,by omega⟩
  obtain ⟨hm,hs⟩ := flatMeet_and_p_hypotheses a
  obtain ⟨pm,ps⟩ := wildcard_preserves_flatMeet_and_p A
  exact (finite_prefix_collapse φ (none :: List.ofFn (fun i : Fin k => some i))
    (fun x => by cases x <;> simp [List.mem_ofFn]) hm hs pm ps).trans (numberedCopies_iff φ none).symm

def prefixToCircuits {A : FinAlg (Fin k)} (hk : 2 ≤ k) (φ : Sentence (W A)) :=
  qcspToCircuits hk (numberedCopies φ)

theorem prefixToCircuits_iff {A : FinAlg (Fin k)} (hk : 2 ≤ k) (φ : Sentence (W A)) :
    QCSPHolds φ ↔ (prefixToCircuits hk φ).Valid :=
  (wildcard_prefix_collapse hk A φ).trans (qcspToCircuits_iff hk _)

theorem prefixToCircuits_size {A : FinAlg (Fin k)} (hk : 2 ≤ k) (φ : Sentence (W A)) :
    (prefixToCircuits hk φ).circuit.nodes ≤ prefixWidth φ.blocks+1 +
      (φ.blocks.length+1)*prefixWidth φ.blocks + 6*((φ.blocks.length+1)*φ.matrix.length) ∧
    (prefixToCircuits hk φ).pairs.length ≤ 3*((φ.blocks.length+1)*φ.matrix.length) := by
  have a : (numberedCopies φ).atoms.length ≤ (φ.blocks.length+1)*φ.matrix.length := by
    simpa [numberedCopies] using compileToTwoBlock_size φ
  obtain ⟨b,c⟩ := qcspToCircuits_size hk (numberedCopies φ)
  exact ⟨Nat.le_trans b (Nat.add_le_add_left (Nat.mul_le_mul_left _ a) _),Nat.le_trans c (Nat.mul_le_mul_left _ a)⟩

end QCSPCircuit
