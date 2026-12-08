import QCSPCircuit.ConservativeCollapse
import QCSPCircuit.UnconditionalObstructions
import QCSPCircuit.PrefixCircuits

namespace QCSPCircuit

variable {D X : Type}

private theorem essential_congruence (t : (Fin l → D) → D) (x y : Fin l → D)
    (agree : ∀ i, Essential t i → x i = y i) : t x = t y := by
  classical
  let part (is : List (Fin l)) (j : Fin l) := if j ∈ is then y j else x j
  have stages (is : List (Fin l)) : t (part is) = t x := by
    induction is with
    | nil => simp [part]
    | cons i is ih =>
      rw [← ih]
      by_cases e : Essential t i
      · apply congrArg t; funext j
        by_cases h : j = i <;> simp_all [part]
      · exact Classical.byContradiction (fun ne => e ⟨_,_,fun j hj => by simp [part,hj],ne⟩)
  simpa [part] using (stages (List.finRange l)).symm

private theorem taylor_essential (hq : 2 ≤ q) (t : (Fin l → Fin q) → Fin q) (ht : Taylor t)
    (idem : ∀ a, t (fun _ => a) = a) : ∃ i j, i ≠ j ∧ Essential t i ∧ Essential t j := by
  classical
  let a : Fin q := ⟨0,by omega⟩
  let b : Fin q := ⟨1,by omega⟩
  have ne : a ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have ex : ∃ i, Essential t i := Classical.byContradiction fun h =>
    ne (((idem a).symm.trans (essential_congruence t _ _ (fun i e => False.elim (h ⟨i,e⟩)))).trans (idem b))
  obtain ⟨i,hi⟩ := ex
  apply Classical.byContradiction
  intro no
  have unique j (hj : Essential t j) : j = i := Classical.byContradiction (fun hn => no ⟨i,j,Ne.symm hn,hi,hj⟩)
  have proj (x) : t x = x i := (essential_congruence t x (fun _ => x i) (fun j hj => congrArg x (unique j hj))).trans (idem _)
  obtain ⟨s,r,hs,hr,h⟩ := ht i
  have e := h a b
  rw [proj,proj,hs,hr] at e
  exact ne e

/-- A coordinatewise transformation that fixes a common source outside one optional slot. -/
def OneDeviation (f : Fin n → X → D) :=
  ∃ d, ∃ active : Option (Fin n), ∀ i, active ≠ some i → ∀ x, f i x = d

private theorem termClosure (t : (Fin l → D) → D) (R : (Fin n → X → D) → Prop)
    (closed : ∀ f : Fin l → Fin n → X → D, (∀ j, R (f j)) → R (fun i x => t (fun j => f j i x)))
    (e : AlgebraTerm Unit (fun _ => l) V) (env : V → Fin n → X → D) (h : ∀ j, R (env j)) :
    R (fun i x => e.eval (fun _ => t) (fun j => env j i x)) := by
  induction e with
  | var j => exact h j
  | app op es ih => exact closed _ ih

private theorem twoColourProfiles [DecidableEq D] (t : (Fin l → D) → D) (hc : Conservative t) (ht : Taylor t)
    (R : (Fin n → X → D) → Prop) (base : ∀ f, OneDeviation f → R f)
    (closed : ∀ f : Fin l → Fin n → X → D, (∀ j, R (f j)) → R (fun i x => t (fun j => f j i x)))
    (u v : D) (uv : u ≠ v) (f : Fin n → X → Bool) :
    R (fun i x => pairValue u v (f i x)) := by
  classical
  let enc := pairValue u v
  let tr (a b c : D) : Fin 3 → D := Fin.cases a (Fin.cases b (fun _ : Fin 1 => c))
  obtain ⟨e,he⟩ := boolean_conservative_taylor_cases t hc ht u v uv
  let term (a b c : D) := e.eval (fun _ => t) (tr a b c)
  let T (a b c : Bool) := decide (term (enc a) (enc b) (enc c) = v)
  have eqT : (fun a b c => decide (e.eval (fun _ => t) (fun i => pairValue u v (pickThree i a b c)) = v)) = T := by
    funext a b c
    have eq : (fun i => pairValue u v (pickThree i a b c)) = tr (enc a) (enc b) (enc c) :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    rw [eq]
  rw [eqT] at he
  have actual (a b c) : term (enc a) (enc b) (enc c) = enc (T a b c) := by
    obtain ⟨j,eq⟩ := conservative_term (fun _ : Unit => t) (fun _ => hc) e (tr (enc a) (enc b) (enc c))
    have dec (b : Bool) : enc (decide (enc b = v)) = enc b := by cases b <;> simp [enc,pairValue,uv]
    have val (i : Fin 3) : ∃ b', tr (enc a) (enc b) (enc c) i = enc b' :=
      Fin.cases ⟨a,rfl⟩ (Fin.cases ⟨b,rfl⟩ (fun _ => ⟨c,rfl⟩)) i
    obtain ⟨z,hz⟩ := val j
    have zz : term (enc a) (enc b) (enc c) = enc z := eq.trans hz
    simp only [T,zz,dec]
  obtain ⟨neutral,constant,idLaw⟩ : ∃ neutral constant : Bool, ∀ b,
      T neutral b constant = b ∧ T b neutral constant = b := by
    rcases he with h|h|h|h
    · exact ⟨true,false,fun b => by simp [h]⟩
    · exact ⟨false,false,fun b => by simp [h]⟩
    · exact ⟨false,true,fun b => by cases b <;> simp [h]⟩
    · exact ⟨false,false,fun b => by cases b <;> simp [h]⟩
  let restricted (s : List (Fin n)) (i : Fin n) (x : X) := enc (if i ∈ s then f i x else neutral)
  have build (s : List (Fin n)) (nd : s.Nodup) : R (restricted s) := by
    induction s with
    | nil => exact base _ ⟨enc neutral,none,by simp [restricted]⟩
    | cons j s ih =>
      have fresh := (List.nodup_cons.mp nd).1
      have prior := ih (List.nodup_cons.mp nd).2
      let env (p : Fin 3) : Fin n → X → D := Fin.cases (restricted s)
        (Fin.cases (restricted [j]) (fun _ => fun _ _ => enc constant)) p
      have terms : ∀ p, R (env p) := Fin.cases prior (Fin.cases (base _
        ⟨enc neutral,some j,by intro i hi x; change restricted [j] i x = _; simp [restricted,show i ≠ j from fun eq => hi (congrArg some eq.symm)]⟩)
        (fun _ => base _ ⟨enc constant,none,fun _ _ _ => rfl⟩))
      have hit := termClosure t R closed e env terms
      have eq : (fun i x => e.eval (fun _ => t) (fun j => env j i x)) = restricted (j::s) := by
        funext i x
        have make : (fun p => env p i x) = tr (restricted s i x) (restricted [j] i x) (enc constant) :=
          funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
        rw [make]
        change term _ _ _ = _
        by_cases ji : i = j
        · subst i; simp [restricted,fresh,actual,(idLaw _).1]
        · simp only [restricted,List.mem_cons,ji,false_or,actual]
          exact congrArg enc (idLaw _).2
      exact eq ▸ hit
  simpa [restricted] using build (List.finRange n) (List.nodup_finRange n)

private def skipOmitted (c : Fin (q+1)) (x : Fin q) : Fin (q+1) :=
  if x.castSucc = c then Fin.last _ else x.castSucc

private theorem skip_inj (c : Fin (q+1)) (x y : Fin q) (e : skipOmitted c x = skipOmitted c y) : x = y := by
  unfold skipOmitted at e
  by_cases hx : x.castSucc = c <;> by_cases hy : y.castSucc = c <;> simp only [hx,hy,ite_true,ite_false] at e
  · exact Fin.ext (congrArg (fun t : Fin (q+1) => t.val) (hx.trans hy.symm))
  · have h : q = y.val := congrArg Fin.val e; omega
  · have h : x.val = q := congrArg Fin.val e; omega
  · exact Fin.ext (congrArg (fun t : Fin (q+1) => t.val) e)

private theorem skip_image (c x : Fin (q+1)) (ne : x ≠ c) : ∃ y, skipOmitted c y = x := by
  by_cases h : x.val < q
  · let y : Fin q := ⟨x.val,h⟩
    have e : y.castSucc = x := Fin.ext rfl
    exact ⟨y,by simp [skipOmitted,e,ne]⟩
  · have e : x = Fin.last q := Fin.ext (by simp; omega)
    have hc : c.val < q := by
      have neq : x.val ≠ c.val := fun h => ne (Fin.ext h)
      omega
    let y : Fin q := ⟨c.val,hc⟩
    exact ⟨y,by simp [skipOmitted,show y.castSucc = c from Fin.ext rfl,e]⟩

private theorem profileInduction [DecidableEq D] (t : (Fin l → D) → D) (hc : Conservative t) (ht : Taylor t)
    (R : (Fin n → X → D) → Prop) (base : ∀ f, OneDeviation f → R f)
    (closed : ∀ f : Fin l → Fin n → X → D, (∀ j, R (f j)) → R (fun i x => t (fun j => f j i x)))
    (d : Nat) (hd : 0 < d) (emb : Fin d → D) (inj : ∀ x y, emb x = emb y → x = y) (f : Fin n → X → Fin d) :
    R (fun i x => emb (f i x)) := by
  classical
  induction d with
  | zero => contradiction
  | succ d ih =>
    by_cases sm : d < 2
    · match d with
      | 0 => exact base _ ⟨emb 0,none,fun i _ x => congrArg emb (Fin.ext (by have := (f i x).isLt; omega))⟩
      | 1 =>
        let u := emb 0
        let v := emb 1
        have uv : u ≠ v := fun h => (by decide : (0 : Fin 2) ≠ 1) (inj _ _ h)
        have eq (a : Fin 2) : emb a = pairValue u v (decide (a = 1)) := by
          induction a using Fin.cases with
          | zero => rfl
          | succ a => have e : a = 0 := Fin.ext (by omega); subst a; rfl
        simpa only [← eq] using twoColourProfiles t hc ht R base closed u v uv (fun i x => decide (f i x = 1))
      | _+2 => omega
    · let F (x : Fin l → Fin (d+1)) := x ((hc (emb ∘ x)).choose)
      have lift (x) : emb (F x) = t (emb ∘ x) := (hc (emb ∘ x)).choose_spec.symm
      have idem (a) : F (fun _ => a) = a := rfl
      have tay : Taylor F := by
        intro i
        obtain ⟨s,r,hs,hr,h⟩ := ht i
        refine ⟨s,r,hs,hr,fun a b => inj _ _ ?_⟩
        refine (lift (fun j => if s j then b else a)).trans (Eq.trans ?_ (lift (fun j => if r j then b else a)).symm)
        have distrib (b : Bool) (x y : Fin (d+1)) : emb (if b then x else y) = (if b then emb x else emb y) := by cases b <;> rfl
        simpa only [Function.comp_def,distrib] using h (emb a) (emb b)
      obtain ⟨branches,omits,surj⟩ := slupecki_subset_surjection (by omega : 3 ≤ d+1) F
        (fun a => ⟨fun _ => a,idem a⟩) (taylor_essential (by omega) F tay idem)
      have branch j : R (fun i x => emb (branches j (f i x))) := by
        obtain ⟨c,om⟩ := omits j
        let g (i : Fin n) (x : X) := (skip_image c (branches j (f i x)) (om _)).choose
        have ok i x : skipOmitted c (g i x) = branches j (f i x) := (skip_image c (branches j (f i x)) (om _)).choose_spec
        have hh := ih (by omega) (emb ∘ skipOmitted c) (fun _ _ eq => skip_inj c _ _ (inj _ _ eq)) g
        simpa only [Function.comp_apply,ok] using hh
      have he i x : t (fun j => emb (branches j (f i x))) = emb (f i x) :=
        (lift (fun j => branches j (f i x))).symm.trans (congrArg emb (surj (f i x)))
      simpa only [he] using closed _ branch


/-- Each universal coordinate is relabelled before the move reaches the matrix. -/
def MappedGame (D X : Type) : (bs : List Block) → (Positions bs → X → D) → (Row D bs → Prop) → Prop
  | [], _, R => R ⟨⟩
  | ⟨.all,w⟩ :: bs, f, R => ∀ v : Fin w → X, MappedGame D X bs (f ∘ Sum.inr)
      (fun r => R (fun j => f (.inl j) (v j), r))
  | ⟨.ex,_⟩ :: bs, f, R => ∃ v, MappedGame D X bs (f ∘ Sum.inr) (fun r => R (v,r))

private theorem identity_game (bs : List Block) (R : Row D bs → Prop) :
    MappedGame D D bs (fun _ => id) R ↔ Game D bs R := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | mk q w => cases q with
      | all => exact forall_congr' fun v => ih (fun r => R (v,r))
      | ex => exact exists_congr fun v => ih (fun r => R (v,r))

private theorem remap_game (bs : List Block) (R : Row D bs → Prop) (f g : Positions bs → X → D)
    (h : ∀ i x, ∃ z, f i z = g i x) (win : MappedGame D X bs f R) :
    MappedGame D X bs g R := by
  induction bs with
  | nil => exact win
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    cases q with
    | all =>
      intro v
      let z j := (h (.inl j) (v j)).choose
      have eq : (fun j => f (.inl j) (z j)) = fun j => g (.inl j) (v j) :=
        funext (fun j => (h (.inl j) (v j)).choose_spec)
      have zwin := win z
      rw [eq] at zwin
      exact ih _ _ _ (fun i => h (.inr i)) zwin
    | ex =>
      obtain ⟨v,wins⟩ := win
      exact ⟨v,ih _ _ _ (fun i => h (.inr i)) wins⟩

private def combineRows (t : (Fin l → D) → D) : (bs : List Block) → (Fin l → Row D bs) → Row D bs
  | [], _ => ⟨⟩
  | _::bs,rows => (fun i => t (fun j => (rows j).1 i),combineRows t bs (fun j => (rows j).2))

private theorem combine_get (t : (Fin l → D) → D) (bs : List Block) (rows : Fin l → Row D bs) (p : Positions bs) :
    (combineRows t bs rows).get p = t (fun j => (rows j).get p) := by
  induction bs with
  | nil => exact nomatch p
  | cons b bs ih => cases p with
    | inl => rfl
    | inr i => exact ih _ i

private theorem composeGames (t : (Fin l → D) → D) (bs : List Block)
    (R : Fin l → Row D bs → Prop) (S : Row D bs → Prop)
    (f : Fin l → Positions bs → X → D) (g : Positions bs → X → D)
    (restores : ∀ p x, t (fun j => f j p x) = g p x)
    (pres : ∀ rows, (∀ j, R j (rows j)) → S (combineRows t bs rows))
    (wins : ∀ j, MappedGame D X bs (f j) (R j)) : MappedGame D X bs g S := by
  induction bs with
  | nil => exact pres (fun _ => ⟨⟩) wins
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    cases q with
    | all =>
      intro v
      apply ih (fun j r => R j (fun i => f j (.inl i) (v i),r)) _ (fun j => f j ∘ Sum.inr) _
        (fun p => restores (.inr p)) _ (fun j => wins j v)
      intro rows hr
      have hit := pres (fun j => (fun i => f j (.inl i) (v i),rows j)) hr
      change S ((fun i => t (fun j => f j (.inl i) (v i))),_) at hit
      have eq : (fun i => t (fun j => f j (.inl i) (v i))) = fun i => g (.inl i) (v i) := funext (fun i => restores (.inl i) (v i))
      rwa [eq] at hit
    | ex =>
      let v j := (wins j).choose
      refine ⟨fun i => t (fun j => v j i),ih (fun j r => R j (v j,r)) _ (fun j => f j ∘ Sum.inr) _
        (fun p => restores (.inr p)) (fun rows hr => pres (fun j => (v j,rows j)) hr) (fun j => (wins j).choose_spec)⟩

private theorem sat_combine {B : RelTemplate D} (φ : Sentence B) (t : (Fin l → D) → D) (poly : Polymorphism B t)
    (rs : Fin l → Row D φ.blocks) (h : ∀ j, φ.Sat (rs j)) : φ.Sat (combineRows t φ.blocks rs) := by
  intro a ha
  have hx j := h j a ha
  cases a with
  | eq x y =>
    change (combineRows t _ _).get x = (combineRows t _ _).get y
    rw [combine_get,combine_get]
    exact congrArg t (funext hx)
  | rel i args =>
    change B.rel i ((combineRows t _ _).get ∘ args)
    simpa only [Function.comp_def,combine_get] using poly i (fun j => (rs j).get ∘ args) hx

/-- Each restricted game is independent. The optional active slot is free;
all other universal variables take the common source value. -/
def WidthOneWins {B : RelTemplate D} (φ : Sentence B) := ∀ a : D, ∀ slot : Option (Fin (prefixWidth φ.blocks)),
  MappedGame D D φ.blocks (fun p x => if slot = some (prefixPosition φ.blocks p) then x else a) φ.Sat

theorem conservative_width1_collapsible {B : RelTemplate (Fin d)} (hd : 0 < d) (φ : Sentence B)
    (t : (Fin l → Fin d) → Fin d) (hc : Conservative t) (ht : Taylor t) (poly : Polymorphism B t) :
    QCSPHolds φ ↔ WidthOneWins φ := by
  let bs := φ.blocks
  let R (f : Fin (prefixWidth bs) → Fin d → Fin d) :=
    MappedGame (Fin d) (Fin d) bs (fun p => f (prefixPosition bs p)) φ.Sat
  constructor
  · intro win a slot
    exact remap_game bs φ.Sat (fun _ => id) _ (fun _ x => ⟨_,rfl⟩) ((identity_game ..).mpr win)
  · intro wins
    have base (f) (one : OneDeviation f) : R f := by
      obtain ⟨a,s,hs⟩ := one
      apply remap_game _ _ _ _ _ (wins a s)
      intro p x
      refine ⟨f (prefixPosition bs p) x,?_⟩
      change (if s = some (prefixPosition bs p) then _ else _) = _
      by_cases eq : s = some (prefixPosition bs p)
      · simp [eq]
      · simpa [eq] using (hs _ eq x).symm
    have closed (fs : Fin l → Fin (prefixWidth bs) → Fin d → Fin d) (h : ∀ j, R (fs j)) :
        R (fun i x => t (fun j => fs j i x)) :=
      composeGames t bs (fun _ => φ.Sat) φ.Sat (fun j p => fs j (prefixPosition bs p)) _
        (fun _ _ => rfl) (sat_combine φ t poly) h
    exact (identity_game ..).mp (profileInduction t hc ht R base closed d hd id (fun _ _ e => e) (fun _ => id))

end QCSPCircuit
