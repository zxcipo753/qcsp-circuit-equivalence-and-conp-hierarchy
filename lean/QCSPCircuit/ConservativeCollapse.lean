import QCSPCircuit.PrefixCollapse

namespace QCSPCircuit

def Essential (t : (Fin l → D) → E) (i : Fin l) :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ t x ≠ t y

private theorem collision_omits (f : Fin n → Fin n) {a b} (ne : a ≠ b) (eq : f a = f b) :
    ∃ c, ∀ x, f x ≠ c := by
  classical
  apply Classical.byContradiction
  intro h
  have surj c : ∃ x, f x = c := Classical.byContradiction (fun hn => h ⟨c,fun x e => hn ⟨x,e⟩⟩)
  let xs := (List.finRange n).erase a
  have sub : List.finRange n ⊆ xs.map f := by
    intro c _
    obtain ⟨x,rfl⟩ := surj c
    by_cases hx : x = a
    · subst x
      exact List.mem_map.mpr ⟨b,(List.mem_erase_of_ne ne.symm).mpr (List.mem_finRange b),eq.symm⟩
    · exact List.mem_map.mpr ⟨x,(List.mem_erase_of_ne hx).mpr (List.mem_finRange x),rfl⟩
  have len := (List.nodup_finRange n).length_le_of_subset sub
  simp only [xs,List.length_map,List.length_erase_of_mem (List.mem_finRange a),List.length_finRange] at len
  have := a.isLt
  omega

private theorem three_rows (t : (Fin l → Fin q) → Fin q) (onto : ∀ x, ∃ v, t v = x)
    (A B C : Fin l → Fin q) (ab : t A ≠ t B) (ac : t A ≠ t C) (bc : t B ≠ t C)
    (rep : ∀ i, A i = B i ∨ A i = C i ∨ B i = C i) :
    ∃ h : Fin l → Fin q → Fin q, (∀ i, ∃ c, ∀ x, h i x ≠ c) ∧ ∀ x, t (fun i => h i x) = x := by
  classical
  let pick (x : Fin q) := if x = t A then A else if x = t B then B else if x = t C then C else (onto x).choose
  have a : pick (t A) = A := by simp [pick]
  have b : pick (t B) = B := by simp [pick,Ne.symm ab]
  have c : pick (t C) = C := by simp [pick,Ne.symm ac,Ne.symm bc]
  refine ⟨fun i x => pick x i,?_,?_⟩
  · intro i
    rcases rep i with e | e | e
    · apply collision_omits _ ab
      simpa only [a,b] using e
    · apply collision_omits _ ac
      simpa only [a,c] using e
    · apply collision_omits _ bc
      simpa only [b,c] using e
  · intro x
    change t (pick x) = x
    unfold pick
    split <;> first | assumption | rfl | (split <;> first | assumption | rfl | (split <;> first | exact (onto x).choose_spec | grind)) | grind

/-- A two-row rectangle either has identical rows or a joint range of size at most two,
provided no three of its corners have pairwise distinct values. -/
private theorem rectangle (F : R → X → Y)
    (no : ∀ r s a b, F r a ≠ F s a → ∀ y, (y = F r b ∨ y = F s b) → y = F r a ∨ y = F s a)
    (r s : R) (ne : F r ≠ F s) :
    ∃ a b, a ≠ b ∧ ∀ j, (F r j = a ∨ F r j = b) ∧ (F s j = a ∨ F s j = b) := by
  classical
  have ex : ∃ j, F r j ≠ F s j := Classical.byContradiction fun h =>
    ne (funext fun j => Classical.byContradiction fun hn => h ⟨j,hn⟩)
  obtain ⟨j,hj⟩ := ex
  exact ⟨_,_,hj,fun k => ⟨no r s j k hj _ (.inl rfl),no r s j k hj _ (.inr rfl)⟩⟩

/-- An onto operation essential in two coordinates maps a product of proper subsets onto its carrier. -/
theorem slupecki_subset_surjection {q l : Nat} (hq : 3 ≤ q) (t : (Fin l → Fin q) → Fin q)
    (onto : ∀ x, ∃ v, t v = x) (essential : ∃ i j, i ≠ j ∧ Essential t i ∧ Essential t j) :
    ∃ h : Fin l → Fin q → Fin q, (∀ i, ∃ c, ∀ x, h i x ≠ c) ∧ ∀ x, t (fun i => h i x) = x := by
  classical
  obtain ⟨i,j,ij,⟨x,y,xy,tx⟩,⟨u,v,uv,tu⟩⟩ := essential
  let patch (r : Fin l → Fin q) (a : Fin q) (k : Fin l) := if k = i then a else r k
  let F r a := t (patch r a)
  have self r : patch r (r i) = r := funext fun k => by by_cases k = i <;> simp_all [patch]
  have eq : patch x (y i) = y := funext fun k => by by_cases k = i <;> simp_all [patch]
  let a := x i
  let b := y i
  have diff : F x a ≠ F x b := by simpa only [F,a,b,self,eq] using tx
  have rows : F u ≠ F v := by
    intro he
    have e := congrFun he (u i)
    change t (patch u (u i)) = t (patch v (u i)) at e
    rw [self,uv i ij,self] at e
    exact tu e
  apply Classical.byContradiction
  intro denied
  have no (r s) (c d) (h : F r c ≠ F s c) (z) (hz : z = F r d ∨ z = F s d) :
      z = F r c ∨ z = F s c := by
    apply Classical.byContradiction
    intro miss
    rcases hz with rfl | rfl
    · apply denied (three_rows t onto (patch r c) (patch s c) (patch r d) h
          (fun e => miss (.inl e.symm)) (fun e => miss (.inr e.symm)) ?_)
      intro k
      by_cases k = i <;> simp_all [patch]
    · apply denied (three_rows t onto (patch r c) (patch s c) (patch s d) h
          (fun e => miss (.inl e.symm)) (fun e => miss (.inr e.symm)) ?_)
      intro k
      by_cases k = i <;> simp_all [patch]
  have other : ∃ s, F x ≠ F s := by
    by_cases e : F x = F u
    · exact ⟨v,fun ev => rows (e.symm.trans ev)⟩
    · exact ⟨u,e⟩
  obtain ⟨s,hs⟩ := other
  have pair (s) (hs : F x ≠ F s) : ∀ k, F s k = F x a ∨ F s k = F x b := by
    obtain ⟨m,n,_,all⟩ := rectangle F no x s hs
    intro k
    have ha := (all a).1
    have hb := (all b).1
    have hk := (all k).2
    grind
  have onBase (k) : F x k = F x a ∨ F x k = F x b := by
    obtain ⟨m,n,_,all⟩ := rectangle F no x s hs
    have ha := (all a).1
    have hb := (all b).1
    have hk := (all k).1
    grind
  have cover (z : Fin q) : z = F x a ∨ z = F x b := by
    obtain ⟨r,hr⟩ := onto z
    have e : F r (r i) = z := by simpa only [F,self] using hr
    rw [← e]
    by_cases same : F x = F r
    · rw [← same]; exact onBase _
    · exact pair r same _
  have h0 := cover ⟨0,by omega⟩
  have h1 := cover ⟨1,by omega⟩
  have h2 := cover ⟨2,by omega⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have h0' := congrArg Fin.val h0 <;> have h1' := congrArg Fin.val h1 <;>
    have h2' := congrArg Fin.val h2 <;> simp only at h0' h1' h2' <;> omega

def Conservative (f : (Fin l → D) → D) := ∀ x, ∃ i, f x = x i

inductive AlgebraTerm (I : Type) (arity : I → Nat) (V : Type)
  | var (x : V)
  | app (i : I) (sub : Fin (arity i) → AlgebraTerm I arity V)

def AlgebraTerm.eval {arity : I → Nat} (ops : (i : I) → (Fin (arity i) → D) → D)
    (v : V → D) : AlgebraTerm I arity V → D
  | .var i => v i
  | .app i terms => ops i (fun j => (terms j).eval ops v)

theorem conservative_term {arity : I → Nat} (ops : (i : I) → (Fin (arity i) → D) → D)
    (hc : ∀ i, Conservative (ops i)) (term : AlgebraTerm I arity V) (v : V → D) :
    ∃ i, term.eval ops v = v i := by
  induction term with
  | var x => exact ⟨x,rfl⟩
  | app i sub ih =>
    obtain ⟨j,hj⟩ := hc i (fun j => (sub j).eval ops v)
    obtain ⟨z,hz⟩ := ih j
    exact ⟨z,hj.trans hz⟩

/-- The identities and cancellation laws of the difference operation on every affine group. -/
structure CancellativeHeap (m : D → D → D → D) : Prop where
  rightId : ∀ x y, m x y y = x
  leftId : ∀ x y, m y y x = x
  cancelLeft : ∀ a b x y, m x a b = m y a b → x = y
  cancelRight : ∀ a b x y, m a b x = m a b y → x = y

/-- A term operation of a subalgebra, transported by a surjective map onto a section. -/
theorem conservative_only_prime_two {arity : I → Nat} (ops : (i : I) → (Fin (arity i) → D) → D)
    (hc : ∀ i, Conservative (ops i)) (S : D → Prop) (quot : Subtype S → Q)
    (onto : ∀ v, ∃ x, quot x = v) (t : AlgebraTerm I arity (Fin 3))
    (m : Q → Q → Q → Q) (heap : CancellativeHeap m)
    (termOp : ∀ v : Fin 3 → Subtype S, ∃ h : S (t.eval ops fun i => (v i).val),
      quot ⟨_,h⟩ = m (quot (v 0)) (quot (v 1)) (quot (v 2))) :
    ∀ a b : Q, a ≠ b → ∀ c, c = a ∨ c = b := by
  have cons (a b c : Q) : m a b c = a ∨ m a b c = b ∨ m a b c = c := by
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    obtain ⟨z,rfl⟩ := onto c
    let v : Fin 3 → Subtype S := Fin.cases x (Fin.cases y (fun _ => z))
    obtain ⟨h,he⟩ := termOp v
    obtain ⟨i,hi⟩ := conservative_term ops hc t (fun j => (v j).val)
    have e := congrArg quot (Subtype.ext hi : (⟨_,h⟩ : Subtype S) = v i)
    rw [he] at e
    induction i using Fin.cases with
    | zero => exact .inl e
    | succ i => induction i using Fin.cases with
      | zero => exact .inr (.inl e)
      | succ i => exact .inr (.inr e)
  intro a b ab c
  by_cases cb : c = b
  · exact .inr cb
  · have middle (x : Q) (xb : x ≠ b) : m a b x = b := by
      rcases cons a b x with h | h | h
      · exact (xb (heap.cancelRight a b x b (h.trans (heap.rightId a b).symm))).elim
      · exact h
      · exact (ab (heap.cancelLeft b x a b (h.trans (heap.leftId x b).symm))).elim
    exact .inl (heap.cancelRight a b c a ((middle c cb).trans (middle a ab).symm))

def Taylor (t : (Fin l → D) → D) := ∀ i : Fin l,
  ∃ L R : Fin l → Bool, L i = false ∧ R i = true ∧ ∀ a b,
    t (fun j => if L j then b else a) = t (fun j => if R j then b else a)

def pickThree (i : Fin 3) (a b c : X) : X := Fin.cases a (Fin.cases b (fun _ => c)) i

private def Minor (t : (Fin l → D) → D) (whereTo : Fin l → Fin 3) (a b c : D) :=
  t (fun i => pickThree (whereTo i) a b c)

private def Projective (T : Bool → Bool → Bool → Bool) :=
  (∀ a b c, T a b c = a) ∨ (∀ a b c, T a b c = b) ∨ (∀ a b c, T a b c = c)

private theorem projections_force_projection (f : (Fin l → Bool) → Bool) (one : f (fun _ => true) = true)
    (all : ∀ sel, Projective (Minor f sel)) : ∃ i, ∀ x, f x = x i := by
  let chi (s : List (Fin l)) (j : Fin l) := decide (j ∈ s)
  have extract (s : List (Fin l)) (pos : f (chi s) = true) (nd : s.Nodup)
      (zero : f (fun _ => false) = false) : ∃ i, f (chi [i]) = true := by
    induction s with
    | nil =>
      have e : chi [] = (fun _ => false) := funext fun _ => by simp [chi]
      rw [e,zero] at pos
      contradiction
    | cons i s ih =>
      let sel (j : Fin l) : Fin 3 := if j = i then 0 else if j ∈ s then 1 else 2
      have eval (a b c) : Minor f sel a b c =
          f (fun j => if j = i then a else if j ∈ s then b else c) := by
        apply congrArg f
        funext j
        by_cases hi : j = i <;> by_cases hj : j ∈ s <;> simp [sel,pickThree,hi,hj] <;> rfl
      have joined : Minor f sel true true false = true := by
        rw [eval,← pos]
        apply congrArg f
        funext j
        by_cases j = i <;> by_cases j ∈ s <;> simp_all [chi]
      rcases all sel with first | second | third
      · refine ⟨i,?_⟩
        have e := first true false false
        rw [eval] at e
        simpa [chi] using e
      · apply ih _ (List.nodup_cons.mp nd).2
        have e := second false true false
        rw [eval] at e
        apply Eq.trans (congrArg f ?_) e
        funext j
        by_cases hi : j = i
        · subst j; simp [chi,(List.nodup_cons.mp nd).1]
        · simp [chi,hi]
      · rw [third] at joined
        contradiction
  have fzero : f (fun _ => false) = false := by
    rcases all (fun _ => 0) with h | h | h <;> exact h false false false
  have full : chi (List.finRange l) = fun _ => true := funext fun i => by simp [chi,List.mem_finRange]
  obtain ⟨i,hi⟩ := extract _ (full ▸ one) (List.nodup_finRange l) fzero
  refine ⟨i, fun x => ?_⟩
  let sel (j : Fin l) : Fin 3 := if j = i then 0 else if x j then 1 else 2
  have isolated : Minor f sel true false false = true := by
    apply Eq.trans _ hi
    apply congrArg f
    funext j
    by_cases h : j = i <;> cases e : x j <;> simp_all [sel,pickThree,chi] <;> exact (beq_eq_false_iff_ne.mpr h).symm
  have realize : Minor f sel (x i) true false = f x := by
    apply congrArg f
    funext j
    by_cases h : j = i <;> cases e : x j <;> simp_all [sel,pickThree] <;> rfl
  rcases all sel with first | second | third
  · exact realize.symm.trans (first _ _ _)
  · rw [second] at isolated; contradiction
  · rw [third] at isolated; contradiction

def BooleanCases (T : Bool → Bool → Bool → Bool) :=
  (∀ a b c, T a b c = (a && b)) ∨ (∀ a b c, T a b c = (a || b)) ∨
  (∀ a b c, T a b c = ((a && b) || (b && c) || (c && a))) ∨
  (∀ a b c, T a b c = xor (xor a b) c)

private def recipe (n : Fin 7) (T : X → X → X → X) (a b c : X) :=
  match n.val with
  | 0 => T a a b
  | 1 => T a b a
  | 2 => T a b b
  | 3 => T a b c
  | 4 => T a b (T a b c)
  | 5 => T a (T a b c) c
  | _ => T (T a b c) b c

private def truthTable (p q r s t u a b c : Bool) :=
  if a then (if b then (if c then true else u) else (if c then t else s))
  else (if b then (if c then r else q) else (if c then p else false))

private instance (T : Bool → Bool → Bool → Bool) : Decidable (Projective T) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))
private instance (T : Bool → Bool → Bool → Bool) : Decidable (BooleanCases T) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem table_classification (T : Bool → Bool → Bool → Bool)
    (h0 : T false false false = false) (h1 : T true true true = true) :
    Projective T ∨ ∃ n : Fin 7, BooleanCases (recipe n T) := by
  have cert : ∀ p q r s t u : Bool, Projective (truthTable p q r s t u) ∨
      ∃ n : Fin 7, BooleanCases (recipe n (truthTable p q r s t u)) := by decide +kernel
  have eq : truthTable (T false false true) (T false true false) (T false true true)
      (T true false false) (T true false true) (T true true false) = T := by
    funext a b c
    cases a <;> cases b <;> cases c <;> simp [truthTable,h0,h1]
  rw [← eq]
  exact cert ..

def pairValue (u v : D) (b : Bool) := if b then v else u

/-- The term uses only the given polymorphism and three variables. Its Boolean restriction
is one of the four operations (the binary operations ignore their third argument). -/
theorem boolean_conservative_taylor_cases [DecidableEq D] (t : (Fin l → D) → D)
    (hc : Conservative t) (ht : Taylor t) (u v : D) (uv : u ≠ v) :
    ∃ term : AlgebraTerm Unit (fun _ => l) (Fin 3),
      BooleanCases (fun a b c => decide (term.eval (fun _ => t)
        (fun i => pairValue u v (pickThree i a b c)) = v)) := by
  let enc := pairValue u v
  let f (w : Fin l → Bool) := decide (t (enc ∘ w) = v)
  have decode (b : Bool) : decide (enc b = v) = b := by cases b <;> simp [enc,pairValue,uv]
  have sound (w) : enc (f w) = t (enc ∘ w) := by
    obtain ⟨i,hi⟩ := hc (enc ∘ w)
    change enc (decide (t _ = v)) = _
    rw [hi]
    exact congrArg enc (decode (w i))
  have idem (b : Bool) : f (fun _ => b) = b := by
    obtain ⟨i,hi⟩ := hc (fun _ => enc b)
    exact (congrArg (fun y => decide (y = v)) hi).trans (decode b)
  have nonproj : ∃ s, ¬Projective (Minor f s) := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,proj⟩ := projections_force_projection f (idem true) (fun sel =>
      Classical.byContradiction fun e => h ⟨sel,e⟩)
    obtain ⟨L,R,hl,hr,ident⟩ := ht i
    have conv (w : Fin l → Bool) : enc ∘ w = fun j => if w j then v else u := rfl
    have equal : f L = f R := by simp only [f,conv,ident u v]
    rw [proj,proj,hl,hr] at equal
    contradiction
  obtain ⟨sel,hsel⟩ := nonproj
  have fixed (b : Bool) : Minor f sel b b b = b := by
    have e : (fun j => pickThree (sel j) b b b) = fun _ => b := by
      funext j
      generalize sel j = k
      exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) k
    exact (congrArg f e).trans (idem b)
  obtain ⟨n,works⟩ := (table_classification (Minor f sel) (fixed false) (fixed true)).resolve_left hsel
  let termOp (x y z : AlgebraTerm Unit (fun _ => l) (Fin 3)) :=
    AlgebraTerm.app () (fun j => pickThree (sel j) x y z)
  refine ⟨recipe n termOp (.var 0) (.var 1) (.var 2),?_⟩
  have eq : (fun a b c => decide ((recipe n termOp (.var 0) (.var 1) (.var 2)).eval (fun _ => t)
      (fun i => enc (pickThree i a b c)) = v)) = recipe n (Minor f sel) := by
    funext a b c
    let env (i : Fin 3) := enc (pickThree i a b c)
    have eval (x y z : AlgebraTerm Unit (fun _ => l) (Fin 3)) (p q r)
        (hx : x.eval (fun _ => t) env = enc p) (hy : y.eval (fun _ => t) env = enc q)
        (hz : z.eval (fun _ => t) env = enc r) :
        (termOp x y z).eval (fun _ => t) env = enc (Minor f sel p q r) := by
      apply Eq.trans _ (sound _).symm
      apply congrArg t
      funext j
      change (pickThree (sel j) x y z).eval _ env = enc (pickThree (sel j) p q r)
      generalize sel j = k
      exact Fin.cases hx (fun i => Fin.cases hy (fun _ => hz) i) k
    have x : (AlgebraTerm.var 0 : AlgebraTerm Unit (fun _ => l) (Fin 3)).eval (fun _ => t) env = enc a := rfl
    have y : (AlgebraTerm.var 1 : AlgebraTerm Unit (fun _ => l) (Fin 3)).eval (fun _ => t) env = enc b := rfl
    have z : (AlgebraTerm.var 2 : AlgebraTerm Unit (fun _ => l) (Fin 3)).eval (fun _ => t) env = enc c := rfl
    apply Eq.trans _ (decode _)
    apply congrArg (fun d => decide (d = v))
    change (recipe n termOp _ _ _).eval _ env = enc (recipe n _ _ _ _)
    unfold recipe
    split <;> repeat first | apply eval | exact x | exact y | exact z
  exact eq.symm ▸ works

end QCSPCircuit
