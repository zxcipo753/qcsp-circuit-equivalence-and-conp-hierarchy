import QCSPCircuit.CausalStrategies

namespace QCSPCircuit


/-- A pinned conjunction with finite existential blocks. Variables in distinct branches are local. -/
inductive PinnedFormula (B : RelTemplate D) : Type → Type 1
  | atoms (xs : List (Atom B V)) : PinnedFormula B V
  | and : PinnedFormula B V → PinnedFormula B V → PinnedFormula B V
  | bind (n : Nat) : PinnedFormula B (Fin n ⊕ V) → PinnedFormula B V

def PinnedFormula.eval {B : RelTemplate D} : {V : Type} → PinnedFormula B V → (V → D) → Prop
  | _, .atoms xs, v => MatrixHolds xs v
  | _, .and p q,v => p.eval v ∧ q.eval v
  | _, .bind _ p,v => ∃ u, p.eval (Sum.elim u v)

def PinnedFormula.count {B : RelTemplate D} : {V : Type} → PinnedFormula B V → Nat
  | _, .atoms xs => xs.length
  | _, .and p q => p.count + q.count
  | _, .bind _ p => p.count

private def conjunction {B : RelTemplate D} (xs : List X) (f : X → PinnedFormula B V) :=
  xs.foldr (fun x rest => (f x).and rest) (.atoms [])

private theorem conjunction_iff {B : RelTemplate D} (xs : List X) (f : X → PinnedFormula B V) (v : V → D) :
    (conjunction xs f).eval v ↔ ∀ x ∈ xs, (f x).eval v := by
  induction xs with
  | nil => simp [conjunction,PinnedFormula.eval,MatrixHolds]
  | cons x xs ih => rw [List.forall_mem_cons]; exact and_congr Iff.rfl ih

private theorem conjunction_bound {B : RelTemplate D} (xs : List X) (f : X → PinnedFormula B V)
    (h : ∀ x ∈ xs, (f x).count ≤ cap) : (conjunction xs f).count ≤ xs.length*cap := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change (f x).count + (conjunction xs f).count ≤ (xs.length+1)*cap
    rw [Nat.succ_mul,Nat.add_comm _ cap]
    exact Nat.add_le_add (h _ (.head _)) (ih (fun z hz => h z (.tail _ hz)))

private instance positionsDec : (bs : List Block) → DecidableEq (Positions bs)
  | [] => inferInstanceAs (DecidableEq Empty)
  | b::bs => letI := positionsDec bs; inferInstanceAs (DecidableEq (Fin b.width ⊕ Positions bs))

private def posList : (bs : List Block) → List (Positions bs)
  | [] => []
  | b::bs => (List.finRange b.width).map Sum.inl ++ (posList bs).map Sum.inr

private theorem posList_complete (bs : List Block) (p : Positions bs) : p ∈ posList bs := by
  induction bs with
  | nil => exact nomatch p
  | cons b bs ih => cases p with
    | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
    | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,ih _,rfl⟩)

private theorem posList_length (bs : List Block) : (posList bs).length = prefixWidth bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ((List.finRange b.width).map (Sum.inl (β := Positions bs)) ++ (posList bs).map Sum.inr).length = _
    simp [prefixWidth,ih]

private def tailSlot (s : Option (A ⊕ B)) : Option B := s.bind (Sum.elim (fun _ => none) some)

private def headSlot (s : Option (A ⊕ B)) : Option A := s.bind (Sum.elim some (fun _ => none))

private theorem tail_eq (s : Option (A ⊕ B)) (p : B) : tailSlot s = some p ↔ s = some (.inr p) := by
  rcases s with _ | (v|v) <;> simp [tailSlot]
private theorem head_eq (s : Option (A ⊕ B)) (p : A) : headSlot s = some p ↔ s = some (.inl p) := by
  rcases s with _ | (v|v) <;> simp [headSlot]

private def fixNames (pins : D → V) (move : A → D) : (A ⊕ P) ⊕ V → P ⊕ V :=
  Sum.elim (Sum.elim (Sum.inr ∘ pins ∘ move) Sum.inl) Sum.inr
private def bindNames : (A ⊕ P) ⊕ V → P ⊕ (A ⊕ V) :=
  Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) (Sum.inr ∘ Sum.inr)

private def fixedAtoms {B : RelTemplate D} (pins : D → V) (v : A → D) (xs : List (Atom B ((A ⊕ P) ⊕ V))) :=
  xs.map (Atom.rename (fixNames pins v))

private def restrictedCopy {B : RelTemplate (Fin k)} (a : Fin k) :
    (bs : List Block) → Option (Positions bs) → {V : Type} → (Fin k → V) →
    List (Atom B (Positions bs ⊕ V)) → PinnedFormula B V
  | [],_,_,_,xs => .atoms (xs.map (Atom.rename (Sum.elim Empty.elim id)))
  | ⟨.ex,w⟩::bs,s,_,pins,xs =>
    .bind w (restrictedCopy a bs (tailSlot s) (Sum.inr ∘ pins) (xs.map (Atom.rename bindNames)))
  | ⟨.all,_⟩::bs,s,_,pins,xs =>
    match headSlot s with
    | none => restrictedCopy a bs (tailSlot s) pins (fixedAtoms pins (fun _ => a) xs)
    | some j => conjunction (List.finRange k) fun b =>
      restrictedCopy a bs none pins (fixedAtoms pins (fun i => if j = i then b else a) xs)

private def relabel (a : D) (bs : List Block) (s : Option (Positions bs)) (p : Positions bs) (x : D) :=
  if s = some p then x else a

private theorem renameMatrix {W : Type} {B : RelTemplate D} (xs : List (Atom B V)) (f : V → W) (w : W → D) :
    MatrixHolds (xs.map (Atom.rename f)) w ↔ MatrixHolds xs (w ∘ f) := by
  simp only [MatrixHolds,List.forall_mem_map,Atom.rename_holds]

private theorem fixed_spec {B : RelTemplate D} (pins : D → V) (val : V → D) (ok : ∀ d, val (pins d) = d)
    (move : Fin w → D) (bs : List Block) (xs : List (Atom B ((Fin w ⊕ Positions bs) ⊕ V))) (r : Row D bs) :
    MatrixHolds (fixedAtoms pins move xs) (Sum.elim r.get val) =
      MatrixHolds xs (Sum.elim (Row.get (bs := ⟨.all,w⟩ :: bs) (move,r)) val) := by
  have eq : Sum.elim r.get val ∘ fixNames pins move = Sum.elim (Row.get (bs := ⟨.all,w⟩ :: bs) (move,r)) val := by
    funext p
    rcases p with (i|p)|v
    · exact ok _
    · rfl
    · rfl
  simp only [fixedAtoms,MatrixHolds,List.forall_mem_map,Atom.rename_holds,eq] <;> rfl

private theorem restricted_spec {B : RelTemplate (Fin k)} (a : Fin k) (bs : List Block) (s : Option (Positions bs))
    (pins : Fin k → V) (xs : List (Atom B (Positions bs ⊕ V))) (val : V → Fin k) (ok : ∀ d, val (pins d) = d) :
    (restrictedCopy a bs s pins xs).eval val ↔ MappedGame (Fin k) (Fin k) bs (relabel a bs s)
      (fun r => MatrixHolds xs (Sum.elim r.get val)) := by
  induction bs generalizing V with
  | nil =>
    let f : Positions [] ⊕ V → V := Sum.elim Empty.elim id
    have eq : val ∘ f = Sum.elim (Row.get (bs := []) (D := Fin k) ⟨⟩) val := by
      funext p; rcases p with q | q; exact nomatch q; rfl
    exact (renameMatrix xs f val).trans (congrArg (MatrixHolds xs) eq).to_iff
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    have sameTail : relabel a bs (tailSlot s) = relabel a (⟨q,w⟩::bs) s ∘ Sum.inr := by
      funext p x
      change (if tailSlot s = some p then x else a) = (if s = some (.inr p) then x else a)
      by_cases h : s = some (.inr p)
      · exact (ite_eq_left ((tail_eq s p).mpr h)).trans (ite_eq_left h).symm
      · exact (ite_eq_right (fun e => h ((tail_eq s p).mp e))).trans (ite_eq_right h).symm
    cases q with
    | ex =>
      apply exists_congr
      intro v
      rw [ih (tailSlot s) (Sum.inr ∘ pins) (xs.map (Atom.rename bindNames)) (Sum.elim v val) (fun d => ok d),sameTail]
      apply Iff.of_eq
      apply congrArg (MappedGame _ _ _ _)
      funext r
      have e : Sum.elim r.get (Sum.elim v val) ∘ bindNames =
          Sum.elim (Row.get (bs := ⟨.ex,w⟩::bs) (v,r)) val := by
        funext p; rcases p with (i|p)|z <;> rfl
      exact propext ((renameMatrix xs bindNames _).trans (congrArg (MatrixHolds xs) e).to_iff)
    | all =>
      have changeMove (v : Fin w → Fin k) :
          MappedGame _ _ bs (relabel a (⟨.all,w⟩::bs) s ∘ Sum.inr)
            (fun r => MatrixHolds (fixedAtoms pins v xs) (Sum.elim r.get val)) =
          MappedGame _ _ bs (relabel a (⟨.all,w⟩::bs) s ∘ Sum.inr)
            (fun r => MatrixHolds xs (Sum.elim (Row.get (bs := ⟨.all,w⟩::bs) (v,r)) val)) :=
        congrArg (MappedGame _ _ _ _) (funext (fixed_spec pins val ok v bs xs))
      cases hh : headSlot s with
      | none =>
        have move (v : Fin w → Fin k) : (fun i => relabel a (⟨.all,w⟩::bs) s (.inl i) (v i)) = fun _ => a := by
          funext i
          have no : s ≠ some (.inl i) := fun e => by have := (head_eq s i).mpr e; rw [hh] at this; contradiction
          simp [relabel,no]
        simp only [restrictedCopy,hh,ih _ _ _ val ok,sameTail,MappedGame,move]
        exact ⟨fun h _ => (changeMove _).mp h,fun h => (changeMove _).mpr (h (fun _ => a))⟩
      | some j =>
        have ts : tailSlot s = none := by
          have eq := (head_eq s j).mp hh
          simp [eq,tailSlot]
        have move (v : Fin w → Fin k) : (fun i => relabel a (⟨.all,w⟩::bs) s (.inl i) (v i)) =
            fun i => if j = i then v j else a := by
          funext i
          have ss := (head_eq s j).mp hh
          unfold relabel
          by_cases e : j = i
          · subst i; exact (ite_eq_left ss).trans (ite_eq_left rfl).symm
          · have ne : s ≠ some (.inl i) := fun h => e (Sum.inl.inj (Option.some.inj (ss.symm.trans h)))
            exact (ite_eq_right ne).trans (ite_eq_right e).symm
        simp only [restrictedCopy,hh,conjunction_iff,List.mem_finRange,forall_const,ih _ _ _ val ok,
          ← ts,sameTail,MappedGame,move]
        exact ⟨fun h v => (changeMove _).mp (h (v j)),fun h b => (changeMove _).mpr (h (fun _ => b))⟩

/-- The root variables name the pinned domain elements. Conjunctions keep different games independent. -/
def conservativeCopy {B : RelTemplate (Fin k)} (φ : Sentence B) : PinnedFormula B (Fin k) :=
  conjunction (List.finRange k) (fun a => conjunction (none :: (posList φ.blocks).map some)
    (fun s => restrictedCopy a φ.blocks s id (φ.matrix.map (Atom.rename Sum.inl))))

private theorem copy_width_one {B : RelTemplate (Fin k)} (φ : Sentence B) :
    (conservativeCopy φ).eval id ↔ WidthOneWins φ := by
  have sat (r : Row (Fin k) φ.blocks) :
      MatrixHolds (φ.matrix.map (Atom.rename (Sum.inl (β := Fin k)))) (Sum.elim r.get id) = φ.Sat r := by
    simp only [MatrixHolds,Sentence.Sat,List.forall_mem_map,Atom.rename_holds]; rfl
  have same (s : Option (Positions φ.blocks)) (a : Fin k) :
      relabel a φ.blocks s = fun p x => if s.map (prefixPosition φ.blocks) = some (prefixPosition φ.blocks p) then x else a := by
    funext p x; cases s with
    | none => rfl
    | some z =>
      by_cases eq : z = p
      · simp [relabel,eq]
      · have ne : prefixPosition φ.blocks z ≠ prefixPosition φ.blocks p := fun e => eq (prefixPosition_inj _ _ _ e)
        simp [relabel,eq,ne]
  have copyGame (a : Fin k) (s : Option (Positions φ.blocks)) :=
    restricted_spec (B := B) a φ.blocks s id (φ.matrix.map (Atom.rename (Sum.inl (β := Fin k)))) id (fun _ => rfl)
  simp only [conservativeCopy,conjunction_iff,List.mem_finRange,forall_const,copyGame,sat,same]
  constructor
  · intro wins a slot
    by_cases ex : ∃ s : Option (Positions φ.blocks), s.map (prefixPosition φ.blocks) = slot
    · obtain ⟨s,rfl⟩ := ex
      exact wins a s (by cases s <;> simp [posList_complete])
    · have never p : slot ≠ some (prefixPosition φ.blocks p) := fun e => ex ⟨some p,e.symm⟩
      simpa [never] using wins a none (.head _)
  · intro wins a s _
    exact wins a (s.map (prefixPosition φ.blocks))

private def branchCount (k : Nat) (s : Option X) := s.elim 1 (fun _ => k)

set_option backward.isDefEq.respectTransparency false in
private theorem restricted_bound {B : RelTemplate (Fin k)} (hk : 0 < k) (a : Fin k) (bs : List Block)
    (s : Option (Positions bs)) (pins : Fin k → V) (xs : List (Atom B (Positions bs ⊕ V))) :
    (restrictedCopy a bs s pins xs).count ≤ branchCount k s * xs.length := by
  induction bs generalizing V with
  | nil =>
    change List (Atom B (Empty ⊕ V)) at xs
    change Option Empty at s
    change (xs.map (Atom.rename (Sum.elim (Empty.elim : Empty → V) id))).length ≤ _
    rw [List.length_map]
    exact Nat.le_mul_of_pos_left _ (by cases s with | none => exact Nat.zero_lt_succ _ | some _ => exact hk)
  | cons b bs ih =>
    obtain ⟨q,w⟩ := b
    change Option (Fin w ⊕ Positions bs) at s
    change List (Atom B ((Fin w ⊕ Positions bs) ⊕ V)) at xs
    have cap : branchCount k (tailSlot s) ≤ branchCount k s := by
      rcases s with _ | (v|v)
      · exact Nat.le_refl _
      · exact hk
      · exact Nat.le_refl _
    cases q with
    | ex =>
      have bound := ih (tailSlot s) (Sum.inr ∘ pins : Fin k → Fin w ⊕ V) (xs.map (Atom.rename bindNames))
      exact Nat.le_trans (by simpa only [restrictedCopy,PinnedFormula.count,List.length_map] using bound)
        (Nat.mul_le_mul_right _ cap)
    | all =>
      cases e : headSlot s with
      | none =>
        simp only [restrictedCopy,e]
        have bound := ih (tailSlot s) pins (fixedAtoms pins (fun _ => a) xs)
        exact Nat.le_trans (by simpa only [fixedAtoms,List.length_map] using bound) (Nat.mul_le_mul_right _ cap)
      | some j =>
        simp only [restrictedCopy,e]
        have bnd := conjunction_bound (List.finRange k)
          (fun d => restrictedCopy a bs none pins (fixedAtoms pins (fun i => if j = i then d else a) xs))
          (cap := xs.length) (fun d _ => by
            simpa only [branchCount,Option.elim,fixedAtoms,List.length_map,Nat.one_mul] using
              ih none pins (fixedAtoms pins (fun i => if j = i then d else a) xs))
        have eq := (head_eq s j).mp e
        simpa only [List.length_finRange,eq,branchCount,Option.elim] using bnd

theorem conservative_copy_size {B : RelTemplate (Fin k)} (hk : 0 < k) (φ : Sentence B) :
    (conservativeCopy φ).count ≤ k*((prefixWidth φ.blocks+1)*(k*φ.matrix.length)) := by
  unfold conservativeCopy
  have row a s : (restrictedCopy a φ.blocks s id (φ.matrix.map (Atom.rename Sum.inl))).count ≤ k*φ.matrix.length := by
    have bound := restricted_bound hk a φ.blocks s id (φ.matrix.map (Atom.rename Sum.inl))
    rw [List.length_map] at bound
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ (by cases s <;> simp [branchCount] <;> omega))
  have per (a) := conjunction_bound (none :: (posList φ.blocks).map some)
    (fun s => restrictedCopy a φ.blocks s id (φ.matrix.map (Atom.rename Sum.inl))) (fun s _ => row a s)
  have bound := conjunction_bound (List.finRange k) _ (fun a _ => per a)
  simpa only [List.length_finRange,List.length_cons,List.length_map,posList_length] using bound

theorem conservative_fo_copying_reduction {B : RelTemplate (Fin k)} (hk : 0 < k) (φ : Sentence B)
    (t : (Fin l → Fin k) → Fin k) (hc : Conservative t) (ht : Taylor t) (poly : Polymorphism B t) :
    QCSPHolds φ ↔ (conservativeCopy φ).eval id :=
  (conservative_width1_collapsible hk φ t hc ht poly).trans (copy_width_one φ).symm

end QCSPCircuit
