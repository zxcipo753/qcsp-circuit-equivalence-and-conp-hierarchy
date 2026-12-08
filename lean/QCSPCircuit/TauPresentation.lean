import QCSPCircuit.SparseSearch

namespace QCSPCircuit

private def tripleSlot (i : Fin m) (j : Fin 3) : Fin (m*3) :=
  ⟨3*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

/-- The disjunction of the monochromatic-domain-cover constraints on disjoint triples. -/
def TauRelation (α β : D → Prop) (row : Fin (m*3) → D) :=
  ∃ i : Fin m, (∀ j, α (row (tripleSlot i j))) ∨ (∀ j, β (row (tripleSlot i j)))

private theorem tau_nonfull {α β : D → Prop} (ha : ∃ a, ¬α a) (hb : ∃ b, ¬β b) (m : Nat) :
    ∃ x : Fin (m*3) → D, ¬TauRelation α β x := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let x (i : Fin (m*3)) := if i.val % 3 = 0 then a else b
  refine ⟨x,?_⟩
  rintro ⟨i,h|h⟩
  · have e : x (tripleSlot i 0) = a := by simp [x,tripleSlot]
    exact ha (e ▸ h 0)
  · have e : x (tripleSlot i 1) = b := by simp [x,tripleSlot,Nat.mul_add_mod_self_left]
    exact hb (e ▸ h 1)

private theorem tau_support [DecidableEq K] (α β : Option K → Prop) (z : K) (cover : α (some z) ∨ β (some z))
    (x : Fin (m*3) → K) (bad : ¬TauRelation α β (some ∘ x)) : m ≤ hamming z x := by
  classical
  have hit (i : Fin m) : ∃ j, x (tripleSlot i j) ≠ z := by
    apply Classical.byContradiction
    intro no
    have eq (j) : x (tripleSlot i j) = z := Classical.byContradiction (fun h => no ⟨j,h⟩)
    exact bad ⟨i,cover.elim (fun h => Or.inl (fun j => by simpa [eq] using h)) (fun h => Or.inr (fun j => by simpa [eq] using h))⟩
  let pick (i : Fin m) := tripleSlot i (hit i).choose
  have inj (i j : Fin m) (h : pick i = pick j) : i = j := by
    have e : 3*i.val+(hit i).choose.val = 3*j.val+(hit j).choose.val := congrArg Fin.val h
    have := (hit i).choose.isLt
    have := (hit j).choose.isLt
    exact Fin.ext (by omega)
  have nd : ((List.finRange m).map pick).Nodup :=
    (List.nodup_finRange m).map pick (fun _ _ ne eq => ne (inj _ _ eq))
  have sub : (List.finRange m).map pick ⊆ ((List.ofFn id : List (Fin (m*3))).filter (fun i => decide (x i ≠ z))) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨_,rfl⟩,decide_eq_true (hit i).choose_spec⟩
  simpa only [List.length_map,List.length_finRange,hamming] using nd.length_le_of_subset sub

def presentationSize {B : RelTemplate D} (φ : TwoBlock B (Fin u) (Fin e)) := 2+u+e+φ.atoms.length

theorem tau_pp_size_lower_bound (c : Nat) (sesh : SESH_SparseWitness (alt_ge_two 3) 2 c)
    (α β : Option (Fin 5) → Prop) (cover : ∀ z, α z ∨ β z)
    (ha : ∃ z, ¬α z) (hb : ∃ z, ¬β z) (φ : TwoBlock B₃ (Fin (m*3)) (Fin e))
    (defines : ∀ x, (∃ y, MatrixHolds φ.atoms (Sum.elim x y)) ↔ TauRelation α β x) :
    ∀ r, c*(r+4)^2 < m → 2^r ≤ presentationSize φ := by
  let I := qcspToCircuits (A := SixAlg) (by decide) φ
  have bad : ¬ I.Valid := by
    intro yes
    obtain ⟨x,hx⟩ := tau_nonfull ha hb m
    exact hx ((defines x).mp (((qcspToCircuits_iff (by decide) φ).mpr yes) x))
  obtain ⟨x,bound,miss⟩ := six_sparse_list c sesh I bad
  have no : ¬TauRelation α β (some ∘ x) := by
    intro h
    have yes := (qcspToCircuits_row_iff (by decide) φ x).mp ((defines _).mpr h)
    exact Bool.noConfusion ((checkRow_exact I x).mpr yes |>.symm.trans miss)
  have sparse := Nat.le_trans (tau_support α β _ (cover _) x no) bound
  let M := 5+2*(m*3)+2*I.circuit.nodes
  let N := presentationSize φ
  have sze : M ≤ 16*N := by
    have sz := (qcspToCircuits_size (by decide) φ).1
    change I.circuit.nodes ≤ _ at sz
    unfold M N presentationSize; omega
  intro r hr
  apply Nat.le_of_not_gt
  intro small
  have size : M ≤ 2^(r+4) := by
    calc M ≤ 16*N := sze
         _ ≤ 16*2^r := Nat.mul_le_mul_left _ (Nat.le_of_lt small)
         _ = 2^(r+4) := by rw [Nat.pow_add 2 r 4]; exact Nat.mul_comm ..
  have log : M.log2 ≤ r+4 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.log2_self_le (by simp [M])) size)
  exact Nat.not_lt_of_ge (Nat.le_trans sparse (Nat.mul_le_mul_left c (Nat.pow_le_pow_left log 2))) hr

end QCSPCircuit
