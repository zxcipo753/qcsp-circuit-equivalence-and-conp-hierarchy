import QCSPCircuit.ArcConsistency
import QCSPCircuit.PrefixCircuits

namespace QCSPCircuit

private def variableIndex : Fin u ⊕ Fin e → Fin (u+e) := Sum.elim (Fin.castAdd e) (Fin.natAdd u)

namespace ArcConsistency

def checkPinnedRow {B : RelTemplate (Fin k)} [∀ i t, Decidable (B.rel i t)] (meet : Fin k → Fin k → Fin k)
    (a : Fin k) (φ : TwoBlock B (Fin u) (Fin e)) (x : Fin u → Fin k) :=
  let atoms := φ.atoms.map (Atom.rename variableIndex)
  let pins := List.ofFn fun i : Fin u => (i.castAdd e,x i)
  decideCSP meet a (atoms.map tabulate ++ pins.map (fun (v,d) => pinTable v d))

theorem checkPinnedRow_iff {B : RelTemplate (Fin k)} [∀ i t, Decidable (B.rel i t)]
    {meet : Fin k → Fin k → Fin k} (hm : MeetLaws meet) (pm : Preserves B meet)
    (a : Fin k) (φ : TwoBlock B (Fin u) (Fin e)) (x : Fin u → Fin k) :
    checkPinnedRow meet a φ x = true ↔ ∃ y, MatrixHolds φ.atoms (Sum.elim x y) := by
  unfold checkPinnedRow
  rw [pinned_arc_consistency_iff hm pm]
  have rename (v : Fin (u+e) → Fin k) : MatrixHolds (φ.atoms.map (Atom.rename variableIndex)) v ↔
      MatrixHolds φ.atoms (v ∘ variableIndex) := by
    simp only [MatrixHolds,List.forall_mem_map,Atom.rename_holds]
  constructor
  · rintro ⟨v,hv,pins⟩
    refine ⟨v ∘ Fin.natAdd u,?_⟩
    have eq : v ∘ variableIndex = Sum.elim x (v ∘ Fin.natAdd u) := by
      funext i
      cases i with
      | inl i => exact pins _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      | inr => rfl
    exact eq ▸ (rename v).mp hv
  · rintro ⟨y,hy⟩
    let v := Fin.addCases (motive := fun _ => Fin k) x y
    have eq : v ∘ variableIndex = Sum.elim x y := by
      funext i; cases i <;> simp [v,variableIndex]
    refine ⟨v,(rename v).mpr (eq ▸ hy),?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact Fin.addCases_left ..

end ArcConsistency

/-- A losing full-prefix instance has a certificate consisting of one domain label per
input variable and one default label. Its checker runs arc consistency on the block copies. -/
theorem semilattice_losing_certificate {B : RelTemplate (Fin k)} [∀ i t, Decidable (B.rel i t)]
    (φ : Sentence B) (hm : MeetLaws meet) (hs : DefaultLaws meet s a) (pm : Preserves B meet) (ps : Preserves B s) :
    ¬QCSPHolds φ ↔ ∃ x : Fin (prefixWidth φ.blocks+1) → Fin k,
      ArcConsistency.checkPinnedRow meet a (numberedCopies φ) x = false := by
  rw [semilattice_prefix_collapse φ hm hs pm ps,← numberedCopies_iff φ a]
  change (¬ ∀ x, ∃ y, MatrixHolds _ (Sum.elim x y)) ↔ _
  rw [Classical.not_forall]
  apply exists_congr; intro x
  rw [← ArcConsistency.checkPinnedRow_iff hm pm a]
  cases ArcConsistency.checkPinnedRow meet a (numberedCopies φ) x <;> decide

end QCSPCircuit
