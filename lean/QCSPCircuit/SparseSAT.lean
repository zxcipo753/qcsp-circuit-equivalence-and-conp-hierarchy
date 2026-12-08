import QCSPCircuit.OracleTime

namespace QCSPCircuit.Complexity

structure Literal where
  name : Nat
  sign : Bool

abbrev Clause := Literal × Literal × Literal

private def unary (n : Nat) : Word := List.replicate n true ++ [false]
private def literalWord (l : Literal) : Word := l.sign :: unary l.name
def clauseWord (q : Clause) : Word := literalWord q.1 ++ literalWord q.2.1 ++ literalWord q.2.2
def cnfWord (cs : List Clause) : Word := cs.flatMap clauseWord

private def readUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: w => some (0,w)
  | true :: w => (readUnary w).map (fun (n,v) => (n+1,v))

private theorem readUnary_prefix (n : Nat) (w : Word) : readUnary (unary n ++ w) = some (n,w) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [unary,List.replicate_succ,readUnary] using congrArg (Option.map (fun p : Nat × Word => (p.1+1,p.2))) ih

private def readLiteral : Word → Option (Literal × Word)
  | [] => none
  | sign :: w => (readUnary w).map (fun (n,v) => (⟨n,sign⟩,v))

private theorem readLiteral_prefix (l : Literal) (w : Word) : readLiteral (literalWord l ++ w) = some (l,w) := by
  simp [literalWord,readLiteral,readUnary_prefix]

private def readClause (w : Word) : Option (Clause × Word) := do
  let (a,w) ← readLiteral w
  let (b,w) ← readLiteral w
  let (c,w) ← readLiteral w
  pure ((a,b,c),w)

private theorem readClause_prefix (q : Clause) (w : Word) : readClause (clauseWord q ++ w) = some (q,w) := by
  simp [readClause,clauseWord,List.append_assoc,readLiteral_prefix]

private def readCNF : Nat → Word → Option (List Clause)
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, b::w => do
    let (q,rest) ← readClause (b::w)
    return q :: (← readCNF fuel rest)

private theorem readCNF_prefix (cs : List Clause) (fuel : Nat) (h : cs.length ≤ fuel) :
    readCNF fuel (cnfWord cs) = some cs := by
  induction cs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons q cs ih =>
    cases fuel with
    | zero => simp at h
    | succ f =>
      have ne : clauseWord q ++ cnfWord cs ≠ [] := by simp [clauseWord,literalWord]
      have eq := readClause_prefix q (cnfWord cs)
      have tail :=  ih f (Nat.le_of_succ_le_succ h)
      change readCNF (f+1) (clauseWord q ++ cnfWord cs) = _
      generalize clauseWord q ++ cnfWord cs = w at eq ne ⊢
      cases w with
      | nil => contradiction
      | cons b w => simp [readCNF,eq,tail]

def SatisfiesCNF (v : Nat → Bool) (cs : List Clause) : Prop := ∀ q ∈ cs,
  v q.1.name = q.1.sign ∨ v q.2.1.name = q.2.1.sign ∨ v q.2.2.name = q.2.2.sign

noncomputable def ThreeSAT : Language := by
  classical
  exact fun w => match readCNF w.length w with
    | none => false
    | some cs => decide (∃ v, SatisfiesCNF v cs)

theorem threeSAT_encoding_exact (cs : List Clause) : ThreeSAT (cnfWord cs) = true ↔ ∃ v, SatisfiesCNF v cs := by
  have bound : cs.length ≤ (cnfWord cs).length := by
    induction cs with
    | nil => simp
    | cons q cs ih =>
      change cs.length+1 ≤ (clauseWord q ++ cnfWord cs).length
      simp only [clauseWord,literalWord,List.length_append,List.length_cons]
      omega
  simp [ThreeSAT,readCNF_prefix cs _ bound]

def BoundedNames (n : Nat) (cs : List Clause) := ∀ q ∈ cs,
  q.1.name < n ∧ q.2.1.name < n ∧ q.2.2.name < n

private theorem wordLength (cs : List Clause) (hn : BoundedNames n cs) :
    (cnfWord cs).length ≤ (3*(n+1))*cs.length := by
  induction cs with
  | nil => simp [cnfWord]
  | cons q cs ih =>
    have h := hn _ (.head _)
    have small := ih (fun z hz => hn z (.tail _ hz))
    rw [Nat.mul_succ 3 n] at small
    change (clauseWord q ++ cnfWord cs).length ≤ _ * (cs.length+1)
    simp only [clauseWord,literalWord,unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.mul_succ]
    omega

/-- Infinitely often, a deterministic solver needs exponential time in the number
of variables on 3-CNFs with at most a fixed multiple of that many clauses. -/
def SparseETH : Prop := ∃ density den : Nat, 0 < den ∧ ∀ p : Program,
  (∀ x, ∃ t, Run p x (ThreeSAT x) t) → ∀ threshold : Nat, ∃ n cs,
    threshold ≤ n ∧ cs.length ≤ density*n ∧ BoundedNames n cs ∧
    ∀ t, Run p (cnfWord cs) (ThreeSAT (cnfWord cs)) t → 2^(n/den) ≤ t

private theorem quartic_le_two_pow (s : Nat) (hs : 16 ≤ s) : s^4 ≤ 2^s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => decide
  | succ k ih =>
    apply Nat.le_trans (m := 2*((16+k)^4))
    · let a := 16+k
      have pos : 16 ≤ a := by unfold a; omega
      have q := Nat.pow_le_pow_left (show 16*(a+1) ≤ 17*a by omega) 4
      rw [Nat.mul_pow,Nat.mul_pow] at q
      change 65536*(a+1)^4 ≤ 83521*a^4 at q
      change (a+1)^4 ≤ 2*a^4
      omega
    · rw [show 16+(k+1) = (16+k)+1 by omega,Nat.pow_succ,Nat.mul_comm 2]
      exact Nat.mul_le_mul_right 2 (ih (by omega))

private theorem logBound (n d : Nat) (w : Word) (hw : w.length ≤ (3*(n+1))*(d*n)) :
    bits w ≤ (d+8)*(n.log2+1) := by
  let j := n.log2+1
  have a : n+1 ≤ 2^j := Nat.lt_log2_self
  have b : n ≤ 2^j := by omega
  have c : 3*d ≤ 2^(d+2) := by
    have hd := Nat.lt_two_pow_self (n := d)
    rw [Nat.pow_add]; change 3*d ≤ 2^d*4; omega
  have lim : (3*(n+1))*(d*n) ≤ 2^(d+2+j+j) := by
    rw [Nat.pow_add (2 : Nat) (d+2+j),Nat.pow_add 2 (d+2)]
    calc (3*(n+1))*(d*n) = (3*d)*(n+1)*n := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul c a) b
  have one : 0 < 2^(d+2+j+j) := Nat.two_pow_pos _
  have wide : 1+w.length ≤ 2^(d+2+j+j+1) := by rw [Nat.pow_succ]; omega
  have log := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.log2_self_le (show 1+w.length ≠ 0 by omega)) wide)
  have hj : 1 ≤ j := Nat.le_add_left 1 _
  have dd : d ≤ d*j := Nat.le_mul_of_pos_right _ hj
  change 1+(1+w.length).log2 ≤ (d+8)*j
  rw [Nat.add_mul]; omega

theorem sparseETH_excludes_cubic_time (eth : SparseETH) : ¬QuasiTime ThreeSAT 3 := by
  rintro ⟨c,p,solver⟩
  obtain ⟨density,den,pden,hard⟩ := eth
  let D := (c*(density+8)^3+1)*den
  obtain ⟨n,cs,hn,sparse,names,lb⟩ := hard p (fun x => ⟨_,(solver x).choose_spec.1⟩) (2^(16+8*D))
  have large := (Nat.le_log2 (n := n) (by have := Nat.two_pow_pos (16+8*D); omega)).mpr hn
  let j := n.log2
  have hj : 16 ≤ j := by change 16 ≤ n.log2; omega
  have eight : (j+1)^3 ≤ 8*j^3 := by
    have le := Nat.pow_le_pow_left (show j+1 ≤ 2*j by omega) 3
    simpa only [Nat.mul_pow] using le
  have Dsmall : 8*D ≤ j := by change 8*D ≤ n.log2; omega
  have exp : D*(j+1)^3 ≤ n := by
    calc D*(j+1)^3 ≤ D*(8*j^3) := Nat.mul_le_mul_left _ eight
         _ = (8*D)*j^3 := by ac_rfl
         _ ≤ j*j^3 := Nat.mul_le_mul_right _ Dsmall
         _ = j^4 := by exact Nat.mul_comm ..
         _ ≤ 2^j := quartic_le_two_pow _ hj
         _ ≤ n := Nat.log2_self_le (by have := Nat.two_pow_pos (16+8*D); omega)
  let w := cnfWord cs
  have limit := logBound n density w
    (Nat.le_trans (wordLength cs names) (Nat.mul_le_mul_left _ sparse))
  have bound := Nat.mul_le_mul_left c (Nat.pow_le_pow_left limit 3)
  rw [Nat.mul_pow,← Nat.mul_assoc] at bound
  have pos : 1 ≤ (j+1)^3 := Nat.pow_pos (by omega)
  have add : c*(bits w)^3+1 ≤ (c*(density+8)^3+1)*(j+1)^3 := by
    change c*(bits w)^3 ≤ c*(density+8)^3*(j+1)^3 at bound
    rw [Nat.add_mul,Nat.one_mul]; omega
  have upper : (c*(bits w)^3+1)*den ≤ n := by
    apply Nat.le_trans (Nat.mul_le_mul_right den add)
    simpa only [D,Nat.mul_right_comm] using exp
  have gap := (Nat.le_div_iff_mul_le pden).mpr upper
  obtain ⟨time,run,ub⟩ := solver w
  exact (Nat.not_lt_of_ge (Nat.le_trans (lb time run) ub)) (Nat.pow_lt_pow_of_lt (by decide) gap)

/-- Negation takes one oracle query and two executed instructions. -/
theorem complement_query (L : Language) : PolyTuring L (fun w => !(L w)) := by
  refine ⟨[.query 0 1 2,.halt true,.halt false],3,fun x => ?_⟩
  have cost : x.length+2 ≤ 2^(3*bits x) := by
    have a : 1+x.length < 2^(bits x) := by
      simpa only [bits,Nat.add_comm 1] using (Nat.lt_log2_self (n := 1+x.length))
    have bpos : 1 ≤ bits x := by simp [bits]
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (show bits x ≤ 3*bits x by omega)
    omega
  by_cases eq : L x = true
  · refine ⟨2+x.length,[x],Trace.query (code := [.query 0 1 2,.halt true,.halt false]) (s := State.start x) (r := 0) (z := 1) (o := 2) (time := 1) (qs := []) rfl ?_,by omega⟩
    simpa [State.start,eq] using (Trace.halt (code := [.query 0 1 2,.halt true,.halt false])
      (oracle := fun w => !(L w)) (s := {(State.start x) with pc := 1}) (b := true) rfl)
  · have f : L x = false := Bool.eq_false_iff.mpr eq
    refine ⟨2+x.length,[x],Trace.query (code := [.query 0 1 2,.halt true,.halt false]) (s := State.start x) (r := 0) (z := 1) (o := 2) (time := 1) (qs := []) rfl ?_,by omega⟩
    simpa [State.start,f] using (Trace.halt (code := [.query 0 1 2,.halt true,.halt false])
      (oracle := fun w => !(L w)) (s := {(State.start x) with pc := 2}) (b := false) rfl)

theorem sparseETH_no_SAT_or_coSAT_reduction (eth : SparseETH) (target : Language) (fast : QuasiTime target 3) :
    (¬PolyTuring ThreeSAT target ∧ ¬PolyManyOne ThreeSAT target) ∧
    (¬PolyTuring (fun w => !(ThreeSAT w)) target ∧ ¬PolyManyOne (fun w => !(ThreeSAT w)) target) := by
  have hard := sparseETH_excludes_cubic_time eth
  have cohard cofast := hard (poly_turing_preserves_quasitime (by decide : 1 ≤ 3) (complement_query ThreeSAT) cofast)
  exact ⟨no_quasipolynomial_hardness hard (by decide) fast,no_quasipolynomial_hardness cohard (by decide) fast⟩

end QCSPCircuit.Complexity
