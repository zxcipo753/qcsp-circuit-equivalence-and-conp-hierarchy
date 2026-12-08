import QCSPCircuit.LayeredAlgebra

namespace QCSPCircuit
namespace Complexity

abbrev Word := List Bool
abbrev Language := Word → Bool

/-- Instructions for a deterministic finite program with bit stacks and a Boolean oracle. -/
inductive Instruction
  | halt (answer : Bool)
  | push (register : Nat) (bit : Bool) (next : Nat)
  | pop (register : Nat) (onEmpty onZero onOne : Nat)
  | query (register : Nat) (onZero onOne : Nat)

structure State where
  pc : Nat
  stacks : Nat → Word

def State.start (x : Word) : State := ⟨0,fun r => if r=0 then x else []⟩
private def State.set (s : State) (r : Nat) (w : Word) (next : Nat) : State :=
  ⟨next,fun j => if j=r then w else s.stacks j⟩

/-- The primitive time pays for copying each submitted query, and the trace records
queries in the order in which the answers were used. -/
inductive Trace (code : List Instruction) (oracle : Language) : State → Bool → Nat → List Word → Prop
  | halt (fetch : code[s.pc]? = some (.halt b)) : Trace code oracle s b 1 []
  | push (fetch : code[s.pc]? = some (.push r b next))
      (rest : Trace code oracle (s.set r (b::s.stacks r) next) answer time qs) :
      Trace code oracle s answer (time+1) qs
  | empty (fetch : code[s.pc]? = some (.pop r n z o)) (read : s.stacks r = [])
      (rest : Trace code oracle {s with pc := n} answer time qs) : Trace code oracle s answer (time+1) qs
  | pop (fetch : code[s.pc]? = some (.pop r n z o)) (read : s.stacks r = b::w)
      (rest : Trace code oracle (s.set r w (if b then o else z)) answer time qs) : Trace code oracle s answer (time+1) qs
  | query (fetch : code[s.pc]? = some (.query r z o))
      (rest : Trace code oracle {s with pc := if oracle (s.stacks r) then o else z} answer time qs) :
      Trace code oracle s answer (time+1+(s.stacks r).length) (s.stacks r::qs)

private theorem trace_bounds (tr : Trace code oracle s b time qs) :
    qs.length ≤ time ∧ ∀ q ∈ qs, q.length ≤ time := by
  induction tr with
  | halt => simp
  | push _ _ ih | empty _ _ _ ih | pop _ _ _ ih =>
    exact ⟨by omega,fun q h => Nat.le_trans (ih.2 q h) (Nat.le_succ _)⟩
  | @query s r _ _ _ time qs _ _ ih =>
    constructor
    · simp; omega
    · intro q mem
      rcases List.mem_cons.mp mem with rfl|h
      · omega
      · have := ih.2 q h; omega

/-- Ordinary programs may call an already defined Boolean subroutine. The call
receives a fresh input and leaves the calling program's stacks intact. -/
inductive Program
  | base (code : List Instruction)
  | subroutine (driver : List Instruction) (callee : Program)

inductive Run : Program → Word → Bool → Nat → Prop
  | base (tr : Trace code (fun _ => false) (.start x) b w qs) : Run (.base code) x b w
  | subroutine (tr : Trace driver answers (.start x) b w qs) (fees : Word → Nat)
      (calls : ∀ q ∈ qs, Run callee q (answers q) (fees q)) :
      Run (.subroutine driver callee) x b (w+(qs.map fees).sum)

def bits (x : Word) := 1+(1+x.length).log2

def TimeBound (L : Language) (bound : Nat → Nat) := ∃ p : Program, ∀ x,
  ∃ time, Run p x (L x) time ∧ time ≤ bound (bits x)

def QuasiTime (L : Language) (h : Nat) := ∃ c, TimeBound L (fun l => 2^(c*l^h))

def PolyTuring (L K : Language) := ∃ code : List Instruction, ∃ d : Nat, ∀ x,
  ∃ work qs, Trace code K (.start x) (L x) work qs ∧ work ≤ 2^(d*bits x)

/-- A quantitative infinitely-often lower bound on deterministic decisions.
The positive integer denominator is the reciprocal of the constant in the exponent. -/
def ETH_LowerBound (L : Language) (e : Nat) := ∃ den : Nat, 0 < den ∧ ∀ p : Program, (∀ x, ∃ time, Run p x (L x) time) → ∀ threshold : Nat,
  ∃ x, threshold ≤ bits x ∧ ∀ time, Run p x (L x) time → 2^((bits x)^e/den) ≤ time

private theorem sum_bound (xs : List X) (fee : X → Nat) (h : ∀ x ∈ xs, fee x ≤ B) : (xs.map fee).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ B]
    exact Nat.add_le_add (h _ (.head _)) (ih (fun z hz => h z (.tail _ hz)))

private theorem query_bits (x q : Word) (d : Nat) (bound : q.length ≤ 2^(d*bits x)) :
    bits q ≤ (d+2)*bits x := by
  have one : 1 ≤ 2^(d*bits x) := Nat.two_pow_pos _
  have upper : 1+q.length ≤ 2^(d*bits x+1) := by rw [Nat.pow_succ]; omega
  have logle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.log2_self_le (show 1+q.length ≠ 0 by omega)) upper)
  have pos : 1 ≤ bits x := by simp [bits]
  unfold bits at logle ⊢
  dsimp [bits] at pos
  rw [Nat.add_mul]
  omega

theorem poly_turing_preserves_quasitime {L K : Language} (hh : 1 ≤ h) (red : PolyTuring L K)
    (fast : QuasiTime K h) : QuasiTime L h := by
  classical
  obtain ⟨driver,d,hr⟩ := red
  obtain ⟨c,callee,hc⟩ := fast
  refine ⟨d+1+c*(d+2)^h,.subroutine driver callee,?_⟩
  intro x
  obtain ⟨work,qs,tr,bound⟩ := hr x
  let fee (q : Word) := (hc q).choose
  let l := bits x
  let B := 2^(c*((d+2)*l)^h)
  have lim (q) (mq : q ∈ qs) : fee q ≤ B := Nat.le_trans (hc q).choose_spec.2
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (query_bits x q d (Nat.le_trans ((trace_bounds tr).2 q mq) bound)) h)))
  have localCost := sum_bound qs fee lim
  have calls := Nat.le_trans (trace_bounds tr).1 bound
  refine ⟨_,Run.subroutine tr fee (fun q _ => (hc q).choose_spec.1),?_⟩
  have lpos : 1 ≤ l := by simp [l,bits]
  have lpow : l ≤ l^h := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right lpos hh
  have sum : work+(qs.map fee).sum ≤ 2^(d*l)*(2*B) := by
    have scale := Nat.mul_le_mul_right B calls
    have bpos : 1 ≤ B := Nat.two_pow_pos _
    have step : 2^(d*l) ≤ 2^(d*l)*B := Nat.le_mul_of_pos_right _ bpos
    change work ≤ 2^(d*l) at bound
    change qs.length*B ≤ 2^(d*l)*B at scale
    rw [Nat.mul_left_comm, Nat.two_mul]; omega
  apply Nat.le_trans sum
  change 2^(d*l)*(2*2^(c*((d+2)*l)^h)) ≤ _
  rw [show 2*2^(c*((d+2)*l)^h) = 2^(1+c*((d+2)*l)^h) from (Nat.pow_add 2 1 _).symm,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change d*l+(1+c*((d+2)*l)^h) ≤ (d+1+c*(d+2)^h)*l^h
  have a := Nat.mul_le_mul_left d lpow
  have b := Nat.le_trans lpos lpow
  rw [Nat.mul_pow (d+2) l h]
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem adjacent_time_separation {L K : Language} (hh : 1 ≤ h) (lo : ETH_LowerBound L (h+1))
    (hi : QuasiTime K h) : ¬PolyTuring L K := by
  intro reduces
  obtain ⟨c,p,fast⟩ := poly_turing_preserves_quasitime hh reduces hi
  obtain ⟨den,pos,hard⟩ := lo
  obtain ⟨x,long,bound⟩ := hard p (fun x => ⟨_,(fast x).choose_spec.1⟩) (den*(c+1)+1)
  obtain ⟨time,run,upper⟩ := fast x
  have lower := bound time run
  have lpos : 1 ≤ (bits x)^h := Nat.pow_pos (by unfold bits; omega)
  have gap := log_power_gap h (c+1) 1 den (bits x) pos (by simp only [Nat.one_pow,Nat.mul_one]; omega)
  simp only [Nat.one_mul] at gap
  have plus : (c*(bits x)^h+1)*den ≤ (bits x)^(h+1) := by
    have e : (c*(bits x)^h+1)*den ≤ den*((c+1)*(bits x)^h) := by
      rw [Nat.mul_comm _ den,Nat.add_mul,Nat.one_mul]
      exact Nat.mul_le_mul_left den (by omega)
    exact Nat.le_trans e (Nat.le_of_lt gap)
  have strict := (Nat.le_div_iff_mul_le pos).mpr plus
  exact (Nat.not_lt_of_ge (Nat.le_trans lower upper)) (Nat.pow_lt_pow_of_lt (by decide) strict)

/-- One query is produced independently of the oracle. The machine returns precisely
that query's answer. This formulation uses the same stack code as Turing reductions. -/
def PolyManyOne (L K : Language) := ∃ code : List Instruction, ∃ d : Nat, ∀ x,
  ∃ q, L x = K q ∧ ∀ oracle : Language, ∃ work,
    Trace code oracle (.start x) (oracle q) work [q] ∧ work ≤ 2^(d*bits x)

theorem many_one_is_turing {L K : Language} (red : PolyManyOne L K) : PolyTuring L K := by
  obtain ⟨code,d,hr⟩ := red
  refine ⟨code,d,fun x => ?_⟩
  obtain ⟨q,eq,query⟩ := hr x
  obtain ⟨w,tr,hw⟩ := query K
  exact ⟨w,[q],eq ▸ tr,hw⟩

/-- Arithmetic and oracle-simulation part of the degree argument for encoded languages. -/
theorem abstract_ascending_degrees (F : Nat → Language)
    (forward : ∀ k, 1 ≤ k → PolyManyOne (F k) (F (k+1)))
    (upper : ∀ k, 1 ≤ k → QuasiTime (F k) (2*k+1))
    (lower : ∀ k, 1 ≤ k → ETH_LowerBound (F (k+1)) ((2*k+1)+1)) :
    ∀ k, 1 ≤ k → PolyManyOne (F k) (F (k+1)) ∧ ¬PolyTuring (F (k+1)) (F k) := by
  intro k hk
  exact ⟨forward k hk,adjacent_time_separation (by omega) (lower k hk) (upper k hk)⟩

theorem no_quasipolynomial_hardness {hard target : Language} (no : ¬QuasiTime hard h)
    (pos : 1 ≤ h) (upper : QuasiTime target h) : ¬PolyTuring hard target ∧ ¬PolyManyOne hard target := by
  have noTuring r := no (poly_turing_preserves_quasitime pos r upper)
  exact ⟨noTuring,fun r => noTuring (many_one_is_turing r)⟩

/-- The coefficient test for little-oh uses integer multiples and eventual inequalities. -/
def LittleO (f g : Nat → Nat) : Prop :=
  ∀ multiplier : Nat, ∃ threshold : Nat, ∀ l, threshold ≤ l → multiplier * f l ≤ g l

/-- The form of the IKK circuit-equivalence consequence that excludes
deterministic time 2 raised to any little-oh of the stated log power. -/
def NoSubLogTime (L : Language) (power : Nat) : Prop :=
  ¬∃ exponent, LittleO exponent (fun l => l^power) ∧ TimeBound L (fun l => 2^(exponent l))

abbrev InP (L : Language) := QuasiTime L 1

theorem lower_log_power_littleO (c h : Nat) :
    LittleO (fun l => c*l^h) (fun l => l^(h+1)) := by
  intro d
  refine ⟨d*c,fun l hl => ?_⟩
  change d*(c*l^h) ≤ l^(h+1)
  rw [← Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm (l^h)]
  exact Nat.mul_le_mul_right _ hl

theorem ikk_lower_excludes_reduction {circuit target : Language} (hh : 1 ≤ h)
    (lower : NoSubLogTime circuit (h+1)) (upper : QuasiTime target h) :
    ¬PolyTuring circuit target := by
  intro red
  obtain ⟨c,program⟩ := poly_turing_preserves_quasitime hh red upper
  exact lower ⟨_,lower_log_power_littleO c h,program⟩

theorem ikk_lower_excludes_polynomial_target {circuit target : Language}
    (lower : NoSubLogTime circuit 2) (red : PolyTuring circuit target) : ¬InP target :=
  fun poly => ikk_lower_excludes_reduction (by decide : 1 ≤ 1) lower poly red

/-- Pull an upper bound back through both oracle computations. The lower bound
is imposed on circuit equivalence at the larger height and uses little-oh. -/
theorem ikk_degree_separation {hardCircuit upperGame lowerGame : Language} (pos : 1 ≤ h)
    (hard : NoSubLogTime hardCircuit (h+1)) (embed : PolyTuring hardCircuit upperGame)
    (fast : QuasiTime lowerGame h) : ¬PolyTuring upperGame lowerGame :=
  fun back => ikk_lower_excludes_reduction pos hard (poly_turing_preserves_quasitime pos back fast) embed

end Complexity
end QCSPCircuit
