import QCSPCircuit.PrefixCollapse

namespace QCSPCircuit

namespace ArcConsistency

/-- Each table lists the allowed local tuples with the argument positions kept in order. -/
structure Constraint (D V : Type) where
  arity : Nat
  scope : Fin arity → V
  rows : List (Fin arity → D)

def Fits (c : Constraint D V) (u : V → D) := (u ∘ c.scope) ∈ c.rows

def TableClosed (m : D → D → D) (c : Constraint D V) :=
  ∀ x ∈ c.rows, ∀ y ∈ c.rows, (fun i => m (x i) (y i)) ∈ c.rows

private abbrev Domains (D V : Type) := List (V × D)

/-- Equal variable occurrences are tested against the same entry of a local tuple. -/
def usable [DecidableEq V] [DecidableEq D] (dom : Domains D V) (c : Constraint D V)
    (t : Fin c.arity → D) : Bool := decide (
    (∀ i, (c.scope i,t i) ∈ dom) ∧ ∀ i j, c.scope i = c.scope j → t i = t j)

private def support [DecidableEq V] [DecidableEq D] (dom : Domains D V)
    (cs : List (Constraint D V)) (p : V × D) : Bool :=
  cs.all fun c => decide (∀ i, c.scope i = p.1 → ∃ t ∈ c.rows,
    usable dom c t = true ∧ t i = p.2)

private def prune [DecidableEq V] [DecidableEq D] (cs : List (Constraint D V)) (dom : Domains D V) :=
  dom.filter (support dom cs)

/-- Each recursive pass removes at least one candidate. -/
def fixedPoint [DecidableEq V] [DecidableEq D] (cs : List (Constraint D V)) (dom : Domains D V) :
    Domains D V := if _h : (prune cs dom).length < dom.length then fixedPoint cs (prune cs dom) else dom
termination_by dom.length

theorem fixedPoint_stable [DecidableEq V] [DecidableEq D] (cs : List (Constraint D V)) (dom : Domains D V) :
    prune cs (fixedPoint cs dom) = fixedPoint cs dom := by
  rw [fixedPoint.eq_def cs dom]
  split
  · exact fixedPoint_stable cs (prune cs dom)
  · exact (List.filter_sublist ..).eq_of_length_le (Nat.le_of_not_gt ‹_›)
termination_by dom.length

private theorem supports_solution [DecidableEq V] [DecidableEq D] (cs : List (Constraint D V))
    (dom : Domains D V) (u : V → D) (sat : ∀ c ∈ cs, Fits c u)
    (agree : ∀ v, (v,u v) ∈ dom) (v : V) : support dom cs (v,u v) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  apply decide_eq_true
  intro i eq
  refine ⟨u ∘ c.scope,sat c hc,?_,congrArg u eq⟩
  exact decide_eq_true ⟨fun j => agree (c.scope j),fun j k e => congrArg u e⟩

theorem fixedPoint_preserves_solutions [DecidableEq V] [DecidableEq D] (cs : List (Constraint D V))
    (dom : Domains D V) (u : V → D) (sat : ∀ c ∈ cs, Fits c u)
    (agree : ∀ v, (v,u v) ∈ dom) : ∀ v, (v,u v) ∈ fixedPoint cs dom := by
  rw [fixedPoint.eq_def]
  split
  · exact fixedPoint_preserves_solutions cs (prune cs dom) u sat fun v =>
      List.mem_filter.mpr ⟨agree _,supports_solution cs dom u sat agree v⟩
  · exact agree
termination_by dom.length

private def foldMeet (m : D → D → D) (fallback : D) : List D → D
  | [] => fallback
  | [x] => x
  | x :: y :: ys => m x (foldMeet m fallback (y :: ys))

private theorem fold_le {m : D → D → D} (hm : MeetLaws m) (a : D) (l : List D)
    (x : D) (hx : x ∈ l) : m x (foldMeet m a l) = foldMeet m a l := by
  match l with
  | [] => contradiction
  | [y] => obtain rfl := List.mem_singleton.mp hx; exact hm.idem _
  | y :: z :: zs =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact (hm.assoc x x _).symm.trans (congrArg (m · _) (hm.idem x))
    · have e := fold_le hm a _ x h
      change m x (m y _) = m y _
      rw [← hm.assoc,hm.comm x y,hm.assoc,e]

private theorem fold_greatest {m : D → D → D} (hm : MeetLaws m) (a : D) (l : List D)
    (nonempty : l ≠ []) (x : D) (hx : ∀ y ∈ l, m y x = x) : m (foldMeet m a l) x = x := by
  match l with
  | [] => contradiction
  | [y] => exact hx y (.head _)
  | y :: z :: zs =>
    change m (m y _) x = x
    rw [hm.assoc,fold_greatest hm a (z::zs) (by simp) x (fun v h => hx v (.tail _ h)),hx _ (.head _)]

private def domainAt [DecidableEq V] (dom : Domains D V) (v : V) :=
  (dom.filter (fun p => decide (p.1 = v))).map Prod.snd

private theorem mem_domain [DecidableEq V] (dom : Domains D V) (x : D) (v : V) :
    x ∈ domainAt dom v ↔ (v,x) ∈ dom := by
  constructor
  · intro h
    obtain ⟨⟨u,d⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨hd,he⟩ := List.mem_filter.mp hp
    cases of_decide_eq_true he
    exact hd
  · intro h
    exact List.mem_map.mpr ⟨(v,x),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

def minima [DecidableEq V] (m : D → D → D) (a : D) (dom : Domains D V) (v : V) :=
  foldMeet m a (domainAt dom v)

private theorem rows_meet {m : D → D → D} (c : Constraint D V) (hc : TableClosed m c)
    (a : D) (l : List (Fin c.arity → D)) (ne : l ≠ []) (h : l ⊆ c.rows) :
    (fun i => foldMeet m a (l.map fun t => t i)) ∈ c.rows := by
  match l with
  | [] => contradiction
  | [t] => exact h (.head _)
  | t :: u :: us =>
    exact hc _ (h (.head _)) _ (rows_meet c hc a (u::us) (by simp) (fun _ hp => h (.tail _ hp)))

/-- At a nonempty fixed point the domain minima solve every positive-arity constraint.
A nullary constraint must have a row of its own. -/
theorem arc_minima_solution [DecidableEq V] [DecidableEq D] {m : D → D → D} (hm : MeetLaws m)
    (a : D) (cs : List (Constraint D V)) (closed : ∀ c ∈ cs, TableClosed m c)
    (dom : Domains D V) (stable : prune cs dom = dom) (full : ∀ v, ∃ d, (v,d) ∈ dom)
    (nullary : ∀ c ∈ cs, c.arity = 0 → c.rows ≠ []) : ∀ c ∈ cs, Fits c (minima m a dom) := by
  intro c hc
  let good := c.rows.filter (usable dom c)
  have projects (i : Fin c.arity) (x : D) :
      x ∈ domainAt dom (c.scope i) ↔ x ∈ good.map (fun t => t i) := by
    rw [mem_domain]
    constructor
    · intro h
      have mem := h
      rw [← stable] at mem
      have yes := (List.mem_filter.mp mem).2
      obtain ⟨t,ht,ok,eq⟩ := of_decide_eq_true (List.all_eq_true.mp yes c hc) i rfl
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,ok⟩,eq⟩
    · intro h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      have ok := (List.mem_filter.mp ht).2
      exact (of_decide_eq_true ok).1 i
  have ne : good ≠ [] := by
    intro he
    cases ha : c.arity with
    | zero =>
      have hn := nullary c hc ha
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hn
      have vt (i : Fin c.arity) : False := by have := i.isLt; omega
      have mem : t ∈ good := List.mem_filter.mpr ⟨ht,decide_eq_true
        ⟨fun i => (vt i).elim,fun i => (vt i).elim⟩⟩
      simp [he] at mem
    | succ n =>
      let i : Fin c.arity := ⟨0,by omega⟩
      obtain ⟨x,hx⟩ := full (c.scope i)
      have mem := (projects i x).mp ((mem_domain ..).mpr hx)
      simp [he] at mem
  have equal (i : Fin c.arity) :
      minima m a dom (c.scope i) = foldMeet m a (good.map fun t => t i) := by
    obtain ⟨x,hx⟩ := full (c.scope i)
    have dne : domainAt dom (c.scope i) ≠ [] := List.ne_nil_of_mem ((mem_domain ..).mpr hx)
    have gne : (good.map fun t => t i) ≠ [] := by simpa using ne
    have left := fold_greatest hm a _ dne (foldMeet m a (good.map fun t => t i))
      (fun y hy => fold_le hm a _ y ((projects i y).mp hy))
    have right := fold_greatest hm a _ gne (minima m a dom (c.scope i))
      (fun y hy => fold_le hm a _ y ((projects i y).mpr hy))
    exact right.symm.trans ((hm.comm ..).trans left)
  unfold Fits
  rw [show minima m a dom ∘ c.scope = _ from funext equal]
  exact rows_meet c (closed c hc) a good ne (fun _ h => (List.mem_filter.mp h).1)

def allCandidates (n k : Nat) : Domains (Fin k) (Fin n) :=
  (List.finRange n).flatMap fun v => (List.finRange k).map (fun d => (v,d))

/-- Deterministic decision by pruning and a final direct check of the minimum assignment. -/
def decideCSP (m : Fin k → Fin k → Fin k) (a : Fin k) (cs : List (Constraint (Fin k) (Fin n))) :=
  let dom := fixedPoint cs (allCandidates n k)
  cs.all fun c => c.rows.any fun t => decide (∀ j, t j = minima m a dom (c.scope j))

theorem decideCSP_iff {m : Fin k → Fin k → Fin k} (hm : MeetLaws m) (a : Fin k)
    (cs : List (Constraint (Fin k) (Fin n))) (closed : ∀ c ∈ cs, TableClosed m c) :
    decideCSP m a cs = true ↔ ∃ u, ∀ c ∈ cs, Fits c u := by
  let dom := fixedPoint cs (allCandidates n k)
  have exactCheck : decideCSP m a cs = true ↔ ∀ c ∈ cs, Fits c (minima m a dom) := by
    unfold decideCSP
    rw [List.all_eq_true]
    apply forall_congr'
    intro c
    apply forall_congr'
    intro _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t,ht,he⟩
      have eq : t = minima m a dom ∘ c.scope := funext (of_decide_eq_true he)
      unfold Fits
      rwa [← eq]
    · exact fun h => ⟨_,h,decide_eq_true (fun _ => rfl)⟩
  rw [exactCheck]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨u,hu⟩
    have kept := fixedPoint_preserves_solutions cs (allCandidates n k) u hu (fun v =>
      List.mem_flatMap.mpr ⟨v,List.mem_finRange _,List.mem_map.mpr ⟨u v,List.mem_finRange _,rfl⟩⟩)
    exact arc_minima_solution hm a cs closed dom (fixedPoint_stable ..)
      (fun v => ⟨_,kept v⟩) (fun c h _ => List.ne_nil_of_mem (hu c h))


private def tupleTable (r : Nat) (scope : Fin r → V) (accept : (Fin r → Fin k) → Prop)
    [∀ t, Decidable (accept t)] : Constraint (Fin k) V :=
  ⟨r,scope,(vectors (List.finRange k) r).filter (fun t => decide (accept t))⟩

private theorem table_mem (r : Nat) (scope : Fin r → V) (accept : (Fin r → Fin k) → Prop)
    [∀ t, Decidable (accept t)] (t : Fin r → Fin k) : t ∈ (tupleTable r scope accept).rows ↔ accept t := by
  exact ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
    fun h => List.mem_filter.mpr ⟨vectors_complete List.mem_finRange t,decide_eq_true h⟩⟩

def tabulate {B : RelTemplate (Fin k)} [∀ i t, Decidable (B.rel i t)] :
    Atom B V → Constraint (Fin k) V
  | .rel i scope => tupleTable _ scope (B.rel i)
  | .eq x y => tupleTable 2 (Fin.cases x (fun _ => y)) (fun t => t 0 = t 1)

private theorem tabulate_iff {B : RelTemplate (Fin k)} [∀ i t, Decidable (B.rel i t)]
    (a : Atom B V) (u : V → Fin k) : Fits (tabulate a) u ↔ a.Holds u := by
  cases a with
  | rel i scope => exact table_mem _ scope (B.rel i) _
  | eq x y => exact table_mem 2 (Fin.cases x (fun _ => y)) (fun t => t 0 = t 1) _

private theorem tabulate_closed {B : RelTemplate (Fin k)} [∀ i t, Decidable (B.rel i t)]
    (pres : Preserves B m) (a : Atom B V) : TableClosed m (tabulate a) := by
  cases a with
  | rel i scope =>
    intro x hx y hy
    have iff := table_mem _ scope (B.rel i)
    exact (iff _).mpr (pres _ _ _ ((iff _).mp hx) ((iff _).mp hy))
  | eq v w =>
    intro x hx y hy
    have iff := table_mem (k := k) 2 (Fin.cases v (fun _ => w)) (fun t => t 0 = t 1)
    apply (iff _).mpr
    have ex := (iff _).mp hx
    have ey := (iff _).mp hy
    change m (x (0 : Fin 2)) (y (0 : Fin 2)) = m (x (1 : Fin 2)) (y (1 : Fin 2))
    rw [ex,ey]

def pinTable (v : V) (d : Fin k) := tupleTable 1 (fun _ => v) (fun t => t 0 = d)

theorem pinned_arc_consistency_iff {B : RelTemplate (Fin k)} [∀ i t, Decidable (B.rel i t)]
    {m : Fin k → Fin k → Fin k} (hm : MeetLaws m) (pres : Preserves B m) (a : Fin k)
    (atoms : List (Atom B (Fin n))) (pins : List (Fin n × Fin k)) :
    decideCSP m a (atoms.map tabulate ++ pins.map fun (v,d) => pinTable v d) = true ↔
    ∃ u, MatrixHolds atoms u ∧ ∀ p ∈ pins, u p.1 = p.2 := by
  have closed (v : Fin n) (d : Fin k) : TableClosed m (pinTable v d) := by
    intro x hx y hy
    have iff := table_mem 1 (fun _ => v) (fun t => t 0 = d)
    apply (iff _).mpr
    change m (x (0 : Fin 1)) (y (0 : Fin 1)) = d
    rw [(iff _).mp hx,(iff _).mp hy,hm.idem]
  have cp (u : Fin n → Fin k) (v : Fin n) (d : Fin k) : Fits (pinTable v d) u ↔ u v = d :=
    table_mem 1 (fun _ => v) (fun t => t 0 = d) _
  rw [decideCSP_iff hm a _ (by
    simp only [List.forall_mem_append,List.forall_mem_map,Prod.forall]
    exact ⟨fun t _ => tabulate_closed pres t,fun v d _ => closed v d⟩)]
  simp only [List.forall_mem_append,List.forall_mem_map,Prod.forall,cp,tabulate_iff,MatrixHolds]

end ArcConsistency
end QCSPCircuit
