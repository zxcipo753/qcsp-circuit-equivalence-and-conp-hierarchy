import QCSPCircuit.LayeredAlgebra

namespace QCSPCircuit

/-- A dense modular affine form. Coefficients are reduced residues at every gate. -/
structure ModularAffine (p n : Nat) where
  constant : Fin p
  coef : Fin n → Fin p

private def dot [NeZero p] : (n : Nat) → (Fin n → Fin p) → (Fin n → Fin p) → Fin p
  | 0,_,_ => 0
  | n+1,c,x => c 0 * x 0 + dot n (c ∘ Fin.succ) (x ∘ Fin.succ)

def ModularAffine.eval [NeZero p] (a : ModularAffine p n) (x : Fin n → Fin p) :=
  a.constant + dot n a.coef x

private def scalar [NeZero p] (c : Fin p) : ModularAffine p n := ⟨c,fun _ => 0⟩
private def basis [NeZero p] (j : Fin n) : ModularAffine p n := ⟨0,fun i => if i = j then 1 else 0⟩
private def addForm (a b : ModularAffine p n) := ModularAffine.mk (a.constant+b.constant) (fun i => a.coef i+b.coef i)
private def negForm (a : ModularAffine p n) := ModularAffine.mk (-a.constant) (fun i => -a.coef i)

private theorem dot_zero [NeZero p] (x : Fin n → Fin p) : dot n (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun q => 0*x 0+q) (ih (x ∘ Fin.succ))).trans (by grind)

private theorem affine_const [NeZero p] (a : Fin p) (x : Fin n → Fin p) : (scalar a).eval x = a := by
  simp [ModularAffine.eval,scalar,dot_zero]

private theorem affine_input [NeZero p] (j : Fin n) (x : Fin n → Fin p) : (basis j).eval x = x j := by
  suffices hit : dot n (fun i => if i = j then 1 else 0) x = x j by simp [ModularAffine.eval,basis,hit]
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.cases with
    | zero =>
      have e : (fun (i : Fin (n+1)) => if i = 0 then (1 : Fin p) else 0) ∘ Fin.succ = (fun _ => 0) := by
        funext i; simp [Fin.succ_ne_zero]
      simp [dot,e,dot_zero,Fin.one_mul]
    | succ j =>
      have e : (fun i : Fin (n+1) => if i = j.succ then (1 : Fin p) else 0) ∘ Fin.succ =
          (fun i => if i = j then 1 else 0) := by funext i; simp
      simp [dot,e,(Fin.succ_ne_zero j).symm,ih j (x ∘ Fin.succ),Fin.zero_mul]

private theorem dot_add [NeZero p] (a b x : Fin n → Fin p) : dot n (fun i => a i+b i) x = dot n a x + dot n b x := by
    induction n with
    | zero => simp [dot]
    | succ n ih =>
      change (a 0+b 0)*x 0 + dot n (fun i => a i.succ+b i.succ) (x ∘ Fin.succ) =
        (a 0*x 0 + dot n (a ∘ Fin.succ) (x ∘ Fin.succ)) + (b 0*x 0 + dot n (b ∘ Fin.succ) (x ∘ Fin.succ))
      have e := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ)
      simp only [Function.comp_apply] at e; rw [e]; grind

private theorem affine_add [NeZero p] (a b : ModularAffine p n) (x : Fin n → Fin p) :
    (addForm a b).eval x = a.eval x + b.eval x := by
  simp only [ModularAffine.eval,addForm,dot_add]; grind

private theorem dot_neg [NeZero p] (a x : Fin n → Fin p) : dot n (fun i => -a i) x = -(dot n a x) := by
    induction n with
    | zero => simp [dot]; grind
    | succ n ih =>
      change (-a 0)*x 0 + dot n (fun i => -a i.succ) (x ∘ Fin.succ) = -(a 0*x 0 + dot n (a ∘ Fin.succ) (x ∘ Fin.succ))
      have e := ih (a ∘ Fin.succ) (x ∘ Fin.succ)
      simp only [Function.comp_apply] at e; rw [e]; grind

private theorem affine_neg [NeZero p] (a : ModularAffine p n) (x : Fin n → Fin p) :
    (negForm a).eval x = -(a.eval x) := by
  simp only [ModularAffine.eval,negForm,dot_neg]; grind

private def refIndex : Fin m ⊕ Fin n → Fin (m+n) := Sum.elim (Fin.castAdd n) (Fin.natAdd m)
private def refAt : Fin (m+n) → Fin m ⊕ Fin n := Fin.addCases Sum.inl Sum.inr

private theorem refAt_index (r : Fin m ⊕ Fin n) : refAt (refIndex r) = r := by
  cases r <;> simp [refAt,refIndex]

private theorem index_refAt (i : Fin (m+n)) : refIndex (refAt (m := m) i) = i := by
  induction i using Fin.addCases <;> simp [refAt,refIndex]

section Layers
variable {p : Fin h → Nat} (hp : ∀ j, 2 ≤ p j)
variable [nz : ∀ j, NeZero (p j)]

private def isNonzero (j : Fin h) (v : Fin n) : Fin (p j) := ⟨if v.val = 0 then 0 else 1,by have := hp j; split <;> omega⟩

/-- Each coordinate is affine in the raw inputs at that coordinate and the Boolean
nonzero tests of the rows one level higher. -/
structure CanonicalBank (p : Fin h → Nat) (m r : Nat) where
  row : (j : Fin h) → Fin r → ModularAffine (p j) (m+r)

def CanonicalBank.values (B : CanonicalBank p m r) (x : Fin m → LayeredDom p) (j : Fin h) (i : Fin r) : Fin (p j) :=
  (B.row j i).eval (Fin.addCases (motive := fun _ => Fin (p j)) (fun a => x a j) (fun a =>
    if hj : j.val+1 < h then isNonzero hp j (B.values x ⟨j.val+1,hj⟩ a) else 0))
termination_by h-j.val

private def gateForm (C : Circuit (LayerAlg hp) (Fin m)) (j : Fin h)
    (g : Gate (LayerAlg hp) X) (f : X → ModularAffine (p j) (m+(m+C.nodes))) (src : X → Ref C) :
    ModularAffine (p j) (m+(m+C.nodes)) := match g with
  | .const c => scalar (c j)
  | .wire i => f i
  | .app .add a => addForm (f (a 0)) (f (a 1))
  | .app .neg a => negForm (f (a (0 : Fin 1)))
  | .app (.proj k) a => if k = j then f (a (0 : Fin 1)) else scalar 0
  | .app (.transfer k) a => if lowerIndex k = j then basis (Fin.natAdd m (refIndex (src (a (0 : Fin 1))))) else scalar 0

private def gateForms (C : Circuit (LayerAlg hp) (Fin m)) (j : Fin h) (i : Fin C.nodes) :
    ModularAffine (p j) (m+(m+C.nodes)) :=
  gateForm hp C j (C.gates i)
    (Sum.elim (fun v => basis (v.castAdd _)) (fun v => gateForms C j ⟨v.val,Nat.lt_trans v.isLt i.isLt⟩))
    (Sum.map id (fun v => ⟨v.val,Nat.lt_trans v.isLt i.isLt⟩))
termination_by i.val
decreasing_by exact v.isLt

def canonicalForm (C : Circuit (LayerAlg hp) (Fin m)) : CanonicalBank p m (m+C.nodes) :=
  ⟨fun j i => Sum.elim (fun v => basis (v.castAdd _)) (gateForms hp C j) (refAt i)⟩

private def trueInputs (C : Circuit (LayerAlg hp) (Fin m)) (x : Fin m → LayeredDom p) (j : Fin h) :
    Fin (m+(m+C.nodes)) → Fin (p j) :=
  Fin.addCases (fun i => x i j) (fun i => if e : j.val+1 < h then
    isNonzero hp j (refValue C x (refAt i) ⟨j.val+1,e⟩) else 0)

private theorem formGate_correct (C : Circuit (LayerAlg hp) (Fin m)) (x : Fin m → LayeredDom p) (j : Fin h)
    (g : Gate (LayerAlg hp) X) (src : X → Ref C) (f : X → ModularAffine (p j) (m+(m+C.nodes)))
    (prior : ∀ i, (f i).eval (trueInputs hp C x j) = refValue C x (src i) j) :
    (gateForm hp C j g f src).eval (trueInputs hp C x j) = g.eval (refValue C x ∘ src) j := by
  cases g with
  | const c => exact affine_const ..
  | wire i => exact prior i
  | app op a =>
    cases op with
    | add => exact (affine_add ..).trans (congrArg (fun z => z + _) (prior _) |>.trans (congrArg (_ + ·) (prior _)))
    | neg => exact (affine_neg ..).trans (congrArg Neg.neg (prior _))
    | proj k =>
      by_cases eq : k = j
      · subst j; simp [gateForm,Gate.eval,LayerAlg,layerProject,axisRead_entry,prior]
      · simp [gateForm,eq,affine_const,Gate.eval,LayerAlg,layerProject,axisRead_other hp k j eq,layerZero]
    | transfer k =>
      by_cases eq : lowerIndex k = j
      · subst j
        have next : (lowerIndex k).val+1 < h := (upperIndex k).isLt
        simp only [gateForm,ite_true,affine_input,trueInputs,Fin.addCases_right,dite_eq_left next,refAt_index]
        change isNonzero hp (lowerIndex k) _ = axisRead hp (axisEntry (lowerIndex k) _) (lowerIndex k)
        rw [axisRead_entry]
        rfl
      · simp [gateForm,eq,affine_const,Gate.eval,LayerAlg,axisTransfer,axisRead_other hp _ _ eq,layerZero]

private theorem form_correct (C : Circuit (LayerAlg hp) (Fin m)) (x : Fin m → LayeredDom p) (j : Fin h)
    (i : Fin C.nodes) : (gateForms hp C j i).eval (trueInputs hp C x j) = evalCircuit C x i j := by
  rw [gateForms.eq_def,evalCircuit.eq_def]
  apply (formGate_correct hp C x j (C.gates i) _ _ ?_).trans
  · apply congrArg (fun v => (C.gates i).eval v j)
    funext r; cases r <;> rfl
  · rintro (v|v)
    · exact (affine_input ..).trans (Fin.addCases_left ..)
    · exact form_correct C x j ⟨v.val,Nat.lt_trans v.isLt i.isLt⟩
termination_by i.val
decreasing_by exact v.isLt

theorem canonical_form_exact (C : Circuit (LayerAlg hp) (Fin m)) (x : Fin m → LayeredDom p) (j : Fin h) (r : Ref C) :
    (canonicalForm hp C).values hp x j (refIndex r) = refValue C x r j := by
  rw [CanonicalBank.values.eq_def]
  have eq : (Fin.addCases (motive := fun _ => Fin (p j)) (fun a => x a j) (fun a =>
      if hj : j.val+1 < h then isNonzero hp j ((canonicalForm hp C).values hp x ⟨j.val+1,hj⟩ a) else 0)) =
      trueInputs hp C x j := by
    funext idx
    induction idx using Fin.addCases with
    | left idx => simp [trueInputs]
    | right idx =>
      simp only [trueInputs,Fin.addCases_right]
      split
      next hj =>
        apply congrArg (isNonzero hp j)
        have ih := canonical_form_exact C x ⟨j.val+1,hj⟩ (refAt idx)
        rw [index_refAt] at ih; exact ih
      next => rfl
  rw [eq]
  simp only [canonicalForm,refAt_index]
  cases r with
  | inr i => exact form_correct hp C x j i
  | inl i => exact (affine_input ..).trans (Fin.addCases_left ..)
termination_by h-j.val
decreasing_by omega

/-- Number of stored residues in the dense bank, including constants and zero coefficients. -/
def CanonicalBank.residues {h : Nat} {p : Fin h → Nat} (_ : CanonicalBank p m r) := h*r*(1+m+r)

theorem canonical_form_size (C : Circuit (LayerAlg hp) (Fin m)) :
    (canonicalForm hp C).residues = h*(m+C.nodes)*(1+2*m+C.nodes) := by
  change h*(m+C.nodes)*(1+m+(m+C.nodes)) = _
  congr 1; omega


/-- A weighted modular gate. Each residue weight is a wire multiplicity; the
accepting residues are all nonzero residues after the constant shift. -/
structure ModLayer (p ports inputs outputs : Nat) where
  forms : Fin outputs → ModularAffine p ports
  wires : Fin ports → Bool ⊕ Fin inputs

private def bitResidue (j : Fin h) (b : Bool) : Fin (p j) := ⟨if b then 1 else 0,by have := hp j; split <;> omega⟩

def ModLayer.run {p : Nat} [NeZero p] (L : ModLayer p ports inputs outputs) (v : Fin inputs → Bool) (i : Fin outputs) :=
  decide (((L.forms i).eval (fun j => if Sum.elim id v (L.wires j) then 1 else 0)).val ≠ 0)

inductive ModularCircuit (m r : Nat)
  | first (p ports : Nat) (positive : 0 < p) (layer : ModLayer p ports m r)
  | next (prior : ModularCircuit m r) (p ports : Nat) (positive : 0 < p) (layer : ModLayer p ports r r)

def ModularCircuit.run (b : Fin m → Bool) : ModularCircuit m r → Fin r → Bool
  | .first p _ pos layer => letI : NeZero p := ⟨Nat.ne_of_gt pos⟩; layer.run b
  | .next prior p _ pos layer => letI : NeZero p := ⟨Nat.ne_of_gt pos⟩; layer.run (prior.run b)

def ModularCircuit.moduli : ModularCircuit m r → List Nat
  | .first p _ _ _ => [p]
  | .next prior p _ _ _ => p :: prior.moduli

def ModularCircuit.coefficientCount : ModularCircuit m r → Nat
  | .first _ ports _ _ => r*(ports+1)
  | .next prior _ ports _ _ => r*(ports+1)+prior.coefficientCount

def booleanAxisInput (k : Fin h) (v : Fin m → Bool) (i : Fin m) (j : Fin h) :=
  if j = k then bitResidue hp j (v i) else layerZero hp j

private theorem agreesAbove (B : CanonicalBank p m r) (x y : Fin m → LayeredDom p) (j : Fin h)
    (agree : ∀ i k, j.val ≤ k.val → x i k = y i k) (i : Fin r) :
    B.values hp x j i = B.values hp y j i := by
  rw [CanonicalBank.values.eq_def hp B x,CanonicalBank.values.eq_def hp B y]
  apply congrArg (B.row j i).eval
  funext t
  induction t using Fin.addCases with
  | left t => simp [agree _ _ (Nat.le_refl _)]
  | right t =>
    simp only [Fin.addCases_right]
    split
    next hj =>
      apply congrArg (isNonzero hp j)
      exact agreesAbove B x y ⟨j.val+1,hj⟩ (fun a k hk => agree a k (Nat.le_trans (Nat.le_succ _) hk)) t
    next => rfl
termination_by h-j.val
decreasing_by omega

private def frozen (B : CanonicalBank p m r) (k : Fin h) (i : Fin r) :=
  if e : k.val+1 < h then decide ((B.values hp (fun _ => layerZero hp) ⟨k.val+1,e⟩ i).val ≠ 0) else false

private def indexDown (k : Fin h) (d : Nat) : Fin h := ⟨k.val-d,by have := k.isLt; omega⟩

def modularSimulation (B : CanonicalBank p m r) (k : Fin h) : (d : Nat) → d ≤ k.val → ModularCircuit m r
  | 0,_ => .first (p k) (m+r) (by have := hp k; omega) ⟨B.row k,Fin.addCases Sum.inr (Sum.inl ∘ frozen hp B k)⟩
  | d+1,hd =>
    let j := indexDown k (d+1)
    .next (modularSimulation B k d (by omega)) (p j) (m+r) (by have := hp j; omega) ⟨B.row j,Fin.addCases (fun _ => .inl false) Sum.inr⟩

private theorem bitValue (j : Fin h) (b : Bool) : (if b then 1 else 0 : Fin (p j)) = bitResidue hp j b := by
  cases b with
  | false => rfl
  | true => exact Fin.ext (Nat.mod_eq_of_lt (hp j))

private theorem nonzeroBit (j : Fin h) (v : Fin n) :
    (if decide (v.val ≠ 0) then 1 else 0 : Fin (p j)) = isNonzero hp j v := by
  by_cases e : v.val = 0
  · simp [e,isNonzero]
  · simp [e,isNonzero]; exact Fin.ext (Nat.mod_eq_of_lt (hp j))

private theorem simulates (B : CanonicalBank p m r) (k : Fin h) (d : Nat) (hd : d ≤ k.val) (b : Fin m → Bool) (i : Fin r) :
    (modularSimulation hp B k d hd).run b i =
      decide ((B.values hp (booleanAxisInput hp k b) (indexDown k d) i).val ≠ 0) := by
  induction d generalizing i with
  | zero =>
    change decide (((B.row k i).eval _).val ≠ 0) = decide ((B.values hp (booleanAxisInput hp k b) k i).val ≠ 0)
    rw [CanonicalBank.values.eq_def]
    apply congrArg (fun f => decide (((B.row k i).eval f).val ≠ 0))
    funext t
    induction t using Fin.addCases with
    | left a =>
      simp only [Fin.addCases_left,Sum.elim_inr,booleanAxisInput,ite_true]
      exact bitValue hp k (b a)
    | right a =>
      simp only [Fin.addCases_right,Function.comp_apply,Sum.elim_inl,frozen]
      split
      next e =>
        have eq := agreesAbove hp B (fun _ => layerZero hp) (booleanAxisInput hp k b) ⟨k.val+1,e⟩
          (fun i j hj => by have ne : j ≠ k := fun h => by subst j; exact (Nat.not_succ_le_self _) hj
                            simp [booleanAxisInput,ne]) a
        rw [eq]; exact nonzeroBit hp _ _
      next => rfl
  | succ d ih =>
    let j := indexDown k (d+1)
    have hj : j.val+1 < h := by simp [j,indexDown]; have := k.isLt; omega
    have upper : (⟨j.val+1,hj⟩ : Fin h) = indexDown k d := Fin.ext (by simp [j,indexDown]; omega)
    change decide (((B.row j i).eval _).val ≠ 0) = decide ((B.values hp (booleanAxisInput hp k b) j i).val ≠ 0)
    rw [CanonicalBank.values.eq_def]
    apply congrArg (fun f => decide (((B.row j i).eval f).val ≠ 0))
    funext t
    induction t using Fin.addCases with
    | left a =>
      have ne : j ≠ k := by intro e; have := congrArg Fin.val e; simp [j,indexDown] at this; omega
      simp only [Fin.addCases_left,Sum.elim_inl,booleanAxisInput,ne,ite_false]
      rfl
    | right a =>
      simp only [Fin.addCases_right,Sum.elim_inr,dite_eq_left hj,ih (by omega)]
      exact (nonzeroBit hp j _).trans (congrArg (fun idx => isNonzero hp j (B.values hp (booleanAxisInput hp k b) idx a)) upper.symm)

private theorem simulation_shape (B : CanonicalBank p m r) (k : Fin h) (d : Nat) (hd : d ≤ k.val) :
    (modularSimulation hp B k d hd).moduli = (List.range (d+1)).map (fun i => p (indexDown k (d-i))) ∧
    (modularSimulation hp B k d hd).coefficientCount = (d+1)*(r*(m+r+1)) := by
  induction d with
  | zero => simp [modularSimulation,ModularCircuit.moduli,ModularCircuit.coefficientCount,indexDown,List.range_succ]
  | succ d ih =>
    obtain ⟨shape,size⟩ := ih (by omega)
    simp only [modularSimulation,ModularCircuit.moduli,ModularCircuit.coefficientCount,shape,size]
    constructor
    · rw [List.range_succ_eq_map (n := d+1)]
      simp [List.map_map,Function.comp_def]
    · rw [Nat.succ_mul (d+1),Nat.add_comm (r*(m+r+1))]

/-- The depth-(k-j) modular simulation on Boolean inputs along coordinate k.
The indices are zero based. The count includes the multiplicity coefficient for every port. -/
theorem ikk_fact_3_1 (C : Circuit (LayerAlg hp) (Fin m)) (j k : Fin h) (lt : j.val < k.val) (r : Ref C) :
    let d := k.val-j.val-1
    let cc := modularSimulation hp (canonicalForm hp C) k d (by omega)
    cc.moduli = (List.range (k.val-j.val)).map (fun i => p ⟨j.val+1+min i d,by have := k.isLt; dsimp [d]; omega⟩) ∧
    cc.coefficientCount ≤ (canonicalForm hp C).residues ∧
    ∀ b : Fin m → Bool, cc.run b (refIndex r) =
      decide ((refValue C (booleanAxisInput hp k b) r ⟨j.val+1,by omega⟩).val ≠ 0) := by
  let d := k.val-j.val-1
  have hd : d ≤ k.val := by simp [d]; omega
  obtain ⟨shape,size⟩ := simulation_shape hp (canonicalForm hp C) k d hd
  have len : d+1 = k.val-j.val := by dsimp [d]; omega
  refine ⟨?_,?_,?_⟩
  · rw [shape,len]
    apply List.map_congr_left
    intro i mem
    have hlt := List.mem_range.mp mem
    apply congrArg p; apply Fin.ext; simp [indexDown,d]; omega
  · rw [size]
    change (d+1)*((m+C.nodes)*(m+(m+C.nodes)+1)) ≤ h*(m+C.nodes)*(1+m+(m+C.nodes))
    rw [Nat.mul_assoc h, show 1+m+(m+C.nodes) = m+(m+C.nodes)+1 from by omega]
    exact Nat.mul_le_mul_right _ (by have := k.isLt; omega)
  · intro b
    have e : indexDown k d = (⟨j.val+1,by omega⟩ : Fin h) := Fin.ext (by simp [indexDown,d]; omega)
    have value := simulates hp (canonicalForm hp C) k d hd b (refIndex r)
    rw [canonical_form_exact,e] at value
    exact value


/-- An ordinary nested canonical expression. Every subexpression feeding a nonzero test
belongs to the immediately higher coordinate. The final coordinate has no such tests. -/
inductive CanonicalTree (p : Fin h → Nat) (m r : Nat) : Fin h → Type
  | top (j : Fin h) (last : j.val+1 = h) (a : ModularAffine (p j) (m+r)) : CanonicalTree p m r j
  | node (j : Fin h) (next : j.val+1 < h) (a : ModularAffine (p j) (m+r))
      (children : Fin r → CanonicalTree p m r ⟨j.val+1,next⟩) : CanonicalTree p m r j

def CanonicalTree.value (x : Fin m → LayeredDom p) : {j : Fin h} → CanonicalTree p m r j → Fin (p j)
  | _,.top j _ a => a.eval (Fin.addCases (fun i => x i j) (fun _ => 0))
  | _,.node j _ a children => a.eval (Fin.addCases (fun i => x i j) (fun t => isNonzero hp j ((children t).value x)))

def CanonicalTree.size : {j : Fin h} → CanonicalTree p m r j → Nat
  | _, .top _ _ _ => m+r+1
  | _, .node _ _ _ kids => m+r+1+(List.ofFn (fun i => (kids i).size)).sum

def expandCanonical (B : CanonicalBank p m r) (j : Fin h) (i : Fin r) : CanonicalTree p m r j :=
  if e : j.val+1 < h then .node j e (B.row j i) (fun t => expandCanonical B ⟨j.val+1,e⟩ t)
  else .top j (by have := j.isLt; omega) (B.row j i)
termination_by h-j.val

private theorem expand_value (B : CanonicalBank p m r) (j : Fin h) (i : Fin r) (x : Fin m → LayeredDom p) :
    (expandCanonical B j i).value hp x = B.values hp x j i := by
  rw [expandCanonical.eq_def,CanonicalBank.values.eq_def]
  split
  next e =>
    simp only [CanonicalTree.value]
    apply congrArg (B.row j i).eval
    apply congrArg (Fin.addCases (motive := fun _ => Fin (p j)) (fun a => x a j))
    exact funext (fun t => congrArg (isNonzero hp j) (expand_value B ⟨j.val+1,e⟩ t x))
  next _ => simp only [CanonicalTree.value]
termination_by h-j.val
decreasing_by omega

private theorem finSum_bound (f : Fin r → Nat) (lim : ∀ i, f i ≤ cap) : (List.ofFn f).sum ≤ r*cap := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm _ cap]
    exact Nat.add_le_add (lim 0) (ih (f ∘ Fin.succ) (fun i => lim i.succ))

omit nz in
theorem expandCanonical_size (B : CanonicalBank p m r) (j : Fin h) (i : Fin r) :
    (expandCanonical B j i).size ≤ (m+r+1)*(r+1)^(h-(j.val+1)) := by
  rw [expandCanonical.eq_def]
  split
  next e =>
    let cap := (m+r+1)*(r+1)^(h-(j.val+2))
    have bound (t) : (expandCanonical B ⟨j.val+1,e⟩ t).size ≤ cap := expandCanonical_size B _ t
    have all := finSum_bound _ bound
    have levels : h-(j.val+1) = (h-(j.val+2))+1 := by omega
    have factor : 1 ≤ (r+1)^(h-(j.val+2)) := Nat.pow_pos (by omega)
    have base : m+r+1 ≤ cap := Nat.le_mul_of_pos_right _ factor
    rw [levels,Nat.pow_succ,← Nat.mul_assoc]
    change (m+r+1)+_ ≤ cap*(r+1)
    rw [Nat.mul_succ,Nat.mul_comm cap r,Nat.add_comm (r*cap)]
    exact Nat.add_le_add base all
  next ne =>
    have last : h-(j.val+1) = 0 := by omega
    simp [CanonicalTree.size,last]
termination_by h-j.val
decreasing_by omega

theorem canonical_tree_exact (C : Circuit (LayerAlg hp) (Fin m)) (x : Fin m → LayeredDom p) (j : Fin h) (r : Ref C) :
    (expandCanonical (canonicalForm hp C) j (refIndex r)).value hp x = refValue C x r j :=
  (expand_value hp _ _ _ _).trans (canonical_form_exact hp C x j r)

end Layers
end QCSPCircuit
