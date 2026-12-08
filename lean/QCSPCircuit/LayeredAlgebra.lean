import QCSPCircuit.WildcardBridge

namespace QCSPCircuit

abbrev LayeredDom {h : Nat} (p : Fin h → Nat) := (j : Fin h) → Fin (p j)
instance {p : Fin h → Nat} : DecidableEq (LayeredDom p) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨funext,congrFun⟩

def altPrimes (h : Nat) (j : Fin h) := 2 + j.val % 2
theorem alt_ge_two (h : Nat) (j : Fin h) : 2 ≤ altPrimes h j := by simp [altPrimes]

/-- Zero has a unique representation. A nonzero axis entry stores its residue minus one. -/
abbrev AxisDom {h : Nat} (p : Fin h → Nat) := Option ((j : Fin h) × Fin (p j - 1))

structure Bijection (X Y : Type) where
  forward : X → Y
  backward : Y → X
  leftInv : ∀ x, backward (forward x) = x
  rightInv : ∀ y, forward (backward y) = y

private def sigmaCard : (h : Nat) → (Fin h → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sigmaCard n (f ∘ Fin.succ)

private def sigmaFin : (h : Nat) → (f : Fin h → Nat) →
    Bijection ((i : Fin h) × Fin (f i)) (Fin (sigmaCard h f))
  | 0, _ => ⟨fun x => x.1.elim0, Fin.elim0, fun x => x.1.elim0, fun i => i.elim0⟩
  | n+1, f =>
    let e := sigmaFin n (f ∘ Fin.succ)
    let enc (i : Fin (n+1)) : Fin (f i) → Fin (f 0 + sigmaCard n (f ∘ Fin.succ)) :=
      Fin.cases (fun x => x.castAdd _) (fun j x => Fin.natAdd _ (e.forward ⟨j,x⟩)) i
    let dec : Fin (f 0 + sigmaCard n (f ∘ Fin.succ)) → (i : Fin (n+1)) × Fin (f i) :=
      Fin.addCases (motive := fun _ => (i : Fin (n+1)) × Fin (f i)) (fun x => ⟨0,x⟩) (fun y => ⟨(e.backward y).1.succ,(e.backward y).2⟩)
    let shift (x : (i : Fin n) × Fin ((f ∘ Fin.succ) i)) : (i : Fin (n+1)) × Fin (f i) :=
      ⟨x.1.succ,x.2⟩
    have left (x : Fin (f 0)) : dec (x.castAdd _) = ⟨0,x⟩ := Fin.addCases_left ..
    have right (y) : dec (Fin.natAdd _ y) = shift (e.backward y) := Fin.addCases_right ..
    ⟨fun x => enc x.1 x.2, dec, by
      rintro ⟨i,x⟩
      induction i using Fin.cases with
      | zero => exact left x
      | succ i =>
        change dec (Fin.natAdd _ (e.forward ⟨i,x⟩)) = _
        rw [right,e.leftInv]
    , by
      intro y
      change enc (dec y).1 (dec y).2 = y
      induction y using Fin.addCases with
      | left i => rw [left]; rfl
      | right i =>
        rw [right]
        change Fin.natAdd _ (e.forward (e.backward i)) = _
        rw [e.rightInv]⟩

private def optionFin (e : Bijection X (Fin n)) : Bijection (Option X) (Fin (n+1)) where
  forward := fun x => x.elim 0 (fun v => (e.forward v).succ)
  backward := Fin.cases none (fun i => some (e.backward i))
  leftInv x := by cases x <;> simp [Option.elim,e.leftInv]
  rightInv x := by induction x using Fin.cases <;> simp [Option.elim,e.rightInv]

private theorem alt_sigma (h start : Nat) :
    sigmaCard h (fun i => 1 + (start + i.val) % 2) =
      h + (h + start % 2) / 2 := by
  induction h generalizing start with
  | zero => simp [sigmaCard]
  | succ n ih =>
    simp only [sigmaCard, Fin.val_zero, Nat.add_zero]
    have step : ((fun (i : Fin (n+1)) => 1 + (start+i.val)%2) ∘ Fin.succ) =
        (fun i : Fin n => 1 + (start+1+i.val)%2) := by
      funext i
      simp only [Function.comp_apply, Fin.val_succ]
      omega
    rw [step,ih]
    omega

def wildcardAxisBijection (h : Nat) :
    Bijection (Option (AxisDom (altPrimes h))) (Fin (2 + 3*h/2)) := by
  let e := optionFin (optionFin (sigmaFin h (fun i => altPrimes h i - 1)))
  have eq : (fun i => altPrimes h i - 1) = (fun i : Fin h => 1 + (0 + i.val) % 2) := by
    funext i
    simp [altPrimes, Nat.add_comm]
  have card : sigmaCard h (fun i => altPrimes h i - 1) + 1 + 1 = 2 + 3*h/2 := by
    rw [eq,alt_sigma]
    omega
  exact card ▸ e

theorem wildcard_axis_cardinality (h : Nat) :
    Nonempty (Bijection (Option (AxisDom (altPrimes h))) (Fin (2+3*h/2))) :=
  ⟨wildcardAxisBijection h⟩

theorem six_element_bijection : Nonempty (Bijection (Option (AxisDom (altPrimes 3))) (Fin 6)) :=
  ⟨wildcardAxisBijection 3⟩

section Operations
variable {h : Nat} {p : Fin h → Nat} (hp : ∀ j, 2 ≤ p j)

def layerZero : LayeredDom p := fun j => ⟨0,by have := hp j; omega⟩

def axisEntry (j : Fin h) (x : Fin (p j)) : AxisDom p :=
  if hx : x.val = 0 then none else some ⟨j,⟨x.val - 1, by have := x.isLt; omega⟩⟩

def axisRead (x : AxisDom p) (j : Fin h) : Fin (p j) := match x with
  | none => layerZero hp j
  | some ⟨i,v⟩ => if e : i = j then e ▸ (⟨v.val + 1, by have := v.isLt; omega⟩ : Fin (p i))
    else layerZero hp j

theorem axisRead_entry (j : Fin h) (x : Fin (p j)) : axisRead hp (axisEntry j x) j = x := by
  apply Fin.ext
  by_cases hz : x.val = 0 <;> simp [axisEntry,axisRead,hz,layerZero] <;> omega

theorem axisRead_other (i j : Fin h) (ne : i ≠ j) (x : Fin (p i)) :
    axisRead hp (axisEntry i x) j = layerZero hp j := by
  by_cases hz : x.val = 0 <;> simp [axisEntry,axisRead,hz,ne]

theorem axisRead_injective (x y : AxisDom p) (e : axisRead hp x = axisRead hp y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      obtain ⟨j,b⟩ := y
      have eq := congrArg Fin.val (congrFun e j)
      simp [axisRead,layerZero] at eq
  | some x =>
    obtain ⟨i,a⟩ := x
    cases y with
    | none =>
      have eq := congrArg Fin.val (congrFun e i)
      simp [axisRead,layerZero] at eq
    | some y =>
      obtain ⟨j,b⟩ := y
      by_cases he : j = i
      · subst j
        have eq := congrArg Fin.val (congrFun e i)
        simp [axisRead] at eq
        rw [Fin.ext eq]
      · have eq := congrArg Fin.val (congrFun e i)
        simp [axisRead,layerZero,he] at eq

def layerProject (j : Fin h) (x : LayeredDom p) := axisRead hp (axisEntry j (x j))
def lowerIndex (i : Fin (h-1)) : Fin h := ⟨i.val, by have := i.isLt; omega⟩
def upperIndex (i : Fin (h-1)) : Fin h := ⟨i.val+1, by have := i.isLt; omega⟩

def axisTransfer (i : Fin (h-1)) (x : LayeredDom p) : AxisDom p :=
  axisEntry (lowerIndex i) ⟨if (x (upperIndex i)).val = 0 then 0 else 1, by
    have := hp (lowerIndex i); split <;> omega⟩

inductive LayerOp (h : Nat)
  | add | neg | proj (j : Fin h) | transfer (i : Fin (h-1))
  deriving DecidableEq

inductive AxisOp (h : Nat)
  | add (j : Fin h) | neg (j : Fin h) | proj (j : Fin h) | transfer (i : Fin (h-1))
  deriving DecidableEq

abbrev LayerAlg : FinAlg (LayeredDom p) where
  Sym := LayerOp h
  ops := [.add,.neg] ++ List.ofFn .proj ++ List.ofFn .transfer
  complete i := by cases i <;> simp [List.mem_ofFn]
  arity
    | .add => 2
    | _ => 1
  op
    | .add, x => fun j => x 0 j + x 1 j
    | .neg, x => fun j => -(x 0 j)
    | .proj j, x => layerProject hp j (x (0 : Fin 1))
    | .transfer i, x => axisRead hp (axisTransfer hp i (x (0 : Fin 1)))

abbrev AxisAlg : FinAlg (AxisDom p) where
  Sym := AxisOp h
  ops := List.ofFn .add ++ List.ofFn .neg ++ List.ofFn .proj ++ List.ofFn .transfer
  complete i := by cases i <;> simp [List.mem_ofFn]
  arity
    | .add _ => 2
    | _ => 1
  op
    | .add j, x => axisEntry j (axisRead hp (x 0) j + axisRead hp (x 1) j)
    | .neg j, x => axisEntry j (-(axisRead hp (x 0) j))
    | .proj j, x => axisEntry j (axisRead hp (x 0) j)
    | .transfer i, x => axisTransfer hp i (axisRead hp (x 0))

/-- The ambient term for each axis operation, evaluated on unrestricted product inputs. -/
def liftedAxisOp (op : AxisOp h) (x : Fin ((AxisAlg hp).arity op) → LayeredDom p) : LayeredDom p :=
  match op with
  | .add j => layerProject hp j (fun i => x (0 : Fin 2) i + x (1 : Fin 2) i)
  | .neg j => layerProject hp j (fun i => -(x (0 : Fin 1) i))
  | .proj j => layerProject hp j (x (0 : Fin 1))
  | .transfer i => axisRead hp (axisTransfer hp i (x (0 : Fin 1)))

def liftAxisGate (g : Gate (AxisAlg hp) X) (v : X → LayeredDom p) : LayeredDom p :=
  match g with
  | .wire i => v i
  | .const c => axisRead hp c
  | .app j args => liftedAxisOp hp j (v ∘ args)

theorem liftAxisGate_exact (g : Gate (AxisAlg hp) X) (v : X → AxisDom p) :
    liftAxisGate hp g (axisRead hp ∘ v) = axisRead hp (g.eval v) := by
  cases g with
  | wire => rfl
  | const => rfl
  | app j args => cases j <;> rfl

def evalLifted (C : Circuit (AxisAlg hp) U) (u : U → LayeredDom p) (i : Fin C.nodes) :
    LayeredDom p := liftAxisGate hp (C.gates i) (Sum.elim u fun j =>
      evalLifted C u ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩)
termination_by i.val
decreasing_by exact j.isLt

theorem evalLifted_exact (C : Circuit (AxisAlg hp) U) (u : U → AxisDom p) (i : Fin C.nodes) :
    evalLifted hp C (axisRead hp ∘ u) i = axisRead hp (evalCircuit C u i) := by
  rw [evalLifted.eq_def,evalCircuit.eq_def,← liftAxisGate_exact]
  apply congrArg (liftAxisGate hp (C.gates i))
  funext x
  cases x with
  | inl => rfl
  | inr j => exact evalLifted_exact C u ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
termination_by i.val
decreasing_by exact j.isLt

def hamming (z : X) [DecidableEq X] (x : Fin m → X) :=
  ((List.ofFn id : List (Fin m)).filter fun i => decide (x i ≠ z)).length

private theorem hamming_le {x : Fin m → X} {y : Fin m → Y} [DecidableEq X] [DecidableEq Y]
    (zx : X) (zy : Y) (h : ∀ i, x i = zx → y i = zy) : hamming zy y ≤ hamming zx x := by
  have aux (l : List (Fin m)) :
      (l.filter fun i => decide (y i ≠ zy)).length ≤ (l.filter fun i => decide (x i ≠ zx)).length := by
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a l ih =>
      by_cases hx : x a = zx <;> by_cases hy : y a = zy <;> simp_all <;> omega
  exact aux _

def liftedValue (C : Circuit (AxisAlg hp) U) (u : U → LayeredDom p) : Ref C → LayeredDom p :=
  Sum.elim u (evalLifted hp C u)

theorem axis_sparse_witness_transfer (C : Circuit (AxisAlg hp) (Fin m)) (t s : Ref C)
    (axes : Fin m → Fin h) (d : LayeredDom p) (hd : d ≠ layerZero hp) (W : Nat)
    (sol : ∃ y : Fin m → LayeredDom p, hamming (layerZero hp) y ≤ W ∧
      ∀ j, (liftedValue hp C (fun i => layerProject hp (axes i) (y i)) t j -
        liftedValue hp C (fun i => layerProject hp (axes i) (y i)) s j) - d j = layerZero hp j) :
    ∃ x : Fin m → AxisDom p, hamming none x ≤ W ∧
      Sum.elim x (evalCircuit C x) t ≠ Sum.elim x (evalCircuit C x) s := by
  obtain ⟨y,hy,eq⟩ := sol
  let x (i : Fin m) := axisEntry (axes i) (y i (axes i))
  have bound := hamming_le (x := y) (y := x) (layerZero hp) none (fun i e => by
    simp [x,e,axisEntry,layerZero])
  refine ⟨x,Nat.le_trans bound hy,?_⟩
  intro same
  apply hd
  have exactRef (r : Ref C) :
      liftedValue hp C (fun i => layerProject hp (axes i) (y i)) r =
      axisRead hp (Sum.elim x (evalCircuit C x) r) := by
    cases r with
    | inl => rfl
    | inr i => exact evalLifted_exact hp C x i
  funext j
  have e := eq j
  rw [exactRef,exactRef,same] at e
  haveI : NeZero (p j) := ⟨by have := hp j; omega⟩
  rw [Fin.sub_self] at e
  have ez : (0 : Fin (p j)) - d j = 0 := e
  have z := congrArg Fin.val ez
  rw [Fin.val_sub] at z
  have := (d j).isLt
  have hp' := hp j
  apply Fin.ext
  change (d j).val = 0
  by_cases hn : (d j).val = 0
  · exact hn
  have less : p j - (d j).val < p j := by omega
  simp only [Fin.val_zero,Nat.add_zero,Nat.mod_eq_of_lt less] at z
  omega

/-- At target difference zero a reflexive identity has a zero-support solution to
the projected equation and no failing assignment. -/
theorem zero_difference_counterexample (C : Circuit (AxisAlg hp) (Fin m)) (t : Ref C) (axes : Fin m → Fin h) :
    (∃ y : Fin m → LayeredDom p, hamming (layerZero hp) y = 0 ∧
      ∀ j, (liftedValue hp C (fun i => layerProject hp (axes i) (y i)) t j -
        liftedValue hp C (fun i => layerProject hp (axes i) (y i)) t j) - layerZero hp j = layerZero hp j) ∧
    ¬∃ x, refValue C x t ≠ refValue C x t := by
  refine ⟨⟨fun _ => layerZero hp,by simp [hamming],?_⟩,by simp⟩
  intro j
  haveI : NeZero (p j) := ⟨by have := hp j; omega⟩
  change (_ - _) - 0 = (0 : Fin (p j))
  rw [Fin.sub_self,Fin.sub_self]

end Operations

def DAlt (h : Nat) := LayerAlg (alt_ge_two h)
def D232 := DAlt 3

/-- Exact arithmetic comparison after a polynomial blowup in the input length. -/
theorem log_power_gap (h C d q L : Nat) (_hq : 0 < q)
    (hL : q * C * d ^ h < L) :
    q * (C * (d * L) ^ h) < L ^ (h+1) := by
  have pos := Nat.pow_pos (by omega : 0 < L) (n := h)
  have e := Nat.mul_lt_mul_of_pos_right hL pos
  simpa only [Nat.mul_pow, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using e


private abbrev five := AxisAlg (alt_ge_two 3)

def mixedAxisCircuit : Circuit five Unit where
  nodes := 7
  gates i := match i with
    | ⟨0,_⟩ => .app (.transfer 1) (fun _ => .inl ())
    | ⟨1,_⟩ => .app (.add 1) (Fin.cases (.inl ()) (fun _ => .inr 0))
    | ⟨2,_⟩ => .app (.transfer 0) (fun _ => .inr 1)
    | ⟨3,_⟩ => .app (.transfer 0) (fun _ => .inl ())
    | ⟨4,_⟩ => .app (.transfer 0) (fun _ => .inr 0)
    | ⟨5,_⟩ => .app (.add 0) (Fin.cases (.inr 2) (fun _ => .inr 3))
    | ⟨6,_⟩ => .app (.add 0) (Fin.cases (.inr 5) (fun _ => .inr 4))

def mixedInput (i : Fin 3) : Fin (altPrimes 3 i) :=
  ⟨if i.val = 0 then 0 else 1, by have := alt_ge_two 3 i; split <;> omega⟩

theorem mixed_axis_necessity_witness :
    (∀ x, evalCircuit mixedAxisCircuit (fun _ => x) (6 : Fin 7) = none) ∧
    (evalLifted (alt_ge_two 3) mixedAxisCircuit (fun _ => mixedInput) (6 : Fin 7) 0).val = 1 := by
  let e := optionFin (sigmaFin 3 (fun i => altPrimes 3 i - 1))
  have all : ∀ i, evalCircuit mixedAxisCircuit (fun _ => e.backward i) (6 : Fin 7) = none := by decide +kernel
  exact ⟨fun x => e.leftInv x ▸ all (e.forward x), by decide +kernel⟩

section Simulation
variable {h : Nat} {p : Fin h → Nat} (hp : ∀ j, 2 ≤ p j)

private theorem packed_lt {n : Nat} (i : Fin n) (j : Fin h) : j.val + h*i.val < n*h := by
  have lt := Nat.add_lt_add_right j.isLt (h*i.val)
  have le := Nat.mul_le_mul_left h (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at le
  calc j.val + h*i.val < h + h*i.val := lt
       _ = h*i.val+h := Nat.add_comm ..
       _ ≤ h*n := le
       _ = n*h := Nat.mul_comm ..

private def pack {n : Nat} (i : Fin n) (j : Fin h) : Fin (n*h) :=
  ⟨j.val + h*i.val,packed_lt i j⟩

private theorem width_pos (t : Fin (n*h)) : 0 < h := by
  cases h with
  | zero => simp at t; exact t.elim0
  | succ => omega

private def bank (t : Fin (n*h)) : Fin n :=
  ⟨t.val / h,(Nat.div_lt_iff_lt_mul (width_pos t)).mpr t.isLt⟩
private def lane (t : Fin (n*h)) : Fin h := ⟨t.val % h,Nat.mod_lt _ (width_pos t)⟩

@[simp] private theorem bank_pack (i : Fin n) (j : Fin h) : bank (pack i j) = i := by
  apply Fin.ext
  simp [bank,pack,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt]

@[simp] private theorem lane_pack (i : Fin n) (j : Fin h) : lane (pack i j) = j := by
  apply Fin.ext
  simp [lane,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

private def prior (t : Fin (n*h)) (i : Fin (bank t).val) (j : Fin h) : Fin t.val :=
  ⟨j.val + h*i.val, Nat.lt_of_div_lt_div (by
    change (j.val+h*i.val)/h < t.val/h
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
    exact i.isLt)⟩

private def axisGate (g : Gate (LayerAlg hp) X) (j : Fin h) (get : X → Fin h → Y) :
    Gate (AxisAlg hp) Y := match g with
  | .const c => .const (axisEntry j (c j))
  | .wire i => .app (.proj j) (fun _ => get i j)
  | .app .add arg => .app (.add j) (fun k => get (arg k) j)
  | .app .neg arg => .app (.neg j) (fun k => get (arg k) j)
  | .app (.proj i) arg => if i = j then .app (.proj j) (fun _ => get (arg (0 : Fin 1)) j)
    else .const none
  | .app (.transfer i) arg => if lowerIndex i = j then
      .app (.transfer i) (fun _ => get (arg (0 : Fin 1)) (upperIndex i)) else .const none

private theorem axisGate_exact (g : Gate (LayerAlg hp) X) (j : Fin h) (get : X → Fin h → Y)
    (v : Y → AxisDom p) (w : X → LayeredDom p)
    (hv : ∀ i k, axisRead hp (v (get i k)) k = w i k) :
    (axisGate hp g j get).eval v = axisEntry j (g.eval w j) := by
  cases g with
  | const => rfl
  | wire i => exact congrArg (axisEntry j) (hv i j)
  | app op arg =>
    cases op with
    | add =>
      change axisEntry j (_ + _) = axisEntry j (_ + _)
      simp only [Function.comp_apply,hv]
    | neg =>
      change axisEntry j (-_) = axisEntry j (-_)
      simp only [Function.comp_apply,hv]
    | proj i =>
      by_cases eq : i = j
      · subst i
        simp only [axisGate,↓reduceIte,Gate.eval,AxisAlg,LayerAlg,Function.comp_apply,
          layerProject,axisRead_entry,hv]
      · simp only [axisGate,eq,↓reduceIte,Gate.eval,LayerAlg,layerProject,axisRead_other hp _ _ eq]
        rfl
    | transfer i =>
      by_cases eq : lowerIndex i = j
      · subst j
        simp only [axisGate,↓reduceIte,Gate.eval,AxisAlg,LayerAlg,Function.comp_apply,
          axisTransfer,axisRead_entry,hv]
      · simp only [axisGate,eq,↓reduceIte,Gate.eval,LayerAlg,axisTransfer,axisRead_other hp _ _ eq]
        rfl

/-- Gate i occupies one consecutive block of h output wires. -/
abbrev axisCircuit (C : Circuit (LayerAlg hp) U) : Circuit (AxisAlg hp) (U × Fin h) where
  nodes := C.nodes*h
  gates t := axisGate hp (C.gates (bank t)) (lane t) (fun x j =>
    x.elim (fun u => .inl (u,j)) (fun i => .inr (prior t i j)))

def axisDecode (x : U × Fin h → AxisDom p) (u : U) (j : Fin h) := axisRead hp (x (u,j)) j

private theorem axis_eval_at (C : Circuit (LayerAlg hp) U) (x : U × Fin h → AxisDom p)
    (t : Fin (C.nodes*h)) :
    evalCircuit (axisCircuit hp C) x t =
      axisEntry (lane t) (evalCircuit C (axisDecode hp x) (bank t) (lane t)) := by
  rw [evalCircuit.eq_def (axisCircuit hp C),evalCircuit.eq_def C]
  refine axisGate_exact hp (Y := (U × Fin h) ⊕ Fin t.val) (C.gates (bank t)) (lane t)
    (fun x j => x.elim (fun u => .inl (u,j)) (fun i => .inr (prior t i j)))
    (Sum.elim x (fun j => evalCircuit (axisCircuit hp C) x ⟨j.val,Nat.lt_trans j.isLt t.isLt⟩))
    (Sum.elim (axisDecode hp x) (fun j => evalCircuit C (axisDecode hp x)
      ⟨j.val,Nat.lt_trans j.isLt (bank t).isLt⟩)) ?_
  rintro (u | i) j
  · rfl
  · let old : Fin C.nodes := ⟨i.val,Nat.lt_trans i.isLt (bank t).isLt⟩
    have e := axis_eval_at C x (pack old j)
    rw [bank_pack,lane_pack] at e
    exact (congrArg (fun z => axisRead hp z j) e).trans (axisRead_entry hp j _)
termination_by t.val
decreasing_by exact (prior t i j).isLt


private def outputLane (C : Circuit (LayerAlg hp) U) (r : Ref C) (j : Fin h) :
    Gate (AxisAlg hp) (Ref (axisCircuit hp C)) :=
  .app (.proj j) (fun _ => r.elim (fun u => .inl (u,j)) (fun i => .inr (pack i j)))

private theorem outputLane_exact (C : Circuit (LayerAlg hp) U) (x : U × Fin h → AxisDom p) (r : Ref C)
    (j : Fin h) : (outputLane hp C r j).eval (refValue (axisCircuit hp C) x) =
      axisEntry j (refValue C (axisDecode hp x) r j) := by
  cases r with
  | inl u => rfl
  | inr i =>
    change axisEntry j (axisRead hp (evalCircuit (axisCircuit hp C) x (pack i j)) j) = _
    rw [axis_eval_at,bank_pack,lane_pack,axisRead_entry]
    rfl

def axisLower (C : Circuit (LayerAlg hp) U) (t s : Ref C) : IdentityList (AxisAlg hp) (U × Fin h) :=
  addTests (axisCircuit hp C) (List.ofFn fun j => (outputLane hp C t j, outputLane hp C s j)) []

theorem axis_lower_reduction_iff (C : Circuit (LayerAlg hp) U) (t s : Ref C) :
    CEQVSingle C t s ↔ (axisLower hp C t s).Valid := by
  have fibre (x : U × Fin h → AxisDom p) :
      (∀ r ∈ (axisLower hp C t s).pairs, refValue (axisLower hp C t s).circuit x r.1 =
        refValue (axisLower hp C t s).circuit x r.2) ↔
        refValue C (axisDecode hp x) t = refValue C (axisDecode hp x) s := by
    apply (addTests_spec _ _ _ x).trans
    simp only [List.not_mem_nil, false_implies, implies_true, and_true]
    constructor
    · intro all
      funext j
      have eq := congrArg (fun v => axisRead hp v j) (all _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
      simpa only [outputLane_exact,axisRead_entry] using eq
    · intro e r hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      simp only [outputLane_exact,e]
  constructor
  · intro yes x
    exact (fibre x).mpr (yes _ (t,s) (by simp))
  · intro yes v r hr
    obtain rfl := List.mem_singleton.mp hr
    let enc (pair : U × Fin h) := axisEntry pair.2 (v pair.1 pair.2)
    have eq : axisDecode hp enc = v := funext fun i => funext fun j => axisRead_entry hp j _
    exact eq ▸ (fibre enc).mp (yes enc)

theorem axis_lower_reduction_size (C : Circuit (LayerAlg hp) U) (t s : Ref C) :
    (axisLower hp C t s).circuit.nodes = C.nodes*h + 2*h ∧ (axisLower hp C t s).pairs.length = h := by
  simpa only [axisLower,List.length_ofFn,List.length_nil,Nat.zero_add,axisCircuit] using
    addTests_size (axisCircuit hp C) (List.ofFn fun j => (outputLane hp C t j,outputLane hp C s j)) []

end Simulation

def altAxisBijection (h : Nat) : Bijection (AxisDom (altPrimes h)) (Fin (1 + 3*h/2)) := by
  let e := optionFin (sigmaFin h (fun i => altPrimes h i - 1))
  have eq : (fun i => altPrimes h i - 1) = (fun i : Fin h => 1 + (0 + i.val) % 2) := by
    funext i; simp [altPrimes,Nat.add_comm]
  have card : sigmaCard h (fun i => altPrimes h i - 1) + 1 = 1 + 3*h/2 := by
    rw [eq,alt_sigma]; omega
  exact card ▸ e

abbrev transportAlg (e : Bijection X Y) (A : FinAlg X) : FinAlg Y :=
  ⟨A.Sym,A.ops,A.complete,A.arity,fun j x => e.forward (A.op j (e.backward ∘ x))⟩

abbrev B₃ := W (transportAlg (altAxisBijection 3) (AxisAlg (alt_ge_two 3)))

private def transportGate (e : Bijection X Y) {A : FinAlg X} (f : V → V') :
    Gate A V → Gate (transportAlg e A) V'
  | .const c => .const (e.forward c)
  | .wire r => .wire (f r)
  | .app op args => .app op (f ∘ args)

private theorem transportGate_eval (e : Bijection X Y) {A : FinAlg X} (f : V → V')
    (g : Gate A V) (v : V → X) (w : V' → Y) (he : ∀ i, w (f i) = e.forward (v i)) :
    (transportGate e f g).eval w = e.forward (g.eval v) := by
  cases g with
  | const => rfl
  | wire i => exact he i
  | app op args =>
    apply congrArg e.forward
    apply congrArg (A.op op)
    funext i
    exact (congrArg e.backward (he _)).trans (e.leftInv _)

abbrev transportCircuit (e : Bijection X Y) {A : FinAlg X} (f : U → V) (C : Circuit A U) :
    Circuit (transportAlg e A) V :=
  ⟨C.nodes,fun i => transportGate e (Sum.map f id) (C.gates i)⟩

private theorem transportCircuit_eval (e : Bijection X Y) {A : FinAlg X} (f : U → V)
    (C : Circuit A U) (x : U → X) (y : V → Y) (eq : ∀ i, y (f i) = e.forward (x i))
    (i : Fin C.nodes) : evalCircuit (transportCircuit e f C) y i = e.forward (evalCircuit C x i) := by
  rw [evalCircuit.eq_def (transportCircuit e f C),evalCircuit.eq_def C]
  apply transportGate_eval e (Sum.map f id) (C.gates i)
  rintro (u | j)
  · exact eq u
  · exact transportCircuit_eval e f C x y eq ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
termination_by i.val
decreasing_by exact j.isLt

def relabelIdentities (e : Bijection X Y) {A : FinAlg X} (u : Bijection U V) (I : IdentityList A U) :
    IdentityList (transportAlg e A) V :=
  ⟨transportCircuit e u.forward I.circuit,I.pairs.map (Prod.map (Sum.map u.forward id) (Sum.map u.forward id))⟩

theorem relabelIdentities_iff (e : Bijection X Y) {A : FinAlg X} (u : Bijection U V)
    (I : IdentityList A U) : (relabelIdentities e u I).Valid ↔ I.Valid := by
  have refEq (x : U → X) (y : V → Y) (eq : ∀ i, y (u.forward i) = e.forward (x i)) (r : Ref I.circuit) :
      refValue (transportCircuit e u.forward I.circuit) y (Sum.map u.forward id r) =
        e.forward (refValue I.circuit x r) := by
    cases r with
    | inl v => exact eq v
    | inr i => exact transportCircuit_eval e _ _ x y eq i
  constructor
  · intro h x p hp
    let y := e.forward ∘ x ∘ u.backward
    have eq i : y (u.forward i) = e.forward (x i) := by simp [y,u.leftInv]
    have hit := h y _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have w := ((refEq x y eq _).symm.trans hit).trans (refEq x y eq _)
    exact (e.leftInv _).symm.trans ((congrArg e.backward w).trans (e.leftInv _))
  · intro h y p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    let x := e.backward ∘ y ∘ u.forward
    have eq i : y (u.forward i) = e.forward (x i) := by simp [x,e.rightInv]
    exact ((refEq x y eq _).trans (congrArg e.forward (h x q hq))).trans (refEq x y eq _).symm

def inputBanks (n h : Nat) : Bijection (Fin n × Fin h) (Fin (n*h)) where
  forward x := pack x.1 x.2
  backward t := (bank t,lane t)
  leftInv x := by simp
  rightInv t := Fin.ext (Nat.mod_add_div t.val h)

def sixElementInstance (C : Circuit D232 (Fin n)) (t s : Ref C) :=
  let I := relabelIdentities (altAxisBijection 3) (inputBanks n 3) (axisLower (alt_ge_two 3) C t s)
  (circuitsToQCSP I.circuit I.pairs).toSentence

theorem six_element_lower_iff (C : Circuit D232 (Fin n)) (t s : Ref C) :
    CEQVSingle C t s ↔ QCSPHolds (B := B₃) (sixElementInstance C t s) :=
  (axis_lower_reduction_iff (alt_ge_two 3) C t s).trans
    ((relabelIdentities_iff (altAxisBijection 3) (inputBanks n 3) _).symm.trans
      (circuitsToQCSP_game_iff (by decide) _ _))

def truncateLayers (x : LayeredDom (altPrimes (h+2))) (j : Fin h) : Fin (altPrimes h j) := x (j.castAdd 2)

def padLayers (x : LayeredDom (altPrimes h)) (j : Fin (h+2)) : Fin (altPrimes (h+2) j) :=
  if hj : j.val < h then x ⟨j.val,hj⟩ else layerZero (alt_ge_two _) j

theorem truncate_pad (x : LayeredDom (altPrimes h)) : truncateLayers (padLayers x) = x := by
  funext j
  simp [truncateLayers,padLayers,j.isLt]

private def liftLayerGate : Gate (DAlt h) V → Gate (DAlt (h+2)) V
  | .const x => .const (padLayers x)
  | .wire i => .wire i
  | .app .add args => .app .add args
  | .app .neg args => .app .neg args
  | .app (.proj j) args => .app (.proj (j.castAdd 2)) args
  | .app (.transfer i) args => .app (.transfer ⟨i.val,by have := i.isLt; omega⟩) args

private theorem truncate_axis (j : Fin h) (v : Fin (altPrimes h j)) :
    truncateLayers (axisRead (alt_ge_two (h+2)) (axisEntry (j.castAdd 2) v)) =
    axisRead (alt_ge_two h) (axisEntry j v) := by
  funext k
  change axisRead _ _ (k.castAdd 2) = _
  by_cases eq : j = k
  · subst k
    exact (axisRead_entry (alt_ge_two (h+2)) (j.castAdd 2) v).trans (axisRead_entry (alt_ge_two h) j v).symm
  · have ne : j.castAdd 2 ≠ k.castAdd 2 := fun e => eq (Fin.ext (congrArg (Fin.val (n := h+2)) e))
    exact (axisRead_other (alt_ge_two (h+2)) _ _ ne v).trans (axisRead_other (alt_ge_two h) _ _ eq v).symm

private theorem liftLayerGate_eval (g : Gate (DAlt h) V) (x : V → LayeredDom (altPrimes (h+2))) :
    truncateLayers ((liftLayerGate g).eval x) = g.eval (truncateLayers ∘ x) := by
  cases g with
  | const c => exact truncate_pad c
  | wire => rfl
  | app j args =>
    cases j with
    | add => rfl
    | neg => rfl
    | proj i => exact truncate_axis i _
    | transfer i => exact truncate_axis (lowerIndex i) _

abbrev layerExtension (C : Circuit (DAlt h) U) : Circuit (DAlt (h+2)) U :=
  ⟨C.nodes,fun i => liftLayerGate (C.gates i)⟩

private theorem extension_eval (C : Circuit (DAlt h) U) (x : U → LayeredDom (altPrimes (h+2)))
    (i : Fin C.nodes) : truncateLayers (evalCircuit (layerExtension C) x i) =
      evalCircuit C (truncateLayers ∘ x) i := by
  rw [evalCircuit.eq_def (layerExtension C),evalCircuit.eq_def C]
  apply (liftLayerGate_eval (C.gates i) _).trans
  apply congrArg (C.gates i).eval
  funext v
  cases v with
  | inl => rfl
  | inr j => exact extension_eval C x ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
termination_by i.val
decreasing_by exact j.isLt

theorem extension_ref (C : Circuit (DAlt h) U) (x : U → LayeredDom (altPrimes (h+2)))
    (r : Ref C) : truncateLayers (refValue (layerExtension C) x r) = refValue C (truncateLayers ∘ x) r := by
  cases r with
  | inl => rfl
  | inr i => exact extension_eval C x i

private def eraseCoordinate (j : Fin h) (x : LayeredDom (altPrimes h)) (k : Fin h) :=
  x k + -(layerProject (alt_ge_two h) j x k)

private theorem erase_at (j k : Fin h) (x : LayeredDom (altPrimes h)) :
    eraseCoordinate j x k = if j = k then layerZero (alt_ge_two h) k else x k := by
  haveI : NeZero (altPrimes h k) := ⟨by have := alt_ge_two h k; omega⟩
  by_cases e : j = k
  · subst j
    simp only [eraseCoordinate,layerProject,axisRead_entry,← Fin.sub_eq_add_neg,Fin.sub_self,↓reduceIte]
    rfl
  · simp only [eraseCoordinate,layerProject,axisRead_other _ _ _ e,e,↓reduceIte]
    change x k + -(0 : Fin (altPrimes h k)) = x k
    have nz : -(0 : Fin (altPrimes h k)) = 0 := Fin.ext (by simp [Fin.val_neg'])
    rw [nz,Fin.add_zero]

private abbrev cut₀ (h : Nat) : Fin (h+2) := ⟨h,by omega⟩
private abbrev cut₁ (h : Nat) : Fin (h+2) := ⟨h+1,by omega⟩

private def maskLayers (h : Nat) : Circuit (DAlt (h+2)) Unit where
  nodes := 6
  gates i := match i with
    | ⟨0,_⟩ => .app (.proj (cut₀ h)) (fun _ => .inl ())
    | ⟨1,_⟩ => .app .neg (fun _ => .inr 0)
    | ⟨2,_⟩ => .app .add (Fin.cases (.inl ()) (fun _ => .inr 1))
    | ⟨3,_⟩ => .app (.proj (cut₁ h)) (fun _ => .inr 2)
    | ⟨4,_⟩ => .app .neg (fun _ => .inr 3)
    | ⟨5,_⟩ => .app .add (Fin.cases (.inr 2) (fun _ => .inr 4))

private theorem maskLayers_eval (x : Unit → LayeredDom (altPrimes (h+2))) :
    evalCircuit (maskLayers h) x (5 : Fin 6) = padLayers (truncateLayers (x ())) := by
  let val (i : Fin 6) := evalCircuit (maskLayers h) x i
  have g0 : val 0 = layerProject (alt_ge_two _) (cut₀ h) (x ()) := by
    rw [show val 0 = _ from evalCircuit.eq_def (maskLayers h) x (0 : Fin 6)]; rfl
  have g1 (j) : val 1 j = -(val 0 j) := by
    rw [show val 1 = _ from evalCircuit.eq_def (maskLayers h) x (1 : Fin 6)]; rfl
  have g2 : val 2 = eraseCoordinate (cut₀ h) (x ()) := by
    funext j
    have step : val 2 j = x () j + val 1 j := by
      rw [show val 2 = _ from evalCircuit.eq_def (maskLayers h) x (2 : Fin 6)]; rfl
    rw [step,g1,g0]; rfl
  have g3 : val 3 = layerProject (alt_ge_two _) (cut₁ h) (val 2) := by
    rw [show val 3 = _ from evalCircuit.eq_def (maskLayers h) x (3 : Fin 6)]; rfl
  have g4 (j) : val 4 j = -(val 3 j) := by
    rw [show val 4 = _ from evalCircuit.eq_def (maskLayers h) x (4 : Fin 6)]; rfl
  have value (j) : val 5 j = eraseCoordinate (cut₁ h) (eraseCoordinate (cut₀ h) (x ())) j := by
    have step : val 5 j = val 2 j + val 4 j := by
      rw [show val 5 = _ from evalCircuit.eq_def (maskLayers h) x (5 : Fin 6)]; rfl
    rw [step,g4,g3,g2]; rfl
  change val 5 = _
  funext j
  rw [value,erase_at,erase_at]
  by_cases small : j.val < h
  · have e₀ : cut₀ h ≠ j := fun e => by have := congrArg Fin.val e; change h = j.val at this; omega
    have e₁ : cut₁ h ≠ j := fun e => by have := congrArg Fin.val e; change h+1 = j.val at this; omega
    simp [e₀,e₁,padLayers,small,truncateLayers]
  · by_cases e : cut₁ h = j
    · simp [e,padLayers,small]
    · have eq : cut₀ h = j := Fin.ext (by
        have neq : h+1 ≠ j.val := fun v => e (Fin.ext v)
        have := j.isLt
        change h = j.val
        omega)
      simp [e,eq,padLayers,small]

def retractIdentity (C : Circuit (DAlt h) U) (t s : Ref C) : SingleIdentity (DAlt (h+2)) U :=
  let D := layerExtension C
  let M := maskLayers h
  let t' : Unit → Ref D := fun _ => t
  let E := D.splice M t'
  let s' : Unit → Ref E := fun _ => spliceLeft D M t' s
  ⟨E.splice M s', spliceLeft E M s' (spliceRight D M t' (.inr (5 : Fin 6))),
    spliceRight E M s' (.inr (5 : Fin 6))⟩

theorem layered_retraction_reduction (C : Circuit (DAlt h) U) (t s : Ref C) :
    CEQVSingle C t s ↔ CEQVSingle (retractIdentity C t s).circuit
      (retractIdentity C t s).lhs (retractIdentity C t s).rhs := by
  have maskRef (u : Unit → LayeredDom (altPrimes (h+2))) :
      refValue (maskLayers h) u (.inr (5 : Fin 6)) = padLayers (truncateLayers (u ())) := maskLayers_eval u
  have row (x) : refValue (retractIdentity C t s).circuit x (retractIdentity C t s).lhs =
        refValue (retractIdentity C t s).circuit x (retractIdentity C t s).rhs ↔
        refValue C (truncateLayers ∘ x) t = refValue C (truncateLayers ∘ x) s := by
    simp only [retractIdentity,spliceLeft_value,spliceRight_value,maskRef,
      Function.comp_apply,extension_ref]
    exact ⟨fun e => by simpa only [truncate_pad] using congrArg truncateLayers e,congrArg padLayers⟩
  constructor
  · intro h x p hp
    obtain rfl := List.mem_singleton.mp hp
    exact (row x).mpr (h _ (t,s) (by simp))
  · intro h x p hp
    obtain rfl := List.mem_singleton.mp hp
    have e := (row (padLayers ∘ x)).mp (h _ ((retractIdentity C t s).lhs,(retractIdentity C t s).rhs) (by simp))
    exact (show truncateLayers ∘ (padLayers ∘ x) = x from funext fun i => truncate_pad (x i)) ▸ e

theorem layered_retraction_size (C : Circuit (DAlt h) U) (t s : Ref C) :
    (retractIdentity C t s).circuit.nodes = C.nodes + 12 := rfl

end QCSPCircuit
