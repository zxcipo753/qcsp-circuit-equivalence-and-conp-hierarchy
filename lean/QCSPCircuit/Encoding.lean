import QCSPCircuit.LayerEquivalence
import QCSPCircuit.SparseSAT

namespace QCSPCircuit.Encoding

open Complexity

/-- Self-delimiting binary syntax. A parser returns the unused suffix. -/
structure Codec (X : Type) where
  put : X → Word
  get : Word → Option (X × Word)
  prefix_exact : ∀ x tail, get (put x ++ tail) = some (x,tail)

def convert (c : Codec X) (f : X → Y) (g : Y → X) (inv : ∀ y, f (g y) = y) : Codec Y where
  put y := c.put (g y)
  get w := (c.get w).map (fun (x,t) => (f x,t))
  prefix_exact y tail := by simp [c.prefix_exact,inv]

def bit : Codec Bool where
  put b := [b]
  get | [] => none | b::w => some (b,w)
  prefix_exact _ _ := rfl

private def readNat : Word → Option (Nat × Word)
  | [] => none
  | false::w => some (0,w)
  | true::w => (readNat w).map (fun (n,t) => (n+1,t))

def nat : Codec Nat where
  put n := List.replicate n true ++ [false]
  get := readNat
  prefix_exact n w := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,readNat,List.append_assoc] at ih ⊢; rw [ih]

def finite (n : Nat) : Codec (Fin n) where
  put x := nat.put x.val
  get w := do
    let (x,t) ← nat.get w
    if hx : x < n then return (⟨x,hx⟩,t) else none
  prefix_exact x t := by simp [nat.prefix_exact,x.isLt]

def enumerated [DecidableEq X] (xs : List X) (all : ∀ x, x ∈ xs) : Codec X :=
  convert (finite xs.length) (fun i => xs[i]) (fun x => ⟨xs.idxOf x,List.idxOf_lt_length_iff.mpr (all x)⟩)
    (fun x => List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all x)))

def dependent {X : Type} {Y : X → Type} (c : Codec X) (d : (x : X) → Codec (Y x)) : Codec ((x : X) × Y x) where
  put | ⟨x,y⟩ => c.put x ++ (d x).put y
  get w := do
    let (x,t) ← c.get w
    let (y,t) ← (d x).get t
    return (⟨x,y⟩,t)
  prefix_exact := by rintro ⟨x,y⟩ w; simp [List.append_assoc,c.prefix_exact,(d x).prefix_exact]

def pair (c : Codec X) (d : Codec Y) : Codec (X × Y) :=
  convert (dependent c (fun _ => d)) (fun ⟨x,y⟩ => (x,y)) (fun (x,y) => ⟨x,y⟩) (fun _ => rfl)

def either (c : Codec X) (d : Codec Y) : Codec (X ⊕ Y) where
  put | .inl x => false::c.put x | .inr y => true::d.put y
  get | [] => none
      | false::w => (c.get w).map (fun (x,t) => (Sum.inl x,t))
      | true::w => (d.get w).map (fun (y,t) => (Sum.inr y,t))
  prefix_exact x w := by cases x <;> simp [c.prefix_exact,d.prefix_exact]

private def listPut (c : Codec X) : List X → Word
  | [] => [false]
  | x::xs => true::(c.put x ++ listPut c xs)

private def listGet (c : Codec X) : Nat → Word → Option (List X × Word)
  | _,false::w => some ([],w)
  | fuel+1,true::w => do
    let (x,t) ← c.get w
    let (xs,t) ← listGet c fuel t
    return (x::xs,t)
  | _,_ => none

def list (c : Codec X) : Codec (List X) where
  put := listPut c
  get w := listGet c w.length w
  prefix_exact xs t := by
    have parse (ys : List X) (fuel : Nat) (h : ys.length ≤ fuel) :
        listGet c fuel (listPut c ys ++ t) = some (ys,t) := by
      induction ys generalizing fuel with
      | nil => cases fuel <;> rfl
      | cons x ys ih =>
        cases fuel with
        | zero => simp at h
        | succ n => simp [listPut,listGet,List.append_assoc,c.prefix_exact,ih n (Nat.le_of_succ_le_succ h)]
    apply parse
    induction xs with
    | nil => simp
    | cons x xs ih => simp [listPut,List.length_append] at ih ⊢; omega

private def funZero (Y : Fin 0 → Type) : Codec ((i : Fin 0) → Y i) where
  put _ := []
  get w := some (fun i => i.elim0,w)
  prefix_exact x _ := by have h : (fun i : Fin 0 => (i.elim0 : Y i)) = x := funext (fun i => i.elim0); simp [h]

def table : (n : Nat) → {Y : Fin n → Type} → ((i : Fin n) → Codec (Y i)) → Codec ((i : Fin n) → Y i)
  | 0,Y,_ => funZero Y
  | n+1,_,c => convert (pair (c 0) (table n (fun i => c i.succ)))
    (fun (x,f) => Fin.cases x f) (fun f => (f 0,fun i => f i.succ))
    (fun f => funext (fun i => Fin.cases (motive := fun i => Fin.cases (f 0) (fun j => f j.succ) i = f i)
      rfl (fun _ => rfl) i))

private def empty : Codec Empty where
  put x := nomatch x
  get _ := none
  prefix_exact x := nomatch x

private def positions : (bs : List Block) → Codec (Positions bs)
  | [] => empty
  | b::bs => either (finite b.width) (positions bs)

private def block : Codec Block :=
  convert (pair bit nat) (fun (b,n) => ⟨if b then .all else .ex,n⟩)
    (fun b => (b.quant == .all,b.width)) (by rintro ⟨q,n⟩; cases q <;> rfl)

private def symbol (B : RelTemplate D) [DecidableEq B.Symbol] := enumerated B.symbols B.complete

private def atom (B : RelTemplate D) [DecidableEq B.Symbol] (v : Codec V) : Codec (Atom B V) :=
  convert (either (pair v v) (dependent (symbol B) (fun j => table (B.arity j) (fun _ => v))))
    (fun | .inl (x,y) => .eq x y | .inr ⟨j,f⟩ => .rel j f)
    (fun | .eq x y => .inl (x,y) | .rel j f => .inr ⟨j,f⟩) (by intro a; cases a <;> rfl)

def sentence (B : RelTemplate D) [DecidableEq B.Symbol] : Codec (Sentence B) :=
  convert (dependent (list block) (fun bs => list (atom B (positions bs))))
    (fun ⟨bs,atoms⟩ => ⟨bs,atoms⟩) (fun φ => ⟨φ.blocks,φ.matrix⟩) (fun _ => rfl)

private def gate (A : FinAlg K) [DecidableEq A.Sym] (k : Codec K) (x : Codec X) : Codec (Gate A X) :=
  convert (either (either k x) (dependent (enumerated A.ops A.complete) (fun j => table (A.arity j) (fun _ => x))))
    (fun | .inl (.inl v) => .const v | .inl (.inr i) => .wire i | .inr ⟨j,f⟩ => .app j f)
    (fun | .const v => .inl (.inl v) | .wire i => .inl (.inr i) | .app j f => .inr ⟨j,f⟩)
    (by intro g; cases g <;> rfl)

def circuit (A : FinAlg K) [DecidableEq A.Sym] (k : Codec K) (u : Codec U) : Codec (Circuit A U) :=
  convert (dependent nat (fun n => table n (fun i => gate A k (either u (finite i.val)))))
    (fun ⟨n,gs⟩ => ⟨n,gs⟩) (fun C => ⟨C.nodes,C.gates⟩) (fun _ => rfl)

def identities (A : FinAlg K) [DecidableEq A.Sym] (k : Codec K) :
    Codec ((m : Nat) × IdentityList A (Fin m)) :=
  dependent nat fun m => convert (dependent (circuit A k (finite m)) (fun C =>
      let ref := either (finite m) (finite C.nodes)
      list (pair ref ref))) (fun ⟨C,L⟩ => ⟨C,L⟩) (fun I => ⟨I.circuit,I.pairs⟩) (fun _ => rfl)

def encode (c : Codec X) (x : X) : Word := true::c.put x

def decode (c : Codec X) : Word → Option X
  | true::w => match c.get w with | some (x,[]) => if c.put x = w then some x else none | _ => none
  | _ => none

theorem decode_encode (c : Codec X) (x : X) : decode c (encode c x) = some x := by
  have e := c.prefix_exact x []
  simp only [List.append_nil] at e
  simp [decode,encode,e]

theorem encode_of_decode (c : Codec X) (w : Word) (hx : decode c w = some x) : encode c x = w := by
  cases w with
  | nil => contradiction
  | cons b w =>
    cases b with
    | false => contradiction
    | true =>
      cases eq : c.get w with
      | none => simp [decode,eq] at hx
      | some r =>
        obtain ⟨y,t⟩ := r
        cases t with
        | cons b t => simp [decode,eq] at hx
        | nil =>
          by_cases hy : c.put y = w
          · have same : y = x := by simpa [decode,eq,hy] using hx
            simp only [encode,← same,hy]
          · simp [decode,eq,hy] at hx

noncomputable def language (c : Codec X) (test : X → Prop) : Language := by
  classical
  exact fun w => match decode c w with | none => false | some x => decide (test x)

theorem encoded_language_exact (c : Codec X) (test : X → Prop) (x : X) :
    language c test (encode c x) = true ↔ test x := by classical simp [language,decode_encode]

def translate (a : Codec X) (b : Codec Y) (f : X → Y) (w : Word) : Word :=
  match decode a w with | some x => encode b (f x) | none => []

theorem translate_language (a : Codec X) (b : Codec Y) (f : X → Y) (P : X → Prop) (Q : Y → Prop)
    (correct : ∀ x, P x ↔ Q (f x)) (w : Word) : language a P w = language b Q (translate a b f w) := by
  classical
  cases hx : decode a w with
  | none => simp only [language,translate,hx]; rfl
  | some x => simp [language,translate,hx,decode_encode,correct x]

noncomputable def game (B : RelTemplate D) [DecidableEq B.Symbol] : Language := language (sentence B) QCSPHolds

private def single (A : FinAlg K) [DecidableEq A.Sym] (k : Codec K) : Codec (Equation A) :=
  convert (dependent nat (fun n => dependent (circuit A k (finite n)) (fun C =>
    let ref := either (finite n) (finite C.nodes)
    pair ref ref))) (fun ⟨_,C,t,s⟩ => ⟨_,C,t,s⟩) (fun q => ⟨q.inputs,q.circuit,q.lhs,q.rhs⟩) (fun _ => rfl)

private instance (h : Nat) : DecidableEq (DAlt h).Sym := inferInstanceAs (DecidableEq (LayerOp h))
private instance : DecidableEq D232.Sym := inferInstanceAs (DecidableEq ((DAlt 3).Sym))
instance sixSymbolEq : DecidableEq B₃.Symbol := inferInstanceAs (DecidableEq (AxisOp 3 ⊕ Option (Fin 5)))
instance layerSymbolEq (h : Nat) : DecidableEq (layerTemplate h).Symbol :=
  inferInstanceAs (DecidableEq (LayerOp h ⊕ Option (Fin (layerCard h (altPrimes h)))))

def layerEquationCode (h : Nat) := single (DAlt h) (table h fun j => finite (altPrimes h j))

abbrev d232Equation := layerEquationCode 3

noncomputable def d232Language : Language := language d232Equation (fun q => CEQVSingle q.circuit q.lhs q.rhs)
noncomputable def sixLanguage : Language := game B₃
noncomputable def layerLanguage (h : Nat) : Language := game (layerTemplate h)

def circuitWordToSix : Word → Word :=
  translate d232Equation (sentence B₃) (fun q => sixElementInstance q.circuit q.lhs q.rhs)

theorem six_word_reduction_exact (w : Word) : d232Language w = sixLanguage (circuitWordToSix w) :=
  translate_language d232Equation (sentence B₃) _ _ QCSPHolds (fun q => six_element_lower_iff q.circuit q.lhs q.rhs) w

noncomputable def layerCircuitLanguage (h : Nat) : Language :=
  language (layerEquationCode h) (fun q => CEQVSingle q.circuit q.lhs q.rhs)

def gameWordToEquation (h : Nat) (pos : 0 < h) : Word → Word :=
  translate (sentence (layerTemplate h)) (layerEquationCode h) (layerGameEquation pos)

def equationWordToGame (h : Nat) : Word → Word :=
  translate (layerEquationCode h) (sentence (layerTemplate h)) layerEquationGame

theorem game_word_to_layer_equation (pos : 0 < h) (w : Word) :
    layerLanguage h w = layerCircuitLanguage h (gameWordToEquation h pos w) :=
  translate_language (sentence (layerTemplate h)) (layerEquationCode h) _ _ _ (layer_game_single_equation pos) w

theorem layer_equation_word_to_game (pos : 0 < h) (w : Word) :
    layerCircuitLanguage h w = layerLanguage h (equationWordToGame h w) :=
  translate_language (layerEquationCode h) (sentence (layerTemplate h)) _ _ _ (layer_equation_game pos) w

def nextLayerWord (h : Nat) (pos : 0 < h) : Word → Word :=
  translate (sentence (layerTemplate h)) (sentence (layerTemplate (h+2))) (liftLayerGame pos)

theorem layer_word_reduction_exact (pos : 0 < h) (w : Word) :
    layerLanguage h w = layerLanguage (h+2) (nextLayerWord h pos w) :=
  translate_language (sentence (layerTemplate h)) (sentence (layerTemplate (h+2))) _ _ _ (layer_game_reduction_iff pos) w

def sixWordSearch (c : Nat) (w : Word) : Bool :=
  match decode (sentence B₃) w with
  | none => false
  | some φ => searchSixList c (prefixToCircuits (A := SixAlg) (by decide) φ)

theorem six_word_search_exact (sesh : SESH_SparseWitness (alt_ge_two 3) 2 c) (w : Word) :
    sixLanguage w = sixWordSearch c w := by
  classical
  unfold sixLanguage game language sixWordSearch
  cases dec : decode (sentence B₃) w with
  | none => rfl
  | some φ => apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact six_sparse_search_iff c sesh φ

private theorem blocks_bits (bs : List Block) :
    (listPut block bs).length = 1+3*bs.length+prefixWidth bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have len : (block.put b).length = b.width+2 := by
      change ([(b.quant == .all)] ++ (List.replicate b.width true ++ [false])).length = _
      simp
    simp only [listPut,List.length_cons,List.length_append,prefixWidth,ih,len]
    omega

private theorem list_cells (c : Codec X) (xs : List X) : xs.length+1 ≤ (listPut c xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [listPut,List.length_cons,List.length_append]; omega

theorem sentence_input_bits (B : RelTemplate D) [DecidableEq B.Symbol] (φ : Sentence B) :
    gameSize φ ≤ (encode (sentence B) φ).length := by
  have blockSize := blocks_bits φ.blocks
  have atomSize := list_cells (atom B (positions φ.blocks)) φ.matrix
  change 2+prefixWidth φ.blocks+φ.blocks.length+φ.matrix.length ≤
    (true::(listPut block φ.blocks ++ listPut (atom B (positions φ.blocks)) φ.matrix)).length
  simp only [List.length_cons,List.length_append]
  omega

theorem six_word_candidate_bound (c : Nat) (φ : Sentence B₃) :
    let m := prefixWidth φ.blocks+1
    let I := prefixToCircuits (A := SixAlg) (by decide) φ
    (sparseRows m ((altAxisBijection 3).forward none) (List.finRange 5) (sixSearchBudget c m I.circuit.nodes)).length ≤
      2^(196*c*(bits (encode (sentence B₃) φ))^3) := by
  apply Nat.le_trans (six_sparse_search_count c φ)
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_left
  apply (Nat.le_log2 (by omega)).mpr
  have size := sentence_input_bits B₃ φ
  have pos : gameSize φ ≠ 0 := by simp [gameSize]
  exact Nat.le_trans (Nat.log2_self_le pos) (by omega)

end QCSPCircuit.Encoding
