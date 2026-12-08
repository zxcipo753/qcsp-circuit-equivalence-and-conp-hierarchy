import QCSPCircuit.Encoding

namespace QCSPCircuit.Encoding

open Complexity

private def certCode (m k : Nat) := table m fun _ => finite k

private theorem certLength (m k : Nat) (x : Fin m → Fin k) :
    ((certCode m k).put x).length ≤ k*m := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    change ((nat.put (x 0).val) ++ (certCode m k).put (fun i => x i.succ)).length ≤ k*(m+1)
    simp only [nat,List.length_append,List.length_replicate,List.length_singleton,Nat.mul_succ]
    have := ih (fun i => x i.succ)
    have := (x 0).isLt
    omega

/-- Every malformed instance is rejected by the decision language, so an empty
certificate suffices in that case. The other branch checks the supplied row. -/
def losingVerifier (A : FinAlg (Fin k)) [DecidableEq (W A).Symbol] (hk : 2 ≤ k)
    (w cert : Word) : Bool :=
  match decode (sentence (W A)) w with
  | none => true
  | some φ => match decode (certCode (prefixWidth φ.blocks+1) k) cert with
    | none => false
    | some x => !(checkRow (prefixToCircuits hk φ) x)

theorem word_losing_certificate (A : FinAlg (Fin k)) [DecidableEq (W A).Symbol]
    (hk : 2 ≤ k) (w : Word) : game (W A) w = false ↔
    ∃ cert : Word, cert.length ≤ 1+k*w.length ∧ losingVerifier A hk w cert = true := by
  classical
  cases dec : decode (sentence (W A)) w with
  | none => exact ⟨fun _ => ⟨[],by simp,by simp [losingVerifier,dec]⟩,fun _ => by simp [game,language,dec]⟩
  | some φ =>
    have rowSize : prefixWidth φ.blocks+1 ≤ w.length := by
      have bound := sentence_input_bits (W A) φ
      rw [encode_of_decode _ _ dec] at bound
      unfold gameSize at bound; omega
    simp only [game,language,dec,decide_eq_false_iff_not,wildcard_losing_certificate hk φ]
    constructor
    · rintro ⟨x,fail⟩
      let c := certCode (prefixWidth φ.blocks+1) k
      refine ⟨encode c x,?_,?_⟩
      · have lim := Nat.le_trans (certLength _ _ x) (Nat.mul_le_mul_left k rowSize)
        change ((certCode _ k).put x).length+1 ≤ _; omega
      · simp [losingVerifier,dec,c,decode_encode,fail]
    · rintro ⟨cert,_,yes⟩
      unfold losingVerifier at yes
      rw [dec] at yes
      cases row : decode (certCode (prefixWidth φ.blocks+1) k) cert with
      | none => simp [row] at yes
      | some x => exact ⟨x,by simpa [row] using yes⟩

/-- Two words on one input tape. Each bit of the first string has a cons marker,
then a terminator delimits the second string. -/
def pairWords (x y : Word) : Word := (list bit).put x ++ y

def pairedVerifier (V : Word → Word → Bool) (w : Word) : Bool :=
  match (list bit).get w with | some (x,y) => V x y | none => false

private theorem pair_exact (V : Word → Word → Bool) (x y : Word) :
    pairedVerifier V (pairWords x y) = V x y := by simp [pairedVerifier,pairWords,(list bit).prefix_exact]

def InCoNP (L : Language) : Prop := ∃ V : Language, ∃ degree : Nat, InP V ∧ ∀ w,
  L w = false ↔ ∃ y, y.length ≤ (1+w.length)^degree+degree ∧ V (pairWords w y) = true

theorem wildcard_coNP_of_verifier_time (A : FinAlg (Fin k)) [DecidableEq (W A).Symbol]
    (hk : 2 ≤ k) (cost : InP (pairedVerifier (losingVerifier A hk))) : InCoNP (game (W A)) := by
  refine ⟨pairedVerifier (losingVerifier A hk),k+1,cost,fun w => ?_⟩
  have bigger : 1+k*w.length ≤ (1+w.length)^(k+1)+(k+1) := by
    have growth : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
    cases w with
    | nil => simp
    | cons a t =>
      have base : 2^k ≤ (1+(a::t).length)^k := Nat.pow_le_pow_left (by simp; omega) _
      have prod := Nat.mul_le_mul (Nat.le_trans growth base) (show (a::t).length ≤ 1+(a::t).length by omega)
      rw [Nat.pow_succ]; omega
  constructor
  · intro no
    obtain ⟨y,hy,ok⟩ := (word_losing_certificate A hk w).mp no
    exact ⟨y,Nat.le_trans hy bigger,(pair_exact ..).trans ok⟩
  · rintro ⟨y,_,ok⟩
    have accepts : losingVerifier A hk w y = true := (pair_exact ..).symm.trans ok
    classical
    cases dec : decode (sentence (W A)) w with
    | none => simp [game,language,dec]
    | some φ =>
      simp only [game,language,dec,decide_eq_false_iff_not,wildcard_losing_certificate hk φ]
      unfold losingVerifier at accepts
      rw [dec] at accepts
      cases row : decode (certCode (prefixWidth φ.blocks+1) k) y with
      | none => simp [row] at accepts
      | some x => exact ⟨x,by simpa [row] using accepts⟩

/-- Machine implementation obligation for a specific word transducer. The one
query must contain exactly its output, independently of the oracle's answers. -/
def PolynomialQuery (f : Word → Word) : Prop := ∃ code : List Instruction, ∃ d : Nat,
  ∀ w oracle, ∃ time, Trace code oracle (.start w) (oracle (f w)) time [f w] ∧ time ≤ 2^(d*bits w)

theorem query_many_one (hf : PolynomialQuery f) (exactWord : ∀ w, L w = K (f w)) : PolyManyOne L K := by
  obtain ⟨code,d,run⟩ := hf
  exact ⟨code,d,fun w => ⟨f w,exactWord w,run w⟩⟩

def sixRowsOnWord (c : Nat) (w : Word) : Nat :=
  match decode (sentence B₃) w with
  | none => 1
  | some φ =>
    let m := prefixWidth φ.blocks+1
    let I := prefixToCircuits (A := SixAlg) (by decide) φ
    (sparseRows m ((altAxisBijection 3).forward none) (List.finRange 5) (sixSearchBudget c m I.circuit.nodes)).length

theorem all_words_candidate_bound (c : Nat) (w : Word) : sixRowsOnWord c w ≤ 2^(196*c*(bits w)^3) := by
  cases d : decode (sentence B₃) w with
  | none => simp only [sixRowsOnWord,d]; exact Nat.two_pow_pos _
  | some φ =>
    simp only [sixRowsOnWord,d]
    have b := six_word_candidate_bound c φ
    dsimp only at b
    rwa [encode_of_decode _ _ d] at b

/-- Polynomial overhead per search row, including parsing and constructing the DAG. -/
def SixSearchOverhead (c : Nat) : Prop := ∃ p : Program, ∃ d : Nat, ∀ w, ∃ time,
  Run p w (sixWordSearch c w) time ∧ time ≤ 2^(d*bits w)*sixRowsOnWord c w

theorem six_time_of_search_overhead (sesh : SESH_SparseWitness (alt_ge_two 3) 2 c)
    (cost : SixSearchOverhead c) : QuasiTime sixLanguage 3 := by
  obtain ⟨p,d,run⟩ := cost
  refine ⟨d+196*c,p,fun w => ?_⟩
  obtain ⟨t,tr,ht⟩ := run w
  refine ⟨t,six_word_search_exact sesh w ▸ tr,Nat.le_trans ht ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (all_words_candidate_bound c w))
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have up : bits w ≤ (bits w)^3 := by
    have := Nat.pow_le_pow_right (show 1 ≤ bits w by simp [bits]) (by decide : 1 ≤ 3)
    simpa using this
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ up) _

theorem six_element_intermediate_of_cost_bounds
    (sesh : SESH_SparseWitness (alt_ge_two 3) 2 c) (ethSAT : SparseETH)
    (ikk : NoSubLogTime d232Language 2) (lowerCompiler : PolynomialQuery circuitWordToSix)
    (search : SixSearchOverhead c) (verify : InP (pairedVerifier (losingVerifier SixAlg (by decide)))) :
    InCoNP sixLanguage ∧ QuasiTime sixLanguage 3 ∧ ¬InP sixLanguage ∧
    (¬PolyTuring ThreeSAT sixLanguage ∧ ¬PolyManyOne ThreeSAT sixLanguage) ∧
    (¬PolyTuring (fun w => !(ThreeSAT w)) sixLanguage ∧ ¬PolyManyOne (fun w => !(ThreeSAT w)) sixLanguage) := by
  have fast := six_time_of_search_overhead sesh search
  have lower := many_one_is_turing (query_many_one lowerCompiler six_word_reduction_exact)
  exact ⟨wildcard_coNP_of_verifier_time SixAlg (by decide) verify,fast,
    ikk_lower_excludes_polynomial_target ikk lower,sparseETH_no_SAT_or_coSAT_reduction ethSAT _ fast⟩

private instance (h : Nat) : DecidableEq (W (transportAlg (layerBijection h _) (DAlt h))).Symbol := layerSymbolEq h

theorem layer_degrees_of_cost_bounds (h : Nat) (hpos : 0 < h)
    (ikkUpper : QuasiTime (layerCircuitLanguage h) h)
    (ikkLower : NoSubLogTime (layerCircuitLanguage (h+2)) (h+1))
    (forward : PolynomialQuery (nextLayerWord h (by omega)))
    (compress : PolynomialQuery (gameWordToEquation h (by omega)))
    (expand : PolynomialQuery (equationWordToGame (h+2)))
    (verify : InP (pairedVerifier (losingVerifier (transportAlg (layerBijection h _) (DAlt h)) (altCard_two h hpos)))) :
    InCoNP (layerLanguage h) ∧ PolyManyOne (layerLanguage h) (layerLanguage (h+2)) ∧
    ¬PolyTuring (layerLanguage (h+2)) (layerLanguage h) := by
  have up := query_many_one forward (layer_word_reduction_exact hpos)
  have back := query_many_one compress (game_word_to_layer_equation hpos)
  have embed := query_many_one expand (layer_equation_word_to_game (show 0 < h+2 by omega))
  exact ⟨wildcard_coNP_of_verifier_time _ (altCard_two h hpos) verify,up,
    ikk_degree_separation hpos ikkLower (many_one_is_turing embed)
      (poly_turing_preserves_quasitime hpos (many_one_is_turing back) ikkUpper)⟩

end QCSPCircuit.Encoding
