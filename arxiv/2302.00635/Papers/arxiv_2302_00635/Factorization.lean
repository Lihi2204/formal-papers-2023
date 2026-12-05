module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergejs Kozlovičs, "Shared SAT Solvers and
   SAT Memory in Distributed Business Applications", arXiv:2302.00635,
   https://arxiv.org/abs/2302.00635, DOI: https://doi.org/10.1007/978-3-031-09850-5_14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_2302_00635.WordArithmetic

/-!
# Integer Factorization to SAT via Karatsuba Multiplication and Unique Prime Solutions

Formalization of Section 5 (Usage Example: transforming the integer factorization problem into a
CNF SAT instance in `SatCnf`) of Sergejs Kozlovičs, *Shared SAT Solvers and SAT Memory in
Distributed Business Applications* (`arXiv:2302.00635`, `main.tex:225-298`).

## Main definitions

* `Papers.arxiv_2302_00635.factorUWord`, `factorVWord`: the two `2^k`-bit factor literal words
  allocated as the initial `2^(k+1)` free variables of `SatCnf` (`main.tex:253`).
* `Papers.arxiv_2302_00635.decodeFactorU`, `decodeFactorV`, `encodeFactors`: decoding/encoding
  between Boolean assignments on the initial `2^(k+1)` variables and natural-number factors.
* `Papers.arxiv_2302_00635.productBitClauses`, `nonUnitClause`, `nonNegClause`: CNF clauses
  fixing the `2^(k+1)` product bits (`main.tex:287`), excluding unit/zero factors (`main.tex:289`),
  and excluding negative two's-complement factors (`main.tex:291`).
* `Papers.arxiv_2302_00635.factorizationSat`: full integer-factorization SAT generator combining
  Karatsuba `emitProductWith`, product-bit clauses, non-unit and non-negative clauses, and the
  symmetry-breaking constraint `u - v ≥ 0` (`main.tex:227-294`).

## Main results

* `factorizationSat_wellFormed`: every literal in every generated clause lies within `numVars`.
* `factorizationSat_numVars_le`, `factorizationSat_clauses_le`: `O(3^k)` (`O(l ^ log₂ 3)`) upper
  bounds on generated variables and clauses (`main.tex:236`).
* `factorizationSat_satisfiable_iff`: `(factorizationSat k N).clauses` is satisfiable iff `N` has
  a nontrivial ordered factorization `N = u * v` with `2 ≤ v ≤ u < 2 ^ (2 ^ k - 1)`.
* `factorizationSat_unique_of_primes`, `factorizationSat_modelCount_eq_one_of_primes`: when
  `N = p * q` is a product of two primes fitting in `2^k`-bit signed two's complement
  (`q ≤ p < 2 ^ (2 ^ k - 1)`), the generated SAT instance has a unique satisfying assignment
  (`modelCount = 1`) whose initial `2^(k+1)` bits decode to `(p, q)` (`main.tex:227, 233, 293`).
* `factorizationSat_witness_15`: concrete non-degenerate witness for `k = 2` (`l = 4`),
  `N = 15 = 5 * 3`.
-/

public section

namespace Papers.arxiv_2302_00635

open Cslib.Logic.PL

private theorem pow2_succ_eq (k : ℕ) : pow2 (k + 1) = pow2 k + pow2 k := by
  simp only [pow2_eq, pow_succ]
  omega

/-! ### Initial Factor Words and Assignment Encoding (`main.tex:233, 253`) -/

/-- Literal word for factor `u`: the first `l = 2^k` free variables `0, ..., l - 1`
(corresponding to 1-based DIMACS variables `x₁, ..., x_l`, `main.tex:253`). -/
def factorUWord (k : ℕ) : LitWord (pow2 k) :=
  fun i => (i.val, true)

/-- Literal word for factor `v`: the second `l = 2^k` free variables `l, ..., 2l - 1`
(corresponding to 1-based DIMACS variables `x_{l+1}, ..., x_{2l}`, `main.tex:253`). -/
def factorVWord (k : ℕ) : LitWord (pow2 k) :=
  fun i => (pow2 k + i.val, true)

/-- `factorUWord k` is well-formed in `SatCnf.init (pow2 (k + 1))`. -/
theorem wellFormed_factorUWord (k : ℕ) :
    (factorUWord k).WellFormed (pow2 (k + 1)) :=
  LitWord.WellFormed.mk fun i => by
    rw [pow2_succ_eq]
    have hi := i.isLt
    dsimp only [factorUWord]
    omega

/-- `factorVWord k` is well-formed in `SatCnf.init (pow2 (k + 1))`. -/
theorem wellFormed_factorVWord (k : ℕ) :
    (factorVWord k).WellFormed (pow2 (k + 1)) :=
  LitWord.WellFormed.mk fun i => by
    rw [pow2_succ_eq]
    have hi := i.isLt
    dsimp only [factorVWord]
    omega

/-- Decode the natural number represented by factor `u` from a SAT assignment (`main.tex:233`). -/
def decodeFactorU (k : ℕ) (σ : ℕ → Bool) : ℕ :=
  ((factorUWord k).evalBitVec σ).toNat

/-- Decode the natural number represented by factor `v` from a SAT assignment (`main.tex:233`). -/
def decodeFactorV (k : ℕ) (σ : ℕ → Bool) : ℕ :=
  ((factorVWord k).evalBitVec σ).toNat

/-- Construct a Boolean assignment whose initial `2^(k+1)` bits encode natural numbers `(u, v)`. -/
def encodeFactors (k : ℕ) (u v : ℕ) : ℕ → Bool :=
  fun j =>
    if j < pow2 k then u.testBit j
    else if j < pow2 (k + 1) then v.testBit (j - pow2 k)
    else false

/-- `encodeFactors k u v` decodes back to `u` when `u < 2 ^ (pow2 k)`. -/
theorem decodeFactorU_encodeFactors {k u v : ℕ} (hu : u < 2 ^ pow2 k) :
    decodeFactorU k (encodeFactors k u v) = u := by
  have hbv : (factorUWord k).evalBitVec (encodeFactors k u v) = BitVec.ofNat (pow2 k) u := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [LitWord.getLsbD_evalBitVec _ (factorUWord k) ⟨i, hi⟩, BitVec.getLsbD_ofNat,
      decide_eq_true hi, Bool.true_and]
    simp only [factorUWord, Literal.eval_mk, encodeFactors, hi, ↓reduceIte, beq_true]
  rw [decodeFactorU, hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]

/-- `encodeFactors k u v` decodes back to `v` when `v < 2 ^ (pow2 k)`. -/
theorem decodeFactorV_encodeFactors {k u v : ℕ} (hv : v < 2 ^ pow2 k) :
    decodeFactorV k (encodeFactors k u v) = v := by
  have hbv : (factorVWord k).evalBitVec (encodeFactors k u v) = BitVec.ofNat (pow2 k) v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [LitWord.getLsbD_evalBitVec _ (factorVWord k) ⟨i, hi⟩, BitVec.getLsbD_ofNat,
      decide_eq_true hi, Bool.true_and]
    have hnot : ¬ (pow2 k + i < pow2 k) := by omega
    have hlt : pow2 k + i < pow2 (k + 1) := by rw [pow2_succ_eq]; omega
    simp only [factorVWord, Literal.eval_mk, encodeFactors, hnot, hlt, ↓reduceIte,
      Nat.add_sub_cancel_left, beq_true]
  rw [decodeFactorV, hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-- Two assignments that decode to the same `(u, v)` agree on all `2^(k+1)` initial variables. -/
theorem agree_input_vars_of_decode_eq {k : ℕ} {σ τ : ℕ → Bool}
    (hu : decodeFactorU k σ = decodeFactorU k τ)
    (hv : decodeFactorV k σ = decodeFactorV k τ) :
    ∀ j < pow2 (k + 1), σ j = τ j := by
  have hbvU : (factorUWord k).evalBitVec σ = (factorUWord k).evalBitVec τ :=
    BitVec.eq_of_toNat_eq hu
  have hbvV : (factorVWord k).evalBitVec σ = (factorVWord k).evalBitVec τ :=
    BitVec.eq_of_toNat_eq hv
  intro j hj
  by_cases hju : j < pow2 k
  · have hbit := congrArg (fun bv : BitVec (pow2 k) => bv.getLsbD j) hbvU
    rw [LitWord.getLsbD_evalBitVec σ (factorUWord k) ⟨j, hju⟩,
      LitWord.getLsbD_evalBitVec τ (factorUWord k) ⟨j, hju⟩] at hbit
    simpa only [factorUWord, Literal.eval_mk, beq_true] using hbit
  · have hjv : j - pow2 k < pow2 k := by rw [pow2_succ_eq] at hj; omega
    have hbit := congrArg (fun bv : BitVec (pow2 k) => bv.getLsbD (j - pow2 k)) hbvV
    rw [LitWord.getLsbD_evalBitVec σ (factorVWord k) ⟨j - pow2 k, hjv⟩,
      LitWord.getLsbD_evalBitVec τ (factorVWord k) ⟨j - pow2 k, hjv⟩] at hbit
    have hadd : pow2 k + (j - pow2 k) = j := by omega
    simp only [factorVWord, Literal.eval_mk, beq_true, hadd] at hbit
    exact hbit

/-! ### Constraint Clauses (`main.tex:287-293`) -/

/-- Single-literal clauses fixing each bit `i` of `pWord` to the `i`-th bit of `N`
(`main.tex:287`). -/
def productBitClauses {m : ℕ} (pWord : LitWord m) (N : ℕ) : CNF ℕ :=
  (List.finRange m).map fun i =>
    [if N.testBit i.val then pWord i else (pWord i).negate]

/-- `productBitClauses` has exactly `m` unit clauses. -/
@[simp]
theorem length_productBitClauses {m : ℕ} (pWord : LitWord m) (N : ℕ) :
    (productBitClauses pWord N).length = m := by
  simp [productBitClauses]

/-- Every literal in `productBitClauses pWord N` lies below `n` when `pWord.WellFormed n`. -/
theorem wellFormed_productBitClauses {m n : ℕ} {pWord : LitWord m} (hp : pWord.WellFormed n)
    (N : ℕ) :
    ∀ c ∈ productBitClauses pWord N, ∀ l ∈ c, l.1 < n := by
  intro c hc l hl
  simp only [productBitClauses, List.mem_map, List.mem_finRange, true_and] at hc
  rcases hc with ⟨i, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  split
  · exact hp.lit_lt i
  · simpa [Std.Sat.Literal.negate] using hp.lit_lt i

/-- `productBitClauses pWord N` holds under `σ` iff `pWord.evalBitVec σ = BitVec.ofNat m N`
(`main.tex:287`). -/
theorem eval_productBitClauses_iff {m : ℕ} (pWord : LitWord m) (N : ℕ) (σ : ℕ → Bool) :
    (productBitClauses pWord N).eval σ = true ↔ pWord.evalBitVec σ = BitVec.ofNat m N := by
  rw [productBitClauses, CNF.eval_map_eq_true_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi_ev := h ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
    rw [LitWord.getLsbD_evalBitVec σ pWord ⟨i, hi⟩, BitVec.getLsbD_ofNat,
      decide_eq_true hi, Bool.true_and]
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false] at hi_ev
    cases hb : N.testBit i with
    | true => simpa [hb] using hi_ev
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Literal.eval_negate,
        Bool.not_eq_true'] at hi_ev
      exact hi_ev
  · intro h i _
    have hbit := congrArg (fun bv : BitVec m => bv.getLsbD i.val) h
    rw [LitWord.getLsbD_evalBitVec σ pWord i, BitVec.getLsbD_ofNat,
      decide_eq_true i.isLt, Bool.true_and] at hbit
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false]
    cases hb : N.testBit i.val with
    | true => simpa [hb] using hbit
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Literal.eval_negate, Bool.not_eq_true']
      simpa [hb] using hbit

/-- Non-unit clause `(w_{m-1} ∨ ... ∨ w_1)` asserting that at least one bit above the LSB is `true`
(`main.tex:289`), excluding both `0` and `1`. -/
def nonUnitClause {m : ℕ} (w : LitWord m) : Clause ℕ :=
  ((List.finRange m).filter fun i : Fin m => decide (0 < i.val)).map w

/-- Every literal in `nonUnitClause w` lies below `n` when `w.WellFormed n`. -/
theorem wellFormed_nonUnitClause {m n : ℕ} {w : LitWord m} (hw : w.WellFormed n) :
    ∀ l ∈ nonUnitClause w, l.1 < n := by
  intro l hl
  simp only [nonUnitClause, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hl
  rcases hl with ⟨i, _, rfl⟩
  exact hw.lit_lt i

/-- `nonUnitClause w` holds under `σ` iff `2 ≤ (w.evalBitVec σ).toNat` (`main.tex:289`). -/
theorem eval_nonUnitClause_iff {m : ℕ} (w : LitWord m) (σ : ℕ → Bool) :
    (nonUnitClause w).eval σ = true ↔ 2 ≤ (w.evalBitVec σ).toNat := by
  rw [← bitvec_exists_pos_bit_iff (w.evalBitVec σ), Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hev⟩
    simp only [nonUnitClause, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hl
    rcases hl with ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [LitWord.getLsbD_evalBitVec σ w i]
    exact (Literal.eval_eq_true_iff σ (w i)).mpr hev
  · rintro ⟨i, hi, hbit⟩
    rw [LitWord.getLsbD_evalBitVec σ w i] at hbit
    refine ⟨w i, ?_, (Literal.eval_eq_true_iff σ (w i)).mp hbit⟩
    simp only [nonUnitClause, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨i, hi, rfl⟩

/-- Single-literal clause `¬w_{m-1}` asserting that the MSB of `w` is `0` (non-negative in `m`-bit
two's-complement notation, `main.tex:291, 293`). -/
def nonNegClause {m : ℕ} (hm : 1 ≤ m) (w : LitWord m) : Clause ℕ :=
  [(w ⟨m - 1, by omega⟩).negate]

/-- Every literal in `nonNegClause hm w` lies below `n` when `w.WellFormed n`. -/
theorem wellFormed_nonNegClause {m n : ℕ} (hm : 1 ≤ m) {w : LitWord m} (hw : w.WellFormed n) :
    ∀ l ∈ nonNegClause hm w, l.1 < n := by
  intro l hl
  simp only [nonNegClause, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  simpa [Std.Sat.Literal.negate] using hw.lit_lt ⟨m - 1, by omega⟩

/-- `nonNegClause hm w` holds under `σ` iff `(w.evalBitVec σ).msb = false`
(`main.tex:291, 293`). -/
theorem eval_nonNegClause_iff {m : ℕ} (hm : 1 ≤ m) (w : LitWord m) (σ : ℕ → Bool) :
    (nonNegClause hm w).eval σ = true ↔ (w.evalBitVec σ).msb = false := by
  rw [nonNegClause, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate,
    LitWord.msb_evalBitVec hm σ w]
  cases (w ⟨m - 1, by omega⟩).eval σ <;> decide

/-! ### Complete Integer Factorization SAT Generator (`main.tex:225-294`) -/

/-- **Complete Integer Factorization SAT Generator (`main.tex:227-294`)**:
given bit-length parameter `k` (`l = 2^k` bits per factor) and target `2l`-bit product `N`,
allocates `2l = 2^(k+1)` initial free variables for `(u, v)`, builds the Karatsuba product
`pWord = product_with(u, v)` and difference `diffWord = sum_with(u, negation(v))`, and appends:
1. `2l` single-literal clauses fixing `pWord` to the bits of `N` (`main.tex:287`),
2. two non-unit clauses excluding `u ≤ 1` and `v ≤ 1` (`main.tex:289`),
3. two single-literal clauses excluding negative factors (`main.tex:291`), and
4. one single-literal symmetry-breaking clause asserting `u - v ≥ 0` (`main.tex:293`). -/
def factorizationSat (k : ℕ) (N : ℕ) : SatCnf :=
  let st0 := SatCnf.init (pow2 (k + 1))
  let uWord := factorUWord k
  let vWord := factorVWord k
  let (pWord, st1) := emitProductWith k st0 uWord vWord
  let (diffWord, st2) := emitSubWith st1 uWord vWord
  let st3 := st2.addClauses (productBitClauses pWord N)
  let st4 := st3.addClause (nonUnitClause uWord)
  let st5 := st4.addClause (nonUnitClause vWord)
  let st6 := st5.addClause (nonNegClause (one_le_pow2 k) uWord)
  let st7 := st6.addClause (nonNegClause (one_le_pow2 k) vWord)
  st7.addClause (nonNegClause (one_le_pow2 k) diffWord)

private theorem factorizationSat_core (k N : ℕ) :
    let st0 := SatCnf.init (pow2 (k + 1))
    let uWord := factorUWord k
    let vWord := factorVWord k
    let r1 := emitProductWith k st0 uWord vWord
    let r2 := emitSubWith r1.2 uWord vWord
    ∃ ext, ValidStep st0 r2.2 ext ∧
      (factorizationSat k N).numVars = r2.2.numVars ∧
      (factorizationSat k N).WellFormed ∧
      r1.1.WellFormed r2.2.numVars ∧
      r2.1.WellFormed r2.2.numVars ∧
      (factorizationSat k N).numVars ≤ 420 * 3 ^ k ∧
      (factorizationSat k N).clauses.length ≤ 1245 * 3 ^ k ∧
      (∀ σ, (r1.1.evalBitVec (ext σ)).toInt =
          (uWord.evalBitVec σ).toInt * (vWord.evalBitVec σ).toInt ∧
        r2.1.evalBitVec (ext σ) = uWord.evalBitVec σ - vWord.evalBitVec σ) ∧
      (∀ σ, (factorizationSat k N).clauses.eval σ = true ↔
        r2.2.clauses.eval σ = true ∧
        r1.1.evalBitVec σ = BitVec.ofNat (pow2 (k + 1)) N ∧
        2 ≤ (uWord.evalBitVec σ).toNat ∧
        2 ≤ (vWord.evalBitVec σ).toNat ∧
        (uWord.evalBitVec σ).msb = false ∧
        (vWord.evalBitVec σ).msb = false ∧
        (r2.1.evalBitVec σ).msb = false) := by
  let st0 := SatCnf.init (pow2 (k + 1))
  let uWord := factorUWord k
  let vWord := factorVWord k
  have hwf0 : st0.WellFormed := SatCnf.wellFormed_init (pow2 (k + 1))
  have hu0 : uWord.WellFormed st0.numVars := by
    rw [SatCnf.numVars_init]; exact wellFormed_factorUWord k
  have hv0 : vWord.WellFormed st0.numVars := by
    rw [SatCnf.numVars_init]; exact wellFormed_factorVWord k
  obtain ⟨e1, h1, hp_w, he1, hv1, hc1⟩ := emitProductWith_spec k hwf0 hu0 hv0
  set r1 := emitProductWith k st0 uWord vWord
  have hwf1 := h1.wellFormed hwf0
  obtain ⟨e2, h2, hd_w, he2, hv2, hc2⟩ :=
    emitSubWith_spec hwf1 (hu0.mono h1.numVars_le) (hv0.mono h1.numVars_le)
  set r2 := emitSubWith r1.2 uWord vWord
  have h12 := h1.trans h2
  have hwf2 := h2.wellFormed hwf1
  have hp_w2 : r1.1.WellFormed r2.2.numVars := hp_w.mono h2.numVars_le
  have hu_w2 : uWord.WellFormed r2.2.numVars := hu0.mono h12.numVars_le
  have hv_w2 : vWord.WellFormed r2.2.numVars := hv0.mono h12.numVars_le
  let st3 := r2.2.addClauses (productBitClauses r1.1 N)
  let st4 := st3.addClause (nonUnitClause uWord)
  let st5 := st4.addClause (nonUnitClause vWord)
  let st6 := st5.addClause (nonNegClause (one_le_pow2 k) uWord)
  let st7 := st6.addClause (nonNegClause (one_le_pow2 k) vWord)
  let st8 := st7.addClause (nonNegClause (one_le_pow2 k) r2.1)
  have hsat_eq : factorizationSat k N = st8 := rfl
  have hnv : st8.numVars = r2.2.numVars := by
    simp [st8, st7, st6, st5, st4, st3]
  have hwf8 : st8.WellFormed := by
    have hwf3 : st3.WellFormed :=
      SatCnf.wellFormed_addClauses hwf2 (wellFormed_productBitClauses hp_w2 N)
    have hwf4 : st4.WellFormed :=
      SatCnf.wellFormed_addClause hwf3 (by simpa [st3] using wellFormed_nonUnitClause hu_w2)
    have hwf5 : st5.WellFormed :=
      SatCnf.wellFormed_addClause hwf4 (by simpa [st4, st3] using wellFormed_nonUnitClause hv_w2)
    have hwf6 : st6.WellFormed :=
      SatCnf.wellFormed_addClause hwf5
        (by simpa [st5, st4, st3] using wellFormed_nonNegClause (one_le_pow2 k) hu_w2)
    have hwf7 : st7.WellFormed :=
      SatCnf.wellFormed_addClause hwf6
        (by simpa [st6, st5, st4, st3] using wellFormed_nonNegClause (one_le_pow2 k) hv_w2)
    exact SatCnf.wellFormed_addClause hwf7
      (by simpa [st7, st6, st5, st4, st3] using wellFormed_nonNegClause (one_le_pow2 k) hd_w)
  have hpow_le : pow2 k ≤ 3 ^ k := by
    rw [pow2_eq]
    exact Nat.pow_le_pow_left (by omega : 2 ≤ 3) k
  have h3_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hpow_next : pow2 (k + 1) = pow2 k + pow2 k := pow2_succ_eq k
  refine ⟨fun σ => e2 (e1 σ), h12, ?_, ?_, hp_w2, hd_w, ?_, ?_, ?_, ?_⟩
  · rw [hsat_eq]; exact hnv
  · rw [hsat_eq]; exact hwf8
  · rw [hsat_eq, hnv]
    have h0v : st0.numVars = pow2 (k + 1) := SatCnf.numVars_init (pow2 (k + 1))
    omega
  · rw [hsat_eq]
    have h0c : st0.clauses.length = 0 := by simp [st0]
    have hc3 : st3.clauses.length ≤ r2.2.clauses.length + pow2 (k + 1) := by
      simpa [st3] using SatCnf.length_clauses_addClauses_le r2.2 (productBitClauses r1.1 N)
    have hc4 : st4.clauses.length ≤ st3.clauses.length + 1 :=
      SatCnf.length_clauses_addClause_le st3 (nonUnitClause uWord)
    have hc5 : st5.clauses.length ≤ st4.clauses.length + 1 :=
      SatCnf.length_clauses_addClause_le st4 (nonUnitClause vWord)
    have hc6 : st6.clauses.length ≤ st5.clauses.length + 1 :=
      SatCnf.length_clauses_addClause_le st5 (nonNegClause (one_le_pow2 k) uWord)
    have hc7 : st7.clauses.length ≤ st6.clauses.length + 1 :=
      SatCnf.length_clauses_addClause_le st6 (nonNegClause (one_le_pow2 k) vWord)
    have hc8 : st8.clauses.length ≤ st7.clauses.length + 1 :=
      SatCnf.length_clauses_addClause_le st7 (nonNegClause (one_le_pow2 k) r2.1)
    omega
  · intro σ
    constructor
    · rw [LitWord.evalBitVec_congr hp_w (fun x hx => h2.ext_agree (e1 σ) x hx)]
      exact (he1 σ).2
    · rw [he2 (e1 σ), LitWord.evalBitVec_congr hu0 (fun x hx => h1.ext_agree σ x hx),
        LitWord.evalBitVec_congr hv0 (fun x hx => h1.ext_agree σ x hx)]
  · intro σ
    rw [hsat_eq]
    simp only [st8, st7, st6, st5, st4, st3, SatCnf.eval_addClause, SatCnf.eval_addClauses,
      Bool.and_eq_true, eval_productBitClauses_iff, eval_nonUnitClause_iff,
      eval_nonNegClause_iff]
    tauto

/-- Every literal in every clause of `factorizationSat k N` refers to an allocated variable
`< (factorizationSat k N).numVars`. -/
theorem factorizationSat_wellFormed (k N : ℕ) : (factorizationSat k N).WellFormed := by
  obtain ⟨_, _, _, hwf, _, _, _, _, _, _⟩ := factorizationSat_core k N
  exact hwf

/-- **Karatsuba variable-count bound (`main.tex:236`)**: `(factorizationSat k N).numVars` is
bounded by `420 * 3^k` (`O(l ^ log₂ 3)` for `l = 2^k`). -/
theorem factorizationSat_numVars_le (k N : ℕ) :
    (factorizationSat k N).numVars ≤ 420 * 3 ^ k := by
  obtain ⟨_, _, _, _, _, _, hnv, _, _, _⟩ := factorizationSat_core k N
  exact hnv

/-- **Karatsuba clause-count bound (`main.tex:236`)**: `(factorizationSat k N).clauses.length` is
bounded by `1245 * 3^k` (`O(l ^ log₂ 3)` for `l = 2^k`). -/
theorem factorizationSat_clauses_le (k N : ℕ) :
    (factorizationSat k N).clauses.length ≤ 1245 * 3 ^ k := by
  obtain ⟨_, _, _, _, _, _, _, hcl, _, _⟩ := factorizationSat_core k N
  exact hcl

/-- **Soundness of `factorizationSat` (`main.tex:227-233, 287-293`)**:
for any `N < 2 ^ (2 ^ (k + 1))`, every satisfying assignment `σ` of `factorizationSat k N`
decodes on its initial `2^(k+1)` variables to a valid nontrivial ordered factor pair
`2 ≤ v ≤ u < 2 ^ (2 ^ k - 1)` with `u * v = N`. -/
theorem factorizationSat_sound {k N : ℕ} (hN : N < 2 ^ (2 ^ (k + 1))) {σ : ℕ → Bool}
    (hσ : (factorizationSat k N).clauses.eval σ = true) :
    2 ≤ decodeFactorV k σ ∧
    decodeFactorV k σ ≤ decodeFactorU k σ ∧
    decodeFactorU k σ < 2 ^ (2 ^ k - 1) ∧
    decodeFactorU k σ * decodeFactorV k σ = N := by
  let st0 := SatCnf.init (pow2 (k + 1))
  let uWord := factorUWord k
  let vWord := factorVWord k
  let r1 := emitProductWith k st0 uWord vWord
  let r2 := emitSubWith r1.2 uWord vWord
  obtain ⟨ext, hstep, _, _, hwf_p, hwf_d, _, _, hext_vals, heval_iff⟩ := factorizationSat_core k N
  obtain ⟨hr2, hprod, hu2, hv2, hu_nn, hv_nn, hdiff_nn⟩ := (heval_iff σ).mp hσ
  have hback := (hstep.backward σ hr2).2
  have hu_lt : decodeFactorU k σ < 2 ^ (2 ^ k - 1) := by
    rw [decodeFactorU, ← pow2_eq k]
    exact (bitvec_msb_eq_false_iff_toNat_lt (uWord.evalBitVec σ)).mp hu_nn
  have hv_le_u : decodeFactorV k σ ≤ decodeFactorU k σ := by
    have hdiff_eq : r2.1.evalBitVec σ = uWord.evalBitVec σ - vWord.evalBitVec σ := by
      rw [LitWord.evalBitVec_congr hwf_d hback]
      exact (hext_vals σ).2
    rw [hdiff_eq] at hdiff_nn
    exact (bitvec_sub_msb_eq_false_iff (one_le_pow2 k) hu_nn hv_nn).mp hdiff_nn
  have hmul : decodeFactorU k σ * decodeFactorV k σ = N := by
    have htoInt : (r1.1.evalBitVec σ).toInt =
        ((decodeFactorU k σ : ℤ) * decodeFactorV k σ) := by
      rw [LitWord.evalBitVec_congr hwf_p hback, (hext_vals σ).1,
        bitvec_toInt_eq_toNat_of_msb_false hu_nn, bitvec_toInt_eq_toNat_of_msb_false hv_nn]
      rfl
    have hprod_toNat : (r1.1.evalBitVec σ).toNat = N := by
      rw [hprod, BitVec.toNat_ofNat, pow2_eq, Nat.mod_eq_of_lt hN]
    have hmsb_f : (r1.1.evalBitVec σ).msb = false := by
      by_contra hmsb_t
      have hmt : (r1.1.evalBitVec σ).msb = true := by
        cases h : (r1.1.evalBitVec σ).msb <;> simp [h] at hmsb_t ⊢
      have hneg := bitvec_toInt_eq_sub_msb (r1.1.evalBitVec σ)
      rw [hmt] at hneg
      have hlt : ((r1.1.evalBitVec σ).toNat : ℤ) < (2 : ℤ) ^ pow2 (k + 1) := by
        exact_mod_cast (r1.1.evalBitVec σ).isLt
      have hnn : (0 : ℤ) ≤ (r1.1.evalBitVec σ).toInt := by
        rw [htoInt]; positivity
      simp only [↓reduceIte] at hneg
      omega
    have hcast := bitvec_toInt_eq_toNat_of_msb_false hmsb_f
    rw [htoInt, hprod_toNat] at hcast
    exact_mod_cast hcast
  exact ⟨hv2, hv_le_u, hu_lt, hmul⟩

/-- **Completeness of `factorizationSat` (`main.tex:227-233, 287-293`)**:
for any nontrivial ordered factor pair `2 ≤ v ≤ u < 2 ^ (2 ^ k - 1)`, there exists a satisfying
assignment `σ` of `factorizationSat k (u * v)` decoding to `(u, v)` on its initial `2^(k+1)`
variables. -/
theorem factorizationSat_complete {k u v : ℕ}
    (hv : 2 ≤ v) (hvu : v ≤ u) (hu : u < 2 ^ (2 ^ k - 1)) :
    ∃ σ : ℕ → Bool,
      (factorizationSat k (u * v)).clauses.eval σ = true ∧
      decodeFactorU k σ = u ∧
      decodeFactorV k σ = v := by
  let st0 := SatCnf.init (pow2 (k + 1))
  let uWord := factorUWord k
  let vWord := factorVWord k
  obtain ⟨ext, hstep, _, _, _, _, _, _, hext_vals, heval_iff⟩ := factorizationSat_core k (u * v)
  let σ0 := encodeFactors k u v
  let σ := ext σ0
  have hu_lt_2l : u < 2 ^ pow2 k := by
    rw [pow2_eq]
    exact lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  have hv_lt_2l : v < 2 ^ pow2 k := lt_of_le_of_lt hvu hu_lt_2l
  have hagree0 : ∀ j < pow2 (k + 1), σ j = σ0 j := fun j hj =>
    hstep.ext_agree σ0 j (by rw [SatCnf.numVars_init]; exact hj)
  have hU_eq : uWord.evalBitVec σ = uWord.evalBitVec σ0 :=
    LitWord.evalBitVec_congr (wellFormed_factorUWord k) hagree0
  have hV_eq : vWord.evalBitVec σ = vWord.evalBitVec σ0 :=
    LitWord.evalBitVec_congr (wellFormed_factorVWord k) hagree0
  have hdecU : decodeFactorU k σ = u := by
    rw [decodeFactorU, hU_eq]
    exact decodeFactorU_encodeFactors hu_lt_2l
  have hdecV : decodeFactorV k σ = v := by
    rw [decodeFactorV, hV_eq]
    exact decodeFactorV_encodeFactors hv_lt_2l
  have hu_msb : (uWord.evalBitVec σ).msb = false := by
    rw [bitvec_msb_eq_false_iff_toNat_lt]
    have h : (uWord.evalBitVec σ).toNat = u := hdecU
    rw [h, pow2_eq]
    exact hu
  have hv_msb : (vWord.evalBitVec σ).msb = false := by
    rw [bitvec_msb_eq_false_iff_toNat_lt]
    have h : (vWord.evalBitVec σ).toNat = v := hdecV
    rw [h, pow2_eq]
    exact lt_of_le_of_lt hvu hu
  have hu_msb0 : (uWord.evalBitVec σ0).msb = false := hU_eq ▸ hu_msb
  have hv_msb0 : (vWord.evalBitVec σ0).msb = false := hV_eq ▸ hv_msb
  have hprod_bv : (emitProductWith k st0 uWord vWord).1.evalBitVec σ =
      BitVec.ofNat (pow2 (k + 1)) (u * v) := by
    apply BitVec.eq_of_toInt_eq
    have hmul_lt : u * v < 2 ^ (2 ^ (k + 1) - 1) := by
      have h1 : u * v < 2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1) :=
        Nat.mul_lt_mul'' hu (lt_of_le_of_lt hvu hu)
      have hpow_le : 2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1) ≤ 2 ^ (2 ^ (k + 1) - 1) := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by omega)
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_succ]; omega
      exact lt_of_lt_of_le h1 hpow_le
    have hmul_lt2 : u * v < 2 ^ pow2 (k + 1) := by
      rw [pow2_eq]
      exact lt_of_lt_of_le hmul_lt (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    have hrhs_msb : (BitVec.ofNat (pow2 (k + 1)) (u * v)).msb = false := by
      rw [bitvec_msb_eq_false_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt2, pow2_eq]
      exact hmul_lt
    rw [(hext_vals σ0).1,
      bitvec_toInt_eq_toNat_of_msb_false hu_msb0, bitvec_toInt_eq_toNat_of_msb_false hv_msb0,
      bitvec_toInt_eq_toNat_of_msb_false hrhs_msb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt2]
    have hu0 : (uWord.evalBitVec σ0).toNat = u := decodeFactorU_encodeFactors hu_lt_2l
    have hv0 : (vWord.evalBitVec σ0).toNat = v := decodeFactorV_encodeFactors hv_lt_2l
    rw [hu0, hv0]
    norm_cast
  have hdiff_msb :
      ((emitSubWith (emitProductWith k st0 uWord vWord).2 uWord vWord).1.evalBitVec σ).msb =
        false := by
    rw [(hext_vals σ0).2, bitvec_sub_msb_eq_false_iff (one_le_pow2 k) hu_msb0 hv_msb0]
    have hu0 : (uWord.evalBitVec σ0).toNat = u := decodeFactorU_encodeFactors hu_lt_2l
    have hv0 : (vWord.evalBitVec σ0).toNat = v := decodeFactorV_encodeFactors hv_lt_2l
    omega
  refine ⟨σ, (heval_iff σ).mpr ⟨hstep.forward σ0 (SatCnf.eval_init _ _), hprod_bv, ?_, ?_,
    hu_msb, hv_msb, hdiff_msb⟩, hdecU, hdecV⟩
  · change 2 ≤ decodeFactorU k σ; omega
  · change 2 ≤ decodeFactorV k σ; omega

/-- **Auxiliary-variable uniqueness**: any two satisfying assignments of `factorizationSat k N`
that decode to the same factor pair `(u, v)` agree on every allocated variable `< numVars`. -/
theorem factorizationSat_unique_extension {k N : ℕ} {τ₁ τ₂ : ℕ → Bool}
    (h₁ : (factorizationSat k N).clauses.eval τ₁ = true)
    (h₂ : (factorizationSat k N).clauses.eval τ₂ = true)
    (hu : decodeFactorU k τ₁ = decodeFactorU k τ₂)
    (hv : decodeFactorV k τ₁ = decodeFactorV k τ₂) :
    ∀ w < (factorizationSat k N).numVars, τ₁ w = τ₂ w := by
  obtain ⟨ext, hstep, hnv, _, _, _, _, _, _, heval_iff⟩ := factorizationSat_core k N
  rw [hnv]
  exact hstep.unique_extension ((heval_iff τ₁).mp h₁).1 ((heval_iff τ₂).mp h₂).1
    (fun j hj => agree_input_vars_of_decode_eq hu hv j (by rwa [SatCnf.numVars_init] at hj))

/-- **Complete Reduction Equivalence (`main.tex:227-233, 287-293`)**:
for any `2^(k+1)`-bit integer `N < 2 ^ (2 ^ (k + 1))`, `(factorizationSat k N).clauses` is
satisfiable iff `N` admits a nontrivial ordered factorization `N = u * v` with
`2 ≤ v ≤ u < 2 ^ (2 ^ k - 1)`. -/
theorem factorizationSat_satisfiable_iff {k N : ℕ} (hN : N < 2 ^ (2 ^ (k + 1))) :
    (factorizationSat k N).clauses.Satisfiable ↔
      ∃ u v : ℕ, 2 ≤ v ∧ v ≤ u ∧ u < 2 ^ (2 ^ k - 1) ∧ u * v = N := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hv, hvu, hu, hmul⟩ := factorizationSat_sound hN hσ
    exact ⟨decodeFactorU k σ, decodeFactorV k σ, hv, hvu, hu, hmul⟩
  · rintro ⟨u, v, hv, hvu, hu, rfl⟩
    obtain ⟨σ, hσ, _, _⟩ := factorizationSat_complete hv hvu hu
    exact ⟨σ, hσ⟩

/-- **Unique Solution Theorem for Semiprimes (`main.tex:227, 233, 293`)**:
if `p` and `q` are primes with `q ≤ p < 2 ^ (2 ^ k - 1)`, then `factorizationSat k (p * q)` has a
unique satisfying assignment on all allocated variables `< numVars`, and its initial `2^(k+1)`
bits decode to `(p, q)`. -/
theorem factorizationSat_unique_of_primes {k p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) (hp_lt : p < 2 ^ (2 ^ k - 1)) :
    ∃ σ : ℕ → Bool,
      (factorizationSat k (p * q)).clauses.eval σ = true ∧
      decodeFactorU k σ = p ∧
      decodeFactorV k σ = q ∧
      ∀ τ : ℕ → Bool, (factorizationSat k (p * q)).clauses.eval τ = true →
        ∀ w < (factorizationSat k (p * q)).numVars, τ w = σ w := by
  obtain ⟨σ, hσ, hU, hV⟩ := factorizationSat_complete hq.two_le hqp hp_lt
  have hN : p * q < 2 ^ (2 ^ (k + 1)) := by
    have h1 : p * q < 2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1) :=
      Nat.mul_lt_mul'' hp_lt (lt_of_le_of_lt hqp hp_lt)
    have hpow : 2 ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1) ≤ 2 ^ (2 ^ (k + 1)) := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      rw [pow_succ]; omega
    exact lt_of_lt_of_le h1 hpow
  refine ⟨σ, hσ, hU, hV, fun τ hτ => ?_⟩
  obtain ⟨hv, hvu, _, hmul⟩ := factorizationSat_sound hN hτ
  obtain ⟨hτU, hτV⟩ := prime_factorization_unique_pair hp hq hqp hv hvu hmul
  exact factorizationSat_unique_extension hτ hσ (hτU.trans hU.symm) (hτV.trans hV.symm)

/-- **Exact Model Count = 1 for Semiprimes (`main.tex:227, 293`)**:
connecting directly to `Cslib.Logic.PL.CNF.modelCount`
(`CslibFrontier.Logics.Propositional.CNF.ModelCount`), the generated SAT instance for any
semiprime `p * q` with `q ≤ p < 2 ^ (2 ^ k - 1)` has `modelCount = 1`. -/
theorem factorizationSat_modelCount_eq_one_of_primes {k p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) (hp_lt : p < 2 ^ (2 ^ k - 1)) :
    (factorizationSat k (p * q)).clauses.modelCount = 1 := by
  obtain ⟨σ, hσ, _, _, huniq⟩ := factorizationSat_unique_of_primes hp hq hqp hp_lt
  have hwf := factorizationSat_wellFormed k (p * q)
  rw [CNF.modelCount_eq_one_iff]
  refine ⟨σ, hσ, fun τ hτ v hv => ?_⟩
  rcases CNF.mem_vars.mp hv with ⟨c, hc, b, hmem⟩
  exact huniq τ hτ v (hwf.lit_lt hc hmem)

/-! ### Non-Degenerate Intended-Domain Witness (`N = 15 = 5 * 3`, `k = 2`, `l = 4`) -/

/-- Unconditional concrete non-degenerate witness for Section 5: for `k = 2` (`l = 4` bits per
factor) and semiprime `N = 15 = 5 * 3`, `factorizationSat 2 15` is well-formed, has exact
`modelCount = 1`, and its unique satisfying assignment decodes to `(5, 3)`. -/
theorem factorizationSat_witness_15 :
    (factorizationSat 2 15).WellFormed ∧
    (factorizationSat 2 15).clauses.modelCount = 1 ∧
    ∃ σ : ℕ → Bool,
      (factorizationSat 2 15).clauses.eval σ = true ∧
      decodeFactorU 2 σ = 5 ∧
      decodeFactorV 2 σ = 3 := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have hlt : 5 < 2 ^ (2 ^ 2 - 1) := by decide
  have h15 : 5 * 3 = 15 := rfl
  refine ⟨factorizationSat_wellFormed 2 15, ?_, ?_⟩
  · simpa [h15] using factorizationSat_modelCount_eq_one_of_primes h5 h3 (by decide) hlt
  · obtain ⟨σ, hσ, hU, hV, _⟩ := factorizationSat_unique_of_primes h5 h3 (by decide) hlt
    exact ⟨σ, by simpa [h15] using hσ, hU, hV⟩

end Papers.arxiv_2302_00635

end
