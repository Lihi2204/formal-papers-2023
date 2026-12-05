module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Mittal, Karthik Mittal, "Determining
   Smallest Path Size of Multiplication Transducers Without a Restricted Digit Set",
   arXiv:2306.14904, https://arxiv.org/abs/2306.14904. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14904.ShortestLoop
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples to Literal Discrepancies, Worked Examples, and Non-Vacuity Witnesses

This module proves compiling counterexamples (under standard Lean axioms) for each literal
discrepancy documented in `Papers/arxiv_2306_14904/README.md` (`## Formalization Notes`),
establishes the real-logarithm form of repaired Corollary 1, verifies the worked examples in
Sections 1.1, 1.2, and 3 of `arXiv:2306.14904`, and provides non-degenerate joint-hypothesis
witnesses for the main theorems.

## Main results

* `Papers.arxiv_2306_14904.nat_log_eq_floor_real_log` and
  `Papers.arxiv_2306_14904.MulTransducer.corollary_1_repaired_real_log`: real-logarithm
  characterization `T.minClosedLoopLength = ⌊Real.log m / Real.log b⌋₊ + 2`.
* `Papers.arxiv_2306_14904.corollary_1_literal_false` and
  `Papers.arxiv_2306_14904.corollary_1_nonzeroRead_literal_false`: disproofs of the literal
  formula `⌊m^{1/b}⌋ + 2` in Corollary 1 (`main.tex:315`), witnessed at `(b, m) = (2, 8)`
  (`5 ≠ 4`), `(3, 8)` (`3 ≠ 4`), and `(2, 25)` (`6 ≠ 7`).
* `Papers.arxiv_2306_14904.theorem_1_nonzero_carry_counterexample_two_three`: counterexample
  at `(b, m) = (3, 2)` showing that for `1 < m < b`, Conjecture 1 produces `c₁ = 0` and no
  `r = 1` run visits a nonzero carry state, while the shortest nonzero-carry closed loop is
  `[0, 1, 0]` (`r = 2, w = 4`).
* `Papers.arxiv_2306_14904.shortest_closed_loop_not_unique_base3_mul4` and
  `Papers.arxiv_2306_14904.shortest_closed_loop_not_unique_base3_mul10`: witnesses showing
  that minimum-length simple closed loops are not unique (`[0, 1, 0]` vs `[0, 2, 0]` in
  `T_{4, 3}`, and `[0, 3, 1, 0]` vs `[0, 6, 2, 0]` in `T_{10, 3}`).
* `Papers.arxiv_2306_14904.example_base10_mul6`,
  `Papers.arxiv_2306_14904.example_base3_mul4`, and
  `Papers.arxiv_2306_14904.example_base3_mul10`: verification of the paper's worked examples.
-/

public section

namespace Papers.arxiv_2306_14904

/-! ### 1. Real-Logarithm Repaired Form and Disproof of `⌊m^{1/b}⌋ + 2` (`main.tex:315`) -/

/-- Equivalence between `Nat.log b m` and `⌊Real.log m / Real.log b⌋₊` for `b ≥ 2` and `m ≥ 1`. -/
public theorem nat_log_eq_floor_real_log {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    Nat.log b m = ⌊Real.log (m : ℝ) / Real.log (b : ℝ)⌋₊ := by
  have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_real
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1 : (b : ℝ) ^ Nat.log b m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self b (by omega : m ≠ 0)
  have h2 : (m : ℝ) < (b : ℝ) ^ (Nat.log b m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega) m
  have hnonneg : 0 ≤ Real.log (m : ℝ) / Real.log (b : ℝ) := by
    apply div_nonneg
    · exact Real.log_nonneg (by exact_mod_cast hm)
    · exact le_of_lt hlogb_pos
  symm
  rw [Nat.floor_eq_iff hnonneg]
  constructor
  · rw [le_div_iff₀ hlogb_pos]
    have hlog1 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at hlog1
    exact hlog1
  · rw [div_lt_iff₀ hlogb_pos]
    have hlog2 := Real.log_lt_log hm_pos h2
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog2
    exact hlog2

/-- **Repaired Corollary 1 (real-logarithm form)**:
for `b ≥ 2` and `T.multiplier ≥ b`,
`T.minClosedLoopLength = ⌊Real.log T.multiplier / Real.log b⌋₊ + 2`. -/
public theorem MulTransducer.corollary_1_repaired_real_log {b : ℕ} (T : MulTransducer b)
    (hb : 2 ≤ b) (hbm : b ≤ T.multiplier) :
    T.minClosedLoopLength = ⌊Real.log (T.multiplier : ℝ) / Real.log (b : ℝ)⌋₊ + 2 := by
  rw [T.corollary_1_repaired hb hbm, nat_log_eq_floor_real_log hb (by omega)]

/-- Exact value of the literal Corollary 1 expression at `(b, m) = (2, 8)`: `⌊8^{1/2}⌋ + 2 = 4`. -/
public theorem floor_rpow_eight_two :
    ⌊(8 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))⌋₊ + 2 = 4 := by
  have hfl : ⌊(8 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have h2 : (2 : ℝ) ≤ (8 : ℝ) ^ ((2 : ℝ)⁻¹) := by
        rw [Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      simpa [one_div] using h2
    · have h3 : (8 : ℝ) ^ ((2 : ℝ)⁻¹) < (3 : ℝ) := by
        rw [Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      have h21 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
      rw [h21]
      simpa [one_div] using h3
  omega

/-- Exact value of the literal Corollary 1 expression at `(b, m) = (3, 8)`: `⌊8^{1/3}⌋ + 2 = 4`. -/
public theorem floor_rpow_eight_three :
    ⌊(8 : ℝ) ^ ((1 : ℝ) / (3 : ℝ))⌋₊ + 2 = 4 := by
  have hrpow : (8 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) = 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrpow]
  norm_num

/-- Exact value of the literal Corollary 1 expression at `(b, m) = (2, 25)`:
`⌊25^{1/2}⌋ + 2 = 7`. -/
public theorem floor_rpow_twentyfive_two :
    ⌊(25 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))⌋₊ + 2 = 7 := by
  have hrpow : (25 : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) = 5 := by
    have h25 : (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h25, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrpow]
  norm_num

/-- Concrete counterexample at `(b, m) = (2, 8)` to Corollary 1 (`main.tex:315`):
the true shortest closed loop `[0, 4, 2, 1, 0]` has length `5`, whereas `⌊8^{1/2}⌋ + 2 = 4`. -/
public theorem corollary_1_counterexample_two_eight :
    let T : MulTransducer 2 := ⟨8, by omega, by omega⟩
    T.minClosedLoopLength = 5 ∧
    ⌊(8 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))⌋₊ + 2 = 4 ∧
    T.minClosedLoopLength ≠ ⌊(8 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))⌋₊ + 2 := by
  have hT :
      (MulTransducer.mk 8 (by omega) (by omega) : MulTransducer 2).minClosedLoopLength = 5 := by
    rw [MulTransducer.corollary_1_repaired _ (by omega) (by decide)]
    have hlog : Nat.log 2 8 = 3 := by
      simpa using Nat.log_pow (b := 2) (by omega) 3
    change Nat.log 2 8 + 2 = 5
    omega
  refine ⟨hT, floor_rpow_eight_two, ?_⟩
  rw [hT, floor_rpow_eight_two]
  omega

/-- Concrete counterexample at `(b, m) = (3, 8)` to Corollary 1 (`main.tex:315`):
the true shortest closed loop `[0, 2, 0]` has length `3`, whereas `⌊8^{1/3}⌋ + 2 = 4`.
Together with `corollary_1_counterexample_two_eight` (`5 > 4`), this shows the discrepancy has
both positive and negative signs. -/
public theorem corollary_1_counterexample_three_eight :
    let T : MulTransducer 3 := ⟨8, by omega, by omega⟩
    T.minClosedLoopLength = 3 ∧
    ⌊(8 : ℝ) ^ ((1 : ℝ) / (3 : ℝ))⌋₊ + 2 = 4 ∧
    T.minClosedLoopLength ≠ ⌊(8 : ℝ) ^ ((1 : ℝ) / (3 : ℝ))⌋₊ + 2 := by
  have hT :
      (MulTransducer.mk 8 (by omega) (by omega) : MulTransducer 3).minClosedLoopLength = 3 := by
    rw [MulTransducer.corollary_1_repaired _ (by omega) (by decide)]
    have hlog : Nat.log 3 8 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    change Nat.log 3 8 + 2 = 3
    omega
  refine ⟨hT, floor_rpow_eight_three, ?_⟩
  rw [hT, floor_rpow_eight_three]
  omega

/-- Concrete counterexample at `(b, m) = (2, 25)` (inside Corollary 2's range `n = 5 ≥ 3`):
the true shortest closed loop `[0, 12, 6, 3, 1, 0]` has length `6`, whereas `⌊25^{1/2}⌋ + 2 = 7`. -/
public theorem corollary_1_counterexample_two_twentyfive :
    let T : MulTransducer 2 := ⟨25, by omega, by omega⟩
    T.minClosedLoopLength = 6 ∧
    ⌊(25 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))⌋₊ + 2 = 7 ∧
    T.minClosedLoopLength ≠ ⌊(25 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))⌋₊ + 2 := by
  have hT :
      (MulTransducer.mk 25 (by omega) (by omega) : MulTransducer 2).minClosedLoopLength = 6 := by
    rw [MulTransducer.corollary_1_repaired _ (by omega) (by decide)]
    have hlog : Nat.log 2 25 = 4 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    change Nat.log 2 25 + 2 = 6
    omega
  refine ⟨hT, floor_rpow_twentyfive_two, ?_⟩
  rw [hT, floor_rpow_twentyfive_two]
  omega

/-- Universal disproof of the literal Corollary 1 claim (`main.tex:315`) for simple closed loops. -/
public theorem corollary_1_literal_false :
    ¬ (∀ (b m : ℕ) (hb : 2 ≤ b) (hm : b ≤ m),
      (MulTransducer.mk m (by omega) (by omega) : MulTransducer b).minClosedLoopLength =
        ⌊(m : ℝ) ^ ((1 : ℝ) / (b : ℝ))⌋₊ + 2) := by
  intro h
  have h28 := h 2 8 (by omega) (by omega)
  exact corollary_1_counterexample_two_eight.2.2 h28

/-- Universal disproof of the literal Corollary 1 claim (`main.tex:315`) under the nonzero-read
closed-loop convention as well. -/
public theorem corollary_1_nonzeroRead_literal_false :
    ¬ (∀ (b m : ℕ) (hb : 2 ≤ b) (hm : 2 ≤ m),
      (MulTransducer.mk m (by omega) (by omega) : MulTransducer b).minNonzeroReadLoopLength =
        ⌊(m : ℝ) ^ ((1 : ℝ) / (b : ℝ))⌋₊ + 2) := by
  intro h
  have h28 := h 2 8 (by omega) (by omega)
  rw [MulTransducer.corollary_1_nonzeroRead _ (by omega)] at h28
  have hlog : Nat.log 2 8 = 3 := by
    simpa using Nat.log_pow (b := 2) (by omega) 3
  rw [hlog] at h28
  norm_num only [Nat.cast_ofNat] at h28
  rw [floor_rpow_eight_two] at h28
  omega

/-! ### 2. Counterexample for `1 < m < b` under the nonzero-carry requirement -/

private lemma ofDigits_eq_zero_imp_all_zero {b : ℕ} (hb : 0 < b) :
    ∀ {L : List ℕ}, Nat.ofDigits b L = 0 → ∀ d ∈ L, d = 0
  | [], _, _, h => by cases h
  | d :: ds, hof, x, hx => by
    rw [Nat.ofDigits_cons] at hof
    have hd0 : d = 0 := by omega
    have hds0 : Nat.ofDigits b ds = 0 := by
      have : b * Nat.ofDigits b ds = 0 := by omega
      exact (Nat.mul_eq_zero.1 this).resolve_left (Nat.ne_of_gt hb)
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact hd0
    · exact ofDigits_eq_zero_imp_all_zero hb hds0 x hx'

private lemma carryPath_zero_of_all_zero {b : ℕ} (T : MulTransducer b) :
    ∀ {rs : List (Fin b)}, (∀ r ∈ rs, r.val = 0) →
      ∀ c ∈ T.carryPath T.zeroState rs, c = T.zeroState
  | [], _, c, hc => by
    simp only [MulTransducer.carryPath_nil, List.mem_singleton] at hc
    exact hc
  | r :: rs, hall, c, hc => by
    have hr0 : r.val = 0 := hall r (List.mem_cons_self ..)
    have hnext : T.nextCarry T.zeroState r = T.zeroState := by
      apply Fin.ext
      simp [hr0]
    rw [MulTransducer.carryPath_cons, hnext, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · rfl
    · exact carryPath_zero_of_all_zero T
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) c hc'

/-- Counterexample at `(b, m) = (3, 2)` (both `> 1`) showing that for `1 < m < b`:
1. The Conjecture 1 recurrence gives `c₁ = ⌊2 / 3⌋ = 0` (failing to leave state `0`);
2. No run with read value `r = 1` visits any nonzero carry state (hence cannot form an
   `IsClosedLoop` under the `c_i ≠ 0` requirement of `main.tex:273`);
3. The shortest nonzero-carry closed loop in `T_{2, 3}` is `[0, 1, 0]` of length `3`, realized by
   `rs = [2, 0]` (`r = 2`, `w = 4`). -/
public theorem theorem_1_nonzero_carry_counterexample_two_three :
    let T : MulTransducer 3 := ⟨2, by omega, by omega⟩
    let rs : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩]
    canonicalCarry 2 3 1 = 0 ∧
    T.minClosedLoopLength = 3 ∧
    (∀ rs' : List (Fin 3), Nat.ofDigits 3 (rs'.map Fin.val) = 1 →
      ¬ T.IsClosedLoop (T.carryPath T.zeroState rs')) ∧
    T.IsClosedLoop (T.carryPath T.zeroState rs) ∧
    (T.carryPath T.zeroState rs).map Fin.val = [0, 1, 0] ∧
    Nat.ofDigits 3 (rs.map Fin.val) = 2 ∧
    Nat.ofDigits 3 ((T.writeDigits T.zeroState rs).map Fin.val) = 4 := by
  let T : MulTransducer 3 := ⟨2, by omega, by omega⟩
  let rs : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩]
  have hlt := T.exists_closedLoop_length_three_of_lt_base (by decide) (by decide)
  have hrs_eq : ([⟨(3 + 2 - 1) / 2, by decide⟩, ⟨0, by omega⟩] : List (Fin 3)) = rs := by
    decide
  refine ⟨by simp [canonicalCarry_one], T.minClosedLoopLength_of_lt_base (by decide) (by decide),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro rs' hof hloop
    cases rs' with
    | nil => simp at hof
    | cons r₀ tail =>
      rw [List.map_cons, Nat.ofDigits_cons] at hof
      have hr0_lt : r₀.val < 3 := r₀.isLt
      have hr0 : r₀.val = 1 := by omega
      have htail0 : Nat.ofDigits 3 (tail.map Fin.val) = 0 := by omega
      have hall : ∀ r ∈ tail, r.val = 0 := by
        intro r hr
        exact ofDigits_eq_zero_imp_all_zero (by omega) htail0 r.val (List.mem_map_of_mem hr)
      have hnext : T.nextCarry T.zeroState r₀ = T.zeroState := by
        apply Fin.ext
        simp [T, hr0]
      rcases hloop.toWalk.exists_ne_zero with ⟨c, hc, hc0⟩
      rw [MulTransducer.carryPath_cons, hnext, List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hc0 rfl
      · exact hc0 (carryPath_zero_of_all_zero T hall c hc')
  · have hlt' : T.IsClosedLoop (T.carryPath T.zeroState rs) := by
      have h1 : T.IsClosedLoop (T.carryPath T.zeroState
          ([⟨(3 + 2 - 1) / 2, by decide⟩, ⟨0, by omega⟩] : List (Fin 3))) := hlt.1
      rwa [hrs_eq] at h1
    exact hlt'
  · simp
  · simp [Nat.ofDigits_cons]
  · have hrun : T.runCarry T.zeroState rs = T.zeroState := by
      apply Fin.ext
      simp [T, rs]
    rw [T.ofDigits_writeDigits_eq_mul hrun]
    dsimp [T, rs]
    simp [Nat.ofDigits_cons]

/-! ### 3. Non-uniqueness of minimum-length closed loops (`main.tex:254, 266`) -/

/-- Non-uniqueness witness on `T_{4, 3}` (Figure 1): both `[0, 1, 0]` (`r = 1, w = 4`) and
`[0, 2, 0]` (`r = 2, w = 8`) are simple closed loops of minimum length `3`. -/
public theorem shortest_closed_loop_not_unique_base3_mul4 :
    let T : MulTransducer 3 := ⟨4, by omega, by omega⟩
    let rs₁ : List (Fin 3) := [⟨1, by omega⟩, ⟨0, by omega⟩]
    let rs₂ : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩]
    T.minClosedLoopLength = 3 ∧
    T.IsClosedLoop (T.carryPath T.zeroState rs₁) ∧
    T.IsClosedLoop (T.carryPath T.zeroState rs₂) ∧
    (T.carryPath T.zeroState rs₁).length = T.minClosedLoopLength ∧
    (T.carryPath T.zeroState rs₂).length = T.minClosedLoopLength ∧
    T.carryPath T.zeroState rs₁ ≠ T.carryPath T.zeroState rs₂ ∧
    (T.carryPath T.zeroState rs₂).map Fin.val = [0, 2, 0] ∧
    Nat.ofDigits 3 (rs₂.map Fin.val) = 2 ∧
    Nat.ofDigits 3 ((T.writeDigits T.zeroState rs₂).map Fin.val) = 8 := by
  let T : MulTransducer 3 := ⟨4, by omega, by omega⟩
  let rs₁ : List (Fin 3) := [⟨1, by omega⟩, ⟨0, by omega⟩]
  let rs₂ : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩]
  have hz : T.zeroState = ⟨0, by decide⟩ := Fin.ext (MulTransducer.val_zeroState T)
  have hmin : T.minClosedLoopLength = 3 := by
    rw [T.corollary_1_repaired (by omega) (by decide)]
    have hlog : Nat.log 3 4 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    change Nat.log 3 4 + 2 = 3
    omega
  have hp1 : T.carryPath T.zeroState rs₁ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] := by
    simp only [rs₁, MulTransducer.carryPath_cons, MulTransducer.carryPath_nil, List.cons.injEq,
      and_true]
    exact ⟨Fin.ext (by simp), Fin.ext (by simp [T]), Fin.ext (by simp [T])⟩
  have hp2 : T.carryPath T.zeroState rs₂ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] := by
    simp only [rs₂, MulTransducer.carryPath_cons, MulTransducer.carryPath_nil, List.cons.injEq,
      and_true]
    exact ⟨Fin.ext (by simp), Fin.ext (by simp [T]), Fin.ext (by simp [T])⟩
  have hloop1 : T.IsClosedLoop (T.carryPath T.zeroState rs₁) := by
    rw [T.isClosedLoop_iff, T.isClosedWalk_iff]
    refine ⟨⟨T.head?_carryPath _ _, ?_, T.isChain_carryPath _ _, ?_⟩, ?_⟩
    · rw [hp1, hz]; rfl
    · rw [hp1, hz]; exact ⟨⟨1, by decide⟩, by simp, by decide⟩
    · rw [hp1]; decide
  have hloop2 : T.IsClosedLoop (T.carryPath T.zeroState rs₂) := by
    rw [T.isClosedLoop_iff, T.isClosedWalk_iff]
    refine ⟨⟨T.head?_carryPath _ _, ?_, T.isChain_carryPath _ _, ?_⟩, ?_⟩
    · rw [hp2, hz]; rfl
    · rw [hp2, hz]; exact ⟨⟨2, by decide⟩, by simp, by decide⟩
    · rw [hp2]; decide
  have hrun2 : T.runCarry T.zeroState rs₂ = T.zeroState := by
    apply Fin.ext
    simp [T, rs₂]
  refine ⟨hmin, hloop1, hloop2, by change _ = T.minClosedLoopLength; rw [hmin]; simp,
    by change _ = T.minClosedLoopLength; rw [hmin]; simp, ?_, ?_, ?_, ?_⟩
  · rw [hp1, hp2]; decide
  · rw [hp2]; simp
  · simp [Nat.ofDigits_cons]
  · rw [T.ofDigits_writeDigits_eq_mul hrun2]; dsimp [T, rs₂]; simp [Nat.ofDigits_cons]

/-- Non-uniqueness witness on `T_{10, 3}` (Section 3 worked example, `main.tex:285-312`):
both `[0, 3, 1, 0]` (`r = 1, w = 10`) and `[0, 6, 2, 0]` (`r = 2, w = 20`) are simple closed loops
of minimum length `4`. -/
public theorem shortest_closed_loop_not_unique_base3_mul10 :
    let T : MulTransducer 3 := ⟨10, by omega, by omega⟩
    let rs₁ : List (Fin 3) := [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let rs₂ : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    T.minClosedLoopLength = 4 ∧
    T.IsClosedLoop (T.carryPath T.zeroState rs₁) ∧
    T.IsClosedLoop (T.carryPath T.zeroState rs₂) ∧
    (T.carryPath T.zeroState rs₁).length = T.minClosedLoopLength ∧
    (T.carryPath T.zeroState rs₂).length = T.minClosedLoopLength ∧
    T.carryPath T.zeroState rs₁ ≠ T.carryPath T.zeroState rs₂ ∧
    (T.carryPath T.zeroState rs₁).map Fin.val = [0, 3, 1, 0] ∧
    (T.carryPath T.zeroState rs₂).map Fin.val = [0, 6, 2, 0] ∧
    Nat.ofDigits 3 (rs₂.map Fin.val) = 2 ∧
    Nat.ofDigits 3 ((T.writeDigits T.zeroState rs₂).map Fin.val) = 20 := by
  let T : MulTransducer 3 := ⟨10, by omega, by omega⟩
  let rs₁ : List (Fin 3) := [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  let rs₂ : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  have hz : T.zeroState = ⟨0, by decide⟩ := Fin.ext (MulTransducer.val_zeroState T)
  have hmin : T.minClosedLoopLength = 4 := by
    rw [T.corollary_1_repaired (by omega) (by decide)]
    have hlog : Nat.log 3 10 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    change Nat.log 3 10 + 2 = 4
    omega
  have hp1 : T.carryPath T.zeroState rs₁ =
      [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] := by
    simp only [rs₁, MulTransducer.carryPath_cons, MulTransducer.carryPath_nil, List.cons.injEq,
      and_true]
    exact ⟨Fin.ext (by simp), Fin.ext (by simp [T]), Fin.ext (by simp [T]), Fin.ext (by simp [T])⟩
  have hp2 : T.carryPath T.zeroState rs₂ =
      [⟨0, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] := by
    simp only [rs₂, MulTransducer.carryPath_cons, MulTransducer.carryPath_nil, List.cons.injEq,
      and_true]
    exact ⟨Fin.ext (by simp), Fin.ext (by simp [T]), Fin.ext (by simp [T]), Fin.ext (by simp [T])⟩
  have hloop1 : T.IsClosedLoop (T.carryPath T.zeroState rs₁) := by
    rw [T.isClosedLoop_iff, T.isClosedWalk_iff]
    refine ⟨⟨T.head?_carryPath _ _, ?_, T.isChain_carryPath _ _, ?_⟩, ?_⟩
    · rw [hp1, hz]; rfl
    · rw [hp1, hz]; exact ⟨⟨3, by decide⟩, by simp, by decide⟩
    · rw [hp1]; decide
  have hloop2 : T.IsClosedLoop (T.carryPath T.zeroState rs₂) := by
    rw [T.isClosedLoop_iff, T.isClosedWalk_iff]
    refine ⟨⟨T.head?_carryPath _ _, ?_, T.isChain_carryPath _ _, ?_⟩, ?_⟩
    · rw [hp2, hz]; rfl
    · rw [hp2, hz]; exact ⟨⟨6, by decide⟩, by simp, by decide⟩
    · rw [hp2]; decide
  have hrun2 : T.runCarry T.zeroState rs₂ = T.zeroState := by
    apply Fin.ext
    simp [T, rs₂]
  refine ⟨hmin, hloop1, hloop2, by change _ = T.minClosedLoopLength; rw [hmin]; simp,
    by change _ = T.minClosedLoopLength; rw [hmin]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp1, hp2]; decide
  · rw [hp1]; simp
  · rw [hp2]; simp
  · simp [Nat.ofDigits_cons]
  · rw [T.ofDigits_writeDigits_eq_mul hrun2]; dsimp [T, rs₂]; simp [Nat.ofDigits_cons]

/-! ### 4. Paper's Worked Examples (Sections 1.1, 1.2, and 3) -/

/-- Section 1.1 Example (`main.tex:65-96`): multiplying `r = 5` by `m = 6` in base `b = 10`
produces carry path `[0, 3, 0]` and write digits `[0, 3]` representing `w = 30`. -/
public theorem example_base10_mul6 :
    let T : MulTransducer 10 := ⟨6, by omega, by omega⟩
    let rs : List (Fin 10) := [⟨5, by omega⟩, ⟨0, by omega⟩]
    let ws : List (Fin 10) := [⟨0, by omega⟩, ⟨3, by omega⟩]
    Cslib.Automata.Transducer.Translates T rs ws ∧
    (T.carryPath T.zeroState rs).map Fin.val = [0, 3, 0] ∧
    Nat.ofDigits 10 (rs.map Fin.val) = 5 ∧
    Nat.ofDigits 10 (ws.map Fin.val) = 30 := by
  let T : MulTransducer 10 := ⟨6, by omega, by omega⟩
  let rs : List (Fin 10) := [⟨5, by omega⟩, ⟨0, by omega⟩]
  let ws : List (Fin 10) := [⟨0, by omega⟩, ⟨3, by omega⟩]
  have hws : ws = T.writeDigits T.zeroState rs := by
    simp only [rs, ws, MulTransducer.writeDigits_cons, MulTransducer.writeDigits_nil,
      List.cons.injEq, and_true]
    exact ⟨Fin.ext (by simp [T]), Fin.ext (by simp [T])⟩
  have hrc : T.runCarry T.zeroState rs = T.zeroState := by
    apply Fin.ext
    simp [T, rs]
  refine ⟨(T.translates_iff rs ws).2 ⟨hws, hrc⟩, ?_,
    by simp [Nat.ofDigits_cons], by simp [Nat.ofDigits_cons]⟩
  simp

/-- Section 1.2 Base 3 Example (`main.tex:122-161`): multiplying `r = [202]_3 = 20` by `m = 4`
in base `b = 3` produces carry path `[0, 2, 0, 2, 0]` and write digits `[2, 2, 2, 2]` representing
`w = [2222]_3 = 80`. -/
public theorem example_base3_mul4 :
    let T : MulTransducer 3 := ⟨4, by omega, by omega⟩
    let rs : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]
    let ws : List (Fin 3) := [⟨2, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩]
    Cslib.Automata.Transducer.Translates T rs ws ∧
    (T.carryPath T.zeroState rs).map Fin.val = [0, 2, 0, 2, 0] ∧
    Nat.ofDigits 3 (rs.map Fin.val) = 20 ∧
    Nat.ofDigits 3 (ws.map Fin.val) = 80 := by
  let T : MulTransducer 3 := ⟨4, by omega, by omega⟩
  let rs : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]
  let ws : List (Fin 3) := [⟨2, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩]
  have hws : ws = T.writeDigits T.zeroState rs := by
    simp only [rs, ws, MulTransducer.writeDigits_cons, MulTransducer.writeDigits_nil,
      List.cons.injEq, and_true]
    exact ⟨Fin.ext (by simp [T]), Fin.ext (by simp [T]),
      Fin.ext (by simp [T]), Fin.ext (by simp [T])⟩
  have hrc : T.runCarry T.zeroState rs = T.zeroState := by
    apply Fin.ext
    simp [T, rs]
  refine ⟨(T.translates_iff rs ws).2 ⟨hws, hrc⟩, ?_,
    by simp [Nat.ofDigits_cons], by simp [Nat.ofDigits_cons]⟩
  simp

/-- Section 3 Worked Example (`main.tex:285-312`): for `T_{10, 3}`, the canonical shortest closed
loop has read `[1, 0, 0]` (`r = 1`), carry path `[0, 3, 1, 0]` (length `4`), and write digits
`[1, 0, 1]` representing `w = [101]_3 = 10`. -/
public theorem example_base3_mul10 :
    let T : MulTransducer 3 := ⟨10, by omega, by omega⟩
    let rs : List (Fin 3) := [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let ws : List (Fin 3) := [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
    Cslib.Automata.Transducer.Translates T rs ws ∧
    (T.carryPath T.zeroState rs).map Fin.val = [0, 3, 1, 0] ∧
    Nat.ofDigits 3 (rs.map Fin.val) = 1 ∧
    Nat.ofDigits 3 (ws.map Fin.val) = 10 ∧
    T.minClosedLoopLength = 4 := by
  let T : MulTransducer 3 := ⟨10, by omega, by omega⟩
  let rs : List (Fin 3) := [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  let ws : List (Fin 3) := [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
  have hws : ws = T.writeDigits T.zeroState rs := by
    simp only [rs, ws, MulTransducer.writeDigits_cons, MulTransducer.writeDigits_nil,
      List.cons.injEq, and_true]
    exact ⟨Fin.ext (by simp [T]), Fin.ext (by simp [T]), Fin.ext (by simp [T])⟩
  have hrc : T.runCarry T.zeroState rs = T.zeroState := by
    apply Fin.ext
    simp [T, rs]
  have hmin : T.minClosedLoopLength = 4 := shortest_closed_loop_not_unique_base3_mul10.1
  refine ⟨(T.translates_iff rs ws).2 ⟨hws, hrc⟩, ?_,
    by simp [Nat.ofDigits_cons], by simp [Nat.ofDigits_cons], hmin⟩
  simp

/-! ### 5. Joint Non-Vacuity Witness on Non-Degenerate Intended-Domain Objects -/

/-- Joint non-vacuity witness showing that all hypotheses of `conjecture_1_repaired`,
`theorem_1_repaired`, `corollary_1_repaired`, and `corollary_2_range`/`corollary_2_card` are
simultaneously satisfied on the non-degenerate transducer `T_{10, 3}` with `n = 3`. -/
public theorem nonvacuity_main_results :
    ∃ (b n : ℕ) (T : MulTransducer b) (hb : 2 ≤ b),
      b ≤ T.multiplier ∧ 3 ≤ n ∧
      T.IsClosedLoop (T.carryPath T.zeroState (T.canonicalReadDigits hb)) ∧
      T.minClosedLoopLength = n + 1 ∧
      b ^ (n - 1) ≤ T.multiplier ∧ T.multiplier ≤ b ^ n - 1 ∧
      (Finset.Icc (b ^ (n - 1)) (b ^ n - 1)).card = 18 := by
  let T : MulTransducer 3 := ⟨10, by omega, by omega⟩
  refine ⟨3, 3, T, by omega, by decide, by omega,
    T.isClosedLoop_canonicalCarryPath (by omega) (by decide),
    example_base3_mul10.2.2.2.2, by norm_num [T], by norm_num [T], ?_⟩
  rw [MulTransducer.corollary_2_finset_card (by omega) (by omega)]
  norm_num

end Papers.arxiv_2306_14904
