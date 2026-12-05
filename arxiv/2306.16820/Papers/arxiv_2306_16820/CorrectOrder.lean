module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi--Qiang Chen, Yuchen Ding, Xiaodong Lü,
   Yuhan Zhang, "Correct order on some certain weighted representation functions",
   arXiv:2306.16820, https://arxiv.org/abs/2306.16820, DOI: https://doi.org/10.5802/crmath.573.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2306_16820.BlockLowerBound
public import Papers.arxiv_2306_16820.CanonicalBenchmark

/-!
# Correct Order of Magnitude for Balanced Weighted Representation Functions

This module synthesizes the main asymptotic lower-bound theorem and its consequences for the
`(1, k)`-weighted representation count `Set.weightedRepCount A 1 k n` of balanced partitions
`A ∈ Set.equalWeightedRepSet k` (`k ≥ 2`), formalizing Shi--Qiang Chen, Yuchen Ding, Xiaodong Lü,
and Yuhan Zhang, *Correct order on some certain weighted representation functions*
(`arXiv:2306.16820`, `main.tex`) under standard Lean axioms:

1. **Positive linear asymptotic lower density**: for every integer `k ≥ 2` and
   every `A ∈ Set.equalWeightedRepSet k`, combining the alternating half-open block decomposition,
   Qu's odd multiplicative dilation-shift property, an odd power threshold `k ^ g`, and the
   three-case block decomposition estimate yields
   `0 < liminf_{n → ∞} (A.weightedRepCount 1 k n : ℝ) / n`, equivalently `∃ c > 0` such that
   `c * n ≤ A.weightedRepCount 1 k n` eventually, and hence the two-sided sharp order of magnitude
   `0 < liminf (r_{1, k}(A, n) / n) ≤ limsup (r_{1, k}(A, n) / n) ≤ 1 / k`.
2. **Chen's logarithmic bound and Yang--Chen's divergence problem**: from the
   eventual linear lower bound, `(A.weightedRepCount 1 k n : ℝ) / Real.log n → ∞` in `ℝ` and its
   `EReal`-valued `liminf` equals `⊤ > 0` (avoiding `ConditionallyCompleteLinearOrder` unbounded
   `sSup` defaults on `ℝ`), while `A.weightedRepCount 1 k n → ∞` in `ℕ`, eventually
   `1 ≤ r_{1, k}(A, n)`, and `liminf_{n → ∞} (r_{1, k}(A, n) : EReal) = ⊤`.
3. **Intended-domain joint non-vacuity, explicit closed-form bound, and WLOG counterexample**:
   evaluating the even-offset block lower bound on the constructive benchmark
   `Set.canonicalEqualWeightedRep k` (`k ≥ 2`) with block sequence `canonicalWeightedBlock k`,
   period `a = 1`, even offset `i₀ = 2`, and odd exponent `g = 7` produces the explicit eventual
   linear lower bound `n / (k ^ 6 * (k + 1) * (k ^ 7 + 2)) - (k ^ 7 + 1) ≤ r_{1, k}(A_k, n)`, a
   joint intended-domain witness bundling membership in `Ψ_k`, infiniteness, co-infiniteness,
   positive `liminf`, and the sharpened `1 / (2 * k)` `limsup` bound, and a concrete `k = 2`
   counterexample to the proof-internal `i₀ = 0` / `A \ [0, t_{i₀})` reduction.

## Main declarations

In `namespace Papers.arxiv_2306_16820`:

- `pos_liminf_weightedRepCount_one_left_div_of_mem_equalWeightedRepSet`: main positive linear
  `liminf` theorem for `A ∈ Set.equalWeightedRepSet k` (`2 ≤ k`).
- `exists_pos_eventually_le_weightedRepCount_of_mem_equalWeightedRepSet`: eventual linear lower
  bound `c * n ≤ A.weightedRepCount 1 k n` (`c > 0`) for `A ∈ Set.equalWeightedRepSet k` (`2 ≤ k`).
- `liminf_le_limsup_weightedRepCount_one_left_div`: boundedness-verified comparison
  `liminf (r_{1, k}(A, n) / n) ≤ limsup (r_{1, k}(A, n) / n)` for `1 ≤ k`.
- `correct_order_weightedRepCount_of_mem_equalWeightedRepSet`: two-sided correct-order sandwich
  `0 < liminf ≤ limsup ≤ 1 / k` for `A ∈ Set.equalWeightedRepSet k` (`2 ≤ k`).
- `tendsto_weightedRepCount_div_log_atTop_of_mem_equalWeightedRepSet`,
  `liminf_ereal_weightedRepCount_div_log_eq_top_of_mem_equalWeightedRepSet`,
  `pos_liminf_ereal_weightedRepCount_div_log_of_mem_equalWeightedRepSet`: Chen's logarithmic ratio
  divergence in `ℝ` and `EReal`.
- `tendsto_weightedRepCount_atTop_of_mem_equalWeightedRepSet`,
  `eventually_one_le_weightedRepCount_of_mem_equalWeightedRepSet`,
  `liminf_ereal_weightedRepCount_eq_top_of_mem_equalWeightedRepSet`: Yang--Chen's problem and Qu's
  divergence theorem.
- `eventually_canonicalEqualWeightedRep_weightedRepCount_ge_linear`,
  `canonicalEqualWeightedRep_joint_correct_order`,
  `canonicalEqualWeightedRep_two_wlog_counterexample`: explicit closed-form linear lower bound,
  joint intended-domain non-vacuity witness, and concrete `k = 2` WLOG counterexample.

## Source correspondence

Corresponds to the Abstract, Section 1, and Section 2 of `main.tex`
(`arXiv:2306.16820`):

- `\label{thm1}` (Abstract line 122, Section 1 lines 158–161, Section 2 lines 179–249):
  `pos_liminf_weightedRepCount_one_left_div_of_mem_equalWeightedRepSet`,
  `exists_pos_eventually_le_weightedRepCount_of_mem_equalWeightedRepSet`.
- Correct-order magnitude comparison (Abstract lines 122–123, Section 1 lines 162–167):
  `liminf_le_limsup_weightedRepCount_one_left_div`,
  `correct_order_weightedRepCount_of_mem_equalWeightedRepSet`.
- Chen's logarithmic lower bound (Abstract line 120, Section 1 lines 155–156):
  `tendsto_weightedRepCount_div_log_atTop_of_mem_equalWeightedRepSet`,
  `liminf_ereal_weightedRepCount_div_log_eq_top_of_mem_equalWeightedRepSet`,
  `pos_liminf_ereal_weightedRepCount_div_log_of_mem_equalWeightedRepSet`.
- `\label{problem1}` and Qu's divergence theorem (Abstract lines 118–119, Section 1 lines 150–154):
  `tendsto_weightedRepCount_atTop_of_mem_equalWeightedRepSet`,
  `eventually_one_le_weightedRepCount_of_mem_equalWeightedRepSet`,
  `liminf_ereal_weightedRepCount_eq_top_of_mem_equalWeightedRepSet`.
- Intended-domain benchmark verification and Section 2 WLOG counterexample:
  `eventually_canonicalEqualWeightedRep_weightedRepCount_ge_linear`,
  `canonicalEqualWeightedRep_joint_correct_order`,
  `canonicalEqualWeightedRep_two_wlog_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for `canonicalEqualWeightedRep_two_wlog_counterexample`.
-/

public section

namespace Papers.arxiv_2306_16820

open Set

/-! ### 1. Main linear lower-density theorem and correct order of magnitude -/

section MainTheorem

/-- For every integer `k ≥ 2` and every balanced set `A ∈ Set.equalWeightedRepSet k`, the
`(1, k)`-weighted representation count has strictly positive lower asymptotic density:
`0 < liminf_{n → ∞} (A.weightedRepCount 1 k n : ℝ) / n`. -/
theorem pos_liminf_weightedRepCount_one_left_div_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    0 < Filter.liminf (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop := by
  obtain ⟨t, ht, hAt⟩ := exists_strictMono_iUnion_Ico_of_mem_equalWeightedRepSet hk hA
  obtain ⟨a, i₀, ha, ha_pos, hshift⟩ :=
    exists_odd_shift_eq_mul_of_mem_equalWeightedRepSet hk hA ht hAt
  obtain ⟨g, hg, hT⟩ := exists_odd_pow_gt hk (4 * (t (2 * i₀ + a + 2) - t (2 * i₀)))
  have hev := eventually_weightedRepCount_ge_linear_of_eventually_block_mul
    hk hA ht hAt ha hshift hg hT
  let D : ℕ := k ^ 5 * t (2 * i₀ + a) * (k ^ g + 2)
  have ht_pos : 0 < t (2 * i₀ + a) := (Nat.zero_le (t 0)).trans_lt (ht (by omega))
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) ht_pos) (by omega)
  have hc_pos : (0 : ℝ) < 1 / (D : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hD_pos)
  refine pos_liminf_weightedRepCount_one_left_div_of_eventually_ge
    (C := ((k ^ g + 1 : ℕ) : ℝ)) hc_pos (hev.mono fun n hn ↦ ?_)
  rwa [one_div_mul_eq_div]

/-- For every integer `k ≥ 2` and every balanced set `A ∈ Set.equalWeightedRepSet k`, there exists
a real constant `c > 0` such that `c * n ≤ A.weightedRepCount 1 k n` for all sufficiently large
natural numbers `n`. -/
theorem exists_pos_eventually_le_weightedRepCount_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ≤ (A.weightedRepCount 1 k n : ℝ) :=
  exists_pos_eventually_le_of_pos_liminf_weightedRepCount_one_left_div
    (pos_liminf_weightedRepCount_one_left_div_of_mem_equalWeightedRepSet hk hA)

/-- For any subset `A ⊆ ℕ` and any integer `k ≥ 1`, the lower limit of
`(A.weightedRepCount 1 k n : ℝ) / n` does not exceed its upper limit. -/
theorem liminf_le_limsup_weightedRepCount_one_left_div (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Filter.liminf (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop :=
  Filter.liminf_le_limsup (isBoundedUnder_le_weightedRepCount_one_left_div A hk)
    (isBoundedUnder_ge_weightedRepCount_one_left_div A k)

/-- **Two-sided correct order of magnitude**: for every integer `k ≥ 2` and every balanced set
`A ∈ Set.equalWeightedRepSet k`, the normalized representation count
`(A.weightedRepCount 1 k n : ℝ) / n` satisfies `0 < liminf ≤ limsup ≤ 1 / k`. -/
theorem correct_order_weightedRepCount_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    0 < Filter.liminf (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop ≤
        1 / (k : ℝ) :=
  ⟨pos_liminf_weightedRepCount_one_left_div_of_mem_equalWeightedRepSet hk hA,
    liminf_le_limsup_weightedRepCount_one_left_div A (by omega),
    limsup_weightedRepCount_one_left_div_le A (by omega)⟩

end MainTheorem

/-! ### 2. Chen's logarithmic ratio bound and Yang–Chen's divergence problem -/

section LogarithmicAndDivergence

private lemma liminf_ereal_coe_eq_top_of_tendsto_atTop {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.liminf (fun n : ℕ ↦ (f n : EReal)) Filter.atTop = ⊤ := by
  have hle : ∀ y : ℝ, (y : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (f n : EReal)) Filter.atTop :=
    fun y ↦ Filter.le_liminf_of_le (h := (hf.eventually_ge_atTop y).mono fun _ hn ↦
      EReal.coe_le_coe_iff.mpr hn)
  generalize hL : Filter.liminf (fun n : ℕ ↦ (f n : EReal)) Filter.atTop = L at hle
  induction L using EReal.rec with
  | bot => exact absurd (hle 0) (by simp)
  | coe r => linarith [EReal.coe_le_coe_iff.mp (hle (r + 1))]
  | top => rfl

/-- For every integer `k ≥ 2` and every balanced set `A ∈ Set.equalWeightedRepSet k`, the
logarithmically normalized representation count `(A.weightedRepCount 1 k n : ℝ) / Real.log n`
tends to `+∞` as `n → ∞`. -/
theorem tendsto_weightedRepCount_div_log_atTop_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    Filter.Tendsto
      (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  obtain ⟨c, hc, hev⟩ := exists_pos_eventually_le_weightedRepCount_of_mem_equalWeightedRepSet hk hA
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((2 * B / c) ^ 2)
  refine Filter.eventually_atTop.mpr ⟨max (max N₀ N₁) 2, fun n hn ↦ ?_⟩
  have hn0_le : N₀ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn1_le : N₁ ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 := Real.log_sqrt hn_pos.le
    have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hsqrt_ge : 2 * B / c ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (hN₁.trans (by exact_mod_cast hn1_le))
  have hB_le : B ≤ (c / 2) * Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (half_pos hc).le
    have hc_ne : c ≠ 0 := hc.ne'
    have hcancel : (c / 2) * (2 * B / c) = B := by field_simp
    rwa [hcancel] at hmul
  have hdiv_ge : (c / 2) * Real.sqrt (n : ℝ) ≤
      (A.weightedRepCount 1 k n : ℝ) / Real.log (n : ℝ) := by
    calc (c / 2) * Real.sqrt (n : ℝ)
        = (c * (n : ℝ)) / (2 * Real.sqrt (n : ℝ)) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          have hne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
          field_simp
          linarith
      _ ≤ (c * (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
      _ ≤ (A.weightedRepCount 1 k n : ℝ) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (hN₀ n hn0_le) hlog_pos.le
  exact hB_le.trans hdiv_ge

/-- For every integer `k ≥ 2` and every balanced set `A ∈ Set.equalWeightedRepSet k`, the
`EReal`-valued lower limit of `(A.weightedRepCount 1 k n : ℝ) / Real.log n` equals `⊤`. -/
theorem liminf_ereal_weightedRepCount_div_log_eq_top_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    Filter.liminf
      (fun n : ℕ ↦ (((A.weightedRepCount 1 k n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
      Filter.atTop = ⊤ :=
  liminf_ereal_coe_eq_top_of_tendsto_atTop
    (tendsto_weightedRepCount_div_log_atTop_of_mem_equalWeightedRepSet hk hA)

/-- **Chen's logarithmic lower-bound theorem**: for every integer `k ≥ 2` and every balanced set
`A ∈ Set.equalWeightedRepSet k`, the `EReal`-valued lower limit of
`(A.weightedRepCount 1 k n : ℝ) / Real.log n` is strictly positive. -/
theorem pos_liminf_ereal_weightedRepCount_div_log_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    (0 : EReal) < Filter.liminf
      (fun n : ℕ ↦ (((A.weightedRepCount 1 k n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
      Filter.atTop := by
  rw [liminf_ereal_weightedRepCount_div_log_eq_top_of_mem_equalWeightedRepSet hk hA]
  exact EReal.zero_lt_top

/-- **Affirmative resolution of the Yang–Chen divergence question**: for every integer `k ≥ 2` and
every balanced set `A ∈ Set.equalWeightedRepSet k`, `A.weightedRepCount 1 k n` tends to `∞` as
`n → ∞`. -/
theorem tendsto_weightedRepCount_atTop_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    Filter.Tendsto (fun n : ℕ ↦ A.weightedRepCount 1 k n) Filter.atTop Filter.atTop := by
  obtain ⟨c, hc, hev⟩ := exists_pos_eventually_le_weightedRepCount_of_mem_equalWeightedRepSet hk hA
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((b : ℝ) / c)
  refine Filter.eventually_atTop.mpr ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have hmul : (b : ℝ) ≤ (n : ℝ) * c :=
    (div_le_iff₀ hc).mp (hN₁.trans (by exact_mod_cast le_max_right N₀ N₁ |>.trans hn))
  have hle : (b : ℝ) ≤ (A.weightedRepCount 1 k n : ℝ) := by
    linarith [hN₀ n ((le_max_left N₀ N₁).trans hn)]
  exact_mod_cast hle

/-- **Affirmative resolution of the Yang–Chen positivity question**: for every integer `k ≥ 2` and
every balanced set `A ∈ Set.equalWeightedRepSet k`, `1 ≤ A.weightedRepCount 1 k n` holds for all
sufficiently large natural numbers `n`. -/
theorem eventually_one_le_weightedRepCount_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ A.weightedRepCount 1 k n :=
  (tendsto_weightedRepCount_atTop_of_mem_equalWeightedRepSet hk hA).eventually_ge_atTop 1

/-- **Qu's infinite lower-limit theorem**: for every integer `k ≥ 2` and every balanced set
`A ∈ Set.equalWeightedRepSet k`, `liminf_{n → ∞} (A.weightedRepCount 1 k n : EReal) = ⊤`. -/
theorem liminf_ereal_weightedRepCount_eq_top_of_mem_equalWeightedRepSet
    {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    Filter.liminf (fun n : ℕ ↦ (A.weightedRepCount 1 k n : EReal)) Filter.atTop = ⊤ := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_weightedRepCount_atTop_of_mem_equalWeightedRepSet hk hA)
  simpa using liminf_ereal_coe_eq_top_of_tendsto_atTop htend

end LogarithmicAndDivergence

/-! ### 3. Explicit closed-form bound and joint non-vacuity on `Set.canonicalEqualWeightedRep` -/

section CanonicalBenchmarkOrder

/-- Explicit eventual linear lower bound on the `(1, k)`-weighted representation count of the
canonical constructive witness `Set.canonicalEqualWeightedRep k` (`k ≥ 2`): eventually
`n / (k ^ 6 * (k + 1) * (k ^ 7 + 2)) - (k ^ 7 + 1) ≤`
`(Set.canonicalEqualWeightedRep k).weightedRepCount 1 k n`. -/
theorem eventually_canonicalEqualWeightedRep_weightedRepCount_ge_linear {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) / ((k ^ 6 * (k + 1) * (k ^ 7 + 2) : ℕ) : ℝ) - ((k ^ 7 + 1 : ℕ) : ℝ) ≤
        ((Set.canonicalEqualWeightedRep k).weightedRepCount 1 k n : ℝ) := by
  have hT : 4 * (canonicalWeightedBlock k (2 + 1 + 2) - canonicalWeightedBlock k 2) <
      k ^ 7 := by
    change 4 * (canonicalWeightedBlock k (3 + 2) - canonicalWeightedBlock k (0 + 2)) < k ^ 7
    simp only [canonicalWeightedBlock_add_two, pow_zero, one_mul]
    have hk2 : 4 ≤ k ^ 2 := by simpa using Nat.pow_le_pow_left hk 2
    have hk1_lt : k + 1 < k ^ 2 := by
      have h2k : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
      rw [sq]
      omega
    calc 4 * (k ^ 3 * (k + 1) - (k + 1))
        ≤ 4 * (k ^ 3 * (k + 1)) := Nat.mul_le_mul_left 4 (Nat.sub_le _ _)
      _ ≤ k ^ 2 * (k ^ 3 * (k + 1)) := Nat.mul_le_mul_right _ hk2
      _ = k ^ 5 * (k + 1) := by ring
      _ < k ^ 5 * k ^ 2 := Nat.mul_lt_mul_of_pos_left hk1_lt (Nat.pow_pos (by omega))
      _ = k ^ 7 := by ring
  have hev := eventually_weightedRepCount_ge_linear_of_even_block_mul (i₀ := 2) (g := 7) hk
    (canonicalEqualWeightedRep_mem_equalWeightedRepSet hk)
    (strictMono_canonicalWeightedBlock hk)
    (canonicalEqualWeightedRep_eq_iUnion_canonicalWeightedBlock hk)
    odd_one ⟨1, rfl⟩ (fun i hi ↦ canonicalWeightedBlock_add_one k hi) ⟨3, rfl⟩ hT
  have hden : k ^ 5 * canonicalWeightedBlock k (2 + 1) * (k ^ 7 + 2) =
      k ^ 6 * (k + 1) * (k ^ 7 + 2) := by
    change k ^ 5 * canonicalWeightedBlock k (1 + 2) * (k ^ 7 + 2) =
      k ^ 6 * (k + 1) * (k ^ 7 + 2)
    simp only [canonicalWeightedBlock_add_two, pow_one]
    ring
  rwa [hden] at hev

/-- Joint intended-domain non-vacuity witness on `Set.canonicalEqualWeightedRep k` (`k ≥ 2`),
simultaneously certifying membership in `Set.equalWeightedRepSet k`, infiniteness, co-infiniteness,
strictly positive asymptotic lower density, and the sharpened `1 / (2 * k)` upper density bound. -/
theorem canonicalEqualWeightedRep_joint_correct_order {k : ℕ} (hk : 2 ≤ k) :
    Set.canonicalEqualWeightedRep k ∈ Set.equalWeightedRepSet k ∧
      (Set.canonicalEqualWeightedRep k).Infinite ∧
      (Set.canonicalEqualWeightedRep k)ᶜ.Infinite ∧
      0 < Filter.liminf
        (fun n : ℕ ↦ ((Set.canonicalEqualWeightedRep k).weightedRepCount 1 k n : ℝ) / (n : ℝ))
        Filter.atTop ∧
      Filter.limsup
        (fun n : ℕ ↦ ((Set.canonicalEqualWeightedRep k).weightedRepCount 1 k n : ℝ) / (n : ℝ))
        Filter.atTop ≤ 1 / (2 * (k : ℝ)) := by
  have hmem := canonicalEqualWeightedRep_mem_equalWeightedRepSet hk
  exact ⟨hmem,
    infinite_of_mem_equalWeightedRepSet hk hmem,
    infinite_compl_of_mem_equalWeightedRepSet hk hmem,
    pos_liminf_weightedRepCount_one_left_div_of_mem_equalWeightedRepSet hk hmem,
    limsup_weightedRepCount_one_left_div_le_one_div_two_mul (by omega) hmem⟩

/-- Concrete counterexample on `k = 2` and `A = Set.canonicalEqualWeightedRep 2` with block
endpoints `t = canonicalWeightedBlock 2` (`a = 1`, `i₀ = 2`), demonstrating simultaneously that
`A ∈ Set.equalWeightedRepSet 2`, `t (i + 1) = 2 * t i` holds for all `i ≥ 2`, `t (i + 1) = 2 * t i`
fails globally from `i = 0`, and every prefix truncation `A \ [0, t i₀)` (`2 ≤ i₀`) leaves
`Set.equalWeightedRepSet 2`. -/
theorem canonicalEqualWeightedRep_two_wlog_counterexample :
    Set.canonicalEqualWeightedRep 2 ∈ Set.equalWeightedRepSet 2 ∧
      StrictMono (canonicalWeightedBlock 2) ∧
      Set.canonicalEqualWeightedRep 2 =
        ⋃ i : ℕ, Set.Ico (canonicalWeightedBlock 2 (2 * i))
          (canonicalWeightedBlock 2 (2 * i + 1)) ∧
      (∀ i : ℕ, 2 ≤ i → canonicalWeightedBlock 2 (i + 1) = 2 * canonicalWeightedBlock 2 i) ∧
      ¬ (∀ i : ℕ, canonicalWeightedBlock 2 (i + 1) = 2 * canonicalWeightedBlock 2 i) ∧
      ∀ i₀ : ℕ, 2 ≤ i₀ →
        Set.canonicalEqualWeightedRep 2 \ Set.Ico 0 (canonicalWeightedBlock 2 i₀) ∉
          Set.equalWeightedRepSet 2 := by
  have hk : 2 ≤ 2 := le_rfl
  have hmem := canonicalEqualWeightedRep_mem_equalWeightedRepSet hk
  have ht := strictMono_canonicalWeightedBlock hk
  have hAt := canonicalEqualWeightedRep_eq_iUnion_canonicalWeightedBlock hk
  have hshift : ∀ i : ℕ, 2 ≤ i →
      canonicalWeightedBlock 2 (i + 1) = 2 * canonicalWeightedBlock 2 i :=
    fun _ hi ↦ canonicalWeightedBlock_add_one 2 hi
  refine ⟨hmem, ht, hAt, hshift,
    not_forall_block_mul_of_mem_equalWeightedRepSet hk hmem ht hAt odd_one, fun i₀ hi₀ ↦ ?_⟩
  exact diff_Ico_zero_notMem_equalWeightedRepSet_of_eventually_block_mul hk ht hAt odd_one
    fun i hi ↦ hshift i (hi₀.trans hi)

end CanonicalBenchmarkOrder

end Papers.arxiv_2306_16820
