module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro C. S. Costa, Dong An, Ryan Babbush,
   Dominic Berry, "The discrete adiabatic quantum linear system solver has lower constant
   factors than the randomized adiabatic solver", arXiv:2312.07690,
   https://arxiv.org/abs/2312.07690, DOI: https://doi.org/10.22331/q-2025-10-20-1887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eigenstate Filtering Error and Complexity Analysis (Section 4 of arXiv:2312.07690)

Formalization of the analytical error-conversion, repetition, and filtering complexity
derivations in Section 4 (`sec:filter`, L490–553) of Costa, An, Babbush, and Berry,
`arXiv:2312.07690`:

* Bijection between 2-norm error `Δ` and infidelity `δ` on phase-aligned unit quantum states:
  `δ = Δ² - Δ⁴ / 4` (L495) and `Δ = √(2 - 2 √(1 - δ))` (L530).
* Repetition series identity `∑ (n + 1) r^n = (1 - r)^{-2}` (L512) versus the exact geometric
  expected repetition count `∑ (n + 1) (1 - r) r^n = (1 - r)^{-1} ≤ (1 - r)^{-2}`, together with
  a concrete discrepancy witness at `r = 1 / 2`.
* Filtering and total complexity expressions `eq:complex` (L528) and `eq:complex2` (L534),
  the half-cost failure identity (L518–519), and `κ`-factorization (L531).
* Geometric-sum derivation of the post-filter fidelity bound
  `f ≥ (1 - δ) / (1 - δ + δ ε_f²)` (L545), exact inversion for `ε_f` (L549), sharp proof of
  the 2-norm error bound `ε ≤ ε_f` for `δ ≤ 1 / 2`, and counterexample showing `ε > ε_f` when
  `δ > 1 / 2` (documenting the reversed inequality typo in L497).
-/

public section

namespace Papers.arxiv_2312_07690

open Real

/-! ### 2-Norm Error and Infidelity Bijection (L495, L530) -/

/-- Infidelity error `δ = Δ² - Δ⁴ / 4` in terms of the 2-norm error `Δ` (L495). -/
noncomputable def infidelityOfTwoNorm (Δ : ℝ) : ℝ :=
  Δ ^ 2 - Δ ^ 4 / 4

/-- 2-norm error `Δ = √(2 - 2 √(1 - δ))` in terms of the infidelity `δ` (L530). -/
noncomputable def twoNormOfInfidelity (δ : ℝ) : ℝ :=
  Real.sqrt (2 - 2 * Real.sqrt (1 - δ))

private lemma norm_sub_sq_unit_phaseAligned {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - x‖ ^ 2 = 2 - 2 * (@inner ℂ _ _ x y).re := by
  rw [norm_sub_sq (𝕜 := ℂ) y x, hx, hy]
  have hre : RCLike.re (@inner ℂ _ _ y x) = (@inner ℂ _ _ x y).re := by
    rw [← inner_conj_symm]
    exact Complex.conj_re (@inner ℂ _ _ x y)
  rw [hre]
  ring

/-- For phase-aligned unit vectors `x, y` (`‖x‖ = ‖y‖ = 1`, `⟨x|y⟩ ∈ ℝ≥0`), the 2-norm
distance `‖y - x‖` equals `twoNormOfInfidelity (1 - ‖⟨x|y⟩‖²)` (L530). -/
theorem norm_sub_eq_twoNormOfInfidelity {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (him : (@inner ℂ _ _ x y).im = 0) (hre : 0 ≤ (@inner ℂ _ _ x y).re) :
    ‖y - x‖ = twoNormOfInfidelity (1 - ‖@inner ℂ _ _ x y‖ ^ 2) := by
  have hnorm_inner : ‖@inner ℂ _ _ x y‖ = (@inner ℂ _ _ x y).re := by
    have hcomplex : @inner ℂ _ _ x y = ((@inner ℂ _ _ x y).re : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (by simpa using him)
    conv_lhs => rw [hcomplex]
    rw [Complex.norm_real, Real.norm_of_nonneg hre]
  have hre_le : (@inner ℂ _ _ x y).re ≤ 1 := by
    rw [← hnorm_inner]
    calc
      ‖@inner ℂ _ _ x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
      _ = 1 := by rw [hx, hy, mul_one]
  have hsq_inner : 1 - (1 - ‖@inner ℂ _ _ x y‖ ^ 2) = (@inner ℂ _ _ x y).re ^ 2 := by
    rw [hnorm_inner]; ring
  have hsq := norm_sub_sq_unit_phaseAligned hx hy
  rw [twoNormOfInfidelity, hsq_inner, Real.sqrt_sq hre]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [hsq, Real.sq_sqrt (by linarith)])

/-- For phase-aligned unit vectors `x, y` (`‖x‖ = ‖y‖ = 1`, `⟨x|y⟩ ∈ ℝ≥0`), the infidelity
`δ = 1 - ‖⟨x|y⟩‖²` satisfies `δ = Δ² - Δ⁴ / 4` where `Δ = ‖y - x‖` (L495). -/
theorem infidelity_eq_infidelityOfTwoNorm {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (him : (@inner ℂ _ _ x y).im = 0) (hre : 0 ≤ (@inner ℂ _ _ x y).re) :
    1 - ‖@inner ℂ _ _ x y‖ ^ 2 = infidelityOfTwoNorm ‖y - x‖ := by
  have hnorm_inner : ‖@inner ℂ _ _ x y‖ = (@inner ℂ _ _ x y).re := by
    have hcomplex : @inner ℂ _ _ x y = ((@inner ℂ _ _ x y).re : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (by simpa using him)
    conv_lhs => rw [hcomplex]
    rw [Complex.norm_real, Real.norm_of_nonneg hre]
  have hsq := norm_sub_sq_unit_phaseAligned hx hy
  rw [infidelityOfTwoNorm, hnorm_inner]
  have h4 : ‖y - x‖ ^ 4 = (‖y - x‖ ^ 2) ^ 2 := by ring
  rw [h4, hsq]
  ring

/-- Left inverse: `infidelityOfTwoNorm (twoNormOfInfidelity δ) = δ` for `δ ∈ [0, 1]` (L530). -/
theorem infidelityOfTwoNorm_twoNormOfInfidelity {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    infidelityOfTwoNorm (twoNormOfInfidelity δ) = δ := by
  have hsqrt_le : Real.sqrt (1 - δ) ≤ 1 := by
    calc
      Real.sqrt (1 - δ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hsub_nonneg : 0 ≤ 2 - 2 * Real.sqrt (1 - δ) := by linarith
  have hsq : twoNormOfInfidelity δ ^ 2 = 2 - 2 * Real.sqrt (1 - δ) :=
    Real.sq_sqrt hsub_nonneg
  have h4 : twoNormOfInfidelity δ ^ 4 = (twoNormOfInfidelity δ ^ 2) ^ 2 := by ring
  rw [infidelityOfTwoNorm, h4, hsq]
  have hsq1 : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  nlinarith

/-- Right inverse: `twoNormOfInfidelity (infidelityOfTwoNorm Δ) = Δ` for `Δ ∈ [0, √2]` (L530). -/
theorem twoNormOfInfidelity_infidelityOfTwoNorm {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ Real.sqrt 2) :
    twoNormOfInfidelity (infidelityOfTwoNorm Δ) = Δ := by
  have hΔ2 : Δ ^ 2 ≤ 2 := by
    calc
      Δ ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ hΔ0 hΔ1 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hfac : 1 - infidelityOfTwoNorm Δ = (1 - Δ ^ 2 / 2) ^ 2 := by
    rw [infidelityOfTwoNorm]; ring
  rw [twoNormOfInfidelity, hfac, Real.sqrt_sq (by linarith : 0 ≤ 1 - Δ ^ 2 / 2)]
  have h2 : 2 - 2 * (1 - Δ ^ 2 / 2) = Δ ^ 2 := by ring
  rw [h2, Real.sqrt_sq hΔ0]

/-! ### Repetition Series and Geometric Expected Repetitions (L501–513) -/

/-- **Unnormalized repetition series identity** (L512): for `|r| < 1`,
`∑_{n=0}^∞ (n + 1) r^n = 1 / (1 - r)²`. -/
theorem hasSum_paper_repetition_series {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) (1 / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs] using hr
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have hsum := h1.add h2
  have hfn : (fun n : ℕ ↦ (n : ℝ) * r ^ n + r ^ n) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n := by
    funext n; push_cast; ring
  rw [hfn] at hsum
  convert hsum using 1
  have hne : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  field_simp [hne]
  ring

/-- **Exact geometric expected repetitions**: if each round fails independently with probability
`r ∈ [0, 1)` and terminates with probability `1 - r`, then the expected number of rounds is
`∑_{n=0}^∞ (n + 1) (1 - r) r^n = 1 / (1 - r)`. -/
theorem hasSum_geometric_expected_repetitions {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - r) * r ^ n) (1 / (1 - r)) := by
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h := (hasSum_paper_repetition_series habs).mul_left (1 - r)
  have hfn : (fun n : ℕ ↦ (1 - r) * (((n + 1 : ℕ) : ℝ) * r ^ n)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - r) * r ^ n := by
    funext n; ring
  rw [hfn] at h
  convert h using 1
  have hne : 1 - r ≠ 0 := by linarith
  field_simp [hne]

/-- The paper's unnormalized series `1 / (1 - r)²` upper-bounds the true geometric expected
repetition count `1 / (1 - r)` for all `r ∈ [0, 1)`. -/
theorem geometric_expected_repetitions_le_paper_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 / (1 - r) ≤ 1 / (1 - r) ^ 2 := by
  have hpos : 0 < 1 - r := by linarith
  have hle : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
  exact one_div_le_one_div_of_le (sq_pos_of_pos hpos) hle

/-- **Formalization-note witness (L512 geometric normalization)**: at failure probability `r = 1/2`,
the exact expected number of repetitions `1 / (1 - r) = 2` is strictly smaller than the
unnormalized series value `1 / (1 - r)² = 4` in Eq. (23) (L512). -/
theorem expected_repetitions_strict_lt_paper_series :
    let r : ℝ := 1 / 2
    1 / (1 - r) = 2 ∧ 1 / (1 - r) ^ 2 = 4 ∧ 1 / (1 - r) < 1 / (1 - r) ^ 2 := by
  norm_num

/-! ### Filtering Cost and Total Complexity Identities (L517–536, Eqs. 25–26) -/

/-- Filtering cost expression from Section 4 (L519). -/
noncomputable def filterCostPaper (κ δ εf : ℝ) : ℝ :=
  (1 / 2) * κ * Real.log (2 / εf) * (1 / (1 - δ * (1 - εf ^ 2)) ^ 2 + 1)

/-- Total complexity expression for `O(α κ / Δ)` adiabatic scaling with filter
(Eq. `eq:complex`, L528). -/
noncomputable def qwTotalCostPaper (α κ Δ εf : ℝ) : ℝ :=
  filterCostPaper κ (infidelityOfTwoNorm Δ) εf +
    α * κ / (Δ * (1 - infidelityOfTwoNorm Δ * (1 - εf ^ 2)) ^ 2)

/-- Total complexity expression for `O(β κ / δ)` adiabatic scaling with filter
(Eq. `eq:complex2`, L534). -/
noncomputable def rmTotalCostPaper (β κ δ εf : ℝ) : ℝ :=
  filterCostPaper κ δ εf + β * κ / (δ * (1 - δ * (1 - εf ^ 2)) ^ 2)

/-- Exact algebraic simplification of the filter cost with half-cost failures (L518–519). -/
theorem filterCostPaper_eq_half_failure (κ δ εf : ℝ) :
    κ * Real.log (2 / εf) +
      (1 / 2) * κ * Real.log (2 / εf) * (1 / (1 - δ * (1 - εf ^ 2)) ^ 2 - 1) =
    filterCostPaper κ δ εf := by
  rw [filterCostPaper]
  ring

/-- `κ` factors linearly out of the QW total complexity expression (Eq. `eq:complex`, L531). -/
theorem qwTotalCostPaper_factor_kappa (α κ Δ εf : ℝ) :
    qwTotalCostPaper α κ Δ εf = κ * qwTotalCostPaper α 1 Δ εf := by
  rw [qwTotalCostPaper, qwTotalCostPaper, filterCostPaper, filterCostPaper]
  ring

/-- `κ` factors linearly out of the RM total complexity expression (Eq. `eq:complex2`, L536). -/
theorem rmTotalCostPaper_factor_kappa (β κ δ εf : ℝ) :
    rmTotalCostPaper β κ δ εf = κ * rmTotalCostPaper β 1 δ εf := by
  rw [rmTotalCostPaper, rmTotalCostPaper, filterCostPaper, filterCostPaper]
  ring

/-! ### Post-Filter Fidelity Bound and Filter Parameter Inversion (L497, L543–550) -/

/-- Lower bound `f ≥ (1 - δ) / (1 - δ + δ ε_f²)` on the post-filter fidelity (L545). -/
noncomputable def filteredFidelityBound (δ εf : ℝ) : ℝ :=
  (1 - δ) / (1 - δ + δ * εf ^ 2)

/-- Filter precision parameter `ε_f` solving `ε = √(2 - 2 √f)` for `f = (1-δ)/(1-δ+δε_f²)`
(L549). -/
noncomputable def filterErrorParam (δ ε : ℝ) : ℝ :=
  ε * Real.sqrt ((1 - δ) * (1 - ε ^ 2 / 4)) / ((1 - ε ^ 2 / 2) * Real.sqrt δ)

/-- **Geometric-sum derivation of post-filter fidelity** (L503–509, L545): summing the
acceptance probabilities `(1 - δ) [δ (1 - ε_f²)]^n` of the correct eigenstate across all rounds
yields `(1 - δ) / (1 - δ + δ ε_f²)`. -/
theorem hasSum_filtered_correct_prob {δ εf : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ εf) (hε1 : εf ≤ 1) :
    HasSum (fun n : ℕ ↦ (1 - δ) * (δ * (1 - εf ^ 2)) ^ n) (filteredFidelityBound δ εf) := by
  have hr0 : 0 ≤ δ * (1 - εf ^ 2) := mul_nonneg hδ0 (by nlinarith)
  have hr1 : δ * (1 - εf ^ 2) < 1 := by nlinarith
  have hnorm : ‖δ * (1 - εf ^ 2)‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]; exact hr1
  have h := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (1 - δ)
  convert h using 1
  rw [filteredFidelityBound, div_eq_mul_inv]
  congr 2
  ring

/-- Summing the worst-case wrong-state acceptance probabilities `δ ε_f² [δ (1 - ε_f²)]^n` across
all rounds yields `δ ε_f² / (1 - δ + δ ε_f²)` (L504–509). -/
theorem hasSum_filtered_wrong_prob {δ εf : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ εf) (hε1 : εf ≤ 1) :
    HasSum (fun n : ℕ ↦ (δ * εf ^ 2) * (δ * (1 - εf ^ 2)) ^ n)
      (δ * εf ^ 2 / (1 - δ + δ * εf ^ 2)) := by
  have hr0 : 0 ≤ δ * (1 - εf ^ 2) := mul_nonneg hδ0 (by nlinarith)
  have hr1 : δ * (1 - εf ^ 2) < 1 := by nlinarith
  have hnorm : ‖δ * (1 - εf ^ 2)‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]; exact hr1
  have h := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (δ * εf ^ 2)
  convert h using 1
  rw [div_eq_mul_inv]
  congr 2
  ring

/-- **Exact inversion for `ε_f`** (L545–549): for `0 < δ < 1` and `0 < ε < √2`, setting
`ε_f = filterErrorParam δ ε` yields `√(2 - 2 √f) = ε` where `f = filteredFidelityBound δ ε_f`. -/
theorem twoNormOfInfidelity_filteredFidelityBound_eq {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < Real.sqrt 2) :
    twoNormOfInfidelity (1 - filteredFidelityBound δ (filterErrorParam δ ε)) = ε := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hε2_lt : ε ^ 2 < 2 := by
    calc
      ε ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith) hε1
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hhalf_pos : 0 < 1 - ε ^ 2 / 2 := by linarith
  have hqtr_pos : 0 < 1 - ε ^ 2 / 4 := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hεf_sq : filterErrorParam δ ε ^ 2 =
      ε ^ 2 * ((1 - δ) * (1 - ε ^ 2 / 4)) / ((1 - ε ^ 2 / 2) ^ 2 * δ) := by
    rw [filterErrorParam, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg h1δ_pos.le hqtr_pos.le), Real.sq_sqrt hδ0.le]
  have hf_eq : filteredFidelityBound δ (filterErrorParam δ ε) = (1 - ε ^ 2 / 2) ^ 2 := by
    rw [filteredFidelityBound, hεf_sq]
    have hden_pos : 0 < (1 - ε ^ 2 / 2) ^ 2 * δ := by positivity
    have hsum_pos : 0 < 1 - δ +
        δ * (ε ^ 2 * ((1 - δ) * (1 - ε ^ 2 / 4)) / ((1 - ε ^ 2 / 2) ^ 2 * δ)) := by
      positivity
    rw [div_eq_iff hsum_pos.ne']
    field_simp [hden_pos.ne', hδ0.ne', hhalf_pos.ne']
    ring
  rw [twoNormOfInfidelity, sub_sub_cancel, hf_eq, Real.sqrt_sq hhalf_pos.le]
  have h2 : 2 - 2 * (1 - ε ^ 2 / 2) = ε ^ 2 := by ring
  rw [h2, Real.sqrt_sq hε0.le]

/-- **Sharp post-filter 2-norm error bound** (repaired L497): when `0 ≤ δ ≤ 1 / 2` and `0 ≤ ε_f`,
the post-filter 2-norm error `√(2 - 2 √f)` is upper-bounded by `ε_f`. -/
theorem twoNormOfInfidelity_filteredFidelityBound_le_of_le_half {δ εf : ℝ}
    (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2) (hεf : 0 ≤ εf) :
    twoNormOfInfidelity (1 - filteredFidelityBound δ εf) ≤ εf := by
  by_cases hbig : Real.sqrt 2 ≤ εf
  · refine le_trans ?_ hbig
    rw [twoNormOfInfidelity]
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ Real.sqrt (1 - (1 - filteredFidelityBound δ εf)) := Real.sqrt_nonneg _
    linarith
  · push Not at hbig
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hεf2_lt : εf ^ 2 < 2 := by
      calc
        εf ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith) hbig
        _ = 2 := Real.sq_sqrt (by norm_num)
    have hden_pos : 0 < 1 - δ + δ * εf ^ 2 := by nlinarith
    have hf_le : filteredFidelityBound δ εf ≤ 1 := by
      rw [filteredFidelityBound, div_le_one hden_pos]; nlinarith
    have hsub_nonneg : 0 ≤ 2 - 2 * Real.sqrt (filteredFidelityBound δ εf) := by
      have : Real.sqrt (filteredFidelityBound δ εf) ≤ 1 := by
        calc
          Real.sqrt (filteredFidelityBound δ εf) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hf_le
          _ = 1 := Real.sqrt_one
      linarith
    rw [twoNormOfInfidelity, sub_sub_cancel]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) hεf).mp ?_
    rw [Real.sq_sqrt hsub_nonneg]
    have hhalf_pos : 0 < 1 - εf ^ 2 / 2 := by linarith
    have hsq_le : (1 - εf ^ 2 / 2) ^ 2 ≤ filteredFidelityBound δ εf := by
      rw [filteredFidelityBound, le_div_iff₀ hden_pos]
      have hdiff : (1 - δ) - (1 - εf ^ 2 / 2) ^ 2 * (1 - δ + δ * εf ^ 2) =
          εf ^ 2 * ((1 - 2 * δ) * (1 - εf ^ 2 / 4) + δ * εf ^ 2 * (3 - εf ^ 2) / 4) := by ring
      have hnonneg : 0 ≤ (1 - 2 * δ) * (1 - εf ^ 2 / 4) + δ * εf ^ 2 * (3 - εf ^ 2) / 4 := by
        have h1 : 0 ≤ (1 - 2 * δ) * (1 - εf ^ 2 / 4) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ δ * εf ^ 2 * (3 - εf ^ 2) / 4 := by
          have : 0 ≤ 3 - εf ^ 2 := by linarith
          positivity
        linarith
      nlinarith [sq_nonneg εf]
    have hsqrt_ge : 1 - εf ^ 2 / 2 ≤ Real.sqrt (filteredFidelityBound δ εf) := by
      rw [← Real.sqrt_sq hhalf_pos.le]
      exact Real.sqrt_le_sqrt hsq_le
    linarith

/-- **Formalization-note counterexample (L497 reversed inequality)**: L497 states that the
post-filter 2-norm error is upper-bounded by `ε_f` `(for δ > 1/2)`. At `δ = 3 / 4 > 1 / 2` and
`ε_f = 1 / 10`, the 2-norm error strictly exceeds `ε_f` (the correct condition is `δ ≤ 1 / 2`). -/
theorem not_twoNorm_le_filterParam_of_gt_half :
    (1 : ℝ) / 2 < 3 / 4 ∧
      (1 : ℝ) / 10 < twoNormOfInfidelity (1 - filteredFidelityBound (3 / 4) (1 / 10)) := by
  refine ⟨by norm_num, ?_⟩
  rw [twoNormOfInfidelity, sub_sub_cancel, filteredFidelityBound]
  have hval : (1 - (3 : ℝ) / 4) / (1 - 3 / 4 + 3 / 4 * (1 / 10) ^ 2) = 100 / 103 := by norm_num
  rw [hval]
  refine (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
  have hsub_pos : 0 ≤ 2 - 2 * Real.sqrt (100 / 103 : ℝ) := by
    have : Real.sqrt (100 / 103 : ℝ) ≤ 1 := by
      calc
        Real.sqrt (100 / 103 : ℝ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
        _ = 1 := Real.sqrt_one
    linarith
  rw [Real.sq_sqrt hsub_pos]
  have hsqrt_lt : Real.sqrt (100 / 103 : ℝ) < 199 / 200 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

end Papers.arxiv_2312_07690
