module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongkang Ni, Haoya Li, Lexing Ying, "On
   low-depth algorithms for quantum phase estimation", arXiv:2302.02454,
   https://arxiv.org/abs/2302.02454, DOI: https://doi.org/10.22331/q-2023-11-06-1165. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02454.RPE
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Depth Circuit for Large Initial Overlap: Algorithm 2, Lemma 2, Theorem 2, and Remarks

This module formalizes Section 3 of Ni–Li–Ying (`arXiv:2302.02454`), including Algorithm 2,
Lemma 2, Remark 1, Theorem 2, Remarks 2–3 (runtime trade-off and relative overlap extension),
and
intended-domain joint non-vacuity witnesses on a 2-level quantum system with inexact initial
state (`p₀ = 0.99`).

## Main definitions

* `Papers.arxiv_2302_02454.xiLowerBound`: lower threshold `(3 / π) arcsin((1 - δ)⁻¹ δ)` on
  the prefactor `ξ` in Lemma 2 and Theorem 2.
* `Papers.arxiv_2302_02454.beta`: tolerance parameter `β(δ, ξ) = (1 - δ) sin(π ξ / 3) - δ`
  (equation `(7)` of `arXiv:2302.02454`).
* `Papers.arxiv_2302_02454.alg2Levels`, `alg2Samples`, `alg2PMF`, `alg2MaxRuntime`,
  `alg2TotalRuntime`: Algorithm 2 parameters (`J = ⌈log₂(ξ/ε)⌉`, `N_s` in equation `(9)`),
  output distribution, maximal runtime `T_max`, and total runtime `T_total`.

## Main results

* `Papers.arxiv_2302_02454.lemma_2`: Lemma 2.
* `Papers.arxiv_2302_02454.remark_1_bounds`, `remark_1_isTheta`: Remark 1, proving `(3 / π)
  arcsin((1 - δ)⁻¹ δ) = Θ(δ)` as `δ → 0⁺`.
* `Papers.arxiv_2302_02454.theorem_2`: Theorem 2, proving the strict
  high-probability accuracy bound and the `T_max = O(ξ ε⁻¹)`,
  `T_total = O((ξ ε⁻¹ / β(δ, ξ)²) (log(η⁻¹) + log log(ε⁻¹)))` complexity bounds.
* `Papers.arxiv_2302_02454.remark_2_tradeoff`: explicit `ξ = 2δ` trade-off reducing
  `T_max` to `O(δ ε⁻¹)` while `T_total = O(δ⁻¹ ε⁻¹ (log(η⁻¹) + log log(ε⁻¹)))`.
* `Papers.arxiv_2302_02454.remark_3_relative_overlap`: filtered relative-overlap extension
  of Lemma 2.
* `Papers.arxiv_2302_02454.witness_nonvacuous`: concrete 2-state unitary witness with
  inexact initial state (`p₀ = 99/100`) satisfying all hypotheses of Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2302_02454

open Matrix Real Filter
open scoped Topology

section Section3Parameters

/-- Lower threshold `(3 / π) arcsin((1 - δ)⁻¹ δ)` on the depth prefactor `ξ` in Algorithm 2,
Lemma 2, and Theorem 2 of `arXiv:2302.02454`. -/
noncomputable def xiLowerBound (δ : ℝ) : ℝ :=
  3 / π * arcsin ((1 - δ)⁻¹ * δ)

/-- Concentration tolerance `β(δ, ξ) = (1 - δ) sin(π ξ / 3) - δ` from Lemma 2 of
`arXiv:2302.02454` (line 288). -/
noncomputable def beta (δ ξ : ℝ) : ℝ :=
  (1 - δ) * sin (π * ξ / 3) - δ

/-- For `0 ≤ δ < 2√3 - 3`, the ratio `(1 - δ)⁻¹ δ` lies in `[0, √3 / 2)`. -/
theorem inv_one_sub_mul_lt_sqrt_three_div_two {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < 2 * Real.sqrt 3 - 3) :
    0 ≤ (1 - δ)⁻¹ * δ ∧ (1 - δ)⁻¹ * δ < Real.sqrt 3 / 2 := by
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1δ_pos : 0 < 1 - δ := by linarith
  refine ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt h1δ_pos)) hδ0, ?_⟩
  rw [inv_mul_eq_div, div_lt_iff₀ h1δ_pos]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 + 2 := by positivity
  have h2 : (Real.sqrt 3 + 2) * (2 * Real.sqrt 3 - 3) = Real.sqrt 3 := by nlinarith
  have h1 : (Real.sqrt 3 + 2) * δ < Real.sqrt 3 := by nlinarith [hpos, h2]
  linarith

/-- For `0 ≤ δ < 2√3 - 3`, the admissible range `(xiLowerBound δ, 1)` for `ξ` is nonempty and
contained in `(0, 1)`. -/
theorem xiLowerBound_nonneg_and_lt_one {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < 2 * Real.sqrt 3 - 3) :
    0 ≤ xiLowerBound δ ∧ xiLowerBound δ < 1 := by
  obtain ⟨hr0, hr_lt⟩ := inv_one_sub_mul_lt_sqrt_three_div_two hδ0 hδ
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have harcsin_nn : 0 ≤ arcsin ((1 - δ)⁻¹ * δ) := arcsin_nonneg.mpr hr0
  have harcsin_lt : arcsin ((1 - δ)⁻¹ * δ) < π / 3 := by
    have hsin : Real.sqrt 3 / 2 = sin (π / 3) := sin_pi_div_three.symm
    have hlt : arcsin ((1 - δ)⁻¹ * δ) < arcsin (sin (π / 3)) :=
      arcsin_lt_arcsin (by linarith) (hsin ▸ hr_lt) (sin_le_one _)
    rwa [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at hlt
  refine ⟨mul_nonneg (by positivity) harcsin_nn, ?_⟩
  unfold xiLowerBound
  have h1 : 3 / π * (π / 3) = 1 := by field_simp
  calc
    3 / π * arcsin ((1 - δ)⁻¹ * δ) < 3 / π * (π / 3) :=
      mul_lt_mul_of_pos_left harcsin_lt (by positivity)
    _ = 1 := h1

/-- Any `ξ` satisfying the Lemma 2 condition `xiLowerBound δ < ξ` is strictly positive when
`0 ≤ δ < 2√3 - 3`. -/
theorem xi_pos_of_gt_xiLowerBound {δ ξ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) : 0 < ξ :=
  lt_of_le_of_lt (xiLowerBound_nonneg_and_lt_one hδ0 hδ).1 hξ_lo

/-- Positivity of `β(δ, ξ)` under the hypotheses of Lemma 2 and Theorem 2 (`arXiv:2302.02454`). -/
theorem beta_pos {δ ξ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) (hξ_hi : ξ < 1) : 0 < beta δ ξ := by
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1δ_pos : 0 < 1 - δ := by linarith
  obtain ⟨hr0, hr_lt⟩ := inv_one_sub_mul_lt_sqrt_three_div_two hδ0 hδ
  have harcsin_lt : arcsin ((1 - δ)⁻¹ * δ) < π * ξ / 3 := by
    unfold xiLowerBound at hξ_lo
    have hmul := mul_lt_mul_of_pos_left hξ_lo (show 0 < π / 3 by positivity)
    have hcancel : π / 3 * (3 / π * arcsin ((1 - δ)⁻¹ * δ)) = arcsin ((1 - δ)⁻¹ * δ) := by
      field_simp
    rw [hcancel] at hmul
    linarith
  have hξ0 : 0 < ξ := xi_pos_of_gt_xiLowerBound hδ0 hδ hξ_lo
  have hsin_lt : sin (arcsin ((1 - δ)⁻¹ * δ)) < sin (π * ξ / 3) := by
    refine Real.strictMonoOn_sin
      ⟨by linarith [arcsin_nonneg.mpr hr0, pi_pos], arcsin_le_pi_div_two _⟩
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
      harcsin_lt
  rw [sin_arcsin (by linarith) (by linarith)] at hsin_lt
  have hmul := mul_lt_mul_of_pos_left hsin_lt h1δ_pos
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1δ_pos), one_mul] at hmul
  unfold beta
  linarith

/-- Upper bound `β(δ, ξ) < 1` whenever `0 ≤ δ` and `0 < ξ < 1`. -/
theorem beta_lt_one {δ ξ : ℝ} (hδ0 : 0 ≤ δ) (hξ0 : 0 < ξ) (hξ_hi : ξ < 1) :
    beta δ ξ < 1 := by
  have hsin_lt : sin (π * ξ / 3) < sin (π / 3) :=
    Real.strictMonoOn_sin
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      (by nlinarith [pi_pos])
  rw [sin_pi_div_three] at hsin_lt
  have hsqrt3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsin_nn : 0 ≤ sin (π * ξ / 3) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  unfold beta
  nlinarith

/-- **Remark 1** (`\label{rmk:smalldelta}`, explicit two-sided bounds):
for `0 ≤ δ < 2√3 - 3`, `(3 / π) δ ≤ xiLowerBound δ ≤ 3 / (2 (1 - δ)) · δ ≤ 3 δ`. -/
theorem remark_1_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.sqrt 3 - 3) :
    3 / π * δ ≤ xiLowerBound δ ∧ xiLowerBound δ ≤ 3 * δ := by
  have hsqrt3_lt : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1δ_pos : 0 < 1 - δ := by linarith
  obtain ⟨hr0, hr_lt⟩ := inv_one_sub_mul_lt_sqrt_three_div_two hδ0 hδ
  have hr_le1 : (1 - δ)⁻¹ * δ ≤ 1 := by linarith
  have hpi_ge2 : (2 : ℝ) ≤ π := Real.two_le_pi
  have hlo : (1 - δ)⁻¹ * δ ≤ arcsin ((1 - δ)⁻¹ * δ) := by
    rw [le_arcsin_iff_sin_le
      ⟨by linarith, by linarith⟩
      ⟨by linarith, hr_le1⟩]
    exact sin_le hr0
  have hδ_le_r : δ ≤ (1 - δ)⁻¹ * δ := by
    rw [inv_mul_eq_div, le_div_iff₀ h1δ_pos]
    nlinarith
  have hhi : arcsin ((1 - δ)⁻¹ * δ) ≤ π / 2 * ((1 - δ)⁻¹ * δ) := by
    rw [arcsin_le_iff_le_sin ⟨by linarith, hr_le1⟩
      ⟨by linarith [mul_nonneg (show (0 : ℝ) ≤ π / 2 by positivity) hr0, pi_pos],
       by nlinarith [pi_pos]⟩]
    have hjordan := Real.mul_le_sin (x := π / 2 * ((1 - δ)⁻¹ * δ))
      (mul_nonneg (by positivity) hr0) (by nlinarith [pi_pos])
    have hcancel : 2 / π * (π / 2 * ((1 - δ)⁻¹ * δ)) = (1 - δ)⁻¹ * δ := by field_simp
    rwa [hcancel] at hjordan
  constructor
  · unfold xiLowerBound
    exact mul_le_mul_of_nonneg_left (le_trans hδ_le_r hlo) (by positivity)
  · unfold xiLowerBound
    have h1 : 3 / π * arcsin ((1 - δ)⁻¹ * δ) ≤ 3 / π * (π / 2 * ((1 - δ)⁻¹ * δ)) :=
      mul_le_mul_of_nonneg_left hhi (by positivity)
    have h2 : 3 / π * (π / 2 * ((1 - δ)⁻¹ * δ)) = 3 / (2 * (1 - δ)) * δ := by
      field_simp
    have h3 : 3 / (2 * (1 - δ)) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 3 / (2 * (1 - δ)) * δ ≤ 3 * δ := mul_le_mul_of_nonneg_right h3 hδ0
    linarith

/-- **Remark 1** (`\label{rmk:smalldelta}`, asymptotic form):
`(3 / π) arcsin((1 - δ)⁻¹ δ) = Θ(δ)` as `δ → 0⁺`. -/
theorem remark_1_isTheta :
    Asymptotics.IsTheta (𝓝[>] (0 : ℝ)) xiLowerBound id := by
  have hthresh : (0 : ℝ) < 2 * Real.sqrt 3 - 3 := by
    have : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hthresh] with δ ⟨hδ0, hδ⟩
    have hb := remark_1_bounds (le_of_lt hδ0) hδ
    have hnn := (xiLowerBound_nonneg_and_lt_one (le_of_lt hδ0) hδ).1
    rw [Real.norm_of_nonneg hnn, id_eq, Real.norm_of_nonneg (le_of_lt hδ0)]
    exact hb.2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨π / 3, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hthresh] with δ ⟨hδ0, hδ⟩
    have hb := remark_1_bounds (le_of_lt hδ0) hδ
    have hnn := (xiLowerBound_nonneg_and_lt_one (le_of_lt hδ0) hδ).1
    rw [id_eq, Real.norm_of_nonneg (le_of_lt hδ0), Real.norm_of_nonneg hnn]
    have hmul := mul_le_mul_of_nonneg_left hb.1 (show (0 : ℝ) ≤ π / 3 by positivity)
    have hcancel : π / 3 * (3 / π * δ) = δ := by field_simp
    rwa [hcancel] at hmul

end Section3Parameters

section Section3Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 2** (`\label{lem:2}`, `arXiv:2302.02454`):
Suppose `δ < 2√3 - 3`, `1 > ξ > (3/π) arcsin((1-δ)⁻¹ δ)`, and `β(δ, ξ) = (1-δ) sin(πξ/3) - δ`.
If `|ψ⟩` satisfies `p₀ > 1 - δ` and `|Z_j - ⟨ψ | U^{2^j} | ψ⟩| < β(δ, ξ)`, then `Z_j ≠ 0` and
`2^j λ₀ ∈ (arg Z_j - πξ/3, arg Z_j + πξ/3) mod 2π`. -/
theorem lemma_2 (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι} {lam₀ δ ξ : ℝ}
    (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) (hξ_hi : ξ < 1)
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hp0 : 1 - δ < overlap ψ ψ₀)
    (j : ℕ) {Z : ℂ}
    (hZ : ‖Z - @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ)‖ < beta δ ξ) :
    Z ≠ 0 ∧ angleNorm ((2 : ℝ) ^ j * lam₀ - Complex.arg Z) < π * ξ / 3 := by
  have hδ0 : 0 ≤ δ := by linarith [overlap_le_one hψ hψ₀]
  have hξ0 : 0 < ξ := xi_pos_of_gt_xiLowerBound hδ0 hδ hξ_lo
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hp0_pos : 0 < overlap ψ ψ₀ := lt_trans h1δ_pos hp0
  have hsin_pos : 0 < sin (π * ξ / 3) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hpert := inner_unitaryPow_sub_overlap_le U hψ hψ₀ heig (2 ^ j)
  have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
  have hball : ‖Z - (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam₀ : ℝ) : ℂ))‖ <
      overlap ψ ψ₀ * sin (π * ξ / 3) := by
    have hmul : Complex.I * (((2 : ℝ) ^ j * lam₀ : ℝ) : ℂ) =
        Complex.I * (((2 ^ j : ℕ) : ℝ) : ℂ) * (lam₀ : ℂ) := by
      rw [hcast]; push_cast; ring
    rw [hmul]
    calc
      ‖Z - (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * ((2 ^ j : ℕ) : ℝ) * lam₀)‖
          ≤ ‖Z - @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ)‖ +
            ‖@inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ) -
              (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * ((2 ^ j : ℕ) : ℝ) * lam₀)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < beta δ ξ + (1 - overlap ψ ψ₀) := add_lt_add_of_lt_of_le hZ hpert
      _ < (1 - δ) * sin (π * ξ / 3) := by unfold beta; linarith
      _ < overlap ψ ψ₀ * sin (π * ξ / 3) := by nlinarith
  exact ne_zero_and_angleNorm_sub_arg_lt hp0_pos (by positivity) (by nlinarith [pi_pos]) hball

/-- Open-interval modulo-`2π` form of Lemma 2 (equation `(8)`). -/
theorem lemma_2_mem_Ioo_mod (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι} {lam₀ δ ξ : ℝ}
    (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) (hξ_hi : ξ < 1)
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hp0 : 1 - δ < overlap ψ ψ₀)
    (j : ℕ) {Z : ℂ}
    (hZ : ‖Z - @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ)‖ < beta δ ξ) :
    ∃ k : ℤ,
      (2 : ℝ) ^ j * lam₀ - 2 * π * k ∈
        Set.Ioo (Complex.arg Z - π * ξ / 3) (Complex.arg Z + π * ξ / 3) :=
  angleNorm_sub_lt_iff_mem_Ioo_mod.mp (lemma_2 U hδ hξ_lo hξ_hi hψ hψ₀ heig hp0 j hZ).2

/-- Number of dyadic levels `J = ⌈log₂(ξ / ε)⌉` in Algorithm 2 (`arXiv:2302.02454`, line 272). -/
noncomputable def alg2Levels (ε ξ : ℝ) : ℕ :=
  Nat.ceil (logb 2 (ξ / ε))

/-- Number of real-part (and imaginary-part) Hadamard test shots `N_s / 2` per level in
Algorithm 2 (equation `(9)`). -/
noncomputable def alg2HalfSamples (ε η δ ξ : ℝ) : ℕ :=
  Nat.ceil (4 / beta δ ξ ^ 2 * (log (4 / η) + log ((alg2Levels ε ξ : ℝ) + 1)))

/-- Total Hadamard test shots `N_s` per level in Algorithm 2
(equation `(9)`). -/
noncomputable def alg2Samples (ε η δ ξ : ℝ) : ℕ :=
  2 * alg2HalfSamples ε η δ ξ

/-- Output distribution of Algorithm 2 (`\label{alg:new}`, `arXiv:2302.02454`). -/
noncomputable def alg2PMF (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (ε η δ ξ : ℝ) : PMF ℝ :=
  rpePMF U ψ hψ (alg2Levels ε ξ) (alg2HalfSamples ε η δ ξ)

/-- Maximal circuit runtime `T_max = 2^J` of Algorithm 2. -/
noncomputable def alg2MaxRuntime (ε ξ : ℝ) : ℕ :=
  2 ^ alg2Levels ε ξ

/-- Total runtime (cost) `T_total = ∑_{j=0}^J N_s · 2^j` of Algorithm 2. -/
noncomputable def alg2TotalRuntime (ε η δ ξ : ℝ) : ℕ :=
  ∑ j ∈ Finset.range (alg2Levels ε ξ + 1), alg2Samples ε η δ ξ * 2 ^ j

/-- Probability guarantee of **Theorem 2** (`\label{thm:2}`, `arXiv:2302.02454`):
for `δ < 2√3 - 3`, `xiLowerBound δ < ξ < 1`, `p₀ > 1 - δ`, `ε > 0`, and `η ∈ (0, 1]`,
Algorithm 2 outputs `θ_J` with `ℙ(|θ_J - λ₀|_{2π} < (π/3) ε) > 1 - η`. -/
theorem theorem_2_prob (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι}
    {lam₀ δ ξ ε η : ℝ}
    (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) (hξ_hi : ξ < 1)
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hp0 : 1 - δ < overlap ψ ψ₀)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    1 - η <
      ((alg2PMF U ψ hψ ε η δ ξ).toOuterMeasure
        {θ | angleNorm (θ - lam₀) < π / 3 * ε}).toReal := by
  have hδ0 : 0 ≤ δ := by linarith [overlap_le_one hψ hψ₀]
  have hξ0 : 0 < ξ := xi_pos_of_gt_xiLowerBound hδ0 hδ hξ_lo
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hp0_pos : 0 < overlap ψ ψ₀ := lt_trans h1δ_pos hp0
  have hβ_pos : 0 < beta δ ξ := beta_pos hδ0 hδ hξ_lo hξ_hi
  have hsin_pos : 0 < sin (π * ξ / 3) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hball : beta δ ξ + (1 - overlap ψ ψ₀) ≤ overlap ψ ψ₀ * sin (π * ξ / 3) := by
    unfold beta
    nlinarith
  have hm : 4 / beta δ ξ ^ 2 * (log (4 / η) + log ((alg2Levels ε ξ : ℝ) + 1)) ≤
      alg2HalfSamples ε η δ ξ := Nat.le_ceil _
  have hmain := rpePMF_prob_gt U hψ hψ₀ heig hξ0 (le_of_lt hξ_hi) hβ_pos hball hp0_pos hη0 hη1 hm
  have hJ_le : π * ξ / (3 * (2 : ℝ) ^ alg2Levels ε ξ) ≤ π / 3 * ε := by
    have hpow : ξ / ε ≤ (2 : ℝ) ^ alg2Levels ε ξ := by
      by_cases hεξ : ε ≤ ξ
      · have hle : logb 2 (ξ / ε) ≤ alg2Levels ε ξ := Nat.le_ceil _
        have h2 := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
        rw [rpow_natCast, rpow_logb (by norm_num) (by norm_num) (div_pos hξ0 hε)] at h2
        exact h2
      · push Not at hεξ
        have hlt : ξ / ε < 1 := (div_lt_one hε).mpr hεξ
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ alg2Levels ε ξ := one_le_pow₀ (by norm_num)
        linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ alg2Levels ε ξ)]
    have hmul : ξ ≤ ε * (2 : ℝ) ^ alg2Levels ε ξ := by
      have := (div_le_iff₀ hε).mp hpow
      linarith
    nlinarith [pi_pos]
  have hsub :
      {θ : ℝ | angleNorm (θ - lam₀) < π * ξ / (3 * (2 : ℝ) ^ alg2Levels ε ξ)} ⊆
        {θ : ℝ | angleNorm (θ - lam₀) < π / 3 * ε} :=
    fun _ hθ ↦ lt_of_lt_of_le hθ hJ_le
  have hmono :
      ((alg2PMF U ψ hψ ε η δ ξ).toOuterMeasure
        {θ | angleNorm (θ - lam₀) < π * ξ / (3 * (2 : ℝ) ^ alg2Levels ε ξ)}).toReal ≤
      ((alg2PMF U ψ hψ ε η δ ξ).toOuterMeasure
        {θ | angleNorm (θ - lam₀) < π / 3 * ε}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  exact lt_of_lt_of_le hmain hmono

/-- Maximal runtime bound of **Theorem 2**: `T_max ≤ 2 ξ ε⁻¹` for `0 < ε ≤ ξ`. -/
theorem theorem_2_maxRuntime {ε ξ : ℝ} (hε0 : 0 < ε) (hεξ : ε ≤ ξ) :
    (alg2MaxRuntime ε ξ : ℝ) ≤ 2 * (ξ * ε⁻¹) :=
  two_pow_ceil_logb_le hε0 hεξ

/-- Uniform explicit total runtime bound of **Theorem 2** (universal constant `176` independent
of `δ, ξ, ε, η`): for `0 ≤ δ < 2√3 - 3`, `xiLowerBound δ < ξ < 1`, `0 < ε ≤ min ξ (1/3)`,
and `0 < η ≤ 1/2`,
`T_total ≤ 176 · (ξ ε⁻¹ / β(δ, ξ)²) · (log(η⁻¹) + log(log(ε⁻¹)))`. -/
theorem theorem_2_totalRuntime {δ ξ ε η : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) (hξ_hi : ξ < 1)
    (hε0 : 0 < ε) (hεξ : ε ≤ ξ) (hε3 : ε ≤ 1 / 3)
    (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    (alg2TotalRuntime ε η δ ξ : ℝ) ≤
      176 * ((ξ * ε⁻¹ / beta δ ξ ^ 2) * (log η⁻¹ + log (log ε⁻¹))) := by
  have hξ0 : 0 < ξ := xi_pos_of_gt_xiLowerBound hδ0 hδ hξ_lo
  exact rpe_totalRuntime_le (beta_pos hδ0 hδ hξ_lo hξ_hi) (beta_lt_one hδ0 hξ0 hξ_hi)
    (le_of_lt hξ_hi) hε0 hεξ hε3 hη0 hη2

/-- Asymptotic `O(ξ ε⁻¹)` maximal runtime of Algorithm 2 as `ε → 0⁺` (Theorem 2, eq. `(10)`). -/
theorem theorem_2_maxRuntime_isBigO {ξ : ℝ} (hξ0 : 0 < ξ) :
    (fun ε : ℝ ↦ (alg2MaxRuntime ε ξ : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ξ * ε⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hξ0] with ε ⟨hε0, hεξ⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (le_of_lt hξ0) (inv_nonneg.mpr (le_of_lt hε0)))]
  exact theorem_2_maxRuntime hε0 (le_of_lt hεξ)

/-- Asymptotic `O((ξ ε⁻¹ / β(δ, ξ)²) (log(η⁻¹) + log log(ε⁻¹)))` total runtime of Algorithm 2 as
`(ε, η) → (0⁺, 0⁺)` (Theorem 2, eq. `(10)`). -/
theorem theorem_2_totalRuntime_isBigO {δ ξ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) (hξ_hi : ξ < 1) :
    (fun p : ℝ × ℝ ↦ (alg2TotalRuntime p.1 p.2 δ ξ : ℝ)) =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : ℝ × ℝ ↦ (ξ * p.1⁻¹ / beta δ ξ ^ 2) * (log p.2⁻¹ + log (log p.1⁻¹))) := by
  have hξ0 : 0 < ξ := xi_pos_of_gt_xiLowerBound hδ0 hδ hξ_lo
  rw [Asymptotics.isBigO_iff]
  refine ⟨176, ?_⟩
  have hmin_pos : 0 < min ξ (1 / 3 : ℝ) := lt_min hξ0 (by norm_num)
  have hmem : Set.Ioo (0 : ℝ) (min ξ (1 / 3)) ×ˢ Set.Ioo (0 : ℝ) (1 / 2) ∈
      𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT hmin_pos) (Ioo_mem_nhdsGT (by norm_num))
  filter_upwards [hmem] with ⟨ε, η⟩ ⟨⟨hε0, hεm⟩, ⟨hη0, hη2⟩⟩
  have hεξ : ε ≤ ξ := le_trans (le_of_lt hεm) (min_le_left _ _)
  have hε3 : ε ≤ 1 / 3 := le_trans (le_of_lt hεm) (min_le_right _ _)
  have hlogη : 0 < log η⁻¹ := log_pos (by rw [one_lt_inv₀ hη0]; linarith)
  have hexp1 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlogε : 1 ≤ log ε⁻¹ := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (le_trans (le_of_lt hexp1) (by
      rw [le_inv_comm₀ (by norm_num) hε0]; linarith))
  have hloglog : 0 ≤ log (log ε⁻¹) := log_nonneg hlogε
  have hrhs_nn : 0 ≤ (ξ * ε⁻¹ / beta δ ξ ^ 2) * (log η⁻¹ + log (log ε⁻¹)) :=
    mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hξ0) (inv_nonneg.mpr (le_of_lt hε0)))
      (sq_nonneg _)) (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact theorem_2_totalRuntime hδ0 hδ hξ_lo hξ_hi hε0 hεξ hε3 hη0 (le_of_lt hη2)

/-- **Theorem 2** (`\label{thm:2}`, `arXiv:2302.02454`):
Combined statement of the accuracy probability guarantee and the maximal/total runtime bounds
for Algorithm 2 under `δ < 2√3 - 3`, `xiLowerBound δ < ξ < 1`, and `p₀ > 1 - δ`. -/
theorem theorem_2 (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι} {lam₀ δ ξ : ℝ}
    (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) (hξ_hi : ξ < 1)
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hp0 : 1 - δ < overlap ψ ψ₀) :
    (∀ {ε η : ℝ}, 0 < ε → 0 < η → η ≤ 1 →
        1 - η <
          ((alg2PMF U ψ hψ ε η δ ξ).toOuterMeasure
            {θ | angleNorm (θ - lam₀) < π / 3 * ε}).toReal) ∧
      ((fun ε : ℝ ↦ (alg2MaxRuntime ε ξ : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ξ * ε⁻¹)) ∧
      ((fun p : ℝ × ℝ ↦ (alg2TotalRuntime p.1 p.2 δ ξ : ℝ)) =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
        (fun p : ℝ × ℝ ↦ (ξ * p.1⁻¹ / beta δ ξ ^ 2) * (log p.2⁻¹ + log (log p.1⁻¹)))) := by
  have hδ0 : 0 ≤ δ := by linarith [overlap_le_one hψ hψ₀]
  have hξ0 : 0 < ξ := xi_pos_of_gt_xiLowerBound hδ0 hδ hξ_lo
  exact ⟨fun hε hη0 hη1 ↦ theorem_2_prob U hδ hξ_lo hξ_hi hψ hψ₀ heig hp0 hε hη0 hη1,
    theorem_2_maxRuntime_isBigO hξ0,
    theorem_2_totalRuntime_isBigO hδ0 hδ hξ_lo hξ_hi⟩

/-- **Remark 2** (trade-off between `T_max` and `T_total` in the large-overlap regime, lines
361–363 of `arXiv:2302.02454`): choosing `ξ = 2δ` for `0 < δ ≤ 1/8` satisfies the Lemma 2
admissibility condition, yields `β(δ, 2δ) ≥ δ / 6`, reduces `T_max` to `≤ 4 δ ε⁻¹`, and
bounds `T_total` by `12672 · δ⁻¹ ε⁻¹ (log(η⁻¹) + log log(ε⁻¹))`. -/
theorem remark_2_tradeoff {δ ε η : ℝ}
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hε0 : 0 < ε) (hεξ : ε ≤ 2 * δ) (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    xiLowerBound δ < 2 * δ ∧ 2 * δ < 1 ∧ δ / 6 ≤ beta δ (2 * δ) ∧
      (alg2MaxRuntime ε (2 * δ) : ℝ) ≤ 4 * (δ * ε⁻¹) ∧
      (alg2TotalRuntime ε η δ (2 * δ) : ℝ) ≤
        12672 * (δ⁻¹ * ε⁻¹ * (log η⁻¹ + log (log ε⁻¹))) := by
  have hsqrt3_gt : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hδ_lt : δ < 2 * Real.sqrt 3 - 3 := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hsin_ge : 4 / 3 * δ ≤ sin (π * (2 * δ) / 3) := by
    have hj := Real.mul_le_sin (x := π * (2 * δ) / 3) (by positivity) (by nlinarith [pi_pos])
    have hcancel : 2 / π * (π * (2 * δ) / 3) = 4 / 3 * δ := by field_simp; ring
    rwa [hcancel] at hj
  have hβ_ge : δ / 6 ≤ beta δ (2 * δ) := by
    unfold beta
    nlinarith
  have hξ_lo : xiLowerBound δ < 2 * δ := by
    have hβ_pos : 0 < beta δ (2 * δ) := by linarith
    obtain ⟨hr0, _⟩ := inv_one_sub_mul_lt_sqrt_three_div_two (le_of_lt hδ0) hδ_lt
    have hsin_lt : (1 - δ)⁻¹ * δ < sin (π * (2 * δ) / 3) := by
      rw [inv_mul_eq_div, div_lt_iff₀ h1δ_pos]
      unfold beta at hβ_pos
      linarith
    have harcsin_lt : arcsin ((1 - δ)⁻¹ * δ) < π * (2 * δ) / 3 := by
      have h1 : arcsin ((1 - δ)⁻¹ * δ) < arcsin (sin (π * (2 * δ) / 3)) :=
        arcsin_lt_arcsin (by linarith) hsin_lt (sin_le_one _)
      rwa [arcsin_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos])] at h1
    unfold xiLowerBound
    have hmul := mul_lt_mul_of_pos_left harcsin_lt (show 0 < 3 / π by positivity)
    have hcancel : 3 / π * (π * (2 * δ) / 3) = 2 * δ := by field_simp
    rwa [hcancel] at hmul
  have hξ_hi : 2 * δ < 1 := by linarith
  have hε3 : ε ≤ 1 / 3 := by linarith
  have hTmax : (alg2MaxRuntime ε (2 * δ) : ℝ) ≤ 4 * (δ * ε⁻¹) := by
    have h := theorem_2_maxRuntime hε0 hεξ
    linarith
  have hTtot : (alg2TotalRuntime ε η δ (2 * δ) : ℝ) ≤
      12672 * (δ⁻¹ * ε⁻¹ * (log η⁻¹ + log (log ε⁻¹))) := by
    have h := theorem_2_totalRuntime (le_of_lt hδ0) hδ_lt hξ_lo hξ_hi hε0 hεξ hε3 hη0 hη2
    have hβ_sq : (δ / 6) ^ 2 ≤ beta δ (2 * δ) ^ 2 := by nlinarith
    have hinv_le : 1 / beta δ (2 * δ) ^ 2 ≤ 36 / δ ^ 2 := by
      have hβ2_pos : 0 < beta δ (2 * δ) ^ 2 := sq_pos_of_pos (by linarith)
      rw [div_le_div_iff₀ hβ2_pos (sq_pos_of_pos hδ0)]
      nlinarith
    have hlogη : 0 < log η⁻¹ := log_pos (by rw [one_lt_inv₀ hη0]; linarith)
    have hexp1 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlogε : 1 ≤ log ε⁻¹ := by
      rw [← log_exp 1]
      exact log_le_log (exp_pos 1) (le_trans (le_of_lt hexp1) (by
        rw [le_inv_comm₀ (by norm_num) hε0]; linarith))
    have hL_nn : 0 ≤ log η⁻¹ + log (log ε⁻¹) := by linarith [log_nonneg hlogε]
    have hfrac : 2 * δ * ε⁻¹ / beta δ (2 * δ) ^ 2 ≤ 72 * (δ⁻¹ * ε⁻¹) := by
      have h1 : 2 * δ * ε⁻¹ / beta δ (2 * δ) ^ 2 = (2 * δ * ε⁻¹) * (1 / beta δ (2 * δ) ^ 2) := by
        ring
      have h2 : (2 * δ * ε⁻¹) * (36 / δ ^ 2) = 72 * (δ⁻¹ * ε⁻¹) := by field_simp; ring
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hstep : 176 * ((2 * δ * ε⁻¹ / beta δ (2 * δ) ^ 2) * (log η⁻¹ + log (log ε⁻¹))) ≤
        176 * ((72 * (δ⁻¹ * ε⁻¹)) * (log η⁻¹ + log (log ε⁻¹))) := by
      gcongr
    linarith
  exact ⟨hξ_lo, hξ_hi, hβ_ge, hTmax, hTtot⟩

omit [DecidableEq ι] in
/-- **Remark 3** (large relative overlap extension of Lemma 2, lines 365–371 of
`arXiv:2302.02454`): if `I'` is a filtered spectral subset containing `m₀` with total weight
`p_rel = ∑_{m ∈ I'} p_m > 0`, relative overlap `p_{m₀} / p_rel > 1 - δ`, and a filtered
estimator `Z` satisfies `‖Z - ∑_{m ∈ I'} p_m e^{i 2^j λ_m}‖ < p_rel · β(δ, ξ)`, then
`Z ≠ 0` and `2^j λ_{m₀} ∈ (arg Z - πξ/3, arg Z + πξ/3) mod 2π`. -/
theorem remark_3_relative_overlap
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (ψ : EuclideanSpace ℂ ι) (I' : Finset ι) (m₀ : ι) (hm₀ : m₀ ∈ I')
    {δ ξ : ℝ} (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hξ_lo : xiLowerBound δ < ξ) (hξ_hi : ξ < 1)
    (hpRel_pos : 0 < ∑ m ∈ I', overlap ψ (b m))
    (hrel : 1 - δ < overlap ψ (b m₀) / ∑ m ∈ I', overlap ψ (b m))
    (j : ℕ) {Z : ℂ}
    (hZ : ‖Z - ∑ m ∈ I', (overlap ψ (b m) : ℂ) *
        Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ))‖ <
      (∑ m ∈ I', overlap ψ (b m)) * beta δ ξ) :
    Z ≠ 0 ∧ angleNorm ((2 : ℝ) ^ j * lam m₀ - Complex.arg Z) < π * ξ / 3 := by
  classical
  set pRel : ℝ := ∑ m ∈ I', overlap ψ (b m)
  set p₀ : ℝ := overlap ψ (b m₀)
  have hp0_le_pRel : p₀ ≤ pRel :=
    Finset.single_le_sum (fun m _ ↦ overlap_nonneg ψ (b m)) hm₀
  have hrel_le_one : p₀ / pRel ≤ 1 := (div_le_one hpRel_pos).mpr hp0_le_pRel
  have hδ0 : 0 ≤ δ := by linarith
  have hξ0 : 0 < ξ := xi_pos_of_gt_xiLowerBound hδ0 hδ hξ_lo
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hp0_gt : (1 - δ) * pRel < p₀ := (lt_div_iff₀ hpRel_pos).mp hrel
  have hp0_pos : 0 < p₀ := lt_trans (mul_pos h1δ_pos hpRel_pos) hp0_gt
  have hsin_pos : 0 < sin (π * ξ / 3) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have htail_le :
      ‖(∑ m ∈ I', (overlap ψ (b m) : ℂ) *
            Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ))) -
          (p₀ : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m₀ : ℝ) : ℂ))‖ ≤
        pRel - p₀ := by
    have hsplit :
        (∑ m ∈ I', (overlap ψ (b m) : ℂ) *
              Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ))) -
            (p₀ : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m₀ : ℝ) : ℂ)) =
          ∑ m ∈ I'.erase m₀,
            (overlap ψ (b m) : ℂ) *
              Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ)) := by
      rw [← Finset.add_sum_erase I' _ hm₀]
      ring
    rw [hsplit]
    calc
      ‖∑ m ∈ I'.erase m₀,
          (overlap ψ (b m) : ℂ) *
            Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ))‖
          ≤ ∑ m ∈ I'.erase m₀,
              ‖(overlap ψ (b m) : ℂ) *
                Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
      _ = ∑ m ∈ I'.erase m₀, overlap ψ (b m) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hexp : ‖Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ))‖ = 1 := by
              rw [mul_comm]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [norm_mul, hexp, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (overlap_nonneg ψ (b m))]
      _ = pRel - p₀ := by
            have := Finset.add_sum_erase I' (fun m ↦ overlap ψ (b m)) hm₀
            linarith
  have hball : ‖Z - (p₀ : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m₀ : ℝ) : ℂ))‖ <
      p₀ * sin (π * ξ / 3) := by
    calc
      ‖Z - (p₀ : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m₀ : ℝ) : ℂ))‖
          ≤ ‖Z - ∑ m ∈ I', (overlap ψ (b m) : ℂ) *
                Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ))‖ +
            ‖(∑ m ∈ I', (overlap ψ (b m) : ℂ) *
                Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m : ℝ) : ℂ))) -
              (p₀ : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam m₀ : ℝ) : ℂ))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < pRel * beta δ ξ + (pRel - p₀) := add_lt_add_of_lt_of_le hZ htail_le
      _ < pRel * ((1 - δ) * sin (π * ξ / 3)) := by unfold beta; nlinarith
      _ < p₀ * sin (π * ξ / 3) := by nlinarith
  exact ne_zero_and_angleNorm_sub_arg_lt hp0_pos (by positivity) (by nlinarith [pi_pos]) hball

end Section3Main

section NonVacuity

/-- Intended-domain joint non-vacuity witness on a 2-level quantum system (`Fin 2`, 1 qubit)
with distinct eigenvalues `e^{i π/4}` and `e^{-i π/3}` and a genuinely inexact initial state
`|ψ⟩ = √(99/100) |0⟩ + √(1/100) |1⟩` (`p₀ = 99/100`, matching Section 3 of `arXiv:2302.02454`),
jointly inhabiting all hypotheses of `lemma_1`, `theorem_1`, `lemma_2`, `theorem_2`, and
`remark_2_tradeoff`. -/
theorem witness_nonvacuous :
    ∃ (U : unitaryGroup (Fin 2) ℂ) (ψ ψ₀ : EuclideanSpace ℂ (Fin 2)) (lam₀ δ ξ ε η : ℝ),
      ‖ψ‖ = 1 ∧ ‖ψ₀‖ = 1 ∧
      Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀ ∧
      overlap ψ ψ₀ = 99 / 100 ∧
      δ < 2 * Real.sqrt 3 - 3 ∧
      1 - δ < overlap ψ ψ₀ ∧
      xiLowerBound δ < ξ ∧ ξ < 1 ∧
      0 < ε ∧ ε ≤ ξ ∧ 0 < η ∧ η ≤ 1 := by
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then π / 4 else -(π / 3)
  let U : unitaryGroup (Fin 2) ℂ :=
    ⟨Matrix.diagonal (fun i : Fin 2 ↦ Complex.exp (Complex.I * lam i)), by
      rw [mem_unitaryGroup_iff]
      ext i j
      simp only [Matrix.mul_apply, star_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, RCLike.star_def]
          rw [mul_comm, RCLike.conj_mul]
          have hnorm : ‖Complex.exp (Complex.I * (lam i : ℂ))‖ = 1 := by
            rw [mul_comm]
            exact Complex.norm_exp_ofReal_mul_I (lam i)
          simp [hnorm]
        · simp [hij, Ne.symm hij]
      · intro k _ hk
        simp [hk.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi⟩
  let ψ₀ : EuclideanSpace ℂ (Fin 2) := Cslib.Quantum.ket (0 : Fin 2)
  let ψ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then (Real.sqrt (99 / 100) : ℂ) else (Real.sqrt (1 / 100) : ℂ))
  have hψ₀ : ‖ψ₀‖ = 1 := Cslib.Quantum.norm_ket 0
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [ψ, Fin.isValue, ↓reduceIte, one_ne_zero, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99 / 100),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      norm_num
    nlinarith [norm_nonneg ψ]
  have heig : Cslib.Quantum.unitaryEquiv U ψ₀ =
      Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) • ψ₀ := by
    ext i
    simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ψ₀, Cslib.Quantum.ket_apply, U, Matrix.diagonal_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, lam]
    fin_cases i <;> simp
  have hoverlap : overlap ψ ψ₀ = 99 / 100 := by
    rw [show ψ₀ = Cslib.Quantum.ket (0 : Fin 2) from rfl, overlap_ket]
    simp only [ψ, Fin.isValue, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99 / 100)]
  have hsqrt3_gt : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hδ : (1 / 50 : ℝ) < 2 * Real.sqrt 3 - 3 := by linarith
  have hξ_lo : xiLowerBound (1 / 50) < 1 / 10 := by
    have hb := (remark_1_bounds (δ := 1 / 50) (by norm_num) hδ).2
    linarith
  exact ⟨U, ψ, ψ₀, π / 4, 1 / 50, 1 / 10, 1 / 100, 1 / 20,
    hψ, hψ₀, heig, hoverlap, hδ, by linarith, hξ_lo, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end NonVacuity

end Papers.arxiv_2302_02454
