module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R Sowinski, Jonathan
   Carroll-Nellenback, Robert N Markwick, Jordi Piñero, Marcelo Gleiser, Artemy Kolchinsky,
   Gourab Ghoshal, Adam Frank, "Semantic Information in a model of Resource Gathering Agents",
   arXiv:2304.03286 (v2), https://arxiv.org/abs/2304.03286, DOI:
   https://doi.org/10.1103/PRXLife.1.023003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteEllipticIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2304_03286.Model
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometric Dilation and the Viability Plateau Lower Bound

This module formalizes the geometric mistargeting analysis of Appendix D (Equations (19)--(21),
and Figure 7) and the resulting expected dilation, asymptotic regimes, and viability plateau lower
bound of Section III (Equations (6)--(10)) of
*Semantic Information in a model of Resource Gathering Agents* (`arXiv:2304.03286v2`).

## Main declarations

* `Papers.arxiv_2304_03286.scrambledTravelDist`,
  `Papers.arxiv_2304_03286.scrambledTravelDist_spec`: path length
  $y \cos \theta - \sqrt{r^2 - y^2 \sin^2 \theta}$ to first enter the collection disk of radius $r$
  around a resource at distance $y > r$ under angular misalignment $\theta$, together with its
  circle-intersection and minimality properties (Appendix D, Figure 7).
* `Papers.arxiv_2304_03286.angularDilation`,
  `Papers.arxiv_2304_03286.scrambledTravelDist_eq_add_dilation`,
  `Papers.arxiv_2304_03286.angularDilation_nonneg`: angular dilation factor $\lambda(\theta)$
  (Appendix D, Equation (19)).
* `Papers.arxiv_2304_03286.expectedDilationByNoise`,
  `Papers.arxiv_2304_03286.expectedDilation`,
  `Papers.arxiv_2304_03286.expectedDilationByNoise_eq_intervalAverage`,
  `Papers.arxiv_2304_03286.expectedDilation_eq_expectedDilationByNoise`: expected dilation
  averaged uniformly over $[-\pi\eta, \pi\eta]$ expressed via Legendre's incomplete elliptic
  integral of the second kind (Appendix D, Equation (21); Section III, Equation (6)).
* `Papers.arxiv_2304_03286.expectedDilationByNoise_nonneg`,
  `Papers.arxiv_2304_03286.expectedDilationByNoise_mono_y`,
  `Papers.arxiv_2304_03286.maxDilation`: nonnegativity, monotonicity in resource distance
  $y \in (r, R]$, and worst-case dilation $\lambda^{\max}$ at $y = R$.
* `Papers.arxiv_2304_03286.expectedDilationByNoise_small_noise_asymptotics`,
  `Papers.arxiv_2304_03286.expectedDilation_near_collection_asymptotics`: small-noise
  ($\eta \to 0$, Section III, Equation (7)) and near-collection ($y \to r^+$, Section III,
  Equation (8)) asymptotic regimes.
* `Papers.arxiv_2304_03286.rescaledViabilityRatio`,
  `Papers.arxiv_2304_03286.viabilityLowerBoundRHS`,
  `Papers.arxiv_2304_03286.one_sub_maxDilation_eq_viabilityLowerBoundRHS`,
  `Papers.arxiv_2304_03286.viabilityLowerBoundRHS_le_rescaledViabilityRatio`: rescaled viability
  ratio $(1 + \lambda^{\max})^{-1}$ (Equation (9)) and its explicit lower bound above the semantic
  threshold (Section III, Equation (10)).

## Source correspondence

* `main.tex` (Section III and Appendix D):
  - Appendix D, Figure 7: `scrambledTravelDist`, `scrambledTravelDist_spec`.
  - Appendix D, Equations (19)--(21): `angularDilation`,
    `scrambledTravelDist_eq_add_dilation`, `angularDilation_nonneg`,
    `expectedDilationByNoise`, `expectedDilationByNoise_eq_intervalAverage`.
  - Section III, Equation (6): `expectedDilation`,
    `expectedDilation_eq_expectedDilationByNoise`, `expectedDilationByNoise_nonneg`,
    `expectedDilationByNoise_mono_y`, `maxDilation`.
  - Section III, Equations (7)--(8):
    `expectedDilationByNoise_small_noise_asymptotics`,
    `expectedDilation_near_collection_asymptotics`.
  - Section III, Equations (9)--(10):
    `rescaledViabilityRatio`, `viabilityLowerBoundRHS`,
    `one_sub_maxDilation_eq_viabilityLowerBoundRHS`,
    `viabilityLowerBoundRHS_le_rescaledViabilityRatio`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2304_03286

/-- Distance traveled by a mistargeted agent along its heading ray to first reach the collection
radius `r` of a resource at distance `y` and misalignment angle `θ`
(Appendix D, Figure 7). -/
def scrambledTravelDist (y r θ : ℝ) : ℝ :=
  y * Real.cos θ - Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2)

/-- Definitional unfolding of `scrambledTravelDist`. -/
theorem scrambledTravelDist_def (y r θ : ℝ) :
    scrambledTravelDist y r θ = y * Real.cos θ - Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) := by
  unfold scrambledTravelDist
  rfl

private lemma sin_sq_bound_of_mul_abs_sin_le {y r θ : ℝ} (hy : 0 ≤ y) (hr : 0 < r)
    (hsin : y * |Real.sin θ| ≤ r) :
    y ^ 2 * Real.sin θ ^ 2 ≤ r ^ 2 := by
  have h1 : (y * |Real.sin θ|) ^ 2 ≤ r ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg hy (abs_nonneg _)), abs_of_pos hr]
      exact hsin)
  calc
    y ^ 2 * Real.sin θ ^ 2 = (y * |Real.sin θ|) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ r ^ 2 := h1

/-- Geometric characterization of `scrambledTravelDist y r θ` (Appendix D, Figure 7):
for `0 < r < y`, `|θ| ≤ π / 2`, and `y * |sin θ| ≤ r`, `t = scrambledTravelDist y r θ` is
nonnegative, lies on the collection circle `(y sin θ)² + (y cos θ - t)² = r²`, and is minimal
among all `t' ≥ 0` on that circle. -/
theorem scrambledTravelDist_spec {y r θ : ℝ} (hr : 0 < r) (hry : r < y)
    (hθ : |θ| ≤ Real.pi / 2) (hsin : y * |Real.sin θ| ≤ r) :
    0 ≤ scrambledTravelDist y r θ ∧
      (y * Real.sin θ) ^ 2 + (y * Real.cos θ - scrambledTravelDist y r θ) ^ 2 = r ^ 2 ∧
      ∀ t' : ℝ, 0 ≤ t' → (y * Real.sin θ) ^ 2 + (y * Real.cos θ - t') ^ 2 = r ^ 2 →
        scrambledTravelDist y r θ ≤ t' := by
  have hy : 0 < y := lt_trans hr hry
  have hrad_nonneg : 0 ≤ r ^ 2 - y ^ 2 * Real.sin θ ^ 2 :=
    sub_nonneg.mpr (sin_sq_bound_of_mul_abs_sin_le (le_of_lt hy) hr hsin)
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
  have hycos_nonneg : 0 ≤ y * Real.cos θ := mul_nonneg (le_of_lt hy) hcos_nonneg
  have hsq_lt : r ^ 2 - y ^ 2 * Real.sin θ ^ 2 ≤ (y * Real.cos θ) ^ 2 := by
    have hid : (y * Real.cos θ) ^ 2 - (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) = y ^ 2 - r ^ 2 := by
      calc
        (y * Real.cos θ) ^ 2 - (r ^ 2 - y ^ 2 * Real.sin θ ^ 2)
            = y ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - r ^ 2 := by ring
        _ = y ^ 2 * 1 - r ^ 2 := by rw [Real.sin_sq_add_cos_sq]
        _ = y ^ 2 - r ^ 2 := by ring
    nlinarith
  have hsqrt_le : Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) ≤ y * Real.cos θ :=
    (Real.sqrt_le_iff).mpr ⟨hycos_nonneg, hsq_lt⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [scrambledTravelDist]
    linarith
  · rw [scrambledTravelDist]
    have hsub : y * Real.cos θ - (y * Real.cos θ - Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2)) =
        Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) := by ring
    rw [hsub, Real.sq_sqrt hrad_nonneg]
    ring
  · intro t' _ ht'
    rw [scrambledTravelDist]
    have hsq_eq : (y * Real.cos θ - t') ^ 2 = Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hrad_nonneg]
      linarith [show (y * Real.sin θ) ^ 2 = y ^ 2 * Real.sin θ ^ 2 by ring]
    have habs_le : y * Real.cos θ - t' ≤ Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) := by
      calc
        y * Real.cos θ - t' ≤ |y * Real.cos θ - t'| := le_abs_self _
        _ = Real.sqrt ((y * Real.cos θ - t') ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ = Real.sqrt (Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) ^ 2) := by rw [hsq_eq]
        _ = Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) := Real.sqrt_sq (Real.sqrt_nonneg _)
    linarith

/-- Angular dilation factor `λ(θ)` measuring the fractional extra travel distance incurred by
angular misalignment `θ` (Appendix D, Equation (19)). -/
def angularDilation (y r θ : ℝ) : ℝ :=
  r / y - 1 + Real.cos θ - Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2)

/-- Definitional unfolding of `angularDilation`. -/
theorem angularDilation_def (y r θ : ℝ) :
    angularDilation y r θ = r / y - 1 + Real.cos θ - Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2) := by
  unfold angularDilation
  rfl

/-- Decomposition of the mistargeted travel distance into the unscrambled distance `y - r` plus
the dilated increment `angularDilation y r θ * y` (Appendix D, Equation (19)). -/
theorem scrambledTravelDist_eq_add_dilation {y r θ : ℝ} (hy : 0 < y) :
    scrambledTravelDist y r θ = (y - r) + angularDilation y r θ * y := by
  rw [scrambledTravelDist, angularDilation]
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have hmul_sqrt : Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2) * y =
      Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) := by
    calc
      Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2) * y
          = Real.sqrt (y ^ 2) * Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2) := by
            rw [Real.sqrt_sq (le_of_lt hy), mul_comm]
      _ = Real.sqrt (y ^ 2 * ((r / y) ^ 2 - Real.sin θ ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg y) _).symm
      _ = Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) := by
            congr 1
            field_simp [hy_ne]
  calc
    y * Real.cos θ - Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2)
        = y * Real.cos θ - Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2) * y := by rw [hmul_sqrt]
    _ = (y - r) + (r / y - 1 + Real.cos θ - Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2)) * y := by
          field_simp [hy_ne]
          ring

/-- Nonnegativity of the angular dilation factor `angularDilation y r θ` in the sub-critical
collection regime `0 < r < y`, `|θ| ≤ π / 2`, and `y * |sin θ| ≤ r`. -/
theorem angularDilation_nonneg {y r θ : ℝ} (hr : 0 < r) (hry : r < y)
    (hθ : |θ| ≤ Real.pi / 2) (hsin : y * |Real.sin θ| ≤ r) :
    0 ≤ angularDilation y r θ := by
  have hy : 0 < y := lt_trans hr hry
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
  have hrad_nonneg : 0 ≤ r ^ 2 - y ^ 2 * Real.sin θ ^ 2 :=
    sub_nonneg.mpr (sin_sq_bound_of_mul_abs_sin_le (le_of_lt hy) hr hsin)
  have h1mcos_le : y * (1 - Real.cos θ) ≤ r := by
    have hid : (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 := by
      calc
        (1 - Real.cos θ) * (1 + Real.cos θ) = 1 - Real.cos θ ^ 2 := by ring
        _ = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have h1p : 1 ≤ 1 + Real.cos θ := by linarith
    have hsin_le1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hysin_sq : y * Real.sin θ ^ 2 ≤ r := by
      calc
        y * Real.sin θ ^ 2 = (y * |Real.sin θ|) * |Real.sin θ| := by rw [← sq_abs]; ring
        _ ≤ r * 1 := mul_le_mul hsin hsin_le1 (abs_nonneg _) (le_of_lt hr)
        _ = r := mul_one r
    have hy1mcos_nonneg : 0 ≤ y * (1 - Real.cos θ) :=
      mul_nonneg (le_of_lt hy) (sub_nonneg.mpr (Real.cos_le_one θ))
    calc
      y * (1 - Real.cos θ) ≤ (y * (1 - Real.cos θ)) * (1 + Real.cos θ) :=
        le_mul_of_one_le_right hy1mcos_nonneg h1p
      _ = y * ((1 - Real.cos θ) * (1 + Real.cos θ)) := by ring
      _ = y * Real.sin θ ^ 2 := by rw [hid]
      _ ≤ r := hysin_sq
  have hr_sub_nonneg : 0 ≤ r - y * (1 - Real.cos θ) := sub_nonneg.mpr h1mcos_le
  have hsq_le : r ^ 2 - y ^ 2 * Real.sin θ ^ 2 ≤ (r - y * (1 - Real.cos θ)) ^ 2 := by
    have hdiff : (r - y * (1 - Real.cos θ)) ^ 2 - (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) =
        2 * y * (y - r) * (1 - Real.cos θ) := by
      calc
        (r - y * (1 - Real.cos θ)) ^ 2 - (r ^ 2 - y ^ 2 * Real.sin θ ^ 2)
            = y ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + y ^ 2 - 2 * y ^ 2 * Real.cos θ -
              2 * r * y * (1 - Real.cos θ) := by ring
        _ = y ^ 2 * 1 + y ^ 2 - 2 * y ^ 2 * Real.cos θ - 2 * r * y * (1 - Real.cos θ) := by
              rw [Real.sin_sq_add_cos_sq]
        _ = 2 * y * (y - r) * (1 - Real.cos θ) := by ring
    have hnonneg : 0 ≤ 2 * y * (y - r) * (1 - Real.cos θ) := by
      have : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
      positivity
    linarith
  have hsqrt_le : Real.sqrt (r ^ 2 - y ^ 2 * Real.sin θ ^ 2) ≤ r - y * (1 - Real.cos θ) :=
    (Real.sqrt_le_iff).mpr ⟨hr_sub_nonneg, hsq_le⟩
  have hdist_ge : y - r ≤ scrambledTravelDist y r θ := by
    rw [scrambledTravelDist]
    linarith
  rw [scrambledTravelDist_eq_add_dilation hy] at hdist_ge
  have hmul_nonneg : 0 ≤ angularDilation y r θ * y := by linarith
  exact nonneg_of_mul_nonneg_left hmul_nonneg hy

/-- Expected angular dilation `𝔼_η[λ]` for noise strength `η` and resource distance `y`
(Appendix D, Equation (21)). -/
def expectedDilationByNoise (y r η : ℝ) : ℝ :=
  r / y - 1 + Real.sin (Real.pi * η) / (Real.pi * η) -
    (r / y) * (Real.incompleteEllipticE (Real.pi * η) ((y / r) ^ 2) / (Real.pi * η))

/-- Expected dilation factor `λ` as a function of transfer entropy `𝒯`
(Section III, Equation (6)). -/
def expectedDilation (y r T : ℝ) : ℝ :=
  (r / y) * (1 - ((2 : ℝ) ^ T / Real.pi) *
    Real.incompleteEllipticE (Real.pi / (2 : ℝ) ^ T) ((y / r) ^ 2)) -
    (1 - ((2 : ℝ) ^ T / Real.pi) * Real.sin (Real.pi / (2 : ℝ) ^ T))

private lemma abs_sin_le_div_of_abs_le_arcsin {r y θ : ℝ} (hr : 0 < r) (hry : r < y)
    (hθ : |θ| ≤ Real.arcsin (r / y)) :
    |Real.sin θ| ≤ r / y := by
  have hy : 0 < y := lt_trans hr hry
  have hdiv_pos : 0 < r / y := div_pos hr hy
  have hdiv_lt_one : r / y < 1 := (div_lt_one hy).mpr hry
  have harc_le : Real.arcsin (r / y) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have habs_sin : |Real.sin θ| = Real.sin |θ| := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (le_trans (le_trans (by rwa [abs_of_nonneg h0] at hθ) harc_le)
          (by linarith [Real.pi_pos])))]
    · have hneg_nonneg : 0 ≤ -θ := neg_nonneg.mpr h0
      have hsin_neg_nonneg : 0 ≤ Real.sin (-θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hneg_nonneg
          (le_trans (le_trans (by rwa [abs_of_nonpos h0] at hθ) harc_le)
            (by linarith [Real.pi_pos]))
      have hsin_nonpos : Real.sin θ ≤ 0 := by
        rw [Real.sin_neg] at hsin_neg_nonneg
        linarith
      rw [abs_of_nonpos hsin_nonpos, abs_of_nonpos h0, Real.sin_neg]
  rw [habs_sin]
  calc
    Real.sin |θ| ≤ Real.sin (Real.arcsin (r / y)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg θ, Real.pi_pos]) harc_le hθ
    _ = r / y := Real.sin_arcsin (by linarith) (le_of_lt hdiv_lt_one)

/-- Uniform angular average of `angularDilation y r θ` over `[-π η, π η]` equals
`expectedDilationByNoise y r η` in the sub-critical regime `0 < η ≤ arcsin(r / y) / π`
(Appendix D, Equations (19)--(21)). -/
theorem expectedDilationByNoise_eq_intervalAverage {y r η : ℝ} (hr : 0 < r) (hry : r < y)
    (hη0 : 0 < η) (hηc : η ≤ Real.arcsin (r / y) / Real.pi) :
    (2 * Real.pi * η)⁻¹ * ∫ θ in (-Real.pi * η)..(Real.pi * η), angularDilation y r θ =
      expectedDilationByNoise y r η := by
  have hy : 0 < y := lt_trans hr hry
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hy_ne : y ≠ 0 := ne_of_gt hy
  set φ : ℝ := Real.pi * η
  have hφ_pos : 0 < φ := mul_pos Real.pi_pos hη0
  have hφ_ne : φ ≠ 0 := ne_of_gt hφ_pos
  have hφ_le_arc : φ ≤ Real.arcsin (r / y) := by
    have := (le_div_iff₀ Real.pi_pos).mp hηc
    simpa [φ, mul_comm] using this
  have h_end : -Real.pi * η = -φ := by ring
  rw [h_end]
  have hint_const : ∫ _ in (-φ)..φ, (r / y - 1) = 2 * φ * (r / y - 1) := by
    simp [two_mul]
    ring
  have hint_cos : ∫ θ in (-φ)..φ, Real.cos θ = 2 * Real.sin φ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable (-φ) φ)
    rw [hftc, Real.sin_neg]
    ring
  have hsqrt_congr : EqOn (fun θ ↦ Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2))
      (fun θ ↦ (r / y) * Real.sqrt (1 - (y / r) ^ 2 * Real.sin θ ^ 2)) (uIcc (-φ) φ) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    have hθ_abs : |θ| ≤ Real.arcsin (r / y) :=
      le_trans (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) hφ_le_arc
    have hsin_le := abs_sin_le_div_of_abs_le_arcsin hr hry hθ_abs
    have hrad_nonneg : 0 ≤ (r / y) ^ 2 - Real.sin θ ^ 2 := by
      have : |Real.sin θ| ^ 2 ≤ (r / y) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (abs_nonneg _), abs_of_pos (div_pos hr hy)]
        exact hsin_le)
      rw [sq_abs] at this
      linarith
    calc
      Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2)
          = Real.sqrt ((r / y) ^ 2 * (1 - (y / r) ^ 2 * Real.sin θ ^ 2)) := by
            congr 1
            field_simp [hr_ne, hy_ne]
      _ = Real.sqrt ((r / y) ^ 2) * Real.sqrt (1 - (y / r) ^ 2 * Real.sin θ ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
      _ = (r / y) * Real.sqrt (1 - (y / r) ^ 2 * Real.sin θ ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
  have hint_ell : ∫ θ in (-φ)..φ, Real.sqrt (1 - (y / r) ^ 2 * Real.sin θ ^ 2) =
      2 * Real.incompleteEllipticE φ ((y / r) ^ 2) := by
    let g : ℝ → ℝ := fun θ ↦ Real.sqrt (1 - (y / r) ^ 2 * Real.sin θ ^ 2)
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hsplit : ∫ θ in (-φ)..φ, g θ = (∫ θ in (-φ)..0, g θ) + (∫ θ in (0 : ℝ)..φ, g θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-φ) 0) (hg_cont.intervalIntegrable 0 φ)).symm
    have hneg : ∫ θ in (-φ)..0, g θ = ∫ θ in (0 : ℝ)..φ, g θ := by
      have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := φ)
      have heven : (fun x ↦ g (-x)) = g := by
        ext x
        simp [g]
      rw [neg_zero, heven] at hcomp
      exact hcomp.symm
    change ∫ θ in (-φ)..φ, g θ = 2 * Real.incompleteEllipticE φ ((y / r) ^ 2)
    rw [hsplit, hneg, Real.incompleteEllipticE_def]
    ring
  have hint_sqrt : ∫ θ in (-φ)..φ, Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2) =
      (r / y) * (2 * Real.incompleteEllipticE φ ((y / r) ^ 2)) := by
    rw [intervalIntegral.integral_congr hsqrt_congr, intervalIntegral.integral_const_mul, hint_ell]
  have hcont1 : Continuous (fun _ : ℝ ↦ r / y - 1) := continuous_const
  have hcont2 : Continuous Real.cos := Real.continuous_cos
  have hcont3 : Continuous (fun θ : ℝ ↦ Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2)) := by fun_prop
  have hint_split : ∫ θ in (-φ)..φ, angularDilation y r θ =
      (∫ _ in (-φ)..φ, (r / y - 1)) + (∫ θ in (-φ)..φ, Real.cos θ) -
        (∫ θ in (-φ)..φ, Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2)) := by
    have hfn : (fun θ ↦ angularDilation y r θ) =
        fun θ ↦ ((r / y - 1) + Real.cos θ) - Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2) := rfl
    rw [hfn, intervalIntegral.integral_sub
      (f := fun θ ↦ (r / y - 1) + Real.cos θ)
      (g := fun θ ↦ Real.sqrt ((r / y) ^ 2 - Real.sin θ ^ 2))
      ((hcont1.add hcont2).intervalIntegrable (-φ) φ) (hcont3.intervalIntegrable (-φ) φ),
      intervalIntegral.integral_add
      (f := fun _ : ℝ ↦ r / y - 1) (g := Real.cos)
      (hcont1.intervalIntegrable (-φ) φ) (hcont2.intervalIntegrable (-φ) φ)]
  rw [hint_split, hint_const, hint_cos, hint_sqrt, expectedDilationByNoise]
  have h2phi : 2 * Real.pi * η = 2 * φ := by simp [φ, mul_assoc]
  rw [h2phi]
  change (2 * φ)⁻¹ * (2 * φ * (r / y - 1) + 2 * Real.sin φ -
    (r / y) * (2 * Real.incompleteEllipticE φ ((y / r) ^ 2))) =
    r / y - 1 + Real.sin φ / φ - (r / y) * (Real.incompleteEllipticE φ ((y / r) ^ 2) / φ)
  field_simp [hφ_ne]

/-- Equivalence between the transfer-entropy parameterization `expectedDilation y r T` (Eq. (6))
and the noise-strength parameterization `expectedDilationByNoise y r (2 ^ (-T))` (Eq. (21)). -/
theorem expectedDilation_eq_expectedDilationByNoise (y r T : ℝ) :
    expectedDilation y r T = expectedDilationByNoise y r ((2 : ℝ) ^ (-T)) := by
  rw [expectedDilation, expectedDilationByNoise]
  have h2T_ne : (2 : ℝ) ^ T ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) T)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrpow : (2 : ℝ) ^ (-T) = ((2 : ℝ) ^ T)⁻¹ := Real.rpow_neg (by norm_num) T
  have harg : Real.pi * (2 : ℝ) ^ (-T) = Real.pi / (2 : ℝ) ^ T := by
    rw [hrpow, div_eq_mul_inv]
  rw [harg]
  field_simp [h2T_ne, hpi_ne]
  ring

/-- Nonnegativity of `expectedDilationByNoise y r η` in the sub-critical regime
`0 < r < y` and `0 < η ≤ arcsin(r / y) / π`. -/
theorem expectedDilationByNoise_nonneg {y r η : ℝ} (hr : 0 < r) (hry : r < y)
    (hη0 : 0 < η) (hηc : η ≤ Real.arcsin (r / y) / Real.pi) :
    0 ≤ expectedDilationByNoise y r η := by
  rw [← expectedDilationByNoise_eq_intervalAverage hr hry hη0 hηc]
  have hy : 0 < y := lt_trans hr hry
  have hφ_pos : 0 < Real.pi * η := mul_pos Real.pi_pos hη0
  have hφ_le_arc : Real.pi * η ≤ Real.arcsin (r / y) := by
    have := (le_div_iff₀ Real.pi_pos).mp hηc
    simpa [mul_comm] using this
  have harc_le : Real.arcsin (r / y) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hint_nonneg : 0 ≤ ∫ θ in (-Real.pi * η)..(Real.pi * η), angularDilation y r θ := by
    refine intervalIntegral.integral_nonneg (by linarith) (fun θ hθ ↦ ?_)
    have hθ_abs : |θ| ≤ Real.pi * η := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hθ_pi2 : |θ| ≤ Real.pi / 2 := le_trans hθ_abs (le_trans hφ_le_arc harc_le)
    have hsin_le : |Real.sin θ| ≤ r / y :=
      abs_sin_le_div_of_abs_le_arcsin hr hry (le_trans hθ_abs hφ_le_arc)
    have hysin : y * |Real.sin θ| ≤ r := by linarith [(le_div_iff₀ hy).mp hsin_le]
    exact angularDilation_nonneg hr hry hθ_pi2 hysin
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) hint_nonneg

private lemma sub_sqrt_sq_sub_eq_div {u s : ℝ} (hu : 0 < u) (hs : s ^ 2 ≤ u ^ 2) :
    u - Real.sqrt (u ^ 2 - s ^ 2) = s ^ 2 / (u + Real.sqrt (u ^ 2 - s ^ 2)) := by
  have hden : 0 < u + Real.sqrt (u ^ 2 - s ^ 2) :=
    add_pos_of_pos_of_nonneg hu (Real.sqrt_nonneg _)
  rw [eq_div_iff (ne_of_gt hden)]
  calc
    (u - Real.sqrt (u ^ 2 - s ^ 2)) * (u + Real.sqrt (u ^ 2 - s ^ 2))
        = u ^ 2 - Real.sqrt (u ^ 2 - s ^ 2) ^ 2 := by ring
    _ = u ^ 2 - (u ^ 2 - s ^ 2) := by rw [Real.sq_sqrt (sub_nonneg.mpr hs)]
    _ = s ^ 2 := by ring

private lemma angularDilation_mono_y {r y₁ y₂ θ : ℝ} (hr : 0 < r) (hry₁ : r < y₁)
    (hy₁₂ : y₁ ≤ y₂) (hsin₂ : y₂ * |Real.sin θ| ≤ r) :
    angularDilation y₁ r θ ≤ angularDilation y₂ r θ := by
  have hy₁ : 0 < y₁ := lt_trans hr hry₁
  have hy₂ : 0 < y₂ := lt_of_lt_of_le hy₁ hy₁₂
  set u₁ : ℝ := r / y₁
  set u₂ : ℝ := r / y₂
  set s : ℝ := |Real.sin θ|
  have hu₂_pos : 0 < u₂ := div_pos hr hy₂
  have hu₂_le_u₁ : u₂ ≤ u₁ := div_le_div_of_nonneg_left (le_of_lt hr) hy₁ hy₁₂
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hu₂_pos hu₂_le_u₁
  have hs_le_u₂ : s ≤ u₂ := (le_div_iff₀ hy₂).mpr (by linarith [hsin₂])
  have hs_sq_u₂ : s ^ 2 ≤ u₂ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (abs_nonneg _), abs_of_pos hu₂_pos]; exact hs_le_u₂)
  have hs_sq_u₁ : s ^ 2 ≤ u₁ ^ 2 := le_trans hs_sq_u₂ (sq_le_sq.mpr (by
    rw [abs_of_pos hu₂_pos, abs_of_pos hu₁_pos]; exact hu₂_le_u₁))
  have hden₂_pos : 0 < u₂ + Real.sqrt (u₂ ^ 2 - s ^ 2) :=
    add_pos_of_pos_of_nonneg hu₂_pos (Real.sqrt_nonneg _)
  have hsqrt_mono : Real.sqrt (u₂ ^ 2 - s ^ 2) ≤ Real.sqrt (u₁ ^ 2 - s ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hfrac_le : s ^ 2 / (u₁ + Real.sqrt (u₁ ^ 2 - s ^ 2)) ≤
      s ^ 2 / (u₂ + Real.sqrt (u₂ ^ 2 - s ^ 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg s) hden₂_pos (add_le_add hu₂_le_u₁ hsqrt_mono)
  rw [angularDilation, angularDilation]
  change u₁ - 1 + Real.cos θ - Real.sqrt (u₁ ^ 2 - Real.sin θ ^ 2) ≤
    u₂ - 1 + Real.cos θ - Real.sqrt (u₂ ^ 2 - Real.sin θ ^ 2)
  rw [← sq_abs (Real.sin θ)]
  have h1 := sub_sqrt_sq_sub_eq_div hu₁_pos hs_sq_u₁
  have h2 := sub_sqrt_sq_sub_eq_div hu₂_pos hs_sq_u₂
  linarith

/-- Monotonicity of `expectedDilationByNoise y r η` in the resource distance `y ∈ (r, R]`
for sub-critical noise `0 < η ≤ arcsin(r / R) / π` (Section III). -/
theorem expectedDilationByNoise_mono_y {r R y₁ y₂ η : ℝ} (hr : 0 < r) (hry₁ : r < y₁)
    (hy₁₂ : y₁ ≤ y₂) (hy₂R : y₂ ≤ R) (hη0 : 0 < η)
    (hηc : η ≤ Real.arcsin (r / R) / Real.pi) :
    expectedDilationByNoise y₁ r η ≤ expectedDilationByNoise y₂ r η := by
  have hy₁ : 0 < y₁ := lt_trans hr hry₁
  have hy₂ : 0 < y₂ := lt_of_lt_of_le hy₁ hy₁₂
  have harc_R_y₂ : Real.arcsin (r / R) ≤ Real.arcsin (r / y₂) :=
    Real.arcsin_le_arcsin (div_le_div_of_nonneg_left (le_of_lt hr) hy₂ hy₂R)
  have harc_y₂_y₁ : Real.arcsin (r / y₂) ≤ Real.arcsin (r / y₁) :=
    Real.arcsin_le_arcsin (div_le_div_of_nonneg_left (le_of_lt hr) hy₁ hy₁₂)
  have hηc₂ : η ≤ Real.arcsin (r / y₂) / Real.pi :=
    le_trans hηc (div_le_div_of_nonneg_right harc_R_y₂ (le_of_lt Real.pi_pos))
  have hηc₁ : η ≤ Real.arcsin (r / y₁) / Real.pi :=
    le_trans hηc₂ (div_le_div_of_nonneg_right harc_y₂_y₁ (le_of_lt Real.pi_pos))
  rw [← expectedDilationByNoise_eq_intervalAverage hr hry₁ hη0 hηc₁,
    ← expectedDilationByNoise_eq_intervalAverage hr (lt_of_lt_of_le hry₁ hy₁₂) hη0 hηc₂]
  have hφ_le_arc₂ : Real.pi * η ≤ Real.arcsin (r / y₂) := by
    have := (le_div_iff₀ Real.pi_pos).mp hηc₂
    simpa [mul_comm] using this
  have hcont₁ : Continuous (fun θ ↦ angularDilation y₁ r θ) := by dsimp [angularDilation]; fun_prop
  have hcont₂ : Continuous (fun θ ↦ angularDilation y₂ r θ) := by dsimp [angularDilation]; fun_prop
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  refine intervalIntegral.integral_mono_on (by linarith [mul_pos Real.pi_pos hη0])
    (hcont₁.intervalIntegrable _ _) (hcont₂.intervalIntegrable _ _) (fun θ hθ ↦ ?_)
  have hθ_abs : |θ| ≤ Real.pi * η := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
  have hsin₂ : |Real.sin θ| ≤ r / y₂ :=
    abs_sin_le_div_of_abs_le_arcsin hr (lt_of_lt_of_le hry₁ hy₁₂) (le_trans hθ_abs hφ_le_arc₂)
  exact angularDilation_mono_y hr hry₁ hy₁₂ (by linarith [(le_div_iff₀ hy₂).mp hsin₂])

/-- Maximum expected dilation `λ^max = expectedDilation R r T` achieved at the outer sensing
boundary `y = R` (Section III). -/
def maxDilation (r R T : ℝ) : ℝ :=
  expectedDilation R r T

private lemma integral_sin_zero_left (t : ℝ) :
    ∫ x in (0 : ℝ)..t, Real.sin x = 1 - Real.cos t := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin x) x := by
    intro x _
    have h := (Real.hasDerivAt_cos x).neg
    have hfn : (-Real.cos) = fun s : ℝ ↦ -Real.cos s := rfl
    rw [hfn] at h
    simpa using h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_sin.intervalIntegrable 0 t)
  simp only [Real.cos_zero] at hftc
  linarith

private lemma sin_sub_cubic_bound_nonneg {φ : ℝ} (hφ : 0 ≤ φ) :
    |Real.sin φ - (φ - φ ^ 3 / 6)| ≤ φ ^ 5 / 120 := by
  have hsin_ub : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp
    · linarith [Real.sin_gt_sub_cube hpos]
  let g₃ : ℝ → ℝ := fun x ↦ x - x ^ 3 / 6
  let g₄ : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24
  have hg₃_cont : Continuous g₃ := by dsimp [g₃]; fun_prop
  have hg₄_cont : Continuous g₄ := by dsimp [g₄]; fun_prop
  have hcos_ub : ∀ t ∈ Icc (0 : ℝ) φ, Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have hcub : ∫ x in (0 : ℝ)..t, g₃ x = t ^ 2 / 2 - t ^ 4 / 24 := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 4 / 24) (g₃ x) x := by
        intro x _
        convert ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 24) using 1
        dsimp [g₃]; norm_num; ring
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hg₃_cont.intervalIntegrable (μ := volume) 0 t)
    have hmono := intervalIntegral.integral_mono_on ht.1
      (hg₃_cont.intervalIntegrable (μ := volume) 0 t)
      (Real.continuous_sin.intervalIntegrable 0 t) (fun x hx ↦ hsin_ub x hx.1)
    rw [integral_sin_zero_left, hcub] at hmono
    linarith
  have hftc_end := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable 0 φ)
  have hpoly_end : ∫ x in (0 : ℝ)..φ, g₄ x = φ - φ ^ 3 / 6 + φ ^ 5 / 120 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) φ,
        HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120) (g₄ x) x := by
      intro x _
      convert ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120) using 1
      · rfl
      · dsimp [g₄]; ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hg₄_cont.intervalIntegrable (μ := volume) 0 φ)
  have hmono_end := intervalIntegral.integral_mono_on hφ
    (Real.continuous_cos.intervalIntegrable 0 φ)
    (hg₄_cont.intervalIntegrable (μ := volume) 0 φ) hcos_ub
  rw [hftc_end, hpoly_end] at hmono_end
  simp only [Real.sin_zero] at hmono_end
  rw [abs_of_nonneg (sub_nonneg.mpr (hsin_ub φ hφ))]
  linarith

private lemma sin_sub_cubic_bound (φ : ℝ) :
    |Real.sin φ - (φ - φ ^ 3 / 6)| ≤ |φ| ^ 5 / 120 := by
  rcases le_total 0 φ with hφ | hφ
  · rw [abs_of_nonneg hφ]
    exact sin_sub_cubic_bound_nonneg hφ
  · rw [abs_of_nonpos hφ]
    have h1 := sin_sub_cubic_bound_nonneg (neg_nonneg.mpr hφ)
    have heq : |Real.sin (-φ) - (-φ - (-φ) ^ 3 / 6)| = |Real.sin φ - (φ - φ ^ 3 / 6)| := by
      rw [Real.sin_neg, ← abs_neg]; congr 1; ring
    rwa [heq] at h1

/-- Small-noise asymptotic expansion of `expectedDilationByNoise y r η` as `η → 0`
(Section III, Equation (7)):
`expectedDilationByNoise y r η = (π² / 6) * ((y - r) / r) * η² + O(η⁴)` along `𝓝[≠] 0`. -/
theorem expectedDilationByNoise_small_noise_asymptotics {y r : ℝ} (hr : 0 < r) (hry : r < y) :
    (fun η ↦ expectedDilationByNoise y r η - (Real.pi ^ 2 / 6) * ((y - r) / r) * η ^ 2)
      =O[𝓝[≠] 0] fun η ↦ η ^ 4 := by
  have hy : 0 < y := lt_trans hr hry
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have hE_bigO := Real.incompleteEllipticE_sub_cubic_isBigO ((y / r) ^ 2)
  rw [Asymptotics.isBigO_iff] at hE_bigO ⊢
  rcases hE_bigO with ⟨C, hE_ev⟩
  refine ⟨(|C| * (r / y) + 1 / 120) * Real.pi ^ 4, ?_⟩
  have hcomp : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      ‖Real.incompleteEllipticE (Real.pi * η) ((y / r) ^ 2) -
        (Real.pi * η - ((y / r) ^ 2 / 6) * (Real.pi * η) ^ 3)‖ ≤
        C * ‖(Real.pi * η) ^ 5‖ := by
    have hcont : ContinuousAt (fun η : ℝ ↦ Real.pi * η) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    have h0 : (fun η : ℝ ↦ Real.pi * η) 0 = 0 := by simp
    rw [← h0] at hE_ev
    exact nhdsWithin_le_nhds (hcont.tendsto.eventually hE_ev)
  filter_upwards [self_mem_nhdsWithin, hcomp] with η hη0 hE_η
  rw [mem_compl_iff, mem_singleton_iff] at hη0
  set φ : ℝ := Real.pi * η
  have hφ_ne : φ ≠ 0 := mul_ne_zero Real.pi_ne_zero hη0
  set R_sin : ℝ := Real.sin φ - (φ - φ ^ 3 / 6)
  set R_E : ℝ := Real.incompleteEllipticE φ ((y / r) ^ 2) -
    (φ - ((y / r) ^ 2 / 6) * φ ^ 3)
  have hsin_eq : Real.sin φ = φ - φ ^ 3 / 6 + R_sin := by dsimp [R_sin]; ring
  have hE_eq : Real.incompleteEllipticE φ ((y / r) ^ 2) =
      φ - ((y / r) ^ 2 / 6) * φ ^ 3 + R_E := by dsimp [R_E]; ring
  have hdiff_eq : expectedDilationByNoise y r η - (Real.pi ^ 2 / 6) * ((y - r) / r) * η ^ 2 =
      R_sin / φ - (r / y) * (R_E / φ) := by
    rw [expectedDilationByNoise]
    change r / y - 1 + Real.sin φ / φ -
      (r / y) * (Real.incompleteEllipticE φ ((y / r) ^ 2) / φ) -
      (Real.pi ^ 2 / 6) * ((y - r) / r) * η ^ 2 = R_sin / φ - (r / y) * (R_E / φ)
    rw [hsin_eq, hE_eq]
    dsimp [φ]
    field_simp [hφ_ne, hr_ne, hy_ne, Real.pi_ne_zero, hη0]
    ring
  rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hE_η
  have hφ_abs_ne : |φ| ≠ 0 := abs_ne_zero.mpr hφ_ne
  have hR_sin : |R_sin / φ| ≤ (1 / 120) * |φ| ^ 4 := by
    rw [abs_div]
    calc
      |R_sin| / |φ| ≤ (|φ| ^ 5 / 120) / |φ| :=
        div_le_div_of_nonneg_right (sin_sub_cubic_bound φ) (abs_nonneg _)
      _ = (1 / 120) * |φ| ^ 4 := by field_simp [hφ_abs_ne]
  have hR_E : |R_E / φ| ≤ |C| * |φ| ^ 4 := by
    rw [abs_div]
    have hE_abs : |R_E| ≤ |C| * |φ| ^ 5 :=
      le_trans hE_η (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc
      |R_E| / |φ| ≤ (|C| * |φ| ^ 5) / |φ| :=
        div_le_div_of_nonneg_right hE_abs (abs_nonneg _)
      _ = |C| * |φ| ^ 4 := by field_simp [hφ_abs_ne]
  have hφ4 : |φ| ^ 4 = Real.pi ^ 4 * |η| ^ 4 := by
    dsimp [φ]; rw [abs_mul, abs_of_pos Real.pi_pos, mul_pow]
  calc
    |R_sin / φ - (r / y) * (R_E / φ)|
        ≤ |R_sin / φ| + |(r / y) * (R_E / φ)| := abs_sub _ _
    _ = |R_sin / φ| + (r / y) * |R_E / φ| := by rw [abs_mul, abs_of_pos (div_pos hr hy)]
    _ ≤ (1 / 120) * |φ| ^ 4 + (r / y) * (|C| * |φ| ^ 4) :=
        add_le_add hR_sin (mul_le_mul_of_nonneg_left hR_E (by positivity))
    _ = (|C| * (r / y) + 1 / 120) * |φ| ^ 4 := by ring
    _ = ((|C| * (r / y) + 1 / 120) * Real.pi ^ 4) * |η| ^ 4 := by rw [hφ4]; ring

/-- Near-collection asymptotic expansion of `expectedDilation y r T` as `y → r` for `0 < r` and
`1 < T` (Section III, Equation (8)). -/
theorem expectedDilation_near_collection_asymptotics {r T : ℝ} (hr : 0 < r) (hT : 1 < T) :
    (fun y ↦ expectedDilation y r T -
      ((y - r) / r) * (Real.artanh (Real.tan ((Real.pi / 2) * (2 : ℝ) ^ (-T))) /
        ((Real.pi / 2) * (2 : ℝ) ^ (-T)) - 1)) =o[𝓝 r] fun y ↦ y - r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h2T_pos : 0 < (2 : ℝ) ^ T := Real.rpow_pos_of_pos (by norm_num) T
  have h2T_gt_two : 2 < (2 : ℝ) ^ T := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hT
  set φ : ℝ := Real.pi / (2 : ℝ) ^ T
  set c : ℝ := (2 : ℝ) ^ T / Real.pi
  have hφ_pos : 0 < φ := div_pos Real.pi_pos h2T_pos
  have hφ_lt_pi2 : φ < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) h2T_gt_two
  have hE1 : Real.incompleteEllipticE φ 1 = Real.sin φ :=
    Real.incompleteEllipticE_one_right (le_of_lt hφ_pos) (le_of_lt hφ_lt_pi2)
  have hd_div : HasDerivAt (fun y : ℝ ↦ r / y) (-1 / r) r := by
    convert ((hasDerivAt_id r).inv hr_ne).const_mul r using 1
    · ext y; simp [div_eq_mul_inv]
    · simp only [id_eq]; field_simp [hr_ne]
  have hd_param : HasDerivAt (fun y : ℝ ↦ (y / r) ^ 2) (2 / r) r := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ y / r) (1 / r) r := by
      simpa using (hasDerivAt_id r).div_const r
    convert hd1.pow 2 using 1
    field_simp [hr_ne]; ring
  have hd_ell_param1 : HasDerivAt (fun m : ℝ ↦ Real.incompleteEllipticE φ m)
      (-Real.artanh (Real.tan (φ / 2)) + (1 / 2) * Real.sin φ) ((r / r) ^ 2) := by
    convert Real.incompleteEllipticE_hasDerivAt_param_one
      (by rwa [abs_of_pos hφ_pos]) using 1
    simp [hr_ne]
  have hd_factor : HasDerivAt (fun y : ℝ ↦ 1 - c * Real.incompleteEllipticE φ ((y / r) ^ 2))
      (-(c * ((-Real.artanh (Real.tan (φ / 2)) + (1 / 2) * Real.sin φ) * (2 / r)))) r :=
    ((hd_ell_param1.comp r hd_param).const_mul c).const_sub 1
  have hd_full : HasDerivAt (fun y : ℝ ↦ expectedDilation y r T)
      ((1 / r) * (Real.artanh (Real.tan ((Real.pi / 2) * (2 : ℝ) ^ (-T))) /
        ((Real.pi / 2) * (2 : ℝ) ^ (-T)) - 1)) r := by
    have hfn : (fun y : ℝ ↦ expectedDilation y r T) =
        fun y ↦ (r / y) * (1 - c * Real.incompleteEllipticE φ ((y / r) ^ 2)) -
          (1 - c * Real.sin φ) := rfl
    rw [hfn]
    convert (hd_div.mul hd_factor).sub_const (1 - c * Real.sin φ) using 1
    have hhalf : (Real.pi / 2) * (2 : ℝ) ^ (-T) = φ / 2 := by
      dsimp [φ]; rw [Real.rpow_neg (by norm_num), div_eq_mul_inv]; ring
    simp only [div_self hr_ne, one_pow, hE1, hhalf]
    dsimp [c, φ]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2T_ne : (2 : ℝ) ^ T ≠ 0 := ne_of_gt h2T_pos
    field_simp [hr_ne, hpi_ne, h2T_ne]
    ring
  have heval0 : expectedDilation r r T = 0 := by
    rw [expectedDilation]
    change (r / r) * (1 - c * Real.incompleteEllipticE φ ((r / r) ^ 2)) -
      (1 - c * Real.sin φ) = 0
    simp only [div_self hr_ne, one_pow, hE1]
    ring
  refine hd_full.isLittleO.congr' ?_ EventuallyEq.rfl
  filter_upwards with y
  rw [heval0, sub_zero, smul_eq_mul]
  ring

/-- Rescaled viability ratio `V(𝒯) / V_actual = (1 + λ^max)⁻¹` (Section III, Equation (9)). -/
def rescaledViabilityRatio (r R T : ℝ) : ℝ :=
  (1 + maxDilation r R T)⁻¹

/-- Analytical lower bound expression on the rescaled viability plateau above the semantic
threshold `𝒯^c` (Section III, Equation (10)). -/
def viabilityLowerBoundRHS (r R T Tc : ℝ) : ℝ :=
  2 - r / R + ((2 : ℝ) ^ (T - Tc) / Real.arcsin (r / R)) *
    ((r / R) * Real.incompleteEllipticE (Real.arcsin (r / R) / (2 : ℝ) ^ (T - Tc))
      ((R / r) ^ 2) - Real.sin (Real.arcsin (r / R) / (2 : ℝ) ^ (T - Tc)))

/-- Exact algebraic identity `1 - λ^max = viabilityLowerBoundRHS r R T Tc` at the semantic
threshold `Tc = log₂ π - log₂ arcsin(r / R)` (Section III, Equation (10)). -/
theorem one_sub_maxDilation_eq_viabilityLowerBoundRHS {r R T Tc : ℝ} (hr : 0 < r) (hrR : r < R)
    (hTc : Tc = Real.logb 2 Real.pi - Real.logb 2 (Real.arcsin (r / R))) :
    1 - maxDilation r R T = viabilityLowerBoundRHS r R T Tc := by
  have hR : 0 < R := lt_trans hr hrR
  have hdiv_pos : 0 < r / R := div_pos hr hR
  set α : ℝ := Real.arcsin (r / R)
  have hα_pos : 0 < α := Real.arcsin_pos.mpr hdiv_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have h2Tc : (2 : ℝ) ^ Tc = Real.pi / α := by
    rw [hTc, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) Real.pi_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hα_pos]
  have h2_diff : (2 : ℝ) ^ (T - Tc) = ((2 : ℝ) ^ T * α) / Real.pi := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), h2Tc]
    field_simp [hα_ne, Real.pi_ne_zero]
  have h2T_ne : (2 : ℝ) ^ T ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) T)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpref : (2 : ℝ) ^ (T - Tc) / α = (2 : ℝ) ^ T / Real.pi := by
    rw [h2_diff]
    field_simp [hα_ne, hpi_ne]
  have harg : α / (2 : ℝ) ^ (T - Tc) = Real.pi / (2 : ℝ) ^ T := by
    rw [h2_diff]
    field_simp [hα_ne, hpi_ne, h2T_ne]
  rw [maxDilation, expectedDilation, viabilityLowerBoundRHS]
  change 1 - ((r / R) * (1 - ((2 : ℝ) ^ T / Real.pi) *
      Real.incompleteEllipticE (Real.pi / (2 : ℝ) ^ T) ((R / r) ^ 2)) -
      (1 - ((2 : ℝ) ^ T / Real.pi) * Real.sin (Real.pi / (2 : ℝ) ^ T))) =
    2 - r / R + ((2 : ℝ) ^ (T - Tc) / α) *
      ((r / R) * Real.incompleteEllipticE (α / (2 : ℝ) ^ (T - Tc)) ((R / r) ^ 2) -
        Real.sin (α / (2 : ℝ) ^ (T - Tc)))
  rw [hpref, harg]
  ring

/-- Viability plateau lower bound `viabilityLowerBoundRHS r R T Tc ≤ (1 + λ^max)⁻¹` above the
semantic threshold `Tc ≤ T` for `0 < r < R`
(Section III, Equation (10)). -/
theorem viabilityLowerBoundRHS_le_rescaledViabilityRatio {r R T Tc : ℝ} (hr : 0 < r) (hrR : r < R)
    (hTc : Tc = Real.logb 2 Real.pi - Real.logb 2 (Real.arcsin (r / R))) (hT : Tc ≤ T) :
    viabilityLowerBoundRHS r R T Tc ≤ rescaledViabilityRatio r R T := by
  have hR : 0 < R := lt_trans hr hrR
  have hdiv_pos : 0 < r / R := div_pos hr hR
  set α : ℝ := Real.arcsin (r / R)
  have hα_pos : 0 < α := Real.arcsin_pos.mpr hdiv_pos
  have h2Tc : (2 : ℝ) ^ Tc = Real.pi / α := by
    rw [hTc, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) Real.pi_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hα_pos]
  have h2Tc_le : (2 : ℝ) ^ Tc ≤ (2 : ℝ) ^ T :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hT
  have hη_pos : 0 < (2 : ℝ) ^ (-T) := Real.rpow_pos_of_pos (by norm_num) (-T)
  have hη_le : (2 : ℝ) ^ (-T) ≤ α / Real.pi := by
    rw [Real.rpow_neg (by norm_num)]
    have h1 : Real.pi / α ≤ (2 : ℝ) ^ T := by linarith
    have h2T_pos : 0 < (2 : ℝ) ^ T := Real.rpow_pos_of_pos (by norm_num) T
    have h2 := inv_anti₀ (div_pos Real.pi_pos hα_pos) h1
    rwa [inv_div] at h2
  have hmax_nonneg : 0 ≤ maxDilation r R T := by
    rw [maxDilation, expectedDilation_eq_expectedDilationByNoise]
    exact expectedDilationByNoise_nonneg hr hrR hη_pos hη_le
  rw [← one_sub_maxDilation_eq_viabilityLowerBoundRHS hr hrR hTc, rescaledViabilityRatio,
    ← one_div]
  have hden_pos : 0 < 1 + maxDilation r R T := by linarith
  rw [le_div_iff₀ hden_pos]
  nlinarith [sq_nonneg (maxDilation r R T)]

end Papers.arxiv_2304_03286
