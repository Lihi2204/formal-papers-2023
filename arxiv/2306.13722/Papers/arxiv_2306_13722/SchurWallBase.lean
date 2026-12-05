module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.CircleSecondKind
public import PaperLib.Analysis.OrthogonalPolynomials.SzegoEntropy
public import Papers.arxiv_2306_13722.CircleSecondKindCompat

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Schur Wall and Geronimus Perturbation Construction

Foundation for the Schur wall construction and Geronimus perturbed probability measures from Roman
Bessonov, *On rate of convergence for universality limits* (`arXiv:2306.13722v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_13722.schurAlpha`, `Papers.arxiv_2306_13722.schurBeta`: Schur-wall
  holomorphic functions on the open unit disk satisfying `‖α_m(z)‖ < ‖β_m(z)‖`.
* `Papers.arxiv_2306_13722.perturbedWallParam`,
  `Papers.arxiv_2306_13722.perturbedWallMeasure`: Geronimus Schur-wall parameter and
  perturbed Bernstein–Szegő measure `ν_{n,a}`.
* `Papers.arxiv_2306_13722.isProbabilityMeasure_perturbedWallMeasure`,
  `Papers.arxiv_2306_13722.isSzegoMeasure_perturbedWallMeasure`,
  `Papers.arxiv_2306_13722.herglotzTransform_perturbedWallMeasure_eq_self`: probability,
  Szegő class, Herglotz matching, and moment agreement for `ν_{n,λ}`.

## Source correspondence

`RatesArxiv.tex` (`arXiv:2306.13722v1`):
* Lemma 1 (`\label{l4}`, `\eqref{eq3}`): proved in `UnitCircleKernel.lean` as
  `Polynomial.opucPerturbedPhiStar_mul_sub_opucPerturbedPhi_mul`.
* Lemma 2 (`\label{l5}`, Schur wall, Geronimus measure, Herglotz & moment identities):
  `schurAlpha`, `schurBeta`, `perturbedWallParam`, `perturbedWallMeasure`,
  `norm_perturbedWallParam_lt_one`, `isProbabilityMeasure_perturbedWallMeasure`,
  `isSzegoMeasure_perturbedWallMeasure`, `herglotzTransform_perturbedWallMeasure`,
  `herglotzTransform_perturbedWallMeasure_eq_self`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped ComplexOrder ComplexConjugate ENNReal

namespace Papers.arxiv_2306_13722

/-! ### Elementary Schur Wall Functions and Recurrence -/

/-- Numerator Schur-wall function `α_m(μ; z)` on the open unit disk satisfying
`F(z) φ_m^*(z) - ψ_m^*(z) = z^(m+1) * α_m(z)`. -/
def schurAlpha (μ : Measure Circle) (m : ℕ) (z : ℂ) : ℂ :=
  2 * ∫ ξ : Circle,
    (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) *
      (opucOrthonormalPhiStar μ m).eval (ξ : ℂ) ∂μ

/-- Definitional unfolding of `schurAlpha`. -/
theorem schurAlpha_def (μ : Measure Circle) (m : ℕ) (z : ℂ) :
    schurAlpha μ m z =
      2 * ∫ ξ : Circle,
        (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) *
          (opucOrthonormalPhiStar μ m).eval (ξ : ℂ) ∂μ :=
  rfl

/-- Denominator Schur-wall function `β_m(μ; z)` on the open unit disk satisfying
`F(z) φ_m(z) + ψ_m(z) = z^m * β_m(z)` for probability measures `μ`. -/
def schurBeta (μ : Measure Circle) : ℕ → ℂ → ℂ
  | 0, z => μ.herglotzTransform z + 1
  | m + 1, z =>
      2 * ∫ ξ : Circle,
        (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) *
          (opucOrthonormalPhi μ (m + 1)).eval (ξ : ℂ) ∂μ

/-- Definitional unfolding of `schurBeta`. -/
theorem schurBeta_def (μ : Measure Circle) (m : ℕ) (z : ℂ) :
    schurBeta μ m z =
      match m with
      | 0 => μ.herglotzTransform z + 1
      | k + 1 =>
          2 * ∫ ξ : Circle,
            (starRingEnd ℂ (ξ : ℂ)) ^ k / ((ξ : ℂ) - z) *
              (opucOrthonormalPhi μ (k + 1)).eval (ξ : ℂ) ∂μ := by
  cases m <;> rfl

@[simp, grind =]
theorem schurBeta_zero (μ : Measure Circle) (z : ℂ) :
    schurBeta μ 0 z = μ.herglotzTransform z + 1 := rfl

@[simp, grind =]
theorem schurBeta_succ (μ : Measure Circle) (m : ℕ) (z : ℂ) :
    schurBeta μ (m + 1) z =
      2 * ∫ ξ : Circle,
        (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) *
          (opucOrthonormalPhi μ (m + 1)).eval (ξ : ℂ) ∂μ := rfl

private lemma continuous_circle_coe : Continuous ((↑) : Circle → ℂ) :=
  continuous_subtype_val

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Circle) [IsFiniteMeasure μ] {f : Circle → E} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hC z (mem_univ z))

private lemma circle_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (ξ : Circle) :
    (ξ : ℂ) - z ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp at hz

private lemma differentiableOn_integral_div_sub {μ : Measure Circle} [IsFiniteMeasure μ]
    (k : ℕ) {g : Circle → ℂ} (hg : Continuous g) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k / ((ξ : ℂ) - z) * g ξ ∂μ)
      (ball 0 1) := by
  intro w₀ hw₀
  have hw₀' : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  let ε : ℝ := (1 - ‖w₀‖) / 2
  have hε_eq : ε = (1 - ‖w₀‖) / 2 := rfl
  have hε : 0 < ε := by rw [hε_eq]; linarith
  have hball : ball w₀ ε ⊆ ball 0 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w w₀, mem_ball_iff_norm.mp hw, hε_eq]
  have hdist : ∀ w ∈ ball w₀ ε, ∀ ξ : Circle, ε ≤ ‖(ξ : ℂ) - w‖ := fun w hw ξ ↦ by
    have h₁ := mem_ball_iff_norm.mp hw
    have h₂ := norm_sub_norm_le (ξ : ℂ) w
    have h₃ := norm_le_norm_add_norm_sub' w w₀
    rw [Circle.norm_coe] at h₂
    linarith
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let F : ℂ → Circle → ℂ := fun w ξ ↦ (starRingEnd ℂ (ξ : ℂ)) ^ k / ((ξ : ℂ) - w) * g ξ
  let F' : ℂ → Circle → ℂ :=
    fun w ξ ↦ (starRingEnd ℂ (ξ : ℂ)) ^ k / ((ξ : ℂ) - w) ^ 2 * g ξ
  have hF_cont : ∀ w ∈ ball (0 : ℂ) 1, Continuous (F w) := fun w hw ↦
    (((continuous_star.comp continuous_circle_coe).pow k).div
      (continuous_circle_coe.sub continuous_const) (circle_sub_ne_zero hw)).mul hg
  have hF'_cont : Continuous (F' w₀) :=
    (((continuous_star.comp continuous_circle_coe).pow k).div
      ((continuous_circle_coe.sub continuous_const).pow 2)
      (fun ξ ↦ pow_ne_zero 2 (circle_sub_ne_zero hw₀ ξ))).mul hg
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) μ := by
    filter_upwards [ball_mem_nhds w₀ hε] with w hw
    exact (hF_cont w (hball hw)).aestronglyMeasurable
  have hF_int : Integrable (F w₀) μ := integrable_of_continuous_circle μ (hF_cont w₀ hw₀)
  have h_bound : ∀ᵐ ξ ∂μ, ∀ w ∈ ball w₀ ε, ‖F' w ξ‖ ≤ C / ε ^ 2 :=
    Eventually.of_forall fun ξ w hw ↦ by
      dsimp [F']
      rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_conj, Circle.norm_coe, one_pow,
        one_div]
      calc
        (‖(ξ : ℂ) - w‖ ^ 2)⁻¹ * ‖g ξ‖
            = ‖g ξ‖ / ‖(ξ : ℂ) - w‖ ^ 2 := by rw [div_eq_inv_mul]
        _ ≤ C / ε ^ 2 := by
            have hC_nn : 0 ≤ C := (norm_nonneg (g 1)).trans (hC 1 (mem_univ 1))
            exact div_le_div₀ hC_nn (hC ξ (mem_univ ξ)) (sq_pos_of_pos hε)
              (pow_le_pow_left₀ hε.le (hdist w hw ξ) 2)
  have h_deriv : ∀ᵐ ξ ∂μ, ∀ w ∈ ball w₀ ε, HasDerivAt (fun x ↦ F x ξ) (F' w ξ) w :=
    Eventually.of_forall fun ξ w hw ↦ by
      have hne := circle_sub_ne_zero (hball hw) ξ
      have hd1 : HasDerivAt (fun x ↦ ((ξ : ℂ) - x)⁻¹) (((ξ : ℂ) - w) ^ 2)⁻¹ w := by
        have hsub : HasDerivAt (fun x : ℂ ↦ (ξ : ℂ) - x) (-1) w :=
          (hasDerivAt_id' w).const_sub (ξ : ℂ)
        exact (hsub.inv hne).congr_deriv (by ring)
      have hd2 := (hd1.const_mul ((starRingEnd ℂ (ξ : ℂ)) ^ k)).mul_const (g ξ)
      refine hd2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
      · simp [F, div_eq_mul_inv]
      · simp [F', div_eq_mul_inv]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hε) hF_meas hF_int
    hF'_cont.aestronglyMeasurable h_bound (integrable_const _) h_deriv).2.differentiableAt
    |>.differentiableWithinAt

/-- `schurAlpha μ m` is holomorphic on `ball 0 1`. -/
theorem differentiableOn_schurAlpha (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℕ) :
    DifferentiableOn ℂ (schurAlpha μ m) (ball 0 1) := by
  rw [funext (schurAlpha_def μ m)]
  exact (differentiableOn_integral_div_sub m
    ((opucOrthonormalPhiStar μ m).continuous.comp continuous_circle_coe)).const_mul 2

/-- `schurBeta μ m` is holomorphic on `ball 0 1`. -/
theorem differentiableOn_schurBeta (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℕ) :
    DifferentiableOn ℂ (schurBeta μ m) (ball 0 1) := by
  cases m with
  | zero =>
    rw [funext (schurBeta_zero μ)]
    exact μ.differentiableOn_herglotzTransform.add_const 1
  | succ k =>
    rw [funext (schurBeta_succ μ k)]
    exact (differentiableOn_integral_div_sub k
      ((opucOrthonormalPhi μ (k + 1)).continuous.comp continuous_circle_coe)).const_mul 2

/-- Herglotz–Wronskian factorization for `schurAlpha`:
`F(z) φ_m^*(z) - ψ_m^*(z) = z^(m + 1) * schurAlpha μ m z`. -/
theorem herglotzTransform_mul_opucOrthonormalPhiStar_sub_eq_schurAlpha
    {μ : Measure Circle} [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    μ.herglotzTransform z * (opucOrthonormalPhiStar μ m).eval z -
        (opucOrthonormalPsiStar μ m).eval z =
      z ^ (m + 1) * schurAlpha μ m z := by
  rw [Polynomial.herglotzTransform_mul_opucOrthonormalPhiStar_sub_opucOrthonormalPsiStar
    hsupp m hz, schurAlpha_def]
  ring

/-- Herglotz–Wronskian factorization for `schurBeta`:
`F(z) φ_m(z) + ψ_m(z) = z^m * schurBeta μ m z` for probability measures `μ`. -/
theorem herglotzTransform_mul_opucOrthonormalPhi_add_eq_schurBeta
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    μ.herglotzTransform z * (opucOrthonormalPhi μ m).eval z +
        (opucOrthonormalPsi μ m).eval z =
      z ^ m * schurBeta μ m z := by
  cases m with
  | zero =>
    rw [Polynomial.opucOrthonormalPhi_zero_of_isProbabilityMeasure,
      Polynomial.opucOrthonormalPsi_zero_of_isProbabilityMeasure,
      eval_one, mul_one, pow_zero, one_mul, schurBeta_zero]
  | succ k =>
    rw [Polynomial.herglotzTransform_mul_opucOrthonormalPhi_add_opucOrthonormalPsi
      hsupp (Nat.succ_pos k) hz, schurBeta_succ]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    rw [add_comm k 1]
    ring

/-- Schur-wall forward recurrences on the open unit disk `‖z‖ < 1`:
`z * α_{m+1}(z) = s_m * (α_m(z) - a_m * β_m(z))` and
`β_{m+1}(z) = s_m * (β_m(z) - conj a_m * α_m(z))`. -/
theorem schurAlpha_schurBeta_succ {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    let a := -starRingEnd ℂ (verblunskyAlpha μ (m + 1))
    let s : ℂ := ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ)
    z * schurAlpha μ (m + 1) z = s * (schurAlpha μ m z - a * schurBeta μ m z) ∧
      schurBeta μ (m + 1) z = s * (schurBeta μ m z - starRingEnd ℂ a * schurAlpha μ m z) := by
  intro a s
  have hne : ∀ {w : ℂ}, ‖w‖ < 1 → w ≠ 0 →
      w * schurAlpha μ (m + 1) w = s * (schurAlpha μ m w - a * schurBeta μ m w) ∧
        schurBeta μ (m + 1) w = s * (schurBeta μ m w - starRingEnd ℂ a * schurAlpha μ m w) := by
    intro w hw hw0
    have hw_pow : w ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hw0
    have hphi := congrArg (eval w) (Polynomial.opucOrthonormalPhi_succ_eq hsupp m)
    have hphis := congrArg (eval w) (Polynomial.opucOrthonormalPhiStar_succ_eq hsupp m)
    have hpsi := congrArg (eval w) (Polynomial.opucOrthonormalPsi_succ_eq hsupp m)
    have hpsis := congrArg (eval w) (Polynomial.opucOrthonormalPsiStar_succ_eq hsupp m)
    simp only [smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_add, eval_X] at hphi hphis hpsi hpsis
    have h1 := herglotzTransform_mul_opucOrthonormalPhiStar_sub_eq_schurAlpha hsupp (m + 1) hw
    have h1m := herglotzTransform_mul_opucOrthonormalPhiStar_sub_eq_schurAlpha hsupp m hw
    have h2 := herglotzTransform_mul_opucOrthonormalPhi_add_eq_schurBeta hsupp (m + 1) hw
    have h2m := herglotzTransform_mul_opucOrthonormalPhi_add_eq_schurBeta hsupp m hw
    have hα_mul : w ^ (m + 1) * (w * schurAlpha μ (m + 1) w) =
        w ^ (m + 1) * (s * (schurAlpha μ m w - a * schurBeta μ m w)) := by
      calc
        w ^ (m + 1) * (w * schurAlpha μ (m + 1) w)
            = w ^ (m + 2) * schurAlpha μ (m + 1) w := by rw [pow_succ]; ring
        _ = μ.herglotzTransform w * (opucOrthonormalPhiStar μ (m + 1)).eval w -
              (opucOrthonormalPsiStar μ (m + 1)).eval w := h1.symm
        _ = s * ((μ.herglotzTransform w * (opucOrthonormalPhiStar μ m).eval w -
                (opucOrthonormalPsiStar μ m).eval w) -
              a * w * (μ.herglotzTransform w * (opucOrthonormalPhi μ m).eval w +
                (opucOrthonormalPsi μ m).eval w)) := by
              rw [hphis, hpsis]; dsimp [a, s]; ring
        _ = s * (w ^ (m + 1) * schurAlpha μ m w - a * w * (w ^ m * schurBeta μ m w)) := by
              rw [h1m, h2m]
        _ = w ^ (m + 1) * (s * (schurAlpha μ m w - a * schurBeta μ m w)) := by
              rw [pow_succ]; ring
    have hβ_mul : w ^ (m + 1) * schurBeta μ (m + 1) w =
        w ^ (m + 1) * (s * (schurBeta μ m w - starRingEnd ℂ a * schurAlpha μ m w)) := by
      calc
        w ^ (m + 1) * schurBeta μ (m + 1) w
            = μ.herglotzTransform w * (opucOrthonormalPhi μ (m + 1)).eval w +
                (opucOrthonormalPsi μ (m + 1)).eval w := h2.symm
        _ = s * (w * (μ.herglotzTransform w * (opucOrthonormalPhi μ m).eval w +
                (opucOrthonormalPsi μ m).eval w) -
              starRingEnd ℂ a * (μ.herglotzTransform w * (opucOrthonormalPhiStar μ m).eval w -
                (opucOrthonormalPsiStar μ m).eval w)) := by
              rw [hphi, hpsi]; dsimp [a, s]; ring
        _ = s * (w * (w ^ m * schurBeta μ m w) -
              starRingEnd ℂ a * (w ^ (m + 1) * schurAlpha μ m w)) := by
              rw [h1m, h2m]
        _ = w ^ (m + 1) * (s * (schurBeta μ m w - starRingEnd ℂ a * schurAlpha μ m w)) := by
              rw [pow_succ]; ring
    exact ⟨mul_left_cancel₀ hw_pow hα_mul, mul_left_cancel₀ hw_pow hβ_mul⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · let w : ℕ → ℂ := fun k ↦ (((k : ℝ) + 2)⁻¹ : ℝ)
    have hw_norm : ∀ k : ℕ, ‖w k‖ < 1 := fun k ↦ by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_pos : 0 < (k : ℝ) + 2 := by linarith
      change ‖Complex.ofReal ((k : ℝ) + 2)⁻¹‖ < 1
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      exact inv_lt_one_of_one_lt₀ hk
    have hw_ne : ∀ k : ℕ, w k ≠ 0 := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hk_pos.ne')
    have hw_lim : Tendsto w atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (Complex.continuous_ofReal.tendsto 0).comp h0
    have hα_cont : ContinuousAt (schurAlpha μ (m + 1)) 0 :=
      (differentiableOn_schurAlpha μ (m + 1)).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hαm_cont : ContinuousAt (schurAlpha μ m) 0 :=
      (differentiableOn_schurAlpha μ m).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hβ_cont : ContinuousAt (schurBeta μ (m + 1)) 0 :=
      (differentiableOn_schurBeta μ (m + 1)).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hβm_cont : ContinuousAt (schurBeta μ m) 0 :=
      (differentiableOn_schurBeta μ m).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have h1_lhs : Tendsto (fun k ↦ w k * schurAlpha μ (m + 1) (w k)) atTop
        (𝓝 (0 * schurAlpha μ (m + 1) 0)) :=
      hw_lim.mul (hα_cont.tendsto.comp hw_lim)
    have h1_rhs : Tendsto (fun k ↦ s * (schurAlpha μ m (w k) - a * schurBeta μ m (w k))) atTop
        (𝓝 (s * (schurAlpha μ m 0 - a * schurBeta μ m 0))) :=
      tendsto_const_nhds.mul
        ((hαm_cont.tendsto.comp hw_lim).sub (tendsto_const_nhds.mul (hβm_cont.tendsto.comp hw_lim)))
    have h2_lhs : Tendsto (fun k ↦ schurBeta μ (m + 1) (w k)) atTop (𝓝 (schurBeta μ (m + 1) 0)) :=
      hβ_cont.tendsto.comp hw_lim
    have h2_rhs : Tendsto
        (fun k ↦ s * (schurBeta μ m (w k) - starRingEnd ℂ a * schurAlpha μ m (w k)))
        atTop (𝓝 (s * (schurBeta μ m 0 - starRingEnd ℂ a * schurAlpha μ m 0))) :=
      tendsto_const_nhds.mul
        ((hβm_cont.tendsto.comp hw_lim).sub (tendsto_const_nhds.mul (hαm_cont.tendsto.comp hw_lim)))
    refine ⟨tendsto_nhds_unique h1_lhs (h1_rhs.congr fun k ↦ (hne (hw_norm k) (hw_ne k)).1.symm),
      tendsto_nhds_unique h2_lhs (h2_rhs.congr fun k ↦ (hne (hw_norm k) (hw_ne k)).2.symm)⟩
  · exact hne hz hz0

/-- At `z = 0`, `schurAlpha μ m 0 = a_m * schurBeta μ m 0` where
`a_m = -conj(verblunskyAlpha μ (m + 1))`. -/
theorem schurAlpha_zero_eq {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) :
    schurAlpha μ m 0 = -starRingEnd ℂ (verblunskyAlpha μ (m + 1)) * schurBeta μ m 0 := by
  let a := -starRingEnd ℂ (verblunskyAlpha μ (m + 1))
  let s : ℂ := ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ)
  have ha : ‖a‖ < 1 := by simpa [a] using Polynomial.norm_verblunskyAlpha_lt_one hsupp m
  have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by
    have : ‖a‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ha (norm_nonneg _) (by norm_num)
    linarith
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    rw [← Complex.ofReal_inv]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr h1_pos).ne')
  have hrec := (schurAlpha_schurBeta_succ hsupp m (by norm_num : ‖(0 : ℂ)‖ < 1)).1
  rw [zero_mul] at hrec
  exact sub_eq_zero.mp ((mul_eq_zero.mp hrec.symm).resolve_left hs_ne)

private lemma norm_sq_schur_step_diff {a α β : ℂ} (ha : ‖a‖ < 1) :
    let s : ℂ := ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ)
    ‖s * (β - starRingEnd ℂ a * α)‖ ^ 2 - ‖s * (α - a * β)‖ ^ 2 = ‖β‖ ^ 2 - ‖α‖ ^ 2 := by
  intro s
  have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by
    have : ‖a‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ha (norm_nonneg _) (by norm_num)
    linarith
  have hs_norm : ‖s‖ ^ 2 = (1 - ‖a‖ ^ 2)⁻¹ := by
    dsimp [s]
    rw [← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt h1_pos.le]
  have hsub : ‖β - starRingEnd ℂ a * α‖ ^ 2 - ‖α - a * β‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (‖β‖ ^ 2 - ‖α‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq a, Complex.normSq_eq_norm_sq β, Complex.normSq_eq_norm_sq α]
    have hcross : (β * starRingEnd ℂ (starRingEnd ℂ a * α)).re =
        (α * starRingEnd ℂ (a * β)).re := by
      have hconj : starRingEnd ℂ (β * starRingEnd ℂ (starRingEnd ℂ a * α)) =
          α * starRingEnd ℂ (a * β) := by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      rw [← hconj, Complex.conj_re]
    rw [hcross]
    ring
  rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub, hs_norm, hsub, ← mul_assoc,
    inv_mul_cancel₀ h1_pos.ne', one_mul]

private lemma norm_lt_of_holomorphic_disk_mul_norm_lt
    {α β : ℂ → ℂ} (hα : DifferentiableOn ℂ α (ball 0 1))
    (hβ : DifferentiableOn ℂ β (ball 0 1))
    (hβ_ne : ∀ z ∈ ball (0 : ℂ) 1, β z ≠ 0)
    (hmul_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖z * α z‖ < ‖β z‖)
    (h0_lt : ‖α 0‖ < ‖β 0‖) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖α z‖ < ‖β z‖ := by
  let f : ℂ → ℂ := fun z ↦ α z / β z
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := hα.div hβ hβ_ne
  have hf_le : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := by
    intro z hz
    by_contra! hgt
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let R : ℝ := (1 + max (max (1 / 2) ‖z‖) (‖f z‖)⁻¹) / 2
    have hinv_lt : (‖f z‖)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hmax_lt : max (max (1 / 2) ‖z‖) (‖f z‖)⁻¹ < 1 :=
      max_lt (max_lt (by norm_num) hz') hinv_lt
    have hR_pos : 0 < R := by
      have : (1 / 2 : ℝ) ≤ max (max (1 / 2) ‖z‖) (‖f z‖)⁻¹ :=
        (le_max_left _ _).trans (le_max_left _ _)
      dsimp [R]; linarith
    have hR_lt : R < 1 := by dsimp [R]; linarith
    have hzR : z ∈ closure (ball (0 : ℂ) R) := by
      rw [closure_ball 0 hR_pos.ne', mem_closedBall_zero_iff]
      have : ‖z‖ ≤ max (max (1 / 2) ‖z‖) (‖f z‖)⁻¹ :=
        (le_max_right _ _).trans (le_max_left _ _)
      dsimp [R]; linarith
    have hcl_sub : closure (ball (0 : ℂ) R) ⊆ ball (0 : ℂ) 1 := by
      rw [closure_ball 0 hR_pos.ne']
      exact closedBall_subset_ball hR_lt
    have hf_dc : DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
      ⟨hf_diff.mono (ball_subset_ball hR_lt.le), hf_diff.continuousOn.mono hcl_sub⟩
    have hfront : ∀ ζ ∈ frontier (ball (0 : ℂ) R), ‖f ζ‖ ≤ 1 / R := fun ζ hζ ↦ by
      have hζ_sp : ζ ∈ sphere (0 : ℂ) R := frontier_ball_subset_sphere hζ
      have hζ_norm : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ_sp
      have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ_norm ▸ hR_lt)
      have hmul := hmul_lt ζ hζ_ball
      rw [norm_mul, hζ_norm] at hmul
      dsimp [f]
      rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (hβ_ne ζ hζ_ball)) hR_pos]
      linarith
    have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf_dc hfront hzR
    have hinv_lt_R : (‖f z‖)⁻¹ < R := by
      have : (‖f z‖)⁻¹ ≤ max (max (1 / 2) ‖z‖) (‖f z‖)⁻¹ := le_max_right _ _
      dsimp [R]; linarith
    have hf_pos : 0 < ‖f z‖ := lt_trans zero_lt_one hgt
    have h1_lt : 1 / R < ‖f z‖ := by
      rw [div_lt_iff₀ hR_pos]
      exact (inv_lt_iff_one_lt_mul₀' hf_pos).mp hinv_lt_R
    linarith
  have hf_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1 := fun z hz ↦ by
    refine lt_of_le_of_ne (hf_le z hz) fun heq ↦ ?_
    have hmax : IsMaxOn (norm ∘ f) (ball (0 : ℂ) 1) z := fun w hw ↦ by
      change ‖f w‖ ≤ ‖f z‖
      rw [heq]
      exact hf_le w hw
    have hconst := Complex.eq_const_of_exists_max hf_diff hz hmax
    have h0_eq : f 0 = f z := hconst (mem_ball_self zero_lt_one)
    have hf0_lt : ‖f 0‖ < 1 := by
      dsimp [f]
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (hβ_ne 0 (mem_ball_self zero_lt_one)))]
      exact h0_lt
    rw [h0_eq, heq] at hf0_lt
    exact lt_irrefl 1 hf0_lt
  intro z hz
  have hfz := hf_lt z hz
  dsimp [f] at hfz
  rwa [norm_div, div_lt_one (norm_pos_iff.mpr (hβ_ne z hz))] at hfz

private lemma re_herglotzTransform_pos_of_isProbabilityMeasure {μ : Measure Circle}
    [IsProbabilityMeasure μ] {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (μ.herglotzTransform z).re := by
  have hcont : Continuous (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z))) :=
    (continuous_circle_coe.add continuous_const).div
      (continuous_circle_coe.sub continuous_const)
      (circle_sub_ne_zero (mem_ball_zero_iff.mpr hz))
  have hint : Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z))) μ :=
    integrable_of_continuous_circle μ hcont
  rw [Measure.herglotzTransform_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  have hmin : (1 - ‖z‖) / (1 + ‖z‖) > 0 := div_pos (sub_pos.mpr hz) (by positivity)
  have hle : ∀ ξ : Circle, (1 - ‖z‖) / (1 + ‖z‖) ≤ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)).re := fun ξ ↦ by
    rw [← Complex.poissonKernel_circle_eq_re_herglotz z ξ, poissonKernel_def, sub_zero, sub_zero,
      Circle.norm_coe, one_pow]
    have h1_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
    have h2_pos : 0 < 1 + ‖z‖ := by positivity
    have hnum : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
    have hden_le : ‖(ξ : ℂ) - z‖ ≤ 1 + ‖z‖ :=
      (norm_sub_le (ξ : ℂ) z).trans (by rw [Circle.norm_coe])
    have hden_pos : 0 < ‖(ξ : ℂ) - z‖ := by
      have := norm_sub_norm_le (ξ : ℂ) z
      rw [Circle.norm_coe] at this
      linarith
    calc
      (1 - ‖z‖) / (1 + ‖z‖) = ((1 - ‖z‖) * (1 + ‖z‖)) / (1 + ‖z‖) ^ 2 := by
        field_simp [h2_pos.ne']
      _ ≤ ((1 - ‖z‖) * (1 + ‖z‖)) / ‖(ξ : ℂ) - z‖ ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg h1_pos.le h2_pos.le) (pow_pos hden_pos 2)
          (pow_le_pow_left₀ (norm_nonneg _) hden_le 2)
      _ = (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - z‖ ^ 2 := by rw [hnum]
  have hint_re : Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)).re) μ :=
    Complex.reCLM.integrable_comp hint
  have hmono := integral_mono (integrable_const ((1 - ‖z‖) / (1 + ‖z‖))) hint_re hle
  simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
    one_mul] at hmono
  exact lt_of_lt_of_le hmin hmono

/-- Elementary Schur-wall nonvanishing and strict contraction on `ball 0 1`: for every `m : ℕ`
and `z ∈ ball 0 1`, `schurBeta μ m z ≠ 0` and `‖schurAlpha μ m z‖ < ‖schurBeta μ m z‖`. -/
theorem schurBeta_ne_zero_and_norm_schurAlpha_lt {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) :
    ∀ z ∈ ball (0 : ℂ) 1, schurBeta μ m z ≠ 0 ∧ ‖schurAlpha μ m z‖ < ‖schurBeta μ m z‖ := by
  induction m with
  | zero =>
    have hβ_ne : ∀ z ∈ ball (0 : ℂ) 1, schurBeta μ 0 z ≠ 0 := fun z hz ↦ by
      have hre : 0 ≤ (μ.herglotzTransform z).re := Measure.re_herglotzTransform_nonneg μ hz
      intro h0
      have h0re := congrArg Complex.re h0
      rw [schurBeta_zero, Complex.add_re, Complex.one_re, Complex.zero_re] at h0re
      linarith
    have hmul_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖z * schurAlpha μ 0 z‖ < ‖schurBeta μ 0 z‖ := by
      intro z hz
      have hre : 0 < (μ.herglotzTransform z).re :=
        re_herglotzTransform_pos_of_isProbabilityMeasure (mem_ball_zero_iff.mp hz)
      have hza : z * schurAlpha μ 0 z = μ.herglotzTransform z - 1 := by
        have h := herglotzTransform_mul_opucOrthonormalPhiStar_sub_eq_schurAlpha hsupp 0
          (mem_ball_zero_iff.mp hz)
        rw [Polynomial.opucOrthonormalPhiStar_zero_of_isProbabilityMeasure,
          Polynomial.opucOrthonormalPsiStar_zero_of_isProbabilityMeasure,
          eval_one, mul_one, pow_one] at h
        exact h.symm
      have hdiff : ‖schurBeta μ 0 z‖ ^ 2 - ‖z * schurAlpha μ 0 z‖ ^ 2 =
          4 * (μ.herglotzTransform z).re := by
        rw [schurBeta_zero, hza, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_add, Complex.normSq_sub, Complex.normSq_one]
        simp
        ring
      have hsq : ‖z * schurAlpha μ 0 z‖ ^ 2 < ‖schurBeta μ 0 z‖ ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
    have h0_lt : ‖schurAlpha μ 0 0‖ < ‖schurBeta μ 0 0‖ := by
      rw [schurAlpha_zero_eq hsupp 0, norm_mul]
      have ha : ‖-starRingEnd ℂ (verblunskyAlpha μ 1)‖ < 1 := by
        simpa using Polynomial.norm_verblunskyAlpha_lt_one hsupp 0
      have hβ0_pos : 0 < ‖schurBeta μ 0 0‖ := norm_pos_iff.mpr (hβ_ne 0 (mem_ball_self zero_lt_one))
      nlinarith
    have hlt := norm_lt_of_holomorphic_disk_mul_norm_lt
      (differentiableOn_schurAlpha μ 0) (differentiableOn_schurBeta μ 0) hβ_ne hmul_lt h0_lt
    exact fun z hz ↦ ⟨hβ_ne z hz, hlt z hz⟩
  | succ m ih =>
    have ha : ‖-starRingEnd ℂ (verblunskyAlpha μ (m + 1))‖ < 1 := by
      simpa using Polynomial.norm_verblunskyAlpha_lt_one hsupp m
    have hstep_pos : ∀ z ∈ ball (0 : ℂ) 1,
        0 < ‖schurBeta μ (m + 1) z‖ ^ 2 - ‖z * schurAlpha μ (m + 1) z‖ ^ 2 := by
      intro z hz
      obtain ⟨hrecα, hrecβ⟩ := schurAlpha_schurBeta_succ hsupp m (mem_ball_zero_iff.mp hz)
      rw [hrecα, hrecβ, norm_sq_schur_step_diff ha]
      have hlt_m := (ih z hz).2
      have hsq : ‖schurAlpha μ m z‖ ^ 2 < ‖schurBeta μ m z‖ ^ 2 :=
        pow_lt_pow_left₀ hlt_m (norm_nonneg _) (by norm_num)
      linarith
    have hβ_ne : ∀ z ∈ ball (0 : ℂ) 1, schurBeta μ (m + 1) z ≠ 0 := fun z hz h0 ↦ by
      have hp := hstep_pos z hz
      rw [h0, norm_zero, zero_pow two_ne_zero] at hp
      linarith [sq_nonneg ‖z * schurAlpha μ (m + 1) z‖]
    have hmul_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖z * schurAlpha μ (m + 1) z‖ < ‖schurBeta μ (m + 1) z‖ :=
      fun z hz ↦ lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith [hstep_pos z hz])
    have h0_lt : ‖schurAlpha μ (m + 1) 0‖ < ‖schurBeta μ (m + 1) 0‖ := by
      rw [schurAlpha_zero_eq hsupp (m + 1), norm_mul]
      have ha1 : ‖-starRingEnd ℂ (verblunskyAlpha μ (m + 2))‖ < 1 := by
        simpa using Polynomial.norm_verblunskyAlpha_lt_one hsupp (m + 1)
      have hβ0_pos : 0 < ‖schurBeta μ (m + 1) 0‖ :=
        norm_pos_iff.mpr (hβ_ne 0 (mem_ball_self zero_lt_one))
      nlinarith
    have hlt := norm_lt_of_holomorphic_disk_mul_norm_lt
      (differentiableOn_schurAlpha μ (m + 1)) (differentiableOn_schurBeta μ (m + 1))
      hβ_ne hmul_lt h0_lt
    exact fun z hz ↦ ⟨hβ_ne z hz, hlt z hz⟩

/-! ### Geronimus Perturbed Measure, Herglotz Transform, and Moments -/

/-- The Geronimus Schur-wall parameter `a_{n,λ} = α_{n-1}(λ) / β_{n-1}(λ)`. -/
def perturbedWallParam (μ : Measure Circle) (n : ℕ) (lam : ℂ) : ℂ :=
  schurAlpha μ (n - 1) lam / schurBeta μ (n - 1) lam

/-- Definitional unfolding of `perturbedWallParam`. -/
theorem perturbedWallParam_def (μ : Measure Circle) (n : ℕ) (lam : ℂ) :
    perturbedWallParam μ n lam = schurAlpha μ (n - 1) lam / schurBeta μ (n - 1) lam := rfl

/-- The perturbed Bernstein–Szegő measure `ν_{n,a} = |φ̃_n^*|^{-2} dm` on `Circle`. -/
def perturbedWallMeasure (μ : Measure Circle) (n : ℕ) (a : ℂ) : Measure Circle :=
  TauCeti.circleDensityMeasure (fun ξ ↦ (‖(opucPerturbedPhiStar μ n a).eval ξ‖ ^ 2)⁻¹)

/-- Definitional unfolding of `perturbedWallMeasure`. -/
theorem perturbedWallMeasure_def (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    perturbedWallMeasure μ n a =
      TauCeti.circleDensityMeasure (fun ξ ↦ (‖(opucPerturbedPhiStar μ n a).eval ξ‖ ^ 2)⁻¹) :=
  rfl

/-- For any probability measure `μ` with infinite support and `‖λ‖ < 1`, the Geronimus
parameter `perturbedWallParam μ n λ` lies in the open unit disk `‖a‖ < 1`. -/
theorem norm_perturbedWallParam_lt_one {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ‖perturbedWallParam μ n lam‖ < 1 := by
  have h := schurBeta_ne_zero_and_norm_schurAlpha_lt hsupp (n - 1) lam
    (mem_ball_zero_iff.mpr hlam)
  rw [perturbedWallParam_def, norm_div, div_lt_one (norm_pos_iff.mpr h.1)]
  exact h.2

private lemma perturbedWallMeasure_continuous_pos_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ φ₀ : ℂ → ℝ, Continuous φ₀ ∧ (∀ z ∈ sphere (0 : ℂ) 1, 0 < φ₀ z) ∧
      (∀ z ∈ sphere (0 : ℂ) 1,
        φ₀ z = (‖(opucPerturbedPhiStar μ n a).eval z‖ ^ 2)⁻¹) ∧
      perturbedWallMeasure μ n a = TauCeti.circleDensityMeasure φ₀ := by
  let p := opucPerturbedPhiStar μ n a
  have hp_cont : Continuous (fun z : ℂ ↦ ‖p.eval z‖) := p.continuous.norm
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨(1 : ℂ), by simp⟩ hp_cont.continuousOn
  let c : ℝ := ‖p.eval ξ₀‖
  have hc_pos : 0 < c := norm_pos_iff.mpr
    (Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one
      hsupp hn ha (by simpa [mem_sphere_zero_iff_norm] using hξ₀_mem |>.le))
  let φ₀ : ℂ → ℝ := fun z ↦ (max c ‖p.eval z‖ ^ 2)⁻¹
  have hφ₀_cont : Continuous φ₀ := by
    refine ((continuous_const.max hp_cont).pow 2).inv₀ fun z ↦ ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le hc_pos (le_max_left _ _)).ne'
  have hφ₀_eq : ∀ z ∈ sphere (0 : ℂ) 1, φ₀ z = (‖p.eval z‖ ^ 2)⁻¹ := fun z hz ↦ by
    have hle : c ≤ ‖p.eval z‖ := hξ₀_min hz
    simp [φ₀, max_eq_right hle]
  have hφ₀_pos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < φ₀ z := fun z hz ↦ by
    rw [hφ₀_eq z hz]
    exact inv_pos.mpr (pow_pos (lt_of_lt_of_le hc_pos (hξ₀_min hz)) 2)
  have h_eq_fn : (fun θ : ℝ ↦ (‖p.eval (circleMap 0 1 θ)‖ ^ 2)⁻¹) =
      fun θ ↦ φ₀ (circleMap 0 1 θ) := by
    ext θ
    exact (hφ₀_eq _ (circleMap_mem_sphere 0 zero_le_one θ)).symm
  have hci1 : CircleIntegrable (fun z ↦ (‖p.eval z‖ ^ 2)⁻¹) 0 1 := by
    rw [CircleIntegrable, h_eq_fn]
    exact hφ₀_cont.continuousOn.circleIntegrable (by positivity)
  have hci2 : CircleIntegrable φ₀ 0 1 := hφ₀_cont.continuousOn.circleIntegrable (by positivity)
  have : IsFiniteMeasure (TauCeti.circleDensityMeasure (fun z ↦ (‖p.eval z‖ ^ 2)⁻¹)) :=
    TauCeti.isFiniteMeasure_circleDensityMeasure hci1
  have : IsFiniteMeasure (TauCeti.circleDensityMeasure φ₀) :=
    TauCeti.isFiniteMeasure_circleDensityMeasure hci2
  have hmeas_eq : perturbedWallMeasure μ n a = TauCeti.circleDensityMeasure φ₀ := by
    rw [perturbedWallMeasure_def]
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let G : ℂ → ℝ := fun ζ ↦ if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0
    have h1_meas : AEStronglyMeasurable (fun θ ↦ (‖p.eval (circleMap 0 1 θ)‖ ^ 2)⁻¹)
        (volume.restrict (Ioc 0 (2 * π))) := by
      rw [h_eq_fn]
      exact (hφ₀_cont.comp (continuous_circleMap 0 1)).aestronglyMeasurable
    have h1 := TauCeti.integral_circleDensityMeasure (E := ℝ)
      (φ := fun z ↦ (‖p.eval z‖ ^ 2)⁻¹) h1_meas (fun z _ ↦ inv_nonneg.mpr (sq_nonneg _)) G
    have h2 := TauCeti.integral_circleDensityMeasure (E := ℝ)
      (hφ₀_cont.comp (continuous_circleMap 0 1)).aestronglyMeasurable
      (fun z hz ↦ (hφ₀_pos z hz).le) G
    have hcong : ∀ m : Measure Circle, (∫ z : Circle, f z ∂m) = ∫ z : Circle, G (z : ℂ) ∂m :=
      fun m ↦ integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp only [G, Circle.norm_coe z, dite_true]; rfl)
    rw [hcong _, hcong _, h1, h2]
    refine Real.circleAverage_congr_sphere fun ξ hξ ↦ ?_
    rw [abs_one] at hξ
    change (‖p.eval ξ‖ ^ 2)⁻¹ • G ξ = φ₀ ξ • G ξ
    rw [hφ₀_eq ξ hξ]
  exact ⟨φ₀, hφ₀_cont, hφ₀_pos, hφ₀_eq, hmeas_eq⟩

/-- For `n ≥ 1` and `‖a‖ < 1`, `perturbedWallMeasure μ n a` belongs to `IsSzegoMeasure`. -/
theorem isSzegoMeasure_perturbedWallMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) :
    IsSzegoMeasure (perturbedWallMeasure μ n a) := by
  obtain ⟨φ₀, hφ₀_cont, hφ₀_pos, _, hmeas_eq⟩ :=
    perturbedWallMeasure_continuous_pos_eq hsupp hn ha
  rw [hmeas_eq]
  exact isSzegoMeasure_of_continuous_pos hφ₀_cont hφ₀_pos

/-- For `n ≥ 1` and `‖a‖ < 1`, `perturbedWallMeasure μ n a` is a finite measure. -/
theorem isFiniteMeasure_perturbedWallMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) :
    IsFiniteMeasure (perturbedWallMeasure μ n a) := by
  obtain ⟨φ₀, hφ₀_cont, _, _, hmeas_eq⟩ :=
    perturbedWallMeasure_continuous_pos_eq hsupp hn ha
  rw [hmeas_eq]
  exact TauCeti.isFiniteMeasure_circleDensityMeasure
    (hφ₀_cont.continuousOn.circleIntegrable (by positivity))

/-- Integration against `perturbedWallMeasure μ n a` expressed as a normalized circle average. -/
theorem integral_perturbedWallMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Circle} [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n)
    {a : ℂ} (ha : ‖a‖ < 1) (g : ℂ → E) :
    ∫ ξ : Circle, g (ξ : ℂ) ∂perturbedWallMeasure μ n a =
      Real.circleAverage
        (fun ζ : ℂ ↦ (‖(opucPerturbedPhiStar μ n a).eval ζ‖ ^ 2)⁻¹ • g ζ) 0 1 := by
  obtain ⟨φ₀, hφ₀_cont, hφ₀_pos, hφ₀_eq, hmeas_eq⟩ :=
    perturbedWallMeasure_continuous_pos_eq hsupp hn ha
  rw [hmeas_eq, TauCeti.integral_circleDensityMeasure
    (hφ₀_cont.comp (continuous_circleMap 0 1)).aestronglyMeasurable
    (fun z hz ↦ (hφ₀_pos z hz).le) g]
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  rw [abs_one] at hζ
  rw [hφ₀_eq ζ hζ]

/-- Radon–Nikodym derivative of `perturbedWallMeasure μ n a` with respect to
`circleLebesgueMeasure`. -/
theorem rnDeriv_perturbedWallMeasure_ae {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) :
    (perturbedWallMeasure μ n a).rnDeriv circleLebesgueMeasure =ᵐ[circleLebesgueMeasure]
      fun ξ : Circle ↦ ENNReal.ofReal (‖(opucPerturbedPhiStar μ n a).eval (ξ : ℂ)‖ ^ 2)⁻¹ := by
  obtain ⟨φ₀, hφ₀_cont, hφ₀_pos, hφ₀_eq, hmeas_eq⟩ :=
    perturbedWallMeasure_continuous_pos_eq hsupp hn ha
  have hφ₀_nn : ∀ ξ : Circle, 0 ≤ φ₀ (ξ : ℂ) := fun ξ ↦ (hφ₀_pos _ ξ.2).le
  have hwith : perturbedWallMeasure μ n a =
      circleLebesgueMeasure.withDensity (fun ξ : Circle ↦ ENNReal.ofReal (φ₀ (ξ : ℂ))) := by
    have : IsFiniteMeasure (perturbedWallMeasure μ n a) :=
      isFiniteMeasure_perturbedWallMeasure hsupp hn ha
    have : IsFiniteMeasure (circleLebesgueMeasure.withDensity
        (fun ξ : Circle ↦ ENNReal.ofReal (φ₀ (ξ : ℂ)))) :=
      isFiniteMeasure_withDensity_ofReal
        (integrable_of_continuous_circle circleLebesgueMeasure
          (hφ₀_cont.comp continuous_circle_coe)).hasFiniteIntegral
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let G : ℂ → ℝ := fun ζ ↦ if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0
    have hcong : ∀ m : Measure Circle, (∫ z : Circle, f z ∂m) = ∫ z : Circle, G (z : ℂ) ∂m :=
      fun m ↦ integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp only [G, Circle.norm_coe z, dite_true]; rfl)
    have h1 : ∫ z : Circle, G (z : ℂ) ∂perturbedWallMeasure μ n a =
        Real.circleAverage (fun ζ ↦ φ₀ ζ • G ζ) 0 1 := by
      rw [hmeas_eq]
      exact TauCeti.integral_circleDensityMeasure (E := ℝ)
        (hφ₀_cont.comp (continuous_circleMap 0 1)).aestronglyMeasurable
        (fun z hz ↦ (hφ₀_pos z hz).le) G
    have h2 : ∫ z : Circle, G (z : ℂ) ∂(circleLebesgueMeasure.withDensity
          (fun ξ : Circle ↦ ENNReal.ofReal (φ₀ (ξ : ℂ)))) =
        Real.circleAverage (fun ζ ↦ φ₀ ζ • G ζ) 0 1 := by
      have hm : AEMeasurable (fun ξ : Circle ↦ ENNReal.ofReal (φ₀ (ξ : ℂ)))
          circleLebesgueMeasure :=
        (hφ₀_cont.comp continuous_circle_coe).measurable.ennreal_ofReal.aemeasurable
      rw [integral_withDensity_eq_integral_toReal_smul₀ hm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hcongr : (fun z : Circle ↦ (ENNReal.ofReal (φ₀ (z : ℂ))).toReal • G (z : ℂ)) =
          fun z : Circle ↦ φ₀ (z : ℂ) • G (z : ℂ) := by
        ext z
        rw [ENNReal.toReal_ofReal (hφ₀_nn z)]
      rw [integral_congr_ae (Eventually.of_forall fun z ↦ congrFun hcongr z),
        integral_circleLebesgueMeasure_eq_circleAverage (fun ζ ↦ φ₀ ζ • G ζ)]
    rw [hcong _, hcong _, h1, h2]
  rw [hwith]
  have hrn := Measure.rnDeriv_withDensity circleLebesgueMeasure
    (hφ₀_cont.comp continuous_circle_coe).measurable.ennreal_ofReal
  filter_upwards [hrn] with ξ hξ
  have hξ' : (circleLebesgueMeasure.withDensity
      (fun x : Circle ↦ ENNReal.ofReal (φ₀ (x : ℂ)))).rnDeriv circleLebesgueMeasure ξ =
      ENNReal.ofReal (φ₀ (ξ : ℂ)) := hξ
  rw [hξ', hφ₀_eq (ξ : ℂ) ξ.2]

private lemma re_perturbedPsiStar_div_perturbedPhiStar_circle {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1)
    (ζ : Circle) :
    (((opucPerturbedPsiStar μ n a).eval (ζ : ℂ) /
      (opucPerturbedPhiStar μ n a).eval (ζ : ℂ))).re =
      (‖(opucPerturbedPhiStar μ n a).eval (ζ : ℂ)‖ ^ 2)⁻¹ := by
  let φ := opucPerturbedPhi μ n a
  let φs := opucPerturbedPhiStar μ n a
  let ψ := opucPerturbedPsi μ n a
  let ψs := opucPerturbedPsiStar μ n a
  have hwr := congrArg (eval (ζ : ℂ)) (Polynomial.opucPerturbedPsi_wronskian hsupp n ha)
  simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X] at hwr
  have hφ_eval : φ.eval (ζ : ℂ) = (ζ : ℂ) ^ n * starRingEnd ℂ (φs.eval (ζ : ℂ)) := by
    have hstar : circleStar n φs = φ := by
      dsimp [φs, φ]
      rw [Polynomial.opucPerturbedPhiStar_eq_circleStar]
      exact Polynomial.circleStar_circleStar (Polynomial.degree_opucPerturbedPhi_le μ n a)
    conv_lhs => rw [← hstar]
    exact Polynomial.eval_circleStar_circle n (Polynomial.degree_opucPerturbedPhiStar_le μ n a) ζ
  have hψ_eval : ψ.eval (ζ : ℂ) = (ζ : ℂ) ^ n * starRingEnd ℂ (ψs.eval (ζ : ℂ)) := by
    have hstar : circleStar n ψs = ψ := by
      dsimp [ψs, ψ]
      rw [Polynomial.opucPerturbedPsiStar_eq_circleStar]
      have hdeg : (opucPerturbedPsi μ n a).degree ≤ (n : WithBot ℕ) := by
        cases n with
        | zero => exact Polynomial.degree_opucOrthonormalPsi_le μ 0
        | succ m =>
          rw [Polynomial.opucPerturbedPsi_succ, smul_eq_C_mul]
          refine (degree_mul_le _ _).trans ?_
          have h1 : (X * opucOrthonormalPsi μ m).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) :=
            (degree_mul_le _ _).trans (by
              have hle : (1 : WithBot ℕ) + (m : WithBot ℕ) ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
                norm_cast; omega
              exact (add_le_add degree_X_le
                (Polynomial.degree_opucOrthonormalPsi_le μ m)).trans hle)
          have h2 : (C (starRingEnd ℂ a) * opucOrthonormalPsiStar μ m).degree ≤
              ((m + 1 : ℕ) : WithBot ℕ) :=
            (degree_mul_le _ _).trans (by
              have hle : (0 : WithBot ℕ) + (m : WithBot ℕ) ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
                norm_cast; omega
              exact (add_le_add degree_C_le
                (Polynomial.degree_opucOrthonormalPsiStar_le μ m)).trans hle)
          have hadd : (X * opucOrthonormalPsi μ m +
              C (starRingEnd ℂ a) * opucOrthonormalPsiStar μ m).degree ≤
              ((m + 1 : ℕ) : WithBot ℕ) :=
            (degree_add_le _ _).trans (max_le h1 h2)
          have h0 : (C ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ)).degree ≤ (0 : WithBot ℕ) := degree_C_le
          simpa [Nat.succ_eq_add_one] using add_le_add h0 hadd
      exact Polynomial.circleStar_circleStar hdeg
    conv_lhs => rw [← hstar]
    have hdeg_s : ψs.degree ≤ (n : WithBot ℕ) := by
      dsimp [ψs]
      rw [Polynomial.opucPerturbedPsiStar_eq_circleStar]
      exact Polynomial.degree_circleStar_le n _
    exact Polynomial.eval_circleStar_circle n hdeg_s ζ
  rw [hφ_eval, hψ_eval] at hwr
  have hζn : (ζ : ℂ) ^ n ≠ 0 := pow_ne_zero n ζ.coe_ne_zero
  have h2 : ψs.eval (ζ : ℂ) * starRingEnd ℂ (φs.eval (ζ : ℂ)) +
      starRingEnd ℂ (ψs.eval (ζ : ℂ)) * φs.eval (ζ : ℂ) = 2 := by
    apply mul_left_cancel₀ hζn
    linear_combination hwr
  have hsum_re : 2 * (ψs.eval (ζ : ℂ) * starRingEnd ℂ (φs.eval (ζ : ℂ))).re = 2 := by
    have hconj : starRingEnd ℂ (ψs.eval (ζ : ℂ)) * φs.eval (ζ : ℂ) =
        starRingEnd ℂ (ψs.eval (ζ : ℂ) * starRingEnd ℂ (φs.eval (ζ : ℂ))) := by
      simp [mul_comm]
    have hre := congrArg Complex.re h2
    rw [Complex.add_re, hconj, Complex.conj_re] at hre
    change (ψs.eval (ζ : ℂ) * starRingEnd ℂ (φs.eval (ζ : ℂ))).re +
        (ψs.eval (ζ : ℂ) * starRingEnd ℂ (φs.eval (ζ : ℂ))).re = 2 at hre
    linarith
  have hre_one : (ψs.eval (ζ : ℂ) * starRingEnd ℂ (φs.eval (ζ : ℂ))).re = 1 := by linarith
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
  have hnum_eq : (ψs.eval (ζ : ℂ)).re * (φs.eval (ζ : ℂ)).re +
      (ψs.eval (ζ : ℂ)).im * (φs.eval (ζ : ℂ)).im =
      (ψs.eval (ζ : ℂ) * starRingEnd ℂ (φs.eval (ζ : ℂ))).re := by
    simp [Complex.mul_re]
  rw [hnum_eq, hre_one, one_div]

/-- For `n ≥ 1`, `‖a‖ < 1`, and `‖z‖ < 1`, the Herglotz transform of `perturbedWallMeasure μ n a`
equals `ψ̃_n^*(z) / φ̃_n^*(z)`. -/
theorem herglotzTransform_perturbedWallMeasure {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (perturbedWallMeasure μ n a).herglotzTransform z =
      (opucPerturbedPsiStar μ n a).eval z / (opucPerturbedPhiStar μ n a).eval z := by
  let f : ℂ → ℂ :=
    fun w ↦ (opucPerturbedPsiStar μ n a).eval w / (opucPerturbedPhiStar μ n a).eval w
  have hf_diff : DifferentiableOn ℂ f (closedBall 0 1) := fun w hw ↦
    ((opucPerturbedPsiStar μ n a).differentiable.differentiableAt.div
      (opucPerturbedPhiStar μ n a).differentiable.differentiableAt
      (Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha
        (mem_closedBall_zero_iff.mp hw))).differentiableWithinAt
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 zero_ne_one.symm
  have hf_dc : DiffContOnCl ℂ f (ball 0 1) :=
    ⟨hf_diff.mono ball_subset_closedBall, hcl ▸ hf_diff.continuousOn⟩
  have hform := hf_dc.circleAverage_herglotzRieszKernel_smul_re_add
    (by simpa [mem_ball_zero_iff] using hz)
  have hf0 : f 0 = 1 := by
    have hne : (opucPerturbedPhiStar μ n a).eval 0 ≠ 0 :=
      Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha (by simp)
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hψ0 : (opucOrthonormalPsiStar μ (n - 1)).eval 0 =
        (opucOrthonormalPhiStar μ (n - 1)).eval 0 := by
      rw [Polynomial.opucOrthonormalPsiStar_def, Polynomial.eval_zero_opucOrthonormalPhiStar,
        Polynomial.opucNormSq_zero, smul_eq_C_mul, eval_mul, eval_C,
        Polynomial.eval_zero_opucPsiStar, mul_one]
      simp [Measure.real, measure_univ]
    have hnum : (opucPerturbedPsiStar μ n a).eval 0 =
        (opucPerturbedPhiStar μ n a).eval 0 := by
      conv_lhs => rw [hn_eq]
      conv_rhs => rw [hn_eq]
      rw [Polynomial.opucPerturbedPsiStar_succ, Polynomial.opucPerturbedPhiStar_succ,
        smul_eq_C_mul, smul_eq_C_mul]
      simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, mul_zero, zero_mul, add_zero,
        sub_zero]
      rw [hψ0]
    dsimp [f]
    rw [hnum, div_self hne]
  have hf0_im : (f 0).im = 0 := by rw [hf0, Complex.one_im]
  rw [hf0_im, Complex.ofReal_zero, zero_mul, add_zero] at hform
  rw [Measure.herglotzTransform_def,
    integral_perturbedWallMeasure hsupp hn ha (fun ζ : ℂ ↦ (ζ + z) / (ζ - z))]
  change _ = f z
  rw [← hform]
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  rw [abs_one] at hζ
  let ξ : Circle := ⟨ζ, hζ⟩
  have hre := re_perturbedPsiStar_div_perturbedPhiStar_circle hsupp hn ha ξ
  have hker : herglotzRieszKernel 0 z ζ = (ζ + z) / (ζ - z) := by
    simp [herglotzRieszKernel_def]
  rw [hker]
  simp only [Complex.real_smul, smul_eq_mul, show (f ζ).re =
    (‖(opucPerturbedPhiStar μ n a).eval ζ‖ ^ 2)⁻¹ from hre, mul_comm]

/-- For `n ≥ 1` and `‖a‖ < 1`, `perturbedWallMeasure μ n a` is a probability measure on `Circle`. -/
theorem isProbabilityMeasure_perturbedWallMeasure {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) :
    IsProbabilityMeasure (perturbedWallMeasure μ n a) := by
  have : IsFiniteMeasure (perturbedWallMeasure μ n a) :=
    isFiniteMeasure_perturbedWallMeasure hsupp hn ha
  have h0 := herglotzTransform_perturbedWallMeasure hsupp hn ha (by norm_num : ‖(0 : ℂ)‖ < 1)
  have hne : (opucPerturbedPhiStar μ n a).eval 0 ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha (by simp)
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hnum : (opucPerturbedPsiStar μ n a).eval 0 = (opucPerturbedPhiStar μ n a).eval 0 := by
    have hψ0 : (opucOrthonormalPsiStar μ (n - 1)).eval 0 =
        (opucOrthonormalPhiStar μ (n - 1)).eval 0 := by
      rw [Polynomial.opucOrthonormalPsiStar_def, Polynomial.eval_zero_opucOrthonormalPhiStar,
        Polynomial.opucNormSq_zero, smul_eq_C_mul, eval_mul, eval_C,
        Polynomial.eval_zero_opucPsiStar, mul_one]
      simp [Measure.real, measure_univ]
    conv_lhs => rw [hn_eq]
    conv_rhs => rw [hn_eq]
    rw [Polynomial.opucPerturbedPsiStar_succ, Polynomial.opucPerturbedPhiStar_succ,
      smul_eq_C_mul, smul_eq_C_mul]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, mul_zero, zero_mul, add_zero,
      sub_zero]
    rw [hψ0]
  rw [Measure.herglotzTransform_zero, hnum, div_self hne] at h0
  have hreal : (perturbedWallMeasure μ n a).real Set.univ = 1 := Complex.ofReal_injective h0
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (perturbedWallMeasure μ n a) Set.univ),
    ← Measure.real, hreal, ENNReal.ofReal_one]

private lemma herglotzTransform_sub_perturbedWallMeasure {μ : Measure Circle}
    [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n)
    {a : ℂ} (ha : ‖a‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    let s : ℂ := ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ)
    μ.herglotzTransform z - (perturbedWallMeasure μ n a).herglotzTransform z =
      z ^ n * (s * (schurAlpha μ (n - 1) z - a * schurBeta μ (n - 1) z) /
        (opucPerturbedPhiStar μ n a).eval z) := by
  intro s
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  let m := n - 1
  have hφ_ne : (opucPerturbedPhiStar μ (m + 1) a).eval z ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp (by omega) ha hz.le
  rw [herglotzTransform_perturbedWallMeasure hsupp hn ha hz]
  conv_lhs => rw [hn_eq]
  conv_rhs => rw [hn_eq]
  have hnum : μ.herglotzTransform z * (opucPerturbedPhiStar μ (m + 1) a).eval z -
      (opucPerturbedPsiStar μ (m + 1) a).eval z =
      z ^ (m + 1) * (s * (schurAlpha μ m z - a * schurBeta μ m z)) := by
    rw [Polynomial.opucPerturbedPhiStar_succ, Polynomial.opucPerturbedPsiStar_succ,
      smul_eq_C_mul, smul_eq_C_mul]
    simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X]
    have h1 := herglotzTransform_mul_opucOrthonormalPhiStar_sub_eq_schurAlpha hsupp m hz
    have h2 := herglotzTransform_mul_opucOrthonormalPhi_add_eq_schurBeta hsupp m hz
    calc
      μ.herglotzTransform z *
            (((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) * ((opucOrthonormalPhiStar μ m).eval z -
              a * z * (opucOrthonormalPhi μ m).eval z)) -
          ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) * ((opucOrthonormalPsiStar μ m).eval z +
            a * z * (opucOrthonormalPsi μ m).eval z)
          = s * ((μ.herglotzTransform z * (opucOrthonormalPhiStar μ m).eval z -
                (opucOrthonormalPsiStar μ m).eval z) -
              a * z * (μ.herglotzTransform z * (opucOrthonormalPhi μ m).eval z +
                (opucOrthonormalPsi μ m).eval z)) := by dsimp [s]; ring
      _ = s * (z ^ (m + 1) * schurAlpha μ m z - a * z * (z ^ m * schurBeta μ m z)) := by
            rw [h1, h2]
      _ = z ^ (m + 1) * (s * (schurAlpha μ m z - a * schurBeta μ m z)) := by
            rw [pow_succ]; ring
  change μ.herglotzTransform z -
      (opucPerturbedPsiStar μ (m + 1) a).eval z / (opucPerturbedPhiStar μ (m + 1) a).eval z =
    z ^ (m + 1) * (s * (schurAlpha μ m z - a * schurBeta μ m z) /
      (opucPerturbedPhiStar μ (m + 1) a).eval z)
  field_simp [hφ_ne]
  simpa [mul_assoc] using hnum

/-- At `z = λ`, the Geronimus perturbed measure matches the Herglotz transform of `μ`:
`(perturbedWallMeasure μ n (perturbedWallParam μ n λ)).herglotzTransform λ = μ.herglotzTransform λ`.
-/
theorem herglotzTransform_perturbedWallMeasure_eq_self {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    (perturbedWallMeasure μ n (perturbedWallParam μ n lam)).herglotzTransform lam =
      μ.herglotzTransform lam := by
  have ha : ‖perturbedWallParam μ n lam‖ < 1 :=
    norm_perturbedWallParam_lt_one hsupp n hlam
  have hβ : schurBeta μ (n - 1) lam ≠ 0 :=
    (schurBeta_ne_zero_and_norm_schurAlpha_lt hsupp (n - 1) lam (mem_ball_zero_iff.mpr hlam)).1
  have hsub := herglotzTransform_sub_perturbedWallMeasure hsupp hn ha hlam
  have hzero : schurAlpha μ (n - 1) lam -
      perturbedWallParam μ n lam * schurBeta μ (n - 1) lam = 0 := by
    rw [perturbedWallParam_def, div_mul_cancel₀ _ hβ, sub_self]
  dsimp only at hsub
  rw [hzero, mul_zero, zero_div, mul_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

private lemma herglotz_kernel_geom_expansion (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (ξ : Circle) :
    (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) =
      1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), z ^ k * (starRingEnd ℂ (ξ : ℂ)) ^ k +
        2 * z ^ (m + 1) * (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) := by
  have hne : (ξ : ℂ) - z ≠ 0 := circle_sub_ne_zero (mem_ball_zero_iff.mpr hz) ξ
  have hξ : (ξ : ℂ) * starRingEnd ℂ (ξ : ℂ) = 1 := by rw [Complex.mul_conj]; simp
  induction m with
  | zero =>
    simp only [zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, pow_zero, pow_one,
      mul_one]
    field_simp [hne]
    ring
  | succ m ih =>
    rw [ih]
    have hico : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [hico, Finset.sum_insert hnot, mul_add]
    have hstep :
        2 * z ^ (m + 1) * (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) =
          2 * (z ^ (m + 1) * (starRingEnd ℂ (ξ : ℂ)) ^ (m + 1)) +
            2 * z ^ (m + 1 + 1) * (starRingEnd ℂ (ξ : ℂ)) ^ (m + 1) / ((ξ : ℂ) - z) := by
      field_simp [hne]
      have hpow : z ^ (m + 1) * starRingEnd ℂ (ξ : ℂ) ^ m *
          ((ξ : ℂ) * starRingEnd ℂ (ξ : ℂ)) =
          z ^ (m + 1) * starRingEnd ℂ (ξ : ℂ) ^ (m + 1) * ((ξ : ℂ) - z) +
            z ^ (m + 1 + 1) * starRingEnd ℂ (ξ : ℂ) ^ (m + 1) := by
        rw [pow_succ, pow_succ]; ring
      calc
        z ^ (m + 1) * starRingEnd ℂ (ξ : ℂ) ^ m
            = z ^ (m + 1) * starRingEnd ℂ (ξ : ℂ) ^ m *
                ((ξ : ℂ) * starRingEnd ℂ (ξ : ℂ)) := by rw [hξ, mul_one]
        _ = (starRingEnd ℂ (ξ : ℂ)) ^ (m + 1) * (z ^ (m + 1) * ((ξ : ℂ) - z) +
              z ^ (m + 1 + 1)) := by rw [hpow]; ring
    rw [hstep]; ring

/-- Moment agreement for anti-holomorphic monomials up to order `n - 1` between `μ` and
`perturbedWallMeasure μ n a`. -/
theorem integral_conj_pow_eq_perturbedWallMeasure {μ : Measure Circle}
    [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n)
    {a : ℂ} (ha : ‖a‖ < 1) :
    ∀ k : ℕ, k ≤ n - 1 →
      ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂μ =
        ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂perturbedWallMeasure μ n a := by
  let ν := perturbedWallMeasure μ n a
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_perturbedWallMeasure hsupp hn ha
  let s : ℂ := ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ)
  let Q : ℂ → ℂ := fun z ↦
    s * (schurAlpha μ (n - 1) z - a * schurBeta μ (n - 1) z) /
      (opucPerturbedPhiStar μ n a).eval z
  let R : ℂ → ℂ := fun z ↦
    2 * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) ∂μ -
      2 * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) ∂ν
  have hQ_cont : ContinuousAt Q 0 := by
    have hα : ContinuousAt (schurAlpha μ (n - 1)) 0 :=
      (differentiableOn_schurAlpha μ (n - 1)).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hβ : ContinuousAt (schurBeta μ (n - 1)) 0 :=
      (differentiableOn_schurBeta μ (n - 1)).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hp : ContinuousAt (fun z ↦ (opucPerturbedPhiStar μ n a).eval z) 0 :=
      (opucPerturbedPhiStar μ n a).continuous.continuousAt
    exact (continuousAt_const.mul (hα.sub (continuousAt_const.mul hβ))).div hp
      (Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha (by simp))
  have hR_cont : ContinuousAt R 0 := by
    have hμ_diff : DifferentiableOn ℂ (fun z : ℂ ↦
        ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) * 1 ∂μ) (ball 0 1) :=
      differentiableOn_integral_div_sub (n - 1) continuous_const
    have hν_diff : DifferentiableOn ℂ (fun z : ℂ ↦
        ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) * 1 ∂ν) (ball 0 1) :=
      differentiableOn_integral_div_sub (n - 1) continuous_const
    have hR_diff : DifferentiableOn ℂ R (ball 0 1) := by
      have hfun : R = fun z : ℂ ↦
          2 * (∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) * 1 ∂μ) -
          2 * (∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) * 1 ∂ν) := by
        ext z; simp [R]
      rw [hfun]
      exact (hμ_diff.const_mul 2).sub (hν_diff.const_mul 2)
    exact hR_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  let c : ℕ → ℂ := fun k ↦
    ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂μ -
      ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂ν
  have hexp : ∀ (ρ : Measure Circle) [IsProbabilityMeasure ρ] {z : ℂ}, ‖z‖ < 1 →
      ρ.herglotzTransform z = 1 +
        2 * ∑ k ∈ Finset.Ico 1 n, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂ρ +
        2 * z ^ n * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) ∂ρ := by
    intro ρ hρ z hz
    rw [Measure.herglotzTransform_def]
    let f₁ : Circle → ℂ := fun _ ↦ 1
    let f₂ : Circle → ℂ := fun ξ ↦ ∑ k ∈ Finset.Ico 1 n, (2 * z ^ k) * (starRingEnd ℂ (ξ : ℂ)) ^ k
    let f₃ : Circle → ℂ := fun ξ ↦ (2 * z ^ n) * ((starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z))
    have hfun : (fun ξ : Circle ↦ ((ξ : ℂ) + z) / ((ξ : ℂ) - z)) = f₁ + f₂ + f₃ := by
      ext ξ
      have hker := herglotz_kernel_geom_expansion (n - 1) hz ξ
      rw [Nat.sub_add_cancel hn] at hker
      dsimp [f₁, f₂, f₃]
      rw [hker, Finset.mul_sum]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · ring
    have h1_int : Integrable f₁ ρ := integrable_const 1
    have hk_int : ∀ k : ℕ, Integrable (fun ξ : Circle ↦
        (2 * z ^ k) * (starRingEnd ℂ (ξ : ℂ)) ^ k) ρ := fun k ↦
      integrable_of_continuous_circle ρ
        (continuous_const.mul ((continuous_star.comp continuous_circle_coe).pow k))
    have h_sum_gen : ∀ s : Finset ℕ, Integrable
        (fun ξ : Circle ↦ ∑ k ∈ s, (2 * z ^ k) * (starRingEnd ℂ (ξ : ℂ)) ^ k) ρ := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert k s' hks ihs =>
        have h_eq : (fun ξ : Circle ↦ ∑ j ∈ insert k s',
            (2 * z ^ j) * (starRingEnd ℂ (ξ : ℂ)) ^ j) =
            (fun ξ : Circle ↦ (2 * z ^ k) * (starRingEnd ℂ (ξ : ℂ)) ^ k) +
            (fun ξ : Circle ↦ ∑ j ∈ s', (2 * z ^ j) * (starRingEnd ℂ (ξ : ℂ)) ^ j) := by
          ext ξ; exact Finset.sum_insert hks
        rw [h_eq]
        exact (hk_int k).add ihs
    have hsum_int : Integrable f₂ ρ := h_sum_gen _
    have hrem_int : Integrable f₃ ρ :=
      integrable_of_continuous_circle ρ
        (continuous_const.mul (((continuous_star.comp continuous_circle_coe).pow (n - 1)).div
          (continuous_circle_coe.sub continuous_const)
          (circle_sub_ne_zero (mem_ball_zero_iff.mpr hz))))
    have h_f1 : ∫ ξ : Circle, f₁ ξ ∂ρ = 1 := by
      simp [f₁, integral_const, Measure.real, measure_univ]
    have h_f2 : ∫ ξ : Circle, f₂ ξ ∂ρ =
        2 * ∑ k ∈ Finset.Ico 1 n, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂ρ := by
      have h_int_sum : ∀ s : Finset ℕ,
          (∫ ξ : Circle, ∑ k ∈ s, (2 * z ^ k) * (starRingEnd ℂ (ξ : ℂ)) ^ k ∂ρ) =
          2 * ∑ k ∈ s, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂ρ := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert k s' hks ihs =>
          have h_eq : (fun ξ : Circle ↦ ∑ j ∈ insert k s',
              (2 * z ^ j) * (starRingEnd ℂ (ξ : ℂ)) ^ j) =
              (fun ξ : Circle ↦ (2 * z ^ k) * (starRingEnd ℂ (ξ : ℂ)) ^ k) +
              (fun ξ : Circle ↦ ∑ j ∈ s', (2 * z ^ j) * (starRingEnd ℂ (ξ : ℂ)) ^ j) := by
            ext ξ; exact Finset.sum_insert hks
          have hadd := integral_add (hk_int k) (h_sum_gen s')
          have hcongr : ∫ ξ : Circle, ∑ j ∈ insert k s',
              (2 * z ^ j) * (starRingEnd ℂ (ξ : ℂ)) ^ j ∂ρ =
              ∫ ξ : Circle,
                ((2 * z ^ k) * (starRingEnd ℂ (ξ : ℂ)) ^ k +
                 ∑ j ∈ s', (2 * z ^ j) * (starRingEnd ℂ (ξ : ℂ)) ^ j) ∂ρ :=
            integral_congr_ae (Eventually.of_forall fun ξ ↦ congrFun h_eq ξ)
          rw [hcongr, hadd, ihs, integral_const_mul, Finset.sum_insert hks]
          ring
      exact h_int_sum _
    have h_f3 : ∫ ξ : Circle, f₃ ξ ∂ρ =
        2 * z ^ n * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) ∂ρ := by
      dsimp [f₃]
      rw [integral_const_mul]
    rw [hfun]
    have hadd1 : ∫ ξ : Circle, (f₁ + f₂ + f₃) ξ ∂ρ =
        (∫ ξ : Circle, (f₁ + f₂) ξ ∂ρ) + ∫ ξ : Circle, f₃ ξ ∂ρ :=
      integral_add (h1_int.add hsum_int) hrem_int
    have hadd2 : ∫ ξ : Circle, (f₁ + f₂) ξ ∂ρ =
        (∫ ξ : Circle, f₁ ξ ∂ρ) + ∫ ξ : Circle, f₂ ξ ∂ρ :=
      integral_add h1_int hsum_int
    rw [hadd1, hadd2, h_f1, h_f2, h_f3]
  have h_id : ∀ {z : ℂ}, ‖z‖ < 1 →
      2 * ∑ k ∈ Finset.Ico 1 n, z ^ k * c k = z ^ n * (Q z - R z) := fun {z} hz ↦ by
    have h1 := hexp μ hz
    have h2 := hexp ν hz
    have hsub := herglotzTransform_sub_perturbedWallMeasure hsupp hn ha hz
    have hdiff : μ.herglotzTransform z - ν.herglotzTransform z =
        2 * ∑ k ∈ Finset.Ico 1 n, z ^ k * c k + z ^ n * R z := by
      rw [h1, h2]
      have hsum_sub : ∑ k ∈ Finset.Ico 1 n, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂μ -
          ∑ k ∈ Finset.Ico 1 n, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂ν =
          ∑ k ∈ Finset.Ico 1 n, z ^ k * c k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; ring
      calc
        1 + 2 * ∑ k ∈ Finset.Ico 1 n, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂μ +
            2 * z ^ n * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) ∂μ -
          (1 + 2 * ∑ k ∈ Finset.Ico 1 n, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂ν +
            2 * z ^ n * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) ∂ν)
            = 2 * (∑ k ∈ Finset.Ico 1 n, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂μ -
                  ∑ k ∈ Finset.Ico 1 n, z ^ k * ∫ ξ : Circle, (starRingEnd ℂ (ξ : ℂ)) ^ k ∂ν) +
                z ^ n * R z := by dsimp [R]; ring
        _ = 2 * ∑ k ∈ Finset.Ico 1 n, z ^ k * c k + z ^ n * R z := by rw [hsum_sub]
    rw [hdiff] at hsub
    change _ = z ^ n * Q z at hsub
    linear_combination hsub
  have hc_zero : ∀ k, k ≤ n - 1 → c k = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [c, integral_const, Measure.real, measure_univ]
      · have hkn : k < n := by omega
        let w : ℕ → ℂ := fun N ↦ (((N : ℝ) + 2)⁻¹ : ℝ)
        have hw_norm : ∀ N : ℕ, ‖w N‖ < 1 := fun N ↦ by
          have hN : (1 : ℝ) < (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
          have hN_pos : 0 < (N : ℝ) + 2 := by linarith
          change ‖Complex.ofReal ((N : ℝ) + 2)⁻¹‖ < 1
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
          exact inv_lt_one_of_one_lt₀ hN
        have hw_ne : ∀ N : ℕ, w N ≠ 0 := fun N ↦ by
          have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
          exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hN_pos.ne')
        have hw_lim : Tendsto w atTop (𝓝 0) := by
          have h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact (Complex.continuous_ofReal.tendsto 0).comp h0
        have hsum_eq : ∀ {z : ℂ}, ‖z‖ < 1 →
            ∑ j ∈ Finset.Ico 1 n, z ^ j * c j =
              z ^ k * c k + ∑ j ∈ Finset.Ico (k + 1) n, z ^ j * c j := fun {z} _ ↦ by
          have hsplit : Finset.Ico 1 n =
              Finset.Ico 1 k ∪ (insert k (Finset.Ico (k + 1) n)) := by
            ext j; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]; omega
          have hdisj : Disjoint (Finset.Ico 1 k) (insert k (Finset.Ico (k + 1) n)) := by
            rw [Finset.disjoint_left]
            intro j hj
            simp only [Finset.mem_Ico, Finset.mem_insert] at hj ⊢
            omega
          have hk_not : k ∉ Finset.Ico (k + 1) n := by simp
          have hhead : ∑ j ∈ Finset.Ico 1 k, z ^ j * c j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
            rw [ih j hj_lt (by omega), mul_zero]
          rw [hsplit, Finset.sum_union hdisj, hhead, zero_add, Finset.sum_insert hk_not]
        have hdiv_eq : ∀ N : ℕ,
            2 * c k + 2 * ∑ j ∈ Finset.Ico (k + 1) n, (w N) ^ (j - k) * c j =
              (w N) ^ (n - k) * (Q (w N) - R (w N)) := fun N ↦ by
          have hid := h_id (hw_norm N)
          rw [hsum_eq (hw_norm N)] at hid
          have hwk : (w N) ^ k ≠ 0 := pow_ne_zero k (hw_ne N)
          apply mul_left_cancel₀ hwk
          have hsum_pow : (w N) ^ k * ∑ j ∈ Finset.Ico (k + 1) n, (w N) ^ (j - k) * c j =
              ∑ j ∈ Finset.Ico (k + 1) n, (w N) ^ j * c j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hkj : k ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
            rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hkj]
          calc
            (w N) ^ k * (2 * c k + 2 * ∑ j ∈ Finset.Ico (k + 1) n, (w N) ^ (j - k) * c j)
                = 2 * ((w N) ^ k * c k +
                    ((w N) ^ k * ∑ j ∈ Finset.Ico (k + 1) n, (w N) ^ (j - k) * c j)) := by ring
            _ = 2 * ((w N) ^ k * c k + ∑ j ∈ Finset.Ico (k + 1) n, (w N) ^ j * c j) := by
                  rw [hsum_pow]
            _ = (w N) ^ n * (Q (w N) - R (w N)) := hid
            _ = (w N) ^ k * ((w N) ^ (n - k) * (Q (w N) - R (w N))) := by
                  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn.le]
        have hlim_lhs : Tendsto
            (fun N ↦ 2 * c k + 2 * ∑ j ∈ Finset.Ico (k + 1) n, (w N) ^ (j - k) * c j)
            atTop (𝓝 (2 * c k)) := by
          have hsum_lim : Tendsto
              (fun N ↦ ∑ j ∈ Finset.Ico (k + 1) n, (w N) ^ (j - k) * c j) atTop (𝓝 0) := by
            have h_gen : ∀ s : Finset ℕ, (∀ j ∈ s, 0 < j - k) →
                Tendsto (fun N ↦ ∑ j ∈ s, (w N) ^ (j - k) * c j) atTop (𝓝 0) := by
              intro s hs
              induction s using Finset.induction with
              | empty => simp
              | @insert j s' hjs ihs =>
                simp_rw [Finset.sum_insert hjs]
                have hj0 : 0 < j - k := hs j (Finset.mem_insert_self j s')
                have h1 : Tendsto (fun N ↦ (w N) ^ (j - k) * c j) atTop (𝓝 0) := by
                  simpa [zero_pow hj0.ne'] using (hw_lim.pow (j - k)).mul_const (c j)
                simpa using h1.add (ihs fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
            exact h_gen _ fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; omega
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsum_lim)
        have hlim_rhs : Tendsto (fun N ↦ (w N) ^ (n - k) * (Q (w N) - R (w N))) atTop (𝓝 0) := by
          have hpos : 0 < n - k := by omega
          have hQR : Tendsto (fun N ↦ Q (w N) - R (w N)) atTop (𝓝 (Q 0 - R 0)) :=
            (hQ_cont.tendsto.comp hw_lim).sub (hR_cont.tendsto.comp hw_lim)
          simpa [zero_pow hpos.ne'] using ((hw_lim.pow (n - k)).mul hQR)
        have h2ck : 2 * c k = 0 :=
          tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ (hdiv_eq N).symm)
        exact (mul_eq_zero.mp h2ck).resolve_left (by norm_num)
  exact fun k hk ↦ sub_eq_zero.mp (hc_zero k hk)

/-- Moment agreement for holomorphic monomials up to order `n - 1` between `μ` and
`perturbedWallMeasure μ n a`. -/
theorem integral_pow_eq_perturbedWallMeasure {μ : Measure Circle}
    [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n)
    {a : ℂ} (ha : ‖a‖ < 1) :
    ∀ k : ℕ, k ≤ n - 1 →
      ∫ ξ : Circle, (ξ : ℂ) ^ k ∂μ =
        ∫ ξ : Circle, (ξ : ℂ) ^ k ∂perturbedWallMeasure μ n a := by
  intro k hk
  have hconj := integral_conj_pow_eq_perturbedWallMeasure hsupp hn ha k hk
  have h1 := congrArg (starRingEnd ℂ) hconj
  rw [← integral_conj, ← integral_conj] at h1
  simpa only [map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply] using h1

end Papers.arxiv_2306_13722

end
