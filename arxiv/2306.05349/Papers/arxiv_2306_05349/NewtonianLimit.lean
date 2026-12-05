module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae
   Yun, "Relativistic BGK model for gas mixtures", arXiv:2306.05349,
   https://arxiv.org/abs/2306.05349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_05349.JuttnerWellDefined

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Newtonian Limit of the Multi-Species Relativistic BGK Model

This module formalizes the classical non-relativistic mixture BGK parameters, the dimensionless
rescaling of the relativistic Marle-type BGK equation and its Jüttner attractor, the small-`ε`
asymptotic scaling `β̃⁻¹ ≤ C ε²`, and pointwise convergence `𝓙̄_i(f̄) → ℳ_i(f̄)` as `ε → 0⁺`
(under standard Lean axioms).

## Main declarations

* `classicalDensityNR`, `classicalBulkVelNR`, `classicalTempNR`, `classicalEqVelNR`,
  `classicalEqTempNR`, `classicalMaxwellian`: classical mixture parameters and Maxwellian `ℳ_i(f)`.
* `dimlessGamma`, `rescaledDist`, `dimlessMomentumSum`, `dimlessU`, `dimlessBeta`,
  `juttnerDimless`: dimensionless Lorentz factor, rescaled `f̄`, `Ū^μ`, `β̃`, and `𝓙̄_i(f̄)`.
* `lemma_dimensionless_J_U`, `lemma_dimensionless_J`, `dimlessBeta_spec`,
  `marle_pde_rescaled_iff`: rescaling identities and equivalence with dimensionless Marle PDE.
* `dimlessGamma_sub_one_bound`, `exists_besselK_two_div_one_sub_two_term_le`,
  `tendsto_dimlessBeta_atTop`, `exists_dimlessBeta_inv_le_const_mul_sq`: `β̃ → ∞` and `β̃⁻¹ ≤ C ε²`.
* `tendsto_integral_inv_dimlessGamma_remainder`, `tendsto_dimlessGamma_moment_vec`,
  `tendsto_scaled_dimlessBeta_inv`, `tendsto_juttnerDimless_classicalMaxwellian`,
  `tendsto_dimless_marle_rhs`: moment limits, `(ε² c² β̃)⁻¹ → T^{nr}`, `𝓙̄_i(f̄) → ℳ_i(f̄)`.
* `newtonianLimit_gaussian_witness`: two-species Gaussian mixture joint non-vacuity witness.

## Source correspondence

Section 6 of Hwang, Lee, and Yun, `arXiv:2306.05349`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2306_05349

/-! ### Classical Non-Relativistic Mixture Objects and Positivity -/

/-- Classical non-relativistic macroscopic number density `n_i^{nr} = ∫ f_i dv`. -/
def classicalDensityNR (f : Mom → ℝ) : ℝ := ∫ v : Mom, f v

/-- Unfolding identity for `classicalDensityNR`. -/
theorem classicalDensityNR_def (f : Mom → ℝ) : classicalDensityNR f = ∫ v : Mom, f v := rfl

/-- Classical non-relativistic bulk velocity `u_i^{nr} = (n_i^{nr})⁻¹ ∫ v f_i dv`. -/
def classicalBulkVelNR (f : Mom → ℝ) : Mom := (classicalDensityNR f)⁻¹ • ∫ v : Mom, f v • v

/-- Unfolding identity for `classicalBulkVelNR`. -/
theorem classicalBulkVelNR_def (f : Mom → ℝ) :
    classicalBulkVelNR f = (classicalDensityNR f)⁻¹ • ∫ v : Mom, f v • v := rfl

/-- Classical non-relativistic temperature
`T_i^{nr} = (m_i / (3 n_i^{nr})) ∫ ‖v - u_i^{nr}‖² f_i`. -/
def classicalTempNR (m : ℝ) (f : Mom → ℝ) : ℝ :=
  (m / (3 * classicalDensityNR f)) * ∫ v : Mom, ‖v - classicalBulkVelNR f‖ ^ 2 * f v

/-- Unfolding identity for `classicalTempNR`. -/
theorem classicalTempNR_def (m : ℝ) (f : Mom → ℝ) :
    classicalTempNR m f =
      (m / (3 * classicalDensityNR f)) * ∫ v : Mom, ‖v - classicalBulkVelNR f‖ ^ 2 * f v := rfl

/-- Classical mixture equilibrium velocity `U^{nr}`. -/
def classicalEqVelNR {N : ℕ} (ν m : Fin N → ℝ) (f : Fin N → Mom → ℝ) : Mom :=
  (∑ i : Fin N, ν i * m i * classicalDensityNR (f i))⁻¹ •
    ∑ i : Fin N, (ν i * m i * classicalDensityNR (f i)) • classicalBulkVelNR (f i)

/-- Unfolding identity for `classicalEqVelNR`. -/
theorem classicalEqVelNR_def {N : ℕ} (ν m : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    classicalEqVelNR ν m f =
      (∑ i : Fin N, ν i * m i * classicalDensityNR (f i))⁻¹ •
        ∑ i : Fin N, (ν i * m i * classicalDensityNR (f i)) • classicalBulkVelNR (f i) := rfl

/-- Classical mixture equilibrium temperature `T^{nr}` determined by total kinetic energy. -/
def classicalEqTempNR {N : ℕ} (ν m : Fin N → ℝ) (f : Fin N → Mom → ℝ) : ℝ :=
  (∑ i : Fin N, ν i * (1 / 2 * m i * classicalDensityNR (f i) *
      (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) +
        3 / 2 * classicalDensityNR (f i) * classicalTempNR (m i) (f i))) /
    (3 / 2 * ∑ i : Fin N, ν i * classicalDensityNR (f i))

/-- Unfolding identity for `classicalEqTempNR`. -/
theorem classicalEqTempNR_def {N : ℕ} (ν m : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    classicalEqTempNR ν m f =
      (∑ i : Fin N, ν i * (1 / 2 * m i * classicalDensityNR (f i) *
          (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) +
            3 / 2 * classicalDensityNR (f i) * classicalTempNR (m i) (f i))) /
        (3 / 2 * ∑ i : Fin N, ν i * classicalDensityNR (f i)) := rfl

/-- Classical multi-species local Maxwellian `ℳ_i(f)(v)`. -/
def classicalMaxwellian {N : ℕ} (ν m : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (i : Fin N) (v : Mom) : ℝ :=
  classicalDensityNR (f i) * (m i / (2 * Real.pi * classicalEqTempNR ν m f)) ^ (3 / 2 : ℝ) *
    Real.exp (-m i * ‖v - classicalEqVelNR ν m f‖ ^ 2 / (2 * classicalEqTempNR ν m f))

/-- Unfolding identity for `classicalMaxwellian`. -/
theorem classicalMaxwellian_def {N : ℕ} (ν m : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (i : Fin N) (v : Mom) :
    classicalMaxwellian ν m f i v =
      classicalDensityNR (f i) * (m i / (2 * Real.pi * classicalEqTempNR ν m f)) ^ (3 / 2 : ℝ) *
        Real.exp (-m i * ‖v - classicalEqVelNR ν m f‖ ^ 2 / (2 * classicalEqTempNR ν m f)) :=
  rfl

/-- Integrability of `v ↦ ‖v‖ * f v` from `Integrable f` and `Integrable (‖v‖² * f v)`. -/
theorem integrable_norm_mul_of_sq {f : Mom → ℝ} (hf : Integrable f)
    (hf_sq : Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f v)) :
    Integrable (fun v : Mom ↦ ‖v‖ * f v) := by
  refine Integrable.mono' ((hf.norm.const_mul (1 / 2 : ℝ)).add (hf_sq.norm.const_mul (1 / 2 : ℝ)))
      (continuous_norm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ by
        change ‖‖v‖ * f v‖ ≤ (1 / 2 : ℝ) * ‖f v‖ + (1 / 2 : ℝ) * ‖‖v‖ ^ 2 * f v‖
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v),
          abs_of_nonneg (sq_nonneg ‖v‖)]
        nlinarith [sq_nonneg (‖v‖ - 1), abs_nonneg (f v)])

/-- Integrability of `v ↦ f v • v` from `Integrable f` and `Integrable (‖v‖² * f v)`. -/
theorem integrable_smul_of_sq {f : Mom → ℝ} (hf : Integrable f)
    (hf_sq : Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f v)) : Integrable (fun v : Mom ↦ f v • v) := by
  refine Integrable.mono' ((hf.norm.const_mul (1 / 2 : ℝ)).add (hf_sq.norm.const_mul (1 / 2 : ℝ)))
      (hf.aestronglyMeasurable.smul aestronglyMeasurable_id) (Eventually.of_forall fun v ↦ by
        change ‖f v • v‖ ≤ (1 / 2 : ℝ) * ‖f v‖ + (1 / 2 : ℝ) * ‖‖v‖ ^ 2 * f v‖
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
        nlinarith [sq_nonneg (‖v‖ - 1), abs_nonneg (f v)])

/-- Integrability of `v ↦ ‖v - u‖² * f v` from `Integrable f` and `Integrable (‖v‖² * f v)`. -/
theorem integrable_norm_sub_sq_mul {f : Mom → ℝ} (hf : Integrable f)
    (hf_sq : Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f v)) (u : Mom) :
    Integrable (fun v : Mom ↦ ‖v - u‖ ^ 2 * f v) := by
  refine Integrable.mono' ((hf_sq.norm.const_mul 2).add (hf.norm.const_mul (2 * ‖u‖ ^ 2)))
      (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (Eventually.of_forall fun v ↦ by
        change ‖‖v - u‖ ^ 2 * f v‖ ≤ 2 * ‖‖v‖ ^ 2 * f v‖ + 2 * ‖u‖ ^ 2 * ‖f v‖
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v - u‖),
          abs_of_nonneg (sq_nonneg ‖v‖)]
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v u) 2
        nlinarith [sq_nonneg (‖v‖ - ‖u‖), abs_nonneg (f v)])

/-- Positivity of `classicalDensityNR f` for an integrable, nonnegative, a.e.-nonzero `f`. -/
theorem classicalDensityNR_pos {f : Mom → ℝ} (hf_int : Integrable f)
    (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) : 0 < classicalDensityNR f :=
  integral_pos_of_nonneg_ae_ne_zero hf_int hf_nn hf_ne

/-- Clearing the density denominator in `classicalBulkVelNR`:
`n^{nr} • u^{nr} = ∫ f(v) • v dv`. -/
theorem classicalDensityNR_smul_classicalBulkVelNR {f : Mom → ℝ} (hf_int : Integrable f)
    (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    classicalDensityNR f • classicalBulkVelNR f = ∫ v : Mom, f v • v := by
  rw [classicalBulkVelNR_def, smul_smul,
    mul_inv_cancel₀ (classicalDensityNR_pos hf_int hf_nn hf_ne).ne', one_smul]

/-- Positivity of the classical species temperature `classicalTempNR m f` for `0 < m`. -/
theorem classicalTempNR_pos {m : ℝ} {f : Mom → ℝ} (hm : 0 < m) (hf_int : Integrable f)
    (hf_sq : Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f v)) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_ne : ¬ (f =ᵐ[volume] 0)) : 0 < classicalTempNR m f := by
  let u := classicalBulkVelNR f
  have hvar_ne : ¬ ((fun v : Mom ↦ ‖v - u‖ ^ 2 * f v) =ᵐ[volume] 0) := fun hzero ↦ hf_ne <| by
    filter_upwards [hzero, (by simp [ae_iff, measure_singleton u] :
      ∀ᵐ v ∂(volume : Measure Mom), v ≠ u)] with v hzv hvu
    exact (mul_eq_zero.mp hzv).resolve_left
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvu)))
  rw [classicalTempNR_def]
  exact mul_pos (div_pos hm (mul_pos (by norm_num) (classicalDensityNR_pos hf_int hf_nn hf_ne)))
    (integral_pos_of_nonneg_ae_ne_zero (integrable_norm_sub_sq_mul hf_int hf_sq u)
      (hf_nn.mono fun _ hv ↦ mul_nonneg (sq_nonneg _) hv) hvar_ne)

/-- Kinetic-energy variance identity for a single classical species. -/
theorem three_halves_mul_classicalDensityNR_mul_classicalTempNR {m : ℝ} {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_sq : Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f v))
    (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    3 / 2 * classicalDensityNR f * classicalTempNR m f =
      1 / 2 * m * ((∫ v : Mom, ‖v‖ ^ 2 * f v) -
        classicalDensityNR f * ‖classicalBulkVelNR f‖ ^ 2) := by
  let n := classicalDensityNR f; let u := classicalBulkVelNR f
  have hsmul_int := integrable_smul_of_sq hf_int hf_sq
  have hinner_int : Integrable (fun v : Mom ↦ 2 * ⟪u, f v • v⟫_ℝ) := by
    simpa only [innerSL_apply_apply] using ((innerSL ℝ u).integrable_comp hsmul_int).const_mul 2
  have hcomm : ∫ v : Mom, ⟪u, f v • v⟫_ℝ = n * ‖u‖ ^ 2 := by
    have hc := (innerSL ℝ u).integral_comp_comm hsmul_int; simp only [innerSL_apply_apply] at hc
    rw [hc, ← classicalDensityNR_smul_classicalBulkVelNR hf_int hf_nn hf_ne,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [show 3 / 2 * n * classicalTempNR m f = 1 / 2 * m * ∫ v : Mom, ‖v - u‖ ^ 2 * f v by
      rw [classicalTempNR_def]; dsimp only [n, u]
      field_simp [(classicalDensityNR_pos hf_int hf_nn hf_ne).ne'],
    show (fun v : Mom ↦ ‖v - u‖ ^ 2 * f v) =
      fun v : Mom ↦ (‖v‖ ^ 2 * f v - 2 * ⟪u, f v • v⟫_ℝ) + ‖u‖ ^ 2 * f v from
      funext fun v ↦ by rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v u]; ring,
    integral_add (f := fun v ↦ ‖v‖ ^ 2 * f v - 2 * ⟪u, f v • v⟫_ℝ)
      (g := fun v ↦ ‖u‖ ^ 2 * f v) (hf_sq.sub hinner_int) (hf_int.const_mul _),
    integral_sub hf_sq hinner_int, integral_const_mul, integral_const_mul, hcomm]
  change 1 / 2 * m * ((∫ v : Mom, ‖v‖ ^ 2 * f v) - 2 * (n * ‖u‖ ^ 2) + ‖u‖ ^ 2 * n) = _
  dsimp only [n, u]; ring

/-- Weighted velocity variance identity for `classicalEqVelNR`. -/
theorem sum_weighted_norm_sq_sub_eq_norm_sub_sq {N : ℕ} [NeZero N] {ν m : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hν : ∀ i, 0 < ν i) (hm : ∀ i, 0 < m i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    ∑ i : Fin N, ν i * m i * classicalDensityNR (f i) *
        (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) =
      ∑ i : Fin N, ν i * m i * classicalDensityNR (f i) *
        ‖classicalBulkVelNR (f i) - classicalEqVelNR ν m f‖ ^ 2 := by
  let w := fun i : Fin N ↦ ν i * m i * classicalDensityNR (f i)
  let u := fun i : Fin N ↦ classicalBulkVelNR (f i)
  let W := ∑ i : Fin N, w i; let U := classicalEqVelNR ν m f
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ mul_pos (mul_pos (hν i) (hm i))
    (classicalDensityNR_pos (hf_int i) (hf_nn i) (hf_ne i))) Finset.univ_nonempty
  have hWU : W • U = ∑ i : Fin N, w i • u i := by
    dsimp only [W, U, w, u]
    rw [classicalEqVelNR_def, smul_smul, mul_inv_cancel₀ hW_pos.ne', one_smul]
  have hinner_eq : ∑ i : Fin N, 2 * w i * ⟪u i, U⟫_ℝ = 2 * W * ‖U‖ ^ 2 := by
    rw [show 2 * W * ‖U‖ ^ 2 = 2 * ⟪∑ i : Fin N, w i • u i, U⟫_ℝ by
        rw [← hWU, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring,
      sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring
  change ∑ i : Fin N, w i * (‖u i‖ ^ 2 - ‖U‖ ^ 2) = ∑ i : Fin N, w i * ‖u i - U‖ ^ 2
  calc ∑ i : Fin N, w i * (‖u i‖ ^ 2 - ‖U‖ ^ 2)
      = (∑ i : Fin N, w i * ‖u i‖ ^ 2) - (∑ i : Fin N, 2 * w i * ⟪u i, U⟫_ℝ) +
          ∑ i : Fin N, w i * ‖U‖ ^ 2 := by
        simp only [mul_sub, Finset.sum_sub_distrib, W, hinner_eq]; rw [← Finset.sum_mul]; ring
    _ = _ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_sq_real]; ring

/-- Nonnegativity of the weighted velocity-dispersion term in `classicalEqTempNR`. -/
theorem sum_weighted_norm_sq_sub_nonneg {N : ℕ} [NeZero N] {ν m : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hν : ∀ i, 0 < ν i) (hm : ∀ i, 0 < m i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    0 ≤ ∑ i : Fin N, ν i * m i * classicalDensityNR (f i) *
      (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) := by
  rw [sum_weighted_norm_sq_sub_eq_norm_sub_sq hν hm hf_int hf_nn hf_ne]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hν i).le (hm i).le)
    (classicalDensityNR_pos (hf_int i) (hf_nn i) (hf_ne i)).le) (sq_nonneg _)

/-- Strict positivity of the classical mixture equilibrium temperature `classicalEqTempNR`. -/
theorem classicalEqTempNR_pos {N : ℕ} [NeZero N] {ν m : Fin N → ℝ} {f : Fin N → Mom → ℝ}
    (hν : ∀ i, 0 < ν i) (hm : ∀ i, 0 < m i) (hf_int : ∀ i, Integrable (f i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    0 < classicalEqTempNR ν m f := by
  have hn := fun i ↦ classicalDensityNR_pos (hf_int i) (hf_nn i) (hf_ne i)
  have hT := fun i ↦ classicalTempNR_pos (hm i) (hf_int i) (hf_sq i) (hf_nn i) (hf_ne i)
  have htemp : 0 < ∑ i : Fin N, ν i * (3 / 2 * classicalDensityNR (f i) *
      classicalTempNR (m i) (f i)) :=
    Finset.sum_pos (fun i _ ↦ by have := hν i; have := hn i; have := hT i; positivity)
      Finset.univ_nonempty
  rw [classicalEqTempNR_def, show (∑ i : Fin N, ν i * (1 / 2 * m i * classicalDensityNR (f i) *
      (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) +
        3 / 2 * classicalDensityNR (f i) * classicalTempNR (m i) (f i))) =
      1 / 2 * (∑ i : Fin N, ν i * m i * classicalDensityNR (f i) *
        (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2)) +
      ∑ i : Fin N, ν i * (3 / 2 * classicalDensityNR (f i) * classicalTempNR (m i) (f i)) by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num)
    (sum_weighted_norm_sq_sub_nonneg hν hm hf_int hf_nn hf_ne)) htemp)
    (mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ mul_pos (hν i) (hn i)) Finset.univ_nonempty))

/-- Kinetic energy expansion of `classicalEqTempNR`. -/
theorem classicalEqTempNR_eq {N : ℕ} {ν m : Fin N → ℝ} {f : Fin N → Mom → ℝ}
    (hf_int : ∀ i, Integrable (f i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    classicalEqTempNR ν m f =
      (∑ i : Fin N, ν i * m i * (1 / 2 * (∫ v : Mom, ‖v‖ ^ 2 * f i v) -
        1 / 2 * classicalDensityNR (f i) * ‖classicalEqVelNR ν m f‖ ^ 2)) /
        (3 / 2 * ∑ i : Fin N, ν i * classicalDensityNR (f i)) := by
  rw [classicalEqTempNR_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [three_halves_mul_classicalDensityNR_mul_classicalTempNR (hf_int i) (hf_sq i) (hf_nn i)
    (hf_ne i)]; ring

/-- Invariance of `classicalEqVelNR` under nonzero scaling of collision frequencies. -/
theorem classicalEqVelNR_const_mul {N : ℕ} {s : ℝ} (hs : s ≠ 0) (ν m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) :
    classicalEqVelNR (fun i ↦ s * ν i) m f = classicalEqVelNR ν m f := by
  simp only [classicalEqVelNR_def]
  rw [show (∑ i : Fin N, s * ν i * m i * classicalDensityNR (f i)) =
      s * ∑ i : Fin N, ν i * m i * classicalDensityNR (f i) by
      simp only [mul_assoc, ← Finset.mul_sum],
    show (∑ i : Fin N, (s * ν i * m i * classicalDensityNR (f i)) • classicalBulkVelNR (f i)) =
      s • ∑ i : Fin N, (ν i * m i * classicalDensityNR (f i)) • classicalBulkVelNR (f i) by
      simp only [mul_assoc, ← smul_smul, ← Finset.smul_sum],
    mul_inv, smul_smul]; congr 1; field_simp [hs]

/-- Invariance of `classicalEqTempNR` under nonzero scaling of collision frequencies. -/
theorem classicalEqTempNR_const_mul {N : ℕ} {s : ℝ} (hs : s ≠ 0) (ν m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) :
    classicalEqTempNR (fun i ↦ s * ν i) m f = classicalEqTempNR ν m f := by
  simp only [classicalEqTempNR_def, classicalEqVelNR_const_mul hs]
  have h1 : (∑ i : Fin N, s * ν i * (1 / 2 * m i * classicalDensityNR (f i) *
      (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) +
        3 / 2 * classicalDensityNR (f i) * classicalTempNR (m i) (f i))) =
      s * ∑ i : Fin N, ν i * (1 / 2 * m i * classicalDensityNR (f i) *
        (‖classicalBulkVelNR (f i)‖ ^ 2 - ‖classicalEqVelNR ν m f‖ ^ 2) +
          3 / 2 * classicalDensityNR (f i) * classicalTempNR (m i) (f i)) := by
    simp only [mul_assoc, ← Finset.mul_sum]
  rw [h1, show 3 / 2 * ∑ i : Fin N, s * ν i * classicalDensityNR (f i) =
      s * (3 / 2 * ∑ i : Fin N, ν i * classicalDensityNR (f i)) by
      simp only [mul_assoc, ← Finset.mul_sum]; ring,
    mul_div_mul_left _ _ hs]

/-- Invariance of `classicalMaxwellian` under nonzero scaling of collision frequencies. -/
theorem classicalMaxwellian_const_mul {N : ℕ} {s : ℝ} (hs : s ≠ 0) (ν m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) (i : Fin N) (v : Mom) :
    classicalMaxwellian (fun i ↦ s * ν i) m f i v = classicalMaxwellian ν m f i v := by
  simp only [classicalMaxwellian_def, classicalEqVelNR_const_mul hs,
    classicalEqTempNR_const_mul hs]

/-- Invariance of `classicalEqVelNR` for `ν_i = s / τ_i` versus `1 / τ_i`. -/
theorem classicalEqVelNR_div_eq {N : ℕ} {s : ℝ} (hs : s ≠ 0) (τ m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) :
    classicalEqVelNR (fun i ↦ s / τ i) m f = classicalEqVelNR (fun i ↦ 1 / τ i) m f := by
  simpa only [div_eq_mul_inv, one_mul] using classicalEqVelNR_const_mul hs (fun i ↦ (τ i)⁻¹) m f

/-- Invariance of `classicalEqTempNR` for `ν_i = s / τ_i` versus `1 / τ_i`. -/
theorem classicalEqTempNR_div_eq {N : ℕ} {s : ℝ} (hs : s ≠ 0) (τ m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) :
    classicalEqTempNR (fun i ↦ s / τ i) m f = classicalEqTempNR (fun i ↦ 1 / τ i) m f := by
  simpa only [div_eq_mul_inv, one_mul] using classicalEqTempNR_const_mul hs (fun i ↦ (τ i)⁻¹) m f

/-- Invariance of `classicalMaxwellian` for `ν_i = s / τ_i` versus `1 / τ_i`. -/
theorem classicalMaxwellian_div_eq {N : ℕ} {s : ℝ} (hs : s ≠ 0) (τ m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) (i : Fin N) (v : Mom) :
    classicalMaxwellian (fun i ↦ s / τ i) m f i v =
      classicalMaxwellian (fun i ↦ 1 / τ i) m f i v := by
  simpa only [div_eq_mul_inv, one_mul] using
    classicalMaxwellian_const_mul hs (fun i ↦ (τ i)⁻¹) m f i v

/-! ### Dimensionless Rescaling and Relativistic Attractor Transformation -/

/-- Dimensionless Lorentz factor `√(1 + ε² ‖v‖²)`. -/
def dimlessGamma (ε : ℝ) (v : Mom) : ℝ := Real.sqrt (1 + ε ^ 2 * ‖v‖ ^ 2)

/-- Unfolding identity for `dimlessGamma`. -/
theorem dimlessGamma_def (ε : ℝ) (v : Mom) :
    dimlessGamma ε v = Real.sqrt (1 + ε ^ 2 * ‖v‖ ^ 2) := rfl

/-- Strict positivity of `dimlessGamma ε v`. -/
theorem dimlessGamma_pos (ε : ℝ) (v : Mom) : 0 < dimlessGamma ε v :=
  Real.sqrt_pos.mpr (by positivity)

/-- Lower bound `1 ≤ dimlessGamma ε v`. -/
theorem dimlessGamma_ge_one (ε : ℝ) (v : Mom) : 1 ≤ dimlessGamma ε v :=
  Real.one_le_sqrt.mpr (by linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖v‖)])

/-- Square identity `(dimlessGamma ε v)² = 1 + ε² ‖v‖²`. -/
theorem dimlessGamma_sq (ε : ℝ) (v : Mom) : dimlessGamma ε v ^ 2 = 1 + ε ^ 2 * ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Continuity of `dimlessGamma ε`. -/
@[fun_prop] theorem continuous_dimlessGamma (ε : ℝ) : Continuous (dimlessGamma ε) := by
  unfold dimlessGamma; fun_prop

/-- Measurability of `dimlessGamma ε`. -/
@[fun_prop] theorem measurable_dimlessGamma (ε : ℝ) : Measurable (dimlessGamma ε) :=
  (continuous_dimlessGamma ε).measurable

/-- Rescaled relativistic momentum distribution `f_i(p) = (𝓝 / (ε c m)³) f̄_i((ε c m)⁻¹ p)`. -/
def rescaledDist (ε c N_typ m : ℝ) (fbar : Mom → ℝ) (p : Mom) : ℝ :=
  (N_typ / (ε * c * m) ^ 3) * fbar ((ε * c * m)⁻¹ • p)

/-- Unfolding identity for `rescaledDist`. -/
theorem rescaledDist_def (ε c N_typ m : ℝ) (fbar : Mom → ℝ) (p : Mom) :
    rescaledDist ε c N_typ m fbar p = (N_typ / (ε * c * m) ^ 3) * fbar ((ε * c * m)⁻¹ • p) := rfl

/-- Dimensionless relaxation-weighted momentum sum `∑ (m_i / τ_i) (∫ f̄_i, ε ∫ (f̄_i / γ) v)`. -/
def dimlessMomentumSum {N : ℕ} (ε : ℝ) (m τ : Fin N → ℝ) (fbar : Fin N → Mom → ℝ) : Vec4 :=
  ∑ i : Fin N, (m i / τ i) • (∫ v : Mom, fbar i v, ε • ∫ v : Mom, (fbar i v / dimlessGamma ε v) • v)

/-- Unfolding identity for `dimlessMomentumSum`. -/
theorem dimlessMomentumSum_def {N : ℕ} (ε : ℝ) (m τ : Fin N → ℝ) (fbar : Fin N → Mom → ℝ) :
    dimlessMomentumSum ε m τ fbar = ∑ i : Fin N,
      (m i / τ i) • (∫ v : Mom, fbar i v, ε • ∫ v : Mom, (fbar i v / dimlessGamma ε v) • v) := rfl

/-- Dimensionless equilibrium four-velocity `Ū^μ` normalized to `minkowskiInner Ū Ū = 1`. -/
def dimlessU {N : ℕ} (ε : ℝ) (m τ : Fin N → ℝ) (fbar : Fin N → Mom → ℝ) : Vec4 :=
  (Real.sqrt (minkowskiInner (dimlessMomentumSum ε m τ fbar)
    (dimlessMomentumSum ε m τ fbar)))⁻¹ • dimlessMomentumSum ε m τ fbar

/-- Unfolding identity for `dimlessU`. -/
theorem dimlessU_def {N : ℕ} (ε : ℝ) (m τ : Fin N → ℝ) (fbar : Fin N → Mom → ℝ) :
    dimlessU ε m τ fbar = (Real.sqrt (minkowskiInner (dimlessMomentumSum ε m τ fbar)
      (dimlessMomentumSum ε m τ fbar)))⁻¹ • dimlessMomentumSum ε m τ fbar := rfl

/-- Dimensionless equilibrium inverse temperature `β̃` of the rescaled distributions. -/
def dimlessBeta {N : ℕ} (ε c N_typ : ℝ) (m τ : Fin N → ℝ) (fbar : Fin N → Mom → ℝ) : ℝ :=
  equilibriumBeta c m τ (fun i ↦ rescaledDist ε c N_typ (m i) (fbar i))

/-- Unfolding identity for `dimlessBeta`. -/
theorem dimlessBeta_def {N : ℕ} (ε c N_typ : ℝ) (m τ : Fin N → ℝ) (fbar : Fin N → Mom → ℝ) :
    dimlessBeta ε c N_typ m τ fbar =
      equilibriumBeta c m τ (fun i ↦ rescaledDist ε c N_typ (m i) (fbar i)) := rfl

/-- Dimensionless Jüttner attractor `𝓙̄_i(f̄)(v)` in the rescaled velocity variable `v`. -/
def juttnerDimless {N : ℕ} (ε c N_typ : ℝ) (m τ : Fin N → ℝ) (fbar : Fin N → Mom → ℝ)
    (i : Fin N) (v : Mom) : ℝ :=
  ((∫ w : Mom, fbar i w / dimlessGamma ε w) / ∫ w : Mom,
      Real.exp (-(m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) * dimlessGamma ε w) /
        dimlessGamma ε w) * Real.exp (-(m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) *
    ((dimlessU ε m τ fbar).1 * dimlessGamma ε v - ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ))

/-- Unfolding identity for `juttnerDimless`. -/
theorem juttnerDimless_def {N : ℕ} (ε c N_typ : ℝ) (m τ : Fin N → ℝ)
    (fbar : Fin N → Mom → ℝ) (i : Fin N) (v : Mom) :
    juttnerDimless ε c N_typ m τ fbar i v =
      ((∫ w : Mom, fbar i w / dimlessGamma ε w) / ∫ w : Mom,
          Real.exp (-(m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) * dimlessGamma ε w) /
            dimlessGamma ε w) * Real.exp (-(m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) *
        ((dimlessU ε m τ fbar).1 * dimlessGamma ε v - ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ)) := rfl

/-- Energy scaling identity `energy c m ((ε c m) • v) = c * m * dimlessGamma ε v`. -/
theorem energy_smul_eq (ε : ℝ) {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (v : Mom) :
    energy c m ((ε * c * m) • v) = c * m * dimlessGamma ε v := by
  simp only [energy_def, dimlessGamma_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show c ^ 2 * m ^ 2 + ε ^ 2 * c ^ 2 * m ^ 2 * ‖v‖ ^ 2 =
      (c * m) ^ 2 * (1 + ε ^ 2 * ‖v‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hc hm)]

/-- Inverse energy scaling `energy c m p = c * m * dimlessGamma ε ((ε c m)⁻¹ • p)`. -/
theorem energy_eq_mul_dimlessGamma {ε c m : ℝ} (hε : ε ≠ 0) (hc : 0 < c) (hm : 0 < m) (p : Mom) :
    energy c m p = c * m * dimlessGamma ε ((ε * c * m)⁻¹ • p) := by
  calc energy c m p = energy c m ((ε * c * m) • ((ε * c * m)⁻¹ • p)) := by
        rw [smul_inv_smul₀ (mul_ne_zero (mul_ne_zero hε hc.ne') hm.ne')]
    _ = c * m * dimlessGamma ε ((ε * c * m)⁻¹ • p) := energy_smul_eq ε hc.le hm.le _

/-- Integrability transfer under momentum rescaling. -/
theorem integrable_rescaledDist {ε c N_typ m : ℝ} (hε : 0 < ε) (hc : 0 < c) (hm : 0 < m)
    {fbar : Mom → ℝ} (hf : Integrable fbar) : Integrable (rescaledDist ε c N_typ m fbar) :=
  ((integrable_comp_smul_iff volume fbar (inv_ne_zero (by positivity))).mpr hf).const_mul _

/-- Nonnegativity a.e. transfer under momentum rescaling. -/
theorem nonneg_ae_rescaledDist {ε c N_typ m : ℝ} (hε : 0 < ε) (hc : 0 < c) (hN : 0 < N_typ)
    (hm : 0 < m) {fbar : Mom → ℝ} (hf_nn : 0 ≤ᵐ[volume] fbar) :
    0 ≤ᵐ[volume] rescaledDist ε c N_typ m fbar :=
  ((Measure.quasiMeasurePreserving_smul (volume : Measure Mom)
    (inv_ne_zero (by positivity : ε * c * m ≠ 0))).ae hf_nn).mono
    fun _ hp ↦ mul_nonneg (div_nonneg hN.le (by positivity)) hp

/-- A.e.-nonzero transfer under momentum rescaling. -/
theorem not_ae_zero_rescaledDist {ε c N_typ m : ℝ} (hε : 0 < ε) (hc : 0 < c) (hN : 0 < N_typ)
    (hm : 0 < m) {fbar : Mom → ℝ} (hf_ne : ¬ (fbar =ᵐ[volume] 0)) :
    ¬ (rescaledDist ε c N_typ m fbar =ᵐ[volume] 0) := by
  intro hzero; have hμ : ε * c * m ≠ 0 := by positivity
  refine hf_ne ?_
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Mom) hμ).ae
    (hzero.mono fun _ hp ↦ (mul_eq_zero.mp hp).resolve_left (by positivity))] with v hv
  rwa [inv_smul_smul₀ hμ] at hv

/-- Zeroth-moment change of variables `∫ rescaledDist = N_typ * ∫ fbar`. -/
theorem integral_rescaledDist {ε c N_typ m : ℝ} (hε : 0 < ε) (hc : 0 < c) (hm : 0 < m)
    (fbar : Mom → ℝ) : ∫ p : Mom, rescaledDist ε c N_typ m fbar p = N_typ * ∫ v : Mom, fbar v := by
  simp only [rescaledDist_def, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Mom) fbar (by positivity),
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp [(by positivity : (ε * c * m) ^ 3 ≠ 0)]

/-- Invariant-measure change of variables for `rescaledDist`. -/
theorem integral_rescaledDist_div_energy {ε c N_typ m : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hm : 0 < m) (fbar : Mom → ℝ) :
    ∫ p : Mom, rescaledDist ε c N_typ m fbar p / energy c m p =
      (N_typ / (c * m)) * ∫ v : Mom, fbar v / dimlessGamma ε v := by
  rw [show (fun p : Mom ↦ rescaledDist ε c N_typ m fbar p / energy c m p) =
      fun p : Mom ↦ (N_typ / (ε * c * m) ^ 3 / (c * m)) *
        (fbar ((ε * c * m)⁻¹ • p) / dimlessGamma ε ((ε * c * m)⁻¹ • p)) from
      funext fun p ↦ by rw [rescaledDist_def, energy_eq_mul_dimlessGamma hε.ne' hc hm p]; ring,
    integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Mom)
      (fun v : Mom ↦ fbar v / dimlessGamma ε v) (by positivity),
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp [(by positivity : (ε * c * m) ^ 3 ≠ 0), (by positivity : c * m ≠ 0)]

/-- Spatial-flux change of variables for `rescaledDist`. -/
theorem integral_smul_rescaledDist_div_energy {ε c N_typ m : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hm : 0 < m) (fbar : Mom → ℝ) :
    ∫ p : Mom, (rescaledDist ε c N_typ m fbar p / energy c m p) • p =
      (N_typ * ε) • ∫ v : Mom, (fbar v / dimlessGamma ε v) • v := by
  have hμ0 : ε * c * m ≠ 0 := by positivity
  rw [show (fun p : Mom ↦ (rescaledDist ε c N_typ m fbar p / energy c m p) • p) =
      fun p : Mom ↦ (N_typ * ε / (ε * c * m) ^ 3) •
        ((fbar ((ε * c * m)⁻¹ • p) / dimlessGamma ε ((ε * c * m)⁻¹ • p)) •
          ((ε * c * m)⁻¹ • p)) by
      funext p; rw [rescaledDist_def, energy_eq_mul_dimlessGamma hε.ne' hc hm p]
      set v := (ε * c * m)⁻¹ • p
      have hLHS : ((N_typ / (ε * c * m) ^ 3 * fbar v) / (c * m * dimlessGamma ε v)) • p =
          ((N_typ / (ε * c * m) ^ 3 * fbar v) / (c * m * dimlessGamma ε v) *
            (ε * c * m)) • v := by rw [← smul_smul, smul_inv_smul₀ hμ0 p]
      rw [hLHS]; conv_rhs => rw [smul_smul]
      exact congr_arg (· • v) (by
        calc (N_typ / (ε * c * m) ^ 3 * fbar v) / (c * m * dimlessGamma ε v) * (ε * c * m)
            = ((N_typ * ε / (ε * c * m) ^ 3) * (fbar v / dimlessGamma ε v)) * (c * m) /
                (c * m) := by ring
          _ = _ := mul_div_cancel_right₀ _ (mul_ne_zero hc.ne' hm.ne')),
    integral_smul, Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Mom)
      (fun v : Mom ↦ (fbar v / dimlessGamma ε v) • v) (by positivity),
    finrank_euclideanSpace_fin, smul_smul]
  congr 1; field_simp [pow_ne_zero 3 hμ0]

/-- Particle four-flow of the rescaled distribution. -/
theorem particleFourFlow_rescaledDist {ε c N_typ m : ℝ} (hε : 0 < ε) (hc : 0 < c) (hm : 0 < m)
    (fbar : Mom → ℝ) :
    particleFourFlow c m (rescaledDist ε c N_typ m fbar) =
      (c * N_typ) • (∫ v : Mom, fbar v, ε • ∫ v : Mom, (fbar v / dimlessGamma ε v) • v) := by
  rw [particleFourFlow_def, integral_rescaledDist hε hc hm fbar,
    integral_smul_rescaledDist_div_energy hε hc hm fbar]
  refine Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul]; ring) ?_
  change c • ((N_typ * ε) • _) = (c * N_typ) • (ε • _)
  rw [smul_smul, smul_smul]; congr 1; ring

/-- Rescaling identity `equilibriumMomentumSum = (c * N_typ) • dimlessMomentumSum`. -/
theorem equilibriumMomentumSum_rescaledDist {N : ℕ} {ε c N_typ : ℝ} {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hε : 0 < ε) (hc : 0 < c) (hN : 0 < N_typ)
    (hm : ∀ i, 0 < m i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    equilibriumMomentumSum c m τ (fun i ↦ rescaledDist ε c N_typ (m i) (fbar i)) =
      (c * N_typ) • dimlessMomentumSum ε m τ fbar := by
  rw [equilibriumMomentumSum_eq_sum_particleFourFlow hc hm
      (fun i ↦ integrable_rescaledDist hε hc (hm i) (hf_int i))
      (fun i ↦ nonneg_ae_rescaledDist hε hc hN (hm i) (hf_nn i))
      (fun i ↦ not_ae_zero_rescaledDist hε hc hN (hm i) (hf_ne i)),
    dimlessMomentumSum_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [particleFourFlow_rescaledDist hε hc (hm i) (fbar i), smul_comm]

/-- Positivity of time component and Minkowski square of `dimlessMomentumSum`. -/
theorem dimlessMomentumSum_fst_pos_and_minkowskiInner_pos {N : ℕ} [NeZero N]
    {ε : ℝ} {m τ : Fin N → ℝ} {fbar : Fin N → Mom → ℝ} (hε : 0 < ε) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    0 < (dimlessMomentumSum ε m τ fbar).1 ∧
      0 < minkowskiInner (dimlessMomentumSum ε m τ fbar) (dimlessMomentumSum ε m τ fbar) := by
  have heq := equilibriumMomentumSum_rescaledDist (τ := τ) (N_typ := 1) (c := 1) hε one_pos
    one_pos hm hf_int hf_nn hf_ne
  rw [one_mul, one_smul] at heq; rw [← heq]
  exact equilibriumMomentumSum_fst_pos_and_minkowskiInner_pos one_pos hm hτ
    (fun i ↦ integrable_rescaledDist hε one_pos (hm i) (hf_int i))
    (fun i ↦ nonneg_ae_rescaledDist hε one_pos one_pos (hm i) (hf_nn i))
    (fun i ↦ not_ae_zero_rescaledDist hε one_pos one_pos (hm i) (hf_ne i))

/-- Explicit four-velocity rescaling identity `Ũ = c • Ū` (for all `ε > 0`). -/
theorem lemma_dimensionless_J_U {N : ℕ} [NeZero N] {ε c N_typ : ℝ} {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hε : 0 < ε) (hc : 0 < c) (hN : 0 < N_typ)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    equilibriumU c m τ (fun i ↦ rescaledDist ε c N_typ (m i) (fbar i)) =
      c • dimlessU ε m τ fbar := by
  let S := dimlessMomentumSum ε m τ fbar
  have hSS := (dimlessMomentumSum_fst_pos_and_minkowskiInner_pos hε hm hτ hf_int hf_nn hf_ne).2
  rw [equilibriumU_def, dimlessU_def,
    equilibriumMomentumSum_rescaledDist (τ := τ) hε hc hN hm hf_int hf_nn hf_ne,
    minkowskiInner_smul_left, minkowskiInner_smul_right,
    show c * N_typ * (c * N_typ * minkowskiInner S S) = (c * N_typ) ^ 2 * minkowskiInner S S by
      ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hc hN).le, smul_smul, smul_smul]
  dsimp only [S]; congr 1; field_simp [hc.ne', hN.ne', (Real.sqrt_pos.mpr hSS).ne']

/-- Strict positivity of `dimlessBeta ε c N_typ m τ fbar`. -/
theorem dimlessBeta_pos {N : ℕ} [NeZero N] {ε c N_typ : ℝ} {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hε : 0 < ε) (hc : 0 < c) (hN : 0 < N_typ)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    0 < dimlessBeta ε c N_typ m τ fbar := by
  rw [dimlessBeta_def]
  exact equilibriumBeta_pos hc hm hτ
    (fun i ↦ integrable_rescaledDist hε hc (hm i) (hf_int i))
    (fun i ↦ nonneg_ae_rescaledDist hε hc hN (hm i) (hf_nn i))
    (fun i ↦ not_ae_zero_rescaledDist hε hc hN (hm i) (hf_ne i))

/-- Dimensionless nonlinear equation for `dimlessBeta` with `N_typ` and `c * m_i` cancelled. -/
theorem dimlessBeta_spec {N : ℕ} [NeZero N] {ε c N_typ : ℝ} {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hε : 0 < ε) (hc : 0 < c) (hN : 0 < N_typ)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    ∑ i : Fin N, (m i / τ i) *
        (Real.besselK 2 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) /
          Real.besselK 1 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)) *
        (∫ v : Mom, fbar i v / dimlessGamma ε v) =
      Real.sqrt
        (minkowskiInner (dimlessMomentumSum ε m τ fbar) (dimlessMomentumSum ε m τ fbar)) := by
  let β := dimlessBeta ε c N_typ m τ fbar
  have hβ := dimlessBeta_pos hε hc hN hm hτ hf_int hf_nn hf_ne
  have hspec := equilibriumBeta_spec hc hm hτ
    (fun i ↦ integrable_rescaledDist hε hc (hm i) (hf_int i))
    (fun i ↦ nonneg_ae_rescaledDist hε hc hN (hm i) (hf_nn i))
    (fun i ↦ not_ae_zero_rescaledDist hε hc hN (hm i) (hf_ne i))
  rw [equilibriumBetaLHS_def, equilibriumBetaRHS_def, ← dimlessBeta_def,
    show (∑ i : Fin N, (m i / τ i) * juttnerRatio c (m i) β *
        ∫ p : Mom, rescaledDist ε c N_typ (m i) (fbar i) p / energy c (m i) p) =
      N_typ * ∑ i : Fin N, (m i / τ i) *
        (Real.besselK 2 (m i * c ^ 2 * β) / Real.besselK 1 (m i * c ^ 2 * β)) *
        (∫ v : Mom, fbar i v / dimlessGamma ε v) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [juttnerRatio_eq_besselK hc (hm i) hβ, integral_rescaledDist_div_energy hε hc (hm i)]
        dsimp only [β]; field_simp [hc.ne', (hm i).ne'],
    equilibriumMomentumSum_rescaledDist hε hc hN hm hf_int hf_nn hf_ne,
    minkowskiInner_smul_left, minkowskiInner_smul_right,
    show c * N_typ * (c * N_typ * minkowskiInner (dimlessMomentumSum ε m τ fbar)
        (dimlessMomentumSum ε m τ fbar)) =
      (c * N_typ) ^ 2 * minkowskiInner (dimlessMomentumSum ε m τ fbar)
        (dimlessMomentumSum ε m τ fbar) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hc hN).le] at hspec
  exact mul_left_cancel₀ hN.ne' (by
    rwa [show c⁻¹ * (c * N_typ * Real.sqrt (minkowskiInner (dimlessMomentumSum ε m τ fbar)
        (dimlessMomentumSum ε m τ fbar))) = N_typ * Real.sqrt (minkowskiInner
        (dimlessMomentumSum ε m τ fbar) (dimlessMomentumSum ε m τ fbar)) by field_simp [hc.ne']]
      at hspec)

/-- Exact change-of-variables and Macdonald Bessel representation for the dimensionless Jüttner
denominator `∫ exp (-(m c² β) γ) / γ dv`. -/
theorem integral_exp_neg_mul_dimlessGamma_div {ε c m β : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hm : 0 < m) (hβ : 0 < β) :
    ∫ w : Mom, Real.exp (-(m * c ^ 2 * β) * dimlessGamma ε w) / dimlessGamma ε w =
      ((c * m) / (ε * c * m) ^ 3) * juttnerMtilde c m β ∧
      ∫ w : Mom, Real.exp (-(m * c ^ 2 * β) * dimlessGamma ε w) / dimlessGamma ε w =
        (4 * Real.pi / (ε ^ 3 * (m * c ^ 2 * β))) * Real.besselK 1 (m * c ^ 2 * β) := by
  have hM : ∫ w : Mom, Real.exp (-(m * c ^ 2 * β) * dimlessGamma ε w) / dimlessGamma ε w =
      ((c * m) / (ε * c * m) ^ 3) * juttnerMtilde c m β := by
    rw [show (fun w : Mom ↦ Real.exp (-(m * c ^ 2 * β) * dimlessGamma ε w) / dimlessGamma ε w) =
        fun w : Mom ↦ (c * m) *
          (Real.exp (-c * β * energy c m ((ε * c * m) • w)) / energy c m ((ε * c * m) • w)) by
        funext w; rw [energy_smul_eq ε hc.le hm.le w,
          show -(m * c ^ 2 * β) * dimlessGamma ε w = -c * β * (c * m * dimlessGamma ε w) by ring]
        field_simp [(mul_pos hc hm).ne'],
      integral_const_mul, Measure.integral_comp_smul_of_nonneg (volume : Measure Mom)
        (fun p : Mom ↦ Real.exp (-c * β * energy c m p) / energy c m p) (ε * c * m)
        (hR := by positivity),
      finrank_euclideanSpace_fin, smul_eq_mul, ← juttnerMtilde_def]; ring
  exact ⟨hM, by
    rw [hM, juttnerMtilde_eq_besselK hc hm hβ]; field_simp [hε.ne', hc.ne', hm.ne', hβ.ne']⟩

/-- Positivity of the dimensionless Jüttner denominator `∫ exp (-(m c² β) γ) / γ dv`. -/
theorem integral_exp_neg_mul_dimlessGamma_div_pos {ε c m β : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hm : 0 < m) (hβ : 0 < β) :
    0 < ∫ w : Mom, Real.exp (-(m * c ^ 2 * β) * dimlessGamma ε w) / dimlessGamma ε w := by
  rw [(integral_exp_neg_mul_dimlessGamma_div hε hc hm hβ).2]
  exact mul_pos (div_pos (by positivity) (by positivity)) (Real.besselK_pos 1 (by positivity))

/-- Dimensionless Jüttner representation lemma (`𝓙_i(f) = (𝓝 / μ_i³) 𝓙̄_i(f̄)`). -/
theorem lemma_dimensionless_J {N : ℕ} [NeZero N] {ε c N_typ : ℝ} {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hε : 0 < ε) (hc : 0 < c) (hN : 0 < N_typ)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0))
    (i : Fin N) (v : Mom) :
    equilibriumJuttner c m τ (fun j ↦ rescaledDist ε c N_typ (m j) (fbar j)) i
        ((ε * c * m i) • v) =
      (N_typ / (ε * c * m i) ^ 3) * juttnerDimless ε c N_typ m τ fbar i v := by
  let β := dimlessBeta ε c N_typ m τ fbar
  have hβ := dimlessBeta_pos hε hc hN hm hτ hf_int hf_nn hf_ne
  rw [equilibriumJuttner_def, juttnerCanonical_def, ← dimlessBeta_def,
    lemma_dimensionless_J_U hε hc hN hm hτ hf_int hf_nn hf_ne,
    integral_rescaledDist_div_energy (N_typ := N_typ) hε hc (hm i) (fbar i),
    show minkowskiInner (c • dimlessU ε m τ fbar) (fourMomentum c (m i) ((ε * c * m i) • v)) =
      (m i * c ^ 2) * ((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
        ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ) by
      rw [minkowskiInner_smul_left, minkowskiInner_def, fourMomentum_fst, fourMomentum_snd,
        energy_smul_eq ε hc.le (hm i).le v, real_inner_smul_right]; ring,
    juttnerDimless_def,
    show juttnerMtilde c (m i) (dimlessBeta ε c N_typ m τ fbar) =
      ((ε * c * m i) ^ 3 / (c * m i)) *
        ∫ w : Mom, Real.exp (-(m i * c ^ 2 * β) * dimlessGamma ε w) / dimlessGamma ε w by
      dsimp only [β]; rw [(integral_exp_neg_mul_dimlessGamma_div hε hc (hm i) hβ).1]
      field_simp [hε.ne', hc.ne', (hm i).ne'],
    show -dimlessBeta ε c N_typ m τ fbar * ((m i * c ^ 2) *
        ((dimlessU ε m τ fbar).1 * dimlessGamma ε v - ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ)) =
      -(m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) *
        ((dimlessU ε m τ fbar).1 * dimlessGamma ε v - ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ) by ring]
  dsimp only [β]
  field_simp [hε.ne', hc.ne', (hm i).ne',
    (integral_exp_neg_mul_dimlessGamma_div_pos hε hc (hm i) hβ).ne']

/-- Equivalence between the relativistic Marle BGK equation and its dimensionless form. -/
theorem marle_pde_rescaled_iff {N : ℕ} [NeZero N] {ε c N_typ s L : ℝ}
    {m τ ν : Fin N → ℝ} {fbar : Fin N → ℝ → Mom → Mom → ℝ}
    (hc : 0 < c) (hN : 0 < N_typ) (hs : 0 < s) (hL : 0 < L)
    (hε : ε = L / (c * s)) (hm : ∀ j, 0 < m j) (hτ : ∀ j, 0 < τ j)
    (hν : ∀ j, ν j = s / τ j) (i : Fin N) (t : ℝ) (x p : Mom)
    (hf_int : ∀ j, Integrable (fbar j (s⁻¹ * t) (L⁻¹ • x)))
    (hf_nn : ∀ j, 0 ≤ᵐ[volume] fbar j (s⁻¹ * t) (L⁻¹ • x))
    (hf_ne : ∀ j, ¬ (fbar j (s⁻¹ * t) (L⁻¹ • x) =ᵐ[volume] 0))
    (ht_diff : DifferentiableAt ℝ
      (fun t' : ℝ ↦ fbar i t' (L⁻¹ • x) ((ε * c * m i)⁻¹ • p)) (s⁻¹ * t))
    (hx_diff : DifferentiableAt ℝ
      (fun x' : Mom ↦ fbar i (s⁻¹ * t) x' ((ε * c * m i)⁻¹ • p)) (L⁻¹ • x)) :
    let f : Fin N → ℝ → Mom → Mom → ℝ := fun j t' x' q ↦
      rescaledDist ε c N_typ (m j) (fbar j (s⁻¹ * t') (L⁻¹ • x')) q
    let tbar : ℝ := s⁻¹ * t; let xbar : Mom := L⁻¹ • x; let v : Mom := (ε * c * m i)⁻¹ • p
    (deriv (fun t' : ℝ ↦ f i t' x p) t +
        fderiv ℝ (fun x' : Mom ↦ f i t x' p) x ((c / energy c (m i) p) • p) =
      marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ (fun j ↦ f j t x) i) (f i t x) p) ↔
    (deriv (fun t' : ℝ ↦ fbar i t' xbar v) tbar +
        fderiv ℝ (fun x' : Mom ↦ fbar i tbar x' v) xbar ((1 / dimlessGamma ε v) • v) =
      (ν i / dimlessGamma ε v) *
        (juttnerDimless ε c N_typ m τ (fun j ↦ fbar j tbar xbar) i v - fbar i tbar xbar v)) := by
  intro f tbar xbar v
  have hε_pos : 0 < ε := by rw [hε]; positivity
  let a := N_typ / (ε * c * m i) ^ 3
  have hp_eq : (ε * c * m i) • v = p :=
    smul_inv_smul₀ (mul_ne_zero (mul_ne_zero hε_pos.ne' hc.ne') (hm i).ne') p
  have hE_eq : energy c (m i) p = c * m i * dimlessGamma ε v := by
    rw [← hp_eq]; exact energy_smul_eq ε hc.le (hm i).le v
  have ht_deriv : deriv (fun t' : ℝ ↦ f i t' x p) t =
      (a * s⁻¹) * deriv (fun t' : ℝ ↦ fbar i t' xbar v) tbar := by
    have hcomp : HasDerivAt (fun t' : ℝ ↦ f i t' x p)
        (a * (deriv (fun t' : ℝ ↦ fbar i t' xbar v) tbar * s⁻¹)) t :=
      (ht_diff.hasDerivAt.comp t
        (by simpa using (hasDerivAt_id' t).const_mul s⁻¹)).const_mul a
    rw [hcomp.deriv]; ring
  have hx_deriv : fderiv ℝ (fun x' : Mom ↦ f i t x' p) x ((c / energy c (m i) p) • p) =
      (a * s⁻¹) * fderiv ℝ (fun x' : Mom ↦ fbar i tbar x' v) xbar ((1 / dimlessGamma ε v) • v) := by
    let S : Mom →L[ℝ] Mom := L⁻¹ • ContinuousLinearMap.id ℝ Mom
    have hcomp : HasFDerivAt (fun x' : Mom ↦ f i t x' p)
        (a • ((fderiv ℝ (fun x' : Mom ↦ fbar i tbar x' v) xbar).comp S)) x :=
      (hx_diff.hasFDerivAt.comp x S.hasFDerivAt).const_mul a
    rw [hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, S]
    rw [show L⁻¹ • ((c / energy c (m i) p) • p) = s⁻¹ • ((1 / dimlessGamma ε v) • v) by
      rw [show L⁻¹ • ((c / energy c (m i) p) • p) =
          (L⁻¹ * (c / (c * m i * dimlessGamma ε v) * (ε * c * m i))) • v by
          rw [hE_eq, ← hp_eq, smul_smul, smul_smul]; congr 1; ring,
        smul_smul _ _ v]; congr 1; rw [hε]
      field_simp [hc.ne', (hm i).ne', hs.ne', hL.ne', (dimlessGamma_pos ε v).ne'],
      map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hrhs_eq : marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ (fun j ↦ f j t x) i) (f i t x) p =
      (a * s⁻¹) * ((ν i / dimlessGamma ε v) *
        (juttnerDimless ε c N_typ m τ (fun j ↦ fbar j tbar xbar) i v - fbar i tbar xbar v)) := by
    have hJ := lemma_dimensionless_J hε_pos hc hN hm hτ hf_int hf_nn hf_ne i v
    rw [hp_eq] at hJ; rw [marleRelaxationOp_def]
    change (c * m i / (τ i * energy c (m i) p)) * (equilibriumJuttner c m τ
      (fun j ↦ rescaledDist ε c N_typ (m j) (fbar j tbar xbar)) i p - a * fbar i tbar xbar v) = _
    rw [hJ, hE_eq, hν i]
    set J_v := juttnerDimless ε c N_typ m τ (fun j ↦ fbar j tbar xbar) i v
    change (c * m i / (τ i * (c * m i * dimlessGamma ε v))) * (a * J_v - a * _) = (a * s⁻¹) * _
    field_simp [hc.ne', (hm i).ne', (hτ i).ne', hs.ne', (dimlessGamma_pos ε v).ne']
  rw [ht_deriv, hx_deriv, hrhs_eq, ← mul_add]
  exact mul_left_cancel_iff_of_pos (mul_pos (div_pos hN (pow_pos (mul_pos (mul_pos hε_pos hc)
    (hm i)) 3)) (inv_pos.mpr hs))

/-! ### Small-`ε` Bound on `dimlessBeta` via Macdonald Bessel Asymptotics -/

/-- Exact elementary bound `0 ≤ 1 - (dimlessGamma ε v)⁻¹ ≤ ε² ‖v‖² / 2`. -/
theorem dimlessGamma_sub_one_bound (ε : ℝ) (v : Mom) :
    0 ≤ 1 - (dimlessGamma ε v)⁻¹ ∧ 1 - (dimlessGamma ε v)⁻¹ ≤ ε ^ 2 * ‖v‖ ^ 2 / 2 := by
  let γ := dimlessGamma ε v
  have hγ0 : 0 < γ := dimlessGamma_pos ε v; have hγ1 : 1 ≤ γ := dimlessGamma_ge_one ε v
  rw [show 1 - γ⁻¹ = ε ^ 2 * ‖v‖ ^ 2 / (γ * (γ + 1)) by
    rw [← show γ ^ 2 - 1 = ε ^ 2 * ‖v‖ ^ 2 by linarith [dimlessGamma_sq ε v], inv_eq_one_div]
    field_simp [hγ0.ne', (by linarith : γ + 1 ≠ 0)]; ring]
  exact ⟨div_nonneg (by positivity) (by positivity),
    div_le_div_of_nonneg_left (by positivity) zero_lt_two (by nlinarith)⟩

/-- Two-term asymptotic expansion for the Macdonald Bessel ratio `K_2(x) / K_1(x)` for large `x`. -/
theorem exists_besselK_two_div_one_sub_two_term_le :
    ∃ X ≥ 1, ∃ C > 0, ∀ x : ℝ, X ≤ x →
      |Real.besselK 2 x / Real.besselK 1 x - (1 + 3 / (2 * x))| ≤ C / x ^ 2 := by
  obtain ⟨C₂, _, hbd₂⟩ := Real.exists_abs_besselK_sub_two_term_le 2
  obtain ⟨C₁, hC₁, hbd₁⟩ := Real.exists_abs_besselK_sub_two_term_le 1
  let D₂ := C₂ * Real.sqrt (2 / Real.pi); let D₁ := C₁ * Real.sqrt (2 / Real.pi)
  have hD₁ : 0 < D₁ := mul_pos hC₁ (Real.sqrt_pos.mpr (by positivity))
  refine ⟨max 1 (2 * D₁), le_max_left 1 _, 2 * (D₂ + 5 / 2 * D₁ + 9 / 16), by positivity, ?_⟩
  intro x hxX
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans hxX
  have hxD : 2 * D₁ ≤ x := (le_max_right 1 _).trans hxX
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let S := Real.sqrt (2 * x / Real.pi) * Real.exp x
  let T := Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)
  have hS_pos : 0 < S := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  have hST : S * T = 1 := by
    rw [show S * T = Real.sqrt (2 * x / Real.pi * (Real.pi / (2 * x))) *
        (Real.exp x * Real.exp (-x)) by dsimp [S, T]; rw [Real.sqrt_mul (by positivity)]; ring,
      show 2 * x / Real.pi * (Real.pi / (2 * x)) = 1 by field_simp [Real.pi_ne_zero, hx.ne'],
      Real.sqrt_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hscale : ∀ {ν c a : ℝ}, (4 * ν ^ 2 - 1) / (8 * x) = a →
      |Real.besselK ν x - T * (1 + (4 * ν ^ 2 - 1) / (8 * x))| ≤
        c * x ^ (-(5 : ℝ) / 2) * Real.exp (-x) →
      |S * Real.besselK ν x - (1 + a)| ≤ c * Real.sqrt (2 / Real.pi) / x ^ 2 := by
    intro ν c a ha hbd
    have hS_pow : S * (x ^ (-(5 : ℝ) / 2) * Real.exp (-x)) = Real.sqrt (2 / Real.pi) / x ^ 2 := by
      rw [show S * (x ^ (-(5 : ℝ) / 2) * Real.exp (-x)) =
          Real.sqrt (2 / Real.pi * x) * x ^ (-(5 : ℝ) / 2) * (Real.exp x * Real.exp (-x)) by
          dsimp [S]; ring_nf,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow x, mul_assoc (Real.sqrt (2 / Real.pi)),
        ← Real.rpow_add hx, show (1 / 2 : ℝ) + -(5 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, ← div_eq_mul_inv, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    have h := mul_le_mul_of_nonneg_left hbd hS_pos.le
    rwa [← abs_of_pos hS_pos, ← abs_mul, abs_of_pos hS_pos,
      show S * (Real.besselK ν x - T * (1 + (4 * ν ^ 2 - 1) / (8 * x))) =
        S * Real.besselK ν x - (1 + a) by rw [ha]; linear_combination -hST * (1 + a),
      show S * (c * x ^ (-(5 : ℝ) / 2) * Real.exp (-x)) = c * Real.sqrt (2 / Real.pi) / x ^ 2 by
        calc _ = c * (S * (x ^ (-(5 : ℝ) / 2) * Real.exp (-x))) := by ring
          _ = _ := by rw [hS_pow]; ring] at h
  have hB₂_bd := hscale (by ring : (4 * (2 : ℝ) ^ 2 - 1) / (8 * x) = 15 / (8 * x)) (hbd₂ x hx1)
  have hB₁_bd := hscale (by ring : (4 * (1 : ℝ) ^ 2 - 1) / (8 * x) = 3 / (8 * x)) (hbd₁ x hx1)
  let B₂ := S * Real.besselK 2 x; let B₁ := S * Real.besselK 1 x
  have hB₁_ge : 1 / 2 ≤ B₁ := by
    have : D₁ / x ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (sq_pos_of_pos hx)]; nlinarith
    have hlo := (abs_le.mp hB₁_bd).1; have : 0 ≤ 3 / (8 * x) := by positivity
    change -(D₁ / x ^ 2) ≤ B₁ - (1 + 3 / (8 * x)) at hlo; linarith
  have hmul : |(1 + 3 / (2 * x)) * (B₁ - (1 + 3 / (8 * x)))| ≤ 5 / 2 * (D₁ / x ^ 2) := by
    have : |1 + 3 / (2 * x)| ≤ 5 / 2 := by
      have : 3 / (2 * x) ≤ 3 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      rw [abs_of_pos (by positivity)]; linarith
    rw [abs_mul]; exact mul_le_mul this hB₁_bd (abs_nonneg _) (by norm_num)
  have hnum_bd : |(B₂ - (1 + 15 / (8 * x))) - (1 + 3 / (2 * x)) * (B₁ - (1 + 3 / (8 * x))) -
      9 / (16 * x ^ 2)| ≤ (D₂ + 5 / 2 * D₁ + 9 / 16) / x ^ 2 := by
    have h9 : |9 / (16 * x ^ 2)| = (9 / 16) / x ^ 2 := by rw [abs_of_pos (by positivity)]; ring
    change |B₂ - (1 + 15 / (8 * x))| ≤ D₂ / x ^ 2 at hB₂_bd
    linarith [abs_sub ((B₂ - (1 + 15 / (8 * x))) - (1 + 3 / (2 * x)) * (B₁ - (1 + 3 / (8 * x))))
      (9 / (16 * x ^ 2)), abs_sub (B₂ - (1 + 15 / (8 * x)))
      ((1 + 3 / (2 * x)) * (B₁ - (1 + 3 / (8 * x)))), hmul, h9, hB₂_bd,
      show (D₂ + 5 / 2 * D₁ + 9 / 16) / x ^ 2 =
        D₂ / x ^ 2 + 5 / 2 * (D₁ / x ^ 2) + (9 / 16) / x ^ 2 by ring]
  rw [show Real.besselK 2 x / Real.besselK 1 x - (1 + 3 / (2 * x)) =
      ((B₂ - (1 + 15 / (8 * x))) - (1 + 3 / (2 * x)) * (B₁ - (1 + 3 / (8 * x))) -
        9 / (16 * x ^ 2)) / B₁ by
      dsimp [B₂, B₁]; field_simp [hS_pos.ne', (Real.besselK_pos 1 hx).ne', hx.ne']; ring,
    abs_div, abs_of_pos (by linarith : 0 < B₁), div_le_iff₀ (by linarith : 0 < B₁)]
  exact hnum_bd.trans (by
    calc (D₂ + 5 / 2 * D₁ + 9 / 16) / x ^ 2
        = 2 * (D₂ + 5 / 2 * D₁ + 9 / 16) / x ^ 2 * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB₁_ge (by positivity))

private lemma one_lt_besselK_two_div_one {x : ℝ} (hx : 0 < x) :
    1 < Real.besselK 2 x / Real.besselK 1 x := by
  have h := mul_lt_juttnerRatio one_pos one_pos hx
  rw [juttnerRatio_eq_besselK one_pos one_pos hx] at h; simpa using h

private lemma integrable_div_dimlessGamma {ε : ℝ} {f : Mom → ℝ} (hf : Integrable f) :
    Integrable (fun v : Mom ↦ f v / dimlessGamma ε v) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul
      (continuousOn_inv₀.comp_continuous (continuous_dimlessGamma ε)
        fun v ↦ (dimlessGamma_pos ε v).ne').aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
  rw [show ‖f v / dimlessGamma ε v‖ = ‖f v‖ / dimlessGamma ε v by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (dimlessGamma_pos ε v)]]
  exact div_le_self (norm_nonneg _) (dimlessGamma_ge_one ε v)

private lemma integral_div_dimlessGamma_pos {ε : ℝ} {f : Mom → ℝ} (hf_int : Integrable f)
    (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    0 < ∫ v : Mom, f v / dimlessGamma ε v := by
  refine integral_pos_of_nonneg_ae_ne_zero (integrable_div_dimlessGamma hf_int)
      (hf_nn.mono fun v hv ↦ div_nonneg hv (dimlessGamma_pos ε v).le) fun hzero ↦ hf_ne ?_
  filter_upwards [hzero] with v hv
  exact (div_eq_zero_iff.mp hv).resolve_right (dimlessGamma_pos ε v).ne'

private lemma integral_sub_integral_div_dimlessGamma_bound {ε : ℝ} {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_sq : Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f v))
    (hf_nn : 0 ≤ᵐ[volume] f) :
    0 ≤ (∫ v : Mom, f v) - (∫ v : Mom, f v / dimlessGamma ε v) ∧
      (∫ v : Mom, f v) - (∫ v : Mom, f v / dimlessGamma ε v) ≤
        (ε ^ 2 / 2) * ∫ v : Mom, ‖v‖ ^ 2 * f v := by
  have hf_div := integrable_div_dimlessGamma (ε := ε) hf_int
  rw [← integral_sub hf_int hf_div, show (fun v : Mom ↦ f v - f v / dimlessGamma ε v) =
      fun v : Mom ↦ (1 - (dimlessGamma ε v)⁻¹) * f v from funext fun _ ↦ by ring]
  refine ⟨integral_nonneg_of_ae (hf_nn.mono fun v hv ↦
      mul_nonneg (dimlessGamma_sub_one_bound ε v).1 hv), ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae ((hf_int.sub hf_div).congr (Eventually.of_forall fun v ↦ by
      simp only [Pi.sub_apply]; ring)) (hf_sq.const_mul _) (hf_nn.mono fun v hv ↦ by
    calc (1 - (dimlessGamma ε v)⁻¹) * f v
        ≤ (ε ^ 2 * ‖v‖ ^ 2 / 2) * f v :=
          mul_le_mul_of_nonneg_right (dimlessGamma_sub_one_bound ε v).2 hv
      _ = (ε ^ 2 / 2) * (‖v‖ ^ 2 * f v) := by ring)

private lemma dimlessMomentumSum_fst_eq {N : ℕ} (ε : ℝ) (m τ : Fin N → ℝ)
    (fbar : Fin N → Mom → ℝ) :
    (dimlessMomentumSum ε m τ fbar).1 = ∑ i : Fin N, (m i / τ i) * ∫ v : Mom, fbar i v := by
  simp [dimlessMomentumSum_def, Prod.fst_sum]

private lemma dimlessMomentumSum_snd_eq {N : ℕ} (ε : ℝ) (m τ : Fin N → ℝ)
    (fbar : Fin N → Mom → ℝ) :
    (dimlessMomentumSum ε m τ fbar).2 =
      ε • ∑ i : Fin N, (m i / τ i) • ∫ v : Mom, (fbar i v / dimlessGamma ε v) • v := by
  rw [dimlessMomentumSum_def, Prod.snd_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change (m i / τ i) • (ε • _) = ε • ((m i / τ i) • _); rw [smul_comm]

private lemma dimlessMomentumSum_rhs_le_fst {N : ℕ} {ε : ℝ} {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) :
    Real.sqrt (minkowskiInner (dimlessMomentumSum ε m τ fbar) (dimlessMomentumSum ε m τ fbar)) ≤
      ∑ i : Fin N, (m i / τ i) * ∫ v : Mom, fbar i v := by
  refine (Real.sqrt_le_left (Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_pos (hm i) (hτ i)).le
    (integral_nonneg_of_ae (hf_nn i)))).mpr ?_
  rw [minkowskiInner_def, real_inner_self_eq_norm_sq, ← sq, dimlessMomentumSum_fst_eq]
  linarith [sq_nonneg ‖(dimlessMomentumSum ε m τ fbar).2‖]

private lemma exists_besselK_ratio_sub_one_le {N : ℕ} [NeZero N] {c N_typ : ℝ}
    {m τ : Fin N → ℝ} {fbar : Fin N → Mom → ℝ} (hc : 0 < c) (hN : 0 < N_typ)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) (i : Fin N) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.besselK 2 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) /
          Real.besselK 1 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) - 1 ≤ C * ε ^ 2 := by
  let n_i := ∫ v : Mom, fbar i v; let S₂_i := ∫ v : Mom, ‖v‖ ^ 2 * fbar i v
  let K := 1 / 2 * ∑ j : Fin N, (m j / τ j) * ∫ v : Mom, ‖v‖ ^ 2 * fbar j v
  let denom := (m i / τ i) * (n_i / 2); let C := (K + 1) / denom
  have hn_i : 0 < n_i := integral_pos_of_nonneg_ae_ne_zero (hf_int i) (hf_nn i) (hf_ne i)
  have hdenom : 0 < denom := mul_pos (div_pos (hm i) (hτ i)) (half_pos hn_i)
  have hS₂_nn : 0 ≤ S₂_i :=
    integral_nonneg_of_ae ((hf_nn i).mono fun _ hv ↦ mul_nonneg (sq_nonneg _) hv)
  have hK_nn : 0 ≤ K := mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (div_pos (hm j) (hτ j)).le
    (integral_nonneg_of_ae ((hf_nn j).mono fun _ hv ↦ mul_nonneg (sq_nonneg _) hv)))
  refine ⟨C, div_pos (by linarith) hdenom, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr (div_pos hn_i (by linarith : 0 < S₂_i + 1)))]
    with ε ⟨hε, hε_lt⟩
  let β := dimlessBeta ε c N_typ m τ fbar
  have hβ := dimlessBeta_pos hε hc hN hm hτ hf_int hf_nn hf_ne
  have hbound : ∑ j : Fin N, (m j / τ j) *
      ((∫ v : Mom, fbar j v) - ∫ v : Mom, fbar j v / dimlessGamma ε v) ≤ K * ε ^ 2 := by
    refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (integral_sub_integral_div_dimlessGamma_bound (hf_int j) (hf_sq j) (hf_nn j)).2
      (div_pos (hm j) (hτ j)).le).trans_eq ?_
    dsimp [K]; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_le : ∑ j : Fin N, (m j / τ j) *
      (Real.besselK 2 (m j * c ^ 2 * β) / Real.besselK 1 (m j * c ^ 2 * β) - 1) *
      (∫ v : Mom, fbar j v / dimlessGamma ε v) ≤ K * ε ^ 2 := by
    have h1 := dimlessBeta_spec hε hc hN hm hτ hf_int hf_nn hf_ne
    have h2 := dimlessMomentumSum_rhs_le_fst (ε := ε) hm hτ hf_nn
    simp only [mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib] at hbound ⊢
    linarith [h1, h2, hbound]
  have hsingle := (Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg
    (div_pos (hm j) (hτ j)).le (sub_nonneg.mpr (one_lt_besselK_two_div_one
      (mul_pos (mul_pos (hm j) (sq_pos_of_pos hc)) hβ)).le))
    (integral_div_dimlessGamma_pos (ε := ε) (hf_int j) (hf_nn j) (hf_ne j)).le)
    (Finset.mem_univ i)).trans hsum_le
  have hI_ge : n_i / 2 ≤ ∫ v : Mom, fbar i v / dimlessGamma ε v := by
    have hbd :=
      (integral_sub_integral_div_dimlessGamma_bound (ε := ε) (hf_int i) (hf_sq i) (hf_nn i)).2
    have hε_sq : ε ^ 2 ≤ n_i / (S₂_i + 1) :=
      (pow_le_pow_left₀ hε.le hε_lt.le 2).trans_eq (Real.sq_sqrt (div_nonneg hn_i.le (by linarith)))
    have : (ε ^ 2 / 2) * S₂_i ≤ n_i / 2 := calc
      _ ≤ ((n_i / (S₂_i + 1)) / 2) * (S₂_i + 1) := by gcongr; linarith
      _ = n_i / 2 := by field_simp [(by linarith : S₂_i + 1 ≠ 0)]
    change n_i - ∫ v : Mom, fbar i v / dimlessGamma ε v ≤ (ε ^ 2 / 2) * S₂_i at hbd; linarith
  have hrat_nn := sub_nonneg.mpr (one_lt_besselK_two_div_one
    (mul_pos (mul_pos (hm i) (sq_pos_of_pos hc)) hβ)).le
  refine (mul_le_mul_iff_right₀ hdenom).mp <| le_trans (by
    rw [show denom * (Real.besselK 2 (m i * c ^ 2 * β) / Real.besselK 1 (m i * c ^ 2 * β) - 1) =
        (m i / τ i) * (Real.besselK 2 (m i * c ^ 2 * β) / Real.besselK 1 (m i * c ^ 2 * β) - 1) *
          (n_i / 2) by dsimp [denom]; ring]
    exact mul_le_mul_of_nonneg_left hI_ge (mul_nonneg (div_pos (hm i) (hτ i)).le hrat_nn))
    (hsingle.trans <| by
      rw [show denom * (C * ε ^ 2) = (K + 1) * ε ^ 2 by dsimp [C]; field_simp [hdenom.ne']]
      nlinarith [sq_nonneg ε])

/-- Step I: `dimlessBeta ε c N_typ m τ fbar → +∞` as `ε → 0⁺`. -/
theorem tendsto_dimlessBeta_atTop {N : ℕ} [NeZero N] {c N_typ : ℝ} {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hc : 0 < c) (hN : 0 < N_typ) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    Tendsto (fun ε : ℝ ↦ dimlessBeta ε c N_typ m τ fbar) (𝓝[>] 0) atTop := by
  obtain ⟨C, _, hbd⟩ :=
    exists_besselK_ratio_sub_one_le hc hN hm hτ hf_int hf_sq hf_nn hf_ne (0 : Fin N)
  rw [tendsto_atTop]; intro B
  let M := max B 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hK_gt : 1 < juttnerRatio c (m 0) M / (c * m 0) :=
    (one_lt_div (mul_pos hc (hm 0))).mpr (mul_lt_juttnerRatio hc (hm 0) hM)
  have hlim_zero : Tendsto (fun ε : ℝ ↦ C * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using
      (by fun_prop : ContinuousAt (fun ε : ℝ ↦ C * ε ^ 2) 0).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hbd,
    hlim_zero.eventually (Iio_mem_nhds (sub_pos.mpr hK_gt))] with ε (hε : 0 < ε) hε_bd hε_lt
  have hβ := dimlessBeta_pos hε hc hN hm hτ hf_int hf_nn hf_ne
  have hrat_lt :
      juttnerRatio c (m 0) (dimlessBeta ε c N_typ m τ fbar) < juttnerRatio c (m 0) M := by
    rw [juttnerRatio_eq_besselK hc (hm 0) hβ]
    calc _ < c * m 0 * (juttnerRatio c (m 0) M / (c * m 0)) :=
          mul_lt_mul_of_pos_left (by linarith) (mul_pos hc (hm 0))
      _ = juttnerRatio c (m 0) M := mul_div_cancel₀ _ (mul_pos hc (hm 0)).ne'
  by_contra hnot
  rcases (le_trans (not_le.mp hnot).le (le_max_left B 1)).eq_or_lt with heq | hlt
  · exact lt_irrefl _ (heq ▸ hrat_lt)
  · exact absurd hrat_lt (not_lt.mpr ((strictAntiOn_juttnerRatio hc (hm 0)) hβ hM hlt).le)

/-- Quadratic small-`ε` scaling `(dimlessBeta ε c N_typ m τ fbar)⁻¹ ≤ C * ε²` near `ε = 0⁺`. -/
theorem exists_dimlessBeta_inv_le_const_mul_sq {N : ℕ} [NeZero N] {c N_typ : ℝ}
    {m τ : Fin N → ℝ} {fbar : Fin N → Mom → ℝ} (hc : 0 < c) (hN : 0 < N_typ)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (dimlessBeta ε c N_typ m τ fbar)⁻¹ ≤ C * ε ^ 2 := by
  obtain ⟨X, hX1, C_B, _, hK_bd⟩ := exists_besselK_two_div_one_sub_two_term_le
  obtain ⟨C₀, _, hr_bd⟩ :=
    exists_besselK_ratio_sub_one_le hc hN hm hτ hf_int hf_sq hf_nn hf_ne (0 : Fin N)
  have hmc2 : 0 < m 0 * c ^ 2 := mul_pos (hm 0) (sq_pos_of_pos hc)
  refine ⟨4 * C₀ / 3 * (m 0 * c ^ 2), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hr_bd,
    ((tendsto_dimlessBeta_atTop hc hN hm hτ hf_int hf_sq hf_nn hf_ne).const_mul_atTop
      hmc2).eventually (eventually_ge_atTop (max X (4 / 3 * C_B)))] with ε _ hε_r hε_x
  set x := m 0 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar
  have hx_X : X ≤ x := (le_max_left X _).trans hε_x
  have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hX1) hx_X
  have hCB_x : C_B / x ^ 2 ≤ 3 / (4 * x) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hx_pos) (by positivity)]
    nlinarith [(le_max_right X _).trans hε_x]
  have h34 : (3 / 4) * x⁻¹ ≤ C₀ * ε ^ 2 := by
    have : 3 / (2 * x) - 3 / (4 * x) = (3 / 4) * x⁻¹ := by field_simp [hx_pos.ne']; ring
    linarith [(abs_le.mp (hK_bd x hx_X)).1]
  calc (dimlessBeta ε c N_typ m τ fbar)⁻¹
      = (m 0 * c ^ 2) * x⁻¹ := by dsimp [x]; field_simp [(hm 0).ne', hc.ne']
    _ ≤ (m 0 * c ^ 2) * (4 * C₀ / 3 * ε ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hmc2.le
    _ = 4 * C₀ / 3 * (m 0 * c ^ 2) * ε ^ 2 := by ring

/-! ### Newtonian Limit and Convergence to the Classical Maxwellian -/

/-- Dominated-convergence `o(ε²)` expansion of `∫ f(v) / dimlessGamma ε v dv`. -/
theorem tendsto_integral_inv_dimlessGamma_remainder {f : Mom → ℝ} (hf_int : Integrable f)
    (hf_sq : Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f v)) :
    Tendsto (fun ε : ℝ ↦
        ((∫ v : Mom, f v / dimlessGamma ε v) -
          ((∫ v : Mom, f v) - ε ^ 2 / 2 * ∫ v : Mom, ‖v‖ ^ 2 * f v)) / ε ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → Mom → ℝ := fun ε v ↦
    (1 / 2 - 1 / (dimlessGamma ε v * (dimlessGamma ε v + 1))) * (‖v‖ ^ 2 * f v)
  have hF_lim : Tendsto (fun ε : ℝ ↦ ∫ v : Mom, F ε v) (𝓝[>] 0) (𝓝 (∫ _ : Mom, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v ↦ (1 / 2 : ℝ) * ‖‖v‖ ^ 2 * f v‖)
      (Eventually.of_forall fun ε ↦ (continuous_const.sub (continuous_const.div
        ((continuous_dimlessGamma ε).mul ((continuous_dimlessGamma ε).add continuous_const))
        fun v ↦ mul_ne_zero (dimlessGamma_pos ε v).ne'
          (add_pos (dimlessGamma_pos ε v) one_pos).ne')).aestronglyMeasurable.mul
        hf_sq.aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun v ↦ ?_)
      (hf_sq.norm.const_mul (1 / 2 : ℝ)) (Eventually.of_forall fun v ↦ ?_)
    · let γ := dimlessGamma ε v; have hγ := dimlessGamma_pos ε v
      have hfac : |1 / 2 - 1 / (γ * (γ + 1))| ≤ 1 / 2 := by
        have : 1 / (γ * (γ + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two
          (by have := dimlessGamma_ge_one ε v; nlinarith)
        have : 0 < 1 / (γ * (γ + 1)) := by positivity
        rw [abs_of_nonneg (by linarith)]; linarith
      rw [show ‖(1 / 2 - 1 / (γ * (γ + 1))) * (‖v‖ ^ 2 * f v)‖ =
          |1 / 2 - 1 / (γ * (γ + 1))| * ‖‖v‖ ^ 2 * f v‖ by rw [norm_mul, Real.norm_eq_abs]]
      exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    · have hγc : ContinuousAt (fun ε : ℝ ↦ dimlessGamma ε v) 0 := by unfold dimlessGamma; fun_prop
      have hc0 : ContinuousAt (fun ε : ℝ ↦ F ε v) 0 :=
        (continuousAt_const.sub (continuousAt_const.div (hγc.mul (hγc.add continuousAt_const))
          (by simp [dimlessGamma_def]))).mul continuousAt_const
      simpa only [show F 0 v = 0 by dsimp [F]; simp [dimlessGamma_def]; norm_num] using
        hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [integral_zero] at hF_lim; refine hF_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hf_div := integrable_div_dimlessGamma (ε := ε) hf_int
  have hsub : (fun v : Mom ↦ (f v / dimlessGamma ε v - f v) + (ε ^ 2 / 2) * (‖v‖ ^ 2 * f v)) =
      fun v : Mom ↦ ε ^ 2 * F ε v := by
    ext v
    have hid : 1 / dimlessGamma ε v - 1 =
        -(ε ^ 2 * ‖v‖ ^ 2) / (dimlessGamma ε v * (dimlessGamma ε v + 1)) := by
      rw [← show 1 - dimlessGamma ε v ^ 2 = -(ε ^ 2 * ‖v‖ ^ 2) by linarith [dimlessGamma_sq ε v]]
      field_simp [(dimlessGamma_pos ε v).ne', (add_pos (dimlessGamma_pos ε v) one_pos).ne']; ring
    dsimp [F]; rw [show f v / dimlessGamma ε v - f v = (1 / dimlessGamma ε v - 1) * f v by ring,
      hid]; ring
  calc ∫ v : Mom, F ε v
      = (∫ v : Mom, ε ^ 2 * F ε v) / ε ^ 2 := by
        rw [integral_const_mul, mul_div_cancel_left₀ _ (sq_pos_of_pos hε).ne']
    _ = ((∫ v : Mom, f v / dimlessGamma ε v) -
          ((∫ v : Mom, f v) - ε ^ 2 / 2 * ∫ v : Mom, ‖v‖ ^ 2 * f v)) / ε ^ 2 := by
        rw [← hsub, integral_add (f := fun v ↦ f v / dimlessGamma ε v - f v)
            (g := fun v ↦ (ε ^ 2 / 2) * (‖v‖ ^ 2 * f v)) (hf_div.sub hf_int) (hf_sq.const_mul _),
          integral_sub hf_div hf_int, integral_const_mul]; ring

/-- Convergence of the invariant density integral `∫ f(v) / dimlessGamma ε v dv → ∫ f(v) dv`. -/
theorem tendsto_integral_div_dimlessGamma {f : Mom → ℝ} (hf_int : Integrable f) :
    Tendsto (fun ε : ℝ ↦ ∫ v : Mom, f v / dimlessGamma ε v) (𝓝[>] 0) (𝓝 (∫ v : Mom, f v)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖f v‖)
      (Eventually.of_forall fun ε ↦
        (integrable_div_dimlessGamma (ε := ε) hf_int).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (dimlessGamma_pos ε v)]
        exact div_le_self (abs_nonneg _) (dimlessGamma_ge_one ε v))
      hf_int.norm (Eventually.of_forall fun v ↦ by
        have hc0 : ContinuousAt (fun ε : ℝ ↦ f v / dimlessGamma ε v) 0 :=
          continuousAt_const.div (by unfold dimlessGamma; fun_prop) (dimlessGamma_pos 0 v).ne'
        simpa [dimlessGamma_def] using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))

/-- Convergence of the first-moment flux `∫ (f(v) / dimlessGamma ε v) • v dv → ∫ f(v) • v dv`. -/
theorem tendsto_dimlessGamma_moment_vec {f : Mom → ℝ} (hf_int : Integrable f)
    (hf_sq : Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * f v)) :
    Tendsto (fun ε : ℝ ↦ ∫ v : Mom, (f v / dimlessGamma ε v) • v)
      (𝓝[>] 0) (𝓝 (∫ v : Mom, f v • v)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖f v • v‖)
      (Eventually.of_forall fun ε ↦
        (integrable_div_dimlessGamma (ε := ε) hf_int).aestronglyMeasurable.smul
          aestronglyMeasurable_id)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun v ↦ by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (dimlessGamma_pos ε v)]
        exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) (dimlessGamma_ge_one ε v))
          (norm_nonneg _))
      (integrable_smul_of_sq hf_int hf_sq).norm (Eventually.of_forall fun v ↦ by
        have hγc : ContinuousAt (fun ε : ℝ ↦ dimlessGamma ε v) 0 := by
          unfold dimlessGamma; fun_prop
        have hc0 : ContinuousAt (fun ε : ℝ ↦ (f v / dimlessGamma ε v) • v) 0 :=
          (continuousAt_const.div hγc (dimlessGamma_pos 0 v).ne').smul continuousAt_const
        simpa [dimlessGamma_def] using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))

private lemma tendsto_dimlessMomentumSum_vec {N : ℕ} (m τ : Fin N → ℝ)
    {fbar : Fin N → Mom → ℝ} (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v)) :
    Tendsto (fun ε : ℝ ↦
        ∑ i : Fin N, (m i / τ i) • ∫ v : Mom, (fbar i v / dimlessGamma ε v) • v)
      (𝓝[>] 0) (𝓝 (∑ i : Fin N, (m i / τ i) • ∫ v : Mom, fbar i v • v)) :=
  tendsto_finsetSum Finset.univ fun i _ ↦
    (tendsto_dimlessGamma_moment_vec (hf_int i) (hf_sq i)).const_smul (m i / τ i)

private lemma tendsto_dimlessMomentumSum_rhs_norm {N : ℕ} [NeZero N] {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    let M₀ : ℝ := ∑ i : Fin N, (m i / τ i) * classicalDensityNR (fbar i)
    let V₀ : Mom := ∑ i : Fin N, (m i / τ i) • ∫ v : Mom, fbar i v • v
    let R : ℝ → ℝ := fun ε ↦
      Real.sqrt (minkowskiInner (dimlessMomentumSum ε m τ fbar) (dimlessMomentumSum ε m τ fbar))
    Tendsto R (𝓝[>] 0) (𝓝 M₀) ∧
      Tendsto (fun ε : ℝ ↦ (R ε - M₀) / ε ^ 2) (𝓝[>] 0) (𝓝 (-‖V₀‖ ^ 2 / (2 * M₀))) := by
  intro M₀ V₀ R
  have hM₀ : 0 < M₀ := Finset.sum_pos (fun i _ ↦ mul_pos (div_pos (hm i) (hτ i))
    (classicalDensityNR_pos (hf_int i) (hf_nn i) (hf_ne i))) Finset.univ_nonempty
  let V := fun ε : ℝ ↦ ∑ i : Fin N, (m i / τ i) • ∫ v : Mom, (fbar i v / dimlessGamma ε v) • v
  have hV_lim := tendsto_dimlessMomentumSum_vec m τ hf_int hf_sq
  have hR_eq : ∀ ε : ℝ, minkowskiInner (dimlessMomentumSum ε m τ fbar)
      (dimlessMomentumSum ε m τ fbar) = M₀ ^ 2 - ε ^ 2 * ‖V ε‖ ^ 2 := fun ε ↦ by
    rw [minkowskiInner_def, real_inner_self_eq_norm_sq, ← sq, dimlessMomentumSum_fst_eq,
      dimlessMomentumSum_snd_eq]
    simp only [M₀, classicalDensityNR_def, V, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hε_sq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using
      (by fun_prop : ContinuousAt (fun ε : ℝ ↦ ε ^ 2) 0).tendsto.mono_left (nhdsWithin_le_nhds)
  have hR_lim : Tendsto R (𝓝[>] 0) (𝓝 M₀) := by
    simpa only [R, zero_mul, sub_zero, Real.sqrt_sq hM₀.le] using
      (((tendsto_const_nhds (x := M₀ ^ 2)).sub (hε_sq.mul (hV_lim.norm.pow 2))).congr
        (fun ε ↦ (hR_eq ε).symm)).sqrt
  have hquot_lim : Tendsto (fun ε : ℝ ↦ -(‖V ε‖ ^ 2) / (R ε + M₀)) (𝓝[>] 0)
      (𝓝 (-‖V₀‖ ^ 2 / (2 * M₀))) := by
    convert ((hV_lim.norm.pow 2).neg).div (hR_lim.add (tendsto_const_nhds (x := M₀)))
      (by linarith) using 2; ring
  refine ⟨hR_lim, hquot_lim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hSS := (dimlessMomentumSum_fst_pos_and_minkowskiInner_pos hε hm hτ hf_int hf_nn hf_ne).2
  have hRM := add_pos (Real.sqrt_pos.mpr hSS) hM₀
  have hsq : R ε ^ 2 = M₀ ^ 2 - ε ^ 2 * ‖V ε‖ ^ 2 := by
    dsimp only [R]; rw [Real.sq_sqrt hSS.le, hR_eq ε]
  calc -(‖V ε‖ ^ 2) / (R ε + M₀)
      = (R ε ^ 2 - M₀ ^ 2) / (ε ^ 2 * (R ε + M₀)) := by
        rw [hsq]; field_simp [hRM.ne', (sq_pos_of_pos hε).ne']; ring
    _ = ((R ε - M₀) * (R ε + M₀)) / (ε ^ 2 * (R ε + M₀)) := by ring
    _ = (R ε - M₀) / ε ^ 2 := mul_div_mul_right _ _ hRM.ne'

private lemma sum_weighted_vel_eq_smul_classicalEqVelNR {N : ℕ} [NeZero N] {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (fbar i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i)
    (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    (∑ i : Fin N, (m i / τ i) • ∫ v : Mom, fbar i v • v) =
      (∑ i : Fin N, (m i / τ i) * classicalDensityNR (fbar i)) •
        classicalEqVelNR (fun i ↦ 1 / τ i) m fbar := by
  rw [classicalEqVelNR_def]
  have hpos : 0 < ∑ i : Fin N, 1 / τ i * m i * classicalDensityNR (fbar i) :=
    Finset.sum_pos (fun i _ ↦ mul_pos (mul_pos (one_div_pos.mpr (hτ i)) (hm i))
      (classicalDensityNR_pos (hf_int i) (hf_nn i) (hf_ne i))) Finset.univ_nonempty
  simp_rw [← classicalDensityNR_smul_classicalBulkVelNR (hf_int _) (hf_nn _) (hf_ne _), smul_smul,
    show ∀ i, m i / τ i * classicalDensityNR (fbar i) =
      1 / τ i * m i * classicalDensityNR (fbar i) from fun _ ↦ by ring]
  rw [mul_inv_cancel₀ hpos.ne', one_smul]

/-- Convergence `(ε² c² dimlessBeta ε)⁻¹ → classicalEqTempNR ν m fbar` as `ε → 0⁺`. -/
theorem tendsto_scaled_dimlessBeta_inv {N : ℕ} [NeZero N] {c N_typ s : ℝ}
    {m τ ν : Fin N → ℝ} {fbar : Fin N → Mom → ℝ} (hc : 0 < c) (hN : 0 < N_typ) (hs : 0 < s)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hν : ∀ i, ν i = s / τ i)
    (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)⁻¹)
      (𝓝[>] 0) (𝓝 (classicalEqTempNR ν m fbar)) := by
  let M₀ := ∑ i : Fin N, (m i / τ i) * classicalDensityNR (fbar i)
  let V₀ := ∑ i : Fin N, (m i / τ i) • ∫ v : Mom, fbar i v • v
  let A₀ := 3 / 2 * ∑ i : Fin N, (1 / τ i) * classicalDensityNR (fbar i)
  let S₂ := fun i : Fin N ↦ ∫ v : Mom, ‖v‖ ^ 2 * fbar i v
  let R := fun ε : ℝ ↦
    Real.sqrt (minkowskiInner (dimlessMomentumSum ε m τ fbar) (dimlessMomentumSum ε m τ fbar))
  let I := fun (i : Fin N) (ε : ℝ) ↦ ∫ v : Mom, fbar i v / dimlessGamma ε v
  let A := fun ε : ℝ ↦ 3 / 2 * ∑ i : Fin N, (1 / τ i) * I i ε
  let E₁ := fun ε : ℝ ↦ ∑ i : Fin N, (m i / τ i) *
    (Real.besselK 2 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) /
      Real.besselK 1 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) -
      (1 + 3 / (2 * (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)))) * I i ε / ε ^ 2
  let E₂ := fun ε : ℝ ↦ ∑ i : Fin N, (m i / τ i) * ((I i ε - classicalDensityNR (fbar i)) / ε ^ 2)
  have hM₀ : 0 < M₀ := Finset.sum_pos (fun i _ ↦ mul_pos (div_pos (hm i) (hτ i))
    (classicalDensityNR_pos (hf_int i) (hf_nn i) (hf_ne i))) Finset.univ_nonempty
  have hA₀ : 0 < A₀ := mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ mul_pos
    (one_div_pos.mpr (hτ i)) (classicalDensityNR_pos (hf_int i) (hf_nn i) (hf_ne i)))
    Finset.univ_nonempty)
  have hI_lim : ∀ i, Tendsto (I i) (𝓝[>] 0) (𝓝 (classicalDensityNR (fbar i))) :=
    fun i ↦ tendsto_integral_div_dimlessGamma (hf_int i)
  have hA_lim : Tendsto A (𝓝[>] 0) (𝓝 A₀) :=
    (tendsto_finsetSum Finset.univ fun i _ ↦ (hI_lim i).const_mul (1 / τ i)).const_mul (3 / 2 : ℝ)
  have hE₂_lim : Tendsto E₂ (𝓝[>] 0) (𝓝 (-(1 / 2) * ∑ i : Fin N, (m i / τ i) * S₂ i)) := by
    have hsum : Tendsto E₂ (𝓝[>] 0) (𝓝 (∑ i : Fin N, (m i / τ i) * (0 - S₂ i / 2))) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ Tendsto.const_mul (m i / τ i) ?_
      refine ((tendsto_integral_inv_dimlessGamma_remainder (hf_int i) (hf_sq i)).sub
        (tendsto_const_nhds (x := S₂ i / 2))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [I, S₂, classicalDensityNR_def]; field_simp [(sq_pos_of_pos hε).ne']; ring
    simpa only [zero_sub, Finset.mul_sum, show ∀ i, -(1 / 2) * ((m i / τ i) * S₂ i) =
      (m i / τ i) * (-(S₂ i / 2)) from fun _ ↦ by ring] using hsum
  obtain ⟨X, _, C_B, _, hK_bd⟩ := exists_besselK_two_div_one_sub_two_term_le
  obtain ⟨C_β, _, hβ_bd⟩ :=
    exists_dimlessBeta_inv_le_const_mul_sq hc hN hm hτ hf_int hf_sq hf_nn hf_ne
  have hβ_top := tendsto_dimlessBeta_atTop hc hN hm hτ hf_int hf_sq hf_nn hf_ne
  have hE₁_lim : Tendsto E₁ (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto E₁ (𝓝[>] 0) (𝓝 (∑ _i : Fin N, (0 : ℝ))) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have herr : Tendsto (fun ε ↦ (Real.besselK 2 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) /
            Real.besselK 1 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) -
            (1 + 3 / (2 * (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)))) / ε ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
        let K_i := C_B / (m i * c ^ 2) ^ 2 * C_β
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_; simp only [sub_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hβ_top).const_mul K_i)
        filter_upwards [self_mem_nhdsWithin, hβ_bd,
          (hβ_top.const_mul_atTop (mul_pos (hm i) (sq_pos_of_pos hc))).eventually
            (eventually_ge_atTop X)] with ε (hε : 0 < ε) hε_β hε_X
        rw [norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hε)]
        calc _ ≤ (C_B / (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) ^ 2) / ε ^ 2 :=
              div_le_div_of_nonneg_right (hK_bd _ hε_X) (sq_nonneg _)
          _ = (C_B / (m i * c ^ 2) ^ 2) * ((dimlessBeta ε c N_typ m τ fbar)⁻¹ / ε ^ 2) *
                (dimlessBeta ε c N_typ m τ fbar)⁻¹ := by ring
          _ ≤ K_i * (dimlessBeta ε c N_typ m τ fbar)⁻¹ := by
              have hle := (div_le_iff₀ (sq_pos_of_pos hε)).mpr hε_β
              have := (inv_pos.mpr (dimlessBeta_pos hε hc hN hm hτ hf_int hf_nn hf_ne)).le
              have : 0 ≤ C_B / (m i * c ^ 2) ^ 2 := by positivity
              dsimp only [K_i]; gcongr
      have hprod := (herr.const_mul (m i / τ i)).mul (hI_lim i)
      rw [mul_zero, zero_mul] at hprod; exact hprod.congr fun ε ↦ by ring
    simpa only [Finset.sum_const_zero] using hsum
  have hθ_eq := (((tendsto_dimlessMomentumSum_rhs_norm hm hτ hf_int hf_sq hf_nn hf_ne).2.sub
    hE₁_lim).sub hE₂_lim).div hA_lim hA₀.ne'
  rw [show (-‖V₀‖ ^ 2 / (2 * M₀) - 0 - -(1 / 2) * ∑ i : Fin N, (m i / τ i) * S₂ i) / A₀ =
      classicalEqTempNR ν m fbar by
      have hV₀ : V₀ = M₀ • classicalEqVelNR (fun i ↦ 1 / τ i) m fbar :=
        sum_weighted_vel_eq_smul_classicalEqVelNR hm hτ hf_int hf_nn hf_ne
      rw [show ν = fun i ↦ s / τ i from funext hν, classicalEqTempNR_div_eq hs.ne' τ m fbar,
        classicalEqTempNR_eq hf_int hf_sq hf_nn hf_ne, show -‖V₀‖ ^ 2 / (2 * M₀) = -(1 / 2 *
          M₀ * ‖classicalEqVelNR (fun i ↦ 1 / τ i) m fbar‖ ^ 2) by
          rw [hV₀, norm_smul, Real.norm_of_nonneg hM₀.le, mul_pow]; field_simp [hM₀.ne'], sub_zero]
      dsimp only [M₀, S₂, A₀]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring] at hθ_eq
  refine hθ_eq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hβ := dimlessBeta_pos hε hc hN hm hτ hf_int hf_nn hf_ne
  have hA_pos : 0 < A ε := mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ mul_pos
    (one_div_pos.mpr (hτ i)) (integral_div_dimlessGamma_pos (ε := ε) (hf_int i) (hf_nn i)
      (hf_ne i))) Finset.univ_nonempty)
  have hR_sub : R ε - M₀ = ∑ i : Fin N, (m i / τ i) * (Real.besselK 2 (m i * c ^ 2 *
      dimlessBeta ε c N_typ m τ fbar) / Real.besselK 1 (m i * c ^ 2 *
      dimlessBeta ε c N_typ m τ fbar) * I i ε - classicalDensityNR (fbar i)) := by
    dsimp only [R, M₀, I]
    rw [← dimlessBeta_spec hε hc hN hm hτ hf_int hf_nn hf_ne, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [classicalDensityNR_def]; ring
  have hdecomp : (R ε - M₀) / ε ^ 2 =
      A ε * (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)⁻¹ + E₁ ε + E₂ ε := by
    rw [hR_sub, Finset.sum_div, show (∑ i : Fin N, (m i / τ i) * (Real.besselK 2 (m i * c ^ 2 *
        dimlessBeta ε c N_typ m τ fbar) / Real.besselK 1 (m i * c ^ 2 *
        dimlessBeta ε c N_typ m τ fbar) * I i ε - classicalDensityNR (fbar i)) / ε ^ 2) =
      ∑ i : Fin N, (3 / 2 * ((1 / τ i) * I i ε) *
          (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)⁻¹ +
          (m i / τ i) * (Real.besselK 2 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) /
            Real.besselK 1 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) -
            (1 + 3 / (2 * (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)))) * I i ε / ε ^ 2 +
          (m i / τ i) * ((I i ε - classicalDensityNR (fbar i)) / ε ^ 2)) from
      Finset.sum_congr rfl fun i _ ↦ by
        field_simp [hε.ne', hc.ne', (hm i).ne', (hτ i).ne', hβ.ne']; ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    dsimp only [A, E₁, E₂]; rw [Finset.mul_sum, Finset.sum_mul]
  change ((R ε - M₀) / ε ^ 2 - E₁ ε - E₂ ε) / A ε = _
  rw [hdecomp]; field_simp [hA_pos.ne']; ring

private lemma tendsto_dimlessU_exponent {N : ℕ} [NeZero N] {m τ : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0)) (v : Mom) :
    Tendsto (fun ε : ℝ ↦ ((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
        ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (‖v - classicalEqVelNR (fun i ↦ 1 / τ i) m fbar‖ ^ 2 / 2)) := by
  let M₀ := ∑ i : Fin N, (m i / τ i) * classicalDensityNR (fbar i)
  let V₀ := ∑ i : Fin N, (m i / τ i) • ∫ w : Mom, fbar i w • w
  let R := fun ε : ℝ ↦
    Real.sqrt (minkowskiInner (dimlessMomentumSum ε m τ fbar) (dimlessMomentumSum ε m τ fbar))
  let V := fun ε : ℝ ↦ ∑ i : Fin N, (m i / τ i) • ∫ w : Mom, (fbar i w / dimlessGamma ε w) • w
  let U_nr := classicalEqVelNR (fun i ↦ 1 / τ i) m fbar
  have hM₀ : 0 < M₀ := Finset.sum_pos (fun i _ ↦ mul_pos (div_pos (hm i) (hτ i))
    (classicalDensityNR_pos (hf_int i) (hf_nn i) (hf_ne i))) Finset.univ_nonempty
  obtain ⟨hR_lim, hR_diff_lim⟩ := tendsto_dimlessMomentumSum_rhs_norm hm hτ hf_int hf_sq hf_nn hf_ne
  have hV_lim := tendsto_dimlessMomentumSum_vec m τ hf_int hf_sq
  have hγ_diff : Tendsto (fun ε : ℝ ↦ ‖v‖ ^ 2 / (dimlessGamma ε v + 1)) (𝓝[>] 0)
      (𝓝 (‖v‖ ^ 2 / 2)) := by
    have hγc : ContinuousAt (fun ε : ℝ ↦ dimlessGamma ε v) 0 := by unfold dimlessGamma; fun_prop
    have hc0 : ContinuousAt (fun ε : ℝ ↦ ‖v‖ ^ 2 / (dimlessGamma ε v + 1)) 0 :=
      continuousAt_const.div (hγc.add continuousAt_const) (by linarith [dimlessGamma_pos 0 v])
    convert hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) using 2
    simp [dimlessGamma_def]; norm_num
  have hV_inner : Tendsto (fun ε : ℝ ↦ ⟪V ε, v⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪V₀, v⟫_ℝ) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm v] using
      ((innerSL ℝ v).continuous.continuousAt.tendsto.comp hV_lim)
  have hquot_lim : Tendsto (fun ε : ℝ ↦
      (M₀ * (‖v‖ ^ 2 / (dimlessGamma ε v + 1)) - ⟪V ε, v⟫_ℝ - (R ε - M₀) / ε ^ 2) / R ε)
      (𝓝[>] 0) (𝓝 (‖v - U_nr‖ ^ 2 / 2)) := by
    have hlim := (((hγ_diff.const_mul M₀).sub hV_inner).sub hR_diff_lim).div hR_lim hM₀.ne'
    have hV₀ : V₀ = M₀ • U_nr := sum_weighted_vel_eq_smul_classicalEqVelNR hm hτ hf_int hf_nn hf_ne
    rwa [show (M₀ * (‖v‖ ^ 2 / 2) - ⟪V₀, v⟫_ℝ - -‖V₀‖ ^ 2 / (2 * M₀)) / M₀ = ‖v - U_nr‖ ^ 2 / 2
      by rw [hV₀, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hM₀.le, mul_pow,
        norm_sub_sq_real, real_inner_comm v U_nr]; field_simp [hM₀.ne']; ring] at hlim
  refine hquot_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hR_pos : 0 < R ε := Real.sqrt_pos.mpr
    (dimlessMomentumSum_fst_pos_and_minkowskiInner_pos hε hm hτ hf_int hf_nn hf_ne).2
  rw [show (dimlessU ε m τ fbar).1 = M₀ / R ε by
      rw [dimlessU_def, Prod.smul_fst, smul_eq_mul, dimlessMomentumSum_fst_eq]
      dsimp only [M₀, R, classicalDensityNR_def]; ring,
    show ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ = ε * ⟪V ε, v⟫_ℝ / R ε by
      rw [dimlessU_def, Prod.smul_snd, dimlessMomentumSum_snd_eq, real_inner_smul_left,
        real_inner_smul_left]; dsimp only [R, V]; ring]
  field_simp [hε.ne', hR_pos.ne', (by linarith [dimlessGamma_pos ε v] : dimlessGamma ε v + 1 ≠ 0)]
  nlinarith [dimlessGamma_sq ε v]

/-- Pointwise convergence of the dimensionless Jüttner attractor to the classical multi-species
Maxwellian (`𝓙̄_i(f̄)(v) → ℳ_i(f̄)(v)`) as `ε → 0⁺`. -/
theorem tendsto_juttnerDimless_classicalMaxwellian {N : ℕ} [NeZero N] {c N_typ s : ℝ}
    {m τ ν : Fin N → ℝ} {fbar : Fin N → Mom → ℝ} (hc : 0 < c) (hN : 0 < N_typ) (hs : 0 < s)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hν : ∀ i, ν i = s / τ i)
    (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0))
    (i : Fin N) (v : Mom) :
    Tendsto (fun ε : ℝ ↦ juttnerDimless ε c N_typ m τ fbar i v) (𝓝[>] 0)
      (𝓝 (classicalMaxwellian ν m fbar i v)) := by
  have hT_pos := classicalEqTempNR_pos (ν := ν) (fun j ↦ by rw [hν j]; exact div_pos hs (hτ j))
    hm hf_int hf_sq hf_nn hf_ne
  let θ := fun ε : ℝ ↦ (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)⁻¹
  have hθ_lim := tendsto_scaled_dimlessBeta_inv hc hN hs hm hτ hν hf_int hf_sq hf_nn hf_ne
  have hpow_lim : Tendsto (fun ε : ℝ ↦ (m i / (2 * Real.pi * θ ε)) ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 ((m i / (2 * Real.pi * classicalEqTempNR ν m fbar)) ^ (3 / 2 : ℝ))) :=
    (tendsto_const_nhds.div (hθ_lim.const_mul (2 * Real.pi)) (by positivity)).rpow_const
      (Or.inl (div_pos (hm i) (by positivity)).ne')
  have hK_lim : Tendsto (fun ε : ℝ ↦
      (Real.sqrt (2 * (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) / Real.pi) *
        Real.exp (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar) *
        Real.besselK 1 (m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa only [inv_one, Function.comp_def] using ((Real.tendsto_sqrt_mul_exp_mul_besselK 1).comp
      ((tendsto_dimlessBeta_atTop hc hN hm hτ hf_int hf_sq hf_nn hf_ne).const_mul_atTop
        (mul_pos (hm i) (sq_pos_of_pos hc)))).inv₀ one_ne_zero
  have hexp_lim : Tendsto (fun ε : ℝ ↦
      Real.exp (-(m i / θ ε) * (((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
          ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) / ε ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.exp (-m i * ‖v - classicalEqVelNR ν m fbar‖ ^ 2 /
        (2 * classicalEqTempNR ν m fbar)))) := by
    have hprod := Real.continuous_exp.continuousAt.tendsto.comp
      ((((tendsto_const_nhds (x := m i)).div hθ_lim hT_pos.ne').neg).mul
        (tendsto_dimlessU_exponent hm hτ hf_int hf_sq hf_nn hf_ne v))
    rwa [← show classicalEqVelNR ν m fbar = classicalEqVelNR (fun j ↦ 1 / τ j) m fbar by
        rw [show ν = fun j ↦ s / τ j from funext hν]; exact classicalEqVelNR_div_eq hs.ne' τ m fbar,
      show -(m i / classicalEqTempNR ν m fbar) * (‖v - classicalEqVelNR ν m fbar‖ ^ 2 / 2) =
        -m i * ‖v - classicalEqVelNR ν m fbar‖ ^ 2 / (2 * classicalEqTempNR ν m fbar) by ring]
      at hprod
  have hfull := (((tendsto_integral_div_dimlessGamma (hf_int i)).mul hpow_lim).mul hK_lim).mul
    hexp_lim
  rw [mul_one, ← classicalDensityNR_def, ← classicalMaxwellian_def] at hfull; refine hfull.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hβ := dimlessBeta_pos hε hc hN hm hτ hf_int hf_nn hf_ne
  let b := m i * c ^ 2 * dimlessBeta ε c N_typ m τ fbar
  have hb : 0 < b := mul_pos (mul_pos (hm i) (sq_pos_of_pos hc)) hβ
  have hεb : ε ^ 2 * b = m i / θ ε := by dsimp [b, θ]; field_simp [hc.ne', (hm i).ne', hβ.ne']
  have hsq_rpow : (ε ^ 3 * b / (4 * Real.pi)) * Real.sqrt (2 * b / Real.pi) =
      (m i / (2 * Real.pi * θ ε)) ^ (3 / 2 : ℝ) := by
    have harg_pos : 0 < m i / (2 * Real.pi * θ ε) := by have := hm i; dsimp [θ]; positivity
    refine (sq_eq_sq₀ (by positivity) (Real.rpow_pos_of_pos harg_pos _).le).mp ?_
    rw [show ((m i / (2 * Real.pi * θ ε)) ^ (3 / 2 : ℝ)) ^ 2 = (m i / (2 * Real.pi * θ ε)) ^ 3 by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul harg_pos.le]; norm_num,
      mul_pow, Real.sq_sqrt (div_pos (mul_pos zero_lt_two hb) Real.pi_pos).le]
    calc _ = (ε ^ 2 * b) ^ 3 / (2 * Real.pi) ^ 3 := by ring
      _ = _ := by rw [hεb]; ring
  have hexp_split : Real.exp (-(m i / θ ε) * (((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
        ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ - 1) / ε ^ 2)) =
      Real.exp b * Real.exp (-b * ((dimlessU ε m τ fbar).1 * dimlessGamma ε v -
        ε * ⟪(dimlessU ε m τ fbar).2, v⟫_ℝ)) := by
    rw [← Real.exp_add]; congr 1; rw [← hεb]; field_simp [hε.ne']; ring
  dsimp only [b] at hb hsq_rpow hexp_split
  rw [juttnerDimless_def, (integral_exp_neg_mul_dimlessGamma_div hε hc (hm i) hβ).2, ← hsq_rpow,
    hexp_split]
  field_simp [hε.ne', hb.ne', Real.pi_ne_zero, (Real.besselK_pos 1 hb).ne',
    (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hb) Real.pi_pos)).ne', (Real.exp_pos _).ne']

/-- Pointwise convergence of the dimensionless Marle collision term to the classical Groppi–
Rjasanow–Spiga relaxation term as `ε → 0⁺`. -/
theorem tendsto_dimless_marle_rhs {N : ℕ} [NeZero N] {c N_typ s : ℝ} {m τ ν : Fin N → ℝ}
    {fbar : Fin N → Mom → ℝ} (hc : 0 < c) (hN : 0 < N_typ) (hs : 0 < s) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hν : ∀ i, ν i = s / τ i) (hf_int : ∀ i, Integrable (fbar i))
    (hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i) (hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0))
    (i : Fin N) (v : Mom) :
    Tendsto (fun ε : ℝ ↦
        (ν i / dimlessGamma ε v) * (juttnerDimless ε c N_typ m τ fbar i v - fbar i v))
      (𝓝[>] 0) (𝓝 (ν i * (classicalMaxwellian ν m fbar i v - fbar i v))) := by
  have hc0 : ContinuousAt (fun ε : ℝ ↦ ν i / dimlessGamma ε v) 0 :=
    continuousAt_const.div (by unfold dimlessGamma; fun_prop) (dimlessGamma_pos 0 v).ne'
  have hγ : Tendsto (fun ε : ℝ ↦ ν i / dimlessGamma ε v) (𝓝[>] 0) (𝓝 (ν i)) := by
    simpa [dimlessGamma_def] using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact hγ.mul ((tendsto_juttnerDimless_classicalMaxwellian hc hN hs hm hτ hν hf_int hf_sq hf_nn
    hf_ne i v).sub tendsto_const_nhds)

/-! ### Concrete Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for a two-species Gaussian mixture, verifying all standing
hypotheses, strict positivity of `classicalEqTempNR`, quadratic scaling of `dimlessBeta⁻¹`,
convergence of `(ε² c² dimlessBeta)⁻¹` to `T^{nr}`, and convergence of `juttnerDimless` to
`classicalMaxwellian`. -/
theorem newtonianLimit_gaussian_witness :
    let m : Fin 2 → ℝ := ![1, 2]; let τ : Fin 2 → ℝ := ![1, 3]; let s : ℝ := 1
    let ν : Fin 2 → ℝ := fun i ↦ s / τ i; let c : ℝ := 2; let N_typ : ℝ := 1
    let fbar : Fin 2 → Mom → ℝ := fun _ v ↦ Real.exp (-‖v‖ ^ 2)
    0 < classicalEqTempNR ν m fbar ∧
      (∃ C > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (dimlessBeta ε c N_typ m τ fbar)⁻¹ ≤ C * ε ^ 2) ∧
      Tendsto (fun ε : ℝ ↦ (ε ^ 2 * c ^ 2 * dimlessBeta ε c N_typ m τ fbar)⁻¹)
        (𝓝[>] 0) (𝓝 (classicalEqTempNR ν m fbar)) ∧
      (∀ (i : Fin 2) (v : Mom),
        Tendsto (fun ε : ℝ ↦ juttnerDimless ε c N_typ m τ fbar i v)
          (𝓝[>] 0) (𝓝 (classicalMaxwellian ν m fbar i v))) := by
  intro m τ s ν c N_typ fbar
  have hm : ∀ i, 0 < m i := Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩
  have hτ : ∀ i, 0 < τ i := Fin.forall_fin_two.mpr ⟨by norm_num [τ], by norm_num [τ]⟩
  have hf_int : ∀ i, Integrable (fbar i) := fun _ ↦
    ((integrable_exp_neg_mul_norm one_pos).const_mul (Real.exp 1)).mono'
      (by fun_prop : Continuous fun v : Mom ↦ Real.exp (-‖v‖ ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by
        rw [norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖v‖ - 1 / 2)]))
  have hf_sq : ∀ i, Integrable (fun v : Mom ↦ ‖v‖ ^ 2 * fbar i v) := fun _ ↦
    ((integrable_exp_neg_mul_norm one_pos).const_mul (2 * Real.exp (1 / 2 : ℝ))).mono'
      ((continuous_norm.pow 2).mul (by fun_prop :
        Continuous fun v : Mom ↦ Real.exp (-‖v‖ ^ 2))).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        have hx : ‖v‖ ^ 2 * Real.exp (-(‖v‖ ^ 2 / 2)) ≤ 2 := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
          linarith [Real.add_one_le_exp (‖v‖ ^ 2 / 2)]
        calc ‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2)
            = (‖v‖ ^ 2 * Real.exp (-(‖v‖ ^ 2 / 2))) * Real.exp (-(‖v‖ ^ 2 / 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 2 * Real.exp (1 / 2 - ‖v‖) := mul_le_mul hx (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (‖v‖ - 1)])) (Real.exp_pos _).le zero_lt_two.le
          _ = 2 * Real.exp (1 / 2 : ℝ) * Real.exp (-1 * ‖v‖) := by
              rw [sub_eq_add_neg, Real.exp_add, mul_assoc]; ring_nf)
  have hf_nn : ∀ i, 0 ≤ᵐ[volume] fbar i := fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have hf_ne : ∀ i, ¬ (fbar i =ᵐ[volume] 0) := fun _ hzero ↦ by
    rcases hzero.exists with ⟨v, hv⟩; simp [fbar] at hv
  exact ⟨classicalEqTempNR_pos (fun i ↦ div_pos one_pos (hτ i)) hm hf_int hf_sq hf_nn hf_ne,
    exists_dimlessBeta_inv_le_const_mul_sq two_pos one_pos hm hτ hf_int hf_sq hf_nn hf_ne,
    tendsto_scaled_dimlessBeta_inv two_pos one_pos one_pos hm hτ (fun _ ↦ rfl) hf_int hf_sq hf_nn
      hf_ne,
    tendsto_juttnerDimless_classicalMaxwellian two_pos one_pos one_pos hm hτ (fun _ ↦ rfl) hf_int
      hf_sq hf_nn hf_ne⟩

end Papers.arxiv_2306_05349
