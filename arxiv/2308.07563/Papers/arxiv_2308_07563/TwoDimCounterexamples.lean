module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07563.TwoDimTubeError

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Concrete 2D Non-Vacuity Witnesses & Source Discrepancy Counterexamples (`arxiv-2308.07563`, §3.2)

This module provides concrete unconditional non-vacuity witnesses for all two-dimensional tubular
cell predicates in Section 3.2 (`two_d_tube_error.tex`) together
with closed-form counterexamples justifying the repaired hypotheses in `TubularFloquetSeries.lean`
and `TwoDimTubeError.lean` (documented in `README.md#formalization-notes`):

1. `tubular_nonvacuity_witness`: closed-form 2D layered conductivity
   $a(x_1, x_2) = (2 + \cos(2\pi x_1))^{-1}$ instantiating `IsTubularConductivity`,
   `IsUnitCellPeriodicSolution`, `IsTubularCellSolution` for every $\delta > 0$,
   `IsTubularDiffSolution`, and non-vanishing resonance error $E(3/2) \neq 0$.
2. `counterexample_centered_primitive_not_one_periodic_and_not_isotropic`: on the centered tubular
   domain $I_\delta = [-\delta/2, \delta/2] \times [-1/2, 1/2]$, even for the reflection-symmetric
   isotropic medium $a(x_1, x_2) = (2 + \cos(2\pi x_1))^{-1}$, the periodic primitive $P(\delta)$
   satisfies $P(1/2 + 1) \neq P(1/2)$ ($2$-periodic rather than $1$-periodic in $\delta$) and
   $P(1/2)_{0, 0} \neq P(1/2)_{1, 1}$ (diagonal rather than scalar isotropic; cf.
   `two_d_tube_error.tex`, lines 207--212 and 247--250).
3. `counterexample_isotropic_offdiag_homogenized_nonzero`: for the oblique $1$-periodic isotropic
   conductivity $a(x_1, x_2) = (2 + \cos(2\pi(x_1 + x_2)))^{-1}$, the unit-cell homogenized tensor
   satisfies $\overline{a}_{0, 1} < 0$ and $\overline{a}_{1, 0} < 0$, showing that isotropy of
   $a(x_1, x_2) I_2$ alone does not imply vanishing off-diagonal homogenized entries without a
   reflection symmetry hypothesis (`two_d_tube_error.tex`, lines 215--217).
4. `counterexample_unseparated_mode_bvp_not_harmonic`: for the $1$-periodic $C^\infty$ coercive
   conductivity $a(x_1, x_2) = \frac{5 + \cos(2\pi x_2)}{5 + 4\cos(2\pi x_2)}$ and exact unweighted
   Sturm–Liouville eigenpair $\varphi(x_2) = 5\cos(2\pi x_2) + \cos(4\pi x_2)$, $\lambda = 4\pi^2$
   solving $-(a \varphi')' = 4\pi^2 \varphi$, the unique solution $\psi$ of the $x_2$-parameterized
   mode BVP `\eqref{eq:psi_bvp}` (`two_d_tube_error.tex`, lines 129--138) fails to satisfy the 2D
   elliptic PDE $-\nabla \cdot (a \nabla \psi) = 0$ on $I_1$.
-/

public section

open Set Function Filter MeasureTheory intervalIntegral
open scoped Matrix Topology

namespace Papers.arxiv_2308_07563

/-! ### Elementary trigonometric lower bound helper -/

private theorem cos_ge_one_sub_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : 1 - θ ≤ Real.cos θ := by
  let f : ℝ → ℝ := fun t ↦ Real.cos t + t - 1
  have hf_d : ∀ t : ℝ, HasDerivAt f (-Real.sin t + 1) t := fun t ↦
    ((Real.hasDerivAt_cos t).add (hasDerivAt_id t)).sub_const 1
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun t ↦ (hf_d t).differentiableAt)
    (fun t ↦ by rw [(hf_d t).deriv]; linarith [Real.sin_le_one t])
  have h0 : f 0 ≤ f θ := hmono hθ
  dsimp only [f] at h0
  rw [Real.cos_zero] at h0
  linarith

/-! ### 1. Closed-form 2D non-vacuity witness (`layeredRecipCos2D`) -/

/-- Closed-form $1$-periodic smooth coercive 2D conductivity
$a(x_1, x_2) = (2 + \cos(2\pi x_1))^{-1} \in [1/3, 1]$. -/
noncomputable def layeredRecipCos2D (x₁ _ : ℝ) : ℝ :=
  (2 + Real.cos (2 * Real.pi * x₁))⁻¹

/-- Exact unit-cell periodic correctors $\chi_0(x_1, x_2) = \frac{\sin(2\pi x_1)}{4\pi}$ and
$\chi_1(x_1, x_2) = 0$ for `layeredRecipCos2D`. -/
noncomputable def layeredUnitCorrector (j : Fin 2) (x₁ _ : ℝ) : ℝ :=
  if j = 0 then Real.sin (2 * Real.pi * x₁) / (4 * Real.pi) else 0

/-- Mean-reciprocal factor $m_\delta = 2 + \frac{\sin(\pi\delta)}{\pi\delta}$ for
`layeredRecipCos2D` on $[-\delta/2, \delta/2]$. -/
noncomputable def layeredTubularMean (δ : ℝ) : ℝ :=
  2 + Real.sin (Real.pi * δ) / (Real.pi * δ)

/-- Exact tubular cell correctors $\phi_{\delta, 0}(x_1, x_2) = m_\delta^{-1}(2 x_1 +
\frac{\sin(2\pi x_1)}{2\pi}) - x_1$ and $\phi_{\delta, 1}(x_1, x_2) = 0$ for `layeredRecipCos2D`.
-/
noncomputable def layeredTubularCorrector (δ : ℝ) (j : Fin 2) (x₁ _ : ℝ) : ℝ :=
  if j = 0 then
    (layeredTubularMean δ)⁻¹ * (2 * x₁ + Real.sin (2 * Real.pi * x₁) / (2 * Real.pi)) - x₁
  else 0

theorem isTubularConductivity_layeredRecipCos2D :
    IsTubularConductivity layeredRecipCos2D (1 / 3) 1 := by
  have hden_ge : ∀ x₁ : ℝ, 1 ≤ 2 + Real.cos (2 * Real.pi * x₁) := fun x₁ ↦ by
    linarith [Real.neg_one_le_cos (2 * Real.pi * x₁)]
  have hden_le : ∀ x₁ : ℝ, 2 + Real.cos (2 * Real.pi * x₁) ≤ 3 := fun x₁ ↦ by
    linarith [Real.cos_le_one (2 * Real.pi * x₁)]
  have hcd : ContDiff ℝ 1 (Function.uncurry layeredRecipCos2D) := by
    have hden_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 2 + Real.cos (2 * Real.pi * p.1)) :=
      contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
    exact hden_cd.inv fun p ↦ by linarith [hden_ge p.1]
  refine (isTubularConductivity_def _ _ _).mpr
    ⟨by norm_num, by norm_num, hcd, fun x₁ x₂ ↦ ?_, fun _ _ ↦ rfl, fun x₁ _ ↦ ?_⟩
  · dsimp only [layeredRecipCos2D]
    have harg : 2 * Real.pi * (x₁ + 1) = 2 * Real.pi * x₁ + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi]
  · dsimp only [layeredRecipCos2D]
    have hd_pos : 0 < 2 + Real.cos (2 * Real.pi * x₁) := by linarith [hden_ge x₁]
    refine ⟨?_, ?_⟩
    · rw [one_div]
      exact inv_anti₀ hd_pos (hden_le x₁)
    · simpa using inv_anti₀ zero_lt_one (hden_ge x₁)

private theorem partialX1_layeredRecipCos2D (x₁ x₂ : ℝ) :
    partialX1 layeredRecipCos2D x₁ x₂ =
      2 * Real.pi * Real.sin (2 * Real.pi * x₁) / (2 + Real.cos (2 * Real.pi * x₁)) ^ 2 := by
  rw [partialX1_def]
  have hden_ne : 2 + Real.cos (2 * Real.pi * x₁) ≠ 0 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * x₁)]
  have hd_cos : HasDerivAt (fun s ↦ 2 + Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * Real.sin (2 * Real.pi * x₁)) x₁ := by
    have h1 := (Real.hasDerivAt_cos (2 * Real.pi * x₁)).comp x₁
      ((hasDerivAt_id x₁).const_mul (2 * Real.pi))
    exact (h1.const_add 2).congr_deriv (by ring)
  exact (hd_cos.inv hden_ne).congr_deriv (by ring) |>.deriv

private theorem layeredTubularMean_pos {δ : ℝ} (hδ : 0 < δ) : 0 < layeredTubularMean δ := by
  dsimp only [layeredTubularMean]
  have hpiδ : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ
  have hsin_le : |Real.sin (Real.pi * δ)| ≤ Real.pi * δ := by
    have habs : |Real.sin (Real.pi * δ)| ≤ |Real.pi * δ| := Real.abs_sin_le_abs
    rwa [abs_of_pos hpiδ] at habs
  have hge : -1 ≤ Real.sin (Real.pi * δ) / (Real.pi * δ) := by
    rw [le_div_iff₀ hpiδ]
    linarith [(abs_le.mp hsin_le).1]
  linarith

theorem isTubularCellSolution_layeredTubularCorrector {δ : ℝ} (hδ : 0 < δ) (j : Fin 2) :
    IsTubularCellSolution layeredRecipCos2D δ j (layeredTubularCorrector δ j) := by
  have hm_pos : 0 < layeredTubularMean δ := layeredTubularMean_pos hδ
  have hm_ne : layeredTubularMean δ ≠ 0 := hm_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  fin_cases j
  · let φ₀ := layeredTubularCorrector δ 0
    change IsTubularCellSolution layeredRecipCos2D δ 0 φ₀
    have hφ₀_eq : ∀ x₁ x₂, φ₀ x₁ x₂ =
        (layeredTubularMean δ)⁻¹ *
          (2 * x₁ + Real.sin (2 * Real.pi * x₁) / (2 * Real.pi)) - x₁ :=
      fun _ _ ↦ by simp [φ₀, layeredTubularCorrector]
    have hcd : ContDiff ℝ 2 (Function.uncurry φ₀) := by
      have hfn : Function.uncurry φ₀ = fun p : ℝ × ℝ ↦
          (layeredTubularMean δ)⁻¹ *
            (2 * p.1 + Real.sin (2 * Real.pi * p.1) * (2 * Real.pi)⁻¹) - p.1 := by
        ext ⟨x₁, x₂⟩; rw [Function.uncurry_apply_pair, hφ₀_eq, div_eq_mul_inv]
      rw [hfn]
      exact (contDiff_const.mul ((contDiff_const.mul contDiff_fst).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
          contDiff_const))).sub contDiff_fst
    have hp1 : ∀ x₁ x₂, partialX1 φ₀ x₁ x₂ =
        (layeredTubularMean δ)⁻¹ * (2 + Real.cos (2 * Real.pi * x₁)) - 1 := by
      intro x₁ x₂
      rw [partialX1_def]
      have hfn : (fun s ↦ φ₀ s x₂) = fun s ↦
          (layeredTubularMean δ)⁻¹ *
            (2 * s + Real.sin (2 * Real.pi * s) * (2 * Real.pi)⁻¹) - s := by
        ext s; rw [hφ₀_eq, div_eq_mul_inv]
      rw [hfn]
      have hd_sin := ((Real.hasDerivAt_sin (2 * Real.pi * x₁)).comp x₁
        ((hasDerivAt_id x₁).const_mul (2 * Real.pi))).mul_const (2 * Real.pi)⁻¹
      have hd := ((((hasDerivAt_id x₁).const_mul 2).add hd_sin).const_mul
        (layeredTubularMean δ)⁻¹).sub (hasDerivAt_id x₁)
      refine (hd.congr_deriv ?_).deriv
      field_simp [hpi_ne]
    have hp2 : ∀ x₁ x₂, partialX2 φ₀ x₁ x₂ = 0 := fun x₁ x₂ ↦ by
      rw [partialX2_def]
      have hfn : (fun s ↦ φ₀ x₁ s) = fun _ ↦ φ₀ x₁ 0 := funext fun s ↦ by rw [hφ₀_eq, hφ₀_eq]
      rw [hfn, deriv_const]
    have hflux : ∀ x₁ x₂,
        layeredRecipCos2D x₁ x₂ * (partialX1 φ₀ x₁ x₂ + 1) = (layeredTubularMean δ)⁻¹ := by
      intro x₁ x₂
      have hden_ne : 2 + Real.cos (2 * Real.pi * x₁) ≠ 0 := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * x₁)]
      rw [hp1]; dsimp only [layeredRecipCos2D]; field_simp [hden_ne]; ring
    refine (isTubularCellSolution_def _ _ _ _).mpr ⟨hδ, hcd, ?_, ?_, ?_, ?_, ?_⟩
    · intro x₁ x₂; rw [hφ₀_eq, hφ₀_eq]
    · intro x₂
      rw [hφ₀_eq, hφ₀_eq]
      have ha1 : 2 * Real.pi * (-δ / 2) = -(Real.pi * δ) := by ring
      have ha2 : 2 * Real.pi * (δ / 2) = Real.pi * δ := by ring
      rw [ha1, ha2, Real.sin_neg]
      have hδ_ne : δ ≠ 0 := hδ.ne'
      have h1 : 2 * (δ / 2) + Real.sin (Real.pi * δ) / (2 * Real.pi) =
          (δ / 2) * layeredTubularMean δ := by
        dsimp only [layeredTubularMean]; field_simp [hpi_ne, hδ_ne]
      have h2 : 2 * (-δ / 2) + -Real.sin (Real.pi * δ) / (2 * Real.pi) =
          -(δ / 2) * layeredTubularMean δ := by
        dsimp only [layeredTubularMean]; field_simp [hpi_ne, hδ_ne]; ring
      rw [h1, h2]
      field_simp [hm_ne]
      ring
    · intro x₂
      rw [ite_eq_left rfl, hflux, hflux]
    · have hinner : ∀ x₁, (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ₀ x₁ x₂) = φ₀ x₁ 0 := by
        intro x₁
        have hfn : (fun x₂ ↦ φ₀ x₁ x₂) = fun _ ↦ φ₀ x₁ 0 := funext fun s ↦ by rw [hφ₀_eq, hφ₀_eq]
        rw [hfn, intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [intervalIntegral.integral_congr fun x₁ _ ↦ hinner x₁]
      have hodd : ∀ x₁, φ₀ (-x₁) 0 = -φ₀ x₁ 0 := by
        intro x₁
        rw [hφ₀_eq, hφ₀_eq]
        have ha : 2 * Real.pi * (-x₁) = -(2 * Real.pi * x₁) := by ring
        rw [ha, Real.sin_neg]
        ring
      have hcomp := intervalIntegral.integral_comp_neg (a := -δ / 2) (b := δ / 2) (fun s ↦ φ₀ s 0)
      have hlim : -(δ / 2) = -δ / 2 ∧ -(-δ / 2) = δ / 2 := ⟨by ring, by ring⟩
      rw [hlim.1, hlim.2] at hcomp
      simp_rw [hodd] at hcomp
      rw [intervalIntegral.integral_neg] at hcomp
      linarith
    · intro x₁ _ x₂
      rw [divFlux2D_def, partialCoord_def, ite_eq_left rfl]
      have hF1 : (fun s ↦ layeredRecipCos2D s x₂ * partialX1 φ₀ s x₂) =
          fun s ↦ (layeredTubularMean δ)⁻¹ - layeredRecipCos2D s x₂ := by
        ext s; linarith [hflux s x₂]
      have hF2 : (fun s ↦ layeredRecipCos2D x₁ s * partialX2 φ₀ x₁ s) = fun _ ↦ 0 := by
        ext s; simp [hp2]
      rw [partialX1_def, hF1, partialX2_def, hF2, deriv_const]
      have hd_a : DifferentiableAt ℝ (fun s ↦ layeredRecipCos2D s x₂) x₁ :=
        (((isTubularConductivity_def _ _ _).mp isTubularConductivity_layeredRecipCos2D).2.2.1.comp
          (contDiff_id.prodMk (contDiff_const (c := x₂)))).differentiable one_ne_zero x₁
      have hd_sub : HasDerivAt (fun s ↦ (layeredTubularMean δ)⁻¹ - layeredRecipCos2D s x₂)
          (0 - deriv (fun s ↦ layeredRecipCos2D s x₂) x₁) x₁ :=
        (hasDerivAt_const x₁ (layeredTubularMean δ)⁻¹).sub hd_a.hasDerivAt
      rw [hd_sub.deriv, zero_sub, ← partialX1_def]
      ring
  · change IsTubularCellSolution layeredRecipCos2D δ 1 (layeredTubularCorrector δ 1)
    have hφ₁_eq : layeredTubularCorrector δ 1 = fun _ _ ↦ 0 := by
      ext x₁ x₂; simp [layeredTubularCorrector]
    rw [hφ₁_eq]
    refine (isTubularCellSolution_def _ _ _ _).mpr
      ⟨hδ, contDiff_const, fun _ _ ↦ rfl, fun _ ↦ rfl, fun x₂ ↦ ?_, by simp, fun x₁ _ x₂ ↦ ?_⟩
    · simp [partialX1_def]
    · simp [divFlux2D_def, partialCoord_def, partialX1_def, partialX2_def, layeredRecipCos2D]

theorem isUnitCellPeriodicSolution_layeredUnitCorrector (j : Fin 2) :
    IsUnitCellPeriodicSolution layeredRecipCos2D j (layeredUnitCorrector j) := by
  have hm1 : layeredTubularMean 1 = 2 := by
    simp [layeredTubularMean, Real.sin_pi]
  have hχ_eq : layeredUnitCorrector j = layeredTubularCorrector 1 j := by
    ext x₁ x₂
    fin_cases j
    · simp only [Fin.zero_eta, layeredUnitCorrector, ↓reduceIte, layeredTubularCorrector, hm1]
      field_simp [Real.pi_ne_zero]
      ring
    · simp [layeredUnitCorrector, layeredTubularCorrector]
  refine (isUnitCellPeriodicSolution_def _ _ _).mpr ⟨?_, fun x₁ x₂ ↦ ?_⟩
  · rw [hχ_eq]
    exact isTubularCellSolution_layeredTubularCorrector zero_lt_one j
  · fin_cases j
    · simp only [Fin.zero_eta, layeredUnitCorrector, ↓reduceIte]
      have harg : 2 * Real.pi * (x₁ + 1) = 2 * Real.pi * x₁ + 2 * Real.pi := by ring
      rw [harg, Real.sin_add_two_pi]
    · simp [layeredUnitCorrector]

/-- **Concrete 2D Non-Vacuity Witness (`arxiv-2308.07563`, §3.2)**:
exhibits an explicit smooth $1$-periodic coercive conductivity `a = layeredRecipCos2D`, explicit
unit-cell correctors `χ`, explicit tubular correctors `φ δ` for all `δ > 0`, a non-identically-zero
corrector difference `u` solving `IsTubularDiffSolution` at `δ = 3/2`, and strictly non-zero cell
resonance error `tubularResonanceError a χ (φ (3 / 2)) (3 / 2) ≠ 0`. -/
theorem tubular_nonvacuity_witness :
    IsTubularConductivity layeredRecipCos2D (1 / 3) 1 ∧
      (∀ j : Fin 2, IsUnitCellPeriodicSolution layeredRecipCos2D j (layeredUnitCorrector j)) ∧
      (∀ {δ : ℝ}, 0 < δ → ∀ j : Fin 2,
        IsTubularCellSolution layeredRecipCos2D δ j (layeredTubularCorrector δ j)) ∧
      (let u := tubularCellDiff (layeredTubularCorrector (3 / 2) 0) (layeredUnitCorrector 0)
       IsTubularDiffSolution layeredRecipCos2D (3 / 2)
         (fun x₂ ↦ u (-(3 / 2 : ℝ) / 2) x₂) (fun x₂ ↦ u ((3 / 2 : ℝ) / 2) x₂) u ∧
       u (3 / 4) 0 ≠ 0) ∧
      tubularResonanceError layeredRecipCos2D layeredUnitCorrector
        (layeredTubularCorrector (3 / 2)) (3 / 2) ≠ 0 := by
  have ha := isTubularConductivity_layeredRecipCos2D
  have hχ := isUnitCellPeriodicSolution_layeredUnitCorrector
  have hφ : ∀ {δ : ℝ}, 0 < δ → ∀ j : Fin 2,
      IsTubularCellSolution layeredRecipCos2D δ j (layeredTubularCorrector δ j) :=
    fun hδ j ↦ isTubularCellSolution_layeredTubularCorrector hδ j
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hsin_3pi_2 : Real.sin (Real.pi * (3 / 2)) = -1 := by
    have ha1 : Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
    rw [ha1, Real.sin_add_pi, Real.sin_pi_div_two]
  refine ⟨ha, hχ, hφ, ?_, ?_⟩
  · dsimp only
    refine ⟨tubularCellDiff_solves_bvp ha (hχ 0) (hφ h32 0), ?_⟩
    rw [tubularCellDiff_def]
    have hφ_bd : layeredTubularCorrector (3 / 2) 0 (3 / 4) 0 = 0 := by
      have hper := ((isTubularCellSolution_def _ _ _ _).mp (hφ h32 0)).2.2.2.1 0
      have hl : -(3 / 2 : ℝ) / 2 = -3 / 4 := by ring
      have hr : (3 / 2 : ℝ) / 2 = 3 / 4 := by ring
      rw [hl, hr] at hper
      have hodd : layeredTubularCorrector (3 / 2) 0 (-3 / 4) 0 =
          -layeredTubularCorrector (3 / 2) 0 (3 / 4) 0 := by
        simp only [layeredTubularCorrector, ↓reduceIte]
        have ha2 : 2 * Real.pi * (-3 / 4 : ℝ) = -(2 * Real.pi * (3 / 4)) := by ring
        rw [ha2, Real.sin_neg]
        ring
      linarith
    have hχ_bd : layeredUnitCorrector 0 (3 / 4) 0 = -1 / (4 * Real.pi) := by
      simp only [layeredUnitCorrector, ↓reduceIte]
      have ha2 : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi * (3 / 2) := by ring
      rw [ha2, hsin_3pi_2]
    rw [hφ_bd, hχ_bd]
    have hval : (0 : ℝ) - (-1 / (4 * Real.pi)) = 1 / (4 * Real.pi) := by ring
    rw [hval]
    positivity
  · intro herr
    have h00 := congrFun (congrFun herr 0) 0
    simp only [tubularResonanceError_def, Matrix.sub_apply, Matrix.zero_apply,
      trueHomogenizedTensor2D_def] at h00
    have hρ_val : ∀ {δ : ℝ} (hδ : 0 < δ),
        tubularTensorApprox layeredRecipCos2D (layeredTubularCorrector δ) δ 0 0 =
          (layeredTubularMean δ)⁻¹ := by
      intro δ hδ
      rw [tubularTensorApprox_apply]
      have hcongr : ∀ x₁ ∈ uIcc (-δ / 2) (δ / 2),
          (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if (0 : Fin 2) = 0 then layeredRecipCos2D x₁ x₂ else 0) +
              layeredRecipCos2D x₁ x₂ *
                partialCoord 0 (layeredTubularCorrector δ 0) x₁ x₂)) =
          (layeredTubularMean δ)⁻¹ := by
        intro x₁ _
        have hpt : ∀ x₂,
            (if (0 : Fin 2) = 0 then layeredRecipCos2D x₁ x₂ else 0) +
              layeredRecipCos2D x₁ x₂ *
                partialCoord 0 (layeredTubularCorrector δ 0) x₁ x₂ =
              (layeredTubularMean δ)⁻¹ := by
          intro x₂
          simp only [↓reduceIte, partialCoord_def, partialX1_def]
          have hfn : (fun s ↦ layeredTubularCorrector δ 0 s x₂) = fun s ↦
              (layeredTubularMean δ)⁻¹ *
                (2 * s + Real.sin (2 * Real.pi * s) * (2 * Real.pi)⁻¹) - s := by
            ext s; simp [layeredTubularCorrector, div_eq_mul_inv]
          have hd : HasDerivAt
              (fun s ↦ (layeredTubularMean δ)⁻¹ *
                (2 * s + Real.sin (2 * Real.pi * s) * (2 * Real.pi)⁻¹) - s)
              ((layeredTubularMean δ)⁻¹ *
                (2 * 1 + Real.cos (2 * Real.pi * x₁) * (2 * Real.pi * 1) * (2 * Real.pi)⁻¹) - 1)
              x₁ := by
            have hd_sin := ((Real.hasDerivAt_sin (2 * Real.pi * x₁)).comp x₁
              ((hasDerivAt_id x₁).const_mul (2 * Real.pi))).mul_const (2 * Real.pi)⁻¹
            exact ((((hasDerivAt_id x₁).const_mul 2).add hd_sin).const_mul
              (layeredTubularMean δ)⁻¹).sub (hasDerivAt_id x₁)
          rw [hfn, hd.deriv]
          dsimp only [layeredRecipCos2D]
          have hden_ne : 2 + Real.cos (2 * Real.pi * x₁) ≠ 0 := by
            linarith [Real.neg_one_le_cos (2 * Real.pi * x₁)]
          field_simp [Real.pi_ne_zero, hden_ne]
          ring
        rw [intervalIntegral.integral_congr fun x₂ _ ↦ hpt x₂,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hδ.ne']
      ring
    have hχ_eq1 : layeredUnitCorrector = layeredTubularCorrector 1 := by
      ext j x₁ x₂
      have hm1 : layeredTubularMean 1 = 2 := by simp [layeredTubularMean, Real.sin_pi]
      fin_cases j
      · simp only [Fin.zero_eta, layeredUnitCorrector, ↓reduceIte, layeredTubularCorrector, hm1]
        field_simp [Real.pi_ne_zero]; ring
      · simp [layeredUnitCorrector, layeredTubularCorrector]
    rw [hρ_val h32, hχ_eq1, hρ_val zero_lt_one] at h00
    have hm_eq : layeredTubularMean (3 / 2) = layeredTubularMean 1 :=
      inv_injective (sub_eq_zero.mp h00)
    dsimp only [layeredTubularMean] at hm_eq
    rw [hsin_3pi_2, mul_one, Real.sin_pi, zero_div, add_zero] at hm_eq
    have hneg : -1 / (Real.pi * (3 / 2 : ℝ)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith

/-! ### 2. Counterexample to $1$-periodicity and scalar isotropy of centered $P(\delta)$ -/

/-- **Counterexample to $1$-Periodicity & Scalar Isotropy of Centered $P(\delta)$**
(`two_d_tube_error.tex`, lines 207--212 and 247--250):
for the reflection-symmetric $1$-periodic $C^\infty$ coercive conductivity `a = layeredRecipCos2D`
and its exact unit-cell correctors `χ = layeredUnitCorrector`:
1. $a(-x_1, x_2) = a(x_1, x_2)$ and $a(x_1, -x_2) = a(x_1, x_2)$ (reflection symmetry in both
   coordinates);
2. $P(1/2 + 1) \neq P(1/2)$ (on centered $I_\delta = [-\delta/2, \delta/2] \times [-1/2, 1/2]$,
   $P(\delta)$ has minimal period $2$ rather than $1$);
3. $P(1/2)_{0, 0} \neq P(1/2)_{1, 1}$ ($P(\delta)$ is diagonal rather than a scalar multiple of the
   identity matrix $I_2$). -/
theorem counterexample_centered_primitive_not_one_periodic_and_not_isotropic :
    (∀ x₁ x₂, layeredRecipCos2D (-x₁) x₂ = layeredRecipCos2D x₁ x₂) ∧
      (∀ x₁ x₂, layeredRecipCos2D x₁ (-x₂) = layeredRecipCos2D x₁ x₂) ∧
      tubularPeriodicPrimitive layeredRecipCos2D layeredUnitCorrector (1 / 2 + 1) ≠
        tubularPeriodicPrimitive layeredRecipCos2D layeredUnitCorrector (1 / 2) ∧
      tubularPeriodicPrimitive layeredRecipCos2D layeredUnitCorrector (1 / 2) 0 0 ≠
        tubularPeriodicPrimitive layeredRecipCos2D layeredUnitCorrector (1 / 2) 1 1 := by
  let a := layeredRecipCos2D
  let χ := layeredUnitCorrector
  have hsym1 : ∀ x₁ x₂, a (-x₁) x₂ = a x₁ x₂ := fun x₁ _ ↦ by
    dsimp only [a, layeredRecipCos2D]
    have ha : 2 * Real.pi * (-x₁) = -(2 * Real.pi * x₁) := by ring
    rw [ha, Real.cos_neg]
  have hsym2 : ∀ x₁ x₂, a x₁ (-x₂) = a x₁ x₂ := fun _ _ ↦ rfl
  have hP00 : tubularPeriodicPrimitive a χ (1 / 2) 0 0 = 0 := by
    rw [tubularPeriodicPrimitive_apply]
    have hpt : ∀ x₁ x₂,
        (if (0 : Fin 2) = 0 then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord 0 (χ 0) x₁ x₂ =
          1 / 2 := by
      intro x₁ x₂
      simp only [↓reduceIte, partialCoord_def, partialX1_def]
      have hfn : (fun s ↦ χ 0 s x₂) =
          fun s ↦ Real.sin (2 * Real.pi * s) * (4 * Real.pi)⁻¹ := by
        ext s; simp [χ, layeredUnitCorrector, div_eq_mul_inv]
      have hd : HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * s) * (4 * Real.pi)⁻¹)
          (Real.cos (2 * Real.pi * x₁) * (2 * Real.pi * 1) * (4 * Real.pi)⁻¹) x₁ :=
        ((Real.hasDerivAt_sin (2 * Real.pi * x₁)).comp x₁
          ((hasDerivAt_id x₁).const_mul (2 * Real.pi))).mul_const (4 * Real.pi)⁻¹
      rw [hfn, hd.deriv]
      dsimp only [a, layeredRecipCos2D]
      have hden_ne : 2 + Real.cos (2 * Real.pi * x₁) ≠ 0 := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * x₁)]
      field_simp [Real.pi_ne_zero, hden_ne]
      ring
    have ha00 : trueHomogenizedTensor2D a χ 0 0 = 1 / 2 := by
      rw [trueHomogenizedTensor2D_def, tubularTensorApprox_apply]
      have hinner : ∀ x₁,
          (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if (0 : Fin 2) = 0 then a x₁ x₂ else 0) +
              a x₁ x₂ * partialCoord 0 (χ 0) x₁ x₂)) = 1 / 2 := fun x₁ ↦ by
        rw [intervalIntegral.integral_congr fun x₂ _ ↦ hpt x₁ x₂,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [intervalIntegral.integral_congr fun x₁ _ ↦ hinner x₁,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hfl0 : ∀ x₁ x₂, tubularFluctuation a χ 0 0 x₁ x₂ = 0 := fun x₁ x₂ ↦ by
      rw [tubularFluctuation_def, ha00, hpt x₁ x₂, sub_self]
    simp [hfl0]
  let f : ℝ → ℝ := fun x₁ ↦ (2 + Real.cos (2 * Real.pi * x₁))⁻¹
  have hf_cont : Continuous f :=
    (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).inv₀
      fun x₁ ↦ by
        change 2 + Real.cos (2 * Real.pi * x₁) ≠ 0
        linarith [Real.neg_one_le_cos (2 * Real.pi * x₁)]
  have hf_per : Periodic f 1 := fun x₁ ↦ by
    dsimp only [f]
    have ha : 2 * Real.pi * (x₁ + 1) = 2 * Real.pi * x₁ + 2 * Real.pi := by ring
    rw [ha, Real.cos_add_two_pi]
  let a11 := trueHomogenizedTensor2D a χ 1 1
  have ha11_eq : a11 = ∫ x₁ in (-1 / 4 : ℝ)..(3 / 4), f x₁ := by
    dsimp only [a11]
    rw [trueHomogenizedTensor2D_def, tubularTensorApprox_apply]
    have hinner : ∀ x₁,
        (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
          ((if (1 : Fin 2) = 1 then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord 1 (χ 1) x₁ x₂)) =
          f x₁ := by
      intro x₁
      have h0 : ∀ x₂, partialCoord 1 (χ 1) x₁ x₂ = 0 := fun x₂ ↦ by
        simp [partialCoord_def, partialX2_def, χ, layeredUnitCorrector]
      have hcongr : ∀ x₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          (if (1 : Fin 2) = 1 then a x₁ x₂ else 0) + a x₁ x₂ * partialCoord 1 (χ 1) x₁ x₂ =
            f x₁ := fun x₂ _ ↦ by
        rw [ite_eq_left rfl, h0 x₂, mul_zero, add_zero]
        rfl
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr fun x₁ _ ↦ hinner x₁]
    have hsh := hf_per.intervalIntegral_add_eq (-1 / 2) (-1 / 4)
    have hl1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    have hl2 : (-1 / 4 : ℝ) + 1 = 3 / 4 := by ring
    rw [hl1, hl2] at hsh
    rw [hsh]
    ring
  let p11 : ℝ → ℝ := fun x₁ ↦ f x₁ - a11
  have hp11_cont : Continuous p11 := hf_cont.sub continuous_const
  have hp11_per : Periodic p11 1 := fun x₁ ↦ by dsimp only [p11]; rw [hf_per x₁]
  have hp11_int0 : ∀ c : ℝ, ∫ x₁ in c..(c + 1), p11 x₁ = 0 := by
    intro c
    have hsh := hp11_per.intervalIntegral_add_eq c (-1 / 4)
    have hc : -1 / 4 + (1 : ℝ) = 3 / 4 := by ring
    rw [hc] at hsh
    rw [hsh]
    dsimp only [p11]
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← ha11_eq]
    ring
  have hP11_formula : ∀ δ : ℝ,
      tubularPeriodicPrimitive a χ δ 1 1 = ∫ x₁ in (-δ / 2)..(δ / 2), p11 x₁ := by
    intro δ
    rw [tubularPeriodicPrimitive_apply]
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    have hpt : ∀ x₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        tubularFluctuation a χ 1 1 x₁ x₂ = p11 x₁ := fun x₂ _ ↦ by
      rw [tubularFluctuation_def]
      have h0 : partialCoord 1 (χ 1) x₁ x₂ = 0 := by
        simp [partialCoord_def, partialX2_def, χ, layeredUnitCorrector]
      rw [ite_eq_left rfl, h0, mul_zero, add_zero]
      rfl
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hP11_anti :
      tubularPeriodicPrimitive a χ (1 / 2 + 1) 1 1 =
        -tubularPeriodicPrimitive a χ (1 / 2) 1 1 := by
    rw [hP11_formula, hP11_formula]
    have hl1 : -(1 / 2 + 1 : ℝ) / 2 = -3 / 4 := by ring
    have hr1 : (1 / 2 + 1 : ℝ) / 2 = 3 / 4 := by ring
    have hl2 : -(1 / 2 : ℝ) / 2 = -1 / 4 := by ring
    have hr2 : (1 / 2 : ℝ) / 2 = 1 / 4 := by ring
    rw [hl1, hr1, hl2, hr2]
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hp11_cont.intervalIntegrable (μ := volume) (-3 / 4) (1 / 4))
      (hp11_cont.intervalIntegrable (μ := volume) (1 / 4) (3 / 4))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hp11_cont.intervalIntegrable (μ := volume) (-1 / 4) (1 / 4))
      (hp11_cont.intervalIntegrable (μ := volume) (1 / 4) (3 / 4))
    have hz1 : ∫ x₁ in (-3 / 4 : ℝ)..(1 / 4), p11 x₁ = 0 := by
      have hc : (-3 / 4 : ℝ) + 1 = 1 / 4 := by ring
      rw [← hc]; exact hp11_int0 (-3 / 4)
    have hz2 : ∫ x₁ in (-1 / 4 : ℝ)..(3 / 4), p11 x₁ = 0 := by
      have hc : (-1 / 4 : ℝ) + 1 = 3 / 4 := by ring
      rw [← hc]; exact hp11_int0 (-1 / 4)
    linarith
  have hP11_neg : tubularPeriodicPrimitive a χ (1 / 2) 1 1 < 0 := by
    rw [hP11_formula]
    have hl2 : -(1 / 2 : ℝ) / 2 = -1 / 4 := by ring
    have hr2 : (1 / 2 : ℝ) / 2 = 1 / 4 := by ring
    rw [hl2, hr2]
    dsimp only [p11]
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ha11_eq]
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-1 / 4) (1 / 4))
      (hf_cont.intervalIntegrable (μ := volume) (1 / 4) (3 / 4))
    have hsh_half : (∫ x₁ in (1 / 4 : ℝ)..(3 / 4), f x₁) =
        ∫ x₁ in (-1 / 4 : ℝ)..(1 / 4), (2 - Real.cos (2 * Real.pi * x₁))⁻¹ := by
      have hcomp :=
        intervalIntegral.integral_comp_add_right f (1 / 2 : ℝ) (a := -1 / 4) (b := 1 / 4)
      have hl1 : (-1 / 4 : ℝ) + 1 / 2 = 1 / 4 := by ring
      have hl2 : (1 / 4 : ℝ) + 1 / 2 = 3 / 4 := by ring
      rw [hl1, hl2] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
      dsimp only [f]
      have ha : 2 * Real.pi * (x₁ + 1 / 2) = 2 * Real.pi * x₁ + Real.pi := by ring
      rw [ha, Real.cos_add_pi, ← sub_eq_add_neg]
    have hcomb : (∫ x₁ in (-1 / 4 : ℝ)..(1 / 4), f x₁) -
        (1 / 4 - -1 / 4 : ℝ) * (∫ x₁ in (-1 / 4 : ℝ)..(3 / 4), f x₁) =
        (1 / 2 : ℝ) * ∫ x₁ in (-1 / 4 : ℝ)..(1 / 4),
          (f x₁ - (2 - Real.cos (2 * Real.pi * x₁))⁻¹) := by
      have hf2_cont : Continuous (fun x₁ ↦ (2 - Real.cos (2 * Real.pi * x₁))⁻¹) :=
        (continuous_const.sub
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).inv₀
          fun x₁ ↦ by
            change 2 - Real.cos (2 * Real.pi * x₁) ≠ 0
            linarith [Real.cos_le_one (2 * Real.pi * x₁)]
      rw [← hsp, hsh_half,
        intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
          (hf2_cont.intervalIntegrable _ _)]
      ring
    rw [hcomb]
    let g : ℝ → ℝ := fun x₁ ↦ f x₁ - (2 - Real.cos (2 * Real.pi * x₁))⁻¹
    have hg_cont : Continuous g :=
      hf_cont.sub ((continuous_const.sub
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).inv₀
        fun x₁ ↦ by
          change 2 - Real.cos (2 * Real.pi * x₁) ≠ 0
          linarith [Real.cos_le_one (2 * Real.pi * x₁)])
    have hg_eq : ∀ x₁, g x₁ =
        -(2 * Real.cos (2 * Real.pi * x₁) / (4 - Real.cos (2 * Real.pi * x₁) ^ 2)) := by
      intro x₁
      dsimp only [g, f]
      have hd1 : 2 + Real.cos (2 * Real.pi * x₁) ≠ 0 := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * x₁)]
      have hd2 : 2 - Real.cos (2 * Real.pi * x₁) ≠ 0 := by
        linarith [Real.cos_le_one (2 * Real.pi * x₁)]
      have hd3 : 4 - Real.cos (2 * Real.pi * x₁) ^ 2 ≠ 0 := by
        have hsq : Real.cos (2 * Real.pi * x₁) ^ 2 ≤ 1 := by
          nlinarith [Real.neg_one_le_cos (2 * Real.pi * x₁), Real.cos_le_one (2 * Real.pi * x₁)]
        linarith
      field_simp [hd1, hd2, hd3]
      ring
    let δ₀ : ℝ := 1 / (4 * Real.pi)
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hδ₀_lt : δ₀ < 1 / 4 := by
      dsimp only [δ₀]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.two_le_pi]
    have hg_nonpos : ∀ x₁ ∈ Icc (-1 / 4 : ℝ) (1 / 4), g x₁ ≤ 0 := by
      intro x₁ hx₁
      rw [hg_eq]
      have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * x₁) := by
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · nlinarith [hx₁.1, Real.pi_pos]
        · nlinarith [hx₁.2, Real.pi_pos]
      have hden_pos : 0 < 4 - Real.cos (2 * Real.pi * x₁) ^ 2 := by
        have hsq : Real.cos (2 * Real.pi * x₁) ^ 2 ≤ 1 := by
          nlinarith [Real.neg_one_le_cos (2 * Real.pi * x₁), Real.cos_le_one (2 * Real.pi * x₁)]
        linarith
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg zero_le_two hcos_nn) hden_pos.le)
    have hg_sub_le : ∀ x₁ ∈ Icc (0 : ℝ) δ₀, g x₁ ≤ -1 / 8 := by
      intro x₁ hx₁
      rw [hg_eq]
      have hθ_nn : 0 ≤ 2 * Real.pi * x₁ := mul_nonneg (by positivity) hx₁.1
      have hθ_le : 2 * Real.pi * x₁ ≤ 1 / 2 := by
        have h1 : 2 * Real.pi * x₁ ≤ 2 * Real.pi * δ₀ :=
          mul_le_mul_of_nonneg_left hx₁.2 (by positivity)
        have h2 : 2 * Real.pi * δ₀ = 1 / 2 := by
          dsimp only [δ₀]; field_simp [Real.pi_ne_zero]; ring
        linarith
      have hcos_ge : 1 / 2 ≤ Real.cos (2 * Real.pi * x₁) := by
        linarith [cos_ge_one_sub_of_nonneg hθ_nn]
      have hden_pos : 0 < 4 - Real.cos (2 * Real.pi * x₁) ^ 2 := by
        have hsq : Real.cos (2 * Real.pi * x₁) ^ 2 ≤ 1 := by
          nlinarith [Real.neg_one_le_cos (2 * Real.pi * x₁), Real.cos_le_one (2 * Real.pi * x₁)]
        linarith
      have hden_le : 4 - Real.cos (2 * Real.pi * x₁) ^ 2 ≤ 4 := by nlinarith
      have hdiv_ge : 1 / 8 ≤
          2 * Real.cos (2 * Real.pi * x₁) / (4 - Real.cos (2 * Real.pi * x₁) ^ 2) := by
        rw [le_div_iff₀ hden_pos]
        linarith
      linarith
    have hsp_L := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-1 / 4) 0)
      (hg_cont.intervalIntegrable (μ := volume) 0 δ₀)
    have hsp_R := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.intervalIntegrable (μ := volume) (-1 / 4) 0).trans
        (hg_cont.intervalIntegrable (μ := volume) 0 δ₀))
      (hg_cont.intervalIntegrable (μ := volume) δ₀ (1 / 4))
    have hi_L : (∫ x₁ in (-1 / 4 : ℝ)..0, g x₁) ≤ 0 := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) (a := -1 / 4) (b := 0)
        (by norm_num) (hg_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (0 : ℝ)))
        fun x₁ hx₁ ↦ hg_nonpos x₁ ⟨hx₁.1, by linarith [hx₁.2]⟩
      simpa using hle
    have hi_R : (∫ x₁ in δ₀..(1 / 4), g x₁) ≤ 0 := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) (a := δ₀) (b := 1 / 4)
        hδ₀_lt.le (hg_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (0 : ℝ)))
        fun x₁ hx₁ ↦ hg_nonpos x₁ ⟨by linarith [hx₁.1, hδ₀_pos], hx₁.2⟩
      simpa using hle
    have hi_M : (∫ x₁ in (0 : ℝ)..δ₀, g x₁) ≤ -(δ₀ / 8) := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := δ₀) hδ₀_pos.le
        (hg_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (-1 / 8 : ℝ))) hg_sub_le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      linarith
    have htot_neg : (∫ x₁ in (-1 / 4 : ℝ)..(1 / 4), g x₁) < 0 := by
      linarith [hsp_L, hsp_R, hi_L, hi_R, hi_M, hδ₀_pos]
    linarith
  refine ⟨hsym1, hsym2, ?_, ?_⟩
  · intro heq
    have h11 := congrFun (congrFun heq 1) 1
    linarith [hP11_anti, hP11_neg, h11]
  · rw [hP00]
    exact hP11_neg.ne'

/-! ### 3. Counterexample to off-diagonal vanishing without reflection symmetry -/

/-- Oblique $1$-periodic smooth coercive isotropic conductivity
$a(x_1, x_2) = (2 + \cos(2\pi(x_1 + x_2)))^{-1} \in [1/3, 1]$. -/
noncomputable def obliqueRecipCos2D (x₁ x₂ : ℝ) : ℝ :=
  (2 + Real.cos (2 * Real.pi * (x₁ + x₂)))⁻¹

/-- Exact unit-cell periodic correctors $\chi_j(x_1, x_2) = \frac{\sin(2\pi(x_1 + x_2))}{8\pi}$
for `obliqueRecipCos2D`. -/
noncomputable def obliqueUnitCorrector (_ : Fin 2) (x₁ x₂ : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * (x₁ + x₂)) / (8 * Real.pi)

/-- **Counterexample to Off-Diagonal Vanishing Without Reflection Symmetry**
(`two_d_tube_error.tex`, lines 215--217):
for the oblique $1$-periodic $C^\infty$ coercive scalar conductivity `a = obliqueRecipCos2D` and
its exact unit-cell periodic correctors `χ = obliqueUnitCorrector`, the unit-cell homogenized
tensor $\overline{a}$ satisfies $\overline{a}_{0, 1} < 0$ and $\overline{a}_{1, 0} < 0$ (hence
both off-diagonal entries are non-zero, showing that isotropy of $a(x_1, x_2) I_2$ alone does not
imply $\overline{a}_{0, 1} = \overline{a}_{1, 0} = 0$). -/
theorem counterexample_isotropic_offdiag_homogenized_nonzero :
    IsTubularConductivity obliqueRecipCos2D (1 / 3) 1 ∧
      (∀ j : Fin 2, IsUnitCellPeriodicSolution obliqueRecipCos2D j (obliqueUnitCorrector j)) ∧
      trueHomogenizedTensor2D obliqueRecipCos2D obliqueUnitCorrector 0 1 ≠ 0 ∧
      trueHomogenizedTensor2D obliqueRecipCos2D obliqueUnitCorrector 1 0 ≠ 0 := by
  let a := obliqueRecipCos2D
  let χ := obliqueUnitCorrector
  have hden_ge : ∀ x₁ x₂ : ℝ, 1 ≤ 2 + Real.cos (2 * Real.pi * (x₁ + x₂)) := fun x₁ x₂ ↦ by
    linarith [Real.neg_one_le_cos (2 * Real.pi * (x₁ + x₂))]
  have hden_le : ∀ x₁ x₂ : ℝ, 2 + Real.cos (2 * Real.pi * (x₁ + x₂)) ≤ 3 := fun x₁ x₂ ↦ by
    linarith [Real.cos_le_one (2 * Real.pi * (x₁ + x₂))]
  have ha_cd2 : ContDiff ℝ 2 (Function.uncurry a) := by
    have hden_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 2 + Real.cos (2 * Real.pi * (p.1 + p.2))) :=
      contDiff_const.add
        (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_fst.add contDiff_snd)))
    exact hden_cd.inv fun p ↦ by linarith [hden_ge p.1 p.2]
  have ha_cond : IsTubularConductivity a (1 / 3) 1 := by
    refine (isTubularConductivity_def _ _ _).mpr
      ⟨by norm_num, by norm_num, ha_cd2.of_le one_le_two, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_,
        fun x₁ x₂ ↦ ?_⟩
    · dsimp only [a, obliqueRecipCos2D]
      have harg : 2 * Real.pi * (x₁ + 1 + x₂) = 2 * Real.pi * (x₁ + x₂) + 2 * Real.pi := by ring
      rw [harg, Real.cos_add_two_pi]
    · dsimp only [a, obliqueRecipCos2D]
      have harg : 2 * Real.pi * (x₁ + (x₂ + 1)) = 2 * Real.pi * (x₁ + x₂) + 2 * Real.pi := by ring
      rw [harg, Real.cos_add_two_pi]
    · dsimp only [a, obliqueRecipCos2D]
      have hd_pos : 0 < 2 + Real.cos (2 * Real.pi * (x₁ + x₂)) := by linarith [hden_ge x₁ x₂]
      exact ⟨by rw [one_div]; exact inv_anti₀ hd_pos (hden_le x₁ x₂),
        by simpa using inv_anti₀ zero_lt_one (hden_ge x₁ x₂)⟩
  have hp1_χ : ∀ (j : Fin 2) (x₁ x₂ : ℝ),
      partialX1 (χ j) x₁ x₂ = (1 / 4 : ℝ) * Real.cos (2 * Real.pi * (x₁ + x₂)) := by
    intro j x₁ x₂
    rw [partialX1_def]
    have hfn : (fun s ↦ χ j s x₂) =
        fun s ↦ Real.sin (2 * Real.pi * (s + x₂)) * (8 * Real.pi)⁻¹ := by
      ext s; simp [χ, obliqueUnitCorrector, div_eq_mul_inv]
    rw [hfn]
    have hd := ((Real.hasDerivAt_sin (2 * Real.pi * (x₁ + x₂))).comp x₁
      (((hasDerivAt_id x₁).add_const x₂).const_mul (2 * Real.pi))).mul_const (8 * Real.pi)⁻¹
    refine (hd.congr_deriv ?_).deriv
    field_simp [Real.pi_ne_zero]
    ring
  have hp2_χ : ∀ (j : Fin 2) (x₁ x₂ : ℝ),
      partialX2 (χ j) x₁ x₂ = (1 / 4 : ℝ) * Real.cos (2 * Real.pi * (x₁ + x₂)) := by
    intro j x₁ x₂
    rw [partialX2_def]
    have hfn : (fun s ↦ χ j x₁ s) =
        fun s ↦ Real.sin (2 * Real.pi * (x₁ + s)) * (8 * Real.pi)⁻¹ := by
      ext s; simp [χ, obliqueUnitCorrector, div_eq_mul_inv]
    rw [hfn]
    have hd := ((Real.hasDerivAt_sin (2 * Real.pi * (x₁ + x₂))).comp x₂
      (((hasDerivAt_id x₂).const_add x₁).const_mul (2 * Real.pi))).mul_const (8 * Real.pi)⁻¹
    refine (hd.congr_deriv ?_).deriv
    field_simp [Real.pi_ne_zero]
    ring
  have ha_flux_χ : ∀ (j : Fin 2) (x₁ x₂ : ℝ),
      a x₁ x₂ * ((1 / 4 : ℝ) * Real.cos (2 * Real.pi * (x₁ + x₂))) =
        1 / 4 - (1 / 2 : ℝ) * a x₁ x₂ := by
    intro _ x₁ x₂
    dsimp only [a, obliqueRecipCos2D]
    have hd_ne : 2 + Real.cos (2 * Real.pi * (x₁ + x₂)) ≠ 0 := by linarith [hden_ge x₁ x₂]
    field_simp [hd_ne]
    ring
  have hp_a_eq : ∀ x₁ x₂ : ℝ, partialX1 a x₁ x₂ = partialX2 a x₁ x₂ := by
    intro x₁ x₂
    have hden_ne : 2 + Real.cos (2 * Real.pi * (x₁ + x₂)) ≠ 0 := by linarith [hden_ge x₁ x₂]
    have hd1 : HasDerivAt (fun s ↦ a s x₂)
        (2 * Real.pi * Real.sin (2 * Real.pi * (x₁ + x₂)) /
          (2 + Real.cos (2 * Real.pi * (x₁ + x₂))) ^ 2) x₁ := by
      have hc := ((Real.hasDerivAt_cos (2 * Real.pi * (x₁ + x₂))).comp x₁
        (((hasDerivAt_id x₁).add_const x₂).const_mul (2 * Real.pi))).const_add 2
      exact (hc.inv hden_ne).congr_deriv (by simp only [Function.comp_apply, id_eq]; ring)
    have hd2 : HasDerivAt (fun s ↦ a x₁ s)
        (2 * Real.pi * Real.sin (2 * Real.pi * (x₁ + x₂)) /
          (2 + Real.cos (2 * Real.pi * (x₁ + x₂))) ^ 2) x₂ := by
      have hc := ((Real.hasDerivAt_cos (2 * Real.pi * (x₁ + x₂))).comp x₂
        (((hasDerivAt_id x₂).const_add x₁).const_mul (2 * Real.pi))).const_add 2
      exact (hc.inv hden_ne).congr_deriv (by simp only [Function.comp_apply, id_eq]; ring)
    rw [partialX1_def, partialX2_def, hd1.deriv, hd2.deriv]
  have hχ_sol : ∀ j : Fin 2, IsUnitCellPeriodicSolution a j (χ j) := by
    intro j
    have hcd : ContDiff ℝ 2 (Function.uncurry (χ j)) := by
      have hfn : Function.uncurry (χ j) = fun p : ℝ × ℝ ↦
          Real.sin (2 * Real.pi * (p.1 + p.2)) * (8 * Real.pi)⁻¹ := by
        ext ⟨x₁, x₂⟩; simp [χ, obliqueUnitCorrector, div_eq_mul_inv]
      rw [hfn]
      exact (Real.contDiff_sin.comp
        (contDiff_const.mul (contDiff_fst.add contDiff_snd))).mul contDiff_const
    have hper1 : ∀ x₁ x₂, χ j (x₁ + 1) x₂ = χ j x₁ x₂ := fun x₁ x₂ ↦ by
      dsimp only [χ, obliqueUnitCorrector]
      have harg : 2 * Real.pi * (x₁ + 1 + x₂) = 2 * Real.pi * (x₁ + x₂) + 2 * Real.pi := by ring
      rw [harg, Real.sin_add_two_pi]
    have hper2 : ∀ x₁ x₂, χ j x₁ (x₂ + 1) = χ j x₁ x₂ := fun x₁ x₂ ↦ by
      dsimp only [χ, obliqueUnitCorrector]
      have harg : 2 * Real.pi * (x₁ + (x₂ + 1)) = 2 * Real.pi * (x₁ + x₂) + 2 * Real.pi := by ring
      rw [harg, Real.sin_add_two_pi]
    refine (isUnitCellPeriodicSolution_def _ _ _).mpr
      ⟨(isTubularCellSolution_def _ _ _ _).mpr
        ⟨zero_lt_one, hcd, hper2, ?_, ?_, ?_, ?_⟩, hper1⟩
    · intro x₂
      have h12 : (1 : ℝ) / 2 = -1 / 2 + 1 := by ring
      rw [h12, hper1 (-1 / 2) x₂]
    · intro x₂
      have h12 : (1 : ℝ) / 2 = -1 / 2 + 1 := by ring
      have hp1_s : partialX1 (χ j) (1 / 2) x₂ = partialX1 (χ j) (-1 / 2) x₂ := by
        rw [hp1_χ, hp1_χ, h12]
        have ha1 : 2 * Real.pi * (-1 / 2 + 1 + x₂) =
            2 * Real.pi * (-1 / 2 + x₂) + 2 * Real.pi := by ring
        rw [ha1, Real.cos_add_two_pi]
      have ha_s : a (1 / 2) x₂ = a (-1 / 2) x₂ := by
        rw [h12]; exact ((isTubularConductivity_def _ _ _).mp ha_cond).2.2.2.1 (-1 / 2) x₂
      rw [hp1_s, ha_s]
    · have hinner0 : ∀ x₁, ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), χ j x₁ x₂ = 0 := by
        intro x₁
        have hd_ant : ∀ x₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
            HasDerivAt (fun s ↦ -Real.cos (2 * Real.pi * (x₁ + s)) / (16 * Real.pi ^ 2))
              (χ j x₁ x₂) x₂ := by
          intro x₂ _
          have hc := ((Real.hasDerivAt_cos (2 * Real.pi * (x₁ + x₂))).comp x₂
            (((hasDerivAt_id x₂).const_add x₁).const_mul (2 * Real.pi))).neg.div_const
            (16 * Real.pi ^ 2)
          refine hc.congr_deriv ?_
          dsimp only [χ, obliqueUnitCorrector]
          field_simp [Real.pi_ne_zero]
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant
          ((hcd.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        rw [hftc]
        have ha1 : 2 * Real.pi * (x₁ + 1 / 2) = 2 * Real.pi * (x₁ + -1 / 2) + 2 * Real.pi := by
          ring
        rw [ha1, Real.cos_add_two_pi, sub_self]
      rw [intervalIntegral.integral_congr fun x₁ _ ↦ hinner0 x₁, intervalIntegral.integral_zero]
    · intro x₁ _ x₂
      rw [divFlux2D_def, partialCoord_def]
      have hF1 : (fun s ↦ a s x₂ * partialX1 (χ j) s x₂) =
          fun s ↦ 1 / 4 - (1 / 2 : ℝ) * a s x₂ := by
        ext s; rw [hp1_χ, ha_flux_χ j]
      have hF2 : (fun s ↦ a x₁ s * partialX2 (χ j) x₁ s) =
          fun s ↦ 1 / 4 - (1 / 2 : ℝ) * a x₁ s := by
        ext s; rw [hp2_χ, ha_flux_χ j]
      rw [partialX1_def, hF1, partialX2_def, hF2]
      have hd1 : HasDerivAt (fun s ↦ 1 / 4 - (1 / 2 : ℝ) * a s x₂)
          (0 - 1 / 2 * partialX1 a x₁ x₂) x₁ :=
        (hasDerivAt_const x₁ (1 / 4 : ℝ)).sub
          ((hasDerivAt_partialX1 ha_cd2 (by norm_num) x₁ x₂).const_mul (1 / 2))
      have hd2 : HasDerivAt (fun s ↦ 1 / 4 - (1 / 2 : ℝ) * a x₁ s)
          (0 - 1 / 2 * partialX2 a x₁ x₂) x₂ :=
        (hasDerivAt_const x₂ (1 / 4 : ℝ)).sub
          ((hasDerivAt_partialX2 ha_cd2 (by norm_num) x₁ x₂).const_mul (1 / 2))
      rw [hd1.deriv, hd2.deriv]
      split_ifs
      · linarith [hp_a_eq x₁ x₂]
      · linarith [hp_a_eq x₁ x₂]
  let w : ℝ → ℝ := fun u ↦ Real.cos (2 * Real.pi * u) / (4 * (2 + Real.cos (2 * Real.pi * u)))
  have hw_cont : Continuous w :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div
      (continuous_const.mul (continuous_const.add
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      fun u ↦ by
        change 4 * (2 + Real.cos (2 * Real.pi * u)) ≠ 0
        exact mul_ne_zero (by norm_num) (by linarith [Real.neg_one_le_cos (2 * Real.pi * u)])
  have hw_per : Periodic w 1 := fun u ↦ by
    dsimp only [w]
    have ha : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
    rw [ha, Real.cos_add_two_pi]
  have hw_int_neg : ∫ u in (0 : ℝ)..1, w u < 0 := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hw_cont.intervalIntegrable (μ := volume) (1 / 2) 1)
    have hsh : (∫ u in (1 / 2 : ℝ)..1, w u) = ∫ u in (0 : ℝ)..(1 / 2), w (u + 1 / 2) := by
      have hcomp := intervalIntegral.integral_comp_add_right w (1 / 2 : ℝ) (a := 0) (b := 1 / 2)
      have hl1 : (0 : ℝ) + 1 / 2 = 1 / 2 := by ring
      have hl2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
      rw [hl1, hl2] at hcomp
      exact hcomp.symm
    let q : ℝ → ℝ := fun u ↦
      -(Real.cos (2 * Real.pi * u) ^ 2 / (2 * (4 - Real.cos (2 * Real.pi * u) ^ 2)))
    have hq_cont : Continuous q :=
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).div
        (continuous_const.mul (continuous_const.sub
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)))
        fun u ↦ by
          change 2 * (4 - Real.cos (2 * Real.pi * u) ^ 2) ≠ 0
          have hsq : Real.cos (2 * Real.pi * u) ^ 2 ≤ 1 := by
            nlinarith [Real.neg_one_le_cos (2 * Real.pi * u), Real.cos_le_one (2 * Real.pi * u)]
          exact mul_ne_zero two_ne_zero (by linarith)).neg
    have hpair : ∀ u : ℝ, w u + w (u + 1 / 2) = q u := by
      intro u
      dsimp only [w, q]
      have ha : 2 * Real.pi * (u + 1 / 2) = 2 * Real.pi * u + Real.pi := by ring
      rw [ha, Real.cos_add_pi, ← sub_eq_add_neg]
      have hd1 : 2 + Real.cos (2 * Real.pi * u) ≠ 0 := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * u)]
      have hd2 : 2 - Real.cos (2 * Real.pi * u) ≠ 0 := by
        linarith [Real.cos_le_one (2 * Real.pi * u)]
      have hd3 : 4 - Real.cos (2 * Real.pi * u) ^ 2 ≠ 0 := by
        have hsq : Real.cos (2 * Real.pi * u) ^ 2 ≤ 1 := by
          nlinarith [Real.neg_one_le_cos (2 * Real.pi * u), Real.cos_le_one (2 * Real.pi * u)]
        linarith
      field_simp [hd1, hd2, hd3]
      ring
    have htot_eq : (∫ u in (0 : ℝ)..1, w u) = ∫ u in (0 : ℝ)..(1 / 2), q u := by
      have hi2 : IntervalIntegrable (fun u ↦ w (u + 1 / 2)) volume 0 (1 / 2) :=
        (hw_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
      rw [← hsp, hsh, ← intervalIntegral.integral_add (hw_cont.intervalIntegrable _ _) hi2]
      exact intervalIntegral.integral_congr fun u _ ↦ hpair u
    rw [htot_eq]
    let δ₀ : ℝ := 1 / (4 * Real.pi)
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hδ₀_lt : δ₀ < 1 / 2 := by
      dsimp only [δ₀]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.two_le_pi]
    have hq_nonpos : ∀ u : ℝ, q u ≤ 0 := fun u ↦ by
      dsimp only [q]
      have hden : 0 < 2 * (4 - Real.cos (2 * Real.pi * u) ^ 2) := by
        have hsq : Real.cos (2 * Real.pi * u) ^ 2 ≤ 1 := by
          nlinarith [Real.neg_one_le_cos (2 * Real.pi * u), Real.cos_le_one (2 * Real.pi * u)]
        linarith
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hden.le)
    have hq_sub_le : ∀ u ∈ Icc (0 : ℝ) δ₀, q u ≤ -1 / 32 := by
      intro u hu
      dsimp only [q]
      have hθ_nn : 0 ≤ 2 * Real.pi * u := mul_nonneg (by positivity) hu.1
      have hθ_le : 2 * Real.pi * u ≤ 1 / 2 := by
        have h1 : 2 * Real.pi * u ≤ 2 * Real.pi * δ₀ :=
          mul_le_mul_of_nonneg_left hu.2 (by positivity)
        have h2 : 2 * Real.pi * δ₀ = 1 / 2 := by
          dsimp only [δ₀]; field_simp [Real.pi_ne_zero]; ring
        linarith
      have hcos_ge : 1 / 2 ≤ Real.cos (2 * Real.pi * u) := by
        linarith [cos_ge_one_sub_of_nonneg hθ_nn]
      have hsq_ge : 1 / 4 ≤ Real.cos (2 * Real.pi * u) ^ 2 := by nlinarith
      have hden_pos : 0 < 2 * (4 - Real.cos (2 * Real.pi * u) ^ 2) := by
        have hsq : Real.cos (2 * Real.pi * u) ^ 2 ≤ 1 := by
          nlinarith [Real.neg_one_le_cos (2 * Real.pi * u), Real.cos_le_one (2 * Real.pi * u)]
        linarith
      have hden_le : 2 * (4 - Real.cos (2 * Real.pi * u) ^ 2) ≤ 8 := by nlinarith
      have hdiv_ge : 1 / 32 ≤
          Real.cos (2 * Real.pi * u) ^ 2 / (2 * (4 - Real.cos (2 * Real.pi * u) ^ 2)) := by
        rw [le_div_iff₀ hden_pos]
        linarith
      linarith
    have hsp_q := intervalIntegral.integral_add_adjacent_intervals
      (hq_cont.intervalIntegrable (μ := volume) 0 δ₀)
      (hq_cont.intervalIntegrable (μ := volume) δ₀ (1 / 2))
    have hi_M : (∫ u in (0 : ℝ)..δ₀, q u) ≤ -(δ₀ / 32) := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := δ₀) hδ₀_pos.le
        (hq_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (-1 / 32 : ℝ))) hq_sub_le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      linarith
    have hi_R : (∫ u in δ₀..(1 / 2), q u) ≤ 0 := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) (a := δ₀) (b := 1 / 2)
        hδ₀_lt.le (hq_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (0 : ℝ)))
        fun u _ ↦ hq_nonpos u
      simpa using hle
    linarith [hsp_q, hi_M, hi_R, hδ₀_pos]
  have hoff_eq :
      trueHomogenizedTensor2D a χ 0 1 = (∫ u in (0 : ℝ)..1, w u) ∧
      trueHomogenizedTensor2D a χ 1 0 = (∫ u in (0 : ℝ)..1, w u) := by
    have hslice : ∀ x₁ : ℝ,
        (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), w (x₁ + x₂)) = ∫ u in (0 : ℝ)..1, w u := by
      intro x₁
      have hcomp := intervalIntegral.integral_comp_add_left w x₁ (a := -1 / 2) (b := 1 / 2)
      rw [hcomp]
      have hsh := hw_per.intervalIntegral_add_eq (x₁ + -1 / 2) 0
      have h1 : x₁ + -1 / 2 + 1 = x₁ + 1 / 2 := by ring
      rw [h1, zero_add] at hsh
      exact hsh
    have hpt_w : ∀ x₁ x₂ : ℝ,
        a x₁ x₂ * ((1 / 4 : ℝ) * Real.cos (2 * Real.pi * (x₁ + x₂))) = w (x₁ + x₂) := by
      intro x₁ x₂
      dsimp only [a, obliqueRecipCos2D, w]
      have hd : 2 + Real.cos (2 * Real.pi * (x₁ + x₂)) ≠ 0 := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * (x₁ + x₂))]
      field_simp [hd]
    constructor
    · rw [trueHomogenizedTensor2D_def, tubularTensorApprox_apply]
      have hinner : ∀ x₁,
          (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if (0 : Fin 2) = 1 then a x₁ x₂ else 0) +
              a x₁ x₂ * partialCoord 0 (χ 1) x₁ x₂)) = ∫ u in (0 : ℝ)..1, w u := fun x₁ ↦ by
        have hcongr : ∀ x₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
            (if (0 : Fin 2) = 1 then a x₁ x₂ else 0) +
              a x₁ x₂ * partialCoord 0 (χ 1) x₁ x₂ = w (x₁ + x₂) := fun x₂ _ ↦ by
          rw [ite_eq_right (by decide), zero_add, partialCoord_def, ite_eq_left rfl, hp1_χ, hpt_w]
        rw [intervalIntegral.integral_congr hcongr, hslice]
      rw [intervalIntegral.integral_congr fun x₁ _ ↦ hinner x₁,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    · rw [trueHomogenizedTensor2D_def, tubularTensorApprox_apply]
      have hinner : ∀ x₁,
          (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((if (1 : Fin 2) = 0 then a x₁ x₂ else 0) +
              a x₁ x₂ * partialCoord 1 (χ 0) x₁ x₂)) = ∫ u in (0 : ℝ)..1, w u := fun x₁ ↦ by
        have hcongr : ∀ x₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
            (if (1 : Fin 2) = 0 then a x₁ x₂ else 0) +
              a x₁ x₂ * partialCoord 1 (χ 0) x₁ x₂ = w (x₁ + x₂) := fun x₂ _ ↦ by
          rw [ite_eq_right (by decide), zero_add, partialCoord_def, ite_eq_right (by decide),
            hp2_χ, hpt_w]
        rw [intervalIntegral.integral_congr hcongr, hslice]
      rw [intervalIntegral.integral_congr fun x₁ _ ↦ hinner x₁,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
  exact ⟨ha_cond, hχ_sol, by rw [hoff_eq.1]; exact hw_int_neg.ne,
    by rw [hoff_eq.2]; exact hw_int_neg.ne⟩

/-! ### 4. Counterexample to mode decoupling & harmonicity in Theorem 3.5 (`\eqref{eq:psi_bvp}`) -/

private noncomputable def hcosh (u : ℝ) : ℝ := (Real.exp u + Real.exp (-u)) / 2
private noncomputable def hsinh (u : ℝ) : ℝ := (Real.exp u - Real.exp (-u)) / 2

private theorem hcosh_pos (u : ℝ) : 0 < hcosh u := by
  dsimp only [hcosh]
  linarith [Real.exp_pos u, Real.exp_pos (-u)]

private theorem hcosh_neg (u : ℝ) : hcosh (-u) = hcosh u := by
  dsimp only [hcosh]
  rw [neg_neg, add_comm]

private theorem hsinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < hsinh u := by
  dsimp only [hsinh]
  have hlt : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

private theorem hasDerivAt_hcosh (u : ℝ) : HasDerivAt hcosh (hsinh u) u := by
  dsimp only [hcosh, hsinh]
  exact (((Real.hasDerivAt_exp u).add
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg)).div_const 2).congr_deriv (by ring)

private theorem hasDerivAt_hsinh (u : ℝ) : HasDerivAt hsinh (hcosh u) u := by
  dsimp only [hcosh, hsinh]
  exact (((Real.hasDerivAt_exp u).sub
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg)).div_const 2).congr_deriv (by ring)

private theorem contDiff_hcosh {n : WithTop ℕ∞} : ContDiff ℝ n hcosh :=
  (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

/-- Smooth $1$-periodic coercive $x_2$-dependent conductivity slice
$a_2(x_2) = \frac{5 + \cos(2\pi x_2)}{5 + 4\cos(2\pi x_2)} \in [4/9, 6]$. -/
noncomputable def unsepSliceConductivity (x₂ : ℝ) : ℝ :=
  (5 + Real.cos (2 * Real.pi * x₂)) / (5 + 4 * Real.cos (2 * Real.pi * x₂))

/-- Exact zero-mean $1$-periodic Sturm–Liouville eigenfunction
$\varphi(x_2) = 5\cos(2\pi x_2) + \cos(4\pi x_2)$ solving $-(a_2 \varphi')' = 4\pi^2 \varphi$. -/
noncomputable def unsepEigenmode (x₂ : ℝ) : ℝ :=
  5 * Real.cos (2 * Real.pi * x₂) + Real.cos (4 * Real.pi * x₂)

/-- Unique solution $\psi(x_1, x_2) = \frac{\cosh(\kappa(x_2) x_1)}{\cosh(\kappa(x_2)/2)}
\varphi(x_2)$ ($\kappa(x_2) = 2\pi / \sqrt{a_2(x_2)}$) of the $x_2$-parameterized mode BVP
`\eqref{eq:psi_bvp}` on $I_1 = [-1/2, 1/2]^2$ with boundary values $\varphi(x_2)$. -/
noncomputable def unsepModeSolution (x₁ x₂ : ℝ) : ℝ :=
  (hcosh ((2 * Real.pi / √(unsepSliceConductivity x₂)) * x₁) /
    hcosh (Real.pi / √(unsepSliceConductivity x₂))) * unsepEigenmode x₂

/-- **Counterexample to Unseparated Sturm–Liouville Mode Harmonicity in Theorem 3.5**
(`two_d_tube_error.tex`, lines 129--138, `\eqref{eq:psi_bvp}`):
for the $1$-periodic $C^\infty$ coercive conductivity $a(x_1, x_2) = a_2(x_2) =
\frac{5 + \cos(2\pi x_2)}{5 + 4\cos(2\pi x_2)}$:
1. $\varphi = \text{unsepEigenmode}$ is a smooth zero-mean $1$-periodic eigenfunction of the
   unweighted Sturm–Liouville operator $-\partial_{x_2}(a \partial_{x_2} \varphi) = 4\pi^2 \varphi$
   with positive eigenvalue $\lambda = 4\pi^2 > 0$;
2. $\psi = \text{unsepModeSolution}$ is $C^2$, $1$-periodic in $x_2$, and for every $x_2 \in
   \mathbb{R}$ solves `IsModeBVPSolution` (`\eqref{eq:psi_bvp}`) on $[-1/2, 1/2]$ with boundary
   traces $\beta_-(x_2) = \beta_+(x_2) = \varphi(x_2)$;
3. yet $-\nabla \cdot (a \nabla \psi)(0, 0) \neq 0$, and by `modeBVPSolution_unique` **no** $C^2$
   family solving `\eqref{eq:psi_bvp}` with boundary values $\varphi(x_2)$ satisfies
   $-\nabla \cdot (a \nabla u) = 0$ on $I_1$. -/
theorem counterexample_unseparated_mode_bvp_not_harmonic :
    let a : ℝ → ℝ → ℝ := fun _ x₂ ↦ unsepSliceConductivity x₂
    let lam : ℝ → ℝ := fun _ ↦ 4 * Real.pi ^ 2
    IsTubularConductivity a (4 / 9) 6 ∧
      ContDiff ℝ 2 unsepEigenmode ∧
      Periodic unsepEigenmode 1 ∧
      (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), unsepEigenmode x₂) = 0 ∧
      (∀ x₂ : ℝ,
        -deriv (fun s ↦ unsepSliceConductivity s * deriv unsepEigenmode s) x₂ =
          4 * Real.pi ^ 2 * unsepEigenmode x₂) ∧
      ContDiff ℝ 2 (Function.uncurry unsepModeSolution) ∧
      (∀ x₁ x₂ : ℝ, unsepModeSolution x₁ (x₂ + 1) = unsepModeSolution x₁ x₂) ∧
      (∀ x₂ : ℝ,
        IsModeBVPSolution (fun _ ↦ unsepSliceConductivity x₂) lam 1
          (unsepEigenmode x₂) (unsepEigenmode x₂) (fun x₁ ↦ unsepModeSolution x₁ x₂)) ∧
      -divFlux2D a unsepModeSolution 0 0 ≠ 0 ∧
      (∀ u : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry u) →
        (∀ x₂ : ℝ,
          IsModeBVPSolution (fun _ ↦ unsepSliceConductivity x₂) lam 1
            (unsepEigenmode x₂) (unsepEigenmode x₂) (fun x₁ ↦ u x₁ x₂)) →
        -divFlux2D a u 0 0 ≠ 0) := by
  intro a lam
  have hden_ge : ∀ s : ℝ, 1 ≤ 5 + 4 * Real.cos (2 * Real.pi * s) := fun s ↦ by
    linarith [Real.neg_one_le_cos (2 * Real.pi * s)]
  have hden_le : ∀ s : ℝ, 5 + 4 * Real.cos (2 * Real.pi * s) ≤ 9 := fun s ↦ by
    linarith [Real.cos_le_one (2 * Real.pi * s)]
  have hnum_ge : ∀ s : ℝ, 4 ≤ 5 + Real.cos (2 * Real.pi * s) := fun s ↦ by
    linarith [Real.neg_one_le_cos (2 * Real.pi * s)]
  have hnum_le : ∀ s : ℝ, 5 + Real.cos (2 * Real.pi * s) ≤ 6 := fun s ↦ by
    linarith [Real.cos_le_one (2 * Real.pi * s)]
  have ha₂_bounds : ∀ s : ℝ, 4 / 9 ≤ unsepSliceConductivity s ∧ unsepSliceConductivity s ≤ 6 := by
    intro s
    dsimp only [unsepSliceConductivity]
    have hd_pos : 0 < 5 + 4 * Real.cos (2 * Real.pi * s) := by linarith [hden_ge s]
    exact ⟨by rw [div_le_div_iff₀ (by norm_num) hd_pos]; linarith [hnum_ge s, hden_le s],
      by rw [div_le_iff₀ hd_pos]; linarith [hnum_le s, hden_ge s]⟩
  have ha₂_pos : ∀ s : ℝ, 0 < unsepSliceConductivity s := fun s ↦
    lt_of_lt_of_le (by norm_num) (ha₂_bounds s).1
  have ha₂_cd : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n unsepSliceConductivity := fun {n} ↦
    (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div
      (contDiff_const.add (contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))
      fun s ↦ by linarith [hden_ge s]
  have ha₂_per : Periodic unsepSliceConductivity 1 := fun s ↦ by
    dsimp only [unsepSliceConductivity]
    have ha1 : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
    rw [ha1, Real.cos_add_two_pi]
  have ha_cond : IsTubularConductivity a (4 / 9) 6 :=
    (isTubularConductivity_def _ _ _).mpr
      ⟨by norm_num, by norm_num, ha₂_cd.comp contDiff_snd, fun _ _ ↦ rfl,
        fun _ x₂ ↦ ha₂_per x₂, fun _ x₂ ↦ ha₂_bounds x₂⟩
  have hφ_cd : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n unsepEigenmode := fun {n} ↦
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hφ_per : Periodic unsepEigenmode 1 := fun s ↦ by
    dsimp only [unsepEigenmode]
    have ha1 : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
    have ha2 : 4 * Real.pi * (s + 1) = 4 * Real.pi * s + (2 : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [ha1, ha2, Real.cos_add_two_pi, Real.cos_add_nat_mul_two_pi]
  have hφ_mean : (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), unsepEigenmode x₂) = 0 := by
    let F : ℝ → ℝ := fun s ↦
      5 * Real.sin (2 * Real.pi * s) / (2 * Real.pi) +
        Real.sin (4 * Real.pi * s) / (4 * Real.pi)
    have hF_d : ∀ s ∈ uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt F (unsepEigenmode s) s := by
      intro s _
      have hd1 := (((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s
        ((hasDerivAt_id s).const_mul (2 * Real.pi))).const_mul 5).div_const (2 * Real.pi)
      have hd2 := ((Real.hasDerivAt_sin (4 * Real.pi * s)).comp s
        ((hasDerivAt_id s).const_mul (4 * Real.pi))).div_const (4 * Real.pi)
      refine (hd1.add hd2).congr_deriv ?_
      dsimp only [unsepEigenmode]
      field_simp [Real.pi_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
      ((hφ_cd (n := 1)).continuous.intervalIntegrable _ _)]
    dsimp only [F]
    have hs1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    have hs2 : 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi := by ring
    have hs3 : 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by ring
    have hs4 : 4 * Real.pi * (-1 / 2 : ℝ) = -(2 * Real.pi) := by ring
    rw [hs1, hs2, hs3, hs4, Real.sin_neg, Real.sin_neg, Real.sin_pi, Real.sin_two_pi]
    ring
  have ha₂_dφ : ∀ s : ℝ,
      unsepSliceConductivity s * deriv unsepEigenmode s =
        -10 * Real.pi * Real.sin (2 * Real.pi * s) - Real.pi * Real.sin (4 * Real.pi * s) := by
    intro s
    have hd_φ : HasDerivAt unsepEigenmode
        (-10 * Real.pi * Real.sin (2 * Real.pi * s) -
          4 * Real.pi * Real.sin (4 * Real.pi * s)) s := by
      have hd1 := ((Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
        ((hasDerivAt_id s).const_mul (2 * Real.pi))).const_mul 5
      have hd2 := (Real.hasDerivAt_cos (4 * Real.pi * s)).comp s
        ((hasDerivAt_id s).const_mul (4 * Real.pi))
      exact (hd1.add hd2).congr_deriv (by ring)
    rw [hd_φ.deriv]
    dsimp only [unsepSliceConductivity]
    have h4 : 4 * Real.pi * s = 2 * (2 * Real.pi * s) := by ring
    rw [h4, Real.sin_two_mul]
    have hd_ne : 5 + 4 * Real.cos (2 * Real.pi * s) ≠ 0 := by linarith [hden_ge s]
    rw [div_mul_eq_mul_div, div_eq_iff hd_ne]
    ring
  have hφ_eig : ∀ x₂ : ℝ,
      -deriv (fun s ↦ unsepSliceConductivity s * deriv unsepEigenmode s) x₂ =
        4 * Real.pi ^ 2 * unsepEigenmode x₂ := by
    intro x₂
    have hfn : (fun s ↦ unsepSliceConductivity s * deriv unsepEigenmode s) =
        fun s ↦ -10 * Real.pi * Real.sin (2 * Real.pi * s) -
          Real.pi * Real.sin (4 * Real.pi * s) := funext ha₂_dφ
    have hd : HasDerivAt
        (fun s ↦ -10 * Real.pi * Real.sin (2 * Real.pi * s) -
          Real.pi * Real.sin (4 * Real.pi * s))
        (-(4 * Real.pi ^ 2 * unsepEigenmode x₂)) x₂ := by
      have hd1 := ((Real.hasDerivAt_sin (2 * Real.pi * x₂)).comp x₂
        ((hasDerivAt_id x₂).const_mul (2 * Real.pi))).const_mul (-10 * Real.pi)
      have hd2 := ((Real.hasDerivAt_sin (4 * Real.pi * x₂)).comp x₂
        ((hasDerivAt_id x₂).const_mul (4 * Real.pi))).const_mul Real.pi
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp only [unsepEigenmode]
      ring
    rw [hfn, hd.deriv, neg_neg]
  let κ : ℝ → ℝ := fun x₂ ↦ 2 * Real.pi / √(unsepSliceConductivity x₂)
  have hsqrt_ne : ∀ x₂ : ℝ, √(unsepSliceConductivity x₂) ≠ 0 := fun x₂ ↦
    (Real.sqrt_pos.mpr (ha₂_pos x₂)).ne'
  have hκ_cd : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n κ := fun {n} ↦
    contDiff_const.div (ha₂_cd.sqrt fun s ↦ (ha₂_pos s).ne') hsqrt_ne
  have hψ_cd : ContDiff ℝ 2 (Function.uncurry unsepModeSolution) := by
    have hfn : Function.uncurry unsepModeSolution = fun p : ℝ × ℝ ↦
        (hcosh (κ p.2 * p.1) / hcosh (Real.pi / √(unsepSliceConductivity p.2))) *
          unsepEigenmode p.2 := by
      ext ⟨x₁, x₂⟩; rfl
    rw [hfn]
    have hnum_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ hcosh (κ p.2 * p.1)) :=
      contDiff_hcosh.comp ((hκ_cd.comp contDiff_snd).mul contDiff_fst)
    have hden_cd : ContDiff ℝ 2
        (fun p : ℝ × ℝ ↦ hcosh (Real.pi / √(unsepSliceConductivity p.2))) :=
      contDiff_hcosh.comp
        (contDiff_const.div ((ha₂_cd.comp contDiff_snd).sqrt fun p ↦ (ha₂_pos p.2).ne')
          fun p ↦ hsqrt_ne p.2)
    exact (hnum_cd.div hden_cd fun p ↦ (hcosh_pos _).ne').mul (hφ_cd.comp contDiff_snd)
  have hψ_per2 : ∀ x₁ x₂ : ℝ, unsepModeSolution x₁ (x₂ + 1) = unsepModeSolution x₁ x₂ := by
    intro x₁ x₂
    dsimp only [unsepModeSolution]
    rw [ha₂_per x₂, hφ_per x₂]
  have hψ_slice_d1 : ∀ x₁ x₂ : ℝ,
      HasDerivAt (fun s ↦ unsepModeSolution s x₂)
        (κ x₂ * (hsinh (κ x₂ * x₁) / hcosh (Real.pi / √(unsepSliceConductivity x₂))) *
          unsepEigenmode x₂) x₁ := by
    intro x₁ x₂
    dsimp only [unsepModeSolution]
    have hc := ((hasDerivAt_hcosh (κ x₂ * x₁)).comp x₁
      ((hasDerivAt_id x₁).const_mul (κ x₂))).div_const
      (hcosh (Real.pi / √(unsepSliceConductivity x₂)))
    exact (hc.mul_const (unsepEigenmode x₂)).congr_deriv (by ring)
  have hψ_slice_d2 : ∀ x₁ x₂ : ℝ,
      HasDerivAt
        (fun s ↦ unsepSliceConductivity x₂ * deriv (fun τ ↦ unsepModeSolution τ x₂) s)
        (4 * Real.pi ^ 2 * unsepModeSolution x₁ x₂) x₁ := by
    intro x₁ x₂
    have hfn : (fun s ↦ unsepSliceConductivity x₂ * deriv (fun τ ↦ unsepModeSolution τ x₂) s) =
        fun s ↦ (unsepSliceConductivity x₂ * κ x₂ /
          hcosh (Real.pi / √(unsepSliceConductivity x₂)) * unsepEigenmode x₂) *
          hsinh (κ x₂ * s) := by
      ext s; rw [(hψ_slice_d1 s x₂).deriv]; ring
    rw [hfn]
    have hs := ((hasDerivAt_hsinh (κ x₂ * x₁)).comp x₁
      ((hasDerivAt_id x₁).const_mul (κ x₂))).const_mul
      (unsepSliceConductivity x₂ * κ x₂ /
        hcosh (Real.pi / √(unsepSliceConductivity x₂)) * unsepEigenmode x₂)
    refine hs.congr_deriv ?_
    have hκ_sq : unsepSliceConductivity x₂ * κ x₂ ^ 2 = 4 * Real.pi ^ 2 := by
      dsimp only [κ]
      rw [div_pow, Real.sq_sqrt (ha₂_pos x₂).le]
      field_simp [(ha₂_pos x₂).ne']
      ring
    dsimp only [unsepModeSolution, κ] at hκ_sq ⊢
    linear_combination (hcosh (2 * Real.pi / √(unsepSliceConductivity x₂) * x₁) /
      hcosh (Real.pi / √(unsepSliceConductivity x₂)) * unsepEigenmode x₂) * hκ_sq
  have hψ_mode_bvp : ∀ x₂ : ℝ,
      IsModeBVPSolution (fun _ ↦ unsepSliceConductivity x₂) lam 1
        (unsepEigenmode x₂) (unsepEigenmode x₂) (fun x₁ ↦ unsepModeSolution x₁ x₂) := by
    intro x₂
    let S := Icc (-1 / 2 : ℝ) (1 / 2)
    have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
    have hdw : EqOn
        (fun s ↦ unsepSliceConductivity x₂ * derivWithin (fun τ ↦ unsepModeSolution τ x₂) S s)
        (fun s ↦ unsepSliceConductivity x₂ * deriv (fun τ ↦ unsepModeSolution τ x₂) s) S := by
      intro s hs
      dsimp only
      rw [((hψ_slice_d1 s x₂).hasDerivWithinAt.derivWithin (hS_ud s hs)).trans
        (hψ_slice_d1 s x₂).deriv.symm]
    have hbL : unsepModeSolution (-1 / 2) x₂ = unsepEigenmode x₂ := by
      dsimp only [unsepModeSolution]
      have ha1 : 2 * Real.pi / √(unsepSliceConductivity x₂) * (-1 / 2 : ℝ) =
          -(Real.pi / √(unsepSliceConductivity x₂)) := by ring
      rw [ha1, hcosh_neg, div_self (hcosh_pos _).ne', one_mul]
    have hbR : unsepModeSolution (1 / 2) x₂ = unsepEigenmode x₂ := by
      dsimp only [unsepModeSolution]
      have ha1 : 2 * Real.pi / √(unsepSliceConductivity x₂) * (1 / 2 : ℝ) =
          Real.pi / √(unsepSliceConductivity x₂) := by ring
      rw [ha1, div_self (hcosh_pos _).ne', one_mul]
    exact (isModeBVPSolution_def _ _ _ _ _ _).mpr
      ⟨zero_lt_one, fun s _ ↦ (hψ_slice_d1 s x₂).differentiableAt.differentiableWithinAt,
        fun s hs ↦ ((hψ_slice_d2 s x₂).hasDerivWithinAt).congr hdw (hdw hs), hbL, hbR⟩
  have hdiv_ne : -divFlux2D a unsepModeSolution 0 0 ≠ 0 := by
    rw [divFlux2D_def]
    have hd_x1 : partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 unsepModeSolution s₁ s₂) 0 0 =
        4 * Real.pi ^ 2 * unsepModeSolution 0 0 := by
      rw [partialX1_def]
      have hfn : (fun s ↦ a s 0 * partialX1 unsepModeSolution s 0) =
          fun s ↦ unsepSliceConductivity 0 * deriv (fun τ ↦ unsepModeSolution τ 0) s := by
        ext s; rw [partialX1_def]
      rw [hfn, (hψ_slice_d2 0 0).deriv]
    let q : ℝ → ℝ := fun s ↦ (unsepSliceConductivity s)⁻¹
    have hq_pos : ∀ s, 0 < q s := fun s ↦ inv_pos.mpr (ha₂_pos s)
    have hq_eq : ∀ s, q s = 4 - 15 * (5 + Real.cos (2 * Real.pi * s))⁻¹ := by
      intro s
      dsimp only [q, unsepSliceConductivity]
      have hn_ne : 5 + Real.cos (2 * Real.pi * s) ≠ 0 := by linarith [hnum_ge s]
      have hd_ne : 5 + 4 * Real.cos (2 * Real.pi * s) ≠ 0 := by linarith [hden_ge s]
      field_simp [hn_ne, hd_ne]
      ring
    have hq_d1 : ∀ s, HasDerivAt q
        ((-30 * Real.pi / (5 + Real.cos (2 * Real.pi * s)) ^ 2) *
          Real.sin (2 * Real.pi * s)) s := by
      intro s
      have hfn : q = fun t ↦ 4 - 15 * (5 + Real.cos (2 * Real.pi * t))⁻¹ := funext hq_eq
      rw [hfn]
      have hn_ne : 5 + Real.cos (2 * Real.pi * s) ≠ 0 := by linarith [hnum_ge s]
      have hc := (((Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
        ((hasDerivAt_id s).const_mul (2 * Real.pi))).const_add 5).inv hn_ne
      exact ((hasDerivAt_const s (4 : ℝ)).sub (hc.const_mul 15)).congr_deriv
        (by simp only [Function.comp_apply]; field_simp [hn_ne]; ring)
    let g : ℝ → ℝ := fun s ↦ Real.pi * √(q s)
    have hg_d1 : ∀ s, HasDerivAt g ((Real.pi / (2 * √(q s))) * deriv q s) s := by
      intro s
      have hsq_ne : √(q s) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos s)).ne'
      have hs := ((hq_d1 s).differentiableAt.hasDerivAt.sqrt (hq_pos s).ne').const_mul Real.pi
      exact hs.congr_deriv (by field_simp [hsq_ne])
    let c : ℝ → ℝ := fun s ↦ (hcosh (g s))⁻¹
    have hc_d1 : ∀ s, HasDerivAt c ((-(hcosh (g s)) ^ 2)⁻¹ * hsinh (g s) * deriv g s) s := by
      intro s
      have hch_ne : hcosh (g s) ≠ 0 := (hcosh_pos (g s)).ne'
      have hc := ((hasDerivAt_hcosh (g s)).comp s (hg_d1 s).differentiableAt.hasDerivAt).inv
        hch_ne
      exact hc.congr_deriv (by simp only [Function.comp_apply]; field_simp [hch_ne])
    have hdq0 : deriv q 0 = 0 := by rw [(hq_d1 0).deriv]; simp
    have hddq0 : HasDerivAt (deriv q) (-5 / 3 * Real.pi ^ 2) 0 := by
      have hfn : deriv q = fun s ↦
          (-30 * Real.pi / (5 + Real.cos (2 * Real.pi * s)) ^ 2) *
            Real.sin (2 * Real.pi * s) := funext fun s ↦ (hq_d1 s).deriv
      rw [hfn]
      have hH : DifferentiableAt ℝ
          (fun s ↦ -30 * Real.pi / (5 + Real.cos (2 * Real.pi * s)) ^ 2) 0 :=
        (contDiff_const.div
          ((contDiff_const.add (Real.contDiff_cos.comp
            (contDiff_const.mul contDiff_id))).pow 2)
          fun s ↦ pow_ne_zero 2 (by
            change 5 + Real.cos (2 * Real.pi * s) ≠ 0
            linarith [hnum_ge s])).differentiable one_ne_zero 0
      have hk : HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * s)) (2 * Real.pi) 0 :=
        ((Real.hasDerivAt_sin (2 * Real.pi * (0 : ℝ))).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))).congr_deriv (by simp)
      refine (hH.hasDerivAt.mul hk).congr_deriv ?_
      simp [Real.sin_zero, Real.cos_zero]
      ring
    have hdg0 : deriv g 0 = 0 := by rw [(hg_d1 0).deriv, hdq0, mul_zero]
    let g2_0 := (Real.pi / (2 * √(q 0))) * (-5 / 3 * Real.pi ^ 2)
    have hddg0 : HasDerivAt (deriv g) g2_0 0 := by
      have hfn : deriv g = fun s ↦ (Real.pi / (2 * √(q s))) * deriv q s :=
        funext fun s ↦ (hg_d1 s).deriv
      rw [hfn]
      have hq_cd : ContDiff ℝ 1 q := ha₂_cd.inv fun s ↦ (ha₂_pos s).ne'
      have hH : DifferentiableAt ℝ (fun s ↦ Real.pi / (2 * √(q s))) 0 :=
        (contDiff_const.div (contDiff_const.mul (hq_cd.sqrt fun s ↦ (hq_pos s).ne'))
          fun s ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hq_pos s)).ne').differentiable
          one_ne_zero 0
      refine (hH.hasDerivAt.mul hddq0).congr_deriv ?_
      rw [hdq0]
      dsimp only [g2_0]
      ring
    have hdc0 : deriv c 0 = 0 := by rw [(hc_d1 0).deriv, hdg0, mul_zero]
    let c2_0 := (-(hcosh (g 0)) ^ 2)⁻¹ * hsinh (g 0) * g2_0
    have hddc0 : HasDerivAt (deriv c) c2_0 0 := by
      have hfn : deriv c = fun s ↦ (-(hcosh (g s)) ^ 2)⁻¹ * hsinh (g s) * deriv g s :=
        funext fun s ↦ (hc_d1 s).deriv
      rw [hfn]
      have hg_cd : ContDiff ℝ 1 g :=
        contDiff_const.mul ((ha₂_cd.inv fun s ↦ (ha₂_pos s).ne').sqrt fun s ↦ (hq_pos s).ne')
      have hsinh_cd : ContDiff ℝ 1 hsinh :=
        (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2
      have hH : DifferentiableAt ℝ (fun s ↦ (-(hcosh (g s)) ^ 2)⁻¹ * hsinh (g s)) 0 :=
        ((((contDiff_hcosh.comp hg_cd).pow 2).neg.inv
          fun s ↦ neg_ne_zero.mpr (pow_ne_zero 2 (hcosh_pos _).ne')).mul
          (hsinh_cd.comp hg_cd)).differentiable one_ne_zero 0
      refine (hH.hasDerivAt.mul hddg0).congr_deriv ?_
      rw [hdg0]
      dsimp only [c2_0]
      ring
    have hψ0_eq : ∀ s, unsepModeSolution 0 s = c s * unsepEigenmode s := by
      intro s
      dsimp only [unsepModeSolution, c, g, q]
      have hh0 : hcosh 0 = 1 := by simp [hcosh]
      have harg : Real.pi * √((unsepSliceConductivity s)⁻¹) =
          Real.pi / √(unsepSliceConductivity s) := by
        rw [Real.sqrt_inv, div_eq_mul_inv]
      rw [mul_zero, hh0, harg, one_div]
    have hd_x2 : partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 unsepModeSolution s₁ s₂) 0 0 =
        unsepSliceConductivity 0 * unsepEigenmode 0 * c2_0 -
          4 * Real.pi ^ 2 * unsepModeSolution 0 0 := by
      rw [partialX2_def]
      have hflux2 : (fun s ↦ a 0 s * partialX2 unsepModeSolution 0 s) =
          fun s ↦ (unsepSliceConductivity s * unsepEigenmode s) * deriv c s +
            c s * (unsepSliceConductivity s * deriv unsepEigenmode s) := by
        ext s
        dsimp only [a]
        rw [partialX2_def]
        have hslice0 : (fun t ↦ unsepModeSolution 0 t) = fun t ↦ c t * unsepEigenmode t :=
          funext hψ0_eq
        have hd_prod : HasDerivAt (fun t ↦ c t * unsepEigenmode t)
            (deriv c s * unsepEigenmode s + c s * deriv unsepEigenmode s) s :=
          (hc_d1 s).differentiableAt.hasDerivAt.mul (hφ_cd.differentiable one_ne_zero s).hasDerivAt
        rw [hslice0, hd_prod.deriv]
        ring
      rw [hflux2]
      have hH1 : DifferentiableAt ℝ (fun s ↦ unsepSliceConductivity s * unsepEigenmode s) 0 :=
        (ha₂_cd.mul hφ_cd).differentiable one_ne_zero 0
      have hd_term1 : HasDerivAt
          (fun s ↦ (unsepSliceConductivity s * unsepEigenmode s) * deriv c s)
          (unsepSliceConductivity 0 * unsepEigenmode 0 * c2_0) 0 :=
        (hH1.hasDerivAt.mul hddc0).congr_deriv (by rw [hdc0]; ring)
      have ha2dφ_0 : unsepSliceConductivity 0 * deriv unsepEigenmode 0 = 0 := by
        rw [ha₂_dφ 0]; simp
      have ha2dφ_d : HasDerivAt (fun s ↦ unsepSliceConductivity s * deriv unsepEigenmode s)
          (-(4 * Real.pi ^ 2 * unsepEigenmode 0)) 0 := by
        have hcd_fl : ContDiff ℝ 1 (fun s ↦ unsepSliceConductivity s * deriv unsepEigenmode s) := by
          have hfn : (fun s ↦ unsepSliceConductivity s * deriv unsepEigenmode s) =
              fun s ↦ -10 * Real.pi * Real.sin (2 * Real.pi * s) -
                Real.pi * Real.sin (4 * Real.pi * s) := funext ha₂_dφ
          rw [hfn]
          exact (contDiff_const.mul
            (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).sub
            (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
        refine ((hcd_fl.differentiable one_ne_zero 0).hasDerivAt).congr_deriv ?_
        linarith [hφ_eig 0]
      have hd_term2 : HasDerivAt
          (fun s ↦ c s * (unsepSliceConductivity s * deriv unsepEigenmode s))
          (-(4 * Real.pi ^ 2 * unsepModeSolution 0 0)) 0 :=
        ((hc_d1 0).mul ha2dφ_d).congr_deriv (by rw [ha2dφ_0, hψ0_eq 0]; ring)
      exact (hd_term1.add hd_term2).congr_deriv (by ring) |>.deriv
    rw [hd_x1, hd_x2]
    have hφ0 : unsepEigenmode 0 = 6 := by simp [unsepEigenmode]; norm_num
    have hg0_pos : 0 < g 0 := by
      dsimp only [g]; exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (hq_pos 0))
    have hg2_neg : g2_0 < 0 := by
      dsimp only [g2_0]
      exact mul_neg_of_pos_of_neg
        (div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr (hq_pos 0))))
        (mul_neg_of_neg_of_pos (by norm_num) (pow_pos Real.pi_pos 2))
    have hc2_pos : 0 < c2_0 := by
      dsimp only [c2_0]
      have h1 : (-(hcosh (g 0)) ^ 2)⁻¹ < 0 :=
        inv_lt_zero.mpr (neg_neg_of_pos (pow_pos (hcosh_pos (g 0)) 2))
      have h2 : 0 < (-(hcosh (g 0)) ^ 2)⁻¹ * hsinh (g 0) * g2_0 :=
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 (hsinh_pos_of_pos hg0_pos)) hg2_neg
      exact h2
    have hprod_pos : 0 < unsepSliceConductivity 0 * unsepEigenmode 0 * c2_0 := by
      rw [hφ0]; exact mul_pos (mul_pos (ha₂_pos 0) (by norm_num)) hc2_pos
    linarith
  refine ⟨ha_cond, hφ_cd, hφ_per, hφ_mean, hφ_eig, hψ_cd, hψ_per2, hψ_mode_bvp, hdiv_ne, ?_⟩
  intro u _ hu_mode
  have heq_Icc : ∀ x₂ : ℝ, EqOn (fun x₁ ↦ u x₁ x₂) (fun x₁ ↦ unsepModeSolution x₁ x₂)
      (Icc (-1 / 2 : ℝ) (1 / 2)) := fun x₂ ↦
    (modeBVPSolution_unique (fun _ ↦ ha₂_pos x₂) (fun _ ↦ by dsimp [lam]; positivity)
      (hu_mode x₂) (hψ_mode_bvp x₂)).1
  have hp1_eq : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      partialX1 u s 0 = partialX1 unsepModeSolution s 0 := by
    intro s hs
    have h_ev : (fun τ ↦ u τ 0) =ᶠ[𝓝 s] fun τ ↦ unsepModeSolution τ 0 :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2) fun τ hτ ↦ heq_Icc 0 hτ
    rw [partialX1_def, partialX1_def]
    exact h_ev.deriv_eq
  have hd1_eq : partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 u s₁ s₂) 0 0 =
      partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 unsepModeSolution s₁ s₂) 0 0 := by
    have h_ev : (fun s ↦ a s 0 * partialX1 u s 0) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ a s 0 * partialX1 unsepModeSolution s 0 :=
      Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num))
        fun s hs ↦ by rw [hp1_eq s hs]
    rw [partialX1_def, partialX1_def]
    exact h_ev.deriv_eq
  have hp2_eq : ∀ s : ℝ, partialX2 u 0 s = partialX2 unsepModeSolution 0 s := by
    intro s
    have hslice : (fun t ↦ u 0 t) = fun t ↦ unsepModeSolution 0 t :=
      funext fun t ↦ heq_Icc t ⟨by norm_num, by norm_num⟩
    rw [partialX2_def, partialX2_def, hslice]
  have hd2_eq : partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 u s₁ s₂) 0 0 =
      partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 unsepModeSolution s₁ s₂) 0 0 := by
    have hfn : (fun s ↦ a 0 s * partialX2 u 0 s) =
        fun s ↦ a 0 s * partialX2 unsepModeSolution 0 s :=
      funext fun s ↦ by rw [hp2_eq s]
    rw [partialX2_def, partialX2_def, hfn]
  have hdiv_eq : divFlux2D a u 0 0 = divFlux2D a unsepModeSolution 0 0 := by
    rw [divFlux2D_def, divFlux2D_def, hd1_eq, hd2_eq]
  rwa [hdiv_eq]

end Papers.arxiv_2308_07563

end
