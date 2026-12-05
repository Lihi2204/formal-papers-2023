module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, "A stabilizing effect of
   advection on planar interfaces in singularly perturbed reaction-diffusion equations",
   arXiv:2310.13846, https://arxiv.org/abs/2310.13846v1, DOI: https://doi.org/10.1137/23m1610872.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2310_13846.Setup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Scaling Regimes and Homogeneous Steady-State Dispersion Stability

Formalization of the asymptotic parameter-regime decompositions (Sections 2.1, 2.3, 3, and 4)
and the planar Fourier dispersion and complex-quadratic Hurwitz stability analysis of homogeneous
steady states (Appendix A) of Paul Carter, *A stabilizing effect of advection on planar interfaces
in singularly perturbed reaction-diffusion equations* (`arXiv:2310.13846`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* Asymptotic scaling parameters and regime predicates:
  `advectionDiffusionRatio`, `advectionTimescaleEps`,
  `advectionTimescaleEps_eq_div_advectionDiffusionRatio`, `IsWeakAdvectionRegime`,
  `IsIntermediateRegime`, `IsStrongAdvectionRegime`, `scaling_regimes_cover`,
  `weak_intermediate_subcases_cover`, `weak_intermediate_subcases_cover_of_one_lt`,
  `weak_intermediate_subcases_overlap`, `strong_advection_eps_bound`.
* Planar Fourier dispersion matrix and characteristic complex quadratic:
  `steadyStateDispersionMatrix`, `dispersionP1`, `dispersionQ1`, `dispersionP2`, `dispersionQ2`,
  `steadyStateDispersion_det_eq`, `steadyStateDispersion_charpoly_iff`,
  `steadyStateDispersion_eigenvalue_iff`.
* Complex-quadratic Hurwitz criterion (Frank 1946) and dispersion Hurwitz identity:
  `forall_re_neg_complex_quadratic_iff`, `dispersion_hurwitz_eq`.
* Bistable steady-state sufficiency, sharp Fourier-mode necessity, and boundary counterexamples:
  `re_neg_of_dispersion_conditions`, `re_neg_of_isBistableSteadyState`,
  `steadyState_necessary_conditions`, `steadyState_necessary_conditions_of_eigenvalues`,
  `uniform_dispersion_stability_iff`, `errata_appendix_strict_fu_counterexample`,
  `errata_appendix_strict_gv_counterexample`.

## Source correspondence

* `main.tex`:
  * §2.1 & §2.3 (`\label{sec:travelingwave_setup}`, lines 141–153,
    250–271): `advectionDiffusionRatio`, `advectionTimescaleEps`, `IsWeakAdvectionRegime`,
    `IsIntermediateRegime`, `IsStrongAdvectionRegime`, `scaling_regimes_cover`.
  * §3 (`\label{sec:diffusion_dominant}`, lines 278–281, 411):
    `weak_intermediate_subcases_cover`, `weak_intermediate_subcases_cover_of_one_lt`,
    `weak_intermediate_subcases_overlap`.
  * §4 (`\label{sec:advection_dominant}`, lines 585, 637, 681):
    `advectionTimescaleEps_eq_div_advectionDiffusionRatio`, `strong_advection_eps_bound`.
  * Appendix A (`\label{app:steadystates}`, lines 924–954):
    `steadyStateDispersionMatrix`, `dispersionP1`, `dispersionQ1`, `dispersionP2`, `dispersionQ2`,
    `steadyStateDispersion_charpoly_iff`, `steadyStateDispersion_eigenvalue_iff`,
    `forall_re_neg_complex_quadratic_iff`, `dispersion_hurwitz_eq`,
    `re_neg_of_isBistableSteadyState`, `steadyState_necessary_conditions`.

## Formalization Notes

* In Appendix A (`main.tex:953`), the asymptotic limits `k = 0, \ell = \mathcal{O}(\delta)` and
  `\ell = 0, k \ll 1, \nu \gg 1` of `\eqref{eq:app_condii}` yield the non-strict inequalities
  `F_u^\pm \le 0` and `G_v^\pm \le 0` (`steadyState_necessary_conditions`,
  `uniform_dispersion_stability_iff`) rather than strict `F_u^\pm < 0` and `G_v^\pm < 0`:
  * `errata_appendix_strict_fu_counterexample`: smooth `F(u, v) = v`, `G(u, v) = -u - v` at
    `(0, 0)` has `F_u(0, 0) = 0`, yet every dispersion eigenvalue has `\mathrm{Re}\,\lambda < 0`
    for all `\delta > 0`, `\nu \in \mathbb{R}`, and `(k, \ell) \in \mathbb{R}^2`.
  * `errata_appendix_strict_gv_counterexample`: smooth `F(u, v) = -u + v`, `G(u, v) = -u` at
    `(0, 0)` has `G_v(0, 0) = 0`, yet every dispersion eigenvalue has `\mathrm{Re}\,\lambda < 0`
    for all `\delta > 0`, `\nu \in \mathbb{R}`, and `(k, \ell) \in \mathbb{R}^2`.
  In the main text (`Assumption 2.1(i)`, `main.tex:160`), strict `F_u^\pm < 0` and `G_v^\pm < 0`
  are imposed directly as standing assumptions, so all subsequent results are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2310_13846

open Set
open scoped ContDiff Matrix

/-! ### 1. Asymptotic scaling parameters, regimes, and coverage -/

/-- Advection-diffusion ratio parameter `r := δ ^ 2 * ν`. -/
noncomputable def advectionDiffusionRatio (δ ν : ℝ) : ℝ := δ ^ 2 * ν
/-- Unapplied defining equation for `advectionDiffusionRatio`. -/
theorem advectionDiffusionRatio_def : advectionDiffusionRatio = fun δ ν ↦ δ ^ 2 * ν := rfl
/-- Evaluation formula for `advectionDiffusionRatio`. -/
@[simp, grind =] theorem advectionDiffusionRatio_apply (δ ν : ℝ) :
    advectionDiffusionRatio δ ν = δ ^ 2 * ν := rfl

/-- Inverse advection timescale parameter `ε := ν⁻¹` for the strong advection regime. -/
noncomputable def advectionTimescaleEps (ν : ℝ) : ℝ := ν⁻¹
/-- Unapplied defining equation for `advectionTimescaleEps`. -/
theorem advectionTimescaleEps_def : advectionTimescaleEps = fun ν ↦ ν⁻¹ := rfl
/-- Evaluation formula for `advectionTimescaleEps`. -/
@[simp, grind =] theorem advectionTimescaleEps_apply (ν : ℝ) :
    advectionTimescaleEps ν = ν⁻¹ := rfl

/-- For nonzero `δ` and `ν`, `ε = ν⁻¹` equals `δ ^ 2 / r` where `r = δ ^ 2 * ν`. -/
theorem advectionTimescaleEps_eq_div_advectionDiffusionRatio {δ ν : ℝ}
    (hδ : δ ≠ 0) (hν : ν ≠ 0) :
    advectionTimescaleEps ν = δ ^ 2 / advectionDiffusionRatio δ ν := by
  simp only [advectionTimescaleEps_apply, advectionDiffusionRatio_apply]; field_simp

/-- Weak advection scaling regime `0 < δ`, `0 ≤ ν`, and `ν ≤ 1 / δ`. -/
def IsWeakAdvectionRegime (δ ν : ℝ) : Prop := 0 < δ ∧ 0 ≤ ν ∧ ν ≤ 1 / δ
/-- Defining equation for `IsWeakAdvectionRegime`. -/
theorem isWeakAdvectionRegime_def (δ ν : ℝ) :
    IsWeakAdvectionRegime δ ν = (0 < δ ∧ 0 ≤ ν ∧ ν ≤ 1 / δ) := rfl
/-- Equivalence characterization of `IsWeakAdvectionRegime`. -/
@[simp, grind =] theorem isWeakAdvectionRegime_iff (δ ν : ℝ) :
    IsWeakAdvectionRegime δ ν ↔ 0 < δ ∧ 0 ≤ ν ∧ ν ≤ 1 / δ := Iff.rfl

/-- Intermediate advection scaling regime `0 < δ`, `1 / δ ≤ ν`, and `ν ≤ r₀ / δ ^ 2`. -/
def IsIntermediateRegime (r₀ δ ν : ℝ) : Prop := 0 < δ ∧ 1 / δ ≤ ν ∧ ν ≤ r₀ / δ ^ 2
/-- Defining equation for `IsIntermediateRegime`. -/
theorem isIntermediateRegime_def (r₀ δ ν : ℝ) :
    IsIntermediateRegime r₀ δ ν = (0 < δ ∧ 1 / δ ≤ ν ∧ ν ≤ r₀ / δ ^ 2) := rfl
/-- Equivalence characterization of `IsIntermediateRegime`. -/
@[simp, grind =] theorem isIntermediateRegime_iff (r₀ δ ν : ℝ) :
    IsIntermediateRegime r₀ δ ν ↔ 0 < δ ∧ 1 / δ ≤ ν ∧ ν ≤ r₀ / δ ^ 2 := Iff.rfl

/-- Characterization of `IsIntermediateRegime` via `r = δ ^ 2 * ν` for `0 < δ`. -/
theorem isIntermediateRegime_iff_advectionDiffusionRatio {r₀ δ ν : ℝ} (hδ : 0 < δ) :
    IsIntermediateRegime r₀ δ ν ↔
      δ ≤ advectionDiffusionRatio δ ν ∧ advectionDiffusionRatio δ ν ≤ r₀ := by
  rw [isIntermediateRegime_iff, advectionDiffusionRatio_apply, div_le_iff₀ hδ,
    le_div_iff₀ (sq_pos_of_pos hδ)]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by nlinarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hδ, by nlinarith, by linarith⟩⟩

/-- Strong advection scaling regime `0 < δ` and `r₀ / δ ^ 2 ≤ ν`. -/
def IsStrongAdvectionRegime (r₀ δ ν : ℝ) : Prop := 0 < δ ∧ r₀ / δ ^ 2 ≤ ν
/-- Defining equation for `IsStrongAdvectionRegime`. -/
theorem isStrongAdvectionRegime_def (r₀ δ ν : ℝ) :
    IsStrongAdvectionRegime r₀ δ ν = (0 < δ ∧ r₀ / δ ^ 2 ≤ ν) := rfl
/-- Equivalence characterization of `IsStrongAdvectionRegime`. -/
@[simp, grind =] theorem isStrongAdvectionRegime_iff (r₀ δ ν : ℝ) :
    IsStrongAdvectionRegime r₀ δ ν ↔ 0 < δ ∧ r₀ / δ ^ 2 ≤ ν := Iff.rfl

/-- Characterization of `IsStrongAdvectionRegime` via `r = δ ^ 2 * ν` for `0 < δ`. -/
theorem isStrongAdvectionRegime_iff_advectionDiffusionRatio {r₀ δ ν : ℝ} (hδ : 0 < δ) :
    IsStrongAdvectionRegime r₀ δ ν ↔ r₀ ≤ advectionDiffusionRatio δ ν := by
  rw [isStrongAdvectionRegime_iff, advectionDiffusionRatio_apply,
    div_le_iff₀ (sq_pos_of_pos hδ), mul_comm]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hδ, h⟩⟩

/-- Whenever `0 < δ ≤ δ₀ ≤ r₀` and `0 ≤ ν`, the boundary curves satisfy `1 / δ ≤ r₀ / δ ^ 2` and
`(δ, ν)` lies in the weak, intermediate, or strong advection regime. -/
theorem scaling_regimes_cover {δ δ₀ r₀ ν : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) (hr₀ : δ₀ ≤ r₀) (hν : 0 ≤ ν) :
    1 / δ ≤ r₀ / δ ^ 2 ∧
      (IsWeakAdvectionRegime δ ν ∨
        IsIntermediateRegime r₀ δ ν ∨
        IsStrongAdvectionRegime r₀ δ ν) := by
  refine ⟨(div_le_div_iff₀ hδ (sq_pos_of_pos hδ)).mpr (by nlinarith), ?_⟩
  rcases le_total ν (1 / δ) with h1 | h1
  · exact Or.inl ⟨hδ, hν, h1⟩
  · rcases le_total ν (r₀ / δ ^ 2) with h2 | h2
    · exact Or.inr (Or.inl ⟨hδ, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨hδ, h2⟩)

/-- Subcase decomposition of `0 < δ`, `0 ≤ r`: whenever `0 < rBar₀` and `1 ≤ rBar₀ * deltaBar₀`,
either `r = rBar * δ` (`0 ≤ rBar ≤ rBar₀`) or `δ = deltaBar * r` (`0 < deltaBar ≤ deltaBar₀`). -/
theorem weak_intermediate_subcases_cover {rBar₀ deltaBar₀ δ r : ℝ}
    (hrBar₀ : 0 < rBar₀) (hprod : 1 ≤ rBar₀ * deltaBar₀) (hδ : 0 < δ) (hr : 0 ≤ r) :
    (∃ rBar, 0 ≤ rBar ∧ rBar ≤ rBar₀ ∧ r = rBar * δ) ∨
      (∃ deltaBar, 0 < deltaBar ∧ deltaBar ≤ deltaBar₀ ∧ δ = deltaBar * r) := by
  rcases le_or_gt r (rBar₀ * δ) with hle | hgt
  · exact Or.inl ⟨r / δ, div_nonneg hr hδ.le, (div_le_iff₀ hδ).mpr hle,
      (div_mul_cancel₀ r hδ.ne').symm⟩
  · have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hrBar₀ hδ) hgt.le
    have hdeltaBar₀ : 0 < deltaBar₀ := by nlinarith
    exact Or.inr ⟨δ / r, div_pos hδ hr_pos, (div_le_iff₀ hr_pos).mpr (by nlinarith),
      (div_mul_cancel₀ δ hr_pos.ne').symm⟩

/-- Choosing `1 < rBar₀` and `1 < deltaBar₀` covers every `(δ, r)` with `0 < δ` and `0 ≤ r` by
the two slow/fast rescaling subcases `r = rBar * δ` and `δ = deltaBar * r`. -/
theorem weak_intermediate_subcases_cover_of_one_lt {rBar₀ deltaBar₀ δ r : ℝ}
    (hrBar₀ : 1 < rBar₀) (hdeltaBar₀ : 1 < deltaBar₀) (hδ : 0 < δ) (hr : 0 ≤ r) :
    (∃ rBar, 0 ≤ rBar ∧ rBar ≤ rBar₀ ∧ r = rBar * δ) ∨
      (∃ deltaBar, 0 < deltaBar ∧ deltaBar ≤ deltaBar₀ ∧ δ = deltaBar * r) :=
  weak_intermediate_subcases_cover (by linarith) (by nlinarith) hδ hr

/-- For `1 < rBar₀`, `1 < deltaBar₀`, and `0 < δ`, the overlap interval
`Icc (δ / deltaBar₀) (rBar₀ * δ)` contains `δ` and every `r` in it admits both rescalings. -/
theorem weak_intermediate_subcases_overlap {rBar₀ deltaBar₀ δ : ℝ}
    (hrBar₀ : 1 < rBar₀) (hdeltaBar₀ : 1 < deltaBar₀) (hδ : 0 < δ) :
    δ ∈ Icc (δ / deltaBar₀) (rBar₀ * δ) ∧
      ∀ r ∈ Icc (δ / deltaBar₀) (rBar₀ * δ),
        (∃ rBar, 0 ≤ rBar ∧ rBar ≤ rBar₀ ∧ r = rBar * δ) ∧
          (∃ deltaBar, 0 < deltaBar ∧ deltaBar ≤ deltaBar₀ ∧ δ = deltaBar * r) := by
  have hd0 : 0 < deltaBar₀ := by linarith
  refine ⟨⟨(div_le_iff₀ hd0).mpr (by nlinarith), by nlinarith⟩, fun r ⟨hr_lo, hr_hi⟩ ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hδ hd0) hr_lo
  refine ⟨⟨r / δ, div_nonneg hr_pos.le hδ.le, (div_le_iff₀ hδ).mpr hr_hi,
      (div_mul_cancel₀ r hδ.ne').symm⟩,
    ⟨δ / r, div_pos hδ hr_pos, (div_le_iff₀ hr_pos).mpr ((div_le_iff₀ hd0).mp hr_lo |>.trans_eq
      (mul_comm r deltaBar₀)), (div_mul_cancel₀ δ hr_pos.ne').symm⟩⟩

/-- In the strong advection regime with `0 < r₀` and `δ ≤ δ₀`, `r₀ ≤ r` and
`0 < ε ≤ δ₀ ^ 2 / r₀` where `r = δ ^ 2 * ν` and `ε = ν⁻¹`. -/
theorem strong_advection_eps_bound {r₀ δ δ₀ ν : ℝ}
    (hstrong : IsStrongAdvectionRegime r₀ δ ν) (hr₀ : 0 < r₀) (hδ₀ : δ ≤ δ₀) :
    r₀ ≤ advectionDiffusionRatio δ ν ∧
      0 < advectionTimescaleEps ν ∧
      advectionTimescaleEps ν ≤ δ₀ ^ 2 / r₀ := by
  obtain ⟨hδ, hν⟩ := hstrong
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hν_pos : 0 < ν := lt_of_lt_of_le (div_pos hr₀ hδ2) hν
  refine ⟨(isStrongAdvectionRegime_iff_advectionDiffusionRatio hδ).mp ⟨hδ, hν⟩,
    inv_pos.mpr hν_pos, ?_⟩
  rw [advectionTimescaleEps_apply]
  have hinv : ν⁻¹ ≤ δ ^ 2 / r₀ := by
    have h1 := inv_anti₀ (div_pos hr₀ hδ2) hν; rwa [inv_div] at h1
  exact hinv.trans (div_le_div_of_nonneg_right (by nlinarith) hr₀.le)

/-! ### 2. Planar Fourier dispersion matrix and characteristic complex quadratic -/

/-- Complex `2 × 2` Fourier dispersion matrix obtained by linearizing the reaction-diffusion-
advection PDE around a homogeneous steady state at planar wavevector `(k, l)`. -/
noncomputable def steadyStateDispersionMatrix (Fu Fv Gu Gv δ ν k l : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (-(k ^ 2 + l ^ 2) + Fu : ℝ)
    | ⟨0, _⟩, ⟨1, _⟩ => (Fv : ℝ)
    | ⟨1, _⟩, ⟨0, _⟩ => (Gu : ℝ)
    | ⟨1, _⟩, ⟨1, _⟩ => (-((k ^ 2 + l ^ 2) / δ ^ 2) + Gv : ℝ) + Complex.I * (ν * k : ℝ)

/-- Defining equation for `steadyStateDispersionMatrix`. -/
theorem steadyStateDispersionMatrix_def (Fu Fv Gu Gv δ ν k l : ℝ) :
    steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (-(k ^ 2 + l ^ 2) + Fu : ℝ)
        | ⟨0, _⟩, ⟨1, _⟩ => (Fv : ℝ)
        | ⟨1, _⟩, ⟨0, _⟩ => (Gu : ℝ)
        | ⟨1, _⟩, ⟨1, _⟩ => (-((k ^ 2 + l ^ 2) / δ ^ 2) + Gv : ℝ) + Complex.I * (ν * k : ℝ) :=
  rfl
/-- `(0, 0)` entry of `steadyStateDispersionMatrix`. -/
@[simp] theorem steadyStateDispersionMatrix_zero_zero (Fu Fv Gu Gv δ ν k l : ℝ) :
    steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l 0 0 = (-(k ^ 2 + l ^ 2) + Fu : ℝ) := rfl
/-- `(0, 1)` entry of `steadyStateDispersionMatrix`. -/
@[simp] theorem steadyStateDispersionMatrix_zero_one (Fu Fv Gu Gv δ ν k l : ℝ) :
    steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l 0 1 = (Fv : ℝ) := rfl
/-- `(1, 0)` entry of `steadyStateDispersionMatrix`. -/
@[simp] theorem steadyStateDispersionMatrix_one_zero (Fu Fv Gu Gv δ ν k l : ℝ) :
    steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l 1 0 = (Gu : ℝ) := rfl
/-- `(1, 1)` entry of `steadyStateDispersionMatrix`. -/
@[simp] theorem steadyStateDispersionMatrix_one_one (Fu Fv Gu Gv δ ν k l : ℝ) :
    steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l 1 1 =
      (-((k ^ 2 + l ^ 2) / δ ^ 2) + Gv : ℝ) + Complex.I * (ν * k : ℝ) := rfl

/-- Real linear coefficient `p₁ = (1 + 1 / δ ^ 2) (k ^ 2 + l ^ 2) - Fu - Gv`. -/
noncomputable def dispersionP1 (Fu Gv δ k l : ℝ) : ℝ :=
  (1 + 1 / δ ^ 2) * (k ^ 2 + l ^ 2) - Fu - Gv
/-- Unapplied defining equation for `dispersionP1`. -/
theorem dispersionP1_def :
    dispersionP1 = fun Fu Gv δ k l ↦ (1 + 1 / δ ^ 2) * (k ^ 2 + l ^ 2) - Fu - Gv := rfl
/-- Evaluation formula for `dispersionP1`. -/
@[simp, grind =] theorem dispersionP1_apply (Fu Gv δ k l : ℝ) :
    dispersionP1 Fu Gv δ k l = (1 + 1 / δ ^ 2) * (k ^ 2 + l ^ 2) - Fu - Gv := rfl

/-- Imaginary linear coefficient `q₁ = -ν k` of the dispersion characteristic polynomial. -/
noncomputable def dispersionQ1 (ν k : ℝ) : ℝ := -(ν * k)
/-- Unapplied defining equation for `dispersionQ1`. -/
theorem dispersionQ1_def : dispersionQ1 = fun ν k ↦ -(ν * k) := rfl
/-- Evaluation formula for `dispersionQ1`. -/
@[simp, grind =] theorem dispersionQ1_apply (ν k : ℝ) : dispersionQ1 ν k = -(ν * k) := rfl

/-- Real constant coefficient
`p₂ = Fu * Gv - Fv * Gu - (Fu / δ ^ 2 + Gv) (k ^ 2 + l ^ 2) + (1 / δ ^ 2) (k ^ 2 + l ^ 2) ^ 2`. -/
noncomputable def dispersionP2 (Fu Fv Gu Gv δ k l : ℝ) : ℝ :=
  Fu * Gv - Fv * Gu - (Fu / δ ^ 2 + Gv) * (k ^ 2 + l ^ 2) + (1 / δ ^ 2) * (k ^ 2 + l ^ 2) ^ 2
/-- Unapplied defining equation for `dispersionP2`. -/
theorem dispersionP2_def :
    dispersionP2 = fun Fu Fv Gu Gv δ k l ↦
      Fu * Gv - Fv * Gu - (Fu / δ ^ 2 + Gv) * (k ^ 2 + l ^ 2) +
        (1 / δ ^ 2) * (k ^ 2 + l ^ 2) ^ 2 := rfl
/-- Evaluation formula for `dispersionP2`. -/
@[simp, grind =] theorem dispersionP2_apply (Fu Fv Gu Gv δ k l : ℝ) :
    dispersionP2 Fu Fv Gu Gv δ k l =
      Fu * Gv - Fv * Gu - (Fu / δ ^ 2 + Gv) * (k ^ 2 + l ^ 2) +
        (1 / δ ^ 2) * (k ^ 2 + l ^ 2) ^ 2 := rfl

/-- Imaginary constant coefficient `q₂ = -ν k (k ^ 2 + l ^ 2) + ν k Fu`. -/
noncomputable def dispersionQ2 (Fu ν k l : ℝ) : ℝ := -(ν * k * (k ^ 2 + l ^ 2)) + ν * k * Fu
/-- Unapplied defining equation for `dispersionQ2`. -/
theorem dispersionQ2_def :
    dispersionQ2 = fun Fu ν k l ↦ -(ν * k * (k ^ 2 + l ^ 2)) + ν * k * Fu := rfl
/-- Evaluation formula for `dispersionQ2`. -/
@[simp, grind =] theorem dispersionQ2_apply (Fu ν k l : ℝ) :
    dispersionQ2 Fu ν k l = -(ν * k * (k ^ 2 + l ^ 2)) + ν * k * Fu := rfl

/-- Exact determinant expansion of `lam • 1 - steadyStateDispersionMatrix` as the monic complex
quadratic `lam ^ 2 + (p₁ + i q₁) lam + (p₂ + i q₂)`. -/
theorem steadyStateDispersion_det_eq (Fu Fv Gu Gv δ ν k l : ℝ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l).det =
      lam ^ 2 +
        ((dispersionP1 Fu Gv δ k l : ℂ) + Complex.I * (dispersionQ1 ν k : ℂ)) * lam +
        ((dispersionP2 Fu Fv Gu Gv δ k l : ℂ) + Complex.I * (dispersionQ2 Fu ν k l : ℂ)) := by
  rw [Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01,
    Matrix.one_apply_ne h10, smul_eq_mul, mul_one, mul_zero, zero_sub,
    steadyStateDispersionMatrix_zero_zero, steadyStateDispersionMatrix_zero_one,
    steadyStateDispersionMatrix_one_zero, steadyStateDispersionMatrix_one_one,
    dispersionP1_apply, dispersionQ1_apply, dispersionP2_apply, dispersionQ2_apply]
  push_cast; ring

/-- Characteristic equation equivalence for `steadyStateDispersionMatrix`:
`det (lam • 1 - M) = 0` holds if and only if `lam` satisfies the complex dispersion quadratic. -/
theorem steadyStateDispersion_charpoly_iff (Fu Fv Gu Gv δ ν k l : ℝ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l).det = 0 ↔
      lam ^ 2 +
        ((dispersionP1 Fu Gv δ k l : ℂ) + Complex.I * (dispersionQ1 ν k : ℂ)) * lam +
        ((dispersionP2 Fu Fv Gu Gv δ k l : ℂ) + Complex.I * (dispersionQ2 Fu ν k l : ℂ)) = 0 := by
  rw [steadyStateDispersion_det_eq]

/-- Existence of a nonzero eigenvector `M *ᵥ w = lam • w` of `steadyStateDispersionMatrix` is
equivalent to `lam` being a root of the complex dispersion quadratic. -/
theorem steadyStateDispersion_eigenvalue_iff (Fu Fv Gu Gv δ ν k l : ℝ) (lam : ℂ) :
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
        steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l *ᵥ w = lam • w) ↔
      lam ^ 2 +
        ((dispersionP1 Fu Gv δ k l : ℂ) + Complex.I * (dispersionQ1 ν k : ℂ)) * lam +
        ((dispersionP2 Fu Fv Gu Gv δ k l : ℂ) + Complex.I * (dispersionQ2 Fu ν k l : ℂ)) = 0 := by
  rw [← steadyStateDispersion_charpoly_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-! ### 3. Complex-quadratic Hurwitz criterion and dispersion Hurwitz identity -/

private lemma exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  let n : ℝ := √(z.re ^ 2 + z.im ^ 2)
  have hn_nonneg : 0 ≤ n := Real.sqrt_nonneg _
  have hn_sq : n ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have h_add : 0 ≤ (n + z.re) / 2 := by nlinarith [sq_nonneg z.im]
  have h_sub : 0 ≤ (n - z.re) / 2 := by nlinarith [sq_nonneg z.im]
  let u : ℝ := √((n + z.re) / 2)
  let s : ℝ := if 0 ≤ z.im then 1 else -1
  let v : ℝ := s * √((n - z.re) / 2)
  have hu2 : u ^ 2 = (n + z.re) / 2 := Real.sq_sqrt h_add
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hv2 : v ^ 2 = (n - z.re) / 2 := by
    dsimp [v]; rw [mul_pow, hs2, one_mul, Real.sq_sqrt h_sub]
  have huv_sq : (2 * u * v) ^ 2 = z.im ^ 2 := by nlinarith [hu2, hv2, hn_sq]
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hr0 : 0 ≤ √((n - z.re) / 2) := Real.sqrt_nonneg _
  have huv : 2 * u * v = z.im := by
    dsimp [v, s] at huv_sq ⊢
    split_ifs at huv_sq ⊢ with him
    · have hprod : 0 ≤ 2 * u * (1 * √((n - z.re) / 2)) := by positivity
      nlinarith
    · have hprod : 2 * u * (-1 * √((n - z.re) / 2)) ≤ 0 := by nlinarith [mul_nonneg hu0 hr0]
      nlinarith
  refine ⟨⟨u, v⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]; linarith [hu2, hv2]
  · simp only [sq, Complex.mul_im]; linarith [huv]

private lemma exists_roots_complex_quadratic (b c₀ : ℂ) :
    ∃ r₁ r₂ : ℂ, r₁ + r₂ = -b ∧ r₁ * r₂ = c₀ ∧
      ∀ lam : ℂ, lam ^ 2 + b * lam + c₀ = 0 ↔ lam = r₁ ∨ lam = r₂ := by
  obtain ⟨w, hw⟩ := exists_sq_eq_complex (b ^ 2 - 4 * c₀)
  let r₁ : ℂ := (-b + w) / 2
  let r₂ : ℂ := (-b - w) / 2
  have hsum : r₁ + r₂ = -b := by dsimp [r₁, r₂]; ring
  have hprod : r₁ * r₂ = c₀ := by
    calc r₁ * r₂ = (b ^ 2 - w ^ 2) / 4 := by dsimp [r₁, r₂]; ring
      _ = c₀ := by rw [hw]; ring
  refine ⟨r₁, r₂, hsum, hprod, fun lam ↦ ?_⟩
  have hfac : lam ^ 2 + b * lam + c₀ = (lam - r₁) * (lam - r₂) := by
    rw [show b = -(r₁ + r₂) by rw [hsum, neg_neg], ← hprod]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Complex-quadratic Hurwitz theorem (Frank 1946): every complex root of
`lam ^ 2 + (p₁ + i q₁) lam + (p₂ + i q₂) = 0` has strictly negative real part if and only if
`0 < p₁` and `0 < p₁ ^ 2 * p₂ + p₁ * q₁ * q₂ - q₂ ^ 2`. -/
theorem forall_re_neg_complex_quadratic_iff (p₁ q₁ p₂ q₂ : ℝ) :
    (∀ lam : ℂ,
        lam ^ 2 + ((p₁ : ℂ) + Complex.I * (q₁ : ℂ)) * lam +
          ((p₂ : ℂ) + Complex.I * (q₂ : ℂ)) = 0 → lam.re < 0) ↔
      0 < p₁ ∧ 0 < p₁ ^ 2 * p₂ + p₁ * q₁ * q₂ - q₂ ^ 2 := by
  obtain ⟨r₁, r₂, hsum, hprod, hroots⟩ :=
    exists_roots_complex_quadratic
      ((p₁ : ℂ) + Complex.I * (q₁ : ℂ)) ((p₂ : ℂ) + Complex.I * (q₂ : ℂ))
  let a : ℝ := -r₁.re
  let b₁ : ℝ := r₁.im
  let c : ℝ := -r₂.re
  let b₂ : ℝ := r₂.im
  have hp₁ : p₁ = a + c := by have h := congrArg Complex.re hsum; simp [a, c] at h ⊢; linarith
  have hq₁ : q₁ = -(b₁ + b₂) := by
    have h := congrArg Complex.im hsum; simp [b₁, b₂] at h ⊢; linarith
  have hp₂ : p₂ = a * c - b₁ * b₂ := by
    have h := congrArg Complex.re hprod; simp [a, c, b₁, b₂] at h ⊢; linarith
  have hq₂ : q₂ = -(a * b₂ + c * b₁) := by
    have h := congrArg Complex.im hprod; simp [a, c, b₁, b₂] at h ⊢; linarith
  have hhurwitz :
      p₁ ^ 2 * p₂ + p₁ * q₁ * q₂ - q₂ ^ 2 = a * c * ((a + c) ^ 2 + (b₁ - b₂) ^ 2) := by
    rw [hp₁, hq₁, hp₂, hq₂]; ring
  have hall :
      (∀ lam : ℂ,
          lam ^ 2 + ((p₁ : ℂ) + Complex.I * (q₁ : ℂ)) * lam +
            ((p₂ : ℂ) + Complex.I * (q₂ : ℂ)) = 0 → lam.re < 0) ↔
        0 < a ∧ 0 < c := by
    refine ⟨fun h ↦ ⟨neg_pos.mpr (h r₁ ((hroots r₁).mpr (Or.inl rfl))),
      neg_pos.mpr (h r₂ ((hroots r₂).mpr (Or.inr rfl)))⟩, fun ⟨ha, hc⟩ lam hlam ↦ ?_⟩
    rcases (hroots lam).mp hlam with rfl | rfl
    · exact neg_pos.mp ha
    · exact neg_pos.mp hc
  rw [hall, hhurwitz, hp₁]
  refine ⟨fun ⟨ha, hc⟩ ↦ ⟨add_pos ha hc, mul_pos (mul_pos ha hc)
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (add_pos ha hc)) (sq_nonneg _))⟩,
    fun ⟨hac_sum, hpos⟩ ↦ ?_⟩
  have hsq : 0 < (a + c) ^ 2 + (b₁ - b₂) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hac_sum) (sq_nonneg _)
  have hac : 0 < a * c := pos_of_mul_pos_left hpos hsq.le
  exact ⟨by nlinarith, by nlinarith⟩

/-- Algebraic factorization of the imaginary-coupling Hurwitz terms for the dispersion
coefficients: `p₁ * q₁ * q₂ - q₂ ^ 2 = ν ^ 2 * k ^ 2 * (s - Fu) * (s / δ ^ 2 - Gv)` for
`s = k ^ 2 + l ^ 2`. -/
theorem dispersion_hurwitz_eq (Fu Gv δ ν k l : ℝ) :
    dispersionP1 Fu Gv δ k l * dispersionQ1 ν k * dispersionQ2 Fu ν k l -
        dispersionQ2 Fu ν k l ^ 2 =
      ν ^ 2 * k ^ 2 * (k ^ 2 + l ^ 2 - Fu) * ((k ^ 2 + l ^ 2) / δ ^ 2 - Gv) := by
  simp only [dispersionP1_apply, dispersionQ1_apply, dispersionQ2_apply]; ring

/-! ### 4. Sufficiency of bistability, sharp necessity, and boundary counterexamples -/

/-- Whenever `Fu + Gv < 0`, `0 < Fu * Gv - Fv * Gu`, `Fu ≤ 0`, `Gv ≤ 0`, and `0 < δ`, every
eigenvalue of `steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l` has strictly negative real part
for all `ν k l : ℝ`. -/
theorem re_neg_of_dispersion_conditions {Fu Fv Gu Gv δ : ℝ}
    (htr : Fu + Gv < 0) (hdet : 0 < Fu * Gv - Fv * Gu)
    (hFu : Fu ≤ 0) (hGv : Gv ≤ 0) (hδ : 0 < δ)
    (ν k l : ℝ) (lam : ℂ)
    (hlam : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l *ᵥ w = lam • w) :
    lam.re < 0 := by
  rw [steadyStateDispersion_eigenvalue_iff] at hlam
  set s : ℝ := k ^ 2 + l ^ 2
  have hs : 0 ≤ s := by positivity
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hp₁ : 0 < dispersionP1 Fu Gv δ k l := by
    have : 0 ≤ (1 + 1 / δ ^ 2) * s := by positivity
    rw [dispersionP1_apply]; linarith
  have hp₂ : 0 < dispersionP2 Fu Fv Gu Gv δ k l := by
    have hFuδ : Fu / δ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hFu hδ2.le
    have hlin : 0 ≤ -(Fu / δ ^ 2 + Gv) * s := mul_nonneg (by linarith) hs
    have hquad : 0 ≤ (1 / δ ^ 2) * s ^ 2 := by positivity
    rw [dispersionP2_apply]; linarith
  have hq : 0 ≤ dispersionP1 Fu Gv δ k l * dispersionQ1 ν k * dispersionQ2 Fu ν k l -
      dispersionQ2 Fu ν k l ^ 2 := by
    rw [dispersion_hurwitz_eq]
    have h1 : 0 ≤ s - Fu := by linarith
    have h2 : 0 ≤ s / δ ^ 2 - Gv := by linarith [div_nonneg hs hδ2.le]
    positivity
  have hp₁2 : 0 < dispersionP1 Fu Gv δ k l ^ 2 * dispersionP2 Fu Fv Gu Gv δ k l :=
    mul_pos (sq_pos_of_pos hp₁) hp₂
  exact (forall_re_neg_complex_quadratic_iff
    (dispersionP1 Fu Gv δ k l) (dispersionQ1 ν k)
    (dispersionP2 Fu Fv Gu Gv δ k l) (dispersionQ2 Fu ν k l)).mpr ⟨hp₁, by linarith⟩ lam hlam

/-- Linearized spectral stability of a bistable homogeneous steady state: if
`IsBistableSteadyState F G U₀ V₀` and `0 < δ`, then for all `ν k l : ℝ`, every eigenvalue `lam`
of the Fourier dispersion problem at `(U₀, V₀)` satisfies `lam.re < 0`. -/
theorem re_neg_of_isBistableSteadyState {F G : ℝ × ℝ → ℝ} {U₀ V₀ δ : ℝ}
    (hbs : IsBistableSteadyState F G U₀ V₀) (hδ : 0 < δ) (ν k l : ℝ) (lam : ℂ)
    (hlam : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      steadyStateDispersionMatrix
        (partialU F U₀ V₀) (partialV F U₀ V₀) (partialU G U₀ V₀) (partialV G U₀ V₀)
        δ ν k l *ᵥ w = lam • w) :
    lam.re < 0 :=
  re_neg_of_dispersion_conditions (add_neg hbs.2.1 hbs.2.2.1) hbs.2.2.2 hbs.2.1.le hbs.2.2.1.le
    hδ ν k l lam hlam

/-- Sharp necessary conditions from uniform Fourier-mode dispersion stability: if there exists
`δ₀ > 0` such that for all `δ ∈ Ioo 0 δ₀`, all `ν ≥ 0`, and all `k l : ℝ`, every root `lam` of
the dispersion quadratic has `lam.re < 0`, then `Fu + Gv < 0`, `0 < Fu * Gv - Fv * Gu`,
`Fu ≤ 0`, and `Gv ≤ 0`. -/
theorem steadyState_necessary_conditions {Fu Fv Gu Gv δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hstab : ∀ δ ∈ Ioo 0 δ₀, ∀ ν ≥ 0, ∀ k l : ℝ, ∀ lam : ℂ,
      lam ^ 2 +
          ((dispersionP1 Fu Gv δ k l : ℂ) + Complex.I * (dispersionQ1 ν k : ℂ)) * lam +
          ((dispersionP2 Fu Fv Gu Gv δ k l : ℂ) + Complex.I * (dispersionQ2 Fu ν k l : ℂ)) = 0 →
        lam.re < 0) :
    Fu + Gv < 0 ∧ 0 < Fu * Gv - Fv * Gu ∧ Fu ≤ 0 ∧ Gv ≤ 0 := by
  have hhurwitz : ∀ δ ∈ Ioo 0 δ₀, ∀ ν ≥ 0, ∀ k l : ℝ,
      0 < dispersionP1 Fu Gv δ k l ∧
        0 < dispersionP1 Fu Gv δ k l ^ 2 * dispersionP2 Fu Fv Gu Gv δ k l +
          dispersionP1 Fu Gv δ k l * dispersionQ1 ν k * dispersionQ2 Fu ν k l -
          dispersionQ2 Fu ν k l ^ 2 := fun δ hδ ν hν k l ↦
    (forall_re_neg_complex_quadratic_iff _ _ _ _).mp (hstab δ hδ ν hν k l)
  have hδ₁ : δ₀ / 2 ∈ Ioo 0 δ₀ := ⟨by linarith, by linarith⟩
  obtain ⟨hp1_0, hp2_0⟩ := hhurwitz (δ₀ / 2) hδ₁ 0 le_rfl 0 0
  have heq_p1 : dispersionP1 Fu Gv (δ₀ / 2) 0 0 = -(Fu + Gv) := by rw [dispersionP1_apply]; ring
  have heq_p2 :
      dispersionP1 Fu Gv (δ₀ / 2) 0 0 ^ 2 * dispersionP2 Fu Fv Gu Gv (δ₀ / 2) 0 0 +
          dispersionP1 Fu Gv (δ₀ / 2) 0 0 * dispersionQ1 0 0 * dispersionQ2 Fu 0 0 0 -
          dispersionQ2 Fu 0 0 0 ^ 2 =
        (Fu + Gv) ^ 2 * (Fu * Gv - Fv * Gu) := by
    simp only [dispersionP1_apply, dispersionQ1_apply, dispersionP2_apply, dispersionQ2_apply]
    ring
  rw [heq_p1] at hp1_0; rw [heq_p2] at hp2_0
  have htr : Fu + Gv < 0 := by linarith
  have hdet : 0 < Fu * Gv - Fv * Gu := pos_of_mul_pos_right hp2_0 (sq_nonneg _)
  have hFu_nonpos : Fu ≤ 0 := by
    by_contra! hFu_pos
    let D : ℝ := Fu * Gv - Fv * Gu
    let α : ℝ := √((D + 1) / Fu)
    have hFu_α : D - Fu * α ^ 2 = -1 := by
      have hα_sq : α ^ 2 = (D + 1) / Fu := Real.sq_sqrt (by dsimp [D]; positivity)
      rw [hα_sq, mul_div_cancel₀ _ hFu_pos.ne']; ring
    let C : ℝ := |α ^ 4 - Gv * α ^ 2| + 1
    have hC_ge : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg (α ^ 4 - Gv * α ^ 2)]
    have hC_pos : 0 < C := by linarith
    let δ : ℝ := min (δ₀ / 2) (1 / (2 * C))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_mem : δ ∈ Ioo 0 δ₀ := ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hδ_le_inv : δ ≤ 1 / (2 * C) := min_le_right _ _
    have hδ_le_one : δ ≤ 1 := hδ_le_inv.trans ((div_le_one (by positivity)).mpr (by linarith))
    have hδ2_le : C * δ ^ 2 ≤ 1 / 2 := by
      calc C * δ ^ 2 ≤ C * (1 / (2 * C)) :=
            mul_le_mul_of_nonneg_left ((by nlinarith : δ ^ 2 ≤ δ).trans hδ_le_inv) hC_pos.le
        _ = 1 / 2 := by field_simp
    obtain ⟨_, hH⟩ := hhurwitz δ hδ_mem 0 le_rfl 0 (α * δ)
    have hH_eq :
        dispersionP1 Fu Gv δ 0 (α * δ) ^ 2 * dispersionP2 Fu Fv Gu Gv δ 0 (α * δ) +
            dispersionP1 Fu Gv δ 0 (α * δ) * dispersionQ1 0 0 * dispersionQ2 Fu 0 0 (α * δ) -
            dispersionQ2 Fu 0 0 (α * δ) ^ 2 =
          dispersionP1 Fu Gv δ 0 (α * δ) ^ 2 * dispersionP2 Fu Fv Gu Gv δ 0 (α * δ) := by
      simp only [dispersionQ1_apply, dispersionQ2_apply]; ring
    rw [hH_eq] at hH
    have hp2_pos : 0 < dispersionP2 Fu Fv Gu Gv δ 0 (α * δ) :=
      pos_of_mul_pos_right hH (sq_nonneg _)
    have hp2_eq : dispersionP2 Fu Fv Gu Gv δ 0 (α * δ) =
        (D - Fu * α ^ 2) + (α ^ 4 - Gv * α ^ 2) * δ ^ 2 := by
      rw [dispersionP2_apply]; dsimp [D]; have := hδ_pos.ne'; field_simp; ring
    have herr : (α ^ 4 - Gv * α ^ 2) * δ ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_abs_self (α ^ 4 - Gv * α ^ 2)])
        (sq_nonneg δ)).trans hδ2_le
    rw [hp2_eq, hFu_α] at hp2_pos; linarith
  have hGv_nonpos : Gv ≤ 0 := by
    by_contra! hGv_pos
    let δ : ℝ := δ₀ / 2
    have hδ_pos : 0 < δ := hδ₁.1
    have hFu_neg : Fu < 0 := by linarith
    let k : ℝ := δ * √(Gv / 2)
    have hk_pos : 0 < k := mul_pos hδ_pos (Real.sqrt_pos.mpr (by linarith))
    have hk_div : (k ^ 2 + 0 ^ 2) / δ ^ 2 - Gv = -(Gv / 2) := by
      have hk_sq : k ^ 2 = δ ^ 2 * (Gv / 2) := by
        dsimp [k]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hk_sq]; have := hδ_pos.ne'; field_simp; ring
    let A : ℝ := dispersionP1 Fu Gv δ k 0 ^ 2 * dispersionP2 Fu Fv Gu Gv δ k 0
    let B : ℝ := k ^ 2 * (k ^ 2 + 0 ^ 2 - Fu) * (Gv / 2)
    have hB_pos : 0 < B := by
      dsimp [B]; have : 0 < k ^ 2 + 0 ^ 2 - Fu := by linarith [sq_nonneg k]
      positivity
    let ν : ℝ := |A| / B + 1
    have hν_ge1 : 1 ≤ ν := by have : 0 ≤ |A| / B := by positivity
                              dsimp [ν]; linarith
    obtain ⟨_, hH⟩ := hhurwitz δ hδ₁ ν (by linarith) k 0
    have hdh := dispersion_hurwitz_eq Fu Gv δ ν k 0
    rw [hk_div] at hdh
    have hsub : dispersionP1 Fu Gv δ k 0 * dispersionQ1 ν k * dispersionQ2 Fu ν k 0 -
        dispersionQ2 Fu ν k 0 ^ 2 = -(B * ν ^ 2) := by rw [hdh]; dsimp [B]; ring
    have hrew : dispersionP1 Fu Gv δ k 0 ^ 2 * dispersionP2 Fu Fv Gu Gv δ k 0 +
        dispersionP1 Fu Gv δ k 0 * dispersionQ1 ν k * dispersionQ2 Fu ν k 0 -
        dispersionQ2 Fu ν k 0 ^ 2 = A - B * ν ^ 2 := by dsimp only [A]; linarith
    rw [hrew] at hH
    have hBν : |A| + B ≤ B * ν ^ 2 := by
      calc |A| + B = B * ν := by dsimp [ν]; field_simp
        _ ≤ B * ν ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hB_pos.le
    linarith [le_abs_self A]
  exact ⟨htr, hdet, hFu_nonpos, hGv_nonpos⟩

/-- Matrix-eigenvalue formulation of `steadyState_necessary_conditions`. -/
theorem steadyState_necessary_conditions_of_eigenvalues {Fu Fv Gu Gv δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hstab : ∀ δ ∈ Ioo 0 δ₀, ∀ ν ≥ 0, ∀ k l : ℝ, ∀ lam : ℂ,
      (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
          steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l *ᵥ w = lam • w) →
        lam.re < 0) :
    Fu + Gv < 0 ∧ 0 < Fu * Gv - Fv * Gu ∧ Fu ≤ 0 ∧ Gv ≤ 0 :=
  steadyState_necessary_conditions hδ₀ fun δ hδ ν hν k l lam hq ↦
    hstab δ hδ ν hν k l lam
      ((steadyStateDispersion_eigenvalue_iff Fu Fv Gu Gv δ ν k l lam).mpr hq)

/-- Exact characterization of uniform Fourier-mode dispersion stability across `δ ∈ Ioo 0 δ₀` and
`ν ≥ 0`: stability holds for some `δ₀ > 0` if and only if `Fu + Gv < 0`,
`0 < Fu * Gv - Fv * Gu`, `Fu ≤ 0`, and `Gv ≤ 0`. -/
theorem uniform_dispersion_stability_iff (Fu Fv Gu Gv : ℝ) :
    (∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ ν ≥ 0, ∀ k l : ℝ, ∀ lam : ℂ,
      (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
          steadyStateDispersionMatrix Fu Fv Gu Gv δ ν k l *ᵥ w = lam • w) →
        lam.re < 0) ↔
      Fu + Gv < 0 ∧ 0 < Fu * Gv - Fv * Gu ∧ Fu ≤ 0 ∧ Gv ≤ 0 :=
  ⟨fun ⟨_, hδ₀, hstab⟩ ↦ steadyState_necessary_conditions_of_eigenvalues hδ₀ hstab,
    fun ⟨htr, hdet, hFu, hGv⟩ ↦ ⟨1, one_pos, fun _ hδ ν _ k l lam hlam ↦
      re_neg_of_dispersion_conditions htr hdet hFu hGv hδ.1 ν k l lam hlam⟩⟩

/-- Boundary counterexample for strict `F_u < 0` in the dispersion necessity argument: the smooth
system `F₁(u, v) = v`, `G₁(u, v) = -u - v` has `(0, 0)` as a homogeneous steady state with
`F_u(0, 0) = 0`, yet every dispersion eigenvalue has strictly negative real part for all `δ > 0`,
`ν : ℝ`, and `k l : ℝ`. -/
theorem errata_appendix_strict_fu_counterexample :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -p.1 - p.2) ∧
      IsHomogeneousSteadyState (fun p : ℝ × ℝ ↦ p.2) (fun p : ℝ × ℝ ↦ -p.1 - p.2) 0 0 ∧
      partialU (fun p : ℝ × ℝ ↦ p.2) 0 0 = 0 ∧
      ¬ partialU (fun p : ℝ × ℝ ↦ p.2) 0 0 < 0 ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ (ν k l : ℝ) (lam : ℂ),
        (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
          steadyStateDispersionMatrix
            (partialU (fun p : ℝ × ℝ ↦ p.2) 0 0)
            (partialV (fun p : ℝ × ℝ ↦ p.2) 0 0)
            (partialU (fun p : ℝ × ℝ ↦ -p.1 - p.2) 0 0)
            (partialV (fun p : ℝ × ℝ ↦ -p.1 - p.2) 0 0)
            δ ν k l *ᵥ w = lam • w) →
        lam.re < 0 := by
  have hFu : partialU (fun p : ℝ × ℝ ↦ p.2) 0 0 = 0 := by simp [partialU_def]
  have hFv : partialV (fun p : ℝ × ℝ ↦ p.2) 0 0 = 1 := by simp [partialV_def]
  have hGu : partialU (fun p : ℝ × ℝ ↦ -p.1 - p.2) 0 0 = -1 := by simp [partialU_def]
  have hGv : partialV (fun p : ℝ × ℝ ↦ -p.1 - p.2) 0 0 = -1 := by simp [partialV_def]
  refine ⟨contDiff_snd, ContDiff.sub (ContDiff.neg contDiff_fst) contDiff_snd, by simp, hFu,
    by simp [hFu], fun {δ} hδ ν k l lam hlam ↦ ?_⟩
  rw [hFu, hFv, hGu, hGv] at hlam
  exact re_neg_of_dispersion_conditions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hδ ν k l lam hlam

/-- Boundary counterexample for strict `G_v < 0` in the dispersion necessity argument: the smooth
system `F₂(u, v) = -u + v`, `G₂(u, v) = -u` has `(0, 0)` as a homogeneous steady state with
`G_v(0, 0) = 0`, yet every dispersion eigenvalue has strictly negative real part for all `δ > 0`,
`ν : ℝ`, and `k l : ℝ`. -/
theorem errata_appendix_strict_gv_counterexample :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -p.1 + p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -p.1) ∧
      IsHomogeneousSteadyState (fun p : ℝ × ℝ ↦ -p.1 + p.2) (fun p : ℝ × ℝ ↦ -p.1) 0 0 ∧
      partialV (fun p : ℝ × ℝ ↦ -p.1) 0 0 = 0 ∧
      ¬ partialV (fun p : ℝ × ℝ ↦ -p.1) 0 0 < 0 ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ (ν k l : ℝ) (lam : ℂ),
        (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
          steadyStateDispersionMatrix
            (partialU (fun p : ℝ × ℝ ↦ -p.1 + p.2) 0 0)
            (partialV (fun p : ℝ × ℝ ↦ -p.1 + p.2) 0 0)
            (partialU (fun p : ℝ × ℝ ↦ -p.1) 0 0)
            (partialV (fun p : ℝ × ℝ ↦ -p.1) 0 0)
            δ ν k l *ᵥ w = lam • w) →
        lam.re < 0 := by
  have hFu : partialU (fun p : ℝ × ℝ ↦ -p.1 + p.2) 0 0 = -1 := by simp [partialU_def]
  have hFv : partialV (fun p : ℝ × ℝ ↦ -p.1 + p.2) 0 0 = 1 := by simp [partialV_def]
  have hGu : partialU (fun p : ℝ × ℝ ↦ -p.1) 0 0 = -1 := by simp [partialU_def]
  have hGv : partialV (fun p : ℝ × ℝ ↦ -p.1) 0 0 = 0 := by simp [partialV_def]
  refine ⟨ContDiff.add (ContDiff.neg contDiff_fst) contDiff_snd, ContDiff.neg contDiff_fst,
    by simp, hGv, by simp [hGv], fun {δ} hδ ν k l lam hlam ↦ ?_⟩
  rw [hFu, hFv, hGu, hGv] at hlam
  exact re_neg_of_dispersion_conditions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hδ ν k l lam hlam

end Papers.arxiv_2310_13846
