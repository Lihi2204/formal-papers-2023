module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.RicciCurvature
public import Papers.arxiv_2308_13308.Geodesics
public import Papers.arxiv_2308_13308.FLRWBase
public import Papers.arxiv_2308_13308.Minkowski

import Papers.arxiv_2308_13308.AdaptedCalculus
import Papers.arxiv_2308_13308.DConnection
import Papers.arxiv_2308_13308.Curvature
import Papers.arxiv_2308_13308.FieldEquations
import Papers.arxiv_2308_13308.MinkowskiAnsatz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Errata Counterexamples for Sections 2–4 and Appendix A

Formalizes explicit, non-degenerate counterexamples under standard Lean axioms demonstrating
mathematical discrepancies in `arXiv:2308.13308v1` across Sections 2, 3, 4, and Appendix A, while
verifying all standing hypotheses (symmetric, nondegenerate, `C²` base metrics, `C²` conformal
factors, and invertible vertical geodesic Hessian metrics).

## Main declarations

* Section 2 (Ricci and scalar curvature contractions): `eq245_paperRicciL_counterexample`,
  `eq249_paperRicciM_counterexample`, `eq257_paperVertRicci_counterexample`,
  `eq269_271_horizScalarR_counterexample`, `eq279_283_vertScalarS_counterexample`.
* Section 3 (geodesic inverse metric, spray coefficient/bracket, Lagrange part):
  `eq316_geodMetricTildeInv_counterexample`, `eq316_sigma_power_clash_counterexample`,
  `paperEq325SprayBracket`, `paperEq324SprayCoeff`, `eq324_sprayCoeff_counterexample`,
  `eq325_sprayBracket_counterexample`, `paperEq341La`, `eq341_lagrangeGeodPart_counterexample`.
* Section 4 (4D Minkowski Ricci, scalars, fluid sign, and diagonal field equations):
  `eq375_376_minkowskiScalars_counterexample`, `paperMinkowskiRicciR`, `paperMinkowskiRicciS`,
  `eq373_374_minkowskiRicci_counterexample`, `eq387_395_fluid_sign_counterexample`,
  `sec4_flatFieldEquations_counterexample`.
* Appendix A (FLRW Cartan nonlinear connection): `appendixA_eq682_counterexample`.

## Source correspondence

* `apssamp.tex`: Eqs. (245), (249), (257), (269)--(271), (279), (283) in Section 2; Eqs. (316),
  (324)--(325), (341) in Section 3; Eqs. (373)--(376), (387), (395), and (406)--(415) in
  Section 4; Eq. (682) in Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology
open scoped ContDiff

/-! ### Private Calculus and Metric Helpers -/

section PrivateHelpers

private abbrev Vec4 := EuclideanSpace ℝ (Fin 4)
private abbrev Prod4 := Vec4 × Vec4

private def qPoly (a1 a2 b2 c1 c2 : ℝ) (q : Prod4) : ℝ :=
  a1 * q.1 0 + a2 * q.1 0 ^ 2 + b2 * q.1 1 ^ 2 + c1 * q.2 0 + c2 * q.2 0 ^ 2

private lemma contDiffAt_qPoly (a1 a2 b2 c1 c2 : ℝ) (p : Prod4) :
    ContDiffAt ℝ 2 (qPoly a1 a2 b2 c1 c2) p := by
  let x0 : Prod4 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ Vec4 Vec4)
  let x1 : Prod4 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp (ContinuousLinearMap.fst ℝ Vec4 Vec4)
  let y0 : Prod4 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (ContinuousLinearMap.snd ℝ Vec4 Vec4)
  have hfun : qPoly a1 a2 b2 c1 c2 = fun q ↦
      a1 * x0 q + a2 * (x0 q) ^ 2 + b2 * (x1 q) ^ 2 + c1 * y0 q + c2 * (y0 q) ^ 2 := rfl
  rw [hfun]
  exact (((((contDiff_const.mul x0.contDiff).add (contDiff_const.mul (x0.contDiff.pow 2))).add
    (contDiff_const.mul (x1.contDiff.pow 2))).add (contDiff_const.mul y0.contDiff)).add
    (contDiff_const.mul (y0.contDiff.pow 2))).contDiffAt

private lemma hasFDerivAt_coord_sq (c : ℝ) (i : Fin 4) (x : Vec4) :
    HasFDerivAt (fun z : Vec4 ↦ c * z i ^ 2)
      ((2 * c * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x i) (x i) := by
    have h := (hasDerivAt_pow 2 (x i)).const_mul c
    refine h.congr_deriv ?_
    ring
  have hcomp : (fun z : Vec4 ↦ c * z i ^ 2) =
      (fun t : ℝ ↦ c * t ^ 2) ∘ EuclideanSpace.proj (𝕜 := ℝ) i := rfl
  rw [hcomp]
  exact hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma horizPartial_qPoly (a1 a2 b2 c1 c2 : ℝ) (mu : Fin 4) (q : Prod4) :
    horizPartial (qPoly a1 a2 b2 c1 c2) mu q =
      (if mu = 0 then a1 + 2 * a2 * q.1 0 else 0) +
        (if mu = 1 then 2 * b2 * q.1 1 else 0) := by
  let p0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have htot : HasFDerivAt (fun z ↦ qPoly a1 a2 b2 c1 c2 (z, q.2))
      (a1 • p0 + (2 * a2 * q.1 0) • p0 + (2 * b2 * q.1 1) • p1) q.1 :=
    ((((p0.hasFDerivAt.const_mul a1).add (hasFDerivAt_coord_sq a2 0 q.1)).add
      (hasFDerivAt_coord_sq b2 1 q.1)).add_const (c1 * q.2 0)).add_const (c2 * q.2 0 ^ 2)
  rw [horizPartial_apply, htot.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.proj, PiLp.proj_apply,
    PiLp.single_apply]
  fin_cases mu <;> norm_num

private lemma vertPartial_qPoly (a1 a2 b2 c1 c2 : ℝ) (a : Fin 4) (q : Prod4) :
    vertPartial (qPoly a1 a2 b2 c1 c2) a q =
      if a = 0 then c1 + 2 * c2 * q.2 0 else 0 := by
  let p0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have htot : HasFDerivAt (fun w ↦ qPoly a1 a2 b2 c1 c2 (q.1, w))
      (c1 • p0 + (2 * c2 * q.2 0) • p0) q.2 := by
    have h := ((p0.hasFDerivAt.const_mul c1).add (hasFDerivAt_coord_sq c2 0 q.2)).const_add
      (a1 * q.1 0 + a2 * q.1 0 ^ 2 + b2 * q.1 1 ^ 2)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [qPoly, p0, EuclideanSpace.proj]; ring
  rw [vertPartial_apply, htot.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, p0, EuclideanSpace.proj, PiLp.proj_apply,
    PiLp.single_apply]
  fin_cases a <;> norm_num

private lemma horizPartial2_qPoly (a1 a2 b2 c1 c2 : ℝ) (mu nu : Fin 4) (q : Prod4) :
    horizPartial (horizPartial (qPoly a1 a2 b2 c1 c2) mu) nu q =
      (if mu = 0 ∧ nu = 0 then 2 * a2 else 0) +
        (if mu = 1 ∧ nu = 1 then 2 * b2 else 0) := by
  let p0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hfun : (fun z ↦ horizPartial (qPoly a1 a2 b2 c1 c2) mu (z, q.2)) = fun z ↦
      (if mu = 0 then a1 + 2 * a2 * z 0 else 0) + (if mu = 1 then 2 * b2 * z 1 else 0) :=
    funext fun z ↦ horizPartial_qPoly a1 a2 b2 c1 c2 mu (z, q.2)
  have hfd : HasFDerivAt (fun z : Vec4 ↦
        (if mu = 0 then a1 + 2 * a2 * z 0 else 0) + (if mu = 1 then 2 * b2 * z 1 else 0))
      ((if mu = 0 then 2 * a2 else 0) • p0 + (if mu = 1 then 2 * b2 else 0) • p1) q.1 := by
    have h1 : HasFDerivAt (fun z : Vec4 ↦
          (if mu = 0 then a1 else 0) + (if mu = 0 then 2 * a2 else 0) * p0 z)
        ((if mu = 0 then 2 * a2 else 0) • p0) q.1 :=
      (p0.hasFDerivAt.const_mul _).const_add _
    have h2 : HasFDerivAt (fun z : Vec4 ↦ (if mu = 1 then 2 * b2 else 0) * p1 z)
        ((if mu = 1 then 2 * b2 else 0) • p1) q.1 :=
      p1.hasFDerivAt.const_mul _
    refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    split_ifs <;> simp [p0, p1, EuclideanSpace.proj]
  rw [horizPartial_apply, hfun, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.proj, PiLp.proj_apply,
    PiLp.single_apply]
  fin_cases mu <;> fin_cases nu <;> norm_num

private lemma vertPartial2_qPoly (a1 a2 b2 c1 c2 : ℝ) (a b : Fin 4) (q : Prod4) :
    vertPartial (vertPartial (qPoly a1 a2 b2 c1 c2) a) b q =
      if a = 0 ∧ b = 0 then 2 * c2 else 0 := by
  let p0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hfun : (fun w ↦ vertPartial (qPoly a1 a2 b2 c1 c2) a (q.1, w)) =
      fun w ↦ if a = 0 then c1 + 2 * c2 * w 0 else 0 :=
    funext fun w ↦ vertPartial_qPoly a1 a2 b2 c1 c2 a (q.1, w)
  have hfd : HasFDerivAt (fun w : Vec4 ↦ if a = 0 then c1 + 2 * c2 * w 0 else 0)
      ((if a = 0 then 2 * c2 else 0) • p0) q.2 := by
    have h : HasFDerivAt (fun w : Vec4 ↦
          (if a = 0 then c1 else 0) + (if a = 0 then 2 * c2 else 0) * p0 w)
        ((if a = 0 then 2 * c2 else 0) • p0) q.2 :=
      (p0.hasFDerivAt.const_mul _).const_add _
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    split_ifs <;> simp [p0, EuclideanSpace.proj]
  rw [vertPartial_apply, hfun, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul, p0, EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma horizPartial_sigmaFactor_lin (a1 c1 : ℝ) (mu : Fin 4) (q : Prod4) :
    horizPartial (sigmaFactor (qPoly a1 0 0 c1 0)) mu q =
      sigmaFactor (qPoly a1 0 0 c1 0) q * (if mu = 0 then a1 else 0) := by
  have hd : DifferentiableAt ℝ (qPoly a1 0 0 c1 0) q :=
    (contDiffAt_qPoly a1 0 0 c1 0 q).differentiableAt (by norm_num)
  have h1 : horizPartial (sigmaFactor (qPoly a1 0 0 c1 0)) mu q =
      horizPartial (fun r ↦ Real.exp (qPoly a1 0 0 c1 0 r)) mu q := by
    congr 1; exact funext (sigmaFactor_def _)
  rw [h1, horizPartial_exp hd mu, horizPartial_qPoly, sigmaFactor_def]
  simp

private lemma vertPartial_sigmaFactor_lin (a1 c1 : ℝ) (a : Fin 4) (q : Prod4) :
    vertPartial (sigmaFactor (qPoly a1 0 0 c1 0)) a q =
      sigmaFactor (qPoly a1 0 0 c1 0) q * (if a = 0 then c1 else 0) := by
  have hd : DifferentiableAt ℝ (qPoly a1 0 0 c1 0) q :=
    (contDiffAt_qPoly a1 0 0 c1 0 q).differentiableAt (by norm_num)
  have h1 : vertPartial (sigmaFactor (qPoly a1 0 0 c1 0)) a q =
      vertPartial (fun r ↦ Real.exp (qPoly a1 0 0 c1 0 r)) a q := by
    congr 1; exact funext (sigmaFactor_def _)
  rw [h1, vertPartial_exp hd a, vertPartial_qPoly, sigmaFactor_def]
  simp

private lemma diffAt_sigmaFactor_qPoly_right (a1 c1 : ℝ) (q : Prod4) :
    DifferentiableAt ℝ (fun w ↦ sigmaFactor (qPoly a1 0 0 c1 0) (q.1, w)) q.2 := by
  have hsf : (fun w ↦ sigmaFactor (qPoly a1 0 0 c1 0) (q.1, w)) =
      Real.exp ∘ fun w ↦ qPoly a1 0 0 c1 0 (q.1, w) := funext fun w ↦ sigmaFactor_def _ _
  rw [hsf]
  exact (Real.contDiff_exp.contDiffAt.comp q.2 ((contDiffAt_qPoly a1 0 0 c1 0 q).comp q.2
    (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num)

private lemma vertPartial2_sigmaFactor_lin (a1 c1 : ℝ) (a b : Fin 4) (q : Prod4) :
    vertPartial (vertPartial (sigmaFactor (qPoly a1 0 0 c1 0)) a) b q =
      sigmaFactor (qPoly a1 0 0 c1 0) q *
        (if a = 0 then c1 else 0) * (if b = 0 then c1 else 0) := by
  have hfun : (fun w ↦ vertPartial (sigmaFactor (qPoly a1 0 0 c1 0)) a (q.1, w)) =
      fun w ↦ sigmaFactor (qPoly a1 0 0 c1 0) (q.1, w) * (if a = 0 then c1 else 0) :=
    funext fun w ↦ vertPartial_sigmaFactor_lin a1 c1 a (q.1, w)
  rw [vertPartial_apply, hfun, ((diffAt_sigmaFactor_qPoly_right a1 c1 q).hasFDerivAt.mul_const
    _).fderiv]
  simp only [smul_apply, smul_eq_mul, ← vertPartial_apply]
  rw [vertPartial_sigmaFactor_lin]
  ring

private lemma vertPartial_horizPartial_sigmaFactor_lin (a1 c1 : ℝ) (mu b : Fin 4) (q : Prod4) :
    vertPartial (horizPartial (sigmaFactor (qPoly a1 0 0 c1 0)) mu) b q =
      sigmaFactor (qPoly a1 0 0 c1 0) q *
        (if mu = 0 then a1 else 0) * (if b = 0 then c1 else 0) := by
  have hfun : (fun w ↦ horizPartial (sigmaFactor (qPoly a1 0 0 c1 0)) mu (q.1, w)) =
      fun w ↦ sigmaFactor (qPoly a1 0 0 c1 0) (q.1, w) * (if mu = 0 then a1 else 0) :=
    funext fun w ↦ horizPartial_sigmaFactor_lin a1 c1 mu (q.1, w)
  rw [vertPartial_apply, hfun, ((diffAt_sigmaFactor_qPoly_right a1 c1 q).hasFDerivAt.mul_const
    _).fderiv]
  simp only [smul_apply, smul_eq_mul, ← vertPartial_apply]
  rw [vertPartial_sigmaFactor_lin]
  ring

private lemma partialDeriv_minkowski_zero (x : Vec4) (a b c : Fin 4) :
    FinslerGeometry.partialDeriv
        (fun z ↦ metricMatrix (fun _ : Vec4 ↦ minkowskiPlusMinus) z a b) x c = 0 := by
  have hfun : (fun z ↦ metricMatrix (fun _ : Vec4 ↦ minkowskiPlusMinus) z a b) =
      fun _ ↦ Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a b :=
    funext fun z ↦ metricMatrix_minkowskiPlusMinus_apply z a b
  rw [hfun, FinslerGeometry.partialDeriv_apply, fderiv_const_apply]; rfl

private lemma partialDeriv_minkowskiInv_zero (x : Vec4) (a b c : Fin 4) :
    FinslerGeometry.partialDeriv
        (fun z ↦ metricInv (fun _ : Vec4 ↦ minkowskiPlusMinus) z a b) x c = 0 := by
  have hfun : (fun z ↦ metricInv (fun _ : Vec4 ↦ minkowskiPlusMinus) z a b) =
      fun _ ↦ Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) a b :=
    funext fun z ↦ metricInv_minkowskiPlusMinus_apply z a b
  rw [hfun, FinslerGeometry.partialDeriv_apply, fderiv_const_apply]; rfl

private lemma baseChristoffelFirstKind_minkowski_zero (x : Vec4) (b c mu : Fin 4) :
    baseChristoffelFirstKind (fun _ : Vec4 ↦ minkowskiPlusMinus) x b c mu = 0 := by
  simp [baseChristoffelFirstKind_def, FinslerGeometry.partialDeriv_apply, fderiv_const_apply]

private lemma geodMetricTildeMatrix_lin_y0 (a1 : ℝ) :
    let γ : Vec4 → Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := fun _ ↦ minkowskiPlusMinus
    let f : Prod4 → ℝ := qPoly a1 0 0 1 0
    let p : Prod4 := (0, EuclideanSpace.single 0 1)
    let e : ℝ := Real.exp 1
    geodMetricTildeMatrix γ f p = Matrix.diagonal ![(7 / 2) * e, -e, -e, -e] ∧
      IsUnit (geodMetricTildeMatrix γ f p).det ∧
      geodMetricTildeInv γ f p = Matrix.diagonal ![2 / (7 * e), -e⁻¹, -e⁻¹, -e⁻¹] := by
  intro γ f p e
  have hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2 :=
    (contDiffAt_qPoly a1 0 0 1 0 p).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hfp : f p = 1 := by simp [f, qPoly, p]
  have hσ : sigmaFactor f p = e := by rw [sigmaFactor_def, hfp]
  have hE : absEnergy γ f p = e := by
    rw [absEnergy_def, hσ, Fin.sum_univ_four]
    simp [γ, p, PiLp.single_apply]
  have he_ne : e ≠ 0 := Real.exp_ne_zero 1
  have hmat : geodMetricTildeMatrix γ f p = Matrix.diagonal ![(7 / 2) * e, -e, -e, -e] := by
    ext c d
    dsimp only [γ]
    rw [geodMetricTildeMatrix_apply, geodMetricTilde_eq hf minkowskiPlusMinus_isSymm c d,
      vertPartial_sigmaFactor_lin a1 1 c p, vertPartial_sigmaFactor_lin a1 1 d p,
      vertPartial2_sigmaFactor_lin a1 1 c d p, hE, hσ,
      metricMatrix_minkowskiPlusMinus_apply, Fin.sum_univ_four]
    simp only [p, PiLp.single_apply, Matrix.diagonal_apply]
    fin_cases c <;> fin_cases d <;> norm_num
    field_simp [he_ne]; ring
  have hdet_ne : (geodMetricTildeMatrix γ f p).det ≠ 0 := by
    rw [hmat, Matrix.det_diagonal]
    intro h
    simp [Fin.prod_univ_four, he_ne] at h
  have hunit : IsUnit (geodMetricTildeMatrix γ f p).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hinv : geodMetricTildeInv γ f p = Matrix.diagonal ![2 / (7 * e), -e⁻¹, -e⁻¹, -e⁻¹] := by
    rw [geodMetricTildeInv_def, hmat]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [he_ne]
  exact ⟨hmat, hunit, hinv⟩

end PrivateHelpers

/-! ### 1. Section 2 Counterexamples (Eqs. (245), (249), (257), (269)--(271), (279), (283)) -/

section Section2Counterexamples

/-- Counterexample to Eq. (245) of `apssamp.tex`: on flat 4D Minkowski spacetime `γ = η` with
`N = 0` and `f(x, y) = (x 1)²` at `p = (0, 0)`, `repairedRicciL γ N f p 1 1 = -6` whereas
`paperRicciL γ N f p 1 1 = 0`. -/
theorem eq245_paperRicciL_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ (q.1 1) ^ 2
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧
      repairedRicciL γ N f p 1 1 = -6 ∧ paperRicciL γ N f p 1 1 = 0 ∧
      repairedRicciL γ N f p 1 1 ≠ paperRicciL γ N f p 1 1 := by
  intro γ N f p
  have hf_eq : f = qPoly 0 0 1 0 0 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 0 0 1 0 0 p
  have h2 (mu nu : Fin 4) :
      horizPartial (horizPartial f mu) nu p = if mu = 1 ∧ nu = 1 then 2 else 0 := by
    rw [hf_eq, horizPartial2_qPoly]; fin_cases mu <;> fin_cases nu <;> norm_num
  have hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm :=
    Filter.Eventually.of_forall fun _ ↦ minkowskiPlusMinus_isSymm
  have hrep : repairedRicciL γ N f p 1 1 = -6 := by
    dsimp only [γ, N]
    rw [repairedRicciL_eq_symmCore _ hsymm hf (fun _ _ ↦ differentiableAt_const _) 1 1,
      horizCovDerivF_minkowskiPlusMinus, horizLaplacianF_minkowskiPlusMinus,
      metricMatrix_minkowskiPlusMinus_apply]
    simp only [h2]; norm_num
  have hpap : paperRicciL γ N f p 1 1 = 0 := by
    dsimp only [γ, N]
    rw [paperRicciL_def]
    simp only [adaptedDeriv_zero, metricMatrix_minkowskiPlusMinus_apply,
      metricInv_minkowskiPlusMinus_apply, baseChristoffel_minkowskiPlusMinus,
      nonlinIntegrability_def, h2, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate, hf,
    hrep, hpap, by linarith⟩

/-- Counterexample to Eq. (249) of `apssamp.tex`: on flat 4D Minkowski spacetime `γ = η` with
`N = 0` and `f(x, y) = x 0` at `p = (0, 0)`, `repairedRicciM γ N f p 1 1 = 2` whereas
`paperRicciM γ N f p 1 1 = -1`. -/
theorem eq249_paperRicciM_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ q.1 0
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧
      repairedRicciM γ N f p 1 1 = 2 ∧ paperRicciM γ N f p 1 1 = -1 ∧
      repairedRicciM γ N f p 1 1 ≠ paperRicciM γ N f p 1 1 := by
  intro γ N f p
  have hf_eq : f = qPoly 1 0 0 0 0 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 1 0 0 0 0 p
  have h1 (mu : Fin 4) : horizPartial f mu p = if mu = 0 then 1 else 0 := by
    rw [hf_eq, horizPartial_qPoly]; fin_cases mu <;> norm_num
  have hrep : repairedRicciM γ N f p 1 1 = 2 := by
    dsimp only [γ, N]
    rw [repairedRicciM_def, adaptedDeriv_zero,
      metricMatrix_minkowskiPlusMinus_apply, horizGradSqF_minkowskiPlusMinus]
    simp only [h1]; norm_num
  have hpap : paperRicciM γ N f p 1 1 = -1 := by
    dsimp only [γ, N]
    rw [paperRicciM_def]
    simp only [adaptedDeriv_zero, metricMatrix_minkowskiPlusMinus_apply,
      metricInv_minkowskiPlusMinus_apply, h1, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate, hf,
    hrep, hpap, by linarith⟩

/-- Counterexample to Eq. (257) of `apssamp.tex`: on flat 4D Minkowski spacetime `γ = η` with
`f(x, y) = (y 0)²` at `p = (0, 0)`, `vertRicci γ f p 0 0 = -3` whereas
`paperVertRicci γ f p 0 0 = 0`. -/
theorem eq257_paperVertRicci_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ (q.2 0) ^ 2
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧
      vertRicci γ f p 0 0 = -3 ∧ paperVertRicci γ f p 0 0 = 0 ∧
      vertRicci γ f p 0 0 ≠ paperVertRicci γ f p 0 0 := by
  intro γ f p
  have hf_eq : f = qPoly 0 0 0 0 1 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 0 0 0 0 1 p
  have h1 (a : Fin 4) : vertPartial f a p = 0 := by rw [hf_eq, vertPartial_qPoly]; simp [p]
  have h2 (a b : Fin 4) :
      vertPartial (vertPartial f a) b p = if a = 0 ∧ b = 0 then 2 else 0 := by
    rw [hf_eq, vertPartial2_qPoly]; fin_cases a <;> fin_cases b <;> norm_num
  have hv_true : vertRicci γ f p 0 0 = -3 := (vertOnly_nonflat_witness).2.2.2.1
  have hv_pap : paperVertRicci γ f p 0 0 = 0 := by
    dsimp only [γ]
    rw [paperVertRicci_def]
    simp only [metricMatrix_minkowskiPlusMinus_apply, metricInv_minkowskiPlusMinus_apply,
      h1, h2, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate, hf,
    hv_true, hv_pap, by linarith⟩

/-- Counterexample to Eqs. (269)--(271) of `apssamp.tex`: on flat 4D Minkowski spacetime `γ = η`
with `N = 0` and `f(x, y) = (x 0)² + x 0` at `p = (0, 0)`, `horizScalarR = -15/2` whereas
`e^{-f}(K + 2⁻¹ paperScalarL + 4⁻¹ paperScalarM) = -45/16`. -/
theorem eq269_271_horizScalarR_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ (q.1 0) ^ 2 + q.1 0
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    let rhs := Real.exp (-f p) *
      (baseScalarK γ p.1 + 2⁻¹ * paperScalarL γ N f p + 4⁻¹ * paperScalarM γ N f p)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧
      horizScalarR γ N f p = -15 / 2 ∧ rhs = -45 / 16 ∧ horizScalarR γ N f p ≠ rhs := by
  intro γ N f p rhs
  have hf_eq : f = qPoly 1 1 0 0 0 := by ext q; simp [f, qPoly]; ring
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 1 1 0 0 0 p
  have hfp : f p = 0 := by simp [f, p]
  have h1 (mu : Fin 4) : horizPartial f mu p = if mu = 0 then 1 else 0 := by
    rw [hf_eq, horizPartial_qPoly]; fin_cases mu <;> simp [p]
  have h2 (mu nu : Fin 4) :
      horizPartial (horizPartial f mu) nu p = if mu = 0 ∧ nu = 0 then 2 else 0 := by
    rw [hf_eq, horizPartial2_qPoly]; fin_cases mu <;> fin_cases nu <;> norm_num
  have hR_true : horizScalarR γ N f p = -15 / 2 := by
    dsimp only [γ, N]
    rw [horizScalarR_minkowskiPlusMinus hf, horizLaplacianF_minkowskiPlusMinus,
      horizGradSqF_minkowskiPlusMinus, hfp]
    simp only [h1, h2]; norm_num
  have hL_pap : paperScalarL γ N f p = -6 := by
    dsimp only [γ, N]
    rw [paperScalarL_def]
    simp only [adaptedDeriv_zero, metricMatrix_minkowskiPlusMinus_apply,
      metricInv_minkowskiPlusMinus_apply, baseChristoffel_minkowskiPlusMinus,
      nonlinIntegrability_def]
    simp only [zero_mul, mul_zero, sub_zero, add_zero, Finset.sum_const_zero]
    simp only [h2, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
  have hM_pap : paperScalarM γ N f p = 3 / 4 := by
    dsimp only [γ, N]
    rw [paperScalarM_def, hfp]
    simp only [adaptedDeriv_zero, metricInv_minkowskiPlusMinus_apply, h1, Fin.sum_univ_four,
      Matrix.diagonal_apply]
    norm_num
  have hrhs : rhs = -45 / 16 := by
    dsimp only [rhs, γ]
    rw [baseScalarK_minkowskiPlusMinus, hL_pap, hM_pap, hfp]
    norm_num
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate, hf,
    hR_true, hrhs, by linarith⟩

/-- Counterexample to Eqs. (279) and (283) of `apssamp.tex`: on 4D Minkowski spacetime `γ = η`
at `p = (0, 0)`, (a) `f₁(x, y) = y 0` gives `vertScalarS = -3/2 ≠ 3/4 = paperVertScalarS`, and
(b) `f₂(x, y) = (y 0)²` gives `vertScalarS = -6 ≠ -3 = paperVertScalarS`. -/
theorem eq279_283_vertScalarS_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let f₁ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ q.2 0
    let f₂ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ (q.2 0) ^ 2
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f₁ p ∧ ContDiffAt ℝ 2 f₂ p ∧
      vertScalarS γ f₁ p = -3 / 2 ∧ paperVertScalarS γ f₁ p = 3 / 4 ∧
      vertScalarS γ f₁ p ≠ paperVertScalarS γ f₁ p ∧
      vertScalarS γ f₂ p = -6 ∧ paperVertScalarS γ f₂ p = -3 ∧
      vertScalarS γ f₂ p ≠ paperVertScalarS γ f₂ p := by
  intro γ f₁ f₂ p
  have hf1_eq : f₁ = qPoly 0 0 0 1 0 := by ext q; simp [f₁, qPoly]
  have hf2_eq : f₂ = qPoly 0 0 0 0 1 := by ext q; simp [f₂, qPoly]
  have hf1 : ContDiffAt ℝ 2 f₁ p := by rw [hf1_eq]; exact contDiffAt_qPoly 0 0 0 1 0 p
  have hf2 : ContDiffAt ℝ 2 f₂ p := by rw [hf2_eq]; exact contDiffAt_qPoly 0 0 0 0 1 p
  have hv1_1 (a : Fin 4) : vertPartial f₁ a p = if a = 0 then 1 else 0 := by
    rw [hf1_eq, vertPartial_qPoly]; fin_cases a <;> norm_num
  have hv1_2 (a b : Fin 4) : vertPartial (vertPartial f₁ a) b p = 0 := by
    rw [hf1_eq, vertPartial2_qPoly]; simp
  have hv2_1 (a : Fin 4) : vertPartial f₂ a p = 0 := by
    rw [hf2_eq, vertPartial_qPoly]; simp [p]
  have hv2_2 (a b : Fin 4) :
      vertPartial (vertPartial f₂ a) b p = if a = 0 ∧ b = 0 then 2 else 0 := by
    rw [hf2_eq, vertPartial2_qPoly]; fin_cases a <;> fin_cases b <;> norm_num
  have hf1p : f₁ p = 0 := by simp [f₁, p]
  have hf2p : f₂ p = 0 := by simp [f₂, p]
  have hS1_true : vertScalarS γ f₁ p = -3 / 2 := by
    dsimp only [γ]
    rw [vertScalarS_minkowskiPlusMinus hf1, vertLaplacianF_minkowskiPlusMinus,
      vertGradSqF_minkowskiPlusMinus, hf1p]
    simp only [hv1_1, hv1_2]; norm_num
  have hS1_pap : paperVertScalarS γ f₁ p = 3 / 4 := by
    dsimp only [γ]
    rw [paperVertScalarS_eq, vertLaplacianF_minkowskiPlusMinus,
      vertGradSqF_minkowskiPlusMinus, hf1p]
    simp only [hv1_1, hv1_2]; norm_num
  have hS2_true : vertScalarS γ f₂ p = -6 := (vertOnly_nonflat_witness).2.1
  have hS2_pap : paperVertScalarS γ f₂ p = -3 := by
    dsimp only [γ]
    rw [paperVertScalarS_eq, vertLaplacianF_minkowskiPlusMinus,
      vertGradSqF_minkowskiPlusMinus, hf2p]
    simp only [hv2_1, hv2_2]; norm_num
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate,
    hf1, hf2, hS1_true, hS1_pap, by linarith, hS2_true, hS2_pap, by linarith⟩

end Section2Counterexamples

/-! ### 2. Section 3 Counterexamples (Eqs. (316), (325), (341)) -/

section Section3Counterexamples

/-- Stated expansion of the spray bracket `y^μ ∂̄_b ∂_μ ℰ - ∂_b ℰ` in Eq. (325) of
`apssamp.tex`, with `+ δ^μ_b (ℰ/σ) σ_μ` in place of `- δ^μ_b (ℰ/σ) σ_μ`. -/
@[nolint defsWithUnderscore]
def paperEq325SprayBracket {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (b : Fin n) : ℝ :=
  vertPartial (sigmaFactor f) b p * (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
        p.2 c * p.2 d * p.2 mu) +
    2 * sigmaFactor f p * (∑ mu : Fin n, ∑ c : Fin n,
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 mu * p.2 c * p.2 mu) +
    2 * (∑ mu : Fin n, ∑ c : Fin n,
      horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu) +
    (absEnergy γ f p / sigmaFactor f p) *
      (∑ mu : Fin n, vertPartial (horizPartial (sigmaFactor f) mu) b p * p.2 mu) -
    ∑ mu : Fin n, (if b = mu then (1 : ℝ) else 0) * sigmaFactor f p * (∑ c : Fin n, ∑ d : Fin n,
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu * p.2 c * p.2 d) +
    ∑ mu : Fin n, (if b = mu then (1 : ℝ) else 0) *
      (absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) mu p

/-- Definitional formula for `paperEq325SprayBracket`. -/
theorem paperEq325SprayBracket_def {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (b : Fin n) :
    paperEq325SprayBracket γ f p b =
      vertPartial (sigmaFactor f) b p * (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
            p.2 c * p.2 d * p.2 mu) +
        2 * sigmaFactor f p * (∑ mu : Fin n, ∑ c : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 mu * p.2 c * p.2 mu) +
        2 * (∑ mu : Fin n, ∑ c : Fin n,
          horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu) +
        (absEnergy γ f p / sigmaFactor f p) *
          (∑ mu : Fin n, vertPartial (horizPartial (sigmaFactor f) mu) b p * p.2 mu) -
        ∑ mu : Fin n, (if b = mu then (1 : ℝ) else 0) * sigmaFactor f p *
          (∑ c : Fin n, ∑ d : Fin n,
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
              p.2 c * p.2 d) +
        ∑ mu : Fin n, (if b = mu then (1 : ℝ) else 0) *
          (absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) mu p := by rfl

/-- Stated geodesic spray `G^a` in Eq. (324) of `apssamp.tex`, combining the raised-index
prefactor `paperGeodMetricTildeRaised` (`g^{ac} g^{db} g̃_{cd}`) with `paperEq325SprayBracket`
(with `+ δ^μ_b (ℰ/σ) σ_μ`). -/
@[nolint defsWithUnderscore]
def paperEq324SprayCoeff {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  4⁻¹ * ∑ b : Fin n, paperGeodMetricTildeRaised γ f p a b * paperEq325SprayBracket γ f p b

/-- Definitional formula for `paperEq324SprayCoeff`. -/
theorem paperEq324SprayCoeff_def {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    paperEq324SprayCoeff γ f p a =
      4⁻¹ * ∑ b : Fin n, paperGeodMetricTildeRaised γ f p a b *
        paperEq325SprayBracket γ f p b := by rfl

/-- Stated generalized-Lagrange geodesic part `l^a` in Eq. (341) of `apssamp.tex`. -/
@[nolint defsWithUnderscore]
def paperEq341La {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  2⁻¹ * ∑ b : Fin n,
      ((absEnergy γ f p / (2 * sigmaFactor f p)) * sigmaVertHess γ f p a b +
        p.2 a * (sigmaVertGrad γ f p b / sigmaFactor f p) +
        p.2 b * (sigmaVertGrad γ f p a / sigmaFactor f p)) *
        (sigmaFactor f p * (∑ c : Fin n, ∑ mu : Fin n,
            baseChristoffelFirstKind γ p.1 b c mu * p.2 c * p.2 mu) +
          vertPartial (sigmaFactor f) b p * (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
              p.2 c * p.2 d * p.2 mu) +
          2 * (∑ mu : Fin n, ∑ c : Fin n,
            horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu) +
          (absEnergy γ f p / sigmaFactor f p) *
            (∑ mu : Fin n, vertPartial (horizPartial (sigmaFactor f) mu) b p * p.2 mu) +
          ∑ mu : Fin n, (if b = mu then (1 : ℝ) else 0) *
            (absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) mu p) +
    (sigmaVertGrad γ f p a / sigmaFactor f p) * (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
        p.2 c * p.2 d * p.2 mu) +
    (absEnergy γ f p / sigmaFactor f p) * ∑ mu : Fin n,
      (∑ b : Fin n, conformalMetricInv γ f p a b *
        vertPartial (horizPartial (sigmaFactor f) mu) b p) * p.2 mu

/-- Definitional formula for `paperEq341La`. -/
theorem paperEq341La_def {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    paperEq341La γ f p a =
      2⁻¹ * ∑ b : Fin n,
          ((absEnergy γ f p / (2 * sigmaFactor f p)) * sigmaVertHess γ f p a b +
            p.2 a * (sigmaVertGrad γ f p b / sigmaFactor f p) +
            p.2 b * (sigmaVertGrad γ f p a / sigmaFactor f p)) *
            (sigmaFactor f p * (∑ c : Fin n, ∑ mu : Fin n,
                baseChristoffelFirstKind γ p.1 b c mu * p.2 c * p.2 mu) +
              vertPartial (sigmaFactor f) b p * (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
                FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
                  p.2 c * p.2 d * p.2 mu) +
              2 * (∑ mu : Fin n, ∑ c : Fin n,
                horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu) +
              (absEnergy γ f p / sigmaFactor f p) *
                (∑ mu : Fin n, vertPartial (horizPartial (sigmaFactor f) mu) b p * p.2 mu) +
              ∑ mu : Fin n, (if b = mu then (1 : ℝ) else 0) *
                (absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) mu p) +
        (sigmaVertGrad γ f p a / sigmaFactor f p) * (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
            p.2 c * p.2 d * p.2 mu) +
        (absEnergy γ f p / sigmaFactor f p) * ∑ mu : Fin n,
          (∑ b : Fin n, conformalMetricInv γ f p a b *
            vertPartial (horizPartial (sigmaFactor f) mu) b p) * p.2 mu := by rfl

/-- Counterexample to Eq. (316) of `apssamp.tex`: on `γ = η`, `f(x, y) = y 0`, and
`p = (0, e₀)`, `geodMetricTildeMatrix γ f p` is diagonal and invertible (`IsUnit det`), with
`geodMetricTildeInv γ f p 0 0 = 2 / (7 * Real.exp 1) ≠ 7 / (2 * Real.exp 1) =
paperGeodMetricTildeRaised γ f p 0 0`. -/
theorem eq316_geodMetricTildeInv_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ q.2 0
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (0, EuclideanSpace.single 0 1)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧ IsUnit (geodMetricTildeMatrix γ f p).det ∧
      geodMetricTildeInv γ f p 0 0 = 2 / (7 * Real.exp 1) ∧
      paperGeodMetricTildeRaised γ f p 0 0 = 7 / (2 * Real.exp 1) ∧
      geodMetricTildeInv γ f p 0 0 ≠ paperGeodMetricTildeRaised γ f p 0 0 := by
  intro γ f p
  have hf_eq : f = qPoly 0 0 0 1 0 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 0 0 0 1 0 p
  have hf_right : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2 :=
    hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨hmat, hunit, hinv⟩ := geodMetricTildeMatrix_lin_y0 0
  rw [← hf_eq] at hmat hunit hinv
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hinv00 : geodMetricTildeInv γ f p 0 0 = 2 / (7 * Real.exp 1) := by rw [hinv]; simp
  have hfp : f p = 1 := by simp [f, p]
  have hσ : sigmaFactor f p = Real.exp 1 := by rw [sigmaFactor_def, hfp]
  have hE : absEnergy γ f p = Real.exp 1 := by
    rw [absEnergy_def, hσ, Fin.sum_univ_four]; simp [γ, p, PiLp.single_apply]
  have hgrad (x : Fin 4) : sigmaVertGrad γ f p x = if x = 0 then 1 else 0 := by
    dsimp only [γ]
    rw [sigmaVertGrad_def, hf_eq]
    simp_rw [vertPartial_sigmaFactor_lin 0 1 _ p, conformalMetricInv_apply,
      metricInv_minkowskiPlusMinus_apply, ← hf_eq, hσ, hfp, Real.exp_neg]
    fin_cases x <;> simp [he_ne]
  have hhess : sigmaVertHess γ f p 0 0 = (Real.exp 1)⁻¹ := by
    dsimp only [γ]
    rw [sigmaVertHess_def, hf_eq]
    simp_rw [vertPartial2_sigmaFactor_lin 0 1 _ _ p, conformalMetricInv_apply,
      metricInv_minkowskiPlusMinus_apply, ← hf_eq, hσ, hfp, Real.exp_neg]
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply]
    field_simp [he_ne]; norm_num
  have hraised00 : paperGeodMetricTildeRaised γ f p 0 0 = 7 / (2 * Real.exp 1) := by
    dsimp only [γ]
    rw [paperGeodMetricTildeRaised_eq_sigmaVert hf_right minkowskiPlusMinus_isSymm
      minkowskiPlusMinus_nondegenerate 0 0, hE, hσ, hhess, hgrad 0,
      metricInv_minkowskiPlusMinus_apply]
    simp only [p, PiLp.single_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero]
    field_simp [he_ne]; norm_num
  have hneq : geodMetricTildeInv γ f p 0 0 ≠ paperGeodMetricTildeRaised γ f p 0 0 := by
    rw [hinv00, hraised00]
    intro heq
    have hmul := congrArg (· * Real.exp 1) heq
    field_simp [he_ne] at hmul; norm_num at hmul
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate,
    hf, hunit, hinv00, hraised00, hneq⟩

/-- Counterexample to Eq. (325) of `apssamp.tex`: on `γ = η`, `f(x, y) = x 0`, and
`p = (0, e₀)`, `sprayBracket γ f p 0 = 1 ≠ 3 = paperEq325SprayBracket γ f p 0`. -/
theorem eq325_sprayBracket_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ q.1 0
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (0, EuclideanSpace.single 0 1)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧
      sprayBracket γ f p 0 = 1 ∧ paperEq325SprayBracket γ f p 0 = 3 ∧
      sprayBracket γ f p 0 ≠ paperEq325SprayBracket γ f p 0 := by
  intro γ f p
  have hf_eq : f = qPoly 1 0 0 0 0 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 1 0 0 0 0 p
  have hfp : f p = 0 := by simp [f, p]
  have hσ : sigmaFactor f p = 1 := by rw [sigmaFactor_def, hfp, Real.exp_zero]
  have hE : absEnergy γ f p = 1 := by
    rw [absEnergy_def, hσ, Fin.sum_univ_four]; simp [γ, p, PiLp.single_apply]
  have hH (mu : Fin 4) : horizPartial (sigmaFactor f) mu p = if mu = 0 then 1 else 0 := by
    rw [hf_eq, horizPartial_sigmaFactor_lin 1 0 mu p, ← hf_eq, hσ]; simp
  have hV (b : Fin 4) : vertPartial (sigmaFactor f) b p = 0 := by
    rw [hf_eq, vertPartial_sigmaFactor_lin 1 0 b p]; simp
  have hVH (mu b : Fin 4) : vertPartial (horizPartial (sigmaFactor f) mu) b p = 0 := by
    rw [hf_eq, vertPartial_horizPartial_sigmaFactor_lin 1 0 mu b p]; simp
  have hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm :=
    Filter.Eventually.of_forall fun _ ↦ minkowskiPlusMinus_isSymm
  have htrue : sprayBracket γ f p 0 = 1 := by
    dsimp only [γ]
    rw [sprayBracket_eq hf (differentiableAt_const _) hsymm 0, hE, hσ]
    simp_rw [partialDeriv_minkowski_zero]
    simp only [metricMatrix_minkowskiPlusMinus_apply, hH, hV, hVH, p, PiLp.single_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
  have hpap : paperEq325SprayBracket γ f p 0 = 3 := by
    dsimp only [γ]
    rw [paperEq325SprayBracket_def, hE, hσ]
    simp_rw [partialDeriv_minkowski_zero]
    simp only [metricMatrix_minkowskiPlusMinus_apply, hH, hV, hVH, p, PiLp.single_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate,
    hf, htrue, hpap, by linarith⟩

/-- Counterexample to Eq. (341) of `apssamp.tex`: on `γ = η`, `f(x, y) = x 0 + y 0`, and
`p = (0, e₀)`, `geodMetricTildeMatrix γ f p` is invertible (`IsUnit det`),
`trueLagrangeGeodPart γ f p 0 = -3/14`, `raisedLagrangeGeodPart γ f p 0 = 3`, and
`paperEq341La γ f p 0 = 6`. -/
theorem eq341_lagrangeGeodPart_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ q.1 0 + q.2 0
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (0, EuclideanSpace.single 0 1)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧ IsUnit (geodMetricTildeMatrix γ f p).det ∧
      trueLagrangeGeodPart γ f p 0 = -3 / 14 ∧
      raisedLagrangeGeodPart γ f p 0 = 3 ∧
      paperEq341La γ f p 0 = 6 ∧
      trueLagrangeGeodPart γ f p 0 ≠ paperEq341La γ f p 0 ∧
      raisedLagrangeGeodPart γ f p 0 ≠ paperEq341La γ f p 0 := by
  intro γ f p
  have hf_eq : f = qPoly 1 0 0 1 0 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 1 0 0 1 0 p
  obtain ⟨_, hunit, hinv⟩ := geodMetricTildeMatrix_lin_y0 1
  rw [← hf_eq] at hunit hinv
  have hfp : f p = 1 := by simp [f, p]
  have hσ : sigmaFactor f p = Real.exp 1 := by rw [sigmaFactor_def, hfp]
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hE : absEnergy γ f p = Real.exp 1 := by
    rw [absEnergy_def, hσ, Fin.sum_univ_four]; simp [γ, p, PiLp.single_apply]
  have hH (mu : Fin 4) :
      horizPartial (sigmaFactor f) mu p = if mu = 0 then Real.exp 1 else 0 := by
    rw [hf_eq, horizPartial_sigmaFactor_lin 1 1 mu p, ← hf_eq, hσ]; simp
  have hV (b : Fin 4) :
      vertPartial (sigmaFactor f) b p = if b = 0 then Real.exp 1 else 0 := by
    rw [hf_eq, vertPartial_sigmaFactor_lin 1 1 b p, ← hf_eq, hσ]; simp
  have hVH (mu b : Fin 4) :
      vertPartial (horizPartial (sigmaFactor f) mu) b p =
        if mu = 0 ∧ b = 0 then Real.exp 1 else 0 := by
    rw [hf_eq, vertPartial_horizPartial_sigmaFactor_lin 1 1 mu b p, ← hf_eq, hσ]
    fin_cases mu <;> fin_cases b <;> simp
  have hgrad (x : Fin 4) : sigmaVertGrad γ f p x = if x = 0 then 1 else 0 := by
    dsimp only [γ]
    rw [sigmaVertGrad_def]
    simp_rw [conformalMetricInv_apply, metricInv_minkowskiPlusMinus_apply, hV, hfp, Real.exp_neg]
    fin_cases x <;> simp [he_ne]
  have hhess (b : Fin 4) :
      sigmaVertHess γ f p 0 b = if b = 0 then (Real.exp 1)⁻¹ else 0 := by
    dsimp only [γ]
    rw [sigmaVertHess_def, hf_eq]
    simp_rw [vertPartial2_sigmaFactor_lin 1 1 _ _ p, conformalMetricInv_apply,
      metricInv_minkowskiPlusMinus_apply, ← hf_eq, hσ, hfp, Real.exp_neg]
    fin_cases b <;> simp only [Fin.sum_univ_four, Matrix.diagonal_apply] <;>
      field_simp [he_ne] <;> norm_num
  have hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm :=
    Filter.Eventually.of_forall fun _ ↦ minkowskiPlusMinus_isSymm
  have hsb (b : Fin 4) : sprayBracket γ f p b = if b = 0 then 2 * Real.exp 1 else 0 := by
    dsimp only [γ]
    rw [sprayBracket_eq hf (differentiableAt_const _) hsymm b, hE, hσ]
    simp only [partialDeriv_minkowski_zero, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, sub_zero]
    simp only [metricMatrix_minkowskiPlusMinus_apply, hH, hVH, p, PiLp.single_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    fin_cases b <;> norm_num
  have hspray : sprayCoeff γ f p 0 = 1 / 7 := by
    rw [sprayCoeff_def, hinv]
    simp only [hsb, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num; field_simp [he_ne]; ring
  have hriem : riemConformalGeodPart γ f p 0 = 1 / 2 := by
    dsimp only [γ]
    rw [riemConformalGeodPart_def, hE, hσ]
    simp only [metricInv_minkowskiPlusMinus_apply, hH, p, PiLp.single_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num; field_simp [he_ne]; ring
  have htrue : trueLagrangeGeodPart γ f p 0 = -3 / 14 := by
    rw [trueLagrangeGeodPart_def, hspray, hriem]
    simp [γ, baseChristoffel_minkowskiPlusMinus]; norm_num
  have hraised : raisedLagrangeGeodPart γ f p 0 = 3 := by
    rw [raisedLagrangeGeodPart_def, hE, hσ]
    simp only [hsb, hhess, hgrad]
    dsimp only [γ]
    simp only [partialDeriv_minkowski_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [hVH, conformalMetricInv_apply, metricInv_minkowskiPlusMinus_apply,
      hfp, Real.exp_neg, p, PiLp.single_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num; field_simp [he_ne]; ring
  have hpap : paperEq341La γ f p 0 = 6 := by
    rw [paperEq341La_def, hE, hσ]
    simp only [hhess, hgrad]
    dsimp only [γ]
    simp only [partialDeriv_minkowski_zero, baseChristoffelFirstKind_minkowski_zero,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    simp only [metricMatrix_minkowskiPlusMinus_apply, conformalMetricInv_apply,
      metricInv_minkowskiPlusMinus_apply, hfp, Real.exp_neg, hH, hVH,
      p, PiLp.single_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num; field_simp [he_ne]; ring
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate,
    hf, hunit, htrue, hraised, hpap, by linarith, by linarith⟩

/-- Counterexample to the `σ`-power convention clash between Eq. (316) and line 327 / Eq. (324)
of `apssamp.tex`: evaluating the RHS of Eq. (316) with the `g`-raised vertical Hessian/gradient
`σ^{ab} = sigmaVertHess` and `σ^a = sigmaVertGrad` (from line 327) on `γ = η`, `f(x, y) = y 0`,
`p = (0, e₀)` gives a value strictly between `geodMetricTildeInv` and `paperGeodMetricTildeRaised`,
hence unequal to both. -/
theorem eq316_sigma_power_clash_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ q.2 0
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (0, EuclideanSpace.single 0 1)
    let eq316GRaised : ℝ :=
      (absEnergy γ f p / (2 * sigmaFactor f p ^ 3)) * sigmaVertHess γ f p 0 0 +
        p.2 0 * (sigmaVertGrad γ f p 0 / sigmaFactor f p ^ 2) +
        p.2 0 * (sigmaVertGrad γ f p 0 / sigmaFactor f p ^ 2) +
        metricInv γ p.1 0 0 / sigmaFactor f p
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧ IsUnit (geodMetricTildeMatrix γ f p).det ∧
      eq316GRaised = (2 * Real.exp 1 ^ 3)⁻¹ + 2 * (Real.exp 1 ^ 2)⁻¹ + (Real.exp 1)⁻¹ ∧
      geodMetricTildeInv γ f p 0 0 ≠ eq316GRaised ∧
      eq316GRaised ≠ paperGeodMetricTildeRaised γ f p 0 0 := by
  intro γ f p eq316GRaised
  have hf_eq : f = qPoly 0 0 0 1 0 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 0 0 0 1 0 p
  obtain ⟨_, _, _, _, hunit, hinv_true, hraised_val, _⟩ := eq316_geodMetricTildeInv_counterexample
  have hfp : f p = 1 := by simp [f, p]
  have hσ : sigmaFactor f p = Real.exp 1 := by rw [sigmaFactor_def, hfp]
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hE : absEnergy γ f p = Real.exp 1 := by
    rw [absEnergy_def, hσ, Fin.sum_univ_four]; simp [γ, p, PiLp.single_apply]
  have hgrad : sigmaVertGrad γ f p 0 = 1 := by
    dsimp only [γ]; rw [sigmaVertGrad_def, hf_eq]
    simp_rw [vertPartial_sigmaFactor_lin 0 1 _ p, conformalMetricInv_apply,
      metricInv_minkowskiPlusMinus_apply, ← hf_eq, hσ, hfp, Real.exp_neg]
    simp [he_ne]
  have hhess : sigmaVertHess γ f p 0 0 = (Real.exp 1)⁻¹ := by
    dsimp only [γ]; rw [sigmaVertHess_def, hf_eq]
    simp_rw [vertPartial2_sigmaFactor_lin 0 1 _ _ p, conformalMetricInv_apply,
      metricInv_minkowskiPlusMinus_apply, ← hf_eq, hσ, hfp, Real.exp_neg]
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply]; field_simp [he_ne]; norm_num
  have heq_val :
      eq316GRaised = (2 * Real.exp 1 ^ 3)⁻¹ + 2 * (Real.exp 1 ^ 2)⁻¹ + (Real.exp 1)⁻¹ := by
    dsimp only [eq316GRaised, γ]; rw [hE, hσ, hhess, hgrad, metricInv_minkowskiPlusMinus_apply]
    simp only [p, PiLp.single_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero]
    field_simp [he_ne]; ring
  have hinv_lt2 : (Real.exp 1 ^ 2)⁻¹ < (Real.exp 1)⁻¹ :=
    inv_strictAnti₀ he_pos (by nlinarith)
  have hinv_lt3 : (2 * Real.exp 1 ^ 3)⁻¹ < (2 * Real.exp 1)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by nlinarith)
  have hlow : (Real.exp 1)⁻¹ < eq316GRaised := by
    rw [heq_val, lt_add_iff_pos_left]; positivity
  have hhigh : eq316GRaised < 7 / (2 * Real.exp 1) := by
    have h7 : 7 / (2 * Real.exp 1) =
        (2 * Real.exp 1)⁻¹ + 2 * (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ := by ring
    linarith
  have htrue_lt : 2 / (7 * Real.exp 1) < (Real.exp 1)⁻¹ := by
    rw [show (Real.exp 1)⁻¹ = 7 / (7 * Real.exp 1) by field_simp [he_ne]]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate,
    hf, hunit, heq_val, ?_, ?_⟩
  · rw [hinv_true]; linarith
  · rw [hraised_val]; linarith

/-- Counterexample to Eq. (324) of `apssamp.tex`: on `γ = η`, `f(x, y) = x 0 + y 0`, and
`p = (0, e₀)`, `geodMetricTildeMatrix γ f p` is invertible (`IsUnit det`), while
`sprayCoeff γ f p 0 = 1/7`, `repairedRaisedSprayCoeff γ f p 0 = 7/4`, and
`paperEq324SprayCoeff γ f p 0 = 7/2`. -/
theorem eq324_sprayCoeff_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun q ↦ q.1 0 + q.2 0
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (0, EuclideanSpace.single 0 1)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧ IsUnit (geodMetricTildeMatrix γ f p).det ∧
      sprayCoeff γ f p 0 = 1 / 7 ∧ repairedRaisedSprayCoeff γ f p 0 = 7 / 4 ∧
      paperEq324SprayCoeff γ f p 0 = 7 / 2 ∧
      sprayCoeff γ f p 0 ≠ paperEq324SprayCoeff γ f p 0 ∧
      repairedRaisedSprayCoeff γ f p 0 ≠ paperEq324SprayCoeff γ f p 0 := by
  intro γ f p
  have hf_eq : f = qPoly 1 0 0 1 0 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 1 0 0 1 0 p
  have hf_right : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2 :=
    hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨_, hunit, hinv⟩ := geodMetricTildeMatrix_lin_y0 1
  rw [← hf_eq] at hunit hinv
  have hfp : f p = 1 := by simp [f, p]
  have hσ : sigmaFactor f p = Real.exp 1 := by rw [sigmaFactor_def, hfp]
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hE : absEnergy γ f p = Real.exp 1 := by
    rw [absEnergy_def, hσ, Fin.sum_univ_four]; simp [γ, p, PiLp.single_apply]
  have hH (mu : Fin 4) :
      horizPartial (sigmaFactor f) mu p = if mu = 0 then Real.exp 1 else 0 := by
    rw [hf_eq, horizPartial_sigmaFactor_lin 1 1 mu p, ← hf_eq, hσ]; simp
  have hV (b : Fin 4) :
      vertPartial (sigmaFactor f) b p = if b = 0 then Real.exp 1 else 0 := by
    rw [hf_eq, vertPartial_sigmaFactor_lin 1 1 b p, ← hf_eq, hσ]; simp
  have hVH (mu b : Fin 4) :
      vertPartial (horizPartial (sigmaFactor f) mu) b p =
        if mu = 0 ∧ b = 0 then Real.exp 1 else 0 := by
    rw [hf_eq, vertPartial_horizPartial_sigmaFactor_lin 1 1 mu b p, ← hf_eq, hσ]
    fin_cases mu <;> fin_cases b <;> simp
  have hgrad (x : Fin 4) : sigmaVertGrad γ f p x = if x = 0 then 1 else 0 := by
    dsimp only [γ]; rw [sigmaVertGrad_def]
    simp_rw [conformalMetricInv_apply, metricInv_minkowskiPlusMinus_apply, hV, hfp, Real.exp_neg]
    fin_cases x <;> simp [he_ne]
  have hhess (b : Fin 4) :
      sigmaVertHess γ f p 0 b = if b = 0 then (Real.exp 1)⁻¹ else 0 := by
    dsimp only [γ]; rw [sigmaVertHess_def, hf_eq]
    simp_rw [vertPartial2_sigmaFactor_lin 1 1 _ _ p, conformalMetricInv_apply,
      metricInv_minkowskiPlusMinus_apply, ← hf_eq, hσ, hfp, Real.exp_neg]
    fin_cases b <;> simp only [Fin.sum_univ_four, Matrix.diagonal_apply] <;>
      field_simp [he_ne] <;> norm_num
  have hraised (b : Fin 4) :
      paperGeodMetricTildeRaised γ f p 0 b = if b = 0 then 7 / (2 * Real.exp 1) else 0 := by
    dsimp only [γ]
    rw [paperGeodMetricTildeRaised_eq_sigmaVert hf_right minkowskiPlusMinus_isSymm
      minkowskiPlusMinus_nondegenerate 0 b, hE, hσ, hhess b, hgrad 0, hgrad b,
      metricInv_minkowskiPlusMinus_apply]
    fin_cases b <;> simp only [p, PiLp.single_apply, Matrix.diagonal_apply] <;> norm_num
    field_simp [he_ne]; ring
  have hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm :=
    Filter.Eventually.of_forall fun _ ↦ minkowskiPlusMinus_isSymm
  have hsb (b : Fin 4) : sprayBracket γ f p b = if b = 0 then 2 * Real.exp 1 else 0 := by
    dsimp only [γ]; rw [sprayBracket_eq hf (differentiableAt_const _) hsymm b, hE, hσ]
    simp only [partialDeriv_minkowski_zero, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, sub_zero]
    simp only [metricMatrix_minkowskiPlusMinus_apply, hH, hVH, p, PiLp.single_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    fin_cases b <;> norm_num
  have hsb_pap : paperEq325SprayBracket γ f p 0 = 4 * Real.exp 1 := by
    dsimp only [γ]; rw [paperEq325SprayBracket_def, hE, hσ]
    simp_rw [partialDeriv_minkowski_zero]
    simp only [metricMatrix_minkowskiPlusMinus_apply, hH, hV, hVH, p, PiLp.single_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num; ring
  have htrue : sprayCoeff γ f p 0 = 1 / 7 := by
    rw [sprayCoeff_def, hinv]; simp only [hsb, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num; field_simp [he_ne]; ring
  have hrep_raised : repairedRaisedSprayCoeff γ f p 0 = 7 / 4 := by
    rw [repairedRaisedSprayCoeff_def, Fin.sum_univ_four]; simp only [hraised, hsb]
    norm_num
  have hpap : paperEq324SprayCoeff γ f p 0 = 7 / 2 := by
    rw [paperEq324SprayCoeff_def, Fin.sum_univ_four]; simp only [hraised, hsb_pap]
    norm_num; field_simp [he_ne]
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate,
    hf, hunit, htrue, hrep_raised, hpap, by linarith, by linarith⟩

end Section3Counterexamples

/-! ### 3. Section 4 Counterexamples (Eqs. (373)--(376) and (406)--(415)) -/

section Section4Counterexamples

/-- Paper's stated 4D horizontal Ricci tensor `R_{νρ}` in Eq. (373) of `apssamp.tex`. -/
@[nolint defsWithUnderscore]
def paperMinkowskiRicciR
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (nu rho : Fin 4) : ℝ :=
  4⁻¹ * (2 * ∑ mu : Fin 4, ∑ lam : Fin 4,
      (metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 nu mu *
          metricInv (fun _ ↦ minkowskiPlusMinus) p.1 mu lam *
          horizPartial (horizPartial f lam) rho p -
        metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 nu rho *
          metricInv (fun _ ↦ minkowskiPlusMinus) p.1 mu lam *
          horizPartial (horizPartial f lam) mu p) +
    ∑ mu : Fin 4, ∑ lam : Fin 4,
      (metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 nu rho *
          metricInv (fun _ ↦ minkowskiPlusMinus) p.1 mu lam * horizPartial f mu p -
        metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 nu mu *
          metricInv (fun _ ↦ minkowskiPlusMinus) p.1 mu lam * horizPartial f rho p) *
      horizPartial f lam p)

/-- Definitional formula for `paperMinkowskiRicciR`. -/
theorem paperMinkowskiRicciR_def
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (nu rho : Fin 4) :
    paperMinkowskiRicciR f p nu rho =
      4⁻¹ * (2 * ∑ mu : Fin 4, ∑ lam : Fin 4,
          (metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 nu mu *
              metricInv (fun _ ↦ minkowskiPlusMinus) p.1 mu lam *
              horizPartial (horizPartial f lam) rho p -
            metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 nu rho *
              metricInv (fun _ ↦ minkowskiPlusMinus) p.1 mu lam *
              horizPartial (horizPartial f lam) mu p) +
        ∑ mu : Fin 4, ∑ lam : Fin 4,
          (metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 nu rho *
              metricInv (fun _ ↦ minkowskiPlusMinus) p.1 mu lam * horizPartial f mu p -
            metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 nu mu *
              metricInv (fun _ ↦ minkowskiPlusMinus) p.1 mu lam * horizPartial f rho p) *
          horizPartial f lam p) := by rfl

/-- Paper's stated 4D vertical Ricci tensor `S_{bc}` in Eq. (374) of `apssamp.tex`. -/
@[nolint defsWithUnderscore]
def paperMinkowskiRicciS
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (b c : Fin 4) : ℝ :=
  4⁻¹ * (2 * ∑ a : Fin 4, ∑ d : Fin 4,
      (metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 b a *
          metricInv (fun _ ↦ minkowskiPlusMinus) p.1 a d *
          vertPartial (vertPartial f d) c p -
        metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 b c *
          metricInv (fun _ ↦ minkowskiPlusMinus) p.1 a d *
          vertPartial (vertPartial f d) a p) +
    ∑ a : Fin 4, ∑ d : Fin 4,
      (metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 b c *
          metricInv (fun _ ↦ minkowskiPlusMinus) p.1 a d * vertPartial f a p -
        metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 b a *
          metricInv (fun _ ↦ minkowskiPlusMinus) p.1 a d * vertPartial f c p) *
      vertPartial f d p)

/-- Definitional formula for `paperMinkowskiRicciS`. -/
theorem paperMinkowskiRicciS_def
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (b c : Fin 4) :
    paperMinkowskiRicciS f p b c =
      4⁻¹ * (2 * ∑ a : Fin 4, ∑ d : Fin 4,
          (metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 b a *
              metricInv (fun _ ↦ minkowskiPlusMinus) p.1 a d *
              vertPartial (vertPartial f d) c p -
            metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 b c *
              metricInv (fun _ ↦ minkowskiPlusMinus) p.1 a d *
              vertPartial (vertPartial f d) a p) +
        ∑ a : Fin 4, ∑ d : Fin 4,
          (metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 b c *
              metricInv (fun _ ↦ minkowskiPlusMinus) p.1 a d * vertPartial f a p -
            metricMatrix (fun _ ↦ minkowskiPlusMinus) p.1 b a *
              metricInv (fun _ ↦ minkowskiPlusMinus) p.1 a d * vertPartial f c p) *
          vertPartial f d p) := by rfl

/-- `paperMinkowskiRicciS` coincides with `paperVertRicci (fun _ ↦ minkowskiPlusMinus)`. -/
theorem paperMinkowskiRicciS_eq_paperVertRicci
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (b c : Fin 4) :
    paperMinkowskiRicciS f p b c = paperVertRicci (fun _ ↦ minkowskiPlusMinus) f p b c := by
  rw [paperMinkowskiRicciS_def, paperVertRicci_def]

/-- Counterexample to Eqs. (375)--(376) of `apssamp.tex`: for `f(x, y) = x 0 + (y 0)²` at
`p = (0, 0)`, `horizScalarR = -3/2 ≠ 3/4 = paperMinkowskiR` and
`vertScalarS = -6 ≠ -3 = paperMinkowskiS`. -/
theorem eq375_376_minkowskiScalars_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ q.1 0 + (q.2 0) ^ 2
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧
      horizScalarR γ N f p = -3 / 2 ∧ paperMinkowskiR f p = 3 / 4 ∧
      horizScalarR γ N f p ≠ paperMinkowskiR f p ∧
      vertScalarS γ f p = -6 ∧ paperMinkowskiS f p = -3 ∧
      vertScalarS γ f p ≠ paperMinkowskiS f p := by
  intro γ N f p
  have hf_eq : f = qPoly 1 0 0 0 1 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 1 0 0 0 1 p
  have hfp : f p = 0 := by simp [f, p]
  have hh1 (mu : Fin 4) : horizPartial f mu p = if mu = 0 then 1 else 0 := by
    rw [hf_eq, horizPartial_qPoly]; fin_cases mu <;> norm_num
  have hh2 (mu nu : Fin 4) : horizPartial (horizPartial f mu) nu p = 0 := by
    rw [hf_eq, horizPartial2_qPoly]; simp
  have hv1 (a : Fin 4) : vertPartial f a p = 0 := by rw [hf_eq, vertPartial_qPoly]; simp [p]
  have hv2 (a b : Fin 4) :
      vertPartial (vertPartial f a) b p = if a = 0 ∧ b = 0 then 2 else 0 := by
    rw [hf_eq, vertPartial2_qPoly]; fin_cases a <;> fin_cases b <;> norm_num
  have hR_true : horizScalarR γ N f p = -3 / 2 := by
    dsimp only [γ, N]
    rw [horizScalarR_minkowskiPlusMinus hf, horizLaplacianF_minkowskiPlusMinus,
      horizGradSqF_minkowskiPlusMinus, hfp]
    simp only [hh1, hh2]; norm_num
  have hR_pap : paperMinkowskiR f p = 3 / 4 := by
    rw [paperMinkowskiR_def, horizLaplacianF_minkowskiPlusMinus,
      horizGradSqF_minkowskiPlusMinus, hfp]
    simp only [hh1, hh2]; norm_num
  have hS_true : vertScalarS γ f p = -6 := by
    dsimp only [γ]
    rw [vertScalarS_minkowskiPlusMinus hf, vertLaplacianF_minkowskiPlusMinus,
      vertGradSqF_minkowskiPlusMinus, hfp]
    simp only [hv1, hv2]; norm_num
  have hS_pap : paperMinkowskiS f p = -3 := by
    rw [paperMinkowskiS_def, vertLaplacianF_minkowskiPlusMinus,
      vertGradSqF_minkowskiPlusMinus, hfp]
    simp only [hv1, hv2]; norm_num
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate, hf,
    hR_true, hR_pap, by linarith, hS_true, hS_pap, by linarith⟩

/-- Counterexample to Eqs. (373)--(374) of `apssamp.tex`: for `f(x, y) = (x 0)² + (y 0)²` at
`p = (0, 0)`, `horizRicci = -3 ≠ 0 = paperMinkowskiRicciR` and
`vertRicci = -3 ≠ 0 = paperMinkowskiRicciS` at component `(0, 0)`. -/
theorem eq373_374_minkowskiRicci_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ (q.1 0) ^ 2 + (q.2 0) ^ 2
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f p ∧
      horizRicci γ N f p 0 0 = -3 ∧ paperMinkowskiRicciR f p 0 0 = 0 ∧
      horizRicci γ N f p 0 0 ≠ paperMinkowskiRicciR f p 0 0 ∧
      vertRicci γ f p 0 0 = -3 ∧ paperMinkowskiRicciS f p 0 0 = 0 ∧
      vertRicci γ f p 0 0 ≠ paperMinkowskiRicciS f p 0 0 := by
  intro γ N f p
  have hf_eq : f = qPoly 0 1 0 0 1 := by ext q; simp [f, qPoly]
  have hf : ContDiffAt ℝ 2 f p := by rw [hf_eq]; exact contDiffAt_qPoly 0 1 0 0 1 p
  have hh1 (mu : Fin 4) : horizPartial f mu p = 0 := by rw [hf_eq, horizPartial_qPoly]; simp [p]
  have hh2 (mu nu : Fin 4) :
      horizPartial (horizPartial f mu) nu p = if mu = 0 ∧ nu = 0 then 2 else 0 := by
    rw [hf_eq, horizPartial2_qPoly]; fin_cases mu <;> fin_cases nu <;> norm_num
  have hv1 (a : Fin 4) : vertPartial f a p = 0 := by rw [hf_eq, vertPartial_qPoly]; simp [p]
  have hv2 (a b : Fin 4) :
      vertPartial (vertPartial f a) b p = if a = 0 ∧ b = 0 then 2 else 0 := by
    rw [hf_eq, vertPartial2_qPoly]; fin_cases a <;> fin_cases b <;> norm_num
  have hR_true : horizRicci γ N f p 0 0 = -3 := by
    dsimp only [γ, N]
    rw [horizRicci_minkowskiPlusMinus hf 0 0, horizLaplacianF_minkowskiPlusMinus,
      horizGradSqF_minkowskiPlusMinus]
    simp only [hh1, hh2]; norm_num
  have hR_pap : paperMinkowskiRicciR f p 0 0 = 0 := by
    rw [paperMinkowskiRicciR_def]
    simp only [metricMatrix_minkowskiPlusMinus_apply, metricInv_minkowskiPlusMinus_apply,
      hh1, hh2, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
  have hS_true : vertRicci γ f p 0 0 = -3 := by
    dsimp only [γ]
    rw [vertRicci_minkowskiPlusMinus hf 0 0, vertLaplacianF_minkowskiPlusMinus,
      vertGradSqF_minkowskiPlusMinus]
    simp only [hv1, hv2]; norm_num
  have hS_pap : paperMinkowskiRicciS f p 0 0 = 0 := by
    rw [paperMinkowskiRicciS_def]
    simp only [metricMatrix_minkowskiPlusMinus_apply, metricInv_minkowskiPlusMinus_apply,
      hv1, hv2, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
  refine ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate, hf,
    hR_true, hR_pap, by linarith, hS_true, hS_pap, by linarith⟩

private lemma separated_quadratic_f_derivs :
    let lam : Fin 4 → ℝ → ℝ := fun i t ↦ if i = 0 then 2 else t ^ 2
    let mu : Fin 4 → ℝ → ℝ := fun j t ↦ if j = 0 then 0 else 2⁻¹ * t ^ 2
    let F : Prod4 → ℝ := fun q ↦ ∑ i : Fin 4, lam i (q.1 i) + ∑ j : Fin 4, mu j (q.2 j)
    let f : Prod4 → ℝ := fun q ↦ -2 * Real.log (F q)
    let p : Prod4 := (0, 0)
    (∀ a : Fin 4, horizPartial f a p = 0) ∧
      (∀ a : Fin 4, vertPartial f a p = 0) ∧
      (∀ a : Fin 4, horizPartial (horizPartial f a) a p = if a = 0 then 0 else -2) ∧
      (∀ a : Fin 4, vertPartial (vertPartial f a) a p = if a = 0 then 0 else -1) := by
  intro lam mu F f p
  obtain ⟨hF_pos, hF_cd, _, _, _, _, _, _⟩ := separated_ansatz_quadratic_witness
  have hF_diff : DifferentiableAt ℝ F p := (hF_cd p).differentiableAt (by norm_num)
  have hFp_pos : 0 < F p := hF_pos p
  have hFp_val : F p = 2 := by simp [F, p, lam, mu, Fin.sum_univ_four]
  have hF_h (z : Vec4) (a : Fin 4) :
      horizPartial F a (z, p.2) = if a = 0 then 0 else 2 * z a := by
    have hz : (fun u ↦ F (u, p.2)) = fun u ↦ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
      ext u; simp [F, p, lam, mu, Fin.sum_univ_four]
    have hd : HasFDerivAt (fun u : Vec4 ↦ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)
        ((2 * 1 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
          (2 * 1 * z 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
          (2 * 1 * z 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) z := by
      have s (i : Fin 4) := hasFDerivAt_coord_sq 1 i z
      simp only [one_mul] at s
      exact (((s 1).const_add (2 : ℝ)).add (s 2)).add (s 3)
    rw [horizPartial_apply, hz]
    convert congrArg (fun L : Vec4 →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1)) hd.fderiv using 0
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
      PiLp.single_apply]
    fin_cases a <;> norm_num
  have hF_v (w : Vec4) (a : Fin 4) : vertPartial F a (p.1, w) = if a = 0 then 0 else w a := by
    have hw : (fun u ↦ F (p.1, u)) =
        fun u ↦ 2 + 2⁻¹ * (u 1) ^ 2 + 2⁻¹ * (u 2) ^ 2 + 2⁻¹ * (u 3) ^ 2 := by
      ext u; simp [F, p, lam, mu, Fin.sum_univ_four]; ring
    have hd : HasFDerivAt
        (fun u : Vec4 ↦ 2 + 2⁻¹ * (u 1) ^ 2 + 2⁻¹ * (u 2) ^ 2 + 2⁻¹ * (u 3) ^ 2)
        ((2 * 2⁻¹ * w 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
          (2 * 2⁻¹ * w 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
          (2 * 2⁻¹ * w 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) w :=
      (((hasFDerivAt_coord_sq 2⁻¹ 1 w).const_add (2 : ℝ)).add
        (hasFDerivAt_coord_sq 2⁻¹ 2 w)).add (hasFDerivAt_coord_sq 2⁻¹ 3 w)
    rw [vertPartial_apply, hw, hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
      PiLp.single_apply]
    fin_cases a <;> norm_num
  have hf_h1 (a : Fin 4) : horizPartial f a p = 0 := by
    change horizPartial (fun q ↦ -2 * Real.log (F q)) a p = 0
    rw [horizPartial_neg_two_log hF_diff hFp_pos a, hF_h p.1 a]
    simp [p]
  have hf_v1 (a : Fin 4) : vertPartial f a p = 0 := by
    change vertPartial (fun q ↦ -2 * Real.log (F q)) a p = 0
    rw [vertPartial_neg_two_log hF_diff hFp_pos a, hF_v p.2 a]
    simp [p]
  have hF_h2 (a : Fin 4) : horizPartial (horizPartial F a) a p = if a = 0 then 0 else 2 := by
    rw [horizPartial_apply, funext fun z ↦ hF_h z a]
    by_cases ha : a = 0
    · simp [ha, fderiv_const_apply]
    · have hfd : HasFDerivAt (fun z : Vec4 ↦ 2 * z a)
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) a) p.1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.const_mul 2
      simp [ha, hfd.fderiv, EuclideanSpace.proj]
  have hF_v2 (a : Fin 4) : vertPartial (vertPartial F a) a p = if a = 0 then 0 else 1 := by
    rw [vertPartial_apply, funext fun w ↦ hF_v w a]
    by_cases ha : a = 0
    · simp [ha, fderiv_const_apply]
    · have hfd : HasFDerivAt (fun w : Vec4 ↦ w a) (EuclideanSpace.proj (𝕜 := ℝ) a) p.2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt
      simp [ha, hfd.fderiv, EuclideanSpace.proj]
  refine ⟨hf_h1, hf_v1, fun a ↦ ?_, fun a ↦ ?_⟩
  · have h2 := horizPartial2_neg_two_log (hF_cd p) hFp_pos a a
    change 2 * horizPartial (horizPartial f a) a p - horizPartial f a p * horizPartial f a p =
      -4 * horizPartial (horizPartial F a) a p / F p at h2
    rw [hf_h1 a, mul_zero, sub_zero, hF_h2 a, hFp_val] at h2
    fin_cases a <;> norm_num at h2 ⊢ <;> linarith
  · have h2 := vertPartial2_neg_two_log (hF_cd p) hFp_pos a a
    change 2 * vertPartial (vertPartial f a) a p - vertPartial f a p * vertPartial f a p =
      -4 * vertPartial (vertPartial F a) a p / F p at h2
    rw [hf_v1 a, mul_zero, sub_zero, hF_v2 a, hFp_val] at h2
    fin_cases a <;> norm_num at h2 ⊢ <;> linarith

/-- Bidirectional counterexample to Eqs. (406)--(415) of `apssamp.tex`:
1. The quadratic separated witness `(f_sep, (0, 0))` satisfies
   `paperFlatFieldEquations f_sep (0, 0) (15/4) (-23) (21/4) (-19)` while violating
   `SatisfiesBundleFieldEqs` for every `(pH, pV)` (`horizEinsteinTensor ... 0 0 = 21/2 ≠ 15/4`).
2. Conversely, `f_time(x, y) = (x 0)²` at `(0, 0)` satisfies `SatisfiesBundleFieldEqs` with
   `diagFluidStress 0 (-Real.exp (f_time p) * 2)` and
   `diagFluidStress 3 (-Real.exp (f_time p) * 3)` (`ρ = 0`, `pr = 2`, `φ = 3`, `ps = 3`), while
   violating `paperFlatFieldEquations f_time p 0 pH 3 pV` for every `(pH, pV)`. -/
theorem sec4_flatFieldEquations_counterexample :
    let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun _ ↦ minkowskiPlusMinus
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let lam : Fin 4 → ℝ → ℝ := fun i t ↦ if i = 0 then 2 else t ^ 2
    let mu : Fin 4 → ℝ → ℝ := fun j t ↦ if j = 0 then 0 else 2⁻¹ * t ^ 2
    let F_sep : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ ∑ i : Fin 4, lam i (q.1 i) + ∑ j : Fin 4, mu j (q.2 j)
    let f_sep : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ -2 * Real.log (F_sep q)
    let f_time : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ (q.1 0) ^ 2
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    ContDiffAt ℝ 2 γ p.1 ∧ (γ p.1).toBilinForm.IsSymm ∧ (γ p.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f_sep p ∧
      paperFlatFieldEquations f_sep p (15 / 4) (-23) (21 / 4) (-19) ∧
      horizEinsteinTensor γ N f_sep p 0 0 = 21 / 2 ∧
      (∀ pH pV : ℝ, ¬ SatisfiesBundleFieldEqs γ N f_sep p
        (diagFluidStress (15 / 4) pH) (diagFluidStress (21 / 4) pV)) ∧
      ContDiffAt ℝ 2 f_time p ∧
      SatisfiesBundleFieldEqs γ N f_time p
        (diagFluidStress 0 (-Real.exp (f_time p) * 2))
        (diagFluidStress 3 (-Real.exp (f_time p) * 3)) ∧
      (∀ pH pV : ℝ, ¬ paperFlatFieldEquations f_time p 0 pH 3 pV) := by
  intro γ N lam mu F_sep f_sep f_time p
  obtain ⟨hF_pos, hF_cd, _, hflat_all, _, _, _, _⟩ := separated_ansatz_quadratic_witness
  have hf_sep_cd : ContDiffAt ℝ 2 f_sep p := contDiffAt_neg_two_log (hF_cd p) (hF_pos p)
  have hflat_sep : paperFlatFieldEquations f_sep p (15 / 4) (-23) (21 / 4) (-19) := by
    have hF_p : F_sep p = 2 := by simp [F_sep, p, lam, mu, Fin.sum_univ_four]
    have hq := (paperFlatFieldEquations_iff _ _ _ _ _ _).mp (hflat_all p)
    change ∀ k, paperFlatFieldLHS f_sep p k =
      paperFlatFieldRHS f_sep p (15 / (2 * F_sep p)) (-(23 / 2) * F_sep p)
        (21 / (2 * F_sep p)) (-(19 / 2) * F_sep p) k at hq
    rw [hF_p] at hq; norm_num at hq; exact (paperFlatFieldEquations_iff _ _ _ _ _ _).mpr hq
  obtain ⟨hf_sep_h1, hf_sep_v1, hf_sep_h2, hf_sep_v2⟩ := separated_quadratic_f_derivs
  have h_h1 (a : Fin 4) : horizPartial f_sep a p = 0 := hf_sep_h1 a
  have h_v1 (a : Fin 4) : vertPartial f_sep a p = 0 := hf_sep_v1 a
  have h_h2 (a : Fin 4) : horizPartial (horizPartial f_sep a) a p = if a = 0 then 0 else -2 :=
    hf_sep_h2 a
  have h_v2 (a : Fin 4) : vertPartial (vertPartial f_sep a) a p = if a = 0 then 0 else -1 :=
    hf_sep_v2 a
  have hG00_sep : horizEinsteinTensor γ N f_sep p 0 0 = 21 / 2 := by
    dsimp only [γ, N]
    rw [horizEinsteinTensor_def, horizRicci_minkowskiPlusMinus hf_sep_cd 0 0,
      bundleScalarR_minkowskiPlusMinus hf_sep_cd, conformalMetricMatrix_apply,
      metricMatrix_minkowskiPlusMinus_apply, horizLaplacianF_minkowskiPlusMinus,
      vertLaplacianF_minkowskiPlusMinus, horizGradSqF_minkowskiPlusMinus,
      vertGradSqF_minkowskiPlusMinus]
    simp only [h_h1, h_v1, h_h2, h_v2, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero]
    have hexp : Real.exp (-f_sep p) * Real.exp (f_sep p) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    norm_num; linear_combination (27 / 2 : ℝ) * hexp
  have hnot_fe_sep : ∀ pH pV : ℝ, ¬ SatisfiesBundleFieldEqs γ N f_sep p
      (diagFluidStress (15 / 4) pH) (diagFluidStress (21 / 4) pV) := by
    intro pH pV hfe
    have h00 := ((satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mp hfe).1 0 0
    rw [hG00_sep, diagFluidStress_zero_zero] at h00; norm_num at h00
  have hft_eq : f_time = qPoly 0 1 0 0 0 := by ext q; simp [f_time, qPoly]
  have hft_cd : ContDiffAt ℝ 2 f_time p := by rw [hft_eq]; exact contDiffAt_qPoly 0 1 0 0 0 p
  have hft_p : f_time p = 0 := by simp [f_time, p]
  have hft_exp : Real.exp (f_time p) = 1 := by rw [hft_p, Real.exp_zero]
  have hth1 (mu : Fin 4) : horizPartial f_time mu p = 0 := by
    rw [hft_eq, horizPartial_qPoly]; simp [p]
  have htv1 (a : Fin 4) : vertPartial f_time a p = 0 := by
    rw [hft_eq, vertPartial_qPoly]; simp [p]
  have hth2 (mu nu : Fin 4) :
      horizPartial (horizPartial f_time mu) nu p = if mu = 0 ∧ nu = 0 then 2 else 0 := by
    rw [hft_eq, horizPartial2_qPoly]; fin_cases mu <;> fin_cases nu <;> norm_num
  have htv2 (a b : Fin 4) : vertPartial (vertPartial f_time a) b p = 0 := by
    rw [hft_eq, vertPartial2_qPoly]; simp
  have hLapH : horizLaplacianF γ N f_time p = 2 := by
    dsimp only [γ, N]; rw [horizLaplacianF_minkowskiPlusMinus]; simp only [hth2]; norm_num
  have hLapV : vertLaplacianF γ f_time p = 0 := by
    dsimp only [γ]; rw [vertLaplacianF_minkowskiPlusMinus]; simp only [htv2]; norm_num
  have hGradH : horizGradSqF γ N f_time p = 0 := by
    dsimp only [γ, N]; rw [horizGradSqF_minkowskiPlusMinus]; simp only [hth1]; norm_num
  have hGradV : vertGradSqF γ f_time p = 0 := by
    dsimp only [γ]; rw [vertGradSqF_minkowskiPlusMinus]; simp only [htv1]; norm_num
  have hScal : bundleScalarR γ N f_time p = -6 := by
    dsimp only [γ, N]
    rw [bundleScalarR_minkowskiPlusMinus hft_cd, hLapH, hLapV, hGradH, hGradV, hft_p]; norm_num
  have hfe_time : SatisfiesBundleFieldEqs γ N f_time p
      (diagFluidStress 0 (-Real.exp (f_time p) * 2))
      (diagFluidStress 3 (-Real.exp (f_time p) * 3)) := by
    refine (satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mpr ⟨fun mu nu ↦ ?_, fun a b ↦ ?_⟩
    · by_cases hne : mu = nu
      · subst hne; dsimp only [γ, N]
        rw [horizEinsteinTensor_def, horizRicci_minkowskiPlusMinus hft_cd mu mu,
          hLapH, hGradH, hScal, conformalMetricMatrix_apply,
          metricMatrix_minkowskiPlusMinus_apply, hft_exp, hth1, hth2]
        fin_cases mu <;> simp [diagFluidStress_def] <;> norm_num
      · dsimp only [γ, N]
        rw [horizEinsteinTensor_minkowskiPlusMinus_of_ne hft_cd hne,
          diagFluidStress_of_ne _ _ hne, hth1, hth1, hth2]
        have hnot : ¬(mu = 0 ∧ nu = 0) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
        simp [hnot]
    · by_cases hne : a = b
      · subst hne; dsimp only [γ, N]
        rw [vertEinsteinTensor_def, vertRicci_minkowskiPlusMinus hft_cd a a,
          hLapV, hGradV, hScal, conformalMetricMatrix_apply,
          metricMatrix_minkowskiPlusMinus_apply, hft_exp, htv1, htv2]
        fin_cases a <;> simp [diagFluidStress_def] <;> norm_num
      · dsimp only [γ, N]
        rw [vertEinsteinTensor_minkowskiPlusMinus_of_ne hft_cd hne,
          diagFluidStress_of_ne _ _ hne, htv1, htv1, htv2]; simp
  have hnot_pap_time : ∀ pH pV : ℝ, ¬ paperFlatFieldEquations f_time p 0 pH 3 pV := by
    intro pH pV hpap
    let F_t : Prod4 → ℝ := fun q ↦ Real.exp (-2⁻¹ * (q.1 0) ^ 2)
    have hFt_pos : 0 < F_t p := Real.exp_pos _
    have hFt_val : F_t p = 1 := by simp [F_t, p]
    have hFt_cd : ContDiffAt ℝ 2 F_t p := by
      let x0 : Prod4 →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ Vec4 Vec4)
      change ContDiffAt ℝ 2 (Real.exp ∘ fun q ↦ -2⁻¹ * (x0 q) ^ 2) p
      exact (Real.contDiff_exp.comp (contDiff_const.mul (x0.contDiff.pow 2))).contDiffAt
    have hlog_eq : (fun q ↦ -2 * Real.log (F_t q)) = f_time := by
      ext q; dsimp only [F_t, f_time]; rw [Real.log_exp]; ring
    have hpap_log : paperFlatFieldEquations (fun q ↦ -2 * Real.log (F_t q)) p 0 pH 3 pV := by
      rw [hlog_eq]; exact hpap
    have hFt_h1 {i : Fin 4} (hi : i ≠ 0) (z : Vec4) : horizPartial F_t i (z, p.2) = 0 := by
      have hsq := hasFDerivAt_coord_sq (-2⁻¹) 0 z
      have hexp := (Real.hasDerivAt_exp (-2⁻¹ * z 0 ^ 2)).comp_hasFDerivAt z hsq
      have hfun : (fun u : Vec4 ↦ F_t (u, p.2)) =
          Real.exp ∘ fun u : Vec4 ↦ -2⁻¹ * u 0 ^ 2 := rfl
      rw [horizPartial_apply, hfun]; dsimp only; rw [hexp.fderiv]
      simp [EuclideanSpace.proj, hi.symm]
    have hFt_h2 {i : Fin 4} (hi : i ≠ 0) : horizPartial (horizPartial F_t i) i p = 0 := by
      have hfun : (fun z ↦ horizPartial F_t i (z, p.2)) = fun _ ↦ 0 := funext (hFt_h1 hi)
      rw [horizPartial_apply, hfun, fderiv_const_apply]; rfl
    have hFt_v1 (i : Fin 4) (w : Vec4) : vertPartial F_t i (p.1, w) = 0 := by
      have hfun : (fun u : Vec4 ↦ F_t (p.1, u)) = fun _ ↦ F_t p := rfl
      rw [vertPartial_apply, hfun, fderiv_const_apply]; rfl
    have hFt_v2 (i : Fin 4) : vertPartial (vertPartial F_t i) i p = 0 := by
      have hfun : (fun w ↦ vertPartial F_t i (p.1, w)) = fun _ ↦ 0 := funext (hFt_v1 i)
      rw [vertPartial_apply, hfun, fderiv_const_apply]; rfl
    have hEqH : horizPartial (horizPartial F_t 1) 1 p =
          horizPartial (horizPartial F_t 2) 2 p ∧
        horizPartial (horizPartial F_t 2) 2 p =
          horizPartial (horizPartial F_t 3) 3 p := by
      rw [hFt_h2 (by decide), hFt_h2 (by decide), hFt_h2 (by decide)]; exact ⟨rfl, rfl⟩
    have hEqV : vertPartial (vertPartial F_t 1) 1 p =
          vertPartial (vertPartial F_t 2) 2 p ∧
        vertPartial (vertPartial F_t 2) 2 p =
          vertPartial (vertPartial F_t 3) 3 p := by
      rw [hFt_v2 1, hFt_v2 2, hFt_v2 3]; exact ⟨rfl, rfl⟩
    have hratio := paperFlatFieldEquations_F_diff_ratio hFt_cd hFt_pos hpap_log hEqH hEqV
    rw [hFt_h2 (by decide), hFt_v2 1, hFt_val] at hratio; norm_num at hratio
  exact ⟨contDiffAt_const, minkowskiPlusMinus_isSymm, minkowskiPlusMinus_nondegenerate,
    hf_sep_cd, hflat_sep, hG00_sep, hnot_fe_sep, hft_cd, hfe_time, hnot_pap_time⟩

/-- Counterexample to the spatial fluid signature Eqs. (387) and (395) of `apssamp.tex`:
with `η = diag(1, -1, -1, -1)` (`minkowskiPlusMinus`), for every conformal factor `f`, point `p`,
spatial index `i ≠ 0`, and nonzero pressure/vertical pressure `pr ≠ 0`,
`g_{ii} pr = -(e^f pr) ≠ e^f pr`. In particular, for `f = 0`, `p = (0, 0)`, `i = 1`, `pr = 1`,
`g_{11} * 1 = -1 ≠ 1`. -/
theorem eq387_395_fluid_sign_counterexample
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    {i : Fin 4} (hi : i ≠ 0) {pr : ℝ} (hpr : pr ≠ 0) :
    conformalMetricMatrix (fun _ ↦ minkowskiPlusMinus) f p i i * pr =
        -(Real.exp (f p) * pr) ∧
      conformalMetricMatrix (fun _ ↦ minkowskiPlusMinus) f p i i * pr ≠
        Real.exp (f p) * pr := by
  have hdiag : Matrix.diagonal (![1, -1, -1, -1] : Fin 4 → ℝ) i i = -1 := by
    fin_cases i <;> first | exact absurd rfl hi | simp
  have hval : conformalMetricMatrix (fun _ ↦ minkowskiPlusMinus) f p i i * pr =
      -(Real.exp (f p) * pr) := by
    rw [conformalMetricMatrix_apply, metricMatrix_minkowskiPlusMinus_apply, hdiag]; ring
  refine ⟨hval, ?_⟩
  rw [hval]; intro heq; exact mul_ne_zero (Real.exp_ne_zero _) hpr (by linarith)

end Section4Counterexamples

/-! ### 4. Appendix A Counterexample (Eq. (682)) -/

section AppendixACounterexamples

/-- Counterexample to Appendix A Eq. (682) of `apssamp.tex`: on the 4D FLRW base metric with
`a(t) = 1`, `κ = 0`, `x = (0, 1, π/2, 0)`, and `y = (0, 0, 2, 1)`, all FLRW chart nondegeneracy
and `C²` regularity hypotheses hold, while `cartanNonlinearConn γ (x, y) 1 3 = -1 ≠ -2 =
paperAppendixAN13 0 (x, y)`. -/
theorem appendixA_eq682_counterexample :
    (let γ : EuclideanSpace ℝ (Fin 4) →
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      flrwBaseMetric (fun _ ↦ 1) 0
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 2, 1]
    ContDiffAt ℝ 2 γ x ∧ (γ x).toBilinForm.IsSymm ∧ (γ x).toBilinForm.Nondegenerate ∧
      cartanNonlinearConn γ (x, y) 1 3 = -1 ∧
      paperAppendixAN13 0 (x, y) = -2 ∧
      cartanNonlinearConn γ (x, y) 1 3 ≠ paperAppendixAN13 0 (x, y)) := by
  intro γ x y
  have hcd : ContDiffAt ℝ 2 γ x := contDiffAt_flrwBaseMetric contDiffAt_const (by norm_num)
  have hsymm : (γ x).toBilinForm.IsSymm := flrwBaseMetric_isSymm (fun _ ↦ 1) 0 x
  have hk : (1 : ℝ) - 0 * x 1 ^ 2 ≠ 0 := by norm_num
  have hr : x 1 ≠ 0 := by norm_num [x]
  have hsin : Real.sin (x 2) ≠ 0 := by simp [x]
  have hnd : (γ x).toBilinForm.Nondegenerate :=
    flrwBaseMetric_nondegenerate (by norm_num) hk hr hsin
  have htrue : cartanNonlinearConn γ (x, y) 1 3 = -1 := by
    dsimp only [γ]
    rw [cartanNonlinearConn_flrw_13 (a := fun _ ↦ 1) (κ := 0) (p := (x, y))
      (differentiableAt_const (1 : ℝ)) (by norm_num) hk hr hsin]; simp [x, y]
  have hpap : paperAppendixAN13 0 (x, y) = -2 := by rw [paperAppendixAN13_def]; simp [x, y]
  exact ⟨hcd, hsymm, hnd, htrue, hpap, cartanNonlinearConn_flrw_13_counterexample⟩

end AppendixACounterexamples

end Papers.arxiv_2308_13308
