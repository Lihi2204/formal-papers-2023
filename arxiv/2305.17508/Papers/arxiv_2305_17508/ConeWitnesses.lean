module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Pairs of associated Yamabe
   almost solitons with vertical potential on almost contact complex Riemannian manifolds",
   arXiv:2305.17508 (v1), https://arxiv.org/abs/2305.17508, DOI:
   https://doi.org/10.3390/math11132870. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17508.ConeSolitons
public import Papers.arxiv_2305_17508.ConformalNorden

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Concrete Non-Vacuity Witnesses and Section 6 Discrepancy Counterexamples

Concrete 2-dimensional conformal Norden surface witnesses on `ℝ × ℝ` and their 3-dimensional
warped cones `coneBMetric` over `PosReal × (ℝ × ℝ)` from Section 6 of Mancho Manev,
*Pairs of associated Yamabe almost solitons with vertical potential on almost contact complex
Riemannian manifolds* (`arXiv:2305.17508v1`).

## Main declarations

- **Flat Kähler–Norden surface (`u = 0`)**:
  `flatNordenSurface`, `isW0_flatNordenSurface`, `coneBMetric_flatNordenSurface_isF5Zero`,
  `coneBMetric_flatNordenSurface_solitonPair`.
- **Non-constant-curvature witness (`u(x, y) = (1 / 2) x²`)**:
  `nonConstCurvNordenSurface`, `nonConstCurvNordenSurface_sectionalCurvature`,
  `not_exists_constSectionalCurvature_nonConstCurvNordenSurface`.
- **de Sitter witness (`u(x, y) = -log(cosh x)`)**:
  `deSitterNordenSurface`, `deSitterNordenSurface_hasConstSectionalCurvature_one`,
  `deSitterNordenSurface_twin_hasConstSectionalCurvature_zero`,
  `coneBMetric_deSitterNordenSurface_flat`, `coneBMetric_deSitterNordenSurface_not_isF5`,
  `coneBMetric_deSitterNordenSurface_solitonPair`,
  `coneBMetric_deSitterNordenSurface_yamabeSoliton`.
- **Tilted de Sitter witness (`u(x, y) = -log(cosh((5 / 4) x + (3 / 4) y))`)**:
  `tiltedDeSitterNordenSurface`, `tiltedDeSitterNordenSurface_hasConstSectionalCurvature_one`,
  `tiltedDeSitterNordenSurface_twin_hasConstSectionalCurvature`,
  `coneBMetric_tiltedDeSitterNordenSurface_associatedScalarCurvature_ne`.

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`), Section 6:
  explicit non-vacuity and sharpness witnesses for L805, L823–857, and `\eqref{ttt}`.

## Formalization notes

- Section 6 discrepancy 1 (`not_exists_constSectionalCurvature_nonConstCurvNordenSurface`):
  a 2-dimensional almost complex Norden manifold need not have constant sectional curvature
  (`nonConstCurvNordenSurface` has `K'(x, y) = -exp(-x²)`).
- Section 6 discrepancy 2 (`coneBMetric_deSitterNordenSurface_flat`,
  `coneBMetric_deSitterNordenSurface_not_isF5`, `coneBMetric_deSitterNordenSurface_solitonPair`):
  on `coneBMetric deSitterNordenSurface`, flatness (`k' = 1`, `R = 0`, `τ = 0`) and membership in
  class `𝓕₅` are mutually exclusive; `(coneBMetric deSitterNordenSurface).metric` carries a true
  Yamabe soliton `(g; c t ξ, -c)` (`coneBMetric_deSitterNordenSurface_yamabeSoliton`).
- Section 6 discrepancy 3 (`coneBMetric_tiltedDeSitterNordenSurface_associatedScalarCurvature_ne`):
  on the flat non-`𝓕₅` cone over `tiltedDeSitterNordenSurface` (`k' = 1`, `k̃' = -15 / 8`),
  the associated scalar curvature is `τ̃ = -(23 / 4) / t² ≠ -2 / t²`.
- See `Papers/arxiv_2305_17508/README.md` (`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_17508

/-! ### Concrete Non-Vacuity Witness and Section 6 Discrepancy Counterexamples -/

section ConcreteWitnesses

private lemma finrank_r2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-! #### 1. Flat Kähler–Norden Surface (`u = 0`): Joint Non-Vacuity Witness for Sections 5–6 -/

/-- The flat 2-dimensional Kähler–Norden surface `(ℝ², J_std, dx² - dy²)`. -/
def flatNordenSurface : Manifold.NordenStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  conformalNordenSurface (fun _ ↦ 0) contDiff_const

/-- `flatNordenSurface` is Kähler–Norden (`∇' J = 0`). -/
theorem isW0_flatNordenSurface : flatNordenSurface.IsW0 := by
  rw [Manifold.NordenStructure.isW0_iff_covDerivJ_eq_zero]
  intro p v w
  let wf := NormedSpace.fromTangentSpace p w
  let Y := constFieldR2 wf
  have hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% Y) p :=
    (contMDiff_constFieldR2 wf p).mdifferentiableAt (by simp)
  have hYp : Y p = w := (NormedSpace.fromTangentSpace p).injective (by simp [Y, wf])
  have h := flatNordenSurface.covDerivJ_apply hY v
  rw [hYp] at h
  apply (NormedSpace.fromTangentSpace p).injective
  rw [h, map_sub, map_zero]
  have hJY : (fun y ↦ flatNordenSurface.J y (Y y)) = constFieldR2 (-wf.2, wf.1) :=
    funext fun y ↦ (NormedSpace.fromTangentSpace y).injective (by
      rw [flatNordenSurface, conformalNordenSurface_J_apply]; simp [Y])
  have hmdJY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (T% (constFieldR2 (-wf.2, wf.1))) p :=
    (contMDiff_constFieldR2 (-wf.2, wf.1) p).mdifferentiableAt (by simp)
  rw [hJY, flatNordenSurface, Manifold.NordenStructure.cov_def,
    conformalNordenSurface_leviCivitaConnection _ _ hmdJY v,
    conformalNordenSurface_J_apply, conformalNordenSurface_leviCivitaConnection _ _ hY v]
  simp only [Y, constFieldR2_apply, ContinuousLinearEquiv.apply_symm_apply, fderiv_const_apply,
    zero_apply, zero_mul, add_zero, Prod.fst_zero, Prod.snd_zero, neg_zero,
    Prod.mk_zero_zero, sub_self]

/-- The warped cone over `flatNordenSurface` lies in the closed-Lee-form subclass `𝓕₅⁰`. -/
theorem coneBMetric_flatNordenSurface_isF5Zero :
    IsF5Zero (coneBMetric flatNordenSurface) :=
  coneBMetric_isF5Zero_of_isW0 flatNordenSurface finrank_r2 isW0_flatNordenSurface

/-- Complete joint non-vacuity witness for Sections 5 and 6: for arbitrary `c ≠ 0` and `c̃ ≠ 0`,
`coneBMetric flatNordenSurface` is a 3-dimensional `𝓕₅⁰` almost contact B-metric manifold carrying
the pair of associated Yamabe almost solitons `(g; c t ξ, -2 / t² - c)` and
`(g̃; c̃ t ξ, -2 / t² - c̃)` with concircular, torqued, vertical torse-forming potentials. -/
theorem coneBMetric_flatNordenSurface_solitonPair {c ctilde : ℝ} (hc : c ≠ 0) (hct : ctilde ≠ 0) :
    IsF5Zero (coneBMetric flatNordenSurface) ∧
      IsVerticalPotential (coneBMetric flatNordenSurface)
        (conePotential flatNordenSurface c) (fun p ↦ c * p.1.1) ∧
      IsVerticalPotential (coneBMetric flatNordenSurface)
        (conePotential flatNordenSurface ctilde) (fun p ↦ ctilde * p.1.1) ∧
      IsConcircularField (coneBMetric flatNordenSurface)
        (conePotential flatNordenSurface c) (fun _ ↦ c) ∧
      IsConcircularField (coneBMetric flatNordenSurface).toAssociatedStructure
        (conePotential flatNordenSurface ctilde) (fun _ ↦ ctilde) ∧
      IsTorquedField (coneBMetric flatNordenSurface)
        (conePotential flatNordenSurface c) (fun _ ↦ c) 0 ∧
      IsTorquedField (coneBMetric flatNordenSurface).toAssociatedStructure
        (conePotential flatNordenSurface ctilde) (fun _ ↦ ctilde) 0 ∧
      IsAssociatedYamabeAlmostSolitonPair (coneBMetric flatNordenSurface)
        (conePotential flatNordenSurface c) (fun p ↦ -(2 / p.1.1 ^ 2) - c)
        (conePotential flatNordenSurface ctilde) (fun p ↦ -(2 / p.1.1 ^ 2) - ctilde) :=
  ⟨coneBMetric_flatNordenSurface_isF5Zero,
    isVerticalPotential_conePotential flatNordenSurface hc,
    isVerticalPotential_conePotential flatNordenSurface hct,
    isConcircularField_conePotential flatNordenSurface c,
    isConcircularField_associated_conePotential flatNordenSurface ctilde,
    isTorquedField_conePotential flatNordenSurface c,
    isTorquedField_associated_conePotential flatNordenSurface ctilde,
    isAssociatedYamabeAlmostSolitonPair_of_isW0 flatNordenSurface finrank_r2
      isW0_flatNordenSurface c ctilde⟩

/-! #### 2. First Section 6 Discrepancy Counterexample (`u(x, y) = (1 / 2) x²`) -/

private lemma contDiff_nonConstCurvU : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2) :=
  contDiff_const.mul (contDiff_fst.pow 2)

/-- The 2-dimensional almost complex Norden surface `(ℝ², J_std, e^{x²} (dx² - dy²))`, witnessing
that a 2D almost complex Norden manifold need not have constant sectional curvature
(Section 6 discrepancy 1). -/
def nonConstCurvNordenSurface : Manifold.NordenStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  conformalNordenSurface (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2) contDiff_nonConstCurvU

private lemma fderiv_nonConstCurvU (q : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2) q =
      q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) q.1 q.1 := by
    convert (hasDerivAt_pow 2 q.1).const_mul (1 / 2 : ℝ) using 1; ring
  have h2 := h1.hasFDerivAt.comp q ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q))
  rw [show ContinuousLinearMap.toSpanSingleton ℝ q.1 ∘L ContinuousLinearMap.fst ℝ ℝ ℝ =
      q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ from ContinuousLinearMap.ext fun v ↦ by
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, mul_comm]] at h2
  exact h2.fderiv

/-- The sectional curvature of `nonConstCurvNordenSurface` at `p = (x, y)` equals `-exp(-x²)`. -/
theorem nonConstCurvNordenSurface_sectionalCurvature (p : ℝ × ℝ) :
    nonConstCurvNordenSurface.metric.sectionalCurvature
        nonConstCurvNordenSurface.cov p
        ((NormedSpace.fromTangentSpace p).symm (1, 0))
        ((NormedSpace.fromTangentSpace p).symm (0, 1)) =
      -Real.exp (-(p.1 ^ 2)) := by
  rw [nonConstCurvNordenSurface, conformalNordenSurface_sectionalCurvature]
  have hux : (fun q : ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ (1 / 2 : ℝ) * r.1 ^ 2) q (1, 0)) =
      Prod.fst := funext fun q ↦ by
    rw [fderiv_nonConstCurvU]; simp [smul_apply]
  have huy : (fun q : ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ (1 / 2 : ℝ) * r.1 ^ 2) q (0, 1)) =
      fun _ ↦ 0 := funext fun q ↦ by
    rw [fderiv_nonConstCurvU]; simp [smul_apply]
  rw [hux, huy, show fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) p = ContinuousLinearMap.fst ℝ ℝ ℝ from
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv, fderiv_const_apply]
  simp only [ContinuousLinearMap.coe_fst', zero_apply, sub_zero, mul_one]
  congr 2; ring

/-- **Section 6 discrepancy 1 counterexample (to L805)**: `nonConstCurvNordenSurface` is a 2D
almost complex Norden manifold without constant sectional curvature
(`K'(0, 0) = -1 ≠ -e⁻¹ = K'(1, 0)`). -/
theorem not_exists_constSectionalCurvature_nonConstCurvNordenSurface :
    ¬ ∃ k' : ℝ, HasConstSectionalCurvature nonConstCurvNordenSurface k' := by
  rintro ⟨k', hk'⟩
  rw [hasConstSectionalCurvature_iff] at hk'
  have hnd0 : nonConstCurvNordenSurface.metric.IsNonDegeneratePlane (0, 0)
      ((NormedSpace.fromTangentSpace ((0 : ℝ), (0 : ℝ))).symm (1, 0))
      ((NormedSpace.fromTangentSpace ((0 : ℝ), (0 : ℝ))).symm (0, 1)) := by
    rw [nonConstCurvNordenSurface]
    exact conformalNordenSurface_isNonDegeneratePlane_std _ contDiff_nonConstCurvU (0, 0)
  have hnd1 : nonConstCurvNordenSurface.metric.IsNonDegeneratePlane (1, 0)
      ((NormedSpace.fromTangentSpace ((1 : ℝ), (0 : ℝ))).symm (1, 0))
      ((NormedSpace.fromTangentSpace ((1 : ℝ), (0 : ℝ))).symm (0, 1)) := by
    rw [nonConstCurvNordenSurface]
    exact conformalNordenSurface_isNonDegeneratePlane_std _ contDiff_nonConstCurvU (1, 0)
  have h0 := hk' (0, 0) ((NormedSpace.fromTangentSpace ((0 : ℝ), (0 : ℝ))).symm (1, 0))
    ((NormedSpace.fromTangentSpace ((0 : ℝ), (0 : ℝ))).symm (0, 1)) hnd0
  have h1 := hk' (1, 0) ((NormedSpace.fromTangentSpace ((1 : ℝ), (0 : ℝ))).symm (1, 0))
    ((NormedSpace.fromTangentSpace ((1 : ℝ), (0 : ℝ))).symm (0, 1)) hnd1
  rw [nonConstCurvNordenSurface.sectionalCurv_def,
    nonConstCurvNordenSurface_sectionalCurvature] at h0 h1
  have h01 : (-(0 ^ 2 : ℝ)) = -(1 ^ 2 : ℝ) := Real.exp_injective (neg_inj.mp (h0.trans h1.symm))
  norm_num at h01

/-! #### 3. Linear-Argument Hyperbolic-Secant Family (`u(x, y) = -log(cosh(a x + b y))`) -/

private def sechLogU (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.log (Real.cosh (a * p.1 + b * p.2))

private lemma contDiff_sechLogU (a b : ℝ) : ContDiff ℝ ∞ (sechLogU a b) :=
  (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).cosh.log
    fun _ ↦ (Real.cosh_pos _).ne').neg

private lemma hasFDerivAt_linear_r2 (a b : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q) |>.const_mul a).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q) |>.const_mul b)

private lemma fderiv_sechLogU (a b : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (sechLogU a b) q =
      (-Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2)) •
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -Real.log (Real.cosh s))
      (-Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2)) (a * q.1 + b * q.2) := by
    convert ((Real.hasDerivAt_cosh (a * q.1 + b * q.2)).log (Real.cosh_pos _).ne').neg using 1
    ring
  have hcomp : HasFDerivAt ((fun s : ℝ ↦ -Real.log (Real.cosh s)) ∘
        fun p : ℝ × ℝ ↦ a * p.1 + b * p.2)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (-Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2)) ∘L
          (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    h1.hasFDerivAt.comp q (hasFDerivAt_linear_r2 a b q)
  change fderiv ℝ ((fun s : ℝ ↦ -Real.log (Real.cosh s)) ∘
      fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) q = _
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

private lemma hasFDerivAt_tanh_linear (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ -Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2))
      (ContinuousLinearMap.toSpanSingleton ℝ (-(1 / Real.cosh (a * p.1 + b * p.2) ^ 2)) ∘L
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -Real.sinh s / Real.cosh s)
      (-(1 / Real.cosh (a * p.1 + b * p.2) ^ 2)) (a * p.1 + b * p.2) := by
    have hc : Real.cosh (a * p.1 + b * p.2) ≠ 0 := (Real.cosh_pos _).ne'
    convert (Real.hasDerivAt_sinh (a * p.1 + b * p.2)).neg.div
      (Real.hasDerivAt_cosh (a * p.1 + b * p.2)) hc using 1
    simp only [Pi.neg_apply]
    have hsq := Real.cosh_sq_sub_sinh_sq (a * p.1 + b * p.2)
    field_simp [hc]; linarith
  exact h1.hasFDerivAt.comp p (hasFDerivAt_linear_r2 a b p)

private lemma fderiv_tanh_linear (a b : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ -Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2))
        p v =
      -(a * v.1 + b * v.2) / Real.cosh (a * p.1 + b * p.2) ^ 2 := by
  rw [(hasFDerivAt_tanh_linear a b p).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

private lemma differentiableAt_tanh_linear (a b : ℝ) (p : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ -Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2)) p :=
  (hasFDerivAt_tanh_linear a b p).differentiableAt

private lemma exp_neg_two_sechLogU (a b : ℝ) (p : ℝ × ℝ) :
    Real.exp (-2 * sechLogU a b p) = Real.cosh (a * p.1 + b * p.2) ^ 2 := by
  rw [sechLogU, show -2 * -Real.log (Real.cosh (a * p.1 + b * p.2)) =
      Real.log (Real.cosh (a * p.1 + b * p.2) ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (pow_pos (Real.cosh_pos _) 2)]

private lemma sechLogU_sectionalCurvature (a b : ℝ) (p : ℝ × ℝ) :
    (conformalNordenSurface (sechLogU a b) (contDiff_sechLogU a b)).metric.sectionalCurvature
        (conformalNordenSurface (sechLogU a b) (contDiff_sechLogU a b)).cov p
        ((NormedSpace.fromTangentSpace p).symm (1, 0))
        ((NormedSpace.fromTangentSpace p).symm (0, 1)) = a ^ 2 - b ^ 2 := by
  rw [conformalNordenSurface_sectionalCurvature]
  have hux : (fun q : ℝ × ℝ ↦ fderiv ℝ (sechLogU a b) q (1, 0)) =
      fun q ↦ a * (-Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2)) :=
    funext fun q ↦ by
      rw [fderiv_sechLogU]; simp [add_apply, smul_apply, mul_comm]
  have huy : (fun q : ℝ × ℝ ↦ fderiv ℝ (sechLogU a b) q (0, 1)) =
      fun q ↦ b * (-Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2)) :=
    funext fun q ↦ by
      rw [fderiv_sechLogU]; simp [add_apply, smul_apply, mul_comm]
  have hdt := differentiableAt_tanh_linear a b p
  rw [hux, huy, fderiv_const_mul hdt, fderiv_const_mul hdt, smul_apply, smul_apply,
    fderiv_tanh_linear a b p (1, 0), fderiv_tanh_linear a b p (0, 1), exp_neg_two_sechLogU]
  have hc : Real.cosh (a * p.1 + b * p.2) ≠ 0 := (Real.cosh_pos _).ne'
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]; field_simp [hc]; ring

private lemma sechLogU_twin_sectionalCurvature (a b : ℝ) (p : ℝ × ℝ) :
    (conformalNordenSurface (sechLogU a b)
        (contDiff_sechLogU a b)).toAssociatedStructure.metric.sectionalCurvature
      (conformalNordenSurface (sechLogU a b)
        (contDiff_sechLogU a b)).toAssociatedStructure.cov p
      ((NormedSpace.fromTangentSpace p).symm (1, 0))
      ((NormedSpace.fromTangentSpace p).symm (0, 1)) = -(2 * a * b) := by
  rw [conformalNordenSurface_twin_sectionalCurvature]
  have huy : (fun q : ℝ × ℝ ↦ fderiv ℝ (sechLogU a b) q (0, 1)) =
      fun q ↦ b * (-Real.sinh (a * q.1 + b * q.2) / Real.cosh (a * q.1 + b * q.2)) :=
    funext fun q ↦ by
      rw [fderiv_sechLogU]; simp [add_apply, smul_apply, mul_comm]
  rw [huy, fderiv_const_mul (differentiableAt_tanh_linear a b p), smul_apply,
    fderiv_tanh_linear a b p (1, 0), exp_neg_two_sechLogU]
  have hc : Real.cosh (a * p.1 + b * p.2) ≠ 0 := (Real.cosh_pos _).ne'
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero]; field_simp [hc]

private lemma sechLogU_hasConstSectionalCurvature (a b : ℝ) :
    HasConstSectionalCurvature
      (conformalNordenSurface (sechLogU a b) (contDiff_sechLogU a b)) (a ^ 2 - b ^ 2) :=
  hasConstSectionalCurvature_of_coord_r2 _ (a ^ 2 - b ^ 2) (sechLogU_sectionalCurvature a b)

private lemma sechLogU_twin_hasConstSectionalCurvature (a b : ℝ) :
    HasConstSectionalCurvature
      (conformalNordenSurface (sechLogU a b) (contDiff_sechLogU a b)).toAssociatedStructure
      (-(2 * a * b)) :=
  hasConstSectionalCurvature_of_coord_r2 _ (-(2 * a * b)) (sechLogU_twin_sectionalCurvature a b)

/-! #### 4. Second Section 6 Discrepancy Witness (`u(x, y) = -log(cosh x)`): Flat Non-`𝓕₅` Cone -/

/-- The 2-dimensional de Sitter Norden surface `(ℝ², J_std, sech²(x) (dx² - dy²))`, with constant
sectional curvature `k' = 1` and flat twin metric (`k̃' = 0`). -/
def deSitterNordenSurface : Manifold.NordenStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  conformalNordenSurface (sechLogU 1 0) (contDiff_sechLogU 1 0)

/-- `deSitterNordenSurface` has constant sectional curvature `1`. -/
theorem deSitterNordenSurface_hasConstSectionalCurvature_one :
    HasConstSectionalCurvature deSitterNordenSurface 1 := by
  simpa [deSitterNordenSurface] using sechLogU_hasConstSectionalCurvature 1 0

/-- The twin Norden structure of `deSitterNordenSurface` is flat (`k̃' = 0`). -/
theorem deSitterNordenSurface_twin_hasConstSectionalCurvature_zero :
    HasConstSectionalCurvature deSitterNordenSurface.toAssociatedStructure 0 := by
  simpa [deSitterNordenSurface] using sechLogU_twin_hasConstSectionalCurvature 1 0

/-- **Section 6 discrepancy 2 witness**: the warped cone `coneBMetric deSitterNordenSurface` is flat
(`R = 0`, `τ = 0`) and satisfies `τ̃ = -2 / t²`. -/
theorem coneBMetric_deSitterNordenSurface_flat (p : PosReal × (ℝ × ℝ)) :
    (coneBMetric deSitterNordenSurface).cov.curvatureTensor p = 0 ∧
      (coneBMetric deSitterNordenSurface).scalarCurvature p = 0 ∧
      (coneBMetric deSitterNordenSurface).associatedScalarCurvature p = -(2 / p.1.1 ^ 2) := by
  refine ⟨(coneBMetric_curvatureTensor_eq_zero_iff deSitterNordenSurface finrank_r2
        deSitterNordenSurface_hasConstSectionalCurvature_one).mpr rfl p, ?_, ?_⟩
  · rw [coneBMetric_scalarCurvature_of_hasConstSectionalCurvature deSitterNordenSurface finrank_r2
      deSitterNordenSurface_hasConstSectionalCurvature_one p]; ring
  · rw [coneBMetric_associatedScalarCurvature_of_twin_hasConstSectionalCurvature
      deSitterNordenSurface finrank_r2
      deSitterNordenSurface_twin_hasConstSectionalCurvature_zero p]; ring

/-- **Section 6 discrepancy 2 witness**: the flat warped cone `coneBMetric deSitterNordenSurface`
is not in class `𝓕₅` (confirming that flatness `k' = 1` and membership in `𝓕₅` are mutually
exclusive). -/
theorem coneBMetric_deSitterNordenSurface_not_isF5 :
    ¬ (coneBMetric deSitterNordenSurface).IsF5 := by
  intro h5
  let p : PosReal × (ℝ × ℝ) := (⟨1, mem_PosReal.mpr (by norm_num)⟩, (0, 0))
  exact coneBMetric_not_flat_of_isF5 deSitterNordenSurface finrank_r2 h5 p
    (coneBMetric_deSitterNordenSurface_flat p).1

/-- The flat non-`𝓕₅` warped cone `coneBMetric deSitterNordenSurface` carries the pair of
associated Yamabe almost solitons `(g; c t ξ, -c)` (a Yamabe soliton) and
`(g̃; c̃ t ξ, -2 / t² - c̃)`. -/
theorem coneBMetric_deSitterNordenSurface_solitonPair (c ctilde : ℝ) :
    IsAssociatedYamabeAlmostSolitonPair (coneBMetric deSitterNordenSurface)
      (conePotential deSitterNordenSurface c) (fun _ ↦ -c)
      (conePotential deSitterNordenSurface ctilde) (fun p ↦ -(2 / p.1.1 ^ 2) - ctilde) := by
  have h1 : (fun _ : PosReal × (ℝ × ℝ) ↦ -c) = coneSolitonFunc 1 c := by
    ext p; rw [coneSolitonFunc_apply]; ring
  have h2 : (fun p : PosReal × (ℝ × ℝ) ↦ -(2 / p.1.1 ^ 2) - ctilde) =
      coneSolitonFunc 0 ctilde := by
    ext p; rw [coneSolitonFunc_apply]; ring
  rw [isAssociatedYamabeAlmostSolitonPair_iff, h1, h2]
  exact ⟨isYamabeAlmostSoliton_conePotential deSitterNordenSurface finrank_r2
      deSitterNordenSurface_hasConstSectionalCurvature_one c,
    isYamabeAlmostSoliton_associated_conePotential deSitterNordenSurface finrank_r2
      deSitterNordenSurface_twin_hasConstSectionalCurvature_zero ctilde⟩

/-- On the flat warped cone `coneBMetric deSitterNordenSurface`, the canonical vertical potential
`c t ξ` defines a Yamabe soliton `(g; c t ξ, -c)` with constant soliton function `-c`. -/
theorem coneBMetric_deSitterNordenSurface_yamabeSoliton (c : ℝ) :
    IsYamabeSoliton (coneBMetric deSitterNordenSurface).metric
      (conePotential deSitterNordenSurface c) (-c) := by
  rw [isYamabeSoliton_def]
  exact ((isAssociatedYamabeAlmostSolitonPair_iff _ _ _ _ _).mp
    (coneBMetric_deSitterNordenSurface_solitonPair c 0)).1

/-! #### 5. Third Section 6 Discrepancy Witness (`u(x, y) = -log(cosh((5/4)x + (3/4)y))`) -/

/-- The tilted 2-dimensional de Sitter Norden surface
`(ℝ², J_std, sech²((5 / 4) x + (3 / 4) y) (dx² - dy²))`, with `k' = 1` and `k̃' = -15 / 8`. -/
def tiltedDeSitterNordenSurface : Manifold.NordenStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  conformalNordenSurface (sechLogU (5 / 4) (3 / 4)) (contDiff_sechLogU (5 / 4) (3 / 4))

/-- `tiltedDeSitterNordenSurface` has constant sectional curvature `1`
(`(5/4)² - (3/4)² = 1`). -/
theorem tiltedDeSitterNordenSurface_hasConstSectionalCurvature_one :
    HasConstSectionalCurvature tiltedDeSitterNordenSurface 1 := by
  have h := sechLogU_hasConstSectionalCurvature (5 / 4) (3 / 4)
  rw [show (5 / 4 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 = 1 by norm_num] at h
  simpa [tiltedDeSitterNordenSurface] using h

/-- The twin Norden structure of `tiltedDeSitterNordenSurface` has constant sectional curvature
`-15 / 8` (`-2 * (5/4) * (3/4) = -15 / 8`). -/
theorem tiltedDeSitterNordenSurface_twin_hasConstSectionalCurvature :
    HasConstSectionalCurvature tiltedDeSitterNordenSurface.toAssociatedStructure (-(15 / 8)) := by
  have h := sechLogU_twin_hasConstSectionalCurvature (5 / 4) (3 / 4)
  rw [show -(2 * (5 / 4 : ℝ) * (3 / 4 : ℝ)) = -(15 / 8 : ℝ) by norm_num] at h
  simpa [tiltedDeSitterNordenSurface] using h

/-- **Section 6 discrepancy 3 counterexample**: on the flat (`k' = 1`) non-`𝓕₅` warped cone
`coneBMetric tiltedDeSitterNordenSurface`, the associated scalar curvature equals
`τ̃ = -(23 / 4) / t² ≠ -2 / t²` everywhere, showing that `\eqref{ttt}` fails once `𝓕₅` is dropped
in order to achieve flatness `k' = 1`. -/
theorem coneBMetric_tiltedDeSitterNordenSurface_associatedScalarCurvature_ne
    (p : PosReal × (ℝ × ℝ)) :
    (coneBMetric tiltedDeSitterNordenSurface).associatedScalarCurvature p = -(23 / 4) / p.1.1 ^ 2 ∧
      (coneBMetric tiltedDeSitterNordenSurface).associatedScalarCurvature p ≠ -(2 / p.1.1 ^ 2) := by
  have htau : (coneBMetric tiltedDeSitterNordenSurface).associatedScalarCurvature p =
      -(23 / 4) / p.1.1 ^ 2 := by
    rw [coneBMetric_associatedScalarCurvature_of_twin_hasConstSectionalCurvature
      tiltedDeSitterNordenSurface finrank_r2
      tiltedDeSitterNordenSurface_twin_hasConstSectionalCurvature p]; ring
  refine ⟨htau, fun heq ↦ ?_⟩
  rw [htau] at heq
  have ht2 : p.1.1 ^ 2 ≠ 0 := pow_ne_zero 2 p.1.2.ne'
  have hmul := congrArg (· * p.1.1 ^ 2) heq
  rw [div_mul_cancel₀ _ ht2, neg_mul, div_mul_cancel₀ _ ht2] at hmul
  norm_num at hmul

end ConcreteWitnesses

end Papers.arxiv_2305_17508

end
