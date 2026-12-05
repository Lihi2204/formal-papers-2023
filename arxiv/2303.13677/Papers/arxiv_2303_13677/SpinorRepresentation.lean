module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Dami Lee, Wonjoo Lee,
   Seong-Deog Yang, "Spinor representation in isotropic 3-space via Laguerre geometry",
   arXiv:2303.13677, https://arxiv.org/abs/2303.13677, DOI:
   https://doi.org/10.1007/s00025-023-02031-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Green.ClosedExact
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2303_13677.HermitianFrame
public import Papers.arxiv_2303_13677.HermitianModel
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.SpinTransformation
public import Papers.arxiv_2303_13677.SurfaceTheory
public import Papers.arxiv_2303_13677.WirtingerCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Green.Basic

/-!
# Spinor Representation of Conformal Immersions in Isotropic 3-Space

This module formalizes Section 3.3 of `spinorI3.tex`
(`arXiv:2303.13677`):

- `flatModelX`: the flat base immersion `X(z) = [[0, z], [z̄, 0]]` with trivial conformal factor
  `σ = 0` and identity adapted Hermitian frame `F = 1`.
- `spinRepB`, `spinorIntegrand`, `spinorGauss`, `reLineIntegral`: explicit matrix representation
  `B = [[α, β̄], [0, ᾱ]]`, integrand `(α β, α², -i α², α β)`, lightlike Gauss map formula,
  and line integral `Re ∫ · dz` via `TauCeti.Green.planarPoincarePotential`.
- `exists_spinor_representation`: local spinor representation of any
  `C²` oriented conformal immersion on a star-convex open set, with corrected integration factor
  (omitting the source's spurious outer `1/2` in `\label{eqn:representation}`), metric, mean
  curvature, Hopf differential, and lightlike Gauss map.
- `kenmotsu_prescribed_meanCurv_compat`: prescribing `H` yields the
  spinor compatibility condition automatically.
- `spinor_representation_of_xZ_eq`, `spinor_representation_converse`: direct robustness check of
  all spinor representation claims.
-/

namespace Papers.arxiv_2303_13677

public section

noncomputable section

open Complex Matrix PaperLib.Green PseudoEuclidean TauCeti TauCeti.Green
open scoped Matrix.Norms.Elementwise

/-! ### 1. Flat Model Immersion `X₀`, Spinor Matrix `B`, and Lightlike Gauss Map -/

section FlatAndSpinor

/-- Flat base conformal immersion `X(u, v) = (0, u, v, 0)^t`, corresponding to
`[[0, z], [z̄, 0]]` in `Herm(2)`. -/
def flatModelX (z : ℂ) : Fin 4 → ℝ := ![0, z.re, z.im, 0]

lemma flatModelX_def (z : ℂ) : flatModelX z = ![0, z.re, z.im, 0] := by rfl

@[simp] lemma flatModelX_zero (z : ℂ) : flatModelX z 0 = 0 := by rfl
@[simp] lemma flatModelX_one (z : ℂ) : flatModelX z 1 = z.re := by rfl
@[simp] lemma flatModelX_two (z : ℂ) : flatModelX z 2 = z.im := by rfl
@[simp] lemma flatModelX_three (z : ℂ) : flatModelX z 3 = 0 := by rfl

lemma flatModelX_mem_isotropicSpace (z : ℂ) : flatModelX z ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord]; simp

lemma toHermMat_flatModelX (z : ℂ) :
    toHermMat (flatModelX z) = Matrix.of ![![0, z], ![star z, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

private def flatModelXCLM : ℂ →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![0, Complex.reCLM, Complex.imCLM, 0]

private lemma flatModelX_eq_clm : flatModelX = fun z ↦ flatModelXCLM z := by
  ext z i; fin_cases i <;> rfl

lemma differentiableAt_flatModelX (z : ℂ) : DifferentiableAt ℝ flatModelX z := by
  rw [flatModelX_eq_clm]; exact flatModelXCLM.differentiableAt

lemma fderiv_flatModelX (z v : ℂ) : fderiv ℝ flatModelX z v = flatModelX v := by
  have hd : HasFDerivAt flatModelX flatModelXCLM z := by
    rw [flatModelX_eq_clm]; exact flatModelXCLM.hasFDerivAt
  rw [hd.fderiv]; exact (congrFun flatModelX_eq_clm v).symm

lemma contDiffOn_flatModelX (U : Set ℂ) : ContDiffOn ℝ 2 flatModelX U := by
  rw [flatModelX_eq_clm]; exact flatModelXCLM.contDiff.contDiffOn

/-- `flatModelX` is an oriented conformal immersion on every open set `U ⊆ ℂ` with `σ = 0`. -/
theorem isOrientedConformalImmersionOn_flatModelX {U : Set ℂ} (hU : IsOpen U) :
    IsOrientedConformalImmersionOn flatModelX (fun _ ↦ 0) U := by
  refine (isOrientedConformalImmersionOn_def _ _ _).mpr ⟨?_, fun z _ ↦ ?_⟩
  · refine (isConformalSpacelikeImmersionOn_def _ _ _).mpr
      ⟨hU, contDiffOn_flatModelX U, contDiffOn_const, fun z _ ↦ flatModelX_mem_isotropicSpace z,
       fun z _ ↦ ?_⟩
    simp [fderiv_flatModelX, minkowskiInner_apply]
  · simp [fderiv_flatModelX]

/-- The constant identity matrix `F = 1` is an adapted `SU(1, 0, 1)` frame for `flatModelX`. -/
theorem isAdaptedHermitianFrameOn_flatModelX {U : Set ℂ} (hU : IsOpen U) :
    IsAdaptedHermitianFrameOn flatModelX (fun _ ↦ 0) (fun _ ↦ 1) U := by
  refine (isAdaptedHermitianFrameOn_def _ _ _ _).mpr ⟨hU, contDiffOn_const, fun _ _ ↦ ?_, ?_⟩
  · rw [isInSU101_iff_coords]; simp
  · intro z _
    simp [fderiv_flatModelX, show flatModelX 1 = ![0, 1, 0, 0] from by ext i; fin_cases i <;> simp,
      show flatModelX Complex.I = ![0, 0, 1, 0] from by ext i; fin_cases i <;> simp]

lemma xZ_flatModelX (z : ℂ) : xZ flatModelX z = ![0, (2 : ℂ)⁻¹, -I / 2, 0] := by
  have hdf := differentiableAt_flatModelX z
  ext i
  rw [xZ_apply flatModelX hdf i, fderiv_flatModelX, fderiv_flatModelX]
  fin_cases i <;> simp; ring

lemma XZ_flatModelX (z : ℂ) : XZ flatModelX z = matEp := by
  rw [XZ_def, xZ_flatModelX]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · linear_combination -(2 : ℂ)⁻¹ * I_sq
  · linear_combination (2 : ℂ)⁻¹ * I_sq

lemma meanCurv_flatModelX {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    meanCurv flatModelX (fun _ ↦ 0) z = 0 := by
  have hx := ((isOrientedConformalImmersionOn_def _ _ _).mp
    (isOrientedConformalImmersionOn_flatModelX hU)).1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ofReal_meanCurv_eq_complexMinkowskiInner hx hz]
  have hxz : xZ flatModelX = fun _ ↦ ![0, (2 : ℂ)⁻¹, -I / 2, 0] := funext xZ_flatModelX
  have hzzb : xZZBar flatModelX z = 0 := by
    rw [xZZBar_def, hxz, wDzBar_const]
  rw [hzzb, complexMinkowskiInner_zero_left, mul_zero]

lemma hopfCoeff_flatModelX {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    hopfCoeff flatModelX z = 0 := by
  have hx := ((isOrientedConformalImmersionOn_def _ _ _).mp
    (isOrientedConformalImmersionOn_flatModelX hU)).1
  rw [hopfCoeff_eq_complexMinkowskiInner hx hz]
  have hxz : xZ flatModelX = fun _ ↦ ![0, (2 : ℂ)⁻¹, -I / 2, 0] := funext xZ_flatModelX
  have hzz : xZZ flatModelX z = 0 := by
    rw [xZZ_def, hxz, wDz_const]
  rw [hzz, complexMinkowskiInner_zero_left]

/-- Spinor matrix `B = [[α, β̄], [0, ᾱ]]`. -/
def spinRepB (α β : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![α z, star (β z)], ![0, star (α z)]]

lemma spinRepB_def (α β : ℂ → ℂ) (z : ℂ) :
    spinRepB α β z = Matrix.of ![![α z, star (β z)], ![0, star (α z)]] := by rfl

@[simp] lemma spinRepB_apply_zero_zero (α β : ℂ → ℂ) (z : ℂ) :
    spinRepB α β z 0 0 = α z := by rfl
@[simp] lemma spinRepB_apply_zero_one (α β : ℂ → ℂ) (z : ℂ) :
    spinRepB α β z 0 1 = star (β z) := by rfl
@[simp] lemma spinRepB_apply_one_zero (α β : ℂ → ℂ) (z : ℂ) :
    spinRepB α β z 1 0 = 0 := by rfl
@[simp] lemma spinRepB_apply_one_one (α β : ℂ → ℂ) (z : ℂ) :
    spinRepB α β z 1 1 = star (α z) := by rfl

theorem isInSpinGroupG_spinRepB_iff {α β : ℂ → ℂ} {z : ℂ} :
    IsInSpinGroupG (spinRepB α β z) ↔ α z ≠ 0 := by
  rw [isInSpinGroupG_iff_coords]; simp

theorem det_spinRepB (α β : ℂ → ℂ) (z : ℂ) :
    (spinRepB α β z).det = (Complex.normSq (α z) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [mul_comm, Complex.normSq_eq_conj_mul_self]

lemma contDiffOn_spinRepB {α β : ℂ → ℂ} {U : Set ℂ} {n : WithTop ℕ∞}
    (hα : ContDiffOn ℝ n α U) (hβ : ContDiffOn ℝ n β U) :
    ContDiffOn ℝ n (spinRepB α β) U := by
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp
  · exact hα
  · exact Complex.conjCLE.contDiff.comp_contDiffOn hβ
  · exact contDiffOn_const
  · exact Complex.conjCLE.contDiff.comp_contDiffOn hα

/-- Complex integrand vector `(α β, α², -i α², α β)` appearing in `dX = Re(F(z) dz)`. -/
def spinorIntegrand (α β : ℂ → ℂ) (z : ℂ) : Fin 4 → ℂ :=
  ![α z * β z, α z ^ 2, -I * α z ^ 2, α z * β z]

lemma spinorIntegrand_def (α β : ℂ → ℂ) (z : ℂ) :
    spinorIntegrand α β z = ![α z * β z, α z ^ 2, -I * α z ^ 2, α z * β z] := by rfl

@[simp] lemma spinorIntegrand_zero (α β : ℂ → ℂ) (z : ℂ) :
    spinorIntegrand α β z 0 = α z * β z := by rfl
@[simp] lemma spinorIntegrand_one (α β : ℂ → ℂ) (z : ℂ) :
    spinorIntegrand α β z 1 = α z ^ 2 := by rfl
@[simp] lemma spinorIntegrand_two (α β : ℂ → ℂ) (z : ℂ) :
    spinorIntegrand α β z 2 = -I * α z ^ 2 := by rfl
@[simp] lemma spinorIntegrand_three (α β : ℂ → ℂ) (z : ℂ) :
    spinorIntegrand α β z 3 = α z * β z := by rfl

/-- Normalized lightlike Gauss map vector `-1/2 (1 + |h|², 2 Re h, -2 Im h, -1 + |h|²)`
from spinor ratio `h : ℂ`. -/
def spinorGauss (h : ℂ) : Fin 4 → ℝ :=
  ![-(1 + Complex.normSq h) / 2, -h.re, h.im, (1 - Complex.normSq h) / 2]

lemma spinorGauss_def (h : ℂ) :
    spinorGauss h = ![-(1 + Complex.normSq h) / 2, -h.re, h.im, (1 - Complex.normSq h) / 2] := by
  rfl

theorem spinorGauss_eq_neg_half_smul (h : ℂ) :
    spinorGauss h =
      -(2 : ℝ)⁻¹ • ![1 + Complex.normSq h, 2 * h.re, -2 * h.im, -1 + Complex.normSq h] := by
  ext i; fin_cases i <;> simp [spinorGauss_def] <;> ring

theorem spinorGauss_eq_normalizedIsoPlaneDirOfSlopes (h : ℂ) :
    spinorGauss h = normalizedIsoPlaneDirOfSlopes (-h.re) h.im := by
  ext i; fin_cases i <;> simp [spinorGauss_def, Complex.normSq_apply, sq] <;> ring

theorem isNormalizedIsoPlaneDir_spinorGauss (h : ℂ) : IsNormalizedIsoPlaneDir (spinorGauss h) := by
  rw [spinorGauss_eq_normalizedIsoPlaneDirOfSlopes]
  exact isNormalizedIsoPlaneDir_ofSlopes (-h.re) h.im

theorem toHermMat_spinorGauss (h : ℂ) :
    toHermMat (spinorGauss h) =
      Matrix.of ![![-(Complex.normSq h : ℂ), -star h], ![-h, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinorGauss_def, Complex.normSq_apply] <;> ring

lemma spinCompatCond_im_iff {α β : ℂ → ℂ} {z : ℂ} (hβ : DifferentiableAt ℝ β z) :
    (α z * wDzBar β z).im = 0 ↔
      α z * wDzBar β z - star (α z) * wDz (fun w ↦ star (β w)) z = 0 := by
  rw [wDz_star β hβ, sub_eq_zero, ← star_mul, mul_comm (wDzBar β z) (α z)]
  constructor
  · intro him
    rw [Complex.star_def]
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]
    rw [Complex.mul_im] at him
    linarith
  · intro hstar
    have him := congrArg Complex.im hstar
    rw [Complex.star_def, Complex.conj_im] at him
    linarith

lemma spinOmega_spinRepB {α β : ℂ → ℂ} {z : ℂ}
    (hα_d : DifferentiableAt ℝ α z) (hβ_d : DifferentiableAt ℝ β z) (hα_ne : α z ≠ 0)
    (hα_hol : wDzBar α z = 0) :
    spinOmega (fun _ ↦ 1) (spinRepB α β) z 0 0 = (α z)⁻¹ * wDz α z ∧
      spinOmega (fun _ ↦ 1) (spinRepB α β) z 0 1 =
        (Complex.normSq (α z) : ℂ)⁻¹ * star (α z * wDzBar β z) ∧
      spinLambda (fun _ ↦ 1) (spinRepB α β) z 0 0 = 0 ∧
      spinLambda (fun _ ↦ 1) (spinRepB α β) z 0 1 =
        (Complex.normSq (α z) : ℂ)⁻¹ *
          star (α z * wDz β z - β z * wDz α z) := by
  have hB : DifferentiableAt ℝ (spinRepB α β) z := by
    rw [differentiableAt_matrix_iff]
    intro i j; fin_cases i <;> fin_cases j <;> dsimp
    · exact hα_d
    · exact Complex.conjCLE.differentiableAt.comp z hβ_d
    · exact differentiableAt_const 0
    · exact Complex.conjCLE.differentiableAt.comp z hα_d
  have hG : IsInSpinGroupG (spinRepB α β z) := isInSpinGroupG_spinRepB_iff.mpr hα_ne
  have hBinv := isInSpinGroupG_inv_coords hG
  rw [spinRepB_apply_zero_zero] at hBinv
  have hns : (Complex.normSq (α z) : ℂ) = α z * star (α z) := by
    rw [Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
  have hs_ne : star (α z) ≠ 0 := star_ne_zero.mpr hα_ne
  have hBinv_01 : (spinRepB α β z)⁻¹ 0 1 = -star (β z) / (Complex.normSq (α z) : ℂ) := by
    have hmul := congrArg (· 0 1) (isInSpinGroupG_inv_mul_self hG)
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      spinRepB_apply_zero_one, spinRepB_apply_one_one] at hmul
    rw [hBinv.2.1] at hmul
    rw [hns]
    field_simp [hα_ne, hs_ne] at hmul ⊢
    linear_combination hmul
  have hDz00 : wDz (spinRepB α β) z 0 0 = wDz α z :=
    wDz_matrix_apply (spinRepB α β) hB 0 0
  have hDz01 : wDz (spinRepB α β) z 0 1 = star (wDzBar β z) := by
    rw [wDz_matrix_apply (spinRepB α β) hB 0 1]; exact wDz_star β hβ_d
  have hDz10 : wDz (spinRepB α β) z 1 0 = 0 := by
    rw [wDz_matrix_apply (spinRepB α β) hB 1 0]; exact wDz_const 0 z
  have hDz11 : wDz (spinRepB α β) z 1 1 = 0 := by
    rw [wDz_matrix_apply (spinRepB α β) hB 1 1]
    change wDz (fun w ↦ star (α w)) z = 0
    rw [wDz_star α hα_d, hα_hol, star_zero]
  have hDzb00 : wDzBar (spinRepB α β) z 0 0 = 0 := by
    rw [wDzBar_matrix_apply (spinRepB α β) hB 0 0]; exact hα_hol
  have hDzb01 : wDzBar (spinRepB α β) z 0 1 = star (wDz β z) := by
    rw [wDzBar_matrix_apply (spinRepB α β) hB 0 1]; exact wDzBar_star β hβ_d
  have hDzb10 : wDzBar (spinRepB α β) z 1 0 = 0 := by
    rw [wDzBar_matrix_apply (spinRepB α β) hB 1 0]; exact wDzBar_const 0 z
  have hDzb11 : wDzBar (spinRepB α β) z 1 1 = star (wDz α z) := by
    rw [wDzBar_matrix_apply (spinRepB α β) hB 1 1]; exact wDzBar_star α hα_d
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [spinOmega_def, inv_one, Matrix.one_mul, Matrix.mul_one]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hBinv.2.1, hDz00, hDz10]
  · rw [spinOmega_def, inv_one, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hBinv.2.1, hBinv_01, hDz01, hDz11, mul_zero,
      add_zero, star_mul]
    rw [hns]
    field_simp [hα_ne, hs_ne]
  · rw [spinLambda_def, inv_one, Matrix.one_mul, Matrix.mul_one]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hDzb00, hDzb10]
  · rw [spinLambda_def, inv_one, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hBinv.2.1, hBinv_01, hDzb01, hDzb11, star_sub,
      star_mul]
    rw [hns]
    field_simp [hα_ne, hs_ne]
    ring

end FlatAndSpinor

/-! ### 2. Real Line Integral `reLineIntegral` on Star-Convex Open Sets -/

section ReLineIntegral

/-- Componentwise real line integral `z ↦ Re ∫_{z₀}^z F(w) dw` along the radial segment
`[z₀, z]`. -/
def reLineIntegral (z₀ : ℂ) (F : ℂ → Fin 4 → ℂ) (z : ℂ) (i : Fin 4) : ℝ :=
  planarPoincarePotential z₀ (fun w ↦ (F w i).re) (fun w ↦ -(F w i).im) z

lemma reLineIntegral_def (z₀ : ℂ) (F : ℂ → Fin 4 → ℂ) (z : ℂ) (i : Fin 4) :
    reLineIntegral z₀ F z i =
      planarPoincarePotential z₀ (fun w ↦ (F w i).re) (fun w ↦ -(F w i).im) z := by rfl

@[simp] lemma reLineIntegral_self (z₀ : ℂ) (F : ℂ → Fin 4 → ℂ) (i : Fin 4) :
    reLineIntegral z₀ F z₀ i = 0 := by
  rw [reLineIntegral_def, planarPoincarePotential_self]

lemma reLineIntegral_mem_isotropicSpace {z₀ : ℂ} {F : ℂ → Fin 4 → ℂ} {U : Set ℂ}
    (hs : StarConvex ℝ z₀ U) (hF03 : ∀ w ∈ U, F w 0 = F w 3) {z : ℂ} (hz : z ∈ U) :
    reLineIntegral z₀ F z ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord, reLineIntegral_def, reLineIntegral_def]
  apply planarPoincarePotential_congr
  · intro w hw; simp [hF03 w (hs.segment_subset hz hw)]
  · intro w hw; simp [hF03 w (hs.segment_subset hz hw)]

/-- Closedness of the real 1-form `Re(f(z) dz) = f.re du - f.im dv` is equivalent to
`(wDzBar f z).im = 0`. -/
lemma isClosedOneFormOn_of_wDzBar_im_eq_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (him : ∀ z ∈ U, (wDzBar f z).im = 0) :
    IsClosedOneFormOn (fun w ↦ (f w).re) (fun w ↦ -(f w).im) U := by
  let P : ℂ → ℝ := fun w ↦ (f w).re
  let Q : ℂ → ℝ := fun w ↦ -(f w).im
  have hP_cd : ContDiffOn ℝ 1 P U := Complex.reCLM.contDiff.comp_contDiffOn hf
  have hQ_cd : ContDiffOn ℝ 1 Q U := (Complex.imCLM.contDiff.comp_contDiffOn hf).neg
  rw [isClosedOneFormOn_iff]
  refine ⟨fun z hz ↦
    ⟨(hP_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz),
     (hQ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)⟩,
    fun z hz ↦ ?_⟩
  have hP_d : DifferentiableAt ℝ P z :=
    (hP_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hQ_d : DifferentiableAt ℝ Q z :=
    (hQ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hsplit : ∀ w, f w = ((P w : ℝ) : ℂ) - I * ((Q w : ℝ) : ℂ) := fun w ↦ by
    apply Complex.ext <;> simp [P, Q]
  have hff : fderiv ℝ f z =
      Complex.ofRealCLM.comp (fderiv ℝ P z) -
        (I • Complex.ofRealCLM).comp (fderiv ℝ Q z) := by
    have hP1 := Complex.ofRealCLM.hasFDerivAt.comp z hP_d.hasFDerivAt
    have hQ1 := (I • Complex.ofRealCLM).hasFDerivAt.comp z hQ_d.hasFDerivAt
    exact ((hP1.sub hQ1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hsplit)).fderiv
  have hf1 : fderiv ℝ f z 1 = (fderiv ℝ P z 1 : ℂ) - I * (fderiv ℝ Q z 1 : ℂ) := by
    rw [hff]; simp [Complex.ofRealCLM_apply]
  have hfI : fderiv ℝ f z Complex.I =
      (fderiv ℝ P z Complex.I : ℂ) - I * (fderiv ℝ Q z Complex.I : ℂ) := by
    rw [hff]; simp [Complex.ofRealCLM_apply]
  have him_z := him z hz
  rw [wDzBar_apply, hf1, hfI] at him_z
  simp only [smul_eq_mul, add_im, mul_im, sub_im, sub_re, mul_re, I_re, I_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, one_mul, mul_zero, inv_im, re_ofNat, im_ofNat,
    inv_re] at him_z
  norm_num [Complex.normSq_ofNat] at him_z
  rw [curl_eq_deriv_slices hP_d hQ_d]
  have hQd_re : deriv (fun u : ℝ ↦ Q ⟨u, z.im⟩) z.re = fderiv ℝ Q z 1 := by
    have hc_eq : (fun t : ℝ ↦ (⟨t, z.im⟩ : ℂ)) = fun t : ℝ ↦ (t : ℂ) + I * (z.im : ℂ) := by
      ext t; apply Complex.ext <;> simp
    have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + I * (z.im : ℂ)) (1 : ℂ) z.re := by
      simpa using (hasDerivAt_id z.re).ofReal_comp.add_const (I * (z.im : ℂ))
    rw [← hc_eq] at hc
    exact (hQ_d.hasFDerivAt.comp_hasDerivAt z.re hc).deriv
  have hPd_im : deriv (fun y : ℝ ↦ P ⟨z.re, y⟩) z.im = fderiv ℝ P z Complex.I := by
    have hc_eq : (fun t : ℝ ↦ (⟨z.re, t⟩ : ℂ)) = fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) * I := by
      ext t; apply Complex.ext <;> simp
    have hc : HasDerivAt (fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) * I) Complex.I z.im := by
      simpa using ((hasDerivAt_id z.im).ofReal_comp.mul_const I).const_add (z.re : ℂ)
    rw [← hc_eq] at hc
    exact (hP_d.hasFDerivAt.comp_hasDerivAt z.im hc).deriv
  rw [hQd_re, hPd_im]
  linarith

lemma reLineIntegral_contDiffOn_and_xZ {x₀ : Fin 4 → ℝ} {z₀ : ℂ}
    {F : ℂ → Fin 4 → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hs : StarConvex ℝ z₀ U)
    (hx₀ : x₀ ∈ isotropicSpaceSubmodule)
    (hF_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w ↦ F w i) U)
    (hF_im : ∀ z ∈ U, ∀ i : Fin 4, (wDzBar (fun w ↦ F w i) z).im = 0)
    (hF03 : ∀ z ∈ U, F z 0 = F z 3) :
    let x : ℂ → Fin 4 → ℝ := fun z i ↦ x₀ i + reLineIntegral z₀ F z i
    ContDiffOn ℝ 2 x U ∧ (∀ z ∈ U, x z ∈ isotropicSpaceSubmodule) ∧
      ∀ z ∈ U, xZ x z = (2 : ℂ)⁻¹ • F z := by
  intro x
  let P : Fin 4 → ℂ → ℝ := fun i w ↦ (F w i).re
  let Q : Fin 4 → ℂ → ℝ := fun i w ↦ -(F w i).im
  have hP_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (P i) U := fun i ↦
    Complex.reCLM.contDiff.comp_contDiffOn (hF_cd i)
  have hQ_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (Q i) U := fun i ↦
    (Complex.imCLM.contDiff.comp_contDiffOn (hF_cd i)).neg
  have hpot : ∀ i : Fin 4,
      HasPlanarPotentialOn (P i) (Q i) (fun z ↦ x z i) U := fun i ↦ by
    have hp := PaperLib.StarConvex.hasPlanarPotentialOn_planarPoincarePotential
      hs hU (hP_cd i) (hQ_cd i)
      (isClosedOneFormOn_of_wDzBar_im_eq_zero hU (hF_cd i) (fun z hz ↦ hF_im z hz i))
    simpa only [x, reLineIntegral_def, add_comm (x₀ i)] using hp.add_const (x₀ i)
  have hx_cd : ContDiffOn ℝ 2 x U := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    have hf_diff : DifferentiableOn ℝ (fun z ↦ x z i) U := fun z hz ↦
      ((hasPlanarPotentialOn_iff_fderiv_apply.mp (hpot i)) z hz).1.differentiableWithinAt
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_apply hU.uniqueDiffOn]
    refine ⟨hf_diff, fun h1 ↦ by simp at h1, fun v ↦ ?_⟩
    have heq : ∀ z ∈ U, fderivWithin ℝ (fun z ↦ x z i) U z v = v.re * P i z + v.im * Q i z :=
      fun z hz ↦ by
        obtain ⟨_, h1, hI⟩ := hasPlanarPotentialOn_iff_fderiv_apply.mp (hpot i) z hz
        have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
        conv_lhs =>
          rw [fderivWithin_of_isOpen hU hz, hv, map_add, map_smul, map_smul, smul_eq_mul,
            smul_eq_mul, h1, hI]
    exact (((contDiffOn_const (c := v.re)).mul (hP_cd i)).add
      ((contDiffOn_const (c := v.im)).mul (hQ_cd i))).congr heq
  refine ⟨hx_cd, fun z hz ↦ isotropicSpaceSubmodule.add_mem hx₀
    (reLineIntegral_mem_isotropicSpace hs hF03 hz), fun z hz ↦ ?_⟩
  have hxd : DifferentiableAt ℝ x z :=
    (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  ext i
  obtain ⟨_, h1_i, hI_i⟩ := hasPlanarPotentialOn_iff_fderiv_apply.mp (hpot i) z hz
  rw [xZ_apply x hxd i, ← fderiv_pi_apply x hxd 1 i,
    ← fderiv_pi_apply x hxd Complex.I i, h1_i, hI_i]
  apply Complex.ext <;> simp [P, Q]

/-- On a star-convex open domain `U`, any `C¹` map `x : U → ℝ⁴` is recovered from `2 • x_z` via
`reLineIntegral`. -/
theorem eq_add_reLineIntegral_of_xZ {x : ℂ → Fin 4 → ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hs : StarConvex ℝ z₀ U) (hx_cd : ContDiffOn ℝ 1 x U)
    {z : ℂ} (hz : z ∈ U) (i : Fin 4) :
    x z i = x z₀ i + reLineIntegral z₀ (fun w ↦ (2 : ℂ) • xZ x w) z i := by
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, AffineMap.lineMap z₀ z t ∈ U := fun t ht ↦ by
    have htu : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
    refine hs.segment_subset hz ⟨1 - t, t, sub_nonneg.mpr htu.2, htu.1, sub_add_cancel _ _, ?_⟩
    exact (AffineMap.lineMap_apply_module z₀ z t).symm
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ x (AffineMap.lineMap z₀ z s) i)
        (oneForm (fun w ↦ ((2 : ℂ) • xZ x w i).re)
          (fun w ↦ -((2 : ℂ) • xZ x w i).im) (AffineMap.lineMap z₀ z t) (z - z₀)) t := by
    intro t ht
    have hwt : AffineMap.lineMap z₀ z t ∈ U := hseg t ht
    have hxd : DifferentiableAt ℝ x (AffineMap.lineMap z₀ z t) :=
      (hx_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hwt)
    have hxi : DifferentiableAt ℝ (fun w ↦ x w i) (AffineMap.lineMap z₀ z t) :=
      differentiableAt_pi.mp hxd i
    have hc : HasDerivAt (fun s : ℝ ↦ x (AffineMap.lineMap z₀ z s) i)
        ((fderiv ℝ (fun w ↦ x w i) (AffineMap.lineMap z₀ z t)) (z - z₀)) t :=
      hxi.hasFDerivAt.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (x := t))
    have h1_eq : ((2 : ℂ) • xZ x (AffineMap.lineMap z₀ z t) i).re =
        fderiv ℝ (fun w ↦ x w i) (AffineMap.lineMap z₀ z t) 1 := by
      rw [smul_eq_mul, xZ_apply x hxd i, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
        fderiv_pi_apply x hxd 1 i]
      simp
    have hI_eq : -((2 : ℂ) • xZ x (AffineMap.lineMap z₀ z t) i).im =
        fderiv ℝ (fun w ↦ x w i) (AffineMap.lineMap z₀ z t) Complex.I := by
      rw [smul_eq_mul, xZ_apply x hxd i, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
        fderiv_pi_apply x hxd Complex.I i]
      simp
    have hlin : (fderiv ℝ (fun w ↦ x w i) (AffineMap.lineMap z₀ z t)) (z - z₀) =
        oneForm (fun w ↦ ((2 : ℂ) • xZ x w i).re)
          (fun w ↦ -((2 : ℂ) • xZ x w i).im) (AffineMap.lineMap z₀ z t) (z - z₀) := by
      rw [oneForm_apply, h1_eq, hI_eq]
      have hv : z - z₀ = (z - z₀).re • (1 : ℂ) + (z - z₀).im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [← hlin]
    exact hc
  have hxz_cd : ContDiffOn ℝ 0 (fun w ↦ (2 : ℂ) • xZ x w i) U :=
    (contDiffOn_pi.mp (contDiffOn_xZ hU hx_cd (by norm_num)) i).const_smul (2 : ℂ)
  have hP_cont : ContinuousOn (fun w ↦ ((2 : ℂ) • xZ x w i).re) U :=
    Complex.reCLM.continuous.comp_continuousOn hxz_cd.continuousOn
  have hQ_cont : ContinuousOn (fun w ↦ -((2 : ℂ) • xZ x w i).im) U :=
    (Complex.imCLM.continuous.comp_continuousOn hxz_cd.continuousOn).neg
  have hline_cont : Continuous (fun t : ℝ ↦ AffineMap.lineMap z₀ z t) := by
    simp only [AffineMap.lineMap_apply_module]; fun_prop
  have hform_cont : ContinuousOn
      (fun t : ℝ ↦ oneForm (fun w ↦ ((2 : ℂ) • xZ x w i).re)
        (fun w ↦ -((2 : ℂ) • xZ x w i).im) (AffineMap.lineMap z₀ z t) (z - z₀))
      (Set.uIcc 0 1) := by
    have heq : (fun t : ℝ ↦ oneForm (fun w ↦ ((2 : ℂ) • xZ x w i).re)
        (fun w ↦ -((2 : ℂ) • xZ x w i).im) (AffineMap.lineMap z₀ z t) (z - z₀)) =
        fun t : ℝ ↦ ((2 : ℂ) • xZ x (AffineMap.lineMap z₀ z t) i).re * (z - z₀).re +
          (-((2 : ℂ) • xZ x (AffineMap.lineMap z₀ z t) i).im) * (z - z₀).im := by
      ext t; exact oneForm_apply _ _ _ _
    rw [heq]
    exact ((hP_cont.comp hline_cont.continuousOn hseg).mul continuousOn_const).add
      ((hQ_cont.comp hline_cont.continuousOn hseg).mul continuousOn_const)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hform_cont.intervalIntegrable
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hint
  rw [reLineIntegral_def, planarPoincarePotential_def]
  change x z i = x z₀ i + ∫ t in (0 : ℝ)..1,
    oneForm (fun w ↦ ((2 : ℂ) • xZ x w i).re) (fun w ↦ -((2 : ℂ) • xZ x w i).im)
      (AffineMap.lineMap z₀ z t) (z - z₀)
  rw [hint]; ring

end ReLineIntegral

/-! ### 3. Spinor Representation Theorem (`thm:spinor`) and Prescribed Mean Curvature Remark -/

section SpinorRepresentationThm

/-- **Spinor representation of conformal immersions**:
on any star-convex open set `U ⊆ ℂ` (with center `z₀`), every `C²` oriented conformal
immersion `x : U → I³` with conformal factor `e^{2σ}` is represented by a non-vanishing
holomorphic function `α : U → ℂ` and a `C¹` function `β : U → ℂ` satisfying
`α β_{z̄} - \bar{α} \bar{β}_z = 0` such that:
1. `x_z = (1/2) (α β, α², -i α², α β)`;
2. `x(z) = x(z₀) + Re ∫_{z₀}^z (α β, α², -i α², α β) dw` (`\label{eqn:representation}`,
   omitting the source's spurious outer `1/2`);
3. `e^{2σ} = |α|⁴`;
4. `H = β_{z̄} / (\bar{α} |α|²)`;
5. `Q = (1/2)(α β_z - β α_z)`;
6. `g = -1/2 (1 + |β/α|², 2 Re(β/α), -2 Im(β/α), -1 + |β/α|²)`. -/
theorem exists_spinor_representation {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U) (hs : StarConvex ℝ z₀ U) :
    ∃ α β : ℂ → ℂ,
      DifferentiableOn ℂ α U ∧ (∀ z ∈ U, α z ≠ 0) ∧ ContDiffOn ℝ 1 β U ∧
      (∀ z ∈ U, α z * wDzBar β z - star (α z) * wDz (fun w ↦ star (β w)) z = 0) ∧
      (∀ z ∈ U, xZ x z = (2 : ℂ)⁻¹ • spinorIntegrand α β z) ∧
      (∀ z ∈ U, ∀ i : Fin 4,
        x z i = x z₀ i + reLineIntegral z₀ (spinorIntegrand α β) z i) ∧
      (∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (α z) ^ 2) ∧
      (∀ z ∈ U,
        (meanCurv x σ z : ℂ) = wDzBar β z / (star (α z) * (Complex.normSq (α z) : ℂ))) ∧
      (∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * (α z * wDz β z - β z * wDz α z)) ∧
      (∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (β z / α z)) := by
  obtain ⟨hx1, _⟩ := (isOrientedConformalImmersionOn_def x σ U).mp hx
  obtain ⟨hU, hx_cd, hσ_cd, hxI, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx1
  obtain ⟨F, hF⟩ := exists_adaptedHermitianFrameOn_of_starConvex hx hs
  obtain ⟨_, hF_cd, hF_su, _⟩ := (isAdaptedHermitianFrameOn_def x σ F U).mp hF
  let α : ℂ → ℂ := fun w ↦ (Real.exp (σ w / 2) : ℂ) * F w 0 0
  let β : ℂ → ℂ := fun w ↦ (Real.exp (σ w / 2) : ℂ) * star (F w 0 1)
  let B : ℂ → Matrix (Fin 2) (Fin 2) ℂ := spinRepB α β
  have hF00_cd : ContDiffOn ℝ 1 (fun w ↦ F w 0 0) U :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hF_cd 0) 0
  have hF01_cd : ContDiffOn ℝ 1 (fun w ↦ F w 0 1) U :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hF_cd 0) 1
  have hexp_cd : ContDiffOn ℝ 1 (fun w ↦ (Real.exp (σ w / 2) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.contDiff_exp.comp_contDiffOn (hσ_cd.div_const 2))
  have hα_cd : ContDiffOn ℝ 1 α U := hexp_cd.mul hF00_cd
  have hβ_cd : ContDiffOn ℝ 1 β U :=
    hexp_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn hF01_cd)
  have hB_cd : ContDiffOn ℝ 1 B U := contDiffOn_spinRepB hα_cd hβ_cd
  have hB_eq : ∀ w ∈ U, B w = (Real.exp (σ w / 2) : ℂ) • F w := fun w hw ↦ by
    obtain ⟨h10, h11, _⟩ := (isInSU101_iff_coords (F w)).mp (hF_su w hw)
    have hst : (starRingEnd ℂ) (Real.exp (σ w / 2) : ℂ) = (Real.exp (σ w / 2) : ℂ) :=
      Complex.conj_ofReal _
    change spinRepB α β w = (Real.exp (σ w / 2) : ℂ) • F w
    rw [spinRepB_def]
    ext i j; fin_cases i <;> fin_cases j
    · dsimp [α]
    · dsimp [β]; rw [map_mul, hst, Complex.conj_conj, mul_comm]
    · dsimp; rw [h10, mul_zero]
    · dsimp [α]; rw [h11, map_mul, hst, Complex.star_def, mul_comm]
  have hα_ne : ∀ z ∈ U, α z ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨_, _, h00⟩ := (isInSU101_iff_coords (F z)).mp (hF_su z hz)
    rcases mul_eq_zero.mp h0 with hexp0 | hF0
    · exact (Real.exp_pos _).ne' (Complex.ofReal_eq_zero.mp hexp0)
    · simp [hF0] at h00
  have hBG : ∀ z ∈ U, IsInSpinGroupG (B z) := fun z hz ↦
    isInSpinGroupG_spinRepB_iff.mpr (hα_ne z hz)
  have hnormSq_α : ∀ z ∈ U, Complex.normSq (α z) = Real.exp (σ z) := fun z hz ↦ by
    obtain ⟨_, _, h00⟩ := (isInSU101_iff_coords (F z)).mp (hF_su z hz)
    have hst : (starRingEnd ℂ) (Real.exp (σ z / 2) : ℂ) = (Real.exp (σ z / 2) : ℂ) :=
      Complex.conj_ofReal _
    have hmul : α z * star (α z) = (Real.exp (σ z) : ℂ) := by
      simp only [α, Complex.star_def, map_mul, hst]
      calc (Real.exp (σ z / 2) : ℂ) * F z 0 0 *
            ((Real.exp (σ z / 2) : ℂ) * (starRingEnd ℂ) (F z 0 0))
          = ((Real.exp (σ z / 2) : ℂ) * (Real.exp (σ z / 2) : ℂ)) *
              (F z 0 0 * star (F z 0 0)) := by rw [Complex.star_def]; ring
        _ = (Real.exp (σ z) : ℂ) := by
            rw [h00, mul_one, ← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, ← Complex.star_def, hmul]
  have hdetB_eq : ∀ z ∈ U, (B z).det.re = Real.exp (σ z) := fun z hz ↦ by
    rw [det_spinRepB, Complex.ofReal_re, hnormSq_α z hz]
  have hspin : IsSpinTransformationOn x flatModelX B U := by
    refine (isSpinTransformationOn_iff_XZ hU hB_cd hBG
      (hx_cd.differentiableOn (by norm_num))
      ((contDiffOn_flatModelX U).differentiableOn (by norm_num))).mpr fun z hz ↦ ?_
    have hexp_mul : (Real.exp (σ z / 2) : ℂ) * (Real.exp (σ z / 2) : ℂ) =
        (Real.exp (σ z) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    have hstar_exp : star (Real.exp (σ z / 2) : ℂ) = (Real.exp (σ z / 2) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hB_eq z hz, XZ_flatModelX z, Matrix.conjTranspose_smul, hstar_exp, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, smul_smul, hexp_mul,
      ← (XZ_eq_of_isAdaptedHermitianFrameOn hx1 hF hz).1]
  have hnec := spin_transformation_necessity_and_curvatures
    (isOrientedConformalImmersionOn_flatModelX hU) (isAdaptedHermitianFrameOn_flatModelX hU)
    hx_cd hxI hspin
  have hα_wDzBar : ∀ z ∈ U, wDzBar α z = 0 := fun z hz ↦ by
    have hLa00 := (hnec.2 z hz).2.2.2.1
    have hBd : DifferentiableAt ℝ B z :=
      (hB_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hBinv := isInSpinGroupG_inv_coords (hBG z hz)
    change (B z)⁻¹ 1 0 = 0 ∧ (B z)⁻¹ 0 0 = (α z)⁻¹ ∧ (B z)⁻¹ 1 1 = (star (α z))⁻¹ at hBinv
    have hB10_ev : (fun w ↦ B w 1 0) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w _ ↦ by simp [B]
    have hBzb10 : wDzBar B z 1 0 = 0 := by
      rw [wDzBar_matrix_apply B hBd 1 0, wDzBar_def,
        Filter.EventuallyEq.conjWirtingerDeriv_eq hB10_ev, ← wDzBar_def, wDzBar_const]
    rw [spinLambda_def, inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply,
      Fin.sum_univ_two, hBinv.2.1, hBzb10, mul_zero, add_zero, wDzBar_matrix_apply B hBd 0 0]
      at hLa00
    exact (mul_eq_zero.mp hLa00).resolve_left (inv_ne_zero (hα_ne z hz))
  have hα_hol : DifferentiableOn ℂ α U := fun z hz ↦
    ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      ((hα_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz))).mpr
      (by rw [← wDzBar_def]; exact hα_wDzBar z hz)).differentiableWithinAt
  have hcompat : ∀ z ∈ U,
      α z * wDzBar β z - star (α z) * wDz (fun w ↦ star (β w)) z = 0 := fun z hz ↦ by
    have hα_d : DifferentiableAt ℝ α z :=
      (hα_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hβ_d : DifferentiableAt ℝ β z :=
      (hβ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have him := ((spinCompatCond_def _ _ _).mp (hnec.2 z hz).1).1
    obtain ⟨_, hOm01, _, _⟩ := spinOmega_spinRepB hα_d hβ_d (hα_ne z hz) (hα_wDzBar z hz)
    rw [hOm01] at him
    have hns_pos : (0 : ℝ) < Complex.normSq (α z) := Complex.normSq_pos.mpr (hα_ne z hz)
    have hstar_im : (star (α z * wDzBar β z)).im = 0 := by
      have him2 : ((Complex.normSq (α z))⁻¹ : ℝ) * (star (α z * wDzBar β z)).im = 0 := by
        simpa [Complex.ofReal_inv] using him
      exact (mul_eq_zero.mp him2).resolve_left (inv_ne_zero hns_pos.ne')
    have h_im : (α z * wDzBar β z).im = 0 := by
      rw [Complex.star_def, Complex.conj_im] at hstar_im; linarith
    exact (spinCompatCond_im_iff hβ_d).mp h_im
  have hxZ_eq : ∀ z ∈ U, xZ x z = (2 : ℂ)⁻¹ • spinorIntegrand α β z := fun z hz ↦ by
    have hxz_mat := ((isSpinTransformationOn_iff_XZ hU hB_cd hBG
      (hx_cd.differentiableOn (by norm_num))
      ((contDiffOn_flatModelX U).differentiableOn (by norm_num))).mp hspin) z hz
    rw [XZ_flatModelX z, XZ_def] at hxz_mat
    have hmul : B z * matEp * (B z)ᴴ =
        Matrix.of ![![α z * β z, α z ^ 2], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, sq]
    rw [hmul] at hxz_mat
    have hsym := congrArg toHermC.symm hxz_mat
    rw [toHermC.symm_apply_apply] at hsym
    rw [hsym]
    ext i; fin_cases i <;> (simp [toHermC_symm_def, spinorIntegrand_def]; ring)
  have hint : ∀ z ∈ U, ∀ i : Fin 4,
      x z i = x z₀ i + reLineIntegral z₀ (spinorIntegrand α β) z i := fun z hz i ↦ by
    have hrep := eq_add_reLineIntegral_of_xZ hU hs (hx_cd.of_le (by norm_num)) hz i
    rw [hrep, reLineIntegral_def, reLineIntegral_def]
    congr 1
    apply planarPoincarePotential_congr
    · intro w hw; simp [hxZ_eq w (hs.segment_subset hz hw)]
    · intro w hw; simp [hxZ_eq w (hs.segment_subset hz hw)]
  have hmet : ∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (α z) ^ 2 := fun z hz ↦ by
    rw [hnormSq_α z hz, two_mul, Real.exp_add, sq]
  have hH_eq : ∀ z ∈ U,
      (meanCurv x σ z : ℂ) = wDzBar β z / (star (α z) * (Complex.normSq (α z) : ℂ)) := by
    intro z hz
    have hα_d : DifferentiableAt ℝ α z :=
      (hα_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hβ_d : DifferentiableAt ℝ β z :=
      (hβ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hH_raw := (hnec.2 z hz).2.2.2.2.2.2.1
    dsimp only at hH_raw
    have hσ_eq : (0 : ℝ) + Real.log (B z).det.re = σ z := by
      rw [zero_add, hdetB_eq z hz, Real.log_exp]
    have hH_σ : meanCurv x (fun w ↦ 0 + Real.log (B w).det.re) z = meanCurv x σ z := by
      simp only [meanCurv_eq_add_div, hσ_eq]
    rw [hH_σ, meanCurv_flatModelX hU hz, zero_add, neg_zero, Real.exp_zero, one_mul,
      hdetB_eq z hz] at hH_raw
    obtain ⟨_, hOm01, _, _⟩ := spinOmega_spinRepB hα_d hβ_d (hα_ne z hz) (hα_wDzBar z hz)
    have him : (α z * wDzBar β z).im = 0 := (spinCompatCond_im_iff hβ_d).mpr (hcompat z hz)
    have hOm01_re : (spinOmega (fun _ ↦ 1) B z 0 1).re =
        (α z * wDzBar β z).re / Complex.normSq (α z) := by
      rw [hOm01]
      simp [Complex.normSq_ofReal]
      ring
    rw [hOm01_re, ← hnormSq_α z hz] at hH_raw
    have hprod_eq : ((α z * wDzBar β z).re : ℂ) = α z * wDzBar β z := by
      apply Complex.ext <;> simp [him]
    have hs_ne : star (α z) ≠ 0 := star_ne_zero.mpr (hα_ne z hz)
    have hns_eq : (Complex.normSq (α z) : ℂ) = α z * star (α z) := by
      rw [Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
    rw [hH_raw, Complex.ofReal_div, Complex.ofReal_div, hprod_eq, div_div, hns_eq]
    field_simp [hα_ne z hz, hs_ne]
  have hQ_eq : ∀ z ∈ U,
      hopfCoeff x z = (2 : ℂ)⁻¹ * (α z * wDz β z - β z * wDz α z) := fun z hz ↦ by
    have hα_d : DifferentiableAt ℝ α z :=
      (hα_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hβ_d : DifferentiableAt ℝ β z :=
      (hβ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hQ_raw := (hnec.2 z hz).2.2.2.2.2.2.2
    obtain ⟨_, _, _, hLa01⟩ := spinOmega_spinRepB hα_d hβ_d (hα_ne z hz) (hα_wDzBar z hz)
    have hdetC : (B z).det = (Complex.normSq (α z) : ℂ) := det_spinRepB α β z
    have hns_ne : (Complex.normSq (α z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hα_ne z hz)).ne'
    rw [hdetC, Real.exp_zero, Complex.ofReal_one, one_mul, hopfCoeff_flatModelX hU hz, mul_zero,
      add_zero, hLa01, star_mul, star_inv₀, star_star, Complex.star_def, Complex.conj_ofReal]
      at hQ_raw
    rw [hQ_raw]
    field_simp [hns_ne]
  have hg_eq : ∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (β z / α z) := by
    intro z hz
    have hxT := isOrientedConformalImmersionOn_of_spin
      (isOrientedConformalImmersionOn_flatModelX hU) hx_cd hxI hspin
    have hFT := isAdaptedHermitianFrameOn_spinAdaptedFrame
      (isOrientedConformalImmersionOn_flatModelX hU)
      (isAdaptedHermitianFrameOn_flatModelX hU) hx_cd hxI hspin
    have hxT1 := ((isOrientedConformalImmersionOn_def _ _ _).mp hxT).1
    have hG_mat := toHermMat_lightlikeGauss_eq_of_isAdaptedHermitianFrameOn hxT1 hFT hz
    rw [spinAdaptedFrame_def, Matrix.mul_one, det_spinRepB, Complex.ofReal_re] at hG_mat
    let r : ℝ := Real.sqrt (Complex.normSq (α z))
    have hns_pos : 0 < Complex.normSq (α z) := Complex.normSq_pos.mpr (hα_ne z hz)
    have hr_sq : r * r = Complex.normSq (α z) := Real.mul_self_sqrt hns_pos.le
    have hstar_r : star ((Real.sqrt (Complex.normSq (α z)) : ℂ)⁻¹) =
        (Real.sqrt (Complex.normSq (α z)) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hG_eq : toHermMat (lightlikeGaussOfImmersion x z) =
        toHermMat (spinorGauss (β z / α z)) := by
      rw [hG_mat, toHermMat_spinorGauss]
      simp only [Matrix.conjTranspose_smul, hstar_r, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      change ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) • (B z * matPTilde * (B z)ᴴ) = _
      rw [← mul_inv, ← Complex.ofReal_mul, hr_sq]
      have hB_mid : B z * matPTilde * (B z)ᴴ = Matrix.of
          ![![-(Complex.normSq (β z) : ℂ), -(α z * star (β z))],
            ![-(star (α z) * β z), -(Complex.normSq (α z) : ℂ)]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
            Complex.normSq_eq_conj_mul_self]; ring
      rw [hB_mid]
      have hnsC : (Complex.normSq (α z) : ℂ) = α z * star (α z) := by
        rw [Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
      have hns_ne : (Complex.normSq (α z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hns_pos.ne'
      have hs_ne : star (α z) ≠ 0 := star_ne_zero.mpr (hα_ne z hz)
      have hsmul_mat : ∀ (k a b c d : ℂ),
          k • Matrix.of ![![a, b], ![c, d]] = Matrix.of ![![k * a, k * b], ![k * c, k * d]] := by
        intro k a b c d; ext i j; fin_cases i <;> fin_cases j <;> simp
      have hvec_eq : ∀ a b c d a' b' c' d' : ℂ,
          a = a' → b = b' → c = c' → d = d' →
          Matrix.of ![![a, b], ![c, d]] = Matrix.of ![![a', b'], ![c', d']] := by
        rintro a b c d a' b' c' d' rfl rfl rfl rfl; rfl
      rw [hsmul_mat]
      apply hvec_eq
      · rw [Complex.normSq_div, Complex.ofReal_div]
        field_simp [hns_ne]
      · rw [star_div₀, hnsC]
        field_simp [hα_ne z hz, hs_ne]
      · rw [hnsC]
        field_simp [hα_ne z hz, hs_ne]
      · field_simp [hns_ne]
    exact toHermMat_injective hG_eq
  exact ⟨α, β, hα_hol, hα_ne, hβ_cd, hcompat, hxZ_eq, hint, hmet, hH_eq, hQ_eq, hg_eq⟩

/-- **Prescribed mean curvature remark**: if `α, β` solve the mean
curvature equation `H = β_{z̄} / (\bar{α} |α|²)` for real-valued `H`, then `α β_{z̄} ∈ ℝ` and the
spinor compatibility condition `α β_{z̄} - \bar{α} \bar{β}_z = 0` holds automatically. -/
theorem kenmotsu_prescribed_meanCurv_compat {α β : ℂ → ℂ} {H : ℝ} {z : ℂ}
    (hβ : DifferentiableAt ℝ β z) (hα_ne : α z ≠ 0)
    (hHeq : (H : ℂ) = wDzBar β z / (star (α z) * (Complex.normSq (α z) : ℂ))) :
    α z * wDzBar β z - star (α z) * wDz (fun w ↦ star (β w)) z = 0 := by
  have hns_ne : (Complex.normSq (α z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hα_ne).ne'
  have hs_ne : star (α z) ≠ 0 := star_ne_zero.mpr hα_ne
  have hprod : α z * wDzBar β z = ((H * Complex.normSq (α z) ^ 2 : ℝ) : ℂ) := by
    have hns : (Complex.normSq (α z) : ℂ) = α z * star (α z) := by
      rw [Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
    have hw : wDzBar β z = (H : ℂ) * (star (α z) * (Complex.normSq (α z) : ℂ)) :=
      (div_eq_iff (mul_ne_zero hs_ne hns_ne)).mp hHeq.symm
    rw [hw]
    push_cast
    linear_combination (H : ℂ) * (Complex.normSq (α z) : ℂ) * hns.symm
  have him : (α z * wDzBar β z).im = 0 := by rw [hprod, Complex.ofReal_im]
  exact (spinCompatCond_im_iff hβ).mp him

end SpinorRepresentationThm

/-! ### 4. Direct Verification and Converse of the Spinor Representation -/

section DirectVerification

/-- **Direct verification / robustness check of the spinor representation**:
any `C²` map `x : U → I³` on an open set `U ⊆ ℂ` whose Wirtinger derivative satisfies
`x_z = (1/2)(α β, α², -i α², α β)` with `α` holomorphic nonvanishing and `β ∈ C¹` (no separate
compatibility hypothesis is needed because `x : U → I³` is real-valued) directly satisfies
`⟨x_z, x_z⟩ = 0`, `2 ⟨x_z, x_{z̄}⟩ = |α|⁴`, oriented conformality with `e^{2σ} = |α|⁴`, lightlike
Gauss map `spinorGauss (β / α)`, `x_{z z̄} = (1/2)(α β_{z̄}, 0, 0, α β_{z̄})`,
`H = β_{z̄} / (\bar{α} |α|²)`, and `Q = (1/2)(α β_z - β α_z)`. -/
theorem spinor_representation_of_xZ_eq {x : ℂ → Fin 4 → ℝ} {α β : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hx_cd : ContDiffOn ℝ 2 x U)
    (hxI : ∀ z ∈ U, x z ∈ isotropicSpaceSubmodule)
    (hα_hol : DifferentiableOn ℂ α U) (hα_ne : ∀ z ∈ U, α z ≠ 0)
    (hβ_cd : ContDiffOn ℝ 1 β U)
    (hxZ : ∀ z ∈ U, xZ x z = (2 : ℂ)⁻¹ • spinorIntegrand α β z) :
    let σ : ℂ → ℝ := fun w ↦ Real.log (Complex.normSq (α w))
    IsOrientedConformalImmersionOn x σ U ∧
      (∀ z ∈ U, complexMinkowskiInner (xZ x z) (xZ x z) = 0) ∧
      (∀ z ∈ U, 2 * complexMinkowskiInner (xZ x z) (xZBar x z) =
        (Complex.normSq (α z) ^ 2 : ℝ)) ∧
      (∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (β z / α z)) ∧
      (∀ z ∈ U, xZZBar x z =
        (2 : ℂ)⁻¹ • ![α z * wDzBar β z, 0, 0, α z * wDzBar β z]) ∧
      (∀ z ∈ U,
        (meanCurv x σ z : ℂ) = wDzBar β z / (star (α z) * (Complex.normSq (α z) : ℂ))) ∧
      (∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * (α z * wDz β z - β z * wDz α z)) := by
  intro σ
  have hα_cd : ContDiffOn ℝ 1 α U :=
    ((hα_hol.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ
  have hσ_cd : ContDiffOn ℝ 1 σ U := by
    have hns_cd : ContDiffOn ℝ 1 (fun w ↦ Complex.normSq (α w)) U := by
      have hre := Complex.reCLM.contDiff.comp_contDiffOn hα_cd
      have him := Complex.imCLM.contDiff.comp_contDiffOn hα_cd
      exact ((hre.mul hre).add (him.mul him)).congr fun w _ ↦ by
        simp [Complex.normSq_apply]
    exact hns_cd.log fun w hw ↦ (Complex.normSq_pos.mpr (hα_ne w hw)).ne'
  have hfderiv : ∀ z ∈ U,
      fderiv ℝ x z 1 0 = (α z * β z).re ∧
      fderiv ℝ x z Complex.I 0 = -(α z * β z).im ∧
      fderiv ℝ x z 1 1 = (α z ^ 2).re ∧
      fderiv ℝ x z Complex.I 1 = -(α z ^ 2).im ∧
      fderiv ℝ x z 1 2 = (α z ^ 2).im ∧
      fderiv ℝ x z Complex.I 2 = (α z ^ 2).re := by
    intro z hz
    have hxd : DifferentiableAt ℝ x z :=
      (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hxZ' := hxZ z hz
    have h0 := congrArg (· 0) hxZ'
    have h1 := congrArg (· 1) hxZ'
    have h2 := congrArg (· 2) hxZ'
    simp only [Pi.smul_apply, smul_eq_mul, spinorIntegrand_zero, spinorIntegrand_one,
      spinorIntegrand_two] at h0 h1 h2
    have hm0 := congrArg (2 * ·) h0
    have hm1 := congrArg (2 * ·) h1
    have hm2 := congrArg (2 * ·) h2
    rw [xZ_apply x hxd 0, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      one_mul] at hm0
    rw [xZ_apply x hxd 1, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      one_mul] at hm1
    rw [xZ_apply x hxd 2, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      one_mul] at hm2
    have hre_I : ∀ a b : ℝ, ((a : ℂ) - I * (b : ℂ)).re = a := fun a b ↦ by simp
    have him_I : ∀ a b : ℝ, ((a : ℂ) - I * (b : ℂ)).im = -b := fun a b ↦ by simp
    have h0re := congrArg Complex.re hm0
    have h0im := congrArg Complex.im hm0
    have h1re := congrArg Complex.re hm1
    have h1im := congrArg Complex.im hm1
    have h2re := congrArg Complex.re hm2
    have h2im := congrArg Complex.im hm2
    rw [hre_I] at h0re h1re h2re
    rw [him_I] at h0im h1im h2im
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re] at h2re
    rw [neg_mul, Complex.neg_im, Complex.I_mul_im] at h2im
    exact ⟨h0re, by linarith, h1re, by linarith, by linarith, by linarith⟩
  have hconf : IsConformalSpacelikeImmersionOn x σ U := by
    refine (isConformalSpacelikeImmersionOn_def _ _ _).mpr ⟨hU, hx_cd, hσ_cd, hxI, fun z hz ↦ ?_⟩
    obtain ⟨_, _, hu1, hv1, hu2, hv2⟩ := hfderiv z hz
    have hxd : DifferentiableAt ℝ x z :=
      (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have h03_1 : fderiv ℝ x z 1 0 = fderiv ℝ x z 1 3 := by
      have h0 : (fun q ↦ x q 0 - x q 3) =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun q hq ↦
          sub_eq_zero.mpr ((mem_isotropicSpaceSubmodule_iff_coord (x q)).mp (hxI q hq))
      have hd0 := ((hasFDerivAt_pi'.mp hxd.hasFDerivAt 0).sub
        (hasFDerivAt_pi'.mp hxd.hasFDerivAt 3)).unique
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq h0)
      have hX := congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ 1) hd0
      simp only [sub_apply, zero_apply] at hX
      exact sub_eq_zero.mp hX
    have h03_I : fderiv ℝ x z Complex.I 0 = fderiv ℝ x z Complex.I 3 := by
      have h0 : (fun q ↦ x q 0 - x q 3) =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun q hq ↦
          sub_eq_zero.mpr ((mem_isotropicSpaceSubmodule_iff_coord (x q)).mp (hxI q hq))
      have hd0 := ((hasFDerivAt_pi'.mp hxd.hasFDerivAt 0).sub
        (hasFDerivAt_pi'.mp hxd.hasFDerivAt 3)).unique
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq h0)
      have hX := congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ Complex.I) hd0
      simp only [sub_apply, zero_apply] at hX
      exact sub_eq_zero.mp hX
    have hexp : Real.exp (2 * σ z) = Complex.normSq (α z) ^ 2 := by
      dsimp [σ]
      rw [two_mul, Real.exp_add, Real.exp_log (Complex.normSq_pos.mpr (hα_ne z hz)), sq]
    have hns2 : Complex.normSq (α z ^ 2) = Complex.normSq (α z) ^ 2 := by
      rw [sq, Complex.normSq_mul, sq]
    rw [Complex.normSq_apply] at hns2
    refine ⟨?_, ?_, ?_⟩
    · rw [minkowskiInner_apply, ← h03_1, hu1, hu2, hexp, ← hns2]; ring
    · rw [minkowskiInner_apply, ← h03_I, hv1, hv2, hexp, ← hns2]; ring
    · rw [minkowskiInner_apply, ← h03_1, ← h03_I, hu1, hv1, hu2, hv2]; ring
  have hor : IsOrientedConformalImmersionOn x σ U := by
    refine (isOrientedConformalImmersionOn_def _ _ _).mpr ⟨hconf, fun z hz ↦ ?_⟩
    obtain ⟨_, _, hu1, hv1, hu2, hv2⟩ := hfderiv z hz
    rw [hu1, hv1, hu2, hv2]
    have hpos : 0 < Complex.normSq (α z ^ 2) :=
      Complex.normSq_pos.mpr (pow_ne_zero 2 (hα_ne z hz))
    rw [Complex.normSq_apply] at hpos
    linarith
  have hnull_xz : ∀ z ∈ U, complexMinkowskiInner (xZ x z) (xZ x z) = 0 := fun z hz ↦ by
    rw [hxZ z hz, complexMinkowskiInner_def]
    simp only [Pi.smul_apply, smul_eq_mul, spinorIntegrand_zero, spinorIntegrand_one,
      spinorIntegrand_two, spinorIntegrand_three]
    linear_combination ((2 : ℂ)⁻¹ ^ 2 * α z ^ 4) * I_sq
  have hmet_xz : ∀ z ∈ U,
      2 * complexMinkowskiInner (xZ x z) (xZBar x z) = (Complex.normSq (α z) ^ 2 : ℝ) := by
    intro z hz
    have hxzb : ∀ i : Fin 4, xZBar x z i = star (xZ x z i) := fun i ↦ xZBar_eq_star_xZ x z i
    rw [complexMinkowskiInner_def, hxzb 0, hxzb 1, hxzb 2, hxzb 3, hxZ z hz]
    simp only [Pi.smul_apply, smul_eq_mul, spinorIntegrand_zero, spinorIntegrand_one,
      spinorIntegrand_two, spinorIntegrand_three, star_mul, Complex.star_def,
      map_inv₀, map_ofNat, map_neg, Complex.conj_I, neg_neg]
    have hstar4 :
        α z ^ 2 * (starRingEnd ℂ) (α z ^ 2) = ((Complex.normSq (α z) ^ 2 : ℝ) : ℂ) := by
      have h1 : (starRingEnd ℂ) (α z ^ 2) = (starRingEnd ℂ) (α z) ^ 2 := by rw [map_pow]
      rw [h1, ← mul_pow, mul_comm (α z), ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_pow]
    linear_combination hstar4 - (2 : ℂ)⁻¹ * (α z ^ 2 * (starRingEnd ℂ) (α z ^ 2)) * I_sq
  have hg_eq : ∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (β z / α z) := fun z hz ↦ by
    apply (eq_lightlikeGaussOfImmersion (isSpacelikeImmersionI_of_isConformal hconf) hz
      (isNormalizedIsoPlaneDir_spinorGauss (β z / α z)) _).symm
    have hxz_orth : complexMinkowskiInner (xZ x z)
        (fun i ↦ (spinorGauss (β z / α z) i : ℂ)) = 0 := by
      rw [hxZ z hz, complexMinkowskiInner_def]
      set h := β z / α z
      have hreim : (h.re : ℂ) + I * (h.im : ℂ) = h := by
        rw [mul_comm I]; exact Complex.re_add_im h
      have hmul : α z * β z = α z ^ 2 * h := by dsimp [h]; field_simp [hα_ne z hz]
      have hab : α z * β z = α z ^ 2 * ((h.re : ℂ) + I * (h.im : ℂ)) := by rw [hmul, hreim]
      simp only [Pi.smul_apply, smul_eq_mul, spinorIntegrand_zero, spinorIntegrand_one,
        spinorIntegrand_two, spinorIntegrand_three]
      have hg0 : spinorGauss h 0 = -(1 + Complex.normSq h) / 2 := rfl
      have hg1 : spinorGauss h 1 = -h.re := rfl
      have hg2 : spinorGauss h 2 = h.im := rfl
      have hg3 : spinorGauss h 3 = (1 - Complex.normSq h) / 2 := rfl
      rw [hg0, hg1, hg2, hg3, hab]
      push_cast
      ring
    have hxzb_orth : complexMinkowskiInner (xZBar x z)
        (fun i ↦ (spinorGauss (β z / α z) i : ℂ)) = 0 := by
      have hs := congrArg star hxz_orth
      rw [← complexMinkowskiInner_conj, star_zero] at hs
      have h1 : (fun i ↦ star (xZ x z i)) = xZBar x z :=
        funext fun i ↦ (xZBar_eq_star_xZ x z i).symm
      have h2 : (fun i : Fin 4 ↦ star (spinorGauss (β z / α z) i : ℂ)) =
          fun i ↦ (spinorGauss (β z / α z) i : ℂ) := by ext i; simp
      rwa [h1, h2] at hs
    have hxd : DifferentiableAt ℝ x z :=
      (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have h1_orth : minkowskiInner (fderiv ℝ x z 1) (spinorGauss (β z / α z)) = 0 := by
      apply Complex.ofReal_injective
      rw [← complexMinkowskiInner_ofReal, Complex.ofReal_zero]
      have hsum : (fun i ↦ (fderiv ℝ x z 1 i : ℂ)) = xZ x z + xZBar x z :=
        funext fun i ↦ fderiv_one_eq_xZ_add_xZBar x hxd i
      rw [hsum, complexMinkowskiInner_add_left, hxz_orth, hxzb_orth, add_zero]
    have hI_orth : minkowskiInner (fderiv ℝ x z Complex.I) (spinorGauss (β z / α z)) = 0 := by
      apply Complex.ofReal_injective
      rw [← complexMinkowskiInner_ofReal, Complex.ofReal_zero]
      have hdiff : (fun i ↦ (fderiv ℝ x z Complex.I i : ℂ)) = I • (xZ x z - xZBar x z) :=
        funext fun i ↦ fderiv_I_eq_I_mul_xZ_sub_xZBar x hxd i
      rw [hdiff, complexMinkowskiInner_smul_left,
        show xZ x z - xZBar x z = xZ x z + (-1 : ℂ) • xZBar x z from by ext i; simp; ring,
        complexMinkowskiInner_add_left, complexMinkowskiInner_smul_left, hxz_orth, hxzb_orth,
        mul_zero, add_zero, mul_zero]
    intro X
    have hX : X = X.re • (1 : ℂ) + X.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hX, map_add, map_smul, map_smul, minkowskiInner_def, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, ← minkowskiInner_def, ← minkowskiInner_def,
      h1_orth, hI_orth]
    ring
  have hxzzb_eq : ∀ z ∈ U,
      xZZBar x z = (2 : ℂ)⁻¹ • ![α z * wDzBar β z, 0, 0, α z * wDzBar β z] := fun z hz ↦ by
    have hev : xZ x =ᶠ[nhds z] fun w ↦ (2 : ℂ)⁻¹ • spinorIntegrand α β w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hxZ
    have hα_d : DifferentiableAt ℝ α z :=
      (hα_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hβ_d : DifferentiableAt ℝ β z :=
      (hβ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hα_dzb : wDzBar α z = 0 := by
      rw [wDzBar_def]
      exact (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hα_d).mp
        ((hα_hol z hz).differentiableAt (hU.mem_nhds hz))
    have hS_d : DifferentiableAt ℝ (spinorIntegrand α β) z := by
      refine differentiableAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> dsimp
      · exact hα_d.mul hβ_d
      · exact hα_d.pow 2
      · exact (hα_d.pow 2).const_mul (-I)
      · exact hα_d.mul hβ_d
    have hS_dzb : wDzBar (spinorIntegrand α β) z =
        ![α z * wDzBar β z, 0, 0, α z * wDzBar β z] := by
      ext i
      rw [wDzBar_pi_apply _ hS_d i]
      fin_cases i
      · change wDzBar (fun w ↦ α w * β w) z = _
        rw [wDzBar_mul hα_d hβ_d, hα_dzb, zero_mul, add_zero]; rfl
      · change wDzBar (fun w ↦ α w ^ 2) z = _
        rw [show (fun w ↦ α w ^ 2) = fun w ↦ α w * α w from by ext w; ring,
          wDzBar_mul hα_d hα_d, hα_dzb, mul_zero, zero_mul, add_zero]; rfl
      · change wDzBar (fun w ↦ -I * α w ^ 2) z = _
        rw [show (fun w ↦ -I * α w ^ 2) = fun w ↦ (-I) • (α w * α w) from by ext w; simp [sq],
          wDzBar_const_smul, wDzBar_mul hα_d hα_d, hα_dzb, mul_zero, zero_mul, add_zero, smul_zero]
        rfl
      · change wDzBar (fun w ↦ α w * β w) z = _
        rw [wDzBar_mul hα_d hβ_d, hα_dzb, zero_mul, add_zero]; rfl
    rw [xZZBar_def, wDzBar_def, Filter.EventuallyEq.conjWirtingerDeriv_eq hev, ← wDzBar_def,
      wDzBar_const_smul, hS_dzb]
  have hH_eq : ∀ z ∈ U,
      (meanCurv x σ z : ℂ) = wDzBar β z / (star (α z) * (Complex.normSq (α z) : ℂ)) := by
    intro z hz
    rw [ofReal_meanCurv_eq_complexMinkowskiInner hconf hz, hxzzb_eq z hz, hg_eq z hz,
      complexMinkowskiInner_def]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, add_zero]
    have hg03 : (spinorGauss (β z / α z) 3 : ℂ) - (spinorGauss (β z / α z) 0 : ℂ) = 1 := by
      simp [spinorGauss_def]; ring
    have hexp : Complex.exp (-2 * (σ z : ℂ)) = (Complex.normSq (α z) ^ 2 : ℂ)⁻¹ := by
      dsimp [σ]
      have hpos : 0 < Complex.normSq (α z) := Complex.normSq_pos.mpr (hα_ne z hz)
      rw [show (-2 * (Real.log (Complex.normSq (α z)) : ℂ)) =
          ((-2 * Real.log (Complex.normSq (α z)) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, show (-2 * Real.log (Complex.normSq (α z))) =
          -(2 * Real.log (Complex.normSq (α z))) by ring, Real.exp_neg, two_mul, Real.exp_add,
        Real.exp_log hpos, ← sq, Complex.ofReal_inv, Complex.ofReal_pow]
    have hinner : -(2⁻¹ * (α z * wDzBar β z)) * (spinorGauss (β z / α z) 0 : ℂ) +
        2⁻¹ * (α z * wDzBar β z) * (spinorGauss (β z / α z) 3 : ℂ) =
        2⁻¹ * (α z * wDzBar β z) := by
      linear_combination (2 : ℂ)⁻¹ * (α z * wDzBar β z) * hg03
    rw [hinner, hexp]
    have hns_eq : (Complex.normSq (α z) : ℂ) = α z * star (α z) := by
      rw [Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
    have hs_ne : star (α z) ≠ 0 := star_ne_zero.mpr (hα_ne z hz)
    rw [sq, hns_eq]
    field_simp [hα_ne z hz, hs_ne]
  have hQ_eq : ∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * (α z * wDz β z - β z * wDz α z) := by
    intro z hz
    have hev : xZ x =ᶠ[nhds z] fun w ↦ (2 : ℂ)⁻¹ • spinorIntegrand α β w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hxZ
    have hα_d : DifferentiableAt ℝ α z :=
      (hα_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hβ_d : DifferentiableAt ℝ β z :=
      (hβ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hS_d : DifferentiableAt ℝ (spinorIntegrand α β) z := by
      refine differentiableAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> dsimp
      · exact hα_d.mul hβ_d
      · exact hα_d.pow 2
      · exact (hα_d.pow 2).const_mul (-I)
      · exact hα_d.mul hβ_d
    have hS_dz : wDz (spinorIntegrand α β) z =
        ![α z * wDz β z + wDz α z * β z, 2 * α z * wDz α z,
          -2 * I * α z * wDz α z, α z * wDz β z + wDz α z * β z] := by
      ext i
      rw [wDz_pi_apply _ hS_d i]
      fin_cases i
      · change wDz (fun w ↦ α w * β w) z = _
        rw [wDz_mul hα_d hβ_d]; rfl
      · change wDz (fun w ↦ α w ^ 2) z = _
        rw [show (fun w ↦ α w ^ 2) = fun w ↦ α w * α w from by ext w; ring,
          wDz_mul hα_d hα_d]; simp; ring
      · change wDz (fun w ↦ -I * α w ^ 2) z = _
        rw [show (fun w ↦ -I * α w ^ 2) = fun w ↦ (-I) • (α w * α w) from by ext w; simp [sq],
          wDz_const_smul (-I) (fun w ↦ α w * α w) (hα_d.mul hα_d), wDz_mul hα_d hα_d,
          smul_eq_mul]; simp; ring
      · change wDz (fun w ↦ α w * β w) z = _
        rw [wDz_mul hα_d hβ_d]; rfl
    rw [hopfCoeff_eq_complexMinkowskiInner hconf hz, xZZ_def, wDz_def,
      Filter.EventuallyEq.wirtingerDeriv_eq hev, ← wDz_def,
      wDz_const_smul (2 : ℂ)⁻¹ _ hS_d, hS_dz, hg_eq z hz, complexMinkowskiInner_def]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, spinorGauss_def]
    set h := β z / α z
    have hreim : (h.re : ℂ) + I * (h.im : ℂ) = h := by
      rw [mul_comm I]; exact Complex.re_add_im h
    have hmul : α z * h = β z := by dsimp [h]; exact mul_div_cancel₀ _ (hα_ne z hz)
    have hbmul : β z = α z * ((h.re : ℂ) + I * (h.im : ℂ)) := by rw [← hmul, hreim]
    push_cast
    rw [hbmul]
    ring
  exact ⟨hor, hnull_xz, hmet_xz, hg_eq, hxzzb_eq, hH_eq, hQ_eq⟩

/-- **Converse of the spinor representation**: integrating `(α β, α², -i α², α β)` on a
star-convex open set `U` from `x₀ ∈ I³` defines a `C²` oriented conformal immersion with
metric `|α|⁴ dz dz̄`, mean curvature `β_{z̄} / (\bar{α} |α|²)`, Hopf differential
`(1/2)(α β_z - β α_z)`, and lightlike Gauss map `spinorGauss (β / α)`. -/
theorem spinor_representation_converse {α β : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} {x₀ : Fin 4 → ℝ}
    (hU : IsOpen U) (hs : StarConvex ℝ z₀ U) (hx₀ : x₀ ∈ isotropicSpaceSubmodule)
    (hα_hol : DifferentiableOn ℂ α U) (hα_ne : ∀ z ∈ U, α z ≠ 0)
    (hβ_cd : ContDiffOn ℝ 1 β U)
    (hcompat : ∀ z ∈ U, α z * wDzBar β z - star (α z) * wDz (fun w ↦ star (β w)) z = 0) :
    let x : ℂ → Fin 4 → ℝ := fun z i ↦ x₀ i + reLineIntegral z₀ (spinorIntegrand α β) z i
    let σ : ℂ → ℝ := fun w ↦ Real.log (Complex.normSq (α w))
    ContDiffOn ℝ 2 x U ∧ (∀ z ∈ U, x z ∈ isotropicSpaceSubmodule) ∧
      IsOrientedConformalImmersionOn x σ U ∧
      (∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (β z / α z)) ∧
      (∀ z ∈ U,
        (meanCurv x σ z : ℂ) = wDzBar β z / (star (α z) * (Complex.normSq (α z) : ℂ))) ∧
      (∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * (α z * wDz β z - β z * wDz α z)) := by
  intro x σ
  have hα_cd : ContDiffOn ℝ 1 α U :=
    ((hα_hol.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ
  have hF_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w ↦ spinorIntegrand α β w i) U := fun i ↦ by
    fin_cases i <;> dsimp
    · exact hα_cd.mul hβ_cd
    · exact hα_cd.pow 2
    · exact contDiffOn_const.mul (hα_cd.pow 2)
    · exact hα_cd.mul hβ_cd
  have hF_im : ∀ z ∈ U, ∀ i : Fin 4,
      (wDzBar (fun w ↦ spinorIntegrand α β w i) z).im = 0 := fun z hz i ↦ by
    have hα_d : DifferentiableAt ℝ α z :=
      (hα_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hβ_d : DifferentiableAt ℝ β z :=
      (hβ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hα_dzb : wDzBar α z = 0 := by
      rw [wDzBar_def]
      exact (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hα_d).mp
        ((hα_hol z hz).differentiableAt (hU.mem_nhds hz))
    fin_cases i
    · change (wDzBar (fun w ↦ α w * β w) z).im = 0
      rw [wDzBar_mul hα_d hβ_d, hα_dzb, zero_mul, add_zero]
      exact (spinCompatCond_im_iff hβ_d).mpr (hcompat z hz)
    · change (wDzBar (fun w ↦ α w ^ 2) z).im = 0
      rw [show (fun w ↦ α w ^ 2) = fun w ↦ α w * α w from by ext w; ring,
        wDzBar_mul hα_d hα_d, hα_dzb, mul_zero, zero_mul, add_zero, Complex.zero_im]
    · change (wDzBar (fun w ↦ -I * α w ^ 2) z).im = 0
      rw [show (fun w ↦ -I * α w ^ 2) = fun w ↦ (-I) • (α w * α w) from by ext w; simp [sq],
        wDzBar_const_smul, wDzBar_mul hα_d hα_d, hα_dzb, mul_zero, zero_mul, add_zero, smul_zero,
        Complex.zero_im]
    · change (wDzBar (fun w ↦ α w * β w) z).im = 0
      rw [wDzBar_mul hα_d hβ_d, hα_dzb, zero_mul, add_zero]
      exact (spinCompatCond_im_iff hβ_d).mpr (hcompat z hz)
  have hF03 : ∀ z ∈ U, spinorIntegrand α β z 0 = spinorIntegrand α β z 3 := fun _ _ ↦ rfl
  obtain ⟨hx_cd, hxI, hxZ⟩ := reLineIntegral_contDiffOn_and_xZ hU hs hx₀ hF_cd hF_im hF03
  obtain ⟨hor, _, _, hg_eq, _, hH_eq, hQ_eq⟩ :=
    spinor_representation_of_xZ_eq hU hx_cd hxI hα_hol hα_ne hβ_cd hxZ
  exact ⟨hx_cd, hxI, hor, hg_eq, hH_eq, hQ_eq⟩

end DirectVerification

end

end

end Papers.arxiv_2303_13677
