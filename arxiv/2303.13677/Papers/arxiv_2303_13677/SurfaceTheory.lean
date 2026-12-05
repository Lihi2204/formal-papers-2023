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

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.WirtingerCalculus
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Basic Surface Theory of Spacelike Surfaces in Isotropic 3-Space

This module formalizes the first half of Section 3.1 of
`spinorI3.tex` (`arXiv:2303.13677`): conformal spacelike immersions,
orientation via `∂_{z̄}(x₁ + i x₂) = 0`, regularity of the reconstructed lightlike Gauss map,
complexified Wirtinger derivatives `x_z`, `x_{z̄}`, `x_{zz}`, `x_{z z̄}`, first and second
fundamental forms (`L`, `M`, `N`, `S`, `H`, `Q`, `K`), and the Wirtinger expressions for `H` and
`Q`.
-/

namespace Papers.arxiv_2303_13677

public section

open Complex Matrix PseudoEuclidean TauCeti

/-! ### 1. Conformal Spacelike Immersions and Oriented Conformal Structure -/

section ConformalImmersion

/-- A `C^2` conformal spacelike immersion `x : U → I^3` on an open set `U ⊆ ℂ` with conformal
factor `e^{2σ}` (`σ ∈ C^1`): `⟨x_u, x_u⟩ = ⟨x_v, x_v⟩ = e^{2σ}` and `⟨x_u, x_v⟩ = 0`. -/
def IsConformalSpacelikeImmersionOn (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 x U ∧ ContDiffOn ℝ 1 σ U ∧
    (∀ z ∈ U, x z ∈ isotropicSpaceSubmodule) ∧
    ∀ z ∈ U,
      minkowskiInner (fderiv ℝ x z 1) (fderiv ℝ x z 1) = Real.exp (2 * σ z) ∧
      minkowskiInner (fderiv ℝ x z Complex.I) (fderiv ℝ x z Complex.I) = Real.exp (2 * σ z) ∧
      minkowskiInner (fderiv ℝ x z 1) (fderiv ℝ x z Complex.I) = 0

lemma isConformalSpacelikeImmersionOn_def (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (U : Set ℂ) :
    IsConformalSpacelikeImmersionOn x σ U ↔
      IsOpen U ∧ ContDiffOn ℝ 2 x U ∧ ContDiffOn ℝ 1 σ U ∧
        (∀ z ∈ U, x z ∈ isotropicSpaceSubmodule) ∧
        ∀ z ∈ U,
          minkowskiInner (fderiv ℝ x z 1) (fderiv ℝ x z 1) = Real.exp (2 * σ z) ∧
          minkowskiInner (fderiv ℝ x z Complex.I) (fderiv ℝ x z Complex.I) = Real.exp (2 * σ z) ∧
          minkowskiInner (fderiv ℝ x z 1) (fderiv ℝ x z Complex.I) = 0 := by rfl

/-- Oriented conformal spacelike immersion `x : U → I^3`
(`x_{u,1} x_{v,2} - x_{v,1} x_{u,2} > 0`). -/
def IsOrientedConformalImmersionOn (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (U : Set ℂ) : Prop :=
  IsConformalSpacelikeImmersionOn x σ U ∧
    ∀ z ∈ U,
      0 < fderiv ℝ x z 1 1 * fderiv ℝ x z Complex.I 2 -
        fderiv ℝ x z Complex.I 1 * fderiv ℝ x z 1 2

lemma isOrientedConformalImmersionOn_def (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (U : Set ℂ) :
    IsOrientedConformalImmersionOn x σ U ↔
      IsConformalSpacelikeImmersionOn x σ U ∧
        ∀ z ∈ U,
          0 < fderiv ℝ x z 1 1 * fderiv ℝ x z Complex.I 2 -
            fderiv ℝ x z Complex.I 1 * fderiv ℝ x z 1 2 := by rfl

lemma fderiv_mem_isotropicSpace_of_isConformal {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) (X : ℂ) :
    fderiv ℝ x z X ∈ isotropicSpaceSubmodule := by
  have hdf := (hx.2.1.differentiableOn (by norm_num)).differentiableAt (hx.1.mem_nhds hz)
  have h0 : (fun q ↦ x q 0 - x q 3) =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hx.1.mem_nhds hz) fun q hq ↦
      sub_eq_zero.mpr ((mem_isotropicSpaceSubmodule_iff_coord (x q)).mp (hx.2.2.2.1 q hq))
  have hd0 := ((hasFDerivAt_pi'.mp hdf.hasFDerivAt 0).sub
    (hasFDerivAt_pi'.mp hdf.hasFDerivAt 3)).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq h0)
  rw [mem_isotropicSpaceSubmodule_iff_coord]
  have hX := congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ X) hd0
  simp only [sub_apply, zero_apply] at hX
  exact sub_eq_zero.mp hX

/-- Coordinate area-squared identity `(x_{u,1} x_{v,2} - x_{v,1} x_{u,2})^2 = e^{4σ}` for a
conformal spacelike immersion. -/
theorem det_sq_eq_exp_four_of_isConformal {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    (fderiv ℝ x z 1 1 * fderiv ℝ x z Complex.I 2 -
        fderiv ℝ x z Complex.I 1 * fderiv ℝ x z 1 2) ^ 2 =
      Real.exp (2 * σ z) ^ 2 := by
  have huI := fderiv_mem_isotropicSpace_of_isConformal hx hz 1
  have hvI := fderiv_mem_isotropicSpace_of_isConformal hx hz Complex.I
  obtain ⟨huu, hvv, huv⟩ := hx.2.2.2.2 z hz
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace huI huI, isotropicMetric_def] at huu
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace hvI hvI, isotropicMetric_def] at hvv
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace huI hvI, isotropicMetric_def] at huv
  set a := fderiv ℝ x z 1 1
  set b := fderiv ℝ x z 1 2
  set c := fderiv ℝ x z Complex.I 1
  set d := fderiv ℝ x z Complex.I 2
  calc (a * d - c * b) ^ 2
      = (a * a + b * b) * (c * c + d * d) - (a * c + b * d) ^ 2 := by ring
    _ = Real.exp (2 * σ z) ^ 2 := by rw [huu, hvv, huv]; ring

/-- Every conformal spacelike immersion is a spacelike immersion in the sense of Laguerre
geometry. -/
theorem isSpacelikeImmersionI_of_isConformal {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) : IsSpacelikeImmersionI x U := by
  rw [isSpacelikeImmersionI_iff_det_ne_zero]
  refine ⟨hx.1, hx.2.1.differentiableOn (by norm_num), hx.2.2.2.1, fun z hz hdet ↦ ?_⟩
  have hsq := det_sq_eq_exp_four_of_isConformal hx hz
  rw [hdet, zero_pow two_ne_zero] at hsq
  exact (pow_ne_zero 2 (Real.exp_pos (2 * σ z)).ne') hsq.symm

/-- For an oriented conformal immersion, `x_{u,1} x_{v,2} - x_{v,1} x_{u,2} = e^{2σ}`. -/
theorem det_eq_exp_two_of_isOrientedConformal {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    fderiv ℝ x z 1 1 * fderiv ℝ x z Complex.I 2 -
        fderiv ℝ x z Complex.I 1 * fderiv ℝ x z 1 2 =
      Real.exp (2 * σ z) := by
  have hsq := det_sq_eq_exp_four_of_isConformal hx.1 hz
  have hpos := hx.2 z hz
  have hexp : 0 < Real.exp (2 * σ z) := Real.exp_pos _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · linarith

/-- Under conformality, positive `(x_1, x_2)` orientation is equivalent to
`∂_{z̄}(x_1 + i x_2) = 0`. -/
theorem isOrientedConformalImmersionOn_iff_conjWirtingerDeriv_eq_zero
    {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) :
    IsOrientedConformalImmersionOn x σ U ↔
      ∀ z ∈ U, conjWirtingerDeriv (fun w ↦ (x w 1 : ℂ) + I * (x w 2 : ℂ)) z 1 = 0 := by
  have hcoord : ∀ {z : ℂ}, z ∈ U →
      conjWirtingerDeriv (fun w ↦ (x w 1 : ℂ) + I * (x w 2 : ℂ)) z 1 =
        (2 : ℂ)⁻¹ * (((fderiv ℝ x z 1 1 : ℂ) + I * (fderiv ℝ x z 1 2 : ℂ)) +
          I * ((fderiv ℝ x z Complex.I 1 : ℂ) + I * (fderiv ℝ x z Complex.I 2 : ℂ))) := by
    intro z hz
    have hdf := (hx.2.1.differentiableOn (by norm_num)).differentiableAt (hx.1.mem_nhds hz)
    have h1 : fderiv ℝ (fun w ↦ (x w 1 : ℂ)) z =
        Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ x w 1) z) :=
      (Complex.ofRealCLM.hasFDerivAt.comp z (differentiableAt_pi.mp hdf 1).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun w ↦ I * (x w 2 : ℂ)) z =
        (I • Complex.ofRealCLM).comp (fderiv ℝ (fun w ↦ x w 2) z) :=
      ((I • Complex.ofRealCLM).hasFDerivAt.comp z
        (differentiableAt_pi.mp hdf 2).hasFDerivAt).fderiv
    have hsum : fderiv ℝ (fun w ↦ (x w 1 : ℂ) + I * (x w 2 : ℂ)) z =
        fderiv ℝ (fun w ↦ (x w 1 : ℂ)) z + fderiv ℝ (fun w ↦ I * (x w 2 : ℂ)) z :=
      fderiv_add (Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hdf 1))
        ((I • Complex.ofRealCLM).differentiableAt.comp z (differentiableAt_pi.mp hdf 2))
    rw [← wDzBar_def, wDzBar_apply, hsum]
    simp only [add_apply, h1, h2, ContinuousLinearMap.comp_apply,
      smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      fderiv_pi_apply x hdf 1 1, fderiv_pi_apply x hdf 1 2,
      fderiv_pi_apply x hdf Complex.I 1, fderiv_pi_apply x hdf Complex.I 2]
  constructor
  · intro hor z hz
    have hdet := det_eq_exp_two_of_isOrientedConformal hor hz
    have huI := fderiv_mem_isotropicSpace_of_isConformal hx hz 1
    have hvI := fderiv_mem_isotropicSpace_of_isConformal hx hz Complex.I
    obtain ⟨huu, hvv, huv⟩ := hx.2.2.2.2 z hz
    rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace huI huI, isotropicMetric_def] at huu
    rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace hvI hvI, isotropicMetric_def] at hvv
    rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace huI hvI, isotropicMetric_def] at huv
    have hsq1 : (fderiv ℝ x z 1 1 - fderiv ℝ x z Complex.I 2) ^ 2 +
        (fderiv ℝ x z 1 2 + fderiv ℝ x z Complex.I 1) ^ 2 = 0 := by
      linear_combination huu + hvv - 2 * hdet
    have heq1 : fderiv ℝ x z 1 1 = fderiv ℝ x z Complex.I 2 := by
      nlinarith [sq_nonneg (fderiv ℝ x z 1 1 - fderiv ℝ x z Complex.I 2),
        sq_nonneg (fderiv ℝ x z 1 2 + fderiv ℝ x z Complex.I 1)]
    have heq2 : fderiv ℝ x z 1 2 = -fderiv ℝ x z Complex.I 1 := by
      nlinarith [sq_nonneg (fderiv ℝ x z 1 1 - fderiv ℝ x z Complex.I 2),
        sq_nonneg (fderiv ℝ x z 1 2 + fderiv ℝ x z Complex.I 1)]
    rw [hcoord hz, heq1, heq2]; ring_nf; simp [I_sq]
  · intro hcz
    refine ⟨hx, fun z hz ↦ ?_⟩
    have hcz' := hcz z hz
    rw [hcoord hz] at hcz'
    have h2 : ((fderiv ℝ x z 1 1 : ℂ) + I * (fderiv ℝ x z 1 2 : ℂ)) +
        I * ((fderiv ℝ x z Complex.I 1 : ℂ) + I * (fderiv ℝ x z Complex.I 2 : ℂ)) = 0 := by
      have hm := congrArg (2 * ·) hcz'
      simpa [← mul_assoc] using hm
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, sub_zero, add_zero,
      mul_zero, one_mul, zero_re, add_im, mul_im, zero_im] at hre him
    have huI := fderiv_mem_isotropicSpace_of_isConformal hx hz 1
    obtain ⟨huu, _, _⟩ := hx.2.2.2.2 z hz
    rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace huI huI, isotropicMetric_def] at huu
    have heq1 : fderiv ℝ x z Complex.I 2 = fderiv ℝ x z 1 1 := by linarith
    have heq2 : fderiv ℝ x z Complex.I 1 = -fderiv ℝ x z 1 2 := by linarith
    rw [heq1, heq2]
    have hpos : 0 < Real.exp (2 * σ z) := Real.exp_pos _
    linarith

/-- Smoothness (`ContDiffOn ℝ m`) of the reconstructed lightlike Gauss map `g` on `U`
whenever `x` is `ContDiffOn ℝ n x U` (`m + 1 ≤ n`) and conformal. -/
theorem contDiffOn_lightlikeGaussOfImmersion {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    {m n : WithTop ℕ∞} (hx : IsConformalSpacelikeImmersionOn x σ U)
    (hcd : ContDiffOn ℝ n x U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (lightlikeGaussOfImmersion x) U := by
  have hdf : ContDiffOn ℝ m (fderiv ℝ x) U := hcd.fderiv_of_isOpen hx.1 hmn
  have hcomp : ∀ v : ℂ, ∀ k : Fin 4, ContDiffOn ℝ m (fun p ↦ fderiv ℝ x p v k) U := fun v k ↦ by
    have hv : ContDiffOn ℝ m (fun p ↦ fderiv ℝ x p v) U :=
      ((ContinuousLinearMap.apply ℝ (Fin 4 → ℝ) v).contDiff.comp_contDiffOn hdf).congr
        fun _ _ ↦ rfl
    exact contDiffOn_pi.mp hv k
  have hdet_ne : ∀ p ∈ U,
      -(fderiv ℝ x p 1 1 * fderiv ℝ x p Complex.I 2 -
        fderiv ℝ x p Complex.I 1 * fderiv ℝ x p 1 2) ≠ 0 := fun p hp ↦
    neg_ne_zero.mpr (((isSpacelikeImmersionI_iff_det_ne_zero.mp
      (isSpacelikeImmersionI_of_isConformal hx)).2.2.2 p hp))
  have hdet : ContDiffOn ℝ m (fun p ↦ -(fderiv ℝ x p 1 1 * fderiv ℝ x p Complex.I 2 -
      fderiv ℝ x p Complex.I 1 * fderiv ℝ x p 1 2)) U :=
    (((hcomp 1 1).mul (hcomp Complex.I 2)).sub ((hcomp Complex.I 1).mul (hcomp 1 2))).neg
  have hg1 : ContDiffOn ℝ m (fun p ↦ lightlikeGaussOfImmersion x p 1) U := by
    have hc := (((hcomp 1 0).mul (hcomp Complex.I 2)).sub ((hcomp Complex.I 0).mul (hcomp 1 2))).div
      hdet hdet_ne
    refine hc.congr fun p _ ↦ ?_
    simp only [Pi.div_apply, lightlikeGaussOfImmersion_def, normalizedIsoPlaneDirOfSlopes_one]
  have hg2 : ContDiffOn ℝ m (fun p ↦ lightlikeGaussOfImmersion x p 2) U := by
    have hc := (((hcomp Complex.I 0).mul (hcomp 1 1)).sub ((hcomp 1 0).mul (hcomp Complex.I 1))).div
      hdet hdet_ne
    refine hc.congr fun p _ ↦ ?_
    simp only [Pi.div_apply, lightlikeGaussOfImmersion_def, normalizedIsoPlaneDirOfSlopes_two]
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact ((((contDiffOn_const (c := -(1 : ℝ))).sub (hg1.pow 2)).sub (hg2.pow 2)).div
      contDiffOn_const fun _ _ ↦ two_ne_zero).congr fun p _ ↦ by
        change lightlikeGaussOfImmersion x p 0 = _
        simp only [Pi.div_apply, lightlikeGaussOfImmersion_def,
          normalizedIsoPlaneDirOfSlopes_zero, normalizedIsoPlaneDirOfSlopes_one,
          normalizedIsoPlaneDirOfSlopes_two]
        ring
  · exact hg1
  · exact hg2
  · exact ((((contDiffOn_const (c := (1 : ℝ))).sub (hg1.pow 2)).sub (hg2.pow 2)).div
      contDiffOn_const fun _ _ ↦ two_ne_zero).congr fun p _ ↦ by
        change lightlikeGaussOfImmersion x p 3 = _
        simp only [Pi.div_apply, lightlikeGaussOfImmersion_def,
          normalizedIsoPlaneDirOfSlopes_three, normalizedIsoPlaneDirOfSlopes_one,
          normalizedIsoPlaneDirOfSlopes_two]

end ConformalImmersion

/-! ### 2. Complexified Derivatives, Fundamental Forms, and Curvatures -/

section FundamentalForms

/-- Complexified holomorphic derivative `x_z : ℂ → Fin 4 → ℂ`. -/
noncomputable def xZ (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℂ :=
  wDz (fun w i ↦ (x w i : ℂ)) z

/-- Complexified anti-holomorphic derivative `x_{z̄} : ℂ → Fin 4 → ℂ`. -/
noncomputable def xZBar (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℂ :=
  wDzBar (fun w i ↦ (x w i : ℂ)) z

/-- Second-order partial derivative `x_{uu}`. -/
noncomputable def xUU (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℝ :=
  fderiv ℝ (fun w ↦ fderiv ℝ x w 1) z 1

/-- Mixed second-order partial derivative `x_{uv}`. -/
noncomputable def xUV (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℝ :=
  fderiv ℝ (fun w ↦ fderiv ℝ x w 1) z Complex.I

/-- Second-order partial derivative `x_{vv}`. -/
noncomputable def xVV (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℝ :=
  fderiv ℝ (fun w ↦ fderiv ℝ x w Complex.I) z Complex.I

/-- Complexified second Wirtinger derivative `x_{zz}`. -/
noncomputable def xZZ (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℂ :=
  wDz (xZ x) z

/-- Complexified mixed Wirtinger derivative `x_{z z̄}`. -/
noncomputable def xZZBar (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℂ :=
  wDzBar (xZ x) z

/-- Complexified mixed Wirtinger derivative `x_{z̄ z}`. -/
noncomputable def xZBarZ (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℂ :=
  wDz (xZBar x) z

/-- Holomorphic Wirtinger derivative `g_z` of `g = lightlikeGaussOfImmersion x`. -/
noncomputable def gZ (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℂ :=
  xZ (lightlikeGaussOfImmersion x) z

/-- Anti-holomorphic Wirtinger derivative `g_{z̄}` of `g = lightlikeGaussOfImmersion x`. -/
noncomputable def gZBar (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Fin 4 → ℂ :=
  xZBar (lightlikeGaussOfImmersion x) z

lemma xZ_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) : xZ x z = wDz (fun w i ↦ (x w i : ℂ)) z := by rfl
lemma xZBar_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    xZBar x z = wDzBar (fun w i ↦ (x w i : ℂ)) z := by rfl
lemma xUU_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    xUU x z = fderiv ℝ (fun w ↦ fderiv ℝ x w 1) z 1 := by rfl
lemma xUV_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    xUV x z = fderiv ℝ (fun w ↦ fderiv ℝ x w 1) z Complex.I := by rfl
lemma xVV_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    xVV x z = fderiv ℝ (fun w ↦ fderiv ℝ x w Complex.I) z Complex.I := by rfl
lemma xZZ_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) : xZZ x z = wDz (xZ x) z := by rfl
lemma xZZBar_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) : xZZBar x z = wDzBar (xZ x) z := by rfl
lemma xZBarZ_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) : xZBarZ x z = wDz (xZBar x) z := by rfl
lemma gZ_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    gZ x z = xZ (lightlikeGaussOfImmersion x) z := by rfl
lemma gZBar_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    gZBar x z = xZBar (lightlikeGaussOfImmersion x) z := by rfl

lemma xZ_apply (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z) (i : Fin 4) :
    xZ x z i = (2 : ℂ)⁻¹ * ((fderiv ℝ x z 1 i : ℂ) - I * (fderiv ℝ x z Complex.I i : ℂ)) := by
  have hxC : DifferentiableAt ℝ (fun w j ↦ (x w j : ℂ)) z :=
    differentiableAt_pi.mpr fun j ↦
      Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hx j)
  rw [xZ, wDz_pi_apply _ hxC i, ← wDzR_def,
    wDzR_apply (fun w ↦ x w i) (differentiableAt_pi.mp hx i),
    fderiv_pi_apply x hx 1 i, fderiv_pi_apply x hx Complex.I i]

lemma xZBar_apply (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z) (i : Fin 4) :
    xZBar x z i =
      (2 : ℂ)⁻¹ * ((fderiv ℝ x z 1 i : ℂ) + I * (fderiv ℝ x z Complex.I i : ℂ)) := by
  have hxC : DifferentiableAt ℝ (fun w j ↦ (x w j : ℂ)) z :=
    differentiableAt_pi.mpr fun j ↦
      Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hx j)
  rw [xZBar, wDzBar_pi_apply _ hxC i, ← wDzBarR_def,
    wDzBarR_apply (fun w ↦ x w i) (differentiableAt_pi.mp hx i),
    fderiv_pi_apply x hx 1 i, fderiv_pi_apply x hx Complex.I i]

lemma xZBar_eq_star_xZ (x : ℂ → Fin 4 → ℝ) (z : ℂ) (i : Fin 4) :
    xZBar x z i = star (xZ x z i) := by
  rw [xZBar, xZ, wDzBar_def, wDz_def, conjWirtingerDeriv_apply, wirtingerDeriv_apply]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, mul_one]
  by_cases hx : DifferentiableAt ℝ x z
  · have hxC : DifferentiableAt ℝ (fun w j ↦ (x w j : ℂ)) z :=
      differentiableAt_pi.mpr fun j ↦
        Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hx j)
    have hpi : ∀ v : ℂ, fderiv ℝ (fun w j ↦ (x w j : ℂ)) z v i = (fderiv ℝ x z v i : ℂ) :=
      fun v ↦ by
        rw [← fderiv_piC_apply (fun w j ↦ (x w j : ℂ)) hxC v i,
          ← fderiv_pi_apply x hx v i,
          fderiv_ofReal_comp_apply (fun w ↦ x w i) (differentiableAt_pi.mp hx i) v]
    rw [hpi 1, hpi Complex.I]
    change (2 : ℂ)⁻¹ * _ = star ((2 : ℂ)⁻¹ * _)
    have h2 : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
    simp only [Complex.star_def, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal, h2]
    ring
  · have hnd : ¬ DifferentiableAt ℝ (fun w j ↦ (x w j : ℂ)) z := fun h ↦ by
      apply hx; refine differentiableAt_pi.mpr fun j ↦ ?_
      exact Complex.reCLM.differentiableAt.comp z (differentiableAt_pi.mp h j)
    rw [fderiv_zero_of_not_differentiableAt hnd]; simp

lemma fderiv_one_eq_xZ_add_xZBar (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (i : Fin 4) :
    (fderiv ℝ x z 1 i : ℂ) = xZ x z i + xZBar x z i := by
  rw [xZ_apply x hx i, xZBar_apply x hx i]; ring

lemma fderiv_I_eq_I_mul_xZ_sub_xZBar (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (i : Fin 4) :
    (fderiv ℝ x z Complex.I i : ℂ) = I * (xZ x z i - xZBar x z i) := by
  rw [xZ_apply x hx i, xZBar_apply x hx i]; ring_nf; simp [I_sq]

lemma contDiffOn_xC {x : ℂ → Fin 4 → ℝ} {U : Set ℂ} {n : WithTop ℕ∞} (hx : ContDiffOn ℝ n x U) :
    ContDiffOn ℝ n (fun w i ↦ (x w i : ℂ)) U :=
  contDiffOn_pi.mpr fun i ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hx i)

lemma contDiffOn_xZ {x : ℂ → Fin 4 → ℝ} {U : Set ℂ} {m n : WithTop ℕ∞} (hU : IsOpen U)
    (hx : ContDiffOn ℝ n x U) (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (xZ x) U :=
  contDiffOn_wDz hU (contDiffOn_xC hx) hmn

lemma contDiffOn_xZBar {x : ℂ → Fin 4 → ℝ} {U : Set ℂ} {m n : WithTop ℕ∞} (hU : IsOpen U)
    (hx : ContDiffOn ℝ n x U) (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (xZBar x) U :=
  contDiffOn_wDzBar hU (contDiffOn_xC hx) hmn

lemma xZ_coord_zero_eq_three {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    xZ x z 0 = xZ x z 3 := by
  have hdf := (hx.2.1.differentiableOn (by norm_num)).differentiableAt (hx.1.mem_nhds hz)
  have h1 := (mem_isotropicSpaceSubmodule_iff_coord _).mp
    (fderiv_mem_isotropicSpace_of_isConformal hx hz 1)
  have hI := (mem_isotropicSpaceSubmodule_iff_coord _).mp
    (fderiv_mem_isotropicSpace_of_isConformal hx hz Complex.I)
  rw [xZ_apply x hdf 0, xZ_apply x hdf 3, h1, hI]

lemma xZBar_coord_zero_eq_three {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    xZBar x z 0 = xZBar x z 3 := by
  rw [xZBar_eq_star_xZ x z 0, xZBar_eq_star_xZ x z 3, xZ_coord_zero_eq_three hx hz]

lemma xZ_complexMinkowskiInner_lightlikeGauss {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    complexMinkowskiInner (xZ x z) (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) = 0 := by
  have hdf := (hx.2.1.differentiableOn (by norm_num)).differentiableAt (hx.1.mem_nhds hz)
  have h1 := minkowskiInner_fderiv_lightlikeGaussOfImmersion
    (isSpacelikeImmersionI_of_isConformal hx) hz 1
  have hI := minkowskiInner_fderiv_lightlikeGaussOfImmersion
    (isSpacelikeImmersionI_of_isConformal hx) hz Complex.I
  rw [complexMinkowskiInner_def, xZ_apply x hdf 0, xZ_apply x hdf 1, xZ_apply x hdf 2,
    xZ_apply x hdf 3]
  rw [minkowskiInner_apply] at h1 hI
  have h1C : -(fderiv ℝ x z 1 0 : ℂ) * lightlikeGaussOfImmersion x z 0 +
      fderiv ℝ x z 1 1 * lightlikeGaussOfImmersion x z 1 +
      fderiv ℝ x z 1 2 * lightlikeGaussOfImmersion x z 2 +
      fderiv ℝ x z 1 3 * lightlikeGaussOfImmersion x z 3 = 0 := by exact_mod_cast h1
  have hIC : -(fderiv ℝ x z Complex.I 0 : ℂ) * lightlikeGaussOfImmersion x z 0 +
      fderiv ℝ x z Complex.I 1 * lightlikeGaussOfImmersion x z 1 +
      fderiv ℝ x z Complex.I 2 * lightlikeGaussOfImmersion x z 2 +
      fderiv ℝ x z Complex.I 3 * lightlikeGaussOfImmersion x z 3 = 0 := by exact_mod_cast hI
  linear_combination (2 : ℂ)⁻¹ * (h1C - I * hIC)

lemma xZBar_complexMinkowskiInner_lightlikeGauss {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    complexMinkowskiInner (xZBar x z) (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) = 0 := by
  have h := congrArg star (xZ_complexMinkowskiInner_lightlikeGauss hx hz)
  rw [← complexMinkowskiInner_conj, star_zero] at h
  have h1 : (fun i ↦ star (xZ x z i)) = xZBar x z :=
    funext fun i ↦ (xZBar_eq_star_xZ x z i).symm
  have h2 : (fun i : Fin 4 ↦ star (lightlikeGaussOfImmersion x z i : ℂ)) =
      fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ) := by ext i; simp
  rwa [h1, h2] at h

/-- Nullity of `x_z`: `⟨x_z, x_z⟩ = 0` for any conformal immersion. -/
theorem complexMinkowskiInner_xZ_self {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    complexMinkowskiInner (xZ x z) (xZ x z) = 0 := by
  have hdf := (hx.2.1.differentiableOn (by norm_num)).differentiableAt (hx.1.mem_nhds hz)
  obtain ⟨huu, hvv, huv⟩ := hx.2.2.2.2 z hz
  rw [minkowskiInner_apply] at huu hvv huv
  rw [complexMinkowskiInner_def, xZ_apply x hdf 0, xZ_apply x hdf 1, xZ_apply x hdf 2,
    xZ_apply x hdf 3]
  have huuC : -(fderiv ℝ x z 1 0 : ℂ) * fderiv ℝ x z 1 0 + fderiv ℝ x z 1 1 * fderiv ℝ x z 1 1 +
      fderiv ℝ x z 1 2 * fderiv ℝ x z 1 2 + fderiv ℝ x z 1 3 * fderiv ℝ x z 1 3 =
      (Real.exp (2 * σ z) : ℂ) := by exact_mod_cast huu
  have hvvC : -(fderiv ℝ x z Complex.I 0 : ℂ) * fderiv ℝ x z Complex.I 0 +
      fderiv ℝ x z Complex.I 1 * fderiv ℝ x z Complex.I 1 +
      fderiv ℝ x z Complex.I 2 * fderiv ℝ x z Complex.I 2 +
      fderiv ℝ x z Complex.I 3 * fderiv ℝ x z Complex.I 3 =
      (Real.exp (2 * σ z) : ℂ) := by exact_mod_cast hvv
  have huvC : -(fderiv ℝ x z 1 0 : ℂ) * fderiv ℝ x z Complex.I 0 +
      fderiv ℝ x z 1 1 * fderiv ℝ x z Complex.I 1 +
      fderiv ℝ x z 1 2 * fderiv ℝ x z Complex.I 2 +
      fderiv ℝ x z 1 3 * fderiv ℝ x z Complex.I 3 = 0 := by exact_mod_cast huv
  ring_nf; simp only [I_sq]
  linear_combination (4 : ℂ)⁻¹ * (huuC - hvvC - 2 * I * huvC)

/-- Nullity of `x_{z̄}`: `⟨x_{z̄}, x_{z̄}⟩ = 0` for any conformal immersion. -/
theorem complexMinkowskiInner_xZBar_self {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    complexMinkowskiInner (xZBar x z) (xZBar x z) = 0 := by
  have h := congrArg star (complexMinkowskiInner_xZ_self hx hz)
  rw [← complexMinkowskiInner_conj, star_zero] at h
  have h1 : (fun i ↦ star (xZ x z i)) = xZBar x z :=
    funext fun i ↦ (xZBar_eq_star_xZ x z i).symm
  rwa [h1] at h

/-- Conformal metric identity `2 ⟨x_z, x_{z̄}⟩ = e^{2σ}`. -/
theorem two_mul_complexMinkowskiInner_xZ_xZBar {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    2 * complexMinkowskiInner (xZ x z) (xZBar x z) = (Real.exp (2 * σ z) : ℂ) := by
  have hdf := (hx.2.1.differentiableOn (by norm_num)).differentiableAt (hx.1.mem_nhds hz)
  obtain ⟨huu, hvv, _⟩ := hx.2.2.2.2 z hz
  rw [minkowskiInner_apply] at huu hvv
  rw [complexMinkowskiInner_def, xZ_apply x hdf 0, xZ_apply x hdf 1, xZ_apply x hdf 2,
    xZ_apply x hdf 3, xZBar_apply x hdf 0, xZBar_apply x hdf 1, xZBar_apply x hdf 2,
    xZBar_apply x hdf 3]
  have huuC : -(fderiv ℝ x z 1 0 : ℂ) * fderiv ℝ x z 1 0 + fderiv ℝ x z 1 1 * fderiv ℝ x z 1 1 +
      fderiv ℝ x z 1 2 * fderiv ℝ x z 1 2 + fderiv ℝ x z 1 3 * fderiv ℝ x z 1 3 =
      (Real.exp (2 * σ z) : ℂ) := by exact_mod_cast huu
  have hvvC : -(fderiv ℝ x z Complex.I 0 : ℂ) * fderiv ℝ x z Complex.I 0 +
      fderiv ℝ x z Complex.I 1 * fderiv ℝ x z Complex.I 1 +
      fderiv ℝ x z Complex.I 2 * fderiv ℝ x z Complex.I 2 +
      fderiv ℝ x z Complex.I 3 * fderiv ℝ x z Complex.I 3 =
      (Real.exp (2 * σ z) : ℂ) := by exact_mod_cast hvv
  ring_nf; simp only [I_sq]
  rw [show σ z * 2 = 2 * σ z by ring]
  linear_combination (2 : ℂ)⁻¹ * (huuC + hvvC)

/-- Second fundamental form coefficient `L = ⟨x_{uu}, g⟩`. -/
noncomputable def coeffL (x : ℂ → Fin 4 → ℝ) (z : ℂ) : ℝ :=
  minkowskiInner (xUU x z) (lightlikeGaussOfImmersion x z)

/-- Second fundamental form coefficient `M = ⟨x_{uv}, g⟩`. -/
noncomputable def coeffM (x : ℂ → Fin 4 → ℝ) (z : ℂ) : ℝ :=
  minkowskiInner (xUV x z) (lightlikeGaussOfImmersion x z)

/-- Second fundamental form coefficient `N = ⟨x_{vv}, g⟩`. -/
noncomputable def coeffN (x : ℂ → Fin 4 → ℝ) (z : ℂ) : ℝ :=
  minkowskiInner (xVV x z) (lightlikeGaussOfImmersion x z)

/-- Isotropic shape operator `S = e^{-2σ} [[L, M], [M, N]]`. -/
noncomputable def shapeOp (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (-2 * σ z) • Matrix.of ![![coeffL x z, coeffM x z], ![coeffM x z, coeffN x z]]

/-- Isotropic mean curvature `H = (1/2) tr S = (L + N) / (2 e^{2σ})`. -/
noncomputable def meanCurv (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (shapeOp x σ z).trace / 2

/-- Hopf differential coefficient `Q = (1/4)(L - N - 2 i M)`. -/
noncomputable def hopfCoeff (x : ℂ → Fin 4 → ℝ) (z : ℂ) : ℂ :=
  ((coeffL x z - coeffN x z : ℝ) : ℂ) / 4 - I * ((coeffM x z : ℝ) : ℂ) / 2

/-- Extrinsic Gaussian (relative) curvature `K = det S`. -/
noncomputable def gaussCurv (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (shapeOp x σ z).det

lemma coeffL_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    coeffL x z = minkowskiInner (xUU x z) (lightlikeGaussOfImmersion x z) := by rfl
lemma coeffM_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    coeffM x z = minkowskiInner (xUV x z) (lightlikeGaussOfImmersion x z) := by rfl
lemma coeffN_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    coeffN x z = minkowskiInner (xVV x z) (lightlikeGaussOfImmersion x z) := by rfl
lemma shapeOp_def (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (z : ℂ) :
    shapeOp x σ z =
      Real.exp (-2 * σ z) • Matrix.of ![![coeffL x z, coeffM x z], ![coeffM x z, coeffN x z]] := by
  rfl
lemma meanCurv_def (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (z : ℂ) :
    meanCurv x σ z = (shapeOp x σ z).trace / 2 := by rfl
lemma hopfCoeff_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    hopfCoeff x z =
      ((coeffL x z - coeffN x z : ℝ) : ℂ) / 4 - I * ((coeffM x z : ℝ) : ℂ) / 2 := by rfl
lemma gaussCurv_def (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (z : ℂ) :
    gaussCurv x σ z = (shapeOp x σ z).det := by rfl

lemma meanCurv_eq_add_div (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (z : ℂ) :
    meanCurv x σ z = (coeffL x z + coeffN x z) / (2 * Real.exp (2 * σ z)) := by
  rw [meanCurv, shapeOp, Matrix.trace_smul, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [show (-2 * σ z : ℝ) = -(2 * σ z) by ring, Real.exp_neg]
  ring

/-- Extrinsic Gaussian curvature formula `K = H^2 - 4 e^{-4σ} |Q|^2`. -/
theorem gaussCurv_eq (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ) (z : ℂ) :
    gaussCurv x σ z =
      meanCurv x σ z ^ 2 - 4 * Real.exp (-4 * σ z) * Complex.normSq (hopfCoeff x z) := by
  rw [gaussCurv, shapeOp, Matrix.det_smul, Matrix.det_fin_two, meanCurv_eq_add_div]
  simp only [Fintype.card_fin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hQ : Complex.normSq (hopfCoeff x z) =
      (coeffL x z - coeffN x z) ^ 2 / 16 + coeffM x z ^ 2 / 4 := by
    have hre : (hopfCoeff x z).re = (coeffL x z - coeffN x z) / 4 := by
      simp [hopfCoeff, div_eq_mul_inv]
    have him : (hopfCoeff x z).im = -coeffM x z / 2 := by
      simp [hopfCoeff, div_eq_mul_inv]
    rw [Complex.normSq_apply, hre, him]; ring
  rw [hQ]
  have hexp2 : Real.exp (-(2 * σ z)) ^ 2 = Real.exp (-(4 * σ z)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp4 : Real.exp (4 * σ z) = Real.exp (2 * σ z) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_pos : Real.exp (2 * σ z) ≠ 0 := (Real.exp_pos _).ne'
  rw [show (-2 * σ z : ℝ) = -(2 * σ z) by ring, show (-4 * σ z : ℝ) = -(4 * σ z) by ring,
    hexp2, Real.exp_neg, hexp4]
  field_simp [hexp_pos]
  ring

private lemma fderiv_xC_dir_eq (x : ℂ → Fin 4 → ℝ) (v : ℂ) :
    (fun w ↦ fderiv ℝ (fun q j ↦ (x q j : ℂ)) w v) =
      fun w j ↦ (fderiv ℝ x w v j : ℂ) := by
  ext w j
  by_cases hxw : DifferentiableAt ℝ x w
  · have hxwC : DifferentiableAt ℝ (fun q k ↦ (x q k : ℂ)) w :=
      differentiableAt_pi.mpr fun k ↦
        Complex.ofRealCLM.differentiableAt.comp w (differentiableAt_pi.mp hxw k)
    rw [← fderiv_piC_apply (fun q k ↦ (x q k : ℂ)) hxwC v j, ← fderiv_pi_apply x hxw v j,
      fderiv_ofReal_comp_apply (fun q ↦ x q j) (differentiableAt_pi.mp hxw j) v]
  · have hnd : ¬ DifferentiableAt ℝ (fun q k ↦ (x q k : ℂ)) w := fun h ↦
      hxw (differentiableAt_pi.mpr fun k ↦ Complex.reCLM.differentiableAt.comp w
        (differentiableAt_pi.mp h k))
    rw [fderiv_zero_of_not_differentiableAt hxw, fderiv_zero_of_not_differentiableAt hnd]; simp

private lemma sndFDeriv_xC_eq (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : ContDiffAt ℝ 2 x z)
    (v₁ v₂ : ℂ) (i : Fin 4) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun q j ↦ (x q j : ℂ)) w v₁) z v₂ i =
      (fderiv ℝ (fun w ↦ fderiv ℝ x w v₁) z v₂ i : ℂ) := by
  have hd1 := (hx.hasFDerivAt_fderiv_apply (by norm_num) v₁).differentiableAt
  have hpi : DifferentiableAt ℝ (fun w j ↦ (fderiv ℝ x w v₁ j : ℂ)) z :=
    differentiableAt_pi.mpr fun j ↦
      Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hd1 j)
  rw [fderiv_xC_dir_eq x v₁, ← fderiv_piC_apply (fun w j ↦ (fderiv ℝ x w v₁ j : ℂ)) hpi v₂ i,
    fderiv_ofReal_comp_apply (fun w ↦ fderiv ℝ x w v₁ i) (differentiableAt_pi.mp hd1 i) v₂,
    fderiv_pi_apply (fun w ↦ fderiv ℝ x w v₁) hd1 v₂ i]

lemma xZZBar_eq_real (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : ContDiffAt ℝ 2 x z) (i : Fin 4) :
    xZZBar x z i = ((xUU x z i + xVV x z i : ℝ) : ℂ) / 4 := by
  have hxC : ContDiffAt ℝ 2 (fun w j ↦ (x w j : ℂ)) z :=
    contDiffAt_pi.mpr fun j ↦
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_pi.mp hx j)
  rw [xZZBar, show xZ x = fun w ↦ wDz (fun q j ↦ (x q j : ℂ)) w from rfl,
    wDzBar_wDz_eq_laplacian hxC]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    sndFDeriv_xC_eq x hx 1 1 i, sndFDeriv_xC_eq x hx Complex.I Complex.I i]
  change (4 : ℂ)⁻¹ * ((xUU x z i : ℂ) + (xVV x z i : ℂ)) = _
  rw [ofReal_add]; ring

lemma xZZ_eq_real_partials (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : ContDiffAt ℝ 2 x z) (i : Fin 4) :
    xZZ x z i = (((xUU x z i - xVV x z i : ℝ) : ℂ) - 2 * I * (xUV x z i : ℂ)) / 4 := by
  have hxC : ContDiffAt ℝ 2 (fun w j ↦ (x w j : ℂ)) z :=
    contDiffAt_pi.mpr fun j ↦
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_pi.mp hx j)
  rw [xZZ, show xZ x = fun w ↦ wDz (fun q j ↦ (x q j : ℂ)) w from rfl, wDz_wDz_eq hxC]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    sndFDeriv_xC_eq x hx 1 1 i, sndFDeriv_xC_eq x hx Complex.I Complex.I i,
    sndFDeriv_xC_eq x hx 1 Complex.I i]
  change (4 : ℂ)⁻¹ * (((xUU x z i : ℂ) - (xVV x z i : ℂ)) - 2 * I * (xUV x z i : ℂ)) = _
  rw [ofReal_sub]; ring

/-- Mean curvature via Wirtinger derivative: `(H : ℂ) = 2 e^{-2σ} ⟨x_{z z̄}, g⟩`. -/
theorem ofReal_meanCurv_eq_complexMinkowskiInner {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    (meanCurv x σ z : ℂ) =
      2 * Complex.exp (-2 * (σ z : ℂ)) *
        complexMinkowskiInner (xZZBar x z) (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) := by
  have hx2 := hx.2.1.contDiffAt (hx.1.mem_nhds hz)
  have heq : complexMinkowskiInner (xZZBar x z)
      (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) =
      ((coeffL x z + coeffN x z : ℝ) : ℂ) / 4 := by
    rw [complexMinkowskiInner_def, xZZBar_eq_real x hx2 0, xZZBar_eq_real x hx2 1,
      xZZBar_eq_real x hx2 2, xZZBar_eq_real x hx2 3]
    simp only [coeffL, coeffN, minkowskiInner_apply, ofReal_add, ofReal_neg, ofReal_mul]
    ring
  rw [heq, meanCurv_eq_add_div]
  have hexp : Complex.exp (-2 * (σ z : ℂ)) = (Real.exp (-2 * σ z) : ℂ) := by
    rw [show (-2 * (σ z : ℂ)) = ((-2 * σ z : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  rw [hexp, show (-2 * σ z : ℝ) = -(2 * σ z) by ring, Real.exp_neg]
  have hp : (Real.exp (2 * σ z) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  push_cast
  field_simp [hp]
  ring

/-- Hopf differential via Wirtinger derivative: `Q = ⟨x_{zz}, g⟩`. -/
theorem hopfCoeff_eq_complexMinkowskiInner {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    hopfCoeff x z =
      complexMinkowskiInner (xZZ x z) (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) := by
  have hx2 := hx.2.1.contDiffAt (hx.1.mem_nhds hz)
  rw [complexMinkowskiInner_def, xZZ_eq_real_partials x hx2 0, xZZ_eq_real_partials x hx2 1,
    xZZ_eq_real_partials x hx2 2, xZZ_eq_real_partials x hx2 3, hopfCoeff]
  simp only [coeffL, coeffM, coeffN, minkowskiInner_apply, ofReal_add, ofReal_neg, ofReal_mul,
    ofReal_sub]
  ring

end FundamentalForms

end

end Papers.arxiv_2303_13677
