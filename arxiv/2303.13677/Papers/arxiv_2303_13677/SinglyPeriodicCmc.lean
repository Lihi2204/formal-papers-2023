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
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2303_13677.EuclideanLaguerre
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.KenmotsuRepresentation
public import Papers.arxiv_2303_13677.LaguerreExtras
public import Papers.arxiv_2303_13677.SurfaceTheory
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Singly Periodic Constant Mean Curvature Surfaces and Dihedral Symmetry

This module formalizes the singly periodic cmc examples at the end of Section 3.5 and Figure 9
of `spinorI3.tex` (`arXiv:2303.13677`):

- `singlyPeriodicSurface H a b`: explicit cmc-`H` surface from Kenmotsu data `ω = e^{az} dz`,
  `h₁ = (H / a) e^{az}`, `h₂ = e^{(b - a) z}`, satisfying `σ = a u`, `meanCurv = H`, and Hopf
  differential `Q = ((b - a) / 2) e^{bz}`.
- `periodicLength`, `dihedralOrder`, `singlyPeriodicSurface_periodic`: for rational `a = p₁/q₁`
  and `b = p₂/q₂` in lowest terms, `2π L`-periodicity in `v` where `L = lcm(q₁, q₂) / gcd(p₁, p₂)`.
- `singlyPeriodicSurface_dihedral_symmetry`: faithful embedding of `DihedralGroup (L |b|)` into
  `fullOriginIsometriesI ⊆ O(3, 1)` preserving `Set.range (singlyPeriodicSurface H a b)`.
- `figure9_a1_bm3_dihedral`, `figure9_a2_b83_dihedral`, `figure9_a13_b43_dihedral`: concrete
  instantiations for `(1, -3)`, `(2, 8/3)`, and `(1/3, 4/3)` from Figure 9 (`D₃`, `D₄`, `D₄`).
-/

namespace Papers.arxiv_2303_13677

public section

noncomputable section

open Complex PseudoEuclidean TauCeti

/-! ### 1. Singly Periodic CMC Family `singlyPeriodicSurface H a b` -/

section SurfaceDefinition

/-- Explicit singly periodic cmc `H` surface in `I³` from Kenmotsu data `ω = e^{az} dz`,
`h₁ = (H / a) e^{az}`, `h₂ = e^{(b - a) z}` (`a ≠ 0`, `b ≠ 0`). -/
def singlyPeriodicSurface (H a b : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![H * Real.exp (2 * a * z.re) / (2 * a ^ 2) +
      Real.exp (b * z.re) * Real.cos (b * z.im) / b,
    Real.exp (a * z.re) * Real.cos (a * z.im) / a,
    Real.exp (a * z.re) * Real.sin (a * z.im) / a,
    H * Real.exp (2 * a * z.re) / (2 * a ^ 2) +
      Real.exp (b * z.re) * Real.cos (b * z.im) / b]

lemma singlyPeriodicSurface_def (H a b : ℝ) (z : ℂ) :
    singlyPeriodicSurface H a b z =
      ![H * Real.exp (2 * a * z.re) / (2 * a ^ 2) +
          Real.exp (b * z.re) * Real.cos (b * z.im) / b,
        Real.exp (a * z.re) * Real.cos (a * z.im) / a,
        Real.exp (a * z.re) * Real.sin (a * z.im) / a,
        H * Real.exp (2 * a * z.re) / (2 * a ^ 2) +
          Real.exp (b * z.re) * Real.cos (b * z.im) / b] := by rfl

theorem singlyPeriodicSurface_mem_isotropicSpace (H a b : ℝ) (z : ℂ) :
    singlyPeriodicSurface H a b z ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord]; rfl

private lemma hasFDerivAt_re_part_sp {f : ℝ → ℝ} {f' : ℝ} {z : ℂ}
    (hf : HasDerivAt f f' z.re) :
    HasFDerivAt (fun w : ℂ ↦ f w.re) (f' • Complex.reCLM) z := by
  convert hf.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  rfl

private lemma hasFDerivAt_im_part_sp {f : ℝ → ℝ} {f' : ℝ} {z : ℂ}
    (hf : HasDerivAt f f' z.im) :
    HasFDerivAt (fun w : ℂ ↦ f w.im) (f' • Complex.imCLM) z := by
  convert hf.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  rfl

private lemma hasFDerivAt_exp_cos (a : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re) * Real.cos (a * w.im))
      ((a * Real.exp (a * z.re) * Real.cos (a * z.im)) • Complex.reCLM +
        (-a * Real.exp (a * z.re) * Real.sin (a * z.im)) • Complex.imCLM) z := by
  have he : HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re))
      ((Real.exp (a * z.re) * a) • Complex.reCLM) z :=
    hasFDerivAt_re_part_sp (by simpa using ((hasDerivAt_id z.re).const_mul a).exp)
  have hc : HasFDerivAt (fun w : ℂ ↦ Real.cos (a * w.im))
      ((-Real.sin (a * z.im) * a) • Complex.imCLM) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-Real.sin (a * z.im) * a) z.im := by
      simpa [neg_mul] using ((hasDerivAt_id z.im).const_mul a).cos
    exact hasFDerivAt_im_part_sp hd
  convert he.mul hc using 1
  ext v
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_exp_sin (a : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re) * Real.sin (a * w.im))
      ((a * Real.exp (a * z.re) * Real.sin (a * z.im)) • Complex.reCLM +
        (a * Real.exp (a * z.re) * Real.cos (a * z.im)) • Complex.imCLM) z := by
  have he : HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re))
      ((Real.exp (a * z.re) * a) • Complex.reCLM) z :=
    hasFDerivAt_re_part_sp (by simpa using ((hasDerivAt_id z.re).const_mul a).exp)
  have hs : HasFDerivAt (fun w : ℂ ↦ Real.sin (a * w.im))
      ((Real.cos (a * z.im) * a) • Complex.imCLM) z :=
    hasFDerivAt_im_part_sp (by simpa using ((hasDerivAt_id z.im).const_mul a).sin)
  convert he.mul hs using 1
  ext v
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma contDiff_exp_cos (a : ℝ) :
    ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp (a * w.re) * Real.cos (a * w.im)) :=
  ((Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul Complex.imCLM.contDiff))).of_le le_top

private lemma contDiff_exp_sin (a : ℝ) :
    ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp (a * w.re) * Real.sin (a * w.im)) :=
  ((Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul Complex.imCLM.contDiff))).of_le le_top

theorem contDiffOn_singlyPeriodicSurface (H a b : ℝ) (U : Set ℂ) :
    ContDiffOn ℝ 2 (singlyPeriodicSurface H a b) U := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have h0 : ContDiff ℝ 2 (fun w : ℂ ↦
      H * Real.exp (2 * a * w.re) / (2 * a ^ 2) +
        Real.exp (b * w.re) * Real.cos (b * w.im) / b) :=
    (((contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul Complex.reCLM.contDiff))).div_const (2 * a ^ 2)).of_le le_top).add
      ((contDiff_exp_cos b).div_const b)
  have h1 : ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp (a * w.re) * Real.cos (a * w.im) / a) :=
    (contDiff_exp_cos a).div_const a
  have h2 : ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp (a * w.re) * Real.sin (a * w.im) / a) :=
    (contDiff_exp_sin a).div_const a
  fin_cases i
  · exact h0.contDiffOn
  · exact h1.contDiffOn
  · exact h2.contDiffOn
  · exact h0.contDiffOn

private lemma cexp_mul_eq (a : ℝ) (z : ℂ) :
    Complex.exp ((a : ℂ) * z) =
      (Real.exp (a * z.re) : ℂ) * ((Real.cos (a * z.im) : ℂ) + I * (Real.sin (a * z.im) : ℂ)) := by
  have h : (a : ℂ) * z = ((a * z.re : ℝ) : ℂ) + ((a * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [h, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  ring

private lemma normSq_cexp_mul (a : ℝ) (z : ℂ) :
    Complex.normSq (Complex.exp ((a : ℂ) * z)) = Real.exp (2 * a * z.re) := by
  rw [cexp_mul_eq, Complex.normSq_mul]
  have h1 : Complex.normSq (Real.exp (a * z.re) : ℂ) = Real.exp (2 * a * z.re) := by
    rw [Complex.normSq_ofReal, ← Real.exp_add, ← two_mul, mul_assoc]
  have h2 : Complex.normSq ((Real.cos (a * z.im) : ℂ) + I * (Real.sin (a * z.im) : ℂ)) = 1 := by
    rw [Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, zero_mul, I_im, sub_zero,
      add_zero, add_im, mul_im, one_mul, zero_add]
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [h1, h2, mul_one]

theorem xZ_singlyPeriodicSurface {H a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    xZ (singlyPeriodicSurface H a b) z =
      (2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ ((H : ℂ) / a) * Complex.exp ((a : ℂ) * w))
        (fun w ↦ Complex.exp (((b - a : ℝ) : ℂ) * w))
        (fun w ↦ Complex.exp ((a : ℂ) * w)) z := by
  have hxd : DifferentiableAt ℝ (singlyPeriodicSurface H a b) z :=
    ((contDiffOn_singlyPeriodicSurface H a b Set.univ).differentiableOn
      (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_univ (Set.mem_univ z))
  have h0a_deriv : HasDerivAt (fun t : ℝ ↦ H * Real.exp (2 * a * t) / (2 * a ^ 2))
      (H / a * Real.exp (2 * a * z.re)) z.re := by
    have hd := (((hasDerivAt_id z.re).const_mul (2 * a)).exp.const_mul H).div_const (2 * a ^ 2)
    refine hd.congr_deriv ?_
    dsimp
    field_simp [ha]
  have h0_fd : HasFDerivAt (fun w : ℂ ↦
      H * Real.exp (2 * a * w.re) / (2 * a ^ 2) +
        Real.exp (b * w.re) * Real.cos (b * w.im) / b)
      ((H / a * Real.exp (2 * a * z.re)) • Complex.reCLM +
        ((Real.exp (b * z.re) * Real.cos (b * z.im)) • Complex.reCLM +
          (-Real.exp (b * z.re) * Real.sin (b * z.im)) • Complex.imCLM)) z := by
    have hA := hasFDerivAt_re_part_sp h0a_deriv
    have hB : HasFDerivAt (fun w : ℂ ↦ Real.exp (b * w.re) * Real.cos (b * w.im) / b)
        (b⁻¹ • ((b * Real.exp (b * z.re) * Real.cos (b * z.im)) • Complex.reCLM +
          (-b * Real.exp (b * z.re) * Real.sin (b * z.im)) • Complex.imCLM)) z :=
      ((hasFDerivAt_exp_cos b z).const_smul b⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_inv_mul])
    convert hA.add hB using 1
    ext v
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    field_simp [hb]
  have h1_fd : HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re) * Real.cos (a * w.im) / a)
      ((Real.exp (a * z.re) * Real.cos (a * z.im)) • Complex.reCLM +
        (-Real.exp (a * z.re) * Real.sin (a * z.im)) • Complex.imCLM) z := by
    have hA : HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re) * Real.cos (a * w.im) / a)
        (a⁻¹ • ((a * Real.exp (a * z.re) * Real.cos (a * z.im)) • Complex.reCLM +
          (-a * Real.exp (a * z.re) * Real.sin (a * z.im)) • Complex.imCLM)) z :=
      ((hasFDerivAt_exp_cos a z).const_smul a⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_inv_mul])
    convert hA using 1
    ext v
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    field_simp [ha]
  have h2_fd : HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re) * Real.sin (a * w.im) / a)
      ((Real.exp (a * z.re) * Real.sin (a * z.im)) • Complex.reCLM +
        (Real.exp (a * z.re) * Real.cos (a * z.im)) • Complex.imCLM) z := by
    have hA : HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re) * Real.sin (a * w.im) / a)
        (a⁻¹ • ((a * Real.exp (a * z.re) * Real.sin (a * z.im)) • Complex.reCLM +
          (a * Real.exp (a * z.re) * Real.cos (a * z.im)) • Complex.imCLM)) z :=
      ((hasFDerivAt_exp_sin a z).const_smul a⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_inv_mul])
    convert hA using 1
    ext v
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    field_simp [ha]
  have hprod0 : ((starRingEnd ℂ) (((H : ℂ) / a) * Complex.exp ((a : ℂ) * z)) +
      Complex.exp (((b - a : ℝ) : ℂ) * z)) * Complex.exp ((a : ℂ) * z) =
      ((H / a * Real.exp (2 * a * z.re) : ℝ) : ℂ) + Complex.exp ((b : ℂ) * z) := by
    calc ((starRingEnd ℂ) (((H : ℂ) / a) * Complex.exp ((a : ℂ) * z)) +
          Complex.exp (((b - a : ℝ) : ℂ) * z)) * Complex.exp ((a : ℂ) * z)
        = ((H : ℂ) / a) * ((starRingEnd ℂ) (Complex.exp ((a : ℂ) * z)) *
            Complex.exp ((a : ℂ) * z)) +
            Complex.exp (((b - a : ℝ) : ℂ) * z) * Complex.exp ((a : ℂ) * z) := by
          simp [Complex.conj_ofReal]; ring
      _ = ((H / a * Real.exp (2 * a * z.re) : ℝ) : ℂ) + Complex.exp ((b : ℂ) * z) := by
          rw [← Complex.normSq_eq_conj_mul_self, normSq_cexp_mul, ← Complex.exp_add]
          have hexp : (((b - a : ℝ) : ℂ) * z + (a : ℂ) * z) = (b : ℂ) * z := by
            push_cast; ring
          rw [hexp]; push_cast; ring
  have h0 : xZ (singlyPeriodicSurface H a b) z 0 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ ((H : ℂ) / a) * Complex.exp ((a : ℂ) * w))
        (fun w ↦ Complex.exp (((b - a : ℝ) : ℂ) * w))
        (fun w ↦ Complex.exp ((a : ℂ) * w)) z) 0 := by
    rw [xZ_apply (singlyPeriodicSurface H a b) hxd 0,
      ← fderiv_pi_apply (singlyPeriodicSurface H a b) hxd 1 0,
      ← fderiv_pi_apply (singlyPeriodicSurface H a b) hxd Complex.I 0]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, Complex.star_def]
    dsimp [singlyPeriodicSurface]
    rw [h0_fd.fderiv, hprod0, cexp_mul_eq b z]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have h1 : xZ (singlyPeriodicSurface H a b) z 1 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ ((H : ℂ) / a) * Complex.exp ((a : ℂ) * w))
        (fun w ↦ Complex.exp (((b - a : ℝ) : ℂ) * w))
        (fun w ↦ Complex.exp ((a : ℂ) * w)) z) 1 := by
    rw [xZ_apply (singlyPeriodicSurface H a b) hxd 1,
      ← fderiv_pi_apply (singlyPeriodicSurface H a b) hxd 1 1,
      ← fderiv_pi_apply (singlyPeriodicSurface H a b) hxd Complex.I 1]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_one]
    dsimp [singlyPeriodicSurface]
    rw [h1_fd.fderiv, cexp_mul_eq a z]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, neg_mul, mul_zero,
      mul_one, zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have h2 : xZ (singlyPeriodicSurface H a b) z 2 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ ((H : ℂ) / a) * Complex.exp ((a : ℂ) * w))
        (fun w ↦ Complex.exp (((b - a : ℝ) : ℂ) * w))
        (fun w ↦ Complex.exp ((a : ℂ) * w)) z) 2 := by
    rw [xZ_apply (singlyPeriodicSurface H a b) hxd 2,
      ← fderiv_pi_apply (singlyPeriodicSurface H a b) hxd 1 2,
      ← fderiv_pi_apply (singlyPeriodicSurface H a b) hxd Complex.I 2]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_two]
    dsimp [singlyPeriodicSurface]
    rw [h2_fd.fderiv, cexp_mul_eq a z]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, zero_add, add_zero, Complex.ofReal_mul]
    linear_combination (2 : ℂ)⁻¹ * (Real.exp (a * z.re) : ℂ) * (Real.sin (a * z.im) : ℂ) * I_sq
  have h3 : xZ (singlyPeriodicSurface H a b) z 3 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ ((H : ℂ) / a) * Complex.exp ((a : ℂ) * w))
        (fun w ↦ Complex.exp (((b - a : ℝ) : ℂ) * w))
        (fun w ↦ Complex.exp ((a : ℂ) * w)) z) 3 := by
    rw [xZ_apply (singlyPeriodicSurface H a b) hxd 3,
      ← fderiv_pi_apply (singlyPeriodicSurface H a b) hxd 1 3,
      ← fderiv_pi_apply (singlyPeriodicSurface H a b) hxd Complex.I 3]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_three, Complex.star_def]
    dsimp [singlyPeriodicSurface]
    rw [h0_fd.fderiv, hprod0, cexp_mul_eq b z]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  ext i; fin_cases i <;> assumption

/-- Geometric properties of `singlyPeriodicSurface H a b` (`a ≠ 0`, `b ≠ 0`): oriented conformal
immersion on `ℂ` with conformal factor `σ = a u`, constant mean curvature `H`, and Hopf
differential `Q = ((b - a) / 2) e^{bz}`. -/
theorem singlyPeriodicSurface_properties (H : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsOrientedConformalImmersionOn (singlyPeriodicSurface H a b) (fun w ↦ a * w.re) Set.univ ∧
      (∀ z : ℂ, meanCurv (singlyPeriodicSurface H a b) (fun w ↦ a * w.re) z = H) ∧
      (∀ z : ℂ, hopfCoeff (singlyPeriodicSurface H a b) z =
        ((b - a : ℝ) : ℂ) / 2 * Complex.exp ((b : ℂ) * z)) := by
  let h₁ : ℂ → ℂ := fun w ↦ ((H : ℂ) / a) * Complex.exp ((a : ℂ) * w)
  let h₂ : ℂ → ℂ := fun w ↦ Complex.exp (((b - a : ℝ) : ℂ) * w)
  let ω : ℂ → ℂ := fun w ↦ Complex.exp ((a : ℂ) * w)
  have hω_hol : DifferentiableOn ℂ ω Set.univ :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul (a : ℂ))).differentiableOn
  have hh₁_hol : DifferentiableOn ℂ h₁ Set.univ := (hω_hol.const_mul ((H : ℂ) / a))
  have hh₂_hol : DifferentiableOn ℂ h₂ Set.univ :=
    (Complex.differentiable_exp.comp
      (differentiable_id.const_mul ((b - a : ℝ) : ℂ))).differentiableOn
  have hh₁_eq : ∀ z ∈ (Set.univ : Set ℂ), deriv h₁ z = (H : ℂ) * ω z := fun z _ ↦ by
    have hd := ((Complex.hasDerivAt_exp ((a : ℂ) * z)).comp z
      (by simpa using (hasDerivAt_id z).const_mul (a : ℂ))).const_mul ((H : ℂ) / a)
    simp only [Function.comp_def] at hd
    rw [hd.deriv]
    dsimp [ω]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    field_simp [haC]
  have hres := kenmotsu_representation_of_xZ_eq isOpen_univ
    (contDiffOn_singlyPeriodicSurface H a b Set.univ)
    (fun z _ ↦ singlyPeriodicSurface_mem_isotropicSpace H a b z)
    hh₁_hol hh₂_hol hω_hol (fun z _ ↦ Complex.exp_ne_zero _) hh₁_eq
    (fun z _ ↦ xZ_singlyPeriodicSurface ha hb z)
  have hσ_eq : (fun w : ℂ ↦ Real.log (Complex.normSq (ω w)) / 2) = fun w ↦ a * w.re := by
    ext w; dsimp [ω]; rw [normSq_cexp_mul, Real.log_exp]; ring
  rw [hσ_eq] at hres
  refine ⟨hres.1, fun z ↦ hres.2.2.2.2.2.1 z (Set.mem_univ z), fun z ↦ ?_⟩
  have hdh₂ : deriv h₂ z = ((b - a : ℝ) : ℂ) * Complex.exp (((b - a : ℝ) : ℂ) * z) := by
    have hd := (Complex.hasDerivAt_exp (((b - a : ℝ) : ℂ) * z)).comp z
      (by simpa using (hasDerivAt_id z).const_mul ((b - a : ℝ) : ℂ))
    simp only [Function.comp_def] at hd
    rw [hd.deriv]
    push_cast
    ring
  rw [hres.2.2.2.2.2.2 z (Set.mem_univ z), hdh₂]
  dsimp [ω]
  calc (2 : ℂ)⁻¹ * Complex.exp ((a : ℂ) * z) *
        (((b - a : ℝ) : ℂ) * Complex.exp (((b - a : ℝ) : ℂ) * z))
      = ((b - a : ℝ) : ℂ) / 2 *
          (Complex.exp ((a : ℂ) * z) * Complex.exp (((b - a : ℝ) : ℂ) * z)) := by ring
    _ = ((b - a : ℝ) : ℂ) / 2 * Complex.exp ((b : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

end SurfaceDefinition

/-! ### 2. Rational `2π L`-Periodicity and `D_{L |b|}` Dihedral Symmetry -/

section PeriodicityAndDihedral

/-- Periodicity multiplier `L = lcm(q₁, q₂) / gcd(p₁, p₂)` for rational parameters
`a = p₁ / q₁`, `b = p₂ / q₂`. -/
def periodicLength (p₁ p₂ : ℤ) (q₁ q₂ : ℕ) : ℝ :=
  (Nat.lcm q₁ q₂ : ℝ) / (Nat.gcd p₁.natAbs p₂.natAbs : ℝ)

lemma periodicLength_def (p₁ p₂ : ℤ) (q₁ q₂ : ℕ) :
    periodicLength p₁ p₂ q₁ q₂ =
      (Nat.lcm q₁ q₂ : ℝ) / (Nat.gcd p₁.natAbs p₂.natAbs : ℝ) := by rfl

/-- Exact dihedral symmetry order `k = L |b| = (lcm(q₁, q₂) / q₂) * (|p₂| / gcd(|p₁|, |p₂|))`. -/
def dihedralOrder (p₁ p₂ : ℤ) (q₁ q₂ : ℕ) : ℕ :=
  (Nat.lcm q₁ q₂ / q₂) * (p₂.natAbs / Nat.gcd p₁.natAbs p₂.natAbs)

lemma dihedralOrder_def (p₁ p₂ : ℤ) (q₁ q₂ : ℕ) :
    dihedralOrder p₁ p₂ q₁ q₂ =
      (Nat.lcm q₁ q₂ / q₂) * (p₂.natAbs / Nat.gcd p₁.natAbs p₂.natAbs) := by rfl

private lemma coprime_div_lcm {q₁ q₂ : ℕ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    Nat.Coprime (Nat.lcm q₁ q₂ / q₁) (Nat.lcm q₁ q₂ / q₂) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set M := Nat.lcm q₁ q₂
  set d := Nat.gcd (M / q₁) (M / q₂)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq₁ hq₂)
  have hq₁_dvd : q₁ ∣ M := Nat.dvd_lcm_left q₁ q₂
  have hq₂_dvd : q₂ ∣ M := Nat.dvd_lcm_right q₁ q₂
  have hd_dvd_M : d ∣ M := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hq₁_dvd)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _
    (Nat.div_pos (Nat.le_of_dvd hM_pos hq₁_dvd) (Nat.pos_of_ne_zero hq₁))
  have hq₁_div_d : q₁ ∣ M / d := by
    obtain ⟨u, hu⟩ := Nat.gcd_dvd_left (M / q₁) (M / q₂)
    have hM : q₁ * u * d = M := by
      calc q₁ * u * d = q₁ * (d * u) := by ring
        _ = q₁ * (M / q₁) := by rw [← hu]
        _ = M := Nat.mul_div_cancel' hq₁_dvd
    exact ⟨u, (Nat.eq_div_of_mul_eq_left hd_pos.ne' hM).symm⟩
  have hq₂_div_d : q₂ ∣ M / d := by
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right (M / q₁) (M / q₂)
    have hM : q₂ * v * d = M := by
      calc q₂ * v * d = q₂ * (d * v) := by ring
        _ = q₂ * (M / q₂) := by rw [← hv]
        _ = M := Nat.mul_div_cancel' hq₂_dvd
    exact ⟨v, (Nat.eq_div_of_mul_eq_left hd_pos.ne' hM).symm⟩
  have hM_dvd : M ∣ M / d := Nat.lcm_dvd hq₁_div_d hq₂_div_d
  have hle : M ≤ M / d := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hM_pos hd_dvd_M) hd_pos) hM_dvd
  have hd_le : d ≤ 1 := by
    by_contra hlt
    have hd2 : 1 < d := Nat.lt_of_not_le hlt
    exact absurd hle (not_le.mpr (Nat.div_lt_self hM_pos hd2))
  exact le_antisymm hd_le hd_pos

private lemma coprime_reduced_factors {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hp₁ : p₁ ≠ 0) (_hp₂ : p₂ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hcop₁ : Nat.Coprime p₁.natAbs q₁) (hcop₂ : Nat.Coprime p₂.natAbs q₂) :
    Nat.Coprime ((Nat.lcm q₁ q₂ / q₁) * (p₁.natAbs / Nat.gcd p₁.natAbs p₂.natAbs))
      ((Nat.lcm q₁ q₂ / q₂) * (p₂.natAbs / Nat.gcd p₁.natAbs p₂.natAbs)) := by
  set g := Nat.gcd p₁.natAbs p₂.natAbs
  set M := Nat.lcm q₁ q₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hp₁)
  have hcop_q : Nat.Coprime (M / q₁) (M / q₂) := coprime_div_lcm hq₁ hq₂
  have hcop_p : Nat.Coprime (p₁.natAbs / g) (p₂.natAbs / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hM₁_dvd : M / q₁ ∣ q₂ := by
    have hq₁_gcd_pos : 0 < Nat.gcd q₁ q₂ := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq₁)
    have hM₁_eq : M / q₁ = q₂ / Nat.gcd q₁ q₂ := by
      have hdiv := Nat.gcd_dvd_right q₁ q₂
      have h1 : q₁ * (M / q₁) = q₁ * (q₂ / Nat.gcd q₁ q₂) := by
        rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left q₁ q₂)]
        calc M = (Nat.gcd q₁ q₂ * M) / Nat.gcd q₁ q₂ :=
              (Nat.mul_div_cancel_left M hq₁_gcd_pos).symm
          _ = (q₁ * q₂) / Nat.gcd q₁ q₂ := by rw [Nat.gcd_mul_lcm]
          _ = q₁ * (q₂ / Nat.gcd q₁ q₂) := Nat.mul_div_assoc q₁ hdiv
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hq₁) h1
    rw [hM₁_eq]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q₁ q₂)
  have hM₂_dvd : M / q₂ ∣ q₁ := by
    have hq₂_gcd_pos : 0 < Nat.gcd q₁ q₂ := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq₁)
    have hdiv := Nat.gcd_dvd_left q₁ q₂
    have h1 : q₂ * (M / q₂) = q₂ * (q₁ / Nat.gcd q₁ q₂) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right q₁ q₂)]
      calc M = (Nat.gcd q₁ q₂ * M) / Nat.gcd q₁ q₂ :=
            (Nat.mul_div_cancel_left M hq₂_gcd_pos).symm
        _ = (q₁ * q₂) / Nat.gcd q₁ q₂ := by rw [Nat.gcd_mul_lcm]
        _ = (q₂ * q₁) / Nat.gcd q₁ q₂ := by rw [Nat.mul_comm q₁ q₂]
        _ = q₂ * (q₁ / Nat.gcd q₁ q₂) := Nat.mul_div_assoc q₂ hdiv
    rw [Nat.mul_left_cancel (Nat.pos_of_ne_zero hq₂) h1]
    exact Nat.div_dvd_of_dvd hdiv
  have hcop_pq₁ : Nat.Coprime (p₁.natAbs / g) (M / q₂) :=
    (hcop₁.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))).coprime_dvd_right hM₂_dvd
  have hcop_pq₂ : Nat.Coprime (M / q₁) (p₂.natAbs / g) :=
    (hcop₂.symm.coprime_dvd_left hM₁_dvd).coprime_dvd_right
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  exact (hcop_q.mul_right hcop_pq₂).mul_left (hcop_pq₁.mul_right hcop_p)

private lemma dihedralOrder_pos {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    1 ≤ dihedralOrder p₁ p₂ q₁ q₂ := by
  set g := Nat.gcd p₁.natAbs p₂.natAbs
  set M := Nat.lcm q₁ q₂
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq₁ hq₂)
  have h1 : 0 < M / q₂ :=
    Nat.div_pos (Nat.le_of_dvd hM_pos (Nat.dvd_lcm_right q₁ q₂)) (Nat.pos_of_ne_zero hq₂)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hp₁)
  have h2 : 0 < p₂.natAbs / g :=
    Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hp₂) (Nat.gcd_dvd_right _ _)) hg_pos
  exact Nat.mul_pos h1 h2

private lemma natAbs_cast_real (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rcases Int.natAbs_eq n with h | h
  · have h' : (n : ℝ) = ((n.natAbs : ℕ) : ℝ) := by
      calc (n : ℝ) = (((n.natAbs : ℕ) : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) h
        _ = ((n.natAbs : ℕ) : ℝ) := Int.cast_natCast _
    rw [h', abs_of_nonneg (Nat.cast_nonneg _)]
  · have h' : (n : ℝ) = -((n.natAbs : ℕ) : ℝ) := by
      have hc := congrArg (Int.cast (R := ℝ)) h
      rw [Int.cast_neg, Int.cast_natCast] at hc
      exact hc
    rw [h', abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma dihedralOrder_real_eq {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hp₁ : p₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (dihedralOrder p₁ p₂ q₁ q₂ : ℝ) =
      periodicLength p₁ p₂ q₁ q₂ * |((p₂ : ℝ) / (q₂ : ℝ))| := by
  set g := Nat.gcd p₁.natAbs p₂.natAbs
  set M := Nat.lcm q₁ q₂
  have hg_dvd : g ∣ p₂.natAbs := Nat.gcd_dvd_right _ _
  have hM_dvd : q₂ ∣ M := Nat.dvd_lcm_right q₁ q₂
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr hp₁)).ne'
  have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂
  rw [dihedralOrder_def, periodicLength_def, Nat.cast_mul]
  change ((M / q₂ : ℕ) : ℝ) * ((p₂.natAbs / g : ℕ) : ℝ) =
    ((M : ℝ) / (g : ℝ)) * |((p₂ : ℝ) / (q₂ : ℝ))|
  rw [Nat.cast_div hM_dvd hq₂_ne, Nat.cast_div hg_dvd hg_ne, abs_div,
    abs_of_nonneg (Nat.cast_nonneg q₂ : (0 : ℝ) ≤ (q₂ : ℝ)), natAbs_cast_real]
  ring

/-- **Periodicity of `singlyPeriodicSurface` (`spinorI3.tex` L1662–1670)**: for nonzero rational
parameters `a = p₁/q₁`, `b = p₂/q₂`, `singlyPeriodicSurface H a b` is `2π L`-periodic in `v`
for `L = lcm(q₁, q₂) / gcd(p₁, p₂)`. -/
theorem singlyPeriodicSurface_periodic (H : ℝ) {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (z : ℂ) :
    singlyPeriodicSurface H ((p₁ : ℝ) / q₁) ((p₂ : ℝ) / q₂)
        (z + I * (2 * Real.pi * periodicLength p₁ p₂ q₁ q₂)) =
      singlyPeriodicSurface H ((p₁ : ℝ) / q₁) ((p₂ : ℝ) / q₂) z := by
  set g := Nat.gcd p₁.natAbs p₂.natAbs
  set M := Nat.lcm q₁ q₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hp₁)
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁
  have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂
  have hM₁ : (q₁ : ℝ) * (M / q₁ : ℕ) = M := by
    dsimp [M]; rw [Nat.cast_div (Nat.dvd_lcm_left q₁ q₂) hq₁_ne]; field_simp [hq₁_ne]
  have hM₂ : (q₂ : ℝ) * (M / q₂ : ℕ) = M := by
    dsimp [M]; rw [Nat.cast_div (Nat.dvd_lcm_right q₁ q₂) hq₂_ne]; field_simp [hq₂_ne]
  have hg₁_dvd : (g : ℤ) ∣ p₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg₂_dvd : (g : ℤ) ∣ p₂ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  let m₁ : ℕ := M / q₁
  let m₂ : ℕ := M / q₂
  let k₁ : ℤ := p₁ / (g : ℤ)
  let k₂ : ℤ := p₂ / (g : ℤ)
  let n₁ : ℤ := (m₁ : ℤ) * k₁
  let n₂ : ℤ := (m₂ : ℤ) * k₂
  have ha_shift : ((p₁ : ℝ) / q₁) * (2 * Real.pi * periodicLength p₁ p₂ q₁ q₂) =
      (n₁ : ℝ) * (2 * Real.pi) := by
    have hp₁g : (k₁ : ℝ) * g = p₁ := by
      dsimp [k₁]; exact_mod_cast Int.ediv_mul_cancel hg₁_dvd
    have hq₁M : (m₁ : ℝ) * q₁ = M := by dsimp [m₁]; rw [mul_comm]; exact hM₁
    have hn₁ : (n₁ : ℝ) = (m₁ : ℝ) * (k₁ : ℝ) := by dsimp [n₁]; push_cast; rfl
    rw [periodicLength_def, hn₁]
    change ((p₁ : ℝ) / q₁) * (2 * Real.pi * ((M : ℝ) / g)) =
      (m₁ : ℝ) * (k₁ : ℝ) * (2 * Real.pi)
    calc ((p₁ : ℝ) / q₁) * (2 * Real.pi * ((M : ℝ) / g))
        = (((k₁ : ℝ) * g) / q₁) * (2 * Real.pi * (((m₁ : ℝ) * q₁) / g)) := by
          rw [hp₁g, hq₁M]
      _ = (m₁ : ℝ) * (k₁ : ℝ) * (2 * Real.pi) := by
          field_simp [hq₁_ne, hg_ne]
  have hb_shift : ((p₂ : ℝ) / q₂) * (2 * Real.pi * periodicLength p₁ p₂ q₁ q₂) =
      (n₂ : ℝ) * (2 * Real.pi) := by
    have hp₂g : (k₂ : ℝ) * g = p₂ := by
      dsimp [k₂]; exact_mod_cast Int.ediv_mul_cancel hg₂_dvd
    have hq₂M : (m₂ : ℝ) * q₂ = M := by dsimp [m₂]; rw [mul_comm]; exact hM₂
    have hn₂ : (n₂ : ℝ) = (m₂ : ℝ) * (k₂ : ℝ) := by dsimp [n₂]; push_cast; rfl
    rw [periodicLength_def, hn₂]
    change ((p₂ : ℝ) / q₂) * (2 * Real.pi * ((M : ℝ) / g)) =
      (m₂ : ℝ) * (k₂ : ℝ) * (2 * Real.pi)
    calc ((p₂ : ℝ) / q₂) * (2 * Real.pi * ((M : ℝ) / g))
        = (((k₂ : ℝ) * g) / q₂) * (2 * Real.pi * (((m₂ : ℝ) * q₂) / g)) := by
          rw [hp₂g, hq₂M]
      _ = (m₂ : ℝ) * (k₂ : ℝ) * (2 * Real.pi) := by
          field_simp [hq₂_ne, hg_ne]
  have ha_ne : ((p₁ : ℝ) / q₁) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hp₁) hq₁_ne
  have hb_ne : ((p₂ : ℝ) / q₂) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hp₂) hq₂_ne
  have hre : (z + I * (2 * Real.pi * periodicLength p₁ p₂ q₁ q₂)).re = z.re := by simp
  have him : (z + I * (2 * Real.pi * periodicLength p₁ p₂ q₁ q₂)).im =
      z.im + 2 * Real.pi * periodicLength p₁ p₂ q₁ q₂ := by simp
  ext i
  fin_cases i
  · rw [singlyPeriodicSurface_def, singlyPeriodicSurface_def, hre, him]
    dsimp
    rw [add_right_inj, div_left_inj₀ hb_ne]
    simp [mul_add, hb_shift]
  · rw [singlyPeriodicSurface_def, singlyPeriodicSurface_def, hre, him]
    dsimp
    rw [div_left_inj₀ ha_ne]
    simp [mul_add, ha_shift]
  · rw [singlyPeriodicSurface_def, singlyPeriodicSurface_def, hre, him]
    dsimp
    rw [div_left_inj₀ ha_ne]
    simp [mul_add, ha_shift]
  · rw [singlyPeriodicSurface_def, singlyPeriodicSurface_def, hre, him]
    dsimp
    rw [add_right_inj, div_left_inj₀ hb_ne]
    simp [mul_add, hb_shift]

private lemma isoRot_singlyPeriodicSurface_step (H a : ℝ) {b : ℝ} (hb : b ≠ 0) (z : ℂ) :
    ((LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin
        (isoRot (2 * Real.pi * a / b)) : O31) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
        (singlyPeriodicSurface H a b z) =
      singlyPeriodicSurface H a b (z + I * (2 * Real.pi / b)) := by
  rw [LinearMap.BilinForm.coe_specialIsometryToIsometry, isoRot_apply,
    singlyPeriodicSurface_def, singlyPeriodicSurface_def]
  have hre : (z + I * (2 * Real.pi / b)).re = z.re := by simp
  have him : (z + I * (2 * Real.pi / b)).im = z.im + 2 * Real.pi / b := by simp
  have ha_arg : a * (z.im + 2 * Real.pi / b) = a * z.im + 2 * Real.pi * a / b := by ring
  have hb_arg : b * (z.im + 2 * Real.pi / b) = b * z.im + (1 : ℤ) * (2 * Real.pi) := by
    field_simp [hb]; ring
  set w0 := H * Real.exp (2 * a * z.re) / (2 * a ^ 2) +
    Real.exp (b * z.re) * Real.cos (b * z.im) / b
  set w1 := Real.exp (a * z.re) * Real.cos (a * z.im) / a
  set w2 := Real.exp (a * z.re) * Real.sin (a * z.im) / a
  set θ := 2 * Real.pi * a / b
  have hc0 : ![w0, Real.cos θ * w1 - Real.sin θ * w2,
      Real.sin θ * w1 + Real.cos θ * w2, w0] 0 =
      ![H * Real.exp (2 * a * (z + I * (2 * Real.pi / b)).re) / (2 * a ^ 2) +
          Real.exp (b * (z + I * (2 * Real.pi / b)).re) *
            Real.cos (b * (z + I * (2 * Real.pi / b)).im) / b,
        Real.exp (a * (z + I * (2 * Real.pi / b)).re) *
          Real.cos (a * (z + I * (2 * Real.pi / b)).im) / a,
        Real.exp (a * (z + I * (2 * Real.pi / b)).re) *
          Real.sin (a * (z + I * (2 * Real.pi / b)).im) / a,
        H * Real.exp (2 * a * (z + I * (2 * Real.pi / b)).re) / (2 * a ^ 2) +
          Real.exp (b * (z + I * (2 * Real.pi / b)).re) *
            Real.cos (b * (z + I * (2 * Real.pi / b)).im) / b] 0 := by
    simp [w0, hre, him, hb_arg]
  have hc1 : ![w0, Real.cos θ * w1 - Real.sin θ * w2,
      Real.sin θ * w1 + Real.cos θ * w2, w0] 1 =
      ![H * Real.exp (2 * a * (z + I * (2 * Real.pi / b)).re) / (2 * a ^ 2) +
          Real.exp (b * (z + I * (2 * Real.pi / b)).re) *
            Real.cos (b * (z + I * (2 * Real.pi / b)).im) / b,
        Real.exp (a * (z + I * (2 * Real.pi / b)).re) *
          Real.cos (a * (z + I * (2 * Real.pi / b)).im) / a,
        Real.exp (a * (z + I * (2 * Real.pi / b)).re) *
          Real.sin (a * (z + I * (2 * Real.pi / b)).im) / a,
        H * Real.exp (2 * a * (z + I * (2 * Real.pi / b)).re) / (2 * a ^ 2) +
          Real.exp (b * (z + I * (2 * Real.pi / b)).re) *
            Real.cos (b * (z + I * (2 * Real.pi / b)).im) / b] 1 := by
    simp [w1, w2, θ, hre, him, ha_arg, Real.cos_add]; ring
  have hc2 : ![w0, Real.cos θ * w1 - Real.sin θ * w2,
      Real.sin θ * w1 + Real.cos θ * w2, w0] 2 =
      ![H * Real.exp (2 * a * (z + I * (2 * Real.pi / b)).re) / (2 * a ^ 2) +
          Real.exp (b * (z + I * (2 * Real.pi / b)).re) *
            Real.cos (b * (z + I * (2 * Real.pi / b)).im) / b,
        Real.exp (a * (z + I * (2 * Real.pi / b)).re) *
          Real.cos (a * (z + I * (2 * Real.pi / b)).im) / a,
        Real.exp (a * (z + I * (2 * Real.pi / b)).re) *
          Real.sin (a * (z + I * (2 * Real.pi / b)).im) / a,
        H * Real.exp (2 * a * (z + I * (2 * Real.pi / b)).re) / (2 * a ^ 2) +
          Real.exp (b * (z + I * (2 * Real.pi / b)).re) *
            Real.cos (b * (z + I * (2 * Real.pi / b)).im) / b] 2 := by
    simp [w1, w2, θ, hre, him, ha_arg, Real.sin_add]; ring
  have hc3 : ![w0, Real.cos θ * w1 - Real.sin θ * w2,
      Real.sin θ * w1 + Real.cos θ * w2, w0] 3 =
      ![H * Real.exp (2 * a * (z + I * (2 * Real.pi / b)).re) / (2 * a ^ 2) +
          Real.exp (b * (z + I * (2 * Real.pi / b)).re) *
            Real.cos (b * (z + I * (2 * Real.pi / b)).im) / b,
        Real.exp (a * (z + I * (2 * Real.pi / b)).re) *
          Real.cos (a * (z + I * (2 * Real.pi / b)).im) / a,
        Real.exp (a * (z + I * (2 * Real.pi / b)).re) *
          Real.sin (a * (z + I * (2 * Real.pi / b)).im) / a,
        H * Real.exp (2 * a * (z + I * (2 * Real.pi / b)).re) / (2 * a ^ 2) +
          Real.exp (b * (z + I * (2 * Real.pi / b)).re) *
            Real.cos (b * (z + I * (2 * Real.pi / b)).im) / b] 3 := by
    simp [w0, hre, him, hb_arg]
  ext i; fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

private lemma isoReflect_singlyPeriodicSurface (H a b : ℝ) (z : ℂ) :
    (isoReflect : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (singlyPeriodicSurface H a b z) =
      singlyPeriodicSurface H a b (star z) := by
  rw [isoReflect_apply]
  ext i
  fin_cases i
  · simp [singlyPeriodicSurface_def, Real.cos_neg]
  · simp [singlyPeriodicSurface_def, Real.cos_neg]
  · simp [singlyPeriodicSurface_def, Real.sin_neg, neg_div]
  · simp [singlyPeriodicSurface_def, Real.cos_neg]

private lemma image_range_eq_of_act {f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)}
    {x : ℂ → Fin 4 → ℝ} (h1 : ∀ z : ℂ, ∃ w : ℂ, f (x z) = x w)
    (h2 : ∀ w : ℂ, ∃ z : ℂ, f (x z) = x w) :
    f '' Set.range x = Set.range x := by
  ext y
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := h1 z
    exact ⟨w, hw.symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨z, hz⟩ := h2 w
    exact ⟨x z, ⟨z, rfl⟩, hz⟩

/-- **Dihedral symmetry $D_{L |b|}$ (`spinorI3.tex` L1671)**: for rational `a = p₁/q₁` and
`b = p₂/q₂` in lowest terms, let `k := dihedralOrder p₁ p₂ q₁ q₂ = L |b|`. Then `1 ≤ k`,
`(k : ℝ) = periodicLength p₁ p₂ q₁ q₂ * |b|`, and `DihedralGroup k` embeds injectively into
`fullOriginIsometriesI ⊆ O(3, 1)` as exact isometries preserving the range of
`singlyPeriodicSurface H a b`. -/
theorem singlyPeriodicSurface_dihedral_symmetry (H : ℝ) {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hcop₁ : Nat.Coprime p₁.natAbs q₁) (hcop₂ : Nat.Coprime p₂.natAbs q₂) :
    let a : ℝ := (p₁ : ℝ) / q₁
    let b : ℝ := (p₂ : ℝ) / q₂
    let k : ℕ := dihedralOrder p₁ p₂ q₁ q₂
    1 ≤ k ∧ (k : ℝ) = periodicLength p₁ p₂ q₁ q₂ * |b| ∧
      ∃ φ : DihedralGroup k →* O31,
        Function.Injective φ ∧
        (∀ g : DihedralGroup k, φ g ∈ fullOriginIsometriesI) ∧
        (∀ g : DihedralGroup k,
          ((φ g : O31) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' Set.range (singlyPeriodicSurface H a b) =
            Set.range (singlyPeriodicSurface H a b)) := by
  intro a b k
  have hk_pos : 1 ≤ k := dihedralOrder_pos hp₁ hp₂ hq₁ hq₂
  have hk_real : (k : ℝ) = periodicLength p₁ p₂ q₁ q₂ * |b| :=
    dihedralOrder_real_eq hp₁ hq₂
  let r₀ : SO31 := isoRot (2 * Real.pi * a / b)
  let r : O31 := LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin r₀
  let s : O31 := isoReflect
  let t : O31 := s * r
  have hs_sq : s * s = 1 := isoReflect_mul_self
  have hs_ne : s ≠ 1 := isoReflect_ne_one
  have hst_eq : s * t = r := by dsimp [t]; rw [← mul_assoc, hs_sq, one_mul]
  have ht_sq : t * t = 1 := by
    dsimp [t, r, r₀]
    calc (s * LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin
            (isoRot (2 * Real.pi * a / b))) *
          (s * LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin
            (isoRot (2 * Real.pi * a / b)))
        = (s * LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin
            (isoRot (2 * Real.pi * a / b)) * s) *
          LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin
            (isoRot (2 * Real.pi * a / b)) := by simp [mul_assoc]
      _ = LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin
            (isoRot (-(2 * Real.pi * a / b))) *
          LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin
            (isoRot (2 * Real.pi * a / b)) := by rw [isoReflect_conj_isoRot]
      _ = LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin
            (isoRot (-(2 * Real.pi * a / b)) * isoRot (2 * Real.pi * a / b)) := by
          rw [← map_mul]
      _ = 1 := by rw [← isoRot_add, neg_add_cancel, isoRot_zero, map_one]
  have ht_det : (LinearEquiv.det (t : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : ℝ) = -1 := by
    have ht_coe : (t : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) =
        (s : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) *
          (r₀ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) := by
      dsimp [t, r, s]
      rw [LinearMap.BilinForm.coe_specialIsometryToIsometry]
    rw [ht_coe, map_mul, Units.val_mul, det_isoReflect,
      LinearMap.BilinForm.det_coe_specialIsometryGroup, Units.val_one, mul_one]
  have ht_ne : t ≠ 1 := by
    intro h
    have hd := congrArg (fun A : O31 ↦
      (LinearEquiv.det (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : ℝ)) h
    rw [ht_det, OneMemClass.coe_one, map_one, Units.val_one] at hd
    norm_num at hd
  have hord : orderOf (s * t) = k := by
    rw [hst_eq]
    set g := Nat.gcd p₁.natAbs p₂.natAbs
    set M := Nat.lcm q₁ q₂
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hp₁)
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁
    have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂
    let m : ℕ := (M / q₁) * (p₁.natAbs / g)
    have hcop_mk : Nat.Coprime m k := coprime_reduced_factors hp₁ hp₂ hq₁ hq₂ hcop₁ hcop₂
    have hM₁_eq : ((M / q₁ : ℕ) : ℝ) * q₁ = M := by
      dsimp [M]; rw [Nat.cast_div (Nat.dvd_lcm_left q₁ q₂) hq₁_ne]; field_simp [hq₁_ne]
    have hM₂_eq : ((M / q₂ : ℕ) : ℝ) * q₂ = M := by
      dsimp [M]; rw [Nat.cast_div (Nat.dvd_lcm_right q₁ q₂) hq₂_ne]; field_simp [hq₂_ne]
    have hg₁_eq : ((p₁.natAbs / g : ℕ) : ℝ) * g = |(p₁ : ℝ)| := by
      dsimp [g]; rw [Nat.cast_div (Nat.gcd_dvd_left _ _) hg_ne, natAbs_cast_real]
      field_simp [hg_ne]
    have hg₂_eq : ((p₂.natAbs / g : ℕ) : ℝ) * g = |(p₂ : ℝ)| := by
      dsimp [g]; rw [Nat.cast_div (Nat.gcd_dvd_right _ _) hg_ne, natAbs_cast_real]
      field_simp [hg_ne]
    have hratio : |a / b| = (m : ℝ) / (k : ℝ) := by
      dsimp [a, b]
      rw [abs_div, abs_div, abs_div,
        abs_of_nonneg (Nat.cast_nonneg q₁ : (0 : ℝ) ≤ (q₁ : ℝ)),
        abs_of_nonneg (Nat.cast_nonneg q₂ : (0 : ℝ) ≤ (q₂ : ℝ))]
      have hratio_q : (q₂ : ℝ) / q₁ = ((M / q₁ : ℕ) : ℝ) / ((M / q₂ : ℕ) : ℝ) := by
        have h2 : (M / q₂ : ℕ) ≠ 0 := Nat.ne_of_gt <|
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq₁ hq₂))
            (Nat.dvd_lcm_right q₁ q₂)) (Nat.pos_of_ne_zero hq₂)
        have h2r : ((M / q₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2
        rw [div_eq_div_iff hq₁_ne h2r]
        calc (q₂ : ℝ) * ((M / q₂ : ℕ) : ℝ) = M := by rw [mul_comm]; exact hM₂_eq
          _ = ((M / q₁ : ℕ) : ℝ) * q₁ := hM₁_eq.symm
      rw [show (|(p₁ : ℝ)| / q₁) / (|(p₂ : ℝ)| / q₂) =
            (|(p₁ : ℝ)| / |(p₂ : ℝ)|) * (q₂ / q₁) by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring,
        hratio_q, ← hg₁_eq, ← hg₂_eq]
      have hm_real : (m : ℝ) = ((M / q₁ : ℕ) : ℝ) * ((p₁.natAbs / g : ℕ) : ℝ) := by
        dsimp [m]; rw [Nat.cast_mul]
      have hk_real' : (k : ℝ) = ((M / q₂ : ℕ) : ℝ) * ((p₂.natAbs / g : ℕ) : ℝ) := by
        dsimp [k, dihedralOrder]; rw [Nat.cast_mul]
      rw [hm_real, hk_real']
      have hp₂g_ne : ((p₂.natAbs / g : ℕ) : ℝ) ≠ 0 := by
        have : 0 < p₂.natAbs / g :=
          Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hp₂) (Nat.gcd_dvd_right _ _)) hg_pos
        exact Nat.cast_ne_zero.mpr this.ne'
      have hmq_ne : ((M / q₂ : ℕ) : ℝ) ≠ 0 := by
        have : 0 < M / q₂ :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq₁ hq₂))
            (Nat.dvd_lcm_right q₁ q₂)) (Nat.pos_of_ne_zero hq₂)
        exact Nat.cast_ne_zero.mpr this.ne'
      field_simp [hg_ne, hp₂g_ne, hmq_ne]
    have hpow_eq_one_iff : ∀ n : ℕ, r ^ n = 1 ↔ k ∣ n := fun n ↦ by
      have hinj := LinearMap.BilinForm.specialIsometryToIsometry_injective (B := minkowskiBilin)
      rw [show r ^ n = LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin (r₀ ^ n) from
        by simp [r], ← map_one (LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin),
        hinj.eq_iff]
      dsimp [r₀]
      rw [isoRot_pow, isoRot_eq_one_iff]
      constructor
      · rintro ⟨j, hj⟩
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        have hj' : (n : ℝ) * (a / b) = j := by
          apply mul_right_cancel₀ hpi
          linear_combination hj
        have habs : (n : ℝ) * |a / b| = (j.natAbs : ℝ) := by
          rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)), ← abs_mul, hj',
            natAbs_cast_real]
        rw [hratio] at habs
        have hnat : n * m = j.natAbs * k := by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmul := congrArg (· * (k : ℝ)) habs
          rw [mul_assoc, div_mul_cancel₀ _ hk_ne] at hmul
          exact_mod_cast hmul
        have hdvd : k ∣ n * m := ⟨j.natAbs, by linarith⟩
        exact hcop_mk.symm.dvd_of_dvd_mul_right hdvd
      · rintro ⟨c, rfl⟩
        have hab_cases : a / b = (m : ℝ) / k ∨ a / b = -((m : ℝ) / k) :=
          (abs_eq (by positivity : (0 : ℝ) ≤ (m : ℝ) / k)).mp hratio
        rcases hab_cases with hab | hab
        · refine ⟨(c * m : ℕ), ?_⟩
          push_cast
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show (k * c : ℝ) * (2 * Real.pi * a / b) =
              (k * c : ℝ) * (a / b) * (2 * Real.pi) by ring, hab]
          field_simp [hk_ne]
        · refine ⟨-((c * m : ℕ) : ℤ), ?_⟩
          push_cast
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show (k * c : ℝ) * (2 * Real.pi * a / b) =
              (k * c : ℝ) * (a / b) * (2 * Real.pi) by ring, hab]
          field_simp [hk_ne]
    exact (orderOf_eq_iff hk_pos).mpr ⟨(hpow_eq_one_iff k).mpr dvd_rfl, fun n hn hlt ↦
      fun h1 ↦ absurd (Nat.le_of_dvd hlt ((hpow_eq_one_iff n).mp h1)) (not_le.mpr hn)⟩
  let φ : DihedralGroup k →* O31 := dihedralHom hs_sq ht_sq (hord ▸ pow_orderOf_eq_one (s * t))
  have hφ_inj : Function.Injective φ := dihedralHom_injective hs_sq ht_sq hs_ne ht_ne hord
  have hr_mem : r ∈ fullOriginIsometriesI :=
    (specialIsometryToIsometry_mem_fullOriginIsometriesI_iff r₀).mpr
      (isoRot_mem_originIsometriesI _)
  have hs_mem : s ∈ fullOriginIsometriesI := isoReflect_mem_fullOriginIsometriesI
  have ht_mem : t ∈ fullOriginIsometriesI := fullOriginIsometriesI.mul_mem hs_mem hr_mem
  have hφ_mem : ∀ g : DihedralGroup k, φ g ∈ fullOriginIsometriesI := fun g ↦ by
    have hmem : φ g ∈ φ.range := ⟨g, rfl⟩
    rw [range_dihedralHom] at hmem
    have hle : Subgroup.closure ({s, t} : Set O31) ≤ fullOriginIsometriesI := by
      rw [Subgroup.closure_le]
      exact Set.pair_subset hs_mem ht_mem
    exact hle hmem
  have hb_ne : b ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hp₂) (Nat.cast_ne_zero.mpr hq₂)
  have hstab_s : (s : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' Set.range (singlyPeriodicSurface H a b) =
      Set.range (singlyPeriodicSurface H a b) :=
    image_range_eq_of_act (fun z ↦ ⟨star z, isoReflect_singlyPeriodicSurface H a b z⟩)
      (fun w ↦ ⟨star w, by rw [isoReflect_singlyPeriodicSurface, star_star]⟩)
  have hstab_r : (r : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' Set.range (singlyPeriodicSurface H a b) =
      Set.range (singlyPeriodicSurface H a b) :=
    image_range_eq_of_act (fun z ↦ ⟨z + I * (2 * Real.pi / b),
        isoRot_singlyPeriodicSurface_step H a hb_ne z⟩)
      (fun w ↦ ⟨w - I * (2 * Real.pi / b), by
        rw [isoRot_singlyPeriodicSurface_step H a hb_ne, sub_add_cancel]⟩)
  have hstab_t : (t : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' Set.range (singlyPeriodicSurface H a b) =
      Set.range (singlyPeriodicSurface H a b) := by
    have hcomp : ((t : O31) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) =
        (s : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) *
          (r : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) := rfl
    rw [hcomp]
    change (⇑(s : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ∘
        ⇑(r : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))) '' Set.range (singlyPeriodicSurface H a b) =
      Set.range (singlyPeriodicSurface H a b)
    rw [Set.image_comp, hstab_r, hstab_s]
  let stab : Subgroup O31 :=
    { carrier := {A : O31 | (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ''
        Set.range (singlyPeriodicSurface H a b) = Set.range (singlyPeriodicSurface H a b)}
      one_mem' := by simp
      mul_mem' := fun {A B} hA hB ↦ by
        change (⇑(A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ∘
            ⇑(B : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))) '' Set.range (singlyPeriodicSurface H a b) =
          Set.range (singlyPeriodicSurface H a b)
        rw [Set.image_comp, hB, hA]
      inv_mem' := fun {A} hA ↦ by
        change ((A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm) ''
            Set.range (singlyPeriodicSurface H a b) =
          Set.range (singlyPeriodicSurface H a b)
        conv_lhs => rw [← hA]
        rw [← Set.image_comp, show ⇑(A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm ∘
            ⇑(A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) = id from
          funext (A : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).symm_apply_apply, Set.image_id] }
  have hφ_stab : ∀ g : DihedralGroup k,
      ((φ g : O31) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' Set.range (singlyPeriodicSurface H a b) =
        Set.range (singlyPeriodicSurface H a b) := fun g ↦ by
    have hmem : φ g ∈ φ.range := ⟨g, rfl⟩
    rw [range_dihedralHom] at hmem
    have hle : Subgroup.closure ({s, t} : Set O31) ≤ stab := by
      rw [Subgroup.closure_le]
      exact Set.pair_subset hstab_s hstab_t
    exact hle hmem
  exact ⟨hk_pos, hk_real, φ, hφ_inj, hφ_mem, hφ_stab⟩

end PeriodicityAndDihedral

/-! ### 3. Concrete Figure 9 Examples (`a = 1, b = -3`; `a = 2, b = 8/3`; `a = 1/3, b = 4/3`) -/

section Figure9Examples

/-- Figure 9 (left): `a = 1`, `b = -3` gives `L = 1`, `2π`-periodicity, and `D₃` symmetry. -/
theorem figure9_a1_bm3_dihedral (H : ℝ) :
    periodicLength 1 (-3) 1 1 = 1 ∧
      dihedralOrder 1 (-3) 1 1 = 3 ∧
      (∀ z : ℂ, singlyPeriodicSurface H 1 (-3) (z + I * (2 * Real.pi)) =
        singlyPeriodicSurface H 1 (-3) z) ∧
      ∃ φ : DihedralGroup 3 →* O31,
        Function.Injective φ ∧
        (∀ g : DihedralGroup 3, φ g ∈ fullOriginIsometriesI) ∧
        (∀ g : DihedralGroup 3,
          ((φ g : O31) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ''
              Set.range (singlyPeriodicSurface H 1 (-3)) =
            Set.range (singlyPeriodicSurface H 1 (-3))) := by
  have hL : periodicLength 1 (-3) 1 1 = 1 := by simp [periodicLength_def]
  have hk : dihedralOrder 1 (-3) 1 1 = 3 := by decide
  have hsym := singlyPeriodicSurface_dihedral_symmetry H
    (p₁ := 1) (p₂ := -3) (q₁ := 1) (q₂ := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [show ((1 : ℤ) : ℝ) / (1 : ℕ) = (1 : ℝ) by norm_num,
    show ((-3 : ℤ) : ℝ) / (1 : ℕ) = (-3 : ℝ) by norm_num, hk] at hsym
  refine ⟨hL, hk, fun z ↦ ?_, hsym.2.2⟩
  simpa [hL] using singlyPeriodicSurface_periodic H (p₁ := 1) (p₂ := -3) (q₁ := 1) (q₂ := 1)
    (by decide) (by decide) (by decide) (by decide) z

/-- Figure 9 (middle): `a = 2`, `b = 8/3` gives `L = 3/2`, `3π`-periodicity, and `D₄` symmetry. -/
theorem figure9_a2_b83_dihedral (H : ℝ) :
    periodicLength 2 8 1 3 = 3 / 2 ∧
      dihedralOrder 2 8 1 3 = 4 ∧
      (∀ z : ℂ, singlyPeriodicSurface H 2 (8 / 3) (z + I * (3 * Real.pi)) =
        singlyPeriodicSurface H 2 (8 / 3) z) ∧
      ∃ φ : DihedralGroup 4 →* O31,
        Function.Injective φ ∧
        (∀ g : DihedralGroup 4, φ g ∈ fullOriginIsometriesI) ∧
        (∀ g : DihedralGroup 4,
          ((φ g : O31) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ''
              Set.range (singlyPeriodicSurface H 2 (8 / 3)) =
            Set.range (singlyPeriodicSurface H 2 (8 / 3))) := by
  have hL : periodicLength 2 8 1 3 = 3 / 2 := by
    rw [periodicLength_def]; norm_num
  have hk : dihedralOrder 2 8 1 3 = 4 := by decide
  have hsym := singlyPeriodicSurface_dihedral_symmetry H
    (p₁ := 2) (p₂ := 8) (q₁ := 1) (q₂ := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [show ((2 : ℤ) : ℝ) / (1 : ℕ) = (2 : ℝ) by norm_num,
    show ((8 : ℤ) : ℝ) / (3 : ℕ) = (8 / 3 : ℝ) by norm_num, hk] at hsym
  refine ⟨hL, hk, fun z ↦ ?_, hsym.2.2⟩
  have hp := singlyPeriodicSurface_periodic H (p₁ := 2) (p₂ := 8) (q₁ := 1) (q₂ := 3)
    (by decide) (by decide) (by decide) (by decide) z
  rw [hL] at hp
  rw [show ((2 : ℤ) : ℝ) / (1 : ℕ) = (2 : ℝ) by norm_num,
    show ((8 : ℤ) : ℝ) / (3 : ℕ) = (8 / 3 : ℝ) by norm_num] at hp
  rw [show z + I * (3 * (Real.pi : ℂ)) = z + I * (2 * (Real.pi : ℂ) * ((3 / 2 : ℝ) : ℂ)) by
    push_cast; ring]
  exact hp

/-- Figure 9 (right): `a = 1/3`, `b = 4/3` gives `L = 3`, `6π`-periodicity, and `D₄` symmetry. -/
theorem figure9_a13_b43_dihedral (H : ℝ) :
    periodicLength 1 4 3 3 = 3 ∧
      dihedralOrder 1 4 3 3 = 4 ∧
      (∀ z : ℂ, singlyPeriodicSurface H (1 / 3) (4 / 3) (z + I * (6 * Real.pi)) =
        singlyPeriodicSurface H (1 / 3) (4 / 3) z) ∧
      ∃ φ : DihedralGroup 4 →* O31,
        Function.Injective φ ∧
        (∀ g : DihedralGroup 4, φ g ∈ fullOriginIsometriesI) ∧
        (∀ g : DihedralGroup 4,
          ((φ g : O31) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ''
              Set.range (singlyPeriodicSurface H (1 / 3) (4 / 3)) =
            Set.range (singlyPeriodicSurface H (1 / 3) (4 / 3))) := by
  have hL : periodicLength 1 4 3 3 = 3 := by
    rw [periodicLength_def]; norm_num
  have hk : dihedralOrder 1 4 3 3 = 4 := by decide
  have hsym := singlyPeriodicSurface_dihedral_symmetry H
    (p₁ := 1) (p₂ := 4) (q₁ := 3) (q₂ := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [show ((1 : ℤ) : ℝ) / (3 : ℕ) = (1 / 3 : ℝ) by norm_num,
    show ((4 : ℤ) : ℝ) / (3 : ℕ) = (4 / 3 : ℝ) by norm_num, hk] at hsym
  refine ⟨hL, hk, fun z ↦ ?_, hsym.2.2⟩
  have hp := singlyPeriodicSurface_periodic H (p₁ := 1) (p₂ := 4) (q₁ := 3) (q₂ := 3)
    (by decide) (by decide) (by decide) (by decide) z
  rw [hL] at hp
  rw [show ((1 : ℤ) : ℝ) / (3 : ℕ) = (1 / 3 : ℝ) by norm_num,
    show ((4 : ℤ) : ℝ) / (3 : ℕ) = (4 / 3 : ℝ) by norm_num] at hp
  rw [show z + I * (6 * (Real.pi : ℂ)) = z + I * (2 * (Real.pi : ℂ) * ((3 : ℝ) : ℂ)) by
    push_cast; ring]
  exact hp

end Figure9Examples

end

end

end Papers.arxiv_2303_13677
