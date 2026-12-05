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
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.KenmotsuRepresentation
public import Papers.arxiv_2303_13677.LaguerreExtras
public import Papers.arxiv_2303_13677.SpinorRepresentation
public import Papers.arxiv_2303_13677.SurfaceTheory
public import Papers.arxiv_2303_13677.WirtingerCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Explicit Constant Mean Curvature Examples via Kenmotsu Representation

This module formalizes the first three families of explicit cmc surfaces in Section 3.5 of
`spinorI3.tex` (`arXiv:2303.13677`):

- **Spheres**: explicit Kenmotsu family `sphereSurface H` (`ω = exp z`, `h₂ = 0`, `h₁ = H exp z`),
  the general formula `generalSphereSurface H h₁` (`generalSphereSurface_properties`), and the
  general `h₂ = 0` classification `generalSphereSurface_classification` on connected open `U`
  proving every `C²` map `x : U → I³` with `x_z = (1/2) kenmotsuIntegrand h₁ 0 ω` (`H ≠ 0`,
  `dh₁ = H ω`) has `meanCurv = H`, `hopfCoeff = 0`, and equals `c + generalSphereSurface H h₁`
  for some `c ∈ I³`, hence lies on `orientedSphereI (c + (1 / H) • complementaryNullI)`.
- **Cylinders**: `cylinderSurface H` (`ω = 1`, `h₂ = H z`, `h₁ = H z`) with `σ = 0`,
  `meanCurv = H`, and `hopfCoeff = H / 2`.
- **Delaunay-type surfaces**: `delaunaySurface H a` (`ω = exp z`, `h₁ = H exp z`, `h₂ = a exp (-z)`)
  with `meanCurv = H`, `hopfCoeff = -a / 2`, and rotational invariance under `isoRot θ`.
-/

namespace Papers.arxiv_2303_13677

public section

noncomputable section

open Complex PseudoEuclidean TauCeti

/-! ### 1. Differential Helpers for Explicit Coordinate Surfaces -/

section ExampleHelpers

private lemma hasFDerivAt_re_part {f : ℝ → ℝ} {f' : ℝ} {z : ℂ}
    (hf : HasDerivAt f f' z.re) :
    HasFDerivAt (fun w : ℂ ↦ f w.re) (f' • Complex.reCLM) z := by
  convert hf.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  simp

private lemma hasFDerivAt_im_part {f : ℝ → ℝ} {f' : ℝ} {z : ℂ}
    (hf : HasDerivAt f f' z.im) :
    HasFDerivAt (fun w : ℂ ↦ f w.im) (f' • Complex.imCLM) z := by
  convert hf.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  simp

private lemma hasFDerivAt_exp_re_mul_cos_im (a : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re) * Real.cos (a * w.im))
      ((a * Real.exp (a * z.re) * Real.cos (a * z.im)) • Complex.reCLM +
        (-a * Real.exp (a * z.re) * Real.sin (a * z.im)) • Complex.imCLM) z := by
  have he : HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re))
      ((Real.exp (a * z.re) * a) • Complex.reCLM) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (Real.exp (a * z.re) * a) z.re := by
      simpa using ((hasDerivAt_id z.re).const_mul a).exp
    exact hasFDerivAt_re_part hd
  have hc : HasFDerivAt (fun w : ℂ ↦ Real.cos (a * w.im))
      ((-Real.sin (a * z.im) * a) • Complex.imCLM) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-Real.sin (a * z.im) * a) z.im := by
      simpa [neg_mul] using ((hasDerivAt_id z.im).const_mul a).cos
    exact hasFDerivAt_im_part hd
  convert he.mul hc using 1
  ext v
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_exp_re_mul_sin_im (a : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re) * Real.sin (a * w.im))
      ((a * Real.exp (a * z.re) * Real.sin (a * z.im)) • Complex.reCLM +
        (a * Real.exp (a * z.re) * Real.cos (a * z.im)) • Complex.imCLM) z := by
  have he : HasFDerivAt (fun w : ℂ ↦ Real.exp (a * w.re))
      ((Real.exp (a * z.re) * a) • Complex.reCLM) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (Real.exp (a * z.re) * a) z.re := by
      simpa using ((hasDerivAt_id z.re).const_mul a).exp
    exact hasFDerivAt_re_part hd
  have hs : HasFDerivAt (fun w : ℂ ↦ Real.sin (a * w.im))
      ((Real.cos (a * z.im) * a) • Complex.imCLM) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * z.im) * a) z.im := by
      simpa using ((hasDerivAt_id z.im).const_mul a).sin
    exact hasFDerivAt_im_part hd
  convert he.mul hs using 1
  ext v
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma contDiff_exp_re_mul_cos_im (a : ℝ) :
    ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp (a * w.re) * Real.cos (a * w.im)) :=
  (Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul Complex.imCLM.contDiff)) |>.of_le le_top

private lemma contDiff_exp_re_mul_sin_im (a : ℝ) :
    ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp (a * w.re) * Real.sin (a * w.im)) :=
  (Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul Complex.imCLM.contDiff)) |>.of_le le_top

private lemma cexp_eq_mul_cos_sin (z : ℂ) :
    Complex.exp z = (Real.exp z.re : ℂ) * ((Real.cos z.im : ℂ) + I * (Real.sin z.im : ℂ)) := by
  conv_lhs =>
    rw [← Complex.re_add_im z, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  ring

private lemma normSq_cexp_eq (z : ℂ) : Complex.normSq (Complex.exp z) = Real.exp (2 * z.re) := by
  rw [Complex.normSq_apply]
  simp only [Complex.exp_re, Complex.exp_im]
  calc (Real.exp z.re * Real.cos z.im) * (Real.exp z.re * Real.cos z.im) +
        (Real.exp z.re * Real.sin z.im) * (Real.exp z.re * Real.sin z.im)
      = Real.exp z.re * Real.exp z.re * (Real.cos z.im ^ 2 + Real.sin z.im ^ 2) := by ring
    _ = Real.exp (2 * z.re) := by rw [Real.cos_sq_add_sin_sq, mul_one, ← Real.exp_add, ← two_mul]

private lemma normSq_cexp_mul_eq (a : ℝ) (z : ℂ) :
    Complex.normSq (Complex.exp ((a : ℂ) * z)) = Real.exp (2 * a * z.re) := by
  rw [normSq_cexp_eq]
  simp [mul_assoc]

end ExampleHelpers

/-! ### 2. Explicit Spheres and General `h₂ = 0` Spheres -/

section Spheres

/-- Explicit cmc `H` sphere parametrization `((H/2) e^{2u}, e^u cos v, e^u sin v, (H/2) e^{2u})`
obtained from Kenmotsu data `ω = e^z dz`, `h₂ = 0`, `h₁ = H e^z`. -/
def sphereSurface (H : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![H / 2 * Real.exp (2 * z.re),
    Real.exp z.re * Real.cos z.im,
    Real.exp z.re * Real.sin z.im,
    H / 2 * Real.exp (2 * z.re)]

lemma sphereSurface_def (H : ℝ) (z : ℂ) :
    sphereSurface H z =
      ![H / 2 * Real.exp (2 * z.re),
        Real.exp z.re * Real.cos z.im,
        Real.exp z.re * Real.sin z.im,
        H / 2 * Real.exp (2 * z.re)] := by rfl

theorem sphereSurface_mem_isotropicSpace (H : ℝ) (z : ℂ) :
    sphereSurface H z ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord]; rfl

theorem sphereSurface_mem_orientedSphereI {H : ℝ} (hH : H ≠ 0) (z : ℂ) :
    sphereSurface H z ∈ orientedSphereI ((1 / H) • complementaryNullI) := by
  rw [show (1 / H) • complementaryNullI = 0 + (1 / H) • complementaryNullI by rw [zero_add],
    mem_orientedSphereI_center_radius_iff isotropicSpaceSubmodule.zero_mem (1 / H)]
  refine ⟨sphereSurface_mem_isotropicSpace H z, ?_⟩
  simp only [sphereSurface_def, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc (Real.exp z.re * Real.cos z.im) ^ 2 + (Real.exp z.re * Real.sin z.im) ^ 2
      = Real.exp z.re ^ 2 * (Real.cos z.im ^ 2 + Real.sin z.im ^ 2) := by ring
    _ = Real.exp (2 * z.re) := by
        rw [Real.cos_sq_add_sin_sq, mul_one, sq, ← Real.exp_add, ← two_mul]
    _ = 2 * (1 / H) * (H / 2 * Real.exp (2 * z.re)) := by field_simp [hH]

theorem contDiffOn_sphereSurface (H : ℝ) (U : Set ℂ) : ContDiffOn ℝ 2 (sphereSurface H) U := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have h0 : ContDiff ℝ 2 (fun w : ℂ ↦ H / 2 * Real.exp (2 * w.re)) :=
    (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul Complex.reCLM.contDiff))).of_le le_top
  have h1 : ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp w.re * Real.cos w.im) := by
    simpa using contDiff_exp_re_mul_cos_im 1
  have h2 : ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp w.re * Real.sin w.im) := by
    simpa using contDiff_exp_re_mul_sin_im 1
  fin_cases i
  · exact h0.contDiffOn
  · exact h1.contDiffOn
  · exact h2.contDiffOn
  · exact h0.contDiffOn

theorem xZ_sphereSurface (H : ℝ) (z : ℂ) :
    xZ (sphereSurface H) z =
      (2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w) 0 Complex.exp z := by
  have h0_deriv : HasDerivAt (fun t : ℝ ↦ H / 2 * Real.exp (2 * t))
      (H * Real.exp (2 * z.re)) z.re := by
    have hd := ((hasDerivAt_id z.re).const_mul 2).exp.const_mul (H / 2)
    refine hd.congr_deriv ?_
    dsimp; ring
  have h0_fd : HasFDerivAt (fun w : ℂ ↦ H / 2 * Real.exp (2 * w.re))
      ((H * Real.exp (2 * z.re)) • Complex.reCLM) z := hasFDerivAt_re_part h0_deriv
  have h1_fd := hasFDerivAt_exp_re_mul_cos_im 1 z
  have h2_fd := hasFDerivAt_exp_re_mul_sin_im 1 z
  have hxd : DifferentiableAt ℝ (sphereSurface H) z :=
    ((contDiffOn_sphereSurface H Set.univ).differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_univ (Set.mem_univ z))
  have hprod_z : (starRingEnd ℂ) ((H : ℂ) * Complex.exp z) * Complex.exp z =
      ((H * Real.exp (2 * z.re) : ℝ) : ℂ) := by
    calc (starRingEnd ℂ) ((H : ℂ) * Complex.exp z) * Complex.exp z
        = (H : ℂ) * ((starRingEnd ℂ) (Complex.exp z) * Complex.exp z) := by
          simp [Complex.conj_ofReal]; ring
      _ = ((H * Real.exp (2 * z.re) : ℝ) : ℂ) := by
          rw [← Complex.normSq_eq_conj_mul_self, normSq_cexp_eq]; push_cast; ring
  have h0 : xZ (sphereSurface H) z 0 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w) 0 Complex.exp z) 0 := by
    rw [xZ_apply (sphereSurface H) hxd 0, ← fderiv_pi_apply (sphereSurface H) hxd 1 0,
      ← fderiv_pi_apply (sphereSurface H) hxd Complex.I 0]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, Pi.zero_apply, add_zero]
    dsimp [sphereSurface]
    rw [h0_fd.fderiv, hprod_z]
    simp
  have h1 : xZ (sphereSurface H) z 1 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w) 0 Complex.exp z) 1 := by
    rw [xZ_apply (sphereSurface H) hxd 1, ← fderiv_pi_apply (sphereSurface H) hxd 1 1,
      ← fderiv_pi_apply (sphereSurface H) hxd Complex.I 1]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_one]
    dsimp [sphereSurface]
    have hf1 : (fun w : ℂ ↦ Real.exp w.re * Real.cos w.im) =
        fun w : ℂ ↦ Real.exp (1 * w.re) * Real.cos (1 * w.im) := by
      ext w; simp
    rw [hf1, h1_fd.fderiv, cexp_eq_mul_cos_sin]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_mul, neg_mul, mul_zero,
      mul_one, zero_add, add_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have h2 : xZ (sphereSurface H) z 2 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w) 0 Complex.exp z) 2 := by
    rw [xZ_apply (sphereSurface H) hxd 2, ← fderiv_pi_apply (sphereSurface H) hxd 1 2,
      ← fderiv_pi_apply (sphereSurface H) hxd Complex.I 2]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_two]
    dsimp [sphereSurface]
    have hf2 : (fun w : ℂ ↦ Real.exp w.re * Real.sin w.im) =
        fun w : ℂ ↦ Real.exp (1 * w.re) * Real.sin (1 * w.im) := by
      ext w; simp
    rw [hf2, h2_fd.fderiv, cexp_eq_mul_cos_sin]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_mul, mul_zero,
      mul_one, zero_add, add_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination (2 : ℂ)⁻¹ * (Real.exp z.re : ℂ) * (Real.sin z.im : ℂ) * I_sq
  have h3 : xZ (sphereSurface H) z 3 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w) 0 Complex.exp z) 3 := by
    rw [xZ_apply (sphereSurface H) hxd 3, ← fderiv_pi_apply (sphereSurface H) hxd 1 3,
      ← fderiv_pi_apply (sphereSurface H) hxd Complex.I 3]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_three, Pi.zero_apply, add_zero]
    dsimp [sphereSurface]
    rw [h0_fd.fderiv, hprod_z]
    simp
  ext i; fin_cases i <;> assumption

/-- Geometric properties of `sphereSurface H`: oriented conformal immersion on `ℂ` with metric
`e^{2u} dz dz̄`, constant mean curvature `H`, `Q = 0`, and (for `H ≠ 0`) spherical inclusion of
radius `1 / H`. -/
theorem sphereSurface_properties (H : ℝ) :
    IsOrientedConformalImmersionOn (sphereSurface H) (fun w ↦ w.re) Set.univ ∧
      (∀ z : ℂ, meanCurv (sphereSurface H) (fun w ↦ w.re) z = H) ∧
      (∀ z : ℂ, hopfCoeff (sphereSurface H) z = 0) ∧
      (H ≠ 0 → ∀ z : ℂ, sphereSurface H z ∈ orientedSphereI ((1 / H) • complementaryNullI)) := by
  have hh₁_hol : DifferentiableOn ℂ (fun w ↦ (H : ℂ) * Complex.exp w) Set.univ :=
    (Complex.differentiable_exp.const_mul (H : ℂ)).differentiableOn
  have hω_hol : DifferentiableOn ℂ Complex.exp Set.univ :=
    Complex.differentiable_exp.differentiableOn
  have hh₁_eq : ∀ z ∈ (Set.univ : Set ℂ),
      deriv (fun w ↦ (H : ℂ) * Complex.exp w) z = (H : ℂ) * Complex.exp z := fun z _ ↦ by
    simp [((Complex.hasDerivAt_exp z).const_mul (H : ℂ)).deriv]
  have hres := kenmotsu_representation_of_xZ_eq isOpen_univ
    (contDiffOn_sphereSurface H Set.univ) (fun z _ ↦ sphereSurface_mem_isotropicSpace H z)
    hh₁_hol (differentiableOn_const (0 : ℂ)) hω_hol (fun z _ ↦ Complex.exp_ne_zero z) hh₁_eq
    (fun z _ ↦ xZ_sphereSurface H z)
  have hσ_eq : (fun w : ℂ ↦ Real.log (Complex.normSq (Complex.exp w)) / 2) = fun w ↦ w.re := by
    ext w
    rw [normSq_cexp_eq, Real.log_exp]
    ring
  rw [hσ_eq] at hres
  refine ⟨hres.1, fun z ↦ hres.2.2.2.2.2.1 z (Set.mem_univ z), fun z ↦ ?_,
    fun hH z ↦ sphereSurface_mem_orientedSphereI hH z⟩
  have hq := hres.2.2.2.2.2.2 z (Set.mem_univ z)
  simpa using hq

/-- General `h₂ = 0` sphere parametrization `(1/(2H)) (|h₁|², 2 Re h₁, 2 Im h₁, |h₁|²)` for
holomorphic `h₁, ω` satisfying `h₁' = H ω` and `ω ≠ 0` (`H ≠ 0`). -/
def generalSphereSurface (H : ℝ) (h₁ : ℂ → ℂ) (z : ℂ) : Fin 4 → ℝ :=
  ![Complex.normSq (h₁ z) / (2 * H), (h₁ z).re / H, (h₁ z).im / H,
    Complex.normSq (h₁ z) / (2 * H)]

lemma generalSphereSurface_def (H : ℝ) (h₁ : ℂ → ℂ) (z : ℂ) :
    generalSphereSurface H h₁ z =
      ![Complex.normSq (h₁ z) / (2 * H), (h₁ z).re / H, (h₁ z).im / H,
        Complex.normSq (h₁ z) / (2 * H)] := by rfl

theorem generalSphereSurface_mem_isotropicSpace (H : ℝ) (h₁ : ℂ → ℂ) (z : ℂ) :
    generalSphereSurface H h₁ z ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord]; rfl

/-- **General `h₂ = 0` sphere parametrization (`spinorI3.tex` L1540–1552)**: for any `H ≠ 0`
and holomorphic `h₁, ω` on open `U` with `ω ≠ 0` and `h₁' = H ω`, `generalSphereSurface H h₁`
satisfies `x_z = (1/2) kenmotsuIntegrand h₁ 0 ω` (including the outer `1/2` factor), is a `C²`
oriented conformal cmc-`H` immersion with `Q = 0`, and lies on the sphere
`orientedSphereI ((1 / H) • complementaryNullI)` of radius `1 / H`. -/
theorem generalSphereSurface_properties {H : ℝ} (hH : H ≠ 0) {h₁ ω : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hh₁_hol : DifferentiableOn ℂ h₁ U) (hω_hol : DifferentiableOn ℂ ω U)
    (hω_ne : ∀ z ∈ U, ω z ≠ 0) (hh₁_eq : ∀ z ∈ U, deriv h₁ z = (H : ℂ) * ω z) :
    let σ : ℂ → ℝ := fun w ↦ Real.log (Complex.normSq (ω w)) / 2
    ContDiffOn ℝ 2 (generalSphereSurface H h₁) U ∧
      (∀ z ∈ U, xZ (generalSphereSurface H h₁) z =
        (2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ 0 ω z) ∧
      IsOrientedConformalImmersionOn (generalSphereSurface H h₁) σ U ∧
      (∀ z ∈ U, meanCurv (generalSphereSurface H h₁) σ z = H) ∧
      (∀ z ∈ U, hopfCoeff (generalSphereSurface H h₁) z = 0) ∧
      (∀ z ∈ U, generalSphereSurface H h₁ z ∈ orientedSphereI ((1 / H) • complementaryNullI)) := by
  intro σ
  have hh₁_cdR : ContDiffOn ℝ 2 h₁ U :=
    (((hh₁_hol.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ).of_le le_top
  have hre_cd : ContDiffOn ℝ 2 (fun w ↦ (h₁ w).re / H) U :=
    (Complex.reCLM.contDiff.comp_contDiffOn hh₁_cdR).div_const H
  have him_cd : ContDiffOn ℝ 2 (fun w ↦ (h₁ w).im / H) U :=
    (Complex.imCLM.contDiff.comp_contDiffOn hh₁_cdR).div_const H
  have hns_cd : ContDiffOn ℝ 2 (fun w ↦ Complex.normSq (h₁ w) / (2 * H)) U := by
    have hre := Complex.reCLM.contDiff.comp_contDiffOn hh₁_cdR
    have him := Complex.imCLM.contDiff.comp_contDiffOn hh₁_cdR
    exact (((hre.mul hre).add (him.mul him)).div_const (2 * H)).congr fun w _ ↦ by
      simp [Complex.normSq_apply]
  have hx_cd : ContDiffOn ℝ 2 (generalSphereSurface H h₁) U := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hns_cd
    · exact hre_cd
    · exact him_cd
    · exact hns_cd
  have hxZ : ∀ z ∈ U, xZ (generalSphereSurface H h₁) z =
      (2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ 0 ω z := fun z hz ↦ by
    have hxd : DifferentiableAt ℝ (generalSphereSurface H h₁) z :=
      (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hh₁C : DifferentiableAt ℂ h₁ z := (hh₁_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₁R : DifferentiableAt ℝ h₁ z := hh₁C.restrictScalars ℝ
    have hf1 : fderiv ℝ h₁ z 1 = (H : ℂ) * ω z := by
      have hr : fderiv ℝ h₁ z = (fderiv ℂ h₁ z).restrictScalars ℝ :=
        (hh₁C.hasFDerivAt.restrictScalars ℝ).fderiv
      change (fderiv ℝ h₁ z) 1 = _
      rw [hr]
      simpa using hh₁_eq z hz
    have hfI : fderiv ℝ h₁ z Complex.I = I * ((H : ℂ) * ω z) := by
      have hr : fderiv ℝ h₁ z = (fderiv ℂ h₁ z).restrictScalars ℝ :=
        (hh₁C.hasFDerivAt.restrictScalars ℝ).fderiv
      have hC : fderiv ℂ h₁ z Complex.I = Complex.I * deriv h₁ z := by
        rw [hh₁C.hasDerivAt.hasFDerivAt.fderiv]
        simp [smul_eq_mul]
      change (fderiv ℝ h₁ z) Complex.I = _
      rw [hr]
      change fderiv ℂ h₁ z Complex.I = _
      rw [hC, hh₁_eq z hz]
    have hre_fd : HasFDerivAt (fun w ↦ (h₁ w).re / H)
        (H⁻¹ • (Complex.reCLM.comp (fderiv ℝ h₁ z))) z :=
      ((Complex.reCLM.hasFDerivAt.comp z hh₁R.hasFDerivAt).const_smul H⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_inv_mul])
    have him_fd : HasFDerivAt (fun w ↦ (h₁ w).im / H)
        (H⁻¹ • (Complex.imCLM.comp (fderiv ℝ h₁ z))) z :=
      ((Complex.imCLM.hasFDerivAt.comp z hh₁R.hasFDerivAt).const_smul H⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_inv_mul])
    have hre1 : fderiv ℝ (fun w ↦ (h₁ w).re / H) z 1 = (ω z).re := by
      rw [hre_fd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_eq_mul,
        hf1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hH]
    have hreI : fderiv ℝ (fun w ↦ (h₁ w).re / H) z Complex.I = -(ω z).im := by
      rw [hre_fd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_eq_mul,
        hfI, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, one_mul, add_zero]
      field_simp [hH]; ring
    have him1 : fderiv ℝ (fun w ↦ (h₁ w).im / H) z 1 = (ω z).im := by
      rw [him_fd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_eq_mul,
        hf1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hH]
    have himI : fderiv ℝ (fun w ↦ (h₁ w).im / H) z Complex.I = (ω z).re := by
      rw [him_fd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_eq_mul,
        hfI, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, sub_zero, one_mul]
      field_simp [hH]; ring
    have hns_fd : HasFDerivAt (fun w ↦ Complex.normSq (h₁ w) / (2 * H))
        ((2 * H)⁻¹ • (((h₁ z).re • (Complex.reCLM.comp (fderiv ℝ h₁ z)) +
            (h₁ z).re • (Complex.reCLM.comp (fderiv ℝ h₁ z))) +
          ((h₁ z).im • (Complex.imCLM.comp (fderiv ℝ h₁ z)) +
            (h₁ z).im • (Complex.imCLM.comp (fderiv ℝ h₁ z))))) z := by
      have hre_hd := Complex.reCLM.hasFDerivAt.comp z hh₁R.hasFDerivAt
      have him_hd := Complex.imCLM.hasFDerivAt.comp z hh₁R.hasFDerivAt
      have hsq := ((hre_hd.mul hre_hd).add (him_hd.mul him_hd)).const_smul (2 * H)⁻¹
      refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
      simp [Complex.normSq_apply, div_eq_inv_mul]
    have hns1 : fderiv ℝ (fun w ↦ Complex.normSq (h₁ w) / (2 * H)) z 1 =
        (star (h₁ z) * ω z).re := by
      rw [hns_fd.fderiv]
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul, hf1, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      field_simp [hH]
      ring
    have hnsI : fderiv ℝ (fun w ↦ Complex.normSq (h₁ w) / (2 * H)) z Complex.I =
        -(star (h₁ z) * ω z).im := by
      rw [hns_fd.fderiv]
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul, hfI, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        one_mul, Complex.star_def, Complex.conj_re, Complex.conj_im]
      field_simp [hH]
      ring
    have hc0 : xZ (generalSphereSurface H h₁) z 0 =
        ((2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ 0 ω z) 0 := by
      rw [xZ_apply (generalSphereSurface H h₁) hxd 0,
        ← fderiv_pi_apply (generalSphereSurface H h₁) hxd 1 0,
        ← fderiv_pi_apply (generalSphereSurface H h₁) hxd Complex.I 0]
      simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, Pi.zero_apply, add_zero]
      dsimp [generalSphereSurface]
      rw [hns1, hnsI]
      apply congrArg ((2 : ℂ)⁻¹ * ·)
      rw [ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm I, Complex.re_add_im, Complex.star_def]
    have hc1 : xZ (generalSphereSurface H h₁) z 1 =
        ((2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ 0 ω z) 1 := by
      rw [xZ_apply (generalSphereSurface H h₁) hxd 1,
        ← fderiv_pi_apply (generalSphereSurface H h₁) hxd 1 1,
        ← fderiv_pi_apply (generalSphereSurface H h₁) hxd Complex.I 1]
      simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_one]
      dsimp [generalSphereSurface]
      rw [hre1, hreI]
      apply congrArg ((2 : ℂ)⁻¹ * ·)
      rw [ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm I, Complex.re_add_im]
    have hc2 : xZ (generalSphereSurface H h₁) z 2 =
        ((2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ 0 ω z) 2 := by
      rw [xZ_apply (generalSphereSurface H h₁) hxd 2,
        ← fderiv_pi_apply (generalSphereSurface H h₁) hxd 1 2,
        ← fderiv_pi_apply (generalSphereSurface H h₁) hxd Complex.I 2]
      simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_two]
      dsimp [generalSphereSurface]
      rw [him1, himI]
      apply congrArg ((2 : ℂ)⁻¹ * ·)
      apply Complex.ext <;> simp
    have hc3 : xZ (generalSphereSurface H h₁) z 3 =
        ((2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ 0 ω z) 3 := by
      rw [xZ_apply (generalSphereSurface H h₁) hxd 3,
        ← fderiv_pi_apply (generalSphereSurface H h₁) hxd 1 3,
        ← fderiv_pi_apply (generalSphereSurface H h₁) hxd Complex.I 3]
      simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_three, Pi.zero_apply, add_zero]
      dsimp [generalSphereSurface]
      rw [hns1, hnsI]
      apply congrArg ((2 : ℂ)⁻¹ * ·)
      rw [ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm I, Complex.re_add_im, Complex.star_def]
    ext i; fin_cases i <;> assumption
  have hres := kenmotsu_representation_of_xZ_eq hU hx_cd
    (fun z _ ↦ generalSphereSurface_mem_isotropicSpace H h₁ z) hh₁_hol
    (differentiableOn_const (0 : ℂ)) hω_hol hω_ne hh₁_eq hxZ
  refine ⟨hx_cd, hxZ, hres.1, hres.2.2.2.2.2.1, fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · simpa using hres.2.2.2.2.2.2 z hz
  · rw [show (1 / H) • complementaryNullI = 0 + (1 / H) • complementaryNullI by rw [zero_add],
      mem_orientedSphereI_center_radius_iff isotropicSpaceSubmodule.zero_mem (1 / H)]
    refine ⟨generalSphereSurface_mem_isotropicSpace H h₁ z, ?_⟩
    simp only [generalSphereSurface_def, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.normSq_apply]
    field_simp [hH]

/-- **General `h₂ = 0` sphere classification (`spinorI3.tex` L1540–1552)**: on any connected open
set `U ⊆ ℂ`, every `C²` map `x : U → I³` satisfying `x_z = (1/2) kenmotsuIntegrand h₁ 0 ω`
with `H ≠ 0`, holomorphic `h₁, ω` on `U`, `ω ≠ 0`, and `h₁' = H ω` is an oriented conformal
cmc-`H` immersion with `Q = 0` and agrees up to an additive constant `c ∈ I³` with
`generalSphereSurface H h₁`, hence lies on `orientedSphereI (c + (1 / H) • complementaryNullI)`
(a sphere of radius `1 / H` translated by `c`). -/
theorem generalSphereSurface_classification {H : ℝ} (hH : H ≠ 0)
    {x : ℂ → Fin 4 → ℝ} {h₁ ω : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hU_conn : IsPreconnected U) (hx_cd : ContDiffOn ℝ 2 x U)
    (hxI : ∀ z ∈ U, x z ∈ isotropicSpaceSubmodule)
    (hh₁_hol : DifferentiableOn ℂ h₁ U) (hω_hol : DifferentiableOn ℂ ω U)
    (hω_ne : ∀ z ∈ U, ω z ≠ 0) (hh₁_eq : ∀ z ∈ U, deriv h₁ z = (H : ℂ) * ω z)
    (hxZ : ∀ z ∈ U, xZ x z = (2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ 0 ω z) :
    let σ : ℂ → ℝ := fun w ↦ Real.log (Complex.normSq (ω w)) / 2
    IsOrientedConformalImmersionOn x σ U ∧
      (∀ z ∈ U, meanCurv x σ z = H) ∧
      (∀ z ∈ U, hopfCoeff x z = 0) ∧
      ∃ c ∈ isotropicSpaceSubmodule, ∀ z ∈ U,
        x z = c + generalSphereSurface H h₁ z ∧
        x z ∈ orientedSphereI (c + (1 / H) • complementaryNullI) := by
  intro σ
  have hres := kenmotsu_representation_of_xZ_eq hU hx_cd hxI hh₁_hol
    (differentiableOn_const (0 : ℂ)) hω_hol hω_ne hh₁_eq hxZ
  have hgen := generalSphereSurface_properties hH hU hh₁_hol hω_hol hω_ne hh₁_eq
  let g := generalSphereSurface H h₁
  have hg_cd : ContDiffOn ℝ 2 g U := hgen.1
  have hgZ : ∀ z ∈ U, xZ g z = (2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ 0 ω z := hgen.2.1
  let d : ℂ → Fin 4 → ℝ := fun z ↦ x z - g z
  have hd_diff : DifferentiableOn ℝ d U :=
    (hx_cd.differentiableOn (by norm_num)).sub (hg_cd.differentiableOn (by norm_num))
  have hfderiv0 : U.EqOn (fderiv ℝ d) 0 := fun z hz ↦ by
    have hxd : DifferentiableAt ℝ x z :=
      (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hgd : DifferentiableAt ℝ g z :=
      (hg_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hxz_eq : xZ x z = xZ g z := (hxZ z hz).trans (hgZ z hz).symm
    have h1 : fderiv ℝ x z 1 = fderiv ℝ g z 1 := by
      ext i
      apply Complex.ofReal_injective
      rw [fderiv_one_eq_xZ_add_xZBar x hxd i, fderiv_one_eq_xZ_add_xZBar g hgd i,
        xZBar_eq_star_xZ, xZBar_eq_star_xZ, hxz_eq]
    have hI : fderiv ℝ x z Complex.I = fderiv ℝ g z Complex.I := by
      ext i
      apply Complex.ofReal_injective
      rw [fderiv_I_eq_I_mul_xZ_sub_xZBar x hxd i, fderiv_I_eq_I_mul_xZ_sub_xZBar g hgd i,
        xZBar_eq_star_xZ, xZBar_eq_star_xZ, hxz_eq]
    have hfd_eq : fderiv ℝ d z = fderiv ℝ x z - fderiv ℝ g z :=
      (hxd.hasFDerivAt.sub hgd.hasFDerivAt).fderiv
    ext v i
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    rw [hfd_eq, sub_apply, Pi.sub_apply, hv, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, h1, hI]
    simp
  refine ⟨hres.1, hres.2.2.2.2.2.1, fun z hz ↦ by simpa using hres.2.2.2.2.2.2 z hz, ?_⟩
  by_cases hU_ne : U.Nonempty
  · obtain ⟨c, hc_eq⟩ := hU.exists_is_const_of_fderiv_eq_zero hU_conn hd_diff hfderiv0
    obtain ⟨z₀, hz₀⟩ := hU_ne
    have hcI : c ∈ isotropicSpaceSubmodule := by
      rw [← hc_eq z₀ hz₀]
      exact sub_mem (hxI z₀ hz₀) (generalSphereSurface_mem_isotropicSpace H h₁ z₀)
    refine ⟨c, hcI, fun z hz ↦ ?_⟩
    have hxz : x z = c + g z := eq_add_of_sub_eq (hc_eq z hz)
    refine ⟨hxz, ?_⟩
    rw [hxz, mem_orientedSphereI_center_radius_iff hcI (1 / H)]
    refine ⟨add_mem hcI (generalSphereSurface_mem_isotropicSpace H h₁ z), ?_⟩
    simp only [Pi.add_apply, add_sub_cancel_left, g, generalSphereSurface_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.normSq_apply]
    field_simp [hH]
  · refine ⟨0, isotropicSpaceSubmodule.zero_mem, fun z hz ↦ False.elim (hU_ne ⟨z, hz⟩)⟩

end Spheres

/-! ### 3. Explicit Cylinders (`ω = 1`, `h₂ = H z`, `h₁ = H z`) -/

section Cylinders

/-- Explicit cmc `H` isotropic cylinder `(H u², u, v, H u²)`. -/
def cylinderSurface (H : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![H * z.re ^ 2, z.re, z.im, H * z.re ^ 2]

lemma cylinderSurface_def (H : ℝ) (z : ℂ) :
    cylinderSurface H z = ![H * z.re ^ 2, z.re, z.im, H * z.re ^ 2] := by rfl

theorem cylinderSurface_mem_isotropicSpace (H : ℝ) (z : ℂ) :
    cylinderSurface H z ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord]; rfl

theorem contDiffOn_cylinderSurface (H : ℝ) (U : Set ℂ) :
    ContDiffOn ℝ 2 (cylinderSurface H) U := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have h0 : ContDiff ℝ 2 (fun w : ℂ ↦ H * w.re ^ 2) :=
    (contDiff_const.mul (Complex.reCLM.contDiff.pow 2)).of_le le_top
  fin_cases i
  · exact h0.contDiffOn
  · exact Complex.reCLM.contDiff.contDiffOn
  · exact Complex.imCLM.contDiff.contDiffOn
  · exact h0.contDiffOn

theorem xZ_cylinderSurface (H : ℝ) (z : ℂ) :
    xZ (cylinderSurface H) z =
      (2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * w) (fun w ↦ (H : ℂ) * w) (fun _ ↦ 1) z := by
  have h0_deriv : HasDerivAt (fun t : ℝ ↦ H * t ^ 2) (2 * H * z.re) z.re := by
    have hd := (hasDerivAt_pow 2 z.re).const_mul H
    refine hd.congr_deriv ?_; dsimp; ring
  have h0_fd := hasFDerivAt_re_part h0_deriv
  have hre_fd : HasFDerivAt (fun w : ℂ ↦ w.re) Complex.reCLM z := by
    convert Complex.reCLM.hasFDerivAt
    rfl
  have him_fd : HasFDerivAt (fun w : ℂ ↦ w.im) Complex.imCLM z := by
    convert Complex.imCLM.hasFDerivAt
    rfl
  have hxd : DifferentiableAt ℝ (cylinderSurface H) z :=
    ((contDiffOn_cylinderSurface H Set.univ).differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_univ (Set.mem_univ z))
  have hstar_z : ((starRingEnd ℂ) ((H : ℂ) * z) + (H : ℂ) * z) * 1 = ((2 * H * z.re : ℝ) : ℂ) := by
    rw [mul_one, map_mul, Complex.conj_ofReal]
    apply Complex.ext <;> simp; ring
  have h0 : xZ (cylinderSurface H) z 0 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * w) (fun w ↦ (H : ℂ) * w)
        (fun _ ↦ 1) z) 0 := by
    rw [xZ_apply (cylinderSurface H) hxd 0, ← fderiv_pi_apply (cylinderSurface H) hxd 1 0,
      ← fderiv_pi_apply (cylinderSurface H) hxd Complex.I 0]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, Complex.star_def]
    dsimp [cylinderSurface]
    rw [h0_fd.fderiv, hstar_z]
    simp
  have h1 : xZ (cylinderSurface H) z 1 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * w) (fun w ↦ (H : ℂ) * w)
        (fun _ ↦ 1) z) 1 := by
    rw [xZ_apply (cylinderSurface H) hxd 1, ← fderiv_pi_apply (cylinderSurface H) hxd 1 1,
      ← fderiv_pi_apply (cylinderSurface H) hxd Complex.I 1]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_one]
    dsimp [cylinderSurface]
    rw [hre_fd.fderiv]
    simp
  have h2 : xZ (cylinderSurface H) z 2 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * w) (fun w ↦ (H : ℂ) * w)
        (fun _ ↦ 1) z) 2 := by
    rw [xZ_apply (cylinderSurface H) hxd 2, ← fderiv_pi_apply (cylinderSurface H) hxd 1 2,
      ← fderiv_pi_apply (cylinderSurface H) hxd Complex.I 2]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_two]
    dsimp [cylinderSurface]
    rw [him_fd.fderiv]
    simp
  have h3 : xZ (cylinderSurface H) z 3 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * w) (fun w ↦ (H : ℂ) * w)
        (fun _ ↦ 1) z) 3 := by
    rw [xZ_apply (cylinderSurface H) hxd 3, ← fderiv_pi_apply (cylinderSurface H) hxd 1 3,
      ← fderiv_pi_apply (cylinderSurface H) hxd Complex.I 3]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_three, Complex.star_def]
    dsimp [cylinderSurface]
    rw [h0_fd.fderiv, hstar_z]
    simp
  ext i; fin_cases i <;> assumption

/-- Geometric properties of `cylinderSurface H`: oriented conformal immersion on `ℂ` with flat
metric `dz dz̄` (`σ = 0`), constant mean curvature `H`, and constant Hopf differential `Q = H / 2`.
-/
theorem cylinderSurface_properties (H : ℝ) :
    IsOrientedConformalImmersionOn (cylinderSurface H) (fun _ ↦ 0) Set.univ ∧
      (∀ z : ℂ, meanCurv (cylinderSurface H) (fun _ ↦ 0) z = H) ∧
      (∀ z : ℂ, hopfCoeff (cylinderSurface H) z = (H : ℂ) / 2) := by
  have hh_hol : DifferentiableOn ℂ (fun w : ℂ ↦ (H : ℂ) * w) Set.univ :=
    (differentiable_id.const_mul (H : ℂ)).differentiableOn
  have hh_eq : ∀ z ∈ (Set.univ : Set ℂ),
      deriv (fun w : ℂ ↦ (H : ℂ) * w) z = (H : ℂ) * (1 : ℂ) := fun z _ ↦ by
    simp
  have hres := kenmotsu_representation_of_xZ_eq isOpen_univ
    (contDiffOn_cylinderSurface H Set.univ) (fun z _ ↦ cylinderSurface_mem_isotropicSpace H z)
    hh_hol hh_hol (differentiableOn_const (1 : ℂ)) (fun _ _ ↦ one_ne_zero) hh_eq
    (fun z _ ↦ xZ_cylinderSurface H z)
  have hσ_eq : (fun w : ℂ ↦ Real.log (Complex.normSq (1 : ℂ)) / 2) = fun _ ↦ 0 := by
    ext w; simp
  rw [hσ_eq] at hres
  refine ⟨hres.1, fun z ↦ hres.2.2.2.2.2.1 z (Set.mem_univ z), fun z ↦ ?_⟩
  rw [hres.2.2.2.2.2.2 z (Set.mem_univ z), show deriv (fun w : ℂ ↦ (H : ℂ) * w) z = (H : ℂ) from by
    rw [hh_eq z (Set.mem_univ z), mul_one]]
  ring

end Cylinders

/-! ### 4. Delaunay-Type Surfaces (`ω = e^z dz`, `h₁ = H e^z`, `h₂ = a e^{-z}`) -/

section Delaunay

/-- Explicit rotationally invariant cmc `H` Delaunay-type surface
`((H e^{2u} + 2 a u)/2, e^u cos v, e^u sin v, (H e^{2u} + 2 a u)/2)`. -/
def delaunaySurface (H a : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![(H * Real.exp (2 * z.re) + 2 * a * z.re) / 2,
    Real.exp z.re * Real.cos z.im,
    Real.exp z.re * Real.sin z.im,
    (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2]

lemma delaunaySurface_def (H a : ℝ) (z : ℂ) :
    delaunaySurface H a z =
      ![(H * Real.exp (2 * z.re) + 2 * a * z.re) / 2,
        Real.exp z.re * Real.cos z.im,
        Real.exp z.re * Real.sin z.im,
        (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2] := by rfl

theorem delaunaySurface_mem_isotropicSpace (H a : ℝ) (z : ℂ) :
    delaunaySurface H a z ∈ isotropicSpaceSubmodule := by
  rw [mem_isotropicSpaceSubmodule_iff_coord]; rfl

theorem contDiffOn_delaunaySurface (H a : ℝ) (U : Set ℂ) :
    ContDiffOn ℝ 2 (delaunaySurface H a) U := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have h0 : ContDiff ℝ 2 (fun w : ℂ ↦ (H * Real.exp (2 * w.re) + 2 * a * w.re) / 2) :=
    (((contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul Complex.reCLM.contDiff))).add
      (contDiff_const.mul Complex.reCLM.contDiff)).div_const 2).of_le le_top
  have h1 : ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp w.re * Real.cos w.im) := by
    simpa using contDiff_exp_re_mul_cos_im 1
  have h2 : ContDiff ℝ 2 (fun w : ℂ ↦ Real.exp w.re * Real.sin w.im) := by
    simpa using contDiff_exp_re_mul_sin_im 1
  fin_cases i
  · exact h0.contDiffOn
  · exact h1.contDiffOn
  · exact h2.contDiffOn
  · exact h0.contDiffOn

theorem xZ_delaunaySurface (H a : ℝ) (z : ℂ) :
    xZ (delaunaySurface H a) z =
      (2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w)
        (fun w ↦ (a : ℂ) * Complex.exp (-w)) Complex.exp z := by
  have h0_deriv : HasDerivAt (fun t : ℝ ↦ (H * Real.exp (2 * t) + 2 * a * t) / 2)
      (H * Real.exp (2 * z.re) + a) z.re := by
    have hd := ((((hasDerivAt_id z.re).const_mul 2).exp.const_mul H).add
      ((hasDerivAt_id z.re).const_mul (2 * a))).div_const 2
    refine hd.congr_deriv ?_; dsimp; ring
  have h0_fd := hasFDerivAt_re_part h0_deriv
  have h1_fd := hasFDerivAt_exp_re_mul_cos_im 1 z
  have h2_fd := hasFDerivAt_exp_re_mul_sin_im 1 z
  have hxd : DifferentiableAt ℝ (delaunaySurface H a) z :=
    ((contDiffOn_delaunaySurface H a Set.univ).differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_univ (Set.mem_univ z))
  have hprod0 : ((starRingEnd ℂ) ((H : ℂ) * Complex.exp z) + (a : ℂ) * Complex.exp (-z)) *
      Complex.exp z = ((H * Real.exp (2 * z.re) + a : ℝ) : ℂ) := by
    calc ((starRingEnd ℂ) ((H : ℂ) * Complex.exp z) + (a : ℂ) * Complex.exp (-z)) *
          Complex.exp z
        = (H : ℂ) * ((starRingEnd ℂ) (Complex.exp z) * Complex.exp z) +
            (a : ℂ) * (Complex.exp (-z) * Complex.exp z) := by
          simp [Complex.conj_ofReal]; ring
      _ = ((H * Real.exp (2 * z.re) + a : ℝ) : ℂ) := by
          rw [← Complex.normSq_eq_conj_mul_self, normSq_cexp_eq, ← Complex.exp_add,
            neg_add_cancel, Complex.exp_zero]
          push_cast; ring
  have h0 : xZ (delaunaySurface H a) z 0 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w)
        (fun w ↦ (a : ℂ) * Complex.exp (-w)) Complex.exp z) 0 := by
    rw [xZ_apply (delaunaySurface H a) hxd 0, ← fderiv_pi_apply (delaunaySurface H a) hxd 1 0,
      ← fderiv_pi_apply (delaunaySurface H a) hxd Complex.I 0]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, Complex.star_def]
    dsimp [delaunaySurface]
    rw [h0_fd.fderiv, hprod0]
    simp
  have h1 : xZ (delaunaySurface H a) z 1 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w)
        (fun w ↦ (a : ℂ) * Complex.exp (-w)) Complex.exp z) 1 := by
    rw [xZ_apply (delaunaySurface H a) hxd 1, ← fderiv_pi_apply (delaunaySurface H a) hxd 1 1,
      ← fderiv_pi_apply (delaunaySurface H a) hxd Complex.I 1]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_one]
    dsimp [delaunaySurface]
    have hf1 : (fun w : ℂ ↦ Real.exp w.re * Real.cos w.im) =
        fun w : ℂ ↦ Real.exp (1 * w.re) * Real.cos (1 * w.im) := by
      ext w; simp
    rw [hf1, h1_fd.fderiv, cexp_eq_mul_cos_sin]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_mul, neg_mul, mul_zero,
      mul_one, zero_add, add_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have h2 : xZ (delaunaySurface H a) z 2 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w)
        (fun w ↦ (a : ℂ) * Complex.exp (-w)) Complex.exp z) 2 := by
    rw [xZ_apply (delaunaySurface H a) hxd 2, ← fderiv_pi_apply (delaunaySurface H a) hxd 1 2,
      ← fderiv_pi_apply (delaunaySurface H a) hxd Complex.I 2]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_two]
    dsimp [delaunaySurface]
    have hf2 : (fun w : ℂ ↦ Real.exp w.re * Real.sin w.im) =
        fun w : ℂ ↦ Real.exp (1 * w.re) * Real.sin (1 * w.im) := by
      ext w; simp
    rw [hf2, h2_fd.fderiv, cexp_eq_mul_cos_sin]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_mul, mul_zero,
      mul_one, zero_add, add_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination (2 : ℂ)⁻¹ * (Real.exp z.re : ℂ) * (Real.sin z.im : ℂ) * I_sq
  have h3 : xZ (delaunaySurface H a) z 3 =
      ((2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (H : ℂ) * Complex.exp w)
        (fun w ↦ (a : ℂ) * Complex.exp (-w)) Complex.exp z) 3 := by
    rw [xZ_apply (delaunaySurface H a) hxd 3, ← fderiv_pi_apply (delaunaySurface H a) hxd 1 3,
      ← fderiv_pi_apply (delaunaySurface H a) hxd Complex.I 3]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_three, Complex.star_def]
    dsimp [delaunaySurface]
    rw [h0_fd.fderiv, hprod0]
    simp
  ext i; fin_cases i <;> assumption

theorem isoRot_delaunaySurface (H a θ : ℝ) (z : ℂ) :
    (isoRot θ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (delaunaySurface H a z) =
      delaunaySurface H a (z + I * θ) := by
  rw [isoRot_apply, delaunaySurface_def, delaunaySurface_def]
  have hre : (z + I * θ).re = z.re := by simp
  have him : (z + I * θ).im = z.im + θ := by simp
  have hc0 : ![
      (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2,
      Real.cos θ * (Real.exp z.re * Real.cos z.im) -
        Real.sin θ * (Real.exp z.re * Real.sin z.im),
      Real.sin θ * (Real.exp z.re * Real.cos z.im) +
        Real.cos θ * (Real.exp z.re * Real.sin z.im),
      (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2] 0 =
      ![(H * Real.exp (2 * (z + I * θ).re) + 2 * a * (z + I * θ).re) / 2,
        Real.exp (z + I * θ).re * Real.cos (z + I * θ).im,
        Real.exp (z + I * θ).re * Real.sin (z + I * θ).im,
        (H * Real.exp (2 * (z + I * θ).re) + 2 * a * (z + I * θ).re) / 2] 0 := by simp [hre]
  have hc1 : ![
      (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2,
      Real.cos θ * (Real.exp z.re * Real.cos z.im) -
        Real.sin θ * (Real.exp z.re * Real.sin z.im),
      Real.sin θ * (Real.exp z.re * Real.cos z.im) +
        Real.cos θ * (Real.exp z.re * Real.sin z.im),
      (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2] 1 =
      ![(H * Real.exp (2 * (z + I * θ).re) + 2 * a * (z + I * θ).re) / 2,
        Real.exp (z + I * θ).re * Real.cos (z + I * θ).im,
        Real.exp (z + I * θ).re * Real.sin (z + I * θ).im,
        (H * Real.exp (2 * (z + I * θ).re) + 2 * a * (z + I * θ).re) / 2] 1 := by
    simp [hre, him, Real.cos_add]; ring
  have hc2 : ![
      (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2,
      Real.cos θ * (Real.exp z.re * Real.cos z.im) -
        Real.sin θ * (Real.exp z.re * Real.sin z.im),
      Real.sin θ * (Real.exp z.re * Real.cos z.im) +
        Real.cos θ * (Real.exp z.re * Real.sin z.im),
      (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2] 2 =
      ![(H * Real.exp (2 * (z + I * θ).re) + 2 * a * (z + I * θ).re) / 2,
        Real.exp (z + I * θ).re * Real.cos (z + I * θ).im,
        Real.exp (z + I * θ).re * Real.sin (z + I * θ).im,
        (H * Real.exp (2 * (z + I * θ).re) + 2 * a * (z + I * θ).re) / 2] 2 := by
    simp [hre, him, Real.sin_add]; ring
  have hc3 : ![
      (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2,
      Real.cos θ * (Real.exp z.re * Real.cos z.im) -
        Real.sin θ * (Real.exp z.re * Real.sin z.im),
      Real.sin θ * (Real.exp z.re * Real.cos z.im) +
        Real.cos θ * (Real.exp z.re * Real.sin z.im),
      (H * Real.exp (2 * z.re) + 2 * a * z.re) / 2] 3 =
      ![(H * Real.exp (2 * (z + I * θ).re) + 2 * a * (z + I * θ).re) / 2,
        Real.exp (z + I * θ).re * Real.cos (z + I * θ).im,
        Real.exp (z + I * θ).re * Real.sin (z + I * θ).im,
        (H * Real.exp (2 * (z + I * θ).re) + 2 * a * (z + I * θ).re) / 2] 3 := by simp [hre]
  ext i; fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- Geometric properties of `delaunaySurface H a`: oriented conformal immersion on `ℂ` with metric
`e^{2u} dz dz̄`, constant mean curvature `H`, Hopf differential `Q = -a / 2`, and rotational
invariance under all `isoRot θ ∈ originIsometriesI`. -/
theorem delaunaySurface_properties (H a : ℝ) :
    IsOrientedConformalImmersionOn (delaunaySurface H a) (fun w ↦ w.re) Set.univ ∧
      (∀ z : ℂ, meanCurv (delaunaySurface H a) (fun w ↦ w.re) z = H) ∧
      (∀ z : ℂ, hopfCoeff (delaunaySurface H a) z = -(a : ℂ) / 2) ∧
      (∀ θ : ℝ,
        (isoRot θ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) '' Set.range (delaunaySurface H a) =
          Set.range (delaunaySurface H a)) := by
  have hh₁_hol : DifferentiableOn ℂ (fun w ↦ (H : ℂ) * Complex.exp w) Set.univ :=
    (Complex.differentiable_exp.const_mul (H : ℂ)).differentiableOn
  have hh₂_hol : DifferentiableOn ℂ (fun w ↦ (a : ℂ) * Complex.exp (-w)) Set.univ :=
    ((Complex.differentiable_exp.comp differentiable_neg).const_mul (a : ℂ)).differentiableOn
  have hω_hol : DifferentiableOn ℂ Complex.exp Set.univ :=
    Complex.differentiable_exp.differentiableOn
  have hh₁_eq : ∀ z ∈ (Set.univ : Set ℂ),
      deriv (fun w ↦ (H : ℂ) * Complex.exp w) z = (H : ℂ) * Complex.exp z := fun z _ ↦ by
    simp [((Complex.hasDerivAt_exp z).const_mul (H : ℂ)).deriv]
  have hres := kenmotsu_representation_of_xZ_eq isOpen_univ
    (contDiffOn_delaunaySurface H a Set.univ) (fun z _ ↦ delaunaySurface_mem_isotropicSpace H a z)
    hh₁_hol hh₂_hol hω_hol (fun z _ ↦ Complex.exp_ne_zero z) hh₁_eq
    (fun z _ ↦ xZ_delaunaySurface H a z)
  have hσ_eq : (fun w : ℂ ↦ Real.log (Complex.normSq (Complex.exp w)) / 2) = fun w ↦ w.re := by
    ext w; rw [normSq_cexp_eq, Real.log_exp]; ring
  rw [hσ_eq] at hres
  refine ⟨hres.1, fun z ↦ hres.2.2.2.2.2.1 z (Set.mem_univ z), fun z ↦ ?_, fun θ ↦ ?_⟩
  · have hdh₂ : deriv (fun w ↦ (a : ℂ) * Complex.exp (-w)) z = -(a : ℂ) * Complex.exp (-z) := by
      simpa [mul_neg] using
        (((Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).const_mul (a : ℂ)).deriv
    rw [hres.2.2.2.2.2.2 z (Set.mem_univ z), hdh₂]
    calc (2 : ℂ)⁻¹ * Complex.exp z * (-(a : ℂ) * Complex.exp (-z))
        = -(a : ℂ) / 2 * (Complex.exp z * Complex.exp (-z)) := by ring
      _ = -(a : ℂ) / 2 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  · ext y; constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨z + I * θ, (isoRot_delaunaySurface H a θ z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨delaunaySurface H a (z + I * (-θ)), ⟨_, rfl⟩, ?_⟩
      rw [isoRot_delaunaySurface, add_assoc]
      congr 1; simp

end Delaunay

end

end

end Papers.arxiv_2303_13677
