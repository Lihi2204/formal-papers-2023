module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Rosenberg, "A Note on Reproducing
   Kernels for Sobolev Spaces", arXiv:2307.08696, https://arxiv.org/abs/2307.08696. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternSobolev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Sobolev Reproducing Kernel Hilbert Spaces on Euclidean Spaces

Reproducing kernel Hilbert space structure `SobolevRKHS E hs` on the real Sobolev space `H_s(E)`
for a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and
Sobolev order `s > d / 2`, equipped with the spectral inner product
`⟪u, v⟫ = (2π)^(-d) ∫ Re ⟪û(ξ), v̂(ξ)⟫_ℂ (1 + ‖ξ‖²)^s dξ`, together with its reproducing kernel
`reproducingKernel E hs x y`, the Fourier inversion representation, the modified Bessel formula,
and the multivariate normal approximate-identity limit as variance tends to zero.

## Main declarations

* `Papers.arxiv_2307_08696.sobolevKernelDiagConst`: the diagonal normalizing constant
  `Γ(s - d / 2) / ((4π)^(d / 2) Γ(s))`.
* `Papers.arxiv_2307_08696.SobolevRKHS`: the Sobolev reproducing kernel Hilbert space `H_s(E)`
  for `s > dim E / 2`, together with `angularFourier`, `inner_eq_integral_fourierLp`,
  `inner_eq_integral_angularFourier`, `toFracSobolev`, `sobolevRKHSToFracCLE`, and `RKHS` instance.
* `Papers.arxiv_2307_08696.reproducingKernel` and `Papers.arxiv_2307_08696.kernelElem`:
  the two-point reproducing kernel `d_x(y)` and reproducing vector `d_x ∈ H_s(E)`, with
  `inner_kernelElem_left`, `kernel_sobolevRKHS_one`, `reproducingKernel_eq_integral_cexp`,
  `reproducingKernel_eq_integral_cos`, `reproducingKernel_of_ne`, and `reproducingKernel_self`.
* `Papers.arxiv_2307_08696.multivariateNormal` and
  `Papers.arxiv_2307_08696.tendsto_integral_multivariateNormal_mul`: the isotropic Gaussian
  `N(x, σ)` and convergence of `∫ N(x, σ)(y) f(y) dy` to `f(x)` as `σ → 0⁺`.
* `Papers.arxiv_2307_08696.halfOrderSobolevRKHS`,
  `Papers.arxiv_2307_08696.halfOrderReproducingKernel`, and
  `Papers.arxiv_2307_08696.halfOrderKernelElem`: the half-order space `H_{s/2}(E)` for
  `s > dim E`.

## Source correspondence

* `dxi.tex` (`arXiv:2307.08696v1`, Sections 1 and 2, Eq. `(1)`):
  Sobolev inner product, Gaussian delta-function limit, and Fourier inversion representation of the
  reproducing kernel `d_x(y)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Real Set TemperedDistribution
open scoped BesselPotentialSpace Convolution FourierTransform InnerProductSpace NNReal Real
  Topology ZeroAtInfty

namespace Papers.arxiv_2307_08696

section Constants

/-- The diagonal value `Γ(s - d / 2) / ((4π)^(d / 2) Γ(s))` of the reproducing kernel of
`H_s(ℝ^d)` for `s > d / 2`. -/
@[expose]
def sobolevKernelDiagConst (d : ℕ) (s : ℝ) : ℝ :=
  Gamma (s - (d : ℝ) / 2) / ((4 * π) ^ ((d : ℝ) / 2) * Gamma s)

/-- Definitional formula for `sobolevKernelDiagConst`. -/
theorem sobolevKernelDiagConst_def (d : ℕ) (s : ℝ) :
    sobolevKernelDiagConst d s =
      Gamma (s - (d : ℝ) / 2) / ((4 * π) ^ ((d : ℝ) / 2) * Gamma s) := rfl

/-- For `d / 2 < s`, `sobolevKernelDiagConst d s` is strictly positive. -/
theorem sobolevKernelDiagConst_pos {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    0 < sobolevKernelDiagConst d s := by
  rw [sobolevKernelDiagConst_def]
  have hd : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have h1 : 0 < Gamma (s - (d : ℝ) / 2) := Gamma_pos_of_pos (sub_pos.mpr hs)
  have h2 : 0 < Gamma s := Gamma_pos_of_pos (by linarith)
  positivity

private lemma four_pi_rpow_half_mul_pi_rpow_half (d : ℕ) :
    (4 * π) ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) = (2 * π) ^ (d : ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have h2pow : (4 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ (d : ℝ) := by
    rw [h4, ← rpow_mul zero_le_two]
    congr 1
    ring
  have hpipow : π ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) = π ^ (d : ℝ) := by
    rw [← rpow_add pi_pos]
    congr 1
    ring
  rw [mul_rpow (by positivity) pi_pos.le, h2pow, mul_assoc, hpipow,
    mul_rpow zero_le_two pi_pos.le]

private lemma sobolevKernelDiagConst_eq_inv_maternPrefactor {d : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 < s) :
    sobolevKernelDiagConst d s =
      ((2 * π) ^ (d : ℝ) *
        (Gamma ((s - (d : ℝ) / 2) + (d : ℝ) / 2) /
          (π ^ ((d : ℝ) / 2) * Gamma (s - (d : ℝ) / 2))) *
        (1 : ℝ) ^ (2 * (s - (d : ℝ) / 2)))⁻¹ := by
  rw [sobolevKernelDiagConst_def, sub_add_cancel, one_rpow, mul_one]
  have hd : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have h4pi : (4 * π) ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) = (2 * π) ^ (d : ℝ) :=
    four_pi_rpow_half_mul_pi_rpow_half d
  have hpi_ne : π ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have h4pi_ne : (4 * π) ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  have h2pi_ne : (2 * π) ^ (d : ℝ) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  have hg1 : Gamma (s - (d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (sub_pos.mpr hs)).ne'
  have hg2 : Gamma s ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hs_eq : s - (d : ℝ) / 2 = (s * 2 - (d : ℝ)) / 2 := by ring
  rw [hs_eq]
  field_simp
  rw [← h4pi]
  ring

private lemma inv_maternCycleSpectralDensity_one_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (η : E) :
    (Real.maternCycleSpectralDensity (Module.finrank ℝ E)
        (s - (Module.finrank ℝ E : ℝ) / 2) 1 η)⁻¹ =
      sobolevKernelDiagConst (Module.finrank ℝ E) s * (1 + ‖(2 * π) • η‖ ^ 2) ^ s := by
  set d : ℕ := Module.finrank ℝ E
  set ν : ℝ := s - (d : ℝ) / 2
  rw [Real.maternCycleSpectralDensity_def, Real.maternSpectralDensity_def,
    sub_add_cancel, one_rpow, one_pow]
  have hpref :
      ((2 * π) ^ (d : ℝ) *
        (Gamma s / (π ^ ((d : ℝ) / 2) * Gamma ν) *
          (1 / (1 + ‖(2 * π) • η‖ ^ 2) ^ s)))⁻¹ =
      ((2 * π) ^ (d : ℝ) *
        (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
        (1 : ℝ) ^ (2 * ν))⁻¹ * (1 + ‖(2 * π) • η‖ ^ 2) ^ s := by
    have h1 : (1 : ℝ) ^ (2 * ν) = 1 := one_rpow _
    have h2 : ν + (d : ℝ) / 2 = s := sub_add_cancel _ _
    rw [h1, h2]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [hpref, ← sobolevKernelDiagConst_eq_inv_maternPrefactor hs]

end Constants

section SobolevRKHSDef

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The real Sobolev reproducing kernel Hilbert space `H_s(E)` for `s > dim E / 2`, realized on
`Real.MaternRKHS E (sub_pos.mpr hs) one_pos` with the exact Sobolev inner product
`⟪u, v⟫ = (2π)^(-dim E) ∫ Re ⟪û(ξ), v̂(ξ)⟫_ℂ (1 + ‖ξ‖²)^s dξ`. -/
@[ext]
structure SobolevRKHS {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) where
  /-- The underlying unit-scale Matérn RKHS element of smoothness `s - dim E / 2`. -/
  toMatern : Real.MaternRKHS E (sub_pos.mpr hs) one_pos

end SobolevRKHSDef

namespace SobolevRKHS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ} {hs : (Module.finrank ℝ E : ℝ) / 2 < s}

theorem toMatern_injective : Function.Injective (toMatern (E := E) (hs := hs)) :=
  fun _ _ h ↦ SobolevRKHS.ext h

instance : Zero (SobolevRKHS E hs) where zero := ⟨0⟩
instance : Add (SobolevRKHS E hs) where add u v := ⟨u.toMatern + v.toMatern⟩
instance : Neg (SobolevRKHS E hs) where neg u := ⟨-u.toMatern⟩
instance : Sub (SobolevRKHS E hs) where sub u v := ⟨u.toMatern - v.toMatern⟩
instance : SMul ℝ (SobolevRKHS E hs) where smul c u := ⟨c • u.toMatern⟩
instance : SMul ℕ (SobolevRKHS E hs) where smul n u := ⟨n • u.toMatern⟩
instance : SMul ℤ (SobolevRKHS E hs) where smul n u := ⟨n • u.toMatern⟩

@[simp] theorem toMatern_zero : (0 : SobolevRKHS E hs).toMatern = 0 := rfl
@[simp] theorem toMatern_add (u v : SobolevRKHS E hs) :
    (u + v).toMatern = u.toMatern + v.toMatern := rfl
@[simp] theorem toMatern_neg (u : SobolevRKHS E hs) : (-u).toMatern = -u.toMatern := rfl
@[simp] theorem toMatern_sub (u v : SobolevRKHS E hs) :
    (u - v).toMatern = u.toMatern - v.toMatern := rfl
@[simp] theorem toMatern_smul (c : ℝ) (u : SobolevRKHS E hs) :
    (c • u).toMatern = c • u.toMatern := rfl

instance instAddCommGroup : AddCommGroup (SobolevRKHS E hs) :=
  fast_instance% toMatern_injective.addCommGroup _ toMatern_zero toMatern_add toMatern_neg
    toMatern_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (SobolevRKHS E hs) :=
  fast_instance% toMatern_injective.module ℝ
    { toFun := toMatern, map_zero' := toMatern_zero, map_add' := toMatern_add } toMatern_smul

/-- The real Hilbert inner product core on `SobolevRKHS E hs`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (SobolevRKHS E hs) where
  inner u v := (sobolevKernelDiagConst (Module.finrank ℝ E) s)⁻¹ * ⟪u.toMatern, v.toMatern⟫_ℝ
  conj_inner_symm u v := by
    simp only [conj_trivial]
    rw [real_inner_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact mul_nonneg (inv_nonneg.mpr (sobolevKernelDiagConst_pos hs).le) real_inner_self_nonneg
  definite u hu := by
    have hc_ne : (sobolevKernelDiagConst (Module.finrank ℝ E) s)⁻¹ ≠ 0 :=
      inv_ne_zero (sobolevKernelDiagConst_pos hs).ne'
    have hm : ⟪u.toMatern, u.toMatern⟫_ℝ = 0 := (mul_eq_zero.mp hu).resolve_left hc_ne
    exact SobolevRKHS.ext (inner_self_eq_zero.mp hm)
  add_left u v w := by
    simp only [toMatern_add, inner_add_left, mul_add]
  smul_left u v r := by
    simp only [toMatern_smul, inner_smul_left, conj_trivial]
    ring

instance instNormedAddCommGroup : NormedAddCommGroup (SobolevRKHS E hs) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ (SobolevRKHS E hs) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the inner product on `SobolevRKHS E hs` in terms of `toMatern`. -/
theorem inner_def (u v : SobolevRKHS E hs) :
    ⟪u, v⟫_ℝ = (sobolevKernelDiagConst (Module.finrank ℝ E) s)⁻¹ * ⟪u.toMatern, v.toMatern⟫_ℝ :=
  rfl

/-- Exact norm identity `‖u‖ = √((sobolevKernelDiagConst d s)⁻¹) * ‖u.toMatern‖`. -/
theorem norm_eq_sqrt_inv_mul_norm_toMatern (u : SobolevRKHS E hs) :
    ‖u‖ = √((sobolevKernelDiagConst (Module.finrank ℝ E) s)⁻¹) * ‖u.toMatern‖ := by
  have hc : 0 ≤ (sobolevKernelDiagConst (Module.finrank ℝ E) s)⁻¹ :=
    inv_nonneg.mpr (sobolevKernelDiagConst_pos hs).le
  have hsq : ‖u‖ ^ 2 =
      (√((sobolevKernelDiagConst (Module.finrank ℝ E) s)⁻¹) * ‖u.toMatern‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq, mul_pow,
      Real.sq_sqrt hc]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Transport `u.toMatern.toSobolev` to the canonically indexed space
`PaperLib.RealFracSobolev E s`. -/
@[expose]
def toFracSobolev (u : SobolevRKHS E hs) : PaperLib.RealFracSobolev E s :=
  cast (congrArg (PaperLib.RealFracSobolev E) (sub_add_cancel s _)) u.toMatern.toSobolev

lemma cast_realFracSobolev_toLp {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (v : PaperLib.RealFracSobolev E s₁) :
    (cast (congrArg (PaperLib.RealFracSobolev E) h) v).toLp = v.toLp := by
  subst h; rfl

lemma cast_realFracSobolev_fourierLp {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (v : PaperLib.RealFracSobolev E s₁) :
    (cast (congrArg (PaperLib.RealFracSobolev E) h) v).fourierLp = v.fourierLp := by
  subst h; rfl

lemma cast_realFracSobolev_left {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (v : PaperLib.RealFracSobolev E s₁) :
    cast (congrArg (PaperLib.RealFracSobolev E) h.symm)
      (cast (congrArg (PaperLib.RealFracSobolev E) h) v) = v := by
  subst h; rfl

lemma cast_realFracSobolev_right {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (v : PaperLib.RealFracSobolev E s₂) :
    cast (congrArg (PaperLib.RealFracSobolev E) h)
      (cast (congrArg (PaperLib.RealFracSobolev E) h.symm) v) = v := by
  subst h; rfl

lemma cast_realFracSobolev_add {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (v₁ v₂ : PaperLib.RealFracSobolev E s₁) :
    cast (congrArg (PaperLib.RealFracSobolev E) h) (v₁ + v₂) =
      cast (congrArg (PaperLib.RealFracSobolev E) h) v₁ +
        cast (congrArg (PaperLib.RealFracSobolev E) h) v₂ := by
  subst h; rfl

lemma cast_realFracSobolev_smul {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (c : ℝ) (v : PaperLib.RealFracSobolev E s₁) :
    cast (congrArg (PaperLib.RealFracSobolev E) h) (c • v) =
      c • cast (congrArg (PaperLib.RealFracSobolev E) h) v := by
  subst h; rfl

lemma continuous_cast_realFracSobolev {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    Continuous (cast (congrArg (PaperLib.RealFracSobolev E) h)) := by
  subst h; exact continuous_id

/-- `u.toFracSobolev.toLp` agrees with `u.toMatern.toSobolev.toLp`. -/
theorem toFracSobolev_toLp (u : SobolevRKHS E hs) :
    u.toFracSobolev.toLp = u.toMatern.toSobolev.toLp :=
  cast_realFracSobolev_toLp (sub_add_cancel s _) u.toMatern.toSobolev

/-- `u.toFracSobolev.fourierLp` agrees with `u.toMatern.toSobolev.fourierLp`. -/
theorem toFracSobolev_fourierLp (u : SobolevRKHS E hs) :
    u.toFracSobolev.fourierLp = u.toMatern.toSobolev.fourierLp :=
  cast_realFracSobolev_fourierLp (sub_add_cancel s _) u.toMatern.toSobolev

/-- Exact cycle-frequency Fourier integral formula for the inner product on `SobolevRKHS E hs`:
`⟪u, v⟫_ℝ = ∫ η, Re ⟪u.toFracSobolev.fourierLp η, v.toFracSobolev.fourierLp η⟫_ℂ`
`* (1 + ‖(2π) • η‖²)^s`. -/
theorem inner_eq_integral_fourierLp (u v : SobolevRKHS E hs) :
    ⟪u, v⟫_ℝ =
      ∫ η : E, RCLike.re ⟪u.toFracSobolev.fourierLp η, v.toFracSobolev.fourierLp η⟫_ℂ *
        (1 + ‖(2 * π) • η‖ ^ 2) ^ s := by
  set d : ℕ := Module.finrank ℝ E
  set ν : ℝ := s - (d : ℝ) / 2
  set hν : 0 < ν := sub_pos.mpr hs
  set c : ℝ := sobolevKernelDiagConst d s
  have hc_ne : c ≠ 0 := (sobolevKernelDiagConst_pos hs).ne'
  rw [inner_def, Real.MaternRKHS.inner_def, L2.inner_def]
  change c⁻¹ * (Complex.reCLM
    (∫ η : E, ⟪Real.maternWeightedFourier hν one_pos u.toMatern.toSobolev η,
      Real.maternWeightedFourier hν one_pos v.toMatern.toSobolev η⟫_ℂ)) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Real.maternWeightedFourier_ae hν one_pos u.toMatern.toSobolev,
    Real.maternWeightedFourier_ae hν one_pos v.toMatern.toSobolev] with η hu hv
  rw [hu, hv, toFracSobolev_fourierLp u, toFracSobolev_fourierLp v]
  have hfpos := Real.maternCycleSpectralDensity_pos d hν one_pos η
  have hsq : √(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ *
      √(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ =
      (Real.maternCycleSpectralDensity d ν 1 η)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hfpos.le)
  have hinner_c :
      ⟪((√(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℝ) • u.toMatern.toSobolev.fourierLp η),
        ((√(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℝ) • v.toMatern.toSobolev.fourierLp η)⟫_ℂ =
      ((Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℂ) *
        ⟪u.toMatern.toSobolev.fourierLp η, v.toMatern.toSobolev.fourierLp η⟫_ℂ := by
    calc ⟪((√(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℝ) • u.toMatern.toSobolev.fourierLp η),
          ((√(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℝ) • v.toMatern.toSobolev.fourierLp η)⟫_ℂ
        = (((√(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ *
            √(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℝ) : ℂ)) *
          ⟪u.toMatern.toSobolev.fourierLp η, v.toMatern.toSobolev.fourierLp η⟫_ℂ := by
          simp only [RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
          push_cast
          ring
      _ = ((Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℂ) *
            ⟪u.toMatern.toSobolev.fourierLp η, v.toMatern.toSobolev.fourierLp η⟫_ℂ := by
          rw [hsq, Complex.ofReal_inv]
  change c⁻¹ * (⟪((√(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℝ) •
      u.toMatern.toSobolev.fourierLp η),
    ((√(Real.maternCycleSpectralDensity d ν 1 η)⁻¹ : ℝ) •
      v.toMatern.toSobolev.fourierLp η)⟫_ℂ).re = _
  rw [hinner_c, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    inv_maternCycleSpectralDensity_one_eq hs η]
  change c⁻¹ * ((c * (1 + ‖(2 * π) • η‖ ^ 2) ^ s) *
      (⟪u.toMatern.toSobolev.fourierLp η, v.toMatern.toSobolev.fourierLp η⟫_ℂ).re) =
    (⟪u.toMatern.toSobolev.fourierLp η, v.toMatern.toSobolev.fourierLp η⟫_ℂ).re *
      (1 + ‖(2 * π) • η‖ ^ 2) ^ s
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, mul_comm]

/-- The angular-frequency Fourier transform `ξ ↦ u.toFracSobolev.fourierLp ((2π)⁻¹ • ξ)`
matching the normalization `∫ e^{-i ⟪x, ξ⟫} u(x) dx`. -/
@[expose]
def angularFourier (u : SobolevRKHS E hs) (ξ : E) : ℂ :=
  u.toFracSobolev.fourierLp ((2 * π)⁻¹ • ξ)

/-- Exact angular-frequency Fourier integral formula for the inner product on `SobolevRKHS E hs`:
`⟪u, v⟫_ℝ = (2π)^(-dim E) * ∫ ξ, Re ⟪angularFourier u ξ, angularFourier v ξ⟫_ℂ * (1 + ‖ξ‖²)^s`. -/
theorem inner_eq_integral_angularFourier (u v : SobolevRKHS E hs) :
    ⟪u, v⟫_ℝ =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) *
        ∫ ξ : E, RCLike.re ⟪u.angularFourier ξ, v.angularFourier ξ⟫_ℂ *
          (1 + ‖ξ‖ ^ 2) ^ s := by
  set d : ℕ := Module.finrank ℝ E
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [inner_eq_integral_fourierLp u v]
  let g : E → ℝ := fun ξ ↦
    RCLike.re ⟪u.angularFourier ξ, v.angularFourier ξ⟫_ℂ * (1 + ‖ξ‖ ^ 2) ^ s
  have hcomp :
      (fun η : E ↦
        RCLike.re ⟪u.toFracSobolev.fourierLp η, v.toFracSobolev.fourierLp η⟫_ℂ *
          (1 + ‖(2 * π) • η‖ ^ 2) ^ s) =
      fun η : E ↦ g ((2 * π) • η) := by
    ext η
    simp only [g, angularFourier, smul_smul, inv_mul_cancel₀ h2pi.ne', one_smul]
  rw [hcomp, Measure.integral_comp_smul volume g (2 * π), smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos h2pi d)), ← rpow_natCast (2 * π) d, ← rpow_neg h2pi.le]

/-- Canonical continuous linear equivalence
`SobolevRKHS E hs ≃L[ℝ] PaperLib.RealFracSobolev E s`. -/
@[expose]
def sobolevRKHSToFracCLE : SobolevRKHS E hs ≃L[ℝ] PaperLib.RealFracSobolev E s :=
  let eCast : PaperLib.RealFracSobolev E (s - (Module.finrank ℝ E : ℝ) / 2 +
      (Module.finrank ℝ E : ℝ) / 2) ≃L[ℝ] PaperLib.RealFracSobolev E s :=
    { toFun := cast (congrArg (PaperLib.RealFracSobolev E) (sub_add_cancel s _))
      invFun := cast (congrArg (PaperLib.RealFracSobolev E) (sub_add_cancel s _).symm)
      left_inv := cast_realFracSobolev_left (sub_add_cancel s _)
      right_inv := cast_realFracSobolev_right (sub_add_cancel s _)
      map_add' := cast_realFracSobolev_add (sub_add_cancel s _)
      map_smul' := cast_realFracSobolev_smul (sub_add_cancel s _)
      continuous_toFun := continuous_cast_realFracSobolev (sub_add_cancel s _)
      continuous_invFun := continuous_cast_realFracSobolev (sub_add_cancel s _).symm }
  let eM : Real.MaternRKHS E (sub_pos.mpr hs) one_pos ≃L[ℝ] PaperLib.RealFracSobolev E s :=
    (Real.maternRKHSToSobolevCLE (E := E) (sub_pos.mpr hs) one_pos).trans eCast
  let c : ℝ := sobolevKernelDiagConst (Module.finrank ℝ E) s
  let eS : SobolevRKHS E hs ≃L[ℝ] Real.MaternRKHS E (sub_pos.mpr hs) one_pos :=
    { toFun := toMatern
      invFun := SobolevRKHS.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by
        have hlip : LipschitzWith (√c).toNNReal (toMatern (E := E) (hs := hs)) := by
          refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
          rw [dist_eq_norm, dist_eq_norm, ← toMatern_sub,
            norm_eq_sqrt_inv_mul_norm_toMatern (u - v)]
          have hc_pos := sobolevKernelDiagConst_pos hs
          have hcoe : ((√c).toNNReal : ℝ) = √c := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
          rw [hcoe, ← mul_assoc, ← Real.sqrt_mul hc_pos.le,
            mul_inv_cancel₀ hc_pos.ne', Real.sqrt_one, one_mul]
        exact hlip.continuous
      continuous_invFun := by
        have hlip : LipschitzWith (√(c⁻¹)).toNNReal (SobolevRKHS.mk (E := E) (hs := hs)) := by
          refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
          rw [dist_eq_norm, dist_eq_norm]
          change ‖SobolevRKHS.mk (u - v)‖ ≤ _
          rw [norm_eq_sqrt_inv_mul_norm_toMatern]
          have hcoe : ((√(c⁻¹)).toNNReal : ℝ) = √(c⁻¹) :=
            Real.coe_toNNReal _ (Real.sqrt_nonneg _)
          rw [hcoe]
        exact hlip.continuous }
  eS.trans eM

@[simp]
theorem sobolevRKHSToFracCLE_apply (u : SobolevRKHS E hs) :
    sobolevRKHSToFracCLE u = u.toFracSobolev := by
  simp [sobolevRKHSToFracCLE, toFracSobolev]

instance instCompleteSpace : CompleteSpace (SobolevRKHS E hs) := by
  let e := sobolevRKHSToFracCLE (E := E) (hs := hs)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  exact ⟨e.symm v, ((e.symm.continuous.tendsto v).comp hv).congr fun n ↦ e.symm_apply_apply (u n)⟩

/-- Continuous point evaluation at `x : E` on `SobolevRKHS E hs`. -/
@[expose]
def evalCLM (x : E) : SobolevRKHS E hs →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.toMatern x
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
    (√(sobolevKernelDiagConst (Module.finrank ℝ E) s))
    (fun u ↦ by
      have hc_pos := sobolevKernelDiagConst_pos hs
      have h1 : ‖u.toMatern x‖ ≤ ‖u.toMatern‖ := by
        rw [Real.norm_eq_abs, Real.maternRKHS_apply, Real.MaternRKHS.norm_eq]
        exact Real.abs_maternContinuousRep_le (sub_pos.mpr hs) one_pos u.toMatern.toSobolev x
      calc ‖u.toMatern x‖ ≤ ‖u.toMatern‖ := h1
        _ = √(sobolevKernelDiagConst (Module.finrank ℝ E) s) *
              (√((sobolevKernelDiagConst (Module.finrank ℝ E) s)⁻¹) * ‖u.toMatern‖) := by
            rw [← mul_assoc, ← Real.sqrt_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
              Real.sqrt_one, one_mul]
        _ = √(sobolevKernelDiagConst (Module.finrank ℝ E) s) * ‖u‖ := by
            rw [norm_eq_sqrt_inv_mul_norm_toMatern u])

@[simp]
theorem evalCLM_apply (x : E) (u : SobolevRKHS E hs) : evalCLM x u = u.toMatern x := by
  simp [evalCLM]

instance instRKHS : RKHS ℝ (SobolevRKHS E hs) E ℝ where
  coeCLM := ContinuousLinearMap.pi fun x ↦ evalCLM (E := E) (hs := hs) x
  coeCLM_injective := fun u v huv ↦ by
    apply SobolevRKHS.ext
    apply RKHS.ext
    intro x
    have hx := congrFun huv x
    simpa only [ContinuousLinearMap.pi_apply, evalCLM_apply] using hx

/-- Pointwise evaluation of `u : SobolevRKHS E hs` agrees with `u.toMatern x`. -/
theorem coe_apply (u : SobolevRKHS E hs) (x : E) : u x = u.toMatern x := by
  change (RKHS.coeCLM ℝ u) x = _
  simp only [RKHS.coeCLM, ContinuousLinearMap.pi_apply, evalCLM_apply]

/-- Every element of `SobolevRKHS E hs` is a continuous function on `E`. -/
theorem continuous (u : SobolevRKHS E hs) : Continuous (u : E → ℝ) := by
  have heq : (u : E → ℝ) = u.toMatern := funext fun x ↦ coe_apply u x
  rw [heq]
  exact Real.continuous_maternRKHS u.toMatern

/-- The underlying `L²` function `u.toFracSobolev.toLp` agrees almost everywhere with `u`. -/
theorem toLp_ae_eq (u : SobolevRKHS E hs) : u.toFracSobolev.toLp =ᵐ[volume] u := by
  rw [toFracSobolev_toLp]
  filter_upwards [Real.maternRKHS_toLp_ae_eq u.toMatern] with x hx
  rw [hx, coe_apply]

end SobolevRKHS

section ReproducingKernelDef

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The two-point reproducing kernel `d_x(y)` of `SobolevRKHS E hs`. -/
@[expose]
def reproducingKernel {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x y : E) : ℝ :=
  let _ := hs
  sobolevKernelDiagConst (Module.finrank ℝ E) s *
    Real.maternCorrelation (s - (Module.finrank ℝ E : ℝ) / 2) 1 (x - y)

/-- The reproducing kernel vector `d_x ∈ SobolevRKHS E hs` representing evaluation at `x`. -/
@[expose]
def kernelElem {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x : E) :
    SobolevRKHS E hs :=
  ⟨sobolevKernelDiagConst (Module.finrank ℝ E) s •
    Real.maternKerElem (sub_pos.mpr hs) one_pos x⟩

end ReproducingKernelDef

section ReproducingKernelProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional formula for `reproducingKernel`. -/
theorem reproducingKernel_def {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x y : E) :
    reproducingKernel E hs x y =
      sobolevKernelDiagConst (Module.finrank ℝ E) s *
        Real.maternCorrelation (s - (Module.finrank ℝ E : ℝ) / 2) 1 (x - y) := by
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Symmetry `d_x(y) = d_y(x)` of `reproducingKernel`. -/
theorem reproducingKernel_symm {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x y : E) :
    reproducingKernel E hs x y = reproducingKernel E hs y x := by
  rw [reproducingKernel_def, reproducingKernel_def, ← neg_sub y x, Real.maternCorrelation_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Strict positivity `0 < d_x(y)` of `reproducingKernel`. -/
theorem reproducingKernel_pos {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x y : E) :
    0 < reproducingKernel E hs x y :=
  mul_pos (sobolevKernelDiagConst_pos hs)
    (Real.maternCorrelation_pos (sub_pos.mpr hs) one_pos (x - y))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Diagonal value `d_x(x) = Γ(s - d / 2) / ((4π)^(d / 2) Γ(s))`. -/
@[simp]
theorem reproducingKernel_self {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x : E) :
    reproducingKernel E hs x x =
      Gamma (s - (Module.finrank ℝ E : ℝ) / 2) /
        ((4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) * Gamma s) := by
  rw [reproducingKernel_def, sub_self, Real.maternCorrelation_zero, mul_one,
    sobolevKernelDiagConst_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Off-diagonal Bessel representation (`x ≠ y`):
`d_x(y) = ((2π)^(d / 2) 2^(s - 1) Γ(s))⁻¹ * ‖x - y‖^(s - d / 2) * K_{s - d / 2}(‖x - y‖)`. -/
theorem reproducingKernel_of_ne {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    {x y : E} (hxy : x ≠ y) :
    reproducingKernel E hs x y =
      ((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) * 2 ^ (s - 1) * Gamma s)⁻¹ *
        ‖x - y‖ ^ (s - (Module.finrank ℝ E : ℝ) / 2) *
          Real.besselK (s - (Module.finrank ℝ E : ℝ) / 2) ‖x - y‖ := by
  set d : ℕ := Module.finrank ℝ E
  set ν : ℝ := s - (d : ℝ) / 2
  have hν_pos : 0 < ν := sub_pos.mpr hs
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := by linarith
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [reproducingKernel_def, Real.maternCorrelation_of_ne_zero ν 1 hsub, one_mul,
    sobolevKernelDiagConst_def]
  have h4pi : (4 * π) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ (d : ℝ) * π ^ ((d : ℝ) / 2) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [mul_rpow (by positivity) pi_pos.le, h4, ← rpow_mul zero_le_two]
    congr 2; ring
  have h2pi : (2 * π) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) :=
    mul_rpow zero_le_two pi_pos.le
  have h2pow : (2 : ℝ) ^ (1 - ν) / (2 : ℝ) ^ (d : ℝ) =
      ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (s - 1))⁻¹ := by
    rw [← rpow_sub two_pos, ← rpow_add two_pos, ← rpow_neg two_pos.le]
    congr 1; dsimp [ν]; ring
  have hγν : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν_pos).ne'
  have hγs : Gamma s ≠ 0 := (Gamma_pos_of_pos hs_pos).ne'
  have hpi : π ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have h2d : (2 : ℝ) ^ (d : ℝ) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have h2d2 : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have h2s1 : (2 : ℝ) ^ (s - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [h4pi, h2pi]
  calc (Gamma ν / ((2 : ℝ) ^ (d : ℝ) * π ^ ((d : ℝ) / 2) * Gamma s)) *
        ((2 ^ (1 - ν) / Gamma ν) * ‖x - y‖ ^ ν * Real.besselK ν ‖x - y‖)
      = ((2 : ℝ) ^ (1 - ν) / (2 : ℝ) ^ (d : ℝ)) *
          (π ^ ((d : ℝ) / 2) * Gamma s)⁻¹ * ‖x - y‖ ^ ν * Real.besselK ν ‖x - y‖ := by
          field_simp
    _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) * 2 ^ (s - 1) * Gamma s)⁻¹ *
          ‖x - y‖ ^ ν * Real.besselK ν ‖x - y‖ := by
          rw [h2pow]
          field_simp

/-- Pointwise evaluation of `kernelElem E hs x` at `y` equals `reproducingKernel E hs x y`. -/
@[simp]
theorem kernelElem_apply {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x y : E) :
    kernelElem E hs x y = reproducingKernel E hs x y := by
  rw [SobolevRKHS.coe_apply]
  change (RKHS.coeCLM ℝ (sobolevKernelDiagConst (Module.finrank ℝ E) s •
    Real.maternKerElem (sub_pos.mpr hs) one_pos x)) y = _
  rw [(RKHS.coeCLM ℝ).map_smul, Pi.smul_apply, smul_eq_mul]
  change sobolevKernelDiagConst (Module.finrank ℝ E) s *
    (Real.maternKerElem (sub_pos.mpr hs) one_pos x) y = _
  rw [Real.maternKerElem_apply, ← neg_sub x y, Real.maternCorrelation_neg, reproducingKernel_def]

/-- **Exact reproducing property** of `kernelElem E hs x`: `⟪kernelElem E hs x, f⟫_ℝ = f x`. -/
theorem inner_kernelElem_left {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    (x : E) (f : SobolevRKHS E hs) :
    ⟪kernelElem E hs x, f⟫_ℝ = f x := by
  have hc_ne : sobolevKernelDiagConst (Module.finrank ℝ E) s ≠ 0 :=
    (sobolevKernelDiagConst_pos hs).ne'
  rw [SobolevRKHS.inner_def]
  change (sobolevKernelDiagConst (Module.finrank ℝ E) s)⁻¹ *
    ⟪sobolevKernelDiagConst (Module.finrank ℝ E) s •
      Real.maternKerElem (sub_pos.mpr hs) one_pos x, f.toMatern⟫_ℝ = f x
  rw [inner_smul_left, conj_trivial, Real.inner_maternKerElem_left, ← mul_assoc,
    inv_mul_cancel₀ hc_ne, one_mul, SobolevRKHS.coe_apply]

/-- `RKHS.kerFun (SobolevRKHS E hs) x 1` equals `kernelElem E hs x`. -/
theorem kerFun_sobolevRKHS_one {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x : E) :
    RKHS.kerFun (SobolevRKHS E hs) x 1 = kernelElem E hs x := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [RKHS.kerFun_inner, inner_kernelElem_left, RCLike.inner_apply, conj_trivial, mul_one]

/-- Exact scalar reproducing kernel identity `RKHS.kernel (SobolevRKHS E hs) x y 1 = d_x(y)`. -/
@[simp]
theorem kernel_sobolevRKHS_one {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) (x y : E) :
    RKHS.kernel (SobolevRKHS E hs) x y 1 = reproducingKernel E hs x y := by
  rw [← RKHS.kerFun_apply, kerFun_sobolevRKHS_one, kernelElem_apply, reproducingKernel_symm]

/-- Complex Fourier inversion representation for `reproducingKernel`:
`d_x(y) = (1 / (2π)^d) ∫ ξ, exp(i ⟪x - y, ξ⟫) (1 + ‖ξ‖²)^(-s) dξ`. -/
theorem reproducingKernel_eq_integral_cexp {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    (x y : E) :
    ((reproducingKernel E hs x y : ℝ) : ℂ) =
      (1 / (2 * π) ^ Module.finrank ℝ E : ℂ) *
        ∫ ξ : E, Complex.exp ((⟪x - y, ξ⟫_ℝ : ℂ) * Complex.I) *
          ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) := by
  set d : ℕ := Module.finrank ℝ E
  set ν : ℝ := s - (d : ℝ) / 2
  have hν : 0 < ν := sub_pos.mpr hs
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := by linarith
  have hinv := Real.integral_cexp_inner_mul_maternSpectralDensity (E := E) hν one_pos (x - y)
  have hc : ((sobolevKernelDiagConst d s : ℝ) : ℂ) *
      ((Gamma s / (π ^ ((d : ℝ) / 2) * Gamma ν) : ℝ) : ℂ) =
      (1 / (2 * π) ^ d : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hrhs : ((1 / (2 * π) ^ d : ℝ) : ℂ) = (1 / (2 * π) ^ d : ℂ) := by push_cast; rfl
    rw [← hrhs]
    congr 1
    rw [sobolevKernelDiagConst_def]
    have h4pi := four_pi_rpow_half_mul_pi_rpow_half d
    have h4pi_ne : (4 * π) ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
    have hgν : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
    have hgs : Gamma s ≠ 0 := (Gamma_pos_of_pos hs_pos).ne'
    have hpi_ne : π ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
    have hνeq : ν = (s * 2 - (d : ℝ)) / 2 := by dsimp [ν]; ring
    rw [← rpow_natCast (2 * π) d, ← h4pi]
    field_simp
    rw [hνeq]
  rw [reproducingKernel_def, Complex.ofReal_mul, ← hinv, ← integral_const_mul, ← hc,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have h1xi : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := add_nonneg zero_le_one (sq_nonneg _)
  rw [Real.maternSpectralDensity_def, sub_add_cancel, one_rpow, one_pow, one_div,
    real_inner_comm ξ (x - y), ← rpow_neg h1xi]
  push_cast
  ring

/-- Real cosine Fourier inversion representation for `reproducingKernel`:
`d_x(y) = (2π)^(-d) ∫ ξ, cos ⟪x - y, ξ⟫ (1 + ‖ξ‖²)^(-s) dξ`. -/
theorem reproducingKernel_eq_integral_cos {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    (x y : E) :
    reproducingKernel E hs x y =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) *
        ∫ ξ : E, Real.cos ⟪x - y, ξ⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-s) := by
  set d : ℕ := Module.finrank ℝ E
  set ν : ℝ := s - (d : ℝ) / 2
  have hν : 0 < ν := sub_pos.mpr hs
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := by linarith
  have h1xi : ∀ ξ : E, (0 : ℝ) < 1 + ‖ξ‖ ^ 2 :=
    fun ξ ↦ add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hint_m : Integrable (Real.maternSpectralDensity d ν 1 : E → ℝ) :=
    Real.integrable_maternSpectralDensity hν one_pos
  have hint_one : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s)) := by
    set C : ℝ := Gamma s / (π ^ ((d : ℝ) / 2) * Gamma ν)
    have hC : 0 < C := by
      have := Gamma_pos_of_pos hν
      have := Gamma_pos_of_pos hs_pos
      positivity
    have heq : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s)) =
        fun ξ : E ↦ C⁻¹ * Real.maternSpectralDensity d ν 1 ξ := by
      ext ξ
      rw [Real.maternSpectralDensity_def, sub_add_cancel, one_rpow, one_pow, one_div,
        ← rpow_neg (h1xi ξ).le]
      change (1 + ‖ξ‖ ^ 2) ^ (-s) = C⁻¹ * (C * (1 + ‖ξ‖ ^ 2) ^ (-s))
      rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    rw [heq]
    exact hint_m.const_mul C⁻¹
  let F : E → ℝ := fun ξ ↦ Real.cos ⟪x - y, ξ⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-s)
  have hint_c : Integrable (fun ξ : E ↦
      Complex.exp ((⟪x - y, ξ⟫_ℝ : ℂ) * Complex.I) * ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ)) := by
    refine hint_one.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun ξ ↦ Or.inl (h1xi ξ).ne'))).aestronglyMeasurable
    · have hr_nonneg : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-s) := rpow_nonneg (h1xi ξ).le _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
  have hre := congrArg Complex.re (reproducingKernel_eq_integral_cexp (E := E) hs x y)
  rw [Complex.ofReal_re, Complex.mul_re] at hre
  have hc1 : (1 / (2 * π) ^ d : ℂ).re = (2 * π) ^ (-(d : ℝ)) := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [rpow_neg h2pi_pos.le, rpow_natCast, one_div]
    norm_cast
  have hc2 : (1 / (2 * π) ^ d : ℂ).im = 0 := by norm_cast
  have hint_re : (∫ ξ : E, Complex.exp ((⟪x - y, ξ⟫_ℝ : ℂ) * Complex.I) *
      ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ)).re = ∫ ξ : E, F ξ := by
    change Complex.reCLM (∫ ξ : E, Complex.exp ((⟪x - y, ξ⟫_ℝ : ℂ) * Complex.I) *
      ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    change (Complex.exp ((⟪x - y, ξ⟫_ℝ : ℂ) * Complex.I) *
      (((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hc1, hc2, zero_mul, sub_zero, hint_re] at hre
  exact hre

/-- Strict off-diagonal decay `reproducingKernel E hs x y < reproducingKernel E hs x x` for
distinct points `x ≠ y`. -/
theorem reproducingKernel_lt_self {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    {x y : E} (hxy : x ≠ y) :
    reproducingKernel E hs x y < reproducingKernel E hs x x := by
  rw [reproducingKernel_eq_integral_cos hs x y, reproducingKernel_eq_integral_cos hs x x]
  have h2pi : (0 : ℝ) < (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) := by positivity
  refine mul_lt_mul_of_pos_left ?_ h2pi
  have h1xi : ∀ ξ : E, (0 : ℝ) < 1 + ‖ξ‖ ^ 2 :=
    fun ξ ↦ add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  let g : E → ℝ := fun ξ ↦ (1 - Real.cos ⟪x - y, ξ⟫_ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-s)
  have hg_cont : Continuous g :=
    (continuous_const.sub (Real.continuous_cos.comp (continuous_const.inner continuous_id))).mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun ξ ↦ Or.inl (h1xi ξ).ne')
  have hg_nonneg : ∀ ξ : E, 0 ≤ g ξ := fun ξ ↦
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (rpow_nonneg (h1xi ξ).le _)
  have hint_one : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s)) := by
    have hinv : Integrable (Real.maternSpectralDensity (Module.finrank ℝ E)
        (s - (Module.finrank ℝ E : ℝ) / 2) 1 : E → ℝ) :=
      Real.integrable_maternSpectralDensity (sub_pos.mpr hs) one_pos
    have hd_nonneg : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
    have hs_pos : 0 < s := by linarith [sub_pos.mpr hs]
    set C : ℝ := Gamma s / (π ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Gamma (s - (Module.finrank ℝ E : ℝ) / 2))
    have hC : 0 < C := by
      have := Gamma_pos_of_pos (sub_pos.mpr hs)
      have := Gamma_pos_of_pos hs_pos
      positivity
    have heq : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s)) =
        fun ξ : E ↦ C⁻¹ * Real.maternSpectralDensity (Module.finrank ℝ E)
          (s - (Module.finrank ℝ E : ℝ) / 2) 1 ξ := by
      ext ξ
      rw [Real.maternSpectralDensity_def, sub_add_cancel, one_rpow, one_pow, one_div,
        ← rpow_neg (h1xi ξ).le]
      change (1 + ‖ξ‖ ^ 2) ^ (-s) = C⁻¹ * (C * (1 + ‖ξ‖ ^ 2) ^ (-s))
      rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    rw [heq]
    exact hinv.const_mul C⁻¹
  have hint_cos : Integrable (fun ξ : E ↦ Real.cos ⟪x - y, ξ⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-s)) := by
    refine hint_one.mono'
      ((Real.continuous_cos.comp (continuous_const.inner continuous_id)).aestronglyMeasurable.mul
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun ξ ↦ Or.inl (h1xi ξ).ne').aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    have hr_nonneg : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-s) := rpow_nonneg (h1xi ξ).le _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    exact mul_le_of_le_one_left hr_nonneg (Real.abs_cos_le_one _)
  have hint_g : Integrable g := by
    have heq : g = fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s) -
        Real.cos ⟪x - y, ξ⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-s) := by
      ext ξ; dsimp [g]; ring
    rw [heq]
    exact hint_one.sub hint_cos
  have hsub_pos : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsub_pos
  set ξ₀ : E := (π / ‖x - y‖ ^ 2) • (x - y)
  have hξ₀_pos : 0 < g ξ₀ := by
    dsimp [g]
    have hinner : ⟪x - y, ξ₀⟫_ℝ = π := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    rw [hinner, Real.cos_pi, show (1 : ℝ) - (-1) = 2 by norm_num]
    exact mul_pos zero_lt_two (rpow_pos_of_pos (h1xi ξ₀) _)
  have hg_pos : 0 < ∫ ξ : E, g ξ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hg_nonneg hint_g]
    have hopen : IsOpen (Function.support g) := hg_cont.isOpen_support
    have hmem : ξ₀ ∈ Function.support g := Function.mem_support.mpr hξ₀_pos.ne'
    exact IsOpen.measure_pos volume hopen ⟨ξ₀, hmem⟩
  have hdiff : (∫ ξ : E, Real.cos ⟪x - x, ξ⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-s)) -
      (∫ ξ : E, Real.cos ⟪x - y, ξ⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-s)) = ∫ ξ : E, g ξ := by
    simp_rw [sub_self, inner_zero_left, Real.cos_zero, one_mul]
    rw [← integral_sub hint_one hint_cos]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp [g]; ring
  linarith

end ReproducingKernelProps

section NormalApproximateIdentity

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The isotropic multivariate normal density `N(x, σ)(y) = (2πσ)^(-d/2) exp(-‖x - y‖² / (2σ))`
with mean `x` and covariance `σ · Id` for `σ > 0`, realized via `TauCeti.heatKernel (σ / 2)`. -/
@[expose]
def multivariateNormal (σ : ℝ) (x y : E) : ℝ :=
  TauCeti.heatKernel (σ / 2) (x - y)

variable {E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Explicit formula `N(x, σ)(y) = (2πσ)^(-d/2) exp(-‖x - y‖² / (2σ))`. -/
theorem multivariateNormal_def (σ : ℝ) (x y : E) :
    multivariateNormal E σ x y =
      (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * σ)) := by
  rw [multivariateNormal, TauCeti.heatKernel_apply,
    show 4 * π * (σ / 2) = 2 * π * σ by ring,
    show -‖x - y‖ ^ 2 / (4 * (σ / 2)) = -‖x - y‖ ^ 2 / (2 * σ) by ring]

/-- **Gaussian delta-function limit**: for every `f : SobolevRKHS E hs` and `x : E`,
`∫ y, N(x, σ)(y) f(y) dy → f(x)` as `σ → 0⁺`. -/
theorem tendsto_integral_multivariateNormal_mul
    {s : ℝ} {hs : (Module.finrank ℝ E : ℝ) / 2 < s} (f : SobolevRKHS E hs) (x : E) :
    Tendsto (fun σ : ℝ ↦ ∫ y : E, multivariateNormal E σ x y * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have hg_meas : AEStronglyMeasurable (f : E → ℝ) volume :=
    (SobolevRKHS.continuous f).aestronglyMeasurable
  have hg_bound : ∀ᵐ y : E, ‖f y‖ ≤ ‖f.toMatern‖ :=
    ae_of_all _ fun y ↦ by
      rw [SobolevRKHS.coe_apply, Real.maternRKHS_apply, Real.MaternRKHS.norm_eq]
      exact Real.abs_maternContinuousRep_le (sub_pos.mpr hs) one_pos f.toMatern.toSobolev y
  have hconv := TauCeti.tendsto_heatKernel_convolution (E := E) (F := ℝ)
    hg_meas hg_bound (x₀ := x) (SobolevRKHS.continuous f).continuousAt
  have hhalf : Tendsto (fun σ : ℝ ↦ (σ / 2, x)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 x) :=
    Tendsto.prodMk
      (tendsto_nhdsWithin_iff.2
        ⟨((tendsto_id.mono_left nhdsWithin_le_nhds).div_const (2 : ℝ)).trans_eq
            (congrArg nhds (zero_div (2 : ℝ))),
          eventually_mem_nhdsWithin.mono fun _ (hσ : 0 < _) ↦ half_pos hσ⟩)
      tendsto_const_nhds
  refine (hconv.comp hhalf).congr fun σ ↦ ?_
  simp only [Function.comp_apply, multivariateNormal, MeasureTheory.convolution_def,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun z ↦ TauCeti.heatKernel (σ / 2) z * f (x - z)) volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [sub_sub_cancel]

/-- Evaluating the Gaussian approximate identity against the reproducing kernel `d_x` recovers
`d_x(x)` as `σ → 0⁺`. -/
theorem tendsto_integral_multivariateNormal_mul_reproducingKernel
    {s : ℝ} {hs : (Module.finrank ℝ E : ℝ) / 2 < s} (x : E) :
    Tendsto (fun σ : ℝ ↦ ∫ y : E, multivariateNormal E σ x y * reproducingKernel E hs x y)
      (𝓝[>] 0) (𝓝 (reproducingKernel E hs x x)) := by
  simpa only [kernelElem_apply] using
    tendsto_integral_multivariateNormal_mul (E := E) (hs := hs) (kernelElem E hs x) x

end NormalApproximateIdentity

section HalfOrderAndWitnesses

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Half-order Sobolev space `H_{s/2}(E)` for `dim E < s` (so `dim E / 2 < s / 2`). -/
abbrev halfOrderSobolevRKHS {s : ℝ} (hs2 : (Module.finrank ℝ E : ℝ) < s) :=
  SobolevRKHS E (show (Module.finrank ℝ E : ℝ) / 2 < s / 2 by linarith)

/-- Reproducing kernel of the half-order Sobolev space `H_{s/2}(E)` for `dim E < s`. -/
abbrev halfOrderReproducingKernel {s : ℝ} (hs2 : (Module.finrank ℝ E : ℝ) < s) (x y : E) : ℝ :=
  reproducingKernel E (show (Module.finrank ℝ E : ℝ) / 2 < s / 2 by linarith) x y

/-- Reproducing kernel vector of the half-order Sobolev space `H_{s/2}(E)` for `dim E < s`. -/
abbrev halfOrderKernelElem {s : ℝ} (hs2 : (Module.finrank ℝ E : ℝ) < s) (x : E) :
    halfOrderSobolevRKHS E hs2 :=
  kernelElem E (show (Module.finrank ℝ E : ℝ) / 2 < s / 2 by linarith) x

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with `d / 2 < s`, the reproducing
kernel element `kernelElem` at `0` is nonzero and has strictly positive squared norm. -/
theorem kernelElem_euclideanSpace_ne_zero {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 < s) :
    kernelElem (EuclideanSpace ℝ (Fin d)) hs 0 ≠ 0 ∧
      0 < ‖kernelElem (EuclideanSpace ℝ (Fin d)) hs 0‖ ^ 2 := by
  have _ : Fact (0 < d) := ⟨hd⟩
  have hsq : ‖kernelElem (EuclideanSpace ℝ (Fin d)) hs 0‖ ^ 2 =
      reproducingKernel (EuclideanSpace ℝ (Fin d)) hs 0 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_kernelElem_left, kernelElem_apply]
  have hpos : 0 < ‖kernelElem (EuclideanSpace ℝ (Fin d)) hs 0‖ ^ 2 := by
    rw [hsq]
    exact reproducingKernel_pos hs 0 0
  refine ⟨fun h ↦ ?_, hpos⟩
  rw [h, norm_zero, sq, mul_zero] at hpos
  exact lt_irrefl 0 hpos

end HalfOrderAndWitnesses

/-- Distinct centers `x ≠ y` in `E` yield distinct reproducing kernel vectors in
`SobolevRKHS E hs`. -/
theorem kernelElem_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) :
    Function.Injective (kernelElem E hs) := by
  intro x y hxy
  by_contra hne
  have hval := congrArg (fun f : SobolevRKHS E hs ↦ f x) hxy
  rw [kernelElem_apply, kernelElem_apply, reproducingKernel_symm hs y x] at hval
  exact absurd hval (reproducingKernel_lt_self hs hne).ne'

end Papers.arxiv_2307_08696

end
