module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Shaozhen Xu, "On
   the bilinear estimate of Ozawa and Rogers for the one-dimensional Klein-Gordon equation and
   some related lower Jacobian estimates", arXiv:2305.12339, https://arxiv.org/abs/2305.12339v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2305_12339.ElementaryInequalities
public import Papers.arxiv_2305_12339.JacobianEstimates
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.PDE.KleinGordonPropagator
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Ozawa–Rogers Change of Variables and Klein–Gordon Plancherel Identity

This module formalizes the foundational frequency-space definitions, the Ozawa–Rogers change of
variables, and the space-time $L^2$ Plancherel identity from Sections 1 and 4 of
Chen, Huang, and Xu (`arXiv:2305.12339`), together with Fourier inversion and $L^2$ unitary-group
identifications with `MeasureTheory.Lp.kleinGordonPropagator` for the free 1D Klein–Gordon
propagator:
1. The 1D Fourier transform $\widehat{f}(\xi) = \int_{\mathbb{R}} f(x) e^{-ix\xi}\,dx$ (with
   `fourierHat_eq_fourierIntegral`, `fourierHat_eq_bochnerFourier`, the $L^2$ extension
   `fourierHatLp`, and `aedisjoint_support_fourierHatLp_of_disjoint`), the free Klein–Gordon
   propagator
   $e^{it\sqrt{1-\Delta}}f(x) = \frac{1}{2\pi}\int_{\mathbb{R}} \widehat{f}(\xi)
   e^{i(x\xi + t\sqrt{1+\xi^2})}\,d\xi$ (together with `kgPropagatorOfHat`), and the symmetrized
   frequency kernel
   $F(\xi_1, \xi_2) = \frac{1}{2}(\widehat{f_1}(\xi_1)\widehat{f_2}(\xi_2) +
   \widehat{f_1}(\xi_2)\widehat{f_2}(\xi_1))$.
2. Grounding and $L^2(\mathbb{R})$ unitary-group identification for `kgPropagator` and
   `kgPropagatorOfHat`: `kgPropagator_zero` and almost-everywhere agreement with
   `MeasureTheory.Lp.kleinGordonPropagator` (`kgPropagator_ae_eq_kleinGordonPropagator`,
   `kgPropagatorOfHat_ae_eq_kleinGordonPropagator`).
3. The Ozawa–Rogers change of variables
   $\Phi(\xi_1, \xi_2) = (\xi_1 + \xi_2, \sqrt{1+\xi_1^2} + \sqrt{1+\xi_2^2})$ on
   $\Omega = \{(\xi_1, \xi_2) \in \mathbb{R}^2 : \xi_1 < \xi_2\}$, its Jacobian determinant
   $J(\xi_1, \xi_2) = \xi_2/\sqrt{1+\xi_2^2} - \xi_1/\sqrt{1+\xi_1^2} > 0$, and its injectivity
   on $\Omega$.
4. Space-time $L^2$ integrability and the Plancherel identity in pushforward,
   frequency-amplitude, product, and Fubini-iterated forms
   (`ozawa_rogers_plancherel_pushforward_ofHat`, `ozawa_rogers_plancherel_pushforward`,
   `ozawa_rogers_plancherel_identity_ofHat`, `ozawa_rogers_plancherel_identity`,
   `ozawa_rogers_plancherel_identity_iterated`).

## Main declarations

* `Papers.arxiv_2305_12339.fourierHat`, `Papers.arxiv_2305_12339.fourierHat_eq_fourierIntegral`,
  `Papers.arxiv_2305_12339.fourierHat_eq_bochnerFourier`,
  `Papers.arxiv_2305_12339.fourierHatLp`, `Papers.arxiv_2305_12339.fourierHatLp_toLp_ae_eq`,
  `Papers.arxiv_2305_12339.aedisjoint_support_fourierHatLp_of_disjoint`:
  the 1D Fourier transform $\widehat{f}$, its canonical normalizations, and its $L^2$ realization.
* `Papers.arxiv_2305_12339.kgPropagatorOfHat`, `Papers.arxiv_2305_12339.kgPropagator`,
  `Papers.arxiv_2305_12339.kgPropagator_zero`,
  `Papers.arxiv_2305_12339.kgPropagator_ae_eq_kleinGordonPropagator`,
  `Papers.arxiv_2305_12339.kgPropagatorOfHat_ae_eq_kleinGordonPropagator`: the 1D Klein–Gordon
  propagator and its almost-everywhere identification with
  `MeasureTheory.Lp.kleinGordonPropagator`.
* `Papers.arxiv_2305_12339.symmFreqKernelOfHat`, `Papers.arxiv_2305_12339.symmFreqKernel`:
  the symmetrized frequency kernel.
* `Papers.arxiv_2305_12339.kgChangeOfVars`, `Papers.arxiv_2305_12339.det_kgChangeOfVarsFDeriv`,
  `Papers.arxiv_2305_12339.abs_det_kgChangeOfVarsFDeriv`,
  `Papers.arxiv_2305_12339.injOn_kgChangeOfVars`:
  the Ozawa–Rogers change of variables on $\Omega$.
* `Papers.arxiv_2305_12339.integrable_norm_sq_kgPropagatorOfHat_mul`,
  `Papers.arxiv_2305_12339.integrable_norm_sq_kgPropagator_mul`,
  `Papers.arxiv_2305_12339.ozawa_rogers_plancherel_pushforward_ofHat`,
  `Papers.arxiv_2305_12339.ozawa_rogers_plancherel_pushforward`,
  `Papers.arxiv_2305_12339.ozawa_rogers_plancherel_identity_ofHat`,
  `Papers.arxiv_2305_12339.ozawa_rogers_plancherel_identity`,
  `Papers.arxiv_2305_12339.ozawa_rogers_plancherel_identity_iterated`: equation .
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_12339

section ContinuityHelpers

theorem continuous_unitSlope : Continuous unitSlope := by
  have hfun : unitSlope = fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2) := funext unitSlope_def
  rw [hfun]
  exact continuous_id.div (by fun_prop) fun x ↦ (sqrt_one_add_sq_pos x).ne'

end ContinuityHelpers

section Definitions

/-- The one-dimensional Fourier transform $\widehat{f}(\xi) = \int_{\mathbb{R}} f(x) e^{-ix\xi}\,dx$
as defined in Section 1 of Chen, Huang, and Xu. -/
@[expose] def fourierHat (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-Complex.I * x * ξ)

theorem fourierHat_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierHat f ξ = ∫ x : ℝ, f x * Complex.exp (-Complex.I * x * ξ) :=
  rfl

/-- Rescaling identity relating `fourierHat` to Mathlib's `𝓕` (`Real.fourierIntegral`):
$\widehat{f}(\xi) = \mathcal{F}f(\xi / (2\pi))$. -/
theorem fourierHat_eq_fourierIntegral (f : ℝ → ℂ) (ξ : ℝ) :
    fourierHat f ξ = 𝓕 f (ξ / (2 * Real.pi)) := by
  rw [fourierHat_def, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (f x)]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

/-- Rescaling identity relating `fourierHat` to the unitary 1D `bochnerFourier`:
$\widehat{f}(\xi) = (2\pi)^{1/2} (\mathcal{F}_B f)(\xi)$. -/
theorem fourierHat_eq_bochnerFourier (f : ℝ → ℂ) (ξ : ℝ) :
    fourierHat f ξ = (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier f ξ := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  rw [fourierHat_def, bochnerFourier_def, Module.finrank_self, Complex.real_smul, ← mul_assoc]
  have hpow : (2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpi_pos]
    norm_num
  have hc1 : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    exact mod_cast hpow
  rw [hc1, one_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The 1D Fourier transform $\widehat{f}$ on $L^2(\mathbb{R})$, normalized to match `fourierHat`
on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$:
$\widehat{f}(\xi) = (2\pi)^{1/2} (\mathcal{F}_B f)(\xi)$. -/
def fourierHatLp (f : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) : ℂ :=
  (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ

theorem fourierHatLp_def (f : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    fourierHatLp f ξ =
      (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ := by
  unfold fourierHatLp
  rfl

/-- On $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, `fourierHatLp` agrees almost everywhere with
`fourierHat`. -/
theorem fourierHatLp_toLp_ae_eq {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    fourierHatLp (hf₂.toLp f) =ᵐ[volume] fourierHat f := by
  filter_upwards [hf.coeFn_bochnerPlancherelEquiv_toLp hf₂] with ξ hξ
  rw [fourierHatLp_def, hξ, fourierHat_eq_bochnerFourier]

/-- The $L^2(\mathbb{R})$ Fourier transform `fourierHatLp f` is square-integrable. -/
theorem memLp_fourierHatLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fourierHatLp f) 2 volume := by
  have hdef : fourierHatLp f =
      fun ξ : ℝ ↦ (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ :=
    funext (fourierHatLp_def f)
  rw [hdef]
  exact (Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ f)).const_mul _

/-- Disjointness of `Function.support (fourierHat f₁)` and `Function.support (fourierHat f₂)`
descends to almost-everywhere disjointness of the $L^2$ Fourier transforms `fourierHatLp`. -/
theorem aedisjoint_support_fourierHatLp_of_disjoint {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁) (hf₁₂ : MemLp f₁ 2)
    (hf₂ : Integrable f₂) (hf₂₂ : MemLp f₂ 2)
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂))) :
    AEDisjoint volume
      (Function.support (fourierHatLp (hf₁₂.toLp f₁)))
      (Function.support (fourierHatLp (hf₂₂.toLp f₂))) := by
  rw [AEDisjoint, ← compl_mem_ae_iff]
  filter_upwards [fourierHatLp_toLp_ae_eq hf₁ hf₁₂, fourierHatLp_toLp_ae_eq hf₂ hf₂₂]
    with ξ hξ₁ hξ₂ hmem
  rcases hmem with ⟨h₁, h₂⟩
  rw [Function.mem_support, hξ₁] at h₁
  rw [Function.mem_support, hξ₂] at h₂
  exact Set.disjoint_left.mp hdisj h₁ h₂

/-- The free one-dimensional Klein–Gordon propagator acting on a frequency-space amplitude $g$:
$$\frac{1}{2\pi} \int_{\mathbb{R}} g(\xi) e^{i(x\xi + t\sqrt{1+\xi^2})}\,d\xi.$$ -/
@[expose] def kgPropagatorOfHat (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, g ξ * Complex.exp (Complex.I * (x * ξ + t * Real.sqrt (1 + ξ ^ 2)))

theorem kgPropagatorOfHat_def (g : ℝ → ℂ) (t x : ℝ) :
    kgPropagatorOfHat g t x =
      (2 * Real.pi)⁻¹ *
        ∫ ξ : ℝ, g ξ * Complex.exp (Complex.I * (x * ξ + t * Real.sqrt (1 + ξ ^ 2))) :=
  rfl

/-- The free one-dimensional Klein–Gordon propagator
$$(e^{it\sqrt{1-\Delta}}f)(x) = \frac{1}{2\pi} \int_{\mathbb{R}} \widehat{f}(\xi)
  e^{i(x\xi + t\sqrt{1+\xi^2})}\,d\xi.$$ -/
@[expose] def kgPropagator (f : ℝ → ℂ) (t x : ℝ) : ℂ :=
  kgPropagatorOfHat (fourierHat f) t x

theorem kgPropagator_eq_kgPropagatorOfHat (f : ℝ → ℂ) (t x : ℝ) :
    kgPropagator f t x = kgPropagatorOfHat (fourierHat f) t x :=
  rfl

theorem kgPropagator_def (f : ℝ → ℂ) (t x : ℝ) :
    kgPropagator f t x =
      (2 * Real.pi)⁻¹ *
        ∫ ξ : ℝ, fourierHat f ξ * Complex.exp (Complex.I * (x * ξ + t * Real.sqrt (1 + ξ ^ 2))) :=
  rfl

private theorem integrable_fourier_of_integrable_fourierHat {f : ℝ → ℂ}
    (hf_hat : Integrable (fourierHat f)) :
    Integrable (𝓕 f) := by
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine (integrable_comp_div_iff (𝓕 f) hpi_ne).mp ?_
  simpa only [← fourierHat_eq_fourierIntegral] using hf_hat

private theorem kgPropagator_eq_fourierInv {f : ℝ → ℂ} (t x : ℝ) :
    kgPropagator f t x =
      𝓕⁻ (fun ξ : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2)) *
          𝓕 f ξ) x := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  let ψ : ℝ → ℂ := fun ξ : ℝ ↦
    Complex.exp (Complex.I * (t : ℂ) * Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2)) * 𝓕 f ξ
  change kgPropagator f t x = 𝓕⁻ ψ x
  rw [kgPropagator_def]
  have heq : (fun ξ : ℝ ↦
      fourierHat f ξ * Complex.exp (Complex.I * (x * ξ + t * Real.sqrt (1 + ξ ^ 2)))) =
      fun ξ : ℝ ↦
        (fun u : ℝ ↦ ψ u * Complex.exp (2 * Real.pi * Complex.I * (x * u)))
          (ξ / (2 * Real.pi)) := by
    ext ξ
    rw [fourierHat_eq_fourierIntegral]
    dsimp only [ψ]
    have hdiv : 2 * Real.pi * (ξ / (2 * Real.pi)) = ξ := mul_div_cancel₀ ξ hpi_ne
    rw [hdiv, mul_comm (Complex.exp _) (𝓕 f _), mul_assoc (𝓕 f _), ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi_ne]
    ring
  rw [heq, Measure.integral_comp_div
    (fun u : ℝ ↦ ψ u * Complex.exp (2 * Real.pi * Complex.I * (x * u))) (2 * Real.pi),
    abs_of_pos hpi_pos, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hpi_ne, Complex.ofReal_one, one_mul,
    Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (ψ u)]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- At $t = 0$, the free Klein–Gordon propagator recovers the initial data $f(x)$ everywhere for
continuous $f \in L^1(\mathbb{R})$ with $\widehat{f} \in L^1(\mathbb{R})$. -/
theorem kgPropagator_zero {f : ℝ → ℂ} (hf : Integrable f) (hf_hat : Integrable (fourierHat f))
    (hf_cont : Continuous f) (x : ℝ) :
    kgPropagator f 0 x = f x := by
  rw [kgPropagator_eq_fourierInv]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  exact hf.fourierInv_fourier_eq (integrable_fourier_of_integrable_fourierHat hf_hat)
    hf_cont.continuousAt

private theorem fourierInv_kleinGordonPropagator_ae_eq {u₀ : Lp ℂ 2 (volume : Measure ℝ)}
    {φ : ℝ → ℂ} (hφ_int : Integrable φ) (hφ₂ : MemLp φ 2)
    (hFu₀ : (⇑(𝓕 u₀ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] φ) (t : ℝ) :
    (fun x : ℝ ↦ 𝓕⁻ (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2)) * φ ξ) x)
      =ᵐ[volume] ⇑(MeasureTheory.Lp.kleinGordonPropagator (E := ℝ) ℂ 1 t u₀) := by
  let m : ℝ → ℂ := fun ξ : ℝ ↦
    Complex.exp (Complex.I * (t : ℂ) * Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2))
  let ψ : ℝ → ℂ := fun ξ : ℝ ↦ m ξ * φ ξ
  have hm_meas : AEStronglyMeasurable m volume := by fun_prop
  have hm_norm : ∀ ξ : ℝ, ‖m ξ‖ = 1 := fun ξ ↦ by
    rw [Complex.norm_exp]
    simp [mul_assoc]
  have hψ_int : Integrable ψ :=
    hφ_int.bdd_mul (c := 1) hm_meas (.of_forall fun ξ ↦ (hm_norm ξ).le)
  have hψ_meas : AEStronglyMeasurable ψ volume := hm_meas.mul hφ_int.aestronglyMeasurable
  have hψ₂ : MemLp ψ 2 := by
    refine hφ₂.congr_norm hψ_meas (.of_forall fun ξ ↦ ?_)
    dsimp only [ψ]
    rw [norm_mul, hm_norm ξ, one_mul]
  let u : Lp ℂ 2 volume := MeasureTheory.Lp.kleinGordonPropagator (E := ℝ) ℂ 1 t u₀
  have hu_fourier : 𝓕 u = hψ₂.toLp ψ := by
    apply Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_fourier_kleinGordonPropagator (E := ℝ) ℂ 1 t u₀,
      hFu₀, hψ₂.coeFn_toLp] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, MeasureTheory.kleinGordonSymbol_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    dsimp only [ψ, m]
    congr 2
    rw [show (1 : ℝ) ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2 = 1 + (2 * Real.pi * ξ) ^ 2 by ring]
    push_cast
    ring
  have hu_ae : (⇑u : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ ψ := by
    have hcont : Continuous (𝓕⁻ ψ) := hψ_int.continuous_fourierInv
    refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq u hcont.locallyIntegrable
      fun φ₀ ↦ ?_
    have hu_eq : (u : 𝓢'(ℝ, ℂ)) = 𝓕⁻ (𝓕 (u : 𝓢'(ℝ, ℂ))) :=
      (FourierTransform.fourierInv_fourier_eq _).symm
    rw [hu_eq, MeasureTheory.Lp.fourier_toTemperedDistribution_eq, hu_fourier,
      MeasureTheory.Lp.fourierInv_toTemperedDistribution_apply (hψ₂.toLp ψ) hψ_int hψ₂.coeFn_toLp
        φ₀]
  exact hu_ae.symm

/-- For $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ with $\widehat{f} \in L^1(\mathbb{R})$, the
free Klein–Gordon propagator `kgPropagator f t` agrees almost everywhere with the canonical $L^2$
propagator `MeasureTheory.Lp.kleinGordonPropagator (E := ℝ) ℂ 1 t (hf₂.toLp f)`. -/
theorem kgPropagator_ae_eq_kleinGordonPropagator {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hf_hat : Integrable (fourierHat f)) (t : ℝ) :
    kgPropagator f t =ᵐ[volume]
      ⇑(MeasureTheory.Lp.kleinGordonPropagator (E := ℝ) ℂ 1 t (hf₂.toLp f)) := by
  have hFf_int : Integrable (𝓕 f) := integrable_fourier_of_integrable_fourierHat hf_hat
  have hFf₂ : MemLp (𝓕 f) 2 := hf.memLp_fourier_two hf₂
  filter_upwards [fourierInv_kleinGordonPropagator_ae_eq hFf_int hFf₂
    (hf.coeFn_fourier_toLp hf₂) t] with x hx
  rw [kgPropagator_eq_fourierInv t x, hx]

/-- For a frequency-space amplitude $g \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$,
`kgPropagatorOfHat g t` agrees almost everywhere with the canonical $L^2$ propagator
`MeasureTheory.Lp.kleinGordonPropagator (E := ℝ) ℂ 1 t` applied to
$\mathcal{F}_B^{-1}((2\pi)^{-1/2} g)$. -/
theorem kgPropagatorOfHat_ae_eq_kleinGordonPropagator {g : ℝ → ℂ} (hg : Integrable g)
    (hg₂ : MemLp g 2) (t : ℝ) :
    kgPropagatorOfHat g t =ᵐ[volume]
      ⇑(MeasureTheory.Lp.kleinGordonPropagator (E := ℝ) ℂ 1 t
        ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm
          (((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) • hg₂.toLp g))) := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  let c : ℂ := (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  let u₀ : Lp ℂ 2 volume := (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (c • hg₂.toLp g)
  let φ : ℝ → ℂ := fun ξ : ℝ ↦ g (2 * Real.pi * ξ)
  have hφ_int : Integrable φ := hg.comp_mul_left' hpi_ne
  have hφ₂ : MemLp φ 2 := by
    have hud := (hg₂.unitaryDilate (E := ℝ) (H := ℂ) hpi_ne).const_smul
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ)
    refine hud.congr_norm hφ_int.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    dsimp only [φ]
    rw [Pi.smul_apply, smul_smul, Module.finrank_self, Nat.cast_one, abs_of_pos hpi_pos,
      smul_eq_mul]
    have hpow : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hpi_pos]
      norm_num
    rw [hpow, one_smul]
  have hFu₀ : (⇑(𝓕 u₀ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] φ := by
    have hpi_inv_ne : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    have h1 : Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hpi_inv_ne
        (𝓕 u₀ : Lp ℂ 2 volume) = c • hg₂.toLp g := by
      change Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hpi_inv_ne
        (Lp.fourierTransformₗᵢ ℝ ℂ u₀) = c • hg₂.toLp g
      rw [← LinearIsometryEquiv.trans_apply (Lp.fourierTransformₗᵢ ℝ ℂ)
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hpi_inv_ne) u₀,
        ← Lp.bochnerPlancherelEquiv_def]
      exact (Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply (c • hg₂.toLp g)
    have h2 : (𝓕 u₀ : Lp ℂ 2 volume) =
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hpi_inv_ne).symm
          (c • hg₂.toLp g) := by
      rw [← h1, LinearIsometryEquiv.symm_apply_apply]
    have h3 := Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ)
      ((2 * Real.pi)⁻¹)⁻¹ (inv_ne_zero hpi_inv_ne) (c • hg₂.toLp g)
    rw [← Lp.dilateLinearIsometryEquiv_symm (2 * Real.pi)⁻¹ hpi_inv_ne, ← h2] at h3
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hpi_ne
    have h4 := hqmp.ae_eq_comp (Lp.coeFn_smul c (hg₂.toLp g))
    have h5 := hqmp.ae_eq_comp hg₂.coeFn_toLp
    filter_upwards [h3, h4, h5] with ξ hξ3 hξ4 hξ5
    dsimp only [Function.comp_apply, φ] at hξ4 hξ5 ⊢
    rw [hξ3]
    simp only [inv_inv, Module.finrank_self, Nat.cast_one, abs_of_pos hpi_pos,
      smul_eq_mul] at hξ4 hξ5 ⊢
    rw [hξ4, Pi.smul_apply, hξ5, smul_eq_mul, Complex.real_smul, ← mul_assoc]
    have hpow : (2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hpi_pos]
      norm_num
    have hc1 : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * c = 1 := by
      dsimp only [c]
      rw [← Complex.ofReal_mul]
      exact mod_cast hpow
    rw [hc1, one_mul]
  let ψ : ℝ → ℂ := fun ξ : ℝ ↦
    Complex.exp (Complex.I * (t : ℂ) * Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2)) * φ ξ
  have hkg_eq : ∀ x : ℝ, kgPropagatorOfHat g t x = 𝓕⁻ ψ x := by
    intro x
    rw [Real.fourierInv_eq']
    have hint_eq :
        (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) • ψ ξ) =
        ∫ ξ : ℝ,
          (fun u : ℝ ↦ g u * Complex.exp (Complex.I * (x * u + t * Real.sqrt (1 + u ^ 2))))
            (2 * Real.pi * ξ) := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      calc
        Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) • ψ ξ
          = g (2 * Real.pi * ξ) *
              (Complex.exp (Complex.I * (t : ℂ) * Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2)) *
                Complex.exp (2 * Real.pi * Complex.I * (x * ξ))) := by
              dsimp only [ψ, φ]
              simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
              rw [show (↑(2 * Real.pi * (x * ξ)) * Complex.I : ℂ) =
                2 * Real.pi * Complex.I * (x * ξ) by push_cast; ring]
              ring
        _ = (fun u : ℝ ↦ g u * Complex.exp (Complex.I * (x * u + t * Real.sqrt (1 + u ^ 2))))
              (2 * Real.pi * ξ) := by
              dsimp only
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    rw [hint_eq, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ g u * Complex.exp (Complex.I * (x * u + t * Real.sqrt (1 + u ^ 2))))
      (2 * Real.pi), abs_of_pos (inv_pos.mpr hpi_pos), Complex.real_smul, kgPropagatorOfHat_def]
  filter_upwards [fourierInv_kleinGordonPropagator_ae_eq hφ_int hφ₂ hFu₀ t] with x hx
  rw [hkg_eq x, hx]

/-- The symmetrized frequency kernel on frequency-space amplitudes $g_1, g_2$:
$$F_{g_1, g_2}(\xi_1, \xi_2) = \frac{1}{2}\left(g_1(\xi_1)g_2(\xi_2) +
  g_1(\xi_2)g_2(\xi_1)\right).$$ -/
@[expose] def symmFreqKernelOfHat (g₁ g₂ : ℝ → ℂ) (ξ₁ ξ₂ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (g₁ ξ₁ * g₂ ξ₂ + g₁ ξ₂ * g₂ ξ₁)

theorem symmFreqKernelOfHat_def (g₁ g₂ : ℝ → ℂ) (ξ₁ ξ₂ : ℝ) :
    symmFreqKernelOfHat g₁ g₂ ξ₁ ξ₂ = (1 / 2 : ℂ) * (g₁ ξ₁ * g₂ ξ₂ + g₁ ξ₂ * g₂ ξ₁) :=
  rfl

/-- Symmetry of `symmFreqKernelOfHat` under exchanging $\xi_1$ and $\xi_2$. -/
theorem symmFreqKernelOfHat_comm (g₁ g₂ : ℝ → ℂ) (ξ₁ ξ₂ : ℝ) :
    symmFreqKernelOfHat g₁ g₂ ξ₂ ξ₁ = symmFreqKernelOfHat g₁ g₂ ξ₁ ξ₂ := by
  unfold symmFreqKernelOfHat
  ring

/-- The symmetrized frequency kernel (Section 4):
$$F(\xi_1, \xi_2) = \frac{1}{2}\left(\widehat{f_1}(\xi_1)\widehat{f_2}(\xi_2) +
  \widehat{f_1}(\xi_2)\widehat{f_2}(\xi_1)\right).$$ -/
@[expose] def symmFreqKernel (f₁ f₂ : ℝ → ℂ) (ξ₁ ξ₂ : ℝ) : ℂ :=
  symmFreqKernelOfHat (fourierHat f₁) (fourierHat f₂) ξ₁ ξ₂

theorem symmFreqKernel_eq_symmFreqKernelOfHat (f₁ f₂ : ℝ → ℂ) (ξ₁ ξ₂ : ℝ) :
    symmFreqKernel f₁ f₂ ξ₁ ξ₂ = symmFreqKernelOfHat (fourierHat f₁) (fourierHat f₂) ξ₁ ξ₂ :=
  rfl

theorem symmFreqKernel_def (f₁ f₂ : ℝ → ℂ) (ξ₁ ξ₂ : ℝ) :
    symmFreqKernel f₁ f₂ ξ₁ ξ₂ =
      (1 / 2 : ℂ) * (fourierHat f₁ ξ₁ * fourierHat f₂ ξ₂ + fourierHat f₁ ξ₂ * fourierHat f₂ ξ₁) :=
  rfl

/-- Symmetry of `symmFreqKernel` under exchanging $\xi_1$ and $\xi_2$. -/
theorem symmFreqKernel_comm (f₁ f₂ : ℝ → ℂ) (ξ₁ ξ₂ : ℝ) :
    symmFreqKernel f₁ f₂ ξ₂ ξ₁ = symmFreqKernel f₁ f₂ ξ₁ ξ₂ :=
  symmFreqKernelOfHat_comm (fourierHat f₁) (fourierHat f₂) ξ₁ ξ₂

private theorem normSq_symmFreqKernelOfHat_of_mul_eq_zero {g₁ g₂ : ℝ → ℂ} {ξ₁ ξ₂ : ℝ}
    (h : g₁ ξ₁ * g₂ ξ₂ = 0 ∨ g₁ ξ₂ * g₂ ξ₁ = 0) :
    ‖symmFreqKernelOfHat g₁ g₂ ξ₁ ξ₂‖ ^ 2 =
      (1 / 4 : ℝ) * (‖g₁ ξ₁‖ ^ 2 * ‖g₂ ξ₂‖ ^ 2 + ‖g₁ ξ₂‖ ^ 2 * ‖g₂ ξ₁‖ ^ 2) := by
  set a := g₁ ξ₁ * g₂ ξ₂
  set b := g₁ ξ₂ * g₂ ξ₁
  have h12 : symmFreqKernelOfHat g₁ g₂ ξ₁ ξ₂ = ((1 / 2 : ℝ) : ℂ) * (a + b) := by
    unfold symmFreqKernelOfHat
    push_cast
    rfl
  rw [h12, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_pow]
  have hnorm_ab : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rcases h with ha | hb
    · rw [ha, zero_add, norm_zero]
      ring
    · rw [hb, add_zero, norm_zero]
      ring
  rw [hnorm_ab]
  simp only [a, b, norm_mul, mul_pow]
  ring

theorem normSq_symmFreqKernelOfHat_ae_of_aedisjoint {g₁ g₂ : ℝ → ℂ}
    (hdisj : AEDisjoint volume (Function.support g₁) (Function.support g₂)) :
    ∀ᵐ p : ℝ × ℝ ∂volume,
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 =
        (1 / 4 : ℝ) * (‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 + ‖g₁ p.2‖ ^ 2 * ‖g₂ p.1‖ ^ 2) := by
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume,
      p.1 ∉ Function.support g₁ ∩ Function.support g₂ := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.mpr hdisj)
  filter_upwards [hae] with p hp
  refine normSq_symmFreqKernelOfHat_of_mul_eq_zero ?_
  by_cases h1 : g₁ p.1 = 0
  · exact Or.inl (by simp [h1])
  · right
    have h2 : g₂ p.1 = 0 := by
      by_contra h2
      exact hp ⟨Function.mem_support.mpr h1, Function.mem_support.mpr h2⟩
    simp [h2]

/-- When $\mathrm{supp}(\widehat{f_1}) \cap \mathrm{supp}(\widehat{f_2}) = \emptyset$,
the cross terms in $|F(\xi_1, \xi_2)|^2$ vanish pointwise:
$$|F(\xi_1, \xi_2)|^2 = \frac{1}{4}\left(|\widehat{f_1}(\xi_1)|^2|\widehat{f_2}(\xi_2)|^2 +
  |\widehat{f_1}(\xi_2)|^2|\widehat{f_2}(\xi_1)|^2\right).$$ -/
theorem normSq_symmFreqKernel_of_disjoint {f₁ f₂ : ℝ → ℂ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (ξ₁ ξ₂ : ℝ) :
    ‖symmFreqKernel f₁ f₂ ξ₁ ξ₂‖ ^ 2 =
      (1 / 4 : ℝ) *
        (‖fourierHat f₁ ξ₁‖ ^ 2 * ‖fourierHat f₂ ξ₂‖ ^ 2 +
          ‖fourierHat f₁ ξ₂‖ ^ 2 * ‖fourierHat f₂ ξ₁‖ ^ 2) := by
  refine normSq_symmFreqKernelOfHat_of_mul_eq_zero ?_
  by_cases ha : fourierHat f₁ ξ₁ * fourierHat f₂ ξ₂ = 0
  · exact Or.inl ha
  · right
    have hf₁ : fourierHat f₁ ξ₁ ≠ 0 := left_ne_zero_of_mul ha
    have h1_not : fourierHat f₂ ξ₁ = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp hdisj hf₁ hne
    simp [h1_not]

end Definitions

section ChangeOfVariables

/-- The Ozawa–Rogers change of variables (Section 4):
$$\Phi(\xi_1, \xi_2) = \left(\xi_1 + \xi_2,\; \sqrt{1+\xi_1^2} + \sqrt{1+\xi_2^2}\right).$$ -/
@[expose] def kgChangeOfVars (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2))

/-- The open half-plane $\Omega = \{(\xi_1, \xi_2) \in \mathbb{R}^2 : \xi_1 < \xi_2\}$. -/
@[expose] def upperHalfFreqPlane : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 < p.2}

/-- `upperHalfFreqPlane` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_upperHalfFreqPlane : IsOpen upperHalfFreqPlane :=
  isOpen_lt continuous_fst continuous_snd

/-- `upperHalfFreqPlane` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_upperHalfFreqPlane : MeasurableSet upperHalfFreqPlane :=
  isOpen_upperHalfFreqPlane.measurableSet

/-- The total derivative $D\Phi(\xi_1, \xi_2)$ of `kgChangeOfVars` at $p = (\xi_1, \xi_2)$. -/
@[expose] def kgChangeOfVarsFDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (unitSlope p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      unitSlope p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (unitSlope x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add (1 : ℝ))
  have h2 := h1.sqrt (one_add_sq_pos x).ne'
  refine h2.congr_deriv ?_
  rw [unitSlope_def]
  have hs : 0 < Real.sqrt (1 + x ^ 2) := sqrt_one_add_sq_pos x
  field_simp [hs.ne']

/-- `kgChangeOfVars` is Fréchet differentiable everywhere on $\mathbb{R} \times \mathbb{R}$ with
derivative `kgChangeOfVarsFDeriv p`. -/
theorem hasFDerivAt_kgChangeOfVars (p : ℝ × ℝ) :
    HasFDerivAt kgChangeOfVars (kgChangeOfVarsFDeriv p) p := by
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have hs1 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (1 + q.1 ^ 2))
      (unitSlope p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasDerivAt_sqrt_one_add_sq p.1).comp_hasFDerivAt p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have hs2 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (1 + q.2 ^ 2))
      (unitSlope p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasDerivAt_sqrt_one_add_sq p.2).comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  exact hf1.prodMk (hs1.add hs2)

/-- The Jacobian determinant of `kgChangeOfVars` at $p = (\xi_1, \xi_2)$ is
$$\det D\Phi(\xi_1, \xi_2) = \frac{\xi_2}{\sqrt{1+\xi_2^2}} - \frac{\xi_1}{\sqrt{1+\xi_1^2}}.$$ -/
theorem det_kgChangeOfVarsFDeriv (p : ℝ × ℝ) :
    (kgChangeOfVarsFDeriv p).det = unitSlope p.2 - unitSlope p.1 := by
  change LinearMap.det (kgChangeOfVarsFDeriv p).toLinearMap = _
  rw [LinearMap.det_finTwoProd]
  simp [kgChangeOfVarsFDeriv]

/-- Everywhere on $\mathbb{R} \times \mathbb{R}$,
$|\det D\Phi(\xi_1, \xi_2)| = J(\xi_1, \xi_2)$. -/
theorem abs_det_kgChangeOfVarsFDeriv (p : ℝ × ℝ) :
    |(kgChangeOfVarsFDeriv p).det| = kgJacobianReal p.1 p.2 := by
  rw [det_kgChangeOfVarsFDeriv, kgJacobianReal_def, abs_sub_comm]

/-- On $\Omega = \{\xi_1 < \xi_2\}$, $\det D\Phi(\xi_1, \xi_2) = J(\xi_1, \xi_2)$. -/
theorem det_kgChangeOfVarsFDeriv_of_mem {p : ℝ × ℝ} (hp : p ∈ upperHalfFreqPlane) :
    (kgChangeOfVarsFDeriv p).det = kgJacobianReal p.1 p.2 := by
  rw [det_kgChangeOfVarsFDeriv, kgJacobianReal_def, abs_sub_comm,
    abs_of_pos (sub_pos.mpr (strictMono_unitSlope hp))]

/-- On $\Omega = \{\xi_1 < \xi_2\}$, $\det D\Phi(\xi_1, \xi_2) > 0$. -/
theorem det_kgChangeOfVarsFDeriv_pos_of_mem {p : ℝ × ℝ} (hp : p ∈ upperHalfFreqPlane) :
    0 < (kgChangeOfVarsFDeriv p).det := by
  rw [det_kgChangeOfVarsFDeriv]
  exact sub_pos.mpr (strictMono_unitSlope hp)

/-- For fixed $s \in \mathbb{R}$, the function $d \mapsto \sqrt{1+(s-d)^2} + \sqrt{1+(s+d)^2}$ is
strictly increasing on $(0, \infty)$. -/
private theorem strictMonoOn_cosh_sum (s : ℝ) :
    StrictMonoOn (fun d : ℝ ↦ Real.sqrt (1 + (s - d) ^ 2) + Real.sqrt (1 + (s + d) ^ 2))
      (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · fun_prop
  · intro d hd
    rw [interior_Ioi] at hd
    have hsub : HasDerivAt (fun t : ℝ ↦ s - t) (-1) d := by
      simpa using (hasDerivAt_id d).const_sub s
    have hadd : HasDerivAt (fun t : ℝ ↦ s + t) 1 d := by
      simpa using (hasDerivAt_id d).const_add s
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + (s - t) ^ 2))
        ((-1 : ℝ) • unitSlope (s - d)) d :=
      (hasDerivAt_sqrt_one_add_sq (s - d)).scomp d hsub
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + (s + t) ^ 2))
        ((1 : ℝ) • unitSlope (s + d)) d :=
      (hasDerivAt_sqrt_one_add_sq (s + d)).scomp d hadd
    have hd12 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + (s - t) ^ 2) + Real.sqrt (1 + (s + t) ^ 2))
        ((-1 : ℝ) • unitSlope (s - d) + (1 : ℝ) • unitSlope (s + d)) d :=
      hd1.add hd2
    rw [hd12.deriv, smul_eq_mul, smul_eq_mul]
    have hlt : s - d < s + d := by linarith [Set.mem_Ioi.mp hd]
    have hsl : unitSlope (s - d) < unitSlope (s + d) := strictMono_unitSlope hlt
    linarith

/-- Injectivity of $\Phi(\xi_1, \xi_2) = (\xi_1 + \xi_2, \sqrt{1+\xi_1^2} + \sqrt{1+\xi_2^2})$
on the open half-plane $\Omega = \{(\xi_1, \xi_2) \in \mathbb{R}^2 : \xi_1 < \xi_2\}$. -/
theorem injOn_kgChangeOfVars : Set.InjOn kgChangeOfVars upperHalfFreqPlane := by
  intro p hp q hq hpq
  have hsum : p.1 + p.2 = q.1 + q.2 := congr_arg Prod.fst hpq
  have hsqrt : Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2) =
      Real.sqrt (1 + q.1 ^ 2) + Real.sqrt (1 + q.2 ^ 2) := congr_arg Prod.snd hpq
  set s := (p.1 + p.2) / 2
  set d₁ := (p.2 - p.1) / 2
  set d₂ := (q.2 - q.1) / 2
  have hd₁_pos : 0 < d₁ := by
    have : p.1 < p.2 := hp
    dsimp only [d₁]
    linarith
  have hd₂_pos : 0 < d₂ := by
    have : q.1 < q.2 := hq
    dsimp only [d₂]
    linarith
  have hp1 : p.1 = s - d₁ := by dsimp only [s, d₁]; ring
  have hp2 : p.2 = s + d₁ := by dsimp only [s, d₁]; ring
  have hq1 : q.1 = s - d₂ := by dsimp only [s, d₂]; linarith
  have hq2 : q.2 = s + d₂ := by dsimp only [s, d₂]; linarith
  rw [hp1, hp2, hq1, hq2] at hsqrt
  have hd_eq : d₁ = d₂ :=
    (strictMonoOn_cosh_sum s).injOn (Set.mem_Ioi.mpr hd₁_pos) (Set.mem_Ioi.mpr hd₂_pos) hsqrt
  ext <;> linarith

end ChangeOfVariables

section SymmetrizedProductIntegral

private theorem integrable_mul_exp_phase {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (t x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      (g₁ p.1 * g₂ p.2) *
        Complex.exp
          (Complex.I * (x * (p.1 + p.2) +
            t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2))))) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) := by
    rw [Measure.volume_eq_prod]
    exact hg₁.mul_prod hg₂
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      Complex.exp
        (Complex.I * (x * (p.1 + p.2) +
          t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))))
      volume := by fun_prop
  refine (hprod.bdd_mul (c := 1) hmeas (.of_forall fun p ↦ ?_)).congr
    (.of_forall fun p ↦ by dsimp only; ring)
  rw [Complex.norm_exp]
  simp

private theorem integrable_symmFreqKernelOfHat {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) :
    Integrable (fun p : ℝ × ℝ ↦ symmFreqKernelOfHat g₁ g₂ p.1 p.2) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) := by
    rw [Measure.volume_eq_prod]
    exact hg₁.mul_prod hg₂
  have h2 : Integrable (fun p : ℝ × ℝ ↦ g₁ p.2 * g₂ p.1) := by
    rw [Measure.volume_eq_prod]
    exact (hg₂.mul_prod hg₁).congr (.of_forall fun p ↦ by dsimp only; ring)
  simpa [symmFreqKernelOfHat] using (h1.add h2).const_mul (1 / 2 : ℂ)

/-- Product of two `kgPropagatorOfHat` evolutions expressed as a 2D oscillatory integral over
$\mathbb{R} \times \mathbb{R}$. -/
theorem kgPropagatorOfHat_mul_eq_integral_prod {g₁ g₂ : ℝ → ℂ} (t x : ℝ) :
    kgPropagatorOfHat g₁ t x * kgPropagatorOfHat g₂ t x =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ p : ℝ × ℝ,
          (g₁ p.1 * g₂ p.2) *
            Complex.exp
              (Complex.I * (x * (p.1 + p.2) +
                t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))) := by
  unfold kgPropagatorOfHat
  have hconst : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) := by
    push_cast
    ring
  have hprod :
      (∫ ξ : ℝ, g₁ ξ * Complex.exp (Complex.I * (x * ξ + t * Real.sqrt (1 + ξ ^ 2)))) *
      (∫ ξ : ℝ, g₂ ξ * Complex.exp (Complex.I * (x * ξ + t * Real.sqrt (1 + ξ ^ 2)))) =
      ∫ p : ℝ × ℝ,
        (g₁ p.1 * Complex.exp (Complex.I * (x * p.1 + t * Real.sqrt (1 + p.1 ^ 2)))) *
        (g₂ p.2 * Complex.exp (Complex.I * (x * p.2 + t * Real.sqrt (1 + p.2 ^ 2)))) := by
    rw [Measure.volume_eq_prod, ← integral_prod_mul]
  rw [mul_mul_mul_comm, hconst, hprod]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  ring

/-- Product of two 1D Klein–Gordon evolutions expressed as a 2D oscillatory integral over
$\mathbb{R} \times \mathbb{R}$. -/
theorem kgPropagator_mul_eq_integral_prod {f₁ f₂ : ℝ → ℂ} (t x : ℝ) :
    kgPropagator f₁ t x * kgPropagator f₂ t x =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ p : ℝ × ℝ,
          (fourierHat f₁ p.1 * fourierHat f₂ p.2) *
            Complex.exp
              (Complex.I * (x * (p.1 + p.2) +
                t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))) :=
  kgPropagatorOfHat_mul_eq_integral_prod t x

/-- Symmetrization of the 2D oscillatory integral for `kgPropagatorOfHat`. -/
theorem kgPropagatorOfHat_mul_eq_integral_symm {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (t x : ℝ) :
    kgPropagatorOfHat g₁ t x * kgPropagatorOfHat g₂ t x =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ p : ℝ × ℝ,
          symmFreqKernelOfHat g₁ g₂ p.1 p.2 *
            Complex.exp
              (Complex.I * (x * (p.1 + p.2) +
                t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))) := by
  let φ : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * (x * (p.1 + p.2) +
      t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2))))
  let f₁₂ : ℝ × ℝ → ℂ := fun p ↦ (g₁ p.1 * g₂ p.2) * φ p
  let f₂₁ : ℝ × ℝ → ℂ := fun p ↦ (g₁ p.2 * g₂ p.1) * φ p
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have hswap : ∫ p : ℝ × ℝ, f₂₁ p = ∫ p : ℝ × ℝ, f₁₂ p := by
    rw [← hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f₁₂]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [f₁₂, f₂₁, φ, Prod.fst_swap, Prod.snd_swap]
    congr 2
    ring
  have hint1 : Integrable f₁₂ := integrable_mul_exp_phase hg₁ hg₂ t x
  have hint2 : Integrable f₂₁ := by
    refine ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint1).congr
      (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, f₁₂, f₂₁, φ, Prod.fst_swap, Prod.snd_swap]
    congr 2
    ring
  have hsplit : (fun p : ℝ × ℝ ↦ symmFreqKernelOfHat g₁ g₂ p.1 p.2 * φ p) =
      fun p ↦ (1 / 2 : ℂ) * (f₁₂ p + f₂₁ p) := by
    ext p
    unfold symmFreqKernelOfHat
    dsimp only [f₁₂, f₂₁]
    ring
  change kgPropagatorOfHat g₁ t x * kgPropagatorOfHat g₂ t x =
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, symmFreqKernelOfHat g₁ g₂ p.1 p.2 * φ p
  rw [kgPropagatorOfHat_mul_eq_integral_prod (g₁ := g₁) (g₂ := g₂) t x]
  congr 1
  rw [hsplit, integral_const_mul, integral_add hint1 hint2, hswap, ← two_mul]
  ring

/-- Symmetrization of the 2D oscillatory integral (Section 4):
$$e^{it\sqrt{1-\Delta}}f_1(x)e^{it\sqrt{1-\Delta}}f_2(x) =
  \frac{1}{(2\pi)^2} \int_{\mathbb{R}^2} F(\xi_1, \xi_2)
  e^{i(x(\xi_1+\xi_2) + t(\sqrt{1+\xi_1^2}+\sqrt{1+\xi_2^2}))}\,d\xi_1\,d\xi_2.$$ -/
theorem kgPropagator_mul_eq_integral_symm {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂)) (t x : ℝ) :
    kgPropagator f₁ t x * kgPropagator f₂ t x =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ p : ℝ × ℝ,
          symmFreqKernel f₁ f₂ p.1 p.2 *
            Complex.exp
              (Complex.I * (x * (p.1 + p.2) +
                t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))) :=
  kgPropagatorOfHat_mul_eq_integral_symm hf₁ hf₂ t x

/-- The diagonal $\{(\xi_1, \xi_2) \in \mathbb{R}^2 : \xi_1 = \xi_2\}$ has 2D Lebesgue measure
zero. -/
theorem volume_diag_eq_zero : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  simp [Set.preimage]

/-- Folding a symmetric integrable function onto $\Omega = \{\xi_1 < \xi_2\}$:
$\int_{\mathbb{R}^2} H(p)\,dp = 2 \int_{\Omega} H(p)\,dp$. -/
theorem integral_eq_two_mul_setIntegral_upperHalf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : ℝ × ℝ → E} (hH_int : Integrable H)
    (hH_symm : ∀ ξ₁ ξ₂ : ℝ, H (ξ₂, ξ₁) = H (ξ₁, ξ₂)) :
    ∫ p : ℝ × ℝ, H p = (2 : ℝ) • ∫ p in upperHalfFreqPlane, H p := by
  let Ω₁ : Set (ℝ × ℝ) := upperHalfFreqPlane
  let Ω₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
  have hΩ₁ : MeasurableSet Ω₁ := measurableSet_upperHalfFreqPlane
  have hΩ₂ : MeasurableSet Ω₂ := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hD : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hunion : Ω₁ ∪ Ω₂ ∪ D = Set.univ := by
    ext ⟨a, b⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Ω₁, Ω₂, D,
      upperHalfFreqPlane]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj₁₂ : Disjoint Ω₁ Ω₂ := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (show p.1 < p.2 from hp1) (show p.2 < p.1 from hp2)
  have hdisj₁₂D : Disjoint (Ω₁ ∪ Ω₂) D := by
    rw [Set.disjoint_left]
    intro p hp12 hpD
    rcases hp12 with hp1 | hp2
    · exact ne_of_lt (show p.1 < p.2 from hp1) (show p.1 = p.2 from hpD)
    · exact ne_of_gt (show p.2 < p.1 from hp2) (show p.1 = p.2 from hpD)
  have hswap_eq : ∫ p in Ω₂, H p = ∫ p in Ω₁, H p := by
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' Ω₁ = Ω₂ := by
      ext ⟨a, b⟩
      rfl
    rw [← hpre, ← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding H Ω₁]
    refine setIntegral_congr_fun hΩ₂ fun p _ ↦ ?_
    exact (hH_symm p.1 p.2).symm
  have hD_zero : ∫ p in D, H p = 0 :=
    setIntegral_measure_zero H volume_diag_eq_zero
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hdisj₁₂D hD hH_int.integrableOn hH_int.integrableOn,
    setIntegral_union hdisj₁₂ hΩ₂ hH_int.integrableOn hH_int.integrableOn,
    hswap_eq, hD_zero, add_zero, two_smul]

/-- Folding the oscillatory product integral for `kgPropagatorOfHat` onto
$\Omega = \{\xi_1 < \xi_2\}$. -/
theorem kgPropagatorOfHat_mul_eq_integral_upperHalf {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (t x : ℝ) :
    kgPropagatorOfHat g₁ t x * kgPropagatorOfHat g₂ t x =
      (2 / (2 * Real.pi) ^ 2 : ℂ) *
        ∫ p in upperHalfFreqPlane,
          symmFreqKernelOfHat g₁ g₂ p.1 p.2 *
            Complex.exp
              (Complex.I * (x * (p.1 + p.2) +
                t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))) := by
  have hsymm := kgPropagatorOfHat_mul_eq_integral_symm hg₁ hg₂ t x
  let H : ℝ × ℝ → ℂ := fun p ↦
    symmFreqKernelOfHat g₁ g₂ p.1 p.2 *
      Complex.exp
        (Complex.I * (x * (p.1 + p.2) + t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2))))
  have hH_int : Integrable H := by
    have hF_int := integrable_symmFreqKernelOfHat hg₁ hg₂
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        Complex.exp
          (Complex.I * (x * (p.1 + p.2) + t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))))
        volume := by fun_prop
    refine (hF_int.bdd_mul (c := 1) hmeas (.of_forall fun p ↦ ?_)).congr (.of_forall fun p ↦ by
      dsimp only [H]
      ring)
    rw [Complex.norm_exp]
    simp
  have hH_symm : ∀ ξ₁ ξ₂ : ℝ, H (ξ₂, ξ₁) = H (ξ₁, ξ₂) := by
    intro ξ₁ ξ₂
    dsimp only [H]
    rw [symmFreqKernelOfHat_comm]
    congr 2
    ring
  rw [hsymm, integral_eq_two_mul_setIntegral_upperHalf hH_int hH_symm, Complex.real_smul]
  push_cast
  ring

/-- Folding the oscillatory product integral onto $\Omega = \{\xi_1 < \xi_2\}$ (Section 4):
$$e^{it\sqrt{1-\Delta}}f_1(x)e^{it\sqrt{1-\Delta}}f_2(x) =
  \frac{2}{(2\pi)^2} \int_{\{\xi_2 > \xi_1\}} F(\xi_1, \xi_2)
  e^{i(x(\xi_1+\xi_2) + t(\sqrt{1+\xi_1^2}+\sqrt{1+\xi_2^2}))}\,d\xi_1\,d\xi_2.$$ -/
theorem kgPropagator_mul_eq_integral_upperHalf {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂)) (t x : ℝ) :
    kgPropagator f₁ t x * kgPropagator f₂ t x =
      (2 / (2 * Real.pi) ^ 2 : ℂ) *
        ∫ p in upperHalfFreqPlane,
          symmFreqKernel f₁ f₂ p.1 p.2 *
            Complex.exp
              (Complex.I * (x * (p.1 + p.2) +
                t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))) :=
  kgPropagatorOfHat_mul_eq_integral_upperHalf hf₁ hf₂ t x

end SymmetrizedProductIntegral

section PlancherelIdentity

/-- The pushed-forward frequency amplitude on $\mathbb{R} \times \mathbb{R}$ supported on
$\Phi(\Omega)$ for general frequency amplitudes $g_1, g_2$. -/
def pushforwardFreqDensityOfHat (g₁ g₂ : ℝ → ℂ) (η : ℝ × ℝ) : ℂ := by
  classical
  exact if η ∈ kgChangeOfVars '' upperHalfFreqPlane then
    let p := Function.invFunOn kgChangeOfVars upperHalfFreqPlane η
    symmFreqKernelOfHat g₁ g₂ p.1 p.2 / (kgJacobianReal p.1 p.2 : ℂ)
  else 0

theorem pushforwardFreqDensityOfHat_apply_of_mem {g₁ g₂ : ℝ → ℂ} {p : ℝ × ℝ}
    (hp : p ∈ upperHalfFreqPlane) :
    pushforwardFreqDensityOfHat g₁ g₂ (kgChangeOfVars p) =
      symmFreqKernelOfHat g₁ g₂ p.1 p.2 / (kgJacobianReal p.1 p.2 : ℂ) := by
  classical
  have himg : kgChangeOfVars p ∈ kgChangeOfVars '' upperHalfFreqPlane := ⟨p, hp, rfl⟩
  simp only [pushforwardFreqDensityOfHat, himg, ↓reduceIte]
  rw [injOn_kgChangeOfVars.leftInvOn_invFunOn hp]

theorem pushforwardFreqDensityOfHat_apply_of_not_mem {g₁ g₂ : ℝ → ℂ} {η : ℝ × ℝ}
    (hη : η ∉ kgChangeOfVars '' upperHalfFreqPlane) :
    pushforwardFreqDensityOfHat g₁ g₂ η = 0 := by
  classical
  simp [pushforwardFreqDensityOfHat, hη]

/-- The pushed-forward frequency amplitude on $\mathbb{R} \times \mathbb{R}$ supported on
$\Phi(\Omega)$:
$$G(\eta_1, \eta_2) = \begin{cases}
  F(\xi_1, \xi_2) / J(\xi_1, \xi_2) &
    \text{if } (\eta_1, \eta_2) = \Phi(\xi_1, \xi_2),\; \xi_1 < \xi_2, \\
  0 & \text{otherwise.}
\end{cases}$$ -/
def pushforwardFreqDensity (f₁ f₂ : ℝ → ℂ) (η : ℝ × ℝ) : ℂ :=
  pushforwardFreqDensityOfHat (fourierHat f₁) (fourierHat f₂) η

theorem pushforwardFreqDensity_apply_of_mem {f₁ f₂ : ℝ → ℂ} {p : ℝ × ℝ}
    (hp : p ∈ upperHalfFreqPlane) :
    pushforwardFreqDensity f₁ f₂ (kgChangeOfVars p) =
      symmFreqKernel f₁ f₂ p.1 p.2 / (kgJacobianReal p.1 p.2 : ℂ) :=
  pushforwardFreqDensityOfHat_apply_of_mem hp

theorem pushforwardFreqDensity_apply_of_not_mem {f₁ f₂ : ℝ → ℂ} {η : ℝ × ℝ}
    (hη : η ∉ kgChangeOfVars '' upperHalfFreqPlane) :
    pushforwardFreqDensity f₁ f₂ η = 0 :=
  pushforwardFreqDensityOfHat_apply_of_not_mem hη

private theorem measurableEmbedding_kgChangeOfVars :
    MeasurableEmbedding (upperHalfFreqPlane.domRestrict kgChangeOfVars) :=
  measurableEmbedding_of_fderivWithin measurableSet_upperHalfFreqPlane
    (fun p _ ↦ (hasFDerivAt_kgChangeOfVars p).hasFDerivWithinAt) injOn_kgChangeOfVars

private theorem measurableSet_image_kgChangeOfVars :
    MeasurableSet (kgChangeOfVars '' upperHalfFreqPlane) := by
  have heq : Set.range (upperHalfFreqPlane.domRestrict kgChangeOfVars) =
      kgChangeOfVars '' upperHalfFreqPlane :=
    Set.range_domRestrict kgChangeOfVars upperHalfFreqPlane
  rw [← heq]
  exact measurableEmbedding_kgChangeOfVars.measurableSet_range

private theorem kgJacobianReal_pos_of_mem {p : ℝ × ℝ} (hp : p ∈ upperHalfFreqPlane) :
    0 < kgJacobianReal p.1 p.2 := by
  rw [← det_kgChangeOfVarsFDeriv_of_mem hp]
  exact det_kgChangeOfVarsFDeriv_pos_of_mem hp

private theorem abs_det_smul_pushforwardFreqDensityOfHat {g₁ g₂ : ℝ → ℂ} {p : ℝ × ℝ}
    (hp : p ∈ upperHalfFreqPlane) :
    |(kgChangeOfVarsFDeriv p).det| • pushforwardFreqDensityOfHat g₁ g₂ (kgChangeOfVars p) =
      symmFreqKernelOfHat g₁ g₂ p.1 p.2 := by
  have hJ_pos := kgJacobianReal_pos_of_mem hp
  rw [abs_det_kgChangeOfVarsFDeriv p, pushforwardFreqDensityOfHat_apply_of_mem hp,
    Complex.real_smul]
  field_simp [show (kgJacobianReal p.1 p.2 : ℂ) ≠ 0 by exact_mod_cast hJ_pos.ne']

private theorem abs_det_smul_norm_sq_pushforwardFreqDensityOfHat {g₁ g₂ : ℝ → ℂ} {p : ℝ × ℝ}
    (hp : p ∈ upperHalfFreqPlane) :
    |(kgChangeOfVarsFDeriv p).det| •
        ‖pushforwardFreqDensityOfHat g₁ g₂ (kgChangeOfVars p)‖ ^ 2 =
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2 := by
  have hJ_pos := kgJacobianReal_pos_of_mem hp
  rw [abs_det_kgChangeOfVarsFDeriv p, pushforwardFreqDensityOfHat_apply_of_mem hp,
    smul_eq_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hJ_pos.le, div_pow]
  field_simp [hJ_pos.ne']

private theorem plancherel_ofHat_aux {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane) :
    Integrable (fun q : ℝ × ℝ ↦
      ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2) ∧
    (∫ q : ℝ × ℝ, ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2 =
      4 / (2 * Real.pi) ^ 2 *
        ∫ η in kgChangeOfVars '' upperHalfFreqPlane,
          ‖pushforwardFreqDensityOfHat g₁ g₂ η‖ ^ 2) ∧
    (∫ η in kgChangeOfVars '' upperHalfFreqPlane,
      ‖pushforwardFreqDensityOfHat g₁ g₂ η‖ ^ 2 =
      ∫ p in upperHalfFreqPlane,
        ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [← (MeasureTheory.volume_preserving_finTwoArrow ℝ).map_eq]
    exact Measure.MapLinearEquiv.isAddHaarMeasure
      (μ := (volume : Measure (Fin 2 → ℝ))) (LinearEquiv.finTwoArrow ℝ ℝ)
  set G : ℝ × ℝ → ℂ := pushforwardFreqDensityOfHat g₁ g₂ with hG_def
  have hF_int := integrable_symmFreqKernelOfHat hg₁ hg₂
  have hG_intOn : IntegrableOn G (kgChangeOfVars '' upperHalfFreqPlane) := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_upperHalfFreqPlane
      (fun p _ ↦ (hasFDerivAt_kgChangeOfVars p).hasFDerivWithinAt) injOn_kgChangeOfVars]
    exact hF_int.integrableOn.congr_fun
      (fun p hp ↦ (abs_det_smul_pushforwardFreqDensityOfHat hp).symm)
      measurableSet_upperHalfFreqPlane
  have hG_int : Integrable G := by
    rw [← integrableOn_univ, ← Set.union_compl_self (kgChangeOfVars '' upperHalfFreqPlane)]
    exact hG_intOn.union (integrableOn_zero.congr_fun
      (fun η hη ↦ (pushforwardFreqDensityOfHat_apply_of_not_mem hη).symm)
      measurableSet_image_kgChangeOfVars.compl)
  have hG_sq_intOn : IntegrableOn (fun η : ℝ × ℝ ↦ ‖G η‖ ^ 2)
      (kgChangeOfVars '' upperHalfFreqPlane) := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_upperHalfFreqPlane
      (fun p _ ↦ (hasFDerivAt_kgChangeOfVars p).hasFDerivWithinAt) injOn_kgChangeOfVars]
    exact hkernel.congr_fun
      (fun p hp ↦ (abs_det_smul_norm_sq_pushforwardFreqDensityOfHat hp).symm)
      measurableSet_upperHalfFreqPlane
  have hG_sq_int : Integrable (fun η : ℝ × ℝ ↦ ‖G η‖ ^ 2) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (kgChangeOfVars '' upperHalfFreqPlane)]
    exact hG_sq_intOn.union (integrableOn_zero.congr_fun (fun η hη ↦ by
      simp [G, pushforwardFreqDensityOfHat_apply_of_not_mem hη])
      measurableSet_image_kgChangeOfVars.compl)
  have hG_sq_img_eq :
      ∫ η in kgChangeOfVars '' upperHalfFreqPlane, ‖G η‖ ^ 2 =
        ∫ p in upperHalfFreqPlane,
          ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2 := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upperHalfFreqPlane
      (fun p _ ↦ (hasFDerivAt_kgChangeOfVars p).hasFDerivWithinAt) injOn_kgChangeOfVars]
    exact setIntegral_congr_fun measurableSet_upperHalfFreqPlane
      fun p hp ↦ abs_det_smul_norm_sq_pushforwardFreqDensityOfHat hp
  have hG_sq_eq :
      ∫ η : ℝ × ℝ, ‖G η‖ ^ 2 = ∫ η in kgChangeOfVars '' upperHalfFreqPlane, ‖G η‖ ^ 2 := by
    rw [← setIntegral_univ, ← Set.union_compl_self (kgChangeOfVars '' upperHalfFreqPlane),
      setIntegral_union disjoint_compl_right measurableSet_image_kgChangeOfVars.compl
        hG_sq_intOn hG_sq_int.integrableOn]
    have hzero : ∫ η in (kgChangeOfVars '' upperHalfFreqPlane)ᶜ, ‖G η‖ ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
      simp [G, pushforwardFreqDensityOfHat_apply_of_not_mem hη]
    rw [hzero, add_zero]
  let e₂ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he₂ : MeasurePreserving e₂ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  let G_eucl : EuclideanSpace ℝ (Fin 2) → ℂ := G ∘ e₂
  have hG_eucl_int : Integrable G_eucl :=
    (he₂.integrable_comp_emb e₂.measurableEmbedding).mpr hG_int
  have hG_eucl_sq_int : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖G_eucl v‖ ^ 2) :=
    (he₂.integrable_comp_emb e₂.measurableEmbedding).mpr hG_sq_int
  have hG_eucl_memLp : MemLp G_eucl 2 :=
    (memLp_two_iff_integrable_sq_norm hG_eucl_int.aestronglyMeasurable).mpr hG_eucl_sq_int
  have hpointwise : ∀ t x : ℝ,
      kgPropagatorOfHat g₁ t x * kgPropagatorOfHat g₂ t x =
        ((2 / (2 * Real.pi) : ℝ) : ℂ) * bochnerFourier G_eucl (e₂.symm (-x, -t)) := by
    intro t x
    rw [kgPropagatorOfHat_mul_eq_integral_upperHalf hg₁ hg₂ t x]
    have hcov :
        ∫ p in upperHalfFreqPlane,
          symmFreqKernelOfHat g₁ g₂ p.1 p.2 *
            Complex.exp
              (Complex.I * (x * (p.1 + p.2) +
                t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))) =
        ∫ η : ℝ × ℝ, G η * Complex.exp (Complex.I * (x * η.1 + t * η.2)) := by
      have h1 :
          ∫ η in kgChangeOfVars '' upperHalfFreqPlane,
            G η * Complex.exp (Complex.I * (x * η.1 + t * η.2)) =
          ∫ p in upperHalfFreqPlane,
            symmFreqKernelOfHat g₁ g₂ p.1 p.2 *
              Complex.exp
                (Complex.I * (x * (p.1 + p.2) +
                  t * (Real.sqrt (1 + p.1 ^ 2) + Real.sqrt (1 + p.2 ^ 2)))) := by
        rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upperHalfFreqPlane
          (fun p _ ↦ (hasFDerivAt_kgChangeOfVars p).hasFDerivWithinAt) injOn_kgChangeOfVars]
        refine setIntegral_congr_fun measurableSet_upperHalfFreqPlane fun p hp ↦ ?_
        rw [← smul_mul_assoc, hG_def, abs_det_smul_pushforwardFreqDensityOfHat hp]
        dsimp only [kgChangeOfVars]
        push_cast
        rfl
      have hG_exp_int : Integrable (fun η : ℝ × ℝ ↦
          G η * Complex.exp (Complex.I * (x * η.1 + t * η.2))) := by
        have hmeas : AEStronglyMeasurable (fun η : ℝ × ℝ ↦
            Complex.exp (Complex.I * (x * η.1 + t * η.2))) volume := by
          fun_prop
        refine (hG_int.bdd_mul (c := 1) hmeas (.of_forall fun η ↦ ?_)).congr
          (.of_forall fun η ↦ by dsimp only; ring)
        rw [Complex.norm_exp]
        simp
      rw [← h1]
      conv_rhs =>
        rw [← setIntegral_univ, ← Set.union_compl_self (kgChangeOfVars '' upperHalfFreqPlane),
          setIntegral_union disjoint_compl_right measurableSet_image_kgChangeOfVars.compl
            hG_exp_int.integrableOn hG_exp_int.integrableOn]
      have hzero : ∫ η in (kgChangeOfVars '' upperHalfFreqPlane)ᶜ,
          G η * Complex.exp (Complex.I * (x * η.1 + t * η.2)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
        simp [G, pushforwardFreqDensityOfHat_apply_of_not_mem hη]
      rw [hzero, add_zero]
    rw [hcov, bochnerFourier_def, finrank_euclideanSpace_fin]
    have hpi_pow : (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    rw [hpi_pow, Complex.real_smul, ← he₂.integral_comp' (fun η : ℝ × ℝ ↦
      G η * Complex.exp (Complex.I * (x * η.1 + t * η.2)))]
    have hcoeff : (2 / (2 * Real.pi) ^ 2 : ℂ) =
        ((2 / (2 * Real.pi) : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcoeff, mul_assoc]
    congr 2
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [Function.comp_apply, G_eucl]
    have hv : e₂ v = (v 0, v 1) := rfl
    have hinner : ⟪v, e₂.symm (-x, -t)⟫_ℝ = -(x * v 0 + t * v 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have h0 : (e₂.symm (-x, -t)) 0 = -x := rfl
      have h1 : (e₂.symm (-x, -t)) 1 = -t := rfl
      simp only [h0, h1, RCLike.inner_apply, conj_trivial]
      ring
    rw [hv, hinner, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  let swapSign : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.prodComm.trans (MeasurableEquiv.neg (ℝ × ℝ))).trans e₂.symm
  have hswapSign : MeasurePreserving swapSign volume volume := by
    have hneg : MeasurePreserving (MeasurableEquiv.neg (ℝ × ℝ)) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    exact ((Measure.measurePreserving_swap).trans hneg).trans he₂.symm
  have hnorm_sq_eq : ∀ q : ℝ × ℝ,
      ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2 =
        (4 / (2 * Real.pi) ^ 2) * ‖bochnerFourier G_eucl (swapSign q)‖ ^ 2 := by
    intro q
    rw [hpointwise q.1 q.2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow]
    have hswap_eq : swapSign q = e₂.symm (-q.2, -q.1) := rfl
    rw [hswap_eq]
    congr 1
    ring
  refine ⟨?_, ?_, hG_sq_img_eq⟩
  · have hboch_memLp : MemLp (bochnerFourier G_eucl) 2 volume :=
      hG_eucl_int.memLp_bochnerFourier_two hG_eucl_memLp
    have hboch_sq_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ‖bochnerFourier G_eucl ξ‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hboch_memLp.aestronglyMeasurable).mp hboch_memLp
    have hcomp_int : Integrable (fun q : ℝ × ℝ ↦
        ‖bochnerFourier G_eucl (swapSign q)‖ ^ 2) :=
      (hswapSign.integrable_comp_emb swapSign.measurableEmbedding).mpr hboch_sq_int
    exact (hcomp_int.const_mul (4 / (2 * Real.pi) ^ 2)).congr
      (.of_forall fun q ↦ (hnorm_sq_eq q).symm)
  · have hG_eucl_sq_eq : ∫ v : EuclideanSpace ℝ (Fin 2), ‖G_eucl v‖ ^ 2 = ∫ η : ℝ × ℝ, ‖G η‖ ^ 2 :=
      he₂.integral_comp' (fun η : ℝ × ℝ ↦ ‖G η‖ ^ 2)
    calc
      ∫ q : ℝ × ℝ, ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2
        = ∫ q : ℝ × ℝ, (4 / (2 * Real.pi) ^ 2) * ‖bochnerFourier G_eucl (swapSign q)‖ ^ 2 :=
          integral_congr_ae (.of_forall hnorm_sq_eq)
      _ = (4 / (2 * Real.pi) ^ 2) *
            ∫ q : ℝ × ℝ, ‖bochnerFourier G_eucl (swapSign q)‖ ^ 2 :=
          integral_const_mul _ _
      _ = (4 / (2 * Real.pi) ^ 2) *
            ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖bochnerFourier G_eucl ξ‖ ^ 2 := by
          rw [hswapSign.integral_comp' (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            ‖bochnerFourier G_eucl ξ‖ ^ 2)]
      _ = (4 / (2 * Real.pi) ^ 2) *
            ∫ v : EuclideanSpace ℝ (Fin 2), ‖G_eucl v‖ ^ 2 := by
          rw [hG_eucl_int.integral_norm_sq_bochnerFourier_eq hG_eucl_memLp]
      _ = (4 / (2 * Real.pi) ^ 2) * ∫ η : ℝ × ℝ, ‖G η‖ ^ 2 := by
          rw [hG_eucl_sq_eq]
      _ = 4 / (2 * Real.pi) ^ 2 *
            ∫ η in kgChangeOfVars '' upperHalfFreqPlane,
              ‖pushforwardFreqDensityOfHat g₁ g₂ η‖ ^ 2 := by
          rw [hG_sq_eq]

/-- Space-time $L^2(\mathbb{R}^{1+1})$ integrability of
`kgPropagatorOfHat g₁ * kgPropagatorOfHat g₂`
under the Ozawa–Rogers kernel integrability condition. -/
theorem integrable_norm_sq_kgPropagatorOfHat_mul {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane) :
    Integrable (fun q : ℝ × ℝ ↦
      ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2) :=
  (plancherel_ofHat_aux hg₁ hg₂ hkernel).1

/-- Space-time $L^2(\mathbb{R}^{1+1})$ integrability of `kgPropagator f₁ * kgPropagator f₂`
under the Ozawa–Rogers kernel integrability condition. -/
theorem integrable_norm_sq_kgPropagator_mul {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernel f₁ f₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane) :
    Integrable (fun q : ℝ × ℝ ↦ ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ ^ 2) :=
  integrable_norm_sq_kgPropagatorOfHat_mul hf₁ hf₂ hkernel

/-- **Equation  (pushforward intermediate form for frequency amplitudes)**:
$$\left\|U(t)g_1\, U(t)g_2\right\|_{L^2_{t,x}(\mathbb{R}^{1+1})}^2 =
  \frac{4}{(2\pi)^2} \int_{\Phi(\Omega)} |G_{g_1, g_2}(\eta)|^2\,d\eta.$$ -/
theorem ozawa_rogers_plancherel_pushforward_ofHat {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane) :
    ∫ q : ℝ × ℝ, ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2 =
      4 / (2 * Real.pi) ^ 2 *
        ∫ η in kgChangeOfVars '' upperHalfFreqPlane,
          ‖pushforwardFreqDensityOfHat g₁ g₂ η‖ ^ 2 :=
  (plancherel_ofHat_aux hg₁ hg₂ hkernel).2.1

/-- **Equation  (pushforward intermediate form)**:
$$\left\|e^{it\sqrt{1-\Delta}}f_1 e^{it\sqrt{1-\Delta}}f_2\right\|_{L^2_{t,x}(\mathbb{R}^{1+1})}^2 =
  \frac{4}{(2\pi)^2} \int_{\Phi(\Omega)} |G(\eta_1, \eta_2)|^2\,d\eta_1\,d\eta_2.$$ -/
theorem ozawa_rogers_plancherel_pushforward {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernel f₁ f₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane) :
    ∫ q : ℝ × ℝ, ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ ^ 2 =
      4 / (2 * Real.pi) ^ 2 *
        ∫ η in kgChangeOfVars '' upperHalfFreqPlane,
          ‖pushforwardFreqDensity f₁ f₂ η‖ ^ 2 :=
  ozawa_rogers_plancherel_pushforward_ofHat hf₁ hf₂ hkernel

/-- **Equation  (Ozawa–Rogers space-time Plancherel identity for frequency
amplitudes)**:
For $g_1, g_2 \in L^1(\mathbb{R})$ with
$\int_{\xi_2 > \xi_1} |F_{g_1, g_2}(\xi_1, \xi_2)|^2 / J(\xi_1, \xi_2)\,d\xi_1\,d\xi_2 < \infty$,
$$\left\|U(t)g_1\, U(t)g_2\right\|_{L^2_{t,x}(\mathbb{R}^{1+1})}^2 =
  \frac{4}{(2\pi)^2} \int_{\{\xi_2 > \xi_1\}}
  \frac{|F_{g_1, g_2}(\xi_1, \xi_2)|^2}{J(\xi_1, \xi_2)}\,d\xi_1\,d\xi_2.$$ -/
theorem ozawa_rogers_plancherel_identity_ofHat {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane) :
    ∫ q : ℝ × ℝ, ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2 =
      4 / (2 * Real.pi) ^ 2 *
        ∫ p in upperHalfFreqPlane,
          ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2 := by
  have h := plancherel_ofHat_aux hg₁ hg₂ hkernel
  exact h.2.1.trans (congrArg (4 / (2 * Real.pi) ^ 2 * ·) h.2.2)

/-- **Equation  (Ozawa–Rogers space-time Plancherel identity)**:
For $f_1, f_2$ with $\widehat{f_1}, \widehat{f_2} \in L^1(\mathbb{R})$ and
$\int_{\xi_2 > \xi_1} |F(\xi_1, \xi_2)|^2 / J(\xi_1, \xi_2)\,d\xi_1\,d\xi_2 < \infty$,
$$\left\|e^{it\sqrt{1-\Delta}}f_1 e^{it\sqrt{1-\Delta}}f_2\right\|_{L^2_{t,x}(\mathbb{R}^{1+1})}^2 =
  \frac{4}{(2\pi)^2} \int_{\{\xi_2 > \xi_1\}}
  \frac{|F(\xi_1, \xi_2)|^2}{J(\xi_1, \xi_2)}\,d\xi_1\,d\xi_2.$$ -/
theorem ozawa_rogers_plancherel_identity {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernel f₁ f₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane) :
    ∫ q : ℝ × ℝ, ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ ^ 2 =
      4 / (2 * Real.pi) ^ 2 *
        ∫ p in upperHalfFreqPlane, ‖symmFreqKernel f₁ f₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2 :=
  ozawa_rogers_plancherel_identity_ofHat hf₁ hf₂ hkernel

/-- Fubini-iterated space-time form of Equation
(`ozawa_rogers_plancherel_identity`). -/
theorem ozawa_rogers_plancherel_identity_iterated {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernel f₁ f₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane) :
    ∫ t : ℝ, ∫ x : ℝ, ‖kgPropagator f₁ t x * kgPropagator f₂ t x‖ ^ 2 =
      4 / (2 * Real.pi) ^ 2 *
        ∫ p in upperHalfFreqPlane, ‖symmFreqKernel f₁ f₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2 := by
  have hint := integrable_norm_sq_kgPropagator_mul hf₁ hf₂ hkernel
  rw [Measure.volume_eq_prod] at hint
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod]
  exact ozawa_rogers_plancherel_identity hf₁ hf₂ hkernel

end PlancherelIdentity

end Papers.arxiv_2305_12339
