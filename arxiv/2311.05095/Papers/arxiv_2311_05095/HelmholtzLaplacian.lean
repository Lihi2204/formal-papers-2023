module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.BesselKernel
public import Papers.arxiv_2311_05095.FreeLaplacian

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.NormalFamilies
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Fractional Powers of the Helmholtz Laplacian and Bessel Kernels

This module builds on `Papers.«arxiv-2311.05095».FreeLaplacian` to formalize the negative
fractional powers $(H_0 - zI)^{-\alpha}$ for $\mathrm{Re}(\alpha) > 0$ and
$z \in \mathbb{C} \setminus [0, \infty)$, their Fourier-multiplier and Borel functional-calculus
identifications, their convolution representation with the Bessel potential kernel
$g_{\alpha,n}^{\vee}(z; \cdot)$, and the resolvent kernel formulas `(2.3)`–`(2.4)`,
`(2.23)`–`(2.24)`, and semigroup property `(1.11)`/`(4.1)` under standard Lean axioms. Spectral and
norm-resolvent convergence results (`rieszSpectrum`, Theorem 2.4) live in
`Papers.«arxiv-2311.05095».HelmholtzSpectrum`.

## Main declarations

* Negative fractional powers of the Helmholtz Laplacian: `helmholtzSymbol`, `helmholtzNegPow`,
  `integral_realSpectralPVM_eq_fourierMultiplierOp`,
  `helmholtzNegPow_eq_conj_bochnerPlancherelEquiv`,
  `helmholtzNegPow_eq_integral_realSpectralPVM`, `helmholtzNegPow_one`,
  `helmholtzNegPow_one_eq_neg_resolvent`, `helmholtzNegPow_comp`, `helmholtzNegPow_natCast`,
  `isSelfAdjoint_helmholtzNegPow_neg_ofReal`, `norm_helmholtzNegPow_neg_ofReal`.
* Bessel-kernel Fourier transform and convolution representations:
  `helmholtzNegPow_integrable_kernel`, `exists_bound_besselPotentialKernel_compact_slitPlane`,
  `bochnerFourier_besselPotentialKernel_eq_smul`,
  `bochnerFourier_besselPotentialKernel_ne_printed_206`, `helmholtzNegPow_ae_eq_convolution`,
  `helmholtzNegPow_eq_convOpLp`, `subInv_freeLaplacianOp_ae_eq_convolution`,
  `subInv_freeLaplacianOp_ae_eq_convolution_besselK`,
  `subInv_freeLaplacianOp_dim_one_ae_eq_convolution`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 1, eq. `(1.11)` and Section 4, eq. `(4.1)` (lines 429–434, 1115–1120):
  `helmholtzNegPow_comp`.
* Section 2, eqs. `(2.3)`–`(2.4)` (lines 458–476):
  `subInv_freeLaplacianOp_ae_eq_convolution`,
  `subInv_freeLaplacianOp_ae_eq_convolution_besselK`,
  `subInv_freeLaplacianOp_dim_one_ae_eq_convolution`.
* Section 2, Lemma 2.1 (eq. `(2.6)`, lines 490–499):
  `bochnerFourier_besselPotentialKernel_eq_smul` (incorporating the `(2π)^{-n/2}` factor from
  `(A.1)`), and counterexample `bochnerFourier_besselPotentialKernel_ne_printed_206`.
* Section 2, eqs. `(2.21)` and `(2.23)`–`(2.24)` (lines 607–635):
  `helmholtzNegPow_integrable_kernel`, `helmholtzNegPow_ae_eq_convolution`,
  `helmholtzNegPow_eq_convOpLp`.
* Section 2, eq. `(2.39)` (lines 741–745): `integral_realSpectralPVM_eq_fourierMultiplierOp`,
  `helmholtzNegPow_eq_conj_bochnerPlancherelEquiv`,
  `helmholtzNegPow_eq_integral_realSpectralPVM`.

## Formalization notes

* Section 2, Lemma 2.1 (eq. `(2.6)`, `arXiv:2311.05095v1`,
  `main.tex`, lines 490–499): under the unitary Fourier
  transform normalization `(A.1)` (`(\cF f)(\xi) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} f(x)
  e^{-i x \cdot \xi}\,dx`), the printed formula
  `(g_{\alpha,n}^{\vee}(z; \cdot))^{\wedge}(\xi) = (|\xi|^2 - z)^{-\alpha}` omits the
  `(2\pi)^{-n/2}` prefactor; the corrected identity is
  `bochnerFourier_besselPotentialKernel_eq_smul`, and the printed equality is refuted at `n = 1`,
  `\alpha = 1`, `z = -1`, `\xi = 0` by `bochnerFourier_besselPotentialKernel_ne_printed_206`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal FourierTransform Laplacian LinearPMap Real SchwartzMap

namespace Papers.arxiv_2311_05095

private lemma continuous_norm_sq (n : ℕ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) :=
  continuous_norm.pow 2

/-! ### 3. Negative Fractional Powers of the Helmholtz Laplacian $(H_0 - zI)^{-\alpha}$ -/

section HelmholtzNegPow

/-- Fourier symbol `g_{α,n}(z; ξ) = (‖ξ‖² - z)^(-α)` of `(H₀ - zI)^(-α)`. -/
def helmholtzSymbol (n : ℕ) (α z : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ^ (-α)

/-- Definitional unfolding of `helmholtzSymbol`. -/
theorem helmholtzSymbol_def (n : ℕ) (α z : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    helmholtzSymbol n α z ξ = (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ^ (-α) := rfl

/-- Evaluation formula for `helmholtzSymbol`. -/
@[simp, grind =]
theorem helmholtzSymbol_apply (n : ℕ) (α z : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    helmholtzSymbol n α z ξ = (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ^ (-α) := rfl

/-- For `z ∉ [0, ∞)` and any `ξ ∈ ℝⁿ`, `‖ξ‖² - z` belongs to `Complex.slitPlane`. -/
theorem norm_sq_sub_mem_slitPlane {n : ℕ} {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hre : z.re < 0 := by
      by_contra! hle; exact hz ⟨z.re, hle, Complex.ext rfl him.symm⟩
    simp only [Complex.sub_re, Complex.ofReal_re]; nlinarith [sq_nonneg ‖ξ‖]
  · right; simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_ne_zero]; exact him

/-- Euclidean distance from `z : ℂ` to `[0, ∞)`. -/
def distToNonnegReal (z : ℂ) : ℝ :=
  if 0 < z.re then |z.im| else ‖z‖

/-- Definitional unfolding of `distToNonnegReal`. -/
theorem distToNonnegReal_def (z : ℂ) :
    distToNonnegReal z = if 0 < z.re then |z.im| else ‖z‖ := rfl

/-- Positivity of `distToNonnegReal z` for `z ∉ [0, ∞)`. -/
theorem distToNonnegReal_pos {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    0 < distToNonnegReal z := by
  rw [distToNonnegReal_def]
  split_ifs with hre
  · exact abs_pos.mpr fun him ↦ hz ⟨z.re, hre.le, Complex.ext rfl him.symm⟩
  · exact norm_pos_iff.mpr fun h0 ↦ hz ⟨0, le_rfl, by simpa using h0.symm⟩

/-- Lower bound `distToNonnegReal z ≤ ‖t - z‖` for all `t ≥ 0`. -/
theorem distToNonnegReal_le_norm_sub {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    distToNonnegReal z ≤ ‖(t : ℂ) - z‖ := by
  rw [distToNonnegReal_def]
  split_ifs with hre
  · calc |z.im| = |((t : ℂ) - z).im| := by simp
      _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
  · have hle : z.re ≤ 0 := not_lt.mp hre
    have hsq : ‖z‖ ^ 2 ≤ ‖(t : ℂ) - z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
        mul_neg]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg z) (norm_nonneg _)).mp hsq

private lemma norm_sub_cpow_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ‖((t : ℂ) - z) ^ (-α)‖ ≤ (distToNonnegReal z) ^ (-α.re) * Real.exp (Real.pi * |α.im|) := by
  let w : ℂ := (t : ℂ) - z
  have hd_pos : 0 < distToNonnegReal z := distToNonnegReal_pos hz
  have h1 : ‖w‖ ^ (-α.re) ≤ (distToNonnegReal z) ^ (-α.re) := by
    rw [Real.rpow_neg (norm_nonneg w), Real.rpow_neg hd_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos _)
      (Real.rpow_le_rpow hd_pos.le (distToNonnegReal_le_norm_sub ht z) hα.le)
  have h2 : (Real.exp (w.arg * (-α.im)))⁻¹ ≤ Real.exp (Real.pi * |α.im|) := by
    have h3 : |w.arg * (-α.im)| ≤ Real.pi * |α.im| := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi w) (abs_nonneg α.im)
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h3).1])
  calc ‖w ^ (-α)‖
      ≤ ‖w‖ ^ (-α).re / Real.exp (w.arg * (-α).im) := Complex.norm_cpow_le w (-α)
    _ = ‖w‖ ^ (-α.re) * (Real.exp (w.arg * (-α).im))⁻¹ := by
        rw [Complex.neg_re, Complex.neg_im, div_eq_mul_inv]
    _ ≤ (distToNonnegReal z) ^ (-α.re) * Real.exp (Real.pi * |α.im|) :=
        mul_le_mul h1 h2 (inv_nonneg.mpr (Real.exp_pos _).le) (by positivity)

/-- Uniform bound on `helmholtzSymbol n α z` for `0 < α.re` and `z ∉ [0, ∞)`. -/
theorem norm_helmholtzSymbol_le (n : ℕ) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖helmholtzSymbol n α z ξ‖ ≤
      (distToNonnegReal z) ^ (-α.re) * Real.exp (Real.pi * |α.im|) :=
  norm_sub_cpow_le_of_nonneg (sq_nonneg ‖ξ‖) hα hz

/-- `helmholtzSymbol n α z` is continuous on `EuclideanSpace ℝ (Fin n)` for `z ∉ [0, ∞)`. -/
theorem continuous_helmholtzSymbol (n : ℕ) (α : ℂ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) : Continuous (helmholtzSymbol n α z) :=
  continuous_iff_continuousAt.mpr fun ξ ↦
    ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).sub
      continuous_const).continuousAt.cpow continuousAt_const (norm_sq_sub_mem_slitPlane hz ξ)

/-- For `0 < α.re` and `z ∉ [0, ∞)`, `helmholtzSymbol n α z` belongs to `L^∞(ℝⁿ)`. -/
theorem memLp_top_helmholtzSymbol (n : ℕ) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    MemLp (helmholtzSymbol n α z) ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  memLp_top_of_bound (continuous_helmholtzSymbol n α hz).aestronglyMeasurable
    ((distToNonnegReal z) ^ (-α.re) * Real.exp (Real.pi * |α.im|))
    (.of_forall (norm_helmholtzSymbol_le n hα hz))

/-- Negative fractional power `(H₀ - zI)^(-α)` of the Helmholtz Laplacian as a bounded Fourier
multiplier on `L²(ℝⁿ)` for `0 < Re(α)` and `z ∈ ℂ \ [0, ∞)`. -/
def helmholtzNegPow (n : ℕ) (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  fourierMultiplierOp n (helmholtzSymbol n α z) (memLp_top_helmholtzSymbol n hα hz)

/-- Definitional unfolding of `helmholtzNegPow`. -/
theorem helmholtzNegPow_def (n : ℕ) (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    helmholtzNegPow n α z hα hz =
      fourierMultiplierOp n (helmholtzSymbol n α z) (memLp_top_helmholtzSymbol n hα hz) := rfl

/-- Application formula for `helmholtzNegPow`. -/
@[simp, grind =]
theorem helmholtzNegPow_apply (n : ℕ) (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    helmholtzNegPow n α z hα hz f =
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (boundedMultOpOfMemLp n (helmholtzSymbol n α z) (memLp_top_helmholtzSymbol n hα hz)
          (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f)) := rfl

/-- Almost-everywhere Fourier-side action of `helmholtzNegPow`. -/
theorem bochnerPlancherelEquiv_helmholtzNegPow_apply_ae (n : ℕ) (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (helmholtzNegPow n α z hα hz f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ helmholtzSymbol n α z ξ *
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f) ξ :=
  bochnerPlancherelEquiv_fourierMultiplierOp_apply_ae n _ _ f

/-- Representation `ℱ ∘ M_{g_{α,n}(z;·)} ∘ ℱ⁻¹ = (H₀ - zI)^(-α)`. -/
theorem helmholtzNegPow_eq_conj_bochnerPlancherelEquiv (n : ℕ) (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((boundedMultOpOfMemLp n (helmholtzSymbol n α z) (memLp_top_helmholtzSymbol n hα hz)).comp
          (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
            ).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      helmholtzNegPow n α z hα hz :=
  fourierMultiplierOp_eq_conj_bochnerPlancherelEquiv_normSq
    (fun t : ℝ ↦ ((t : ℂ) - z) ^ (-α)) (memLp_top_helmholtzSymbol n hα hz)

/-- **Functional calculus via Fourier transform**: for any bounded Borel function `φ`,
`φ(H₀)` defined via the spectral PVM `(freeLaplacianOp n).realSpectralPVM` equals the Fourier
multiplier `fourierMultiplierOp n (fun ξ ↦ φ (‖ξ‖²))`. -/
theorem integral_realSpectralPVM_eq_fourierMultiplierOp (n : ℕ)
    (φ : TauCeti.BoundedBorelFunction ℝ)
    (hφ_mem : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ φ (‖ξ‖ ^ 2)) ∞ volume :=
      memLp_top_of_bound
        (φ.measurable.comp (continuous_norm.pow 2).measurable).aestronglyMeasurable
        ‖φ‖ (.of_forall fun ξ ↦ φ.norm_coe_le_norm (‖ξ‖ ^ 2))) :
    ((freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n)).integral φ =
      fourierMultiplierOp n (fun ξ : EuclideanSpace ℝ (Fin n) ↦ φ (‖ξ‖ ^ 2)) hφ_mem := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  rw [realSpectralPVM_freeLaplacianOp n, TauCeti.ProjValMeasure.integral_unitaryConj]
  ext1 f; rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, fourierMultiplierOp_apply]; congr 1
  apply Lp.ext
  exact (MeasureTheory.coeFn_mulRealLpPVM_integral volume
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)
    (continuous_norm_sq n).measurable φ (F f)).trans
    (boundedMultOpOfMemLp_apply_ae n (fun ξ ↦ φ (‖ξ‖ ^ 2)) hφ_mem (F f)).symm

private lemma measurable_cpow_const (c : ℂ) : Measurable (fun w : ℂ ↦ w ^ c) := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    ((measurable_id.clog.mul_const c).cexp)

/-- Bounded Borel symbol `t ↦ (t - z)^(-α)` on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
def helmholtzBorelSymbol (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ if 0 ≤ t then ((t : ℂ) - z) ^ (-α) else 0)
    (by
      have h : Measurable (fun w : ℂ ↦ w ^ (-α)) := by
        simp_rw [Complex.cpow_def]
        exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
          ((measurable_id.clog.mul_const (-α)).cexp)
      exact Measurable.ite measurableSet_Ici
        (h.comp (Complex.continuous_ofReal.measurable.sub measurable_const)) measurable_const)
    ⟨(distToNonnegReal z) ^ (-α.re) * Real.exp (Real.pi * |α.im|),
      mul_nonneg (Real.rpow_nonneg (distToNonnegReal_pos hz).le _) (Real.exp_pos _).le,
      fun t ↦ by
        split_ifs with ht
        · exact norm_sub_cpow_le_of_nonneg ht hα hz
        · rw [norm_zero]; exact mul_nonneg (Real.rpow_nonneg (distToNonnegReal_pos hz).le _)
            (Real.exp_pos _).le⟩

@[simp, grind =]
theorem helmholtzBorelSymbol_apply (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) (t : ℝ) :
    helmholtzBorelSymbol α z hα hz t = if 0 ≤ t then ((t : ℂ) - z) ^ (-α) else 0 :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-- `helmholtzNegPow n α z` agrees with the spectral Borel functional calculus of
`freeLaplacianOp n`. -/
theorem helmholtzNegPow_eq_integral_realSpectralPVM (n : ℕ) (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    helmholtzNegPow n α z hα hz =
      ((freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n)).integral
        (helmholtzBorelSymbol α z hα hz) := by
  symm
  rw [integral_realSpectralPVM_eq_fourierMultiplierOp n (helmholtzBorelSymbol α z hα hz)
    ((memLp_top_helmholtzSymbol n hα hz).ae_eq (.of_forall fun ξ ↦ by
      simp [helmholtzSymbol_apply, sq_nonneg ‖ξ‖]))]
  exact fourierMultiplierOp_congr_ae _ _ (.of_forall fun ξ ↦ by
    simp [helmholtzSymbol_apply, sq_nonneg ‖ξ‖])

private lemma mem_resolventSet_freeLaplacianOp_of_notMem_Ici (n : ℕ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    z ∈ (freeLaplacianOp n).resolventSet := by
  rw [freeLaplacianOp_def, LinearPMap.mem_resolventSet_unitaryConj_iff,
    MeasureTheory.mem_resolventSet_mulRealLp_iff volume _ (continuous_norm_sq n).aemeasurable]
  exact ⟨distToNonnegReal z, distToNonnegReal_pos hz, .of_forall fun ξ ↦ by
    simpa only [norm_sub_rev] using distToNonnegReal_le_norm_sub (sq_nonneg ‖ξ‖) z⟩

/-- At `α = 1`, `helmholtzNegPow n 1 z` is the shifted inverse
`(H₀ - zI)⁻¹ = -(zI - H₀)⁻¹ = (freeLaplacianOp n).subInv z`. -/
theorem helmholtzNegPow_one (n : ℕ) {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    helmholtzNegPow n 1 z (by norm_num) hz = (freeLaplacianOp n).subInv z := by
  have hz_res := mem_resolventSet_freeLaplacianOp_of_notMem_Ici n hz
  have hz_mul : z ∈ (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun ξ ↦ ‖ξ‖ ^ 2)).resolventSet := by
    simpa [freeLaplacianOp_def, LinearPMap.mem_resolventSet_unitaryConj_iff] using hz_res
  rw [LinearPMap.subInv_eq_neg_resolvent hz_res, freeLaplacianOp_def,
    LinearPMap.resolvent_unitaryConj _ hz_mul]
  ext1 f; rw [helmholtzNegPow_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
      (boundedMultOpOfMemLp n (helmholtzSymbol n 1 z) (memLp_top_helmholtzSymbol n (by norm_num) hz)
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f)) =
    -((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
      ((MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (fun ξ ↦ ‖ξ‖ ^ 2)).resolvent z
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f)))
  rw [← map_neg]; congr 1; apply Lp.ext
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  filter_upwards [boundedMultOpOfMemLp_apply_ae n (helmholtzSymbol n 1 z)
      (memLp_top_helmholtzSymbol n (by norm_num) hz) (F f),
    Lp.coeFn_neg ((MeasureTheory.mulRealLp volume (fun ξ ↦ ‖ξ‖ ^ 2)).resolvent z (F f)),
    MeasureTheory.resolvent_mulRealLp_apply_ae volume (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)
      (continuous_norm_sq n).aemeasurable hz_mul (F f)] with ξ h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, helmholtzSymbol_apply,
    show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg_one,
    ← neg_sub z ((‖ξ‖ ^ 2 : ℝ) : ℂ), inv_neg, neg_mul]

/-- At `α = 1`, `helmholtzNegPow n 1 z` equals `-(freeLaplacianOp n).resolvent z`. -/
theorem helmholtzNegPow_one_eq_neg_resolvent (n : ℕ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    helmholtzNegPow n 1 z (by norm_num) hz = -(freeLaplacianOp n).resolvent z := by
  rw [helmholtzNegPow_one n hz,
    LinearPMap.subInv_eq_neg_resolvent (mem_resolventSet_freeLaplacianOp_of_notMem_Ici n hz)]

/-- **Semigroup property** of negative Helmholtz powers (eqs. `(1.11)` and `(4.1)`):
`(H₀ - zI)^(-α) ∘ (H₀ - zI)^(-β) = (H₀ - zI)^(-(α + β))`. -/
theorem helmholtzNegPow_comp (n : ℕ) {α β z : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    (helmholtzNegPow n α z hα hz).comp (helmholtzNegPow n β z hβ hz) =
      helmholtzNegPow n (α + β) z (by simp; linarith) hz := by
  have hmul : helmholtzSymbol n α z * helmholtzSymbol n β z = helmholtzSymbol n (α + β) z := by
    ext ξ; simp only [Pi.mul_apply, helmholtzSymbol_apply]
    rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero (norm_sq_sub_mem_slitPlane hz ξ))]
    congr 1; ring
  rw [helmholtzNegPow_def, helmholtzNegPow_def, helmholtzNegPow_def,
    ← fourierMultiplierOp_mul (memLp_top_helmholtzSymbol n hα hz)
      (memLp_top_helmholtzSymbol n hβ hz)
      (by rw [hmul]; exact memLp_top_helmholtzSymbol n (by simp; linarith) hz)]
  exact fourierMultiplierOp_congr_ae _ _ (.of_forall (congrFun hmul))

/-- For positive integers `k ≥ 1`, `helmholtzNegPow n k z` equals
`((freeLaplacianOp n).subInv z) ^ k`. -/
theorem helmholtzNegPow_natCast (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    helmholtzNegPow n (k : ℂ) z (by simp only [Complex.natCast_re, Nat.cast_pos]; exact hk) hz =
      ((freeLaplacianOp n).subInv z) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp only [Nat.cast_one, pow_one]; exact helmholtzNegPow_one n hz
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℂ).re := by
      simp only [Complex.natCast_re, Nat.cast_pos]; exact hm
    calc helmholtzNegPow n ((m + 1 : ℕ) : ℂ) z _ hz
        = helmholtzNegPow n ((m : ℂ) + 1) z (by simp; linarith) hz := by
            congr 1; push_cast; rfl
      _ = (helmholtzNegPow n (m : ℂ) z hm_pos hz).comp (helmholtzNegPow n 1 z (by norm_num) hz) :=
            (helmholtzNegPow_comp n hm_pos (by norm_num) hz).symm
      _ = ((freeLaplacianOp n).subInv z) ^ (m + 1) := by
            rw [ih, helmholtzNegPow_one n hz, pow_succ]; rfl

/-- For real `α > 0` and `λ > 0`, `(H₀ + λI)^(-α)` is a bounded self-adjoint operator on
`L²(ℝⁿ)`. -/
theorem isSelfAdjoint_helmholtzNegPow_neg_ofReal (n : ℕ) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) :
    IsSelfAdjoint (helmholtzNegPow n (α : ℂ) (-lam)
      (by simpa using hα) (neg_ofReal_notMem_Ici hlam)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext1 f; refine ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  rw [← F.inner_map_map _ f, ← F.inner_map_map g _, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bochnerPlancherelEquiv_helmholtzNegPow_apply_ae n (α : ℂ) (-lam)
      (by simpa using hα) (neg_ofReal_notMem_Ici hlam) f,
    bochnerPlancherelEquiv_helmholtzNegPow_apply_ae n (α : ℂ) (-lam)
      (by simpa using hα) (neg_ofReal_notMem_Ici hlam) g] with ξ hf hg
  change ⟪(F (helmholtzNegPow n (α : ℂ) (-lam) _ _ g)) ξ, (F f) ξ⟫_ℂ =
    ⟪(F g) ξ, (F (helmholtzNegPow n (α : ℂ) (-lam) _ _ f)) ξ⟫_ℂ
  have hreal : helmholtzSymbol n (α : ℂ) (-lam) ξ = (((‖ξ‖ ^ 2 + lam) ^ (-α) : ℝ) : ℂ) := by
    rw [helmholtzSymbol_apply, sub_neg_eq_add, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by positivity)]
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, hreal, starRingEnd_apply,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- Exact operator norm `‖(H₀ + λI)^(-α)‖ = λ^(-α)` for real `α > 0` and `λ > 0`. -/
theorem norm_helmholtzNegPow_neg_ofReal (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ‖helmholtzNegPow n (α : ℂ) (-lam) (by simpa using hα) (neg_ofReal_notMem_Ici hlam)‖ =
      lam ^ (-α) := by
  rw [helmholtzNegPow_def, norm_fourierMultiplierOp]
  have hreal (ξ : EuclideanSpace ℝ (Fin n)) :
      helmholtzSymbol n (α : ℂ) (-lam) ξ = (((‖ξ‖ ^ 2 + lam) ^ (-α) : ℝ) : ℂ) := by
    rw [helmholtzSymbol_apply, sub_neg_eq_add, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by positivity)]
  have hle : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖helmholtzSymbol n (α : ℂ) (-lam) ξ‖ ≤ lam ^ (-α) := fun ξ ↦ by
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_neg hlam.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlam _)
      (Real.rpow_le_rpow hlam.le (by linarith [sq_nonneg ‖ξ‖]) hα.le)
  have hle_ess :
      eLpNorm (helmholtzSymbol n (α : ℂ) (-lam)) ∞ volume ≤ ENNReal.ofReal (lam ^ (-α)) := by
    rw [eLpNorm_exponent_top (continuous_helmholtzSymbol n (α : ℂ)
      (neg_ofReal_notMem_Ici hlam)).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall hle)
  have hge_real :
      lam ^ (-α) ≤ (eLpNorm (helmholtzSymbol n (α : ℂ) (-lam)) ∞ volume).toReal := by
    rw [eLpNorm_exponent_top (continuous_helmholtzSymbol n (α : ℂ)
      (neg_ofReal_notMem_Ici hlam)).aestronglyMeasurable]
    set M := eLpNormEssSup (helmholtzSymbol n (α : ℂ) (-lam)) volume
    have hM_top : M ≠ ⊤ := by
      simpa only [M, ← eLpNorm_exponent_top (continuous_helmholtzSymbol n (α : ℂ)
        (neg_ofReal_notMem_Ici hlam)).aestronglyMeasurable] using
        (hle_ess.trans_lt ENNReal.ofReal_lt_top).ne
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let s : Set (EuclideanSpace ℝ (Fin n)) :=
      {ξ | lam ^ (-α) - ε < ‖helmholtzSymbol n (α : ℂ) (-lam) ξ‖}
    have hs_open : IsOpen s := isOpen_lt continuous_const
      (continuous_helmholtzSymbol n (α : ℂ) (neg_ofReal_notMem_Ici hlam)).norm
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ s := by
      simp only [s, Set.mem_ofPred_eq, hreal 0, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _)]
      linarith
    have hex : ∃ ξ ∈ s, ‖helmholtzSymbol n (α : ℂ) (-lam) ξ‖ₑ ≤ M := by
      by_contra! hnot
      exact (hs_open.measure_pos volume ⟨0, h0_mem⟩).ne' (measure_mono_null
        (fun ξ hξ ↦ not_le.mpr (hnot ξ hξ))
        (ae_iff.mp (ae_le_eLpNormEssSup (f := helmholtzSymbol n (α : ℂ) (-lam)))))
    obtain ⟨ξ, hξs, hξM⟩ := hex
    have hξ_le : ‖helmholtzSymbol n (α : ℂ) (-lam) ξ‖ ≤ M.toReal := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      exact ENNReal.toReal_mono hM_top hξM
    linarith [show lam ^ (-α) - ε < ‖helmholtzSymbol n (α : ℂ) (-lam) ξ‖ from hξs]
  have hle_real : (eLpNorm (helmholtzSymbol n (α : ℂ) (-lam)) ∞ volume).toReal ≤ lam ^ (-α) := by
    simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)] using
      ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle_ess
  exact le_antisymm hle_real hge_real

end HelmholtzNegPow

/-! ### 4. Bessel-Kernel Convolution Representation `(2.3)`–`(2.4)` and `(2.23)`–`(2.24)` -/

section ConvolutionKernel

private lemma nontrivial_euclideanSpace {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, Nat.pos_of_neZero n⟩) h⟩⟩

private lemma volume_singleton_zero_eq_zero {n : ℕ} [NeZero n] :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {0} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace
  simp

/-- For `w ∈ Complex.slitPlane`, the principal square root `w ^ (1 / 2)` has positive real part. -/
theorem re_cpow_half_pos_of_mem_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (w ^ (1 / 2 : ℂ)).re := by
  have hneg : -w ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
    rwa [← neg_mem_slitPlane_iff, neg_neg]
  simpa using re_cpow_half_neg_pos hneg

/-- Continuity of `besselPotentialKernel n α z` away from `0` for `z ∉ [0, ∞)`. -/
theorem continuousOn_besselPotentialKernel_compl_zero (n : ℕ) (α z : ℂ)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ContinuousOn (besselPotentialKernel n α z) ({0}ᶜ) := fun x (hx : x ≠ 0) ↦ by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hζ : 0 < ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)).re := by
    simpa using mul_pos (re_cpow_half_neg_pos hz) hx0
  have hK : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖y‖ : ℂ))) x :=
    ContinuousAt.comp (analyticAt_macdonaldK_right ((n : ℂ) / 2 - α) hζ).continuousAt
      (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt))
  have hpow : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ : ℂ) ^ (α - (n : ℂ) / 2)) x :=
    (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).cpow
      continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hx0)
  exact ((continuousAt_const.mul hpow).mul hK |>.congr (Eventually.of_forall fun y ↦
    (besselPotentialKernel_def n α z y).symm)).continuousWithinAt

private lemma aestronglyMeasurable_besselPotentialKernel_aux (n : ℕ) (α z : ℂ)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    AEStronglyMeasurable (besselPotentialKernel n α z)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have h1 : Measurable (({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))).indicator
      (besselPotentialKernel n α z)) :=
    (measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin n))
      (continuousOn_besselPotentialKernel_compl_zero n α z hz)).indicator isOpen_ne.measurableSet
  have h2 : Measurable (({0} : Set (EuclideanSpace ℝ (Fin n))).indicator
      (besselPotentialKernel n α z)) := by
    rw [show ({0} : Set (EuclideanSpace ℝ (Fin n))).indicator (besselPotentialKernel n α z) =
        ({0} : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ besselPotentialKernel n α z 0)
      from by ext y; by_cases hy : y = 0 <;> simp [hy]]
    exact measurable_const.indicator (measurableSet_singleton 0)
  rw [show besselPotentialKernel n α z =
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))).indicator (besselPotentialKernel n α z) +
      ({0} : Set (EuclideanSpace ℝ (Fin n))).indicator (besselPotentialKernel n α z) from by
    ext y; by_cases hy : y = 0 <;> simp [hy]]
  exact (h1.add h2).aestronglyMeasurable

private lemma ae_ne_zero {n : ℕ} [NeZero n] :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  rw [ae_iff]; simp only [not_not]; exact volume_singleton_zero_eq_zero

private lemma measurable_heatKernel_prod {n : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ TauCeti.heatKernel p.2 p.1) := by
  simp_rw [TauCeti.heatKernel_apply]
  exact ((measurable_const.mul measurable_snd).pow_const _).mul
    ((((continuous_norm.pow 2).comp continuous_fst).measurable.neg.div
      (measurable_const.mul measurable_snd)).exp)

private lemma norm_exp_neg_inner_I {n : ℕ} (x ξ : EuclideanSpace ℝ (Fin n)) :
    ‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma integrable_heatKernel_subord_prod {n : ℕ} {α : ℂ} {lam : ℝ}
    (hα : 0 < α.re) (hlam : 0 < lam) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        p.2 ^ (α.re - 1) * Real.exp (-lam * p.2) * TauCeti.heatKernel p.2 p.1)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
        ((volume : Measure ℝ).restrict (Set.Ioi 0))) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x s ↦ s ^ (α.re - 1) * Real.exp (-lam * s) * TauCeti.heatKernel s x
  have hm' : Measurable (Function.uncurry g) :=
    ((measurable_snd.pow_const _).mul ((measurable_const.mul measurable_snd).exp)).mul
      measurable_heatKernel_prod
  have h1d_int : IntegrableOn (fun s : ℝ ↦ s ^ (α.re - 1) * Real.exp (-lam * s))
      (Set.Ioi 0) volume := Integrable.of_integral_ne_zero <| by
    have heq : (fun s : ℝ ↦ s ^ (α.re - 1) * Real.exp (-lam * s)) =
        fun s : ℝ ↦ s ^ (α.re - 1) * Real.exp (-(lam * s)) := by ext s; ring_nf
    rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hlam]; positivity
  refine ⟨hm'.aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖Function.uncurry g p‖ₑ ∂_ < ⊤
  have hae_nonneg : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
      ((volume : Measure ℝ).restrict (Set.Ioi 0))), 0 ≤ Function.uncurry g p :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi) |>.mono
      fun p (hs : 0 < p.2) ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
        (TauCeti.heatKernel_pos hs p.1).le
  rw [lintegral_congr_ae (hae_nonneg.mono fun p hp ↦ Real.eNorm_of_nonneg hp),
    lintegral_prod _ hm'.ennreal_ofReal.aemeasurable,
    lintegral_lintegral_swap hm'.ennreal_ofReal.aemeasurable]
  have hinner : (fun s : ℝ ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g x s)) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioi 0)]
      fun s ↦ ENNReal.ofReal (s ^ (α.re - 1) * Real.exp (-lam * s)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ by
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal ((TauCeti.integrable_heatKernel hs).const_mul _)
        (.of_forall fun x ↦ mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
          (TauCeti.heatKernel_pos hs x).le)]
      simp only [integral_const_mul, TauCeti.integral_heatKernel hs, mul_one]
  dsimp only [Function.uncurry]
  rw [lintegral_congr_ae hinner, ← ofReal_integral_eq_lintegral_ofReal h1d_int
    ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

private lemma integrable_besselPotentialKernel_neg_ofReal (n : ℕ) {α : ℂ} {lam : ℝ}
    (hα : 0 < α.re) (hlam : 0 < lam) :
    Integrable (besselPotentialKernel n α (-lam))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) :=
      ⟨isCompact_univ.measure_lt_top⟩
    rw [show besselPotentialKernel 0 α (-lam) = fun _ ↦ besselPotentialKernel 0 α (-lam) 0 from by
      ext x; rw [Subsingleton.elim x 0]]
    exact integrable_const _
  have : NeZero n := ⟨hn.ne'⟩
  have hprod := integrable_heatKernel_subord_prod (n := n) hα hlam
  have hae_le : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      ‖besselPotentialKernel n α (-lam) x‖ₑ ≤ ‖(Complex.Gamma α)⁻¹‖ₑ *
        ∫⁻ s in Set.Ioi (0 : ℝ),
          ‖s ^ (α.re - 1) * Real.exp (-lam * s) * TauCeti.heatKernel s x‖ₑ :=
    ae_ne_zero.mono fun x hx ↦ by
      rw [besselPotentialKernel_eq_integral_heatKernel α (by simpa using hlam) hx, eNorm_mul]
      gcongr; refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hnorm : ‖(s : ℂ) ^ (α - 1) * Complex.exp ((-lam : ℂ) * (s : ℂ)) *
            (TauCeti.heatKernel s x : ℂ)‖ =
          s ^ (α.re - 1) * Real.exp (-lam * s) * TauCeti.heatKernel s x := by
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.sub_re,
          Complex.one_re, show (-lam : ℂ) * (s : ℂ) = ((-lam * s : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp, Complex.ofReal_re, Complex.norm_real,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos hs x).le]
      have hnn : 0 ≤ s ^ (α.re - 1) * Real.exp (-lam * s) * TauCeti.heatKernel s x :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
          (TauCeti.heatKernel_pos hs x).le
      rw [← ofReal_norm, ← ofReal_norm, hnorm, Real.norm_of_nonneg hnn]
  refine ⟨aestronglyMeasurable_besselPotentialKernel_aux n α (-lam)
    (neg_ofReal_notMem_Ici hlam), (lintegral_mono_ae hae_le).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ (eNorm_lt_top).ne]
  exact ENNReal.mul_lt_top eNorm_lt_top <| by
    rw [← lintegral_prod _ hprod.aestronglyMeasurable.eNorm]; exact hprod.2

/-- Uniform integrable dominating bound for `x ↦ besselPotentialKernel n α (-w) x` on a
nonempty compact subset `K ⊆ Complex.slitPlane` when `0 < Re(α)`. -/
theorem exists_bound_besselPotentialKernel_compact_slitPlane (n : ℕ)
    {α : ℂ} (hα : 0 < α.re) {K : Set ℂ} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsub : K ⊆ Complex.slitPlane) :
    ∃ (C : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ), 0 ≤ C ∧ Integrable F volume ∧
      ∀ w ∈ K, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖besselPotentialKernel n α (-w) x‖ ≤ C * F x := by
  obtain ⟨w_min, hw_min_mem, hw_min_le⟩ := hKc.exists_isMinOn hKne fun w hw ↦
    (Complex.continuous_re.continuousAt.comp
      (continuousAt_id.cpow continuousAt_const (hKsub hw))).continuousWithinAt
  let δ : ℝ := (w_min ^ (1 / 2 : ℂ)).re
  have hδ : 0 < δ := re_cpow_half_pos_of_mem_slitPlane (hKsub hw_min_mem)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun w : ℂ ↦ w ^ (((n : ℂ) - 2 * α) / 4)) fun w hw ↦
      (continuousAt_id.cpow continuousAt_const (hKsub hw)).continuousWithinAt
  let F : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ‖besselPotentialKernel n (α.re : ℂ) (-((δ ^ 2 : ℝ) : ℂ)) x‖
  have hF_int : Integrable F volume :=
    (integrable_besselPotentialKernel_neg_ofReal n (by simpa using hα) (sq_pos_of_pos hδ)).norm
  let C₀ : ℝ := (2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (1 - α.re) *
    (Real.Gamma α.re)⁻¹ * δ ^ (((n : ℝ) - 2 * α.re) / 2)
  have hgam_pos := Real.Gamma_pos_of_pos hα
  have hC₀ : 0 < C₀ := by positivity
  let C_num : ℝ := (2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) * ‖(2 : ℂ) ^ (1 - α)‖ *
    ‖(Complex.Gamma α)⁻¹‖ * max M 0
  refine ⟨C_num / C₀, F, div_nonneg (by positivity) hC₀.le, hF_int, fun w hwK x hx ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hK_le : ‖macdonaldK ((n : ℂ) / 2 - α) (w ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))‖ ≤
      Real.besselK ((n : ℝ) / 2 - α.re) (δ * ‖x‖) := by
    refine (norm_macdonaldK_le _ _).trans ?_
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.besselK_anti_right _ (mul_pos hδ hx0)
      (mul_le_mul_of_nonneg_right (hw_min_le hwK) hx0.le)
  have hF_eq : F x = C₀ * ‖x‖ ^ (α.re - (n : ℝ) / 2) *
      Real.besselK ((n : ℝ) / 2 - α.re) (δ * ‖x‖) := by
    dsimp only [F]; rw [besselPotentialKernel_def, neg_neg]
    have hδsq : (((δ ^ 2 : ℝ) : ℂ)) ^ (((n : ℂ) - 2 * (α.re : ℂ)) / 4) =
        ((δ ^ (((n : ℝ) - 2 * α.re) / 2) : ℝ) : ℂ) := by
      rw [show ((n : ℂ) - 2 * (α.re : ℂ)) / 4 = ((((n : ℝ) - 2 * α.re) / 4 : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_cpow (sq_nonneg δ), ← Real.rpow_natCast δ 2,
        ← Real.rpow_mul hδ.le]; congr 2; ring
    have hδsqrt : (((δ ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (δ : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (sq_nonneg δ), ← Real.sqrt_eq_rpow, Real.sqrt_sq hδ.le]
    have h2 : (2 : ℂ) ^ (1 - (α.re : ℂ)) = (((2 : ℝ) ^ (1 - α.re) : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
        show (1 - (α.re : ℂ)) = ((1 - α.re : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow zero_le_two]
    have hxp : (‖x‖ : ℂ) ^ ((α.re : ℂ) - (n : ℂ) / 2) =
        ((‖x‖ ^ (α.re - (n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show (α.re : ℂ) - (n : ℂ) / 2 = ((α.re - (n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hx0.le]
    have hmac : macdonaldK ((n : ℂ) / 2 - (α.re : ℂ))
          ((((δ ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) =
        (Real.besselK ((n : ℝ) / 2 - α.re) (δ * ‖x‖) : ℂ) := by
      rw [hδsqrt, ← Complex.ofReal_mul, show (n : ℂ) / 2 - (α.re : ℂ) =
        (((n : ℝ) / 2 - α.re : ℝ) : ℂ) by push_cast; ring, macdonaldK_ofReal]
    have hK_pos := Real.besselK_pos ((n : ℝ) / 2 - α.re) (mul_pos hδ hx0)
    rw [hδsq, h2, Complex.Gamma_ofReal, ← Complex.ofReal_inv, hxp, hmac]
    simp only [← Complex.ofReal_mul]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [besselPotentialKernel_def, neg_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
  rw [show C_num / C₀ * F x = C_num * (‖x‖ ^ (α.re - (n : ℝ) / 2) *
      Real.besselK ((n : ℝ) / 2 - α.re) (δ * ‖x‖)) by rw [hF_eq]; field_simp [hC₀.ne']]
  calc _ ≤ (2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) * ‖(2 : ℂ) ^ (1 - α)‖ * ‖(Complex.Gamma α)⁻¹‖ *
        max M 0 * ‖x‖ ^ (α.re - (n : ℝ) / 2) * Real.besselK ((n : ℝ) / 2 - α.re) (δ * ‖x‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hM w hwK).trans (le_max_left _ _)) (by positivity)) (Real.rpow_nonneg hx0.le _))
          hK_le (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [C_num]; ring

/-- **$L^1$ integrability `(2.21)`** of the Bessel potential kernel `besselPotentialKernel n α z`
for all `n : ℕ`, `0 < α.re`, and `z ∉ [0, ∞)`. -/
theorem helmholtzNegPow_integrable_kernel (n : ℕ) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Integrable (besselPotentialKernel n α z)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) :=
      ⟨isCompact_univ.measure_lt_top⟩
    rw [show besselPotentialKernel 0 α z = fun _ ↦ besselPotentialKernel 0 α z 0 from by
      ext x; rw [Subsingleton.elim x 0]]
    exact integrable_const _
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, F, _, hF_int, hbd⟩ := exists_bound_besselPotentialKernel_compact_slitPlane n hα
    isCompact_singleton (Set.singleton_nonempty (-z))
    (Set.singleton_subset_iff.mpr ((neg_mem_slitPlane_iff z).mpr hz))
  refine (hF_int.const_mul C).mono' (aestronglyMeasurable_besselPotentialKernel_aux n α z hz) ?_
  exact ae_ne_zero.mono fun x hx ↦ by simpa only [neg_neg] using hbd (-z) rfl x hx

private lemma bochnerFourier_besselPotentialKernel_of_neg_ofReal (n : ℕ) [NeZero n]
    {α : ℂ} (hα : 0 < α.re) {lam : ℝ} (hlam : 0 < lam)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.bochnerFourier (besselPotentialKernel n α (-lam)) ξ =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • helmholtzSymbol n α (-lam) ξ := by
  rw [MeasureTheory.bochnerFourier_def]
  have hz : (-lam : ℂ).re < 0 := by simpa using hlam
  let h : EuclideanSpace ℝ (Fin n) → ℝ → ℂ := fun x s ↦
    Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (s : ℂ) ^ (α - 1) *
      Complex.exp ((-lam : ℂ) * (s : ℂ)) * (TauCeti.heatKernel s x : ℂ)
  have hae_x : (fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • besselPotentialKernel n α (-lam) x) =ᵐ[volume]
      fun x ↦ (Complex.Gamma α)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), h x s := by
    refine ae_ne_zero.mono fun x hx ↦ ?_; dsimp only
    rw [besselPotentialKernel_eq_integral_heatKernel α hz hx, smul_eq_mul,
      ← mul_assoc, mul_comm (Complex.exp _) (Complex.Gamma α)⁻¹, mul_assoc, ← integral_const_mul]
    congr 1; exact integral_congr_ae (.of_forall fun s ↦ by dsimp only [h]; ring)
  rw [integral_congr_ae hae_x, integral_const_mul]
  let μ_prod : Measure (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).prod ((volume : Measure ℝ).restrict (Set.Ioi 0))
  have hh_int : Integrable (Function.uncurry h) μ_prod := by
    have hm_h : AEStronglyMeasurable (Function.uncurry h) μ_prod :=
      ((((((Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
          (continuous_fst.inner continuous_const)).neg).mul
          continuous_const)).measurable).aestronglyMeasurable).mul
        ((measurable_cpow_const (α - 1)).comp
          (Complex.continuous_ofReal.comp continuous_snd).measurable).aestronglyMeasurable).mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd))).measurable).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.measurable.comp
          measurable_heatKernel_prod).aestronglyMeasurable)
    refine (integrable_heatKernel_subord_prod (n := n) hα hlam).mono hm_h ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
      with p (hs : 0 < p.2)
    have hnn : 0 ≤ p.2 ^ (α.re - 1) * Real.exp (-lam * p.2) * TauCeti.heatKernel p.2 p.1 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
        (TauCeti.heatKernel_pos hs p.1).le
    rw [Function.uncurry, norm_mul, norm_mul, norm_mul, norm_exp_neg_inner_I, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.sub_re, Complex.one_re,
      show (-lam : ℂ) * (p.2 : ℂ) = ((-lam * p.2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg (TauCeti.heatKernel_pos hs p.1).le, Real.norm_of_nonneg hnn]
  rw [finrank_euclideanSpace_fin]; congr 1
  change (Complex.Gamma α)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin n), ∫ s in Set.Ioi (0 : ℝ), h x s = _
  rw [integral_integral_swap hh_int]
  have hinner_s : (fun s : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), h x s) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioi 0)]
      fun s ↦ (s : ℂ) ^ (α - 1) * Complex.exp (-((‖ξ‖ ^ 2 + lam : ℝ) : ℂ) * (s : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hfour_boch : MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.heatKernel s x : ℂ)) ξ =
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) := by
      rw [MeasureTheory.bochnerFourier_eq_smul_fourier, TauCeti.fourier_heatKernel hs,
        finrank_euclideanSpace_fin, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, inv_pow]
      have hpi0 : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
      congr 3; field_simp [hpi0]; ring
    rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin] at hfour_boch
    have hint_heat : ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (TauCeti.heatKernel s x : ℂ) =
        (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) := by
      simpa only [smul_eq_mul] using smul_right_injective ℂ
        (by positivity : ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) ≠ 0) hfour_boch
    have hpull : ∫ x : EuclideanSpace ℝ (Fin n), h x s =
        ((s : ℂ) ^ (α - 1) * Complex.exp ((-lam : ℂ) * (s : ℂ))) *
          ∫ x : EuclideanSpace ℝ (Fin n),
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (TauCeti.heatKernel s x : ℂ) := by
      rw [← integral_const_mul]; congr 1; ext x; simp only [h]; ring
    rw [hpull, hint_heat, Complex.ofReal_exp]
    calc ((s : ℂ) ^ (α - 1) * Complex.exp ((-lam : ℂ) * (s : ℂ))) *
          Complex.exp ((-s * ‖ξ‖ ^ 2 : ℝ) : ℂ)
        = (s : ℂ) ^ (α - 1) *
            (Complex.exp ((-lam : ℂ) * (s : ℂ)) * Complex.exp ((-s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [integral_congr_ae hinner_s]
  have hint_eq : ∫ s : ℝ in Set.Ioi 0, (s : ℂ) ^ (α - 1) *
      Complex.exp (-((‖ξ‖ ^ 2 + lam : ℝ) : ℂ) * (s : ℂ)) =
      (1 / ((‖ξ‖ ^ 2 + lam : ℝ) : ℂ)) ^ α * Complex.Gamma α := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_).trans
      (Complex.integral_cpow_mul_exp_neg_mul_Ioi hα (by positivity : 0 < ‖ξ‖ ^ 2 + lam))
    congr 2; push_cast; ring
  rw [hint_eq, mul_left_comm, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hα), mul_one,
    helmholtzSymbol_apply, sub_neg_eq_add, one_div,
    Complex.inv_cpow_ofReal_nonneg (by positivity : 0 ≤ ‖ξ‖ ^ 2 + lam),
    ← Complex.cpow_neg, Complex.ofReal_add]

/-- Analyticity of `u ↦ besselPotentialKernel n α (-u) x` at `w ∈ Complex.slitPlane` for
`x ≠ 0`. -/
theorem analyticAt_besselPotentialKernel_slitPlane {n : ℕ} {α : ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun u ↦ besselPotentialKernel n α (-u) x) w := by
  have hζ : 0 < (w ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)).re := by
    simpa using mul_pos (re_cpow_half_pos_of_mem_slitPlane hw) (norm_pos_iff.mpr hx)
  have hK : AnalyticAt ℂ (fun u : ℂ ↦
      macdonaldK ((n : ℂ) / 2 - α) (u ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))) w :=
    (analyticAt_macdonaldK_right ((n : ℂ) / 2 - α) hζ).comp
      (f := fun u : ℂ ↦ u ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))
      ((analyticAt_id.cpow analyticAt_const hw).mul analyticAt_const)
  have hprod : AnalyticAt ℂ (fun u : ℂ ↦
      (((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - α) *
        (Complex.Gamma α)⁻¹ * u ^ (((n : ℂ) - 2 * α) / 4) *
        (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) *
        macdonaldK ((n : ℂ) / 2 - α) (u ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))) w :=
    ((analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hw)).mul analyticAt_const).mul hK
  exact hprod.congr (.of_forall fun u ↦ by simp [besselPotentialKernel_def])

/-- **Bochner–Fourier transform of the Bessel potential kernel `(2.6)`**: for `n ≥ 1`, `0 < α.re`,
`z ∉ [0, ∞)`, and `ξ ∈ ℝⁿ`, `bochnerFourier (g_{α,n}^∨(z; ·)) ξ = (2π)^(-n/2) (‖ξ‖² - z)^(-α)`.
Note that `(2π)^(-n/2)` is the exact prefactor matching `fourierMultiplierOp` normalization. -/
theorem bochnerFourier_besselPotentialKernel_eq_smul (n : ℕ) [NeZero n] {α z : ℂ}
    (hα : 0 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.bochnerFourier (besselPotentialKernel n α z) ξ =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • helmholtzSymbol n α z ξ := by
  let Φ : ℂ → ℂ := fun w ↦ MeasureTheory.bochnerFourier (besselPotentialKernel n α (-w)) ξ
  let Ψ : ℂ → ℂ := fun w ↦ ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
    (((‖ξ‖ ^ 2 : ℝ) : ℂ) + w) ^ (-α)
  have hexp_asm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) volume :=
    ((Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).neg).mul
      continuous_const)).measurable).aestronglyMeasurable
  have hΦ_diff : DifferentiableOn ℂ Φ Complex.slitPlane := by
    intro w₀ hw₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Complex.isOpen_slitPlane w₀ hw₀
    let ρ : ℝ := r / 4
    have hρ : 0 < ρ := by positivity
    have hcb : Metric.closedBall w₀ (2 * ρ) ⊆ Complex.slitPlane := fun u hu ↦
      hball (Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith) hu)
    obtain ⟨C, F, _, hF_int, hbd⟩ := exists_bound_besselPotentialKernel_compact_slitPlane n hα
      (isCompact_closedBall w₀ (2 * ρ)) (Metric.nonempty_closedBall.mpr (by positivity)) hcb
    let G : ℂ → EuclideanSpace ℝ (Fin n) → ℂ := fun w x ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * besselPotentialKernel n α (-w) x
    let G' : ℂ → EuclideanSpace ℝ (Fin n) → ℂ := fun w x ↦ deriv (fun u ↦ G u x) w
    have hG_diff (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
        DifferentiableOn ℂ (fun u ↦ G u x) Complex.slitPlane := fun u hu ↦
      (DifferentiableAt.const_mul
        (analyticAt_besselPotentialKernel_slitPlane hx hu).differentiableAt
          _).differentiableWithinAt
    have hG_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (G w) volume :=
      Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hw₀) fun w hw ↦
        hexp_asm.mul (aestronglyMeasurable_besselPotentialKernel_aux n α (-w)
          (by rwa [← neg_mem_slitPlane_iff, neg_neg]))
    have hG_int : Integrable (G w₀) volume :=
      (helmholtzNegPow_integrable_kernel n hα
        (by rwa [← neg_mem_slitPlane_iff, neg_neg])).norm.mono'
        hG_meas.self_of_nhds (.of_forall fun x ↦ by rw [norm_mul, norm_exp_neg_inner_I, one_mul])
    have hG'_meas : AEStronglyMeasurable (G' w₀) volume := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ρ)
      have hN_mem : ∀ m ≥ N, w₀ + (((m + 1 : ℕ) : ℝ) : ℂ)⁻¹ ∈ Complex.slitPlane := fun m hm ↦
        hcb (Metric.mem_closedBall.mpr <| by
          rw [dist_eq_norm, add_sub_cancel_left, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hm1 : 2 / ρ < (m : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
          have hm2 : ((m : ℝ) + 1)⁻¹ < ρ / 2 :=
            (inv_lt_comm₀ (by positivity) (by positivity)).mpr (by
              rw [show (ρ / 2)⁻¹ = 2 / ρ by ring]; exact hm1)
          push_cast; linarith)
      let seq : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun k x ↦
        (((k + N + 1 : ℕ) : ℝ) : ℂ) * (G (w₀ + (((k + N + 1 : ℕ) : ℝ) : ℂ)⁻¹) x - G w₀ x)
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq) (fun k ↦ ?_)
        (ae_ne_zero.mono fun x hx ↦ ?_)
      · have hw_k : -(w₀ + (((k + N + 1 : ℕ) : ℝ) : ℂ)⁻¹) ∉
            Complex.ofReal '' Set.Ici (0 : ℝ) := by
          rw [← neg_mem_slitPlane_iff, neg_neg]; exact hN_mem (k + N) (Nat.le_add_left N k)
        exact ((hexp_asm.mul (aestronglyMeasurable_besselPotentialKernel_aux n α _ hw_k)).sub
          hG_meas.self_of_nhds).const_mul _
      · have hslope := hasDerivAt_iff_tendsto_slope.mp ((hG_diff x hx w₀ hw₀).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hw₀)).hasDerivAt
        have htend : Tendsto (fun k : ℕ ↦ w₀ + (((k + N + 1 : ℕ) : ℝ) : ℂ)⁻¹) atTop
            (𝓝[≠] w₀) := tendsto_nhdsWithin_iff.mpr ⟨by
          have hreal : Tendsto (fun k : ℕ ↦ ((k + N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N + 1)))
          simpa using (tendsto_const_nhds (x := w₀)).add
            ((Complex.continuous_ofReal.tendsto 0).comp hreal),
          Eventually.of_forall fun k ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, inv_eq_zero,
              Complex.ofReal_eq_zero]
            exact Nat.cast_ne_zero.mpr (by omega)⟩
        exact (hslope.comp htend).congr fun k ↦ by simp [seq, slope]
    have hbound : ∀ᵐ x ∂volume, ∀ w ∈ Metric.ball w₀ ρ, ‖G' w x‖ ≤ (C / ρ) * F x :=
      ae_ne_zero.mono fun x hx w hw ↦
        (TauCeti.norm_deriv_le_of_forall_mem_closedBall_two_mul_norm_le
          (hG_diff x hx) hρ hcb (fun u hu ↦ by
            rw [norm_mul, norm_exp_neg_inner_I, one_mul]; exact hbd u hu x hx) hw).trans_eq
          (by ring)
    have hdiff : ∀ᵐ x ∂volume, ∀ w ∈ Metric.ball w₀ ρ, HasDerivAt (fun u ↦ G u x) (G' w x) w :=
      ae_ne_zero.mono fun x hx w hw ↦
        have hws : w ∈ Complex.slitPlane :=
          hcb (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith)) hw)
        ((hG_diff x hx w hws).differentiableAt (Complex.isOpen_slitPlane.mem_nhds hws)).hasDerivAt
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w₀ hρ) hG_meas hG_int hG'_meas hbound (hF_int.const_mul (C / ρ))
      hdiff).2
    have hΦ_eq : Φ = fun w ↦ ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) •
        ∫ x : EuclideanSpace ℝ (Fin n), G w x := by
      ext w; simp only [Φ, MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin, G,
        smul_eq_mul]
    rw [hΦ_eq]
    exact ((hd_int.const_smul (((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)).congr_deriv
      rfl).differentiableAt.differentiableWithinAt
  have hΨ_an : AnalyticOnNhd ℂ Ψ Complex.slitPlane := fun w hw ↦ by
    have hadd_slit : (((‖ξ‖ ^ 2 : ℝ) : ℂ) + w) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hw ⊢
      rcases hw with hre | him
      · left; simp only [Complex.add_re, Complex.ofReal_re]; linarith [sq_nonneg ‖ξ‖]
      · right; simp only [Complex.add_im, Complex.ofReal_im, zero_add]; exact him
    have hΨ_w : AnalyticAt ℂ (fun u : ℂ ↦
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) + u) ^ (-α)) w :=
      analyticAt_const.mul ((analyticAt_const.add analyticAt_id).cpow analyticAt_const hadd_slit)
    exact hΨ_w.congr (.of_forall fun u ↦ by dsimp only [Ψ]; rw [Complex.real_smul])
  have heq_pos : ∀ t : ℝ, 0 < t → Φ t = Ψ t := fun t ht ↦ by
    simpa [Φ, Ψ, helmholtzSymbol_apply, sub_neg_eq_add] using
      bochnerFourier_besselPotentialKernel_of_neg_ofReal n hα ht ξ
  have hres := (hΦ_diff.analyticOnNhd Complex.isOpen_slitPlane).eqOn_slitPlane_of_ofReal_pos_eq
    hΨ_an heq_pos ((neg_mem_slitPlane_iff z).mpr hz)
  simpa [Φ, Ψ, helmholtzSymbol_apply, sub_eq_add_neg] using hres

/-- Counterexample showing that the printed Bochner–Fourier formula without `(2π)^(-n/2)`
differs from `bochnerFourier (besselPotentialKernel 1 1 (-1)) 0`. -/
theorem bochnerFourier_besselPotentialKernel_ne_printed_206 :
    MeasureTheory.bochnerFourier (besselPotentialKernel 1 1 (-1)) 0 ≠
      helmholtzSymbol 1 1 (-1) 0 := by
  have hz : (-1 : ℂ) ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
    simpa using neg_ofReal_notMem_Ici one_pos
  rw [bochnerFourier_besselPotentialKernel_eq_smul 1 (by norm_num) hz 0, Complex.real_smul]
  have hsym : helmholtzSymbol 1 1 (-1) 0 = 1 := by simp [helmholtzSymbol_apply]
  rw [hsym, mul_one]
  intro h
  have h1 : (2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) = 1 :=
    Complex.ofReal_injective (by simpa using h)
  have hlt : (2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) < 1 := by
    rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith [Real.two_le_pi]) (by norm_num))
  linarith

/-- **Bessel-kernel convolution representation of `(H₀ - zI)^(-α)` (`(2.23)`–`(2.24)`)**:
for `n ≥ 1`, `0 < Re(α)`, `z ∉ [0, ∞)`, and `f ∈ L²(ℝⁿ)`,
`((H₀ - zI)^(-α) f)(x) = ∫ y, g_{α,n}^∨(z; x - y) f(y)` for almost every `x ∈ ℝⁿ`. -/
theorem helmholtzNegPow_ae_eq_convolution (n : ℕ) [NeZero n] {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (helmholtzNegPow n α z hα hz f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), besselPotentialKernel n α z (x - y) * f y := by
  rw [helmholtzNegPow_apply]
  change (fourierMultiplierOp n (helmholtzSymbol n α z) (memLp_top_helmholtzSymbol n hα hz) f :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] _
  exact fourierMultiplierOp_ae_eq_convolution_of_bochnerFourier
    (helmholtzNegPow_integrable_kernel n hα hz)
    (.of_forall (bochnerFourier_besselPotentialKernel_eq_smul n hα hz))
    (memLp_top_helmholtzSymbol n hα hz) f

/-- Operator identity `(H₀ - zI)^(-α) = convOpLp n 2 (g_{α,n}^∨(z; ·))` on `L²(ℝⁿ)`
for `n ≥ 1`, `0 < Re(α)`, and `z ∉ [0, ∞)`. -/
theorem helmholtzNegPow_eq_convOpLp (n : ℕ) [NeZero n] {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    helmholtzNegPow n α z hα hz =
      convOpLp n 2 (besselPotentialKernel n α z) (helmholtzNegPow_integrable_kernel n hα hz) := by
  ext1 f
  apply Lp.ext
  exact (helmholtzNegPow_ae_eq_convolution n hα hz f).trans
    (convOpLp_apply_ae_swap n 2 (besselPotentialKernel n α z)
      (helmholtzNegPow_integrable_kernel n hα hz) f).symm

/-- **Resolvent convolution representation `(2.3)`**: for `n ≥ 1`, `z ∉ [0, ∞)`, and `f ∈ L²(ℝⁿ)`,
`((H₀ - zI)⁻¹ f)(x) = ∫ y, g_{1,n}^∨(z; x - y) f(y)` almost everywhere. -/
theorem subInv_freeLaplacianOp_ae_eq_convolution (n : ℕ) [NeZero n] {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((freeLaplacianOp n).subInv z f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), besselPotentialKernel n 1 z (x - y) * f y := by
  rw [← helmholtzNegPow_one n hz]
  exact helmholtzNegPow_ae_eq_convolution n (by norm_num) hz f

/-- **Explicit Macdonald resolvent kernel `(2.3)`–`(2.4)`**: for `n ≥ 1`, `z ∉ [0, ∞)`, and
`f ∈ L²(ℝⁿ)`, `(H₀ - zI)⁻¹ f` is given almost everywhere by convolution with
`(2π)^{-n/2} (-z)^{(n-2)/4} ‖x - y‖^{(2-n)/2} K_{(n-2)/2}((-z)^{1/2} ‖x - y‖)`. -/
theorem subInv_freeLaplacianOp_ae_eq_convolution_besselK (n : ℕ) [NeZero n] {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((freeLaplacianOp n).subInv z f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (-z) ^ (((n : ℂ) - 2) / 4) *
          (‖x - y‖ : ℂ) ^ ((2 - (n : ℂ)) / 2) *
          macdonaldK (((n : ℂ) - 2) / 2) ((-z) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) * f y := by
  refine (subInv_freeLaplacianOp_ae_eq_convolution n hz f).trans (.of_forall fun x ↦ ?_)
  refine integral_congr_ae
    (((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae ae_ne_zero).mono
      fun y _ ↦ ?_)
  dsimp only; rw [besselPotentialKernel_one, ← macdonaldK_ofReal_left]; push_cast; rfl

/-- **One-dimensional resolvent kernel `(2.3)`–`(2.4)` (`n = 1` branch)**: for `z ∉ [0, ∞)` and
`f ∈ L²(ℝ¹)`, `((H₀ - zI)⁻¹ f)(x) = ∫ y, (2(-z)^{1/2})⁻¹ exp(-(-z)^{1/2} ‖x - y‖) f(y)` a.e. -/
theorem subInv_freeLaplacianOp_dim_one_ae_eq_convolution {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    ((freeLaplacianOp 1).subInv z f : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin 1),
        (2 * (-z) ^ (1 / 2 : ℂ))⁻¹ * Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) * f y := by
  refine (subInv_freeLaplacianOp_ae_eq_convolution 1 hz f).trans (.of_forall fun x ↦ ?_)
  refine integral_congr_ae
    (((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae ae_ne_zero).mono
      fun y hy ↦ ?_)
  dsimp only; rw [besselPotentialKernel_one_dim_one hz hy]

end ConvolutionKernel

end Papers.arxiv_2311_05095

end

