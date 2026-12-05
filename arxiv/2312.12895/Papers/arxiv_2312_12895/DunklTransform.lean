module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.ParitySubspaces
public import Papers.arxiv_2312_12895.DunklKernelBessel
public import PaperLib.Analysis.Fourier.BesselHankel.Plancherel
public import PaperLib.Analysis.Fourier.BesselHankel.Kernel

import Papers.arxiv_2312_12895.DunklKernelAsymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The One-Dimensional Dunkl Transform, Plancherel Theory, and Complex Gaussians

Formalization of the integral and unitary `L^2(ℝ, |x|^{2ν} dx)` Dunkl transforms, parity
reductions, `ν = 0` Fourier specialization, Plancherel/Parseval pairings, complex Gaussian
transforms (`\eqref{Df}`–`\eqref{DinvGauss}`), and the Erratum #2 counterexample (Section 2.2
of Georg Junker, `arXiv:2312.12895v1`), under standard Lean axioms.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real InnerProductSpace
namespace Papers.arxiv_2312_12895

/-! ### 1. Integral Dunkl Transform, Inverse, and `ν = 0` Specialization -/

/-- Integral Dunkl transform `D[f](k) = c_ν⁻¹ ∫ |x|^{2ν} f(x) E_ν(-i k x) dx` (`\eqref{Df}`). -/
def dunklIntegral (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) : ℂ := ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
  ∫ x, f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))) ∂(dunklMeasure ν)
/-- Definitional unfolding of `dunklIntegral`. -/
theorem dunklIntegral_def (ν : ℝ) (f : ℝ → ℂ) : dunklIntegral ν f = fun k : ℝ ↦
    ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
      ∫ x, f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))) ∂(dunklMeasure ν) := by rfl
/-- Pointwise evaluation of `dunklIntegral`. -/
@[simp] theorem dunklIntegral_apply (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) : dunklIntegral ν f k =
    ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
      ∫ x, f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))) ∂(dunklMeasure ν) := by rfl

/-- Inverse integral Dunkl transform (`\eqref{Dinvg}`). -/
def dunklInvIntegral (ν : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ := ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
  ∫ k, g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) ∂(dunklMeasure ν)
/-- Definitional unfolding of `dunklInvIntegral`. -/
theorem dunklInvIntegral_def (ν : ℝ) (g : ℝ → ℂ) : dunklInvIntegral ν g = fun x : ℝ ↦
    ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
      ∫ k, g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) ∂(dunklMeasure ν) := by rfl
/-- Pointwise evaluation of `dunklInvIntegral`. -/
@[simp] theorem dunklInvIntegral_apply (ν : ℝ) (g : ℝ → ℂ) (x : ℝ) : dunklInvIntegral ν g x =
    ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
      ∫ k, g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) ∂(dunklMeasure ν) := by rfl

/-- Reflection compatibility: `D⁻¹[g](x) = D[g](-x)`. -/
theorem dunklInvIntegral_eq_dunklIntegral_neg (ν : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    dunklInvIntegral ν g x = dunklIntegral ν g (-x) := by
  simp only [dunklInvIntegral_apply, dunklIntegral_apply, Complex.ofReal_neg]
  congr 2; ext k; congr 2; ring
/-- Reflection compatibility via `k ↦ -k`: `D⁻¹[g](x) = D[R g](x)`. -/
theorem dunklInvIntegral_eq_dunklIntegral_reflectionOp (ν : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    dunklInvIntegral ν g x = dunklIntegral ν (reflectionOp g) x := by
  simp only [dunklInvIntegral_apply, dunklIntegral_apply]; congr 1
  rw [← integral_dunklMeasure_comp_neg ν (fun k ↦ g k * dunklKernel ν (Complex.I * ↑k * ↑x))]
  exact integral_congr_ae (ae_of_all _ fun k ↦ by
    simp only [reflectionOp_apply, Complex.ofReal_neg]; congr 2; ring)

/-- At `ν = 0`, `dunklMeasure 0` equals Lebesgue measure on `ℝ`. -/
theorem dunklMeasure_zero : dunklMeasure 0 = volume := by rw [dunklMeasure_def]; simp
/-- At `ν = 0`, `dunklIntegral 0` reduces to the unitary Fourier transform on `ℝ` (`\eqref{Df}`). -/
theorem dunklIntegral_zero_order (f : ℝ → ℂ) (k : ℝ) : dunklIntegral 0 f k =
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ x : ℝ, f x * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) := by
  simp [dunklIntegral_apply, dunklMeasure_zero]
/-- At `ν = 0`, `dunklInvIntegral 0` reduces to the unitary inverse Fourier transform. -/
theorem dunklInvIntegral_zero_order (g : ℝ → ℂ) (x : ℝ) : dunklInvIntegral 0 g x =
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ k : ℝ, g k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  simp [dunklInvIntegral_apply, dunklMeasure_zero]
/-- Congruence of `dunklIntegral` under `dunklMeasure ν`-a.e. equality. -/
theorem dunklIntegral_congr_ae (ν : ℝ) {f g : ℝ → ℂ} (hfg : f =ᵐ[dunklMeasure ν] g) (k : ℝ) :
    dunklIntegral ν f k = dunklIntegral ν g k := by
  simp only [dunklIntegral_apply]
  exact congrArg _ (integral_congr_ae (hfg.mono fun x hx ↦ by dsimp only; rw [hx]))
/-- Congruence of `dunklInvIntegral` under `dunklMeasure ν`-a.e. equality. -/
theorem dunklInvIntegral_congr_ae (ν : ℝ) {f g : ℝ → ℂ} (hfg : f =ᵐ[dunklMeasure ν] g) (x : ℝ) :
    dunklInvIntegral ν f x = dunklInvIntegral ν g x := by
  rw [dunklInvIntegral_eq_dunklIntegral_neg, dunklInvIntegral_eq_dunklIntegral_neg]
  exact dunklIntegral_congr_ae ν hfg (-x)
/-- Additivity of `dunklIntegral`. -/
theorem dunklIntegral_add {ν : ℝ} {f g : ℝ → ℂ} {k : ℝ}
    (hf : Integrable (fun x ↦ f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))))
      (dunklMeasure ν)) (hg : Integrable (fun x ↦
      g x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))) (dunklMeasure ν)) :
    dunklIntegral ν (f + g) k = dunklIntegral ν f k + dunklIntegral ν g k := by
  simp only [dunklIntegral_apply, Pi.add_apply, add_mul]; rw [integral_add hf hg, mul_add]
/-- Scalar homogeneity of `dunklIntegral`. -/
theorem dunklIntegral_smul (ν : ℝ) (c : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    dunklIntegral ν (c • f) k = c * dunklIntegral ν f k := by
  simp only [dunklIntegral_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring

/-! ### 2. Parity Reductions to 1D Hankel Transforms -/

private lemma neg_I_mul_ofReal (k x : ℝ) :
    -(Complex.I * (k : ℂ) * (x : ℂ)) = Complex.I * (((-k * x : ℝ) : ℂ)) := by push_cast; ring

private lemma integrable_mul_dunklKernel_of_bound {ν C : ℝ} (hν : -1 / 2 < ν) {f : ℝ → ℂ}
    (hf : Integrable f (dunklMeasure ν)) (k : ℝ) (hbd : ∀ᵐ x ∂(dunklMeasure ν),
      ‖f x‖ * ‖dunklKernel ν (Complex.I * (((-k * x : ℝ) : ℂ)))‖ ≤ C * ‖f x‖) :
    Integrable (fun x ↦ f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))))
      (dunklMeasure ν) :=
  (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul ((differentiable_dunklKernel
    hν).continuous.comp (by fun_prop : Continuous fun x : ℝ ↦
      -(Complex.I * (k : ℂ) * (x : ℂ)))).aestronglyMeasurable)
    (hbd.mono fun x hx ↦ by simpa [norm_mul, neg_I_mul_ofReal] using hx)

private lemma integrable_mul_dunklKernel_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℂ}
    (hf : Integrable f (dunklMeasure ν)) (k : ℝ) : Integrable (fun x ↦
      f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))) (dunklMeasure ν) :=
  integrable_mul_dunklKernel_of_bound (C := 1) (by linarith) hf k (ae_of_all _ fun x ↦ by
    rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_dunklKernel_I_mul_ofReal_le_one hν (-k * x)))

private lemma integrable_mul_dunklKernel_of_boundedSupport {ν : ℝ} (hν : -1 / 2 < ν)
    {f : ℝ → ℂ} (hf : Integrable f (dunklMeasure ν)) {R : ℝ}
    (hsupp : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → f x = 0) (k : ℝ) : Integrable (fun x ↦
      f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))) (dunklMeasure ν) := by
  refine integrable_mul_dunklKernel_of_bound (C := 1 + |k| * max R 0 / (2 * ν + 1)) hν hf k ?_
  filter_upwards [hsupp] with x hx; by_cases hR : R < |x|
  · simp [hx hR]
  · have hbd := norm_dunklKernel_I_mul_ofReal_le hν (-k * x); rw [abs_mul, abs_neg] at hbd
    have hle : |x| ≤ max R 0 := (not_lt.mp hR).trans (le_max_left R 0)
    have h2ν : 0 ≤ 2 * ν + 1 := by linarith
    rw [mul_comm (1 + _)]; exact mul_le_mul_of_nonneg_left (hbd.trans (by gcongr)) (norm_nonneg _)

private lemma dunklIntegral_of_symm {ν : ℝ} (hν : -1 / 2 < ν) {f : ℝ → ℂ} (k : ℝ)
    (hf_int : Integrable (fun x ↦ f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))))
      (dunklMeasure ν)) {h : ℝ → ℂ} (hh_ev : IsEvenFun h)
    (hh_eq : ∀ x, (1 / 2 : ℂ) * (f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))) +
      f (-x) * dunklKernel ν (-(Complex.I * (k : ℂ) * ((-x : ℝ) : ℂ)))) =
        ((dunklNormConst ν / 2 : ℝ) : ℂ) * h x) :
    dunklIntegral ν f k = ∫ x in Set.Ioi (0 : ℝ), ((x ^ (2 * ν) : ℝ) : ℂ) * h x := by
  have hgn : Integrable (fun x ↦ f (-x) *
      dunklKernel ν (-(Complex.I * (k : ℂ) * ((-x : ℝ) : ℂ)))) (dunklMeasure ν) :=
    (measurePreserving_neg_dunklMeasure ν).integrable_comp_of_integrable hf_int
  have hsymm : ∫ x, f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))) ∂(dunklMeasure ν) =
      ∫ x, (1 / 2 : ℂ) * (f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))) +
        f (-x) * dunklKernel ν (-(Complex.I * (k : ℂ) * ((-x : ℝ) : ℂ)))) ∂(dunklMeasure ν) := by
    rw [integral_const_mul, integral_add hf_int hgn, integral_dunklMeasure_comp_neg ν
      (fun x ↦ f x * dunklKernel ν (-(Complex.I * ↑k * ↑x))), ← two_mul]; ring
  rw [dunklIntegral_apply, hsymm]; simp_rw [hh_eq]
  rw [integral_const_mul, integral_dunklMeasure_of_isEvenFun ν hh_ev,
    integral_besselMeasure1D_eq_setIntegral, Complex.real_smul,
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ Complex.real_smul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr (dunklNormConst_pos hν).ne']

/-- Even-function reduction of `dunklIntegral` to `MeasureTheory.hankelIntegral1D (2 * ν)`
for `-1 / 2 < ν` when the Dunkl integrand is `dunklMeasure ν`-integrable. -/
theorem dunklIntegral_of_isEvenFun_of_integrable {ν : ℝ} (hν : -1 / 2 < ν) {f : ℝ → ℂ}
    (hf_even : IsEvenFun f) (k : ℝ) (hf_int : Integrable (fun x ↦
      f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))) (dunklMeasure ν)) :
    dunklIntegral ν f k = MeasureTheory.hankelIntegral1D (2 * ν) f |k| := by
  have hf_ev := (isEvenFun_def _).mp hf_even
  have hev : IsEvenFun fun x : ℝ ↦ f x * (MeasureTheory.hankelKernel1D (2 * ν) (|x| * |k|) : ℂ) :=
    (isEvenFun_def _).mpr fun x ↦ by simp [hf_ev x, abs_neg]
  rw [dunklIntegral_of_symm hν k hf_int hev fun x ↦ ?_, MeasureTheory.hankelIntegral1D_def]
  · exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]; ring
  · rw [hf_ev x, show -(Complex.I * (k : ℂ) * (x : ℂ)) = -Complex.I * ((k * x : ℝ) : ℂ) by
      push_cast; ring, show -(Complex.I * (k : ℂ) * ((-x : ℝ) : ℂ)) = Complex.I * ((k * x : ℝ) : ℂ)
      by push_cast; ring, ← mul_add, mul_comm (1 / 2 : ℂ), mul_assoc, one_div, ← div_eq_mul_inv,
      add_comm, dunklKernel_I_mul_ofReal_even_part hν (k * x), abs_mul, mul_comm |k| |x|]
    push_cast; ring
/-- Even-function reduction of `dunklIntegral` on `L^1(dunklMeasure ν)` for `0 ≤ ν`. -/
theorem dunklIntegral_of_isEvenFun {ν : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℂ} (hf_even : IsEvenFun f)
    (hf_int : Integrable f (dunklMeasure ν)) (k : ℝ) :
    dunklIntegral ν f k = MeasureTheory.hankelIntegral1D (2 * ν) f |k| :=
  dunklIntegral_of_isEvenFun_of_integrable (by linarith) hf_even k
    (integrable_mul_dunklKernel_of_nonneg hν hf_int k)
/-- Even-function reduction of `dunklIntegral` for boundedly supported `L^1` functions. -/
theorem dunklIntegral_of_isEvenFun_of_boundedSupport {ν : ℝ} (hν : -1 / 2 < ν) {f : ℝ → ℂ}
    (hf_even : IsEvenFun f) (hf_int : Integrable f (dunklMeasure ν)) {R : ℝ}
    (hsupp : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → f x = 0) (k : ℝ) :
    dunklIntegral ν f k = MeasureTheory.hankelIntegral1D (2 * ν) f |k| :=
  dunklIntegral_of_isEvenFun_of_integrable hν hf_even k
    (integrable_mul_dunklKernel_of_boundedSupport hν hf_int hsupp k)

/-- Expressing `hankelIntegral1D (2 * ν) f k` for `k > 0` in terms of `Real.besselJ (ν - 1/2)`. -/
theorem hankelIntegral1D_two_mul_eq_besselJ (ν : ℝ) (f : ℝ → ℂ) {k : ℝ} (hk : 0 < k) :
    MeasureTheory.hankelIntegral1D (2 * ν) f k = ((k ^ (-(ν - 1 / 2)) : ℝ) : ℂ) *
      ∫ x in Set.Ioi (0 : ℝ), ((x ^ (ν + 1 / 2) : ℝ) : ℂ) * f x *
        (Real.besselJ (ν - 1 / 2) (k * x) : ℂ) := by
  rw [MeasureTheory.hankelIntegral1D_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hxp : x ^ (-(ν - 1 / 2)) * x ^ (2 * ν) = x ^ (ν + 1 / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [MeasureTheory.hankelKernel1D_of_ne_zero (2 * ν) (mul_pos hx0 hk).ne',
    show (2 * ν - 1) / 2 = ν - 1 / 2 by ring, show -(2 * ν - 1) / 2 = -(ν - 1 / 2) by ring,
    Real.mul_rpow hx0.le hk.le, mul_comm x k]; push_cast [← hxp]; ring
/-- Bessel `J_{ν - 1/2}` formula for the Dunkl transform of an even function (`0 ≤ ν`, `k > 0`). -/
theorem dunklIntegral_of_isEvenFun_besselJ {ν : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℂ}
    (hf_even : IsEvenFun f) (hf_int : Integrable f (dunklMeasure ν)) {k : ℝ} (hk : 0 < k) :
    dunklIntegral ν f k = ((k ^ (-(ν - 1 / 2)) : ℝ) : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
      ((x ^ (ν + 1 / 2) : ℝ) : ℂ) * f x * (Real.besselJ (ν - 1 / 2) (k * x) : ℂ) := by
  rw [dunklIntegral_of_isEvenFun hν hf_even hf_int k, abs_of_pos hk]
  exact hankelIntegral1D_two_mul_eq_besselJ ν f hk

/-- Odd-function reduction of `dunklIntegral` to `MeasureTheory.hankelIntegral1D (2 * ν + 2)`. -/
theorem dunklIntegral_of_isOddFun_of_integrable {ν : ℝ} (hν : -1 / 2 < ν) {f : ℝ → ℂ}
    (hf_odd : IsOddFun f) (k : ℝ) (hf_int : Integrable (fun x ↦
      f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))) (dunklMeasure ν)) :
    dunklIntegral ν f k = (-Complex.I * (k : ℂ)) *
      MeasureTheory.hankelIntegral1D (2 * ν + 2) (fun x ↦ f x / (x : ℂ)) |k| := by
  have hf_od := (isOddFun_def _).mp hf_odd
  have hev : IsEvenFun fun x : ℝ ↦ (-Complex.I * (k : ℂ)) *
      (f x * (x : ℂ) * (MeasureTheory.hankelKernel1D (2 * ν + 2) (|x| * |k|) : ℂ)) :=
    (isEvenFun_def _).mpr fun x ↦ by simp only [hf_od x, abs_neg]; push_cast; ring
  rw [dunklIntegral_of_symm hν k hf_int hev fun x ↦ ?_,
    MeasureTheory.hankelIntegral1D_def, ← integral_const_mul]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [abs_of_pos hx0, Real.rpow_add hx0, Real.rpow_two]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx0.ne']
  · rw [hf_od x, show -(Complex.I * (k : ℂ) * (x : ℂ)) = -Complex.I * ((k * x : ℝ) : ℂ) by
      push_cast; ring, show -(Complex.I * (k : ℂ) * ((-x : ℝ) : ℂ)) = Complex.I * ((k * x : ℝ) : ℂ)
      by push_cast; ring, show f x * dunklKernel ν (-Complex.I * ((k * x : ℝ) : ℂ)) +
      -f x * dunklKernel ν (Complex.I * ((k * x : ℝ) : ℂ)) = f x * -(dunklKernel ν (Complex.I *
        ((k * x : ℝ) : ℂ)) - dunklKernel ν (-Complex.I * ((k * x : ℝ) : ℂ))) by ring,
      mul_comm (1 / 2 : ℂ), mul_assoc, one_div, neg_mul, ← div_eq_mul_inv,
      dunklKernel_I_mul_ofReal_odd_part hν (k * x), abs_mul, mul_comm |k| |x|]
    push_cast; ring
/-- Odd-function reduction of `dunklIntegral` on `L^1(dunklMeasure ν)` for `0 ≤ ν`. -/
theorem dunklIntegral_of_isOddFun {ν : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℂ} (hf_odd : IsOddFun f)
    (hf_int : Integrable f (dunklMeasure ν)) (k : ℝ) : dunklIntegral ν f k =
    (-Complex.I * (k : ℂ)) * MeasureTheory.hankelIntegral1D (2 * ν + 2)
      (fun x ↦ f x / (x : ℂ)) |k| :=
  dunklIntegral_of_isOddFun_of_integrable (by linarith) hf_odd k
    (integrable_mul_dunklKernel_of_nonneg hν hf_int k)
/-- Odd-function reduction of `dunklIntegral` for boundedly supported `L^1` functions. -/
theorem dunklIntegral_of_isOddFun_of_boundedSupport {ν : ℝ} (hν : -1 / 2 < ν) {f : ℝ → ℂ}
    (hf_odd : IsOddFun f) (hf_int : Integrable f (dunklMeasure ν)) {R : ℝ}
    (hsupp : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → f x = 0) (k : ℝ) : dunklIntegral ν f k =
    (-Complex.I * (k : ℂ)) * MeasureTheory.hankelIntegral1D (2 * ν + 2)
      (fun x ↦ f x / (x : ℂ)) |k| :=
  dunklIntegral_of_isOddFun_of_integrable hν hf_odd k
    (integrable_mul_dunklKernel_of_boundedSupport hν hf_int hsupp k)

/-! ### 3. Unitary `L^2` Dunkl Transform, Integral Agreement, and Parseval/Plancherel -/

private lemma dunklParityTransform_norm_map {ν : ℝ} (hν : -1 / 2 < ν)
    (p : WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * ν)) ×
      Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2)))) :
    ‖WithLp.toLp 2 (MeasureTheory.hankelTransform1D (2 * ν) (by linarith) p.fst,
      -(Complex.I • MeasureTheory.hankelTransform1D (2 * ν + 2) (by linarith) p.snd))‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 _), WithLp.prod_norm_sq_eq_of_L2 p]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, norm_smul, Complex.norm_I, one_mul,
    MeasureTheory.norm_hankelTransform1D]

private def dunklParityTransform (ν : ℝ) (hν : -1 / 2 < ν) :
    WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * ν)) ×
      Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2))) ≃ₗᵢ[ℂ]
    WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * ν)) ×
      Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2))) where
  toFun p := WithLp.toLp 2 (MeasureTheory.hankelTransform1D (2 * ν) (by linarith) p.fst,
    -(Complex.I • MeasureTheory.hankelTransform1D (2 * ν + 2) (by linarith) p.snd))
  invFun q := WithLp.toLp 2 (MeasureTheory.hankelTransform1D (2 * ν) (by linarith) q.fst,
    Complex.I • MeasureTheory.hankelTransform1D (2 * ν + 2) (by linarith) q.snd)
  map_add' _ _ := by rw [WithLp.ext_iff]; ext1 <;> simp [map_add]; abel
  map_smul' c p := by
    rw [WithLp.ext_iff]; ext1
    · simp only [WithLp.ofLp_smul, Prod.smul_fst, WithLp.smul_fst, map_smul, RingHom.id_apply]
    · simp only [WithLp.ofLp_smul, Prod.smul_snd, WithLp.smul_snd, map_smul, smul_neg, smul_smul,
        mul_comm Complex.I c, RingHom.id_apply]
  left_inv _ := by
    rw [WithLp.ext_iff]; ext1 <;> simp [MeasureTheory.hankelTransform1D_involutive, smul_smul]
  right_inv _ := by
    rw [WithLp.ext_iff]; ext1 <;> simp [MeasureTheory.hankelTransform1D_involutive, smul_smul]
  norm_map' := dunklParityTransform_norm_map hν

/-- Unitary `L^2(dunklMeasure ν)` Dunkl transform for `-1 / 2 < ν`, constructed by conjugating
`(H_{2ν}, -i H_{2ν+2})` via `dunklParityEquiv ν hν`. -/
def dunklTransform (ν : ℝ) (hν : -1 / 2 < ν) :
    Lp ℂ 2 (dunklMeasure ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure ν) :=
  (dunklParityEquiv ν hν).trans ((dunklParityTransform ν hν).trans (dunklParityEquiv ν hν).symm)
/-- Definitional unfolding of `dunklTransform`. -/
theorem dunklTransform_def (ν : ℝ) (hν : -1 / 2 < ν) :
    ⇑(dunklTransform ν hν) = fun f ↦ (dunklParityEquiv ν hν).symm (WithLp.toLp 2
      (MeasureTheory.hankelTransform1D (2 * ν) (by linarith) (dunklParityEquiv ν hν f).fst,
       -(Complex.I • MeasureTheory.hankelTransform1D (2 * ν + 2) (by linarith)
         (dunklParityEquiv ν hν f).snd))) := by rfl
/-- Evaluation of `dunklTransform` through `dunklParityEquiv`. -/
@[simp] theorem dunklTransform_apply (ν : ℝ) (hν : -1 / 2 < ν) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklTransform ν hν f = (dunklParityEquiv ν hν).symm (WithLp.toLp 2
      (MeasureTheory.hankelTransform1D (2 * ν) (by linarith) (dunklParityEquiv ν hν f).fst,
       -(Complex.I • MeasureTheory.hankelTransform1D (2 * ν + 2) (by linarith)
         (dunklParityEquiv ν hν f).snd))) := by rfl
/-- Evaluation of `(dunklTransform ν hν).symm` through `dunklParityEquiv`. -/
@[simp] theorem dunklTransform_symm_apply (ν : ℝ) (hν : -1 / 2 < ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    (dunklTransform ν hν).symm f = (dunklParityEquiv ν hν).symm (WithLp.toLp 2
      (MeasureTheory.hankelTransform1D (2 * ν) (by linarith) (dunklParityEquiv ν hν f).fst,
       Complex.I • MeasureTheory.hankelTransform1D (2 * ν + 2) (by linarith)
         (dunklParityEquiv ν hν f).snd)) := by rfl

/-- Plancherel isometry: `‖dunklTransform ν hν f‖ = ‖f‖`. -/
theorem norm_dunklTransform {ν : ℝ} (hν : -1 / 2 < ν) (f : Lp ℂ 2 (dunklMeasure ν)) :
    ‖dunklTransform ν hν f‖ = ‖f‖ := (dunklTransform ν hν).norm_map f
/-- Adjoint relation (`\eqref{Dinvg}`): `⟪D f, g⟫_ℂ = ⟪f, D⁻¹ g⟫_ℂ`. -/
theorem inner_dunklTransform {ν : ℝ} (hν : -1 / 2 < ν) (f g : Lp ℂ 2 (dunklMeasure ν)) :
    ⟪dunklTransform ν hν f, g⟫_ℂ = ⟪f, (dunklTransform ν hν).symm g⟫_ℂ := by
  calc ⟪dunklTransform ν hν f, g⟫_ℂ
      = ⟪dunklTransform ν hν f, dunklTransform ν hν ((dunklTransform ν hν).symm g)⟫_ℂ := by
        rw [(dunklTransform ν hν).apply_symm_apply]
    _ = ⟪f, (dunklTransform ν hν).symm g⟫_ℂ := (dunklTransform ν hν).inner_map_map _ _
/-- Plancherel inner-product identity (`\eqref{Ortho}`): `⟪D f, D g⟫_ℂ = ⟪f, g⟫_ℂ`. -/
theorem inner_dunklTransform_map_map {ν : ℝ} (hν : -1 / 2 < ν) (f g : Lp ℂ 2 (dunklMeasure ν)) :
    ⟪dunklTransform ν hν f, dunklTransform ν hν g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (dunklTransform ν hν).inner_map_map f g
/-- `dunklTransform` commutes with `dunklReflection`: `D (R f) = R (D f)`. -/
theorem dunklTransform_comp_reflection {ν : ℝ} (hν : -1 / 2 < ν) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklTransform ν hν (dunklReflection ν f) = dunklReflection ν (dunklTransform ν hν f) :=
  (dunklParityEquiv ν hν).injective (by simp [dunklTransform_apply, dunklParityEquiv_reflection])
/-- Inverse Dunkl transform equals `D ∘ R`: `D⁻¹ f = D (R f)`. -/
theorem dunklTransform_symm_eq_comp_reflection {ν : ℝ} (hν : -1 / 2 < ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    (dunklTransform ν hν).symm f = dunklTransform ν hν (dunklReflection ν f) :=
  (dunklParityEquiv ν hν).injective
    (by simp [dunklTransform_symm_apply, dunklTransform_apply, dunklParityEquiv_reflection])
/-- Squaring `dunklTransform` yields the reflection operator: `D (D f) = R f`. -/
theorem dunklTransform_apply_twice {ν : ℝ} (hν : -1 / 2 < ν) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklTransform ν hν (dunklTransform ν hν f) = dunklReflection ν f := by
  apply (dunklParityEquiv ν hν).injective
  simp only [dunklTransform_apply, (dunklParityEquiv ν hν).apply_symm_apply,
    dunklParityEquiv_reflection, WithLp.toLp_fst, WithLp.toLp_snd,
    MeasureTheory.hankelTransform1D_involutive, map_neg, map_smul, smul_neg, smul_smul,
    Complex.I_mul_I]
  rw [WithLp.ext_iff]; ext1 <;> simp
/-- Fourth power of `dunklTransform` is the identity: `D^4 f = f`. -/
theorem dunklTransform_pow_four {ν : ℝ} (hν : -1 / 2 < ν) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklTransform ν hν (dunklTransform ν hν (dunklTransform ν hν (dunklTransform ν hν f))) =
      f := by
  rw [dunklTransform_apply_twice, dunklTransform_apply_twice, dunklReflection_apply_twice]

private lemma besselMeasure1DSub_ae_of_dunkl {ν α : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(dunklMeasure ν), P x) : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), P x.val := by
  have hac : besselMeasure1D α ≪ volume.restrict (Set.Ioi 0) := by
    rw [← besselMeasure1D_restrict_Ioi, besselMeasure1D_def, restrict_withDensity measurableSet_Ioi]
    exact withDensity_absolutelyContinuous _ _
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff, map_coe_besselMeasure1DSub]
  exact ((hP.filter_mono (volume_absolutelyContinuous_dunklMeasure ν).ae_le).filter_mono
    (ae_mono Measure.restrict_le_self)).filter_mono hac.ae_le

private lemma dunkl_ae_of_besselMeasure1DSub {ν α : ℝ} {Q : PosHalfLine → Prop}
    (hQ : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), Q x) :
    ∀ᵐ x ∂(dunklMeasure ν), ∀ hx : |x| ∈ Set.Ioi (0 : ℝ), Q ⟨|x|, hx⟩ := by
  have hme := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  have hU_vol : volume (Subtype.val '' T) = 0 := by
    have hac : volume.restrict (Set.Ioi 0) ≪ besselMeasure1D α := by
      rw [← show (dunklMeasure (α / 2)).restrict (Set.Ioi 0) = besselMeasure1D α by
        rw [dunklMeasure_restrict_Ioi_eq_besselMeasure1D, show 2 * (α / 2) = α by ring]]
      exact (volume_absolutelyContinuous_dunklMeasure (α / 2)).restrict _
    have h0 := hac (by rwa [← besselMeasure1DSub_apply α hTm])
    rwa [Measure.restrict_apply (hme.measurableSet_image.mpr hTm),
      inter_eq_left.mpr (by rintro _ ⟨y, _, rfl⟩; exact y.prop)] at h0
  have hU_neg : volume (Neg.neg ⁻¹' (Subtype.val '' T)) = 0 := by
    rw [← Measure.map_apply measurable_neg (hme.measurableSet_image.mpr hTm),
      (Measure.measurePreserving_neg volume).map_eq, hU_vol]
  filter_upwards [compl_mem_ae_iff.mpr (dunklMeasure_absolutelyContinuous ν (measure_union_null
    (by simp : volume ({0} : Set ℝ) = 0) (measure_union_null hU_vol hU_neg)))] with x hx hxabs
  rcases lt_or_gt_of_ne (fun h ↦ hx (Or.inl h)) with h | h
  · exact by_contra fun hq ↦ hx (Or.inr (Or.inr ⟨⟨|x|, hxabs⟩, hST hq, abs_of_neg h⟩))
  · exact by_contra fun hq ↦ hx (Or.inr (Or.inl ⟨⟨|x|, hxabs⟩, hST hq, abs_of_pos h⟩))

private lemma dunklParityEquiv_symm_ae {ν : ℝ} (hν : -1 / 2 < ν)
    (g₁ : Lp ℂ 2 (besselMeasure1DSub (2 * ν))) (g₂ : Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2))) :
    ∀ᵐ x ∂(dunklMeasure ν), ∀ hx : |x| ∈ Set.Ioi (0 : ℝ),
      ((dunklParityEquiv ν hν).symm (WithLp.toLp 2 (g₁, g₂))) x =
        ((Real.sqrt 2 : ℂ)⁻¹) * (g₁ ⟨|x|, hx⟩ + (x : ℂ) * g₂ ⟨|x|, hx⟩) := by
  set u := (dunklParityEquiv ν hν).symm (WithLp.toLp 2 (g₁, g₂))
  have hp := (dunklParityEquiv ν hν).apply_symm_apply (WithLp.toLp 2 (g₁, g₂))
  have h1 : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub (2 * ν)),
      g₁ x = (Real.sqrt 2 : ℂ) * evenProj (⇑u) x.val := by
    filter_upwards [((WithLp.toLp_fst (p := 2) (g₁, g₂)).symm.trans
      (congrArg WithLp.fst hp).symm) ▸ (dunklParityEquiv_fst_ae ν hν u).symm,
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) (dunklEvenProj_ae ν u)] with x a b; rw [← a, b]
  have h2 : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub (2 * ν + 2)),
      g₂ x = ((Real.sqrt 2 : ℂ) / (x.val : ℂ)) * oddProj (⇑u) x.val := by
    filter_upwards [((WithLp.toLp_snd (p := 2) (g₁, g₂)).symm.trans
      (congrArg WithLp.snd hp).symm) ▸ (dunklParityEquiv_snd_ae ν hν u).symm,
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) (dunklOddProj_ae ν u)] with x a b
    rw [← a, b]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  filter_upwards [dunkl_ae_of_besselMeasure1DSub (ν := ν) h1,
    dunkl_ae_of_besselMeasure1DSub (ν := ν) h2,
    compl_mem_ae_iff.mpr (dunklMeasure_singleton_zero ν)] with x hx1 hx2 hx0 hxabs
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  rw [← congrFun (evenProj_add_oddProj (⇑u)) x, Pi.add_apply, hx1 hxabs, hx2 hxabs]
  rcases lt_or_gt_of_ne hx0 with h | h
  · rw [abs_of_neg h, (isEvenFun_def _).mp (isEvenFun_evenProj (⇑u)) x, Complex.ofReal_neg,
      (isOddFun_def _).mp (isOddFun_oddProj (⇑u)) x]; field_simp [hs2, hxC]
  · rw [abs_of_pos h]; field_simp [hs2, hxC]

private lemma integrable_besselMeasure1DSub_of_dunkl {ν : ℝ} {g : ℝ → ℂ}
    (hg : Integrable g (dunklMeasure ν)) :
    Integrable (fun x : PosHalfLine ↦ g x.val) (besselMeasure1DSub (2 * ν)) := by
  have hIoi : Integrable g (besselMeasure1D (2 * ν)) :=
    dunklMeasure_restrict_Ioi_eq_besselMeasure1D ν ▸ hg.integrableOn
  rw [← map_coe_besselMeasure1DSub (2 * ν)] at hIoi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff.mp hIoi

private lemma integrable_besselMeasure1DSub_odd_of_boundedSupport {ν : ℝ} (hν : -1 / 2 < ν)
    {f : ℝ → ℂ} {R : ℝ} (hsupp : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → f x = 0)
    {s : Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2))}
    (hs_ae : (s : PosHalfLine → ℂ) =ᵐ[besselMeasure1DSub (2 * ν + 2)]
      fun x ↦ ((Real.sqrt 2 : ℂ) / (x.val : ℂ)) * f x.val) :
    Integrable (s : PosHalfLine → ℂ) (besselMeasure1DSub (2 * ν + 2)) := by
  let K : Set PosHalfLine := Subtype.val ⁻¹' Set.Iic (max R 0)
  have hKm : MeasurableSet K := measurableSet_Iic.preimage continuous_subtype_val.measurable
  have hfin : besselMeasure1DSub (2 * ν + 2) K < ⊤ := by
    rw [besselMeasure1DSub_apply _ hKm]
    calc besselMeasure1D (2 * ν + 2) (Subtype.val '' K)
        ≤ besselMeasure1D (2 * ν + 2) (Set.Ioo 0 (max R 0 + 1)) :=
          measure_mono fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x.prop, lt_of_le_of_lt hx (by linarith)⟩
      _ < ⊤ := by
          rw [besselMeasure1D_Ioo (by linarith) le_rfl (by positivity)]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((besselMeasure1DSub (2 * ν + 2)).restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  refine ((integrable_indicator_iff hKm).mpr
      (((Lp.memLp s).restrict K).integrable one_le_two)).congr ?_
  filter_upwards [hs_ae, besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) hsupp] with x hxs hxf
  by_cases hx : x ∈ K
  · simp only [Set.indicator_of_mem hx]
  · have hR : R < |x.val| := lt_of_le_of_lt (le_max_left R 0)
      (lt_of_lt_of_le (not_le.mp hx) (le_abs_self x.val))
    rw [Set.indicator_of_notMem hx, hxs, hxf hR, mul_zero]

private lemma hankelIntegral1D_congr_besselSub {ν α : ℝ} (u : PosHalfLine → ℂ) (g : ℝ → ℂ)
    (h : u =ᵐ[besselMeasure1DSub α] fun x : PosHalfLine ↦ g x.val) (ξ : ℝ) :
    MeasureTheory.hankelIntegral1D α (fun x ↦ if hx : 0 < x then u ⟨x, hx⟩ else 0) ξ =
      MeasureTheory.hankelIntegral1D α g ξ := by
  rw [MeasureTheory.hankelIntegral1D_def, MeasureTheory.hankelIntegral1D_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae ((dunkl_ae_of_besselMeasure1DSub (ν := ν) h).filter_mono
      (volume_absolutelyContinuous_dunklMeasure ν).ae_le)] with x hx hq
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hqp := hq (by simpa [abs_of_pos hx0] using hx)
  simp only [abs_of_pos hx0] at hqp; rw [dite_eq_left hx0, hqp]

private lemma hankelIntegral1D_const_mul (α : ℝ) (c : ℂ) (g : ℝ → ℂ) (ξ : ℝ) :
    MeasureTheory.hankelIntegral1D α (fun x ↦ c * g x) ξ =
      c * MeasureTheory.hankelIntegral1D α g ξ := by
  simp only [MeasureTheory.hankelIntegral1D_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Integral representation of `dunklTransform` for boundedly supported `L^1 ∩ L^2` functions
valid for **all** `-1 / 2 < ν`. -/
theorem dunklTransform_eq_dunklIntegral_of_boundedSupport {ν : ℝ} (hν : -1 / 2 < ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) (hf1 : Integrable (f : ℝ → ℂ) (dunklMeasure ν)) {R : ℝ}
    (hsupp : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → f x = 0) :
    ⇑(dunklTransform ν hν f) =ᵐ[dunklMeasure ν] fun k ↦ dunklIntegral ν (f : ℝ → ℂ) k := by
  set p := dunklParityEquiv ν hν f; have h2ν : -1 < 2 * ν := by linarith
  have h2ν2 : -1 < 2 * ν + 2 := by linarith
  have hfn := (measurePreserving_neg_dunklMeasure ν).integrable_comp_of_integrable hf1
  have hev_int : Integrable (evenProj (f : ℝ → ℂ)) (dunklMeasure ν) :=
    ((hf1.add hfn).smul (1 / 2 : ℝ)).congr (ae_of_all _ fun x ↦ by simp [evenProj_apply])
  have hodd_int : Integrable (oddProj (f : ℝ → ℂ)) (dunklMeasure ν) :=
    ((hf1.sub hfn).smul (1 / 2 : ℝ)).congr (ae_of_all _ fun x ↦ by simp [oddProj_apply])
  have hsupp_n : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → f (-x) = 0 :=
    ((measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae hsupp).mono
      fun x hx hR ↦ hx (by simpa [abs_neg] using hR)
  have hev_supp : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → evenProj (f : ℝ → ℂ) x = 0 := by
    filter_upwards [hsupp, hsupp_n] with x h1 h2 hR; simp [evenProj_apply, h1 hR, h2 hR]
  have hodd_supp : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → oddProj (f : ℝ → ℂ) x = 0 := by
    filter_upwards [hsupp, hsupp_n] with x h1 h2 hR; simp [oddProj_apply, h1 hR, h2 hR]
  have hfst_ae : (p.fst : PosHalfLine → ℂ) =ᵐ[besselMeasure1DSub (2 * ν)]
      fun x ↦ (Real.sqrt 2 : ℂ) * evenProj (f : ℝ → ℂ) x.val := by
    filter_upwards [dunklParityEquiv_fst_ae ν hν f,
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) (dunklEvenProj_ae ν f)] with x a b; rw [a, b]
  have hsnd_ae : (p.snd : PosHalfLine → ℂ) =ᵐ[besselMeasure1DSub (2 * ν + 2)]
      fun x ↦ ((Real.sqrt 2 : ℂ) / (x.val : ℂ)) * oddProj (f : ℝ → ℂ) x.val := by
    filter_upwards [dunklParityEquiv_snd_ae ν hν f,
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) (dunklOddProj_ae ν f)] with x a b; rw [a, b]
  have hH0 := MeasureTheory.hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport h2ν p.fst
    (((integrable_besselMeasure1DSub_of_dunkl hev_int).const_mul _).congr hfst_ae.symm)
    (by filter_upwards [hfst_ae, besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) hev_supp]
          with x h1 h2 hR; rw [h1, h2 (by simpa [abs_of_pos (Set.mem_Ioi.mp x.prop)] using hR),
          mul_zero])
  have hH1 := MeasureTheory.hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport h2ν2 p.snd
    (integrable_besselMeasure1DSub_odd_of_boundedSupport hν hodd_supp hsnd_ae)
    (by filter_upwards [hsnd_ae, besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) hodd_supp]
          with x h1 h2 hR; rw [h1, h2 (by simpa [abs_of_pos (Set.mem_Ioi.mp x.prop)] using hR),
          mul_zero])
  let t1 := MeasureTheory.hankelTransform1D (2 * ν + 2) h2ν2 p.snd
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  filter_upwards [dunklParityEquiv_symm_ae hν (MeasureTheory.hankelTransform1D (2 * ν) h2ν p.fst)
      (-(Complex.I • t1)), dunkl_ae_of_besselMeasure1DSub (ν := ν) hH0,
    dunkl_ae_of_besselMeasure1DSub (ν := ν) (Lp.coeFn_neg (Complex.I • t1)),
    dunkl_ae_of_besselMeasure1DSub (ν := ν) (Lp.coeFn_smul Complex.I t1),
    dunkl_ae_of_besselMeasure1DSub (ν := ν) hH1,
    compl_mem_ae_iff.mpr (dunklMeasure_singleton_zero ν)] with k hsym hk0 hkneg hksm hk1 hk_ne
  have hkp : |k| ∈ Set.Ioi (0 : ℝ) := abs_pos.mpr hk_ne
  rw [dunklTransform_apply, hsym hkp, hk0 hkp, hkneg hkp, Pi.neg_apply, hksm hkp, Pi.smul_apply,
    smul_eq_mul, hk1 hkp, hankelIntegral1D_congr_besselSub (ν := ν) (p.fst : PosHalfLine → ℂ)
      (fun x ↦ (Real.sqrt 2 : ℂ) * evenProj (f : ℝ → ℂ) x) hfst_ae,
    hankelIntegral1D_congr_besselSub (ν := ν) (p.snd : PosHalfLine → ℂ)
      (fun x ↦ ((Real.sqrt 2 : ℂ) / (x : ℂ)) * oddProj (f : ℝ → ℂ) x) hsnd_ae,
    hankelIntegral1D_const_mul, show (fun x : ℝ ↦ ((Real.sqrt 2 : ℂ) / (x : ℂ)) *
      oddProj (f : ℝ → ℂ) x) = fun x : ℝ ↦ (Real.sqrt 2 : ℂ) * (oddProj (f : ℝ → ℂ) x / (x : ℂ))
      from funext fun _ ↦ by ring, hankelIntegral1D_const_mul,
    ← dunklIntegral_of_isEvenFun_of_boundedSupport hν (isEvenFun_evenProj _) hev_int hev_supp k,
    show (k : ℂ) * -(Complex.I * ((Real.sqrt 2 : ℂ) * MeasureTheory.hankelIntegral1D (2 * ν + 2)
      (fun x ↦ oddProj (f : ℝ → ℂ) x / (x : ℂ)) |k|)) =
      (Real.sqrt 2 : ℂ) * dunklIntegral ν (oddProj (f : ℝ → ℂ)) k by
      rw [dunklIntegral_of_isOddFun_of_boundedSupport hν (isOddFun_oddProj _) hodd_int hodd_supp k]
      ring, ← mul_add, ← mul_assoc, inv_mul_cancel₀ hs2, one_mul, ← dunklIntegral_add
      (integrable_mul_dunklKernel_of_boundedSupport hν hev_int hev_supp k)
      (integrable_mul_dunklKernel_of_boundedSupport hν hodd_int hodd_supp k), evenProj_add_oddProj]

/-- Integral representation of `dunklTransform` for any `f ∈ L^2(dunklMeasure ν)` (`-1 / 2 < ν`)
whenever `x ↦ f x * E_ν(-i k x)` is `dunklMeasure ν`-integrable for a.e. `k`. -/
theorem dunklTransform_eq_dunklIntegral_of_dominated {ν : ℝ} (hν : -1 / 2 < ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) (hf_dom : ∀ᵐ k : ℝ ∂(dunklMeasure ν),
      Integrable (fun x ↦ f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))))
        (dunklMeasure ν)) :
    ⇑(dunklTransform ν hν f) =ᵐ[dunklMeasure ν] fun k ↦ dunklIntegral ν (f : ℝ → ℂ) k := by
  let s : ℕ → Set ℝ := fun n ↦ Set.Icc (-(n : ℝ)) n
  have hs_mem (n : ℕ) : MemLp ((s n).indicator (f : ℝ → ℂ)) 2 (dunklMeasure ν) :=
    (Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet
  let fn : ℕ → Lp ℂ 2 (dunklMeasure ν) := fun n ↦ (hs_mem n).toLp ((s n).indicator (f : ℝ → ℂ))
  have hfn_int (n : ℕ) : Integrable (fn n : ℝ → ℂ) (dunklMeasure ν) := by
    have := isLocallyFiniteMeasure_dunklMeasure hν
    have : IsFiniteMeasure ((dunklMeasure ν).restrict (s n)) :=
      ⟨by simpa using isCompact_Icc.measure_lt_top⟩
    exact ((integrable_indicator_iff measurableSet_Icc).mpr
      (((Lp.memLp f).restrict (s n)).integrable one_le_two)).congr (hs_mem n).coeFn_toLp.symm
  have hfn_supp (n : ℕ) : ∀ᵐ x ∂(dunklMeasure ν), (n : ℝ) < |x| → fn n x = 0 := by
    filter_upwards [(hs_mem n).coeFn_toLp] with x hx hn
    rw [hx, Set.indicator_of_notMem (fun h ↦ not_le.mpr hn (abs_le.mpr h))]
  have hfn_eq (n : ℕ) : ⇑(dunklTransform ν hν (fn n)) =ᵐ[dunklMeasure ν]
      fun k ↦ dunklIntegral ν ((s n).indicator (f : ℝ → ℂ)) k :=
    (dunklTransform_eq_dunklIntegral_of_boundedSupport hν (fn n) (hfn_int n) (hfn_supp n)).mono
      fun k hk ↦ hk.trans (dunklIntegral_congr_ae ν (hs_mem n).coeFn_toLp k)
  have hnorm_sq : Tendsto (fun n ↦ ‖fn n - f‖ ^ 2) atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖fn n - f‖ ^ 2 =
        ∫ x, ‖(s n).indicator (f : ℝ → ℂ) x - f x‖ ^ 2 ∂(dunklMeasure ν) := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ((Lp.coeFn_sub (fn n) f).mp ((hs_mem n).coeFn_toLp.mono
        fun x h2 h1 ↦ by
          dsimp only; rw [inner_self_eq_norm_sq_to_K, h1, Pi.sub_apply, h2]; norm_cast))
    simp_rw [heq]; rw [← show ∫ _ : ℝ, (0 : ℝ) ∂(dunklMeasure ν) = 0 from integral_zero _ _]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
      (fun n ↦ ((hs_mem n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable f)).norm.pow 2)
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
      (fun n ↦ ae_of_all _ fun x ↦ by by_cases hx : x ∈ s n <;> simp [hx])
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' (eventually_ge_atTop ⌈|x|⌉₊ |>.mono
        fun n hn ↦ by
          simp [show x ∈ s n from abs_le.mp ((Nat.le_ceil |x|).trans (by exact_mod_cast hn))]))
  have hfn_tendsto : Tendsto fn atTop (𝓝 f) := tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((dunklTransform ν hν).continuous.continuousAt.tendsto.comp hfn_tendsto)).exists_seq_tendsto_ae
  have hker (k : ℝ) := (differentiable_dunklKernel hν).continuous.comp
    (by fun_prop : Continuous fun x : ℝ ↦ -(Complex.I * (k : ℂ) * (x : ℂ)))
  filter_upwards [hf_dom, hφ_ae, ae_all_iff.mpr fun m ↦ hfn_eq (φ m)] with k hk_dom hk_lim hk_eq
  refine tendsto_nhds_unique hk_lim ((tendsto_const_nhds.mul
    (tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖f x * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))‖)
      (fun m ↦ (hs_mem (φ m)).aestronglyMeasurable.mul (hker k).aestronglyMeasurable) hk_dom.norm
      (fun m ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ s (φ m)
        · simp only [Pi.mul_apply, Function.comp_apply, Set.indicator_of_mem hx, le_refl]
        · simp only [Pi.mul_apply, Function.comp_apply, Set.indicator_of_notMem hx, zero_mul,
            norm_zero]
          positivity)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' (eventually_ge_atTop ⌈|x|⌉₊ |>.mono
        fun m hm ↦ by
          simp [show x ∈ s (φ m) from
            abs_le.mp ((Nat.le_ceil |x|).trans
              (Nat.cast_le.mpr (hm.trans (hφ_mono.id_le m))))])))).congr
    fun m ↦ (hk_eq m).symm)

/-- Integral representation of `dunklTransform` for **all** `f ∈ L^1 ∩ L^2` when `0 ≤ ν`. -/
theorem dunklTransform_eq_dunklIntegral_of_nonneg {ν : ℝ} (hν : 0 ≤ ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) (hf1 : Integrable (f : ℝ → ℂ) (dunklMeasure ν)) :
    ⇑(dunklTransform ν (by linarith) f) =ᵐ[dunklMeasure ν]
      fun k ↦ dunklIntegral ν (f : ℝ → ℂ) k :=
  dunklTransform_eq_dunklIntegral_of_dominated (by linarith) f
    (ae_of_all _ fun k ↦ integrable_mul_dunklKernel_of_nonneg hν hf1 k)

private lemma dunklTransform_symm_eq_dunklInvIntegral_of {ν : ℝ} (hν : -1 / 2 < ν)
    (f : Lp ℂ 2 (dunklMeasure ν))
    (h : ⇑(dunklTransform ν hν (dunklReflection ν f)) =ᵐ[dunklMeasure ν]
      fun k ↦ dunklIntegral ν (dunklReflection ν f : ℝ → ℂ) k) :
    ⇑((dunklTransform ν hν).symm f) =ᵐ[dunklMeasure ν]
      fun x ↦ dunklInvIntegral ν (f : ℝ → ℂ) x := by
  rw [dunklTransform_symm_eq_comp_reflection]
  filter_upwards [h] with x hx
  rw [hx, dunklInvIntegral_eq_dunklIntegral_reflectionOp, reflectionOp_def]
  exact dunklIntegral_congr_ae ν (dunklReflection_ae ν f) x

/-- Inverse integral representation of `(dunklTransform ν hν).symm` for boundedly supported
`L^1 ∩ L^2` functions (`-1 / 2 < ν`). -/
theorem dunklTransform_symm_eq_dunklInvIntegral_of_boundedSupport {ν : ℝ} (hν : -1 / 2 < ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) (hf1 : Integrable (f : ℝ → ℂ) (dunklMeasure ν)) {R : ℝ}
    (hsupp : ∀ᵐ x ∂(dunklMeasure ν), R < |x| → f x = 0) :
    ⇑((dunklTransform ν hν).symm f) =ᵐ[dunklMeasure ν]
      fun x ↦ dunklInvIntegral ν (f : ℝ → ℂ) x :=
  dunklTransform_symm_eq_dunklInvIntegral_of hν f
    (dunklTransform_eq_dunklIntegral_of_boundedSupport hν (dunklReflection ν f)
      (((measurePreserving_neg_dunklMeasure ν).integrable_comp_of_integrable hf1).congr
        (dunklReflection_ae ν f).symm)
      (by filter_upwards [dunklReflection_ae ν f,
            (measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae hsupp] with x hr hx hR
          rw [hr]; exact hx (by simpa [abs_neg] using hR)))

/-- Inverse integral representation of `(dunklTransform ν hν).symm` for `f ∈ L^1 ∩ L^2`
(`0 ≤ ν`). -/
theorem dunklTransform_symm_eq_dunklInvIntegral_of_nonneg {ν : ℝ} (hν : 0 ≤ ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) (hf1 : Integrable (f : ℝ → ℂ) (dunklMeasure ν)) :
    ⇑((dunklTransform ν (by linarith)).symm f) =ᵐ[dunklMeasure ν]
      fun x ↦ dunklInvIntegral ν (f : ℝ → ℂ) x :=
  dunklTransform_symm_eq_dunklInvIntegral_of (by linarith) f
    (dunklTransform_eq_dunklIntegral_of_nonneg hν (dunklReflection ν f)
      (((measurePreserving_neg_dunklMeasure ν).integrable_comp_of_integrable hf1).congr
        (dunklReflection_ae ν f).symm))

/-- Inversion theorem for `dunklIntegral` and `dunklInvIntegral` on `L^1 ∩ L^2` (`0 ≤ ν`). -/
theorem dunklInvIntegral_dunklIntegral_ae_of_nonneg {ν : ℝ} (hν : 0 ≤ ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) (hf1 : Integrable (f : ℝ → ℂ) (dunklMeasure ν))
    (hDf1 : Integrable (fun k ↦ dunklIntegral ν (f : ℝ → ℂ) k) (dunklMeasure ν)) :
    (fun x ↦ dunklInvIntegral ν (dunklIntegral ν (f : ℝ → ℂ)) x) =ᵐ[dunklMeasure ν] f := by
  have hDf := dunklTransform_eq_dunklIntegral_of_nonneg hν f hf1
  have hinv := dunklTransform_symm_eq_dunklInvIntegral_of_nonneg hν
    (dunklTransform ν (by linarith) f) (hDf1.congr hDf.symm)
  rw [(dunklTransform ν (by linarith)).symm_apply_apply] at hinv
  exact hinv.mono fun x hx ↦ (dunklInvIntegral_congr_ae ν hDf.symm x).trans hx.symm

private def conjLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f
private lemma conjLp_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ⇑(conjLp f) =ᵐ[μ] fun x ↦ starRingEnd ℂ (f x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp f

private lemma hankelTransform1D_conjLp {α : ℝ} (hα : -1 < α) (u : Lp ℂ 2 (besselMeasure1DSub α)) :
    MeasureTheory.hankelTransform1D α hα (conjLp u) =
      conjLp (MeasureTheory.hankelTransform1D α hα u) := by
  let b := MeasureTheory.laguerreBesselBasis α hα
  have hb_conj (v : Lp ℂ 2 (besselMeasure1DSub α)) (n : ℕ) :
      ⟪b n, conjLp v⟫_ℂ = starRingEnd ℂ ⟪b n, v⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
    filter_upwards [conjLp_ae v, MeasureTheory.coeFn_laguerreBesselBasis hα n] with x hv hb
    have hb' : (b n : PosHalfLine → ℂ) x =
        ((MeasureTheory.laguerreBesselFun α n x.val : ℝ) : ℂ) := hb
    simp only [hv, hb', RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  apply b.repr.injective; ext n
  rw [b.repr_apply_apply, b.repr_apply_apply,
    ← MeasureTheory.inner_hankelTransform1D hα (b n) (conjLp u),
    MeasureTheory.hankelTransform1D_laguerreBesselBasis, inner_smul_left, hb_conj u,
    hb_conj (MeasureTheory.hankelTransform1D α hα u),
    ← show starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n by simp, ← map_mul, ← inner_smul_left,
    ← MeasureTheory.hankelTransform1D_laguerreBesselBasis hα n,
    MeasureTheory.inner_hankelTransform1D]

private lemma dunklTransform_conjLp {ν : ℝ} (hν : -1 / 2 < ν) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklTransform ν hν (conjLp f) = conjLp ((dunklTransform ν hν).symm f) := by
  have hfst (g : Lp ℂ 2 (dunklMeasure ν)) :
      (dunklParityEquiv ν hν (conjLp g)).fst = conjLp (dunklParityEquiv ν hν g).fst := by
    have hm := (measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae (conjLp_ae g)
    ext; filter_upwards [dunklParityEquiv_fst_ae ν hν (conjLp g),
      conjLp_ae (dunklParityEquiv ν hν g).fst, dunklParityEquiv_fst_ae ν hν g,
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) (dunklEvenProj_ae ν (conjLp g)),
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) (dunklEvenProj_ae ν g),
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) (conjLp_ae g),
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) hm] with x h1 hc h2 he1 he2 hcf hcfn
    rw [h1, hc, h2, he1, he2, evenProj_apply, evenProj_apply, hcf, hcfn]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  have hsnd (g : Lp ℂ 2 (dunklMeasure ν)) :
      (dunklParityEquiv ν hν (conjLp g)).snd = conjLp (dunklParityEquiv ν hν g).snd := by
    have hm := (measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae (conjLp_ae g)
    ext; filter_upwards [dunklParityEquiv_snd_ae ν hν (conjLp g),
      conjLp_ae (dunklParityEquiv ν hν g).snd, dunklParityEquiv_snd_ae ν hν g,
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) (dunklOddProj_ae ν (conjLp g)),
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) (dunklOddProj_ae ν g),
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) (conjLp_ae g),
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) hm] with x h1 hc h2 ho1 ho2 hcf hcfn
    rw [h1, hc, h2, ho1, ho2, oddProj_apply, oddProj_apply, hcf, hcfn]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  have hneg (w : Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2))) :
      -(Complex.I • conjLp w) = conjLp (Complex.I • w) := by
    ext; filter_upwards [Lp.coeFn_neg (Complex.I • conjLp w), Lp.coeFn_smul Complex.I (conjLp w),
      conjLp_ae w, conjLp_ae (Complex.I • w), Lp.coeFn_smul Complex.I w] with ξ h1 h2 h3 h4 h5
    simp only [h1, Pi.neg_apply, h2, Pi.smul_apply, h3, h4, h5, smul_eq_mul, map_mul,
      Complex.conj_I]; ring
  apply (dunklParityEquiv ν hν).injective
  have h1 : (dunklParityEquiv ν hν (dunklTransform ν hν (conjLp f))).fst =
      (dunklParityEquiv ν hν (conjLp ((dunklTransform ν hν).symm f))).fst := by
    simp only [dunklTransform_apply, dunklTransform_symm_apply, hfst,
      (dunklParityEquiv ν hν).apply_symm_apply, WithLp.toLp_fst,
      hankelTransform1D_conjLp (α := 2 * ν) (by linarith)]
  have h2 : (dunklParityEquiv ν hν (dunklTransform ν hν (conjLp f))).snd =
      (dunklParityEquiv ν hν (conjLp ((dunklTransform ν hν).symm f))).snd := by
    simp only [dunklTransform_apply, dunklTransform_symm_apply, hsnd,
      (dunklParityEquiv ν hν).apply_symm_apply, WithLp.toLp_snd,
      hankelTransform1D_conjLp (α := 2 * ν + 2) (by linarith), hneg]
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2

/-- Parseval/Plancherel pairing with conjugation (`\eqref{Ortho}`):
`∫ (D f) * conj(g) = ∫ f * conj(D⁻¹ g)`. -/
theorem integral_dunklTransform_mul_conj_eq {ν : ℝ} (hν : -1 / 2 < ν)
    (f g : Lp ℂ 2 (dunklMeasure ν)) :
    ∫ x, dunklTransform ν hν f x * starRingEnd ℂ (g x) ∂(dunklMeasure ν) =
      ∫ x, f x * starRingEnd ℂ ((dunklTransform ν hν).symm g x) ∂(dunklMeasure ν) := by
  have h' : ⟪g, dunklTransform ν hν f⟫_ℂ = ⟪(dunklTransform ν hν).symm g, f⟫_ℂ := by
    rw [← inner_conj_symm g, inner_dunklTransform, inner_conj_symm]
  simp only [L2.inner_def, RCLike.inner_apply] at h'; exact h'
/-- Parseval/Plancherel pairing with conjugation (`\eqref{Ortho}`):
`∫ (D f) * conj(D g) = ∫ f * conj(g)`. -/
theorem integral_dunklTransform_mul_conj_symm_eq {ν : ℝ} (hν : -1 / 2 < ν)
    (f g : Lp ℂ 2 (dunklMeasure ν)) :
    ∫ x, dunklTransform ν hν f x * starRingEnd ℂ (dunklTransform ν hν g x) ∂(dunklMeasure ν) =
      ∫ x, f x * starRingEnd ℂ (g x) ∂(dunklMeasure ν) := by
  have h := integral_dunklTransform_mul_conj_eq hν f (dunklTransform ν hν g)
  rwa [(dunklTransform ν hν).symm_apply_apply] at h
/-- Parseval/Plancherel bilinear pairing (`\eqref{DE}`): `∫ (D f) * g = ∫ f * (D g)`. -/
theorem integral_dunklTransform_mul_eq {ν : ℝ} (hν : -1 / 2 < ν) (f g : Lp ℂ 2 (dunklMeasure ν)) :
    ∫ x, dunklTransform ν hν f x * g x ∂(dunklMeasure ν) =
      ∫ x, f x * dunklTransform ν hν g x ∂(dunklMeasure ν) := by
  have h := integral_dunklTransform_mul_conj_eq hν f (conjLp g)
  have hconj : (dunklTransform ν hν).symm (conjLp g) = conjLp (dunklTransform ν hν g) :=
    (dunklTransform ν hν).injective (by
      rw [(dunklTransform ν hν).apply_symm_apply, dunklTransform_conjLp,
        (dunklTransform ν hν).symm_apply_apply])
  have hL : (fun x ↦ dunklTransform ν hν f x * starRingEnd ℂ (conjLp g x)) =ᵐ[dunklMeasure ν]
      fun x ↦ dunklTransform ν hν f x * g x :=
    (conjLp_ae g).mono fun x hx ↦ by dsimp only; rw [hx, Complex.conj_conj]
  have hR : (fun x ↦ f x * starRingEnd ℂ ((dunklTransform ν hν).symm (conjLp g) x)) =ᵐ[
      dunklMeasure ν] fun x ↦ f x * dunklTransform ν hν g x :=
    (conjLp_ae (dunklTransform ν hν g)).mono fun x hx ↦ by
      dsimp only; rw [hconj, hx, Complex.conj_conj]
  rwa [integral_congr_ae hL, integral_congr_ae hR] at h

/-! ### 4. Complex Gaussian Dunkl Transforms (`\eqref{DGauss}`, `\eqref{DinvGauss}`) -/

private lemma integrable_rpow_mul_exp_neg_mul_sq_dunkl {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ |x| ^ (2 * ν) * Real.exp (-a * x ^ 2)) volume := by
  simpa only [sq_abs] using TauCeti.MeasureTheory.integrable_comp_abs
    (integrableOn_rpow_mul_exp_neg_mul_sq ha (by linarith : -1 < 2 * ν))

private lemma integrable_dunkl_kernel_bound (m : ℕ) {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a)
    (k : ℝ) : Integrable (fun x : ℝ ↦
      |x| ^ m * Real.exp (-a * x ^ 2) * (1 + |k| * |x| / (2 * ν + 1))) (dunklMeasure ν) := by
  rw [integrable_dunklMeasure_iff]
  have h1 := integrable_rpow_mul_exp_neg_mul_sq_dunkl
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 / 2 < ν + (m : ℝ) / 2) ha
  have h2 := (integrable_rpow_mul_exp_neg_mul_sq_dunkl
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 / 2 < ν + ((m : ℝ) + 1) / 2) ha).const_mul
      (|k| / (2 * ν + 1))
  refine (h1.add h2).congr (ae_of_all _ fun x ↦ ?_)
  have hr (c : ℕ) : |x| ^ (2 * ν + (c : ℝ)) = |x| ^ (2 * ν) * |x| ^ c := by
    rcases eq_or_ne x 0 with rfl | hx
    · cases c with
      | zero => simp
      | succ n => push_cast; simp [Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n] :
          2 * ν + ((n : ℝ) + 1) ≠ 0)]
    · rw [Real.rpow_add (abs_pos.mpr hx), Real.rpow_natCast]
  dsimp only [Pi.add_apply]; rw [smul_eq_mul, show 2 * (ν + (m : ℝ) / 2) = 2 * ν + (m : ℝ) by ring,
    show 2 * (ν + ((m : ℝ) + 1) / 2) = 2 * ν + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
    hr m, hr (m + 1), pow_succ |x| m]; field_simp [show 2 * ν + 1 ≠ 0 by linarith]

/-- `x ↦ exp (-α x^2 / 2)` is `dunklMeasure ν`-integrable for `-1 / 2 < ν` and `0 < α.re`. -/
theorem integrable_cexp_neg_half_mul_sq {ν : ℝ} (hν : -1 / 2 < ν) {α : ℂ} (hα : 0 < α.re) :
    Integrable (fun x : ℝ ↦ Complex.exp (-α * (x : ℂ) ^ 2 / 2)) (dunklMeasure ν) := by
  rw [integrable_dunklMeasure_iff]
  refine (integrable_rpow_mul_exp_neg_mul_sq_dunkl hν (half_pos hα)).mono'
    ((continuous_abs.measurable.pow_const (2 * ν)).smul (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-α * (x : ℂ) ^ 2 / 2)).measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      have hre : (-α * (x : ℂ) ^ 2 / 2).re = -(α.re / 2) * x ^ 2 := by
        simp [← Complex.ofReal_pow]; ring
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
        Complex.norm_exp, hre])

/-- `x ↦ exp (-α x^2 / 2)` belongs to `L^2(dunklMeasure ν)` for `-1 / 2 < ν` and `0 < α.re`. -/
theorem memLp_cexp_neg_half_mul_sq {ν : ℝ} (hν : -1 / 2 < ν) {α : ℂ} (hα : 0 < α.re) :
    MemLp (fun x : ℝ ↦ Complex.exp (-α * (x : ℂ) ^ 2 / 2)) 2 (dunklMeasure ν) := by
  rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop)),
    integrable_dunklMeasure_iff]
  refine (integrable_rpow_mul_exp_neg_mul_sq_dunkl hν hα).congr (ae_of_all _ fun x ↦ ?_)
  have hre : (-α * (x : ℂ) ^ 2 / 2).re = -(α.re / 2) * x ^ 2 := by simp [← Complex.ofReal_pow]; ring
  dsimp only; rw [smul_eq_mul, Complex.norm_exp, hre, sq (Real.exp _), ← Real.exp_add]
  congr 2; ring

private lemma inv_re_pos {β : ℂ} (hβ : 0 < β.re) : 0 < β⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hβ (Complex.normSq_pos.mpr (fun h ↦ by simp [h] at hβ))

/-- `k ↦ exp (-k^2 / (2 β))` is `dunklMeasure ν`-integrable for `-1 / 2 < ν` and `0 < β.re`. -/
theorem integrable_cexp_neg_half_div_sq {ν : ℝ} (hν : -1 / 2 < ν) {β : ℂ} (hβ : 0 < β.re) :
    Integrable (fun k : ℝ ↦ Complex.exp (-((k : ℂ) ^ 2) / (2 * β))) (dunklMeasure ν) := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  simpa only [show ∀ k : ℝ, -((k : ℂ) ^ 2) / (2 * β) = -β⁻¹ * (k : ℂ) ^ 2 / 2 by
    intro k; field_simp [hβ0]] using integrable_cexp_neg_half_mul_sq hν (inv_re_pos hβ)
/-- `k ↦ exp (-k^2 / (2 β))` belongs to `L^2(dunklMeasure ν)` for `-1 / 2 < ν` and `0 < β.re`. -/
theorem memLp_cexp_neg_half_div_sq {ν : ℝ} (hν : -1 / 2 < ν) {β : ℂ} (hβ : 0 < β.re) :
    MemLp (fun k : ℝ ↦ Complex.exp (-((k : ℂ) ^ 2) / (2 * β))) 2 (dunklMeasure ν) := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  simpa only [show ∀ k : ℝ, -((k : ℂ) ^ 2) / (2 * β) = -β⁻¹ * (k : ℂ) ^ 2 / 2 by
    intro k; field_simp [hβ0]] using memLp_cexp_neg_half_mul_sq hν (inv_re_pos hβ)

private lemma integrable_cexp_mul_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) {α : ℂ} (hα : 0 < α.re)
    (k : ℝ) : Integrable (fun x : ℝ ↦
      Complex.exp (-α * (x : ℂ) ^ 2 / 2) * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ))))
      (dunklMeasure ν) := by
  have hc := (differentiable_dunklKernel hν).continuous.comp
    (by fun_prop : Continuous fun x : ℝ ↦ -(Complex.I * (k : ℂ) * (x : ℂ)))
  have hsm : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (-α * (x : ℂ) ^ 2 / 2) *
      dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))) (dunklMeasure ν) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-α * (x : ℂ) ^ 2 / 2)).mul
      hc).aestronglyMeasurable
  refine (integrable_dunkl_kernel_bound 0 hν (half_pos hα) k).mono' hsm (ae_of_all _ fun x ↦ ?_)
  have hbd := norm_dunklKernel_I_mul_ofReal_le hν (-k * x); rw [abs_mul, abs_neg] at hbd
  have hre : (-α * (x : ℂ) ^ 2 / 2).re = -(α.re / 2) * x ^ 2 := by simp [← Complex.ofReal_pow]; ring
  rw [norm_mul, Complex.norm_exp, hre, neg_I_mul_ofReal, pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le

/-- Complex Gaussian integral Dunkl transform (`\eqref{DGauss}`):
`D[exp(-α x^2 / 2)](k) = α^{-(ν + 1/2)} exp(-k^2 / (2α))` for `-1 / 2 < ν` and `0 < α.re`. -/
theorem dunklIntegral_cexp_neg_half_mul_sq {ν : ℝ} (hν : -1 / 2 < ν) {α : ℂ} (hα : 0 < α.re)
    (k : ℝ) : dunklIntegral ν (fun x : ℝ ↦ Complex.exp (-α * (x : ℂ) ^ 2 / 2)) k =
      α ^ (-(ν + 1 / 2 : ℂ)) * Complex.exp (-((k : ℂ) ^ 2) / (2 * α)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let L : ℂ → ℂ := fun z ↦ dunklIntegral ν (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ) ^ 2 / 2)) k
  let R : ℂ → ℂ := fun z ↦ z ^ (-(ν + 1 / 2 : ℂ)) * Complex.exp (-((k : ℂ) ^ 2) / (2 * z))
  have hreal (a : ℝ) (ha : 0 < a) : L (a : ℂ) = R (a : ℂ) := by
    rw [show L (a : ℂ) = MeasureTheory.hankelIntegral1D (2 * ν)
        (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 / 2)) |k| from
      dunklIntegral_of_isEvenFun_of_integrable hν ((isEvenFun_def _).mpr fun x ↦ by simp) k
        (integrable_cexp_mul_dunklKernel hν (by simpa using ha) k),
      MeasureTheory.hankelIntegral1D_def]
    have hofR : (∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-(a / 2) * x ^ 2) *
        MeasureTheory.hankelKernel1D (2 * ν) (x * |k|) * x ^ (2 * ν) : ℝ) : ℂ)) =
        ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a / 2) * x ^ 2) *
          MeasureTheory.hankelKernel1D (2 * ν) (x * |k|) * x ^ (2 * ν) : ℝ) : ℂ) :=
      integral_ofReal
    rw [show (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 / 2) *
        (MeasureTheory.hankelKernel1D (2 * ν) (x * |k|) : ℂ) * ((x ^ (2 * ν) : ℝ) : ℂ)) =
        fun x : ℝ ↦ ((Real.exp (-(a / 2) * x ^ 2) * MeasureTheory.hankelKernel1D (2 * ν) (x * |k|)
          * x ^ (2 * ν) : ℝ) : ℂ) from funext fun x ↦ by
        rw [show -(a : ℂ) * (x : ℂ) ^ 2 / 2 = ((-(a / 2) * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp]; push_cast; ring,
      hofR, MeasureTheory.integral_exp_neg_mul_sq_mul_hankelKernel1D
        (by linarith) (half_pos ha) (abs_nonneg k),
      show (2 * (a / 2)) ^ (-(2 * ν + 1) / 2) = a ^ (-(ν + 1 / 2)) by congr 1 <;> ring,
      show -|k| ^ 2 / (4 * (a / 2)) = -k ^ 2 / (2 * a) by rw [sq_abs]; ring, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_cpow ha.le]
    dsimp only [R]; push_cast; congr 2
  have hR_diff : DifferentiableOn ℂ R U := fun z hz ↦
    ((differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).mul
      (((differentiableAt_const _).div ((differentiableAt_const 2).mul differentiableAt_id)
        (mul_ne_zero two_ne_zero (fun h ↦ by simp [U, h] at hz))).cexp)).differentiableWithinAt
  have hL_diff : DifferentiableOn ℂ L U := fun α₀ (hα₀ : 0 < α₀.re) ↦ by
    let F : ℂ → ℝ → ℂ := fun z x ↦
      Complex.exp (-z * (x : ℂ) ^ 2 / 2) * dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))
    let F' : ℂ → ℝ → ℂ := fun z x ↦ (-(x : ℂ) ^ 2 / 2) * F z x
    let bound : ℝ → ℝ := fun x ↦
      (x ^ 2 / 2) * Real.exp (-(α₀.re / 4) * x ^ 2) * (1 + |k| * |x| / (2 * ν + 1))
    have hker := (differentiable_dunklKernel hν).continuous.comp
      (by fun_prop : Continuous fun x : ℝ ↦ -(Complex.I * (k : ℂ) * (x : ℂ)))
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := bound) (Metric.ball_mem_nhds α₀ (half_pos hα₀))
      (Eventually.of_forall fun z ↦ ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-z * (x : ℂ) ^ 2 / 2)).mul hker).aestronglyMeasurable)
      (integrable_cexp_mul_dunklKernel hν hα₀ k)
      ((by fun_prop : Continuous fun x : ℝ ↦ -(x : ℂ) ^ 2 / 2).mul ((by fun_prop :
        Continuous fun x : ℝ ↦ Complex.exp (-α₀ * (x : ℂ) ^ 2 / 2)).mul hker)).aestronglyMeasurable
      (ae_of_all _ fun x z hz ↦ by
        have h1 := (Complex.abs_re_le_norm (z - α₀)).trans_lt
          (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz)
        have hre : α₀.re / 2 < z.re := by rw [Complex.sub_re] at h1; linarith [(abs_lt.mp h1).1]
        have hexp := Real.exp_le_exp.mpr
          (by nlinarith [sq_nonneg x] : -(z.re / 2) * x ^ 2 ≤ -(α₀.re / 4) * x ^ 2)
        have hbd := norm_dunklKernel_I_mul_ofReal_le hν (-k * x); rw [abs_mul, abs_neg] at hbd
        have hrez : (-z * (x : ℂ) ^ 2 / 2).re = -(z.re / 2) * x ^ 2 := by
          simp [← Complex.ofReal_pow]; ring
        simp only [F', F, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_ofNat, sq_abs, Complex.norm_exp, hrez, neg_I_mul_ofReal]
        dsimp [bound]; rw [mul_assoc]; gcongr)
      (((integrable_dunkl_kernel_bound 2 hν (by linarith : 0 < α₀.re / 4) k).const_mul
        (1 / 2)).congr (ae_of_all _ fun x ↦ by dsimp [bound]; rw [sq_abs]; ring))
      (ae_of_all _ fun x z _ ↦ ((((hasDerivAt_id' z).neg.mul_const ((x : ℂ) ^ 2)).div_const
        2).cexp.mul_const _).congr_deriv (by simp only [F', F, Pi.neg_apply]; ring))).2
    exact (hd.const_mul _).differentiableAt.differentiableWithinAt
  have htend : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : 1 < t) ↦ by simpa using ht.ne'⟩
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  exact (hL_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hR_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected (by simp [U])
    (htend.frequently (eventually_nhdsWithin_of_forall fun t (ht : 1 < t) ↦
      hreal t (by linarith)).frequently) hα

/-- Inverse complex Gaussian integral Dunkl transform (`\eqref{DinvGauss}`):
`D⁻¹[exp(-x^2 / (2β))](k) = β^{ν + 1/2} exp(-β k^2 / 2)` for `-1 / 2 < ν` and `0 < β.re`. -/
theorem dunklInvIntegral_cexp_neg_half_div_sq {ν : ℝ} (hν : -1 / 2 < ν) {β : ℂ} (hβ : 0 < β.re)
    (x : ℝ) : dunklInvIntegral ν (fun k : ℝ ↦ Complex.exp (-((k : ℂ) ^ 2) / (2 * β))) x =
      β ^ (ν + 1 / 2 : ℂ) * Complex.exp (-β * (x : ℂ) ^ 2 / 2) := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  rw [dunklInvIntegral_eq_dunklIntegral_neg, show (fun k : ℝ ↦ Complex.exp (-((k : ℂ) ^ 2) /
      (2 * β))) = fun k : ℝ ↦ Complex.exp (-β⁻¹ * (k : ℂ) ^ 2 / 2) from
      funext fun k ↦ by congr 1; field_simp [hβ0],
    dunklIntegral_cexp_neg_half_mul_sq hν (inv_re_pos hβ) (-x), Complex.inv_cpow β _
      (Complex.mem_slitPlane_iff_arg.mp (Complex.mem_slitPlane_iff.mpr (Or.inl hβ))).1,
    Complex.cpow_neg, inv_inv]
  congr 2; push_cast; field_simp [hβ0]

/-- Almost-everywhere `L^2` evaluation of `dunklTransform` on the complex Gaussian
(`\eqref{DGauss}`). -/
theorem dunklTransform_cexp_neg_half_mul_sq_ae {ν : ℝ} (hν : -1 / 2 < ν) {α : ℂ}
    (hα : 0 < α.re) :
    ⇑(dunklTransform ν hν ((memLp_cexp_neg_half_mul_sq hν hα).toLp _)) =ᵐ[dunklMeasure ν]
      fun k : ℝ ↦ α ^ (-(ν + 1 / 2 : ℂ)) * Complex.exp (-((k : ℂ) ^ 2) / (2 * α)) := by
  have hdom (k : ℝ) : Integrable (fun x : ℝ ↦ ((memLp_cexp_neg_half_mul_sq hν hα).toLp _ x) *
      dunklKernel ν (-(Complex.I * (k : ℂ) * (x : ℂ)))) (dunklMeasure ν) :=
    (integrable_cexp_mul_dunklKernel hν hα k).congr
      ((memLp_cexp_neg_half_mul_sq hν hα).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  filter_upwards [dunklTransform_eq_dunklIntegral_of_dominated hν _ (ae_of_all _ hdom)] with k hk
  rw [hk, dunklIntegral_congr_ae ν (memLp_cexp_neg_half_mul_sq hν hα).coeFn_toLp k,
    dunklIntegral_cexp_neg_half_mul_sq hν hα k]

/-- Exact `L^2` complex Gaussian Dunkl transform (`\eqref{DGauss}`). -/
theorem dunklTransform_cexp_neg_half_mul_sq {ν : ℝ} (hν : -1 / 2 < ν) {α : ℂ} (hα : 0 < α.re) :
    dunklTransform ν hν ((memLp_cexp_neg_half_mul_sq hν hα).toLp _) =
      α ^ (-(ν + 1 / 2 : ℂ)) • (memLp_cexp_neg_half_div_sq hν hα).toLp _ := by
  ext; filter_upwards [dunklTransform_cexp_neg_half_mul_sq_ae hν hα,
    Lp.coeFn_smul (α ^ (-(ν + 1 / 2 : ℂ))) ((memLp_cexp_neg_half_div_sq hν hα).toLp _),
    (memLp_cexp_neg_half_div_sq hν hα).coeFn_toLp] with k h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

/-- Exact `L^2` inverse complex Gaussian Dunkl transform (`\eqref{DinvGauss}`). -/
theorem dunklTransform_symm_cexp_neg_half_div_sq {ν : ℝ} (hν : -1 / 2 < ν) {β : ℂ}
    (hβ : 0 < β.re) :
    (dunklTransform ν hν).symm ((memLp_cexp_neg_half_div_sq hν hβ).toLp _) =
      β ^ (ν + 1 / 2 : ℂ) • (memLp_cexp_neg_half_mul_sq hν hβ).toLp _ := by
  have h := congrArg (dunklTransform ν hν).symm (dunklTransform_cexp_neg_half_mul_sq hν hβ)
  rw [(dunklTransform ν hν).symm_apply_apply, map_smul] at h
  have h1 := congrArg (fun u ↦ β ^ (ν + 1 / 2 : ℂ) • u) h
  rw [smul_smul, Complex.cpow_neg, mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl
    fun h0 ↦ by simp [h0] at hβ)), one_smul] at h1
  exact h1.symm

/-! ### 5. Erratum #2 Counterexample (Section 2.2) -/

/-- **Erratum #2 counterexample** (Section 2.2): for `ν = 1`, `f(x) = exp(-x^2 / 2)`, and `k = 1`,
`f` is even and in `L^1(dunklMeasure 1)`, yet the printed formula
`∫₀^∞ x * (|x|^{2ν-1} f(x) / (2 c_ν)) * J_{ν-1/2}(k x) dx` has strictly smaller norm than
`dunklIntegral 1 f 1` (`exp(-1/2)`), and in particular differs from it. -/
theorem erratum_even_hankel_reduction_counterexample :
    let f : ℝ → ℂ := fun x ↦ ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)
    IsEvenFun f ∧ Integrable f (dunklMeasure 1) ∧
      ‖∫ x in Set.Ioi (0 : ℝ), (x : ℂ) * (((|x| ^ (2 * (1 : ℝ) - 1) : ℝ) : ℂ) * f x /
        ((2 * dunklNormConst 1 : ℝ) : ℂ)) * (Real.besselJ (1 - 1 / 2) (1 * x) : ℂ)‖ <
        ‖dunklIntegral 1 f 1‖ ∧
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) * (((|x| ^ (2 * (1 : ℝ) - 1) : ℝ) : ℂ) * f x /
        ((2 * dunklNormConst 1 : ℝ) : ℂ)) * (Real.besselJ (1 - 1 / 2) (1 * x) : ℂ)) ≠
        dunklIntegral 1 f 1 := by
  intro f
  let F : ℝ → ℂ := fun x ↦ (x : ℂ) * (((|x| ^ (2 * (1 : ℝ) - 1) : ℝ) : ℂ) * f x /
    ((2 * dunklNormConst 1 : ℝ) : ℂ)) * (Real.besselJ (1 - 1 / 2) (1 * x) : ℂ)
  let G : ℝ → ℝ := fun x ↦ (2 * Real.pi)⁻¹ *
    (x ^ (0 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) + x ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
  have hf_eq : f = fun x : ℝ ↦ Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 / 2) := by
    ext x; dsimp [f]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have htrue : dunklIntegral 1 f 1 = ((Real.exp (-1 / 2) : ℝ) : ℂ) := by
    rw [hf_eq, dunklIntegral_cexp_neg_half_mul_sq (by norm_num) (by norm_num : 0 < (1 : ℂ).re) 1,
      Complex.one_cpow, one_mul, Complex.ofReal_exp]; congr 1; norm_num
  have hc1 : dunklNormConst 1 = Real.sqrt (2 * Real.pi) := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, dunklNormConst_add_one (by norm_num),
      dunklNormConst_zero]; norm_num
  have hi0 :=
    integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 0) (by norm_num)
  have hi2 :=
    integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  have hcongr : Set.EqOn F (fun x : ℝ ↦ (((x * Real.sqrt x / (2 * Real.pi) *
      Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.sin x : ℝ) : ℂ))) (Set.Ioi (0 : ℝ)) := by
    intro x hx; have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hpow : x * x * Real.sqrt (2 / (Real.pi * x)) / (2 * Real.sqrt (2 * Real.pi)) =
        x * Real.sqrt x / (2 * Real.pi) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul two_pos.le]
      field_simp [Real.sqrt_ne_zero'.mpr two_pos, Real.sqrt_ne_zero'.mpr Real.pi_pos,
        Real.sqrt_ne_zero'.mpr hx0]
      rw [Real.sq_sqrt hx0.le, Real.sq_sqrt Real.pi_pos.le]; ring
    dsimp only [F, f]; rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_mul x,
      Real.besselJ_one_half hx0, hc1, abs_of_pos hx0, show 2 * (1 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, ← hpow]; push_cast; ring_nf
  have hsm : AEStronglyMeasurable F (volume.restrict (Set.Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hcongr hx).symm)
  have hle : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F x‖ ≤ G x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hxr : x * Real.sqrt x ≤ x ^ (0 : ℝ) + x ^ (2 : ℝ) := by
      rw [Real.rpow_zero, Real.rpow_two]; rcases le_or_gt x 1 with h | h
      · nlinarith [Real.sqrt_le_one.mpr h, Real.sqrt_nonneg x, sq_nonneg x]
      · have hsq : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
        nlinarith [hsq, Real.sqrt_nonneg x]
    have hpt := hcongr hx; dsimp only at hpt
    rw [hpt, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
      abs_of_pos (mul_pos hx0 (Real.sqrt_pos.mpr hx0)),
      abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos (Real.exp_pos _)]
    calc x * Real.sqrt x / (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) * |Real.sin x|
        ≤ (x ^ (0 : ℝ) + x ^ (2 : ℝ)) / (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) * 1 := by
          gcongr; exact Real.abs_sin_le_one x
      _ = G x := by dsimp [G]; ring
  have hsum_int : ∫ x in Set.Ioi (0 : ℝ), G x = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h12 : (1 / 2 : ℝ) ^ (-(0 + 1) / 2 : ℝ) = Real.sqrt 2 := by
      rw [show (-(0 + 1) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.sqrt_eq_rpow]
    have h32 : (1 / 2 : ℝ) ^ (-(2 + 1) / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (-(2 + 1) / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    dsimp [G]; rw [integral_const_mul, integral_add hi0 hi2,
      MeasureTheory.integral_rpow_mul_exp_neg_mul_sq_Ioi (by norm_num) (by norm_num),
      MeasureTheory.integral_rpow_mul_exp_neg_mul_sq_Ioi (by norm_num) (by norm_num), h12, h32,
      show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
      Real.sqrt_mul two_pos.le]
    field_simp [Real.sqrt_ne_zero'.mpr two_pos, Real.sqrt_ne_zero'.mpr Real.pi_pos]
    rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt Real.pi_pos.le]; ring
  have hexp_lt : (Real.sqrt (2 * Real.pi))⁻¹ < Real.exp (-1 / 2) := by
    have hhalf := Real.exp_bound_div_one_sub_of_interval (x := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    norm_num at hhalf
    have hexp1 : Real.exp 1 ≤ 4 :=
      (by rw [← Real.exp_add]; norm_num : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2)) ▸
        (mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    rw [← show (Real.sqrt (Real.exp 1))⁻¹ = Real.exp (-1 / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]; congr 1; ring]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (Real.exp_pos 1))
      (Real.sqrt_lt_sqrt (Real.exp_pos 1).le (by linarith [hexp1, Real.pi_gt_three]))
  have hbd_int : IntegrableOn G (Set.Ioi 0) := (hi0.add hi2).const_mul _
  have hnorm_lt : ‖∫ x in Set.Ioi (0 : ℝ), F x‖ < ‖dunklIntegral 1 f 1‖ :=
    (norm_integral_le_integral_norm _).trans_lt ((integral_mono_ae
      (hbd_int.mono' hsm.norm (hle.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)]))
      hbd_int hle).trans_lt (hsum_int ▸ hexp_lt) |>.trans_eq (by rw [htrue, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]))
  exact ⟨(isEvenFun_def _).mpr fun x ↦ by simp [f],
    hf_eq ▸ integrable_cexp_neg_half_mul_sq (by norm_num) (by norm_num : 0 < (1 : ℂ).re),
    hnorm_lt, fun heq ↦ hnorm_lt.ne (congrArg norm heq)⟩

end Papers.arxiv_2312_12895
end
