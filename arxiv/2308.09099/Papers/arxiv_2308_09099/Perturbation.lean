module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099,
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2308_09099.Model
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# High-Temperature Fixed-Point Perturbation for the MSK Model

This module formalizes the fixed-point perturbation analysis (Lemma `lem:close-q`) for the
multi-species Sherrington--Kirkpatrick (MSK) spin glass model at high temperature, under standard
Lean axioms:

1. Exact first and second derivatives of $g(x) = \tanh^2(x)$ together with the uniform bounds
   $|g'(x)| \le 2$ and $|g''(x)| \le 2$ for all $x \in \mathbb{R}$.
2. Standard Gaussian integration by parts for bounded $C^1$ functions with bounded derivative,
   yielding exact derivatives and Lipschitz bounds for the Gaussian expectations
   $f_t(\beta, q) = \mathbb{E}[\tanh^2(\beta \eta \sqrt{(\Delta^2 \Lambda q)_t} + h)]$.
3. Uniform contraction of $q \mapsto f(\beta, q)$ in the $\Lambda$-weighted Euclidean norm with
   contraction factor $(\beta / \beta_c)^2 < 1 / 4$ in the high-temperature regime
   $0 < \beta < \beta_0$.
4. The cavity fixed-point perturbation estimate $\|q - q_-\|_1 \le C / N$ comparing fixed points
   at $\beta$ and $\beta_- = \beta \sqrt{(N - 1) / N}$.
-/

public section

namespace Papers.arxiv_2308_09099

open MeasureTheory ProbabilityTheory

/-! ### Derivatives and Uniform Bounds for `tanh ^ 2` -/

/-- The squared hyperbolic tangent $g(x) = \tanh^2(x)$. -/
noncomputable def tanhSq (x : ℝ) : ℝ := Real.tanh x ^ 2

@[simp, grind =]
theorem tanhSq_apply (x : ℝ) : tanhSq x = Real.tanh x ^ 2 := by rw [tanhSq]

theorem tanhSq_nonneg (x : ℝ) : 0 ≤ tanhSq x := sq_nonneg _

private theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq, abs_div]
  have hexp_pos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  rw [abs_of_pos hexp_pos, div_lt_one hexp_pos, abs_sub_lt_iff]
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

theorem tanhSq_le_one (x : ℝ) : tanhSq x ≤ 1 := by
  have h : |Real.tanh x| ≤ 1 := (abs_tanh_lt_one x).le
  have hsq : |Real.tanh x| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (Real.tanh x)]
  simpa [tanhSq, sq_abs] using hsq

/-- First derivative $g'(x) = 2 \tanh(x) (1 - \tanh^2(x))$ of $g(x) = \tanh^2(x)$. -/
noncomputable def tanhSqDeriv (x : ℝ) : ℝ := 2 * Real.tanh x * (1 - Real.tanh x ^ 2)

@[simp, grind =]
theorem tanhSqDeriv_apply (x : ℝ) :
    tanhSqDeriv x = 2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by rw [tanhSqDeriv]

private theorem hasDerivAt_tanh_sub_sq (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  simpa [Real.one_sub_tanh_sq] using Real.hasDerivAt_tanh x

theorem hasDerivAt_tanhSq (x : ℝ) : HasDerivAt tanhSq (tanhSqDeriv x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ Real.tanh y ^ 2)
      (2 * Real.tanh x ^ 1 * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_tanh_sub_sq x).pow 2
  have heq : (fun y : ℝ ↦ Real.tanh y ^ 2) = tanhSq := rfl
  rw [heq] at hpow
  refine hpow.congr_deriv ?_
  simp only [pow_one, tanhSqDeriv_apply]

theorem deriv_tanhSq (x : ℝ) : deriv tanhSq x = tanhSqDeriv x :=
  (hasDerivAt_tanhSq x).deriv

theorem abs_tanhSqDeriv_le (x : ℝ) : |tanhSqDeriv x| ≤ 2 := by
  have hu : |Real.tanh x| ≤ 1 := (abs_tanh_lt_one x).le
  have hsq0 : 0 ≤ Real.tanh x ^ 2 := sq_nonneg _
  have hsq1 : Real.tanh x ^ 2 ≤ 1 := tanhSq_le_one x
  rw [tanhSqDeriv_apply, abs_mul, abs_mul, Nat.abs_ofNat,
    abs_of_nonneg (sub_nonneg.mpr hsq1)]
  nlinarith [abs_nonneg (Real.tanh x)]

/-- Second derivative $g''(x) = 2 (1 - \tanh^2(x)) (1 - 3 \tanh^2(x))$ of $g(x) = \tanh^2(x)$. -/
noncomputable def tanhSqSecondDeriv (x : ℝ) : ℝ :=
  2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2)

@[simp, grind =]
theorem tanhSqSecondDeriv_apply (x : ℝ) :
    tanhSqSecondDeriv x = 2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2) := by
  rw [tanhSqSecondDeriv]

theorem hasDerivAt_tanhSqDeriv (x : ℝ) :
    HasDerivAt tanhSqDeriv (tanhSqSecondDeriv x) x := by
  have ht := hasDerivAt_tanh_sub_sq x
  have hsub : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2) (-tanhSqDeriv x) x := by
    change HasDerivAt (fun y ↦ 1 - tanhSq y) (-tanhSqDeriv x) x
    exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_tanhSq x)).congr_deriv
      (by simp [tanhSqDeriv_apply])
  have hmul := (ht.const_mul 2).mul hsub
  change HasDerivAt ((fun y ↦ 2 * Real.tanh y) * fun y ↦ 1 - Real.tanh y ^ 2)
    (tanhSqSecondDeriv x) x
  refine hmul.congr_deriv ?_
  simp only [tanhSqSecondDeriv_apply, tanhSqDeriv_apply]
  ring

theorem deriv_tanhSqDeriv (x : ℝ) : deriv tanhSqDeriv x = tanhSqSecondDeriv x :=
  (hasDerivAt_tanhSqDeriv x).deriv

theorem abs_tanhSqSecondDeriv_le (x : ℝ) : |tanhSqSecondDeriv x| ≤ 2 := by
  have hy0 : 0 ≤ Real.tanh x ^ 2 := sq_nonneg _
  have hy1 : Real.tanh x ^ 2 ≤ 1 := tanhSq_le_one x
  rw [tanhSqSecondDeriv_apply, abs_le]
  constructor
  · nlinarith [sq_nonneg (Real.tanh x ^ 2 - 2 / 3)]
  · nlinarith

/-! ### Standard Gaussian Integration by Parts -/

private noncomputable def stdPdf (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

private theorem hasDerivAt_stdPdf (x : ℝ) : HasDerivAt stdPdf (-x * stdPdf x) x := by
  have hdef : stdPdf = fun y ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
    ext y
    simp [stdPdf, gaussianPDFReal_def]
  rw [hdef]
  have hpow : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    simp [Nat.cast_ofNat]
    ring
  convert (hpow.exp.const_mul (√(2 * Real.pi))⁻¹) using 1
  ring

private theorem integrable_stdPdf : Integrable stdPdf :=
  integrable_gaussianPDFReal 0 1

private theorem integrable_abs_mul_stdPdf : Integrable (fun x ↦ |x| * stdPdf x) := by
  have hnorm : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hnorm
  refine hnorm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [stdPdf, toReal_gaussianPDF]

private theorem tendsto_stdPdf_atTop :
    Filter.Tendsto stdPdf Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun x : ℝ ↦ -(x * (1 / 2))) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp
      (Filter.tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine squeeze_zero' (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg 0 1 x)
    (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
    (Real.tendsto_exp_atBot.comp hlin)
  have hpi : (1 : ℝ) ≤ √(2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  simp only [stdPdf, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hx_sq : x ≤ x ^ 2 := by nlinarith
  have hexp_le : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-(x * (1 / 2))) :=
    Real.exp_le_exp.mpr (by linarith)
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
      ≤ 1 * Real.exp (-x ^ 2 / 2) := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    _ = Real.exp (-x ^ 2 / 2) := one_mul _
    _ ≤ Real.exp (-(x * (1 / 2))) := hexp_le

private theorem stdPdf_neg (x : ℝ) : stdPdf (-x) = stdPdf x := by
  simp [stdPdf, gaussianPDFReal_def]

/-- Standard Gaussian integration by parts: for $\eta \sim \mathcal{N}(0, 1)$ and any bounded
$C^1$ function $\psi : \mathbb{R} \to \mathbb{R}$ with bounded derivative $\psi'$,
$\mathbb{E}[\eta \psi(\eta)] = \mathbb{E}[\psi'(\eta)]$. -/
theorem integral_mul_gaussianReal_std_eq {ψ ψ' : ℝ → ℝ} {C₀ C₁ : ℝ}
    (hderiv : ∀ x, HasDerivAt ψ (ψ' x) x) (hcont : Continuous ψ')
    (hbound₀ : ∀ x, |ψ x| ≤ C₀) (hbound₁ : ∀ x, |ψ' x| ≤ C₁) :
    ∫ x, x * ψ x ∂gaussianReal 0 1 = ∫ x, ψ' x ∂gaussianReal 0 1 := by
  have hψ_cont : Continuous ψ :=
    Differentiable.continuous fun x ↦ (hderiv x).differentiableAt
  have hpdf_cont : Continuous stdPdf :=
    Differentiable.continuous fun x ↦ (hasDerivAt_stdPdf x).differentiableAt
  have hpdf_nonneg : ∀ x, 0 ≤ stdPdf x := fun x ↦ gaussianPDFReal_nonneg 0 1 x
  have hint1 : Integrable (fun x ↦ ψ' x * stdPdf x) := by
    refine (integrable_stdPdf.const_mul C₁).mono'
      (hcont.mul hpdf_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdf_nonneg x)]
    exact mul_le_mul_of_nonneg_right (hbound₁ x) (hpdf_nonneg x)
  have hint2 : Integrable (fun x ↦ x * ψ x * stdPdf x) := by
    refine (integrable_abs_mul_stdPdf.const_mul C₀).mono'
      ((continuous_id.mul hψ_cont).mul hpdf_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hpdf_nonneg x)]
    calc |x| * |ψ x| * stdPdf x
        ≤ |x| * C₀ * stdPdf x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbound₀ x) (abs_nonneg x)) (hpdf_nonneg x)
      _ = C₀ * (|x| * stdPdf x) := by ring
  let G : ℝ → ℝ := fun x ↦ ψ' x * stdPdf x - x * ψ x * stdPdf x
  have hG_int : Integrable G := hint1.sub hint2
  have hG_lim : Filter.Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), G x)
      Filter.atTop (nhds (∫ x, G x)) := by
    have h_eq : ∀ n : ℕ, ∫ x in (-(n : ℝ))..(n : ℝ), G x =
        ∫ x, (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator G x := fun n ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        integral_indicator measurableSet_Ioc]
    simp_rw [h_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖G x‖)
      (Filter.Eventually.of_forall fun n ↦
        hG_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun x ↦
        norm_indicator_le_norm_self G x)
      hG_int.norm (Filter.Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hxn : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := by
      have habs : |x| < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      rw [abs_lt] at habs
      exact ⟨habs.1, habs.2.le⟩
    rw [Set.indicator_of_mem hxn]
  have hG_ftc : ∀ n : ℕ, ∫ x in (-(n : ℝ))..(n : ℝ), G x =
      ψ n * stdPdf n - ψ (-(n : ℝ)) * stdPdf (-(n : ℝ)) := fun n ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ ψ x * stdPdf x)
      (fun x _ ↦ ?_) hG_int.intervalIntegrable
    convert (hderiv x).mul (hasDerivAt_stdPdf x) using 1
    simp only [G]
    ring
  have hRHS_lim : Filter.Tendsto
      (fun n : ℕ ↦ ψ n * stdPdf n - ψ (-(n : ℝ)) * stdPdf (-(n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ 2 * C₀ * stdPdf n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_stdPdf_atTop.comp tendsto_natCast_atTop_atTop).const_mul (2 * C₀)
    refine squeeze_zero_norm (fun n ↦ ?_) hlim0
    rw [Real.norm_eq_abs]
    calc |ψ n * stdPdf n - ψ (-(n : ℝ)) * stdPdf (-(n : ℝ))|
        ≤ |ψ n * stdPdf n| + |ψ (-(n : ℝ)) * stdPdf (-(n : ℝ))| := abs_sub _ _
      _ = |ψ n| * stdPdf n + |ψ (-(n : ℝ))| * stdPdf n := by
          rw [abs_mul, abs_mul, stdPdf_neg, abs_of_nonneg (hpdf_nonneg n)]
      _ ≤ C₀ * stdPdf n + C₀ * stdPdf n :=
          add_le_add (mul_le_mul_of_nonneg_right (hbound₀ n) (hpdf_nonneg n))
            (mul_le_mul_of_nonneg_right (hbound₀ (-(n : ℝ))) (hpdf_nonneg n))
      _ = 2 * C₀ * stdPdf n := by ring
  have hG_zero : ∫ x, G x = 0 :=
    tendsto_nhds_unique hG_lim (hRHS_lim.congr fun n ↦ (hG_ftc n).symm)
  have hsplit : ∫ x, G x = (∫ x, ψ' x * stdPdf x) - ∫ x, x * ψ x * stdPdf x :=
    integral_sub hint1 hint2
  have heq_std : ∫ x, x * ψ x * stdPdf x = ∫ x, ψ' x * stdPdf x := by linarith
  rw [integral_gaussianReal_eq_integral_smul (by norm_num),
    integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [smul_eq_mul]
  convert heq_std using 2 <;> ext x <;> simp only [stdPdf] <;> ring

/-! ### Gaussian Expectation Stability -/

/-- Auxiliary expectation $\Phi(a, h) = \mathbb{E}[\tanh^2(\sqrt{a}\,\eta + h)]$ for
$\eta \sim \mathcal{N}(0, 1)$. -/
noncomputable def gaussianTanhSqExpect (a h : ℝ) : ℝ :=
  ∫ η, tanhSq (Real.sqrt a * η + h) ∂gaussianReal 0 1

private theorem continuous_tanhSq : Continuous tanhSq :=
  Real.continuous_tanh.pow 2

private theorem continuous_tanhSqDeriv : Continuous tanhSqDeriv :=
  (Real.continuous_tanh.const_mul 2).mul (continuous_const.sub (Real.continuous_tanh.pow 2))

private theorem continuous_tanhSqSecondDeriv : Continuous tanhSqSecondDeriv :=
  ((continuous_const.sub (Real.continuous_tanh.pow 2)).const_mul 2).mul
    (continuous_const.sub ((Real.continuous_tanh.pow 2).const_mul 3))

private theorem aestronglyMeasurable_tanhSq_affine (c h : ℝ) :
    AEStronglyMeasurable (fun η ↦ tanhSq (c * η + h)) (gaussianReal 0 1) :=
  (continuous_tanhSq.comp
    ((continuous_const.mul continuous_id).add continuous_const)).aestronglyMeasurable

private theorem integrable_tanhSq_affine (c h : ℝ) :
    Integrable (fun η ↦ tanhSq (c * η + h)) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_tanhSq_affine c h)
    (Filter.Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (tanhSq_nonneg _)]
      exact tanhSq_le_one _)

private theorem abs_integral_tanhSqSecondDeriv_le (c h : ℝ) :
    |∫ η, tanhSqSecondDeriv (c * η + h) ∂gaussianReal 0 1| ≤ 2 := by
  calc |∫ η, tanhSqSecondDeriv (c * η + h) ∂gaussianReal 0 1|
      ≤ ∫ η, |tanhSqSecondDeriv (c * η + h)| ∂gaussianReal 0 1 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, (2 : ℝ) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const 2)
          (Filter.Eventually.of_forall fun _ ↦ abs_tanhSqSecondDeriv_le _)
    _ = 2 := by simp

theorem gaussianTanhSqExpect_nonneg (a h : ℝ) : 0 ≤ gaussianTanhSqExpect a h :=
  integral_nonneg fun η ↦ tanhSq_nonneg (Real.sqrt a * η + h)

theorem gaussianTanhSqExpect_le_one (a h : ℝ) : gaussianTanhSqExpect a h ≤ 1 := by
  calc gaussianTanhSqExpect a h
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ tanhSq_nonneg _)
          (integrable_const 1) (Filter.Eventually.of_forall fun _ ↦ tanhSq_le_one _)
    _ = 1 := by simp

/-- Derivative of $a \mapsto \mathbb{E}[\tanh^2(\sqrt{a}\,\eta + h)]$ for $a > 0$:
$\frac{d}{da} \mathbb{E}[\tanh^2(\sqrt{a}\,\eta + h)] =
\frac{1}{2} \mathbb{E}[g''(\sqrt{a}\,\eta + h)]$. -/
theorem hasDerivAt_gaussianTanhSqExpect_left {a : ℝ} (ha : 0 < a) (h : ℝ) :
    HasDerivAt (fun x ↦ gaussianTanhSqExpect x h)
      ((1 / 2 : ℝ) * ∫ η, tanhSqSecondDeriv (Real.sqrt a * η + h) ∂gaussianReal 0 1) a := by
  let δ := a / 2
  have hδ : 0 < δ := half_pos ha
  have hs : Set.Ioo δ (a + 1) ∈ nhds a := Ioo_mem_nhds (by dsimp [δ]; linarith) (by linarith)
  let bound : ℝ → ℝ := fun η ↦ (Real.sqrt δ)⁻¹ * |η|
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm.const_mul _
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun x η ↦ tanhSq (Real.sqrt x * η + h))
    (F' := fun x η ↦ tanhSqDeriv (Real.sqrt x * η + h) * ((2 * Real.sqrt x)⁻¹ * η))
    hs
    (Filter.Eventually.of_forall fun x ↦ aestronglyMeasurable_tanhSq_affine (Real.sqrt x) h)
    (integrable_tanhSq_affine (Real.sqrt a) h)
    ((continuous_tanhSqDeriv.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
      (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun η x hx ↦ by
      have hx_pos : 0 < x := hδ.trans hx.1
      have hsqrt_le : Real.sqrt δ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1.le
      have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg x)))]
      have hinv_le : (2 * Real.sqrt x)⁻¹ ≤ (2 * Real.sqrt δ)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      calc |tanhSqDeriv (Real.sqrt x * η + h)| * ((2 * Real.sqrt x)⁻¹ * |η|)
          ≤ 2 * ((2 * Real.sqrt δ)⁻¹ * |η|) :=
            mul_le_mul (abs_tanhSqDeriv_le _) (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg η))
              (by positivity) (by norm_num)
        _ = bound η := by simp only [bound]; ring)
    hbound_int
    (Filter.Eventually.of_forall fun η x hx ↦ by
      have hx_pos : 0 < x := hδ.trans hx.1
      have h1 : HasDerivAt (fun y ↦ Real.sqrt y * η + h) (1 / (2 * Real.sqrt x) * η) x :=
        ((Real.hasDerivAt_sqrt hx_pos.ne').mul_const η).add_const h
      have h2 : HasDerivAt (fun y ↦ Real.sqrt y * η + h) ((2 * Real.sqrt x)⁻¹ * η) x := by
        simpa [one_div] using h1
      exact (hasDerivAt_tanhSq (Real.sqrt x * η + h)).comp x h2)
  have hibp : ∫ η, η * tanhSqDeriv (Real.sqrt a * η + h) ∂gaussianReal 0 1 =
      Real.sqrt a * ∫ η, tanhSqSecondDeriv (Real.sqrt a * η + h) ∂gaussianReal 0 1 := by
    have h := integral_mul_gaussianReal_std_eq
      (ψ := fun η ↦ tanhSqDeriv (Real.sqrt a * η + h))
      (ψ' := fun η ↦ Real.sqrt a * tanhSqSecondDeriv (Real.sqrt a * η + h))
      (C₀ := 2) (C₁ := 2 * Real.sqrt a)
      (fun η ↦ by
        have hlin : HasDerivAt (fun y ↦ Real.sqrt a * y + h) (Real.sqrt a) η := by
          simpa using ((hasDerivAt_id η).const_mul (Real.sqrt a)).add_const h
        simpa [Function.comp_def, mul_comm] using
          (hasDerivAt_tanhSqDeriv (Real.sqrt a * η + h)).comp η hlin)
      (continuous_const.mul (continuous_tanhSqSecondDeriv.comp
        ((continuous_const.mul continuous_id).add continuous_const)))
      (fun η ↦ abs_tanhSqDeriv_le _)
      (fun η ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg a)]
        exact (mul_le_mul_of_nonneg_left (abs_tanhSqSecondDeriv_le _)
          (Real.sqrt_nonneg a)).trans_eq (mul_comm _ _))
    rw [h, integral_const_mul]
  have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hrew :
      (∫ η, tanhSqDeriv (Real.sqrt a * η + h) * ((2 * Real.sqrt a)⁻¹ * η) ∂gaussianReal 0 1) =
        (2 * Real.sqrt a)⁻¹ * ∫ η, η * tanhSqDeriv (Real.sqrt a * η + h) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    congr 1 with η
    ring
  have hderiv_val :
      (∫ η, tanhSqDeriv (Real.sqrt a * η + h) * ((2 * Real.sqrt a)⁻¹ * η) ∂gaussianReal 0 1) =
        (1 / 2 : ℝ) * ∫ η, tanhSqSecondDeriv (Real.sqrt a * η + h) ∂gaussianReal 0 1 := by
    rw [hrew, hibp]
    field_simp
  simpa only [gaussianTanhSqExpect, hderiv_val] using hdom.2

theorem continuous_gaussianTanhSqExpect_left (h : ℝ) :
    Continuous (fun a ↦ gaussianTanhSqExpect a h) := by
  refine continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
    (fun a ↦ aestronglyMeasurable_tanhSq_affine (Real.sqrt a) h)
    (fun a ↦ Filter.Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (tanhSq_nonneg _)]
      exact tanhSq_le_one _)
    (integrable_const 1)
    (Filter.Eventually.of_forall fun η ↦
      continuous_tanhSq.comp ((Real.continuous_sqrt.mul continuous_const).add continuous_const))

/-- Uniform Lipschitz bound $| \Phi(a_1, h) - \Phi(a_2, h) | \le |a_1 - a_2|$ for all
$a_1, a_2 \ge 0$. -/
theorem abs_gaussianTanhSqExpect_sub_le_left {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (h : ℝ) :
    |gaussianTanhSqExpect a₁ h - gaussianTanhSqExpect a₂ h| ≤ |a₁ - a₂| := by
  suffices hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      |gaussianTanhSqExpect x h - gaussianTanhSqExpect y h| ≤ y - x by
    rcases le_total a₁ a₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hmono a₁ a₂ ha₁ hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hmono a₂ a₁ ha₂ hle
  intro x y hx hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hpos_bound : ∀ u v : ℝ, 0 < u → u ≤ v →
      |gaussianTanhSqExpect u h - gaussianTanhSqExpect v h| ≤ v - u := by
    intro u v hu huv
    have hdiff : ∀ z ∈ Set.Icc u v, HasDerivWithinAt (fun t ↦ gaussianTanhSqExpect t h)
        ((1 / 2 : ℝ) * ∫ η, tanhSqSecondDeriv (Real.sqrt z * η + h) ∂gaussianReal 0 1)
        (Set.Icc u v) z := fun z hz ↦
      (hasDerivAt_gaussianTanhSqExpect_left (hu.trans_le hz.1) h).hasDerivWithinAt
    have hderiv_le : ∀ z ∈ Set.Icc u v,
        ‖(1 / 2 : ℝ) * ∫ η, tanhSqSecondDeriv (Real.sqrt z * η + h) ∂gaussianReal 0 1‖ ≤ 1 := by
      intro z _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
      linarith [abs_integral_tanhSqSecondDeriv_le (Real.sqrt z) h]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff hderiv_le (convex_Icc u v) (Set.right_mem_Icc.mpr huv) (Set.left_mem_Icc.mpr huv)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)] at hmv
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · let seq : ℕ → ℝ := fun n ↦ y / ((n : ℝ) + 2)
    have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ div_pos hlt (by positivity)
    have hseq_le : ∀ n : ℕ, seq n ≤ y := fun n ↦
      div_le_self hlt.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont_lim : Filter.Tendsto
        (fun n ↦ |gaussianTanhSqExpect (seq n) h - gaussianTanhSqExpect y h|)
        Filter.atTop (nhds |gaussianTanhSqExpect 0 h - gaussianTanhSqExpect y h|) :=
      ((continuous_gaussianTanhSqExpect_left h).sub continuous_const).abs.continuousAt.tendsto.comp
        hseq_lim
    exact le_of_tendsto' hcont_lim fun n ↦
      (hpos_bound (seq n) y (hseq_pos n) (hseq_le n)).trans (by linarith [hseq_pos n])
  · exact hpos_bound x y hx_pos hxy

/-- Parameterized expectation
$\Psi(\beta, \sigma, h) = \mathbb{E}[\tanh^2(\beta \sigma \eta + h)]$. -/
noncomputable def gaussianTanhSqScale (β σ h : ℝ) : ℝ :=
  ∫ η, tanhSq (β * σ * η + h) ∂gaussianReal 0 1

/-- Exact $\beta$-derivative via Gaussian integration by parts:
$\frac{\partial}{\partial \beta} \mathbb{E}[\tanh^2(\beta \sigma \eta + h)] =
\beta \sigma^2 \mathbb{E}[g''(\beta \sigma \eta + h)]$. -/
theorem hasDerivAt_gaussianTanhSqScale_beta (β σ h : ℝ) :
    HasDerivAt (fun b ↦ gaussianTanhSqScale b σ h)
      (β * σ ^ 2 * ∫ η, tanhSqSecondDeriv (β * σ * η + h) ∂gaussianReal 0 1) β := by
  let bound : ℝ → ℝ := fun η ↦ 2 * |σ| * |η|
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm.const_mul _
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun b η ↦ tanhSq (b * σ * η + h))
    (F' := fun b η ↦ tanhSqDeriv (b * σ * η + h) * (σ * η))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun b ↦ aestronglyMeasurable_tanhSq_affine (b * σ) h)
    (integrable_tanhSq_affine (β * σ) h)
    ((continuous_tanhSqDeriv.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
      (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun η b _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |tanhSqDeriv (b * σ * η + h)| * (|σ| * |η|)
          ≤ 2 * (|σ| * |η|) :=
            mul_le_mul_of_nonneg_right (abs_tanhSqDeriv_le _) (by positivity)
        _ = bound η := by simp only [bound]; ring)
    hbound_int
    (Filter.Eventually.of_forall fun η b _ ↦ by
      have h1 : HasDerivAt (fun x ↦ x * σ * η + h) (σ * η) b := by
        simpa using (((hasDerivAt_id b).mul_const σ).mul_const η).add_const h
      exact (hasDerivAt_tanhSq (b * σ * η + h)).comp b h1)
  have hibp : ∫ η, η * tanhSqDeriv (β * σ * η + h) ∂gaussianReal 0 1 =
      (β * σ) * ∫ η, tanhSqSecondDeriv (β * σ * η + h) ∂gaussianReal 0 1 := by
    have h := integral_mul_gaussianReal_std_eq
      (ψ := fun η ↦ tanhSqDeriv (β * σ * η + h))
      (ψ' := fun η ↦ (β * σ) * tanhSqSecondDeriv (β * σ * η + h))
      (C₀ := 2) (C₁ := 2 * |β * σ|)
      (fun η ↦ by
        have hlin : HasDerivAt (fun y ↦ β * σ * y + h) (β * σ) η := by
          simpa using ((hasDerivAt_id η).const_mul (β * σ)).add_const h
        simpa [Function.comp_def, mul_comm] using
          (hasDerivAt_tanhSqDeriv (β * σ * η + h)).comp η hlin)
      (continuous_const.mul (continuous_tanhSqSecondDeriv.comp
        ((continuous_const.mul continuous_id).add continuous_const)))
      (fun η ↦ abs_tanhSqDeriv_le _)
      (fun η ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_tanhSqSecondDeriv_le _)
          (abs_nonneg _)).trans_eq (mul_comm _ _))
    rw [h, integral_const_mul]
  have hrew : (∫ η, tanhSqDeriv (β * σ * η + h) * (σ * η) ∂gaussianReal 0 1) =
      σ * ∫ η, η * tanhSqDeriv (β * σ * η + h) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    congr 1 with η
    ring
  have hderiv_val : (∫ η, tanhSqDeriv (β * σ * η + h) * (σ * η) ∂gaussianReal 0 1) =
      β * σ ^ 2 * ∫ η, tanhSqSecondDeriv (β * σ * η + h) ∂gaussianReal 0 1 := by
    rw [hrew, hibp]
    ring
  simpa only [gaussianTanhSqScale, hderiv_val] using hdom.2

/-- Uniform Lipschitz bound in $\beta \in [0, \beta_{\max}]$:
$|\Psi(\beta_1, \sigma, h) - \Psi(\beta_2, \sigma, h)| \le
2 \beta_{\max} \sigma^2 |\beta_1 - \beta_2|$. -/
theorem abs_gaussianTanhSqScale_sub_le_beta {β₁ β₂ βMax σ : ℝ}
    (hβ₁ : β₁ ∈ Set.Icc 0 βMax) (hβ₂ : β₂ ∈ Set.Icc 0 βMax) (h : ℝ) :
    |gaussianTanhSqScale β₁ σ h - gaussianTanhSqScale β₂ σ h| ≤
      2 * βMax * σ ^ 2 * |β₁ - β₂| := by
  have hβMax : 0 ≤ βMax := hβ₁.1.trans hβ₁.2
  have hderiv_le : ∀ b ∈ Set.Icc 0 βMax,
      ‖b * σ ^ 2 * ∫ η, tanhSqSecondDeriv (b * σ * η + h) ∂gaussianReal 0 1‖ ≤
        2 * βMax * σ ^ 2 := by
    intro b hb
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg (sq_nonneg σ)]
    calc b * σ ^ 2 * |∫ η, tanhSqSecondDeriv (b * σ * η + h) ∂gaussianReal 0 1|
        ≤ βMax * σ ^ 2 * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb.2 (sq_nonneg σ))
            (abs_integral_tanhSqSecondDeriv_le (b * σ) h) (abs_nonneg _) (by positivity)
      _ = 2 * βMax * σ ^ 2 := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun b _ ↦ (hasDerivAt_gaussianTanhSqScale_beta b σ h).hasDerivWithinAt)
    hderiv_le (convex_Icc 0 βMax) hβ₂ hβ₁
  simpa [Real.norm_eq_abs] using hmv

/-! ### $\Lambda$-Weighted Euclidean Norm and Spectral Contraction -/

/-- Squared $\Lambda$-weighted Euclidean norm $\sum_{s} \lambda_s v_s^2$. -/
def lamWeightedSq {m : ℕ} (lam v : Fin m → ℝ) : ℝ :=
  ∑ s : Fin m, lam s * v s ^ 2

/-- $\Lambda$-weighted Euclidean norm $\|v\|_\Lambda = \sqrt{\sum_s \lambda_s v_s^2}$. -/
noncomputable def lamNorm {m : ℕ} (lam v : Fin m → ℝ) : ℝ :=
  Real.sqrt (lamWeightedSq lam v)

theorem lamWeightedSq_nonneg {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ s, 0 ≤ lam s)
    (v : Fin m → ℝ) : 0 ≤ lamWeightedSq lam v :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hlam s) (sq_nonneg _)

theorem lamNorm_nonneg {m : ℕ} (lam v : Fin m → ℝ) : 0 ≤ lamNorm lam v :=
  Real.sqrt_nonneg _

theorem lamNorm_sq {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ s, 0 ≤ lam s) (v : Fin m → ℝ) :
    lamNorm lam v ^ 2 = lamWeightedSq lam v :=
  Real.sq_sqrt (lamWeightedSq_nonneg hlam v)

theorem lamNorm_sub_comm {m : ℕ} (lam u v : Fin m → ℝ) :
    lamNorm lam (u - v) = lamNorm lam (v - u) := by
  simp only [lamNorm, lamWeightedSq, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

theorem lamNorm_triangle {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ s, 0 ≤ lam s)
    (u v : Fin m → ℝ) :
    lamNorm lam (u + v) ≤ lamNorm lam u + lamNorm lam v := by
  have hcs : (∑ s : Fin m, (Real.sqrt (lam s) * u s) * (Real.sqrt (lam s) * v s)) ^ 2 ≤
      lamWeightedSq lam u * lamWeightedSq lam v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s ↦ Real.sqrt (lam s) * u s) (fun s ↦ Real.sqrt (lam s) * v s)
    convert h using 2 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;>
      rw [mul_pow, Real.sq_sqrt (hlam s)]
  have hcross : ∑ s : Fin m, (Real.sqrt (lam s) * u s) * (Real.sqrt (lam s) * v s) ≤
      lamNorm lam u * lamNorm lam v := by
    have hprod : 0 ≤ lamNorm lam u * lamNorm lam v :=
      mul_nonneg (lamNorm_nonneg lam u) (lamNorm_nonneg lam v)
    nlinarith [lamNorm_sq hlam u, lamNorm_sq hlam v]
  have hsum_sq : lamWeightedSq lam (u + v) ≤ (lamNorm lam u + lamNorm lam v) ^ 2 := by
    have hexp : lamWeightedSq lam (u + v) = lamWeightedSq lam u + lamWeightedSq lam v +
        2 * ∑ s : Fin m, (Real.sqrt (lam s) * u s) * (Real.sqrt (lam s) * v s) := by
      simp only [lamWeightedSq, Pi.add_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsq : Real.sqrt (lam s) * Real.sqrt (lam s) = lam s := Real.mul_self_sqrt (hlam s)
      have hterm : Real.sqrt (lam s) * u s * (Real.sqrt (lam s) * v s) =
          lam s * (u s * v s) := by
        calc Real.sqrt (lam s) * u s * (Real.sqrt (lam s) * v s)
            = (Real.sqrt (lam s) * Real.sqrt (lam s)) * (u s * v s) := by ring
          _ = lam s * (u s * v s) := by rw [hsq]
      rw [hterm]
      ring
    nlinarith [lamNorm_sq hlam u, lamNorm_sq hlam v]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (lamNorm_nonneg lam u) (lamNorm_nonneg lam v), hsum_sq⟩

theorem lamNorm_le_of_coord_le {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ s, 0 ≤ lam s)
    {c : ℝ} (hc : 0 ≤ c) {u v : Fin m → ℝ} (huv : ∀ s, |u s| ≤ c * |v s|) :
    lamNorm lam u ≤ c * lamNorm lam v := by
  have hsq : lamWeightedSq lam u ≤ (c * lamNorm lam v) ^ 2 := by
    calc lamWeightedSq lam u
        = ∑ s : Fin m, lam s * |u s| ^ 2 := by simp [lamWeightedSq, sq_abs]
      _ ≤ ∑ s : Fin m, lam s * (c * |v s|) ^ 2 :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (huv s) 2) (hlam s)
      _ = c ^ 2 * lamWeightedSq lam v := by
          simp only [lamWeightedSq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [mul_pow, sq_abs]
          ring
      _ = (c * lamNorm lam v) ^ 2 := by rw [mul_pow, lamNorm_sq hlam v]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hc (lamNorm_nonneg lam v), hsq⟩

/-- Cauchy--Schwarz comparison between the $\ell^1$ norm and the $\Lambda$-weighted Euclidean
norm: $\sum_s |v_s| \le \sqrt{\sum_s \lambda_s^{-1}} \cdot \|v\|_\Lambda$. -/
theorem sum_abs_le_sqrt_sum_inv_mul_lamNorm {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ s, 0 < lam s) (v : Fin m → ℝ) :
    ∑ s : Fin m, |v s| ≤ Real.sqrt (∑ s : Fin m, (lam s)⁻¹) * lamNorm lam v := by
  have hlam0 : ∀ s, 0 ≤ lam s := fun s ↦ (hlam s).le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s : Fin m ↦ (Real.sqrt (lam s))⁻¹) (fun s : Fin m ↦ Real.sqrt (lam s) * |v s|)
  have hlhs : ∑ s : Fin m, (Real.sqrt (lam s))⁻¹ * (Real.sqrt (lam s) * |v s|) =
      ∑ s : Fin m, |v s| := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam s)).ne', one_mul]
  have hinv : ∑ s : Fin m, ((Real.sqrt (lam s))⁻¹) ^ 2 = ∑ s : Fin m, (lam s)⁻¹ := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inv_pow, Real.sq_sqrt (hlam0 s)]
  have hv : ∑ s : Fin m, (Real.sqrt (lam s) * |v s|) ^ 2 = lamWeightedSq lam v := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hlam0 s), sq_abs]
  rw [hlhs, hinv, hv] at hcs
  have hnonneg_rhs : 0 ≤ Real.sqrt (∑ s : Fin m, (lam s)⁻¹) * lamNorm lam v :=
    mul_nonneg (Real.sqrt_nonneg _) (lamNorm_nonneg lam v)
  have hsq_rhs : (Real.sqrt (∑ s : Fin m, (lam s)⁻¹) * lamNorm lam v) ^ 2 =
      (∑ s : Fin m, (lam s)⁻¹) * lamWeightedSq lam v := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hlam0 s)),
      lamNorm_sq hlam0 v]
  nlinarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ abs_nonneg (v s)]

/-- Symmetrized variance profile matrix $\mathcal{M} = \Lambda^{1/2} \Delta^2 \Lambda^{1/2}$
with entries $\mathcal{M}_{s,t} = \sqrt{\lambda_s} \Delta^2_{s,t} \sqrt{\lambda_t}$. -/
noncomputable def symmProfile {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun s t ↦ Real.sqrt (lam s) * Δ2 s t * Real.sqrt (lam t)

theorem symmProfile_isHermitian {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : Δ2.IsSymm) (lam : Fin m → ℝ) : (symmProfile Δ2 lam).IsHermitian := by
  ext s t
  simp only [symmProfile, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  rw [hΔ2.apply s t]
  ring

theorem lamNorm_mulVec_le_of_toEuclideanLin_le {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s) {R : ℝ} (hR : 0 ≤ R)
    (hOp : ∀ w : EuclideanSpace ℝ (Fin m), ‖(symmProfile Δ2 lam).toEuclideanLin w‖ ≤ R * ‖w‖)
    (v : Fin m → ℝ) :
    lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec v) ≤ R * lamNorm lam v := by
  have hlam0 : ∀ s, 0 ≤ lam s := fun s ↦ (hlam s).le
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun s ↦ Real.sqrt (lam s) * v s)
  have hw_norm : ‖w‖ ^ 2 = lamWeightedSq lam v := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [w, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hlam0 s)]
  have hMw_coord : ∀ s : Fin m, (symmProfile Δ2 lam).toEuclideanLin w s =
      Real.sqrt (lam s) * (Δ2 * Matrix.diagonal lam).mulVec v s := by
    intro s
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, symmProfile,
      Matrix.mul_diagonal, Finset.mul_sum, w]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsq : Real.sqrt (lam t) * Real.sqrt (lam t) = lam t := Real.mul_self_sqrt (hlam0 t)
    calc Real.sqrt (lam s) * Δ2 s t * Real.sqrt (lam t) * (Real.sqrt (lam t) * v t)
        = Real.sqrt (lam s) * (Δ2 s t * (Real.sqrt (lam t) * Real.sqrt (lam t)) * v t) := by ring
      _ = Real.sqrt (lam s) * (Δ2 s t * lam t * v t) := by rw [hsq]
  have hMw_norm : ‖(symmProfile Δ2 lam).toEuclideanLin w‖ ^ 2 =
      lamWeightedSq lam ((Δ2 * Matrix.diagonal lam).mulVec v) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hMw_coord s, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hlam0 s)]
  have hop_sq : ‖(symmProfile Δ2 lam).toEuclideanLin w‖ ^ 2 ≤ (R * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hOp w) 2
  rw [hMw_norm, mul_pow, hw_norm, ← lamNorm_sq hlam0 v, ← mul_pow] at hop_sq
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hR (lamNorm_nonneg lam v), hop_sq⟩

/-- Spectral-radius bound in the $\Lambda$-weighted Euclidean norm:
$\|\Delta^2 \Lambda v\|_\Lambda \le \rho(\Lambda^{1/2} \Delta^2 \Lambda^{1/2}) \|v\|_\Lambda$. -/
theorem lamNorm_mulVec_le_of_eigenvalues_le {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    (hM : (symmProfile Δ2 lam).IsHermitian) {R : ℝ} (hR : 0 ≤ R)
    (heig : ∀ j : Fin m, |hM.eigenvalues j| ≤ R) (v : Fin m → ℝ) :
    lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec v) ≤ R * lamNorm lam v := by
  refine lamNorm_mulVec_le_of_toEuclideanLin_le hlam hR (fun w ↦ ?_) v
  let b := hM.eigenvectorBasis
  have hsq : ‖(symmProfile Δ2 lam).toEuclideanLin w‖ ^ 2 ≤ (R * ‖w‖) ^ 2 := by
    calc ‖(symmProfile Δ2 lam).toEuclideanLin w‖ ^ 2
        = ∑ j : Fin m, ‖b.repr ((symmProfile Δ2 lam).toEuclideanLin w) j‖ ^ 2 := by
          rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
      _ = ∑ j : Fin m, (hM.eigenvalues j * b.repr w j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [b.repr_apply_of_eigenbasis _ hM.toEuclideanLin_eigenvectorBasis,
            Real.norm_eq_abs, sq_abs]
          simp
      _ ≤ ∑ j : Fin m, R ^ 2 * ‖b.repr w j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [mul_pow, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_right
            ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (heig j) 2)) (sq_nonneg _)
      _ = (R * ‖w‖) ^ 2 := by
          rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, b.repr.norm_map, mul_pow]
  nlinarith [norm_nonneg ((symmProfile Δ2 lam).toEuclideanLin w), mul_nonneg hR (norm_nonneg w)]

/-! ### Fixed-Point Contraction and Lemma `lem:close-q` -/

/-- Fixed-point map component
$f_t(\beta, q) = \mathbb{E}[\tanh^2(\beta \eta \sqrt{(\Delta^2 \Lambda q)_t} + h)]$. -/
noncomputable def cavityFpStep {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (β h : ℝ) (q : Fin m → ℝ) (t : Fin m) : ℝ :=
  ∫ η, Real.tanh (β * η * Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec q t) + h) ^ 2
    ∂gaussianReal 0 1

private theorem mulVec_nonneg_of_mem_Icc {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) {lam : Fin m → ℝ} (hlam : ∀ s, 0 ≤ lam s)
    {q : Fin m → ℝ} (hq : q ∈ Set.Icc (0 : Fin m → ℝ) 1) (t : Fin m) :
    0 ≤ (Δ2 * Matrix.diagonal lam).mulVec q t := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg (mul_nonneg (hΔ2 t r) (hlam r)) (hq.1 r)

private theorem mulVec_le_one_of_mem_Icc {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) {lam : Fin m → ℝ} (hlam : ∀ s, 0 ≤ lam s)
    {q : Fin m → ℝ} (hq : q ∈ Set.Icc (0 : Fin m → ℝ) 1) (t : Fin m) :
    (Δ2 * Matrix.diagonal lam).mulVec q t ≤ (Δ2 * Matrix.diagonal lam).mulVec 1 t := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Pi.one_apply, mul_one]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hqr : q r ≤ 1 := hq.2 r
  exact (mul_le_mul_of_nonneg_left hqr (mul_nonneg (hΔ2 t r) (hlam r))).trans_eq (mul_one _)

private theorem cavityFpStep_eq_gaussianTanhSqExpect {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) {lam : Fin m → ℝ} (hlam : ∀ s, 0 ≤ lam s)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) {q : Fin m → ℝ} (hq : q ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (t : Fin m) :
    cavityFpStep Δ2 lam β h q t =
      gaussianTanhSqExpect (β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec q t) h := by
  have hmv := mulVec_nonneg_of_mem_Icc hΔ2 hlam hq t
  have hsqrt : Real.sqrt (β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec q t) =
      β * Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec q t) := by
    rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
  simp only [cavityFpStep, gaussianTanhSqExpect, tanhSq_apply, hsqrt]
  congr 1; ext η; ring_nf

private theorem cavityFpStep_eq_gaussianTanhSqScale {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (β h : ℝ) (q : Fin m → ℝ) (t : Fin m) :
    cavityFpStep Δ2 lam β h q t =
      gaussianTanhSqScale β (Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec q t)) h := by
  simp only [cavityFpStep, gaussianTanhSqScale, tanhSq_apply]
  congr 1; ext η; ring_nf

theorem cavityFpStep_mem_Icc {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (β h : ℝ) (q : Fin m → ℝ) :
    cavityFpStep Δ2 lam β h q ∈ Set.Icc (0 : Fin m → ℝ) 1 := by
  refine ⟨fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _, fun t ↦ ?_⟩
  calc cavityFpStep Δ2 lam β h q t
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const 1) (Filter.Eventually.of_forall fun _ ↦ tanhSq_le_one _)
    _ = 1 := by simp

/-- Lipschitz contraction bound in $q \in [0, 1]^m$ in the $\Lambda$-weighted norm under a
spectral bound $R$ on $\Lambda^{1/2} \Delta^2 \Lambda^{1/2}$. -/
theorem lamNorm_cavityFpStep_sub_le_of_spectral_bound {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    (hM : (symmProfile Δ2 lam).IsHermitian) {R : ℝ} (hR : 0 ≤ R)
    (heig : ∀ j : Fin m, |hM.eigenvalues j| ≤ R)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ)
    {q₁ q₂ : Fin m → ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : Fin m → ℝ) 1) :
    lamNorm lam (cavityFpStep Δ2 lam β h q₁ - cavityFpStep Δ2 lam β h q₂) ≤
      β ^ 2 * R * lamNorm lam (q₁ - q₂) := by
  have hlam0 : ∀ s, 0 ≤ lam s := fun s ↦ (hlam s).le
  have hcoord : ∀ t : Fin m,
      |(cavityFpStep Δ2 lam β h q₁ - cavityFpStep Δ2 lam β h q₂) t| ≤
        β ^ 2 * |(Δ2 * Matrix.diagonal lam).mulVec (q₁ - q₂) t| := by
    intro t
    rw [Pi.sub_apply, cavityFpStep_eq_gaussianTanhSqExpect hΔ2 hlam0 hβ h hq₁ t,
      cavityFpStep_eq_gaussianTanhSqExpect hΔ2 hlam0 hβ h hq₂ t]
    have ha₁ : 0 ≤ β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec q₁ t :=
      mul_nonneg (sq_nonneg β) (mulVec_nonneg_of_mem_Icc hΔ2 hlam0 hq₁ t)
    have ha₂ : 0 ≤ β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec q₂ t :=
      mul_nonneg (sq_nonneg β) (mulVec_nonneg_of_mem_Icc hΔ2 hlam0 hq₂ t)
    calc |gaussianTanhSqExpect (β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec q₁ t) h -
            gaussianTanhSqExpect (β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec q₂ t) h|
        ≤ |β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec q₁ t -
            β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec q₂ t| :=
          abs_gaussianTanhSqExpect_sub_le_left ha₁ ha₂ h
      _ = β ^ 2 * |(Δ2 * Matrix.diagonal lam).mulVec (q₁ - q₂) t| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg β), Matrix.mulVec_sub, Pi.sub_apply]
  calc lamNorm lam (cavityFpStep Δ2 lam β h q₁ - cavityFpStep Δ2 lam β h q₂)
      ≤ β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec (q₁ - q₂)) :=
        lamNorm_le_of_coord_le hlam0 (sq_nonneg β) hcoord
    _ ≤ β ^ 2 * (R * lamNorm lam (q₁ - q₂)) :=
        mul_le_mul_of_nonneg_left
          (lamNorm_mulVec_le_of_eigenvalues_le hlam hM hR heig (q₁ - q₂)) (sq_nonneg β)
    _ = β ^ 2 * R * lamNorm lam (q₁ - q₂) := by ring

private theorem ratio_sq_lt_one_fourth {βc α β : ℝ} (hβc : 0 < βc) (hα : 1 ≤ α) (hβ0 : 0 ≤ β)
    (hβ : β < βc / Real.sqrt (4 * α)) : (β / βc) ^ 2 < 1 / 4 := by
  have h4α : 0 < 4 * α := by linarith
  have hsqrt : 0 < Real.sqrt (4 * α) := Real.sqrt_pos.mpr h4α
  have hβ_mul : β * Real.sqrt (4 * α) < βc := (lt_div_iff₀ hsqrt).mp hβ
  have hβ_sq : β ^ 2 * (4 * α) < βc ^ 2 := by
    have hsq := pow_lt_pow_left₀ hβ_mul (mul_nonneg hβ0 hsqrt.le) (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt h4α.le] at hsq
  rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hβc) (by norm_num)]
  nlinarith [sq_nonneg β]

/-- High-temperature contraction with explicit constant $(\beta / \beta_c)^2 < 1 / 4$ whenever
$0 \le \beta < \beta_0 = \beta_c / \sqrt{4\alpha}$ ($\alpha \ge 1$). -/
theorem lamNorm_cavityFpStep_sub_le_highTemp {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    (hM : (symmProfile Δ2 lam).IsHermitian) {βc α β : ℝ}
    (hβc : 0 < βc) (hα : 1 ≤ α) (hβ0 : 0 ≤ β)
    (hβ : β < βc / Real.sqrt (4 * α))
    (heig : ∀ j : Fin m, |hM.eigenvalues j| ≤ βc⁻¹ ^ 2) (h : ℝ)
    {q₁ q₂ : Fin m → ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : Fin m → ℝ) 1) :
    (β / βc) ^ 2 < 1 / 4 ∧
      lamNorm lam (cavityFpStep Δ2 lam β h q₁ - cavityFpStep Δ2 lam β h q₂) ≤
        (β / βc) ^ 2 * lamNorm lam (q₁ - q₂) := by
  refine ⟨ratio_sq_lt_one_fourth hβc hα hβ0 hβ, ?_⟩
  have hcont := lamNorm_cavityFpStep_sub_le_of_spectral_bound hΔ2 hlam hM (sq_nonneg βc⁻¹)
    heig hβ0 h hq₁ hq₂
  convert hcont using 2
  ring

/-- Uniform Lipschitz continuity in $\beta \in [0, \beta_{\max}]$ in the $\Lambda$-weighted
norm with $N$-independent constant $2 \beta_{\max} \|\Delta^2 \Lambda \mathbf{1}\|_\Lambda$. -/
theorem lamNorm_cavityFpStep_sub_beta_le {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 ≤ lam s)
    {β₁ β₂ βMax : ℝ} (hβ₁ : β₁ ∈ Set.Icc 0 βMax) (hβ₂ : β₂ ∈ Set.Icc 0 βMax) (h : ℝ)
    {q : Fin m → ℝ} (hq : q ∈ Set.Icc (0 : Fin m → ℝ) 1) :
    lamNorm lam (cavityFpStep Δ2 lam β₁ h q - cavityFpStep Δ2 lam β₂ h q) ≤
      2 * βMax * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * |β₁ - β₂| := by
  have hβMax : 0 ≤ βMax := hβ₁.1.trans hβ₁.2
  have hcoord : ∀ t : Fin m,
      |(cavityFpStep Δ2 lam β₁ h q - cavityFpStep Δ2 lam β₂ h q) t| ≤
        (2 * βMax * |β₁ - β₂|) * |(Δ2 * Matrix.diagonal lam).mulVec 1 t| := by
    intro t
    rw [Pi.sub_apply, cavityFpStep_eq_gaussianTanhSqScale, cavityFpStep_eq_gaussianTanhSqScale]
    have hmv0 := mulVec_nonneg_of_mem_Icc hΔ2 hlam hq t
    have hmv1 : 0 ≤ (Δ2 * Matrix.diagonal lam).mulVec 1 t :=
      mulVec_nonneg_of_mem_Icc hΔ2 hlam ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩ t
    calc |gaussianTanhSqScale β₁ (Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec q t)) h -
            gaussianTanhSqScale β₂ (Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec q t)) h|
        ≤ 2 * βMax * Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec q t) ^ 2 * |β₁ - β₂| :=
          abs_gaussianTanhSqScale_sub_le_beta hβ₁ hβ₂ h
      _ = 2 * βMax * (Δ2 * Matrix.diagonal lam).mulVec q t * |β₁ - β₂| := by
          rw [Real.sq_sqrt hmv0]
      _ ≤ 2 * βMax * (Δ2 * Matrix.diagonal lam).mulVec 1 t * |β₁ - β₂| := by
          gcongr; exact mulVec_le_one_of_mem_Icc hΔ2 hlam hq t
      _ = (2 * βMax * |β₁ - β₂|) * |(Δ2 * Matrix.diagonal lam).mulVec 1 t| := by
          rw [abs_of_nonneg hmv1]; ring
  calc lamNorm lam (cavityFpStep Δ2 lam β₁ h q - cavityFpStep Δ2 lam β₂ h q)
      ≤ (2 * βMax * |β₁ - β₂|) * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) :=
        lamNorm_le_of_coord_le hlam (by positivity) hcoord
    _ = 2 * βMax * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * |β₁ - β₂| := by ring

/-- Cavity inverse-temperature perturbation bound: for $N \ge 2$ and $\beta \ge 0$,
$\beta_- = \beta \sqrt{(N - 1) / N}$ satisfies $0 \le \beta - \beta_- \le \beta / N$. -/
theorem cavityBeta_sub_le {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 2 ≤ N) :
    let β_minus := β * Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
    0 ≤ β_minus ∧ β_minus ≤ β ∧ 0 ≤ β - β_minus ∧ β - β_minus ≤ β / (N : ℝ) := by
  intro β_minus
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hfrac0 : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
  have hfrac1 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith)
  have hsqrt1 : Real.sqrt (((N : ℝ) - 1) / (N : ℝ)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have hβm1 : β_minus ≤ β := mul_le_of_le_one_right hβ hsqrt1
  have hdiff_sqrt : 1 - Real.sqrt (((N : ℝ) - 1) / (N : ℝ)) ≤ 1 / (N : ℝ) := by
    have hid : (1 - Real.sqrt (((N : ℝ) - 1) / (N : ℝ))) *
        (1 + Real.sqrt (((N : ℝ) - 1) / (N : ℝ))) = 1 / (N : ℝ) := by
      calc (1 - Real.sqrt (((N : ℝ) - 1) / (N : ℝ))) *
            (1 + Real.sqrt (((N : ℝ) - 1) / (N : ℝ)))
          = 1 - Real.sqrt (((N : ℝ) - 1) / (N : ℝ)) ^ 2 := by ring
        _ = 1 - ((N : ℝ) - 1) / (N : ℝ) := by rw [Real.sq_sqrt hfrac0]
        _ = 1 / (N : ℝ) := by field_simp; ring
    exact (le_mul_of_one_le_right (sub_nonneg.mpr hsqrt1)
      (by linarith [Real.sqrt_nonneg (((N : ℝ) - 1) / (N : ℝ))])).trans_eq hid
  refine ⟨mul_nonneg hβ (Real.sqrt_nonneg _), hβm1, sub_nonneg.mpr hβm1, ?_⟩
  calc β - β_minus
      = β * (1 - Real.sqrt (((N : ℝ) - 1) / (N : ℝ))) := by simp only [β_minus]; ring
    _ ≤ β * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdiff_sqrt hβ
    _ = β / (N : ℝ) := by ring

/-- Explicit-constant form of Lemma `lem:close-q`: in the high-temperature regime
$0 < \beta < \beta_0 = \beta_c / \sqrt{4\alpha}$, any fixed points $q, q_- \in [0, 1]^m$ at
$\beta$ and $\beta_- = \beta \sqrt{(N - 1) / N}$ ($N \ge 2$) satisfy
$\sum_s |q_s - (q_-)_s| \le C / N$ with an explicit $N$-independent constant $C \ge 0$. -/
theorem norm_fixedPoint_sub_cavity_le_explicit {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    (hM : (symmProfile Δ2 lam).IsHermitian) {βc α β : ℝ}
    (hβc : 0 < βc) (hα : 1 ≤ α) (hβ0 : 0 < β)
    (hβ : β < βc / Real.sqrt (4 * α))
    (heig : ∀ j : Fin m, |hM.eigenvalues j| ≤ βc⁻¹ ^ 2) (h : ℝ)
    {N : ℕ} (hN : 2 ≤ N)
    {q q_minus : Fin m → ℝ}
    (hq_mem : q ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (hqm_mem : q_minus ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (hq_fp : cavityFpStep Δ2 lam β h q = q)
    (hqm_fp : cavityFpStep Δ2 lam (β * Real.sqrt (((N : ℝ) - 1) / (N : ℝ))) h q_minus = q_minus) :
    ∑ s : Fin m, |q s - q_minus s| ≤
      (Real.sqrt (∑ s : Fin m, (lam s)⁻¹) *
        (2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) /
          (1 - (β / βc) ^ 2))) / (N : ℝ) := by
  have hlam0 : ∀ s, 0 ≤ lam s := fun s ↦ (hlam s).le
  set β_minus := β * Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
  obtain ⟨hβm0, hβm1, hdiff0, hdiff_le⟩ := cavityBeta_sub_le hβ0.le hN
  obtain ⟨hratio, hcont⟩ :=
    lamNorm_cavityFpStep_sub_le_highTemp hΔ2 hlam hM hβc hα hβ0.le hβ heig h hq_mem hqm_mem
  have h1mL : 0 < 1 - (β / βc) ^ 2 := by linarith
  have hbeta_lip := lamNorm_cavityFpStep_sub_beta_le hΔ2 hlam0
    (⟨hβ0.le, le_rfl⟩ : β ∈ Set.Icc 0 β) (⟨hβm0, hβm1⟩ : β_minus ∈ Set.Icc 0 β) h hqm_mem
  have hsplit : q - q_minus =
      (cavityFpStep Δ2 lam β h q - cavityFpStep Δ2 lam β h q_minus) +
        (cavityFpStep Δ2 lam β h q_minus - cavityFpStep Δ2 lam β_minus h q_minus) := by
    rw [hq_fp, hqm_fp]; ext s; simp
  have htri : lamNorm lam (q - q_minus) ≤
      (β / βc) ^ 2 * lamNorm lam (q - q_minus) +
        2 * β * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * (β - β_minus) := by
    calc lamNorm lam (q - q_minus)
        ≤ lamNorm lam (cavityFpStep Δ2 lam β h q - cavityFpStep Δ2 lam β h q_minus) +
            lamNorm lam
              (cavityFpStep Δ2 lam β h q_minus - cavityFpStep Δ2 lam β_minus h q_minus) :=
          hsplit ▸ lamNorm_triangle hlam0 _ _
      _ ≤ (β / βc) ^ 2 * lamNorm lam (q - q_minus) +
            2 * β * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * |β - β_minus| :=
          add_le_add hcont hbeta_lip
      _ = (β / βc) ^ 2 * lamNorm lam (q - q_minus) +
            2 * β * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * (β - β_minus) := by
          rw [abs_of_nonneg hdiff0]
  have hlam_norm_le : lamNorm lam (q - q_minus) ≤
      (2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) /
        (1 - (β / βc) ^ 2)) / (N : ℝ) := by
    have hcoeff0 : 0 ≤ 2 * β * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) :=
      mul_nonneg (mul_nonneg (by norm_num) hβ0.le) (lamNorm_nonneg _ _)
    have hmul : (1 - (β / βc) ^ 2) * lamNorm lam (q - q_minus) ≤
        2 * β * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * (β / (N : ℝ)) := by
      have h1 : (1 - (β / βc) ^ 2) * lamNorm lam (q - q_minus) ≤
          2 * β * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * (β - β_minus) := by
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hdiff_le hcoeff0)
    rw [div_div, le_div_iff₀ (mul_pos h1mL (by positivity))]
    calc lamNorm lam (q - q_minus) * ((1 - (β / βc) ^ 2) * (N : ℝ))
        = ((1 - (β / βc) ^ 2) * lamNorm lam (q - q_minus)) * (N : ℝ) := by ring
      _ ≤ (2 * β * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * (β / (N : ℝ))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg N)
      _ = 2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) := by
          have hN_ne : (N : ℝ) ≠ 0 := by positivity
          field_simp
  calc ∑ s : Fin m, |q s - q_minus s|
      ≤ Real.sqrt (∑ s : Fin m, (lam s)⁻¹) * lamNorm lam (q - q_minus) :=
        sum_abs_le_sqrt_sum_inv_mul_lamNorm hlam (q - q_minus)
    _ ≤ Real.sqrt (∑ s : Fin m, (lam s)⁻¹) *
          ((2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) /
            (1 - (β / βc) ^ 2)) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlam_norm_le (Real.sqrt_nonneg _)
    _ = (Real.sqrt (∑ s : Fin m, (lam s)⁻¹) *
          (2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) /
            (1 - (β / βc) ^ 2))) / (N : ℝ) := by ring

/-- Lemma `lem:close-q`: in the high-temperature regime $0 < \beta < \beta_0$, there exists an
$N$-independent constant $C \ge 0$ such that for all $N \ge 2$ and any fixed points
$q, q_- \in [0, 1]^m$ at $\beta$ and $\beta_- = \beta \sqrt{(N - 1) / N}$,
$\|q - q_-\|_1 \le C / N$. -/
theorem norm_fixedPoint_sub_cavity_le {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    (hM : (symmProfile Δ2 lam).IsHermitian) {βc α β : ℝ}
    (hβc : 0 < βc) (hα : 1 ≤ α) (hβ0 : 0 < β)
    (hβ : β < βc / Real.sqrt (4 * α))
    (heig : ∀ j : Fin m, |hM.eigenvalues j| ≤ βc⁻¹ ^ 2) (h : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ} (_hN : 2 ≤ N) {q q_minus : Fin m → ℝ},
        q ∈ Set.Icc (0 : Fin m → ℝ) 1 →
        q_minus ∈ Set.Icc (0 : Fin m → ℝ) 1 →
        cavityFpStep Δ2 lam β h q = q →
        cavityFpStep Δ2 lam (β * Real.sqrt (((N : ℝ) - 1) / (N : ℝ))) h q_minus = q_minus →
        ∑ s : Fin m, |q s - q_minus s| ≤ C / (N : ℝ) := by
  have h1mL : 0 < 1 - (β / βc) ^ 2 := by
    have := ratio_sq_lt_one_fourth hβc hα hβ0.le hβ
    linarith
  refine ⟨Real.sqrt (∑ s : Fin m, (lam s)⁻¹) *
      (2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) / (1 - (β / βc) ^ 2)),
    mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (mul_nonneg (by positivity) (lamNorm_nonneg _ _)) h1mL.le),
    fun {N} hN {q q_minus} hq hqm hq_fp hqm_fp ↦
      norm_fixedPoint_sub_cavity_le_explicit hΔ2 hlam hM hβc hα hβ0 hβ heig h hN hq hqm
        hq_fp hqm_fp⟩

/-! ### Bridge to `Model.lean` Fixed-Point System and Non-Vacuity Witness -/

/-- `cavityFpStep` coincides identically with `fpStep` from `Model.lean`. -/
theorem cavityFpStep_eq_fpStep {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (β h : ℝ) (q : Fin m → ℝ) :
    cavityFpStep Δ2 lam β h q = fpStep Δ2 lam β h q := by
  ext t; rfl

/-- `fpStep` maps `[0, 1]^m` into `[0, 1]^m`. -/
theorem fpStep_mem_Icc {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (β h : ℝ) (q : Fin m → ℝ) :
    fpStep Δ2 lam β h q ∈ Set.Icc (0 : Fin m → ℝ) 1 := by
  rw [← cavityFpStep_eq_fpStep]; exact cavityFpStep_mem_Icc Δ2 lam β h q

/-- `symmProfile Δ2 lam` coincides identically with `symmScaledMatrix Δ2 lam` from `Model.lean`. -/
theorem symmProfile_eq_symmScaledMatrix {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) :
    symmProfile Δ2 lam = symmScaledMatrix Δ2 lam := by
  ext s t; rfl

/-- Every eigenvalue of `symmProfile Δ2 lam` is bounded in absolute value by `βc Δ2 lam⁻¹ ^ 2`
(= `mskSpectralRadius Δ2 lam`). -/
theorem abs_eigenvalues_symmProfile_le_inv_sq_βc {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2_symm : Δ2.IsSymm)
    (lam : Fin m → ℝ) (j : Fin m) :
    |((symmProfile_isHermitian hΔ2_symm (lam := lam)).eigenvalues j)| ≤ (βc Δ2 lam)⁻¹ ^ 2 := by
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lam)
  let v := hM.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
  have heig_v : (symmProfile Δ2 lam).mulVec v.ofLp = hM.eigenvalues j • v.ofLp :=
    hM.mulVec_eigenvectorBasis j
  have hop := Matrix.l2_opNorm_mulVec (symmProfile Δ2 lam) v
  rw [hv_norm, mul_one, heig_v] at hop
  have hnorm_smul :
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (hM.eigenvalues j • v.ofLp)‖ = |hM.eigenvalues j| := by
    change ‖hM.eigenvalues j • v‖ = |hM.eigenvalues j|
    rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
  have hρ_nonneg : 0 ≤ mskSpectralRadius Δ2 lam :=
    mskSpectralRadius_nonneg Δ2 lam
  have hβc_eq : βc Δ2 lam = (Real.sqrt (mskSpectralRadius Δ2 lam))⁻¹ := rfl
  have hinv_sq : (βc Δ2 lam)⁻¹ ^ 2 = mskSpectralRadius Δ2 lam := by
    rw [hβc_eq, inv_inv, Real.sq_sqrt hρ_nonneg]
  rw [hinv_sq, mskSpectralRadius_def, ← symmProfile_eq_symmScaledMatrix]
  linarith

private lemma tendsto_lamNorm_zero_iff {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    {u : ℕ → Fin m → ℝ} {q : Fin m → ℝ} :
    Filter.Tendsto (fun n ↦ lamNorm lam (u n - q)) Filter.atTop (nhds 0) ↔
      ∀ s : Fin m, Filter.Tendsto (fun n ↦ u n s) Filter.atTop (nhds (q s)) := by
  constructor
  · intro h s
    have hle : ∀ n, |u n s - q s| ≤
        Real.sqrt (∑ t : Fin m, (lam t)⁻¹) * lamNorm lam (u n - q) := fun n ↦
      (Finset.single_le_sum (f := fun t ↦ |(u n - q) t|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ s)).trans (sum_abs_le_sqrt_sum_inv_mul_lamNorm hlam (u n - q))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hle n) ?_
    simpa using (tendsto_const_nhds.mul h)
  · intro h
    have hcont_norm : Continuous (fun v : Fin m → ℝ ↦ lamNorm lam v) := by
      dsimp only [lamNorm, lamWeightedSq]; fun_prop
    have hsub_tendsto : Filter.Tendsto (fun n ↦ u n - q) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pi_nhds.mpr h).sub (tendsto_const_nhds (x := q))
    have h0 : lamNorm lam 0 = 0 := by simp [lamNorm, lamWeightedSq]
    have hcomp := hcont_norm.continuousAt.tendsto.comp hsub_tendsto
    rwa [h0] at hcomp

/-- Existence and uniqueness of the fixed point `q ∈ [0, 1]^m` of `fpStep` in the high-temperature
regime `0 ≤ β < β₀ Δ2 lam` (`\eqref{syseq}`). -/
theorem existsUnique_fpStep_Icc {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam) (h : ℝ) :
    ∃! q : Fin m → ℝ, q ∈ Set.Icc (0 : Fin m → ℝ) 1 ∧ fpStep Δ2 lam β h q = q := by
  have hα : 1 ≤ indefiniteIndicator Δ2 := one_le_indefiniteIndicator Δ2
  have hβc_pos : 0 < βc Δ2 lam := by
    by_contra hle; push Not at hle
    have h4α : 0 < Real.sqrt (4 * indefiniteIndicator Δ2) := Real.sqrt_pos.mpr (by linarith)
    have : β₀ Δ2 lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle h4α.le
    linarith
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lam)
  have heig : ∀ j : Fin m, |hM.eigenvalues j| ≤ (βc Δ2 lam)⁻¹ ^ 2 :=
    abs_eigenvalues_symmProfile_le_inv_sq_βc hΔ2_symm lam
  set L : ℝ := (β / βc Δ2 lam) ^ 2
  have hL_nonneg : 0 ≤ L := sq_nonneg _
  have hL_lt : L < 1 / 4 := (lamNorm_cavityFpStep_sub_le_highTemp hΔ2 hlam hM hβc_pos hα hβ0
    hβ heig h (q₁ := 0) (q₂ := 0)
    ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩ ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩).1
  have hL_lt_one : L < 1 := by linarith
  have hcont : ∀ {q₁ q₂ : Fin m → ℝ}, q₁ ∈ Set.Icc (0 : Fin m → ℝ) 1 →
      q₂ ∈ Set.Icc (0 : Fin m → ℝ) 1 →
      lamNorm lam (fpStep Δ2 lam β h q₁ - fpStep Δ2 lam β h q₂) ≤ L * lamNorm lam (q₁ - q₂) := by
    intro q₁ q₂ hq₁ hq₂
    rw [← cavityFpStep_eq_fpStep, ← cavityFpStep_eq_fpStep]
    exact (lamNorm_cavityFpStep_sub_le_highTemp hΔ2 hlam hM hβc_pos hα hβ0 hβ heig h hq₁ hq₂).2
  let u : ℕ → Fin m → ℝ := fun n ↦ (fpStep Δ2 lam β h)^[n] 0
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (0 : Fin m → ℝ) 1 := by
    intro n; induction n with
    | zero => exact ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
    | succ n ih =>
      simp only [u, Function.iterate_succ_apply']
      exact fpStep_mem_Icc Δ2 lam β h (u n)
  have hu_step : ∀ n : ℕ, lamNorm lam (u (n + 1) - u n) ≤ lamNorm lam (u 1 - u 0) * L ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hsucc :
          u (n + 2) - u (n + 1) = fpStep Δ2 lam β h (u (n + 1)) - fpStep Δ2 lam β h (u n) := by
        simp only [u, Function.iterate_succ_apply']
      calc lamNorm lam (u (n + 2) - u (n + 1))
          ≤ L * lamNorm lam (u (n + 1) - u n) := hsucc ▸ hcont (hu_mem (n + 1)) (hu_mem n)
        _ ≤ L * (lamNorm lam (u 1 - u 0) * L ^ n) := mul_le_mul_of_nonneg_left ih hL_nonneg
        _ = lamNorm lam (u 1 - u 0) * L ^ (n + 1) := by rw [pow_succ]; ring
  set C₀ : ℝ := Real.sqrt (∑ t : Fin m, (lam t)⁻¹) * lamNorm lam (u 1 - u 0)
  have hu_cauchy : ∀ s : Fin m, CauchySeq (fun n ↦ u n s) := by
    intro s
    refine cauchySeq_of_le_geometric L C₀ hL_lt_one fun n ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    calc |u (n + 1) s - u n s|
        ≤ Real.sqrt (∑ t : Fin m, (lam t)⁻¹) * lamNorm lam (u (n + 1) - u n) :=
          (Finset.single_le_sum (f := fun t ↦ |(u (n + 1) - u n) t|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ s)).trans (sum_abs_le_sqrt_sum_inv_mul_lamNorm hlam _)
      _ ≤ Real.sqrt (∑ t : Fin m, (lam t)⁻¹) * (lamNorm lam (u 1 - u 0) * L ^ n) :=
          mul_le_mul_of_nonneg_left (hu_step n) (Real.sqrt_nonneg _)
      _ = C₀ * L ^ n := by dsimp [C₀]; ring
  let qStar : Fin m → ℝ := fun s ↦ Classical.choose (cauchySeq_tendsto_of_complete (hu_cauchy s))
  have hqStar_tendsto : ∀ s : Fin m, Filter.Tendsto (fun n ↦ u n s) Filter.atTop (nhds (qStar s)) :=
    fun s ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hu_cauchy s))
  have hqStar_mem : qStar ∈ Set.Icc (0 : Fin m → ℝ) 1 := by
    refine ⟨fun s ↦ ge_of_tendsto' (hqStar_tendsto s) fun n ↦ (hu_mem n).1 s,
      fun s ↦ le_of_tendsto' (hqStar_tendsto s) fun n ↦ (hu_mem n).2 s⟩
  have hqStar_fp : fpStep Δ2 lam β h qStar = qStar := by
    have h1 : Filter.Tendsto (fun n ↦ lamNorm lam (u n - qStar)) Filter.atTop (nhds 0) :=
      (tendsto_lamNorm_zero_iff hlam).mpr hqStar_tendsto
    have h2 : Filter.Tendsto (fun n ↦ lamNorm lam (u (n + 1) - fpStep Δ2 lam β h qStar))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (g := fun n ↦ L * lamNorm lam (u n - qStar))
        (fun _ ↦ lamNorm_nonneg _ _) (fun n ↦ ?_) (by simpa using (tendsto_const_nhds.mul h1))
      have hsn : u (n + 1) = fpStep Δ2 lam β h (u n) := by
        simp only [u, Function.iterate_succ_apply']
      rw [hsn]; exact hcont (hu_mem n) hqStar_mem
    have h3 : ∀ s : Fin m, Filter.Tendsto (fun n ↦ u (n + 1) s) Filter.atTop
        (nhds (fpStep Δ2 lam β h qStar s)) := (tendsto_lamNorm_zero_iff hlam).mp h2
    ext s
    exact tendsto_nhds_unique (h3 s) ((hqStar_tendsto s).comp (Filter.tendsto_add_atTop_nat 1))
  refine ⟨qStar, ⟨hqStar_mem, hqStar_fp⟩, fun q ⟨hq_mem, hq_fp⟩ ↦ ?_⟩
  have hle : lamNorm lam (q - qStar) ≤ L * lamNorm lam (q - qStar) := by
    calc lamNorm lam (q - qStar)
        = lamNorm lam (fpStep Δ2 lam β h q - fpStep Δ2 lam β h qStar) := by rw [hq_fp, hqStar_fp]
      _ ≤ L * lamNorm lam (q - qStar) := hcont hq_mem hqStar_mem
  have hzero : lamNorm lam (q - qStar) = 0 :=
    le_antisymm (by nlinarith [lamNorm_nonneg lam (q - qStar)]) (lamNorm_nonneg lam _)
  have hsum_le : ∑ s : Fin m, |(q - qStar) s| ≤ 0 :=
    (sum_abs_le_sqrt_sum_inv_mul_lamNorm hlam (q - qStar)).trans (by rw [hzero, mul_zero])
  have hsum_eq : ∑ s : Fin m, |(q - qStar) s| = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  ext s
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum_eq
    s (Finset.mem_univ s)
  exact sub_eq_zero.mp (abs_eq_zero.mp hs)

/-- The canonical fixed point $\mathbf{q} \in [0, 1]^m$ solving `fpStep Δ2 lam β h q = q` in the
high-temperature regime $0 \le \beta < \beta_0(\Delta^2, \lambda)$ (`\eqref{syseq}`). -/
noncomputable def mskFixedPoint {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (β h : ℝ) : Fin m → ℝ :=
  @Classical.epsilon (Fin m → ℝ) ⟨0⟩
    fun q ↦ q ∈ Set.Icc (0 : Fin m → ℝ) 1 ∧ fpStep Δ2 lam β h q = q

/-- `mskFixedPoint` belongs to `[0, 1]^m` and satisfies `fpStep Δ2 lam β h q = q` for
$0 \le \beta < \beta_0(\Delta^2, \lambda)$. -/
theorem mskFixedPoint_spec {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam) (h : ℝ) :
    mskFixedPoint Δ2 lam β h ∈ Set.Icc (0 : Fin m → ℝ) 1 ∧
      fpStep Δ2 lam β h (mskFixedPoint Δ2 lam β h) = mskFixedPoint Δ2 lam β h := by
  obtain ⟨q, hq, _⟩ := existsUnique_fpStep_Icc hΔ2 hΔ2_symm hlam hβ0 hβ h
  exact @Classical.epsilon_spec (Fin m → ℝ)
    (fun q ↦ q ∈ Set.Icc (0 : Fin m → ℝ) 1 ∧ fpStep Δ2 lam β h q = q) ⟨q, hq⟩

/-- Any fixed point `q ∈ [0, 1]^m` of `fpStep` in the high-temperature regime equals
`mskFixedPoint`. -/
theorem eq_mskFixedPoint_of_fpStep {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam) (h : ℝ)
    {q : Fin m → ℝ} (hq_mem : q ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (hq_fp : fpStep Δ2 lam β h q = q) :
    q = mskFixedPoint Δ2 lam β h := by
  obtain ⟨q₀, _, huniq⟩ := existsUnique_fpStep_Icc hΔ2 hΔ2_symm hlam hβ0 hβ h
  have hspec := mskFixedPoint_spec hΔ2 hΔ2_symm hlam hβ0 hβ h
  exact (huniq q ⟨hq_mem, hq_fp⟩).trans (huniq (mskFixedPoint Δ2 lam β h) hspec).symm

/-- **Non-vacuity witness for indefinite MSK models**: the $2$-species bipartite model with
$\Delta^2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $\lambda = (1/2, 1/2)$, and
$\beta = 1/4$ simultaneously satisfies all standing hypotheses of the paper (non-negative symmetric
$\Delta^2$, $\neg \Delta^2.\mathrm{PosSemidef}$, $\alpha(\Delta^2) = 2$, $\lambda_s > 0$,
$\sum_s \lambda_s = 1$, and $0 < \beta < \beta_0(\Delta^2, \lambda) = 1/2$). -/
theorem exists_nonvacuous_indefinite_msk :
    ∃ (Δ2 : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (β : ℝ),
      IsSpeciesWeights lam ∧
      (∀ s t, 0 ≤ Δ2 s t) ∧
      Δ2.IsSymm ∧
      ¬ Δ2.PosSemidef ∧
      indefiniteIndicator Δ2 = 2 ∧
      0 < β ∧
      β < β₀ Δ2 lam := by
  refine ⟨bipartiteDelta2 1, fun _ ↦ (1 / 2 : ℝ), (1 / 4 : ℝ), ?_, ?_,
    bipartiteDelta2_isSymm 1, not_bipartiteDelta2_posSemidef zero_lt_one,
    indefiniteIndicator_eq_two_of_not_posSemidef (not_bipartiteDelta2_posSemidef zero_lt_one),
    by norm_num, ?_⟩
  · exact ⟨le_rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩
  · intro s t; simp only [bipartiteDelta2_apply]; split_ifs <;> norm_num
  · have hρ : mskSpectralRadius (bipartiteDelta2 1) (fun _ ↦ (1 / 2 : ℝ)) = 1 / 2 := by
      rw [bipartite_mskSpectralRadius zero_le_one (by norm_num)]
      have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    have hα : indefiniteIndicator (bipartiteDelta2 1) = 2 :=
      indefiniteIndicator_eq_two_of_not_posSemidef (not_bipartiteDelta2_posSemidef zero_lt_one)
    rw [β₀_def, βc_def, hρ, hα]
    have hsqrt_half : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one 2, Real.sqrt_one, one_div, inv_inv]
    have hsqrt8 : Real.sqrt (4 * 2) = 2 * Real.sqrt 2 := by
      rw [show (4 * 2 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt_half, hsqrt8]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1_lt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

end Papers.arxiv_2308_09099
