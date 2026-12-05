module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v1), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2301_03229.HessianRateEquiv
public import Papers.arxiv_2301_03229.Model
public import Papers.arxiv_2301_03229.ScoreCLT
public import Papers.arxiv_2301_03229.SmoothHessian
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2301_03229.SmoothApprox
import Papers.arxiv_2301_03229.SmoothRateEquiv
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Normality of 2D Sinusoidal LAD Estimators

Formalization in Lean 4 with standard axioms of Theorems 2 and 4 of `arXiv:2301.03229v1`,
establishing joint asymptotic normality of the rate-scaled Least Absolute Deviation (LAD)
estimators for single-component ($p = 1$) and multi-component ($p \ge 1$) 2-dimensional
sinusoidal models as $\min\{T, S\} \to \infty$.

## Main declarations

* `theorem_4_asymptotic_normality_multi`: joint asymptotic normality of `rateScale T S (align(θ_hat)
  - θ₀)` toward $\mathcal{N}_{4p}(0, (4 g(0)^2)^{-1} \Sigma(\theta_0)^{-1})$ along
  `atTop ×ˢ atTop` (`SC_ANmultiple.tex`, `\label{theorem:4}`).
* `theorem_4_asymptotic_normality_multi_of_aligned`: pre-aligned specialization when
  `alignPerm θ₀ (θ_hat T S ω) = 1`.
* `theorem_2_asymptotic_normality_one`: single-component ($p = 1$) specialization for
  $(\sqrt{TS}(\hat{A}_{T,S} - A^0), \sqrt{TS}(\hat{B}_{T,S} - B^0),
  T^{3/2}S^{1/2}(\hat{\lambda}_{T,S} - \lambda^0), S^{3/2}T^{1/2}(\hat{\mu}_{T,S} - \mu^0))$
  toward $\mathcal{N}_4(0, (4 g(0)^2)^{-1} \Sigma(A^0, B^0)^{-1})$ (`SC_AN.tex`,
  `\label{theorem:2}`).

## Source correspondence

* `SC_AN.tex` (`\label{theorem:2}`), `SC_ANmultiple.tex` (`\label{theorem:4}`), and `appendix.tex`
  (`\label{Appendix:2}`, Eq. `(13)`–`(18)` and L257–273): all declarations above.

## Regularity notes

* `SC_AN.tex` (`\label{theorem:2}`) and `SC_ANmultiple.tex` (`\label{theorem:4}`) tacitly require
  $g(0) > 0$, nonvanishing component amplitudes $(A_k^0, B_k^0) \neq (0, 0)$, pairwise distinct
  frequencies $(\lambda_m^0, \mu_m^0) \neq (\lambda_n^0, \mu_n^0)$ for $p > 1$, and component
  block alignment modulo $S_p$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2301_03229

private lemma observedSignal_eq {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (t s : ℕ) (ω : Ω) : observedSignal θ₀ ε t s ω = sinusoidSignal θ₀ t s + ε (t, s) ω := rfl

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cont_paramCoord {p : ℕ} (x : Fin p × Fin 4) : Continuous (fun θ : Param p ↦ θ x) :=
  PiLp.continuous_apply 2 (fun _ : Fin p × Fin 4 ↦ ℝ) x

private lemma cont_phase {p : ℕ} (k : Fin p) (t s : ℕ) :
    Continuous (fun θ : Param p ↦ freqL θ k * t + freqM θ k * s) :=
  ((cont_paramCoord (k, 2)).mul continuous_const).add
    ((cont_paramCoord (k, 3)).mul continuous_const)

private lemma cont_signalPartial {p : ℕ} (x : Fin p × Fin 4) (t s : ℕ) :
    Continuous (fun θ : Param p ↦ signalPartial θ x t s) := by
  obtain ⟨k, j⟩ := x
  fin_cases j <;>
    simp only [signalPartial_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact continuous_const.mul (Real.continuous_cos.comp (cont_phase k t s))
  · exact continuous_const.mul (Real.continuous_sin.comp (cont_phase k t s))
  · exact continuous_const.mul
      (((cont_paramCoord (k, 0)).neg.mul (Real.continuous_sin.comp (cont_phase k t s))).add
        ((cont_paramCoord (k, 1)).mul (Real.continuous_cos.comp (cont_phase k t s))))
  · exact continuous_const.mul
      (((cont_paramCoord (k, 0)).neg.mul (Real.continuous_sin.comp (cont_phase k t s))).add
        ((cont_paramCoord (k, 1)).mul (Real.continuous_cos.comp (cont_phase k t s))))

private lemma cont_signalSecondPartial {p : ℕ} (x₁ x₂ : Fin p × Fin 4) (t s : ℕ) :
    Continuous (fun θ : Param p ↦ signalSecondPartial θ x₁ x₂ t s) := by
  obtain ⟨k₁, j₁⟩ := x₁; obtain ⟨k₂, j₂⟩ := x₂
  by_cases hk : k₁ = k₂
  · subst hk
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [signalSecondPartial_def, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (Real.continuous_sin.comp (cont_phase k₁ t s)).neg
    · exact continuous_const.mul (Real.continuous_sin.comp (cont_phase k₁ t s)).neg
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (Real.continuous_cos.comp (cont_phase k₁ t s))
    · exact continuous_const.mul (Real.continuous_cos.comp (cont_phase k₁ t s))
    · exact continuous_const.mul (Real.continuous_sin.comp (cont_phase k₁ t s)).neg
    · exact continuous_const.mul (Real.continuous_cos.comp (cont_phase k₁ t s))
    · exact continuous_const.mul
        (((cont_paramCoord (k₁, 0)).neg.mul (Real.continuous_cos.comp (cont_phase k₁ t s))).sub
          ((cont_paramCoord (k₁, 1)).mul (Real.continuous_sin.comp (cont_phase k₁ t s))))
    · exact continuous_const.mul
        (((cont_paramCoord (k₁, 0)).neg.mul (Real.continuous_cos.comp (cont_phase k₁ t s))).sub
          ((cont_paramCoord (k₁, 1)).mul (Real.continuous_sin.comp (cont_phase k₁ t s))))
    · exact continuous_const.mul (Real.continuous_sin.comp (cont_phase k₁ t s)).neg
    · exact continuous_const.mul (Real.continuous_cos.comp (cont_phase k₁ t s))
    · exact continuous_const.mul
        (((cont_paramCoord (k₁, 0)).neg.mul (Real.continuous_cos.comp (cont_phase k₁ t s))).sub
          ((cont_paramCoord (k₁, 1)).mul (Real.continuous_sin.comp (cont_phase k₁ t s))))
    · exact continuous_const.mul
        (((cont_paramCoord (k₁, 0)).neg.mul (Real.continuous_cos.comp (cont_phase k₁ t s))).sub
          ((cont_paramCoord (k₁, 1)).mul (Real.continuous_sin.comp (cont_phase k₁ t s))))
  · simp only [signalSecondPartial_def, hk, ↓reduceIte]; exact continuous_const

private lemma cont_rescaledSmoothHessian_entry {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω) (x₁ x₂ : Fin p × Fin 4) :
    Continuous (fun θ : Param p ↦ rescaledSmoothHessian y T S ω θ x₁ x₂) := by
  have hβ : 0 < smoothRate T S := smoothRate_pos hT hS
  have hd1 : Continuous (smoothAbsDeriv (smoothRate T S)) :=
    Differentiable.continuous fun z ↦ (hasDerivAt_smoothAbsDeriv hβ z).differentiableAt
  have hd2 : Continuous (smoothAbsDeriv2 (smoothRate T S)) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
  simp only [rescaledSmoothHessian_apply, smoothLADHessian_apply]
  refine continuous_const.mul (continuous_const.mul
    (cont_finset_sum _ _ fun t _ ↦ cont_finset_sum _ _ fun s _ ↦ ?_))
  have hres : Continuous (fun θ : Param p ↦ y t s ω - sinusoidSignal θ t s) :=
    continuous_const.sub (continuous_sinusoidSignal t s)
  exact ((hd2.comp hres).mul ((cont_signalPartial x₁ t s).mul (cont_signalPartial x₂ t s))).sub
    ((hd1.comp hres).mul (cont_signalSecondPartial x₁ x₂ t s))

private lemma rescaledSmoothScore_eq_neg_mulVec_integral_hessian {p : ℕ} {Ω : Type*}
    {y : ℕ → ℕ → Ω → ℝ} {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω) (θ₀ θ' : Param p)
    (hstat : smoothLADGrad y T S ω θ' = 0) :
    let H_bar : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := Matrix.of fun x₁ x₂ ↦
      ∫ u in (0 : ℝ)..1, rescaledSmoothHessian y T S ω (θ₀ + u • (θ' - θ₀)) x₁ x₂
    rescaledSmoothScore y T S ω θ₀ =
      WithLp.toLp 2 (-(H_bar *ᵥ (rateScale T S (θ' - θ₀) : Fin p × Fin 4 → ℝ))) := by
  intro H_bar
  ext x₁
  have hgrad := rescaledSmoothGrad_sub_eq_integral_hessian y hT hS ω θ₀ θ' x₁
  rw [hstat, PiLp.zero_apply, zero_sub, mul_neg] at hgrad
  have hscore_eq : rescaledSmoothScore y T S ω θ₀ x₁ =
      ((T * S : ℝ) * invRateFactor T S x₁.2) * smoothLADGrad y T S ω θ₀ x₁ := by
    rw [rescaledSmoothScore_apply]; ring
  have hcont_line : Continuous (fun u : ℝ ↦ θ₀ + u • (θ' - θ₀)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint : ∀ x₂ : Fin p × Fin 4, IntervalIntegrable
      (fun u : ℝ ↦ rescaledSmoothHessian y T S ω (θ₀ + u • (θ' - θ₀)) x₁ x₂ *
        rateScale T S (θ' - θ₀) x₂) volume 0 1 := fun x₂ ↦
    ((cont_rescaledSmoothHessian_entry y hT hS ω x₁ x₂).comp hcont_line |>.mul
      continuous_const).intervalIntegrable 0 1
  have hsum_int :
      (∫ u in (0 : ℝ)..1, ∑ x₂ : Fin p × Fin 4,
        rescaledSmoothHessian y T S ω (θ₀ + u • (θ' - θ₀)) x₁ x₂ *
          rateScale T S (θ' - θ₀) x₂) =
      ∑ x₂ : Fin p × Fin 4,
        (∫ u in (0 : ℝ)..1, rescaledSmoothHessian y T S ω (θ₀ + u • (θ' - θ₀)) x₁ x₂) *
          rateScale T S (θ' - θ₀) x₂ := by
    rw [intervalIntegral.integral_finsetSum fun x₂ _ ↦ hint x₂]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    exact intervalIntegral.integral_mul_const _ _
  have hneg : rescaledSmoothScore y T S ω θ₀ x₁ =
      -(∑ x₂ : Fin p × Fin 4,
        (∫ u in (0 : ℝ)..1, rescaledSmoothHessian y T S ω (θ₀ + u • (θ' - θ₀)) x₁ x₂) *
          rateScale T S (θ' - θ₀) x₂) := by
    rw [hscore_eq, ← hsum_int, ← hgrad, neg_neg]
  simpa [H_bar, Matrix.mulVec, dotProduct] using hneg

private lemma norm_matrix_mulVec_le_sum_abs_mul_norm {p : ℕ}
    (M : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ) (v : Param p) :
    ‖(WithLp.toLp 2 (M *ᵥ (v : Fin p × Fin 4 → ℝ)) : Param p)‖ ≤
      (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |M x₁ x₂|) * ‖v‖ := by
  have hcoord : ∀ x₁ : Fin p × Fin 4,
      |(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁| ≤
        (∑ x₂ : Fin p × Fin 4, |M x₁ x₂|) * ‖v‖ := fun x₁ ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₂ _ ↦ ?_)
    rw [abs_mul]
    have hv : |v x₂| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x₂
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have hsum_abs : ‖(WithLp.toLp 2 (M *ᵥ (v : Fin p × Fin 4 → ℝ)) : Param p)‖ ≤
      ∑ x₁ : Fin p × Fin 4, |(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁| := by
    have hsq : ∑ x₁ : Fin p × Fin 4, |(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁| ^ 2 ≤
        (∑ x₁ : Fin p × Fin 4, |(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    rw [EuclideanSpace.norm_eq]
    have hsq' : ∑ x₁ : Fin p × Fin 4, ‖(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁‖ ^ 2 ≤
        (∑ x₁ : Fin p × Fin 4, |(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁|) ^ 2 := by
      simpa [Real.norm_eq_abs] using hsq
    calc Real.sqrt (∑ x₁, ‖(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁‖ ^ 2)
        ≤ Real.sqrt ((∑ x₁, |(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁|) ^ 2) := Real.sqrt_le_sqrt hsq'
      _ = ∑ x₁, |(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁| :=
          Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  calc ‖(WithLp.toLp 2 (M *ᵥ (v : Fin p × Fin 4 → ℝ)) : Param p)‖
      ≤ ∑ x₁, |(M *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁| := hsum_abs
    _ ≤ ∑ x₁, (∑ x₂, |M x₁ x₂|) * ‖v‖ := Finset.sum_le_sum fun x₁ _ ↦ hcoord x₁
    _ = (∑ x₁, ∑ x₂, |M x₁ x₂|) * ‖v‖ := by rw [Finset.sum_mul]

private lemma norm_matrix_toEuclideanLin_le {p : ℕ}
    (M : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ) (v : Param p) :
    ‖M.toEuclideanLin v‖ ≤ (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |M x₁ x₂|) * ‖v‖ := by
  have h : M.toEuclideanLin v = WithLp.toLp 2 (M *ᵥ (v : Fin p × Fin 4 → ℝ)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [h]
  exact norm_matrix_mulVec_le_sum_abs_mul_norm M v

private lemma abs_sum_prod_le_norm_sq {p : ℕ} (M : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ)
    (v : Param p) :
    |∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (M x₁ x₂ * v x₂)| ≤
      (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |M x₁ x₂|) * ‖v‖ ^ 2 := by
  calc |∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (M x₁ x₂ * v x₂)|
      ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |v x₁ * (M x₁ x₂ * v x₂)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₁ _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |M x₁ x₂| * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ ?_
        have h1 : |v x₁| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x₁
        have h2 : |v x₂| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x₂
        rw [abs_mul, abs_mul]
        calc |v x₁| * (|M x₁ x₂| * |v x₂|)
            = |M x₁ x₂| * (|v x₁| * |v x₂|) := by ring
          _ ≤ |M x₁ x₂| * (‖v‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
                (abs_nonneg _)
          _ = |M x₁ x₂| * ‖v‖ ^ 2 := by ring
    _ = (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |M x₁ x₂|) * ‖v‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]

private lemma measurable_smoothLADGrad {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s)) (T S : ℕ)
    {θ : Ω → Param p} (hθ : Measurable θ) :
    Measurable (fun ω ↦ smoothLADGrad y T S ω (θ ω)) := by
  refine (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous
    |>.measurable.comp (measurable_pi_iff.mpr fun x ↦ ?_)
  have hmeas_d1 : Measurable (smoothAbsDeriv (smoothRate T S)) := by
    have h1 : MeasurableSet {z : ℝ | |z| ≤ (smoothRate T S)⁻¹} :=
      (isClosed_le continuous_abs continuous_const).measurableSet
    have h2 : MeasurableSet {z : ℝ | (0 : ℝ) < z} :=
      (isOpen_lt continuous_const continuous_id).measurableSet
    have hf1 : Measurable (fun z : ℝ ↦ (-(smoothRate T S) ^ 2 * |z| + 2 * smoothRate T S) * z) := by
      fun_prop
    exact Measurable.ite h1 hf1 (Measurable.ite h2 measurable_const measurable_const)
  have hsum : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal (θ ω) t s) *
        signalPartial (θ ω) x t s) := by
    refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦ ?_
    exact (hmeas_d1.comp ((hy t s).sub ((continuous_sinusoidSignal t s).measurable.comp hθ))).mul
      ((cont_signalPartial x t s).measurable.comp hθ)
  simpa only [smoothLADGrad_apply] using hsum.const_mul (-((T * S : ℝ)⁻¹))

private lemma measurable_rateScale_diff {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (T S : ℕ) {θ₁ : Ω → Param p} (hθ₁ : Measurable θ₁) (θ₀ : Param p) :
    Measurable (fun ω ↦ rateScale T S (θ₁ ω - θ₀)) := by
  have hcont : Continuous (fun v : Param p ↦ rateScale T S v) := by
    change Continuous (fun v : Param p ↦
      (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm
        (fun x ↦ rateFactor T S x.2 * v x))
    refine (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous
      |>.comp (continuous_pi fun x ↦ continuous_const.mul (PiLp.continuous_apply 2 _ x))
  exact hcont.measurable.comp (hθ₁.sub_const θ₀)

private lemma matrix_mul_inv_smul {p : ℕ} (S₀ : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ)
    (hpd : S₀.PosDef) {a : ℝ} (ha : a ≠ 0) :
    (a • S₀) * ((a ^ 2)⁻¹ • S₀⁻¹) * (a • S₀).transpose = S₀ := by
  have hsym : S₀ᵀ = S₀ := hpd.isHermitian.eq
  have hunit : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp hpd.isUnit
  calc (a • S₀) * ((a ^ 2)⁻¹ • S₀⁻¹) * (a • S₀).transpose
      = (a • ((a ^ 2)⁻¹ • ((S₀ * S₀⁻¹) * (a • S₀ᵀ)))) := by
        simp [Matrix.transpose_smul, Matrix.mul_assoc]
    _ = (a * (a * (a ^ 2)⁻¹)) • S₀ := by
        rw [Matrix.mul_nonsing_inv S₀ hunit, Matrix.one_mul, hsym, smul_smul, smul_smul]
        congr 1; ring
    _ = S₀ := by
        rw [show a * (a * (a ^ 2)⁻¹) = 1 by field_simp [ha], one_smul]

private lemma inv_smul_mul_smul {p : ℕ} (S₀ : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ)
    (hpd : S₀.PosDef) {a : ℝ} (ha : a ≠ 0) :
    (a⁻¹ • S₀⁻¹) * (a • S₀) = 1 := by
  have hunit : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp hpd.isUnit
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hunit, smul_smul,
    inv_mul_cancel₀ ha, one_smul]

private lemma linear_score_clt {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Set ℝ} {θ₀ : Param p} (hint : IsInteriorParam K θ₀)
    (hid : IsIdentifiableMultiParam θ₀) {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) (hg0 : 0 < g 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → Param p}
    (hZ : HasLaw Z (multivariateGaussian 0 ((4 * g 0 ^ 2)⁻¹ • (infoMatrix θ₀)⁻¹)) P') :
    TendstoInDistribution
      (fun q : ℕ × ℕ ↦ fun ω ↦
        ((2 * g 0)⁻¹ • (infoMatrix θ₀)⁻¹).toEuclideanLin
          (-rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀))
      (atTop ×ˢ atTop) Z (fun _ ↦ P) P' := by
  let S₀ : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := infoMatrix θ₀
  have hpd : S₀.PosDef := posDef_infoMatrix hid.1
  have hpsd_inv : ((4 * g 0 ^ 2)⁻¹ • S₀⁻¹).PosSemidef :=
    hpd.inv.posSemidef.smul (by positivity)
  let L : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := (2 * g 0) • S₀
  have hcov_eq : (-L) * ((4 * g 0 ^ 2)⁻¹ • S₀⁻¹) * (-L).transpose = S₀ := by
    simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]
    have hm := matrix_mul_inv_smul S₀ hpd (show 2 * g 0 ≠ 0 by positivity)
    rw [show (2 * g 0) ^ 2 = 4 * g 0 ^ 2 by ring] at hm
    exact hm
  let μ_target : Measure (Param p) := multivariateGaussian 0 S₀
  let Z₀ : Param p → Param p := id
  have hZ₀ : HasLaw Z₀ μ_target μ_target := HasLaw.id
  have hscore_to_Z₀ := tendstoInDistribution_rescaledSmoothScore hint hid hnoise hZ₀
  have hmap_eq : (P'.map Z).map (fun x : Param p ↦ (-L).toEuclideanLin x) = μ_target := by
    rw [hZ.map_eq]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian (0 : Param p) hpsd_inv (-L) 0
    simpa only [map_zero, add_zero, hcov_eq] using haff
  have hZ_law_eq : μ_target.map Z₀ = P'.map (fun ω' ↦ (-L).toEuclideanLin (Z ω')) := by
    have hcomp_meas : Measurable (fun x : Param p ↦ (-L).toEuclideanLin x) :=
      (-L).toEuclideanLin.toContinuousLinearMap.continuous.measurable
    rw [hZ₀.map_eq, ← hmap_eq,
      AEMeasurable.map_map_of_aemeasurable hcomp_meas.aemeasurable hZ.aemeasurable]
    rfl
  have hclt_neg : TendstoInDistribution
      (fun q : ℕ × ℕ ↦ fun ω ↦ rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀)
      (atTop ×ˢ atTop) (fun ω' ↦ (-L).toEuclideanLin (Z ω')) (fun _ ↦ P) P' := by
    refine ⟨hscore_to_Z₀.forall_aemeasurable,
      (-L).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp_aemeasurable
        hZ.aemeasurable, ?_⟩
    have hprob_eq : (⟨P'.map (fun ω' ↦ (-L).toEuclideanLin (Z ω')), inferInstance⟩ :
        ProbabilityMeasure (Param p)) = ⟨μ_target.map Z₀, inferInstance⟩ :=
      Subtype.ext hZ_law_eq.symm
    rw [hprob_eq]
    exact hscore_to_Z₀.tendsto
  let A : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := (2 * g 0)⁻¹ • S₀⁻¹
  have hA_cont : Continuous (fun v : Param p ↦ A.toEuclideanLin v) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous
  have hcomp := hclt_neg.continuous_comp hA_cont
  have hA_mul : A * L = 1 := by
    simpa [A, L] using inv_smul_mul_smul S₀ hpd (show 2 * g 0 ≠ 0 by positivity)
  have hlim_eq : (fun v : Param p ↦ A.toEuclideanLin v) ∘ (fun ω' ↦ (-L).toEuclideanLin (Z ω')) =
      fun ω' ↦ -(Z ω') := by
    funext ω'
    simp only [Function.comp_def]
    calc A.toEuclideanLin ((-L).toEuclideanLin (Z ω'))
        = -(A.toEuclideanLin (L.toEuclideanLin (Z ω'))) := by simp [map_neg]
      _ = -((A * L).toEuclideanLin (Z ω')) := by
          rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      _ = -(Z ω') := by rw [hA_mul, Matrix.toLpLin_one, LinearMap.id_apply]
  have hneg_cont : Continuous (fun v : Param p ↦ -v) := continuous_neg
  have hcomp' := hcomp.continuous_comp hneg_cont
  have hlim_eq2 : (fun v : Param p ↦ -v) ∘
      ((fun v : Param p ↦ A.toEuclideanLin v) ∘ (fun ω' ↦ (-L).toEuclideanLin (Z ω'))) = Z := by
    rw [hlim_eq]; funext ω'; simp
  rw [hlim_eq2] at hcomp'
  refine hcomp'.congr (fun q ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp [Function.comp_def, A, S₀, map_neg]

private lemma exists_norm_ge_measureReal_lt_of_tendstoInDistribution
    {ι E Ω Ω' : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {Y : ι → Ω → E} {Z : Ω' → E}
    (hYZ : TendstoInDistribution Y l Z (fun _ ↦ P) P') {r : ℝ} (hr : 0 < r) :
    ∃ R > 0, ∀ᶠ q in l, P.real {ω | R ≤ ‖Y q ω‖} < r := by
  let ν : Measure E := P'.map Z
  let A : ℕ → Set E := fun n ↦ {x : E | ((n : ℝ) - 1) ≤ ‖x‖}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hA_anti : Antitone A := fun m n hmn x hx ↦ by
    have hcast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact (sub_le_sub_right hcast 1).trans hx
  have hA_inter : ⋂ n : ℕ, A n = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_le]
    refine ⟨Nat.ceil ‖x‖ + 2, ?_⟩
    have hceil : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
    push_cast
    linarith
  have hν_lim : Tendsto (fun n : ℕ ↦ ν (A n)) atTop (𝓝 (ν (⋂ n : ℕ, A n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top ν _⟩
  rw [hA_inter, measure_empty] at hν_lim
  have hν_real : Tendsto (fun n : ℕ ↦ ν.real (A n)) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ⊤)).comp hν_lim
  obtain ⟨N, hN_ge, hN_lt⟩ := ((eventually_ge_atTop 2).and
    (hν_real.eventually (eventually_lt_nhds (by positivity : 0 < r / 2)))).exists
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN_ge
  let B : Set E := {x : E | (N : ℝ) ≤ ‖x‖}
  have hB_meas : MeasurableSet B := (isClosed_le continuous_const continuous_norm).measurableSet
  let ψ : E → ℝ := fun x ↦ max 0 (min 1 (‖x‖ - ((N : ℝ) - 1)))
  have hψ_range : ∀ x : E, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let φ : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨ψ, by fun_prop⟩ 1 fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      have hx := hψ_range x
      have hy := hψ_range y
      change -1 ≤ ψ x - ψ y ∧ ψ x - ψ y ≤ 1
      exact ⟨by linarith, by linarith⟩
  have hφ_le_A : ∀ x : E, φ x ≤ (A N).indicator (1 : E → ℝ) x := fun x ↦ by
    change ψ x ≤ (A N).indicator (1 : E → ℝ) x
    by_cases hx : x ∈ A N
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (hψ_range x).2
    · rw [Set.indicator_of_notMem hx]
      have hlt : ‖x‖ < (N : ℝ) - 1 := not_le.mp hx
      simp [ψ, le_of_lt (sub_neg.mpr hlt)]
  have hB_le_φ : ∀ x : E, B.indicator (1 : E → ℝ) x ≤ φ x := fun x ↦ by
    change B.indicator (1 : E → ℝ) x ≤ ψ x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hge : 1 ≤ ‖x‖ - ((N : ℝ) - 1) := by
        have hNx : (N : ℝ) ≤ ‖x‖ := hx
        linarith
      exact le_max_of_le_right (le_min le_rfl hge)
    · rw [Set.indicator_of_notMem hx]
      exact (hψ_range x).1
  have hφ_int_bound : ∫ ω', φ (Z ω') ∂P' < r / 2 := by
    have hmap_int : ∫ ω', φ (Z ω') ∂P' = ∫ x : E, φ x ∂ν :=
      (integral_map hYZ.aemeasurable_limit φ.continuous.aestronglyMeasurable).symm
    have hφ_int : Integrable (fun x : E ↦ φ x) ν :=
      Integrable.of_bound φ.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        change ‖ψ x‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_range x).1]
        exact (hψ_range x).2)
    have hA_int : Integrable (fun x : E ↦ (A N).indicator (1 : E → ℝ) x) ν :=
      (integrable_indicator_iff (hA_meas N)).mpr integrableOn_const
    have hmono := integral_mono hφ_int hA_int hφ_le_A
    rw [integral_indicator_one (hA_meas N)] at hmono
    exact (hmap_int.trans_le hmono).trans_lt hN_lt
  have htend := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hYZ.forall_aemeasurable hYZ.aemeasurable_limit).mp hYZ φ
  refine ⟨(N : ℝ), hN_pos, ?_⟩
  filter_upwards [htend.eventually (eventually_lt_nhds (by linarith : ∫ ω', φ (Z ω') ∂P' < r))]
    with q hq_lt
  have hmap_real : P.real {ω | (N : ℝ) ≤ ‖Y q ω‖} = (P.map (Y q)).real B := by
    have hpre : {ω | (N : ℝ) ≤ ‖Y q ω‖} = Y q ⁻¹' B := rfl
    rw [hpre, map_measureReal_apply_of_aemeasurable (hYZ.forall_aemeasurable q) hB_meas]
  have hB_int : Integrable (fun x : E ↦ B.indicator (1 : E → ℝ) x) (P.map (Y q)) :=
    (integrable_indicator_iff hB_meas).mpr integrableOn_const
  have hφ_int_q : Integrable (fun x : E ↦ φ x) (P.map (Y q)) :=
    Integrable.of_bound φ.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      change ‖ψ x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ_range x).1]
      exact (hψ_range x).2)
  have hle_int : (P.map (Y q)).real B ≤ ∫ ω, φ (Y q ω) ∂P := by
    rw [← integral_indicator_one hB_meas (μ := P.map (Y q)),
      ← integral_map (hYZ.forall_aemeasurable q) φ.continuous.aestronglyMeasurable]
    exact integral_mono hB_int hφ_int_q hB_le_φ
  exact (hmap_real.trans_le hle_int).trans_lt hq_lt

/-- **Theorem 4** (`SC_ANmultiple.tex`, `\label{theorem:4}`): Under `IsInteriorParam K θ₀`,
`IsIdentifiableMultiParam θ₀`, `IsLADNoise P ε g`, and $g(0) > 0$, the rate-scaled aligned LAD
estimator `rateScale T S (permuteParam (alignPerm θ₀ (θ_hat T S ω)) (θ_hat T S ω) - θ₀)`
converges in distribution as $\min\{T, S\} \to \infty$ to
$\mathcal{N}_{4p}(0, (4 g(0)^2)^{-1} \Sigma(\theta_0)^{-1})$. -/
theorem theorem_4_asymptotic_normality_multi {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g) (hg0 : 0 < g 0)
    {θ_hat : ℕ → ℕ → Ω → Param p} (hmeas : ∀ T S, Measurable (θ_hat T S))
    (hmin : ∀ T S ω, θ_hat T S ω ∈ paramBox K p ∧
      IsMinOn (ladObjective (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_hat T S ω))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → Param p}
    (hZ : HasLaw Z (multivariateGaussian 0 ((4 * g 0 ^ 2)⁻¹ • (infoMatrix θ₀)⁻¹)) P') :
    TendstoInDistribution
      (fun q : ℕ × ℕ ↦ fun ω ↦
        rateScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) - θ₀))
      (atTop ×ˢ atTop) Z (fun _ ↦ P) P' := by
  by_cases hp0 : p = 0
  · subst hp0
    have hconst1 : ∀ q : ℕ × ℕ, (fun ω ↦ rateScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) - θ₀)) =
        fun _ ↦ (0 : Param 0) := fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
    have hconst2 : Z = fun _ ↦ (0 : Param 0) := funext fun _ ↦ Subsingleton.elim _ _
    have hX_meas : ∀ q : ℕ × ℕ, AEMeasurable (fun ω ↦
        rateScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) - θ₀)) P :=
      fun q ↦ (hconst1 q).symm ▸ measurable_const.aemeasurable
    refine ⟨hX_meas, hZ.aemeasurable, ?_⟩
    have hmap_eq : ∀ q : ℕ × ℕ,
        (⟨P.map (fun ω ↦ rateScale q.1 q.2
            (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) - θ₀)),
          inferInstance⟩ : ProbabilityMeasure (Param 0)) = ⟨P'.map Z, inferInstance⟩ := by
      intro q
      apply Subtype.ext
      have hl : P.map (fun ω ↦ rateScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) - θ₀)) =
          Measure.dirac (0 : Param 0) := by
        rw [hconst1 q, Measure.map_const, measure_univ, one_smul]
      have hr : P'.map Z = Measure.dirac (0 : Param 0) := by
        rw [hconst2, Measure.map_const, measure_univ, one_smul]
      exact hl.trans hr.symm
    simp_rw [hmap_eq]
    exact tendsto_const_nhds
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  let k₀ : Fin p := ⟨0, hp_pos⟩
  have hK_ne : K.Nonempty := ⟨ampA θ₀ k₀, (hint.mem_paramBox k₀).1⟩
  have hy_meas : ∀ t s, Measurable (observedSignal θ₀ ε t s) := fun t s ↦
    measurable_const.add (hnoise.measurable t s)
  obtain ⟨θ_smooth, hmeas_smooth, hmin_smooth⟩ :=
    exists_measurable_smoothMinimizer_paramBox hy_meas hK_ne hint.isCompact
  let θ_hat_al : ℕ → ℕ → Ω → Param p := fun T S ω ↦
    permuteParam (alignPerm θ₀ (θ_hat T S ω)) (θ_hat T S ω)
  let θ_smooth_al : ℕ → ℕ → Ω → Param p := fun T S ω ↦
    permuteParam (alignPerm θ₀ (θ_smooth T S ω)) (θ_smooth T S ω)
  have hmeas_hat_al : ∀ T S, Measurable (θ_hat_al T S) := fun T S ↦
    (measurable_permuteParam_alignPerm θ₀).comp (hmeas T S)
  have hmeas_smooth_al : ∀ T S, Measurable (θ_smooth_al T S) := fun T S ↦
    (measurable_permuteParam_alignPerm θ₀).comp (hmeas_smooth T S)
  let X_lad : ℕ × ℕ → Ω → Param p := fun q ω ↦ rateScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)
  let X_sm : ℕ × ℕ → Ω → Param p := fun q ω ↦ rateScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)
  let S₀ : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := infoMatrix θ₀
  let B : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := (2 * g 0)⁻¹ • S₀⁻¹
  let S_lin : ℕ × ℕ → Ω → Param p := fun q ω ↦
    B.toEuclideanLin (-rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀)
  have hX_lad_meas : ∀ q : ℕ × ℕ, AEMeasurable (X_lad q) P := fun q ↦
    (measurable_rateScale_diff q.1 q.2 (hmeas_hat_al q.1 q.2) θ₀).aemeasurable
  have hX_sm_meas : ∀ q : ℕ × ℕ, AEMeasurable (X_sm q) P := fun q ↦
    (measurable_rateScale_diff q.1 q.2 (hmeas_smooth_al q.1 q.2) θ₀).aemeasurable
  have hS_lin_clt : TendstoInDistribution S_lin (atTop ×ˢ atTop) Z (fun _ ↦ P) P' :=
    linear_score_clt hint hid hnoise hg0 hZ
  have hpd : S₀.PosDef := posDef_infoMatrix hid.1
  have hB_mul : B * ((2 * g 0) • S₀) = 1 :=
    inv_smul_mul_smul S₀ hpd (show 2 * g 0 ≠ 0 by positivity)
  have hZ_sig : HasLaw (id : Param p → Param p) (multivariateGaussian 0 S₀)
      (multivariateGaussian 0 S₀) := HasLaw.id
  have hscore_clt := tendstoInDistribution_rescaledSmoothScore hint hid hnoise hZ_sig
  have hsm_close : ∀ ε₀ : ℝ, 0 < ε₀ →
      Tendsto (fun q : ℕ × ℕ ↦ P.real {ω | ε₀ ≤ ‖X_sm q ω - S_lin q ω‖})
        (atTop ×ˢ atTop) (𝓝 0) := by
    intro ε₀ hε₀
    rw [Metric.tendsto_nhds]
    intro r hr
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    obtain ⟨R_score, hR_pos, hscore_tight⟩ :=
      exists_norm_ge_measureReal_lt_of_tendstoInDistribution hscore_clt
        (by positivity : 0 < r / 4)
    obtain ⟨c_sig, hc_sig, hcoerc⟩ := exists_pos_dotProduct_mulVec_infoMatrix_le hid.1
    let c₀ : ℝ := g 0 * c_sig
    have hc₀ : 0 < c₀ := mul_pos hg0 hc_sig
    let C_B : ℝ := ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |B x₁ x₂|
    have hCB_nn : 0 ≤ C_B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let η_H : ℝ := min c₀ (c₀ * ε₀ / (2 * (C_B + 1) * (R_score + 1)))
    have hη_H : 0 < η_H := by positivity
    obtain ⟨δ, hδ, hH_tend⟩ :=
      exists_delta_tendsto_measureReal_sup_rescaledSmoothHessian_sub hnoise hint hid (η := η_H) hη_H
    have hfreq_scale_cont : ∀ T S : ℕ, Continuous (fun v : Param p ↦ freqScale T S v) :=
      fun T S ↦ by
        change Continuous (fun v : Param p ↦
          (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm
            (fun x ↦ freqFactor T S x.2 * v x))
        refine (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous
          |>.comp (continuous_pi fun x ↦ continuous_const.mul (PiLp.continuous_apply 2 _ x))
    have hfreq_meas : ∀ q : ℕ × ℕ,
        MeasurableSet {ω | ‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ} := fun q ↦
      (isClosed_le ((hfreq_scale_cont q.1 q.2).comp (continuous_id.sub continuous_const)).norm
        continuous_const).measurableSet.preimage (hmeas_smooth_al q.1 q.2)
    have hgrad_meas : ∀ q : ℕ × ℕ,
        MeasurableSet
          {ω | smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0} :=
      fun q ↦ (measurableSet_singleton (0 : Param p)).preimage
        (measurable_smoothLADGrad hy_meas q.1 q.2 (hmeas_smooth_al q.1 q.2))
    have hE1 : Tendsto (fun q : ℕ × ℕ ↦
        P.real {ω | ¬ (‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ)})
        (atTop ×ˢ atTop) (𝓝 0) :=
      tendsto_measureReal_compl_of_ae_eventually hfreq_meas (by
        filter_upwards
          [ae_tendsto_freqScale_sub_zero_of_smoothMinimizer hnoise hint hid hmin_smooth]
          with ω hω
        exact (tendsto_zero_iff_norm_tendsto_zero.mp hω).eventually (eventually_le_nhds hδ))
    have hE2 : Tendsto (fun q : ℕ × ℕ ↦
        P.real {ω | ¬ (smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω
          (θ_smooth_al q.1 q.2 ω) = 0)})
        (atTop ×ˢ atTop) (𝓝 0) :=
      tendsto_measureReal_compl_of_ae_eventually hgrad_meas
        (ae_eventually_smoothLADGrad_eq_zero hnoise hint hid hmin_smooth)
    have hr4 : 0 < r / 4 := by positivity
    filter_upwards
      [(Filter.eventually_ge_atTop (1 : ℕ)).prod_mk (Filter.eventually_ge_atTop (1 : ℕ)),
        hE1.eventually (eventually_lt_nhds hr4), hE2.eventually (eventually_lt_nhds hr4),
        hH_tend.eventually (eventually_lt_nhds hr4), hscore_tight]
      with q ⟨hT, hS⟩ h1_lt h2_lt h3_lt h4_lt
    let E_freq : Set Ω := {ω | ¬ (‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ)}
    let E_grad : Set Ω :=
      {ω | ¬ (smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0)}
    let E_hess : Set Ω :=
      {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
        η_H ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
          |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
            (2 * g 0) * S₀ x₁ x₂|}
    let E_score : Set Ω :=
      {ω | R_score ≤ ‖rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀‖}
    have hsub : {ω | ε₀ ≤ ‖X_sm q ω - S_lin q ω‖} ⊆
        E_freq ∪ (E_grad ∪ (E_hess ∪ E_score)) := by
      intro ω hω_ge
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨h1, h2, h3, h4⟩
      have hsm_ball : ‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ := by
        simpa only [E_freq, Set.mem_ofPred_eq, not_not] using h1
      have hstat : smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0 := by
        simpa only [E_grad, Set.mem_ofPred_eq, not_not] using h2
      have hH_small : ∀ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ →
          ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
            |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
              (2 * g 0) * S₀ x₁ x₂| < η_H := fun θ hθ ↦ by
        simp only [E_hess, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h3
        exact h3 θ hθ
      have hscore_lt : ‖rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀‖ < R_score := by
        simpa only [E_score, Set.mem_ofPred_eq, not_le] using h4
      let d : Param p := θ_smooth_al q.1 q.2 ω - θ₀
      let v : Param p := X_sm q ω
      let score : Param p := rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀
      let H_bar : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := Matrix.of fun x₁ x₂ ↦
        ∫ u in (0 : ℝ)..1,
          rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω (θ₀ + u • d) x₁ x₂
      have hline_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ‖freqScale q.1 q.2 ((θ₀ + u • d) - θ₀)‖ ≤ δ := fun u hu ↦ by
        rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hu.1]
        calc u * ‖freqScale q.1 q.2 d‖
            ≤ 1 * δ := mul_le_mul hu.2 hsm_ball (norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      have hcont_line : Continuous (fun u : ℝ ↦ θ₀ + u • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hH_diff_sum : ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
          |H_bar x₁ x₂ - (2 * g 0) * S₀ x₁ x₂| ≤ η_H := by
        let Δ : (Fin p × Fin 4) → (Fin p × Fin 4) → ℝ → ℝ := fun x₁ x₂ u ↦
          rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω (θ₀ + u • d) x₁ x₂ -
            (2 * g 0) * S₀ x₁ x₂
        have hΔ_cont : ∀ x₁ x₂, Continuous (Δ x₁ x₂) := fun x₁ x₂ ↦
          ((cont_rescaledSmoothHessian_entry _ hT hS ω x₁ x₂).comp hcont_line).sub continuous_const
        have h_entry : ∀ x₁ x₂, |H_bar x₁ x₂ - (2 * g 0) * S₀ x₁ x₂| ≤
            ∫ u in (0 : ℝ)..1, |Δ x₁ x₂ u| := fun x₁ x₂ ↦ by
          have hc_int : (2 * g 0) * S₀ x₁ x₂ =
              ∫ _u in (0 : ℝ)..1, ((2 * g 0) * S₀ x₁ x₂) := by
            rw [intervalIntegral.integral_const]; simp
          have hsub_int : H_bar x₁ x₂ - (2 * g 0) * S₀ x₁ x₂ = ∫ u in (0 : ℝ)..1, Δ x₁ x₂ u := by
            have hi1 : IntervalIntegrable
                (fun u ↦ rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω (θ₀ + u • d) x₁ x₂)
                volume 0 1 :=
              ((cont_rescaledSmoothHessian_entry _ hT hS ω x₁ x₂).comp
                hcont_line).intervalIntegrable 0 1
            have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (2 * g 0) * S₀ x₁ x₂) volume 0 1 :=
              continuous_const.intervalIntegrable 0 1
            calc H_bar x₁ x₂ - (2 * g 0) * S₀ x₁ x₂
                = (∫ u in (0 : ℝ)..1,
                    rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω (θ₀ + u • d) x₁ x₂) -
                  ∫ _u in (0 : ℝ)..1, ((2 * g 0) * S₀ x₁ x₂) := by
                    dsimp only [H_bar, Matrix.of_apply]; rw [← hc_int]
              _ = ∫ u in (0 : ℝ)..1, Δ x₁ x₂ u :=
                  (intervalIntegral.integral_sub hi1 hi2).symm
          rw [hsub_int]
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := Δ x₁ x₂) (μ := volume)
              (zero_le_one : (0 : ℝ) ≤ 1)
        have hsum_int : ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
            ∫ u in (0 : ℝ)..1, |Δ x₁ x₂ u| =
            ∫ u in (0 : ℝ)..1, ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |Δ x₁ x₂ u| := by
          have hinner : ∀ x₁ : Fin p × Fin 4,
              ∑ x₂ : Fin p × Fin 4, ∫ u in (0 : ℝ)..1, |Δ x₁ x₂ u| =
                ∫ u in (0 : ℝ)..1, ∑ x₂ : Fin p × Fin 4, |Δ x₁ x₂ u| := fun x₁ ↦
            (intervalIntegral.integral_finsetSum fun x₂ _ ↦
              (hΔ_cont x₁ x₂).abs.intervalIntegrable 0 1).symm
          simp_rw [hinner]
          exact (intervalIntegral.integral_finsetSum fun x₁ _ ↦
            (cont_finset_sum _ _ fun x₂ _ ↦ (hΔ_cont x₁ x₂).abs).intervalIntegrable 0 1).symm
        have hcont_tot : Continuous (fun u : ℝ ↦
            ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |Δ x₁ x₂ u|) :=
          cont_finset_sum _ _ fun x₁ _ ↦ cont_finset_sum _ _ fun x₂ _ ↦ (hΔ_cont x₁ x₂).abs
        have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
          (hcont_tot.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
          fun u hu ↦ (hH_small _ (hline_ball u hu)).le
        have hc_rhs : ∫ _u in (0 : ℝ)..1, η_H = η_H := by
          rw [intervalIntegral.integral_const]; simp
        calc ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |H_bar x₁ x₂ - (2 * g 0) * S₀ x₁ x₂|
            ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, ∫ u in (0 : ℝ)..1, |Δ x₁ x₂ u| :=
              Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ h_entry x₁ x₂
          _ = ∫ u in (0 : ℝ)..1, ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |Δ x₁ x₂ u| :=
              hsum_int
          _ ≤ ∫ _u in (0 : ℝ)..1, η_H := hmono
          _ = η_H := hc_rhs
      have hscore_eq := rescaledSmoothScore_eq_neg_mulVec_integral_hessian hT hS ω θ₀
        (θ_smooth_al q.1 q.2 ω) hstat
      have hHv_eq : WithLp.toLp 2 (H_bar *ᵥ (v : Fin p × Fin 4 → ℝ)) = -score := by
        have hv_eq : v = rateScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀) := rfl
        have h1 : score = WithLp.toLp 2 (-(H_bar *ᵥ (v : Fin p × Fin 4 → ℝ))) := by
          simpa only [score, hv_eq] using hscore_eq
        rw [h1]
        ext x₁
        simp
      have hquad_H : c₀ * ‖v‖ ^ 2 ≤
          ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (H_bar x₁ x₂ * v x₂) := by
        let ΔM : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := Matrix.of fun x₁ x₂ ↦
          H_bar x₁ x₂ - (2 * g 0) * S₀ x₁ x₂
        have hcoerc_v : 2 * c₀ * ‖v‖ ^ 2 ≤
            ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
              v x₁ * (((2 * g 0) * S₀ x₁ x₂) * v x₂) := by
          have h1 := mul_le_mul_of_nonneg_left (hcoerc v) (mul_nonneg zero_le_two hg0.le)
          have hdot : (v : Fin p × Fin 4 → ℝ) ⬝ᵥ S₀ *ᵥ (v : Fin p × Fin 4 → ℝ) =
              ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (S₀ x₁ x₂ * v x₂) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [hdot, Finset.mul_sum, ← mul_assoc] at h1
          have h2g0 : 2 * g 0 * c_sig = 2 * c₀ := by dsimp only [c₀]; ring
          rw [h2g0] at h1
          refine h1.trans_eq (Finset.sum_congr rfl fun x₁ _ ↦ ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x₂ _ ↦ by ring
        have hsplit : (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
              v x₁ * (H_bar x₁ x₂ * v x₂)) =
            (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
              v x₁ * (((2 * g 0) * S₀ x₁ x₂) * v x₂)) +
            (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (ΔM x₁ x₂ * v x₂)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x₂ _ ↦ by dsimp only [ΔM, Matrix.of_apply]; ring
        have hΔ : |∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (ΔM x₁ x₂ * v x₂)| ≤
            c₀ * ‖v‖ ^ 2 := by
          calc |∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (ΔM x₁ x₂ * v x₂)|
              ≤ (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |ΔM x₁ x₂|) * ‖v‖ ^ 2 :=
                abs_sum_prod_le_norm_sq ΔM v
            _ ≤ η_H * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hH_diff_sum (sq_nonneg _)
            _ ≤ c₀ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        linarith [(abs_le.mp hΔ).1]
      have hquad_inner : ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (H_bar x₁ x₂ * v x₂) =
          ⟪v, -score⟫ := by
        calc ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (H_bar x₁ x₂ * v x₂)
            = ∑ x₁ : Fin p × Fin 4, v x₁ * (H_bar *ᵥ (v : Fin p × Fin 4 → ℝ)) x₁ := by
              refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
              rw [← Finset.mul_sum]; rfl
          _ = ∑ x₁ : Fin p × Fin 4, (-score) x₁ * v x₁ := by
              refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
              have hco := congr_arg (fun z : Param p ↦ z x₁) hHv_eq
              dsimp only at hco
              rw [← hco]; ring
          _ = ⟪v, -score⟫ := by
              rw [PiLp.inner_apply]; simp
      have hv_norm_le : ‖v‖ ≤ R_score / c₀ := by
        have h1 : c₀ * ‖v‖ ^ 2 ≤ ‖v‖ * R_score := by
          calc c₀ * ‖v‖ ^ 2 ≤ ⟪v, -score⟫ := hquad_H.trans_eq hquad_inner
            _ ≤ ‖v‖ * ‖-score‖ := real_inner_le_norm v (-score)
            _ = ‖v‖ * ‖score‖ := by rw [norm_neg]
            _ ≤ ‖v‖ * R_score := mul_le_mul_of_nonneg_left hscore_lt.le (norm_nonneg _)
        by_cases hv0 : ‖v‖ = 0
        · rw [hv0]; positivity
        · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
          have h2 : c₀ * ‖v‖ ≤ R_score := by
            nlinarith [show c₀ * ‖v‖ * ‖v‖ = c₀ * ‖v‖ ^ 2 by ring]
          exact (le_div_iff₀ hc₀).mpr (by linarith [mul_comm ‖v‖ c₀])
      have hlin_diff : v - S_lin q ω =
          B.toEuclideanLin
            (WithLp.toLp 2 ((((2 * g 0) • S₀ - H_bar) *ᵥ (v : Fin p × Fin 4 → ℝ)))) := by
        have hv_id : v = B.toEuclideanLin (WithLp.toLp 2 (((2 * g 0) • S₀) *ᵥ
            (v : Fin p × Fin 4 → ℝ))) := by
          calc v = (1 : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ).toEuclideanLin v := by
                rw [Matrix.toLpLin_one, LinearMap.id_apply]
            _ = (B * ((2 * g 0) • S₀)).toEuclideanLin v := by rw [hB_mul]
            _ = B.toEuclideanLin (((2 * g 0) • S₀).toEuclideanLin v) := by
                rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
            _ = B.toEuclideanLin (WithLp.toLp 2 (((2 * g 0) • S₀) *ᵥ
                (v : Fin p × Fin 4 → ℝ))) := by
                simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        have hS_lin_eq : S_lin q ω = B.toEuclideanLin (WithLp.toLp 2 (H_bar *ᵥ
            (v : Fin p × Fin 4 → ℝ))) := by
          dsimp only [S_lin]
          rw [hHv_eq]
        conv_lhs => rw [hv_id, hS_lin_eq]
        rw [← map_sub]
        congr 1
        ext x₁
        simp only [PiLp.sub_apply, Matrix.sub_mulVec, Pi.sub_apply]
      have hdiff_lt : ‖v - S_lin q ω‖ < ε₀ := by
        have hsum_abs_eq : ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
              |((2 * g 0) • S₀ - H_bar) x₁ x₂| ≤ η_H := by
          refine hH_diff_sum.trans_eq' (Finset.sum_congr rfl fun x₁ _ ↦
            Finset.sum_congr rfl fun x₂ _ ↦ ?_)
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          rw [abs_sub_comm]
        have h1 : ‖WithLp.toLp 2 ((((2 * g 0) • S₀ - H_bar) *ᵥ
              (v : Fin p × Fin 4 → ℝ)) : Fin p × Fin 4 → ℝ)‖ ≤ η_H * ‖v‖ := by
          refine (norm_matrix_mulVec_le_sum_abs_mul_norm ((2 * g 0) • S₀ - H_bar) v).trans ?_
          exact mul_le_mul_of_nonneg_right hsum_abs_eq (norm_nonneg _)
        have h2 : ‖v - S_lin q ω‖ ≤ C_B * (η_H * (R_score / c₀)) := by
          rw [hlin_diff]
          refine (norm_matrix_toEuclideanLin_le B _).trans ?_
          exact mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hv_norm_le hη_H.le)) hCB_nn
        have hη_le : η_H ≤ c₀ * ε₀ / (2 * (C_B + 1) * (R_score + 1)) := min_le_right _ _
        have h3 : C_B * (η_H * (R_score / c₀)) ≤ ε₀ / 2 := by
          have hCB_lt : C_B ≤ C_B + 1 := by linarith
          have hR_lt : R_score ≤ R_score + 1 := by linarith
          calc C_B * (η_H * (R_score / c₀))
              ≤ (C_B + 1) * ((c₀ * ε₀ / (2 * (C_B + 1) * (R_score + 1))) *
                  ((R_score + 1) / c₀)) := by
                refine mul_le_mul hCB_lt (mul_le_mul hη_le
                  (div_le_div_of_nonneg_right hR_lt hc₀.le) (by positivity) (by positivity))
                  (by positivity) (by positivity)
            _ = ε₀ / 2 := by
                have hc0_ne : c₀ ≠ 0 := hc₀.ne'
                have hCB1_ne : C_B + 1 ≠ 0 := by positivity
                have hR1_ne : R_score + 1 ≠ 0 := by positivity
                field_simp [hc0_ne, hCB1_ne, hR1_ne]
        linarith
      have hv_ge : ε₀ ≤ ‖v - S_lin q ω‖ := by simpa only [Set.mem_ofPred_eq, v] using hω_ge
      linarith
    have hunion : P.real (E_freq ∪ (E_grad ∪ (E_hess ∪ E_score))) ≤
        P.real E_freq + (P.real E_grad + (P.real E_hess + P.real E_score)) := by
      refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
      refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
      exact measureReal_union_le _ _
    have hle_sum : P.real {ω | ε₀ ≤ ‖X_sm q ω - S_lin q ω‖} ≤
        P.real E_freq + (P.real E_grad + (P.real E_hess + P.real E_score)) :=
      (measureReal_mono hsub).trans hunion
    have h4sum : P.real E_freq + (P.real E_grad + (P.real E_hess + P.real E_score)) < r := by
      linarith [h1_lt, h2_lt, h3_lt, h4_lt]
    exact hle_sum.trans_lt h4sum
  have hsm_clt : TendstoInDistribution X_sm (atTop ×ˢ atTop) Z (fun _ ↦ P) P' := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hS_lin_clt hX_sm_meas ?_
    intro ε₀ hε₀
    simpa only [dist_eq_norm] using hsm_close ε₀ hε₀
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hsm_clt hX_lad_meas ?_
  intro ε₀ hε₀
  have h_eq : (fun q : ℕ × ℕ ↦ P.real {ω | ε₀ ≤ dist (X_lad q ω) (X_sm q ω)}) =
      fun q : ℕ × ℕ ↦ P.real {ω | ε₀ ≤ ‖rateScale q.1 q.2 (θ_hat_al q.1 q.2 ω -
        θ_smooth_al q.1 q.2 ω)‖} := by
    funext q; congr 1; ext ω
    simp [dist_eq_norm, X_lad, X_sm, ← map_sub]
  rw [h_eq]
  exact tendsto_measureReal_rateScale_sub_smoothMinimizer hnoise hg0 hint hid
    hmeas hmin hmeas_smooth hmin_smooth hε₀

/-- **Theorem 4** (pre-aligned form): if the LAD minimizer sequence $\hat{\theta}_{T,S}$ already
satisfies `alignPerm θ₀ (θ_hat T S ω) = 1` for all $T, S, \omega$, then
`rateScale T S (θ_hat T S ω - θ₀)` converges in distribution as $\min\{T, S\} \to \infty$ to
$\mathcal{N}_{4p}(0, (4 g(0)^2)^{-1} \Sigma(\theta_0)^{-1})$. -/
theorem theorem_4_asymptotic_normality_multi_of_aligned {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g) (hg0 : 0 < g 0)
    {θ_hat : ℕ → ℕ → Ω → Param p} (hmeas : ∀ T S, Measurable (θ_hat T S))
    (hmin : ∀ T S ω, θ_hat T S ω ∈ paramBox K p ∧
      IsMinOn (ladObjective (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_hat T S ω))
    (halign : ∀ T S ω, alignPerm θ₀ (θ_hat T S ω) = 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → Param p}
    (hZ : HasLaw Z (multivariateGaussian 0 ((4 * g 0 ^ 2)⁻¹ • (infoMatrix θ₀)⁻¹)) P') :
    TendstoInDistribution
      (fun q : ℕ × ℕ ↦ fun ω ↦ rateScale q.1 q.2 (θ_hat q.1 q.2 ω - θ₀))
      (atTop ×ˢ atTop) Z (fun _ ↦ P) P' := by
  have hmain := theorem_4_asymptotic_normality_multi hint hid hnoise hg0 hmeas hmin hZ
  refine hmain.congr (fun q ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp [halign q.1 q.2 ω]

private lemma inv_submatrix_oneBlock {θ₀ : Param 1} (hpd : (infoMatrix θ₀).PosDef) :
    ((infoMatrix θ₀)⁻¹).submatrix (fun j : Fin 4 ↦ ((0 : Fin 1), j))
      (fun j : Fin 4 ↦ ((0 : Fin 1), j)) =
      (infoBlock (ampA₁ (oneBlockEquiv θ₀)) (ampB₁ (oneBlockEquiv θ₀)))⁻¹ := by
  let e : Fin 4 ≃ Fin 1 × Fin 4 :=
    { toFun := fun j ↦ (0, j)
      invFun := fun x ↦ x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext (Fin.eq_zero x.1).symm rfl }
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    infoBlock (ampA₁ (oneBlockEquiv θ₀)) (ampB₁ (oneBlockEquiv θ₀))
  have hM_eq : (infoMatrix θ₀).submatrix e e = M := oneBlockEquiv_infoMatrix θ₀
  have hpd_M : M.PosDef := by
    have hAB : (ampA₁ (oneBlockEquiv θ₀), ampB₁ (oneBlockEquiv θ₀)) ≠ (0, 0) := by
      have h0 := posDef_infoMatrix_amp_ne hpd
      intro h
      apply h0 0
      simpa using h
    exact posDef_infoBlock hAB
  have hunit_S : IsUnit (infoMatrix θ₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hunit_M : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hpd_M.isUnit
  have hprod1 : ((infoMatrix θ₀)⁻¹).submatrix e e * M = 1 := by
    calc ((infoMatrix θ₀)⁻¹).submatrix e e * M
        = ((infoMatrix θ₀)⁻¹).submatrix e e * (infoMatrix θ₀).submatrix e e := by rw [hM_eq]
      _ = ((infoMatrix θ₀)⁻¹ * infoMatrix θ₀).submatrix e e :=
          Matrix.submatrix_mul_equiv _ _ e e e
      _ = (1 : Matrix (Fin 1 × Fin 4) (Fin 1 × Fin 4) ℝ).submatrix e e := by
          rw [Matrix.nonsing_inv_mul _ hunit_S]
      _ = 1 := by
          ext i j; simp [Matrix.one_apply]
  calc ((infoMatrix θ₀)⁻¹).submatrix (fun j : Fin 4 ↦ ((0 : Fin 1), j))
        (fun j : Fin 4 ↦ ((0 : Fin 1), j))
      = ((infoMatrix θ₀)⁻¹).submatrix e e * 1 := by rw [Matrix.mul_one]; rfl
    _ = ((infoMatrix θ₀)⁻¹).submatrix e e * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv _ hunit_M]
    _ = (((infoMatrix θ₀)⁻¹).submatrix e e * M) * M⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 * M⁻¹ := by rw [hprod1]
    _ = M⁻¹ := Matrix.one_mul _
where
  posDef_infoMatrix_amp_ne {θ : Param 1} (hpd : (infoMatrix θ).PosDef) :
      ∀ k : Fin 1, (ampA θ k, ampB θ k) ≠ (0, 0) := fun k h ↦ by
    let v : Fin 1 × Fin 4 → ℝ := fun x ↦ if x.2 = 2 then 1 else 0
    have hv : v ≠ 0 := fun hv0 ↦ by
      have := congr_fun hv0 (k, 2)
      simp [v] at this
    have hpos := hpd.dotProduct_mulVec_pos hv
    rw [star_trivial, dotProduct_mulVec_infoMatrix_eq, Fin.sum_univ_one] at hpos
    have hA0 : ampA θ 0 = 0 := by simpa [Fin.eq_zero k] using congrArg Prod.fst h
    have hB0 : ampB θ 0 = 0 := by simpa [Fin.eq_zero k] using congrArg Prod.snd h
    simp only [hA0, hB0, dotProduct_mulVec_infoBlock_eq, v] at hpos
    norm_num at hpos

/-- **Theorem 2** (`SC_AN.tex`, `\label{theorem:2}`): For the single-component ($p = 1$) model,
under `IsInteriorParamOne K θ₀`, nonvanishing amplitude $(A^0, B^0) \neq (0, 0)$,
`IsLADNoise P ε g`, and $g(0) > 0$, the rate-scaled LAD estimator
$(\sqrt{TS}(\hat{A}_{T,S} - A^0), \sqrt{TS}(\hat{B}_{T,S} - B^0),
T^{3/2} S^{1/2}(\hat{\lambda}_{T,S} - \lambda^0), S^{3/2} T^{1/2}(\hat{\mu}_{T,S} - \mu^0))$
converges in distribution as $\min\{T, S\} \to \infty$ to
$\mathcal{N}_4(0, (4 g(0)^2)^{-1} \Sigma(A^0, B^0)^{-1})$. -/
theorem theorem_2_asymptotic_normality_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Set ℝ} {θ₀ : ParamOne} (hint : IsInteriorParamOne K θ₀)
    (hAB : (ampA₁ θ₀, ampB₁ θ₀) ≠ (0, 0)) {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) (hg0 : 0 < g 0)
    {θ_hat : ℕ → ℕ → Ω → ParamOne} (hmeas : ∀ T S, Measurable (θ_hat T S))
    (hmin : ∀ T S ω, θ_hat T S ω ∈ paramBoxOne K ∧
      IsMinOn (ladObjectiveOne (observedSignal (oneBlockEquiv.symm θ₀) ε) T S ω)
        (paramBoxOne K) (θ_hat T S ω))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ParamOne}
    (hZ : HasLaw Z (multivariateGaussian 0
      ((4 * g 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹)) P') :
    TendstoInDistribution
      (fun q : ℕ × ℕ ↦ fun ω ↦
        (WithLp.toLp 2
          ![Real.sqrt ((q.1 : ℝ) * q.2) * (ampA₁ (θ_hat q.1 q.2 ω) - ampA₁ θ₀),
            Real.sqrt ((q.1 : ℝ) * q.2) * (ampB₁ (θ_hat q.1 q.2 ω) - ampB₁ θ₀),
            ((q.1 : ℝ) ^ ((3 : ℝ) / 2) * (q.2 : ℝ) ^ ((1 : ℝ) / 2)) *
              (freqL₁ (θ_hat q.1 q.2 ω) - freqL₁ θ₀),
            ((q.2 : ℝ) ^ ((3 : ℝ) / 2) * (q.1 : ℝ) ^ ((1 : ℝ) / 2)) *
              (freqM₁ (θ_hat q.1 q.2 ω) - freqM₁ θ₀)] : ParamOne))
      (atTop ×ˢ atTop) Z (fun _ ↦ P) P' := by
  let θ₀' : Param 1 := oneBlockEquiv.symm θ₀
  let θ_hat' : ℕ → ℕ → Ω → Param 1 := fun T S ω ↦ oneBlockEquiv.symm (θ_hat T S ω)
  have hint' : IsInteriorParam K θ₀' := by
    rw [← isInteriorParamOne_oneBlockEquiv_iff]
    simpa [θ₀'] using hint
  have hid' : IsIdentifiableMultiParam θ₀' :=
    ⟨fun k ↦ by simpa [θ₀'] using hAB, fun m n hmn ↦ absurd (Subsingleton.elim m n) hmn⟩
  have hmeas' : ∀ T S, Measurable (θ_hat' T S) := fun T S ↦
    oneBlockEquiv.symm.continuous.measurable.comp (hmeas T S)
  have hmin' : ∀ T S ω, θ_hat' T S ω ∈ paramBox K 1 ∧
      IsMinOn (ladObjective (observedSignal θ₀' ε) T S ω) (paramBox K 1) (θ_hat' T S ω) :=
    fun T S ω ↦
      ⟨oneBlockEquiv_mem_paramBoxOne_iff.mp (by simpa [θ_hat'] using (hmin T S ω).1),
       fun θ hθ ↦ by
         have hle := (hmin T S ω).2 (oneBlockEquiv_mem_paramBoxOne_iff.mpr hθ)
         simpa [θ_hat', ladObjective_oneBlockEquiv_symm] using hle⟩
  have halign' : ∀ T S ω, alignPerm θ₀' (θ_hat' T S ω) = 1 := fun _ _ _ ↦ Subsingleton.elim _ _
  let Z' : Ω' → Param 1 := fun ω' ↦ oneBlockEquiv.symm (Z ω')
  have hpd : (infoMatrix θ₀').PosDef := posDef_infoMatrix hid'.1
  have hpd_block : (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).PosDef := posDef_infoBlock hAB
  have hpsd_inv : ((4 * g 0 ^ 2)⁻¹ • (infoMatrix θ₀')⁻¹).PosSemidef :=
    hpd.inv.posSemidef.smul (by positivity)
  have hpsd_block_inv : ((4 * g 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹).PosSemidef :=
    hpd_block.inv.posSemidef.smul (by positivity)
  have hsubmat : ((4 * g 0 ^ 2)⁻¹ • (infoMatrix θ₀')⁻¹).submatrix
      (fun j : Fin 4 ↦ ((0 : Fin 1), j)) (fun j : Fin 4 ↦ ((0 : Fin 1), j)) =
      (4 * g 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹ := by
    rw [Matrix.submatrix_smul]
    exact congrArg ((4 * g 0 ^ 2)⁻¹ • ·)
      (by simpa [θ₀', oneBlockEquiv.apply_symm_apply] using inv_submatrix_oneBlock hpd)
  have hsubmat' : ((4 * g 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹).submatrix
      (fun x : Fin 1 × Fin 4 ↦ x.2) (fun x : Fin 1 × Fin 4 ↦ x.2) =
      (4 * g 0 ^ 2)⁻¹ • (infoMatrix θ₀')⁻¹ := by
    ext ⟨k₁, i⟩ ⟨k₂, j⟩
    have hk1 : k₁ = 0 := Fin.eq_zero k₁
    have hk2 : k₂ = 0 := Fin.eq_zero k₂
    subst hk1; subst hk2
    have h1 := congr_fun (congr_fun hsubmat i) j
    simpa using h1.symm
  have hZ' : HasLaw Z' (multivariateGaussian 0 ((4 * g 0 ^ 2)⁻¹ • (infoMatrix θ₀')⁻¹)) P' := by
    refine ⟨oneBlockEquiv.symm.continuous.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
    have hcomp_eq : Z' = (fun x : ParamOne ↦ WithLp.toLp 2 fun k : Fin 1 × Fin 4 ↦ x k.2) ∘ Z :=
      funext fun ω' ↦ by ext ⟨k, j⟩; simp [Z', oneBlockEquiv_symm_apply]
    have hmeas_reidx : Measurable
        (fun x : ParamOne ↦ WithLp.toLp 2 fun k : Fin 1 × Fin 4 ↦ x k.2) := by fun_prop
    rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hmeas_reidx.aemeasurable hZ.aemeasurable,
      hZ.map_eq]
    have hmap_comp := TauCeti.Probability.map_comp_multivariateGaussian (0 : ParamOne)
      hpsd_block_inv (fun k : Fin 1 × Fin 4 ↦ k.2)
    have hzero_eq : (WithLp.toLp 2 fun k : Fin 1 × Fin 4 ↦ (0 : ParamOne) k.2) = (0 : Param 1) := by
      ext ⟨_, _⟩; rfl
    rw [hmap_comp, hzero_eq, hsubmat']
  have hclt4 := theorem_4_asymptotic_normality_multi_of_aligned hint' hid' hnoise hg0
    hmeas' hmin' halign' hZ'
  have hcomp := hclt4.continuous_comp oneBlockEquiv.continuous
  refine hcomp.congr (fun q ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω' ↦ ?_)
  · simp only [Function.comp_def]
    ext j
    fin_cases j <;>
      simp [oneBlockEquiv_apply, rateScale_apply, rateFactor_def, θ_hat', θ₀',
        ampA₁_eq, ampB₁_eq, freqL₁_eq, freqM₁_eq, mul_sub]
  · simp [Z']

end Papers.arxiv_2301_03229

end
