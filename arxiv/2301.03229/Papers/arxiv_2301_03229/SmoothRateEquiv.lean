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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_03229.Model
public import Papers.arxiv_2301_03229.SmoothApprox
public import Papers.arxiv_2301_03229.SmoothHessian

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2301_03229.SignalIdentifiability
import Papers.arxiv_2301_03229.StrongConsistency
import TauCeti.Probability.Density

/-!
# Uniform Smoothed Hessian Convergence and Asymptotic Rate Equivalence

Formalization in Lean 4 with standard axioms of the uniform convergence in probability of the
rescaled smoothed Hessian $Z_{T,S}(\theta) = (TS)\, D_{T,S}^{-1} \nabla^2 Q^*_{T,S}(\theta)
D_{T,S}^{-1}$ on shrinking frequency-scaled neighborhoods of $\theta_0$, the second-order Taylor
expansion of $Q^*_{T,S}(\hat{\theta}_{T,S}) - Q^*_{T,S}(\theta'_{T,S})$, and the joint
asymptotic rate equivalence $D_{T,S}(\hat{\theta}_{T,S} - \theta'_{T,S}) = o_p(1)$ in Roy, Mitra,
and Archak (`arXiv:2301.03229v1`).

## Main declarations

* `hasDerivAt_smoothLADObj_line`, `hasDerivAt_smoothLADGrad_line`,
  `rescaledSmoothGrad_sub_eq_integral_hessian`, `ts_smoothLADObj_sub_eq_integral_hessian`
* `ae_tendsto_freqScale_sub_zero_of_ladMinimizer`,
  `ae_tendsto_freqScale_sub_zero_of_smoothMinimizer`,
  `smoothLADGrad_eq_zero_of_isMinOn_of_mem_interior`,
  `ae_eventually_smoothLADGrad_eq_zero`

## Source correspondence

* `appendix.tex` (`\label{Appendix:2}`, L119–211, Eq. `(6)`–`(13)`):
  all declarations above.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

/-! ### 1. Directional derivatives and integral Taylor formulas for `smoothLADObj` -/

private lemma hasDerivAt_sinusoidSignal_line {p : ℕ} (θ₁ v : Param p) (t s : ℕ) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ sinusoidSignal (θ₁ + r • v) t s)
      (∑ x : Fin p × Fin 4, signalPartial (θ₁ + u • v) x t s * v x) u := by
  have hterm : ∀ k : Fin p,
      HasDerivAt
        (fun r : ℝ ↦
          ampA (θ₁ + r • v) k * Real.cos (freqL (θ₁ + r • v) k * t + freqM (θ₁ + r • v) k * s) +
          ampB (θ₁ + r • v) k * Real.sin (freqL (θ₁ + r • v) k * t + freqM (θ₁ + r • v) k * s))
        (∑ j : Fin 4, signalPartial (θ₁ + u • v) (k, j) t s * v (k, j)) u := fun k ↦ by
    have hA : HasDerivAt (fun r : ℝ ↦ ampA (θ₁ + r • v) k) (v (k, 0)) u := by
      simpa [ampA_eq] using ((hasDerivAt_id u).smul_const (v (k, 0))).const_add (θ₁ (k, 0))
    have hB : HasDerivAt (fun r : ℝ ↦ ampB (θ₁ + r • v) k) (v (k, 1)) u := by
      simpa [ampB_eq] using ((hasDerivAt_id u).smul_const (v (k, 1))).const_add (θ₁ (k, 1))
    have hL : HasDerivAt (fun r : ℝ ↦ freqL (θ₁ + r • v) k) (v (k, 2)) u := by
      simpa [freqL_eq] using ((hasDerivAt_id u).smul_const (v (k, 2))).const_add (θ₁ (k, 2))
    have hM : HasDerivAt (fun r : ℝ ↦ freqM (θ₁ + r • v) k) (v (k, 3)) u := by
      simpa [freqM_eq] using ((hasDerivAt_id u).smul_const (v (k, 3))).const_add (θ₁ (k, 3))
    have hφ : HasDerivAt (fun r : ℝ ↦ freqL (θ₁ + r • v) k * t + freqM (θ₁ + r • v) k * s)
        (v (k, 2) * t + v (k, 3) * s) u :=
      (hL.mul_const (t : ℝ)).add (hM.mul_const (s : ℝ))
    have hcos := (Real.hasDerivAt_cos _).comp u hφ
    have hsin := (Real.hasDerivAt_sin _).comp u hφ
    refine ((hA.mul hcos).add (hB.mul hsin)).congr_deriv ?_
    simp only [Fin.sum_univ_four, signalPartial_def, freqFactor_def, Function.comp_def]
    ring
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  refine hsum.congr_deriv ?_
  rw [Fintype.sum_prod_type]

private lemma hasDerivAt_signalPartial_line {p : ℕ} (θ₁ v : Param p)
    (x₁ : Fin p × Fin 4) (t s : ℕ) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ signalPartial (θ₁ + r • v) x₁ t s)
      (∑ x₂ : Fin p × Fin 4, signalSecondPartial (θ₁ + u • v) x₁ x₂ t s * v x₂) u := by
  obtain ⟨k, j₁⟩ := x₁
  have hA : HasDerivAt (fun r : ℝ ↦ ampA (θ₁ + r • v) k) (v (k, 0)) u := by
    simpa [ampA_eq] using ((hasDerivAt_id u).smul_const (v (k, 0))).const_add (θ₁ (k, 0))
  have hB : HasDerivAt (fun r : ℝ ↦ ampB (θ₁ + r • v) k) (v (k, 1)) u := by
    simpa [ampB_eq] using ((hasDerivAt_id u).smul_const (v (k, 1))).const_add (θ₁ (k, 1))
  have hL : HasDerivAt (fun r : ℝ ↦ freqL (θ₁ + r • v) k) (v (k, 2)) u := by
    simpa [freqL_eq] using ((hasDerivAt_id u).smul_const (v (k, 2))).const_add (θ₁ (k, 2))
  have hM : HasDerivAt (fun r : ℝ ↦ freqM (θ₁ + r • v) k) (v (k, 3)) u := by
    simpa [freqM_eq] using ((hasDerivAt_id u).smul_const (v (k, 3))).const_add (θ₁ (k, 3))
  have hφ : HasDerivAt (fun r : ℝ ↦ freqL (θ₁ + r • v) k * t + freqM (θ₁ + r • v) k * s)
      (v (k, 2) * t + v (k, 3) * s) u :=
    (hL.mul_const (t : ℝ)).add (hM.mul_const (s : ℝ))
  have hcos := (Real.hasDerivAt_cos _).comp u hφ
  have hsin := (Real.hasDerivAt_sin _).comp u hφ
  have hrhs : (∑ x₂ : Fin p × Fin 4, signalSecondPartial (θ₁ + u • v) (k, j₁) x₂ t s * v x₂) =
      ∑ j₂ : Fin 4, signalSecondPartial (θ₁ + u • v) (k, j₁) (k, j₂) t s * v (k, j₂) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k
      (fun k' _ hk' ↦ Finset.sum_eq_zero fun j₂ _ ↦ by
        simp [signalSecondPartial_def, Ne.symm hk'])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  rw [hrhs]
  fin_cases j₁ <;>
    simp only [signalPartial_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · refine (hcos.const_mul (freqFactor t s 0)).congr_deriv ?_
    simp only [Fin.sum_univ_four, signalSecondPartial_def, freqFactor_def, ↓reduceIte]
    ring
  · refine (hsin.const_mul (freqFactor t s 1)).congr_deriv ?_
    simp only [Fin.sum_univ_four, signalSecondPartial_def, freqFactor_def, ↓reduceIte]
    ring
  · have hd := ((hA.neg.mul hsin).add (hB.mul hcos)).const_mul (freqFactor t s 2)
    refine hd.congr_deriv ?_
    simp only [Fin.sum_univ_four, signalSecondPartial_def, freqFactor_def, ↓reduceIte,
      Function.comp_def, Pi.neg_apply]
    ring
  · have hd := ((hA.neg.mul hsin).add (hB.mul hcos)).const_mul (freqFactor t s 3)
    refine hd.congr_deriv ?_
    simp only [Fin.sum_univ_four, signalSecondPartial_def, freqFactor_def, ↓reduceIte,
      Function.comp_def, Pi.neg_apply]
    ring

/-- First directional derivative of $u \mapsto Q^*_{T,S}(\omega, \theta_1 + u v)$ (`appendix.tex`
L120–128). -/
theorem hasDerivAt_smoothLADObj_line {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω) (θ₁ v : Param p) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ smoothLADObj y T S ω (θ₁ + r • v))
      (∑ x : Fin p × Fin 4, smoothLADGrad y T S ω (θ₁ + u • v) x * v x) u := by
  have hβ : 0 < smoothRate T S := smoothRate_pos hT hS
  have hterm : ∀ t s,
      HasDerivAt
        (fun r : ℝ ↦ smoothAbs (smoothRate T S) (y t s ω - sinusoidSignal (θ₁ + r • v) t s))
        (-smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal (θ₁ + u • v) t s) *
          ∑ x : Fin p × Fin 4, signalPartial (θ₁ + u • v) x t s * v x) u := fun t s ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ y t s ω - sinusoidSignal (θ₁ + r • v) t s)
        (-(∑ x : Fin p × Fin 4, signalPartial (θ₁ + u • v) x t s * v x)) u :=
      (hasDerivAt_sinusoidSignal_line θ₁ v t s u).const_sub (y t s ω)
    exact ((hasDerivAt_smoothAbs hβ _).comp u hsub).congr_deriv (by ring)
  have hsum := (HasDerivAt.fun_sum fun t (_ : t ∈ Finset.Icc 1 T) ↦
    HasDerivAt.fun_sum fun s (_ : s ∈ Finset.Icc 1 S) ↦ hterm t s).const_mul ((T * S : ℝ)⁻¹)
  refine hsum.congr_deriv ?_
  simp only [smoothLADGrad_apply, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.Icc 1 S) (t := Finset.univ)]
  rw [Finset.sum_comm (s := Finset.Icc 1 T) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Directional derivative of each gradient coordinate
$u \mapsto (\nabla Q^*_{T,S}(\omega, \theta_1 + u v))_{x_1}$ (`appendix.tex` L128–131). -/
theorem hasDerivAt_smoothLADGrad_line {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω) (θ₁ v : Param p)
    (x₁ : Fin p × Fin 4) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ smoothLADGrad y T S ω (θ₁ + r • v) x₁)
      (∑ x₂ : Fin p × Fin 4, smoothLADHessian y T S ω (θ₁ + u • v) x₁ x₂ * v x₂) u := by
  have hβ : 0 < smoothRate T S := smoothRate_pos hT hS
  have hterm : ∀ t s,
      HasDerivAt
        (fun r : ℝ ↦
          smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal (θ₁ + r • v) t s) *
            signalPartial (θ₁ + r • v) x₁ t s)
        ((-smoothAbsDeriv2 (smoothRate T S) (y t s ω - sinusoidSignal (θ₁ + u • v) t s) *
            ∑ x₂ : Fin p × Fin 4, signalPartial (θ₁ + u • v) x₂ t s * v x₂) *
          signalPartial (θ₁ + u • v) x₁ t s +
        smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal (θ₁ + u • v) t s) *
          ∑ x₂ : Fin p × Fin 4, signalSecondPartial (θ₁ + u • v) x₁ x₂ t s * v x₂) u := fun t s ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ y t s ω - sinusoidSignal (θ₁ + r • v) t s)
        (-(∑ x₂ : Fin p × Fin 4, signalPartial (θ₁ + u • v) x₂ t s * v x₂)) u :=
      (hasDerivAt_sinusoidSignal_line θ₁ v t s u).const_sub (y t s ω)
    have hd1 : HasDerivAt
        (fun r : ℝ ↦ smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal (θ₁ + r • v) t s))
        (-smoothAbsDeriv2 (smoothRate T S) (y t s ω - sinusoidSignal (θ₁ + u • v) t s) *
          ∑ x₂ : Fin p × Fin 4, signalPartial (θ₁ + u • v) x₂ t s * v x₂) u :=
      ((hasDerivAt_smoothAbsDeriv hβ _).comp u hsub).congr_deriv (by ring)
    exact hd1.mul (hasDerivAt_signalPartial_line θ₁ v x₁ t s u)
  have hsum := (HasDerivAt.fun_sum fun t (_ : t ∈ Finset.Icc 1 T) ↦
    HasDerivAt.fun_sum fun s (_ : s ∈ Finset.Icc 1 S) ↦ hterm t s).const_mul (-((T * S : ℝ)⁻¹))
  refine hsum.congr_deriv ?_
  simp only [smoothLADHessian_apply, Finset.mul_sum, Finset.sum_mul, mul_add,
    ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_comm (s := Finset.Icc 1 S) (t := Finset.univ)]
  rw [Finset.sum_comm (s := Finset.Icc 1 T) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun x₂ _ ↦
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cont_ampA {p : ℕ} (k : Fin p) :
    Continuous (fun θ : Param p ↦ ampA θ k) := by
  change Continuous (fun θ : Param p ↦ θ (k, 0))
  fun_prop

private lemma cont_ampB {p : ℕ} (k : Fin p) :
    Continuous (fun θ : Param p ↦ ampB θ k) := by
  change Continuous (fun θ : Param p ↦ θ (k, 1))
  fun_prop

private lemma cont_freqL {p : ℕ} (k : Fin p) :
    Continuous (fun θ : Param p ↦ freqL θ k) := by
  change Continuous (fun θ : Param p ↦ θ (k, 2))
  fun_prop

private lemma cont_freqM {p : ℕ} (k : Fin p) :
    Continuous (fun θ : Param p ↦ freqM θ k) := by
  change Continuous (fun θ : Param p ↦ θ (k, 3))
  fun_prop

private lemma cont_phase {p : ℕ} (k : Fin p) (t s : ℕ) :
    Continuous (fun θ : Param p ↦ freqL θ k * t + freqM θ k * s) :=
  ((cont_freqL k).mul continuous_const).add ((cont_freqM k).mul continuous_const)

private lemma cont_sinusoidSignal {p : ℕ} (t s : ℕ) :
    Continuous (fun θ : Param p ↦ sinusoidSignal θ t s) :=
  cont_finset_sum _ _ fun k _ ↦
    ((cont_ampA k).mul (Real.continuous_cos.comp (cont_phase k t s))).add
      ((cont_ampB k).mul (Real.continuous_sin.comp (cont_phase k t s)))

private lemma cont_signalPartial {p : ℕ} (x : Fin p × Fin 4) (t s : ℕ) :
    Continuous (fun θ : Param p ↦ signalPartial θ x t s) := by
  obtain ⟨k, j⟩ := x
  fin_cases j <;>
    simp only [signalPartial_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact continuous_const.mul (Real.continuous_cos.comp (cont_phase k t s))
  · exact continuous_const.mul (Real.continuous_sin.comp (cont_phase k t s))
  · exact continuous_const.mul
      (((cont_ampA k).neg.mul (Real.continuous_sin.comp (cont_phase k t s))).add
        ((cont_ampB k).mul (Real.continuous_cos.comp (cont_phase k t s))))
  · exact continuous_const.mul
      (((cont_ampA k).neg.mul (Real.continuous_sin.comp (cont_phase k t s))).add
        ((cont_ampB k).mul (Real.continuous_cos.comp (cont_phase k t s))))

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
        (((cont_ampA k₁).neg.mul (Real.continuous_cos.comp (cont_phase k₁ t s))).sub
          ((cont_ampB k₁).mul (Real.continuous_sin.comp (cont_phase k₁ t s))))
    · exact continuous_const.mul
        (((cont_ampA k₁).neg.mul (Real.continuous_cos.comp (cont_phase k₁ t s))).sub
          ((cont_ampB k₁).mul (Real.continuous_sin.comp (cont_phase k₁ t s))))
    · exact continuous_const.mul (Real.continuous_sin.comp (cont_phase k₁ t s)).neg
    · exact continuous_const.mul (Real.continuous_cos.comp (cont_phase k₁ t s))
    · exact continuous_const.mul
        (((cont_ampA k₁).neg.mul (Real.continuous_cos.comp (cont_phase k₁ t s))).sub
          ((cont_ampB k₁).mul (Real.continuous_sin.comp (cont_phase k₁ t s))))
    · exact continuous_const.mul
        (((cont_ampA k₁).neg.mul (Real.continuous_cos.comp (cont_phase k₁ t s))).sub
          ((cont_ampB k₁).mul (Real.continuous_sin.comp (cont_phase k₁ t s))))
  · simp only [signalSecondPartial_def, hk, ↓reduceIte]; exact continuous_const

private lemma cont_smoothLADHessian_entry {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω) (x₁ x₂ : Fin p × Fin 4) :
    Continuous (fun θ : Param p ↦ smoothLADHessian y T S ω θ x₁ x₂) := by
  have hβ : 0 < smoothRate T S := smoothRate_pos hT hS
  have hd1 : Continuous (smoothAbsDeriv (smoothRate T S)) :=
    Differentiable.continuous fun z ↦ (hasDerivAt_smoothAbsDeriv hβ z).differentiableAt
  have hd2 : Continuous (smoothAbsDeriv2 (smoothRate T S)) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
  simp only [smoothLADHessian_apply]
  refine continuous_const.mul (cont_finset_sum _ _ fun t _ ↦
    cont_finset_sum _ _ fun s _ ↦ ?_)
  have hres : Continuous (fun θ : Param p ↦ y t s ω - sinusoidSignal θ t s) :=
    continuous_const.sub (cont_sinusoidSignal t s)
  exact ((hd2.comp hres).mul ((cont_signalPartial x₁ t s).mul
      (cont_signalPartial x₂ t s))).sub
    ((hd1.comp hres).mul (cont_signalSecondPartial x₁ x₂ t s))

/-- First-order integral mean-value formula for the rescaled smoothed score difference
$(TS)\, D_{T,S}^{-1}(\nabla Q^*_{T,S}(\theta_2) - \nabla Q^*_{T,S}(\theta_1))$ along the line
segment joining $\theta_1$ and $\theta_2$ (`appendix.tex` Eq. `(13)`). -/
theorem rescaledSmoothGrad_sub_eq_integral_hessian {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω) (θ₁ θ₂ : Param p) (x₁ : Fin p × Fin 4) :
    ((T * S : ℝ) * invRateFactor T S x₁.2) *
        (smoothLADGrad y T S ω θ₂ x₁ - smoothLADGrad y T S ω θ₁ x₁) =
      ∫ u in (0 : ℝ)..1,
        ∑ x₂ : Fin p × Fin 4,
          rescaledSmoothHessian y T S ω (θ₁ + u • (θ₂ - θ₁)) x₁ x₂ *
            rateScale T S (θ₂ - θ₁) x₂ := by
  let v : Param p := θ₂ - θ₁
  have hline : Continuous (fun u : ℝ ↦ θ₁ + u • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  let F : ℝ → ℝ := fun u ↦ smoothLADGrad y T S ω (θ₁ + u • v) x₁
  let g : ℝ → ℝ := fun u ↦
    ∑ x₂ : Fin p × Fin 4, smoothLADHessian y T S ω (θ₁ + u • v) x₁ x₂ * v x₂
  have hg_cont : Continuous g :=
    cont_finset_sum _ _ fun x₂ _ ↦
      ((cont_smoothLADHessian_entry y hT hS ω x₁ x₂).comp hline).mul continuous_const
  have hg_deriv : ∀ u : ℝ, HasDerivAt F (g u) u :=
    fun u ↦ hasDerivAt_smoothLADGrad_line y hT hS ω θ₁ v x₁ u
  have hF1 : F 1 = smoothLADGrad y T S ω θ₂ x₁ := by simp [F, v]
  have hF0 : F 0 = smoothLADGrad y T S ω θ₁ x₁ := by simp [F]
  have hftc : smoothLADGrad y T S ω θ₂ x₁ - smoothLADGrad y T S ω θ₁ x₁ =
      ∫ u in (0 : ℝ)..1, g u := by
    rw [← hF1, ← hF0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hg_deriv u) (hg_cont.intervalIntegrable _ _)).symm
  rw [hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [g]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  simp only [rescaledSmoothHessian_apply, rateScale_apply, v]
  have hinv : invRateFactor T S x₂.2 * rateFactor T S x₂.2 = 1 := by
    rw [mul_comm]; exact rateFactor_mul_invRateFactor hT hS x₂.2
  calc ((T * S : ℝ) * invRateFactor T S x₁.2) *
        (smoothLADHessian y T S ω (θ₁ + u • (θ₂ - θ₁)) x₁ x₂ * (θ₂ - θ₁) x₂)
      = 1 * (((T * S : ℝ) * invRateFactor T S x₁.2) *
          (smoothLADHessian y T S ω (θ₁ + u • (θ₂ - θ₁)) x₁ x₂ * (θ₂ - θ₁) x₂)) := by ring
    _ = (invRateFactor T S x₂.2 * rateFactor T S x₂.2) *
          (((T * S : ℝ) * invRateFactor T S x₁.2) *
            (smoothLADHessian y T S ω (θ₁ + u • (θ₂ - θ₁)) x₁ x₂ * (θ₂ - θ₁) x₂)) := by
          rw [hinv]
    _ = (((T * S : ℝ) * (invRateFactor T S x₁.2 * invRateFactor T S x₂.2)) *
          smoothLADHessian y T S ω (θ₁ + u • (θ₂ - θ₁)) x₁ x₂) *
          (rateFactor T S x₂.2 * (θ₂ - θ₁) x₂) := by ring

/-- Second-order integral Taylor expansion of $(TS)(Q^*_{T,S}(\theta_2) - Q^*_{T,S}(\theta_1))$
around a stationary point $\theta_1$ where $\nabla Q^*_{T,S}(\theta_1) = 0$
(`appendix.tex` Eq. `(7)`–`(8)`). -/
theorem ts_smoothLADObj_sub_eq_integral_hessian {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω) (θ₁ θ₂ : Param p)
    (hstat : smoothLADGrad y T S ω θ₁ = 0) :
    ((T * S : ℝ)) * (smoothLADObj y T S ω θ₂ - smoothLADObj y T S ω θ₁) =
      ∫ u in (0 : ℝ)..1, (1 - u) *
        ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
          rateScale T S (θ₂ - θ₁) x₁ *
            (rescaledSmoothHessian y T S ω (θ₁ + u • (θ₂ - θ₁)) x₁ x₂ *
              rateScale T S (θ₂ - θ₁) x₂) := by
  let v : Param p := θ₂ - θ₁
  have hline : Continuous (fun u : ℝ ↦ θ₁ + u • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  let f : ℝ → ℝ := fun u ↦ smoothLADObj y T S ω (θ₁ + u • v)
  let f' : ℝ → ℝ := fun u ↦ ∑ x : Fin p × Fin 4, smoothLADGrad y T S ω (θ₁ + u • v) x * v x
  let f'' : ℝ → ℝ := fun u ↦
    ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
      v x₁ * (smoothLADHessian y T S ω (θ₁ + u • v) x₁ x₂ * v x₂)
  have hf' : ∀ u, HasDerivAt f (f' u) u := fun u ↦ hasDerivAt_smoothLADObj_line y hT hS ω θ₁ v u
  have hf'' : ∀ u, HasDerivAt f' (f'' u) u := fun u ↦ by
    have hsum := HasDerivAt.fun_sum fun x₁ (_ : x₁ ∈ Finset.univ) ↦
      (hasDerivAt_smoothLADGrad_line y hT hS ω θ₁ v x₁ u).mul_const (v x₁)
    refine hsum.congr_deriv ?_
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x₂ _ ↦ by ring
  have hf''_cont : Continuous f'' :=
    cont_finset_sum _ _ fun x₁ _ ↦ cont_finset_sum _ _ fun x₂ _ ↦
      continuous_const.mul
        (((cont_smoothLADHessian_entry y hT hS ω x₁ x₂).comp hline).mul
          continuous_const)
  have hibp : ∫ u in (0 : ℝ)..1, (1 - u) * f'' u = f 1 - f 0 - f' 0 := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ (r - 1) * f' r - f r) ((u - 1) * f'' u) u := fun u _ ↦ by
      have h1 := (((hasDerivAt_id u).sub_const 1).mul (hf'' u)).sub (hf' u)
      refine h1.congr_deriv ?_
      simp only [id_eq]
      ring
    have hint_ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_id.sub continuous_const).mul hf''_cont).intervalIntegrable _ _)
    have hneg : ∫ u in (0 : ℝ)..1, (1 - u) * f'' u = - ∫ u in (0 : ℝ)..1, (u - 1) * f'' u := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hneg, hint_ibp]; ring
  have hf0' : f' 0 = 0 := by
    dsimp only [f']
    rw [zero_smul, add_zero, hstat]
    simp
  have hf1 : f 1 = smoothLADObj y T S ω θ₂ := by simp [f, v]
  have hf0 : f 0 = smoothLADObj y T S ω θ₁ := by simp [f]
  have hobj_eq : smoothLADObj y T S ω θ₂ - smoothLADObj y T S ω θ₁ =
      ∫ u in (0 : ℝ)..1, (1 - u) * f'' u := by
    rw [hibp, hf1, hf0, hf0', sub_zero]
  rw [hobj_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [f'']
  rw [← mul_assoc, mul_comm ((T * S : ℝ)) (1 - u), mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  simp only [rescaledSmoothHessian_apply, rateScale_apply, v]
  have hinv1 : invRateFactor T S x₁.2 * rateFactor T S x₁.2 = 1 := by
    rw [mul_comm]; exact rateFactor_mul_invRateFactor hT hS x₁.2
  have hinv2 : invRateFactor T S x₂.2 * rateFactor T S x₂.2 = 1 := by
    rw [mul_comm]; exact rateFactor_mul_invRateFactor hT hS x₂.2
  calc ((T * S : ℝ)) * (v x₁ * (smoothLADHessian y T S ω (θ₁ + u • v) x₁ x₂ * v x₂))
      = 1 * (1 * (((T * S : ℝ)) *
          (v x₁ * (smoothLADHessian y T S ω (θ₁ + u • v) x₁ x₂ * v x₂)))) := by ring
    _ = (invRateFactor T S x₁.2 * rateFactor T S x₁.2) *
          ((invRateFactor T S x₂.2 * rateFactor T S x₂.2) *
            (((T * S : ℝ)) * (v x₁ * (smoothLADHessian y T S ω (θ₁ + u • v) x₁ x₂ * v x₂)))) := by
          rw [hinv1, hinv2]
    _ = (rateFactor T S x₁.2 * v x₁) *
          (((T * S : ℝ) * (invRateFactor T S x₁.2 * invRateFactor T S x₂.2)) *
            smoothLADHessian y T S ω (θ₁ + u • v) x₁ x₂ * (rateFactor T S x₂.2 * v x₂)) := by ring

/-! ### 2. Frequency-scaled convergence of LAD and smoothed LAD minimizers -/

private lemma exists_ampBound_of_isCompact {K : Set ℝ} (hK : IsCompact K) :
    ∃ R > 0, ∀ x ∈ K, |x| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R₀ 1, by positivity, fun x hx ↦ ?_⟩
  have hdist := mem_closedBall_zero_iff.mp (hR₀ hx)
  rw [Real.norm_eq_abs] at hdist
  exact hdist.trans (le_max_left R₀ 1)

private lemma abs_sinusoidSignal_le {p : ℕ} {R : ℝ} (hR : 0 ≤ R) {θ : Param p}
    (hθ : θ ∈ paramBox (Set.Icc (-R) R) p) (t s : ℕ) :
    |sinusoidSignal θ t s| ≤ 2 * (p : ℝ) * R := by
  have hsig_def : sinusoidSignal θ t s =
      ∑ k : Fin p, (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
        ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)) := rfl
  rw [hsig_def]
  calc |∑ k : Fin p, (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
          ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s))|
      ≤ ∑ k : Fin p, |ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
          ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin p, (2 * R) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        obtain ⟨hA, hB, _, _⟩ := hθ k
        calc |ampA θ k * Real.cos _ + ampB θ k * Real.sin _|
            ≤ |ampA θ k * Real.cos _| + |ampB θ k * Real.sin _| := abs_add_le _ _
          _ = |ampA θ k| * |Real.cos _| + |ampB θ k| * |Real.sin _| := by rw [abs_mul, abs_mul]
          _ ≤ R * 1 + R * 1 := add_le_add
              (mul_le_mul (abs_le.mpr hA) (Real.abs_cos_le_one _) (abs_nonneg _) hR)
              (mul_le_mul (abs_le.mpr hB) (Real.abs_sin_le_one _) (abs_nonneg _) hR)
          _ = 2 * R := by ring
    _ = 2 * (p : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma paramBox_subset_Icc {K : Set ℝ} {R : ℝ} (hKR : ∀ x ∈ K, |x| ≤ R) (p : ℕ) :
    paramBox K p ⊆ paramBox (Set.Icc (-R) R) p := fun _ hθ k ↦
  ⟨abs_le.mp (hKR _ (hθ k).1), abs_le.mp (hKR _ (hθ k).2.1), (hθ k).2.2.1, (hθ k).2.2.2⟩

private lemma abs_signalDiff_le {p : ℕ} {R : ℝ} (hR : 0 ≤ R) {θ₀ θ : Param p}
    (hθ₀ : θ₀ ∈ paramBox (Set.Icc (-R) R) p) (hθ : θ ∈ paramBox (Set.Icc (-R) R) p)
    (t s : ℕ) :
    |signalDiff θ₀ θ t s| ≤ 4 * (p : ℝ) * R + 1 := by
  rw [signalDiff_def]
  calc |sinusoidSignal θ₀ t s - sinusoidSignal θ t s|
      ≤ |sinusoidSignal θ₀ t s| + |sinusoidSignal θ t s| := abs_sub _ _
    _ ≤ 2 * (p : ℝ) * R + 2 * (p : ℝ) * R :=
        add_le_add (abs_sinusoidSignal_le hR hθ₀ t s) (abs_sinusoidSignal_le hR hθ t s)
    _ ≤ 4 * (p : ℝ) * R + 1 := by linarith

private lemma abs_ladIncrement_le_abs_signalDiff {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) (t s : ℕ) (ω : Ω) (θ : Param p) :
    |ladIncrement θ₀ ε t s ω θ| ≤ |signalDiff θ₀ θ t s| :=
  (abs_abs_sub_abs_le_abs_sub (signalDiff θ₀ θ t s + ε (t, s) ω) (ε (t, s) ω)).trans_eq
    (by rw [add_sub_cancel_right])

private lemma integrable_ladIncrement {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    (θ₀ θ : Param p) (t s : ℕ) :
    Integrable (fun ω ↦ ladIncrement θ₀ ε t s ω θ) P :=
  Integrable.of_bound ((continuous_abs.measurable.comp ((hnoise.measurable t s).const_add _)).sub
    (continuous_abs.measurable.comp (hnoise.measurable t s))).aestronglyMeasurable
    |signalDiff θ₀ θ t s| (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_ladIncrement_le_abs_signalDiff θ₀ ε t s ω θ)

private lemma integral_centeredLADObj_eq_avg {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) (θ₀ θ : Param p) (T S : ℕ) :
    ∫ ω, centeredLADObj θ₀ ε T S ω θ ∂P =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        ∫ ω, ladIncrement θ₀ ε t s ω θ ∂P := by
  simp_rw [centeredLADObj_eq_avg, integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun t _ ↦
    integrable_finsetSum _ fun s _ ↦ integrable_ladIncrement hnoise θ₀ θ t s]
  exact Finset.sum_congr rfl fun t _ ↦
    integral_finsetSum _ fun s _ ↦ integrable_ladIncrement hnoise θ₀ θ t s

private lemma exists_gap_expectation_centeredLADObj_freqScale {p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ T S : ℕ, N₀ ≤ T → N₀ ≤ S →
      ∀ θ ∈ paramBox K p,
        (∀ σ : Equiv.Perm (Fin p), ε₀ ≤ ‖freqScale T S (permuteParam σ θ - θ₀)‖) →
        η ≤ ∫ ω, centeredLADObj θ₀ ε T S ω θ ∂P := by
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨1, zero_lt_one, 1, fun T S _ _ θ _ hfar ↦ ?_⟩
    have heq : freqScale T S (permuteParam (1 : Equiv.Perm (Fin 0)) θ - θ₀) = 0 := by
      ext ⟨k, _⟩; exact Fin.elim0 k
    have h0 := hfar 1
    rw [heq, norm_zero] at h0
    linarith
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
  obtain ⟨R, hR, hKR⟩ := exists_ampBound_of_isCompact hint.isCompact
  have hbox_sub := paramBox_subset_Icc hKR p
  have hθ₀_box : θ₀ ∈ paramBox (Set.Icc (-R) R) p := hbox_sub hint.mem_paramBox
  set M := 4 * (p : ℝ) * R + 1
  have hM : 0 < M := by positivity
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ T S : ℕ, (n + 1) ≤ T ∧ (n + 1) ≤ S ∧ ∃ θ ∈ paramBox K p,
      (∀ σ : Equiv.Perm (Fin p), ε₀ ≤ ‖freqScale T S (permuteParam σ θ - θ₀)‖) ∧
      ∫ ω, centeredLADObj θ₀ ε T S ω θ ∂P < 1 / ((n : ℝ) + 1) :=
    fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity) (n + 1)
  choose T S hT_ge hS_ge θ hθ_mem hθ_far hE_lt using hex
  have hE_nonneg : ∀ n : ℕ, 0 ≤ ∫ ω, centeredLADObj θ₀ ε (T n) (S n) ω (θ n) ∂P := fun n ↦ by
    rw [integral_centeredLADObj_eq_avg hnoise]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦
        expectation_ladIncrement_nonneg hnoise θ₀ (θ n) t s)
  have hE_tendsto :
      Tendsto (fun n ↦ ∫ ω, centeredLADObj θ₀ ε (T n) (S n) ω (θ n) ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall hE_nonneg) (Eventually.of_forall fun n ↦ (hE_lt n).le)
  have hsq_tendsto : Tendsto (fun n ↦
      avgSqSinusoidDiff (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀)
        (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) (T n) (S n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    let δ : ℝ := Real.sqrt (r / 2)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (half_pos hr)
    obtain ⟨c, hc, hsep⟩ := expectation_ladIncrement_ge_sq_sub (p := p) hnoise hM hδ
    have hEv : ∀ᶠ n in atTop,
        ∫ ω, centeredLADObj θ₀ ε (T n) (S n) ω (θ n) ∂P < c * (r / 2) :=
      hE_tendsto.eventually (eventually_lt_nhds (mul_pos hc (half_pos hr)))
    filter_upwards [hEv] with n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (avgSqSinusoidDiff_nonneg _ _ _ _ _ _ _ _ _ _)]
    have hTS_pos : (0 : ℝ) < (T n : ℝ) * S n := by
      have hT1 : (1 : ℝ) ≤ T n := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)).trans (hT_ge n)
      have hS1 : (1 : ℝ) ≤ S n := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)).trans (hS_ge n)
      positivity
    have havg_le : c * (avgSqSinusoidDiff (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀)
        (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) (T n) (S n) - δ ^ 2) ≤
        ∫ ω, centeredLADObj θ₀ ε (T n) (S n) ω (θ n) ∂P := by
      rw [integral_centeredLADObj_eq_avg hnoise, avgSqSinusoidDiff_def]
      have hcard : ∑ _t ∈ Finset.Icc 1 (T n), ∑ _s ∈ Finset.Icc 1 (S n), (1 : ℝ) =
          (T n : ℝ) * S n := by
        simp [Finset.sum_const, Nat.card_Icc]
      have hsum_ge : c * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          signalDiff θ₀ (θ n) t s ^ 2) - (T n : ℝ) * S n * δ ^ 2) ≤
          ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            ∫ ω, ladIncrement θ₀ ε t s ω (θ n) ∂P := by
        calc c * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              signalDiff θ₀ (θ n) t s ^ 2) - (T n : ℝ) * S n * δ ^ 2)
            = ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                c * (signalDiff θ₀ (θ n) t s ^ 2 - δ ^ 2) := by
              rw [← hcard]; simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib,
                Finset.sum_mul, one_mul]
          _ ≤ ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                ∫ ω, ladIncrement θ₀ ε t s ω (θ n) ∂P :=
              Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
                hsep θ₀ (θ n) t s (abs_signalDiff_le hR.le hθ₀_box (hbox_sub (hθ_mem n)) t s)
      have hinv_nn : 0 ≤ ((T n : ℝ) * S n)⁻¹ := inv_nonneg.mpr hTS_pos.le
      calc c * (((T n : ℝ) * S n)⁻¹ *
              (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                (sinusoidEval (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) t s -
                  sinusoidEval (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀) t s) ^ 2) - δ ^ 2)
          = ((T n : ℝ) * S n)⁻¹ * (c * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              signalDiff θ₀ (θ n) t s ^ 2) - (T n : ℝ) * S n * δ ^ 2)) := by
            have hsq_eq : ∀ t s,
                (sinusoidEval (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) t s -
                  sinusoidEval (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀) t s) ^ 2 =
                signalDiff θ₀ (θ n) t s ^ 2 := fun t s ↦ by
              change (sinusoidSignal (θ n) t s - sinusoidSignal θ₀ t s) ^ 2 =
                (sinusoidSignal θ₀ t s - sinusoidSignal (θ n) t s) ^ 2
              ring
            simp_rw [hsq_eq]
            have hinv_mul : ((T n : ℝ) * S n)⁻¹ * ((T n : ℝ) * S n) = 1 :=
              inv_mul_cancel₀ hTS_pos.ne'
            calc c * (((T n : ℝ) * S n)⁻¹ *
                    (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                      signalDiff θ₀ (θ n) t s ^ 2) - δ ^ 2)
                = c * (((T n : ℝ) * S n)⁻¹ *
                    (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                      signalDiff θ₀ (θ n) t s ^ 2) -
                    (((T n : ℝ) * S n)⁻¹ * ((T n : ℝ) * S n)) * δ ^ 2) := by
                  rw [hinv_mul, one_mul]
              _ = ((T n : ℝ) * S n)⁻¹ * (c * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                    signalDiff θ₀ (θ n) t s ^ 2) - (T n : ℝ) * S n * δ ^ 2)) := by ring
        _ ≤ ((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              ∫ ω, ladIncrement θ₀ ε t s ω (θ n) ∂P :=
            mul_le_mul_of_nonneg_left hsum_ge hinv_nn
    have hδ_sq : δ ^ 2 = r / 2 := Real.sq_sqrt (half_pos hr).le
    have hlt1 : avgSqSinusoidDiff (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀)
        (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) (T n) (S n) - δ ^ 2 < r / 2 :=
      (mul_lt_mul_iff_of_pos_left hc).mp (havg_le.trans_lt hn)
    linarith
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.le_add_right n 1).trans (hT_ge n)) tendsto_id
  have hS_top : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.le_add_right n 1).trans (hS_ge n)) tendsto_id
  obtain ⟨σ, hσ⟩ := tendsto_params_of_tendsto_avgSqSinusoidDiff hp
    (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀) hid.1 hint.freqL_mem_Ioo hint.freqM_mem_Ioo hid.2
    hT_top hS_top (fun n ↦ ampA (θ n)) (fun n ↦ ampB (θ n)) (fun n ↦ freqL (θ n))
    (fun n ↦ freqM (θ n))
    (fun n k ↦ ⟨abs_le.mpr (hbox_sub (hθ_mem n) k).1, abs_le.mpr (hbox_sub (hθ_mem n) k).2.1⟩)
    (fun n k ↦ (hθ_mem n k).2.2.1) (fun n k ↦ (hθ_mem n k).2.2.2) hsq_tendsto
  have hfreq_norm :
      Tendsto (fun n ↦ ‖freqScale (T n) (S n) (permuteParam (σ n)⁻¹ (θ n) - θ₀)‖) atTop (𝓝 0) := by
    have hsq_sum : ∀ s : Finset (Fin p × Fin 4),
        Tendsto (fun n ↦ ∑ x ∈ s,
          ‖freqScale (T n) (S n) (permuteParam (σ n)⁻¹ (θ n) - θ₀) x‖ ^ 2) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [show (0 : ℝ) = 0 + 0 by ring]
        refine Tendsto.add ?_ ih
        obtain ⟨k, j⟩ := a
        obtain ⟨hA, hB, hL, hM_lim⟩ := hσ k
        have hcoord : Tendsto
            (fun n ↦ freqScale (T n) (S n) (permuteParam (σ n)⁻¹ (θ n) - θ₀) (k, j))
            atTop (𝓝 0) := by
          have hsymm : ∀ n, (Equiv.symm (σ n)⁻¹) k = (σ n) k := fun n ↦ Equiv.symm_symm (σ n) ▸ rfl
          fin_cases j
          · have h1 := hA.sub_const (ampA θ₀ k)
            simpa [freqScale_apply, freqFactor_def, ampA_eq, hsymm] using h1
          · have h1 := hB.sub_const (ampB θ₀ k)
            simpa [freqScale_apply, freqFactor_def, ampB_eq, hsymm] using h1
          · simpa [freqScale_apply, freqFactor_def, freqL_eq, hsymm, mul_sub] using hL
          · simpa [freqScale_apply, freqFactor_def, freqM_eq, hsymm, mul_sub] using hM_lim
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hcoord).pow 2
    simpa [EuclideanSpace.norm_eq] using (hsq_sum Finset.univ).sqrt
  have hev_lt := hfreq_norm.eventually (eventually_lt_nhds hε₀)
  obtain ⟨n, hn⟩ := hev_lt.exists
  exact not_le_of_gt hn (hθ_far n (σ n)⁻¹)

private lemma exists_perm_separation {p : ℕ} {θ₀ : Param p} (hid : IsIdentifiableMultiParam θ₀) :
    ∃ r_sep > 0, ∀ τ : Equiv.Perm (Fin p), τ ≠ 1 → r_sep ≤ dist (permuteParam τ θ₀) θ₀ := by
  classical
  let S : Finset (Equiv.Perm (Fin p)) := Finset.univ.filter (fun τ ↦ τ ≠ 1)
  by_cases hS : S.Nonempty
  · obtain ⟨τ₀, hτ₀S, hmin⟩ := S.exists_min_image (fun τ ↦ dist (permuteParam τ θ₀) θ₀) hS
    have hne : permuteParam τ₀ θ₀ ≠ θ₀ := by
      intro heq
      have hτ₀_ne : τ₀ ≠ 1 := (Finset.mem_filter.mp hτ₀S).2
      have hk : ∃ k : Fin p, τ₀⁻¹ k ≠ k := by
        by_contra hall; push Not at hall
        apply hτ₀_ne
        refine Equiv.ext fun k ↦ ?_
        have h1 := hall (τ₀ k)
        change τ₀.symm (τ₀ k) = τ₀ k at h1
        rw [Equiv.symm_apply_apply] at h1
        exact h1.symm
      obtain ⟨k, hk⟩ := hk
      have hL : freqL θ₀ (τ₀⁻¹ k) = freqL θ₀ k := by
        simpa [freqL_permuteParam] using congrArg (fun θ ↦ freqL θ k) heq
      have hM : freqM θ₀ (τ₀⁻¹ k) = freqM θ₀ k := by
        simpa [freqM_permuteParam] using congrArg (fun θ ↦ freqM θ k) heq
      exact hid.2 hk (Prod.ext hL hM)
    refine ⟨dist (permuteParam τ₀ θ₀) θ₀, dist_pos.mpr hne, fun τ hτ ↦ ?_⟩
    exact hmin τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩)
  · refine ⟨1, zero_lt_one, fun τ hτ ↦ ?_⟩
    exact absurd ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩⟩ hS

private lemma alignPerm_eq_of_dist_lt {p : ℕ} {θ₀ θ : Param p} {r_sep : ℝ}
    (hsep : ∀ τ : Equiv.Perm (Fin p), τ ≠ 1 → r_sep ≤ dist (permuteParam τ θ₀) θ₀)
    {σ : Equiv.Perm (Fin p)} (hσ : dist (permuteParam σ θ) θ₀ < r_sep / 2) :
    alignPerm θ₀ θ = σ := by
  by_contra hne
  have hle := dist_permuteParam_alignPerm_le θ₀ θ σ
  set σ' := alignPerm θ₀ θ
  have hτ_ne : σ' * σ⁻¹ ≠ 1 := fun h ↦ hne (mul_inv_eq_one.mp h)
  have h1 : dist (permuteParam σ' θ) (permuteParam (σ' * σ⁻¹) θ₀) =
      dist (permuteParam σ θ) θ₀ := by
    rw [permuteParam_mul_apply, dist_permuteParam_permuteParam,
      ← dist_permuteParam_permuteParam σ θ (permuteParam σ⁻¹ θ₀),
      ← permuteParam_mul_apply, mul_inv_cancel, permuteParam_one_apply]
  have htri : dist (permuteParam (σ' * σ⁻¹) θ₀) θ₀ ≤
      dist (permuteParam (σ' * σ⁻¹) θ₀) (permuteParam σ' θ) + dist (permuteParam σ' θ) θ₀ :=
    dist_triangle _ _ _
  rw [dist_comm (permuteParam (σ' * σ⁻¹) θ₀) (permuteParam σ' θ), h1] at htri
  have h2 := hsep (σ' * σ⁻¹) hτ_ne
  linarith

/-- Almost-sure convergence of `freqScale T S (align(θ_hat T S) - θ₀)` to `0` as
$\min\{T, S\} \to \infty$ (`appendix.tex` L119–165). -/
theorem ae_tendsto_freqScale_sub_zero_of_ladMinimizer {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {θ_hat : ℕ → ℕ → Ω → Param p}
    (hmin : ∀ T S ω, θ_hat T S ω ∈ paramBox K p ∧
      IsMinOn (ladObjective (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_hat T S ω)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun q : ℕ × ℕ ↦
        freqScale q.1 q.2 (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) - θ₀))
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨r_sep, hr_sep, hsep⟩ := exists_perm_separation hid
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
      ‖freqScale q.1 q.2 (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) - θ₀)‖ <
        min (1 / ((k : ℝ) + 1)) (r_sep / 4) := by
    intro k
    let ε₀ : ℝ := min (1 / ((k : ℝ) + 1)) (r_sep / 4)
    have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
    obtain ⟨η, hη, N₀, hgap⟩ := exists_gap_expectation_centeredLADObj_freqScale hnoise hint hid hε₀
    filter_upwards [ae_uniform_tendsto_centeredLADObj hnoise hint (η := η / 2) (by positivity)]
      with ω hunif
    refine Filter.Eventually.mono
      (hunif.and ((Filter.eventually_ge_atTop (max N₀ 1)).prod_mk
        (Filter.eventually_ge_atTop (max N₀ 1)))) ?_
    intro q ⟨hq_unif, hq1, hq2⟩
    have hT : 1 ≤ q.1 := (le_max_right N₀ 1).trans hq1
    have hS : 1 ≤ q.2 := (le_max_right N₀ 1).trans hq2
    obtain ⟨hmem, hismin⟩ := hmin q.1 q.2 ω
    have hobj_le : centeredLADObj θ₀ ε q.1 q.2 ω (θ_hat q.1 q.2 ω) ≤ 0 := by
      rw [centeredLADObj_def, sub_nonpos]
      exact hismin hint.mem_paramBox
    have hunif_hat := abs_lt.mp (hq_unif (θ_hat q.1 q.2 ω) hmem)
    have hE_lt : ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' (θ_hat q.1 q.2 ω) ∂P < η := by linarith
    have hnot_far : ¬ ∀ σ : Equiv.Perm (Fin p),
        ε₀ ≤ ‖freqScale q.1 q.2 (permuteParam σ (θ_hat q.1 q.2 ω) - θ₀)‖ :=
      fun hfar ↦ not_le_of_gt hE_lt
        (hgap q.1 q.2 ((le_max_left N₀ 1).trans hq1) ((le_max_left N₀ 1).trans hq2)
          (θ_hat q.1 q.2 ω) hmem hfar)
    push Not at hnot_far
    obtain ⟨σ₀, hσ₀⟩ := hnot_far
    have hdist_lt : dist (permuteParam σ₀ (θ_hat q.1 q.2 ω)) θ₀ < r_sep / 2 := by
      rw [dist_eq_norm]
      exact (norm_le_norm_freqScale hT hS _).trans_lt
        (hσ₀.trans_le ((min_le_right _ _).trans (by linarith)))
    rwa [alignPerm_eq_of_dist_lt hsep hdist_lt]
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro r hr
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  filter_upwards [hω k] with q hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hq.trans ((min_le_left _ _).trans_lt hk)

/-- Almost-sure convergence of `freqScale T S (align(θ' T S) - θ₀)` to `0` for any global
minimizer sequence $\theta'_{T,S}$ of the smoothed LAD objective $Q^*_{T,S}$ on $\Theta$
(`appendix.tex` L77–118). -/
theorem ae_tendsto_freqScale_sub_zero_of_smoothMinimizer {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {θ_smooth : ℕ → ℕ → Ω → Param p}
    (hmin_smooth : ∀ T S ω, θ_smooth T S ω ∈ paramBox K p ∧
      IsMinOn (smoothLADObj (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_smooth T S ω)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun q : ℕ × ℕ ↦
        freqScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_smooth q.1 q.2 ω)) (θ_smooth q.1 q.2 ω) - θ₀))
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨r_sep, hr_sep, hsep⟩ := exists_perm_separation hid
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
      ‖freqScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_smooth q.1 q.2 ω)) (θ_smooth q.1 q.2 ω) - θ₀)‖ <
        min (1 / ((k : ℝ) + 1)) (r_sep / 4) := by
    intro k
    let ε₀ : ℝ := min (1 / ((k : ℝ) + 1)) (r_sep / 4)
    have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
    obtain ⟨η, hη, N₀, hgap⟩ := exists_gap_expectation_centeredLADObj_freqScale hnoise hint hid hε₀
    have hmul_tend : Tendsto (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * (q.2 : ℝ)) (atTop ×ˢ atTop) atTop :=
      Filter.Tendsto.atTop_mul_atTop₀
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_fst)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_snd)
    have hβ_tend : Tendsto (fun q : ℕ × ℕ ↦ smoothRate q.1 q.2) (atTop ×ˢ atTop) atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)).comp hmul_tend
    filter_upwards [ae_uniform_tendsto_centeredLADObj hnoise hint (η := η / 4) (by positivity)]
      with ω hunif
    refine Filter.Eventually.mono
      (hunif.and (((Filter.eventually_ge_atTop (max N₀ 1)).prod_mk
        (Filter.eventually_ge_atTop (max N₀ 1))).and
        (hβ_tend.eventually (eventually_gt_atTop (16 / (3 * (η / 4))))))) ?_
    intro q ⟨hq_unif, ⟨hq1, hq2⟩, hβ_gt⟩
    have hT : 1 ≤ q.1 := (le_max_right N₀ 1).trans hq1
    have hS : 1 ≤ q.2 := (le_max_right N₀ 1).trans hq2
    have hβ : 0 < smoothRate q.1 q.2 := smoothRate_pos hT hS
    obtain ⟨hmem, hismin⟩ := hmin_smooth q.1 q.2 ω
    have hdiff_bd : ∀ θ : Param p,
        |smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω θ -
          ladObjective (observedSignal θ₀ ε) q.1 q.2 ω θ| ≤ 8 / (3 * smoothRate q.1 q.2) := by
      intro θ
      have hlad_def : ∀ θ' : Param p, ladObjective (observedSignal θ₀ ε) q.1 q.2 ω θ' =
          (q.1 * q.2 : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            abs (observedSignal θ₀ ε t s ω - sinusoidSignal θ' t s) := fun _ ↦ rfl
      simp only [smoothLADObj_def, hlad_def]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((q.1 * q.2 : ℝ)⁻¹))]
      calc ((q.1 * q.2 : ℝ)⁻¹) *
            abs ((∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
                smoothAbs (smoothRate q.1 q.2) (observedSignal θ₀ ε t s ω - sinusoidSignal θ t s)) -
              (∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
                abs (observedSignal θ₀ ε t s ω - sinusoidSignal θ t s)))
          ≤ ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              (8 / (3 * smoothRate q.1 q.2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
            refine (abs_smoothAbs_sub_abs_le_eight_div hβ _).trans ?_
            have hind : (Set.Icc (-(smoothRate q.1 q.2)⁻¹) (smoothRate q.1 q.2)⁻¹).indicator
                (1 : ℝ → ℝ) (observedSignal θ₀ ε t s ω - sinusoidSignal θ t s) ≤ 1 := by
              by_cases hx : observedSignal θ₀ ε t s ω - sinusoidSignal θ t s ∈
                  Set.Icc (-(smoothRate q.1 q.2)⁻¹) (smoothRate q.1 q.2)⁻¹ <;> simp [hx]
            exact mul_le_of_le_one_right (a := 8 / (3 * smoothRate q.1 q.2)) (by positivity) hind
        _ ≤ ((q.1 * q.2 : ℝ)⁻¹) *
              ((q.1 : ℝ) * q.2 * (8 / (3 * smoothRate q.1 q.2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
            exact le_of_eq (by ring)
        _ = 8 / (3 * smoothRate q.1 q.2) := by
            have hTS_ne : ((q.1 : ℝ) * q.2) ≠ 0 :=
              (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)).ne'
            field_simp [hTS_ne, hβ.ne']
    have h16_lt : 16 / (3 * smoothRate q.1 q.2) < η / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (η / 4))).mp hβ_gt
      linarith
    have hobj_le : centeredLADObj θ₀ ε q.1 q.2 ω (θ_smooth q.1 q.2 ω) ≤ η / 4 := by
      rw [centeredLADObj_def]
      have hsm_le : smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth q.1 q.2 ω) ≤
          smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω θ₀ := hismin hint.mem_paramBox
      have hb1 := (abs_le.mp (hdiff_bd (θ_smooth q.1 q.2 ω))).1
      have hb2 := (abs_le.mp (hdiff_bd θ₀)).2
      linarith [show 8 / (3 * smoothRate q.1 q.2) + 8 / (3 * smoothRate q.1 q.2) =
        16 / (3 * smoothRate q.1 q.2) by ring]
    have hunif_sm := abs_lt.mp (hq_unif (θ_smooth q.1 q.2 ω) hmem)
    have hE_lt : ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' (θ_smooth q.1 q.2 ω) ∂P < η := by linarith
    have hnot_far : ¬ ∀ σ : Equiv.Perm (Fin p),
        ε₀ ≤ ‖freqScale q.1 q.2 (permuteParam σ (θ_smooth q.1 q.2 ω) - θ₀)‖ :=
      fun hfar ↦ not_le_of_gt hE_lt
        (hgap q.1 q.2 ((le_max_left N₀ 1).trans hq1) ((le_max_left N₀ 1).trans hq2)
          (θ_smooth q.1 q.2 ω) hmem hfar)
    push Not at hnot_far
    obtain ⟨σ₀, hσ₀⟩ := hnot_far
    have hdist_lt : dist (permuteParam σ₀ (θ_smooth q.1 q.2 ω)) θ₀ < r_sep / 2 := by
      rw [dist_eq_norm]
      exact (norm_le_norm_freqScale hT hS _).trans_lt
        (hσ₀.trans_le ((min_le_right _ _).trans (by linarith)))
    rwa [alignPerm_eq_of_dist_lt hsep hdist_lt]
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro r hr
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  filter_upwards [hω k] with q hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hq.trans ((min_le_left _ _).trans_lt hk)

/-- Whenever a minimizer $\theta'$ of $Q^*_{T,S}$ on $\Theta$ lies in $\mathrm{int}(\Theta)$,
its smoothed gradient vanishes: $\nabla Q^*_{T,S}(\theta') = 0$ (`appendix.tex` L126). -/
theorem smoothLADGrad_eq_zero_of_isMinOn_of_mem_interior {p : ℕ} {Ω : Type*}
    (y : ℕ → ℕ → Ω → ℝ) {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω)
    {K : Set ℝ} {θ' : Param p} (hmin : IsMinOn (smoothLADObj y T S ω) (paramBox K p) θ')
    (hint : θ' ∈ interior (paramBox K p)) :
    smoothLADGrad y T S ω θ' = 0 := by
  ext x
  let e_x : Param p := WithLp.toLp 2 (fun z : Fin p × Fin 4 ↦ if z = x then (1 : ℝ) else 0)
  have hloc : IsLocalMin (fun r : ℝ ↦ smoothLADObj y T S ω (θ' + r • e_x)) 0 := by
    have hcont : Continuous (fun r : ℝ ↦ θ' + r • e_x) := by fun_prop
    have h0 : θ' + (0 : ℝ) • e_x = θ' := by simp
    have hnhds : (fun r : ℝ ↦ θ' + r • e_x) ⁻¹' paramBox K p ∈ 𝓝 (0 : ℝ) := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [h0]
      exact mem_interior_iff_mem_nhds.mp hint
    filter_upwards [hnhds] with r hr
    simpa using hmin hr
  have hd : HasDerivAt (fun r : ℝ ↦ smoothLADObj y T S ω (θ' + r • e_x))
      (smoothLADGrad y T S ω θ' x) 0 := by
    refine (hasDerivAt_smoothLADObj_line y hT hS ω θ' e_x 0).congr_deriv ?_
    simp only [zero_smul, add_zero]
    rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [e_x, hz])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    simp [e_x]
  exact hloc.hasDerivAt_eq_zero hd

/-- Almost surely for all sufficiently large $T, S$, the aligned smoothed LAD minimizer
$\tilde{\theta}'_{T,S}$ satisfies $\nabla Q^*_{T,S}(\tilde{\theta}'_{T,S}) = 0$. -/
theorem ae_eventually_smoothLADGrad_eq_zero {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {θ_smooth : ℕ → ℕ → Ω → Param p}
    (hmin_smooth : ∀ T S ω, θ_smooth T S ω ∈ paramBox K p ∧
      IsMinOn (smoothLADObj (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_smooth T S ω)) :
    ∀ᵐ ω ∂P, ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
      smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω
        (permuteParam (alignPerm θ₀ (θ_smooth q.1 q.2 ω)) (θ_smooth q.1 q.2 ω)) = 0 := by
  filter_upwards [ae_tendsto_freqScale_sub_zero_of_smoothMinimizer hnoise hint hid hmin_smooth]
    with ω hfreq
  have hfreq_norm := tendsto_zero_iff_norm_tendsto_zero.mp hfreq
  have hmem_nhds : interior (paramBox K p) ∈ 𝓝 θ₀ :=
    isOpen_interior.mem_nhds hint.2
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  filter_upwards [hfreq_norm.eventually (eventually_lt_nhds hr₀),
    (Filter.eventually_ge_atTop (1 : ℕ)).prod_mk (Filter.eventually_ge_atTop (1 : ℕ))]
    with q hlt ⟨hT, hS⟩
  set σ := alignPerm θ₀ (θ_smooth q.1 q.2 ω)
  set θ' := permuteParam σ (θ_smooth q.1 q.2 ω)
  have hdist : dist θ' θ₀ < r₀ := by
    rw [dist_eq_norm]
    exact (norm_le_norm_freqScale hT hS _).trans_lt hlt
  have hθ'_int : θ' ∈ interior (paramBox K p) := hball hdist
  have hθ'_min : IsMinOn (smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω) (paramBox K p) θ' := by
    intro θ hθ
    have hmem_box : permuteParam σ θ ∈ paramBox K p := permuteParam_mem_paramBox_iff.mpr hθ
    have h1 := (hmin_smooth q.1 q.2 ω).2 hmem_box
    simpa [θ', smoothLADObj_permuteParam] using h1
  exact smoothLADGrad_eq_zero_of_isMinOn_of_mem_interior
    (observedSignal θ₀ ε) hT hS ω hθ'_min hθ'_int

end Papers.arxiv_2301_03229

end
