module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chen, C. Deng, M. H. Duong, T. A. Han,
   "On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas",
   arXiv:2303.16558 (v1), https://arxiv.org/abs/2303.16558. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2303_16558.Dynamics
public import Papers.arxiv_2303_16558.GaussianErf
public import Papers.arxiv_2303_16558.RandomTThresholds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Equilibrium Count Probabilities for Gaussian Temptation Payoff $T$

This module formalizes exact closed-form formulas, derivatives, monotonicity regimes, bounds,
and small-mutation asymptotics for the probability that the two-strategy replicator-mutator
dynamics has $k \in \{1, 2, 3\}$ equilibria when $T \sim \mathcal{N}(T_0, \sigma^2)$ and $S$ is
deterministic, based on `arXiv:2303.16558v1` (Sections 2.3, 3.1–3.3), including critical rates
`critQ₁` (`critQ₁_def`, `critQ₁_neg_half`) and `critQ₂` (`critQ₂_def`, `critQ₂_neg_half`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2303_16558

/-! ### Derivative, monotonicity, bounds, and small-mutation limits of `p₂` -/
theorem hasDerivAt_threshT₃ (S : ℝ) {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (fun q' ↦ threshT₃ S q') (S / q ^ 2) q := by
  have heq : (fun q' ↦ threshT₃ S q') =ᶠ[𝓝 q] fun q' ↦ S - S * q'⁻¹ := by
    filter_upwards [eventually_ne_nhds hq] with q' hq'; rw [threshT₃_def]; field_simp
  refine ((hasDerivAt_const q S).sub ((hasDerivAt_inv hq).const_mul S)).congr_of_eventuallyEq
    heq |>.congr_deriv ?_
  field_simp; ring

/-- Derivative of `p2FormulaT T₀ σ S` with respect to `q` at `q > 0`. -/
theorem hasDerivAt_p2FormulaT (T₀ σ S : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun q' ↦ p2FormulaT T₀ σ S q')
      (-(1 / Real.sqrt Real.pi *
        Real.exp (-(((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) ^ 2))) *
        (S / (σ * q ^ 2 * Real.sqrt 2))) q := by
  have heq : (fun q' ↦ p2FormulaT T₀ σ S q') =ᶠ[𝓝 q]
      fun q' ↦ halfSubHalfErf ((threshT₃ S q' - T₀) / (σ * Real.sqrt 2)) := by
    filter_upwards [eventually_gt_nhds hq] with q' hq'
    exact p2FormulaT_eq_halfSubHalfErf T₀ σ S hq'
  have hz : HasDerivAt (fun q' ↦ (threshT₃ S q' - T₀) / (σ * Real.sqrt 2))
      (S / (σ * q ^ 2 * Real.sqrt 2)) q :=
    (((hasDerivAt_threshT₃ S hq.ne').sub_const T₀).div_const (σ * Real.sqrt 2)).congr_deriv
      (by ring)
  exact (hasDerivAt_halfSubHalfErf_comp hz).congr_of_eventuallyEq heq

private lemma strictAntiOn_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Set.Ioo a b, f' x < 0) :
    StrictAntiOn f (Set.Ioo a b) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_Ioo (α := ℝ) ▸ hx)).hasDerivWithinAt)
    (fun x hx => hf' x (interior_Ioo (α := ℝ) ▸ hx))

private lemma strictMonoOn_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Ioo a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_Ioo (α := ℝ) ▸ hx)).hasDerivWithinAt)
    (fun x hx => hf' x (interior_Ioo (α := ℝ) ▸ hx))

private lemma argT_eq_add_mul_inv (T₀ σ S q : ℝ) (hq : q ≠ 0) :
    (threshT₃ S q - T₀) / (σ * Real.sqrt 2) =
      (S - T₀) / (σ * Real.sqrt 2) + ((-S) / (σ * Real.sqrt 2)) * q⁻¹ := by
  rw [threshT₃_def]; field_simp; ring

section GaussianP2Props

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ} {T₀ σ S q : ℝ}

theorem hasDerivAt_probEqT_two (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasDerivAt (fun q' ↦ probEqT P T S q' 2)
      (-(1 / Real.sqrt Real.pi *
        Real.exp (-(((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) ^ 2))) *
        (S / (σ * q ^ 2 * Real.sqrt 2))) q := by
  refine (hasDerivAt_p2FormulaT T₀ σ S hq0).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq0 hq1] with q' hq'; exact probEqT_two hσ hq'.1 hq'.2 hT

theorem strictAntiOn_probEqT_two_of_pos (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : 0 < S) :
    StrictAntiOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioo 0 (1 / 2)) :=
  strictAntiOn_of_hasDerivAt_Ioo (fun q' hq' => hasDerivAt_probEqT_two hσ hq'.1 hq'.2 hT)
    fun q' hq' => mul_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity))
      (div_pos hS (mul_pos (mul_pos hσ (sq_pos_of_pos hq'.1)) (Real.sqrt_pos.2 two_pos)))

theorem strictAntiOn_probEqT_two_of_sd (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsSnowDrift T₀ S) :
    StrictAntiOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioo 0 (1 / 2)) :=
  strictAntiOn_probEqT_two_of_pos hσ hT (isSnowDrift_S_pos h)

theorem strictAntiOn_probEqT_two_of_h (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsHarmony T₀ S) :
    StrictAntiOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioo 0 (1 / 2)) :=
  strictAntiOn_probEqT_two_of_pos hσ hT (isHarmony_S_pos h)

theorem strictMonoOn_probEqT_two_of_neg (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : S < 0) :
    StrictMonoOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioo 0 (1 / 2)) :=
  strictMonoOn_of_hasDerivAt_Ioo (fun q' hq' => hasDerivAt_probEqT_two hσ hq'.1 hq'.2 hT)
    fun q' hq' => mul_pos_of_neg_of_neg (neg_lt_zero.2 (by positivity))
      (div_neg_of_neg_of_pos hS
        (mul_pos (mul_pos hσ (sq_pos_of_pos hq'.1)) (Real.sqrt_pos.2 two_pos)))

theorem strictMonoOn_probEqT_two_of_pd (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsPrisonersDilemma T₀ S) :
    StrictMonoOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioo 0 (1 / 2)) :=
  strictMonoOn_probEqT_two_of_neg hσ hT (isPrisonersDilemma_S_neg h)

theorem strictMonoOn_probEqT_two_of_sh (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsStagHunt T₀ S) :
    StrictMonoOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioo 0 (1 / 2)) :=
  strictMonoOn_probEqT_two_of_neg hσ hT (isStagHunt_S_neg h)

theorem probEqT_two_gt_bound_of_pos (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : 0 < S) (hST : 0 < S + T₀) :
    probEqT P T S q 2 > 1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) ∧
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) > 1 / 2 := by
  have hden : 0 < σ * Real.sqrt 2 := by positivity
  have hT3 : threshT₃ S q < -S := by rw [threshT₃_def, div_lt_iff₀ hq0]; nlinarith
  rw [probEqT_two hσ hq0 hq1 hT, p2FormulaT_eq_halfSubHalfErf T₀ σ S hq0, ← halfSubHalfErf_def]
  exact ⟨strictAnti_halfSubHalfErf (div_lt_div_of_pos_right (by linarith) hden),
    halfSubHalfErf_gt_half_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.2 hST) hden)⟩

theorem probEqT_two_gt_bound_of_sd (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsSnowDrift T₀ S) :
    probEqT P T S q 2 > 1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) ∧
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) > 1 / 2 :=
  probEqT_two_gt_bound_of_pos hσ hq0 hq1 hT (isSnowDrift_S_pos h)
    (by linarith [isSnowDrift_T_pos h, isSnowDrift_S_pos h])

theorem probEqT_two_gt_bound_of_h (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsHarmony T₀ S) :
    probEqT P T S q 2 > 1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) ∧
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) > 1 / 2 :=
  probEqT_two_gt_bound_of_pos hσ hq0 hq1 hT (isHarmony_S_pos h)
    (by linarith [isHarmony_T_nonneg h, isHarmony_S_pos h])

private lemma tendsto_probEqT_two_of_arg {l : Filter ℝ} {y : ℝ} (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (harg : Tendsto (fun q' : ℝ => (threshT₃ S q' - T₀) / (σ * Real.sqrt 2)) (𝓝[>] 0) l)
    (herf : Tendsto halfSubHalfErf l (𝓝 y)) :
    Tendsto (fun q' ↦ probEqT P T S q' 2) (𝓝[>] 0) (𝓝 y) := by
  refine (herf.comp harg).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q' hq'
  exact (p2FormulaT_eq_halfSubHalfErf T₀ σ S hq'.1).symm.trans (probEqT_two hσ hq'.1 hq'.2 hT).symm

theorem tendsto_probEqT_two_nhdsGT_zero_of_pos (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : 0 < S) :
    Tendsto (fun q' ↦ probEqT P T S q' 2) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_probEqT_two_of_arg hσ hT ?_ tendsto_halfSubHalfErf_atBot
  refine (tendsto_atBot_add_const_left _ ((S - T₀) / (σ * Real.sqrt 2))
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (neg_lt_zero.2 hS) (by positivity : 0 < σ * Real.sqrt 2)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q' hq'
  exact (argT_eq_add_mul_inv T₀ σ S q' (ne_of_gt hq')).symm

theorem tendsto_probEqT_two_nhdsGT_zero_of_sd (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsSnowDrift T₀ S) :
    Tendsto (fun q' ↦ probEqT P T S q' 2) (𝓝[>] 0) (𝓝 1) :=
  tendsto_probEqT_two_nhdsGT_zero_of_pos hσ hT (isSnowDrift_S_pos h)

theorem tendsto_probEqT_two_nhdsGT_zero_of_h (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsHarmony T₀ S) :
    Tendsto (fun q' ↦ probEqT P T S q' 2) (𝓝[>] 0) (𝓝 1) :=
  tendsto_probEqT_two_nhdsGT_zero_of_pos hσ hT (isHarmony_S_pos h)

theorem tendsto_probEqT_two_nhdsGT_zero_of_neg (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : S < 0) :
    Tendsto (fun q' ↦ probEqT P T S q' 2) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_probEqT_two_of_arg hσ hT ?_ tendsto_halfSubHalfErf_atTop
  refine (tendsto_atTop_add_const_left _ ((S - T₀) / (σ * Real.sqrt 2))
    (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (div_pos (neg_pos.2 hS) (by positivity : 0 < σ * Real.sqrt 2)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q' hq'
  exact (argT_eq_add_mul_inv T₀ σ S q' (ne_of_gt hq')).symm

theorem tendsto_probEqT_two_nhdsGT_zero_of_pd (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsPrisonersDilemma T₀ S) :
    Tendsto (fun q' ↦ probEqT P T S q' 2) (𝓝[>] 0) (𝓝 0) :=
  tendsto_probEqT_two_nhdsGT_zero_of_neg hσ hT (isPrisonersDilemma_S_neg h)

theorem tendsto_probEqT_two_nhdsGT_zero_of_sh (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsStagHunt T₀ S) :
    Tendsto (fun q' ↦ probEqT P T S q' 2) (𝓝[>] 0) (𝓝 0) :=
  tendsto_probEqT_two_nhdsGT_zero_of_neg hσ hT (isStagHunt_S_neg h)

end GaussianP2Props

theorem p2FormulaT_sd_benchmark :
    p2FormulaT (3 / 2) 1 (1 / 2) (1 / 2) = 1 / 2 - 1 / 2 * TauCeti.Real.erf (-Real.sqrt 2) := by
  rw [p2FormulaT_def, ite_eq_right_iff.mpr (by norm_num), threshT₃_def]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show ((1 / 2 - 1) * (1 / 2) / (1 / 2) - 3 / 2) / (1 * Real.sqrt 2) = -Real.sqrt 2 by
    field_simp; linarith [hsq]]

theorem p2FormulaT_h_benchmark :
    p2FormulaT (1 / 2) 1 (1 / 2) (1 / 2) =
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-1 / Real.sqrt 2) := by
  rw [p2FormulaT_def, ite_eq_right_iff.mpr (by norm_num), threshT₃_def,
    show ((1 / 2 - 1) * (1 / 2) / (1 / 2) - 1 / 2) / (1 * Real.sqrt 2) = -1 / Real.sqrt 2 by ring]

/-! ### Example 1 (`S = -1 / 2`) critical thresholds and derivative analysis -/

/-- Critical mutation threshold `critQ₁ (-1 / 2) = (2 - √2) / 2`. -/
theorem critQ₁_neg_half : critQ₁ (-1 / 2) = (2 - Real.sqrt 2) / 2 := by rw [critQ₁_def]; norm_num
/-- Critical mutation threshold `critQ₂ (-1 / 2) = 1 / 3`. -/
theorem critQ₂_neg_half : critQ₂ (-1 / 2) = 1 / 3 := by rw [critQ₂_def]; norm_num

private lemma hasDerivAt_threshT_neg_half (ε : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) :
    HasDerivAt
      (fun q' ↦ (-((1 - q') * q' * (-1 / 2) + q' ^ 2 + 2 * q' - 1) +
        ε * (2 * Real.sqrt
          (2 * q' ^ 3 - q' ^ 2 - (2 * q' ^ 3 - 3 * q' ^ 2 + q') * (-1 / 2)))) / (1 - q') ^ 2)
      ((1 - 9 * q) / (2 * (1 - q) ^ 3) +
        ε * ((6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
          (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3))) q := by
  have h1q : 1 - q ≠ 0 := by linarith
  have hD_eq : ∀ x : ℝ, 2 * x ^ 3 - x ^ 2 - (2 * x ^ 3 - 3 * x ^ 2 + x) * (-1 / 2) =
      3 * x ^ 3 - 5 / 2 * x ^ 2 + 1 / 2 * x := fun x => by ring
  have hD_pos : 0 < 3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q := by
    rw [show 3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q = 1 / 2 * q * (1 - 2 * q) * (1 - 3 * q) by ring]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hq0) (by linarith)) (by linarith)
  have hD_deriv : HasDerivAt (fun x ↦ 3 * x ^ 3 - 5 / 2 * x ^ 2 + 1 / 2 * x)
      (9 * q ^ 2 - 5 * q + 1 / 2) q :=
    ((((hasDerivAt_pow 3 q).const_mul (3 : ℝ)).fun_sub ((hasDerivAt_pow 2 q).const_mul
      (5 / 2 : ℝ))).fun_add ((hasDerivAt_id q).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hsqrt_deriv : HasDerivAt
      (fun x ↦ 2 * Real.sqrt (2 * x ^ 3 - x ^ 2 - (2 * x ^ 3 - 3 * x ^ 2 + x) * (-1 / 2)))
      (2 * ((9 * q ^ 2 - 5 * q + 1 / 2) /
        (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q)))) q := by
    simp_rw [hD_eq]; exact (hD_deriv.sqrt hD_pos.ne').const_mul 2
  have hlin_eq : ∀ x : ℝ, -((1 - x) * x * (-1 / 2) + x ^ 2 + 2 * x - 1) =
      1 - 3 / 2 * x - 3 / 2 * x ^ 2 := fun x => by ring
  have hlin_deriv : HasDerivAt (fun x ↦ -((1 - x) * x * (-1 / 2) + x ^ 2 + 2 * x - 1))
      (-3 / 2 - 3 * q) q := by
    simp_rw [hlin_eq]
    exact (((hasDerivAt_const q (1 : ℝ)).fun_sub ((hasDerivAt_id q).const_mul (3 / 2 : ℝ))).fun_sub
      ((hasDerivAt_pow 2 q).const_mul (3 / 2 : ℝ))).congr_deriv (by ring)
  have hv : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - q)) q :=
    (((hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id q)).fun_pow 2).congr_deriv (by norm_num)
  refine ((hlin_deriv.fun_add (hsqrt_deriv.const_mul ε)).fun_div hv (pow_ne_zero 2 h1q)).congr_deriv
    ?_
  rw [hD_eq q, hlin_eq q]
  set s := Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.2 hD_pos).ne'
  have hs_sq : s ^ 2 = 3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q := Real.sq_sqrt hD_pos.le
  field_simp; ring_nf; rw [hs_sq]; ring

theorem hasDerivAt_threshT₁_neg_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) :
    HasDerivAt (fun q' ↦ threshT₁ (-1 / 2) q')
      ((1 - 9 * q) / (2 * (1 - q) ^ 3) -
        (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
          (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3)) q :=
  ((hasDerivAt_threshT_neg_half (-1) hq0 hq1).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun q' => by dsimp; rw [threshT₁_def]; ring)

theorem hasDerivAt_threshT₂_neg_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) :
    HasDerivAt (fun q' ↦ threshT₂ (-1 / 2) q')
      ((1 - 9 * q) / (2 * (1 - q) ^ 3) +
        (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
          (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3)) q :=
  ((hasDerivAt_threshT_neg_half 1 hq0 hq1).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun q' => by dsimp; rw [threshT₂_def]; ring)

private lemma hasDerivAt_halfOnePlusErf_thresh (T₀ : ℝ) {f : ℝ → ℝ} {f' σ q : ℝ}
    (hσ : 0 < σ) (hf : HasDerivAt f f' q) :
    HasDerivAt (fun q' ↦ 1 / 2 * (1 + TauCeti.Real.erf ((f q' - T₀) / (σ * Real.sqrt 2))))
      (1 / (σ * Real.sqrt (2 * Real.pi)) *
        Real.exp (-((f q - T₀) ^ 2 / (2 * σ ^ 2))) * f') q := by
  have hz : HasDerivAt (fun q' ↦ (f q' - T₀) / (σ * Real.sqrt 2)) (f' / (σ * Real.sqrt 2)) q :=
    (hf.sub_const T₀).div_const (σ * Real.sqrt 2)
  refine (((TauCeti.Real.hasDerivAt_erf ((f q - T₀) / (σ * Real.sqrt 2))).comp q hz).const_add
    (1 : ℝ) |>.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hexp : -(((f q - T₀) / (σ * Real.sqrt 2)) ^ 2) = -((f q - T₀) ^ 2 / (2 * σ ^ 2)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hexp, Real.sqrt_mul (by norm_num) Real.pi]
  field_simp [hσ.ne', (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.2 Real.pi_pos).ne']

private lemma critQ₁_neg_half_mem_Ioo : (2 - Real.sqrt 2) / 2 ∈ Set.Ioo (0 : ℝ) (1 / 3) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

section Example1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ} {T₀ σ q : ℝ}

theorem example1_probEqT_three (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T (-1 / 2) q 3 =
      if q ≤ (2 - Real.sqrt 2) / 2 then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ (-1 / 2) q - T₀) / (σ * Real.sqrt 2)))
      else if q < 1 / 3 then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ (-1 / 2) q - T₀) / (σ * Real.sqrt 2)) +
          TauCeti.Real.erf ((threshT₃ (-1 / 2) q - T₀) / (σ * Real.sqrt 2)) -
          TauCeti.Real.erf ((threshT₂ (-1 / 2) q - T₀) / (σ * Real.sqrt 2)))
      else 1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ (-1 / 2) q - T₀) / (σ * Real.sqrt 2))) := by
  rw [probEqT_three_piecewise_critQ hσ hq0 hq1 hT (by norm_num), critQ₁_neg_half, critQ₂_neg_half]

theorem example1_hasDerivAt_probEqT_three_left (hσ : 0 < σ)
    (hq0 : 0 < q) (hq1 : q < (2 - Real.sqrt 2) / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasDerivAt (fun q' ↦ probEqT P T (-1 / 2) q' 3)
      (1 / (σ * Real.sqrt (2 * Real.pi)) *
        Real.exp (-((threshT₁ (-1 / 2) q - T₀) ^ 2 / (2 * σ ^ 2))) *
        ((1 - 9 * q) / (2 * (1 - q) ^ 3) -
          (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
            (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3))) q := by
  refine (hasDerivAt_halfOnePlusErf_thresh T₀ hσ
    (hasDerivAt_threshT₁_neg_half hq0 (hq1.trans critQ₁_neg_half_mem_Ioo.2))).congr_of_eventuallyEq
    ?_
  filter_upwards [Ioo_mem_nhds hq0 hq1] with q' hq'
  rw [example1_probEqT_three hσ hq'.1 (hq'.2.trans (critQ₁_neg_half_mem_Ioo.2.trans (by norm_num)))
    hT, ite_eq_left hq'.2.le]

theorem example1_hasDerivAt_probEqT_three_mid (hσ : 0 < σ)
    (hq0 : (2 - Real.sqrt 2) / 2 < q) (hq1 : q < 1 / 3)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasDerivAt (fun q' ↦ probEqT P T (-1 / 2) q' 3)
      (1 / (σ * Real.sqrt (2 * Real.pi)) *
        (Real.exp (-((threshT₁ (-1 / 2) q - T₀) ^ 2 / (2 * σ ^ 2))) *
          ((1 - 9 * q) / (2 * (1 - q) ^ 3) -
            (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
              (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3)) +
          Real.exp (-((threshT₃ (-1 / 2) q - T₀) ^ 2 / (2 * σ ^ 2))) * (-1 / (2 * q ^ 2)) -
          Real.exp (-((threshT₂ (-1 / 2) q - T₀) ^ 2 / (2 * σ ^ 2))) *
            ((1 - 9 * q) / (2 * (1 - q) ^ 3) +
              (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
                (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) *
                  (1 - q) ^ 3)))) q := by
  have hq_pos : 0 < q := critQ₁_neg_half_mem_Ioo.1.trans hq0
  have h1 := hasDerivAt_halfOnePlusErf_thresh T₀ hσ (hasDerivAt_threshT₁_neg_half hq_pos hq1)
  have h2 := hasDerivAt_halfOnePlusErf_thresh T₀ hσ (hasDerivAt_threshT₂_neg_half hq_pos hq1)
  have h3 := hasDerivAt_halfOnePlusErf_thresh T₀ hσ (hasDerivAt_threshT₃ (-1 / 2) hq_pos.ne')
  refine (((h1.fun_add h3).fun_sub h2).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq0 hq1] with q' hq'
  rw [example1_probEqT_three hσ (critQ₁_neg_half_mem_Ioo.1.trans hq'.1)
    (hq'.2.trans (by norm_num)) hT, ite_eq_right (not_le_of_gt hq'.1), ite_eq_left hq'.2]; ring

theorem example1_hasDerivAt_probEqT_three_right (hσ : 0 < σ)
    (hq0 : 1 / 3 < q) (hq1 : q < 1 / 2)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasDerivAt (fun q' ↦ probEqT P T (-1 / 2) q' 3)
      (1 / (σ * Real.sqrt (2 * Real.pi)) *
        Real.exp (-((threshT₃ (-1 / 2) q - T₀) ^ 2 / (2 * σ ^ 2))) *
        (-1 / (2 * q ^ 2))) q := by
  refine ((hasDerivAt_halfOnePlusErf_thresh T₀ hσ
    (hasDerivAt_threshT₃ (-1 / 2) (by linarith))).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq0 hq1] with q' hq'
  rw [example1_probEqT_three hσ (by linarith [hq'.1]) hq'.2 hT,
    ite_eq_right (not_le_of_gt (critQ₁_neg_half_mem_Ioo.2.trans hq'.1)),
    ite_eq_right (not_lt_of_gt hq'.1)]

theorem example1_strictAntiOn_probEqT_three_right (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    StrictAntiOn (fun q' ↦ probEqT P T (-1 / 2) q' 3) (Set.Ioo (1 / 3) (1 / 2)) :=
  strictAntiOn_of_hasDerivAt_Ioo
    (fun q' hq' => example1_hasDerivAt_probEqT_three_right hσ hq'.1 hq'.2 hT) fun q' hq' =>
      mul_neg_of_pos_of_neg (by positivity)
        (div_neg_of_neg_of_pos (by norm_num)
          (mul_pos two_pos (sq_pos_of_pos (lt_trans (by norm_num) hq'.1))))

end Example1

/-! ### Boundary `q = 1 / 2` and `q = 0` probabilities, `Ioc`/`Icc`, `T`-discriminant trichotomy -/

private lemma eq_count_zero_of_pos {T S : ℝ} (hS : 0 < S) :
    (1 < T → equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 3) ∧
      (T ≤ 1 → equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 2) :=
  ⟨fun hT => equilibriumCount_socialDilemma_zero_eq_three_of_mem_Ioo
    (div_pos hS (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)),
   fun hT => by
    by_cases hsum : S + T - 1 = 0
    · exact equilibriumCount_socialDilemma_zero_eq_two_of_add_sub_one_eq_zero hsum hS.ne'
    · exact equilibriumCount_socialDilemma_zero_eq_two_of_not_mem_Ioo hsum
        ((lt_or_gt_of_ne hsum).elim (fun hn => Or.inl (div_nonpos_of_nonneg_of_nonpos hS.le hn.le))
          fun hp => Or.inr ((le_div_iff₀ hp).2 (by linarith)))⟩

private lemma eq_count_zero_of_neg {T S : ℝ} (hS : S < 0) :
    (T < 1 → equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 3) ∧
      (1 ≤ T → equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 2) :=
  ⟨fun hT => equilibriumCount_socialDilemma_zero_eq_three_of_mem_Ioo
    (div_pos_of_neg_of_neg hS (by linarith)) ((div_lt_one_of_neg (by linarith)).2 (by linarith)),
   fun hT => by
    by_cases hsum : S + T - 1 = 0
    · exact equilibriumCount_socialDilemma_zero_eq_two_of_add_sub_one_eq_zero hsum hS.ne
    · exact equilibriumCount_socialDilemma_zero_eq_two_of_not_mem_Ioo hsum
        ((lt_or_gt_of_ne hsum).elim (fun hn => Or.inr ((le_div_iff_of_neg hn).2 (by linarith)))
          fun hp => Or.inl (div_nonpos_of_nonpos_of_nonneg hS.le hp.le))⟩

private lemma eq_count_zero_of_zero {T : ℝ} :
    (T = 1 → equilibriumCount (socialDilemmaMatrix T 0) (twoStrategyMutation 0) = 0) ∧
      (T ≠ 1 → equilibriumCount (socialDilemmaMatrix T 0) (twoStrategyMutation 0) = 2) :=
  ⟨fun h => h ▸ equilibriumCount_socialDilemma_zero_eq_zero_of_eq_one_zero, fun hT =>
    equilibriumCount_socialDilemma_zero_eq_two_of_not_mem_Ioo (fun h => hT (by linarith))
      (Or.inl (by simp))⟩

/-- `T`-discriminant root trichotomy (`main3AMC.tex`, Section 3.1) for `0 < q < 1 / 2`. -/
theorem reducedDiscrim_T_roots_trichotomy {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    let D := 2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S
    (0 < D → threshT₁ S q < threshT₂ S q ∧
      ∀ T : ℝ, reducedDiscrim T S q = 0 ↔ T = threshT₁ S q ∨ T = threshT₂ S q) ∧
    (D = 0 → threshT₁ S q = threshT₂ S q ∧
      ∀ T : ℝ, reducedDiscrim T S q = 0 ↔ T = threshT₁ S q) ∧
    (D < 0 → ∀ T : ℝ, reducedDiscrim T S q ≠ 0) := by
  intro D
  have h1q : 1 - q ≠ 0 := by linarith
  have hden : 0 < q * (1 - 2 * q) * (1 - q) :=
    mul_pos (mul_pos hq0 (by linarith)) (by linarith)
  have hDeq : D = q * (1 - 2 * q) * (1 - q) * (threshS₂ q - S) := by
    have hq1' : q - 1 ≠ 0 := by linarith
    rw [threshS₂_def]; dsimp [D]; field_simp; ring
  refine ⟨fun hD => ?_, fun hD => ?_, fun hD T => ?_⟩
  · refine ⟨threshT₁_lt_threshT₂_of_lt_threshS₂ hq0 hq1
      (sub_pos.1 (pos_of_mul_pos_right (hDeq ▸ hD) hden.le)), fun T => ?_⟩
    rw [reducedDiscrim_eq_mul_sub_threshT (by linarith) hD.le T,
      show (1 - q) ^ 2 * (T - threshT₁ S q) * (T - threshT₂ S q) =
        (1 - q) ^ 2 * ((T - threshT₁ S q) * (T - threshT₂ S q)) by ring,
      mul_eq_zero, or_iff_right (pow_ne_zero 2 h1q), mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · have hS : S = threshS₂ q := by
      have := (mul_eq_zero.1 (hDeq ▸ hD)).resolve_left hden.ne'; linarith
    have h12 := threshT₁_eq_threshT₂_of_eq_threshS₂ hq1 hS
    refine ⟨h12, fun T => ?_⟩
    rw [reducedDiscrim_eq_mul_sub_threshT (by linarith) hD.ge T, ← h12,
      show (1 - q) ^ 2 * (T - threshT₁ S q) * (T - threshT₁ S q) =
        ((1 - q) * (T - threshT₁ S q)) ^ 2 by ring,
      sq_eq_zero_iff, mul_eq_zero, or_iff_right h1q, sub_eq_zero]
  · exact (reducedDiscrim_pos_of_gt_threshS₂ hq0 hq1
      (sub_neg.1 (neg_of_mul_neg_right (hDeq ▸ hD) hden.le)) T).ne'

section BoundaryAndIoc

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ} {T₀ σ S q : ℝ}

/-- At `q = 1 / 2`, `p₂` equals `p2FormulaT T₀ σ S (1 / 2)` for every `S`. -/
theorem probEqT_two_half (hσ : 0 < σ) (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S (1 / 2) 2 = p2FormulaT T₀ σ S (1 / 2) := by
  have hset : {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation (1 / 2)) =
      2} = Set.Ici (-S) ∪ {-S - 1} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_singleton_iff]
    refine ⟨fun h2 => ?_, fun h => h.elim
      (fun h1 => equilibriumCount_socialDilemma_half_eq_two_of_nonneg (by linarith))
      (fun h2 => equilibriumCount_socialDilemma_half_eq_two_of_eq_neg_one (by linarith))⟩
    by_cases h1 : 0 ≤ t + S
    · exact Or.inl (by linarith)
    · by_cases h2' : t + S = -1
      · exact Or.inr (by linarith)
      · exact absurd h2 (by have :=
          equilibriumCount_socialDilemma_half_eq_three (not_le.1 h1) h2'; omega)
  have hfin : (symmDiff (Set.Ici (-S) ∪ {-S - 1}) (Set.Ioi (-S))).Finite :=
    ({-S, -S - 1} : Set ℝ).toFinite.subset fun t ht => by
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi,
        Set.mem_insert_iff] at ht ⊢
      rcases ht with ⟨h1 | h2, hn⟩ | ⟨hgt, hn⟩
      · exact Or.inl (le_antisymm (not_lt.1 hn) h1)
      · exact Or.inr h2
      · exact absurd (Or.inl hgt.le) hn
  rw [probEqT_def, p2FormulaT_def, ite_eq_right_iff.mpr (by norm_num),
    show threshT₃ S (1 / 2) = -S by rw [threshT₃_def]; ring]
  change P.real {ω | T ω ∈
    {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation (1 / 2)) = 2}} = _
  rw [hset, probReal_congr_set_of_hasLaw_gaussianReal hσ hT
    (measurableSet_Ici.union (measurableSet_singleton _)) measurableSet_Ioi hfin]
  exact probReal_gt_of_hasLaw_gaussianReal hσ hT (-S)

/-- At `q = 1 / 2`, `p₃` equals `p3FormulaT T₀ σ S (1 / 2)` for every `S`. -/
theorem probEqT_three_half (hσ : 0 < σ) (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S (1 / 2) 3 = p3FormulaT T₀ σ S (1 / 2) := by
  have hset : {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation (1 / 2)) =
      3} = Set.Iio (-S) \ {-S - 1} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff]
    refine ⟨fun h3 => ?_, fun ⟨h1, h2⟩ =>
      equilibriumCount_socialDilemma_half_eq_three (by linarith) (fun heq => h2 (by linarith))⟩
    by_contra hnot; rw [not_and_or, not_lt, not_not] at hnot
    rcases hnot with h1 | rfl
    · have := equilibriumCount_socialDilemma_half_eq_two_of_nonneg (T := t) (S := S) (by linarith)
      omega
    · have := equilibriumCount_socialDilemma_half_eq_two_of_eq_neg_one (T := -S - 1) (S := S)
        (by ring); omega
  have hfin : (symmDiff (Set.Iio (-S) \ {-S - 1}) (Set.Iio (-S))).Finite :=
    (Set.finite_singleton (-S - 1)).subset fun t ht => by
      simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff] at ht ⊢; tauto
  rw [probEqT_def, p3FormulaT_def, ite_eq_right_iff.mpr (by norm_num),
    ite_eq_left_iff.mpr (by norm_num)]
  change P.real {ω | T ω ∈
    {t : ℝ | equilibriumCount (socialDilemmaMatrix t S) (twoStrategyMutation (1 / 2)) = 3}} = _
  rw [hset, probReal_congr_set_of_hasLaw_gaussianReal hσ hT
    (measurableSet_Iio.diff (measurableSet_singleton _)) measurableSet_Iio hfin]
  change P.real {ω | T ω < -S} = _; rw [probReal_lt_of_hasLaw_gaussianReal hσ hT (-S)]; ring

/-- At `q = 1 / 2`, `p₁ = 0` for every `S`. -/
theorem probEqT_one_half (P : Measure Ω) (T : Ω → ℝ) (S : ℝ) : probEqT P T S (1 / 2) 1 = 0 := by
  rw [probEqT_def, show {ω | equilibriumCount (socialDilemmaMatrix (T ω) S)
      (twoStrategyMutation (1 / 2)) = 1} = ∅ from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    by_cases h1 : 0 ≤ T ω + S
    · have := equilibriumCount_socialDilemma_half_eq_two_of_nonneg h1; omega
    · by_cases h2 : T ω + S = -1
      · have := equilibriumCount_socialDilemma_half_eq_two_of_eq_neg_one h2; omega
      · have := equilibriumCount_socialDilemma_half_eq_three (not_le.1 h1) h2; omega]
  exact measureReal_empty

/-- At `q = 0`, `p₂` equals `p2FormulaT T₀ σ S 0` for every `S`. -/
theorem probEqT_two_zero (hσ : 0 < σ) (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S 0 2 = p2FormulaT T₀ σ S 0 := by
  rw [probEqT_def, p2FormulaT_def, ite_eq_left_iff.mpr (fun h => absurd le_rfl h)]
  rcases lt_trichotomy 0 S with hS | rfl | hS
  · rw [ite_eq_left_iff.mpr fun h => absurd hS h, show {ω | equilibriumCount
        (socialDilemmaMatrix (T ω) S) (twoStrategyMutation 0) = 2} = {ω | T ω ≤ 1} from by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h2 => by by_contra h; have := (eq_count_zero_of_pos hS).1 (not_le.1 h); omega,
        (eq_count_zero_of_pos hS).2⟩, probReal_le_of_hasLaw_gaussianReal hσ hT 1]
  · simp only [lt_irrefl, ↓reduceIte]
    have hset : {t : ℝ | equilibriumCount (socialDilemmaMatrix t 0) (twoStrategyMutation 0) = 2} =
        ({1} : Set ℝ)ᶜ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun h2 ht => by have := eq_count_zero_of_zero.1 ht; omega, eq_count_zero_of_zero.2⟩
    have hfin : (symmDiff ({1} : Set ℝ)ᶜ Set.univ).Finite := by
      rw [show symmDiff ({1} : Set ℝ)ᶜ Set.univ = {1} by ext x; simp [Set.mem_symmDiff]]
      exact Set.finite_singleton 1
    change P.real {ω | T ω ∈
      {t : ℝ | equilibriumCount (socialDilemmaMatrix t 0) (twoStrategyMutation 0) = 2}} = 1
    rw [hset, probReal_congr_set_of_hasLaw_gaussianReal hσ hT (measurableSet_singleton 1).compl
      MeasurableSet.univ hfin, show {ω | T ω ∈ (Set.univ : Set ℝ)} = {ω | T ω ∉ (∅ : Set ℝ)} from
      by ext ω; simp, probReal_compl_of_hasLaw_gaussianReal hT MeasurableSet.empty]
    simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.2 hS.le),
      ite_eq_left_iff.mpr fun h => absurd hS h, show {ω | equilibriumCount
        (socialDilemmaMatrix (T ω) S) (twoStrategyMutation 0) = 2} = {ω | 1 ≤ T ω} from by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h2 => by by_contra h; have := (eq_count_zero_of_neg hS).1 (not_le.1 h); omega,
        (eq_count_zero_of_neg hS).2⟩, probReal_ge_of_hasLaw_gaussianReal hσ hT 1]

/-- At `q = 0`, `p₃` equals `p3FormulaT T₀ σ S 0` for every `S`. -/
theorem probEqT_three_zero (hσ : 0 < σ) (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S 0 3 = p3FormulaT T₀ σ S 0 := by
  rw [probEqT_def, p3FormulaT_def, ite_eq_left_iff.mpr (fun h => absurd le_rfl h)]
  rcases lt_trichotomy 0 S with hS | rfl | hS
  · rw [ite_eq_left_iff.mpr fun h => absurd hS h, show {ω | equilibriumCount
        (socialDilemmaMatrix (T ω) S) (twoStrategyMutation 0) = 3} = {ω | 1 < T ω} from by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h3 => by by_contra h; have := (eq_count_zero_of_pos hS).2 (not_lt.1 h); omega,
        (eq_count_zero_of_pos hS).1⟩, probReal_gt_of_hasLaw_gaussianReal hσ hT 1]
  · simp only [lt_irrefl, ↓reduceIte]
    rw [show {ω | equilibriumCount (socialDilemmaMatrix (T ω) 0) (twoStrategyMutation 0) = 3} =
        ∅ from by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      by_cases ht : T ω = 1
      · have := eq_count_zero_of_zero.1 ht; omega
      · have := eq_count_zero_of_zero.2 ht; omega, measureReal_empty]
  · rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.2 hS.le),
      ite_eq_left_iff.mpr fun h => absurd hS h, show {ω | equilibriumCount
        (socialDilemmaMatrix (T ω) S) (twoStrategyMutation 0) = 3} = {ω | T ω < 1} from by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h3 => by by_contra h; have := (eq_count_zero_of_neg hS).2 (not_lt.1 h); omega,
        (eq_count_zero_of_neg hS).1⟩, probReal_lt_of_hasLaw_gaussianReal hσ hT 1]

/-- At `q = 0`, `p₁ = 0` for every `S`. -/
theorem probEqT_one_zero (P : Measure Ω) (T : Ω → ℝ) (S : ℝ) : probEqT P T S 0 1 = 0 := by
  rw [probEqT_def, show {ω | equilibriumCount (socialDilemmaMatrix (T ω) S)
      (twoStrategyMutation 0) = 1} = ∅ from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rcases lt_trichotomy 0 S with hS | rfl | hS
    · by_cases ht : T ω ≤ 1
      · have := (eq_count_zero_of_pos hS).2 ht; omega
      · have := (eq_count_zero_of_pos hS).1 (not_le.1 ht); omega
    · by_cases ht : T ω = 1
      · have := eq_count_zero_of_zero.1 ht; omega
      · have := eq_count_zero_of_zero.2 ht; omega
    · by_cases ht : T ω < 1
      · have := (eq_count_zero_of_neg hS).1 ht; omega
      · have := (eq_count_zero_of_neg hS).2 (not_lt.1 ht); omega]
  exact measureReal_empty

theorem probEqT_two_eq_p2FormulaT_of_mem_Icc (hσ : 0 < σ) (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S q 2 = p2FormulaT T₀ σ S q :=
  (eq_or_lt_of_le hq.1).elim (fun h0 => h0 ▸ probEqT_two_zero hσ hT) fun hpos =>
    (lt_or_eq_of_le hq.2).elim (fun h1 => probEqT_two hσ hpos h1 hT)
      fun h2 => h2 ▸ probEqT_two_half hσ hT

theorem probEqT_three_eq_p3FormulaT_of_mem_Icc (hσ : 0 < σ) (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S q 3 = p3FormulaT T₀ σ S q :=
  (eq_or_lt_of_le hq.1).elim (fun h0 => h0 ▸ probEqT_three_zero hσ hT) fun hpos =>
    (lt_or_eq_of_le hq.2).elim (fun h1 => probEqT_three_eq_p3FormulaT hσ hpos h1 hT)
      fun h2 => h2 ▸ probEqT_three_half hσ hT

private lemma probEqT_two_Ioc (hσ : 0 < σ) (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    probEqT P T S q 2 = p2FormulaT T₀ σ S q :=
  probEqT_two_eq_p2FormulaT_of_mem_Icc hσ ⟨hq.1.le, hq.2⟩ hT

theorem strictAntiOn_probEqT_two_Ioc_of_pos (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : 0 < S) :
    StrictAntiOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioc 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hlt; dsimp only
  rw [probEqT_two_Ioc hσ hq₁ hT, probEqT_two_Ioc hσ hq₂ hT,
    p2FormulaT_eq_halfSubHalfErf T₀ σ S hq₁.1, p2FormulaT_eq_halfSubHalfErf T₀ σ S hq₂.1]
  refine strictAnti_halfSubHalfErf (div_lt_div_of_pos_right ?_ (by positivity))
  rw [threshT₃_def, threshT₃_def, sub_lt_sub_iff_right]
  have h1 : (q₁ - 1) * S / q₁ = S - S / q₁ := by field_simp [hq₁.1.ne']
  have h2 : (q₂ - 1) * S / q₂ = S - S / q₂ := by field_simp [hq₂.1.ne']
  rw [h1, h2, sub_lt_sub_iff_left]; exact div_lt_div_of_pos_left hS hq₁.1 hlt

theorem strictAntiOn_probEqT_two_Ioc_of_sd (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsSnowDrift T₀ S) :
    StrictAntiOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioc 0 (1 / 2)) :=
  strictAntiOn_probEqT_two_Ioc_of_pos hσ hT (isSnowDrift_S_pos h)

theorem strictAntiOn_probEqT_two_Ioc_of_h (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsHarmony T₀ S) :
    StrictAntiOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioc 0 (1 / 2)) :=
  strictAntiOn_probEqT_two_Ioc_of_pos hσ hT (isHarmony_S_pos h)

theorem strictMonoOn_probEqT_two_Ioc_of_neg (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : S < 0) :
    StrictMonoOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioc 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hlt; dsimp only
  rw [probEqT_two_Ioc hσ hq₁ hT, probEqT_two_Ioc hσ hq₂ hT,
    p2FormulaT_eq_halfSubHalfErf T₀ σ S hq₁.1, p2FormulaT_eq_halfSubHalfErf T₀ σ S hq₂.1]
  refine strictAnti_halfSubHalfErf (div_lt_div_of_pos_right ?_ (by positivity))
  rw [threshT₃_def, threshT₃_def, sub_lt_sub_iff_right]
  have h1 : (q₁ - 1) * S / q₁ = S + (-S) / q₁ := by field_simp [hq₁.1.ne']; ring
  have h2 : (q₂ - 1) * S / q₂ = S + (-S) / q₂ := by field_simp [hq₂.1.ne']; ring
  rw [h1, h2, add_lt_add_iff_left]; exact div_lt_div_of_pos_left (neg_pos.2 hS) hq₁.1 hlt

theorem strictMonoOn_probEqT_two_Ioc_of_pd (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsPrisonersDilemma T₀ S) :
    StrictMonoOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioc 0 (1 / 2)) :=
  strictMonoOn_probEqT_two_Ioc_of_neg hσ hT (isPrisonersDilemma_S_neg h)

theorem strictMonoOn_probEqT_two_Ioc_of_sh (hσ : 0 < σ)
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsStagHunt T₀ S) :
    StrictMonoOn (fun q' ↦ probEqT P T S q' 2) (Set.Ioc 0 (1 / 2)) :=
  strictMonoOn_probEqT_two_Ioc_of_neg hσ hT (isStagHunt_S_neg h)

theorem probEqT_two_ge_bound_of_pos (hσ : 0 < σ) (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS : 0 < S) (hST : 0 < S + T₀) :
    probEqT P T S q 2 ≥ 1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) ∧
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) > 1 / 2 := by
  have hhalf : probEqT P T S (1 / 2) 2 =
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) := by
    rw [probEqT_two_half hσ hT, p2FormulaT_def, ite_eq_right_iff.mpr (by norm_num), threshT₃_def]
    congr 3; ring
  have hgt : 1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) > 1 / 2 := by
    rw [← halfSubHalfErf_def]
    exact halfSubHalfErf_gt_half_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.2 hST) (by positivity))
  refine ⟨?_, hgt⟩
  rw [← hhalf]
  exact (strictAntiOn_probEqT_two_Ioc_of_pos hσ hT hS).antitoneOn hq ⟨by norm_num, le_rfl⟩ hq.2

theorem probEqT_two_ge_bound_of_sd (hσ : 0 < σ) (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsSnowDrift T₀ S) :
    probEqT P T S q 2 ≥ 1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) ∧
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) > 1 / 2 :=
  probEqT_two_ge_bound_of_pos hσ hq hT (isSnowDrift_S_pos h)
    (by linarith [isSnowDrift_T_pos h, isSnowDrift_S_pos h])

theorem probEqT_two_ge_bound_of_h (hσ : 0 < σ) (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (h : IsHarmony T₀ S) :
    probEqT P T S q 2 ≥ 1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) ∧
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S + T₀) / (σ * Real.sqrt 2)) > 1 / 2 :=
  probEqT_two_ge_bound_of_pos hσ hq hT (isHarmony_S_pos h)
    (by linarith [isHarmony_T_nonneg h, isHarmony_S_pos h])

theorem probEqT_three_piecewise_critQ_Ioc (hσ : 0 < σ) (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hS1 : -1 ≤ S) (hS0 : S < 0) :
    probEqT P T S q 3 =
      if q ≤ critQ₁ S then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)))
      else if q < critQ₂ S then
        1 / 2 * (1 + TauCeti.Real.erf ((threshT₁ S q - T₀) / (σ * Real.sqrt 2)) +
          TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2)) -
          TauCeti.Real.erf ((threshT₂ S q - T₀) / (σ * Real.sqrt 2)))
      else 1 / 2 * (1 + TauCeti.Real.erf ((threshT₃ S q - T₀) / (σ * Real.sqrt 2))) := by
  rcases lt_or_eq_of_le hq.2 with hlt | rfl
  · exact probEqT_three_piecewise_critQ hσ hq.1 hlt hT hS0
  · rw [probEqT_three_half hσ hT, p3FormulaT_def, ite_eq_right_iff.mpr (by norm_num),
      ite_eq_left_iff.mpr (by norm_num),
      ite_eq_right_iff.mpr fun h => absurd h (not_le_of_gt (critQ₁_mem_Ioo hS0).2),
      ite_eq_right_iff.mpr fun h => absurd h (not_lt_of_ge (critQ₂_mem_Ioc hS1 hS0).2),
        threshT₃_def]
    congr 4; ring

theorem probEqT_three_and_one_of_critQ₂_le (hσ : 0 < σ) (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hS1 : -1 ≤ S) (hS0 : S < 0) (hq2 : critQ₂ S ≤ q) :
    probEqT P T S q 3 = 1 - probEqT P T S q 2 ∧ probEqT P T S q 1 = 0 := by
  have hp3 : probEqT P T S q 3 = 1 - probEqT P T S q 2 := by
    rw [probEqT_three_piecewise_critQ_Ioc hσ hq hT hS1 hS0,
      ite_eq_right_iff.mpr fun h => absurd h (not_le_of_gt ((critQ₁_lt_critQ₂ hS0).trans_le hq2)),
      ite_eq_right_iff.mpr fun h => absurd h (not_lt_of_ge hq2),
      probEqT_two_Ioc hσ hq hT, p2FormulaT_def,
      ite_eq_right_iff.mpr fun h => absurd h (not_le.2 hq.1)]
    ring
  exact ⟨hp3, (lt_or_eq_of_le hq.2).elim (fun h => by rw [probEqT_one_eq hq.1 h hT, hp3]; ring)
    (fun h => h ▸ probEqT_one_half P T S)⟩

theorem lemma1_sd_benchmark_bounds (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩) P) :
    1 / 2 - 1 / 2 * TauCeti.Real.erf (-Real.sqrt 2) ≤ probEqT P T (1 / 2) q 2 ∧
      (9772 : ℝ) / 10000 < 1 / 2 - 1 / 2 * TauCeti.Real.erf (-Real.sqrt 2) ∧
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-Real.sqrt 2) < (9773 : ℝ) / 10000 := by
  have h1 := (probEqT_two_ge_bound_of_pos (T₀ := 3 / 2) (S := 1 / 2) (by norm_num : (0 : ℝ) < 1)
    hq hT (by norm_num) (by norm_num)).1
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [show -(1 / 2 + 3 / 2 : ℝ) / (1 * Real.sqrt 2) = -Real.sqrt 2 by field_simp; linarith] at h1
  have hb := halfSubHalfErf_neg_two_div_sqrt_two_bounds_d4
  rw [halfSubHalfErf_def, show -2 / Real.sqrt 2 = -Real.sqrt 2 by field_simp; linarith] at hb
  exact ⟨h1, hb.1, hb.2⟩

theorem lemma1_h_benchmark_bounds (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : HasLaw T (gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩) P) :
    1 / 2 - 1 / 2 * TauCeti.Real.erf (-1 / Real.sqrt 2) ≤ probEqT P T (1 / 2) q 2 ∧
      (8413 : ℝ) / 10000 < 1 / 2 - 1 / 2 * TauCeti.Real.erf (-1 / Real.sqrt 2) ∧
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-1 / Real.sqrt 2) < (8414 : ℝ) / 10000 := by
  have h1 := (probEqT_two_ge_bound_of_pos (T₀ := 1 / 2) (S := 1 / 2) (by norm_num : (0 : ℝ) < 1)
    hq hT (by norm_num) (by norm_num)).1
  rw [show -(1 / 2 + 1 / 2 : ℝ) / (1 * Real.sqrt 2) = -1 / Real.sqrt 2 by ring] at h1
  have hb := halfSubHalfErf_neg_one_div_sqrt_two_bounds_d4; rw [halfSubHalfErf_def] at hb
  exact ⟨h1, hb.1, hb.2⟩

end BoundaryAndIoc

section NonVacuityWitnesses

/-- Joint non-vacuity witnesses on `(Ω := ℝ, P := gaussianReal T₀ σ², T := id)` for PD, SD, SH, H
and all three `q`-regimes of `p3FormulaT`. -/
theorem exists_randomT_witnesses :
    (∃ T₀ σ S q : ℝ, 0 < σ ∧ q ∈ Set.Ioc 0 (1 / 2) ∧ IsPrisonersDilemma T₀ S ∧
      let P := gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩
      probEqT P id S q 2 = p2FormulaT T₀ σ S q ∧ probEqT P id S q 3 = p3FormulaT T₀ σ S q) ∧
    (∃ T₀ σ S q : ℝ, 0 < σ ∧ q ∈ Set.Ioc 0 (1 / 2) ∧ IsSnowDrift T₀ S ∧
      let P := gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩
      probEqT P id S q 2 = p2FormulaT T₀ σ S q ∧ probEqT P id S q 3 = 1 - probEqT P id S q 2) ∧
    (∃ T₀ σ S q : ℝ, 0 < σ ∧ q ∈ Set.Ioc 0 (1 / 2) ∧ IsStagHunt T₀ S ∧
      let P := gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩
      probEqT P id S q 2 = p2FormulaT T₀ σ S q ∧ probEqT P id S q 3 = p3FormulaT T₀ σ S q) ∧
    (∃ T₀ σ S q : ℝ, 0 < σ ∧ q ∈ Set.Ioc 0 (1 / 2) ∧ IsHarmony T₀ S ∧
      let P := gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩
      probEqT P id S q 2 = p2FormulaT T₀ σ S q ∧ probEqT P id S q 3 = 1 - probEqT P id S q 2) ∧
    (∃ T₀ σ S q : ℝ, 0 < σ ∧ 0 < q ∧ q < 1 / 2 ∧ S < 0 ∧ q ≤ critQ₁ S ∧
      probEqT (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) id S q 3 = p3FormulaT T₀ σ S q) ∧
    (∃ T₀ σ S q : ℝ, 0 < σ ∧ 0 < q ∧ q < 1 / 2 ∧ S < 0 ∧ critQ₁ S < q ∧ q < critQ₂ S ∧
      probEqT (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) id S q 3 = p3FormulaT T₀ σ S q) ∧
    (∃ T₀ σ S q : ℝ, 0 < σ ∧ 0 < q ∧ q < 1 / 2 ∧ S < 0 ∧ critQ₂ S ≤ q ∧
      probEqT (gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) id S q 3 = p3FormulaT T₀ σ S q) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h1 : (1 / 4 : ℝ) ≤ critQ₁ (-1 / 2) := by rw [critQ₁_neg_half]; nlinarith
  have h2 : critQ₁ (-1 / 2) < 3 / 10 := by rw [critQ₁_neg_half]; nlinarith
  have h3 : (3 / 10 : ℝ) < critQ₂ (-1 / 2) := by rw [critQ₂_neg_half]; norm_num
  have h4 : critQ₂ (-1 / 2) ≤ 2 / 5 := by rw [critQ₂_neg_half]; norm_num
  refine ⟨⟨3 / 2, 1, -1 / 2, 1 / 4, by norm_num, by norm_num,
      by rw [isPrisonersDilemma_iff]; norm_num,
      ⟨probEqT_two (by norm_num) (by norm_num) (by norm_num) HasLaw.id,
        probEqT_three_eq_p3FormulaT (by norm_num) (by norm_num) (by norm_num) HasLaw.id⟩⟩,
    ⟨3 / 2, 1, 1 / 2, 1 / 4, by norm_num, by norm_num, by rw [isSnowDrift_iff]; norm_num,
      ⟨probEqT_two (by norm_num) (by norm_num) (by norm_num) HasLaw.id,
        probEqT_three_of_pos (by norm_num) (by norm_num) (by norm_num) HasLaw.id (by norm_num)⟩⟩,
    ⟨1 / 2, 1, -1 / 2, 1 / 4, by norm_num, by norm_num, by rw [isStagHunt_iff]; norm_num,
      ⟨probEqT_two (by norm_num) (by norm_num) (by norm_num) HasLaw.id,
        probEqT_three_eq_p3FormulaT (by norm_num) (by norm_num) (by norm_num) HasLaw.id⟩⟩,
    ⟨1 / 2, 1, 1 / 2, 1 / 4, by norm_num, by norm_num, by rw [isHarmony_iff]; norm_num,
      ⟨probEqT_two (by norm_num) (by norm_num) (by norm_num) HasLaw.id,
        probEqT_three_of_pos (by norm_num) (by norm_num) (by norm_num) HasLaw.id (by norm_num)⟩⟩,
    ⟨3 / 2, 1, -1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, h1,
      probEqT_three_eq_p3FormulaT (by norm_num) (by norm_num) (by norm_num) HasLaw.id⟩,
    ⟨3 / 2, 1, -1 / 2, 3 / 10, by norm_num, by norm_num, by norm_num, by norm_num, h2, h3,
      probEqT_three_eq_p3FormulaT (by norm_num) (by norm_num) (by norm_num) HasLaw.id⟩,
    ⟨3 / 2, 1, -1 / 2, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num, h4,
      probEqT_three_eq_p3FormulaT (by norm_num) (by norm_num) (by norm_num) HasLaw.id⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2303_16558
