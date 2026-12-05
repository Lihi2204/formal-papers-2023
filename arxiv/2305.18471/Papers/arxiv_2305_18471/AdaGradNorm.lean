module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.SeriesAndProb

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Refined Convergence Analysis of AdaGrad-Norm (Theorem 1, Lemma 1, Remark 2)

Formalization of Section 3 (`Main_Results.tex:53–314`) of Wang, Zhang, Ma, and Chen
(`arXiv:2305.18471v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Expected Descent Lemma** (`adaGradNorm_condExp_descent`, `Main_Results.tex:70–110`).
2. **Lemma 1 (`lem: auxiliary`)** (`adaGradNorm_error_le`, `Main_Results.tex:118–212`).
3. **Stage I & II Bounds** (`adaGradNorm_stage1_sum_le`, `adaGradNorm_expected_sqrt_cond_le`,
   `adaGradNorm_sq_integral_sqrt_grad_sum_le`, `Main_Results.tex:214–310`).
4. **Theorem 1 (`thm: adagrad_norm`) & Remark 2** (`adaGradNorm_convergence`,
   `adaGradNorm_strongGrowth_convergence`, `Main_Results.tex:56–67`).
5. **Joint Intended-Domain Non-Vacuity** (`adaGradNorm_intended_domain_nonvacuity`).
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology

/-! ## Section 1: Measurability, Boundedness, and Integrability Helpers -/

section Helpers

private theorem div_le_div_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hd : 0 < d)
    (hdb : d ≤ b) : a / b ≤ c / d :=
  (div_le_div_of_nonneg_left ha hd hdb).trans (div_le_div_of_nonneg_right hac hd.le)

private theorem sum_Icc_sub_succ (φ : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, (φ t - φ (t + 1)) = φ 1 - φ (k + 1) := by
  induction k with | zero => simp | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private theorem sum_Icc_sub_prev (φ : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, (φ (t - 1) - φ t) = φ 0 - φ k := by
  induction k with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring

private theorem inv_sqrt_sub_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v - u) / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) =
      1 / Real.sqrt u - 1 / Real.sqrt v := by
  have hsu := (Real.sqrt_pos.mpr hu).ne'; have hsv := (Real.sqrt_pos.mpr hv).ne'
  have hsum : Real.sqrt u + Real.sqrt v ≠ 0 := by positivity
  rw [show v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt u + Real.sqrt v) by
    nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]]
  field_simp [hsu, hsv, hsum]

private theorem inv_sqrt_diff_bound {Ω : Type*} {d : ℕ} {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    0 ≤ 1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) -
        1 / Real.sqrt (adaGradNormCond ν₀ g t ω) ∧
      1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) -
        1 / Real.sqrt (adaGradNormCond ν₀ g t ω) ≤ 1 / Real.sqrt ν₀ := by
  have h1 := sub_nonneg.mpr <| one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g _ ω))
    (Real.sqrt_le_sqrt (adaGradNormCond_mono ν₀ g (Nat.sub_le t 1) ω))
  have hpos : 0 < 1 / Real.sqrt (adaGradNormCond ν₀ g t ω) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g t ω))
  have hle := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hν₀)
    (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))
  exact ⟨h1, by linarith⟩

private theorem sq_div_add_sq_le_one {Ω : Type*} {d : ℕ} {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖g t ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g t ω) +
      Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2 ≤ 1 := by
  have hp1 := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g t ω)
  have hp2 := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω)
  have hden : adaGradNormCond ν₀ g t ω ≤ (Real.sqrt (adaGradNormCond ν₀ g t ω) +
      Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2 := by
    nlinarith [Real.sq_sqrt (adaGradNormCond_pos hν₀ g t ω).le, hp1, hp2]
  rw [div_le_one (sq_pos_of_pos (by linarith))]
  exact (norm_g_sq_le_adaGradNormCond hν₀.le g ht ω).trans hden

private theorem norm_grad_iter_bound {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hL : IsLSmooth L f) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : ℝ}
    (hν₀ : 0 < ν₀) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : Ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ≤ C := by
  rcases isLSmooth_iff.mp hL with ⟨hL0, _, hLip⟩
  refine ⟨L * ((t : ℝ) * |η|) + ‖gradient f w₁‖, by positivity, fun ω ↦ ?_⟩
  have h1 := norm_add_le (gradient f (adaGradNormIter η w₁ ν₀ g t ω) - gradient f w₁)
    (gradient f w₁)
  rw [sub_add_cancel] at h1
  linarith [hLip (adaGradNormIter η w₁ ν₀ g t ω) w₁,
    mul_le_mul_of_nonneg_left (adaGradNormIter_sub_init_norm_le η w₁ hν₀ g t ω) hL0]

section MeasHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private theorem measurable_cond (ν₀ : ℝ) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) : Measurable (adaGradNormCond ν₀ g t) :=
  (stronglyMeasurable_adaGradNormCond ν₀ hg t).measurable.mono ((gradFiltration g).le _) le_rfl

private theorem measurable_sqrt_cond (ν₀ : ℝ) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Measurable (fun ω ↦ Real.sqrt (adaGradNormCond ν₀ g t ω)) :=
  Real.continuous_sqrt.measurable.comp (measurable_cond ν₀ hg t)

private theorem stronglyMeasurable_cond_prev (ν₀ : ℝ) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t) :
    StronglyMeasurable[gradFiltration g t] (adaGradNormCond ν₀ g (t - 1)) := by
  have h := stronglyMeasurable_adaGradNormCond ν₀ hg (t - 1); rwa [Nat.sub_add_cancel ht] at h

private theorem measurable_iter (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Measurable (adaGradNormIter η w₁ ν₀ g t) := (stronglyMeasurable_adaGradNormIter η w₁ ν₀
  hg t).measurable.mono ((gradFiltration g).le _) le_rfl

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_of_bound_meas {φ : Ω → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hbd : ∀ ω, |φ ω| ≤ C) : Integrable φ μ :=
  (integrable_const C).mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbd ω)

private theorem integrable_sq_grad_div_sqrt_cond {f : EuclideanSpace ℝ (Fin d) → ℝ} {L η ν₀ : ℝ}
    (hL : IsLSmooth L f) (w₁ : EuclideanSpace ℝ (Fin d)) (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t k : ℕ) :
    Integrable (fun ω ↦ ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
      Real.sqrt (adaGradNormCond ν₀ g k ω)) μ := by
  obtain ⟨C, _, hC⟩ := norm_grad_iter_bound hL η w₁ hν₀ g t
  refine integrable_of_bound_meas (((hL.continuous_gradient.measurable.comp
    (measurable_iter η w₁ ν₀ hg t)).norm.pow_const 2).div (measurable_sqrt_cond ν₀ hg k))
    (C := C ^ 2 / Real.sqrt ν₀) fun ω ↦ ?_
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
  exact div_le_div_nonneg (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)
    (Real.sqrt_pos.mpr hν₀) (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g k ω))

private theorem integrable_sq_div_cond {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) : Integrable (fun ω ↦ ‖g t ω‖ ^ 2 / adaGradNormCond ν₀ g t ω) μ := by
  refine integrable_of_bound_meas (((hg t ht).norm.pow_const 2).div (measurable_cond ν₀ hg t))
    (C := 1) fun ω ↦ ?_
  have hp := adaGradNormCond_pos hν₀ g t ω
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le), div_le_one hp]
  exact norm_g_sq_le_adaGradNormCond hν₀.le g ht ω

private theorem integrable_sq_div_add_sq {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖g t ω‖ ^ 2 /
      (Real.sqrt (adaGradNormCond ν₀ g t ω) + Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2)
      μ := by
  refine integrable_of_bound_meas (((hg t ht).norm.pow_const 2).div
    (((measurable_sqrt_cond ν₀ hg t).add (measurable_sqrt_cond ν₀ hg (t - 1))).pow_const 2))
    (C := 1) fun ω ↦ ?_
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact sq_div_add_sq_le_one hν₀ g ht ω

private theorem integrable_sq_div_prev_add_sq {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) *
      (Real.sqrt (adaGradNormCond ν₀ g t ω) + Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2))
      μ := by
  refine integrable_of_bound_meas (((hg t ht).norm.pow_const 2).div
    ((measurable_sqrt_cond ν₀ hg (t - 1)).mul
      (((measurable_sqrt_cond ν₀ hg t).add (measurable_sqrt_cond ν₀ hg (t - 1))).pow_const 2)))
    (C := 1 / Real.sqrt ν₀) fun ω ↦ ?_
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), div_mul_eq_div_div_swap]
  exact div_le_div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_div_add_sq_le_one hν₀ g ht ω) (Real.sqrt_pos.mpr hν₀)
    (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))

private theorem condExp_inv_sqrt_mul_sq_div_add_sq {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) :
    (fun ω ↦ (1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) *
      μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g t ω) +
        Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2 | gradFiltration g t] ω) =ᵐ[μ]
      μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) *
        (Real.sqrt (adaGradNormCond ν₀ g t ω) +
          Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2) | gradFiltration g t] := by
  have hinv_sm : StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ 1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) :=
    (measurable_const.div (Real.continuous_sqrt.measurable.comp
      (stronglyMeasurable_cond_prev ν₀ hg ht).measurable)).stronglyMeasurable
  have heq : ((fun ω ↦ 1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) *
      fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g t ω) +
        Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2) =
      fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) *
        (Real.sqrt (adaGradNormCond ν₀ g t ω) +
          Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2) :=
    funext fun ω ↦ by dsimp only [Pi.mul_apply]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hpull := condExp_mul_of_stronglyMeasurable_left hinv_sm
    (heq ▸ integrable_sq_div_prev_add_sq (μ := μ) hν₀ hg ht)
    (integrable_sq_div_add_sq (μ := μ) hν₀ hg ht)
  rw [heq] at hpull; exact hpull.symm

private theorem integrable_stepGrad_sq_div_cube {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦
      ‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 3) μ := by
  rcases eq_or_lt_of_le ht with rfl | hgt; · simp [stepGrad_zero_apply]
  have h1 : 1 ≤ t - 1 := by omega
  have hmg : Measurable (stepGrad g (t - 1)) := by rw [stepGrad_of_pos g h1]; exact hg (t - 1) h1
  refine integrable_of_bound_meas
    ((hmg.norm.pow_const 2).div ((measurable_sqrt_cond ν₀ hg (t - 1)).pow_const 3))
    (C := 1 / Real.sqrt ν₀) fun ω ↦ ?_
  have hp := adaGradNormCond_pos hν₀ g (t - 1) ω
  have hsq : ‖stepGrad g (t - 1) ω‖ ^ 2 ≤ adaGradNormCond ν₀ g (t - 1) ω := by
    rw [stepGrad_of_pos g h1]; exact norm_g_sq_le_adaGradNormCond hν₀.le g h1 ω
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3)),
    show (Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 3 =
      adaGradNormCond ν₀ g (t - 1) ω * Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) by
      rw [pow_succ, Real.sq_sqrt hp.le], div_mul_eq_div_div]
  exact div_le_div_nonneg (div_nonneg (sq_nonneg _) hp.le) ((div_le_one hp).mpr hsq)
    (Real.sqrt_pos.mpr hν₀) (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))

omit [IsProbabilityMeasure μ] in
private theorem integrable_inner_grad_smul {f : EuclideanSpace ℝ (Fin d) → ℝ} {L η ν₀ : ℝ}
    (hL : IsLSmooth L f) (w₁ : EuclideanSpace ℝ (Fin d)) (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) (hg_int : Integrable (g t) μ) {c : Ω → ℝ}
    (hc_meas : Measurable c) {B : ℝ} (hc_bd : ∀ ω, |c ω| ≤ B) :
    Integrable (fun ω ↦ ⟪gradient f (adaGradNormIter η w₁ ν₀ g t ω), c ω • g t ω⟫) μ := by
  obtain ⟨C, hC0, hC⟩ := norm_grad_iter_bound hL η w₁ hν₀ g t
  have hmeas := (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
    ((hL.continuous_gradient.measurable.comp (measurable_iter η w₁ ν₀ hg t)).prodMk
      (hc_meas.smul (hg t ht)))
  refine (hg_int.norm.const_mul (C * B)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪gradient f (adaGradNormIter η w₁ ν₀ g t ω), c ω • g t ω⟫|
      ≤ ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ * (|c ω| * ‖g t ω‖) :=
        (abs_real_inner_le_norm (gradient f (adaGradNormIter η w₁ ν₀ g t ω))
          (c ω • g t ω)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ C * B * ‖g t ω‖ := (mul_le_mul (hC ω) (mul_le_mul_of_nonneg_right (hc_bd ω)
        (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hC0).trans_eq
        (mul_assoc C B _).symm

omit [IsProbabilityMeasure μ] in
private theorem integrable_err_term {f : EuclideanSpace ℝ (Fin d) → ℝ} {L η ν₀ : ℝ}
    (hL : IsLSmooth L f) (w₁ : EuclideanSpace ℝ (Fin d)) (hν₀ : 0 < ν₀) (hη : 0 < η)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) (hg_int : Integrable (g t) μ) :
    Integrable (fun ω ↦ ⟪gradient f (adaGradNormIter η w₁ ν₀ g t ω),
      (η * (1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) -
        1 / Real.sqrt (adaGradNormCond ν₀ g t ω))) • g t ω⟫) μ := by
  refine integrable_inner_grad_smul hL w₁ hν₀ hg ht hg_int (measurable_const.mul
    ((measurable_const.div (measurable_sqrt_cond ν₀ hg (t - 1))).sub
      (measurable_const.div (measurable_sqrt_cond ν₀ hg t)))) (B := η / Real.sqrt ν₀) fun ω ↦ ?_
  obtain ⟨h1, h2⟩ := inv_sqrt_diff_bound hν₀ g t ω
  rw [abs_of_nonneg (mul_nonneg hη.le h1)]
  exact (mul_le_mul_of_nonneg_left h2 hη.le).trans_eq (mul_one_div η _)

private theorem integral_log_cond_le_two_mul_log_integral_sqrt {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ‖g s ω‖ ^ 2) μ) (T : ℕ) :
    ∫ ω, Real.log (adaGradNormCond ν₀ g T ω) ∂μ ≤
      2 * Real.log (∫ ω, Real.sqrt (adaGradNormCond ν₀ g T ω) ∂μ) := by
  have hlog_pt : ∀ ω, Real.log (adaGradNormCond ν₀ g T ω) =
      2 * Real.log (Real.sqrt (adaGradNormCond ν₀ g T ω)) := fun ω ↦ by
    rw [← Real.sq_sqrt (adaGradNormCond_pos hν₀ g T ω).le, Real.log_pow]; norm_num
  have hsqrt_log_int : Integrable (fun ω ↦ Real.log (Real.sqrt (adaGradNormCond ν₀ g T ω))) μ :=
    ((integrable_log_adaGradNormCond hν₀ hg hg2 T).div_const 2).congr
      (ae_of_all _ fun ω ↦ by dsimp only; rw [hlog_pt ω]; ring)
  have hj := integral_log_le_log_integral
    (ae_of_all _ fun ω ↦ Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g T ω))
    (integrable_sqrt_adaGradNormCond hν₀ hg hg2 T) hsqrt_log_int
  rw [funext hlog_pt, integral_const_mul]; linarith

omit [IsProbabilityMeasure μ] in
private theorem integrable_div_sqrt_cond {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (T : ℕ)
    {φ : Ω → ℝ} (hφm : Measurable φ) (hφi : Integrable φ μ) (hφ0 : ∀ ω, 0 ≤ φ ω) :
    Integrable (fun ω ↦ φ ω / Real.sqrt (adaGradNormCond ν₀ g T ω)) μ := by
  refine (hφi.div_const (Real.sqrt ν₀)).mono'
    (hφm.div (measurable_sqrt_cond ν₀ hg T)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hφ0 ω) (Real.sqrt_nonneg _))]
  exact div_le_div_nonneg (hφ0 ω) le_rfl (Real.sqrt_pos.mpr hν₀)
    (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g T ω))

private theorem integrable_sqrt_of_nonneg {φ : Ω → ℝ} (hφm : Measurable φ) (hφi : Integrable φ μ)
    (hφ0 : ∀ ω, 0 ≤ φ ω) : Integrable (fun ω ↦ Real.sqrt (φ ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hφi).mono'
    (Real.continuous_sqrt.measurable.comp hφm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith [hφ0 ω], by nlinarith [hφ0 ω]⟩

private theorem integral_sqrt_cond_pos {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ‖g s ω‖ ^ 2) μ) (T : ℕ) :
    0 < ∫ ω, Real.sqrt (adaGradNormCond ν₀ g T ω) ∂μ :=
  (Real.sqrt_pos.mpr hν₀).trans_le ((by simp : Real.sqrt ν₀ = ∫ _ : Ω, Real.sqrt ν₀ ∂μ) ▸
    integral_mono (integrable_const _) (integrable_sqrt_adaGradNormCond hν₀ hg hg2 T)
      fun ω ↦ Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g T ω))

end MeasHelpers

end Helpers

/-! ## Section 2: Expected Descent Lemma and Auxiliary Error Bound (Lemma 1) -/

/-- **Expected Descent Lemma (`eq: descent lemma`, `Main_Results.tex:70–110`)** for AdaGrad-Norm
under `L`-smoothness and unbiased stochastic gradients. -/
theorem adaGradNorm_condExp_descent {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L η ν₀ : ℝ}
    {w₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hL : IsLSmooth L f) (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hν₀ : 0 < ν₀) (hη : 0 < η) {t : ℕ} (ht : 1 ≤ t) :
    let w := adaGradNormIter η w₁ ν₀ g
    let ν := adaGradNormCond ν₀ g
    μ[fun ω ↦ f (w (t + 1) ω) | gradFiltration g t] ≤ᵐ[μ]
      fun ω ↦ f (w t ω) - η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
        μ[fun ω ↦ ⟪gradient f (w t ω),
          (η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω⟫ |
          gradFiltration g t] ω +
        (L / 2) * η ^ 2 * μ[fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω | gradFiltration g t] ω := by
  intro w ν
  have hg_unb := isUnbiasedStochasticGrad_iff.mp hg
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (hg_unb s hs).1
  have hgt_int : Integrable (g t) μ := (hg_unb t ht).2.1
  have hgt_ce : μ[g t | gradFiltration g t] =ᵐ[μ] fun ω ↦ gradient f (w t ω) := (hg_unb t ht).2.2
  have hLg : TauCeti.HasLipschitzGrad L f (gradient f) := Eq.mp (isLSmooth_def L f) hL
  have hpt : ∀ ω : Ω, f (w (t + 1) ω) ≤ f (w t ω) +
      ⟪gradient f (w t ω), -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)⟫ +
      ⟪gradient f (w t ω),
        (η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω⟫ +
      (L / 2) * η ^ 2 * (‖g t ω‖ ^ 2 / ν t ω) := fun ω ↦ by
    have hd := hLg.apply_le_add_inner_add_div_norm_sq (w t ω) (w (t + 1) ω)
    have hstep : w (t + 1) ω - w t ω = -((η / Real.sqrt (ν t ω)) • g t ω) := by
      dsimp only [w, ν]; rw [adaGradNormIter_succ_of_pos η w₁ ν₀ g ht ω, sub_sub_cancel_left]
    have hsplit : -((η / Real.sqrt (ν t ω)) • g t ω) =
        -((η / Real.sqrt (ν (t - 1) ω)) • g t ω) +
          (η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω := by
      simp only [← neg_smul, ← add_smul]; congr 1; ring
    have hsq : ‖-((η / Real.sqrt (ν t ω)) • g t ω)‖ ^ 2 = η ^ 2 * (‖g t ω‖ ^ 2 / ν t ω) := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hη,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
        Real.sq_sqrt (adaGradNormCond_pos hν₀ g t ω).le]; ring
    rw [hstep, hsq] at hd; rw [hsplit, inner_add_right] at hd; linarith
  have hgrad_sm :=
    stronglyMeasurable_grad_adaGradNormIter hL.continuous_gradient η w₁ ν₀ hg_meas t
  have hν_sm := stronglyMeasurable_cond_prev ν₀ hg_meas ht
  have hfwt_sm : StronglyMeasurable[gradFiltration g t] (fun ω ↦ f (w t ω)) :=
    hL.continuous.comp_stronglyMeasurable (stronglyMeasurable_adaGradNormIter η w₁ ν₀ hg_meas t)
  have hfwt_int := integrable_f_adaGradNormIter (μ := μ) hL.continuous η w₁ hν₀ hg_meas t
  have hfwt1_int := integrable_f_adaGradNormIter (μ := μ) hL.continuous η w₁ hν₀ hg_meas (t + 1)
  have hmain_int : Integrable (fun ω ↦
      ⟪gradient f (w t ω), -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)⟫) μ := by
    rw [show (fun ω ↦ ⟪gradient f (w t ω), -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)⟫) =
        fun ω ↦ ⟪gradient f (w t ω), (-(η / Real.sqrt (ν (t - 1) ω))) • g t ω⟫ from
      funext fun ω ↦ by rw [neg_smul]]
    refine integrable_inner_grad_smul hL w₁ hν₀ hg_meas ht hgt_int
      (measurable_const.div (measurable_sqrt_cond ν₀ hg_meas (t - 1))).neg
      (B := η / Real.sqrt ν₀) fun ω ↦ ?_
    rw [abs_neg, abs_div, abs_of_pos hη,
      abs_of_pos (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω))]
    exact div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.mpr hν₀)
      (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))
  have herr_int := integrable_err_term hL w₁ hν₀ hη hg_meas ht hgt_int
  have hsec_int := (integrable_sq_div_cond (μ := μ) hν₀ hg_meas ht).const_mul ((L / 2) * η ^ 2)
  have hmain_ce : μ[fun ω ↦ ⟪gradient f (w t ω), -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)⟫ |
      gradFiltration g t] =ᵐ[μ]
      fun ω ↦ -(η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω)) := by
    let u : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ (-(η / Real.sqrt (ν (t - 1) ω))) • gradient f (w t ω)
    have hu_sm : StronglyMeasurable[gradFiltration g t] u := ((measurable_const.div
      (Real.continuous_sqrt.measurable.comp hν_sm.measurable)).neg.stronglyMeasurable).smul
      hgrad_sm
    have hu_eq : (fun ω ↦ ⟪gradient f (w t ω), -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)⟫) =
        fun ω ↦ innerSL ℝ (u ω) (g t ω) := funext fun ω ↦ by
      dsimp only [u]; rw [innerSL_apply_apply, neg_smul, inner_neg_left, inner_neg_right,
        real_inner_smul_left, real_inner_smul_right]
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_sm
      (hu_eq ▸ hmain_int) hgt_int
    rw [← hu_eq] at hpull
    filter_upwards [hpull, hgt_ce] with ω hω1 hω2
    rw [hω1, hω2, innerSL_apply_apply]; dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  filter_upwards [condExp_mono (m := gradFiltration g t) hfwt1_int
      (((hfwt_int.add hmain_int).add herr_int).add hsec_int) (Eventually.of_forall hpt),
    condExp_add ((hfwt_int.add hmain_int).add herr_int) hsec_int (gradFiltration g t),
    condExp_add (hfwt_int.add hmain_int) herr_int (gradFiltration g t),
    condExp_add hfwt_int hmain_int (gradFiltration g t), hmain_ce,
    condExp_smul (μ := μ) ((L / 2) * η ^ 2) (fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω) (gradFiltration g t)]
    with ω hmω h1 h2 h3 hmainω hsm
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 hsm
  have hfwt_eq := congrFun (condExp_of_stronglyMeasurable ((gradFiltration g).le t)
    hfwt_sm hfwt_int) ω
  have hsec_eq : μ[fun ω ↦ (L / 2) * η ^ 2 * (‖g t ω‖ ^ 2 / ν t ω) | gradFiltration g t] ω =
      (L / 2) * η ^ 2 * μ[fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω | gradFiltration g t] ω := hsm
  rw [h1, h2, h3, hfwt_eq, hmainω, hsec_eq] at hmω; linarith

/-- Splitting and smoothness/AM-GM bound for the `D₁` gradient-difference term in Lemma 1,
handling both `t = 1` (`stepGrad g 0 = 0`) and `t ≥ 2` uniformly (`Main_Results.tex:168–202`). -/
theorem adaGradNorm_error_split_ae {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L η ν₀ D₁ : ℝ}
    {w₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hL : IsLSmooth L f) (hD₁ : 0 ≤ D₁) (hg_meas : ∀ s ≥ 1, Measurable (g s))
    (hν₀ : 0 < ν₀) (hη : 0 < η) {t : ℕ} (ht : 1 ≤ t) :
    let w := adaGradNormIter η w₁ ν₀ g
    let ν := adaGradNormCond ν₀ g
    let ξ := adaGradNormAux f η w₁ ν₀ g
    (fun ω ↦ (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * D₁ * ‖gradient f (w t ω)‖ ^ 2 *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω) ≤ᵐ[μ]
      fun ω ↦ (1 / 4 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
        (η / 2) * D₁ * μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
        (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) *
          (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3) := by
  intro w ν ξ
  have hν_sm := stronglyMeasurable_cond_prev ν₀ hg_meas ht
  have hdiff_meas : Measurable (fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω)) :=
    (measurable_const.div (measurable_sqrt_cond ν₀ hg_meas (t - 1))).sub
      (measurable_const.div (measurable_sqrt_cond ν₀ hg_meas t))
  have hdiff_int : Integrable (fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω)) μ :=
    integrable_of_bound_meas hdiff_meas (C := 1 / Real.sqrt ν₀) fun ω ↦ by
      obtain ⟨h1, _⟩ := inv_sqrt_diff_bound hν₀ g t ω; rwa [abs_of_nonneg h1]
  have hmono_diff := condExp_mono (m := gradFiltration g t)
    (integrable_sq_div_prev_add_sq (μ := μ) hν₀ hg_meas ht) hdiff_int
    (Eventually.of_forall fun ω ↦ by
      have hsub : ν t ω - ν (t - 1) ω = ‖g t ω‖ ^ 2 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; dsimp only [ν]; simp
      have hle := div_sqrt_prev_add_sq_le_inv_sqrt_sub
        (adaGradNormCond_pos hν₀ g (t - 1) ω) (adaGradNormCond_mono ν₀ g (Nat.sub_le t 1) ω)
      dsimp only [ν] at hsub ⊢
      rw [hsub, add_comm (Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω))] at hle; exact hle)
  have hgn_sm : StronglyMeasurable[gradFiltration g t] (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2) :=
    (stronglyMeasurable_grad_adaGradNormIter hL.continuous_gradient η w₁ ν₀ hg_meas t).norm.pow 2
  obtain ⟨C, _, hC⟩ := norm_grad_iter_bound hL η w₁ hν₀ g t
  have hgn_diff_int : Integrable (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2 *
      (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) μ :=
    (hdiff_int.abs.const_mul (C ^ 2)).mono' ((hgn_sm.measurable.mono ((gradFiltration g).le t)
      le_rfl).mul hdiff_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2) (abs_nonneg _))
  have hpull2 := condExp_mul_of_stronglyMeasurable_left hgn_sm hgn_diff_int hdiff_int
  have hgap_sm : StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ (‖gradient f (w t ω)‖ ^ 2 - ‖gradient f (w (t - 1) ω)‖ ^ 2) /
        Real.sqrt (ν (t - 1) ω)) :=
    ((hgn_sm.sub ((hL.continuous_gradient.comp_stronglyMeasurable
      ((stronglyMeasurable_adaGradNormIter η w₁ ν₀ hg_meas (t - 1)).mono
        ((gradFiltration g).mono (Nat.sub_le t 1)))).norm.pow 2)).div
      (Real.continuous_sqrt.comp_stronglyMeasurable hν_sm))
  have hgap_int : Integrable (fun ω ↦ (‖gradient f (w t ω)‖ ^ 2 -
      ‖gradient f (w (t - 1) ω)‖ ^ 2) / Real.sqrt (ν (t - 1) ω)) μ := by
    obtain ⟨C', _, hC'⟩ := norm_grad_iter_bound hL η w₁ hν₀ g (t - 1)
    refine integrable_of_bound_meas (hgap_sm.measurable.mono ((gradFiltration g).le t) le_rfl)
      (C := (C ^ 2 + C' ^ 2) / Real.sqrt ν₀) fun ω ↦ ?_
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω))]
    refine div_le_div_nonneg (abs_nonneg _) ((abs_sub _ _).trans ?_) (Real.sqrt_pos.mpr hν₀)
      (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hC' ω) 2)
  have hsplit_eq : ((fun ω ↦ ‖gradient f (w t ω)‖ ^ 2) *
        fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω)) =
      (fun ω ↦ ξ (t - 1) ω - ξ t ω) + fun ω ↦ (‖gradient f (w t ω)‖ ^ 2 -
        ‖gradient f (w (t - 1) ω)‖ ^ 2) / Real.sqrt (ν (t - 1) ω) := funext fun ω ↦ by
    dsimp only [Pi.mul_apply, Pi.add_apply, ξ]; simp only [adaGradNormAux_def]; ring
  have hadd := condExp_add
    ((integrable_adaGradNormAux (μ := μ) hL.continuous_gradient η w₁ hν₀ hg_meas (t - 1)).sub
      (integrable_adaGradNormAux (μ := μ) hL.continuous_gradient η w₁ hν₀ hg_meas t))
    hgap_int (gradFiltration g t)
  have hgap_ce := condExp_of_stronglyMeasurable ((gradFiltration g).le t) hgap_sm hgap_int
  have hpt : ∀ ω : Ω, (η / 2) * D₁ * ((‖gradient f (w t ω)‖ ^ 2 -
        ‖gradient f (w (t - 1) ω)‖ ^ 2) / Real.sqrt (ν (t - 1) ω)) ≤
      (1 / 4 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
        (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) *
          (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3) := fun ω ↦ by
    set s := Real.sqrt (ν (t - 1) ω)
    have hsp : 0 < s := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω)
    have hdiff_w : ‖w t ω - w (t - 1) ω‖ = (η / s) * ‖stepGrad g (t - 1) ω‖ := by
      dsimp only [w, s, ν]; rw [adaGradNormIter_sub_prev η w₁ ν₀ g ht ω, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (div_pos hη hsp)]
    have hsub_n : ‖gradient f (w t ω)‖ - ‖gradient f (w (t - 1) ω)‖ ≤
        L * ‖w t ω - w (t - 1) ω‖ :=
      (norm_sub_norm_le _ _).trans ((isLSmooth_iff.mp hL).2.2 (w t ω) (w (t - 1) ω))
    have hsq_gap : ‖gradient f (w t ω)‖ ^ 2 - ‖gradient f (w (t - 1) ω)‖ ^ 2 ≤
        2 * (L * ‖w t ω - w (t - 1) ω‖) * ‖gradient f (w t ω)‖ +
          (L * ‖w t ω - w (t - 1) ω‖) ^ 2 := by
      set a := ‖gradient f (w t ω)‖; set b := ‖gradient f (w (t - 1) ω)‖
      set δ := L * ‖w t ω - w (t - 1) ω‖
      have ha0 : 0 ≤ a := norm_nonneg _
      have hδ : 0 ≤ δ := mul_nonneg (isLSmooth_iff.mp hL).1 (norm_nonneg _)
      by_cases had : a ≤ δ
      · have := pow_le_pow_left₀ ha0 had 2; nlinarith [sq_nonneg b, mul_nonneg hδ ha0]
      · have hle : a - δ ≤ b := by linarith
        nlinarith [sq_nonneg δ]
    rw [hdiff_w] at hsq_gap
    have ham : ‖gradient f (w t ω)‖ * ((L * η * D₁) * ‖stepGrad g (t - 1) ω‖ / s) ≤
        (1 / 4 : ℝ) * ‖gradient f (w t ω)‖ ^ 2 +
          ((L * η * D₁) * ‖stepGrad g (t - 1) ω‖ / s) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖gradient f (w t ω)‖ -
        (L * η * D₁) * ‖stepGrad g (t - 1) ω‖ / s)]
    have h1 : (η / 2) * D₁ * ((‖gradient f (w t ω)‖ ^ 2 - ‖gradient f (w (t - 1) ω)‖ ^ 2) / s) ≤
        (η / s) * (‖gradient f (w t ω)‖ * ((L * η * D₁) * ‖stepGrad g (t - 1) ω‖ / s)) +
          (η / 2) * D₁ * (L * η) ^ 2 * (‖stepGrad g (t - 1) ω‖ ^ 2 / s ^ 3) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_gap hsp.le)
        (by positivity)).trans_eq (by field_simp [hsp.ne'])
    have h2 : (η / s) * (‖gradient f (w t ω)‖ * ((L * η * D₁) * ‖stepGrad g (t - 1) ω‖ / s)) ≤
        (1 / 4 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / s +
          η * (L * η * D₁) ^ 2 * (‖stepGrad g (t - 1) ω‖ ^ 2 / s ^ 3) :=
      (mul_le_mul_of_nonneg_left ham (div_pos hη hsp).le).trans_eq (by field_simp [hsp.ne'])
    have h12 := h1.trans (add_le_add h2 le_rfl); dsimp only [s] at h12
    exact h12.trans_eq (by ring)
  filter_upwards [condExp_inv_sqrt_mul_sq_div_add_sq hν₀ hg_meas ht, hmono_diff, hpull2, hadd]
    with ω h1 h2 h3 h4_add
  dsimp only [Pi.mul_apply, Pi.add_apply] at h1 h3 h4_add
  have hlhs : (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * D₁ * ‖gradient f (w t ω)‖ ^ 2 *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω ≤
      (η / 2) * D₁ * (μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
        (‖gradient f (w t ω)‖ ^ 2 - ‖gradient f (w (t - 1) ω)‖ ^ 2) /
          Real.sqrt (ν (t - 1) ω)) := by
    rw [show (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * D₁ * ‖gradient f (w t ω)‖ ^ 2 *
          μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
            gradFiltration g t] ω =
        ((η / 2) * D₁) * (‖gradient f (w t ω)‖ ^ 2 * ((1 / Real.sqrt (ν (t - 1) ω)) *
          μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
            gradFiltration g t] ω)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (h1.trans_le h2) (sq_nonneg _)).trans_eq ?_
    rw [← h3, hsplit_eq]; exact h4_add.trans (by rw [hgap_ce]; rfl)
  exact ((hlhs.trans_eq (mul_add _ _ _)).trans (add_le_add le_rfl (hpt ω))).trans_eq (by ring)

/-- **Lemma 1 (`lem: auxiliary`, `Main_Results.tex:118–212`)**: conditional expectation bound on
the approximation error term using the auxiliary potential `ξ(t) = ‖∇f(w_t)‖^2 / √ν_t`. -/
theorem adaGradNorm_error_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L D₀ D₁ η ν₀ : ℝ}
    {w₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hL : IsLSmooth L f) (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hν₀ : 0 < ν₀) (hη : 0 < η) {t : ℕ} (ht : 1 ≤ t) :
    let w := adaGradNormIter η w₁ ν₀ g
    let ν := adaGradNormCond ν₀ g
    let ξ := adaGradNormAux f η w₁ ν₀ g
    μ[fun ω ↦ ⟪gradient f (w t ω),
        (η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω⟫ |
        gradFiltration g t] ≤ᵐ[μ]
      fun ω ↦ (3 / 4 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
        (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * D₀ *
          μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
            gradFiltration g t] ω +
        (η / 2) * D₁ * μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
        (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) *
          (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3) := by
  intro w ν ξ
  have hg_unb := isUnbiasedStochasticGrad_iff.mp hg
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (hg_unb s hs).1
  have hgt_int : Integrable (g t) μ := (hg_unb t ht).2.1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨_, _, hvar_step⟩
  obtain ⟨hg2_int, hg2_ce⟩ := hvar_step t ht
  let Y : Ω → ℝ := fun ω ↦ ‖g t ω‖ / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω))
  let XY : Ω → ℝ := fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω))
  have hY_eq : (fun ω ↦ ‖g t ω‖ * Y ω) = XY := funext fun ω ↦ by simp only [Y, XY]; ring
  have hY2_eq : (fun ω ↦ (Y ω) ^ 2) =
      fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 :=
    funext fun ω ↦ by simp only [Y, div_pow]
  have hY2_int := hY2_eq ▸ integrable_sq_div_add_sq (μ := μ) hν₀ hg_meas ht
  have hXY_meas : Measurable XY := ((hg_meas t ht).norm.pow_const 2).div
    ((measurable_sqrt_cond ν₀ hg_meas t).add (measurable_sqrt_cond ν₀ hg_meas (t - 1)))
  have hXY_int : Integrable XY μ := by
    refine hgt_int.norm.mono' hXY_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hsp1 := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g t ω)
    have hsp2 := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω)
    have hle :=
      (norm_g_le_sqrt_adaGradNormCond hν₀.le g ht ω).trans (le_add_of_nonneg_right hsp2.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (add_pos hsp1 hsp2).le)]
    exact ((show XY ω = ‖g t ω‖ * (‖g t ω‖ / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω))) by
      simp only [XY]; ring) ▸ mul_le_mul_of_nonneg_left ((div_le_one (add_pos hsp1 hsp2)).mpr hle)
      (norm_nonneg _)).trans_eq (mul_one _)
  let c : Ω → ℝ := fun ω ↦ η * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω)
  have herr_int := integrable_err_term hL w₁ hν₀ hη hg_meas ht hgt_int
  have hgrad_sm :=
    stronglyMeasurable_grad_adaGradNormIter hL.continuous_gradient η w₁ ν₀ hg_meas t
  have hcoef_sm : StronglyMeasurable[gradFiltration g t] c :=
    ((measurable_const.mul hgrad_sm.norm.measurable).div
      (Real.continuous_sqrt.measurable.comp
        (stronglyMeasurable_cond_prev ν₀ hg_meas ht).measurable)).stronglyMeasurable
  obtain ⟨C, _, hC⟩ := norm_grad_iter_bound hL η w₁ hν₀ g t
  have hcoef_XY_int : Integrable (fun ω ↦ c ω * XY ω) μ := by
    refine (hXY_int.norm.const_mul (η * C / Real.sqrt ν₀)).mono'
      ((hcoef_sm.measurable.mono ((gradFiltration g).le t) le_rfl).mul
        hXY_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hXY_nn : 0 ≤ XY ω := div_nonneg (sq_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg hXY_nn]
    exact mul_le_mul_of_nonneg_right (div_le_div_nonneg (mul_nonneg hη.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hC ω) hη.le) (Real.sqrt_pos.mpr hν₀)
      (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))) hXY_nn
  have hpt : ∀ ω : Ω, ⟪gradient f (w t ω),
        (η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω⟫ ≤
      c ω * XY ω := fun ω ↦ by
    have hp0 := adaGradNormCond_pos hν₀ g (t - 1) ω
    have hp1 := adaGradNormCond_pos hν₀ g t ω
    have hdiff : ν t ω - ν (t - 1) ω = ‖g t ω‖ ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; dsimp only [ν]; simp
    have hsub : 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω) =
        ‖g t ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω) * Real.sqrt (ν t ω) *
          (Real.sqrt (ν (t - 1) ω) + Real.sqrt (ν t ω))) := by
      rw [← hdiff, inv_sqrt_sub_eq hp0 hp1]
    have hcs := (real_inner_le_norm (gradient f (w t ω))
      ((η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω)).trans_eq (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hη.le
          (inv_sqrt_diff_bound hν₀ g t ω).1), hsub])
    have hle_g : ‖g t ω‖ / Real.sqrt (ν t ω) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr hp1)).mpr (norm_g_le_sqrt_adaGradNormCond hν₀.le g ht ω)
    have hmul : ‖gradient f (w t ω)‖ * (η * (‖g t ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω) *
        Real.sqrt (ν t ω) * (Real.sqrt (ν (t - 1) ω) + Real.sqrt (ν t ω)))) * ‖g t ω‖) =
        c ω * XY ω * (‖g t ω‖ / Real.sqrt (ν t ω)) := by
      dsimp only [c, XY, ν]
      have hp2 := (add_pos (Real.sqrt_pos.mpr hp0) (Real.sqrt_pos.mpr hp1)).ne'
      field_simp [(Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr hp1).ne', hp2]; ring
    exact (hcs.trans_eq hmul).trans ((mul_le_mul_of_nonneg_left hle_g (by positivity)).trans_eq
      (mul_one _))
  filter_upwards [condExp_mono (m := gradFiltration g t) herr_int hcoef_XY_int
      (Eventually.of_forall hpt),
    condExp_mul_of_stronglyMeasurable_left hcoef_sm hcoef_XY_int hXY_int,
    sq_condExp_mul_le (m := gradFiltration g t)
      (by simpa [Real.norm_eq_abs, sq_abs] using hg2_int) hY2_int (by simpa only [hY_eq] using
        hXY_int),
    hg2_ce, condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (Y ω)),
    adaGradNorm_error_split_ae hL (isAffineNoiseVariance_iff.mp hvar).2.1.le hg_meas hν₀ hη ht]
    with ω hm1 hp hh hg2ω hnn hsp_le
  have hh' : (μ[XY | gradFiltration g t] ω) ^ 2 ≤ μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ω *
      μ[fun ω ↦ (Y ω) ^ 2 | gradFiltration g t] ω := by
    simpa only [hY_eq, Real.norm_eq_abs, sq_abs] using hh
  have hsp_ν := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω)
  have h1 : c ω * μ[XY | gradFiltration g t] ω ≤
      (1 / 2 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
        (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * (μ[XY | gradFiltration g t] ω) ^ 2 := by
    have ham : ‖gradient f (w t ω)‖ * μ[XY | gradFiltration g t] ω ≤
        (1 / 2 : ℝ) * ‖gradient f (w t ω)‖ ^ 2 +
          (1 / 2 : ℝ) * (μ[XY | gradFiltration g t] ω) ^ 2 := by
      nlinarith [sq_nonneg (‖gradient f (w t ω)‖ - μ[XY | gradFiltration g t] ω)]
    exact ((show c ω * μ[XY | gradFiltration g t] ω = (η / Real.sqrt (ν (t - 1) ω)) *
        (‖gradient f (w t ω)‖ * μ[XY | gradFiltration g t] ω) by dsimp only [c]; ring) ▸
      mul_le_mul_of_nonneg_left ham (div_pos hη hsp_ν).le).trans_eq (by ring)
  have h4 : (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * (μ[XY | gradFiltration g t] ω) ^ 2 ≤
      (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * D₀ *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω +
      (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * D₁ * ‖gradient f (w t ω)‖ ^ 2 *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω := by
    have h2 : (μ[XY | gradFiltration g t] ω) ^ 2 ≤ (D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2) *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω := by
      simpa only [hY2_eq] using hh'.trans (mul_le_mul_of_nonneg_right hg2ω hnn)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  exact ((hm1.trans ((le_of_eq hp).trans h1)).trans (add_le_add le_rfl
    (h4.trans (add_le_add le_rfl hsp_le)))).trans_eq (by ring)

/-! ## Section 3: Stage I and Stage II Bounds -/

/-- **Stage I Bound (`eq: adaptive gradient bound`, `Main_Results.tex:214–259`)**:
`∑_{t=1}^T 𝔼[‖∇f(w_t)‖^2 / √ν_{t-1}] ≤ C₁ + C₂ 𝔼[ln ν_T]`. -/
theorem adaGradNorm_stage1_sum_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η ν₀ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hlow : IsLowerBoundedBy fStar f) (hL : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hν₀ : 0 < ν₀) (hη : 0 < η) (T : ℕ) :
    let w := adaGradNormIter η w₁ ν₀ g
    let ν := adaGradNormCond ν₀ g
    ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ ≤
      thm1ConstC1 f fStar L D₀ D₁ η w₁ ν₀ +
        thm1ConstC2 L η * ∫ ω, Real.log (ν T ω) ∂μ := by
  intro w ν
  have hg_unb := isUnbiasedStochasticGrad_iff.mp hg
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (hg_unb s hs).1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, _⟩
  let ξ := adaGradNormAux f η w₁ ν₀ g
  have hstep_int : ∀ t ≥ 1,
      (η / 4) * ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ ≤
      (∫ ω, f (w t ω) ∂μ - ∫ ω, f (w (t + 1) ω) ∂μ) +
      (η * D₁ / 2) * (∫ ω, ξ (t - 1) ω ∂μ - ∫ ω, ξ t ω ∂μ) +
      (η * D₀ / 2) * ∫ ω, ‖g t ω‖ ^ 2 /
        (Real.sqrt (ν (t - 1) ω) * (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) ∂μ +
      (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) *
        ∫ ω, ‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3 ∂μ +
      (L / 2) * η ^ 2 * ∫ ω, ‖g t ω‖ ^ 2 / ν t ω ∂μ := fun t ht ↦ by
    have hcomb : μ[fun ω ↦ f (w (t + 1) ω) | gradFiltration g t] ≤ᵐ[μ]
        fun ω ↦ f (w t ω) - (η / 4) * (‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω)) +
          (η * D₀ / 2) * μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω) *
            (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) | gradFiltration g t] ω +
          (η * D₁ / 2) * μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
          (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) *
            (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3) +
          (L / 2) * η ^ 2 * μ[fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω | gradFiltration g t] ω := by
      filter_upwards [adaGradNorm_condExp_descent hL hg hν₀ hη ht,
        adaGradNorm_error_le hL hg hvar hν₀ hη ht,
        condExp_inv_sqrt_mul_sq_div_add_sq hν₀ hg_meas ht] with ω hd he hp
      have he' := he
      rw [show (1 / 2 : ℝ) * (η / Real.sqrt (ν (t - 1) ω)) * D₀ *
            μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
              gradFiltration g t] ω =
          (η * D₀ / 2) * ((1 / Real.sqrt (ν (t - 1) ω)) *
            μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
              gradFiltration g t] ω) by ring, hp,
        show (η / 2) * D₁ = η * D₁ / 2 by ring] at he'
      have hd1 : μ[fun ω ↦ f (w (t + 1) ω) | gradFiltration g t] ω ≤ _ := hd
      dsimp only [w, ν, ξ] at hd1 he' ⊢
      have ha1 : (η / 4) * (‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
            Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) =
          η * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
            Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) -
          (3 / 4 : ℝ) * η * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
            Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) := by ring
      linarith
    let F1 : Ω → ℝ := fun ω ↦ f (w t ω) -
      (η / 4) * (‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω))
    let F2 : Ω → ℝ := fun ω ↦ (η * D₀ / 2) * μ[fun ω ↦ ‖g t ω‖ ^ 2 /
      (Real.sqrt (ν (t - 1) ω) * (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) |
        gradFiltration g t] ω
    let F3 : Ω → ℝ := fun ω ↦
      (η * D₁ / 2) * μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω
    let F4 : Ω → ℝ := fun ω ↦ (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) *
      (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3)
    let F5 : Ω → ℝ :=
      fun ω ↦ (L / 2) * η ^ 2 * μ[fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω | gradFiltration g t] ω
    have ha1 := integrable_f_adaGradNormIter (μ := μ) hL.continuous η w₁ hν₀ hg_meas t
    have ha2 := (integrable_sq_grad_div_sqrt_cond (μ := μ) (η := η) hL w₁ hν₀ hg_meas t
      (t - 1)).const_mul (η / 4)
    have ha : Integrable F1 μ := ha1.sub ha2
    have hb : Integrable F2 μ := integrable_condExp.const_mul _
    have hc : Integrable F3 μ := integrable_condExp.const_mul _
    have hd : Integrable F4 μ := (integrable_stepGrad_sq_div_cube hν₀ hg_meas ht).const_mul _
    have he : Integrable F5 μ := integrable_condExp.const_mul _
    have h12 : Integrable (fun ω ↦ F1 ω + F2 ω) μ := ha.add hb
    have h123 : Integrable (fun ω ↦ F1 ω + F2 ω + F3 ω) μ := h12.add hc
    have h1234 : Integrable (fun ω ↦ F1 ω + F2 ω + F3 ω + F4 ω) μ := h123.add hd
    have hint := integral_mono_ae integrable_condExp (h1234.add he) hcomb
    dsimp only [Pi.add_apply] at hint
    rw [integral_condExp ((gradFiltration g).le t), integral_add h1234 he, integral_add h123 hd,
      integral_add h12 hc, integral_add ha hb] at hint
    dsimp only [F1, F2, F3, F4, F5] at hint
    rw [integral_sub ha1 ha2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_condExp ((gradFiltration g).le t),
      integral_condExp ((gradFiltration g).le t), integral_condExp ((gradFiltration g).le t),
      integral_sub (integrable_adaGradNormAux hL.continuous_gradient η w₁ hν₀ hg_meas (t - 1))
        (integrable_adaGradNormAux hL.continuous_gradient η w₁ hν₀ hg_meas t)] at hint
    linarith
  have hsum_step : (η / 4) * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ ≤
      (∑ t ∈ Finset.Icc 1 T, (∫ ω, f (w t ω) ∂μ - ∫ ω, f (w (t + 1) ω) ∂μ)) +
      (η * D₁ / 2) * ∑ t ∈ Finset.Icc 1 T, (∫ ω, ξ (t - 1) ω ∂μ - ∫ ω, ξ t ω ∂μ) +
      (η * D₀ / 2) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖g t ω‖ ^ 2 /
        (Real.sqrt (ν (t - 1) ω) * (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) ∂μ +
      (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3 ∂μ +
      (L / 2) * η ^ 2 * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖g t ω‖ ^ 2 / ν t ω ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht ↦ hstep_int t (Finset.mem_Icc.mp ht).1
  have htele_f : ∑ t ∈ Finset.Icc 1 T, (∫ ω, f (w t ω) ∂μ - ∫ ω, f (w (t + 1) ω) ∂μ) ≤
      f w₁ - fStar := by
    rw [sum_Icc_sub_succ (fun k ↦ ∫ ω, f (w k ω) ∂μ) T, show (fun ω ↦ f (w 1 ω)) = fun _ ↦ f w₁
      from funext fun ω ↦ by simp [w, adaGradNormIter_one], integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have hlow_int : fStar ≤ ∫ ω, f (w (T + 1) ω) ∂μ := (by simp : fStar = ∫ _ : Ω, fStar ∂μ) ▸
      integral_mono (integrable_const fStar) (integrable_f_adaGradNormIter hL.continuous η w₁ hν₀
        hg_meas (T + 1)) fun ω ↦ isLowerBoundedBy_iff.mp hlow (w (T + 1) ω)
    linarith
  have htele_ξ : ∑ t ∈ Finset.Icc 1 T, (∫ ω, ξ (t - 1) ω ∂μ - ∫ ω, ξ t ω ∂μ) ≤
      ‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀ := by
    rw [sum_Icc_sub_prev (fun k ↦ ∫ ω, ξ k ω ∂μ) T, show ξ 0 = fun _ ↦ ‖gradient f w₁‖ ^ 2 /
      Real.sqrt ν₀ from funext (adaGradNormAux_zero f η w₁ ν₀ g), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have hξ_nn : 0 ≤ᵐ[μ] fun ω ↦ ξ T ω := ae_of_all _ fun ω ↦ by
      simp only [ξ, adaGradNormAux_def]; exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    linarith [integral_nonneg_of_ae hξ_nn]
  let a : Ω → ℕ → ℝ := fun ω s ↦ if s = 0 then ν₀ else ‖g s ω‖ ^ 2
  have ha0 : ∀ ω, 0 < a ω 0 := fun _ ↦ hν₀
  have ha_nn : ∀ ω i, 0 ≤ a ω i := fun ω i ↦ by
    dsimp only [a]; split_ifs; exacts [hν₀.le, sq_nonneg _]
  have hsum_ν : ∀ ω k, ∑ s ∈ Finset.Icc 0 k, a ω s = ν k ω := fun ω k ↦ by
    induction k with | zero => simp [a, ν] | succ m ih =>
      dsimp only [ν] at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega), ih, adaGradNormCond_succ]; simp [a]
  have ha_step : ∀ ω {s : ℕ}, 1 ≤ s → a ω s = ‖g s ω‖ ^ 2 := fun ω {s} hs ↦ by
    simp [a, show s ≠ 0 by omega]
  have hser1 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖g t ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω) *
        (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) ∂μ ≤ 1 / Real.sqrt ν₀ := by
    have hi := fun t (ht : t ∈ Finset.Icc 1 T) ↦
      integrable_sq_div_prev_add_sq (μ := μ) hν₀ hg_meas (Finset.mem_Icc.mp ht).1
    rw [← integral_finsetSum _ hi]
    refine (integral_mono (integrable_finsetSum _ hi) (integrable_const (1 / Real.sqrt ν₀))
      fun ω ↦ le_trans (Finset.sum_le_sum fun t ht ↦ ?_)
        (sum_div_sqrt_prev_add_sq_le (ha0 ω) (ha_nn ω) T)).trans_eq (by simp)
    rw [hsum_ν ω t, hsum_ν ω (t - 1), ha_step ω (Finset.mem_Icc.mp ht).1,
      add_comm (Real.sqrt (ν (t - 1) ω))]
  have hser2 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖stepGrad g (t - 1) ω‖ ^ 2 /
        (Real.sqrt (ν (t - 1) ω)) ^ 3 ∂μ ≤ 2 / Real.sqrt ν₀ := by
    have hi := fun t (ht : t ∈ Finset.Icc 1 T) ↦
      integrable_stepGrad_sq_div_cube (μ := μ) hν₀ hg_meas (Finset.mem_Icc.mp ht).1
    rw [← integral_finsetSum _ hi]
    refine (integral_mono (integrable_finsetSum _ hi) (integrable_const (2 / Real.sqrt ν₀))
      fun ω ↦ ?_).trans_eq (by simp)
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · rw [Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0), Finset.sum_empty]; positivity
    have hshift : ∑ t ∈ Finset.Icc 1 T,
          ‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3 =
        ∑ s ∈ Finset.Icc 1 (T - 1), ‖g s ω‖ ^ 2 / (Real.sqrt (ν s ω)) ^ 3 := by
      rw [show Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) by
          ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), Nat.sub_self, stepGrad_zero_apply, norm_zero,
        zero_pow (by norm_num), zero_div, zero_add]
      refine Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ ?_) (fun _ ha _ hb _ ↦ ?_)
        (fun s hs ↦ ⟨s + 1, ?_, Nat.add_sub_cancel s 1⟩) (fun t ht ↦ ?_)
      · have := Finset.mem_Icc.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
      · have := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [stepGrad_of_pos g (by have := (Finset.mem_Icc.mp ht).1; omega)]
    rw [hshift]
    refine le_trans (Finset.sum_le_sum fun s hs ↦ ?_)
      (sum_div_sqrt_cube_le (ha0 ω) (ha_nn ω) (T - 1))
    rw [hsum_ν ω s, ha_step ω (Finset.mem_Icc.mp hs).1]
  have hser3 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖g t ω‖ ^ 2 / ν t ω ∂μ ≤
      ∫ ω, Real.log (ν T ω) ∂μ - Real.log ν₀ := by
    have hlog_int := integrable_log_adaGradNormCond hν₀ hg_meas
      (fun s hs ↦ (isAffineNoiseVariance_iff.mp hvar).2.2 s hs |>.1) T
    have hi := fun t (ht : t ∈ Finset.Icc 1 T) ↦
      integrable_sq_div_cond (μ := μ) hν₀ hg_meas (Finset.mem_Icc.mp ht).1
    rw [← integral_finsetSum _ hi]
    refine (integral_mono (integrable_finsetSum _ hi)
      (hlog_int.sub (integrable_const (Real.log ν₀))) fun ω ↦ ?_).trans_eq (by
        simp only [Pi.sub_apply]; rw [integral_sub hlog_int (integrable_const (Real.log ν₀)),
          integral_const, probReal_univ, smul_eq_mul, one_mul])
    simp only [Pi.sub_apply]
    refine le_trans (Finset.sum_le_sum fun t ht ↦ ?_)
      ((sum_div_sum_le_log (ha0 ω) (ha_nn ω) T).trans_eq (by rw [hsum_ν ω T]; rfl))
    rw [hsum_ν ω t, ha_step ω (Finset.mem_Icc.mp ht).1]
  have hL0 : 0 ≤ L := (isLSmooth_iff.mp hL).1
  have hcomb_sum : (η / 4) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ ≤
      (f w₁ - fStar) + (η * D₁ / 2) * (‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀) +
      (η * D₀ / 2) * (1 / Real.sqrt ν₀) +
      (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) * (2 / Real.sqrt ν₀) +
      (L / 2) * η ^ 2 * (∫ ω, Real.log (ν T ω) ∂μ - Real.log ν₀) := by
    linarith [hsum_step, htele_f,
      mul_le_mul_of_nonneg_left htele_ξ (by positivity : 0 ≤ η * D₁ / 2),
      mul_le_mul_of_nonneg_left hser1 (by positivity : 0 ≤ η * D₀ / 2),
      mul_le_mul_of_nonneg_left hser2
        (by positivity : 0 ≤ η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2),
      mul_le_mul_of_nonneg_left hser3 (by positivity : 0 ≤ (L / 2) * η ^ 2)]
  calc ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ
      = (4 / η) * ((η / 4) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ) := by field_simp [hη.ne']
    _ ≤ (4 / η) * _ := mul_le_mul_of_nonneg_left hcomb_sum (by positivity)
    _ = thm1ConstC1 f fStar L D₀ D₁ η w₁ ν₀ + thm1ConstC2 L η * ∫ ω, Real.log (ν T ω) ∂μ := by
        rw [thm1ConstC1_def, thm1ConstC2_def]; field_simp [hη.ne']; ring

private theorem thm1ConstC2_nonneg {L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) :
    0 ≤ thm1ConstC2 L η := by
  rw [thm1ConstC2_def]; positivity

/-- **Stage II (Expected Conditioner Bound, `Main_Results.tex:261–303`)**:
`𝔼[√ν_T] ≤ 2√(2D₀T + ν₀) + 4 D₁ C₁ + 48 C₂ D₁ ln(4 C₂ D₁ + e)`. -/
theorem adaGradNorm_expected_sqrt_cond_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η ν₀ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hlow : IsLowerBoundedBy fStar f) (hL : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hν₀ : 0 < ν₀) (hη : 0 < η) (T : ℕ) :
    let C₁ := thm1ConstC1 f fStar L D₀ D₁ η w₁ ν₀
    let C₂ := thm1ConstC2 L η
    ∫ ω, Real.sqrt (adaGradNormCond ν₀ g T ω) ∂μ ≤
      2 * Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) + 4 * D₁ * C₁ +
        48 * C₂ * D₁ * Real.log (4 * C₂ * D₁ + Real.exp 1) := by
  intro C₁ C₂
  have hg_unb := isUnbiasedStochasticGrad_iff.mp hg
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (hg_unb s hs).1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvar_step⟩
  let w := adaGradNormIter η w₁ ν₀ g; let ν := adaGradNormCond ν₀ g
  let A : ℕ → Set Ω := fun t ↦ {ω | D₀ / D₁ < ‖gradient f (w t ω)‖ ^ 2}
  let B : ℕ → Set Ω := fun t ↦ (A t)ᶜ
  have hA_meas : ∀ t, MeasurableSet[gradFiltration g t] (A t) := fun t ↦ measurableSet_lt
    measurable_const ((stronglyMeasurable_grad_adaGradNormIter hL.continuous_gradient η w₁ ν₀
      hg_meas t).norm.pow 2).measurable
  have hA_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω / Real.sqrt (ν T ω)) μ :=
    fun t ht ↦ integrable_div_sqrt_cond hν₀ hg_meas T
      (((hg_meas t (Finset.mem_Icc.mp ht).1).norm.pow_const 2).indicator
        ((gradFiltration g).le t _ (hA_meas t)))
      ((hvar_step t (Finset.mem_Icc.mp ht).1).1.indicator ((gradFiltration g).le t _ (hA_meas t)))
      fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _
  have hA_term : ∀ t ∈ Finset.Icc 1 T,
      (1 / (2 * D₁)) * ∫ ω, (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω / Real.sqrt (ν T ω) ∂μ ≤
        ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ := by
    intro t ht; obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    obtain ⟨hg2_int, hg2_ce⟩ := hvar_step t ht1
    let φ : Ω → ℝ := (A t).indicator (fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω))
    have hφ_sm : StronglyMeasurable[gradFiltration g t] φ := (measurable_const.div
      (Real.continuous_sqrt.measurable.comp (stronglyMeasurable_cond_prev ν₀ hg_meas
        ht1).measurable)).stronglyMeasurable.indicator (hA_meas t)
    have hφ_bd : ∀ ω, |φ ω| ≤ 1 / Real.sqrt ν₀ := fun ω ↦ by
      by_cases hω : ω ∈ A t
      · rw [show φ ω = 1 / Real.sqrt (ν (t - 1) ω) from Set.indicator_of_mem hω _,
          abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hν₀)
          (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))
      · rw [show φ ω = 0 from Set.indicator_of_notMem hω _, abs_zero]; positivity
    have hφg2_int : Integrable (fun ω ↦ φ ω * ‖g t ω‖ ^ 2) μ :=
      (hg2_int.norm.const_mul (1 / Real.sqrt ν₀)).mono'
        ((hφ_sm.measurable.mono ((gradFiltration g).le t) le_rfl).mul
          ((hg_meas t ht1).norm.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖g t ω‖)]
            exact mul_le_mul_of_nonneg_right (hφ_bd ω) (sq_nonneg _))
    have hle1 : ∫ ω, (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω / Real.sqrt (ν T ω) ∂μ ≤
        ∫ ω, φ ω * ‖g t ω‖ ^ 2 ∂μ := integral_mono (hA_int t ht) hφg2_int fun ω ↦ by
      by_cases hω : ω ∈ A t
      · simp only [Set.indicator_of_mem hω, φ, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _)
          (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω))
          (Real.sqrt_le_sqrt (adaGradNormCond_mono ν₀ g (Nat.sub_le_of_le_add (by omega)) ω))
      · simp [Set.indicator_of_notMem hω, φ]
    have hle2 : ∫ ω, φ ω * ‖g t ω‖ ^ 2 ∂μ ≤
        2 * D₁ * ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ := by
      rw [← integral_condExp ((gradFiltration g).le t) (f := fun ω ↦ φ ω * ‖g t ω‖ ^ 2),
        ← integral_const_mul]
      refine integral_mono_ae integrable_condExp
        ((integrable_sq_grad_div_sqrt_cond hL w₁ hν₀ hg_meas t (t - 1)).const_mul (2 * D₁)) ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hφ_sm hφg2_int hg2_int, hg2_ce]
        with ω hp hce
      rw [show μ[fun ω ↦ φ ω * ‖g t ω‖ ^ 2 | gradFiltration g t] ω =
        φ ω * μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ω from hp]
      refine (mul_le_mul_of_nonneg_left hce
        (Set.indicator_apply_nonneg fun _ ↦ by positivity)).trans ?_
      by_cases hω : ω ∈ A t
      · have hlt : D₀ < D₁ * ‖gradient f (w t ω)‖ ^ 2 := by
          simpa [A, div_lt_iff₀ hD₁, mul_comm] using hω
        have h2 : D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2 ≤ 2 * D₁ * ‖gradient f (w t ω)‖ ^ 2 := by
          linarith
        rw [Set.indicator_of_mem hω]
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hω, zero_mul]
        exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)).trans_eq
      (by field_simp [hD₁.ne'])
  have hB_meas : ∀ t, MeasurableSet[gradFiltration g t] (B t) := fun t ↦ (hA_meas t).compl
  let S_small : Ω → ℝ := fun ω ↦
    (∑ t ∈ Finset.Icc 1 T, (B t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω) + ν₀
  have hB_ind_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ (B t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω) μ := fun t ht ↦
    (hvar_step t (Finset.mem_Icc.mp ht).1).1.indicator ((gradFiltration g).le t _ (hB_meas t))
  have hS_small_int := (integrable_finsetSum _ hB_ind_int).add (integrable_const ν₀)
  have hS_small_meas : Measurable S_small :=
    (Finset.measurable_sum _ fun t ht ↦ ((hg_meas t (Finset.mem_Icc.mp ht).1).norm.pow_const
      2).indicator ((gradFiltration g).le t _ (hB_meas t))).add measurable_const
  have hS_small_ge : ∀ ω, ν₀ ≤ S_small ω := fun ω ↦ le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)
  have hS_small_le : ∀ ω, S_small ω ≤ ν T ω := fun ω ↦ by
    dsimp only [S_small, ν]; rw [adaGradNormCond_eq_sum, add_comm ν₀]
    exact add_le_add (Finset.sum_le_sum fun t _ ↦ by by_cases hω : ω ∈ B t <;> simp [hω]) le_rfl
  have hS_small_div_int := integrable_div_sqrt_cond hν₀ hg_meas T hS_small_meas hS_small_int
    fun ω ↦ hν₀.le.trans (hS_small_ge ω)
  have hsqrt_S_small_int := integrable_sqrt_of_nonneg hS_small_meas hS_small_int
    fun ω ↦ hν₀.le.trans (hS_small_ge ω)
  have hB_exp : ∫ ω, S_small ω ∂μ ≤ 2 * D₀ * (T : ℝ) + ν₀ := by
    have hsum_int : ∫ ω, S_small ω ∂μ =
        (∑ t ∈ Finset.Icc 1 T, ∫ ω in B t, ‖g t ω‖ ^ 2 ∂μ) + ν₀ := by
      dsimp only [S_small]
      rw [integral_add (integrable_finsetSum _ hB_ind_int) (integrable_const ν₀),
        integral_finsetSum _ hB_ind_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦
        integral_indicator ((gradFiltration g).le t _ (hB_meas t))
    have hterm : ∀ t ∈ Finset.Icc 1 T, ∫ ω in B t, ‖g t ω‖ ^ 2 ∂μ ≤ 2 * D₀ := fun t ht ↦ by
      obtain ⟨hg2_int, hg2_ce⟩ := hvar_step t (Finset.mem_Icc.mp ht).1
      rw [← setIntegral_condExp ((gradFiltration g).le t) hg2_int (hB_meas t)]
      calc ∫ ω in B t, μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ω ∂μ
          ≤ ∫ _ in B t, (2 * D₀) ∂μ := by
            refine integral_mono_ae integrable_condExp.integrableOn
              (integrable_const (2 * D₀)).integrableOn ?_
            rw [Filter.EventuallyLE, ae_restrict_iff' ((gradFiltration g).le t _ (hB_meas t))]
            filter_upwards [hg2_ce] with ω hce hωB
            linarith [(le_div_iff₀' hD₁).mp (not_lt.mp hωB : ‖gradient f (w t ω)‖ ^ 2 ≤ D₀ / D₁)]
        _ = (2 * D₀) * μ.real (B t) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * D₀ := (mul_le_mul_of_nonneg_left measureReal_le_one (by linarith)).trans_eq
            (mul_one _)
    have hsum_le : ∑ t ∈ Finset.Icc 1 T, ∫ ω in B t, ‖g t ω‖ ^ 2 ∂μ ≤ 2 * D₀ * (T : ℝ) :=
      (Finset.sum_le_sum hterm).trans_eq (by simp [Nat.card_Icc]; ring)
    linarith [hsum_int, hsum_le]
  have hB_bound : (1 / (2 * D₁)) * ∫ ω, S_small ω / Real.sqrt (ν T ω) ∂μ ≤
      (1 / (2 * D₁)) * Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) := by
    have h1 := integral_mono hS_small_div_int hsqrt_S_small_int fun ω ↦
      (div_le_div_of_nonneg_left (hν₀.le.trans (hS_small_ge ω))
        (Real.sqrt_pos.mpr (hν₀.trans_le (hS_small_ge ω)))
        (Real.sqrt_le_sqrt (hS_small_le ω))).trans_eq Real.div_sqrt
    exact mul_le_mul_of_nonneg_left (h1.trans ((integral_sqrt_le_sqrt_integral
      (ae_of_all _ fun ω ↦ hν₀.le.trans (hS_small_ge ω)) hS_small_int).trans
      (Real.sqrt_le_sqrt hB_exp))) (by positivity)
  have hsplit_sqrt : ∫ ω, Real.sqrt (ν T ω) ∂μ =
      (∑ t ∈ Finset.Icc 1 T, ∫ ω, (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω / Real.sqrt (ν T ω) ∂μ)
        + ∫ ω, S_small ω / Real.sqrt (ν T ω) ∂μ := by
    rw [← integral_finsetSum _ hA_int, ← integral_add (integrable_finsetSum _ hA_int)
      hS_small_div_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hind : (∑ t ∈ Finset.Icc 1 T, ((A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω +
          (B t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω)) = ∑ t ∈ Finset.Icc 1 T, ‖g t ω‖ ^ 2 :=
      Finset.sum_congr rfl fun t _ ↦ by by_cases hω : ω ∈ A t <;> simp [B, hω]
    rw [Finset.sum_add_distrib] at hind
    dsimp only; rw [← Finset.sum_div, ← add_div, show (∑ t ∈ Finset.Icc 1 T,
        (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω) + S_small ω = ν T ω by
      dsimp only [S_small, ν]; rw [adaGradNormCond_eq_sum]; linarith [hind], Real.div_sqrt]
  have hX_le_pre : (1 / (2 * D₁)) * ∫ ω, Real.sqrt (ν T ω) ∂μ ≤
      (1 / (2 * D₁)) * Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) +
        C₁ + C₂ * ∫ ω, Real.log (ν T ω) ∂μ := by
    have hsplit := congrArg ((1 / (2 * D₁)) * ·) hsplit_sqrt
    rw [mul_add, Finset.mul_sum] at hsplit
    linarith [hsplit, Finset.sum_le_sum hA_term,
      adaGradNorm_stage1_sum_le hlow hL hg hvar hν₀ hη T, hB_bound]
  have hX_pos := integral_sqrt_cond_pos hν₀ hg_meas (fun s hs ↦ (hvar_step s hs).1) T
  have hlog_jensen := integral_log_cond_le_two_mul_log_integral_sqrt hν₀ hg_meas
    (fun s hs ↦ (hvar_step s hs).1) T
  have hC2_nn : 0 ≤ C₂ := thm1ConstC2_nonneg (isLSmooth_iff.mp hL).1 hη.le
  have hmul := mul_le_mul_of_nonneg_left
    (hX_le_pre.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_jensen hC2_nn)))
    (by positivity : 0 ≤ 2 * D₁)
  dsimp only [ν] at hmul
  rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * D₁ ≠ 0), one_mul, mul_add, mul_add,
    ← mul_assoc (2 * D₁), mul_one_div_cancel (by positivity : 2 * D₁ ≠ 0), one_mul] at hmul
  have hX_ineq : ∫ ω, Real.sqrt (ν T ω) ∂μ ≤ Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) + 2 * D₁ * C₁ +
      (4 * C₂ * D₁) * Real.log (∫ ω, Real.sqrt (ν T ω) ∂μ) :=
    hmul.trans_eq (by dsimp only [ν]; ring)
  exact (le_of_le_add_mul_log (by positivity : 0 ≤ 4 * C₂ * D₁) hX_pos hX_ineq).trans_eq (by ring)

private theorem thm1ConstC1_ge_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {fStar L D₀ D₁ η ν₀ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    (hlow : IsLowerBoundedBy fStar f) (hL : IsLSmooth L f) (hD₀ : 0 ≤ D₀) (hD₁ : 0 < D₁)
    (hη : 0 < η) (hν₀ : 0 < ν₀) :
    -thm1ConstC2 L η * Real.log ν₀ ≤ thm1ConstC1 f fStar L D₀ D₁ η w₁ ν₀ := by
  rw [thm1ConstC1_def, thm1ConstC2_def]
  have hf1 : 0 ≤ f w₁ - fStar := sub_nonneg.mpr (isLowerBoundedBy_iff.mp hlow w₁)
  have hL0 : 0 ≤ L := (isLSmooth_iff.mp hL).1
  have hpos_terms : 0 ≤ f w₁ - fStar + (η * D₁ / 2) * (‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀) +
      (2 * η * (L * η * D₁) ^ 2 + η * D₁ * (L * η) ^ 2 + (η / 2) * D₀) * (1 / Real.sqrt ν₀) := by
    positivity
  calc -(2 * L * η) * Real.log ν₀ = 4 * (0 - (L / 2) * η ^ 2 * Real.log ν₀) / η := by
        field_simp [hη.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hη.le

private theorem thm1ConstC3_gt_sqrt {C₁ C₂ D₁ ν₀ : ℝ} (hC₂ : 0 ≤ C₂) (hD₁ : 0 < D₁)
    (hν₀ : 0 < ν₀) (hC₁ : -C₂ * Real.log ν₀ ≤ C₁) :
    Real.sqrt ν₀ < thm1ConstC3 C₁ C₂ D₁ ν₀ := by
  rw [thm1ConstC3_def]
  set x : ℝ := 4 * C₂ * D₁; set y : ℝ := Real.sqrt ν₀
  have hx : 0 ≤ x := by positivity
  have hy : 0 < y := Real.sqrt_pos.mpr hν₀
  have hlog_ν₀ : Real.log ν₀ = 2 * Real.log y := by
    dsimp only [y]; rw [← Real.sq_sqrt hν₀.le, Real.log_pow]; norm_num
  have h4DC1 : -2 * x * Real.log y ≤ 4 * D₁ * C₁ := (mul_le_mul_of_nonneg_left hC₁
    (by positivity : 0 ≤ 4 * D₁)).trans_eq' (by rw [hlog_ν₀]; dsimp only [x]; ring)
  have hkey : 0 < y - 2 * x * Real.log y + 12 * x * Real.log (x + Real.exp 1) := by
    rcases eq_or_lt_of_le hx with hx0 | hxpos; · simp [← hx0, hy]
    have hlog_e : 1 ≤ Real.log (x + Real.exp 1) :=
      (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by linarith))
    have hlog2x : Real.log (2 * x) ≤ 2 * Real.log (x + Real.exp 1) :=
      (Real.log_le_log (by positivity) (by nlinarith [Real.one_lt_exp_iff.mpr one_pos] :
        2 * x ≤ (x + Real.exp 1) ^ 2)).trans_eq (by rw [Real.log_pow]; norm_num)
    have h1 : 2 * x * Real.log (y / (2 * x)) ≤ y - 2 * x := (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy (by positivity)))
      (by positivity : 0 ≤ 2 * x)).trans_eq (by field_simp [hxpos.ne'])
    have h2 : 2 * x * Real.log y ≤ 4 * x * Real.log (x + Real.exp 1) + (y - 2 * x) := by
      rw [show 2 * x * Real.log y = 2 * x * Real.log (2 * x) + 2 * x * Real.log (y / (2 * x)) by
        rw [Real.log_div hy.ne' (by positivity)]; ring]
      nlinarith [mul_le_mul_of_nonneg_left hlog2x (by positivity : 0 ≤ 2 * x)]
    nlinarith [mul_le_mul_of_nonneg_left hlog_e hx]
  rw [show 4 * D₁ * C₁ + 48 * C₂ * D₁ * Real.log (4 * C₂ * D₁ + Real.exp 1) + 2 * y =
      y + (y + 4 * D₁ * C₁ + 12 * x * Real.log (x + Real.exp 1)) by dsimp only [x]; ring]
  linarith

private theorem thm1Const_log_nonneg {C₁ C₂ D₁ ν₀ z : ℝ} (hC₂ : 0 ≤ C₂) (hD₁ : 0 < D₁)
    (hν₀ : 0 < ν₀) (hC₁ : -C₂ * Real.log ν₀ ≤ C₁) (hz : thm1ConstC3 C₁ C₂ D₁ ν₀ ≤ z) :
    0 ≤ C₁ + 2 * C₂ * Real.log z := by
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr hν₀)
    ((thm1ConstC3_gt_sqrt hC₂ hD₁ hν₀ hC₁).trans_le hz).le
  have hlog2 : Real.log ν₀ ≤ 2 * Real.log z := by
    rw [← Real.sq_sqrt hν₀.le, Real.log_pow]; push_cast; linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog2 hC₂]

/-- **Stage II (Expected Gradient Sum Bound, `Main_Results.tex:304–308`)**:
`(𝔼[√(∑_{t=1}^T ‖∇f(w_t)‖^2)])^2 ≤ (2√(2D₀T) + C₃)(C₁ + 2C₂ ln(2√(2D₀T) + C₃))`. -/
theorem adaGradNorm_sq_integral_sqrt_grad_sum_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η ν₀ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hlow : IsLowerBoundedBy fStar f) (hL : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hν₀ : 0 < ν₀) (hη : 0 < η) (T : ℕ) :
    let w := adaGradNormIter η w₁ ν₀ g
    let C₁ := thm1ConstC1 f fStar L D₀ D₁ η w₁ ν₀
    let C₂ := thm1ConstC2 L η
    let C₃ := thm1ConstC3 C₁ C₂ D₁ ν₀
    (∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2) ∂μ) ^ 2 ≤
      (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) *
        (C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)) := by
  intro w C₁ C₂ C₃
  have hg_unb := isUnbiasedStochasticGrad_iff.mp hg
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (hg_unb s hs).1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvar_step⟩
  have hC₂_nn : 0 ≤ C₂ := thm1ConstC2_nonneg (isLSmooth_iff.mp hL).1 hη.le
  have hC₁_ge := thm1ConstC1_ge_neg (w₁ := w₁) f hlow hL hD₀ hD₁ hη hν₀
  let ν := adaGradNormCond ν₀ g
  let A : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2
  let B : Ω → ℝ := fun ω ↦ Real.sqrt (ν T ω)
  have hA_int := integrable_finsetSum _ fun t (_ : t ∈ Finset.Icc 1 T) ↦
    integrable_sq_norm_grad_adaGradNormIter (μ := μ) hL.continuous_gradient η w₁ hν₀ hg_meas t
  have hB_int := integrable_sqrt_adaGradNormCond hν₀ hg_meas (fun s hs ↦ (hvar_step s hs).1) T
  have hA_meas : Measurable A := Finset.measurable_sum _ fun t _ ↦
    (hL.continuous_gradient.measurable.comp (measurable_iter η w₁ ν₀ hg_meas t)).norm.pow_const 2
  have hAB_int := integrable_div_sqrt_cond hν₀ hg_meas T hA_meas hA_int
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := sq_integral_sqrt_div_le
    (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (ae_of_all _ fun ω ↦ Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g T ω)) hA_int hB_int hAB_int
  have hB_le : ∫ ω, B ω ∂μ ≤ 2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃ := by
    have h1 := adaGradNorm_expected_sqrt_cond_le hlow hL hg hvar hν₀ hη T
    have h2 : Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) ≤
        Real.sqrt (2 * D₀ * (T : ℝ)) + Real.sqrt ν₀ := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hν₀.le]
      linarith [mul_nonneg (Real.sqrt_nonneg (2 * D₀ * (T : ℝ))) (Real.sqrt_nonneg ν₀)]
    dsimp only [C₃]; rw [thm1ConstC3_def]; linarith
  have hB_pos := integral_sqrt_cond_pos hν₀ hg_meas (fun s hs ↦ (hvar_step s hs).1) T
  have hAB_le : ∫ ω, A ω / B ω ∂μ ≤
      C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) := by
    have hterm_int : ∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν T ω)) μ :=
      fun t _ ↦ integrable_sq_grad_div_sqrt_cond hL w₁ hν₀ hg_meas t T
    rw [show (fun ω ↦ A ω / B ω) = fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
        ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν T ω) from funext fun ω ↦ Finset.sum_div _ _ _,
      integral_finsetSum _ hterm_int]
    have hmono_sum : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν T ω) ∂μ ≤
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ :=
      Finset.sum_le_sum fun t ht ↦ integral_mono (hterm_int t ht)
        (integrable_sq_grad_div_sqrt_cond hL w₁ hν₀ hg_meas t (t - 1)) fun ω ↦
        div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g
          (t - 1) ω)) (Real.sqrt_le_sqrt (adaGradNormCond_mono ν₀ g
            (Nat.sub_le_of_le_add (by have := (Finset.mem_Icc.mp ht).2; omega)) ω))
    have hlog_jensen := integral_log_cond_le_two_mul_log_integral_sqrt hν₀ hg_meas
      (fun s hs ↦ (hvar_step s hs).1) T
    linarith [hmono_sum, adaGradNorm_stage1_sum_le hlow hL hg hvar hν₀ hη T,
      mul_le_mul_of_nonneg_left hlog_jensen hC₂_nn,
      mul_le_mul_of_nonneg_left (Real.log_le_log hB_pos hB_le) (by linarith : 0 ≤ 2 * C₂)]
  exact hcs.trans ((mul_le_mul hAB_le hB_le hB_pos.le (thm1Const_log_nonneg hC₂_nn hD₁ hν₀ hC₁_ge
    (le_add_of_nonneg_left (by positivity)))).trans_eq (mul_comm _ _))

/-! ## Section 4: Theorem 1 and Remark 2 (Strong Growth) -/

/-- **Theorem 1 (`thm: adagrad_norm`, `Main_Results.tex:56–64`)**: high-probability convergence
rate of AdaGrad-Norm for any non-convex `L`-smooth lower-bounded objective under affine noise
variance. -/
theorem adaGradNorm_convergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η ν₀ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} {δ : ℝ}
    (hlow : IsLowerBoundedBy fStar f) (hL : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hν₀ : 0 < ν₀) (hη : 0 < η) (hT : 1 ≤ T) (hδ : 0 < δ) :
    let C₁ := thm1ConstC1 f fStar L D₀ D₁ η w₁ ν₀
    let C₂ := thm1ConstC2 L η
    let C₃ := thm1ConstC3 C₁ C₂ D₁ ν₀
    1 - δ ≤ μ.real {ω | minGradNormSq f (fun t ↦ adaGradNormIter η w₁ ν₀ g t ω) T ≤
      thm1Bound D₀ C₁ C₂ C₃ T δ} := by
  intro C₁ C₂ C₃
  have hg_unb := isUnbiasedStochasticGrad_iff.mp hg
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (hg_unb s hs).1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, _⟩
  let M : ℝ := (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) *
    (C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃))
  have hC₂_nn : 0 ≤ C₂ := thm1ConstC2_nonneg (isLSmooth_iff.mp hL).1 hη.le
  have hC₁_ge := thm1ConstC1_ge_neg (w₁ := w₁) f hlow hL hD₀ hD₁ hη hν₀
  have hC₃_pos := (Real.sqrt_pos.mpr hν₀).trans (thm1ConstC3_gt_sqrt hC₂_nn hD₁ hν₀ hC₁_ge)
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
    (thm1Const_log_nonneg hC₂_nn hD₁ hν₀ hC₁_ge (le_add_of_nonneg_left (by positivity)))
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2
  have hS_int := integrable_finsetSum _ fun t (_ : t ∈ Finset.Icc 1 T) ↦
    integrable_sq_norm_grad_adaGradNormIter (μ := μ) hL.continuous_gradient η w₁ hν₀ hg_meas t
  have hS_meas : Measurable S := Finset.measurable_sum _ fun t _ ↦
    (hL.continuous_gradient.measurable.comp (measurable_iter η w₁ ν₀ hg_meas t)).norm.pow_const 2
  have hR_int := integrable_sqrt_of_nonneg hS_meas hS_int
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprob := prob_minGradNormSq_le_of_sq_integral_sqrt_le hL.continuous_gradient hT
    (fun t _ ↦ measurable_iter η w₁ ν₀ hg_meas t) hM_nn hδ hR_int
    (adaGradNorm_sq_integral_sqrt_grad_sum_le hlow hL hg hvar hν₀ hη T)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hbound_eq : M / ((T : ℝ) * δ ^ 2) = thm1Bound D₀ C₁ C₂ C₃ T δ := by
    rw [thm1Bound_def]
    let Lterm : ℝ := C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)
    have h1 : 2 * Real.sqrt (2 * D₀ * (T : ℝ)) * Lterm / ((T : ℝ) * δ ^ 2) =
        2 * Real.sqrt (2 * D₀) * (2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) +
          C₁) / (Real.sqrt (T : ℝ) * δ ^ 2) := by
      conv_lhs =>
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * D₀) (T : ℝ), show (T : ℝ) * δ ^ 2 =
          (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * δ ^ 2 by rw [Real.mul_self_sqrt hTpos.le]]
      dsimp only [Lterm]; field_simp [(Real.sqrt_pos.mpr hTpos).ne', hδ.ne']; ring
    dsimp only [M]; rw [add_mul, add_div]; exact congrArg₂ (· + ·) h1 rfl
  simpa only [hbound_eq] using hprob

/-- Simplification of `thm1Bound` under strong growth (`D₀ = 0`). -/
theorem thm1Bound_zero (C₁ C₂ C₃ : ℝ) (T : ℕ) (δ : ℝ) :
    thm1Bound 0 C₁ C₂ C₃ T δ = C₃ * (C₁ + 2 * C₂ * Real.log C₃) / ((T : ℝ) * δ ^ 2) := by
  simp [thm1Bound_def]

/-- **Remark 2 (`Main_Results.tex:65–67`, Strong Growth `D₀ = 0`)**: under strong growth `D₀ = 0`,
Theorem 1 simplifies to an `O(1 / (T * δ ^ 2))` high-probability rate with a `T`-independent and
`δ`-independent numerator `C₃ * (C₁ + 2 * C₂ * Real.log C₃) ≥ 0`. -/
theorem adaGradNorm_strongGrowth_convergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₁ η ν₀ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} {δ : ℝ}
    (hlow : IsLowerBoundedBy fStar f) (hL : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ 0 D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hν₀ : 0 < ν₀) (hη : 0 < η) (hT : 1 ≤ T) (hδ : 0 < δ) :
    let C₁ := thm1ConstC1 f fStar L 0 D₁ η w₁ ν₀
    let C₂ := thm1ConstC2 L η
    let C₃ := thm1ConstC3 C₁ C₂ D₁ ν₀
    1 - δ ≤ μ.real {ω | minGradNormSq f (fun t ↦ adaGradNormIter η w₁ ν₀ g t ω) T ≤
      C₃ * (C₁ + 2 * C₂ * Real.log C₃) / ((T : ℝ) * δ ^ 2)} ∧
      0 ≤ C₃ * (C₁ + 2 * C₂ * Real.log C₃) := by
  intro C₁ C₂ C₃
  have hconv := adaGradNorm_convergence hlow hL hg hvar hν₀ hη hT hδ
  dsimp only at hconv; rw [thm1Bound_zero] at hconv
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨_, hD₁, _⟩
  have hC₂_nn : 0 ≤ C₂ := thm1ConstC2_nonneg (isLSmooth_iff.mp hL).1 hη.le
  have hC₁_ge := thm1ConstC1_ge_neg (w₁ := w₁) f hlow hL le_rfl hD₁ hη hν₀
  have hC₃_pos := (Real.sqrt_pos.mpr hν₀).trans (thm1ConstC3_gt_sqrt hC₂_nn hD₁ hν₀ hC₁_ge)
  exact ⟨hconv, mul_nonneg hC₃_pos.le (thm1Const_log_nonneg hC₂_nn hD₁ hν₀ hC₁_ge le_rfl)⟩

/-! ## Section 5: Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private noncomputable def nonvacObj (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - Real.cos (w.ofLp 0)) + (w.ofLp 1) ^ 2 / 2

private theorem nonvacObj_hasGradientAt (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt nonvacObj (WithLp.toLp 2 ![Real.sin (w.ofLp 0), w.ofLp 1]) w := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcos := ((Real.hasDerivAt_cos (w.ofLp 0)).const_sub 1).comp_hasFDerivAt w p0.hasFDerivAt
  rw [neg_neg] at hcos
  have hpow := ((hasDerivAt_pow 2 (w.ofLp 1)).div_const 2).comp_hasFDerivAt w p1.hasFDerivAt
  rw [show ((2 : ℕ) : ℝ) * w.ofLp 1 ^ (2 - 1) / 2 = w.ofLp 1 by norm_num] at hpow
  have hsum := hcos.add hpow
  change HasFDerivAt nonvacObj (Real.sin (w.ofLp 0) • p0 + w.ofLp 1 • p1) w at hsum
  rw [hasFDerivAt_iff_hasGradientAt] at hsum; convert hsum using 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext h
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p0, p1, Fin.sum_univ_two]; ring

private theorem nonvacObj_isLSmooth : IsLSmooth 1 nonvacObj := by
  rw [isLSmooth_iff]
  refine ⟨zero_le_one, fun w ↦ (nonvacObj_hasGradientAt w).differentiableAt, fun u v ↦ ?_⟩
  have hgrad : ∀ w, gradient nonvacObj w = WithLp.toLp 2 ![Real.sin (w.ofLp 0), w.ofLp 1] :=
    fun w ↦ (nonvacObj_hasGradientAt w).gradient
  rw [hgrad u, hgrad v, one_mul]
  have hsin : |Real.sin (u.ofLp 0) - Real.sin (v.ofLp 0)| ≤ |u.ofLp 0 - v.ofLp 0| := by
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |Real.sin ((u.ofLp 0 - v.ofLp 0) / 2)| * |Real.cos ((u.ofLp 0 + v.ofLp 0) / 2)|
        ≤ 2 * |(u.ofLp 0 - v.ofLp 0) / 2| * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
          Real.abs_sin_le_abs (by norm_num)) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by positivity)
      _ = |u.ofLp 0 - v.ofLp 0| := by
          rw [mul_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hsin_sq : (Real.sin (u.ofLp 0) - Real.sin (v.ofLp 0)) ^ 2 ≤ (u.ofLp 0 - v.ofLp 0) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr hsin
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]; linarith

private noncomputable def rademacherNoise (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if b then (1 : ℝ) else -1) • EuclideanSpace.single 0 1

private noncomputable def rademacherState (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0 => fun _ ↦ (w₁, ν₀)
  | 1 => fun _ ↦ (w₁, ν₀)
  | t + 2 => fun ω ↦
      let prev := rademacherState η w₁ ν₀ (t + 1) ω
      let gt := gradient nonvacObj prev.1 + rademacherNoise (ω (t + 1))
      let νt := prev.2 + ‖gt‖ ^ 2
      (prev.1 - (η / Real.sqrt νt) • gt, νt)

private noncomputable def rademacherGrad (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ)
    (t : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  gradient nonvacObj (rademacherState η w₁ ν₀ t ω).1 + rademacherNoise (ω t)

private theorem rademacher_cond_eq (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ)
    (t : ℕ) (ω : ℕ → Bool) :
    adaGradNormCond ν₀ (rademacherGrad η w₁ ν₀) t ω = (rademacherState η w₁ ν₀ (t + 1) ω).2 := by
  induction t with | zero => simp [adaGradNormCond_zero, rademacherState] | succ k ih =>
    rw [adaGradNormCond_succ, ih]; rfl

private theorem rademacher_iter_eq (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ)
    (t : ℕ) (ω : ℕ → Bool) :
    adaGradNormIter η w₁ ν₀ (rademacherGrad η w₁ ν₀) t ω = (rademacherState η w₁ ν₀ t ω).1 := by
  induction t with
  | zero => simp [adaGradNormIter_zero, rademacherState]
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp [adaGradNormIter_one, rademacherState]
    · rw [adaGradNormIter_succ_of_pos η w₁ ν₀ _ hk ω, ih, rademacher_cond_eq]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private theorem coordBefore_mono {s t : ℕ} (hst : s ≤ t) :
    (⨆ i ∈ Finset.Ico 1 s, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance) ≤
      ⨆ i ∈ Finset.Ico 1 t, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance :=
  biSup_mono fun _ hx ↦ Finset.mem_Ico.mpr
    ⟨(Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2.trans_le hst⟩

private theorem measurable_rademacherState (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ) :
    ∀ t : ℕ, @Measurable (ℕ → Bool) (EuclideanSpace ℝ (Fin 2) × ℝ)
      (⨆ i ∈ Finset.Ico 1 t, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance)
      inferInstance (rademacherState η w₁ ν₀ t)
  | 0 => measurable_const
  | 1 => measurable_const
  | t + 2 => by
      let m : MeasurableSpace (ℕ → Bool) := ⨆ i ∈ Finset.Ico 1 (t + 2),
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance
      have hprev : @Measurable _ _ m inferInstance (rademacherState η w₁ ν₀ (t + 1)) :=
        (measurable_rademacherState η w₁ ν₀ (t + 1)).mono (coordBefore_mono (by omega)) le_rfl
      have hle_bit : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance ≤ m :=
        le_iSup₂ (f := fun i (_ : i ∈ Finset.Ico 1 (t + 2)) ↦
          MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance) (t + 1)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hnoise : @Measurable (ℕ → Bool) (EuclideanSpace ℝ (Fin 2)) m inferInstance
          (fun ω ↦ rademacherNoise (ω (t + 1))) :=
        (Measurable.of_discrete (f := rademacherNoise)).comp fun _ hA ↦ hle_bit _ ⟨_, hA, rfl⟩
      have hgt := (nonvacObj_isLSmooth.continuous_gradient.measurable.comp hprev.fst).add hnoise
      have hν := hprev.snd.add (hgt.norm.pow_const 2)
      exact (hprev.fst.sub ((measurable_const.div
        (Real.continuous_sqrt.measurable.comp hν)).smul hgt)).prodMk hν

private theorem norm_add_unit_sq_le {E : Type*} [NormedAddCommGroup E] (u v : E) (hv : ‖v‖ = 1) :
    ‖u + v‖ ^ 2 ≤ 2 + 2 * ‖u‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le u v).trans_eq (by rw [hv])) 2
  nlinarith [sq_nonneg (‖u‖ - 1)]

/-- **Joint Intended-Domain Non-Vacuity Witness**: for every valid hyperparameter choice
`(η, ν₀, w₁)`, the smooth non-convex objective `f(w) = (1 - cos(w₀)) + w₁² / 2` on `ℝ²`
with unbiased Rademacher-perturbed stochastic gradients on `(ℕ → Bool, infinitePi Ber(1/2))`
jointly satisfies `IsLowerBoundedBy 0 f`, `IsLSmooth 1 f`, `¬ ConvexOn ℝ univ f`,
`IsUnbiasedStochasticGrad`, `IsAffineNoiseVariance` with `D₀ = 2 > 0, D₁ = 2 > 0`, and genuine
non-degenerate noise `‖g_t - ∇f(w_t)‖ = 1`. -/
theorem adaGradNorm_intended_domain_nonvacuity (η ν₀ : ℝ) (_hη : 0 < η) (hν₀ : 0 < ν₀)
    (w₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (D₀ D₁ : ℝ),
      IsProbabilityMeasure P ∧ ¬ ConvexOn ℝ Set.univ f ∧ IsLowerBoundedBy 0 f ∧
      IsLSmooth 1 f ∧ 0 < D₀ ∧ 0 < D₁ ∧
      IsUnbiasedStochasticGrad P f (adaGradNormIter η w₁ ν₀ g) g ∧
      IsAffineNoiseVariance P D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g ∧
      ∀ t ≥ 1, ∀ ω, ‖g t ω - gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ = 1 := by
  let μBool : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ μBool
  let g := rademacherGrad η w₁ ν₀
  have hnonconv : ¬ ConvexOn ℝ Set.univ nonvacObj := fun hconv ↦ by
    have hmid := hconv.2 (Set.mem_univ 0) (Set.mem_univ (WithLp.toLp 2 ![2 * Real.pi, 0]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [nonvacObj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
      show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring, Real.cos_pi, Real.cos_two_pi] at hmid
    linarith
  have hlow : IsLowerBoundedBy 0 nonvacObj := (isLowerBoundedBy_iff).mpr fun w ↦
    add_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (div_nonneg (sq_nonneg _) (by norm_num))
  have hg_meas : ∀ s : ℕ, Measurable (g s) := fun s ↦
    (nonvacObj_isLSmooth.continuous_gradient.measurable.comp ((measurable_rademacherState η w₁ ν₀
      s).mono (iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le) le_rfl).fst).add
      ((Measurable.of_discrete (f := rademacherNoise)).comp (measurable_pi_apply s))
  have hg_eq : ∀ t ω, g t ω = gradient nonvacObj (adaGradNormIter η w₁ ν₀ g t ω) +
      rademacherNoise (ω t) := fun t ω ↦ by dsimp only [g]; rw [rademacher_iter_eq]; rfl
  have hnoise_norm : ∀ b : Bool, ‖rademacherNoise b‖ = 1 := fun b ↦ by
    rw [rademacherNoise, norm_smul, Real.norm_eq_abs, show ‖(EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin 2))‖ = 1 by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp,
      mul_one]; cases b <;> norm_num
  have hnoise_mean : ∫ b, rademacherNoise b ∂μBool = 0 := by
    dsimp only [μBool]; rw [integral_bernoulliMeasure]; simp [rademacherNoise]; module
  have hgrad_sm : ∀ t : ℕ, StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ gradient nonvacObj (adaGradNormIter η w₁ ν₀ g t ω)) := fun t ↦
    stronglyMeasurable_grad_adaGradNormIter nonvacObj_isLSmooth.continuous_gradient η w₁ ν₀
      (fun s _ ↦ hg_meas s) t
  have hgrad_int : ∀ t : ℕ, Integrable
      (fun ω ↦ gradient nonvacObj (adaGradNormIter η w₁ ν₀ g t ω)) P := fun t ↦ by
    obtain ⟨C, hC0, hC⟩ := norm_grad_iter_bound nonvacObj_isLSmooth η w₁ hν₀ g t
    exact (integrable_const C).mono'
      ((hgrad_sm t).mono ((gradFiltration g).le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg hC0] using hC ω)
  have hnoise_int : ∀ t : ℕ, Integrable (fun ω ↦ rademacherNoise (ω t)) P := fun t ↦
    (integrable_const (1 : ℝ)).mono' ((Measurable.of_discrete (f := rademacherNoise)).comp
      (measurable_pi_apply t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by simp [hnoise_norm])
  have hnoise_ce : ∀ t : ℕ, P[fun ω ↦ rademacherNoise (ω t) | gradFiltration g t] =ᵐ[P] 0 :=
    fun t ↦ by
      let coord : ℕ → MeasurableSpace (ℕ → Bool) := fun i ↦
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance
      have hfil_le : gradFiltration g t ≤ ⨆ s ∈ ({s : ℕ | s ≠ t} : Set ℕ), coord s := by
        refine (gradFiltration_def g t ▸ inf_le_left).trans (iSup₂_le fun s hs ↦ ?_)
        have hm_s : @Measurable (ℕ → Bool) (EuclideanSpace ℝ (Fin 2))
            (⨆ i ∈ Finset.Ico 1 t, coord i) inferInstance (g s) := by
          have hst := (measurable_rademacherState η w₁ ν₀ s).mono
            (coordBefore_mono (Finset.mem_Ico.mp hs).2.le) le_rfl
          have hle_s : coord s ≤ ⨆ i ∈ Finset.Ico 1 t, coord i :=
            le_iSup₂ (f := fun i (_ : i ∈ Finset.Ico 1 t) ↦ coord i) s hs
          exact (nonvacObj_isLSmooth.continuous_gradient.measurable.comp hst.fst).add
            ((Measurable.of_discrete (f := rademacherNoise)).comp fun _ hA ↦ hle_s _ ⟨_, hA, rfl⟩)
        exact hm_s.comap_le.trans (iSup₂_le fun k hk ↦
          le_iSup₂ (f := fun i (_ : i ≠ t) ↦ coord i) k (Finset.mem_Ico.mp hk).2.ne)
      have hindep : Indep (coord t) (gradFiltration g t) P := by
        have hind : Indep (⨆ s ∈ ({t} : Set ℕ), coord s)
            (⨆ s ∈ ({s : ℕ | s ≠ t} : Set ℕ), coord s) P :=
          indep_iSup_of_disjoint (fun s ↦ (measurable_pi_apply s).comap_le)
            (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μBool) (X := fun _ x ↦ x)
              (fun _ ↦ measurable_id))
            (Set.disjoint_singleton_left.mpr fun (h : t ≠ t) ↦ h rfl)
        rw [iSup_singleton] at hind; exact indep_of_indep_of_le_right hind hfil_le
      have hsm_comap : StronglyMeasurable[coord t] (fun ω ↦ rademacherNoise (ω t)) :=
        ((Measurable.of_discrete (f := rademacherNoise)).comp
          (comap_measurable fun ω : ℕ → Bool ↦ ω t)).stronglyMeasurable
      refine (condExp_indep_eq (measurable_pi_apply t).comap_le (Filtration.le _ t)
        hsm_comap hindep).trans ?_
      have hint_eq : ∫ ω, rademacherNoise (ω t) ∂P = 0 := by rw [← integral_map
        (measurable_pi_apply t).aemeasurable (Measurable.of_discrete (f :=
        rademacherNoise)).aestronglyMeasurable, Measure.infinitePi_map_eval _ t, hnoise_mean]
      filter_upwards with _; simp only [hint_eq, Pi.zero_apply]
  refine ⟨nonvacObj, ℕ → Bool, inferInstance, P, g, 2, 2, inferInstance, hnonconv, hlow,
    nonvacObj_isLSmooth, by norm_num, by norm_num, ?_, ?_, fun t _ ω ↦ ?_⟩
  · rw [isUnbiasedStochasticGrad_iff]; intro t _
    have hgt_eq : g t = fun ω ↦ gradient nonvacObj (adaGradNormIter η w₁ ν₀ g t ω) +
        rademacherNoise (ω t) := funext (hg_eq t)
    refine ⟨hg_meas t, hgt_eq ▸ (hgrad_int t).add (hnoise_int t), ?_⟩
    filter_upwards [condExp_add (hgrad_int t) (hnoise_int t) (gradFiltration g t), hnoise_ce t]
      with ω ha hn
    rw [hgt_eq]; exact ha.trans (by rw [condExp_of_stronglyMeasurable ((gradFiltration g).le t)
      (hgrad_sm t) (hgrad_int t), Pi.add_apply, hn, Pi.zero_apply, add_zero])
  · rw [isAffineNoiseVariance_iff]; refine ⟨by norm_num, by norm_num, fun t _ ↦ ?_⟩
    obtain ⟨C, _, hC⟩ := norm_grad_iter_bound nonvacObj_isLSmooth η w₁ hν₀ g t
    have hg2_int : Integrable (fun ω ↦ ‖g t ω‖ ^ 2) P :=
      integrable_of_bound_meas ((hg_meas t).norm.pow_const 2) (C := 2 * C ^ 2 + 2) fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), hg_eq t ω]
        have h1 := norm_add_unit_sq_le (gradient nonvacObj (adaGradNormIter η w₁ ν₀ g t ω))
          (rademacherNoise (ω t)) (hnoise_norm (ω t))
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2; linarith
    have hrhs_sm : StronglyMeasurable[gradFiltration g t] (fun ω ↦ 2 + 2 *
        ‖gradient nonvacObj (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2) := (measurable_const.add
      (measurable_const.mul ((hgrad_sm t).norm.pow 2).measurable)).stronglyMeasurable
    have hrhs_int : Integrable
        (fun ω ↦ 2 + 2 * ‖gradient nonvacObj (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2) P :=
      (integrable_const (2 : ℝ)).add ((integrable_sq_norm_grad_adaGradNormIter
        nonvacObj_isLSmooth.continuous_gradient η w₁ hν₀ (fun s _ ↦ hg_meas s) t).const_mul 2)
    refine ⟨hg2_int, (condExp_mono (m := gradFiltration g t) hg2_int hrhs_int (ae_of_all _ fun ω ↦
      by dsimp only; rw [hg_eq t ω]; exact norm_add_unit_sq_le _ _ (hnoise_norm (ω t)))).trans_eq
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((gradFiltration g).le t)
        hrhs_sm hrhs_int))⟩
  · rw [hg_eq t ω, add_sub_cancel_left, hnoise_norm]

end NonVacuity

end Papers.arxiv_2305_18471

end
