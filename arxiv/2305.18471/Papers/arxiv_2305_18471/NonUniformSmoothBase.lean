module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.NonUniformSmoothGeom

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stage I Descent Analysis for `(L₀, L₁)`-Smooth AdaGrad-Norm (`arXiv:2305.18471v2`)

Unified Stage I weighted gradient-sum bound `adaGradNorm_l0l1_stage1_sum_le` covering both
`1 / 64 ≤ D₁` (direct Lemma 4 and combined `Error + Second Order II` absorption) and
`0 < D₁ < 1 / 64` (ball-chained effective smoothness `L_eff`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology

section StageOneHelpers

private theorem sum_Icc_sub_succ (φ : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, (φ t - φ (t + 1)) = φ 1 - φ (k + 1) := by
  induction k with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private theorem sum_Icc_sub_prev (φ : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, (φ (t - 1) - φ t) = φ 0 - φ k := by
  induction k with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring

section IntHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_sq_div_cond {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) : Integrable (fun ω ↦ ‖g t ω‖ ^ 2 / adaGradNormCond ν₀ g t ω) μ := by
  refine adaGradNorm_l0l1_integrable_of_bound_meas
    (((hg t ht).norm.pow_const 2).div (adaGradNorm_l0l1_measurable_cond ν₀ hg t))
    (C := 1) fun ω ↦ ?_
  have hp := adaGradNormCond_pos hν₀ g t ω
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le), div_le_one hp]
  exact norm_g_sq_le_adaGradNormCond hν₀.le g ht ω

private theorem integrable_norm_grad_mul_sq_div_cond_of_bd {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_grad : Continuous (gradient f)) (η ν₀ : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    (hν₀ : 0 < ν₀) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    {t : ℕ} (ht : 1 ≤ t) (c₁ : ℝ) (hc₁ : 0 ≤ c₁) :
    Integrable (fun ω ↦ (c₁ * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ / 2) *
      η ^ 2 * (‖g t ω‖ ^ 2 / adaGradNormCond ν₀ g t ω)) μ := by
  obtain ⟨C, _, hC⟩ := hgrad_bd t
  refine adaGradNorm_l0l1_integrable_of_bound_meas ((((measurable_const.mul
    (hf_grad.measurable.comp (adaGradNorm_l0l1_measurable_iter η w₁ ν₀ hg t)).norm).div_const
      2).mul_const _).mul (((hg t ht).norm.pow_const 2).div
      (adaGradNorm_l0l1_measurable_cond ν₀ hg t))) (C := (c₁ * C / 2) * η ^ 2) fun ω ↦ ?_
  have h1 : ‖g t ω‖ ^ 2 / adaGradNormCond ν₀ g t ω ≤ 1 :=
    (div_le_one (adaGradNormCond_pos hν₀ g t ω)).mpr (norm_g_sq_le_adaGradNormCond hν₀.le g ht ω)
  have h3 : (c₁ * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ / 2) * η ^ 2 ≤
      (c₁ * C / 2) * η ^ 2 := by gcongr; exact hC ω
  have h1_nn : 0 ≤ ‖g t ω‖ ^ 2 / adaGradNormCond ν₀ g t ω :=
    div_nonneg (sq_nonneg _) (adaGradNormCond_pos hν₀ g t ω).le
  have h3_nn : 0 ≤ (c₁ * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ / 2) * η ^ 2 := by positivity
  rw [abs_of_nonneg (mul_nonneg h3_nn h1_nn)]
  exact (mul_le_mul h3 h1 h1_nn (by positivity)).trans_eq (mul_one _)

private theorem integrable_sq_div_add_sq {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖g t ω‖ ^ 2 /
      (Real.sqrt (adaGradNormCond ν₀ g t ω) + Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2)
      μ :=
  adaGradNorm_l0l1_integrable_of_bound_meas (((hg t ht).norm.pow_const 2).div
    (((adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg t).add
      (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg (t - 1))).pow_const 2))
    (C := 1) fun ω ↦ by
      rw [abs_of_nonneg (by positivity)]; exact l0l1_sq_div_add_sq_le_one hν₀ g ht ω

private theorem integrable_sq_div_prev_add_sq {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) *
      (Real.sqrt (adaGradNormCond ν₀ g t ω) + Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2))
      μ := by
  refine adaGradNorm_l0l1_integrable_of_bound_meas (((hg t ht).norm.pow_const 2).div
    ((adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg (t - 1)).mul
      (((adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg t).add
        (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg (t - 1))).pow_const 2)))
    (C := 1 / Real.sqrt ν₀) fun ω ↦ ?_
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), div_mul_eq_div_div_swap]
  exact l0l1_div_le_div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (l0l1_sq_div_add_sq_le_one hν₀ g ht ω) (Real.sqrt_pos.mpr hν₀)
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
      (adaGradNorm_l0l1_stronglyMeasurable_cond_prev ν₀ hg ht).measurable)).stronglyMeasurable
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
  refine adaGradNorm_l0l1_integrable_of_bound_meas
    ((hmg.norm.pow_const 2).div
      ((adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg (t - 1)).pow_const 3))
    (C := 1 / Real.sqrt ν₀) fun ω ↦ ?_
  have hp := adaGradNormCond_pos hν₀ g (t - 1) ω
  have hsq : ‖stepGrad g (t - 1) ω‖ ^ 2 ≤ adaGradNormCond ν₀ g (t - 1) ω := by
    rw [stepGrad_of_pos g h1]; exact norm_g_sq_le_adaGradNormCond hν₀.le g h1 ω
  rw [abs_of_nonneg (by positivity), show (Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 3 =
      adaGradNormCond ν₀ g (t - 1) ω * Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) by
    rw [pow_succ, Real.sq_sqrt hp.le], div_mul_eq_div_div]
  exact l0l1_div_le_div_nonneg (div_nonneg (sq_nonneg _) hp.le) ((div_le_one hp).mpr hsq)
    (Real.sqrt_pos.mpr hν₀) (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))

omit [IsProbabilityMeasure μ] in
private theorem integrable_inner_grad_smul_of_bd {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_grad : Continuous (gradient f)) (η ν₀ : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    {t : ℕ} (ht : 1 ≤ t) (hg_int : Integrable (g t) μ) {c : Ω → ℝ}
    (hc_meas : Measurable c) {B : ℝ} (hc_bd : ∀ ω, |c ω| ≤ B) :
    Integrable (fun ω ↦ ⟪gradient f (adaGradNormIter η w₁ ν₀ g t ω), c ω • g t ω⟫) μ := by
  obtain ⟨C, hC0, hC⟩ := hgrad_bd t
  have hmeas := (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
    ((hf_grad.measurable.comp (adaGradNorm_l0l1_measurable_iter η w₁ ν₀ hg t)).prodMk
      (hc_meas.smul (hg t ht)))
  refine (hg_int.norm.const_mul (C * B)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪gradient f (adaGradNormIter η w₁ ν₀ g t ω), c ω • g t ω⟫|
      ≤ ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ * (|c ω| * ‖g t ω‖) :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ C * B * ‖g t ω‖ := (mul_le_mul (hC ω) (mul_le_mul_of_nonneg_right (hc_bd ω)
        (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hC0).trans_eq
        (mul_assoc C B _).symm

omit [IsProbabilityMeasure μ] in
private theorem integrable_err_term_of_bd {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_grad : Continuous (gradient f)) (η ν₀ : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    (hν₀ : 0 < ν₀) (hη : 0 < η) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s))
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    {t : ℕ} (ht : 1 ≤ t) (hg_int : Integrable (g t) μ) :
    Integrable (fun ω ↦ ⟪gradient f (adaGradNormIter η w₁ ν₀ g t ω),
      (η * (1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) -
        1 / Real.sqrt (adaGradNormCond ν₀ g t ω))) • g t ω⟫) μ := by
  refine integrable_inner_grad_smul_of_bd hf_grad η ν₀ w₁ hg hgrad_bd ht hg_int
    (measurable_const.mul ((measurable_const.div
      (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg (t - 1))).sub
      (measurable_const.div (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg t))))
    (B := η / Real.sqrt ν₀) fun ω ↦ ?_
  obtain ⟨h1, h2⟩ := l0l1_inv_sqrt_diff_bound hν₀ g t ω
  rw [abs_of_nonneg (mul_nonneg hη.le h1)]
  exact (mul_le_mul_of_nonneg_left h2 hη.le).trans_eq (mul_one_div η _)

end IntHelpers

private theorem l0l1_gap_algebra {s a b d_w c₀ c₁ η D₁ : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hdw : 0 ≤ d_w) (hdw_le : d_w ≤ η)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hη : 0 < η) (hD₁ : 0 ≤ D₁)
    (hc₁_lin : 4 * η * D₁ * c₁ ≤ 1 / 16) (hc₁_sq : 4 * D₁ * c₁ ^ 2 * η ^ 2 ≤ 1 / 16)
    (hlip : a - b ≤ (c₀ + c₁ * a) * d_w) :
    2 * η * D₁ * ((a ^ 2 - b ^ 2) / s) ≤
      (3 / 8 : ℝ) * (η * a ^ 2 / s) +
        (4 * c₀ ^ 2 * D₁ + 16 * D₁ ^ 2 * c₀ ^ 2) * (η * d_w ^ 2 / s) := by
  set δ : ℝ := (c₀ + c₁ * a) * d_w
  have hδ : 0 ≤ δ := by positivity
  have hsq_gap : a ^ 2 - b ^ 2 ≤ 2 * δ * a + δ ^ 2 := by
    by_cases had : a ≤ δ
    · have := pow_le_pow_left₀ ha had 2
      nlinarith [sq_nonneg b, mul_nonneg hδ ha]
    · have hle : a - δ ≤ b := by linarith
      nlinarith [sq_nonneg δ]
  have hsq_sub : δ ^ 2 ≤ 2 * (c₀ ^ 2 + c₁ ^ 2 * a ^ 2) * d_w ^ 2 := by
    dsimp only [δ]; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (c₀ - c₁ * a)]) (sq_nonneg _)
  have hgap_exp : a ^ 2 - b ^ 2 ≤ 2 * c₀ * d_w * a + 2 * c₁ * d_w * a ^ 2 +
      2 * c₀ ^ 2 * d_w ^ 2 + 2 * c₁ ^ 2 * d_w ^ 2 * a ^ 2 := by dsimp only [δ] at hsq_gap; linarith
  have ham1 : 4 * η * D₁ * c₀ * d_w * a / s ≤
      (1 / 4 : ℝ) * (η * a ^ 2 / s) + 16 * η * D₁ ^ 2 * c₀ ^ 2 * d_w ^ 2 / s :=
    ((mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((1 / 2 : ℝ) * a - 4 * D₁ * c₀ * d_w)] :
      4 * D₁ * c₀ * d_w * a ≤ (1 / 4 : ℝ) * a ^ 2 + 16 * D₁ ^ 2 * c₀ ^ 2 * d_w ^ 2)
      (div_pos hη hs).le).trans_eq' (by ring)).trans_eq (by ring)
  have ham2 : 4 * η * D₁ * c₁ * d_w * a ^ 2 / s ≤ (1 / 16 : ℝ) * (η * a ^ 2 / s) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul hc₁_lin hdw_le hdw (by norm_num))
      (div_nonneg (sq_nonneg a) hs.le)).trans_eq' (by ring)).trans_eq (by ring)
  have ham4 : 4 * η * D₁ * c₁ ^ 2 * d_w ^ 2 * a ^ 2 / s ≤ (1 / 16 : ℝ) * (η * a ^ 2 / s) := by
    have hcoeff : 4 * η * D₁ * c₁ ^ 2 * d_w ^ 2 ≤ (1 / 16 : ℝ) * η := by
      have hdw_sq : d_w ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hdw hdw_le 2
      calc 4 * η * D₁ * c₁ ^ 2 * d_w ^ 2 ≤ 4 * η * D₁ * c₁ ^ 2 * η ^ 2 := by gcongr
        _ = η * (4 * D₁ * c₁ ^ 2 * η ^ 2) := by ring
        _ ≤ η * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hc₁_sq hη.le
        _ = (1 / 16 : ℝ) * η := by ring
    exact ((mul_le_mul_of_nonneg_right hcoeff (div_nonneg (sq_nonneg a) hs.le)).trans_eq'
      (by ring)).trans_eq (by ring)
  have h0 := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgap_exp hs.le)
    (by positivity : 0 ≤ 2 * η * D₁))
  linarith [h0, ham1, ham2, ham4,
    show 2 * η * D₁ * ((2 * c₀ * d_w * a + 2 * c₁ * d_w * a ^ 2 +
        2 * c₀ ^ 2 * d_w ^ 2 + 2 * c₁ ^ 2 * d_w ^ 2 * a ^ 2) / s) =
      4 * η * D₁ * c₀ * d_w * a / s + 4 * η * D₁ * c₁ * d_w * a ^ 2 / s +
      4 * η * D₁ * c₀ ^ 2 * d_w ^ 2 / s + 4 * η * D₁ * c₁ ^ 2 * d_w ^ 2 * a ^ 2 / s by ring,
    show 4 * η * D₁ * c₀ ^ 2 * d_w ^ 2 / s + 16 * η * D₁ ^ 2 * c₀ ^ 2 * d_w ^ 2 / s =
      (4 * c₀ ^ 2 * D₁ + 16 * D₁ ^ 2 * c₀ ^ 2) * (η * d_w ^ 2 / s) by ring]

private theorem adaGradNorm_l0l1_error_split_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {η ν₀ D₁ c₀ c₁ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf_grad : Continuous (gradient f)) (hD₁ : 0 < D₁) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hc₁_lin : 4 * η * D₁ * c₁ ≤ 1 / 16) (hc₁_sq : 4 * D₁ * c₁ ^ 2 * η ^ 2 ≤ 1 / 16)
    (hg_meas : ∀ s ≥ 1, Measurable (g s))
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    (hν₀ : 0 < ν₀) (hη : 0 < η) {t : ℕ} (ht : 1 ≤ t)
    (hlip_ae : ∀ᵐ ω ∂μ, ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ -
        ‖gradient f (adaGradNormIter η w₁ ν₀ g (t - 1) ω)‖ ≤
      (c₀ + c₁ * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖) *
        ‖adaGradNormIter η w₁ ν₀ g t ω - adaGradNormIter η w₁ ν₀ g (t - 1) ω‖) :
    let w := adaGradNormIter η w₁ ν₀ g; let ν := adaGradNormCond ν₀ g
    let ξ := adaGradNormAux f η w₁ ν₀ g
    (fun ω ↦ 2 * (η / Real.sqrt (ν (t - 1) ω)) * D₁ * ‖gradient f (w t ω)‖ ^ 2 *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω) ≤ᵐ[μ]
      fun ω ↦ (3 / 8 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
        2 * η * D₁ * μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
        (4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) *
          (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3) := by
  intro w ν ξ
  have hν_sm := adaGradNorm_l0l1_stronglyMeasurable_cond_prev ν₀ hg_meas ht
  have hdiff_meas : Measurable (fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω)) :=
    (measurable_const.div (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg_meas (t - 1))).sub
      (measurable_const.div (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg_meas t))
  have hdiff_int : Integrable (fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω)) μ :=
    adaGradNorm_l0l1_integrable_of_bound_meas hdiff_meas (C := 1 / Real.sqrt ν₀) fun ω ↦ by
      obtain ⟨h1, _⟩ := l0l1_inv_sqrt_diff_bound hν₀ g t ω; rwa [abs_of_nonneg h1]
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
    (stronglyMeasurable_grad_adaGradNormIter hf_grad η w₁ ν₀ hg_meas t).norm.pow 2
  obtain ⟨C, _, hC⟩ := hgrad_bd t
  have hgn_diff_int : Integrable (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2 *
      (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) μ :=
    (hdiff_int.abs.const_mul (C ^ 2)).mono' ((hgn_sm.measurable.mono ((gradFiltration g).le t)
      le_rfl).mul hdiff_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)
          (abs_nonneg _))
  have hgap_sm : StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ (‖gradient f (w t ω)‖ ^ 2 - ‖gradient f (w (t - 1) ω)‖ ^ 2) /
        Real.sqrt (ν (t - 1) ω)) :=
    ((hgn_sm.sub ((hf_grad.comp_stronglyMeasurable
      ((stronglyMeasurable_adaGradNormIter η w₁ ν₀ hg_meas (t - 1)).mono
        ((gradFiltration g).mono (Nat.sub_le t 1)))).norm.pow 2)).div
      (Real.continuous_sqrt.comp_stronglyMeasurable hν_sm))
  have hgap_int : Integrable (fun ω ↦ (‖gradient f (w t ω)‖ ^ 2 -
      ‖gradient f (w (t - 1) ω)‖ ^ 2) / Real.sqrt (ν (t - 1) ω)) μ := by
    obtain ⟨C', _, hC'⟩ := hgrad_bd (t - 1)
    refine adaGradNorm_l0l1_integrable_of_bound_meas
      (hgap_sm.measurable.mono ((gradFiltration g).le t) le_rfl)
      (C := (C ^ 2 + C' ^ 2) / Real.sqrt ν₀) fun ω ↦ ?_
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω))]
    refine l0l1_div_le_div_nonneg (abs_nonneg _) ((abs_sub _ _).trans ?_) (Real.sqrt_pos.mpr hν₀)
      (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hC' ω) 2)
  have hsplit_eq : ((fun ω ↦ ‖gradient f (w t ω)‖ ^ 2) *
        fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω)) =
      (fun ω ↦ ξ (t - 1) ω - ξ t ω) + fun ω ↦ (‖gradient f (w t ω)‖ ^ 2 -
        ‖gradient f (w (t - 1) ω)‖ ^ 2) / Real.sqrt (ν (t - 1) ω) := funext fun ω ↦ by
    dsimp only [Pi.mul_apply, Pi.add_apply, ξ]; simp only [adaGradNormAux_def]; ring
  filter_upwards [condExp_inv_sqrt_mul_sq_div_add_sq hν₀ hg_meas ht, hmono_diff,
    condExp_mul_of_stronglyMeasurable_left hgn_sm hgn_diff_int hdiff_int,
    condExp_add (f := fun ω ↦ ξ (t - 1) ω - ξ t ω)
      (g := fun ω ↦ (‖gradient f (w t ω)‖ ^ 2 - ‖gradient f (w (t - 1) ω)‖ ^ 2) /
        Real.sqrt (ν (t - 1) ω))
      ((integrable_adaGradNormAux (μ := μ) hf_grad η w₁ hν₀ hg_meas (t - 1)).sub
        (integrable_adaGradNormAux (μ := μ) hf_grad η w₁ hν₀ hg_meas t))
      hgap_int (gradFiltration g t),
    hlip_ae] with ω h1 h2 h3 h4_add hlipω
  dsimp only [Pi.mul_apply, Pi.add_apply] at h1 h3 h4_add
  have hsp : 0 < Real.sqrt (ν (t - 1) ω) := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω)
  have hpull_ce :
      ‖gradient f (w t ω)‖ ^ 2 * ((1 / Real.sqrt (ν (t - 1) ω)) *
          μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
            gradFiltration g t] ω) ≤
        μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
          (‖gradient f (w t ω)‖ ^ 2 - ‖gradient f (w (t - 1) ω)‖ ^ 2) /
            Real.sqrt (ν (t - 1) ω) := by
    calc ‖gradient f (w t ω)‖ ^ 2 * ((1 / Real.sqrt (ν (t - 1) ω)) *
            μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
              gradFiltration g t] ω)
        ≤ ‖gradient f (w t ω)‖ ^ 2 * μ[fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω) -
            1 / Real.sqrt (ν t ω) | gradFiltration g t] ω :=
          mul_le_mul_of_nonneg_left (h1.trans_le h2) (sq_nonneg _)
      _ = μ[(fun ω ↦ ‖gradient f (w t ω)‖ ^ 2) *
            fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω) | gradFiltration g t] ω :=
          h3.symm
      _ = μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
            (‖gradient f (w t ω)‖ ^ 2 - ‖gradient f (w (t - 1) ω)‖ ^ 2) /
              Real.sqrt (ν (t - 1) ω) := by
          rw [hsplit_eq, h4_add, condExp_of_stronglyMeasurable ((gradFiltration g).le t) hgap_sm
            hgap_int]
  have hmul := mul_le_mul_of_nonneg_left hpull_ce (by positivity : 0 ≤ 2 * η * D₁)
  have hdiff_w : ‖w t ω - w (t - 1) ω‖ =
      (η / Real.sqrt (ν (t - 1) ω)) * ‖stepGrad g (t - 1) ω‖ := by
    dsimp only [w, ν]; rw [adaGradNormIter_sub_prev η w₁ ν₀ g ht ω, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos hη hsp)]
  have halg := l0l1_gap_algebra hsp (norm_nonneg (gradient f (w t ω))) (norm_nonneg _)
    (adaGradNorm_l0l1_step_sub_prev_norm_le hν₀ hη w₁ g ht ω) hc₀ hc₁ hη hD₁.le hc₁_lin hc₁_sq
    hlipω
  have hd_cube : (4 * c₀ ^ 2 * D₁ + 16 * D₁ ^ 2 * c₀ ^ 2) *
        (η * ‖w t ω - w (t - 1) ω‖ ^ 2 / Real.sqrt (ν (t - 1) ω)) =
      (4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) *
        (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3) := by
    rw [hdiff_w]; field_simp [hsp.ne']
  linarith [hmul, halg, hd_cube,
    show 2 * (η / Real.sqrt (ν (t - 1) ω)) * D₁ * ‖gradient f (w t ω)‖ ^ 2 *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω =
      2 * η * D₁ * (‖gradient f (w t ω)‖ ^ 2 * ((1 / Real.sqrt (ν (t - 1) ω)) *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω)) by ring,
    show (3 / 8 : ℝ) * (η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω)) =
      (3 / 8 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) by ring]

private theorem adaGradNorm_l0l1_condExp_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D₀ D₁ η ν₀ c₀ c₁ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf_cont : Continuous f) (hf_grad : Continuous (gradient f))
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hηc₁ : η * c₁ ≤ 1)
    (hc₁_lin : 4 * η * D₁ * c₁ ≤ 1 / 16) (hc₁_sq : 4 * D₁ * c₁ ^ 2 * η ^ 2 ≤ 1 / 16)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    (hν₀ : 0 < ν₀) (hη : 0 < η) {t : ℕ} (ht : 1 ≤ t)
    (hdesc_ae : ∀ᵐ ω ∂μ, f (adaGradNormIter η w₁ ν₀ g (t + 1) ω) ≤
      f (adaGradNormIter η w₁ ν₀ g t ω) + ⟪gradient f (adaGradNormIter η w₁ ν₀ g t ω),
        adaGradNormIter η w₁ ν₀ g (t + 1) ω - adaGradNormIter η w₁ ν₀ g t ω⟫ +
        ((c₀ + c₁ * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖) / 2) *
          ‖adaGradNormIter η w₁ ν₀ g (t + 1) ω - adaGradNormIter η w₁ ν₀ g t ω‖ ^ 2)
    (hlip_ae : ∀ᵐ ω ∂μ, ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ -
        ‖gradient f (adaGradNormIter η w₁ ν₀ g (t - 1) ω)‖ ≤
      (c₀ + c₁ * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖) *
        ‖adaGradNormIter η w₁ ν₀ g t ω - adaGradNormIter η w₁ ν₀ g (t - 1) ω‖) :
    let w := adaGradNormIter η w₁ ν₀ g; let ν := adaGradNormCond ν₀ g
    let ξ := adaGradNormAux f η w₁ ν₀ g
    μ[fun ω ↦ f (w (t + 1) ω) | gradFiltration g t] ≤ᵐ[μ]
      fun ω ↦ f (w t ω) - (η / 8) * (‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω)) +
        (2 * η * D₀) * μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω) *
          (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) | gradFiltration g t] ω +
        (2 * η * D₁) * μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
        (4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) *
          (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3) +
        (c₀ / 2) * η ^ 2 * μ[fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω | gradFiltration g t] ω := by
  intro w ν ξ
  have hg_unb := isUnbiasedStochasticGrad_iff.mp hg
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (hg_unb s hs).1
  have hgt_int : Integrable (g t) μ := (hg_unb t ht).2.1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨_, hD₁, hvar_step⟩
  obtain ⟨hg2_int, hg2_ce⟩ := hvar_step t ht
  let E_err : Ω → ℝ := (fun ω ↦ ⟪gradient f (w t ω),
    (η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω⟫) +
      fun ω ↦ (c₁ * ‖gradient f (w t ω)‖ / 2) * η ^ 2 * (‖g t ω‖ ^ 2 / ν t ω)
  have hdesc_split : (fun ω ↦ f (w (t + 1) ω)) ≤ᵐ[μ]
      fun ω ↦ f (w t ω) + ⟪gradient f (w t ω), -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)⟫ +
        E_err ω + (c₀ / 2) * η ^ 2 * (‖g t ω‖ ^ 2 / ν t ω) := by
    filter_upwards [hdesc_ae] with ω hω
    have hstep : w (t + 1) ω - w t ω = -((η / Real.sqrt (ν t ω)) • g t ω) := by
      dsimp only [w, ν]; rw [adaGradNormIter_succ_of_pos η w₁ ν₀ g ht ω, sub_sub_cancel_left]
    have hsplit : -((η / Real.sqrt (ν t ω)) • g t ω) = -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)
        + (η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω := by
      simp only [← neg_smul, ← add_smul]; congr 1; ring
    have hsq : ‖-((η / Real.sqrt (ν t ω)) • g t ω)‖ ^ 2 = η ^ 2 * (‖g t ω‖ ^ 2 / ν t ω) := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hη,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
        Real.sq_sqrt (adaGradNormCond_pos hν₀ g t ω).le]; ring
    rw [hstep, hsq] at hω; rw [hsplit, inner_add_right] at hω
    dsimp only [E_err, Pi.add_apply]; linarith
  have hgrad_sm := stronglyMeasurable_grad_adaGradNormIter hf_grad η w₁ ν₀ hg_meas t
  have hν_sm := adaGradNorm_l0l1_stronglyMeasurable_cond_prev ν₀ hg_meas ht
  have hfwt_sm : StronglyMeasurable[gradFiltration g t] (fun ω ↦ f (w t ω)) :=
    hf_cont.comp_stronglyMeasurable (stronglyMeasurable_adaGradNormIter η w₁ ν₀ hg_meas t)
  have hfwt_int := integrable_f_adaGradNormIter (μ := μ) hf_cont η w₁ hν₀ hg_meas t
  have hmain_int : Integrable (fun ω ↦
      ⟪gradient f (w t ω), -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)⟫) μ := by
    rw [show (fun ω ↦ ⟪gradient f (w t ω), -((η / Real.sqrt (ν (t - 1) ω)) • g t ω)⟫) =
        fun ω ↦ ⟪gradient f (w t ω), (-(η / Real.sqrt (ν (t - 1) ω))) • g t ω⟫ from
      funext fun ω ↦ by rw [neg_smul]]
    refine integrable_inner_grad_smul_of_bd hf_grad η ν₀ w₁ hg_meas hgrad_bd ht hgt_int
      (measurable_const.div (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg_meas (t - 1))).neg
      (B := η / Real.sqrt ν₀) fun ω ↦ ?_
    rw [abs_neg, abs_div, abs_of_pos hη,
      abs_of_pos (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω))]
    exact l0l1_div_le_div_nonneg hη.le le_rfl (Real.sqrt_pos.mpr hν₀)
      (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))
  have herr_int : Integrable E_err μ :=
    (integrable_err_term_of_bd hf_grad η ν₀ w₁ hν₀ hη hg_meas hgrad_bd ht hgt_int).add
      (integrable_norm_grad_mul_sq_div_cond_of_bd hf_grad η ν₀ w₁ hν₀ hg_meas hgrad_bd ht c₁ hc₁)
  have hsec_int := (integrable_sq_div_cond (μ := μ) hν₀ hg_meas ht).const_mul ((c₀ / 2) * η ^ 2)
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
    filter_upwards [hpull, (hg_unb t ht).2.2] with ω hω1 hω2
    rw [hω1, hω2, innerSL_apply_apply]; dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  let Y : Ω → ℝ := fun ω ↦ ‖g t ω‖ / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω))
  let XY : Ω → ℝ := fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω))
  have hY_eq : (fun ω ↦ ‖g t ω‖ * Y ω) = XY := funext fun ω ↦ by simp only [Y, XY]; ring
  have hY2_eq : (fun ω ↦ (Y ω) ^ 2) =
      fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 :=
    funext fun ω ↦ by simp only [Y, div_pow]
  have hXY_meas : Measurable XY := ((hg_meas t ht).norm.pow_const 2).div
    ((adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg_meas t).add
      (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg_meas (t - 1)))
  have hXY_int : Integrable XY μ := by
    refine hgt_int.norm.mono' hXY_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hsp1 := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g t ω)
    have hsp2 := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact ((show XY ω = ‖g t ω‖ * (‖g t ω‖ / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω))) by
      simp only [XY]; ring) ▸ mul_le_mul_of_nonneg_left ((div_le_one (add_pos hsp1 hsp2)).mpr
        ((norm_g_le_sqrt_adaGradNormCond hν₀.le g ht ω).trans (le_add_of_nonneg_right hsp2.le)))
      (norm_nonneg _)).trans_eq (mul_one _)
  let c_err : Ω → ℝ := fun ω ↦ 2 * η * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω)
  have hcoef_sm : StronglyMeasurable[gradFiltration g t] c_err := ((measurable_const.mul
    hgrad_sm.norm.measurable).div (Real.continuous_sqrt.measurable.comp
    (adaGradNorm_l0l1_stronglyMeasurable_cond_prev ν₀ hg_meas ht).measurable)).stronglyMeasurable
  obtain ⟨C, _, hC⟩ := hgrad_bd t
  have hcoef_XY_int : Integrable (fun ω ↦ c_err ω * XY ω) μ := by
    refine (hXY_int.norm.const_mul (2 * η * C / Real.sqrt ν₀)).mono'
      ((hcoef_sm.measurable.mono ((gradFiltration g).le t) le_rfl).mul
        hXY_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hXY_nn : 0 ≤ XY ω := div_nonneg (sq_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg hXY_nn]
    exact mul_le_mul_of_nonneg_right (l0l1_div_le_div_nonneg
      (mul_nonneg (by positivity) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hC ω) (by positivity)) (Real.sqrt_pos.mpr hν₀)
      (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))) hXY_nn
  have herr_pt : ∀ ω : Ω, E_err ω ≤ c_err ω * XY ω := fun ω ↦ by
    have hp0 := adaGradNormCond_pos hν₀ g (t - 1) ω; have hp1 := adaGradNormCond_pos hν₀ g t ω
    have hsp0 := Real.sqrt_pos.mpr hp0; have hsp1 := Real.sqrt_pos.mpr hp1
    have hdiff : ν t ω - ν (t - 1) ω = ‖g t ω‖ ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; dsimp only [ν]; simp
    have hsub : 1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω) = ‖g t ω‖ ^ 2 /
        (Real.sqrt (ν (t - 1) ω) * Real.sqrt (ν t ω) *
          (Real.sqrt (ν (t - 1) ω) + Real.sqrt (ν t ω))) := by
      rw [← hdiff, l0l1_inv_sqrt_sub_eq hp0 hp1]
    have hcs := (real_inner_le_norm (gradient f (w t ω))
      ((η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω)).trans_eq (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hη.le
          (l0l1_inv_sqrt_diff_bound hν₀ g t ω).1), hsub])
    have hpart1 : ⟪gradient f (w t ω),
          (η * (1 / Real.sqrt (ν (t - 1) ω) - 1 / Real.sqrt (ν t ω))) • g t ω⟫ ≤
        (η * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω)) * XY ω :=
      (hcs.trans_eq (by dsimp only [XY, ν]; field_simp [hsp0.ne', hsp1.ne',
        (add_pos hsp0 hsp1).ne']; ring)).trans ((mul_le_mul_of_nonneg_left
        ((div_le_one hsp1).mpr (norm_g_le_sqrt_adaGradNormCond hν₀.le g ht ω))
        (by positivity)).trans_eq (mul_one _))
    have hden_le : Real.sqrt (ν (t - 1) ω) * (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ≤
        2 * ν t ω := by
      have := Real.sqrt_le_sqrt (adaGradNormCond_mono ν₀ g (Nat.sub_le t 1) ω)
      nlinarith [Real.sq_sqrt hp1.le]
    have hpart2 : (c₁ * ‖gradient f (w t ω)‖ / 2) * η ^ 2 * (‖g t ω‖ ^ 2 / ν t ω) ≤
        (c₁ * η ^ 2 * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω)) * XY ω :=
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden_le)
        (by positivity : 0 ≤ c₁ * η ^ 2 * ‖gradient f (w t ω)‖ * ‖g t ω‖ ^ 2)).trans_eq'
        (by ring) |>.trans_eq (by dsimp only [XY]; simp only [div_eq_mul_inv, mul_inv]; ring)
    have hcomb : (η * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω)) * XY ω +
        (c₁ * η ^ 2 * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω)) * XY ω ≤ c_err ω * XY ω := by
      have hη_le2 : η + c₁ * η ^ 2 ≤ 2 * η := by
        nlinarith [mul_le_mul_of_nonneg_right hηc₁ hη.le]
      have hnn_xy : 0 ≤ ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω) * XY ω := by positivity
      calc (η * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω)) * XY ω +
            (c₁ * η ^ 2 * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω)) * XY ω
          = (η + c₁ * η ^ 2) * (‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω) * XY ω) := by ring
        _ ≤ (2 * η) * (‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω) * XY ω) :=
            mul_le_mul_of_nonneg_right hη_le2 hnn_xy
        _ = c_err ω * XY ω := by dsimp only [c_err]; ring
    dsimp only [E_err, Pi.add_apply]; linarith [hpart1, hpart2, hcomb]
  have herr_ce : μ[E_err | gradFiltration g t] ≤ᵐ[μ]
      fun ω ↦ (7 / 8 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
        (2 * η * D₀) * μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω) *
          (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) | gradFiltration g t] ω +
        (2 * η * D₁) * μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω +
        (4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) *
          (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3) := by
    filter_upwards [condExp_mono (m := gradFiltration g t) herr_int hcoef_XY_int
        (Eventually.of_forall herr_pt),
      condExp_mul_of_stronglyMeasurable_left hcoef_sm hcoef_XY_int hXY_int,
      sq_condExp_mul_le (m := gradFiltration g t)
        (by simpa [Real.norm_eq_abs, sq_abs] using hg2_int)
        (hY2_eq ▸ integrable_sq_div_add_sq (μ := μ) hν₀ hg_meas ht)
        (by simpa only [hY_eq] using hXY_int),
      hg2_ce, condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (Y ω)),
      condExp_inv_sqrt_mul_sq_div_add_sq hν₀ hg_meas ht,
      adaGradNorm_l0l1_error_split_ae hf_grad hD₁ hc₀ hc₁ hc₁_lin hc₁_sq hg_meas hgrad_bd hν₀ hη
        ht hlip_ae] with ω hm1 hp hh hg2ω hnn hpull_inv hsplit
    dsimp only [Pi.mul_apply] at hp
    have hh' : (μ[XY | gradFiltration g t] ω) ^ 2 ≤ μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ω *
        μ[fun ω ↦ (Y ω) ^ 2 | gradFiltration g t] ω := by
      simpa only [hY_eq, Real.norm_eq_abs, sq_abs] using hh
    have hsp_ν := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω)
    have ham : c_err ω * μ[XY | gradFiltration g t] ω ≤
        (1 / 2 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
          2 * (η / Real.sqrt (ν (t - 1) ω)) * (μ[XY | gradFiltration g t] ω) ^ 2 := by
      have hquad : 2 * (‖gradient f (w t ω)‖ * μ[XY | gradFiltration g t] ω) ≤
          (1 / 2 : ℝ) * ‖gradient f (w t ω)‖ ^ 2 + 2 * (μ[XY | gradFiltration g t] ω) ^ 2 := by
        nlinarith [sq_nonneg (‖gradient f (w t ω)‖ - 2 * μ[XY | gradFiltration g t] ω)]
      have hmul := mul_le_mul_of_nonneg_left hquad (div_pos hη hsp_ν).le
      dsimp only [c_err]
      linarith [hmul,
        show (η / Real.sqrt (ν (t - 1) ω)) *
            (2 * (‖gradient f (w t ω)‖ * μ[XY | gradFiltration g t] ω)) =
          2 * η * ‖gradient f (w t ω)‖ / Real.sqrt (ν (t - 1) ω) *
            μ[XY | gradFiltration g t] ω by ring,
        show (η / Real.sqrt (ν (t - 1) ω)) *
            ((1 / 2 : ℝ) * ‖gradient f (w t ω)‖ ^ 2 + 2 * (μ[XY | gradFiltration g t] ω) ^ 2) =
          (1 / 2 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
            2 * (η / Real.sqrt (ν (t - 1) ω)) * (μ[XY | gradFiltration g t] ω) ^ 2 by ring]
    have h2 : (μ[XY | gradFiltration g t] ω) ^ 2 ≤ (D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2) *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω := by
      simpa only [hY2_eq] using hh'.trans (mul_le_mul_of_nonneg_right hg2ω hnn)
    have h4a := (mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 2 * (η / Real.sqrt (ν (t - 1) ω)))).trans_eq (by ring :
      2 * (η / Real.sqrt (ν (t - 1) ω)) * ((D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2) *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω) =
      (2 * η * D₀) * ((1 / Real.sqrt (ν (t - 1) ω)) *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω) +
      2 * (η / Real.sqrt (ν (t - 1) ω)) * D₁ * ‖gradient f (w t ω)‖ ^ 2 *
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2 |
          gradFiltration g t] ω)
    rw [show (1 / Real.sqrt (ν (t - 1) ω)) * μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν t ω) +
          Real.sqrt (ν (t - 1) ω)) ^ 2 | gradFiltration g t] ω =
        μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω) * (Real.sqrt (ν t ω) +
          Real.sqrt (ν (t - 1) ω)) ^ 2) | gradFiltration g t] ω from hpull_inv] at h4a
    have h38_12 : (1 / 2 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) +
        (3 / 8 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) =
        (7 / 8 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) := by ring
    have hm1' := hm1.trans_eq hp
    dsimp only [w, ν, ξ] at hm1' ham h4a hsplit h38_12 ⊢
    linarith [hm1', ham, h4a, hsplit, h38_12]
  filter_upwards [condExp_mono (m := gradFiltration g t)
      (integrable_f_adaGradNormIter (μ := μ) hf_cont η w₁ hν₀ hg_meas (t + 1))
      (((hfwt_int.add hmain_int).add herr_int).add hsec_int) hdesc_split,
    condExp_add ((hfwt_int.add hmain_int).add herr_int) hsec_int (gradFiltration g t),
    condExp_add (hfwt_int.add hmain_int) herr_int (gradFiltration g t),
    condExp_add hfwt_int hmain_int (gradFiltration g t), hmain_ce, herr_ce,
    condExp_smul (μ := μ) ((c₀ / 2) * η ^ 2) (fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω) (gradFiltration g t)]
    with ω hmω h1 h2 h3 hmainω herrω hsm
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 hsm
  rw [h1, h2, h3, congrFun (condExp_of_stronglyMeasurable ((gradFiltration g).le t) hfwt_sm
    hfwt_int) ω, hmainω, show μ[fun ω ↦ (c₀ / 2) * η ^ 2 * (‖g t ω‖ ^ 2 / ν t ω) |
    gradFiltration g t] ω = (c₀ / 2) * η ^ 2 * μ[fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω |
    gradFiltration g t] ω from hsm] at hmω
  have hcoef_eq : -(η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω)) +
      (7 / 8 : ℝ) * η * ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) =
      -((η / 8) * (‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω))) := by ring
  dsimp only [w, ν, ξ] at hmω herrω hcoef_eq ⊢
  linarith [hmω, herrω, hcoef_eq]

/-- Unified Stage I weighted gradient-sum bound under a.e. step descent and gradient Lipschitz
hypotheses along the AdaGrad-Norm trajectory. -/
theorem adaGradNorm_l0l1_stage1_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar D₀ D₁ η ν₀ c₀ c₁ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hlow : IsLowerBoundedBy fStar f) (hf_cont : Continuous f) (hf_grad : Continuous (gradient f))
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hηc₁ : η * c₁ ≤ 1)
    (hc₁_lin : 4 * η * D₁ * c₁ ≤ 1 / 16) (hc₁_sq : 4 * D₁ * c₁ ^ 2 * η ^ 2 ≤ 1 / 16)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    (hν₀ : 0 < ν₀) (hη : 0 < η)
    (hdesc_ae : ∀ t ≥ 1, ∀ᵐ ω ∂μ, f (adaGradNormIter η w₁ ν₀ g (t + 1) ω) ≤
      f (adaGradNormIter η w₁ ν₀ g t ω) + ⟪gradient f (adaGradNormIter η w₁ ν₀ g t ω),
        adaGradNormIter η w₁ ν₀ g (t + 1) ω - adaGradNormIter η w₁ ν₀ g t ω⟫ +
        ((c₀ + c₁ * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖) / 2) *
          ‖adaGradNormIter η w₁ ν₀ g (t + 1) ω - adaGradNormIter η w₁ ν₀ g t ω‖ ^ 2)
    (hlip_ae : ∀ t ≥ 1, ∀ᵐ ω ∂μ, ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ -
        ‖gradient f (adaGradNormIter η w₁ ν₀ g (t - 1) ω)‖ ≤
      (c₀ + c₁ * ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖) *
        ‖adaGradNormIter η w₁ ν₀ g t ω - adaGradNormIter η w₁ ν₀ g (t - 1) ω‖) :
    let w := adaGradNormIter η w₁ ν₀ g; let ν := adaGradNormCond ν₀ g
    let C₁ : ℝ := 8 * (f w₁ - fStar + (2 * η * D₁) * (‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀) +
      (2 * η * D₀ + 8 * c₀ ^ 2 * η ^ 3 * D₁ + 32 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) *
        (1 / Real.sqrt ν₀) - (c₀ / 2) * η ^ 2 * Real.log ν₀) / η
    let C₂ : ℝ := 4 * c₀ * η
    0 ≤ C₂ ∧ -C₂ * Real.log ν₀ ≤ C₁ ∧
      ∀ T : ℕ, ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ ≤
          C₁ + C₂ * ∫ ω, Real.log (ν T ω) ∂μ := by
  intro w ν C₁ C₂
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, _⟩
  have hC₁_ge : -C₂ * Real.log ν₀ ≤ C₁ := by
    have hf1 : 0 ≤ f w₁ - fStar := sub_nonneg.mpr (isLowerBoundedBy_iff.mp hlow w₁)
    have hpos : 0 ≤ f w₁ - fStar + (2 * η * D₁) * (‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀) +
        (2 * η * D₀ + 8 * c₀ ^ 2 * η ^ 3 * D₁ + 32 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) *
          (1 / Real.sqrt ν₀) := by positivity
    calc -C₂ * Real.log ν₀ = 8 * (0 - (c₀ / 2) * η ^ 2 * Real.log ν₀) / η := by
          dsimp only [C₂]; field_simp [hη.ne']; ring
      _ ≤ C₁ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hη.le
  refine ⟨by dsimp only [C₂]; positivity, hC₁_ge, fun T ↦ ?_⟩
  let ξ := adaGradNormAux f η w₁ ν₀ g
  have hstep_int : ∀ t ≥ 1,
      (η / 8) * ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ ≤
      (∫ ω, f (w t ω) ∂μ - ∫ ω, f (w (t + 1) ω) ∂μ) +
      (2 * η * D₁) * (∫ ω, ξ (t - 1) ω ∂μ - ∫ ω, ξ t ω ∂μ) +
      (2 * η * D₀) * ∫ ω, ‖g t ω‖ ^ 2 /
        (Real.sqrt (ν (t - 1) ω) * (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) ∂μ +
      (4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) *
        ∫ ω, ‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3 ∂μ +
      (c₀ / 2) * η ^ 2 * ∫ ω, ‖g t ω‖ ^ 2 / ν t ω ∂μ := fun t ht ↦ by
    have hcomb := adaGradNorm_l0l1_condExp_step hf_cont hf_grad hc₀ hc₁ hηc₁ hc₁_lin hc₁_sq
      hg hvar hgrad_bd hν₀ hη ht (hdesc_ae t ht) (hlip_ae t ht)
    have ha1 := integrable_f_adaGradNormIter (μ := μ) hf_cont η w₁ hν₀ hg_meas t
    have ha2 := (adaGradNorm_l0l1_integrable_sq_grad_div_sqrt_cond (μ := μ) hf_grad η ν₀ w₁ hν₀
      hg_meas hgrad_bd t (t - 1)).const_mul (η / 8)
    have ha := ha1.sub ha2
    have hb : Integrable (fun ω ↦ (2 * η * D₀) * μ[fun ω ↦ ‖g t ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω) *
      (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) | gradFiltration g t] ω) μ :=
      integrable_condExp.const_mul _
    have hc : Integrable (fun ω ↦
        (2 * η * D₁) * μ[fun ω ↦ ξ (t - 1) ω - ξ t ω | gradFiltration g t] ω) μ :=
      integrable_condExp.const_mul _
    have hd : Integrable (fun ω ↦ (4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) *
        (‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3)) μ :=
      (integrable_stepGrad_sq_div_cube hν₀ hg_meas ht).const_mul _
    have he : Integrable (fun ω ↦
        (c₀ / 2) * η ^ 2 * μ[fun ω ↦ ‖g t ω‖ ^ 2 / ν t ω | gradFiltration g t] ω) μ :=
      integrable_condExp.const_mul _
    have hint := integral_mono_ae integrable_condExp ((((ha.add hb).add hc).add hd).add he) hcomb
    dsimp only [Pi.add_apply, Pi.sub_apply] at hint
    rw [integral_condExp ((gradFiltration g).le t), integral_add _ he, integral_add _ hd,
      integral_add _ hc, integral_add _ hb, integral_sub ha1 ha2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_condExp ((gradFiltration g).le t), integral_condExp ((gradFiltration g).le t),
      integral_condExp ((gradFiltration g).le t),
      integral_sub (integrable_adaGradNormAux hf_grad η w₁ hν₀ hg_meas (t - 1))
        (integrable_adaGradNormAux hf_grad η w₁ hν₀ hg_meas t)] at hint
    · linarith
    · exact ha
    · exact ha.add hb
    · exact (ha.add hb).add hc
    · exact ((ha.add hb).add hc).add hd
  have hsum_step : (η / 8) * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ ≤
      (∑ t ∈ Finset.Icc 1 T, (∫ ω, f (w t ω) ∂μ - ∫ ω, f (w (t + 1) ω) ∂μ)) +
      (2 * η * D₁) * ∑ t ∈ Finset.Icc 1 T, (∫ ω, ξ (t - 1) ω ∂μ - ∫ ω, ξ t ω ∂μ) +
      (2 * η * D₀) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖g t ω‖ ^ 2 /
        (Real.sqrt (ν (t - 1) ω) * (Real.sqrt (ν t ω) + Real.sqrt (ν (t - 1) ω)) ^ 2) ∂μ +
      (4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖stepGrad g (t - 1) ω‖ ^ 2 / (Real.sqrt (ν (t - 1) ω)) ^ 3 ∂μ +
      (c₀ / 2) * η ^ 2 * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖g t ω‖ ^ 2 / ν t ω ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht ↦ hstep_int t (Finset.mem_Icc.mp ht).1
  have htele_f : ∑ t ∈ Finset.Icc 1 T, (∫ ω, f (w t ω) ∂μ - ∫ ω, f (w (t + 1) ω) ∂μ) ≤
      f w₁ - fStar := by
    rw [sum_Icc_sub_succ (fun k ↦ ∫ ω, f (w k ω) ∂μ) T, show (fun ω ↦ f (w 1 ω)) = fun _ ↦ f w₁
      from funext fun ω ↦ by simp [w, adaGradNormIter_one], integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have hlow_int : fStar ≤ ∫ ω, f (w (T + 1) ω) ∂μ :=
      (by simp : ∫ _ : Ω, fStar ∂μ = fStar) ▸ integral_mono (integrable_const fStar)
        (integrable_f_adaGradNormIter hf_cont η w₁ hν₀ hg_meas (T + 1))
        fun ω ↦ isLowerBoundedBy_iff.mp hlow (w (T + 1) ω)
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
      dsimp only [ν] at ih ⊢; rw [Finset.sum_Icc_succ_top (by omega), ih, adaGradNormCond_succ]
      simp [a]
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
      refine Finset.sum_bij (fun t _ ↦ t - 1)
        (fun t ht ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
          by have := (Finset.mem_Icc.mp ht).2; omega⟩)
        (fun _ ha _ hb _ ↦ by
          have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
        (fun s hs ↦ ⟨s + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; omega,
          by have := (Finset.mem_Icc.mp hs).2; omega⟩, Nat.add_sub_cancel s 1⟩)
        fun t ht ↦ by rw [stepGrad_of_pos g (by have := (Finset.mem_Icc.mp ht).1; omega)]
    rw [hshift]
    exact (Finset.sum_le_sum fun s hs ↦ by
      rw [hsum_ν ω s, ha_step ω (Finset.mem_Icc.mp hs).1]).trans
      (sum_div_sqrt_cube_le (ha0 ω) (ha_nn ω) (T - 1))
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
    exact (Finset.sum_le_sum fun t ht ↦ by
      rw [hsum_ν ω t, ha_step ω (Finset.mem_Icc.mp ht).1]).trans
      ((sum_div_sum_le_log (ha0 ω) (ha_nn ω) T).trans_eq (by rw [hsum_ν ω T]; rfl))
  have hcomb_sum : (η / 8) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ ≤
      (f w₁ - fStar) + (2 * η * D₁) * (‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀) +
      (2 * η * D₀) * (1 / Real.sqrt ν₀) +
      (4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2) * (2 / Real.sqrt ν₀) +
      (c₀ / 2) * η ^ 2 * (∫ ω, Real.log (ν T ω) ∂μ - Real.log ν₀) := by
    linarith [hsum_step, htele_f,
      mul_le_mul_of_nonneg_left htele_ξ (by positivity : 0 ≤ 2 * η * D₁),
      mul_le_mul_of_nonneg_left hser1 (by positivity : 0 ≤ 2 * η * D₀),
      mul_le_mul_of_nonneg_left hser2
        (by positivity : 0 ≤ 4 * c₀ ^ 2 * η ^ 3 * D₁ + 16 * η ^ 3 * D₁ ^ 2 * c₀ ^ 2),
      mul_le_mul_of_nonneg_left hser3 (by positivity : 0 ≤ (c₀ / 2) * η ^ 2)]
  calc ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ
      = (8 / η) * ((η / 8) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ) := by field_simp [hη.ne']
    _ ≤ (8 / η) * _ := mul_le_mul_of_nonneg_left hcomb_sum (by positivity)
    _ = C₁ + C₂ * ∫ ω, Real.log (ν T ω) ∂μ := by dsimp only [C₁, C₂]; field_simp [hη.ne']; ring

end StageOneHelpers

end Papers.arxiv_2305_18471

end
