module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Qihuang Zhong, Liang
   Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "AdaSAM: Boosting
   Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum for Training Deep
   Neural Networks", arXiv:2303.00565 (v1), https://arxiv.org/abs/2303.00565v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00565.StepBounds
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Convergence Rate and Mini-Batch Linear Speedup of AdaSAM

Formalizes the main nonconvex convergence theorem (`Theorem 1`, ,
) and mini-batch linear speedup corollary (`Corollary 1`) of AdaSAM from
`arXiv:2303.00565v1`, under standard Lean axioms:

1. **Integrability and one-step descent** (`integrable_apply_auxSeq`, `one_step_auxSeq_descent`,
   `one_step_weighted_descent`): combines `TauCeti.HasLipschitzGrad` descent on the auxiliary
   sequence `auxSeq` with `Lemmas 5–10` (`StepBounds.lean`) at `μ² = 6`, `α² = 12`, `β = 3`,
   `λ₁² = 1/4`, `λ₂² = λ₃² = 1`, and step size `16 * L * γ ≤ ε`.
2. **Theorem 1** (`adaSAM_convergence_rate` and `adaSAM_convergence_rate_of_le_div`):
   telescopes `one_step_weighted_descent` over `t ∈ Finset.range T`, absorbs the repaired
   `L ^ 2 * ρ ^ 2 / ε` contribution from `term4_repaired_le` into `45 * G * L ^ 2 * ρ ^ 2 / ε`,
   and applies `Lemma 4` telescoping on `η_t` to recover the exact printed 7-term convergence
   rate bound of .
3. **Corollary 1 (Mini-batch linear speedup)** (`adaSAM_minibatch_rate_bound`,
   `adaSAM_minibatch_linear_speedup_finite`, and `adaSAM_minibatch_linear_speedup`): explicit
   finite-`T` six-rate bound for `γ = c_γ √(b / T)` and `ρ = c_ρ √(1 / (b * T))`, explicit
   `C / √(b * T)` bound when `b ^ 3 ≤ T` and `(16 * L * c_γ) ^ 2 * b ≤ ε ^ 2 * T`, and the
   asymptotic `Asymptotics.IsBigO Filter.atTop` linear-speedup rate
   `=O[atTop] (fun T ↦ 1 / √(b * T))`.

## Main declarations

- `Papers.arxiv_2303_00565.integrable_apply_auxSeq`
- `Papers.arxiv_2303_00565.one_step_auxSeq_descent`
- `Papers.arxiv_2303_00565.one_step_weighted_descent`
- `Papers.arxiv_2303_00565.adaSAM_convergence_rate`
- `Papers.arxiv_2303_00565.adaSAM_convergence_rate_of_le_div`
- `Papers.arxiv_2303_00565.adaSAM_minibatch_rate_bound`
- `Papers.arxiv_2303_00565.adaSAM_minibatch_linear_speedup_finite`
- `Papers.arxiv_2303_00565.adaSAM_minibatch_linear_speedup`

## Source correspondence

- `3-method.tex`, lines 110–122 and `6-appendix.tex`,
  lines 154–189: `one_step_auxSeq_descent`, `one_step_weighted_descent`, `adaSAM_convergence_rate`,
  `adaSAM_convergence_rate_of_le_div`.
- `3-method.tex`, lines 127–137 (`Corollary 1`): `adaSAM_minibatch_rate_bound`,
  `adaSAM_minibatch_linear_speedup_finite`, `adaSAM_minibatch_linear_speedup`.

## Formalization Notes

- Uses `L ^ 2 * ρ ^ 2 / ε` from `term4_repaired_le` (`6-appendix.tex`, )
  in `one_step_auxSeq_descent` and `one_step_weighted_descent`, and absorbs the extra
  `(8 * G * γ * L / ε) * (L ^ 2 * ρ ^ 2 / ε)` contribution into `45 * G * L ^ 2 * ρ ^ 2 / ε`
  (via `μ² = 6`, `α² = 12`, and `16 * L * γ ≤ ε`) so `adaSAM_convergence_rate` proves the exact
  printed `Theorem 1` bound (`3-method.tex`, line 119).
- Telescopes the auxiliary sequence `z_t = auxSeq ... t` with `z₀ = x₀` (`x_{-1} = x₀`),
  correcting the `x_t` / `x_{t+1}` misprints in `6-appendix.tex`, lines 167, 175, 181.
-/

public section

namespace Papers.arxiv_2303_00565

open MeasureTheory ProbabilityTheory Finset Filter
open scoped RealInnerProductSpace

section IntegrabilityHelpers

variable {d b : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}

private lemma continuous_of_lipschitz {L : ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) :
    Continuous grad :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, Real.coe_toNNReal L hL]
    exact hgradLip x y).continuous

private lemma integrable_inner_hadamard_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {A g η : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hg : Measurable g) (hη : Measurable η)
    {CA CG Cη : ℝ} (hCA : 0 ≤ CA) (hCG : 0 ≤ CG) (hCη : 0 ≤ Cη)
    (hA_bd : ∀ ω, ‖A ω‖ ≤ CA) (hg_bd : ∀ ω, ‖g ω‖ ≤ CG) (hη_bd : ∀ ω, ‖η ω‖ ≤ Cη) :
    Integrable (fun ω ↦ ⟪A ω, hadamard (g ω) (η ω)⟫) P := by
  have hm : Measurable (fun ω ↦ ⟪A ω, hadamard (g ω) (η ω)⟫) :=
    (hA.stronglyMeasurable.inner
      (continuous_hadamard.measurable.comp (hg.prodMk hη)).stronglyMeasurable).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable (CA * (CG * Cη))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hhad : ‖hadamard (g ω) (η ω)‖ ≤ CG * Cη := by
    have hsq : ‖hadamard (g ω) (η ω)‖ ^ 2 ≤ (CG * Cη) ^ 2 := by
      calc ‖hadamard (g ω) (η ω)‖ ^ 2
          ≤ ‖g ω‖ ^ 2 * ‖η ω‖ ^ 2 :=
            (norm_hadamard_sq_le_norm_sq_mul_piNorm_sq _ _).trans
              (mul_le_mul_of_nonneg_left (piNorm_sq_le_norm_sq _) (sq_nonneg _))
        _ ≤ CG ^ 2 * Cη ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hg_bd ω) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hη_bd ω) 2) (sq_nonneg _) (sq_nonneg _)
        _ = (CG * Cη) ^ 2 := by ring
    nlinarith [norm_nonneg (hadamard (g ω) (η ω)), mul_nonneg hCG hCη]
  calc ‖⟪A ω, hadamard (g ω) (η ω)⟫‖
      = |⟪A ω, hadamard (g ω) (η ω)⟫| := Real.norm_eq_abs _
    _ ≤ ‖A ω‖ * ‖hadamard (g ω) (η ω)‖ := abs_real_inner_le_norm _ _
    _ ≤ CA * (CG * Cη) := mul_le_mul (hA_bd ω) hhad (norm_nonneg _) hCA

private lemma integrable_norm_grad_hadamard_elemSqrt_sq {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {cfg : AdaSAMParams} {L G : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hL : 0 ≤ L) (hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hG_grad : ∀ x j, |grad x j| ≤ G)
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) :
    Integrable (fun ω ↦ ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
      (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2) P := by
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have htraj := measurable_adaSAMTraj ℱ cfg hgradF_uncurry hB_meas x₀ t le_rfl
  have hx_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params) :=
    htraj.1.mono (ℱ.le t) le_rfl
  have hη_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep) :=
    htraj.2.2.2.2.mono (ℱ.le t) le_rfl
  have hm : Measurable (fun ω ↦ ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
      (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2) :=
    ((continuous_hadamard.measurable.comp
      (((continuous_of_lipschitz hL hgradLip).measurable.comp hx_m).prodMk
        (continuous_elemSqrt.measurable.comp hη_m))).norm).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable
    (cfg.eps⁻¹ * (Real.sqrt (d : ℝ) * G) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := norm_hadamard_elemSqrt_sq_le (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
    (adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω)
    (fun j ↦ (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω j).2)
  have h2 : ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * G) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad _)) 2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcfg.eps_pos.le))

private lemma integrable_l1Norm_effStep_sub {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {cfg : AdaSAMParams} {G : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) :
    Integrable (fun ω ↦ EuclideanSpace.l1Norm
      ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) P := by
  have hη_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep) :=
    (measurable_adaSAMTraj ℱ cfg hgradF_uncurry
      (fun s hs ℓ ↦ hB_meas s hs.le ℓ) x₀ t le_rfl).2.2.2.2.mono (ℱ.le t) le_rfl
  have hη'_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) :=
    (measurable_adaSAMTraj ℱ cfg hgradF_uncurry
      (fun s hs ℓ ↦ hB_meas s (Nat.lt_succ_iff.mp hs) ℓ) x₀ (t + 1) le_rfl).2.2.2.2.mono
      (ℱ.le (t + 1)) le_rfl
  have hm : Measurable (fun ω ↦ EuclideanSpace.l1Norm
      ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) := by
    simp_rw [EuclideanSpace.l1Norm_def]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact continuous_abs.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp (hη_m.sub hη'_m))
  refine Integrable.of_bound hm.aestronglyMeasurable ((d : ℝ) * cfg.eps⁻¹)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (EuclideanSpace.l1Norm_nonneg _),
    l1Norm_sub_of_le (adaSAMTraj_effStep_succ_le hcfg hb hεG hG t ω)]
  calc ∑ j : Fin d, ((adaSAMTraj cfg gradF B x₀ t ω).effStep j -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j)
      ≤ ∑ _j : Fin d, cfg.eps⁻¹ := Finset.sum_le_sum fun j _ ↦ by
        have hhi := (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
          hcfg hb hεG hG t ω j).2
        have hlo := adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀)
          hcfg hb hεG hG (t + 1) ω j
        linarith
    _ = (d : ℝ) * cfg.eps⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma integrable_norm_sq_effStep_sub {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {cfg : AdaSAMParams} {G : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) :
    Integrable (fun ω ↦ ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
      (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2) P := by
  have hη_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep) :=
    (measurable_adaSAMTraj ℱ cfg hgradF_uncurry
      (fun s hs ℓ ↦ hB_meas s hs.le ℓ) x₀ t le_rfl).2.2.2.2.mono (ℱ.le t) le_rfl
  have hη'_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) :=
    (measurable_adaSAMTraj ℱ cfg hgradF_uncurry
      (fun s hs ℓ ↦ hB_meas s (Nat.lt_succ_iff.mp hs) ℓ) x₀ (t + 1) le_rfl).2.2.2.2.mono
      (ℱ.le (t + 1)) le_rfl
  refine Integrable.of_bound ((hη'_m.sub hη_m).norm.pow_const 2).aestronglyMeasurable
    ((Real.sqrt (d : ℝ) * cfg.eps⁻¹) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hbd : ∀ j, |(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j -
      (adaSAMTraj cfg gradF B x₀ t ω).effStep j| ≤ cfg.eps⁻¹ := fun j ↦ by
    have h0 := adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG (t + 1) ω j
    have h1 := adaSAMTraj_effStep_succ_le (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω j
    have h2 := (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω j).2
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_sqrt_card_mul_of_abs_le (inv_nonneg.mpr hcfg.eps_pos.le) hbd) 2

private lemma integrable_norm_sq_auxSeq_sub {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {cfg : AdaSAMParams} {G : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) :
    Integrable (fun ω ↦ ‖auxSeq cfg gradF B x₀ (t + 1) ω -
      auxSeq cfg gradF B x₀ t ω‖ ^ 2) P := by
  have hz_t : Measurable (auxSeq cfg gradF B x₀ t) :=
    (measurable_auxSeq ℱ cfg hgradF_uncurry
      (fun s hs ℓ ↦ hB_meas s hs.le ℓ) x₀ t le_rfl).mono (ℱ.le t) le_rfl
  have hz_s : Measurable (auxSeq cfg gradF B x₀ (t + 1)) :=
    (measurable_auxSeq ℱ cfg hgradF_uncurry
      (fun s hs ℓ ↦ hB_meas s (Nat.lt_succ_iff.mp hs) ℓ) x₀ (t + 1) le_rfl).mono
      (ℱ.le (t + 1)) le_rfl
  let C := (((t + 1 : ℕ) : ℝ) + cfg.beta1 / (1 - cfg.beta1)) *
      (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps) +
    ((t : ℝ) + cfg.beta1 / (1 - cfg.beta1)) * (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps)
  refine Integrable.of_bound ((hz_s.sub hz_t).norm.pow_const 2).aestronglyMeasurable
    (C ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hn : ‖auxSeq cfg gradF B x₀ (t + 1) ω - auxSeq cfg gradF B x₀ t ω‖ ≤ C := by
    have htri := norm_add_le
      (auxSeq cfg gradF B x₀ (t + 1) ω - x₀) (x₀ - auxSeq cfg gradF B x₀ t ω)
    rw [sub_add_sub_cancel, norm_sub_rev x₀] at htri
    exact htri.trans (add_le_add
      (norm_auxSeq_sub_init_le (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG (t + 1) ω)
      (norm_auxSeq_sub_init_le (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

private lemma integrable_norm_sq_grad_params {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {cfg : AdaSAMParams} {L G : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hL : 0 ≤ L) (hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hG_grad : ∀ x j, |grad x j| ≤ G) (hcfg : cfg.IsAdmissible) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) :
    Integrable (fun ω ↦ ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2) P := by
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have hx_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params) :=
    (measurable_adaSAMTraj ℱ cfg hgradF_uncurry hB_meas x₀ t le_rfl).1.mono (ℱ.le t) le_rfl
  have hm : Measurable (fun ω ↦ ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2) :=
    ((continuous_of_lipschitz hL hgradLip).measurable.comp hx_m).norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((Real.sqrt (d : ℝ) * G) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad _)) 2

end IntegrabilityHelpers

/-! ### Auxiliary-sequence integrability and one-step descent -/

section OneStepDescent

variable {d b : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}

/-- Bochner integrability of `f (auxSeq cfg gradF B x₀ t ·)` under `L`-smoothness, bounded
stochastic gradients, and adapted mini-batches. -/
theorem integrable_apply_auxSeq {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {L G : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hB_meas : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) :
    Integrable (fun ω ↦ f (auxSeq cfg gradF B x₀ t ω)) P := by
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have hgradF_uncurry := stronglyMeasurable_uncurry_of_hasLipschitzGrad hFSmooth hgradFMeas
  have hz_m : Measurable (auxSeq cfg gradF B x₀ t) :=
    (measurable_auxSeq ℱ cfg hgradF_uncurry hB_meas x₀ t le_rfl).mono (ℱ.le t) le_rfl
  have hm : Measurable (fun ω ↦ f (auxSeq cfg gradF B x₀ t ω)) :=
    hfSmooth.continuous.measurable.comp hz_m
  have hG_grad : ∀ x j, |grad x j| ≤ G := abs_grad_le_of_unbiased hgradFMeas hG0 hG hUnbiased
  let M : ℝ := Real.sqrt (d : ℝ) * G *
      (((t : ℝ) + cfg.beta1 / (1 - cfg.beta1)) * (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps)) +
    |f x₀|
  refine Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hdiff := abs_sub_le_sqrt_card_mul_of_hasLipschitzGrad hfSmooth hG0 hG_grad x₀
    (auxSeq cfg gradF B x₀ t ω)
  have hnorm := norm_auxSeq_sub_init_le (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω
  have htri : |f (auxSeq cfg gradF B x₀ t ω)| ≤
      |f (auxSeq cfg gradF B x₀ t ω) - f x₀| + |f x₀| := by
    simpa only [sub_add_cancel] using abs_add_le (f (auxSeq cfg gradF B x₀ t ω) - f x₀) (f x₀)
  rw [Real.norm_eq_abs]
  exact htri.trans (add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg (Real.sqrt_nonneg _) hG0))) le_rfl)

/-- One-step auxiliary-sequence descent inequality combining `L`-smoothness of `f` with the
individual inner-product and quadratic-step bounds under `16 * L * cfg.lr ≤ cfg.eps`. -/
theorem one_step_auxSeq_descent {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {L G σ : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    (hStep : 16 * L * cfg.lr ≤ cfg.eps)
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hB_meas : ∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hBt_indep : Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hBt_iid : iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hBt_law : ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    ∫ ω, f (auxSeq cfg gradF B x₀ (t + 1) ω) ∂P -
        ∫ ω, f (auxSeq cfg gradF B x₀ t ω) ∂P ≤
      -(cfg.lr / 2) *
          ∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
              (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P +
        41 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) +
        (4 * cfg.lr ^ 2 * L / cfg.eps) *
          (L ^ 2 * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((b : ℝ) * cfg.eps)) +
        (cfg.lr / (1 - cfg.beta1)) * G ^ 2 *
          ∫ ω, EuclideanSpace.l1Norm
            ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
              (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) ∂P +
        (3 * cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ((d : ℝ) * G ^ 2 / cfg.eps ^ 3) +
        (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr ^ 2 * L * G ^ 2 *
          ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
            (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P := by
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have hL : 0 ≤ L := hfSmooth.nonneg
  have hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖ := hfSmooth.lipschitz
  have hgradFLip : ∀ ξ x y, ‖gradF ξ x - gradF ξ y‖ ≤ L * ‖x - y‖ :=
    fun ξ ↦ (hFSmooth ξ).lipschitz
  have hgradF_uncurry := stronglyMeasurable_uncurry_of_hasLipschitzGrad hFSmooth hgradFMeas
  have hG_grad : ∀ x j, |grad x j| ≤ G := abs_grad_le_of_unbiased hgradFMeas hG0 hG hUnbiased
  have hB_past : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ) :=
    fun s hs ℓ ↦ hB_meas s hs.le ℓ
  have hB_succ : ∀ s < t + 1, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ) :=
    fun s hs ℓ ↦ hB_meas s (Nat.lt_succ_iff.mp hs) ℓ
  let x : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params
  let z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ auxSeq cfg gradF B x₀ t ω
  let z' : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ auxSeq cfg gradF B x₀ (t + 1) ω
  let η : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep
  let η' : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep
  let m : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).firstMoment
  let s_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ batchGrad gradF (B t ω) (x ω)
  let g_t : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ batchGrad gradF (B t ω) (x ω + samPerturb cfg.rho (s_t ω))
  let g₁ : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ batchGrad gradF (B t ω) (x ω + samPerturb cfg.rho (grad (x ω)))
  let Tm : Ω → ℝ := fun ω ↦ ⟪grad (z ω) - grad (x ω), -cfg.lr • hadamard (g_t ω) (η ω)⟫
  let T3 : Ω → ℝ := fun ω ↦ ⟪grad (x ω), -cfg.lr • hadamard (g₁ ω) (η ω)⟫
  have htraj_t := measurable_adaSAMTraj ℱ cfg hgradF_uncurry hB_past x₀ t le_rfl
  have hx_m : Measurable x := htraj_t.1.mono (ℱ.le t) le_rfl
  have hη_m : Measurable η := htraj_t.2.2.2.2.mono (ℱ.le t) le_rfl
  have hz_m : Measurable z :=
    (measurable_auxSeq ℱ cfg hgradF_uncurry hB_past x₀ t le_rfl).mono (ℱ.le t) le_rfl
  have hBt_m : ∀ ℓ, Measurable (fun ω ↦ B t ω ℓ) :=
    fun ℓ ↦ (hB_meas t le_rfl ℓ).mono (ℱ.le (t + 1)) le_rfl
  have hgt_m : Measurable g_t := measurable_batchGrad_comp hgradF_uncurry hBt_m
    (hx_m.add ((measurable_samPerturb cfg.rho).comp
      (measurable_batchGrad_comp hgradF_uncurry hBt_m hx_m)))
  have hg₁_m : Measurable g₁ := measurable_batchGrad_comp hgradF_uncurry hBt_m
    (hx_m.add ((measurable_samPerturb cfg.rho).comp
      ((continuous_of_lipschitz hL hgradLip).measurable.comp hx_m)))
  have hCG0 : 0 ≤ Real.sqrt (d : ℝ) * G := mul_nonneg (Real.sqrt_nonneg _) hG0
  have hCη0 : 0 ≤ Real.sqrt (d : ℝ) * cfg.eps⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hcfg.eps_pos.le)
  have hη_bd : ∀ ω, ‖η ω‖ ≤ Real.sqrt (d : ℝ) * cfg.eps⁻¹ := fun ω ↦
    norm_le_sqrt_card_mul_of_abs_le (inv_nonneg.mpr hcfg.eps_pos.le) fun j ↦ by
      rw [abs_of_nonneg (adaSAMTraj_effStep_nonneg hcfg hb hεG hG t ω j)]
      exact (adaSAMTraj_effStep_bounds hcfg hb hεG hG t ω j).2
  have hgrad_bd : ∀ (y : Ω → EuclideanSpace ℝ (Fin d)) ω, ‖grad (y ω)‖ ≤ Real.sqrt (d : ℝ) * G :=
    fun y ω ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad _)
  have hgt_bd : ∀ ω, ‖g_t ω‖ ≤ Real.sqrt (d : ℝ) * G := fun ω ↦
    norm_le_sqrt_card_mul_of_abs_le hG0 (abs_batchGrad_le hb hG _ _)
  have hg₁_bd : ∀ ω, ‖g₁ ω‖ ≤ Real.sqrt (d : ℝ) * G := fun ω ↦
    norm_le_sqrt_card_mul_of_abs_le hG0 (abs_batchGrad_le hb hG _ _)
  have hfz_int : Integrable (fun ω ↦ f (z ω)) P :=
    integrable_apply_auxSeq ℱ hcfg hb hεG hFSmooth hfSmooth hgradFMeas hUnbiased hG hB_past
  have hfz'_int : Integrable (fun ω ↦ f (z' ω)) P :=
    integrable_apply_auxSeq ℱ hcfg hb hεG hFSmooth hfSmooth hgradFMeas hUnbiased hG hB_succ
  have hl1_int : Integrable (fun ω ↦ EuclideanSpace.l1Norm (η ω - η' ω)) P :=
    integrable_l1Norm_effStep_sub ℱ hgradF_uncurry hG hcfg hb hεG hB_meas
  have hW_int : Integrable (fun ω ↦ ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2) P :=
    integrable_norm_grad_hadamard_elemSqrt_sq ℱ hgradF_uncurry hL hgradLip hG hG_grad
      hcfg hb hεG hB_past
  have hz_diff_int : Integrable (fun ω ↦ ‖z' ω - z ω‖ ^ 2) P :=
    integrable_norm_sq_auxSeq_sub ℱ hgradF_uncurry hG hcfg hb hεG hB_meas
  have hTm_int : Integrable Tm P := by
    have hm_A : Measurable (fun ω ↦ grad (z ω) - grad (x ω)) :=
      ((continuous_of_lipschitz hL hgradLip).measurable.comp hz_m).sub
        ((continuous_of_lipschitz hL hgradLip).measurable.comp hx_m)
    have hA_bd : ∀ ω, ‖grad (z ω) - grad (x ω)‖ ≤ 2 * (Real.sqrt (d : ℝ) * G) := fun ω ↦
      (norm_sub_le _ _).trans (by linarith [hgrad_bd z ω, hgrad_bd x ω])
    have hi := integrable_inner_hadamard_bound (P := P) hm_A hgt_m hη_m
      (mul_nonneg zero_le_two hCG0) hCG0 hCη0 hA_bd hgt_bd hη_bd
    rw [show Tm = fun ω ↦ (-cfg.lr) * ⟪grad (z ω) - grad (x ω), hadamard (g_t ω) (η ω)⟫ from
      funext fun ω ↦ real_inner_smul_right _ _ _]
    exact hi.const_mul (-cfg.lr)
  have hT3_int : Integrable T3 P := by
    have hi := integrable_inner_hadamard_bound (P := P)
      ((continuous_of_lipschitz hL hgradLip).measurable.comp hx_m) hg₁_m hη_m
      hCG0 hCG0 hCη0 (hgrad_bd x) hg₁_bd hη_bd
    rw [show T3 = fun ω ↦ (-cfg.lr) * ⟪grad (x ω), hadamard (g₁ ω) (η ω)⟫ from
      funext fun ω ↦ real_inner_smul_right _ _ _]
    exact hi.const_mul (-cfg.lr)
  have hpt_step : ∀ ω, f (z' ω) - f (z ω) ≤
      (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * EuclideanSpace.l1Norm (η ω - η' ω) +
        ((cfg.lr / 12) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          12 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps) +
        Tm ω + T3 ω + (L / 2) * ‖z' ω - z ω‖ ^ 2 := fun ω ↦ by
    have hLip_f := hfSmooth.apply_le_add_inner_add_div_norm_sq (z ω) (z' ω)
    have hsplit_z := auxSeq_succ_sub hcfg gradF B x₀ t ω
    have hvec_g : -(cfg.lr • hadamard (g_t ω) (η' ω)) =
        cfg.lr • hadamard (g_t ω) (η ω - η' ω) + (-cfg.lr • hadamard (g_t ω) (η ω)) := by
      calc -(cfg.lr • hadamard (g_t ω) (η' ω))
          = cfg.lr • (hadamard (g_t ω) (η ω) - hadamard (g_t ω) (η' ω)) +
              (-cfg.lr • hadamard (g_t ω) (η ω)) := by
            simp only [smul_sub, neg_smul]
            abel
        _ = cfg.lr • hadamard (g_t ω) (η ω - η' ω) + (-cfg.lr • hadamard (g_t ω) (η ω)) := by
            rw [hadamard_sub_right]
    have hinner_decomp : ⟪grad (z ω), z' ω - z ω⟫ =
        ⟪grad (z ω), (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) • hadamard (m ω) (η ω - η' ω)⟫ +
          ⟪grad (z ω), cfg.lr • hadamard (g_t ω) (η ω - η' ω)⟫ +
          Tm ω +
          ⟪grad (x ω), cfg.lr • hadamard (g₁ ω) (η ω) - cfg.lr • hadamard (g_t ω) (η ω)⟫ +
          T3 ω := by
      rw [hsplit_z, sub_eq_add_neg, hvec_g, inner_add_right, inner_add_right]
      dsimp only [Tm, T3]
      have hsub : ⟪grad (z ω), -cfg.lr • hadamard (g_t ω) (η ω)⟫ =
          ⟪grad (z ω) - grad (x ω), -cfg.lr • hadamard (g_t ω) (η ω)⟫ +
            ⟪grad (x ω), -cfg.lr • hadamard (g_t ω) (η ω)⟫ := by
        rw [← inner_add_left, sub_add_cancel]
      have hmid : ⟪grad (x ω), -cfg.lr • hadamard (g_t ω) (η ω)⟫ =
          ⟪grad (x ω), cfg.lr • hadamard (g₁ ω) (η ω) - cfg.lr • hadamard (g_t ω) (η ω)⟫ +
            ⟪grad (x ω), -cfg.lr • hadamard (g₁ ω) (η ω)⟫ := by
        rw [← inner_add_right]
        congr 1
        simp only [neg_smul]
        abel
      rw [hsub, hmid]
      ring
    have ht1 := term1_le (gradF := gradF) (grad := grad) (B := B) (x₀ := x₀)
      hcfg hb hG0 hG hG_grad t ω
    have ht1m := term1_momentum_le (gradF := gradF) (grad := grad) (B := B) (x₀ := x₀)
      hcfg hb hG0 hG hG_grad t ω
    have ht1_sum : ⟪grad (z ω),
          (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) • hadamard (m ω) (η ω - η' ω)⟫ +
        ⟪grad (z ω), cfg.lr • hadamard (g_t ω) (η ω - η' ω)⟫ ≤
        (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * EuclideanSpace.l1Norm (η ω - η' ω) := by
      have hcoeff : (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) * G ^ 2 *
            EuclideanSpace.l1Norm (η ω - η' ω) +
          cfg.lr * G ^ 2 * EuclideanSpace.l1Norm (η ω - η' ω) =
          (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * EuclideanSpace.l1Norm (η ω - η' ω) := by
        field_simp [hcfg.one_sub_beta1_ne_zero]
        ring
      linarith
    have ht2 := term2_le (gradF := gradF) (grad := grad) (B := B) (x₀ := x₀)
      hcfg hb hL hεG hG hgradFLip (by positivity : Real.sqrt 6 ≠ 0) t ω
    rw [Real.sq_sqrt (by norm_num)] at ht2
    have ht2' : ⟪grad (x ω),
          cfg.lr • hadamard (g₁ ω) (η ω) - cfg.lr • hadamard (g_t ω) (η ω)⟫ ≤
        (cfg.lr / 12) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          12 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps :=
      ht2.trans_eq (by ring)
    linarith
  let rhsFn : Ω → ℝ := fun ω ↦
    (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * EuclideanSpace.l1Norm (η ω - η' ω) +
      ((cfg.lr / 12) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
        12 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps) +
      Tm ω + T3 ω + (L / 2) * ‖z' ω - z ω‖ ^ 2
  have hW_c_int : Integrable (fun ω ↦
      (cfg.lr / 12) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
        12 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps) P :=
    (hW_int.const_mul _).add (integrable_const _)
  have hA_int : Integrable (fun ω ↦
      (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * EuclideanSpace.l1Norm (η ω - η' ω) +
        ((cfg.lr / 12) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          12 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps)) P :=
    (hl1_int.const_mul _).add hW_c_int
  have hATm_int : Integrable (fun ω ↦
      (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * EuclideanSpace.l1Norm (η ω - η' ω) +
        ((cfg.lr / 12) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          12 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps) + Tm ω) P :=
    hA_int.add hTm_int
  have hATmT3_int : Integrable (fun ω ↦
      (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * EuclideanSpace.l1Norm (η ω - η' ω) +
        ((cfg.lr / 12) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          12 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps) + Tm ω + T3 ω) P :=
    hATm_int.add hT3_int
  have hint_mono : ∫ ω, (f (z' ω) - f (z ω)) ∂P ≤ ∫ ω, rhsFn ω ∂P :=
    integral_mono (hfz'_int.sub hfz_int) (hATmT3_int.add (hz_diff_int.const_mul _)) hpt_step
  rw [integral_sub hfz'_int hfz_int] at hint_mono
  have hrhs_eq : ∫ ω, rhsFn ω ∂P =
      (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * ∫ ω, EuclideanSpace.l1Norm (η ω - η' ω) ∂P +
        (cfg.lr / 12) * ∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P +
        12 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps +
        ∫ ω, Tm ω ∂P + ∫ ω, T3 ω ∂P + (L / 2) * ∫ ω, ‖z' ω - z ω‖ ^ 2 ∂P := by
    dsimp only [rhsFn]
    rw [integral_add hATmT3_int (hz_diff_int.const_mul _),
      integral_add hATm_int hT3_int, integral_add hA_int hTm_int,
      integral_add (hl1_int.const_mul _) hW_c_int,
      integral_add (hW_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  rw [hrhs_eq] at hint_mono
  have htm : ∫ ω, Tm ω ∂P ≤
      (3 * cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ((d : ℝ) * G ^ 2 / cfg.eps ^ 3) +
        (cfg.lr / 8) * ∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P +
        5 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) := by
    refine (term_m_le (lam₁ := 1 / 2) (lam₂ := 1) (lam₃ := 1) (x₀ := x₀) ℱ
      hgradF_uncurry hgradFMeas hL hgradLip hgradFLip hG hUnbiased hcfg hb hεG hB_meas
      hBt_indep hBt_law (by norm_num) (by norm_num) (by norm_num)).trans_eq ?_
    field_simp [hcfg.eps_pos.ne', hcfg.one_sub_beta1_ne_zero]
    ring
  have ht3 : ∫ ω, T3 ω ∂P ≤
      (-cfg.lr + cfg.lr / 24) * ∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P +
        6 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps := by
    have ht3_raw := term3_le (alpha := Real.sqrt 12) (x₀ := x₀) ℱ hgradF_uncurry hgradFMeas
      hL hgradLip hG hUnbiased hcfg hb hεG hB_meas hBt_indep hBt_law (by positivity)
    rw [Real.sq_sqrt (by norm_num)] at ht3_raw
    exact ht3_raw.trans_eq (by ring)
  have ht4 : (L / 2) * ∫ ω, ‖z' ω - z ω‖ ^ 2 ∂P ≤
      (4 * cfg.lr ^ 2 * L / cfg.eps) *
          (∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P +
            L ^ 2 * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((b : ℝ) * cfg.eps)) +
        (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr ^ 2 * L * G ^ 2 *
          ∫ ω, ‖η' ω - η ω‖ ^ 2 ∂P := by
    refine (term4_repaired_le (beta := 3) (x₀ := x₀) ℱ hgradF_uncurry hgradFMeas hL hgradLip
      hgradFLip hG hUnbiased hVar hcfg hb hεG hB_meas hBt_indep hBt_iid hBt_law
      (by norm_num)).trans_eq ?_
    field_simp [hcfg.eps_pos.ne', hcfg.one_sub_beta1_ne_zero]
    ring
  have hW_nonneg : 0 ≤ ∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hStep_div : 4 * L * cfg.lr / cfg.eps ≤ 1 / 4 := by
    rw [div_le_iff₀ hcfg.eps_pos]
    linarith
  have hW_coeff :
      (cfg.lr / 12 + cfg.lr / 8 + (-cfg.lr + cfg.lr / 24) + 4 * cfg.lr ^ 2 * L / cfg.eps) *
          ∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P ≤
        -(cfg.lr / 2) * ∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P := by
    refine mul_le_mul_of_nonneg_right ?_ hW_nonneg
    have h1 : cfg.lr / 12 + cfg.lr / 8 + (-cfg.lr + cfg.lr / 24) +
        4 * cfg.lr ^ 2 * L / cfg.eps = cfg.lr * (4 * L * cfg.lr / cfg.eps - 3 / 4) := by ring
    have h2 : -(cfg.lr / 2) = cfg.lr * (1 / 4 - 3 / 4) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hStep_div _) hcfg.lr_pos.le
  dsimp only [x, η, η', z, z'] at hint_mono htm ht3 ht4 hW_coeff
  calc ∫ ω, f (auxSeq cfg gradF B x₀ (t + 1) ω) ∂P -
        ∫ ω, f (auxSeq cfg gradF B x₀ t ω) ∂P
      ≤ _ := hint_mono
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl htm) ht3) ht4
    _ = (cfg.lr / 12 + cfg.lr / 8 + (-cfg.lr + cfg.lr / 24) +
          4 * cfg.lr ^ 2 * L / cfg.eps) *
            ∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
              (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P +
          41 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) +
          (4 * cfg.lr ^ 2 * L / cfg.eps) *
            (L ^ 2 * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((b : ℝ) * cfg.eps)) +
          (cfg.lr / (1 - cfg.beta1)) * G ^ 2 *
            ∫ ω, EuclideanSpace.l1Norm
              ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
                (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) ∂P +
          (3 * cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
            ((d : ℝ) * G ^ 2 / cfg.eps ^ 3) +
          (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr ^ 2 * L * G ^ 2 *
            ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
              (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hW_coeff le_rfl)
          le_rfl) le_rfl) le_rfl) le_rfl

/-- One-step weighted gradient descent inequality isolating
`(cfg.lr / (2 * G)) * 𝔼‖grad (x_t)‖²` from `one_step_auxSeq_descent` via `G⁻¹ ≤ (η_{t-1})_j`. -/
theorem one_step_weighted_descent {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {L G σ : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    (hStep : 16 * L * cfg.lr ≤ cfg.eps)
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hB_meas : ∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hBt_indep : Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hBt_iid : iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hBt_law : ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    (cfg.lr / (2 * G)) *
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      ∫ ω, f (auxSeq cfg gradF B x₀ t ω) ∂P -
        ∫ ω, f (auxSeq cfg gradF B x₀ (t + 1) ω) ∂P +
        41 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) +
        (4 * cfg.lr ^ 2 * L / cfg.eps) *
          (L ^ 2 * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((b : ℝ) * cfg.eps)) +
        (cfg.lr / (1 - cfg.beta1)) * G ^ 2 *
          ∫ ω, EuclideanSpace.l1Norm
            ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
              (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) ∂P +
        (3 * cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ((d : ℝ) * G ^ 2 / cfg.eps ^ 3) +
        (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr ^ 2 * L * G ^ 2 *
          ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
            (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P := by
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have hgradF_uncurry := stronglyMeasurable_uncurry_of_hasLipschitzGrad hFSmooth hgradFMeas
  have hG_grad : ∀ x j, |grad x j| ≤ G := abs_grad_le_of_unbiased hgradFMeas hG0 hG hUnbiased
  have hB_past : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ) :=
    fun s hs ℓ ↦ hB_meas s hs.le ℓ
  have hgrad_int := integrable_norm_sq_grad_params (P := P) ℱ hgradF_uncurry hfSmooth.nonneg
    hfSmooth.lipschitz hG_grad hcfg hεG (x₀ := x₀) hB_past
  have hW_int := integrable_norm_grad_hadamard_elemSqrt_sq (P := P) ℱ hgradF_uncurry
    hfSmooth.nonneg hfSmooth.lipschitz hG hG_grad hcfg hb hεG (x₀ := x₀) hB_past
  have hint_le : G⁻¹ * ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      ∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
        (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (hgrad_int.const_mul _) hW_int fun ω ↦
      mul_norm_sq_le_norm_hadamard_elemSqrt_sq (inv_nonneg.mpr hG0) _
        fun j ↦ (adaSAMTraj_effStep_bounds hcfg hb hεG hG t ω j).1
  have hw_le : (cfg.lr / (2 * G)) *
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      (cfg.lr / 2) * ∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
        (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P := by
    rw [show cfg.lr / (2 * G) = (cfg.lr / 2) * G⁻¹ by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hint_le (div_nonneg hcfg.lr_pos.le zero_le_two)
  have hdesc := one_step_auxSeq_descent (x₀ := x₀) ℱ hcfg hb hεG hStep hFSmooth hfSmooth
    hgradFMeas hUnbiased hVar hG hB_meas hBt_indep hBt_iid hBt_law
  linarith

end OneStepDescent

/-! ### Main Convergence Theorem (`Theorem 1`) -/

section MainTheorem

variable {d b T : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}

/-- Nonconvex convergence rate of AdaSAM over `T > 0` steps under `L`-smoothness, bounded
mini-batch variance, bounded stochastic gradients (`cfg.eps ≤ G`), lower-bounded objective
`fStar ≤ f x`, and step size `16 * L * cfg.lr ≤ cfg.eps`. -/
theorem adaSAM_convergence_rate {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {L G σ fStar : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hT : 0 < T) (hεG : cfg.eps ≤ G)
    (hStep : 16 * L * cfg.lr ≤ cfg.eps)
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hfStar : ∀ x, fStar ≤ f x)
    (hB_meas : ∀ s < T, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hB_indep : ∀ t < T, Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hB_iid : ∀ t < T, iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hB_law : ∀ t < T, ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      2 * G * (f x₀ - fStar) / (cfg.lr * (T : ℝ)) +
        (8 * G * cfg.lr * L / cfg.eps) * (σ ^ 2 / ((b : ℝ) * cfg.eps)) +
        45 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps +
        2 * G ^ 3 / ((1 - cfg.beta1) * (T : ℝ)) * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) +
        (6 * cfg.lr ^ 2 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ((d : ℝ) * G ^ 3 / cfg.eps ^ 3) +
        2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr * L * G ^ 3 / (T : ℝ) *
          (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) +
        (8 * G * cfg.lr * L / cfg.eps) * (L * cfg.rho ^ 2 / cfg.eps) := by
  have hGpos : 0 < G := hcfg.eps_pos.trans_le hεG
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hgradF_uncurry := stronglyMeasurable_uncurry_of_hasLipschitzGrad hFSmooth hgradFMeas
  have hsum := Finset.sum_le_sum fun t ht ↦
    one_step_weighted_descent (x₀ := x₀) ℱ hcfg hb hεG hStep hFSmooth hfSmooth hgradFMeas
      hUnbiased hVar hG (fun s hs ℓ ↦ hB_meas s (lt_of_le_of_lt hs (Finset.mem_range.mp ht)) ℓ)
      (hB_indep t (Finset.mem_range.mp ht)) (hB_iid t (Finset.mem_range.mp ht))
      (hB_law t (Finset.mem_range.mp ht))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hfz0 : ∫ ω, f (auxSeq cfg gradF B x₀ 0 ω) ∂P = f x₀ := by
    simp [auxSeq_zero, integral_const, probReal_univ]
  have hfzT_int : Integrable (fun ω ↦ f (auxSeq cfg gradF B x₀ T ω)) P :=
    integrable_apply_auxSeq ℱ hcfg hb hεG hFSmooth hfSmooth hgradFMeas hUnbiased hG hB_meas
  have hfStar_le : fStar ≤ ∫ ω, f (auxSeq cfg gradF B x₀ T ω) ∂P := by
    have h := integral_mono (integrable_const fStar) hfzT_int fun ω ↦ hfStar _
    simpa [integral_const, probReal_univ] using h
  have htele_f : ∑ t ∈ Finset.range T,
      (∫ ω, f (auxSeq cfg gradF B x₀ t ω) ∂P -
        ∫ ω, f (auxSeq cfg gradF B x₀ (t + 1) ω) ∂P) ≤ f x₀ - fStar := by
    rw [Finset.sum_range_sub' (fun t ↦ ∫ ω, f (auxSeq cfg gradF B x₀ t ω) ∂P) T, hfz0]
    linarith
  have hl1_int : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦ EuclideanSpace.l1Norm
        ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
          (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) P := fun t ht ↦
    integrable_l1Norm_effStep_sub ℱ hgradF_uncurry hG hcfg hb hεG
      fun s hs ℓ ↦ hB_meas s (lt_of_le_of_lt hs (Finset.mem_range.mp ht)) ℓ
  have htele_l1 : ∑ t ∈ Finset.range T,
      ∫ ω, EuclideanSpace.l1Norm
        ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
          (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) ∂P ≤
      (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) := by
    rw [← integral_finsetSum (Finset.range T) hl1_int]
    calc ∫ ω, (∑ t ∈ Finset.range T, EuclideanSpace.l1Norm
          ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
            (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) ∂P
        ≤ ∫ _ω, ((d : ℝ) * (cfg.eps⁻¹ - G⁻¹)) ∂P :=
          integral_mono (integrable_finsetSum _ hl1_int) (integrable_const _)
            (sum_l1Norm_effStep_sub_le hcfg hb hεG hG T)
      _ = (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) := by simp
  have hl2_int : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦ ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
        (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2) P := fun t ht ↦
    integrable_norm_sq_effStep_sub ℱ hgradF_uncurry hG hcfg hb hεG
      fun s hs ℓ ↦ hB_meas s (lt_of_le_of_lt hs (Finset.mem_range.mp ht)) ℓ
  have htele_l2 : ∑ t ∈ Finset.range T,
      ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
        (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P ≤
      (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) := by
    rw [← integral_finsetSum (Finset.range T) hl2_int]
    calc ∫ ω, (∑ t ∈ Finset.range T,
          ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
            (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2) ∂P
        ≤ ∫ _ω, ((d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹)) ∂P :=
          integral_mono (integrable_finsetSum _ hl2_int) (integrable_const _)
            (sum_norm_sq_effStep_sub_le hcfg hb hεG hG T)
      _ = (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) := by simp
  have hc_l1 : 0 ≤ (cfg.lr / (1 - cfg.beta1)) * G ^ 2 :=
    mul_nonneg (div_nonneg hcfg.lr_pos.le hcfg.one_sub_beta1_pos.le) (sq_nonneg G)
  have hc_l2 : 0 ≤ (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr ^ 2 * L * G ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hfSmooth.nonneg)
      (sq_nonneg _)
  have hcomb : (cfg.lr / (2 * G)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      (f x₀ - fStar) +
        (T : ℝ) * (41 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) +
        (T : ℝ) * ((4 * cfg.lr ^ 2 * L / cfg.eps) *
          (L ^ 2 * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((b : ℝ) * cfg.eps))) +
        (cfg.lr / (1 - cfg.beta1)) * G ^ 2 * ((d : ℝ) * (cfg.eps⁻¹ - G⁻¹)) +
        (T : ℝ) * ((3 * cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ((d : ℝ) * G ^ 2 / cfg.eps ^ 3)) +
        (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr ^ 2 * L * G ^ 2 *
          ((d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹)) := by
    refine hsum.trans ?_
    have hl1 := mul_le_mul_of_nonneg_left htele_l1 hc_l1
    have hl2 := mul_le_mul_of_nonneg_left htele_l2 hc_l2
    linarith
  have hscale_pos : 0 < 2 * G / (cfg.lr * (T : ℝ)) :=
    div_pos (mul_pos zero_lt_two hGpos) (mul_pos hcfg.lr_pos hTpos)
  have hmul := mul_le_mul_of_nonneg_left hcomb hscale_pos.le
  have hlhs : 2 * G / (cfg.lr * (T : ℝ)) *
        ((cfg.lr / (2 * G)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P := by
    field_simp [hGpos.ne', hcfg.lr_pos.ne', hTpos.ne']
  rw [hlhs] at hmul
  have habsorb : 41 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps +
      (8 * G * cfg.lr * L / cfg.eps) * (L ^ 2 * cfg.rho ^ 2 / cfg.eps) ≤
      45 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps +
        (8 * G * cfg.lr * L / cfg.eps) * (L * cfg.rho ^ 2 / cfg.eps) := by
    have hL : 0 ≤ L := hfSmooth.nonneg
    have heps : 0 < cfg.eps := hcfg.eps_pos
    have hlr : 0 < cfg.lr := hcfg.lr_pos
    have hcoeff : 8 * G * cfg.lr * L / cfg.eps ≤ 4 * G := by
      rw [div_le_iff₀ heps]
      calc 8 * G * cfg.lr * L = G * (8 * cfg.lr * L) := by ring
        _ ≤ G * cfg.eps := mul_le_mul_of_nonneg_left (by linarith) hGpos.le
        _ ≤ 4 * G * cfg.eps := by nlinarith [hGpos, heps]
    have hrho_term_nn : 0 ≤ L ^ 2 * cfg.rho ^ 2 / cfg.eps := by positivity
    have hterm7_nn : 0 ≤ (8 * G * cfg.lr * L / cfg.eps) * (L * cfg.rho ^ 2 / cfg.eps) := by
      positivity
    have h1 : (8 * G * cfg.lr * L / cfg.eps) * (L ^ 2 * cfg.rho ^ 2 / cfg.eps) ≤
        (4 * G) * (L ^ 2 * cfg.rho ^ 2 / cfg.eps) :=
      mul_le_mul_of_nonneg_right hcoeff hrho_term_nn
    have h2 : 41 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps +
        (4 * G) * (L ^ 2 * cfg.rho ^ 2 / cfg.eps) =
        45 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps := by ring
    linarith
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P
      ≤ _ := hmul
    _ = 2 * G * (f x₀ - fStar) / (cfg.lr * (T : ℝ)) +
          (8 * G * cfg.lr * L / cfg.eps) * (σ ^ 2 / ((b : ℝ) * cfg.eps)) +
          (41 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps +
            (8 * G * cfg.lr * L / cfg.eps) * (L ^ 2 * cfg.rho ^ 2 / cfg.eps)) +
          2 * G ^ 3 / ((1 - cfg.beta1) * (T : ℝ)) * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) +
          (6 * cfg.lr ^ 2 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
            ((d : ℝ) * G ^ 3 / cfg.eps ^ 3) +
          2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr * L * G ^ 3 / (T : ℝ) *
            (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) := by
        field_simp [hGpos.ne', hcfg.lr_pos.ne', hTpos.ne', hcfg.eps_pos.ne',
          hcfg.one_sub_beta1_ne_zero, (Nat.cast_pos.mpr hb).ne']
        ring
    _ ≤ _ := by linarith

/-- Specialization of `adaSAM_convergence_rate` taking `0 < L` and the step-size bound
`cfg.lr ≤ cfg.eps / (16 * L)`. -/
theorem adaSAM_convergence_rate_of_le_div {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {L G σ fStar : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hT : 0 < T) (hεG : cfg.eps ≤ G)
    (hL : 0 < L) (hlr : cfg.lr ≤ cfg.eps / (16 * L))
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hfStar : ∀ x, fStar ≤ f x)
    (hB_meas : ∀ s < T, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hB_indep : ∀ t < T, Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hB_iid : ∀ t < T, iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hB_law : ∀ t < T, ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      2 * G * (f x₀ - fStar) / (cfg.lr * (T : ℝ)) +
        (8 * G * cfg.lr * L / cfg.eps) * (σ ^ 2 / ((b : ℝ) * cfg.eps)) +
        45 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps +
        2 * G ^ 3 / ((1 - cfg.beta1) * (T : ℝ)) * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) +
        (6 * cfg.lr ^ 2 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ((d : ℝ) * G ^ 3 / cfg.eps ^ 3) +
        2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr * L * G ^ 3 / (T : ℝ) *
          (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) +
        (8 * G * cfg.lr * L / cfg.eps) * (L * cfg.rho ^ 2 / cfg.eps) := by
  have hStep : 16 * L * cfg.lr ≤ cfg.eps := by
    have h := (le_div_iff₀ (by positivity : 0 < 16 * L)).mp hlr
    linarith
  exact adaSAM_convergence_rate ℱ hcfg hb hT hεG hStep hFSmooth hfSmooth hgradFMeas hUnbiased
    hVar hG hfStar hB_meas hB_indep hB_iid hB_law

end MainTheorem

/-! ### Mini-Batch Linear Speedup (`Corollary 1`) -/

section LinearSpeedup

variable {d b T : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}

private lemma minibatch_rate_bound_of_bounds {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {c_γ_lo c_γ_hi c_ρ L G σ fStar : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hT : 0 < T) (hεG : cfg.eps ≤ G)
    (hStep : 16 * L * cfg.lr ≤ cfg.eps) (hc_γ_lo : 0 < c_γ_lo)
    (hlr_lo : c_γ_lo * Real.sqrt ((b : ℝ) / (T : ℝ)) ≤ cfg.lr)
    (hlr_hi : cfg.lr ≤ c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ)))
    (hrho_hi : cfg.rho ≤ c_ρ * Real.sqrt (1 / ((b : ℝ) * (T : ℝ))))
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hfStar : ∀ x, fStar ≤ f x)
    (hB_meas : ∀ s < T, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hB_indep : ∀ t < T, Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hB_iid : ∀ t < T, iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hB_law : ∀ t < T, ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      (2 * G * (f x₀ - fStar) / c_γ_lo + 8 * G * c_γ_hi * L * σ ^ 2 / cfg.eps ^ 2) *
          (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) +
        (45 * G * L ^ 2 * c_ρ ^ 2 / cfg.eps) * (1 / ((b : ℝ) * (T : ℝ))) +
        (2 * G ^ 3 * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) / (1 - cfg.beta1)) * (1 / (T : ℝ)) +
        (8 * G * c_γ_hi * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2) *
          (1 / (Real.sqrt ((b : ℝ) * (T : ℝ)) * (T : ℝ))) +
        (2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * c_γ_hi * L * G ^ 3 * (d : ℝ) *
          ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹)) *
          (Real.sqrt (b : ℝ) / ((T : ℝ) * Real.sqrt (T : ℝ))) +
        (6 * c_γ_hi ^ 2 * L ^ 2 * cfg.beta1 ^ 2 * (d : ℝ) * G ^ 3 /
          ((1 - cfg.beta1) ^ 2 * cfg.eps ^ 3)) * ((b : ℝ) / (T : ℝ)) := by
  have hGpos : 0 < G := hcfg.eps_pos.trans_le hεG
  have heps : 0 < cfg.eps := hcfg.eps_pos
  have hlr_pos : 0 < cfg.lr := hcfg.lr_pos
  have h1mb1 : 0 < 1 - cfg.beta1 := hcfg.one_sub_beta1_pos
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrt_b : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hbpos
  have hrt_T : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hrt_div : 0 < Real.sqrt ((b : ℝ) / (T : ℝ)) := Real.sqrt_pos.mpr (div_pos hbpos hTpos)
  have hc_γ_hi_pos : 0 < c_γ_hi :=
    pos_of_mul_pos_left ((mul_pos hc_γ_lo hrt_div).trans_le (hlr_lo.trans hlr_hi)) hrt_div.le
  have hrate := adaSAM_convergence_rate (x₀ := x₀) ℱ hcfg hb hT hεG hStep hFSmooth hfSmooth
    hgradFMeas hUnbiased hVar hG hfStar hB_meas hB_indep hB_iid hB_law
  have hrt_mul_eq : Real.sqrt ((b : ℝ) * (T : ℝ)) = Real.sqrt (b : ℝ) * Real.sqrt (T : ℝ) :=
    Real.sqrt_mul hbpos.le (T : ℝ)
  have hrt_div_eq : Real.sqrt ((b : ℝ) / (T : ℝ)) = Real.sqrt (b : ℝ) / Real.sqrt (T : ℝ) :=
    Real.sqrt_div hbpos.le (T : ℝ)
  have hsqrt_div_mul_T : Real.sqrt ((b : ℝ) / (T : ℝ)) * (T : ℝ) =
      Real.sqrt ((b : ℝ) * (T : ℝ)) := by
    rw [hrt_div_eq, hrt_mul_eq]
    calc Real.sqrt (b : ℝ) / Real.sqrt (T : ℝ) * (T : ℝ)
        = Real.sqrt (b : ℝ) / Real.sqrt (T : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by
          rw [Real.mul_self_sqrt hTpos.le]
      _ = Real.sqrt (b : ℝ) * Real.sqrt (T : ℝ) := by field_simp [hrt_T.ne']
  have hsqrt_div_div_b : Real.sqrt ((b : ℝ) / (T : ℝ)) / (b : ℝ) =
      1 / Real.sqrt ((b : ℝ) * (T : ℝ)) := by
    rw [hrt_div_eq, hrt_mul_eq]
    calc Real.sqrt (b : ℝ) / Real.sqrt (T : ℝ) / (b : ℝ)
        = Real.sqrt (b : ℝ) / Real.sqrt (T : ℝ) / (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) := by
          rw [Real.mul_self_sqrt hbpos.le]
      _ = 1 / (Real.sqrt (b : ℝ) * Real.sqrt (T : ℝ)) := by
          field_simp [hrt_b.ne', hrt_T.ne']
  have hinv_bT : (Real.sqrt (1 / ((b : ℝ) * (T : ℝ)))) ^ 2 = 1 / ((b : ℝ) * (T : ℝ)) :=
    Real.sq_sqrt (one_div_nonneg.mpr (mul_nonneg hbpos.le hTpos.le))
  have hL := hfSmooth.nonneg
  have hterm1 : 2 * G * (f x₀ - fStar) / (cfg.lr * (T : ℝ)) ≤
      (2 * G * (f x₀ - fStar) / c_γ_lo) * (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) := by
    have hf_diff : 0 ≤ f x₀ - fStar := sub_nonneg.mpr (hfStar x₀)
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * G * (f x₀ - fStar))
      (mul_pos (mul_pos hc_γ_lo hrt_div) hTpos) (mul_le_mul_of_nonneg_right hlr_lo hTpos.le)
    refine h1.trans_eq ?_
    rw [mul_assoc c_γ_lo, hsqrt_div_mul_T]
    ring
  have hterm2 : (8 * G * cfg.lr * L / cfg.eps) * (σ ^ 2 / ((b : ℝ) * cfg.eps)) ≤
      (8 * G * c_γ_hi * L * σ ^ 2 / cfg.eps ^ 2) * (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) := by
    have h1 : (8 * G * cfg.lr * L / cfg.eps) * (σ ^ 2 / ((b : ℝ) * cfg.eps)) ≤
        (8 * G * (c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ))) * L / cfg.eps) *
          (σ ^ 2 / ((b : ℝ) * cfg.eps)) := by gcongr
    refine h1.trans_eq ?_
    calc (8 * G * (c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ))) * L / cfg.eps) *
          (σ ^ 2 / ((b : ℝ) * cfg.eps))
        = (8 * G * c_γ_hi * L * σ ^ 2 / cfg.eps ^ 2) *
            (Real.sqrt ((b : ℝ) / (T : ℝ)) / (b : ℝ)) := by ring
      _ = (8 * G * c_γ_hi * L * σ ^ 2 / cfg.eps ^ 2) *
            (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) := by rw [hsqrt_div_div_b]
  have hrho_sq : cfg.rho ^ 2 ≤ c_ρ ^ 2 * (1 / ((b : ℝ) * (T : ℝ))) :=
    (pow_le_pow_left₀ hcfg.rho_nonneg hrho_hi 2).trans_eq (by rw [mul_pow, hinv_bT])
  have hterm3 : 45 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps ≤
      (45 * G * L ^ 2 * c_ρ ^ 2 / cfg.eps) * (1 / ((b : ℝ) * (T : ℝ))) :=
    (by gcongr : 45 * G * L ^ 2 * cfg.rho ^ 2 / cfg.eps ≤
      45 * G * L ^ 2 * (c_ρ ^ 2 * (1 / ((b : ℝ) * (T : ℝ)))) / cfg.eps).trans_eq (by ring)
  have hterm4 : 2 * G ^ 3 / ((1 - cfg.beta1) * (T : ℝ)) * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) =
      (2 * G ^ 3 * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) / (1 - cfg.beta1)) * (1 / (T : ℝ)) := by
    field_simp [h1mb1.ne', hTpos.ne']
  have hlr_sq : cfg.lr ^ 2 ≤ c_γ_hi ^ 2 * ((b : ℝ) / (T : ℝ)) :=
    (pow_le_pow_left₀ hcfg.lr_pos.le hlr_hi 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (div_nonneg hbpos.le hTpos.le)])
  have hterm5 : (6 * cfg.lr ^ 2 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
        ((d : ℝ) * G ^ 3 / cfg.eps ^ 3) ≤
      (6 * c_γ_hi ^ 2 * L ^ 2 * cfg.beta1 ^ 2 * (d : ℝ) * G ^ 3 /
        ((1 - cfg.beta1) ^ 2 * cfg.eps ^ 3)) * ((b : ℝ) / (T : ℝ)) :=
    (by gcongr : (6 * cfg.lr ^ 2 * L ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ((d : ℝ) * G ^ 3 / cfg.eps ^ 3) ≤
        (6 * (c_γ_hi ^ 2 * ((b : ℝ) / (T : ℝ))) * L ^ 2 * cfg.beta1 ^ 2 /
            (1 - cfg.beta1) ^ 2) * ((d : ℝ) * G ^ 3 / cfg.eps ^ 3)).trans_eq (by
      field_simp [h1mb1.ne', heps.ne'])
  have hterm6 : 2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr * L * G ^ 3 / (T : ℝ) *
        (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) ≤
      (2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * c_γ_hi * L * G ^ 3 * (d : ℝ) *
        ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹)) *
        (Real.sqrt (b : ℝ) / ((T : ℝ) * Real.sqrt (T : ℝ))) := by
    have heps2 : 0 ≤ (cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (sq_pos_of_pos hcfg.eps_pos)
        (pow_le_pow_left₀ hcfg.eps_pos.le hεG 2))
    have h1 : 2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * cfg.lr * L * G ^ 3 / (T : ℝ) *
          (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) ≤
        2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) *
            (c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ))) * L * G ^ 3 / (T : ℝ) *
          (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) := by gcongr
    refine h1.trans_eq ?_
    rw [hrt_div_eq]
    field_simp [hTpos.ne', hrt_T.ne']
  have hterm7 : (8 * G * cfg.lr * L / cfg.eps) * (L * cfg.rho ^ 2 / cfg.eps) ≤
      (8 * G * c_γ_hi * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2) *
        (1 / (Real.sqrt ((b : ℝ) * (T : ℝ)) * (T : ℝ))) := by
    have h1 : (8 * G * cfg.lr * L / cfg.eps) * (L * cfg.rho ^ 2 / cfg.eps) ≤
        (8 * G * (c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ))) * L / cfg.eps) *
          (L * (c_ρ ^ 2 * (1 / ((b : ℝ) * (T : ℝ)))) / cfg.eps) := by gcongr
    refine h1.trans_eq ?_
    calc (8 * G * (c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ))) * L / cfg.eps) *
          (L * (c_ρ ^ 2 * (1 / ((b : ℝ) * (T : ℝ)))) / cfg.eps)
        = (8 * G * c_γ_hi * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2) *
            ((Real.sqrt ((b : ℝ) / (T : ℝ)) / (b : ℝ)) * (1 / (T : ℝ))) := by ring
      _ = (8 * G * c_γ_hi * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2) *
            (1 / (Real.sqrt ((b : ℝ) * (T : ℝ)) * (T : ℝ))) := by
          rw [hsqrt_div_div_b]
          ring
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P
      ≤ _ := hrate
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          hterm1 hterm2) hterm3) hterm4.le) hterm5) hterm6) hterm7
    _ = _ := by ring

/-- Explicit finite-horizon rate bound under parameter choices `γ = c_γ * √(b / T)` and
`ρ = c_ρ * √(1 / (b * T))`, displaying all six asymptotic orders `O(1/√(bT))`, `O(1/(bT))`,
`O(1/T)`, `O(1/(b^{1/2} T^{3/2}))`, `O(b^{1/2}/T^{3/2})`, and `O(b/T)`. -/
theorem adaSAM_minibatch_rate_bound {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {c_γ c_ρ L G σ fStar : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hT : 0 < T) (hεG : cfg.eps ≤ G)
    (hStep : 16 * L * cfg.lr ≤ cfg.eps)
    (hlr : cfg.lr = c_γ * Real.sqrt ((b : ℝ) / (T : ℝ)))
    (hrho : cfg.rho = c_ρ * Real.sqrt (1 / ((b : ℝ) * (T : ℝ))))
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hfStar : ∀ x, fStar ≤ f x)
    (hB_meas : ∀ s < T, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hB_indep : ∀ t < T, Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hB_iid : ∀ t < T, iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hB_law : ∀ t < T, ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      (2 * G * (f x₀ - fStar) / c_γ + 8 * G * c_γ * L * σ ^ 2 / cfg.eps ^ 2) *
          (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) +
        (45 * G * L ^ 2 * c_ρ ^ 2 / cfg.eps) * (1 / ((b : ℝ) * (T : ℝ))) +
        (2 * G ^ 3 * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) / (1 - cfg.beta1)) * (1 / (T : ℝ)) +
        (8 * G * c_γ * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2) *
          (1 / (Real.sqrt ((b : ℝ) * (T : ℝ)) * (T : ℝ))) +
        (2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * c_γ * L * G ^ 3 * (d : ℝ) *
          ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹)) *
          (Real.sqrt (b : ℝ) / ((T : ℝ) * Real.sqrt (T : ℝ))) +
        (6 * c_γ ^ 2 * L ^ 2 * cfg.beta1 ^ 2 * (d : ℝ) * G ^ 3 /
          ((1 - cfg.beta1) ^ 2 * cfg.eps ^ 3)) * ((b : ℝ) / (T : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hc_γ_pos : 0 < c_γ := pos_of_mul_pos_left (hlr ▸ hcfg.lr_pos)
    (Real.sqrt_pos.mpr (div_pos hbpos hTpos)).le
  exact minibatch_rate_bound_of_bounds ℱ hcfg hb hT hεG hStep hc_γ_pos hlr.ge hlr.le
    hrho.le hFSmooth hfSmooth hgradFMeas hUnbiased hVar hG hfStar hB_meas hB_indep hB_iid
    hB_law

private lemma rate_terms_le_inv_sqrt {b T : ℕ} (hb : 0 < b) (hb3 : b ^ 3 ≤ T) :
    1 / ((b : ℝ) * (T : ℝ)) ≤ 1 / Real.sqrt ((b : ℝ) * (T : ℝ)) ∧
    1 / (T : ℝ) ≤ 1 / Real.sqrt ((b : ℝ) * (T : ℝ)) ∧
    1 / (Real.sqrt ((b : ℝ) * (T : ℝ)) * (T : ℝ)) ≤ 1 / Real.sqrt ((b : ℝ) * (T : ℝ)) ∧
    Real.sqrt (b : ℝ) / ((T : ℝ) * Real.sqrt (T : ℝ)) ≤ 1 / Real.sqrt ((b : ℝ) * (T : ℝ)) ∧
    (b : ℝ) / (T : ℝ) ≤ 1 / Real.sqrt ((b : ℝ) * (T : ℝ)) := by
  have hb_le_b3 : b ≤ b ^ 3 := by
    calc b = b * 1 * 1 := by ring
      _ ≤ b * b * b := by gcongr <;> exact hb
      _ = b ^ 3 := by ring
  have hb_le_T : b ≤ T := hb_le_b3.trans hb3
  have hT1 : 1 ≤ T := Nat.succ_le_of_lt (lt_of_lt_of_le hb hb_le_T)
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hT1R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hbT1 : (1 : ℝ) ≤ (b : ℝ) * (T : ℝ) := by nlinarith
  have hb_le_TR : (b : ℝ) ≤ (T : ℝ) := by exact_mod_cast hb_le_T
  have hb3_le_TR : (b : ℝ) ^ 3 ≤ (T : ℝ) := by exact_mod_cast hb3
  have hrt_bT : 0 < Real.sqrt ((b : ℝ) * (T : ℝ)) := Real.sqrt_pos.mpr (mul_pos hbpos hTpos)
  have hrt_T : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  refine ⟨one_div_le_one_div_of_le hrt_bT ((Real.sqrt_le_iff).mpr
      ⟨mul_nonneg hbpos.le hTpos.le, by nlinarith [hbT1]⟩),
    one_div_le_one_div_of_le hrt_bT ((Real.sqrt_le_iff).mpr
      ⟨hTpos.le, by nlinarith [hb_le_TR, hTpos]⟩),
    one_div_le_one_div_of_le hrt_bT (le_mul_of_one_le_right hrt_bT.le hT1R), ?_, ?_⟩
  · rw [div_le_div_iff₀ (mul_pos hTpos hrt_T) hrt_bT, one_mul, Real.sqrt_mul hbpos.le,
      ← mul_assoc, Real.mul_self_sqrt hbpos.le]
    exact mul_le_mul_of_nonneg_right hb_le_TR hrt_T.le
  · rw [div_le_div_iff₀ hTpos hrt_bT, one_mul]
    have hsq : ((b : ℝ) * Real.sqrt ((b : ℝ) * (T : ℝ))) ^ 2 ≤ (T : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hbpos.le hTpos.le)]
      calc (b : ℝ) ^ 2 * ((b : ℝ) * (T : ℝ)) = (b : ℝ) ^ 3 * (T : ℝ) := by ring
        _ ≤ (T : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_right hb3_le_TR hTpos.le
        _ = (T : ℝ) ^ 2 := by ring
    nlinarith [mul_nonneg hbpos.le hrt_bT.le]

private lemma step_condition_of_large {L c_γ_hi eps lr : ℝ} {b T : ℕ}
    (hT : 0 < T) (hL : 0 ≤ L) (hc_γ : 0 ≤ c_γ_hi) (heps : 0 < eps)
    (hlr_hi : lr ≤ c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ)))
    (hLarge : (16 * L * c_γ_hi) ^ 2 * (b : ℝ) ≤ eps ^ 2 * (T : ℝ)) :
    16 * L * lr ≤ eps := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdiv : (16 * L * c_γ_hi) ^ 2 * ((b : ℝ) / (T : ℝ)) ≤ eps ^ 2 := by
    have h := div_le_div_of_nonneg_right hLarge hTpos.le
    calc (16 * L * c_γ_hi) ^ 2 * ((b : ℝ) / (T : ℝ))
        = (16 * L * c_γ_hi) ^ 2 * (b : ℝ) / (T : ℝ) := by ring
      _ ≤ eps ^ 2 * (T : ℝ) / (T : ℝ) := h
      _ = eps ^ 2 := mul_div_cancel_right₀ _ hTpos.ne'
  have hsqrt : (16 * L * c_γ_hi) * Real.sqrt ((b : ℝ) / (T : ℝ)) ≤ eps := by
    have h := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq heps.le] at h
    exact h
  calc 16 * L * lr
      ≤ 16 * L * (c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ))) :=
        mul_le_mul_of_nonneg_left hlr_hi (by positivity)
    _ = (16 * L * c_γ_hi) * Real.sqrt ((b : ℝ) / (T : ℝ)) := by ring
    _ ≤ eps := hsqrt

private lemma minibatch_collapse_of_large {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {c_γ_lo c_γ_hi c_ρ L G σ fStar : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G) (hb3 : b ^ 3 ≤ T)
    (hc_γ_lo : 0 < c_γ_lo) (hc_γ_hi : 0 ≤ c_γ_hi)
    (hlr_lo : c_γ_lo * Real.sqrt ((b : ℝ) / (T : ℝ)) ≤ cfg.lr)
    (hlr_hi : cfg.lr ≤ c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ)))
    (hrho_hi : cfg.rho ≤ c_ρ * Real.sqrt (1 / ((b : ℝ) * (T : ℝ))))
    (hLarge : (16 * L * c_γ_hi) ^ 2 * (b : ℝ) ≤ cfg.eps ^ 2 * (T : ℝ))
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hfStar : ∀ x, fStar ≤ f x)
    (hB_meas : ∀ s < T, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hB_indep : ∀ t < T, Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hB_iid : ∀ t < T, iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hB_law : ∀ t < T, ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      ((2 * G * (f x₀ - fStar) / c_γ_lo + 8 * G * c_γ_hi * L * σ ^ 2 / cfg.eps ^ 2) +
          45 * G * L ^ 2 * c_ρ ^ 2 / cfg.eps +
          2 * G ^ 3 * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) / (1 - cfg.beta1) +
          8 * G * c_γ_hi * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2 +
          2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * c_γ_hi * L * G ^ 3 * (d : ℝ) *
            ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) +
          6 * c_γ_hi ^ 2 * L ^ 2 * cfg.beta1 ^ 2 * (d : ℝ) * G ^ 3 /
            ((1 - cfg.beta1) ^ 2 * cfg.eps ^ 3)) /
        Real.sqrt ((b : ℝ) * (T : ℝ)) := by
  have hT : 0 < T := lt_of_lt_of_le (pow_pos hb 3) hb3
  have hStep : 16 * L * cfg.lr ≤ cfg.eps :=
    step_condition_of_large hT hfSmooth.nonneg hc_γ_hi hcfg.eps_pos hlr_hi hLarge
  have hrate := minibatch_rate_bound_of_bounds (x₀ := x₀) ℱ hcfg hb hT hεG hStep hc_γ_lo
    hlr_lo hlr_hi hrho_hi hFSmooth hfSmooth hgradFMeas hUnbiased hVar hG hfStar hB_meas
    hB_indep hB_iid hB_law
  obtain ⟨h1, h2, h3, h4, h5⟩ := rate_terms_le_inv_sqrt hb hb3
  have hGpos : 0 < G := hcfg.eps_pos.trans_le hεG
  have hL : 0 ≤ L := hfSmooth.nonneg
  have heps1 : 0 ≤ cfg.eps⁻¹ - G⁻¹ := sub_nonneg.mpr (inv_anti₀ hcfg.eps_pos hεG)
  have heps2 : 0 ≤ (cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ (sq_pos_of_pos hcfg.eps_pos)
      (pow_le_pow_left₀ hcfg.eps_pos.le hεG 2))
  have hc2 : 0 ≤ 45 * G * L ^ 2 * c_ρ ^ 2 / cfg.eps :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hGpos.le) (sq_nonneg _))
      (sq_nonneg _)) hcfg.eps_pos.le
  have hc3 : 0 ≤ 2 * G ^ 3 * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) / (1 - cfg.beta1) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hGpos.le 3))
      (Nat.cast_nonneg d)) heps1) hcfg.one_sub_beta1_pos.le
  have hc4 : 0 ≤ 8 * G * c_γ_hi * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2 := by positivity
  have hc5 : 0 ≤ 2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * c_γ_hi * L * G ^ 3 * (d : ℝ) *
      ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (by positivity)) hc_γ_hi) hL) (pow_nonneg hGpos.le 3)) (Nat.cast_nonneg d)) heps2
  have hc6 : 0 ≤ 6 * c_γ_hi ^ 2 * L ^ 2 * cfg.beta1 ^ 2 * (d : ℝ) * G ^ 3 /
      ((1 - cfg.beta1) ^ 2 * cfg.eps ^ 3) :=
    div_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (pow_nonneg hcfg.eps_pos.le 3))
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P
      ≤ _ := hrate
    _ ≤ (2 * G * (f x₀ - fStar) / c_γ_lo + 8 * G * c_γ_hi * L * σ ^ 2 / cfg.eps ^ 2) *
            (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) +
          (45 * G * L ^ 2 * c_ρ ^ 2 / cfg.eps) * (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) +
          (2 * G ^ 3 * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) / (1 - cfg.beta1)) *
            (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) +
          (8 * G * c_γ_hi * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2) *
            (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) +
          (2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * c_γ_hi * L * G ^ 3 * (d : ℝ) *
            ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹)) * (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) +
          (6 * c_γ_hi ^ 2 * L ^ 2 * cfg.beta1 ^ 2 * (d : ℝ) * G ^ 3 /
            ((1 - cfg.beta1) ^ 2 * cfg.eps ^ 3)) * (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) := by
        gcongr
    _ = _ := by ring

/-- Explicit finite-`T` mini-batch linear speedup bound: when `b ^ 3 ≤ T` and
`(16 * L * c_γ) ^ 2 * b ≤ cfg.eps ^ 2 * T`, all six rate terms of `adaSAM_minibatch_rate_bound`
collapse to `C / √(b * T)` for an explicit trajectory-independent constant `C`. -/
theorem adaSAM_minibatch_linear_speedup_finite {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {c_γ c_ρ L G σ fStar : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G) (hb3 : b ^ 3 ≤ T)
    (hLarge : (16 * L * c_γ) ^ 2 * (b : ℝ) ≤ cfg.eps ^ 2 * (T : ℝ))
    (hlr : cfg.lr = c_γ * Real.sqrt ((b : ℝ) / (T : ℝ)))
    (hrho : cfg.rho = c_ρ * Real.sqrt (1 / ((b : ℝ) * (T : ℝ))))
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hfStar : ∀ x, fStar ≤ f x)
    (hB_meas : ∀ s < T, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hB_indep : ∀ t < T, Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hB_iid : ∀ t < T, iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hB_law : ∀ t < T, ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      ((2 * G * (f x₀ - fStar) / c_γ + 8 * G * c_γ * L * σ ^ 2 / cfg.eps ^ 2) +
          45 * G * L ^ 2 * c_ρ ^ 2 / cfg.eps +
          2 * G ^ 3 * (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) / (1 - cfg.beta1) +
          8 * G * c_γ * c_ρ ^ 2 * L ^ 2 / cfg.eps ^ 2 +
          2 * (4 + (cfg.beta1 / (1 - cfg.beta1)) ^ 2) * c_γ * L * G ^ 3 * (d : ℝ) *
            ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) +
          6 * c_γ ^ 2 * L ^ 2 * cfg.beta1 ^ 2 * (d : ℝ) * G ^ 3 /
            ((1 - cfg.beta1) ^ 2 * cfg.eps ^ 3)) /
        Real.sqrt ((b : ℝ) * (T : ℝ)) := by
  have hT : 0 < T := lt_of_lt_of_le (pow_pos hb 3) hb3
  have hc_γ_pos : 0 < c_γ := pos_of_mul_pos_left (hlr ▸ hcfg.lr_pos)
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hT))).le
  exact minibatch_collapse_of_large ℱ hcfg hb hεG hb3 hc_γ_pos hc_γ_pos.le hlr.ge hlr.le
    hrho.le hLarge hFSmooth hfSmooth hgradFMeas hUnbiased hVar hG hfStar hB_meas hB_indep
    hB_iid hB_law

/-- Asymptotic mini-batch linear speedup: for fixed mini-batch size `b > 0`, fixed
`β₁, β₂, ε`, and horizon-dependent choices `γ_T = Θ(√(b / T))`, `0 ≤ ρ_T = O(√(1 / (b * T)))`,
the expected squared gradient residual satisfies `O(1 / √(b * T))` as `T → ∞`. -/
theorem adaSAM_minibatch_linear_speedup {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : ℕ → AdaSAMParams}
    {beta1 beta2 eps c_γ_lo c_γ_hi c_ρ L G σ fStar : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < b)
    (hbeta1_nonneg : 0 ≤ beta1) (hbeta1_lt : beta1 < 1)
    (hbeta2_nonneg : 0 ≤ beta2) (hbeta2_le : beta2 ≤ 1)
    (heps_pos : 0 < eps) (hεG : eps ≤ G) (hc_γ_lo : 0 < c_γ_lo)
    (hbeta1_eq : ∀ᶠ (T : ℕ) in Filter.atTop, (cfg T).beta1 = beta1)
    (hbeta2_eq : ∀ᶠ (T : ℕ) in Filter.atTop, (cfg T).beta2 = beta2)
    (heps_eq : ∀ᶠ (T : ℕ) in Filter.atTop, (cfg T).eps = eps)
    (hlr : ∀ᶠ (T : ℕ) in Filter.atTop,
      c_γ_lo * Real.sqrt ((b : ℝ) / (T : ℝ)) ≤ (cfg T).lr ∧
        (cfg T).lr ≤ c_γ_hi * Real.sqrt ((b : ℝ) / (T : ℝ)))
    (hrho : ∀ᶠ (T : ℕ) in Filter.atTop,
      0 ≤ (cfg T).rho ∧ (cfg T).rho ≤ c_ρ * Real.sqrt (1 / ((b : ℝ) * (T : ℝ))))
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hfStar : ∀ x, fStar ≤ f x)
    (hB_meas : ∀ s, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hB_indep : ∀ t, Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hB_iid : ∀ t, iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hB_law : ∀ t, ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj (cfg T) gradF B x₀ t ω).params‖ ^ 2 ∂P) =O[Filter.atTop]
      fun T : ℕ ↦ 1 / Real.sqrt ((b : ℝ) * (T : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hc_pos : ∃ Tw : ℕ, 1 ≤ Tw ∧
      (c_γ_lo * Real.sqrt ((b : ℝ) / (Tw : ℝ)) ≤ (cfg Tw).lr ∧
        (cfg Tw).lr ≤ c_γ_hi * Real.sqrt ((b : ℝ) / (Tw : ℝ))) :=
    ((Filter.eventually_ge_atTop 1).and hlr).exists
  obtain ⟨Tw, hTw1, ⟨hlrw_lo, hlrw_hi⟩⟩ := hc_pos
  have hc_γ_hi_pos : 0 < c_γ_hi := by
    have hrt : 0 < Real.sqrt ((b : ℝ) / (Tw : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hbpos (Nat.cast_pos.mpr hTw1))
    exact pos_of_mul_pos_left ((mul_pos hc_γ_lo hrt).trans_le (hlrw_lo.trans hlrw_hi)) hrt.le
  let C : ℝ :=
    (2 * G * (f x₀ - fStar) / c_γ_lo + 8 * G * c_γ_hi * L * σ ^ 2 / eps ^ 2) +
      45 * G * L ^ 2 * c_ρ ^ 2 / eps +
      2 * G ^ 3 * (d : ℝ) * (eps⁻¹ - G⁻¹) / (1 - beta1) +
      8 * G * c_γ_hi * c_ρ ^ 2 * L ^ 2 / eps ^ 2 +
      2 * (4 + (beta1 / (1 - beta1)) ^ 2) * c_γ_hi * L * G ^ 3 * (d : ℝ) *
        ((eps ^ 2)⁻¹ - (G ^ 2)⁻¹) +
      6 * c_γ_hi ^ 2 * L ^ 2 * beta1 ^ 2 * (d : ℝ) * G ^ 3 / ((1 - beta1) ^ 2 * eps ^ 3)
  let T₁ : ℕ := Nat.ceil (((16 * L * c_γ_hi) ^ 2 * (b : ℝ)) / eps ^ 2)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hbeta1_eq, hbeta2_eq, heps_eq, hlr, hrho,
    Filter.eventually_ge_atTop (max (b ^ 3) T₁)] with T hb1T hb2T hepsT hlrT hrhoT hTge
  have hb3 : b ^ 3 ≤ T := (le_max_left _ _).trans hTge
  have hT : 0 < T := lt_of_lt_of_le (pow_pos hb 3) hb3
  have hrt_div : 0 < Real.sqrt ((b : ℝ) / (T : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hbpos (Nat.cast_pos.mpr hT))
  have hcfgT : (cfg T).IsAdmissible := by
    refine ⟨(mul_pos hc_γ_lo hrt_div).trans_le hlrT.1, hrhoT.1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hb1T] using hbeta1_nonneg
    · simpa [hb1T] using hbeta1_lt
    · simpa [hb2T] using hbeta2_nonneg
    · simpa [hb2T] using hbeta2_le
    · simpa [hepsT] using heps_pos
  have hεGT : (cfg T).eps ≤ G := by simpa [hepsT] using hεG
  have hLarge : (16 * L * c_γ_hi) ^ 2 * (b : ℝ) ≤ (cfg T).eps ^ 2 * (T : ℝ) := by
    have hleT : ((16 * L * c_γ_hi) ^ 2 * (b : ℝ)) / eps ^ 2 ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hTge)
    rw [hepsT]
    exact ((div_le_iff₀ (sq_pos_of_pos heps_pos)).mp hleT).trans_eq (mul_comm _ _)
  have hcol := minibatch_collapse_of_large (x₀ := x₀) ℱ hcfgT hb hεGT hb3 hc_γ_lo
    hc_γ_hi_pos.le hlrT.1 hlrT.2 hrhoT.2 hLarge hFSmooth hfSmooth hgradFMeas hUnbiased hVar
    hG hfStar (fun s _ ↦ hB_meas s) (fun t _ ↦ hB_indep t) (fun t _ ↦ hB_iid t)
    (fun t _ ↦ hB_law t)
  rw [hb1T, hepsT] at hcol
  have hbound : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad (adaSAMTraj (cfg T) gradF B x₀ t ω).params‖ ^ 2 ∂P ≤
      C * (1 / Real.sqrt ((b : ℝ) * (T : ℝ))) :=
    hcol.trans_eq (by dsimp only [C]; ring)
  have hlhs_nn : 0 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖grad (adaSAMTraj (cfg T) gradF B x₀ t ω).params‖ ^ 2 ∂P :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  exact hbound

end LinearSpeedup

end Papers.arxiv_2303_00565

end
