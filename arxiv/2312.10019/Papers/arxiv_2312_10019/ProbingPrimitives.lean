module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwanghee Choi, Jee-weon Jung, Shinji
   Watanabe, "Understanding Probe Behaviors through Variational Bounds of Mutual Information",
   arXiv:2312.10019 (v1), https://arxiv.org/abs/2312.10019v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10019.Background

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Shared Probing Primitives and Cross-Entropy Variational Mutual Information

This module formalizes the probing critic constructions and cross-entropy / Barber–Agakov
mutual-information bounds shared across Section 3 of the paper:

* **Probe critics**: `oneHot`, `linearProbeCritic`, `finetuneProbeCritic`, and their
  evaluation/measurability lemmas (`linearProbeCritic_eq_eval`, `finetuneProbeCritic_eq_eval`,
  `measurable_linearProbeCritic_uncurry`, `measurable_finetuneProbeCritic_uncurry`).
* **Softmax cross-entropy and InfoNCE**: `softmaxProb`, `softmaxProb_pos`,
  `sum_softmaxProb_eq_one`, `infonceLoss_classifier_eq_log_add_avg_log_softmax`,
  `linearProbeCritic_infonceLoss_eq`.
* **Barber–Agakov and conditional entropy identities**: `crossEntropyMI`,
  `mutualInfoRV_le_shannonEntropyRV_of_fintype_left`, `barberAgakov_le_mutualInfoRV`,
  `crossEntropyMI_le_toReal_mutualInfoRV`, `avg_neg_log_condProb_eq_condEntropy`,
  `crossEntropyMI_condDistrib_eq_toReal_mutualInfoRV`.

## Source correspondence

* `sections/2_theory.tex` (line 71) and
  `sections/3_method.tex`:
  * `\label{eq:probe_linear_design}`: `oneHot`, `linearProbeCritic`, `linearProbeCritic_eq_eval`.
  * `\label{eq:probe_finetune_design}`: `finetuneProbeCritic`, `finetuneProbeCritic_eq_eval`.
  * Softmax classifier InfoNCE identity: `softmaxProb`,
    `infonceLoss_classifier_eq_log_add_avg_log_softmax`, `linearProbeCritic_infonceLoss_eq`.
  * `\label{eq:log_loss_is_mi}`, `\label{eq:cond_entr}`: `crossEntropyMI`,
    `barberAgakov_le_mutualInfoRV`, `crossEntropyMI_le_toReal_mutualInfoRV`,
    `avg_neg_log_condProb_eq_condEntropy`, `crossEntropyMI_condDistrib_eq_toReal_mutualInfoRV`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter NeuralNetwork
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2312_10019

section ProbingPrimitivesAndCrossEntropy

variable {Ω α β : Type*} [MeasurableSpace Ω]

private lemma measurable_prod_countable_left {β α γ : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace α] [MeasurableSpace γ]
    {f : β → α → γ} (hf : ∀ y : β, Measurable fun a ↦ f y a) :
    Measurable fun z : β × α ↦ f z.1 z.2 := by
  intro s hs
  have heq : (fun z : β × α ↦ f z.1 z.2) ⁻¹' s =
      ⋃ y : β, ({y} : Set β) ×ˢ ((fun a ↦ f y a) ⁻¹' s) := by ext ⟨y, a⟩; simp
  rw [heq]; exact MeasurableSet.iUnion fun y ↦ (measurableSet_singleton y).prod ((hf y) hs)

/-- One-hot label vector $e_y \in \mathbb{R}^C$ for class $y : \mathrm{Fin}\, C$. -/
def oneHot {C : ℕ} (y : Fin C) : Fin C → ℝ := Pi.single y 1

/-- Definitional unfolding of `oneHot`. -/
lemma oneHot_def {C : ℕ} (y : Fin C) : oneHot y = Pi.single y 1 := rfl

/-- Coordinatewise evaluation of `oneHot`. -/
@[simp, grind =] lemma oneHot_apply {C : ℕ} (y c : Fin C) :
    oneHot y c = if c = y then 1 else 0 := by
  rw [oneHot_def, Pi.single_apply]

/-- Inner product with a one-hot vector extracts the corresponding coordinate. -/
theorem dot_oneHot_left {C : ℕ} (y : Fin C) (v : Fin C → ℝ) :
    ∑ c : Fin C, oneHot y c * v c = v y := by simp

/-- Linear-probe critic $T_\theta(y, h) = \mathrm{onehot}(y) \cdot \mathrm{FC}(h)$ for an affine
classifier layer `fc : AffineLayer d C`. -/
def linearProbeCritic {d C : ℕ} (fc : AffineLayer d C) (y : Fin C) (h : Fin d → ℝ) : ℝ :=
  ∑ c : Fin C, oneHot y c * fc.eval h c

/-- Definitional unfolding of `linearProbeCritic`. -/
lemma linearProbeCritic_def {d C : ℕ} (fc : AffineLayer d C) (y : Fin C) (h : Fin d → ℝ) :
    linearProbeCritic fc y h = ∑ c : Fin C, oneHot y c * fc.eval h c := rfl

/-- Evaluation of `linearProbeCritic` equals the $y$-th logit of `fc.eval h`. -/
@[simp, grind =] theorem linearProbeCritic_eq_eval {d C : ℕ} (fc : AffineLayer d C)
    (y : Fin C) (h : Fin d → ℝ) : linearProbeCritic fc y h = fc.eval h y :=
  dot_oneHot_left y (fc.eval h)

/-- For each class `y`, `linearProbeCritic fc y` is continuous on hidden representations. -/
theorem continuous_linearProbeCritic {d C : ℕ} (fc : AffineLayer d C) (y : Fin C) :
    Continuous (linearProbeCritic fc y) := by
  have heq : linearProbeCritic fc y = fun h ↦ fc.eval h y := funext (linearProbeCritic_eq_eval fc y)
  rw [heq]; exact (continuous_apply y).comp fc.continuous_eval

/-- Uncurried measurability of `linearProbeCritic fc`. -/
theorem measurable_linearProbeCritic_uncurry {d C : ℕ} (fc : AffineLayer d C) :
    Measurable (Function.uncurry (linearProbeCritic fc)) :=
  measurable_prod_countable_left fun y ↦ (continuous_linearProbeCritic fc y).measurable

private theorem measurable_annChainRealize {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : Measurable a) : Measurable (c.realize a) := by
  induction c with
  | single L => exact L.continuous_eval.measurable
  | cons head tail ih =>
    exact ih.comp ((measurable_pi_iff.2 fun j ↦
      ha.comp (continuous_apply j).measurable).comp head.continuous_eval.measurable)

/-- Fine-tuning critic
$T_\theta(y, h_i) = \mathrm{onehot}(y) \cdot \mathrm{FC}(f^{i+1 \ldots L}(h_i))$ composing the
tail sub-network `(annTail Φ i hi).realize a` with a linear head `fc`. -/
def finetuneProbeCritic (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (i : ℕ) (hi : i < Φ.length)
    {C : ℕ} (fc : AffineLayer Φ.outDim C) (y : Fin C) (h : Fin (Φ.dimAt i) → ℝ) : ℝ :=
  linearProbeCritic fc y ((annTail Φ i hi).realize a h)

/-- Definitional unfolding of `finetuneProbeCritic`. -/
lemma finetuneProbeCritic_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (i : ℕ) (hi : i < Φ.length)
    {C : ℕ} (fc : AffineLayer Φ.outDim C) (y : Fin C) (h : Fin (Φ.dimAt i) → ℝ) :
    finetuneProbeCritic Φ a i hi fc y h =
      linearProbeCritic fc y ((annTail Φ i hi).realize a h) := rfl

/-- Evaluation of `finetuneProbeCritic` equals the $y$-th logit of `fc` applied to the tail
sub-network output. -/
@[simp, grind =] theorem finetuneProbeCritic_eq_eval (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (i : ℕ) (hi : i < Φ.length) {C : ℕ} (fc : AffineLayer Φ.outDim C) (y : Fin C)
    (h : Fin (Φ.dimAt i) → ℝ) :
    finetuneProbeCritic Φ a i hi fc y h = fc.eval ((annTail Φ i hi).realize a h) y :=
  linearProbeCritic_eq_eval fc y ((annTail Φ i hi).realize a h)

/-- Uncurried measurability of `finetuneProbeCritic` for any measurable activation `a`. -/
theorem measurable_finetuneProbeCritic_uncurry (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Measurable a) (i : ℕ) (hi : i < Φ.length) {C : ℕ}
    (fc : AffineLayer Φ.outDim C) :
    Measurable (Function.uncurry (finetuneProbeCritic Φ a i hi fc)) :=
  measurable_prod_countable_left fun y ↦ (continuous_linearProbeCritic fc y).measurable.comp
    (measurable_annChainRealize (annTail Φ i hi).chain ha)

/-- Softmax conditional probability $\hat{P}_\theta(y \mid x)$ induced by logits `g`. -/
noncomputable def softmaxProb {β : Type*} [Fintype β] (g : α → β → ℝ) (x : α) (y : β) : ℝ :=
  (Finset.univ : Finset β).softmax (fun y' ↦ g x y') y

/-- Definitional unfolding of `softmaxProb`. -/
lemma softmaxProb_def {β : Type*} [Fintype β] (g : α → β → ℝ) (x : α) (y : β) :
    softmaxProb g x y = (Finset.univ : Finset β).softmax (fun y' ↦ g x y') y := rfl

/-- Every softmax class probability is strictly positive. -/
theorem softmaxProb_pos {β : Type*} [Fintype β] [Nonempty β] (g : α → β → ℝ)
    (x : α) (y : β) : 0 < softmaxProb g x y :=
  Finset.softmax_pos Finset.univ_nonempty _ y

/-- Softmax class probabilities sum to `1`. -/
theorem sum_softmaxProb_eq_one {β : Type*} [Fintype β] [Nonempty β] (g : α → β → ℝ)
    (x : α) : ∑ y : β, softmaxProb g x y = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- On a class-balanced batch `e : ι ≃ β`, InfoNCE equals $\log |\iota|$ minus the empirical
cross-entropy loss of `softmaxProb g`. -/
theorem infonceLoss_classifier_eq_log_add_avg_log_softmax {ι : Type*} [Fintype ι] [Nonempty ι]
    [Fintype β] (e : ι ≃ β) (g : α → β → ℝ) (x : ι → α) :
    infonceLoss g x e = Real.log (Fintype.card ι : ℝ) +
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (softmaxProb g (x i) (e i)) := by
  rw [infonceLoss_eq_log_add_avg_log_softmax]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  simp only [Finset.softmax_apply, softmaxProb_def]
  rw [e.sum_comp (fun y ↦ Real.exp (g (x i) y))]

/-- On a $C$-class-balanced batch `e : ι ≃ Fin C`, InfoNCE with `linearProbeCritic fc` equals
$\log C$ plus the average log-softmax probability of the affine classifier `fc`. -/
theorem linearProbeCritic_infonceLoss_eq {ι : Type*} [Fintype ι] [Nonempty ι] {d C : ℕ}
    (e : ι ≃ Fin C) (fc : AffineLayer d C) (h : ι → (Fin d → ℝ)) :
    infonceLoss (fun z y ↦ linearProbeCritic fc y z) h e = Real.log (Fintype.card ι : ℝ) +
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, Real.log (softmaxProb (fun z c ↦ fc.eval z c) (h i) (e i)) := by
  have hcrit : (fun (z : Fin d → ℝ) (y : Fin C) ↦ linearProbeCritic fc y z) =
      fun z y ↦ fc.eval z y := funext₂ fun z y ↦ linearProbeCritic_eq_eval fc y z
  rw [hcrit]
  exact infonceLoss_classifier_eq_log_add_avg_log_softmax e (fun z c ↦ fc.eval z c) h

/-- Cross-entropy variational mutual information estimate
$H_P(Y) + \mathbb{E}_P[\log q(H, Y)]$. -/
noncomputable def crossEntropyMI [Fintype β] [MeasurableSpace β]
    (Y : Ω → β) (H : Ω → α) (P : Measure Ω) (q : α → β → ℝ) : ℝ :=
  shannonEntropyRVReal Y P + ∫ ω, Real.log (q (H ω) (Y ω)) ∂P

/-- Definitional unfolding of `crossEntropyMI`. -/
lemma crossEntropyMI_def [Fintype β] [MeasurableSpace β]
    (Y : Ω → β) (H : Ω → α) (P : Measure Ω) (q : α → β → ℝ) :
    crossEntropyMI Y H P q = shannonEntropyRVReal Y P + ∫ ω, Real.log (q (H ω) (Y ω)) ∂P := rfl

private lemma sum_map_real_singleton_eq_one [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure β) [IsProbabilityMeasure μ] :
    ∑ y : β, μ.real {y} = 1 := by
  have hm : (∑ y : β, μ {y}) = μ Set.univ := by rw [← Finset.coe_univ, ← sum_measure_singleton]
  have hreal := congrArg ENNReal.toReal hm
  rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), measure_univ, ENNReal.toReal_one] at hreal

/-- On any measurable target space `α` and finite discrete label space `β`,
$I_P(Y; H) \le H_P(Y) < \infty$. -/
theorem mutualInfoRV_le_shannonEntropyRV_of_fintype_left [MeasurableSpace α] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → α} (hY : AEMeasurable Y P) (hH : AEMeasurable H P) :
    mutualInfoRV Y H P ≤ shannonEntropyRV Y P := by
  let _ : Fintype β := Fintype.ofFinite β
  classical
  rw [mutualInfoRV_eq_iSup_mineObjectiveRV_boundedMeasurable hY hH, shannonEntropyRV_def,
    shannonEntropy_eq_ofReal_shannonEntropyReal, ← shannonEntropyRVReal_def]
  refine iSup₂_le fun T hTm ↦ iSup_le fun ⟨C₀, hC₀⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  let C : ℝ := max C₀ 0
  have hC : ∀ z, |T z| ≤ C := fun z ↦ (hC₀ z).trans (le_max_left _ _)
  let p : β → ℝ := fun y ↦ (P.map Y).real {y}
  have hp_sum : ∑ y : β, p y = 1 := sum_map_real_singleton_eq_one (P.map Y)
  have hp_nn : ∀ y : β, 0 ≤ p y := fun _ ↦ measureReal_nonneg
  let Z : α → ℝ := fun a ↦ ∑ y : β, p y * Real.exp (T (y, a))
  have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun y _ ↦
    measurable_const.mul ((hTm.comp (measurable_const.prodMk measurable_id)).exp)
  have hZ_lo : ∀ a, Real.exp (-C) ≤ Z a := fun a ↦ by
    have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_of_abs_le (hC (y, a)))) (hp_nn y)
    simpa [Z, ← Finset.sum_mul, hp_sum] using hs
  have hZ_hi : ∀ a, Z a ≤ Real.exp C := fun a ↦ by
    have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_of_abs_le (hC (y, a)))) (hp_nn y)
    simpa [Z, ← Finset.sum_mul, hp_sum] using hs
  let M : ℝ := ∫ z, Real.exp (T z) ∂((P.map Y).prod (P.map H))
  have hexp_int : Integrable (fun z ↦ Real.exp (T z)) ((P.map Y).prod (P.map H)) :=
    .of_bound hTm.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (le_of_abs_le (hC z)))
  have hM_eq : M = ∫ a, Z a ∂(P.map H) := by
    rw [show M = ∫ z, Real.exp (T z) ∂((P.map Y).prod (P.map H)) from rfl,
      integral_prod_symm _ hexp_int]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    change ∫ x : β, Real.exp (T (x, a)) ∂P.map Y = Z a
    rw [integral_fintype (Integrable.of_finite)]
    simp [Z, p, smul_eq_mul, Measure.real]
  have hZ_int : Integrable Z (P.map H) := .of_bound hZ_meas.aestronglyMeasurable (Real.exp C)
    (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs, abs_of_pos ((Real.exp_pos _).trans_le (hZ_lo a))]; exact hZ_hi a)
  have hM_pos : 0 < M := by
    have hle : Real.exp (-C) ≤ M := by
      rw [hM_eq]; simpa [probReal_univ] using integral_mono (integrable_const _) hZ_int hZ_lo
    exact (Real.exp_pos _).trans_le hle
  have hlogZ_int : Integrable (fun a ↦ Real.log (Z a)) (P.map H) :=
    .of_bound (Real.measurable_log.comp hZ_meas).aestronglyMeasurable C (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hZ_lo a),
        by simpa [Real.log_exp] using
          Real.log_le_log ((Real.exp_pos _).trans_le (hZ_lo a)) (hZ_hi a)⟩)
  have hjensen : ∫ a, Real.log (Z a) ∂(P.map H) ≤ Real.log M := by
    have hterm : ∀ a, Real.log (Z a) - Real.log M ≤ Z a / M - 1 := fun a ↦ by
      rw [← Real.log_div ((Real.exp_pos _).trans_le (hZ_lo a)).ne' hM_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos ((Real.exp_pos _).trans_le (hZ_lo a)) hM_pos)
    have hi := integral_mono (hlogZ_int.sub (integrable_const _))
      ((hZ_int.div_const M).sub (integrable_const _)) hterm
    change ∫ a, (Real.log (Z a) - Real.log M) ∂(P.map H) ≤
      ∫ a, (Z a / M - 1) ∂(P.map H) at hi
    rw [integral_sub hlogZ_int (integrable_const _),
      integral_sub (hZ_int.div_const M) (integrable_const _), integral_const, integral_const,
      integral_div, ← hM_eq, div_self hM_pos.ne', probReal_univ, smul_eq_mul, smul_eq_mul,
      one_mul, one_mul, sub_self] at hi
    linarith
  have hT_intP : Integrable (fun ω ↦ T (Y ω, H ω)) P :=
    .of_bound (hTm.comp_aemeasurable (hY.prodMk hH)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC _)
  have hlogZ_P : Integrable (fun ω ↦ Real.log (Z (H ω))) P :=
    (integrable_map_measure (Real.measurable_log.comp hZ_meas).aestronglyMeasurable hH).1 hlogZ_int
  have hlogp_Y : Integrable (fun y : β ↦ -Real.log (p y)) (P.map Y) := Integrable.of_finite
  have hlogp_P : Integrable (fun ω ↦ -Real.log (p (Y ω))) P :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hY).1 hlogp_Y
  have hae_p : ∀ᵐ ω ∂P, 0 < p (Y ω) := by
    have h0 : P {ω | ¬ 0 < p (Y ω)} = 0 := by
      have hset : {ω | ¬ 0 < p (Y ω)} = Y ⁻¹' {y | p y = 0} := by
        ext ω; simp [lt_iff_le_and_ne, hp_nn (Y ω), eq_comm]
      rw [hset, ← Measure.map_apply_of_aemeasurable hY (.of_discrete),
        ← Set.coe_toFinset {y : β | p y = 0}, ← sum_measure_singleton]
      exact Finset.sum_eq_zero fun y hy ↦ by
        have hy0 : (P.map Y).real {y} = 0 := by simpa using hy
        exact ((ENNReal.toReal_eq_zero_iff _).1 hy0).resolve_right (measure_ne_top _ _)
    exact ae_iff.2 h0
  have hpt : (fun ω ↦ T (Y ω, H ω)) ≤ᵐ[P] fun ω ↦ Real.log (Z (H ω)) + (-Real.log (p (Y ω))) := by
    filter_upwards [hae_p] with ω hω
    have hZ_pos : 0 < Z (H ω) := (Real.exp_pos _).trans_le (hZ_lo (H ω))
    have hle : p (Y ω) * Real.exp (T (Y ω, H ω)) ≤ Z (H ω) :=
      Finset.single_le_sum (f := fun y ↦ p y * Real.exp (T (y, H ω)))
        (fun y _ ↦ mul_nonneg (hp_nn y) (Real.exp_pos _).le) (Finset.mem_univ (Y ω))
    have hdiv : Real.exp (T (Y ω, H ω)) ≤ Z (H ω) / p (Y ω) := (le_div_iff₀' hω).2 hle
    have hlog := Real.log_le_log (Real.exp_pos _) hdiv
    rw [Real.log_exp, Real.log_div hZ_pos.ne' hω.ne'] at hlog
    linarith
  have hE_logp : ∫ ω, (-Real.log (p (Y ω))) ∂P = shannonEntropyRVReal Y P := by
    have hmp := (integral_map (f := fun y : β ↦ -Real.log (p y))
      hY Measurable.of_discrete.aestronglyMeasurable).symm
    change ∫ ω, (fun y : β ↦ -Real.log (p y)) (Y ω) ∂P = shannonEntropyRVReal Y P
    rw [hmp, integral_fintype hlogp_Y]
    simp [shannonEntropyRVReal_def, shannonEntropyReal_def, p, Real.negMulLog, smul_eq_mul]
  have hE_logZ : ∫ ω, Real.log (Z (H ω)) ∂P = ∫ a, Real.log (Z a) ∂(P.map H) :=
    (integral_map hH (Real.measurable_log.comp hZ_meas).aestronglyMeasurable).symm
  have hE_T : ∫ z, T z ∂(P.map fun ω ↦ (Y ω, H ω)) = ∫ ω, T (Y ω, H ω) ∂P :=
    integral_map (hY.prodMk hH) hTm.aestronglyMeasurable
  rw [mineObjectiveRV_eq hY hH, hE_T]
  have hi_le := integral_mono_ae hT_intP (hlogZ_P.add hlogp_P) hpt
  change ∫ ω, T (Y ω, H ω) ∂P ≤
    ∫ ω, (Real.log (Z (H ω)) + (-Real.log (p (Y ω)))) ∂P at hi_le
  rw [integral_add hlogZ_P hlogp_P, hE_logZ, hE_logp] at hi_le
  change ∫ ω, T (Y ω, H ω) ∂P - Real.log M ≤ _
  linarith

/-- **Barber–Agakov lower bound** for cross-entropy variational mutual information: for any
conditional distribution `q : α → β → ℝ` with positive entries summing to at most `1`,
$\mathrm{ofReal}(\mathrm{crossEntropyMI}(Y, H, P, q)) \le I_P(Y; H)$. -/
theorem barberAgakov_le_mutualInfoRV [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β}
    {H : Ω → α} (hY : AEMeasurable Y P) (hH : AEMeasurable H P) {q : α → β → ℝ}
    (hq_meas : ∀ b : β, Measurable fun a ↦ q a b) (hq_pos : ∀ a b, 0 < q a b)
    (hq_sum : ∀ a, ∑ b : β, q a b ≤ 1) (hint : Integrable (fun ω ↦ Real.log (q (H ω) (Y ω))) P) :
    ENNReal.ofReal (crossEntropyMI Y H P q) ≤ mutualInfoRV Y H P := by
  classical
  let p : β → ℝ := fun y ↦ (P.map Y).real {y}
  let T : β × α → ℝ := fun z ↦
    if (P.map Y) {z.1} = 0 then 0 else Real.log (q z.2 z.1) - Real.log (p z.1)
  have hT_meas : Measurable T := measurable_prod_countable_left
      (f := fun y a ↦ if (P.map Y) {y} = 0 then 0 else Real.log (q a y) - Real.log (p y))
      fun y ↦ by
    by_cases hy0 : (P.map Y) {y} = 0
    · simp only [hy0, ↓reduceIte, measurable_const]
    · simp only [hy0, ↓reduceIte]; exact (Real.measurable_log.comp (hq_meas y)).sub measurable_const
  have hlogp_Y : Integrable (fun y : β ↦ -Real.log (p y)) (P.map Y) := Integrable.of_finite
  have hlogp_P : Integrable (fun ω ↦ -Real.log (p (Y ω))) P :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hY).1 hlogp_Y
  have hae_nz : ∀ᵐ ω ∂P, (P.map Y) {Y ω} ≠ 0 := by
    rw [ae_iff, show {ω | ¬ (P.map Y) {Y ω} ≠ 0} = Y ⁻¹' {y | (P.map Y) {y} = 0} by ext; simp,
      ← Measure.map_apply_of_aemeasurable hY (.of_discrete),
      ← Set.coe_toFinset {y : β | (P.map Y) {y} = 0}, ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun y hy ↦ by simpa using hy
  have hT_ae : (fun ω ↦ T (Y ω, H ω)) =ᵐ[P]
      fun ω ↦ Real.log (q (H ω) (Y ω)) - Real.log (p (Y ω)) := by
    filter_upwards [hae_nz] with ω hω; simp [T, hω]
  have hT_intP : Integrable (fun ω ↦ T (Y ω, H ω)) P :=
    (hint.add hlogp_P).congr (by filter_upwards [hT_ae] with ω hω; simp [hω, sub_eq_add_neg])
  have hT_int : Integrable T (P.map fun ω ↦ (Y ω, H ω)) :=
    (integrable_map_measure hT_meas.aestronglyMeasurable (hY.prodMk hH)).2 hT_intP
  let B : ℝ := 1 + ∑ y : β, (p y)⁻¹
  have heT_int : Integrable (fun z ↦ Real.exp (T z)) ((P.map Y).prod (P.map H)) := by
    refine .of_bound hT_meas.exp.aestronglyMeasurable B (ae_of_all _ fun ⟨y, a⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    by_cases hy0 : (P.map Y) {y} = 0
    · simp only [T, hy0, ↓reduceIte, Real.exp_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.2 measureReal_nonneg)
    · have hp_pos : 0 < p y := ENNReal.toReal_pos hy0 (measure_ne_top _ _)
      have hq_le1 : q a y ≤ 1 := (Finset.single_le_sum (f := fun b ↦ q a b)
        (fun b _ ↦ (hq_pos a b).le) (Finset.mem_univ y)).trans (hq_sum a)
      simp only [T, hy0, ↓reduceIte]
      rw [Real.exp_sub, Real.exp_log (hq_pos a y), Real.exp_log hp_pos, div_eq_mul_inv]
      have hle_inv : q a y * (p y)⁻¹ ≤ (p y)⁻¹ :=
        mul_le_of_le_one_left (inv_nonneg.2 hp_pos.le) hq_le1
      have hsum_le : (p y)⁻¹ ≤ ∑ y' : β, (p y')⁻¹ := Finset.single_le_sum
        (f := fun y' ↦ (p y')⁻¹) (fun _ _ ↦ inv_nonneg.2 measureReal_nonneg) (Finset.mem_univ y)
      linarith
  have hE_T : ∫ z, T z ∂(P.map fun ω ↦ (Y ω, H ω)) = crossEntropyMI Y H P q := by
    rw [integral_map (hY.prodMk hH) hT_meas.aestronglyMeasurable, integral_congr_ae hT_ae]
    have heq : (fun ω ↦ Real.log (q (H ω) (Y ω)) - Real.log (p (Y ω))) =
        fun ω ↦ Real.log (q (H ω) (Y ω)) + (-Real.log (p (Y ω))) := by ext; ring
    rw [heq, integral_add hint hlogp_P]
    have hmp := (integral_map (f := fun y : β ↦ -Real.log (p y))
      hY Measurable.of_discrete.aestronglyMeasurable).symm
    change ∫ ω, Real.log (q (H ω) (Y ω)) ∂P + ∫ ω, (fun y : β ↦ -Real.log (p y)) (Y ω) ∂P = _
    rw [hmp, integral_fintype hlogp_Y]
    simp only [crossEntropyMI_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
      smul_eq_mul, Real.negMulLog, p]
    rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hE_exp_le : ∫ z, Real.exp (T z) ∂((P.map Y).prod (P.map H)) ≤ 1 := by
    rw [integral_prod_symm _ heT_int]
    have hinner : ∀ a : α, ∫ y : β, Real.exp (T (y, a)) ∂(P.map Y) ≤ 1 := fun a ↦ by
      rw [integral_fintype Integrable.of_finite]
      have hterm : ∀ y : β, (P.map Y).real {y} • Real.exp (T (y, a)) ≤ q a y := fun y ↦ by
        rw [smul_eq_mul]
        by_cases hy0 : (P.map Y) {y} = 0
        · simp [Measure.real, hy0, (hq_pos a y).le]
        · have hp_pos : 0 < p y := ENNReal.toReal_pos hy0 (measure_ne_top _ _)
          simp only [T, hy0, ↓reduceIte]
          rw [Real.exp_sub, Real.exp_log (hq_pos a y), Real.exp_log hp_pos,
            show (P.map Y).real {y} = p y from rfl, mul_div_cancel₀ _ hp_pos.ne']
      exact (Finset.sum_le_sum fun y _ ↦ hterm y).trans (hq_sum a)
    simpa [probReal_univ] using integral_mono
      (heT_int.integral_prod_right) (integrable_const (1 : ℝ)) hinner
  have hlog_le : Real.log (∫ z, Real.exp (T z) ∂((P.map Y).prod (P.map H))) ≤ 0 :=
    Real.log_nonpos (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hE_exp_le
  have hce_le : crossEntropyMI Y H P q ≤ mineObjectiveRV Y H P T := by
    rw [mineObjectiveRV_eq hY hH, hE_T]; linarith
  exact (ENNReal.ofReal_le_ofReal hce_le).trans
    (ofReal_mineObjectiveRV_le_mutualInfoRV hY hH hT_int heT_int)

/-- Real-valued **Barber–Agakov lower bound** for finite discrete labels `β`. -/
theorem crossEntropyMI_le_toReal_mutualInfoRV [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β}
    {H : Ω → α} (hY : AEMeasurable Y P) (hH : AEMeasurable H P) {q : α → β → ℝ}
    (hq_meas : ∀ b : β, Measurable fun a ↦ q a b) (hq_pos : ∀ a b, 0 < q a b)
    (hq_sum : ∀ a, ∑ b : β, q a b ≤ 1) (hint : Integrable (fun ω ↦ Real.log (q (H ω) (Y ω))) P) :
    crossEntropyMI Y H P q ≤ (mutualInfoRV Y H P).toReal := by
  have hfin : mutualInfoRV Y H P ≠ ∞ := ne_top_of_le_ne_top
    (by rw [shannonEntropyRV_def, shannonEntropy_eq_ofReal_shannonEntropyReal]
        exact ENNReal.ofReal_ne_top)
    (mutualInfoRV_le_shannonEntropyRV_of_fintype_left hY hH)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1
    (barberAgakov_le_mutualInfoRV hY hH hq_meas hq_pos hq_sum hint)

/-- Exact conditional-entropy identity for the true conditional probability kernel `condDistrib`:
$\mathbb{E}_P[-\log P(Y \mid H)] = H_P(Y \mid H)$. -/
theorem avg_neg_log_condProb_eq_condEntropy [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Nonempty β] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {H : Ω → α}
    (hY : AEMeasurable Y P) (hH : AEMeasurable H P) :
    ∫ ω, -Real.log ((condDistrib Y H P (H ω)).real {Y ω}) ∂P = condEntropyRVReal Y H P := by
  let ρ : Measure (β × α) := P.map fun ω ↦ (Y ω, H ω)
  have hρ_fin : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  let φ : β × α → ℝ := fun z ↦ -Real.log ((condDistrib Y H P z.2).real {z.1})
  have hmap : ∫ ω, φ (Y ω, H ω) ∂P = ∫ z, φ z ∂ρ :=
    (integral_map (hY.prodMk hH) Measurable.of_discrete.aestronglyMeasurable).symm
  change ∫ ω, φ (Y ω, H ω) ∂P = condEntropyRVReal Y H P
  rw [hmap, integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.sum_comm,
    condEntropyRVReal_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [φ]; rw [smul_eq_mul]
  by_cases hya : ρ.real {(y, a)} = 0
  · have hya' : (P.map fun ω ↦ (Y ω, H ω)).real {(y, a)} = 0 := hya
    rw [hya']; simp
  · have hcp := compProd_map_condDistrib hH hY
    have hsing : (P.map fun ω ↦ (H ω, Y ω)) {(a, y)} =
        (P.map H) {a} * condDistrib Y H P a {y} := by
      rw [← hcp, show ({(a, y)} : Set (α × β)) = {a} ×ˢ {y} by ext ⟨u, v⟩; simp,
        Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton y),
        lintegral_singleton, mul_comm]
    have hρ_ay : ρ {(y, a)} = (P.map fun ω ↦ (H ω, Y ω)) {(a, y)} := by
      rw [Measure.map_apply_of_aemeasurable (hY.prodMk hH) (measurableSet_singleton _),
        Measure.map_apply_of_aemeasurable (hH.prodMk hY) (measurableSet_singleton _)]
      congr 1; ext ω; simp [and_comm]
    have hreal_eq : ρ.real {(y, a)} = ρ.snd.real {a} * (condDistrib Y H P a).real {y} := by
      have hsnd : ρ.snd = P.map H := Measure.snd_map_prodMk₀ hY hH
      have hr := congrArg ENNReal.toReal (hρ_ay.trans hsing)
      simpa [Measure.real, hsnd] using hr
    have hsnd_ne : ρ.snd.real {a} ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hreal_eq; exact hya hreal_eq
    have hcd_eq : (condDistrib Y H P a).real {y} = ρ.real {(y, a)} / ρ.snd.real {a} := by
      rw [hreal_eq, mul_div_cancel_left₀ _ hsnd_ne]
    rw [hcd_eq, ← Real.log_inv, inv_div]

private lemma measurable_prod_countable_right {α β γ : Type*} [MeasurableSpace α] [Countable β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : ∀ y : β, Measurable fun a ↦ f (a, y)) :
    Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ y : β, ((fun a ↦ f (a, y)) ⁻¹' s) ×ˢ ({y} : Set β) := by
    ext ⟨a, y⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun y ↦ ((hf y) hs).prod (measurableSet_singleton y)

private lemma klFun_div_mul_eq {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    klFun (q / p) * p = q * Real.log q - q * Real.log p + p - q ∧
      0 ≤ q * Real.log q - q * Real.log p + p - q := by
  have hkl : 0 ≤ klFun (q / p) * p :=
    mul_nonneg (klFun_nonneg (div_nonneg hq hp.le)) hp.le
  have heq : klFun (q / p) * p = q * Real.log q - q * Real.log p + p - q := by
    rw [klFun_apply]
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [Real.log_div hq0 hp.ne']; field_simp [hp.ne']
  exact ⟨heq, heq ▸ hkl⟩

private lemma condDistrib_map_eq_withDensity [MeasurableSpace α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Nonempty β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → α} (hY : AEMeasurable Y P) (hH : AEMeasurable H P) :
    let d : α × β → ℝ≥0∞ := fun z ↦
      if (P.map Y) {z.2} = 0 then 0 else condDistrib Y H P z.1 {z.2} * ((P.map Y) {z.2})⁻¹
    (∀ y : β, ∫⁻ a, condDistrib Y H P a {y} ∂(P.map H) = (P.map Y) {y}) ∧
      (∀ᵐ a ∂(P.map H), ∀ y : β, (P.map Y) {y} = 0 → condDistrib Y H P a {y} = 0) ∧
      Measurable d ∧
      P.map (fun ω ↦ (H ω, Y ω)) = ((P.map H).prod (P.map Y)).withDensity d := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  intro d
  have hcp : (P.map H) ⊗ₘ condDistrib Y H P = P.map fun ω ↦ (H ω, Y ω) :=
    compProd_map_condDistrib hH hY
  have hd_meas : Measurable d := measurable_prod_countable_right fun y ↦ by
    by_cases hy0 : (P.map Y) {y} = 0
    · simp only [d, hy0, ↓reduceIte]; exact measurable_const
    · simp only [d, hy0, ↓reduceIte]
      exact (Kernel.measurable_coe (condDistrib Y H P) (measurableSet_singleton y)).mul_const _
  have hmarg : ∀ y : β, ∫⁻ a, condDistrib Y H P a {y} ∂(P.map H) = (P.map Y) {y} := fun y ↦ by
    have h1 := Measure.compProd_apply_prod (μ := P.map H) (κ := condDistrib Y H P)
      MeasurableSet.univ (measurableSet_singleton y)
    rw [setLIntegral_univ, hcp, Measure.map_apply_of_aemeasurable (hH.prodMk hY)
      (MeasurableSet.univ.prod (measurableSet_singleton y))] at h1
    rw [← h1, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton y)]
    congr 1; ext ω; simp
  have hae_each :
      ∀ y : β, ∀ᵐ a ∂(P.map H), (P.map Y) {y} = 0 → condDistrib Y H P a {y} = 0 := fun y ↦ by
    by_cases hy0 : (P.map Y) {y} = 0
    · have hl0 : ∫⁻ a, condDistrib Y H P a {y} ∂(P.map H) = 0 := (hmarg y).trans hy0
      exact ((lintegral_eq_zero_iff
        (Kernel.measurable_coe (condDistrib Y H P) (measurableSet_singleton y))).1
        hl0).mono fun a ha _ ↦ ha
    · exact ae_of_all _ fun _ h ↦ (hy0 h).elim
  have hae_all : ∀ᵐ a ∂(P.map H), ∀ y : β, (P.map Y) {y} = 0 → condDistrib Y H P a {y} = 0 :=
    ae_all_iff.2 hae_each
  refine ⟨hmarg, hae_all, hd_meas, Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
  rw [← hcp, Measure.compProd_apply_prod hs ht, withDensity_apply _ (hs.prod ht),
    ← Measure.prod_restrict s t, lintegral_prod _ hd_meas.aemeasurable]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [hae_all] with a ha _
  rw [lintegral_fintype]
  have hrestrict : ∀ y : β, ((P.map Y).restrict t) {y} = if y ∈ t then (P.map Y) {y} else 0 :=
    fun y ↦ by rw [Measure.restrict_apply (measurableSet_singleton y)]; split_ifs <;> simp [*]
  have hterm : ∀ y : β, d (a, y) * ((P.map Y).restrict t) {y} =
      if y ∈ t then condDistrib Y H P a {y} else 0 := fun y ↦ by
    rw [hrestrict y]
    by_cases hyt : y ∈ t
    · simp only [hyt, ↓reduceIte]
      by_cases hy0 : (P.map Y) {y} = 0
      · simp [d, hy0, ha y hy0]
      · simp only [d, hy0, ↓reduceIte, mul_assoc, ENNReal.inv_mul_cancel hy0 (measure_ne_top _ _),
          mul_one]
    · simp [hyt]
  simp_rw [hterm, ← Finset.sum_filter]
  have ht_eq : t = (Finset.univ.filter (· ∈ t) : Finset β) := by ext y; simp
  conv_lhs => rw [ht_eq, ← sum_measure_singleton]

/-- Exact mutual-information identity for the true conditional probability kernel `condDistrib`
on an arbitrary measurable feature space `α`:
$H_P(Y) + \mathbb{E}_P[\log P(Y \mid H)] = I_P(Y; H)$. -/
theorem crossEntropyMI_condDistrib_eq_toReal_mutualInfoRV [MeasurableSpace α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {H : Ω → α}
    (hY : AEMeasurable Y P) (hH : AEMeasurable H P) :
    crossEntropyMI Y H P (fun a y ↦ (condDistrib Y H P a).real {y}) =
      (mutualInfoRV Y H P).toReal := by
  classical
  obtain ⟨hmarg, hae_all, hd_meas, hwd⟩ := condDistrib_map_eq_withDensity hY hH
  set κ := condDistrib Y H P
  set ρ : Measure (α × β) := P.map fun ω ↦ (H ω, Y ω)
  set ν : Measure (α × β) := (P.map H).prod (P.map Y)
  set d : α × β → ℝ≥0∞ := fun z ↦
    if (P.map Y) {z.2} = 0 then 0 else κ z.1 {z.2} * ((P.map Y) {z.2})⁻¹
  let q : α → β → ℝ := fun a y ↦ (κ a).real {y}
  let p : β → ℝ := fun y ↦ (P.map Y).real {y}
  have hcp : (P.map H) ⊗ₘ κ = ρ := compProd_map_condDistrib hH hY
  have hq_meas : ∀ y : β, Measurable fun a ↦ q a y := fun y ↦
    (Kernel.measurable_coe κ (measurableSet_singleton y)).ennreal_toReal
  have hq_le1 : ∀ a y, q a y ≤ 1 := fun a y ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hp_sum : ∑ y : β, p y = 1 := sum_map_real_singleton_eq_one (P.map Y)
  have hq_sum : ∀ a : α, ∑ y : β, q a y = 1 := fun a ↦ sum_map_real_singleton_eq_one (κ a)
  let g₁ : α → ℝ := fun a ↦ ∑ y : β, q a y * Real.log (q a y)
  let g₂ : α → ℝ := fun a ↦ ∑ y : β, q a y * (-Real.log (p y))
  have hg₁_int : Integrable g₁ (P.map H) := by
    refine integrable_finsetSum Finset.univ fun y _ ↦
      .of_bound ((hq_meas y).mul (Real.measurable_log.comp (hq_meas y))).aestronglyMeasurable 1
        (ae_of_all _ fun a ↦ ?_)
    have hnn : 0 ≤ q a y := measureReal_nonneg
    have hneg : q a y * Real.log (q a y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn (Real.log_nonpos hnn (hq_le1 a y))
    have hbd : -(q a y * Real.log (q a y)) ≤ 1 := by
      have := Real.negMulLog_le_one_sub_self hnn
      rw [Real.negMulLog] at this; linarith
    rw [Real.norm_eq_abs, abs_of_nonpos hneg]; exact hbd
  have hg₂_int : Integrable g₂ (P.map H) :=
    integrable_finsetSum Finset.univ fun y _ ↦
      .of_bound ((hq_meas y).mul measurable_const).aestronglyMeasurable |-Real.log (p y)|
        (ae_of_all _ fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_of_le_one_left (abs_nonneg _) (hq_le1 a y))
  have hnn_term : ∀ a, (∀ y : β, (P.map Y) {y} = 0 → κ a {y} = 0) →
      ∀ y : β, 0 ≤ q a y * Real.log (q a y) - q a y * Real.log (p y) + p y - q a y :=
    fun a ha y ↦ by
      by_cases hy0 : (P.map Y) {y} = 0
      · have hq0 : q a y = 0 := by simp [q, Measure.real, ha y hy0]
        have hp0 : p y = 0 := by simp [p, Measure.real, hy0]
        simp [hq0, hp0]
      · exact (klFun_div_mul_eq measureReal_nonneg (ENNReal.toReal_pos hy0 (measure_ne_top _ _))).2
  have hsum_id : ∀ a : α,
      ∑ y : β, (q a y * Real.log (q a y) - q a y * Real.log (p y) + p y - q a y) = g₁ a + g₂ a :=
    fun a ↦ by
      have h0 : (∑ y : β, p y) - ∑ y : β, q a y = 0 := by rw [hp_sum, hq_sum a, sub_self]
      dsimp only [g₁, g₂]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_neg,
        Finset.sum_neg_distrib] at h0 ⊢
      linarith
  have hinner_ae :
      (fun a : α ↦ ∫⁻ y : β, ENNReal.ofReal (klFun (d (a, y)).toReal) ∂(P.map Y)) =ᵐ[P.map H]
        fun a : α ↦ ENNReal.ofReal (g₁ a + g₂ a) := by
    filter_upwards [hae_all] with a ha
    rw [lintegral_fintype]
    have hterm : ∀ y : β, ENNReal.ofReal (klFun (d (a, y)).toReal) * (P.map Y) {y} =
        ENNReal.ofReal (q a y * Real.log (q a y) - q a y * Real.log (p y) + p y - q a y) :=
      fun y ↦ by
        by_cases hy0 : (P.map Y) {y} = 0
        · have hq0 : q a y = 0 := by simp [q, Measure.real, ha y hy0]
          have hp0 : p y = 0 := by simp [p, Measure.real, hy0]
          simp [hy0, hq0, hp0]
        · have hp_pos : 0 < p y := ENNReal.toReal_pos hy0 (measure_ne_top _ _)
          have hd_eq : (d (a, y)).toReal = q a y / p y := by
            simp only [d, hy0, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
          rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map Y) {y})]
          change ENNReal.ofReal (klFun (d (a, y)).toReal) * ENNReal.ofReal (p y) = _
          rw [hd_eq, ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg measureReal_nonneg hp_pos.le)),
            (klFun_div_mul_eq measureReal_nonneg hp_pos).1]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hnn_term a ha y), hsum_id a]
  have hg_nn : 0 ≤ᵐ[P.map H] fun a ↦ g₁ a + g₂ a := by
    filter_upwards [hae_all] with a ha
    change 0 ≤ g₁ a + g₂ a
    rw [← hsum_id a]
    exact Finset.sum_nonneg fun y _ ↦ hnn_term a ha y
  have hmi_eq : mutualInfoRV Y H P = ENNReal.ofReal (∫ a, (g₁ a + g₂ a) ∂(P.map H)) := by
    have hrn : ρ.rnDeriv ν =ᵐ[ν] d := by rw [hwd]; exact Measure.rnDeriv_withDensity ν hd_meas
    have hac : ρ ≪ ν := by rw [hwd]; exact withDensity_absolutelyContinuous ν d
    have hkl_meas : AEMeasurable (fun z : α × β ↦ ENNReal.ofReal (klFun (d z).toReal)) ν :=
      (measurable_klFun.comp hd_meas.ennreal_toReal).ennreal_ofReal.aemeasurable
    rw [mutualInfoRV_comm hY hH, mutualInfoRV_eq_klDiv hH hY, klDiv_eq_lintegral_klFun_of_ac hac,
      lintegral_congr_ae (by filter_upwards [hrn] with z hz; rw [hz]),
      lintegral_prod _ hkl_meas, lintegral_congr_ae hinner_ae]
    exact (ofReal_integral_eq_lintegral_ofReal (hg₁_int.add hg₂_int) hg_nn).symm
  have hint_g1 : ∫ a, g₁ a ∂(P.map H) = ∫ ω, Real.log (q (H ω) (Y ω)) ∂P := by
    have hlogq_meas : Measurable fun z : α × β ↦ Real.log (q z.1 z.2) :=
      measurable_prod_countable_right fun y ↦ Real.measurable_log.comp (hq_meas y)
    have hlogq_int : Integrable (fun z : α × β ↦ Real.log (q z.1 z.2)) ((P.map H) ⊗ₘ κ) := by
      refine ⟨hlogq_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, Measure.lintegral_compProd hlogq_meas.eNorm]
      have hbd_a : ∀ a : α, ∫⁻ y : β, ‖Real.log (q a y)‖ₑ ∂(κ a) ≤ (Fintype.card β : ℝ≥0∞) :=
        fun a ↦ by
          rw [lintegral_fintype]
          calc ∑ y : β, ‖Real.log (q a y)‖ₑ * (κ a) {y}
              ≤ ∑ _ : β, (1 : ℝ≥0∞) := Finset.sum_le_sum fun y _ ↦ by
                have hnn : 0 ≤ q a y := measureReal_nonneg
                rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal (measure_ne_top (κ a) {y}),
                  ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_one]
                refine ENNReal.ofReal_le_ofReal ?_
                change |Real.log (q a y)| * q a y ≤ 1
                rw [abs_of_nonpos (Real.log_nonpos hnn (hq_le1 a y))]
                have := Real.negMulLog_le_one_sub_self hnn
                rw [Real.negMulLog] at this; linarith
            _ = (Fintype.card β : ℝ≥0∞) := by simp
      exact (lintegral_mono hbd_a).trans_lt (by simp)
    rw [← integral_map (hH.prodMk hY) hlogq_meas.aestronglyMeasurable]
    change ∫ a, g₁ a ∂(P.map H) = ∫ z, Real.log (q z.1 z.2) ∂ρ
    rw [← hcp, Measure.integral_compProd hlogq_int]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    dsimp only
    rw [integral_fintype Integrable.of_finite]
    simp [g₁, q, smul_eq_mul]
  have hint_g2 : ∫ a, g₂ a ∂(P.map H) = shannonEntropyRVReal Y P := by
    have hq_int : ∀ y : β, Integrable (fun a ↦ q a y * (-Real.log (p y))) (P.map H) := fun y ↦
      .of_bound ((hq_meas y).mul measurable_const).aestronglyMeasurable |-Real.log (p y)|
        (ae_of_all _ fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_of_le_one_left (abs_nonneg _) (hq_le1 a y))
    have hq_exp : ∀ y : β, ∫ a, q a y ∂(P.map H) = p y := fun y ↦ by
      have hqi : Integrable (fun a ↦ q a y) (P.map H) :=
        .of_bound (hq_meas y).aestronglyMeasurable 1
          (ae_of_all _ fun a ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hq_le1 a y)
      have h1 := ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ fun _ ↦ measureReal_nonneg)
      have h2 : ∫⁻ a, ENNReal.ofReal (q a y) ∂(P.map H) = (P.map Y) {y} := by
        simpa [q, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hmarg y
      have h3 := congrArg ENNReal.toReal (h1.trans h2)
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)] at h3
    dsimp only [g₂]
    rw [integral_finsetSum Finset.univ (fun y _ ↦ hq_int y)]
    simp_rw [integral_mul_const, hq_exp, shannonEntropyRVReal_def, shannonEntropyReal_def,
      Real.negMulLog, p]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hmi_eq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn), integral_add hg₁_int hg₂_int,
    hint_g1, hint_g2, crossEntropyMI_def, add_comm]

end ProbingPrimitivesAndCrossEntropy

end Papers.arxiv_2312_10019
