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

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2312_10019.ProbingPrimitives

/-!
# Variational Probing, Fine-Tuning Equivalence, and Curved Layerwise Estimates

This module formalizes Sections 3.1–3.3, the probe-capacity hierarchy and
normalized mutual information (`sections/4_experiment.tex`), and the composition-order
discrepancy in `sections/2_theory.tex`,
Eq. `(4)`, using `NeuralNetwork.relu`:

* **Label information path**: `ann_label_information_path_step`,
  `ann_label_information_path_antitone`, `ann_label_information_path_det`.
* **Bounded-input probe integrability and optimal critic**: `continuous_ae_bounded_of_ae_norm_le`,
  `linearProbeCritic_mine_le_mutualInfoRV`, `finetuneProbeCritic_mine_le_mutualInfoRV`,
  `reluMLP_mine_le_mutualInfoRV`, `mineObjectiveRV_llr_eq_toReal_mutualInfoRV`.
* **Probe-family variational suprema and capacity hierarchy**: `mineVariationalSup`,
  `mineVariationalSup_def`, `mineVariationalSup_mono`, `mineVariationalSup_le_mutualInfoRV`,
  `mineVariationalSup_univ_eq_mutualInfoRV`, `linearProbeFamily`, `reluMLPFamily`,
  `finetuneProbeFamily`, `linearProbe_subset_reluMLP_of_le`,
  `mineVariationalSup_linearProbe_le_reluMLP`, `unconstrained_variational_eq_mutualInfoRV`.
* **Fine-tuning layerwise shrinkage and penultimate equivalence**:
  `finetuneProbeFamily_step_pullback`, `finetune_variational_sup_step`,
  `finetune_variational_sup_antitone`, `penultimate_finetune_subset_linear`,
  `linear_subset_penultimate_finetune_of_le`, `penultimate_finetune_variational_sup_eq_linear`.
* **Curved layerwise linear-probe witnesses and composition-order counterexample**:
  `curved_linear_probe_mi_witness`, `curved_linear_probe_strict_decay_witness`,
  `erratum_layerwise_nn_comp_counterexample`.
* **Normalized mutual information**: `normalizedMI`, `normalizedMI_def`,
  `normalizedMI_nonneg_of_nonneg`, `normalizedMI_le_one_of_le_mutualInfo`,
  `normalizedMI_det_eq_one`.

## Source correspondence

* `sections/2_theory.tex`: `erratum_layerwise_nn_comp_counterexample`.
* `sections/3_method.tex`:
  `ann_label_information_path_antitone`, `ann_label_information_path_det`,
  `linearProbeCritic_mine_le_mutualInfoRV`, `mineVariationalSup_le_mutualInfoRV`,
  `mineVariationalSup_univ_eq_mutualInfoRV`, `mineObjectiveRV_llr_eq_toReal_mutualInfoRV`.
* `sections/3_method.tex`:
  `finetuneProbeCritic_mine_le_mutualInfoRV`, `finetuneProbeFamily_step_pullback`,
  `finetune_variational_sup_step`, `finetune_variational_sup_antitone`,
  `penultimate_finetune_subset_linear`, `linear_subset_penultimate_finetune_of_le`,
  `penultimate_finetune_variational_sup_eq_linear`, `unconstrained_variational_eq_mutualInfoRV`.
* `sections/3_method.tex` and `sections/4_experiment.tex`: `linearProbe_subset_reluMLP_of_le`,
  `reluMLP_mine_le_mutualInfoRV`, `mineVariationalSup_linearProbe_le_reluMLP`,
  `curved_linear_probe_mi_witness`, `curved_linear_probe_strict_decay_witness`.
* `sections/4_experiment.tex`: `normalizedMI`,
  `normalizedMI_nonneg_of_nonneg`, `normalizedMI_le_one_of_le_mutualInfo`,
  `normalizedMI_det_eq_one`.

## Formalization Notes

* `sections/2_theory.tex`, line 36 (`\label{eq:layerwise_nn}`, Eq. `(4)` in `arXiv:2312.10019v1`):
  the compiled paper writes
  $f^{1 \ldots L} = f^1 \circ f^2 \circ \cdots \circ f^L = f^{1 \ldots i} \circ f^{i+1 \ldots L}$,
  reversing standard function composition order $(g \circ h)(x) = g(h(x))$;
  `erratum_layerwise_nn_comp_counterexample` constructs a genuine 2-layer ReLU `ANN` on which
  `f^1 ∘ f^2 ≠ Φ.realize relu` and the reversed composition violates the data processing
  inequality (`annHiddenAt_tail_comp` and `ann_information_path_antitone` give the repaired
  composition order).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter NeuralNetwork
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2312_10019

section LabelInformationPath

variable {Ω β : Type*} [MeasurableSpace Ω]

/-- **One-step label information path inequality**: for any measurable label `Y : Ω → β`,
neural network `Φ`, measurable activation `a`, and `i < Φ.length`,
$I_P(Y; f^{1 \ldots i + 1}(X)) \le I_P(Y; f^{1 \ldots i}(X))$. -/
theorem ann_label_information_path_step [MeasurableSpace β] (Φ : NeuralNetwork.ANN)
    {a : ℝ → ℝ} (ha : Measurable a) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} (hY : AEMeasurable Y P) {X : Ω → (Fin Φ.inDim → ℝ)} (hX : AEMeasurable X P)
    {i : ℕ} (hi : i < Φ.length) :
    mutualInfoRV Y (annHiddenAt Φ a (i + 1) ∘ X) P ≤
      mutualInfoRV Y (annHiddenAt Φ a i ∘ X) P := by
  rw [annHiddenAt_succ Φ a hi, Function.comp_assoc]
  exact mutualInfoRV_comp_le (f := id) (g := annStep Φ a i) hY
    ((measurable_annHiddenAt Φ ha i).comp_aemeasurable hX) measurable_id (measurable_annStep Φ ha i)

/-- **Label information path monotonicity**: for $i \le j \le L$,
$I_P(Y; f^{1 \ldots j}(X)) \le I_P(Y; f^{1 \ldots i}(X)) \le I_P(Y; X)$. -/
theorem ann_label_information_path_antitone [MeasurableSpace β] (Φ : NeuralNetwork.ANN)
    {a : ℝ → ℝ} (ha : Measurable a) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} (hY : AEMeasurable Y P) {X : Ω → (Fin Φ.inDim → ℝ)} (hX : AEMeasurable X P)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Φ.length) :
    mutualInfoRV Y (annHiddenAt Φ a j ∘ X) P ≤
        mutualInfoRV Y (annHiddenAt Φ a i ∘ X) P ∧
      mutualInfoRV Y (annHiddenAt Φ a i ∘ X) P ≤ mutualInfoRV Y X P := by
  have hstep : ∀ k l, k ≤ l → l ≤ Φ.length →
      mutualInfoRV Y (annHiddenAt Φ a l ∘ X) P ≤
        mutualInfoRV Y (annHiddenAt Φ a k ∘ X) P := fun k l hkl hl ↦ by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      exact (ann_label_information_path_step Φ ha hY hX (by omega)).trans (ih (by omega))
  refine ⟨hstep i j hij hj, ?_⟩
  have h0 := hstep 0 i (Nat.zero_le i) (hij.trans hj)
  have hcomp0 : annHiddenAt Φ a 0 ∘ X = X := by rcases Φ with ⟨m, n, c⟩; cases c <;> rfl
  rwa [hcomp0] at h0

/-- When the discrete label `Y` is determined by `X` (`Y =ᵐ[P] g ∘ X`), the initial mutual
information $I_P(Y; X)$ equals the label entropy $H_P(Y)$. -/
theorem ann_label_information_path_det [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {α : Type*} [MeasurableSpace α] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {g : α → β}
    (hX : AEMeasurable X P) (hg : Measurable g) (hY : Y =ᵐ[P] g ∘ X) :
    mutualInfoRV Y X P = shannonEntropyRV Y P := by
  let _ : Fintype β := Fintype.ofFinite β
  have hYa : AEMeasurable Y P := (hg.comp_aemeasurable hX).congr hY.symm
  rw [mutualInfoRV_comm hYa hX, mutualInfoRV_comp_eq_shannonEntropyRVReal hX hg hY,
    shannonEntropyRV_def, shannonEntropy_eq_ofReal_shannonEntropyReal, shannonEntropyRVReal_def]

end LabelInformationPath

section ErratumLayerwiseComposition

private def erratumL1 : AffineLayer 1 1 :=
  ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ -1⟩

private def erratumL2 : AffineLayer 1 1 :=
  ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 3⟩

private def erratumANN : NeuralNetwork.ANN :=
  ⟨1, 1, ANNChain.cons erratumL1 (ANNChain.single erratumL2)⟩

private lemma erratumANN_realize (x : Fin 1 → ℝ) :
    erratumANN.realize relu x (0 : Fin 1) = max (x 0 - 1) 0 + 3 := by
  simp only [erratumANN, ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_apply, multidimAct_apply, erratumL1, erratumL2, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_one, Fin.isValue, one_mul, relu_def, sub_eq_add_neg]

private lemma erratumANN_step0 (x : Fin 1 → ℝ) :
    annStep erratumANN relu 0 x (0 : Fin 1) = max (x 0 - 1) 0 := by
  rw [annStep_def, annChainStep_def]
  split_ifs with h
  · change multidimAct relu (erratumL1.eval x) (0 : Fin 1) = max (x 0 - 1) 0
    rw [multidimAct_apply, AffineLayer.eval_apply]
    simp [erratumL1, Matrix.mulVec, dotProduct, relu_def, sub_eq_add_neg]
  · exfalso; exact h (by decide)

private lemma erratumANN_step1 (x : Fin 1 → ℝ) :
    annStep erratumANN relu 1 x (0 : Fin 1) = x 0 + 3 := by
  rw [annStep_def, annChainStep_def]
  split_ifs with h
  · exfalso; exact (by decide : ¬ (1 + 1 < erratumANN.chain.length)) h
  · change erratumL2.eval x (0 : Fin 1) = x 0 + 3
    rw [AffineLayer.eval_apply]
    simp [erratumL2, Matrix.mulVec, dotProduct]

/-- Counterexample showing that under standard function composition $(g \circ h)(x) = g(h(x))$,
there exists a 2-layer ReLU `ANN` `Φ` and a probability space `(Fin 2, P, X)` such that:
1. the reversed layer composition $f^1 \circ f^2$ differs from `Φ.realize relu`; and
2. $I_P(X; (f^1 \circ f^2)(X)) = \log 2 > 0 = I_P(X; f^1(X))$, reversing the data-processing
   inequality direction claimed for $f^1 \circ \cdots \circ f^L$. -/
theorem erratum_layerwise_nn_comp_counterexample :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
      (h0 : Φ.dimAt 0 = 1) (h1 : Φ.dimAt 1 = 1) (h2 : Φ.dimAt 2 = 1)
      (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P) (X : Fin 2 → (Fin 1 → ℝ)),
      let f1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
        fun x ↦ castVec h1.symm (annStep Φ relu 0 (castVec h0 x))
      let f2 : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
        fun x ↦ castVec h2.symm (annStep Φ relu 1 (castVec h1 x))
      (f1 ∘ f2) ≠ (fun x ↦ castVec hout.symm (Φ.realize relu (castVec hin x))) ∧
        mutualInfoRV X (f1 ∘ X) P < mutualInfoRV X ((f1 ∘ f2) ∘ X) P := by
  let P : Measure (Fin 2) := (2 : ℝ≥0)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, ENNReal.smul_def, smul_eq_mul]
    norm_cast; norm_num⟩
  let X : Fin 2 → (Fin 1 → ℝ) := fun k _ ↦ if k = 0 then -1 else 1
  refine ⟨erratumANN, rfl, rfl, rfl, rfl, rfl, P, hP, X, ?_⟩
  intro f1 f2
  have hf1_eq : ∀ k : Fin 2, f1 (X k) = (0 : Fin 1 → ℝ) := fun k ↦ by
    ext i; fin_cases i
    change annStep erratumANN relu 0 (X k) (0 : Fin 1) = 0
    rw [erratumANN_step0]
    fin_cases k <;> simp [X]
  have hf1_const : f1 ∘ X = fun _ ↦ (0 : Fin 1 → ℝ) := funext hf1_eq
  have hf1_mi : mutualInfoRV X (f1 ∘ X) P = 0 := by
    rw [hf1_const, mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      measurable_const.aemeasurable]
    exact indepFun_const_right X (0 : Fin 1 → ℝ)
  have hf12_0 : ((f1 ∘ f2) (X 0)) 0 = 1 := by
    let y : Fin 1 → ℝ := annStep erratumANN relu 1 (X 0)
    have hy0 : y 0 = 2 := by
      change annStep erratumANN relu 1 (X 0) (0 : Fin 1) = 2
      rw [erratumANN_step1]; simp [X]; norm_num
    change annStep erratumANN relu 0 y (0 : Fin 1) = 1
    rw [erratumANN_step0, hy0]; norm_num
  have hf12_1 : ((f1 ∘ f2) (X 1)) 0 = 3 := by
    let y : Fin 1 → ℝ := annStep erratumANN relu 1 (X 1)
    have hy0 : y 0 = 4 := by
      change annStep erratumANN relu 1 (X 1) (0 : Fin 1) = 4
      rw [erratumANN_step1]; simp [X]; norm_num
    change annStep erratumANN relu 0 y (0 : Fin 1) = 3
    rw [erratumANN_step0, hy0]; norm_num
  have hf12_val : ((f1 ∘ f2) (X 0)) 0 ≠ erratumANN.realize relu (X 0) (0 : Fin 1) := by
    rw [hf12_0, erratumANN_realize]; simp [X]
  have hneq : (f1 ∘ f2) ≠ (fun x ↦ castVec rfl (erratumANN.realize relu (castVec rfl x))) :=
    fun heq ↦ hf12_val (congrFun (congrFun heq (X 0)) 0)
  have hP0 : (P.map id).real {0} = 2⁻¹ := by
    rw [Measure.map_id]; simp [P, Measure.real]
  have hP1 : (P.map id).real {1} = 2⁻¹ := by
    rw [Measure.map_id]; simp [P, Measure.real]
  let g_rec : (Fin 1 → ℝ) → Fin 2 := fun y ↦ if y 0 = 1 then 0 else 1
  have hg_rec : Measurable g_rec := Measurable.ite
    (((measurableSet_singleton (1 : ℝ)).preimage (continuous_apply (0 : Fin 1)).measurable :
      MeasurableSet {y : Fin 1 → ℝ | y 0 = 1}))
    measurable_const measurable_const
  have hid_eq : (id : Fin 2 → Fin 2) =ᵐ[P] g_rec ∘ ((f1 ∘ f2) ∘ X) :=
    ae_of_all _ fun k ↦ by
      fin_cases k
      · simp [g_rec, hf12_0]
      · simp [g_rec, hf12_1]
  have hX_ent : shannonEntropyRVReal (id : Fin 2 → Fin 2) P = Real.log 2 := by
    simp only [shannonEntropyRVReal_def, shannonEntropyReal_def, Fin.sum_univ_two, hP0, hP1,
      Real.negMulLog, Real.log_inv]
    ring
  have hX_mi : mutualInfoRV (id : Fin 2 → Fin 2) ((f1 ∘ f2) ∘ X) P =
      ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_comm measurable_id.aemeasurable Measurable.of_discrete.aemeasurable,
      mutualInfoRV_comp_eq_shannonEntropyRVReal Measurable.of_discrete.aemeasurable hg_rec hid_eq,
      hX_ent]
  have hcomp_mi : mutualInfoRV X ((f1 ∘ f2) ∘ X) P = ENNReal.ofReal (Real.log 2) := by
    have heq : mutualInfoRV X ((f1 ∘ f2) ∘ X) P =
        mutualInfoRV (id : Fin 2 → Fin 2) ((f1 ∘ f2) ∘ X) P := by
      have hsub := mutualInfoRV_comp_le (P := P) (X := id) (Y := (f1 ∘ f2) ∘ X)
        measurable_id.aemeasurable Measurable.of_discrete.aemeasurable
        (f := X) (g := id) Measurable.of_discrete measurable_id
      let invX : (Fin 1 → ℝ) → Fin 2 := fun a ↦ if a 0 = -1 then 0 else 1
      have hinv_meas : Measurable invX := Measurable.ite
        (((measurableSet_singleton (-1 : ℝ)).preimage
          (continuous_apply (0 : Fin 1)).measurable :
          MeasurableSet {a : Fin 1 → ℝ | a 0 = -1}))
        measurable_const measurable_const
      have hinv_f : invX ∘ X = id := by
        ext k; fin_cases k
        · simp [invX, X]
        · simp [invX, X]; norm_num
      have hsup := mutualInfoRV_comp_le (P := P) (X := X) (Y := (f1 ∘ f2) ∘ X)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        (f := invX) (g := id) hinv_meas measurable_id
      rw [hinv_f] at hsup
      exact le_antisymm hsub hsup
    rw [heq, hX_mi]
  refine ⟨hneq, ?_⟩
  rw [hf1_mi, hcomp_mi, ENNReal.ofReal_pos]
  exact Real.log_pos (by norm_num)

end ErratumLayerwiseComposition

section VariationalProbingHierarchy

variable {Ω α β : Type*} [MeasurableSpace Ω]

/-- **Boundedness from bounded inputs**: for a continuous map `f : (Fin m → ℝ) → (Fin n → ℝ)`
and an `a.e.`-bounded input `X : Ω → (Fin m → ℝ)`, the outputs `f (X ω)` are `a.e.`-bounded. -/
theorem continuous_ae_bounded_of_ae_norm_le {m n : ℕ} {P : Measure Ω}
    {X : Ω → (Fin m → ℝ)} {R : ℝ} (hX : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R)
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : Continuous f) :
    ∃ M : ℝ, ∀ᵐ ω ∂P, ‖f (X ω)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin m → ℝ) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨M, ?_⟩
  filter_upwards [hX] with ω hω
  exact hM (X ω) (mem_closedBall_zero_iff.2 hω)

private lemma ae_prod_norm_le_of_ae_norm_le {β : Type*} [MeasurableSpace β] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {H : Ω → (Fin d → ℝ)}
    (hH : AEMeasurable H P) {R : ℝ} (hbd : ∀ᵐ ω ∂P, ‖H ω‖ ≤ R) :
    ∀ᵐ z ∂((P.map Y).prod (P.map H)), ‖z.2‖ ≤ R := by
  have hH_null : (P.map H) {h : Fin d → ℝ | ¬ ‖h‖ ≤ R} = 0 := by
    rw [show {h : Fin d → ℝ | ¬ ‖h‖ ≤ R} = {h : Fin d → ℝ | ‖h‖ ≤ R}ᶜ from rfl,
      Measure.map_apply_of_aemeasurable hH
        (measurableSet_le measurable_norm measurable_const).compl]
    exact ae_iff.1 hbd
  rw [ae_iff, show {z : β × (Fin d → ℝ) | ¬ ‖z.2‖ ≤ R} =
      Set.univ ×ˢ {h : Fin d → ℝ | ¬ ‖h‖ ≤ R} by ext z; simp,
    Measure.prod_prod, hH_null, mul_zero]

private lemma continuous_critic_mine_le_mutualInfoRV [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {d C : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → (Fin d → ℝ)} (hY : AEMeasurable Y P) (hH : AEMeasurable H P)
    {R : ℝ} (hbd : ∀ᵐ ω ∂P, ‖H ω‖ ≤ R) (e : β ≃ Fin C)
    {f : (Fin d → ℝ) → (Fin C → ℝ)} (hf : Continuous f) :
    ENNReal.ofReal (mineObjectiveRV Y H P (fun z ↦ f z.2 (e z.1))) ≤ mutualInfoRV Y H P := by
  let T : β × (Fin d → ℝ) → ℝ := fun z ↦ f z.2 (e z.1)
  have hT_meas : Measurable T := by
    intro s hs
    have heq : T ⁻¹' s =
        ⋃ y : β, ({y} : Set β) ×ˢ ((fun h : Fin d → ℝ ↦ f h (e y)) ⁻¹' s) := by
      ext ⟨y, h⟩; simp [T]
    rw [heq]
    exact MeasurableSet.iUnion fun y ↦ (measurableSet_singleton y).prod
      (((continuous_apply (e y)).comp hf).measurable hs)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin d → ℝ) R).exists_bound_of_continuousOn
    hf.continuousOn
  have hT_bd : ∀ y : β, ∀ h : Fin d → ℝ, ‖h‖ ≤ R → |T (y, h)| ≤ M := fun y h hh ↦ by
    dsimp only [T]
    calc |f h (e y)| = ‖f h (e y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f h‖ := norm_le_pi_norm (f h) (e y)
      _ ≤ M := hM h (mem_closedBall_zero_iff.2 hh)
  have hT_int : Integrable T (P.map fun ω ↦ (Y ω, H ω)) := by
    refine (integrable_map_measure hT_meas.aestronglyMeasurable (hY.prodMk hH)).2 ?_
    refine .of_bound (hT_meas.comp_aemeasurable (hY.prodMk hH)).aestronglyMeasurable M ?_
    filter_upwards [hbd] with ω hω
    simpa [Real.norm_eq_abs] using hT_bd (Y ω) (H ω) hω
  have heT_int : Integrable (fun z ↦ Real.exp (T z)) ((P.map Y).prod (P.map H)) := by
    refine .of_bound (Real.measurable_exp.comp hT_meas).aestronglyMeasurable (Real.exp M) ?_
    filter_upwards [ae_prod_norm_le_of_ae_norm_le hH hbd] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact le_of_abs_le (hT_bd z.1 z.2 hz)
  exact ofReal_mineObjectiveRV_le_mutualInfoRV hY hH hT_int heT_int

/-- On `a.e.`-bounded representations `H : Ω → (Fin d → ℝ)`, any linear probe
`linearProbeCritic fc` yields a valid MINE lower bound on $I_P(Y; H)$. -/
theorem linearProbeCritic_mine_le_mutualInfoRV [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {d C : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → (Fin d → ℝ)} (hY : AEMeasurable Y P) (hH : AEMeasurable H P)
    {R : ℝ} (hbd : ∀ᵐ ω ∂P, ‖H ω‖ ≤ R) (e : β ≃ Fin C) (fc : AffineLayer d C) :
    ENNReal.ofReal (mineObjectiveRV Y H P (fun z ↦ linearProbeCritic fc (e z.1) z.2)) ≤
      mutualInfoRV Y H P := by
  have heq : (fun z : β × (Fin d → ℝ) ↦ linearProbeCritic fc (e z.1) z.2) =
      fun z ↦ fc.eval z.2 (e z.1) :=
    funext fun z ↦ linearProbeCritic_eq_eval fc (e z.1) z.2
  rw [heq]
  exact continuous_critic_mine_le_mutualInfoRV hY hH hbd e fc.continuous_eval

/-- On `a.e.`-bounded inputs `X` and continuous activation `a`, any fine-tuning probe
`finetuneProbeCritic Φ a i hi fc` yields a valid MINE lower bound on $I_P(Y; f^{1 \ldots i}(X))$. -/
theorem finetuneProbeCritic_mine_le_mutualInfoRV [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (i : ℕ) (hi : i < Φ.length) {C : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → (Fin Φ.inDim → ℝ)} (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    {R : ℝ} (hbd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R) (e : β ≃ Fin C) (fc : AffineLayer Φ.outDim C) :
    ENNReal.ofReal (mineObjectiveRV Y (annHiddenAt Φ a i ∘ X) P
        (fun z ↦ finetuneProbeCritic Φ a i hi fc (e z.1) z.2)) ≤
      mutualInfoRV Y (annHiddenAt Φ a i ∘ X) P := by
  obtain ⟨R', hR'⟩ := continuous_ae_bounded_of_ae_norm_le hbd (continuous_annHiddenAt Φ ha i)
  have heq : (fun z : β × (Fin (Φ.dimAt i) → ℝ) ↦
        finetuneProbeCritic Φ a i hi fc (e z.1) z.2) =
      fun z ↦ fc.eval ((annTail Φ i hi).realize a z.2) (e z.1) :=
    funext fun z ↦ finetuneProbeCritic_eq_eval Φ a i hi fc (e z.1) z.2
  rw [heq]
  exact continuous_critic_mine_le_mutualInfoRV hY
    ((measurable_annHiddenAt Φ ha.measurable i).comp_aemeasurable hX) hR' e
    (fc.continuous_eval.comp ((annTail Φ i hi).continuous_realize ha))

/-- On `a.e.`-bounded representations `H : Ω → (Fin d → ℝ)`, any 1-hidden-layer ReLU MLP probe
yields a valid MINE lower bound on $I_P(Y; H)$. -/
theorem reluMLP_mine_le_mutualInfoRV [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {d h C : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → (Fin d → ℝ)} (hY : AEMeasurable Y P) (hH : AEMeasurable H P)
    {R : ℝ} (hbd : ∀ᵐ ω ∂P, ‖H ω‖ ≤ R) (e : β ≃ Fin C)
    (L₁ : AffineLayer d h) (L₂ : AffineLayer h C) :
    ENNReal.ofReal (mineObjectiveRV Y H P
        (fun z ↦ linearProbeCritic L₂ (e z.1) (multidimAct relu (L₁.eval z.2)))) ≤
      mutualInfoRV Y H P := by
  have heq : (fun z : β × (Fin d → ℝ) ↦
        linearProbeCritic L₂ (e z.1) (multidimAct relu (L₁.eval z.2))) =
      fun z ↦ L₂.eval (multidimAct relu (L₁.eval z.2)) (e z.1) :=
    funext fun z ↦ linearProbeCritic_eq_eval L₂ (e z.1) _
  rw [heq]
  exact continuous_critic_mine_le_mutualInfoRV hY hH hbd e
    (L₂.continuous_eval.comp ((continuous_multidimAct continuous_relu).comp L₁.continuous_eval))

/-- Variational MINE supremum over integrable critics `T ∈ ℱ` with integrable `exp ∘ T` under the
product of marginals. -/
noncomputable def mineVariationalSup [MeasurableSpace α] [MeasurableSpace β]
    (Y : Ω → β) (H : Ω → α) (P : Measure Ω) (ℱ : Set (β × α → ℝ)) : ℝ≥0∞ :=
  ⨆ (T : β × α → ℝ) (_ : T ∈ ℱ) (_ : Integrable T (P.map fun ω ↦ (Y ω, H ω)))
    (_ : Integrable (fun z ↦ Real.exp (T z)) ((P.map Y).prod (P.map H))),
    ENNReal.ofReal (mineObjectiveRV Y H P T)

/-- Definitional unfolding of `mineVariationalSup`. -/
lemma mineVariationalSup_def [MeasurableSpace α] [MeasurableSpace β]
    (Y : Ω → β) (H : Ω → α) (P : Measure Ω) (ℱ : Set (β × α → ℝ)) :
    mineVariationalSup Y H P ℱ =
      ⨆ (T : β × α → ℝ) (_ : T ∈ ℱ) (_ : Integrable T (P.map fun ω ↦ (Y ω, H ω)))
        (_ : Integrable (fun z ↦ Real.exp (T z)) ((P.map Y).prod (P.map H))),
        ENNReal.ofReal (mineObjectiveRV Y H P T) := rfl

/-- **Probe-capacity monotonicity**: enlarging the critic family increases the variational MINE
supremum. -/
theorem mineVariationalSup_mono [MeasurableSpace α] [MeasurableSpace β]
    (Y : Ω → β) (H : Ω → α) (P : Measure Ω) {ℱ₁ ℱ₂ : Set (β × α → ℝ)} (hsub : ℱ₁ ⊆ ℱ₂) :
    mineVariationalSup Y H P ℱ₁ ≤ mineVariationalSup Y H P ℱ₂ :=
  iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun hInt ↦ iSup_le fun heInt ↦
    le_iSup_of_le T (le_iSup_of_le (hsub hT) (le_iSup_of_le hInt (le_iSup_of_le heInt le_rfl)))

/-- Unconditional upper bound: for any critic family `ℱ`, `mineVariationalSup Y H P ℱ` never
exceeds the true mutual information $I_P(Y; H)$. -/
theorem mineVariationalSup_le_mutualInfoRV [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {H : Ω → α}
    (hY : AEMeasurable Y P) (hH : AEMeasurable H P) (ℱ : Set (β × α → ℝ)) :
    mineVariationalSup Y H P ℱ ≤ mutualInfoRV Y H P :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hT ↦ iSup_le fun heT ↦
    ofReal_mineObjectiveRV_le_mutualInfoRV hY hH hT heT

/-- Over all functions `Set.univ`, the guarded variational MINE supremum equals $I_P(Y; H)$. -/
theorem mineVariationalSup_univ_eq_mutualInfoRV [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {H : Ω → α}
    (hY : AEMeasurable Y P) (hH : AEMeasurable H P) :
    mineVariationalSup Y H P Set.univ = mutualInfoRV Y H P := by
  refine le_antisymm (mineVariationalSup_le_mutualInfoRV hY hH Set.univ) ?_
  rw [mutualInfoRV_eq_iSup_mineObjectiveRV_integrable hY hH, mineVariationalSup_def]
  exact iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun heT ↦
    le_iSup_of_le T (le_iSup_of_le trivial (le_iSup_of_le hT (le_iSup_of_le heT le_rfl)))

/-- Optimal MINE critic attainment at the log-likelihood ratio $T^* = \log(d\rho / d\nu)$ when
$\rho \ll \nu$, $\nu \ll \rho$, and $\mathrm{llr}\,\rho\,\nu \in L^1(\rho)$. -/
theorem mineObjectiveRV_llr_eq_toReal_mutualInfoRV [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {H : Ω → α}
    (hY : AEMeasurable Y P) (hH : AEMeasurable H P)
    (hac : (P.map fun ω ↦ (Y ω, H ω)) ≪ (P.map Y).prod (P.map H))
    (hac' : (P.map Y).prod (P.map H) ≪ (P.map fun ω ↦ (Y ω, H ω)))
    (hint : Integrable
      (MeasureTheory.llr (P.map fun ω ↦ (Y ω, H ω)) ((P.map Y).prod (P.map H)))
      (P.map fun ω ↦ (Y ω, H ω))) :
    let ρ : Measure (β × α) := P.map fun ω ↦ (Y ω, H ω)
    let ν : Measure (β × α) := (P.map Y).prod (P.map H)
    Integrable (fun z ↦ Real.exp (MeasureTheory.llr ρ ν z)) ν ∧
      mineObjectiveRV Y H P (MeasureTheory.llr ρ ν) = (mutualInfoRV Y H P).toReal ∧
      ENNReal.ofReal (mineObjectiveRV Y H P (MeasureTheory.llr ρ ν)) = mutualInfoRV Y H P := by
  intro ρ ν
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hH)).2 inferInstance
  have hY_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have hH_prob : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH).2 inferInstance
  have hexp_ae : (fun z ↦ Real.exp (MeasureTheory.llr ρ ν z)) =ᵐ[ν]
      fun z ↦ (ρ.rnDeriv ν z).toReal := exp_llr_of_ac' ρ ν hac'
  have hexp_int : Integrable (fun z ↦ Real.exp (MeasureTheory.llr ρ ν z)) ν :=
    Measure.integrable_toReal_rnDeriv.congr hexp_ae.symm
  have hE_exp : ∫ z, Real.exp (MeasureTheory.llr ρ ν z) ∂ν = 1 := by
    rw [integral_congr_ae hexp_ae, Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have hmine_eq : mineObjectiveRV Y H P (MeasureTheory.llr ρ ν) =
      (mutualInfoRV Y H P).toReal := by
    rw [mineObjectiveRV_eq hY hH, mutualInfoRV_eq_klDiv hY hH]
    change ∫ z, MeasureTheory.llr ρ ν z ∂ρ -
        Real.log (∫ z, Real.exp (MeasureTheory.llr ρ ν z) ∂ν) = (klDiv ρ ν).toReal
    rw [hE_exp, Real.log_one, sub_zero, toReal_klDiv hac hint, probReal_univ, probReal_univ,
      add_sub_cancel_right]
  have hofReal_eq : ENNReal.ofReal (mineObjectiveRV Y H P (MeasureTheory.llr ρ ν)) =
      mutualInfoRV Y H P := by
    have hne : mutualInfoRV Y H P ≠ ∞ := by
      rw [mutualInfoRV_eq_klDiv hY hH]
      exact klDiv_ne_top hac hint
    rw [hmine_eq, ENNReal.ofReal_toReal hne]
  exact ⟨hexp_int, hmine_eq, hofReal_eq⟩

/-- Family of linear-probe critics `linearProbeCritic fc` mapping `Fin C × (Fin d → ℝ) → ℝ`. -/
def linearProbeFamily (d C : ℕ) : Set (Fin C × (Fin d → ℝ) → ℝ) :=
  {T | ∃ fc : AffineLayer d C, T = Function.uncurry (linearProbeCritic fc)}

/-- Family of 1-hidden-layer ReLU MLP probe critics of hidden width `h`. -/
def reluMLPFamily (d h C : ℕ) : Set (Fin C × (Fin d → ℝ) → ℝ) :=
  {T | ∃ (L₁ : AffineLayer d h) (L₂ : AffineLayer h C),
    T = fun z ↦ linearProbeCritic L₂ z.1 (multidimAct relu (L₁.eval z.2))}

/-- Family of fine-tuning probe critics of tail architecture matching `annTail Φ i hi`. -/
def finetuneProbeFamily (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (i : ℕ) (hi : i < Φ.length)
    (C : ℕ) : Set (Fin C × (Fin (Φ.dimAt i) → ℝ) → ℝ) :=
  {T | ∃ (tail : ANNChain (Φ.dimAt i) Φ.outDim) (_ : tail.dims = (annTail Φ i hi).chain.dims)
    (fc : AffineLayer Φ.outDim C), T = fun z ↦ linearProbeCritic fc z.1 (tail.realize a z.2)}

/-- **Linear probing $\subseteq$ ReLU MLP probing**: whenever hidden width satisfies `2 * C ≤ h`,
every linear probe critic is exactly realized by a 1-hidden-layer ReLU MLP critic via
$t = \mathrm{ReLU}(t) - \mathrm{ReLU}(-t)$. -/
theorem linearProbe_subset_reluMLP_of_le {d h C : ℕ} (hle : 2 * C ≤ h) :
    linearProbeFamily d C ⊆ reluMLPFamily d h C := by
  rintro T ⟨fc, rfl⟩
  let L₁ : AffineLayer d h :=
    { weight := Matrix.of fun (r : Fin h) (j : Fin d) ↦
        if hr : (r : ℕ) < C then fc.weight ⟨r, hr⟩ j
        else if hr2 : (r : ℕ) < 2 * C then -fc.weight ⟨r - C, by omega⟩ j else 0
      bias := fun (r : Fin h) ↦
        if hr : (r : ℕ) < C then fc.bias ⟨r, hr⟩
        else if hr2 : (r : ℕ) < 2 * C then -fc.bias ⟨r - C, by omega⟩ else 0 }
  let L₂ : AffineLayer h C :=
    { weight := Matrix.of fun (c : Fin C) (r : Fin h) ↦
        if r = ⟨c, by omega⟩ then 1 else if r = ⟨(c : ℕ) + C, by omega⟩ then -1 else 0
      bias := fun _ ↦ 0 }
  refine ⟨L₁, L₂, funext fun ⟨y, x⟩ ↦ ?_⟩
  have hL1_pos : ∀ c : Fin C,
      L₁.eval x ⟨c, by omega⟩ = fc.eval x c := fun c ↦ by
    simp only [L₁, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, c.isLt,
      ↓reduceDIte]
  have hL1_neg : ∀ c : Fin C,
      L₁.eval x ⟨(c : ℕ) + C, by omega⟩ = -fc.eval x c := fun c ↦ by
    have hnot : ¬ ((c : ℕ) + C < C) := by omega
    have hlt2 : (c : ℕ) + C < 2 * C := by omega
    simp only [L₁, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, hnot,
      ↓reduceDIte, hlt2, Nat.add_sub_cancel, Fin.eta]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  have hy1 : (⟨y, by omega⟩ : Fin h) ≠ ⟨(y : ℕ) + C, by omega⟩ := by
    intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  have hsum : (∑ r : Fin h, L₂.weight y r * relu (L₁.eval x r)) =
      relu (L₁.eval x ⟨y, by omega⟩) - relu (L₁.eval x ⟨(y : ℕ) + C, by omega⟩) := by
    let r₁ : Fin h := ⟨y, by omega⟩
    let r₂ : Fin h := ⟨(y : ℕ) + C, by omega⟩
    have hterm : ∀ r : Fin h, L₂.weight y r * relu (L₁.eval x r) =
        if r = r₁ then relu (L₁.eval x r₁)
        else if r = r₂ then -relu (L₁.eval x r₂)
        else 0 := fun r ↦ by
      dsimp only [L₂]; rw [Matrix.of_apply]
      split_ifs with h1 h2
      · subst h1; simp [r₁]
      · subst h2; simp [r₂]
      · simp
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hy1.symm, Finset.mem_univ r₂⟩),
      Finset.sum_eq_zero]
    · have hne : r₂ ≠ r₁ := hy1.symm
      rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim),
        ite_eq_right_iff.2 (fun h ↦ (hne h).elim),
        ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
      ring
    · intro r hr
      have hr2 : r ≠ r₂ := (Finset.mem_erase.1 hr).1
      have hr1 : r ≠ r₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
      simp [hr1, hr2]
  rw [Function.uncurry_apply_pair, linearProbeCritic_eq_eval, linearProbeCritic_eq_eval,
    AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  change fc.eval x y = (∑ r : Fin h, L₂.weight y r * relu (L₁.eval x r)) + L₂.bias y
  rw [hsum, show L₂.bias y = 0 from rfl, add_zero, hL1_pos y, hL1_neg y, relu_sub_relu_neg]

/-- Variational capacity hierarchy between linear probes and 1-hidden-layer ReLU MLP probes of
hidden width `h ≥ 2 * C`. -/
theorem mineVariationalSup_linearProbe_le_reluMLP {d h C : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Fin C} {H : Ω → (Fin d → ℝ)}
    (hY : AEMeasurable Y P) (hH : AEMeasurable H P) (hle : 2 * C ≤ h) :
    mineVariationalSup Y H P (linearProbeFamily d C) ≤
        mineVariationalSup Y H P (reluMLPFamily d h C) ∧
      mineVariationalSup Y H P (reluMLPFamily d h C) ≤ mutualInfoRV Y H P :=
  ⟨mineVariationalSup_mono Y H P (linearProbe_subset_reluMLP_of_le hle),
    mineVariationalSup_le_mutualInfoRV hY hH (reluMLPFamily d h C)⟩

private lemma annChainTail_eq_cons {m n : ℕ} (c : ANNChain m n) {i : ℕ}
    (hi : i < c.length) (hi1 : i + 1 < c.length) :
    annChainTail c i hi = ANNChain.cons (c.layerAt i) (annChainTail c (i + 1) hi1) := by
  induction c generalizing i with
  | single L => simp only [ANNChain.length_single] at hi1; omega
  | cons head tail ih =>
    cases i with
    | zero =>
      rw [annChainTail_zero, ANNChain.layerAt_cons_zero]
      change ANNChain.cons head tail = ANNChain.cons head (annChainTail tail 0 _)
      rw [annChainTail_zero]
    | succ k =>
      have hk1 : k + 1 < tail.length := by simp only [ANNChain.length_cons] at hi1; omega
      exact ih (by simp only [ANNChain.length_cons] at hi; omega) hk1

/-- Pulling back any fine-tuning critic at layer `i + 1` along the transition map `annStep Φ a i`
yields a fine-tuning critic at layer `i`. -/
theorem finetuneProbeFamily_step_pullback (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {i : ℕ}
    (hi : i < Φ.length) (hi1 : i + 1 < Φ.length) (C : ℕ)
    {T : Fin C × (Fin (Φ.dimAt (i + 1)) → ℝ) → ℝ}
    (hT : T ∈ finetuneProbeFamily Φ a (i + 1) hi1 C) :
    (fun z : Fin C × (Fin (Φ.dimAt i) → ℝ) ↦ T (z.1, annStep Φ a i z.2)) ∈
      finetuneProbeFamily Φ a i hi C := by
  rcases hT with ⟨tail, hdims, fc, rfl⟩
  refine ⟨ANNChain.cons (Φ.layerAt i) tail, ?_, fc, funext fun ⟨y, x⟩ ↦ ?_⟩
  · change (Φ.dimAt i) :: tail.dims = (annChainTail Φ.chain i hi).dims
    rw [hdims]
    change (Φ.dimAt i) :: (annChainTail Φ.chain (i + 1) hi1).dims = _
    rw [annChainTail_eq_cons Φ.chain hi hi1]
    rfl
  · have hstep : annStep Φ a i x = multidimAct a ((Φ.layerAt i).eval x) := by
      rw [annStep_def, annChainStep_def, ite_eq_left (by exact hi1)]
      rfl
    rw [hstep, ANNChain.realize_cons]

/-- One-step layerwise shrinkage of the fine-tuning variational MINE supremum for `i + 1 < L`. -/
theorem finetune_variational_sup_step (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Measurable a) {P : Measure Ω} [IsProbabilityMeasure P] {C : ℕ}
    {Y : Ω → Fin C} {X : Ω → (Fin Φ.inDim → ℝ)} (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    {i : ℕ} (hi : i < Φ.length) (hi1 : i + 1 < Φ.length) :
    mineVariationalSup Y (annHiddenAt Φ a (i + 1) ∘ X) P
        (finetuneProbeFamily Φ a (i + 1) hi1 C) ≤
      mineVariationalSup Y (annHiddenAt Φ a i ∘ X) P (finetuneProbeFamily Φ a i hi C) := by
  let Hᵢ : Ω → (Fin (Φ.dimAt i) → ℝ) := annHiddenAt Φ a i ∘ X
  let Hᵢ₁ : Ω → (Fin (Φ.dimAt (i + 1)) → ℝ) := annHiddenAt Φ a (i + 1) ∘ X
  have hHᵢ : AEMeasurable Hᵢ P := (measurable_annHiddenAt Φ ha i).comp_aemeasurable hX
  have hHᵢ₁ : AEMeasurable Hᵢ₁ P := (measurable_annHiddenAt Φ ha (i + 1)).comp_aemeasurable hX
  have hPY_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have hPHᵢ_prob : IsProbabilityMeasure (P.map Hᵢ) :=
    (Measure.isProbabilityMeasure_map_iff hHᵢ).2 inferInstance
  let step : (Fin (Φ.dimAt i) → ℝ) → (Fin (Φ.dimAt (i + 1)) → ℝ) := annStep Φ a i
  have hstep : Measurable step := measurable_annStep Φ ha i
  let φ : Fin C × (Fin (Φ.dimAt i) → ℝ) → Fin C × (Fin (Φ.dimAt (i + 1)) → ℝ) :=
    Prod.map id step
  have hφ : Measurable φ := measurable_id.prodMap hstep
  have hH_comp : Hᵢ₁ = step ∘ Hᵢ := by
    change annHiddenAt Φ a (i + 1) ∘ X = annStep Φ a i ∘ (annHiddenAt Φ a i ∘ X)
    rw [annHiddenAt_succ Φ a hi, Function.comp_assoc]
  have hmap_joint : P.map (fun ω ↦ (Y ω, Hᵢ₁ ω)) = (P.map fun ω ↦ (Y ω, Hᵢ ω)).map φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hY.prodMk hHᵢ)]
    congr 1; funext ω; simp [φ, hH_comp]
  have hmap_prod : (P.map Y).prod (P.map Hᵢ₁) = ((P.map Y).prod (P.map Hᵢ)).map φ := by
    rw [← Measure.map_prod_map (P.map Y) (P.map Hᵢ) measurable_id hstep, Measure.map_id,
      AEMeasurable.map_map_of_aemeasurable hstep.aemeasurable hHᵢ, hH_comp]
  rw [mineVariationalSup_def, mineVariationalSup_def]
  refine iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun hT_int ↦ iSup_le fun heT_int ↦ ?_
  let T' : Fin C × (Fin (Φ.dimAt i) → ℝ) → ℝ := fun z ↦ T (z.1, step z.2)
  have hT'_mem : T' ∈ finetuneProbeFamily Φ a i hi C :=
    finetuneProbeFamily_step_pullback Φ a hi hi1 C hT
  have hT'_eq : T ∘ φ = T' := rfl
  have hT'_int : Integrable T' (P.map fun ω ↦ (Y ω, Hᵢ ω)) := by
    rw [hmap_joint] at hT_int
    exact hT'_eq ▸ (integrable_map_measure hT_int.aestronglyMeasurable hφ.aemeasurable).1 hT_int
  have heT'_int : Integrable (fun z ↦ Real.exp (T' z)) ((P.map Y).prod (P.map Hᵢ)) := by
    rw [hmap_prod] at heT_int
    have hcomp : ((fun z ↦ Real.exp (T z)) ∘ φ) = fun z ↦ Real.exp (T' z) := rfl
    exact hcomp ▸ (integrable_map_measure heT_int.aestronglyMeasurable hφ.aemeasurable).1 heT_int
  have hobj_eq : mineObjectiveRV Y Hᵢ₁ P T = mineObjectiveRV Y Hᵢ P T' := by
    rw [hmap_joint] at hT_int
    rw [hmap_prod] at heT_int
    rw [mineObjectiveRV_eq hY hHᵢ₁, mineObjectiveRV_eq hY hHᵢ, hmap_joint, hmap_prod,
      integral_map hφ.aemeasurable hT_int.aestronglyMeasurable,
      integral_map hφ.aemeasurable heT_int.aestronglyMeasurable]
    rfl
  rw [hobj_eq]
  exact le_iSup_of_le T'
    (le_iSup_of_le hT'_mem (le_iSup_of_le hT'_int (le_iSup_of_le heT'_int le_rfl)))

/-- **Shrinking fine-tuning capacity along layers**: for `i ≤ j < Φ.length`, the fine-tuning
variational MINE supremum is antitone in the layer depth. -/
theorem finetune_variational_sup_antitone (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Measurable a) {P : Measure Ω} [IsProbabilityMeasure P] {C : ℕ}
    {Y : Ω → Fin C} {X : Ω → (Fin Φ.inDim → ℝ)} (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    {i j : ℕ} (hij : i ≤ j) (hi : i < Φ.length) (hj : j < Φ.length) :
    mineVariationalSup Y (annHiddenAt Φ a j ∘ X) P (finetuneProbeFamily Φ a j hj C) ≤
      mineVariationalSup Y (annHiddenAt Φ a i ∘ X) P (finetuneProbeFamily Φ a i hi C) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hm : m < Φ.length := Nat.lt_of_succ_lt hj
    exact (finetune_variational_sup_step Φ ha hY hX hm hj).trans (ih hm)

private lemma annTail_length_one_dims {m n : ℕ} (c : ANNChain m n) (i : ℕ) (hi : i < c.length)
    (hlast : i + 1 = c.length) : (annChainTail c i hi).length = 1 := by
  induction c generalizing i with
  | single L =>
    have : i = 0 := by simp at hi; omega
    subst this; rfl
  | cons head tail ih =>
    cases i with
    | zero => simp at hlast; have := tail.one_le_length; omega
    | succ k => exact ih k (by simp at hi; omega) (by simp at hlast; omega)

/-- At the penultimate layer `i + 1 = Φ.length`, every fine-tuning critic reduces to a linear probe
`linearProbeCritic (fc.comp L)`. -/
theorem penultimate_finetune_subset_linear (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (i : ℕ) (hi : i < Φ.length) (hlast : i + 1 = Φ.length) (C : ℕ) :
    finetuneProbeFamily Φ a i hi C ⊆ linearProbeFamily (Φ.dimAt i) C := by
  rintro T ⟨tail, hdims, fc, rfl⟩
  have hlen_eq : tail.length = (annChainTail Φ.chain i hi).length := by
    have hl := congrArg List.length hdims
    have ht := tail.length_dims
    have hr := (annTail Φ i hi).chain.length_dims
    have heq : (annTail Φ i hi).chain.length = (annChainTail Φ.chain i hi).length := rfl
    omega
  have hlen1 : tail.length = 1 :=
    hlen_eq.trans (annTail_length_one_dims Φ.chain i hi hlast)
  cases tail with
  | single L =>
    refine ⟨fc.comp L, funext fun ⟨y, h⟩ ↦ ?_⟩
    rw [Function.uncurry_apply_pair, linearProbeCritic_eq_eval, ANNChain.realize_single,
      linearProbeCritic_eq_eval, AffineLayer.eval_comp]
  | cons head rest =>
    have := rest.one_le_length
    simp only [ANNChain.length_cons] at hlen1
    omega

/-- **Exact penultimate equivalence under full output width**: when `i + 1 = Φ.length` and
`C ≤ Φ.outDim`, linear probing and fine-tuning have identical critic families. -/
theorem linear_subset_penultimate_finetune_of_le (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (i : ℕ) (hi : i < Φ.length) (hlast : i + 1 = Φ.length) {C : ℕ} (hle : C ≤ Φ.outDim) :
    linearProbeFamily (Φ.dimAt i) C ⊆ finetuneProbeFamily Φ a i hi C := by
  rintro T ⟨fc, rfl⟩
  let L : AffineLayer (Φ.dimAt i) Φ.outDim :=
    { weight := Matrix.of fun (r : Fin Φ.outDim) (j : Fin (Φ.dimAt i)) ↦
        if hr : (r : ℕ) < C then fc.weight ⟨r, hr⟩ j else 0
      bias := fun r ↦ if hr : (r : ℕ) < C then fc.bias ⟨r, hr⟩ else 0 }
  let fc' : AffineLayer Φ.outDim C :=
    { weight := Matrix.of fun (c : Fin C) (r : Fin Φ.outDim) ↦ if (r : ℕ) = c then 1 else 0
      bias := fun _ ↦ 0 }
  have hlen1 : (annChainTail Φ.chain i hi).length = 1 :=
    annTail_length_one_dims Φ.chain i hi hlast
  have hdims : (ANNChain.single L).dims = (annTail Φ i hi).chain.dims := by
    rcases htail : annChainTail Φ.chain i hi with L₀ | ⟨_, rest⟩
    · change (ANNChain.single L).dims = (annChainTail Φ.chain i hi).dims
      rw [htail]; rfl
    · simp only [htail, ANNChain.length_cons] at hlen1
      have := rest.one_le_length; omega
  refine ⟨ANNChain.single L, hdims, fc', funext fun ⟨y, h⟩ ↦ ?_⟩
  rw [Function.uncurry_apply_pair, linearProbeCritic_eq_eval, ANNChain.realize_single,
    linearProbeCritic_eq_eval, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  change fc.eval h y = (∑ r : Fin Φ.outDim, fc'.weight y r * L.eval h r) + fc'.bias y
  have hterm : ∀ r : Fin Φ.outDim, fc'.weight y r * L.eval h r =
      if r = ⟨y, by omega⟩ then L.eval h ⟨y, by omega⟩ else 0 := fun r ↦ by
    dsimp only [fc']; rw [Matrix.of_apply]
    by_cases hr : r = ⟨y, by omega⟩
    · subst hr; simp
    · have hv : (r : ℕ) ≠ (y : ℕ) := fun he ↦ hr (Fin.ext he)
      simp only [hr, hv, ↓reduceIte, zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, show fc'.bias y = 0 from rfl,
    add_zero]
  simp [L, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, y.isLt]

/-- Equality of variational MINE suprema between penultimate fine-tuning and linear probing when
`i + 1 = Φ.length` and `C ≤ Φ.outDim`. -/
theorem penultimate_finetune_variational_sup_eq_linear (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (i : ℕ) (hi : i < Φ.length) (hlast : i + 1 = Φ.length) {C : ℕ} (hle : C ≤ Φ.outDim)
    (Y : Ω → Fin C) (H : Ω → (Fin (Φ.dimAt i) → ℝ)) (P : Measure Ω) :
    mineVariationalSup Y H P (finetuneProbeFamily Φ a i hi C) =
      mineVariationalSup Y H P (linearProbeFamily (Φ.dimAt i) C) :=
  le_antisymm
    (mineVariationalSup_mono Y H P (penultimate_finetune_subset_linear Φ a i hi hlast C))
    (mineVariationalSup_mono Y H P (linear_subset_penultimate_finetune_of_le Φ a i hi hlast hle))

/-- **Unconstrained variational equivalence**: regardless of representation space dimension `d`, the
unconstrained variational MINE supremum over bounded continuous critics on `Fin C × (Fin d → ℝ)`
equals $I_P(Y; H)$. -/
theorem unconstrained_variational_eq_mutualInfoRV {d C : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin C} {H : Ω → (Fin d → ℝ)} (hY : AEMeasurable Y P) (hH : AEMeasurable H P) :
    (⨆ T : Fin C × (Fin d → ℝ) →ᵇ ℝ, ENNReal.ofReal (mineObjectiveRV Y H P T)) =
      mutualInfoRV Y H P :=
  (mutualInfoRV_eq_iSup_mineObjectiveRV_boundedContinuous_pseudoMetrizable hY hH).symm

end VariationalProbingHierarchy

section CurvedLayerwiseProbe

private def curvedL1 : AffineLayer 2 2 :=
  ⟨Matrix.of ![![1, 1], ![-1, -1]], fun _ ↦ 0⟩

private def curvedL2 : AffineLayer 2 1 :=
  ⟨0, 0⟩

private def curvedANN : NeuralNetwork.ANN :=
  ⟨2, 1, ANNChain.cons curvedL1 (ANNChain.single curvedL2)⟩

private def xorInput (k : Fin 4) : Fin 2 → ℝ :=
  match k with
  | 0 => ![1, 1]
  | 1 => ![-1, -1]
  | 2 => ![1, -1]
  | 3 => ![-1, 1]

private def xorLabel (k : Fin 4) : Fin 2 :=
  if k = 0 ∨ k = 1 then 1 else 0

private lemma curved_hidden1 (k : Fin 4) :
    annHiddenAt curvedANN relu 1 (xorInput k) =
      match k with
      | 0 => ![2, 0]
      | 1 => ![0, 2]
      | 2 => ![0, 0]
      | 3 => ![0, 0] := by
  rw [annHiddenAt_def]
  change annChainHiddenAt (ANNChain.cons curvedL1 (ANNChain.single curvedL2)) relu 1
    (xorInput k) = _
  rw [annChainHiddenAt_cons_succ, annChainHiddenAt_zero, id_eq]
  ext (i : Fin 2)
  rw [multidimAct_apply, AffineLayer.eval_apply]
  fin_cases k <;> fin_cases i <;>
    simp [curvedL1, xorInput, Matrix.mulVec, dotProduct, relu_def] <;> norm_num

private lemma curved_hidden2 (k : Fin 4) :
    annHiddenAt curvedANN relu 2 (xorInput k) = 0 := by
  rw [annHiddenAt_def]
  change annChainHiddenAt (ANNChain.cons curvedL1 (ANNChain.single curvedL2)) relu 2
    (xorInput k) = 0
  rw [annChainHiddenAt_cons_succ, annChainHiddenAt_single_one]
  ext (i : Fin 1)
  rw [AffineLayer.eval_apply]
  simp [curvedL2]; rfl

private lemma prod_map_eval_exp_eq {α : Type*} [MeasurableSpace α]
    (P : Measure (Fin 4)) [IsProbabilityMeasure P] (y : Fin 4 → Fin 2)
    (f : Fin 4 → α) (g : Fin 2 → α → ℝ)
    (hP_real : ∀ k : Fin 4, P.real {k} = 4⁻¹)
    (hy0 : (P.map y).real {0} = 2⁻¹) (hy1 : (P.map y).real {1} = 2⁻¹)
    (hf : Measurable f) (hg : ∀ c, Measurable fun a ↦ Real.exp (g c a)) :
    ∫ z, Real.exp (g z.1 z.2) ∂((P.map y).prod (P.map f)) =
      8⁻¹ * (∑ k : Fin 4, Real.exp (g 0 (f k)) + ∑ k : Fin 4, Real.exp (g 1 (f k))) := by
  have hprod : (P.map y).prod (P.map f) = (P.prod P).map (Prod.map y f) :=
    Measure.map_prod_map P P Measurable.of_discrete hf
  have hm : Measurable (fun z : Fin 2 × α ↦ Real.exp (g z.1 z.2)) := by
    intro s hs
    have heq : (fun z : Fin 2 × α ↦ Real.exp (g z.1 z.2)) ⁻¹' s =
        (({0} : Set (Fin 2)) ×ˢ ((fun a ↦ Real.exp (g 0 a)) ⁻¹' s)) ∪
        (({1} : Set (Fin 2)) ×ˢ ((fun a ↦ Real.exp (g 1 a)) ⁻¹' s)) := by
      ext ⟨c, a⟩; fin_cases c <;> simp
    rw [heq]
    exact ((measurableSet_singleton 0).prod ((hg 0) hs)).union
      ((measurableSet_singleton 1).prod ((hg 1) hs))
  have hint_prod : Integrable (fun z : Fin 2 × α ↦ Real.exp (g z.1 z.2))
      ((P.map y).prod (P.map f)) := by
    rw [hprod]
    exact (integrable_map_measure hm.aestronglyMeasurable
      (Measurable.of_discrete.prodMap hf).aemeasurable).2 Integrable.of_finite
  rw [integral_prod _ hint_prod]
  have hinner : ∀ c : Fin 2, ∫ a : α, Real.exp (g c a) ∂(P.map f) =
      4⁻¹ * ∑ k : Fin 4, Real.exp (g c (f k)) := fun c ↦ by
    rw [integral_map hf.aemeasurable (hg c).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, hP_real, ← Finset.mul_sum]
  simp_rw [hinner]
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp_rw [smul_eq_mul, hy0, hy1]
  ring

private noncomputable def uniformFin4 : Measure (Fin 4) :=
  (4 : ℝ≥0)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private lemma uniformFin4_isProb : IsProbabilityMeasure uniformFin4 := ⟨by
  simp only [uniformFin4, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, ENNReal.smul_def, smul_eq_mul]
  norm_cast; norm_num⟩

private lemma uniformFin4_real (k : Fin 4) : uniformFin4.real {k} = 4⁻¹ := by
  fin_cases k <;> simp [uniformFin4, Measure.real]

private lemma uniformFin4_map_xorLabel (c : Fin 2) :
    (uniformFin4.map xorLabel).real {c} = 2⁻¹ := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton c)]
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [show xorLabel ⁻¹' {0} = {2} ∪ {3} by ext k; fin_cases k <;> simp [xorLabel],
      measure_union (by simp) (measurableSet_singleton 3)]
    simp [uniformFin4, ENNReal.toReal_add]; norm_num
  · rw [show xorLabel ⁻¹' {1} = {0} ∪ {1} by ext k; fin_cases k <;> simp [xorLabel],
      measure_union (by simp) (measurableSet_singleton 1)]
    simp [uniformFin4, ENNReal.toReal_add]; norm_num

private lemma exp_half_add_le_inv_eight {b0 b1 s0 s1 : ℝ}
    (h0 : 4 * Real.exp b0 ≤ s0) (h1 : 4 * Real.exp b1 ≤ s1) :
    Real.exp ((b0 + b1) / 2) ≤ 8⁻¹ * (s0 + s1) := by
  have ha : 1 + (b0 - (b0 + b1) / 2) ≤ Real.exp (b0 - (b0 + b1) / 2) := by
    linarith [Real.add_one_le_exp (b0 - (b0 + b1) / 2)]
  have hb : 1 + (b1 - (b0 + b1) / 2) ≤ Real.exp (b1 - (b0 + b1) / 2) := by
    linarith [Real.add_one_le_exp (b1 - (b0 + b1) / 2)]
  have hadd := add_le_add ha hb
  have h0eq : (1 + (b0 - (b0 + b1) / 2)) + (1 + (b1 - (b0 + b1) / 2)) = 2 := by ring
  rw [h0eq, Real.exp_sub, Real.exp_sub, ← add_div] at hadd
  have h2 : Real.exp ((b0 + b1) / 2) ≤ 2⁻¹ * (Real.exp b0 + Real.exp b1) := by
    have hmul := (le_div_iff₀ (Real.exp_pos ((b0 + b1) / 2))).1 hadd
    linarith
  linarith [add_le_add h0 h1]

private lemma linear_probe_fin4_nonpos {d : ℕ} (y : Fin 4 → Fin 2) (x : Fin 4 → (Fin d → ℝ))
    (fc : AffineLayer d 2) (hy0 : (uniformFin4.map y).real {0} = 2⁻¹)
    (hy1 : (uniformFin4.map y).real {1} = 2⁻¹)
    (hE_joint : ∫ z, Function.uncurry (linearProbeCritic fc) z
        ∂(uniformFin4.map fun k ↦ (y k, x k)) = (fc.bias 0 + fc.bias 1) / 2)
    (havg : ∀ c : Fin 2, ∑ k : Fin 4, (fc.eval (x k) c - fc.bias c) = 0) :
    mineObjectiveRV y x uniformFin4 (Function.uncurry (linearProbeCritic fc)) ≤ 0 := by
  have hprob : IsProbabilityMeasure uniformFin4 := uniformFin4_isProb
  have hE_prod : ∫ z, Real.exp (Function.uncurry (linearProbeCritic fc) z)
      ∂((uniformFin4.map y).prod (uniformFin4.map x)) =
      8⁻¹ * (∑ k : Fin 4, Real.exp (fc.eval (x k) 0) +
        ∑ k : Fin 4, Real.exp (fc.eval (x k) 1)) := by
    have h := prod_map_eval_exp_eq uniformFin4 y x (linearProbeCritic fc)
      uniformFin4_real hy0 hy1 Measurable.of_discrete
      (fun c ↦ Real.measurable_exp.comp (continuous_linearProbeCritic fc c).measurable)
    simpa [Function.uncurry, linearProbeCritic_eq_eval] using h
  have hsum_jensen : ∀ c : Fin 2, 4 * Real.exp (fc.bias c) ≤
      ∑ k : Fin 4, Real.exp (fc.eval (x k) c) := fun c ↦ by
    have hpt : ∀ k : Fin 4,
        1 + (fc.eval (x k) c - fc.bias c) ≤ Real.exp (fc.eval (x k) c - fc.bias c) :=
      fun k ↦ by linarith [Real.add_one_le_exp (fc.eval (x k) c - fc.bias c)]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      havg c, add_zero] at hsum
    have hexp_eq : ∀ k : Fin 4, Real.exp (fc.eval (x k) c - fc.bias c) =
        Real.exp (fc.eval (x k) c) / Real.exp (fc.bias c) := fun k ↦ Real.exp_sub _ _
    simp_rw [hexp_eq, ← Finset.sum_div] at hsum
    exact (le_div_iff₀ (Real.exp_pos _)).1 hsum
  have hexp_ge : Real.exp ((fc.bias 0 + fc.bias 1) / 2) ≤
      8⁻¹ * (∑ k : Fin 4, Real.exp (fc.eval (x k) 0) +
        ∑ k : Fin 4, Real.exp (fc.eval (x k) 1)) :=
    exp_half_add_le_inv_eight (hsum_jensen 0) (hsum_jensen 1)
  rw [mineObjectiveRV_eq Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    hE_joint, hE_prod]
  have hlog_ge : (fc.bias 0 + fc.bias 1) / 2 ≤
      Real.log (8⁻¹ * (∑ k : Fin 4, Real.exp (fc.eval (x k) 0) +
        ∑ k : Fin 4, Real.exp (fc.eval (x k) 1))) := by
    rw [← Real.log_exp ((fc.bias 0 + fc.bias 1) / 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_ge
  linarith

private lemma linear_probe_xor_layer0_nonpos (fc : AffineLayer 2 2) :
    mineObjectiveRV xorLabel xorInput uniformFin4
      (Function.uncurry (linearProbeCritic fc)) ≤ 0 := by
  have hprob : IsProbabilityMeasure uniformFin4 := uniformFin4_isProb
  refine linear_probe_fin4_nonpos xorLabel xorInput fc (uniformFin4_map_xorLabel 0)
    (uniformFin4_map_xorLabel 1) ?_ ?_
  · rw [integral_map Measurable.of_discrete.aemeasurable
      (measurable_linearProbeCritic_uncurry fc).aestronglyMeasurable]
    change ∫ k : Fin 4, linearProbeCritic fc (xorLabel k) (xorInput k) ∂uniformFin4 = _
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, uniformFin4_real, Fin.sum_univ_four, xorLabel, xorInput,
      linearProbeCritic_eq_eval, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    norm_num; ring
  · intro c
    simp [Fin.sum_univ_four, xorInput, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; ring

/-- **Curved layerwise linear-probe MI witness**: on a 2-layer ReLU `ANN` computing an
XOR-separating hidden representation at layer 1 and collapsing at layer 2:
1. True mutual information $I_P(Y; H^i)$ is nonincreasing ($I(Y; H^2) \le I(Y; H^1) \le I(Y; H^0)$).
2. Linear-probe MINE estimates form an inverted-U curve: every linear probe at layer 0 achieves
   $\le 0$, some linear probe at layer 1 achieves $> 0.2$, and every linear probe at layer 2
   achieves `ENNReal.ofReal (mineObjectiveRV ...) = 0`. -/
theorem curved_linear_probe_mi_witness :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2)
      (h0 : Φ.dimAt 0 = 2) (h1 : Φ.dimAt 1 = 2) (h2 : Φ.dimAt 2 = 1)
      (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (X : Fin 4 → (Fin 2 → ℝ)) (Y : Fin 4 → Fin 2) (fc₁ : AffineLayer 2 2),
      let X' : Fin 4 → (Fin Φ.inDim → ℝ) := fun k ↦ castVec hin (X k)
      mutualInfoRV Y (annHiddenAt Φ relu 2 ∘ X') P ≤
        mutualInfoRV Y (annHiddenAt Φ relu 1 ∘ X') P ∧
      mutualInfoRV Y (annHiddenAt Φ relu 1 ∘ X') P ≤
        mutualInfoRV Y (annHiddenAt Φ relu 0 ∘ X') P ∧
      (∀ fc : AffineLayer 2 2,
        mineObjectiveRV Y (fun k ↦ castVec h0.symm (annHiddenAt Φ relu 0 (X' k))) P
          (Function.uncurry (linearProbeCritic fc)) ≤ 0) ∧
      (0.2 < mineObjectiveRV Y (fun k ↦ castVec h1.symm (annHiddenAt Φ relu 1 (X' k))) P
          (Function.uncurry (linearProbeCritic fc₁))) ∧
      (∀ fc : AffineLayer 1 2,
        ENNReal.ofReal (mineObjectiveRV Y (fun k ↦ castVec h2.symm (annHiddenAt Φ relu 2 (X' k))) P
          (Function.uncurry (linearProbeCritic fc))) = 0) := by
  have hprob : IsProbabilityMeasure uniformFin4 := uniformFin4_isProb
  let fc₁ : AffineLayer 2 2 :=
    ⟨Matrix.of ![![-1, -1], ![1, 1]], ![1, -1]⟩
  refine ⟨curvedANN, rfl, rfl, rfl, rfl,
    uniformFin4, uniformFin4_isProb, xorInput, xorLabel, fc₁, ?_⟩
  intro X'
  have hX' : X' = xorInput := rfl
  simp only [hX']
  have hdpi := ann_label_information_path_antitone (P := uniformFin4) (Y := xorLabel)
    (X := xorInput) curvedANN measurable_relu
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (i := 0) (j := 1) (by omega) (by decide)
  have hdpi2 := ann_label_information_path_antitone (P := uniformFin4) (Y := xorLabel)
    (X := xorInput) curvedANN measurable_relu
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (i := 1) (j := 2) (by omega) (by decide)
  refine ⟨hdpi2.1, hdpi.1, ?_, ?_, ?_⟩
  · intro fc
    change mineObjectiveRV xorLabel xorInput uniformFin4
      (Function.uncurry (linearProbeCritic fc)) ≤ 0
    exact linear_probe_xor_layer0_nonpos fc
  · let H₁ : Fin 4 → (Fin 2 → ℝ) := fun k ↦ annHiddenAt curvedANN relu 1 (xorInput k)
    have hE1 : ∫ z, Function.uncurry (linearProbeCritic fc₁) z
        ∂(uniformFin4.map fun k ↦ (xorLabel k, H₁ k)) = 1 := by
      rw [integral_map Measurable.of_discrete.aemeasurable
          (measurable_linearProbeCritic_uncurry fc₁).aestronglyMeasurable]
      change ∫ k : Fin 4, linearProbeCritic fc₁ (xorLabel k) (H₁ k) ∂uniformFin4 = 1
      rw [integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul, uniformFin4_real, Fin.sum_univ_four, H₁, curved_hidden1, xorLabel,
        linearProbeCritic_eq_eval, fc₁, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      norm_num
    have hE2 : ∫ z, Real.exp (Function.uncurry (linearProbeCritic fc₁) z)
        ∂((uniformFin4.map xorLabel).prod (uniformFin4.map H₁)) =
        2⁻¹ * (Real.exp 1 + Real.exp (-1)) := by
      have h := prod_map_eval_exp_eq uniformFin4 xorLabel H₁
        (linearProbeCritic fc₁) uniformFin4_real
        (uniformFin4_map_xorLabel 0) (uniformFin4_map_xorLabel 1) Measurable.of_discrete
        (fun y ↦ Real.measurable_exp.comp (continuous_linearProbeCritic fc₁ y).measurable)
      change ∫ z, Real.exp (linearProbeCritic fc₁ z.1 z.2)
          ∂((uniformFin4.map xorLabel).prod (uniformFin4.map H₁)) = _
      rw [h]
      simp_rw [Fin.sum_univ_four, H₁, curved_hidden1, linearProbeCritic_eq_eval,
        fc₁, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num; ring
    change 0.2 < mineObjectiveRV xorLabel H₁ uniformFin4
      (Function.uncurry (linearProbeCritic fc₁))
    rw [mineObjectiveRV_eq Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, hE1, hE2]
    have hexp_ub : 2⁻¹ * (Real.exp 1 + Real.exp (-1)) < Real.exp 0.8 := by
      have h15 : Real.exp (1 / 5) ≤ 5 / 4 := by
        have hm := Real.add_one_le_exp (-1 / 5 : ℝ)
        rw [show (-1 / 5 : ℝ) = -(1 / 5) by ring, Real.exp_neg] at hm
        have hp : 0 < Real.exp (1 / 5) := Real.exp_pos _
        have hmul : (4 / 5 : ℝ) * Real.exp (1 / 5) ≤ 1 := by
          have : (4 / 5 : ℝ) ≤ (Real.exp (1 / 5))⁻¹ := by linarith
          calc (4 / 5 : ℝ) * Real.exp (1 / 5)
              ≤ (Real.exp (1 / 5))⁻¹ * Real.exp (1 / 5) := mul_le_mul_of_nonneg_right this hp.le
            _ = 1 := inv_mul_cancel₀ hp.ne'
        linarith
      have h1 : Real.exp 1 ≤ (5 / 4 : ℝ) ^ 5 := by
        rw [show (1 : ℝ) = (5 : ℕ) * (1 / 5) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h15 5
      have hm1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg]
        have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
        have hp : 0 < Real.exp 1 := Real.exp_pos 1
        rw [inv_lt_comm₀ hp (by norm_num)]
        linarith
      have h08 : (2.07 : ℝ) < Real.exp 0.8 := by
        have h02 : (1.2 : ℝ) < Real.exp 0.2 := by
          linarith [Real.add_one_lt_exp (by norm_num : (0.2 : ℝ) ≠ 0)]
        have hp : (1.2 : ℝ) ^ 4 < (Real.exp 0.2) ^ 4 :=
          pow_lt_pow_left₀ h02 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (0.2 : ℝ) = 0.8 by norm_num] at hp
        linarith [show (2.07 : ℝ) < (1.2 : ℝ) ^ 4 by norm_num]
      have hnum : (5 / 4 : ℝ) ^ 5 < 3.06 := by norm_num
      linarith
    have hlog_ub : Real.log (2⁻¹ * (Real.exp 1 + Real.exp (-1))) < 0.8 := by
      have hpos : 0 < 2⁻¹ * (Real.exp 1 + Real.exp (-1)) := by positivity
      calc Real.log (2⁻¹ * (Real.exp 1 + Real.exp (-1)))
          < Real.log (Real.exp 0.8) := Real.log_lt_log hpos hexp_ub
        _ = 0.8 := Real.log_exp 0.8
    linarith
  · intro fc
    have hconst : (fun k ↦ castVec rfl (annHiddenAt curvedANN relu 2 (xorInput k))) =
        fun _ ↦ (0 : Fin 1 → ℝ) := funext curved_hidden2
    change ENNReal.ofReal (mineObjectiveRV xorLabel
      (fun k ↦ castVec rfl (annHiddenAt curvedANN relu 2 (xorInput k))) uniformFin4
      (Function.uncurry (linearProbeCritic fc))) = 0
    rw [hconst]
    have hbd0 : ∀ᵐ k ∂uniformFin4, ‖(0 : Fin 1 → ℝ)‖ ≤ 0 := ae_of_all _ (fun _ ↦ by simp)
    have hle := linearProbeCritic_mine_le_mutualInfoRV (P := uniformFin4) (Y := xorLabel)
      (H := fun _ : Fin 4 ↦ (0 : Fin 1 → ℝ)) Measurable.of_discrete.aemeasurable
      measurable_const.aemeasurable hbd0 (Equiv.refl (Fin 2)) fc
    have hmi0 : mutualInfoRV xorLabel (fun _ : Fin 4 ↦ (0 : Fin 1 → ℝ)) uniformFin4 = 0 := by
      rw [mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        measurable_const.aemeasurable]
      exact indepFun_const_right xorLabel (0 : Fin 1 → ℝ)
    rw [hmi0, le_zero_iff] at hle
    exact hle

private def decayL1 : AffineLayer 1 1 :=
  ⟨Matrix.of ![![1]], 0⟩

private def decayL2 : AffineLayer 1 1 :=
  ⟨0, 0⟩

private def decayANN : NeuralNetwork.ANN :=
  ⟨1, 1, ANNChain.cons decayL1 (ANNChain.single decayL2)⟩

private def decayInput (k : Fin 4) : Fin 1 → ℝ :=
  match k with
  | 0 => ![-2]
  | 1 => ![-1]
  | 2 => ![1]
  | 3 => ![2]

private def decayLabel (k : Fin 4) : Fin 2 :=
  if k = 0 ∨ k = 3 then 1 else 0

private lemma decay_hidden1 (k : Fin 4) :
    annHiddenAt decayANN relu 1 (decayInput k) =
      match k with
      | 0 => ![0]
      | 1 => ![0]
      | 2 => ![1]
      | 3 => ![2] := by
  rw [annHiddenAt_def]
  change annChainHiddenAt (ANNChain.cons decayL1 (ANNChain.single decayL2)) relu 1
    (decayInput k) = _
  rw [annChainHiddenAt_cons_succ, annChainHiddenAt_zero, id_eq]
  ext (i : Fin 1)
  rw [multidimAct_apply, AffineLayer.eval_apply]
  fin_cases k <;> fin_cases i <;>
    simp [decayL1, decayInput, Matrix.mulVec, dotProduct, relu_def]

private lemma decay_hidden2 (k : Fin 4) :
    annHiddenAt decayANN relu 2 (decayInput k) = 0 := by
  rw [annHiddenAt_def]
  change annChainHiddenAt (ANNChain.cons decayL1 (ANNChain.single decayL2)) relu 2
    (decayInput k) = 0
  rw [annChainHiddenAt_cons_succ, annChainHiddenAt_single_one]
  ext (i : Fin 1)
  rw [AffineLayer.eval_apply]
  simp [decayL2]; rfl

private lemma uniformFin4_map_decayLabel (c : Fin 2) :
    (uniformFin4.map decayLabel).real {c} = 2⁻¹ := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton c)]
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [show decayLabel ⁻¹' {0} = {1} ∪ {2} by ext k; fin_cases k <;> simp [decayLabel],
      measure_union (by simp) (measurableSet_singleton 2)]
    simp [uniformFin4, ENNReal.toReal_add]; norm_num
  · rw [show decayLabel ⁻¹' {1} = {0} ∪ {3} by ext k; fin_cases k <;> simp [decayLabel],
      measure_union (by simp) (measurableSet_singleton 3)]
    simp [uniformFin4, ENNReal.toReal_add]; norm_num

private lemma linear_probe_decay_layer0_nonpos (fc : AffineLayer 1 2) :
    mineObjectiveRV decayLabel decayInput uniformFin4
      (Function.uncurry (linearProbeCritic fc)) ≤ 0 := by
  have hprob : IsProbabilityMeasure uniformFin4 := uniformFin4_isProb
  refine linear_probe_fin4_nonpos decayLabel decayInput fc (uniformFin4_map_decayLabel 0)
    (uniformFin4_map_decayLabel 1) ?_ ?_
  · rw [integral_map Measurable.of_discrete.aemeasurable
      (measurable_linearProbeCritic_uncurry fc).aestronglyMeasurable]
    change ∫ k : Fin 4, linearProbeCritic fc (decayLabel k) (decayInput k) ∂uniformFin4 = _
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, uniformFin4_real, Fin.sum_univ_four, decayLabel, decayInput,
      linearProbeCritic_eq_eval, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one]
    norm_num; ring
  · intro c
    simp [Fin.sum_univ_four, decayInput, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

/-- **Strict-decay curved linear-probe MI witness**: on a 2-layer ReLU `ANN` of widths `[1, 1, 1]`
mapping `![-2], ![-1], ![1], ![2]` with labels `1, 0, 0, 1`:
1. True mutual information decays strictly across layers:
   $I_P(Y; H^2) = 0 < \tfrac{1}{2}\log 2 = I_P(Y; H^1) < \log 2 = I_P(Y; H^0)$.
2. Linear-probe MINE estimates still form a strict inverted-U curve: every linear probe at layer 0
   achieves $\le 0$, some linear probe at layer 1 achieves $> 0$, and every linear probe at layer 2
   achieves `ENNReal.ofReal (mineObjectiveRV ...) = 0`. -/
theorem curved_linear_probe_strict_decay_witness :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1)
      (h0 : Φ.dimAt 0 = 1) (h1 : Φ.dimAt 1 = 1) (h2 : Φ.dimAt 2 = 1)
      (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (X : Fin 4 → (Fin 1 → ℝ)) (Y : Fin 4 → Fin 2) (fc₁ : AffineLayer 1 2),
      let X' : Fin 4 → (Fin Φ.inDim → ℝ) := fun k ↦ castVec hin (X k)
      mutualInfoRV Y (annHiddenAt Φ relu 2 ∘ X') P = 0 ∧
      mutualInfoRV Y (annHiddenAt Φ relu 1 ∘ X') P = ENNReal.ofReal (2⁻¹ * Real.log 2) ∧
      mutualInfoRV Y (annHiddenAt Φ relu 0 ∘ X') P = ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV Y (annHiddenAt Φ relu 2 ∘ X') P <
        mutualInfoRV Y (annHiddenAt Φ relu 1 ∘ X') P ∧
      mutualInfoRV Y (annHiddenAt Φ relu 1 ∘ X') P <
        mutualInfoRV Y (annHiddenAt Φ relu 0 ∘ X') P ∧
      (∀ fc : AffineLayer 1 2,
        mineObjectiveRV Y (fun k ↦ castVec h0.symm (annHiddenAt Φ relu 0 (X' k))) P
          (Function.uncurry (linearProbeCritic fc)) ≤ 0) ∧
      (0 < mineObjectiveRV Y (fun k ↦ castVec h1.symm (annHiddenAt Φ relu 1 (X' k))) P
          (Function.uncurry (linearProbeCritic fc₁))) ∧
      (∀ fc : AffineLayer 1 2,
        ENNReal.ofReal (mineObjectiveRV Y (fun k ↦ castVec h2.symm (annHiddenAt Φ relu 2 (X' k))) P
          (Function.uncurry (linearProbeCritic fc))) = 0) := by
  have hprob : IsProbabilityMeasure uniformFin4 := uniformFin4_isProb
  let fc₁ : AffineLayer 1 2 := ⟨Matrix.of ![![(-1 : ℝ) / 4], ![(1 : ℝ) / 4]], 0⟩
  refine ⟨decayANN, rfl, rfl, rfl, rfl,
    uniformFin4, uniformFin4_isProb, decayInput, decayLabel, fc₁, ?_⟩
  intro X'
  have hX' : X' = decayInput := rfl
  simp only [hX']
  have hmi2 :
      mutualInfoRV decayLabel (annHiddenAt decayANN relu 2 ∘ decayInput) uniformFin4 = 0 := by
    have hconst : (annHiddenAt decayANN relu 2 ∘ decayInput) =
        fun _ ↦ (0 : Fin (decayANN.dimAt 2) → ℝ) := funext decay_hidden2
    rw [hconst, mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      measurable_const.aemeasurable]
    exact indepFun_const_right decayLabel (0 : Fin (decayANN.dimAt 2) → ℝ)
  have hentY : shannonEntropyRVReal decayLabel uniformFin4 = Real.log 2 := by
    simp only [shannonEntropyRVReal_def, shannonEntropyReal_def, Fin.sum_univ_two,
      uniformFin4_map_decayLabel, Real.negMulLog, Real.log_inv]
    ring
  have hmi0 :
      mutualInfoRV decayLabel (annHiddenAt decayANN relu 0 ∘ decayInput) uniformFin4 =
        ENNReal.ofReal (Real.log 2) := by
    change mutualInfoRV decayLabel decayInput uniformFin4 = ENNReal.ofReal (Real.log 2)
    let g0 : (Fin 1 → ℝ) → Fin 2 := fun x ↦ if x 0 = -2 ∨ x 0 = 2 then 1 else 0
    have hg0 : Measurable g0 := Measurable.ite
      (((measurableSet_singleton (-2 : ℝ)).preimage (continuous_apply 0).measurable).union
        ((measurableSet_singleton (2 : ℝ)).preimage (continuous_apply 0).measurable))
      measurable_const measurable_const
    have hdet0 : decayLabel =ᵐ[uniformFin4] g0 ∘ decayInput := ae_of_all _ fun k ↦ by
      fin_cases k <;> simp [g0, decayLabel, decayInput] <;> norm_num
    rw [ann_label_information_path_det Measurable.of_discrete.aemeasurable hg0 hdet0,
      shannonEntropyRV_def, shannonEntropy_eq_ofReal_shannonEntropyReal,
      ← shannonEntropyRVReal_def, hentY]
  have hmi1 :
      mutualInfoRV decayLabel (annHiddenAt decayANN relu 1 ∘ decayInput) uniformFin4 =
        ENNReal.ofReal (2⁻¹ * Real.log 2) := by
    let H₁ : Fin 4 → (Fin 1 → ℝ) := fun k ↦ annHiddenAt decayANN relu 1 (decayInput k)
    change mutualInfoRV decayLabel H₁ uniformFin4 = ENNReal.ofReal (2⁻¹ * Real.log 2)
    let q1 : (Fin 1 → ℝ) → Fin 3 := fun h ↦ if h 0 = 0 then 0 else if h 0 = 1 then 1 else 2
    have hq1 : Measurable q1 := Measurable.ite
      ((measurableSet_singleton (0 : ℝ)).preimage (continuous_apply 0).measurable)
      measurable_const
      (Measurable.ite
        ((measurableSet_singleton (1 : ℝ)).preimage (continuous_apply 0).measurable)
        measurable_const measurable_const)
    let r1 : Fin 3 → (Fin 1 → ℝ) := fun j ↦
      match j with
      | 0 => ![0]
      | 1 => ![1]
      | 2 => ![2]
    let Z₁ : Fin 4 → Fin 3 := q1 ∘ H₁
    have hZ1 : ∀ k : Fin 4, Z₁ k =
        match k with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 := fun k ↦ by
      have h1 : H₁ k = match k with | 0 => ![0] | 1 => ![0] | 2 => ![1] | 3 => ![2] :=
        decay_hidden1 k
      rw [show Z₁ k = q1 (H₁ k) from rfl, h1]
      obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
      · simp [q1]
      · simp [q1]
      · simp [q1]
      · simp [q1]
    have hrq : r1 ∘ Z₁ = H₁ := by
      ext k i
      have h1 : H₁ k = match k with | 0 => ![0] | 1 => ![0] | 2 => ![1] | 3 => ![2] :=
        decay_hidden1 k
      rw [Function.comp_apply, hZ1, h1]
      fin_cases k <;> fin_cases i <;> rfl
    have hmi1_eq : mutualInfoRV decayLabel H₁ uniformFin4 =
        mutualInfoRV decayLabel Z₁ uniformFin4 := by
      refine le_antisymm ?_ ?_
      · have hle := mutualInfoRV_comp_le (P := uniformFin4) (X := decayLabel) (Y := Z₁)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          (f := id) (g := r1) measurable_id Measurable.of_discrete
        simpa [hrq] using hle
      · exact mutualInfoRV_comp_le (P := uniformFin4) (X := decayLabel) (Y := H₁)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          (f := id) (g := q1) measurable_id hq1
    have hZ1_real : ∀ z : Fin 3, (uniformFin4.map Z₁).real {z} =
        if z = 0 then 2⁻¹ else 4⁻¹ := fun z ↦ by
      rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
      obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by fin_cases z <;> simp
      · rw [show Z₁ ⁻¹' {0} = {0} ∪ {1} by ext k; fin_cases k <;> simp [hZ1],
          measure_union (by simp) (measurableSet_singleton 1)]
        simp [uniformFin4, ENNReal.toReal_add]; norm_num
      · rw [show Z₁ ⁻¹' {1} = {2} by ext k; fin_cases k <;> simp [hZ1]]; simp [uniformFin4]
      · rw [show Z₁ ⁻¹' {2} = {3} by ext k; fin_cases k <;> simp [hZ1]]; simp [uniformFin4]
    have hρ_real : ∀ (y : Fin 2) (z : Fin 3),
        (uniformFin4.map fun k ↦ (decayLabel k, Z₁ k)).real {(y, z)} =
          if (y = 0 ∧ z = 0) ∨ (y = 1 ∧ z = 0) ∨ (y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = 2)
          then 4⁻¹ else 0 := fun y z ↦ by
      rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (y, z))]
      obtain rfl | rfl : y = 0 ∨ y = 1 := by fin_cases y <;> simp
      · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by fin_cases z <;> simp
        · rw [show (fun k ↦ (decayLabel k, Z₁ k)) ⁻¹' {(0, 0)} = {1} by
            ext k; fin_cases k <;> simp [decayLabel, hZ1]]; simp [uniformFin4]
        · rw [show (fun k ↦ (decayLabel k, Z₁ k)) ⁻¹' {(0, 1)} = {2} by
            ext k; fin_cases k <;> simp [decayLabel, hZ1]]; simp [uniformFin4]
        · rw [show (fun k ↦ (decayLabel k, Z₁ k)) ⁻¹' {(0, 2)} = ∅ by
            ext k; fin_cases k <;> simp [decayLabel, hZ1]]; simp
      · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by fin_cases z <;> simp
        · rw [show (fun k ↦ (decayLabel k, Z₁ k)) ⁻¹' {(1, 0)} = {0} by
            ext k; fin_cases k <;> simp [decayLabel, hZ1]]; simp [uniformFin4]
        · rw [show (fun k ↦ (decayLabel k, Z₁ k)) ⁻¹' {(1, 1)} = ∅ by
            ext k; fin_cases k <;> simp [decayLabel, hZ1]]; simp
        · rw [show (fun k ↦ (decayLabel k, Z₁ k)) ⁻¹' {(1, 2)} = {3} by
            ext k; fin_cases k <;> simp [decayLabel, hZ1]]; simp [uniformFin4]
    have hcond : condEntropyRVReal decayLabel Z₁ uniformFin4 = 2⁻¹ * Real.log 2 := by
      rw [condEntropyRVReal_def, condEntropyReal_def,
        Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]
      simp_rw [Fin.sum_univ_three, Fin.sum_univ_two, hZ1_real, hρ_real]
      norm_num; ring
    have htoReal : (mutualInfoRV decayLabel Z₁ uniformFin4).toReal = 2⁻¹ * Real.log 2 := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable, hentY, hcond]
      ring
    have hne_top : mutualInfoRV decayLabel Z₁ uniformFin4 ≠ ∞ :=
      mutualInfoRV_ne_top_of_fintype _ _ _
    rw [hmi1_eq, ← ENNReal.ofReal_toReal hne_top, htoReal]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt21 : mutualInfoRV decayLabel (annHiddenAt decayANN relu 2 ∘ decayInput) uniformFin4 <
      mutualInfoRV decayLabel (annHiddenAt decayANN relu 1 ∘ decayInput) uniformFin4 := by
    rw [hmi2, hmi1, ENNReal.ofReal_pos]
    positivity
  have hlt10 : mutualInfoRV decayLabel (annHiddenAt decayANN relu 1 ∘ decayInput) uniformFin4 <
      mutualInfoRV decayLabel (annHiddenAt decayANN relu 0 ∘ decayInput) uniformFin4 := by
    rw [hmi1, hmi0, ENNReal.ofReal_lt_ofReal_iff hlog2_pos]
    linarith
  refine ⟨hmi2, hmi1, hmi0, hlt21, hlt10, ?_, ?_, ?_⟩
  · intro fc
    change mineObjectiveRV decayLabel decayInput uniformFin4
      (Function.uncurry (linearProbeCritic fc)) ≤ 0
    exact linear_probe_decay_layer0_nonpos fc
  · let H₁ : Fin 4 → (Fin 1 → ℝ) := fun k ↦ annHiddenAt decayANN relu 1 (decayInput k)
    have hE1 : ∫ z, Function.uncurry (linearProbeCritic fc₁) z
        ∂(uniformFin4.map fun k ↦ (decayLabel k, H₁ k)) = 1 / 16 := by
      rw [integral_map Measurable.of_discrete.aemeasurable
        (measurable_linearProbeCritic_uncurry fc₁).aestronglyMeasurable]
      change ∫ k : Fin 4, linearProbeCritic fc₁ (decayLabel k) (H₁ k) ∂uniformFin4 = 1 / 16
      rw [integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul, uniformFin4_real, Fin.sum_univ_four, H₁, decay_hidden1, decayLabel,
        linearProbeCritic_eq_eval, fc₁, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one]
      norm_num
    have hE2 : ∫ z, Real.exp (Function.uncurry (linearProbeCritic fc₁) z)
        ∂((uniformFin4.map decayLabel).prod (uniformFin4.map H₁)) =
        8⁻¹ * (4 + Real.exp (1 / 4) + Real.exp (-1 / 4) +
          Real.exp (1 / 2) + Real.exp (-1 / 2)) := by
      have h := prod_map_eval_exp_eq uniformFin4 decayLabel H₁ (linearProbeCritic fc₁)
        uniformFin4_real (uniformFin4_map_decayLabel 0) (uniformFin4_map_decayLabel 1)
        Measurable.of_discrete
        (fun y ↦ Real.measurable_exp.comp (continuous_linearProbeCritic fc₁ y).measurable)
      change ∫ z, Real.exp (linearProbeCritic fc₁ z.1 z.2)
          ∂((uniformFin4.map decayLabel).prod (uniformFin4.map H₁)) = _
      rw [h]
      simp_rw [Fin.sum_univ_four, H₁, decay_hidden1, linearProbeCritic_eq_eval,
        fc₁, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      norm_num; ring
    change 0 < mineObjectiveRV decayLabel H₁ uniformFin4
      (Function.uncurry (linearProbeCritic fc₁))
    rw [mineObjectiveRV_eq Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, hE1, hE2]
    have h16_le : Real.exp (1 / 16) ≤ 16 / 15 := by
      have hm := Real.add_one_le_exp (-1 / 16 : ℝ)
      rw [show (-1 / 16 : ℝ) = -(1 / 16) by ring, Real.exp_neg] at hm
      have hp : 0 < Real.exp (1 / 16) := Real.exp_pos _
      have hmul : (15 / 16 : ℝ) * Real.exp (1 / 16) ≤ 1 := by
        have : (15 / 16 : ℝ) ≤ (Real.exp (1 / 16))⁻¹ := by linarith
        calc (15 / 16 : ℝ) * Real.exp (1 / 16)
            ≤ (Real.exp (1 / 16))⁻¹ * Real.exp (1 / 16) := mul_le_mul_of_nonneg_right this hp.le
          _ = 1 := inv_mul_cancel₀ hp.ne'
      linarith
    have h_q : Real.exp (1 / 4) ≤ (16 / 15 : ℝ) ^ 4 := by
      rw [show (1 / 4 : ℝ) = (4 : ℕ) * (1 / 16) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h16_le 4
    have h_h : Real.exp (1 / 2) ≤ (16 / 15 : ℝ) ^ 8 := by
      rw [show (1 / 2 : ℝ) = (8 : ℕ) * (1 / 16) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h16_le 8
    have h_nq : Real.exp (-1 / 4) < 4 / 5 := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg]
      have hgt : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have h_nh : Real.exp (-1 / 2) < 2 / 3 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
      have hgt : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have h16_gt : (17 / 16 : ℝ) < Real.exp (1 / 16) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 16 : ℝ) ≠ 0)]
    have hexp_ub : 8⁻¹ * (4 + Real.exp (1 / 4) + Real.exp (-1 / 4) + Real.exp (1 / 2) +
        Real.exp (-1 / 2)) < Real.exp (1 / 16) := by
      have hnum : (8⁻¹ : ℝ) * (4 + (16 / 15) ^ 4 + 4 / 5 + (16 / 15) ^ 8 + 2 / 3) < 17 / 16 := by
        norm_num
      linarith
    have hlog_ub : Real.log (8⁻¹ * (4 + Real.exp (1 / 4) + Real.exp (-1 / 4) + Real.exp (1 / 2) +
        Real.exp (-1 / 2))) < 1 / 16 := by
      have hpos : 0 < 8⁻¹ * (4 + Real.exp (1 / 4) + Real.exp (-1 / 4) + Real.exp (1 / 2) +
          Real.exp (-1 / 2)) := by positivity
      calc Real.log (8⁻¹ * (4 + Real.exp (1 / 4) + Real.exp (-1 / 4) + Real.exp (1 / 2) +
            Real.exp (-1 / 2)))
          < Real.log (Real.exp (1 / 16)) := Real.log_lt_log hpos hexp_ub
        _ = 1 / 16 := Real.log_exp (1 / 16)
    linarith
  · intro fc
    have hconst : (fun k ↦ castVec rfl (annHiddenAt decayANN relu 2 (decayInput k))) =
        fun _ ↦ (0 : Fin 1 → ℝ) := funext decay_hidden2
    change ENNReal.ofReal (mineObjectiveRV decayLabel
      (fun k ↦ castVec rfl (annHiddenAt decayANN relu 2 (decayInput k))) uniformFin4
      (Function.uncurry (linearProbeCritic fc))) = 0
    rw [hconst]
    have hbd0 : ∀ᵐ k ∂uniformFin4, ‖(0 : Fin 1 → ℝ)‖ ≤ 0 := ae_of_all _ (fun _ ↦ by simp)
    have hle := linearProbeCritic_mine_le_mutualInfoRV (P := uniformFin4) (Y := decayLabel)
      (H := fun _ : Fin 4 ↦ (0 : Fin 1 → ℝ)) Measurable.of_discrete.aemeasurable
      measurable_const.aemeasurable hbd0 (Equiv.refl (Fin 2)) fc
    have hmi0 : mutualInfoRV decayLabel (fun _ : Fin 4 ↦ (0 : Fin 1 → ℝ)) uniformFin4 = 0 := by
      rw [mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        measurable_const.aemeasurable]
      exact indepFun_const_right decayLabel (0 : Fin 1 → ℝ)
    rw [hmi0, le_zero_iff] at hle
    exact hle

end CurvedLayerwiseProbe

section NormalizedMI

variable {Ω α β : Type*} [MeasurableSpace Ω]

/-- Normalized mutual information estimate $\hat{I} / H_P(Y)$ relative to discrete label entropy
$H_P(Y)$. -/
noncomputable def normalizedMI [Fintype β] [MeasurableSpace β]
    (Y : Ω → β) (P : Measure Ω) (est : ℝ) : ℝ :=
  est / shannonEntropyRVReal Y P

/-- Definitional unfolding of `normalizedMI`. -/
lemma normalizedMI_def [Fintype β] [MeasurableSpace β]
    (Y : Ω → β) (P : Measure Ω) (est : ℝ) :
    normalizedMI Y P est = est / shannonEntropyRVReal Y P := rfl

/-- Nonnegativity of `normalizedMI` for nonnegative mutual information estimates when label
entropy is strictly positive. -/
theorem normalizedMI_nonneg_of_nonneg [Fintype β] [MeasurableSpace β]
    {P : Measure Ω} (Y : Ω → β) {est : ℝ} (hest : 0 ≤ est)
    (hpos : 0 < shannonEntropyRVReal Y P) :
    0 ≤ normalizedMI Y P est :=
  div_nonneg hest hpos.le

/-- Any mutual information lower bound `est ≤ (mutualInfoRV Y H P).toReal` yields a normalized
mutual information estimate of at most `1` when label entropy is strictly positive. -/
theorem normalizedMI_le_one_of_le_mutualInfo [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → α} (hY : AEMeasurable Y P) (hH : AEMeasurable H P)
    {est : ℝ} (hest : est ≤ (mutualInfoRV Y H P).toReal)
    (hpos : 0 < shannonEntropyRVReal Y P) :
    normalizedMI Y P est ≤ 1 := by
  rw [normalizedMI_def]
  have hmi_le_ent : mutualInfoRV Y H P ≤ shannonEntropyRV Y P :=
    mutualInfoRV_le_shannonEntropyRV_of_fintype_left hY hH
  have hent_eq : shannonEntropyRV Y P = ENNReal.ofReal (shannonEntropyRVReal Y P) := by
    rw [shannonEntropyRV_def, shannonEntropy_eq_ofReal_shannonEntropyReal, shannonEntropyRVReal_def]
  have hmi_le_real : (mutualInfoRV Y H P).toReal ≤ shannonEntropyRVReal Y P := by
    have h1 := ENNReal.toReal_mono (hent_eq ▸ ENNReal.ofReal_ne_top) hmi_le_ent
    rwa [hent_eq, ENNReal.toReal_ofReal hpos.le] at h1
  exact (div_le_one hpos).2 (hest.trans hmi_le_real)

/-- When the discrete label `Y` is determined by `H` (`Y =ᵐ[P] g ∘ H`) and has strictly positive
Shannon entropy, the normalized true mutual information equals `1`. -/
theorem normalizedMI_det_eq_one [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → α} {g : α → β} (hH : AEMeasurable H P) (hg : Measurable g)
    (hY : Y =ᵐ[P] g ∘ H) (hpos : 0 < shannonEntropyRVReal Y P) :
    normalizedMI Y P (mutualInfoRV Y H P).toReal = 1 := by
  have hYa : AEMeasurable Y P := (hg.comp_aemeasurable hH).congr hY.symm
  rw [normalizedMI_def, mutualInfoRV_comm hYa hH,
    toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal hH hg hY, div_self hpos.ne']

end NormalizedMI

end Papers.arxiv_2312_10019
