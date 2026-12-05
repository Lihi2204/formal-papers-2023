module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching Pui Wan, Tung Li, and Jason Min Wang,
   "RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research",
   arXiv:2303.13117 (v1), https://arxiv.org/abs/2303.13117v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Refactored Attention Model Architecture, Parallel Decoding, and Cached-Encoder Calculus

Formalizes the neural combinatorial optimization architectures and algorithmic equivalences of
RLOR (`arXiv:2303.13117v1`): masked softmax distributions and feasible-action `PMF`s, scaled and
$C \tanh$-clipped compatibility scores with anti-collapse exploration bounds, multi-head attention
with residual MHA encoders and exact $S_n$-equivariance, the refactored Backbone–Actor–Critic
architecture with precomputed K/V caching, dynamic node-feature updates, and batched matrix-matrix
parallel multi-query decoding, Pointer Network four-gate LSTM and Bahdanau attention recurrence,
rollout log-likelihood factorization, multivariable Fréchet chain-rule backpropagation for cached
encoders, detached-encoder zero-gradient obstruction, and a concrete non-degenerate instantiation
on $n = 4$ nodes with $d_{\mathrm{model}} = 2$.

## Main declarations

- `Papers.arxiv_2303_13117.maskedSoftmax`, `Papers.arxiv_2303_13117.maskedSoftmaxPMF`,
  `Papers.arxiv_2303_13117.sum_maskedSoftmax_eq_one`,
  `Papers.arxiv_2303_13117.maskedSoftmax_const_false`,
  `Papers.arxiv_2303_13117.maskedSoftmax_comp_perm`: masked softmax weights and feasible-action
  `PMF`.
- `Papers.arxiv_2303_13117.scaledDotScore`, `Papers.arxiv_2303_13117.clippedDotScore`,
  `Papers.arxiv_2303_13117.abs_clippedDotScore_lt`,
  `Papers.arxiv_2303_13117.exp_neg_two_mul_lt_maskedSoftmax_clipped_div`,
  `Papers.arxiv_2303_13117.exp_neg_two_mul_div_card_lt_maskedSoftmax_clipped`: compatibility
  clipping and
  anti-collapse exploration probability bounds.
- `Papers.arxiv_2303_13117.AttentionHeadWeights`,
  `Papers.arxiv_2303_13117.MultiHeadAttentionWeights`,
  `Papers.arxiv_2303_13117.singleHeadAttention`,
  `Papers.arxiv_2303_13117.singleHeadAttention_mem_convexHull`,
  `Papers.arxiv_2303_13117.MHALayerWeights`, `Papers.arxiv_2303_13117.mhaLayerEval`,
  `Papers.arxiv_2303_13117.mhaEncoderEval`,
  `Papers.arxiv_2303_13117.multiHeadSelfAttention_comp_perm`,
  `Papers.arxiv_2303_13117.mhaEncoderEval_comp_perm`,
  `Papers.arxiv_2303_13117.graphMeanEmbed_comp_perm`: multi-head attention, residual encoder, and
  $S_n$-equivariance.
- `Papers.arxiv_2303_13117.AttentionDecoderWeights`,
  `Papers.arxiv_2303_13117.PrecomputedDecoderKV`,
  `Papers.arxiv_2303_13117.DynamicNodeProjWeights`,
  `Papers.arxiv_2303_13117.RefactoredAttentionWeights`,
  `Papers.arxiv_2303_13117.decoderProbs_eq_fromPrecomputedKV`,
  `Papers.arxiv_2303_13117.parallelDecodeGlimpse_eq_single`,
  `Papers.arxiv_2303_13117.parallelDecodeProbs_eq_single`,
  `Papers.arxiv_2303_13117.parallelDecodeCritic_eq_single`:
  Backbone–Actor–Critic architecture, K/V caching, dynamic projections, and parallel decoding.
- `Papers.arxiv_2303_13117.LSTMCellWeights`, `Papers.arxiv_2303_13117.lstmCellEval`,
  `Papers.arxiv_2303_13117.BahdanauAttentionWeights`,
  `Papers.arxiv_2303_13117.pointerDecoderStep`,
  `Papers.arxiv_2303_13117.stepSeqRolloutProb`, `Papers.arxiv_2303_13117.stepSeqRolloutLogProb`,
  `Papers.arxiv_2303_13117.stepSeqRolloutLogProb_eq_log_stepSeqRolloutProb`,
  `Papers.arxiv_2303_13117.hasFDerivAt_cachedEncoderRolloutLoss`,
  `Papers.arxiv_2303_13117.fderiv_cachedEncoderRolloutLoss_eq_sum_recomputed`,
  `Papers.arxiv_2303_13117.hasFDerivAt_detachedEncoderRolloutLoss`,
  `Papers.arxiv_2303_13117.exists_cached_vs_detached_fderiv_ne`,
  `Papers.arxiv_2303_13117.exampleRefactoredWeights`: Pointer Network recurrence, cached-encoder
  chain rule,
  detached-encoder obstruction, and $n = 4$, $d_{\mathrm{model}} = 2$ instantiation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.13117v1`):
-  and :
  `Papers.arxiv_2303_13117.RefactoredAttentionWeights`,
  `Papers.arxiv_2303_13117.backboneEncode`, `Papers.arxiv_2303_13117.actorDist`,
  `Papers.arxiv_2303_13117.actorPMF`,
  `Papers.arxiv_2303_13117.criticEval`, `Papers.arxiv_2303_13117.refactoredStepForward`.
- : `Papers.arxiv_2303_13117.exists_lstmCellEval_ne_of_state_ne`,
  `Papers.arxiv_2303_13117.detachedEncoderRolloutLoss`,
  `Papers.arxiv_2303_13117.hasFDerivAt_detachedEncoderRolloutLoss`,
  `Papers.arxiv_2303_13117.exists_cached_vs_detached_fderiv_ne`.
-  and :
  `Papers.arxiv_2303_13117.cachedEncoderRolloutLoss`,
  `Papers.arxiv_2303_13117.recomputedEncoderRolloutLoss`,
  `Papers.arxiv_2303_13117.encoderSavingRatio`,
  `Papers.arxiv_2303_13117.cachedEncoderRolloutLoss_eq_recomputed`,
  `Papers.arxiv_2303_13117.hasFDerivAt_cachedEncoderRolloutLoss`,
  `Papers.arxiv_2303_13117.fderiv_cachedEncoderRolloutLoss_eq_sum_recomputed`,
  `Papers.arxiv_2303_13117.parallelDecodeGlimpse_eq_single`,
  `Papers.arxiv_2303_13117.parallelDecodeProbs_eq_single`.
- : `Papers.arxiv_2303_13117.LSTMCellWeights`,
  `Papers.arxiv_2303_13117.lstmCellEval`,
  `Papers.arxiv_2303_13117.BahdanauAttentionWeights`, `Papers.arxiv_2303_13117.bahdanauScore`,
  `Papers.arxiv_2303_13117.bahdanauClippedScore`, `Papers.arxiv_2303_13117.pointerDecoderStep`,
  `Papers.arxiv_2303_13117.stepSeqRolloutProb`, `Papers.arxiv_2303_13117.stepSeqRolloutLogProb`,
  `Papers.arxiv_2303_13117.stepSeqRolloutLogProb_eq_log_stepSeqRolloutProb`.
- : `Papers.arxiv_2303_13117.maskedSoftmax`,
  `Papers.arxiv_2303_13117.maskedSoftmaxPMF`,
  `Papers.arxiv_2303_13117.scaledDotScore`, `Papers.arxiv_2303_13117.clippedDotScore`,
  `Papers.arxiv_2303_13117.AttentionHeadWeights`,
  `Papers.arxiv_2303_13117.MultiHeadAttentionWeights`,
  `Papers.arxiv_2303_13117.singleHeadAttention`, `Papers.arxiv_2303_13117.multiHeadAttention`,
  `Papers.arxiv_2303_13117.multiHeadAttentionProj`, `Papers.arxiv_2303_13117.MHALayerWeights`,
  `Papers.arxiv_2303_13117.mhaLayerEval`, `Papers.arxiv_2303_13117.mhaEncoderEval`,
  `Papers.arxiv_2303_13117.graphMeanEmbed`,
  `Papers.arxiv_2303_13117.AttentionDecoderWeights`,
  `Papers.arxiv_2303_13117.PrecomputedDecoderKV`,
  `Papers.arxiv_2303_13117.DynamicNodeProjWeights`.

## Formalization Notes

- In  (`AttentionScore`, `AttentionScore_clip`), masked nodes are
  assigned $-\infty$ before `Softmax`; `Papers.arxiv_2303_13117.maskedSoftmax` maps masked indices
  directly to
  `0` and requires `∃ l, mask l = false` to normalize to `1`
  (`Papers.arxiv_2303_13117.maskedSoftmaxPMF`).
- In  and , $C \tanh(\cdot)$ clips
  logits strictly into $(-C, C) \subset [-C, C]$ when $C > 0$
  (`Papers.arxiv_2303_13117.clippedDotScore_mem_Ioo`).
- Rollout log-likelihood factorization $\log p_\theta(\pi \mid s) = \sum_t \log p_{t, \pi_t}$
  requires `∀ t, 0 < p t (π t)` (automatic along feasible rollouts `∀ t, mask t (π t) = false`).
-/

@[expose] public section

namespace Papers.arxiv_2303_13117

noncomputable section

open scoped BigOperators ENNReal

/-! ### 1. Masked Softmax and Feasible-Action Probability Mass Functions -/

section MaskedSoftmax
variable {n : ℕ}

/-- Masked softmax probability weight on `Fin n`: forbidden indices (`mask j = true`) receive `0`
($\exp(-\infty)$), while permitted indices (`mask j = false`) receive
$\exp(u_j) / \sum_{l : \neg \mathrm{mask}(l)} \exp(u_l)$. -/
def maskedSoftmax (mask : Fin n → Bool) (u : Fin n → ℝ) (j : Fin n) : ℝ :=
  if mask j then 0
  else Real.exp (u j) / ∑ l ∈ Finset.univ.filter (fun l ↦ !mask l), Real.exp (u l)

lemma maskedSoftmax_def (mask : Fin n → Bool) (u : Fin n → ℝ) (j : Fin n) :
    maskedSoftmax mask u j = if mask j then 0
      else Real.exp (u j) / ∑ l ∈ Finset.univ.filter (fun l ↦ !mask l), Real.exp (u l) := rfl

/-- Forbidden actions (`mask j = true`) receive zero `maskedSoftmax` probability. -/
@[simp, grind =] theorem maskedSoftmax_eq_zero_of_mask {mask : Fin n → Bool} (u : Fin n → ℝ)
    {j : Fin n} (hj : mask j = true) : maskedSoftmax mask u j = 0 := by simp [maskedSoftmax, hj]

@[simp, grind =] lemma maskedSoftmax_of_not_mask {mask : Fin n → Bool} (u : Fin n → ℝ) {j : Fin n}
    (hj : mask j = false) : maskedSoftmax mask u j =
      Real.exp (u j) / ∑ l ∈ Finset.univ.filter (fun l ↦ !mask l), Real.exp (u l) := by
  simp [maskedSoftmax, hj]

/-- Every `maskedSoftmax` weight is nonnegative. -/
theorem maskedSoftmax_nonneg (mask : Fin n → Bool) (u : Fin n → ℝ) (j : Fin n) :
    0 ≤ maskedSoftmax mask u j := by
  rw [maskedSoftmax_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Every feasible unmasked action (`mask j = false`) receives strictly positive probability. -/
theorem maskedSoftmax_pos_of_not_mask {mask : Fin n → Bool} (u : Fin n → ℝ) {j : Fin n}
    (hj : mask j = false) : 0 < maskedSoftmax mask u j := by
  rw [maskedSoftmax_of_not_mask u hj]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hj]⟩⟩)

/-- `maskedSoftmax mask u j` vanishes if and only if action `j` is masked (`mask j = true`). -/
theorem maskedSoftmax_eq_zero_iff (mask : Fin n → Bool) (u : Fin n → ℝ) (j : Fin n) :
    maskedSoftmax mask u j = 0 ↔ mask j = true := by
  cases hmj : mask j
  · exact ⟨fun h0 ↦ absurd h0 (maskedSoftmax_pos_of_not_mask u hmj).ne', fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ maskedSoftmax_eq_zero_of_mask u hmj⟩

/-- `maskedSoftmax mask u j` is strictly positive if and only if `mask j = false`. -/
theorem maskedSoftmax_pos_iff (mask : Fin n → Bool) (u : Fin n → ℝ) (j : Fin n) :
    0 < maskedSoftmax mask u j ↔ mask j = false := by
  cases hmj : mask j
  · exact ⟨fun _ ↦ rfl, fun _ ↦ maskedSoftmax_pos_of_not_mask u hmj⟩
  · simp [hmj]

/-- Every `maskedSoftmax` weight is at most `1`. -/
theorem maskedSoftmax_le_one (mask : Fin n → Bool) (u : Fin n → ℝ) (j : Fin n) :
    maskedSoftmax mask u j ≤ 1 := by
  cases hmj : mask j
  · rw [maskedSoftmax_of_not_mask u hmj]
    have hj_mem : j ∈ Finset.univ.filter (fun l ↦ !mask l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hmj]⟩
    exact (div_le_one (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, hj_mem⟩)).mpr
      (Finset.single_le_sum (fun l _ ↦ (Real.exp_pos (u l)).le) hj_mem)
  · simp [hmj]

/-- Whenever `∃ l, mask l = false`, `maskedSoftmax` weights sum to `1` across `Fin n`. -/
theorem sum_maskedSoftmax_eq_one (mask : Fin n → Bool) (u : Fin n → ℝ)
    (h : ∃ l, mask l = false) : ∑ j : Fin n, maskedSoftmax mask u j = 1 := by
  rcases h with ⟨l₀, hl₀⟩
  set S := Finset.univ.filter (fun l : Fin n ↦ !mask l)
  have hZ : 0 < ∑ l ∈ S, Real.exp (u l) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, by simp [hl₀]⟩⟩
  have hsplit : ∑ j : Fin n, maskedSoftmax mask u j =
      ∑ j ∈ S, Real.exp (u j) / ∑ l ∈ S, Real.exp (u l) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ !mask l)]
    have hfalse : ∑ j ∈ Finset.univ.filter (fun l : Fin n ↦ ¬(!mask l) = true),
        maskedSoftmax mask u j = 0 := Finset.sum_eq_zero fun j hj ↦
      maskedSoftmax_eq_zero_of_mask u (by simpa using (Finset.mem_filter.mp hj).2)
    rw [hfalse, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦
      maskedSoftmax_of_not_mask u (by simpa [S] using (Finset.mem_filter.mp hj).2)
  rw [hsplit, ← Finset.sum_div, div_self hZ.ne']

/-- When all nodes are masked (`∀ l, mask l = true`), `maskedSoftmax` weights sum to `0`. -/
theorem sum_maskedSoftmax_eq_zero_of_forall_mask {mask : Fin n → Bool} (u : Fin n → ℝ)
    (h : ∀ l, mask l = true) : ∑ j : Fin n, maskedSoftmax mask u j = 0 :=
  Finset.sum_eq_zero fun j _ ↦ maskedSoftmax_eq_zero_of_mask u (h j)

/-- Ratio of `maskedSoftmax` probabilities on two unmasked actions equals $\exp(u_i - u_j)$. -/
theorem maskedSoftmax_div_maskedSoftmax {mask : Fin n → Bool} (u : Fin n → ℝ) {i j : Fin n}
    (hi : mask i = false) (hj : mask j = false) :
    maskedSoftmax mask u i / maskedSoftmax mask u j = Real.exp (u i - u j) := by
  have hZ : 0 < ∑ l ∈ Finset.univ.filter (fun l ↦ !mask l), Real.exp (u l) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩⟩
  rw [maskedSoftmax_of_not_mask u hi, maskedSoftmax_of_not_mask u hj,
    div_div_div_cancel_right₀ hZ.ne', ← Real.exp_sub]

@[simp] lemma maskedSoftmax_add_const_apply (mask : Fin n → Bool) (u : Fin n → ℝ) (c : ℝ)
    (j : Fin n) : maskedSoftmax mask (fun l ↦ u l + c) j = maskedSoftmax mask u j := by
  cases hmj : mask j
  · simp only [maskedSoftmax_of_not_mask _ hmj, Real.exp_add, ← Finset.sum_mul,
      mul_div_mul_right _ _ (Real.exp_pos c).ne']
  · simp [hmj]

/-- Additive shift invariance of `maskedSoftmax`. -/
theorem maskedSoftmax_add_const (mask : Fin n → Bool) (u : Fin n → ℝ) (c : ℝ) :
    maskedSoftmax mask (fun l ↦ u l + c) = maskedSoftmax mask u :=
  funext (maskedSoftmax_add_const_apply mask u c)

/-- Unmasked `maskedSoftmax` reduces pointwise to `ProbabilityTheory.gibbsWeight 1`. -/
@[grind =] theorem maskedSoftmax_const_false_apply (u : Fin n → ℝ) (j : Fin n) :
    maskedSoftmax (fun _ ↦ false) u j = ProbabilityTheory.gibbsWeight 1 u j := by
  rw [maskedSoftmax_def, ProbabilityTheory.gibbsWeight_def]; simp

/-- Function-level unmasked reduction `maskedSoftmax (fun _ ↦ false) u = gibbsWeight 1 u`. -/
theorem maskedSoftmax_const_false (u : Fin n → ℝ) :
    maskedSoftmax (fun _ ↦ false) u = ProbabilityTheory.gibbsWeight 1 u :=
  funext (maskedSoftmax_const_false_apply u)

/-- Permutation equivariance of `maskedSoftmax` under `σ : Equiv.Perm (Fin n)`. -/
@[simp, grind =] theorem maskedSoftmax_comp_perm (mask : Fin n → Bool) (u : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    maskedSoftmax (mask ∘ σ) (u ∘ σ) i = maskedSoftmax mask u (σ i) := by
  rw [maskedSoftmax_def, maskedSoftmax_def]; simp only [Function.comp_apply]
  split_ifs
  · rfl
  · exact congrArg (Real.exp (u (σ i)) / ·) (Finset.sum_equiv σ (fun l ↦ by simp) fun _ _ ↦ rfl)

/-- Feasible-action `PMF (Fin n)` induced by `maskedSoftmax` given `∃ l, mask l = false`. -/
def maskedSoftmaxPMF (mask : Fin n → Bool) (u : Fin n → ℝ) (h : ∃ l, mask l = false) :
    PMF (Fin n) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (maskedSoftmax mask u j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ maskedSoftmax_nonneg mask u j,
      sum_maskedSoftmax_eq_one mask u h, ENNReal.ofReal_one])

lemma maskedSoftmaxPMF_def (mask : Fin n → Bool) (u : Fin n → ℝ) (h : ∃ l, mask l = false) :
    maskedSoftmaxPMF mask u h = PMF.ofFintype (fun j ↦ ENNReal.ofReal (maskedSoftmax mask u j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ maskedSoftmax_nonneg mask u j,
        sum_maskedSoftmax_eq_one mask u h, ENNReal.ofReal_one]) := rfl

@[simp, grind =] lemma maskedSoftmaxPMF_apply (mask : Fin n → Bool) (u : Fin n → ℝ)
    (h : ∃ l, mask l = false) (j : Fin n) :
    maskedSoftmaxPMF mask u h j = ENNReal.ofReal (maskedSoftmax mask u j) := rfl

/-- Pointwise real value of `maskedSoftmaxPMF`. -/
@[grind =] lemma toReal_maskedSoftmaxPMF_apply (mask : Fin n → Bool) (u : Fin n → ℝ)
    (h : ∃ l, mask l = false) (j : Fin n) :
    (maskedSoftmaxPMF mask u h j).toReal = maskedSoftmax mask u j :=
  ENNReal.toReal_ofReal (maskedSoftmax_nonneg mask u j)

/-- The support of `maskedSoftmaxPMF` consists precisely of the unmasked feasible nodes. -/
@[grind =] theorem mem_support_maskedSoftmaxPMF_iff (mask : Fin n → Bool) (u : Fin n → ℝ)
    (h : ∃ l, mask l = false) (j : Fin n) :
    j ∈ (maskedSoftmaxPMF mask u h).support ↔ mask j = false := by
  rw [PMF.mem_support_iff, maskedSoftmaxPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    maskedSoftmax_pos_iff]

/-- On a nonempty space with an all-false mask, `maskedSoftmaxPMF` equals `gibbsPMF 1 u`. -/
theorem maskedSoftmaxPMF_const_false [NeZero n] (u : Fin n → ℝ) :
    maskedSoftmaxPMF (fun _ ↦ false) u ⟨0, rfl⟩ = ProbabilityTheory.gibbsPMF 1 u := by
  ext j
  rw [maskedSoftmaxPMF_apply, ProbabilityTheory.gibbsPMF_apply, maskedSoftmax_const_false_apply]

end MaskedSoftmax

/-! ### 2. Scaled Dot-Product and `C * tanh`-Clipped Attention Compatibility -/

section ClippedCompatibility
variable {n d : ℕ}

private lemma strictMono_tanh : StrictMono Real.tanh := fun x y hxy ↦ by
  by_contra hle; push Not at hle
  have hx : Real.tanh x ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  have hy : Real.tanh y ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩
  have hart := Real.strictMonoOn_artanh.monotoneOn hy hx hle
  rw [Real.artanh_tanh, Real.artanh_tanh] at hart; linarith

/-- Scaled dot-product attention score $q^\top k / \sqrt{d}$ (`AttentionScore` in Appendix B.2). -/
def scaledDotScore (q k : Fin d → ℝ) : ℝ := dotProduct q k / Real.sqrt (d : ℝ)

lemma scaledDotScore_def (q k : Fin d → ℝ) :
    scaledDotScore q k = dotProduct q k / Real.sqrt (d : ℝ) := rfl

/-- Symmetry of `scaledDotScore` in query and key vectors. -/
theorem scaledDotScore_comm (q k : Fin d → ℝ) : scaledDotScore q k = scaledDotScore k q := by
  rw [scaledDotScore_def, scaledDotScore_def, dotProduct_comm]

@[simp, grind =] lemma scaledDotScore_zero_left (k : Fin d → ℝ) : scaledDotScore 0 k = 0 := by
  simp [scaledDotScore]
@[simp, grind =] lemma scaledDotScore_zero_right (q : Fin d → ℝ) : scaledDotScore q 0 = 0 := by
  simp [scaledDotScore]
@[simp, grind =] lemma scaledDotScore_neg_left (q k : Fin d → ℝ) :
    scaledDotScore (-q) k = -scaledDotScore q k := by simp [scaledDotScore, neg_div]
@[simp, grind =] lemma scaledDotScore_neg_right (q k : Fin d → ℝ) :
    scaledDotScore q (-k) = -scaledDotScore q k := by simp [scaledDotScore, neg_div]

lemma scaledDotScore_smul_left (a : ℝ) (q k : Fin d → ℝ) :
    scaledDotScore (a • q) k = a * scaledDotScore q k := by
  simp [scaledDotScore, smul_dotProduct, mul_div_assoc]

/-- Coordinate-permutation invariance of `scaledDotScore`. -/
@[simp, grind =] theorem scaledDotScore_comp_perm (q k : Fin d → ℝ) (τ : Equiv.Perm (Fin d)) :
    scaledDotScore (q ∘ τ) (k ∘ τ) = scaledDotScore q k :=
  congrArg (· / Real.sqrt (d : ℝ)) (Equiv.sum_comp τ fun i ↦ q i * k i)

/-- Clipped scaled dot-product compatibility $C \tanh(q^\top k / \sqrt{d})$ (`AttentionScore_clip`
in Appendix B.2, line 690). -/
def clippedDotScore (C : ℝ) (q k : Fin d → ℝ) : ℝ := C * Real.tanh (scaledDotScore q k)

lemma clippedDotScore_def (C : ℝ) (q k : Fin d → ℝ) :
    clippedDotScore C q k = C * Real.tanh (scaledDotScore q k) := rfl

/-- Symmetry of `clippedDotScore` in query and key vectors. -/
theorem clippedDotScore_comm (C : ℝ) (q k : Fin d → ℝ) :
    clippedDotScore C q k = clippedDotScore C k q := by
  rw [clippedDotScore_def, clippedDotScore_def, scaledDotScore_comm]

@[simp, grind =] lemma clippedDotScore_zero_left (C : ℝ) (k : Fin d → ℝ) :
    clippedDotScore C 0 k = 0 := by simp [clippedDotScore]
@[simp, grind =] lemma clippedDotScore_zero_right (C : ℝ) (q : Fin d → ℝ) :
    clippedDotScore C q 0 = 0 := by simp [clippedDotScore]

/-- Oddness of `clippedDotScore` in the query vector `q`. -/
@[simp, grind =] theorem clippedDotScore_neg_left (C : ℝ) (q k : Fin d → ℝ) :
    clippedDotScore C (-q) k = -clippedDotScore C q k := by simp [clippedDotScore]

/-- Oddness of `clippedDotScore` in the key vector `k`. -/
@[simp, grind =] theorem clippedDotScore_neg_right (C : ℝ) (q k : Fin d → ℝ) :
    clippedDotScore C q (-k) = -clippedDotScore C q k := by simp [clippedDotScore]

@[simp, grind =] lemma clippedDotScore_neg_clip (C : ℝ) (q k : Fin d → ℝ) :
    clippedDotScore (-C) q k = -clippedDotScore C q k := by simp [clippedDotScore]
@[simp, grind =] lemma clippedDotScore_comp_perm (C : ℝ) (q k : Fin d → ℝ)
    (τ : Equiv.Perm (Fin d)) : clippedDotScore C (q ∘ τ) (k ∘ τ) = clippedDotScore C q k := by
  simp [clippedDotScore]

/-- Strict logit clipping bound: for `0 < C`, `|clippedDotScore C q k| < C`. -/
theorem abs_clippedDotScore_lt {C : ℝ} (hC : 0 < C) (q k : Fin d → ℝ) :
    |clippedDotScore C q k| < C := by
  rw [clippedDotScore_def, abs_mul, abs_of_pos hC]
  exact mul_lt_of_lt_one_right hC (Real.abs_tanh_lt_one _)

/-- Lower logit clipping bound `-C < clippedDotScore C q k` for `0 < C`. -/
theorem neg_lt_clippedDotScore {C : ℝ} (hC : 0 < C) (q k : Fin d → ℝ) :
    -C < clippedDotScore C q k := (abs_lt.mp (abs_clippedDotScore_lt hC q k)).1

/-- Upper logit clipping bound `clippedDotScore C q k < C` for `0 < C`. -/
theorem clippedDotScore_lt {C : ℝ} (hC : 0 < C) (q k : Fin d → ℝ) :
    clippedDotScore C q k < C := (abs_lt.mp (abs_clippedDotScore_lt hC q k)).2

/-- For `0 < C`, `clippedDotScore C q k` lies strictly inside `Set.Ioo (-C) C`. -/
theorem clippedDotScore_mem_Ioo {C : ℝ} (hC : 0 < C) (q k : Fin d → ℝ) :
    clippedDotScore C q k ∈ Set.Ioo (-C) C :=
  ⟨neg_lt_clippedDotScore hC q k, clippedDotScore_lt hC q k⟩

/-- Closed-interval containment `clippedDotScore C q k ∈ Set.Icc (-C) C` for `0 ≤ C`. -/
theorem clippedDotScore_mem_Icc {C : ℝ} (hC : 0 ≤ C) (q k : Fin d → ℝ) :
    clippedDotScore C q k ∈ Set.Icc (-C) C := by
  rcases hC.eq_or_lt with rfl | hCpos
  · simp [clippedDotScore]
  · exact Set.Ioo_subset_Icc_self (clippedDotScore_mem_Ioo hCpos q k)

/-- Strict monotonicity of `clippedDotScore C` in `scaledDotScore` for `0 < C`. -/
theorem clippedDotScore_lt_clippedDotScore_iff {C : ℝ} (hC : 0 < C) (q₁ k₁ q₂ k₂ : Fin d → ℝ) :
    clippedDotScore C q₁ k₁ < clippedDotScore C q₂ k₂ ↔
      scaledDotScore q₁ k₁ < scaledDotScore q₂ k₂ := by
  rw [clippedDotScore_def, clippedDotScore_def, mul_lt_mul_iff_right₀ hC]
  exact strictMono_tanh.lt_iff_lt

/-- Non-strict monotonicity of `clippedDotScore C` in `scaledDotScore` for `0 < C`. -/
theorem clippedDotScore_le_clippedDotScore_iff {C : ℝ} (hC : 0 < C) (q₁ k₁ q₂ k₂ : Fin d → ℝ) :
    clippedDotScore C q₁ k₁ ≤ clippedDotScore C q₂ k₂ ↔
      scaledDotScore q₁ k₁ ≤ scaledDotScore q₂ k₂ := by
  rw [clippedDotScore_def, clippedDotScore_def, mul_le_mul_iff_right₀ hC]
  exact strictMono_tanh.le_iff_le

/-- Lower anti-collapse pairwise action-probability ratio bound under `C * tanh` logit clipping. -/
theorem exp_neg_two_mul_lt_maskedSoftmax_clipped_div {C : ℝ} (hC : 0 < C) {mask : Fin n → Bool}
    (q : Fin d → ℝ) (K : Fin n → Fin d → ℝ) {i j : Fin n} (hi : mask i = false)
    (hj : mask j = false) : Real.exp (-2 * C) <
      maskedSoftmax mask (fun l ↦ clippedDotScore C q (K l)) i /
        maskedSoftmax mask (fun l ↦ clippedDotScore C q (K l)) j := by
  rw [maskedSoftmax_div_maskedSoftmax _ hi hj, Real.exp_lt_exp]
  linarith [neg_lt_clippedDotScore hC q (K i), clippedDotScore_lt hC q (K j)]

/-- Upper anti-collapse pairwise action-probability ratio bound under `C * tanh` logit clipping. -/
theorem maskedSoftmax_clipped_div_lt_exp_two_mul {C : ℝ} (hC : 0 < C) {mask : Fin n → Bool}
    (q : Fin d → ℝ) (K : Fin n → Fin d → ℝ) {i j : Fin n} (hi : mask i = false)
    (hj : mask j = false) :
    maskedSoftmax mask (fun l ↦ clippedDotScore C q (K l)) i /
        maskedSoftmax mask (fun l ↦ clippedDotScore C q (K l)) j < Real.exp (2 * C) := by
  rw [maskedSoftmax_div_maskedSoftmax _ hi hj, Real.exp_lt_exp]
  linarith [clippedDotScore_lt hC q (K i), neg_lt_clippedDotScore hC q (K j)]

/-- Strict anti-collapse uniform exploration floor: for `0 < C` and any feasible `i`,
`maskedSoftmax` over `clippedDotScore C q (K ·)` exceeds
$\exp(-2C) / |\{l \mid \neg \mathrm{mask}(l)\}|$. -/
theorem exp_neg_two_mul_div_card_lt_maskedSoftmax_clipped {C : ℝ} (hC : 0 < C)
    {mask : Fin n → Bool} (q : Fin d → ℝ) (K : Fin n → Fin d → ℝ) {i : Fin n}
    (hi : mask i = false) :
    Real.exp (-2 * C) / ((Finset.univ.filter (fun l ↦ !mask l)).card : ℝ) <
      maskedSoftmax mask (fun l ↦ clippedDotScore C q (K l)) i := by
  set S := Finset.univ.filter (fun l : Fin n ↦ !mask l)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩⟩
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hZ_pos : 0 < ∑ l ∈ S, Real.exp (clippedDotScore C q (K l)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS
  have hZ_lt : ∑ l ∈ S, Real.exp (clippedDotScore C q (K l)) < (S.card : ℝ) * Real.exp C :=
    calc
      ∑ l ∈ S, Real.exp (clippedDotScore C q (K l))
        < ∑ _l ∈ S, Real.exp C := Finset.sum_lt_sum_of_nonempty hS fun l _ ↦
          Real.exp_lt_exp.mpr (clippedDotScore_lt hC q (K l))
      _ = (S.card : ℝ) * Real.exp C := by rw [Finset.sum_const, nsmul_eq_mul]
  have heq : Real.exp (-2 * C) / (S.card : ℝ) = Real.exp (-C) / ((S.card : ℝ) * Real.exp C) := by
    rw [← div_div, div_right_comm, ← Real.exp_sub]; ring_nf
  rw [maskedSoftmax_of_not_mask _ hi, heq]
  exact (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_clippedDotScore hC q (K i)))
    (mul_pos hcard_pos (Real.exp_pos C))).trans
    (div_lt_div_of_pos_left (Real.exp_pos _) hZ_pos hZ_lt)

end ClippedCompatibility

/-! ### 3. Multi-Head Attention, Residual MHA Encoder, and $S_n$-Equivariance -/

section MultiHeadEncoder

/-- Linear query, key, and value projection matrices `(W^Q, W^K, W^V)` of one attention head. -/
@[ext] structure AttentionHeadWeights (dIn dKey dVal : ℕ) where
  /-- Query projection matrix `W^Q ∈ ℝ^{dKey × dIn}`. -/
  wQ : Matrix (Fin dKey) (Fin dIn) ℝ
  /-- Key projection matrix `W^K ∈ ℝ^{dKey × dIn}`. -/
  wK : Matrix (Fin dKey) (Fin dIn) ℝ
  /-- Value projection matrix `W^V ∈ ℝ^{dVal × dIn}`. -/
  wV : Matrix (Fin dVal) (Fin dIn) ℝ

/-- Multi-head attention projection weights bundling `numHeads` heads and output projection `wO`. -/
@[ext] structure MultiHeadAttentionWeights (numHeads dModel dKey dVal : ℕ) where
  /-- Per-head `(W^Q, W^K, W^V)` projection matrices. -/
  heads : Fin numHeads → AttentionHeadWeights dModel dKey dVal
  /-- Output projection matrix `W^O` flattening all head outputs into `ℝ^dModel`. -/
  wO : Matrix (Fin dModel) (Fin numHeads × Fin dVal) ℝ

/-- Feature-wise affine normalization parameters `(scale, shift)` on `ℝ^d`. -/
@[ext] structure AffineNormParams (d : ℕ) where
  /-- Per-channel multiplicative scale vector `γ ∈ ℝ^d`. -/
  scale : Fin d → ℝ
  /-- Per-channel additive shift vector `β ∈ ℝ^d`. -/
  shift : Fin d → ℝ

/-- Evaluate feature-wise affine normalization on `z : Fin d → ℝ`. -/
def AffineNormParams.eval {d : ℕ} (norm : AffineNormParams d) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun c ↦ norm.scale c * z c + norm.shift c

lemma AffineNormParams.eval_def {d : ℕ} (norm : AffineNormParams d) (z : Fin d → ℝ) :
    norm.eval z = fun c ↦ norm.scale c * z c + norm.shift c := rfl
@[simp, grind =] lemma AffineNormParams.eval_apply {d : ℕ} (norm : AffineNormParams d)
    (z : Fin d → ℝ) (c : Fin d) : norm.eval z c = norm.scale c * z c + norm.shift c := rfl

/-- Parameters of a residual Multi-Head Attention encoder layer (`MHALayer` in Appendix B.2). -/
@[ext] structure MHALayerWeights (numHeads dModel dKey dVal dHidden : ℕ) where
  /-- Multi-head self-attention projection weights. -/
  attn : MultiHeadAttentionWeights numHeads dModel dKey dVal
  /-- First post-residual normalization parameters (`x₁ = Norm₁(x₀)`). -/
  norm1 : AffineNormParams dModel
  /-- First affine layer `ℝ^dModel → ℝ^dHidden` of the nodewise two-layer MLP. -/
  mlp1 : NeuralNetwork.AffineLayer dModel dHidden
  /-- Second affine layer `ℝ^dHidden → ℝ^dModel` of the nodewise two-layer MLP. -/
  mlp2 : NeuralNetwork.AffineLayer dHidden dModel
  /-- Second post-residual normalization parameters (`h = Norm₂(x₂)`). -/
  norm2 : AffineNormParams dModel

variable {n numHeads dModel dKey dVal dHidden : ℕ}

/-- Single-head scaled dot-product attention output $\sum_i a_i v_i$
(Appendix B.2, lines 693–694). -/
def singleHeadAttention (q : Fin dKey → ℝ) (k : Fin n → Fin dKey → ℝ) (v : Fin n → Fin dVal → ℝ)
    (mask : Fin n → Bool) : Fin dVal → ℝ :=
  ∑ i : Fin n, maskedSoftmax mask (fun l ↦ scaledDotScore q (k l)) i • v i

lemma singleHeadAttention_def (q : Fin dKey → ℝ) (k : Fin n → Fin dKey → ℝ)
    (v : Fin n → Fin dVal → ℝ) (mask : Fin n → Bool) :
    singleHeadAttention q k v mask =
      ∑ i : Fin n, maskedSoftmax mask (fun l ↦ scaledDotScore q (k l)) i • v i := rfl

/-- Whenever `∃ l, mask l = false`, `singleHeadAttention q k v mask` lies in the convex hull of
the unmasked value vectors `v '' {i | mask i = false}`. -/
theorem singleHeadAttention_mem_convexHull (q : Fin dKey → ℝ) (k : Fin n → Fin dKey → ℝ)
    (v : Fin n → Fin dVal → ℝ) {mask : Fin n → Bool} (hmask : ∃ l, mask l = false) :
    singleHeadAttention q k v mask ∈ convexHull ℝ (v '' {i | mask i = false}) := by
  set S := Finset.univ.filter (fun i : Fin n ↦ !mask i)
  set score : Fin n → ℝ := fun l ↦ scaledDotScore q (k l)
  set w : Fin n → ℝ := maskedSoftmax mask score
  have hsum_S : ∑ i ∈ S, w i = 1 := by
    rw [← sum_maskedSoftmax_eq_one mask score hmask,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ !mask i)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(!mask i) = true), w i = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        maskedSoftmax_eq_zero_of_mask score (by simpa using (Finset.mem_filter.mp hi).2)
    rw [h0, add_zero]
  have hvec : singleHeadAttention q k v mask = ∑ i ∈ S, w i • v i := by
    rw [singleHeadAttention_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ !mask i)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(!mask i) = true), w i • v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hmi : mask i = true := by simpa using (Finset.mem_filter.mp hi).2
        simp [w, hmi]
    rw [h0, add_zero]
  rw [hvec, ← Finset.centerMass_eq_of_sum_1 S v hsum_S]
  exact S.centerMass_mem_convexHull (fun i _ ↦ maskedSoftmax_nonneg mask score i)
    (by linarith) fun i hi ↦ ⟨i, by simpa [S] using (Finset.mem_filter.mp hi).2, rfl⟩

/-- $S_n$-invariance of `singleHeadAttention` under simultaneous permutation of `(k, v, mask)`. -/
@[simp, grind =] theorem singleHeadAttention_comp_perm (q : Fin dKey → ℝ)
    (k : Fin n → Fin dKey → ℝ) (v : Fin n → Fin dVal → ℝ) (mask : Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) :
    singleHeadAttention q (k ∘ σ) (v ∘ σ) (mask ∘ σ) = singleHeadAttention q k v mask := by
  rw [singleHeadAttention_def, singleHeadAttention_def]
  have hscore : (fun l ↦ scaledDotScore q ((k ∘ σ) l)) =
      (fun l ↦ scaledDotScore q (k l)) ∘ σ := rfl
  simp_rw [hscore, maskedSoftmax_comp_perm, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ maskedSoftmax mask (fun l ↦ scaledDotScore q (k l)) j • v j

/-- Multi-head attention combining pre-projected per-head queries `q`, keys `k`, and values `v`
via `wO` (`MultiHeadAttention` in Appendix B.2, lines 692–696). -/
def multiHeadAttention (wO : Matrix (Fin dModel) (Fin numHeads × Fin dVal) ℝ)
    (q : Fin numHeads → Fin dKey → ℝ) (k : Fin numHeads → Fin n → Fin dKey → ℝ)
    (v : Fin numHeads → Fin n → Fin dVal → ℝ) (mask : Fin n → Bool) : Fin dModel → ℝ :=
  wO.mulVec fun p ↦ singleHeadAttention (q p.1) (k p.1) (v p.1) mask p.2

lemma multiHeadAttention_def (wO : Matrix (Fin dModel) (Fin numHeads × Fin dVal) ℝ)
    (q : Fin numHeads → Fin dKey → ℝ) (k : Fin numHeads → Fin n → Fin dKey → ℝ)
    (v : Fin numHeads → Fin n → Fin dVal → ℝ) (mask : Fin n → Bool) :
    multiHeadAttention wO q k v mask =
      wO.mulVec fun p ↦ singleHeadAttention (q p.1) (k p.1) (v p.1) mask p.2 := rfl

/-- $S_n$-invariance of `multiHeadAttention` under simultaneous node permutation. -/
@[simp] theorem multiHeadAttention_comp_perm
    (wO : Matrix (Fin dModel) (Fin numHeads × Fin dVal) ℝ) (q : Fin numHeads → Fin dKey → ℝ)
    (k : Fin numHeads → Fin n → Fin dKey → ℝ) (v : Fin numHeads → Fin n → Fin dVal → ℝ)
    (mask : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    multiHeadAttention wO q (fun m ↦ k m ∘ σ) (fun m ↦ v m ∘ σ) (mask ∘ σ) =
      multiHeadAttention wO q k v mask := by simp [multiHeadAttention]

/-- Projected multi-head attention (`MultiHeadAttentionProj` in Appendix B.2, lines 698–701). -/
def multiHeadAttentionProj (W : MultiHeadAttentionWeights numHeads dModel dKey dVal)
    (q₀ : Fin dModel → ℝ) (h : Fin n → Fin dModel → ℝ) (mask : Fin n → Bool) : Fin dModel → ℝ :=
  multiHeadAttention W.wO (fun m ↦ (W.heads m).wQ.mulVec q₀)
    (fun m i ↦ (W.heads m).wK.mulVec (h i)) (fun m i ↦ (W.heads m).wV.mulVec (h i)) mask

lemma multiHeadAttentionProj_def (W : MultiHeadAttentionWeights numHeads dModel dKey dVal)
    (q₀ : Fin dModel → ℝ) (h : Fin n → Fin dModel → ℝ) (mask : Fin n → Bool) :
    multiHeadAttentionProj W q₀ h mask =
      multiHeadAttention W.wO (fun m ↦ (W.heads m).wQ.mulVec q₀)
        (fun m i ↦ (W.heads m).wK.mulVec (h i)) (fun m i ↦ (W.heads m).wV.mulVec (h i)) mask := rfl

/-- $S_n$-invariance of `multiHeadAttentionProj` in `(h, mask)` for fixed query `q₀`. -/
@[simp, grind =] theorem multiHeadAttentionProj_comp_perm
    (W : MultiHeadAttentionWeights numHeads dModel dKey dVal) (q₀ : Fin dModel → ℝ)
    (h : Fin n → Fin dModel → ℝ) (mask : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    multiHeadAttentionProj W q₀ (h ∘ σ) (mask ∘ σ) = multiHeadAttentionProj W q₀ h mask :=
  multiHeadAttention_comp_perm W.wO (fun m ↦ (W.heads m).wQ.mulVec q₀)
    (fun m i ↦ (W.heads m).wK.mulVec (h i)) (fun m i ↦ (W.heads m).wV.mulVec (h i)) mask σ

/-- Unmasked multi-head self-attention across all `n` nodes (Appendix B.2, line 713). -/
def multiHeadSelfAttention (W : MultiHeadAttentionWeights numHeads dModel dKey dVal)
    (x : Fin n → Fin dModel → ℝ) : Fin n → Fin dModel → ℝ :=
  fun i ↦ multiHeadAttentionProj W (x i) x (fun _ ↦ false)

lemma multiHeadSelfAttention_def (W : MultiHeadAttentionWeights numHeads dModel dKey dVal)
    (x : Fin n → Fin dModel → ℝ) :
    multiHeadSelfAttention W x = fun i ↦ multiHeadAttentionProj W (x i) x (fun _ ↦ false) := rfl
@[simp, grind =] lemma multiHeadSelfAttention_apply
    (W : MultiHeadAttentionWeights numHeads dModel dKey dVal) (x : Fin n → Fin dModel → ℝ)
    (i : Fin n) : multiHeadSelfAttention W x i = multiHeadAttentionProj W (x i) x (fun _ ↦ false) :=
  rfl

/-- Exact $S_n$-equivariance of unmasked multi-head self-attention. -/
@[simp, grind =] theorem multiHeadSelfAttention_comp_perm
    (W : MultiHeadAttentionWeights numHeads dModel dKey dVal) (x : Fin n → Fin dModel → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    multiHeadSelfAttention W (x ∘ σ) = (multiHeadSelfAttention W x) ∘ σ :=
  funext fun i ↦ multiHeadAttentionProj_comp_perm W (x (σ i)) x (fun _ ↦ false) σ

/-- Bundled two-layer `NeuralNetwork.ANN` for the feedforward sub-block of an `MHALayerWeights`. -/
def MHALayerWeights.mlpANN (L : MHALayerWeights numHeads dModel dKey dVal dHidden) :
    NeuralNetwork.ANN :=
  ⟨dModel, dModel, NeuralNetwork.ANNChain.cons L.mlp1 (NeuralNetwork.ANNChain.single L.mlp2)⟩

@[simp, grind =] lemma MHALayerWeights.length_mlpANN
    (L : MHALayerWeights numHeads dModel dKey dVal dHidden) : L.mlpANN.length = 2 := rfl

/-- Single residual MHA encoder layer evaluation (`MHALayer` in Appendix B.2, lines 712–718). -/
def mhaLayerEval (L : MHALayerWeights numHeads dModel dKey dVal dHidden) (act : ℝ → ℝ)
    (x : Fin n → Fin dModel → ℝ) : Fin n → Fin dModel → ℝ :=
  fun i ↦
    let x1 := L.norm1.eval (x i + multiHeadSelfAttention L.attn x i)
    L.norm2.eval (x1 + L.mlp2.eval (NeuralNetwork.multidimAct act (L.mlp1.eval x1)))

lemma mhaLayerEval_def (L : MHALayerWeights numHeads dModel dKey dVal dHidden) (act : ℝ → ℝ)
    (x : Fin n → Fin dModel → ℝ) : mhaLayerEval L act x = fun i ↦
      let x1 := L.norm1.eval (x i + multiHeadSelfAttention L.attn x i)
      L.norm2.eval (x1 + L.mlp2.eval (NeuralNetwork.multidimAct act (L.mlp1.eval x1))) := rfl

/-- Exact $S_n$-permutation equivariance of `mhaLayerEval`. -/
@[simp, grind =] theorem mhaLayerEval_comp_perm
    (L : MHALayerWeights numHeads dModel dKey dVal dHidden) (act : ℝ → ℝ)
    (x : Fin n → Fin dModel → ℝ) (σ : Equiv.Perm (Fin n)) :
    mhaLayerEval L act (x ∘ σ) = (mhaLayerEval L act x) ∘ σ := by
  funext i; simp only [mhaLayerEval_def, Function.comp_apply, multiHeadSelfAttention_comp_perm]

/-- Multi-layer residual MHA encoder evaluation (`Encoder` in Appendix B.2, lines 719–723). -/
def mhaEncoderEval (layers : List (MHALayerWeights numHeads dModel dKey dVal dHidden))
    (act : ℝ → ℝ) (x : Fin n → Fin dModel → ℝ) : Fin n → Fin dModel → ℝ :=
  layers.foldl (fun h L ↦ mhaLayerEval L act h) x

lemma mhaEncoderEval_def (layers : List (MHALayerWeights numHeads dModel dKey dVal dHidden))
    (act : ℝ → ℝ) (x : Fin n → Fin dModel → ℝ) :
    mhaEncoderEval layers act x = layers.foldl (fun h L ↦ mhaLayerEval L act h) x := rfl
@[simp, grind =] lemma mhaEncoderEval_nil (act : ℝ → ℝ) (x : Fin n → Fin dModel → ℝ) :
    mhaEncoderEval ([] : List (MHALayerWeights numHeads dModel dKey dVal dHidden)) act x = x := rfl
@[simp, grind =] lemma mhaEncoderEval_cons (L : MHALayerWeights numHeads dModel dKey dVal dHidden)
    (layers : List (MHALayerWeights numHeads dModel dKey dVal dHidden)) (act : ℝ → ℝ)
    (x : Fin n → Fin dModel → ℝ) :
    mhaEncoderEval (L :: layers) act x = mhaEncoderEval layers act (mhaLayerEval L act x) := rfl
@[simp, grind =] lemma mhaEncoderEval_append
    (layers₁ layers₂ : List (MHALayerWeights numHeads dModel dKey dVal dHidden)) (act : ℝ → ℝ)
    (x : Fin n → Fin dModel → ℝ) : mhaEncoderEval (layers₁ ++ layers₂) act x =
      mhaEncoderEval layers₂ act (mhaEncoderEval layers₁ act x) := by
  simp [mhaEncoderEval, List.foldl_append]

/-- Exact $S_n$-permutation equivariance of `mhaEncoderEval`. -/
@[simp, grind =] theorem mhaEncoderEval_comp_perm
    (layers : List (MHALayerWeights numHeads dModel dKey dVal dHidden)) (act : ℝ → ℝ)
    (x : Fin n → Fin dModel → ℝ) (σ : Equiv.Perm (Fin n)) :
    mhaEncoderEval layers act (x ∘ σ) = (mhaEncoderEval layers act x) ∘ σ := by
  induction layers generalizing x with
  | nil => rfl
  | cons L rest ih => rw [mhaEncoderEval_cons, mhaEncoderEval_cons, mhaLayerEval_comp_perm, ih]

/-- Graph mean embedding $\bar{h} = \frac{1}{n} \sum_{i=1}^n h_i$ (Appendix B.2, line 731). -/
def graphMeanEmbed {d : ℕ} (h : Fin n → Fin d → ℝ) : Fin d → ℝ := (1 / (n : ℝ)) • ∑ i : Fin n, h i

lemma graphMeanEmbed_def {d : ℕ} (h : Fin n → Fin d → ℝ) :
    graphMeanEmbed h = (1 / (n : ℝ)) • ∑ i : Fin n, h i := rfl
@[simp, grind =] lemma graphMeanEmbed_apply {d : ℕ} (h : Fin n → Fin d → ℝ) (c : Fin d) :
    graphMeanEmbed h c = (1 / (n : ℝ)) * ∑ i : Fin n, h i c := by
  simp [graphMeanEmbed, Finset.sum_apply]

/-- Exact $S_n$-permutation invariance of `graphMeanEmbed` (`Section 1` line 66;
`Appendix B.2` line 731). -/
@[simp, grind =] theorem graphMeanEmbed_comp_perm {d : ℕ} (h : Fin n → Fin d → ℝ)
    (σ : Equiv.Perm (Fin n)) : graphMeanEmbed (h ∘ σ) = graphMeanEmbed h :=
  congrArg ((1 / (n : ℝ)) • ·) (Equiv.sum_comp σ h)

/-- Composing `mhaEncoderEval` with `graphMeanEmbed` yields an $S_n$-invariant set function. -/
theorem graphMeanEmbed_mhaEncoderEval_comp_perm
    (layers : List (MHALayerWeights numHeads dModel dKey dVal dHidden)) (act : ℝ → ℝ)
    (x : Fin n → Fin dModel → ℝ) (σ : Equiv.Perm (Fin n)) :
    graphMeanEmbed (mhaEncoderEval layers act (x ∘ σ)) =
      graphMeanEmbed (mhaEncoderEval layers act x) := by
  rw [mhaEncoderEval_comp_perm, graphMeanEmbed_comp_perm]

end MultiHeadEncoder

/-! ### 4. Refactored Backbone–Actor–Critic Architecture, K/V Caching, and Parallel Decoding -/

section RefactoredArchitecture

/-- Glimpse and compatibility projection weights of the Attention Model decoder
(Appendix B.2, lines 728–734). -/
@[ext] structure AttentionDecoderWeights (numHeads dModel dCtx dKey dVal : ℕ) where
  /-- Per-head context query projection matrices `W^Q_m ∈ ℝ^{dKey × dCtx}`. -/
  wQ : Fin numHeads → Matrix (Fin dKey) (Fin dCtx) ℝ
  /-- Per-head node key projection matrices `W^K_m ∈ ℝ^{dKey × dModel}`. -/
  wK : Fin numHeads → Matrix (Fin dKey) (Fin dModel) ℝ
  /-- Per-head node value projection matrices `W^V_m ∈ ℝ^{dVal × dModel}`. -/
  wV : Fin numHeads → Matrix (Fin dVal) (Fin dModel) ℝ
  /-- Multi-head output projection matrix `W^O` producing the glimpse `q_{gl} ∈ ℝ^dModel`. -/
  wO : Matrix (Fin dModel) (Fin numHeads × Fin dVal) ℝ
  /-- Compatibility key projection matrix `W^{K'} ∈ ℝ^{dModel × dModel}` (line 734). -/
  wKLogit : Matrix (Fin dModel) (Fin dModel) ℝ

/-- Precomputed static key and value projections `(W^K h, W^V h, W^{K'} h)` (Appendix B.2). -/
@[ext] structure PrecomputedDecoderKV (n numHeads dModel dKey dVal : ℕ) where
  /-- Cached per-head glimpse keys `W^K_m h_i`. -/
  glimpseKeys : Fin numHeads → Fin n → Fin dKey → ℝ
  /-- Cached per-head glimpse values `W^V_m h_i`. -/
  glimpseVals : Fin numHeads → Fin n → Fin dVal → ℝ
  /-- Cached compatibility logit keys `W^{K'} h_i`. -/
  logitKeys : Fin n → Fin dModel → ℝ

/-- Projection weights for step-varying dynamic node features `dynFeat i ∈ ℝ^dDyn`. -/
@[ext] structure DynamicNodeProjWeights (numHeads dDyn dModel dKey dVal : ℕ) where
  /-- Per-head dynamic key projection matrices. -/
  wKDyn : Fin numHeads → Matrix (Fin dKey) (Fin dDyn) ℝ
  /-- Per-head dynamic value projection matrices. -/
  wVDyn : Fin numHeads → Matrix (Fin dVal) (Fin dDyn) ℝ
  /-- Dynamic compatibility logit key projection matrix. -/
  wKLogitDyn : Matrix (Fin dModel) (Fin dDyn) ℝ

/-- Refactored Attention Model weights (`Section 3`, lines 102–110, Figure 1) decomposing the
architecture into Backbone (`staticEmbed`, `encoderLayers`, `decoder`, `clipBound`), Actor, and
Critic (`critic1`, `critic2` mapping glimpse `q_{gl}` to scalar state value `ℝ`). -/
@[ext] structure RefactoredAttentionWeights
    (numHeads dStatic dModel dCtx dKey dVal dHidden dCritic : ℕ) where
  /-- Nodewise static feature embedding `ℝ^dStatic → ℝ^dModel`. -/
  staticEmbed : NeuralNetwork.AffineLayer dStatic dModel
  /-- Multi-layer residual MHA encoder weights. -/
  encoderLayers : List (MHALayerWeights numHeads dModel dKey dVal dHidden)
  /-- Glimpse and compatibility decoder weights. -/
  decoder : AttentionDecoderWeights numHeads dModel dCtx dKey dVal
  /-- Logit clipping bound `C` (`AttentionScore_clip`). -/
  clipBound : ℝ
  /-- First affine layer `ℝ^dModel → ℝ^dCritic` of the Critic head. -/
  critic1 : NeuralNetwork.AffineLayer dModel dCritic
  /-- Output affine layer `ℝ^dCritic → ℝ^1` of the Critic head. -/
  critic2 : NeuralNetwork.AffineLayer dCritic 1

section DecoderOps
variable {N n numHeads dDyn dModel dCtx dKey dVal : ℕ}
  (dec : AttentionDecoderWeights numHeads dModel dCtx dKey dVal)

/-- Precompute static decoder keys and values `(W^K h, W^V h, W^{K'} h)` from encoder output `h`. -/
def precomputeDecoderKV (h : Fin n → Fin dModel → ℝ) :
    PrecomputedDecoderKV n numHeads dModel dKey dVal :=
  ⟨fun m i ↦ (dec.wK m).mulVec (h i), fun m i ↦ (dec.wV m).mulVec (h i),
    fun i ↦ dec.wKLogit.mulVec (h i)⟩

lemma precomputeDecoderKV_def (h : Fin n → Fin dModel → ℝ) : precomputeDecoderKV dec h =
    ⟨fun m i ↦ (dec.wK m).mulVec (h i), fun m i ↦ (dec.wV m).mulVec (h i),
      fun i ↦ dec.wKLogit.mulVec (h i)⟩ := rfl
@[simp, grind =] lemma glimpseKeys_precomputeDecoderKV (h : Fin n → Fin dModel → ℝ)
    (m : Fin numHeads) (i : Fin n) :
    (precomputeDecoderKV dec h).glimpseKeys m i = (dec.wK m).mulVec (h i) := rfl
@[simp, grind =] lemma glimpseVals_precomputeDecoderKV (h : Fin n → Fin dModel → ℝ)
    (m : Fin numHeads) (i : Fin n) :
    (precomputeDecoderKV dec h).glimpseVals m i = (dec.wV m).mulVec (h i) := rfl
@[simp, grind =] lemma logitKeys_precomputeDecoderKV (h : Fin n → Fin dModel → ℝ) (i : Fin n) :
    (precomputeDecoderKV dec h).logitKeys i = dec.wKLogit.mulVec (h i) := rfl

/-- Additive dynamic node-feature update of cached decoder keys and values (Appendix B.2). -/
def addDynamicDecoderKV (dynW : DynamicNodeProjWeights numHeads dDyn dModel dKey dVal)
    (kv : PrecomputedDecoderKV n numHeads dModel dKey dVal)
    (dynFeat : Fin n → Fin dDyn → ℝ) : PrecomputedDecoderKV n numHeads dModel dKey dVal :=
  ⟨fun m i ↦ kv.glimpseKeys m i + (dynW.wKDyn m).mulVec (dynFeat i),
    fun m i ↦ kv.glimpseVals m i + (dynW.wVDyn m).mulVec (dynFeat i),
    fun i ↦ kv.logitKeys i + dynW.wKLogitDyn.mulVec (dynFeat i)⟩

lemma addDynamicDecoderKV_def (dynW : DynamicNodeProjWeights numHeads dDyn dModel dKey dVal)
    (kv : PrecomputedDecoderKV n numHeads dModel dKey dVal) (dynFeat : Fin n → Fin dDyn → ℝ) :
    addDynamicDecoderKV dynW kv dynFeat =
      ⟨fun m i ↦ kv.glimpseKeys m i + (dynW.wKDyn m).mulVec (dynFeat i),
        fun m i ↦ kv.glimpseVals m i + (dynW.wVDyn m).mulVec (dynFeat i),
        fun i ↦ kv.logitKeys i + dynW.wKLogitDyn.mulVec (dynFeat i)⟩ := rfl

/-- Zero dynamic node features leave the precomputed static K/V cache unchanged. -/
@[simp, grind =] theorem addDynamicDecoderKV_zero
    (dynW : DynamicNodeProjWeights numHeads dDyn dModel dKey dVal)
    (kv : PrecomputedDecoderKV n numHeads dModel dKey dVal) :
    addDynamicDecoderKV dynW kv (fun _ ↦ 0) = kv := by ext m i c <;> simp [addDynamicDecoderKV]

/-- Equivalence between block-concatenating `[h i, dynFeat i]` (`Section 3`, line 102) and adding
dynamic projections to `precomputeDecoderKV dec h` (`Appendix B.2`, line 750). -/
theorem addDynamicDecoderKV_eq_concat_proj
    (dynW : DynamicNodeProjWeights numHeads dDyn dModel dKey dVal)
    (h : Fin n → Fin dModel → ℝ) (dynFeat : Fin n → Fin dDyn → ℝ) (m : Fin numHeads) (i : Fin n) :
    (addDynamicDecoderKV dynW (precomputeDecoderKV dec h) dynFeat).glimpseKeys m i =
      (Matrix.of fun r (c : Fin dModel ⊕ Fin dDyn) ↦
        Sum.elim (dec.wK m r) (dynW.wKDyn m r) c).mulVec (Sum.elim (h i) (dynFeat i)) := by
  ext r; simp [addDynamicDecoderKV, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Compute decoder glimpse `q_{gl} ∈ ℝ^dModel` from cached `PrecomputedDecoderKV`. -/
def decoderGlimpseFromKV (kv : PrecomputedDecoderKV n numHeads dModel dKey dVal)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) : Fin dModel → ℝ :=
  multiHeadAttention dec.wO (fun m ↦ (dec.wQ m).mulVec qCtx) kv.glimpseKeys kv.glimpseVals mask

lemma decoderGlimpseFromKV_def (kv : PrecomputedDecoderKV n numHeads dModel dKey dVal)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) : decoderGlimpseFromKV dec kv qCtx mask =
      multiHeadAttention dec.wO (fun m ↦ (dec.wQ m).mulVec qCtx)
        kv.glimpseKeys kv.glimpseVals mask := rfl

/-- Direct un-cached decoder glimpse evaluation (`q_{gl}` in Appendix B.2, line 733). -/
def decoderGlimpse (h : Fin n → Fin dModel → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : Fin dModel → ℝ :=
  multiHeadAttention dec.wO (fun m ↦ (dec.wQ m).mulVec qCtx)
    (fun m i ↦ (dec.wK m).mulVec (h i)) (fun m i ↦ (dec.wV m).mulVec (h i)) mask

lemma decoderGlimpse_def (h : Fin n → Fin dModel → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) :
    decoderGlimpse dec h qCtx mask = multiHeadAttention dec.wO (fun m ↦ (dec.wQ m).mulVec qCtx)
      (fun m i ↦ (dec.wK m).mulVec (h i)) (fun m i ↦ (dec.wV m).mulVec (h i)) mask := rfl

/-- Precomputed static K/V equivalence for the decoder glimpse (Appendix B.2, line 748). -/
theorem decoderGlimpse_eq_fromPrecomputedKV (h : Fin n → Fin dModel → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) :
    decoderGlimpse dec h qCtx mask =
      decoderGlimpseFromKV dec (precomputeDecoderKV dec h) qCtx mask := rfl

/-- $S_n$-invariance of `decoderGlimpse` under simultaneous node permutation of `(h, mask)`. -/
@[simp, grind =] theorem decoderGlimpse_comp_perm (h : Fin n → Fin dModel → ℝ)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    decoderGlimpse dec (h ∘ σ) qCtx (mask ∘ σ) = decoderGlimpse dec h qCtx mask :=
  multiHeadAttention_comp_perm dec.wO (fun m ↦ (dec.wQ m).mulVec qCtx)
    (fun m i ↦ (dec.wK m).mulVec (h i)) (fun m i ↦ (dec.wV m).mulVec (h i)) mask σ

/-- Compute action probabilities from cached `PrecomputedDecoderKV` (Appendix B.2, line 734). -/
def decoderProbsFromKV (clipBound : ℝ) (kv : PrecomputedDecoderKV n numHeads dModel dKey dVal)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) : Fin n → ℝ :=
  let qGl := decoderGlimpseFromKV dec kv qCtx mask
  maskedSoftmax mask fun l ↦ clippedDotScore clipBound qGl (kv.logitKeys l)

lemma decoderProbsFromKV_def (clipBound : ℝ)
    (kv : PrecomputedDecoderKV n numHeads dModel dKey dVal) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : decoderProbsFromKV dec clipBound kv qCtx mask =
      maskedSoftmax mask fun l ↦
        clippedDotScore clipBound (decoderGlimpseFromKV dec kv qCtx mask) (kv.logitKeys l) := rfl

/-- Direct un-cached decoder action distribution (Appendix B.2, lines 733–734). -/
def decoderProbs (clipBound : ℝ) (h : Fin n → Fin dModel → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : Fin n → ℝ :=
  let qGl := decoderGlimpse dec h qCtx mask
  maskedSoftmax mask fun l ↦ clippedDotScore clipBound qGl (dec.wKLogit.mulVec (h l))

lemma decoderProbs_def (clipBound : ℝ) (h : Fin n → Fin dModel → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : decoderProbs dec clipBound h qCtx mask =
      maskedSoftmax mask fun l ↦
        clippedDotScore clipBound (decoderGlimpse dec h qCtx mask)
          (dec.wKLogit.mulVec (h l)) := rfl

/-- Precomputed static K/V equivalence for decoder action probabilities (Appendix B.2, line 748). -/
theorem decoderProbs_eq_fromPrecomputedKV (clipBound : ℝ) (h : Fin n → Fin dModel → ℝ)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) :
    decoderProbs dec clipBound h qCtx mask =
      decoderProbsFromKV dec clipBound (precomputeDecoderKV dec h) qCtx mask := rfl

/-- Batched matrix-matrix parallel multi-query glimpse decoding (`Section 7.4`, line 307):
projects all `N` trajectory queries via `(Matrix.of Q) * (dec.wQ m)ᵀ`, shares one
`precomputeDecoderKV dec h`, and combines heads via `headBatch * dec.wOᵀ`. -/
def parallelDecodeGlimpse (h : Fin n → Fin dModel → ℝ) (Q : Fin N → Fin dCtx → ℝ)
    (masks : Fin N → Fin n → Bool) : Matrix (Fin N) (Fin dModel) ℝ :=
  let kv := precomputeDecoderKV dec h
  let qBatch : Fin numHeads → Matrix (Fin N) (Fin dKey) ℝ :=
    fun m ↦ Matrix.of Q * (dec.wQ m).transpose
  let headBatch : Matrix (Fin N) (Fin numHeads × Fin dVal) ℝ := Matrix.of fun r p ↦
    singleHeadAttention (qBatch p.1 r) (kv.glimpseKeys p.1) (kv.glimpseVals p.1) (masks r) p.2
  headBatch * dec.wO.transpose

/-- Batched parallel multi-query action distributions for `N` trajectories sharing `h`. -/
def parallelDecodeProbs (clipBound : ℝ) (h : Fin n → Fin dModel → ℝ) (Q : Fin N → Fin dCtx → ℝ)
    (masks : Fin N → Fin n → Bool) : Fin N → Fin n → ℝ :=
  let kv := precomputeDecoderKV dec h
  let glBatch := parallelDecodeGlimpse dec h Q masks
  fun r ↦ maskedSoftmax (masks r) fun l ↦ clippedDotScore clipBound (glBatch r) (kv.logitKeys l)

/-- **Parallel Multi-Query Glimpse Equivalence (`Section 7.4`, line 307)**: batched matrix-matrix
decoding of `N` trajectory queries `Q` against shared encoder output `h` equals single-query
`decoderGlimpse` independently for every `r : Fin N`. -/
theorem parallelDecodeGlimpse_eq_single (h : Fin n → Fin dModel → ℝ) (Q : Fin N → Fin dCtx → ℝ)
    (masks : Fin N → Fin n → Bool) (r : Fin N) :
    parallelDecodeGlimpse dec h Q masks r = decoderGlimpse dec h (Q r) (masks r) := by
  have hq : ∀ m : Fin numHeads,
      (Matrix.of Q * (dec.wQ m).transpose) r = (dec.wQ m).mulVec (Q r) := fun m ↦ by
    ext k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  ext c
  simp only [parallelDecodeGlimpse, decoderGlimpse_def, multiHeadAttention_def, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hq p.1, mul_comm]; rfl

/-- **Parallel Multi-Query Actor Decoding Equivalence (`Section 7.4`, line 307)**: decoding a
batch of `N` trajectory queries simultaneously against shared encoder output `h` equals independent
single-trajectory decoding for every `r : Fin N`. -/
theorem parallelDecodeProbs_eq_single (clipBound : ℝ) (h : Fin n → Fin dModel → ℝ)
    (Q : Fin N → Fin dCtx → ℝ) (masks : Fin N → Fin n → Bool) (r : Fin N) :
    parallelDecodeProbs dec clipBound h Q masks r =
      decoderProbs dec clipBound h (Q r) (masks r) := by
  simp only [parallelDecodeProbs, decoderProbs_def, parallelDecodeGlimpse_eq_single,
    logitKeys_precomputeDecoderKV]

end DecoderOps

section BackboneActorCritic
variable {N n numHeads dStatic dModel dCtx dKey dVal dHidden dCritic : ℕ}
  (W : RefactoredAttentionWeights numHeads dStatic dModel dCtx dKey dVal dHidden dCritic)

/-- Scalar Critic MLP mapping glimpse `qGl ∈ ℝ^dModel` to a state-value prediction in `ℝ`
(`Section 3`, line 108). -/
def criticValue (critic1 : NeuralNetwork.AffineLayer dModel dCritic)
    (critic2 : NeuralNetwork.AffineLayer dCritic 1) (act : ℝ → ℝ) (qGl : Fin dModel → ℝ) : ℝ :=
  critic2.eval (NeuralNetwork.multidimAct act (critic1.eval qGl)) 0

lemma criticValue_def (critic1 : NeuralNetwork.AffineLayer dModel dCritic)
    (critic2 : NeuralNetwork.AffineLayer dCritic 1) (act : ℝ → ℝ) (qGl : Fin dModel → ℝ) :
    criticValue critic1 critic2 act qGl =
      critic2.eval (NeuralNetwork.multidimAct act (critic1.eval qGl)) 0 := rfl

/-- Backbone encoder map taking static node features `xStatic` to node embeddings `h`. -/
def backboneEncode (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ) : Fin n → Fin dModel → ℝ :=
  mhaEncoderEval W.encoderLayers act fun i ↦ W.staticEmbed.eval (xStatic i)

lemma backboneEncode_def (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ) :
    backboneEncode W act xStatic =
      mhaEncoderEval W.encoderLayers act fun i ↦ W.staticEmbed.eval (xStatic i) := rfl

/-- Exact $S_n$-permutation equivariance of `backboneEncode`. -/
@[simp, grind =] theorem backboneEncode_comp_perm (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    backboneEncode W act (xStatic ∘ σ) = (backboneEncode W act xStatic) ∘ σ :=
  mhaEncoderEval_comp_perm W.encoderLayers act (fun i ↦ W.staticEmbed.eval (xStatic i)) σ

/-- Actor probability distribution over `Fin n` computed by the refactored Attention Model. -/
def actorDist (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : Fin n → ℝ :=
  decoderProbs W.decoder W.clipBound (backboneEncode W act xStatic) qCtx mask

lemma actorDist_def (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : actorDist W act xStatic qCtx mask =
      decoderProbs W.decoder W.clipBound (backboneEncode W act xStatic) qCtx mask := rfl

/-- Feasible-action `PMF (Fin n)` produced by the Actor whenever `∃ l, mask l = false`. -/
def actorPMF (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) (hmask : ∃ l, mask l = false) : PMF (Fin n) :=
  let h := backboneEncode W act xStatic
  let qGl := decoderGlimpse W.decoder h qCtx mask
  maskedSoftmaxPMF mask (fun l ↦ clippedDotScore W.clipBound qGl (W.decoder.wKLogit.mulVec (h l)))
    hmask

@[simp, grind =] lemma toReal_actorPMF_apply (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) (hmask : ∃ l, mask l = false) (j : Fin n) :
    (actorPMF W act xStatic qCtx mask hmask j).toReal = actorDist W act xStatic qCtx mask j :=
  toReal_maskedSoftmaxPMF_apply _ _ hmask j

/-- Critic state-value prediction fed with the last attention glimpse `q_{gl}` of the decoder. -/
def criticEval (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : ℝ :=
  criticValue W.critic1 W.critic2 act
    (decoderGlimpse W.decoder (backboneEncode W act xStatic) qCtx mask)

lemma criticEval_def (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : criticEval W act xStatic qCtx mask =
      criticValue W.critic1 W.critic2 act
        (decoderGlimpse W.decoder (backboneEncode W act xStatic) qCtx mask) := rfl

/-- Combined stateless RL-platform forward step (`Section 3`, lines 104–110; `Section 3.1`,
line 140), returning `(actorDist, criticEval)` from a single shared backbone glimpse pass. -/
def refactoredStepForward (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ) (qCtx : Fin dCtx → ℝ)
    (mask : Fin n → Bool) : (Fin n → ℝ) × ℝ :=
  let h := backboneEncode W act xStatic
  let qGl := decoderGlimpse W.decoder h qCtx mask
  (maskedSoftmax mask (fun l ↦ clippedDotScore W.clipBound qGl (W.decoder.wKLogit.mulVec (h l))),
    criticValue W.critic1 W.critic2 act qGl)

/-- `refactoredStepForward` coincides componentwise with `(actorDist, criticEval)`. -/
@[simp, grind =] theorem refactoredStepForward_eq (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) :
    refactoredStepForward W act xStatic qCtx mask =
      (actorDist W act xStatic qCtx mask, criticEval W act xStatic qCtx mask) := rfl

/-- $S_n$-permutation equivariance of `actorDist`. -/
@[simp, grind =] theorem actorDist_comp_perm (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    actorDist W act (xStatic ∘ σ) qCtx (mask ∘ σ) i = actorDist W act xStatic qCtx mask (σ i) := by
  simp only [actorDist_def, decoderProbs_def, backboneEncode_comp_perm, decoderGlimpse_comp_perm]
  exact maskedSoftmax_comp_perm mask
    (fun l ↦ clippedDotScore W.clipBound
      (decoderGlimpse W.decoder (backboneEncode W act xStatic) qCtx mask)
      (W.decoder.wKLogit.mulVec (backboneEncode W act xStatic l))) σ i

/-- $S_n$-permutation invariance of `criticEval`. -/
@[simp, grind =] theorem criticEval_comp_perm (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ)
    (qCtx : Fin dCtx → ℝ) (mask : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    criticEval W act (xStatic ∘ σ) qCtx (mask ∘ σ) = criticEval W act xStatic qCtx mask := by
  simp [criticEval_def]

/-- Batched parallel multi-query Critic value predictions for `N` trajectories sharing `h`. -/
def parallelDecodeCritic (act : ℝ → ℝ) (h : Fin n → Fin dModel → ℝ) (Q : Fin N → Fin dCtx → ℝ)
    (masks : Fin N → Fin n → Bool) : Fin N → ℝ :=
  let glBatch := parallelDecodeGlimpse W.decoder h Q masks
  fun r ↦ criticValue W.critic1 W.critic2 act (glBatch r)

/-- **Parallel Multi-Query Critic Decoding Equivalence (`Section 7.4`, line 307)**: batched Critic
evaluation over `N` trajectory queries sharing `backboneEncode W act xStatic` equals independent
single-trajectory `criticEval` for every `r : Fin N`. -/
theorem parallelDecodeCritic_eq_single (act : ℝ → ℝ) (xStatic : Fin n → Fin dStatic → ℝ)
    (Q : Fin N → Fin dCtx → ℝ) (masks : Fin N → Fin n → Bool) (r : Fin N) :
    parallelDecodeCritic W act (backboneEncode W act xStatic) Q masks r =
      criticEval W act xStatic (Q r) (masks r) := by
  simp [parallelDecodeCritic, criticEval_def, parallelDecodeGlimpse_eq_single]

end BackboneActorCritic
end RefactoredArchitecture

/-! ### 5. Pointer Network Recurrence, Rollout Log-Likelihood, and Cached-Encoder Chain Rule -/

section PointerAndCachedEncoder

/-- Parameters of a four-gate Long Short-Term Memory cell (`LSTMCell` in Appendix B.1, line 659). -/
@[ext] structure LSTMCellWeights (dIn dHid : ℕ) where
  /-- Input-to-hidden affine layer for the input gate $i_t$. -/
  inputGateIn : NeuralNetwork.AffineLayer dIn dHid
  /-- Hidden-to-hidden matrix for the input gate $i_t$. -/
  inputGateHid : Matrix (Fin dHid) (Fin dHid) ℝ
  /-- Input-to-hidden affine layer for the forget gate $f_t$. -/
  forgetGateIn : NeuralNetwork.AffineLayer dIn dHid
  /-- Hidden-to-hidden matrix for the forget gate $f_t$. -/
  forgetGateHid : Matrix (Fin dHid) (Fin dHid) ℝ
  /-- Input-to-hidden affine layer for the cell candidate $g_t$. -/
  cellGateIn : NeuralNetwork.AffineLayer dIn dHid
  /-- Hidden-to-hidden matrix for the cell candidate $g_t$. -/
  cellGateHid : Matrix (Fin dHid) (Fin dHid) ℝ
  /-- Input-to-hidden affine layer for the output gate $o_t$. -/
  outputGateIn : NeuralNetwork.AffineLayer dIn dHid
  /-- Hidden-to-hidden matrix for the output gate $o_t$. -/
  outputGateHid : Matrix (Fin dHid) (Fin dHid) ℝ

/-- Evaluate one recurrence step `(h_t, c_t) = LSTMCell(x, (h_{t-1}, c_{t-1}))` using
`Real.sigmoid` and `Real.tanh` (Appendix B.1, line 659). -/
def lstmCellEval {dIn dHid : ℕ} (W : LSTMCellWeights dIn dHid) (x : Fin dIn → ℝ)
    (state : (Fin dHid → ℝ) × (Fin dHid → ℝ)) : (Fin dHid → ℝ) × (Fin dHid → ℝ) :=
  let cNext : Fin dHid → ℝ := fun j ↦
    Real.sigmoid (W.forgetGateIn.eval x j + (W.forgetGateHid.mulVec state.1) j) * state.2 j +
      Real.sigmoid (W.inputGateIn.eval x j + (W.inputGateHid.mulVec state.1) j) *
        Real.tanh (W.cellGateIn.eval x j + (W.cellGateHid.mulVec state.1) j)
  (fun j ↦ Real.sigmoid (W.outputGateIn.eval x j + (W.outputGateHid.mulVec state.1) j) *
    Real.tanh (cNext j), cNext)

lemma lstmCellEval_def {dIn dHid : ℕ} (W : LSTMCellWeights dIn dHid) (x : Fin dIn → ℝ)
    (state : (Fin dHid → ℝ) × (Fin dHid → ℝ)) : lstmCellEval W x state =
      let cNext : Fin dHid → ℝ := fun j ↦
        Real.sigmoid (W.forgetGateIn.eval x j + (W.forgetGateHid.mulVec state.1) j) * state.2 j +
          Real.sigmoid (W.inputGateIn.eval x j + (W.inputGateHid.mulVec state.1) j) *
            Real.tanh (W.cellGateIn.eval x j + (W.cellGateHid.mulVec state.1) j)
      (fun j ↦ Real.sigmoid (W.outputGateIn.eval x j + (W.outputGateHid.mulVec state.1) j) *
        Real.tanh (cNext j), cNext) := rfl

/-- Every coordinate of the hidden output `h_t` of `lstmCellEval` lies strictly in `(-1, 1)`. -/
theorem abs_lstmCellEval_fst_lt_one {dIn dHid : ℕ} (W : LSTMCellWeights dIn dHid)
    (x : Fin dIn → ℝ) (state : (Fin dHid → ℝ) × (Fin dHid → ℝ)) (j : Fin dHid) :
    |(lstmCellEval W x state).1 j| < 1 := by
  rw [lstmCellEval_def]; dsimp only
  rw [abs_mul, abs_of_pos (Real.sigmoid_pos _)]
  exact (mul_le_mul_of_nonneg_right (Real.sigmoid_lt_one _).le (abs_nonneg _)).trans_lt
    (by simpa using Real.abs_tanh_lt_one _)

/-- Stateful history-dependence witness (`Section 3.1`, line 137): there exist `LSTMCellWeights`,
an input `x`, and states `s₁ ≠ s₂` producing distinct hidden outputs on the same `x`. -/
theorem exists_lstmCellEval_ne_of_state_ne :
    ∃ (W : LSTMCellWeights 1 1) (x : Fin 1 → ℝ) (s₁ s₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      (lstmCellEval W x s₁).1 ≠ (lstmCellEval W x s₂).1 := by
  let zLayer : NeuralNetwork.AffineLayer 1 1 := ⟨0, 0⟩
  let W : LSTMCellWeights 1 1 := ⟨zLayer, 0, zLayer, 0, zLayer, 0, zLayer, 0⟩
  refine ⟨W, 0, (0, 0), (0, fun _ ↦ 1), fun hEq ↦ ?_⟩
  have h0 := congrFun hEq 0
  simp only [W, zLayer, lstmCellEval_def, NeuralNetwork.AffineLayer.eval_apply, Matrix.zero_mulVec,
    Pi.zero_apply, add_zero, Real.sigmoid_zero, Real.tanh_zero, mul_zero] at h0
  linarith [show 0 < Real.tanh ((2 : ℝ)⁻¹) by
    simpa using strictMono_tanh (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)]

/-- Bahdanau additive attention parameters $(W_1, W_2, v)$ (`Attention` in Appendix B.1). -/
@[ext] structure BahdanauAttentionWeights (dQuery dKey dAttn : ℕ) where
  /-- Key projection matrix `W_1 ∈ ℝ^{dAttn × dKey}`. -/
  w1 : Matrix (Fin dAttn) (Fin dKey) ℝ
  /-- Query projection matrix `W_2 ∈ ℝ^{dAttn × dQuery}`. -/
  w2 : Matrix (Fin dAttn) (Fin dQuery) ℝ
  /-- Compatibility weight vector `v ∈ ℝ^dAttn`. -/
  v : Fin dAttn → ℝ

/-- Bahdanau additive compatibility score $u_j = v^\top \tanh(W_1 k_j + W_2 q)$ (Appendix B.1). -/
def bahdanauScore {dQuery dKey dAttn : ℕ} (W : BahdanauAttentionWeights dQuery dKey dAttn)
    (q : Fin dQuery → ℝ) (k : Fin dKey → ℝ) : ℝ :=
  dotProduct W.v (NeuralNetwork.multidimAct Real.tanh (W.w1.mulVec k + W.w2.mulVec q))

lemma bahdanauScore_def {dQuery dKey dAttn : ℕ} (W : BahdanauAttentionWeights dQuery dKey dAttn)
    (q : Fin dQuery → ℝ) (k : Fin dKey → ℝ) : bahdanauScore W q k =
      dotProduct W.v (NeuralNetwork.multidimAct Real.tanh (W.w1.mulVec k + W.w2.mulVec q)) := rfl

/-- Clipped Bahdanau compatibility score $C \tanh(v^\top \tanh(W_1 k_j + W_2 q))$
(`Attention_clip` in Appendix B.1, line 654). -/
def bahdanauClippedScore {dQuery dKey dAttn : ℕ} (C : ℝ)
    (W : BahdanauAttentionWeights dQuery dKey dAttn) (q : Fin dQuery → ℝ) (k : Fin dKey → ℝ) : ℝ :=
  C * Real.tanh (bahdanauScore W q k)

lemma bahdanauClippedScore_def {dQuery dKey dAttn : ℕ} (C : ℝ)
    (W : BahdanauAttentionWeights dQuery dKey dAttn) (q : Fin dQuery → ℝ) (k : Fin dKey → ℝ) :
    bahdanauClippedScore C W q k = C * Real.tanh (bahdanauScore W q k) := rfl

/-- Strict range bound `|bahdanauClippedScore C W q k| < C` for `0 < C`. -/
theorem abs_bahdanauClippedScore_lt {dQuery dKey dAttn : ℕ} {C : ℝ} (hC : 0 < C)
    (W : BahdanauAttentionWeights dQuery dKey dAttn) (q : Fin dQuery → ℝ) (k : Fin dKey → ℝ) :
    |bahdanauClippedScore C W q k| < C := by
  rw [bahdanauClippedScore_def, abs_mul, abs_of_pos hC]
  exact mul_lt_of_lt_one_right hC (Real.abs_tanh_lt_one _)

/-- Single Pointer Network decoding step (`Decoder` predict step in Appendix B.1, lines 659–664). -/
def pointerDecoderStep {n dIn dHid dEnc dAttn : ℕ} (cell : LSTMCellWeights dIn dHid)
    (glimpseAttn : BahdanauAttentionWeights dHid dEnc dAttn)
    (pointerAttn : BahdanauAttentionWeights dAttn dEnc dAttn) (clipBound : ℝ)
    (xPrev : Fin dIn → ℝ) (state : (Fin dHid → ℝ) × (Fin dHid → ℝ))
    (encOut : Fin n → Fin dEnc → ℝ) (mask : Fin n → Bool) :
    ((Fin dHid → ℝ) × (Fin dHid → ℝ)) × (Fin n → ℝ) :=
  let nextState := lstmCellEval cell xPrev state
  let a := maskedSoftmax mask fun i ↦ bahdanauScore glimpseAttn nextState.1 (encOut i)
  let hPrime : Fin dAttn → ℝ := ∑ i : Fin n, a i • glimpseAttn.w1.mulVec (encOut i)
  (nextState,
    maskedSoftmax mask fun i ↦ bahdanauClippedScore clipBound pointerAttn hPrime (encOut i))

/-- Step-sequence rollout joint probability $\prod_{t=0}^{T-1} p_t(\pi_t)$. -/
def stepSeqRolloutProb {T n : ℕ} (p : Fin T → Fin n → ℝ) (π : Fin T → Fin n) : ℝ :=
  ∏ t : Fin T, p t (π t)

lemma stepSeqRolloutProb_def {T n : ℕ} (p : Fin T → Fin n → ℝ) (π : Fin T → Fin n) :
    stepSeqRolloutProb p π = ∏ t : Fin T, p t (π t) := rfl

/-- Step-sequence rollout log-likelihood $\sum_{t=0}^{T-1} \log p_t(\pi_t)$ (Appendix B). -/
def stepSeqRolloutLogProb {T n : ℕ} (p : Fin T → Fin n → ℝ) (π : Fin T → Fin n) : ℝ :=
  ∑ t : Fin T, Real.log (p t (π t))

lemma stepSeqRolloutLogProb_def {T n : ℕ} (p : Fin T → Fin n → ℝ) (π : Fin T → Fin n) :
    stepSeqRolloutLogProb p π = ∑ t : Fin T, Real.log (p t (π t)) := rfl

/-- Autoregressive rollout log-likelihood identity
$\sum_t \log p_t(\pi_t) = \log \prod_t p_t(\pi_t)$ under `∀ t, 0 < p t (π t)`. -/
theorem stepSeqRolloutLogProb_eq_log_stepSeqRolloutProb {T n : ℕ} (p : Fin T → Fin n → ℝ)
    (π : Fin T → Fin n) (hp : ∀ t, 0 < p t (π t)) :
    stepSeqRolloutLogProb p π = Real.log (stepSeqRolloutProb p π) := by
  rw [stepSeqRolloutLogProb_def, stepSeqRolloutProb_def, Real.log_prod fun t _ ↦ (hp t).ne']

/-- Along any feasible trajectory (`∀ t, mask t (π t) = false`), `maskedSoftmax` step probabilities
are strictly positive, so `stepSeqRolloutLogProb` equals `Real.log (stepSeqRolloutProb ...)`. -/
theorem stepSeqRolloutLogProb_maskedSoftmax {T n : ℕ} (mask : Fin T → Fin n → Bool)
    (u : Fin T → Fin n → ℝ) (π : Fin T → Fin n) (hfeas : ∀ t, mask t (π t) = false) :
    stepSeqRolloutLogProb (fun t ↦ maskedSoftmax (mask t) (u t)) π =
      Real.log (stepSeqRolloutProb (fun t ↦ maskedSoftmax (mask t) (u t)) π) :=
  stepSeqRolloutLogProb_eq_log_stepSeqRolloutProb _ π fun t ↦
    maskedSoftmax_pos_of_not_mask (u t) (hfeas t)

/-- Cached-encoder rollout objective (`Section 7.2`, line 301): evaluates `h := enc θ_enc` once
and feeds the non-detached `h` to all `T` step objectives `ℓ t`. -/
def cachedEncoderRolloutLoss {T : ℕ} {E_enc H : Type*} (enc : E_enc → H) (ℓ : Fin T → H → ℝ)
    (θ_enc : E_enc) : ℝ :=
  let h := enc θ_enc
  ∑ t : Fin T, ℓ t h

lemma cachedEncoderRolloutLoss_def {T : ℕ} {E_enc H : Type*} (enc : E_enc → H) (ℓ : Fin T → H → ℝ)
    (θ_enc : E_enc) : cachedEncoderRolloutLoss enc ℓ θ_enc = ∑ t : Fin T, ℓ t (enc θ_enc) := rfl

/-- Step-wise recomputed encoder rollout objective (`Section 3.1`, line 140). -/
def recomputedEncoderRolloutLoss {T : ℕ} {E_enc H : Type*} (enc : E_enc → H) (ℓ : Fin T → H → ℝ)
    (θ_enc : E_enc) : ℝ := ∑ t : Fin T, ℓ t (enc θ_enc)

lemma recomputedEncoderRolloutLoss_def {T : ℕ} {E_enc H : Type*} (enc : E_enc → H)
    (ℓ : Fin T → H → ℝ) (θ_enc : E_enc) :
    recomputedEncoderRolloutLoss enc ℓ θ_enc = ∑ t : Fin T, ℓ t (enc θ_enc) := rfl

/-- Fraction `(T - 1) / T` of encoder evaluations saved over a `T`-step rollout by caching. -/
def encoderSavingRatio (T : ℕ) : ℝ := ((T : ℝ) - 1) / (T : ℝ)

lemma encoderSavingRatio_def (T : ℕ) : encoderSavingRatio T = ((T : ℝ) - 1) / (T : ℝ) := rfl

/-- Pointwise forward equivalence between cached and recomputed encoder rollout objectives. -/
@[simp, grind =] theorem cachedEncoderRolloutLoss_eq_recomputed {T : ℕ} {E_enc H : Type*}
    (enc : E_enc → H) (ℓ : Fin T → H → ℝ) :
    cachedEncoderRolloutLoss enc ℓ = recomputedEncoderRolloutLoss enc ℓ := rfl

/-- On a 50-node TSP rollout of length `T = 51` (`Section 7.3`, line 304), caching saves `50 / 51`
(`> 4 / 5`) of encoder invocations (`Section 7.2`, line 301). -/
theorem encoderSavingRatio_fifty_one :
    encoderSavingRatio 51 = 50 / 51 ∧ (4 : ℝ) / 5 < encoderSavingRatio 51 := by
  rw [encoderSavingRatio_def]; constructor <;> norm_num

/-- **Cached-Encoder Multivariable Chain-Rule Backpropagation Theorem (`Section 7.2`, line 301)**:
feeding the non-detached cached encoder output `h := enc θ_enc` to all `T` step objectives `ℓ t`
yields Fréchet derivative `∑ t, (D_ℓ t).comp D_enc` at `θ_enc`. -/
theorem hasFDerivAt_cachedEncoderRolloutLoss {T : ℕ} {E_enc H : Type*}
    [NormedAddCommGroup E_enc] [NormedSpace ℝ E_enc] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {enc : E_enc → H} {D_enc : E_enc →L[ℝ] H} {θ_enc : E_enc}
    {ℓ : Fin T → H → ℝ} {D_ℓ : Fin T → (H →L[ℝ] ℝ)}
    (henc : HasFDerivAt enc D_enc θ_enc) (hℓ : ∀ t, HasFDerivAt (ℓ t) (D_ℓ t) (enc θ_enc)) :
    HasFDerivAt (cachedEncoderRolloutLoss enc ℓ) (∑ t : Fin T, (D_ℓ t).comp D_enc) θ_enc := by
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun t _ ↦ (hℓ t).comp θ_enc henc
  have hfn : (∑ i : Fin T, ℓ i ∘ enc) = cachedEncoderRolloutLoss enc ℓ := by
    funext θ; simp [cachedEncoderRolloutLoss_def]
  rwa [hfn] at hsum

/-- Exact equality between the Fréchet derivative of `cachedEncoderRolloutLoss` and the sum of
step-wise recomputed Fréchet derivatives `∑ t, fderiv ℝ (fun θ ↦ ℓ t (enc θ)) θ_enc`. -/
theorem fderiv_cachedEncoderRolloutLoss_eq_sum_recomputed {T : ℕ} {E_enc H : Type*}
    [NormedAddCommGroup E_enc] [NormedSpace ℝ E_enc] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {enc : E_enc → H} {D_enc : E_enc →L[ℝ] H} {θ_enc : E_enc}
    {ℓ : Fin T → H → ℝ} {D_ℓ : Fin T → (H →L[ℝ] ℝ)}
    (henc : HasFDerivAt enc D_enc θ_enc) (hℓ : ∀ t, HasFDerivAt (ℓ t) (D_ℓ t) (enc θ_enc)) :
    fderiv ℝ (cachedEncoderRolloutLoss enc ℓ) θ_enc =
      ∑ t : Fin T, fderiv ℝ (fun θ ↦ ℓ t (enc θ)) θ_enc := by
  rw [(hasFDerivAt_cachedEncoderRolloutLoss henc hℓ).fderiv]
  exact Finset.sum_congr rfl fun t _ ↦ ((hℓ t).comp θ_enc henc).fderiv.symm

/-- Detached-encoder rollout objective (`Section 3.1`, line 137): passes `h₀ := enc θ₀` as
detached observation metadata independent of the active parameter `θ`. -/
def detachedEncoderRolloutLoss {T : ℕ} {E_enc H : Type*} (enc : E_enc → H) (θ₀ : E_enc)
    (ℓ : Fin T → H → ℝ) : E_enc → ℝ :=
  let h₀ := enc θ₀
  fun _ ↦ ∑ t : Fin T, ℓ t h₀

lemma detachedEncoderRolloutLoss_def {T : ℕ} {E_enc H : Type*} (enc : E_enc → H) (θ₀ : E_enc)
    (ℓ : Fin T → H → ℝ) (θ : E_enc) :
    detachedEncoderRolloutLoss enc θ₀ ℓ θ = ∑ t : Fin T, ℓ t (enc θ₀) := rfl

/-- At `θ = θ₀`, `detachedEncoderRolloutLoss` equals `cachedEncoderRolloutLoss`. -/
@[simp, grind =] theorem detachedEncoderRolloutLoss_self {T : ℕ} {E_enc H : Type*}
    (enc : E_enc → H) (θ₀ : E_enc) (ℓ : Fin T → H → ℝ) :
    detachedEncoderRolloutLoss enc θ₀ ℓ θ₀ = cachedEncoderRolloutLoss enc ℓ θ₀ := rfl

/-- **Detached-Encoder Zero-Gradient Obstruction (`Section 3.1`, line 137)**: passing `enc θ₀` as
detached observation data yields zero Fréchet derivative with respect to the encoder parameter. -/
theorem hasFDerivAt_detachedEncoderRolloutLoss {T : ℕ} {E_enc H : Type*}
    [NormedAddCommGroup E_enc] [NormedSpace ℝ E_enc]
    (enc : E_enc → H) (θ₀ : E_enc) (ℓ : Fin T → H → ℝ) (θ_enc : E_enc) :
    HasFDerivAt (detachedEncoderRolloutLoss enc θ₀ ℓ) (0 : E_enc →L[ℝ] ℝ) θ_enc :=
  hasFDerivAt_const (∑ t : Fin T, ℓ t (enc θ₀)) θ_enc

/-- Concrete nontrivial witness (`Section 3.1`, line 137 vs `Section 7.2`, line 301) where
detached and non-detached cached rollouts agree in forward value at `θ₀` while
`fderiv ℝ (detachedEncoderRolloutLoss ...) θ₀ = 0` and
`fderiv ℝ (cachedEncoderRolloutLoss ...) θ₀ ≠ 0`. -/
theorem exists_cached_vs_detached_fderiv_ne :
    ∃ (enc : ℝ → ℝ) (θ₀ : ℝ) (ℓ : Fin 2 → ℝ → ℝ),
      detachedEncoderRolloutLoss enc θ₀ ℓ θ₀ = cachedEncoderRolloutLoss enc ℓ θ₀ ∧
        fderiv ℝ (detachedEncoderRolloutLoss enc θ₀ ℓ) θ₀ = 0 ∧
        fderiv ℝ (cachedEncoderRolloutLoss enc ℓ) θ₀ ≠ 0 := by
  refine ⟨id, 1, fun _ h ↦ h, rfl,
    (hasFDerivAt_detachedEncoderRolloutLoss id 1 (fun _ h ↦ h) 1).fderiv, ?_⟩
  have henc : HasFDerivAt (id : ℝ → ℝ) (ContinuousLinearMap.id ℝ ℝ) 1 := hasFDerivAt_id 1
  have hℓ : ∀ _t : Fin 2, HasFDerivAt (fun h : ℝ ↦ h) (ContinuousLinearMap.id ℝ ℝ) (id 1) :=
    fun _ ↦ hasFDerivAt_id 1
  rw [(hasFDerivAt_cachedEncoderRolloutLoss henc hℓ).fderiv]
  intro hzero
  have h1 := ContinuousLinearMap.ext_iff.mp hzero 1
  norm_num at h1

/-! ### 6. Concrete Non-Degenerate Instantiation on `n = 4, dModel = 2` -/

/-- Concrete 2-head, `dModel = 2` instantiation of `RefactoredAttentionWeights` with nonzero
attention, residual MLP, decoder, and Critic layers and clipping bound `C = 10`. -/
def exampleRefactoredWeights : RefactoredAttentionWeights 2 2 2 2 2 2 2 2 where
  staticEmbed := ⟨1, 0⟩
  encoderLayers :=
    [{ attn :=
        { heads := fun _ ↦ ⟨1, 1, 1⟩
          wO := Matrix.of fun i p ↦ if p.1 = 0 ∧ p.2 = i then 1 else 0 }
       norm1 := ⟨fun _ ↦ 1, 0⟩
       mlp1 := ⟨1, 0⟩
       mlp2 := ⟨1, 0⟩
       norm2 := ⟨fun _ ↦ 1, 0⟩ }]
  decoder :=
    { wQ := fun _ ↦ 1
      wK := fun _ ↦ 1
      wV := fun _ ↦ 1
      wO := Matrix.of fun i p ↦ if i = 0 ∧ p.1 = 0 ∧ p.2 = 0 then 1 else 0
      wKLogit := 1 }
  clipBound := 10
  critic1 := ⟨1, fun _ ↦ 1⟩
  critic2 := ⟨Matrix.of fun _ j ↦ if j = 0 then 2 else 1, fun _ ↦ 1⟩

/-- Concrete 4-node coordinate configuration in `ℝ^2`. -/
def exampleNodes4 : Fin 4 → Fin 2 → ℝ
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![5, 0]
  | 3 => ![5, 1]

/-- Concrete feasibility mask on `Fin 4` forbidding node `0` and permitting nodes `1, 2, 3`. -/
def exampleMask4 : Fin 4 → Bool
  | 0 => true
  | _ => false

/-- Concrete dynamic node-projection weights on `dDyn = 1, dModel = 2`. -/
def exampleDynamicProjWeights : DynamicNodeProjWeights 2 1 2 2 2 where
  wKDyn := fun _ ↦ Matrix.of fun _ _ ↦ 1
  wVDyn := fun _ ↦ Matrix.of fun _ _ ↦ 1
  wKLogitDyn := Matrix.of fun _ _ ↦ 1

private lemma projHead0_mulVec (g : Fin 2 × Fin 2 → ℝ) (i : Fin 2) :
    (Matrix.of fun r (p : Fin 2 × Fin 2) ↦ if p.1 = 0 ∧ p.2 = r then (1 : ℝ) else 0).mulVec g i =
      g (0, i) := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma exampleRefactored_encode_coord0 (j : Fin 4) :
    backboneEncode exampleRefactoredWeights Real.tanh exampleNodes4 j 0 =
      let x1 := exampleNodes4 j 0 +
        singleHeadAttention (exampleNodes4 j) exampleNodes4 exampleNodes4 (fun _ ↦ false) 0
      x1 + Real.tanh x1 := by
  have hid : ∀ z : Fin 2 → ℝ, (⟨1, 0⟩ : NeuralNetwork.AffineLayer 2 2).eval z = z := fun z ↦ by
    ext c; simp
  simp only [backboneEncode_def, exampleRefactoredWeights, mhaEncoderEval_cons, mhaEncoderEval_nil,
    mhaLayerEval_def, multiHeadSelfAttention_apply, multiHeadAttentionProj_def,
    multiHeadAttention_def, hid, Matrix.one_mulVec, AffineNormParams.eval_apply, one_mul,
    Pi.zero_apply, add_zero, Pi.add_apply, NeuralNetwork.multidimAct_apply, projHead0_mulVec]

private lemma exampleNodes4_attn_coord0_bounds (q : Fin 2 → ℝ) :
    0 < singleHeadAttention q exampleNodes4 exampleNodes4 (fun _ ↦ false) 0 ∧
      singleHeadAttention q exampleNodes4 exampleNodes4 (fun _ ↦ false) 0 < 5 := by
  set w := maskedSoftmax (fun _ : Fin 4 ↦ false) (fun l ↦ scaledDotScore q (exampleNodes4 l))
  have hw_pos : ∀ k : Fin 4, 0 < w k := fun k ↦ maskedSoftmax_pos_of_not_mask _ rfl
  have hw_sum : w 0 + w 1 + w 2 + w 3 = 1 := by
    have hs : ∑ k : Fin 4, w k = 1 := sum_maskedSoftmax_eq_one (fun _ : Fin 4 ↦ false)
      (fun l ↦ scaledDotScore q (exampleNodes4 l)) ⟨0, rfl⟩
    rwa [Fin.sum_univ_four] at hs
  have hval : singleHeadAttention q exampleNodes4 exampleNodes4 (fun _ ↦ false) 0 =
      5 * (w 2 + w 3) := by
    rw [singleHeadAttention_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    change w 0 * 0 + w 1 * 0 + w 2 * 5 + w 3 * 5 = 5 * (w 2 + w 3); ring
  rw [hval]
  exact ⟨by linarith [hw_pos 2, hw_pos 3], by linarith [hw_pos 0, hw_pos 1]⟩

/-- Non-degeneracy verification for `exampleRefactoredWeights` on `n = 4, dModel = 2`:
masked node `0` receives probability `0`, unmasked probabilities sum to `1`, distinct unmasked
customer nodes receive strictly ordered probabilities `0 < p_1 < p_2`, and the Critic predicts a
strictly positive state value `1 < V`. -/
theorem exampleRefactoredWeights_nondegenerate :
    let qCtx : Fin 2 → ℝ := ![1, 0]
    let p := actorDist exampleRefactoredWeights Real.tanh exampleNodes4 qCtx exampleMask4
    p 0 = 0 ∧ (∑ j : Fin 4, p j) = 1 ∧ 0 < p 1 ∧ p 1 < p 2 ∧
      1 < criticEval exampleRefactoredWeights Real.tanh exampleNodes4 qCtx exampleMask4 := by
  dsimp only
  set qCtx : Fin 2 → ℝ := ![1, 0]
  set h := backboneEncode exampleRefactoredWeights Real.tanh exampleNodes4
  set qGl := decoderGlimpse exampleRefactoredWeights.decoder h qCtx exampleMask4
  set u : Fin 4 → ℝ := fun l ↦
    clippedDotScore exampleRefactoredWeights.clipBound qGl
      (exampleRefactoredWeights.decoder.wKLogit.mulVec (h l))
  have hm0 : exampleMask4 0 = true := rfl
  have hm1 : exampleMask4 1 = false := rfl
  have hm2 : exampleMask4 2 = false := rfl
  have hh_pos : ∀ j : Fin 4, 0 < h j 0 := fun j ↦ by
    have hb := (exampleNodes4_attn_coord0_bounds (exampleNodes4 j)).1
    have hn : 0 ≤ exampleNodes4 j 0 := by fin_cases j <;> norm_num [exampleNodes4]
    have hx1 : 0 < exampleNodes4 j 0 +
        singleHeadAttention (exampleNodes4 j) exampleNodes4 exampleNodes4 (fun _ ↦ false) 0 :=
      by linarith
    have ht : 0 < Real.tanh (exampleNodes4 j 0 +
        singleHeadAttention (exampleNodes4 j) exampleNodes4 exampleNodes4 (fun _ ↦ false) 0) :=
      by simpa using strictMono_tanh hx1
    rw [show h j 0 = _ from exampleRefactored_encode_coord0 j]; dsimp only; linarith
  have hh12 : h 1 0 < h 2 0 := by
    have hb1 := (exampleNodes4_attn_coord0_bounds (exampleNodes4 1)).2
    have hb2 := (exampleNodes4_attn_coord0_bounds (exampleNodes4 2)).1
    have hx12 : exampleNodes4 1 0 +
        singleHeadAttention (exampleNodes4 1) exampleNodes4 exampleNodes4 (fun _ ↦ false) 0 <
        exampleNodes4 2 0 +
        singleHeadAttention (exampleNodes4 2) exampleNodes4 exampleNodes4 (fun _ ↦ false) 0 := by
      have hn1 : exampleNodes4 1 0 = 0 := rfl
      have hn2 : exampleNodes4 2 0 = 5 := rfl
      linarith
    have ht12 := strictMono_tanh hx12
    rw [show h 1 0 = _ from exampleRefactored_encode_coord0 1,
      show h 2 0 = _ from exampleRefactored_encode_coord0 2]
    dsimp only; linarith
  have hqGl0 : qGl 0 = singleHeadAttention qCtx h h exampleMask4 0 := by
    simp only [qGl, decoderGlimpse_def, exampleRefactoredWeights, multiHeadAttention_def,
      Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
  have hqGl1 : qGl 1 = 0 := by
    simp [qGl, decoderGlimpse_def, exampleRefactoredWeights, multiHeadAttention_def,
      Matrix.mulVec, dotProduct]
  have hqGl0_pos : 0 < qGl 0 := by
    rw [hqGl0, singleHeadAttention_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    have ha1 : 0 < maskedSoftmax exampleMask4 (fun l ↦ scaledDotScore qCtx (h l)) 1 :=
      maskedSoftmax_pos_of_not_mask _ hm1
    nlinarith [maskedSoftmax_nonneg exampleMask4 (fun l ↦ scaledDotScore qCtx (h l)) 0,
      maskedSoftmax_nonneg exampleMask4 (fun l ↦ scaledDotScore qCtx (h l)) 2,
      maskedSoftmax_nonneg exampleMask4 (fun l ↦ scaledDotScore qCtx (h l)) 3,
      hh_pos 0, hh_pos 1, hh_pos 2, hh_pos 3]
  refine ⟨maskedSoftmax_eq_zero_of_mask u hm0, sum_maskedSoftmax_eq_one exampleMask4 u ⟨1, hm1⟩,
    maskedSoftmax_pos_of_not_mask u hm1, ?_, ?_⟩
  · have hsc : scaledDotScore qGl (h 1) < scaledDotScore qGl (h 2) := by
      rw [scaledDotScore_def, scaledDotScore_def]
      refine div_lt_div_of_pos_right ?_ (Real.sqrt_pos.mpr (by norm_num))
      simp only [dotProduct, Fin.sum_univ_two, hqGl1, zero_mul, add_zero]
      exact mul_lt_mul_of_pos_left hh12 hqGl0_pos
    have hu12 : u 1 < u 2 := by
      have hc10 : (0 : ℝ) < 10 := by norm_num
      simpa [u, exampleRefactoredWeights, Matrix.one_mulVec] using
        (clippedDotScore_lt_clippedDotScore_iff hc10 qGl (h 1) qGl (h 2)).mpr hsc
    have hp2_pos : 0 < maskedSoftmax exampleMask4 u 2 := maskedSoftmax_pos_of_not_mask u hm2
    have hdiv : maskedSoftmax exampleMask4 u 1 / maskedSoftmax exampleMask4 u 2 < 1 := by
      rw [maskedSoftmax_div_maskedSoftmax u hm1 hm2, Real.exp_lt_one_iff]; linarith
    exact (div_lt_one hp2_pos).mp hdiv
  · change 1 < criticValue exampleRefactoredWeights.critic1 exampleRefactoredWeights.critic2
      Real.tanh qGl
    have hc : criticValue exampleRefactoredWeights.critic1 exampleRefactoredWeights.critic2
        Real.tanh qGl = 2 * Real.tanh (qGl 0 + 1) + Real.tanh (qGl 1 + 1) + 1 := by
      simp only [criticValue_def, exampleRefactoredWeights, NeuralNetwork.AffineLayer.eval_apply,
        NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_two]
      norm_num
    rw [hc]
    have ht0 : 0 < Real.tanh (qGl 0 + 1) := by
      simpa using strictMono_tanh (by linarith : (0 : ℝ) < qGl 0 + 1)
    have ht1 : 0 < Real.tanh (qGl 1 + 1) := by
      rw [hqGl1, zero_add]; simpa using strictMono_tanh zero_lt_one
    linarith

end PointerAndCachedEncoder

end

end Papers.arxiv_2303_13117
