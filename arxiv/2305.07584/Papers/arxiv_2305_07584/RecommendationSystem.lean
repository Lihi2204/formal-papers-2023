module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biqian Feng, Chenyuan Feng, Daquan Feng,
   Yongpeng Wu, Xiang-Gen Xia, "Proactive Content Caching Scheme in Urban Vehicular Networks",
   arXiv:2305.07584 (v1), https://arxiv.org/abs/2305.07584. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_07584.CachingModel

/-!
# HFL-based Multi-Step SASRec Content Recommendation System

This module formalizes the modified multi-step SASRec recommendation model and Hierarchical
Federated Learning (HFL) training algorithm from `arXiv:2305.07584v1` (Section 5, Equations
(15)–(20), Figures 4–5, Algorithm 1), reusing canonical `NeuralNetwork.scaledDotProductAttention`,
`NeuralNetwork.causalMask`, `NeuralNetwork.LayerNormAffine`, `NeuralNetwork.layerNorm`, and
`NeuralNetwork.FeedForwardSublayer` from `PaperLib`:

1. **Multi-step SASRec architecture**: zero-padded item + positional embeddings (`sasrecEmbed`),
   causal self-attention (`sasrecSelfAttention`), two-layer ReLU FFN (`sasrecFfn`), direct and
   Pre-LN residual blocks (`sasrecDirectBlock`, `SasrecBlock`, `sasrecResidualBlock`,
   `sasrecStack`), sigmoid request probabilities (`sasrecOutputProb`), and binary cross-entropy
   loss (`sasrecBceObjective`, `sasrecBceLoss`), together with causal invariance, `(0, 1)` bounds,
   nonnegativity, and continuity.
2. **Hierarchical Federated Learning (Alg. 1, Eq. (20))**: RSU and cluster vehicle partitions
   (`rsuVehicles`, `clusterVehicles`, `sum_clusterVehicles_eq_sum_clusterRsus`), synchronous HFL
   update (`hflSasrecStep`, `hflSasrecIter`), RSU/MBS synchronization invariants
   (`hflSasrecStep_rsu_sync`, `hflSasrecStep_mbs_sync`), weighted RSU-average equivalence
   (`hflSasrecStep_mbs_eq_weighted_rsu_avg`), and non-vacuity witness
   (`exists_hflSasrec_sync_witness`).

## Source correspondence

- `FINAL_VERSION.tex`: Section 5
  (`\label{Recommendation System Scheme}`, Eqs. (15)–(20), Figs. 4–5, Algorithm 1
  `\label{ContentPrediction}`).

## Formalization Notes

- Equation (20) and Algorithm 1 write `κ | κ₁` and `κ | κ₁κ₂` for modulo remainders `κ % κ₁` and
  `κ % (κ₁ * κ₂)`, and Step 11 of Algorithm 1 applies `Sigmoid` to `r̂_{I,f}^v` even though
  Equation (18) already includes `Sigmoid`.
-/

namespace Papers.arxiv_2305_07584

public section

noncomputable section

section SasrecAndHfl

/-- Zero-padded item embedding plus positional embedding mapping `seq : Fin K → Fin (F + 1)`
to `Fin K → Fin d → ℝ`. -/
def sasrecEmbed {K F d : ℕ} (itemEmbed : Fin (F + 1) → Fin d → ℝ)
    (posEmbed : Fin K → Fin d → ℝ) (seq : Fin K → Fin (F + 1)) : Fin K → Fin d → ℝ :=
  fun i ↦ (if seq i = 0 then 0 else itemEmbed (seq i)) + posEmbed i

theorem sasrecEmbed_def {K F d : ℕ} (itemEmbed : Fin (F + 1) → Fin d → ℝ)
    (posEmbed : Fin K → Fin d → ℝ) (seq : Fin K → Fin (F + 1)) :
    sasrecEmbed itemEmbed posEmbed seq =
      fun i ↦ (if seq i = 0 then 0 else itemEmbed (seq i)) + posEmbed i := by
  unfold sasrecEmbed; rfl

@[simp]
theorem sasrecEmbed_apply {K F d : ℕ} (itemEmbed : Fin (F + 1) → Fin d → ℝ)
    (posEmbed : Fin K → Fin d → ℝ) (seq : Fin K → Fin (F + 1)) (i : Fin K) :
    sasrecEmbed itemEmbed posEmbed seq i =
      (if seq i = 0 then 0 else itemEmbed (seq i)) + posEmbed i := by
  unfold sasrecEmbed; rfl

/-- At a zero-padded token `seq i = 0`, `sasrecEmbed` reduces to `posEmbed i`. -/
theorem sasrecEmbed_pad {K F d : ℕ} (itemEmbed : Fin (F + 1) → Fin d → ℝ)
    (posEmbed : Fin K → Fin d → ℝ) (seq : Fin K → Fin (F + 1)) {i : Fin K}
    (hi : seq i = 0) : sasrecEmbed itemEmbed posEmbed seq i = posEmbed i := by
  rw [sasrecEmbed_apply, ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), zero_add]

/-- When `itemEmbed 0 = 0`, `sasrecEmbed` equals `itemEmbed (seq i) + posEmbed i`. -/
theorem sasrecEmbed_eq_of_zero_pad {K F d : ℕ} {itemEmbed : Fin (F + 1) → Fin d → ℝ}
    (h0 : itemEmbed 0 = 0) (posEmbed : Fin K → Fin d → ℝ) (seq : Fin K → Fin (F + 1))
    (i : Fin K) : sasrecEmbed itemEmbed posEmbed seq i = itemEmbed (seq i) + posEmbed i := by
  by_cases hi : seq i = 0
  · rw [sasrecEmbed_pad itemEmbed posEmbed seq hi, hi, h0, zero_add]
  · rw [sasrecEmbed_apply, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]

/-- Causal self-attention sublayer using `NeuralNetwork.scaledDotProductAttention` with
`NeuralNetwork.causalMask K` and right-projected queries, keys, and values `E W^Q, E W^K, E W^V`.
-/
def sasrecSelfAttention {K d : ℕ} (wq wk wv : Matrix (Fin d) (Fin d) ℝ)
    (E : Fin K → Fin d → ℝ) : Fin K → Fin d → ℝ :=
  NeuralNetwork.scaledDotProductAttention (NeuralNetwork.causalMask K)
    (fun i ↦ wq.transpose.mulVec (E i))
    (fun i ↦ wk.transpose.mulVec (E i))
    (fun i ↦ wv.transpose.mulVec (E i))

theorem sasrecSelfAttention_def {K d : ℕ} (wq wk wv : Matrix (Fin d) (Fin d) ℝ)
    (E : Fin K → Fin d → ℝ) :
    sasrecSelfAttention wq wk wv E =
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.causalMask K)
        (fun i ↦ wq.transpose.mulVec (E i))
        (fun i ↦ wk.transpose.mulVec (E i))
        (fun i ↦ wv.transpose.mulVec (E i)) := by
  unfold sasrecSelfAttention; rfl

private lemma sasrecSelfAttention_eq_attentionHead {K d : ℕ} (wq wk wv : Matrix (Fin d) (Fin d) ℝ)
    (E : Fin K → Fin d → ℝ) :
    sasrecSelfAttention wq wk wv E =
      NeuralNetwork.AttentionHead.eval
        ⟨⟨wq.transpose, 0⟩, ⟨wk.transpose, 0⟩, ⟨wv.transpose, 0⟩⟩
        (NeuralNetwork.causalMask K) E E := by
  ext i a
  simp [sasrecSelfAttention_def, NeuralNetwork.AttentionHead.eval_apply,
    NeuralNetwork.AffineLayer.eval_def]

/-- Autoregressive causal invariance of `sasrecSelfAttention`: future positions `j > i` do not
affect row `i`. -/
theorem sasrecSelfAttention_causal_congr {K d : ℕ} (wq wk wv : Matrix (Fin d) (Fin d) ℝ)
    {E E' : Fin K → Fin d → ℝ} {i : Fin K} (hE : ∀ j : Fin K, j.val ≤ i.val → E j = E' j) :
    sasrecSelfAttention wq wk wv E i = sasrecSelfAttention wq wk wv E' i := by
  rw [sasrecSelfAttention_def, sasrecSelfAttention_def]
  exact NeuralNetwork.scaledDotProductAttention_causalMask_congr
    (congrArg wq.transpose.mulVec (hE i le_rfl))
    (fun j hj ↦ congrArg wk.transpose.mulVec (hE j hj))
    (fun j hj ↦ congrArg wv.transpose.mulVec (hE j hj))

/-- `sasrecSelfAttention wq wk wv` is `ContDiff ℝ k` on `Fin K → Fin d → ℝ` for every `k`. -/
theorem contDiff_sasrecSelfAttention {K d : ℕ} (wq wk wv : Matrix (Fin d) (Fin d) ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (sasrecSelfAttention (K := K) wq wk wv) := by
  let H : NeuralNetwork.AttentionHead d d d :=
    ⟨⟨wq.transpose, 0⟩, ⟨wk.transpose, 0⟩, ⟨wv.transpose, 0⟩⟩
  have hcd := H.contDiff_eval_self (m := K) (r := k) (fun i ↦ NeuralNetwork.causalMask_nonempty i)
  have hfun : sasrecSelfAttention (K := K) wq wk wv =
      fun X : Fin K → Fin d → ℝ ↦ H.eval (NeuralNetwork.causalMask K) X X :=
    funext fun X ↦ sasrecSelfAttention_eq_attentionHead wq wk wv X
  rw [hfun]; exact hcd

/-- `sasrecSelfAttention wq wk wv` is continuous on `Fin K → Fin d → ℝ`. -/
theorem continuous_sasrecSelfAttention {K d : ℕ} (wq wk wv : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (sasrecSelfAttention (K := K) wq wk wv) :=
  (contDiff_sasrecSelfAttention wq wk wv (k := 0)).continuous

/-- Point-wise two-layer ReLU feed-forward network `ReLU(S_i W₁ + b₁) W₂ + b₂`, implemented via
`NeuralNetwork.FeedForwardSublayer`. -/
def sasrecFfn {K d : ℕ} (w1 : Matrix (Fin d) (Fin d) ℝ) (b1 : Fin d → ℝ)
    (w2 : Matrix (Fin d) (Fin d) ℝ) (b2 : Fin d → ℝ) (S : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  NeuralNetwork.FeedForwardSublayer.evalSeq ⟨⟨w1.transpose, b1⟩, ⟨w2.transpose, b2⟩⟩
    NeuralNetwork.relu S

theorem sasrecFfn_def {K d : ℕ} (w1 : Matrix (Fin d) (Fin d) ℝ) (b1 : Fin d → ℝ)
    (w2 : Matrix (Fin d) (Fin d) ℝ) (b2 : Fin d → ℝ) (S : Fin K → Fin d → ℝ) :
    sasrecFfn w1 b1 w2 b2 S = fun i ↦
      w2.transpose.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
        (w1.transpose.mulVec (S i) + b1)) + b2 := by
  unfold sasrecFfn; ext i a
  simp [NeuralNetwork.FeedForwardSublayer.evalSeq_apply,
    NeuralNetwork.FeedForwardSublayer.eval_apply, NeuralNetwork.AffineLayer.eval_def]

@[simp]
theorem sasrecFfn_apply {K d : ℕ} (w1 : Matrix (Fin d) (Fin d) ℝ) (b1 : Fin d → ℝ)
    (w2 : Matrix (Fin d) (Fin d) ℝ) (b2 : Fin d → ℝ) (S : Fin K → Fin d → ℝ) (i : Fin K) :
    sasrecFfn w1 b1 w2 b2 S i =
      w2.transpose.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
        (w1.transpose.mulVec (S i) + b1)) + b2 :=
  congrFun (sasrecFfn_def w1 b1 w2 b2 S) i

/-- Continuity of `sasrecFfn` on `Fin K → Fin d → ℝ`. -/
theorem continuous_sasrecFfn {K d : ℕ} (w1 : Matrix (Fin d) (Fin d) ℝ) (b1 : Fin d → ℝ)
    (w2 : Matrix (Fin d) (Fin d) ℝ) (b2 : Fin d → ℝ) :
    Continuous (sasrecFfn (K := K) w1 b1 w2 b2) := by
  let F : NeuralNetwork.FeedForwardSublayer d d := ⟨⟨w1.transpose, b1⟩, ⟨w2.transpose, b2⟩⟩
  have hfun : sasrecFfn (K := K) w1 b1 w2 b2 =
      fun S i ↦ F.fc2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (F.fc1.eval (S i))) := by
    ext S i a
    simp [sasrecFfn_apply, F, NeuralNetwork.AffineLayer.eval_def]
  rw [hfun]
  exact continuous_pi fun i ↦ F.fc2.continuous_eval.comp
    ((NeuralNetwork.continuous_multidimAct NeuralNetwork.continuous_relu).comp
      (F.fc1.continuous_eval.comp (continuous_apply i)))

/-- Direct SASRec self-attention followed by point-wise ReLU feed-forward block. -/
def sasrecDirectBlock {K d : ℕ} (wq wk wv w1 : Matrix (Fin d) (Fin d) ℝ) (b1 : Fin d → ℝ)
    (w2 : Matrix (Fin d) (Fin d) ℝ) (b2 : Fin d → ℝ) (E : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  sasrecFfn w1 b1 w2 b2 (sasrecSelfAttention wq wk wv E)

theorem sasrecDirectBlock_def {K d : ℕ} (wq wk wv w1 : Matrix (Fin d) (Fin d) ℝ)
    (b1 : Fin d → ℝ) (w2 : Matrix (Fin d) (Fin d) ℝ) (b2 : Fin d → ℝ) (E : Fin K → Fin d → ℝ) :
    sasrecDirectBlock wq wk wv w1 b1 w2 b2 E =
      sasrecFfn w1 b1 w2 b2 (sasrecSelfAttention wq wk wv E) := by
  unfold sasrecDirectBlock; rfl

/-- Autoregressive causal invariance for `sasrecDirectBlock`. -/
theorem sasrecDirectBlock_causal_congr {K d : ℕ} (wq wk wv w1 : Matrix (Fin d) (Fin d) ℝ)
    (b1 : Fin d → ℝ) (w2 : Matrix (Fin d) (Fin d) ℝ) (b2 : Fin d → ℝ)
    {E E' : Fin K → Fin d → ℝ} {i : Fin K} (hE : ∀ j : Fin K, j.val ≤ i.val → E j = E' j) :
    sasrecDirectBlock wq wk wv w1 b1 w2 b2 E i =
      sasrecDirectBlock wq wk wv w1 b1 w2 b2 E' i := by
  rw [sasrecDirectBlock_def, sasrecDirectBlock_def, sasrecFfn_apply, sasrecFfn_apply,
    sasrecSelfAttention_causal_congr wq wk wv hE]

/-- Parameters of one Pre-LN SASRec residual block (`Figure 4(b)`). -/
@[ext]
structure SasrecBlock (d : ℕ) where
  /-- Pre-attention affine layer normalization module. -/
  norm1 : NeuralNetwork.LayerNormAffine d
  /-- Query projection matrix. -/
  wq : Matrix (Fin d) (Fin d) ℝ
  /-- Key projection matrix. -/
  wk : Matrix (Fin d) (Fin d) ℝ
  /-- Value projection matrix. -/
  wv : Matrix (Fin d) (Fin d) ℝ
  /-- Pre-FFN affine layer normalization module. -/
  norm2 : NeuralNetwork.LayerNormAffine d
  /-- First FFN linear layer weight matrix. -/
  w1 : Matrix (Fin d) (Fin d) ℝ
  /-- First FFN bias vector. -/
  b1 : Fin d → ℝ
  /-- Second FFN linear layer weight matrix. -/
  w2 : Matrix (Fin d) (Fin d) ℝ
  /-- Second FFN bias vector. -/
  b2 : Fin d → ℝ

/-- Pre-LN residual SASRec block: `LayerNorm -> SA -> Add -> LayerNorm -> FFN -> Add`. -/
def sasrecResidualBlock {K d : ℕ} (ε : ℝ) (blk : SasrecBlock d) (X : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  let mid := fun k ↦ X k + sasrecSelfAttention blk.wq blk.wk blk.wv
    (fun j ↦ blk.norm1.eval ε (X j)) k
  fun k ↦ mid k + sasrecFfn blk.w1 blk.b1 blk.w2 blk.b2
    (fun j ↦ blk.norm2.eval ε (mid j)) k

theorem sasrecResidualBlock_def {K d : ℕ} (ε : ℝ) (blk : SasrecBlock d) (X : Fin K → Fin d → ℝ) :
    sasrecResidualBlock ε blk X =
      let mid := fun k ↦ X k + sasrecSelfAttention blk.wq blk.wk blk.wv
        (fun j ↦ blk.norm1.eval ε (X j)) k
      fun k ↦ mid k + sasrecFfn blk.w1 blk.b1 blk.w2 blk.b2
        (fun j ↦ blk.norm2.eval ε (mid j)) k := by
  unfold sasrecResidualBlock; rfl

/-- Autoregressive causal invariance of `sasrecResidualBlock`. -/
theorem sasrecResidualBlock_causal_congr {K d : ℕ} (ε : ℝ) (blk : SasrecBlock d)
    {X X' : Fin K → Fin d → ℝ} {i : Fin K} (hX : ∀ j : Fin K, j.val ≤ i.val → X j = X' j) :
    sasrecResidualBlock ε blk X i = sasrecResidualBlock ε blk X' i := by
  rw [sasrecResidualBlock_def, sasrecResidualBlock_def]; dsimp only
  have hmid : ∀ j : Fin K, j.val ≤ i.val →
      (X j + sasrecSelfAttention blk.wq blk.wk blk.wv
        (fun k ↦ blk.norm1.eval ε (X k)) j) =
      (X' j + sasrecSelfAttention blk.wq blk.wk blk.wv
        (fun k ↦ blk.norm1.eval ε (X' k)) j) := fun j hj ↦ by
    have hX_le : ∀ r : Fin K, r.val ≤ j.val →
        blk.norm1.eval ε (X r) = blk.norm1.eval ε (X' r) :=
      fun r hr ↦ congrArg (blk.norm1.eval ε) (hX r (le_trans hr hj))
    rw [hX j hj, sasrecSelfAttention_causal_congr blk.wq blk.wk blk.wv hX_le]
  rw [sasrecFfn_apply, sasrecFfn_apply, hmid i le_rfl]

/-- Continuity of `sasrecResidualBlock ε blk` whenever `0 < ε`. -/
theorem continuous_sasrecResidualBlock {K d : ℕ} {ε : ℝ} (hε : 0 < ε) (blk : SasrecBlock d) :
    Continuous (sasrecResidualBlock (K := K) ε blk) := by
  have hnorm1 : Continuous (fun X : Fin K → Fin d → ℝ ↦
      fun j ↦ blk.norm1.eval ε (X j)) :=
    continuous_pi fun j ↦
      (blk.norm1.contDiff_eval hε (r := 0)).continuous.comp (continuous_apply j)
  have hmid : Continuous (fun X : Fin K → Fin d → ℝ ↦
      fun k ↦ X k + sasrecSelfAttention blk.wq blk.wk blk.wv
        (fun j ↦ blk.norm1.eval ε (X j)) k) :=
    continuous_pi fun k ↦ (continuous_apply k).add ((continuous_apply k).comp
      ((continuous_sasrecSelfAttention blk.wq blk.wk blk.wv).comp hnorm1))
  have hnorm2 : Continuous (fun mid : Fin K → Fin d → ℝ ↦
      fun j ↦ blk.norm2.eval ε (mid j)) :=
    continuous_pi fun j ↦
      (blk.norm2.contDiff_eval hε (r := 0)).continuous.comp (continuous_apply j)
  have hffn : Continuous (fun X : Fin K → Fin d → ℝ ↦
      sasrecFfn blk.w1 blk.b1 blk.w2 blk.b2 (fun j ↦ blk.norm2.eval ε
        (X j + sasrecSelfAttention blk.wq blk.wk blk.wv
          (fun r ↦ blk.norm1.eval ε (X r)) j))) :=
    (continuous_sasrecFfn blk.w1 blk.b1 blk.w2 blk.b2).comp (hnorm2.comp hmid)
  have hfn : sasrecResidualBlock (K := K) ε blk = fun X k ↦
      (X k + sasrecSelfAttention blk.wq blk.wk blk.wv
        (fun j ↦ blk.norm1.eval ε (X j)) k) +
      sasrecFfn blk.w1 blk.b1 blk.w2 blk.b2 (fun j ↦ blk.norm2.eval ε
        (X j + sasrecSelfAttention blk.wq blk.wk blk.wv
          (fun r ↦ blk.norm1.eval ε (X r)) j)) k := by
    ext X k j; rw [sasrecResidualBlock_def]
  rw [hfn]
  refine continuous_pi fun k ↦ ?_
  exact ((continuous_apply k).comp hmid).add ((continuous_apply k).comp hffn)

/-- Stacked Pre-LN SASRec residual blocks applied sequentially to an input representation. -/
def sasrecStack {K d : ℕ} (ε : ℝ) (blocks : List (SasrecBlock d)) (X : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  blocks.foldl (fun acc blk ↦ sasrecResidualBlock ε blk acc) X

@[simp]
theorem sasrecStack_nil {K d : ℕ} (ε : ℝ) (X : Fin K → Fin d → ℝ) :
    sasrecStack ε ([] : List (SasrecBlock d)) X = X := by unfold sasrecStack; rfl

@[simp]
theorem sasrecStack_cons {K d : ℕ} (ε : ℝ) (blk : SasrecBlock d) (rest : List (SasrecBlock d))
    (X : Fin K → Fin d → ℝ) :
    sasrecStack ε (blk :: rest) X = sasrecStack ε rest (sasrecResidualBlock ε blk X) := by
  unfold sasrecStack; rfl

/-- Autoregressive causal invariance across an arbitrary stack of SASRec residual blocks. -/
theorem sasrecStack_causal_congr {K d : ℕ} (ε : ℝ) (blocks : List (SasrecBlock d))
    {X X' : Fin K → Fin d → ℝ} {i : Fin K} (hX : ∀ j : Fin K, j.val ≤ i.val → X j = X' j) :
    sasrecStack ε blocks X i = sasrecStack ε blocks X' i := by
  induction blocks generalizing X X' with
  | nil => exact hX i le_rfl
  | cons blk rest ih =>
    rw [sasrecStack_cons, sasrecStack_cons]
    exact ih fun j hj ↦ sasrecResidualBlock_causal_congr ε blk fun r hr ↦ hX r (le_trans hr hj)

/-- Continuity of stacked SASRec blocks whenever `0 < ε`. -/
theorem continuous_sasrecStack {K d : ℕ} {ε : ℝ} (hε : 0 < ε) (blocks : List (SasrecBlock d)) :
    Continuous (sasrecStack (K := K) ε blocks) := by
  induction blocks with
  | nil =>
    have hfun : sasrecStack (K := K) ε ([] : List (SasrecBlock d)) = id := by ext X i j; simp
    rw [hfun]; exact continuous_id
  | cons blk rest ih =>
    have hfun : sasrecStack (K := K) ε (blk :: rest) =
        fun X ↦ sasrecStack ε rest (sasrecResidualBlock ε blk X) := by ext X i j; simp
    rw [hfun]; exact ih.comp (continuous_sasrecResidualBlock hε blk)

/-- Sigmoid recommendation score `σ(⟨F_i, M_{f+1}⟩)` for content item `f : Fin F` at step `i`.
-/
def sasrecOutputProb {F d : ℕ} (itemEmbed : Fin (F + 1) → Fin d → ℝ) (feat : Fin d → ℝ)
    (f : Fin F) : ℝ :=
  Real.sigmoid (∑ j : Fin d, feat j * itemEmbed f.succ j)

theorem sasrecOutputProb_def {F d : ℕ} (itemEmbed : Fin (F + 1) → Fin d → ℝ) (feat : Fin d → ℝ)
    (f : Fin F) :
    sasrecOutputProb itemEmbed feat f =
      Real.sigmoid (∑ j : Fin d, feat j * itemEmbed f.succ j) := by
  unfold sasrecOutputProb; rfl

/-- Every Sigmoid recommendation probability lies strictly in `(0, 1)`. -/
theorem sasrecOutputProb_mem_Ioo {F d : ℕ} (itemEmbed : Fin (F + 1) → Fin d → ℝ)
    (feat : Fin d → ℝ) (f : Fin F) : sasrecOutputProb itemEmbed feat f ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [sasrecOutputProb_def]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- End-to-end causal invariance of stacked SASRec output probabilities. -/
theorem sasrecStack_outputProb_causal_congr {K F d : ℕ} (ε : ℝ)
    (blocks : List (SasrecBlock d)) (itemEmbed : Fin (F + 1) → Fin d → ℝ)
    (posEmbed : Fin K → Fin d → ℝ) {seq seq' : Fin K → Fin (F + 1)} {i : Fin K}
    (hseq : ∀ j : Fin K, j.val ≤ i.val → seq j = seq' j) (f : Fin F) :
    sasrecOutputProb itemEmbed
        (sasrecStack ε blocks (sasrecEmbed itemEmbed posEmbed seq) i) f =
      sasrecOutputProb itemEmbed
        (sasrecStack ε blocks (sasrecEmbed itemEmbed posEmbed seq') i) f := by
  have hfeat : sasrecStack ε blocks (sasrecEmbed itemEmbed posEmbed seq) i =
      sasrecStack ε blocks (sasrecEmbed itemEmbed posEmbed seq') i :=
    sasrecStack_causal_congr ε blocks fun j hj ↦ by
      rw [sasrecEmbed_apply, sasrecEmbed_apply, hseq j hj]
  rw [hfeat]

/-- Binary cross-entropy log-likelihood objective `ℒ^{rec}` across all vehicles and steps. -/
def sasrecBceObjective {V K F : ℕ} (rHat : Fin V → Fin K → Fin F → ℝ)
    (posTargets : Fin V → Fin K → Finset (Fin F)) (seqItems : Fin V → Finset (Fin F)) : ℝ :=
  ∑ v : Fin V, ∑ i : Fin K,
    ((∑ f ∈ posTargets v i, Real.log (rHat v i f)) +
     (∑ f ∈ Finset.univ \ seqItems v, Real.log (1 - rHat v i f)))

/-- Negated nonnegative binary cross-entropy loss `-ℒ^{rec}`. -/
def sasrecBceLoss {V K F : ℕ} (rHat : Fin V → Fin K → Fin F → ℝ)
    (posTargets : Fin V → Fin K → Finset (Fin F)) (seqItems : Fin V → Finset (Fin F)) : ℝ :=
  -sasrecBceObjective rHat posTargets seqItems

theorem sasrecBceObjective_def {V K F : ℕ} (rHat : Fin V → Fin K → Fin F → ℝ)
    (posTargets : Fin V → Fin K → Finset (Fin F)) (seqItems : Fin V → Finset (Fin F)) :
    sasrecBceObjective rHat posTargets seqItems =
      ∑ v : Fin V, ∑ i : Fin K,
        ((∑ f ∈ posTargets v i, Real.log (rHat v i f)) +
         (∑ f ∈ Finset.univ \ seqItems v, Real.log (1 - rHat v i f))) := by
  unfold sasrecBceObjective; rfl

theorem sasrecBceLoss_def {V K F : ℕ} (rHat : Fin V → Fin K → Fin F → ℝ)
    (posTargets : Fin V → Fin K → Finset (Fin F)) (seqItems : Fin V → Finset (Fin F)) :
    sasrecBceLoss rHat posTargets seqItems = -sasrecBceObjective rHat posTargets seqItems := by
  unfold sasrecBceLoss; rfl

/-- Whenever all predicted probabilities lie in `(0, 1)`, `sasrecBceObjective` is `≤ 0`. -/
theorem sasrecBceObjective_nonpos {V K F : ℕ} {rHat : Fin V → Fin K → Fin F → ℝ}
    (hr : ∀ v i f, rHat v i f ∈ Set.Ioo (0 : ℝ) 1)
    (posTargets : Fin V → Fin K → Finset (Fin F)) (seqItems : Fin V → Finset (Fin F)) :
    sasrecBceObjective rHat posTargets seqItems ≤ 0 := by
  rw [sasrecBceObjective_def]
  refine Finset.sum_nonpos fun v _ ↦ Finset.sum_nonpos fun i _ ↦ add_nonpos
    (Finset.sum_nonpos fun f _ ↦ (Real.log_neg (hr v i f).1 (hr v i f).2).le)
    (Finset.sum_nonpos fun f _ ↦
      (Real.log_neg (sub_pos.mpr (hr v i f).2) (sub_lt_self 1 (hr v i f).1)).le)

/-- Negated BCE loss `sasrecBceLoss` is nonnegative whenever all probabilities lie in `(0, 1)`.
-/
theorem sasrecBceLoss_nonneg {V K F : ℕ} {rHat : Fin V → Fin K → Fin F → ℝ}
    (hr : ∀ v i f, rHat v i f ∈ Set.Ioo (0 : ℝ) 1)
    (posTargets : Fin V → Fin K → Finset (Fin F)) (seqItems : Fin V → Finset (Fin F)) :
    0 ≤ sasrecBceLoss rHat posTargets seqItems := by
  rw [sasrecBceLoss_def]; exact neg_nonneg.mpr (sasrecBceObjective_nonpos hr posTargets seqItems)

/-- Set of vehicles served by RSU `r`. -/
def rsuVehicles {V R : ℕ} (vehicleRsu : Fin V → Fin R) (r : Fin R) : Finset (Fin V) :=
  Finset.univ.filter fun v ↦ vehicleRsu v = r

/-- Set of vehicles in MBS cluster `m`. -/
def clusterVehicles {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    (m : Fin M) : Finset (Fin V) :=
  Finset.univ.filter fun v ↦ localMbs (vehicleRsu v) = m

theorem rsuVehicles_def {V R : ℕ} (vehicleRsu : Fin V → Fin R) (r : Fin R) :
    rsuVehicles vehicleRsu r = Finset.univ.filter fun v ↦ vehicleRsu v = r := by
  unfold rsuVehicles; rfl

theorem clusterVehicles_def {M R V : ℕ} (localMbs : Fin R → Fin M)
    (vehicleRsu : Fin V → Fin R) (m : Fin M) :
    clusterVehicles localMbs vehicleRsu m =
      Finset.univ.filter fun v ↦ localMbs (vehicleRsu v) = m := by
  unfold clusterVehicles; rfl

@[simp]
theorem mem_rsuVehicles {V R : ℕ} {vehicleRsu : Fin V → Fin R} {r : Fin R} {v : Fin V} :
    v ∈ rsuVehicles vehicleRsu r ↔ vehicleRsu v = r := by rw [rsuVehicles_def]; simp

@[simp]
theorem mem_clusterVehicles {M R V : ℕ} {localMbs : Fin R → Fin M}
    {vehicleRsu : Fin V → Fin R} {m : Fin M} {v : Fin V} :
    v ∈ clusterVehicles localMbs vehicleRsu m ↔ localMbs (vehicleRsu v) = m := by
  rw [clusterVehicles_def]; simp

/-- Partition sum over all vehicles in cluster `m` grouped by the cluster's RSUs. -/
theorem sum_clusterVehicles_eq_sum_clusterRsus {Θ : Type*} [AddCommMonoid Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    (m : Fin M) (g : Fin V → Θ) :
    ∑ v ∈ clusterVehicles localMbs vehicleRsu m, g v =
      ∑ r ∈ clusterRsus localMbs m, ∑ v ∈ rsuVehicles vehicleRsu r, g v := by
  have hpart : clusterVehicles localMbs vehicleRsu m =
      (clusterRsus localMbs m).biUnion (rsuVehicles vehicleRsu) := by
    ext v; simp only [mem_clusterVehicles, Finset.mem_biUnion, mem_clusterRsus, mem_rsuVehicles]
    exact ⟨fun h ↦ ⟨vehicleRsu v, h, rfl⟩, fun ⟨r, hr, hv⟩ ↦ hv ▸ hr⟩
  rw [hpart, Finset.sum_biUnion]
  intro r₁ _ r₂ _ hne
  change Disjoint (rsuVehicles vehicleRsu r₁) (rsuVehicles vehicleRsu r₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂; rw [mem_rsuVehicles] at hv₁ hv₂; exact hne (hv₁.symm.trans hv₂)

/-- Single step of Hierarchical Federated Learning (HFL) for SASRec at step `κ`:
local gradient descent when `κ % κ₁ ≠ 0`, RSU averaging when `κ % κ₁ = 0 ∧ κ % (κ₁ * κ₂) ≠ 0`,
and MBS cluster averaging when `κ % (κ₁ * κ₂) = 0`. -/
def hflSasrecStep {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    (κ₁ κ₂ : ℕ) (η : ℝ) (gradL : Fin V → Θ → Θ) (κ : ℕ) (θ : Fin V → Θ) : Fin V → Θ :=
  fun v ↦
    if κ % κ₁ ≠ 0 then
      θ v - η • gradL v (θ v)
    else if κ % (κ₁ * κ₂) ≠ 0 then
      let Vrm := rsuVehicles vehicleRsu (vehicleRsu v)
      ((Vrm.card : ℝ)⁻¹) • ∑ v' ∈ Vrm, θ v'
    else
      let Vm := clusterVehicles localMbs vehicleRsu (localMbs (vehicleRsu v))
      ((Vm.card : ℝ)⁻¹) • ∑ v' ∈ Vm, θ v'

theorem hflSasrecStep_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    (κ₁ κ₂ : ℕ) (η : ℝ) (gradL : Fin V → Θ → Θ) (κ : ℕ) (θ : Fin V → Θ) :
    hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ =
      fun v ↦
        if κ % κ₁ ≠ 0 then θ v - η • gradL v (θ v)
        else if κ % (κ₁ * κ₂) ≠ 0 then
          ((rsuVehicles vehicleRsu (vehicleRsu v)).card : ℝ)⁻¹ •
            ∑ v' ∈ rsuVehicles vehicleRsu (vehicleRsu v), θ v'
        else
          ((clusterVehicles localMbs vehicleRsu (localMbs (vehicleRsu v))).card : ℝ)⁻¹ •
            ∑ v' ∈ clusterVehicles localMbs vehicleRsu (localMbs (vehicleRsu v)), θ v' := by
  unfold hflSasrecStep; rfl

/-- Iterated HFL-based SASRec trajectory `κ ↦ θ(κ)` from initial models `θ₀`. -/
def hflSasrecIter {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    (κ₁ κ₂ : ℕ) (η : ℝ) (gradL : Fin V → Θ → Θ) (θ₀ : Fin V → Θ) : ℕ → Fin V → Θ
  | 0 => θ₀
  | κ + 1 => hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL (κ + 1)
      (hflSasrecIter localMbs vehicleRsu κ₁ κ₂ η gradL θ₀ κ)

@[simp]
theorem hflSasrecIter_zero {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    (κ₁ κ₂ : ℕ) (η : ℝ) (gradL : Fin V → Θ → Θ) (θ₀ : Fin V → Θ) :
    hflSasrecIter localMbs vehicleRsu κ₁ κ₂ η gradL θ₀ 0 = θ₀ := by unfold hflSasrecIter; rfl

@[simp]
theorem hflSasrecIter_succ {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    (κ₁ κ₂ : ℕ) (η : ℝ) (gradL : Fin V → Θ → Θ) (θ₀ : Fin V → Θ) (κ : ℕ) :
    hflSasrecIter localMbs vehicleRsu κ₁ κ₂ η gradL θ₀ (κ + 1) =
      hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL (κ + 1)
        (hflSasrecIter localMbs vehicleRsu κ₁ κ₂ η gradL θ₀ κ) := by
  rw [hflSasrecIter]

/-- In a local update step (`κ % κ₁ ≠ 0`), each vehicle updates via local gradient descent. -/
theorem hflSasrecStep_local {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    {κ₁ κ₂ κ : ℕ} (hκ : κ % κ₁ ≠ 0) (η : ℝ) (gradL : Fin V → Θ → Θ)
    (θ : Fin V → Θ) (v : Fin V) :
    hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v = θ v - η • gradL v (θ v) := by
  rw [hflSasrecStep_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ (h hκ).elim

private lemma avg_const_eq {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {α : Type*} (s : Finset α) (hs : s.Nonempty) (c : Θ) (g : α → Θ) (hg : ∀ x ∈ s, g x = c) :
    ((s.card : ℝ)⁻¹) • ∑ x ∈ s, g x = c := by
  rw [Finset.sum_congr rfl hg, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.card_pos.ne'), one_smul]

/-- In an RSU aggregation step (`κ % κ₁ = 0` and `κ % (κ₁ * κ₂) ≠ 0`), all vehicles in RSU `r`
receive the exact same RSU-averaged model, and the RSU average is preserved. -/
theorem hflSasrecStep_rsu_sync {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    {κ₁ κ₂ κ : ℕ} (h1 : κ % κ₁ = 0) (h2 : κ % (κ₁ * κ₂) ≠ 0)
    (η : ℝ) (gradL : Fin V → Θ → Θ) (θ : Fin V → Θ) (r : Fin R) :
    (∀ v₁ v₂ : Fin V, vehicleRsu v₁ = r → vehicleRsu v₂ = r →
      hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v₁ =
        hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v₂) ∧
    ((rsuVehicles vehicleRsu r).Nonempty →
      ((rsuVehicles vehicleRsu r).card : ℝ)⁻¹ •
        ∑ v ∈ rsuVehicles vehicleRsu r, hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v =
      ((rsuVehicles vehicleRsu r).card : ℝ)⁻¹ • ∑ v ∈ rsuVehicles vehicleRsu r, θ v) := by
  have hval : ∀ v : Fin V, vehicleRsu v = r →
      hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v =
        ((rsuVehicles vehicleRsu r).card : ℝ)⁻¹ • ∑ v' ∈ rsuVehicles vehicleRsu r, θ v' := by
    intro v hv; rw [hflSasrecStep_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ (h h1).elim), ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), hv]
  exact ⟨fun v₁ v₂ h₁ h₂ ↦ (hval v₁ h₁).trans (hval v₂ h₂).symm, fun hne ↦
    avg_const_eq _ hne _ _ fun v hv ↦ hval v (mem_rsuVehicles.mp hv)⟩

/-- In an MBS aggregation step (`κ % (κ₁ * κ₂) = 0`), all vehicles in cluster `m` receive the
exact same cluster-averaged model, and the cluster average is preserved. -/
theorem hflSasrecStep_mbs_sync {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    {κ₁ κ₂ κ : ℕ} (h12 : κ % (κ₁ * κ₂) = 0)
    (η : ℝ) (gradL : Fin V → Θ → Θ) (θ : Fin V → Θ) (m : Fin M) :
    (∀ v₁ v₂ : Fin V, localMbs (vehicleRsu v₁) = m → localMbs (vehicleRsu v₂) = m →
      hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v₁ =
        hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v₂) ∧
    ((clusterVehicles localMbs vehicleRsu m).Nonempty →
      ((clusterVehicles localMbs vehicleRsu m).card : ℝ)⁻¹ •
        ∑ v ∈ clusterVehicles localMbs vehicleRsu m,
          hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v =
      ((clusterVehicles localMbs vehicleRsu m).card : ℝ)⁻¹ •
        ∑ v ∈ clusterVehicles localMbs vehicleRsu m, θ v) := by
  have h1 : κ % κ₁ = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right κ₁ κ₂) (Nat.dvd_of_mod_eq_zero h12))
  have hval : ∀ v : Fin V, localMbs (vehicleRsu v) = m →
      hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v =
        ((clusterVehicles localMbs vehicleRsu m).card : ℝ)⁻¹ •
          ∑ v' ∈ clusterVehicles localMbs vehicleRsu m, θ v' := by
    intro v hv; rw [hflSasrecStep_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ (h h1).elim), ite_eq_right_iff.mpr (fun h ↦ (h h12).elim),
      hv]
  exact ⟨fun v₁ v₂ h₁ h₂ ↦ (hval v₁ h₁).trans (hval v₂ h₂).symm, fun hne ↦
    avg_const_eq _ hne _ _ fun v hv ↦ hval v (mem_clusterVehicles.mp hv)⟩

/-- When vehicles in each RSU `r` share model `θRsu r`, the MBS cluster average equals the
vehicle-count-weighted average of RSU models. -/
theorem hflSasrecStep_mbs_eq_weighted_rsu_avg {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {M R V : ℕ} (localMbs : Fin R → Fin M) (vehicleRsu : Fin V → Fin R)
    {κ₁ κ₂ κ : ℕ} (h12 : κ % (κ₁ * κ₂) = 0)
    (η : ℝ) (gradL : Fin V → Θ → Θ) {θ : Fin V → Θ} {θRsu : Fin R → Θ}
    (hagree : ∀ v, θ v = θRsu (vehicleRsu v)) (v₀ : Fin V) {m : Fin M}
    (hm : localMbs (vehicleRsu v₀) = m) :
    hflSasrecStep localMbs vehicleRsu κ₁ κ₂ η gradL κ θ v₀ =
      ((clusterVehicles localMbs vehicleRsu m).card : ℝ)⁻¹ •
        ∑ r ∈ clusterRsus localMbs m, ((rsuVehicles vehicleRsu r).card : ℝ) • θRsu r := by
  have h1 : κ % κ₁ = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right κ₁ κ₂) (Nat.dvd_of_mod_eq_zero h12))
  rw [hflSasrecStep_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ (h h1).elim), ite_eq_right_iff.mpr (fun h ↦ (h h12).elim), hm]
  congr 1; rw [sum_clusterVehicles_eq_sum_clusterRsus]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [hagree v, mem_rsuVehicles.mp hv], Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ]

/-- Non-vacuity witness for HFL-based SASRec synchronization across 2 MBSs, 3 RSUs, and 4
vehicles with `κ₁ = 2, κ₂ = 2`. -/
theorem exists_hflSasrec_sync_witness :
    ∃ (localMbs : Fin 3 → Fin 2) (vehicleRsu : Fin 4 → Fin 3) (θ₀ : Fin 4 → ℝ),
      let traj := hflSasrecIter localMbs vehicleRsu 2 2 (1 / 10 : ℝ) (fun _ _ ↦ 0) θ₀
      traj 2 0 = traj 2 1 ∧ traj 2 0 ≠ traj 2 2 ∧ traj 4 0 = traj 4 1 ∧
      traj 4 1 = traj 4 2 ∧ traj 4 0 = 4 ∧ traj 4 3 = 10 := by
  let localMbs : Fin 3 → Fin 2 := ![0, 0, 1]
  let vehicleRsu : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  let θ₀ : Fin 4 → ℝ := ![1, 3, 8, 10]
  let traj := hflSasrecIter localMbs vehicleRsu 2 2 (1 / 10 : ℝ) (fun _ _ ↦ 0) θ₀
  refine ⟨localMbs, vehicleRsu, θ₀, ?_⟩
  have hstep : ∀ k : ℕ, traj (k + 1) =
      hflSasrecStep localMbs vehicleRsu 2 2 (1 / 10 : ℝ) (fun _ _ ↦ 0) (k + 1) (traj k) :=
    fun k ↦ hflSasrecIter_succ localMbs vehicleRsu 2 2 (1 / 10 : ℝ) (fun _ _ ↦ 0) θ₀ k
  have h1 : ∀ v, traj 1 v = θ₀ v := fun v ↦ by
    have h1eq : traj 1 = hflSasrecStep localMbs vehicleRsu 2 2 (1 / 10 : ℝ) (fun _ _ ↦ 0) 1 θ₀ :=
      (hstep 0).trans (by rw [show traj 0 = θ₀ from hflSasrecIter_zero ..])
    rw [h1eq, hflSasrecStep_local _ _ (by decide : 1 % 2 ≠ 0)]; simp
  have hrsu2 : ∀ v : Fin 4, traj 2 v = ((rsuVehicles vehicleRsu (vehicleRsu v)).card : ℝ)⁻¹ *
      ∑ v' ∈ rsuVehicles vehicleRsu (vehicleRsu v), traj 1 v' := fun v ↦ by
    rw [hstep 1, hflSasrecStep_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ (h (by decide : 2 % 2 = 0)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h (by decide : 2 % (2 * 2) ≠ 0)).elim)]; rfl
  have h2_0 : traj 2 0 = 2 := by
    have hs : rsuVehicles vehicleRsu (vehicleRsu 0) = ({0, 1} : Finset (Fin 4)) := by
      ext v; fin_cases v <;> simp [vehicleRsu]
    rw [hrsu2 0, hs]; simp [h1 0, h1 1, θ₀]; norm_num
  have h2_1 : traj 2 1 = 2 := by
    have hsync := (hflSasrecStep_rsu_sync localMbs vehicleRsu (by decide : 2 % 2 = 0)
      (by decide : 2 % (2 * 2) ≠ 0) (1 / 10 : ℝ) (fun _ _ ↦ 0) (traj 1) 0).1 1 0 rfl rfl
    exact ((congrFun (hstep 1) 1).trans hsync).trans ((congrFun (hstep 1) 0).symm.trans h2_0)
  have h2_2 : traj 2 2 = 8 := by
    have hs : rsuVehicles vehicleRsu (vehicleRsu 2) = ({2} : Finset (Fin 4)) := by
      ext v; fin_cases v <;> simp [vehicleRsu]
    rw [hrsu2 2, hs]; simp [h1 2, θ₀]
  have h2_3 : traj 2 3 = 10 := by
    have hs : rsuVehicles vehicleRsu (vehicleRsu 3) = ({3} : Finset (Fin 4)) := by
      ext v; fin_cases v <;> simp [vehicleRsu]
    rw [hrsu2 3, hs]; simp [h1 3, θ₀]
  have h3 : ∀ v, traj 3 v = traj 2 v := fun v ↦ by
    rw [hstep 2, hflSasrecStep_local _ _ (by decide : 3 % 2 ≠ 0)]; simp
  have hmbs4 : ∀ v : Fin 4, traj 4 v =
      ((clusterVehicles localMbs vehicleRsu (localMbs (vehicleRsu v))).card : ℝ)⁻¹ *
        ∑ v' ∈ clusterVehicles localMbs vehicleRsu (localMbs (vehicleRsu v)), traj 3 v' :=
    fun v ↦ by
      rw [hstep 3, hflSasrecStep_def]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ (h (by decide : 4 % 2 = 0)).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h (by decide : 4 % (2 * 2) = 0)).elim)]; rfl
  have h4_0 : traj 4 0 = 4 := by
    have hs : clusterVehicles localMbs vehicleRsu (localMbs (vehicleRsu 0)) =
        ({0, 1, 2} : Finset (Fin 4)) := by
      ext v; fin_cases v <;> simp [localMbs, vehicleRsu]
    rw [hmbs4 0, hs]; simp [h3 0, h3 1, h3 2, h2_0, h2_1, h2_2]; norm_num
  have h4_1 : traj 4 1 = 4 := by
    have hsync := (hflSasrecStep_mbs_sync localMbs vehicleRsu (by decide : 4 % (2 * 2) = 0)
      (1 / 10 : ℝ) (fun _ _ ↦ 0) (traj 3) 0).1 1 0 rfl rfl
    exact ((congrFun (hstep 3) 1).trans hsync).trans ((congrFun (hstep 3) 0).symm.trans h4_0)
  have h4_2 : traj 4 2 = 4 := by
    have hsync := (hflSasrecStep_mbs_sync localMbs vehicleRsu (by decide : 4 % (2 * 2) = 0)
      (1 / 10 : ℝ) (fun _ _ ↦ 0) (traj 3) 0).1 2 0 rfl rfl
    exact ((congrFun (hstep 3) 2).trans hsync).trans ((congrFun (hstep 3) 0).symm.trans h4_0)
  have h4_3 : traj 4 3 = 10 := by
    have hs : clusterVehicles localMbs vehicleRsu (localMbs (vehicleRsu 3)) =
        ({3} : Finset (Fin 4)) := by ext v; fin_cases v <;> simp [localMbs, vehicleRsu]
    rw [hmbs4 3, hs]; simp [h3 3, h2_3]
  refine ⟨h2_0.trans h2_1.symm, ?_, h4_0.trans h4_1.symm, h4_1.trans h4_2.symm, h4_0, h4_3⟩
  change traj 2 0 ≠ traj 2 2; rw [h2_0, h2_2]; norm_num

end SasrecAndHfl

end

end

end Papers.arxiv_2305_07584
