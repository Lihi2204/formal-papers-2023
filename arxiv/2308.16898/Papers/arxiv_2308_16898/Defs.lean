module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v1), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Definitions, Assumptions, and Conjectures for "Transformers as Support Vector Machines"

Foundational definitions, optimization formulations, structural assumptions, separating cones,
and the overparameterization conjecture from Davoud Ataee Tarzanagh, Yingcong Li, Christos
Thrampoulidis, and Samet Oymak, *"Transformers as Support Vector Machines"* (`arXiv:2308.16898v1`).

## Main declarations

- **Softmax and attention**: `softmaxVec`, `maskedSoftmaxVec`, `causalSoftmaxVec`, `attnLogits`,
  `attnProbs`, `attnOutput`, `maskedAttnOutput`, `causalAttnOutput`, `selfAttnQuery`, with
  positivity, simplex-sum, and `convexHull` containment theorems.
- **ERM, GD, and regularization paths**: `linearHead`, `IsBinaryLabel`, `empRiskGen`, `empRiskW`,
  `empRiskKQ`, `gdIterateW`, `gdIterateKQ`, `IsRegPathW`, `IsRegPathKQ`, `seqEmpRiskW`,
  `seqEmpRiskKQ`, `causalEmpRiskW`, `IsConicSeqRegPath`.
- **Token scores and attention SVMs**: `tokenScoreGen`, `tokenScore`, `IsOptimalToken`,
  `IsUniqueOptimalToken`, `SeparatesTokens`, `IsAttSVM`, `IsAttSVMStar`, `IsKQSVM`,
  `IsNormRankSVM`, `SeqSeparatesTokens`, `IsSeqAttSVM`, `CausalSeparatesTokens`,
  `IsCausalAttSVM`, `GenSeparatesTokens`, `IsGenSVM`.
- **Assumptions, cones, and conjecture**: `LossAssumptionRaw`, `LossAssumption`,
  `AllSupportTokens`, `EqualNonOptimalScores`, `TokenScoreAssumption`, `InitialGradSeparating`,
  `globalSepConeMain`, `globalSepSphere`, `globalSepCone`, `localCorrSphere`, `localCorrCone`,
  `neighborTokens`, `IsLocallyOptimalIndices`, `HasNonemptyNeighborsWhenHigh`,
  `seqNeighborTokens`, `IsSeqLocallyOptimalIndices`, `HasNonemptySeqNeighborsWhenHigh`,
  `AllOptNeighborAssumption`, `OverparamGlobalConvergenceConjecture`, `lowScoreTokens`,
  `highScoreTokens`, `separatingCone`, `seqSeparatingCone`, `HeadPreservesTopScore`,
  `linearHead_preservesTopScore`.

## Source correspondence

- `sections/prelim.tex`: `\eqref{eqn:erm:w}` (`empRiskW`),
  `\eqref{eqn:erm:kq}` (`empRiskKQ`), `\eqref{GD-W}` (`gdIterateW`), `\eqref{GD-QK}`
  (`gdIterateKQ`), `\eqref{RP-W}` (`IsRegPathW`), `\eqref{RP-QK}` (`IsRegPathKQ`), Definition 1
  (`\label{score def}`: `tokenScore`, `IsOptimalToken`, `IsUniqueOptimalToken`),
  `\eqref{eqn:sattnsvm}` (`SeparatesTokens`, `IsAttSVM`), `\eqref{eqn:qk:svm}` (`IsKQSVM`), and
  `\eqref{eqn:sattnsvmst}` (`IsAttSVMStar`).
- `sections/inductive_bias.tex`: Assumption A (`\label{assum:loss:prope}`:
  `LossAssumptionRaw`, `LossAssumption`).
- `sections/sa-gd-converge.tex`: Assumption B (`\label{assum:token}`:
  `AllSupportTokens`, `EqualNonOptimalScores`, `TokenScoreAssumption`),
  `\eqref{eqn:con:nabla0:main}` / `\eqref{eqn:con:nabla0}` (`globalSepConeMain`,
  `globalSepSphere`, `globalSepCone`), and Assumption C (`\label{assum:nabla0}`:
  `InitialGradSeparating`).
- `sections/sa-local-gd.tex`: Definition 2 (`\label{def loc opt}`:
  `neighborTokens`, `IsLocallyOptimalIndices`, `HasNonemptyNeighborsWhenHigh`) and
  `\eqref{eqn:coneofw:r:main}` / `\eqref{eqn:coneofw:r}` (`localCorrSphere`, `localCorrCone`).
- `sections/overparam.tex`: Assumption D (`\label{assume:all_opt_supp}`:
  `AllOptNeighborAssumption`) and the global convergence conjecture (`sections/overparam.tex:34`,
  `OverparamGlobalConvergenceConjecture`).
- `sections/local-reg-path.tex` and `supp/reg_path_analysis.tex`:
  `\eqref{dmattnsvm}` (`IsNormRankSVM`), Definition 3 and Definition 5
  (`\label{HL cone def}`: `lowScoreTokens`, `highScoreTokens`, `separatingCone`,
  `seqSeparatingCone`), Assumption E (`\label{ass cvx seq}`: `HeadPreservesTopScore`), and conic
  regularization paths (`IsConicSeqRegPath`).
- `sections/multitoken.tex`: `\eqref{eqn:mattnsvm}` (`GenSeparatesTokens`,
  `IsGenSVM`).
- `sections/extensions.tex` and `supp/reg_path.tex`: `\eqref{serm-w}` (`seqEmpRiskW`),
  `\eqref{serm-kq}` (`seqEmpRiskKQ`),
  `\eqref{cslattnsvm}` (`causalEmpRiskW`, `CausalSeparatesTokens`, `IsCausalAttSVM`),
  `\eqref{seqattnsvm}` (`SeqSeparatesTokens`, `IsSeqAttSVM`), and Definition 4
  (`\label{seq loc opt}`: `seqNeighborTokens`, `IsSeqLocallyOptimalIndices`,
  `HasNonemptySeqNeighborsWhenHigh`).

## Formalization Notes

1. **Assumption A derivative-negativity omission (`sections/inductive_bias.tex`)**: Assumption A
requires $\ell : \mathbb{R} \to \mathbb{R}$ to be
   strictly decreasing with bounded, locally Lipschitz derivative on bounded intervals, without
   explicitly requiring $\ell'(u) < 0$. Under this raw condition (`LossAssumptionRaw`), a
   strictly decreasing $C^{1,1}$ loss such as $\ell(u) = -u^3$ satisfies every clause while having
   $\ell'(0) = 0$, creating stationary points at $W = 0$ and invalidating the strict gradient
   bounds in `supp/proof_convergence.tex` (e.g. `\eqref{eqn:bound:lprim}`). `LossAssumption` adds
   `∀ u, deriv ℓ u < 0`, while `LossAssumptionRaw` preserves the verbatim hypothesis.
2. **Definition 2 / Definition 4 empty-neighbor edge case (`sections/sa-local-gd.tex`;
`supp/reg_path.tex`)**: When the active-margin
   neighbor set $\mathcal{T}_i$ (or $\mathcal{T}_{ik}$) is empty even though higher-score tokens
   exist (`highScoreTokens` is nonempty), $\forall t \in \mathcal{T}_i, \gamma_{i\alpha_i} >
   \gamma_{it}$ holds vacuously while `lowScoreTokens` can be empty, preventing
   $W^{\mathrm{mm},\alpha}$ from entering `separatingCone`. `HasNonemptyNeighborsWhenHigh` and
   `HasNonemptySeqNeighborsWhenHigh` supply non-vacuity whenever higher-score tokens exist, and
   `separatingCone` / `seqSeparatingCone` guard the inner condition with
   `(highScoreTokens ...).Nonempty → ...` so that when no higher-score tokens exist (including
   $T = 1$), the cone reduces to `{W | W.rank ≤ m}`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Softmax and Attention Mechanisms -/

section SoftmaxAndAttention

/-- Softmax probability vector $\mathbb{S}(u)_t = e^{u_t} / \sum_j e^{u_j}$ on `Fin T → ℝ`. -/
noncomputable def softmaxVec {T : ℕ} (u : Fin T → ℝ) : Fin T → ℝ := Finset.univ.softmax u

/-- Masked softmax probability vector supported on `mask : Finset (Fin T)`, zero outside `mask`.
-/
noncomputable def maskedSoftmaxVec {T : ℕ} (mask : Finset (Fin T)) (u : Fin T → ℝ) : Fin T → ℝ :=
  fun t ↦ if t ∈ mask then mask.softmax u t else 0

/-- Autoregressive causal softmax vector $\mathbb{S}_k(u)$, supported on `{t | t.val ≤ k.val}`.
-/
noncomputable def causalSoftmaxVec {T : ℕ} (k : Fin T) (u : Fin T → ℝ) : Fin T → ℝ :=
  maskedSoftmaxVec (NeuralNetwork.causalMask T k) u

section SoftmaxVecLemmas

variable {T : ℕ} (u : Fin T → ℝ)

lemma softmaxVec_def : softmaxVec u = Finset.univ.softmax u := rfl
@[simp, grind =]
lemma softmaxVec_apply (t : Fin T) :
    softmaxVec u t = Real.exp (u t) / ∑ j : Fin T, Real.exp (u j) :=
  Finset.softmax_apply Finset.univ u t

theorem softmaxVec_nonneg (t : Fin T) : 0 ≤ softmaxVec u t := Finset.softmax_nonneg Finset.univ u t
theorem softmaxVec_pos (hT : 0 < T) (t : Fin T) : 0 < softmaxVec u t :=
  Finset.softmax_pos (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩) u t
theorem softmaxVec_le_one (t : Fin T) : softmaxVec u t ≤ 1 :=
  Finset.softmax_le_one u (Finset.mem_univ t)
@[grind =]
theorem sum_softmaxVec (hT : 0 < T) : ∑ t : Fin T, softmaxVec u t = 1 :=
  Finset.sum_softmax (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩) u
theorem softmaxVec_add_const (c : ℝ) : softmaxVec (fun t ↦ u t + c) = softmaxVec u :=
  Finset.softmax_add_const Finset.univ u c
theorem isSimplexWeightOn_softmaxVec (hT : 0 < T) : Finset.univ.IsSimplexWeightOn (softmaxVec u) :=
  Finset.isSimplexWeightOn_softmax (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩) u

lemma maskedSoftmaxVec_def (mask : Finset (Fin T)) :
    maskedSoftmaxVec mask u = fun t ↦ if t ∈ mask then mask.softmax u t else 0 := rfl
@[grind =]
lemma maskedSoftmaxVec_of_mem {mask : Finset (Fin T)} {t : Fin T} (ht : t ∈ mask) :
    maskedSoftmaxVec mask u t = mask.softmax u t := by simp [maskedSoftmaxVec_def, ht]
@[simp, grind =]
lemma maskedSoftmaxVec_of_notMem {mask : Finset (Fin T)} {t : Fin T} (ht : t ∉ mask) :
    maskedSoftmaxVec mask u t = 0 := by simp [maskedSoftmaxVec_def, ht]
@[simp]
theorem maskedSoftmaxVec_univ : maskedSoftmaxVec Finset.univ u = softmaxVec u := by
  ext t; simp [maskedSoftmaxVec_def, Finset.softmax_apply]

theorem maskedSoftmaxVec_nonneg (mask : Finset (Fin T)) (t : Fin T) :
    0 ≤ maskedSoftmaxVec mask u t := by
  by_cases ht : t ∈ mask
  · rw [maskedSoftmaxVec_of_mem u ht]; exact Finset.softmax_nonneg mask u t
  · rw [maskedSoftmaxVec_of_notMem u ht]
theorem maskedSoftmaxVec_pos {mask : Finset (Fin T)} (hmask : mask.Nonempty) {t : Fin T}
    (ht : t ∈ mask) : 0 < maskedSoftmaxVec mask u t := by
  rw [maskedSoftmaxVec_of_mem u ht]; exact Finset.softmax_pos hmask u t
theorem maskedSoftmaxVec_le_one (mask : Finset (Fin T)) (t : Fin T) :
    maskedSoftmaxVec mask u t ≤ 1 := by
  by_cases ht : t ∈ mask
  · rw [maskedSoftmaxVec_of_mem u ht]; exact Finset.softmax_le_one u ht
  · rw [maskedSoftmaxVec_of_notMem u ht]; norm_num
@[simp, grind =]
theorem sum_maskedSoftmaxVec {mask : Finset (Fin T)} (hmask : mask.Nonempty) :
    ∑ t ∈ mask, maskedSoftmaxVec mask u t = 1 :=
  (Finset.sum_congr rfl fun _ ht ↦ maskedSoftmaxVec_of_mem u ht).trans
    (Finset.sum_softmax hmask u)
theorem sum_univ_maskedSoftmaxVec {mask : Finset (Fin T)} (hmask : mask.Nonempty) :
    ∑ t : Fin T, maskedSoftmaxVec mask u t = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ mask) fun _ _ ht ↦ maskedSoftmaxVec_of_notMem u ht]
  exact sum_maskedSoftmaxVec u hmask

lemma causalSoftmaxVec_def (k : Fin T) :
    causalSoftmaxVec k u = maskedSoftmaxVec (NeuralNetwork.causalMask T k) u := rfl
lemma causalSoftmaxVec_of_le {k t : Fin T} (ht : t.val ≤ k.val) :
    causalSoftmaxVec k u t = (NeuralNetwork.causalMask T k).softmax u t :=
  maskedSoftmaxVec_of_mem u (NeuralNetwork.mem_causalMask_iff.mpr ht)
@[simp, grind =]
lemma causalSoftmaxVec_of_gt {k t : Fin T} (ht : k.val < t.val) : causalSoftmaxVec k u t = 0 :=
  maskedSoftmaxVec_of_notMem u (mt NeuralNetwork.mem_causalMask_iff.mp (Nat.not_le_of_gt ht))
theorem causalSoftmaxVec_nonneg (k : Fin T) (t : Fin T) : 0 ≤ causalSoftmaxVec k u t :=
  maskedSoftmaxVec_nonneg u (NeuralNetwork.causalMask T k) t
theorem causalSoftmaxVec_pos {k t : Fin T} (ht : t.val ≤ k.val) : 0 < causalSoftmaxVec k u t :=
  maskedSoftmaxVec_pos u (NeuralNetwork.causalMask_nonempty k)
    (NeuralNetwork.mem_causalMask_iff.mpr ht)
@[simp, grind =]
theorem sum_causalSoftmaxVec (k : Fin T) : ∑ t : Fin T, causalSoftmaxVec k u t = 1 :=
  sum_univ_maskedSoftmaxVec u (NeuralNetwork.causalMask_nonempty k)

end SoftmaxVecLemmas

/-- Pre-softmax attention logits `X *ᵥ (W *ᵥ z) ∈ ℝ^T`. -/
def attnLogits {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) : Fin T → ℝ := X *ᵥ (W *ᵥ z)

/-- Softmax attention weights $\mathbb{S}(X W z) \in \mathbb{R}^T$. -/
noncomputable def attnProbs {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) : Fin T → ℝ := softmaxVec (attnLogits X W z)

/-- Single-query attention output vector $X^\top \mathbb{S}(X W z) \in \mathbb{R}^d$. -/
noncomputable def attnOutput {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : Fin d → ℝ := Xᵀ *ᵥ attnProbs X W z

/-- Masked attention output vector $X^\top \mathrm{maskedSoftmax}(X W z) \in \mathbb{R}^d$. -/
noncomputable def maskedAttnOutput {T d : ℕ} (mask : Finset (Fin T))
    (X : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  Xᵀ *ᵥ maskedSoftmaxVec mask (attnLogits X W z)

/-- Causal attention output $X^\top \mathbb{S}_k(X W z) \in \mathbb{R}^d$ at step `k`. -/
noncomputable def causalAttnOutput {T d : ℕ} (k : Fin T) (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  maskedAttnOutput (NeuralNetwork.causalMask T k) X W z

/-- Self-attention query specialization $z_i \gets x_{i, 0}$ selecting the first token of `X i`.
-/
def selfAttnQuery {n T d : ℕ} (hT : 0 < T) (X : Fin n → Matrix (Fin T) (Fin d) ℝ) :
    Fin n → (Fin d → ℝ) := fun i ↦ X i ⟨0, hT⟩

section AttnLemmas

variable {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ)

lemma attnLogits_def : attnLogits X W z = X *ᵥ (W *ᵥ z) := rfl

@[simp, grind =]
lemma attnLogits_apply (t : Fin T) : attnLogits X W z t = X t ⬝ᵥ (W *ᵥ z) := rfl

lemma attnProbs_def : attnProbs X W z = softmaxVec (attnLogits X W z) := rfl
@[simp, grind =]
lemma attnProbs_apply (t : Fin T) :
    attnProbs X W z t =
      Real.exp (X t ⬝ᵥ (W *ᵥ z)) / ∑ j : Fin T, Real.exp (X j ⬝ᵥ (W *ᵥ z)) :=
  softmaxVec_apply (attnLogits X W z) t
theorem attnProbs_nonneg (t : Fin T) : 0 ≤ attnProbs X W z t :=
  softmaxVec_nonneg (attnLogits X W z) t
theorem attnProbs_pos (hT : 0 < T) (t : Fin T) : 0 < attnProbs X W z t :=
  softmaxVec_pos (attnLogits X W z) hT t
theorem attnProbs_le_one (t : Fin T) : attnProbs X W z t ≤ 1 :=
  softmaxVec_le_one (attnLogits X W z) t
@[grind =]
theorem sum_attnProbs (hT : 0 < T) : ∑ t : Fin T, attnProbs X W z t = 1 :=
  sum_softmaxVec (attnLogits X W z) hT

lemma attnOutput_def : attnOutput X W z = Xᵀ *ᵥ attnProbs X W z := rfl
theorem attnOutput_eq_sum_smul : attnOutput X W z = ∑ t : Fin T, attnProbs X W z t • X t := by
  ext j
  simp only [attnOutput_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem attnOutput_mem_convexHull (hT : 0 < T) :
    attnOutput X W z ∈ convexHull ℝ (Set.range X) := by
  rw [attnOutput_eq_sum_smul]
  exact (convex_convexHull ℝ (Set.range X)).sum_mem
    (fun t _ ↦ attnProbs_nonneg X W z t) (sum_attnProbs X W z hT)
    (fun t _ ↦ subset_convexHull ℝ (Set.range X) ⟨t, rfl⟩)

lemma maskedAttnOutput_def (mask : Finset (Fin T)) :
    maskedAttnOutput mask X W z = Xᵀ *ᵥ maskedSoftmaxVec mask (attnLogits X W z) := rfl
theorem maskedAttnOutput_eq_sum_smul (mask : Finset (Fin T)) :
    maskedAttnOutput mask X W z =
      ∑ t ∈ mask, maskedSoftmaxVec mask (attnLogits X W z) t • X t := by
  ext j
  simp only [maskedAttnOutput_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  symm
  refine (Finset.sum_subset (Finset.subset_univ mask) fun _ _ ht ↦ ?_).trans
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  simp [maskedSoftmaxVec_of_notMem _ ht]
@[simp]
theorem maskedAttnOutput_univ : maskedAttnOutput Finset.univ X W z = attnOutput X W z := by
  simp [maskedAttnOutput_def, attnOutput_def, attnProbs_def]

lemma causalAttnOutput_def (k : Fin T) :
    causalAttnOutput k X W z = maskedAttnOutput (NeuralNetwork.causalMask T k) X W z := rfl

end AttnLemmas

lemma selfAttnQuery_def {n T d : ℕ} (hT : 0 < T) (X : Fin n → Matrix (Fin T) (Fin d) ℝ) :
    selfAttnQuery hT X = fun i ↦ X i ⟨0, hT⟩ := rfl
@[simp, grind =]
lemma selfAttnQuery_apply {n T d : ℕ} (hT : 0 < T) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (i : Fin n) : selfAttnQuery hT X i = X i ⟨0, hT⟩ := rfl

end SoftmaxAndAttention

/-! ### 2. Empirical Risk Minimization, Gradient Descent, and Regularization Paths -/

section ERMAndOptimization

/-- Linear prediction head $h(x) = v^\top x$ parameterized by `v : Fin d → ℝ`. -/
def linearHead {d : ℕ} (v : Fin d → ℝ) (x : Fin d → ℝ) : ℝ := v ⬝ᵥ x

lemma linearHead_def {d : ℕ} (v : Fin d → ℝ) (x : Fin d → ℝ) : linearHead v x = v ⬝ᵥ x := rfl
@[simp, grind =]
lemma linearHead_apply {d : ℕ} (v : Fin d → ℝ) (x : Fin d → ℝ) : linearHead v x = v ⬝ᵥ x := rfl

private lemma dotProduct_sum {ι : Type*} {d : ℕ} (v : Fin d → ℝ) (s : Finset ι)
    (f : ι → (Fin d → ℝ)) : v ⬝ᵥ (∑ t ∈ s, f t) = ∑ t ∈ s, v ⬝ᵥ f t := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

theorem linearHead_sum {ι : Type*} {d : ℕ} (v : Fin d → ℝ) (s : Finset ι)
    (f : ι → (Fin d → ℝ)) : linearHead v (∑ t ∈ s, f t) = ∑ t ∈ s, linearHead v (f t) :=
  dotProduct_sum v s f

theorem abs_linearHead_le {d : ℕ} (v x : Fin d → ℝ) :
    |linearHead v x| ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 x‖ := by
  have hinner : linearHead v x =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (WithLp.toLp 2 v) (WithLp.toLp 2 x) := by
    rw [linearHead_apply, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  rw [hinner]; exact abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 x)

/-- Binary label condition $Y_i \in \{1, -1\}$ for all $i \in [n]$. -/
def IsBinaryLabel {n : ℕ} (Y : Fin n → ℝ) : Prop := ∀ i : Fin n, Y i = 1 ∨ Y i = -1

lemma isBinaryLabel_def {n : ℕ} (Y : Fin n → ℝ) :
    IsBinaryLabel Y = (∀ i : Fin n, Y i = 1 ∨ Y i = -1) := rfl
@[simp, grind =]
lemma isBinaryLabel_iff {n : ℕ} (Y : Fin n → ℝ) :
    IsBinaryLabel Y ↔ ∀ i : Fin n, Y i = 1 ∨ Y i = -1 := Iff.rfl
theorem IsBinaryLabel.abs_eq_one {n : ℕ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y) (i : Fin n) :
    |Y i| = 1 := by rcases hY i with h | h <;> simp [h]

/-- Empirical risk $\mathcal{L}(W) = \frac{1}{n} \sum_{i=1}^n \ell(Y_i \cdot h(X_i^\top
\mathbb{S}(X_i W z_i)))$ for a general prediction head `h`. -/
noncomputable def empRiskGen {n T d : ℕ} (ℓ : ℝ → ℝ) (h : (Fin d → ℝ) → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (Y i * h (attnOutput (X i) W (z i)))

/-- Empirical risk `(W-ERM)` for combined weights `W` and linear prediction head `v`. -/
noncomputable def empRiskW {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ := empRiskGen ℓ (linearHead v) Y X z W

/-- Empirical risk `(KQ-ERM)` for factorized key-query weights `(K, Q)` via $W = K Q^\top$. -/
noncomputable def empRiskKQ {n T d m : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (K Q : Matrix (Fin d) (Fin m) ℝ) : ℝ := empRiskW ℓ v Y X z (K * Qᵀ)

/-- Gradient descent iterates `(W-GD)` on `empRiskW` with step size `η` starting at `W₀`. -/
noncomputable def gdIterateW {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (η : ℝ)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => W₀
  | k + 1 =>
    let W := gdIterateW ℓ v Y X z η W₀ k
    W - η • gradient (empRiskW ℓ v Y X z) W

/-- Gradient descent iterates `(KQ-GD)` on `empRiskKQ` with step size `η` starting at `(K₀, Q₀)`.
-/
noncomputable def gdIterateKQ {n T d m : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (η : ℝ)
    (K₀ Q₀ : Matrix (Fin d) (Fin m) ℝ) :
    ℕ → Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ
  | 0 => (K₀, Q₀)
  | k + 1 =>
    let p := gdIterateKQ ℓ v Y X z η K₀ Q₀ k
    (p.1 - η • gradient (fun K ↦ empRiskKQ ℓ v Y X z K p.2) p.1,
     p.2 - η • gradient (fun Q ↦ empRiskKQ ℓ v Y X z p.1 Q) p.2)

/-- Frobenius-norm regularization path solution `(W-RP)` at radius `R`. -/
def IsRegPathW {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (R : ℝ)
    (W_R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ‖W_R‖ ≤ R ∧ ∀ W, ‖W‖ ≤ R → empRiskW ℓ v Y X z W_R ≤ empRiskW ℓ v Y X z W

/-- Factorized Frobenius-norm regularization path solution `(KQ-RP)` at radius `R`. -/
def IsRegPathKQ {n T d m : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (R : ℝ)
    (K_R Q_R : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ‖K_R‖ ^ 2 + ‖Q_R‖ ^ 2 ≤ 2 * R ∧
    ∀ K Q : Matrix (Fin d) (Fin m) ℝ, ‖K‖ ^ 2 + ‖Q‖ ^ 2 ≤ 2 * R →
      empRiskKQ ℓ v Y X z K_R Q_R ≤ empRiskKQ ℓ v Y X z K Q

/-- Sequence-to-sequence empirical risk `(SERM-W)` for `K` query tokens and heads `(h_k)_k`. -/
noncomputable def seqEmpRiskW {n T K d : ℕ} (ℓ : ℝ → ℝ) (h : Fin K → (Fin d → ℝ) → ℝ)
    (Y : Fin n → Fin K → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin K, ℓ (Y i k * h k (attnOutput (X i) W (Z i k)))

/-- Factorized sequence-to-sequence empirical risk `(SERM-KQ)`. -/
noncomputable def seqEmpRiskKQ {n T K d m : ℕ} (ℓ : ℝ → ℝ) (h : Fin K → (Fin d → ℝ) → ℝ)
    (Y : Fin n → Fin K → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (K_mat Q_mat : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  seqEmpRiskW ℓ h Y X Z (K_mat * Q_matᵀ)

/-- Causal sequence-to-sequence empirical risk $\mathcal{L}^{\mathrm{csl}}(W)$ using
`causalAttnOutput k` at each step `k : Fin T`. -/
noncomputable def causalEmpRiskW {n T d : ℕ} (ℓ : ℝ → ℝ) (h : Fin T → (Fin d → ℝ) → ℝ)
    (Y : Fin n → Fin T → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin T, ℓ (Y i k * h k (causalAttnOutput k (X i) W (Z i k)))

/-- Conic sequence-to-sequence regularization path minimizer over `C` with norm `φ` bounded by
`R`. -/
def IsConicSeqRegPath {n T K d : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (C : Set (Matrix (Fin d) (Fin d) ℝ)) (ℓ : ℝ → ℝ) (h : Fin K → (Fin d → ℝ) → ℝ)
    (Y : Fin n → Fin K → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (R : ℝ) (W_R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  W_R ∈ C ∧ φ W_R ≤ R ∧ ∀ W ∈ C, φ W ≤ R → seqEmpRiskW ℓ h Y X Z W_R ≤ seqEmpRiskW ℓ h Y X Z W

section SingleOutputERMLemmas

variable {n T d m : ℕ} (ℓ : ℝ → ℝ) (h : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ)
  (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
  (R : ℝ) (W W_R : Matrix (Fin d) (Fin d) ℝ) (K Q K_R Q_R : Matrix (Fin d) (Fin m) ℝ)

lemma empRiskGen_def :
    empRiskGen ℓ h Y X z W =
      (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (Y i * h (attnOutput (X i) W (z i))) := rfl
lemma empRiskW_def : empRiskW ℓ v Y X z W = empRiskGen ℓ (linearHead v) Y X z W := rfl
lemma empRiskKQ_def : empRiskKQ ℓ v Y X z K Q = empRiskW ℓ v Y X z (K * Qᵀ) := rfl
@[simp, grind =]
theorem empRiskW_eq_empRiskKQ : empRiskW ℓ v Y X z (K * Qᵀ) = empRiskKQ ℓ v Y X z K Q := rfl

@[simp, grind =]
lemma gdIterateW_zero (η : ℝ) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    gdIterateW ℓ v Y X z η W₀ 0 = W₀ := rfl
@[simp, grind =]
lemma gdIterateW_succ (η : ℝ) (W₀ : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    gdIterateW ℓ v Y X z η W₀ (k + 1) =
      gdIterateW ℓ v Y X z η W₀ k -
        η • gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k) := rfl

@[simp, grind =]
lemma gdIterateKQ_zero (η : ℝ) (K₀ Q₀ : Matrix (Fin d) (Fin m) ℝ) :
    gdIterateKQ ℓ v Y X z η K₀ Q₀ 0 = (K₀, Q₀) := rfl
@[simp, grind =]
lemma gdIterateKQ_succ (η : ℝ) (K₀ Q₀ : Matrix (Fin d) (Fin m) ℝ) (k : ℕ) :
    gdIterateKQ ℓ v Y X z η K₀ Q₀ (k + 1) =
      let p := gdIterateKQ ℓ v Y X z η K₀ Q₀ k
      (p.1 - η • gradient (fun K' ↦ empRiskKQ ℓ v Y X z K' p.2) p.1,
       p.2 - η • gradient (fun Q' ↦ empRiskKQ ℓ v Y X z p.1 Q') p.2) := rfl

lemma isRegPathW_def : IsRegPathW ℓ v Y X z R W_R =
    (‖W_R‖ ≤ R ∧ ∀ W', ‖W'‖ ≤ R → empRiskW ℓ v Y X z W_R ≤ empRiskW ℓ v Y X z W') := rfl
@[simp, grind =]
lemma isRegPathW_iff : IsRegPathW ℓ v Y X z R W_R ↔
    ‖W_R‖ ≤ R ∧ ∀ W', ‖W'‖ ≤ R → empRiskW ℓ v Y X z W_R ≤ empRiskW ℓ v Y X z W' := Iff.rfl

lemma isRegPathKQ_def : IsRegPathKQ ℓ v Y X z R K_R Q_R =
    (‖K_R‖ ^ 2 + ‖Q_R‖ ^ 2 ≤ 2 * R ∧
      ∀ K' Q' : Matrix (Fin d) (Fin m) ℝ, ‖K'‖ ^ 2 + ‖Q'‖ ^ 2 ≤ 2 * R →
        empRiskKQ ℓ v Y X z K_R Q_R ≤ empRiskKQ ℓ v Y X z K' Q') := rfl
@[simp, grind =]
lemma isRegPathKQ_iff : IsRegPathKQ ℓ v Y X z R K_R Q_R ↔
    ‖K_R‖ ^ 2 + ‖Q_R‖ ^ 2 ≤ 2 * R ∧
      ∀ K' Q' : Matrix (Fin d) (Fin m) ℝ, ‖K'‖ ^ 2 + ‖Q'‖ ^ 2 ≤ 2 * R →
        empRiskKQ ℓ v Y X z K_R Q_R ≤ empRiskKQ ℓ v Y X z K' Q' := Iff.rfl

end SingleOutputERMLemmas

section SeqERMLemmas

variable {n T K d m : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ)
  (C : Set (Matrix (Fin d) (Fin d) ℝ)) (ℓ : ℝ → ℝ) (h : Fin K → (Fin d → ℝ) → ℝ)
  (Y : Fin n → Fin K → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
  (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (R : ℝ) (W W_R : Matrix (Fin d) (Fin d) ℝ)
  (K_mat Q_mat : Matrix (Fin d) (Fin m) ℝ)

lemma seqEmpRiskW_def : seqEmpRiskW ℓ h Y X Z W =
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin K, ℓ (Y i k * h k (attnOutput (X i) W (Z i k))) := rfl
lemma seqEmpRiskKQ_def :
    seqEmpRiskKQ ℓ h Y X Z K_mat Q_mat = seqEmpRiskW ℓ h Y X Z (K_mat * Q_matᵀ) := rfl

theorem seqEmpRiskW_fin_one (h₁ : Fin 1 → (Fin d → ℝ) → ℝ) (Y₁ : Fin n → Fin 1 → ℝ)
    (Z₁ : Fin n → Matrix (Fin 1) (Fin d) ℝ) :
    seqEmpRiskW ℓ h₁ Y₁ X Z₁ W = empRiskGen ℓ (h₁ 0) (fun i ↦ Y₁ i 0) X (fun i ↦ Z₁ i 0) W := by
  simp [seqEmpRiskW_def, empRiskGen_def]

lemma causalEmpRiskW_def (hc : Fin T → (Fin d → ℝ) → ℝ) (Yc : Fin n → Fin T → ℝ)
    (Zc : Fin n → Matrix (Fin T) (Fin d) ℝ) : causalEmpRiskW ℓ hc Yc X Zc W =
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin T,
      ℓ (Yc i k * hc k (causalAttnOutput k (X i) W (Zc i k))) := rfl

lemma isConicSeqRegPath_def : IsConicSeqRegPath φ C ℓ h Y X Z R W_R =
    (W_R ∈ C ∧ φ W_R ≤ R ∧
      ∀ W' ∈ C, φ W' ≤ R → seqEmpRiskW ℓ h Y X Z W_R ≤ seqEmpRiskW ℓ h Y X Z W') := rfl
@[simp, grind =]
lemma isConicSeqRegPath_iff : IsConicSeqRegPath φ C ℓ h Y X Z R W_R ↔
    W_R ∈ C ∧ φ W_R ≤ R ∧
      ∀ W' ∈ C, φ W' ≤ R → seqEmpRiskW ℓ h Y X Z W_R ≤ seqEmpRiskW ℓ h Y X Z W' := Iff.rfl

end SeqERMLemmas

end ERMAndOptimization

/-! ### 3. Token Scores and Hard-Margin Attention SVMs -/

section TokenScoresAndSVMs

/-- General token score $\gamma_t = y \cdot h(x)$ for a prediction head `h`. -/
def tokenScoreGen {d : ℕ} (h : (Fin d → ℝ) → ℝ) (y : ℝ) (x : Fin d → ℝ) : ℝ := y * h x

/-- Linear token score $\gamma_t = y \cdot v^\top x$ for linear head `v : Fin d → ℝ`. -/
def tokenScore {d : ℕ} (v : Fin d → ℝ) (y : ℝ) (x : Fin d → ℝ) : ℝ :=
  tokenScoreGen (linearHead v) y x

/-- Optimal token predicate `∀ t, score t ≤ score t₀`. -/
def IsOptimalToken {T : ℕ} (score : Fin T → ℝ) (t₀ : Fin T) : Prop :=
  ∀ t : Fin T, score t ≤ score t₀

/-- Uniquely optimal token predicate `∀ t ≠ t₀, score t < score t₀`. -/
def IsUniqueOptimalToken {T : ℕ} (score : Fin T → ℝ) (t₀ : Fin T) : Prop :=
  ∀ t : Fin T, t ≠ t₀ → score t < score t₀

section ScoreLemmas

variable {T d : ℕ} (h : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) (y : ℝ) (x : Fin d → ℝ)
  (score : Fin T → ℝ) (t₀ : Fin T)

lemma tokenScoreGen_def : tokenScoreGen h y x = y * h x := rfl
@[simp, grind =]
lemma tokenScoreGen_apply : tokenScoreGen h y x = y * h x := rfl

lemma tokenScore_def : tokenScore v y x = tokenScoreGen (linearHead v) y x := rfl
@[simp, grind =]
lemma tokenScore_apply : tokenScore v y x = y * (v ⬝ᵥ x) := rfl

theorem tokenScore_attnOutput_eq_sum (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    tokenScore v y (attnOutput X W z) =
      ∑ t : Fin T, attnProbs X W z t * tokenScore v y (X t) := by
  simp only [tokenScore_apply, attnOutput_eq_sum_smul, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma isOptimalToken_def : IsOptimalToken score t₀ = (∀ t : Fin T, score t ≤ score t₀) := rfl
@[simp, grind =]
lemma isOptimalToken_iff : IsOptimalToken score t₀ ↔ ∀ t : Fin T, score t ≤ score t₀ := Iff.rfl

lemma isUniqueOptimalToken_def :
    IsUniqueOptimalToken score t₀ = (∀ t : Fin T, t ≠ t₀ → score t < score t₀) := rfl
@[simp, grind =]
lemma isUniqueOptimalToken_iff :
    IsUniqueOptimalToken score t₀ ↔ ∀ t : Fin T, t ≠ t₀ → score t < score t₀ := Iff.rfl

theorem IsUniqueOptimalToken.isOptimalToken {score : Fin T → ℝ} {t₀ : Fin T}
    (hopt : IsUniqueOptimalToken score t₀) : IsOptimalToken score t₀ := fun t ↦
  if ht : t = t₀ then ht ▸ le_rfl else le_of_lt (hopt t ht)

theorem IsUniqueOptimalToken.unique {score : Fin T → ℝ} {t₀ t₁ : Fin T}
    (h₀ : IsUniqueOptimalToken score t₀) (h₁ : IsOptimalToken score t₁) : t₁ = t₀ :=
  by_contra fun hne ↦ not_lt_of_ge (h₁ t₀) (h₀ t₁ hne)

theorem exists_isOptimalToken (hT : 0 < T) : ∃ t₀ : Fin T, IsOptimalToken score t₀ := by
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_max_image Finset.univ score
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩)
  exact ⟨t₀, fun t ↦ ht₀ t (Finset.mem_univ t)⟩

end ScoreLemmas

theorem dotProduct_mulVec_eq_frobenius_inner {d₁ d₂ : ℕ} (u : Fin d₁ → ℝ)
    (W : Matrix (Fin d₁) (Fin d₂) ℝ) (z : Fin d₂ → ℝ) :
    u ⬝ᵥ (W *ᵥ z) = ⟪Matrix.vecMulVec u z, W⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma frobenius_inner_vecMulVec_smul {d : ℕ} (u : Fin d → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (c : ℝ) :
    ⟪Matrix.vecMulVec u z, c • W⟫_ℝ = c * (u ⬝ᵥ (W *ᵥ z)) := by
  rw [← dotProduct_mulVec_eq_frobenius_inner, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Hard-margin token separability `(x_{i α_i} - x_{it})^\top W z_i ≥ 1` for all `t ≠ α i`. -/
def SeparatesTokens {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (i : Fin n) (t : Fin T), t ≠ α i → 1 ≤ (X i (α i) - X i t) ⬝ᵥ (W *ᵥ z i)

/-- Frobenius-norm hard-margin attention SVM `(Att-SVM)` selecting token indices `α`. -/
def IsAttSVM {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  SeparatesTokens X z α W ∧ ∀ W', SeparatesTokens X z α W' → ‖W‖ ≤ ‖W'‖

/-- Nuclear-norm rank-constrained hard-margin attention SVM `(Att-SVM_*)`. -/
def IsAttSVMStar {n T d : ℕ} (m : ℕ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  W.rank ≤ m ∧ SeparatesTokens X z α W ∧
    ∀ W', W'.rank ≤ m → SeparatesTokens X z α W' → Matrix.nuclearNorm W ≤ Matrix.nuclearNorm W'

/-- Factorized nonconvex hard-margin attention SVM `(KQ-SVM)` over `(K, Q) : ℝ^{d × m}`. -/
def IsKQSVM {n T d : ℕ} (m : ℕ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (α : Fin n → Fin T) (K Q : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  SeparatesTokens X z α (K * Qᵀ) ∧
    ∀ K' Q' : Matrix (Fin d) (Fin m) ℝ, SeparatesTokens X z α (K' * Q'ᵀ) →
      (‖K‖ ^ 2 + ‖Q‖ ^ 2) / 2 ≤ (‖K'‖ ^ 2 + ‖Q'‖ ^ 2) / 2

/-- General norm- and rank-constrained hard-margin attention SVM `(◇-SVM)` for objective `φ`. -/
def IsNormRankSVM {n T d : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ) (m : ℕ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T)
    (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  W.rank ≤ m ∧ SeparatesTokens X z α W ∧
    ∀ W', W'.rank ≤ m → SeparatesTokens X z α W' → φ W ≤ φ W'

/-- Sequence-to-sequence hard-margin token separability across all `i : Fin n` and `k : Fin K`.
-/
def SeqSeparatesTokens {n T K d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (α : Fin n → Fin K → Fin T)
    (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (i : Fin n) (k : Fin K) (t : Fin T), t ≠ α i k →
    1 ≤ (X i (α i k) - X i t) ⬝ᵥ (W *ᵥ Z i k)

/-- Sequential cross-attention hard-margin SVM `(SAtt-SVM)` with norm `φ` and rank bound `m`. -/
def IsSeqAttSVM {n T K d : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ) (m : ℕ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (Z : Fin n → Matrix (Fin K) (Fin d) ℝ)
    (α : Fin n → Fin K → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  W.rank ≤ m ∧ SeqSeparatesTokens X Z α W ∧
    ∀ W', W'.rank ≤ m → SeqSeparatesTokens X Z α W' → φ W ≤ φ W'

/-- Causal hard-margin token separability selecting `(α i k).val ≤ k.val` against past tokens
`t.val ≤ k.val`, `t ≠ α i k`. -/
def CausalSeparatesTokens {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin T) (Fin d) ℝ) (α : Fin n → Fin T → Fin T)
    (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ (i : Fin n) (k : Fin T), (α i k).val ≤ k.val) ∧
    ∀ (i : Fin n) (k t : Fin T), t.val ≤ k.val → t ≠ α i k →
      1 ≤ (X i (α i k) - X i t) ⬝ᵥ (W *ᵥ Z i k)

/-- Causal hard-margin attention SVM minimizing `‖W‖` subject to `CausalSeparatesTokens`. -/
def IsCausalAttSVM {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin T) (Fin d) ℝ) (α : Fin n → Fin T → Fin T)
    (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  CausalSeparatesTokens X Z α W ∧ ∀ W', CausalSeparatesTokens X Z α W' → ‖W‖ ≤ ‖W'‖

/-- Generalized multi-token separability constraints for `(Gen-SVM)`: margin at least `1` between
selected tokens `R i` and masked tokens `τ ∉ R i`, and equal logits on `R i`. -/
def GenSeparatesTokens {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (R : Fin n → Finset (Fin T)) (W : Matrix (Fin d) (Fin d) ℝ) :
    Prop :=
  ∀ i : Fin n,
    (∀ t ∈ R i, ∀ τ : Fin T, τ ∉ R i → 1 ≤ (X i t - X i τ) ⬝ᵥ (W *ᵥ z i)) ∧
    (∀ t ∈ R i, ∀ τ ∈ R i, (X i t - X i τ) ⬝ᵥ (W *ᵥ z i) = 0)

/-- Generalized multi-token hard-margin SVM `(Gen-SVM)` minimizing `‖W‖` subject to
`GenSeparatesTokens`. -/
def IsGenSVM {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (R : Fin n → Finset (Fin T)) (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  GenSeparatesTokens X z R W ∧ ∀ W', GenSeparatesTokens X z R W' → ‖W‖ ≤ ‖W'‖

section SingleSVMLemmas

variable {n T d m : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ)
  (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T)
  (W : Matrix (Fin d) (Fin d) ℝ) (K Q : Matrix (Fin d) (Fin m) ℝ)

lemma separatesTokens_def :
    SeparatesTokens X z α W = ∀ i t, t ≠ α i → 1 ≤ (X i (α i) - X i t) ⬝ᵥ (W *ᵥ z i) := rfl
@[simp, grind =]
lemma separatesTokens_iff :
    SeparatesTokens X z α W ↔ ∀ i t, t ≠ α i → 1 ≤ (X i (α i) - X i t) ⬝ᵥ (W *ᵥ z i) :=
  Iff.rfl

theorem separatesTokens_iff_frobenius :
    SeparatesTokens X z α W ↔
      ∀ i t, t ≠ α i → 1 ≤ ⟪Matrix.vecMulVec (X i (α i) - X i t) (z i), W⟫_ℝ := by
  simp_rw [separatesTokens_iff, dotProduct_mulVec_eq_frobenius_inner]

theorem convex_separatesTokens : Convex ℝ {W | SeparatesTokens X z α W} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab i t ht
  have heq : (X i (α i) - X i t) ⬝ᵥ ((a • W₁ + b • W₂) *ᵥ z i) =
      a * ((X i (α i) - X i t) ⬝ᵥ (W₁ *ᵥ z i)) +
        b * ((X i (α i) - X i t) ⬝ᵥ (W₂ *ᵥ z i)) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [heq]; nlinarith [hW₁ i t ht, hW₂ i t ht]

lemma isAttSVM_def :
    IsAttSVM X z α W = (SeparatesTokens X z α W ∧ ∀ W', SeparatesTokens X z α W' → ‖W‖ ≤ ‖W'‖) :=
  rfl
@[simp, grind =]
lemma isAttSVM_iff :
    IsAttSVM X z α W ↔ SeparatesTokens X z α W ∧ ∀ W', SeparatesTokens X z α W' → ‖W‖ ≤ ‖W'‖ :=
  Iff.rfl

lemma isAttSVMStar_def :
    IsAttSVMStar m X z α W = (W.rank ≤ m ∧ SeparatesTokens X z α W ∧
      ∀ W', W'.rank ≤ m → SeparatesTokens X z α W' →
        Matrix.nuclearNorm W ≤ Matrix.nuclearNorm W') := rfl
@[simp, grind =]
lemma isAttSVMStar_iff :
    IsAttSVMStar m X z α W ↔ W.rank ≤ m ∧ SeparatesTokens X z α W ∧
      ∀ W', W'.rank ≤ m → SeparatesTokens X z α W' →
        Matrix.nuclearNorm W ≤ Matrix.nuclearNorm W' := Iff.rfl

lemma isKQSVM_def :
    IsKQSVM m X z α K Q = (SeparatesTokens X z α (K * Qᵀ) ∧
      ∀ K' Q' : Matrix (Fin d) (Fin m) ℝ, SeparatesTokens X z α (K' * Q'ᵀ) →
        (‖K‖ ^ 2 + ‖Q‖ ^ 2) / 2 ≤ (‖K'‖ ^ 2 + ‖Q'‖ ^ 2) / 2) := rfl
@[simp, grind =]
lemma isKQSVM_iff :
    IsKQSVM m X z α K Q ↔ SeparatesTokens X z α (K * Qᵀ) ∧
      ∀ K' Q' : Matrix (Fin d) (Fin m) ℝ, SeparatesTokens X z α (K' * Q'ᵀ) →
        (‖K‖ ^ 2 + ‖Q‖ ^ 2) / 2 ≤ (‖K'‖ ^ 2 + ‖Q'‖ ^ 2) / 2 := Iff.rfl

theorem isKQSVM_iff_isAttSVMStar :
    IsKQSVM m X z α K Q ↔
      IsAttSVMStar m X z α (K * Qᵀ) ∧
        (‖K‖ ^ 2 + ‖Q‖ ^ 2) / 2 = Matrix.nuclearNorm (K * Qᵀ) := by
  have hrank : (K * Qᵀ).rank ≤ m := (Matrix.rank_mul_le_left K Qᵀ).trans (Matrix.rank_le_width K)
  have hbm : Matrix.nuclearNorm (K * Qᵀ) ≤ (‖K‖ ^ 2 + ‖Q‖ ^ 2) / 2 :=
    Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose rfl
  constructor
  · rintro ⟨hsep, hmin⟩
    obtain ⟨K₀, Q₀, hmul₀, hnorm₀⟩ :=
      Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm (K * Qᵀ) hrank
    have heq : (‖K‖ ^ 2 + ‖Q‖ ^ 2) / 2 = Matrix.nuclearNorm (K * Qᵀ) :=
      le_antisymm ((hmin K₀ Q₀ (hmul₀.symm ▸ hsep)).trans_eq hnorm₀) hbm
    refine ⟨⟨hrank, hsep, fun W' hW'_rank hW'_sep ↦ ?_⟩, heq⟩
    obtain ⟨K', Q', hmul', hnorm'⟩ :=
      Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm W' hW'_rank
    exact heq.symm.trans_le ((hmin K' Q' (hmul'.symm ▸ hW'_sep)).trans_eq hnorm')
  · rintro ⟨⟨_, hsep, hmin⟩, heq⟩
    refine ⟨hsep, fun K' Q' hsep' ↦ ?_⟩
    have hrank' : (K' * Q'ᵀ).rank ≤ m :=
      (Matrix.rank_mul_le_left K' Q'ᵀ).trans (Matrix.rank_le_width K')
    exact heq.trans_le ((hmin (K' * Q'ᵀ) hrank' hsep').trans
      (Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose rfl))

lemma isNormRankSVM_def :
    IsNormRankSVM φ m X z α W = (W.rank ≤ m ∧ SeparatesTokens X z α W ∧
      ∀ W', W'.rank ≤ m → SeparatesTokens X z α W' → φ W ≤ φ W') := rfl
@[simp, grind =]
lemma isNormRankSVM_iff :
    IsNormRankSVM φ m X z α W ↔ W.rank ≤ m ∧ SeparatesTokens X z α W ∧
      ∀ W', W'.rank ≤ m → SeparatesTokens X z α W' → φ W ≤ φ W' := Iff.rfl

theorem isNormRankSVM_frobenius_of_le (hm : d ≤ m) :
    IsNormRankSVM (fun A ↦ ‖A‖) m X z α W ↔ IsAttSVM X z α W := by
  simp only [isNormRankSVM_iff, isAttSVM_iff]
  exact ⟨fun ⟨_, hsep, hmin⟩ ↦ ⟨hsep, fun W' hW' ↦ hmin W' (W'.rank_le_width.trans hm) hW'⟩,
    fun ⟨hsep, hmin⟩ ↦ ⟨W.rank_le_width.trans hm, hsep, fun W' _ hW' ↦ hmin W' hW'⟩⟩

theorem isNormRankSVM_nuclearNorm :
    IsNormRankSVM Matrix.nuclearNorm m X z α W ↔ IsAttSVMStar m X z α W := Iff.rfl

end SingleSVMLemmas

section SeparatesTokensProps

variable {n T d : ℕ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
  {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W W₁ W₂ : Matrix (Fin d) (Fin d) ℝ}

theorem SeparatesTokens.smul {c : ℝ} (hc : 1 ≤ c) (hW : SeparatesTokens X z α W) :
    SeparatesTokens X z α (c • W) := by
  intro i t ht
  have h1 := hW i t ht
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; nlinarith

theorem SeparatesTokens.ne_zero_of_ne {i : Fin n} {t : Fin T} (ht : t ≠ α i)
    (hW : SeparatesTokens X z α W) : W ≠ 0 := by
  rintro rfl
  have h1 := hW i t ht
  simp only [Matrix.zero_mulVec, dotProduct_zero] at h1; linarith

theorem SeparatesTokens.ne_zero (hn : 0 < n) (hT : 1 < T) (hW : SeparatesTokens X z α W) :
    W ≠ 0 := by
  let i : Fin n := ⟨0, hn⟩
  by_cases h0 : (⟨0, Nat.zero_lt_of_lt hT⟩ : Fin T) = α i
  · exact hW.ne_zero_of_ne (i := i) (t := ⟨1, hT⟩) fun h1 ↦ by
      have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm); omega
  · exact hW.ne_zero_of_ne (i := i) h0

theorem SeparatesTokens.norm_pos (hn : 0 < n) (hT : 1 < T) (hW : SeparatesTokens X z α W) :
    0 < ‖W‖ := norm_pos_iff.mpr (hW.ne_zero hn hT)

theorem SeparatesTokens.nonempty_iff :
    {W | SeparatesTokens X z α W}.Nonempty ↔ ∃ W, SeparatesTokens X z α W := Iff.rfl

theorem IsAttSVM.unique (h₁ : IsAttSVM X z α W₁) (h₂ : IsAttSVM X z α W₂) : W₁ = W₂ := by
  have hnorm : ‖W₁‖ = ‖W₂‖ := le_antisymm (h₁.2 W₂ h₂.1) (h₂.2 W₁ h₁.1)
  have hmid : SeparatesTokens X z α ((1 / 2 : ℝ) • (W₁ + W₂)) := by
    have hconv := convex_separatesTokens X z α h₁.1 h₂.1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [← smul_add] at hconv
  have hle : ‖W₁‖ ≤ ‖(1 / 2 : ℝ) • (W₁ + W₂)‖ := h₁.2 _ hmid
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
  have hle2 : 2 * ‖W₁‖ ≤ ‖W₁ + W₂‖ := by linarith
  have hpar := parallelogram_law_with_norm ℝ W₁ W₂
  rw [← hnorm] at hpar
  have h1 : (2 * ‖W₁‖) ^ 2 ≤ ‖W₁ + W₂‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle2 2
  have hsq : ‖W₁ - W₂‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (W₁ - W₂)]))

end SeparatesTokensProps

section SeqAndGenSVMLemmas

variable {n T K d : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ) (m : ℕ)
  (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (Z : Fin n → Matrix (Fin K) (Fin d) ℝ)
  (α : Fin n → Fin K → Fin T) (Zc : Fin n → Matrix (Fin T) (Fin d) ℝ)
  (αc : Fin n → Fin T → Fin T) (z : Fin n → (Fin d → ℝ)) (R : Fin n → Finset (Fin T))
  (W : Matrix (Fin d) (Fin d) ℝ)

lemma seqSeparatesTokens_def : SeqSeparatesTokens X Z α W =
    ∀ i k t, t ≠ α i k → 1 ≤ (X i (α i k) - X i t) ⬝ᵥ (W *ᵥ Z i k) := rfl
@[simp, grind =]
lemma seqSeparatesTokens_iff : SeqSeparatesTokens X Z α W ↔
    ∀ i k t, t ≠ α i k → 1 ≤ (X i (α i k) - X i t) ⬝ᵥ (W *ᵥ Z i k) := Iff.rfl

theorem SeqSeparatesTokens.smul {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {α : Fin n → Fin K → Fin T}
    {W : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 1 ≤ c) (hW : SeqSeparatesTokens X Z α W) :
    SeqSeparatesTokens X Z α (c • W) := by
  intro i k t ht; have h1 := hW i k t ht
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; nlinarith

lemma isSeqAttSVM_def : IsSeqAttSVM φ m X Z α W = (W.rank ≤ m ∧ SeqSeparatesTokens X Z α W ∧
    ∀ W', W'.rank ≤ m → SeqSeparatesTokens X Z α W' → φ W ≤ φ W') := rfl
@[simp, grind =]
lemma isSeqAttSVM_iff : IsSeqAttSVM φ m X Z α W ↔ W.rank ≤ m ∧ SeqSeparatesTokens X Z α W ∧
    ∀ W', W'.rank ≤ m → SeqSeparatesTokens X Z α W' → φ W ≤ φ W' := Iff.rfl

lemma causalSeparatesTokens_def : CausalSeparatesTokens X Zc αc W = ((∀ i k, (αc i k).val ≤ k.val) ∧
    ∀ i k t, t.val ≤ k.val → t ≠ αc i k → 1 ≤ (X i (αc i k) - X i t) ⬝ᵥ (W *ᵥ Zc i k)) := rfl
@[simp, grind =]
lemma causalSeparatesTokens_iff : CausalSeparatesTokens X Zc αc W ↔ (∀ i k, (αc i k).val ≤ k.val) ∧
    ∀ i k t, t.val ≤ k.val → t ≠ αc i k → 1 ≤ (X i (αc i k) - X i t) ⬝ᵥ (W *ᵥ Zc i k) := Iff.rfl

lemma isCausalAttSVM_def : IsCausalAttSVM X Zc αc W =
    (CausalSeparatesTokens X Zc αc W ∧ ∀ W', CausalSeparatesTokens X Zc αc W' → ‖W‖ ≤ ‖W'‖) := rfl
@[simp, grind =]
lemma isCausalAttSVM_iff : IsCausalAttSVM X Zc αc W ↔
    CausalSeparatesTokens X Zc αc W ∧ ∀ W', CausalSeparatesTokens X Zc αc W' → ‖W‖ ≤ ‖W'‖ := Iff.rfl

lemma genSeparatesTokens_def : GenSeparatesTokens X z R W = (∀ i,
    (∀ t ∈ R i, ∀ τ ∉ R i, 1 ≤ (X i t - X i τ) ⬝ᵥ (W *ᵥ z i)) ∧
    (∀ t ∈ R i, ∀ τ ∈ R i, (X i t - X i τ) ⬝ᵥ (W *ᵥ z i) = 0)) := rfl
@[simp, grind =]
lemma genSeparatesTokens_iff : GenSeparatesTokens X z R W ↔ ∀ i,
    (∀ t ∈ R i, ∀ τ ∉ R i, 1 ≤ (X i t - X i τ) ⬝ᵥ (W *ᵥ z i)) ∧
    (∀ t ∈ R i, ∀ τ ∈ R i, (X i t - X i τ) ⬝ᵥ (W *ᵥ z i) = 0) := Iff.rfl

lemma isGenSVM_def : IsGenSVM X z R W =
    (GenSeparatesTokens X z R W ∧ ∀ W', GenSeparatesTokens X z R W' → ‖W‖ ≤ ‖W'‖) := rfl
@[simp, grind =]
lemma isGenSVM_iff : IsGenSVM X z R W ↔
    GenSeparatesTokens X z R W ∧ ∀ W', GenSeparatesTokens X z R W' → ‖W‖ ≤ ‖W'‖ := Iff.rfl

theorem genSeparatesTokens_singleton_iff (α₁ : Fin n → Fin T) :
    GenSeparatesTokens X z (fun i ↦ {α₁ i}) W ↔ SeparatesTokens X z α₁ W := by
  simp only [genSeparatesTokens_iff, separatesTokens_iff, Finset.mem_singleton, forall_eq,
    sub_self, zero_dotProduct, and_true]

theorem isGenSVM_singleton_iff (α₁ : Fin n → Fin T) :
    IsGenSVM X z (fun i ↦ {α₁ i}) W ↔ IsAttSVM X z α₁ W := by
  simp only [isGenSVM_iff, isAttSVM_iff, genSeparatesTokens_singleton_iff]

end SeqAndGenSVMLemmas

end TokenScoresAndSVMs

/-! ### 4. Assumptions, Local Optimality, Separating Cones, and Overparameterization Conjecture -/

section AssumptionsAndCones

/-- Raw loss assumption without strict derivative negativity: `ℓ` is differentiable, `StrictAnti`,
and has bounded, Lipschitz derivative on every bounded interval `[a, b]`. -/
def LossAssumptionRaw (ℓ : ℝ → ℝ) : Prop :=
  Differentiable ℝ ℓ ∧ StrictAnti ℓ ∧
    ∀ a b : ℝ, ∃ M₁ M₀ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₀ ∧
      (∀ u ∈ Set.Icc a b, |deriv ℓ u| ≤ M₁) ∧
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |deriv ℓ u - deriv ℓ v| ≤ M₀ * |u - v|

lemma lossAssumptionRaw_def (ℓ : ℝ → ℝ) :
    LossAssumptionRaw ℓ = (Differentiable ℝ ℓ ∧ StrictAnti ℓ ∧
      ∀ a b : ℝ, ∃ M₁ M₀ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₀ ∧
        (∀ u ∈ Set.Icc a b, |deriv ℓ u| ≤ M₁) ∧
        ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |deriv ℓ u - deriv ℓ v| ≤ M₀ * |u - v|) := rfl
@[simp, grind =]
lemma lossAssumptionRaw_iff (ℓ : ℝ → ℝ) :
    LossAssumptionRaw ℓ ↔ Differentiable ℝ ℓ ∧ StrictAnti ℓ ∧
      ∀ a b : ℝ, ∃ M₁ M₀ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₀ ∧
        (∀ u ∈ Set.Icc a b, |deriv ℓ u| ≤ M₁) ∧
        ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |deriv ℓ u - deriv ℓ v| ≤ M₀ * |u - v| :=
  Iff.rfl

/-- Repaired loss assumption: `ℓ` is differentiable, `StrictAnti`, satisfies `∀ u, deriv ℓ u < 0`,
and has bounded, Lipschitz derivative on every bounded interval `[a, b]`. -/
def LossAssumption (ℓ : ℝ → ℝ) : Prop :=
  Differentiable ℝ ℓ ∧ StrictAnti ℓ ∧ (∀ u : ℝ, deriv ℓ u < 0) ∧
    ∀ a b : ℝ, ∃ M₁ M₀ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₀ ∧
      (∀ u ∈ Set.Icc a b, |deriv ℓ u| ≤ M₁) ∧
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |deriv ℓ u - deriv ℓ v| ≤ M₀ * |u - v|

lemma lossAssumption_def (ℓ : ℝ → ℝ) :
    LossAssumption ℓ = (Differentiable ℝ ℓ ∧ StrictAnti ℓ ∧ (∀ u : ℝ, deriv ℓ u < 0) ∧
      ∀ a b : ℝ, ∃ M₁ M₀ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₀ ∧
        (∀ u ∈ Set.Icc a b, |deriv ℓ u| ≤ M₁) ∧
        ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |deriv ℓ u - deriv ℓ v| ≤ M₀ * |u - v|) := rfl
@[simp, grind =]
lemma lossAssumption_iff (ℓ : ℝ → ℝ) :
    LossAssumption ℓ ↔ Differentiable ℝ ℓ ∧ StrictAnti ℓ ∧ (∀ u : ℝ, deriv ℓ u < 0) ∧
      ∀ a b : ℝ, ∃ M₁ M₀ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₀ ∧
        (∀ u ∈ Set.Icc a b, |deriv ℓ u| ≤ M₁) ∧
        ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |deriv ℓ u - deriv ℓ v| ≤ M₀ * |u - v| :=
  Iff.rfl

theorem LossAssumption.raw {ℓ : ℝ → ℝ} (h : LossAssumption ℓ) : LossAssumptionRaw ℓ :=
  ⟨h.1, h.2.1, h.2.2.2⟩

theorem lossAssumption_neg_id : LossAssumption (fun u : ℝ ↦ -u) := by
  have hderiv : ∀ u : ℝ, deriv (fun x : ℝ ↦ -x) u = -1 := fun u ↦ by simp
  refine ⟨differentiable_id.neg, strictMono_id.neg, fun u ↦ by rw [hderiv]; norm_num,
    fun a b ↦ ⟨1, 0, zero_le_one, le_rfl, fun u _ ↦ ?_, fun u _ v _ ↦ ?_⟩⟩
  · rw [hderiv]; norm_num
  · rw [hderiv, hderiv]; simp

theorem lossAssumptionRaw_neg_cube : LossAssumptionRaw (fun u : ℝ ↦ -u ^ 3) := by
  have hderiv : ∀ u : ℝ, deriv (fun x : ℝ ↦ -x ^ 3) u = -(3 * u ^ 2) := fun u ↦ by simp
  refine ⟨(differentiable_pow 3).neg, (Odd.strictMono_pow (by decide : Odd 3)).neg, fun a b ↦ ?_⟩
  let C : ℝ := max |a| |b|
  have hC : 0 ≤ C := le_max_of_le_left (abs_nonneg a)
  have habs : ∀ u ∈ Set.Icc a b, |u| ≤ C := fun u ⟨hua, hub⟩ ↦ abs_le.mpr
    ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
     hub.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  refine ⟨3 * C ^ 2, 6 * C, by positivity, by positivity, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rw [hderiv, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
    nlinarith [habs u hu, abs_nonneg u]
  · rw [hderiv, hderiv]
    have hfac : -(3 * u ^ 2) - -(3 * v ^ 2) = 3 * (u + v) * (v - u) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm]
    have huv : |u + v| ≤ 2 * C := (abs_add_le u v).trans (by linarith [habs u hu, habs v hv])
    nlinarith [abs_nonneg (u - v)]

theorem not_lossAssumption_neg_cube : ¬ LossAssumption (fun u : ℝ ↦ -u ^ 3) := by
  intro h
  have hd : deriv (fun x : ℝ ↦ -x ^ 3) 0 = -(3 * (0 : ℝ) ^ 2) := by simp
  have h0 := h.2.2.1 0; rw [hd] at h0; norm_num at h0

/-- All-support-tokens condition: `(Att-SVM)` admits a solution `W_mm` for which every non-selected
margin constraint `(X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1` is active. -/
def AllSupportTokens {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) : Prop :=
  ∃ W_mm, IsAttSVM X z opt W_mm ∧
    ∀ (i : Fin n) (t : Fin T), t ≠ opt i → (X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1

/-- Equal non-optimal scores condition: within each sequence `i`, all non-optimal tokens `t ≠ opt i`
share the exact same score strictly below `tokenScore v (Y i) (X i (opt i))`. -/
def EqualNonOptimalScores {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (opt : Fin n → Fin T) : Prop :=
  ∀ (i : Fin n) (t τ : Fin T), t ≠ opt i → τ ≠ opt i →
    tokenScore v (Y i) (X i t) = tokenScore v (Y i) (X i τ) ∧
      tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (opt i))

/-- Combined token-score assumption: `opt` is uniquely optimal in every sequence and either
`AllSupportTokens` or `EqualNonOptimalScores` holds. -/
def TokenScoreAssumption {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) :
    Prop :=
  (∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
    (AllSupportTokens X z opt ∨ EqualNonOptimalScores v Y X opt)

/-- Initial-gradient separation condition: `0 < ι` and the negative gradient at `0` separates
each `opt i` from all `t ≠ opt i` by margin at least `ι`. -/
def InitialGradSeparating {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T)
    (ι : ℝ) : Prop :=
  0 < ι ∧ ∀ (i : Fin n) (t : Fin T), t ≠ opt i →
    ι ≤ (X i t - X i (opt i)) ⬝ᵥ (gradient (empRiskW ℓ v Y X z) 0 *ᵥ z i)

/-- Global separating cone $\bar{\mathcal{C}}_{\mu, R}$ of nonzero matrices `W` with `‖W‖ ≥ R`
whose normalized direction `‖W‖⁻¹ • W` separates `opt` with margin at least `μ`. -/
def globalSepConeMain {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) (μ R : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {W | R ≤ ‖W‖ ∧ W ≠ 0 ∧ ∀ (i : Fin n) (t : Fin T), t ≠ opt i →
    μ ≤ ⟪Matrix.vecMulVec (X i (opt i) - X i t) (z i), ‖W‖⁻¹ • W⟫_ℝ}

/-- Rescaled global separating sphere $\mathcal{S}_\mu(W^{\mathrm{mm}})$ normalized by `‖W_mm‖`.
-/
def globalSepSphere {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) (W_mm : Matrix (Fin d) (Fin d) ℝ)
    (μ : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {W | W ≠ 0 ∧ ∀ (i : Fin n) (t : Fin T), t ≠ opt i →
    μ / ‖W_mm‖ ≤ ⟪Matrix.vecMulVec (X i (opt i) - X i t) (z i), ‖W‖⁻¹ • W⟫_ℝ}

/-- Rescaled global separating cone $\bar{\mathcal{C}}_{\mu, R}(W^{\mathrm{mm}})$. -/
def globalSepCone {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) (W_mm : Matrix (Fin d) (Fin d) ℝ)
    (μ R : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  globalSepSphere X z opt W_mm μ ∩ {W | R ≤ ‖W‖}

/-- Local directional correlation sphere $\mathcal{S}_\mu(W_{\mathrm{mm}})$ of nonzero matrices
having normalized Frobenius inner product at least `1 - μ` with `W_mm`. -/
def localCorrSphere {d : ℕ} (W_mm : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {W | W ≠ 0 ∧ 1 - μ ≤ ⟪‖W‖⁻¹ • W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ}

/-- Local directional correlation cone $\mathcal{C}_{\mu, R}(W_{\mathrm{mm}})$. -/
def localCorrCone {d : ℕ} (W_mm : Matrix (Fin d) (Fin d) ℝ) (μ R : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  localCorrSphere W_mm μ ∩ {W | R ≤ ‖W‖}

/-- Support neighbor tokens $\mathcal{T}_i$ of `α i` with respect to `W_mm`. -/
noncomputable def neighborTokens {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T) (W_mm : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    Finset (Fin T) :=
  Finset.univ.filter fun t ↦ t ≠ α i ∧ (X i (α i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1

/-- Locally-optimal token indices `α` with SVM solution `W_mm`. -/
def IsLocallyOptimalIndices {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T)
    (W_mm : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsAttSVM X z α W_mm ∧
    ∀ (i : Fin n) (t : Fin T), t ∈ neighborTokens X z α W_mm i →
      tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (α i))

/-- Low-score tokens `t : Fin T` satisfying `tokenScoreGen h y (X t) < tokenScoreGen h y (X α)`.
-/
noncomputable def lowScoreTokens {T d : ℕ} (h : (Fin d → ℝ) → ℝ) (y : ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) (α : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ tokenScoreGen h y (X t) < tokenScoreGen h y (X α)

/-- High-score tokens `t ≠ α` satisfying `tokenScoreGen h y (X α) ≤ tokenScoreGen h y (X t)`. -/
noncomputable def highScoreTokens {T d : ℕ} (h : (Fin d → ℝ) → ℝ) (y : ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) (α : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ t ≠ α ∧ tokenScoreGen h y (X α) ≤ tokenScoreGen h y (X t)

/-- Non-vacuous support-neighbor condition whenever higher-score tokens exist. -/
def HasNonemptyNeighborsWhenHigh {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T)
    (W_mm : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i : Fin n, (highScoreTokens (linearHead v) (Y i) (X i) (α i)).Nonempty →
    (neighborTokens X z α W_mm i).Nonempty

/-- Sequential support neighbor tokens $\mathcal{T}_{ik}$ for `(i, k)` with respect to `W_mm`. -/
noncomputable def seqNeighborTokens {n T K d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (α : Fin n → Fin K → Fin T)
    (W_mm : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (k : Fin K) : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ t ≠ α i k ∧ (X i (α i k) - X i t) ⬝ᵥ (W_mm *ᵥ Z i k) = 1

/-- Sequential locally-optimal token indices `α` with `(SAtt-SVM)` solution `W_mm`. -/
def IsSeqLocallyOptimalIndices {n T K d : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ) (m : ℕ)
    (h : Fin K → (Fin d → ℝ) → ℝ) (Y : Fin n → Fin K → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (α : Fin n → Fin K → Fin T)
    (W_mm : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsSeqAttSVM φ m X Z α W_mm ∧
    ∀ (i : Fin n) (k : Fin K) (t : Fin T), t ∈ seqNeighborTokens X Z α W_mm i k →
      tokenScoreGen (h k) (Y i k) (X i t) < tokenScoreGen (h k) (Y i k) (X i (α i k))

/-- Sequential non-vacuous support-neighbor condition whenever higher-score tokens exist. -/
def HasNonemptySeqNeighborsWhenHigh {n T K d : ℕ}
    (h : Fin K → (Fin d → ℝ) → ℝ) (Y : Fin n → Fin K → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (α : Fin n → Fin K → Fin T)
    (W_mm : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (i : Fin n) (k : Fin K), (highScoreTokens (h k) (Y i k) (X i) (α i k)).Nonempty →
    (seqNeighborTokens X Z α W_mm i k).Nonempty

/-- All-optimal-neighbor assumption: `opt` is uniquely optimal in every sequence and for every
`α ≠ opt` with SVM solution `W_mm`, some `opt i` with `α i ≠ opt i` is a support neighbor. -/
def AllOptNeighborAssumption {n T d : ℕ} (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) :
    Prop :=
  (∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
    ∀ (α : Fin n → Fin T), α ≠ opt → ∀ W_mm : Matrix (Fin d) (Fin d) ℝ,
      IsAttSVM X z α W_mm → ∃ i : Fin n, α i ≠ opt i ∧ opt i ∈ neighborTokens X z α W_mm i

/-- Overparameterization global convergence conjecture: for Lebesgue-almost-every dataset `(X, z)`
satisfying `AllSupportTokens` and `AllOptNeighborAssumption` with unique optimal tokens `opt`,
gradient descent `gdIterateW` with a suitable constant learning rate `η > 0` and any initial
matrix `W₀` diverges in Frobenius norm and converges in direction to `W_mm / ‖W_mm‖`. -/
def OverparamGlobalConvergenceConjecture : Prop :=
  ∀ (n T d : ℕ), 0 < n → 1 < T → ∀ (ℓ : ℝ → ℝ), LossAssumption ℓ →
    ∀ (v : Fin d → ℝ) (Y : Fin n → ℝ), IsBinaryLabel Y → ∀ (opt : Fin n → Fin T),
    ∀ᵐ p : (Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ) ∂MeasureTheory.volume,
      let X : Fin n → Matrix (Fin T) (Fin d) ℝ := fun i ↦ Matrix.of (p.1 i)
      let z : Fin n → (Fin d → ℝ) := p.2
      AllSupportTokens X z opt → AllOptNeighborAssumption v Y X z opt →
      ∃ η : ℝ, 0 < η ∧ ∀ (W₀ W_mm : Matrix (Fin d) (Fin d) ℝ), IsAttSVM X z opt W_mm →
        Filter.Tendsto (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖⁻¹ •
          gdIterateW ℓ v Y X z η W₀ k) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm))

/-- Separating cone $\mathrm{cone}_\varepsilon(\alpha)$ of rank-`≤ m` matrices separating
low-score tokens from high-score tokens by `ε * ‖W‖`, guarded when `highScoreTokens` is empty.
-/
def separatingCone {n T d : ℕ} (m : ℕ) (h : (Fin d → ℝ) → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T)
    (ε : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {W | W.rank ≤ m ∧ ∀ i : Fin n, (highScoreTokens h (Y i) (X i) (α i)).Nonempty →
    ∃ t ∈ lowScoreTokens h (Y i) (X i) (α i),
      ∀ τ ∈ highScoreTokens h (Y i) (X i) (α i), ε * ‖W‖ ≤ (X i t - X i τ) ⬝ᵥ (W *ᵥ z i)}

/-- Sequential separating cone $\mathrm{cone}_\varepsilon(\alpha)$ across `(i, k)`, guarded when
`highScoreTokens` is empty. -/
def seqSeparatingCone {n T K d : ℕ} (m : ℕ) (h : Fin K → (Fin d → ℝ) → ℝ) (Y : Fin n → Fin K → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (Z : Fin n → Matrix (Fin K) (Fin d) ℝ)
    (α : Fin n → Fin K → Fin T) (ε : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {W | W.rank ≤ m ∧ ∀ (i : Fin n) (k : Fin K),
    (highScoreTokens (h k) (Y i k) (X i) (α i k)).Nonempty →
      ∃ t ∈ lowScoreTokens (h k) (Y i k) (X i) (α i k),
        ∀ τ ∈ highScoreTokens (h k) (Y i k) (X i) (α i k),
          ε * ‖W‖ ≤ (X i t - X i τ) ⬝ᵥ (W *ᵥ Z i k)}

/-- Top-score-preserving prediction head condition: each `h k` is Lipschitz in Euclidean `ℓ₂`
distance and convex combinations of `α i k` and lower-score tokens decay in score by at least
`c * (1 - s (α i k))`. -/
def HeadPreservesTopScore {n T K d : ℕ} (h : Fin K → (Fin d → ℝ) → ℝ) (Y : Fin n → Fin K → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (α : Fin n → Fin K → Fin T) : Prop :=
  (∃ L_h : ℝ, 0 ≤ L_h ∧ ∀ (k : Fin K) (x y : Fin d → ℝ),
    |h k x - h k y| ≤ L_h * ‖WithLp.toLp 2 (x - y)‖) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ (i : Fin n) (k : Fin K) (s : Fin T → ℝ),
    (∀ t ∈ insert (α i k) (lowScoreTokens (h k) (Y i k) (X i) (α i k)), 0 ≤ s t) →
    (∑ t ∈ insert (α i k) (lowScoreTokens (h k) (Y i k) (X i) (α i k)), s t) = 1 →
    tokenScoreGen (h k) (Y i k)
      (∑ t ∈ insert (α i k) (lowScoreTokens (h k) (Y i k) (X i) (α i k)), s t • X i t) ≤
      tokenScoreGen (h k) (Y i k) (X i (α i k)) - c * (1 - s (α i k))

section AssumptionAndConeLemmas

variable {n T K d m : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ) (ℓ : ℝ → ℝ)
  (h : (Fin d → ℝ) → ℝ) (hs : Fin K → (Fin d → ℝ) → ℝ) (v : Fin d → ℝ)
  (Y : Fin n → ℝ) (Ys : Fin n → Fin K → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
  (z : Fin n → (Fin d → ℝ)) (Z : Fin n → Matrix (Fin K) (Fin d) ℝ)
  (opt α : Fin n → Fin T) (αs : Fin n → Fin K → Fin T)
  (W_mm W : Matrix (Fin d) (Fin d) ℝ) (μ R y : ℝ)
  (X₀ : Matrix (Fin T) (Fin d) ℝ) (α₀ : Fin T) (i : Fin n) (k : Fin K)

lemma allSupportTokens_def : AllSupportTokens X z opt = (∃ W₀, IsAttSVM X z opt W₀ ∧
    ∀ i t, t ≠ opt i → (X i (opt i) - X i t) ⬝ᵥ (W₀ *ᵥ z i) = 1) := rfl
@[simp, grind =]
lemma allSupportTokens_iff : AllSupportTokens X z opt ↔ ∃ W₀, IsAttSVM X z opt W₀ ∧
    ∀ i t, t ≠ opt i → (X i (opt i) - X i t) ⬝ᵥ (W₀ *ᵥ z i) = 1 := Iff.rfl

theorem allSupportTokens_iff_of_isAttSVM {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVM X z opt W_mm) :
    AllSupportTokens X z opt ↔ ∀ i t, t ≠ opt i → (X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1 :=
  ⟨fun ⟨W', hW', hall⟩ ↦ by rw [hW.unique hW']; exact hall, fun hall ↦ ⟨W_mm, hW, hall⟩⟩

lemma equalNonOptimalScores_def :
    EqualNonOptimalScores v Y X opt = (∀ i t τ, t ≠ opt i → τ ≠ opt i →
      tokenScore v (Y i) (X i t) = tokenScore v (Y i) (X i τ) ∧
        tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (opt i))) := rfl
@[simp, grind =]
lemma equalNonOptimalScores_iff : EqualNonOptimalScores v Y X opt ↔ ∀ i t τ, t ≠ opt i → τ ≠ opt i →
    tokenScore v (Y i) (X i t) = tokenScore v (Y i) (X i τ) ∧
      tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (opt i)) := Iff.rfl

lemma tokenScoreAssumption_def : TokenScoreAssumption v Y X z opt =
    ((∀ i, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
      (AllSupportTokens X z opt ∨ EqualNonOptimalScores v Y X opt)) := rfl
@[simp, grind =]
lemma tokenScoreAssumption_iff : TokenScoreAssumption v Y X z opt ↔
    (∀ i, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
      (AllSupportTokens X z opt ∨ EqualNonOptimalScores v Y X opt) := Iff.rfl

lemma initialGradSeparating_def (ι : ℝ) : InitialGradSeparating ℓ v Y X z opt ι =
    (0 < ι ∧ ∀ i t, t ≠ opt i →
      ι ≤ (X i t - X i (opt i)) ⬝ᵥ (gradient (empRiskW ℓ v Y X z) 0 *ᵥ z i)) := rfl
@[simp, grind =]
lemma initialGradSeparating_iff (ι : ℝ) : InitialGradSeparating ℓ v Y X z opt ι ↔
    0 < ι ∧ ∀ i t, t ≠ opt i →
      ι ≤ (X i t - X i (opt i)) ⬝ᵥ (gradient (empRiskW ℓ v Y X z) 0 *ᵥ z i) := Iff.rfl

@[simp, grind =]
lemma mem_globalSepConeMain_iff : W ∈ globalSepConeMain X z opt μ R ↔
    R ≤ ‖W‖ ∧ W ≠ 0 ∧ ∀ i t, t ≠ opt i →
      μ ≤ ⟪Matrix.vecMulVec (X i (opt i) - X i t) (z i), ‖W‖⁻¹ • W⟫_ℝ := Iff.rfl

theorem mem_globalSepConeMain_iff_of_pos (hR : 0 < R) :
    W ∈ globalSepConeMain X z opt μ R ↔
      R ≤ ‖W‖ ∧ ∀ i t, t ≠ opt i → μ * ‖W‖ ≤ (X i (opt i) - X i t) ⬝ᵥ (W *ᵥ z i) := by
  rw [mem_globalSepConeMain_iff]
  refine ⟨fun ⟨hWR, _, hsep⟩ ↦ ⟨hWR, fun i t ht ↦ ?_⟩, fun ⟨hWR, hsep⟩ ↦ ?_⟩
  · have h1 := hsep i t ht
    rw [frobenius_inner_vecMulVec_smul] at h1
    exact (mul_comm μ ‖W‖).trans_le ((le_inv_mul_iff₀ (hR.trans_le hWR)).mp h1)
  · refine ⟨hWR, norm_pos_iff.mp (hR.trans_le hWR), fun i t ht ↦ ?_⟩
    rw [frobenius_inner_vecMulVec_smul]
    exact (le_inv_mul_iff₀ (hR.trans_le hWR)).mpr ((mul_comm ‖W‖ μ).trans_le (hsep i t ht))

@[simp, grind =]
lemma mem_globalSepSphere_iff : W ∈ globalSepSphere X z opt W_mm μ ↔
    W ≠ 0 ∧ ∀ i t, t ≠ opt i →
      μ / ‖W_mm‖ ≤ ⟪Matrix.vecMulVec (X i (opt i) - X i t) (z i), ‖W‖⁻¹ • W⟫_ℝ := Iff.rfl
@[simp, grind =]
lemma mem_globalSepCone_iff :
    W ∈ globalSepCone X z opt W_mm μ R ↔ W ∈ globalSepSphere X z opt W_mm μ ∧ R ≤ ‖W‖ := Iff.rfl

theorem globalSepCone_eq_globalSepConeMain :
    globalSepCone X z opt W_mm μ R = globalSepConeMain X z opt (μ / ‖W_mm‖) R := by
  ext W₀
  simp only [mem_globalSepCone_iff, mem_globalSepSphere_iff, mem_globalSepConeMain_iff]; tauto

@[simp, grind =]
lemma mem_localCorrSphere_iff :
    W ∈ localCorrSphere W_mm μ ↔ W ≠ 0 ∧ 1 - μ ≤ ⟪‖W‖⁻¹ • W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := Iff.rfl
@[simp, grind =]
lemma mem_localCorrCone_iff :
    W ∈ localCorrCone W_mm μ R ↔ W ∈ localCorrSphere W_mm μ ∧ R ≤ ‖W‖ := Iff.rfl

theorem self_mem_localCorrSphere {W_mm : Matrix (Fin d) (Fin d) ℝ} (hW : W_mm ≠ 0)
    {μ : ℝ} (hμ : 0 ≤ μ) : W_mm ∈ localCorrSphere W_mm μ := by
  refine ⟨hW, ?_⟩
  rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hW), one_pow]
  linarith

lemma neighborTokens_def : neighborTokens X z α W_mm i =
    Finset.univ.filter fun t ↦ t ≠ α i ∧ (X i (α i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1 := rfl
@[simp, grind =]
lemma mem_neighborTokens_iff (t : Fin T) : t ∈ neighborTokens X z α W_mm i ↔
    t ≠ α i ∧ (X i (α i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1 := by
  simp only [neighborTokens_def, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_neighborTokens_iff_eq_one (t : Fin T) :
    t ∈ neighborTokens X z α W_mm i ↔ (X i (α i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) = 1 :=
  (mem_neighborTokens_iff X z α W_mm i t).trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨by rintro rfl; simp at h, h⟩⟩

theorem notMem_neighborTokens_self : α i ∉ neighborTokens X z α W_mm i := by simp

lemma isLocallyOptimalIndices_def : IsLocallyOptimalIndices v Y X z α W_mm =
    (IsAttSVM X z α W_mm ∧ ∀ i t, t ∈ neighborTokens X z α W_mm i →
      tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (α i))) := rfl
@[simp, grind =]
lemma isLocallyOptimalIndices_iff : IsLocallyOptimalIndices v Y X z α W_mm ↔
    IsAttSVM X z α W_mm ∧ ∀ i t, t ∈ neighborTokens X z α W_mm i →
      tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (α i)) := Iff.rfl

lemma lowScoreTokens_def : lowScoreTokens h y X₀ α₀ =
    Finset.univ.filter fun t ↦ tokenScoreGen h y (X₀ t) < tokenScoreGen h y (X₀ α₀) := rfl
@[simp, grind =]
lemma mem_lowScoreTokens_iff (t : Fin T) :
    t ∈ lowScoreTokens h y X₀ α₀ ↔ tokenScoreGen h y (X₀ t) < tokenScoreGen h y (X₀ α₀) := by
  simp only [lowScoreTokens_def, Finset.mem_filter, Finset.mem_univ, true_and]
theorem notMem_lowScoreTokens_self : α₀ ∉ lowScoreTokens h y X₀ α₀ := by simp

lemma highScoreTokens_def : highScoreTokens h y X₀ α₀ =
    Finset.univ.filter fun t ↦ t ≠ α₀ ∧ tokenScoreGen h y (X₀ α₀) ≤ tokenScoreGen h y (X₀ t) :=
  rfl
@[simp, grind =]
lemma mem_highScoreTokens_iff (t : Fin T) : t ∈ highScoreTokens h y X₀ α₀ ↔
    t ≠ α₀ ∧ tokenScoreGen h y (X₀ α₀) ≤ tokenScoreGen h y (X₀ t) := by
  simp only [highScoreTokens_def, Finset.mem_filter, Finset.mem_univ, true_and]
theorem notMem_highScoreTokens_self : α₀ ∉ highScoreTokens h y X₀ α₀ := by simp

theorem disjoint_lowScoreTokens_highScoreTokens :
    Disjoint (lowScoreTokens h y X₀ α₀) (highScoreTokens h y X₀ α₀) :=
  Finset.disjoint_left.mpr fun t hlow hhigh ↦ not_lt_of_ge
    (mem_highScoreTokens_iff h y X₀ α₀ t |>.mp hhigh).2
    (mem_lowScoreTokens_iff h y X₀ α₀ t |>.mp hlow)

theorem highScoreTokens_eq_empty_of_isUniqueOptimalToken {h : (Fin d → ℝ) → ℝ}
    {y : ℝ} {X₀ : Matrix (Fin T) (Fin d) ℝ} {opt₀ : Fin T}
    (hopt : IsUniqueOptimalToken (fun t ↦ tokenScoreGen h y (X₀ t)) opt₀) :
    highScoreTokens h y X₀ opt₀ = ∅ := by
  ext t; simp only [mem_highScoreTokens_iff, Finset.notMem_empty, iff_false, not_and, not_le]
  exact fun ht ↦ hopt t ht

lemma hasNonemptyNeighborsWhenHigh_def : HasNonemptyNeighborsWhenHigh v Y X z α W_mm = (∀ i,
    (highScoreTokens (linearHead v) (Y i) (X i) (α i)).Nonempty →
      (neighborTokens X z α W_mm i).Nonempty) := rfl
@[simp, grind =]
lemma hasNonemptyNeighborsWhenHigh_iff : HasNonemptyNeighborsWhenHigh v Y X z α W_mm ↔ ∀ i,
    (highScoreTokens (linearHead v) (Y i) (X i) (α i)).Nonempty →
      (neighborTokens X z α W_mm i).Nonempty := Iff.rfl

theorem isLocallyOptimalIndices_of_unique_optimal {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    (hW : IsAttSVM X z opt W_mm) : IsLocallyOptimalIndices v Y X z opt W_mm :=
  ⟨hW, fun i t ht ↦ hopt i t (mem_neighborTokens_iff X z opt W_mm i t |>.mp ht).1⟩

theorem hasNonemptyNeighborsWhenHigh_of_unique_optimal {v : Fin d → ℝ}
    {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} (W_mm : Matrix (Fin d) (Fin d) ℝ)
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) :
    HasNonemptyNeighborsWhenHigh v Y X z opt W_mm := fun i hne ↦ by
  rw [highScoreTokens_eq_empty_of_isUniqueOptimalToken (hopt i)] at hne
  exact absurd hne Finset.not_nonempty_empty

lemma seqNeighborTokens_def : seqNeighborTokens X Z αs W_mm i k = Finset.univ.filter fun t ↦
    t ≠ αs i k ∧ (X i (αs i k) - X i t) ⬝ᵥ (W_mm *ᵥ Z i k) = 1 := rfl
@[simp, grind =]
lemma mem_seqNeighborTokens_iff (t : Fin T) : t ∈ seqNeighborTokens X Z αs W_mm i k ↔
    t ≠ αs i k ∧ (X i (αs i k) - X i t) ⬝ᵥ (W_mm *ᵥ Z i k) = 1 := by
  simp only [seqNeighborTokens_def, Finset.mem_filter, Finset.mem_univ, true_and]

lemma isSeqLocallyOptimalIndices_def : IsSeqLocallyOptimalIndices φ m hs Ys X Z αs W_mm =
    (IsSeqAttSVM φ m X Z αs W_mm ∧ ∀ i k t, t ∈ seqNeighborTokens X Z αs W_mm i k →
      tokenScoreGen (hs k) (Ys i k) (X i t) < tokenScoreGen (hs k) (Ys i k) (X i (αs i k))) :=
  rfl
@[simp, grind =]
lemma isSeqLocallyOptimalIndices_iff : IsSeqLocallyOptimalIndices φ m hs Ys X Z αs W_mm ↔
    IsSeqAttSVM φ m X Z αs W_mm ∧ ∀ i k t, t ∈ seqNeighborTokens X Z αs W_mm i k →
      tokenScoreGen (hs k) (Ys i k) (X i t) < tokenScoreGen (hs k) (Ys i k) (X i (αs i k)) :=
  Iff.rfl

lemma hasNonemptySeqNeighborsWhenHigh_def : HasNonemptySeqNeighborsWhenHigh hs Ys X Z αs W_mm =
    (∀ i k, (highScoreTokens (hs k) (Ys i k) (X i) (αs i k)).Nonempty →
      (seqNeighborTokens X Z αs W_mm i k).Nonempty) := rfl
@[simp, grind =]
lemma hasNonemptySeqNeighborsWhenHigh_iff : HasNonemptySeqNeighborsWhenHigh hs Ys X Z αs W_mm ↔
    ∀ i k, (highScoreTokens (hs k) (Ys i k) (X i) (αs i k)).Nonempty →
      (seqNeighborTokens X Z αs W_mm i k).Nonempty := Iff.rfl

lemma allOptNeighborAssumption_def : AllOptNeighborAssumption v Y X z opt =
    ((∀ i, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
      ∀ α', α' ≠ opt → ∀ W₀, IsAttSVM X z α' W₀ →
        ∃ i, α' i ≠ opt i ∧ opt i ∈ neighborTokens X z α' W₀ i) := rfl
@[simp, grind =]
lemma allOptNeighborAssumption_iff : AllOptNeighborAssumption v Y X z opt ↔
    (∀ i, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) ∧
      ∀ α', α' ≠ opt → ∀ W₀, IsAttSVM X z α' W₀ →
        ∃ i, α' i ≠ opt i ∧ opt i ∈ neighborTokens X z α' W₀ i := Iff.rfl

theorem AllOptNeighborAssumption.not_isLocallyOptimalIndices_of_ne {v : Fin d → ℝ}
    {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} (hD : AllOptNeighborAssumption v Y X z opt) {α' : Fin n → Fin T}
    (hne : α' ≠ opt) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    ¬ IsLocallyOptimalIndices v Y X z α' W₀ := fun hloc ↦
  let ⟨i, hne_i, hnei⟩ := hD.2 α' hne W₀ hloc.1
  lt_asymm (hloc.2 i (opt i) hnei) (hD.1 i (α' i) hne_i)

lemma overparamGlobalConvergenceConjecture_def : OverparamGlobalConvergenceConjecture =
    (∀ (n T d : ℕ), 0 < n → 1 < T → ∀ (ℓ : ℝ → ℝ), LossAssumption ℓ →
      ∀ (v : Fin d → ℝ) (Y : Fin n → ℝ), IsBinaryLabel Y → ∀ (opt : Fin n → Fin T),
      ∀ᵐ p : (Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ) ∂MeasureTheory.volume,
        let X : Fin n → Matrix (Fin T) (Fin d) ℝ := fun i ↦ Matrix.of (p.1 i)
        let z : Fin n → (Fin d → ℝ) := p.2
        AllSupportTokens X z opt → AllOptNeighborAssumption v Y X z opt →
        ∃ η : ℝ, 0 < η ∧ ∀ (W₀ W_mm : Matrix (Fin d) (Fin d) ℝ), IsAttSVM X z opt W_mm →
          Filter.Tendsto (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖) Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖⁻¹ •
            gdIterateW ℓ v Y X z η W₀ k) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm))) := rfl

@[simp, grind =]
lemma mem_separatingCone_iff (ε : ℝ) : W ∈ separatingCone m h Y X z α ε ↔
    W.rank ≤ m ∧ ∀ i, (highScoreTokens h (Y i) (X i) (α i)).Nonempty →
      ∃ t ∈ lowScoreTokens h (Y i) (X i) (α i),
        ∀ τ ∈ highScoreTokens h (Y i) (X i) (α i), ε * ‖W‖ ≤ (X i t - X i τ) ⬝ᵥ (W *ᵥ z i) :=
  Iff.rfl

@[simp, grind =]
lemma mem_seqSeparatingCone_iff (ε : ℝ) : W ∈ seqSeparatingCone m hs Ys X Z αs ε ↔
    W.rank ≤ m ∧ ∀ i k, (highScoreTokens (hs k) (Ys i k) (X i) (αs i k)).Nonempty →
      ∃ t ∈ lowScoreTokens (hs k) (Ys i k) (X i) (αs i k),
        ∀ τ ∈ highScoreTokens (hs k) (Ys i k) (X i) (αs i k),
          ε * ‖W‖ ≤ (X i t - X i τ) ⬝ᵥ (W *ᵥ Z i k) := Iff.rfl

theorem separatingCone_eq_rankLe_of_unique_optimal (ε : ℝ)
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScoreGen h (Y i) (X i t)) (opt i)) :
    separatingCone m h Y X z opt ε = {W | W.rank ≤ m} := by
  ext W₀; simp only [mem_separatingCone_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _ i hne; rw [highScoreTokens_eq_empty_of_isUniqueOptimalToken (hopt i)] at hne
  exact absurd hne Finset.not_nonempty_empty

theorem seqSeparatingCone_eq_rankLe_of_unique_optimal (opts : Fin n → Fin K → Fin T) (ε : ℝ)
    (hopt : ∀ (i : Fin n) (k : Fin K),
      IsUniqueOptimalToken (fun t ↦ tokenScoreGen (hs k) (Ys i k) (X i t)) (opts i k)) :
    seqSeparatingCone m hs Ys X Z opts ε = {W | W.rank ≤ m} := by
  ext W₀; simp only [mem_seqSeparatingCone_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _ i k hne; rw [highScoreTokens_eq_empty_of_isUniqueOptimalToken (hopt i k)] at hne
  exact absurd hne Finset.not_nonempty_empty

lemma headPreservesTopScore_def : HeadPreservesTopScore hs Ys X αs =
    ((∃ L_h : ℝ, 0 ≤ L_h ∧ ∀ k x y, |hs k x - hs k y| ≤ L_h * ‖WithLp.toLp 2 (x - y)‖) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ i k (s : Fin T → ℝ),
      (∀ t ∈ insert (αs i k) (lowScoreTokens (hs k) (Ys i k) (X i) (αs i k)), 0 ≤ s t) →
      (∑ t ∈ insert (αs i k) (lowScoreTokens (hs k) (Ys i k) (X i) (αs i k)), s t) = 1 →
      tokenScoreGen (hs k) (Ys i k)
        (∑ t ∈ insert (αs i k) (lowScoreTokens (hs k) (Ys i k) (X i) (αs i k)), s t • X i t) ≤
        tokenScoreGen (hs k) (Ys i k) (X i (αs i k)) - c * (1 - s (αs i k))) := rfl
@[simp, grind =]
lemma headPreservesTopScore_iff : HeadPreservesTopScore hs Ys X αs ↔
    (∃ L_h : ℝ, 0 ≤ L_h ∧ ∀ k x y, |hs k x - hs k y| ≤ L_h * ‖WithLp.toLp 2 (x - y)‖) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ i k (s : Fin T → ℝ),
      (∀ t ∈ insert (αs i k) (lowScoreTokens (hs k) (Ys i k) (X i) (αs i k)), 0 ≤ s t) →
      (∑ t ∈ insert (αs i k) (lowScoreTokens (hs k) (Ys i k) (X i) (αs i k)), s t) = 1 →
      tokenScoreGen (hs k) (Ys i k)
        (∑ t ∈ insert (αs i k) (lowScoreTokens (hs k) (Ys i k) (X i) (αs i k)), s t • X i t) ≤
        tokenScoreGen (hs k) (Ys i k) (X i (αs i k)) - c * (1 - s (αs i k)) := Iff.rfl

theorem linearHead_preservesTopScore (vk : Fin K → (Fin d → ℝ)) :
    HeadPreservesTopScore (fun k ↦ linearHead (vk k)) Ys X αs := by
  classical
  refine ⟨⟨∑ k : Fin K, ‖WithLp.toLp 2 (vk k)‖,
      Finset.sum_nonneg fun k _ ↦ norm_nonneg _, fun k x y ↦ ?_⟩, ?_⟩
  · have hsub : linearHead (vk k) x - linearHead (vk k) y = linearHead (vk k) (x - y) := by
      simp [linearHead_apply, dotProduct_sub]
    rw [hsub]
    exact (abs_linearHead_le (vk k) (x - y)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j : Fin K ↦ ‖WithLp.toLp 2 (vk j)‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_univ k)) (norm_nonneg _))
  · let low : Fin n → Fin K → Finset (Fin T) :=
      fun i k ↦ lowScoreTokens (linearHead (vk k)) (Ys i k) (X i) (αs i k)
    let S : Finset (Fin n × Fin K × Fin T) := Finset.univ.filter fun p ↦ p.2.2 ∈ low p.1 p.2.1
    by_cases hS : S.Nonempty
    · let c : ℝ := S.inf' hS fun p ↦
        tokenScore (vk p.2.1) (Ys p.1 p.2.1) (X p.1 (αs p.1 p.2.1)) -
          tokenScore (vk p.2.1) (Ys p.1 p.2.1) (X p.1 p.2.2)
      have hc_pos : 0 < c := (Finset.lt_inf'_iff hS).mpr fun ⟨i, k, t⟩ hp ↦ sub_pos.mpr
        ((mem_lowScoreTokens_iff (linearHead (vk k)) (Ys i k) (X i) (αs i k) t).mp
          (Finset.mem_filter.mp hp).2)
      refine ⟨c, hc_pos, fun i k s hs_nonneg hs_sum ↦ ?_⟩
      dsimp only at hs_nonneg hs_sum ⊢
      have hnotMem : αs i k ∉ low i k :=
        notMem_lowScoreTokens_self (linearHead (vk k)) (Ys i k) (X i) (αs i k)
      change ∑ t ∈ insert (αs i k) (low i k), s t = 1 at hs_sum
      change tokenScoreGen (linearHead (vk k)) (Ys i k)
          (∑ t ∈ insert (αs i k) (low i k), s t • X i t) ≤
        tokenScore (vk k) (Ys i k) (X i (αs i k)) - c * (1 - s (αs i k))
      rw [Finset.sum_insert hnotMem] at hs_sum ⊢
      have hscore_sum :
          tokenScoreGen (linearHead (vk k)) (Ys i k)
              (s (αs i k) • X i (αs i k) + ∑ t ∈ low i k, s t • X i t) =
            s (αs i k) * tokenScore (vk k) (Ys i k) (X i (αs i k)) +
              ∑ t ∈ low i k, s t * tokenScore (vk k) (Ys i k) (X i t) := by
        simp only [tokenScoreGen_apply, tokenScore_apply, linearHead_apply, dotProduct_add,
          dotProduct_smul, dotProduct_sum, mul_add, Finset.mul_sum, smul_eq_mul]
        have h0 : Ys i k * (s (αs i k) * (vk k ⬝ᵥ X i (αs i k))) =
            s (αs i k) * (Ys i k * (vk k ⬝ᵥ X i (αs i k))) := mul_left_comm _ _ _
        rw [h0]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)
      rw [hscore_sum]
      have h1 : 1 - s (αs i k) = ∑ t ∈ low i k, s t := by linarith
      have hdecomp :
          tokenScore (vk k) (Ys i k) (X i (αs i k)) - c * (1 - s (αs i k)) =
            s (αs i k) * tokenScore (vk k) (Ys i k) (X i (αs i k)) +
              ∑ t ∈ low i k, s t * (tokenScore (vk k) (Ys i k) (X i (αs i k)) - c) := by
        have hsub :
            (∑ t ∈ low i k, s t * (tokenScore (vk k) (Ys i k) (X i (αs i k)) - c)) =
              (∑ t ∈ low i k, s t) * tokenScore (vk k) (Ys i k) (X i (αs i k)) -
                ∑ t ∈ low i k, c * s t := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsub, ← Finset.mul_sum, ← h1]; ring
      rw [hdecomp]
      gcongr with t ht
      · exact hs_nonneg t (Finset.mem_insert_of_mem ht)
      · have hc_le : c ≤ tokenScore (vk k) (Ys i k) (X i (αs i k)) -
            tokenScore (vk k) (Ys i k) (X i t) :=
          Finset.inf'_le (f := fun p : Fin n × Fin K × Fin T ↦
            tokenScore (vk p.2.1) (Ys p.1 p.2.1) (X p.1 (αs p.1 p.2.1)) -
              tokenScore (vk p.2.1) (Ys p.1 p.2.1) (X p.1 p.2.2))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, k, t), ht⟩)
        linarith
    · refine ⟨1, zero_lt_one, fun i k s _ hs_sum ↦ ?_⟩
      dsimp only at hs_sum ⊢
      have hempty : low i k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦
        hS ⟨(i, k, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      change ∑ t ∈ insert (αs i k) (low i k), s t = 1 at hs_sum
      change tokenScoreGen (linearHead (vk k)) (Ys i k)
          (∑ t ∈ insert (αs i k) (low i k), s t • X i t) ≤
        tokenScore (vk k) (Ys i k) (X i (αs i k)) - 1 * (1 - s (αs i k))
      have hs1 : s (αs i k) = 1 := by simpa [hempty] using hs_sum
      have hvec1 : (∑ t ∈ insert (αs i k) (low i k), s t • X i t) = X i (αs i k) := by
        rw [hempty]; simp [hs1]
      rw [hvec1, hs1]; simp

theorem linearHead_const_preservesTopScore :
    HeadPreservesTopScore (fun _ : Fin K ↦ linearHead v) Ys X αs :=
  linearHead_preservesTopScore Ys X αs (fun _ ↦ v)

end AssumptionAndConeLemmas

end AssumptionsAndCones

end Papers.arxiv_2308_16898
