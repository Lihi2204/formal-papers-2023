module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641v4, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03641.Optimality

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global Convergence and Subproblem Subgradient Bounds for OBCD

This module formalizes Section 4.1 (Definition 4.1 and Theorem 4.2) and Lemma 4.4 (together
with its Appendix F.1–F.2 proofs and fresh-block counterexample) of Ganzhao Yuan, *"A Block
Coordinate Descent Method for Nonsmooth Composite Optimization under Orthogonality Constraints"*
(`arXiv:2304.03641v4`).

## Main declarations

* `exactBlockMinSet`: exact block subproblem solution set for `OBCD-Exact` (`obcdExactERealObj`).
* `bskStationarityGap`, `IsEpsBSkPoint`, `isEpsBSkPoint_of_isBSkPoint`: Definition 4.1
  (`def:J:e`, `L809–811`) ($\mathcal{J}^\star(X)$ and $\epsilon$-$\mathrm{BS}_k$-point).
* `obcdExact_sufficient_decrease`, `bskStationarityGap_le_expected_decrease`,
  `obcdPrefix`, `obcdPath`, `obcdExact_expected_iteration_bound`: Theorem 4.2(a)–(b)
  (`the:convergence`, `L824–843`) sufficient decrease and global $\mathcal{O}(\epsilon^{-1})$
  expected stationarity bounds for `OBCD-Exact`.
* `nonvacuity_obcdExact_expected_iteration_bound`: concrete $\mathrm{St}(2, 1)$ joint-hypothesis
  non-vacuity witness instantiating `obcdExact_expected_iteration_bound`.
* `phiConst`, `blockRiemSubdiffAtOne`, `blockRiemSubdiffAtOne_eq_image_stiefelCanonicalGrad`,
  `spectralNorm_reducedHessian_le`, `norm_blockRiemSubdiffAtOne_le_phiConst`,
  `infDist_zero_blockRiemSubdiffAtOne_le_phiConst`, `counterexample_lemma_4_4_fresh_block`:
  Lemma 4.4 (`lemma:conv:rate:ratio:2`, `L861–872`) active-block Riemannian subgradient bound and
  rational $\ell_1$-SPCA counterexample on $\mathrm{St}(3, 1)$ refuting the squared fresh-block
  expectation swap.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`),
Section 4.1 (`L803–889`) and Appendix F.1–F.2 (`L2836–3622`):
* `\label{def:J:e}` (`L809–811`) -> `bskStationarityGap`, `IsEpsBSkPoint`.
* `\label{the:convergence}` (`L824–843`, `\label{app:the:convergence}` `L2842–2901`) ->
  `obcdExact_sufficient_decrease`, `bskStationarityGap_le_expected_decrease`,
  `obcdExact_expected_iteration_bound`.
* `\label{lemma:conv:rate:ratio:2}` (`L861–872`, `\label{app:lemma:conv:rate:ratio:2}`
  `L3333–3622`) -> `phiConst`, `blockRiemSubdiffAtOne`,
  `blockRiemSubdiffAtOne_eq_image_stiefelCanonicalGrad`, `norm_blockRiemSubdiffAtOne_le_phiConst`,
  `infDist_zero_blockRiemSubdiffAtOne_le_phiConst`, `counterexample_lemma_4_4_fresh_block`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Stationarity Gaps, Sufficient Decrease, and Global `O(ε⁻¹)` Bounds (Theorem 4.2) -/

section GlobalConvergence

private lemma complRowPenalty_ne_bot {n r k : ℕ} {hRow : (Fin r → ℝ) → EReal}
    (hbot : ∀ v, hRow v ≠ ⊥) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    complRowPenalty hRow X B ≠ ⊥ := by
  rw [complRowPenalty_def]
  exact Finset.sum_induction _ (fun x : EReal ↦ x ≠ ⊥)
    (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (EReal.coe_ne_bot 0)
    fun a _ ↦ hbot (X a)

private lemma block_and_compl_ne_top_of_rowSepPenalty_ne_top {n r k : ℕ}
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X : Matrix (Fin n) (Fin r) ℝ} (htop : rowSepPenalty hRow X ≠ ⊤) (B : Fin k ↪ Fin n) :
    rowSepPenalty hRow ((blockIndMat B)ᵀ * X) ≠ ⊤ ∧ complRowPenalty hRow X B ≠ ⊤ := by
  have hsplit := rowSepPenalty_eq_block_add_compl hRow X B
  refine ⟨fun hb_top ↦ htop ?_, fun hc_top ↦ htop ?_⟩
  · rw [hsplit, hb_top, EReal.top_add_of_ne_bot (complRowPenalty_ne_bot hbot X B)]
  · rw [hsplit, hc_top, EReal.add_top_of_ne_bot (rowSepPenalty_ne_bot hbot _)]

/-- Exact block subproblem global-minimizer set
$\arg\min_{V \in \mathrm{St}(k, k)} \mathcal{J}(V; X, \mathcal{B})$ (`def:J:e`,
`iclr2026_conference.tex:810`, denoted $\mathcal{K}$ in active v4). -/
noncomputable def exactBlockMinSet {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k) |
    IsMinOn (obcdExactERealObj gradfX hRow X B Q θ)
      (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V}

theorem exactBlockMinSet_def {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ) :
    exactBlockMinSet gradfX hRow X B Q θ = {V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k) |
      IsMinOn (obcdExactERealObj gradfX hRow X B Q θ)
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V} :=
  by unfold exactBlockMinSet; rfl

@[simp]
theorem mem_exactBlockMinSet_iff {n r k : ℕ} {gradfX : Matrix (Fin n) (Fin r) ℝ}
    {hRow : (Fin r → ℝ) → EReal} {X : Matrix (Fin n) (Fin r) ℝ} {B : Fin k ↪ Fin n}
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} {θ : ℝ} {V : Matrix (Fin k) (Fin k) ℝ} :
    V ∈ exactBlockMinSet gradfX hRow X B Q θ ↔ V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k) ∧
      IsMinOn (obcdExactERealObj gradfX hRow X B Q θ)
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V :=
  by unfold exactBlockMinSet; rfl

/-- Expected squared stationarity residual $\mathcal{J}^\star(X)$ (Definition 4.1, `def:J:e`,
`iclr2026_conference.tex:809–811`). -/
noncomputable def bskStationarityGap {n r : ℕ} (k : ℕ) (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal)
    (Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  ((allKBlocks n k).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks n k,
    Metric.infDist (1 : Matrix (Fin k) (Fin k) ℝ)
      (exactBlockMinSet gradfX hRow X B.toEmbedding (Q B) θ) ^ 2

theorem bskStationarityGap_def {n r : ℕ} (k : ℕ) (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal)
    (Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    bskStationarityGap k gradfX hRow Q θ X = ((allKBlocks n k).card : ℝ)⁻¹ *
      ∑ B ∈ allKBlocks n k, Metric.infDist (1 : Matrix (Fin k) (Fin k) ℝ)
        (exactBlockMinSet gradfX hRow X B.toEmbedding (Q B) θ) ^ 2 := by
  unfold bskStationarityGap; rfl

theorem bskStationarityGap_nonneg {n r : ℕ} (k : ℕ) (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal)
    (Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) : 0 ≤ bskStationarityGap k gradfX hRow Q θ X := by
  rw [bskStationarityGap_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Definition 4.1 (`def:J:e`, `iclr2026_conference.tex:809–811`): $X \in \mathrm{St}(n, r)$ is an
$\epsilon$-$\mathrm{BS}_k$-point if $\mathcal{J}^\star(X) \le \epsilon$ and every block minimizer
set is nonempty. -/
def IsEpsBSkPoint {n r : ℕ} (k : ℕ) (ε : ℝ) (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal)
    (Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
    bskStationarityGap k gradfX hRow Q θ X ≤ ε ∧
    ∀ B ∈ allKBlocks n k, (exactBlockMinSet gradfX hRow X B.toEmbedding (Q B) θ).Nonempty

theorem isEpsBSkPoint_def {n r : ℕ} (k : ℕ) (ε : ℝ) (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal)
    (Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    IsEpsBSkPoint k ε gradfX hRow Q θ X =
      (X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        bskStationarityGap k gradfX hRow Q θ X ≤ ε ∧
        ∀ B ∈ allKBlocks n k, (exactBlockMinSet gradfX hRow X B.toEmbedding (Q B) θ).Nonempty) :=
  by unfold IsEpsBSkPoint; rfl

@[simp]
theorem isEpsBSkPoint_iff {n r : ℕ} {k : ℕ} {ε : ℝ} {gradfX : Matrix (Fin n) (Fin r) ℝ}
    {hRow : (Fin r → ℝ) → EReal}
    {Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} {θ : ℝ}
    {X : Matrix (Fin n) (Fin r) ℝ} :
    IsEpsBSkPoint k ε gradfX hRow Q θ X ↔
      X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        bskStationarityGap k gradfX hRow Q θ X ≤ ε ∧
        ∀ B ∈ allKBlocks n k, (exactBlockMinSet gradfX hRow X B.toEmbedding (Q B) θ).Nonempty :=
  by unfold IsEpsBSkPoint; rfl

/-- Every exact $\mathrm{BS}_k$-point is an $\epsilon$-$\mathrm{BS}_k$-point for any `0 ≤ ε`. -/
theorem isEpsBSkPoint_of_isBSkPoint {n r k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {gradfX : Matrix (Fin n) (Fin r) ℝ} {hRow : (Fin r → ℝ) → EReal}
    {Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} {θ : ℝ}
    {X : Matrix (Fin n) (Fin r) ℝ} (hBS : IsBSkPoint k gradfX hRow Q θ X) :
    IsEpsBSkPoint k ε gradfX hRow Q θ X := by
  rcases isBSkPoint_iff.mp hBS with ⟨hX, hmin⟩
  have hmem : ∀ B ∈ allKBlocks n k, 1 ∈ exactBlockMinSet gradfX hRow X B.toEmbedding (Q B) θ :=
    fun B hB ↦ mem_exactBlockMinSet_iff.mpr ⟨Matrix.isOrthonormalCols_one, hmin B hB⟩
  refine isEpsBSkPoint_iff.mpr ⟨hX, ?_, fun B hB ↦ ⟨1, hmem B hB⟩⟩
  rw [bskStationarityGap_def, Finset.sum_eq_zero fun B hB ↦ by
    rw [Metric.infDist_zero_of_mem (hmem B hB), zero_pow two_ne_zero], mul_zero]
  exact hε

private lemma blockUpdate_penalty_diff_and_ne_top {n r k : ℕ}
    (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X : Matrix (Fin n) (Fin r) ℝ} (htop : rowSepPenalty hRow X ≠ ⊤) (B : Fin k ↪ Fin n)
    {Vbar : Matrix (Fin k) (Fin k) ℝ}
    (hV_top : rowSepPenalty hRow (Vbar * ((blockIndMat B)ᵀ * X)) ≠ ⊤) :
    let Xnext := blockUpdate X B Vbar
    rowSepPenalty hRow Xnext ≠ ⊤ ∧
      (compositeObj f hRow X).toReal - (compositeObj f hRow Xnext).toReal =
        f X - f Xnext + ((rowSepPenalty hRow ((blockIndMat B)ᵀ * X)).toReal -
          (rowSepPenalty hRow (Vbar * ((blockIndMat B)ᵀ * X))).toReal) := by
  intro Xnext
  obtain ⟨hb_top, hc_top⟩ := block_and_compl_ne_top_of_rowSepPenalty_ne_top hbot htop B
  have hb_bot : rowSepPenalty hRow ((blockIndMat B)ᵀ * X) ≠ ⊥ := rowSepPenalty_ne_bot hbot _
  have hc_bot : complRowPenalty hRow X B ≠ ⊥ := complRowPenalty_ne_bot hbot X B
  have hV_bot : rowSepPenalty hRow (Vbar * ((blockIndMat B)ᵀ * X)) ≠ ⊥ :=
    rowSepPenalty_ne_bot hbot _
  have hnext_top : rowSepPenalty hRow Xnext ≠ ⊤ := by
    rw [rowSepPenalty_blockUpdate, ← EReal.coe_toReal hV_top hV_bot,
      ← EReal.coe_toReal hc_top hc_bot, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  refine ⟨hnext_top, ?_⟩
  rw [compositeObj_def,
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) htop (rowSepPenalty_ne_bot hbot X),
    compositeObj_def,
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hnext_top
      (rowSepPenalty_ne_bot hbot Xnext),
    EReal.toReal_coe, EReal.toReal_coe, rowSepPenalty_blockUpdate,
    EReal.toReal_add hV_top hV_bot hc_top hc_bot, rowSepPenalty_eq_block_add_compl hRow X B,
    EReal.toReal_add hb_top hb_bot hc_top hc_bot]
  ring

/-- **Theorem 4.2(a) for `OBCD-Exact`** (`the:convergence`, `iclr2026_conference.tex:833`,
Appendix F.1 `L2851–2876`): sufficient decrease
$\frac{\theta}{2}\|X^+ - X\|_F^2 \le \frac{\theta}{2}\|\bar{V} - I_k\|_F^2 \le F(X) - F(X^+)$. -/
theorem obcdExact_sufficient_decrease {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (htop : rowSepPenalty hRow X ≠ ⊤) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    (hQ : (Q - reducedHessian H X B).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ)
    {Vbar : Matrix (Fin k) (Fin k) ℝ} (hVbar : Vbar ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k))
    (hopt : obcdExactERealObj (gradf X) hRow X B Q θ Vbar ≤
      obcdExactERealObj (gradf X) hRow X B Q θ 1) :
    let Xnext := blockUpdate X B Vbar
    Xnext ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
      rowSepPenalty hRow Xnext ≠ ⊤ ∧
      (θ / 2 : ℝ) * ‖Xnext - X‖ ^ 2 ≤ (θ / 2 : ℝ) * ‖Vbar - 1‖ ^ 2 ∧
      (θ / 2 : ℝ) * ‖Vbar - 1‖ ^ 2 ≤
        (compositeObj f hRow X).toReal - (compositeObj f hRow Xnext).toReal := by
  intro Xnext
  have hb_top := (block_and_compl_ne_top_of_rowSepPenalty_ne_top hbot htop B).1
  rw [obcdExactERealObj_one, obcdExactERealObj_def] at hopt
  have hV_top : rowSepPenalty hRow (Vbar * ((blockIndMat B)ᵀ * X)) ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hopt
    exact hb_top (top_le_iff.mp hopt)
  obtain ⟨hnext_top, hdiff⟩ := blockUpdate_penalty_diff_and_ne_top f hbot htop B hV_top
  rw [← EReal.coe_toReal hV_top (rowSepPenalty_ne_bot hbot _),
    ← EReal.coe_toReal hb_top (rowSepPenalty_ne_bot hbot _), ← EReal.coe_add,
    EReal.coe_le_coe_iff, weightedNormSq_add, weightedNormSq_smul, weightedNormSq_one] at hopt
  refine ⟨blockUpdate_mem_stiefelMatrixSet hX B hVbar, hnext_top, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (half_norm_blockUpdate_sub_sq_le hX B Vbar) hθ]
  · rw [hdiff]
    linarith [hf.le_block_majorant X B Vbar hQ]

/-- One-step uniform-expectation stationarity-gap bound for `OBCD-Exact`
(`iclr2026_conference.tex:2885–2900`). -/
theorem bskStationarityGap_le_expected_decrease {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (htop : rowSepPenalty hRow X ≠ ⊤)
    {Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    (hQ : ∀ B ∈ allKBlocks n k, (Q B - reducedHessian H X B.toEmbedding).PosSemidef)
    {θ : ℝ} (hθ : 0 < θ)
    {Vbar : Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hVbar : ∀ B ∈ allKBlocks n k,
      Vbar B ∈ exactBlockMinSet (gradf X) hRow X B.toEmbedding (Q B) θ) :
    bskStationarityGap k (gradf X) hRow Q θ X ≤
        ((allKBlocks n k).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks n k, ‖Vbar B - 1‖ ^ 2 ∧
      ((allKBlocks n k).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks n k, ‖Vbar B - 1‖ ^ 2 ≤
        (2 / θ) * (((allKBlocks n k).card : ℝ)⁻¹ *
          ∑ B ∈ allKBlocks n k,
            ((compositeObj f hRow X).toReal -
              (compositeObj f hRow (blockUpdate X B.toEmbedding (Vbar B))).toReal)) := by
  refine ⟨?_, ?_⟩
  · rw [bskStationarityGap_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B hB ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ Metric.infDist_nonneg
      ((Metric.infDist_le_dist_of_mem (hVbar B hB)).trans_eq (dist_eq_norm_sub' 1 (Vbar B))) 2
  · rw [← mul_assoc, mul_comm (2 / θ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B hB ↦ ?_
    obtain ⟨hVB_st, hVB_min⟩ := mem_exactBlockMinSet_iff.mp (hVbar B hB)
    have hdec := (obcdExact_sufficient_decrease hf hbot hX htop B.toEmbedding (hQ B hB) hθ.le
      hVB_st (hVB_min Matrix.isOrthonormalCols_one)).2.2.2
    exact ((le_div_iff₀' (show (0 : ℝ) < θ / 2 by positivity)).mpr hdec).trans_eq (by ring)

/-- Recursive $t$-step `OBCD` iterate generated from initial matrix `X₀` along a finite sequence
of working sets `u : Fin t → ↥(allKBlocks n k)` using block-step rule `stepV`. -/
def obcdPrefix {n r k : ℕ} (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ) :
    ∀ {t : ℕ}, (Fin t → ↥(allKBlocks n k)) → Matrix (Fin n) (Fin r) ℝ
  | 0, _ => X₀
  | t + 1, u =>
    let Xt := obcdPrefix X₀ stepV (Fin.init u)
    let B := (u (Fin.last t)).1
    blockUpdate Xt B.toEmbedding (stepV Xt B)

/-- Definitional expansion of `obcdPrefix` at `t = 0`. -/
@[simp]
theorem obcdPrefix_zero {n r k : ℕ} (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ)
    (u : Fin 0 → ↥(allKBlocks n k)) :
    obcdPrefix X₀ stepV u = X₀ := by
  unfold obcdPrefix; rfl

/-- Definitional expansion of `obcdPrefix` at `t + 1`. -/
theorem obcdPrefix_succ {n r k t : ℕ} (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ)
    (u : Fin (t + 1) → ↥(allKBlocks n k)) :
    obcdPrefix X₀ stepV u =
      blockUpdate (obcdPrefix X₀ stepV (Fin.init u)) (u (Fin.last t)).1.toEmbedding
        (stepV (obcdPrefix X₀ stepV (Fin.init u)) (u (Fin.last t)).1) := by
  conv_lhs => unfold obcdPrefix

/-- Sample-path state at step `t` (`0 ≤ t ≤ T`) along a $T$-step working-set trajectory
`ω : Fin T → ↥(allKBlocks n k)`. -/
def obcdPath {n r k T : ℕ} (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ)
    (ω : Fin T → ↥(allKBlocks n k)) (t : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  if ht : t ≤ T then obcdPrefix X₀ stepV (fun i : Fin t ↦ ω (Fin.castLE ht i))
  else obcdPrefix X₀ stepV ω

/-- Definitional expansion of `obcdPath`. -/
theorem obcdPath_def {n r k T : ℕ} (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ)
    (ω : Fin T → ↥(allKBlocks n k)) (t : ℕ) :
    obcdPath X₀ stepV ω t =
      if ht : t ≤ T then obcdPrefix X₀ stepV (fun i : Fin t ↦ ω (Fin.castLE ht i))
      else obcdPrefix X₀ stepV ω := by
  unfold obcdPath; rfl

@[simp]
theorem obcdPath_zero {n r k T : ℕ} (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ)
    (ω : Fin T → ↥(allKBlocks n k)) :
    obcdPath X₀ stepV ω 0 = X₀ := by
  simp [obcdPath_def]

theorem obcdPath_succ_of_lt {n r k T : ℕ} (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ)
    (ω : Fin T → ↥(allKBlocks n k)) {t : ℕ} (ht : t < T) :
    obcdPath X₀ stepV ω (t + 1) =
      blockUpdate (obcdPath X₀ stepV ω t) (ω ⟨t, ht⟩).1.toEmbedding
        (stepV (obcdPath X₀ stepV ω t) (ω ⟨t, ht⟩).1) := by
  have ht1 : t + 1 ≤ T := ht
  have ht0 : t ≤ T := ht.le
  simp only [obcdPath_def, ht1, ht0, ↓reduceDIte, obcdPrefix_succ]
  have hinit : Fin.init (fun i : Fin (t + 1) ↦ ω (Fin.castLE ht1 i)) =
      fun i : Fin t ↦ ω (Fin.castLE ht0 i) := by funext i; rfl
  have hlast : Fin.castLE ht1 (Fin.last t) = ⟨t, ht⟩ := rfl
  rw [hinit, hlast]

private lemma uniform_avg_obcdPath_eq_obcdPrefix {n r k T : ℕ} (hkn : k ≤ n)
    (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ)
    (ψ : Matrix (Fin n) (Fin r) ℝ → ℝ) {t : ℕ} (ht : t ≤ T) :
    (Fintype.card (Fin T → ↥(allKBlocks n k)) : ℝ)⁻¹ *
        ∑ ω : Fin T → ↥(allKBlocks n k), ψ (obcdPath X₀ stepV ω t) =
      (Fintype.card (Fin t → ↥(allKBlocks n k)) : ℝ)⁻¹ *
        ∑ u : Fin t → ↥(allKBlocks n k), ψ (obcdPrefix X₀ stepV u) := by
  let α := ↥(allKBlocks n k)
  have hα_pos : 0 < Fintype.card α := by
    rw [Fintype.card_coe, card_allKBlocks]
    exact Nat.choose_pos hkn
  have hadd : t + (T - t) = T := by omega
  let e : (Fin t → α) × (Fin (T - t) → α) ≃ (Fin T → α) :=
    (Equiv.sumArrowEquivProdArrow (Fin t) (Fin (T - t)) α).symm.trans
      (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hadd)) (Equiv.refl α))
  have hcard : Fintype.card (Fin T → α) =
      Fintype.card (Fin t → α) * Fintype.card (Fin (T - t) → α) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e.symm
  have hsum : (∑ ω : Fin T → α, ψ (obcdPath X₀ stepV ω t)) =
      (Fintype.card (Fin (T - t) → α) : ℝ) *
        ∑ u : Fin t → α, ψ (obcdPrefix X₀ stepV u) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have heval : ∀ (u : Fin t → α) (v : Fin (T - t) → α),
        obcdPath X₀ stepV (e (u, v)) t = obcdPrefix X₀ stepV u := fun u v ↦ by
      simp only [obcdPath_def, ht, ↓reduceDIte]
      congr 1
      funext ⟨i, hi⟩
      have hsymm : (finSumFinEquiv (m := t) (n := T - t)).symm ⟨i, by omega⟩ =
          Sum.inl ⟨i, hi⟩ :=
        (finSumFinEquiv (m := t) (n := T - t)).injective (by simp)
      change (Sum.elim u v) ((finSumFinEquiv (m := t) (n := T - t)).symm ⟨i, by omega⟩) = u ⟨i, hi⟩
      rw [hsymm, Sum.elim_inl]
    simp_rw [heval, Finset.sum_comm (s := Finset.univ (α := Fin t → α)), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hrest_pos : (0 : ℝ) < (Fintype.card (Fin (T - t) → α) : ℝ) := by
    rw [Nat.cast_pos, Fintype.card_fun, Fintype.card_fin]
    exact pow_pos hα_pos _
  rw [hsum, hcard, Nat.cast_mul, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ hrest_pos.ne']

private lemma uniform_avg_obcdPrefix_succ {n r k t : ℕ}
    (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ)
    (ψ : Matrix (Fin n) (Fin r) ℝ → ℝ) :
    (Fintype.card (Fin (t + 1) → ↥(allKBlocks n k)) : ℝ)⁻¹ *
        ∑ w : Fin (t + 1) → ↥(allKBlocks n k), ψ (obcdPrefix X₀ stepV w) =
      (Fintype.card (Fin t → ↥(allKBlocks n k)) : ℝ)⁻¹ *
        ∑ u : Fin t → ↥(allKBlocks n k),
          (((allKBlocks n k).card : ℝ)⁻¹ *
            ∑ B ∈ allKBlocks n k,
              ψ (blockUpdate (obcdPrefix X₀ stepV u) B.toEmbedding
                (stepV (obcdPrefix X₀ stepV u) B))) := by
  let α := ↥(allKBlocks n k)
  let e : (α × (Fin t → α)) ≃ (Fin (t + 1) → α) :=
    Fin.snocEquiv fun _ : Fin (t + 1) ↦ α
  have hcard : Fintype.card (Fin (t + 1) → α) = (allKBlocks n k).card * Fintype.card (Fin t → α) :=
    by
    have h1 := Fintype.card_congr e.symm
    rw [Fintype.card_prod, Fintype.card_coe] at h1
    exact h1
  have hsum : (∑ w : Fin (t + 1) → α, ψ (obcdPrefix X₀ stepV w)) =
      ∑ u : Fin t → α, ∑ B ∈ allKBlocks n k,
        ψ (blockUpdate (obcdPrefix X₀ stepV u) B.toEmbedding
          (stepV (obcdPrefix X₀ stepV u) B)) := by
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have heval : ∀ b : α, obcdPrefix X₀ stepV (e (b, u)) =
        blockUpdate (obcdPrefix X₀ stepV u) b.1.toEmbedding
          (stepV (obcdPrefix X₀ stepV u) b.1) := fun b ↦ by
      change obcdPrefix X₀ stepV (Fin.snoc u b) = _
      rw [obcdPrefix_succ, Fin.init_snoc, Fin.snoc_last]
    simp_rw [heval]
    exact (Finset.sum_coe_sort (allKBlocks n k) fun B ↦
      ψ (blockUpdate (obcdPrefix X₀ stepV u) B.toEmbedding
        (stepV (obcdPrefix X₀ stepV u) B)))
  rw [hsum, hcard, Nat.cast_mul, mul_inv, mul_comm ((allKBlocks n k).card : ℝ)⁻¹, mul_assoc,
    Finset.mul_sum]

private lemma sum_range_sub_succ (g : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ Finset.range m, (g t - g (t + 1)) = g 0 - g m := by
  induction m with
  | zero => simp
  | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring

private lemma uniform_trajectory_expected_gap_bound {n r k T : ℕ} (hkn : k ≤ n) (hT : 1 ≤ T)
    (f : Matrix (Fin n) (Fin r) ℝ → ℝ) (hRow : (Fin r → ℝ) → EReal)
    {X₀ : Matrix (Fin n) (Fin r) ℝ} (hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (htop₀ : rowSepPenalty hRow X₀ ≠ ⊤) {θ : ℝ} (hθ : 0 < θ)
    {stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hstep_inv : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r), rowSepPenalty hRow Y ≠ ⊤ →
      ∀ B ∈ allKBlocks n k,
        blockUpdate Y B.toEmbedding (stepV Y B) ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
          rowSepPenalty hRow (blockUpdate Y B.toEmbedding (stepV Y B)) ≠ ⊤)
    (gap : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hgap : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r), rowSepPenalty hRow Y ≠ ⊤ →
      gap Y ≤ (2 / θ) * (((allKBlocks n k).card : ℝ)⁻¹ *
        ∑ B ∈ allKBlocks n k,
          ((compositeObj f hRow Y).toReal -
            (compositeObj f hRow (blockUpdate Y B.toEmbedding (stepV Y B))).toReal)))
    {F_low : ℝ}
    (hlow : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r), rowSepPenalty hRow Y ≠ ⊤ →
      F_low ≤ (compositeObj f hRow Y).toReal) :
    (∃ t < T,
      (Fintype.card (Fin T → ↥(allKBlocks n k)) : ℝ)⁻¹ *
          ∑ ω : Fin T → ↥(allKBlocks n k), gap (obcdPath X₀ stepV ω t) ≤
        2 * ((compositeObj f hRow X₀).toReal - F_low) / (θ * T) ∧
      ∀ ω : Fin T → ↥(allKBlocks n k),
        obcdPath X₀ stepV ω t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
          rowSepPenalty hRow (obcdPath X₀ stepV ω t) ≠ ⊤) ∧
    (∀ ε > (0 : ℝ),
      2 * ((compositeObj f hRow X₀).toReal - F_low) / (θ * ε) ≤ T →
      ∃ t < T,
        (Fintype.card (Fin T → ↥(allKBlocks n k)) : ℝ)⁻¹ *
            ∑ ω : Fin T → ↥(allKBlocks n k), gap (obcdPath X₀ stepV ω t) ≤ ε ∧
          (∀ ω : Fin T → ↥(allKBlocks n k),
            obcdPath X₀ stepV ω t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
              rowSepPenalty hRow (obcdPath X₀ stepV ω t) ≠ ⊤) ∧
          ∃ ω : Fin T → ↥(allKBlocks n k), gap (obcdPath X₀ stepV ω t) ≤ ε) := by
  have hinv_prefix : ∀ (t : ℕ) (u : Fin t → ↥(allKBlocks n k)),
      obcdPrefix X₀ stepV u ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        rowSepPenalty hRow (obcdPrefix X₀ stepV u) ≠ ⊤ := by
    intro t
    induction t with
    | zero => intro u; simp [hX₀, htop₀]
    | succ t ih =>
      intro u
      rw [obcdPrefix_succ]
      exact hstep_inv _ (ih (Fin.init u)).1 (ih (Fin.init u)).2 _ (u (Fin.last t)).2
  have hinv_path : ∀ (t : ℕ), t ≤ T → ∀ ω : Fin T → ↥(allKBlocks n k),
      obcdPath X₀ stepV ω t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
        rowSepPenalty hRow (obcdPath X₀ stepV ω t) ≠ ⊤ := fun t ht ω ↦ by
    simp only [obcdPath_def, ht, ↓reduceDIte]
    exact hinv_prefix t _
  let E_gap : ℕ → ℝ := fun t ↦
    (Fintype.card (Fin T → ↥(allKBlocks n k)) : ℝ)⁻¹ *
      ∑ ω : Fin T → ↥(allKBlocks n k), gap (obcdPath X₀ stepV ω t)
  let E_obj : ℕ → ℝ := fun t ↦
    (Fintype.card (Fin t → ↥(allKBlocks n k)) : ℝ)⁻¹ *
      ∑ u : Fin t → ↥(allKBlocks n k), (compositeObj f hRow (obcdPrefix X₀ stepV u)).toReal
  have hstep_bound : ∀ t < T, E_gap t ≤ (2 / θ) * (E_obj t - E_obj (t + 1)) := fun t ht ↦ by
    dsimp only [E_gap, E_obj]
    rw [uniform_avg_obcdPath_eq_obcdPrefix hkn X₀ stepV gap ht.le,
      uniform_avg_obcdPrefix_succ X₀ stepV (fun Y ↦ (compositeObj f hRow Y).toReal),
      ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (2 / θ), mul_assoc]
    have hnn : (0 : ℝ) ≤ (Fintype.card (Fin t → ↥(allKBlocks n k)) : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (Fin t → ↥(allKBlocks n k))))
    refine mul_le_mul_of_nonneg_left ?_ hnn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    obtain ⟨hXt, htop_t⟩ := hinv_prefix t u
    have hcard_pos : (0 : ℝ) < (allKBlocks n k).card := by
      rw [Nat.cast_pos, card_allKBlocks]; exact Nat.choose_pos hkn
    refine (hgap _ hXt htop_t).trans_eq ?_
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hcard_pos.ne']
  have hE0 : E_obj 0 = (compositeObj f hRow X₀).toReal := by dsimp only [E_obj]; simp
  have hET : F_low ≤ E_obj T := by
    dsimp only [E_obj]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin T → ↥(allKBlocks n k)) := by
      rw [Nat.cast_pos, Fintype.card_fun, Fintype.card_coe, card_allKBlocks, Fintype.card_fin]
      exact pow_pos (Nat.choose_pos hkn) T
    refine (le_inv_mul_iff₀ hcard_pos).mpr ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u _ ↦ hlow _ (hinv_prefix T u).1 (hinv_prefix T u).2
  have hsum_gap : ∑ t ∈ Finset.range T, E_gap t ≤
      (2 / θ) * ((compositeObj f hRow X₀).toReal - F_low) := by
    calc ∑ t ∈ Finset.range T, E_gap t
        ≤ ∑ t ∈ Finset.range T, (2 / θ) * (E_obj t - E_obj (t + 1)) :=
          Finset.sum_le_sum fun t ht ↦ hstep_bound t (Finset.mem_range.mp ht)
      _ = (2 / θ) * (E_obj 0 - E_obj T) := by rw [← Finset.mul_sum, sum_range_sub_succ]
      _ ≤ (2 / θ) * ((compositeObj f hRow X₀).toReal - F_low) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    Finset.exists_min_image (Finset.range T) E_gap (Finset.nonempty_range_iff.mpr (by omega))
  have ht₀_lt : t₀ < T := Finset.mem_range.mp ht₀_mem
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have ht₀_bound : E_gap t₀ ≤ 2 * ((compositeObj f hRow X₀).toReal - F_low) / (θ * T) := by
    have hmul : (T : ℝ) * E_gap t₀ ≤ ∑ t ∈ Finset.range T, E_gap t := by
      have hc : ((Finset.range T).card : ℝ) = (T : ℝ) := by simp
      rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun t ht ↦ ht₀_min t ht
    rw [le_div_iff₀ (mul_pos hθ hT_pos)]
    have h1 : (T : ℝ) * E_gap t₀ ≤ 2 * ((compositeObj f hRow X₀).toReal - F_low) / θ :=
      hmul.trans (hsum_gap.trans_eq (by ring))
    have h2 := (le_div_iff₀ hθ).mp h1
    linarith
  refine ⟨⟨t₀, ht₀_lt, ht₀_bound, hinv_path t₀ ht₀_lt.le⟩, fun ε hε hT_ge ↦ ?_⟩
  have hε_bound : E_gap t₀ ≤ ε := by
    refine ht₀_bound.trans ?_
    rw [div_le_iff₀ (mul_pos hθ hT_pos)]
    exact ((div_le_iff₀ (mul_pos hθ hε)).mp hT_ge).trans_eq (by ring)
  obtain ⟨B₀, hB₀⟩ := allKBlocks_nonempty hkn
  have : Nonempty ↥(allKBlocks n k) := ⟨⟨B₀, hB₀⟩⟩
  obtain ⟨ω₀, _, hω₀_min⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin T → ↥(allKBlocks n k)))
    (fun ω ↦ gap (obcdPath X₀ stepV ω t₀)) Finset.univ_nonempty
  have hω_card_pos : (0 : ℝ) < Fintype.card (Fin T → ↥(allKBlocks n k)) := by
    rw [Nat.cast_pos, Fintype.card_fun, Fintype.card_coe, card_allKBlocks, Fintype.card_fin]
    exact pow_pos (Nat.choose_pos hkn) T
  have hω₀_le : gap (obcdPath X₀ stepV ω₀ t₀) ≤ E_gap t₀ := by
    dsimp only [E_gap]
    rw [le_inv_mul_iff₀ hω_card_pos, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ω _ ↦ hω₀_min ω (Finset.mem_univ ω)
  exact ⟨t₀, ht₀_lt, hε_bound, hinv_path t₀ ht₀_lt.le, ω₀, hω₀_le.trans hε_bound⟩

/-- **Theorem 4.2(b) for `OBCD-Exact`** (`the:convergence`, `iclr2026_conference.tex:829, 835`,
Appendix F.1 `L2879–2901`): global $\mathcal{O}(\epsilon^{-1})$ expected stationarity bound along
a $T$-step uniform working-set trajectory. -/
theorem obcdExact_expected_iteration_bound {n r k T : ℕ} (hkn : k ≤ n) (hT : 1 ≤ T)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X₀ : Matrix (Fin n) (Fin r) ℝ} (hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (htop₀ : rowSepPenalty hRow X₀ ≠ ⊤)
    {Q : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    (hQ : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r), ∀ B ∈ allKBlocks n k,
      (Q Y B - reducedHessian H Y B.toEmbedding).PosSemidef)
    {θ : ℝ} (hθ : 0 < θ)
    {stepV : Matrix (Fin n) (Fin r) ℝ → Fin k ↪o Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hstepV : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r), rowSepPenalty hRow Y ≠ ⊤ →
      ∀ B ∈ allKBlocks n k,
        stepV Y B ∈ exactBlockMinSet (gradf Y) hRow Y B.toEmbedding (Q Y B) θ)
    {F_low : ℝ}
    (hlow : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r), rowSepPenalty hRow Y ≠ ⊤ →
      F_low ≤ (compositeObj f hRow Y).toReal) :
    (∃ t < T,
      (Fintype.card (Fin T → ↥(allKBlocks n k)) : ℝ)⁻¹ *
          ∑ ω : Fin T → ↥(allKBlocks n k),
            bskStationarityGap k (gradf (obcdPath X₀ stepV ω t)) hRow
              (Q (obcdPath X₀ stepV ω t)) θ (obcdPath X₀ stepV ω t) ≤
        2 * ((compositeObj f hRow X₀).toReal - F_low) / (θ * T) ∧
      ∀ ω : Fin T → ↥(allKBlocks n k),
        obcdPath X₀ stepV ω t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
          ∀ B ∈ allKBlocks n k,
            (exactBlockMinSet (gradf (obcdPath X₀ stepV ω t)) hRow
              (obcdPath X₀ stepV ω t) B.toEmbedding
              (Q (obcdPath X₀ stepV ω t) B) θ).Nonempty) ∧
    (∀ ε > (0 : ℝ),
      2 * ((compositeObj f hRow X₀).toReal - F_low) / (θ * ε) ≤ T →
      ∃ t < T,
        (Fintype.card (Fin T → ↥(allKBlocks n k)) : ℝ)⁻¹ *
            ∑ ω : Fin T → ↥(allKBlocks n k),
              bskStationarityGap k (gradf (obcdPath X₀ stepV ω t)) hRow
                (Q (obcdPath X₀ stepV ω t)) θ (obcdPath X₀ stepV ω t) ≤ ε ∧
          (∀ ω : Fin T → ↥(allKBlocks n k),
            obcdPath X₀ stepV ω t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
              ∀ B ∈ allKBlocks n k,
                (exactBlockMinSet (gradf (obcdPath X₀ stepV ω t)) hRow
                  (obcdPath X₀ stepV ω t) B.toEmbedding
                  (Q (obcdPath X₀ stepV ω t) B) θ).Nonempty) ∧
          ∃ ω : Fin T → ↥(allKBlocks n k),
            IsEpsBSkPoint k ε (gradf (obcdPath X₀ stepV ω t)) hRow
              (Q (obcdPath X₀ stepV ω t)) θ (obcdPath X₀ stepV ω t)) := by
  obtain ⟨⟨t₁, ht₁, hgap₁, hinv₁⟩, hbr₂⟩ :=
    uniform_trajectory_expected_gap_bound hkn hT f hRow hX₀ htop₀ hθ
      (fun Y hY htop B hB ↦ by
        obtain ⟨hVB_st, hVB_min⟩ := mem_exactBlockMinSet_iff.mp (hstepV Y hY htop B hB)
        have hdec := obcdExact_sufficient_decrease hf hbot hY htop B.toEmbedding (hQ Y hY B hB)
          hθ.le hVB_st (hVB_min Matrix.isOrthonormalCols_one)
        exact ⟨hdec.1, hdec.2.1⟩)
      (fun Y ↦ bskStationarityGap k (gradf Y) hRow (Q Y) θ Y)
      (fun Y hY htop ↦
        have hone := bskStationarityGap_le_expected_decrease hf hbot hY htop (hQ Y hY) hθ
          (hstepV Y hY htop)
        hone.1.trans hone.2)
      hlow
  refine ⟨⟨t₁, ht₁, hgap₁, fun ω ↦ ⟨(hinv₁ ω).1, fun B hB ↦
    ⟨stepV _ B, hstepV _ (hinv₁ ω).1 (hinv₁ ω).2 B hB⟩⟩⟩, fun ε hε hT_ge ↦ ?_⟩
  obtain ⟨t₂, ht₂, havg₂, hinv₂, ω₀, hω₀⟩ := hbr₂ ε hε hT_ge
  refine ⟨t₂, ht₂, havg₂, fun ω ↦ ⟨(hinv₂ ω).1, fun B hB ↦
    ⟨stepV _ B, hstepV _ (hinv₂ ω).1 (hinv₂ ω).2 B hB⟩⟩, ω₀, ?_⟩
  exact isEpsBSkPoint_iff.mpr ⟨(hinv₂ ω₀).1, hω₀, fun B hB ↦
    ⟨stepV _ B, hstepV _ (hinv₂ ω₀).1 (hinv₂ ω₀).2 B hB⟩⟩

private lemma abs_add_abs_ge_one_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    1 ≤ |a| + |b| := by
  have ha2 : |a| ^ 2 ≤ |a| := by
    have hle : |a| ≤ 1 := by
      have : |a| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg b]
      exact (sq_le_sq₀ (abs_nonneg a) zero_le_one).mp this
    nlinarith [abs_nonneg a]
  have hb2 : |b| ^ 2 ≤ |b| := by
    have hle : |b| ≤ 1 := by
      have : |b| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg a]
      exact (sq_le_sq₀ (abs_nonneg b) zero_le_one).mp this
    nlinarith [abs_nonneg b]
  rw [sq_abs] at ha2 hb2
  linarith

/-- Concrete joint-hypothesis non-vacuity witness instantiating
`obcdExact_expected_iteration_bound` on `n = 2`, `r = 1`, `k = 2`, `T = 1`,
`X₀ = !![3/5; 4/5]`, `f = 0`, `hRow = l1RowPenalty 1`, `Q = 0`, `θ = 1`, and `F_low = 1`. -/
theorem nonvacuity_obcdExact_expected_iteration_bound :
    let X₀ : Matrix (Fin 2) (Fin 1) ℝ := !![(3 / 5 : ℝ); (4 / 5 : ℝ)]
    let f : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun _ ↦ 0
    let gradf : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
    let hRow : (Fin 1 → ℝ) → EReal := l1RowPenalty 1
    let Q : Matrix (Fin 2) (Fin 1) ℝ → Fin 2 ↪o Fin 2 →
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun _ _ ↦ 0
    ∃ stepV : Matrix (Fin 2) (Fin 1) ℝ → Fin 2 ↪o Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      SmoothBlockMajorization f gradf 0 1 ∧
      (∀ v, hRow v ≠ ⊥) ∧
      X₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      rowSepPenalty hRow X₀ ≠ ⊤ ∧
      (∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1), ∀ B ∈ allKBlocks 2 2,
        (Q Y B - reducedHessian 0 Y B.toEmbedding).PosSemidef) ∧
      (∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1), rowSepPenalty hRow Y ≠ ⊤ →
        ∀ B ∈ allKBlocks 2 2,
          stepV Y B ∈ exactBlockMinSet (gradf Y) hRow Y B.toEmbedding (Q Y B) 1) ∧
      (∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1), rowSepPenalty hRow Y ≠ ⊤ →
        (1 : ℝ) ≤ (compositeObj f hRow Y).toReal) ∧
      (∀ ω : Fin 1 → ↥(allKBlocks 2 2), obcdPath X₀ stepV ω 1 ≠ X₀) ∧
      ((∃ t < 1,
        (Fintype.card (Fin 1 → ↥(allKBlocks 2 2)) : ℝ)⁻¹ *
            ∑ ω : Fin 1 → ↥(allKBlocks 2 2),
              bskStationarityGap 2 (gradf (obcdPath X₀ stepV ω t)) hRow
                (Q (obcdPath X₀ stepV ω t)) 1 (obcdPath X₀ stepV ω t) ≤
          2 * ((compositeObj f hRow X₀).toReal - 1) / (1 * 1) ∧
        ∀ ω : Fin 1 → ↥(allKBlocks 2 2),
          obcdPath X₀ stepV ω t ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
            ∀ B ∈ allKBlocks 2 2,
              (exactBlockMinSet (gradf (obcdPath X₀ stepV ω t)) hRow
                (obcdPath X₀ stepV ω t) B.toEmbedding
                (Q (obcdPath X₀ stepV ω t) B) 1).Nonempty) ∧
      ∀ ε > (0 : ℝ),
        2 * ((compositeObj f hRow X₀).toReal - 1) / (1 * ε) ≤ 1 →
        ∃ t < 1,
          (Fintype.card (Fin 1 → ↥(allKBlocks 2 2)) : ℝ)⁻¹ *
              ∑ ω : Fin 1 → ↥(allKBlocks 2 2),
                bskStationarityGap 2 (gradf (obcdPath X₀ stepV ω t)) hRow
                  (Q (obcdPath X₀ stepV ω t)) 1 (obcdPath X₀ stepV ω t) ≤ ε ∧
            (∀ ω : Fin 1 → ↥(allKBlocks 2 2),
              obcdPath X₀ stepV ω t ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
                ∀ B ∈ allKBlocks 2 2,
                  (exactBlockMinSet (gradf (obcdPath X₀ stepV ω t)) hRow
                    (obcdPath X₀ stepV ω t) B.toEmbedding
                    (Q (obcdPath X₀ stepV ω t) B) 1).Nonempty) ∧
            ∃ ω : Fin 1 → ↥(allKBlocks 2 2),
              IsEpsBSkPoint 2 ε (gradf (obcdPath X₀ stepV ω t)) hRow
                (Q (obcdPath X₀ stepV ω t)) 1 (obcdPath X₀ stepV ω t)) := by
  intro X₀ f gradf hRow Q
  have hf : SmoothBlockMajorization f gradf 0 1 :=
    { contDiff := contDiff_const, continuous_gradf := continuous_const
      hasFDerivAt := fun X ↦ by
        have h0 : Matrix.frobeniusInnerCLM (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by ext Δ; simp
        rw [h0]; exact hasFDerivAt_const (0 : ℝ) X
      symm := Matrix.isSymm_zero, posSemidef := Matrix.PosSemidef.zero, Lf_pos := one_pos
      spectralNorm_le := by simp
      block_majorize := fun _ _ _ _ ↦ by simp [f, gradf, weightedNormSq_def] }
  have hbot : ∀ v, hRow v ≠ ⊥ := l1RowPenalty_ne_bot 1
  have hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [X₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htop₀ : rowSepPenalty hRow X₀ ≠ ⊤ := by
    rw [rowSepPenalty_l1RowPenalty_eq]
    exact EReal.coe_ne_top _
  have hQ : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1), ∀ B ∈ allKBlocks 2 2,
      (Q Y B - reducedHessian 0 Y B.toEmbedding).PosSemidef := fun _ _ _ _ ↦ by
    simp [Q, reducedHessian_def, Matrix.PosSemidef.zero]
  have hreal_exact : ∀ (Y : Matrix (Fin 2) (Fin 1) ℝ) (B : Fin 2 ↪ Fin 2)
      (V : Matrix (Fin 2) (Fin 2) ℝ),
      obcdExactERealObj (gradf Y) hRow Y B 0 1 V =
        ((|(V * ((blockIndMat B)ᵀ * Y)) 0 0| + |(V * ((blockIndMat B)ᵀ * Y)) 1 0| +
          (1 / 2 : ℝ) * ‖V - 1‖ ^ 2 : ℝ) : EReal) := fun Y B V ↦ by
    rw [obcdExactERealObj_def, rowSepPenalty_l1RowPenalty_eq]
    simp only [gradf, Matrix.zero_mul, Matrix.mul_zero, inner_zero_right, add_zero, zero_add,
      one_smul, weightedNormSq_one, one_mul, Fin.sum_univ_two, Fin.sum_univ_one, ← EReal.coe_add]
  have hmin_ne : ∀ (Y : Matrix (Fin 2) (Fin 1) ℝ) (B : Fin 2 ↪o Fin 2),
      (exactBlockMinSet (gradf Y) hRow Y B.toEmbedding (Q Y B) 1).Nonempty := fun Y B ↦ by
    let g : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun V ↦
      |(V * ((blockIndMat B.toEmbedding)ᵀ * Y)) 0 0| +
        |(V * ((blockIndMat B.toEmbedding)ᵀ * Y)) 1 0| + (1 / 2 : ℝ) * ‖V - 1‖ ^ 2
    have hg_cont : Continuous g :=
      (((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const) 0 0).abs).add
        ((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const) 1 0).abs)).add
        (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))
    obtain ⟨V₀, hV₀_st, hV₀_min⟩ :=
      (Matrix.isCompact_stiefelMatrixSet (Fin 2) (Fin 2)).exists_isMinOn
        ⟨1, Matrix.isOrthonormalCols_one⟩ hg_cont.continuousOn
    refine ⟨V₀, mem_exactBlockMinSet_iff.mpr ⟨hV₀_st, fun V hV ↦ ?_⟩⟩
    change obcdExactERealObj (gradf Y) hRow Y B.toEmbedding 0 1 V₀ ≤
      obcdExactERealObj (gradf Y) hRow Y B.toEmbedding 0 1 V
    rw [hreal_exact, hreal_exact, EReal.coe_le_coe_iff]; exact hV₀_min hV
  let stepV : Matrix (Fin 2) (Fin 1) ℝ → Fin 2 ↪o Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun Y B ↦ Classical.choose (hmin_ne Y B)
  have hstepV : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1), rowSepPenalty hRow Y ≠ ⊤ →
      ∀ B ∈ allKBlocks 2 2,
        stepV Y B ∈ exactBlockMinSet (gradf Y) hRow Y B.toEmbedding (Q Y B) 1 :=
    fun Y _ _ B _ ↦ Classical.choose_spec (hmin_ne Y B)
  have hlow : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1), rowSepPenalty hRow Y ≠ ⊤ →
      (1 : ℝ) ≤ (compositeObj f hRow Y).toReal := fun Y hY _ ↦ by
    have hYtY := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hY)
    have hsum1 : (Y 0 0) ^ 2 + (Y 1 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hYtY 0) 0
    have hl1 : 1 ≤ |Y 0 0| + |Y 1 0| := abs_add_abs_ge_one_of_sq_add_sq_eq_one hsum1
    rw [compositeObj_def, rowSepPenalty_l1RowPenalty_eq, ← EReal.coe_add, EReal.toReal_coe]
    simp only [f, one_mul, Fin.sum_univ_two, Fin.sum_univ_one]
    linarith
  have hmove : ∀ ω : Fin 1 → ↥(allKBlocks 2 2), obcdPath X₀ stepV ω 1 ≠ X₀ := fun ω heq ↦ by
    let B : Fin 2 ↪o Fin 2 := (ω 0).1
    have hBid : ∀ i : Fin 2, B i = i := fun i ↦ by
      have h01 : (B 0 : ℕ) < B 1 := B.strictMono (by decide)
      have h0 := (B 0).isLt
      have h1 := (B 1).isLt
      fin_cases i <;> exact Fin.ext (by dsimp; omega)
    have hBind : blockIndMat B.toEmbedding = 1 := by
      ext i j; rw [blockIndMat_apply, RelEmbedding.coe_toEmbedding, hBid j, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    have hpath1 : obcdPath X₀ stepV ω 1 = stepV X₀ B * X₀ := by
      rw [obcdPath_succ_of_lt X₀ stepV ω zero_lt_one, obcdPath_zero, blockUpdate_def,
        show (ω ⟨0, zero_lt_one⟩).1 = B from rfl, hBind, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    have hstep_mul : stepV X₀ B * ((blockIndMat B.toEmbedding)ᵀ * X₀) = X₀ := by
      rw [hBind, Matrix.transpose_one, Matrix.one_mul, ← hpath1, heq]
    let Vtest : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(12 / 13 : ℝ), -(5 / 13 : ℝ); (5 / 13 : ℝ), (12 / 13 : ℝ)]
    have hVtest_st : Vtest ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        { simp [Vtest, Matrix.mul_apply, Fin.sum_univ_two]; norm_num }
    have hmin_le := (mem_exactBlockMinSet_iff.mp
      (hstepV X₀ hX₀ htop₀ B (mem_allKBlocks 2 2 B))).2 hVtest_st
    change obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding (Q X₀ B) 1 (stepV X₀ B) ≤
      obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding (Q X₀ B) 1 Vtest at hmin_le
    have hVt_mul : Vtest * ((blockIndMat B.toEmbedding)ᵀ * X₀) = !![(16 / 65 : ℝ); (63 / 65 : ℝ)] :=
      by
      rw [hBind, Matrix.transpose_one, Matrix.one_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        { simp [Vtest, X₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num }
    have hVt_norm : ‖Vtest - 1‖ ^ 2 = 4 / 13 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [← sq, Fin.sum_univ_two]; simp [Vtest]; norm_num
    rw [show Q X₀ B = 0 from rfl, hreal_exact, hreal_exact, hstep_mul, hVt_mul, hVt_norm,
      EReal.coe_le_coe_iff] at hmin_le
    have hX00 : |X₀ 0 0| = 3 / 5 := by simp [X₀]; norm_num
    have hX10 : |X₀ 1 0| = 4 / 5 := by simp [X₀]; norm_num
    rw [hX00, hX10] at hmin_le
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at hmin_le
    norm_num at hmin_le
    linarith [sq_nonneg ‖stepV X₀ B - 1‖]
  have hbound := obcdExact_expected_iteration_bound (le_refl 2) (le_refl 1) hf hbot hX₀ htop₀ hQ
    one_pos hstepV hlow
  simp only [Nat.cast_one] at hbound
  exact ⟨stepV, hf, hbot, hX₀, htop₀, hQ, hstepV, hlow, hmove, hbound⟩

end GlobalConvergence

/-! ### 2. Active-Block Riemannian Subgradient Bound and Fresh-Block Counterexample (Lemma 4.4) -/

section SubgradientStepBound

/-- Subgradient-to-step proportionality constant $\phi = 4(l_f + l_h + L_f) + 2\theta$ for the
linear active-block Riemannian subgradient bound (cf. Lemma 4.4, `lemma:conv:rate:ratio:2`,
`iclr2026_conference.tex:861–872`, Appendix F.2 `L3369–3467`). -/
def phiConst (lf lh Lf θ : ℝ) : ℝ :=
  4 * (lf + lh + Lf) + 2 * θ

theorem phiConst_def (lf lh Lf θ : ℝ) :
    phiConst lf lh Lf θ = 4 * (lf + lh + Lf) + 2 * θ := by
  unfold phiConst; rfl

/-- Exact subproblem Riemannian subdifferential at $V = I_k$ (`iclr2026_conference.tex:851`):
$$\partial_{\mathcal{M}}\mathcal{K}(I_k; X, \mathcal{B}) =
\{U_{\mathcal{B}}^\top ((\nabla f(X) + H) X^\top - X (\nabla f(X) + H)^\top) U_{\mathcal{B}}
\mid H \in \partial h(X)\}.$$ -/
noncomputable def blockRiemSubdiffAtOne {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    Set (Matrix (Fin k) (Fin k) ℝ) :=
  {W | ∃ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X,
    W = (blockIndMat B)ᵀ * ((gradfX + Hmat) * Xᵀ - X * (gradfX + Hmat)ᵀ) * blockIndMat B}

theorem blockRiemSubdiffAtOne_def {n r k : ℕ} (gradfX : Matrix (Fin n) (Fin r) ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    blockRiemSubdiffAtOne gradfX hRow X B =
      {W | ∃ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X,
        W = (blockIndMat B)ᵀ * ((gradfX + Hmat) * Xᵀ - X * (gradfX + Hmat)ᵀ) * blockIndMat B} :=
  by unfold blockRiemSubdiffAtOne; rfl

@[simp]
theorem mem_blockRiemSubdiffAtOne_iff {n r k : ℕ} {gradfX : Matrix (Fin n) (Fin r) ℝ}
    {hRow : (Fin r → ℝ) → EReal} {X : Matrix (Fin n) (Fin r) ℝ} {B : Fin k ↪ Fin n}
    {W : Matrix (Fin k) (Fin k) ℝ} :
    W ∈ blockRiemSubdiffAtOne gradfX hRow X B ↔
      ∃ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X,
        W = (blockIndMat B)ᵀ * ((gradfX + Hmat) * Xᵀ - X * (gradfX + Hmat)ᵀ) * blockIndMat B :=
  by unfold blockRiemSubdiffAtOne; rfl

/-- At $V = I_k$, `blockRiemSubdiffAtOne` coincides with the image of `obcdExactSubgradSet` under
`Matrix.stiefelCanonicalGrad 1`. -/
theorem blockRiemSubdiffAtOne_eq_image_stiefelCanonicalGrad {n r k : ℕ}
    (gradfX : Matrix (Fin n) (Fin r) ℝ) (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ) :
    blockRiemSubdiffAtOne gradfX hRow X B =
      Matrix.stiefelCanonicalGrad 1 '' obcdExactSubgradSet gradfX hRow X B Q θ 1 := by
  have hzero : vecMat ((Q + θ • 1) *ᵥ ((1 : Matrix (Fin k) (Fin k) ℝ) - 1).vec) = 0 := by
    ext i j; simp [sub_self, Matrix.vec_zero, vecMat_apply]
  have hgrad_eq : ∀ Hmat : Matrix (Fin n) (Fin r) ℝ,
      Matrix.stiefelCanonicalGrad 1 ((blockIndMat B)ᵀ * ((gradfX + Hmat) * Xᵀ) * blockIndMat B) =
        (blockIndMat B)ᵀ * ((gradfX + Hmat) * Xᵀ - X * (gradfX + Hmat)ᵀ) * blockIndMat B := by
    intro Hmat
    rw [Matrix.stiefelCanonicalGrad_def, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  ext W
  rw [mem_blockRiemSubdiffAtOne_iff, Set.mem_image, obcdExactSubgradSet_def]
  constructor
  · rintro ⟨Hmat, hH, rfl⟩
    refine ⟨(blockIndMat B)ᵀ * ((gradfX + Hmat) * Xᵀ) * blockIndMat B,
      ⟨Hmat, by rwa [blockUpdate_one], by rw [hzero, zero_add]⟩, hgrad_eq Hmat⟩
  · rintro ⟨G, ⟨Hmat, hH, hG⟩, rfl⟩
    rw [blockUpdate_one] at hH
    rw [hzero, zero_add] at hG
    exact ⟨Hmat, hH, by rw [hG, hgrad_eq Hmat]⟩

private lemma norm_vecMat_mulVec_le_spectralNorm_mul {k : ℕ}
    (M : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    ‖vecMat (M *ᵥ A.vec)‖ ≤ M.spectralNorm * ‖A‖ := by
  let col : Matrix (Fin k × Fin k) (Fin 1) ℝ := Matrix.of fun p _ ↦ A.vec p
  have hcol : ‖col‖ = ‖A‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [col, Matrix.vec]
  have hmul : ‖vecMat (M *ᵥ A.vec)‖ = ‖M * col‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [col, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul, ← hcol]
  exact Matrix.frobenius_norm_mul_le_spectralNorm_mul M col

private lemma norm_mul_le_of_spectralNorm_le_one_left {m p q : ℕ} {U : Matrix (Fin m) (Fin p) ℝ}
    (hU : U.spectralNorm ≤ 1) (A : Matrix (Fin p) (Fin q) ℝ) : ‖U * A‖ ≤ ‖A‖ :=
  (Matrix.frobenius_norm_mul_le_spectralNorm_mul U A).trans
    (by nlinarith [norm_nonneg A, Matrix.spectralNorm_nonneg U])

private lemma norm_mul_le_of_spectralNorm_le_one_right {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {U : Matrix (Fin p) (Fin q) ℝ} (hU : U.spectralNorm ≤ 1) : ‖A * U‖ ≤ ‖A‖ :=
  (Matrix.frobenius_norm_mul_le_mul_spectralNorm A U).trans
    (by nlinarith [norm_nonneg A, Matrix.spectralNorm_nonneg U])

/-- Under `SmoothBlockMajorization f gradf H Lf` and $X \in \mathrm{St}(n, r)$, the reduced Hessian
satisfies $\|\underline{Q}\|_2 \le L_f$. -/
theorem spectralNorm_reducedHessian_le {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (B : Fin k ↪ Fin n) :
    (reducedHessian H X B).spectralNorm ≤ Lf := by
  set M := ((blockIndMat B)ᵀ * X)ᵀ ⊗ₖ blockIndMat B
  have hM_fac : M = (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * (blockIndMat B ⊗ₖ blockIndMat B) := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  have h1 : (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).spectralNorm ≤ 1 := by
    have htr : (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, Matrix.transpose_one]
    rw [← Matrix.spectralNorm_transpose, htr]
    exact (Matrix.IsOrthonormalCols.kronecker_one hX).spectralNorm_le_one
  have h2 : (blockIndMat B ⊗ₖ blockIndMat B).spectralNorm ≤ 1 :=
    (Matrix.kronecker_isOrthonormalCols (blockIndMat_isOrthonormalCols B)
      (blockIndMat_isOrthonormalCols B)).spectralNorm_le_one
  have hM : M.spectralNorm ≤ 1 := by
    rw [hM_fac]
    exact (Matrix.spectralNorm_mul_le _ _).trans
      (by nlinarith [Matrix.spectralNorm_nonneg (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)),
        Matrix.spectralNorm_nonneg (blockIndMat B ⊗ₖ blockIndMat B)])
  have hMt : Mᵀ.spectralNorm ≤ 1 := by rwa [Matrix.spectralNorm_transpose]
  rw [reducedHessian_def]
  calc (Mᵀ * H * M).spectralNorm
      ≤ (Mᵀ * H).spectralNorm * M.spectralNorm := Matrix.spectralNorm_mul_le _ _
    _ ≤ (Mᵀ.spectralNorm * H.spectralNorm) * M.spectralNorm :=
        mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg M)
    _ ≤ (1 * Lf) * 1 := by
        have hMH : Mᵀ.spectralNorm * H.spectralNorm ≤ 1 * Lf :=
          mul_le_mul hMt hf.spectralNorm_le (Matrix.spectralNorm_nonneg H) zero_le_one
        exact mul_le_mul hMH hM (Matrix.spectralNorm_nonneg M) (by linarith [hf.Lf_pos])
    _ = Lf := by ring

/-- **Active-block Lemma 4.4** (`lemma:conv:rate:ratio:2`, `iclr2026_conference.tex:861–872`,
Appendix F.2 `L3369–3467`): if $\bar{V} \in \mathrm{St}(k, k)$ satisfies the subproblem
first-order optimality condition on working set `B` with $X^+ = \mathrm{blockUpdate}(X, B, \bar{V})$
and $H^+ \in \partial h(X^+)$, then the active-block Riemannian subgradient at $X^+$ is bounded by
$\phi \|\bar{V} - I_k\|_F$. -/
theorem norm_blockRiemSubdiffAtOne_le_phiConst {n r k : ℕ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {hRow : (Fin r → ℝ) → EReal}
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (B : Fin k ↪ Fin n) {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    {lf lh Lf θ : ℝ} (hθ : 0 ≤ θ) (hQ_norm : Q.spectralNorm ≤ Lf)
    {Vbar : Matrix (Fin k) (Fin k) ℝ} (hVbar : Vbar ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k))
    {Hnext : Matrix (Fin n) (Fin r) ℝ}
    (hHnext : Hnext ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow)
      (blockUpdate X B Vbar))
    (hlf : (gradf (blockUpdate X B Vbar)).spectralNorm ≤ lf)
    (hlh : Hnext.spectralNorm ≤ lh)
    (hLip : ‖gradf X - gradf (blockUpdate X B Vbar)‖ ≤ Lf * ‖X - blockUpdate X B Vbar‖)
    (hkkt :
      let Gtilde := vecMat ((Q + θ • 1) *ᵥ (Vbar - 1).vec) +
        (blockIndMat B)ᵀ * ((gradf X + Hnext) * Xᵀ) * blockIndMat B
      Gtilde - Vbar * Gtildeᵀ * Vbar = 0) :
    let Xnext := blockUpdate X B Vbar
    let W₀ := (blockIndMat B)ᵀ *
      ((gradf Xnext + Hnext) * Xnextᵀ - Xnext * (gradf Xnext + Hnext)ᵀ) * blockIndMat B
    W₀ ∈ blockRiemSubdiffAtOne (gradf Xnext) hRow Xnext B ∧
      ‖W₀‖ ≤ phiConst lf lh Lf θ * ‖Vbar - 1‖ := by
  set Xnext := blockUpdate X B Vbar
  set A := gradf Xnext + Hnext
  set UB := blockIndMat B
  set Ω₀ := UBᵀ * (A * Xnextᵀ) * UB
  set Ω₁ := UBᵀ * (A * Xᵀ) * UB
  set Ω₂ := UBᵀ * ((gradf X - gradf Xnext) * Xᵀ) * UB
  set Υ₁ := vecMat ((Q + θ • 1) *ᵥ (Vbar - 1).vec)
  have hUB : UB.spectralNorm ≤ 1 := spectralNorm_blockIndMat_le_one B
  have hUBt : UBᵀ.spectralNorm ≤ 1 := by rwa [Matrix.spectralNorm_transpose]
  have hXt : Xᵀ.spectralNorm ≤ 1 := by
    rw [Matrix.spectralNorm_transpose]; exact hX.spectralNorm_le_one
  have hVb : Vbar.spectralNorm ≤ 1 := hVbar.spectralNorm_le_one
  have hstep_norm : ‖Xnext - X‖ ≤ ‖Vbar - 1‖ := by
    have hsq := half_norm_blockUpdate_sub_sq_le hX B Vbar
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hA_norm : A.spectralNorm ≤ lf + lh :=
    (Matrix.spectralNorm_add_le _ _).trans (add_le_add hlf hlh)
  have hLf_nn : 0 ≤ Lf := (Matrix.spectralNorm_nonneg Q).trans hQ_norm
  have hlf_nn : 0 ≤ lf := (Matrix.spectralNorm_nonneg _).trans hlf
  have hlh_nn : 0 ≤ lh := (Matrix.spectralNorm_nonneg _).trans hlh
  have hW₀_eq : UBᵀ * (A * Xnextᵀ - Xnext * Aᵀ) * UB = Ω₀ - Ω₀ᵀ := by
    dsimp only [Ω₀]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hGtilde_eq : Υ₁ + UBᵀ * ((gradf X + Hnext) * Xᵀ) * UB = Υ₁ + Ω₁ + Ω₂ := by
    dsimp only [A, Ω₁, Ω₂]
    have hsplit : gradf X + Hnext = (gradf Xnext + Hnext) + (gradf X - gradf Xnext) := by abel
    rw [hsplit, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, add_assoc]
  have hΩ₁_eq : Ω₁ = Vbar * (Υ₁ + Ω₁ + Ω₂)ᵀ * Vbar - Υ₁ - Ω₂ := by
    dsimp only at hkkt
    rw [hGtilde_eq] at hkkt
    have h1 := sub_eq_zero.mp hkkt
    calc Ω₁ = (Υ₁ + Ω₁ + Ω₂) - Υ₁ - Ω₂ := by abel
      _ = Vbar * (Υ₁ + Ω₁ + Ω₂)ᵀ * Vbar - Υ₁ - Ω₂ :=
        congrArg (fun M ↦ M - Υ₁ - Ω₂) h1
  have hΩ₁_sub : Ω₁ - Ω₁ᵀ = Vbar * (Υ₁ + Ω₁ + Ω₂)ᵀ * Vbar - Υ₁ - Ω₂ - Ω₁ᵀ :=
    congrArg (fun M ↦ M - Ω₁ᵀ) hΩ₁_eq
  have hdecomp : Ω₀ - Ω₀ᵀ = ((Ω₀ - Ω₁) - (Ω₀ - Ω₁)ᵀ) + (Vbar * Υ₁ᵀ * Vbar - Υ₁) +
      (Vbar * Ω₁ᵀ * Vbar - Ω₁ᵀ) + (Vbar * Ω₂ᵀ * Vbar - Ω₂) := by
    calc Ω₀ - Ω₀ᵀ = (Ω₀ - Ω₁) - (Ω₀ᵀ - Ω₁ᵀ) + (Ω₁ - Ω₁ᵀ) := by abel
      _ = ((Ω₀ - Ω₁) - (Ω₀ - Ω₁)ᵀ) + (Vbar * (Υ₁ + Ω₁ + Ω₂)ᵀ * Vbar - Υ₁ - Ω₂ - Ω₁ᵀ) := by
          rw [Matrix.transpose_sub, hΩ₁_sub]
      _ = ((Ω₀ - Ω₁) - (Ω₀ - Ω₁)ᵀ) + (Vbar * Υ₁ᵀ * Vbar - Υ₁) +
          (Vbar * Ω₁ᵀ * Vbar - Ω₁ᵀ) + (Vbar * Ω₂ᵀ * Vbar - Ω₂) := by
          simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
  have hb1 : ‖(Ω₀ - Ω₁) - (Ω₀ - Ω₁)ᵀ‖ ≤ 2 * (lf + lh) * ‖Vbar - 1‖ := by
    have hdiff : Ω₀ - Ω₁ = UBᵀ * (A * (Xnext - X)ᵀ) * UB := by
      dsimp only [Ω₀, Ω₁]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.mul_sub, ← Matrix.transpose_sub]
    have hn : ‖Ω₀ - Ω₁‖ ≤ (lf + lh) * ‖Vbar - 1‖ := by
      rw [hdiff]
      calc ‖UBᵀ * (A * (Xnext - X)ᵀ) * UB‖
          ≤ ‖UBᵀ * (A * (Xnext - X)ᵀ)‖ := norm_mul_le_of_spectralNorm_le_one_right _ hUB
        _ ≤ ‖A * (Xnext - X)ᵀ‖ := norm_mul_le_of_spectralNorm_le_one_left hUBt _
        _ ≤ A.spectralNorm * ‖(Xnext - X)ᵀ‖ := Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
        _ = A.spectralNorm * ‖Xnext - X‖ := by rw [Matrix.frobenius_norm_transpose]
        _ ≤ (lf + lh) * ‖Vbar - 1‖ :=
            mul_le_mul hA_norm hstep_norm (norm_nonneg _) (by linarith)
    calc ‖(Ω₀ - Ω₁) - (Ω₀ - Ω₁)ᵀ‖
        ≤ ‖Ω₀ - Ω₁‖ + ‖(Ω₀ - Ω₁)ᵀ‖ := norm_sub_le _ _
      _ = 2 * ‖Ω₀ - Ω₁‖ := by rw [Matrix.frobenius_norm_transpose]; ring
      _ ≤ 2 * (lf + lh) * ‖Vbar - 1‖ := by linarith
  have hb2 : ‖Vbar * Υ₁ᵀ * Vbar - Υ₁‖ ≤ 2 * (Lf + θ) * ‖Vbar - 1‖ := by
    have hQθ : (Q + θ • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)).spectralNorm ≤ Lf + θ := by
      calc (Q + θ • 1).spectralNorm
          ≤ Q.spectralNorm + (θ • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)).spectralNorm :=
            Matrix.spectralNorm_add_le _ _
        _ = Q.spectralNorm + |θ| *
            (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ).spectralNorm := by
            rw [Matrix.spectralNorm_smul]
        _ ≤ Lf + θ * 1 := add_le_add hQ_norm (by
            rw [abs_of_nonneg hθ]
            exact mul_le_mul_of_nonneg_left
              (Matrix.isOrthonormalCols_one.spectralNorm_le_one) hθ)
        _ = Lf + θ := by ring
    have hΥ : ‖Υ₁‖ ≤ (Lf + θ) * ‖Vbar - 1‖ :=
      (norm_vecMat_mulVec_le_spectralNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right hQθ (norm_nonneg _))
    have hVΥ : ‖Vbar * Υ₁ᵀ * Vbar‖ ≤ ‖Υ₁‖ := by
      calc ‖Vbar * Υ₁ᵀ * Vbar‖ ≤ ‖Vbar * Υ₁ᵀ‖ := norm_mul_le_of_spectralNorm_le_one_right _ hVb
        _ ≤ ‖Υ₁ᵀ‖ := norm_mul_le_of_spectralNorm_le_one_left hVb _
        _ = ‖Υ₁‖ := Matrix.frobenius_norm_transpose _
    linarith [norm_sub_le (Vbar * Υ₁ᵀ * Vbar) Υ₁]
  have hb3 : ‖Vbar * Ω₁ᵀ * Vbar - Ω₁ᵀ‖ ≤ 2 * (lf + lh) * ‖Vbar - 1‖ := by
    have hid : Vbar * Ω₁ᵀ * Vbar - Ω₁ᵀ = Vbar * Ω₁ᵀ * (Vbar - 1) + (Vbar - 1) * Ω₁ᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    have hΩ₁_sp : Ω₁ᵀ.spectralNorm ≤ lf + lh := by
      rw [Matrix.spectralNorm_transpose]
      dsimp only [Ω₁]
      calc (UBᵀ * (A * Xᵀ) * UB).spectralNorm
          ≤ (UBᵀ * (A * Xᵀ)).spectralNorm * UB.spectralNorm := Matrix.spectralNorm_mul_le _ _
        _ ≤ UBᵀ.spectralNorm * (A * Xᵀ).spectralNorm * 1 := by
            have h1 := Matrix.spectralNorm_mul_le UBᵀ (A * Xᵀ)
            exact mul_le_mul h1 hUB (Matrix.spectralNorm_nonneg _)
              (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
        _ ≤ 1 * (A.spectralNorm * Xᵀ.spectralNorm) * 1 := by
            have h2 := Matrix.spectralNorm_mul_le A Xᵀ
            nlinarith [Matrix.spectralNorm_nonneg (A * Xᵀ), Matrix.spectralNorm_nonneg A,
              Matrix.spectralNorm_nonneg Xᵀ]
        _ ≤ lf + lh := by nlinarith [Matrix.spectralNorm_nonneg A, Matrix.spectralNorm_nonneg Xᵀ]
    have ht1 : ‖Vbar * Ω₁ᵀ * (Vbar - 1)‖ ≤ (lf + lh) * ‖Vbar - 1‖ := by
      rw [Matrix.mul_assoc]
      calc ‖Vbar * (Ω₁ᵀ * (Vbar - 1))‖
          ≤ ‖Ω₁ᵀ * (Vbar - 1)‖ := norm_mul_le_of_spectralNorm_le_one_left hVb _
        _ ≤ Ω₁ᵀ.spectralNorm * ‖Vbar - 1‖ := Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
        _ ≤ (lf + lh) * ‖Vbar - 1‖ := mul_le_mul_of_nonneg_right hΩ₁_sp (norm_nonneg _)
    have ht2 : ‖(Vbar - 1) * Ω₁ᵀ‖ ≤ (lf + lh) * ‖Vbar - 1‖ := by
      calc ‖(Vbar - 1) * Ω₁ᵀ‖
          ≤ ‖Vbar - 1‖ * Ω₁ᵀ.spectralNorm := Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
        _ ≤ (lf + lh) * ‖Vbar - 1‖ := by nlinarith [norm_nonneg (Vbar - 1)]
    rw [hid]; linarith [norm_add_le (Vbar * Ω₁ᵀ * (Vbar - 1)) ((Vbar - 1) * Ω₁ᵀ)]
  have hb4 : ‖Vbar * Ω₂ᵀ * Vbar - Ω₂‖ ≤ 2 * Lf * ‖Vbar - 1‖ := by
    have hΩ₂ : ‖Ω₂‖ ≤ Lf * ‖Vbar - 1‖ := by
      dsimp only [Ω₂]
      calc ‖UBᵀ * ((gradf X - gradf Xnext) * Xᵀ) * UB‖
          ≤ ‖UBᵀ * ((gradf X - gradf Xnext) * Xᵀ)‖ := norm_mul_le_of_spectralNorm_le_one_right _ hUB
        _ ≤ ‖(gradf X - gradf Xnext) * Xᵀ‖ := norm_mul_le_of_spectralNorm_le_one_left hUBt _
        _ ≤ ‖gradf X - gradf Xnext‖ := norm_mul_le_of_spectralNorm_le_one_right _ hXt
        _ ≤ Lf * ‖X - Xnext‖ := hLip
        _ = Lf * ‖Xnext - X‖ := by rw [norm_sub_rev]
        _ ≤ Lf * ‖Vbar - 1‖ := mul_le_mul_of_nonneg_left hstep_norm hLf_nn
    have hVΩ₂ : ‖Vbar * Ω₂ᵀ * Vbar‖ ≤ ‖Ω₂‖ := by
      calc ‖Vbar * Ω₂ᵀ * Vbar‖ ≤ ‖Vbar * Ω₂ᵀ‖ := norm_mul_le_of_spectralNorm_le_one_right _ hVb
        _ ≤ ‖Ω₂ᵀ‖ := norm_mul_le_of_spectralNorm_le_one_left hVb _
        _ = ‖Ω₂‖ := Matrix.frobenius_norm_transpose _
    linarith [norm_sub_le (Vbar * Ω₂ᵀ * Vbar) Ω₂]
  refine ⟨⟨Hnext, hHnext, rfl⟩, ?_⟩
  change ‖UBᵀ * (A * Xnextᵀ - Xnext * Aᵀ) * UB‖ ≤ phiConst lf lh Lf θ * ‖Vbar - 1‖
  rw [hW₀_eq, hdecomp, phiConst_def]
  have htri1 := norm_add_le (((Ω₀ - Ω₁) - (Ω₀ - Ω₁)ᵀ) + (Vbar * Υ₁ᵀ * Vbar - Υ₁) +
    (Vbar * Ω₁ᵀ * Vbar - Ω₁ᵀ)) (Vbar * Ω₂ᵀ * Vbar - Ω₂)
  have htri2 := norm_add_le (((Ω₀ - Ω₁) - (Ω₀ - Ω₁)ᵀ) + (Vbar * Υ₁ᵀ * Vbar - Υ₁))
    (Vbar * Ω₁ᵀ * Vbar - Ω₁ᵀ)
  have htri3 := norm_add_le ((Ω₀ - Ω₁) - (Ω₀ - Ω₁)ᵀ) (Vbar * Υ₁ᵀ * Vbar - Υ₁)
  linarith

/-- Distance-to-zero corollary of `norm_blockRiemSubdiffAtOne_le_phiConst` on the active working set
`B`. -/
theorem infDist_zero_blockRiemSubdiffAtOne_le_phiConst {n r k : ℕ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {hRow : (Fin r → ℝ) → EReal}
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (B : Fin k ↪ Fin n) {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    {lf lh Lf θ : ℝ} (hθ : 0 ≤ θ) (hQ_norm : Q.spectralNorm ≤ Lf)
    {Vbar : Matrix (Fin k) (Fin k) ℝ} (hVbar : Vbar ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k))
    {Hnext : Matrix (Fin n) (Fin r) ℝ}
    (hHnext : Hnext ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow)
      (blockUpdate X B Vbar))
    (hlf : (gradf (blockUpdate X B Vbar)).spectralNorm ≤ lf)
    (hlh : Hnext.spectralNorm ≤ lh)
    (hLip : ‖gradf X - gradf (blockUpdate X B Vbar)‖ ≤ Lf * ‖X - blockUpdate X B Vbar‖)
    (hkkt :
      let Gtilde := vecMat ((Q + θ • 1) *ᵥ (Vbar - 1).vec) +
        (blockIndMat B)ᵀ * ((gradf X + Hnext) * Xᵀ) * blockIndMat B
      Gtilde - Vbar * Gtildeᵀ * Vbar = 0) :
    Metric.infDist (0 : Matrix (Fin k) (Fin k) ℝ)
      (blockRiemSubdiffAtOne (gradf (blockUpdate X B Vbar)) hRow (blockUpdate X B Vbar) B) ≤
      phiConst lf lh Lf θ * ‖Vbar - 1‖ := by
  obtain ⟨hmem, hnorm⟩ := norm_blockRiemSubdiffAtOne_le_phiConst hX B hθ hQ_norm hVbar hHnext
    hlf hlh hLip hkkt
  exact (Metric.infDist_le_dist_of_mem hmem).trans (by rwa [dist_zero_left])

private def block32 (a b : Fin 3) (h : a < b) : Fin 2 ↪o Fin 3 :=
  ⟨⟨![a, b], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (h.ne hij).elim | exact (h.ne' hij).elim⟩,
    by
      intro i j; fin_cases i <;> fin_cases j
      · simp
      · exact iff_of_true h.le (by decide)
      · exact iff_of_false h.not_ge (by decide)
      · simp⟩

@[simp] private lemma block32_apply {a b : Fin 3} (h : a < b) (i : Fin 2) :
    block32 a b h i = ![a, b] i := rfl

private lemma blockIndMat_submatrix_apply {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin k ↪ Fin n) (a b : Fin k) :
    ((blockIndMat B)ᵀ * M * blockIndMat B) a b = M (B a) (B b) := by
  rw [Matrix.mul_assoc, blockIndMat_transpose_mul_apply,
    ← Matrix.transpose_apply (M * blockIndMat B), Matrix.transpose_mul,
    blockIndMat_transpose_mul_apply, Matrix.transpose_apply]

private lemma sum_allKBlocks_three_two (g : (Fin 2 ↪o Fin 3) → ℝ) :
    ∑ B ∈ allKBlocks 3 2, g B = g (block32 0 1 (by decide)) +
      g (block32 0 2 (by decide)) + g (block32 1 2 (by decide)) := by
  classical
  let b01 := block32 0 1 (by decide); let b02 := block32 0 2 (by decide)
  let b12 := block32 1 2 (by decide)
  have h012 : b01 ≠ b02 := fun h ↦ by simpa [b01, b02] using congrArg (· 1) h
  have h0112 : b01 ≠ b12 := fun h ↦ by simpa [b01, b12] using congrArg (· 0) h
  have h0212 : b02 ≠ b12 := fun h ↦ by simpa [b02, b12] using congrArg (· 0) h
  have hcard : ({b01, b02, b12} : Finset (Fin 2 ↪o Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h012, h0112]),
      Finset.card_insert_of_notMem (by simp [h0212]), Finset.card_singleton]
  have hall : allKBlocks 3 2 = {b01, b02, b12} :=
    (Finset.eq_of_subset_of_card_le (fun b _ ↦ mem_allKBlocks 3 2 b)
      (by rw [card_allKBlocks, hcard]; decide)).symm
  rw [hall, Finset.sum_insert (by simp [h012, h0112]), Finset.sum_insert (by simp [h0212]),
    Finset.sum_singleton, add_assoc]

/-- **Counterexample to the fresh-block swap in Lemma 4.4(a)** (`lemma:conv:rate:ratio:2`,
`iclr2026_conference.tex:866, 3399, 3410`): on $\mathrm{St}(3, 1)$ with $k = 2$, rational
Pythagorean vector $X_0 = [9999/10001,\, 200/10001,\, 0]^\top \in \mathrm{St}(3, 1)$, $f = 0$
($l_f = 1, L_f = 1, Q = 0$), $\ell_1$ row penalty $h' = \mathrm{l1RowPenalty}\,1$ ($l_h = 3$), and
$\theta = 1$, every global subproblem minimizer selection `Vbar` has nonempty minimizer sets on all
blocks yet violates the squared fresh-working-set expectation bound:
$$72(l_h^2 + (l_f + L_f)^2 + \theta^2) \cdot \mathbb{E}_{\mathcal{B}^t}[\|\bar{V}^t - I_2\|_F^2] <
\mathbb{E}_{\mathcal{B}^t, \mathcal{B}^{t+1}}
[\mathrm{dist}(0, \partial_{\mathcal{M}}\mathcal{K}(I_2; X^{t+1}, \mathcal{B}^{t+1}))^2].$$ -/
theorem counterexample_lemma_4_4_fresh_block :
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := !![(9999 / 10001 : ℝ); (200 / 10001 : ℝ); 0]
    let f : Matrix (Fin 3) (Fin 1) ℝ → ℝ := fun _ ↦ 0
    let gradf : Matrix (Fin 3) (Fin 1) ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun _ ↦ 0
    let hRow : (Fin 1 → ℝ) → EReal := l1RowPenalty 1
    SmoothBlockMajorization f gradf 0 1 ∧
    X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) ∧
    (∀ Y : Matrix (Fin 3) (Fin 1) ℝ, (gradf Y).spectralNorm ≤ 1) ∧
    (∀ Y : Matrix (Fin 3) (Fin 1) ℝ,
      ∀ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) Y,
        Hmat.spectralNorm ≤ 3) ∧
    (∀ B ∈ allKBlocks 3 2, (exactBlockMinSet (gradf X₀) hRow X₀ B.toEmbedding 0 1).Nonempty) ∧
    ∀ Vbar : Fin 2 ↪o Fin 3 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ B ∈ allKBlocks 3 2, Vbar B ∈ exactBlockMinSet (gradf X₀) hRow X₀ B.toEmbedding 0 1) →
      (72 * ((3 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2)) *
          (((allKBlocks 3 2).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks 3 2, ‖Vbar B - 1‖ ^ 2) <
        ((allKBlocks 3 2).card : ℝ)⁻¹ * ((allKBlocks 3 2).card : ℝ)⁻¹ *
          ∑ B_prev ∈ allKBlocks 3 2, ∑ B_next ∈ allKBlocks 3 2,
            Metric.infDist (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (blockRiemSubdiffAtOne (gradf (blockUpdate X₀ B_prev.toEmbedding (Vbar B_prev)))
                hRow (blockUpdate X₀ B_prev.toEmbedding (Vbar B_prev)) B_next.toEmbedding) ^ 2 := by
  intro X₀ f gradf hRow
  have hf : SmoothBlockMajorization f gradf 0 1 :=
    { contDiff := contDiff_const, continuous_gradf := continuous_const
      hasFDerivAt := fun X ↦ by
        have h0 : Matrix.frobeniusInnerCLM (0 : Matrix (Fin 3) (Fin 1) ℝ) = 0 := by ext Δ; simp
        rw [h0]; exact hasFDerivAt_const (0 : ℝ) X
      symm := Matrix.isSymm_zero, posSemidef := Matrix.PosSemidef.zero, Lf_pos := one_pos
      spectralNorm_le := by simp
      block_majorize := fun _ _ _ _ ↦ by simp [f, gradf, weightedNormSq_def] }
  have hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [X₀, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hlf : ∀ Y : Matrix (Fin 3) (Fin 1) ℝ, (gradf Y).spectralNorm ≤ 1 := fun _ ↦ by simp [gradf]
  have hlh : ∀ Y : Matrix (Fin 3) (Fin 1) ℝ,
      ∀ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) Y,
        Hmat.spectralNorm ≤ 3 := fun Y Hmat hH ↦ by
    rw [innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 1)
      (l1RowPenalty_ne_bot 1) (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet zero_le_one) Y,
      mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)] at hH
    have hentry : ∀ i : Fin 3, (Hmat i 0) ^ 2 ≤ 3 := fun i ↦ by
      obtain ⟨δ, _, hδ⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
        (mem_rowInnerFrechetSubdiff_iff.mp (hH i))).2.2 (1 / 4) (by positivity)
      have hbd : ∀ s : ℝ, |s| = δ / 2 → Hmat i 0 * s ≤ (5 / 4 : ℝ) * (δ / 2) := fun s hs ↦ by
        let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Y i) + PiLp.single 2 0 s
        have hyn : ‖y - WithLp.toLp 2 (Y i)‖ = δ / 2 := by simp [y, PiLp.norm_single, hs]
        have hstep := hδ y (by linarith); rw [hyn] at hstep
        simp only [l1RowPenalty_def, Fin.sum_univ_one, one_mul, EReal.toReal_coe,
          EReal.coe_le_coe_iff, y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply,
          ↓reduceIte, PiLp.add_apply, RCLike.inner_apply, conj_trivial] at hstep
        have := abs_add_le (Y i 0) s; rw [hs] at this; nlinarith
      have h1 := hbd (δ / 2) (abs_of_pos (by positivity))
      have h2 := hbd (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
      nlinarith [show Hmat i 0 ≤ 5 / 4 by nlinarith, show -(5 / 4 : ℝ) ≤ Hmat i 0 by nlinarith]
    refine (Matrix.spectralNorm_le_frobenius_norm Hmat).trans
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq, Fin.sum_univ_three, Fin.sum_univ_one]; linarith [hentry 0, hentry 1, hentry 2]
  have hreal_exact : ∀ (B : Fin 2 ↪ Fin 3) (V : Matrix (Fin 2) (Fin 2) ℝ),
      obcdExactERealObj (gradf X₀) hRow X₀ B 0 1 V =
        ((|(V * ((blockIndMat B)ᵀ * X₀)) 0 0| + |(V * ((blockIndMat B)ᵀ * X₀)) 1 0| +
          (1 / 2 : ℝ) * ‖V - 1‖ ^ 2 : ℝ) : EReal) := fun B V ↦ by
    rw [obcdExactERealObj_def, rowSepPenalty_l1RowPenalty_eq]
    simp only [gradf, Matrix.zero_mul, Matrix.mul_zero, inner_zero_right, add_zero, zero_add,
      one_smul, weightedNormSq_one, one_mul, Fin.sum_univ_two, Fin.sum_univ_one, ← EReal.coe_add]
  have hmin_ne : ∀ B ∈ allKBlocks 3 2,
      (exactBlockMinSet (gradf X₀) hRow X₀ B.toEmbedding 0 1).Nonempty := fun B _ ↦ by
    let g : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun V ↦
      |(V * ((blockIndMat B.toEmbedding)ᵀ * X₀)) 0 0| +
        |(V * ((blockIndMat B.toEmbedding)ᵀ * X₀)) 1 0| + (1 / 2 : ℝ) * ‖V - 1‖ ^ 2
    have hg_cont : Continuous g :=
      (((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const) 0 0).abs).add
        ((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const) 1 0).abs)).add
        (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))
    obtain ⟨V₀, hV₀_st, hV₀_min⟩ :=
      (Matrix.isCompact_stiefelMatrixSet (Fin 2) (Fin 2)).exists_isMinOn
        ⟨1, Matrix.isOrthonormalCols_one⟩ hg_cont.continuousOn
    refine ⟨V₀, mem_exactBlockMinSet_iff.mpr ⟨hV₀_st, fun V hV ↦ ?_⟩⟩
    change obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 V₀ ≤
      obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 V
    rw [hreal_exact, hreal_exact, EReal.coe_le_coe_iff]; exact hV₀_min hV
  refine ⟨hf, hX₀, hlf, hlh, hmin_ne, fun Vbar hVbar ↦ ?_⟩
  let b01 := block32 0 1 (by decide); let b02 := block32 0 2 (by decide)
  let b12 := block32 1 2 (by decide)
  have hB_idle : ∀ (B : Fin 2 ↪o Fin 3) (c : ℝ), 0 ≤ c →
      (blockIndMat B.toEmbedding)ᵀ * X₀ = !![c; 0] → Vbar B = 1 := fun B c hc hBX ↦ by
    obtain ⟨hV_st, hV_min⟩ := mem_exactBlockMinSet_iff.mp (hVbar B (mem_allKBlocks 3 2 B))
    have hopt := hV_min Matrix.isOrthonormalCols_one
    change obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 (Vbar B) ≤
      obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 1 at hopt
    rw [hreal_exact, hreal_exact, hBX, Matrix.one_mul, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, EReal.coe_le_coe_iff] at hopt
    have hcol : (Vbar B 0 0) ^ 2 + (Vbar B 1 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using
        congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hV_st) 0) 0
    have hl1 : c ≤ |(Vbar B * !![c; 0]) 0 0| + |(Vbar B * !![c; 0]) 1 0| := by
      have he0 : (Vbar B * !![c; 0]) 0 0 = Vbar B 0 0 * c := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have he1 : (Vbar B * !![c; 0]) 1 0 = Vbar B 1 0 * c := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [he0, he1, abs_mul, abs_mul, abs_of_nonneg hc, ← add_mul]
      nlinarith [abs_add_abs_ge_one_of_sq_add_sq_eq_one hcol]
    rw [show !![c; (0 : ℝ)] 0 0 = c from rfl, show !![c; (0 : ℝ)] 1 0 = 0 from rfl,
      abs_of_nonneg hc, abs_zero, add_zero] at hopt
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖Vbar B - 1‖, norm_nonneg (Vbar B - 1)]))
  have hV₀₂ : Vbar b02 = 1 := hB_idle b02 (9999 / 10001) (by positivity) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b02, X₀])
  have hV₁₂ : Vbar b12 = 1 := hB_idle b12 (200 / 10001) (by positivity) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b12, X₀])
  have hBX₀₁ : (blockIndMat b01.toEmbedding)ᵀ * X₀ = !![(9999 / 10001 : ℝ); (200 / 10001 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b01, X₀]
  have hV₀₁_sq_le : ‖Vbar b01 - 1‖ ^ 2 ≤ 9 / 10000 := by
    obtain ⟨hV_st, hV_min⟩ := mem_exactBlockMinSet_iff.mp (hVbar b01 (mem_allKBlocks 3 2 b01))
    let Vstar : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(9999 / 10001 : ℝ), (200 / 10001 : ℝ); -(200 / 10001 : ℝ), (9999 / 10001 : ℝ)]
    have hVstar_st : Vstar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        { simp [Vstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num }
    have hopt := hV_min hVstar_st
    change obcdExactERealObj (gradf X₀) hRow X₀ b01.toEmbedding 0 1 (Vbar b01) ≤
      obcdExactERealObj (gradf X₀) hRow X₀ b01.toEmbedding 0 1 Vstar at hopt
    rw [hreal_exact, hreal_exact, EReal.coe_le_coe_iff] at hopt
    set u := Vbar b01 * ((blockIndMat b01.toEmbedding)ᵀ * X₀)
    have hu_unit : (u 0 0) ^ 2 + (u 1 0) ^ 2 = 1 := by
      have hVtV := Matrix.isOrthonormalCols_iff.mp hV_st
      have hut : uᵀ * u = ((blockIndMat b01.toEmbedding)ᵀ * X₀)ᵀ *
          ((blockIndMat b01.toEmbedding)ᵀ * X₀) := by
        dsimp only [u]; rw [Matrix.transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Vbar b01)ᵀ, hVtV, Matrix.one_mul]
      have h0 := congr_fun (congr_fun hut 0) 0
      rw [show (((blockIndMat b01.toEmbedding)ᵀ * X₀)ᵀ *
        ((blockIndMat b01.toEmbedding)ᵀ * X₀)) 0 0 = 1 by
        rw [hBX₀₁]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num] at h0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h0
    have hl1_u : 1 ≤ |u 0 0| + |u 1 0| := abs_add_abs_ge_one_of_sq_add_sq_eq_one hu_unit
    have hsp0 : (Vstar * ((blockIndMat b01.toEmbedding)ᵀ * X₀)) 0 0 = 1 := by
      rw [hBX₀₁]; simp [Vstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hsp1 : (Vstar * ((blockIndMat b01.toEmbedding)ᵀ * X₀)) 1 0 = 0 := by
      rw [hBX₀₁]; simp [Vstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hsn : ‖Vstar - 1‖ ^ 2 = 8 / 10001 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [← sq, Fin.sum_univ_two]; simp [Vstar]; norm_num
    rw [hsp0, hsp1, abs_one, abs_zero, add_zero, hsn] at hopt
    linarith
  have hinf_B₀₁ : (6 / 5 : ℝ) ≤ Metric.infDist (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (blockRiemSubdiffAtOne (gradf X₀) hRow X₀ b01.toEmbedding) := by
    have hH1_mem : !![(1 : ℝ); 1; 1] ∈
        VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X₀ := by
      apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
      rw [mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)]
      refine fun i ↦ mem_rowInnerFrechetSubdiff_iff.mpr
        (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mpr
          ⟨l1RowPenalty_ne_bot 1 _, l1RowPenalty_ne_top 1 _, fun ε hε ↦ ⟨1, one_pos, fun y _ ↦ ?_⟩⟩)
      have hxi_nn : 0 ≤ X₀ i 0 := by fin_cases i <;> simp [X₀] <;> norm_num
      have hgi : (!![(1 : ℝ); 1; 1] : Matrix (Fin 3) (Fin 1) ℝ) i 0 = 1 := by fin_cases i <;> rfl
      simp only [l1RowPenalty_def, Fin.sum_univ_one, one_mul, EReal.toReal_coe,
        EReal.coe_le_coe_iff, PiLp.inner_apply, PiLp.sub_apply, hgi, abs_of_nonneg hxi_nn,
        RCLike.inner_apply, conj_trivial]
      nlinarith [le_abs_self (y.ofLp 0), norm_nonneg (y - WithLp.toLp 2 (X₀ i))]
    have hne : (blockRiemSubdiffAtOne (gradf X₀) hRow X₀ b01.toEmbedding).Nonempty :=
      ⟨_, mem_blockRiemSubdiffAtOne_iff.mpr ⟨!![(1 : ℝ); 1; 1], hH1_mem, rfl⟩⟩
    rw [Metric.le_infDist hne]; rintro W ⟨Hmat, hH, rfl⟩
    rw [innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 1)
      (l1RowPenalty_ne_bot 1) (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet zero_le_one) X₀,
      mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)] at hH
    have hrow_close : ∀ i : Fin 3, 0 < X₀ i 0 →
        19 / 20 ≤ Hmat i 0 ∧ Hmat i 0 ≤ 21 / 20 := fun i hxi ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
        (mem_rowInnerFrechetSubdiff_iff.mp (hH i))).2.2 (1 / 20) (by positivity)
      set r := min (δ / 2) (X₀ i 0 / 2)
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (by linarith)
      have htest : ∀ s : ℝ, |s| = r → X₀ i 0 + Hmat i 0 * s - (1 / 20 : ℝ) * r ≤ X₀ i 0 + s := by
        intro s hs
        let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (X₀ i) + PiLp.single 2 0 s
        have hyn : ‖y - WithLp.toLp 2 (X₀ i)‖ = r := by
          dsimp [y]; rw [add_sub_cancel_left, PiLp.norm_single]; simpa [Real.norm_eq_abs] using hs
        have hstep := hδ y (by linarith); rw [hyn] at hstep
        have hpos_ys : 0 ≤ X₀ i 0 + s := by
          linarith [(abs_le.mp hs.le).1, min_le_right (δ / 2) (X₀ i 0 / 2)]
        simp only [l1RowPenalty_def, Fin.sum_univ_one, one_mul, EReal.toReal_coe,
          EReal.coe_le_coe_iff, y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply,
          ↓reduceIte, abs_of_nonneg hxi.le, PiLp.add_apply, abs_of_nonneg hpos_ys,
          RCLike.inner_apply, conj_trivial] at hstep
        nlinarith
      exact ⟨by nlinarith [htest (-r) (by rw [abs_neg, abs_of_pos hr_pos])],
        by nlinarith [htest r (abs_of_pos hr_pos)]⟩
    obtain ⟨h0_lo, h0_hi⟩ := hrow_close 0 (by simp [X₀])
    obtain ⟨h1_lo, h1_hi⟩ := hrow_close 1 (by simp [X₀])
    rw [dist_zero_left]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq, Fin.sum_univ_two]
    set M := (blockIndMat b01.toEmbedding)ᵀ *
      ((gradf X₀ + Hmat) * X₀ᵀ - X₀ * (gradf X₀ + Hmat)ᵀ) * blockIndMat b01.toEmbedding
    have he01 : M 0 1 = Hmat 0 0 * (200 / 10001 : ℝ) - (9999 / 10001 : ℝ) * Hmat 1 0 := by
      dsimp [M]; rw [blockIndMat_submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one]; simp [b01, gradf, X₀]
    have he10 : M 1 0 = Hmat 1 0 * (9999 / 10001 : ℝ) - (200 / 10001 : ℝ) * Hmat 0 0 := by
      dsimp [M]; rw [blockIndMat_submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one]; simp [b01, gradf, X₀]
    rw [he01, he10]
    nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 1 1),
      show Hmat 0 0 * (200 / 10001 : ℝ) - (9999 / 10001 : ℝ) * Hmat 1 0 ≤ -(9 / 10 : ℝ) by linarith,
      show (9 / 10 : ℝ) ≤ Hmat 1 0 * (9999 / 10001 : ℝ) - (200 / 10001 : ℝ) * Hmat 0 0 by linarith]
  have hcard3 : ((allKBlocks 3 2).card : ℝ) = 3 := by rw [card_allKBlocks]; norm_num
  have hlhs_le : (72 * ((3 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2)) *
      (((allKBlocks 3 2).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks 3 2, ‖Vbar B - 1‖ ^ 2) ≤ 2376 / 10000 := by
    rw [hcard3, sum_allKBlocks_three_two, hV₀₂, hV₁₂, sub_self, norm_zero, zero_pow two_ne_zero]
    linarith
  have hrhs_ge : (8 / 25 : ℝ) ≤ ((allKBlocks 3 2).card : ℝ)⁻¹ * ((allKBlocks 3 2).card : ℝ)⁻¹ *
      ∑ B_prev ∈ allKBlocks 3 2, ∑ B_next ∈ allKBlocks 3 2,
        Metric.infDist (0 : Matrix (Fin 2) (Fin 2) ℝ)
          (blockRiemSubdiffAtOne (gradf (blockUpdate X₀ B_prev.toEmbedding (Vbar B_prev)))
            hRow (blockUpdate X₀ B_prev.toEmbedding (Vbar B_prev)) B_next.toEmbedding) ^ 2 := by
    let g_step : (Fin 2 ↪o Fin 3) → (Fin 2 ↪o Fin 3) → ℝ := fun B_prev B_next ↦
      Metric.infDist (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (blockRiemSubdiffAtOne (gradf (blockUpdate X₀ B_prev.toEmbedding (Vbar B_prev)))
          hRow (blockUpdate X₀ B_prev.toEmbedding (Vbar B_prev)) B_next.toEmbedding) ^ 2
    have hg_nn : ∀ B_prev B_next, 0 ≤ g_step B_prev B_next := fun _ _ ↦ sq_nonneg _
    have houter : ∑ B_prev ∈ allKBlocks 3 2, g_step B_prev b01 ≤
        ∑ B_prev ∈ allKBlocks 3 2, ∑ B_next ∈ allKBlocks 3 2, g_step B_prev B_next :=
      Finset.sum_le_sum fun B_prev _ ↦ by
        rw [sum_allKBlocks_three_two]; linarith [hg_nn B_prev b02, hg_nn B_prev b12]
    have hinf_sq : (36 / 25 : ℝ) ≤ Metric.infDist (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (blockRiemSubdiffAtOne (gradf X₀) hRow X₀ b01.toEmbedding) ^ 2 := by
      have hsq := sq_le_sq₀ (by positivity) Metric.infDist_nonneg |>.mpr hinf_B₀₁
      linarith
    have h2 : (72 / 25 : ℝ) ≤ ∑ B_prev ∈ allKBlocks 3 2, g_step B_prev b01 := by
      rw [sum_allKBlocks_three_two]
      have hg02 : (36 / 25 : ℝ) ≤ g_step b02 b01 := by simpa [g_step, hV₀₂] using hinf_sq
      have hg12 : (36 / 25 : ℝ) ≤ g_step b12 b01 := by simpa [g_step, hV₁₂] using hinf_sq
      linarith [hg_nn b01 b01]
    rw [hcard3]; change (8 / 25 : ℝ) ≤ 3⁻¹ * 3⁻¹ * _; linarith
  linarith

end SubgradientStepBound

end Papers.arxiv_2304_03641
