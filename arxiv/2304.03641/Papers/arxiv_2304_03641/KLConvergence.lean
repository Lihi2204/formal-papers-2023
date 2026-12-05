module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03641.Convergence

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Skew-Symmetric Block Bounds and Subdifferential Distance Bound (Lemmas 4.4(b) and 7.7)

This module formalizes Lemma 4.4(b) (via Appendix Lemma 7.4, `\label{lemma:WWW}`) and
Lemma 7.7 (`\label{lemma:subg:bound}`) (together with the Appendix F.2 proofs, the `L^1` vs.
`L^2` sharpness witness on $\mathrm{St}(3, 1)$, and the strict Assumption ($\mathbb{A}$sm-ii)
capped-$\ell_1$ non-regular counterexample on $\mathrm{St}(2, 1)$) of Ganzhao Yuan, *"A Block
Coordinate Descent Method for Nonsmooth Composite Optimization under Orthogonality Constraints"*
(`arXiv:2304.03641v4`). Theorem 4.7 (KL finite-length convergence) is formalized in
`Papers.«arxiv-2304.03641».KLFiniteLength`.

## Main declarations

* `gammaConst`, `infDist_zero_riemSubdiff_le_rms_block_of_mem`,
  `infDist_zero_riemSubdiff_le_rms_block`, `infDist_zero_riemSubdiff_le_block_full`,
  `counterexample_lemma_skew_property_l1_mean`: Lemma 4.4(b) relating the full Riemannian
  subgradient norm on $\mathrm{St}(n, r)$ to the uniform working-set RMS/$L^2$ expectation (and
  the sharp `L^1` bound with constant $C_n^k / \sqrt{C_{n-2}^{k-2}}$), plus a smooth sharpness
  witness on $\mathrm{St}(3, 1)$ showing the `L^1` mean cannot share $\gamma$ (`eq:part:F:gamma:K`
  uses RMS/$L^2$).
* `infDist_zero_limitingSubdiff_eq_innerLimitingSubdiff`,
  `infDist_zero_innerLimitingSubdiff_add_normal_le`,
  `innerLimitingSubdiff_add_normal_subset_stiefelCompositeObj`,
  `infDist_zero_limitingSubdiff_stiefelCompositeObj_le`,
  `counterexample_lemma_subg_bound_nonregular`: Lemma 7.7 subdifferential-distance inequality
  $\mathrm{dist}(0, \partial F^\circ(X)) \le \mathrm{dist}(0, \partial_{\mathcal{M}} F(X))$ under
  subdifferential regularity of $h$, together with a strict Assumption ($\mathbb{A}$sm-ii)
  capped-$\ell_1$ non-regular counterexample on $\mathrm{St}(2, 1)$.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`),
Section 4.1 (`L861–872`), Section 7 / Appendix (`L1621–1709`), and Appendix F.2 (`L3470–3487`):
* `\label{lemma:conv:rate:ratio:2}` Part (b) (`L869`, Appendix F.2 `\label{eq:part:F:gamma:K}`
  `L3470–3487`, via Lemma 7.4 `\label{lemma:WWW}` `L1621`) ->
  `gammaConst`, `infDist_zero_riemSubdiff_le_rms_block_of_mem`,
  `infDist_zero_riemSubdiff_le_rms_block`, `infDist_zero_riemSubdiff_le_block_full`,
  `counterexample_lemma_skew_property_l1_mean`.
* `\label{lemma:subg:bound}` (Lemma 7.7, `L1683–1709`) ->
  `infDist_zero_limitingSubdiff_eq_innerLimitingSubdiff`,
  `infDist_zero_innerLimitingSubdiff_add_normal_le`,
  `innerLimitingSubdiff_add_normal_subset_stiefelCompositeObj`,
  `infDist_zero_limitingSubdiff_stiefelCompositeObj_le`,
  `counterexample_lemma_subg_bound_nonregular`.
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Skew-Symmetric Block Expectation Bounds (Lemma 4.4(b) and Lemma 7.4) -/

section SkewPropertyBound

/-- Proportionality constant $\sqrt{\gamma} = \sqrt{C_n^k / C_{n-2}^{k-2}}$ for the norm form
of Lemma 4.4(b) (`lemma:conv:rate:ratio:2`,
`iclr2026_conference.tex:869`, Appendix F.2 `3470–3487`). -/
noncomputable def gammaConst (n k : ℕ) : ℝ :=
  Real.sqrt ((Nat.choose n k : ℝ) / (Nat.choose (n - 2) (k - 2) : ℝ))

theorem gammaConst_def (n k : ℕ) :
    gammaConst n k = Real.sqrt ((Nat.choose n k : ℝ) / (Nat.choose (n - 2) (k - 2) : ℝ)) := by
  unfold gammaConst; rfl

private lemma norm_stiefelCanonicalGrad_sq_le_norm_skew_sq {n r : ℕ}
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (G : Matrix (Fin n) (Fin r) ℝ) :
    ‖Matrix.stiefelCanonicalGrad X G‖ ^ 2 ≤ ‖G * Xᵀ - X * Gᵀ‖ ^ 2 := by
  classical
  have hnorm1 : ‖Matrix.stiefelCanonicalGrad X G‖ ^ 2 =
      ‖((1 : Matrix (Fin n) (Fin n) ℝ) - X * Xᵀ) * G‖ ^ 2 + ‖Xᵀ * G - Gᵀ * X‖ ^ 2 :=
    Matrix.norm_stiefelCanonicalGrad_sq_eq hX G
  have hXtX : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hX)
  set P_perp : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) - X * Xᵀ
  set W : Matrix (Fin n) (Fin n) ℝ := G * Xᵀ - X * Gᵀ
  have hdecomp : W =
      P_perp * (G * Xᵀ) - (X * (Gᵀ * P_perp)) + X * (Xᵀ * G - Gᵀ * X) * Xᵀ := by
    dsimp only [W, P_perp]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hP_perp_idem : P_perp * P_perp = P_perp := by
    dsimp only [P_perp]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc Xᵀ X, hXtX, Matrix.one_mul, sub_self, sub_zero]
  have hP_perp_symm : P_perpᵀ = P_perp := by
    dsimp only [P_perp]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hP_perpX : P_perp * X = 0 := by
    dsimp only [P_perp]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hXtX, Matrix.mul_one, sub_self]
  have hXtP_perp : Xᵀ * P_perp = 0 := by
    dsimp only [P_perp]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hXtX, Matrix.one_mul, sub_self]
  have htr_zero : ∀ A B : Matrix (Fin n) (Fin n) ℝ, Aᵀ * B = 0 → ⟪A, B⟫_ℝ = 0 := fun A B h ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, h] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B
  have horth12 : ⟪P_perp * (G * Xᵀ), X * (Gᵀ * P_perp)⟫_ℝ = 0 := htr_zero _ _ (by
    rw [Matrix.transpose_mul, hP_perp_symm, Matrix.mul_assoc, ← Matrix.mul_assoc P_perp X,
      hP_perpX, Matrix.zero_mul, Matrix.mul_zero])
  have horth13 : ⟪P_perp * (G * Xᵀ), X * (Xᵀ * G - Gᵀ * X) * Xᵀ⟫_ℝ = 0 := htr_zero _ _ (by
    rw [Matrix.transpose_mul, hP_perp_symm, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc P_perp X, hP_perpX, Matrix.zero_mul, Matrix.mul_zero])
  have horth23 : ⟪-(X * (Gᵀ * P_perp)), X * (Xᵀ * G - Gᵀ * X) * Xᵀ⟫_ℝ = 0 := by
    rw [inner_neg_left, neg_eq_zero]
    have htr : ((X * (Gᵀ * P_perp))ᵀ * (X * (Xᵀ * G - Gᵀ * X) * Xᵀ)).trace = 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hP_perp_symm, Matrix.transpose_transpose]
      have hcomm : (P_perp * G * Xᵀ * (X * (Xᵀ * G - Gᵀ * X) * Xᵀ)).trace =
          (Xᵀ * (P_perp * G * Xᵀ * (X * (Xᵀ * G - Gᵀ * X)))).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
          (P_perp * G * Xᵀ * (X * (Xᵀ * G - Gᵀ * X))) Xᵀ
      rw [hcomm]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Xᵀ P_perp, hXtP_perp, Matrix.zero_mul, Matrix.trace_zero]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.frobenius_inner_eq_trace_conjTranspose_mul (X * (Gᵀ * P_perp))
        (X * (Xᵀ * G - Gᵀ * X) * Xᵀ)).trans htr
  have hn1 : ‖P_perp * (G * Xᵀ)‖ ^ 2 = ‖P_perp * G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP_perp_symm]
    have hcomm : ((X * Gᵀ * P_perp) * (P_perp * (G * Xᵀ))).trace =
        (Xᵀ * (X * (Gᵀ * (P_perp * P_perp) * G))).trace := by
      simpa only [Matrix.mul_assoc] using
        Matrix.trace_mul_comm (X * (Gᵀ * (P_perp * P_perp) * G)) Xᵀ
    rw [hcomm, ← Matrix.mul_assoc Xᵀ X, hXtX, Matrix.one_mul, hP_perp_idem]
    have hrhs : (Gᵀ * P_perp * (P_perp * G)).trace = (Gᵀ * P_perp * G).trace := by
      calc (Gᵀ * P_perp * (P_perp * G)).trace
          = (Gᵀ * (P_perp * P_perp) * G).trace := by simp only [Matrix.mul_assoc]
        _ = (Gᵀ * P_perp * G).trace := by rw [hP_perp_idem]
    exact hrhs.symm
  have hn3 : ‖X * (Xᵀ * G - Gᵀ * X) * Xᵀ‖ ^ 2 = ‖Xᵀ * G - Gᵀ * X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    set S := Xᵀ * G - Gᵀ * X
    have hcomm : (X * (Sᵀ * Xᵀ) * (X * S * Xᵀ)).trace =
        (Xᵀ * (X * (Sᵀ * (Xᵀ * X) * S))).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (X * (Sᵀ * (Xᵀ * X) * S)) Xᵀ
    rw [hcomm, ← Matrix.mul_assoc Xᵀ X, hXtX, Matrix.one_mul, Matrix.mul_one]
  have hW_sq : ‖W‖ ^ 2 =
      ‖P_perp * G‖ ^ 2 + ‖X * (Gᵀ * P_perp)‖ ^ 2 + ‖Xᵀ * G - Gᵀ * X‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, sub_eq_add_neg, norm_add_sq_real, inner_add_left,
      inner_neg_right, horth12, neg_zero, mul_zero, add_zero, horth13, horth23, add_zero,
      mul_zero, add_zero, norm_neg, hn1, hn3]
  rw [hnorm1]
  change ‖P_perp * G‖ ^ 2 + ‖Xᵀ * G - Gᵀ * X‖ ^ 2 ≤ ‖W‖ ^ 2
  linarith [sq_nonneg ‖X * (Gᵀ * P_perp)‖, hW_sq]

private lemma skew_diag_eq_zero {n r : ℕ} (G X : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    (G * Xᵀ - X * Gᵀ) i i = 0 := by
  have hsym : (G * Xᵀ - X * Gᵀ)ᵀ = -(G * Xᵀ - X * Gᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]; abel
  have h := congr_fun (congr_fun hsym i) i
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith

/-- Pointwise **Lemma 4.4(b)** (`lemma:conv:rate:ratio:2`,
`iclr2026_conference.tex:869`, Appendix Lemma 7.4 `lemma:WWW`
`L1621`, Appendix F.2 `eq:part:F:gamma:K` `3470–3487`) on
`X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)`:
for any subgradient $G \in \partial F(X)$, the canonical Riemannian gradient norm satisfies the
exact $L^2$ RMS block bound $\|\nabla_{\mathcal{M}} F(X)\|_F \le
\gamma \sqrt{\mathbb{E}_{\mathcal{B}}[\|U_{\mathcal{B}}^\top (G X^\top - X G^\top)
U_{\mathcal{B}}\|_F^2]}$. -/
theorem infDist_zero_riemSubdiff_le_rms_block_of_mem {n r k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    (hRow : (Fin r → ℝ) → EReal)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    {G : Matrix (Fin n) (Fin r) ℝ}
    (hG : G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X) :
    let Hmat := G - gradf X
    Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ) (riemSubdiff (compositeObj f hRow) X) ≤
      gammaConst n k * Real.sqrt (((allKBlocks n k).card : ℝ)⁻¹ *
        ∑ B ∈ allKBlocks n k, ‖(blockIndMat B.toEmbedding)ᵀ *
          ((gradf X + Hmat) * Xᵀ - X * (gradf X + Hmat)ᵀ) * blockIndMat B.toEmbedding‖ ^ 2) := by
  intro Hmat
  have hG_eq : gradf X + Hmat = G := by dsimp only [Hmat]; abel
  rw [hG_eq]
  set W := G * Xᵀ - X * Gᵀ
  have hmem : Matrix.stiefelCanonicalGrad X G ∈ riemSubdiff (compositeObj f hRow) X := by
    rw [mem_riemSubdiff_iff, Matrix.stiefelCanonicalGrad_def]; exact ⟨G, hG, rfl⟩
  have hdist_le : Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
      (riemSubdiff (compositeObj f hRow) X) ≤ ‖Matrix.stiefelCanonicalGrad X G‖ :=
    (Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_zero_left _)
  have hsq_le : ‖Matrix.stiefelCanonicalGrad X G‖ ^ 2 ≤ ‖W‖ ^ 2 :=
    norm_stiefelCanonicalGrad_sq_le_norm_skew_sq hX G
  have hcomb : ∑ B ∈ allKBlocks n k, ‖(blockIndMat B.toEmbedding)ᵀ * W *
      blockIndMat B.toEmbedding‖ ^ 2 = (Nat.choose (n - 2) (k - 2) : ℝ) * ‖W‖ ^ 2 :=
    sum_allKBlocks_norm_sq_of_diag_eq_zero hk hkn (skew_diag_eq_zero G X)
  have hch_nk : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hch_n2 : (0 : ℝ) < (Nat.choose (n - 2) (k - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hW_sq : ‖W‖ ^ 2 = (gammaConst n k) ^ 2 * (((allKBlocks n k).card : ℝ)⁻¹ *
      ∑ B ∈ allKBlocks n k,
        ‖(blockIndMat B.toEmbedding)ᵀ * W * blockIndMat B.toEmbedding‖ ^ 2) := by
    rw [gammaConst_def, Real.sq_sqrt (div_pos hch_nk hch_n2).le, card_allKBlocks, hcomb]
    field_simp [hch_nk.ne', hch_n2.ne']
  have hrms_sq : ‖Matrix.stiefelCanonicalGrad X G‖ ^ 2 ≤
      (gammaConst n k * Real.sqrt (((allKBlocks n k).card : ℝ)⁻¹ *
        ∑ B ∈ allKBlocks n k,
          ‖(blockIndMat B.toEmbedding)ᵀ * W * blockIndMat B.toEmbedding‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), ← hW_sq]
    exact hsq_le
  exact hdist_le.trans ((sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hrms_sq)

/-- **Lemma 4.4(b) (`L^2` RMS form)** (`lemma:conv:rate:ratio:2`,
`iclr2026_conference.tex:869`, Appendix F.2 `eq:part:F:gamma:K`
`3470–3487`): for $2 \le k \le n$ and $X \in \mathrm{St}(n, r)$, taking the uniform $L^2$
expectation over the working set `B` and a subgradient $H \in \partial h(X)$ yields
$\mathrm{dist}(0, \partial_{\mathcal{M}} F(X)) \le \gamma \sqrt{\mathbb{E}_B[\|U_B^\top
((\nabla f(X) + H)X^\top - X(\nabla f(X) + H)^\top) U_B\|_F^2]}$. -/
theorem infDist_zero_riemSubdiff_le_rms_block {n r k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    (hRow : (Fin r → ℝ) → EReal)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hsub : (VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X).Nonempty) :
    ∃ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X,
      Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ) (riemSubdiff (compositeObj f hRow) X) ≤
        gammaConst n k * Real.sqrt (((allKBlocks n k).card : ℝ)⁻¹ *
          ∑ B ∈ allKBlocks n k, ‖(blockIndMat B.toEmbedding)ᵀ *
            ((gradf X + Hmat) * Xᵀ - X * (gradf X + Hmat)ᵀ) *
            blockIndMat B.toEmbedding‖ ^ 2) := by
  obtain ⟨Hmat, hHmat⟩ := hsub
  have hG : gradf X + Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X :=
    (mem_innerLimitingSubdiff_compositeObj_iff hf hRow X (gradf X + Hmat)).mpr
      (by simpa only [add_sub_cancel_left] using hHmat)
  refine ⟨Hmat, hHmat, ?_⟩
  have hres := infDist_zero_riemSubdiff_le_rms_block_of_mem (gradf := gradf) hk hkn hRow hX hG
  dsimp only at hres
  rwa [add_sub_cancel_left] at hres

/-- **Sharp `L^1` form of Lemma 4.4(b)** (`lemma:conv:rate:ratio:2`,
`iclr2026_conference.tex:869`): when passing from the squared
Frobenius sum to the $L^1$ mean over $C_n^k$ blocks for a fixed
$G = \nabla f(X) + H \in \partial F(X)$, Cauchy–Schwarz introduces an extra factor $\sqrt{C_n^k}$,
giving $\mathrm{dist}(0, \partial_{\mathcal{M}} F(X)) \le \frac{C_n^k}{\sqrt{C_{n-2}^{k-2}}} \cdot
\frac{1}{C_n^k}\sum_{\mathcal{B}} \|U_{\mathcal{B}}^\top (G X^\top - X G^\top)
U_{\mathcal{B}}\|_F$. -/
theorem infDist_zero_riemSubdiff_le_block_full {n r k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    (hRow : (Fin r → ℝ) → EReal)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    {G : Matrix (Fin n) (Fin r) ℝ}
    (hG : G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X) :
    Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ) (riemSubdiff (compositeObj f hRow) X) ≤
      (gammaConst n k * Real.sqrt ((allKBlocks n k).card : ℝ)) *
        (((allKBlocks n k).card : ℝ)⁻¹ *
          ∑ B ∈ allKBlocks n k, ‖(blockIndMat B.toEmbedding)ᵀ *
            (G * Xᵀ - X * Gᵀ) * blockIndMat B.toEmbedding‖) := by
  have hrms := infDist_zero_riemSubdiff_le_rms_block_of_mem (gradf := fun _ ↦ 0) hk hkn hRow hX hG
  dsimp only at hrms
  rw [zero_add, sub_zero] at hrms
  set a : (Fin k ↪o Fin n) → ℝ := fun B ↦
    ‖(blockIndMat B.toEmbedding)ᵀ * (G * Xᵀ - X * Gᵀ) * blockIndMat B.toEmbedding‖
  have hsum_sq_le : ∑ B ∈ allKBlocks n k, (a B) ^ 2 ≤
      (∑ B ∈ allKBlocks n k, a B) ^ 2 := by
    have ha_nn : ∀ B ∈ allKBlocks n k, 0 ≤ a B := fun B _ ↦ norm_nonneg _
    exact Finset.sum_sq_le_sq_sum_of_nonneg ha_nn
  have hcard_pos : (0 : ℝ) < ((allKBlocks n k).card : ℝ) := by
    rw [Nat.cast_pos, card_allKBlocks]; exact Nat.choose_pos hkn
  have hsqrt_le : Real.sqrt (((allKBlocks n k).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks n k, (a B) ^ 2) ≤
      Real.sqrt ((allKBlocks n k).card : ℝ) *
        (((allKBlocks n k).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks n k, a B) := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (inv_nonneg.mpr hcard_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))).mp ?_
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hcard_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      mul_pow, Real.sq_sqrt hcard_pos.le, mul_pow, ← mul_assoc,
      show ((allKBlocks n k).card : ℝ) * ((allKBlocks n k).card : ℝ)⁻¹ ^ 2 =
        ((allKBlocks n k).card : ℝ)⁻¹ by field_simp [hcard_pos.ne']]
    exact mul_le_mul_of_nonneg_left hsum_sq_le (inv_nonneg.mpr hcard_pos.le)
  refine hrms.trans ?_
  calc gammaConst n k *
        Real.sqrt (((allKBlocks n k).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks n k, (a B) ^ 2)
      ≤ gammaConst n k * (Real.sqrt ((allKBlocks n k).card : ℝ) *
          (((allKBlocks n k).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks n k, a B)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    _ = (gammaConst n k * Real.sqrt ((allKBlocks n k).card : ℝ)) *
          (((allKBlocks n k).card : ℝ)⁻¹ * ∑ B ∈ allKBlocks n k, a B) := by ring

private def block32L (a b : Fin 3) (h : a < b) : Fin 2 ↪o Fin 3 :=
  ⟨⟨![a, b], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (h.ne hij).elim | exact (h.ne' hij).elim⟩,
    by
      intro i j; fin_cases i <;> fin_cases j
      · simp
      · exact iff_of_true h.le (by decide)
      · exact iff_of_false h.not_ge (by decide)
      · simp⟩

@[simp] private lemma block32L_apply {a b : Fin 3} (h : a < b) (i : Fin 2) :
    block32L a b h i = ![a, b] i := rfl

private lemma sum_allKBlocks_three_two' (g : (Fin 2 ↪o Fin 3) → ℝ) :
    ∑ B ∈ allKBlocks 3 2, g B = g (block32L 0 1 (by decide)) +
      g (block32L 0 2 (by decide)) + g (block32L 1 2 (by decide)) := by
  classical
  let b01 := block32L 0 1 (by decide)
  let b02 := block32L 0 2 (by decide)
  let b12 := block32L 1 2 (by decide)
  have hne01_02 : b01 ≠ b02 := fun h ↦ by simpa [b01, b02] using congrArg (· 1) h
  have hne01_12 : b01 ≠ b12 := fun h ↦ by simpa [b01, b12] using congrArg (· 0) h
  have hne02_12 : b02 ≠ b12 := fun h ↦ by simpa [b02, b12] using congrArg (· 0) h
  have hcard : ({b01, b02, b12} : Finset (Fin 2 ↪o Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01_02, hne01_12]),
      Finset.card_insert_of_notMem (by simp [hne02_12]), Finset.card_singleton]
  have hall : allKBlocks 3 2 = {b01, b02, b12} :=
    (Finset.eq_of_subset_of_card_le (fun b _ ↦ mem_allKBlocks 3 2 b)
      (by rw [card_allKBlocks, hcard]; decide)).symm
  rw [hall, Finset.sum_insert (by simp [hne01_02, hne01_12]),
    Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton, add_assoc]

private lemma blockIndMat_submatrix_apply' {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin k ↪ Fin n) (a b : Fin k) :
    ((blockIndMat B)ᵀ * M * blockIndMat B) a b = M (B a) (B b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockIndMat_apply]
  rw [Finset.sum_eq_single (B b) (fun x _ hx ↦ by simp [Ne.symm hx])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (B a) (fun y _ hy ↦ by simp [Ne.symm hy])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp

/-- **Sharpness witness for the `L^1` mean vs. Lemma 4.4(b)
(`iclr2026_conference.tex:869`, `eq:part:F:gamma:K`
`L3479–3487`)**: on $\mathrm{St}(3, 1)$ with $k = 2$, $X = [1, 0, 0]^\top$, smooth linear
$f(Y) = Y_{1, 0}$, and $h = 0$, we have $\gamma = \sqrt{3}$,
$\mathrm{dist}(0, \partial_{\mathcal{M}} F(X)) = 1$, and
$\gamma \cdot \mathbb{E}_{\mathcal{B}}[\mathrm{dist}(0,
\partial_{\mathcal{M}} \mathcal{J}(I_2; X, \mathcal{B}))] = \sqrt{6}/3 < 1$. This witnesses
that the $L^1$ mean cannot share $\gamma$ because `eq:part:F:gamma:K` uses the RMS/$L^2$
expectation. -/
theorem counterexample_lemma_skew_property_l1_mean :
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := !![(1 : ℝ); 0; 0]
    let f : Matrix (Fin 3) (Fin 1) ℝ → ℝ := fun Y ↦ Y 1 0
    let gradf : Matrix (Fin 3) (Fin 1) ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun _ ↦ !![0; 1; 0]
    let hRow : (Fin 1 → ℝ) → EReal := fun _ ↦ 0
    SmoothBlockMajorization f gradf 0 1 ∧
    X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) ∧
    Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ) (riemSubdiff (compositeObj f hRow) X₀) = 1 ∧
    gammaConst 3 2 * (((allKBlocks 3 2).card : ℝ)⁻¹ *
        ∑ B ∈ allKBlocks 3 2, Metric.infDist (0 : Matrix (Fin 2) (Fin 2) ℝ)
          (blockRiemSubdiffAtOne (gradf X₀) hRow X₀ B.toEmbedding)) = Real.sqrt 6 / 3 ∧
    gammaConst 3 2 * (((allKBlocks 3 2).card : ℝ)⁻¹ *
        ∑ B ∈ allKBlocks 3 2, Metric.infDist (0 : Matrix (Fin 2) (Fin 2) ℝ)
          (blockRiemSubdiffAtOne (gradf X₀) hRow X₀ B.toEmbedding)) <
      Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ) (riemSubdiff (compositeObj f hRow) X₀) := by
  intro X₀ f gradf hRow
  have hlin :
      f = (Matrix.frobeniusInnerCLM !![(0 : ℝ); 1; 0] : Matrix (Fin 3) (Fin 1) ℝ → ℝ) := by
    ext Y; simp [f, Matrix.frobeniusInnerCLM_apply, Fin.sum_univ_three]
  have hf : SmoothBlockMajorization f gradf 0 1 :=
    { contDiff := by rw [hlin]; exact ContinuousLinearMap.contDiff _
      continuous_gradf := continuous_const
      hasFDerivAt := fun X ↦ by
        change HasFDerivAt f (Matrix.frobeniusInnerCLM !![(0 : ℝ); 1; 0]) X
        rw [hlin]; exact ContinuousLinearMap.hasFDerivAt _
      symm := Matrix.isSymm_zero
      posSemidef := Matrix.PosSemidef.zero
      Lf_pos := one_pos
      spectralNorm_le := by simp
      block_majorize := fun k X B V ↦ by
        simp only [weightedNormSq_def, Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
        have heq : ⟪blockUpdate X B V - X, gradf X⟫_ℝ = f (blockUpdate X B V) - f X := by
          simp [f, gradf, Fin.sum_univ_three]
        linarith }
  have hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [X₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hsub_h : VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X₀ = {0} := by
    have hcoe : rowSepPenalty hRow = fun _ : Matrix (Fin 3) (Fin 1) ℝ ↦ ((0 : ℝ) : EReal) := by
      ext Y; simp [rowSepPenalty_def, hRow]
    ext Hmat
    rw [innerLimitingSubdiff_comp_euclMatLIE_iff, hcoe]
    have hcomp : (fun _ : Matrix (Fin 3) (Fin 1) ℝ ↦ ((0 : ℝ) : EReal)) ∘ euclMatLIE 3 1 =
        fun _ : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ ((0 : ℝ) : EReal) := rfl
    rw [hcomp, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_const,
      Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hinj := (innerSL_inj (𝕜 := ℝ)).mp (by simpa using h :
        innerSL ℝ ((euclMatLIE 3 1).symm Hmat) =
          innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3 × Fin 1)))
      simpa using congrArg (euclMatLIE 3 1) hinj
    · rintro rfl; simp
  have hsub_F : VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X₀ = {gradf X₀} := by
    ext G
    rw [mem_innerLimitingSubdiff_compositeObj_iff hf hRow X₀ G, hsub_h, Set.mem_singleton_iff,
      Set.mem_singleton_iff, sub_eq_zero]
  have hriem : riemSubdiff (compositeObj f hRow) X₀ = {gradf X₀} := by
    rw [riemSubdiff_def, hsub_F, Set.image_singleton, Matrix.stiefelCanonicalGrad_def]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      { simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_one, Fin.sum_univ_three]
        simp [gradf, X₀] }
  have hdist_F : Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
      (riemSubdiff (compositeObj f hRow) X₀) = 1 := by
    rw [hriem, Metric.infDist_singleton, dist_zero_left]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
    simp [gradf]
  have hblock_sing : ∀ B : Fin 2 ↪ Fin 3,
      blockRiemSubdiffAtOne (gradf X₀) hRow X₀ B =
        {(blockIndMat B)ᵀ * (gradf X₀ * X₀ᵀ - X₀ * (gradf X₀)ᵀ) * blockIndMat B} := fun B ↦ by
    ext W; simp [mem_blockRiemSubdiffAtOne_iff, hsub_h]
  have hW_entry : ∀ a b : Fin 3, (gradf X₀ * X₀ᵀ - X₀ * (gradf X₀)ᵀ) a b =
      gradf X₀ a 0 * X₀ b 0 - X₀ a 0 * gradf X₀ b 0 := fun a b ↦ by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
  have hn01 : ‖(blockIndMat (block32L 0 1 (by decide)).toEmbedding)ᵀ *
      (gradf X₀ * X₀ᵀ - X₀ * (gradf X₀)ᵀ) *
      blockIndMat (block32L 0 1 (by decide)).toEmbedding‖ = Real.sqrt 2 := by
    have hsq : ‖(blockIndMat (block32L 0 1 (by decide)).toEmbedding)ᵀ *
        (gradf X₀ * X₀ᵀ - X₀ * (gradf X₀)ᵀ) *
        blockIndMat (block32L 0 1 (by decide)).toEmbedding‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [← sq, Fin.sum_univ_two, blockIndMat_submatrix_apply', hW_entry]
      simp [gradf, X₀]; norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hn02 : (blockIndMat (block32L 0 2 (by decide)).toEmbedding)ᵀ *
      (gradf X₀ * X₀ᵀ - X₀ * (gradf X₀)ᵀ) *
      blockIndMat (block32L 0 2 (by decide)).toEmbedding = 0 := by
    ext i j; rw [blockIndMat_submatrix_apply', hW_entry]
    fin_cases i <;> fin_cases j <;> simp [gradf, X₀]
  have hn12 : (blockIndMat (block32L 1 2 (by decide)).toEmbedding)ᵀ *
      (gradf X₀ * X₀ᵀ - X₀ * (gradf X₀)ᵀ) *
      blockIndMat (block32L 1 2 (by decide)).toEmbedding = 0 := by
    ext i j; rw [blockIndMat_submatrix_apply', hW_entry]
    fin_cases i <;> fin_cases j <;> simp [gradf, X₀]
  have hgamma : gammaConst 3 2 = Real.sqrt 3 := by
    rw [gammaConst_def,
      show (Nat.choose 3 2 : ℝ) = 3 by exact_mod_cast (by decide : Nat.choose 3 2 = 3),
      show (Nat.choose (3 - 2) (2 - 2) : ℝ) = 1 by exact_mod_cast (by decide : Nat.choose 1 0 = 1),
      div_one]
  have hcard3 : ((allKBlocks 3 2).card : ℝ) = 3 := by
    rw [card_allKBlocks]; exact_mod_cast (by decide : Nat.choose 3 2 = 3)
  have hval_rhs : gammaConst 3 2 * (((allKBlocks 3 2).card : ℝ)⁻¹ *
      ∑ B ∈ allKBlocks 3 2, Metric.infDist (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (blockRiemSubdiffAtOne (gradf X₀) hRow X₀ B.toEmbedding)) = Real.sqrt 6 / 3 := by
    simp_rw [hblock_sing, Metric.infDist_singleton, dist_zero_left]
    rw [sum_allKBlocks_three_two', hgamma, hcard3, hn01, hn02, hn12, norm_zero, add_zero, add_zero]
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by positivity)]; norm_num
    linarith [show Real.sqrt 3 * (3⁻¹ * Real.sqrt 2) = (Real.sqrt 3 * Real.sqrt 2) / 3 by ring]
  have hlt : Real.sqrt 6 / 3 < 1 := by
    have hsq : (Real.sqrt 6 / 3) ^ 2 < 1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_nonneg 6]
  refine ⟨hf, hX₀, hdist_F, hval_rhs, ?_⟩
  rw [hval_rhs, hdist_F]; exact hlt

end SkewPropertyBound

/-! ### 2. Subdifferential Distance Bound and Non-Regular Counterexample (Lemma 7.7) -/

section SubgBound

private lemma limitingSubdiff_image_via_lie
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : F ≃ₗᵢ[ℝ] E) (Φ : E → EReal) (X : E) :
    let ψ : F → (E →L[ℝ] ℝ) := fun g ↦
      (innerSL ℝ g).comp (e.toContinuousLinearEquiv.symm : E →L[ℝ] F)
    Isometry ψ ∧ ψ 0 = 0 ∧
      ψ '' VariationalAnalysis.innerLimitingSubdiff (Φ ∘ e) (e.symm X) =
        VariationalAnalysis.limitingSubdiff Φ X := by
  let eCLE : F ≃L[ℝ] E := e.toContinuousLinearEquiv
  let ψ : F → (E →L[ℝ] ℝ) := fun g ↦ (innerSL ℝ g).comp (eCLE.symm : E →L[ℝ] F)
  have hψ_norm : ∀ g : F, ‖ψ g‖ = ‖g‖ := fun g ↦ by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v ↦ ?_
      change |⟪g, e.symm v⟫_ℝ| ≤ ‖g‖ * ‖v‖
      exact (abs_real_inner_le_norm g (e.symm v)).trans_eq (by rw [e.symm.norm_map])
    · by_cases hg : g = 0
      · subst hg; simp
      · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
        have hsq : ‖g‖ * ‖g‖ ≤ ‖ψ g‖ * ‖g‖ := by
          calc ‖g‖ * ‖g‖ = ⟪g, g⟫_ℝ := (sq _).symm.trans (real_inner_self_eq_norm_sq g).symm
            _ = ⟪g, e.symm (e g)⟫_ℝ := by rw [e.symm_apply_apply]
            _ ≤ ‖ψ g (e g)‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
            _ ≤ ‖ψ g‖ * ‖e g‖ := (ψ g).le_opNorm (e g)
            _ = ‖ψ g‖ * ‖g‖ := by rw [e.norm_map]
        exact le_of_mul_le_mul_right hsq hg_pos
  have hψ_iso : Isometry ψ := Isometry.of_dist_eq fun g₁ g₂ ↦ by
    have hsub : ψ g₁ - ψ g₂ = ψ (g₁ - g₂) := by ext v; simp [ψ]
    rw [dist_eq_norm, dist_eq_norm, hsub, hψ_norm]
  refine ⟨hψ_iso, by ext v; simp, ?_⟩
  ext ξ
  simp only [Set.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hg
    have hcomp : (ψ g).comp (eCLE : F →L[ℝ] E) = innerSL ℝ g := by ext v; simp [ψ, eCLE]
    have he_symm : eCLE.symm X = e.symm X := rfl
    have hg' : (ψ g).comp (eCLE : F →L[ℝ] E) ∈
        VariationalAnalysis.limitingSubdiff (Φ ∘ e) (eCLE.symm X) := by
      rwa [hcomp, he_symm]
    have hmem := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv eCLE).mp hg'
    rw [eCLE.apply_symm_apply X] at hmem
    change ψ g ∈ VariationalAnalysis.limitingSubdiff Φ X
    exact hmem
  · intro hξ
    have hξ' : ξ ∈ VariationalAnalysis.limitingSubdiff Φ (eCLE (eCLE.symm X)) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hξ
    have hmem := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv eCLE).mpr hξ'
    let g : F := (InnerProductSpace.toDual ℝ F).symm (ξ.comp (eCLE : F →L[ℝ] E))
    have hg_eq : innerSL ℝ g = ξ.comp (eCLE : F →L[ℝ] E) := by
      have h := (InnerProductSpace.toDual ℝ F).apply_symm_apply (ξ.comp (eCLE : F →L[ℝ] E))
      ext v; exact congrArg (· v) h
    have he_symm : e.symm X = eCLE.symm X := rfl
    refine ⟨g, ?_, ?_⟩
    · rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hg_eq, he_symm]
      exact hmem
    · ext v; simp [hg_eq, eCLE]

private lemma limitingSubdiff_bridge_mat {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) (X : Matrix (Fin n) (Fin r) ℝ) :
    (Metric.infDist 0 (VariationalAnalysis.limitingSubdiff Φ X) =
      Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
        (VariationalAnalysis.innerLimitingSubdiff Φ X)) ∧
    ((VariationalAnalysis.limitingSubdiff Φ X).Nonempty ↔
      (VariationalAnalysis.innerLimitingSubdiff Φ X).Nonempty) := by
  have hvia :
      (Metric.infDist 0 (VariationalAnalysis.limitingSubdiff Φ X) =
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n × Fin r))
          (VariationalAnalysis.innerLimitingSubdiff (Φ ∘ euclMatLIE n r)
            ((euclMatLIE n r).symm X))) ∧
      ((VariationalAnalysis.limitingSubdiff Φ X).Nonempty ↔
        (VariationalAnalysis.innerLimitingSubdiff (Φ ∘ euclMatLIE n r)
          ((euclMatLIE n r).symm X)).Nonempty) := by
    let _ : SeminormedAddCommGroup (Matrix (Fin n) (Fin r) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (Fin n) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
    let _ : Module ℝ (Matrix (Fin n) (Fin r) ℝ) := Matrix.frobeniusNormedSpace.toModule
    let eNorm : EuclideanSpace ℝ (Fin n × Fin r) ≃ₗᵢ[ℝ] Matrix (Fin n) (Fin r) ℝ :=
      { toFun := fun u ↦ Matrix.of fun i j ↦ u.ofLp (i, j)
        invFun := fun A ↦ WithLp.toLp 2 fun q ↦ A q.1 q.2
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := (euclMatLIE n r).norm_map' }
    obtain ⟨hiso, hzero, himg⟩ := limitingSubdiff_image_via_lie eNorm Φ X
    have heq_fn : Φ ∘ ⇑eNorm = Φ ∘ ⇑(euclMatLIE n r) := rfl
    have heq_pt : eNorm.symm X = (euclMatLIE n r).symm X := rfl
    exact ⟨by rw [← himg, ← hzero, Metric.infDist_image hiso, heq_fn, heq_pt],
      by rw [← himg, Set.image_nonempty, heq_fn, heq_pt]⟩
  have himg : (euclMatLIE n r).symm '' VariationalAnalysis.innerLimitingSubdiff Φ X =
      VariationalAnalysis.innerLimitingSubdiff (Φ ∘ euclMatLIE n r)
        ((euclMatLIE n r).symm X) := by
    ext u; simp only [Set.mem_image]
    refine ⟨fun ⟨G, hG, hEq⟩ ↦ hEq ▸ (innerLimitingSubdiff_comp_euclMatLIE_iff Φ X G).mp hG,
      fun hu ↦ ⟨euclMatLIE n r u, ?_, (euclMatLIE n r).symm_apply_apply u⟩⟩
    rw [innerLimitingSubdiff_comp_euclMatLIE_iff]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hu
  refine ⟨hvia.1.trans ?_, hvia.2.trans ?_⟩
  · have hzero : (euclMatLIE n r).symm (0 : Matrix (Fin n) (Fin r) ℝ) = 0 := map_zero _
    rw [← himg, ← hzero, Metric.infDist_image (euclMatLIE n r).symm.isometry]
  · rw [← himg, Set.image_nonempty]

/-- Frobenius-norm `Metric.infDist` in `innerLimitingSubdiff Φ X` equals operator-norm
`Metric.infDist` in `VariationalAnalysis.limitingSubdiff Φ X`, because Riesz identification
with `EuclideanSpace` gives a linear isometry onto the continuous dual. -/
theorem infDist_zero_limitingSubdiff_eq_innerLimitingSubdiff {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) (X : Matrix (Fin n) (Fin r) ℝ) :
    Metric.infDist 0 (VariationalAnalysis.limitingSubdiff Φ X) =
      Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
        (VariationalAnalysis.innerLimitingSubdiff Φ X) :=
  (limitingSubdiff_bridge_mat Φ X).1

private lemma nonempty_limitingSubdiff_iff_innerLimitingSubdiff {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) (X : Matrix (Fin n) (Fin r) ℝ) :
    (VariationalAnalysis.limitingSubdiff Φ X).Nonempty ↔
      (VariationalAnalysis.innerLimitingSubdiff Φ X).Nonempty :=
  (limitingSubdiff_bridge_mat Φ X).2

/-- Tangent-projection residual bound on the Stiefel manifold
(`iclr2026_conference.tex:1693–1703`, Lemma 7.7
`lemma:subg:bound`): for any $X \in \mathrm{St}(n, r)$ and any $\Phi$,
$\mathrm{dist}(0, \partial \Phi(X) + \mathcal{N}_{\mathcal{M}}(X)) \le
\mathrm{dist}(0, \partial_{\mathcal{M}} \Phi(X))$. -/
theorem infDist_zero_innerLimitingSubdiff_add_normal_le {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
        (VariationalAnalysis.innerLimitingSubdiff Φ X +
          (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ))) ≤
      Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ) (riemSubdiff Φ X) := by
  by_cases hne : (VariationalAnalysis.innerLimitingSubdiff Φ X).Nonempty
  · have hne_riem : (riemSubdiff Φ X).Nonempty := by
      obtain ⟨G, hG⟩ := hne
      refine ⟨Matrix.stiefelCanonicalGrad X G, ?_⟩
      rw [riemSubdiff_def]
      exact ⟨G, hG, rfl⟩
    rw [Metric.le_infDist hne_riem]
    intro Y hY
    rw [riemSubdiff_def] at hY
    rcases hY with ⟨G, hG, rfl⟩
    rw [dist_zero_left]
    have htan_mem : Matrix.stiefelTangentProj X G ∈
        VariationalAnalysis.innerLimitingSubdiff Φ X +
          (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ)) := by
      refine ⟨G, hG, -(G - Matrix.stiefelTangentProj X G),
        (Matrix.stiefelNormalSubspace X).neg_mem
          (Matrix.sub_stiefelTangentProj_mem_stiefelNormalSubspace X G), ?_⟩
      abel_nf
    calc Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
          (VariationalAnalysis.innerLimitingSubdiff Φ X +
            (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ)))
        ≤ dist 0 (Matrix.stiefelTangentProj X G) := Metric.infDist_le_dist_of_mem htan_mem
      _ = ‖Matrix.stiefelTangentProj X G‖ := dist_zero_left _
      _ ≤ ‖Matrix.stiefelCanonicalGrad X G‖ :=
          Matrix.norm_stiefelTangentProj_le_norm_stiefelCanonicalGrad hX G
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsum_empty : VariationalAnalysis.innerLimitingSubdiff Φ X +
        (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ)) = ∅ := by
      rw [hne, Set.empty_add]
    have hriem_empty : riemSubdiff Φ X = ∅ := by
      rw [riemSubdiff_def, hne, Set.image_empty]
    simp [hsum_empty, hriem_empty]

private lemma add_mem_innerFrechetSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ ψ : H → EReal} {x g₁ g₂ : H}
    (hφ : ∀ z, φ z ≠ ⊥) (hψ : ∀ z, ψ z ≠ ⊥)
    (h₁ : g₁ ∈ VariationalAnalysis.innerFrechetSubdiff φ x)
    (h₂ : g₂ ∈ VariationalAnalysis.innerFrechetSubdiff ψ x) :
    g₁ + g₂ ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ φ z + ψ z) x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff] at h₁ h₂ ⊢
  have hsum_sl : innerSL ℝ (g₁ + g₂) = innerSL ℝ g₁ + innerSL ℝ g₂ := map_add _ g₁ g₂
  rw [hsum_sl]
  exact VariationalAnalysis.add_mem_frechetSubdiff hφ hψ h₁ h₂

private lemma charIndicator_comp_eq {α β : Type*} (e : α → β) (S : Set β) :
    VariationalAnalysis.charIndicator S ∘ e = VariationalAnalysis.charIndicator (e ⁻¹' S) := by
  ext x
  by_cases hx : e x ∈ S
  · simp [VariationalAnalysis.charIndicator_of_mem hx,
      VariationalAnalysis.charIndicator_of_mem (Set.mem_preimage.mpr hx)]
  · simp [VariationalAnalysis.charIndicator_of_notMem hx,
      VariationalAnalysis.charIndicator_of_notMem (mt Set.mem_preimage.mp hx)]

/-- Under subdifferential regularity of `rowSepPenalty hRow` at $X \in \mathrm{St}(n, r)$,
$\partial F(X) + \mathcal{N}_{\mathcal{M}}(X) \subseteq \partial F^\circ(X)$. -/
theorem innerLimitingSubdiff_add_normal_subset_stiefelCompositeObj {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hreg : VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X ⊆
      VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty hRow) X) :
    VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X +
        (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ)) ⊆
      VariationalAnalysis.innerLimitingSubdiff (stiefelCompositeObj f hRow) X := by
  rintro _ ⟨G, hG, N, hN, rfl⟩
  have hG_frech : G ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f hRow) X := by
    rw [mem_innerFrechetSubdiff_compositeObj_iff hf hRow X G]
    exact hreg ((mem_innerLimitingSubdiff_compositeObj_iff hf hRow X G).mp hG)
  have hN_frech : N ∈ VariationalAnalysis.innerFrechetSubdiff
      (VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin n) (Fin r))) X := by
    rw [← innerFrechetNormalCone_stiefelMatrixSet hX,
      innerFrechetNormalCone_comp_euclMatLIE_iff] at hN
    rw [innerFrechetSubdiff_comp_euclMatLIE_iff]
    have hcomp :
        VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin n) (Fin r)) ∘
            euclMatLIE n r =
          VariationalAnalysis.charIndicator
            (euclMatLIE n r ⁻¹' Matrix.stiefelMatrixSet (Fin n) (Fin r)) :=
      charIndicator_comp_eq _ _
    rw [hcomp, VariationalAnalysis.mem_innerFrechetSubdiff_iff,
      VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone]
    exact VariationalAnalysis.mem_innerFrechetNormalCone_iff.mp hN
  apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
  have hF_bot : ∀ Z, compositeObj f hRow Z ≠ ⊥ := fun Z ↦ by
    rw [compositeObj_def]
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, rowSepPenalty_ne_bot hbot Z⟩
  have hI_bot : ∀ Z,
      VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin n) (Fin r)) Z ≠ ⊥ :=
    fun Z ↦ VariationalAnalysis.charIndicator_ne_bot _ Z
  have hadd := add_mem_innerFrechetSubdiff hF_bot hI_bot hG_frech hN_frech
  have hfn : (fun z ↦ compositeObj f hRow z +
      VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin n) (Fin r)) z) =
      stiefelCompositeObj f hRow := funext fun z ↦ (stiefelCompositeObj_def f hRow z).symm
  rwa [hfn] at hadd

/-- **Repaired Lemma 7.7 (`lemma:subg:bound`,
`iclr2026_conference.tex:1683–1709`)**:
for any $X \in \mathrm{St}(n, r)$, `SmoothBlockMajorization`, and subdifferential regularity of
`rowSepPenalty hRow` at $X$ (in particular for `l0RowPenalty`, `l1RowPenalty`, and
`nonnegRowIndicator`), whenever `riemSubdiff (compositeObj f hRow) X` is nonempty,
$\mathrm{dist}(0, \partial F^\circ(X)) \le \mathrm{dist}(0, \partial_{\mathcal{M}} F(X))$. -/
theorem infDist_zero_limitingSubdiff_stiefelCompositeObj_le {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hreg : VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X ⊆
      VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty hRow) X)
    (hne : (VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X).Nonempty) :
    Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X) ≤
      Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ) (riemSubdiff (compositeObj f hRow) X) := by
  obtain ⟨Hmat, hHmat⟩ := hne
  have hG_mem : gradf X + Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X :=
    (mem_innerLimitingSubdiff_compositeObj_iff hf hRow X (gradf X + Hmat)).mpr
      (by simpa only [add_sub_cancel_left] using hHmat)
  have hsum_ne : (VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X +
      (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ))).Nonempty :=
    ⟨gradf X + Hmat + 0, gradf X + Hmat, hG_mem, 0, (Matrix.stiefelNormalSubspace X).zero_mem, rfl⟩
  have hsub := innerLimitingSubdiff_add_normal_subset_stiefelCompositeObj hf hbot hX hreg
  have hle_sum : Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
      (VariationalAnalysis.innerLimitingSubdiff (stiefelCompositeObj f hRow) X) ≤
      Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
        (VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X +
          (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ))) :=
    Metric.infDist_le_infDist_of_subset hsub hsum_ne
  rw [infDist_zero_limitingSubdiff_eq_innerLimitingSubdiff]
  exact hle_sum.trans (infDist_zero_innerLimitingSubdiff_add_normal_le (compositeObj f hRow) hX)

private lemma innerFrechetSubdiff_eq_of_eventuallyEq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ψ₁ ψ₂ : H → EReal} {u : H} (h : ψ₁ =ᶠ[𝓝 u] ψ₂) :
    VariationalAnalysis.innerFrechetSubdiff ψ₁ u =
      VariationalAnalysis.innerFrechetSubdiff ψ₂ u := by
  ext G
  simp only [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_iff, h.eq_of_nhds]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun ε _ ↦ Filter.eventually_congr ?_
  filter_upwards [h] with y hy; rw [hy]

private lemma mem_innerFrechetSubdiff_linear_add_charIndicator_stiefel
    {v : Matrix (Fin 2) (Fin 1) ℝ} {c₀ : ℝ} {U D : Matrix (Fin 2) (Fin 1) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) :
    D ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun Y : Matrix (Fin 2) (Fin 1) ℝ ↦
          ((⟪v, Y⟫_ℝ + c₀ : ℝ) : EReal) +
            VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) Y) U ↔
      D - v ∈ Matrix.stiefelNormalSubspace U := by
  let e := euclMatLIE 2 1
  let ev : EuclideanSpace ℝ (Fin 2 × Fin 1) := e.symm v
  have hlin : ∀ u : EuclideanSpace ℝ (Fin 2 × Fin 1), ⟪v, e u⟫_ℝ + c₀ = innerSL ℝ ev u + c₀ := by
    intro u
    rw [innerSL_apply_apply, show v = e ev by simp [ev], euclMatLIE_inner_eq]
  have hg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ innerSL ℝ ev u + c₀)
      (innerSL ℝ ev) (e.symm U) :=
    (innerSL ℝ ev).hasFDerivAt.add_const c₀
  have hcomp :
      (fun Y : Matrix (Fin 2) (Fin 1) ℝ ↦
        ((⟪v, Y⟫_ℝ + c₀ : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) Y) ∘ e =
      fun u : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦
        VariationalAnalysis.charIndicator
          (e ⁻¹' Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) u +
          ((innerSL ℝ ev u + c₀ : ℝ) : EReal) := by
    ext u
    change ((⟪v, e u⟫_ℝ + c₀ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) (e u) = _
    rw [add_comm, hlin u, ← congrFun (charIndicator_comp_eq e _) u]; rfl
  rw [innerFrechetSubdiff_comp_euclMatLIE_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    hcomp, VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg]
  have hsub_sl : innerSL ℝ (e.symm D) - innerSL ℝ ev = innerSL ℝ (e.symm (D - v)) := by
    dsimp only [ev]; rw [← map_sub, ← map_sub]
  rw [hsub_sl,
    VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
    ← VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    ← innerFrechetNormalCone_comp_euclMatLIE_iff,
    innerFrechetNormalCone_stiefelMatrixSet hU, SetLike.mem_coe]

private lemma cappedL1_unit_circle_mem_stiefel (θ : ℝ) :
    (!![Real.cos θ; Real.sin θ] : Matrix (Fin 2) (Fin 1) ℝ) ∈
      Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, ← sq]
  exact Real.cos_sq_add_sin_sq θ

private lemma stiefel21_coord_sq_sum {U : Matrix (Fin 2) (Fin 1) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) :
    (U 0 0) ^ 2 + (U 1 0) ^ 2 = 1 := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hUtU 0) 0

private lemma norm_stiefel21_sub_normal_ge {U D : Matrix (Fin 2) (Fin 1) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1))
    (hnorm : D - !![(1 : ℝ); 0] ∈ Matrix.stiefelNormalSubspace U ∨
      D - !![(0 : ℝ); 1] ∈ Matrix.stiefelNormalSubspace U) :
    (min (U 0 0) (U 1 0) ≤ ‖D‖ ∧ (D - !![(1 : ℝ); 0] ∈ Matrix.stiefelNormalSubspace U →
      |U 1 0| ≤ ‖D‖)) ∧
      (D - !![(0 : ℝ); 1] ∈ Matrix.stiefelNormalSubspace U → |U 0 0| ≤ ‖D‖) := by
  have hsq_sum := stiefel21_coord_sq_sum hU
  have hD_sq : ‖D‖ ^ 2 = (D 0 0) ^ 2 + (D 1 0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
    simp [sq]
  have hcase0 : D - !![(1 : ℝ); 0] ∈ Matrix.stiefelNormalSubspace U → |U 1 0| ≤ ‖D‖ := by
    intro h0
    obtain ⟨S, _, hS⟩ := Matrix.mem_stiefelNormalSubspace_iff.mp h0
    have hD0 : D 0 0 = 1 + U 0 0 * S 0 0 := by
      have := congr_fun (congr_fun hS 0) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero] at this
      linarith
    have hD1 : D 1 0 = U 1 0 * S 0 0 := by
      have := congr_fun (congr_fun hS 1) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith
    refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq_abs, hD_sq, hD0, hD1]
    nlinarith [sq_nonneg (S 0 0 + U 0 0)]
  have hcase1 : D - !![(0 : ℝ); 1] ∈ Matrix.stiefelNormalSubspace U → |U 0 0| ≤ ‖D‖ := by
    intro h1
    obtain ⟨S, _, hS⟩ := Matrix.mem_stiefelNormalSubspace_iff.mp h1
    have hD0 : D 0 0 = U 0 0 * S 0 0 := by
      have := congr_fun (congr_fun hS 0) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero] at this
      linarith
    have hD1 : D 1 0 = 1 + U 1 0 * S 0 0 := by
      have := congr_fun (congr_fun hS 1) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith
    refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq_abs, hD_sq, hD0, hD1]
    nlinarith [sq_nonneg (S 0 0 + U 1 0)]
  refine ⟨⟨?_, hcase0⟩, hcase1⟩
  rcases hnorm with h0 | h1
  · exact (min_le_right _ _).trans ((le_abs_self _).trans (hcase0 h0))
  · exact (min_le_left _ _).trans ((le_abs_self _).trans (hcase1 h1))

private noncomputable def cappedL1C : ℝ := 1 / Real.sqrt 2

private noncomputable def cappedL1X₀ : Matrix (Fin 2) (Fin 1) ℝ := !![cappedL1C; cappedL1C]

private noncomputable def cappedL1HRow : (Fin 1 → ℝ) → EReal :=
  fun z ↦ ((min |z 0| cappedL1C : ℝ) : EReal)

private lemma cappedL1C_pos : 0 < cappedL1C := by
  dsimp [cappedL1C]; positivity

private lemma cappedL1C_sq : cappedL1C ^ 2 = 1 / 2 := by
  dsimp [cappedL1C]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma cappedL1C_eq_div : cappedL1C = Real.sqrt 2 / 2 := by
  dsimp [cappedL1C]
  rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, ← sq, Real.sq_sqrt (by norm_num)]

private lemma cappedL1C_gt_half : (1 / 2 : ℝ) < cappedL1C := by
  have hc_nn : 0 ≤ cappedL1C := cappedL1C_pos.le
  have hsq : (1 / 2 : ℝ) ^ 2 < cappedL1C ^ 2 := by rw [cappedL1C_sq]; norm_num
  nlinarith

private lemma cappedL1_smooth :
    SmoothBlockMajorization
      (fun _ : Matrix (Fin 2) (Fin 1) ℝ ↦ (0 : ℝ)) (fun _ ↦ 0) 0 1 :=
  { contDiff := contDiff_const
    continuous_gradf := continuous_const
    hasFDerivAt := fun X ↦ by
      have h0 : Matrix.frobeniusInnerCLM (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by ext Δ; simp
      rw [h0]; exact hasFDerivAt_const _ _
    symm := Matrix.isSymm_zero
    posSemidef := Matrix.PosSemidef.zero
    Lf_pos := one_pos
    spectralNorm_le := by simp
    block_majorize := fun k X B V ↦ by simp [weightedNormSq_def] }

private lemma cappedL1X₀_mem_stiefel :
    cappedL1X₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    cappedL1X₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.one_apply_eq]
  nlinarith [cappedL1C_sq]

private lemma cappedL1_zero_mem_rowInnerLimitingSubdiff :
    (0 : Fin 1 → ℝ) ∈ rowInnerLimitingSubdiff cappedL1HRow ![cappedL1C] := by
  rw [mem_rowInnerLimitingSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun m ↦
    WithLp.toLp 2 ![cappedL1C + 1 / ((m : ℝ) + 2)]
  have hval_u : ∀ m : ℕ, cappedL1HRow (u m).ofLp = (cappedL1C : EReal) := fun m ↦ by
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have hu0 : (u m).ofLp 0 = cappedL1C + 1 / ((m : ℝ) + 2) := rfl
    simp only [cappedL1HRow, hu0]
    rw [abs_of_pos (by linarith [cappedL1C_pos]), min_eq_right (by linarith)]
  have hu_frech : ∀ m : ℕ, (0 : EuclideanSpace ℝ (Fin 1)) ∈
      VariationalAnalysis.innerFrechetSubdiff
        (fun w : EuclideanSpace ℝ (Fin 1) ↦ cappedL1HRow w.ofLp) (u m) := fun m ↦ by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦
      ⟨1 / (2 * ((m : ℝ) + 2)), by positivity, fun y hy ↦ ?_⟩⟩
    have hy0 : |y.ofLp 0 - (cappedL1C + 1 / ((m : ℝ) + 2))| < 1 / (2 * ((m : ℝ) + 2)) := by
      have h := PiLp.norm_apply_le (y - u m) 0
      simpa [u] using h.trans_lt hy
    have hy0_gt : cappedL1C ≤ y.ofLp 0 := by
      have h1 : 1 / (2 * ((m : ℝ) + 2)) ≤ 1 / ((m : ℝ) + 2) := by
        have : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        field_simp; norm_num
      linarith [(abs_lt.mp hy0).1]
    have hhy : cappedL1HRow y.ofLp = (cappedL1C : EReal) := by
      simp only [cappedL1HRow]
      rw [abs_of_nonneg (cappedL1C_pos.le.trans hy0_gt), min_eq_right hy0_gt]
    rw [hval_u m, hhy, EReal.toReal_coe, inner_zero_left, add_zero, sub_eq_add_neg,
      EReal.coe_le_coe_iff]
    nlinarith [norm_nonneg (y - u m)]
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 (WithLp.toLp 2 ![cappedL1C])) := by
    have hcoord : Filter.Tendsto (fun m : ℕ ↦ cappedL1C + 1 / ((m : ℝ) + 2))
        Filter.atTop (𝓝 cappedL1C) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hpi : Filter.Tendsto (fun m : ℕ ↦ ![cappedL1C + 1 / ((m : ℝ) + 2)])
        Filter.atTop (𝓝 ![cappedL1C]) := by
      rw [tendsto_pi_nhds]
      intro j; fin_cases j; exact hcoord
    exact ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous
      |>.continuousAt.tendsto).comp hpi
  have hval_tend : Filter.Tendsto (fun m ↦ (cappedL1HRow (u m).ofLp).toReal) Filter.atTop
      (𝓝 (cappedL1HRow ![cappedL1C]).toReal) := by
    have hX0_val : cappedL1HRow ![cappedL1C] = (cappedL1C : EReal) := by
      simp only [cappedL1HRow, Matrix.cons_val_zero, abs_of_nonneg cappedL1C_pos.le, min_self]
    simp_rw [hval_u, hX0_val, EReal.toReal_coe]
    exact tendsto_const_nhds
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun _ ↦ 0, hu_frech, hu_tend,
    hval_tend, by simp⟩

private lemma cappedL1_zero_mem_riemSubdiff :
    (0 : Matrix (Fin 2) (Fin 1) ℝ) ∈
      riemSubdiff (compositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow) cappedL1X₀ := by
  have hlsc : LowerSemicontinuous cappedL1HRow := by
    have hcont : Continuous (fun z : Fin 1 → ℝ ↦ min |z 0| cappedL1C) :=
      ((continuous_apply 0).abs).min continuous_const
    exact ((EReal.continuous_coe_iff.mpr continuous_id).comp hcont).lowerSemicontinuous
  have hH_mem : (0 : Matrix (Fin 2) (Fin 1) ℝ) ∈
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty cappedL1HRow) cappedL1X₀ := by
    rw [mem_innerLimitingSubdiff_rowSepPenalty_iff hlsc (fun _ ↦ EReal.coe_ne_bot _)]
    intro i
    have hrow_eq : cappedL1X₀ i = ![cappedL1C] := by fin_cases i <;> ext j <;> fin_cases j <;> rfl
    have h0_row : (0 : Matrix (Fin 2) (Fin 1) ℝ) i = 0 := rfl
    rw [hrow_eq, h0_row]
    exact cappedL1_zero_mem_rowInnerLimitingSubdiff
  have hG0 : (0 : Matrix (Fin 2) (Fin 1) ℝ) ∈
      VariationalAnalysis.innerLimitingSubdiff
        (compositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow) cappedL1X₀ := by
    rw [mem_innerLimitingSubdiff_compositeObj_iff cappedL1_smooth cappedL1HRow cappedL1X₀ 0]
    simpa using hH_mem
  exact mem_riemSubdiff_iff.mpr ⟨0, hG0, by simp⟩

private lemma abs_matrix_entry_le_frobenius_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine (Finset.single_le_sum (f := fun l ↦ A i l * A i l)
    (fun l _ ↦ mul_self_nonneg _) (Finset.mem_univ j)).trans' (by rw [sq]) |>.trans ?_
  exact Finset.single_le_sum (f := fun k ↦ ∑ l : Fin n, A k l * A k l)
    (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _) (Finset.mem_univ i)

private lemma cappedL1_local_case0 {U : Matrix (Fin 2) (Fin 1) ℝ}
    (hU0_pos : 0 < U 0 0) (hU0_lt : U 0 0 < cappedL1C) (hU1_gt : cappedL1C < U 1 0) :
    stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow =ᶠ[𝓝 U]
      fun Y : Matrix (Fin 2) (Fin 1) ℝ ↦
        ((⟪(!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ), Y⟫_ℝ + cappedL1C : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) Y := by
  set ρ : ℝ := min (U 0 0) (min (cappedL1C - U 0 0) (U 1 0 - cappedL1C))
  have hρ_pos : 0 < ρ := lt_min hU0_pos (lt_min (by linarith) (by linarith))
  have hρ1 : ρ ≤ U 0 0 := min_le_left _ _
  have hρ2 : ρ ≤ cappedL1C - U 0 0 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ U 1 0 - cappedL1C := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [Metric.ball_mem_nhds U hρ_pos] with Y hY
  rw [Metric.mem_ball, dist_eq_norm] at hY
  have hY0_diff : |Y 0 0 - U 0 0| < ρ :=
    (abs_matrix_entry_le_frobenius_norm (Y - U) 0 0).trans_lt hY
  have hY1_diff : |Y 1 0 - U 1 0| < ρ :=
    (abs_matrix_entry_le_frobenius_norm (Y - U) 1 0).trans_lt hY
  have hY0_pos : 0 ≤ Y 0 0 := by linarith [(abs_lt.mp hY0_diff).1]
  have hY0_le : Y 0 0 ≤ cappedL1C := by linarith [(abs_lt.mp hY0_diff).2]
  have hY1_ge : cappedL1C ≤ Y 1 0 := by linarith [(abs_lt.mp hY1_diff).1]
  have hrow0 : cappedL1HRow (Y 0) = (Y 0 0 : EReal) := by
    simp only [cappedL1HRow, abs_of_nonneg hY0_pos, min_eq_left hY0_le]
  have hrow1 : cappedL1HRow (Y 1) = (cappedL1C : EReal) := by
    simp only [cappedL1HRow, abs_of_nonneg (cappedL1C_pos.le.trans hY1_ge), min_eq_right hY1_ge]
  have hinner : ⟪(!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ), Y⟫_ℝ = Y 0 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]; simp
  rw [stiefelCompositeObj_def, compositeObj_def, rowSepPenalty_def, Fin.sum_univ_two,
    hrow0, hrow1, hinner]
  simp only [EReal.coe_zero, zero_add, ← EReal.coe_add]

private lemma cappedL1_local_case1 {U : Matrix (Fin 2) (Fin 1) ℝ}
    (hU0_gt : cappedL1C < U 0 0) (hU1_pos : 0 < U 1 0) (hU1_lt : U 1 0 < cappedL1C) :
    stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow =ᶠ[𝓝 U]
      fun Y : Matrix (Fin 2) (Fin 1) ℝ ↦
        ((⟪(!![(0 : ℝ); 1] : Matrix (Fin 2) (Fin 1) ℝ), Y⟫_ℝ + cappedL1C : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) Y := by
  set ρ : ℝ := min (U 1 0) (min (cappedL1C - U 1 0) (U 0 0 - cappedL1C))
  have hρ_pos : 0 < ρ := lt_min hU1_pos (lt_min (by linarith) (by linarith))
  have hρ1 : ρ ≤ U 1 0 := min_le_left _ _
  have hρ2 : ρ ≤ cappedL1C - U 1 0 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ U 0 0 - cappedL1C := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [Metric.ball_mem_nhds U hρ_pos] with Y hY
  rw [Metric.mem_ball, dist_eq_norm] at hY
  have hY0_diff : |Y 0 0 - U 0 0| < ρ :=
    (abs_matrix_entry_le_frobenius_norm (Y - U) 0 0).trans_lt hY
  have hY1_diff : |Y 1 0 - U 1 0| < ρ :=
    (abs_matrix_entry_le_frobenius_norm (Y - U) 1 0).trans_lt hY
  have hY1_pos : 0 ≤ Y 1 0 := by linarith [(abs_lt.mp hY1_diff).1]
  have hY1_le : Y 1 0 ≤ cappedL1C := by linarith [(abs_lt.mp hY1_diff).2]
  have hY0_ge : cappedL1C ≤ Y 0 0 := by linarith [(abs_lt.mp hY0_diff).1]
  have hrow0 : cappedL1HRow (Y 0) = (cappedL1C : EReal) := by
    simp only [cappedL1HRow, abs_of_nonneg (cappedL1C_pos.le.trans hY0_ge), min_eq_right hY0_ge]
  have hrow1 : cappedL1HRow (Y 1) = (Y 1 0 : EReal) := by
    simp only [cappedL1HRow, abs_of_nonneg hY1_pos, min_eq_left hY1_le]
  have hinner : ⟪(!![(0 : ℝ); 1] : Matrix (Fin 2) (Fin 1) ℝ), Y⟫_ℝ = Y 1 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]; simp
  rw [stiefelCompositeObj_def, compositeObj_def, rowSepPenalty_def, Fin.sum_univ_two,
    hrow0, hrow1, hinner]
  simp only [EReal.coe_zero, zero_add, ← EReal.coe_add, add_comm cappedL1C (Y 1 0)]

private lemma cappedL1_stiefelObj_at_X₀ :
    stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow cappedL1X₀ =
      ((cappedL1C + cappedL1C : ℝ) : EReal) := by
  rw [stiefelCompositeObj_of_mem _ cappedL1HRow cappedL1X₀_mem_stiefel,
    compositeObj_def, rowSepPenalty_def, Fin.sum_univ_two]
  have h0 : cappedL1HRow (cappedL1X₀ 0) = (cappedL1C : EReal) := by
    simp [cappedL1HRow, cappedL1X₀, abs_of_nonneg cappedL1C_pos.le]
  have h1 : cappedL1HRow (cappedL1X₀ 1) = (cappedL1C : EReal) := by
    simp [cappedL1HRow, cappedL1X₀, abs_of_nonneg cappedL1C_pos.le]
  rw [h0, h1, ← EReal.coe_add, EReal.coe_zero, zero_add]

private lemma cappedL1_innerLimiting_nonempty :
    (VariationalAnalysis.innerLimitingSubdiff
      (stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow) cappedL1X₀).Nonempty := by
  let θ : ℕ → ℝ := fun m ↦ Real.pi / 4 + Real.pi / (4 * ((m : ℝ) + 2))
  let u : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun m ↦ !![Real.cos (θ m); Real.sin (θ m)]
  let d : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun m ↦ !![(1 : ℝ); 0] - (u m 0 0) • u m
  have hθ_tend : Filter.Tendsto θ Filter.atTop (𝓝 (Real.pi / 4)) := by
    have hdiv : Filter.Tendsto (fun m : ℕ ↦ Real.pi / (4 * ((m : ℝ) + 2)))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num))
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hcos_tend : Filter.Tendsto (fun m ↦ u m 0 0) Filter.atTop (𝓝 cappedL1C) := by
    have hc : Filter.Tendsto (fun m ↦ Real.cos (θ m)) Filter.atTop (𝓝 (Real.cos (Real.pi / 4))) :=
      Real.continuous_cos.continuousAt.tendsto.comp hθ_tend
    simpa [u, cappedL1C_eq_div, Real.cos_pi_div_four] using hc
  have hsin_tend : Filter.Tendsto (fun m ↦ u m 1 0) Filter.atTop (𝓝 cappedL1C) := by
    have hs : Filter.Tendsto (fun m ↦ Real.sin (θ m)) Filter.atTop (𝓝 (Real.sin (Real.pi / 4))) :=
      Real.continuous_sin.continuousAt.tendsto.comp hθ_tend
    simpa [u, cappedL1C_eq_div, Real.sin_pi_div_four] using hs
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 cappedL1X₀) := by
    have hcont : Continuous (Matrix.of : (Fin 2 → Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ) :=
      continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    refine hcont.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
    fin_cases j; fin_cases i
    · exact hcos_tend
    · exact hsin_tend
  have hd_tend : Filter.Tendsto d Filter.atTop (𝓝 (!![(1 : ℝ); 0] - cappedL1C • cappedL1X₀)) :=
    tendsto_const_nhds.sub (hcos_tend.smul hu_tend)
  have hu_mem : ∀ m : ℕ, u m ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := fun m ↦
    cappedL1_unit_circle_mem_stiefel (θ m)
  have hθ_bounds : ∀ m : ℕ, Real.pi / 4 < θ m ∧ θ m < Real.pi / 2 := fun m ↦ by
    have hpos : (0 : ℝ) < Real.pi / (4 * ((m : ℝ) + 2)) :=
      div_pos Real.pi_pos (by positivity)
    have hlt_pi4 : Real.pi / (4 * ((m : ℝ) + 2)) < Real.pi / 4 := by
      rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
      linarith
    exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hu_ineq : ∀ m : ℕ, 0 < u m 0 0 ∧ u m 0 0 < cappedL1C ∧ cappedL1C < u m 1 0 := fun m ↦ by
    obtain ⟨hgt, hlt⟩ := hθ_bounds m
    have hcos_pos : 0 < Real.cos (θ m) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hcos_lt : Real.cos (θ m) < cappedL1C := by
      rw [cappedL1C_eq_div, ← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hgt
    have hsin_gt : cappedL1C < Real.sin (θ m) := by
      rw [cappedL1C_eq_div, ← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hlt.le⟩ hgt
    exact ⟨hcos_pos, hcos_lt, hsin_gt⟩
  have hd_frech : ∀ m : ℕ, d m ∈
      VariationalAnalysis.innerFrechetSubdiff
        (stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow) (u m) := fun m ↦ by
    obtain ⟨h0, h1, h2⟩ := hu_ineq m
    rw [innerFrechetSubdiff_eq_of_eventuallyEq (cappedL1_local_case0 h0 h1 h2),
      mem_innerFrechetSubdiff_linear_add_charIndicator_stiefel (hu_mem m),
      Matrix.mem_stiefelNormalSubspace_iff]
    refine ⟨!![-(u m 0 0)], ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply]; ring
  have hval_u : ∀ m : ℕ,
      (stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow (u m)).toReal =
        u m 0 0 + cappedL1C := fun m ↦ by
    obtain ⟨h0, h1, h2⟩ := hu_ineq m
    rw [(cappedL1_local_case0 h0 h1 h2).eq_of_nhds,
      VariationalAnalysis.charIndicator_of_mem (hu_mem m), add_zero]
    have hinner : ⟪(!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ), u m⟫_ℝ = u m 0 0 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]; simp
    rw [hinner, EReal.toReal_coe]
  have hval_tend : Filter.Tendsto
      (fun m ↦ (stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow (u m)).toReal)
      Filter.atTop (𝓝 (stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow cappedL1X₀).toReal) := by
    simp_rw [hval_u, cappedL1_stiefelObj_at_X₀, EReal.toReal_coe]
    exact hcos_tend.add tendsto_const_nhds
  refine ⟨!![(1 : ℝ); 0] - cappedL1C • cappedL1X₀, ?_⟩
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  exact ⟨cappedL1_stiefelObj_at_X₀ ▸ EReal.coe_ne_bot _,
    cappedL1_stiefelObj_at_X₀ ▸ EReal.coe_ne_top _, u, d, hd_frech, hu_tend, hval_tend, hd_tend⟩

private lemma cappedL1_innerFrechet_empty :
    VariationalAnalysis.innerFrechetSubdiff
      (stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow) cappedL1X₀ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro D hD
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hD
  obtain ⟨_, _, hpos⟩ := hD
  obtain ⟨δ, hδ_pos, hδ⟩ := hpos (cappedL1C / 4) (div_pos cappedL1C_pos (by norm_num))
  set M : ℝ := |1 - (D 0 0 + D 1 0)| + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set t : ℝ := min (1 / 2 : ℝ) (min (Real.pi / 8) (min (δ / 2) (1 / (4 * M))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (div_pos Real.pi_pos (by norm_num))
    (lt_min (half_pos hδ_pos) (div_pos one_pos (mul_pos (by norm_num) hM_pos))))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_pi8 : t ≤ Real.pi / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_lt_pi4 : t < Real.pi / 4 := lt_of_le_of_lt ht_le_pi8 (by linarith [Real.pi_pos])
  let Yp : Matrix (Fin 2) (Fin 1) ℝ := !![Real.cos (Real.pi / 4 + t); Real.sin (Real.pi / 4 + t)]
  let Ym : Matrix (Fin 2) (Fin 1) ℝ := !![Real.cos (Real.pi / 4 - t); Real.sin (Real.pi / 4 - t)]
  have hYp_mem : Yp ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := cappedL1_unit_circle_mem_stiefel _
  have hYm_mem : Ym ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := cappedL1_unit_circle_mem_stiefel _
  have hcos_p : Real.cos (Real.pi / 4 + t) = cappedL1C * Real.cos t - cappedL1C * Real.sin t := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four, ← cappedL1C_eq_div]
  have hsin_p : Real.sin (Real.pi / 4 + t) = cappedL1C * Real.cos t + cappedL1C * Real.sin t := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, ← cappedL1C_eq_div]
  have hcos_m : Real.cos (Real.pi / 4 - t) = cappedL1C * Real.cos t + cappedL1C * Real.sin t := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, ← cappedL1C_eq_div]
  have hsin_m : Real.sin (Real.pi / 4 - t) = cappedL1C * Real.cos t - cappedL1C * Real.sin t := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, ← cappedL1C_eq_div]
  have h1mc_le : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    have hsin_le : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by positivity)
    have hsin_nn : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hcos2 : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul' (t / 2)
      have h2 := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      linarith
    rw [hcos2]
    nlinarith [(sq_le_sq₀ hsin_nn (by positivity)).mpr hsin_le]
  have hYp_norm : ‖Yp - cappedL1X₀‖ ≤ t := by
    refine (sq_le_sq₀ (norm_nonneg _) ht_pos.le).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
    simp only [← sq, Fin.sum_univ_one, Matrix.sub_apply, Yp, cappedL1X₀, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hcos_p, hsin_p]
    have hid : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    nlinarith [cappedL1C_sq, h1mc_le]
  have hYm_norm : ‖Ym - cappedL1X₀‖ ≤ t := by
    refine (sq_le_sq₀ (norm_nonneg _) ht_pos.le).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
    simp only [← sq, Fin.sum_univ_one, Matrix.sub_apply, Ym, cappedL1X₀, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hcos_m, hsin_m]
    have hid : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    nlinarith [cappedL1C_sq, h1mc_le]
  have ht_lt_δ : t < δ :=
    lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith)
  have hp_step := hδ Yp (hYp_norm.trans_lt ht_lt_δ)
  have hm_step := hδ Ym (hYm_norm.trans_lt ht_lt_δ)
  have hYp_ineq : 0 ≤ Yp 0 0 ∧ Yp 0 0 ≤ cappedL1C ∧ cappedL1C ≤ Yp 1 0 := by
    have hlt2 : Real.pi / 4 + t < Real.pi / 2 := by linarith
    have hc1 : 0 < Real.cos (Real.pi / 4 + t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt2⟩
    have hc2 : Real.cos (Real.pi / 4 + t) < cappedL1C := by
      rw [cappedL1C_eq_div, ← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hs : cappedL1C < Real.sin (Real.pi / 4 + t) := by
      rw [cappedL1C_eq_div, ← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hlt2.le⟩ (by linarith)
    exact ⟨hc1.le, hc2.le, hs.le⟩
  have hYm_ineq : 0 ≤ Ym 1 0 ∧ Ym 1 0 ≤ cappedL1C ∧ cappedL1C ≤ Ym 0 0 := by
    have hpos1 : 0 < Real.pi / 4 - t := by linarith
    have hs1 : 0 < Real.sin (Real.pi / 4 - t) :=
      Real.sin_pos_of_pos_of_lt_pi hpos1 (by linarith [Real.pi_pos])
    have hs2 : Real.sin (Real.pi / 4 - t) < cappedL1C := by
      rw [cappedL1C_eq_div, ← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hc1 : cappedL1C < Real.cos (Real.pi / 4 - t) := by
      rw [cappedL1C_eq_div, ← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos ⟨hpos1.le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
    exact ⟨hs1.le, hs2.le, hc1.le⟩
  have hval_Yp : stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow Yp =
      ((cappedL1C * Real.cos t - cappedL1C * Real.sin t + cappedL1C : ℝ) : EReal) := by
    rw [stiefelCompositeObj_of_mem _ cappedL1HRow hYp_mem, compositeObj_def, rowSepPenalty_def,
      Fin.sum_univ_two]
    have h0 : cappedL1HRow (Yp 0) = (Yp 0 0 : EReal) := by
      simp only [cappedL1HRow, abs_of_nonneg hYp_ineq.1, min_eq_left hYp_ineq.2.1]
    have h1 : cappedL1HRow (Yp 1) = (cappedL1C : EReal) := by
      simp only [cappedL1HRow, abs_of_nonneg (cappedL1C_pos.le.trans hYp_ineq.2.2),
        min_eq_right hYp_ineq.2.2]
    rw [h0, h1, ← EReal.coe_add]
    simp [Yp, hcos_p]
  have hval_Ym : stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow Ym =
      ((cappedL1C + (cappedL1C * Real.cos t - cappedL1C * Real.sin t) : ℝ) : EReal) := by
    rw [stiefelCompositeObj_of_mem _ cappedL1HRow hYm_mem, compositeObj_def, rowSepPenalty_def,
      Fin.sum_univ_two]
    have h0 : cappedL1HRow (Ym 0) = (cappedL1C : EReal) := by
      simp only [cappedL1HRow, abs_of_nonneg (cappedL1C_pos.le.trans hYm_ineq.2.2),
        min_eq_right hYm_ineq.2.2]
    have h1 : cappedL1HRow (Ym 1) = (Ym 1 0 : EReal) := by
      simp only [cappedL1HRow, abs_of_nonneg hYm_ineq.1, min_eq_left hYm_ineq.2.1]
    rw [h0, h1, ← EReal.coe_add]
    simp [Ym, hsin_m]
  rw [cappedL1_stiefelObj_at_X₀, EReal.toReal_coe, hval_Yp, EReal.coe_le_coe_iff] at hp_step
  rw [cappedL1_stiefelObj_at_X₀, EReal.toReal_coe, hval_Ym, EReal.coe_le_coe_iff] at hm_step
  have hsum_inner : ⟪D, Yp - cappedL1X₀⟫_ℝ + ⟪D, Ym - cappedL1X₀⟫_ℝ =
      2 * cappedL1C * (D 0 0 + D 1 0) * (Real.cos t - 1) := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, Yp, Ym, cappedL1X₀, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hcos_p, hsin_p, hcos_m, hsin_m]
    ring
  have hcomb : 2 * cappedL1C * Real.sin t ≤
      2 * cappedL1C * ((D 0 0 + D 1 0) - 1) * (1 - Real.cos t) +
        (cappedL1C / 4) * (‖Yp - cappedL1X₀‖ + ‖Ym - cappedL1X₀‖) := by
    have halg : 2 * cappedL1C * ((D 0 0 + D 1 0) - 1) * (1 - Real.cos t) =
        -(2 * cappedL1C * (1 - Real.cos t)) -
          2 * cappedL1C * (D 0 0 + D 1 0) * (Real.cos t - 1) := by ring
    have hdist_mul : (cappedL1C / 4) * (‖Yp - cappedL1X₀‖ + ‖Ym - cappedL1X₀‖) =
        cappedL1C / 4 * ‖Yp - cappedL1X₀‖ + cappedL1C / 4 * ‖Ym - cappedL1X₀‖ := by ring
    have hsin_mul : 2 * (cappedL1C * Real.sin t) = 2 * cappedL1C * Real.sin t := by ring
    have h2c :
        2 * cappedL1C - 2 * (cappedL1C * Real.cos t) = 2 * cappedL1C * (1 - Real.cos t) := by
      ring
    linarith [hp_step, hm_step, hsum_inner, halg, hdist_mul, h2c, hsin_mul]
  have hsin_lb : t / 2 ≤ Real.sin t := by
    have hgt := Real.sin_gt_sub_cube ht_pos
    have hcube : t ^ 3 / 6 ≤ t / 2 := by nlinarith
    linarith
  have hc_nn : 0 ≤ cappedL1C := cappedL1C_pos.le
  have hrhs_1 : 2 * cappedL1C * ((D 0 0 + D 1 0) - 1) * (1 - Real.cos t) ≤
      cappedL1C * |1 - (D 0 0 + D 1 0)| * t ^ 2 := by
    have hcos_nn : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
    have habs : (D 0 0 + D 1 0) - 1 ≤ |1 - (D 0 0 + D 1 0)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    calc 2 * cappedL1C * ((D 0 0 + D 1 0) - 1) * (1 - Real.cos t)
        ≤ 2 * cappedL1C * |1 - (D 0 0 + D 1 0)| * (1 - Real.cos t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left habs (by linarith)) hcos_nn
      _ ≤ 2 * cappedL1C * |1 - (D 0 0 + D 1 0)| * (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h1mc_le (by positivity)
      _ = cappedL1C * |1 - (D 0 0 + D 1 0)| * t ^ 2 := by ring
  have htM : |1 - (D 0 0 + D 1 0)| * t ≤ 1 / 4 := by
    have ht_le : t ≤ 1 / (4 * M) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : M * t ≤ 1 / 4 := by
      calc M * t ≤ M * (1 / (4 * M)) := mul_le_mul_of_nonneg_left ht_le hM_pos.le
        _ = 1 / 4 := by field_simp [hM_pos.ne']
    have hle_M : |1 - (D 0 0 + D 1 0)| ≤ M := by dsimp [M]; linarith
    exact (mul_le_mul_of_nonneg_right hle_M ht_pos.le).trans h1
  have hrhs_2 : cappedL1C * |1 - (D 0 0 + D 1 0)| * t ^ 2 ≤ (cappedL1C / 4) * t := by
    calc cappedL1C * |1 - (D 0 0 + D 1 0)| * t ^ 2
        = cappedL1C * (|1 - (D 0 0 + D 1 0)| * t) * t := by ring
      _ ≤ cappedL1C * (1 / 4) * t := by gcongr
      _ = (cappedL1C / 4) * t := by ring
  have hrhs_3 : (cappedL1C / 4) * (‖Yp - cappedL1X₀‖ + ‖Ym - cappedL1X₀‖) ≤
      (cappedL1C / 2) * t := by
    calc (cappedL1C / 4) * (‖Yp - cappedL1X₀‖ + ‖Ym - cappedL1X₀‖)
        ≤ (cappedL1C / 4) * (t + t) := by gcongr
      _ = (cappedL1C / 2) * t := by ring
  have hct_pos : 0 < cappedL1C * t := mul_pos cappedL1C_pos ht_pos
  have hlhs : cappedL1C * t ≤ 2 * cappedL1C * Real.sin t := by nlinarith [cappedL1C_pos, hsin_lb]
  linarith

private lemma cappedL1_norm_ge_of_innerLimiting {G : Matrix (Fin 2) (Fin 1) ℝ}
    (hG : G ∈ VariationalAnalysis.innerLimitingSubdiff
      (stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow) cappedL1X₀) :
    cappedL1C ≤ ‖G‖ := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hG
  obtain ⟨_, _, u, d, hd_frech, hu_tend, _, hd_tend⟩ := hG
  have hev_ball : ∀ᶠ m in Filter.atTop, u m ∈ Metric.ball cappedL1X₀ (1 / 2 : ℝ) :=
    hu_tend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
  have hev_norm : ∀ᶠ m in Filter.atTop, cappedL1C ≤ ‖d m‖ := by
    filter_upwards [hev_ball] with m hm_ball
    have hum_st : u m ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
      by_contra hnot
      have htop := stiefelCompositeObj_of_notMem (fun _ ↦ (0 : ℝ))
        (hRow := cappedL1HRow) (fun _ ↦ EReal.coe_ne_bot _) hnot
      exact (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
        (hd_frech m)).2.1 htop
    have hum_ne : u m ≠ cappedL1X₀ := by
      intro heq
      have hmem := hd_frech m
      rw [heq, cappedL1_innerFrechet_empty] at hmem
      exact hmem
    rw [Metric.mem_ball, dist_eq_norm] at hm_ball
    have hdiff0 : |u m 0 0 - cappedL1C| < 1 / 2 :=
      (abs_matrix_entry_le_frobenius_norm (u m - cappedL1X₀) 0 0).trans_lt hm_ball
    have hdiff1 : |u m 1 0 - cappedL1C| < 1 / 2 :=
      (abs_matrix_entry_le_frobenius_norm (u m - cappedL1X₀) 1 0).trans_lt hm_ball
    have hu0_pos : 0 < u m 0 0 := by linarith [(abs_lt.mp hdiff0).1, cappedL1C_gt_half]
    have hu1_pos : 0 < u m 1 0 := by linarith [(abs_lt.mp hdiff1).1, cappedL1C_gt_half]
    have hsq_sum := stiefel21_coord_sq_sum hum_st
    have hu0_ne : u m 0 0 ≠ cappedL1C := by
      intro h0
      apply hum_ne
      have h1_sq : (u m 1 0) ^ 2 = cappedL1C ^ 2 := by nlinarith [cappedL1C_sq, hsq_sum, h0]
      have h1 : u m 1 0 = cappedL1C := by nlinarith [hu1_pos, cappedL1C_pos, h1_sq]
      ext i j; fin_cases j; fin_cases i
      · exact h0
      · exact h1
    rcases lt_or_gt_of_ne hu0_ne with h0_lt | h0_gt
    · have h1_gt : cappedL1C < u m 1 0 := by
        have h1_sq : cappedL1C ^ 2 < (u m 1 0) ^ 2 := by
          nlinarith [cappedL1C_sq, hsq_sum, hu0_pos, h0_lt]
        nlinarith [hu1_pos, cappedL1C_pos, h1_sq]
      have hd_m := hd_frech m
      rw [innerFrechetSubdiff_eq_of_eventuallyEq (cappedL1_local_case0 hu0_pos h0_lt h1_gt),
        mem_innerFrechetSubdiff_linear_add_charIndicator_stiefel hum_st] at hd_m
      have hle := (norm_stiefel21_sub_normal_ge hum_st (Or.inl hd_m)).1.2 hd_m
      exact h1_gt.le.trans ((le_abs_self _).trans hle)
    · have h1_lt : u m 1 0 < cappedL1C := by
        have h1_sq : (u m 1 0) ^ 2 < cappedL1C ^ 2 := by
          nlinarith [cappedL1C_sq, hsq_sum, hu0_pos, cappedL1C_pos, h0_gt]
        nlinarith [hu1_pos, cappedL1C_pos, h1_sq]
      have hd_m := hd_frech m
      rw [innerFrechetSubdiff_eq_of_eventuallyEq (cappedL1_local_case1 h0_gt hu1_pos h1_lt),
        mem_innerFrechetSubdiff_linear_add_charIndicator_stiefel hum_st] at hd_m
      have hle := (norm_stiefel21_sub_normal_ge hum_st (Or.inr hd_m)).2 hd_m
      exact h0_gt.le.trans ((le_abs_self _).trans hle)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hd_tend.norm hev_norm

/-- **Counterexample to Lemma 7.7 (`lemma:subg:bound`,
`iclr2026_conference.tex:1683–1709`) without subdifferential
regularity**: under strict Assumption ($\mathbb{A}$sm-ii) coordinate-wise separability
(`iclr2026_conference.tex:268`), on $\mathrm{St}(2, 1)$ at
$X_0 = [1/\sqrt{2}, 1/\sqrt{2}]^\top$ with $f \equiv 0$ and the capped-$\ell_1$ penalty
$h'(z) = \min(|z_0|, 1/\sqrt{2})$, we have $0 \in \partial_{\mathcal{M}} F(X_0)$ (so
$\mathrm{dist}(0, \partial_{\mathcal{M}} F(X_0)) = 0$), yet
$\mathrm{dist}(0, \partial F^\circ(X_0)) \ge 1/\sqrt{2} > 0$. -/
theorem counterexample_lemma_subg_bound_nonregular :
    let X₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1 / Real.sqrt 2; 1 / Real.sqrt 2]
    let f : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun _ ↦ 0
    let gradf : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
    let hRow : (Fin 1 → ℝ) → EReal := fun z ↦ ((min |z 0| (1 / Real.sqrt 2) : ℝ) : EReal)
    SmoothBlockMajorization f gradf 0 1 ∧
    X₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
    (∀ z, hRow z ≠ ⊥) ∧
    0 ∈ riemSubdiff (compositeObj f hRow) X₀ ∧
    Metric.infDist (0 : Matrix (Fin 2) (Fin 1) ℝ) (riemSubdiff (compositeObj f hRow) X₀) = 0 ∧
    (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀).Nonempty ∧
    1 / Real.sqrt 2 ≤ Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀) ∧
    Metric.infDist (0 : Matrix (Fin 2) (Fin 1) ℝ) (riemSubdiff (compositeObj f hRow) X₀) <
      Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀) := by
  intro X₀ f gradf hRow
  have hlim_ne : (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀).Nonempty :=
    (nonempty_limitingSubdiff_iff_innerLimitingSubdiff _ _).mpr cappedL1_innerLimiting_nonempty
  have hdist_ge : 1 / Real.sqrt 2 ≤ Metric.infDist 0
      (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀) := by
    rw [infDist_zero_limitingSubdiff_eq_innerLimitingSubdiff]
    change cappedL1C ≤ Metric.infDist 0
      (VariationalAnalysis.innerLimitingSubdiff
        (stiefelCompositeObj (fun _ ↦ (0 : ℝ)) cappedL1HRow) cappedL1X₀)
    rw [Metric.le_infDist cappedL1_innerLimiting_nonempty]
    intro G hG
    rw [dist_zero_left]
    exact cappedL1_norm_ge_of_innerLimiting hG
  have hrhs_zero : Metric.infDist (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (riemSubdiff (compositeObj f hRow) X₀) = 0 :=
    Metric.infDist_zero_of_mem cappedL1_zero_mem_riemSubdiff
  have hlt : Metric.infDist (0 : Matrix (Fin 2) (Fin 1) ℝ) (riemSubdiff (compositeObj f hRow) X₀) <
      Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀) := by
    rw [hrhs_zero]
    exact lt_of_lt_of_le (by positivity) hdist_ge
  exact ⟨cappedL1_smooth, cappedL1X₀_mem_stiefel, fun _ ↦ EReal.coe_ne_bot _,
    cappedL1_zero_mem_riemSubdiff, hrhs_zero, hlim_ne, hdist_ge, hlt⟩

end SubgBound

end Papers.arxiv_2304_03641
