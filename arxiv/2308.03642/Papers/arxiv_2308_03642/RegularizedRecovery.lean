/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Yan Li and Liping Zhang, "RIP-based Performance Guarantee for Low Rank Matrix Recovery via
L_{*-F} Minimization", arXiv:2308.03642v1 (2023-08-07), https://arxiv.org/abs/2308.03642v1.
Original paper copyright (c) 2023 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.SparsePolytope
public import Papers.arxiv_2308_03642.Defs

import Papers.arxiv_2308_03642.UnconstrainedConvergence

/-!
# Regularized Recovery Error Estimation for $L_{*-F}$ Minimization (`arXiv:2308.03642v1`)

Deterministic RIP-based recovery error estimation for the regularized unconstrained $L_{*-F}$
minimization problem $\min_{X} \|X\|_* - \|X\|_F + \frac{1}{2\lambda}\|A(X) - b\|_2^2$ from
Section 3.2 of Yan Li and Liping Zhang (`arXiv:2308.03642v1`), inside `namespace LowRankLStarF`:
polytope sparse convex combinations and power-sum tail majorization (Lemmas `\ref{sparse_lemma}`,
`\ref{befo_lemma}`), restricted singular-value $\ell_2$ bounds (Lemma `\ref{upper_hT}`), residual
quadratic and tail $\ell_1$ bounds (Lemma `\ref{upper_hc}`), and the main recovery theorem under
$\delta_{tk} < \sqrt{(t - 1) / (t + \theta_k^2 - 1)}$ (`\ref{upper_delta}`).

## Main declarations

* `LowRankLStarF.sparse_polytope_iff_mem_convexHull`,
  `LowRankLStarF.exists_sparse_polytope_convexComb`, `LowRankLStarF.sum_rpow_tail_le_head`,
  `LowRankLStarF.sum_rpow_tail_le_head_add`,
  `LowRankLStarF.l2Norm_compl_topKSupport_le_of_sum_add_le`.
* `LowRankLStarF.regBeta1`, `LowRankLStarF.regGamma1`, `LowRankLStarF.l2Norm_restrict_le_upper_hT`,
  `LowRankLStarF.l2Norm_restrict_le_upper_hT_rankIsometryConstant`.
* `LowRankLStarF.reg_residual_sq_bound`, `LowRankLStarF.reg_tail_l1_bound`,
  `LowRankLStarF.reg_residual_sq_bound_of_norm_sub_le`,
  `LowRankLStarF.reg_tail_l1_bound_of_norm_sub_le`.
* `LowRankLStarF.regTheta`, `LowRankLStarF.regHatBeta1`, `LowRankLStarF.regHatGamma1`,
  `LowRankLStarF.regXi1`, `LowRankLStarF.regKappa1`, `LowRankLStarF.regC1`, `LowRankLStarF.regC2`,
  `LowRankLStarF.regBeta1_lt_one_of_lt_threshold`, `LowRankLStarF.regKappa1_pos`,
  `LowRankLStarF.frobNorm_sub_le_of_isRegLStarFSol`,
  `LowRankLStarF.frobNorm_sub_le_of_isRegLStarFSol_norm_sub_le`,
  `LowRankLStarF.frobNorm_sub_le_of_isRegLStarFSol_rankIsometryConstant`,
  `LowRankLStarF.exists_reg_recovery_witness_traceZeroProjVec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03642v1`), Section 3.2
(lines 1537–1860): Lemmas `\label{sparse_lemma}`, `\label{befo_lemma}` (with $1 \le r$ explicit in
the second display), `\label{upper_hT}` (`\label{hkleq}`, indexed on
$T \subseteq [\min(m, n)]$ matching $h \in \mathbb{R}^{\min(m, n)}$ and valid for
$\delta_{tk} \in [0, 1)$), and the main
theorem (`\label{upper_delta}`, with standing hyperparameter $\lambda > 0$ from
`(\ref{unonstrainpro})` passed explicitly).

## Formalization Notes

None.
-/

@[expose] public section

namespace LowRankLStarF

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Polytope Sparse Representation and Power-Sum Tail Majorization -/

section PolytopeAndPowerTail

/-- Convex-hull equivalence for the $(\ell_1, \ell_\infty)$ polytope: for `0 ≤ α` and `s : ℕ`,
`v ∈ Convex.l1LinfPolytope (Fin p) α s ↔ v ∈ convexHull ℝ (Convex.sparsePolytopeSet α s v)`. -/
theorem sparse_polytope_iff_mem_convexHull {p s : ℕ} {α : ℝ} (hα : 0 ≤ α) (v : Fin p → ℝ) :
    v ∈ Convex.l1LinfPolytope (Fin p) α s ↔
      v ∈ convexHull ℝ (Convex.sparsePolytopeSet α s v) :=
  Convex.mem_l1LinfPolytope_iff_mem_convexHull hα

/-- Explicit finite convex combination representation in the $(\ell_1, \ell_\infty)$ polytope:
for `0 ≤ α` and `v ∈ Convex.l1LinfPolytope (Fin p) α s`, `v` is a finite convex combination of
vectors in `Convex.sparsePolytopeSet α s v` with weights `0 ≤ lam i ≤ 1` summing to `1`. -/
theorem exists_sparse_polytope_convexComb {p s : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {v : Fin p → ℝ} (hv : v ∈ Convex.l1LinfPolytope (Fin p) α s) :
    ∃ N : ℕ, 0 < N ∧ ∃ (lam : Fin N → ℝ) (u : Fin N → (Fin p → ℝ)),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧ (∑ i, lam i = 1) ∧
      (∀ i, u i ∈ Convex.sparsePolytopeSet α s v) ∧ v = ∑ i, lam i • u i := by
  rcases Convex.exists_convexComb_mem_sparsePolytopeSet_of_mem_l1LinfPolytope hα hv with
    ⟨N, hN, lam, u, hlam0, hlam1, hu, hv_eq⟩
  exact ⟨N, hN, lam, u, fun i ↦ ⟨hlam0 i,
    (Finset.single_le_sum (fun j _ ↦ hlam0 j) (Finset.mem_univ i)).trans_eq hlam1⟩,
    hlam1, hu, hv_eq⟩

/-- Homogeneous power-sum tail majorization: for `r ≤ m`, antitone nonnegative `a : Fin m → ℝ`,
and `1 ≤ α`, `∑_{j ≥ r} a_j ≤ ∑_{i < r} a_i` implies `∑_{j ≥ r} a_j ^ α ≤ ∑_{i < r} a_i ^ α`. -/
theorem sum_rpow_tail_le_head {m r : ℕ} {a : Fin m → ℝ} {α : ℝ}
    (hrm : r ≤ m) (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (hα : 1 ≤ α)
    (hsum : ∑ j : Fin m with r ≤ j.1, a j ≤ ∑ i : Fin m with i.1 < r, a i) :
    ∑ j : Fin m with r ≤ j.1, a j ^ α ≤ ∑ i : Fin m with i.1 < r, a i ^ α := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hhead_empty : (Finset.univ.filter fun i : Fin m ↦ i.1 < 0) = ∅ := by ext i; simp
    rw [hhead_empty, Finset.sum_empty] at hsum ⊢
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ha0 j).mp
      (le_antisymm hsum (Finset.sum_nonneg fun j _ ↦ ha0 j))
    exact (Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero j hj, Real.zero_rpow (zero_lt_one.trans_le hα).ne']).le
  · exact Convex.sum_rpow_tail_le_of_sum_le hr hrm ha ha0 hα hsum

/-- Inhomogeneous power-sum tail majorization: for `1 ≤ r ≤ m`, antitone nonnegative
`a : Fin m → ℝ`, `0 ≤ η`, and `1 ≤ α`, `∑_{j ≥ r} a_j ≤ ∑_{i < r} a_i + η` implies
`∑_{j ≥ r} a_j ^ α ≤ r * (((∑_{i < r} a_i ^ α) / r) ^ (1 / α) + η / r) ^ α`. -/
theorem sum_rpow_tail_le_head_add {m r : ℕ} {a : Fin m → ℝ} {η α : ℝ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i)
    (hη : 0 ≤ η) (hα : 1 ≤ α)
    (hsum : ∑ j : Fin m with r ≤ j.1, a j ≤ ∑ i : Fin m with i.1 < r, a i + η) :
    ∑ j : Fin m with r ≤ j.1, a j ^ α ≤
      (r : ℝ) * (((∑ i : Fin m with i.1 < r, a i ^ α) / r) ^ (1 / α) + η / r) ^ α :=
  Convex.sum_rpow_tail_le_of_sum_add_le hr hrm ha ha0 hη hα hsum

/-- Quadratic ($\alpha = 2$) $\ell_2$ tail majorization on `LowRankLStarF.topKSupport` for arbitrary
`d`: if `1 ≤ k`, `0 ≤ η`, and `∑ j ∉ topKSupport k x, |x j| ≤ ∑ i ∈ topKSupport k x, |x i| + η`,
then `√(∑ j ∉ topKSupport k x, x j ^ 2) ≤ √(∑ i ∈ topKSupport k x, x i ^ 2) + η / √k`. -/
theorem l2Norm_compl_topKSupport_le_of_sum_add_le {d k : ℕ} {x : Fin d → ℝ} {η : ℝ}
    (hk : 1 ≤ k) (hη : 0 ≤ η)
    (hsum : ∑ j ∉ topKSupport k x, |x j| ≤ ∑ i ∈ topKSupport k x, |x i| + η) :
    Real.sqrt (∑ j ∉ topKSupport k x, x j ^ 2) ≤
      Real.sqrt (∑ i ∈ topKSupport k x, x i ^ 2) + η / Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have htop := Matrix.isTopMagnitudeSupport_iff.mp (isTopMagnitudeSupport_topKSupport k x)
  have hsq := Convex.sum_sq_compl_le_of_sum_abs_le hk htop.1 htop.2 hη hsum
  simp only [sq_abs] at hsq
  have hstep : Real.sqrt (k : ℝ) *
      (Real.sqrt ((∑ i ∈ topKSupport k x, x i ^ 2) / k) + η / k) =
      Real.sqrt (∑ i ∈ topKSupport k x, x i ^ 2) + η / Real.sqrt (k : ℝ) := by
    rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_add,
      mul_div_cancel₀ _ hsqrt_pos.ne']
    refine congrArg _ ((eq_div_iff hsqrt_pos.ne').mpr ?_)
    calc Real.sqrt (k : ℝ) * (η / (k : ℝ)) * Real.sqrt (k : ℝ)
        = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (η / (k : ℝ)) := by ring
      _ = (k : ℝ) * (η / (k : ℝ)) := by rw [Real.mul_self_sqrt hk_pos.le]
      _ = η := mul_div_cancel₀ η hk_pos.ne'
  have hrhs_eq : (k : ℝ) * (Real.sqrt ((∑ i ∈ topKSupport k x, x i ^ 2) / k) + η / k) ^ 2 =
      (Real.sqrt (∑ i ∈ topKSupport k x, x i ^ 2) + η / Real.sqrt (k : ℝ)) ^ 2 := by
    calc (k : ℝ) * (Real.sqrt ((∑ i ∈ topKSupport k x, x i ^ 2) / k) + η / k) ^ 2
        = Real.sqrt (k : ℝ) ^ 2 *
            (Real.sqrt ((∑ i ∈ topKSupport k x, x i ^ 2) / k) + η / k) ^ 2 := by
          rw [Real.sq_sqrt hk_pos.le]
      _ = (Real.sqrt (∑ i ∈ topKSupport k x, x i ^ 2) + η / Real.sqrt (k : ℝ)) ^ 2 := by
          rw [← mul_pow, hstep]
  rw [hrhs_eq] at hsq
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (div_nonneg hη hsqrt_pos.le), hsq⟩

end PolytopeAndPowerTail

/-! ### 2. Restricted Singular-Value $\ell_2$ Bound -/

section UpperHT

/-- Tail coupling parameter $\beta_1(t, \delta) = \frac{\delta}{\sqrt{(t - 1)(1 - \delta^2)}}$. -/
noncomputable def regBeta1 (t : ℕ) (δ : ℝ) : ℝ :=
  δ / Real.sqrt (((t : ℝ) - 1) * (1 - δ ^ 2))

/-- Definitional unfolding of `LowRankLStarF.regBeta1`. -/
theorem regBeta1_def (t : ℕ) (δ : ℝ) :
    regBeta1 t δ = δ / Real.sqrt (((t : ℝ) - 1) * (1 - δ ^ 2)) := rfl

@[simp, grind =] theorem regBeta1_zero (t : ℕ) : regBeta1 t 0 = 0 := by simp [regBeta1_def]

/-- Nonnegativity `0 ≤ regBeta1 t δ` for `0 ≤ δ`. -/
theorem regBeta1_nonneg {t : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ regBeta1 t δ :=
  div_nonneg hδ (Real.sqrt_nonneg _)

/-- Residual gain parameter $\gamma_1(\delta) = \frac{2}{(1 - \delta)\sqrt{1 + \delta}}$. -/
noncomputable def regGamma1 (δ : ℝ) : ℝ := 2 / ((1 - δ) * Real.sqrt (1 + δ))

/-- Definitional unfolding of `LowRankLStarF.regGamma1`. -/
theorem regGamma1_def (δ : ℝ) : regGamma1 δ = 2 / ((1 - δ) * Real.sqrt (1 + δ)) := rfl

@[simp, grind =] theorem regGamma1_zero : regGamma1 0 = 2 := by norm_num [regGamma1_def]

/-- Strict positivity `0 < regGamma1 δ` for `-1 < δ < 1`. -/
theorem regGamma1_pos {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ < 1) : 0 < regGamma1 δ :=
  div_pos zero_lt_two (mul_pos (sub_pos.mpr hδ1) (Real.sqrt_pos.mpr (by linarith)))

private lemma le_add_of_factor_nonpos {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (x - (a + b)) * (x + a) ≤ 0) : x ≤ a + b := by
  by_contra hgt
  nlinarith [mul_pos (sub_pos.mpr (not_le.mp hgt)) (by linarith : 0 < x + a)]

private lemma frob_norm_smul_add_orth_sq {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ}
    (horth : ⟪X, Y⟫_ℝ = 0) (a b : ℝ) :
    ‖a • X + b • Y‖ ^ 2 = a ^ 2 * ‖X‖ ^ 2 + b ^ 2 * ‖Y‖ ^ 2 := by
  have hinner : ⟪a • X, b • Y⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_smul_left, real_inner_comm, Matrix.frobenius_inner_smul_left,
      real_inner_comm, horth, mul_zero, mul_zero]
  rw [norm_add_sq_real, hinner, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private lemma sum_sq_le_l0Card_mul_sq {d : ℕ} {α : ℝ} {u : Fin d → ℝ} (hu : ∀ i, |u i| ≤ α) :
    ∑ i : Fin d, u i ^ 2 ≤ (Convex.l0Card u : ℝ) * α ^ 2 := by
  rw [Convex.l0Card_eq_card_filter]
  have hfilt : ∑ i : Fin d, u i ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ u i ≠ 0), u i ^ 2 := by
    rw [Finset.sum_filter_of_ne]; exact fun _ _ hne h0 ↦ hne (by simp [h0])
  rw [hfilt]
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ u i ≠ 0), u i ^ 2
      ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ u i ≠ 0), α ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_abs (u i) ▸ pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
    _ = ((Finset.univ.filter fun i : Fin d ↦ u i ≠ 0).card : ℝ) * α ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma card_large_tail_lt {d : ℕ} {S : Finset (Fin d)} (h : Fin d → ℝ) {M : ℕ}
    (hM : 0 < M) :
    (S.filter fun i ↦ (∑ j ∈ S, |h j|) / (M : ℝ) < |h i|).card < M := by
  let T₁ := S.filter fun i ↦ (∑ j ∈ S, |h j|) / (M : ℝ) < |h i|
  rcases T₁.eq_empty_or_nonempty with hemp | hne
  · simpa [T₁, hemp] using hM
  · have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt_sum : ∑ _i ∈ T₁, (∑ j ∈ S, |h j|) / (M : ℝ) < ∑ i ∈ T₁, |h i| :=
      Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hsub_sum : ∑ i ∈ T₁, |h i| ≤ ∑ j ∈ S, |h j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun _ _ _ ↦ abs_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul] at hlt_sum
    have hS_pos : 0 < ∑ j ∈ S, |h j| := lt_of_le_of_lt (by positivity) (hlt_sum.trans_le hsub_sum)
    have hmul : ((T₁.card : ℝ) / (M : ℝ)) * (∑ j ∈ S, |h j|) < 1 * (∑ j ∈ S, |h j|) := by
      linarith [hlt_sum.trans_le hsub_sum,
        show ((T₁.card : ℝ) / (M : ℝ)) * (∑ j ∈ S, |h j|) =
          (T₁.card : ℝ) * ((∑ j ∈ S, |h j|) / (M : ℝ)) by ring]
    exact_mod_cast (div_lt_one hM_pos).mp ((mul_lt_mul_iff_of_pos_right hS_pos).mp hmul)

private lemma rank_rectDiag_comb_le {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {W : Finset (Fin (min m n))} {w u : Fin (min m n) → ℝ} {r : ℕ}
    (hw : ∀ idx ∉ W, w idx = 0) (hcard : W.card + Convex.l0Card u ≤ r) (a b : ℝ) :
    (U * rectDiag m n (a • w + b • u) * Vᵀ).rank ≤ r := by
  rw [rank_mul_rectDiag_mul_transpose hU hV]
  let Su := Finset.univ.filter fun idx : Fin (min m n) ↦ u idx ≠ 0
  have hsub : (Finset.univ.filter fun idx : Fin (min m n) ↦ (a • w + b • u) idx ≠ 0) ⊆ W ∪ Su := by
    intro idx hidx; rw [Finset.mem_filter] at hidx; rw [Finset.mem_union]
    by_contra hnot; rw [not_or] at hnot
    have hu0 : u idx = 0 := by
      by_contra hne; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact hidx.2 (by simp [hw idx hnot.1, hu0])
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le W Su).trans (Convex.l0Card_eq_card_filter u ▸ hcard))

/-- Restricted singular-value $\ell_2$ bound under `Matrix.HasRankRIP A (t * k) δ`: if $1 \le k$,
$1 < t$, and $\delta < 1$, then for any $T \subseteq \mathrm{Fin}(\min(m, n))$ with $|T| \le k$ and
any $H \in \mathbb{R}^{m \times n}$ with $h = \sigma(H)$,
$\|h_T\|_2 \le \frac{\beta_1(t, \delta)}{\sqrt{k}} \|h_{T^c}\|_1 + \gamma_1(\delta) \|A(H)\|_2$. -/
theorem l2Norm_restrict_le_upper_hT {m n l k t : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)} {δ : ℝ}
    (hk : 1 ≤ k) (ht : 1 < t) (hA : Matrix.HasRankRIP A (t * k) δ) (hδ1 : δ < 1)
    {T : Finset (Fin (min m n))} (hT : T.card ≤ k) (H : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (∑ i ∈ T, singularValuesVec H i ^ 2) ≤
      (regBeta1 t δ / Real.sqrt (k : ℝ)) * (∑ j ∉ T, |singularValuesVec H j|) +
        regGamma1 δ * ‖A H‖ := by
  let h : Fin (min m n) → ℝ := singularValuesVec H
  obtain ⟨U, V, hU, hV, hH⟩ := exists_fullSVD_singularValuesVec H
  let φ : (Fin (min m n) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := fun v ↦ U * rectDiag m n v * Vᵀ
      map_add' := fun a b ↦ by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a ↦ by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hM_pos_nat : 0 < (t - 1) * k := Nat.mul_pos (Nat.sub_pos_of_lt ht) hk
  have hM_pos : (0 : ℝ) < ((t - 1) * k : ℕ) := by exact_mod_cast hM_pos_nat
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith [show (1 : ℝ) < t by exact_mod_cast ht]
  have hM_cast : (((t - 1) * k : ℕ) : ℝ) = ((t : ℝ) - 1) * (k : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub ht.le, Nat.cast_one]
  let L1c : ℝ := ∑ j ∈ Tᶜ, |h j|
  let α : ℝ := L1c / (((t - 1) * k : ℕ) : ℝ)
  have hL1c_nn : 0 ≤ L1c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hα_nn : 0 ≤ α := div_nonneg hL1c_nn hM_pos.le
  let T₁ : Finset (Fin (min m n)) := Tᶜ.filter fun idx ↦ α < |h idx|
  let T₂ : Finset (Fin (min m n)) := Tᶜ.filter fun idx ↦ |h idx| ≤ α
  have hT₁_lt : T₁.card < (t - 1) * k := card_large_tail_lt h hM_pos_nat
  let s : ℕ := (t - 1) * k - T₁.card
  have hs_add : T₁.card + s = (t - 1) * k := Nat.add_sub_of_le hT₁_lt.le
  have htk_eq : k + (t - 1) * k = t * k := by nlinarith [Nat.add_sub_of_le ht.le]
  have hdisj_T12 : Disjoint T₁ T₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1 h2
  have hunion_T12 : T₁ ∪ T₂ = Tᶜ := by
    ext idx; simp only [Finset.mem_union, Finset.mem_filter, T₁, T₂]
    exact ⟨fun hmem ↦ hmem.elim And.left And.left,
      fun hc ↦ (lt_or_ge α |h idx|).imp (fun hlt ↦ ⟨hc, hlt⟩) (fun hle ↦ ⟨hc, hle⟩)⟩
  have hdisj_WT2 : Disjoint (T ∪ T₁) T₂ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_left.mpr fun _ hiT hiT2 ↦
      Finset.mem_compl.mp (Finset.mem_filter.mp hiT2).1 hiT, hdisj_T12⟩
  let w : Fin (min m n) → ℝ := fun idx ↦ if idx ∈ T ∪ T₁ then h idx else 0
  let w₂ : Fin (min m n) → ℝ := fun idx ↦ if idx ∈ T₂ then h idx else 0
  have hw_add_w₂ : w + w₂ = h := by
    ext idx; simp only [Pi.add_apply, w, w₂]
    by_cases hiT : idx ∈ T
    · have hi1 := Finset.mem_union_left T₁ hiT
      simp [hi1, Finset.disjoint_left.mp hdisj_WT2 hi1]
    · rcases Finset.mem_union.mp (by rwa [hunion_T12, Finset.mem_compl] : idx ∈ T₁ ∪ T₂) with
        hi1 | hi2
      · simp [Finset.mem_union_right T hi1, Finset.disjoint_left.mp hdisj_T12 hi1]
      · simp [Finset.disjoint_right.mp hdisj_WT2 hi2, hi2]
  have hw₂_mem : w₂ ∈ Convex.l1LinfPolytope (Fin (min m n)) α s := by
    rw [Convex.mem_l1LinfPolytope_iff]; refine ⟨fun idx ↦ ?_, ?_⟩
    · simp only [w₂]; split_ifs with hmem
      · exact (Finset.mem_filter.mp hmem).2
      · simpa using hα_nn
    · rw [Convex.l1Norm_def]
      have hl1_eq : ∑ idx : Fin (min m n), |w₂ idx| = ∑ idx ∈ T₂, |h idx| := by
        simp only [w₂, apply_ite abs, abs_zero, Finset.sum_ite_mem, Finset.univ_inter]
      have hsplit : L1c = (∑ idx ∈ T₁, |h idx|) + ∑ idx ∈ T₂, |h idx| := by
        dsimp [L1c]; rw [← hunion_T12, Finset.sum_union hdisj_T12]
      have hT₁_ge : (T₁.card : ℝ) * α ≤ ∑ idx ∈ T₁, |h idx| :=
        (by simp [Finset.sum_const, nsmul_eq_mul] : (T₁.card : ℝ) * α = ∑ _idx ∈ T₁, α).trans_le
          (Finset.sum_le_sum fun idx hidx ↦ (Finset.mem_filter.mp hidx).2.le)
      have hL1c_mul : L1c = (((t - 1) * k : ℕ) : ℝ) * α := by dsimp [α]; field_simp [hM_pos.ne']
      have hs_real : (s : ℝ) = (((t - 1) * k : ℕ) : ℝ) - (T₁.card : ℝ) := by
        linarith [show (T₁.card : ℝ) + (s : ℝ) = (((t - 1) * k : ℕ) : ℝ) by exact_mod_cast hs_add]
      rw [hl1_eq, hs_real, sub_mul, ← hL1c_mul]; linarith
  rcases Convex.exists_convexComb_mem_sparsePolytopeSet_of_mem_l1LinfPolytope hα_nn hw₂_mem with
    ⟨N, _, lam, u, hlam0, hlam1, hu, hw₂_eq⟩
  let X₀ : Matrix (Fin m) (Fin n) ℝ := φ w
  let Y : Fin N → Matrix (Fin m) (Fin n) ℝ := fun i ↦ φ (u i)
  have hX₀_sq : ‖X₀‖ ^ 2 = ∑ idx ∈ T ∪ T₁, h idx ^ 2 := by
    rw [← frobNorm_def]; exact (frobNorm_sq_mul_rectDiag_mul_transpose hU hV w).trans
      (by simp only [w, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter])
  have hT_le_X₀ : Real.sqrt (∑ i ∈ T, h i ^ 2) ≤ ‖X₀‖ := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hX₀_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ sq_nonneg _
  have hW_card : (T ∪ T₁).card ≤ k + T₁.card :=
    (Finset.card_union_le T T₁).trans (Nat.add_le_add_right hT T₁.card)
  have hX₀_rk_tight : X₀.rank ≤ k + T₁.card := by
    change (U * rectDiag m n w * Vᵀ).rank ≤ k + T₁.card
    rw [rank_mul_rectDiag_mul_transpose hU hV]
    refine (Finset.card_le_card fun idx hidx ↦ ?_).trans hW_card
    rw [Finset.mem_filter] at hidx
    by_contra hnot; exact hidx.2 (by dsimp [w]; exact ite_eq_right hnot)
  have hX₀_rank : X₀.rank ≤ t * k :=
    hX₀_rk_tight.trans ((Nat.add_le_add_left hT₁_lt.le k).trans_eq htk_eq)
  have hu_orth : ∀ i : Fin N, ⟪X₀, Y i⟫_ℝ = 0 := fun i ↦ by
    change ⟪U * rectDiag m n w * Vᵀ, U * rectDiag m n (u i) * Vᵀ⟫_ℝ = 0
    rw [frobenius_inner_mul_rectDiag_mul_transpose hU hV]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    by_cases hmem : idx ∈ T ∪ T₁
    · have hw₂0 : w₂ idx = 0 := by
        dsimp [w₂]; exact ite_eq_right (Finset.disjoint_left.mp hdisj_WT2 hmem)
      have hui0 : u i idx = 0 := by by_contra hne; exact (hu i).1 hne hw₂0
      rw [hui0, mul_zero]
    · dsimp [w]; rw [ite_eq_right hmem, zero_mul]
  have hu_sq : ∀ i : Fin N, ‖Y i‖ ^ 2 ≤ L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ) := fun i ↦ by
    rcases hu i with ⟨_, hl0, _, hinf⟩
    rw [← frobNorm_def]; change frobNorm (U * rectDiag m n (u i) * Vᵀ) ^ 2 ≤ _
    rw [frobNorm_sq_mul_rectDiag_mul_transpose hU hV]
    calc ∑ idx : Fin (min m n), u i idx ^ 2
        ≤ (Convex.l0Card (u i) : ℝ) * α ^ 2 := sum_sq_le_l0Card_mul_sq hinf
      _ ≤ (((t - 1) * k : ℕ) : ℝ) * α ^ 2 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hl0.trans (Nat.sub_le _ _)) (sq_nonneg α)
      _ = L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ) := by dsimp [α]; field_simp [hM_pos.ne']
  have hH_decomp : H = X₀ + ∑ i : Fin N, lam i • Y i := by
    conv_lhs => rw [hH]
    change φ h = φ w + ∑ i : Fin N, lam i • φ (u i)
    rw [← hw_add_w₂, map_add, hw₂_eq, map_sum]; simp only [map_smul]
  have hcomb_rank : ∀ (i : Fin N) (a b : ℝ), (a • X₀ + b • Y i).rank ≤ t * k := fun i a b ↦ by
    have heq_mat : a • X₀ + b • Y i = U * rectDiag m n (a • w + b • u i) * Vᵀ := by
      change a • φ w + b • φ (u i) = φ (a • w + b • u i); rw [map_add, map_smul, map_smul]
    rw [heq_mat]
    refine rank_rectDiag_comb_le hU hV (fun _ hnot ↦ by dsimp [w]; exact ite_eq_right hnot) ?_ a b
    exact (Nat.add_le_add hW_card (hu i).2.1).trans_eq (by rw [Nat.add_assoc, hs_add, htk_eq])
  rcases eq_or_lt_of_le hA.nonneg with rfl | hδ_pos
  · simp only [regBeta1_zero, zero_div, zero_mul, zero_add, regGamma1_zero]
    have hY_rank : ∀ i : Fin N, (Y i).rank ≤ s := fun i ↦ by
      change (U * rectDiag m n (u i) * Vᵀ).rank ≤ s
      rw [rank_mul_rectDiag_mul_transpose hU hV, ← Convex.l0Card_eq_card_filter]; exact (hu i).2.1
    have hA_split : Matrix.HasRankRIP A ((k + T₁.card) + s) 0 := by
      rwa [Nat.add_assoc, hs_add, htk_eq]
    have hAY_orth : ∀ i : Fin N, ⟪A X₀, A (Y i)⟫_ℝ = 0 := fun i ↦ by
      simpa using hA_split.abs_inner_le_of_inner_eq_zero hX₀_rk_tight (hY_rank i) (hu_orth i)
    have hAX₀_eq : ‖A X₀‖ = ‖X₀‖ :=
      le_antisymm (by simpa using hA.norm_le hX₀_rank) (by simpa using hA.le_norm hX₀_rank)
    have hinner_H : ⟪A X₀, A H⟫_ℝ = ‖X₀‖ ^ 2 := by
      rw [hH_decomp, map_add, map_sum, inner_add_right, real_inner_self_eq_norm_sq, hAX₀_eq,
        inner_sum]
      have hzero_sum : ∑ i : Fin N, ⟪A X₀, A (lam i • Y i)⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, real_inner_smul_right, hAY_orth i, mul_zero]
      linarith
    by_cases hX₀0 : ‖X₀‖ = 0
    · exact hT_le_X₀.trans (by rw [hX₀0]; positivity)
    · have hX₀_pos : 0 < ‖X₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hX₀0)
      have hcs : ‖X₀‖ * ‖X₀‖ ≤ ‖X₀‖ * ‖A H‖ := by
        rw [← sq]; exact hinner_H.symm ▸ hAX₀_eq ▸ real_inner_le_norm (A X₀) (A H)
      exact hT_le_X₀.trans ((le_of_mul_le_mul_left hcs hX₀_pos).trans
        (by linarith [norm_nonneg (A H)]))
  · let Vp : Fin N → Matrix (Fin m) (Fin n) ℝ := fun i ↦ (1 + δ) • X₀ + δ • Y i
    let Vm : Fin N → Matrix (Fin m) (Fin n) ℝ := fun i ↦ (1 - δ) • X₀ + ((-δ : ℝ) • Y i)
    have hupper_sum : ∑ i : Fin N, lam i * (‖A (Vp i)‖ ^ 2 - ‖A (Vm i)‖ ^ 2) ≤
        4 * δ * Real.sqrt (1 + δ) * ‖X₀‖ * ‖A H‖ := by
      have hterm : ∀ i : Fin N,
          ‖A (Vp i)‖ ^ 2 - ‖A (Vm i)‖ ^ 2 = 4 * δ * ⟪A X₀, A (X₀ + Y i)⟫_ℝ := fun i ↦ by
        have hp_eq : A (Vp i) = A X₀ + δ • A (X₀ + Y i) := by
          dsimp [Vp]; rw [map_add, map_smul, map_smul, map_add]; module
        have hm_eq : A (Vm i) = A X₀ - δ • A (X₀ + Y i) := by
          dsimp [Vm]; rw [map_add, map_smul, map_smul, map_add]; module
        rw [hp_eq, hm_eq, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]; ring
      have hsum_eq : ∑ i : Fin N, lam i * (‖A (Vp i)‖ ^ 2 - ‖A (Vm i)‖ ^ 2) =
          4 * δ * ⟪A X₀, A H⟫_ℝ := by
        calc ∑ i : Fin N, lam i * (‖A (Vp i)‖ ^ 2 - ‖A (Vm i)‖ ^ 2)
            = 4 * δ * ∑ i : Fin N, lam i * ⟪A X₀, A (X₀ + Y i)⟫_ℝ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]; ring
          _ = 4 * δ * ⟪A X₀, ∑ i : Fin N, lam i • A (X₀ + Y i)⟫_ℝ := by
              rw [inner_sum]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
                (real_inner_smul_right _ _ _).symm)
          _ = 4 * δ * ⟪A X₀, A H⟫_ℝ := by
              congr 2; rw [hH_decomp, map_add, map_sum]
              have hsplit_sum : ∑ i : Fin N, lam i • A (X₀ + Y i) =
                  (∑ i : Fin N, lam i) • A X₀ + ∑ i : Fin N, lam i • A (Y i) := by
                simp only [map_add, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
              rw [hsplit_sum, hlam1, one_smul]
              exact congrArg (A X₀ + ·) (Finset.sum_congr rfl fun i _ ↦ (map_smul A _ _).symm)
      rw [hsum_eq]
      exact (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hA.norm_le hX₀_rank) (norm_nonneg _))
          (by positivity)).trans_eq (by ring))
    have hlower_sum : 2 * δ * (1 - δ ^ 2) * ‖X₀‖ ^ 2 -
        2 * δ ^ 3 * (L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ)) ≤
        ∑ i : Fin N, lam i * (‖A (Vp i)‖ ^ 2 - ‖A (Vm i)‖ ^ 2) := by
      have hpt : ∀ i : Fin N, 2 * δ * (1 - δ ^ 2) * ‖X₀‖ ^ 2 -
          2 * δ ^ 3 * (L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ)) ≤
          ‖A (Vp i)‖ ^ 2 - ‖A (Vm i)‖ ^ 2 := fun i ↦ by
        have hp_rip := hA.le_norm_sq (hcomb_rank i (1 + δ) δ)
        have hm_rip := hA.norm_sq_le (hcomb_rank i (1 - δ) (-δ))
        have halg : (1 - δ) * ‖Vp i‖ ^ 2 - (1 + δ) * ‖Vm i‖ ^ 2 =
            2 * δ * (1 - δ ^ 2) * ‖X₀‖ ^ 2 - 2 * δ ^ 3 * ‖Y i‖ ^ 2 := by
          dsimp [Vp, Vm]
          rw [frob_norm_smul_add_orth_sq (hu_orth i) (1 + δ) δ,
            frob_norm_smul_add_orth_sq (hu_orth i) (1 - δ) (-δ)]; ring
        linarith [mul_le_mul_of_nonneg_left (hu_sq i) (by positivity : 0 ≤ 2 * δ ^ 3)]
      rw [show 2 * δ * (1 - δ ^ 2) * ‖X₀‖ ^ 2 - 2 * δ ^ 3 * (L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ)) =
        ∑ i : Fin N, lam i * (2 * δ * (1 - δ ^ 2) * ‖X₀‖ ^ 2 -
          2 * δ ^ 3 * (L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ))) by rw [← Finset.sum_mul, hlam1, one_mul]]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hlam0 i)
    have hcomb := hlower_sum.trans hupper_sum
    have hquad : (1 - δ ^ 2) * ‖X₀‖ ^ 2 - 2 * Real.sqrt (1 + δ) * ‖A H‖ * ‖X₀‖ -
        δ ^ 2 * (L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ)) ≤ 0 := by
      have hprod : (2 * δ) * ((1 - δ ^ 2) * ‖X₀‖ ^ 2 - 2 * Real.sqrt (1 + δ) * ‖A H‖ * ‖X₀‖ -
          δ ^ 2 * (L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ))) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hprod (by positivity)
    have h1mδ2_pos : 0 < 1 - δ ^ 2 := by nlinarith
    have h1pδ_pos : 0 < 1 + δ := by linarith
    have h1mδ_pos : 0 < 1 - δ := by linarith
    let B₁ : ℝ := (regBeta1 t δ / Real.sqrt (k : ℝ)) * L1c
    let B₂ : ℝ := regGamma1 δ * ‖A H‖
    have hB₁_nn : 0 ≤ B₁ :=
      mul_nonneg (div_nonneg (regBeta1_nonneg hδ_pos.le) (Real.sqrt_nonneg _)) hL1c_nn
    have hB₂_nn : 0 ≤ B₂ := mul_nonneg (regGamma1_pos (by linarith) hδ1).le (norm_nonneg _)
    have hB₁_sq : (1 - δ ^ 2) * B₁ ^ 2 = δ ^ 2 * (L1c ^ 2 / (((t - 1) * k : ℕ) : ℝ)) := by
      dsimp [B₁]; rw [regBeta1_def, mul_pow, div_pow, div_pow,
        Real.sq_sqrt (mul_nonneg ht1_pos.le h1mδ2_pos.le), Real.sq_sqrt hk_pos.le, hM_cast]
      field_simp [ht1_pos.ne', h1mδ2_pos.ne', hk_pos.ne']
    have hB₂_lin : (1 - δ ^ 2) * B₂ = 2 * Real.sqrt (1 + δ) * ‖A H‖ := by
      dsimp [B₂]; rw [regGamma1_def]
      have hsqrt1p_pos : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1pδ_pos
      rw [show 1 - δ ^ 2 = (1 - δ) * Real.sqrt (1 + δ) ^ 2 by rw [Real.sq_sqrt h1pδ_pos.le]; ring]
      field_simp [h1mδ_pos.ne', hsqrt1p_pos.ne']
    rw [← hB₁_sq, ← hB₂_lin] at hquad
    have hquad_div : ‖X₀‖ ^ 2 - B₂ * ‖X₀‖ - B₁ ^ 2 ≤ 0 := by
      have hprod2 : (1 - δ ^ 2) * (‖X₀‖ ^ 2 - B₂ * ‖X₀‖ - B₁ ^ 2) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hprod2 h1mδ2_pos
    refine hT_le_X₀.trans (le_add_of_factor_nonpos hB₁_nn hB₂_nn ?_)
    linarith [mul_nonneg hB₁_nn hB₂_nn, show (‖X₀‖ - (B₁ + B₂)) * (‖X₀‖ + B₁) =
      (‖X₀‖ ^ 2 - B₂ * ‖X₀‖ - B₁ ^ 2) - B₁ * B₂ by ring]

/-- Specialization of `LowRankLStarF.l2Norm_restrict_le_upper_hT` to
`Matrix.rankIsometryConstant A (t * k)`. -/
theorem l2Norm_restrict_le_upper_hT_rankIsometryConstant {m n l k t : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    (hk : 1 ≤ k) (ht : 1 < t) (hδ1 : Matrix.rankIsometryConstant A (t * k) < 1)
    {T : Finset (Fin (min m n))} (hT : T.card ≤ k) (H : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (∑ i ∈ T, singularValuesVec H i ^ 2) ≤
      (regBeta1 t (Matrix.rankIsometryConstant A (t * k)) / Real.sqrt (k : ℝ)) *
          (∑ j ∉ T, |singularValuesVec H j|) +
        regGamma1 (Matrix.rankIsometryConstant A (t * k)) * ‖A H‖ :=
  l2Norm_restrict_le_upper_hT hk ht (Matrix.hasRankRIP_rankIsometryConstant A (t * k)) hδ1 hT H

end UpperHT

/-! ### 3. Residual Quadratic and Tail $\ell_1$ Bounds -/

section UpperHC

/-- Residual quadratic inequality (residual-ball form): if `0 < lam`, `‖A X0 - b‖ ≤ ε`, and
`IsRegLStarFSol A b lam Xstar`, then for `H := Xstar - X0` and
`Γ := topKSupport k (singularValuesVec H)`,
`‖A H‖ ^ 2 - 2 * ε * ‖A H‖ ≤ 2 * lam * (2 * ‖X0‖_* + ‖h_Γ‖_1 - ‖h_{Γᶜ}‖_1 + ‖H‖_F)`. -/
theorem reg_residual_sq_bound_of_norm_sub_le {m n l : ℕ} (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X0 Xstar : Matrix (Fin m) (Fin n) ℝ} {lam ε : ℝ}
    (hlam : 0 < lam) (h_res : ‖A X0 - b‖ ≤ ε) (hsol : IsRegLStarFSol A b lam Xstar) :
    let H := Xstar - X0; let h := singularValuesVec H; let Γ := topKSupport k h
    ‖A H‖ ^ 2 - 2 * ε * ‖A H‖ ≤
      2 * lam * (2 * Matrix.nuclearNorm X0 + (∑ i ∈ Γ, h i) - (∑ j ∉ Γ, h j) + frobNorm H) := by
  intro H h Γ
  have hopt := (isRegLStarFSol_def A b lam Xstar).mp hsol X0
  rw [regLStarFObj_def, regLStarFObj_def] at hopt
  have hXstar : Xstar = H + X0 := by dsimp [H]; abel
  have hres_diff : ‖A Xstar - b‖ ^ 2 - ‖A X0 - b‖ ^ 2 = ‖A H‖ ^ 2 + 2 * ⟪A H, A X0 - b⟫_ℝ := by
    rw [show A Xstar - b = A H + (A X0 - b) by rw [hXstar, map_add]; abel, norm_add_sq_real]; ring
  have hcs : -ε * ‖A H‖ ≤ ⟪A H, A X0 - b⟫_ℝ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm (A H) (A X0 - b))).1,
      mul_le_mul_of_nonneg_left h_res (norm_nonneg (A H))]
  have h2lam_pos : 0 < 2 * lam := by positivity
  have hlhs_le : ‖A H‖ ^ 2 - 2 * ε * ‖A H‖ ≤ 2 * lam * (lStarF X0 - lStarF Xstar) := by
    have hdiv : (1 / (2 * lam)) * (‖A Xstar - b‖ ^ 2 - ‖A X0 - b‖ ^ 2) ≤
        lStarF X0 - lStarF Xstar := by linarith
    linarith [mul_le_mul_of_nonneg_left hdiv h2lam_pos.le,
      show (2 * lam) * ((1 / (2 * lam)) * (‖A Xstar - b‖ ^ 2 - ‖A X0 - b‖ ^ 2)) =
        ‖A Xstar - b‖ ^ 2 - ‖A X0 - b‖ ^ 2 by field_simp [h2lam_pos.ne']]
  have hfrob_tri : frobNorm Xstar - frobNorm X0 ≤ frobNorm H := by
    rw [hXstar]; linarith [frobNorm_add_le H X0]
  have hnn_tri : Matrix.nuclearNorm H ≤ Matrix.nuclearNorm Xstar + Matrix.nuclearNorm X0 := by
    have hH_eq : H = Xstar + (-X0) := by dsimp [H]; abel
    exact hH_eq ▸ (Matrix.nuclearNorm_add_le Xstar (-X0)).trans_eq (by rw [Matrix.nuclearNorm_neg])
  have hnn_split : Matrix.nuclearNorm H = (∑ j ∉ Γ, h j) + ∑ i ∈ Γ, h i := by
    rw [nuclearNorm_eq_sum_singularValuesVec H]; exact (Finset.sum_compl_add_sum Γ h).symm
  have hrhs_le : lStarF X0 - lStarF Xstar ≤
      2 * Matrix.nuclearNorm X0 + (∑ i ∈ Γ, h i) - (∑ j ∉ Γ, h j) + frobNorm H := by
    rw [lStarF_def, lStarF_def, ← frobNorm_def X0, ← frobNorm_def Xstar]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Γ) ↦ singularValuesVec_nonneg H i]
  exact hlhs_le.trans (mul_le_mul_of_nonneg_left hrhs_le h2lam_pos.le)

/-- Residual quadratic inequality under noisy linear measurements `A X0 + s = b` with `‖s‖ ≤ ε`
and `0 < lam` for any global regularized minimizer `IsRegLStarFSol A b lam Xstar`. -/
theorem reg_residual_sq_bound {m n l : ℕ} (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b s : EuclideanSpace ℝ (Fin l)} {X0 Xstar : Matrix (Fin m) (Fin n) ℝ} {lam ε : ℝ}
    (hlam : 0 < lam) (h_meas : A X0 + s = b) (hs : ‖s‖ ≤ ε) (hsol : IsRegLStarFSol A b lam Xstar) :
    let H := Xstar - X0; let h := singularValuesVec H; let Γ := topKSupport k h
    ‖A H‖ ^ 2 - 2 * ε * ‖A H‖ ≤
      2 * lam * (2 * Matrix.nuclearNorm X0 + (∑ i ∈ Γ, h i) - (∑ j ∉ Γ, h j) + frobNorm H) :=
  reg_residual_sq_bound_of_norm_sub_le k hlam
    (by have hsub : A X0 - b = -s := by rw [← h_meas]; abel
        rwa [hsub, norm_neg]) hsol

/-- Singular-value tail $\ell_1$ upper bound (residual-ball form): if `0 < lam`, `‖A X0 - b‖ ≤ ε`,
and `IsRegLStarFSol A b lam Xstar`, then for `H := Xstar - X0` and
`Γ := topKSupport k (singularValuesVec H)`,
`∑ j ∉ Γ, h j ≤ 2 * ‖X0‖_* + (∑ i ∈ Γ, h i) + frobNorm H + (ε / lam) * ‖A H‖`. -/
theorem reg_tail_l1_bound_of_norm_sub_le {m n l : ℕ} (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X0 Xstar : Matrix (Fin m) (Fin n) ℝ} {lam ε : ℝ}
    (hlam : 0 < lam) (h_res : ‖A X0 - b‖ ≤ ε) (hsol : IsRegLStarFSol A b lam Xstar) :
    let H := Xstar - X0; let h := singularValuesVec H; let Γ := topKSupport k h
    ∑ j ∉ Γ, h j ≤
      2 * Matrix.nuclearNorm X0 + (∑ i ∈ Γ, h i) + frobNorm H + (ε / lam) * ‖A H‖ := by
  intro H h Γ
  have hres := reg_residual_sq_bound_of_norm_sub_le k hlam h_res hsol
  dsimp only at hres
  refine le_of_mul_le_mul_left (a := 2 * lam) ?_ (by positivity)
  linarith [sq_nonneg ‖A H‖, show 2 * lam * ((ε / lam) * ‖A H‖) = 2 * ε * ‖A H‖ by
    field_simp [hlam.ne']]

/-- Singular-value tail $\ell_1$ upper bound under noisy linear measurements `A X0 + s = b` with
`‖s‖ ≤ ε` and `0 < lam` for any global regularized minimizer `IsRegLStarFSol A b lam Xstar`. -/
theorem reg_tail_l1_bound {m n l : ℕ} (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b s : EuclideanSpace ℝ (Fin l)} {X0 Xstar : Matrix (Fin m) (Fin n) ℝ} {lam ε : ℝ}
    (hlam : 0 < lam) (h_meas : A X0 + s = b) (hs : ‖s‖ ≤ ε) (hsol : IsRegLStarFSol A b lam Xstar) :
    let H := Xstar - X0; let h := singularValuesVec H; let Γ := topKSupport k h
    ∑ j ∉ Γ, h j ≤
      2 * Matrix.nuclearNorm X0 + (∑ i ∈ Γ, h i) + frobNorm H + (ε / lam) * ‖A H‖ :=
  reg_tail_l1_bound_of_norm_sub_le k hlam
    (by have hsub : A X0 - b = -s := by rw [← h_meas]; abel
        rwa [hsub, norm_neg]) hsol

end UpperHC

/-! ### 4. Recovery Error Estimation for Regularized $L_{*-F}$ Minimization -/

section MainTheorem

/-- Threshold ratio parameter $\theta_k = \frac{\sqrt{k} + \sqrt{2} - 1}{\sqrt{k} - \sqrt{2} - 1}$.
-/
noncomputable def regTheta (k : ℕ) : ℝ :=
  (Real.sqrt (k : ℝ) + Real.sqrt 2 - 1) / (Real.sqrt (k : ℝ) - Real.sqrt 2 - 1)

/-- Definitional unfolding of `LowRankLStarF.regTheta`. -/
theorem regTheta_def (k : ℕ) :
    regTheta k = (Real.sqrt (k : ℝ) + Real.sqrt 2 - 1) / (Real.sqrt (k : ℝ) - Real.sqrt 2 - 1) :=
  rfl

/-- Auxiliary contraction parameter
$\hat{\beta}_1(t, \delta) = (\sqrt{2} - 1)\beta_1(t, \delta) + 1$. -/
noncomputable def regHatBeta1 (t : ℕ) (δ : ℝ) : ℝ := (Real.sqrt 2 - 1) * regBeta1 t δ + 1

/-- Definitional unfolding of `LowRankLStarF.regHatBeta1`. -/
theorem regHatBeta1_def (t : ℕ) (δ : ℝ) : regHatBeta1 t δ = (Real.sqrt 2 - 1) * regBeta1 t δ + 1 :=
  rfl

/-- Shifted residual scaling parameter
$\hat{\gamma}_1 = \sqrt{k}\gamma_1(\delta) + \frac{\varepsilon}{\lambda}$. -/
noncomputable def regHatGamma1 (k : ℕ) (δ ε lam : ℝ) : ℝ :=
  Real.sqrt (k : ℝ) * regGamma1 δ + ε / lam

/-- Definitional unfolding of `LowRankLStarF.regHatGamma1`. -/
theorem regHatGamma1_def (k : ℕ) (δ ε lam : ℝ) :
    regHatGamma1 k δ ε lam = Real.sqrt (k : ℝ) * regGamma1 δ + ε / lam := rfl

/-- Combined residual coefficient
$\xi_1 = \sqrt{2k}\gamma_1(\delta) + \hat{\beta}_1(t, \delta)\frac{\varepsilon}{\lambda}$. -/
noncomputable def regXi1 (k t : ℕ) (δ ε lam : ℝ) : ℝ :=
  Real.sqrt (2 * (k : ℝ)) * regGamma1 δ + regHatBeta1 t δ * (ε / lam)

/-- Definitional unfolding of `LowRankLStarF.regXi1`. -/
theorem regXi1_def (k t : ℕ) (δ ε lam : ℝ) :
    regXi1 k t δ ε lam = Real.sqrt (2 * (k : ℝ)) * regGamma1 δ + regHatBeta1 t δ * (ε / lam) := rfl

/-- Stability margin parameter
$\kappa_1 = 1 - \frac{\hat{\beta}_1\hat{\gamma}_1 + \xi_1}{\sqrt{k}(1 - \beta_1)\hat{\gamma}_1}$. -/
noncomputable def regKappa1 (k t : ℕ) (δ ε lam : ℝ) : ℝ :=
  1 - (regHatBeta1 t δ * regHatGamma1 k δ ε lam + regXi1 k t δ ε lam) /
    (Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * regHatGamma1 k δ ε lam)

/-- Definitional unfolding of `LowRankLStarF.regKappa1`. -/
theorem regKappa1_def (k t : ℕ) (δ ε lam : ℝ) :
    regKappa1 k t δ ε lam = 1 - (regHatBeta1 t δ * regHatGamma1 k δ ε lam + regXi1 k t δ ε lam) /
      (Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * regHatGamma1 k δ ε lam) := rfl

/-- Nuclear-norm recovery error coefficient
$C_1 = \frac{2(\hat{\beta}_1\hat{\gamma}_1 + \xi_1)}{\sqrt{k}(1 - \beta_1)\hat{\gamma}_1\kappa_1}$.
-/
noncomputable def regC1 (k t : ℕ) (δ ε lam : ℝ) : ℝ :=
  2 * (regHatBeta1 t δ * regHatGamma1 k δ ε lam + regXi1 k t δ ε lam) /
    (Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * regHatGamma1 k δ ε lam * regKappa1 k t δ ε lam)

/-- Definitional unfolding of `LowRankLStarF.regC1`. -/
theorem regC1_def (k t : ℕ) (δ ε lam : ℝ) :
    regC1 k t δ ε lam = 2 * (regHatBeta1 t δ * regHatGamma1 k δ ε lam + regXi1 k t δ ε lam) /
      (Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * regHatGamma1 k δ ε lam * regKappa1 k t δ ε lam) :=
  rfl

/-- Regularization-parameter error coefficient
$C_2 = \frac{2\xi_1\hat{\gamma}_1}{\sqrt{k}(1 - \beta_1)\kappa_1}$. -/
noncomputable def regC2 (k t : ℕ) (δ ε lam : ℝ) : ℝ :=
  2 * regXi1 k t δ ε lam * regHatGamma1 k δ ε lam /
    (Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * regKappa1 k t δ ε lam)

/-- Definitional unfolding of `LowRankLStarF.regC2`. -/
theorem regC2_def (k t : ℕ) (δ ε lam : ℝ) :
    regC2 k t δ ε lam = 2 * regXi1 k t δ ε lam * regHatGamma1 k δ ε lam /
      (Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * regKappa1 k t δ ε lam) := rfl

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  refine (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 2)).mp ?_
  rw [one_pow, Real.sq_sqrt zero_le_two]; norm_num

private lemma sqrt_k_sub_sqrt_two_sub_one_pos {k : ℕ} (hk : 6 ≤ k) :
    0 < Real.sqrt (k : ℝ) - Real.sqrt 2 - 1 := by
  have h2sqrt2_lt_3 : 2 * Real.sqrt 2 < 3 := by
    refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hsqrt6 : Real.sqrt 2 + 1 < Real.sqrt 6 := by
    refine (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg 6)).mp ?_
    rw [add_sq, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; linarith
  linarith [Real.sqrt_le_sqrt (by exact_mod_cast hk : (6 : ℝ) ≤ k)]

/-- For `6 ≤ k`, `1 < regTheta k`. -/
theorem one_lt_regTheta {k : ℕ} (hk : 6 ≤ k) : 1 < regTheta k := by
  rw [regTheta_def, one_lt_div (sqrt_k_sub_sqrt_two_sub_one_pos hk)]; linarith [one_lt_sqrt_two]

/-- Strict positivity `0 < regTheta k` for `6 ≤ k`. -/
theorem regTheta_pos {k : ℕ} (hk : 6 ≤ k) : 0 < regTheta k :=
  zero_lt_one.trans (one_lt_regTheta hk)

/-- If `6 ≤ k`, `1 < t`, `0 ≤ δ`, and `δ < √((t - 1) / (t + regTheta k ^ 2 - 1))`, then
`δ < 1`, `regBeta1 t δ * regTheta k < 1`, and `regBeta1 t δ < 1`. -/
theorem regBeta1_lt_one_of_lt_threshold {k t : ℕ} {δ : ℝ} (hk : 6 ≤ k) (ht : 1 < t) (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1))) :
    δ < 1 ∧ regBeta1 t δ * regTheta k < 1 ∧ regBeta1 t δ < 1 := by
  have hθ_gt1 : 1 < regTheta k := one_lt_regTheta hk
  have hθ_pos : 0 < regTheta k := zero_lt_one.trans hθ_gt1
  have hθ2_gt1 : 1 < regTheta k ^ 2 := by nlinarith
  have ht1_pos : 0 < (t : ℝ) - 1 := by linarith [show (1 : ℝ) < t by exact_mod_cast ht]
  have hden_pos : 0 < (t : ℝ) + regTheta k ^ 2 - 1 := by linarith
  have hthresh_lt1 : Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1)) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg ht1_pos.le hden_pos.le)
      ((div_lt_one hden_pos).mpr (by linarith))
  have hδ1 : δ < 1 := hδ.trans hthresh_lt1
  have hδ_sq : δ ^ 2 < ((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1) :=
    Real.sq_sqrt (div_nonneg ht1_pos.le hden_pos.le) ▸ (sq_lt_sq₀ hδ0 (Real.sqrt_nonneg _)).mpr hδ
  have hcross : δ ^ 2 * regTheta k ^ 2 < ((t : ℝ) - 1) * (1 - δ ^ 2) := by
    nlinarith [(lt_div_iff₀ hden_pos).mp hδ_sq]
  have hprod_pos : 0 < ((t : ℝ) - 1) * (1 - δ ^ 2) := mul_pos ht1_pos (by nlinarith)
  have hβθ_lt1 : regBeta1 t δ * regTheta k < 1 := by
    refine (sq_lt_sq₀ (mul_nonneg (regBeta1_nonneg hδ0) hθ_pos.le) zero_le_one).mp ?_
    rw [regBeta1_def, div_mul_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hprod_pos.le, one_pow]
    exact (div_lt_one hprod_pos).mpr hcross
  exact ⟨hδ1, hβθ_lt1, by nlinarith [regBeta1_nonneg (t := t) hδ0]⟩

/-- Lower bound `1 ≤ regHatBeta1 t δ` for `0 ≤ δ`. -/
theorem one_le_regHatBeta1 {t : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) : 1 ≤ regHatBeta1 t δ := by
  rw [regHatBeta1_def]; nlinarith [one_lt_sqrt_two, regBeta1_nonneg (t := t) hδ0]

/-- Upper bound `regHatBeta1 t δ < √2` whenever `regBeta1 t δ < 1`. -/
theorem regHatBeta1_lt_sqrt_two {t : ℕ} {δ : ℝ} (hβ : regBeta1 t δ < 1) :
    regHatBeta1 t δ < Real.sqrt 2 := by rw [regHatBeta1_def]; nlinarith [one_lt_sqrt_two]

/-- Strict positivity `0 < regHatGamma1 k δ ε lam` for `1 ≤ k`, `0 ≤ δ < 1`, `0 ≤ ε`, and
`0 < lam`. -/
theorem regHatGamma1_pos {k : ℕ} {δ ε lam : ℝ} (hk : 1 ≤ k) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε : 0 ≤ ε) (hlam : 0 < lam) : 0 < regHatGamma1 k δ ε lam := by
  rw [regHatGamma1_def]; exact add_pos_of_pos_of_nonneg
    (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hk)) (regGamma1_pos (by linarith) hδ1))
    (div_nonneg hε hlam.le)

/-- Strict positivity `0 < regXi1 k t δ ε lam` for `1 ≤ k`, `0 ≤ δ < 1`, `0 ≤ ε`, and `0 < lam`.
-/
theorem regXi1_pos {k t : ℕ} {δ ε lam : ℝ} (hk : 1 ≤ k) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε : 0 ≤ ε) (hlam : 0 < lam) : 0 < regXi1 k t δ ε lam := by
  rw [regXi1_def]; have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  exact add_pos_of_pos_of_nonneg
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (regGamma1_pos (by linarith) hδ1))
    (mul_nonneg (zero_le_one.trans (one_le_regHatBeta1 hδ0)) (div_nonneg hε hlam.le))

/-- Upper bound `regXi1 k t δ ε lam ≤ √2 * regHatGamma1 k δ ε lam` when `regBeta1 t δ < 1`,
`0 ≤ ε`, and `0 < lam`. -/
theorem regXi1_le_sqrt_two_mul_regHatGamma1 {k t : ℕ} {δ ε lam : ℝ}
    (hβ : regBeta1 t δ < 1) (hε : 0 ≤ ε) (hlam : 0 < lam) :
    regXi1 k t δ ε lam ≤ Real.sqrt 2 * regHatGamma1 k δ ε lam := by
  rw [regXi1_def, regHatGamma1_def, Real.sqrt_mul zero_le_two (k : ℝ)]
  nlinarith [(regHatBeta1_lt_sqrt_two hβ).le, div_nonneg hε hlam.le]

/-- Strict positivity `0 < regKappa1 k t δ ε lam` when `6 ≤ k`, `1 < t`, `0 ≤ δ`,
`δ < √((t - 1) / (t + regTheta k ^ 2 - 1))`, `0 ≤ ε`, and `0 < lam`. -/
theorem regKappa1_pos {k t : ℕ} {δ ε lam : ℝ} (hk : 6 ≤ k) (ht : 1 < t) (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1)))
    (hε : 0 ≤ ε) (hlam : 0 < lam) : 0 < regKappa1 k t δ ε lam := by
  obtain ⟨hδ1, hβθ_lt1, hβ_lt1⟩ := regBeta1_lt_one_of_lt_threshold hk ht hδ0 hδ
  have hk1 : 1 ≤ k := by omega
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk1)
  have h1mβ_pos : 0 < 1 - regBeta1 t δ := sub_pos.mpr hβ_lt1
  have hγhat_pos : 0 < regHatGamma1 k δ ε lam := regHatGamma1_pos hk1 hδ0 hδ1 hε hlam
  have hξ_le := regXi1_le_sqrt_two_mul_regHatGamma1 (k := k) hβ_lt1 hε hlam
  have hden_pos : 0 < Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * regHatGamma1 k δ ε lam :=
    mul_pos (mul_pos hsqrtk_pos h1mβ_pos) hγhat_pos
  have hβ_lin : regBeta1 t δ * (Real.sqrt (k : ℝ) + Real.sqrt 2 - 1) <
      Real.sqrt (k : ℝ) - Real.sqrt 2 - 1 := by
    rw [regTheta_def, ← mul_div_assoc] at hβθ_lt1
    exact (div_lt_one (sqrt_k_sub_sqrt_two_sub_one_pos hk)).mp hβθ_lt1
  have hsum_lt : regHatBeta1 t δ + Real.sqrt 2 < Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) := by
    rw [regHatBeta1_def]; linarith
  have hnum_lt := (by linarith : regHatBeta1 t δ * regHatGamma1 k δ ε lam + regXi1 k t δ ε lam ≤
    (regHatBeta1 t δ + Real.sqrt 2) * regHatGamma1 k δ ε lam).trans_lt
    (mul_lt_mul_of_pos_right hsum_lt hγhat_pos)
  rw [regKappa1_def, sub_pos]; exact (div_lt_one hden_pos).mpr hnum_lt

/-- Strict positivity `0 < regC1 k t δ ε lam` under the regularized recovery threshold. -/
theorem regC1_pos {k t : ℕ} {δ ε lam : ℝ} (hk : 6 ≤ k) (ht : 1 < t) (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1)))
    (hε : 0 ≤ ε) (hlam : 0 < lam) : 0 < regC1 k t δ ε lam := by
  obtain ⟨hδ1, _, hβ_lt1⟩ := regBeta1_lt_one_of_lt_threshold hk ht hδ0 hδ
  have hk1 : 1 ≤ k := by omega
  have hγ := regHatGamma1_pos hk1 hδ0 hδ1 hε hlam
  rw [regC1_def]
  exact div_pos (mul_pos zero_lt_two
    (add_pos (mul_pos (zero_lt_one.trans_le (one_le_regHatBeta1 hδ0)) hγ)
      (regXi1_pos hk1 hδ0 hδ1 hε hlam)))
    (mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hk1)) (sub_pos.mpr hβ_lt1))
      hγ) (regKappa1_pos hk ht hδ0 hδ hε hlam))

/-- Strict positivity `0 < regC2 k t δ ε lam` under the regularized recovery threshold. -/
theorem regC2_pos {k t : ℕ} {δ ε lam : ℝ} (hk : 6 ≤ k) (ht : 1 < t) (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1)))
    (hε : 0 ≤ ε) (hlam : 0 < lam) : 0 < regC2 k t δ ε lam := by
  obtain ⟨hδ1, _, hβ_lt1⟩ := regBeta1_lt_one_of_lt_threshold hk ht hδ0 hδ
  have hk1 : 1 ≤ k := by omega
  rw [regC2_def]
  exact div_pos (mul_pos (mul_pos zero_lt_two (regXi1_pos hk1 hδ0 hδ1 hε hlam))
    (regHatGamma1_pos hk1 hδ0 hδ1 hε hlam))
    (mul_pos (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hk1)) (sub_pos.mpr hβ_lt1))
      (regKappa1_pos hk ht hδ0 hδ hε hlam))

private lemma sum_le_sqrt_card_mul_sqrt_sum_sq {d : ℕ} (S : Finset (Fin d)) {f : Fin d → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, f i ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, f i ^ 2) := by
  have hcs := Matrix.vecL1NormOn_le_sqrt_card_mul_vecL2Norm S (fun i ↦ if i ∈ S then f i else 0)
  have hl1 : PaperLib.Matrix.vecL1NormOn S (fun i ↦ if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
    rw [PaperLib.Matrix.vecL1NormOn_def]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi, abs_of_nonneg (hf i hi)]
  have hl2 : Matrix.vecL2Norm (fun i ↦ if i ∈ S then f i else 0) =
      Real.sqrt (∑ i ∈ S, f i ^ 2) := by
    rw [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def]; congr 1
    simp only [ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rwa [hl1, hl2] at hcs

private lemma reg_error_from_scalar_bounds {k t : ℕ} {δ ε lam RΓ RΓc L1Γ L1Γc fH nX0 nAH : ℝ}
    (hk : 6 ≤ k) (ht : 1 < t) (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1)))
    (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hRΓ_nn : 0 ≤ RΓ) (hRΓc_nn : 0 ≤ RΓc) (hL1Γc_nn : 0 ≤ L1Γc)
    (hfH_nn : 0 ≤ fH) (hnX0_nn : 0 ≤ nX0) (hnAH_nn : 0 ≤ nAH)
    (hpyth : fH ^ 2 = RΓ ^ 2 + RΓc ^ 2) (hL1Γ_le : L1Γ ≤ Real.sqrt (k : ℝ) * RΓ)
    (hupper_hT : RΓ ≤ (regBeta1 t δ / Real.sqrt (k : ℝ)) * L1Γc + regGamma1 δ * nAH)
    (htail_l1 : L1Γc ≤ 2 * nX0 + L1Γ + fH + (ε / lam) * nAH)
    (hRΓc_le : RΓc ≤ RΓ + (2 * nX0 + fH + (ε / lam) * nAH) / Real.sqrt (k : ℝ))
    (hres_sq : nAH ^ 2 - 2 * ε * nAH ≤ 2 * lam * (2 * nX0 + L1Γ - L1Γc + fH)) :
    fH ≤ regC1 k t δ ε lam * nX0 + regC2 k t δ ε lam * lam := by
  obtain ⟨hδ1, _, hβ_lt1⟩ := regBeta1_lt_one_of_lt_threshold hk ht hδ0 hδ
  have hk1 : 1 ≤ k := by omega
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk1)
  have h1mβ_pos : 0 < 1 - regBeta1 t δ := sub_pos.mpr hβ_lt1
  have hβ_nn : 0 ≤ regBeta1 t δ := regBeta1_nonneg hδ0
  have hγhat_pos : 0 < regHatGamma1 k δ ε lam := regHatGamma1_pos hk1 hδ0 hδ1 hε hlam
  have hξ_pos : 0 < regXi1 k t δ ε lam := regXi1_pos hk1 hδ0 hδ1 hε hlam
  have hκ_pos : 0 < regKappa1 k t δ ε lam := regKappa1_pos hk ht hδ0 hδ hε hlam
  let ω := 2 * nX0 + fH
  have hω_nn : 0 ≤ ω := by positivity
  have hη_nn : 0 ≤ ε / lam := div_nonneg hε hlam.le
  have hmul_hT : Real.sqrt (k : ℝ) * RΓ ≤
      regBeta1 t δ * L1Γc + Real.sqrt (k : ℝ) * regGamma1 δ * nAH :=
    (mul_le_mul_of_nonneg_left hupper_hT hsqrtk_pos.le).trans_eq (by field_simp [hsqrtk_pos.ne'])
  have hRΓ_bound : Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * RΓ ≤
      (regBeta1 t δ * (ε / lam) + Real.sqrt (k : ℝ) * regGamma1 δ) * nAH + regBeta1 t δ * ω := by
    have hL1_step : regBeta1 t δ * L1Γc ≤
        regBeta1 t δ * (ω + Real.sqrt (k : ℝ) * RΓ + (ε / lam) * nAH) :=
      mul_le_mul_of_nonneg_left (by dsimp [ω]; linarith) hβ_nn
    linarith
  have hfrob_step : fH ≤ Real.sqrt 2 * RΓ + (ω + (ε / lam) * nAH) / Real.sqrt (k : ℝ) := by
    let u_aux := (ω + (ε / lam) * nAH) / Real.sqrt (k : ℝ)
    have hu_nn : 0 ≤ u_aux := div_nonneg (by positivity) hsqrtk_pos.le
    refine (sq_le_sq₀ hfH_nn (by positivity)).mp ?_
    have hRΓc_sq : RΓc ^ 2 ≤ (RΓ + u_aux) ^ 2 := pow_le_pow_left₀ hRΓc_nn hRΓc_le 2
    have halg : RΓ ^ 2 + (RΓ + u_aux) ^ 2 ≤ (Real.sqrt 2 * RΓ + u_aux) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      nlinarith [one_lt_sqrt_two, mul_nonneg hRΓ_nn hu_nn]
    linarith
  have hvert_h : Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * fH ≤
      regXi1 k t δ ε lam * nAH + regHatBeta1 t δ * ω := by
    calc Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * fH
        ≤ Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) *
            (Real.sqrt 2 * RΓ + (ω + (ε / lam) * nAH) / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrob_step (mul_pos hsqrtk_pos h1mβ_pos).le
      _ = Real.sqrt 2 * (Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * RΓ) +
            (1 - regBeta1 t δ) * (ω + (ε / lam) * nAH) := by field_simp [hsqrtk_pos.ne']
      _ ≤ Real.sqrt 2 *
            ((regBeta1 t δ * (ε / lam) + Real.sqrt (k : ℝ) * regGamma1 δ) * nAH +
              regBeta1 t δ * ω) +
            (1 - regBeta1 t δ) * (ω + (ε / lam) * nAH) :=
          add_le_add (mul_le_mul_of_nonneg_left hRΓ_bound (Real.sqrt_nonneg 2)) le_rfl
      _ = regXi1 k t δ ε lam * nAH + regHatBeta1 t δ * ω := by
          rw [regXi1_def, regHatBeta1_def, Real.sqrt_mul zero_le_two (k : ℝ)]; ring
  have hAH_bound : nAH ≤ 2 * regHatGamma1 k δ ε lam * lam + ω / regHatGamma1 k δ ε lam := by
    have hL1Γ_hT : L1Γ ≤ regBeta1 t δ * L1Γc + Real.sqrt (k : ℝ) * regGamma1 δ * nAH :=
      hL1Γ_le.trans hmul_hT
    have hγ_lam : 2 * regHatGamma1 k δ ε lam * lam * nAH =
        2 * lam * (Real.sqrt (k : ℝ) * regGamma1 δ * nAH) + 2 * ε * nAH := by
      rw [regHatGamma1_def]; field_simp [hlam.ne']
    have hlin_rhs : 2 * lam * (2 * nX0 + L1Γ - L1Γc + fH) ≤
        2 * lam * (ω + Real.sqrt (k : ℝ) * regGamma1 δ * nAH) :=
      mul_le_mul_of_nonneg_left
        (by dsimp [ω]; linarith [mul_nonneg h1mβ_pos.le hL1Γc_nn]) (by positivity)
    have hquad_AH : nAH ^ 2 - 2 * regHatGamma1 k δ ε lam * lam * nAH - 2 * lam * ω ≤ 0 := by
      linarith
    rw [add_comm]
    refine le_add_of_factor_nonpos (div_nonneg hω_nn hγhat_pos.le) (by positivity) ?_
    have hfact : (nAH - (ω / regHatGamma1 k δ ε lam + 2 * regHatGamma1 k δ ε lam * lam)) *
        (nAH + ω / regHatGamma1 k δ ε lam) =
        (nAH ^ 2 - 2 * regHatGamma1 k δ ε lam * lam * nAH - 2 * lam * ω) -
          (ω / regHatGamma1 k δ ε lam) ^ 2 := by field_simp [hγhat_pos.ne']; ring
    linarith [sq_nonneg (ω / regHatGamma1 k δ ε lam)]
  have hsub_AH := hvert_h.trans (add_le_add (mul_le_mul_of_nonneg_left hAH_bound hξ_pos.le) le_rfl)
  let D := Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * regHatGamma1 k δ ε lam
  have hDK_pos : 0 < D * regKappa1 k t δ ε lam :=
    mul_pos (mul_pos (mul_pos hsqrtk_pos h1mβ_pos) hγhat_pos) hκ_pos
  have hcleared : fH * (D * regKappa1 k t δ ε lam) ≤
      2 * (regHatBeta1 t δ * regHatGamma1 k δ ε lam + regXi1 k t δ ε lam) * nX0 +
        2 * regXi1 k t δ ε lam * regHatGamma1 k δ ε lam ^ 2 * lam := by
    have hDK_eq : D * regKappa1 k t δ ε lam =
        D - (regHatBeta1 t δ * regHatGamma1 k δ ε lam + regXi1 k t δ ε lam) := by
      dsimp [D]; rw [regKappa1_def]; field_simp [hsqrtk_pos.ne', h1mβ_pos.ne', hγhat_pos.ne']
    have hmul_γ := mul_le_mul_of_nonneg_left hsub_AH hγhat_pos.le
    have hrhs_expand : regHatGamma1 k δ ε lam *
        (regXi1 k t δ ε lam * (2 * regHatGamma1 k δ ε lam * lam + ω / regHatGamma1 k δ ε lam) +
          regHatBeta1 t δ * ω) =
        (regHatBeta1 t δ * regHatGamma1 k δ ε lam + regXi1 k t δ ε lam) * (2 * nX0 + fH) +
          2 * regXi1 k t δ ε lam * regHatGamma1 k δ ε lam ^ 2 * lam := by
      dsimp [ω]; field_simp [hγhat_pos.ne']; ring
    have hlhs_eq : regHatGamma1 k δ ε lam * (Real.sqrt (k : ℝ) * (1 - regBeta1 t δ) * fH) =
        fH * D := by dsimp [D]; ring
    rw [hDK_eq, mul_sub]; linarith
  refine ((le_div_iff₀ hDK_pos).mpr hcleared).trans_eq ?_
  dsimp [D]; rw [regC1_def, regC2_def]
  field_simp [hsqrtk_pos.ne', h1mβ_pos.ne', hγhat_pos.ne', hκ_pos.ne']

/-- Regularized $L_{*-F}$ recovery error bound under `Matrix.HasRankRIP A (t * k) δ`: if $k \ge 6$,
$t > 1$, $A(X^o) + s = b$ with $\|s\|_2 \le \varepsilon$, $0 < \lambda$, $X^*$ globally minimizes
$\mathcal{J}_\lambda(X)$, and $\delta < \sqrt{\frac{t - 1}{t + \theta_k^2 - 1}}$, then
$\|X^* - X^o\|_F \le C_1 \|X^o\|_* + C_2 \lambda$. -/
theorem frobNorm_sub_le_of_isRegLStarFSol {m n l k t : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b s : EuclideanSpace ℝ (Fin l)} {X0 Xstar : Matrix (Fin m) (Fin n) ℝ}
    {δ ε lam : ℝ} (hk : 6 ≤ k) (ht : 1 < t)
    (hA : Matrix.HasRankRIP A (t * k) δ)
    (hδ : δ < Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1)))
    (h_meas : A X0 + s = b) (hs : ‖s‖ ≤ ε) (hlam : 0 < lam)
    (hsol : IsRegLStarFSol A b lam Xstar) :
    frobNorm (Xstar - X0) ≤
      regC1 k t δ ε lam * Matrix.nuclearNorm X0 + regC2 k t δ ε lam * lam := by
  have hk1 : 1 ≤ k := by omega
  have hε : 0 ≤ ε := (norm_nonneg s).trans hs
  obtain ⟨hδ1, _, _⟩ := regBeta1_lt_one_of_lt_threshold hk ht hA.nonneg hδ
  let H := Xstar - X0; let h := singularValuesVec H; let Γ := topKSupport k h
  have hΓ_card : Γ.card ≤ k := card_topKSupport_le k h
  have hpyth : frobNorm H ^ 2 =
      Real.sqrt (∑ i ∈ Γ, h i ^ 2) ^ 2 + Real.sqrt (∑ j ∉ Γ, h j ^ 2) ^ 2 := by
    rw [frobNorm_sq_eq_sum_sq_singularValuesVec H,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), add_comm]
    exact (Finset.sum_compl_add_sum Γ fun i ↦ h i ^ 2).symm
  have hL1Γ_le : ∑ i ∈ Γ, h i ≤ Real.sqrt (k : ℝ) * Real.sqrt (∑ i ∈ Γ, h i ^ 2) :=
    (sum_le_sqrt_card_mul_sqrt_sum_sq Γ fun i _ ↦ singularValuesVec_nonneg H i).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hΓ_card))
        (Real.sqrt_nonneg _))
  have hupper_hT : Real.sqrt (∑ i ∈ Γ, h i ^ 2) ≤
      (regBeta1 t δ / Real.sqrt (k : ℝ)) * (∑ j ∉ Γ, h j) + regGamma1 δ * ‖A H‖ := by
    have hraw := l2Norm_restrict_le_upper_hT hk1 ht hA hδ1 hΓ_card H
    rwa [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (singularValuesVec_nonneg H j)] at hraw
  have htail_l1 := reg_tail_l1_bound k hlam h_meas hs hsol
  have hRΓc_le : Real.sqrt (∑ j ∉ Γ, h j ^ 2) ≤ Real.sqrt (∑ i ∈ Γ, h i ^ 2) +
      (2 * Matrix.nuclearNorm X0 + frobNorm H + (ε / lam) * ‖A H‖) / Real.sqrt (k : ℝ) := by
    refine l2Norm_compl_topKSupport_le_of_sum_add_le hk1
      (add_nonneg (add_nonneg (mul_nonneg zero_le_two (Matrix.nuclearNorm_nonneg X0))
        (frobNorm_nonneg H)) (mul_nonneg (div_nonneg hε hlam.le) (norm_nonneg _))) ?_
    rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (singularValuesVec_nonneg H j),
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (singularValuesVec_nonneg H i)]
    dsimp only at htail_l1; linarith
  exact reg_error_from_scalar_bounds hk ht hA.nonneg hδ hε hlam
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ singularValuesVec_nonneg H j)
    (frobNorm_nonneg H) (Matrix.nuclearNorm_nonneg X0) (norm_nonneg _)
    hpyth hL1Γ_le hupper_hT htail_l1 hRΓc_le (reg_residual_sq_bound k hlam h_meas hs hsol)

/-- Residual-ball variant of `LowRankLStarF.frobNorm_sub_le_of_isRegLStarFSol`. -/
theorem frobNorm_sub_le_of_isRegLStarFSol_norm_sub_le {m n l k t : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X0 Xstar : Matrix (Fin m) (Fin n) ℝ}
    {δ ε lam : ℝ} (hk : 6 ≤ k) (ht : 1 < t) (hA : Matrix.HasRankRIP A (t * k) δ)
    (hδ : δ < Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1)))
    (h_res : ‖A X0 - b‖ ≤ ε) (hlam : 0 < lam) (hsol : IsRegLStarFSol A b lam Xstar) :
    frobNorm (Xstar - X0) ≤
      regC1 k t δ ε lam * Matrix.nuclearNorm X0 + regC2 k t δ ε lam * lam :=
  frobNorm_sub_le_of_isRegLStarFSol hk ht hA hδ (s := b - A X0) (by abel)
    (by rwa [norm_sub_rev]) hlam hsol

/-- Regularized $L_{*-F}$ recovery error bound stated with `Matrix.rankIsometryConstant A (t * k)`
under $\delta_{tk}(A) < \sqrt{\frac{t - 1}{t + \theta_k^2 - 1}}$. -/
theorem frobNorm_sub_le_of_isRegLStarFSol_rankIsometryConstant {m n l k t : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b s : EuclideanSpace ℝ (Fin l)} {X0 Xstar : Matrix (Fin m) (Fin n) ℝ}
    {ε lam : ℝ} (hk : 6 ≤ k) (ht : 1 < t)
    (hδ : Matrix.rankIsometryConstant A (t * k) <
      Real.sqrt (((t : ℝ) - 1) / ((t : ℝ) + regTheta k ^ 2 - 1)))
    (h_meas : A X0 + s = b) (hs : ‖s‖ ≤ ε) (hlam : 0 < lam) (hsol : IsRegLStarFSol A b lam Xstar) :
    let δ := Matrix.rankIsometryConstant A (t * k)
    frobNorm (Xstar - X0) ≤
      regC1 k t δ ε lam * Matrix.nuclearNorm X0 + regC2 k t δ ε lam * lam :=
  frobNorm_sub_le_of_isRegLStarFSol hk ht (Matrix.hasRankRIP_rankIsometryConstant A (t * k))
    hδ h_meas hs hlam hsol

/-- Non-degenerate intended-domain witness on $180 \times 180$ matrices for
`LowRankLStarF.frobNorm_sub_le_of_isRegLStarFSol_rankIsometryConstant` at $(k, t) = (9, 2)$ using
the underdetermined trace-centering projection `Matrix.traceZeroProjVec 180`: `A 1 = 0` (`1 ≠ 0`),
`0 < δ₁₈ = 1 / 10 < √(1 / (1 + θ₉²))`, `X0.rank = 2`, `s ≠ 0`, `‖s‖ ≤ 1`, `lam = 1 > 0`, and
`Xstar` is a global regularized minimizer. -/
theorem exists_reg_recovery_witness_traceZeroProjVec :
    let m : ℕ := 180
    let n : ℕ := 180
    let l : ℕ := 180 * 180 - 1
    ∃ (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
      (b s : EuclideanSpace ℝ (Fin l)) (X0 Xstar : Matrix (Fin m) (Fin n) ℝ),
      A 1 = 0 ∧ (1 : Matrix (Fin m) (Fin n) ℝ) ≠ 0 ∧
      X0.rank = 2 ∧ s ≠ 0 ∧ ‖s‖ ≤ 1 ∧
      0 < Matrix.rankIsometryConstant A (2 * 9) ∧
      Matrix.rankIsometryConstant A (2 * 9) <
        Real.sqrt (((2 : ℝ) - 1) / ((2 : ℝ) + regTheta 9 ^ 2 - 1)) ∧
      A X0 + s = b ∧ IsRegLStarFSol A b 1 Xstar ∧
      frobNorm (Xstar - X0) ≤
        regC1 9 2 (Matrix.rankIsometryConstant A (2 * 9)) 1 1 * Matrix.nuclearNorm X0 +
          regC2 9 2 (Matrix.rankIsometryConstant A (2 * 9)) 1 1 * 1 := by
  let A : Matrix (Fin 180) (Fin 180) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (180 * 180 - 1)) :=
    Matrix.traceZeroProjVec 180
  have hA1 : A 1 = 0 := by
    rw [← norm_eq_zero, Matrix.norm_traceZeroProjVec, norm_eq_zero, Matrix.traceZeroProj_apply,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  have h1_ne : (1 : Matrix (Fin 180) (Fin 180) ℝ) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    norm_num at h00
  have hδ18 : Matrix.rankIsometryConstant A (2 * 9) = 1 / 10 := by
    rw [show 2 * 9 = 18 by norm_num, Matrix.rankIsometryConstant_traceZeroProjVec,
      Matrix.rankIsometryConstant_traceZeroProj_of_le (by omega) (by omega)]
    norm_num
  have hδ1 : Matrix.rankIsometryConstant A 1 < 1 := by
    rw [Matrix.rankIsometryConstant_traceZeroProjVec_one (by omega)]
    norm_num
  have hδ_lt : Matrix.rankIsometryConstant A (2 * 9) <
      Real.sqrt (((2 : ℝ) - 1) / ((2 : ℝ) + regTheta 9 ^ 2 - 1)) := by
    rw [hδ18]
    have hsqrt9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
      rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have htheta_nn : 0 ≤ regTheta 9 := by
      rw [regTheta_def, hsqrt9]
      exact div_nonneg (by linarith) (by linarith)
    have htheta_lt : regTheta 9 < 7 := by
      rw [regTheta_def, hsqrt9, div_lt_iff₀ (by linarith)]
      linarith
    have htheta_sq : regTheta 9 ^ 2 < 49 := by nlinarith
    have hden_pos : 0 < (2 : ℝ) + regTheta 9 ^ 2 - 1 := by nlinarith [sq_nonneg (regTheta 9)]
    have hdiv_gt : (1 / 10 : ℝ) ^ 2 < ((2 : ℝ) - 1) / ((2 : ℝ) + regTheta 9 ^ 2 - 1) := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    exact Real.sqrt_lt_sqrt (by positivity) hdiv_gt
  let X0 : Matrix (Fin 180) (Fin 180) ℝ :=
    rectDiag 180 180 (fun i ↦ if i.1 < 2 then 1 else 0)
  have hX0_ne : X0 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [X0, rectDiag_apply] at h00
  have hX0_rank : X0.rank = 2 := by
    have hrew : X0 = (1 : Matrix (Fin 180) (Fin 180) ℝ) *
        rectDiag 180 180 (fun i ↦ if i.1 < 2 then 1 else 0) *
        (1 : Matrix (Fin 180) (Fin 180) ℝ)ᵀ := by simp [X0]
    rw [hrew, rank_mul_rectDiag_mul_transpose (OneMemClass.one_mem _) (OneMemClass.one_mem _)]
    have hflt : (Finset.univ.filter fun k : Fin (min 180 180) ↦
        (if k.1 < 2 then (1 : ℝ) else 0) ≠ 0) =
        Finset.univ.filter fun k : Fin (min 180 180) ↦ k.1 < 2 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hk <;> simp [hk]
    rw [hflt, Fin.card_filter_val_lt]
    norm_num
  have hAX0_ne : A X0 ≠ 0 := fun hAX0 ↦ hX0_ne <|
    Matrix.eq_zero_of_apply_eq_zero_of_rankIsometryConstant_lt_one (r := 2 * 9)
      (by rw [hδ18]; norm_num) (by omega) hAX0
  have hAX0_pos : 0 < ‖A X0‖ := norm_pos_iff.mpr hAX0_ne
  let s : EuclideanSpace ℝ (Fin (180 * 180 - 1)) := ((1 / 2 : ℝ) / ‖A X0‖) • A X0
  have hs_norm : ‖s‖ = 1 / 2 := by
    dsimp [s]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hAX0_pos),
      div_mul_cancel₀ _ hAX0_pos.ne']
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hs_norm; norm_num at hs_norm
  have hs_le : ‖s‖ ≤ 1 := by rw [hs_norm]; norm_num
  let b : EuclideanSpace ℝ (Fin (180 * 180 - 1)) := A X0 + s
  obtain ⟨Xstar, hsol⟩ := exists_isRegLStarFSol b hδ1 zero_lt_one
  exact ⟨A, b, s, X0, Xstar, hA1, h1_ne, hX0_rank, hs_ne, hs_le,
    by rw [hδ18]; norm_num, hδ_lt, rfl, hsol,
    frobNorm_sub_le_of_isRegLStarFSol_rankIsometryConstant (by omega) (by omega) hδ_lt
      rfl hs_le zero_lt_one hsol⟩

end MainTheorem

end LowRankLStarF
