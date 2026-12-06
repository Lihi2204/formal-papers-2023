

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Ming Yan, Junjie Yu, "Sorted
   L1/L2 Minimization for Sparse Signal Recovery", arXiv:2308.04125,
   https://arxiv.org/abs/2308.04125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Optimization.SparseSphere.Basic

/-!
# Sorted $L_1 / L_2$ Penalty Functional, Exponential Weights, and Bounds

This module formalizes the sorted $L_1 / L_2$ regularization model from
`main.tex`:

1. **Sorted weight vectors (`IsSortedWeight`)**: positive weights in $(0, 1]^n$ arranged
   in nondecreasing order $0 < \omega_0 \le \omega_1 \le \dots \le \omega_{n-1} \le 1$ with
   $\omega \ne \mathbf{1}$.
2. **Decreasing coordinate magnitudes (`sortedAbs`)**: the decreasing rearrangement
   $|x|_\downarrow$ of coordinate magnitudes on `EuclideanSpace ℝ (Fin n)`, including permutation
   invariance, support-truncation vanishing beyond $\|x\|_0$, $\ell_1/\ell_2$ norm identities, and
   $1$-Lipschitz continuity with respect to the Euclidean norm.
3. **Sorted $L_1 / L_2$ functional (`Papers.arxiv_2308_04125.sortedNumerator`,
   `Papers.arxiv_2308_04125.sortedDenom`, `Papers.arxiv_2308_04125.sortedL1L2`)**:
   $R_\omega(x) = \|\omega \odot |x|_\downarrow\|_1 / \|(1 - \omega) \odot |x|_\downarrow\|_2$
   for $x \ne 0$ and $R_\omega(0) = 0$, together with Hadamard-product identities under sorting
   permutations, specialization to standard $L_1 / L_2$ at $\omega \equiv 1/2$, positivity, scale
   invariance, continuity on $\mathbb{R}^n \setminus \{0\}$, and the radial asymptotic limit
   $R_\omega(x + t v) \to R_\omega(v)$ as $t \to \infty$.
4. **Exponential weight family (`expSortedWeight`)**: the truncated exponential weight
   vector $w_k = \exp(-r (t - 1 - k) / t)$ for $k < t$ and $w_k = 1$ otherwise.
5. **Boundedness, falsification of the published upper bound, and sharp repairs**:
   proof of the lower bound $\delta \le \delta \|x\|_1 / \|x\|_2 \le R_\omega(x)$, two explicit
   counterexamples refuting $R_\omega(x) \le \sqrt{\|x\|_0} \le \sqrt{n}$, and sharp repaired
   upper bounds both for $\max_i \omega_i \le \xi < 1$ (including $\xi = 1/2$) and unconditionally
   in terms of $1 - \omega_0$.

## Main declarations

* `Papers.arxiv_2308_04125.IsSortedWeight`, `Papers.arxiv_2308_04125.isSortedWeight_def`,
  `Papers.arxiv_2308_04125.isSortedWeight_iff`, `Papers.arxiv_2308_04125.IsSortedWeight.dim_pos`,
  `Papers.arxiv_2308_04125.IsSortedWeight.zero_lt_one`,
  `Papers.arxiv_2308_04125.IsSortedWeight.one_sub_zero_pos`,
  `Papers.arxiv_2308_04125.isSortedWeight_const`
* `Papers.arxiv_2308_04125.sortedAbs`, `Papers.arxiv_2308_04125.sortedAbs_def`,
  `Papers.arxiv_2308_04125.sortedAbs_antitone`, `Papers.arxiv_2308_04125.sortedAbs_smul`,
  `Papers.arxiv_2308_04125.sortedAbs_comp_perm`, `Papers.arxiv_2308_04125.sum_sortedAbs`,
  `Papers.arxiv_2308_04125.sum_sortedAbs_sq`,
  `Papers.arxiv_2308_04125.sortedAbs_eq_zero_of_l0Norm_le`,
  `Papers.arxiv_2308_04125.lipschitzWith_one_sortedAbs`,
  `Papers.arxiv_2308_04125.continuous_sortedAbs`
* `Papers.arxiv_2308_04125.sortedNumerator`, `Papers.arxiv_2308_04125.sortedDenom`,
  `Papers.arxiv_2308_04125.sortedL1L2`,
  `Papers.arxiv_2308_04125.sortedL1L2_eq_hadamard_of_antitone`,
  `Papers.arxiv_2308_04125.sortedL1L2_const_half`,
  `Papers.arxiv_2308_04125.sortedDenom_inv_smul_eq_one`,
  `Papers.arxiv_2308_04125.sortedL1L2_eq_sortedNumerator_inv_smul`,
  `Papers.arxiv_2308_04125.continuousAt_sortedL1L2`,
  `Papers.arxiv_2308_04125.continuousOn_sortedL1L2`,
  `Papers.arxiv_2308_04125.tendsto_sortedL1L2_add_smul`,
  `Papers.arxiv_2308_04125.tendsto_sortedL1L2_add_nat_smul`
* `Papers.arxiv_2308_04125.expSortedWeight`,
  `Papers.arxiv_2308_04125.isSortedWeight_expSortedWeight`,
  `Papers.arxiv_2308_04125.expSortedWeight_lower_bound`
* `Papers.arxiv_2308_04125.mul_l1Norm_div_norm_le_sortedL1L2`,
  `Papers.arxiv_2308_04125.le_sortedL1L2_of_forall_le`,
  `Papers.arxiv_2308_04125.le_sortedL1L2_of_le_weights`,
  `Papers.arxiv_2308_04125.sqrt_l0Norm_le_sqrt_dim`,
  `Papers.arxiv_2308_04125.not_sortedL1L2_le_sqrt_l0Norm_fin2`,
  `Papers.arxiv_2308_04125.not_sortedL1L2_le_sqrt_l0Norm_exp`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_div_mul_l1Norm_div_norm`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_div_mul_sqrt_l0Norm`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_sqrt_l0Norm_of_le_half`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_sum_div_one_sub_zero`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_l0Norm_div_one_sub_zero`

## Source correspondence

Read against `main.tex`:

* `\label{sec:model}`, `\eqref{eq:sorted_l1dl2}`: `Papers.arxiv_2308_04125.IsSortedWeight`,
  `Papers.arxiv_2308_04125.sortedAbs`, `Papers.arxiv_2308_04125.sortedNumerator`,
  `Papers.arxiv_2308_04125.sortedDenom`, `Papers.arxiv_2308_04125.sortedL1L2`,
  `Papers.arxiv_2308_04125.sortedNumerator_eq_hadamard_of_antitone`,
  `Papers.arxiv_2308_04125.sortedDenom_eq_hadamard_of_antitone`,
  `Papers.arxiv_2308_04125.sortedL1L2_eq_hadamard_of_antitone`,
  `Papers.arxiv_2308_04125.sortedL1L2_const_half`, `Papers.arxiv_2308_04125.sortedL1L2_smul`.
* `\eqref{eq:weight_vector}`: `Papers.arxiv_2308_04125.expSortedWeight`,
  `Papers.arxiv_2308_04125.expSortedWeight_pos`,
  `Papers.arxiv_2308_04125.expSortedWeight_le_one`,
  `Papers.arxiv_2308_04125.monotone_expSortedWeight`,
  `Papers.arxiv_2308_04125.isSortedWeight_expSortedWeight`,
  `Papers.arxiv_2308_04125.expSortedWeight_lower_bound`.
* `\eqref{lim}`: `Papers.arxiv_2308_04125.tendsto_sortedL1L2_add_smul`,
  `Papers.arxiv_2308_04125.tendsto_sortedL1L2_add_nat_smul`.
* `\label{prop:bounded penalty}`: `Papers.arxiv_2308_04125.mul_l1Norm_div_norm_le_sortedL1L2`,
  `Papers.arxiv_2308_04125.le_sortedL1L2_of_forall_le`,
  `Papers.arxiv_2308_04125.sqrt_l0Norm_le_sqrt_dim`,
  `Papers.arxiv_2308_04125.not_sortedL1L2_le_sqrt_l0Norm_fin2`,
  `Papers.arxiv_2308_04125.not_sortedL1L2_le_sqrt_l0Norm_exp`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_div_mul_l1Norm_div_norm`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_div_mul_sqrt_l0Norm`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_sqrt_l0Norm_of_le_half`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_sum_div_one_sub_zero`,
  `Papers.arxiv_2308_04125.sortedL1L2_le_l0Norm_div_one_sub_zero`.
-/

public section

namespace Papers.arxiv_2308_04125

/-! ### 1. Sorted weight vectors -/

/-- A valid sorted weight vector $\omega \in (0, 1]^n$ has strictly positive entries arranged in
nondecreasing order, bounded above by $1$, and not identically equal to $\mathbf{1}$. -/
def IsSortedWeight {n : ℕ} (ω : Fin n → ℝ) : Prop :=
  (∀ i, 0 < ω i) ∧ Monotone ω ∧ (∀ i, ω i ≤ 1) ∧ ω ≠ fun _ ↦ 1

/-- Definitional equality for `SortedL1L2.IsSortedWeight`. -/
lemma isSortedWeight_def {n : ℕ} (ω : Fin n → ℝ) :
    IsSortedWeight ω = ((∀ i, 0 < ω i) ∧ Monotone ω ∧ (∀ i, ω i ≤ 1) ∧ ω ≠ fun _ ↦ 1) := by
  rw [IsSortedWeight]

/-- Logical characterization of `SortedL1L2.IsSortedWeight`. -/
@[simp, grind =]
lemma isSortedWeight_iff {n : ℕ} (ω : Fin n → ℝ) :
    IsSortedWeight ω ↔ (∀ i, 0 < ω i) ∧ Monotone ω ∧ (∀ i, ω i ≤ 1) ∧ ω ≠ fun _ ↦ 1 := by
  rw [isSortedWeight_def]

/-- Positivity of every entry of a sorted weight vector. -/
lemma IsSortedWeight.pos {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) (i : Fin n) :
    0 < ω i :=
  (isSortedWeight_iff ω).mp hω |>.1 i

/-- Monotonicity of a sorted weight vector. -/
lemma IsSortedWeight.monotone {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) :
    Monotone ω :=
  (isSortedWeight_iff ω).mp hω |>.2.1

/-- Unit upper bound on every entry of a sorted weight vector. -/
lemma IsSortedWeight.le_one {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) (i : Fin n) :
    ω i ≤ 1 :=
  (isSortedWeight_iff ω).mp hω |>.2.2.1 i

/-- A sorted weight vector is not identically equal to $1$. -/
lemma IsSortedWeight.ne_ones {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) :
    ω ≠ fun _ ↦ 1 :=
  (isSortedWeight_iff ω).mp hω |>.2.2.2

/-- Any sorted weight vector lives in strictly positive ambient dimension $n > 0$. -/
theorem IsSortedWeight.dim_pos {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) : 0 < n := by
  by_contra h0
  have hn : n = 0 := Nat.eq_zero_of_not_pos h0
  subst hn
  exact hω.ne_ones (funext fun i ↦ Fin.elim0 i)

/-- The leading weight $\omega_0$ of any sorted weight vector is strictly less than $1$. -/
theorem IsSortedWeight.zero_lt_one {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) :
    ω ⟨0, hω.dim_pos⟩ < 1 := by
  have hex : ∃ i : Fin n, ω i ≠ 1 := by
    by_contra h
    push Not at h
    exact hω.ne_ones (funext h)
  obtain ⟨i, hi⟩ := hex
  have hlt : ω i < 1 := lt_of_le_of_ne (hω.le_one i) hi
  exact lt_of_le_of_lt (hω.monotone (Fin.le_def.mpr (Nat.zero_le _))) hlt

/-- The complementary leading denominator weight $1 - \omega_0$ is strictly positive. -/
theorem IsSortedWeight.one_sub_zero_pos {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) :
    0 < 1 - ω ⟨0, hω.dim_pos⟩ :=
  sub_pos.mpr hω.zero_lt_one

/-- A constant vector $c \cdot \mathbf{1}$ in positive dimension with $0 < c < 1$ is a sorted
weight vector. -/
theorem isSortedWeight_const {n : ℕ} {c : ℝ} (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) :
    IsSortedWeight (fun _ : Fin n ↦ c) := by
  rw [isSortedWeight_iff]
  refine ⟨fun _ ↦ hc0, fun _ _ _ ↦ le_rfl, fun _ ↦ hc1.le, fun h ↦ ?_⟩
  have h0 := congr_fun h ⟨0, hn⟩
  linarith

/-! ### 2. Decreasing coordinate magnitudes -/

/-- Decreasing rearrangement $|x|_\downarrow$ of the coordinate magnitudes of
$x \in \mathbb{R}^n$. -/
noncomputable def sortedAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ℝ :=
  TauCeti.decSort (fun i ↦ |x i|) k

/-- Definitional equality for `SortedL1L2.sortedAbs`. -/
lemma sortedAbs_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    sortedAbs x k = TauCeti.decSort (fun i ↦ |x i|) k := by
  rw [sortedAbs]

/-- Every entry of `SortedL1L2.sortedAbs x` is nonnegative. -/
lemma sortedAbs_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    0 ≤ sortedAbs x k := by
  rw [sortedAbs_def, TauCeti.decSort_eq_comp_sortDesc]
  exact abs_nonneg _

/-- `SortedL1L2.sortedAbs x` is antitone (nonincreasing). -/
theorem sortedAbs_antitone {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Antitone (sortedAbs x) := by
  intro i j hij
  rw [sortedAbs_def, sortedAbs_def]
  exact TauCeti.decSort_antitone _ hij

/-- `SortedL1L2.sortedAbs` of the zero vector is identically zero. -/
@[simp, grind =]
lemma sortedAbs_zero {n : ℕ} (k : Fin n) :
    sortedAbs (0 : EuclideanSpace ℝ (Fin n)) k = 0 := by
  rw [sortedAbs_def, TauCeti.decSort_eq_comp_sortDesc]
  simp

/-- `SortedL1L2.sortedAbs` is invariant under negation. -/
@[simp, grind =]
lemma sortedAbs_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    sortedAbs (-x) k = sortedAbs x k := by
  simp only [sortedAbs_def, PiLp.neg_apply, abs_neg]

/-- Absolute homogeneity of `SortedL1L2.sortedAbs`:
`sortedAbs (c • x) k = |c| * sortedAbs x k`. -/
theorem sortedAbs_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    sortedAbs (c • x) k = |c| * sortedAbs x k := by
  rw [sortedAbs_def, sortedAbs_def]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
  exact congr_fun (TauCeti.decSort_const_mul (abs_nonneg c) (fun i ↦ |x i|)) k

/-- Permutation invariance of `SortedL1L2.sortedAbs`. -/
theorem sortedAbs_comp_perm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin n))
    (k : Fin n) : sortedAbs (WithLp.toLp 2 (x ∘ σ)) k = sortedAbs x k := by
  rw [sortedAbs_def, sortedAbs_def]
  exact congr_fun (TauCeti.decSort_comp_perm (fun i ↦ |x i|) σ) k

/-- The sum of `SortedL1L2.sortedAbs x` equals the coordinate $\ell_1$ norm `x.l1Norm`. -/
theorem sum_sortedAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin n, sortedAbs x k = x.l1Norm := by
  rw [EuclideanSpace.l1Norm_def]
  simp only [sortedAbs_def]
  exact TauCeti.sum_decSort _

/-- The sum of squares of `SortedL1L2.sortedAbs x` equals `‖x‖ ^ 2`. -/
theorem sum_sortedAbs_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin n, sortedAbs x k ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sortedAbs_def, TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply, sq_abs]
  exact Equiv.sum_comp (Tuple.sortDesc (fun i ↦ |x i|)) (fun i ↦ (x i) ^ 2)

/-- Each coordinate magnitude $|x_i|$ is bounded above by the leading entry
`sortedAbs x ⟨0, hn⟩`. -/
theorem le_sortedAbs_zero {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ sortedAbs x ⟨0, hn⟩ := by
  rw [sortedAbs_def]
  exact TauCeti.le_decSort_zero (fun j ↦ |x j|) hn i

/-- There exists a coordinate permutation sorting $|x|$ into `SortedL1L2.sortedAbs x`. -/
theorem exists_perm_sortedAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, sortedAbs x k = |x (σ k)| := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i ↦ |x i|)
  exact ⟨σ, fun k ↦ by rw [sortedAbs_def, hσ]; rfl⟩

/-- Any permutation `σ` making `k ↦ |x (σ k)|` antitone realizes `SortedL1L2.sortedAbs x`. -/
theorem sortedAbs_eq_comp_of_antitone {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {σ : Equiv.Perm (Fin n)} (hσ : Antitone (fun k ↦ |x (σ k)|)) (k : Fin n) :
    sortedAbs x k = |x (σ k)| := by
  rw [sortedAbs_def, ← TauCeti.decSort_comp_perm (fun i ↦ |x i|) σ]
  exact congr_fun (TauCeti.decSort_eq_self_of_antitone hσ) k

/-- All entries of `SortedL1L2.sortedAbs x` at index `k ≥ x.l0Norm` vanish. -/
theorem sortedAbs_eq_zero_of_l0Norm_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {k : Fin n}
    (hk : x.l0Norm ≤ k.1) : sortedAbs x k = 0 := by
  classical
  by_contra hne
  have hpos : 0 < sortedAbs x k :=
    lt_of_le_of_ne (sortedAbs_nonneg x k) (Ne.symm hne)
  obtain ⟨σ, hσ⟩ := exists_perm_sortedAbs x
  have hsub : (Finset.Iic k).map σ.toEmbedding ⊆ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) := by
    intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hxj ↦ ?_⟩
    have hj_pos : 0 < sortedAbs x j :=
      lt_of_lt_of_le hpos (sortedAbs_antitone x (Finset.mem_Iic.mp hj))
    dsimp only [Equiv.coe_toEmbedding] at hxj
    rw [hσ j, hxj, abs_zero] at hj_pos
    exact lt_irrefl 0 hj_pos
  have hcard : k.1 + 1 ≤ x.l0Norm := by
    rw [EuclideanSpace.l0Norm_def]
    calc
      k.1 + 1 = (Finset.Iic k).card := (Fin.card_Iic k).symm
      _ = ((Finset.Iic k).map σ.toEmbedding).card := (Finset.card_map _).symm
      _ ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card := Finset.card_le_card hsub
  omega

/-- Squared $\ell_2$ norm bound by support size and largest magnitude:
`‖x‖ ^ 2 ≤ (x.l0Norm : ℝ) * sortedAbs x ⟨0, hn⟩ ^ 2`. -/
theorem norm_sq_le_l0Norm_mul_sortedAbs_zero_sq {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 ≤ (x.l0Norm : ℝ) * sortedAbs x ⟨0, hn⟩ ^ 2 := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsub : ∑ i : Fin n, (x i) ^ 2 = ∑ i ∈ S, |x i| ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by
      simp [show x i = 0 by simpa [S] using hiS]]
    exact Finset.sum_congr rfl fun i _ ↦ (sq_abs (x i)).symm
  rw [hsub, EuclideanSpace.l0Norm_def, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact sq_le_sq' (by linarith [abs_nonneg (x i), le_sortedAbs_zero hn x i])
    (le_sortedAbs_zero hn x i)

/-- Norm bound by ambient square-root dimension and largest magnitude:
`‖x‖ ≤ Real.sqrt n * sortedAbs x ⟨0, hn⟩`. -/
theorem norm_le_sqrt_dim_mul_sortedAbs_zero {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.sqrt n * sortedAbs x ⟨0, hn⟩ := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt n * sortedAbs x ⟨0, hn⟩) ^ 2 := by
    calc
      ‖x‖ ^ 2 ≤ (x.l0Norm : ℝ) * sortedAbs x ⟨0, hn⟩ ^ 2 :=
        norm_sq_le_l0Norm_mul_sortedAbs_zero_sq hn x
      _ ≤ (n : ℝ) * sortedAbs x ⟨0, hn⟩ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast (by simpa [Fintype.card_fin] using x.l0Norm_le_card)
      _ = (Real.sqrt n * sortedAbs x ⟨0, hn⟩) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg n)
    (sortedAbs_nonneg x ⟨0, hn⟩))).mp hsq

private lemma sortedAbs_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    sortedAbs x k - sortedAbs y k ≤ dist x y := by
  have hle : (fun i : Fin n ↦ |x i|) ≤ fun i : Fin n ↦ |y i| + dist x y := fun i ↦ by
    have hi : |x i| - |y i| ≤ |x i - y i| := abs_sub_abs_le_abs_sub (x i) (y i)
    have hnorm : |x i - y i| ≤ dist x y := by
      simpa [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
    linarith
  have hmono := TauCeti.decSort_mono hle k
  have hshift : TauCeti.decSort (fun i : Fin n ↦ |y i| + dist x y) k =
      sortedAbs y k + dist x y := by
    rw [sortedAbs_def]
    exact congr_fun (TauCeti.decSort_comp_monotone (f := fun t : ℝ ↦ t + dist x y)
      (fun _ _ h ↦ by linarith) (fun i ↦ |y i|)) k
  rw [sortedAbs_def]
  linarith

/-- `SortedL1L2.sortedAbs` is $1$-Lipschitz from `EuclideanSpace ℝ (Fin n)` to `Fin n → ℝ`. -/
theorem lipschitzWith_one_sortedAbs {n : ℕ} :
    LipschitzWith 1 (sortedAbs : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro k
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨sortedAbs_sub_le x y k, by simpa [dist_comm] using sortedAbs_sub_le y x k⟩

/-- Continuity of `SortedL1L2.sortedAbs`. -/
@[continuity, fun_prop]
theorem continuous_sortedAbs {n : ℕ} :
    Continuous (sortedAbs : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
  lipschitzWith_one_sortedAbs.continuous

/-! ### 3. Sorted $L_1 / L_2$ numerator, denominator, and penalty functional -/

/-- Sorted $\ell_1$ numerator $\sum_{k=0}^{n-1} \omega_k |x|_{(k)}$. -/
noncomputable def sortedNumerator {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, ω k * sortedAbs x k

/-- Definitional equality for `SortedL1L2.sortedNumerator`. -/
lemma sortedNumerator_def {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedNumerator ω x = ∑ k : Fin n, ω k * sortedAbs x k := by
  rw [sortedNumerator]

/-- Sorted $\ell_2$ denominator
$\left(\sum_{k=0}^{n-1} (1 - \omega_k)^2 |x|_{(k)}^2\right)^{1/2}$. -/
noncomputable def sortedDenom {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2)

/-- Definitional equality for `SortedL1L2.sortedDenom`. -/
lemma sortedDenom_def {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedDenom ω x = Real.sqrt (∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2) := by
  rw [sortedDenom]

/-- Sorted $L_1 / L_2$ regularization functional $R_\omega(x)$, defined as
`sortedNumerator ω x / sortedDenom ω x` for $x \ne 0$ and $0$ at $x = 0$. -/
noncomputable def sortedL1L2 {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else sortedNumerator ω x / sortedDenom ω x

/-- Definitional equality for `SortedL1L2.sortedL1L2`. -/
lemma sortedL1L2_def {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedL1L2 ω x = if x = 0 then 0 else sortedNumerator ω x / sortedDenom ω x := by
  rw [sortedL1L2]

/-- `SortedL1L2.sortedNumerator` vanishes at $0$. -/
@[simp, grind =]
lemma sortedNumerator_zero {n : ℕ} (ω : Fin n → ℝ) :
    sortedNumerator ω (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [sortedNumerator_def]

/-- `SortedL1L2.sortedNumerator` is invariant under negation. -/
@[simp, grind =]
lemma sortedNumerator_neg {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedNumerator ω (-x) = sortedNumerator ω x := by
  simp [sortedNumerator_def]

/-- Absolute homogeneity of `SortedL1L2.sortedNumerator`. -/
theorem sortedNumerator_smul {n : ℕ} (ω : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedNumerator ω (c • x) = |c| * sortedNumerator ω x := by
  rw [sortedNumerator_def, sortedNumerator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sortedAbs_smul]
  ring

/-- Nonnegativity of `SortedL1L2.sortedNumerator` for nonnegative weights. -/
theorem sortedNumerator_nonneg {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sortedNumerator ω x := by
  rw [sortedNumerator_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hω k) (sortedAbs_nonneg x k)

/-- Upper bound `sortedNumerator ω x ≤ x.l1Norm` whenever every weight satisfies `ω i ≤ 1`. -/
theorem sortedNumerator_le_l1Norm {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, ω i ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) : sortedNumerator ω x ≤ x.l1Norm := by
  rw [sortedNumerator_def, ← sum_sortedAbs x]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_left (sortedAbs_nonneg x k) (hω k)

/-- Evaluation of `SortedL1L2.sortedNumerator` when coordinate magnitudes of $x$ are already
nonincreasing. -/
theorem sortedNumerator_eq_sum_of_antitone {n : ℕ} (ω : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Antitone (fun k ↦ |x k|)) :
    sortedNumerator ω x = ∑ k : Fin n, ω k * |x k| := by
  rw [sortedNumerator_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [sortedAbs_eq_comp_of_antitone (σ := Equiv.refl _) hx k, Equiv.refl_apply]

/-- Hadamard-product form of `SortedL1L2.sortedNumerator` under a sorting permutation `σ`. -/
theorem sortedNumerator_eq_hadamard_of_antitone {n : ℕ} (ω : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : Antitone (fun k ↦ |x (σ k)|)) :
    sortedNumerator ω x = ∑ i : Fin n, ω (σ.symm i) * |x i| := by
  rw [sortedNumerator_def]
  calc
    ∑ k : Fin n, ω k * sortedAbs x k = ∑ k : Fin n, ω k * |x (σ k)| :=
      Finset.sum_congr rfl fun k _ ↦ by rw [sortedAbs_eq_comp_of_antitone hσ k]
    _ = ∑ i : Fin n, ω (σ.symm i) * |x i| := by
      simpa using Equiv.sum_comp σ (fun i ↦ ω (σ.symm i) * |x i|)

/-- Continuity of `SortedL1L2.sortedNumerator ω`. -/
@[continuity, fun_prop]
theorem continuous_sortedNumerator {n : ℕ} (ω : Fin n → ℝ) :
    Continuous (sortedNumerator ω) := by
  rw [show sortedNumerator ω = fun x ↦ ∑ k : Fin n, ω k * sortedAbs x k from
    funext (sortedNumerator_def ω)]
  fun_prop

/-- `SortedL1L2.sortedDenom` vanishes at $0$. -/
@[simp, grind =]
lemma sortedDenom_zero {n : ℕ} (ω : Fin n → ℝ) :
    sortedDenom ω (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [sortedDenom_def]

/-- `SortedL1L2.sortedDenom` is invariant under negation. -/
@[simp, grind =]
lemma sortedDenom_neg {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedDenom ω (-x) = sortedDenom ω x := by
  simp [sortedDenom_def]

/-- Absolute homogeneity of `SortedL1L2.sortedDenom`. -/
theorem sortedDenom_smul {n : ℕ} (ω : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedDenom ω (c • x) = |c| * sortedDenom ω x := by
  rw [sortedDenom_def, sortedDenom_def]
  have hsum : ∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs (c • x) k ^ 2 =
      |c| ^ 2 * ∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sortedAbs_smul]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]

/-- Nonnegativity of `SortedL1L2.sortedDenom`. -/
lemma sortedDenom_nonneg {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sortedDenom ω x := by
  rw [sortedDenom_def]
  exact Real.sqrt_nonneg _

/-- Upper bound `sortedDenom ω x ≤ ‖x‖` for weights in $[0, 1]$. -/
theorem sortedDenom_le_norm {n : ℕ} {ω : Fin n → ℝ} (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∀ i, ω i ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) : sortedDenom ω x ≤ ‖x‖ := by
  rw [sortedDenom_def]
  have hsum : ∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sum_sortedAbs_sq x]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : (1 - ω k) ^ 2 ≤ 1 := by
      have hlo : 0 ≤ 1 - ω k := sub_nonneg.mpr (hω1 k)
      have hhi : 1 - ω k ≤ 1 := by linarith [hω0 k]
      nlinarith
    calc
      (1 - ω k) ^ 2 * sortedAbs x k ^ 2 ≤ 1 * sortedAbs x k ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = sortedAbs x k ^ 2 := one_mul _
  calc
    Real.sqrt (∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2) ≤ Real.sqrt (‖x‖ ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)

/-- Evaluation of `SortedL1L2.sortedDenom` when coordinate magnitudes of $x$ are already
nonincreasing. -/
theorem sortedDenom_eq_of_antitone {n : ℕ} (ω : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : Antitone (fun k ↦ |x k|)) :
    sortedDenom ω x = Real.sqrt (∑ k : Fin n, ((1 - ω k) * x k) ^ 2) := by
  rw [sortedDenom_def]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [sortedAbs_eq_comp_of_antitone (σ := Equiv.refl _) hx k, Equiv.refl_apply, mul_pow, sq_abs]

/-- Hadamard-product form of `SortedL1L2.sortedDenom` under a sorting permutation `σ`. -/
theorem sortedDenom_eq_hadamard_of_antitone {n : ℕ} (ω : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : Antitone (fun k ↦ |x (σ k)|)) :
    sortedDenom ω x = Real.sqrt (∑ i : Fin n, ((1 - ω (σ.symm i)) * x i) ^ 2) := by
  rw [sortedDenom_def]
  refine congrArg Real.sqrt ?_
  calc
    ∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2 =
        ∑ k : Fin n, ((1 - ω k) * x (σ k)) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [sortedAbs_eq_comp_of_antitone hσ k, sq_abs, mul_pow]
    _ = ∑ i : Fin n, ((1 - ω (σ.symm i)) * x i) ^ 2 := by
      simpa using Equiv.sum_comp σ (fun i ↦ ((1 - ω (σ.symm i)) * x i) ^ 2)

/-- Lower bound on `SortedL1L2.sortedDenom` by its leading term
`(1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩`. -/
theorem one_sub_zero_mul_sortedAbs_zero_le_sortedDenom {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) (x : EuclideanSpace ℝ (Fin n)) :
    (1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩ ≤ sortedDenom ω x := by
  rw [sortedDenom_def]
  have hsingle : ((1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩) ^ 2 ≤
      ∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2 := by
    rw [mul_pow]
    exact Finset.single_le_sum (f := fun k : Fin n ↦ (1 - ω k) ^ 2 * sortedAbs x k ^ 2)
      (fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_univ (⟨0, hω.dim_pos⟩ : Fin n))
  calc
    (1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩ =
        Real.sqrt (((1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩) ^ 2) :=
      (Real.sqrt_sq (mul_nonneg hω.one_sub_zero_pos.le
        (sortedAbs_nonneg x ⟨0, hω.dim_pos⟩))).symm
    _ ≤ Real.sqrt (∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2) :=
      Real.sqrt_le_sqrt hsingle

/-- Lower bound `(1 - ξ) * ‖x‖ ≤ sortedDenom ω x` whenever `ω i ≤ ξ ≤ 1` for all `i`. -/
theorem one_sub_mul_norm_le_sortedDenom {n : ℕ} {ω : Fin n → ℝ} {ξ : ℝ}
    (hω : ∀ i, ω i ≤ ξ) (hξ : ξ ≤ 1) (x : EuclideanSpace ℝ (Fin n)) :
    (1 - ξ) * ‖x‖ ≤ sortedDenom ω x := by
  rw [sortedDenom_def]
  have hsum : ((1 - ξ) * ‖x‖) ^ 2 ≤ ∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2 := by
    rw [mul_pow, ← sum_sortedAbs_sq x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : (1 - ξ) ^ 2 ≤ (1 - ω k) ^ 2 := by
      have h0 : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ
      have hle : 1 - ξ ≤ 1 - ω k := sub_le_sub_left (hω k) 1
      exact sq_le_sq' (by linarith) hle
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc
    (1 - ξ) * ‖x‖ = Real.sqrt (((1 - ξ) * ‖x‖) ^ 2) :=
      (Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr hξ) (norm_nonneg x))).symm
    _ ≤ Real.sqrt (∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2) := Real.sqrt_le_sqrt hsum

/-- Ambient norm lower bound on `SortedL1L2.sortedDenom`:
`(1 - ω ⟨0, hω.dim_pos⟩) / Real.sqrt n * ‖x‖ ≤ sortedDenom ω x`. -/
theorem one_sub_zero_div_sqrt_dim_mul_norm_le_sortedDenom {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) (x : EuclideanSpace ℝ (Fin n)) :
    (1 - ω ⟨0, hω.dim_pos⟩) / Real.sqrt n * ‖x‖ ≤ sortedDenom ω x := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hω.dim_pos)
  have hdiv : ‖x‖ / Real.sqrt n ≤ sortedAbs x ⟨0, hω.dim_pos⟩ :=
    (div_le_iff₀ hsqrt_pos).mpr (by
      simpa [mul_comm] using norm_le_sqrt_dim_mul_sortedAbs_zero hω.dim_pos x)
  calc
    (1 - ω ⟨0, hω.dim_pos⟩) / Real.sqrt n * ‖x‖ =
        (1 - ω ⟨0, hω.dim_pos⟩) * (‖x‖ / Real.sqrt n) := by ring
    _ ≤ (1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩ :=
      mul_le_mul_of_nonneg_left hdiv hω.one_sub_zero_pos.le
    _ ≤ sortedDenom ω x := one_sub_zero_mul_sortedAbs_zero_le_sortedDenom hω x

/-- Strict positivity of `SortedL1L2.sortedDenom ω x` for nonzero $x$ and sorted weights `ω`. -/
theorem sortedDenom_pos_of_ne_zero {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < sortedDenom ω x := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hω.dim_pos)
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlow : 0 < (1 - ω ⟨0, hω.dim_pos⟩) / Real.sqrt n * ‖x‖ :=
    mul_pos (div_pos hω.one_sub_zero_pos hsqrt_pos) hnorm_pos
  exact lt_of_lt_of_le hlow (one_sub_zero_div_sqrt_dim_mul_norm_le_sortedDenom hω x)

/-- Continuity of `SortedL1L2.sortedDenom ω`. -/
@[continuity, fun_prop]
theorem continuous_sortedDenom {n : ℕ} (ω : Fin n → ℝ) :
    Continuous (sortedDenom ω) := by
  rw [show sortedDenom ω = fun x ↦ Real.sqrt (∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2) from
    funext (sortedDenom_def ω)]
  fun_prop

/-- `SortedL1L2.sortedL1L2` vanishes at $0$. -/
@[simp, grind =]
lemma sortedL1L2_zero {n : ℕ} (ω : Fin n → ℝ) :
    sortedL1L2 ω (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [sortedL1L2_def, ite_eq_left rfl]

/-- Evaluation of `SortedL1L2.sortedL1L2` as a ratio away from $0$. -/
theorem sortedL1L2_eq_div {n : ℕ} (ω : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sortedL1L2 ω x = sortedNumerator ω x / sortedDenom ω x := by
  rw [sortedL1L2_def, ite_eq_right hx]

/-- Nonnegativity of `SortedL1L2.sortedL1L2` for nonnegative weights. -/
theorem sortedL1L2_nonneg {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sortedL1L2 ω x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [sortedL1L2_eq_div ω hx]
    exact div_nonneg (sortedNumerator_nonneg hω x) (sortedDenom_nonneg ω x)

private lemma sortedAbs_zero_pos_of_ne_zero {n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < sortedAbs x ⟨0, hn⟩ := by
  by_contra hle
  push Not at hle
  have h0 : sortedAbs x ⟨0, hn⟩ = 0 := le_antisymm hle (sortedAbs_nonneg x ⟨0, hn⟩)
  have hnorm : ‖x‖ ≤ 0 := by
    simpa [h0] using norm_le_sqrt_dim_mul_sortedAbs_zero hn x
  exact hx (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg x)))

/-- Strict positivity of `SortedL1L2.sortedL1L2 ω x` for nonzero $x$ and sorted weights `ω`. -/
theorem sortedL1L2_pos_of_ne_zero {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < sortedL1L2 ω x := by
  rw [sortedL1L2_eq_div ω hx]
  have hnum : 0 < sortedNumerator ω x := by
    rw [sortedNumerator_def]
    have hlead : 0 < ω ⟨0, hω.dim_pos⟩ * sortedAbs x ⟨0, hω.dim_pos⟩ :=
      mul_pos (hω.pos ⟨0, hω.dim_pos⟩) (sortedAbs_zero_pos_of_ne_zero hω.dim_pos hx)
    have hle : ω ⟨0, hω.dim_pos⟩ * sortedAbs x ⟨0, hω.dim_pos⟩ ≤
        ∑ k : Fin n, ω k * sortedAbs x k :=
      Finset.single_le_sum (f := fun k : Fin n ↦ ω k * sortedAbs x k)
        (fun k _ ↦ mul_nonneg (hω.pos k).le (sortedAbs_nonneg x k))
        (Finset.mem_univ (⟨0, hω.dim_pos⟩ : Fin n))
    exact lt_of_lt_of_le hlead hle
  exact div_pos hnum (sortedDenom_pos_of_ne_zero hω hx)

/-- `SortedL1L2.sortedL1L2` is invariant under negation. -/
@[simp, grind =]
lemma sortedL1L2_neg {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedL1L2 ω (-x) = sortedL1L2 ω x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [sortedL1L2_eq_div ω hnx, sortedL1L2_eq_div ω hx, sortedNumerator_neg, sortedDenom_neg]

/-- Scale invariance of `SortedL1L2.sortedL1L2`: for $c \ne 0$, $R_\omega(c x) = R_\omega(x)$. -/
theorem sortedL1L2_smul {n : ℕ} (ω : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : sortedL1L2 ω (c • x) = sortedL1L2 ω x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hcx : c • x ≠ 0 := smul_ne_zero hc hx
    rw [sortedL1L2_eq_div ω hcx, sortedL1L2_eq_div ω hx, sortedNumerator_smul, sortedDenom_smul,
      mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Permutation invariance of `SortedL1L2.sortedL1L2`. -/
theorem sortedL1L2_comp_perm {n : ℕ} (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : Equiv.Perm (Fin n)) : sortedL1L2 ω (WithLp.toLp 2 (x ∘ σ)) = sortedL1L2 ω x := by
  have hzero : WithLp.toLp 2 (x ∘ σ) = 0 ↔ x = 0 := by
    constructor <;> intro h <;> ext i
    · have hi := congr_arg (fun y : EuclideanSpace ℝ (Fin n) ↦ y (σ.symm i)) h
      simpa using hi
    · simp [h]
  by_cases hx : x = 0
  · have hx' : WithLp.toLp 2 (x ∘ σ) = 0 := hzero.mpr hx
    rw [hx', hx, sortedL1L2_zero]
  · have hx' : WithLp.toLp 2 (x ∘ σ) ≠ 0 := mt hzero.mp hx
    rw [sortedL1L2_eq_div ω hx', sortedL1L2_eq_div ω hx, sortedNumerator_def, sortedNumerator_def,
      sortedDenom_def, sortedDenom_def]
    simp only [sortedAbs_comp_perm]

/-- Hadamard-product form of `SortedL1L2.sortedL1L2` for $x \ne 0$ under a sorting permutation
`σ`. -/
theorem sortedL1L2_eq_hadamard_of_antitone {n : ℕ} (ω : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : Antitone (fun k ↦ |x (σ k)|)) (hx : x ≠ 0) :
    sortedL1L2 ω x =
      (∑ i : Fin n, ω (σ.symm i) * |x i|) /
        Real.sqrt (∑ i : Fin n, ((1 - ω (σ.symm i)) * x i) ^ 2) := by
  rw [sortedL1L2_eq_div ω hx, sortedNumerator_eq_hadamard_of_antitone ω hσ,
    sortedDenom_eq_hadamard_of_antitone ω hσ]

/-- When $\omega \equiv 1/2$, `SortedL1L2.sortedL1L2` reduces to the classical $L_1 / L_2$ ratio
`x.l1Norm / ‖x‖`. -/
theorem sortedL1L2_const_half {n : ℕ} {ω : Fin n → ℝ} (hω : ω = fun _ ↦ (1 : ℝ) / 2)
    (x : EuclideanSpace ℝ (Fin n)) : sortedL1L2 ω x = x.l1Norm / ‖x‖ := by
  subst hω
  by_cases hx : x = 0
  · subst hx; simp
  · rw [sortedL1L2_eq_div _ hx, sortedNumerator_def, sortedDenom_def]
    have hnum : ∑ k : Fin n, ((1 : ℝ) / 2) * sortedAbs x k = (1 / 2 : ℝ) * x.l1Norm := by
      rw [← Finset.mul_sum, sum_sortedAbs]
    have hden : Real.sqrt (∑ k : Fin n, (1 - (1 : ℝ) / 2) ^ 2 * sortedAbs x k ^ 2) =
        (1 / 2 : ℝ) * ‖x‖ := by
      have hsub : 1 - (1 : ℝ) / 2 = 1 / 2 := by norm_num
      rw [hsub, ← Finset.mul_sum, sum_sortedAbs_sq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg x)]
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]

/-- Normalizing $x \ne 0$ by `(sortedDenom ω x)⁻¹` yields unit sorted denominator. -/
theorem sortedDenom_inv_smul_eq_one {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sortedDenom ω ((sortedDenom ω x)⁻¹ • x) = 1 := by
  have hpos : 0 < sortedDenom ω x := sortedDenom_pos_of_ne_zero hω hx
  rw [sortedDenom_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- For $x \ne 0$, `sortedL1L2 ω x` equals `sortedNumerator` at the denominator-normalized vector
`(sortedDenom ω x)⁻¹ • x`. -/
theorem sortedL1L2_eq_sortedNumerator_inv_smul {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sortedL1L2 ω x = sortedNumerator ω ((sortedDenom ω x)⁻¹ • x) := by
  have hpos : 0 < sortedDenom ω x := sortedDenom_pos_of_ne_zero hω hx
  rw [sortedL1L2_eq_div ω hx, sortedNumerator_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div]

/-- Continuity of `SortedL1L2.sortedL1L2 ω` at any nonzero vector $x \ne 0$. -/
theorem continuousAt_sortedL1L2 {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContinuousAt (sortedL1L2 ω) x := by
  have hdiv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      sortedNumerator ω y / sortedDenom ω y) x :=
    (continuous_sortedNumerator ω).continuousAt.div
      (continuous_sortedDenom ω).continuousAt (sortedDenom_pos_of_ne_zero hω hx).ne'
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact sortedL1L2_eq_div ω hy

/-- Continuity of `SortedL1L2.sortedL1L2 ω` on $\mathbb{R}^n \setminus \{0\}$. -/
theorem continuousOn_sortedL1L2 {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) :
    ContinuousOn (sortedL1L2 ω) {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := fun _ hx ↦
  (continuousAt_sortedL1L2 hω hx).continuousWithinAt

/-- Radial asymptotic limit: for any sorted weight `ω`, any $x \in \mathbb{R}^n$, and any $v \ne 0$,
`sortedL1L2 ω (x + t • v) → sortedL1L2 ω v` as $t \to \infty$. -/
theorem tendsto_sortedL1L2_add_smul {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    (x : EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ sortedL1L2 ω (x + t • v))
      Filter.atTop (nhds (sortedL1L2 ω v)) := by
  have hlim_arg : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • x + v) Filter.atTop (nhds v) := by
    simpa [zero_smul, zero_add] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x).add_const v
  have hlim : Filter.Tendsto (fun t : ℝ ↦ sortedL1L2 ω (t⁻¹ • x + v))
      Filter.atTop (nhds (sortedL1L2 ω v)) :=
    (continuousAt_sortedL1L2 hω hv).tendsto.comp hlim_arg
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← sortedL1L2_smul ω ht.ne' (t⁻¹ • x + v), smul_add, smul_smul,
    mul_inv_cancel₀ ht.ne', one_smul]

/-- Natural-number radial asymptotic limit: for any sorted weight `ω`, $x \in \mathbb{R}^n$, and
$v \ne 0$, `sortedL1L2 ω (x + (k : ℝ) • v) → sortedL1L2 ω v` as $k \to \infty$. -/
theorem tendsto_sortedL1L2_add_nat_smul {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    (x : EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ sortedL1L2 ω (x + (k : ℝ) • v))
      Filter.atTop (nhds (sortedL1L2 ω v)) :=
  (tendsto_sortedL1L2_add_smul hω x hv).comp tendsto_natCast_atTop_atTop

/-! ### 4. Exponential weight vector -/

/-- Truncated exponential sorted weight vector: `Real.exp (-r * (t - 1 - k) / t)` for `k < t`
and `1` otherwise. -/
noncomputable def expSortedWeight (n t : ℕ) (r : ℝ) (k : Fin n) : ℝ :=
  if k.1 < t then Real.exp (-r * ((t : ℝ) - 1 - k.1) / t) else 1

/-- Definitional equality for `SortedL1L2.expSortedWeight`. -/
lemma expSortedWeight_def (n t : ℕ) (r : ℝ) (k : Fin n) :
    expSortedWeight n t r k =
      if k.1 < t then Real.exp (-r * ((t : ℝ) - 1 - k.1) / t) else 1 := by
  rw [expSortedWeight]

/-- Strict positivity of every entry of `SortedL1L2.expSortedWeight`. -/
theorem expSortedWeight_pos (n t : ℕ) (r : ℝ) (k : Fin n) :
    0 < expSortedWeight n t r k := by
  rw [expSortedWeight_def]
  split_ifs <;> positivity

/-- Unit upper bound on `SortedL1L2.expSortedWeight` for $r \ge 0$. -/
theorem expSortedWeight_le_one {n : ℕ} (t : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : Fin n) :
    expSortedWeight n t r k ≤ 1 := by
  rw [expSortedWeight_def]
  split_ifs with hk
  · rw [Real.exp_le_one_iff]
    have hnum : 0 ≤ (t : ℝ) - 1 - k.1 := by
      have hk_le : (k.1 : ℝ) + 1 ≤ t := by exact_mod_cast hk
      linarith
    have hmul : 0 ≤ r * ((t : ℝ) - 1 - k.1) := mul_nonneg hr hnum
    have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hdiv : 0 ≤ r * ((t : ℝ) - 1 - k.1) / t := div_nonneg hmul ht_nonneg
    linarith [show -r * ((t : ℝ) - 1 - k.1) / t = -(r * ((t : ℝ) - 1 - k.1) / t) by ring]
  · exact le_rfl

/-- Monotonicity of `SortedL1L2.expSortedWeight` for $r \ge 0$. -/
theorem monotone_expSortedWeight (n t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (expSortedWeight n t r) := by
  intro i j hij
  by_cases hj : j.1 < t
  · have hi : i.1 < t := lt_of_le_of_lt hij hj
    rw [expSortedWeight_def, expSortedWeight_def, ite_eq_left hi, ite_eq_left hj, Real.exp_le_exp]
    have hij_real : (i.1 : ℝ) ≤ j.1 := by exact_mod_cast hij
    have hdiff : (t : ℝ) - 1 - j.1 ≤ (t : ℝ) - 1 - i.1 := by linarith
    have hmul : r * ((t : ℝ) - 1 - j.1) ≤ r * ((t : ℝ) - 1 - i.1) :=
      mul_le_mul_of_nonneg_left hdiff hr
    have hdiv : r * ((t : ℝ) - 1 - j.1) / t ≤ r * ((t : ℝ) - 1 - i.1) / t :=
      div_le_div_of_nonneg_right hmul (Nat.cast_nonneg t)
    linarith [show -r * ((t : ℝ) - 1 - i.1) / t = -(r * ((t : ℝ) - 1 - i.1) / t) by ring,
      show -r * ((t : ℝ) - 1 - j.1) / t = -(r * ((t : ℝ) - 1 - j.1) / t) by ring]
  · rw [expSortedWeight_def, expSortedWeight_def, ite_eq_right hj]
    exact expSortedWeight_le_one t hr i

/-- For $n > 0$, $t \ge 2$, and $r > 0$, `SortedL1L2.expSortedWeight n t r` satisfies
`SortedL1L2.IsSortedWeight`. -/
theorem isSortedWeight_expSortedWeight {n t : ℕ} {r : ℝ} (hn : 0 < n) (ht : 2 ≤ t)
    (hr : 0 < r) : IsSortedWeight (expSortedWeight n t r) := by
  rw [isSortedWeight_iff]
  refine ⟨expSortedWeight_pos n t r, monotone_expSortedWeight n t hr.le,
    expSortedWeight_le_one t hr.le, fun h ↦ ?_⟩
  have h0 := congr_fun h ⟨0, hn⟩
  rw [expSortedWeight_def, ite_eq_left (by omega : 0 < t)] at h0
  have hlt_one : Real.exp (-r * ((t : ℝ) - 1 - ((⟨0, hn⟩ : Fin n).1 : ℝ)) / t) < 1 := by
    rw [Real.exp_lt_one_iff]
    have ht1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
    have ht0 : (0 : ℝ) < t := by linarith
    have hpos : 0 < r * ((t : ℝ) - 1 - ((⟨0, hn⟩ : Fin n).1 : ℝ)) / t := by
      simp only [Nat.cast_zero, sub_zero]
      exact div_pos (mul_pos hr (sub_pos.mpr ht1)) ht0
    linarith [show -r * ((t : ℝ) - 1 - ((⟨0, hn⟩ : Fin n).1 : ℝ)) / t =
      -(r * ((t : ℝ) - 1 - ((⟨0, hn⟩ : Fin n).1 : ℝ)) / t) by ring]
  linarith

/-- Uniform positive lower bound `Real.exp (-r * (t - 1) / t) ≤ expSortedWeight n t r k`
for $t > 0$ and $r \ge 0$. -/
theorem expSortedWeight_lower_bound {n t : ℕ} {r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (k : Fin n) :
    Real.exp (-r * ((t : ℝ) - 1) / t) ≤ expSortedWeight n t r k := by
  rw [expSortedWeight_def]
  have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  split_ifs with hk
  · rw [Real.exp_le_exp]
    have hdiff : (t : ℝ) - 1 - k.1 ≤ (t : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.1]
    have hdiv : r * ((t : ℝ) - 1 - k.1) / t ≤ r * ((t : ℝ) - 1) / t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hr) ht_nonneg
    linarith [show -r * ((t : ℝ) - 1) / t = -(r * ((t : ℝ) - 1) / t) by ring,
      show -r * ((t : ℝ) - 1 - k.1) / t = -(r * ((t : ℝ) - 1 - k.1) / t) by ring]
  · rw [Real.exp_le_one_iff]
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hdiv : 0 ≤ r * ((t : ℝ) - 1) / t :=
      div_nonneg (mul_nonneg hr (sub_nonneg.mpr ht1)) ht_nonneg
    linarith [show -r * ((t : ℝ) - 1) / t = -(r * ((t : ℝ) - 1) / t) by ring]

/-! ### 5. Penalty lower bounds, disproofs of the published upper bound, and sharp repairs -/

/-- Lower bound comparing `sortedL1L2 ω x` to `δ * (x.l1Norm / ‖x‖)` when `ω i ≥ δ ≥ 0`. -/
theorem mul_l1Norm_div_norm_le_sortedL1L2 {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {δ : ℝ} (hδ : 0 ≤ δ) (hωδ : ∀ i, δ ≤ ω i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    δ * (x.l1Norm / ‖x‖) ≤ sortedL1L2 ω x := by
  have hnum : δ * x.l1Norm ≤ sortedNumerator ω x := by
    rw [← sum_sortedAbs x, Finset.mul_sum, sortedNumerator_def]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hωδ k) (sortedAbs_nonneg x k)
  have hden : sortedDenom ω x ≤ ‖x‖ := sortedDenom_le_norm (fun i ↦ (hω.pos i).le) hω.le_one x
  have hden_pos : 0 < sortedDenom ω x := sortedDenom_pos_of_ne_zero hω hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [sortedL1L2_eq_div ω hx, mul_div_assoc']
  calc
    (δ * x.l1Norm) / ‖x‖ ≤ (δ * x.l1Norm) / sortedDenom ω x :=
      div_le_div_of_nonneg_left (mul_nonneg hδ (EuclideanSpace.l1Norm_nonneg x)) hden_pos hden
    _ ≤ sortedNumerator ω x / sortedDenom ω x :=
      div_le_div_of_nonneg_right hnum hden_pos.le

/-- True lower bound of the sorted penalty: if $x \ne 0$ and $\omega_i \ge \delta > 0$ for all $i$,
then $\delta \le R_\omega(x)$. -/
theorem le_sortedL1L2_of_forall_le {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {δ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    δ ≤ sortedL1L2 ω x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hratio : 1 ≤ x.l1Norm / ‖x‖ :=
    (one_le_div hnorm_pos).mpr (EuclideanSpace.norm_le_l1Norm x)
  calc
    δ = δ * 1 := (mul_one δ).symm
    _ ≤ δ * (x.l1Norm / ‖x‖) := mul_le_mul_of_nonneg_left hratio hδ.le
    _ ≤ sortedL1L2 ω x := mul_l1Norm_div_norm_le_sortedL1L2 hω hδ.le hωδ hx

/-- Unconditional lower bound without assuming $\delta > 0$: if $x \ne 0$ and $\omega_i \ge \delta$
for all $i$, then $\delta \le R_\omega(x)$. -/
theorem le_sortedL1L2_of_le_weights {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {δ : ℝ} (hωδ : ∀ i, δ ≤ ω i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    δ ≤ sortedL1L2 ω x := by
  by_cases hδ : 0 < δ
  · exact le_sortedL1L2_of_forall_le hω hδ hωδ hx
  · exact (not_lt.mp hδ).trans (sortedL1L2_pos_of_ne_zero hω hx).le

/-- Monotonicity of the sparsity upper bound: $\sqrt{\|x\|_0} \le \sqrt{n}$. -/
theorem sqrt_l0Norm_le_sqrt_dim {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (x.l0Norm : ℝ) ≤ Real.sqrt n :=
  Real.sqrt_le_sqrt (by exact_mod_cast (by simpa [Fintype.card_fin] using x.l0Norm_le_card))

/-- Explicit $2$-dimensional counterexample refuting the upper bound
$R_\omega(x) \le \sqrt{\|x\|_0} \le \sqrt{n}$: for $\omega = [3/4, 7/8]$, $\delta = 3/4$, and
$x = e_0$, all hypotheses hold yet $R_\omega(x) = 3 > \sqrt{2} > 1 = \sqrt{\|x\|_0}$. -/
theorem not_sortedL1L2_le_sqrt_l0Norm_fin2 :
    ∃ (ω : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      ω = ![3 / 4, 7 / 8] ∧ δ = 3 / 4 ∧ x = EuclideanSpace.single 0 1 ∧
      IsSortedWeight ω ∧ 0 < δ ∧ (∀ i, δ ≤ ω i) ∧ x ≠ 0 ∧
      sortedL1L2 ω x = 3 ∧ Real.sqrt (x.l0Norm : ℝ) = 1 ∧
      Real.sqrt 2 < sortedL1L2 ω x ∧
      ¬ (sortedL1L2 ω x ≤ Real.sqrt (x.l0Norm : ℝ)) ∧
      ¬ (sortedL1L2 ω x ≤ Real.sqrt 2) := by
  set ω : Fin 2 → ℝ := ![3 / 4, 7 / 8]
  set δ : ℝ := 3 / 4
  set x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hω : IsSortedWeight ω := by
    rw [isSortedWeight_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ω],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ω]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num [ω],
      fun h ↦ by have h0 := congr_fun h 0; norm_num [ω] at h0⟩
  have hx : x ≠ 0 := by
    intro h0
    have hval := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0
    simp [x] at hval
  have hx_anti : Antitone (fun k : Fin 2 ↦ |x k|) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hnum : sortedNumerator ω x = 3 / 4 := by
    rw [sortedNumerator_eq_sum_of_antitone ω hx_anti, Fin.sum_univ_two]
    simp [ω, x]
  have hden : sortedDenom ω x = 1 / 4 := by
    rw [sortedDenom_eq_of_antitone ω hx_anti, Fin.sum_univ_two]
    have hsum : ((1 - ω 0) * x 0) ^ 2 + ((1 - ω 1) * x 1) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      simp [ω, x]
      norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hval : sortedL1L2 ω x = 3 := by
    rw [sortedL1L2_eq_div ω hx, hnum, hden]
    norm_num
  have hl0 : Real.sqrt (x.l0Norm : ℝ) = 1 := by
    rw [show x = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from rfl,
      EuclideanSpace.l0Norm_single_of_ne_zero (0 : Fin 2) one_ne_zero]
    simp
  have hsqrt2_lt : Real.sqrt 2 < sortedL1L2 ω x := by
    rw [hval]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨ω, δ, x, rfl, rfl, rfl, hω, by norm_num [δ],
    fun i ↦ by fin_cases i <;> norm_num [ω, δ], hx, hval, hl0, hsqrt2_lt,
    by linarith, by linarith⟩

/-- Exponential-weight counterexample on `Fin 4` refuting $R_\omega(x) \le \sqrt{\|x\|_0}$:
for $\omega = \mathrm{expSortedWeight}\ 4\ 2\ 2$, $\delta = e^{-1}$, and $x = (1, 1, 1, 1)$, all
hypotheses hold yet $2 = \sqrt{\|x\|_0} < (3 + e^{-1}) / (1 - e^{-1}) = R_\omega(x)$. -/
theorem not_sortedL1L2_le_sqrt_l0Norm_exp :
    ∃ (ω : Fin 4 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)),
      ω = expSortedWeight 4 2 2 ∧ δ = Real.exp (-1) ∧
      x = WithLp.toLp 2 (![1, 1, 1, 1] : Fin 4 → ℝ) ∧
      IsSortedWeight ω ∧ 0 < δ ∧ (∀ i, δ ≤ ω i) ∧ x ≠ 0 ∧
      Real.sqrt (x.l0Norm : ℝ) < sortedL1L2 ω x ∧
      ¬ (sortedL1L2 ω x ≤ Real.sqrt (x.l0Norm : ℝ)) := by
  set ω : Fin 4 → ℝ := expSortedWeight 4 2 2
  set δ : ℝ := Real.exp (-1)
  set x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (![1, 1, 1, 1] : Fin 4 → ℝ)
  have hω : IsSortedWeight ω :=
    isSortedWeight_expSortedWeight (by decide) (by decide) (by norm_num)
  have hδ : 0 < δ := Real.exp_pos _
  have hωδ : ∀ i : Fin 4, δ ≤ ω i := fun i ↦ by
    have h := expSortedWeight_lower_bound (n := 4) (t := 2) (r := 2) (by decide) (by norm_num) i
    rw [show (-(2 : ℝ) * ((2 : ℕ) - 1) / (2 : ℕ)) = -1 by norm_num] at h
    exact h
  have hx : x ≠ 0 := by
    intro h0
    have hval := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) h0
    simp [x] at hval
  have hx_anti : Antitone (fun k : Fin 4 ↦ |x k|) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x]
  have hω0 : ω 0 = Real.exp (-1) := by
    rw [show ω = expSortedWeight 4 2 2 from rfl, expSortedWeight_def]
    simp only [Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, Nat.cast_ofNat, Nat.cast_zero, sub_zero]
    ring_nf
  have hω1 : ω 1 = 1 := by
    rw [show ω = expSortedWeight 4 2 2 from rfl, expSortedWeight_def]
    simp only [Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
    ring_nf; exact Real.exp_zero
  have hω2 : ω 2 = 1 := by
    rw [show ω = expSortedWeight 4 2 2 from rfl, expSortedWeight_def]
    simp
  have hω3 : ω 3 = 1 := by
    rw [show ω = expSortedWeight 4 2 2 from rfl, expSortedWeight_def]
    simp
  have hnum : sortedNumerator ω x = Real.exp (-1) + 3 := by
    rw [sortedNumerator_eq_sum_of_antitone ω hx_anti, Fin.sum_univ_four]
    simp [x, hω0, hω1, hω2, hω3]
    ring
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden : sortedDenom ω x = 1 - Real.exp (-1) := by
    rw [sortedDenom_eq_of_antitone ω hx_anti, Fin.sum_univ_four]
    simp [x, hω0, hω1, hω2, hω3, Real.sqrt_sq (sub_nonneg.mpr hexp_lt.le)]
  have hval : sortedL1L2 ω x = (Real.exp (-1) + 3) / (1 - Real.exp (-1)) := by
    rw [sortedL1L2_eq_div ω hx, hnum, hden]
  have hl0 : x.l0Norm = 4 := by
    rw [EuclideanSpace.l0Norm_def]
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ x i ≠ 0) = Finset.univ := by
      ext i; fin_cases i <;> simp [x]
    rw [hfilt, Finset.card_fin]
  have hsqrt_l0 : Real.sqrt (x.l0Norm : ℝ) = 2 := by
    rw [hl0, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgt : Real.sqrt (x.l0Norm : ℝ) < sortedL1L2 ω x := by
    rw [hsqrt_l0, hval, lt_div_iff₀ (sub_pos.mpr hexp_lt)]
    linarith [Real.exp_pos (-1)]
  refine ⟨ω, δ, x, rfl, rfl, rfl, hω, hδ, hωδ, hx, hgt, not_le_of_gt hgt⟩

/-- Sharp repaired ratio bound when all weights satisfy $\omega_i \le \xi < 1$:
$R_\omega(x) \le \frac{\xi}{1 - \xi} \frac{\|x\|_1}{\|x\|_2}$ for $x \ne 0$. -/
theorem sortedL1L2_le_div_mul_l1Norm_div_norm {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {ξ : ℝ} (hω_le : ∀ i, ω i ≤ ξ) (hξ : ξ < 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sortedL1L2 ω x ≤ (ξ / (1 - ξ)) * (x.l1Norm / ‖x‖) := by
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (hω.pos ⟨0, hω.dim_pos⟩) (hω_le ⟨0, hω.dim_pos⟩)
  have h1ξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnum : sortedNumerator ω x ≤ ξ * x.l1Norm := by
    rw [sortedNumerator_def, ← sum_sortedAbs x, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hω_le k) (sortedAbs_nonneg x k)
  have hden : (1 - ξ) * ‖x‖ ≤ sortedDenom ω x :=
    one_sub_mul_norm_le_sortedDenom hω_le hξ.le x
  rw [sortedL1L2_eq_div ω hx]
  calc
    sortedNumerator ω x / sortedDenom ω x
        ≤ sortedNumerator ω x / ((1 - ξ) * ‖x‖) :=
          div_le_div_of_nonneg_left (sortedNumerator_nonneg (fun i ↦ (hω.pos i).le) x)
            (mul_pos h1ξ_pos hnorm_pos) hden
    _ ≤ (ξ * x.l1Norm) / ((1 - ξ) * ‖x‖) :=
          div_le_div_of_nonneg_right hnum (mul_pos h1ξ_pos hnorm_pos).le
    _ = (ξ / (1 - ξ)) * (x.l1Norm / ‖x‖) := by rw [div_mul_div_comm]

/-- Sharp repaired sparsity bound when all weights satisfy $\omega_i \le \xi < 1$:
$R_\omega(x) \le \frac{\xi}{1 - \xi} \sqrt{\|x\|_0} \le \frac{\xi}{1 - \xi} \sqrt{n}$. -/
theorem sortedL1L2_le_div_mul_sqrt_l0Norm {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {ξ : ℝ} (hω_le : ∀ i, ω i ≤ ξ) (hξ : ξ < 1) (x : EuclideanSpace ℝ (Fin n)) :
    sortedL1L2 ω x ≤ (ξ / (1 - ξ)) * Real.sqrt (x.l0Norm : ℝ) ∧
      (ξ / (1 - ξ)) * Real.sqrt (x.l0Norm : ℝ) ≤ (ξ / (1 - ξ)) * Real.sqrt n := by
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (hω.pos ⟨0, hω.dim_pos⟩) (hω_le ⟨0, hω.dim_pos⟩)
  have hcoef : 0 ≤ ξ / (1 - ξ) := div_nonneg hξ_pos.le (sub_pos.mpr hξ).le
  refine ⟨?_, mul_le_mul_of_nonneg_left (sqrt_l0Norm_le_sqrt_dim x) hcoef⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hl1 : x.l1Norm / ‖x‖ ≤ Real.sqrt (x.l0Norm : ℝ) :=
      (div_le_iff₀ hnorm_pos).mpr x.l1Norm_le_sqrt_l0Norm_mul_norm
    exact (sortedL1L2_le_div_mul_l1Norm_div_norm hω hω_le hξ hx).trans
      (mul_le_mul_of_nonneg_left hl1 hcoef)

/-- Specialization of the repaired sparsity bound to $\omega_i \le 1/2$:
$R_\omega(x) \le \sqrt{\|x\|_0} \le \sqrt{n}$. -/
theorem sortedL1L2_le_sqrt_l0Norm_of_le_half {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    (hω_le : ∀ i, ω i ≤ 1 / 2) (x : EuclideanSpace ℝ (Fin n)) :
    sortedL1L2 ω x ≤ Real.sqrt (x.l0Norm : ℝ) ∧
      Real.sqrt (x.l0Norm : ℝ) ≤ Real.sqrt n := by
  have h := sortedL1L2_le_div_mul_sqrt_l0Norm hω hω_le (by norm_num : (1 / 2 : ℝ) < 1) x
  have hcoef : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [hcoef, one_mul, one_mul] at h
  exact h

/-- Unconditional sharp prefix-weight upper bound on `SortedL1L2.sortedL1L2`:
$R_\omega(x) \le \left(\sum_{k < \|x\|_0} \omega_k\right) / (1 - \omega_0)$. -/
theorem sortedL1L2_le_sum_div_one_sub_zero {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    sortedL1L2 ω x ≤
      (∑ k : Fin n, if k.1 < x.l0Norm then ω k else 0) / (1 - ω ⟨0, hω.dim_pos⟩) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hlead_pos : 0 < sortedAbs x ⟨0, hω.dim_pos⟩ :=
      sortedAbs_zero_pos_of_ne_zero hω.dim_pos hx
    have hnum : sortedNumerator ω x ≤
        (∑ k : Fin n, if k.1 < x.l0Norm then ω k else 0) * sortedAbs x ⟨0, hω.dim_pos⟩ := by
      rw [sortedNumerator_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hk
      · exact mul_le_mul_of_nonneg_left
          (sortedAbs_antitone x (Fin.le_def.mpr (Nat.zero_le _))) (hω.pos k).le
      · rw [sortedAbs_eq_zero_of_l0Norm_le (Nat.le_of_not_lt hk), mul_zero, zero_mul]
    have hden : (1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩ ≤ sortedDenom ω x :=
      one_sub_zero_mul_sortedAbs_zero_le_sortedDenom hω x
    have hden_low_pos : 0 < (1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩ :=
      mul_pos hω.one_sub_zero_pos hlead_pos
    rw [sortedL1L2_eq_div ω hx]
    calc
      sortedNumerator ω x / sortedDenom ω x
          ≤ sortedNumerator ω x / ((1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩) :=
            div_le_div_of_nonneg_left (sortedNumerator_nonneg (fun i ↦ (hω.pos i).le) x)
              hden_low_pos hden
      _ ≤ ((∑ k : Fin n, if k.1 < x.l0Norm then ω k else 0) * sortedAbs x ⟨0, hω.dim_pos⟩) /
            ((1 - ω ⟨0, hω.dim_pos⟩) * sortedAbs x ⟨0, hω.dim_pos⟩) :=
            div_le_div_of_nonneg_right hnum hden_low_pos.le
      _ = (∑ k : Fin n, if k.1 < x.l0Norm then ω k else 0) / (1 - ω ⟨0, hω.dim_pos⟩) :=
            mul_div_mul_right _ _ hlead_pos.ne'

/-- Unconditional sparsity and dimension upper bound on `SortedL1L2.sortedL1L2`:
$R_\omega(x) \le \|x\|_0 / (1 - \omega_0) \le n / (1 - \omega_0)$. -/
theorem sortedL1L2_le_l0Norm_div_one_sub_zero {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    sortedL1L2 ω x ≤ (x.l0Norm : ℝ) / (1 - ω ⟨0, hω.dim_pos⟩) ∧
      (x.l0Norm : ℝ) / (1 - ω ⟨0, hω.dim_pos⟩) ≤ (n : ℝ) / (1 - ω ⟨0, hω.dim_pos⟩) := by
  have h10 : 0 < 1 - ω ⟨0, hω.dim_pos⟩ := hω.one_sub_zero_pos
  have hsum_le : (∑ k : Fin n, if k.1 < x.l0Norm then ω k else 0) ≤ (x.l0Norm : ℝ) := by
    have h1 : (∑ k : Fin n, if k.1 < x.l0Norm then ω k else 0) ≤
        ∑ k : Fin n, if k.1 < x.l0Norm then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs
      · exact hω.le_one k
      · exact le_rfl
    have h2 : (∑ k : Fin n, if k.1 < x.l0Norm then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun k : Fin n ↦ k.1 < x.l0Norm).card : ℝ) := by
      simp [Finset.sum_boole]
    have h3 : (Finset.univ.filter fun k : Fin n ↦ k.1 < x.l0Norm).card ≤ x.l0Norm := by
      calc
        (Finset.univ.filter fun k : Fin n ↦ k.1 < x.l0Norm).card
            = ((Finset.univ.filter fun k : Fin n ↦ k.1 < x.l0Norm).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range x.l0Norm).card := Finset.card_le_card fun m hm ↦ by
            rw [Finset.mem_image] at hm
            obtain ⟨k, hk, rfl⟩ := hm
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        _ = x.l0Norm := Finset.card_range _
    exact h1.trans (h2 ▸ by exact_mod_cast h3)
  have hfirst : sortedL1L2 ω x ≤ (x.l0Norm : ℝ) / (1 - ω ⟨0, hω.dim_pos⟩) :=
    (sortedL1L2_le_sum_div_one_sub_zero hω x).trans
      (div_le_div_of_nonneg_right hsum_le h10.le)
  have hsecond : (x.l0Norm : ℝ) / (1 - ω ⟨0, hω.dim_pos⟩) ≤ (n : ℝ) / (1 - ω ⟨0, hω.dim_pos⟩) :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast (by simpa [Fintype.card_fin] using x.l0Norm_le_card)) h10.le
  exact ⟨hfirst, hsecond⟩

end Papers.arxiv_2308_04125

end
