/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia Horenko, Lukas Pospisil,
   "Linearly-scalable learning of smooth low-dimensional patterns with permutation-aided
   entropic dimension reduction", arXiv:2306.10287 (v1), https://arxiv.org/abs/2306.10287, DOI:
   https://doi.org/10.2140/camcos.2024.19.87. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10287.Defs

/-!
# Closed-Form Feature Weights, Pairwise Swaps, and Monotonic Alternating Minimization

This module formalizes Theorem 1(4), Theorem 1(5), and the monotonic alternating minimization
properties of Algorithm 1 from Horenko and Pospisil (`arXiv:2306.10287v1`):
- for any fixed data matrix $X$, permutation matrix $P$, and regularization parameter
  $\epsilon > 0$, the constrained minimization over $W \in \mathbb{P}^{(D)}$ admits the unique
  closed-form Gibbs / softmax solution
  $W^{(\epsilon)}_d = \exp(-\epsilon^{-1} S_d) / \sum_{d'=1}^D \exp(-\epsilon^{-1} S_{d'})$,
  which under periodic differencing $\Delta$ evaluates directly from cyclic differences in
  $O(DT)$ operations without forming $O(T^2)$ matrix products;
- the regularized objective is uniformly bounded below by $-\epsilon \log D$ on
  $\mathbb{P}^{(D)}$ and attains a global joint minimizer on
  $\mathbb{P}^{(D)} \times \mathbb{P}^{(T \times T)}$;
- for any fixed $(X, W, P)$, the pairwise transposition subproblem over $\pi_{i,j}$ admits a
  minimizer $(i^*, j^*)$ whose update $P^{\mathrm{new}} = \pi_{i^*, j^*} P$ does not increase
  $F^\epsilon_W[S^\epsilon](W, P)$, and for periodic differencing $\Delta$ ($T \ge 2$) each
  pairwise swap modifies at most four cyclic boundary terms per feature dimension
  ($O(DT^2)$ total search cost);
- alternating the pairwise $P$-step and closed-form $W$-step (evaluated at the updated permutation
  $P^{\mathrm{new}}$) produces a feasible trajectory whose objective values are antitone, stabilize
  in finitely many steps, and converge;
- evaluating the $W$-step at the stale permutation matrix $P^{(I)}$ (as written in Algorithm 1,
  `SER.tex:409`) strictly increases the objective on a concrete $4 \times 2$ data matrix.

## Main declarations

- `Papers.arxiv_2306_10287.closedFormWeights`: closed-form optimal weights $W^{(\epsilon)}$.
- `Papers.arxiv_2306_10287.entropicRegularizedFunctional_ge_neg_eps_mul_log`: uniform lower
  bound $-\epsilon \log D \le F^\epsilon_W[S^\epsilon](W, P)$ on $\mathbb{P}^{(D)}$.
- `Papers.arxiv_2306_10287.theorem_1_4_closedFormWeights_optimal`: global optimality of
  $W^{(\epsilon)}$ on $\mathbb{P}^{(D)}$ for $\epsilon > 0$.
- `Papers.arxiv_2306_10287.theorem_1_4_closedFormWeights_unique`: uniqueness of
  $W^{(\epsilon)}$ among all minimizers on $\mathbb{P}^{(D)}$ for $\epsilon > 0$.
- `Papers.arxiv_2306_10287.closedFormWeights_periodic_permMatrix`: direct $O(DT)$ cyclic
  difference formula for $W^{(\epsilon)}$ under periodic differencing.
- `Papers.arxiv_2306_10287.pairwisePermMatrix`: pairwise transposition matrix $\pi_{i,j}$.
- `Papers.arxiv_2306_10287.card_periodic_swap_boundary_le`: at most four cyclic boundary
  indices are affected by a pairwise row swap.
- `Papers.arxiv_2306_10287.patternNonSmoothness_periodic_swap_sub`: rank-2 local update identity
  for periodic differencing ($T \ge 2$) under a row transposition.
- `Papers.arxiv_2306_10287.expectedNonSmoothness_periodic_swap_sub`: rank-2 boundary update sum
  for $\mathbb{E}_W[S]$ under periodic differencing ($T \ge 2$).
- `Papers.arxiv_2306_10287.theorem_1_5_exists_optimal_pairwise_swap`: existence of an optimal
  pairwise swap $(i^*, j^*)$.
- `Papers.arxiv_2306_10287.theorem_1_5_pairwise_swap_monotone`: non-increase of $F^\epsilon_W$
  under an optimal pairwise swap.
- `Papers.arxiv_2306_10287.IsESPAAlternatingStep`: repaired alternating $(P, W)$-update step.
- `Papers.arxiv_2306_10287.theorem_1_5_iterate_monotone`: monotonic descent along alternating
  iterates.
- `Papers.arxiv_2306_10287.theorem_1_5_iterate_stabilizes`: finite-step stabilization of the
  objective values along any alternating trajectory.
- `Papers.arxiv_2306_10287.theorem_1_5_iterate_converges`: convergence of objective values along
  any alternating trajectory.
- `Papers.arxiv_2306_10287.exists_jointMinimizer`: existence of a global joint minimizer on
  $\mathbb{P}^{(D)} \times \mathbb{P}^{(T \times T)}$.
- `Papers.arxiv_2306_10287.exists_espa_trajectory`: existence of an alternating Algorithm 1
  trajectory from any initial pair.
- `Papers.arxiv_2306_10287.algorithm1_stale_P_breaks_monotonicity`: counterexample showing that
  evaluating the $W$-step at the stale $P^{(I)}$ (`SER.tex:409`) strictly increases the objective.
- `Papers.arxiv_2306_10287.jointMinimizer_and_alternatingStep_nonvacuity`: simultaneous concrete
  non-degenerate witness for `IsJointMinimizer` and `IsESPAAlternatingStep`.

## Source correspondence

- `SER.tex` lines 195–205 (`\label{theorem:theone}` items (4)–(5)).
- `SER.tex` lines 343–391 (proof of Theorem 1(4)–(5) and $O(DT)$ / $O(DT^2)$ complexity).
- `SER.tex` lines 398–418.

## Formalization notes

- `SER.tex:409` (`\label{alg:eSPAgeneric}`, `arXiv:2306.10287v1`): the $W$-step pseudocode prints
  "find $W^{(I+1)}$ evaluating the explicit solution (`\ref{eq:sol}`) for a fixed $P^{(I)}$"
  rather than the newly updated $P^{(I+1)}$ (whereas the proof at `SER.tex:388` explicitly states
  that non-smoothness values for the new permutation are reused in the following $W$-step).
  `algorithm1_stale_P_breaks_monotonicity` proves on a concrete $4 \times 2$ data matrix with
  periodic differencing and $\epsilon = 1$ that using the stale $P^{(I)}$ strictly increases
  $F^\epsilon_W$, while `IsESPAAlternatingStep` and `theorem_1_5_iterate_monotone` formalize the
  repaired step using $P^{(I+1)}$.
-/

public section

namespace Papers.arxiv_2306_10287

open Finset Matrix

/-! ### Theorem 1(4): Unique closed-form weights $W^{(\epsilon)}$ -/

/-- Closed-form Gibbs / softmax feature probability distribution
$W^{(\epsilon)}_d = \frac{\exp(-\epsilon^{-1} S_d)}{\sum_{d'=1}^D \exp(-\epsilon^{-1} S_{d'})}$.
-/
noncomputable def closedFormWeights {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) : Fin D → ℝ :=
  (Finset.univ : Finset (Fin D)).softmax fun d ↦ -(ε⁻¹ * patternNonSmoothness X Δ P d)

/-- Definitional expansion of `closedFormWeights`. -/
lemma closedFormWeights_def {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) :
    closedFormWeights X Δ P ε =
      (Finset.univ : Finset (Fin D)).softmax fun d ↦ -(ε⁻¹ * patternNonSmoothness X Δ P d) := by
  rfl

/-- Pointwise evaluation formula for `closedFormWeights`. -/
lemma closedFormWeights_apply {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) (d : Fin D) :
    closedFormWeights X Δ P ε d =
      Real.exp (-(ε⁻¹ * patternNonSmoothness X Δ P d)) /
        ∑ d' : Fin D, Real.exp (-(ε⁻¹ * patternNonSmoothness X Δ P d')) := by
  exact Finset.softmax_apply _ _ d

/-- For `D ≥ 1`, `closedFormWeights X Δ P ε` belongs to the simplex $\mathbb{P}^{(D)}$. -/
theorem closedFormWeights_mem_probSimplex {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) :
    isProbSimplex (closedFormWeights X Δ P ε) := by
  rw [isProbSimplex_iff_isSimplexWeightOn]
  exact Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _

/-- For `D ≥ 1`, every component of `closedFormWeights X Δ P ε` is strictly positive. -/
theorem closedFormWeights_pos {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) (d : Fin D) :
    0 < closedFormWeights X Δ P ε d := by
  exact Finset.softmax_pos Finset.univ_nonempty _ d

/-- Exact algebraic relation between `entropicRegularizedFunctional` and `Finset.softmin`. -/
lemma entropicRegularizedFunctional_eq_gibbs {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    (ε : ℝ) (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) :
    entropicRegularizedFunctional X Δ ε W P =
      ∑ d : Fin D, W d * patternNonSmoothness X Δ P d +
        (ε⁻¹)⁻¹ * ∑ d : Fin D, W d * Real.log (W d) := by
  rw [entropicRegularizedFunctional_def, expectedNonSmoothness_def, shannonEntropyTerm_def,
    inv_inv]

/-- Uniform lower bound on the entropy-regularized objective: for $\epsilon > 0$ and any
$W \in \mathbb{P}^{(D)}$, $-\epsilon \log D \le F^\epsilon_W[S^\epsilon](W, P)$. -/
theorem entropicRegularizedFunctional_ge_neg_eps_mul_log {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) {ε : ℝ} (hε : 0 < ε)
    {W : Fin D → ℝ} (hW : isProbSimplex W) (P : Matrix (Fin T) (Fin T) ℝ) :
    -(ε * Real.log D) ≤ entropicRegularizedFunctional X Δ ε W P := by
  have hβ : 0 < ε⁻¹ := inv_pos.mpr hε
  have hw_simp : (Finset.univ : Finset (Fin D)).IsSimplexWeightOn W :=
    (isProbSimplex_iff_isSimplexWeightOn W).mp hW
  have huniv : (Finset.univ : Finset (Fin D)).Nonempty := Finset.univ_nonempty
  have hsoft :
      (Finset.univ : Finset (Fin D)).softmin ε⁻¹ (patternNonSmoothness X Δ P) ≤
        entropicRegularizedFunctional X Δ ε W P := by
    rw [entropicRegularizedFunctional_eq_gibbs]
    exact Finset.softmin_le_sum_mul_add_inv_mul_sum_mul_log hw_simp hβ _
  have hinf_le := Finset.inf'_sub_log_card_div_le_softmin huniv hβ (patternNonSmoothness X Δ P)
  have hinf_nonneg :
      0 ≤ (Finset.univ : Finset (Fin D)).inf' huniv (patternNonSmoothness X Δ P) :=
    Finset.le_inf' huniv _ fun d _ ↦ patternNonSmoothness_nonneg X Δ P d
  have hcard : ((Finset.univ : Finset (Fin D)).card : ℝ) = (D : ℝ) := by
    simp
  rw [hcard, div_inv_eq_mul, mul_comm (Real.log D) ε] at hinf_le
  linarith

/-- Global optimality of $W^{(\epsilon)}$: for fixed $X$, $P$, and $\epsilon > 0$,
$W^{(\epsilon)}$ minimizes $F^\epsilon_W[S^\epsilon](W, P)$ over all $W \in \mathbb{P}^{(D)}$. -/
theorem theorem_1_4_closedFormWeights_optimal {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) {ε : ℝ} (hε : 0 < ε)
    {W : Fin D → ℝ} (hW : isProbSimplex W) :
    entropicRegularizedFunctional X Δ ε (closedFormWeights X Δ P ε) P ≤
      entropicRegularizedFunctional X Δ ε W P := by
  have hβ : 0 < ε⁻¹ := inv_pos.mpr hε
  have hw_simp : (Finset.univ : Finset (Fin D)).IsSimplexWeightOn W :=
    (isProbSimplex_iff_isSimplexWeightOn W).mp hW
  have hopt_simp :
      (Finset.univ : Finset (Fin D)).IsSimplexWeightOn (closedFormWeights X Δ P ε) :=
    (isProbSimplex_iff_isSimplexWeightOn _).mp (closedFormWeights_mem_probSimplex X Δ P ε)
  have hval_opt :
      entropicRegularizedFunctional X Δ ε (closedFormWeights X Δ P ε) P =
        (Finset.univ : Finset (Fin D)).softmin ε⁻¹ (patternNonSmoothness X Δ P) := by
    rw [entropicRegularizedFunctional_eq_gibbs]
    exact (Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hopt_simp hβ _).mpr
      fun _ _ ↦ rfl
  rw [hval_opt, entropicRegularizedFunctional_eq_gibbs]
  exact Finset.softmin_le_sum_mul_add_inv_mul_sum_mul_log hw_simp hβ _

/-- Uniqueness of $W^{(\epsilon)}$: for $\epsilon > 0$, a probability distribution
$W \in \mathbb{P}^{(D)}$ attains the minimum value of $F^\epsilon_W[S^\epsilon](\cdot, P)$ if and
only if $W = W^{(\epsilon)}$. -/
theorem theorem_1_4_closedFormWeights_unique {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) {ε : ℝ} (hε : 0 < ε)
    {W : Fin D → ℝ} (hW : isProbSimplex W) :
    entropicRegularizedFunctional X Δ ε W P =
        entropicRegularizedFunctional X Δ ε (closedFormWeights X Δ P ε) P ↔
      W = closedFormWeights X Δ P ε := by
  have hβ : 0 < ε⁻¹ := inv_pos.mpr hε
  have hw_simp : (Finset.univ : Finset (Fin D)).IsSimplexWeightOn W :=
    (isProbSimplex_iff_isSimplexWeightOn W).mp hW
  have hopt_simp :
      (Finset.univ : Finset (Fin D)).IsSimplexWeightOn (closedFormWeights X Δ P ε) :=
    (isProbSimplex_iff_isSimplexWeightOn _).mp (closedFormWeights_mem_probSimplex X Δ P ε)
  have hval_opt :
      entropicRegularizedFunctional X Δ ε (closedFormWeights X Δ P ε) P =
        (Finset.univ : Finset (Fin D)).softmin ε⁻¹ (patternNonSmoothness X Δ P) := by
    rw [entropicRegularizedFunctional_eq_gibbs]
    exact (Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hopt_simp hβ _).mpr
      fun _ _ ↦ rfl
  rw [hval_opt, entropicRegularizedFunctional_eq_gibbs,
    Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hw_simp hβ _]
  exact ⟨fun h ↦ funext fun d ↦ h d (Finset.mem_univ d), fun h d _ ↦ congrFun h d⟩

/-- Direct $O(DT)$ evaluation formula for `closedFormWeights` under periodic differencing and a
crisp permutation matrix $P = \sigma.\mathrm{permMatrix}\;\mathbb{R}$, bypassing $O(T^2)$ matrix
multiplications. -/
theorem closedFormWeights_periodic_permMatrix {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (σ : Equiv.Perm (Fin T)) (ε : ℝ) (d : Fin D) :
    closedFormWeights X (periodicDiffMatrix T) (σ.permMatrix ℝ) ε d =
      Real.exp (-(ε⁻¹ * ∑ t : Fin T, (X (σ (nextMod t)) d - X (σ t) d) ^ 2)) /
        ∑ d' : Fin D,
          Real.exp (-(ε⁻¹ * ∑ t : Fin T, (X (σ (nextMod t)) d' - X (σ t) d') ^ 2)) := by
  simp only [closedFormWeights_apply, patternNonSmoothness_periodic_permMatrix]

/-! ### Theorem 1(5): Pairwise permutations and monotonic descent -/

/-- Pairwise permutation matrix $\pi_{i,j} \in \mathbb{P}^{(T \times T)}$ interchanging coordinates
$i$ and $j$ and fixing all other coordinates (`Equiv.swap i j`). When $i = j$, $\pi_{i,i} = I$. -/
def pairwisePermMatrix {T : ℕ} (i j : Fin T) : Matrix (Fin T) (Fin T) ℝ :=
  (Equiv.swap i j).permMatrix ℝ

/-- Definitional expansion of `pairwisePermMatrix`. -/
lemma pairwisePermMatrix_def {T : ℕ} (i j : Fin T) :
    pairwisePermMatrix i j = (Equiv.swap i j).permMatrix ℝ := by
  rfl

/-- Every pairwise transposition matrix $\pi_{i,j}$ satisfies `isPermutationMatrix`. -/
@[simp]
lemma pairwisePermMatrix_isPermutationMatrix {T : ℕ} (i j : Fin T) :
    isPermutationMatrix (pairwisePermMatrix i j) := by
  exact permMatrix_isPermutationMatrix (Equiv.swap i j)

/-- For $i = j$, the pairwise transposition matrix $\pi_{i,i}$ equals the identity matrix $I$. -/
@[simp]
lemma pairwisePermMatrix_self {T : ℕ} (i : Fin T) :
    pairwisePermMatrix i i = 1 := by
  simp [pairwisePermMatrix_def]

/-- Multiplying a vector $y \in \mathbb{R}^T$ by $\pi_{i,j}$ swaps entries $i$ and $j$. -/
@[simp]
lemma pairwisePermMatrix_mulVec_apply {T : ℕ} (i j : Fin T) (y : Fin T → ℝ) (t : Fin T) :
    (pairwisePermMatrix i j *ᵥ y) t = y (Equiv.swap i j t) := by
  simp [pairwisePermMatrix_def, Matrix.permMatrix_mulVec]

/-- For $T \ge 2$, the cyclic boundary index set $\{i - 1, i, j - 1, j\}$ affected by a pairwise
swap of indices $i$ and $j$ has cardinality at most `4`. -/
lemma card_periodic_swap_boundary_le (n : ℕ) (i j : Fin (n + 2)) :
    ({i - 1, i, j - 1, j} : Finset (Fin (n + 2))).card ≤ 4 := by
  calc
    ({i - 1, i, j - 1, j} : Finset (Fin (n + 2))).card
      ≤ ({i, j - 1, j} : Finset (Fin (n + 2))).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({j - 1, j} : Finset (Fin (n + 2))).card + 1 + 1 := by
        gcongr
        exact Finset.card_insert_le _ _
    _ ≤ ({j} : Finset (Fin (n + 2))).card + 1 + 1 + 1 := by
        gcongr
        exact Finset.card_insert_le _ _
    _ = 4 := by simp

/-- Rank-2 local update identity for periodic differencing ($T \ge 2$): swapping rows $i$ and $j$
of $y = P X_{:,d}$ leaves every periodic forward difference $(\Delta y)_t$ outside the four-element
boundary set $\{i - 1, i, j - 1, j\}$ unchanged, so $S_d(\pi_{i,j} P) - S_d(P)$ reduces to a sum
over at most four cyclic boundary indices. -/
theorem patternNonSmoothness_periodic_swap_sub {n D : ℕ}
    (X : Matrix (Fin (n + 2)) (Fin D) ℝ) (P : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (i j : Fin (n + 2)) (d : Fin D) :
    patternNonSmoothness X (periodicDiffMatrix (n + 2)) (pairwisePermMatrix i j * P) d -
        patternNonSmoothness X (periodicDiffMatrix (n + 2)) P d =
      ∑ t ∈ ({i - 1, i, j - 1, j} : Finset (Fin (n + 2))),
        (((periodicDiffMatrix (n + 2) *ᵥ
            ((pairwisePermMatrix i j * P) *ᵥ fun s ↦ X s d)) t) ^ 2 -
          ((periodicDiffMatrix (n + 2) *ᵥ (P *ᵥ fun s ↦ X s d)) t) ^ 2) := by
  let y : Fin (n + 2) → ℝ := P *ᵥ fun s ↦ X s d
  have hmul : (pairwisePermMatrix i j * P) *ᵥ (fun s ↦ X s d) = pairwisePermMatrix i j *ᵥ y := by
    rw [Matrix.mulVec_mulVec]
  rw [patternNonSmoothness_def, patternNonSmoothness_def, ← Finset.sum_sub_distrib, hmul]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht1, ht2, ht3, ht4⟩
  have h_t_i : t ≠ i := ht2
  have h_t_j : t ≠ j := ht4
  have h_t1_i : t + 1 ≠ i := fun h ↦ ht1 (eq_sub_of_add_eq h)
  have h_t1_j : t + 1 ≠ j := fun h ↦ ht3 (eq_sub_of_add_eq h)
  simp only [periodicDiffMatrix_mulVec_apply, nextMod_eq_add_one, pairwisePermMatrix_mulVec_apply,
    Equiv.swap_apply_of_ne_of_ne h_t1_i h_t1_j, Equiv.swap_apply_of_ne_of_ne h_t_i h_t_j]
  dsimp only [y]
  rw [sub_self]

/-- Rank-2 local update identity for expected periodic non-smoothness ($T \ge 2$): swapping rows
$i$ and $j$ changes $\mathbb{E}_W[S]$ by a weighted sum over `d : Fin D` and the at-most-four
cyclic boundary indices $\{i - 1, i, j - 1, j\}$, justifying $O(D)$ evaluation per pair and
$O(DT^2)$ total pairwise search cost. -/
theorem expectedNonSmoothness_periodic_swap_sub {n D : ℕ}
    (X : Matrix (Fin (n + 2)) (Fin D) ℝ) (W : Fin D → ℝ)
    (P : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (i j : Fin (n + 2)) :
    expectedNonSmoothness X (periodicDiffMatrix (n + 2)) W (pairwisePermMatrix i j * P) -
        expectedNonSmoothness X (periodicDiffMatrix (n + 2)) W P =
      ∑ d : Fin D, W d *
        ∑ t ∈ ({i - 1, i, j - 1, j} : Finset (Fin (n + 2))),
          (((periodicDiffMatrix (n + 2) *ᵥ
              ((pairwisePermMatrix i j * P) *ᵥ fun s ↦ X s d)) t) ^ 2 -
            ((periodicDiffMatrix (n + 2) *ᵥ (P *ᵥ fun s ↦ X s d)) t) ^ 2) := by
  rw [expectedNonSmoothness_def, expectedNonSmoothness_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← mul_sub, patternNonSmoothness_periodic_swap_sub]

/-- Existence of an optimal pairwise permutation: for any nonempty index set `Fin T`, data $X$,
weights $W$, and matrix $P$, there exists a pair $(i^*, j^*)$ minimizing
$\mathbb{E}_W[S](W, \pi_{i,j} P)$ over all pairs $(i, j)$ in `Fin T × Fin T`. -/
theorem theorem_1_5_exists_optimal_pairwise_swap {T D : ℕ} [Nonempty (Fin T)]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) :
    ∃ i_opt j_opt : Fin T, ∀ i j : Fin T,
      expectedNonSmoothness X Δ W (pairwisePermMatrix i_opt j_opt * P) ≤
        expectedNonSmoothness X Δ W (pairwisePermMatrix i j * P) := by
  have huniv : (Finset.univ : Finset (Fin T × Fin T)).Nonempty := Finset.univ_nonempty
  obtain ⟨⟨i_opt, j_opt⟩, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin T × Fin T))
      (fun p : Fin T × Fin T ↦ expectedNonSmoothness X Δ W (pairwisePermMatrix p.1 p.2 * P))
      huniv
  exact ⟨i_opt, j_opt, fun i j ↦ hmin (i, j) (Finset.mem_univ (i, j))⟩

/-- Monotonicity of the pairwise permutation step: if $(i^*, j^*)$ minimizes
$\mathbb{E}_W[S](W, \pi_{i,j} P)$ over all pairs $(i, j)$, then $P^{\mathrm{new}} = \pi_{i^*,j^*} P$
satisfies $F^\epsilon_W[S^\epsilon](W, P^{\mathrm{new}}) \le F^\epsilon_W[S^\epsilon](W, P)$. -/
theorem theorem_1_5_pairwise_swap_monotone {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    (ε : ℝ) (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ)
    {i_opt j_opt : Fin T}
    (hopt : ∀ i j : Fin T,
      expectedNonSmoothness X Δ W (pairwisePermMatrix i_opt j_opt * P) ≤
        expectedNonSmoothness X Δ W (pairwisePermMatrix i j * P)) :
    entropicRegularizedFunctional X Δ ε W (pairwisePermMatrix i_opt j_opt * P) ≤
      entropicRegularizedFunctional X Δ ε W P := by
  have hdiag := hopt i_opt i_opt
  rw [pairwisePermMatrix_self, Matrix.one_mul] at hdiag
  rw [entropicRegularizedFunctional_def, entropicRegularizedFunctional_def]
  linarith

/-- One alternating step `(W, P) ↦ (W_new, P_new)` of the repaired alternating minimization loop:
`P_new = \pi_{i^*, j^*} P` is an optimal pairwise swap for `(W, P)` and `W_new = W^{(\epsilon)}`
is the closed-form optimal weight vector evaluated at the updated permutation `P_new`. -/
def IsESPAAlternatingStep {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ)
    (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ)
    (W_new : Fin D → ℝ) (P_new : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  ∃ i_opt j_opt : Fin T,
    (∀ i j : Fin T,
      expectedNonSmoothness X Δ W (pairwisePermMatrix i_opt j_opt * P) ≤
        expectedNonSmoothness X Δ W (pairwisePermMatrix i j * P)) ∧
    P_new = pairwisePermMatrix i_opt j_opt * P ∧
    W_new = closedFormWeights X Δ P_new ε

/-- Unfolding equivalence for `IsESPAAlternatingStep`. -/
@[simp]
lemma isESPAAlternatingStep_iff {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ)
    (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ)
    (W_new : Fin D → ℝ) (P_new : Matrix (Fin T) (Fin T) ℝ) :
    IsESPAAlternatingStep X Δ ε W P W_new P_new ↔
      ∃ i_opt j_opt : Fin T,
        (∀ i j : Fin T,
          expectedNonSmoothness X Δ W (pairwisePermMatrix i_opt j_opt * P) ≤
            expectedNonSmoothness X Δ W (pairwisePermMatrix i j * P)) ∧
        P_new = pairwisePermMatrix i_opt j_opt * P ∧
        W_new = closedFormWeights X Δ P_new ε := by
  rfl

/-- Monotonic descent of a single alternating step: for $\epsilon > 0$ and $D \ge 1$,
each alternating $(P, W)$-update preserves feasibility and satisfies
$F^\epsilon_W(W^{\mathrm{new}}, P^{\mathrm{new}}) \le F^\epsilon_W(W, P)$. -/
theorem theorem_1_5_alternating_step_monotone {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    {ε : ℝ} (hε : 0 < ε)
    {W : Fin D → ℝ} (hW : isProbSimplex W)
    {P : Matrix (Fin T) (Fin T) ℝ} (hP : isPermutationMatrix P)
    {W_new : Fin D → ℝ} {P_new : Matrix (Fin T) (Fin T) ℝ}
    (hstep : IsESPAAlternatingStep X Δ ε W P W_new P_new) :
    isProbSimplex W_new ∧ isPermutationMatrix P_new ∧
      entropicRegularizedFunctional X Δ ε W_new P_new ≤
        entropicRegularizedFunctional X Δ ε W P := by
  rcases hstep with ⟨i_opt, j_opt, hopt, rfl, rfl⟩
  refine ⟨closedFormWeights_mem_probSimplex X Δ _ ε,
    (pairwisePermMatrix_isPermutationMatrix i_opt j_opt).mul hP, ?_⟩
  exact (theorem_1_4_closedFormWeights_optimal X Δ _ hε hW).trans
    (theorem_1_5_pairwise_swap_monotone X Δ ε W P hopt)

/-- Monotonic descent along any sequence of alternating iterates: if `(W_seq 0, P_seq 0)` is
feasible and each `(W_seq (k + 1), P_seq (k + 1))` is obtained via `IsESPAAlternatingStep`, then
`(W_seq k, P_seq k)` remains feasible for all `k` and $k \mapsto F^\epsilon_W(W^{(k)}, P^{(k)})$
is antitone (`Antitone`). -/
theorem theorem_1_5_iterate_monotone {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (W_seq : ℕ → Fin D → ℝ) (P_seq : ℕ → Matrix (Fin T) (Fin T) ℝ)
    (hW0 : isProbSimplex (W_seq 0)) (hP0 : isPermutationMatrix (P_seq 0))
    (hsteps : ∀ k : ℕ,
      IsESPAAlternatingStep X Δ ε (W_seq k) (P_seq k) (W_seq (k + 1)) (P_seq (k + 1))) :
    (∀ k : ℕ, isProbSimplex (W_seq k) ∧ isPermutationMatrix (P_seq k)) ∧
      Antitone (fun k : ℕ ↦ entropicRegularizedFunctional X Δ ε (W_seq k) (P_seq k)) := by
  have hfeas : ∀ k : ℕ, isProbSimplex (W_seq k) ∧ isPermutationMatrix (P_seq k) := by
    intro k
    induction k with
    | zero => exact ⟨hW0, hP0⟩
    | succ k ih =>
      exact ⟨(theorem_1_5_alternating_step_monotone X Δ hε ih.1 ih.2 (hsteps k)).1,
        (theorem_1_5_alternating_step_monotone X Δ hε ih.1 ih.2 (hsteps k)).2.1⟩
  refine ⟨hfeas, antitone_nat_of_succ_le fun k ↦ ?_⟩
  exact (theorem_1_5_alternating_step_monotone X Δ hε (hfeas k).1 (hfeas k).2 (hsteps k)).2.2

/-- Finite-step stabilization along any feasible alternating trajectory: because all iterates for
`k ≥ 1` have permutation matrices from the finite group `Equiv.Perm (Fin T)` paired with their
closed-form Gibbs weights, the antitone objective sequence becomes eventually constant. -/
theorem theorem_1_5_iterate_stabilizes {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (W_seq : ℕ → Fin D → ℝ) (P_seq : ℕ → Matrix (Fin T) (Fin T) ℝ)
    (hW0 : isProbSimplex (W_seq 0)) (hP0 : isPermutationMatrix (P_seq 0))
    (hsteps : ∀ k : ℕ,
      IsESPAAlternatingStep X Δ ε (W_seq k) (P_seq k) (W_seq (k + 1)) (P_seq (k + 1))) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      entropicRegularizedFunctional X Δ ε (W_seq k) (P_seq k) =
        entropicRegularizedFunctional X Δ ε (W_seq K) (P_seq K) := by
  classical
  have ⟨hfeas, hanti⟩ := theorem_1_5_iterate_monotone X Δ hε W_seq P_seq hW0 hP0 hsteps
  let f : ℕ → ℝ := fun k ↦ entropicRegularizedFunctional X Δ ε (W_seq k) (P_seq k)
  let g : Equiv.Perm (Fin T) → ℝ := fun σ ↦
    entropicRegularizedFunctional X Δ ε (closedFormWeights X Δ (σ.permMatrix ℝ) ε)
      (σ.permMatrix ℝ)
  have hval_succ : ∀ k : ℕ, ∃ σ : Equiv.Perm (Fin T), f (k + 1) = g σ := by
    intro k
    rcases (isPermutationMatrix_iff_exists_permMatrix (P_seq (k + 1))).mp (hfeas (k + 1)).2 with
      ⟨σ, hσ⟩
    rcases hsteps k with ⟨_, _, _, _, hW_succ⟩
    exact ⟨σ, by simp only [f, g, hW_succ, hσ]⟩
  let S : Finset (Equiv.Perm (Fin T)) :=
    Finset.univ.filter fun σ ↦ ∃ k : ℕ, f (k + 1) = g σ
  have hS_ne : S.Nonempty := by
    obtain ⟨σ₀, hσ₀⟩ := hval_succ 0
    exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, 0, hσ₀⟩⟩
  obtain ⟨σ_min, hσ_min_mem, hσ_min_le⟩ := Finset.exists_min_image S g hS_ne
  obtain ⟨K₀, hK₀⟩ := (Finset.mem_filter.mp hσ_min_mem).2
  refine ⟨K₀ + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨σ_m, hσ_m⟩ := hval_succ m
  have hσ_m_mem : σ_m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ_m, m, hσ_m⟩
  have hle : f (m + 1) ≤ f (K₀ + 1) := hanti hk
  have hge : f (K₀ + 1) ≤ f (m + 1) := by
    rw [hK₀, hσ_m]
    exact hσ_min_le σ_m hσ_m_mem
  exact le_antisymm hle hge

/-- Convergence of the objective values along any feasible alternating trajectory. -/
theorem theorem_1_5_iterate_converges {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (W_seq : ℕ → Fin D → ℝ) (P_seq : ℕ → Matrix (Fin T) (Fin T) ℝ)
    (hW0 : isProbSimplex (W_seq 0)) (hP0 : isPermutationMatrix (P_seq 0))
    (hsteps : ∀ k : ℕ,
      IsESPAAlternatingStep X Δ ε (W_seq k) (P_seq k) (W_seq (k + 1)) (P_seq (k + 1))) :
    ∃ L : ℝ, Filter.Tendsto
      (fun k : ℕ ↦ entropicRegularizedFunctional X Δ ε (W_seq k) (P_seq k))
      Filter.atTop (nhds L) := by
  obtain ⟨K, hK⟩ := theorem_1_5_iterate_stabilizes X Δ hε W_seq P_seq hW0 hP0 hsteps
  exact ⟨entropicRegularizedFunctional X Δ ε (W_seq K) (P_seq K),
    tendsto_atTop_of_eventually_const hK⟩

/-- Finite-step termination of the Algorithm 1 `while δF > tol` stopping criterion: for any
tolerance `tol ≥ 0`, any feasible alternating trajectory reaches a step `K` where
`F(W^{(K)}, P^{(K)}) - F(W^{(K+1)}, P^{(K+1)}) ≤ tol`. -/
theorem theorem_1_5_while_terminates {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (W_seq : ℕ → Fin D → ℝ) (P_seq : ℕ → Matrix (Fin T) (Fin T) ℝ)
    (hW0 : isProbSimplex (W_seq 0)) (hP0 : isPermutationMatrix (P_seq 0))
    (hsteps : ∀ k : ℕ,
      IsESPAAlternatingStep X Δ ε (W_seq k) (P_seq k) (W_seq (k + 1)) (P_seq (k + 1)))
    {tol : ℝ} (htol : 0 ≤ tol) :
    ∃ K : ℕ,
      entropicRegularizedFunctional X Δ ε (W_seq K) (P_seq K) -
        entropicRegularizedFunctional X Δ ε (W_seq (K + 1)) (P_seq (K + 1)) ≤ tol := by
  obtain ⟨K, hK⟩ := theorem_1_5_iterate_stabilizes X Δ hε W_seq P_seq hW0 hP0 hsteps
  refine ⟨K, ?_⟩
  rw [hK (K + 1) (Nat.le_succ K), sub_self]
  exact htol

/-- General existence of a global joint minimizer on
$\mathbb{P}^{(D)} \times \mathbb{P}^{(T \times T)}$ for every $D \ge 1$, every $T$, and every
$\epsilon > 0$. -/
theorem exists_jointMinimizer {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W_opt P_opt, IsJointMinimizer X Δ ε W_opt P_opt := by
  let g : Equiv.Perm (Fin T) → ℝ := fun σ ↦
    entropicRegularizedFunctional X Δ ε (closedFormWeights X Δ (σ.permMatrix ℝ) ε)
      (σ.permMatrix ℝ)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin T))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨σ_opt, _, hmin⟩ := Finset.exists_min_image Finset.univ g huniv
  refine ⟨closedFormWeights X Δ (σ_opt.permMatrix ℝ) ε, σ_opt.permMatrix ℝ, ?_⟩
  rw [isJointMinimizer_iff]
  refine ⟨closedFormWeights_mem_probSimplex X Δ _ ε, permMatrix_isPermutationMatrix σ_opt, ?_⟩
  intro W P hW hP
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_iff_exists_permMatrix P).mp hP
  exact (hmin σ (Finset.mem_univ σ)).trans
    (theorem_1_4_closedFormWeights_optimal X Δ (σ.permMatrix ℝ) hε hW)

/-- Existence of an infinite alternating trajectory starting from any initial pair `(W₀, P₀)` when
`Fin T` is nonempty. -/
theorem exists_espa_trajectory {T D : ℕ} [Nonempty (Fin T)]
    (X : Matrix (Fin T) (Fin D) ℝ) (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ)
    (W₀ : Fin D → ℝ) (P₀ : Matrix (Fin T) (Fin T) ℝ) :
    ∃ (W_seq : ℕ → Fin D → ℝ) (P_seq : ℕ → Matrix (Fin T) (Fin T) ℝ),
      W_seq 0 = W₀ ∧ P_seq 0 = P₀ ∧
      ∀ k : ℕ,
        IsESPAAlternatingStep X Δ ε (W_seq k) (P_seq k) (W_seq (k + 1)) (P_seq (k + 1)) := by
  classical
  let step : (Fin D → ℝ) × Matrix (Fin T) (Fin T) ℝ →
      (Fin D → ℝ) × Matrix (Fin T) (Fin T) ℝ := fun wp ↦
    let h := theorem_1_5_exists_optimal_pairwise_swap X Δ wp.1 wp.2
    let i_opt := Classical.choose h
    let j_opt := Classical.choose (Classical.choose_spec h)
    let P_new := pairwisePermMatrix i_opt j_opt * wp.2
    (closedFormWeights X Δ P_new ε, P_new)
  let seq : ℕ → (Fin D → ℝ) × Matrix (Fin T) (Fin T) ℝ :=
    Nat.rec (W₀, P₀) fun _ wp ↦ step wp
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, rfl, rfl, fun k ↦ ?_⟩
  let h := theorem_1_5_exists_optimal_pairwise_swap X Δ (seq k).1 (seq k).2
  exact ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose_spec (Classical.choose_spec h), rfl, rfl⟩

/-! ### Counterexample for stale $P^{(I)}$ in the $W$-step and non-vacuity witness -/

/-- Counterexample showing that updating $W$ from the stale permutation matrix $P_0$ rather than
the newly updated $P_{\mathrm{new}} = \pi_{i^*, j^*} P_0$ strictly increases the objective
functional $F^\epsilon_W[S^\epsilon]$ on a concrete $4 \times 2$ data matrix with periodic
differencing and $\epsilon = 1$, even when $(i^*, j^*) = (1, 2)$ is an optimal pairwise swap. -/
theorem algorithm1_stale_P_breaks_monotonicity :
    let X : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 0, 8; 10, 0; 10, 8]
    let Δ : Matrix (Fin 4) (Fin 4) ℝ := periodicDiffMatrix 4
    let W₀ : Fin 2 → ℝ := fun d ↦ if d = 0 then 0 else 1
    let P₀ : Matrix (Fin 4) (Fin 4) ℝ := 1
    let i_opt : Fin 4 := 1
    let j_opt : Fin 4 := 2
    let P_new : Matrix (Fin 4) (Fin 4) ℝ := pairwisePermMatrix i_opt j_opt * P₀
    let W_stale : Fin 2 → ℝ := closedFormWeights X Δ P₀ 1
    isProbSimplex W₀ ∧ isPermutationMatrix P₀ ∧
      (∀ i j : Fin 4,
        expectedNonSmoothness X Δ W₀ (pairwisePermMatrix i_opt j_opt * P₀) ≤
          expectedNonSmoothness X Δ W₀ (pairwisePermMatrix i j * P₀)) ∧
      entropicRegularizedFunctional X Δ 1 W₀ P₀ <
        entropicRegularizedFunctional X Δ 1 W_stale P_new := by
  intro X Δ W₀ P₀ i_opt j_opt P_new W_stale
  have hP0_eq : P₀ = (1 : Equiv.Perm (Fin 4)).permMatrix ℝ := by
    simp [P₀]
  have hPswap_eq (i j : Fin 4) :
      pairwisePermMatrix i j * P₀ = (Equiv.swap i j).permMatrix ℝ := by
    simp [P₀, pairwisePermMatrix_def]
  have hS_swap (i j : Fin 4) (d : Fin 2) :
      patternNonSmoothness X Δ (pairwisePermMatrix i j * P₀) d =
        ∑ t : Fin 4, (X (Equiv.swap i j (t + 1)) d - X (Equiv.swap i j t) d) ^ 2 := by
    rw [hPswap_eq, show Δ = periodicDiffMatrix 4 from rfl,
      patternNonSmoothness_periodic_permMatrix]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [nextMod_eq_add_one]
  have hS0_P0 : patternNonSmoothness X Δ P₀ 0 = 200 := by
    rw [hP0_eq, show Δ = periodicDiffMatrix 4 from rfl, patternNonSmoothness_periodic_permMatrix]
    simp only [Fin.sum_univ_four, Equiv.Perm.coe_one, id_eq, nextMod_eq_add_one, X]
    norm_num
  have hS1_P0 : patternNonSmoothness X Δ P₀ 1 = 256 := by
    rw [hP0_eq, show Δ = periodicDiffMatrix 4 from rfl, patternNonSmoothness_periodic_permMatrix]
    simp only [Fin.sum_univ_four, Equiv.Perm.coe_one, id_eq, nextMod_eq_add_one, X]
    norm_num
  have hS0_Pnew : patternNonSmoothness X Δ P_new 0 = 400 := by
    rw [show P_new = pairwisePermMatrix i_opt j_opt * P₀ from rfl, hS_swap]
    simp only [Fin.sum_univ_four, i_opt, j_opt, Equiv.swap_apply_def, X]
    norm_num
  have hS1_Pnew : patternNonSmoothness X Δ P_new 1 = 128 := by
    rw [show P_new = pairwisePermMatrix i_opt j_opt * P₀ from rfl, hS_swap]
    simp only [Fin.sum_univ_four, i_opt, j_opt, Equiv.swap_apply_def, X]
    norm_num
  have hW0_simp : isProbSimplex W₀ := by
    rw [isProbSimplex_def]
    refine ⟨fun d ↦ by fin_cases d <;> simp [W₀], ?_⟩
    simp [W₀, Fin.sum_univ_two]
  have hP0_perm : isPermutationMatrix P₀ := by
    rw [hP0_eq]
    exact permMatrix_isPermutationMatrix 1
  have hexp_W0 (P : Matrix (Fin 4) (Fin 4) ℝ) :
      expectedNonSmoothness X Δ W₀ P = patternNonSmoothness X Δ P 1 := by
    simp [expectedNonSmoothness_def, Fin.sum_univ_two, W₀]
  have hopt_swap : ∀ i j : Fin 4,
      expectedNonSmoothness X Δ W₀ (pairwisePermMatrix i_opt j_opt * P₀) ≤
        expectedNonSmoothness X Δ W₀ (pairwisePermMatrix i j * P₀) := by
    intro i j
    rw [hexp_W0, hexp_W0, show pairwisePermMatrix i_opt j_opt * P₀ = P_new from rfl,
      hS1_Pnew, hS_swap]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_four, Equiv.swap_apply_def, X] <;> norm_num
  have hF0 : entropicRegularizedFunctional X Δ 1 W₀ P₀ = 256 := by
    rw [entropicRegularizedFunctional_def, hexp_W0, hS1_P0, shannonEntropyTerm_def,
      Fin.sum_univ_two]
    simp [W₀]
  have hW_stale_simp : isProbSimplex W_stale := closedFormWeights_mem_probSimplex X Δ P₀ 1
  have hW_stale_sum : W_stale 0 + W_stale 1 = 1 := by
    have hsum := ((isProbSimplex_iff_isSimplexWeightOn W_stale).mp hW_stale_simp).2
    simpa [Fin.sum_univ_two] using hsum
  have hW_stale_0_eq :
      W_stale 0 = Real.exp (-200 : ℝ) / (Real.exp (-200 : ℝ) + Real.exp (-256 : ℝ)) := by
    rw [show W_stale = closedFormWeights X Δ P₀ 1 from rfl, closedFormWeights_apply,
      Fin.sum_univ_two, hS0_P0, hS1_P0]
    norm_num
  have hW_stale_0_gt : (4 : ℝ) / 5 < W_stale 0 := by
    rw [hW_stale_0_eq, lt_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have hexp56 : (4 : ℝ) < Real.exp 56 := by linarith [Real.add_one_le_exp (56 : ℝ)]
    have hsplit : Real.exp (-200 : ℝ) = Real.exp 56 * Real.exp (-256 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    have h4_lt : 4 * Real.exp (-256 : ℝ) < Real.exp (-200 : ℝ) := by
      rw [hsplit]
      exact mul_lt_mul_of_pos_right hexp56 (Real.exp_pos _)
    linarith
  have hent_ge : -1 ≤ shannonEntropyTerm 1 W_stale := by
    have hlow :=
      entropicRegularizedFunctional_ge_neg_eps_mul_log
        (0 : Matrix (Fin 4) (Fin 2) ℝ) (0 : Matrix (Fin 4) (Fin 4) ℝ)
        (by norm_num : (0 : ℝ) < 1) hW_stale_simp P₀
    have hzero :
        entropicRegularizedFunctional (0 : Matrix (Fin 4) (Fin 2) ℝ)
          (0 : Matrix (Fin 4) (Fin 4) ℝ) 1 W_stale P₀ = shannonEntropyTerm 1 W_stale := by
      simp [entropicRegularizedFunctional_def, expectedNonSmoothness_def, patternNonSmoothness_def]
    rw [hzero] at hlow
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num at hlow
    linarith
  have hF_stale :
      entropicRegularizedFunctional X Δ 1 W_stale P_new =
        W_stale 0 * 400 + W_stale 1 * 128 + shannonEntropyTerm 1 W_stale := by
    rw [entropicRegularizedFunctional_def, expectedNonSmoothness_def, Fin.sum_univ_two,
      hS0_Pnew, hS1_Pnew]
  refine ⟨hW0_simp, hP0_perm, hopt_swap, ?_⟩
  rw [hF0, hF_stale]
  linarith

/-- Concrete non-degenerate joint-hypothesis witness simultaneously inhabiting `IsJointMinimizer`
and `IsESPAAlternatingStep` on a non-constant $4 \times 2$ data matrix with periodic differencing
and $\epsilon = 1$. -/
theorem jointMinimizer_and_alternatingStep_nonvacuity :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ) (W_opt W₀ W₁ : Fin 2 → ℝ)
      (P_opt P₀ P₁ : Matrix (Fin 4) (Fin 4) ℝ),
      X 0 0 ≠ X 1 0 ∧ X 0 0 ≠ X 0 1 ∧
      IsJointMinimizer X (periodicDiffMatrix 4) 1 W_opt P_opt ∧
      isProbSimplex W₀ ∧ isPermutationMatrix P₀ ∧
      IsESPAAlternatingStep X (periodicDiffMatrix 4) 1 W₀ P₀ W₁ P₁ := by
  let X : Matrix (Fin 4) (Fin 2) ℝ := !![0, 1; 2, 0; 3, 4; 5, 6]
  let P₀ : Matrix (Fin 4) (Fin 4) ℝ := 1
  let W₀ : Fin 2 → ℝ := closedFormWeights X (periodicDiffMatrix 4) P₀ 1
  obtain ⟨W_opt, P_opt, hjoint⟩ :=
    exists_jointMinimizer X (periodicDiffMatrix 4) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨i_opt, j_opt, hopt⟩ :=
    theorem_1_5_exists_optimal_pairwise_swap X (periodicDiffMatrix 4) W₀ P₀
  let P₁ : Matrix (Fin 4) (Fin 4) ℝ := pairwisePermMatrix i_opt j_opt * P₀
  let W₁ : Fin 2 → ℝ := closedFormWeights X (periodicDiffMatrix 4) P₁ 1
  have hP0_perm : isPermutationMatrix P₀ := by
    rw [show P₀ = (1 : Equiv.Perm (Fin 4)).permMatrix ℝ by simp [P₀]]
    exact permMatrix_isPermutationMatrix 1
  refine ⟨X, W_opt, W₀, W₁, P_opt, P₀, P₁, ?_, ?_, hjoint,
    closedFormWeights_mem_probSimplex X (periodicDiffMatrix 4) P₀ 1, hP0_perm,
    ⟨i_opt, j_opt, hopt, rfl, rfl⟩⟩
  · simp [X]
  · simp [X]

end Papers.arxiv_2306_10287
