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

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2306_10287.Defs

/-!
# Linear Monotonicity Reduction, $L^2$ Graph Matching, and 1D Sorting Equivalence

This module formalizes Section 3 of Horenko and Pospisil (`arXiv:2306.10287v1`) under standard
Lean axioms:
- the linear-in-$P$, entropy-regularized monotonicity functional $M^\epsilon_W[S^\epsilon](W, P)$
  of equation `(7)`;
- the $1 \times 1$ trace identity $-\mathrm{trace}(A^\dagger P B) = -(A \cdot P B)$, invariance of
  the Euclidean squared norm $\|P v\|_2^2 = \|v\|_2^2$ under crisp permutation matrices
  $P \in \mathbb{P}^{(T \times T)}$, the quadratic expansion
  $\|A - P B\|_2^2 = \|A\|_2^2 + \|B\|_2^2 - 2 A^\dagger P B$, and the resulting equivalence
  between minimizing $\|A - P B\|_2^2$ and minimizing $-A^\dagger P B$ over
  $\mathbb{P}^{(T \times T)}$ (equation `(8)`);
- concrete $2 \times 2$ doubly-stochastic counterexamples showing that both the quadratic
  expansion identity and the $\arg\min$ equivalence of equation `(8)` fail for soft permutations
  $P \in \mathrm{DS}_2 \setminus \mathbb{P}^{(2 \times 2)}$;
- both ascending (`Monotone` / `StrictMono`) and descending (`Antitone` / `StrictAnti`) 1D
  sorting equivalences via Mathlib's rearrangement inequality (`Monovary`) and `Tuple.sort` /
  `Tuple.sortDesc`, showing that minimizing $-\bar{T}^\dagger P B$ (and hence
  $M^\epsilon_W[S^\epsilon](W, P)$ at fixed $W$) over $\mathbb{P}^{(T \times T)}$ is equivalent
  to 1D monotonic sorting of $B$;
- the modified Algorithm 1 for $M^\epsilon_W[S^\epsilon](W, P)$ alternating the optimal sorting
  $P$-step with the unique closed-form Gibbs / softmax weight update, together with step existence,
  monotonic descent, eventual stabilization, and convergence;
- concrete non-vacuity checks on a non-degenerate $4 \times 2$ dataset with periodic
  differencing $\Delta$ and regularization $\epsilon = 1$.

## Main declarations

- `Papers.arxiv_2306_10287.monotonicityFunctional`: linear monotonicity functional
  $M^\epsilon_W[S^\epsilon](W, P)$.
- `Papers.arxiv_2306_10287.trace_colVec_eq_dotProduct`: $1 \times 1$ trace identity
  $-\mathrm{trace}(A^\dagger P B) = -(A \cdot P B)$.
- `Papers.arxiv_2306_10287.permMatrix_vecNormSq_invariant`: Euclidean norm invariance under
  crisp permutation matrices.
- `Papers.arxiv_2306_10287.l2_matching_expansion_crisp`: quadratic expansion of $\|A - P B\|_2^2$
  for crisp permutation matrices.
- `Papers.arxiv_2306_10287.theorem_sec3_crisp_l2_matching_equiv`: equivalence of $L^2$ graph
  matching and linear inner-product minimization over $\mathbb{P}^{(T \times T)}$.
- `Papers.arxiv_2306_10287.soft_doublyStochastic_l2_matching_fails`: $2 \times 2$
  doubly-stochastic counterexample showing failure of the quadratic expansion for soft
  permutations.
- `Papers.arxiv_2306_10287.soft_doublyStochastic_l2_matching_argmin_fails`: $2 \times 2$
  doubly-stochastic counterexample showing failure of $\arg\min$ equivalence for soft permutations.
- `Papers.arxiv_2306_10287.theorem_sec3_rearrangement_optimal` and
  `Papers.arxiv_2306_10287.theorem_sec3_rearrangement_optimal_antitone`: global optimality of
  ascending and descending sorting permutations via `Monovary.sum_mul_comp_perm_le_sum_mul`.
- `Papers.arxiv_2306_10287.theorem_sec3_sorting_equiv_strictMono` and
  `Papers.arxiv_2306_10287.theorem_sec3_sorting_equiv_strictAnti`: full biconditional
  characterization of optimal permutations as ascending or descending sorts for strictly monotonic
  $\bar{T}$.
- `Papers.arxiv_2306_10287.theorem_sec3_exists_sorting_minimizer_monotone` and
  `Papers.arxiv_2306_10287.theorem_sec3_exists_sorting_minimizer_antitone`: constructive
  existence of optimal sorting permutations via `Tuple.sort` and `Tuple.sortDesc`.
- `Papers.arxiv_2306_10287.theorem_sec3_monotonicityFunctional_rearrangement_optimal`,
  `Papers.arxiv_2306_10287.theorem_sec3_monotonicityFunctional_rearrangement_optimal_antitone`,
  `Papers.arxiv_2306_10287.theorem_sec3_monotonicityFunctional_sorting_equiv_strictMono`, and
  `Papers.arxiv_2306_10287.theorem_sec3_monotonicityFunctional_sorting_equiv_strictAnti`:
  sorting optimality and equivalence for $M^\epsilon_W[S^\epsilon](W, \cdot)$ at fixed $W$.
- `Papers.arxiv_2306_10287.monotonicityClosedFormWeights`,
  `Papers.arxiv_2306_10287.monotonicityClosedFormWeights_optimal`, and
  `Papers.arxiv_2306_10287.monotonicityClosedFormWeights_unique`: unique closed-form Gibbs
  feature weights for $M^\epsilon_W[S^\epsilon](\cdot, P)$.
- `Papers.arxiv_2306_10287.IsMonotonicSortingStep`,
  `Papers.arxiv_2306_10287.exists_monotonicSorting_step`, and
  `Papers.arxiv_2306_10287.theorem_sec3_modified_alg1_monotone_and_stabilizes`: modified
  Algorithm 1 step, existence via `Tuple.sort` / `Tuple.sortDesc`, monotonic descent, eventual
  constancy, and convergence.
- `Papers.arxiv_2306_10287.intended_domain_nonvacuity`: concrete $4 \times 2$ non-vacuity
  instantiation with periodic differencing and $\epsilon = 1$.

## Source correspondence

- `SER.tex` lines 420–424 (`\label{eq:functionalM1}`, equation `(7)`).
- `SER.tex` lines 425–432 (equation `(8)` and soft-permutation remark).
- `SER.tex` lines 435–437 (ascending and descending 1D sorting equivalence and modified
  Algorithm 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_10287

open Finset Matrix

/-! ### Linear monotonicity functional -/

/-- The linear-in-$P$, entropy-regularized monotonicity objective functional
$M^\epsilon_W[S^\epsilon](W, P) = -\bar{T}^\dagger P \sum_{d=1}^D W_d X_{:,d}
+ \epsilon \sum_{d=1}^D W_d \log W_d$. -/
noncomputable def monotonicityFunctional {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (tBar : Fin T → ℝ) (ε : ℝ) (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  -(tBar ⬝ᵥ (P *ᵥ fun t ↦ ∑ d : Fin D, W d * X t d)) + shannonEntropyTerm ε W

/-- Definitional expansion of `monotonicityFunctional`. -/
lemma monotonicityFunctional_def {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (tBar : Fin T → ℝ) (ε : ℝ) (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) :
    monotonicityFunctional X tBar ε W P =
      -(tBar ⬝ᵥ (P *ᵥ fun t ↦ ∑ d : Fin D, W d * X t d)) + shannonEntropyTerm ε W := by
  rfl

/-! ### Trace identity, norm invariance, and $L^2$ graph-matching equivalence -/

/-- The $1 \times 1$ matrix trace $-\mathrm{trace}(A^\dagger P B)$ equals the negative dot
product $-(A \cdot P B)$ when $A, B \in \mathbb{R}^T$ are embedded as $T \times 1$ column
vectors via `Matrix.replicateCol (Fin 1)`. -/
theorem trace_colVec_eq_dotProduct {T : ℕ} (A B : Fin T → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) :
    -Matrix.trace ((Matrix.replicateCol (Fin 1) A)ᵀ * P * Matrix.replicateCol (Fin 1) B) =
      -(A ⬝ᵥ (P *ᵥ B)) := by
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.replicateCol_apply, dotProduct]

/-- Crisp permutation matrices preserve the squared Euclidean norm: $\|P v\|_2^2 = \|v\|_2^2$. -/
theorem permMatrix_vecNormSq_invariant {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : isPermutationMatrix P) (v : Fin T → ℝ) :
    vecNormSq (P *ᵥ v) = vecNormSq v := by
  rcases (isPermutationMatrix_iff_exists_permMatrix P).mp hP with ⟨σ, rfl⟩
  rw [vecNormSq_def, vecNormSq_def, Matrix.permMatrix_mulVec]
  exact Equiv.sum_comp σ fun t ↦ v t ^ 2

private lemma vecNormSq_sub {T : ℕ} (u w : Fin T → ℝ) :
    vecNormSq (u - w) = vecNormSq u + vecNormSq w - 2 * (u ⬝ᵥ w) := by
  rw [vecNormSq_def, vecNormSq_def, vecNormSq_def]
  simp only [Pi.sub_apply, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Quadratic expansion $\|A - P B\|_2^2 = \|A\|_2^2 + \|B\|_2^2 - 2 A^\dagger P B$ for crisp
permutation matrices $P \in \mathbb{P}^{(T \times T)}$. -/
theorem l2_matching_expansion_crisp {T : ℕ} (A B : Fin T → ℝ) {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : isPermutationMatrix P) :
    vecNormSq (A - P *ᵥ B) = vecNormSq A + vecNormSq B - 2 * (A ⬝ᵥ (P *ᵥ B)) := by
  rw [vecNormSq_sub, permMatrix_vecNormSq_invariant hP B]

/-- Equivalence of $L^2$ graph matching and linear inner-product minimization over crisp
permutation matrices $\mathbb{P}^{(T \times T)}$. -/
theorem theorem_sec3_crisp_l2_matching_equiv {T : ℕ} (A B : Fin T → ℝ)
    {P_opt : Matrix (Fin T) (Fin T) ℝ} (hP_opt : isPermutationMatrix P_opt) :
    (∀ P, isPermutationMatrix P →
      vecNormSq (A - P_opt *ᵥ B) ≤ vecNormSq (A - P *ᵥ B)) ↔
    (∀ P, isPermutationMatrix P →
      -(A ⬝ᵥ (P_opt *ᵥ B)) ≤ -(A ⬝ᵥ (P *ᵥ B))) := by
  refine forall₂_congr fun P hP ↦ ?_
  rw [l2_matching_expansion_crisp A B hP_opt, l2_matching_expansion_crisp A B hP]
  constructor <;> intro h <;> linarith

/-- Trace form of equation `(8)` (`SER.tex:428`): minimizing $\|A - P B\|_2^2$ over crisp
permutation matrices $P \in \mathbb{P}^{(T \times T)}$ is equivalent to minimizing
$-\mathrm{trace}(A^\dagger P B)$ over $\mathbb{P}^{(T \times T)}$. -/
theorem theorem_sec3_crisp_l2_matching_trace_equiv {T : ℕ} (A B : Fin T → ℝ)
    {P_opt : Matrix (Fin T) (Fin T) ℝ} (hP_opt : isPermutationMatrix P_opt) :
    (∀ P, isPermutationMatrix P →
      vecNormSq (A - P_opt *ᵥ B) ≤ vecNormSq (A - P *ᵥ B)) ↔
    (∀ P, isPermutationMatrix P →
      -Matrix.trace ((Matrix.replicateCol (Fin 1) A)ᵀ * P_opt *
        Matrix.replicateCol (Fin 1) B) ≤
      -Matrix.trace ((Matrix.replicateCol (Fin 1) A)ᵀ * P *
        Matrix.replicateCol (Fin 1) B)) := by
  simp_rw [trace_colVec_eq_dotProduct]
  exact theorem_sec3_crisp_l2_matching_equiv A B hP_opt

/-- Equivalence of equation `(7)` at $\epsilon = 0$ with $L^2$ graph matching (`SER.tex:425-428`):
for fixed feature weights $W$, minimizing $M^0_W[S^0](W, P)$ over crisp permutation matrices
$P \in \mathbb{P}^{(T \times T)}$ is equivalent to minimizing
$\|\bar{T} - P (\sum_{d=1}^D W_d X_{:,d})\|_2^2$ over $\mathbb{P}^{(T \times T)}$. -/
theorem theorem_sec3_monotonicityFunctional_zero_eps_l2_equiv {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) (tBar : Fin T → ℝ) (W : Fin D → ℝ)
    {P_opt : Matrix (Fin T) (Fin T) ℝ} (hP_opt : isPermutationMatrix P_opt) :
    (∀ P, isPermutationMatrix P →
      monotonicityFunctional X tBar 0 W P_opt ≤ monotonicityFunctional X tBar 0 W P) ↔
    (∀ P, isPermutationMatrix P →
      vecNormSq (tBar - P_opt *ᵥ fun t ↦ ∑ d : Fin D, W d * X t d) ≤
        vecNormSq (tBar - P *ᵥ fun t ↦ ∑ d : Fin D, W d * X t d)) := by
  simp only [monotonicityFunctional_def, shannonEntropyTerm_def, zero_mul, add_zero]
  exact (theorem_sec3_crisp_l2_matching_equiv tBar
    (fun t ↦ ∑ d : Fin D, W d * X t d) hP_opt).symm

/-- Counterexample showing that the quadratic expansion identity fails for soft
(doubly-stochastic) permutation matrices: the $2 \times 2$ barycenter matrix $P_{ij} = 1/2$ lies
in `doublyStochastic ℝ (Fin 2)` but fails to satisfy
$\|A - P B\|_2^2 = \|A\|_2^2 + \|B\|_2^2 - 2 A^\dagger P B$. -/
theorem soft_doublyStochastic_l2_matching_fails :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    P ∈ doublyStochastic ℝ (Fin 2) ∧
      ∃ A B : Fin 2 → ℝ,
        vecNormSq (A - P *ᵥ B) ≠ vecNormSq A + vecNormSq B - 2 * (A ⬝ᵥ (P *ᵥ B)) := by
  intro P
  refine ⟨?_, fun _ ↦ (0 : ℝ), fun i ↦ if i = 0 then (1 : ℝ) else 0, ?_⟩
  · refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ by norm_num [P], ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [P, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> norm_num [P, Fin.sum_univ_two]
  · simp [P, vecNormSq_def, Matrix.mulVec, dotProduct]
    norm_num

/-- Counterexample showing that the $\arg\min$ equivalence between $L^2$ matching and linear
inner-product minimization fails over soft (doubly-stochastic) matrices: for $A = (1, 0)$ and
$B = (10, 0)$, the identity matrix $P_{\mathrm{lin}} = I \in \mathrm{DS}_2$ globally minimizes
$P \mapsto -(A \cdot P B)$ over `doublyStochastic ℝ (Fin 2)`, yet the doubly-stochastic
barycenter matrix $P_{\mathrm{avg}}$ strictly beats $P_{\mathrm{lin}}$ for the $L^2$ objective
($\|A - P_{\mathrm{avg}} B\|_2^2 = 41 < 81 = \|A - P_{\mathrm{lin}} B\|_2^2$). -/
theorem soft_doublyStochastic_l2_matching_argmin_fails :
    let A : Fin 2 → ℝ := ![1, 0]
    let B : Fin 2 → ℝ := ![10, 0]
    let P_lin : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P_avg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    P_lin ∈ doublyStochastic ℝ (Fin 2) ∧
      (∀ P ∈ doublyStochastic ℝ (Fin 2),
        -(A ⬝ᵥ (P_lin *ᵥ B)) ≤ -(A ⬝ᵥ (P *ᵥ B))) ∧
      P_avg ∈ doublyStochastic ℝ (Fin 2) ∧
      vecNormSq (A - P_avg *ᵥ B) < vecNormSq (A - P_lin *ᵥ B) := by
  intro A B P_lin P_avg
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P_lin]
  · intro P hP
    rcases mem_doublyStochastic_iff_sum.mp hP with ⟨hnonneg, hrow, _⟩
    have hrow0 : P 0 0 + P 0 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 0
    have hle1 : P 0 0 ≤ 1 := by linarith [hnonneg 0 1]
    have hdot_lin : A ⬝ᵥ (P_lin *ᵥ B) = 10 := by
      simp [A, B, P_lin, dotProduct, Fin.sum_univ_two]
    have hdot_P : A ⬝ᵥ (P *ᵥ B) = 10 * P 0 0 := by
      simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    linarith
  · refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ by norm_num [P_avg], ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [P_avg, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> norm_num [P_avg, Fin.sum_univ_two]
  · simp only [vecNormSq_def, Fin.sum_univ_two, Pi.sub_apply, Matrix.mulVec, dotProduct,
      P_lin, P_avg, Matrix.one_apply, Matrix.of_apply, A, B, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-! ### Discrete rearrangement inequality and 1D sorting equivalence -/

/-- Discrete rearrangement optimality (ascending case): if $\bar{T}$ is monotone non-decreasing
and $\sigma_{\mathrm{opt}}$ sorts $B$ into non-decreasing order (`Monotone (B ∘ σ_opt)`), then
$P_{\mathrm{opt}} = \sigma_{\mathrm{opt}}.\mathrm{permMatrix}\;\mathbb{R}$ minimizes
$-\bar{T}^\dagger P B$ over all crisp permutation matrices $P \in \mathbb{P}^{(T \times T)}$. -/
theorem theorem_sec3_rearrangement_optimal {T : ℕ} {tBar B : Fin T → ℝ}
    (htBar : Monotone tBar) {σ_opt : Equiv.Perm (Fin T)} (hσ : Monotone (B ∘ σ_opt))
    {P : Matrix (Fin T) (Fin T) ℝ} (hP : isPermutationMatrix P) :
    -(tBar ⬝ᵥ (σ_opt.permMatrix ℝ *ᵥ B)) ≤ -(tBar ⬝ᵥ (P *ᵥ B)) := by
  rcases (isPermutationMatrix_iff_exists_permMatrix P).mp hP with ⟨σ, rfl⟩
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  simp only [dotProduct, neg_le_neg_iff]
  have hle := (htBar.monovary hσ).sum_mul_comp_perm_le_sum_mul (σ := σ_opt.symm * σ)
  simpa [Function.comp_apply] using hle

/-- Discrete rearrangement optimality (descending case): if $\bar{T}$ is antitone non-increasing
and $\sigma_{\mathrm{opt}}$ sorts $B$ into non-increasing order (`Antitone (B ∘ σ_opt)`), then
$P_{\mathrm{opt}} = \sigma_{\mathrm{opt}}.\mathrm{permMatrix}\;\mathbb{R}$ minimizes
$-\bar{T}^\dagger P B$ over all crisp permutation matrices $P \in \mathbb{P}^{(T \times T)}$. -/
theorem theorem_sec3_rearrangement_optimal_antitone {T : ℕ} {tBar B : Fin T → ℝ}
    (htBar : Antitone tBar) {σ_opt : Equiv.Perm (Fin T)} (hσ : Antitone (B ∘ σ_opt))
    {P : Matrix (Fin T) (Fin T) ℝ} (hP : isPermutationMatrix P) :
    -(tBar ⬝ᵥ (σ_opt.permMatrix ℝ *ᵥ B)) ≤ -(tBar ⬝ᵥ (P *ᵥ B)) := by
  rcases (isPermutationMatrix_iff_exists_permMatrix P).mp hP with ⟨σ, rfl⟩
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  simp only [dotProduct, neg_le_neg_iff]
  have hle := (htBar.monovary hσ).sum_mul_comp_perm_le_sum_mul (σ := σ_opt.symm * σ)
  simpa [Function.comp_apply] using hle

/-- Full 1D ascending sorting equivalence: when $\bar{T}$ is strictly increasing, a permutation
$\sigma$ minimizes $-\bar{T}^\dagger P B$ over all crisp permutation matrices
$P \in \mathbb{P}^{(T \times T)}$ if and only if $B \circ \sigma$ is non-decreasing. -/
theorem theorem_sec3_sorting_equiv_strictMono {T : ℕ} {tBar B : Fin T → ℝ}
    (htBar : StrictMono tBar) (σ : Equiv.Perm (Fin T)) :
    (∀ P, isPermutationMatrix P →
      -(tBar ⬝ᵥ (σ.permMatrix ℝ *ᵥ B)) ≤ -(tBar ⬝ᵥ (P *ᵥ B))) ↔
      Monotone (B ∘ σ) := by
  refine ⟨fun hmin ↦ ?_, fun hσ _ hP ↦ theorem_sec3_rearrangement_optimal htBar.monotone hσ hP⟩
  let σ_opt : Equiv.Perm (Fin T) := Tuple.sort B
  have hσ_opt : Monotone (B ∘ σ_opt) := Tuple.monotone_sort B
  have hle₁ := hmin (σ_opt.permMatrix ℝ) (permMatrix_isPermutationMatrix σ_opt)
  have hle₂ := theorem_sec3_rearrangement_optimal htBar.monotone hσ_opt
    (permMatrix_isPermutationMatrix σ)
  have heq : ∑ i : Fin T, tBar i * (B ∘ σ_opt) ((σ_opt.symm * σ) i) =
      ∑ i : Fin T, tBar i * (B ∘ σ_opt) i := by
    have hdot : tBar ⬝ᵥ (σ.permMatrix ℝ *ᵥ B) = tBar ⬝ᵥ (σ_opt.permMatrix ℝ *ᵥ B) := by
      linarith
    rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec] at hdot
    simpa [dotProduct, Function.comp_apply] using hdot
  have hmv := ((htBar.monotone.monovary hσ_opt).sum_mul_comp_perm_eq_sum_mul_iff).mp heq
  have hcomp : (B ∘ σ_opt) ∘ ⇑(σ_opt.symm * σ) = B ∘ σ := by
    ext t
    simp
  rw [hcomp] at hmv
  exact htBar.trans_monovary hmv.symm

/-- Full 1D descending sorting equivalence: when $\bar{T}$ is strictly decreasing, a permutation
$\sigma$ minimizes $-\bar{T}^\dagger P B$ over all crisp permutation matrices
$P \in \mathbb{P}^{(T \times T)}$ if and only if $B \circ \sigma$ is non-increasing. -/
theorem theorem_sec3_sorting_equiv_strictAnti {T : ℕ} {tBar B : Fin T → ℝ}
    (htBar : StrictAnti tBar) (σ : Equiv.Perm (Fin T)) :
    (∀ P, isPermutationMatrix P →
      -(tBar ⬝ᵥ (σ.permMatrix ℝ *ᵥ B)) ≤ -(tBar ⬝ᵥ (P *ᵥ B))) ↔
      Antitone (B ∘ σ) := by
  refine ⟨fun hmin ↦ ?_,
    fun hσ _ hP ↦ theorem_sec3_rearrangement_optimal_antitone htBar.antitone hσ hP⟩
  let σ_opt : Equiv.Perm (Fin T) := Tuple.sortDesc B
  have hσ_opt : Antitone (B ∘ σ_opt) := Tuple.antitone_sortDesc B
  have hle₁ := hmin (σ_opt.permMatrix ℝ) (permMatrix_isPermutationMatrix σ_opt)
  have hle₂ := theorem_sec3_rearrangement_optimal_antitone htBar.antitone hσ_opt
    (permMatrix_isPermutationMatrix σ)
  have heq : ∑ i : Fin T, tBar i * (B ∘ σ_opt) ((σ_opt.symm * σ) i) =
      ∑ i : Fin T, tBar i * (B ∘ σ_opt) i := by
    have hdot : tBar ⬝ᵥ (σ.permMatrix ℝ *ᵥ B) = tBar ⬝ᵥ (σ_opt.permMatrix ℝ *ᵥ B) := by
      linarith
    rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec] at hdot
    simpa [dotProduct, Function.comp_apply] using hdot
  have hmv := ((htBar.antitone.monovary hσ_opt).sum_mul_comp_perm_eq_sum_mul_iff).mp heq
  have hcomp : (B ∘ σ_opt) ∘ ⇑(σ_opt.symm * σ) = B ∘ σ := by
    ext t
    simp
  rw [hcomp] at hmv
  exact htBar.trans_monovary hmv.symm

/-- Constructive existence of an optimal ascending sorting permutation via `Tuple.sort` for
monotone non-decreasing $\bar{T}$. -/
theorem theorem_sec3_exists_sorting_minimizer_monotone {T : ℕ} {tBar : Fin T → ℝ}
    (htBar : Monotone tBar) (B : Fin T → ℝ) :
    ∃ σ_opt : Equiv.Perm (Fin T),
      Monotone (B ∘ σ_opt) ∧
        ∀ P, isPermutationMatrix P →
          -(tBar ⬝ᵥ (σ_opt.permMatrix ℝ *ᵥ B)) ≤ -(tBar ⬝ᵥ (P *ᵥ B)) :=
  ⟨Tuple.sort B, Tuple.monotone_sort B,
    fun _ hP ↦ theorem_sec3_rearrangement_optimal htBar (Tuple.monotone_sort B) hP⟩

/-- Constructive existence of an optimal descending sorting permutation via `Tuple.sortDesc` for
antitone non-increasing $\bar{T}$. -/
theorem theorem_sec3_exists_sorting_minimizer_antitone {T : ℕ} {tBar : Fin T → ℝ}
    (htBar : Antitone tBar) (B : Fin T → ℝ) :
    ∃ σ_opt : Equiv.Perm (Fin T),
      Antitone (B ∘ σ_opt) ∧
        ∀ P, isPermutationMatrix P →
          -(tBar ⬝ᵥ (σ_opt.permMatrix ℝ *ᵥ B)) ≤ -(tBar ⬝ᵥ (P *ᵥ B)) :=
  ⟨Tuple.sortDesc B, Tuple.antitone_sortDesc B,
    fun _ hP ↦ theorem_sec3_rearrangement_optimal_antitone htBar (Tuple.antitone_sortDesc B) hP⟩

/-- Global optimality of ascending sorting permutations for the linear monotonicity objective
$M^\epsilon_W[S^\epsilon](W, P)$ at fixed feature weights $W$. -/
theorem theorem_sec3_monotonicityFunctional_rearrangement_optimal {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) {tBar : Fin T → ℝ} (htBar : Monotone tBar)
    (ε : ℝ) (W : Fin D → ℝ) {σ_opt : Equiv.Perm (Fin T)}
    (hσ : Monotone ((fun t ↦ ∑ d : Fin D, W d * X t d) ∘ σ_opt))
    {P : Matrix (Fin T) (Fin T) ℝ} (hP : isPermutationMatrix P) :
    monotonicityFunctional X tBar ε W (σ_opt.permMatrix ℝ) ≤
      monotonicityFunctional X tBar ε W P := by
  rw [monotonicityFunctional_def, monotonicityFunctional_def]
  have hle := theorem_sec3_rearrangement_optimal htBar hσ hP
  linarith

/-- Global optimality of descending sorting permutations for the linear monotonicity objective
$M^\epsilon_W[S^\epsilon](W, P)$ at fixed feature weights $W$. -/
theorem theorem_sec3_monotonicityFunctional_rearrangement_optimal_antitone {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) {tBar : Fin T → ℝ} (htBar : Antitone tBar)
    (ε : ℝ) (W : Fin D → ℝ) {σ_opt : Equiv.Perm (Fin T)}
    (hσ : Antitone ((fun t ↦ ∑ d : Fin D, W d * X t d) ∘ σ_opt))
    {P : Matrix (Fin T) (Fin T) ℝ} (hP : isPermutationMatrix P) :
    monotonicityFunctional X tBar ε W (σ_opt.permMatrix ℝ) ≤
      monotonicityFunctional X tBar ε W P := by
  rw [monotonicityFunctional_def, monotonicityFunctional_def]
  have hle := theorem_sec3_rearrangement_optimal_antitone htBar hσ hP
  linarith

/-- Full 1D ascending sorting equivalence for $M^\epsilon_W[S^\epsilon](W, \cdot)$ at fixed
feature weights $W$ when $\bar{T}$ is strictly increasing. -/
theorem theorem_sec3_monotonicityFunctional_sorting_equiv_strictMono {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) {tBar : Fin T → ℝ} (htBar : StrictMono tBar)
    (ε : ℝ) (W : Fin D → ℝ) (σ : Equiv.Perm (Fin T)) :
    (∀ P, isPermutationMatrix P →
      monotonicityFunctional X tBar ε W (σ.permMatrix ℝ) ≤
        monotonicityFunctional X tBar ε W P) ↔
      Monotone ((fun t ↦ ∑ d : Fin D, W d * X t d) ∘ σ) := by
  simp only [monotonicityFunctional_def, add_le_add_iff_right]
  exact theorem_sec3_sorting_equiv_strictMono htBar σ

/-- Full 1D descending sorting equivalence for $M^\epsilon_W[S^\epsilon](W, \cdot)$ at fixed
feature weights $W$ when $\bar{T}$ is strictly decreasing. -/
theorem theorem_sec3_monotonicityFunctional_sorting_equiv_strictAnti {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) {tBar : Fin T → ℝ} (htBar : StrictAnti tBar)
    (ε : ℝ) (W : Fin D → ℝ) (σ : Equiv.Perm (Fin T)) :
    (∀ P, isPermutationMatrix P →
      monotonicityFunctional X tBar ε W (σ.permMatrix ℝ) ≤
        monotonicityFunctional X tBar ε W P) ↔
      Antitone ((fun t ↦ ∑ d : Fin D, W d * X t d) ∘ σ) := by
  simp only [monotonicityFunctional_def, add_le_add_iff_right]
  exact theorem_sec3_sorting_equiv_strictAnti htBar σ

/-! ### Modified Algorithm 1 for the linear monotonicity functional -/

/-- Closed-form Gibbs / softmax feature probability distribution minimizing
$M^\epsilon_W[S^\epsilon](\cdot, P)$ over $\mathbb{P}^{(D)}$ at fixed permutation matrix $P$ and
regularization parameter $\epsilon > 0$. -/
noncomputable def monotonicityClosedFormWeights {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (tBar : Fin T → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) : Fin D → ℝ :=
  (Finset.univ : Finset (Fin D)).softmax fun d ↦ -(ε⁻¹ * (-(tBar ⬝ᵥ (P *ᵥ fun t ↦ X t d))))

/-- Definitional expansion of `monotonicityClosedFormWeights`. -/
lemma monotonicityClosedFormWeights_def {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (tBar : Fin T → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) :
    monotonicityClosedFormWeights X tBar P ε =
      (Finset.univ : Finset (Fin D)).softmax
        fun d ↦ -(ε⁻¹ * (-(tBar ⬝ᵥ (P *ᵥ fun t ↦ X t d)))) := by
  rfl

/-- Pointwise evaluation formula for `monotonicityClosedFormWeights`. -/
@[simp]
lemma monotonicityClosedFormWeights_apply {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (tBar : Fin T → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) (d : Fin D) :
    monotonicityClosedFormWeights X tBar P ε d =
      Real.exp (ε⁻¹ * (tBar ⬝ᵥ (P *ᵥ fun t ↦ X t d))) /
        ∑ d' : Fin D, Real.exp (ε⁻¹ * (tBar ⬝ᵥ (P *ᵥ fun t ↦ X t d'))) := by
  rw [monotonicityClosedFormWeights_def, Finset.softmax_apply]
  simp only [mul_neg, neg_neg]

/-- Gibbs free-energy decomposition of `monotonicityFunctional`: linearity of matrix-vector
multiplication and the inner product expresses $M^\epsilon_W[S^\epsilon](W, P)$ as an expected
energy over feature weights plus the Shannon entropy term. -/
lemma monotonicityFunctional_eq_gibbs {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (tBar : Fin T → ℝ) (ε : ℝ) (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) :
    monotonicityFunctional X tBar ε W P =
      ∑ d : Fin D, W d * (-(tBar ⬝ᵥ (P *ᵥ fun t ↦ X t d))) +
        (ε⁻¹)⁻¹ * ∑ d : Fin D, W d * Real.log (W d) := by
  rw [monotonicityFunctional_def, shannonEntropyTerm_def, inv_inv]
  congr 1
  have hlin : tBar ⬝ᵥ (P *ᵥ fun t ↦ ∑ d : Fin D, W d * X t d) =
      ∑ d : Fin D, W d * (tBar ⬝ᵥ (P *ᵥ fun t ↦ X t d)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc
      ∑ i : Fin T, ∑ j : Fin T, ∑ d : Fin D, tBar i * (P i j * (W d * X j d))
          = ∑ i : Fin T, ∑ d : Fin D, ∑ j : Fin T, tBar i * (P i j * (W d * X j d)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ d : Fin D, ∑ i : Fin T, ∑ j : Fin T, tBar i * (P i j * (W d * X j d)) :=
            Finset.sum_comm
      _ = ∑ d : Fin D, ∑ i : Fin T, ∑ j : Fin T, W d * (tBar i * (P i j * X j d)) := by
            refine Finset.sum_congr rfl fun d _ ↦
              Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- For `D ≥ 1`, `monotonicityClosedFormWeights X tBar P ε` belongs to $\mathbb{P}^{(D)}$. -/
theorem monotonicityClosedFormWeights_mem_probSimplex {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (tBar : Fin T → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) :
    isProbSimplex (monotonicityClosedFormWeights X tBar P ε) := by
  rw [isProbSimplex_iff_isSimplexWeightOn, monotonicityClosedFormWeights_def]
  exact Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _

/-- Global optimality of `monotonicityClosedFormWeights`: for fixed $X$, $\bar{T}$, $P$, and
$\epsilon > 0$, the closed-form Gibbs weights minimize $M^\epsilon_W[S^\epsilon](\cdot, P)$ over
all $W \in \mathbb{P}^{(D)}$. -/
theorem monotonicityClosedFormWeights_optimal {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (tBar : Fin T → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) {ε : ℝ} (hε : 0 < ε)
    {W : Fin D → ℝ} (hW : isProbSimplex W) :
    monotonicityFunctional X tBar ε (monotonicityClosedFormWeights X tBar P ε) P ≤
      monotonicityFunctional X tBar ε W P := by
  let H : Fin D → ℝ := fun d ↦ -(tBar ⬝ᵥ (P *ᵥ fun t ↦ X t d))
  have hβ : 0 < ε⁻¹ := inv_pos.mpr hε
  have hw_simp : (Finset.univ : Finset (Fin D)).IsSimplexWeightOn W :=
    (isProbSimplex_iff_isSimplexWeightOn W).mp hW
  have hopt_simp :
      (Finset.univ : Finset (Fin D)).IsSimplexWeightOn
        (monotonicityClosedFormWeights X tBar P ε) :=
    (isProbSimplex_iff_isSimplexWeightOn _).mp
      (monotonicityClosedFormWeights_mem_probSimplex X tBar P ε)
  have hval_opt :
      monotonicityFunctional X tBar ε (monotonicityClosedFormWeights X tBar P ε) P =
        (Finset.univ : Finset (Fin D)).softmin ε⁻¹ H := by
    rw [monotonicityFunctional_eq_gibbs]
    exact (Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hopt_simp hβ H).mpr
      fun _ _ ↦ rfl
  rw [hval_opt, monotonicityFunctional_eq_gibbs]
  exact Finset.softmin_le_sum_mul_add_inv_mul_sum_mul_log hw_simp hβ H

/-- Uniqueness of `monotonicityClosedFormWeights`: for $\epsilon > 0$, a probability distribution
$W \in \mathbb{P}^{(D)}$ attains the minimum of $M^\epsilon_W[S^\epsilon](\cdot, P)$ if and only
if $W = \mathrm{monotonicityClosedFormWeights}\;X\;\bar{T}\;P\;\epsilon$. -/
theorem monotonicityClosedFormWeights_unique {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (tBar : Fin T → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) {ε : ℝ} (hε : 0 < ε)
    {W : Fin D → ℝ} (hW : isProbSimplex W) :
    monotonicityFunctional X tBar ε W P =
        monotonicityFunctional X tBar ε (monotonicityClosedFormWeights X tBar P ε) P ↔
      W = monotonicityClosedFormWeights X tBar P ε := by
  let H : Fin D → ℝ := fun d ↦ -(tBar ⬝ᵥ (P *ᵥ fun t ↦ X t d))
  have hβ : 0 < ε⁻¹ := inv_pos.mpr hε
  have hw_simp : (Finset.univ : Finset (Fin D)).IsSimplexWeightOn W :=
    (isProbSimplex_iff_isSimplexWeightOn W).mp hW
  have hopt_simp :
      (Finset.univ : Finset (Fin D)).IsSimplexWeightOn
        (monotonicityClosedFormWeights X tBar P ε) :=
    (isProbSimplex_iff_isSimplexWeightOn _).mp
      (monotonicityClosedFormWeights_mem_probSimplex X tBar P ε)
  have hval_opt :
      monotonicityFunctional X tBar ε (monotonicityClosedFormWeights X tBar P ε) P =
        (Finset.univ : Finset (Fin D)).softmin ε⁻¹ H := by
    rw [monotonicityFunctional_eq_gibbs]
    exact (Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hopt_simp hβ H).mpr
      fun _ _ ↦ rfl
  rw [hval_opt, monotonicityFunctional_eq_gibbs,
    Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hw_simp hβ H]
  exact ⟨fun h ↦ funext fun d ↦ h d (Finset.mem_univ d), fun h d _ ↦ congrFun h d⟩

/-- One alternating step `(W, P) ↦ (W_new, P_new)` of the modified Algorithm 1 for the linear
monotonicity functional $M^\epsilon_W[S^\epsilon](W, P)$: `P_new` is a crisp permutation matrix
globally minimizing $M^\epsilon_W[S^\epsilon](W, \cdot)$ over $\mathbb{P}^{(T \times T)}$, and
`W_new` is the closed-form Gibbs weight vector for `P_new`. -/
def IsMonotonicSortingStep {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ) (tBar : Fin T → ℝ)
    (ε : ℝ) (W : Fin D → ℝ) (W_new : Fin D → ℝ) (P_new : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  isPermutationMatrix P_new ∧
    (∀ Q, isPermutationMatrix Q →
      monotonicityFunctional X tBar ε W P_new ≤ monotonicityFunctional X tBar ε W Q) ∧
    W_new = monotonicityClosedFormWeights X tBar P_new ε

/-- Unfolding equivalence for `IsMonotonicSortingStep`. -/
@[simp]
lemma isMonotonicSortingStep_iff {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ) (tBar : Fin T → ℝ)
    (ε : ℝ) (W : Fin D → ℝ) (W_new : Fin D → ℝ) (P_new : Matrix (Fin T) (Fin T) ℝ) :
    IsMonotonicSortingStep X tBar ε W W_new P_new ↔
      isPermutationMatrix P_new ∧
        (∀ Q, isPermutationMatrix Q →
          monotonicityFunctional X tBar ε W P_new ≤ monotonicityFunctional X tBar ε W Q) ∧
        W_new = monotonicityClosedFormWeights X tBar P_new ε := by
  rfl

/-- Constructive existence of a modified Algorithm 1 sorting step whenever $\bar{T}$ is monotone
(via `Tuple.sort`) or antitone (via `Tuple.sortDesc`). -/
theorem exists_monotonicSorting_step {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    {tBar : Fin T → ℝ} (htBar : Monotone tBar ∨ Antitone tBar)
    (ε : ℝ) (W : Fin D → ℝ) :
    ∃ (W_new : Fin D → ℝ) (P_new : Matrix (Fin T) (Fin T) ℝ),
      IsMonotonicSortingStep X tBar ε W W_new P_new := by
  let B : Fin T → ℝ := fun t ↦ ∑ d : Fin D, W d * X t d
  rcases htBar with hmono | hanti
  · let P_new : Matrix (Fin T) (Fin T) ℝ := (Tuple.sort B).permMatrix ℝ
    refine ⟨monotonicityClosedFormWeights X tBar P_new ε, P_new,
      permMatrix_isPermutationMatrix _, fun Q hQ ↦ ?_, rfl⟩
    exact theorem_sec3_monotonicityFunctional_rearrangement_optimal X hmono ε W
      (Tuple.monotone_sort B) hQ
  · let P_new : Matrix (Fin T) (Fin T) ℝ := (Tuple.sortDesc B).permMatrix ℝ
    refine ⟨monotonicityClosedFormWeights X tBar P_new ε, P_new,
      permMatrix_isPermutationMatrix _, fun Q hQ ↦ ?_, rfl⟩
    exact theorem_sec3_monotonicityFunctional_rearrangement_optimal_antitone X hanti ε W
      (Tuple.antitone_sortDesc B) hQ

/-- Existence of an infinite modified Algorithm 1 trajectory starting from any initial pair
`(W₀, P₀)` whenever $\bar{T}$ is monotone or antitone. -/
theorem exists_monotonicSorting_trajectory {T D : ℕ}
    (X : Matrix (Fin T) (Fin D) ℝ) {tBar : Fin T → ℝ} (htBar : Monotone tBar ∨ Antitone tBar)
    (ε : ℝ) (W₀ : Fin D → ℝ) (P₀ : Matrix (Fin T) (Fin T) ℝ) :
    ∃ (W_seq : ℕ → Fin D → ℝ) (P_seq : ℕ → Matrix (Fin T) (Fin T) ℝ),
      W_seq 0 = W₀ ∧ P_seq 0 = P₀ ∧
      ∀ k : ℕ,
        IsMonotonicSortingStep X tBar ε (W_seq k) (W_seq (k + 1)) (P_seq (k + 1)) := by
  classical
  let step : (Fin D → ℝ) × Matrix (Fin T) (Fin T) ℝ →
      (Fin D → ℝ) × Matrix (Fin T) (Fin T) ℝ := fun wp ↦
    let h := exists_monotonicSorting_step X htBar ε wp.1
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  let seq : ℕ → (Fin D → ℝ) × Matrix (Fin T) (Fin T) ℝ :=
    Nat.rec (W₀, P₀) fun _ wp ↦ step wp
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, rfl, rfl, fun k ↦ ?_⟩
  let h := exists_monotonicSorting_step X htBar ε (seq k).1
  exact Classical.choose_spec (Classical.choose_spec h)

/-- Existence of a global joint minimizer `(W*, P*)` of $M^\epsilon_W[S^\epsilon](W, P)$ on
$\mathbb{P}^{(D)} \times \mathbb{P}^{(T \times T)}$ for every $D \ge 1$, every $T$, and every
$\epsilon > 0$. -/
theorem exists_monotonicity_jointMinimizer {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (tBar : Fin T → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W_opt P_opt,
      isProbSimplex W_opt ∧ isPermutationMatrix P_opt ∧
        ∀ W P, isProbSimplex W → isPermutationMatrix P →
          monotonicityFunctional X tBar ε W_opt P_opt ≤
            monotonicityFunctional X tBar ε W P := by
  let g : Equiv.Perm (Fin T) → ℝ := fun σ ↦
    monotonicityFunctional X tBar ε
      (monotonicityClosedFormWeights X tBar (σ.permMatrix ℝ) ε) (σ.permMatrix ℝ)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin T))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨σ_opt, _, hmin⟩ := Finset.exists_min_image Finset.univ g huniv
  refine ⟨monotonicityClosedFormWeights X tBar (σ_opt.permMatrix ℝ) ε,
    σ_opt.permMatrix ℝ, monotonicityClosedFormWeights_mem_probSimplex X tBar _ ε,
    permMatrix_isPermutationMatrix σ_opt, fun W P hW hP ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_iff_exists_permMatrix P).mp hP
  exact (hmin σ (Finset.mem_univ σ)).trans
    (monotonicityClosedFormWeights_optimal X tBar (σ.permMatrix ℝ) hε hW)

/-- Monotonic descent, finite-step stabilization, and convergence of the modified Algorithm 1
for $M^\epsilon_W[S^\epsilon](W, P)$: for $D \ge 1$, $\epsilon > 0$, and any feasible start
`(W_seq 0, P_seq 0)`, all iterates remain feasible, the objective sequence
$k \mapsto M^\epsilon_W[S^\epsilon](W^{(k)}, P^{(k)})$ is antitone, becomes constant after
finitely many steps, and converges to its stabilized value. -/
theorem theorem_sec3_modified_alg1_monotone_and_stabilizes {T D : ℕ} [NeZero D]
    (X : Matrix (Fin T) (Fin D) ℝ) (tBar : Fin T → ℝ) {ε : ℝ} (hε : 0 < ε)
    (W_seq : ℕ → Fin D → ℝ) (P_seq : ℕ → Matrix (Fin T) (Fin T) ℝ)
    (hW0 : isProbSimplex (W_seq 0)) (hP0 : isPermutationMatrix (P_seq 0))
    (hsteps : ∀ k : ℕ,
      IsMonotonicSortingStep X tBar ε (W_seq k) (W_seq (k + 1)) (P_seq (k + 1))) :
    (∀ k : ℕ, isProbSimplex (W_seq k) ∧ isPermutationMatrix (P_seq k)) ∧
      Antitone (fun k : ℕ ↦ monotonicityFunctional X tBar ε (W_seq k) (P_seq k)) ∧
      (∃ K : ℕ,
        (∀ k ≥ K,
          monotonicityFunctional X tBar ε (W_seq k) (P_seq k) =
            monotonicityFunctional X tBar ε (W_seq K) (P_seq K)) ∧
        Filter.Tendsto (fun k : ℕ ↦ monotonicityFunctional X tBar ε (W_seq k) (P_seq k))
          Filter.atTop
          (nhds (monotonicityFunctional X tBar ε (W_seq K) (P_seq K)))) := by
  classical
  have hfeas : ∀ k : ℕ, isProbSimplex (W_seq k) ∧ isPermutationMatrix (P_seq k) := by
    intro k
    induction k with
    | zero => exact ⟨hW0, hP0⟩
    | succ k _ =>
      rcases (isMonotonicSortingStep_iff ..).mp (hsteps k) with ⟨hPnew, _, hWnew⟩
      exact ⟨hWnew ▸ monotonicityClosedFormWeights_mem_probSimplex X tBar _ ε, hPnew⟩
  let f : ℕ → ℝ := fun k ↦ monotonicityFunctional X tBar ε (W_seq k) (P_seq k)
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rcases (isMonotonicSortingStep_iff ..).mp (hsteps k) with ⟨_, hPopt, hWnew⟩
    have hstepW : monotonicityFunctional X tBar ε (W_seq (k + 1)) (P_seq (k + 1)) ≤
        monotonicityFunctional X tBar ε (W_seq k) (P_seq (k + 1)) := by
      rw [hWnew]
      exact monotonicityClosedFormWeights_optimal X tBar _ hε (hfeas k).1
    exact hstepW.trans (hPopt (P_seq k) (hfeas k).2)
  let g : Equiv.Perm (Fin T) → ℝ := fun σ ↦
    monotonicityFunctional X tBar ε
      (monotonicityClosedFormWeights X tBar (σ.permMatrix ℝ) ε) (σ.permMatrix ℝ)
  have hmem_image : ∀ k ≥ 1, f k ∈ Finset.univ.image g := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases (isMonotonicSortingStep_iff ..).mp (hsteps m) with ⟨hPm, _, hWm⟩
    rcases (isPermutationMatrix_iff_exists_permMatrix (P_seq (m + 1))).mp hPm with ⟨σ, hσ⟩
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, ?_⟩
    simp only [f, g, hWm, hσ]
  let V : Finset ℝ := (Finset.univ.image g).filter fun y ↦ ∃ k ≥ 1, f k = y
  have hVne : V.Nonempty :=
    ⟨f 1, Finset.mem_filter.mpr ⟨hmem_image 1 le_rfl, 1, le_rfl, rfl⟩⟩
  have hmin_mem : V.min' hVne ∈ V := Finset.min'_mem V hVne
  rcases (Finset.mem_filter.mp hmin_mem).2 with ⟨K, hK1, hKf⟩
  have hconst : ∀ k ≥ K, f k = f K := by
    intro k hk
    have hfk_mem : f k ∈ V :=
      Finset.mem_filter.mpr ⟨hmem_image k (le_trans hK1 hk), k, le_trans hK1 hk, rfl⟩
    have hle₁ : f K ≤ f k := by
      rw [hKf]
      exact Finset.min'_le V (f k) hfk_mem
    have hle₂ : f k ≤ f K := hanti hk
    exact le_antisymm hle₂ hle₁
  exact ⟨hfeas, hanti, K, hconst, tendsto_atTop_of_eventually_const hconst⟩

/-! ### Intended-domain non-vacuity check -/

/-- Concrete intended-domain non-vacuity instantiation on a non-degenerate $4 \times 2$ data
matrix $X$, periodic forward-difference operator $\Delta = \mathrm{periodicDiffMatrix}\;4$, and
$\epsilon = 1$, showing that $\mathbb{P}^{(2)}$ and $\mathbb{P}^{(4 \times 4)}$ are jointly
inhabited and that a smooth cyclic ordering achieves strictly smaller Euclidean non-smoothness
and objective value than a scrambled permutation. -/
theorem intended_domain_nonvacuity :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ) (W : Fin 2 → ℝ)
      (P_smooth P_scram : Matrix (Fin 4) (Fin 4) ℝ),
      isProbSimplex W ∧
        isPermutationMatrix P_smooth ∧
        isPermutationMatrix P_scram ∧
        X 0 0 ≠ X 1 0 ∧
        X 0 0 ≠ X 0 1 ∧
        (∀ d : Fin 2,
          patternNonSmoothness X (periodicDiffMatrix 4) P_smooth d <
            patternNonSmoothness X (periodicDiffMatrix 4) P_scram d) ∧
        entropicRegularizedFunctional X (periodicDiffMatrix 4) 1 W P_smooth <
          entropicRegularizedFunctional X (periodicDiffMatrix 4) 1 W P_scram := by
  let X : Matrix (Fin 4) (Fin 2) ℝ :=
    !![0, 1;
       1, 2;
       2, 1;
       1, 0]
  let W : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let P_smooth : Matrix (Fin 4) (Fin 4) ℝ := (1 : Equiv.Perm (Fin 4)).permMatrix ℝ
  let P_scram : Matrix (Fin 4) (Fin 4) ℝ := (Equiv.swap (1 : Fin 4) (2 : Fin 4)).permMatrix ℝ
  refine ⟨X, W, P_smooth, P_scram, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isProbSimplex_def]
    refine ⟨fun _ ↦ by norm_num [W], ?_⟩
    norm_num [W, Fin.sum_univ_two]
  · exact permMatrix_isPermutationMatrix (1 : Equiv.Perm (Fin 4))
  · exact permMatrix_isPermutationMatrix (Equiv.swap (1 : Fin 4) (2 : Fin 4))
  · norm_num [X]
  · norm_num [X]
  · intro d
    fin_cases d
    · simp only [patternNonSmoothness_def, P_smooth, P_scram, Matrix.permMatrix_mulVec,
        periodicDiffMatrix_mulVec_apply, nextMod_eq_add_one, Fin.sum_univ_four,
        Function.comp_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
      norm_num [X]
    · simp only [patternNonSmoothness_def, P_smooth, P_scram, Matrix.permMatrix_mulVec,
        periodicDiffMatrix_mulVec_apply, nextMod_eq_add_one, Fin.sum_univ_four,
        Function.comp_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
      norm_num [X]
  · rw [entropicRegularizedFunctional_def, entropicRegularizedFunctional_def, add_lt_add_iff_right]
    simp only [expectedNonSmoothness_def, patternNonSmoothness_def, P_smooth, P_scram,
      Matrix.permMatrix_mulVec, periodicDiffMatrix_mulVec_apply, nextMod_eq_add_one,
      Fin.sum_univ_two, Fin.sum_univ_four, Function.comp_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_def]
    norm_num [X, W]

end Papers.arxiv_2306_10287
