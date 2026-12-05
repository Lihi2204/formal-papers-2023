module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Wei Jiang, Themistoklis
   Charalambous, Ling Shi, "A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for
   Distributed Optimization over Digraphs", arXiv:2305.15202, https://arxiv.org/abs/2305.15202.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.LinearAlgebra.Matrix.PairMinpolyHankel
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_15202.Defs

import Mathlib.Algebra.Polynomial.Div

/-!
# PrFTPS Finite-Time Exact Average Consensus (`Section III.A`, `Algorithm 1`, `Theorem 1(1)`)

Formalizes the state-decomposition dynamics, block transition matrix properties, asymptotic
convergence, reduced minimal polynomial evaluation, distributed max-consensus termination, and
generic Hankel recovery for `Algorithm 1` (PrFTPS) in `arXiv:2305.15202`:

1. **Step-`0` mass conservation**: `sum_prftpsAlphaOne_add_prftpsBetaOne`,
   `sum_prftpsJointTraj_one`, and `sum_prftpsDenomJointTraj_one`.
2. **Constant `k ≥ 1` block transition matrix `P̂`**: column stochasticity on loopless digraphs
   (`prftpsBlockMatrix_mem_colStochastic`), irreducibility (`prftpsBlockMatrix_isIrreducible`), and
   primitivity (`prftpsBlockMatrix_isPrimitive`) on strongly connected digraphs.
3. **Trajectories and asymptotic convergence**: `prftpsJointTraj_succ_eq_pow_vecApply`,
   `prftpsDenomAlphaTraj_pos`, `tendsto_prftpsBlockMatrix_pow`, and `tendsto_prftpsAlphaTraj_ratio`.
4. **Finite-time exact consensus**: `prftpsPolyAvg_eq_average` via `Matrix.pairReducedPoly` and
   final-value telescoping (`Matrix.sum_pairReducedPoly_coeff_smul_eq_eval_one_smul_lim`).
5. **Distributed max-consensus termination**: `dist_le_prftpsDegree`,
   `termCounter_le_maxConsensusState_of_dist`, `maxConsensusState_eq_max_stopThreshold`,
   `stallCounter_eq_stopThreshold_bounds`, and `exists_stallCounter_eq_stopThreshold`.
6. **Generic Hankel recovery & `Theorem 1(1)`**: `eq_prftpsPairReducedPoly_coeff_of_hankel_ker`,
   `eq_prftpsPairReducedPoly_of_hankel_ker`, `eq_prftpsPairReducedPoly_of_denom_hankel_ker`,
   `volume_setOf_not_isUnit_prftpsHankel_eq_zero`, `prftps_exact_average`, and
   `prftps_exact_average_euclidean`.

## Main declarations

* `sum_prftpsAlphaOne_add_prftpsBetaOne`, `sum_prftpsJointTraj_one`, `sum_prftpsDenomJointTraj_one`
* `prftpsBlockMatrix_mem_colStochastic`, `prftpsBlockMatrix_isIrreducible`,
  `prftpsBlockMatrix_isPrimitive`
* `prftpsJointTraj_succ_eq_pow_vecApply`, `prftpsDenomAlphaTraj_pos`,
  `tendsto_prftpsBlockMatrix_pow`, `tendsto_prftpsAlphaTraj_ratio`
* `isRoot_one_prftpsPairMinpoly`, `eval_one_prftpsPairReducedPoly_ne_zero`,
  `prftpsPairReducedPoly_eq_pairMinpoly_sub`, `prftpsPolyAvg_eq_average`
* `dist_le_prftpsDegree`, `termCounter_le_maxConsensusState_of_dist`,
  `maxConsensusState_eq_max_stopThreshold`, `stallCounter_eq_stopThreshold_bounds`,
  `exists_stallCounter_eq_stopThreshold`
* `eq_prftpsPairReducedPoly_coeff_of_hankel_ker`, `eq_prftpsPairReducedPoly_of_hankel_ker`,
  `eq_prftpsPairReducedPoly_of_denom_hankel_ker`, `volume_setOf_not_isUnit_prftpsHankel_eq_zero`,
  `prftps_exact_average`, `prftps_exact_average_euclidean`

## Source correspondence

Corresponds to `pr_arxiv.tex` (`arXiv:2305.15202`):
* `Section III.A` (`\label{e1}`, `Algorithm 1`, L185–L323) & `Appendix A`
  (`\label{pt1}`, L522–L548): `Theorem 1(1)` (`prftps_exact_average`).

## Formalization notes

None for the generic `D_j`-step minimal-polynomial identity and full-rank Hankel regime; see
`Papers/arxiv_2305_15202/README.md` (`## Formalization Notes`,
`erratum_alg1_hankel_early_rank_loss`) for early rank loss of non-generic trajectories at
`m ≤ D_j`.
-/

public section

open Filter MeasureTheory PaperLib Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2305_15202

/-! ### 1. Step-`0` Mass Conservation -/

section ZeroStepConservation

variable {V : Type*} [Fintype V]

/-- Step-`0` total mass conservation: under admissible step-`0` weights and state decomposition
`x_i^β(0) + x_i^α(0) = 2 • x_i(0)`, the `k = 1` substate sum equals `2 • ∑ i, x_i(0)`. -/
theorem sum_prftpsAlphaOne_add_prftpsBetaOne
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : Digraph V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {x₀ xα₀ xβ₀ : V → E}
    (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀) :
    ∑ i : V, (prftpsAlphaOne p₀ xα₀ xβ₀ i + prftpsBetaOne aβα₀ xα₀ i) =
      (2 : ℝ) • ∑ i : V, x₀ i := by
  calc
    ∑ i : V, (prftpsAlphaOne p₀ xα₀ xβ₀ i + prftpsBetaOne aβα₀ xα₀ i)
        = ∑ i : V, (((∑ j : V, p₀ i j • xα₀ j) + xβ₀ i) + aβα₀ i • xα₀ i) := by
          simp only [prftpsAlphaOne_def, prftpsBetaOne_def]
    _ = ((∑ i : V, ∑ j : V, p₀ i j • xα₀ j) + ∑ i : V, aβα₀ i • xα₀ i) + ∑ i : V, xβ₀ i := by
          simp only [Finset.sum_add_distrib]
          abel
    _ = ((∑ j : V, (∑ i : V, p₀ i j) • xα₀ j) + ∑ j : V, aβα₀ j • xα₀ j) + ∑ j : V, xβ₀ j := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_smul]
    _ = ∑ j : V, (((∑ i : V, p₀ i j) + aβα₀ j) • xα₀ j + xβ₀ j) := by
          simp only [add_smul, Finset.sum_add_distrib]
    _ = ∑ j : V, (xβ₀ j + xα₀ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(isZeroStepWeight_iff.mp hw).2 j, one_smul, add_comm]
    _ = ∑ j : V, (2 : ℝ) • x₀ j :=
          Finset.sum_congr rfl fun j _ ↦ (isDecompInit_iff.mp hinit) j
    _ = (2 : ℝ) • ∑ j : V, x₀ j := (Finset.smul_sum).symm

/-- Joint `k = 1` trajectory sum equals `2 • ∑ i, x_i(0)`. -/
theorem sum_prftpsJointTraj_one [DecidableEq V]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : Digraph V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {x₀ xα₀ xβ₀ : V → E}
    (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀) :
    ∑ s : V ⊕ V, prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1 s = (2 : ℝ) • ∑ i : V, x₀ i := by
  rw [Fintype.sum_sum_type, prftpsJointTraj_one]
  simp only [packDecomp_inl, packDecomp_inr, ← Finset.sum_add_distrib]
  exact sum_prftpsAlphaOne_add_prftpsBetaOne hw hinit

/-- Joint `k = 1` denominator trajectory sum equals `2 * |V|`. -/
theorem sum_prftpsDenomJointTraj_one [DecidableEq V]
    {G : Digraph V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    (hw : IsZeroStepWeight G p₀ aβα₀) :
    ∑ s : V ⊕ V, prftpsDenomJointTraj G p₀ aβα₀ 1 s = 2 * (Fintype.card V : ℝ) := by
  have hinit : IsDecompInit (fun _ : V ↦ (1 : ℝ)) (0 : V → ℝ) (fun _ : V ↦ (2 : ℝ)) := by
    rw [isDecompInit_iff]
    intro i
    simp
  rw [prftpsDenomJointTraj_def, sum_prftpsJointTraj_one hw hinit]
  simp [smul_eq_mul]

end ZeroStepConservation

/-! ### 2. Block Transition Matrix `P̂` for `k ≥ 1` -/

section BlockMatrixProperties

variable {V : Type*} [Fintype V]

/-- Every `k ≥ 1` outgoing link weight `p_{ji}` is nonnegative. -/
theorem prftpsLinkWeight_nonneg (G : Digraph V) (j i : V) : 0 ≤ prftpsLinkWeight G j i := by
  classical
  rw [prftpsLinkWeight_apply]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Every self-loop or outgoing arc weight `p_{ji}` (`j = i ∨ G.Adj i j`) is strictly positive. -/
theorem prftpsLinkWeight_pos_of_eq_or_adj {G : Digraph V} {j i : V} (h : j = i ∨ G.Adj i j) :
    0 < prftpsLinkWeight G j i := by
  classical
  rw [prftpsLinkWeight_apply]
  split_ifs
  exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))

/-- Every diagonal coupling entry `a_i^{β,α} = 1 / (2 + D_i^+)` is strictly positive. -/
theorem prftpsDiagWeight_pos (G : Digraph V) (i : V) : 0 < prftpsDiagWeight G i := by
  rw [prftpsDiagWeight_def]
  exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))

/-- Every entry of `prftpsBlockMatrix G` is nonnegative. -/
theorem prftpsBlockMatrix_nonneg [DecidableEq V] (G : Digraph V) (s t : V ⊕ V) :
    0 ≤ prftpsBlockMatrix G s t := by
  cases s with
  | inl j =>
    cases t with
    | inl i =>
      rw [prftpsBlockMatrix_inl_inl, prftpsSubMatrix_apply]
      exact prftpsLinkWeight_nonneg G j i
    | inr i =>
      rw [prftpsBlockMatrix_inl_inr]
      split_ifs <;> norm_num
  | inr j =>
    cases t with
    | inl i =>
      rw [prftpsBlockMatrix_inr_inl]
      by_cases hji : j = i
      · subst hji
        rw [prftpsDiagMatrix_apply_same]
        exact (prftpsDiagWeight_pos G j).le
      · rw [prftpsDiagMatrix_apply_ne G hji]
    | inr i =>
      rw [prftpsBlockMatrix_inr_inr]
      split_ifs <;> norm_num

/-- On a loopless digraph `G`, `prftpsBlockMatrix G` is column-stochastic on `V ⊕ V`. -/
theorem prftpsBlockMatrix_mem_colStochastic [DecidableEq V]
    (G : Digraph V) (hloop : G.IsLoopless) :
    prftpsBlockMatrix G ∈ Matrix.colStochastic ℝ (V ⊕ V) := by
  classical
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨prftpsBlockMatrix_nonneg G, fun t ↦ ?_⟩
  rw [Fintype.sum_sum_type]
  cases t with
  | inl i =>
    simp only [prftpsBlockMatrix_inl_inl, prftpsSubMatrix_apply, prftpsLinkWeight_apply,
      prftpsBlockMatrix_inr_inl, prftpsDiagMatrix_def, Matrix.diagonal_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, prftpsDiagWeight_def]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilter :
        Finset.univ.filter (fun j : V ↦ j = i ∨ G.Adj i j) =
          insert i (Finset.univ.filter (fun j : V ↦ G.Adj i j)) := by
      ext j
      simp [Finset.mem_filter, Finset.mem_insert]
    have hi_notMem : i ∉ Finset.univ.filter (fun j : V ↦ G.Adj i j) := by
      simp [hloop.not_adj_self i]
    rw [hfilter, Finset.card_insert_of_notMem hi_notMem, ← Digraph.outDegree_eq_card_filter,
      ← add_one_mul]
    have hcast : ((G.outDegree i + 1 : ℕ) : ℝ) + 1 = ((2 + G.outDegree i : ℕ) : ℝ) := by
      exact_mod_cast (show (G.outDegree i + 1) + 1 = 2 + G.outDegree i by omega)
    rw [hcast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  | inr i =>
    simp only [prftpsBlockMatrix_inl_inr, prftpsBlockMatrix_inr_inr, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    norm_num

/-- On a strongly connected digraph `G`, `prftpsBlockMatrix G` is irreducible. -/
theorem prftpsBlockMatrix_isIrreducible [DecidableEq V] {G : Digraph V}
    (hconn : G.IsStronglyConnected) :
    (prftpsBlockMatrix G).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos (prftpsBlockMatrix_nonneg G)]
  refine ⟨fun s t ↦ ?_, fun s ↦ ?_⟩
  · let D := (prftpsBlockMatrix G).supportDigraph
    have h_inl_inr : ∀ i : V, D.Adj (Sum.inl i) (Sum.inr i) := fun i ↦ by
      change 0 < prftpsBlockMatrix G (Sum.inl i) (Sum.inr i)
      rw [prftpsBlockMatrix_inl_inr]
      simp
    have h_inr_inl : ∀ i : V, D.Adj (Sum.inr i) (Sum.inl i) := fun i ↦ by
      change 0 < prftpsBlockMatrix G (Sum.inr i) (Sum.inl i)
      rw [prftpsBlockMatrix_inr_inl, prftpsDiagMatrix_apply_same]
      exact prftpsDiagWeight_pos G i
    have h_inl_walk : ∀ a b : V,
        Relation.ReflTransGen D.Adj (Sum.inl a) (Sum.inl b) := fun a b ↦ by
      induction hconn.reverse a b with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        refine ih.tail ?_
        change 0 < prftpsBlockMatrix G (Sum.inl x) (Sum.inl y)
        rw [prftpsBlockMatrix_inl_inl, prftpsSubMatrix_apply]
        exact prftpsLinkWeight_pos_of_eq_or_adj (.inr hxy)
    have h_to_inl : ∀ u : V ⊕ V,
        Relation.ReflTransGen D.Adj u (Sum.inl (u.elim id id)) := fun u ↦ by
      cases u with
      | inl i => exact .refl
      | inr i => exact .single (h_inr_inl i)
    have h_from_inl : ∀ v : V ⊕ V,
        Relation.ReflTransGen D.Adj (Sum.inl (v.elim id id)) v := fun v ↦ by
      cases v with
      | inl j => exact .refl
      | inr j => exact .single (h_inl_inr j)
    exact (h_to_inl s).trans ((h_inl_walk (s.elim id id) (t.elim id id)).trans (h_from_inl t))
  · cases s with
    | inl i =>
      refine ⟨Sum.inl i, ?_⟩
      rw [prftpsBlockMatrix_inl_inl, prftpsSubMatrix_apply]
      exact prftpsLinkWeight_pos_of_eq_or_adj (.inl rfl)
    | inr i =>
      refine ⟨Sum.inr i, ?_⟩
      rw [prftpsBlockMatrix_inr_inr]
      simp

/-- On a strongly connected digraph `G`, `prftpsBlockMatrix G` is primitive. -/
theorem prftpsBlockMatrix_isPrimitive [DecidableEq V] {G : Digraph V}
    (hconn : G.IsStronglyConnected) :
    (prftpsBlockMatrix G).IsPrimitive := by
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨fun s ↦ isEmptyElim s, 1, Nat.one_pos, fun s ↦ isEmptyElim s⟩
  | inr _ =>
    obtain ⟨i₀⟩ := ‹Nonempty V›
    refine Matrix.isPrimitive_of_isIrreducible_of_pos_diag
      (prftpsBlockMatrix_isIrreducible hconn) ⟨Sum.inr i₀, ?_⟩
    rw [prftpsBlockMatrix_inr_inr]
    simp

end BlockMatrixProperties

/-! ### 3. Coupled Trajectories and Asymptotic Ratio Convergence -/

section CoupledTrajectories

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_vecApply_sum_of_colStochastic
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A : Matrix (V ⊕ V) (V ⊕ V) ℝ} (hA : A ∈ Matrix.colStochastic ℝ (V ⊕ V))
    (x : V ⊕ V → E) :
    ∑ s : V ⊕ V, A.vecApply x s = ∑ t : V ⊕ V, x t := by
  simp only [Matrix.vecApply_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hA t, one_smul]

/-- Closed-form power representation `x(m + 1) = P̂^m x(1)` for `m ≥ 0`. -/
theorem prftpsJointTraj_succ_eq_pow_vecApply
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E) (m : ℕ) :
    prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ (m + 1) =
      (prftpsBlockMatrix G ^ m).vecApply (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1) := by
  induction m with
  | zero => rw [zero_add, pow_zero, Matrix.vecApply_one]
  | succ m ih => rw [prftpsJointTraj_succ_succ, ih, ← Matrix.vecApply_mul, ← pow_succ']

/-- Mass conservation for `k ≥ 1`: on a loopless digraph, `∑ s, x(m + 1)_s = 2 • ∑ i, x_i(0)`. -/
theorem sum_prftpsJointTraj_succ_eq
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    {x₀ xα₀ xβ₀ : V → E} (hw : IsZeroStepWeight G p₀ aβα₀)
    (hinit : IsDecompInit x₀ xα₀ xβ₀) (m : ℕ) :
    ∑ s : V ⊕ V, prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ (m + 1) s = (2 : ℝ) • ∑ i : V, x₀ i := by
  induction m with
  | zero => exact sum_prftpsJointTraj_one hw hinit
  | succ m ih =>
    rw [prftpsJointTraj_succ_succ,
      sum_vecApply_sum_of_colStochastic (prftpsBlockMatrix_mem_colStochastic G hloop), ih]

/-- Denominator mass conservation for `k ≥ 1`: `∑ s, x_2(m + 1)_s = 2 * |V|`. -/
theorem sum_prftpsDenomJointTraj_succ_eq
    {G : Digraph V} (hloop : G.IsLoopless) {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    (hw : IsZeroStepWeight G p₀ aβα₀) (m : ℕ) :
    ∑ s : V ⊕ V, prftpsDenomJointTraj G p₀ aβα₀ (m + 1) s = 2 * (Fintype.card V : ℝ) := by
  have hinit : IsDecompInit (fun _ : V ↦ (1 : ℝ)) (0 : V → ℝ) (fun _ : V ↦ (2 : ℝ)) := by
    rw [isDecompInit_iff]
    intro i
    simp
  rw [prftpsDenomJointTraj_def, sum_prftpsJointTraj_succ_eq hloop hw hinit]
  simp [smul_eq_mul]

private lemma prftpsDenomJointTraj_succ_pos_nonneg
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (m : ℕ) :
    (∀ j : V, 0 < prftpsDenomAlphaTraj G p₀ aβα₀ (m + 1) j) ∧
      (∀ j : V, 0 ≤ prftpsDenomBetaTraj G p₀ aβα₀ (m + 1) j) := by
  induction m with
  | zero =>
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [prftpsDenomAlphaTraj_def, prftpsDenomJointTraj_def, prftpsJointTraj_one,
        packDecomp_inl, prftpsAlphaOne_def]
      simp
    · rw [prftpsDenomBetaTraj_def, prftpsDenomJointTraj_def, prftpsJointTraj_one,
        packDecomp_inr, prftpsBetaOne_def]
      simp
  | succ m ih =>
    have hnonneg : ∀ s : V ⊕ V, 0 ≤ prftpsDenomJointTraj G p₀ aβα₀ (m + 1) s := fun s ↦ by
      cases s with
      | inl j =>
        rw [← prftpsDenomAlphaTraj_def]
        exact (ih.1 j).le
      | inr j =>
        rw [← prftpsDenomBetaTraj_def]
        exact ih.2 j
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [prftpsDenomAlphaTraj_def, prftpsDenomJointTraj_def, prftpsJointTraj_succ_succ,
        Matrix.vecApply_apply]
      simp only [← prftpsDenomJointTraj_def]
      refine Finset.sum_pos' (fun s _ ↦
          mul_nonneg (prftpsBlockMatrix_nonneg G (Sum.inl j) s) (hnonneg s))
        ⟨Sum.inl j, Finset.mem_univ _, ?_⟩
      rw [prftpsBlockMatrix_inl_inl, prftpsSubMatrix_apply, ← prftpsDenomAlphaTraj_def]
      exact mul_pos (prftpsLinkWeight_pos_of_eq_or_adj (.inl rfl)) (ih.1 j)
    · rw [prftpsDenomBetaTraj_def, prftpsDenomJointTraj_def, prftpsJointTraj_succ_succ,
        Matrix.vecApply_apply]
      simp only [← prftpsDenomJointTraj_def]
      exact Finset.sum_nonneg fun s _ ↦
        mul_nonneg (prftpsBlockMatrix_nonneg G (Sum.inr j) s) (hnonneg s)

/-- Every transmitted denominator `α`-substate `x_{j,2}^α(k)` is strictly positive for `k ≥ 1`. -/
theorem prftpsDenomAlphaTraj_pos
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) {k : ℕ} (hk : 1 ≤ k) (j : V) :
    0 < prftpsDenomAlphaTraj G p₀ aβα₀ k j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (prftpsDenomJointTraj_succ_pos_nonneg G p₀ aβα₀ m).1 j

omit [Fintype V] [DecidableEq V] in
private lemma continuous_block_transpose :
    Continuous (Matrix.transpose : Matrix (V ⊕ V) (V ⊕ V) ℝ → Matrix (V ⊕ V) (V ⊕ V) ℝ) :=
  continuous_pi fun s ↦ continuous_pi fun t ↦ (continuous_apply s).comp (continuous_apply t)

omit [Fintype V] [DecidableEq V] in
private lemma tendsto_finset_sum_nhds_block {α β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {l : Filter α} (s : Finset (V ⊕ V))
    (f : V ⊕ V → α → β) (L : V ⊕ V → β) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Rank-one power convergence of `prftpsBlockMatrix G`: `(prftpsBlockMatrix G) ^ m → vecMulVec π 1`
with `π > 0`, `∑ s, π s = 1`, and `prftpsBlockMatrix G *ᵥ π = π`. -/
theorem tendsto_prftpsBlockMatrix_pow [Nonempty V]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    ∃ π : V ⊕ V → ℝ, (∀ s, 0 < π s) ∧ (∑ s, π s = 1) ∧
      (prftpsBlockMatrix G) *ᵥ π = π ∧
      Tendsto (fun m : ℕ ↦ prftpsBlockMatrix G ^ m) atTop
        (𝓝 (Matrix.vecMulVec π (fun _ ↦ 1))) := by
  let Phat := prftpsBlockMatrix G
  have hPcol : Phat ∈ Matrix.colStochastic ℝ (V ⊕ V) :=
    prftpsBlockMatrix_mem_colStochastic G hloop
  have hPTrow : Phatᵀ ∈ Matrix.rowStochastic ℝ (V ⊕ V) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hPcol
  have hPirr : Phat.IsIrreducible := prftpsBlockMatrix_isIrreducible hconn
  have hPTirr : Phatᵀ.IsIrreducible := hPirr.transpose
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hPTper : Matrix.matrixPeriod Phatᵀ = 1 :=
    Matrix.matrixPeriod_eq_one_of_pos_diag hPTirr ⟨Sum.inr i₀, by
      change 0 < prftpsBlockMatrix G (Sum.inr i₀) (Sum.inr i₀)
      rw [prftpsBlockMatrix_inr_inr]
      simp⟩
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπ_stat⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hPTrow hPTirr
  have hPT_lim :=
    Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
      hPTrow hPTirr hPTper hπ_pos hπ_sum hπ_stat
  have hP_lim : Tendsto (fun m : ℕ ↦ Phat ^ m) atTop (𝓝 (Matrix.vecMulVec π (fun _ ↦ 1))) := by
    have hcomp := (continuous_block_transpose.tendsto _).comp hPT_lim
    have hfun : (Matrix.transpose ∘ fun t : ℕ ↦ Phatᵀ ^ t) = fun m : ℕ ↦ Phat ^ m := by
      ext m s t
      simp only [Function.comp_apply, Matrix.transpose_apply, ← Matrix.transpose_pow]
    rw [hfun, Matrix.transpose_vecMulVec] at hcomp
    exact hcomp
  have hPπ : Phat *ᵥ π = π := by
    have htr := Matrix.mulVec_transpose Phatᵀ π
    rw [Matrix.transpose_transpose] at htr
    exact htr.trans hπ_stat
  exact ⟨π, hπ_pos, hπ_sum, hPπ, hP_lim⟩

private lemma tendsto_prftpsAlphaTraj_of_stationary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    {x₀ xα₀ xβ₀ : V → E} (hw : IsZeroStepWeight G p₀ aβα₀)
    (hinit : IsDecompInit x₀ xα₀ xβ₀) {π : V ⊕ V → ℝ}
    (hmat : Tendsto (fun m : ℕ ↦ prftpsBlockMatrix G ^ m) atTop
      (𝓝 (Matrix.vecMulVec π (fun _ ↦ 1)))) (j : V) :
    Tendsto (fun k : ℕ ↦ prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (k + 1) j) atTop
      (𝓝 (π (Sum.inl j) • ((2 : ℝ) • ∑ i : V, x₀ i))) := by
  have hentry : ∀ s : V ⊕ V,
      Tendsto (fun m : ℕ ↦ (prftpsBlockMatrix G ^ m) (Sum.inl j) s) atTop
        (𝓝 (π (Sum.inl j))) := fun s ↦ by
    simpa [Matrix.vecMulVec_apply] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat (Sum.inl j))) s
  have hsum :=
    tendsto_finset_sum_nhds_block Finset.univ _ _ fun s _ ↦
      (hentry s).smul_const (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1 s)
  rw [← Finset.smul_sum, sum_prftpsJointTraj_one hw hinit] at hsum
  refine hsum.congr fun m ↦ ?_
  symm
  rw [prftpsAlphaTraj_def, prftpsJointTraj_succ_eq_pow_vecApply, Matrix.vecApply_apply]

/-- Asymptotic ratio convergence of PrFTPS: `(x_{j,2}^α(k))⁻¹ • x_{j,1}^α(k) → |V|⁻¹ • ∑ i, x_i(0)`
as `k → ∞` in any real normed space `E`. -/
theorem tendsto_prftpsAlphaTraj_ratio
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {x₀ xα₀ xβ₀ : V → E}
    (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀) (j : V) :
    Tendsto
      (fun k : ℕ ↦ (prftpsDenomAlphaTraj G p₀ aβα₀ k j)⁻¹ •
        prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k j)
      atTop (𝓝 (((Fintype.card V : ℝ))⁻¹ • ∑ i : V, x₀ i)) := by
  have : Nonempty V := ⟨j⟩
  obtain ⟨π, hπ_pos, _, _, hmat⟩ := tendsto_prftpsBlockMatrix_pow hloop hconn
  have hnum := tendsto_prftpsAlphaTraj_of_stationary hw hinit hmat j
  have hinit_denom : IsDecompInit (fun _ : V ↦ (1 : ℝ)) (0 : V → ℝ) (fun _ : V ↦ (2 : ℝ)) := by
    rw [isDecompInit_iff]
    intro i
    simp
  have hden0 := tendsto_prftpsAlphaTraj_of_stationary hw hinit_denom hmat j
  have hden :
      Tendsto (fun k : ℕ ↦ prftpsDenomAlphaTraj G p₀ aβα₀ (k + 1) j) atTop
        (𝓝 (π (Sum.inl j) * (2 * (Fintype.card V : ℝ)))) := by
    simpa [prftpsDenomAlphaTraj_def, prftpsDenomJointTraj_def, prftpsAlphaTraj_def,
      smul_eq_mul] using hden0
  have hden_ne : π (Sum.inl j) * (2 * (Fintype.card V : ℝ)) ≠ 0 :=
    mul_ne_zero (hπ_pos (Sum.inl j)).ne'
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hlim := (hden.inv₀ hden_ne).smul hnum
  have htarget :
      (π (Sum.inl j) * (2 * (Fintype.card V : ℝ)))⁻¹ •
          (π (Sum.inl j) • ((2 : ℝ) • ∑ i : V, x₀ i)) =
        ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, x₀ i := by
    rw [mul_inv, mul_inv, smul_smul, smul_smul]
    congr 1
    have hπ_ne : π (Sum.inl j) ≠ 0 := (hπ_pos (Sum.inl j)).ne'
    field_simp [hπ_ne]
  rw [htarget] at hlim
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hlim

end CoupledTrajectories

/-! ### 4. Finite-Time Exact Consensus via `prftpsPairReducedPoly` -/

section FiniteTimeExactAverage

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma single_dotProduct {W : Type*} [Fintype W] [DecidableEq W] (s : W) (v : W → ℝ) :
    (Pi.single s (1 : ℝ) : W → ℝ) ⬝ᵥ v = v s := by
  simp [dotProduct, Pi.single_apply]

/-- `1` is a root of the matrix-pair minimal polynomial `prftpsPairMinpoly G j`. -/
theorem isRoot_one_prftpsPairMinpoly
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) (j : V) :
    (prftpsPairMinpoly G j).IsRoot 1 := by
  have : Nonempty V := ⟨j⟩
  obtain ⟨π, hπ_pos, _, hPπ, _⟩ := tendsto_prftpsBlockMatrix_pow hloop hconn
  rw [prftpsPairMinpoly_def]
  refine Matrix.isRoot_one_pairMinpoly_of_mulVec_eq hPπ ?_
  have hdot : prftpsBasis V j ⬝ᵥ π = π (Sum.inl j) := by
    rw [prftpsBasis_def, single_dotProduct]
  rw [hdot]
  exact (hπ_pos (Sum.inl j)).ne'

/-- `1` is not a root of the reduced polynomial `prftpsPairReducedPoly G j`. -/
theorem eval_one_prftpsPairReducedPoly_ne_zero
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) (j : V) :
    (prftpsPairReducedPoly G j).eval 1 ≠ 0 := by
  have h1 := isRoot_one_prftpsPairMinpoly hloop hconn j
  rw [prftpsPairMinpoly_def] at h1
  rw [prftpsPairReducedPoly_def]
  refine Matrix.eval_one_pairReducedPoly_ne_zero_of_bdd h1 ⟨1, fun k s t ↦ ?_⟩
  have hpow : prftpsBlockMatrix G ^ k ∈ Matrix.colStochastic ℝ (V ⊕ V) :=
    Submonoid.pow_mem _ (prftpsBlockMatrix_mem_colStochastic G hloop) k
  rw [abs_of_nonneg (Matrix.nonneg_of_mem_colStochastic hpow)]
  exact Matrix.le_one_of_mem_colStochastic hpow

/-- The reduced polynomial `prftpsPairReducedPoly G j` equals the minimal polynomial of the
difference-functional pair `(P̂, e_j^T (P̂ - I))`. -/
theorem prftpsPairReducedPoly_eq_pairMinpoly_sub
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) (j : V) :
    prftpsPairReducedPoly G j =
      (prftpsBlockMatrix G).pairMinpoly (prftpsBasis V j ᵥ* (prftpsBlockMatrix G - 1)) := by
  have h1 := isRoot_one_prftpsPairMinpoly hloop hconn j
  rw [prftpsPairMinpoly_def] at h1
  rw [prftpsPairReducedPoly_def]
  exact Matrix.pairReducedPoly_eq_pairMinpoly_sub h1

private lemma rowLinearEval_prftpsBasis_pow_jointTraj
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (j : V) (m : ℕ) :
    Matrix.rowLinearEval (prftpsBasis V j)
        ((prftpsBlockMatrix G ^ m).vecApply (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1)) =
      prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (m + 1) j := by
  rw [Matrix.rowLinearEval_def, prftpsBasis_def, ← prftpsJointTraj_succ_eq_pow_vecApply,
    prftpsAlphaTraj_def]
  simp [Pi.single_apply]

/-- **Exact finite-time average consensus**: evaluating `prftpsPolyAvg` with the reduced polynomial
`prftpsPairReducedPoly G j` yields `|V|⁻¹ • ∑ i, x_i(0)` at every node `j : V` in any real
normed space `E`. -/
theorem prftpsPolyAvg_eq_average
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {x₀ xα₀ xβ₀ : V → E}
    (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀) (j : V) :
    prftpsPolyAvg G p₀ aβα₀ xα₀ xβ₀ j (prftpsPairReducedPoly G j) =
      ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, x₀ i := by
  have : Nonempty V := ⟨j⟩
  obtain ⟨π, hπ_pos, _, _, hmat⟩ := tendsto_prftpsBlockMatrix_pow hloop hconn
  have h1 : ((prftpsBlockMatrix G).pairMinpoly (prftpsBasis V j)).IsRoot 1 := by
    simpa [prftpsPairMinpoly_def] using isRoot_one_prftpsPairMinpoly hloop hconn j
  have hnum_lim :
      Tendsto
        (fun m : ℕ ↦ Matrix.rowLinearEval (prftpsBasis V j)
          ((prftpsBlockMatrix G ^ m).vecApply (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1)))
        atTop (𝓝 (π (Sum.inl j) • ((2 : ℝ) • ∑ i : V, x₀ i))) := by
    simpa only [rowLinearEval_prftpsBasis_pow_jointTraj] using
      tendsto_prftpsAlphaTraj_of_stationary hw hinit hmat j
  have hnum :=
    Matrix.sum_pairReducedPoly_coeff_smul_eq_eval_one_smul_lim h1
      (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1) hnum_lim
  simp only [rowLinearEval_prftpsBasis_pow_jointTraj, ← prftpsPairReducedPoly_def] at hnum
  have hinit_denom : IsDecompInit (fun _ : V ↦ (1 : ℝ)) (0 : V → ℝ) (fun _ : V ↦ (2 : ℝ)) := by
    rw [isDecompInit_iff]
    intro i
    simp
  have hden_lim :
      Tendsto
        (fun m : ℕ ↦ Matrix.rowLinearEval (prftpsBasis V j)
          ((prftpsBlockMatrix G ^ m).vecApply (prftpsDenomJointTraj G p₀ aβα₀ 1)))
        atTop (𝓝 (π (Sum.inl j) * (2 * (Fintype.card V : ℝ)))) := by
    rw [prftpsDenomJointTraj_def]
    have h0 := tendsto_prftpsAlphaTraj_of_stationary hw hinit_denom hmat j
    simpa only [rowLinearEval_prftpsBasis_pow_jointTraj, prftpsAlphaTraj_def, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h0
  have hden0 :=
    Matrix.sum_pairReducedPoly_coeff_smul_eq_eval_one_smul_lim h1
      (prftpsDenomJointTraj G p₀ aβα₀ 1) hden_lim
  have hden :
      ∑ x ∈ Finset.range ((prftpsPairReducedPoly G j).natDegree + 1),
          (prftpsPairReducedPoly G j).coeff x *
            prftpsDenomAlphaTraj G p₀ aβα₀ (x + 1) j =
        (prftpsPairReducedPoly G j).eval 1 * (π (Sum.inl j) * (2 * (Fintype.card V : ℝ))) := by
    rw [prftpsDenomJointTraj_def] at hden0
    simp_rw [prftpsDenomAlphaTraj_def, prftpsDenomJointTraj_def]
    simpa only [rowLinearEval_prftpsBasis_pow_jointTraj, ← prftpsPairReducedPoly_def,
      prftpsAlphaTraj_def, smul_eq_mul] using hden0
  rw [prftpsPolyAvg_def, hnum, hden]
  have heval_ne : (prftpsPairReducedPoly G j).eval 1 ≠ 0 :=
    eval_one_prftpsPairReducedPoly_ne_zero hloop hconn j
  have hπ_ne : π (Sum.inl j) ≠ 0 := (hπ_pos (Sum.inl j)).ne'
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [heval_ne, hπ_ne, hcard_ne]

end FiniteTimeExactAverage

/-! ### 5. Distributed Max-Consensus Termination -/

section DistributedTermination

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pow_prftpsBlockMatrix_inl_inl_pos_of_arrowWalk
    {G : Digraph V} {u j : V} (p : TauCeti.ArrowWalk G.AdjHom u j) :
    0 < (prftpsBlockMatrix G ^ p.length) (Sum.inl j) (Sum.inl u) := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rename_i x y
    change 0 < (prftpsBlockMatrix G ^ (TauCeti.ArrowWalk.length q + 1)) (Sum.inl y) (Sum.inl u)
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_pos' (fun s _ ↦
        mul_nonneg (prftpsBlockMatrix_nonneg G (Sum.inl y) s)
          (Matrix.pow_apply_nonneg (prftpsBlockMatrix_nonneg G)
            (TauCeti.ArrowWalk.length q) s (Sum.inl u)))
      ⟨Sum.inl x, Finset.mem_univ _, ?_⟩
    rw [prftpsBlockMatrix_inl_inl, prftpsSubMatrix_apply]
    exact mul_pos (prftpsLinkWeight_pos_of_eq_or_adj (.inr e.down)) ih

private lemma exists_arrowWalk_of_pow_prftpsBlockMatrix_pos
    {G : Digraph V} :
    ∀ {m : ℕ} {s t : V ⊕ V}, 0 < (prftpsBlockMatrix G ^ m) s t →
      ∃ p : TauCeti.ArrowWalk G.AdjHom (t.elim id id) (s.elim id id), p.length ≤ m
  | 0, s, t, h => by
    have hst : s = t := by
      by_contra hne
      rw [pow_zero, Matrix.one_apply_ne hne] at h
      exact lt_irrefl 0 h
    subst hst
    exact ⟨@Quiver.Path.nil V { Hom := G.AdjHom } _, le_rfl⟩
  | m + 1, s, t, h => by
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨r, _, hr⟩ := (Finset.sum_pos_iff_of_nonneg fun r _ ↦
      mul_nonneg (prftpsBlockMatrix_nonneg G s r)
        (Matrix.pow_apply_nonneg (prftpsBlockMatrix_nonneg G) m r t)).mp h
    have hsr : 0 < prftpsBlockMatrix G s r :=
      lt_of_le_of_ne (prftpsBlockMatrix_nonneg G s r) fun h0 ↦ by simp [← h0] at hr
    have hrt : 0 < (prftpsBlockMatrix G ^ m) r t :=
      lt_of_le_of_ne (Matrix.pow_apply_nonneg (prftpsBlockMatrix_nonneg G) m r t)
        fun h0 ↦ by simp [← h0] at hr
    obtain ⟨q, hq⟩ := exists_arrowWalk_of_pow_prftpsBlockMatrix_pos hrt
    cases s with
    | inl b =>
      cases r with
      | inl a =>
        rw [prftpsBlockMatrix_inl_inl, prftpsSubMatrix_apply] at hsr
        have hadj : b = a ∨ G.Adj a b := by
          classical
          rw [prftpsLinkWeight_apply] at hsr
          split_ifs at hsr with hor
          · exact hor
          · exact absurd hsr (lt_irrefl 0)
        rcases hadj with rfl | hab
        · exact ⟨q, hq.trans (Nat.le_succ m)⟩
        · exact ⟨q.cons (PLift.up hab), Nat.succ_le_succ hq⟩
      | inr a =>
        rw [prftpsBlockMatrix_inl_inr] at hsr
        split_ifs at hsr with hba
        · subst hba
          exact ⟨q, hq.trans (Nat.le_succ m)⟩
        · exact absurd hsr (lt_irrefl 0)
    | inr b =>
      cases r with
      | inl a =>
        rw [prftpsBlockMatrix_inr_inl] at hsr
        by_cases hba : b = a
        · subst hba
          exact ⟨q, hq.trans (Nat.le_succ m)⟩
        · rw [prftpsDiagMatrix_apply_ne G hba] at hsr
          exact absurd hsr (lt_irrefl 0)
      | inr a =>
        rw [prftpsBlockMatrix_inr_inr] at hsr
        split_ifs at hsr with hba
        · subst hba
          exact ⟨q, hq.trans (Nat.le_succ m)⟩
        · exact absurd hsr (lt_irrefl 0)

/-- In a strongly connected digraph `G`, every directed distance `G.dist u j` is bounded above by
the reduced minimal polynomial degree `prftpsDegree G j`. -/
theorem dist_le_prftpsDegree
    {G : Digraph V} (hconn : G.IsStronglyConnected) (u j : V) :
    G.dist u j ≤ prftpsDegree G j := by
  let Phat := prftpsBlockMatrix G
  let ej := prftpsBasis V j
  let Q := Phat.pairMinpoly ej
  let d := G.dist u j
  obtain ⟨p, _, hp_len⟩ := hconn.exists_isPath_length_eq_dist u j
  have hpos_d : 0 < (Phat ^ d) (Sum.inl j) (Sum.inl u) := by
    change 0 < (Phat ^ G.dist u j) (Sum.inl j) (Sum.inl u)
    rw [← hp_len]
    exact pow_prftpsBlockMatrix_inl_inl_pos_of_arrowWalk p
  have hzero_lt : ∀ m < d, (Phat ^ m) (Sum.inl j) (Sum.inl u) = 0 := by
    intro m hm
    refine le_antisymm ?_ (Matrix.pow_apply_nonneg (prftpsBlockMatrix_nonneg G) m _ _)
    by_contra! hgt
    obtain ⟨q, hq⟩ := exists_arrowWalk_of_pow_prftpsBlockMatrix_pos hgt
    have hle := hconn.dist_le_length q
    change d ≤ q.length at hle
    omega
  by_contra! hlt
  have hQ_pos : 0 < Q.natDegree := by
    refine Matrix.natDegree_pairMinpoly_pos fun h0 ↦ ?_
    have hval := congrFun h0 (Sum.inl j)
    simp [ej] at hval
  have hQ_deg : Q.natDegree = prftpsDegree G j + 1 := by
    rw [prftpsDegree_def, prftpsPairReducedPoly_def, Matrix.pairReducedPoly_def,
      ← C_1, Polynomial.natDegree_divByMonic Q (Polynomial.monic_X_sub_C (1 : ℝ)),
      Polynomial.natDegree_X_sub_C]
    omega
  let r := (X : ℝ[X]) ^ d %ₘ Q
  have hr_deg : r.natDegree < Q.natDegree := by
    have hlt_deg : r.degree < Q.degree :=
      Polynomial.degree_modByMonic_lt ((X : ℝ[X]) ^ d) (Matrix.monic_pairMinpoly Phat ej)
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.natDegree_zero]
      exact hQ_pos
    · exact (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr
        (hlt_deg.trans_le Polynomial.degree_le_natDegree)
  have hr_ann : ej ᵥ* Phat ^ d = ej ᵥ* aeval Phat r := by
    have hdiv := Polynomial.modByMonic_add_div ((X : ℝ[X]) ^ d) (Phat.pairMinpoly ej)
    have h1' := congrArg (fun q : ℝ[X] ↦ ej ᵥ* aeval Phat q) hdiv
    have hzero_Q :
        ej ᵥ* aeval Phat ((Phat.pairMinpoly ej) * ((X : ℝ[X]) ^ d /ₘ Phat.pairMinpoly ej)) = 0 := by
      rw [map_mul, ← Matrix.vecMul_vecMul, Matrix.vecMul_aeval_pairMinpoly, Matrix.zero_vecMul]
    rw [map_add, Matrix.vecMul_add, hzero_Q, add_zero, map_pow, Polynomial.aeval_X] at h1'
    exact h1'.symm
  have hsum_r :
      aeval Phat r = ∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i • Phat ^ i := by
    conv_lhs => rw [r.as_sum_range]
    simp only [map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
  have heval0 : (Phat ^ d) (Sum.inl j) (Sum.inl u) = 0 := by
    have hrow := congrFun hr_ann (Sum.inl u)
    have hleft : (ej ᵥ* Phat ^ d) (Sum.inl u) = (Phat ^ d) (Sum.inl j) (Sum.inl u) := by
      change (prftpsBasis V j ᵥ* Phat ^ d) (Sum.inl u) = _
      rw [Matrix.vecMul, prftpsBasis_def, single_dotProduct]
    rw [hleft, hsum_r, Matrix.vecMul_sum] at hrow
    rw [hrow, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < d := by
      have := Finset.mem_range.mp hi
      omega
    rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
    have hentry : (ej ᵥ* Phat ^ i) (Sum.inl u) = (Phat ^ i) (Sum.inl j) (Sum.inl u) := by
      change (prftpsBasis V j ᵥ* Phat ^ i) (Sum.inl u) = _
      rw [Matrix.vecMul, prftpsBasis_def, single_dotProduct]
    rw [hentry, hzero_lt i hi_lt, mul_zero]
  linarith

private lemma stopThreshold_le_max (G : Digraph V) (i : V) :
    stopThreshold G i ≤ 2 * (prftpsMaxDegree G + 1) + 1 := by
  rw [stopThreshold_def, prftpsMaxDegree_def]
  have hle : prftpsDegree G i ≤ Finset.univ.sup (prftpsDegree G) :=
    Finset.le_sup (Finset.mem_univ i)
  omega

private lemma maxConsensusState_le_max (G : Digraph V) (k : ℕ) (j : V) :
    maxConsensusState G k j ≤ 2 * (prftpsMaxDegree G + 1) + 1 := by
  classical
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [maxConsensusState_succ]
    refine Finset.sup_le fun i _ ↦ ?_
    split_ifs
    · refine max_le (ih i) ?_
      rw [termCounter_def]
      exact (Nat.min_le_right _ _).trans (stopThreshold_le_max G i)
    · exact Nat.zero_le _

private lemma maxConsensusState_le_pred (G : Digraph V) {k : ℕ} (hk : 1 ≤ k) (j : V) :
    maxConsensusState G k j ≤ k - 1 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing j with
  | zero =>
    rw [zero_add, maxConsensusState_succ]
    refine Finset.sup_le fun i _ ↦ ?_
    split_ifs <;> simp [termCounter_def]
  | succ m ih =>
    rw [maxConsensusState_succ]
    refine Finset.sup_le fun i _ ↦ ?_
    split_ifs
    · refine max_le ((ih i (by omega)).trans (by omega)) ?_
      rw [termCounter_def]
      exact (Nat.min_le_left _ _).trans (by omega)
    · exact Nat.zero_le _

private lemma maxConsensusState_mono (G : Digraph V) (j : V) :
    Monotone (fun k : ℕ ↦ maxConsensusState G k j) := by
  classical
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [maxConsensusState_succ]
  refine le_trans (le_max_left _ (termCounter G j k)) ?_
  have hite :
      (if j = j ∨ G.Adj j j then max (maxConsensusState G k j) (termCounter G j k) else 0) =
        max (maxConsensusState G k j) (termCounter G j k) := by
    split_ifs with h
    · rfl
    · exact absurd (.inl rfl) h
  rw [← hite]
  exact Finset.le_sup (f := fun i : V ↦
    if i = j ∨ G.Adj i j then max (maxConsensusState G k i) (termCounter G i k) else 0)
    (Finset.mem_univ j)

private lemma termCounter_le_maxConsensusState_of_arrowWalk
    (G : Digraph V) {u j : V} (p : TauCeti.ArrowWalk G.AdjHom u j) (k : ℕ) :
    termCounter G u k ≤ maxConsensusState G (k + 1 + p.length) j := by
  classical
  induction p with
  | nil =>
    change termCounter G u k ≤ maxConsensusState G (k + 1 + 0) u
    rw [add_zero, maxConsensusState_succ]
    refine le_trans (le_max_right (maxConsensusState G k u) _) ?_
    have hite :
        (if u = u ∨ G.Adj u u then max (maxConsensusState G k u) (termCounter G u k) else 0) =
          max (maxConsensusState G k u) (termCounter G u k) := by
      split_ifs with h
      · rfl
      · exact absurd (.inl rfl) h
    rw [← hite]
    exact Finset.le_sup (f := fun i : V ↦
      if i = u ∨ G.Adj i u then max (maxConsensusState G k i) (termCounter G i k) else 0)
      (Finset.mem_univ u)
  | cons q e ih =>
    rename_i x y
    change termCounter G u k ≤
      maxConsensusState G (k + 1 + (TauCeti.ArrowWalk.length q + 1)) y
    rw [← add_assoc, maxConsensusState_succ]
    refine ih.trans (le_trans (le_max_left _
      (termCounter G x (k + 1 + TauCeti.ArrowWalk.length q))) ?_)
    have hite :
        (if x = y ∨ G.Adj x y then
            max (maxConsensusState G (k + 1 + TauCeti.ArrowWalk.length q) x)
              (termCounter G x (k + 1 + TauCeti.ArrowWalk.length q))
          else 0) =
          max (maxConsensusState G (k + 1 + TauCeti.ArrowWalk.length q) x)
            (termCounter G x (k + 1 + TauCeti.ArrowWalk.length q)) := by
      split_ifs with h
      · rfl
      · exact absurd (.inr e.down) h
    rw [← hite]
    exact Finset.le_sup (f := fun i : V ↦
      if i = y ∨ G.Adj i y then
        max (maxConsensusState G (k + 1 + TauCeti.ArrowWalk.length q) i)
          (termCounter G i (k + 1 + TauCeti.ArrowWalk.length q))
      else 0) (Finset.mem_univ x)

/-- Along any strongly connected digraph `G`, the local termination counter `c_u(k)` reaches node
`j` within `G.dist u j + 1` steps: `c_u(k) ≤ θ_j(k + 1 + dist(u, j))`. -/
theorem termCounter_le_maxConsensusState_of_dist
    {G : Digraph V} (hconn : G.IsStronglyConnected) (u j : V) (k : ℕ) :
    termCounter G u k ≤ maxConsensusState G (k + 1 + G.dist u j) j := by
  obtain ⟨p, _, hp_len⟩ := hconn.exists_isPath_length_eq_dist u j
  rw [← hp_len]
  exact termCounter_le_maxConsensusState_of_arrowWalk G p k

/-- Once `k ≥ 2 * D_{max}^* + 4 + diam(G)`, the max-consensus state `θ_j(k)` stabilizes at
`c_{max}^o = 2 * (D_{max}^* + 1) + 1` at every node `j : V`. -/
theorem maxConsensusState_eq_max_stopThreshold
    {G : Digraph V} (hconn : G.IsStronglyConnected) (j : V) {k : ℕ}
    (hk : 2 * prftpsMaxDegree G + 4 + G.diam ≤ k) :
    maxConsensusState G k j = 2 * (prftpsMaxDegree G + 1) + 1 := by
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' huniv (prftpsDegree G)
  rw [Finset.sup'_eq_sup, ← prftpsMaxDegree_def] at hu_max
  let k₀ := 2 * (prftpsMaxDegree G + 1) + 1
  have htc : termCounter G u_max k₀ = 2 * (prftpsMaxDegree G + 1) + 1 := by
    rw [termCounter_def, stopThreshold_def, ← hu_max]
    exact Nat.min_self _
  have hdist_le : G.dist u_max j ≤ G.diam := hconn.dist_le_diam u_max j
  have hle_k : k₀ + 1 + G.dist u_max j ≤ k := by
    dsimp [k₀]
    omega
  refine le_antisymm (maxConsensusState_le_max G k j) ?_
  calc
    2 * (prftpsMaxDegree G + 1) + 1 = termCounter G u_max k₀ := htc.symm
    _ ≤ maxConsensusState G (k₀ + 1 + G.dist u_max j) j :=
        termCounter_le_maxConsensusState_of_dist hconn u_max j k₀
    _ ≤ maxConsensusState G k j := maxConsensusState_mono G j hle_k

private lemma stallCounter_eq_imp (G : Digraph V) (j : V) :
    ∀ {k S : ℕ}, stallCounter G j k = S →
      S ≤ k ∧ ∀ t ≤ S, maxConsensusState G (k - t) j = maxConsensusState G k j
  | 0, S, h => by
    rw [stallCounter_zero] at h
    subst h
    exact ⟨le_rfl, fun t ht ↦ by simp [Nat.eq_zero_of_le_zero ht]⟩
  | k + 1, S, h => by
    rw [stallCounter_succ] at h
    split_ifs at h with hne
    · subst h
      exact ⟨Nat.zero_le _, fun t ht ↦ by simp [Nat.eq_zero_of_le_zero ht]⟩
    · push Not at hne
      cases S with
      | zero => omega
      | succ S' =>
        have h' : stallCounter G j k = S' := by omega
        obtain ⟨hk_le, hk_eq⟩ := stallCounter_eq_imp G j h'
        refine ⟨by omega, fun t ht ↦ ?_⟩
        cases t with
        | zero => simp
        | succ t' =>
          rw [Nat.succ_sub_succ]
          exact (hk_eq t' (by omega)).trans hne.symm

/-- **Distributed termination step bounds**: whenever node `j`'s stall counter reaches its saved
threshold (`r_j(k_{j,t}) = c_j^o`), the stopping round satisfies
`k_{j,t} ≥ 2 * D_{max}^* + 2 * D_j + 7` and `k_{max} = D_{max} + 2 ≥ D_j + 1`. -/
theorem stallCounter_eq_stopThreshold_bounds
    {G : Digraph V} (hconn : G.IsStronglyConnected) (j : V) {k_jt : ℕ}
    (hterm : stallCounter G j k_jt = stopThreshold G j) :
    2 * prftpsMaxDegree G + 2 * prftpsDegree G j + 7 ≤ k_jt ∧
      prftpsDegree G j + 1 ≤ (k_jt - 2 * prftpsDegree G j - 2) / 2 - 1 + 2 := by
  obtain ⟨hS_le, hS_eq⟩ := stallCounter_eq_imp G j hterm
  rw [stopThreshold_def] at hS_le hS_eq
  let Dj := prftpsDegree G j
  let Dmax := prftpsMaxDegree G
  let k₀ := k_jt - (2 * (Dj + 1) + 1)
  have hk_jt_eq : k_jt = k₀ + (2 * (Dj + 1) + 1) := (Nat.sub_add_cancel hS_le).symm
  have hθ_eq : maxConsensusState G k₀ j = maxConsensusState G k_jt j :=
    hS_eq (2 * (Dj + 1) + 1) le_rfl
  have hk₀_lower_j : 2 * Dj + 4 ≤ k₀ := by
    have hwalk := termCounter_le_maxConsensusState_of_dist hconn j j (k₀ + 2 * Dj + 2)
    rw [Digraph.dist_self, add_zero,
      show k₀ + 2 * Dj + 2 + 1 = k_jt by dsimp [Dj]; omega] at hwalk
    rw [termCounter_def, stopThreshold_def, ← hθ_eq] at hwalk
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0
      have hk₀_z : k₀ = 0 := by omega
      rw [hk₀_z, maxConsensusState_zero] at hwalk
      dsimp [Dj] at hwalk
      omega
    have hpred := maxConsensusState_le_pred G hk₀_pos j
    dsimp [Dj] at hwalk hpred
    omega
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' huniv (prftpsDegree G)
  rw [Finset.sup'_eq_sup, ← prftpsMaxDegree_def] at hu_max
  let d := G.dist u_max j
  have hd_le : d ≤ Dj := dist_le_prftpsDegree hconn u_max j
  let t_send := k₀ + 2 * Dj + 2 - d
  have ht_send_eq : t_send + 1 + d = k_jt := by
    dsimp [t_send, Dj]
    omega
  have hk₀_lower_max : 2 * Dmax + 4 ≤ k₀ := by
    have hwalk := termCounter_le_maxConsensusState_of_dist hconn u_max j t_send
    rw [ht_send_eq, termCounter_def, stopThreshold_def, ← hu_max, ← hθ_eq] at hwalk
    have hpred := maxConsensusState_le_pred G (by omega : 1 ≤ k₀) j
    dsimp [t_send, Dj, Dmax] at hwalk hpred hd_le
    omega
  have hbound1 : 2 * prftpsMaxDegree G + 2 * prftpsDegree G j + 7 ≤ k_jt := by
    dsimp [Dmax, Dj] at hk₀_lower_max hk_jt_eq
    omega
  have hle_max : prftpsDegree G j ≤ prftpsMaxDegree G := by
    rw [prftpsMaxDegree_def]
    exact Finset.le_sup (Finset.mem_univ j)
  refine ⟨hbound1, ?_⟩
  omega

private lemma exists_eq_of_nat_step_le_succ {f : ℕ → ℕ} {S M : ℕ}
    (h0 : f 0 ≤ S) (hstep : ∀ k : ℕ, f (k + 1) ≤ f k + 1) (hM : S ≤ f M) :
    ∃ k ≤ M, f k = S := by
  induction M with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hM⟩
  | succ M ih =>
    by_cases hM' : S ≤ f M
    · obtain ⟨k, hkM, hfk⟩ := ih hM'
      exact ⟨k, hkM.trans (Nat.le_succ M), hfk⟩
    · have hlt : f M < S := Nat.lt_of_not_ge hM'
      have hstepM := hstep M
      exact ⟨M + 1, le_rfl, by omega⟩

/-- Existence and step bounds of distributed max-consensus termination (`Algorithm 1`): on
every strongly connected digraph `G`, node `j`'s stall counter `r_j` reaches `c_j^o` at some
finite round `k_{j,t}`, satisfying `k_{j,t} ≥ 2 * D_{max}^* + 2 * D_j + 7` and
`k_{max} = D_{max} + 2 ≥ D_j + 1`. -/
theorem exists_stallCounter_eq_stopThreshold
    {G : Digraph V} (hconn : G.IsStronglyConnected) (j : V) :
    ∃ k_jt : ℕ, stallCounter G j k_jt = stopThreshold G j ∧
      2 * prftpsMaxDegree G + 2 * prftpsDegree G j + 7 ≤ k_jt ∧
      prftpsDegree G j + 1 ≤ (k_jt - 2 * prftpsDegree G j - 2) / 2 - 1 + 2 := by
  let K₀ := 2 * prftpsMaxDegree G + 4 + G.diam
  have hstall_add : ∀ m : ℕ, stallCounter G j (K₀ + m) = stallCounter G j K₀ + m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, stallCounter_succ]
      have h1 : maxConsensusState G (K₀ + m + 1) j = 2 * (prftpsMaxDegree G + 1) + 1 :=
        maxConsensusState_eq_max_stopThreshold hconn j (by dsimp [K₀]; omega)
      have h2 : maxConsensusState G (K₀ + m) j = 2 * (prftpsMaxDegree G + 1) + 1 :=
        maxConsensusState_eq_max_stopThreshold hconn j (by dsimp [K₀]; omega)
      rw [h1, h2, ite_eq_right_iff.mpr fun hne ↦ absurd rfl hne, ih, add_assoc]
  let M := K₀ + stopThreshold G j
  have h0 : stallCounter G j 0 ≤ stopThreshold G j := by simp
  have hstep : ∀ k : ℕ, stallCounter G j (k + 1) ≤ stallCounter G j k + 1 := fun k ↦ by
    rw [stallCounter_succ]
    split_ifs <;> omega
  have hM : stopThreshold G j ≤ stallCounter G j M := by
    dsimp [M]
    rw [hstall_add]
    omega
  obtain ⟨k_jt, _, hterm⟩ := exists_eq_of_nat_step_le_succ h0 hstep hM
  obtain ⟨hb1, hb2⟩ := stallCounter_eq_stopThreshold_bounds hconn j hterm
  exact ⟨k_jt, hterm, hb1, hb2⟩

end DistributedTermination

/-! ### 6. Generic Hankel Recovery and `Theorem 1(1)` -/

section HankelAndTheoremOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The successive difference sequence `prftpsDiffSeq` at node `j` coincides with the Krylov orbit
`Matrix.pairOrbit Phat (e_j^T (Phat - I)) x(1)`. -/
theorem prftpsDiffSeq_eq_pairOrbit
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → ℝ)
    (j : V) (k : ℕ) :
    prftpsDiffSeq G p₀ aβα₀ xα₀ xβ₀ j k =
      Matrix.pairOrbit (prftpsBlockMatrix G)
        (prftpsBasis V j ᵥ* (prftpsBlockMatrix G - 1))
        (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1) k := by
  rw [prftpsDiffSeq_def, ← Matrix.pairDiffSeq_eq_pairOrbit, Matrix.pairDiffSeq_def]
  have hterm : ∀ m : ℕ,
      prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (m + 1) j =
        prftpsBasis V j ⬝ᵥ
          ((prftpsBlockMatrix G ^ m) *ᵥ prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1) := fun m ↦ by
    rw [prftpsAlphaTraj_def, prftpsJointTraj_succ_eq_pow_vecApply,
      Matrix.vecApply_self_eq_mulVec, prftpsBasis_def, single_dotProduct]
  rw [hterm (k + 1), hterm k]

/-- The `m × m` Hankel matrix `prftpsHankel` coincides with `hankelMatrix m (pairOrbit ...)`. -/
theorem prftpsHankel_eq_hankelMatrix_pairOrbit
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → ℝ)
    (j : V) (m : ℕ) :
    prftpsHankel G p₀ aβα₀ xα₀ xβ₀ j m =
      NumericalAnalysis.hankelMatrix m
        (Matrix.pairOrbit (prftpsBlockMatrix G)
          (prftpsBasis V j ᵥ* (prftpsBlockMatrix G - 1))
          (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1)) := by
  rw [prftpsHankel_def]
  congr 1
  ext k
  exact prftpsDiffSeq_eq_pairOrbit G p₀ aβα₀ xα₀ xβ₀ j k

/-- When the `D_j × D_j` Hankel matrix is invertible, the monic kernel vector `β` of the
`(D_j + 1) × (D_j + 1)` Hankel matrix uniquely recovers the coefficients of
`prftpsPairReducedPoly G j`. -/
theorem eq_prftpsPairReducedPoly_coeff_of_hankel_ker
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {xα₀ xβ₀ : V → ℝ} {j : V}
    (hunit : IsUnit (prftpsHankel G p₀ aβα₀ xα₀ xβ₀ j (prftpsDegree G j)))
    {β : Fin (prftpsDegree G j + 1) → ℝ}
    (hker : prftpsHankel G p₀ aβα₀ xα₀ xβ₀ j (prftpsDegree G j + 1) *ᵥ β = 0)
    (hmonic : β ⟨prftpsDegree G j, Nat.lt_succ_self _⟩ = 1)
    (k : Fin (prftpsDegree G j + 1)) :
    β k = (prftpsPairReducedPoly G j).coeff k.val := by
  have hpoly := prftpsPairReducedPoly_eq_pairMinpoly_sub hloop hconn j
  let qj : V ⊕ V → ℝ := prftpsBasis V j ᵥ* (prftpsBlockMatrix G - 1)
  let Phat := prftpsBlockMatrix G
  let x₁ := prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1
  have hdeg : prftpsDegree G j = (Phat.pairMinpoly qj).natDegree := by
    rw [prftpsDegree_def, hpoly]
  have hdeg1 : (Phat.pairMinpoly qj).natDegree + 1 = prftpsDegree G j + 1 :=
    congrArg (· + 1) hdeg.symm
  have hunit' : IsUnit (NumericalAnalysis.hankelMatrix (Phat.pairMinpoly qj).natDegree
      (Matrix.pairOrbit Phat qj x₁)) := by
    rw [← prftpsHankel_eq_hankelMatrix_pairOrbit, ← hdeg]
    exact hunit
  let β' : Fin ((Phat.pairMinpoly qj).natDegree + 1) → ℝ := fun r ↦ β (Fin.cast hdeg1 r)
  have hker' : NumericalAnalysis.hankelMatrix ((Phat.pairMinpoly qj).natDegree + 1)
      (Matrix.pairOrbit Phat qj x₁) *ᵥ β' = 0 := by
    ext r
    have hrow := congrFun hker (Fin.cast hdeg1 r)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
    rw [← hrow]
    refine Finset.sum_equiv (Fin.castOrderIso hdeg1).toEquiv (by simp) fun s _ ↦ ?_
    simp [β', prftpsHankel_eq_hankelMatrix_pairOrbit, NumericalAnalysis.hankelMatrix_apply,
      Phat, qj, x₁]
  have hmonic' : β' ⟨(Phat.pairMinpoly qj).natDegree, Nat.lt_succ_self _⟩ = 1 := by
    simpa [β', Fin.cast, hdeg] using hmonic
  have hres := Matrix.eq_pairMinpoly_coeff_of_hankel_mulVec_eq_zero hunit' hker' hmonic'
    ⟨k.val, hdeg ▸ k.isLt⟩
  rw [hpoly]
  simpa [β', Fin.cast] using hres

/-- Polynomial form of Hankel recovery: `∑ k, C (β k) * X ^ k.val = prftpsPairReducedPoly G j`. -/
theorem eq_prftpsPairReducedPoly_of_hankel_ker
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {xα₀ xβ₀ : V → ℝ} {j : V}
    (hunit : IsUnit (prftpsHankel G p₀ aβα₀ xα₀ xβ₀ j (prftpsDegree G j)))
    {β : Fin (prftpsDegree G j + 1) → ℝ}
    (hker : prftpsHankel G p₀ aβα₀ xα₀ xβ₀ j (prftpsDegree G j + 1) *ᵥ β = 0)
    (hmonic : β ⟨prftpsDegree G j, Nat.lt_succ_self _⟩ = 1) :
    (∑ k : Fin (prftpsDegree G j + 1), Polynomial.C (β k) * Polynomial.X ^ k.val) =
      prftpsPairReducedPoly G j := by
  ext n
  change (Polynomial.lcoeff ℝ n)
      (∑ k : Fin (prftpsDegree G j + 1), Polynomial.C (β k) * Polynomial.X ^ k.val) =
    (prftpsPairReducedPoly G j).coeff n
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < prftpsDegree G j + 1
  · let kn : Fin (prftpsDegree G j + 1) := ⟨n, hn⟩
    have hsum :
        (∑ k : Fin (prftpsDegree G j + 1), if n = k.val then β k else 0) = β kn := by
      refine Finset.sum_eq_single kn
        (fun k _ hne ↦ ite_eq_right_iff.mpr fun (hval : n = k.val) ↦ absurd (Fin.ext hval.symm) hne)
        (fun hnot ↦ (hnot (Finset.mem_univ kn)).elim) |>.trans ?_
      simp [kn]
    rw [hsum]
    exact eq_prftpsPairReducedPoly_coeff_of_hankel_ker hloop hconn hunit hker hmonic kn
  · have hzero : ∀ k : Fin (prftpsDegree G j + 1), (if n = k.val then β k else 0) = 0 := by
      intro k
      exact ite_eq_right_iff.mpr fun (heq : n = k.val) ↦ absurd (heq ▸ k.isLt) hn
    rw [Finset.sum_eq_zero fun k _ ↦ hzero k]
    symm
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [← prftpsDegree_def]
    omega

private noncomputable def prftpsStepZeroPoly
    (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) : V ⊕ V → MvPolynomial (V ⊕ V) ℝ
  | Sum.inl i =>
      (∑ k : V, MvPolynomial.C (p₀ i k) * MvPolynomial.X (Sum.inl k)) +
        MvPolynomial.X (Sum.inr i)
  | Sum.inr i =>
      MvPolynomial.C (aβα₀ i) * MvPolynomial.X (Sum.inl i)

private lemma eval_prftpsStepZeroPoly
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (z : V ⊕ V → ℝ) (s : V ⊕ V) :
    MvPolynomial.eval z (prftpsStepZeroPoly p₀ aβα₀ s) =
      prftpsJointTraj G p₀ aβα₀ (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) 1 s := by
  cases s with
  | inl i =>
    simp [prftpsStepZeroPoly, prftpsJointTraj_one, packDecomp_inl, prftpsAlphaOne_def,
      smul_eq_mul]
  | inr i =>
    simp [prftpsStepZeroPoly, prftpsJointTraj_one, packDecomp_inr, prftpsBetaOne_def,
      smul_eq_mul]

private noncomputable def prftpsHankelDetPoly
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (j : V) (m : ℕ) :
    MvPolynomial (V ⊕ V) ℝ :=
  (Matrix.of fun r s : Fin m ↦
    ∑ t : V ⊕ V,
      MvPolynomial.C
          (((prftpsBasis V j ᵥ* (prftpsBlockMatrix G - 1)) ᵥ*
              prftpsBlockMatrix G ^ (r.val + s.val)) t) *
        prftpsStepZeroPoly p₀ aβα₀ t).det

private lemma eval_prftpsHankelDetPoly
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (j : V) (m : ℕ) (z : V ⊕ V → ℝ) :
    MvPolynomial.eval z (prftpsHankelDetPoly G p₀ aβα₀ j m) =
      (prftpsHankel G p₀ aβα₀ (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) j m).det := by
  rw [prftpsHankelDetPoly, RingHom.map_det]
  congr 1
  ext r s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    MvPolynomial.eval_C, prftpsHankel_eq_hankelMatrix_pairOrbit,
    NumericalAnalysis.hankelMatrix_apply, Matrix.pairOrbit_apply, Matrix.dotProduct_mulVec]
  simp_rw [eval_prftpsStepZeroPoly G p₀ aβα₀ z]
  rfl

private lemma prftpsHankelDetPoly_ne_zero
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} (ha : ∀ i : V, aβα₀ i ≠ 0)
    (j : V) {m : ℕ} (hm : m ≤ prftpsDegree G j) :
    prftpsHankelDetPoly G p₀ aβα₀ j m ≠ 0 := by
  have hpoly := prftpsPairReducedPoly_eq_pairMinpoly_sub hloop hconn j
  have hdeg : prftpsDegree G j =
      ((prftpsBlockMatrix G).pairMinpoly
        (prftpsBasis V j ᵥ* (prftpsBlockMatrix G - 1))).natDegree := by
    rw [prftpsDegree_def, hpoly]
  obtain ⟨y, hy⟩ := Matrix.exists_isUnit_hankelMatrix_pairOrbit (prftpsBlockMatrix G)
    (prftpsBasis V j ᵥ* (prftpsBlockMatrix G - 1)) (hdeg ▸ hm)
  let z : V ⊕ V → ℝ := Sum.elim
    (fun i ↦ (aβα₀ i)⁻¹ * y (Sum.inr i))
    (fun i ↦ y (Sum.inl i) - ∑ k : V, p₀ i k * ((aβα₀ k)⁻¹ * y (Sum.inr k)))
  have hz_traj :
      prftpsJointTraj G p₀ aβα₀ (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) 1 = y := by
    ext s
    cases s with
    | inl i =>
      simp [z, prftpsJointTraj_one, packDecomp_inl, prftpsAlphaOne_def, smul_eq_mul]
    | inr i =>
      simp [z, prftpsJointTraj_one, packDecomp_inr, prftpsBetaOne_def, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (ha i)]
  intro hzero
  have hev := congrArg (MvPolynomial.eval z) hzero
  rw [eval_prftpsHankelDetPoly, map_zero, prftpsHankel_eq_hankelMatrix_pairOrbit, hz_traj] at hev
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hy).ne_zero hev

/-- **Lebesgue a.e. non-singularity of PrFTPS Hankel matrices**: whenever `∀ i, a_i^{β,α}(0) ≠ 0`,
for Lebesgue-almost every initial substate pair `(x^α(0), x^β(0)) : V ⊕ V → ℝ`, every `m × m`
Hankel matrix (`1 ≤ m ≤ D_j`) at node `j` is invertible. -/
theorem volume_setOf_not_isUnit_prftpsHankel_eq_zero
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (p₀ : Matrix V V ℝ) {aβα₀ : V → ℝ} (ha : ∀ i : V, aβα₀ i ≠ 0) (j : V) :
    volume
      {z : V ⊕ V → ℝ | ∃ m : ℕ, 1 ≤ m ∧ m ≤ prftpsDegree G j ∧
        ¬ IsUnit (prftpsHankel G p₀ aβα₀
          (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) j m)} = 0 := by
  let D := prftpsDegree G j
  have hsub :
      {z : V ⊕ V → ℝ | ∃ m : ℕ, 1 ≤ m ∧ m ≤ D ∧
        ¬ IsUnit (prftpsHankel G p₀ aβα₀
          (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) j m)} =
      ⋃ m ∈ (Finset.Icc 1 D : Set ℕ),
        {z : V ⊕ V → ℝ | MvPolynomial.eval z (prftpsHankelDetPoly G p₀ aβα₀ j m) = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, exists_prop,
      eval_prftpsHankelDetPoly, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    tauto
  rw [hsub]
  refine (MeasureTheory.measure_biUnion_null_iff
    (Finset.finite_toSet (Finset.Icc 1 D)).countable).mpr fun m hm ↦ ?_
  have hm_le : m ≤ D := (Finset.mem_Icc.mp (Finset.mem_coe.mp hm)).2
  exact MvPolynomial.volume_setOfPred_eval_eq_zero (prftpsHankelDetPoly G p₀ aβα₀ j m)
    (prftpsHankelDetPoly_ne_zero hloop hconn ha j hm_le)

/-- **Theorem 1(1)** (`Algorithm 1` finite-time exact average consensus): on a strongly connected
loopless digraph `G`, under admissible step-`0` weights and initial state decomposition, once the
`D_j × D_j` Hankel matrix is full-rank and the monic kernel `β` of the `(D_j + 1) × (D_j + 1)`
Hankel matrix is obtained, `Algorithm 1` recovers `prftpsPairReducedPoly G j`, outputs the exact
network average `|V|⁻¹ • ∑ i, x_i(0)`, and terminates at `r_j(k_{j,t}) = c_j^o` after at least
`2 * D_{max}^* + 2 * D_j + 7` steps with `k_{max} = D_{max} + 2 ≥ D_j + 1`. -/
theorem prftps_exact_average
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {x₀ xα₀ xβ₀ : V → ℝ}
    (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀) (j : V)
    {β : Fin (prftpsDegree G j + 1) → ℝ}
    (hunit : IsUnit (prftpsHankel G p₀ aβα₀ xα₀ xβ₀ j (prftpsDegree G j)))
    (hker : prftpsHankel G p₀ aβα₀ xα₀ xβ₀ j (prftpsDegree G j + 1) *ᵥ β = 0)
    (hmonic : β ⟨prftpsDegree G j, Nat.lt_succ_self _⟩ = 1)
    {k_jt : ℕ} (hterm : stallCounter G j k_jt = stopThreshold G j) :
    let p_hat : ℝ[X] :=
      ∑ k : Fin (prftpsDegree G j + 1), Polynomial.C (β k) * Polynomial.X ^ k.val
    p_hat = prftpsPairReducedPoly G j ∧
      prftpsPolyAvg G p₀ aβα₀ xα₀ xβ₀ j p_hat = ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, x₀ i ∧
      2 * prftpsMaxDegree G + 2 * prftpsDegree G j + 7 ≤ k_jt ∧
      prftpsDegree G j + 1 ≤ (k_jt - 2 * prftpsDegree G j - 2) / 2 - 1 + 2 := by
  intro p_hat
  have hp : p_hat = prftpsPairReducedPoly G j :=
    eq_prftpsPairReducedPoly_of_hankel_ker hloop hconn hunit hker hmonic
  have havg : prftpsPolyAvg G p₀ aβα₀ xα₀ xβ₀ j p_hat =
      ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, x₀ i := by
    rw [hp]
    exact prftpsPolyAvg_eq_average hloop hconn hw hinit j
  obtain ⟨hb1, hb2⟩ := stallCounter_eq_stopThreshold_bounds hconn j hterm
  exact ⟨hp, havg, hb1, hb2⟩

private lemma prftpsJointTraj_linearMap_comp
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (φ : E →ₗ[ℝ] ℝ) (k : ℕ) (s : V ⊕ V) :
    prftpsJointTraj G p₀ aβα₀ (fun i ↦ φ (xα₀ i)) (fun i ↦ φ (xβ₀ i)) k s =
      φ (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ k s) := by
  induction k generalizing s with
  | zero =>
    rw [prftpsJointTraj_zero, prftpsJointTraj_zero]
    cases s <;> simp
  | succ k ih =>
    cases k with
    | zero =>
      rw [prftpsJointTraj_one, prftpsJointTraj_one]
      cases s with
      | inl i =>
        simp [prftpsAlphaOne_def, map_add, map_sum, map_smul, smul_eq_mul]
      | inr i =>
        simp [prftpsBetaOne_def, map_smul, smul_eq_mul]
    | succ k =>
      rw [prftpsJointTraj_succ_succ, prftpsJointTraj_succ_succ,
        Matrix.vecApply_apply, Matrix.vecApply_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, ih t]

private lemma prftpsAlphaTraj_linearMap_comp
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (φ : E →ₗ[ℝ] ℝ) (k : ℕ) (j : V) :
    prftpsAlphaTraj G p₀ aβα₀ (fun i ↦ φ (xα₀ i)) (fun i ↦ φ (xβ₀ i)) k j =
      φ (prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k j) := by
  rw [prftpsAlphaTraj_def, prftpsAlphaTraj_def]
  exact prftpsJointTraj_linearMap_comp G p₀ aβα₀ xα₀ xβ₀ φ k (Sum.inl j)

/-- Polynomial recovery from the denominator trajectory (`Algorithm 1`): when the `D_j × D_j`
Hankel matrix of successive denominator differences `x_{j,2}^α(k + 2) - x_{j,2}^α(k + 1)` is
invertible, the monic kernel vector `β` of the `(D_j + 1) × (D_j + 1)` denominator Hankel matrix
uniquely recovers `prftpsPairReducedPoly G j`. -/
theorem eq_prftpsPairReducedPoly_of_denom_hankel_ker
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {j : V}
    (hunit : IsUnit (NumericalAnalysis.hankelMatrix (prftpsDegree G j)
      (fun k ↦ prftpsDenomAlphaTraj G p₀ aβα₀ (k + 2) j -
        prftpsDenomAlphaTraj G p₀ aβα₀ (k + 1) j)))
    {β : Fin (prftpsDegree G j + 1) → ℝ}
    (hker : NumericalAnalysis.hankelMatrix (prftpsDegree G j + 1)
      (fun k ↦ prftpsDenomAlphaTraj G p₀ aβα₀ (k + 2) j -
        prftpsDenomAlphaTraj G p₀ aβα₀ (k + 1) j) *ᵥ β = 0)
    (hmonic : β ⟨prftpsDegree G j, Nat.lt_succ_self _⟩ = 1) :
    (∑ k : Fin (prftpsDegree G j + 1), Polynomial.C (β k) * Polynomial.X ^ k.val) =
      prftpsPairReducedPoly G j := by
  have h_eq : ∀ m : ℕ,
      NumericalAnalysis.hankelMatrix m
        (fun k ↦ prftpsDenomAlphaTraj G p₀ aβα₀ (k + 2) j -
          prftpsDenomAlphaTraj G p₀ aβα₀ (k + 1) j) =
      prftpsHankel G p₀ aβα₀ (0 : V → ℝ) (fun _ ↦ (2 : ℝ)) j m := by
    intro m
    rw [prftpsHankel_def]
    congr 1
    ext k
    rw [prftpsDiffSeq_def, prftpsDenomAlphaTraj_def, prftpsDenomAlphaTraj_def,
      prftpsDenomJointTraj_def, prftpsAlphaTraj_def, prftpsAlphaTraj_def]
  rw [h_eq] at hunit hker
  exact eq_prftpsPairReducedPoly_of_hankel_ker hloop hconn hunit hker hmonic

/-- Vector-valued **Theorem 1(1)** (`Algorithm 1` on `ℝ^p`): on a strongly connected loopless
digraph `G`, under admissible step-`0` weights and initial state decomposition in
`EuclideanSpace ℝ (Fin p)`, if for some coordinate `r : Fin p` the `D_j × D_j` Hankel matrix of
coordinate `r` is invertible and `β` is the monic kernel of the `(D_j + 1) × (D_j + 1)` Hankel
matrix, then `Algorithm 1` recovers `prftpsPairReducedPoly G j`, outputs
`|V|⁻¹ • ∑ i, x_i(0)`, and terminates at `r_j(k_{j,t}) = c_j^o`. -/
theorem prftps_exact_average_euclidean
    {p : ℕ} {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {x₀ xα₀ xβ₀ : V → EuclideanSpace ℝ (Fin p)}
    (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀) (j : V) (r : Fin p)
    {β : Fin (prftpsDegree G j + 1) → ℝ}
    (hunit : IsUnit (prftpsHankel G p₀ aβα₀ (fun i ↦ xα₀ i r) (fun i ↦ xβ₀ i r)
      j (prftpsDegree G j)))
    (hker : prftpsHankel G p₀ aβα₀ (fun i ↦ xα₀ i r) (fun i ↦ xβ₀ i r)
      j (prftpsDegree G j + 1) *ᵥ β = 0)
    (hmonic : β ⟨prftpsDegree G j, Nat.lt_succ_self _⟩ = 1) :
    let p_hat : ℝ[X] :=
      ∑ k : Fin (prftpsDegree G j + 1), Polynomial.C (β k) * Polynomial.X ^ k.val
    p_hat = prftpsPairReducedPoly G j ∧
      prftpsPolyAvg G p₀ aβα₀ xα₀ xβ₀ j p_hat = ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, x₀ i ∧
      ∃ k_jt : ℕ, stallCounter G j k_jt = stopThreshold G j ∧
        2 * prftpsMaxDegree G + 2 * prftpsDegree G j + 7 ≤ k_jt ∧
        prftpsDegree G j + 1 ≤ (k_jt - 2 * prftpsDegree G j - 2) / 2 - 1 + 2 := by
  intro p_hat
  have hp : p_hat = prftpsPairReducedPoly G j :=
    eq_prftpsPairReducedPoly_of_hankel_ker hloop hconn hunit hker hmonic
  have havg : prftpsPolyAvg G p₀ aβα₀ xα₀ xβ₀ j p_hat =
      ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, x₀ i := by
    rw [hp]
    exact prftpsPolyAvg_eq_average hloop hconn hw hinit j
  exact ⟨hp, havg, exists_stallCounter_eq_stopThreshold hconn j⟩

end HankelAndTheoremOne

end Papers.arxiv_2305_15202
