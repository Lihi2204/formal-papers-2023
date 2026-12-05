module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v1),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.Optimization.Complementarity.Basic
public import Papers.arxiv_2310_07224.Defs

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Order.Prod.Lex.Basic

/-!
# Equivalent Primal, Unsorted, and Sorted Isotonic LCP Formulations for Top-$k$-Sum Projection

Equivalent primal, Rockafellar–Uryasev lifted, unsorted polyhedral, and sorted isotonic LCP
formulations of Euclidean projection onto the top-$k$-sum sublevel set from Section 2 of Jake Roth
and Ying Cui, *On $O(n)$ Algorithms for Projection onto the Top-$k$-sum Constraint*
(`arXiv:2310.07224v1`):

1. **Euclidean rearrangement inequality and order preservation**: inner-product rearrangement bound
   `inner_le_inner_sortedVec` with exact simultaneous-sorting equality characterization
   `inner_eq_inner_sortedVec_iff_exists_perm`, order preservation
   `antitone_projTopKSumBall_of_antitone`, coordinatewise monotonicity
   `projTopKSumBall_ofLp_le_of_le`, and co-sorting permutation existence
   `exists_perm_coSorted_projTopKSumBall`.
2. **Rockafellar–Uryasev lifted quadratic program**: lifted feasibility predicate `IsRUFeasible`,
   projection of the lifted feasible region onto `topKSumBall`, equivalence of lifted quadratic
   minimization with `projTopKSumBall`, and non-uniqueness of the auxiliary variables `(t, z)`.
3. **Unsorted top-$k$ polyhedral formulation**: top-$k$ index-pivot predicate `IsTopKPivotPair`,
   unsorted constraint matrix `unsortedMatrix`, explicit inverse `unsortedMatrixInv`, strict subset
   inclusion into `topKSumBall`, equivalence with `projTopKSumBall` and its KKT LCP when `(κ, p)`
   is a top-$k$ pivot pair of `x₀`, positive definiteness of `B Bᵀ`, and witnesses showing `B Bᵀ`
   fails the $Z$-matrix property.
4. **Sorted isotonic formulation and Stieltjes LCP**: pairwise difference operator `diffMatrix`,
   sorted polyhedral constraint matrix `sortedConstraintMatrix` and feasible cone
   `sortedFeasibleSet`, invertibility of `C`, Stieltjes ($K$-matrix) and off-tridiagonal sparsity
   structure of `C Cᵀ`, and equivalence between the KKT linear complementarity problem and
   `projTopKSumBall` on `sortedVec x₀`.

## Main declarations

- `inner_le_inner_sortedVec`, `inner_eq_inner_sortedVec_iff_exists_perm`,
  `antitone_projTopKSumBall_of_antitone`, `exists_perm_coSorted_projTopKSumBall`,
  `projTopKSumBall_ofLp_le_of_le`.
- `IsRUFeasible`, `mem_topKSumBall_iff_exists_isRUFeasible`, `isMinOn_ruFeasible_iff`,
  `exists_ne_aux_isRUFeasible_projTopKSumBall`.
- `IsTopKPivotPair`, `exists_isTopKPivotPair`, `nonPivotIdx`, `unsortedMatrix`, `unsortedRhs`,
  `unsortedFeasibleSet`, `unsortedMatrixInv`, `unsortedMatrix_mul_unsortedMatrixInv`,
  `unsortedMatrixInv_mul_unsortedMatrix`, `isMinOn_unsortedFeasibleSet_iff`,
  `isLCPSolution_unsortedMatrix_iff`, `exists_not_isZMatrix_unsortedMatrix_mul_transpose_fin3`.
- `diffMatrix`, `antitone_iff_diffMatrix_mulVec_nonneg`, `sortedConstraintMatrix`, `sortedRhs`,
  `sortedFeasibleSet`, `isMinOn_sortedFeasibleSet_iff`, `isUnit_sortedConstraintMatrix`,
  `isStieltjes_sortedConstraintMatrix_mul_transpose`,
  `sortedConstraintMatrix_mul_transpose_eq_zero_of_offTridiag`,
  `isLCPSolution_sortedConstraintMatrix_iff`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v1`):

- Section 2.1, Rockafellar–Uryasev formulation:
  `IsRUFeasible`, `mem_topKSumBall_iff_exists_isRUFeasible`, `isMinOn_ruFeasible_iff`,
  `exists_ne_aux_isRUFeasible_projTopKSumBall`.
- Section 2.1, unsorted top-$k$ formulation (`\label{eq:maxksum_projection_unsorted}`, KKT LCP
  on line 510, and rearrangement inequality
  `(*)`): `inner_le_inner_sortedVec`, `inner_eq_inner_sortedVec_iff_exists_perm`,
  `exists_perm_coSorted_projTopKSumBall`, `antitone_projTopKSumBall_of_antitone`,
  `IsTopKPivotPair`, `unsortedMatrix`, `unsortedFeasibleSet`, `unsortedMatrixInv`,
  `isMinOn_unsortedFeasibleSet_iff`, `isLCPSolution_unsortedMatrix_iff`,
  `posDef_unsortedMatrix_mul_transpose`, `exists_not_isZMatrix_unsortedMatrix_mul_transpose_fin3`.
- Section 2.2, sorted isotonic formulation and KKT LCP:
  `diffMatrix`, `sortedConstraintMatrix`, `sortedRhs`, `sortedFeasibleSet`,
  `isMinOn_sortedFeasibleSet_iff`, `eq_projTopKSumBall_sortedVec_iff_permVec_symm`,
  `isUnit_sortedConstraintMatrix`, `isStieltjes_sortedConstraintMatrix_mul_transpose`,
  `sortedConstraintMatrix_mul_transpose_eq_zero_of_offTridiag`,
  `isLCPSolution_sortedConstraintMatrix_iff`.

## Formalization Notes

- Statement and proof discrepancies in `\label{lem:conjugate_unsorted}` (including the $(k+1)/k$ vs.
  $1$ multiplier in $B^{-1}$ established by `unsortedMatrix_mul_unsortedMatrixInv`):
  see `Papers.arxiv_2310_07224.MoreauDuality`.
- Formalization note on Section 2.2 (`topksum.tex`, line 598): the
  equivalence $\bar{x}_{\pi^{-1}} = \tilde{x}$ between the sorted problem and original projection
  requires $\pi$ to be a sorting permutation of $x^0$ (`permVec π x₀ = sortedVec x₀`) or $\bar{x}$
  to be nonincreasing, as an arbitrary permutation of $\tilde{x}$ need not obey $D \bar{x} \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2310_07224

open Finset Matrix

/-! ### 1. Euclidean rearrangement inequality and order preservation of `projTopKSumBall` -/

section RearrangementAndOrder

variable {n k : ℕ}

private lemma monovary_of_antitone {α β γ : Type*} [LinearOrder α] [Preorder β] [Preorder γ]
    {f : α → β} {g : α → γ} (hf : Antitone f) (hg : Antitone g) : Monovary f g :=
  fun _ _ hij ↦ hf (le_of_not_ge fun hle ↦ hij.not_ge (hg hle))

private lemma isMinOn_dist_iff_of_vi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {z p x : H} (hpS : p ∈ S) (hp_vi : ∀ w ∈ S, inner ℝ (z - p) (w - p) ≤ 0) :
    (x ∈ S ∧ IsMinOn (fun w ↦ ‖w - z‖) S x) ↔ x = p := by
  rw [isMinOn_iff]
  refine ⟨fun ⟨hxS, hmin⟩ ↦ ?_, fun hxp ↦ ?_⟩
  · have hle : ‖z - x‖ ≤ ‖z - p‖ := by rw [norm_sub_rev z x, norm_sub_rev z p]; exact hmin p hpS
    have hvi := hp_vi x hxS
    have hsq_le : ‖z - x‖ ^ 2 ≤ ‖z - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsq : ‖z - x‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * inner ℝ (z - p) (x - p) + ‖x - p‖ ^ 2 := by
      rw [show z - x = (z - p) - (x - p) by abel, norm_sub_sq_real]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (x - p)])
      (norm_nonneg _)))
  · subst hxp; refine ⟨hpS, fun w hw ↦ ?_⟩
    have hvi := hp_vi w hw
    have h1 : ‖z - w‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * inner ℝ (z - x) (w - x) + ‖w - x‖ ^ 2 := by
      rw [show z - w = (z - x) - (w - x) by abel, norm_sub_sq_real]
    have hsq : ‖z - x‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by nlinarith [sq_nonneg ‖w - x‖]
    rw [norm_sub_rev x z, norm_sub_rev w z]
    nlinarith [norm_nonneg (z - x), norm_nonneg (z - w)]

private lemma isMinOn_half_sq_iff_of_vi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {z p x : H} (hpS : p ∈ S)
    (hp_vi : ∀ w ∈ S, inner ℝ (z - p) (w - p) ≤ 0) :
    (x ∈ S ∧ IsMinOn (fun w ↦ (1 / 2 : ℝ) * ‖w - z‖ ^ 2) S x) ↔ x = p := by
  rw [isMinOn_iff]
  refine ⟨fun ⟨hxS, hmin⟩ ↦ ?_, fun hxp ↦ ?_⟩
  · have hle := hmin p hpS
    have hvi := hp_vi x hxS
    have hsq : ‖z - x‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * inner ℝ (z - p) (x - p) + ‖x - p‖ ^ 2 := by
      rw [show z - x = (z - p) - (x - p) by abel, norm_sub_sq_real]
    rw [norm_sub_rev x z, norm_sub_rev p z] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (x - p)])
      (norm_nonneg _)))
  · subst hxp; refine ⟨hpS, fun w hw ↦ ?_⟩
    have hvi := hp_vi w hw
    have h1 : ‖z - w‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * inner ℝ (z - x) (w - x) + ‖w - x‖ ^ 2 := by
      rw [show z - w = (z - x) - (w - x) by abel, norm_sub_sq_real]
    have hsq : ‖z - x‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by nlinarith [sq_nonneg ‖w - x‖]
    rw [norm_sub_rev x z, norm_sub_rev w z]; linarith

private lemma inner_eq_dotProduct_ofLp (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = y.ofLp ⬝ᵥ x.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

/-- Euclidean rearrangement inequality on `EuclideanSpace ℝ (Fin n)`: the inner product of `y` and
`z` is bounded above by the inner product of their nonincreasing rearrangements `sortedVec y` and
`sortedVec z`. -/
theorem inner_le_inner_sortedVec (y z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ y z ≤ inner ℝ (sortedVec y) (sortedVec z) := by
  let πy := Tuple.sortDesc y.ofLp
  let πz := Tuple.sortDesc z.ofLp
  let σ : Equiv.Perm (Fin n) := πy.symm * πz
  have hy_comp : ∀ i : Fin n, (sortedVec y).ofLp (σ i) = y.ofLp (πz i) := fun i ↦ by
    rw [sortedVec_eq_permVec_sortDesc]; simp [σ, πy, Equiv.Perm.mul_apply]
  have hfg : Monovary (sortedVec y).ofLp (sortedVec z).ofLp :=
    monovary_of_antitone (antitone_sortedVec y) (antitone_sortedVec z)
  have hle := hfg.sum_comp_perm_mul_le_sum_mul (σ := σ)
  calc inner ℝ y z = inner ℝ (permVec πz y) (permVec πz z) := (inner_permVec πz y z).symm
    _ = ∑ i : Fin n, (sortedVec y).ofLp (σ i) * (sortedVec z).ofLp i := by
        rw [← sortedVec_eq_permVec_sortDesc]
        simp only [PiLp.inner_apply, permVec_ofLp_apply, RCLike.inner_apply, conj_trivial]
        exact sum_congr rfl fun i _ ↦ by rw [hy_comp i, mul_comm]
    _ ≤ ∑ i : Fin n, (sortedVec y).ofLp i * (sortedVec z).ofLp i := hle
    _ = inner ℝ (sortedVec y) (sortedVec z) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Equality characterization in the Euclidean rearrangement inequality: `inner ℝ y z` equals
`inner ℝ (sortedVec y) (sortedVec z)` if and only if there exists a coordinate permutation `π`
simultaneously sorting both `y` and `z` into nonincreasing order. -/
theorem inner_eq_inner_sortedVec_iff_exists_perm {y z : EuclideanSpace ℝ (Fin n)} :
    inner ℝ y z = inner ℝ (sortedVec y) (sortedVec z) ↔
      ∃ π : Equiv.Perm (Fin n), permVec π y = sortedVec y ∧ permVec π z = sortedVec z := by
  refine ⟨fun heq ↦ ?_, fun ⟨π, hy, hz⟩ ↦ by rw [← hy, ← hz, inner_permVec]⟩
  let lexPair : Fin n → ℝ ×ₗ ℝ := fun i ↦ toLex (z.ofLp i, y.ofLp i)
  let π : Equiv.Perm (Fin n) := Tuple.sortDesc lexPair
  have hlex : Antitone (lexPair ∘ π) := Tuple.antitone_sortDesc lexPair
  have hz_anti : Antitone (permVec π z).ofLp := fun i j hij ↦ by
    rcases Prod.Lex.toLex_le_toLex.mp (hlex hij) with hlt | ⟨heq_z, _⟩
    · exact hlt.le
    · exact heq_z.le
  have hz_sort : permVec π z = sortedVec z :=
    (sortedVec_eq_self_of_antitone hz_anti).symm.trans (sortedVec_permVec π z)
  let πy := Tuple.sortDesc y.ofLp
  let σ : Equiv.Perm (Fin n) := πy.symm * π
  have hy_comp : (sortedVec y).ofLp ∘ σ = (permVec π y).ofLp := by
    ext i
    rw [Function.comp_apply, sortedVec_eq_permVec_sortDesc]
    simp [σ, πy, Equiv.Perm.mul_apply]
  have hsum_eq : ∑ i : Fin n, (sortedVec y).ofLp (σ i) * (sortedVec z).ofLp i =
      ∑ i : Fin n, (sortedVec y).ofLp i * (sortedVec z).ofLp i := by
    have h1 : inner ℝ y z = ∑ i : Fin n, (sortedVec y).ofLp (σ i) * (sortedVec z).ofLp i := by
      calc inner ℝ y z = inner ℝ (permVec π y) (permVec π z) := (inner_permVec π y z).symm
        _ = inner ℝ (permVec π y) (sortedVec z) := by rw [hz_sort]
        _ = ∑ i : Fin n, (sortedVec y).ofLp (σ i) * (sortedVec z).ofLp i := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
            refine sum_congr rfl fun i _ ↦ ?_
            rw [← congrFun hy_comp i, Function.comp_apply, mul_comm]
    have h2 : inner ℝ (sortedVec y) (sortedVec z) =
        ∑ i : Fin n, (sortedVec y).ofLp i * (sortedVec z).ofLp i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hmono : Monovary ((sortedVec y).ofLp ∘ σ) (sortedVec z).ofLp :=
    ((monovary_of_antitone (antitone_sortedVec y)
      (antitone_sortedVec z)).sum_comp_perm_mul_eq_sum_mul_iff (σ := σ)).mp hsum_eq
  rw [hy_comp, ← hz_sort] at hmono
  have hy_anti : Antitone (permVec π y).ofLp := fun i j hij ↦ by
    rcases Prod.Lex.toLex_le_toLex.mp (hlex hij) with hlt | ⟨_, hle_y⟩
    · exact hmono hlt
    · exact hle_y
  exact ⟨π, (sortedVec_eq_self_of_antitone hy_anti).symm.trans (sortedVec_permVec π y), hz_sort⟩

/-- Nonincreasing order preservation of `projTopKSumBall`: if `x₀` has nonincreasing coordinates,
then so does its Euclidean projection onto `topKSumBall n k r`. -/
theorem antitone_projTopKSumBall_of_antitone (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp) :
    Antitone (projTopKSumBall hk hkn r x₀).ofLp := by
  set p := projTopKSumBall hk hkn r x₀
  have hsort_mem : sortedVec p ∈ topKSumBall n k r := by
    rw [mem_topKSumBall_iff, topKSum_sortedVec]; exact topKSum_projTopKSumBall_le hk hkn r x₀
  have hvi := inner_projTopKSumBall_le_zero hk hkn r x₀ hsort_mem
  have hrearr : inner ℝ x₀ p ≤ inner ℝ x₀ (sortedVec p) := by
    simpa [sortedVec_eq_self_of_antitone hx₀] using inner_le_inner_sortedVec x₀ p
  have hnorm_le : ‖x₀ - sortedVec p‖ ^ 2 ≤ ‖x₀ - p‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sortedVec]; linarith
  have hdiff_sq : ‖sortedVec p - p‖ ^ 2 ≤ 0 := by
    rw [show x₀ - sortedVec p = (x₀ - p) - (sortedVec p - p) by abel, norm_sub_sq_real] at hnorm_le
    linarith
  have hp_eq : sortedVec p = p := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (sortedVec p - p)]) (norm_nonneg _)))
  exact hp_eq ▸ antitone_sortedVec p

/-- Nonincreasing rearrangement commutes with `projTopKSumBall`. -/
theorem sortedVec_projTopKSumBall_eq (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    sortedVec (projTopKSumBall hk hkn r x₀) = projTopKSumBall hk hkn r (sortedVec x₀) := by
  let π := Tuple.sortDesc x₀.ofLp
  have hperm : projTopKSumBall hk hkn r (sortedVec x₀) =
      permVec π (projTopKSumBall hk hkn r x₀) := by
    rw [sortedVec_eq_permVec_sortDesc, projTopKSumBall_permVec]
  calc sortedVec (projTopKSumBall hk hkn r x₀)
      = sortedVec (permVec π (projTopKSumBall hk hkn r x₀)) := (sortedVec_permVec π _).symm
    _ = sortedVec (projTopKSumBall hk hkn r (sortedVec x₀)) := by rw [← hperm]
    _ = projTopKSumBall hk hkn r (sortedVec x₀) :=
        sortedVec_eq_self_of_antitone
          (antitone_projTopKSumBall_of_antitone hk hkn r (antitone_sortedVec x₀))

/-- Any permutation `π` that sorts `x₀` into nonincreasing order simultaneously sorts
`projTopKSumBall hk hkn r x₀`. -/
theorem permVec_projTopKSumBall_eq_sortedVec_of_permVec_eq_sortedVec (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : ℝ) {π : Equiv.Perm (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hπ : permVec π x₀ = sortedVec x₀) :
    permVec π (projTopKSumBall hk hkn r x₀) = sortedVec (projTopKSumBall hk hkn r x₀) := by
  rw [← projTopKSumBall_permVec, hπ, sortedVec_projTopKSumBall_eq]

/-- For every `x₀ : EuclideanSpace ℝ (Fin n)`, there exists a permutation simultaneously sorting
`x₀` and `projTopKSumBall hk hkn r x₀` into nonincreasing order. -/
theorem exists_perm_coSorted_projTopKSumBall (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ π : Equiv.Perm (Fin n),
      permVec π x₀ = sortedVec x₀ ∧
        permVec π (projTopKSumBall hk hkn r x₀) = sortedVec (projTopKSumBall hk hkn r x₀) :=
  ⟨Tuple.sortDesc x₀.ofLp, (sortedVec_eq_permVec_sortDesc x₀).symm,
    permVec_projTopKSumBall_eq_sortedVec_of_permVec_eq_sortedVec hk hkn r
      (sortedVec_eq_permVec_sortDesc x₀).symm⟩

/-- Pairwise coordinate ordering is preserved by `projTopKSumBall`: if `x₀.ofLp i ≤ x₀.ofLp j`,
then `(projTopKSumBall hk hkn r x₀).ofLp i ≤ (projTopKSumBall hk hkn r x₀).ofLp j`. -/
theorem projTopKSumBall_ofLp_le_of_le (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {i j : Fin n} (hij : x₀.ofLp i ≤ x₀.ofLp j) :
    (projTopKSumBall hk hkn r x₀).ofLp i ≤ (projTopKSumBall hk hkn r x₀).ofLp j := by
  classical
  rcases eq_or_ne i j with rfl | hne
  · exact le_rfl
  set p := projTopKSumBall hk hkn r x₀
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hvi := inner_projTopKSumBall_le_zero hk hkn r x₀
    (show permVec σ p ∈ topKSumBall n k r by
      rw [mem_topKSumBall_iff, topKSum_permVec]; exact topKSum_projTopKSumBall_le hk hkn r x₀)
  have hsum : inner ℝ (x₀ - p) (permVec σ p - p) =
      (x₀.ofLp i - p.ofLp i) * (p.ofLp j - p.ofLp i) +
        (x₀.ofLp j - p.ofLp j) * (p.ofLp i - p.ofLp j) := by
    rw [PiLp.inner_apply, ← sum_subset (subset_univ ({i, j} : Finset (Fin n)))
      (fun ℓ _ hℓ ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hℓ
        simp [σ, Equiv.swap_apply_of_ne_of_ne hℓ.1 hℓ.2]), sum_pair hne]
    simp [σ]; ring
  rw [hsum] at hvi
  by_contra hgt; push Not at hgt
  have hneg : p.ofLp j - p.ofLp i < 0 := sub_neg.mpr hgt
  have hpos_sq : 0 < (p.ofLp j - p.ofLp i) ^ 2 := sq_pos_of_neg hneg
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hij) hneg.le
  linarith

end RearrangementAndOrder

/-! ### 2. Rockafellar–Uryasev lifted quadratic programming formulation -/

section RockafellarUryasev

variable {n k : ℕ}

/-- Feasibility predicate for the lifted Rockafellar–Uryasev linear constraints associated with
`topKSumBall n k r` on `(x, t, z) : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)`. -/
def IsRUFeasible (k : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  t + (1 / (k : ℝ)) * ∑ i : Fin n, z.ofLp i ≤ r / (k : ℝ) ∧
    (∀ i : Fin n, x.ofLp i - t ≤ z.ofLp i) ∧ ∀ i : Fin n, 0 ≤ z.ofLp i

theorem isRUFeasible_def (k : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsRUFeasible k r x t z ↔
      t + (1 / (k : ℝ)) * ∑ i : Fin n, z.ofLp i ≤ r / (k : ℝ) ∧
        (∀ i : Fin n, x.ofLp i - t ≤ z.ofLp i) ∧ ∀ i : Fin n, 0 ≤ z.ofLp i := Iff.rfl

@[simp, grind =]
theorem isRUFeasible_iff {k : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    IsRUFeasible k r x t z ↔
      t + (1 / (k : ℝ)) * ∑ i : Fin n, z.ofLp i ≤ r / (k : ℝ) ∧
        (∀ i : Fin n, x.ofLp i - t ≤ z.ofLp i) ∧ ∀ i : Fin n, 0 ≤ z.ofLp i := Iff.rfl

/-- For `1 ≤ k` and `k ≤ n`, a vector `x` lies in `topKSumBall n k r` if and only if there exist
auxiliary variables `(t, z)` satisfying `IsRUFeasible k r x t z`. -/
theorem mem_topKSumBall_iff_exists_isRUFeasible (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ topKSumBall n k r ↔
      ∃ (t : ℝ) (z : EuclideanSpace ℝ (Fin n)), IsRUFeasible k r x t z := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [mem_topKSumBall_iff]
  constructor
  · intro hx
    let t := (sortedVec x).ofLp ⟨k - 1, by omega⟩
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ max (x.ofLp i - t) 0
    refine ⟨t, z, ?_, fun i ↦ le_max_left _ _, fun i ↦ le_max_right _ _⟩
    have hsum : (k : ℝ) * t + ∑ i : Fin n, z.ofLp i = topKSum k x :=
      (topKSum_eq_mul_kthSortedVal_add_sum_max hk hkn x).symm
    rw [le_div_iff₀ hk_pos]
    calc (t + 1 / (k : ℝ) * ∑ i : Fin n, z.ofLp i) * (k : ℝ)
        = (k : ℝ) * t + ∑ i : Fin n, z.ofLp i := by field_simp
      _ = topKSum k x := hsum
      _ ≤ r := hx
  · rintro ⟨t, z, hbud, hsub, hnn⟩
    have hmax : ∑ i : Fin n, max (x.ofLp i - t) 0 ≤ ∑ i : Fin n, z.ofLp i :=
      sum_le_sum fun i _ ↦ max_le (hsub i) (hnn i)
    have hbud' : (k : ℝ) * t + ∑ i : Fin n, z.ofLp i ≤ r := by
      have hmul := mul_le_mul_of_nonneg_right hbud hk_pos.le
      have hrew : (t + 1 / (k : ℝ) * ∑ i : Fin n, z.ofLp i) * (k : ℝ) =
          (k : ℝ) * t + ∑ i : Fin n, z.ofLp i := by field_simp
      have hr : r / (k : ℝ) * (k : ℝ) = r := div_mul_cancel₀ r hk_ne
      linarith
    linarith [topKSum_le_mul_add_sum_max hkn x t]

/-- Equivalence between minimizing `(1 / 2) * ‖x - x₀‖ ^ 2` over the lifted Rockafellar–Uryasev
feasible set and `projTopKSumBall hk hkn r x₀`. -/
theorem isMinOn_ruFeasible_iff (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)} :
    (q ∈ {p | IsRUFeasible k r p.1 p.2.1 p.2.2} ∧
        IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * ‖p.1 - x₀‖ ^ 2)
          {p | IsRUFeasible k r p.1 p.2.1 p.2.2} q) ↔
      q.1 = projTopKSumBall hk hkn r x₀ ∧ IsRUFeasible k r q.1 q.2.1 q.2.2 := by
  set p₀ := projTopKSumBall hk hkn r x₀
  rw [isMinOn_iff]
  constructor
  · rintro ⟨hq_feas, hmin⟩
    have hq_mem :=
      (mem_topKSumBall_iff_exists_isRUFeasible hk hkn).mpr ⟨q.2.1, q.2.2, hq_feas⟩
    obtain ⟨t₀, z₀, hp₀_feas⟩ :=
      (mem_topKSumBall_iff_exists_isRUFeasible hk hkn).mp (projTopKSumBall_mem hk hkn r x₀)
    have hle := hmin (p₀, t₀, z₀) hp₀_feas
    have hvi := inner_projTopKSumBall_le_zero hk hkn r x₀ hq_mem
    have hsq : ‖x₀ - q.1‖ ^ 2 =
        ‖x₀ - p₀‖ ^ 2 - 2 * inner ℝ (x₀ - p₀) (q.1 - p₀) + ‖q.1 - p₀‖ ^ 2 := by
      rw [show x₀ - q.1 = (x₀ - p₀) - (q.1 - p₀) by abel, norm_sub_sq_real]
    rw [norm_sub_rev q.1 x₀, norm_sub_rev p₀ x₀] at hle
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (q.1 - p₀)]) (norm_nonneg _))), hq_feas⟩
  · rintro ⟨hq_eq, hq_feas⟩
    refine ⟨hq_feas, fun p' hp' ↦ ?_⟩
    have hnorm := norm_sub_projTopKSumBall_le hk hkn x₀
      ((mem_topKSumBall_iff_exists_isRUFeasible hk hkn).mpr ⟨p'.2.1, p'.2.2, hp'⟩)
    rw [hq_eq, norm_sub_rev p₀ x₀, norm_sub_rev p'.1 x₀]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)

/-- Concrete `Fin 2` witness showing that introducing `(t, z)` destroys uniqueness of optimal
solutions in the Rockafellar–Uryasev QP even when `x₀` is infeasible (`0 < topKSum 1 x₀`):
distinct pairs `(t₁, z₁)` and `(t₂, z₂)` both pair with `projTopKSumBall` to minimize the lifted
objective. -/
theorem exists_ne_aux_isRUFeasible_projTopKSumBall :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (t₁ t₂ : ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin 2)),
      0 < topKSum 1 x₀ ∧ t₁ ≠ t₂ ∧ z₁ ≠ z₂ ∧
        IsRUFeasible 1 0 (projTopKSumBall (le_refl 1) (by decide) 0 x₀) t₁ z₁ ∧
        IsRUFeasible 1 0 (projTopKSumBall (le_refl 1) (by decide) 0 x₀) t₂ z₂ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀_pos : 0 < topKSum 1 x₀ := by
    have hle : (1 : ℝ) ≤ topKSum 1 x₀ := by simpa [x₀] using le_topKSum_one x₀ 0
    linarith
  have hproj : projTopKSumBall (le_refl 1) (by decide) 0 x₀ = WithLp.toLp 2 ![0, -1] := by
    rw [projTopKSumBall_one (by decide) 0 x₀]; ext i; fin_cases i <;> simp [x₀]
  refine ⟨x₀, 0, -1, z₁, z₂, hx₀_pos, by norm_num, ?_, ?_, ?_⟩
  · intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp [z₁, z₂] at h0
  · rw [hproj, isRUFeasible_iff]; refine ⟨by rw [Fin.sum_univ_two]; simp [z₁],
      fun i ↦ by fin_cases i <;> simp [z₁], fun i ↦ by fin_cases i <;> simp [z₁]⟩
  · rw [hproj, isRUFeasible_iff]; refine ⟨by rw [Fin.sum_univ_two]; simp [z₂],
      fun i ↦ by fin_cases i <;> simp [z₂], fun i ↦ by fin_cases i <;> simp [z₂]⟩

end RockafellarUryasev

/-! ### 3. Unsorted top-$k$ polyhedral formulation -/

section UnsortedTopK

variable {n k : ℕ}

/-- A pair `(κ, p)` is a valid top-$k$ index-pivot pair for `(k, x₀)` if `κ` has cardinality `k`,
`p ∈ κ`, `x₀.ofLp p ≤ x₀.ofLp i` for all `i ∈ κ`, and `x₀.ofLp j ≤ x₀.ofLp p` for all `j ∉ κ`. -/
def IsTopKPivotPair (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (κ : Finset (Fin n))
    (p : Fin n) : Prop :=
  κ.card = k ∧ p ∈ κ ∧ (∀ i ∈ κ, x₀.ofLp p ≤ x₀.ofLp i) ∧ ∀ j ∉ κ, x₀.ofLp j ≤ x₀.ofLp p

theorem isTopKPivotPair_def (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (κ : Finset (Fin n))
    (p : Fin n) :
    IsTopKPivotPair k x₀ κ p ↔
      κ.card = k ∧ p ∈ κ ∧ (∀ i ∈ κ, x₀.ofLp p ≤ x₀.ofLp i) ∧ ∀ j ∉ κ, x₀.ofLp j ≤ x₀.ofLp p :=
  Iff.rfl

@[simp, grind =]
theorem isTopKPivotPair_iff {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)}
    {p : Fin n} :
    IsTopKPivotPair k x₀ κ p ↔
      κ.card = k ∧ p ∈ κ ∧ (∀ i ∈ κ, x₀.ofLp p ≤ x₀.ofLp i) ∧ ∀ j ∉ κ, x₀.ofLp j ≤ x₀.ofLp p :=
  Iff.rfl

/-- At any valid top-$k$ index-pivot pair `(κ, p)` of `x₀` (`1 ≤ k`, `k ≤ n`), `x₀.ofLp p` equals
`kthSortedVal k hk hkn x₀`. -/
theorem IsTopKPivotPair.ofLp_eq_kthSortedVal (hk : 1 ≤ k) (hkn : k ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (h : IsTopKPivotPair k x₀ κ p) :
    x₀.ofLp p = kthSortedVal k hk hkn x₀ := by
  rcases h with ⟨hcard, hp_mem, hge, hle⟩
  rw [kthSortedVal_def]
  let π := Tuple.sortDesc x₀.ofLp
  set idx : Fin n := ⟨k - 1, by omega⟩
  have hidx : idx.1 = k - 1 := rfl
  have hsort : ∀ i : Fin n, (sortedVec x₀).ofLp i = x₀.ofLp (π i) := fun i ↦ by
    rw [sortedVec_eq_permVec_sortDesc]; rfl
  refine le_antisymm ?_ ?_
  · by_contra hgt; push Not at hgt
    let S : Finset (Fin n) := κ.map π.symm.toEmbedding
    have hScard : S.card = k := by rw [card_map, hcard]
    have hsub : S ⊆ alphaIdx n (k - 1) := fun i hi ↦ by
      rcases mem_map.mp hi with ⟨j, hj, rfl⟩
      simp only [Equiv.coe_toEmbedding]
      have hge_j : x₀.ofLp p ≤ (sortedVec x₀).ofLp (π.symm j) := by
        rw [hsort, Equiv.apply_symm_apply]; exact hge j hj
      rw [mem_alphaIdx_iff]; by_contra hnot
      linarith [antitone_sortedVec x₀ (Fin.le_def.mpr (by omega) : idx ≤ π.symm j)]
    have hle_card := (card_le_card hsub).trans_eq (card_alphaIdx (by omega)); omega
  · by_contra hlt; push Not at hlt
    let T : Finset (Fin n) := (alphaIdx n k).map π.toEmbedding
    have hTcard : T.card = k := by rw [card_map, card_alphaIdx hkn]
    have hsub : T ⊆ κ.erase p := fun j hj ↦ by
      rcases mem_map.mp hj with ⟨i, hi, rfl⟩
      simp only [Equiv.coe_toEmbedding]
      have hi_lt : i.1 < k := mem_alphaIdx_iff.mp hi
      have hlt_j : x₀.ofLp p < x₀.ofLp (π i) := by
        linarith [antitone_sortedVec x₀ (Fin.le_def.mpr (by omega) : i ≤ idx), hsort i]
      rw [mem_erase]
      refine ⟨fun heq ↦ (ne_of_gt hlt_j) (congrArg x₀.ofLp heq), ?_⟩
      by_contra hnot; linarith [hle (π i) hnot]
    have hle_card := (card_le_card hsub).trans_eq (by rw [card_erase_of_mem hp_mem, hcard]); omega

/-- For `1 ≤ k` and `k ≤ n`, every vector `x₀ : EuclideanSpace ℝ (Fin n)` admits a top-$k$
index-pivot pair `(κ, p)`. -/
theorem exists_isTopKPivotPair (hk : 1 ≤ k) (hkn : k ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ (κ : Finset (Fin n)) (p : Fin n), IsTopKPivotPair k x₀ κ p := by
  let π := Tuple.sortDesc x₀.ofLp
  set idx : Fin n := ⟨k - 1, by omega⟩
  have hidx : idx.1 = k - 1 := rfl
  let κ : Finset (Fin n) := (alphaIdx n k).map π.toEmbedding
  have hsort : ∀ i : Fin n, x₀.ofLp (π i) = (sortedVec x₀).ofLp i := fun i ↦ by
    rw [sortedVec_eq_permVec_sortDesc]; rfl
  refine ⟨κ, π idx, by rw [card_map, card_alphaIdx hkn],
    mem_map_of_mem _ (mem_alphaIdx_iff.mpr (by omega)), ?_, ?_⟩
  · intro j hj; rcases mem_map.mp hj with ⟨i, hi, rfl⟩
    simp only [Equiv.coe_toEmbedding]; have hi_lt : i.1 < k := mem_alphaIdx_iff.mp hi
    rw [hsort idx, hsort i]; exact antitone_sortedVec x₀ (Fin.le_def.mpr (by omega))
  · intro j hj
    have hnot : π.symm j ∉ alphaIdx n k := fun hmem ↦
      hj (by simpa [κ] using mem_map_of_mem π.toEmbedding hmem)
    rw [mem_alphaIdx_iff, not_lt] at hnot
    have hj_eq : x₀.ofLp j = (sortedVec x₀).ofLp (π.symm j) := by
      rw [← hsort (π.symm j), Equiv.apply_symm_apply]
    rw [hj_eq, hsort idx]; exact antitone_sortedVec x₀ (Fin.le_def.mpr (by omega))

/-- Order-preserving enumeration of `Fin n \ {p}` indexed by `Fin (n - 1)`, coinciding with
`p.succAbove` whenever `n = m + 1`. -/
def nonPivotIdx (p : Fin n) (i : Fin (n - 1)) : Fin n :=
  if i.1 < p.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

theorem nonPivotIdx_def (p : Fin n) (i : Fin (n - 1)) :
    nonPivotIdx p i = if i.1 < p.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem nonPivotIdx_val (p : Fin n) (i : Fin (n - 1)) :
    (nonPivotIdx p i).1 = if i.1 < p.1 then i.1 else i.1 + 1 := by
  rw [nonPivotIdx_def]; split_ifs <;> rfl

@[simp]
theorem nonPivotIdx_succ {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    nonPivotIdx p i = p.succAbove i := by
  rcases lt_or_ge i.castSucc p with h | h
  · rw [Fin.succAbove_of_castSucc_lt p i h]
    ext; rw [nonPivotIdx_val, ite_eq_left (by simpa [Fin.lt_def] using h), Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc p i h]
    ext; rw [nonPivotIdx_val, ite_eq_right (by simpa [Fin.le_def] using h), Fin.val_succ]

theorem nonPivotIdx_ne_self (p : Fin n) (i : Fin (n - 1)) : nonPivotIdx p i ≠ p := by
  intro h; have hv := congrArg Fin.val h; rw [nonPivotIdx_val] at hv; split_ifs at hv <;> omega

theorem nonPivotIdx_injective (p : Fin n) : Function.Injective (nonPivotIdx p) := by
  intro i₁ i₂ h; have hv := congrArg Fin.val h; rw [nonPivotIdx_val, nonPivotIdx_val] at hv
  ext; split_ifs at hv <;> omega

theorem exists_nonPivotIdx_eq {p q : Fin n} (hq : q ≠ p) :
    ∃ i : Fin (n - 1), nonPivotIdx p i = q := by
  have hval : q.1 ≠ p.1 := Fin.val_ne_of_ne hq
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact ⟨⟨q.1, by omega⟩, by ext; simp [hlt]⟩
  · set m : Fin (n - 1) := ⟨q.1 - 1, by omega⟩
    have hm : m.1 = q.1 - 1 := rfl
    exact ⟨m, by ext; rw [nonPivotIdx_val, ite_eq_right (by omega : ¬ m.1 < p.1)]; omega⟩

/-- The `n × n` unsorted constraint matrix `B` associated with an index set `κ` and pivot `p`:
row `0` is the indicator of `κ`, and for `0 < i.1` with `q = nonPivotIdx p ⟨i.1 - 1, _⟩`, row `i`
encodes `x_p - x_q ≤ 0` when `q ∈ κ` and `x_q - x_p ≤ 0` when `q ∉ κ`. -/
def unsortedMatrix (κ : Finset (Fin n)) (p : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if h : i.1 = 0 then
      if j ∈ κ then 1 else 0
    else
      let q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
      if q ∈ κ then (if j = p then 1 else 0) - (if j = q then 1 else 0)
      else (if j = q then 1 else 0) - (if j = p then 1 else 0)

theorem unsortedMatrix_def (κ : Finset (Fin n)) (p : Fin n) :
    unsortedMatrix κ p = fun i j ↦
      if h : i.1 = 0 then
        if j ∈ κ then 1 else 0
      else
        let q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
        if q ∈ κ then (if j = p then 1 else 0) - (if j = q then 1 else 0)
        else (if j = q then 1 else 0) - (if j = p then 1 else 0) := rfl

@[simp, grind =]
theorem unsortedMatrix_apply (κ : Finset (Fin n)) (p : Fin n) (i j : Fin n) :
    unsortedMatrix κ p i j =
      if h : i.1 = 0 then
        if j ∈ κ then 1 else 0
      else
        let q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
        if q ∈ κ then (if j = p then 1 else 0) - (if j = q then 1 else 0)
        else (if j = q then 1 else 0) - (if j = p then 1 else 0) := rfl

/-- Right-hand side vector `(r, 0, ..., 0)` for the unsorted polyhedral formulation. -/
def unsortedRhs (n : ℕ) (r : ℝ) : Fin n → ℝ := fun i ↦ if i.1 = 0 then r else 0

theorem unsortedRhs_def (n : ℕ) (r : ℝ) :
    unsortedRhs n r = fun i ↦ if i.1 = 0 then r else 0 := rfl

@[simp, grind =]
theorem unsortedRhs_apply (n : ℕ) (r : ℝ) (i : Fin n) :
    unsortedRhs n r i = if i.1 = 0 then r else 0 := rfl

/-- Polyhedral feasible region `{x ∈ ℝ^n | ∑_{i ∈ κ} x_i ≤ r, ∀ i ∈ κ, x_p ≤ x_i, ∀ j ∉ κ,
x_j ≤ x_p}` of the unsorted top-$k$ formulation. -/
def unsortedFeasibleSet (κ : Finset (Fin n)) (p : Fin n) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∑ i ∈ κ, x.ofLp i ≤ r) ∧
    (∀ i ∈ κ, x.ofLp p ≤ x.ofLp i) ∧ ∀ j ∉ κ, x.ofLp j ≤ x.ofLp p}

theorem unsortedFeasibleSet_def (κ : Finset (Fin n)) (p : Fin n) (r : ℝ) :
    unsortedFeasibleSet κ p r =
      {x | (∑ i ∈ κ, x.ofLp i ≤ r) ∧
        (∀ i ∈ κ, x.ofLp p ≤ x.ofLp i) ∧ ∀ j ∉ κ, x.ofLp j ≤ x.ofLp p} := rfl

@[simp, grind =]
theorem mem_unsortedFeasibleSet_iff {κ : Finset (Fin n)} {p : Fin n} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unsortedFeasibleSet κ p r ↔
      (∑ i ∈ κ, x.ofLp i ≤ r) ∧
        (∀ i ∈ κ, x.ofLp p ≤ x.ofLp i) ∧ ∀ j ∉ κ, x.ofLp j ≤ x.ofLp p := Iff.rfl

private lemma unsortedMatrix_mulVec_zero (κ : Finset (Fin n)) (p : Fin n) (v : Fin n → ℝ)
    {i : Fin n} (hi : i.1 = 0) :
    (unsortedMatrix κ p *ᵥ v) i = ∑ j ∈ κ, v j := by
  simp only [mulVec, dotProduct, unsortedMatrix_apply, hi, ↓reduceDIte, ite_mul, one_mul, zero_mul,
    sum_ite_mem, univ_inter]

private lemma unsortedMatrix_mulVec_pos (κ : Finset (Fin n)) (p : Fin n) (v : Fin n → ℝ)
    {i : Fin n} (hi : i.1 ≠ 0) :
    (unsortedMatrix κ p *ᵥ v) i =
      let q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
      if q ∈ κ then v p - v q else v q - v p := by
  simp only [mulVec, dotProduct, unsortedMatrix_apply, hi, ↓reduceDIte]
  set q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
  split_ifs <;> simp [sub_mul]

/-- Matrix-inequality characterization `unsortedMatrix κ p *ᵥ x.ofLp ≤ unsortedRhs n r` of
`unsortedFeasibleSet κ p r`. -/
theorem mem_unsortedFeasibleSet_iff_mulVec_le {κ : Finset (Fin n)} {p : Fin n} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unsortedFeasibleSet κ p r ↔
      unsortedMatrix κ p *ᵥ x.ofLp ≤ unsortedRhs n r := by
  rw [mem_unsortedFeasibleSet_iff]
  constructor
  · rintro ⟨hsum, hge, hle⟩ i
    by_cases hi : i.1 = 0
    · rw [unsortedMatrix_mulVec_zero κ p x.ofLp hi, unsortedRhs_apply, ite_eq_left hi]; exact hsum
    · rw [unsortedMatrix_mulVec_pos κ p x.ofLp hi, unsortedRhs_apply, ite_eq_right hi]; dsimp only
      set q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
      split_ifs with hq <;> [linarith [hge q hq]; linarith [hle q hq]]
  · intro hmv
    have h0 := hmv ⟨0, p.pos⟩
    rw [unsortedMatrix_mulVec_zero κ p x.ofLp rfl, unsortedRhs_apply, ite_eq_left rfl] at h0
    refine ⟨h0, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rcases eq_or_ne q p with rfl | hne
      · exact le_rfl
      · obtain ⟨m, hm⟩ := exists_nonPivotIdx_eq hne
        set row : Fin n := ⟨m.1 + 1, by omega⟩
        have hrow_ne : row.1 ≠ 0 := by simp [row]
        have hrow := hmv row
        rw [unsortedMatrix_mulVec_pos κ p x.ofLp hrow_ne, unsortedRhs_apply,
          ite_eq_right hrow_ne] at hrow
        have hidx : (⟨row.1 - 1, by omega⟩ : Fin (n - 1)) = m := by ext; simp [row]
        rw [hidx, hm, ite_eq_left hq] at hrow; linarith
    · rcases eq_or_ne q p with rfl | hne
      · exact le_rfl
      · obtain ⟨m, hm⟩ := exists_nonPivotIdx_eq hne
        set row : Fin n := ⟨m.1 + 1, by omega⟩
        have hrow_ne : row.1 ≠ 0 := by simp [row]
        have hrow := hmv row
        rw [unsortedMatrix_mulVec_pos κ p x.ofLp hrow_ne, unsortedRhs_apply,
          ite_eq_right hrow_ne] at hrow
        have hidx : (⟨row.1 - 1, by omega⟩ : Fin (n - 1)) = m := by ext; simp [row]
        rw [hidx, hm, ite_eq_right hq] at hrow; linarith

/-- Whenever `κ.card = k`, `unsortedFeasibleSet κ p r` is contained in `topKSumBall n k r`. -/
theorem unsortedFeasibleSet_subset_topKSumBall {κ : Finset (Fin n)} (hcard : κ.card = k)
    (p : Fin n) (r : ℝ) :
    unsortedFeasibleSet κ p r ⊆ topKSumBall n k r := by
  intro x hx
  rcases mem_unsortedFeasibleSet_iff.mp hx with ⟨hsum, hge, hle⟩
  have hkn : k ≤ n := hcard ▸ (card_le_univ κ).trans_eq (card_fin n)
  rw [mem_topKSumBall_iff]
  have hub := topKSum_le_mul_add_sum_max hkn x (x.ofLp p)
  have hmax : ∑ i : Fin n, max (x.ofLp i - x.ofLp p) 0 =
      ∑ i ∈ κ, (x.ofLp i - x.ofLp p) := by
    rw [← sum_subset (subset_univ κ)]
    · exact sum_congr rfl fun i hi ↦ max_eq_left (sub_nonneg.mpr (hge i hi))
    · intro j _ hj; exact max_eq_right (sub_nonpos.mpr (hle j hj))
  have hsub : ∑ i ∈ κ, (x.ofLp i - x.ofLp p) = (∑ i ∈ κ, x.ofLp i) - (k : ℝ) * x.ofLp p := by
    rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]
  linarith

/-- Concrete `Fin 2` witness showing that `unsortedFeasibleSet κ p r` is in general a strict subset
of `topKSumBall n k r`. -/
theorem exists_unsortedFeasibleSet_ssubset_topKSumBall_fin2 :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (κ : Finset (Fin 2)) (p : Fin 2),
      IsTopKPivotPair 1 x₀ κ p ∧ unsortedFeasibleSet κ p 1 ⊂ topKSumBall 2 1 1 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨x₀, {0}, 0, ?_, unsortedFeasibleSet_subset_topKSumBall (by decide) 0 1, fun hsub ↦ ?_⟩
  · rw [isTopKPivotPair_iff]
    refine ⟨by decide, by decide, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> simp_all [x₀]
    · fin_cases j <;> simp_all [x₀]
  · have hy_ball : y ∈ topKSumBall 2 1 1 := by
      rw [mem_topKSumBall_iff]; obtain ⟨i, hi⟩ := exists_eq_topKSum_one (by decide) y
      rw [← hi]; fin_cases i <;> simp [y]
    have hbad := (mem_unsortedFeasibleSet_iff.mp (hsub hy_ball)).2.2 1 (by decide)
    norm_num [y] at hbad

/-- Explicit inverse matrix of `unsortedMatrix κ p`: column `0` is `(1 / κ.card) • 1`, and for
`0 < j.1` with `q = nonPivotIdx p ⟨j.1 - 1, _⟩`, column `j` is `(1 / κ.card) • 1 - e_q` if `q ∈ κ`
and `e_q` if `q ∉ κ`. -/
noncomputable def unsortedMatrixInv (κ : Finset (Fin n)) (p : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if h : j.1 = 0 then 1 / (κ.card : ℝ)
    else
      let q := nonPivotIdx p ⟨j.1 - 1, by omega⟩
      if q ∈ κ then 1 / (κ.card : ℝ) - if i = q then 1 else 0
      else if i = q then 1 else 0

theorem unsortedMatrixInv_def (κ : Finset (Fin n)) (p : Fin n) :
    unsortedMatrixInv κ p = fun i j ↦
      if h : j.1 = 0 then 1 / (κ.card : ℝ)
      else
        let q := nonPivotIdx p ⟨j.1 - 1, by omega⟩
        if q ∈ κ then 1 / (κ.card : ℝ) - if i = q then 1 else 0
        else if i = q then 1 else 0 := rfl

@[simp, grind =]
theorem unsortedMatrixInv_apply (κ : Finset (Fin n)) (p : Fin n) (i j : Fin n) :
    unsortedMatrixInv κ p i j =
      if h : j.1 = 0 then 1 / (κ.card : ℝ)
      else
        let q := nonPivotIdx p ⟨j.1 - 1, by omega⟩
        if q ∈ κ then 1 / (κ.card : ℝ) - if i = q then 1 else 0
        else if i = q then 1 else 0 := rfl

/-- Right-inverse identity `unsortedMatrix κ p * unsortedMatrixInv κ p = 1` whenever `p ∈ κ`. -/
theorem unsortedMatrix_mul_unsortedMatrixInv {κ : Finset (Fin n)} {p : Fin n} (hp : p ∈ κ) :
    unsortedMatrix κ p * unsortedMatrixInv κ p = 1 := by
  have hk_ne : (κ.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨p, hp⟩)).ne'
  have hdiff : ∀ (a b : Fin n) (w : Fin n → ℝ),
      (∑ ℓ : Fin n, ((if ℓ = a then (1 : ℝ) else 0) - if ℓ = b then 1 else 0) * w ℓ) =
        w a - w b := fun a b w ↦ by simp [sub_mul]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.1 = 0
  · simp only [unsortedMatrix_apply, hi, ↓reduceDIte, ite_mul, one_mul, zero_mul, sum_ite_mem,
      univ_inter]
    by_cases hj : j.1 = 0
    · simp only [unsortedMatrixInv_apply, hj, ↓reduceDIte, Fin.ext (hi.trans hj.symm), ↓reduceIte,
        sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel hk_ne
    · simp only [unsortedMatrixInv_apply, hj, ↓reduceDIte,
        show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]
      set q' := nonPivotIdx p ⟨j.1 - 1, by omega⟩
      split_ifs with hq'
      · rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one_div_cancel hk_ne, sum_ite_eq',
          ite_eq_left hq', sub_self]
      · rw [sum_ite_eq', ite_eq_right hq']
  · simp only [unsortedMatrix_apply, hi, ↓reduceDIte]
    set q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
    have hpq : p ≠ q := (nonPivotIdx_ne_self p _).symm
    by_cases hj : j.1 = 0
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [ite_eq_right hij]
      by_cases hq : q ∈ κ
      · simp only [hq, ↓reduceIte]; rw [hdiff p q fun ℓ ↦ unsortedMatrixInv κ p ℓ j]; simp [hj]
      · simp only [hq, ↓reduceIte]; rw [hdiff q p fun ℓ ↦ unsortedMatrixInv κ p ℓ j]; simp [hj]
    · set q' := nonPivotIdx p ⟨j.1 - 1, by omega⟩
      have hpq' : p ≠ q' := (nonPivotIdx_ne_self p _).symm
      have hqq'_iff : q = q' ↔ i = j := ⟨fun hqq' ↦ by
        have hmv := congrArg Fin.val (nonPivotIdx_injective p hqq')
        dsimp only at hmv; ext; omega, fun h ↦ by subst h; rfl⟩
      have hval_inv : ∀ a : Fin n, unsortedMatrixInv κ p a j =
          if q' ∈ κ then 1 / (κ.card : ℝ) - (if a = q' then 1 else 0)
          else if a = q' then 1 else 0 := fun a ↦ by rw [unsortedMatrixInv_apply, dite_eq_right hj]
      by_cases hq : q ∈ κ <;> by_cases hq' : q' ∈ κ
      · simp only [hq, ↓reduceIte]; rw [hdiff p q fun ℓ ↦ unsortedMatrixInv κ p ℓ j,
          hval_inv p, hval_inv q]; simp only [hq', ↓reduceIte, hpq', hqq'_iff]; ring
      · have hij : i ≠ j := fun h ↦ hq' (hqq'_iff.mpr h ▸ hq)
        have hne_qq' : q ≠ q' := fun h ↦ hq' (h ▸ hq)
        simp only [hq, ↓reduceIte, hij]; rw [hdiff p q fun ℓ ↦ unsortedMatrixInv κ p ℓ j,
          hval_inv p, hval_inv q]; simp [hq', hpq', hne_qq']
      · have hij : i ≠ j := fun h ↦ hq ((hqq'_iff.mpr h).symm ▸ hq')
        have hne_qq' : q ≠ q' := fun h ↦ hq (h.symm ▸ hq')
        simp only [hq, ↓reduceIte, hij]; rw [hdiff q p fun ℓ ↦ unsortedMatrixInv κ p ℓ j,
          hval_inv q, hval_inv p]; simp [hq', hpq', hne_qq']
      · simp only [hq, ↓reduceIte]; rw [hdiff q p fun ℓ ↦ unsortedMatrixInv κ p ℓ j,
          hval_inv q, hval_inv p]; simp only [hq', ↓reduceIte, hpq', hqq'_iff, sub_zero]

/-- Left-inverse identity `unsortedMatrixInv κ p * unsortedMatrix κ p = 1` whenever `p ∈ κ`. -/
theorem unsortedMatrixInv_mul_unsortedMatrix {κ : Finset (Fin n)} {p : Fin n} (hp : p ∈ κ) :
    unsortedMatrixInv κ p * unsortedMatrix κ p = 1 :=
  mul_eq_one_comm.mp (unsortedMatrix_mul_unsortedMatrixInv hp)

/-- Nonsingular inverse formula `(unsortedMatrix κ p)⁻¹ = unsortedMatrixInv κ p` whenever `p ∈ κ`.
-/
theorem inv_unsortedMatrix {κ : Finset (Fin n)} {p : Fin n} (hp : p ∈ κ) :
    (unsortedMatrix κ p)⁻¹ = unsortedMatrixInv κ p :=
  inv_eq_right_inv (unsortedMatrix_mul_unsortedMatrixInv hp)

/-- `unsortedMatrix κ p` is a unit in `Matrix (Fin n) (Fin n) ℝ` whenever `p ∈ κ`. -/
theorem isUnit_unsortedMatrix {κ : Finset (Fin n)} {p : Fin n} (hp : p ∈ κ) :
    IsUnit (unsortedMatrix κ p) :=
  isUnit_iff_exists_inv.mpr ⟨unsortedMatrixInv κ p, unsortedMatrix_mul_unsortedMatrixInv hp⟩

private lemma posDef_mul_transpose_of_isUnit {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    (A * Aᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose], fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [show x ⬝ᵥ (A * Aᵀ) *ᵥ x = (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]]
  have hAT : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hv : Aᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (Matrix.mulVec_injective_iff_isUnit.mpr hAT
    (h0.trans (Matrix.mulVec_zero Aᵀ).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (single_le_sum (fun j _ ↦ mul_self_nonneg ((Aᵀ *ᵥ x) j)) (mem_univ i))

/-- The Gram matrix `unsortedMatrix κ p * (unsortedMatrix κ p)ᵀ` is positive definite whenever
`p ∈ κ`. -/
theorem posDef_unsortedMatrix_mul_transpose {κ : Finset (Fin n)} {p : Fin n} (hp : p ∈ κ) :
    (unsortedMatrix κ p * (unsortedMatrix κ p)ᵀ).PosDef :=
  posDef_mul_transpose_of_isUnit (isUnit_unsortedMatrix hp)

private lemma isClosed_mulVec_le {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b} =
      ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin n) | (A *ᵥ x.ofLp) i ≤ b i} by
    ext x; simp [Pi.le_def]]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  simp only [mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (EuclideanSpace.proj j).continuous

private lemma convex_mulVec_le {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b} := by
  intro x hx y hy a c ha hc hac i
  have hlin : (A *ᵥ (a • x + c • y).ofLp) i = a * (A *ᵥ x.ofLp) i + c * (A *ᵥ y.ofLp) i := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_add, mulVec_smul, mulVec_smul]
    rfl
  rw [hlin]
  calc a * (A *ᵥ x.ofLp) i + c * (A *ᵥ y.ofLp) i
      ≤ a * b i + c * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = b i := by rw [← add_mul, hac, one_mul]

/-- `unsortedFeasibleSet κ p r` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_unsortedFeasibleSet (κ : Finset (Fin n)) (p : Fin n) (r : ℝ) :
    IsClosed (unsortedFeasibleSet κ p r) := by
  rw [show unsortedFeasibleSet κ p r =
      {x : EuclideanSpace ℝ (Fin n) | unsortedMatrix κ p *ᵥ x.ofLp ≤ unsortedRhs n r} by
    ext x; exact mem_unsortedFeasibleSet_iff_mulVec_le]
  exact isClosed_mulVec_le _ _

/-- `unsortedFeasibleSet κ p r` is complete in `EuclideanSpace ℝ (Fin n)`. -/
theorem isComplete_unsortedFeasibleSet (κ : Finset (Fin n)) (p : Fin n) (r : ℝ) :
    IsComplete (unsortedFeasibleSet κ p r) :=
  (isClosed_unsortedFeasibleSet κ p r).isComplete

/-- `unsortedFeasibleSet κ p r` is convex over `ℝ`. -/
theorem convex_unsortedFeasibleSet (κ : Finset (Fin n)) (p : Fin n) (r : ℝ) :
    Convex ℝ (unsortedFeasibleSet κ p r) := by
  rw [show unsortedFeasibleSet κ p r =
      {x : EuclideanSpace ℝ (Fin n) | unsortedMatrix κ p *ᵥ x.ofLp ≤ unsortedRhs n r} by
    ext x; exact mem_unsortedFeasibleSet_iff_mulVec_le]
  exact convex_mulVec_le _ _

/-- Whenever `p ∈ κ`, `unsortedFeasibleSet κ p r` is nonempty, witnessed by
`(r / κ.card) • onesVec n`. -/
theorem nonempty_unsortedFeasibleSet {κ : Finset (Fin n)} {p : Fin n} (hp : p ∈ κ) (r : ℝ) :
    (unsortedFeasibleSet κ p r).Nonempty := by
  have hk_ne : (κ.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨p, hp⟩)).ne'
  refine ⟨(r / (κ.card : ℝ)) • onesVec n, ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  simp only [WithLp.ofLp_smul, Pi.smul_apply, onesVec_ofLp_apply, smul_eq_mul, mul_one, sum_const,
    nsmul_eq_mul, mul_div_cancel₀ r hk_ne, le_rfl]

/-- When `(κ, p)` is a valid top-$k$ index-pivot pair of `x₀`, `projTopKSumBall hk hkn r x₀`
belongs to `unsortedFeasibleSet κ p r`. -/
theorem projTopKSumBall_mem_unsortedFeasibleSet (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k x₀ κ p) :
    projTopKSumBall hk hkn r x₀ ∈ unsortedFeasibleSet κ p r := by
  rcases hκp with ⟨hcard, _, hge, hle⟩
  exact ⟨(sum_finset_le_topKSum hcard _).trans (topKSum_projTopKSumBall_le hk hkn r x₀),
    fun i hi ↦ projTopKSumBall_ofLp_le_of_le hk hkn r (hge i hi),
    fun j hj ↦ projTopKSumBall_ofLp_le_of_le hk hkn r (hle j hj)⟩

/-- Equivalence of Hilbert projections: when `IsTopKPivotPair k x₀ κ p` holds, the Euclidean
projection of `x₀` onto `unsortedFeasibleSet κ p r` coincides with `projTopKSumBall hk hkn r x₀`. -/
theorem hilbertProjection_unsortedFeasibleSet_eq (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k x₀ κ p) :
    GameTheory.hilbertProjection (unsortedFeasibleSet κ p r)
        (nonempty_unsortedFeasibleSet hκp.2.1 r) (isComplete_unsortedFeasibleSet κ p r)
        (convex_unsortedFeasibleSet κ p r) x₀ =
      projTopKSumBall hk hkn r x₀ := by
  symm; rw [GameTheory.eq_hilbertProjection_iff]
  exact ⟨projTopKSumBall_mem_unsortedFeasibleSet hk hkn r hκp, fun y hy ↦
    inner_projTopKSumBall_le_zero hk hkn r x₀ (unsortedFeasibleSet_subset_topKSumBall hκp.1 p r hy)⟩

/-- Unsorted top-$k$ QP equivalence: when `IsTopKPivotPair k x₀ κ p` holds, `x` minimizes
`(1 / 2) * ‖x - x₀‖ ^ 2` over `unsortedFeasibleSet κ p r` if and only if
`x = projTopKSumBall hk hkn r x₀`. -/
theorem isMinOn_unsortedFeasibleSet_iff (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ x : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k x₀ κ p) :
    (x ∈ unsortedFeasibleSet κ p r ∧
        IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2)
          (unsortedFeasibleSet κ p r) x) ↔
      x = projTopKSumBall hk hkn r x₀ :=
  isMinOn_half_sq_iff_of_vi (projTopKSumBall_mem_unsortedFeasibleSet hk hkn r hκp)
    fun _ hy ↦ inner_projTopKSumBall_le_zero hk hkn r x₀
      (unsortedFeasibleSet_subset_topKSumBall hκp.1 p r hy)

/-- General KKT linear complementarity equivalence for Euclidean projection onto a polyhedron
`{y | A *ᵥ y.ofLp ≤ b}` with invertible constraint matrix `A`. -/
theorem isLCPSolution_mul_transpose_iff_of_vi {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {b : Fin n → ℝ} {s₀ xbar : EuclideanSpace ℝ (Fin n)}
    (hxbar_le : A *ᵥ xbar.ofLp ≤ b)
    (hvi_all : ∀ y : EuclideanSpace ℝ (Fin n), A *ᵥ y.ofLp ≤ b → inner ℝ (s₀ - xbar) (y - xbar) ≤ 0)
    (z : Fin n → ℝ) :
    Complementarity.IsLCPSolution (A * Aᵀ) (b - A *ᵥ s₀.ofLp) z ↔
      s₀.ofLp - Aᵀ *ᵥ z = xbar.ofLp := by
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hres : ∀ w : Fin n → ℝ,
      (A * Aᵀ) *ᵥ w + (b - A *ᵥ s₀.ofLp) = b - A *ᵥ (s₀.ofLp - Aᵀ *ᵥ w) := fun w ↦ by
    ext i; rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
      Pi.sub_apply]; ring
  rw [Complementarity.isLCPSolution_iff_dotProduct_eq_zero, hres z]
  constructor
  · rintro ⟨hz, hfeas, hdot⟩
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (s₀.ofLp - Aᵀ *ᵥ z)
    have hvi := hvi_all x fun i ↦ by
      have hi := hfeas i; simp only [Pi.sub_apply, x] at hi ⊢; linarith
    have hvi' : inner ℝ (s₀ - x) (xbar - x) ≤ 0 := by
      have h1 : inner ℝ (s₀ - x) (xbar - x) = (Aᵀ *ᵥ z) ⬝ᵥ (xbar.ofLp - x.ofLp) := by
        have hsub : (s₀ - x).ofLp = Aᵀ *ᵥ z := by ext i; simp [x]
        rw [inner_eq_dotProduct_ofLp, dotProduct_comm, hsub]; rfl
      have h2 : (Aᵀ *ᵥ z) ⬝ᵥ (xbar.ofLp - x.ofLp) =
          z ⬝ᵥ (b - A *ᵥ x.ofLp) - z ⬝ᵥ (b - A *ᵥ xbar.ofLp) := by
        rw [show (Aᵀ *ᵥ z) ⬝ᵥ (xbar.ofLp - x.ofLp) = z ⬝ᵥ (A *ᵥ (xbar.ofLp - x.ofLp)) from
            (by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]),
          Matrix.mulVec_sub,
          show A *ᵥ xbar.ofLp - A *ᵥ x.ofLp = (b - A *ᵥ x.ofLp) - (b - A *ᵥ xbar.ofLp) by abel,
          dotProduct_sub]
      have hnn : 0 ≤ z ⬝ᵥ (b - A *ᵥ xbar.ofLp) :=
        sum_nonneg fun i _ ↦ mul_nonneg (hz i) (sub_nonneg.mpr (hxbar_le i))
      change z ⬝ᵥ (b - A *ᵥ x.ofLp) = 0 at hdot
      linarith
    have hself : ‖x - xbar‖ ^ 2 ≤ 0 := by
      have hsum : inner ℝ (x - xbar) (x - xbar) =
          inner ℝ (s₀ - xbar) (x - xbar) + inner ℝ (s₀ - x) (xbar - x) := by
        have hx1 : x - xbar = (s₀ - xbar) - (s₀ - x) := by abel
        have hx2 : xbar - x = -(x - xbar) := by abel
        rw [hx1, inner_sub_left, ← hx1, hx2, inner_neg_right]; ring
      rw [← real_inner_self_eq_norm_sq]; linarith
    exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg (x - xbar)]) (norm_nonneg _))))
  · intro hx_eq; rw [hx_eq]
    have hATz : Aᵀ *ᵥ z = (s₀ - xbar).ofLp := by
      ext i; have hi := congrFun hx_eq i
      simp only [WithLp.ofLp_sub, Pi.sub_apply] at hi ⊢; linarith
    have hz : ∀ i : Fin n, 0 ≤ z i := fun i ↦ by
      let v : Fin n → ℝ := A⁻¹ *ᵥ Pi.single i 1
      have hAv : A *ᵥ v = Pi.single i 1 := by
        simp only [v, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      let y : EuclideanSpace ℝ (Fin n) := xbar - WithLp.toLp 2 v
      have hvi := hvi_all y fun j ↦ by
        simp only [y, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
        rw [WithLp.ofLp_toLp, hAv]
        have hsingle : (0 : ℝ) ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) j := by
          rcases eq_or_ne j i with rfl | hne <;> simp [*]
        linarith [hxbar_le j]
      have hrew : inner ℝ (s₀ - xbar) (y - xbar) = -z i := by
        have hsub : (y - xbar).ofLp = -v := by ext j; simp [y]
        calc inner ℝ (s₀ - xbar) (y - xbar) = (y - xbar).ofLp ⬝ᵥ (s₀ - xbar).ofLp :=
              inner_eq_dotProduct_ofLp (s₀ - xbar) (y - xbar)
          _ = -v ⬝ᵥ (Aᵀ *ᵥ z) := by rw [hsub, hATz]
          _ = -(v ⬝ᵥ (Aᵀ *ᵥ z)) := neg_dotProduct _ _
          _ = -(z ⬝ᵥ (A *ᵥ v)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                show Aᵀᵀ = A from Matrix.transpose_transpose A, dotProduct_comm]
          _ = -z i := by rw [hAv]; simp
      linarith
    refine ⟨hz, fun i ↦ sub_nonneg.mpr (hxbar_le i),
      le_antisymm ?_ (sum_nonneg fun i _ ↦ mul_nonneg (hz i) (sub_nonneg.mpr (hxbar_le i)))⟩
    let y₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A⁻¹ *ᵥ b)
    have hAy₀ : A *ᵥ y₀.ofLp = b := by
      simp only [y₀, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
    have hvi := hvi_all y₀ fun j ↦ by rw [hAy₀]
    have hrew : inner ℝ (s₀ - xbar) (y₀ - xbar) = z ⬝ᵥ (b - A *ᵥ xbar.ofLp) := by
      calc inner ℝ (s₀ - xbar) (y₀ - xbar) = (y₀ - xbar).ofLp ⬝ᵥ (s₀ - xbar).ofLp :=
            inner_eq_dotProduct_ofLp (s₀ - xbar) (y₀ - xbar)
        _ = (y₀.ofLp - xbar.ofLp) ⬝ᵥ (Aᵀ *ᵥ z) := by rw [hATz]; rfl
        _ = z ⬝ᵥ (A *ᵥ (y₀.ofLp - xbar.ofLp)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = z ⬝ᵥ (b - A *ᵥ xbar.ofLp) := by rw [Matrix.mulVec_sub, hAy₀]
    linarith

/-- KKT linear complementarity characterization of the unsorted top-$k$ projection problem: when
`IsTopKPivotPair k x₀ κ p` holds (`1 ≤ k`, `k ≤ n`), `z` solves
`LCP(unsortedMatrix κ p * (unsortedMatrix κ p)ᵀ, unsortedRhs n r - unsortedMatrix κ p *ᵥ x₀.ofLp)`
if and only if `x₀.ofLp - (unsortedMatrix κ p)ᵀ *ᵥ z = (projTopKSumBall hk hkn r x₀).ofLp`. -/
theorem isLCPSolution_unsortedMatrix_iff (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k x₀ κ p) (z : Fin n → ℝ) :
    Complementarity.IsLCPSolution
        (unsortedMatrix κ p * (unsortedMatrix κ p)ᵀ)
        (unsortedRhs n r - unsortedMatrix κ p *ᵥ x₀.ofLp) z ↔
      x₀.ofLp - (unsortedMatrix κ p)ᵀ *ᵥ z = (projTopKSumBall hk hkn r x₀).ofLp :=
  isLCPSolution_mul_transpose_iff_of_vi (isUnit_unsortedMatrix hκp.2.1)
    (mem_unsortedFeasibleSet_iff_mulVec_le.mp
      (projTopKSumBall_mem_unsortedFeasibleSet hk hkn r hκp))
    (fun _ hy ↦ inner_projTopKSumBall_le_zero hk hkn r x₀
      (unsortedFeasibleSet_subset_topKSumBall hκp.1 p r
        (mem_unsortedFeasibleSet_iff_mulVec_le.mpr hy))) z

/-- Concrete `Fin 3` witness showing that `unsortedMatrix κ p * (unsortedMatrix κ p)ᵀ` is not a
$Z$-matrix (`0 < (B * Bᵀ) 1 2`). -/
theorem exists_not_isZMatrix_unsortedMatrix_mul_transpose_fin3 :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 3)) (κ : Finset (Fin 3)) (p : Fin 3),
      IsTopKPivotPair 1 x₀ κ p ∧
        ¬ (unsortedMatrix κ p * (unsortedMatrix κ p)ᵀ).IsZMatrix := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 2, 1]
  refine ⟨x₀, {0}, 0, ?_, ?_⟩
  · rw [isTopKPivotPair_iff]; refine ⟨by decide, by decide, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> [norm_num [x₀]; simp at hi; simp at hi]
    · fin_cases j <;> [simp at hj; norm_num [x₀]; norm_num [x₀]]
  · rw [Matrix.isZMatrix_iff]; intro hZ
    have h12 := hZ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h12
    norm_num [unsortedMatrix_apply, nonPivotIdx_def] at h12

/-- Concrete `Fin 4` witness with interior `k = 2` (`1 < k < n`) showing that
`unsortedMatrix κ p * (unsortedMatrix κ p)ᵀ` is not a $Z$-matrix (`0 < (B * Bᵀ) 2 3`). -/
theorem exists_not_isZMatrix_unsortedMatrix_mul_transpose_fin4 :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 4)) (κ : Finset (Fin 4)) (p : Fin 4),
      IsTopKPivotPair 2 x₀ κ p ∧
        ¬ (unsortedMatrix κ p * (unsortedMatrix κ p)ᵀ).IsZMatrix := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![4, 3, 2, 1]
  refine ⟨x₀, {0, 1}, 1, ?_, ?_⟩
  · rw [isTopKPivotPair_iff]; refine ⟨by decide, by decide, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> [norm_num [x₀]; norm_num [x₀]; simp at hi; simp at hi]
    · fin_cases j <;> [simp at hj; simp at hj; norm_num [x₀]; norm_num [x₀]]
  · rw [Matrix.isZMatrix_iff]; intro hZ
    have h23 := hZ (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide)
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h23
    norm_num [unsortedMatrix_apply, Fin.succAbove] at h23

end UnsortedTopK

/-! ### 4. Sorted isotonic formulation and Stieltjes LCP -/

section SortedIsotonicAndLCP

/-- Pairwise consecutive-difference matrix `D : Matrix (Fin (n - 1)) (Fin n) ℝ` with
`(diffMatrix n *ᵥ v) i = v ⟨i.1, _⟩ - v ⟨i.1 + 1, _⟩`. -/
def diffMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  fun i j ↦ if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0

theorem diffMatrix_def (n : ℕ) :
    diffMatrix n = fun i j ↦ if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0 := rfl

@[simp, grind =]
theorem diffMatrix_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    diffMatrix n i j = if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0 := rfl

@[simp]
theorem diffMatrix_mulVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin (n - 1)) :
    (diffMatrix n *ᵥ v) i = v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ := by
  set a : Fin n := ⟨i.1, by omega⟩
  set b : Fin n := ⟨i.1 + 1, by omega⟩
  have hrew : ∀ j : Fin n, diffMatrix n i j = (if j = a then 1 else 0) - if j = b then 1 else 0 :=
    fun j ↦ by
      rw [diffMatrix_apply]
      have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
      by_cases hja : j.1 = i.1
      · have h1 : j = a := Fin.ext hja; have h2 : j ≠ b := fun h ↦ hab (h1.symm.trans h)
        rw [ite_eq_left hja, ite_eq_left h1, ite_eq_right h2, sub_zero]
      · by_cases hjb : j.1 = i.1 + 1
        · have h1 : j ≠ a := fun h ↦ hja (congrArg Fin.val h); have h2 : j = b := Fin.ext hjb
          rw [ite_eq_right hja, ite_eq_left hjb, ite_eq_right h1, ite_eq_left h2, zero_sub]
        · have h1 : j ≠ a := fun h ↦ hja (congrArg Fin.val h)
          have h2 : j ≠ b := fun h ↦ hjb (congrArg Fin.val h)
          rw [ite_eq_right hja, ite_eq_right hjb, ite_eq_right h1, ite_eq_right h2, sub_zero]
  simp only [mulVec, dotProduct, hrew, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', mem_univ, ↓reduceIte, a, b]

/-- Isotonicity characterization: `v : Fin n → ℝ` is nonincreasing (`Antitone v`) if and only if
`0 ≤ diffMatrix n *ᵥ v`. -/
theorem antitone_iff_diffMatrix_mulVec_nonneg {n : ℕ} {v : Fin n → ℝ} :
    Antitone v ↔ 0 ≤ diffMatrix n *ᵥ v := by
  constructor
  · intro hv i; rw [Pi.zero_apply, diffMatrix_mulVec_apply, sub_nonneg]
    exact hv (Fin.le_def.mpr (by change i.1 ≤ i.1 + 1; omega))
  · intro hnn
    have hstep : ∀ (d a : ℕ) (had : a + d < n), v ⟨a + d, had⟩ ≤ v ⟨a, by omega⟩ := by
      intro d; induction d with
      | zero => intro a had; exact le_rfl
      | succ d ih =>
        intro a had
        have hm := hnn ⟨a + d, by omega⟩
        rw [Pi.zero_apply, diffMatrix_mulVec_apply] at hm
        exact (sub_nonneg.mp hm).trans (ih a (by omega))
    intro i j hij; have hij_val : i.1 ≤ j.1 := Fin.le_def.mp hij
    set k' := j.1 - i.1; have hk'_lt : i.1 + k' < n := by omega
    have heq : (⟨i.1 + k', hk'_lt⟩ : Fin n) = j := by ext; simp [k']; omega
    have h0 : (⟨i.1, by omega⟩ : Fin n) = i := by ext; rfl
    simpa [heq, h0] using hstep k' i.1 hk'_lt

/-- Sorted polyhedral constraint matrix `C : Matrix (Fin n) (Fin n) ℝ` whose row `0` is
`(topOnesVec n k).ofLp` and whose row `i` (`0 < i.1`) is `-diffMatrix n ⟨i.1 - 1, _⟩`. -/
def sortedConstraintMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if h : i.1 = 0 then (topOnesVec n k).ofLp j else -diffMatrix n ⟨i.1 - 1, by omega⟩ j

theorem sortedConstraintMatrix_def (n k : ℕ) :
    sortedConstraintMatrix n k = fun i j ↦
      if h : i.1 = 0 then (topOnesVec n k).ofLp j else -diffMatrix n ⟨i.1 - 1, by omega⟩ j := rfl

@[simp, grind =]
theorem sortedConstraintMatrix_apply (n k : ℕ) (i j : Fin n) :
    sortedConstraintMatrix n k i j =
      if h : i.1 = 0 then (topOnesVec n k).ofLp j else -diffMatrix n ⟨i.1 - 1, by omega⟩ j := rfl

/-- Right-hand side vector `(r, 0, ..., 0)` for the sorted isotonic formulation. -/
def sortedRhs (n : ℕ) (r : ℝ) : Fin n → ℝ := fun i ↦ if i.1 = 0 then r else 0

theorem sortedRhs_def (n : ℕ) (r : ℝ) :
    sortedRhs n r = fun i ↦ if i.1 = 0 then r else 0 := rfl

@[simp, grind =]
theorem sortedRhs_apply (n : ℕ) (r : ℝ) (i : Fin n) :
    sortedRhs n r i = if i.1 = 0 then r else 0 := rfl

/-- Polyhedral feasible set `{x ∈ ℝ^n | ∑_{i < k} x_i ≤ r ∧ Antitone x}` of the sorted isotonic
formulation. -/
def sortedFeasibleSet (n k : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∑ i : Fin n, if i.1 < k then x.ofLp i else 0) ≤ r ∧ Antitone x.ofLp}

theorem sortedFeasibleSet_def (n k : ℕ) (r : ℝ) :
    sortedFeasibleSet n k r =
      {x | (∑ i : Fin n, if i.1 < k then x.ofLp i else 0) ≤ r ∧ Antitone x.ofLp} := rfl

@[simp, grind =]
theorem mem_sortedFeasibleSet_iff {n k : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sortedFeasibleSet n k r ↔
      (∑ i : Fin n, if i.1 < k then x.ofLp i else 0) ≤ r ∧ Antitone x.ofLp := Iff.rfl

/-- `sortedFeasibleSet n k r` consists precisely of the nonincreasing vectors in
`topKSumBall n k r`. -/
theorem mem_sortedFeasibleSet_iff_mem_topKSumBall_and_antitone {n k : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sortedFeasibleSet n k r ↔ x ∈ topKSumBall n k r ∧ Antitone x.ofLp := by
  rw [mem_sortedFeasibleSet_iff, mem_topKSumBall_iff]
  exact ⟨fun ⟨hsum, hanti⟩ ↦ ⟨(topKSum_of_antitone hanti k).trans_le hsum, hanti⟩,
    fun ⟨htop, hanti⟩ ↦ ⟨(topKSum_of_antitone hanti k).symm.trans_le htop, hanti⟩⟩

private lemma sortedConstraintMatrix_mulVec_zero {n k : ℕ} (v : Fin n → ℝ) {i : Fin n}
    (hi : i.1 = 0) :
    (sortedConstraintMatrix n k *ᵥ v) i = ∑ j : Fin n, if j.1 < k then v j else 0 := by
  simp only [mulVec, dotProduct, sortedConstraintMatrix_apply, hi, ↓reduceDIte,
    topOnesVec_ofLp_apply, ite_mul, one_mul, zero_mul]

private lemma sortedConstraintMatrix_mulVec_pos {n k : ℕ} (v : Fin n → ℝ) {i : Fin n}
    (hi : i.1 ≠ 0) :
    (sortedConstraintMatrix n k *ᵥ v) i = -(diffMatrix n *ᵥ v) ⟨i.1 - 1, by omega⟩ := by
  simp only [mulVec, dotProduct, sortedConstraintMatrix_apply, hi, ↓reduceDIte, neg_mul,
    sum_neg_distrib]

/-- For `1 ≤ n`, `x ∈ sortedFeasibleSet n k r` if and only if
`sortedConstraintMatrix n k *ᵥ x.ofLp ≤ sortedRhs n r`. -/
theorem mem_sortedFeasibleSet_iff_mulVec_le {n k : ℕ} (hn : 1 ≤ n) {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sortedFeasibleSet n k r ↔
      sortedConstraintMatrix n k *ᵥ x.ofLp ≤ sortedRhs n r := by
  rw [mem_sortedFeasibleSet_iff, antitone_iff_diffMatrix_mulVec_nonneg]
  constructor
  · rintro ⟨hbud, hdiff⟩ i; by_cases hi : i.1 = 0
    · rw [sortedConstraintMatrix_mulVec_zero x.ofLp hi, sortedRhs_apply, ite_eq_left hi]; exact hbud
    · rw [sortedConstraintMatrix_mulVec_pos x.ofLp hi, sortedRhs_apply, ite_eq_right hi]
      have hni := hdiff ⟨i.1 - 1, by omega⟩; rw [Pi.zero_apply] at hni; linarith
  · intro hmv
    have h0 := hmv ⟨0, hn⟩
    rw [sortedConstraintMatrix_mulVec_zero x.ofLp rfl, sortedRhs_apply, ite_eq_left rfl] at h0
    refine ⟨h0, fun m ↦ ?_⟩
    set row : Fin n := ⟨m.1 + 1, by omega⟩
    have hrow_ne : row.1 ≠ 0 := by simp [row]
    have hrow := hmv row
    rw [sortedConstraintMatrix_mulVec_pos x.ofLp hrow_ne, sortedRhs_apply,
      ite_eq_right hrow_ne] at hrow
    have hidx : (⟨row.1 - 1, by omega⟩ : Fin (n - 1)) = m := by ext; simp [row]
    rw [hidx] at hrow; rw [Pi.zero_apply]; linarith

/-- For `1 ≤ k` and `k ≤ n`, `projTopKSumBall hk hkn r (sortedVec x₀)` belongs to
`sortedFeasibleSet n k r`. -/
theorem projTopKSumBall_sortedVec_mem_sortedFeasibleSet {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    projTopKSumBall hk hkn r (sortedVec x₀) ∈ sortedFeasibleSet n k r :=
  mem_sortedFeasibleSet_iff_mem_topKSumBall_and_antitone.mpr
    ⟨projTopKSumBall_mem hk hkn r (sortedVec x₀),
      antitone_projTopKSumBall_of_antitone hk hkn r (antitone_sortedVec x₀)⟩

/-- Equivalence of the sorted isotonic projection problem with
`projTopKSumBall hk hkn r (sortedVec x₀)`. -/
theorem isMinOn_sortedFeasibleSet_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} :
    (x ∈ sortedFeasibleSet n k r ∧
        IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - sortedVec x₀‖)
          (sortedFeasibleSet n k r) x) ↔
      x = projTopKSumBall hk hkn r (sortedVec x₀) :=
  isMinOn_dist_iff_of_vi
    (projTopKSumBall_sortedVec_mem_sortedFeasibleSet hk hkn r x₀)
    (fun _ hy ↦ inner_projTopKSumBall_le_zero hk hkn r (sortedVec x₀)
      (mem_sortedFeasibleSet_iff_mem_topKSumBall_and_antitone.mp hy).1)

/-- Permutation recovery between the sorted solution and `projTopKSumBall hk hkn r x₀`: for any
sorting permutation `π` with `permVec π x₀ = sortedVec x₀`, `xbar` equals
`projTopKSumBall hk hkn r (sortedVec x₀)` if and only if
`permVec π.symm xbar = projTopKSumBall hk hkn r x₀`. -/
theorem eq_projTopKSumBall_sortedVec_iff_permVec_symm {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : ℝ) {x₀ xbar : EuclideanSpace ℝ (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : permVec π x₀ = sortedVec x₀) :
    xbar = projTopKSumBall hk hkn r (sortedVec x₀) ↔
      permVec π.symm xbar = projTopKSumBall hk hkn r x₀ := by
  rw [← hπ, projTopKSumBall_permVec]
  exact ⟨fun h ↦ by rw [h, permVec_symm_permVec], fun h ↦ by rw [← h, permVec_permVec_symm]⟩

/-- For `1 ≤ k` and `k ≤ n`, `sortedConstraintMatrix n k` is invertible. -/
theorem isUnit_sortedConstraintMatrix {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsUnit (sortedConstraintMatrix n k) := by
  have hn : 1 ≤ n := hk.trans hkn
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
  set w : Fin n → ℝ := u - v
  have hCw : sortedConstraintMatrix n k *ᵥ w = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hDw : diffMatrix n *ᵥ w = 0 := by
    ext m; set row : Fin n := ⟨m.1 + 1, by omega⟩
    have hrow_ne : row.1 ≠ 0 := by simp [row]
    have hrow := congrFun hCw row
    rw [sortedConstraintMatrix_mulVec_pos w hrow_ne, Pi.zero_apply] at hrow
    have hidx : (⟨row.1 - 1, by omega⟩ : Fin (n - 1)) = m := by ext; simp [row]
    rw [hidx] at hrow; rw [Pi.zero_apply]; linarith
  have hw_anti : Antitone w := antitone_iff_diffMatrix_mulVec_nonneg.mpr (by rw [hDw])
  have hw_anti_neg : Antitone (-w) :=
    antitone_iff_diffMatrix_mulVec_nonneg.mpr (by rw [Matrix.mulVec_neg, hDw, neg_zero])
  let i₀ : Fin n := ⟨0, hn⟩
  have hw_const : ∀ j : Fin n, w j = w i₀ := fun j ↦ by
    have hi₀_le : i₀ ≤ j := Fin.le_def.mpr (Nat.zero_le j.1)
    have hle1 : w j ≤ w i₀ := hw_anti hi₀_le
    have hle2 : -w j ≤ -w i₀ := hw_anti_neg hi₀_le
    linarith
  have h0 := congrFun hCw i₀
  rw [sortedConstraintMatrix_mulVec_zero w rfl, Pi.zero_apply] at h0
  have hsum : (∑ j : Fin n, if j.1 < k then w j else 0) = (k : ℝ) * w i₀ := by
    calc (∑ j : Fin n, if j.1 < k then w j else 0) = ∑ j ∈ alphaIdx n k, w i₀ := by
          rw [alphaIdx_def, sum_filter]
          exact sum_congr rfl fun j _ ↦ by split_ifs with hj <;> [exact hw_const j; rfl]
      _ = (k : ℝ) * w i₀ := by rw [sum_const, card_alphaIdx hkn, nsmul_eq_mul]
  have hw0 : w i₀ = 0 := (mul_eq_zero.mp (hsum ▸ h0)).resolve_left hk_ne
  ext j; have hj : u j - v j = w i₀ := hw_const j; linarith

private lemma sortedConstraintMatrix_pos_mul_pos {n k : ℕ} {a b : Fin n}
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) :
    (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ) a b =
      ∑ ℓ : Fin n, diffMatrix n ⟨a.1 - 1, by omega⟩ ℓ * diffMatrix n ⟨b.1 - 1, by omega⟩ ℓ := by
  rw [Matrix.mul_apply]; refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.transpose_apply, sortedConstraintMatrix_apply, dite_eq_right ha,
    sortedConstraintMatrix_apply, dite_eq_right hb, neg_mul_neg]

private lemma diffMatrix_mul_eq_zero_of_ne {a b ℓ : ℕ} (ha : a + 1 < b ∨ b + 1 < a) :
    (if ℓ = a then (1 : ℝ) else if ℓ = a + 1 then -1 else 0) *
      (if ℓ = b then (1 : ℝ) else if ℓ = b + 1 then -1 else 0) = 0 := by
  by_cases h1 : ℓ = a
  · rw [ite_eq_left h1, ite_eq_right (by omega : ℓ ≠ b),
      ite_eq_right (by omega : ℓ ≠ b + 1), mul_zero]
  · by_cases h2 : ℓ = a + 1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega : ℓ ≠ b),
        ite_eq_right (by omega : ℓ ≠ b + 1), mul_zero]
    · rw [ite_eq_right h1, ite_eq_right h2, zero_mul]

/-- Off-tridiagonal zero structure of `sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ`
away from row `0` and column `0`. -/
theorem sortedConstraintMatrix_mul_transpose_eq_zero_of_offTridiag {n k : ℕ} {i j : Fin n}
    (hi : 0 < i.1) (hj : 0 < j.1) (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ) i j = 0 := by
  rw [sortedConstraintMatrix_pos_mul_pos hi.ne' hj.ne']
  refine sum_eq_zero fun ℓ _ ↦ ?_
  rw [diffMatrix_apply, diffMatrix_apply]
  exact diffMatrix_mul_eq_zero_of_ne (by dsimp only; omega)

private lemma diffMatrix_mulVec_topOnesVec_nonneg {n k : ℕ} (m : Fin (n - 1)) :
    0 ≤ (diffMatrix n *ᵥ (topOnesVec n k).ofLp) m := by
  rw [diffMatrix_mulVec_apply, topOnesVec_ofLp_apply, topOnesVec_ofLp_apply]
  change 0 ≤ (if m.1 < k then (1 : ℝ) else 0) - if m.1 + 1 < k then 1 else 0
  by_cases hm : m.1 < k
  · rw [ite_eq_left hm]; split_ifs <;> norm_num
  · rw [ite_eq_right hm, ite_eq_right (by omega : ¬ m.1 + 1 < k), sub_zero]

/-- `sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ` is a $Z$-matrix for all `n, k`. -/
theorem isZMatrix_sortedConstraintMatrix_mul_transpose (n k : ℕ) :
    (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  have hrow_zero : ∀ a b : Fin n, a.1 = 0 → b.1 ≠ 0 →
      (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ) a b =
        -((diffMatrix n *ᵥ (topOnesVec n k).ofLp) ⟨b.1 - 1, by omega⟩) := fun a b ha hb ↦ by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, sortedConstraintMatrix_apply, ha, hb, ↓reduceDIte, mul_neg,
      sum_neg_distrib, mulVec, dotProduct]
    exact congrArg Neg.neg (sum_congr rfl fun _ _ ↦ mul_comm _ _)
  by_cases hi : i.1 = 0
  · rw [hrow_zero i j hi (fun h ↦ hij_val (hi.trans h.symm))]
    exact neg_nonpos.mpr (diffMatrix_mulVec_topOnesVec_nonneg _)
  · by_cases hj : j.1 = 0
    · have hsymm : (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ) i j =
          (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ) j i := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsymm, hrow_zero j i hj hi]
      exact neg_nonpos.mpr (diffMatrix_mulVec_topOnesVec_nonneg _)
    · by_cases htri : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1
      · rw [sortedConstraintMatrix_mul_transpose_eq_zero_of_offTridiag
          (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj) htri]
      · have hprod : ∀ a b : Fin n, a.1 ≠ 0 → b.1 ≠ 0 → b.1 = a.1 + 1 →
            (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ) a b ≤ 0 :=
          fun a b ha hb hab ↦ by
            rw [sortedConstraintMatrix_pos_mul_pos ha hb, sum_eq_single a]
            · rw [diffMatrix_apply, diffMatrix_apply]
              change (if a.1 = a.1 - 1 then (1 : ℝ) else if a.1 = (a.1 - 1) + 1 then -1 else 0) *
                (if a.1 = b.1 - 1 then (1 : ℝ) else if a.1 = (b.1 - 1) + 1 then -1 else 0) ≤ 0
              rw [ite_eq_right (by omega : a.1 ≠ a.1 - 1),
                ite_eq_left (by omega : a.1 = (a.1 - 1) + 1),
                ite_eq_left (by omega : a.1 = b.1 - 1)]; norm_num
            · intro ℓ _ hℓa; have hℓa_val : ℓ.1 ≠ a.1 := Fin.val_ne_of_ne hℓa
              rw [diffMatrix_apply, diffMatrix_apply]
              change (if ℓ.1 = a.1 - 1 then (1 : ℝ) else if ℓ.1 = (a.1 - 1) + 1 then -1 else 0) *
                (if ℓ.1 = b.1 - 1 then (1 : ℝ) else if ℓ.1 = (b.1 - 1) + 1 then -1 else 0) = 0
              rw [ite_eq_right (by omega : ℓ.1 ≠ b.1 - 1),
                ite_eq_right (by omega : ℓ.1 ≠ (a.1 - 1) + 1)]
              by_cases hℓ0 : ℓ.1 = a.1 - 1
              · rw [ite_eq_left hℓ0, ite_eq_right (by omega : ℓ.1 ≠ (b.1 - 1) + 1), mul_zero]
              · rw [ite_eq_right hℓ0, zero_mul]
            · intro hnot; exact absurd (mem_univ a) hnot
        rcases (by omega : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) with hji | hij'
        · exact hprod i j hi hj hji
        · have hsymm : (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ) i j =
              (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ) j i := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            exact sum_congr rfl fun _ _ ↦ mul_comm _ _
          rw [hsymm]; exact hprod j i hj hi hij'

/-- For `1 ≤ k` and `k ≤ n`, `sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ` is a
Stieltjes matrix (symmetric positive definite $Z$-matrix). -/
theorem isStieltjes_sortedConstraintMatrix_mul_transpose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ).IsStieltjes :=
  Matrix.isStieltjes_iff_posDef.mpr
    ⟨isZMatrix_sortedConstraintMatrix_mul_transpose n k,
      posDef_mul_transpose_of_isUnit (isUnit_sortedConstraintMatrix hk hkn)⟩

/-- KKT linear complementarity characterization of the sorted isotonic projection problem: for
`1 ≤ k` and `k ≤ n`, `z` solves `LCP(C * Cᵀ, b - C *ᵥ (sortedVec x₀).ofLp)` if and only if
`(sortedVec x₀).ofLp - Cᵀ *ᵥ z = (projTopKSumBall hk hkn r (sortedVec x₀)).ofLp`. -/
theorem isLCPSolution_sortedConstraintMatrix_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) :
    Complementarity.IsLCPSolution
        (sortedConstraintMatrix n k * (sortedConstraintMatrix n k)ᵀ)
        (sortedRhs n r - sortedConstraintMatrix n k *ᵥ (sortedVec x₀).ofLp) z ↔
      (sortedVec x₀).ofLp - (sortedConstraintMatrix n k)ᵀ *ᵥ z =
        (projTopKSumBall hk hkn r (sortedVec x₀)).ofLp := by
  have hn : 1 ≤ n := hk.trans hkn
  exact isLCPSolution_mul_transpose_iff_of_vi (isUnit_sortedConstraintMatrix hk hkn)
    ((mem_sortedFeasibleSet_iff_mulVec_le hn).mp
      (projTopKSumBall_sortedVec_mem_sortedFeasibleSet hk hkn r x₀))
    (fun _ hy ↦ inner_projTopKSumBall_le_zero hk hkn r (sortedVec x₀)
      (mem_sortedFeasibleSet_iff_mem_topKSumBall_and_antitone.mp
        ((mem_sortedFeasibleSet_iff_mulVec_le hn).mpr hy)).1) z

end SortedIsotonicAndLCP

end Papers.arxiv_2310_07224
