module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Ottolini, Stefan Steinerberger,
   "Concentration of hitting times in Erdős‐Rényi graphs", arXiv:2304.04289 (v2),
   https://arxiv.org/abs/2304.04289v2, DOI: https://doi.org/10.1002/jgt.23119. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Papers.arxiv_2304_04289.WalkSetup

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Spectral Contraction and Random Walk Mixing on Erdős–Rényi Graphs

This module proves the unconditional random-walk spectral contraction and $\ell^2$/$\ell^1$ mixing
estimates for the simple random walk on Erdős–Rényi graphs $G(n, p)$ with fixed $0 < p < 1$
(`arXiv:2304.04289v2`):

1. **Simple random walk matrix and stationary distribution**: for any finite simple graph `G` on
   `Fin n`, `srwTransitionMatrix G` (`Matrix.of fun x y ↦ G.srwMatrix x y`) equals
   `(Matrix.diagonal fun u ↦ ((G.neighborSet u).ncard : ℝ)⁻¹) * G.adjMatrix ℝ`, preserves total
   mass when every vertex has positive degree, and leaves `srwStationaryDist G` invariant.
2. **Centered adjacency concentration in `G(Fin n, p)`**: decomposing
   `G.adjMatrix ℝ - (p : ℝ) • J_off` into independent mean-zero symmetric elementary edge matrices
   indexed by `SimpleGraph.nonDiagSym2Finset (Fin n)` and applying the intrinsic-dimension Matrix
   Bernstein inequality yields an explicit tail bound and high-probability
   `O(√(n log n))` operator-norm concentration.
3. **Deterministic spectral contraction**:
   - the spectral-decomposition inequality for a symmetric matrix with a nearly constant top unit
     eigenvector (`norm_vecMul_symm_le_of_top_eigenvector`), and
   - the `D⁻¹ = D₁ + D₂` contraction bound for mean-zero row vectors from degree concentration and
     centered adjacency concentration (`norm_vecMul_srwMatrix_le_of_deg_and_adj`).
4. **High-probability contraction and random-walk mixing**:
   combining degree concentration and centered adjacency concentration on `G(Fin n, p)` proves
   the high-probability contraction (`exists_const_tendsto_binomialRandom_lem_tech`), the
   deterministic inductive $\ell^2$ and Cauchy–Schwarz $\ell^1$ mixing bounds, and the
   high-probability $\ell^2$, general-$k$ $\ell^1$, and $k = 3$ $\ell^1$ mixing theorems on
   `G(Fin n, p)`.

In `main.tex:524`, the right-hand side of the displayed equation contains a typographical extra
trailing `v` (`\|v D^{-1} A\| = \|v (D_1 + D_2) A v\|`), which is omitted in the remaining lines
and in the formalization. The source proves `\label{lem:tech}` via the Füredi–Komlós eigenvalue
bound and Mitra's top-eigenvector delocalization bound; here we formalize both that spectral
decomposition estimate (`norm_vecMul_symm_le_of_top_eigenvector`) and an unconditional proof of
`\label{lem:tech}` and the Proposition directly from the intrinsic-dimension Matrix Bernstein
inequality for the centered adjacency matrix `A - p (J - I)`.

## Main declarations

* `srwMatrix_eq_diagonal_inv_mul_adjMatrix`: matrix factorization `P = D⁻¹ * A`.
* `srwStepDist`, `srwStepDist_zero`, `srwStepDist_succ`,
  `srwStepDist_eq_walkDist`: `k`-step simple random walk distribution and bridge to
  `walkDist`.
* `binomialRandom_real_adjMatrix_sub_smul_ge_le`: explicit intrinsic Matrix Bernstein
  tail bound for `‖G.adjMatrix ℝ - (p : ℝ) • J_off‖` under `G(Fin n, p)`.
* `exists_const_tendsto_binomialRandom_adjMatrix_sub`: high-probability
  `O(√(n log n))` centered adjacency operator-norm concentration in `G(Fin n, p)`.
* `norm_vecMul_symm_le_of_top_eigenvector`: spectral-theorem bound on `‖v ᵥ* A‖₂`
  for mean-zero `v` via a nearly constant top unit eigenvector.
* `norm_vecMul_srwMatrix_le_of_deg_and_adj`: deterministic `D⁻¹ = D₁ + D₂`
  contraction estimate on mean-zero row vectors.
* `exists_const_tendsto_binomialRandom_lem_tech`: high-probability spectral
  contraction on mean-zero row vectors in `G(Fin n, p)`.
* `norm_srwStepDist_sub_stationary_le`,
  `sum_abs_srwStepDist_sub_stationary_le`: deterministic inductive $\ell^2$ and
  Cauchy–Schwarz $\ell^1$ mixing bounds.
* `tendsto_binomialRandom_walk_l2_mixing`,
  `tendsto_binomialRandom_walk_l1_mixing`,
  `tendsto_binomialRandom_walk_l1_mixing_three`: high-probability $\ell^2$, general-$k$
  $\ell^1$, and $k = 3$ $\ell^1$ mixing theorems on `G(Fin n, p)`.

## Source correspondence

`main.tex` (`arXiv:2304.04289v2`):
* Preliminary degree concentration `\eqref{boundegree}` (lines 170–177): private helper via
  `binomialRandom_real_maxDegree_ge_le_exp` and `binomialRandom_real_minDegree_le_le_exp`.
* Technical Lemma `\label{lem:tech}` (lines 511–545):
  `norm_vecMul_symm_le_of_top_eigenvector`,
  `norm_vecMul_srwMatrix_le_of_deg_and_adj`,
  `exists_const_tendsto_binomialRandom_lem_tech`.
* Mixing Proposition (lines 180–183, 548–558):
  `norm_srwStepDist_sub_stationary_le`,
  `tendsto_binomialRandom_walk_l2_mixing`.
* Cauchy–Schwarz $\ell^1$ mixing bound `\eqref{specgap}` (lines 185–187):
  `sum_abs_srwStepDist_sub_stationary_le`,
  `tendsto_binomialRandom_walk_l1_mixing`,
  `tendsto_binomialRandom_walk_l1_mixing_three`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04289

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set SimpleGraph unitInterval
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator ProbabilityTheory

/-! ### 1. Transition Matrix, Stationary Distribution, and `k`-Step Walk Distribution -/

section WalkDefs

variable {n : ℕ} (G : SimpleGraph (Fin n))

private lemma ncard_neighborSet_eq_degree [DecidableRel G.Adj] (u : Fin n) :
    (G.neighborSet u).ncard = G.degree u := by
  have h1 : (G.neighborSet u).ncard =
      ((G.neighborFinset u : Finset (Fin n)) : Set (Fin n)).ncard :=
    congrArg Set.ncard (G.coe_neighborFinset u).symm
  rw [h1, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]

private lemma ncard_neighborSet_le (u : Fin n) : (G.neighborSet u).ncard ≤ n :=
  (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])

private lemma srwTransitionMatrix_eq_of_srwMatrix [DecidableRel G.Adj] :
    srwTransitionMatrix G = Matrix.of fun x y ↦ G.srwMatrix x y := by
  ext x y
  rw [srwTransitionMatrix_apply G, Matrix.of_apply, G.srwMatrix_def,
    ncard_neighborSet_eq_degree G]

/-- Matrix factorization `P = D⁻¹ * A` for the simple random walk transition matrix on
`G : SimpleGraph (Fin n)`, written with `(G.neighborSet u).ncard`. -/
theorem srwMatrix_eq_diagonal_inv_mul_adjMatrix [DecidableRel G.Adj] :
    Matrix.of (fun x y ↦ G.srwMatrix x y) =
      Matrix.diagonal (fun u : Fin n ↦ ((G.neighborSet u).ncard : ℝ)⁻¹) * G.adjMatrix ℝ := by
  ext x y
  rw [Matrix.of_apply, Matrix.diagonal_mul, ncard_neighborSet_eq_degree G x]
  by_cases h : G.Adj x y
  · rw [G.srwMatrix_of_adj h, G.adjMatrix_apply, ite_eq_left h, mul_one]
  · rw [G.srwMatrix_of_not_adj h, G.adjMatrix_apply, ite_eq_right h, mul_zero]

/-- `k`-step simple random walk probability distribution on `G : SimpleGraph (Fin n)` starting from
the Dirac mass `δ_v`: `μ₀ = δ_v` and `μ_{k+1} = μ_k P`. -/
def srwStepDist (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ → Fin n → ℝ
  | 0 => Pi.single v (1 : ℝ)
  | k + 1 => srwStepDist G v k ᵥ* srwTransitionMatrix G

/-- Definitional unfolding of `srwStepDist` at `k = 0`. -/
@[simp, grind =]
lemma srwStepDist_zero (v : Fin n) : (srwStepDist G) v 0 = Pi.single v (1 : ℝ) := by
  rfl

/-- Definitional recurrence of `srwStepDist` at `k + 1`. -/
@[simp, grind =]
lemma srwStepDist_succ (v : Fin n) (k : ℕ) :
    srwStepDist G v (k + 1) = srwStepDist G v k ᵥ* srwTransitionMatrix G := by
  rfl

/-- `srwStepDist G v k` agrees entrywise with `walkDist G v k`. -/
theorem srwStepDist_eq_walkDist (v : Fin n) (k : ℕ) :
    srwStepDist G v k = walkDist G v k := by
  induction k with
  | zero => rw [srwStepDist_zero, walkDist_zero]
  | succ k ih => rw [srwStepDist_succ, walkDist_succ, ih]

private lemma sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet :
    ∑ u : Fin n, (G.neighborSet u).ncard = 2 * G.edgeSet.ncard := by
  classical
  have h1 : ∀ u : Fin n, (G.neighborSet u).ncard = G.degree u := ncard_neighborSet_eq_degree G
  have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
    have he : G.edgeSet.ncard =
        ((G.edgeFinset : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))).ncard :=
      congrArg Set.ncard G.coe_edgeFinset.symm
    rw [he, Set.ncard_coe_finset]
  simp_rw [h1, h2]
  exact G.sum_degrees_eq_twice_card_edges

/-- Multiplication on the right by `srwTransitionMatrix G` preserves the sum of entries whenever
every vertex has positive degree. -/
lemma sum_vecMul_srwTransitionMatrix (hdeg : ∀ u : Fin n, 0 < (G.neighborSet u).ncard)
    (w : Fin n → ℝ) : ∑ y : Fin n, (w ᵥ* srwTransitionMatrix G) y = ∑ x : Fin n, w x := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, sum_srwTransitionMatrix (hdeg x), mul_one]

/-- Every `k`-step distribution `srwStepDist G v k` sums to `1` when all degrees are positive. -/
lemma sum_srwStepDist (hdeg : ∀ u : Fin n, 0 < (G.neighborSet u).ncard) (v : Fin n) (k : ℕ) :
    ∑ u : Fin n, srwStepDist G v k u = 1 := by
  rw [srwStepDist_eq_walkDist]
  exact sum_walkDist hdeg v k

end WalkDefs

/-! ### 2. Centered Adjacency Concentration in `G(Fin n, p)` via Intrinsic Matrix Bernstein -/

section AdjacencyConcentration

private def hollowAllOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def elemEdgeMatrix {n : ℕ} (e : Sym2 (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ s(i, j) = e then 1 else 0

private lemma elemEdgeMatrix_isSymm {n : ℕ} (e : Sym2 (Fin n)) : (elemEdgeMatrix e).IsSymm := by
  ext i j
  simp only [transpose_apply, elemEdgeMatrix, Matrix.of_apply, ne_comm, Sym2.eq_swap]

private lemma elemEdgeMatrix_mulVec_apply_pair {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (x : Fin n → ℝ) (i : Fin n) :
    (elemEdgeMatrix s(u, v) *ᵥ x) i =
      if i = u then x v else if i = v then x u else 0 := by
  simp only [mulVec, dotProduct, elemEdgeMatrix, Matrix.of_apply]
  by_cases hiu : i = u
  · subst hiu
    rw [ite_eq_left rfl, Finset.sum_eq_single v]
    · rw [ite_eq_left ⟨huv, rfl⟩, one_mul]
    · intro j _ hjv
      have hnot : ¬ (i ≠ j ∧ s(i, j) = s(i, v)) := by
        rintro ⟨hne, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hjv rfl; exact hne rfl]
      rw [ite_eq_right hnot, zero_mul]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  · rw [ite_eq_right hiu]
    by_cases hiv : i = v
    · subst hiv
      rw [ite_eq_left rfl, Finset.sum_eq_single u]
      · rw [ite_eq_left ⟨Ne.symm huv, Sym2.eq_swap⟩, one_mul]
      · intro j _ hju
        have hnot : ¬ (i ≠ j ∧ s(i, j) = s(u, i)) := by
          rintro ⟨hne, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ <;> [exact hne rfl; exact hju rfl]
        rw [ite_eq_right hnot, zero_mul]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    · rw [ite_eq_right hiv]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ (i ≠ j ∧ s(i, j) = s(u, v)) := by
        rintro ⟨_, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hiu rfl; exact hiv rfl]
      rw [ite_eq_right hnot, zero_mul]

private lemma norm_elemEdgeMatrix_le_one {n : ℕ} (e : Sym2 (Fin n)) :
    ‖elemEdgeMatrix e‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let y : EuclideanSpace ℝ (Fin n) :=
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (elemEdgeMatrix e)) x
  change ‖y‖ ≤ ‖x‖
  have hy_eq : y = (Matrix.toEuclideanLin (elemEdgeMatrix e)) x := rfl
  have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hy_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    induction e using Sym2.ind with | _ u v =>
    by_cases huv : u = v
    · subst huv
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h0 : (Matrix.toEuclideanLin (elemEdgeMatrix s(u, u)) x).ofLp i = 0 := by
        simp only [Matrix.toLpLin_apply, mulVec, dotProduct, elemEdgeMatrix, Matrix.of_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (i ≠ j ∧ s(i, j) = s(u, u)) := by
          rintro ⟨hne, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
        rw [ite_eq_right hnot, zero_mul]
      rw [h0, norm_zero, sq, zero_mul]; positivity
    · have hlhs : ∑ i : Fin n, ‖(Matrix.toEuclideanLin (elemEdgeMatrix s(u, v)) x).ofLp i‖ ^ 2 =
          ‖x.ofLp v‖ ^ 2 + ‖x.ofLp u‖ ^ 2 := by
        simp_rw [Matrix.toLpLin_apply, elemEdgeMatrix_mulVec_apply_pair huv]
        rw [Finset.sum_eq_add u v huv]
        · simp [Ne.symm huv]
        · intro i _ hi; simp [hi.1, hi.2]
        · intro h; exact (h (Finset.mem_univ u)).elim
        · intro h; exact (h (Finset.mem_univ v)).elim
      have hpair : ∑ i ∈ ({u, v} : Finset (Fin n)), ‖x.ofLp i‖ ^ 2 =
          ‖x.ofLp u‖ ^ 2 + ‖x.ofLp v‖ ^ 2 := Finset.sum_pair huv
      rw [hlhs, add_comm, ← hpair]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg y, norm_nonneg x]

private lemma elemEdgeMatrix_sq_apply {n : ℕ} {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) (i j : Fin n) :
    ((elemEdgeMatrix e) ^ 2) i j = if i = j ∧ i ∈ e then 1 else 0 := by
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
  have hcol : ∀ k : Fin n, elemEdgeMatrix s(u, v) k j =
      (elemEdgeMatrix s(u, v) *ᵥ Pi.single j 1) k := fun k ↦ by
    simp [mulVec, dotProduct, Pi.single_apply]
  have hmul : ((elemEdgeMatrix s(u, v)) ^ 2) i j =
      (elemEdgeMatrix s(u, v) *ᵥ (elemEdgeMatrix s(u, v) *ᵥ Pi.single j 1)) i := by
    rw [sq, Matrix.mul_apply]
    simp_rw [hcol]
    rfl
  rw [hmul, elemEdgeMatrix_mulVec_apply_pair huv, elemEdgeMatrix_mulVec_apply_pair huv,
    elemEdgeMatrix_mulVec_apply_pair huv]
  by_cases hiu : i = u
  · subst hiu
    simp [huv, Ne.symm huv, Pi.single_apply]
  · by_cases hiv : i = v
    · subst hiv
      simp [Ne.symm huv, Pi.single_apply]
    · simp [hiu, hiv, Sym2.mem_iff]

private lemma sum_elemEdgeMatrix_sq {n : ℕ} :
    ∑ e ∈ nonDiagSym2Finset (Fin n), (elemEdgeMatrix e) ^ 2 =
      ((n - 1 : ℕ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hterm : ∀ e ∈ nonDiagSym2Finset (Fin n),
      ((elemEdgeMatrix e) ^ 2) i j = if i = j ∧ i ∈ e then 1 else 0 := fun e he ↦
    elemEdgeMatrix_sq_apply (mem_nonDiagSym2Finset_iff.mp he) i j
  rw [Finset.sum_congr rfl hterm]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, mul_one]
    simp only [true_and, Finset.sum_boole]
    have hcard : ((nonDiagSym2Finset (Fin n)).filter (fun e ↦ i ∈ e)).card = n - 1 := by
      let f : (Finset.univ.erase i) → Sym2 (Fin n) := fun k ↦ s(i, k.1)
      have hbij : ((nonDiagSym2Finset (Fin n)).filter (fun e ↦ i ∈ e)) =
          (Finset.univ.erase i).attach.image f := by
        ext e
        simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_erase, Finset.mem_univ,
          and_true, f]
        refine ⟨fun ⟨hnd, hi⟩ ↦ ?_, fun ⟨k, hki, hk⟩ ↦ hk ▸
          ⟨Sym2.mk_isDiag_iff.not.mpr (Ne.symm hki), Sym2.mem_mk_left i k⟩⟩
        obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp hi
        exact ⟨k, fun hki ↦ hnd (by simp [hki, Sym2.mk_isDiag_iff]), rfl⟩
      have hinj : Function.Injective f := by
        rintro ⟨k₁, _⟩ ⟨k₂, hk₂⟩ h
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact ((Finset.mem_erase.mp hk₂).1 h1.symm).elim
      rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_attach,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  · simp [hij]

private lemma adjMatrix_sub_hollowAllOnes_eq_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (p : ℝ) :
    G.adjMatrix ℝ - p • hollowAllOnes n =
      ∑ e ∈ nonDiagSym2Finset (Fin n),
        ((@ite ℝ (e ∈ G.edgeSet) (Classical.propDecidable _) 1 0) - p) • elemEdgeMatrix e := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hollowAllOnes, Matrix.of_apply,
    Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [G.adjMatrix_apply, ite_eq_right (G.loopless.irrefl i), ite_eq_left rfl, mul_zero, sub_zero]
    exact (Finset.sum_eq_zero fun _ _ ↦ by simp [elemEdgeMatrix]).symm
  · rw [ite_eq_right hij, mul_one, G.adjMatrix_apply, Finset.sum_eq_single s(i, j)]
    · rw [Matrix.smul_apply, smul_eq_mul, elemEdgeMatrix, Matrix.of_apply]
      have hite : (if i ≠ j ∧ s(i, j) = s(i, j) then (1 : ℝ) else 0) = 1 :=
        ite_eq_left ⟨hij, rfl⟩
      rw [hite, mul_one]
      by_cases hadj : G.Adj i j
      · have he : s(i, j) ∈ G.edgeSet := hadj; simp [hadj, he]
      · have he : s(i, j) ∉ G.edgeSet := hadj; simp [hadj, he]
    · intro e _ he
      simp only [Matrix.smul_apply, smul_eq_mul, elemEdgeMatrix, Matrix.of_apply]
      rw [ite_eq_right (fun h : i ≠ j ∧ s(i, j) = e ↦ he h.2.symm), mul_zero]
    · intro h
      exact (h (mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hij))).elim

private lemma iIndepFun_decide_mem_edgeSet_binomialRandom {n : ℕ} (p : unitInterval) :
    iIndepFun (fun (e : Sym2 (Fin n)) (G : SimpleGraph (Fin n)) ↦
      @decide (e ∈ G.edgeSet) (Classical.propDecidable _)) G(Fin n, p) := by
  have hber : iIndepFun (fun (e : Sym2 (Fin n)) (S : Set (Sym2 (Fin n))) ↦
      @decide (e ∈ S) (Classical.propDecidable _)) setBer(Sym2.diagSetᶜ, p) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro K sets _
    let t : Sym2 (Fin n) → Set Prop :=
      fun i ↦ {b : Prop | @decide b (Classical.propDecidable _) ∈ sets i}
    have heq : (fun q : Sym2 (Fin n) → Prop ↦ {j | q j}) ⁻¹'
        (⋂ i ∈ K, (fun S : Set (Sym2 (Fin n)) ↦
          @decide (i ∈ S) (Classical.propDecidable _)) ⁻¹' sets i) =
        (K : Set (Sym2 (Fin n))).pi t := by ext q; simp [t]
    rw [setBernoulli_apply', heq,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsingle : (fun q : Sym2 (Fin n) → Prop ↦ {j | q j}) ⁻¹'
        ((fun S : Set (Sym2 (Fin n)) ↦
          @decide (i ∈ S) (Classical.propDecidable _)) ⁻¹' sets i) =
        (({i} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))).pi t := by ext q; simp [t]
    rw [setBernoulli_apply', hsingle,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hber ⊢
  intro K sets hsets
  have hpre : ∀ (T : Set (SimpleGraph (Fin n))),
      G(Fin n, p) T = setBer(Sym2.diagSetᶜ, p) (fromEdgeSet ⁻¹' T) := fun T ↦ by
    rw [binomialRandom_eq_map (Fin n) p,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite T).measurableSet]
  have hae : ∀ᵐ (S : Set (Sym2 (Fin n))) ∂setBer(Sym2.diagSetᶜ, p),
      (fromEdgeSet S).edgeSet = S := by
    filter_upwards [setBernoulli_ae_subset (u := (Sym2.diagSetᶜ : Set (Sym2 (Fin n)))) (p := p)]
      with S hS
    rw [edgeSet_fromEdgeSet, (Set.subset_compl_iff_disjoint_right.mp hS).sdiff_eq_left]
  have hdec : ∀ (S : Set (Sym2 (Fin n))), (fromEdgeSet S).edgeSet = S →
      ∀ i : Sym2 (Fin n),
        @decide (i ∈ (fromEdgeSet S).edgeSet) (Classical.propDecidable _) =
          @decide (i ∈ S) (Classical.propDecidable _) := fun S hS i ↦ by
    by_cases hi : i ∈ S <;> simp [hS, hi]
  have hcongr_inter :
      G(Fin n, p) (⋂ i ∈ K, (fun G : SimpleGraph (Fin n) ↦
          @decide (i ∈ G.edgeSet) (Classical.propDecidable _)) ⁻¹' sets i) =
        setBer(Sym2.diagSetᶜ, p)
          (⋂ i ∈ K, (fun S : Set (Sym2 (Fin n)) ↦
            @decide (i ∈ S) (Classical.propDecidable _)) ⁻¹' sets i) := by
    rw [hpre]; refine measure_congr ?_
    filter_upwards [hae] with S hS; simp [hdec S hS]
  have hcongr_single : ∀ i ∈ K,
      G(Fin n, p) ((fun G : SimpleGraph (Fin n) ↦
          @decide (i ∈ G.edgeSet) (Classical.propDecidable _)) ⁻¹' sets i) =
        setBer(Sym2.diagSetᶜ, p) ((fun S : Set (Sym2 (Fin n)) ↦
          @decide (i ∈ S) (Classical.propDecidable _)) ⁻¹' sets i) := fun i _ ↦ by
    rw [hpre]; refine measure_congr ?_
    filter_upwards [hae] with S hS; simp [hdec S hS i]
  rw [hcongr_inter, hber K hsets]
  exact Finset.prod_congr rfl fun i hi ↦ (hcongr_single i hi).symm

/-- **Intrinsic Matrix Bernstein tail bound for the centered adjacency matrix** of `G(Fin n, p)`:
for `2 ≤ n`, `0 < (p : ℝ) < 1`, and `s ≥ 0`,
`P(s ≤ ‖G.adjMatrix ℝ - p • J_off‖) ≤
  4 * n * exp (-(s ^ 2 / 2) / ((n - 1) * p * (1 - p) + s / 3))`. -/
theorem binomialRandom_real_adjMatrix_sub_smul_ge_le {n : ℕ} (hn : 2 ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {s : ℝ} (hs : 0 ≤ s) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          s ≤ ‖@SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ -
            (p : ℝ) • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)‖} ≤
      4 * (n : ℝ) *
        Real.exp (-(s ^ 2 / 2) / (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + s / 3)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let indEdge : Sym2 (Fin n) → SimpleGraph (Fin n) → ℝ :=
    fun e G ↦ @ite ℝ (e ∈ G.edgeSet) (Classical.propDecidable _) 1 0
  let Z : Sym2 (Fin n) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun e G ↦ (indEdge e G - (p : ℝ)) • elemEdgeMatrix e
  have hsum_eq : ∀ G : SimpleGraph (Fin n),
      G.adjMatrix ℝ - (p : ℝ) • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1) =
        ∑ e ∈ nonDiagSym2Finset (Fin n), Z e G := fun G ↦
    adjMatrix_sub_hollowAllOnes_eq_sum G (p : ℝ)
  have hZ_ind : iIndepFun Z G(Fin n, p) := by
    let g : Sym2 (Fin n) → Bool → Matrix (Fin n) (Fin n) ℝ :=
      fun e b ↦ ((if b then (1 : ℝ) else 0) - (p : ℝ)) • elemEdgeMatrix e
    refine ((iIndepFun_decide_mem_edgeSet_binomialRandom (n := n) p).comp g
      (fun _ ↦ measurable_of_finite _)).congr fun e ↦ Filter.Eventually.of_forall fun G ↦ ?_
    by_cases he : e ∈ G.edgeSet <;> simp [Z, indEdge, g, he]
  have hZ_meas : ∀ e, AEMeasurable (Z e) G(Fin n, p) :=
    fun e ↦ (measurable_of_finite (Z e)).aemeasurable
  have hZ_symm : ∀ e ∈ nonDiagSym2Finset (Fin n), ∀ᵐ G ∂G(Fin n, p), (Z e G).IsSymm :=
    fun e _ ↦ Filter.Eventually.of_forall fun G ↦ (elemEdgeMatrix_isSymm e).smul _
  have hZ_bdd : ∀ e ∈ nonDiagSym2Finset (Fin n), ∀ᵐ G ∂G(Fin n, p), ‖Z e G‖ ≤ (1 : ℝ) := by
    intro e _
    refine Filter.Eventually.of_forall fun G ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |indEdge e G - (p : ℝ)| ≤ 1 := by
      dsimp only [indEdge]
      split_ifs
      · rw [abs_of_nonneg (sub_nonneg.mpr p.2.2)]; linarith [p.2.1]
      · rw [zero_sub, abs_neg, abs_of_nonneg p.2.1]; exact p.2.2
    exact (mul_le_mul habs (norm_elemEdgeMatrix_le_one e) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hedge_prob : ∀ e ∈ nonDiagSym2Finset (Fin n),
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) | e ∈ G.edgeSet} = (p : ℝ) := fun e he ↦ by
    rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom (Fin n) p]
    exact inhomogeneousRandomMeasure_real_edge_mem (fun _ ↦ p) (mem_nonDiagSym2Finset_iff.mp he)
  have hind_eq : ∀ e : Sym2 (Fin n),
      indEdge e = Set.indicator {G : SimpleGraph (Fin n) | e ∈ G.edgeSet} (fun _ ↦ (1 : ℝ)) := by
    intro e; ext G; by_cases he : e ∈ G.edgeSet <;> simp [indEdge, he]
  have hZ_mean : ∀ e ∈ nonDiagSym2Finset (Fin n), ∫ G, Z e G ∂G(Fin n, p) = 0 := by
    intro e he
    change ∫ G, (indEdge e G - (p : ℝ)) • elemEdgeMatrix e ∂G(Fin n, p) = 0
    rw [integral_smul_const, integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul, hind_eq e, integral_indicator_const _ (Set.toFinite _).measurableSet,
      smul_eq_mul, mul_one, hedge_prob e he, sub_self, zero_smul]
  let cV : ℝ := ((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hcV_pos : 0 < cV := by
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    positivity
  let V : Matrix (Fin n) (Fin n) ℝ := cV • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hV_psd : V.PosSemidef := PosDef.one.posSemidef.smul hcV_pos.le
  have hV_ne : V ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) h0
    simp [V] at h00; linarith
  have hZ_sq_int : ∀ e ∈ nonDiagSym2Finset (Fin n),
      ∫ G, (Z e G) ^ 2 ∂G(Fin n, p) = ((p : ℝ) * (1 - (p : ℝ))) • (elemEdgeMatrix e) ^ 2 := by
    intro e he
    have hsq : ∀ G : SimpleGraph (Fin n),
        (Z e G) ^ 2 = ((indEdge e G - (p : ℝ)) ^ 2) • (elemEdgeMatrix e) ^ 2 := fun G ↦ by
      dsimp only [Z]
      rw [sq (indEdge e G - (p : ℝ)), sq (_ • _), Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← sq (elemEdgeMatrix e)]
    have hlin : ∀ G : SimpleGraph (Fin n),
        (indEdge e G - (p : ℝ)) ^ 2 = (1 - 2 * (p : ℝ)) * indEdge e G + (p : ℝ) ^ 2 := fun G ↦ by
      dsimp only [indEdge]; split_ifs <;> ring
    simp_rw [hsq, integral_smul_const, hlin]
    congr 1
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hind_eq e,
      integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
      hedge_prob e he]
    ring
  have hV_le : ∑ e ∈ nonDiagSym2Finset (Fin n), ∫ G, (Z e G) ^ 2 ∂G(Fin n, p) ≤ V := by
    rw [Finset.sum_congr rfl hZ_sq_int, ← Finset.smul_sum, sum_elemEdgeMatrix_sq, smul_smul]
    exact (congrArg (· • (1 : Matrix (Fin n) (Fin n) ℝ)) (by dsimp only [cV]; ring)).le
  have hV_norm : ‖V‖ = cV := by
    rw [show V = cV • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl, norm_smul,
      Real.norm_of_nonneg hcV_pos.le, ← PosDef.one.posSemidef.lambdaMax_eq_norm,
      Matrix.lambdaMax_one, mul_one]
  have hV_dim : V.intrinsicDim = (n : ℝ) := by
    rw [show V = cV • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl,
      Matrix.intrinsicDim_smul_of_pos _ hcV_pos, Matrix.intrinsicDim_one, Fintype.card_fin]
  have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas zero_le_one hZ_symm hZ_mean
    hZ_bdd hV_psd hV_le hs (Or.inr hV_ne)
  simp_rw [hsum_eq]
  simpa only [hV_dim, hV_norm, one_mul, cV] using hbern

/-- High-probability `O(√(n log n))` operator-norm concentration for the centered adjacency matrix
`G.adjMatrix ℝ - (p : ℝ) • J_off` of `G(Fin n, p)` (`0 < p < 1`). -/
theorem exists_const_tendsto_binomialRandom_adjMatrix_sub
    {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ‖@SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ -
            (p : ℝ) • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)‖ ≤
            C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      atTop (nhds 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have htail : Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
            ‖@SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ -
              (p : ℝ) • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)‖})
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 20] with n hn
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      set s : ℝ := 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
      have hs_nonneg : 0 ≤ s := by positivity
      rw [Real.norm_of_nonneg measureReal_nonneg]
      refine (binomialRandom_real_adjMatrix_sub_smul_ge_le hn2 hp0 hp1 hs_nonneg).trans ?_
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hn_pos]
      have hs_le : s ≤ 4 * (n : ℝ) := by
        have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hlog_le_n hn_pos.le
        have hsqrt := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hn_pos.le)
        linarith
      have hvar_le : ((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ≤ (n : ℝ) / 4 := by
        have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hpq : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
        nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]
      have hdenom_pos : 0 < ((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + s / 3 := by
        have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
        positivity
      have hs_sq : s ^ 2 / 2 = 8 * (n : ℝ) * Real.log (n : ℝ) := by
        simp only [s]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hexp_le : -(s ^ 2 / 2) / (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + s / 3) ≤
          -(2 * Real.log (n : ℝ)) := by
        rw [neg_div, neg_le_neg_iff, hs_sq, le_div_iff₀ hdenom_pos]; nlinarith
      have hpow : Real.exp (-(2 * Real.log (n : ℝ))) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.exp_neg,
          show 2 * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      calc 4 * (n : ℝ) *
            Real.exp (-(s ^ 2 / 2) / (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + s / 3))
          ≤ 4 * (n : ℝ) * Real.exp (-(2 * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
        _ = 4 / (n : ℝ) := by rw [hpow]; field_simp [hn_pos.ne']
    · have h0 := (tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h0
      exact h0.congr fun n ↦ by simp [div_eq_mul_inv]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (G(Fin n, p)).real
      {G : SimpleGraph (Fin n) |
        4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          ‖@SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ -
            (p : ℝ) • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)‖})
      atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  have huniv : ({G : SimpleGraph (Fin n) |
        ‖@SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ -
          (p : ℝ) • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)‖ ≤
          4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))}ᶜ) ⊆
      {G : SimpleGraph (Fin n) |
        4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          ‖@SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ -
            (p : ℝ) • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)‖} := by
    intro G hG
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
    exact hG.le
  have hle := measureReal_mono (μ := G(Fin n, p)) huniv (measure_ne_top _ _)
  rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at hle
  linarith

end AdjacencyConcentration

/-! ### 3. Deterministic Spectral Contraction -/

section DeterministicContraction

private lemma norm_vecMul_le_l2_opNorm_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (v ᵥ* A)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
  have hmul : WithLp.toLp 2 (v ᵥ* A) = Matrix.toEuclideanLin Aᵀ (WithLp.toLp 2 v) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toLpLin_apply, Matrix.mulVec_transpose]
  rw [hmul, ← Matrix.l2_opNorm_conjTranspose (A := A), conjTranspose_eq_transpose_of_trivial]
  exact Aᵀ.l2_opNorm_mulVec (WithLp.toLp 2 v)

private lemma norm_adjMatrix_le_max_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {dmax : ℝ} (hdmax : 0 ≤ dmax) (hdeg : ∀ u : Fin n, ((G.neighborSet u).ncard : ℝ) ≤ dmax) :
    ‖G.adjMatrix ℝ‖ ≤ dmax := by
  have hA : (G.adjMatrix ℝ).IsHermitian :=
    isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hdmax).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs]
  set x : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis k
  have hx_norm : ‖x‖ = 1 := hA.eigenvectorBasis.norm_eq_one k
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; linarith
  have heig : G.adjMatrix ℝ *ᵥ x.ofLp = hA.eigenvalues k • x.ofLp := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis k
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    have : IsEmpty (Fin n) := Finset.univ_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    exact hx_ne (Subsingleton.elim _ _)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun u : Fin n ↦ |x.ofLp u|) hnonempty
  have hxi_pos : 0 < |x.ofLp i| := by
    by_contra h0
    have hxi0 : |x.ofLp i| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    exact hx_ne (by ext j; exact abs_eq_zero.mp (le_antisymm (hxi0 ▸ hi j (Finset.mem_univ j))
      (abs_nonneg _)))
  have hrow : |hA.eigenvalues k| * |x.ofLp i| ≤ ((G.neighborSet i).ncard : ℝ) * |x.ofLp i| := by
    have heval : (G.adjMatrix ℝ *ᵥ x.ofLp) i = hA.eigenvalues k * x.ofLp i := by
      rw [heig, Pi.smul_apply, smul_eq_mul]
    rw [← abs_mul, ← heval]
    simp only [mulVec, dotProduct, G.adjMatrix_apply]
    calc |∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * x.ofLp j|
        ≤ ∑ j : Fin n, |(if G.Adj i j then (1 : ℝ) else 0) * x.ofLp j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * |x.ofLp i| :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [simpa using hi j (Finset.mem_univ j); simp]
      _ = ((G.neighborSet i).ncard : ℝ) * |x.ofLp i| := by
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_boole, ncard_neighborSet_eq_degree G i, ← G.card_neighborFinset_eq_degree]
          congr 2; ext j; simp [G.mem_neighborFinset]
  exact (le_of_mul_le_mul_right hrow hxi_pos).trans (hdeg i)

private lemma vecMul_hollowAllOnes_of_sum_zero {n : ℕ} {v : Fin n → ℝ}
    (hv0 : ∑ i : Fin n, v i = 0) :
    v ᵥ* Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1) = -v := by
  ext j
  simp only [vecMul, dotProduct, Matrix.of_apply, Pi.neg_apply]
  have hterm : ∀ i : Fin n,
      v i * (if i = j then (0 : ℝ) else 1) = v i - (if i = j then v i else 0) := fun i ↦ by
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j v,
    ite_eq_left (Finset.mem_univ j), hv0, zero_sub]

/-- **Spectral-theorem bound on `‖v ᵥ* A‖₂` via a nearly constant top unit eigenvector**:
for a real symmetric matrix `A`, a unit eigenvector `φ` with eigenvalue `λ₁`, an orthogonal
operator-norm bound `λ₂ ≥ 0` on `{w | ⟪φ, w⟫ = 0}`, and entrywise delocalization
`∀ i, |φ i - 1 / √n| ≤ ε`, every mean-zero row vector `v` (`∑ i, v i = 0`) satisfies
`‖v ᵥ* A‖₂ ≤ √(λ₁ ^ 2 * (n * ε ^ 2) + λ₂ ^ 2) * ‖v‖₂`. -/
theorem norm_vecMul_symm_le_of_top_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {φ : Fin n → ℝ} (hφ_norm : ‖WithLp.toLp 2 φ‖ = 1)
    {lam1 lam2 ε : ℝ} (hlam2 : 0 ≤ lam2)
    (hφ_eig : A *ᵥ φ = lam1 • φ)
    (horth : ∀ w : Fin n → ℝ, (∑ i : Fin n, φ i * w i) = 0 →
      ‖WithLp.toLp 2 (A *ᵥ w)‖ ≤ lam2 * ‖WithLp.toLp 2 w‖)
    (hdeloc : ∀ i : Fin n, |φ i - (Real.sqrt (n : ℝ))⁻¹| ≤ ε)
    {v : Fin n → ℝ} (hv0 : ∑ i : Fin n, v i = 0) :
    ‖WithLp.toLp 2 (v ᵥ* A)‖ ≤
      Real.sqrt (lam1 ^ 2 * ((n : ℝ) * ε ^ 2) + lam2 ^ 2) * ‖WithLp.toLp 2 v‖ := by
  set α : ℝ := ∑ i : Fin n, φ i * v i
  let w : Fin n → ℝ := fun i ↦ v i - α * φ i
  have hφ_sq : ∑ i : Fin n, φ i * φ i = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hφ_norm
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    simpa only [sq] using h
  have hw_orth : ∑ i : Fin n, φ i * w i = 0 := by
    simp only [w, mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin n, φ i * (α * φ i) = α * ∑ i : Fin n, φ i * φ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2, hφ_sq, mul_one, sub_self]
  have hv_eq : v = α • φ + w := by ext i; simp [w]
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = α ^ 2 + ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hexp : ∀ i : Fin n, (v i) ^ 2 = α ^ 2 * (φ i * φ i) + 2 * α * (φ i * w i) + (w i) ^ 2 :=
      fun i ↦ by dsimp only [w]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hφ_sq, hw_orth]; ring
  have hw_le : ‖WithLp.toLp 2 w‖ ≤ ‖WithLp.toLp 2 v‖ := by
    nlinarith [sq_nonneg α, norm_nonneg (WithLp.toLp 2 w), norm_nonneg (WithLp.toLp 2 v)]
  have hAv : v ᵥ* A = (lam1 * α) • φ + A *ᵥ w := by
    rw [← Matrix.mulVec_transpose, hA.eq, hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hφ_eig,
      smul_smul, mul_comm]
  have hAw_orth : ∑ i : Fin n, φ i * (A *ᵥ w) i = 0 := by
    change φ ⬝ᵥ (A *ᵥ w) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, hφ_eig,
      smul_dotProduct, smul_eq_mul]
    change lam1 * (∑ i : Fin n, φ i * w i) = 0
    rw [hw_orth, mul_zero]
  have hAv_sq : ‖WithLp.toLp 2 (v ᵥ* A)‖ ^ 2 =
      lam1 ^ 2 * α ^ 2 + ‖WithLp.toLp 2 (A *ᵥ w)‖ ^ 2 := by
    rw [hAv, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hexp : ∀ i : Fin n,
        (lam1 * α * φ i + (A *ᵥ w) i) ^ 2 =
          (lam1 ^ 2 * α ^ 2) * (φ i * φ i) + 2 * (lam1 * α) * (φ i * (A *ᵥ w) i) +
            ((A *ᵥ w) i) ^ 2 := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hφ_sq, hAw_orth]; ring
  have hα_sq : α ^ 2 ≤ ((n : ℝ) * ε ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hα_shift : α = ∑ i : Fin n, (φ i - (Real.sqrt (n : ℝ))⁻¹) * v i := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hv0, mul_zero, sub_zero, α]
    rw [hα_shift]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ φ i - (Real.sqrt (n : ℝ))⁻¹) v
    have hdiff_sq : ∑ i : Fin n, (φ i - (Real.sqrt (n : ℝ))⁻¹) ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
      calc ∑ i : Fin n, (φ i - (Real.sqrt (n : ℝ))⁻¹) ^ 2
          ≤ ∑ _i : Fin n, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdeloc i) 2
        _ = (n : ℝ) * ε ^ 2 := by simp
    have hv_norm_sq : ∑ i : Fin n, (v i) ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hv_norm_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _))
  have hAw_sq : ‖WithLp.toLp 2 (A *ᵥ w)‖ ^ 2 ≤ lam2 ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      ((horth w hw_orth).trans (mul_le_mul_of_nonneg_left hw_le hlam2)) 2
  have htotal : ‖WithLp.toLp 2 (v ᵥ* A)‖ ^ 2 ≤
      (lam1 ^ 2 * ((n : ℝ) * ε ^ 2) + lam2 ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [hAv_sq]; nlinarith [sq_nonneg lam1]
  have hrhs_nn : 0 ≤ Real.sqrt (lam1 ^ 2 * ((n : ℝ) * ε ^ 2) + lam2 ^ 2) * ‖WithLp.toLp 2 v‖ :=
    by positivity
  have hrhs_sq :
      (Real.sqrt (lam1 ^ 2 * ((n : ℝ) * ε ^ 2) + lam2 ^ 2) * ‖WithLp.toLp 2 v‖) ^ 2 =
        (lam1 ^ 2 * ((n : ℝ) * ε ^ 2) + lam2 ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (v ᵥ* A))]

/-- **Deterministic `D⁻¹ = D₁ + D₂` spectral contraction on mean-zero row vectors**: if `n ≥ 3`,
every vertex degree satisfies `|deg(u) - n * p| ≤ c_deg * √(n * log n)` and `n * p / 2 ≤ deg(u)`,
and `‖G.adjMatrix ℝ - p • J_off‖ ≤ c_A * √(n * log n)`, then for every mean-zero row vector
`v : Fin n → ℝ` (`∑ i, v i = 0`),
`‖v ᵥ* P‖₂ ≤ ((c_A + 1) / p + 2 * c_deg / p ^ 2) * (√(log n) / √n) * ‖v‖₂`. -/
theorem norm_vecMul_srwMatrix_le_of_deg_and_adj {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {p c_deg c_A : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcdeg : 0 ≤ c_deg) (hcA : 0 ≤ c_A)
    (hdeg_dev : ∀ u : Fin n,
      |((G.neighborSet u).ncard : ℝ) - (n : ℝ) * p| ≤
        c_deg * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
    (hdeg_lo : ∀ u : Fin n, (n : ℝ) * p / 2 ≤ ((G.neighborSet u).ncard : ℝ))
    (hadj : ‖G.adjMatrix ℝ - p • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)‖ ≤
      c_A * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
    {v : Fin n → ℝ} (hv0 : ∑ i : Fin n, v i = 0) :
    ‖WithLp.toLp 2 (v ᵥ* srwTransitionMatrix G)‖ ≤
      ((c_A + 1) / p + 2 * c_deg / p ^ 2) *
        (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * ‖WithLp.toLp 2 v‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_prod : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
      Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_mul hn_pos.le (Real.log (n : ℝ))
  let D2 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun u : Fin n ↦ ((G.neighborSet u).ncard : ℝ)⁻¹ - ((n : ℝ) * p)⁻¹
  have hvec_split : v ᵥ* srwTransitionMatrix G =
      ((n : ℝ) * p)⁻¹ • (v ᵥ* G.adjMatrix ℝ) + (v ᵥ* D2) ᵥ* G.adjMatrix ℝ := by
    have hD : Matrix.diagonal (fun u : Fin n ↦ ((G.neighborSet u).ncard : ℝ)⁻¹) =
        ((n : ℝ) * p)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + D2 := by
      ext i j; by_cases hij : i = j <;> [subst hij; simp [D2, hij]]
      simp [D2]
    rw [srwTransitionMatrix_eq_of_srwMatrix G, srwMatrix_eq_diagonal_inv_mul_adjMatrix G, hD,
      add_mul, Matrix.vecMul_add, Matrix.vecMul_vecMul]
    congr 1; simp [Matrix.vecMul_smul]
  have hvA_norm : ‖WithLp.toLp 2 (v ᵥ* G.adjMatrix ℝ)‖ ≤
      (c_A + 1) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * ‖WithLp.toLp 2 v‖ := by
    have hvA : v ᵥ* G.adjMatrix ℝ =
        v ᵥ* (G.adjMatrix ℝ - p • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)) -
          p • v := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_smul, vecMul_hollowAllOnes_of_sum_zero hv0, smul_neg,
        sub_neg_eq_add, add_sub_cancel_right]
    have htri : ‖WithLp.toLp 2 (v ᵥ* G.adjMatrix ℝ)‖ ≤
        ‖WithLp.toLp 2 (v ᵥ* (G.adjMatrix ℝ -
          p • Matrix.of (fun i j : Fin n ↦ if i = j then (0 : ℝ) else 1)))‖ +
          ‖WithLp.toLp 2 (p • v)‖ :=
      hvA ▸ norm_sub_le (WithLp.toLp 2 _) (WithLp.toLp 2 (p • v))
    have h1 := (norm_vecMul_le_l2_opNorm_mul _ v).trans
      (mul_le_mul_of_nonneg_right hadj (norm_nonneg _))
    have h2 : ‖WithLp.toLp 2 (p • v)‖ ≤
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * ‖WithLp.toLp 2 v‖ := by
      have hsmul : ‖WithLp.toLp 2 (p • v)‖ = p * ‖WithLp.toLp 2 v‖ := by
        change ‖p • WithLp.toLp 2 v‖ = _; rw [norm_smul, Real.norm_of_nonneg hp0.le]
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1le : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
      rw [hsmul]; exact mul_le_mul_of_nonneg_right (hp1.trans h1le) (norm_nonneg _)
    linarith
  have hterm1 : ‖WithLp.toLp 2 (((n : ℝ) * p)⁻¹ • (v ᵥ* G.adjMatrix ℝ))‖ ≤
      ((c_A + 1) / p) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * ‖WithLp.toLp 2 v‖ := by
    have hsmul : ‖WithLp.toLp 2 (((n : ℝ) * p)⁻¹ • (v ᵥ* G.adjMatrix ℝ))‖ =
        ((n : ℝ) * p)⁻¹ * ‖WithLp.toLp 2 (v ᵥ* G.adjMatrix ℝ)‖ := by
      change ‖((n : ℝ) * p)⁻¹ • WithLp.toLp 2 (v ᵥ* G.adjMatrix ℝ)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hsmul]
    refine (mul_le_mul_of_nonneg_left hvA_norm (by positivity)).trans_eq ?_
    rw [hsqrt_prod]; field_simp [hn_pos.ne', hp0.ne', hsqrt_n_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
  have hD2_norm : ‖D2‖ ≤
      (2 * c_deg / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun u ↦ ?_
    rw [Real.norm_eq_abs]
    have hdu_pos : 0 < ((G.neighborSet u).ncard : ℝ) := lt_of_lt_of_le (by positivity) (hdeg_lo u)
    have hnp_pos : 0 < (n : ℝ) * p := by positivity
    have hdiff : ((G.neighborSet u).ncard : ℝ)⁻¹ - ((n : ℝ) * p)⁻¹ =
        ((n : ℝ) * p - ((G.neighborSet u).ncard : ℝ)) /
          (((G.neighborSet u).ncard : ℝ) * ((n : ℝ) * p)) := by
      field_simp [hdu_pos.ne', hnp_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hdu_pos hnp_pos), abs_sub_comm]
    calc |((G.neighborSet u).ncard : ℝ) - (n : ℝ) * p| /
          (((G.neighborSet u).ncard : ℝ) * ((n : ℝ) * p))
        ≤ (c_deg * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) /
            (((n : ℝ) * p / 2) * ((n : ℝ) * p)) :=
          div_le_div₀ (by positivity) (hdeg_dev u) (by positivity)
            (mul_le_mul_of_nonneg_right (hdeg_lo u) hnp_pos.le)
      _ = (2 * c_deg / p ^ 2) *
            (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          rw [hsqrt_prod]; field_simp [hn_pos.ne', hp0.ne', hsqrt_n_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
  have hA_norm : ‖G.adjMatrix ℝ‖ ≤ (n : ℝ) :=
    norm_adjMatrix_le_max_deg G hn_pos.le fun u ↦ by exact_mod_cast (ncard_neighborSet_le G) u
  have hterm2 : ‖WithLp.toLp 2 ((v ᵥ* D2) ᵥ* G.adjMatrix ℝ)‖ ≤
      (2 * c_deg / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) *
        ‖WithLp.toLp 2 v‖ := by
    calc ‖WithLp.toLp 2 ((v ᵥ* D2) ᵥ* G.adjMatrix ℝ)‖
        ≤ ‖G.adjMatrix ℝ‖ * (‖D2‖ * ‖WithLp.toLp 2 v‖) :=
          (norm_vecMul_le_l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_left (norm_vecMul_le_l2_opNorm_mul D2 v) (norm_nonneg _))
      _ ≤ (n : ℝ) * (((2 * c_deg / p ^ 2) *
            (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)))) *
            ‖WithLp.toLp 2 v‖) :=
          mul_le_mul hA_norm (mul_le_mul_of_nonneg_right hD2_norm (norm_nonneg _))
            (by positivity) hn_pos.le
      _ = (2 * c_deg / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) *
            ‖WithLp.toLp 2 v‖ := by field_simp [hn_pos.ne', hsqrt_n_pos.ne']
  calc ‖WithLp.toLp 2 (v ᵥ* srwTransitionMatrix G)‖
      ≤ ‖WithLp.toLp 2 (((n : ℝ) * p)⁻¹ • (v ᵥ* G.adjMatrix ℝ))‖ +
          ‖WithLp.toLp 2 ((v ᵥ* D2) ᵥ* G.adjMatrix ℝ)‖ :=
        hvec_split ▸ norm_add_le (WithLp.toLp 2 _) (WithLp.toLp 2 _)
    _ ≤ ((c_A + 1) / p + 2 * c_deg / p ^ 2) *
          (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * ‖WithLp.toLp 2 v‖ := by
        linarith [hterm1, hterm2]

end DeterministicContraction

/-! ### 4. High-Probability Degree Concentration and Technical Lemma in `G(Fin n, p)` -/

section HighProbContraction

private lemma degree_bad_compl_subset {n : ℕ}
    [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] (hn : 20 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hln : Real.log (n : ℝ) / (n : ℝ) < (p : ℝ) ^ 2 / 100) :
    let μ : ℝ := ((n - 1 : ℕ) : ℝ) * (p : ℝ)
    let δ : ℝ := 3 * Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ)))
    {G : SimpleGraph (Fin n) |
      (∀ u : Fin n, |((G.neighborSet u).ncard : ℝ) - (n : ℝ) * (p : ℝ)| ≤
          4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
      (∀ u : Fin n, (n : ℝ) * (p : ℝ) / 2 ≤ ((G.neighborSet u).ncard : ℝ))}ᶜ ⊆
      {G : SimpleGraph (Fin n) | (1 + δ) * μ ≤ (G.maxDegree : ℝ)} ∪
        {G : SimpleGraph (Fin n) | (G.minDegree : ℝ) ≤ (1 - δ) * μ} := by
  intro μ δ G hG
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]; linarith [Real.exp_one_lt_d9]
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hδμ_le : δ * μ ≤ 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hμ_le : μ ≤ (n : ℝ) * (p : ℝ) := by
      have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      dsimp only [μ]; nlinarith
    have hnp : 0 < (n : ℝ) * (p : ℝ) := by positivity
    have hprod : δ * ((n : ℝ) * (p : ℝ)) =
        3 * Real.sqrt ((p : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) := by
      dsimp only [δ]
      calc 3 * Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ))) * ((n : ℝ) * (p : ℝ))
          = 3 * (Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ))) *
              Real.sqrt (((n : ℝ) * (p : ℝ)) ^ 2)) := by rw [Real.sqrt_sq hnp.le]; ring
        _ = 3 * Real.sqrt ((Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ))) *
              ((n : ℝ) * (p : ℝ)) ^ 2) := by rw [← Real.sqrt_mul (by positivity)]
        _ = 3 * Real.sqrt ((p : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) := by
            congr 2; field_simp [hnp.ne']
    have hple1 : Real.sqrt ((p : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) ≤
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
      nlinarith [p.2.2]
    calc δ * μ ≤ δ * ((n : ℝ) * (p : ℝ)) := mul_le_mul_of_nonneg_left hμ_le hδ_nonneg
      _ ≤ 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by linarith
  have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
    exact p.2.2.trans h1
  have hnp_sub_μ : (n : ℝ) * (p : ℝ) - μ = (p : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp only [μ]; rw [hcast]; ring
  by_contra hneither
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hneither
  rcases hneither with ⟨hmax, hmin⟩
  apply hG
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · have hdu_le : ((G.neighborSet u).ncard : ℝ) ≤ (G.maxDegree : ℝ) := by
      rw [ncard_neighborSet_eq_degree G u]; exact_mod_cast G.degree_le_maxDegree u
    have hdu_ge : (G.minDegree : ℝ) ≤ ((G.neighborSet u).ncard : ℝ) := by
      rw [ncard_neighborSet_eq_degree G u]; exact_mod_cast G.minDegree_le_degree u
    rw [abs_le]; constructor <;> linarith
  · have hdu_ge : (G.minDegree : ℝ) ≤ ((G.neighborSet u).ncard : ℝ) := by
      rw [ncard_neighborSet_eq_degree G u]; exact_mod_cast G.minDegree_le_degree u
    have h4 : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * (p : ℝ) / 2 := by
      have hsq : (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 ≤
          ((n : ℝ) * (p : ℝ) / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have := (div_lt_iff₀ hn_pos).mp hln
        nlinarith
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
    linarith

private lemma tendsto_binomialRandom_degree_concentration {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (∀ u : Fin n, |((G.neighborSet u).ncard : ℝ) - (n : ℝ) * (p : ℝ)| ≤
              4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
          (∀ u : Fin n, (n : ℝ) * (p : ℝ) / 2 ≤ ((G.neighborSet u).ncard : ℝ))})
      atTop (nhds 1) := by
  classical
  have hbad : Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (∀ u : Fin n, |((G.neighborSet u).ncard : ℝ) - (n : ℝ) * (p : ℝ)| ≤
              4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
          (∀ u : Fin n, (n : ℝ) * (p : ℝ) / 2 ≤ ((G.neighborSet u).ncard : ℝ))}ᶜ)
      atTop (nhds 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp
    have hsmall : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < (p : ℝ) ^ 2 / 100 :=
      (tendsto_order.mp hlog_div).2 _ (by positivity)
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 20, hsmall] with n hn hln
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      have hlog_ge_one : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        rw [Real.le_log_iff_exp_le hn_pos]; linarith [Real.exp_one_lt_d9]
      set μ : ℝ := ((n - 1 : ℕ) : ℝ) * (p : ℝ)
      have hμ_lo : (n : ℝ) * (p : ℝ) / 2 ≤ μ := by
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        dsimp only [μ]; rw [hcast]; nlinarith
      set δ : ℝ := 3 * Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ)))
      have hδ_nonneg : 0 ≤ δ := by positivity
      have hδ_le_third : δ ≤ 1 / 3 := by
        have hsq : (Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ)))) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by positivity),
            show Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ)) =
              (Real.log (n : ℝ) / (n : ℝ)) / (p : ℝ) by ring, div_le_iff₀ hp0]
          nlinarith [p.2.2]
        have hsqrt : Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ))) ≤ 1 / 9 := by
          nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ)))]
        linarith
      have hμδ2 : 9 / 2 * Real.log (n : ℝ) ≤ μ * δ ^ 2 := by
        have hδ2 : δ ^ 2 = 9 * (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ))) := by
          dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
        have hnp : 0 < (n : ℝ) * (p : ℝ) := by positivity
        rw [hδ2]
        calc 9 / 2 * Real.log (n : ℝ)
            = ((n : ℝ) * (p : ℝ) / 2) * (9 * (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ)))) := by
              field_simp [hnp.ne']
          _ ≤ μ * (9 * (Real.log (n : ℝ) / ((n : ℝ) * (p : ℝ)))) :=
              mul_le_mul_of_nonneg_right hμ_lo (by positivity)
      have hhi := binomialRandom_real_maxDegree_ge_le_exp (V := Fin n) p hδ_nonneg
      have hlo := binomialRandom_real_minDegree_le_le_exp (V := Fin n) p hδ_nonneg
      simp only [Fintype.card_fin] at hhi hlo
      have hpow : Real.exp (-(2 * Real.log (n : ℝ))) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.exp_neg,
          show 2 * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      have hexp_hi : Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
        have hden_pos : 0 < 2 + 2 * δ / 3 := by linarith
        have harg : -μ * δ ^ 2 / (2 + 2 * δ / 3) ≤ -(2 * Real.log (n : ℝ)) := by
          rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]; nlinarith
        exact hpow ▸ Real.exp_le_exp.mpr harg
      have hexp_lo : Real.exp (-μ * δ ^ 2 / 2) ≤ ((n : ℝ) ^ 2)⁻¹ :=
        hpow ▸ Real.exp_le_exp.mpr (by linarith)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      calc (G(Fin n, p)).real _
          ≤ (G(Fin n, p)).real
              ({G : SimpleGraph (Fin n) | (1 + δ) * μ ≤ (G.maxDegree : ℝ)} ∪
                {G : SimpleGraph (Fin n) | (G.minDegree : ℝ) ≤ (1 - δ) * μ}) :=
            measureReal_mono (degree_bad_compl_subset hn hp0 hln) (measure_ne_top _ _)
        _ ≤ (n : ℝ) * Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) +
              (n : ℝ) * Real.exp (-μ * δ ^ 2 / 2) :=
            (measureReal_union_le _ _).trans (add_le_add hhi hlo)
        _ ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ + (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
            add_le_add (mul_le_mul_of_nonneg_left hexp_hi hn_pos.le)
              (mul_le_mul_of_nonneg_left hexp_lo hn_pos.le)
        _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    · have h0 := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h0
      exact h0.congr fun n ↦ by simp [div_eq_mul_inv]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) -
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (∀ u : Fin n, |((G.neighborSet u).ncard : ℝ) - (n : ℝ) * (p : ℝ)| ≤
              4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
          (∀ u : Fin n, (n : ℝ) * (p : ℝ) / 2 ≤ ((G.neighborSet u).ncard : ℝ))}ᶜ)
      atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  exact h1.congr fun _ ↦ by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, sub_sub_cancel]

private lemma tendsto_inter_one {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {μ : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (μ n)]
    {A B : ∀ n, Set (α n)} (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (nhds 1))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) atTop (nhds 1) := by
  have hlo : Tendsto (fun n ↦ (μ n).real (A n) + (μ n).real (B n) - 1) atTop (nhds 1) := by
    have h := (hA.add hB).sub (tendsto_const_nhds (x := (1 : ℝ))); norm_num at h; exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  have hcompl : (μ n).real (A n ∩ B n)ᶜ ≤ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ :=
    Set.compl_inter (A n) (B n) ▸ measureReal_union_le _ _
  rw [probReal_compl_eq_one_sub ((hAm n).inter (hBm n)),
    probReal_compl_eq_one_sub (hAm n), probReal_compl_eq_one_sub (hBm n)] at hcompl
  linarith

/-- **High-probability spectral contraction** for `G(Fin n, p)` with fixed `0 < (p : ℝ) < 1`:
there exists `c_p > 0` such that with probability tending to `1` as `n → ∞`, every vertex has
positive degree and every mean-zero row vector `v : Fin n → ℝ` satisfies
`‖v ᵥ* P‖₂ ≤ c_p * (√(log n) / √n) * ‖v‖₂`. -/
theorem exists_const_tendsto_binomialRandom_lem_tech {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c_p > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
          ∀ v : Fin n → ℝ, ∑ i : Fin n, v i = 0 →
            ‖WithLp.toLp 2 (v ᵥ* srwTransitionMatrix G)‖ ≤
              c_p * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * ‖WithLp.toLp 2 v‖})
      atTop (nhds 1) := by
  classical
  obtain ⟨c_A, hcA_pos, hadj⟩ := exists_const_tendsto_binomialRandom_adjMatrix_sub hp0 hp1
  have hinter := tendsto_inter_one (fun _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) (tendsto_binomialRandom_degree_concentration hp0) hadj
  refine ⟨(c_A + 1) / (p : ℝ) + 2 * 4 / (p : ℝ) ^ 2, by positivity, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine measureReal_mono (fun G hG ↦ ⟨fun u ↦ ?_, fun _ hv0 ↦
    norm_vecMul_srwMatrix_le_of_deg_and_adj hn G hp0 p.2.2 (by norm_num) hcA_pos.le hG.1.1 hG.1.2
      hG.2 hv0⟩) (measure_ne_top _ _)
  exact Nat.succ_le_of_lt (by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2) (hG.1.2 u))

end HighProbContraction

/-! ### 5. Inductive $\ell^2$ and Cauchy–Schwarz $\ell^1$ Random Walk Mixing -/

section Mixing

private lemma norm_srwStepDist_one_sub_stationary_le {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) {p : ℝ} (hp0 : 0 < p)
    (hdeg_lo : ∀ u : Fin n, (n : ℝ) * p / 2 ≤ ((G.neighborSet u).ncard : ℝ)) (v : Fin n) :
    ‖WithLp.toLp 2 (srwStepDist G v 1 - srwStationaryDist G)‖ ≤
      (2 * Real.sqrt (2 / p)) / Real.sqrt (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg_pos : ∀ u : Fin n, 0 < (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2) (hdeg_lo u)
  have hE_pos : 1 ≤ G.edgeSet.ncard := by
    have hv_le := Finset.single_le_sum (f := fun u : Fin n ↦ (G.neighborSet u).ncard)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have hpos := lt_of_lt_of_le (hdeg_pos v)
      (hv_le.trans_eq (sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet G))
    omega
  have hμ1 : ‖WithLp.toLp 2 (srwStepDist G v 1)‖ ≤ Real.sqrt (2 / p) / Real.sqrt (n : ℝ) := by
    have hsq : ‖WithLp.toLp 2 (srwStepDist G v 1)‖ ^ 2 = ((G.neighborSet v).ncard : ℝ)⁻¹ := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [srwStepDist_succ, srwStepDist_zero, Real.norm_eq_abs, sq_abs]
      have hentry : ∀ u : Fin n,
          (Pi.single v (1 : ℝ) ᵥ* srwTransitionMatrix G) u = G.srwMatrix v u := fun u ↦ by
        rw [srwTransitionMatrix_eq_of_srwMatrix G]
        simp [vecMul, dotProduct, Pi.single_apply]
      simp_rw [hentry]
      have hsum : ∑ u : Fin n, (G.srwMatrix v u) ^ 2 =
          ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ)⁻¹) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
        · exact Finset.sum_congr rfl fun u hu ↦ by
            rw [G.srwMatrix_of_adj ((G.mem_neighborFinset v u).mp hu)]
        · intro u _ hu
          rw [G.srwMatrix_of_not_adj (fun h ↦ hu ((G.mem_neighborFinset v u).mpr h)),
            zero_pow (by norm_num)]
      rw [hsum, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
        ← (ncard_neighborSet_eq_degree G) v]
      have hdv : ((G.neighborSet v).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg_pos v).ne'
      field_simp [hdv]
    have hle_sq : ‖WithLp.toLp 2 (srwStepDist G v 1)‖ ^ 2 ≤
        (Real.sqrt (2 / p) / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [hsq, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le,
        inv_eq_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr (hdeg_pos v)) hn_pos, div_eq_mul_inv]
      have := hdeg_lo v; field_simp [hp0.ne']; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (srwStepDist G v 1)),
      div_nonneg (Real.sqrt_nonneg (2 / p)) (Real.sqrt_nonneg (n : ℝ))]
  have hπ : ‖WithLp.toLp 2 (srwStationaryDist G)‖ ≤ Real.sqrt (2 / p) / Real.sqrt (n : ℝ) := by
    have hπ_nn : ∀ u : Fin n, 0 ≤ srwStationaryDist G u := srwStationaryDist_nonneg G
    have h2E_lo : (n : ℝ) * ((n : ℝ) * p / 2) ≤ 2 * (G.edgeSet.ncard : ℝ) := by
      have hsum : (∑ u : Fin n, ((G.neighborSet u).ncard : ℝ)) = 2 * (G.edgeSet.ncard : ℝ) := by
        exact_mod_cast (sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet G)
      rw [← hsum]
      exact (by simp : (n : ℝ) * ((n : ℝ) * p / 2) = ∑ _u : Fin n, ((n : ℝ) * p / 2)).trans_le
        (Finset.sum_le_sum fun u _ ↦ hdeg_lo u)
    have hπ_max : ∀ u : Fin n, srwStationaryDist G u ≤ 2 / ((n : ℝ) * p) := fun u ↦ by
      rw [srwStationaryDist_def]
      have hdu_le : ((G.neighborSet u).ncard : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (ncard_neighborSet_le G) u
      exact (div_le_div₀ hn_pos.le hdu_le (by positivity) h2E_lo).trans_eq
        (by field_simp [hn_pos.ne', hp0.ne'])
    have hπ_sq : ‖WithLp.toLp 2 (srwStationaryDist G)‖ ^ 2 ≤
        (Real.sqrt (2 / p) / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
      simp only [Real.norm_eq_abs, sq_abs]
      calc ∑ u : Fin n, (srwStationaryDist G u) ^ 2
          ≤ ∑ u : Fin n, (2 / ((n : ℝ) * p)) * srwStationaryDist G u :=
            Finset.sum_le_sum fun u _ ↦ by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hπ_max u) (hπ_nn u)
        _ = (2 / p) / (n : ℝ) := by
            rw [← Finset.mul_sum, sum_srwStationaryDist hE_pos, mul_one]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 (srwStationaryDist G)),
      div_nonneg (Real.sqrt_nonneg (2 / p)) (Real.sqrt_nonneg (n : ℝ))]
  calc ‖WithLp.toLp 2 (srwStepDist G v 1 - srwStationaryDist G)‖
      = ‖WithLp.toLp 2 (srwStepDist G v 1) - WithLp.toLp 2 (srwStationaryDist G)‖ := rfl
    _ ≤ ‖WithLp.toLp 2 (srwStepDist G v 1)‖ + ‖WithLp.toLp 2 (srwStationaryDist G)‖ :=
        norm_sub_le _ _
    _ ≤ Real.sqrt (2 / p) / Real.sqrt (n : ℝ) + Real.sqrt (2 / p) / Real.sqrt (n : ℝ) :=
        add_le_add hμ1 hπ
    _ = (2 * Real.sqrt (2 / p)) / Real.sqrt (n : ℝ) := by ring

/-- **Deterministic inductive $\ell^2$ mixing bound**: if `n ≥ 1`, every vertex degree is at least
`n * p / 2`, and `G` satisfies mean-zero contraction with constant `c_p ≥ 0`, then for every
starting vertex `v : Fin n` and every `k ≥ 1`,
`‖μ_k - π‖₂ ≤ (2 * √(2 / p)) * c_p ^ (k - 1) * ((log n) ^ ((k - 1) / 2) / n ^ (k / 2))`. -/
theorem norm_srwStepDist_sub_stationary_le {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) {p c_p : ℝ} (hp0 : 0 < p) (hcp : 0 ≤ c_p)
    (hdeg_lo : ∀ u : Fin n, (n : ℝ) * p / 2 ≤ ((G.neighborSet u).ncard : ℝ))
    (hlog : 0 ≤ Real.log (n : ℝ))
    (hcontract : ∀ w : Fin n → ℝ, ∑ i : Fin n, w i = 0 →
      ‖WithLp.toLp 2 (w ᵥ* srwTransitionMatrix G)‖ ≤
        c_p * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * ‖WithLp.toLp 2 w‖)
    (v : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 2 (srwStepDist G v k - srwStationaryDist G)‖ ≤
      (2 * Real.sqrt (2 / p)) * c_p ^ (k - 1) *
        ((Real.log (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2) / (n : ℝ) ^ ((k : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg_pos : ∀ u : Fin n, 0 < (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2) (hdeg_lo u)
  have hE_pos : 1 ≤ G.edgeSet.ncard := by
    have hv_le := Finset.single_le_sum (f := fun u : Fin n ↦ (G.neighborSet u).ncard)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have hpos := lt_of_lt_of_le (hdeg_pos v)
      (hv_le.trans_eq (sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet G))
    omega
  have hbase := norm_srwStepDist_one_sub_stationary_le hn G hp0 hdeg_lo v
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp only [zero_add, Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_div,
      Real.rpow_zero, Nat.cast_one]
    rw [← Real.sqrt_eq_rpow]
    simpa only [mul_one_div] using hbase
  | succ m ih =>
    have hstep : (srwStepDist G) v (m + 1 + 1) - srwStationaryDist G =
        (srwStepDist G v (m + 1) - srwStationaryDist G) ᵥ* srwTransitionMatrix G := by
      rw [srwStepDist_succ, Matrix.sub_vecMul,
        srwStationaryDist_vecMul_srwTransitionMatrix hdeg_pos]
    have hzero : ∑ i : Fin n, (srwStepDist G v (m + 1) - srwStationaryDist G) i = 0 := by
      rw [show (∑ i : Fin n, (srwStepDist G v (m + 1) - srwStationaryDist G) i) =
          (∑ i : Fin n, srwStepDist G v (m + 1) i) - ∑ i : Fin n, srwStationaryDist G i from
        Finset.sum_sub_distrib _ _, sum_srwStepDist G hdeg_pos, sum_srwStationaryDist hE_pos,
        sub_self]
    have h1 := hstep ▸ hcontract _ hzero
    refine (h1.trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    simp only [Nat.add_sub_cancel]
    have hlog_pow :
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((m : ℝ) / 2) =
          (Real.log (n : ℝ)) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rcases hlog.eq_or_lt with hlog0 | hlogpos
      · rw [← hlog0, Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_add hlogpos]; congr 1; push_cast; ring
    have hn_pow :
        (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) =
          (n : ℝ) ^ (((m + 1 + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; push_cast; ring
    rw [Real.sqrt_eq_rpow (Real.log (n : ℝ)), Real.sqrt_eq_rpow (n : ℝ), pow_succ]
    calc c_p * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ ((1 : ℝ) / 2)) *
          (2 * Real.sqrt (2 / p) * c_p ^ m *
            ((Real.log (n : ℝ)) ^ ((m : ℝ) / 2) / (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)))
        = 2 * Real.sqrt (2 / p) * (c_p ^ m * c_p) *
            (((Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((m : ℝ) / 2)) /
              ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2))) := by ring
      _ = 2 * Real.sqrt (2 / p) * (c_p ^ m * c_p) *
            ((Real.log (n : ℝ)) ^ (((m + 1 : ℕ) : ℝ) / 2) /
              (n : ℝ) ^ (((m + 1 + 1 : ℕ) : ℝ) / 2)) := by rw [hlog_pow, hn_pow]

/-- **Deterministic Cauchy–Schwarz $\ell^1$ mixing bound**: under the hypotheses of
`norm_srwStepDist_sub_stationary_le`, `∑ u, |μ_k u - π u| ≤ √n * ‖μ_k - π‖₂ ≤
(2 * √(2 / p)) * c_p ^ (k - 1) * (log n / n) ^ ((k - 1) / 2)`. -/
theorem sum_abs_srwStepDist_sub_stationary_le {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) {p c_p : ℝ} (hp0 : 0 < p) (hcp : 0 ≤ c_p)
    (hdeg_lo : ∀ u : Fin n, (n : ℝ) * p / 2 ≤ ((G.neighborSet u).ncard : ℝ))
    (hlog : 0 ≤ Real.log (n : ℝ))
    (hcontract : ∀ w : Fin n → ℝ, ∑ i : Fin n, w i = 0 →
      ‖WithLp.toLp 2 (w ᵥ* srwTransitionMatrix G)‖ ≤
        c_p * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * ‖WithLp.toLp 2 w‖)
    (v : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    ∑ u : Fin n, |(srwStepDist G) v k u - srwStationaryDist G u| ≤
      (2 * Real.sqrt (2 / p)) * c_p ^ (k - 1) *
        (Real.log (n : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcs : ∑ u : Fin n, |(srwStepDist G) v k u - srwStationaryDist G u| ≤
      Real.sqrt (n : ℝ) * ‖WithLp.toLp 2 (srwStepDist G v k - srwStationaryDist G)‖ := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun u ↦ |(srwStepDist G) v k u - srwStationaryDist G u|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hsq
    have hnorm_sq : ∑ u : Fin n, (srwStepDist G v k u - srwStationaryDist G u) ^ 2 =
        ‖WithLp.toLp 2 (srwStepDist G v k - srwStationaryDist G)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs, Pi.sub_apply]
    rw [hnorm_sq] at hsq
    have hrhs : (Real.sqrt (n : ℝ) *
        ‖WithLp.toLp 2 (srwStepDist G v k - srwStationaryDist G)‖) ^ 2 =
        (n : ℝ) * ‖WithLp.toLp 2 (srwStepDist G v k - srwStationaryDist G)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    nlinarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun u : Fin n ↦ |(srwStepDist G) v k u - srwStationaryDist G u|)
      (fun _ _ ↦ abs_nonneg _),
      mul_nonneg (Real.sqrt_nonneg (n : ℝ))
        (norm_nonneg (WithLp.toLp 2 (srwStepDist G v k - srwStationaryDist G)))]
  have hl2 := norm_srwStepDist_sub_stationary_le hn G hp0 hcp hdeg_lo hlog hcontract v hk
  refine (hcs.trans (mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _))).trans_eq ?_
  have hn_split : (n : ℝ) ^ ((k : ℝ) / 2) =
      (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos]; congr 1; rw [Nat.cast_sub hk, Nat.cast_one]; ring
  rw [Real.sqrt_eq_rpow (n : ℝ), hn_split, Real.div_rpow hlog hn_pos.le]
  have hpow_ne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hpow_ne]

/-- **Random-walk $\ell^2$ mixing on Erdős–Rényi graphs**: for fixed `0 < p < 1`, there exist
positive constants `C₀, c_p > 0` such that with probability tending to `1` as `n → ∞`, every vertex
has positive degree, `G` has at least one edge, and simultaneously for every starting vertex
`v : Fin n` and every step count `k ≥ 1`,
`‖μ_k - π‖₂ ≤ C₀ * c_p ^ (k - 1) * ((log n) ^ ((k - 1) / 2) / n ^ (k / 2))`. -/
theorem tendsto_binomialRandom_walk_l2_mixing {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C₀ > 0, ∃ c_p > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧ 1 ≤ G.edgeSet.ncard ∧
          ∀ (v : Fin n) (k : ℕ), 1 ≤ k →
            ‖WithLp.toLp 2 (walkDist G v k - srwStationaryDist G)‖ ≤
              C₀ * c_p ^ (k - 1) *
                ((Real.log (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2) / (n : ℝ) ^ ((k : ℝ) / 2))})
      atTop (nhds 1) := by
  classical
  obtain ⟨c_A, hcA_pos, hadj⟩ := exists_const_tendsto_binomialRandom_adjMatrix_sub hp0 hp1
  have hinter := tendsto_inter_one (fun _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) (tendsto_binomialRandom_degree_concentration hp0) hadj
  refine ⟨2 * Real.sqrt (2 / (p : ℝ)), by positivity,
    (c_A + 1) / (p : ℝ) + 2 * 4 / (p : ℝ) ^ 2, by positivity, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  have hdeg1 : ∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard := fun u ↦
    Nat.succ_le_of_lt (by
      exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2) (hG.1.2 u))
  have hedge1 : 1 ≤ G.edgeSet.ncard := by
    have hv_le := Finset.single_le_sum (f := fun u : Fin n ↦ (G.neighborSet u).ncard)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
    have hpos := lt_of_lt_of_le (hdeg1 ⟨0, by omega⟩)
      (hv_le.trans_eq (sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet G))
    omega
  refine ⟨hdeg1, hedge1, fun v k hk ↦ ?_⟩
  rw [← (srwStepDist_eq_walkDist G) v k]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  exact norm_srwStepDist_sub_stationary_le (by omega) G hp0 (by positivity) hG.1.2 hlog
    (fun _ hw0 ↦ norm_vecMul_srwMatrix_le_of_deg_and_adj hn G hp0 p.2.2 (by norm_num) hcA_pos.le
      hG.1.1 hG.1.2 hG.2 hw0) v hk

/-- **Random-walk $\ell^1$ mixing on Erdős–Rényi graphs**: for fixed `0 < p < 1`, there exist
positive constants `C₀, c_p > 0` such that with probability tending to `1` as `n → ∞`, every vertex
has positive degree, `G` has at least one edge, and simultaneously for every starting vertex
`v : Fin n` and every step count `k ≥ 1`,
`∑ u, |μ_k u - π u| ≤ C₀ * c_p ^ (k - 1) * (log n / n) ^ ((k - 1) / 2)`. -/
theorem tendsto_binomialRandom_walk_l1_mixing {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C₀ > 0, ∃ c_p > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧ 1 ≤ G.edgeSet.ncard ∧
          ∀ (v : Fin n) (k : ℕ), 1 ≤ k →
            ∑ u : Fin n, |(walkDist G) v k u - srwStationaryDist G u| ≤
              C₀ * c_p ^ (k - 1) *
                (Real.log (n : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2)})
      atTop (nhds 1) := by
  classical
  obtain ⟨c_A, hcA_pos, hadj⟩ := exists_const_tendsto_binomialRandom_adjMatrix_sub hp0 hp1
  have hinter := tendsto_inter_one (fun _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) (tendsto_binomialRandom_degree_concentration hp0) hadj
  refine ⟨2 * Real.sqrt (2 / (p : ℝ)), by positivity,
    (c_A + 1) / (p : ℝ) + 2 * 4 / (p : ℝ) ^ 2, by positivity, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  have hdeg1 : ∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard := fun u ↦
    Nat.succ_le_of_lt (by
      exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2) (hG.1.2 u))
  have hedge1 : 1 ≤ G.edgeSet.ncard := by
    have hv_le := Finset.single_le_sum (f := fun u : Fin n ↦ (G.neighborSet u).ncard)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
    have hpos := lt_of_lt_of_le (hdeg1 ⟨0, by omega⟩)
      (hv_le.trans_eq (sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet G))
    omega
  refine ⟨hdeg1, hedge1, fun v k hk ↦ ?_⟩
  simp_rw [← (srwStepDist_eq_walkDist G) v k]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  exact sum_abs_srwStepDist_sub_stationary_le (by omega) G hp0 (by positivity) hG.1.2 hlog
    (fun _ hw0 ↦ norm_vecMul_srwMatrix_le_of_deg_and_adj hn G hp0 p.2.2 (by norm_num) hcA_pos.le
      hG.1.1 hG.1.2 hG.2 hw0) v hk

/-- **Three-step $\ell^1$ mixing on Erdős–Rényi graphs**: for fixed `0 < p < 1`, there exists
`C₃ > 0` such that with probability tending to `1` as `n → ∞`, simultaneously for every starting
vertex `v : Fin n`, `∑ u, |μ₃ u - π u| ≤ C₃ * (Real.log n / n)`. -/
theorem tendsto_binomialRandom_walk_l1_mixing_three {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C₃ > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ∀ v : Fin n,
            ∑ u : Fin n, |(walkDist G) v 3 u - srwStationaryDist G u| ≤
              C₃ * (Real.log (n : ℝ) / (n : ℝ))})
      atTop (nhds 1) := by
  obtain ⟨C₀, hC₀, c_p, hcp, hmix⟩ := tendsto_binomialRandom_walk_l1_mixing hp0 hp1
  refine ⟨C₀ * c_p ^ 2, by positivity, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmix tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  refine measureReal_mono (fun G hG v ↦ ?_) (measure_ne_top _ _)
  simpa only [show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_one] using hG.2.2 v 3 (by decide)

end Mixing

end Papers.arxiv_2304_04289
