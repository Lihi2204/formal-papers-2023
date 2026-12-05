module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Renaud Lambiotte, "SHEEP:
   Signed Hamiltonian Eigenvector Embedding for Proximity", arXiv:2302.07129 (v1),
   https://arxiv.org/abs/2302.07129. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07129.Defs

import PaperLib.Analysis.Matrix.AscendingWeyl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ground State Energy Bounds, Strong Balance, and Frustration (Theorems 1–3)

This module formalizes Section IV.A and Appendix A of Babul and Lambiotte (`arXiv:2302.07129v1`),
establishing spectral characterizations of the repelling Laplacian `repellingLaplacian G` and its
ground state energy `groundStateEnergy G = λ_min(L_r(G))` on `n`-complete signed graphs:

## Main declarations

* **Complete all-negative signed graph `Ĝ` (Eqs. 11 & 28)**:
  `repellingLaplacian_completeNegSignedGraph`,
  `eigenvaluesInc_repellingLaplacian_completeNegSignedGraph`, and
  `groundStateEnergy_completeNegSignedGraph`.
* **Edge-flip shift matrix and Theorem 1 (Eq. 29)**:
  `posEdgeSet`, `negEdgeSet`, `edgeFlipShiftMatrix`, `isHermitian_edgeFlipShiftMatrix`,
  `posSemidef_edgeFlipShiftMatrix`, `repellingLaplacian_eq_completeNeg_add_sum_shift`, and
  `theorem_one_groundStateEnergy_ge_neg_card`.
* **Strong balance and Theorem 2 (Eq. 11 & Harary balance bridge)**:
  `IsStronglyBalancedBipartition`, `isStronglyBalancedBipartition_of_isBalanced`, `partOneCard`,
  `partTwoCard`, `partOneCard_add_partTwoCard`, `repellingLaplacian_mulVec_of_stronglyBalanced`,
  `theorem_two_stronglyBalanced_groundStateEnergy_eq`, and `theorem_two_of_isBalanced`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.07129v1`):
* Section IV.A, Theorem 1 & Appendix A (Eqs. 28–29): `repellingLaplacian_completeNegSignedGraph`,
  `eigenvaluesInc_repellingLaplacian_completeNegSignedGraph`,
  `groundStateEnergy_completeNegSignedGraph`, `edgeFlipShiftMatrix`,
  `posSemidef_edgeFlipShiftMatrix`, `theorem_one_groundStateEnergy_ge_neg_card`.
* Section IV.A, Theorem 2 & Appendix A (Eq. 11): `IsStronglyBalancedBipartition`,
  `isStronglyBalancedBipartition_of_isBalanced`,
  `theorem_two_stronglyBalanced_groundStateEnergy_eq`, `theorem_two_of_isBalanced`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2302_07129

/-! ### 1. Complete All-Negative Signed Graph `Ĝ` and Its Spectrum -/

section CompleteNegative

private lemma matrixWeight_completeNegSignedGraph {V : Type*} [DecidableEq V] (i j : V) :
    (completeNegSignedGraph V).matrixWeight i j = if i = j then 0 else -1 := by
  by_cases hij : i = j
  · subst hij
    simpa [SimpleGraph.LoopedSignedGraph.loopWeight_def] using
      (isCompleteSignedGraph_completeNegSignedGraph V).1 i
  · have hadj : (completeNegSignedGraph V).toSimpleGraph.Adj i j := by
      rw [(isCompleteSignedGraph_completeNegSignedGraph V).2]; exact hij
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj,
      completeNegSignedGraph_def,
      SimpleGraph.LoopedSignedGraph.edgeSign_ofSimpleGraph_of_mem (by exact hij)]
    rfl

private lemma adjMatrix_completeNegSignedGraph {V : Type*} [DecidableEq V] (i j : V) :
    adjMatrix (completeNegSignedGraph V) i j = if i = j then 0 else -1 := by
  rw [adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
    matrixWeight_completeNegSignedGraph]
  split_ifs <;> simp

private lemma posAdjMatrix_completeNegSignedGraph {V : Type*} (i j : V) :
    posAdjMatrix (completeNegSignedGraph V) i j = 0 := by
  classical
  rw [posAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
    matrixWeight_completeNegSignedGraph]
  by_cases hij : i = j <;> simp [hij]

private lemma negAdjMatrix_completeNegSignedGraph {V : Type*} [DecidableEq V] (i j : V) :
    negAdjMatrix (completeNegSignedGraph V) i j = if i = j then 0 else -1 := by
  rw [negAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
    matrixWeight_completeNegSignedGraph]
  by_cases hij : i = j <;> simp [hij]

private lemma posDegree_completeNegSignedGraph {V : Type*} [Fintype V] (i : V) :
    posDegree (completeNegSignedGraph V) i = 0 := by
  classical
  rw [posDegree_def]
  exact Finset.sum_eq_zero fun j _ ↦ posAdjMatrix_completeNegSignedGraph i j

private lemma negDegree_completeNegSignedGraph {V : Type*} [Fintype V] (i : V) :
    negDegree (completeNegSignedGraph V) i = (Fintype.card V : ℝ) - 1 := by
  classical
  rw [negDegree_def, ← Finset.sum_neg_distrib]
  have hsum : (∑ j : V, -negAdjMatrix (completeNegSignedGraph V) i j) =
      ∑ j : V, if j = i then (0 : ℝ) else 1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [negAdjMatrix_completeNegSignedGraph]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcompl : (∑ j : V, if j = i then (0 : ℝ) else 1) =
      (∑ _ : V, (1 : ℝ)) - ∑ j : V, if j = i then (1 : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, hcompl, Finset.sum_ite_eq']
  simp

/-- Explicit formula for the repelling Laplacian of the complete all-negative graph `Ĝ`
(Eq. 28): `L_r(Ĝ) = J - n I`, with diagonal entries `-(n - 1)` and off-diagonal entries `1`. -/
theorem repellingLaplacian_completeNegSignedGraph {V : Type*} [Fintype V] [DecidableEq V] :
    repellingLaplacian (completeNegSignedGraph V) =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) := by
  ext i j
  rw [repellingLaplacian_apply, posDegree_completeNegSignedGraph,
    negDegree_completeNegSignedGraph, adjMatrix_completeNegSignedGraph,
    Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

private def allOnesMatrix (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

private lemma isHermitian_allOnesMatrix {V : Type*} : (allOnesMatrix V).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; rfl

private lemma posSemidef_allOnesMatrix {V : Type*} : (allOnesMatrix V).PosSemidef := by
  refine ⟨isHermitian_allOnesMatrix, fun x ↦ ?_⟩
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * allOnesMatrix V i j * xj) =
      (x.sum fun _ xi ↦ xi) ^ 2 := by
    simp only [star_trivial, allOnesMatrix, Matrix.of_apply, mul_one, Finsupp.sum, sq,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hquad]
  exact sq_nonneg _

private lemma neg_card_le_eigenvaluesInc_completeNeg {V : Type*} [Fintype V] [DecidableEq V]
    (r : Fin (Fintype.card V)) :
    -(Fintype.card V : ℝ) ≤
      (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc r := by
  have heq : repellingLaplacian (completeNegSignedGraph V) =
      (-(Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) + (1 : ℝ) • allOnesMatrix V := by
    rw [repellingLaplacian_completeNegSignedGraph, allOnesMatrix, one_smul, sub_eq_add_neg,
      neg_smul, add_comm]
  have hAff := isHermitian_allOnesMatrix (V := V).smul_one_add_smul_real (-(Fintype.card V : ℝ)) 1
  rw [Matrix.IsHermitian.eigenvaluesInc_congr heq _ hAff,
    isHermitian_allOnesMatrix.eigenvaluesInc_smul_one_add_real_of_nonneg
      (-(Fintype.card V : ℝ)) zero_le_one hAff r, one_mul]
  have hnonneg : 0 ≤ isHermitian_allOnesMatrix (V := V).eigenvaluesInc r :=
    posSemidef_allOnesMatrix.eigenvaluesInc_nonneg r
  linarith

private lemma sum_eigenvaluesInc_eq_trace {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∑ r : Fin (Fintype.card V), hA.eigenvaluesInc r = A.trace := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have h1 : ∑ r : Fin (Fintype.card V), hA.eigenvaluesInc r =
      ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i :=
    Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun _ ↦ rfl
  have h2 : ∑ v : V, hA.eigenvalues v = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i :=
    Fintype.sum_bijective e.symm e.symm.bijective _ _ fun _ ↦ rfl
  rw [h1, ← h2, Matrix.IsHermitian.trace_eq_sum_eigenvalues hA]
  simp

private lemma trace_repellingLaplacian_completeNeg {V : Type*} [Fintype V] [DecidableEq V] :
    (repellingLaplacian (completeNegSignedGraph V)).trace =
      -(Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  simp only [Matrix.trace, Matrix.diag, repellingLaplacian_completeNegSignedGraph,
    Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Complete spectrum of `repellingLaplacian (completeNegSignedGraph V)` for `2 ≤ Fintype.card V`
(Eq. 28): the smallest `n - 1` ascending eigenvalues equal `-n`, and the top ascending eigenvalue
equals `0`. -/
theorem eigenvaluesInc_repellingLaplacian_completeNegSignedGraph {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 2 ≤ Fintype.card V) (r : Fin (Fintype.card V)) :
    (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc r =
      if r.1 < Fintype.card V - 1 then -(Fintype.card V : ℝ) else 0 := by
  set hL := isHermitian_repellingLaplacian (completeNegSignedGraph V)
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlast_nonneg : 0 ≤ hL.eigenvaluesInc last := by
    have hone_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦
      one_ne_zero (congrFun h0 (Classical.arbitrary V))
    have hray : Matrix.rayleighQuotient (repellingLaplacian (completeNegSignedGraph V)) 1 = 0 := by
      simp [Matrix.rayleighQuotient_def, repellingLaplacian_mulVec_one]
    rw [← hray]
    exact hL.rayleighQuotient_le_eigenvaluesInc_last hone_ne
  let g : Fin (Fintype.card V) → ℝ := fun k ↦
    if k.1 < Fintype.card V - 1 then hL.eigenvaluesInc k + (Fintype.card V : ℝ)
    else hL.eigenvaluesInc k
  have hg_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (Fintype.card V))), 0 ≤ g k := fun k _ ↦ by
    dsimp only [g]
    split_ifs with hk
    · linarith [neg_card_le_eigenvaluesInc_completeNeg (V := V) k]
    · have hk_eq : k = last := Fin.ext (by have := k.2; dsimp [last]; omega)
      rw [hk_eq]
      exact hlast_nonneg
  have hg_sum : ∑ k : Fin (Fintype.card V), g k = 0 := by
    have hsplit : ∑ k : Fin (Fintype.card V), g k =
        (∑ k : Fin (Fintype.card V), hL.eigenvaluesInc k) +
          (∑ k : Fin (Fintype.card V),
            if k.1 < Fintype.card V - 1 then (1 : ℝ) else 0) * (Fintype.card V : ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]; split_ifs <;> ring
    have hcard_lt :
        (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k.1 < Fintype.card V - 1).card =
        Fintype.card V - 1 := by
      refine (Finset.card_bij
        (s := Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k.1 < Fintype.card V - 1)
        (t := (Finset.univ : Finset (Fin (Fintype.card V - 1))))
        (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (Fintype.card V - 1) → ℕ) h))
        (fun m _ ↦ ⟨⟨m.1, by have := m.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, Fin.ext rfl⟩)).trans
        (Finset.card_fin _)
    rw [hsplit, sum_eigenvaluesInc_eq_trace hL, trace_repellingLaplacian_completeNeg,
      Finset.sum_boole, hcard_lt, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hgr := (Finset.sum_eq_zero_iff_of_nonneg hg_nonneg).mp hg_sum r (Finset.mem_univ r)
  dsimp only [g] at hgr
  split_ifs with hr
  · simp only [hr, ↓reduceIte] at hgr; linarith
  · simp only [hr, ↓reduceIte] at hgr; exact hgr

/-- Ground state energy of the complete all-negative signed graph `Ĝ` on `n ≥ 2` nodes:
`E⁰(Ĝ) = -n` (Eq. 28). -/
theorem groundStateEnergy_completeNegSignedGraph {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hcard : 2 ≤ Fintype.card V) :
    groundStateEnergy (completeNegSignedGraph V) = -(Fintype.card V : ℝ) := by
  rw [groundStateEnergy_def,
    eigenvaluesInc_repellingLaplacian_completeNegSignedGraph hcard ⟨0, Fintype.card_pos⟩]
  simp [show 0 < Fintype.card V - 1 by omega]

end CompleteNegative

/-! ### 2. Edge-Flip Shift Matrix and Theorem 1 -/

section TheoremOne

variable {V : Type*} [DecidableEq V]

/-- Edge-flip shift matrix `L^{shift}_{ij}` (Eq. 29) representing the increment to `L_r` when
flipping edge `(i, j)` from `-1` to `+1`: entries `+2` at `(i, i)` and `(j, j)`, `-2` at `(i, j)`
and `(j, i)` (for `i ≠ j`), and `0` elsewhere. -/
@[expose] def edgeFlipShiftMatrix (i j : V) : Matrix V V ℝ :=
  Matrix.of fun a b ↦
    (if a = i then (2 : ℝ) else if a = j then -2 else 0) *
      (if b = i then 1 else if b = j then -1 else 0)

/-- Definitional unfolding of `edgeFlipShiftMatrix`. -/
lemma edgeFlipShiftMatrix_def (i j : V) :
    edgeFlipShiftMatrix i j =
      Matrix.of fun a b ↦
        (if a = i then (2 : ℝ) else if a = j then -2 else 0) *
          (if b = i then 1 else if b = j then -1 else 0) := rfl

@[simp]
lemma edgeFlipShiftMatrix_apply (i j a b : V) :
    edgeFlipShiftMatrix i j a b =
      (if a = i then (2 : ℝ) else if a = j then -2 else 0) *
        (if b = i then 1 else if b = j then -1 else 0) := rfl

/-- `edgeFlipShiftMatrix i j` is Hermitian (real symmetric). -/
theorem isHermitian_edgeFlipShiftMatrix (i j : V) : (edgeFlipShiftMatrix i j).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext a b; simp only [Matrix.transpose_apply, edgeFlipShiftMatrix_apply]; split_ifs <;> ring

/-- `edgeFlipShiftMatrix i j` is positive semidefinite (Eq. 29). -/
theorem posSemidef_edgeFlipShiftMatrix (i j : V) :
    (edgeFlipShiftMatrix i j).PosSemidef := by
  refine ⟨isHermitian_edgeFlipShiftMatrix i j, fun x ↦ ?_⟩
  let u : V → ℝ := fun a ↦ if a = i then 1 else if a = j then -1 else 0
  have hentry : ∀ a b : V, edgeFlipShiftMatrix i j a b = 2 * u a * u b := fun a b ↦ by
    simp only [edgeFlipShiftMatrix_apply, u]; split_ifs <;> ring
  have hquad : (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * edgeFlipShiftMatrix i j a b * xb) =
      2 * (x.sum fun a xa ↦ u a * xa) ^ 2 := by
    simp only [star_trivial, hentry, Finsupp.sum, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
  rw [hquad]; positivity

private lemma shift_term_diag {G : SimpleGraph.LoopedSignedGraph V} (hloop : IsLoopless G)
    (a i j : V) :
    (if G.matrixWeight i j = 1 then ((1 / 2 : ℝ) • edgeFlipShiftMatrix i j) a a else 0) =
      (if i = a then (if G.matrixWeight a j = 1 then (1 : ℝ) else 0) else 0) +
        (if j = a then (if G.matrixWeight i a = 1 then (1 : ℝ) else 0) else 0) := by
  by_cases hw : G.matrixWeight i j = 1
  · have hij : i ≠ j := by intro h; subst h; have h0 : G.matrixWeight i i = 0 := hloop i; omega
    simp only [hw, ↓reduceIte, Matrix.smul_apply, edgeFlipShiftMatrix_apply, smul_eq_mul]
    by_cases hia : i = a <;> by_cases hja : j = a
    · exact absurd (hia.trans hja.symm) hij
    · subst hia; simp only [Ne.symm hij, hw, ↓reduceIte]; ring
    · subst hja; simp only [hij, Ne.symm hia, hw, ↓reduceIte]; ring
    · simp only [hia, hja, Ne.symm hia, Ne.symm hja, ↓reduceIte]; ring
  · simp only [hw, ↓reduceIte]
    by_cases hia : i = a
    · subst hia
      by_cases hja : j = i
      · subst hja; simp [hw]
      · simp [hw, hja]
    · by_cases hja : j = a
      · subst hja; simp [hw, hia]
      · simp [hia, hja]

private lemma shift_term_offDiag (G : SimpleGraph.LoopedSignedGraph V) {a b : V} (hab : a ≠ b)
    (i j : V) :
    (if G.matrixWeight i j = 1 then ((1 / 2 : ℝ) • edgeFlipShiftMatrix i j) a b else 0) =
      (if i = a then (if j = b then (if G.matrixWeight a b = 1 then (-1 : ℝ) else 0) else 0)
        else 0) +
      (if i = b then (if j = a then (if G.matrixWeight b a = 1 then (-1 : ℝ) else 0) else 0)
        else 0) := by
  by_cases hia : i = a
  · subst hia
    by_cases hjb : j = b
    · subst hjb; simp [hab, Ne.symm hab, edgeFlipShiftMatrix_apply]
    · simp [hab, Ne.symm hab, hjb, Ne.symm hjb, edgeFlipShiftMatrix_apply]
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a
      · subst hja; simp [hab, Ne.symm hab, edgeFlipShiftMatrix_apply]
      · simp [hab, Ne.symm hab, hja, Ne.symm hja, edgeFlipShiftMatrix_apply]
    · simp only [hia, hib, ↓reduceIte, zero_add]
      rw [ite_eq_right_iff]; intro _
      simp only [Matrix.smul_apply, edgeFlipShiftMatrix_apply, smul_eq_mul, Ne.symm hia,
        Ne.symm hib, ↓reduceIte, mul_ite, mul_neg, mul_one, mul_zero]
      by_cases hjb : j = b <;> by_cases hja : j = a
      · exact absurd (hja.symm.trans hjb) hab
      · subst hjb; simp [hab]
      · subst hja; simp [Ne.symm hab]
      · simp [Ne.symm hjb]

/-- Decomposition of the repelling Laplacian of any `n`-complete signed graph `G` into
`L_r(Ĝ)` plus a sum of positive-semidefinite half-shift matrices over positive ordered pairs
(Eq. 29). -/
theorem repellingLaplacian_eq_completeNeg_add_sum_shift [Fintype V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G) :
    repellingLaplacian G =
      repellingLaplacian (completeNegSignedGraph V) +
        ∑ p : V × V,
          if G.matrixWeight p.1 p.2 = 1 then (1 / 2 : ℝ) • edgeFlipShiftMatrix p.1 p.2 else 0 := by
  ext a b
  rw [Matrix.add_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hite_entry : ∀ i j : V,
      (if G.matrixWeight (i, j).1 (i, j).2 = 1 then
        (1 / 2 : ℝ) • edgeFlipShiftMatrix (i, j).1 (i, j).2 else 0) a b =
      if G.matrixWeight i j = 1 then ((1 / 2 : ℝ) • edgeFlipShiftMatrix i j) a b else 0 :=
    fun i j ↦ by dsimp only; split_ifs <;> rfl
  simp_rw [hite_entry]
  by_cases hab : a = b
  · subst hab
    have hsum :
        (∑ i : V, ∑ j : V,
          (if G.matrixWeight i j = 1 then ((1 / 2 : ℝ) • edgeFlipShiftMatrix i j) a a else 0)) =
        2 * posDegree G a := by
      simp_rw [shift_term_diag hcomp.1 a, Finset.sum_add_distrib]
      have hfirst : (∑ i : V, ∑ j : V,
          if i = a then (if G.matrixWeight a j = 1 then (1 : ℝ) else 0) else 0) =
          posDegree G a := by
        rw [Finset.sum_comm, posDegree_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [posAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply]; rfl
      have hsecond : (∑ i : V, ∑ j : V,
          if j = a then (if G.matrixWeight i a = 1 then (1 : ℝ) else 0) else 0) =
          posDegree G a := by
        rw [posDegree_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [posAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
          G.matrixWeight_symm i a]
      rw [hfirst, hsecond, two_mul]
    have hdeg_sum : posDegree G a + negDegree G a = (Fintype.card V : ℝ) - 1 := by
      rw [posDegree_def, negDegree_def, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ j : V, posAdjMatrix G a j + -negAdjMatrix G a j =
          if j = a then (0 : ℝ) else 1 := fun j ↦ by
        by_cases hja : j = a
        · subst hja; have h0 : G.matrixWeight j j = 0 := hcomp.1 j
          simp [posAdjMatrix_apply, negAdjMatrix_apply,
            SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, h0]
        · have hadj : G.toSimpleGraph.Adj a j := by rw [hcomp.2]; exact Ne.symm hja
          simp only [hja, ↓reduceIte, posAdjMatrix_apply, negAdjMatrix_apply,
            SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
            SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj]
          rcases Int.units_eq_one_or (G.edgeSign s(a, j)) with h | h <;> simp [h]
      have hcompl : (∑ j : V, if j = a then (0 : ℝ) else 1) =
          (∑ _ : V, (1 : ℝ)) - ∑ j : V, if j = a then (1 : ℝ) else 0 := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
      simp_rw [hterm]; rw [hcompl, Finset.sum_ite_eq']; simp
    have h0a : G.matrixWeight a a = 0 := hcomp.1 a
    rw [hsum, repellingLaplacian_apply, repellingLaplacian_completeNegSignedGraph,
      Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, h0a]
    simp only [↓reduceIte, Int.cast_zero, sub_zero, smul_eq_mul, mul_one]
    linarith
  · have hsum :
        (∑ i : V, ∑ j : V,
          (if G.matrixWeight i j = 1 then ((1 / 2 : ℝ) • edgeFlipShiftMatrix i j) a b else 0)) =
        if G.matrixWeight a b = 1 then -2 else 0 := by
      simp_rw [shift_term_offDiag G hab, Finset.sum_add_distrib]
      have hfirst : (∑ i : V, ∑ j : V,
          if i = a then (if j = b then (if G.matrixWeight a b = 1 then (-1 : ℝ) else 0) else 0)
          else 0) = if G.matrixWeight a b = 1 then -1 else 0 := by
        rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsecond : (∑ i : V, ∑ j : V,
          if i = b then (if j = a then (if G.matrixWeight b a = 1 then (-1 : ℝ) else 0) else 0)
          else 0) = if G.matrixWeight a b = 1 then -1 else 0 := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.matrixWeight_symm b a]
      rw [hfirst, hsecond]; split_ifs <;> ring
    have hadj : G.toSimpleGraph.Adj a b := by rw [hcomp.2]; exact hab
    rw [hsum, repellingLaplacian_apply, repellingLaplacian_completeNegSignedGraph,
      Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
      SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj]
    simp only [hab, ↓reduceIte, smul_eq_mul, mul_zero, sub_zero]
    rcases Int.units_eq_one_or (G.edgeSign s(a, b)) with h | h <;> simp [h]; ring

/-- **Theorem 1** (Section IV.A, Appendix A): for any nonempty `n`-complete signed graph `G`,
the ground state energy satisfies `E⁰(G) ≥ -n`. -/
theorem theorem_one_groundStateEnergy_ge_neg_card [Fintype V] [Nonempty V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G) :
    -(Fintype.card V : ℝ) ≤ groundStateEnergy G := by
  let M : V × V → Matrix V V ℝ := fun p ↦
    if G.matrixWeight p.1 p.2 = 1 then (1 / 2 : ℝ) • edgeFlipShiftMatrix p.1 p.2 else 0
  have hM : ∀ p : V × V, (M p).IsHermitian := fun p ↦ by
    dsimp only [M]; split_ifs
    · exact (isHermitian_edgeFlipShiftMatrix p.1 p.2).smul_real (1 / 2)
    · exact Matrix.isHermitian_zero (n := V) (α := ℝ)
  have hM_nonneg : ∀ p : V × V, 0 ≤ (hM p).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := fun p ↦ by
    by_cases hw : G.matrixWeight p.1 p.2 = 1
    · have hMeq : M p = (1 / 2 : ℝ) • edgeFlipShiftMatrix p.1 p.2 := by simp [M, hw]
      have hpsd : ((1 / 2 : ℝ) • edgeFlipShiftMatrix p.1 p.2).PosSemidef :=
        Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          ((isHermitian_edgeFlipShiftMatrix p.1 p.2).smul_real (1 / 2)) fun x ↦ by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_nonneg (by norm_num)
            ((posSemidef_edgeFlipShiftMatrix p.1 p.2).dotProduct_mulVec_nonneg x)
      rw [Matrix.IsHermitian.eigenvaluesInc_congr hMeq (hM p) hpsd.isHermitian]
      exact hpsd.eigenvaluesInc_nonneg _
    · have hMeq : M p = (0 : Matrix V V ℝ) := by simp [M, hw]
      rw [Matrix.IsHermitian.eigenvaluesInc_congr hMeq (hM p)
        (Matrix.isHermitian_zero (n := V) (α := ℝ))]
      rw [Matrix.IsHermitian.eigenvaluesInc_zero]
  have hS : (∑ p : V × V, M p).IsHermitian := Matrix.isHermitian_sum Finset.univ M fun p _ ↦ hM p
  have hneg := neg_card_le_eigenvaluesInc_completeNeg (V := V) ⟨0, Fintype.card_pos⟩
  have hweyl1 :=
    (isHermitian_repellingLaplacian (completeNegSignedGraph V)).add_eigenvaluesInc_zero_le
      hS ((isHermitian_repellingLaplacian (completeNegSignedGraph V)).add hS) Fintype.card_pos
  have hweyl2 := Matrix.IsHermitian.fintype_sum_eigenvaluesInc_zero_le M hM hS Fintype.card_pos
  have hsum_nonneg : 0 ≤ ∑ p : V × V, (hM p).eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
    Finset.sum_nonneg fun p _ ↦ hM_nonneg p
  rw [groundStateEnergy_def,
    Matrix.IsHermitian.eigenvaluesInc_congr (repellingLaplacian_eq_completeNeg_add_sum_shift hcomp)
      (isHermitian_repellingLaplacian G)
      ((isHermitian_repellingLaplacian (completeNegSignedGraph V)).add hS)]
  linarith

end TheoremOne

/-! ### 3. Theorem 2: Strong Balance Attains the Lower Bound `-n` -/

section TheoremTwo

variable {V : Type*}

/-- A bipartition `(V₁, V₂)` of `V` exhibits *strong balance* for `G` (Section IV.A, Theorem 2)
when `V₁` and `V₂` are nonempty, disjoint, and cover `V`, every distinct pair inside `V₁` or
inside `V₂` is a positive edge (`matrixWeight = 1`), and every pair across `V₁` and `V₂` is a
negative edge (`matrixWeight = -1`). -/
def IsStronglyBalancedBipartition (G : SimpleGraph.LoopedSignedGraph V)
    (V₁ V₂ : Set V) : Prop :=
  V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧
    (∀ ⦃i j : V⦄, i ≠ j → ((i ∈ V₁ ∧ j ∈ V₁) ∨ (i ∈ V₂ ∧ j ∈ V₂)) → G.matrixWeight i j = 1) ∧
    (∀ ⦃i j : V⦄, ((i ∈ V₁ ∧ j ∈ V₂) ∨ (i ∈ V₂ ∧ j ∈ V₁)) → G.matrixWeight i j = -1)

/-- Definitional unfolding of `IsStronglyBalancedBipartition`. -/
lemma isStronglyBalancedBipartition_def (G : SimpleGraph.LoopedSignedGraph V) (V₁ V₂ : Set V) :
    IsStronglyBalancedBipartition G V₁ V₂ ↔
      V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧
        (∀ ⦃i j : V⦄, i ≠ j → ((i ∈ V₁ ∧ j ∈ V₁) ∨ (i ∈ V₂ ∧ j ∈ V₂)) → G.matrixWeight i j = 1) ∧
        (∀ ⦃i j : V⦄, ((i ∈ V₁ ∧ j ∈ V₂) ∨ (i ∈ V₂ ∧ j ∈ V₁)) → G.matrixWeight i j = -1) :=
  Iff.rfl

/-- Constructor for `IsStronglyBalancedBipartition`. -/
theorem IsStronglyBalancedBipartition.mk {G : SimpleGraph.LoopedSignedGraph V} {V₁ V₂ : Set V}
    (h1 : V₁.Nonempty) (h2 : V₂.Nonempty) (huniv : V₁ ∪ V₂ = Set.univ) (hdisj : Disjoint V₁ V₂)
    (hsame : ∀ ⦃i j : V⦄, i ≠ j → ((i ∈ V₁ ∧ j ∈ V₁) ∨ (i ∈ V₂ ∧ j ∈ V₂)) →
      G.matrixWeight i j = 1)
    (hcross : ∀ ⦃i j : V⦄, ((i ∈ V₁ ∧ j ∈ V₂) ∨ (i ∈ V₂ ∧ j ∈ V₁)) → G.matrixWeight i j = -1) :
    IsStronglyBalancedBipartition G V₁ V₂ :=
  ⟨h1, h2, huniv, hdisj, hsame, hcross⟩

/-- First part `V₁` is nonempty in a strongly balanced bipartition. -/
theorem IsStronglyBalancedBipartition.left_nonempty {G : SimpleGraph.LoopedSignedGraph V}
    {V₁ V₂ : Set V} (h : IsStronglyBalancedBipartition G V₁ V₂) : V₁.Nonempty := h.1

/-- Second part `V₂` is nonempty in a strongly balanced bipartition. -/
theorem IsStronglyBalancedBipartition.right_nonempty {G : SimpleGraph.LoopedSignedGraph V}
    {V₁ V₂ : Set V} (h : IsStronglyBalancedBipartition G V₁ V₂) : V₂.Nonempty := h.2.1

/-- Distinct nodes inside the same part have edge weight `1`. -/
theorem IsStronglyBalancedBipartition.matrixWeight_same {G : SimpleGraph.LoopedSignedGraph V}
    {V₁ V₂ : Set V} (h : IsStronglyBalancedBipartition G V₁ V₂) {i j : V} (hij : i ≠ j)
    (hsame : (i ∈ V₁ ∧ j ∈ V₁) ∨ (i ∈ V₂ ∧ j ∈ V₂)) : G.matrixWeight i j = 1 :=
  h.2.2.2.2.1 hij hsame

/-- Nodes across the two parts have edge weight `-1`. -/
theorem IsStronglyBalancedBipartition.matrixWeight_cross {G : SimpleGraph.LoopedSignedGraph V}
    {V₁ V₂ : Set V} (h : IsStronglyBalancedBipartition G V₁ V₂) {i j : V}
    (hcross : (i ∈ V₁ ∧ j ∈ V₂) ∨ (i ∈ V₂ ∧ j ∈ V₁)) : G.matrixWeight i j = -1 :=
  h.2.2.2.2.2 hcross

/-- Swapping `(V₁, V₂)` preserves `IsStronglyBalancedBipartition`. -/
theorem IsStronglyBalancedBipartition.symm {G : SimpleGraph.LoopedSignedGraph V} {V₁ V₂ : Set V}
    (h : IsStronglyBalancedBipartition G V₁ V₂) : IsStronglyBalancedBipartition G V₂ V₁ :=
  ⟨h.2.1, h.1, Set.union_comm V₁ V₂ ▸ h.2.2.1, h.2.2.2.1.symm,
    fun _ _ hij hsame ↦ h.2.2.2.2.1 hij hsame.symm,
    fun _ _ hcross ↦ h.2.2.2.2.2 hcross.symm⟩

/-- **Harary balance bridge**: any `n`-complete balanced signed graph `G` with nonempty positive
and negative edge sets admits a strongly balanced bipartition `(V₁, V₂)`. -/
theorem isStronglyBalancedBipartition_of_isBalanced
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    (hbal : G.IsBalanced) (hneg : (negEdgeSet G).Nonempty) :
    ∃ V₁ V₂ : Set V, IsStronglyBalancedBipartition G V₁ V₂ := by
  obtain ⟨χ, hχ⟩ := (G.isBalanced_iff_exists_coloring).mp hbal
  let V₁ : Set V := {v : V | χ v = 1}
  let V₂ : Set V := {v : V | χ v = -1}
  have hunion : V₁ ∪ V₂ = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, V₁, V₂]
    exact Int.units_eq_one_or (χ v)
  have hdisj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    simp only [Set.mem_ofPred_eq, V₁, V₂] at hv1 hv2; rw [hv1] at hv2; exact absurd hv2 (by decide)
  have hsame : ∀ ⦃i j : V⦄, i ≠ j → ((i ∈ V₁ ∧ j ∈ V₁) ∨ (i ∈ V₂ ∧ j ∈ V₂)) →
      G.matrixWeight i j = 1 := fun i j hij h ↦ by
    have hadj : G.toSimpleGraph.Adj i j := by rw [hcomp.2]; exact hij
    rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj, hχ hadj]
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simp only [Set.mem_ofPred_eq, V₁] at hi hj; simp [hi, hj]
    · simp only [Set.mem_ofPred_eq, V₂] at hi hj; simp [hi, hj]
  have hcross : ∀ ⦃i j : V⦄, ((i ∈ V₁ ∧ j ∈ V₂) ∨ (i ∈ V₂ ∧ j ∈ V₁)) →
      G.matrixWeight i j = -1 := fun i j h ↦ by
    have hij : i ≠ j := by
      intro heq; subst heq
      rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Set.disjoint_left.mp hdisj hi hj
      · exact Set.disjoint_left.mp hdisj hj hi
    have hadj : G.toSimpleGraph.Adj i j := by rw [hcomp.2]; exact hij
    rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj, hχ hadj]
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simp only [Set.mem_ofPred_eq, V₁, V₂] at hi hj; simp [hi, hj]
    · simp only [Set.mem_ofPred_eq, V₁, V₂] at hi hj; simp [hi, hj]
  have hV₂ : V₂.Nonempty := by
    rcases hneg with ⟨e, he, hsign⟩
    induction e using Sym2.ind with
    | _ u v =>
      have he' := (G.mem_edgeSet_toSimpleGraph s(u, v)).mp he
      rw [hχ ⟨he'.1, he'.2⟩] at hsign
      rcases Int.units_eq_one_or (χ u) with hu | hu <;>
        rcases Int.units_eq_one_or (χ v) with hv | hv
      · rw [hu, hv] at hsign; exact absurd hsign (by decide)
      · exact ⟨v, hv⟩
      · exact ⟨u, hu⟩
      · exact ⟨u, hu⟩
  have hV₁ : V₁.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hV₂_univ : V₂ = Set.univ := by simpa [hemp] using hunion
    rcases hneg with ⟨e, he, hsign⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := ((G.mem_edgeSet_toSimpleGraph s(u, v)).mp he).1
      have hw1 : G.matrixWeight u v = 1 :=
        hsame huv (Or.inr ⟨hV₂_univ ▸ Set.mem_univ u, hV₂_univ ▸ Set.mem_univ v⟩)
      have hadj : G.toSimpleGraph.Adj u v := by rw [hcomp.2]; exact huv
      rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj, hsign] at hw1
      norm_num at hw1
  exact ⟨V₁, V₂, hV₁, hV₂, hunion, hdisj, hsame, hcross⟩

/-- Membership in `V₂` equals non-membership in `V₁` for a strongly balanced bipartition. -/
theorem IsStronglyBalancedBipartition.mem_second_iff_not_mem_first
    {G : SimpleGraph.LoopedSignedGraph V} {V₁ V₂ : Set V}
    (hbip : IsStronglyBalancedBipartition G V₁ V₂) (i : V) : i ∈ V₂ ↔ i ∉ V₁ :=
  ⟨fun hi2 hi1 ↦ Set.disjoint_left.mp hbip.2.2.2.1 hi1 hi2,
   fun hni1 ↦ (hbip.2.2.1 ▸ Set.mem_univ i).resolve_left hni1⟩

/-- Cardinality of the first part `V₁` in a finite vertex set. -/
@[expose] noncomputable def partOneCard (V₁ : Set V) : ℕ := V₁.ncard

/-- Definitional unfolding of `partOneCard`. -/
lemma partOneCard_def (V₁ : Set V) : partOneCard V₁ = V₁.ncard := rfl

/-- Cardinality of the complement `V \ V₁` (equal to `|V₂|` for a bipartition). -/
@[expose] noncomputable def partTwoCard (V₁ : Set V) : ℕ := V₁ᶜ.ncard

/-- Definitional unfolding of `partTwoCard`. -/
lemma partTwoCard_def (V₁ : Set V) : partTwoCard V₁ = V₁ᶜ.ncard := rfl

/-- Filter-cardinal formula for `partOneCard`. -/
theorem partOneCard_eq_card_filter [Fintype V] (V₁ : Set V) [DecidablePred (· ∈ V₁)] :
    partOneCard V₁ = (Finset.univ.filter (· ∈ V₁)).card := by
  have hset : V₁ = ↑(Finset.univ.filter (· ∈ V₁)) := by ext x; simp
  rw [partOneCard_def]
  exact (congrArg Set.ncard hset).trans (Set.ncard_coe_finset _)

/-- Filter-cardinal formula for `partTwoCard`. -/
theorem partTwoCard_eq_card_filter [Fintype V] (V₁ : Set V) [DecidablePred (· ∈ V₁)] :
    partTwoCard V₁ = (Finset.univ.filter (· ∉ V₁)).card := by
  have hset : V₁ᶜ = ↑(Finset.univ.filter (· ∉ V₁)) := by ext x; simp
  rw [partTwoCard_def]
  exact (congrArg Set.ncard hset).trans (Set.ncard_coe_finset _)

/-- For a strongly balanced bipartition `(V₁, V₂)`, `partTwoCard V₁` equals `V₂.ncard`. -/
theorem partTwoCard_eq_ncard_right {G : SimpleGraph.LoopedSignedGraph V} {V₁ V₂ : Set V}
    (hbip : IsStronglyBalancedBipartition G V₁ V₂) : partTwoCard V₁ = V₂.ncard := by
  have hcompl : V₁ᶜ = V₂ := by
    ext x
    exact (hbip.mem_second_iff_not_mem_first x).symm
  rw [partTwoCard_def, hcompl]

/-- Sum of `partOneCard V₁` and `partTwoCard V₁` equals `Fintype.card V`. -/
theorem partOneCard_add_partTwoCard [Fintype V] (V₁ : Set V) :
    partOneCard V₁ + partTwoCard V₁ = Fintype.card V := by
  classical
  rw [partOneCard_eq_card_filter, partTwoCard_eq_card_filter]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V₁) (fun _ ↦ (1 : ℕ))
  simpa using h

private lemma posDegree_of_stronglyBalanced [Fintype V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂)
    [DecidablePred (· ∈ V₁)] (i : V) :
    posDegree G i = if i ∈ V₁ then (partOneCard V₁ : ℝ) - 1 else (partTwoCard V₁ : ℝ) - 1 := by
  classical
  rw [posDegree_def, partOneCard_eq_card_filter, partTwoCard_eq_card_filter]
  by_cases hi : i ∈ V₁
  · simp only [hi, ↓reduceIte]
    have hsum : (∑ j : V, posAdjMatrix G i j) = ∑ j : V, if j ∈ V₁ ∧ j ≠ i then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; have h0 : G.matrixWeight j j = 0 := hcomp.1 j; simp [posAdjMatrix_apply, h0]
      · by_cases hj : j ∈ V₁
        · simp [posAdjMatrix_apply, hj, hji, hbip.2.2.2.2.1 (Ne.symm hji) (Or.inl ⟨hi, hj⟩)]
        · simp [posAdjMatrix_apply, hj,
            hbip.2.2.2.2.2 (Or.inl ⟨hi, (hbip.mem_second_iff_not_mem_first j).mpr hj⟩)]
    have herase : (Finset.univ.filter fun j : V ↦ j ∈ V₁ ∧ j ≠ i) =
        (Finset.univ.filter (· ∈ V₁)).erase i := by ext j; simp [and_comm]
    rw [hsum, Finset.sum_boole, herase,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
      Nat.cast_sub (Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩),
      Nat.cast_one]
  · simp only [hi, ↓reduceIte]
    have hi2 : i ∈ V₂ := (hbip.mem_second_iff_not_mem_first i).mpr hi
    have hsum : (∑ j : V, posAdjMatrix G i j) = ∑ j : V, if j ∉ V₁ ∧ j ≠ i then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; have h0 : G.matrixWeight j j = 0 := hcomp.1 j; simp [posAdjMatrix_apply, h0]
      · by_cases hj : j ∈ V₁
        · simp [posAdjMatrix_apply, hj, hbip.2.2.2.2.2 (Or.inr ⟨hi2, hj⟩)]
        · simp [posAdjMatrix_apply, hj, hji,
            hbip.2.2.2.2.1 (Ne.symm hji)
              (Or.inr ⟨hi2, (hbip.mem_second_iff_not_mem_first j).mpr hj⟩)]
    have herase : (Finset.univ.filter fun j : V ↦ j ∉ V₁ ∧ j ≠ i) =
        (Finset.univ.filter (· ∉ V₁)).erase i := by ext j; simp [and_comm]
    rw [hsum, Finset.sum_boole, herase,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
      Nat.cast_sub (Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩),
      Nat.cast_one]

private lemma negDegree_of_stronglyBalanced [Fintype V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂)
    [DecidablePred (· ∈ V₁)] (i : V) :
    negDegree G i = if i ∈ V₁ then (partTwoCard V₁ : ℝ) else (partOneCard V₁ : ℝ) := by
  rw [negDegree_def, ← Finset.sum_neg_distrib, partOneCard_eq_card_filter,
    partTwoCard_eq_card_filter]
  by_cases hi : i ∈ V₁
  · simp only [hi, ↓reduceIte]
    have hsum : (∑ j : V, -negAdjMatrix G i j) = ∑ j : V, if j ∉ V₁ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; have h0 : G.matrixWeight j j = 0 := hcomp.1 j; simp [negAdjMatrix_apply, hi, h0]
      · by_cases hj : j ∈ V₁
        · simp [negAdjMatrix_apply, hj, hbip.2.2.2.2.1 (Ne.symm hji) (Or.inl ⟨hi, hj⟩)]
        · simp [negAdjMatrix_apply, hj,
            hbip.2.2.2.2.2 (Or.inl ⟨hi, (hbip.mem_second_iff_not_mem_first j).mpr hj⟩)]
    rw [hsum, Finset.sum_boole]
  · simp only [hi, ↓reduceIte]
    have hi2 : i ∈ V₂ := (hbip.mem_second_iff_not_mem_first i).mpr hi
    have hsum : (∑ j : V, -negAdjMatrix G i j) = ∑ j : V, if j ∈ V₁ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; have h0 : G.matrixWeight j j = 0 := hcomp.1 j; simp [negAdjMatrix_apply, hi, h0]
      · by_cases hj : j ∈ V₁
        · simp [negAdjMatrix_apply, hj, hbip.2.2.2.2.2 (Or.inr ⟨hi2, hj⟩)]
        · simp [negAdjMatrix_apply, hj,
            hbip.2.2.2.2.1 (Ne.symm hji)
              (Or.inr ⟨hi2, (hbip.mem_second_iff_not_mem_first j).mpr hj⟩)]
    rw [hsum, Finset.sum_boole]

/-- Action of `repellingLaplacian G` on a vector `x : V → ℝ` for a strongly balanced `n`-complete
signed graph with bipartition `(V₁, V₂)`. -/
theorem repellingLaplacian_mulVec_of_stronglyBalanced [Fintype V] [DecidableEq V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂)
    (x : V → ℝ) (i : V) :
    (repellingLaplacian G *ᵥ x) i =
      V₁.indicator (fun k ↦
        ((partOneCard V₁ : ℝ) - (partTwoCard V₁ : ℝ)) * x k -
          (∑ j : V, V₁.indicator x j) + ∑ j : V, V₁ᶜ.indicator x j) i +
      V₁ᶜ.indicator (fun k ↦
        ((partTwoCard V₁ : ℝ) - (partOneCard V₁ : ℝ)) * x k -
          (∑ j : V, V₁ᶜ.indicator x j) + ∑ j : V, V₁.indicator x j) i := by
  classical
  have hind1 : (∑ j : V, V₁.indicator x j) = ∑ j ∈ Finset.univ.filter (· ∈ V₁), x j := by
    simp [Set.indicator, Finset.sum_filter]
  have hind2 : (∑ j : V, V₁ᶜ.indicator x j) = ∑ j ∈ Finset.univ.filter (· ∉ V₁), x j := by
    simp [Set.indicator, Finset.sum_filter]
  rw [hind1, hind2]
  have hsplit : (repellingLaplacian G *ᵥ x) i =
      (∑ j ∈ Finset.univ.filter (· ∈ V₁), repellingLaplacian G i j * x j) +
        ∑ j ∈ Finset.univ.filter (· ∉ V₁), repellingLaplacian G i j * x j := by
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V₁) _).symm
  rw [hsplit]
  by_cases hi : i ∈ V₁
  · have hi_not_c : i ∉ V₁ᶜ := Set.notMem_compl_iff.mpr hi
    rw [Set.indicator_of_mem hi, Set.indicator_of_notMem hi_not_c, add_zero]
    have h1 : (∑ j ∈ Finset.univ.filter (· ∈ V₁), repellingLaplacian G i j * x j) =
        ((partOneCard V₁ : ℝ) - (partTwoCard V₁ : ℝ)) * x i -
          ∑ j ∈ Finset.univ.filter (· ∈ V₁), x j := by
      have hterm : ∀ j ∈ Finset.univ.filter (· ∈ V₁), repellingLaplacian G i j * x j =
            (if j = i then ((partOneCard V₁ : ℝ) - (partTwoCard V₁ : ℝ)) * x i else 0) - x j := by
        intro j hj; have hj1 : j ∈ V₁ := (Finset.mem_filter.mp hj).2
        by_cases hji : j = i
        · subst hji; have h0 : G.matrixWeight j j = 0 := hcomp.1 j
          simp only [↓reduceIte, repellingLaplacian_apply,
            posDegree_of_stronglyBalanced hcomp hbip j, negDegree_of_stronglyBalanced hcomp hbip j,
            hj1, adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, h0,
            Int.cast_zero, sub_zero]; ring
        · simp only [hji, Ne.symm hji, ↓reduceIte, repellingLaplacian_apply, adjMatrix_apply,
            SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
            hbip.2.2.2.2.1 (Ne.symm hji) (Or.inl ⟨hi, hj1⟩), Int.cast_one, zero_sub]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' (Finset.univ.filter (· ∈ V₁)) i]; simp [hi]
    have h2 : (∑ j ∈ Finset.univ.filter (· ∉ V₁), repellingLaplacian G i j * x j) =
        ∑ j ∈ Finset.univ.filter (· ∉ V₁), x j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : j ∉ V₁ := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi)
      simp [repellingLaplacian_apply, hij, adjMatrix_apply,
        hbip.2.2.2.2.2 (Or.inl ⟨hi, (hbip.mem_second_iff_not_mem_first j).mpr hj_not⟩)]
    rw [h1, h2]
  · have hi_c : i ∈ V₁ᶜ := hi
    rw [Set.indicator_of_notMem hi, Set.indicator_of_mem hi_c, zero_add]
    have hi2 : i ∈ V₂ := (hbip.mem_second_iff_not_mem_first i).mpr hi
    have h1 : (∑ j ∈ Finset.univ.filter (· ∉ V₁), repellingLaplacian G i j * x j) =
        ((partTwoCard V₁ : ℝ) - (partOneCard V₁ : ℝ)) * x i -
          ∑ j ∈ Finset.univ.filter (· ∉ V₁), x j := by
      have hterm : ∀ j ∈ Finset.univ.filter (· ∉ V₁), repellingLaplacian G i j * x j =
            (if j = i then ((partTwoCard V₁ : ℝ) - (partOneCard V₁ : ℝ)) * x i else 0) - x j := by
        intro j hj; have hj_not : j ∉ V₁ := (Finset.mem_filter.mp hj).2
        by_cases hji : j = i
        · subst hji; have h0 : G.matrixWeight j j = 0 := hcomp.1 j
          simp only [↓reduceIte, repellingLaplacian_apply,
            posDegree_of_stronglyBalanced hcomp hbip j, negDegree_of_stronglyBalanced hcomp hbip j,
            hj_not, adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, h0,
            Int.cast_zero, sub_zero]; ring
        · simp only [hji, Ne.symm hji, ↓reduceIte, repellingLaplacian_apply, adjMatrix_apply,
            SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
            hbip.2.2.2.2.1 (Ne.symm hji)
              (Or.inr ⟨hi2, (hbip.mem_second_iff_not_mem_first j).mpr hj_not⟩),
            Int.cast_one, zero_sub]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' (Finset.univ.filter (· ∉ V₁)) i]; simp [hi]
    have h2 : (∑ j ∈ Finset.univ.filter (· ∈ V₁), repellingLaplacian G i j * x j) =
        ∑ j ∈ Finset.univ.filter (· ∈ V₁), x j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ∈ V₁ := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj1)
      simp [repellingLaplacian_apply, hij, adjMatrix_apply, hbip.2.2.2.2.2 (Or.inr ⟨hi2, hj1⟩)]
    rw [h2, h1]; ring

/-- **Theorem 2** (Section IV.A, Eq. 11 & Appendix A): if `G` is an `n`-complete signed graph
admitting a strongly balanced bipartition `(V₁, V₂)`, then its ground state energy attains the
lower bound `E⁰(G) = -n`. -/
theorem theorem_two_stronglyBalanced_groundStateEnergy_eq [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂) :
    groundStateEnergy G = -(Fintype.card V : ℝ) := by
  classical
  let n₁ : ℕ := partOneCard V₁
  let n₂ : ℕ := partTwoCard V₁
  have hn₂_pos : 0 < n₂ := by
    rw [show n₂ = partTwoCard V₁ from rfl, partTwoCard_eq_card_filter]
    refine Finset.card_pos.mpr ?_
    rcases hbip.2.1 with ⟨v₂, hv₂⟩
    exact ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ v₂,
      (hbip.mem_second_iff_not_mem_first v₂).mp hv₂⟩⟩
  have hcard_eq : (n₁ : ℝ) + (n₂ : ℝ) = (Fintype.card V : ℝ) := by
    dsimp only [n₁, n₂]; exact_mod_cast partOneCard_add_partTwoCard V₁
  let ν : V → ℝ := fun i ↦ if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ)
  have hν_ne : ν ≠ 0 := by
    intro h0; rcases hbip.1 with ⟨v₁, hv₁⟩; have hv := congrFun h0 v₁
    simp only [ν, hv₁, ↓reduceIte, Pi.zero_apply, Nat.cast_eq_zero] at hv; omega
  have hν_eig : repellingLaplacian G *ᵥ ν = (-(Fintype.card V : ℝ)) • ν := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, repellingLaplacian_mulVec_of_stronglyBalanced hcomp hbip ν i]
    have hind1 : (∑ j : V, V₁.indicator ν j) = ∑ j ∈ Finset.univ.filter (· ∈ V₁), ν j := by
      simp [Set.indicator, Finset.sum_filter]
    have hind2 : (∑ j : V, V₁ᶜ.indicator ν j) = ∑ j ∈ Finset.univ.filter (· ∉ V₁), ν j := by
      simp [Set.indicator, Finset.sum_filter]
    have hs1 : (∑ j ∈ Finset.univ.filter (· ∈ V₁), ν j) = (n₁ : ℝ) * (n₂ : ℝ) := by
      have : ∀ j ∈ Finset.univ.filter (· ∈ V₁), ν j = (n₂ : ℝ) := fun j hj ↦ by
        simp [ν, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
        ← partOneCard_eq_card_filter]
    have hs2 : (∑ j ∈ Finset.univ.filter (· ∉ V₁), ν j) = -((n₂ : ℝ) * (n₁ : ℝ)) := by
      have : ∀ j ∈ Finset.univ.filter (· ∉ V₁), ν j = -(n₁ : ℝ) := fun j hj ↦ by
        simp [ν, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
        ← partTwoCard_eq_card_filter]; dsimp only [n₂]
      ring
    rw [hind1, hind2, hs1, hs2]
    by_cases hi : i ∈ V₁
    · simp only [hi, Set.indicator_of_mem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi),
        add_zero, ↓reduceIte, ν]
      linear_combination -(n₂ : ℝ) * hcard_eq
    · have hic : i ∈ V₁ᶜ := hi
      simp only [hi, hic, Set.indicator_of_notMem hi, Set.indicator_of_mem, zero_add, ↓reduceIte, ν]
      linear_combination (n₁ : ℝ) * hcard_eq
  have hdot_ne : ν ⬝ᵥ ν ≠ 0 := fun h0 ↦ hν_ne <| funext fun i ↦ mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (ν j)).mp h0 i (Finset.mem_univ i)
  have hray : Matrix.rayleighQuotient (repellingLaplacian G) ν = -(Fintype.card V : ℝ) := by
    rw [Matrix.rayleighQuotient_def, hν_eig, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ hdot_ne]
  have hle : groundStateEnergy G ≤ -(Fintype.card V : ℝ) := by
    rw [groundStateEnergy_def, ← hray]
    exact (isHermitian_repellingLaplacian G).eigenvaluesInc_zero_le_rayleighQuotient hν_ne
  exact le_antisymm hle (theorem_one_groundStateEnergy_ge_neg_card hcomp)

/-- **Theorem 2** (balance formulation via Harary's theorem): any `n`-complete balanced signed
graph `G` with at least one negative edge satisfies `E⁰(G) = -n`. -/
theorem theorem_two_of_isBalanced [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    (hbal : G.IsBalanced) (hneg : (negEdgeSet G).Nonempty) :
    groundStateEnergy G = -(Fintype.card V : ℝ) := by
  obtain ⟨V₁, V₂, hbip⟩ := isStronglyBalancedBipartition_of_isBalanced hcomp hbal hneg
  exact theorem_two_stronglyBalanced_groundStateEnergy_eq hcomp hbip

end TheoremTwo

end Papers.arxiv_2302_07129
