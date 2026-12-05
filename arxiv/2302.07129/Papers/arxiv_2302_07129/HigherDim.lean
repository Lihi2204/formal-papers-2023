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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional SHEEP Embeddings and Generalized Distance Hamiltonian

This module formalizes Sections V.A and V.B of Babul and Lambiotte (`arXiv:2302.07129v1`) on
canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

* **Simplex embedding of the $n$-complete negative graph (Section V.A, Eq. 11)**:
  `eigenvaluesInc_completeNeg_of_lt`, `eigenvaluesInc_completeNeg_last`,
  `inner_sheepEmbedding_completeNeg`, and `norm_sq_sub_sheepEmbedding_completeNeg`.
* **Higher-dimensional distance matrix and generalized Hamiltonian (Section V.B, Eqs. 12–24)**:
  `distMatrix_eq_sum_rankOneDistMatrix`, `distHamiltonian_rankOneDistMatrix_eq`,
  `distHamiltonian_distMatrix_eq`, `normDistHamiltonian_distMatrix_eq`,
  `generalizedHamiltonian_completeNeg_ge`, `generalizedHamiltonian_completeNeg_eq_at_pred`, and
  `generalizedHamiltonian_completeNeg_gt_of_lt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.07129v1`), Section V:
* Section V.A, Eq. (11): `eigenvaluesInc_completeNeg_of_lt`, `eigenvaluesInc_completeNeg_last`,
  `inner_sheepEmbedding_completeNeg`, `norm_sq_sub_sheepEmbedding_completeNeg`.
* Section V.B, Eqs. (12)–(24): `distMatrix_eq_sum_rankOneDistMatrix`,
  `distHamiltonian_rankOneDistMatrix_eq`, `distHamiltonian_distMatrix_eq`,
  `normDistHamiltonian_distMatrix_eq`, `generalizedHamiltonian_completeNeg_ge`,
  `generalizedHamiltonian_completeNeg_eq_at_pred`, `generalizedHamiltonian_completeNeg_gt_of_lt`.

## Formalization Notes

None in statements; `normDistHamiltonian_distMatrix_eq` and the normalized clauses in
`generalizedHamiltonian_completeNeg_*` preserve the $\frac{1}{2}$-prefactored ordered-pair
convention alongside the unscaled ordered-pair statements (see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2302_07129

/-! ### 1. Simplex Embedding of the $n$-Complete Negative Graph (Section V.A) -/

section CompleteNegSimplex

private lemma adjMatrix_completeNegSignedGraph (V : Type*) [DecidableEq V] (i j : V) :
    adjMatrix (completeNegSignedGraph V) i j = if i = j then 0 else -1 := by
  rw [adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
    completeNegSignedGraph_def]
  by_cases hij : i = j
  · subst hij
    have hloop :
        (SimpleGraph.LoopedSignedGraph.ofSimpleGraph (⊤ : SimpleGraph V)
          (fun _ ↦ -1) (fun _ ↦ none)).loopWeight i = 0 := by
      simp
    simpa [SimpleGraph.LoopedSignedGraph.loopWeight_def] using hloop
  · rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ (by simp [hij]),
      SimpleGraph.LoopedSignedGraph.edgeSign_ofSimpleGraph_of_mem (by simp [hij])]
    simp [hij]

private lemma posAdjMatrix_completeNegSignedGraph (V : Type*) :
    posAdjMatrix (completeNegSignedGraph V) = 0 := by
  classical
  ext i j
  rw [posAdjMatrix_apply, Matrix.zero_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply]
  have h := adjMatrix_completeNegSignedGraph V i j
  rw [adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply] at h
  by_cases hij : i = j
  · rw [ite_eq_left hij] at h
    have hi : (completeNegSignedGraph V).matrixWeight i j = 0 := by exact_mod_cast h
    simp [hi]
  · rw [ite_eq_right hij] at h
    have hi : (completeNegSignedGraph V).matrixWeight i j = -1 := by exact_mod_cast h
    simp [hi]

private lemma negAdjMatrix_completeNegSignedGraph (V : Type*) [DecidableEq V] (i j : V) :
    negAdjMatrix (completeNegSignedGraph V) i j = if i = j then 0 else -1 := by
  have hadj := adjMatrix_completeNegSignedGraph V i j
  rw [adjMatrix_eq_posAdjMatrix_add_negAdjMatrix, posAdjMatrix_completeNegSignedGraph,
    Matrix.add_apply, Matrix.zero_apply, zero_add] at hadj
  exact hadj

private lemma posDegree_completeNegSignedGraph (V : Type*) [Fintype V] (i : V) :
    posDegree (completeNegSignedGraph V) i = 0 := by
  rw [posDegree_def, posAdjMatrix_completeNegSignedGraph]
  simp

private lemma negDegree_completeNegSignedGraph (V : Type*) [Fintype V] (i : V) :
    negDegree (completeNegSignedGraph V) i = (Fintype.card V : ℝ) - 1 := by
  classical
  have : Nonempty V := ⟨i⟩
  rw [negDegree_def]
  have hsum_eq : ∑ j : V, negAdjMatrix (completeNegSignedGraph V) i j =
      ∑ j : V, (if i = j then (0 : ℝ) else -1) :=
    Finset.sum_congr rfl fun j _ ↦ negAdjMatrix_completeNegSignedGraph V i j
  rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
  have her : ∑ x ∈ Finset.univ.erase i, (if i = x then (0 : ℝ) else (-1 : ℝ)) =
      ∑ x ∈ Finset.univ.erase i, (-1 : ℝ) :=
    Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx).symm
  rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, mul_neg_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  ring

private lemma repellingLaplacian_completeNegSignedGraph_apply (V : Type*) [Fintype V]
    [DecidableEq V] (i j : V) :
    repellingLaplacian (completeNegSignedGraph V) i j =
      if i = j then -((Fintype.card V : ℝ) - 1) else 1 := by
  rw [repellingLaplacian_apply, posDegree_completeNegSignedGraph,
    negDegree_completeNegSignedGraph, adjMatrix_completeNegSignedGraph]
  split_ifs <;> ring

private lemma repellingLaplacian_completeNegSignedGraph_mulVec (V : Type*) [Fintype V]
    [DecidableEq V] (v : V → ℝ) (i : V) :
    (repellingLaplacian (completeNegSignedGraph V) *ᵥ v) i =
      (∑ j : V, v j) - (Fintype.card V : ℝ) * v i := by
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : V, (if i = j then -((Fintype.card V : ℝ) - 1) else 1) * v j =
      v j - (if i = j then (Fintype.card V : ℝ) * v j else 0) := by
    intro j
    split_ifs <;> ring
  have hsum_eq : ∑ j : V, (if i = j then -((Fintype.card V : ℝ) - 1) else 1) * v j =
      ∑ j : V, (v j - (if i = j then (Fintype.card V : ℝ) * v j else 0)) :=
    Finset.sum_congr rfl fun j _ ↦ hsplit j
  simp_rw [repellingLaplacian_completeNegSignedGraph_apply]
  rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]

private lemma completeNeg_eigenvector_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (r : Fin (Fintype.card V)) :
    let G_neg := completeNegSignedGraph V
    let lam := (isHermitian_repellingLaplacian G_neg).eigenvaluesInc r
    (lam = -(Fintype.card V : ℝ) ∧
      ∑ i : V, (ascEigenbasis G_neg r).ofLp i = 0) ∨
    (lam = 0 ∧ ∀ i : V, (ascEigenbasis G_neg r).ofLp i =
      (ascEigenbasis G_neg r).ofLp (Fintype.equivFin V |>.symm ⟨0, by omega⟩)) := by
  intro G_neg lam
  set w := (ascEigenbasis G_neg r).ofLp
  have hw_eig : ∀ i : V, (∑ j : V, w j) - (Fintype.card V : ℝ) * w i = lam * w i := by
    intro i
    have h := congrFun (repellingLaplacian_mulVec_ascEigenbasis G_neg r) i
    rw [repellingLaplacian_completeNegSignedGraph_mulVec] at h
    simpa [w, lam] using h
  have hsum_eq :
      (lam + (Fintype.card V : ℝ)) * (∑ i : V, w i) = (Fintype.card V : ℝ) * ∑ j : V, w j := by
    have h1 : ∑ i : V, ((∑ j : V, w j) - (Fintype.card V : ℝ) * w i) = ∑ i : V, lam * w i :=
      Finset.sum_congr rfl fun i _ ↦ hw_eig i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    linarith
  by_cases hlam0 : lam = 0
  · right
    refine ⟨hlam0, fun i ↦ ?_⟩
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hi := hw_eig i
    have h0 := hw_eig ((Fintype.equivFin V).symm ⟨0, by omega⟩)
    rw [hlam0, zero_mul] at hi h0
    exact mul_left_cancel₀ hn_ne (by linarith)
  · left
    have hsum0 : ∑ i : V, w i = 0 := by
      have : lam * (∑ i : V, w i) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hlam0
    refine ⟨?_, hsum0⟩
    have hw_ne : ∃ i : V, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ascEigenbasis G_neg r = 0 := PiLp.ext fun i ↦ hall i
      have hnorm := (ascEigenbasis G_neg).orthonormal.1 r
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    obtain ⟨i₀, hi₀⟩ := hw_ne
    have hi := hw_eig i₀
    rw [hsum0, zero_sub] at hi
    have : (lam + (Fintype.card V : ℝ)) * w i₀ = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right hi₀]

private lemma completeNeg_zero_eig_unique {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) {r₁ r₂ : Fin (Fintype.card V)}
    (h1 : (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc r₁ = 0)
    (h2 : (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc r₂ = 0) :
    r₁ = r₂ := by
  by_contra hne
  set G_neg := completeNegSignedGraph V
  set i₀ : V := (Fintype.equivFin V).symm ⟨0, by omega⟩
  have hc1 : ∀ i : V, (ascEigenbasis G_neg r₁).ofLp i = (ascEigenbasis G_neg r₁).ofLp i₀ := by
    rcases completeNeg_eigenvector_dichotomy hcard r₁ with ⟨hneg, _⟩ | ⟨_, hconst⟩
    · have : (Fintype.card V : ℝ) = 0 := by linarith
      exact False.elim ((Nat.cast_ne_zero.mpr (by omega)) this)
    · exact hconst
  have hc2 : ∀ i : V, (ascEigenbasis G_neg r₂).ofLp i = (ascEigenbasis G_neg r₂).ofLp i₀ := by
    rcases completeNeg_eigenvector_dichotomy hcard r₂ with ⟨hneg, _⟩ | ⟨_, hconst⟩
    · have : (Fintype.card V : ℝ) = 0 := by linarith
      exact False.elim ((Nat.cast_ne_zero.mpr (by omega)) this)
    · exact hconst
  have horth : inner ℝ (ascEigenbasis G_neg r₁) (ascEigenbasis G_neg r₂) = 0 :=
    (ascEigenbasis G_neg).orthonormal.2 hne
  rw [PiLp.inner_apply] at horth
  simp_rw [RCLike.inner_apply, conj_trivial, hc1, hc2, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at horth
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod0 : (ascEigenbasis G_neg r₂).ofLp i₀ * (ascEigenbasis G_neg r₁).ofLp i₀ = 0 :=
    (mul_eq_zero.mp horth).resolve_left hn_ne
  rcases mul_eq_zero.mp hprod0 with h0 | h0
  · have hz : ascEigenbasis G_neg r₂ = 0 := PiLp.ext fun i ↦ by rw [hc2 i, h0]; rfl
    have hn := (ascEigenbasis G_neg).orthonormal.1 r₂
    rw [hz, norm_zero] at hn
    norm_num at hn
  · have hz : ascEigenbasis G_neg r₁ = 0 := PiLp.ext fun i ↦ by rw [hc1 i, h0]; rfl
    have hn := (ascEigenbasis G_neg).orthonormal.1 r₁
    rw [hz, norm_zero] at hn
    norm_num at hn

private lemma completeNeg_exists_zero_eig {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    ∃ r₀ : Fin (Fintype.card V),
      (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc r₀ = 0 := by
  by_contra hnone
  push Not at hnone
  set G_neg := completeNegSignedGraph V
  set u₀ : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  have hcoeff : ∀ r : Fin (Fintype.card V), (ascEigenbasis G_neg).repr u₀ r = 0 := by
    intro r
    rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, u₀, one_mul]
    rcases completeNeg_eigenvector_dichotomy hcard r with ⟨_, hsum0⟩ | ⟨h0, _⟩
    · exact hsum0
    · exact False.elim (hnone r h0)
  have hu0 : u₀ = 0 := (ascEigenbasis G_neg).repr.injective (by ext r; simp [hcoeff r])
  have hi₀ : u₀.ofLp ((Fintype.equivFin V).symm ⟨0, by omega⟩) = (0 : ℝ) :=
    congrFun (congrArg WithLp.ofLp hu0) _
  simp [u₀] at hi₀

/-- For the `n`-complete negative signed graph (`n ≥ 2`), the first `n - 1` ascending eigenvalues
of the repelling Laplacian all equal `-n`. -/
theorem eigenvaluesInc_completeNeg_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (r : Fin (Fintype.card V)) (hr : r.1 < Fintype.card V - 1) :
    (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc r =
      -(Fintype.card V : ℝ) := by
  obtain ⟨r₀, hr₀⟩ := completeNeg_exists_zero_eig hcard
  have hmono := (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc_mono
  have hr₀_eq : r₀.1 = Fintype.card V - 1 := by
    by_contra hne
    have hlt : r₀ < ⟨Fintype.card V - 1, by omega⟩ := by
      rw [Fin.lt_def]; change r₀.1 < Fintype.card V - 1; omega
    have hle := hmono hlt.le
    rcases completeNeg_eigenvector_dichotomy hcard ⟨Fintype.card V - 1, by omega⟩ with
      ⟨hneg, _⟩ | ⟨h0, _⟩
    · have : (0 : ℝ) ≤ -(Fintype.card V : ℝ) := by linarith
      have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    · exact hne (congrArg Fin.val (completeNeg_zero_eig_unique hcard hr₀ h0))
  have hr_ne : r ≠ r₀ := fun h ↦ by omega
  rcases completeNeg_eigenvector_dichotomy hcard r with ⟨hneg, _⟩ | ⟨h0, _⟩
  · exact hneg
  · exact False.elim (hr_ne (completeNeg_zero_eig_unique hcard h0 hr₀))

/-- For the `n`-complete negative signed graph (`n ≥ 2`), the largest ascending eigenvalue
`λ_{n-1}` of the repelling Laplacian equals `0`. -/
theorem eigenvaluesInc_completeNeg_last {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc
      ⟨Fintype.card V - 1, by omega⟩ = 0 := by
  obtain ⟨r₀, hr₀⟩ := completeNeg_exists_zero_eig hcard
  have hmono := (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc_mono
  have hr₀_eq : r₀ = ⟨Fintype.card V - 1, by omega⟩ := by
    have hval : r₀.1 = Fintype.card V - 1 := by
      by_contra hne
      have hlt : r₀ < ⟨Fintype.card V - 1, by omega⟩ := by
        rw [Fin.lt_def]; change r₀.1 < Fintype.card V - 1; omega
      have hle := hmono hlt.le
      have hneg := eigenvaluesInc_completeNeg_of_lt hcard r₀ (by omega)
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    exact Fin.ext hval
  rwa [← hr₀_eq]

private lemma sum_ascEigenbasis_completeNeg_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (r : Fin (Fintype.card V)) (hr : r.1 < Fintype.card V - 1) :
    ∑ i : V, (ascEigenbasis (completeNegSignedGraph V) r).ofLp i = 0 := by
  have heig := eigenvaluesInc_completeNeg_of_lt hcard r hr
  rcases completeNeg_eigenvector_dichotomy hcard r with ⟨_, hsum0⟩ | ⟨h0, _⟩
  · exact hsum0
  · have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith

private lemma ascEigenbasis_completeNeg_last_mul {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (i j : V) :
    let r_last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    (ascEigenbasis (completeNegSignedGraph V) r_last).ofLp i *
      (ascEigenbasis (completeNegSignedGraph V) r_last).ofLp j = 1 / (Fintype.card V : ℝ) := by
  intro r_last
  set G_neg := completeNegSignedGraph V
  set i₀ : V := (Fintype.equivFin V).symm ⟨0, by omega⟩
  have hc : ∀ v : V,
      (ascEigenbasis G_neg r_last).ofLp v = (ascEigenbasis G_neg r_last).ofLp i₀ := by
    have hlast := eigenvaluesInc_completeNeg_last hcard
    rcases completeNeg_eigenvector_dichotomy hcard r_last with ⟨hneg, _⟩ | ⟨_, hconst⟩
    · have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    · exact hconst
  have hnorm : ‖ascEigenbasis G_neg r_last‖ ^ 2 = 1 := by
    rw [(ascEigenbasis G_neg).orthonormal.1 r_last, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  simp_rw [Real.norm_eq_abs, sq_abs, hc, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hnorm
  rw [hc i, hc j, ← sq]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eq_div_of_mul_eq hn_ne (by linarith)

private lemma sum_ascEigenbasis_mul_eq_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    ∑ r : Fin (Fintype.card V), (ascEigenbasis G r).ofLp i * (ascEigenbasis G r).ofLp j =
      if i = j then 1 else 0 := by
  have hp := (ascEigenbasis G).sum_inner_mul_inner
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul, PiLp.ofLp_single, Pi.single_apply, eq_comm] at hp
  exact hp.symm

/-- In `k = n - 1` dimensions, the SHEEP embedding `a_i` of the `n`-complete negative graph
forms a regular `(n - 1)`-simplex centered at the origin with inner products
`⟪a_i, a_j⟫ = (n - 1) / n` for `i = j` and `-1 / n` for `i ≠ j` (Section V.A, Eq. 11). -/
theorem inner_sheepEmbedding_completeNeg {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (hk : Fintype.card V - 1 ≤ Fintype.card V) (i j : V) :
    inner ℝ (sheepEmbedding (completeNegSignedGraph V) (Fintype.card V - 1) hk i)
      (sheepEmbedding (completeNegSignedGraph V) (Fintype.card V - 1) hk j) =
      if i = j then ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)
      else -(1 : ℝ) / (Fintype.card V : ℝ) := by
  set G_neg := completeNegSignedGraph V
  have hfull := sum_ascEigenbasis_mul_eq_ite G_neg i j
  have hcard_eq : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel (by omega)
  rw [← Fin.sum_congr' _ hcard_eq, Fin.sum_univ_castSucc] at hfull
  have hlast :
      ((ascEigenbasis G_neg) (Fin.cast hcard_eq (Fin.last (Fintype.card V - 1)))).ofLp i *
        ((ascEigenbasis G_neg) (Fin.cast hcard_eq (Fin.last (Fintype.card V - 1)))).ofLp j =
        1 / (Fintype.card V : ℝ) := by
    have h0 := ascEigenbasis_completeNeg_last_mul hcard i j
    dsimp only at h0
    have hlast_idx : (⟨Fintype.card V - 1, by omega⟩ : Fin (Fintype.card V)) =
        Fin.cast hcard_eq (Fin.last (Fintype.card V - 1)) := by ext; simp
    rw [hlast_idx] at h0
    exact h0
  have hcast : ∀ r : Fin (Fintype.card V - 1),
      (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩ : Fin (Fintype.card V)) =
        Fin.cast hcard_eq r.castSucc := fun r ↦ by ext; rfl
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, sheepEmbedding_ofLp_apply]
  simp_rw [hcast]
  have hcomm_sum : ∑ x : Fin (Fintype.card V - 1),
      (ascEigenbasis G_neg (Fin.cast hcard_eq x.castSucc)).ofLp j *
        (ascEigenbasis G_neg (Fin.cast hcard_eq x.castSucc)).ofLp i =
      ∑ x : Fin (Fintype.card V - 1),
        (ascEigenbasis G_neg (Fin.cast hcard_eq x.castSucc)).ofLp i *
          (ascEigenbasis G_neg (Fin.cast hcard_eq x.castSucc)).ofLp j :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm_sum]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hij : i = j
  · subst hij
    simp only [ite_true] at hfull ⊢
    have : ∑ x : Fin (Fintype.card V - 1),
        (ascEigenbasis G_neg (Fin.cast hcard_eq x.castSucc)).ofLp i *
          (ascEigenbasis G_neg (Fin.cast hcard_eq x.castSucc)).ofLp i =
        1 - 1 / (Fintype.card V : ℝ) := by linarith
    rw [this, sub_div, div_self hn_ne]
  · simp only [hij, ite_false] at hfull ⊢
    rw [neg_div]
    linarith

/-- Every pair of distinct nodes in the `(n - 1)`-dimensional SHEEP embedding of the
`n`-complete negative graph has squared Euclidean distance `‖a_i - a_j‖² = 2` (Section V.A). -/
theorem norm_sq_sub_sheepEmbedding_completeNeg {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (hk : Fintype.card V - 1 ≤ Fintype.card V) {i j : V}
    (hij : i ≠ j) :
    ‖sheepEmbedding (completeNegSignedGraph V) (Fintype.card V - 1) hk i -
      sheepEmbedding (completeNegSignedGraph V) (Fintype.card V - 1) hk j‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq, inner_sheepEmbedding_completeNeg hcard hk, ite_true,
    hij, ite_false]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

end CompleteNegSimplex

/-! ### 2. Higher-Dimensional Distance Matrix and Generalized Hamiltonian (Section V.B) -/

section HigherDimHamiltonian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-dimensional squared distance matrix `D(k)` decomposes additively as the sum of the
rank-one squared distance matrices `D(w_r)` of the first `k` ascending eigenvectors (Eq. 13). -/
theorem distMatrix_eq_sum_rankOneDistMatrix (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    distMatrix G k hk =
      ∑ r : Fin k, rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp := by
  ext i j
  rw [distMatrix_apply, Matrix.sum_apply, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, sheepEmbedding_ofLp_apply, Real.norm_eq_abs, sq_abs,
    rankOneDistMatrix_apply]

/-- For any real vector `u : V → ℝ`, the distance Hamiltonian evaluated on the rank-one squared
distance matrix `D(u)_{ij} = (u_i - u_j)²` equals `2 * (u ⬝ᵥ (L_r *ᵥ u))`. -/
theorem distHamiltonian_rankOneDistMatrix_eq (G : SimpleGraph.LoopedSignedGraph V) (u : V → ℝ) :
    distHamiltonian G (rankOneDistMatrix u) = 2 * (u ⬝ᵥ (repellingLaplacian G *ᵥ u)) := by
  rw [distHamiltonian_def, ← Finset.sum_add_distrib]
  have hterm : ∀ i j : V,
      posAdjMatrix G i j * rankOneDistMatrix u i j + negAdjMatrix G i j * rankOneDistMatrix u i j =
        adjMatrix G i j * (u i ^ 2 + u j ^ 2) - 2 * (u i * adjMatrix G i j * u j) := by
    intro i j
    rw [rankOneDistMatrix_apply, adjMatrix_eq_posAdjMatrix_add_negAdjMatrix, Matrix.add_apply]
    ring
  have hrow_step : ∀ i : V,
      (∑ j : V, posAdjMatrix G i j * rankOneDistMatrix u i j +
        ∑ j : V, negAdjMatrix G i j * rankOneDistMatrix u i j) =
      ∑ j : V, (adjMatrix G i j * (u i ^ 2 + u j ^ 2) - 2 * (u i * adjMatrix G i j * u j)) := by
    intro i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  refine (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hrow_step i).trans ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add]
  have hrow : ∑ i : V, ∑ j : V, adjMatrix G i j * u i ^ 2 =
      ∑ i : V, (posDegree G i - negDegree G i) * u i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, adjMatrix_eq_posAdjMatrix_add_negAdjMatrix]
    simp only [Matrix.add_apply, Finset.sum_add_distrib, posDegree_def, negDegree_def]
    ring
  have hcol : ∑ i : V, ∑ j : V, adjMatrix G i j * u j ^ 2 =
      ∑ i : V, (posDegree G i - negDegree G i) * u i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : ∀ i : V, adjMatrix G i j = adjMatrix G j i := fun i ↦ (isSymm_adjMatrix G).apply j i
    have hsym_sum : ∑ i : V, adjMatrix G i j * u j ^ 2 = ∑ i : V, adjMatrix G j i * u j ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsym i]
    rw [hsym_sum, ← Finset.sum_mul, adjMatrix_eq_posAdjMatrix_add_negAdjMatrix]
    simp only [Matrix.add_apply, Finset.sum_add_distrib, posDegree_def, negDegree_def]
    ring
  rw [hrow, hcol]
  simp only [dotProduct, Matrix.mulVec, repellingLaplacian_apply, Finset.mul_sum, sub_mul,
    ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hmul : ∀ i : V,
      2 * (u i * (posDegree G i * u i - negDegree G i * u i - ∑ x : V, adjMatrix G i x * u x)) =
      2 * posDegree G i * u i ^ 2 - 2 * negDegree G i * u i ^ 2 -
        ∑ x : V, 2 * (u i * adjMatrix G i x * u x) := by
    intro i
    have hinner : 2 * (u i * ∑ x : V, adjMatrix G i x * u x) =
        ∑ x : V, 2 * (u i * adjMatrix G i x * u x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    calc 2 * (u i * (posDegree G i * u i - negDegree G i * u i -
              ∑ x : V, adjMatrix G i x * u x))
        = 2 * posDegree G i * u i ^ 2 - 2 * negDegree G i * u i ^ 2 -
            2 * (u i * ∑ x : V, adjMatrix G i x * u x) := by ring
      _ = 2 * posDegree G i * u i ^ 2 - 2 * negDegree G i * u i ^ 2 -
            ∑ x : V, 2 * (u i * adjMatrix G i x * u x) := by rw [hinner]
  have houter :
      ∑ i : V, 2 * (u i * (posDegree G i * u i - negDegree G i * u i -
        ∑ x : V, adjMatrix G i x * u x)) =
      (∑ i : V, 2 * posDegree G i * u i ^ 2) - (∑ i : V, 2 * negDegree G i * u i ^ 2) -
        (∑ i : V, ∑ x : V, 2 * (u i * adjMatrix G i x * u x)) := by
    refine (Finset.sum_congr rfl fun i _ ↦ hmul i).trans ?_
    simp only [Finset.sum_sub_distrib]
  refine Eq.trans ?_ houter.symm
  simp only [← Finset.mul_sum]
  have h2pos : ∑ i : V, 2 * posDegree G i * u i ^ 2 = 2 * ∑ i : V, posDegree G i * u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2neg : ∑ i : V, 2 * negDegree G i * u i ^ 2 = 2 * ∑ i : V, negDegree G i * u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2pos, h2neg]
  ring

/-- The unnormalized distance Hamiltonian `H(D(k))` equals `2 * ∑_{r < k} λ_r`. -/
theorem distHamiltonian_distMatrix_eq (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    distHamiltonian G (distMatrix G k hk) =
      2 * ∑ r : Fin k,
        (isHermitian_repellingLaplacian G).eigenvaluesInc ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩ := by
  rw [distMatrix_eq_sum_rankOneDistMatrix, distHamiltonian_def]
  simp only [Matrix.sum_apply, Finset.mul_sum]
  have hpos_swap : ∑ i : V, ∑ j : V, ∑ r : Fin k,
      posAdjMatrix G i j *
        rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j =
      ∑ r : Fin k, ∑ i : V, ∑ j : V,
        posAdjMatrix G i j *
          rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j := by
    calc ∑ i : V, ∑ j : V, ∑ r : Fin k,
            posAdjMatrix G i j *
              rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j
        = ∑ i : V, ∑ r : Fin k, ∑ j : V,
            posAdjMatrix G i j *
              rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : V, ∑ j : V,
            posAdjMatrix G i j *
              rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j :=
          Finset.sum_comm
  have hneg_swap : ∑ i : V, ∑ j : V, ∑ r : Fin k,
      negAdjMatrix G i j *
        rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j =
      ∑ r : Fin k, ∑ i : V, ∑ j : V,
        negAdjMatrix G i j *
          rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j := by
    calc ∑ i : V, ∑ j : V, ∑ r : Fin k,
            negAdjMatrix G i j *
              rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j
        = ∑ i : V, ∑ r : Fin k, ∑ j : V,
            negAdjMatrix G i j *
              rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : V, ∑ j : V,
            negAdjMatrix G i j *
              rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j :=
          Finset.sum_comm
  have hlin : ∀ r : Fin k,
      ∑ i : V, ∑ j : V, posAdjMatrix G i j *
        rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j +
      ∑ i : V, ∑ j : V, negAdjMatrix G i j *
        rankOneDistMatrix (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i j =
      2 * (isHermitian_repellingLaplacian G).eigenvaluesInc ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩ := by
    intro r
    rw [← distHamiltonian_def, distHamiltonian_rankOneDistMatrix_eq,
      repellingLaplacian_mulVec_ascEigenbasis, dotProduct_smul, smul_eq_mul]
    have hnorm : (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp ⬝ᵥ
        (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp = 1 := by
      have hn := (ascEigenbasis G).orthonormal.1 ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : Real.sqrt (∑ i : V,
          ‖(ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i‖ ^ 2) ^ 2 = 1 ^ 2 := by
        rw [hn]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    rw [hnorm, mul_one]
  rw [hpos_swap, hneg_swap, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ ↦ hlin r).trans ?_
  rw [← Finset.mul_sum]

/-- The ordered-pair-normalized distance Hamiltonian `H_norm(D(k))` equals `∑_{r < k} λ_r`
(Eq. 17). -/
theorem normDistHamiltonian_distMatrix_eq (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    normDistHamiltonian G (distMatrix G k hk) =
      ∑ r : Fin k,
        (isHermitian_repellingLaplacian G).eigenvaluesInc ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩ := by
  rw [normDistHamiltonian_def, distHamiltonian_distMatrix_eq]
  ring

private lemma distHamiltonian_completeNeg_eq (hcard : 2 ≤ Fintype.card V) (k : ℕ)
    (hk : k ≤ Fintype.card V - 1) :
    distHamiltonian (completeNegSignedGraph V)
      (distMatrix (completeNegSignedGraph V) k (by omega)) =
      -2 * (k : ℝ) * (Fintype.card V : ℝ) := by
  rw [distHamiltonian_distMatrix_eq]
  have heig : ∀ r : Fin k,
      (isHermitian_repellingLaplacian (completeNegSignedGraph V)).eigenvaluesInc
        ⟨r.1, Nat.lt_of_lt_of_le r.2 (by omega)⟩ = -(Fintype.card V : ℝ) :=
    fun r ↦ eigenvaluesInc_completeNeg_of_lt hcard _ (by dsimp; omega)
  simp_rw [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_distMatrix_completeNeg_eq (hcard : 2 ≤ Fintype.card V) (k : ℕ)
    (hk : k ≤ Fintype.card V - 1) :
    ∑ i : V, ∑ j : V, distMatrix (completeNegSignedGraph V) k (by omega) i j =
      2 * (k : ℝ) * (Fintype.card V : ℝ) := by
  have hham := distHamiltonian_completeNeg_eq hcard k hk
  rw [distHamiltonian_def, posAdjMatrix_completeNegSignedGraph] at hham
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hham
  have hterm : ∀ i j : V,
      negAdjMatrix (completeNegSignedGraph V) i j *
        distMatrix (completeNegSignedGraph V) k (by omega) i j =
        -distMatrix (completeNegSignedGraph V) k (by omega) i j := by
    intro i j
    rw [negAdjMatrix_completeNegSignedGraph]
    by_cases hij : i = j
    · subst hij; simp [distMatrix_apply]
    · simp [hij]
  have hsum_eq : ∑ i : V, ∑ j : V,
      negAdjMatrix (completeNegSignedGraph V) i j *
        distMatrix (completeNegSignedGraph V) k (by omega) i j =
      ∑ i : V, ∑ j : V, -distMatrix (completeNegSignedGraph V) k (by omega) i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum_eq] at hham
  simp only [Finset.sum_neg_distrib] at hham
  linarith

private lemma offDiag_cs_completeNeg (hcard : 2 ≤ Fintype.card V) (k : ℕ)
    (hk : k ≤ Fintype.card V - 1) :
    let D := distMatrix (completeNegSignedGraph V) k (by omega)
    let S := (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 ≠ p.2
    (S.card : ℝ) = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ∧
    ∑ p ∈ S, D p.1 p.2 = 2 * (k : ℝ) * (Fintype.card V : ℝ) ∧
    ∑ p ∈ S, D p.1 p.2 ^ 2 = ∑ i : V, ∑ j : V, D i j ^ 2 ∧
    (2 * (k : ℝ) * (Fintype.card V : ℝ)) ^ 2 ≤
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * ∑ i : V, ∑ j : V, D i j ^ 2 := by
  intro D S
  have hScard : S.card = Fintype.card V * (Fintype.card V - 1) := by
    have hcompl : S = Finset.univ \ Finset.univ.image (fun i : V ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp [S]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ,
      Nat.mul_sub_left_distrib, mul_one]
  have hScard_real : (S.card : ℝ) = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [hScard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum1 : ∑ p ∈ S, D p.1 p.2 = 2 * (k : ℝ) * (Fintype.card V : ℝ) := by
    dsimp only [S]
    rw [Finset.sum_filter]
    have hdiag0 : ∑ p : V × V, (if p.1 ≠ p.2 then D p.1 p.2 else 0) =
        ∑ p : V × V, D p.1 p.2 := by
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [D, distMatrix_apply]
      · simp [hij]
    refine hdiag0.trans ?_
    rw [Fintype.sum_prod_type]
    exact sum_distMatrix_completeNeg_eq hcard k hk
  have hsum2 : ∑ p ∈ S, D p.1 p.2 ^ 2 = ∑ i : V, ∑ j : V, D i j ^ 2 := by
    dsimp only [S]
    rw [Finset.sum_filter]
    have hdiag0 : ∑ p : V × V, (if p.1 ≠ p.2 then D p.1 p.2 ^ 2 else 0) =
        ∑ p : V × V, D p.1 p.2 ^ 2 := by
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [D, distMatrix_apply]
      · simp [hij]
    refine hdiag0.trans ?_
    rw [Fintype.sum_prod_type]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun p ↦ D p.1 p.2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum1, hsum2, hScard_real] at hcs
  exact ⟨hScard_real, hsum1, hsum2, hcs⟩

/-- For the `n`-complete negative signed graph (`n ≥ 2`) and any dimension `1 ≤ k ≤ n - 1`,
the generalized Hamiltonian satisfies `H̃(D(k)) ≥ -√(n(n - 1))` and
`H̃_norm(D(k)) ≥ -(1 / 2) √(n(n - 1))` (Section V.B, Eq. 21). -/
theorem generalizedHamiltonian_completeNeg_ge
    (hcard : 2 ≤ Fintype.card V) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card V - 1) :
    -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
        generalizedHamiltonian (completeNegSignedGraph V)
          (distMatrix (completeNegSignedGraph V) k (by omega)) ∧
      -(1 / 2 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
        normGeneralizedHamiltonian (completeNegSignedGraph V)
          (distMatrix (completeNegSignedGraph V) k (by omega)) := by
  set G_neg := completeNegSignedGraph V
  set D := distMatrix G_neg k (by omega)
  set S2 := ∑ i : V, ∑ j : V, D i j ^ 2
  have ⟨_, _, _, hcs⟩ := offDiag_cs_completeNeg hcard k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hS2_pos : 0 < S2 := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0 : S2 = 0 := le_antisymm hle hnonneg
    dsimp only [S2] at h0
    rw [h0, mul_zero] at hcs
    nlinarith [mul_pos hk_pos hn_pos]
  have hsqrt_pos : 0 < Real.sqrt S2 := Real.sqrt_pos.mpr hS2_pos
  have hbound : 2 * (k : ℝ) * (Fintype.card V : ℝ) ≤
      Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * Real.sqrt S2 := by
    have hsq : (2 * (k : ℝ) * (Fintype.card V : ℝ)) ^ 2 ≤
        (Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * Real.sqrt S2) ^ 2 := by
      calc (2 * (k : ℝ) * (Fintype.card V : ℝ)) ^ 2
          ≤ ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * S2 := hcs
        _ = (Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * Real.sqrt S2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hn1_pos.le), Real.sq_sqrt hS2_pos.le]
    have hrhs_nn :
        0 ≤ Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * Real.sqrt S2 :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hgen : generalizedHamiltonian G_neg D =
      -(2 * (k : ℝ) * (Fintype.card V : ℝ)) / Real.sqrt S2 := by
    rw [generalizedHamiltonian_def, distHamiltonian_completeNeg_eq hcard k hk]
    ring
  have hnorm : normGeneralizedHamiltonian G_neg D =
      (1 / 2 : ℝ) * generalizedHamiltonian G_neg D := by
    rw [normGeneralizedHamiltonian_def, normDistHamiltonian_def, generalizedHamiltonian_def]
    ring
  have h1 : -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
      generalizedHamiltonian G_neg D := by
    rw [hgen, le_div_iff₀ hsqrt_pos]
    linarith
  exact ⟨h1, by rw [hnorm]; linarith⟩

/-- At `k = n - 1`, the `n`-complete negative signed graph (`n ≥ 2`) attains the global minimum
`H̃(D(n - 1)) = -√(n(n - 1))` and `H̃_norm(D(n - 1)) = -(1 / 2) √(n(n - 1))`
(Section V.B, Eq. 24). -/
theorem generalizedHamiltonian_completeNeg_eq_at_pred
    (hcard : 2 ≤ Fintype.card V) :
    let G_neg := completeNegSignedGraph V
    let k := Fintype.card V - 1
    generalizedHamiltonian G_neg (distMatrix G_neg k (Nat.sub_le (Fintype.card V) 1)) =
        -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ∧
      normGeneralizedHamiltonian G_neg (distMatrix G_neg k (Nat.sub_le (Fintype.card V) 1)) =
        -(1 / 2 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  intro G_neg k
  set D := distMatrix G_neg k (Nat.sub_le (Fintype.card V) 1)
  have ⟨hScard, _, hsum2, _⟩ := offDiag_cs_completeNeg hcard k (le_refl k)
  set S := (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 ≠ p.2
  have hS2 : ∑ i : V, ∑ j : V, D i j ^ 2 =
      4 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    rw [← hsum2]
    have hval : ∀ p ∈ S, D p.1 p.2 ^ 2 = 4 := by
      intro p hp
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hd2 : D p.1 p.2 = 2 := norm_sq_sub_sheepEmbedding_completeNeg hcard _ hpne
      rw [hd2]
      norm_num
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hScard]
    ring
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hsqrt : Real.sqrt (∑ i : V, ∑ j : V, D i j ^ 2) =
      2 * Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    rw [hS2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq (by norm_num)]
  have hk_cast : (k : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hgen : generalizedHamiltonian G_neg D =
      -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    rw [generalizedHamiltonian_def, distHamiltonian_completeNeg_eq hcard k (le_refl k), hsqrt,
      hk_cast]
    have hsq_pos : 0 < Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
      Real.sqrt_pos.mpr (mul_pos hn_pos hn1_pos)
    have hsq_sq : Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ^ 2 =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
      Real.sq_sqrt (mul_nonneg hn_pos.le hn1_pos.le)
    rw [div_eq_iff (mul_ne_zero two_ne_zero hsq_pos.ne')]
    calc -2 * ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ)
        = -2 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by ring
      _ = -2 * (Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ^ 2) := by
        rw [hsq_sq]
      _ = -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
            (2 * Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) := by ring
  have hnorm : normGeneralizedHamiltonian G_neg D =
      -(1 / 2 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    rw [normGeneralizedHamiltonian_def, normDistHamiltonian_def, mul_div_assoc,
      ← generalizedHamiltonian_def, hgen]
    ring
  exact ⟨hgen, hnorm⟩

/-- For every lower dimension `1 ≤ k < n - 1`, the generalized Hamiltonian on the `n`-complete
negative signed graph is strictly greater than its minimum at `k = n - 1` (Section V.B, Eq. 24). -/
theorem generalizedHamiltonian_completeNeg_gt_of_lt
    (hcard : 2 ≤ Fintype.card V) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card V - 1) :
    -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) <
        generalizedHamiltonian (completeNegSignedGraph V)
          (distMatrix (completeNegSignedGraph V) k (by omega)) ∧
      -(1 / 2 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) <
        normGeneralizedHamiltonian (completeNegSignedGraph V)
          (distMatrix (completeNegSignedGraph V) k (by omega)) := by
  set G_neg := completeNegSignedGraph V
  set D := distMatrix G_neg k (by omega)
  obtain ⟨hge1, hge2⟩ := generalizedHamiltonian_completeNeg_ge hcard hk1 (by omega)
  suffices hne : generalizedHamiltonian G_neg D ≠
      -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) by
    have hlt1 : -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) <
        generalizedHamiltonian G_neg D := lt_of_le_of_ne hge1 hne.symm
    have hnorm : normGeneralizedHamiltonian G_neg D =
        (1 / 2 : ℝ) * generalizedHamiltonian G_neg D := by
      rw [normGeneralizedHamiltonian_def, normDistHamiltonian_def, generalizedHamiltonian_def]
      ring
    exact ⟨hlt1, by rw [hnorm]; linarith⟩
  intro heq
  set S := (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 ≠ p.2
  have ⟨hScard, hsum1, hsum2, _⟩ := offDiag_cs_completeNeg hcard k (by omega)
  set S2 := ∑ i : V, ∑ j : V, D i j ^ 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hS2_pos : 0 < S2 := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0 : S2 = 0 := le_antisymm hle hnonneg
    change distHamiltonian G_neg D / Real.sqrt S2 = _ at heq
    rw [h0, Real.sqrt_zero, div_zero] at heq
    have hsq_pos : 0 < Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
      Real.sqrt_pos.mpr (mul_pos hn_pos hn1_pos)
    linarith
  have hsqrt_pos : 0 < Real.sqrt S2 := Real.sqrt_pos.mpr hS2_pos
  change distHamiltonian G_neg D / Real.sqrt S2 = _ at heq
  rw [distHamiltonian_completeNeg_eq hcard k (by omega)] at heq
  have hmul : -2 * (k : ℝ) * (Fintype.card V : ℝ) =
      -Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * Real.sqrt S2 :=
    (div_eq_iff hsqrt_pos.ne').mp heq
  have hcs_eq : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * S2 =
      (2 * (k : ℝ) * (Fintype.card V : ℝ)) ^ 2 := by
    have hsq : (-2 * (k : ℝ) * (Fintype.card V : ℝ)) ^ 2 =
        (-Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * Real.sqrt S2) ^ 2 :=
      congrArg (· ^ 2) hmul
    have hlhs : (-2 * (k : ℝ) * (Fintype.card V : ℝ)) ^ 2 =
        (2 * (k : ℝ) * (Fintype.card V : ℝ)) ^ 2 := by ring
    have hrhs :
        (-Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * Real.sqrt S2) ^ 2 =
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * S2 := by
      rw [mul_pow, neg_sq, Real.sq_sqrt (mul_nonneg hn_pos.le hn1_pos.le),
        Real.sq_sqrt hS2_pos.le]
    linarith
  -- Equality in Cauchy-Schwarz forces every off-diagonal squared distance to equal `2k / (n - 1)`.
  have hvar : ∑ p ∈ S, ((S.card : ℝ) * D p.1 p.2 - ∑ q ∈ S, D q.1 q.2) ^ 2 = 0 := by
    have hexp : ∀ p ∈ S, ((S.card : ℝ) * D p.1 p.2 - ∑ q ∈ S, D q.1 q.2) ^ 2 =
        (S.card : ℝ) ^ 2 * D p.1 p.2 ^ 2 -
          2 * (S.card : ℝ) * (∑ q ∈ S, D q.1 q.2) * D p.1 p.2 + (∑ q ∈ S, D q.1 q.2) ^ 2 :=
      fun p _ ↦ by ring
    have hexp_sum :
        ∑ p ∈ S, ((S.card : ℝ) * D p.1 p.2 - ∑ q ∈ S, D q.1 q.2) ^ 2 =
          ∑ p ∈ S, ((S.card : ℝ) ^ 2 * D p.1 p.2 ^ 2 -
            2 * (S.card : ℝ) * (∑ q ∈ S, D q.1 q.2) * D p.1 p.2 + (∑ q ∈ S, D q.1 q.2) ^ 2) :=
      Finset.sum_congr rfl hexp
    rw [hexp_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    rw [show ∑ q ∈ S, D q.1 q.2 = 2 * (k : ℝ) * (Fintype.card V : ℝ) from hsum1,
      show ∑ q ∈ S, D q.1 q.2 ^ 2 = S2 from hsum2, hScard]
    nlinarith [mul_pos hn_pos hn1_pos]
  set c : ℝ := (2 * (k : ℝ)) / ((Fintype.card V : ℝ) - 1)
  have hD_const : ∀ i j : V, i ≠ j → D i j = c := by
    intro i j hij
    have hp : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).mp hvar (i, j) hp
    have hlin0 : (S.card : ℝ) * D i j - ∑ q ∈ S, D q.1 q.2 = 0 := sq_eq_zero_iff.mp hterm0
    rw [hScard, hsum1] at hlin0
    have hden : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≠ 0 :=
      (mul_pos hn_pos hn1_pos).ne'
    have hd_eq : D i j = (2 * (k : ℝ) * (Fintype.card V : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
      eq_div_of_mul_eq hden (by linarith)
    rw [hd_eq]
    dsimp only [c]
    field_simp
  -- Construct the `k`-dimensional Gram matrix `Gk` and show `1 = ((n - 1) / k) • Gk + (1 / n) • J`.
  let x : V → EuclideanSpace ℝ (Fin k) := sheepEmbedding G_neg k (by omega)
  let Gk : Matrix V V ℝ := Matrix.of fun i j ↦ inner ℝ (x i) (x j)
  have hGk_row : ∀ i : V, ∑ j : V, Gk i j = 0 := by
    intro i
    simp only [Gk, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← Finset.sum_mul]
    dsimp only [x, sheepEmbedding_ofLp_apply]
    have hr_lt : r.1 < Fintype.card V - 1 := by have := r.2; omega
    rw [sum_ascEigenbasis_completeNeg_of_lt hcard _ hr_lt, zero_mul]
  have hGk_diff : ∀ i j : V, i ≠ j → Gk i i + Gk j j - 2 * Gk i j = c := by
    intro i j hij
    have hd : ‖x i - x j‖ ^ 2 = c := hD_const i j hij
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hd
    simp only [Gk, Matrix.of_apply]
    linarith
  have hGk_diag_sum : ∑ j : V, Gk j j = (k : ℝ) := by
    simp only [Gk, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    have hr1 : ∀ r : Fin k, ∑ j : V, (x j).ofLp r * (x j).ofLp r = 1 := by
      intro r
      dsimp only [x, sheepEmbedding_ofLp_apply]
      have hn := (ascEigenbasis G_neg).orthonormal.1 ⟨r.1, Nat.lt_of_lt_of_le r.2 (by omega)⟩
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : Real.sqrt (∑ j : V,
          ‖(ascEigenbasis G_neg ⟨r.1, Nat.lt_of_lt_of_le r.2 (by omega)⟩).ofLp j‖ ^ 2) ^ 2 =
          1 ^ 2 := by
        rw [hn]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
    simp_rw [hr1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hGk_diag : ∀ i : V, Gk i i = (k : ℝ) / (Fintype.card V : ℝ) := by
    intro i
    have hsum_j : ∑ j : V, (if i = j then (0 : ℝ) else Gk i i + Gk j j - 2 * Gk i j) =
        ((Fintype.card V : ℝ) - 1) * c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true, zero_add]
      have her : ∀ j ∈ Finset.univ.erase i,
          (if i = j then (0 : ℝ) else Gk i i + Gk j j - 2 * Gk i j) = c := by
        intro j hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [ite_eq_right hne, hGk_diff i j hne]
      rw [Finset.sum_congr rfl her, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hsum_j' : ∑ j : V, (if i = j then (0 : ℝ) else Gk i i + Gk j j - 2 * Gk i j) =
        (Fintype.card V : ℝ) * Gk i i + (k : ℝ) := by
      calc ∑ j : V, (if i = j then (0 : ℝ) else Gk i i + Gk j j - 2 * Gk i j)
          = ∑ j : V, (Gk i i + Gk j j - 2 * Gk i j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : i = j
            · subst hij; simp only [ite_true]; ring
            · rw [ite_eq_right hij]
        _ = (Fintype.card V : ℝ) * Gk i i + (k : ℝ) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hGk_row i, hGk_diag_sum]
          ring
    have hprod : ((Fintype.card V : ℝ) - 1) * c = 2 * (k : ℝ) := by
      dsimp only [c]; field_simp
    have hnn : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
    linarith
  have hGk_off : ∀ i j : V, i ≠ j →
      Gk i j = -(k : ℝ) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    intro i j hij
    have hd := hGk_diff i j hij
    rw [hGk_diag i, hGk_diag j] at hd
    dsimp only [c] at hd
    have hden : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≠ 0 :=
      (mul_pos hn_pos hn1_pos).ne'
    field_simp at hd ⊢
    linarith
  -- Identity matrix decomposes as `((n - 1) / k) • Gk + (1 / n) • vecMulVec 1 1`.
  have hone_eq : (1 : Matrix V V ℝ) =
      (((Fintype.card V : ℝ) - 1) / (k : ℝ)) • Gk +
        ((1 : ℝ) / (Fintype.card V : ℝ)) • Matrix.vecMulVec 1 1 := by
    ext i j
    simp only [Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, hGk_diag i]
      have hden : (k : ℝ) * (Fintype.card V : ℝ) ≠ 0 := (mul_pos hk_pos hn_pos).ne'
      field_simp
      ring
    · simp only [hij, ite_false, hGk_off i j hij]
      have hden : (k : ℝ) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≠ 0 :=
        (mul_pos hk_pos (mul_pos hn_pos hn1_pos)).ne'
      field_simp
      ring
  -- Rank bound: `n = rank 1 ≤ rank Gk + 1 ≤ k + 1`, contradicting `k < n - 1`.
  let X : Matrix V (Fin k) ℝ := Matrix.of fun i r ↦ (x i).ofLp r
  have hGk_factor : Gk = X * Xᵀ := by
    ext i j
    simp only [Gk, X, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hGk_rank : Gk.rank ≤ k := by
    rw [hGk_factor]
    exact (Matrix.rank_mul_le_left X Xᵀ).trans
      ((Matrix.rank_le_card_width X).trans (Fintype.card_fin k).le)
  have hadd_rank : ∀ A B : Matrix V V ℝ, (A + B).rank ≤ A.rank + B.rank := by
    intro A B
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h1_rank : @Matrix.rank V V ℝ _ _ (1 : Matrix V V ℝ) ≤
      @Matrix.rank V V ℝ _ _ ((((Fintype.card V : ℝ) - 1) / (k : ℝ)) • Gk) +
        @Matrix.rank V V ℝ _ _
          (((1 : ℝ) / (Fintype.card V : ℝ)) • Matrix.vecMulVec (1 : V → ℝ) 1) := by
    conv_lhs => rw [hone_eq]
    exact hadd_rank _ _
  have hsmul1 :
      @Matrix.rank V V ℝ _ _ ((((Fintype.card V : ℝ) - 1) / (k : ℝ)) • Gk) ≤
        @Matrix.rank V V ℝ _ _ Gk := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (div_pos hn1_pos hk_pos).ne')]
  have hsmul2 :
      @Matrix.rank V V ℝ _ _
        (((1 : ℝ) / (Fintype.card V : ℝ)) • Matrix.vecMulVec (1 : V → ℝ) 1) ≤ 1 := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (one_div_pos.mpr hn_pos).ne')]
    exact Matrix.rank_vecMulVec_le _ _
  have hcard_le : Fintype.card V ≤ k + 1 := by
    have hone_rank : @Matrix.rank V V ℝ _ _ (1 : Matrix V V ℝ) = Fintype.card V := by simp
    linarith [h1_rank, hsmul1, hsmul2, hGk_rank, hone_rank]
  omega

end HigherDimHamiltonian

end Papers.arxiv_2302_07129
