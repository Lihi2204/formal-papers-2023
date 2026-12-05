module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzad Maghsoudi, Babak Miraftab, Sho Suda,
   "On Matrix Product Factorization of graphs", arXiv:2312.08615,
   https://arxiv.org/abs/2312.08615, DOI: https://doi.org/10.1007/s10801-024-01377-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2312_08615.Preliminaries

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Friendship Graphs and Hypercubes under Matrix Product Factorization

This module formalizes Subsection 3.3 (lines 1185–1235) of Farzad Maghsoudi, Babak Miraftab,
and Sho Suda, *On Matrix Product Factorization of graphs* (`arXiv:2312.08615`,
`Matrix_multiplication.tex`). All declarations live in
`Papers.arxiv_2312_08615` and all theorems are proved unconditionally under standard Lean
axioms:

1. **Matrix row lemma**: if `A = A₁ * A₂` and the `j`-th row of `A₁` is the
   standard basis row vector `eᵢᵀ`, then the `i`-th row of `A₂` coincides with the `j`-th row
   of `A` (`row_eq_of_mul_of_row_eq_single`, together with the symmetric `(0, 1)`-matrix corollary
   `row_eq_of_mul_isSymm_isZeroOneMatrix`).
2. **Non-MPF of all nontrivial friendship graphs**: for every `1 ≤ n`
   (including powers of `2`), `SimpleGraph.friendshipGraph n` is not matrix product factorizable
   (`not_isMPF_friendshipGraph`), yielding the complete characterization
   `isMPF_friendshipGraph_iff` (with `friendshipGraph 0` handled in `Obstructions.lean` and by
   `isMPF_of_subsingleton`).
3. **Binary Hamming association scheme $H(d, 2)$ and hypercube factorization**:
   the Hamming-distance relations `hammingRel d i` and adjacency matrices `hammingAdjMatrix d i`
   form a symmetric association scheme on `Fin d → Bool`
   (`isSymmRelAssociationScheme_hammingRel`, `isSymmAssociationScheme_hammingAdjMatrix`). For
   `2 ≤ d`, the intersection numbers satisfy `p_{d-1, d}^k = δ_{k, 1}`, yielding
   `A_{d-1} * A_d = A₁` and hence `isMPF_hypercubeGraph`, together with the degenerate boundary
   cases `isMPF_hypercubeGraph_zero` ($Q_0$) and `not_isMPF_hypercubeGraph_one` ($Q_1$).

## Main declarations

- `row_eq_of_mul_of_row_eq_single`, `row_eq_of_mul_isSymm_isZeroOneMatrix`
- `not_isMPF_friendshipGraph`, `isMPF_friendshipGraph_iff`
- `hammingRel`, `hammingAdjMatrix`, `isSymmRelAssociationScheme_hammingRel`,
  `isSymmAssociationScheme_hammingAdjMatrix`
- `hammingDistGraph`, `hammingDistGraph_one_eq_hypercubeGraph`,
  `intersectionNumber_hammingAdjMatrix_pred_top`, `hammingAdjMatrix_pred_mul_top`,
  `classicalAdjMatrix_hammingDistGraph_pred_mul_top`, `isMPF_hypercubeGraph`,
  `isMPF_hypercubeGraph_zero`, `not_isMPF_hypercubeGraph_one`, `isMPF_hypercubeGraph_iff`

## Source correspondence

- `Matrix_multiplication.tex`, Subsection 3.3 (lines 1185–1235):
  - Lemma (`\label{lem:ei}`, lines 1185–1197): `row_eq_of_mul_of_row_eq_single`,
    `row_eq_of_mul_isSymm_isZeroOneMatrix`.
  - Proposition (`\label{frined}`, lines 1201–1215): `not_isMPF_friendshipGraph`,
    `isMPF_friendshipGraph_iff`.
  - Definition & Theorem (`\label{thm:cube}`, lines 1216–1235): `hammingRel`, `hammingAdjMatrix`,
    `isSymmRelAssociationScheme_hammingRel`, `isSymmAssociationScheme_hammingAdjMatrix`,
    `hammingDistGraph`, `hammingDistGraph_one_eq_hypercubeGraph`,
    `intersectionNumber_hammingAdjMatrix_pred_top`, `hammingAdjMatrix_pred_mul_top`,
    `classicalAdjMatrix_hammingDistGraph_pred_mul_top`, `isMPF_hypercubeGraph`,
    `isMPF_hypercubeGraph_zero`, `not_isMPF_hypercubeGraph_one`, `isMPF_hypercubeGraph_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08615

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Matrix Row Lemma -/

section MatrixRowLemma

/-- If `A = A₁ * A₂` and the `j`-th row of `A₁` is the standard basis vector `eᵢᵀ`, then the
`i`-th row of `A₂` coincides with the `j`-th row of `A`. -/
theorem row_eq_of_mul_of_row_eq_single {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] {A A₁ A₂ : Matrix V V R} (hA : A = A₁ * A₂) {j i : V}
    (hrow : ∀ k : V, A₁ j k = if k = i then 1 else 0) :
    ∀ k : V, A₂ i k = A j k := by
  intro k
  rw [hA, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hrow i]
  · intro b _ hbi
    simp [hrow b, hbi]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Symmetric `(0, 1)`-matrix corollary of `row_eq_of_mul_of_row_eq_single` matching Lemma
`\label{lem:ei}`: for symmetric matrices `A = A₁ * A₂` over a commutative semiring with `A₁` a
`(0, 1)`-matrix whose `j`-th row has `1` solely at column `i`, the `i`-th row and column of
`A₂` agree with the `j`-th row and column of `A`, and `A₂ * A₁ = A`. -/
theorem row_eq_of_mul_isSymm_isZeroOneMatrix {V R : Type*} [Fintype V]
    [CommSemiring R] {A A₁ A₂ : Matrix V V R}
    (hSymA : A.IsSymm) (hSymA₁ : A₁.IsSymm) (hSymA₂ : A₂.IsSymm)
    (hzoA₁ : AssociationScheme.IsZeroOneMatrix A₁)
    (hA : A = A₁ * A₂) {j i : V}
    (hrow : ∀ k : V, A₁ j k = 1 ↔ k = i) :
    (∀ k : V, A₂ i k = A j k) ∧ (∀ k : V, A₂ k i = A k j) ∧ A₂ * A₁ = A := by
  classical
  have hrow_ite : ∀ k : V, A₁ j k = if k = i then 1 else 0 := fun k ↦ by
    by_cases hk : k = i
    · simp only [hk, ↓reduceIte]
      exact (hrow i).mpr rfl
    · have hne : A₁ j k ≠ 1 := fun h1 ↦ hk ((hrow k).mp h1)
      simp only [hk, ↓reduceIte]
      exact (hzoA₁ j k).resolve_right hne
  have hres := row_eq_of_mul_of_row_eq_single hA hrow_ite
  have hcomm : A₂ * A₁ = A := by
    calc A₂ * A₁ = A₂ᵀ * A₁ᵀ := by rw [hSymA₂.eq, hSymA₁.eq]
      _ = (A₁ * A₂)ᵀ := (Matrix.transpose_mul A₁ A₂).symm
      _ = Aᵀ := by rw [← hA]
      _ = A := hSymA.eq
  refine ⟨hres, fun k ↦ ?_, hcomm⟩
  have h₂ : A₂ k i = A₂ i k := hSymA₂.apply i k
  have hA' : A k j = A j k := hSymA.apply j k
  exact h₂.trans ((hres k).trans hA'.symm)

end MatrixRowLemma

/-! ### 2. Non-MPF of All Nontrivial Friendship Graphs -/

section FriendshipGraphs

/-- Characterization of neighbors of the first petal vertex `.inr ⟨⟨0, hn⟩, 0⟩` in
`friendshipGraph n`. -/
private lemma friendshipGraph_adj_petal_zero {n : ℕ} (hn : 1 ≤ n)
    (w : Fin 1 ⊕ Σ _ : Fin n, Fin 2) :
    (friendshipGraph n).Adj (.inr ⟨⟨0, hn⟩, 0⟩) w ↔
      w = .inl 0 ∨ w = .inr ⟨⟨0, hn⟩, 1⟩ := by
  rcases w with u | ⟨k, b⟩
  · simp [Subsingleton.elim u 0]
  · rw [friendshipGraph_adj_inr]
    constructor
    · rintro ⟨hne, hk⟩
      right
      have hk0 : k = ⟨0, hn⟩ := hk.symm
      subst hk0
      fin_cases b
      · exact (hne rfl).elim
      · rfl
    · rintro (h | h)
      · cases h
      · rcases Sum.inr.inj h with h'
        rcases Sigma.mk.inj_iff.mp h' with ⟨hk, hb⟩
        have hk0 : k = ⟨0, hn⟩ := hk
        subst hk0
        obtain rfl : b = 1 := eq_of_heq hb
        exact ⟨by simp, rfl⟩

/-- Characterization of neighbors of the second petal vertex `.inr ⟨⟨0, hn⟩, 1⟩` in
`friendshipGraph n`. -/
private lemma friendshipGraph_adj_petal_one {n : ℕ} (hn : 1 ≤ n)
    (w : Fin 1 ⊕ Σ _ : Fin n, Fin 2) :
    (friendshipGraph n).Adj (.inr ⟨⟨0, hn⟩, 1⟩) w ↔
      w = .inl 0 ∨ w = .inr ⟨⟨0, hn⟩, 0⟩ := by
  rcases w with u | ⟨k, b⟩
  · simp [Subsingleton.elim u 0]
  · rw [friendshipGraph_adj_inr]
    constructor
    · rintro ⟨hne, hk⟩
      right
      have hk0 : k = ⟨0, hn⟩ := hk.symm
      subst hk0
      fin_cases b
      · rfl
      · exact (hne rfl).elim
    · rintro (h | h)
      · cases h
      · rcases Sum.inr.inj h with h'
        rcases Sigma.mk.inj_iff.mp h' with ⟨hk, hb⟩
        have hk0 : k = ⟨0, hn⟩ := hk
        subst hk0
        obtain rfl : b = 0 := eq_of_heq hb
        exact ⟨by simp, rfl⟩

/-- Every vertex distinct from the hub `.inl 0` is adjacent to `.inl 0` in `friendshipGraph n`. -/
private lemma friendshipGraph_adj_hub_of_ne (n : ℕ) {x : Fin 1 ⊕ Σ _ : Fin n, Fin 2}
    (hx : x ≠ .inl 0) : (friendshipGraph n).Adj x (.inl 0) := by
  rcases x with u | p
  · exact (hx (congrArg Sum.inl (Subsingleton.elim u 0))).elim
  · exact friendshipGraph_adj_inr_inl p 0

/-- Core contradiction for Proposition `\label{frined}`: if `G` and `H` commute-factor
`friendshipGraph n` (`1 ≤ n`) and the first petal `v₀` has degree `1` in `G`, then `G` must have
a loop at `v₀`. -/
private lemma not_factor_friendshipGraph_of_deg_one {n : ℕ} (hn : 1 ≤ n)
    {G H : SimpleGraph (Fin 1 ⊕ Σ _ : Fin n, Fin 2)} [DecidableRel G.Adj]
    (hmul₁ : classicalAdjMatrix ℕ G * classicalAdjMatrix ℕ H =
      classicalAdjMatrix ℕ (friendshipGraph n))
    (hmul₂ : classicalAdjMatrix ℕ H * classicalAdjMatrix ℕ G =
      classicalAdjMatrix ℕ (friendshipGraph n))
    (hGdeg : G.degree (.inr ⟨⟨0, hn⟩, 0⟩) = 1) :
    False := by
  classical
  let hub : Fin 1 ⊕ Σ _ : Fin n, Fin 2 := .inl 0
  let v₀ : Fin 1 ⊕ Σ _ : Fin n, Fin 2 := .inr ⟨⟨0, hn⟩, 0⟩
  let v₁ : Fin 1 ⊕ Σ _ : Fin n, Fin 2 := .inr ⟨⟨0, hn⟩, 1⟩
  have hcard1 : (G.neighborFinset v₀).card = 1 := by
    rw [card_neighborFinset_eq_degree]
    exact hGdeg
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard1
  have hGi : G.Adj v₀ i := by
    rw [← mem_neighborFinset, hi_eq]
    exact Finset.mem_singleton_self i
  have hG_row : ∀ k, classicalAdjMatrix ℕ G v₀ k = 1 ↔ k = i := fun k ↦ by
    constructor
    · intro hk1
      by_contra hki
      have hnot : ¬ G.Adj v₀ k := by
        rw [← mem_neighborFinset, hi_eq, Finset.mem_singleton]
        exact hki
      rw [classicalAdjMatrix_apply_of_not_adj ℕ hnot] at hk1
      omega
    · rintro rfl
      exact classicalAdjMatrix_apply_of_adj ℕ hGi
  have hH_row := (row_eq_of_mul_isSymm_isZeroOneMatrix
    (isSymm_classicalAdjMatrix ℕ (friendshipGraph n))
    (isSymm_classicalAdjMatrix ℕ G)
    (isSymm_classicalAdjMatrix ℕ H)
    (isZeroOneMatrix_classicalAdjMatrix ℕ G)
    hmul₁.symm hG_row).1
  have hH_val : ∀ k, classicalAdjMatrix ℕ H i k = if k = hub ∨ k = v₁ then 1 else 0 := fun k ↦ by
    rw [hH_row k]
    by_cases hk : k = hub ∨ k = v₁
    · have hadj : (friendshipGraph n).Adj v₀ k := (friendshipGraph_adj_petal_zero hn k).mpr hk
      simp [hk, classicalAdjMatrix_apply_of_adj ℕ hadj]
    · have hnot : ¬ (friendshipGraph n).Adj v₀ k :=
        mt (friendshipGraph_adj_petal_zero hn k).mp hk
      simp [hk, classicalAdjMatrix_apply_of_not_adj ℕ hnot]
  have hH_hub : H.Adj i hub := by
    have h1 := hH_val hub
    simp only [true_or, ↓reduceIte] at h1
    by_contra hnot
    rw [classicalAdjMatrix_apply_of_not_adj ℕ hnot] at h1
    omega
  have hi_ne_hub : i ≠ hub := H.ne_of_adj hH_hub
  have hA_ihub : classicalAdjMatrix ℕ (friendshipGraph n) i hub = 1 :=
    classicalAdjMatrix_apply_of_adj ℕ (friendshipGraph_adj_hub_of_ne n hi_ne_hub)
  have hmul_ihub := congrFun (congrFun hmul₂ i) hub
  rw [Matrix.mul_apply, hA_ihub] at hmul_ihub
  have hsum_ihub :
      (∑ k, classicalAdjMatrix ℕ H i k * classicalAdjMatrix ℕ G k hub) =
        classicalAdjMatrix ℕ G v₁ hub := by
    rw [Finset.sum_eq_single v₁]
    · have hHv₁ := hH_val v₁
      simp [hHv₁]
    · intro k _ hkv₁
      by_cases hkhub : k = hub
      · subst hkhub
        simp
      · have hHk := hH_val k
        simp [hkhub, hkv₁] at hHk
        simp [hHk]
    · intro hv₁
      exact (hv₁ (Finset.mem_univ v₁)).elim
  rw [hsum_ihub] at hmul_ihub
  have hG_v₁hub : G.Adj v₁ hub := by
    by_contra hnot
    rw [classicalAdjMatrix_apply_of_not_adj ℕ hnot] at hmul_ihub
    omega
  have hG_hubv₁_mat : classicalAdjMatrix ℕ G hub v₁ = 1 :=
    classicalAdjMatrix_apply_of_adj ℕ hG_v₁hub.symm
  have hmul_iv₁ := congrFun (congrFun hmul₂ i) v₁
  rw [Matrix.mul_apply] at hmul_iv₁
  have hsum_iv₁ :
      (∑ k, classicalAdjMatrix ℕ H i k * classicalAdjMatrix ℕ G k v₁) = 1 := by
    rw [Finset.sum_eq_single hub]
    · have hHhub := hH_val hub
      simp [hHhub, hG_hubv₁_mat]
    · intro k _ hkhub
      by_cases hkv₁ : k = v₁
      · subst hkv₁
        simp
      · have hHk := hH_val k
        simp [hkhub, hkv₁] at hHk
        simp [hHk]
    · intro hhub
      exact (hhub (Finset.mem_univ hub)).elim
  rw [hsum_iv₁] at hmul_iv₁
  have hF_iv₁ : (friendshipGraph n).Adj v₁ i := by
    by_contra hnot
    have hnot' : ¬ (friendshipGraph n).Adj i v₁ := fun h ↦ hnot h.symm
    rw [classicalAdjMatrix_apply_of_not_adj ℕ hnot'] at hmul_iv₁
    omega
  have hi_eq_v₀ : i = v₀ :=
    ((friendshipGraph_adj_petal_one hn i).mp hF_iv₁).resolve_left hi_ne_hub
  rw [hi_eq_v₀] at hGi
  exact G.loopless.irrefl v₀ hGi

/-- **Non-MPF of all nontrivial friendship graphs** (Proposition `\label{frined}`): for every
`1 ≤ n` (including powers of `2`), `friendshipGraph n` is not matrix product factorizable. -/
theorem not_isMPF_friendshipGraph {n : ℕ} (hn : 1 ≤ n) : ¬ IsMPF (friendshipGraph n) := by
  classical
  intro hX
  obtain ⟨G, H, g, h, hpair, hloop, hgraph, hmat⟩ :=
    hX.exists_graphicalPair_of_labeling (Equiv.refl _)
  rw [relabel_refl] at hgraph hmat
  let v₀ : Fin 1 ⊕ Σ _ : Fin n, Fin 2 := .inr ⟨⟨0, hn⟩, 0⟩
  have hdeg_mul := hpair.degree_graphicalMatrixProduct hloop v₀
  have hdeg_prod : (graphicalMatrixProduct G g H h).degree v₀ =
      (friendshipGraph n).degree v₀ := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [mem_neighborFinset, mem_neighborFinset, hgraph]
  have hdeg_eq : (friendshipGraph n).degree v₀ = 2 :=
    degree_friendshipGraph_inr n ⟨⟨0, hn⟩, 0⟩
  have hdeg_two : (relabel G g).degree v₀ * (relabel H h).degree v₀ = 2 := by
    rw [← hdeg_mul, hdeg_prod, hdeg_eq]
  have hmul₁ : classicalAdjMatrix ℕ (relabel G g) * classicalAdjMatrix ℕ (relabel H h) =
      classicalAdjMatrix ℕ (friendshipGraph n) := by
    simpa [matrixProductAdj_def] using hmat
  have hmul₂ : classicalAdjMatrix ℕ (relabel H h) * classicalAdjMatrix ℕ (relabel G g) =
      classicalAdjMatrix ℕ (friendshipGraph n) := by
    have hcomm := matrixProductAdj_comm_of_isGraphicalPair hpair
    rw [matrixProductAdj_def, matrixProductAdj_def] at hcomm
    exact hcomm.symm.trans hmul₁
  have hdeg_one_or : (relabel G g).degree v₀ = 1 ∨ (relabel H h).degree v₀ = 1 := by
    have hdvd : (relabel G g).degree v₀ ∣ 2 := ⟨_, hdeg_two.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hG1 | hG2
    · exact .inl hG1
    · right
      rw [hG2] at hdeg_two
      omega
  rcases hdeg_one_or with hG1 | hH1
  · exact not_factor_friendshipGraph_of_deg_one hn hmul₁ hmul₂ hG1
  · exact not_factor_friendshipGraph_of_deg_one hn hmul₂ hmul₁ hH1

/-- Complete characterization of MPF friendship graphs: `friendshipGraph n` is MPF if and only
if `n = 0`. -/
theorem isMPF_friendshipGraph_iff {n : ℕ} : IsMPF (friendshipGraph n) ↔ n = 0 :=
  ⟨fun h ↦ by
    by_contra hne
    exact not_isMPF_friendshipGraph (Nat.pos_of_ne_zero hne) h,
   fun hn ↦ hn ▸ isMPF_of_subsingleton (friendshipGraph 0)⟩

end FriendshipGraphs

/-! ### 3. Binary Hamming Association Scheme $H(d, 2)$ and Hypercubes -/

section HammingSchemeAndHypercubes

/-- The distance-`i` Hamming relation `{(x, y) | hammingDist x y = i}` on `Fin d → Bool`. -/
def hammingRel (d i : ℕ) : Set ((Fin d → Bool) × (Fin d → Bool)) :=
  {p | hammingDist p.1 p.2 = i}

/-- Definitional unfolding of `hammingRel`. -/
lemma hammingRel_def (d i : ℕ) :
    hammingRel d i = {p | hammingDist p.1 p.2 = i} := by rfl

/-- Membership characterization of `hammingRel`. -/
@[simp, grind =]
theorem mem_hammingRel_iff {d i : ℕ} {x y : Fin d → Bool} :
    (x, y) ∈ hammingRel d i ↔ hammingDist x y = i := .rfl

/-- Complex `{0, 1}`-valued adjacency matrix of `hammingRel d i.val` in the Hamming association
scheme $H(d, 2)$. -/
noncomputable def hammingAdjMatrix (d : ℕ) (i : Fin (d + 1)) :
    Matrix (Fin d → Bool) (Fin d → Bool) ℂ :=
  AssociationScheme.relAdjMatrix ℂ (hammingRel d i.val)

/-- Definitional unfolding of `hammingAdjMatrix`. -/
lemma hammingAdjMatrix_def (d : ℕ) (i : Fin (d + 1)) :
    hammingAdjMatrix d i = AssociationScheme.relAdjMatrix ℂ (hammingRel d i.val) := by rfl

/-- Entrywise `ite` evaluation of `hammingAdjMatrix`. -/
theorem hammingAdjMatrix_apply (d : ℕ) (i : Fin (d + 1)) (x y : Fin d → Bool) :
    hammingAdjMatrix d i x y =
      @ite ℂ (hammingDist x y = i.val) (Classical.propDecidable _) 1 0 :=
  AssociationScheme.relAdjMatrix_apply (hammingRel d i.val) x y

/-- Entries of `hammingAdjMatrix d i` at pairs `(x, y)` of Hamming distance `i.val` equal `1`. -/
@[simp]
theorem hammingAdjMatrix_apply_of_eq {d : ℕ} {i : Fin (d + 1)} {x y : Fin d → Bool}
    (h : hammingDist x y = i.val) : hammingAdjMatrix d i x y = 1 :=
  AssociationScheme.relAdjMatrix_apply_of_mem h

/-- Entries of `hammingAdjMatrix d i` at pairs `(x, y)` of Hamming distance `≠ i.val` equal `0`. -/
@[simp]
theorem hammingAdjMatrix_apply_of_ne {d : ℕ} {i : Fin (d + 1)} {x y : Fin d → Bool}
    (h : hammingDist x y ≠ i.val) : hammingAdjMatrix d i x y = 0 :=
  AssociationScheme.relAdjMatrix_apply_of_notMem h

/-- Characterization of `1`-entries of `hammingAdjMatrix d i`. -/
theorem hammingAdjMatrix_apply_eq_one_iff {d : ℕ} {i : Fin (d + 1)} {x y : Fin d → Bool} :
    hammingAdjMatrix d i x y = 1 ↔ hammingDist x y = i.val := by
  by_cases h : hammingDist x y = i.val <;> simp [h]

/-- `hammingAdjMatrix d i` is symmetric for every `i : Fin (d + 1)`. -/
@[simp]
theorem transpose_hammingAdjMatrix (d : ℕ) (i : Fin (d + 1)) :
    (hammingAdjMatrix d i)ᵀ = hammingAdjMatrix d i := by
  ext x y
  by_cases h : hammingDist y x = i.val
  · have h' : hammingDist x y = i.val := (hammingDist_comm x y).trans h
    simp [h, h']
  · have h' : hammingDist x y ≠ i.val := fun heq ↦ h ((hammingDist_comm y x).trans heq)
    simp [h, h']

/-- Cardinality of the canonical `k`-prefix `{m : Fin d | m.val < k}` when `k ≤ d`. -/
private lemma card_filter_lt_eq {d k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter fun m : Fin d ↦ m.val < k).card = k := by
  have hfilt : (Finset.univ.filter fun m : Fin d ↦ m.val < k) =
      Finset.univ.image (Fin.castLE hk) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun hm ↦ ⟨⟨m.val, hm⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
  rw [hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-- Hamming distance from the all-`false` word to the `k`-prefix indicator word equals `k`. -/
private lemma hammingDist_false_prefix {d k : ℕ} (hk : k ≤ d) :
    hammingDist (fun _ : Fin d ↦ false) (fun m : Fin d ↦ decide (m.val < k)) = k := by
  rw [hammingDist]
  have hfilt : (Finset.univ.filter fun m : Fin d ↦ (false : Bool) ≠ decide (m.val < k)) =
      Finset.univ.filter fun m : Fin d ↦ m.val < k := by
    ext m
    by_cases hm : m.val < k <;> simp [hm]
  rw [hfilt, card_filter_lt_eq hk]

/-- Any pair `(x, y)` of Hamming distance `k` can be mapped by a Hamming-distance-preserving
automorphism of `Fin d → Bool` onto the canonical pair `(false^d, prefix_k)`. -/
private lemma exists_equiv_hammingDist_eq_canonical (d k : ℕ) (hk : k ≤ d)
    (x y : Fin d → Bool) (hxy : hammingDist x y = k) :
    ∃ e : (Fin d → Bool) ≃ (Fin d → Bool),
      e x = (fun _ ↦ false) ∧
      e y = (fun m ↦ decide (m.val < k)) ∧
      ∀ a b : Fin d → Bool, hammingDist (e a) (e b) = hammingDist a b := by
  let S : Finset (Fin d) := Finset.univ.filter fun m ↦ x m ≠ y m
  let T : Finset (Fin d) := Finset.univ.filter fun m ↦ m.val < k
  have hScard : S.card = k := hxy
  have hTcard : T.card = k := card_filter_lt_eq hk
  have hcard1 : Fintype.card {m : Fin d // m ∈ S} = Fintype.card {m : Fin d // m ∈ T} := by
    simp only [Fintype.card_coe, hScard, hTcard]
  have hcard2 : Fintype.card {m : Fin d // m ∉ S} = Fintype.card {m : Fin d // m ∉ T} := by
    have hScompl : (Finset.univ.filter fun m : Fin d ↦ m ∉ S).card = d - k := by
      have := Finset.card_filter_add_card_filter_not (fun m : Fin d ↦ m ∈ S) (s := Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      have hsub : (Finset.univ.filter fun m : Fin d ↦ m ∈ S) = S := by ext m; simp
      rw [hsub, hScard] at this
      omega
    have hTcompl : (Finset.univ.filter fun m : Fin d ↦ m ∉ T).card = d - k := by
      have := Finset.card_filter_add_card_filter_not (fun m : Fin d ↦ m ∈ T) (s := Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      have hsub : (Finset.univ.filter fun m : Fin d ↦ m ∈ T) = T := by ext m; simp
      rw [hsub, hTcard] at this
      omega
    rw [Fintype.card_subtype, Fintype.card_subtype, hScompl, hTcompl]
  let e₁ := Fintype.equivOfCardEq hcard1
  let e₂ := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T)))
  have hσ_mem : ∀ m : Fin d, σ m ∈ T ↔ m ∈ S := fun m ↦ by
    by_cases hm : m ∈ S
    · have hsum : (Equiv.sumCompl (· ∈ S)).symm m = .inl ⟨m, hm⟩ := by
        apply (Equiv.sumCompl (· ∈ S)).injective
        simp
      have hval : σ m = (e₁ ⟨m, hm⟩).1 := by
        simp [σ, Equiv.trans_apply, hsum]
      simp [hm, hval]
    · have hsum : (Equiv.sumCompl (· ∈ S)).symm m = .inr ⟨m, hm⟩ := by
        apply (Equiv.sumCompl (· ∈ S)).injective
        simp
      have hval : σ m = (e₂ ⟨m, hm⟩).1 := by
        simp [σ, Equiv.trans_apply, hsum]
      rw [hval]
      simp [hm, (e₂ ⟨m, hm⟩).2]
  have hσ_symm : ∀ m : Fin d, σ.symm m ∈ S ↔ m ∈ T := fun m ↦ by
    simpa using (hσ_mem (σ.symm m)).symm
  let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun z m ↦ Bool.xor (x (σ.symm m)) (z (σ.symm m))
      invFun := fun w i ↦ Bool.xor (x i) (w (σ i))
      left_inv := fun z ↦ funext fun i ↦ by
        simp only [Equiv.symm_apply_apply]
        cases x i <;> cases z i <;> decide
      right_inv := fun w ↦ funext fun m ↦ by
        simp only [Equiv.apply_symm_apply]
        cases x (σ.symm m) <;> cases w m <;> decide }
  have hex : e x = fun _ ↦ false := funext fun m ↦ by
    simp only [e, Equiv.coe_fn_mk]
    cases x (σ.symm m) <;> decide
  have hey : e y = fun m ↦ decide (m.val < k) := funext fun m ↦ by
    have hmem : x (σ.symm m) ≠ y (σ.symm m) ↔ m.val < k := by
      simpa [S, T] using hσ_symm m
    simp only [e, Equiv.coe_fn_mk]
    by_cases hm : m.val < k
    · have hne : x (σ.symm m) ≠ y (σ.symm m) := hmem.mpr hm
      cases hx : x (σ.symm m) <;> cases hy : y (σ.symm m) <;> simp_all
    · have heq : x (σ.symm m) = y (σ.symm m) := by
        by_contra hne
        exact hm (hmem.mp hne)
      cases hx : x (σ.symm m) <;> simp_all
  have hdist : ∀ a b : Fin d → Bool, hammingDist (e a) (e b) = hammingDist a b := fun a b ↦ by
    rw [hammingDist, hammingDist]
    refine Finset.card_bij (fun m _ ↦ σ.symm m) (fun m hm ↦ ?_)
      (fun m₁ _ m₂ _ h ↦ σ.symm.injective h) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, e, Equiv.coe_fn_mk] at hm ⊢
      cases hx : x (σ.symm m) <;> cases ha : a (σ.symm m) <;> cases hb : b (σ.symm m) <;>
        simp_all
    · refine ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, e, Equiv.coe_fn_mk,
        Equiv.symm_apply_apply] at hi ⊢
      cases hx : x i <;> cases ha : a i <;> cases hb : b i <;> simp_all
  exact ⟨e, hex, hey, hdist⟩

/-- The binary Hamming relations `(hammingRel d i.val)` form a symmetric relational association
scheme $H(d, 2)$ on `Fin d → Bool`. -/
theorem isSymmRelAssociationScheme_hammingRel (d : ℕ) :
    IsSymmRelAssociationScheme (0 : Fin (d + 1)) (fun i ↦ hammingRel d i.val) := by
  classical
  have hsym : ∀ i : Fin (d + 1), Prod.swap ⁻¹' (hammingRel d i.val) = hammingRel d i.val := by
    intro i
    ext ⟨x, y⟩
    simp [mem_hammingRel_iff, hammingDist_comm]
  refine ⟨⟨fun i ↦ ?_, fun x y ↦ ?_, ?_, fun i ↦ ⟨i, hsym i⟩, fun i j k ↦ ?_⟩, hsym⟩
  · refine ⟨(fun _ ↦ false, fun m ↦ decide (m.val < i.val)), ?_⟩
    rw [mem_hammingRel_iff]
    exact hammingDist_false_prefix (Nat.lt_succ_iff.mp i.isLt)
  · have hlt : hammingDist x y < d + 1 := by
      have hle := hammingDist_le_card_fintype (x := x) (y := y)
      rw [Fintype.card_fin] at hle
      exact Nat.lt_succ_of_le hle
    refine ⟨⟨hammingDist x y, hlt⟩, rfl, fun m hm ↦ ?_⟩
    exact Fin.ext hm.symm
  · ext ⟨x, y⟩
    simp [mem_hammingRel_iff, hammingDist_eq_zero]
  · let x₀ : Fin d → Bool := fun _ ↦ false
    let y₀ : Fin d → Bool := fun m ↦ decide (m.val < k.val)
    let S₀ : Finset (Fin d → Bool) :=
      Finset.univ.filter fun z ↦ hammingDist x₀ z = i.val ∧ hammingDist z y₀ = j.val
    refine ⟨S₀.card, fun x y hxy ↦ ?_⟩
    rw [mem_hammingRel_iff] at hxy
    obtain ⟨e, hex, hey, hdist⟩ :=
      exists_equiv_hammingDist_eq_canonical d k.val (Nat.lt_succ_iff.mp k.isLt) x y hxy
    rw [Set.Finite.card_toFinset, ← Fintype.card_coe S₀]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨z, hz⟩ ↦ ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change hammingDist x z = i.val ∧ hammingDist z y = j.val at hz
          dsimp only [x₀, y₀]
          rw [← hex, hdist x z, ← hey, hdist z y]
          exact hz⟩⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
          simp only [S₀, x₀, y₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨?_, ?_⟩
          · change hammingDist x (e.symm w) = i.val
            rw [← hdist x (e.symm w), e.apply_symm_apply, hex]
            exact hw.1
          · change hammingDist (e.symm w) y = j.val
            rw [← hdist (e.symm w) y, e.apply_symm_apply, hey]
            exact hw.2⟩
        left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.symm_apply_apply z)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }

/-- The Hamming adjacency matrices `hammingAdjMatrix d` form a symmetric matrix association
scheme $H(d, 2)$ on `Fin d → Bool`. -/
theorem isSymmAssociationScheme_hammingAdjMatrix (d : ℕ) :
    IsSymmAssociationScheme (0 : Fin (d + 1)) (hammingAdjMatrix d) := by
  rw [funext (hammingAdjMatrix_def d), isSymmAssociationScheme_relAdjMatrix_iff]
  exact isSymmRelAssociationScheme_hammingRel d

/-- Distance-`k` Hamming simple graph on `Fin d → Bool` for `1 ≤ k`, with vertices adjacent iff
their Hamming distance equals `k`. -/
def hammingDistGraph (d k : ℕ) (hk : 1 ≤ k) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = k
  symm := ⟨fun x y h ↦ (hammingDist_comm y x).trans h⟩
  loopless := ⟨fun x h ↦ by simp only [hammingDist_self] at h; omega⟩

/-- Definitional unfolding of `hammingDistGraph`. -/
lemma hammingDistGraph_def (d k : ℕ) (hk : 1 ≤ k) :
    hammingDistGraph d k hk =
      { Adj := fun x y ↦ hammingDist x y = k
        symm := ⟨fun x y h ↦ (hammingDist_comm y x).trans h⟩
        loopless := ⟨fun x h ↦ by simp only [hammingDist_self] at h; omega⟩ } := by rfl

/-- Adjacency characterization of `hammingDistGraph`. -/
@[simp, grind =]
theorem hammingDistGraph_adj (d k : ℕ) (hk : 1 ≤ k) (x y : Fin d → Bool) :
    (hammingDistGraph d k hk).Adj x y ↔ hammingDist x y = k := .rfl

/-- Decidable adjacency instance for `hammingDistGraph`. -/
instance instDecidableRelHammingDistGraphAdj (d k : ℕ) (hk : 1 ≤ k) :
    DecidableRel (hammingDistGraph d k hk).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (hammingDist x y = k))

/-- At distance `k = 1`, `hammingDistGraph d 1 le_rfl` coincides with `hypercubeGraph d`. -/
theorem hammingDistGraph_one_eq_hypercubeGraph (d : ℕ) :
    hammingDistGraph d 1 le_rfl = hypercubeGraph d := by
  ext x y
  rw [hammingDistGraph_adj, hypercubeGraph_adj_iff_hammingDist_eq_one]

/-- Casting `classicalAdjMatrix ℕ (hammingDistGraph d k hk)` into `ℂ` yields
`hammingAdjMatrix d ⟨k, _⟩`. -/
private lemma classicalAdjMatrix_hammingDistGraph_map (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) :
    (classicalAdjMatrix ℕ (hammingDistGraph d k hk)).map (Nat.castRingHom ℂ) =
      hammingAdjMatrix d ⟨k, Nat.lt_succ_of_le hkd⟩ := by
  ext x y
  by_cases h : hammingDist x y = k <;> simp [h]

/-- Evaluation of the intersection numbers `p_{d-1, d}^k` in the binary Hamming scheme $H(d, 2)$
for `2 ≤ d`: `p_{d-1, d}^k = 1` if `k = 1`, and `0` otherwise. -/
theorem intersectionNumber_hammingAdjMatrix_pred_top {d : ℕ} (hd : 2 ≤ d) (k : Fin (d + 1)) :
    AssociationScheme.intersectionNumber (hammingAdjMatrix d) ⟨d - 1, by omega⟩ ⟨d, by omega⟩ k =
      if k = ⟨1, by omega⟩ then 1 else 0 := by
  classical
  have hA := (isSymmAssociationScheme_hammingAdjMatrix d).isAssociationScheme
  obtain ⟨x, y, hxy⟩ := AssociationScheme.exists_apply_eq_one_of_ne_zero
    (hA.isZeroOneMatrix k) (hA.ne_zero k)
  have hdist_xy : hammingDist x y = k.val := hammingAdjMatrix_apply_eq_one_iff.mp hxy
  rw [← hA.card_filter_eq_intersectionNumber hxy]
  let yNot : Fin d → Bool := fun m ↦ !y m
  have hyNot_dist : ∀ z : Fin d → Bool,
      hammingDist z y = d ↔ z = yNot := fun z ↦ by
    have hsum := hammingDist_add_hammingDist_not y z
    change hammingDist y z + hammingDist yNot z = Fintype.card (Fin d) at hsum
    rw [Fintype.card_fin] at hsum
    constructor
    · intro hzy
      rw [hammingDist_comm z y] at hzy
      have h0 : hammingDist yNot z = 0 := by omega
      exact (hammingDist_eq_zero.mp h0).symm
    · rintro rfl
      have hsum' := hammingDist_add_hammingDist_not y yNot
      change hammingDist y yNot + hammingDist yNot yNot = Fintype.card (Fin d) at hsum'
      rw [Fintype.card_fin, hammingDist_self, hammingDist_comm y yNot] at hsum'
      omega
  have hxyNot : hammingDist x yNot = d - k.val := by
    have hsum := hammingDist_add_hammingDist_not y x
    change hammingDist y x + hammingDist yNot x = Fintype.card (Fin d) at hsum
    rw [Fintype.card_fin, hammingDist_comm y x, hammingDist_comm yNot x, hdist_xy] at hsum
    omega
  have hfilt_eq : ∀ z : Fin d → Bool,
      (hammingAdjMatrix d ⟨d - 1, by omega⟩ x z = 1 ∧
        hammingAdjMatrix d ⟨d, by omega⟩ z y = 1) ↔
      (z = yNot ∧ k = ⟨1, by omega⟩) := fun z ↦ by
    rw [hammingAdjMatrix_apply_eq_one_iff, hammingAdjMatrix_apply_eq_one_iff]
    dsimp only
    rw [hyNot_dist z]
    constructor
    · rintro ⟨hxz, rfl⟩
      refine ⟨rfl, Fin.ext ?_⟩
      dsimp only
      omega
    · rintro ⟨rfl, hk⟩
      rw [hk] at hxyNot
      dsimp only at hxyNot
      exact ⟨hxyNot, rfl⟩
  by_cases hk : k = ⟨1, by omega⟩
  · have hfilt : (Finset.univ.filter fun z : Fin d → Bool ↦
        hammingAdjMatrix d ⟨d - 1, by omega⟩ x z = 1 ∧
        hammingAdjMatrix d ⟨d, by omega⟩ z y = 1) = {yNot} := by
      ext z
      simp [hfilt_eq z, hk]
    rw [hfilt, Finset.card_singleton]
    simp [hk]
  · have hfilt : (Finset.univ.filter fun z : Fin d → Bool ↦
        hammingAdjMatrix d ⟨d - 1, by omega⟩ x z = 1 ∧
        hammingAdjMatrix d ⟨d, by omega⟩ z y = 1) = ∅ := by
      ext z
      simp [hfilt_eq z, hk]
    rw [hfilt, Finset.card_empty]
    simp [hk]

/-- Adjacency matrix multiplication law `A_{d-1} * A_d = A₁` in the binary Hamming scheme
$H(d, 2)$ for `2 ≤ d` (Theorem `\label{thm:cube}`). -/
theorem hammingAdjMatrix_pred_mul_top {d : ℕ} (hd : 2 ≤ d) :
    hammingAdjMatrix d ⟨d - 1, by omega⟩ * hammingAdjMatrix d ⟨d, by omega⟩ =
      hammingAdjMatrix d ⟨1, by omega⟩ := by
  have hA := (isSymmAssociationScheme_hammingAdjMatrix d).isAssociationScheme
  rw [hA.mul_eq_sum_intersectionNumber, Finset.sum_eq_single ⟨1, by omega⟩]
  · simp [intersectionNumber_hammingAdjMatrix_pred_top hd]
  · intro k _ hk
    simp [intersectionNumber_hammingAdjMatrix_pred_top hd k, hk]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- `ℕ`-valued graph adjacency matrix factorization of `hypercubeGraph d` (`2 ≤ d`) into the
distance-`(d - 1)` and distance-`d` Hamming graphs. -/
theorem classicalAdjMatrix_hammingDistGraph_pred_mul_top {d : ℕ} (hd : 2 ≤ d) :
    classicalAdjMatrix ℕ (hammingDistGraph d (d - 1) (by omega)) *
      classicalAdjMatrix ℕ (hammingDistGraph d d (by omega)) =
      classicalAdjMatrix ℕ (hypercubeGraph d) := by
  rw [← hammingDistGraph_one_eq_hypercubeGraph d]
  ext x y
  apply Nat.cast_injective (R := ℂ)
  have hmul := congrFun (congrFun (hammingAdjMatrix_pred_mul_top hd) x) y
  rw [← classicalAdjMatrix_hammingDistGraph_map d (d - 1) (by omega) (by omega),
    ← classicalAdjMatrix_hammingDistGraph_map d d (by omega) le_rfl,
    ← classicalAdjMatrix_hammingDistGraph_map d 1 le_rfl (by omega),
    ← Matrix.map_mul] at hmul
  simpa using hmul

/-- **Hypercube MPF factorization** (Theorem `\label{thm:cube}`): for every `2 ≤ d`, the
`d`-dimensional hypercube graph `hypercubeGraph d` is matrix product factorizable. -/
theorem isMPF_hypercubeGraph {d : ℕ} (hd : 2 ≤ d) : IsMPF (hypercubeGraph d) := by
  rw [isMPF_iff_exists_mul_classicalAdjMatrix]
  exact ⟨hammingDistGraph d (d - 1) (by omega), hammingDistGraph d d (by omega),
    classicalAdjMatrix_hammingDistGraph_pred_mul_top hd⟩

/-- Degenerate `0`-dimensional hypercube `hypercubeGraph 0` is MPF (since `Fin 0 → Bool` is a
subsingleton). -/
theorem isMPF_hypercubeGraph_zero : IsMPF (hypercubeGraph 0) :=
  isMPF_of_subsingleton (hypercubeGraph 0)

/-- The `1`-dimensional hypercube `hypercubeGraph 1` ($K_2$) is not MPF, since it has a single
(odd) edge. -/
theorem not_isMPF_hypercubeGraph_one : ¬ IsMPF (hypercubeGraph 1) := by
  intro hMPF
  obtain ⟨m, hm⟩ := hMPF.even_card_edgeFinset
  rw [card_edgeFinset_hypercubeGraph] at hm
  omega

/-- Complete classification of MPF hypercube graphs: `hypercubeGraph d` is MPF if and only if
`d ≠ 1`. -/
theorem isMPF_hypercubeGraph_iff {d : ℕ} : IsMPF (hypercubeGraph d) ↔ d ≠ 1 := by
  refine ⟨fun h hd ↦ not_isMPF_hypercubeGraph_one (hd ▸ h), fun hd ↦ ?_⟩
  rcases d with _ | _ | k
  · exact isMPF_hypercubeGraph_zero
  · exact (hd rfl).elim
  · exact isMPF_hypercubeGraph (by omega)

end HammingSchemeAndHypercubes

end Papers.arxiv_2312_08615
