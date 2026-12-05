module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.CentralityAndMeasures

import Papers.arxiv_2305_07978.BellmanFordAndGraphDist

/-!
# Harmonic Centrality, Global Efficiency, Harary Index, and Disconnected Networks

Formalization of Sections 3.4, 3.5, and the harmonic out- and in-centrality and `h^K`-center
portions of Section 3.6 of Silvia Noschese and Lothar Reichel, *Network analysis with the aid of
the path length matrix* (`arXiv:2305.07978v1`):

1. **Harmonic out- and in-centrality (`harmonicKOut`, `harmonicKIn`, `harmonicOut`,
   `harmonicIn`)**: sums of reciprocal `K`-step and full (`K = |V| - 1`) shortest path lengths,
   nonnegativity, transposition duality, symmetry equality, and reindexing equivariance.
2. **Global efficiency, Harary index, and `h^K`-centers (`globalKEfficiency`,
   `globalEfficiency`, `hararyIndex`, `harmonicKCenterOut`, `harmonicKCenterIn`,
   `harmonicCenterOut`, `harmonicCenterIn`)**: average inverse geodesic length, Harary index
   identity `hararyIndex A = |V| * (|V| - 1) * globalEfficiency A / 2`, unordered-pair sum
   for symmetric matrices, and maximizing vertex sets.
3. **Disconnected-network cut decompositions (Remark 3)**: vanishing reciprocal contributions
   across edge cuts (`pathLengthMatrix_eq_top_of_cut`,
   `reciprocalPathLengthMatrix_eq_zero_of_cut`) and block decompositions for `harmonicKOut`,
   `harmonicKIn`, and `globalKEfficiency`.
4. **`SimpleGraph` bridges**: exact distance formulas for `harmonicOut`, `globalEfficiency`, and
   `hararyIndex` on `G.adjMatrix ℝ`.

## Main declarations

- `harmonicKOut`, `harmonicKOut_def`, `harmonicKIn`, `harmonicKIn_def`, `harmonicOut`,
  `harmonicOut_def`, `harmonicIn`, `harmonicIn_def`
- `globalKEfficiency`, `globalKEfficiency_def`, `globalEfficiency`, `globalEfficiency_def`,
  `hararyIndex`, `hararyIndex_def`
- `harmonicKCenterOut`, `harmonicKCenterOut_def`, `mem_harmonicKCenterOut_iff`,
  `harmonicKCenterIn`, `harmonicKCenterIn_def`, `mem_harmonicKCenterIn_iff`,
  `harmonicCenterOut`, `harmonicCenterOut_def`, `mem_harmonicCenterOut_iff`,
  `harmonicCenterIn`, `harmonicCenterIn_def`, `mem_harmonicCenterIn_iff`
- `harmonicKOut_nonneg`, `harmonicKIn_nonneg`, `globalKEfficiency_nonneg`, `hararyIndex_nonneg`
- `harmonicKIn_eq_harmonicKOut_transpose`, `isSymm_harmonicKIn_eq_harmonicKOut`,
  `harmonicKCenterIn_eq_harmonicKCenterOut_transpose`,
  `isSymm_harmonicKCenterIn_eq_harmonicKCenterOut`, `globalKEfficiency_transpose`
- `hararyIndex_eq`, `isSymm_hararyIndex_eq_sum_lt`, `globalEfficiency_eq_sum_harmonicOut`
- `reindex_harmonicKOut`, `reindex_harmonicKIn`, `reindex_harmonicOut`, `reindex_harmonicIn`,
  `reindex_globalKEfficiency`, `reindex_globalEfficiency`, `reindex_hararyIndex`,
  `reindex_harmonicKCenterOut`, `reindex_harmonicKCenterIn`, `reindex_harmonicCenterOut`,
  `reindex_harmonicCenterIn`
- `pathLengthMatrix_eq_top_of_cut`, `reciprocalPathLengthMatrix_eq_zero_of_cut`,
  `harmonicKOut_disjoint_sum`, `harmonicKIn_disjoint_sum`, `globalKEfficiency_disjoint_sum`
- `harmonicOut_adjMatrix_eq`, `globalEfficiency_adjMatrix_eq`, `hararyIndex_adjMatrix_eq`

## Source correspondence

- `main.tex` (`\label{s3}`, lines 508–636):
  - Section 3.4 (lines 508–538, `\eqref{h_i}`, `\eqref{e_G}`, Harary index, Remark 3):
    `harmonicOut`, `globalEfficiency`, `hararyIndex`, `hararyIndex_eq`,
    `isSymm_hararyIndex_eq_sum_lt`, `globalEfficiency_eq_sum_harmonicOut`, and Remark 3 cut
    decompositions.
  - Section 3.5 (lines 595–608, `\eqref{h_i_K}`): `harmonicKOut`, `globalKEfficiency`,
    `harmonicKCenterOut`.
  - Section 3.6 (lines 611–636): `harmonicIn`, `harmonicKIn`, `harmonicKCenterIn`,
    `harmonicCenterIn`, and transpose/symmetry identities.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

section Helpers

private lemma sum_erase_equiv {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] [AddCommMonoid R] (e : W ≃ V) (i : W) (f : V → R) :
    ∑ j ∈ Finset.univ.erase i, f (e j) = ∑ j ∈ Finset.univ.erase (e i), f j :=
  Finset.sum_bij (fun j _ ↦ e j)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (e.injective h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (by rw [← h, e.apply_symm_apply]), Finset.mem_univ _⟩,
      e.apply_symm_apply y⟩) (fun _ _ ↦ rfl)

private lemma sum_erase_transpose {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, M j i) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, M i j := by
  have hrow : ∀ N : Matrix V V ℝ, (∑ i : V, ∑ j ∈ Finset.univ.erase i, N i j) =
      (∑ i : V, ∑ j : V, N i j) - ∑ i : V, N i i := fun N ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      eq_sub_of_add_eq (Finset.sum_erase_add _ (fun j ↦ N i j) (Finset.mem_univ i))
  change (∑ i : V, ∑ j ∈ Finset.univ.erase i, Mᵀ i j) = _
  rw [hrow Mᵀ, hrow M]; simp_rw [transpose_apply]; rw [Finset.sum_comm]

end Helpers

/-! ### Sections 3.4–3.6: Harmonic centrality, global efficiency, Harary index, `h^K`-centers -/

section HarmonicAndEfficiency

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Harmonic `K`-out-centrality of vertex `i`: `∑ j ≠ i, (a_{ij}^{(K,⋆)})⁻¹`. -/
noncomputable def harmonicKOut (A : Matrix V V ℝ) (K : ℕ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix A K i j
/-- Definitional unfolding of `harmonicKOut`. -/
theorem harmonicKOut_def (A : Matrix V V ℝ) (K : ℕ) (i : V) :
    harmonicKOut A K i = ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix A K i j := by rfl

/-- Harmonic `K`-in-centrality of vertex `j`: `∑ i ≠ j, (a_{ij}^{(K,⋆)})⁻¹`. -/
noncomputable def harmonicKIn (A : Matrix V V ℝ) (K : ℕ) (j : V) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, reciprocalPathLengthMatrix A K i j
/-- Definitional unfolding of `harmonicKIn`. -/
theorem harmonicKIn_def (A : Matrix V V ℝ) (K : ℕ) (j : V) :
    harmonicKIn A K j = ∑ i ∈ Finset.univ.erase j, reciprocalPathLengthMatrix A K i j := by rfl

/-- Full harmonic out-centrality of vertex `i` (`K = |V| - 1`). -/
noncomputable def harmonicOut (A : Matrix V V ℝ) (i : V) : ℝ :=
  harmonicKOut A (Fintype.card V - 1) i
/-- Definitional unfolding of `harmonicOut`. -/
theorem harmonicOut_def (A : Matrix V V ℝ) (i : V) :
    harmonicOut A i = harmonicKOut A (Fintype.card V - 1) i := by rfl

/-- Full harmonic in-centrality of vertex `j` (`K = |V| - 1`). -/
noncomputable def harmonicIn (A : Matrix V V ℝ) (j : V) : ℝ :=
  harmonicKIn A (Fintype.card V - 1) j
/-- Definitional unfolding of `harmonicIn`. -/
theorem harmonicIn_def (A : Matrix V V ℝ) (j : V) :
    harmonicIn A j = harmonicKIn A (Fintype.card V - 1) j := by rfl

/-- Global `K`-efficiency of `A`: average of `(a_{ij}^{(K,⋆)})⁻¹` over ordered distinct pairs. -/
noncomputable def globalKEfficiency (A : Matrix V V ℝ) (K : ℕ) : ℝ :=
  (∑ i : V, ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix A K i j) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
/-- Definitional unfolding of `globalKEfficiency`. -/
theorem globalKEfficiency_def (A : Matrix V V ℝ) (K : ℕ) :
    globalKEfficiency A K =
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix A K i j) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by rfl

/-- Global efficiency of `A` (`K = |V| - 1`). -/
noncomputable def globalEfficiency (A : Matrix V V ℝ) : ℝ :=
  globalKEfficiency A (Fintype.card V - 1)
/-- Definitional unfolding of `globalEfficiency`. -/
theorem globalEfficiency_def (A : Matrix V V ℝ) :
    globalEfficiency A = globalKEfficiency A (Fintype.card V - 1) := by rfl

/-- Harary index of `A`: half the sum of reciprocal shortest path lengths over ordered distinct
pairs. -/
noncomputable def hararyIndex (A : Matrix V V ℝ) : ℝ :=
  (∑ i : V, ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix A (Fintype.card V - 1) i j) / 2
/-- Definitional unfolding of `hararyIndex`. -/
theorem hararyIndex_def (A : Matrix V V ℝ) :
    hararyIndex A =
      (∑ i : V, ∑ j ∈ Finset.univ.erase i,
        reciprocalPathLengthMatrix A (Fintype.card V - 1) i j) / 2 := by rfl

/-- `h^K`-out-center: vertices maximizing `harmonicKOut A K`. -/
def harmonicKCenterOut (A : Matrix V V ℝ) (K : ℕ) : Set V :=
  {i | ∀ j, harmonicKOut A K j ≤ harmonicKOut A K i}
/-- Definitional unfolding of `harmonicKCenterOut`. -/
theorem harmonicKCenterOut_def (A : Matrix V V ℝ) (K : ℕ) :
    harmonicKCenterOut A K = {i | ∀ j, harmonicKOut A K j ≤ harmonicKOut A K i} := by rfl
/-- Membership characterization for `harmonicKCenterOut`. -/
@[simp, grind =]
theorem mem_harmonicKCenterOut_iff (A : Matrix V V ℝ) (K : ℕ) (i : V) :
    i ∈ harmonicKCenterOut A K ↔ ∀ j, harmonicKOut A K j ≤ harmonicKOut A K i := by rfl

/-- `h^K`-in-center: vertices maximizing `harmonicKIn A K`. -/
def harmonicKCenterIn (A : Matrix V V ℝ) (K : ℕ) : Set V :=
  {j | ∀ i, harmonicKIn A K i ≤ harmonicKIn A K j}
/-- Definitional unfolding of `harmonicKCenterIn`. -/
theorem harmonicKCenterIn_def (A : Matrix V V ℝ) (K : ℕ) :
    harmonicKCenterIn A K = {j | ∀ i, harmonicKIn A K i ≤ harmonicKIn A K j} := by rfl
/-- Membership characterization for `harmonicKCenterIn`. -/
@[simp, grind =]
theorem mem_harmonicKCenterIn_iff (A : Matrix V V ℝ) (K : ℕ) (j : V) :
    j ∈ harmonicKCenterIn A K ↔ ∀ i, harmonicKIn A K i ≤ harmonicKIn A K j := by rfl

/-- `h`-out-center (`K = |V| - 1`). -/
def harmonicCenterOut (A : Matrix V V ℝ) : Set V :=
  harmonicKCenterOut A (Fintype.card V - 1)
/-- Definitional unfolding of `harmonicCenterOut`. -/
theorem harmonicCenterOut_def (A : Matrix V V ℝ) :
    harmonicCenterOut A = harmonicKCenterOut A (Fintype.card V - 1) := by rfl
/-- Membership characterization for `harmonicCenterOut`. -/
@[simp, grind =]
theorem mem_harmonicCenterOut_iff (A : Matrix V V ℝ) (i : V) :
    i ∈ harmonicCenterOut A ↔ ∀ j, harmonicOut A j ≤ harmonicOut A i := by rfl

/-- `h`-in-center (`K = |V| - 1`). -/
def harmonicCenterIn (A : Matrix V V ℝ) : Set V :=
  harmonicKCenterIn A (Fintype.card V - 1)
/-- Definitional unfolding of `harmonicCenterIn`. -/
theorem harmonicCenterIn_def (A : Matrix V V ℝ) :
    harmonicCenterIn A = harmonicKCenterIn A (Fintype.card V - 1) := by rfl
/-- Membership characterization for `harmonicCenterIn`. -/
@[simp, grind =]
theorem mem_harmonicCenterIn_iff (A : Matrix V V ℝ) (j : V) :
    j ∈ harmonicCenterIn A ↔ ∀ i, harmonicIn A i ≤ harmonicIn A j := by rfl

/-- Harmonic `K`-out-centrality is nonnegative for any simple weight matrix `A`. -/
theorem harmonicKOut_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (K : ℕ) (i : V) :
    0 ≤ harmonicKOut A K i :=
  Finset.sum_nonneg fun j _ ↦ reciprocalPathLengthMatrix_nonneg hA K i j

/-- Harmonic `K`-in-centrality is nonnegative for any simple weight matrix `A`. -/
theorem harmonicKIn_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (K : ℕ) (j : V) :
    0 ≤ harmonicKIn A K j :=
  Finset.sum_nonneg fun i _ ↦ reciprocalPathLengthMatrix_nonneg hA K i j

/-- Global `K`-efficiency is nonnegative for any simple weight matrix `A`. -/
theorem globalKEfficiency_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (K : ℕ) :
    0 ≤ globalKEfficiency A K := by
  rw [globalKEfficiency_def]
  refine div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      reciprocalPathLengthMatrix_nonneg hA K i j) ?_
  by_cases hcard : 2 ≤ Fintype.card V
  · have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hn1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
      linarith
    exact mul_nonneg hn0 hn1
  · interval_cases h : Fintype.card V <;> simp

/-- The Harary index is nonnegative for any simple weight matrix `A`. -/
theorem hararyIndex_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) :
    0 ≤ hararyIndex A := by
  rw [hararyIndex_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      reciprocalPathLengthMatrix_nonneg hA _ i j)
    (by norm_num)

/-- Harmonic `K`-in-centrality of `A` equals harmonic `K`-out-centrality of `Aᵀ`. -/
theorem harmonicKIn_eq_harmonicKOut_transpose (A : Matrix V V ℝ) (K : ℕ) (j : V) :
    harmonicKIn A K j = harmonicKOut Aᵀ K j := by
  rw [harmonicKIn_def, harmonicKOut_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [reciprocalPathLengthMatrix_transpose, transpose_apply]

/-- For symmetric matrices, harmonic `K`-in-centrality equals harmonic `K`-out-centrality. -/
theorem isSymm_harmonicKIn_eq_harmonicKOut {A : Matrix V V ℝ} (hA : A.IsSymm) (K : ℕ) (i : V) :
    harmonicKIn A K i = harmonicKOut A K i := by rw [harmonicKIn_eq_harmonicKOut_transpose, hA]

/-- `h^K`-in-center of `A` equals `h^K`-out-center of `Aᵀ`. -/
theorem harmonicKCenterIn_eq_harmonicKCenterOut_transpose (A : Matrix V V ℝ) (K : ℕ) :
    harmonicKCenterIn A K = harmonicKCenterOut Aᵀ K := by
  ext j; simp [harmonicKIn_eq_harmonicKOut_transpose]

/-- For symmetric matrices, the `h^K`-in-center equals the `h^K`-out-center. -/
theorem isSymm_harmonicKCenterIn_eq_harmonicKCenterOut {A : Matrix V V ℝ} (hA : A.IsSymm)
    (K : ℕ) : harmonicKCenterIn A K = harmonicKCenterOut A K := by
  rw [harmonicKCenterIn_eq_harmonicKCenterOut_transpose, hA]

/-- Global `K`-efficiency is invariant under transposition. -/
theorem globalKEfficiency_transpose (A : Matrix V V ℝ) (K : ℕ) :
    globalKEfficiency Aᵀ K = globalKEfficiency A K := by
  rw [globalKEfficiency_def, globalKEfficiency_def]; congr 1
  simp only [reciprocalPathLengthMatrix_transpose, transpose_apply]
  exact sum_erase_transpose (reciprocalPathLengthMatrix A K)

/-- Relation between Harary index and global efficiency:
`hararyIndex A = |V| * (|V| - 1) * globalEfficiency A / 2`. -/
theorem hararyIndex_eq (A : Matrix V V ℝ) :
    hararyIndex A = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * globalEfficiency A / 2 := by
  rw [hararyIndex_def, globalEfficiency_def, globalKEfficiency_def]
  by_cases hcard : 2 ≤ Fintype.card V
  · have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
      linarith
    have hden : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≠ 0 := mul_ne_zero hn0 hn1
    field_simp
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : ∀ i : V, Finset.univ.erase i = ∅ := fun i ↦ by
      ext j; simp [Subsingleton.elim j i]
    simp [hempty]

/-- For symmetric matrices on a linearly ordered vertex type, `hararyIndex A` equals the sum over
unordered pairs `i < j`. -/
theorem isSymm_hararyIndex_eq_sum_lt [LinearOrder V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    hararyIndex A = ∑ i : V, ∑ j ∈ Finset.univ with i < j,
      reciprocalPathLengthMatrix A (Fintype.card V - 1) i j := by
  let M := reciprocalPathLengthMatrix A (Fintype.card V - 1)
  have hsym : M.IsSymm := isSymm_reciprocalPathLengthMatrix hA _
  have hsplit : ∀ i : V, ∑ j ∈ Finset.univ.erase i, M i j =
      (∑ j ∈ Finset.univ with i < j, M i j) + ∑ j ∈ Finset.univ with j < i, M i j := fun i ↦ by
    have hpart : Finset.univ.erase i =
        (Finset.univ.filter fun j : V ↦ i < j) ∪ (Finset.univ.filter fun j : V ↦ j < i) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]; exact (ne_iff_lt_or_gt (a := j) (b := i)).trans or_comm
    rw [hpart, Finset.sum_union
      (Finset.disjoint_filter.mpr fun j _ hij hji ↦ lt_asymm hij hji)]
  have hrev : (∑ i : V, ∑ j ∈ Finset.univ with j < i, M i j) =
      ∑ i : V, ∑ j ∈ Finset.univ with i < j, M i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym.apply i j]
  rw [hararyIndex_def]
  change (∑ i : V, ∑ j ∈ Finset.univ.erase i, M i j) / 2 =
    ∑ i : V, ∑ j ∈ Finset.univ with i < j, M i j
  simp_rw [hsplit, Finset.sum_add_distrib, hrev]; ring

/-- Global efficiency expressed via the sum of harmonic out-centralities. -/
theorem globalEfficiency_eq_sum_harmonicOut (A : Matrix V V ℝ) :
    globalEfficiency A =
      (∑ i : V, harmonicOut A i) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [globalEfficiency_def, globalKEfficiency_def]; rfl

/-- Reindexing equivariance for `harmonicKOut`. -/
theorem reindex_harmonicKOut [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (K : ℕ) (i : W) : harmonicKOut (A.submatrix e e) K i = harmonicKOut A K (e i) := by
  rw [harmonicKOut_def, harmonicKOut_def]
  simp_rw [reciprocalPathLengthMatrix_submatrix_equiv, submatrix_apply]
  exact sum_erase_equiv e i (fun j ↦ reciprocalPathLengthMatrix A K (e i) j)

/-- Reindexing equivariance for `harmonicKIn`. -/
theorem reindex_harmonicKIn [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (K : ℕ) (j : W) : harmonicKIn (A.submatrix e e) K j = harmonicKIn A K (e j) := by
  rw [harmonicKIn_eq_harmonicKOut_transpose, harmonicKIn_eq_harmonicKOut_transpose,
    transpose_submatrix, reindex_harmonicKOut]

/-- Reindexing equivariance for `harmonicOut`. -/
theorem reindex_harmonicOut [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (i : W) : harmonicOut (A.submatrix e e) i = harmonicOut A (e i) := by
  simp [harmonicOut_def, Fintype.card_congr e, reindex_harmonicKOut]

/-- Reindexing equivariance for `harmonicIn`. -/
theorem reindex_harmonicIn [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (j : W) : harmonicIn (A.submatrix e e) j = harmonicIn A (e j) := by
  simp [harmonicIn_def, Fintype.card_congr e, reindex_harmonicKIn]

/-- Reindexing equivariance for `globalKEfficiency`. -/
theorem reindex_globalKEfficiency [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (K : ℕ) : globalKEfficiency (A.submatrix e e) K = globalKEfficiency A K := by
  rw [globalKEfficiency_def, globalKEfficiency_def, Fintype.card_congr e]; congr 1
  calc ∑ i : W, ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix (A.submatrix e e) K i j
      = ∑ i : W, ∑ j ∈ Finset.univ.erase (e i), reciprocalPathLengthMatrix A K (e i) j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [reciprocalPathLengthMatrix_submatrix_equiv, submatrix_apply]
        exact sum_erase_equiv e i (fun j ↦ reciprocalPathLengthMatrix A K (e i) j)
    _ = ∑ i : V, ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix A K i j :=
        Equiv.sum_comp e (fun i ↦ ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix A K i j)

/-- Reindexing equivariance for `globalEfficiency`. -/
theorem reindex_globalEfficiency [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V) :
    globalEfficiency (A.submatrix e e) = globalEfficiency A := by
  simp [globalEfficiency_def, Fintype.card_congr e, reindex_globalKEfficiency]

/-- Reindexing equivariance for `hararyIndex`. -/
theorem reindex_hararyIndex [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V) :
    hararyIndex (A.submatrix e e) = hararyIndex A := by
  rw [hararyIndex_eq, hararyIndex_eq, Fintype.card_congr e, reindex_globalEfficiency]

/-- Reindexing equivariance for `harmonicKCenterOut`. -/
theorem reindex_harmonicKCenterOut [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (K : ℕ) (i : W) :
    i ∈ harmonicKCenterOut (A.submatrix e e) K ↔ e i ∈ harmonicKCenterOut A K := by
  simp only [mem_harmonicKCenterOut_iff, reindex_harmonicKOut]
  exact ⟨fun h j ↦ by simpa using h (e.symm j), fun h j ↦ h (e j)⟩

/-- Reindexing equivariance for `harmonicKCenterIn`. -/
theorem reindex_harmonicKCenterIn [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (K : ℕ) (j : W) :
    j ∈ harmonicKCenterIn (A.submatrix e e) K ↔ e j ∈ harmonicKCenterIn A K := by
  simp only [mem_harmonicKCenterIn_iff, reindex_harmonicKIn]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- Reindexing equivariance for `harmonicCenterOut`. -/
theorem reindex_harmonicCenterOut [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (i : W) : i ∈ harmonicCenterOut (A.submatrix e e) ↔ e i ∈ harmonicCenterOut A := by
  rw [harmonicCenterOut_def, harmonicCenterOut_def]
  simpa [Fintype.card_congr e] using reindex_harmonicKCenterOut A e (Fintype.card V - 1) i

/-- Reindexing equivariance for `harmonicCenterIn`. -/
theorem reindex_harmonicCenterIn [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (j : W) : j ∈ harmonicCenterIn (A.submatrix e e) ↔ e j ∈ harmonicCenterIn A := by
  rw [harmonicCenterIn_def, harmonicCenterIn_def]
  simpa [Fintype.card_congr e] using reindex_harmonicKCenterIn A e (Fintype.card V - 1) j

/-! #### Remark 3: Disconnected blocks and vanishing reciprocal contributions -/

/-- If `S` has no outgoing positive-weight edges (`∀ i ∈ S, ∀ j ∉ S, A i j = 0`), then every
`k`-step path length entry from `i ∈ S` to `j ∉ S` is `⊤`. -/
theorem pathLengthMatrix_eq_top_of_cut {A : Matrix V V ℝ} (S : Set V)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) (k : ℕ) {i j : V} (hi : i ∈ S) (hj : j ∉ S) :
    pathLengthMatrix A k i j = ⊤ := by
  induction k generalizing i j with
  | zero => have hij : i ≠ j := fun h ↦ hj (h ▸ hi); rw [pathLengthMatrix_zero]; simp [hij]
  | succ k ih =>
    rw [pathLengthMatrix_succ_apply]; refine eq_top_iff.mpr (Finset.le_inf fun h _ ↦ ?_)
    by_cases hh : h ∈ S
    · have hhj : h ≠ j := fun heq ↦ hj (heq ▸ hh)
      rw [pathLengthMatrix_one_of_ne A hhj]; simp [hcut h hh j hj]
    · rw [ih hi hh, top_add]

/-- If `S` has no outgoing edges, reciprocal `k`-path lengths from `i ∈ S` to `j ∉ S` vanish. -/
theorem reciprocalPathLengthMatrix_eq_zero_of_cut {A : Matrix V V ℝ} (S : Set V)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) (k : ℕ) {i j : V} (hi : i ∈ S) (hj : j ∉ S) :
    reciprocalPathLengthMatrix A k i j = 0 :=
  reciprocalPathLengthMatrix_apply_of_top A k (pathLengthMatrix_eq_top_of_cut S hcut k hi hj)

/-- Harmonic `K`-out-centrality restricts to `S`: unreachable vertices contribute `0`. -/
theorem harmonicKOut_disjoint_sum {A : Matrix V V ℝ} (S : Finset V)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) (K : ℕ) {i : V} (hi : i ∈ S) :
    harmonicKOut A K i = ∑ j ∈ S.erase i, reciprocalPathLengthMatrix A K i j := by
  rw [harmonicKOut_def]
  refine Eq.symm (Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ S)) ?_)
  intro j hj hjS
  exact reciprocalPathLengthMatrix_eq_zero_of_cut (S : Set V) hcut K hi
    (fun hmem ↦ hjS (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hmem⟩))

/-- Harmonic `K`-in-centrality restricts to `S`: vertices outside `S` with no edges into `S`
contribute `0`. -/
theorem harmonicKIn_disjoint_sum {A : Matrix V V ℝ} (S : Finset V)
    (hcut : ∀ i ∉ S, ∀ j ∈ S, A i j = 0) (K : ℕ) {j : V} (hj : j ∈ S) :
    harmonicKIn A K j = ∑ i ∈ S.erase j, reciprocalPathLengthMatrix A K i j := by
  rw [harmonicKIn_eq_harmonicKOut_transpose,
    harmonicKOut_disjoint_sum (A := Aᵀ) S (fun u hu v hv ↦ hcut v hv u hu) K hj]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [reciprocalPathLengthMatrix_transpose, transpose_apply]

/-- Global `K`-efficiency splits cleanly across disconnected blocks `S` and `Sᶜ`. -/
theorem globalKEfficiency_disjoint_sum {A : Matrix V V ℝ} (S : Finset V)
    (hcut₁ : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) (hcut₂ : ∀ i ∉ S, ∀ j ∈ S, A i j = 0) (K : ℕ) :
    globalKEfficiency A K =
      ((∑ i ∈ S, ∑ j ∈ S.erase i, reciprocalPathLengthMatrix A K i j) +
        (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.erase i, reciprocalPathLengthMatrix A K i j)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [globalKEfficiency_def]; congr 1
  rw [← Finset.sum_add_sum_compl S
    (fun i ↦ ∑ j ∈ Finset.univ.erase i, reciprocalPathLengthMatrix A K i j)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ harmonicKOut_disjoint_sum S hcut₁ K hi
  · refine Finset.sum_congr rfl fun i hi ↦ harmonicKOut_disjoint_sum Sᶜ (fun u hu v hv ↦ ?_) K hi
    rw [Finset.mem_compl] at hu hv; push Not at hv; exact hcut₂ u hu v hv

end HarmonicAndEfficiency

/-! ### SimpleGraph bridges -/

section GraphBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact bridge between `harmonicOut (G.adjMatrix ℝ)` and `SimpleGraph.dist`. -/
theorem harmonicOut_adjMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    harmonicOut (G.adjMatrix ℝ) u =
      ∑ v : V, if u = v then 0 else ((G.dist u v : ℝ))⁻¹ := by
  rw [harmonicOut_def, harmonicKOut_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have h0 : (if u = u then (0 : ℝ) else ((G.dist u u : ℝ))⁻¹) = 0 := by simp
  rw [h0, zero_add]; refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
  rw [reciprocalPathLengthMatrix_adjMatrix_eq G le_rfl u v]
  by_cases hr : G.Reachable u v
  · simp [huv, hr]
  · simp [huv, hr, SimpleGraph.dist, G.edist_eq_top_of_not_reachable hr]

/-- Exact bridge between `globalEfficiency (G.adjMatrix ℝ)` and `SimpleGraph.dist`. -/
theorem globalEfficiency_adjMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    globalEfficiency (G.adjMatrix ℝ) =
      (∑ u : V, ∑ v : V, if u = v then 0 else ((G.dist u v : ℝ))⁻¹) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [globalEfficiency_eq_sum_harmonicOut]
  simp_rw [harmonicOut_adjMatrix_eq]

/-- Exact bridge between `hararyIndex (G.adjMatrix ℝ)` and `SimpleGraph.dist`. -/
theorem hararyIndex_adjMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    hararyIndex (G.adjMatrix ℝ) =
      (∑ u : V, ∑ v : V, if u = v then 0 else ((G.dist u v : ℝ))⁻¹) / 2 := by
  rw [hararyIndex_def]; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h := harmonicOut_adjMatrix_eq G u
  rw [harmonicOut_def, harmonicKOut_def] at h
  exact h

end GraphBridges

end Papers.arxiv_2305_07978
