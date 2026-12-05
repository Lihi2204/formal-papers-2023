module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuuho Tanaka, "On the average hitting times
   of Cay($Z_N,\{+1,+2\}$)", arXiv:2304.02526v2, https://arxiv.org/abs/2304.02526v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.Circulant
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Probability.RandomWalk.DigraphWalk
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2304_02526.Jacobsthal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Directed Cayley Graph, Laplacian, and Inverse of $H_N$ (`arXiv:2304.02526`, Theorem 3.1)

Formalization of the directed Cayley graph $\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$ via the
canonical circulant carrier `Digraph.twoArcCirculant N 1 2`
(`PaperLib.Combinatorics.Digraph.Circulant`), its adjacency matrix via `Digraph.adjMatrix`
(`PaperLib.Combinatorics.Digraph.ExpanderMixing`), its out-Laplacian matrix $L$ via
`Digraph.outLaplacianMatrix` (`PaperLib.Probability.RandomWalk.DigraphWalk`), the reduced
transpose matrix $H_N = {}^t L'$, the explicit matrix $S_N$ of Jacobsthal entries, and the
inversion theorem $H_N^{-1} = S_N$.

## Main declarations

* `Papers.«arxiv-2304.02526».cayley12Digraph`: transparent abbreviation for
  `Digraph.twoArcCirculant N 1 2`, isomorphic via `cayley12DigraphIso` to
  `Digraph.cayley (Multiplicative (ZMod N)) {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2}`.
* `Papers.«arxiv-2304.02526».cayley12LeftDigraph`: reversed digraph `(cayley12Digraph N).reverse`
  matching the left-step convention $g = s + h$ ($h = g - s$).
* `Papers.«arxiv-2304.02526».cayley12AdjMatrix`, `cayley12Laplacian`: canonical adjacency matrix
  `(cayley12Digraph N).adjMatrix ℝ` and out-Laplacian `(cayley12Digraph N).outLaplacianMatrix ℝ`
  on $\mathbb{Z}_N$.
* `Papers.«arxiv-2304.02526».HMat`, `SMat`: the $(N - 1) \times (N - 1)$ matrix $H_N$ and its
  explicit candidate inverse $S_N$.
* `Papers.«arxiv-2304.02526».HMat_mul_SMat`, `SMat_mul_HMat`, `HMat_inv_eq_SMat`: proof of
  $H_N S_N = I$, $S_N H_N = I$, and $H_N^{-1} = S_N$ for $N \ge 3$ (and $N \ge 2$ via
  `Digraph.outLaplacianMatrix`).

## Source correspondence

* `main.tex` (`arXiv:2304.02526`, Section 3):
  * Lines 109-111 & 225-226: `cayley12Digraph`, `cayley12LeftDigraph`, `cayley12DigraphIso`.
  * Lines 212-219: `cayley12AdjMatrix`, `cayley12Laplacian`, `cayley12Laplacian_eq_paper`.
  * Lines 220 & 229-233: `submatrixIdx`, `HMat`, `HMat_eq_submatrix_transpose`.
  * Theorem 3.1, `\label{HNinverse}` (lines 242-252): `SMat`, `HMat_mul_SMat`, `SMat_mul_HMat`,
    `HMat_inv_eq_SMat`.

## Formalization Notes

* Line 111 defines an arc $g \to h$ by $g = s h$, whereas lines 225-227 and the entire Section 3
  analysis use $h = g + s$ (`Digraph.cayley` right-step convention); both orientations are
  represented via `cayley12Digraph` and `cayley12LeftDigraph`.
* Lines 214-218 specify $L(i, i) = \deg(i)$, which agrees with `Digraph.outLaplacianMatrix` for
  all $N \ge 3$ (since `cayley12Digraph N` is loopless), whereas at $N = 2$ the self-loop
  $1 + 2 = 1$ gives $\deg(1) = 2$ while `Digraph.outLaplacianMatrix` gives diagonal entry $1$,
  making $H_2 S_2 = I$ hold under `Digraph.outLaplacianMatrix`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_02526

open Matrix
open scoped BigOperators

/-! ### Directed Cayley graph and out-Laplacian -/

/-- The directed Cayley graph on $\mathbb{Z}_N$ with forward generators $\{+1, +2\}$, defined via
the canonical two-arc circulant carrier `Digraph.twoArcCirculant N 1 2`. -/
abbrev cayley12Digraph (N : ℕ) : Digraph (ZMod N) :=
  Digraph.twoArcCirculant N 1 2

/-- Definitional unfolding of `cayley12Digraph`. -/
lemma cayley12Digraph_def (N : ℕ) :
    cayley12Digraph N = ⟨fun i j ↦ j = i + 1 ∨ j = i + 2⟩ := by
  ext i j
  rw [cayley12Digraph, Digraph.twoArcCirculant_adj_iff]
  simp only [Nat.cast_one, Nat.cast_ofNat, sub_eq_iff_eq_add']

/-- Adjacency characterization for `cayley12Digraph`. -/
theorem cayley12Digraph_adj (N : ℕ) (i j : ZMod N) :
    (cayley12Digraph N).Adj i j ↔ j = i + 1 ∨ j = i + 2 := by
  rw [cayley12Digraph, Digraph.twoArcCirculant_adj_iff]
  simp only [Nat.cast_one, Nat.cast_ofNat, sub_eq_iff_eq_add']

/-- The reversed directed Cayley graph on $\mathbb{Z}_N$ corresponding to the left-step
convention $g = s + h$ ($h = g - s$, $s \in \{1, 2\}$). -/
abbrev cayley12LeftDigraph (N : ℕ) : Digraph (ZMod N) :=
  (cayley12Digraph N).reverse

/-- `cayley12LeftDigraph N` is the circulant digraph on $\mathbb{Z}_N$ with step set
$\{-1, -2\}$. -/
theorem cayley12LeftDigraph_eq_circulant (N : ℕ) :
    cayley12LeftDigraph N = Digraph.circulant {(-1 : ZMod N), -2} := by
  rw [cayley12LeftDigraph, cayley12Digraph, Digraph.twoArcCirculant_def,
    Digraph.circulantZMod_def, Digraph.reverse_circulant]
  congr 1
  ext x
  simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff, Nat.cast_one,
    Nat.cast_ofNat, neg_eq_iff_eq_neg]

/-- Canonical digraph isomorphism between `cayley12Digraph N` and
`Digraph.cayley (Multiplicative (ZMod N)) {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2}`,
obtained from `Digraph.circulantIsoCayleyMultiplicative`. -/
def cayley12DigraphIso (N : ℕ) :
    (cayley12Digraph N).Iso
      (Digraph.cayley (Multiplicative (ZMod N))
        {Multiplicative.ofAdd (1 : ZMod N), Multiplicative.ofAdd (2 : ZMod N)}) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' {i j} := by
    have h := (Digraph.circulant_adj_iff_cayley
      ({(1 : ZMod N), (2 : ZMod N)} : Set (ZMod N)) i j).symm
    rw [Set.image_pair] at h
    rw [cayley12Digraph, Digraph.twoArcCirculant_def, Digraph.circulantZMod_def,
      Nat.cast_one, Nat.cast_ofNat]
    exact h

/-- Auxiliary fact: in $\mathbb{Z}_N$ with $N \ge 2$, $(1 : \mathbb{Z}_N) \ne 0$. -/
lemma zmod_one_ne_zero {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  intro h
  rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff] at h
  have hle : N ≤ 1 := Nat.le_of_dvd (by decide) h
  omega

/-- Auxiliary fact: in $\mathbb{Z}_N$ with $N \ge 3$, $(2 : \mathbb{Z}_N) \ne 0$. -/
lemma zmod_two_ne_zero {N : ℕ} (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := by
  intro h
  rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h
  have hle : N ≤ 2 := Nat.le_of_dvd (by decide) h
  omega

/-- In $\mathbb{Z}_N$ with $N \ge 2$, $i + 1 \ne i + 2$ for every $i$. -/
lemma add_one_ne_add_two {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i + 1 ≠ i + 2 := by
  intro h
  apply zmod_one_ne_zero hN
  linear_combination -h

/-- For $N \ge 3$, `cayley12Digraph N` has no self-loops. -/
theorem cayley12Digraph_isLoopless {N : ℕ} (hN : 3 ≤ N) :
    (cayley12Digraph N).IsLoopless :=
  Digraph.isLoopless_twoArcCirculant (by omega) (by omega) (by omega)

/-- The out-neighborhood of any vertex $i \in \mathbb{Z}_N$ in `cayley12Digraph N` is
$\{i + 1, i + 2\}$. -/
theorem cayley12Digraph_outNeighborSet (N : ℕ) (i : ZMod N) :
    (cayley12Digraph N).outNeighborSet i = {i + 1, i + 2} := by
  rw [cayley12Digraph, Digraph.twoArcCirculant_def, Digraph.circulantZMod_def,
    Digraph.outNeighborSet_circulant, Set.image_pair]
  simp only [Nat.cast_one, Nat.cast_ofNat]

/-- For $N \ge 2$, every vertex in `cayley12Digraph N` has out-degree $2$. -/
theorem cayley12Digraph_outDegree {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N) :
    (cayley12Digraph N).outDegree i = 2 := by
  refine Digraph.outDegree_twoArcCirculant ?_ i
  simp only [Nat.cast_one, Nat.cast_ofNat]
  intro h
  exact zmod_one_ne_zero hN (by linear_combination -h)

/-- Real-valued adjacency matrix $A$ of `cayley12Digraph N` via `Digraph.adjMatrix`. -/
noncomputable abbrev cayley12AdjMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  (cayley12Digraph N).adjMatrix ℝ

/-- Definitional unfolding of `cayley12AdjMatrix`. -/
lemma cayley12AdjMatrix_def (N : ℕ) :
    cayley12AdjMatrix N = Matrix.of fun i j ↦ if j = i + 1 ∨ j = i + 2 then 1 else 0 := by
  ext i j
  rw [cayley12AdjMatrix, Digraph.adjMatrix_apply, Matrix.of_apply]
  simp only [cayley12Digraph_adj]

/-- Entry evaluation of `cayley12AdjMatrix`. -/
theorem cayley12AdjMatrix_apply (N : ℕ) (i j : ZMod N) :
    cayley12AdjMatrix N i j = if j = i + 1 ∨ j = i + 2 then 1 else 0 := by
  rw [cayley12AdjMatrix, Digraph.adjMatrix_apply]
  simp only [cayley12Digraph_adj]

/-- For $N \ge 2$, every vertex has weighted out-degree $2$ in `cayley12AdjMatrix N`. -/
theorem cayley12AdjMatrix_outWeight {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N) :
    (cayley12AdjMatrix N).outWeight i = 2 := by
  rw [Matrix.outWeight_def, cayley12AdjMatrix, Digraph.sum_adjMatrix_row,
    cayley12Digraph_outDegree hN i, Nat.cast_ofNat]

/-- The out-Laplacian $L$ of $\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$ via
`Digraph.outLaplacianMatrix`. -/
noncomputable abbrev cayley12Laplacian (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ :=
  (cayley12Digraph N).outLaplacianMatrix ℝ

/-- Definitional unfolding of `cayley12Laplacian`. -/
lemma cayley12Laplacian_def (N : ℕ) [NeZero N] :
    cayley12Laplacian N = (cayley12AdjMatrix N).outLaplacian :=
  Digraph.outLaplacianMatrix_def (cayley12Digraph N) ℝ

/-- For $N \ge 3$, `cayley12Laplacian N` agrees entrywise with the paper's piecewise Laplacian
definition $L(i, j)$ (where an arc $i \to j$ holds iff $j = i + 1 \lor j = i + 2$). -/
theorem cayley12Laplacian_eq_paper {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i j : ZMod N) :
    cayley12Laplacian N i j =
      if i = j then ((cayley12Digraph N).outDegree i : ℝ)
      else if j = i + 1 ∨ j = i + 2 then -1 else 0 := by
  rw [cayley12Laplacian,
    Digraph.outLaplacianMatrix_eq_piecewise_of_isLoopless (cayley12Digraph_isLoopless hN) ℝ i j]
  simp only [cayley12Digraph_adj]

/-! ### Principal submatrix $L'$, $H_N = {}^t L'$, and candidate inverse $S_N$ -/

/-- Canonical embedding of $\{0, \dots, N - 2\}$ into $\mathbb{Z}_N \setminus \{0\}$ via
$i \mapsto (i + 1) \pmod N$. -/
def submatrixIdx (N : ℕ) (i : Fin (N - 1)) : ZMod N := ((i.val + 1 : ℕ) : ZMod N)

/-- Definitional unfolding of `submatrixIdx`. -/
lemma submatrixIdx_def (N : ℕ) (i : Fin (N - 1)) :
    submatrixIdx N i = ((i.val + 1 : ℕ) : ZMod N) := by rfl

/-- Evaluation of `submatrixIdx`. -/
@[simp, grind =]
theorem submatrixIdx_apply (N : ℕ) (i : Fin (N - 1)) :
    submatrixIdx N i = ((i.val + 1 : ℕ) : ZMod N) := by rfl

/-- In `ZMod N` with `N ≥ 2`, `submatrixIdx N i` has `.val = i.val + 1`. -/
theorem val_submatrixIdx {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1)) :
    (submatrixIdx N i).val = i.val + 1 := by
  have hi : i.val + 1 < N := by omega
  have : NeZero N := ⟨by omega⟩
  rw [submatrixIdx_apply, ZMod.val_natCast_of_lt hi]

/-- Injectivity of `submatrixIdx N` for $N \ge 2$. -/
theorem submatrixIdx_injective {N : ℕ} (hN : 2 ≤ N) : Function.Injective (submatrixIdx N) := by
  intro i j hij
  have hv := congrArg ZMod.val hij
  rw [val_submatrixIdx hN i, val_submatrixIdx hN j] at hv
  exact Fin.ext (by omega)

/-- `submatrixIdx N i` is never `0` in `ZMod N` for $N \ge 2$. -/
theorem submatrixIdx_ne_zero {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1)) :
    submatrixIdx N i ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have : NeZero N := ⟨by omega⟩
  rw [val_submatrixIdx hN i, ZMod.val_zero] at hv
  omega

/-- The $(N - 1) \times (N - 1)$ matrix $H_N = {}^t L'$ obtained from `cayley12Laplacian N` by
deleting row and column $0$ and transposing. -/
noncomputable def HMat (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  if hN : N = 0 then 0
  else (@cayley12Laplacian N ⟨hN⟩).submatrix (submatrixIdx N) (submatrixIdx N) |>.transpose

/-- Definitional identification $H_N = {}^t L'$ whenever `[NeZero N]`. -/
theorem HMat_eq_submatrix_transpose {N : ℕ} [NeZero N] :
    HMat N = ((cayley12Laplacian N).submatrix (submatrixIdx N) (submatrixIdx N))ᵀ := by
  have hne : N ≠ 0 := NeZero.ne N
  change (if h : N = 0 then 0
    else (@cayley12Laplacian N ⟨h⟩).submatrix (submatrixIdx N) (submatrixIdx N) |>.transpose) = _
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- Entry evaluation of `HMat N` when `[NeZero N]`. -/
theorem HMat_apply {N : ℕ} [NeZero N] (i j : Fin (N - 1)) :
    HMat N i j = cayley12Laplacian N (submatrixIdx N j) (submatrixIdx N i) := by
  rw [HMat_eq_submatrix_transpose, transpose_apply, submatrix_apply]

/-- Explicit matrix-vector action $(H_N \vec{x})_i$ for all $N \ge 2$. -/
theorem HMat_mulVec_apply {N : ℕ} (hN : 2 ≤ N) (x : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    (HMat N *ᵥ x) i =
      2 * x i
        - (if i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩)
        - (if i.val = 0 then x ⟨N - 2, by omega⟩
           else if i.val = 1 then 0
           else x ⟨i.val - 2, by omega⟩) := by
  have hN0 : NeZero N := ⟨by omega⟩
  rw [mulVec, dotProduct]
  have hentry : ∀ j : Fin (N - 1),
      HMat N i j * x j =
        (if j = i then 2 * x i else 0)
        - (if submatrixIdx N j = submatrixIdx N i - 1 then x j else 0)
        - (if submatrixIdx N j = submatrixIdx N i - 2 then x j else 0) := by
    intro j
    rw [HMat_apply, cayley12Laplacian_def, Matrix.outLaplacian_apply,
      cayley12AdjMatrix_outWeight hN, cayley12AdjMatrix_apply]
    have hdisj : ¬ (submatrixIdx N j = submatrixIdx N i - 1 ∧
        submatrixIdx N j = submatrixIdx N i - 2) := by
      rintro ⟨h1, h2⟩
      apply zmod_one_ne_zero hN
      linear_combination h2 - h1
    have h_or : (submatrixIdx N i = submatrixIdx N j + 1 ∨
        submatrixIdx N i = submatrixIdx N j + 2) ↔
        (submatrixIdx N j = submatrixIdx N i - 1 ∨
          submatrixIdx N j = submatrixIdx N i - 2) := by
      constructor <;> rintro (h | h)
      · left; linear_combination -h
      · right; linear_combination -h
      · left; linear_combination -h
      · right; linear_combination -h
    have heq : (submatrixIdx N j = submatrixIdx N i) ↔ j = i :=
      (submatrixIdx_injective hN).eq_iff
    simp only [heq, h_or]
    have hji_term : (if j = i then (2 : ℝ) else 0) * x j = if j = i then 2 * x i else 0 := by
      by_cases hji : j = i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h,
          ite_eq_left_iff.mpr fun h ↦ absurd hji h, hji]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji, zero_mul]
    have hsub_term :
        (if submatrixIdx N j = submatrixIdx N i - 1 ∨
            submatrixIdx N j = submatrixIdx N i - 2 then (1 : ℝ) else 0) * x j =
          (if submatrixIdx N j = submatrixIdx N i - 1 then x j else 0) +
            (if submatrixIdx N j = submatrixIdx N i - 2 then x j else 0) := by
      by_cases h1 : submatrixIdx N j = submatrixIdx N i - 1
      · have h2 : submatrixIdx N j ≠ submatrixIdx N i - 2 := fun h2 ↦ hdisj ⟨h1, h2⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        ring
      · by_cases h2 : submatrixIdx N j = submatrixIdx N i - 2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          ring
        · have h12 : ¬ (submatrixIdx N j = submatrixIdx N i - 1 ∨
              submatrixIdx N j = submatrixIdx N i - 2) := fun h ↦ h.elim h1 h2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12,
            ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          ring
    rw [sub_mul, hji_term, hsub_term]
    ring
  simp_rw [hentry, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  congr 1
  · congr 1
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right_iff]
      intro hj
      exfalso
      have h0 : submatrixIdx N j = 0 := by
        rw [hj, submatrixIdx_apply, hi0, zero_add, Nat.cast_one, sub_self]
      exact submatrixIdx_ne_zero hN j h0
    · simp only [hi0, ↓reduceIte]
      have hk : submatrixIdx N ⟨i.val - 1, by omega⟩ = submatrixIdx N i - 1 := by
        simp only [submatrixIdx_apply]
        have h : i.val - 1 + 1 = i.val := by omega
        rw [h]
        push_cast
        ring
      rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      · intro j _ hjne
        rw [ite_eq_right_iff]
        intro hj
        exact absurd ((submatrixIdx_injective hN) (hj.trans hk.symm)) hjne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      have hk : submatrixIdx N ⟨N - 2, by omega⟩ = submatrixIdx N i - 2 := by
        simp only [submatrixIdx_apply, hi0, zero_add, Nat.cast_one]
        have h : N - 2 + 1 = N - 1 := by omega
        rw [h, Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self, zero_sub]
        ring
      rw [Finset.sum_eq_single ⟨N - 2, by omega⟩]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      · intro j _ hjne
        rw [ite_eq_right_iff]
        intro hj
        exact absurd ((submatrixIdx_injective hN) (hj.trans hk.symm)) hjne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hi0, ↓reduceIte]
      by_cases hi1 : i.val = 1
      · simp only [hi1, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right_iff]
        intro hj
        exfalso
        have h0 : submatrixIdx N j = 0 := by
          rw [hj, submatrixIdx_apply, hi1]
          norm_num
        exact submatrixIdx_ne_zero hN j h0
      · simp only [hi1, ↓reduceIte]
        have hk : submatrixIdx N ⟨i.val - 2, by omega⟩ = submatrixIdx N i - 2 := by
          simp only [submatrixIdx_apply]
          have h : i.val - 2 + 1 = i.val - 1 := by omega
          rw [h, Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_add, Nat.cast_one]
          ring
        rw [Finset.sum_eq_single ⟨i.val - 2, by omega⟩]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        · intro j _ hjne
          rw [ite_eq_right_iff]
          intro hj
          exact absurd ((submatrixIdx_injective hN) (hj.trans hk.symm)) hjne
        · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The explicit $(N - 1) \times (N - 1)$ matrix $S_N$ of Jacobsthal entries (using 1-based
indices $i_1 = i + 1$ and $j_1 = j + 1$). -/
noncomputable def SMat (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    let i1 := i.val + 1
    let j1 := j.val + 1
    if j1 = i1 + 1 then
      (jacobsthal i1 : ℝ) * (jacobsthal (N - i1 - 1) : ℝ) / (jacobsthal N : ℝ)
    else if i1 = N - 1 ∧ j1 = 1 then
      (jacobsthal (N - 1) : ℝ) / (jacobsthal N : ℝ)
    else if j1 < i1 + 1 then
      ((jacobsthal (i1 - j1 + 1) : ℝ) *
          ((jacobsthal (N - i1 + j1 - 2) : ℝ) + (jacobsthal (N - i1 + j1 - 1) : ℝ)) -
        (-1 : ℝ) ^ (i1 + j1) * (jacobsthal (j1 - 1) : ℝ) * (jacobsthal (N - i1 - 1) : ℝ)) /
        (jacobsthal N : ℝ)
    else
      ((jacobsthal i1 : ℝ) * (jacobsthal (N - j1) : ℝ) *
        ((jacobsthal (j1 - i1 - 1) : ℝ) + (jacobsthal (j1 - i1) : ℝ))) / (jacobsthal N : ℝ)

/-- Definitional unfolding of `SMat`. -/
lemma SMat_def (N : ℕ) :
    SMat N = Matrix.of fun i j ↦
      let i1 := i.val + 1
      let j1 := j.val + 1
      if j1 = i1 + 1 then
        (jacobsthal i1 : ℝ) * (jacobsthal (N - i1 - 1) : ℝ) / (jacobsthal N : ℝ)
      else if i1 = N - 1 ∧ j1 = 1 then
        (jacobsthal (N - 1) : ℝ) / (jacobsthal N : ℝ)
      else if j1 < i1 + 1 then
        ((jacobsthal (i1 - j1 + 1) : ℝ) *
            ((jacobsthal (N - i1 + j1 - 2) : ℝ) + (jacobsthal (N - i1 + j1 - 1) : ℝ)) -
          (-1 : ℝ) ^ (i1 + j1) * (jacobsthal (j1 - 1) : ℝ) * (jacobsthal (N - i1 - 1) : ℝ)) /
          (jacobsthal N : ℝ)
      else
        ((jacobsthal i1 : ℝ) * (jacobsthal (N - j1) : ℝ) *
          ((jacobsthal (j1 - i1 - 1) : ℝ) + (jacobsthal (j1 - i1) : ℝ))) /
          (jacobsthal N : ℝ) := by rfl

/-- Entry evaluation of `SMat`. -/
theorem SMat_apply (N : ℕ) (i j : Fin (N - 1)) :
    SMat N i j =
      let i1 := i.val + 1
      let j1 := j.val + 1
      if j1 = i1 + 1 then
        (jacobsthal i1 : ℝ) * (jacobsthal (N - i1 - 1) : ℝ) / (jacobsthal N : ℝ)
      else if i1 = N - 1 ∧ j1 = 1 then
        (jacobsthal (N - 1) : ℝ) / (jacobsthal N : ℝ)
      else if j1 < i1 + 1 then
        ((jacobsthal (i1 - j1 + 1) : ℝ) *
            ((jacobsthal (N - i1 + j1 - 2) : ℝ) + (jacobsthal (N - i1 + j1 - 1) : ℝ)) -
          (-1 : ℝ) ^ (i1 + j1) * (jacobsthal (j1 - 1) : ℝ) * (jacobsthal (N - i1 - 1) : ℝ)) /
          (jacobsthal N : ℝ)
      else
        ((jacobsthal i1 : ℝ) * (jacobsthal (N - j1) : ℝ) *
          ((jacobsthal (j1 - i1 - 1) : ℝ) + (jacobsthal (j1 - i1) : ℝ))) /
          (jacobsthal N : ℝ) := by rfl

/-- Simplified two-branch representation of `SMat N i j` for $N \ge 2$. -/
theorem SMat_eq_twoCases {N : ℕ} (hN : 2 ≤ N) (i j : Fin (N - 1)) :
    SMat N i j =
      let i1 := i.val + 1
      let j1 := j.val + 1
      if j1 ≤ i1 then
        ((jacobsthal (i1 - j1 + 1) : ℝ) * (2 : ℝ) ^ (N - i1 + j1 - 2) -
          (-1 : ℝ) ^ (i1 + j1) * (jacobsthal (j1 - 1) : ℝ) * (jacobsthal (N - i1 - 1) : ℝ)) /
          (jacobsthal N : ℝ)
      else
        ((jacobsthal i1 : ℝ) * (jacobsthal (N - j1) : ℝ) * (2 : ℝ) ^ (j1 - i1 - 1)) /
          (jacobsthal N : ℝ) := by
  rw [SMat_apply]
  dsimp only
  have hi_lt : i.val + 1 ≤ N - 1 := by omega
  have hj_lt : j.val + 1 ≤ N - 1 := by omega
  by_cases hj_le : j.val + 1 ≤ i.val + 1
  · have hne1 : j.val + 1 ≠ i.val + 1 + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_le h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
    by_cases hcor : i.val + 1 = N - 1 ∧ j.val + 1 = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcor h]
      rcases hcor with ⟨hiN, hj1⟩
      have he1 : i.val + 1 - (j.val + 1) + 1 = N - 1 := by omega
      have he2 : N - (i.val + 1) + (j.val + 1) - 2 = 0 := by omega
      have he3 : N - (i.val + 1) - 1 = 0 := by omega
      rw [he1, he2, he3, hj1]
      simp
    · have hlt1 : j.val + 1 < i.val + 1 + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcor,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
      have hpow := jacobsthal_add_one_add_ring (R := ℝ) (N - (i.val + 1) + (j.val + 1) - 2)
      have he : N - (i.val + 1) + (j.val + 1) - 2 + 1 =
          N - (i.val + 1) + (j.val + 1) - 1 := by omega
      rw [he] at hpow
      rw [add_comm (jacobsthal (N - (i.val + 1) + (j.val + 1) - 2) : ℝ), hpow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_le]
    by_cases hsucc : j.val + 1 = i.val + 1 + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsucc h, hsucc,
        show i.val + 1 + 1 - (i.val + 1) - 1 = 0 by omega, pow_zero, mul_one, Nat.sub_sub]
    · have hlt1 : ¬ j.val + 1 < i.val + 1 + 1 := by omega
      have hne_cor : ¬ (i.val + 1 = N - 1 ∧ j.val + 1 = 1) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsucc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne_cor,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt1]
      have hpow := jacobsthal_add_one_add_ring (R := ℝ) (j.val + 1 - (i.val + 1) - 1)
      have he : j.val + 1 - (i.val + 1) - 1 + 1 = j.val + 1 - (i.val + 1) := by omega
      rw [he] at hpow
      rw [add_comm (jacobsthal (j.val + 1 - (i.val + 1) - 1) : ℝ), hpow]

/-! ### Proof of $H_N S_N = I$, $S_N H_N = I$, and $H_N^{-1} = S_N$ -/

private lemma SMat_le_eval {N : ℕ} (hN : 2 ≤ N) {i j : Fin (N - 1)} (hji : j.val ≤ i.val) :
    SMat N i j =
      ((jacobsthal (i.val - j.val + 1) : ℝ) * (2 : ℝ) ^ (N - i.val + j.val - 2) -
        (-1 : ℝ) ^ (i.val + j.val + 2) *
          (jacobsthal j.val : ℝ) * (jacobsthal (N - i.val - 2) : ℝ)) /
        (jacobsthal N : ℝ) := by
  rw [SMat_eq_twoCases hN]
  have hle1 : j.val + 1 ≤ i.val + 1 := by omega
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hle1 h]
  have h1 : i.val + 1 - (j.val + 1) + 1 = i.val - j.val + 1 := by omega
  have h2 : N - (i.val + 1) + (j.val + 1) - 2 = N - i.val + j.val - 2 := by omega
  have h3 : i.val + 1 + (j.val + 1) = i.val + j.val + 2 := by omega
  have h4 : j.val + 1 - 1 = j.val := by omega
  have h5 : N - (i.val + 1) - 1 = N - i.val - 2 := by omega
  rw [h1, h2, h3, h4, h5]

private lemma SMat_gt_eval {N : ℕ} (hN : 2 ≤ N) {i j : Fin (N - 1)} (hij : i.val < j.val) :
    SMat N i j =
      ((jacobsthal (i.val + 1) : ℝ) * (jacobsthal (N - j.val - 1) : ℝ) *
        (2 : ℝ) ^ (j.val - i.val - 1)) / (jacobsthal N : ℝ) := by
  rw [SMat_eq_twoCases hN]
  have hle1 : ¬ j.val + 1 ≤ i.val + 1 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle1]
  have h1 : N - (j.val + 1) = N - j.val - 1 := by omega
  have h2 : j.val + 1 - (i.val + 1) - 1 = j.val - i.val - 1 := by omega
  rw [h1, h2]

private lemma two_pow_succ_sub {a : ℕ} (ha : 1 ≤ a) :
    (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel, pow_succ']

private lemma two_pow_add_two_sub {a : ℕ} (ha : 2 ≤ a) :
    (2 : ℝ) ^ a = 4 * (2 : ℝ) ^ (a - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel, pow_add]
  ring

/-- Core inverse identity $H_N S_N = I$ for all $N \ge 2$ (using `Matrix.outLaplacian`). -/
theorem HMat_mul_SMat_of_two_le {N : ℕ} (hN : 2 ≤ N) : HMat N * SMat N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (HMat N *ᵥ (fun k ↦ SMat N k j)) i = if i = j then 1 else 0
  rw [HMat_mulVec_apply hN]
  have hJN : (jacobsthal N : ℝ) ≠ 0 := by
    exact_mod_cast (jacobsthal_pos (by omega : 1 ≤ N)).ne'
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte, sub_zero]
    by_cases hj0 : j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      rw [SMat_le_eval hN (by omega), SMat_le_eval hN (by dsimp; omega)]
      dsimp only
      rw [hi0, hj0]
      have h_sub : N - 2 - 0 + 1 = N - 1 := by omega
      have h_exp1 : N - 0 + 0 - 2 = N - 2 := by omega
      have h_exp2 : N - (N - 2) + 0 - 2 = 0 := by omega
      have h_n2 : N - (N - 2) - 2 = 0 := by omega
      have h_n0 : N - 0 - 2 = N - 2 := by omega
      rw [h_sub, h_exp1, h_exp2, h_n2, h_n0, Nat.sub_zero, zero_add]
      simp only [jacobsthal_zero, jacobsthal_one, Nat.cast_zero, Nat.cast_one, pow_zero,
        mul_zero, zero_mul, sub_zero, mul_one, one_mul]
      have hpow := jacobsthal_add_one_add_ring (R := ℝ) (N - 1)
      rw [show N - 1 + 1 = N by omega] at hpow
      have hpow2 : (2 : ℝ) ^ (N - 1) = 2 * (2 : ℝ) ^ (N - 2) :=
        two_pow_succ_sub (by omega : 1 ≤ N - 1)
      field_simp [hJN]
      rw [← hpow2, ← hpow]
      ring
    · have hij : i ≠ j := fun h ↦ hj0 (by rw [← h, hi0])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      rw [SMat_gt_eval hN (by omega), SMat_le_eval hN (by dsimp; omega)]
      dsimp only
      rw [hi0]
      have h1 : N - (N - 2) + j.val - 2 = j.val := by omega
      have h2 : N - (N - 2) - 2 = 0 := by omega
      have h3 : j.val - 0 - 1 = j.val - 1 := by omega
      have h4 : N - 2 - j.val + 1 = N - j.val - 1 := by omega
      rw [h1, h2, h3, h4]
      simp only [zero_add, jacobsthal_one, jacobsthal_zero, Nat.cast_one, Nat.cast_zero,
        one_mul, mul_zero, sub_zero]
      have hpow : (2 : ℝ) ^ j.val = 2 * (2 : ℝ) ^ (j.val - 1) :=
        two_pow_succ_sub (by omega : 1 ≤ j.val)
      field_simp [hJN]
      rw [hpow]
      ring
  · simp only [hi0, ↓reduceIte]
    by_cases hi1 : i.val = 1
    · simp only [hi1, ↓reduceIte, sub_zero]
      by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h ↦ by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        rw [SMat_le_eval hN (by omega), SMat_le_eval hN (by dsimp; omega)]
        dsimp only
        rw [hi1, hj0]
        simp only [Nat.sub_zero, Nat.add_zero, jacobsthal_zero, Nat.cast_zero, mul_zero,
          zero_mul, sub_zero]
        have he1 : N - 1 - 2 = N - 3 := by omega
        have he2 : N - (1 - 1) - 2 = N - 2 := by omega
        rw [he1, he2, show 1 - 0 + 1 = 2 by omega, show 1 - 1 - 0 + 1 = 1 by omega,
          jacobsthal_two, jacobsthal_one, Nat.cast_one, one_mul]
        have hpow : (2 : ℝ) ^ (N - 2) = 2 * (2 : ℝ) ^ (N - 3) :=
          two_pow_succ_sub (by omega : 1 ≤ N - 2)
        field_simp [hJN]
        rw [hpow]
        ring
      · by_cases hj1 : j.val = 1
        · have hij : i = j := Fin.ext (by omega)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
          rw [SMat_le_eval hN (by omega), SMat_gt_eval hN (by dsimp; omega)]
          dsimp only
          rw [hi1, hj1]
          simp only [Nat.sub_self, zero_add, jacobsthal_one, Nat.cast_one, one_mul]
          have he1 : N - 1 + 1 - 2 = N - 2 := by omega
          have he2 : N - 1 - 2 = N - 3 := by omega
          have he3 : N - 1 - 1 = N - 2 := by omega
          rw [he1, he2, he3, mul_one,
            show (1 + 1 + 2 : ℕ) = 2 * 2 by omega, pow_mul]
          norm_num
          have hpow1 := jacobsthal_add_one_add_ring (R := ℝ) (N - 1)
          rw [show N - 1 + 1 = N by omega] at hpow1
          have hrec := jacobsthal_add_two (N - 3)
          rw [show N - 3 + 2 = N - 1 by omega, show N - 3 + 1 = N - 2 by omega] at hrec
          have hrecR : (jacobsthal (N - 1) : ℝ) =
              (jacobsthal (N - 2) : ℝ) + 2 * (jacobsthal (N - 3) : ℝ) := by
            simp [hrec]
          have hpow2 : (2 : ℝ) ^ (N - 1) = 2 * (2 : ℝ) ^ (N - 2) :=
            two_pow_succ_sub (by omega : 1 ≤ N - 1)
          field_simp [hJN]
          rw [mul_sub, ← hpow2, ← hpow1, hrecR]
          ring
        · have hij : i ≠ j := fun h ↦ by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          rw [SMat_gt_eval hN (by omega), SMat_gt_eval hN (by dsimp; omega)]
          dsimp only
          rw [hi1, show (1 + 1 : ℕ) = 2 by omega, show (1 - 1 + 1 : ℕ) = 1 by omega,
            jacobsthal_one, jacobsthal_two, Nat.cast_one, one_mul]
          have hpow : (2 : ℝ) ^ (j.val - (1 - 1) - 1) = 2 * (2 : ℝ) ^ (j.val - 1 - 1) := by
            have ha : j.val - (1 - 1) - 1 = j.val - 1 := by omega
            rw [ha]
            exact two_pow_succ_sub (by omega : 1 ≤ j.val - 1)
          field_simp [hJN]
          rw [hpow]
          ring
    · simp only [hi1, ↓reduceIte]
      rcases lt_trichotomy i.val j.val with hij | heq | hji
      · have hne : i ≠ j := Fin.ext_iff.not.mpr (by omega)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        rw [SMat_gt_eval hN hij, SMat_gt_eval hN (by dsimp; omega),
          SMat_gt_eval hN (by dsimp; omega)]
        dsimp only
        have hrec := jacobsthal_add_two (i.val - 1)
        rw [show i.val - 1 + 2 = i.val + 1 by omega,
          show i.val - 1 + 1 = i.val by omega] at hrec
        have hrecR : (jacobsthal (i.val + 1) : ℝ) =
            (jacobsthal i.val : ℝ) + 2 * (jacobsthal (i.val - 1) : ℝ) := by
          simp [hrec]
        have hp1 : (2 : ℝ) ^ (j.val - (i.val - 1) - 1) =
            2 * (2 : ℝ) ^ (j.val - i.val - 1) := by
          rw [show j.val - (i.val - 1) - 1 = (j.val - i.val - 1) + 1 by omega, pow_succ']
        have hp2 : (2 : ℝ) ^ (j.val - (i.val - 2) - 1) =
            4 * (2 : ℝ) ^ (j.val - i.val - 1) := by
          rw [show j.val - (i.val - 2) - 1 = (j.val - i.val - 1) + 2 by omega, pow_add]
          ring
        rw [show i.val - 1 + 1 = i.val by omega, show i.val - 2 + 1 = i.val - 1 by omega,
          hp1, hp2, hrecR]
        field_simp [hJN]
        ring
      · have hij : i = j := Fin.ext heq
        subst hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [SMat_le_eval hN (le_refl _), SMat_gt_eval hN (by dsimp; omega),
          SMat_gt_eval hN (by dsimp; omega)]
        dsimp only
        have hpow1 := jacobsthal_add_one_add_ring (R := ℝ) (N - 1)
        rw [show N - 1 + 1 = N by omega] at hpow1
        have hsplit := jacobsthal_split_ring (R := ℝ) (j := i.val) (n := N) (by omega) (by omega)
        have hsgn : (-1 : ℝ) ^ (i.val + i.val + 2) = 1 := by
          rw [show i.val + i.val + 2 = 2 * (i.val + 1) by omega, pow_mul]
          norm_num
        have hpow2 : (2 : ℝ) ^ (i.val - (i.val - 1) - 1) = 1 := by
          rw [show i.val - (i.val - 1) - 1 = 0 by omega, pow_zero]
        have hpow3 : (2 : ℝ) ^ (i.val - (i.val - 2) - 1) = 2 := by
          rw [show i.val - (i.val - 2) - 1 = 1 by omega, pow_one]
        have hpow4 : (2 : ℝ) ^ (N - i.val + i.val - 2) = (2 : ℝ) ^ (N - 2) := by
          rw [show N - i.val + i.val - 2 = N - 2 by omega]
        have hpowN : (2 : ℝ) ^ (N - 1) = 2 * (2 : ℝ) ^ (N - 2) :=
          two_pow_succ_sub (by omega : 1 ≤ N - 1)
        have hrec := jacobsthal_add_two (N - i.val - 2)
        rw [show N - i.val - 2 + 2 = N - i.val by omega,
          show N - i.val - 2 + 1 = N - i.val - 1 by omega] at hrec
        have hrecR : (jacobsthal (N - i.val) : ℝ) =
            (jacobsthal (N - i.val - 1) : ℝ) + 2 * (jacobsthal (N - i.val - 2) : ℝ) := by
          simp [hrec]
        rw [Nat.sub_self, zero_add, jacobsthal_one, Nat.cast_one, one_mul, hpow4, hsgn, one_mul,
          show i.val - 1 + 1 = i.val by omega, show i.val - 2 + 1 = i.val - 1 by omega,
          hpow2, hpow3, mul_one]
        field_simp [hJN]
        rw [mul_sub, ← hpowN, ← hpow1, hsplit, hrecR]
        ring
      · have hne : i ≠ j := Fin.ext_iff.not.mpr (by omega)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        rw [SMat_le_eval hN (by omega), SMat_le_eval hN (by dsimp; omega)]
        dsimp only
        by_cases hij1 : i.val = j.val + 1
        · rw [SMat_gt_eval hN (by dsimp; omega)]
          dsimp only
          have hs2 : (-1 : ℝ) ^ (i.val + j.val + 2) = -1 := by
            rw [hij1, show j.val + 1 + j.val + 2 = 2 * (j.val + 1) + 1 by omega, pow_succ,
              pow_mul]
            norm_num
          have hs3 : (-1 : ℝ) ^ ((i.val - 1) + j.val + 2) = 1 := by
            rw [hij1, show j.val + 1 - 1 + j.val + 2 = 2 * (j.val + 1) by omega, pow_mul]
            norm_num
          have hpow1 : (2 : ℝ) ^ (N - i.val + j.val - 2) = (2 : ℝ) ^ (N - 3) := by
            rw [show N - i.val + j.val - 2 = N - 3 by omega]
          have hpow2 : (2 : ℝ) ^ (N - (i.val - 1) + j.val - 2) = (2 : ℝ) ^ (N - 2) := by
            rw [show N - (i.val - 1) + j.val - 2 = N - 2 by omega]
          have hpow2' : (2 : ℝ) ^ (N - 2) = 2 * (2 : ℝ) ^ (N - 3) :=
            two_pow_succ_sub (by omega : 1 ≤ N - 2)
          have hpow3 : (2 : ℝ) ^ (j.val - (i.val - 2) - 1) = 1 := by
            rw [show j.val - (i.val - 2) - 1 = 0 by omega, pow_zero]
          have hrec := jacobsthal_add_two (N - i.val - 2)
          rw [show N - i.val - 2 + 2 = N - i.val by omega,
            show N - i.val - 2 + 1 = N - i.val - 1 by omega] at hrec
          have hrecR : (jacobsthal (N - i.val) : ℝ) =
              (jacobsthal (N - i.val - 1) : ℝ) + 2 * (jacobsthal (N - i.val - 2) : ℝ) := by
            simp [hrec]
          rw [hpow1, hpow2, hpow3, hs2, hs3, hpow2',
            show N - (i.val - 1) - 2 = N - i.val - 1 by omega,
            show i.val - j.val + 1 = 2 by omega, show i.val - 1 - j.val + 1 = 1 by omega,
            show i.val - 2 + 1 = i.val - 1 by omega, show i.val - 1 = j.val by omega,
            show N - j.val - 1 = N - i.val by omega,
            jacobsthal_two, jacobsthal_one, Nat.cast_one, one_mul]
          field_simp [hJN]
          linear_combination -(jacobsthal j.val : ℝ) * hrecR
        · rw [SMat_le_eval hN (by dsimp; omega)]
          dsimp only
          have hp1 : (2 : ℝ) ^ (N - (i.val - 1) + j.val - 2) =
              2 * (2 : ℝ) ^ (N - i.val + j.val - 2) := by
            rw [show N - (i.val - 1) + j.val - 2 = (N - i.val + j.val - 2) + 1 by omega,
              pow_succ']
          have hp2 : (2 : ℝ) ^ (N - (i.val - 2) + j.val - 2) =
              4 * (2 : ℝ) ^ (N - i.val + j.val - 2) := by
            rw [show N - (i.val - 2) + j.val - 2 = (N - i.val + j.val - 2) + 2 by omega, pow_add]
            ring
          have hs1 : (-1 : ℝ) ^ ((i.val - 1) + j.val + 2) =
              -((-1 : ℝ) ^ (i.val + j.val + 2)) := by
            rw [show i.val + j.val + 2 = ((i.val - 1) + j.val + 2) + 1 by omega, pow_succ]
            ring
          have hs2 : (-1 : ℝ) ^ ((i.val - 2) + j.val + 2) =
              (-1 : ℝ) ^ (i.val + j.val + 2) := by
            rw [show i.val + j.val + 2 = ((i.val - 2) + j.val + 2) + 2 by omega, pow_add]
            ring
          have hrec1 := jacobsthal_add_two (i.val - j.val - 1)
          rw [show i.val - j.val - 1 + 2 = i.val - j.val + 1 by omega,
            show i.val - j.val - 1 + 1 = i.val - j.val by omega] at hrec1
          have hrec1R : (jacobsthal (i.val - j.val + 1) : ℝ) =
              (jacobsthal (i.val - j.val) : ℝ) +
                2 * (jacobsthal (i.val - j.val - 1) : ℝ) := by
            simp [hrec1]
          have hrec2 := jacobsthal_add_two (N - i.val - 2)
          rw [show N - i.val - 2 + 2 = N - i.val by omega,
            show N - i.val - 2 + 1 = N - i.val - 1 by omega] at hrec2
          have hrec2R : (jacobsthal (N - i.val) : ℝ) =
              (jacobsthal (N - i.val - 1) : ℝ) + 2 * (jacobsthal (N - i.val - 2) : ℝ) := by
            simp [hrec2]
          rw [show i.val - 1 - j.val + 1 = i.val - j.val by omega,
            show i.val - 2 - j.val + 1 = i.val - j.val - 1 by omega,
            show N - (i.val - 1) - 2 = N - i.val - 1 by omega,
            show N - (i.val - 2) - 2 = N - i.val by omega,
            hp1, hp2, hs1, hs2, hrec1R, hrec2R]
          field_simp [hJN]
          ring

/-- Right-inverse relation $H_N S_N = I_{N-1}$ for all $N \ge 3$. -/
theorem HMat_mul_SMat {N : ℕ} (hN : 3 ≤ N) : HMat N * SMat N = 1 :=
  HMat_mul_SMat_of_two_le (by omega)

/-- Two-sided inverse relation $S_N H_N = I_{N-1}$ for all $N \ge 2$. -/
theorem SMat_mul_HMat_of_two_le {N : ℕ} (hN : 2 ≤ N) : SMat N * HMat N = 1 :=
  _root_.mul_eq_one_comm.2 (HMat_mul_SMat_of_two_le hN)

/-- Two-sided inverse relation $S_N H_N = I_{N-1}$ for all $N \ge 3$. -/
theorem SMat_mul_HMat {N : ℕ} (hN : 3 ≤ N) : SMat N * HMat N = 1 :=
  SMat_mul_HMat_of_two_le (by omega)

/-- Matrix inverse identity $H_N^{-1} = S_N$ for all $N \ge 3$. -/
theorem HMat_inv_eq_SMat {N : ℕ} (hN : 3 ≤ N) : (HMat N)⁻¹ = SMat N :=
  Matrix.inv_eq_right_inv (HMat_mul_SMat hN)

/-- Matrix inverse identity $H_N^{-1} = S_N$ for all $N \ge 2$ using `Matrix.outLaplacian`. -/
theorem HMat_inv_eq_SMat_of_two_le {N : ℕ} (hN : 2 ≤ N) : (HMat N)⁻¹ = SMat N :=
  Matrix.inv_eq_right_inv (HMat_mul_SMat_of_two_le hN)

end Papers.arxiv_2304_02526
