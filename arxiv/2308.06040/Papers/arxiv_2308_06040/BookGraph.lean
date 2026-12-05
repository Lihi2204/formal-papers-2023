module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SquareBook
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2308_06040.Defs

import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Papers.arxiv_2308_06040.KroneckerSpectrum

/-!
# Line-Graph Laplacian Spectrum and Algebraic Connectivity of the Book Graph

This module formalizes the book-graph results from Section 3 of `arXiv:2308.06040` by
Shivani Chauhan and A. Satyanarayana Reddy (`main.tex`,
lines 943--1038) on the canonical quadrangular book graph `SimpleGraph.squareBookGraph k`:

- **Davis block determinant**: `det_fromBlocks_symm_eq` proving
  $\det \begin{bmatrix} A & B \\ B & A \end{bmatrix} = \det(A + B)\det(A - B)$ over any
  commutative ring (`main.tex:1029-1032`, Davis 2013).
- **Edge labeling and Laplacian block form (`ex:book`)**: `BookEdgeIndex`, `bookEdgeEquiv`,
  `bookLineGraph`, `bookLineGraphIso`, `reindex_lapMatrix_lineGraph_bookGraph`, and the
  explicit $k = 3$ witness `bookGraph_three_example` (`main.tex:950-992`).
- **Characteristic polynomial and algebraic connectivity (`thm:book`)**:
  `charpoly_lapMatrix_lineGraph_bookGraph` via two Schur-complement reductions and rank-1
  determinants, together with `algebraicConnectivity_lineGraph_bookGraph` establishing
  $a(L(\mathbb{B}_k)) = \frac{4 + k - \sqrt{k^2 + 8}}{2}$ for $k \ge 3$ (`main.tex:978-1036`).
- **Kronecker product upper bound**: `algebraicConnectivity_betaProd_bookGraph_le` (deduced via
  `algebraicConnectivity_betaProd_le_mul`) showing
  $a(\beta_m(\mathbb{B}_k)) \le (m - 1)\frac{4 + k - \sqrt{k^2 + 8}}{2}$ for $k \ge 3$ and
  $m \ge 2$ (`main.tex:1037`).
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph
open scoped Matrix

/-! ### 1. Davis Block Determinant and Rank-1 Scalar Update -/

section BlockDeterminants

/-- Davis (2013) block determinant formula: over any commutative ring `R`,
`det [A, B; B, A] = det (A + B) * det (A - B)`. -/
theorem det_fromBlocks_symm_eq {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A B : Matrix m m R) :
    (Matrix.fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  let U : Matrix (m ⊕ m) (m ⊕ m) R := Matrix.fromBlocks 1 1 0 1
  let V : Matrix (m ⊕ m) (m ⊕ m) R := Matrix.fromBlocks 1 (-1) 0 1
  have hU : U.det = 1 := by simp [U]
  have hV : V.det = 1 := by simp [V]
  have hmul : U * Matrix.fromBlocks A B B A * V = Matrix.fromBlocks (A + B) 0 B (A - B) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_zero, add_zero]
    rw [add_comm B A, neg_add_cancel, neg_add_eq_sub]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hU, hV, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₁₂] at hdet
  exact hdet

private lemma det_smul_one_add_of_const {m : Type*} [Fintype m] [DecidableEq m]
    {a b : ℝ} (ha : a ≠ 0) (hm : 1 ≤ Fintype.card m) :
    (a • (1 : Matrix m m ℝ) + Matrix.of (fun _ _ : m ↦ b)).det =
      a ^ (Fintype.card m - 1) * (a + (Fintype.card m : ℝ) * b) := by
  let A : Matrix m m ℝ := a • (1 : Matrix m m ℝ)
  have hdetA : A.det = a ^ Fintype.card m := by simp [A]
  have hunitA : IsUnit A.det := hdetA ▸ Ne.isUnit (pow_ne_zero _ ha)
  have hinvA : A⁻¹ = a⁻¹ • (1 : Matrix m m ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [A, Matrix.mul_apply, Matrix.one_apply, mul_inv_cancel₀ ha]
    · simp [A, hij, Matrix.mul_apply, Matrix.one_apply]
  have hconst : Matrix.of (fun _ _ : m ↦ b) =
      Matrix.replicateCol Unit (fun _ : m ↦ b) *
        Matrix.replicateRow Unit (fun _ : m ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.mul_apply]
  rw [show a • (1 : Matrix m m ℝ) + Matrix.of (fun _ _ : m ↦ b) =
      A + Matrix.replicateCol Unit (fun _ : m ↦ b) *
        Matrix.replicateRow Unit (fun _ : m ↦ (1 : ℝ)) from congrArg (A + ·) hconst]
  rw [Matrix.det_add_replicateCol_mul_replicateRow hunitA, hdetA, hinvA, Matrix.det_unique]
  have hscalar : ((1 : Matrix Unit Unit ℝ) + Matrix.replicateRow Unit (fun _ : m ↦ (1 : ℝ)) *
      (a⁻¹ • (1 : Matrix m m ℝ)) * Matrix.replicateCol Unit (fun _ : m ↦ b)) () () =
      1 + (Fintype.card m : ℝ) * b * a⁻¹ := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    simp only [Matrix.replicateRow_apply, one_mul, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.replicateCol_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hscalar]
  have hpow : a ^ Fintype.card m = a ^ (Fintype.card m - 1) * a := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  rw [hpow]
  field_simp

end BlockDeterminants

/-! ### 2. Edge Labeling and Line-Graph Laplacian of `squareBookGraph k` (`ex:book`) -/

section BookEdgeAndLaplacian

/-- Canonical index type for the `3k + 1` edges of `squareBookGraph k`:
`.inl ()` is the central spine edge `e_1`, `.inr (.inl (b, i))` are the `2k` spoke edges
incident to the two hubs, and `.inr (.inr i)` are the `k` outer rung edges. -/
abbrev BookEdgeIndex (k : ℕ) : Type :=
  Unit ⊕ (Fin 2 × Fin k) ⊕ Fin k

lemma card_bookEdgeIndex (k : ℕ) : Fintype.card (BookEdgeIndex k) = 3 * k + 1 := by
  simp only [BookEdgeIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin]
  omega

/-- Auxiliary symmetric pair classifier used to construct `bookEdgeEquiv`. -/
def bookEdgeToIdxFun (k : ℕ) :
    (Option (Fin k) × Fin 2) → (Option (Fin k) × Fin 2) → BookEdgeIndex k
  | (none, _), (none, _) => .inl ()
  | (none, b₁), (some i, b₂) => .inr (.inl (min b₁ b₂, i))
  | (some i, b₁), (none, b₂) => .inr (.inl (min b₁ b₂, i))
  | (some i, _), (some j, _) => .inr (.inr (min i j))

lemma bookEdgeToIdxFun_symm (k : ℕ) (x y : Option (Fin k) × Fin 2) :
    bookEdgeToIdxFun k x y = bookEdgeToIdxFun k y x := by
  rcases x with ⟨_ | i, b₁⟩ <;> rcases y with ⟨_ | j, b₂⟩ <;>
    simp [bookEdgeToIdxFun, min_comm]

/-- Inverse map from `BookEdgeIndex k` to `(squareBookGraph k).edgeSet`. -/
def bookEdgeOfIdx {k : ℕ} : BookEdgeIndex k → (squareBookGraph k).edgeSet
  | .inl () => ⟨s((none, 0), (none, 1)), by simp⟩
  | .inr (.inl (b, i)) => ⟨s((none, b), (some i, b)), by simp⟩
  | .inr (.inr i) => ⟨s((some i, 0), (some i, 1)), by simp⟩

/-- Explicit edge bijection `(squareBookGraph k).edgeSet ≃ BookEdgeIndex k` matching the labeling
of Example `ex:book` (`main.tex:950-976`). -/
def bookEdgeEquiv (k : ℕ) : (squareBookGraph k).edgeSet ≃ BookEdgeIndex k where
  toFun e := Sym2.lift ⟨bookEdgeToIdxFun k, bookEdgeToIdxFun_symm k⟩ e.1
  invFun := bookEdgeOfIdx
  left_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with ⟨a₁ | i, b₁⟩ <;> rcases y with ⟨a₂ | j, b₂⟩ <;>
        rw [mem_edgeSet] at he
      · rw [squareBookGraph_adj_spine] at he
        apply Subtype.ext
        fin_cases b₁ <;> fin_cases b₂ <;> simp_all [bookEdgeToIdxFun, bookEdgeOfIdx, Sym2.eq_swap]
      · rw [squareBookGraph_adj_side] at he
        subst he; apply Subtype.ext; simp [bookEdgeToIdxFun, bookEdgeOfIdx]
      · rw [squareBookGraph_adj_side_symm] at he
        subst he; apply Subtype.ext; simp [bookEdgeToIdxFun, bookEdgeOfIdx, Sym2.eq_swap]
      · rw [squareBookGraph_adj_page] at he
        rcases he with ⟨rfl, _⟩
        apply Subtype.ext
        fin_cases b₁ <;> fin_cases b₂ <;> simp_all [bookEdgeToIdxFun, bookEdgeOfIdx, Sym2.eq_swap]
  right_inv idx := by
    rcases idx with _ | ⟨b, i⟩ | i <;> simp [bookEdgeOfIdx, bookEdgeToIdxFun]

theorem bookEdgeEquiv_symm_inl (k : ℕ) :
    (bookEdgeEquiv k).symm (.inl ()) = ⟨s((none, 0), (none, 1)), by simp⟩ :=
  rfl

theorem bookEdgeEquiv_symm_inr_inl (k : ℕ) (b : Fin 2) (i : Fin k) :
    (bookEdgeEquiv k).symm (.inr (.inl (b, i))) = ⟨s((none, b), (some i, b)), by simp⟩ :=
  rfl

theorem bookEdgeEquiv_symm_inr_inr (k : ℕ) (i : Fin k) :
    (bookEdgeEquiv k).symm (.inr (.inr i)) = ⟨s((some i, 0), (some i, 1)), by simp⟩ :=
  rfl

/-- Explicit simple-graph model on `BookEdgeIndex k` isomorphic to
`(squareBookGraph k).lineGraph`. -/
def bookLineGraph (k : ℕ) : SimpleGraph (BookEdgeIndex k) where
  Adj x y := match x, y with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inr (.inl (b₁, i)), .inr (.inl (b₂, j)) => b₁ = b₂ ∧ i ≠ j
    | .inr (.inl (_, i)), .inr (.inr j) => i = j
    | .inr (.inr j), .inr (.inl (_, i)) => j = i
    | _, _ => False
  symm := ⟨by
    rintro (_ | ⟨b₁, i⟩ | i) (_ | ⟨b₂, j⟩ | j) h <;> simp_all [eq_comm]⟩
  loopless := ⟨by
    rintro (_ | ⟨b, i⟩ | i) h <;> simp_all⟩

instance instDecidableRelBookLineGraphAdj (k : ℕ) :
    DecidableRel (bookLineGraph k).Adj := fun x y ↦ by
  rcases x with _ | ⟨b₁, i⟩ | i <;> rcases y with _ | ⟨b₂, j⟩ | j <;>
    dsimp [bookLineGraph] <;> infer_instance

@[simp]
theorem bookLineGraph_adj_inl_inr_inl {k : ℕ} {u : Unit} {p : Fin 2 × Fin k} :
    (bookLineGraph k).Adj (.inl u) (.inr (.inl p)) :=
  trivial

@[simp]
theorem bookLineGraph_adj_inr_inl_inl {k : ℕ} {p : Fin 2 × Fin k} {u : Unit} :
    (bookLineGraph k).Adj (.inr (.inl p)) (.inl u) :=
  trivial

@[simp]
theorem bookLineGraph_adj_inr_inl_inr_inl {k : ℕ} {b₁ b₂ : Fin 2} {i j : Fin k} :
    (bookLineGraph k).Adj (.inr (.inl (b₁, i))) (.inr (.inl (b₂, j))) ↔ b₁ = b₂ ∧ i ≠ j :=
  Iff.rfl

@[simp]
theorem bookLineGraph_adj_inr_inl_inr_inr {k : ℕ} {b : Fin 2} {i j : Fin k} :
    (bookLineGraph k).Adj (.inr (.inl (b, i))) (.inr (.inr j)) ↔ i = j :=
  Iff.rfl

@[simp]
theorem bookLineGraph_adj_inr_inr_inr_inl {k : ℕ} {i j : Fin k} {b : Fin 2} :
    (bookLineGraph k).Adj (.inr (.inr i)) (.inr (.inl (b, j))) ↔ i = j :=
  Iff.rfl

@[simp]
theorem bookLineGraph_adj_inl_inr_inr {k : ℕ} {u : Unit} {i : Fin k} :
    ¬ (bookLineGraph k).Adj (.inl u) (.inr (.inr i)) :=
  id

@[simp]
theorem bookLineGraph_adj_inr_inr_inl {k : ℕ} {i : Fin k} {u : Unit} :
    ¬ (bookLineGraph k).Adj (.inr (.inr i)) (.inl u) :=
  id

@[simp]
theorem bookLineGraph_adj_inr_inr_inr_inr {k : ℕ} {i j : Fin k} :
    ¬ (bookLineGraph k).Adj (.inr (.inr i)) (.inr (.inr j)) :=
  id

private lemma lineGraph_bookGraph_symm_adj_iff (k : ℕ) (x y : BookEdgeIndex k) :
    (squareBookGraph k).lineGraph.Adj ((bookEdgeEquiv k).symm x) ((bookEdgeEquiv k).symm y) ↔
      (bookLineGraph k).Adj x y := by
  rw [lineGraph_adj_iff_exists, (bookEdgeEquiv k).symm.injective.ne_iff]
  rcases x with _ | ⟨b₁, i⟩ | i <;> rcases y with _ | ⟨b₂, j⟩ | j <;>
    simp only [bookEdgeEquiv, Equiv.coe_fn_symm_mk, bookEdgeOfIdx, Sym2.mem_iff,
      ne_eq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq]
  · simp
  · exact ⟨fun _ ↦ trivial,
      fun _ ↦ ⟨False.elim, (none, b₂), by fin_cases b₂ <;> simp, Or.inl rfl⟩⟩
  · simp only [bookLineGraph_adj_inl_inr_inr, iff_false, not_and, not_exists]
    intro _ v hv₁ hv₂; rcases hv₁ with rfl | rfl <;> simp at hv₂
  · exact ⟨fun _ ↦ trivial,
      fun _ ↦ ⟨False.elim, (none, b₁), Or.inl rfl, by fin_cases b₁ <;> simp⟩⟩
  · constructor
    · rintro ⟨hne, v, hv₁, hv₂⟩
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h
      · exact ⟨rfl, fun hij ↦ hne ⟨rfl, hij⟩⟩
      · exact False.elim (hne ⟨rfl, rfl⟩)
    · rintro ⟨rfl, hij⟩
      exact ⟨fun ⟨_, h⟩ ↦ hij h, (none, b₁), Or.inl rfl, Or.inl rfl⟩
  · constructor
    · rintro ⟨_, v, hv₁, hv₂⟩
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h <;> rfl
    · rintro rfl; exact ⟨False.elim, (some i, b₁), Or.inr rfl, by fin_cases b₁ <;> simp⟩
  · simp only [bookLineGraph_adj_inr_inr_inl, iff_false, not_and, not_exists]
    intro _ v hv₁ hv₂; rcases hv₁ with rfl | rfl <;> simp at hv₂
  · constructor
    · rintro ⟨_, v, hv₁, hv₂⟩
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h <;> rfl
    · rintro rfl; exact ⟨False.elim, (some i, b₂), by fin_cases b₂ <;> simp, Or.inr rfl⟩
  · simp only [bookLineGraph_adj_inr_inr_inr_inr, iff_false, not_and, not_exists]
    intro hij v hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h <;> exact hij rfl

/-- Canonical graph isomorphism `(squareBookGraph k).lineGraph ≃g bookLineGraph k`. -/
def bookLineGraphIso (k : ℕ) : (squareBookGraph k).lineGraph ≃g bookLineGraph k where
  toEquiv := bookEdgeEquiv k
  map_rel_iff' {e₁ e₂} := by
    have h := (lineGraph_bookGraph_symm_adj_iff k (bookEdgeEquiv k e₁) (bookEdgeEquiv k e₂)).symm
    simpa only [Equiv.symm_apply_apply] using h

private lemma degree_bookLineGraph_inl (k : ℕ) (u : Unit) :
    (bookLineGraph k).degree (.inl u) = 2 * k := by
  have hnb : (bookLineGraph k).neighborFinset (.inl u) =
      Finset.univ.image (fun p : Fin 2 × Fin k ↦ (.inr (.inl p) : BookEdgeIndex k)) := by
    ext y; rcases y with _ | p | i <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    simpa using h), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma degree_bookLineGraph_inr_inl (k : ℕ) (b : Fin 2) (i : Fin k) :
    (bookLineGraph k).degree (.inr (.inl (b, i))) = k + 1 := by
  let S₁ : Finset (BookEdgeIndex k) := {(.inl () : BookEdgeIndex k)}
  let S₂ : Finset (BookEdgeIndex k) :=
    (Finset.univ.erase i).image (fun j : Fin k ↦ (.inr (.inl (b, j)) : BookEdgeIndex k))
  let S₃ : Finset (BookEdgeIndex k) := {(.inr (.inr i) : BookEdgeIndex k)}
  have hnb : (bookLineGraph k).neighborFinset (.inr (.inl (b, i))) = S₁ ∪ S₂ ∪ S₃ := by
    ext y
    rcases y with _ | ⟨b', j⟩ | j
    · simp [S₁, S₂, S₃, mem_neighborFinset]
    · simp only [S₁, S₂, S₃, mem_neighborFinset, bookLineGraph_adj_inr_inl_inr_inl,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
        false_or, or_false]
      exact ⟨fun ⟨hb, hij⟩ ↦ ⟨j, hij.symm, hb, rfl⟩,
        fun ⟨_, hne, hb, hj⟩ ↦ ⟨hb, hj ▸ hne.symm⟩⟩
    · simp [S₁, S₂, S₃, mem_neighborFinset, eq_comm]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr (by simp [S₁, S₂])
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr (by simp [S₁, S₂, S₃])
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, Finset.card_singleton, Finset.card_singleton,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hk1 : 1 ≤ k := i.pos
  omega

private lemma degree_bookLineGraph_inr_inr (k : ℕ) (i : Fin k) :
    (bookLineGraph k).degree (.inr (.inr i)) = 2 := by
  have hnb : (bookLineGraph k).neighborFinset (.inr (.inr i)) =
      {(.inr (.inl (0, i)) : BookEdgeIndex k), .inr (.inl (1, i))} := by
    ext y
    rcases y with _ | ⟨b, j⟩ | j
    · simp [mem_neighborFinset]
    · fin_cases b <;> simp [mem_neighborFinset, eq_comm]
    · simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair (by simp)]

/-- Canonical equivalence `Fin 2 × α ≃ α ⊕ α` used to display `S = I_2 ⊗ (-J_k + (k+2)I_k)`
as `fromBlocks S₀ 0 0 S₀`. -/
def finTwoProdEquivSum (α : Type*) : Fin 2 × α ≃ α ⊕ α where
  toFun p := if p.1.1 = 0 then .inl p.2 else .inr p.2
  invFun s := match s with
    | .inl a => (0, a)
    | .inr a => (1, a)
  left_inv p := by rcases p with ⟨b, a⟩; fin_cases b <;> rfl
  right_inv s := by rcases s with _ | _ <;> rfl

/-- The `k × k` diagonal subblock `S₀ = -J_k + (k + 2)I_k` of `S` (`main.tex:990`). -/
def bookLapSubblockS0 (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  ((k : ℝ) + 2) • (1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- The `2k × 2k` block `S = I_2 ⊗ (-J_k + (k + 2)I_k)` indexed by `Fin 2 × Fin k`. -/
def bookLapBlockS (k : ℕ) : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ :=
  Matrix.reindex (finTwoProdEquivSum (Fin k)).symm (finTwoProdEquivSum (Fin k)).symm
    (Matrix.fromBlocks (bookLapSubblockS0 k) 0 0 (bookLapSubblockS0 k))

/-- The `2k × k` off-diagonal block `Z = [-I_k; -I_k]` (`main.tex:991-992`). -/
def bookLapBlockZ (k : ℕ) : Matrix (Fin 2 × Fin k) (Fin k) ℝ :=
  Matrix.of fun p j ↦ if p.2 = j then (-1 : ℝ) else 0

/-- The explicit `3 × 3` block form of `L(L(𝔹_k))` from `main.tex:984-992`. -/
def bookLapBlockMatrix (k : ℕ) : Matrix (BookEdgeIndex k) (BookEdgeIndex k) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit ↦ (2 * (k : ℝ)))
    (Matrix.fromCols (Matrix.of fun (_ : Unit) (_ : Fin 2 × Fin k) ↦ (-1 : ℝ)) 0)
    (Matrix.fromRows (Matrix.of fun (_ : Fin 2 × Fin k) (_ : Unit) ↦ (-1 : ℝ)) 0)
    (Matrix.fromBlocks (bookLapBlockS k) (bookLapBlockZ k) (bookLapBlockZ k)ᵀ ((2 : ℝ) • 1))

@[simp]
lemma bookLapSubblockS0_apply (k : ℕ) (i j : Fin k) :
    bookLapSubblockS0 k i j = (if i = j then (k : ℝ) + 2 else 0) - 1 := by
  simp [bookLapSubblockS0, Matrix.one_apply]

@[simp]
lemma bookLapBlockS_apply (k : ℕ) (p q : Fin 2 × Fin k) :
    bookLapBlockS k p q =
      if p.1 = q.1 then (if p.2 = q.2 then (k : ℝ) + 1 else -1) else 0 := by
  rcases p with ⟨b₁, i⟩; rcases q with ⟨b₂, j⟩
  fin_cases b₁ <;> fin_cases b₂ <;>
    simp [bookLapBlockS, finTwoProdEquivSum] <;> split_ifs <;> ring

@[simp]
lemma bookLapBlockZ_apply (k : ℕ) (p : Fin 2 × Fin k) (j : Fin k) :
    bookLapBlockZ k p j = if p.2 = j then (-1 : ℝ) else 0 :=
  rfl

/-- `lapMatrix` of `bookLineGraph k` equals `bookLapBlockMatrix k`. -/
theorem lapMatrix_bookLineGraph_eq (k : ℕ) :
    (bookLineGraph k).lapMatrix ℝ = bookLapBlockMatrix k := by
  ext x y
  rcases x with u | ⟨b₁, i⟩ | i <;> rcases y with v | ⟨b₂, j⟩ | j
  · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix,
      degree_bookLineGraph_inl, mul_comm]
  · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix]
  · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix]
  · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix]
  · by_cases hp : (b₁, i) = (b₂, j)
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix,
        degree_bookLineGraph_inr_inl]
    · have hadj : (bookLineGraph k).Adj (.inr (.inl (b₁, i))) (.inr (.inl (b₂, j))) ↔
          b₁ = b₂ := by
        simp only [bookLineGraph_adj_inr_inl_inr_inl, ne_eq, and_iff_left_iff_imp]
        rintro rfl hij; exact hp (by rw [hij])
      simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply,
        Sum.inr.injEq, Sum.inl.injEq, hp, ↓reduceIte, adjMatrix_apply, hadj, zero_sub,
        bookLapBlockMatrix, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
        bookLapBlockS_apply]
      by_cases hb : b₁ = b₂
      · simp [hb, show i ≠ j from fun h ↦ hp (Prod.ext hb h)]
      · simp [hb]
  · rcases eq_or_ne i j with rfl | hij <;>
      simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix, *]
  · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix]
  · rcases eq_or_ne i j with rfl | hij
    · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix]
    · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix, hij, hij.symm]
  · rcases eq_or_ne i j with rfl | hij
    · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix, degree_bookLineGraph_inr_inr]
    · simp [lapMatrix, degMatrix, adjMatrix_apply, bookLapBlockMatrix, hij]

/-- Reindexing `(squareBookGraph k).lineGraph.lapMatrix ℝ` by `bookEdgeEquiv k` produces the exact
block matrix `bookLapBlockMatrix k` (`main.tex:984-992`). -/
theorem reindex_lapMatrix_lineGraph_bookGraph (k : ℕ)
    [DecidableRel (squareBookGraph k).lineGraph.Adj] :
    Matrix.reindex (bookEdgeEquiv k) (bookEdgeEquiv k)
        ((squareBookGraph k).lineGraph.lapMatrix ℝ) =
      bookLapBlockMatrix k := by
  rw [← lapMatrix_bookLineGraph_eq k]
  let e := bookLineGraphIso k
  have hdeg (x) : (squareBookGraph k).lineGraph.degree (e.toEquiv.symm x) =
      (bookLineGraph k).degree x := e.symm.degree_eq x
  have heq (x y) : (e.toEquiv.symm x = e.toEquiv.symm y) ↔ x = y :=
    e.toEquiv.symm.injective.eq_iff
  have hadj (x y) : (squareBookGraph k).lineGraph.Adj (e.toEquiv.symm x) (e.toEquiv.symm y) ↔
      (bookLineGraph k).Adj x y := e.symm.map_rel_iff
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, lapMatrix, Matrix.sub_apply,
    degMatrix, Matrix.diagonal_apply, adjMatrix_apply]
  change (if (e.toEquiv.symm x = e.toEquiv.symm y) then
      ((squareBookGraph k).lineGraph.degree (e.toEquiv.symm x) : ℝ) else 0) -
    (if (squareBookGraph k).lineGraph.Adj (e.toEquiv.symm x) (e.toEquiv.symm y) then 1 else 0) = _
  simp only [heq, hadj, hdeg]

/-- Explicit `k = 3` witness matching Example `ex:book` and Figure `fig:book`
(`main.tex:950-976`): `L(𝔹_3)` has `10` vertices, degrees `6`, `4`, `2`, and the exact
spokes/rungs/spine incidence pattern. -/
theorem bookGraph_three_example :
    Fintype.card (squareBookGraph 3).edgeSet = 10 ∧
      (bookLineGraph 3).degree (.inl ()) = 6 ∧
      (∀ b : Fin 2, ∀ i : Fin 3, (bookLineGraph 3).degree (.inr (.inl (b, i))) = 4) ∧
      (∀ i : Fin 3, (bookLineGraph 3).degree (.inr (.inr i)) = 2) ∧
      (bookLineGraph 3).Adj (.inl ()) (.inr (.inl (0, 0))) ∧
      (bookLineGraph 3).Adj (.inr (.inl (0, 0))) (.inr (.inr 0)) ∧
      (bookLineGraph 3).Adj (.inr (.inl (1, 0))) (.inr (.inr 0)) ∧
      ¬ (bookLineGraph 3).Adj (.inl ()) (.inr (.inr 0)) := by
  refine ⟨by simpa only [SimpleGraph.edgeFinset, Set.toFinset_card] using
      card_edgeFinset_squareBookGraph 3,
    degree_bookLineGraph_inl 3 (),
    fun b i ↦ degree_bookLineGraph_inr_inl 3 b i, fun i ↦ degree_bookLineGraph_inr_inr 3 i,
    trivial, rfl, rfl, fun h ↦ h⟩

end BookEdgeAndLaplacian

/-! ### 3. Characteristic Polynomial and Algebraic Connectivity (`thm:book`) -/

section BookSpectrumAndFiedler

private def bookEdgeAssocEquiv (k : ℕ) :
    BookEdgeIndex k ≃ (Unit ⊕ (Fin 2 × Fin k)) ⊕ Fin k :=
  (Equiv.sumAssoc Unit (Fin 2 × Fin k) (Fin k)).symm

private lemma det_scalar_sub_bookLapBlockMatrix {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 2 * (k : ℝ) + 10 < r) :
    (Matrix.scalar (BookEdgeIndex k) r - bookLapBlockMatrix k).det =
      r * (r - 2) * (r - ((k : ℝ) + 2)) ^ (k - 1) *
        (r ^ 2 - 2 * ((k : ℝ) + 2) * r + (6 * (k : ℝ) + 2)) *
        (r ^ 2 - (4 + (k : ℝ)) * r + 2 * ((k : ℝ) + 1)) ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr2 : r - 2 ≠ 0 := by linarith
  have hr2k : r - 2 * (k : ℝ) ≠ 0 := by linarith
  have hrk2 : r - ((k : ℝ) + 2) ≠ 0 := by linarith
  have hqpos : 0 < r ^ 2 - (4 + (k : ℝ)) * r + 2 * ((k : ℝ) + 1) := by nlinarith
  let A₂₂ : Matrix (Unit ⊕ (Fin 2 × Fin k)) (Unit ⊕ (Fin 2 × Fin k)) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ : Unit ↦ r - 2 * (k : ℝ))
      (Matrix.of fun (_ : Unit) (_ : Fin 2 × Fin k) ↦ (1 : ℝ))
      (Matrix.of fun (_ : Fin 2 × Fin k) (_ : Unit) ↦ (1 : ℝ))
      (r • (1 : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ) - bookLapBlockS k)
  let B₂₂ : Matrix (Unit ⊕ (Fin 2 × Fin k)) (Fin k) ℝ :=
    Matrix.fromRows (0 : Matrix Unit (Fin k) ℝ) (-bookLapBlockZ k)
  let C₂₂ : Matrix (Fin k) (Unit ⊕ (Fin 2 × Fin k)) ℝ :=
    Matrix.fromCols (0 : Matrix (Fin k) Unit ℝ) (-(bookLapBlockZ k)ᵀ)
  let D₂₂ : Matrix (Fin k) (Fin k) ℝ := (r - 2) • (1 : Matrix (Fin k) (Fin k) ℝ)
  have hre : Matrix.reindex (bookEdgeAssocEquiv k) (bookEdgeAssocEquiv k)
      (Matrix.scalar (BookEdgeIndex k) r - bookLapBlockMatrix k) =
      Matrix.fromBlocks A₂₂ B₂₂ C₂₂ D₂₂ := by
    ext x y
    rcases x with (u | ⟨b₁, i⟩) | i <;> rcases y with (v | ⟨b₂, j⟩) | j
    · simp [A₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
    · simp [A₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
    · simp [B₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
    · simp [A₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
    · by_cases hp : (b₁, i) = (b₂, j)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        simp [A₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
      · simp [A₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix, hp]
    · simp [B₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
    · simp [C₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
    · simp [C₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
    · by_cases hij : i = j
      · subst hij
        simp [D₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix]
      · simp [D₂₂, bookEdgeAssocEquiv, Matrix.scalar_apply, bookLapBlockMatrix, hij]
  let _ : Invertible D₂₂ :=
    ⟨(r - 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ),
      by ext i j; by_cases hij : i = j <;> simp [D₂₂, hij, Matrix.mul_apply, Matrix.one_apply, hr2],
      by ext i j; by_cases hij : i = j <;> simp [D₂₂, hij, Matrix.mul_apply, Matrix.one_apply, hr2]⟩
  have hinvD₂₂ : ⅟D₂₂ = (r - 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := rfl
  have hdetD₂₂ : D₂₂.det = (r - 2) ^ k := by simp [D₂₂]
  let D₁₁ : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ :=
    (r • (1 : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ) - bookLapBlockS k) -
      Matrix.of fun (p q : Fin 2 × Fin k) ↦ if p.2 = q.2 then (r - 2)⁻¹ else 0
  have hschur₁ : A₂₂ - B₂₂ * ⅟D₂₂ * C₂₂ = Matrix.fromBlocks
      (Matrix.of fun _ _ : Unit ↦ r - 2 * (k : ℝ))
      (Matrix.of fun (_ : Unit) (_ : Fin 2 × Fin k) ↦ (1 : ℝ))
      (Matrix.of fun (_ : Fin 2 × Fin k) (_ : Unit) ↦ (1 : ℝ)) D₁₁ := by
    rw [hinvD₂₂]
    ext x y
    rcases x with u | ⟨b₁, i⟩ <;> rcases y with v | ⟨b₂, j⟩
    · simp [A₂₂, B₂₂, C₂₂]
    · simp [A₂₂, B₂₂, C₂₂]
    · simp [A₂₂, B₂₂, C₂₂]
    · simp only [Matrix.sub_apply, A₂₂, Matrix.fromBlocks_apply₂₂, D₁₁]
      congr 1
      simp only [Matrix.mul_apply, B₂₂, Matrix.fromRows_apply_inr, Matrix.neg_apply,
        bookLapBlockZ_apply, C₂₂, Matrix.fromCols_apply_inr, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
  let A₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ : Unit ↦ r - 2 * (k : ℝ)
  let _ : Invertible A₁₁ :=
    ⟨Matrix.of fun _ _ : Unit ↦ (r - 2 * (k : ℝ))⁻¹,
      by ext u v; simp [A₁₁, Matrix.mul_apply, inv_mul_cancel₀ hr2k],
      by ext u v; simp [A₁₁, Matrix.mul_apply, mul_inv_cancel₀ hr2k]⟩
  have hinvA₁₁ : ⅟A₁₁ = Matrix.of fun _ _ : Unit ↦ (r - 2 * (k : ℝ))⁻¹ := rfl
  have hdetA₁₁ : A₁₁.det = r - 2 * (k : ℝ) := by simp [A₁₁, Matrix.det_unique]
  let S₂ : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ :=
    D₁₁ - Matrix.of (fun (_ : Fin 2 × Fin k) (_ : Unit) ↦ (1 : ℝ)) * ⅟A₁₁ *
      Matrix.of (fun (_ : Unit) (_ : Fin 2 × Fin k) ↦ (1 : ℝ))
  let α : ℝ := r - ((k : ℝ) + 2) - 2 * (r - 2)⁻¹
  let β : ℝ := 1 - 2 * (r - 2 * (k : ℝ))⁻¹
  let A : Matrix (Fin k) (Fin k) ℝ :=
    (r - ((k : ℝ) + 2) - (r - 2)⁻¹) • (1 : Matrix (Fin k) (Fin k) ℝ) +
      Matrix.of fun _ _ ↦ 1 - (r - 2 * (k : ℝ))⁻¹
  let B : Matrix (Fin k) (Fin k) ℝ :=
    (-(r - 2)⁻¹) • (1 : Matrix (Fin k) (Fin k) ℝ) + Matrix.of fun _ _ ↦ -(r - 2 * (k : ℝ))⁻¹
  have hS₂ : Matrix.reindex (finTwoProdEquivSum (Fin k)) (finTwoProdEquivSum (Fin k)) S₂ =
      Matrix.fromBlocks A B B A := by
    rw [show S₂ = D₁₁ - Matrix.of (fun (_ : Fin 2 × Fin k) (_ : Unit) ↦ (1 : ℝ)) *
        (Matrix.of fun _ _ : Unit ↦ (r - 2 * (k : ℝ))⁻¹) *
        Matrix.of (fun (_ : Unit) (_ : Fin 2 × Fin k) ↦ (1 : ℝ)) by rw [← hinvA₁₁]]
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> by_cases hij : i = j <;>
      simp [D₁₁, A, B, finTwoProdEquivSum, hij, Matrix.mul_apply] <;> ring
  have hAB_add : A + B = α • (1 : Matrix (Fin k) (Fin k) ℝ) + Matrix.of fun _ _ : Fin k ↦ β := by
    ext i j; by_cases hij : i = j <;> simp [A, B, α, β, hij] <;> ring
  have hAB_sub : A - B =
      (r - ((k : ℝ) + 2)) • (1 : Matrix (Fin k) (Fin k) ℝ) +
        Matrix.of fun _ _ : Fin k ↦ (1 : ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [A, B, hij]; ring
  have hα_eq : α = (r ^ 2 - (4 + (k : ℝ)) * r + 2 * ((k : ℝ) + 1)) / (r - 2) := by
    rw [eq_div_iff hr2]
    dsimp [α]
    have h1 : (r - 2)⁻¹ * (r - 2) = 1 := inv_mul_cancel₀ hr2
    linear_combination -2 * h1
  have hα_ne : α ≠ 0 := hα_eq ▸ div_ne_zero hqpos.ne' hr2
  have hαkβ : α + (k : ℝ) * β =
      r * (r ^ 2 - 2 * ((k : ℝ) + 2) * r + (6 * (k : ℝ) + 2)) /
        ((r - 2) * (r - 2 * (k : ℝ))) := by
    rw [eq_div_iff (mul_ne_zero hr2 hr2k)]
    dsimp [α, β]
    have h1 : (r - 2)⁻¹ * (r - 2) = 1 := inv_mul_cancel₀ hr2
    have h2 : (r - 2 * (k : ℝ))⁻¹ * (r - 2 * (k : ℝ)) = 1 := inv_mul_cancel₀ hr2k
    linear_combination -2 * (r - 2 * (k : ℝ)) * h1 - 2 * (k : ℝ) * (r - 2) * h2
  have hdet_add : (A + B).det = α ^ (k - 1) * (α + (k : ℝ) * β) := by
    rw [hAB_add]
    simpa [Fintype.card_fin] using det_smul_one_add_of_const (m := Fin k) hα_ne
      (by simpa [Fintype.card_fin] using hk)
  have hdet_sub : (A - B).det = (r - ((k : ℝ) + 2)) ^ (k - 1) * (r - 2) := by
    rw [hAB_sub]
    have h := det_smul_one_add_of_const (m := Fin k) (b := 1) hrk2
      (by simpa [Fintype.card_fin] using hk)
    rw [Fintype.card_fin, show r - ((k : ℝ) + 2) + (k : ℝ) * 1 = r - 2 by ring] at h
    exact h
  rw [← Matrix.det_reindex_self (bookEdgeAssocEquiv k), hre, Matrix.det_fromBlocks₂₂, hdetD₂₂,
    hschur₁, Matrix.det_fromBlocks₁₁, hdetA₁₁]
  change (r - 2) ^ k * ((r - 2 * (k : ℝ)) * S₂.det) = _
  rw [← Matrix.det_reindex_self (finTwoProdEquivSum (Fin k)) S₂, hS₂, det_fromBlocks_symm_eq,
    hdet_add, hdet_sub, hαkβ, hα_eq, div_pow]
  have hpow2 : (r - 2) ^ k = (r - 2) ^ (k - 1) * (r - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow2]
  have hr2p : (r - 2) ^ (k - 1) ≠ 0 := pow_ne_zero _ hr2
  field_simp [hr2, hr2k, hr2p]

private lemma charpoly_lapMatrix_bookLineGraph {k : ℕ} (hk : 1 ≤ k) :
    ((bookLineGraph k).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C ((k : ℝ) + 2)) ^ (k - 1) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * ((k : ℝ) + 2)) * Polynomial.X +
          Polynomial.C (6 * (k : ℝ) + 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (4 + (k : ℝ)) * Polynomial.X +
          Polynomial.C (2 * ((k : ℝ) + 1))) ^ (k - 1) := by
  rw [lapMatrix_bookLineGraph_eq k]
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.Ioi_infinite (2 * (k : ℝ) + 10)).mono fun r hr ↦ ?_
  simp only [Set.mem_ofPred_eq, Matrix.eval_charpoly]
  rw [det_scalar_sub_bookLapBlockMatrix hk hr]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Characteristic polynomial of `(squareBookGraph k).lineGraph.lapMatrix ℝ` for `1 ≤ k`
(`main.tex:1032`). Note that Mathlib's `M.charpoly = det (X • I - M)` whereas `main.tex:994`
writes `det (M - λ I)`. -/
theorem charpoly_lapMatrix_lineGraph_bookGraph {k : ℕ} (hk : 1 ≤ k)
    [DecidableRel (squareBookGraph k).lineGraph.Adj] :
    ((squareBookGraph k).lineGraph.lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C ((k : ℝ) + 2)) ^ (k - 1) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * ((k : ℝ) + 2)) * Polynomial.X +
          Polynomial.C (6 * (k : ℝ) + 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (4 + (k : ℝ)) * Polynomial.X +
          Polynomial.C (2 * ((k : ℝ) + 1))) ^ (k - 1) := by
  rw [(bookLineGraphIso k).charpoly_lapMatrix_eq, charpoly_lapMatrix_bookLineGraph hk]

private lemma connected_bookLineGraph (k : ℕ) : (bookLineGraph k).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have hroot : ∀ z : BookEdgeIndex k, (bookLineGraph k).Reachable (.inl ()) z := by
    rintro (_ | ⟨b, i⟩ | i)
    · exact Reachable.refl _
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (bookLineGraph_adj_inl_inr_inl (p := (0, i)))).trans
        (Adj.reachable (bookLineGraph_adj_inr_inl_inr_inr.mpr rfl))
  exact (hroot x).symm.trans (hroot y)

/-- `(squareBookGraph k).lineGraph` is connected for every `k : ℕ`. -/
theorem connected_lineGraph_bookGraph (k : ℕ) : (squareBookGraph k).lineGraph.Connected := by
  rw [(bookLineGraphIso k).connected_iff]
  exact connected_bookLineGraph k

private lemma bookFiedler_pos {k : ℕ} :
    0 < (4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2 := by
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : (Real.sqrt ((k : ℝ) ^ 2 + 8)) ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ Real.sqrt ((k : ℝ) ^ 2 + 8) := Real.sqrt_nonneg _
  have hlt : Real.sqrt ((k : ℝ) ^ 2 + 8) < 4 + (k : ℝ) := by nlinarith
  linarith

private lemma bookFiedler_lt_two {k : ℕ} :
    (4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2 < 2 := by
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : (Real.sqrt ((k : ℝ) ^ 2 + 8)) ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ Real.sqrt ((k : ℝ) ^ 2 + 8) := Real.sqrt_nonneg _
  have hlt : (k : ℝ) < Real.sqrt ((k : ℝ) ^ 2 + 8) := by nlinarith
  linarith

private lemma bookFiedler_is_root {k : ℕ} :
    ((4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2) ^ 2 -
      (4 + (k : ℝ)) * ((4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2) +
      2 * ((k : ℝ) + 1) = 0 := by
  have hsq : (Real.sqrt ((k : ℝ) ^ 2 + 8)) ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  nlinarith [hsq]

private lemma bookFiedler_le_of_other_quad {k : ℕ} (hk : 3 ≤ k) {μ : ℝ}
    (hμ : μ ^ 2 - 2 * ((k : ℝ) + 2) * μ + (6 * (k : ℝ) + 2) = 0) :
    (4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2 ≤ μ := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq1 : (Real.sqrt ((k : ℝ) ^ 2 + 8)) ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hs1_nn : 0 ≤ Real.sqrt ((k : ℝ) ^ 2 + 8) := Real.sqrt_nonneg _
  have hdisc : 0 ≤ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 2 := by nlinarith
  set s₂ := Real.sqrt ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 2)
  have hsq2 : s₂ ^ 2 = (k : ℝ) ^ 2 - 2 * (k : ℝ) + 2 := Real.sq_sqrt hdisc
  have hs2_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hμ_lb : (k : ℝ) + 2 - s₂ ≤ μ := by nlinarith
  have hk4 : (k : ℝ) - 4 ≤ Real.sqrt ((k : ℝ) ^ 2 + 8) := by nlinarith
  have hsq_le : (2 * s₂) ^ 2 ≤ ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 8)) ^ 2 := by nlinarith
  have hcmp : 2 * s₂ ≤ (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 8) := by nlinarith
  linarith

private lemma bookFiedler_le_of_main_quad {k : ℕ} {μ : ℝ}
    (hμ : μ ^ 2 - (4 + (k : ℝ)) * μ + 2 * ((k : ℝ) + 1) = 0) :
    (4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2 ≤ μ := by
  have hsq : (Real.sqrt ((k : ℝ) ^ 2 + 8)) ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ Real.sqrt ((k : ℝ) ^ 2 + 8) := Real.sqrt_nonneg _
  let a := (4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2
  let b := (4 + (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2
  have hfac : (μ - a) * (μ - b) = 0 := by
    have heq : (μ - a) * (μ - b) = μ ^ 2 - (4 + (k : ℝ)) * μ + 2 * ((k : ℝ) + 1) := by
      dsimp [a, b]
      linear_combination -(1 / 4 : ℝ) * hsq
    exact heq.trans hμ
  rcases mul_eq_zero.mp hfac with ha | hb
  · dsimp [a] at ha; linarith
  · dsimp [a, b] at hb; linarith

/-- Theorem `thm:book` (`main.tex:978-1036`): for `k ≥ 3`, the algebraic connectivity of the
line graph of `SimpleGraph.squareBookGraph k` (`𝔹_k`) is `(4 + k - √(k^2 + 8)) / 2`. -/
theorem algebraicConnectivity_lineGraph_bookGraph {k : ℕ} (hk : 3 ≤ k) :
    (squareBookGraph k).lineGraph.algebraicConnectivity =
      (4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2 := by
  rw [(bookLineGraphIso k).algebraicConnectivity_eq]
  let G := bookLineGraph k
  let a : ℝ := (4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2
  have hchar := charpoly_lapMatrix_bookLineGraph (by omega : 1 ≤ k)
  have hconn : G.Connected := connected_bookLineGraph k
  have hnt : Nontrivial (BookEdgeIndex k) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, card_bookEdgeIndex]
    omega
  rw [← hconn.laplacianMinPosEigenvalue_eq_algebraicConnectivity]
  have hle : G.laplacianMinPosEigenvalue ≤ a := by
    have hmem_roots : a ∈ (G.lapMatrix ℝ).charpoly.roots := by
      rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, hchar]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      have hk1 : k - 1 ≠ 0 := by omega
      rw [show a ^ 2 - (4 + (k : ℝ)) * a + 2 * ((k : ℝ) + 1) = 0 from bookFiedler_is_root,
        zero_pow hk1, mul_zero]
    rw [(G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues] at hmem_roots
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at hmem_roots
    obtain ⟨i, hi⟩ := hmem_roots
    exact hi ▸ G.laplacianMinPosEigenvalue_le_of_pos (hi.symm ▸ bookFiedler_pos)
  have hge : a ≤ G.laplacianMinPosEigenvalue := by
    have hpos_eig : 0 < G.laplacianMinPosEigenvalue :=
      hconn.laplacianMinPosEigenvalue_eq_algebraicConnectivity.symm ▸
        (G.algebraicConnectivity_pos_iff_connected.mpr hconn)
    have hcount_pos : 0 < G.posEigenvalueCount := G.laplacianMinPosEigenvalue_pos_iff.mp hpos_eig
    obtain ⟨i, hi_pos, hi_eq⟩ := G.exists_pos_eigenvalue_eq_laplacianMinPosEigenvalue hcount_pos
    let μ : ℝ := (G.isHermitian_lapMatrix ℝ).eigenvalues i
    have hμ_mem : μ ∈ (G.lapMatrix ℝ).charpoly.roots := by
      rw [(G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues]
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq]
      exact ⟨i, rfl⟩
    have hμ_eval : (G.lapMatrix ℝ).charpoly.eval μ = 0 :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hμ_mem
    rw [hchar] at hμ_eval
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by omega : k - 1 ≠ 0)]
      at hμ_eval
    rw [← hi_eq]
    change a ≤ μ
    dsimp [a]
    rcases hμ_eval with (((h0 | h2) | hk2) | hq1) | hq2
    · exact False.elim (hi_pos.ne' h0)
    · linarith [bookFiedler_lt_two (k := k)]
    · linarith [bookFiedler_lt_two (k := k)]
    · exact bookFiedler_le_of_other_quad hk hq1
    · exact bookFiedler_le_of_main_quad hq2
  exact le_antisymm hle hge

end BookSpectrumAndFiedler

/-! ### 4. Kronecker Product Upper Bound (`main.tex:1037`) -/

section BetaProdBound

/-- Concluding bound of Section 3 (`main.tex:1037`): for `k ≥ 3` and `m ≥ 2`,
`a(β_m(𝔹_k)) ≤ (m - 1) * ((4 + k - √(k^2 + 8)) / 2)`. -/
theorem algebraicConnectivity_betaProd_bookGraph_le {k m : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) :
    (betaProd m (squareBookGraph k)).algebraicConnectivity ≤
      ((m : ℝ) - 1) * ((4 + (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 8)) / 2) :=
  (algebraicConnectivity_betaProd_le_mul (squareBookGraph k) hm).trans_eq
    (congrArg (((m : ℝ) - 1) * ·) (algebraicConnectivity_lineGraph_bookGraph hk))

end BetaProdBound

end Papers.arxiv_2308_06040
