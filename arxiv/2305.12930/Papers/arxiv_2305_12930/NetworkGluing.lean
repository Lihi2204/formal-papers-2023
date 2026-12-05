module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, Riccardo Muolo, Timoteo
   Carletti, "Pattern reconstruction through generalized eigenvectors on defective networks",
   arXiv:2305.12930 (v1), https://arxiv.org/abs/2305.12930, DOI:
   https://doi.org/10.1209/0295-5075/acfbad. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2305_12930.DefectiveNetworkConstruction
public import Papers.arxiv_2305_12930.InstabilityRegion
public import Papers.arxiv_2305_12930.Linearization

/-!
# Network Gluing Constructions and Concrete Benchmark Instantiations

Formalization of the two directed-network gluing constructions in Appendix C
(`CarlettiEtAlV2.tex:543-580`, `\label{fig:figureblocks2}` and `\label{fig:figureblocks}`) of
Dorchain, Muolo, and Carletti, plus concrete instantiations.

## Main declarations

- Non-root gluing: `glueDirectedNetworks`, `glueDirectedNetworks_nonneg`,
  `directedLaplacian_glueDirectedNetworks`, `glueDirectedNetworks_inWeight_root_left`,
  `glueDirectedNetworks_inWeight_root_right`, `charpoly_zero_dvd_of_zero_row`,
  `charpoly_X_sq_dvd_of_two_zero_rows`, `charpoly_X_sq_dvd_glueDirectedNetworks`.
- Leader-to-leader gluing: `leaderGlueAdjacency`, `hatLeaderLaplacian`,
  `directedLaplacian_leaderGlueAdjacency`, `charpoly_hatLeaderLaplacian`,
  `charpoly_directedLaplacian_leaderGlueAdjacency`, `upperBlockUnit`,
  `fromBlocks_upper_similar_blockDiagonal_of_isCoprime_charpoly`,
  `leaderGlueLaplacian_similar_blockDiagonal`, `finrank_genEigenspace_of_similar_fromBlocks`.
- Benchmarks: `fig5Specs`, `fig5_network_valid`, `fig5_and_brusselator_joint_instability`,
  `regInst_glued_and_brusselator_joint_instability`, `leaderGlue_defective_witness`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_12930

open scoped Matrix Polynomial

public section

section NonRootGluing
/-- Gluing `A₁` and `A₂` via a link of weight `w` from `q : V₂` to `p : V₁`. -/
def glueDirectedNetworks {V₁ V₂ R : Type*} [DecidableEq V₁] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) (p : V₁) (q : V₂) (w : R) :
    Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) R := Matrix.fromBlocks A₁ (Matrix.single p q w) 0 A₂
/-- Definitional unfolding of `glueDirectedNetworks`. -/
theorem glueDirectedNetworks_def {V₁ V₂ R : Type*} [DecidableEq V₁] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) (p : V₁) (q : V₂) (w : R) :
    glueDirectedNetworks A₁ A₂ p q w = Matrix.fromBlocks A₁ (Matrix.single p q w) 0 A₂ := by rfl
/-- Entrywise evaluation of `glueDirectedNetworks`. -/
@[simp, grind =] theorem glueDirectedNetworks_apply {V₁ V₂ R : Type*} [DecidableEq V₁]
    [DecidableEq V₂] [Ring R] (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) (p : V₁) (q : V₂)
    (w : R) (x y : V₁ ⊕ V₂) :
    glueDirectedNetworks A₁ A₂ p q w x y = Matrix.fromBlocks A₁ (Matrix.single p q w) 0 A₂ x y := by
  rfl
/-- Gluing two non-negative weighted networks with `0 ≤ w` preserves entrywise non-negativity. -/
theorem glueDirectedNetworks_nonneg {V₁ V₂ R : Type*} [DecidableEq V₁] [DecidableEq V₂] [Ring R]
    [PartialOrder R] {A₁ : Matrix V₁ V₁ R} {A₂ : Matrix V₂ V₂ R}
    (hA₁ : ∀ u v, 0 ≤ A₁ u v) (hA₂ : ∀ u v, 0 ≤ A₂ u v) (p : V₁) (q : V₂) {w : R} (hw : 0 ≤ w)
    (x y : V₁ ⊕ V₂) : 0 ≤ glueDirectedNetworks A₁ A₂ p q w x y := by
  cases x <;> cases y
  · simpa using hA₁ _ _
  · simp only [glueDirectedNetworks_apply, Matrix.fromBlocks_apply₁₂, Matrix.single_apply]
    split_ifs <;> simp [hw]
  · simp
  · simpa using hA₂ _ _
/-- `Matrix.IsNonnegWeightMatrix` is preserved by `glueDirectedNetworks`. -/
theorem glueDirectedNetworks_isNonnegWeightMatrix {V₁ V₂ R : Type*} [DecidableEq V₁]
    [DecidableEq V₂] [Ring R] [PartialOrder R] {A₁ : Matrix V₁ V₁ R} {A₂ : Matrix V₂ V₂ R}
    (hA₁ : A₁.IsNonnegWeightMatrix) (hA₂ : A₂.IsNonnegWeightMatrix) (p : V₁) (q : V₂) {w : R}
    (hw : 0 ≤ w) : (glueDirectedNetworks A₁ A₂ p q w).IsNonnegWeightMatrix :=
  glueDirectedNetworks_nonneg hA₁ hA₂ p q hw
private lemma sum_ite_and_eq {V₂ R : Type*} [Fintype V₂] [DecidableEq V₂] [AddCommMonoid R]
    (P : Prop) [Decidable P] (q : V₂) (w : R) :
    (∑ x : V₂, if P ∧ q = x then w else 0) = if P then w else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single q] <;> simp +contextual [Ne.symm]
  · simp [hP]
/-- Exact block formula for the directed Laplacian of `glueDirectedNetworks`. -/
theorem directedLaplacian_glueDirectedNetworks {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) (p : V₁) (q : V₂) (w : R) :
    directedLaplacian (glueDirectedNetworks A₁ A₂ p q w) =
      Matrix.fromBlocks (directedLaplacian A₁ - Matrix.single p p w) (Matrix.single p q w) 0
        (directedLaplacian A₂) := by
  ext (i | i) (j | j)
  · simp only [directedLaplacian_apply, glueDirectedNetworks_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Sum.inl.injEq, Fintype.sum_sum_type, Matrix.sub_apply,
      Matrix.single_apply, sum_ite_and_eq]
    by_cases hij : i = j
    · subst hij; by_cases hpi : p = i <;> simp [hpi, sub_add_eq_sub_sub]
    · simp [hij, show ¬(p = i ∧ p = j) from fun ⟨h₁, h₂⟩ ↦ hij (h₁ ▸ h₂)]
  · simp [directedLaplacian_apply]
  · simp [directedLaplacian_apply]
  · simp [directedLaplacian_apply, Fintype.sum_sum_type]
/-- Characteristic polynomial factorization for `glueDirectedNetworks`. -/
theorem charpoly_directedLaplacian_glueDirectedNetworks {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [CommRing R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) (p : V₁) (q : V₂) (w : R) :
    (directedLaplacian (glueDirectedNetworks A₁ A₂ p q w)).charpoly =
      (directedLaplacian A₁ - Matrix.single p p w).charpoly * (directedLaplacian A₂).charpoly := by
  rw [directedLaplacian_glueDirectedNetworks, Matrix.charpoly_fromBlocks_zero₂₁]
/-- Weighted in-degree (`outWeight` in the paper's `j → i` convention) of `Sum.inl r₁`. -/
theorem glueDirectedNetworks_outWeight_inl {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) (p r₁ : V₁) (q : V₂) (w : R) :
    (glueDirectedNetworks A₁ A₂ p q w).outWeight (Sum.inl r₁) =
      A₁.outWeight r₁ + if p = r₁ then w else 0 := by
  rw [Matrix.outWeight_def, Fintype.sum_sum_type]
  simp [glueDirectedNetworks_apply, Matrix.single_apply, ← Matrix.outWeight_def, sum_ite_and_eq]
/-- Weighted in-degree of `Sum.inr r₂` equals `A₂.outWeight r₂`. -/
theorem glueDirectedNetworks_outWeight_inr {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) (p : V₁) (q r₂ : V₂) (w : R) :
    (glueDirectedNetworks A₁ A₂ p q w).outWeight (Sum.inr r₂) = A₂.outWeight r₂ := by
  rw [Matrix.outWeight_def, Fintype.sum_sum_type]; simp [Matrix.outWeight_def]
private lemma row_eq_zero_of_outWeight_zero {V R : Type*} [Fintype V] [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] {A : Matrix V V R} {r : V} (hA : ∀ j, 0 ≤ A r j)
    (hr : A.outWeight r = 0) (j : V) : A r j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hA k).mp
    (by simpa [Matrix.outWeight_def] using hr) j (Finset.mem_univ j)
/-- Root `Sum.inl r₁` with `p ≠ r₁` retains zero in-weight and zero Laplacian row. -/
theorem glueDirectedNetworks_inWeight_root_left {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A₁ : Matrix V₁ V₁ R} (A₂ : Matrix V₂ V₂ R) {p r₁ : V₁} (q : V₂) (w : R)
    (hA₁ : ∀ j, 0 ≤ A₁ r₁ j) (hr₁ : A₁.outWeight r₁ = 0) (hp : p ≠ r₁) :
    (glueDirectedNetworks A₁ A₂ p q w).outWeight (Sum.inl r₁) = 0 ∧
      directedLaplacian (glueDirectedNetworks A₁ A₂ p q w) (Sum.inl r₁) = 0 := by
  refine ⟨by simp [glueDirectedNetworks_outWeight_inl, hr₁, hp], ?_⟩
  ext y; rw [directedLaplacian_glueDirectedNetworks]
  cases y <;> simp [directedLaplacian_apply, row_eq_zero_of_outWeight_zero hA₁ hr₁, hp]
/-- Root `Sum.inr r₂` retains zero in-weight and zero Laplacian row. -/
theorem glueDirectedNetworks_inWeight_root_right {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (A₁ : Matrix V₁ V₁ R) {A₂ : Matrix V₂ V₂ R} (p : V₁) (q : V₂) {r₂ : V₂} (w : R)
    (hA₂ : ∀ j, 0 ≤ A₂ r₂ j) (hr₂ : A₂.outWeight r₂ = 0) :
    (glueDirectedNetworks A₁ A₂ p q w).outWeight (Sum.inr r₂) = 0 ∧
      directedLaplacian (glueDirectedNetworks A₁ A₂ p q w) (Sum.inr r₂) = 0 := by
  refine ⟨by rw [glueDirectedNetworks_outWeight_inr, hr₂], ?_⟩
  ext y; rw [directedLaplacian_glueDirectedNetworks]
  cases y <;> simp [directedLaplacian_apply, row_eq_zero_of_outWeight_zero hA₂ hr₂]
/-- If `L r = 0`, then `Polynomial.X ∣ L.charpoly`. -/
theorem charpoly_zero_dvd_of_zero_row {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (L : Matrix V V R) {r : V} (hr : L r = 0) : Polynomial.X ∣ L.charpoly := by
  let e : Fin 1 ⊕ {v : V // v ≠ r} ≃ V :=
    { toFun := Sum.elim (fun _ ↦ r) Subtype.val,
      invFun := fun v ↦ if h : v = r then Sum.inl 0 else Sum.inr ⟨v, h⟩,
      left_inv := fun | Sum.inl i => by simp [Fin.eq_zero i] | Sum.inr ⟨_, hv⟩ => by simp [hv],
      right_inv := fun v ↦ by by_cases hv : v = r <;> simp [hv] }
  have hL' : L.reindex e.symm e.symm = Matrix.fromBlocks 0 0
      (L.submatrix Subtype.val (fun _ : Fin 1 ↦ r)) (L.submatrix Subtype.val Subtype.val) := by
    ext (i | i) (j | j) <;> simp [e, congrFun hr]
  refine ⟨(L.submatrix (Subtype.val : {v : V // v ≠ r} → V) Subtype.val).charpoly, ?_⟩
  rw [← Matrix.charpoly_reindex e.symm L, hL', Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_zero, Fintype.card_fin, pow_one]
/-- If `L` has two distinct zero rows `r₁ ≠ r₂`, then `Polynomial.X ^ 2 ∣ L.charpoly`. -/
theorem charpoly_X_sq_dvd_of_two_zero_rows {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (L : Matrix V V R) {r₁ r₂ : V} (hne : r₁ ≠ r₂) (hr₁ : L r₁ = 0) (hr₂ : L r₂ = 0) :
    Polynomial.X ^ 2 ∣ L.charpoly := by
  let W := {v : V // v ≠ r₁ ∧ v ≠ r₂}
  let e : (Fin 1 ⊕ Fin 1) ⊕ W ≃ V :=
    { toFun := Sum.elim (Sum.elim (fun _ ↦ r₁) (fun _ ↦ r₂)) Subtype.val,
      invFun := fun v ↦ if h₁ : v = r₁ then Sum.inl (Sum.inl 0)
        else if h₂ : v = r₂ then Sum.inl (Sum.inr 0) else Sum.inr ⟨v, h₁, h₂⟩,
      left_inv := fun
        | Sum.inl (Sum.inl i) => by simp [Fin.eq_zero i]
        | Sum.inl (Sum.inr i) => by simp [hne.symm, Fin.eq_zero i]
        | Sum.inr ⟨_, hv₁, hv₂⟩ => by simp [hv₁, hv₂],
      right_inv := fun v ↦ by
        by_cases h₁ : v = r₁ <;> by_cases h₂ : v = r₂ <;> simp [h₁, h₂, hne.symm] }
  have hL' : L.reindex e.symm e.symm = Matrix.fromBlocks 0 0
      (L.submatrix Subtype.val (Sum.elim (fun _ : Fin 1 ↦ r₁) (fun _ : Fin 1 ↦ r₂)))
      (L.submatrix Subtype.val Subtype.val) := by
    ext ((i | i) | i) ((j | j) | j) <;> simp [e, congrFun hr₁, congrFun hr₂]
  refine ⟨(L.submatrix (Subtype.val : W → V) Subtype.val).charpoly, ?_⟩
  rw [← Matrix.charpoly_reindex e.symm L, hL', Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_zero]; simp
/-- **Gluing Construction 1**: non-root gluing forces `Polynomial.X ^ 2 ∣ L.charpoly`. -/
theorem charpoly_X_sq_dvd_glueDirectedNetworks {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A₁ : Matrix V₁ V₁ R} {A₂ : Matrix V₂ V₂ R} {p r₁ : V₁} (q : V₂) {r₂ : V₂} (w : R)
    (hA₁ : ∀ j, 0 ≤ A₁ r₁ j) (hr₁ : A₁.outWeight r₁ = 0) (hp : p ≠ r₁)
    (hA₂ : ∀ j, 0 ≤ A₂ r₂ j) (hr₂ : A₂.outWeight r₂ = 0) :
    Polynomial.X ^ 2 ∣ (directedLaplacian (glueDirectedNetworks A₁ A₂ p q w)).charpoly :=
  charpoly_X_sq_dvd_of_two_zero_rows _ Sum.inl_ne_inr
    (glueDirectedNetworks_inWeight_root_left A₂ q w hA₁ hr₁ hp).2
    (glueDirectedNetworks_inWeight_root_right A₁ p q w hA₂ hr₂).2
/-- Over a field `K`, non-root gluing implies `2 ≤ rootMultiplicity 0`. -/
theorem two_le_rootMultiplicity_zero_glueDirectedNetworks {V₁ V₂ K : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Field K] [PartialOrder K] [IsOrderedAddMonoid K]
    {A₁ : Matrix V₁ V₁ K} {A₂ : Matrix V₂ V₂ K} {p r₁ : V₁} (q : V₂) {r₂ : V₂} (w : K)
    (hA₁ : ∀ j, 0 ≤ A₁ r₁ j) (hr₁ : A₁.outWeight r₁ = 0) (hp : p ≠ r₁)
    (hA₂ : ∀ j, 0 ≤ A₂ r₂ j) (hr₂ : A₂.outWeight r₂ = 0) :
    2 ≤ (directedLaplacian (glueDirectedNetworks A₁ A₂ p q w)).charpoly.rootMultiplicity 0 := by
  rw [Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic _).ne_zero, map_zero, sub_zero]
  exact charpoly_X_sq_dvd_glueDirectedNetworks q w hA₁ hr₁ hp hA₂ hr₂
end NonRootGluing

section LeaderToLeaderGluing
/-- Adjacency matrix of Gluing Construction 2: unit-weight link
from `q : V₂` to leader `Sum.inl 0` of `A₁`. -/
def leaderGlueAdjacency {V₁ V₂ R : Type*} [DecidableEq V₁] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (A₂ : Matrix V₂ V₂ R) (q : V₂) :
    Matrix ((Fin 1 ⊕ V₁) ⊕ V₂) ((Fin 1 ⊕ V₁) ⊕ V₂) R :=
  Matrix.fromBlocks A₁ (Matrix.single (Sum.inl 0) q 1) 0 A₂
/-- Definitional unfolding of `leaderGlueAdjacency`. -/
theorem leaderGlueAdjacency_def {V₁ V₂ R : Type*} [DecidableEq V₁] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (A₂ : Matrix V₂ V₂ R) (q : V₂) :
    leaderGlueAdjacency A₁ A₂ q = Matrix.fromBlocks A₁ (Matrix.single (Sum.inl 0) q 1) 0 A₂ := by
  rfl
/-- `leaderGlueAdjacency` equals `glueDirectedNetworks` with `p = Sum.inl 0` and `w = 1`. -/
theorem leaderGlueAdjacency_eq_glueDirectedNetworks {V₁ V₂ R : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (A₂ : Matrix V₂ V₂ R) (q : V₂) :
    leaderGlueAdjacency A₁ A₂ q = glueDirectedNetworks A₁ A₂ (Sum.inl 0) q 1 := by rfl
/-- Entrywise evaluation of `leaderGlueAdjacency`. -/
@[simp, grind =] theorem leaderGlueAdjacency_apply {V₁ V₂ R : Type*} [DecidableEq V₁]
    [DecidableEq V₂] [Ring R] (A₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (A₂ : Matrix V₂ V₂ R)
    (q : V₂) (x y : (Fin 1 ⊕ V₁) ⊕ V₂) :
    leaderGlueAdjacency A₁ A₂ q x y = glueDirectedNetworks A₁ A₂ (Sum.inl 0) q 1 x y := by rfl
/-- `leaderGlueAdjacency` preserves non-negativity when `0 ≤ (1 : R)`. -/
theorem leaderGlueAdjacency_nonneg {V₁ V₂ R : Type*} [DecidableEq V₁] [DecidableEq V₂]
    [Ring R] [PartialOrder R] [ZeroLEOneClass R]
    {A₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R} {A₂ : Matrix V₂ V₂ R}
    (hA₁ : ∀ u v, 0 ≤ A₁ u v) (hA₂ : ∀ u v, 0 ≤ A₂ u v) (q : V₂)
    (x y : (Fin 1 ⊕ V₁) ⊕ V₂) : 0 ≤ leaderGlueAdjacency A₁ A₂ q x y :=
  glueDirectedNetworks_nonneg hA₁ hA₂ (Sum.inl 0) q zero_le_one x y
/-- Shifted leader Laplacian `\hat{L}^{(1)} = L₁ - E^{(11)}`. -/
def hatLeaderLaplacian {V₁ R : Type*} [DecidableEq V₁] [Ring R]
    (L₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R :=
  L₁ - Matrix.single (Sum.inl 0) (Sum.inl 0) 1
/-- Definitional unfolding of `hatLeaderLaplacian`. -/
theorem hatLeaderLaplacian_def {V₁ R : Type*} [DecidableEq V₁] [Ring R]
    (L₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) :
    hatLeaderLaplacian L₁ = L₁ - Matrix.single (Sum.inl 0) (Sum.inl 0) 1 := by rfl
/-- Entrywise evaluation of `hatLeaderLaplacian`. -/
@[simp, grind =] theorem hatLeaderLaplacian_apply {V₁ R : Type*} [DecidableEq V₁] [Ring R]
    (L₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (i j : Fin 1 ⊕ V₁) :
    hatLeaderLaplacian L₁ i j = L₁ i j - if Sum.inl 0 = i ∧ Sum.inl 0 = j then 1 else 0 := by
  simp [hatLeaderLaplacian_def, Matrix.single_apply]
/-- Exact block Laplacian formula for Gluing Construction 2 (`CarlettiEtAlV2.tex:564-572`). -/
theorem directedLaplacian_leaderGlueAdjacency {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Ring R]
    (A₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (A₂ : Matrix V₂ V₂ R) (q : V₂) :
    directedLaplacian (leaderGlueAdjacency A₁ A₂ q) =
      Matrix.fromBlocks (hatLeaderLaplacian (directedLaplacian A₁))
        (Matrix.single (Sum.inl 0) q 1) 0 (directedLaplacian A₂) := by
  rw [leaderGlueAdjacency_eq_glueDirectedNetworks, directedLaplacian_glueDirectedNetworks,
    hatLeaderLaplacian_def]
/-- Subtracting `1` at `(0, 0)` of a zero-leader-row matrix shifts `0 ↦ -1`. -/
theorem charpoly_hatLeaderLaplacian {V₁ R : Type*} [Fintype V₁] [DecidableEq V₁] [CommRing R]
    (L₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (hrow : ∀ j, L₁ (Sum.inl 0) j = 0) :
    let L₁_sub : Matrix V₁ V₁ R := L₁.submatrix Sum.inr Sum.inr
    L₁.charpoly = Polynomial.X * L₁_sub.charpoly ∧
      (hatLeaderLaplacian L₁).charpoly = (Polynomial.X + 1) * L₁_sub.charpoly := by
  dsimp only
  have hL₁ : L₁ = Matrix.fromBlocks 0 0 (L₁.submatrix Sum.inr Sum.inl)
      (L₁.submatrix Sum.inr Sum.inr) := by ext (i | i) (j | j) <;> simp [Fin.eq_zero, hrow]
  have hhat : hatLeaderLaplacian L₁ = Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) R) 0
      (L₁.submatrix Sum.inr Sum.inl) (L₁.submatrix Sum.inr Sum.inr) := by
    ext (i | i) (j | j) <;> simp [Fin.eq_zero, hrow]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hL₁]
    rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin, pow_one]
  · rw [hhat, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix, sub_eq_add_neg]
/-- Characteristic polynomial of `directedLaplacian (leaderGlueAdjacency A₁ A₂ q)`. -/
theorem charpoly_directedLaplacian_leaderGlueAdjacency {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [CommRing R]
    (A₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (A₂ : Matrix V₂ V₂ R) (q : V₂) :
    (directedLaplacian (leaderGlueAdjacency A₁ A₂ q)).charpoly =
      (hatLeaderLaplacian (directedLaplacian A₁)).charpoly * (directedLaplacian A₂).charpoly := by
  rw [directedLaplacian_leaderGlueAdjacency, Matrix.charpoly_fromBlocks_zero₂₁]
/-- Upper unitriangular block shear matrix `Matrix.fromBlocks 1 X 0 1`. -/
def upperBlockUnit {m n R : Type*} [DecidableEq m] [DecidableEq n] [Ring R]
    (X : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 X 0 1
/-- Definitional unfolding of `upperBlockUnit`. -/
theorem upperBlockUnit_def {m n R : Type*} [DecidableEq m] [DecidableEq n] [Ring R]
    (X : Matrix m n R) : upperBlockUnit X = Matrix.fromBlocks 1 X 0 1 := by rfl
/-- Entrywise evaluation of `upperBlockUnit`. -/
@[simp, grind =] theorem upperBlockUnit_apply {m n R : Type*} [DecidableEq m] [DecidableEq n]
    [Ring R] (X : Matrix m n R) (x y : m ⊕ n) :
    upperBlockUnit X x y = Matrix.fromBlocks 1 X 0 1 x y := by rfl
/-- Right-inverse identity `upperBlockUnit X * upperBlockUnit (-X) = 1`. -/
theorem upperBlockUnit_mul_inv {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Ring R] (X : Matrix m n R) : upperBlockUnit X * upperBlockUnit (-X) = 1 := by
  rw [upperBlockUnit_def, upperBlockUnit_def, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]
/-- Left-inverse identity `upperBlockUnit (-X) * upperBlockUnit X = 1`. -/
theorem upperBlockUnit_inv_mul {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Ring R] (X : Matrix m n R) : upperBlockUnit (-X) * upperBlockUnit X = 1 := by
  simpa using upperBlockUnit_mul_inv (-X)
/-- **Block-diagonal similarity via Sylvester–Rosenblum**: when `IsCoprime A.charpoly B.charpoly`,
`X := (Matrix.sylvesterEquivOfIsCoprimeCharpoly A B hcop).symm (-C)` conjugates
`Matrix.fromBlocks A C 0 B` to `Matrix.fromBlocks A 0 0 B`. -/
theorem fromBlocks_upper_similar_blockDiagonal_of_isCoprime_charpoly {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R)
    (hcop : IsCoprime A.charpoly B.charpoly) :
    let X := (Matrix.sylvesterEquivOfIsCoprimeCharpoly A B hcop).symm (-C)
    upperBlockUnit (-X) * Matrix.fromBlocks A C 0 B * upperBlockUnit X =
      Matrix.fromBlocks A 0 0 B := by
  intro X
  have hsol : A * X - X * B = -C := by
    simpa only [Matrix.sylvesterEquivOfIsCoprimeCharpoly_apply] using
      (Matrix.sylvesterEquivOfIsCoprimeCharpoly A B hcop).apply_symm_apply (-C)
  rw [upperBlockUnit_def, upperBlockUnit_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  congr 1 <;> simp only [one_mul, Matrix.mul_zero, add_zero, Matrix.one_mul, Matrix.neg_mul,
    Matrix.mul_one, Matrix.zero_mul, zero_add]
  calc A * X + (C + -(X * B)) = (A * X - X * B) + C := by abel
    _ = 0 := by rw [hsol, neg_add_cancel]
/-- **Similarity of leader-glued Laplacian to block-diagonal form**. -/
theorem leaderGlueLaplacian_similar_blockDiagonal {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [CommRing R]
    (A₁ : Matrix (Fin 1 ⊕ V₁) (Fin 1 ⊕ V₁) R) (A₂ : Matrix V₂ V₂ R) (q : V₂)
    (hcop : IsCoprime (hatLeaderLaplacian (directedLaplacian A₁)).charpoly
      (directedLaplacian A₂).charpoly) :
    ∃ P Pinv : Matrix ((Fin 1 ⊕ V₁) ⊕ V₂) ((Fin 1 ⊕ V₁) ⊕ V₂) R,
      Pinv * P = 1 ∧ P * Pinv = 1 ∧
        Pinv * directedLaplacian (leaderGlueAdjacency A₁ A₂ q) * P =
          Matrix.fromBlocks (hatLeaderLaplacian (directedLaplacian A₁)) 0 0
            (directedLaplacian A₂) := by
  let X := (Matrix.sylvesterEquivOfIsCoprimeCharpoly
    (hatLeaderLaplacian (directedLaplacian A₁)) (directedLaplacian A₂) hcop).symm
    (-Matrix.single (Sum.inl 0 : Fin 1 ⊕ V₁) q (1 : R))
  refine ⟨upperBlockUnit X, upperBlockUnit (-X), upperBlockUnit_inv_mul X,
    upperBlockUnit_mul_inv X, ?_⟩
  rw [directedLaplacian_leaderGlueAdjacency]
  exact fromBlocks_upper_similar_blockDiagonal_of_isCoprime_charpoly _ _ _ hcop

private lemma finrank_genEigenspace_of_conj {V W K : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (f : Module.End K V)
    (g : Module.End K W) (hconj : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) (μ : K) (k : ℕ) :
    Module.finrank K (Module.End.genEigenspace f μ k) =
      Module.finrank K (Module.End.genEigenspace g μ k) := by
  have h1 : e.toLinearMap ∘ₗ (f - μ • 1) = (g - μ • 1) ∘ₗ e.toLinearMap := by
    ext x; have hx := LinearMap.congr_fun hconj x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul] at hx ⊢; rw [hx]
  have hpow : ∀ n : ℕ, e.toLinearMap ∘ₗ (f - μ • 1) ^ n = ((g - μ • 1) ^ n) ∘ₗ e.toLinearMap :=
    fun n ↦ by induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h1,
        ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← pow_succ]
  have hiff (x : V) :
      x ∈ Module.End.genEigenspace f μ k ↔ e x ∈ Module.End.genEigenspace g μ k := by
    simp only [Module.End.genEigenspace_nat, LinearMap.mem_ker]
    have hx := LinearMap.congr_fun (hpow k) x; dsimp at hx
    exact ⟨fun h ↦ by rw [← hx, h, map_zero], fun h ↦ e.injective (by rw [hx, h, map_zero])⟩
  exact (LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨e x.1, (hiff x.1).mp x.2⟩,
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
     fun y ↦ ⟨⟨e.symm y.1, (hiff _).mpr (by simp)⟩, by ext; simp⟩⟩).finrank_eq

/-- **Jordan-block and generalized-eigenspace preservation**: any matrix `M` similar to
`Matrix.fromBlocks A 0 0 B` over a field `K` has the same generalized eigenspace dimensions as
`A ⊕ B` for every eigenvalue `μ` and index `k`. -/
theorem finrank_genEigenspace_of_similar_fromBlocks {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K]
    (M : Matrix (m ⊕ n) (m ⊕ n) K) (A : Matrix m m K) (B : Matrix n n K)
    (P Pinv : Matrix (m ⊕ n) (m ⊕ n) K) (hPP : Pinv * P = 1) (hPP' : P * Pinv = 1)
    (hsim : Pinv * M * P = Matrix.fromBlocks A 0 0 B) (μ : K) (k : ℕ) :
    Module.finrank K (Module.End.genEigenspace M.mulVecLin μ k) =
      Module.finrank K (Module.End.genEigenspace A.mulVecLin μ k) +
        Module.finrank K (Module.End.genEigenspace B.mulVecLin μ k) := by
  let eP : (m ⊕ n → K) ≃ₗ[K] (m ⊕ n → K) := LinearEquiv.ofLinearMap Pinv.mulVecLin P.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, hPP, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, hPP', Matrix.mulVecLin_one])
  have hconjP : eP.toLinearMap ∘ₗ M.mulVecLin =
      (Matrix.fromBlocks A 0 0 B).mulVecLin ∘ₗ eP.toLinearMap := by
    change Pinv.mulVecLin ∘ₗ M.mulVecLin = (Matrix.fromBlocks A 0 0 B).mulVecLin ∘ₗ Pinv.mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← hsim, Matrix.mul_assoc, hPP',
      Matrix.mul_one]
  let eSum : (m ⊕ n → K) ≃ₗ[K] (m → K) × (n → K) :=
    { toFun := fun x ↦ (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j)),
      invFun := fun uv ↦ Sum.elim uv.1 uv.2, left_inv := fun _ ↦ by ext (i | j) <;> rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hconjS : eSum.toLinearMap ∘ₗ (Matrix.fromBlocks A 0 0 B).mulVecLin =
      (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ eSum.toLinearMap := by
    ext x <;> simp [eSum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hprod : Module.End.genEigenspace (A.mulVecLin.prodMap B.mulVecLin) μ k =
      (Module.End.genEigenspace A.mulVecLin μ k).prod
        (Module.End.genEigenspace B.mulVecLin μ k) := by
    have hpow : ∀ r : ℕ, (A.mulVecLin.prodMap B.mulVecLin - μ • 1) ^ r =
        ((A.mulVecLin - μ • 1) ^ r).prodMap ((B.mulVecLin - μ • 1) ^ r) := fun r ↦ by
      induction r with
      | zero => ext x <;> rfl
      | succ r ih => rw [pow_succ, ih, pow_succ, pow_succ]; ext x <;> simp
    ext x; simp [Module.End.genEigenspace_nat, LinearMap.mem_ker, hpow]
  let eProd : ↥((Module.End.genEigenspace A.mulVecLin μ k).prod
        (Module.End.genEigenspace B.mulVecLin μ k)) ≃ₗ[K]
      Module.End.genEigenspace A.mulVecLin μ k × Module.End.genEigenspace B.mulVecLin μ k :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩),
      invFun := fun xy ↦ ⟨(xy.1.1, xy.2.1), xy.1.2, xy.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [finrank_genEigenspace_of_conj eP _ _ hconjP, finrank_genEigenspace_of_conj eSum _ _ hconjS,
    hprod, eProd.finrank_eq, Module.finrank_prod]
end LeaderToLeaderGluing

section BenchmarkInstantiations
/-- Jordan-block specification for Fig. `\ref{fig:figuremi}` (`CarlettiEtAlV2.tex:534-541`). -/
def fig5Specs : Fin 3 → ℝ × ℕ := ![(-2, 2), (-3, 3), (-4, 1)]
/-- Definitional unfolding of `fig5Specs`. -/
theorem fig5Specs_def : fig5Specs = ![(-2, 2), (-3, 3), (-4, 1)] := by rfl
/-- Evaluation of `fig5Specs`. -/
@[simp, grind =] theorem fig5Specs_apply (j : Fin 3) :
    fig5Specs j = ![(-2, 2), (-3, 3), (-4, 1)] j := by rfl
/-- `fig5Specs` defines a $7$-node non-negative network realizing
`constructedLaplacian fig5Specs 1`. -/
theorem fig5_network_valid :
    Fintype.card (RootedBlockNode fig5Specs) = 7 ∧
      (∀ u v, 0 ≤ constructedAdjacency fig5Specs 1 u v) ∧
      directedLaplacian (constructedAdjacency fig5Specs 1) = constructedLaplacian fig5Specs 1 :=
  ⟨by rw [card_rootedBlockNode, Fin.sum_univ_three]; norm_num [fig5Specs],
   constructedAdjacency_nonneg fig5Specs 1 zero_le_one
     (fun j ↦ by fin_cases j <;> norm_num [fig5Specs]),
   directedLaplacian_constructedAdjacency fig5Specs 1⟩
private lemma charpoly_oneBlock_adj {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ) :
    (directedLaplacian (constructedAdjacency specs a)).charpoly =
      Polynomial.X * ∏ j : Fin s, (Polynomial.X - Polynomial.C (specs j).1) ^ (specs j).2 := by
  rw [directedLaplacian_constructedAdjacency, charpoly_constructedLaplacian]
/-- **Joint intended-domain non-vacuity and Brusselator instability** for `fig5Specs` ($a=1$)
and $b = 3.92, c = 3, D_u = 0.2, D_v = 0.8$ at $\Lambda = -4$. -/
theorem fig5_and_brusselator_joint_instability :
    let A := constructedAdjacency fig5Specs 1
    let L := directedLaplacian A
    let J₀ := brusselatorJacobian (392 / 100 : ℝ) 3
    let D_u : ℝ := 1 / 5
    let D_v : ℝ := 4 / 5
    (∀ u v, 0 ≤ A u v) ∧ L = constructedLaplacian fig5Specs 1 ∧ L.charpoly.IsRoot (-4) ∧
      J₀.trace < 0 ∧ 0 < J₀.det ∧
      (instabilityPolyS2 J₀ D_u D_v).eval (-4) * 0 ^ 2 <
        -(instabilityPolyS1 J₀ D_u D_v).eval (-4) ∧
      ∃ μ : ℂ, (dispersionMatrix (J₀.map Complex.ofReal)
        ((diffusionMatrix D_u D_v).map Complex.ofReal) (-4)).charpoly.IsRoot μ ∧ 0 < μ.re := by
  have hroot : (directedLaplacian (constructedAdjacency fig5Specs 1)).charpoly.IsRoot (-4) := by
    rw [charpoly_oneBlock_adj, Polynomial.IsRoot.def, Fin.prod_univ_three]; simp [fig5Specs_apply]
  obtain ⟨htr, hdet, hpoly, hμ⟩ := brusselator_benchmark_unstable_at_neg_four
  exact ⟨fig5_network_valid.2.1, fig5_network_valid.2.2, hroot, htr, hdet, hpoly, hμ⟩
private lemma isCoprime_X_add_C {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (Polynomial.X + Polynomial.C a) (Polynomial.X + Polynomial.C b) := by
  refine ⟨Polynomial.C (a - b)⁻¹, -Polynomial.C (a - b)⁻¹, ?_⟩
  have h : Polynomial.C (a - b)⁻¹ * (Polynomial.X + Polynomial.C a) +
      -Polynomial.C (a - b)⁻¹ * (Polynomial.X + Polynomial.C b) =
      Polynomial.C ((a - b)⁻¹ * (a - b)) := by rw [map_mul, map_sub]; ring
  rw [h, inv_mul_cancel₀ (sub_ne_zero.mpr hab), map_one]
/-- **10-node glued defective network matching Fig. `\ref{fig:Reginst}`**: gluing `(0, -1)` and
`(0, -1^5, -4^2)` ($a = 1/2$) yields charpoly $X^2 (X + 1)^5 (X + 2) (X + 4)^2$ and Brusselator
Turing instability at $\Lambda = -4$. -/
theorem regInst_glued_and_brusselator_joint_instability :
    let specs₁ : Fin 1 → ℝ × ℕ := ![(-1, 1)]
    let specs₂ : Fin 2 → ℝ × ℕ := ![(-1, 5), (-4, 2)]
    let A₁ := constructedAdjacency specs₁ (1 / 2)
    let A₂ := constructedAdjacency specs₂ (1 / 2)
    let p : RootedBlockNode specs₁ := Sum.inr ⟨0, ⟨0, by norm_num [specs₁]⟩⟩
    let A := glueDirectedNetworks A₁ A₂ p (Sum.inl 0) 1
    let L := directedLaplacian A
    let J₀ := brusselatorJacobian (392 / 100 : ℝ) 3
    Fintype.card (RootedBlockNode specs₁ ⊕ RootedBlockNode specs₂) = 10 ∧
      (∀ u v, 0 ≤ A u v) ∧
      L.charpoly =
        Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 5 * (Polynomial.X + 2) * (Polynomial.X + 4) ^ 2 ∧
      2 ≤ L.charpoly.rootMultiplicity 0 ∧ 2 ≤ L.charpoly.rootMultiplicity (-4) ∧
      J₀.trace < 0 ∧ 0 < J₀.det ∧
      (instabilityPolyS2 J₀ (1 / 5) (4 / 5)).eval (-4) * 0 ^ 2 <
        -(instabilityPolyS1 J₀ (1 / 5) (4 / 5)).eval (-4) := by
  intro specs₁ specs₂ A₁ A₂ p A L J₀
  have hcard : Fintype.card (RootedBlockNode specs₁ ⊕ RootedBlockNode specs₂) = 10 := by
    simp [Fin.sum_univ_two, specs₁, specs₂]
  have hAnonneg := glueDirectedNetworks_nonneg (constructedAdjacency_nonneg specs₁ (1 / 2)
    (by norm_num) (fun j ↦ by fin_cases j; norm_num [specs₁])) (constructedAdjacency_nonneg specs₂
    (1 / 2) (by norm_num) (fun j ↦ by fin_cases j <;> norm_num [specs₂])) p (Sum.inl 0) zero_le_one
  have hL₂ : (directedLaplacian A₂).charpoly =
      Polynomial.X * (Polynomial.X + 1) ^ 5 * (Polynomial.X + 4) ^ 2 := by
    rw [charpoly_oneBlock_adj, Fin.prod_univ_two]
    simp [specs₂, sub_neg_eq_add, Polynomial.C_ofNat, mul_assoc]
  have hL₁ : (directedLaplacian A₁ - Matrix.single p p 1).charpoly =
      Polynomial.X * (Polynomial.X + 2) := by
    let M := directedLaplacian A₁ - Matrix.single p p 1
    let e : RootedBlockNode specs₁ ≃ Fin 2 :=
      { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), invFun := fun i ↦ if i = 0 then Sum.inl 0 else p
        left_inv := fun
          | Sum.inl i => by simp [Fin.eq_zero i]
          | Sum.inr ⟨j, r⟩ => by
              obtain rfl := Fin.eq_zero j
              have hr : r = ⟨0, by norm_num [specs₁]⟩ :=
                Fin.ext (by have h := r.2; norm_num [specs₁] at h; omega)
              subst hr; simp [p]
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    have h00 : M (e.symm 0) (e.symm 0) = 0 := by
      simp [M, e, A₁, directedLaplacian_constructedAdjacency, constructedLaplacian_eq_fromBlocks]
    have h01 : M (e.symm 0) (e.symm 1) = 0 := by
      simp [M, e, A₁, directedLaplacian_constructedAdjacency, constructedLaplacian_eq_fromBlocks, p]
    have h11 : M (e.symm 1) (e.symm 1) = -2 := by
      have hd := (constructedLaplacian_diag specs₁ (1 / 2)).2 ⟨0, ⟨0, by norm_num [specs₁]⟩⟩
      simp only [M, e, A₁, Matrix.sub_apply, directedLaplacian_constructedAdjacency]
      change constructedLaplacian specs₁ (1 / 2) p p - Matrix.single p p 1 p p = -2
      rw [Matrix.single_apply_same]; dsimp only [p] at hd ⊢; rw [hd]; norm_num [specs₁]
    change M.charpoly = _; rw [← Matrix.charpoly_reindex e M, Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, h00, h01, h11, Polynomial.C_ofNat]
  have hcp : L.charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 5 * (Polynomial.X + 2) * (Polynomial.X + 4) ^ 2 := by
    change (directedLaplacian (glueDirectedNetworks A₁ A₂ p (Sum.inl 0) 1)).charpoly = _
    rw [charpoly_directedLaplacian_glueDirectedNetworks, hL₁, hL₂]; ring
  have hm0 : 2 ≤ L.charpoly.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic L).ne_zero, map_zero, sub_zero,
      hcp]; exact ⟨(Polynomial.X + 1) ^ 5 * (Polynomial.X + 2) * (Polynomial.X + 4) ^ 2, by ring⟩
  have hm4 : 2 ≤ L.charpoly.rootMultiplicity (-4) := by
    rw [Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic L).ne_zero, hcp, map_neg,
      sub_neg_eq_add, Polynomial.C_ofNat]
    exact ⟨Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 5 * (Polynomial.X + 2), by ring⟩
  obtain ⟨htr, hdet, hpoly, _⟩ := brusselator_benchmark_unstable_at_neg_four
  exact ⟨hcard, hAnonneg, hcp, hm0, hm4, htr, hdet, hpoly⟩
/-- **Concrete Gluing Construction 2 witness**: gluing `(0, -2^2)` and `(0, -4^2)` via
`leaderGlueAdjacency` gives coprime shifted charpolys and preserves generalized eigenspaces. -/
theorem leaderGlue_defective_witness :
    let specs₁ : Fin 1 → ℝ × ℕ := ![(-2, 2)]
    let specs₂ : Fin 1 → ℝ × ℕ := ![(-4, 2)]
    let A₁ := constructedAdjacency specs₁ 1
    let A₂ := constructedAdjacency specs₂ 1
    let A := leaderGlueAdjacency A₁ A₂ (Sum.inl 0)
    let L := directedLaplacian A
    (∀ u v, 0 ≤ A u v) ∧ L.charpoly =
        (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 * (Polynomial.X * (Polynomial.X + 4) ^ 2) ∧
      ∃ P Pinv, Pinv * P = 1 ∧ P * Pinv = 1 ∧
        Pinv * L * P = Matrix.fromBlocks (hatLeaderLaplacian (directedLaplacian A₁)) 0 0
          (directedLaplacian A₂) ∧
        ∀ (μ : ℝ) (k : ℕ), Module.finrank ℝ (Module.End.genEigenspace L.mulVecLin μ k) =
          Module.finrank ℝ (Module.End.genEigenspace
            (hatLeaderLaplacian (directedLaplacian A₁)).mulVecLin μ k) +
          Module.finrank ℝ (Module.End.genEigenspace (directedLaplacian A₂).mulVecLin μ k) := by
  intro specs₁ specs₂ A₁ A₂ A L
  have hAnonneg := leaderGlueAdjacency_nonneg (constructedAdjacency_nonneg specs₁ 1 zero_le_one
    (fun j ↦ by fin_cases j; norm_num [specs₁])) (constructedAdjacency_nonneg specs₂ 1 zero_le_one
    (fun j ↦ by fin_cases j; norm_num [specs₂])) (Sum.inl 0)
  have hrow₁ : ∀ j, directedLaplacian A₁ (Sum.inl 0) j = 0 := fun j ↦ by
    dsimp only [A₁]; rw [directedLaplacian_constructedAdjacency, constructedLaplacian_eq_fromBlocks]
    cases j with | inl r => simp [Fin.eq_zero r] | inr _ => simp
  have hsub₁ : (directedLaplacian A₁).submatrix Sum.inr Sum.inr =
      Matrix.blockDiagonal' (fun j ↦ paramJordanBlock (specs₁ j).1 1 (specs₁ j).2) := by
    dsimp only [A₁]; rw [directedLaplacian_constructedAdjacency, constructedLaplacian_eq_fromBlocks]
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩; simp
  have hhat_cp : (hatLeaderLaplacian (directedLaplacian A₁)).charpoly =
      (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 := by
    have ⟨hsub, hhat⟩ := charpoly_hatLeaderLaplacian (directedLaplacian A₁) hrow₁
    have hcp₁ : (directedLaplacian A₁).charpoly = Polynomial.X * (Polynomial.X + 2) ^ 2 := by
      rw [charpoly_oneBlock_adj, Fin.prod_univ_one]
      simp [specs₁, sub_neg_eq_add, Polynomial.C_ofNat]
    rw [hcp₁, hsub₁] at hsub
    rw [hhat, hsub₁, ← mul_left_cancel₀ Polynomial.X_ne_zero hsub.symm]
  have hL₂_cp : (directedLaplacian A₂).charpoly = Polynomial.X * (Polynomial.X + 4) ^ 2 := by
    rw [charpoly_oneBlock_adj, Fin.prod_univ_one]; simp [specs₂, sub_neg_eq_add, Polynomial.C_ofNat]
  have hcop : IsCoprime (hatLeaderLaplacian (directedLaplacian A₁)).charpoly
      (directedLaplacian A₂).charpoly := by
    rw [hhat_cp, hL₂_cp]
    have h10 : IsCoprime (Polynomial.X + 1 : ℝ[X]) Polynomial.X := by
      simpa using isCoprime_X_add_C (a := (1 : ℝ)) (b := 0) (by norm_num)
    have h14 : IsCoprime (Polynomial.X + 1 : ℝ[X]) (Polynomial.X + 4) := by
      simpa [Polynomial.C_ofNat] using isCoprime_X_add_C (a := (1 : ℝ)) (b := 4) (by norm_num)
    have h20 : IsCoprime (Polynomial.X + 2 : ℝ[X]) Polynomial.X := by
      simpa [Polynomial.C_ofNat] using isCoprime_X_add_C (a := (2 : ℝ)) (b := 0) (by norm_num)
    have h24 : IsCoprime (Polynomial.X + 2 : ℝ[X]) (Polynomial.X + 4) := by
      simpa [Polynomial.C_ofNat] using isCoprime_X_add_C (a := (2 : ℝ)) (b := 4) (by norm_num)
    exact (h10.mul_right (h14.pow_right (n := 2))).mul_left
      ((h20.mul_right (h24.pow_right (n := 2))).pow_left (m := 2))
  obtain ⟨P, Pinv, hPP, hPP', hsim⟩ :=
    leaderGlueLaplacian_similar_blockDiagonal A₁ A₂ (Sum.inl 0) hcop
  refine ⟨hAnonneg, ?_, P, Pinv, hPP, hPP', hsim, fun μ k ↦
    finrank_genEigenspace_of_similar_fromBlocks L _ _ P Pinv hPP hPP' hsim μ k⟩
  rw [charpoly_directedLaplacian_leaderGlueAdjacency, hhat_cp, hL₂_cp]
end BenchmarkInstantiations
end
end Papers.arxiv_2305_12930
