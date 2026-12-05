module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Decompositions of \(q\)-Matroids Using Cyclic Flats", arXiv:2302.02260,
   https://arxiv.org/abs/2302.02260, DOI: https://doi.org/10.1137/23m156358x. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Representable
public import PaperLib.Combinatorics.QMatroid.DirectSum
public import PaperLib.Combinatorics.QMatroid.PartialSpread
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Representable Q-Matroids and Block-Diagonal Direct Sums

This module formalizes the interaction between block-diagonal matrix representations and direct
sums of $q$-matroids, together with the binary/octonary example over $\mathbb{F}_2$ and
$\mathbb{F}_{2^3}$.

## Main declarations

- Block-diagonal matrix representations: `blockDiagMatrix`, `sumProdFinEquiv`,
  `ofMatrix_blockDiagMatrix_eq_comap`, `blockDiagProdMapEquiv`, `blockDiag_rk_map_prod`,
  `blockDiag_rank`, `blockDiag_rank_of_fullRowRank`, `blockDiag_isFlat_of_prod`,
  `blockDiag_isOpen_of_prod`, `blockDiag_isCyclicFlat_of_prod`,
  `blockDiag_isCyclicFlat_of_directSum`, `directSum_isIndep_of_blockDiag`.
- Field extension $\mathbb{F}_{2^3} / \mathbb{F}_2$ and matrices: `f27Poly`,
  `irreducible_f27Poly`, `GF8`, `ω8`, `f27_G1`, `f27_G2`, `f27_G`, `f27_M1`, `f27_M2`, `f27_N`,
  `f27_M`, and ambient rank theorems `f27_M1_rank`, `f27_M2_rank`, `f27_N_rank`, `f27_M_rank`.
- Partial 2-spread structure of `f27_M2`: `f27_W1`, `f27_W2`, `f27_W3`, `f27_spread`,
  `f27_spread_isPartialSpread`, `f27_spread_ncard`, `f27_M2_eq_ofPartialTwoSpread`,
  `f27_M2_isCyclicFlat_iff`.
- Cyclic-flat and direct-sum structure of `f27_M1` and `f27_M`: `f27_Z1`, `f27_M1_rk_Z1`,
  `f27_M1_closure_bot`, `f27_M1_isCyclicFlat_Z1`, `f27_M1_cyc_top`, `f27_M1_isCyclicFlat_iff`,
  `f27_M1_isEquiv_uniform_directSum`, `f27_M_isCyclicFlat_iff`, `f27_M_cyc_top`.
- Cyclic core and separation of `f27_N`: `f27_H6`, `f27_N_closure_bot`, `f27_N_rk_H6`,
  `f27_N_isCyclicFlat_H6`, `f27_N_not_mem_cyc_top`, `f27_N_cyc_top`, `f27_N_finrank_cyc_top`,
  `f27_sepPlane`, `f27_sepPlane_not_isIndep_N`, `f27_sepPlane_isIndep_M`, `f27_N_ne_mapEquiv_M`.

## Source correspondence

In `DirectSumCyclicFlats1.tex`:
- `T-CycFlatsDSGG`: `blockDiagMatrix`, `sumProdFinEquiv`, `blockDiag_isFlat_of_prod`,
  `blockDiag_isOpen_of_prod`, `blockDiag_isCyclicFlat_of_directSum`,
  `directSum_isIndep_of_blockDiag`.
- `E-F27` and `E-F27Cont` (1)–(4): `f27Poly`, `GF8`, `ω8`, `f27_G1`, `f27_G2`, `f27_G`, `f27_M1`,
  `f27_M2`, `f27_N`, `f27_M`, `f27_M2_eq_ofPartialTwoSpread`, `f27_M1_cyc_top`,
  `f27_M1_isEquiv_uniform_directSum`, `f27_N_closure_bot`, `f27_N_finrank_cyc_top`,
  `f27_N_ne_mapEquiv_M`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02260

open Submodule

/-! ### 1. Block-Diagonal Matrix Representations and Direct Sums -/

section BlockDiag

/-- The block-diagonal matrix `diag(G₁, G₂)` indexed by `Fin (a₁ + a₂) × Fin (n₁ + n₂)`. -/
def blockDiagMatrix {K : Type*} [Zero K] {a₁ a₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K) :
    Matrix (Fin (a₁ + a₂)) (Fin (n₁ + n₂)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G₁ 0 0 G₂)

/-- Unfolded definition of `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {K : Type*} [Zero K] {a₁ a₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K) :
    blockDiagMatrix G₁ G₂ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G₁ 0 0 G₂) := rfl

/-- Top-left block evaluation of `blockDiagMatrix`. -/
@[simp, grind =] theorem blockDiagMatrix_apply_castAdd_castAdd {K : Type*} [Zero K]
    {a₁ a₂ n₁ n₂ : ℕ} (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    (i : Fin a₁) (j : Fin n₁) :
    blockDiagMatrix G₁ G₂ (Fin.castAdd a₂ i) (Fin.castAdd n₂ j) = G₁ i j := by
  simp [blockDiagMatrix, ← finSumFinEquiv_apply_left]

/-- Top-right block evaluation of `blockDiagMatrix`. -/
@[simp, grind =] theorem blockDiagMatrix_apply_castAdd_natAdd {K : Type*} [Zero K]
    {a₁ a₂ n₁ n₂ : ℕ} (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    (i : Fin a₁) (j : Fin n₂) :
    blockDiagMatrix G₁ G₂ (Fin.castAdd a₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [blockDiagMatrix, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

/-- Bottom-left block evaluation of `blockDiagMatrix`. -/
@[simp, grind =] theorem blockDiagMatrix_apply_natAdd_castAdd {K : Type*} [Zero K]
    {a₁ a₂ n₁ n₂ : ℕ} (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    (i : Fin a₂) (j : Fin n₁) :
    blockDiagMatrix G₁ G₂ (Fin.natAdd a₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [blockDiagMatrix, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

/-- Bottom-right block evaluation of `blockDiagMatrix`. -/
@[simp, grind =] theorem blockDiagMatrix_apply_natAdd_natAdd {K : Type*} [Zero K]
    {a₁ a₂ n₁ n₂ : ℕ} (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    (i : Fin a₂) (j : Fin n₂) :
    blockDiagMatrix G₁ G₂ (Fin.natAdd a₁ i) (Fin.natAdd n₁ j) = G₂ i j := by
  simp [blockDiagMatrix, ← finSumFinEquiv_apply_right]

/-- Canonical `F`-linear coordinate concatenation
`((Fin n₁ → F) × (Fin n₂ → F)) ≃ₗ[F] (Fin (n₁ + n₂) → F)`. -/
def sumProdFinEquiv (F : Type*) [Semiring F] (n₁ n₂ : ℕ) :
    ((Fin n₁ → F) × (Fin n₂ → F)) ≃ₗ[F] (Fin (n₁ + n₂) → F) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F).symm.trans
    (LinearEquiv.piCongrLeft F (fun _ ↦ F) finSumFinEquiv)

/-- Unfolded definition of `sumProdFinEquiv`. -/
theorem sumProdFinEquiv_def (F : Type*) [Semiring F] (n₁ n₂ : ℕ) :
    sumProdFinEquiv F n₁ n₂ =
      (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F).symm.trans
        (LinearEquiv.piCongrLeft F (fun _ ↦ F) finSumFinEquiv) := rfl

/-- Left-block coordinate evaluation of `sumProdFinEquiv`. -/
@[simp, grind =] theorem sumProdFinEquiv_apply_castAdd {F : Type*} [Semiring F]
    {n₁ n₂ : ℕ} (x₁ : Fin n₁ → F) (x₂ : Fin n₂ → F) (i : Fin n₁) :
    sumProdFinEquiv F n₁ n₂ (x₁, x₂) (Fin.castAdd n₂ i) = x₁ i := by
  rw [sumProdFinEquiv_def, LinearEquiv.trans_apply, ← finSumFinEquiv_apply_left]
  exact congrFun ((LinearEquiv.piCongrLeft F (fun _ ↦ F) finSumFinEquiv).symm_apply_apply
    ((LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F).symm (x₁, x₂))) (Sum.inl i)

/-- Right-block coordinate evaluation of `sumProdFinEquiv`. -/
@[simp, grind =] theorem sumProdFinEquiv_apply_natAdd {F : Type*} [Semiring F]
    {n₁ n₂ : ℕ} (x₁ : Fin n₁ → F) (x₂ : Fin n₂ → F) (j : Fin n₂) :
    sumProdFinEquiv F n₁ n₂ (x₁, x₂) (Fin.natAdd n₁ j) = x₂ j := by
  rw [sumProdFinEquiv_def, LinearEquiv.trans_apply, ← finSumFinEquiv_apply_right]
  exact congrFun ((LinearEquiv.piCongrLeft F (fun _ ↦ F) finSumFinEquiv).symm_apply_apply
    ((LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F).symm (x₁, x₂))) (Sum.inr j)

/-- Inverse evaluation of `sumProdFinEquiv`. -/
@[simp, grind =] theorem sumProdFinEquiv_symm_apply {F : Type*} [Semiring F]
    {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → F) :
    (sumProdFinEquiv F n₁ n₂).symm x =
      (fun i ↦ x (Fin.castAdd n₂ i), fun j ↦ x (Fin.natAdd n₁ j)) := by
  apply (sumProdFinEquiv F n₁ n₂).injective
  rw [LinearEquiv.apply_symm_apply]
  ext k; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  cases s with
  | inl i => rw [finSumFinEquiv_apply_left, sumProdFinEquiv_apply_castAdd]
  | inr j => rw [finSumFinEquiv_apply_right, sumProdFinEquiv_apply_natAdd]

private lemma sumProdFinEquiv_symm_eq_trans {F : Type*} [Semiring F] (n₁ n₂ : ℕ) :
    (sumProdFinEquiv F n₁ n₂).symm =
      (LinearEquiv.funCongrLeft F F finSumFinEquiv).trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F) := by
  ext x i <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private lemma map_sumProdFinEquiv_top (F : Type*) [Semiring F] (n₁ n₂ : ℕ) :
    ((⊤ : Submodule F (Fin n₁ → F)).prod (⊤ : Submodule F (Fin n₂ → F))).map
      (sumProdFinEquiv F n₁ n₂).toLinearMap = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    ⟨(sumProdFinEquiv F n₁ n₂).symm x, ⟨Submodule.mem_top, Submodule.mem_top⟩,
      (sumProdFinEquiv F n₁ n₂).apply_symm_apply x⟩

section GeneralField

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {a₁ a₂ n₁ n₂ : ℕ}

private lemma matrixToLinearMap_blockDiagMatrix_castAdd
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    (x : Fin (n₁ + n₂) → F) (i : Fin a₁) :
    QMatroid.matrixToLinearMap F (blockDiagMatrix G₁ G₂) x (Fin.castAdd a₂ i) =
      QMatroid.matrixToLinearMap F G₁ (fun j ↦ x (Fin.castAdd n₂ j)) i := by
  simp [QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

private lemma matrixToLinearMap_blockDiagMatrix_natAdd
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    (x : Fin (n₁ + n₂) → F) (i : Fin a₂) :
    QMatroid.matrixToLinearMap F (blockDiagMatrix G₁ G₂) x (Fin.natAdd a₁ i) =
      QMatroid.matrixToLinearMap F G₂ (fun j ↦ x (Fin.natAdd n₁ j)) i := by
  simp [QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- The $q$-matroid represented by `blockDiagMatrix G₁ G₂` equals the pullback of the product-map
representation along `(sumProdFinEquiv F n₁ n₂).symm`. -/
theorem ofMatrix_blockDiagMatrix_eq_comap
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K) :
    QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂) =
      (QMatroid.ofLinearMap K
        ((QMatroid.matrixToLinearMap F G₁).prodMap (QMatroid.matrixToLinearMap F G₂))).comap
        (sumProdFinEquiv F n₁ n₂).symm := by
  rw [blockDiagMatrix_def, ← QMatroid.ofMatrix_reindex, QMatroid.ofMatrix_fromBlocks_eq_comap,
    ← QMatroid.comap_trans, sumProdFinEquiv_symm_eq_trans]

/-- Bundled linear equivalence between the product-map representation of `(G₁, G₂)` and the
block-diagonal representation `ofMatrix F (blockDiagMatrix G₁ G₂)` via `sumProdFinEquiv`. -/
noncomputable def blockDiagProdMapEquiv
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K) :
    (QMatroid.ofLinearMap K
      ((QMatroid.matrixToLinearMap F G₁).prodMap (QMatroid.matrixToLinearMap F G₂))).Equiv
      (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)) where
  toLinearEquiv := sumProdFinEquiv F n₁ n₂
  map_rk' V := by
    rw [ofMatrix_blockDiagMatrix_eq_comap, QMatroid.comap_rk_apply]
    congr 1; rw [← Submodule.map_comp]; ext x; simp

/-- The underlying linear equivalence of `blockDiagProdMapEquiv` is `sumProdFinEquiv`. -/
@[simp] theorem blockDiagProdMapEquiv_toLinearEquiv
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K) :
    (blockDiagProdMapEquiv (F := F) G₁ G₂).toLinearEquiv = sumProdFinEquiv F n₁ n₂ := rfl

/-- Rank of a product subspace under `blockDiagMatrix G₁ G₂`. -/
theorem blockDiag_rk_map_prod
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    (V₁ : Submodule F (Fin n₁ → F)) (V₂ : Submodule F (Fin n₂ → F)) :
    (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)).rk
        ((V₁.prod V₂).map (sumProdFinEquiv F n₁ n₂).toLinearMap) =
      (QMatroid.ofMatrix F G₁).rk V₁ + (QMatroid.ofMatrix F G₂).rk V₂ := by
  rw [← blockDiagProdMapEquiv_toLinearEquiv (F := F) G₁ G₂,
    (blockDiagProdMapEquiv (F := F) G₁ G₂).map_rk (V₁.prod V₂),
    QMatroid.ofLinearMap_prodMap_rk_prod, ← QMatroid.ofMatrix_def, ← QMatroid.ofMatrix_def]

/-- Ambient rank of the block-diagonal representation `ofMatrix F (blockDiagMatrix G₁ G₂)`. -/
theorem blockDiag_rank
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K) :
    (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)).rank = G₁.rank + G₂.rank := by
  rw [QMatroid.rank_def, ← map_sumProdFinEquiv_top F n₁ n₂, blockDiag_rk_map_prod,
    ← QMatroid.rank_def, ← QMatroid.rank_def, QMatroid.ofMatrix_rank, QMatroid.ofMatrix_rank]

/-- Ambient rank of `ofMatrix F (blockDiagMatrix G₁ G₂)` when `G₁` and `G₂` have full row rank. -/
theorem blockDiag_rank_of_fullRowRank
    {G₁ : Matrix (Fin a₁) (Fin n₁) K} {G₂ : Matrix (Fin a₂) (Fin n₂) K}
    (hG₁ : G₁.rank = a₁) (hG₂ : G₂.rank = a₂) :
    (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)).rank = a₁ + a₂ := by
  rw [blockDiag_rank, hG₁, hG₂]

/-- Product of flats is a flat of the block-diagonal matrix representation. -/
theorem blockDiag_isFlat_of_prod
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    {F₁ : Submodule F (Fin n₁ → F)} {F₂ : Submodule F (Fin n₂ → F)}
    (hF₁ : (QMatroid.ofMatrix F G₁).IsFlat F₁) (hF₂ : (QMatroid.ofMatrix F G₂).IsFlat F₂) :
    (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)).IsFlat
      ((F₁.prod F₂).map (sumProdFinEquiv F n₁ n₂).toLinearMap) := by
  rw [← blockDiagProdMapEquiv_toLinearEquiv (F := F) G₁ G₂,
    (blockDiagProdMapEquiv (F := F) G₁ G₂).map_isFlat_iff (F₁.prod F₂)]
  exact QMatroid.ofLinearMap_prodMap_isFlat_prod (K := K)
    (QMatroid.matrixToLinearMap F G₁) (QMatroid.matrixToLinearMap F G₂)
    (QMatroid.ofMatrix_def (F := F) (K := K) G₁ ▸ hF₁)
    (QMatroid.ofMatrix_def (F := F) (K := K) G₂ ▸ hF₂)

/-- Product of open subspaces is open in the block-diagonal matrix representation. -/
theorem blockDiag_isOpen_of_prod
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    {O₁ : Submodule F (Fin n₁ → F)} {O₂ : Submodule F (Fin n₂ → F)}
    (hO₁ : (QMatroid.ofMatrix F G₁).IsOpen O₁) (hO₂ : (QMatroid.ofMatrix F G₂).IsOpen O₂) :
    (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)).IsOpen
      ((O₁.prod O₂).map (sumProdFinEquiv F n₁ n₂).toLinearMap) := by
  rw [← blockDiagProdMapEquiv_toLinearEquiv (F := F) G₁ G₂,
    (blockDiagProdMapEquiv (F := F) G₁ G₂).map_isOpen_iff (O₁.prod O₂),
    QMatroid.isOpen_iff_forall_codim_one]
  intro D hDO hdim
  exact QMatroid.ofLinearMap_prodMap_rk_codim_one_of_isOpen (K := K)
    (QMatroid.matrixToLinearMap F G₁) (QMatroid.matrixToLinearMap F G₂)
    (QMatroid.ofMatrix_def (F := F) (K := K) G₁ ▸ hO₁)
    (QMatroid.ofMatrix_def (F := F) (K := K) G₂ ▸ hO₂) hDO hdim

/-- Product of cyclic flats is a cyclic flat of the block-diagonal matrix representation. -/
theorem blockDiag_isCyclicFlat_of_prod
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    {Z₁ : Submodule F (Fin n₁ → F)} {Z₂ : Submodule F (Fin n₂ → F)}
    (hZ₁ : (QMatroid.ofMatrix F G₁).IsCyclicFlat Z₁)
    (hZ₂ : (QMatroid.ofMatrix F G₂).IsCyclicFlat Z₂) :
    (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)).IsCyclicFlat
      ((Z₁.prod Z₂).map (sumProdFinEquiv F n₁ n₂).toLinearMap) :=
  ⟨blockDiag_isFlat_of_prod G₁ G₂ hZ₁.isFlat hZ₂.isFlat,
    blockDiag_isOpen_of_prod G₁ G₂ hZ₁.isOpen hZ₂.isOpen⟩

/-- Every cyclic flat of the direct sum embeds as a cyclic flat of the block-diagonal matrix
representation. -/
theorem blockDiag_isCyclicFlat_of_directSum
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    {Z : Submodule F ((Fin n₁ → F) × (Fin n₂ → F))}
    (hZ : ((QMatroid.ofMatrix F G₁).directSum (QMatroid.ofMatrix F G₂)).IsCyclicFlat Z) :
    (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)).IsCyclicFlat
      (Z.map (sumProdFinEquiv F n₁ n₂).toLinearMap) := by
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, rfl⟩ :=
    ((QMatroid.ofMatrix F G₁).directSum_isCyclicFlat_iff (QMatroid.ofMatrix F G₂) Z).mp hZ
  exact blockDiag_isCyclicFlat_of_prod G₁ G₂ hZ₁ hZ₂

/-- Every subspace independent in the block-diagonal matrix representation is independent in the
direct sum. -/
theorem directSum_isIndep_of_blockDiag
    (G₁ : Matrix (Fin a₁) (Fin n₁) K) (G₂ : Matrix (Fin a₂) (Fin n₂) K)
    {I : Submodule F ((Fin n₁ → F) × (Fin n₂ → F))}
    (hI : (QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂)).IsIndep
      (I.map (sumProdFinEquiv F n₁ n₂).toLinearMap)) :
    ((QMatroid.ofMatrix F G₁).directSum (QMatroid.ofMatrix F G₂)).IsIndep I := by
  let M₁ := QMatroid.ofMatrix F G₁; let M₂ := QMatroid.ofMatrix F G₂
  let N := QMatroid.ofMatrix F (blockDiagMatrix G₁ G₂); let e := sumProdFinEquiv F n₁ n₂
  rw [QMatroid.isIndep_iff_forall_isCyclicFlat]; intro Z hZ
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, rfl⟩ := (M₁.directSum_isCyclicFlat_iff M₂ Z).mp hZ
  have hle := (N.isIndep_iff_forall_isCyclicFlat (I.map e.toLinearMap)).mp hI _
    (blockDiag_isCyclicFlat_of_prod G₁ G₂ hZ₁ hZ₂)
  have hdim_eq : Module.finrank F ↥(I ⊓ Z₁.prod Z₂) =
      Module.finrank F ↥(I.map e.toLinearMap ⊓ (Z₁.prod Z₂).map e.toLinearMap) := by
    rw [← Submodule.map_inf e.toLinearMap e.injective]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective (I ⊓ Z₁.prod Z₂)).finrank_eq
  rw [hdim_eq]; refine hle.trans_eq ?_
  rw [blockDiag_rk_map_prod G₁ G₂ Z₁ Z₂, M₁.directSum_rk_prod M₂ Z₁ Z₂]

end GeneralField

end BlockDiag

/-! ### 2. Field Extension `GF8` and Matrices over `ZMod 2` -/

section FieldGF8

/-- The defining irreducible polynomial `X ^ 3 + X + 1` over `ZMod 2`. -/
noncomputable def f27Poly : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1

/-- Unfolded definition of `f27Poly`. -/
theorem f27Poly_def : f27Poly = Polynomial.X ^ 3 + Polynomial.X + 1 := rfl

private lemma monic_f27Poly : f27Poly.Monic := by
  rw [f27Poly_def, add_assoc]
  refine (Polynomial.monic_X_pow 3).add_of_left ?_
  have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).degree ≤ 1 :=
    (Polynomial.degree_add_le _ _).trans (max_le Polynomial.degree_X_le (by simp))
  have h2 : (1 : WithBot ℕ) < (Polynomial.X ^ 3 : Polynomial (ZMod 2)).degree := by
    rw [Polynomial.degree_X_pow]; decide
  exact lt_of_le_of_lt h1 h2

private lemma natDegree_f27Poly : f27Poly.natDegree = 3 := by
  rw [f27Poly_def, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 3
  · rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    omega

/-- `f27Poly = X ^ 3 + X + 1` is irreducible over `ZMod 2`. -/
theorem irreducible_f27Poly : Irreducible f27Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [natDegree_f27Poly]; decide
  · rw [f27Poly_def, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hx
    fin_cases x <;> revert hx <;> decide

instance instFactIrreducibleF27Poly : Fact (Irreducible f27Poly) := ⟨irreducible_f27Poly⟩

/-- The finite field $\mathbb{F}_{2^3} = \mathbb{F}_2[X] / (X^3 + X + 1)$. -/
abbrev GF8 : Type := AdjoinRoot f27Poly

/-- The primitive root $\omega \in \mathbb{F}_{2^3}$ satisfying $\omega^3 + \omega + 1 = 0$. -/
noncomputable def ω8 : GF8 := AdjoinRoot.root f27Poly

/-- Unfolded definition of `ω8`. -/
theorem ω8_def : ω8 = AdjoinRoot.root f27Poly := rfl

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
private lemma zmod_two_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by revert x y; decide

private lemma gf8_add_self (x : GF8) : x + x = 0 := by
  have h2 : (2 : GF8) = 0 := by
    have h := congrArg (algebraMap (ZMod 2) GF8) (by decide : (2 : ZMod 2) = 0)
    simpa only [map_ofNat, map_zero] using h
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma gf8_sub_eq_add (x y : GF8) : x - y = x + y := by
  rw [sub_eq_add_neg]; congr 1
  exact (eq_neg_of_add_eq_zero_left (gf8_add_self y)).symm

/-- Defining cubic relation $\omega^3 = \omega + 1$ in `GF8`. -/
theorem ω8_cube : ω8 ^ 3 = ω8 + 1 := by
  have hroot : Polynomial.aeval ω8 (Polynomial.X ^ 3 + Polynomial.X + 1) = 0 :=
    (AdjoinRoot.aeval_eq f27Poly).trans AdjoinRoot.mk_self
  rw [map_add, map_add, map_pow, map_one, Polynomial.aeval_X] at hroot
  calc ω8 ^ 3 = (ω8 ^ 3 + ω8 + 1) + (ω8 + 1) := by
        calc ω8 ^ 3 = ω8 ^ 3 + 0 + 0 := by simp
          _ = ω8 ^ 3 + (ω8 + ω8) + (1 + 1) := by rw [gf8_add_self ω8, gf8_add_self (1 : GF8)]
          _ = (ω8 ^ 3 + ω8 + 1) + (ω8 + 1) := by ring
    _ = ω8 + 1 := by rw [hroot, zero_add]

/-- Fourth power $\omega^4 = \omega^2 + \omega$ in `GF8`. -/
theorem ω8_pow_four : ω8 ^ 4 = ω8 ^ 2 + ω8 := by
  calc ω8 ^ 4 = ω8 * ω8 ^ 3 := by ring
    _ = ω8 * (ω8 + 1) := by rw [ω8_cube]
    _ = ω8 ^ 2 + ω8 := by ring

/-- Dimension of `GF8` over `ZMod 2`. -/
theorem finrank_gf8 : Module.finrank (ZMod 2) GF8 = 3 := by
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' monic_f27Poly).basis,
    Fintype.card_fin, AdjoinRoot.powerBasis'_dim, natDegree_f27Poly]

private noncomputable def gf8Basis : Module.Basis (Fin 3) (ZMod 2) GF8 :=
  (AdjoinRoot.powerBasis' monic_f27Poly).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim monic_f27Poly).trans natDegree_f27Poly))

private lemma gf8Basis_apply (i : Fin 3) : gf8Basis i = ω8 ^ (i : ℕ) := by
  rw [gf8Basis, Module.Basis.reindex_apply,
    (AdjoinRoot.powerBasis' monic_f27Poly).basis_eq_pow, AdjoinRoot.powerBasis'_gen, ← ω8_def]
  simp

private lemma gf8_eq_zero_iff (a b c : ZMod 2) :
    algebraMap (ZMod 2) GF8 a + algebraMap (ZMod 2) GF8 b * ω8 +
      algebraMap (ZMod 2) GF8 c * ω8 ^ 2 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
  let g : Fin 3 → ZMod 2 := ![a, b, c]
  have hsum : ∑ i : Fin 3, g i • gf8Basis i = 0 := by
    rw [Fin.sum_univ_three]
    simp only [g, gf8Basis_apply, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Algebra.smul_def]
    exact h
  have hli := Fintype.linearIndependent_iff.mp gf8Basis.linearIndependent g hsum
  exact ⟨hli 0, hli 1, hli 2⟩

/-- The $2 \times 3$ generator matrix $G_1$ over `GF8`. -/
noncomputable def f27_G1 : Matrix (Fin 2) (Fin 3) GF8 :=
  Matrix.of ![![1, 0, ω8 ^ 3], ![0, 1, ω8]]

/-- Unfolded definition of `f27_G1`. -/
theorem f27_G1_def : f27_G1 = Matrix.of ![![1, 0, ω8 ^ 3], ![0, 1, ω8]] := rfl

/-- The $2 \times 4$ generator matrix $G_2$ over `GF8`. -/
noncomputable def f27_G2 : Matrix (Fin 2) (Fin 4) GF8 :=
  Matrix.of ![![1, 0, ω8 ^ 3, ω8], ![0, 1, ω8 ^ 4, ω8 ^ 2]]

/-- Unfolded definition of `f27_G2`. -/
theorem f27_G2_def : f27_G2 = Matrix.of ![![1, 0, ω8 ^ 3, ω8], ![0, 1, ω8 ^ 4, ω8 ^ 2]] := rfl

/-- The $4 \times 7$ block-diagonal generator matrix $G = \mathrm{diag}(G_1, G_2)$ over `GF8`. -/
noncomputable def f27_G : Matrix (Fin 4) (Fin 7) GF8 := blockDiagMatrix f27_G1 f27_G2

/-- Unfolded definition of `f27_G`. -/
theorem f27_G_def : f27_G = blockDiagMatrix f27_G1 f27_G2 := rfl

/-- The $q$-matroid $\mathcal{M}_1$ on $\mathbb{F}_2^3$ represented by $G_1$. -/
noncomputable def f27_M1 : QMatroid (ZMod 2) (Fin 3 → ZMod 2) := QMatroid.ofMatrix (ZMod 2) f27_G1

/-- Unfolded definition of `f27_M1`. -/
theorem f27_M1_def : f27_M1 = QMatroid.ofMatrix (ZMod 2) f27_G1 := rfl

/-- The $q$-matroid $\mathcal{M}_2$ on $\mathbb{F}_2^4$ represented by $G_2$. -/
noncomputable def f27_M2 : QMatroid (ZMod 2) (Fin 4 → ZMod 2) := QMatroid.ofMatrix (ZMod 2) f27_G2

/-- Unfolded definition of `f27_M2`. -/
theorem f27_M2_def : f27_M2 = QMatroid.ofMatrix (ZMod 2) f27_G2 := rfl

/-- The $q$-matroid $\mathcal{N}$ on $\mathbb{F}_2^7$ represented by $\mathrm{diag}(G_1, G_2)$. -/
noncomputable def f27_N : QMatroid (ZMod 2) (Fin 7 → ZMod 2) :=
  QMatroid.ofMatrix (ZMod 2) f27_G

/-- Unfolded definition of `f27_N`. -/
theorem f27_N_def : f27_N = QMatroid.ofMatrix (ZMod 2) f27_G := rfl

/-- The direct sum $q$-matroid $\mathcal{M} = \mathcal{M}_1 \oplus \mathcal{M}_2$. -/
noncomputable def f27_M :
    QMatroid (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 4 → ZMod 2)) :=
  f27_M1.directSum f27_M2

/-- Unfolded definition of `f27_M`. -/
theorem f27_M_def : f27_M = f27_M1.directSum f27_M2 := rfl

private lemma f27_G1_rows_linearIndependent : LinearIndependent GF8 f27_G1.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrFun hg 0; have h1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Fin.isValue, Pi.zero_apply, f27_G1_def] at h0 h1
  fin_cases i
  · simpa using h0
  · simpa using h1

private lemma f27_G2_rows_linearIndependent : LinearIndependent GF8 f27_G2.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrFun hg 0; have h1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Fin.isValue, Pi.zero_apply, f27_G2_def] at h0 h1
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- `f27_G1` has full row rank `2`. -/
theorem f27_G1_rank : f27_G1.rank = 2 := by
  rw [f27_G1_rows_linearIndependent.rank_matrix, Fintype.card_fin]

/-- `f27_G2` has full row rank `2`. -/
theorem f27_G2_rank : f27_G2.rank = 2 := by
  rw [f27_G2_rows_linearIndependent.rank_matrix, Fintype.card_fin]

/-- Ambient rank of `f27_M1` is `2`. -/
theorem f27_M1_rank : f27_M1.rank = 2 := by
  rw [f27_M1_def, QMatroid.ofMatrix_rank, f27_G1_rank]

/-- Ambient rank of `f27_M2` is `2`. -/
theorem f27_M2_rank : f27_M2.rank = 2 := by
  rw [f27_M2_def, QMatroid.ofMatrix_rank, f27_G2_rank]

/-- Ambient rank of `f27_N` is `4`. -/
theorem f27_N_rank : f27_N.rank = 4 := by
  rw [f27_N_def, f27_G_def, blockDiag_rank_of_fullRowRank f27_G1_rank f27_G2_rank]

/-- Ambient rank of `f27_M` is `4`. -/
theorem f27_M_rank : f27_M.rank = 4 := by
  rw [f27_M_def, f27_M1.directSum_rank f27_M2, f27_M1_rank, f27_M2_rank]

end FieldGF8

/-! ### 3. Linear-Algebraic Helper Lemmas -/

section Helpers

private lemma finrank_span_pair_eq_two {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] {u v : E}
    (hu : u ≠ 0) (hv : ∀ c : F, c • u ≠ v) :
    Module.finrank F (Submodule.span F ({u, v} : Set E)) = 2 := by
  have hsp : Submodule.span F ({u, v} : Set E) = (F ∙ u) ⊔ (F ∙ v) := by
    rw [Submodule.span_insert, sup_comm]
  have hnot : v ∉ F ∙ u := fun hm ↦ by
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩; exact hv c hc
  rw [hsp, Submodule.finrank_sup_span_singleton hnot, finrank_span_singleton hu]

private lemma ofLinearMap_rk_span_pair_eq_one {F K E W : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
    (φ : E →ₗ[F] W) {u v : E} {w : W} {c₁ c₂ : K}
    (hw : w ≠ 0) (hc₂ : c₂ ≠ 0) (hu : φ u = c₁ • w) (hv : φ v = c₂ • w) :
    (QMatroid.ofLinearMap K φ).rk (Submodule.span F ({u, v} : Set E)) = 1 := by
  have hspan : Submodule.span K (φ '' (Submodule.span F ({u, v} : Set E) : Set E)) = K ∙ w := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      have hle : Submodule.span F ({u, v} : Set E) ≤
          Submodule.comap φ ((K ∙ w).restrictScalars F) := by
        refine Submodule.span_le.mpr ?_
        rintro z (hz | hz)
        · rw [SetLike.mem_coe, Submodule.mem_comap]; change φ z ∈ K ∙ w
          rw [hz, hu]; exact Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self w)
        · rw [SetLike.mem_coe, Submodule.mem_comap]; change φ z ∈ K ∙ w
          rw [hz, hv]; exact Submodule.smul_mem _ c₂ (Submodule.mem_span_singleton_self w)
      exact hle hx
    · rintro z hz
      rw [Set.mem_singleton_iff.mp hz]
      have hmem : c₂ • w ∈
          Submodule.span K (φ '' (Submodule.span F ({u, v} : Set E) : Set E)) :=
        Submodule.subset_span ⟨v, Submodule.subset_span (by simp), hv⟩
      have hsmul := Submodule.smul_mem _ c₂⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc₂, one_smul] at hsmul
  rw [QMatroid.ofLinearMap_rk_apply, hspan, finrank_span_singleton hw]

private lemma ofLinearMap_rk_eq_one_of_injective_of_finrank_eq_one {F K E W : Type*}
    [Field F] [Field K] [Algebra F K]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
    (φ : E →ₗ[F] W) (hφ : Function.Injective φ) {V : Submodule F E}
    (hV : Module.finrank F V = 1) :
    (QMatroid.ofLinearMap K φ).rk V = 1 := by
  have hne : V ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hV; omega
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hVeq : F ∙ x = V := Submodule.eq_of_le_of_finrank_eq
    (span_le.mpr (Set.singleton_subset_iff.mpr hxV)) (by rw [finrank_span_singleton hx0, hV])
  have hφx : φ x ≠ 0 := fun h0 ↦ hx0 (hφ (h0.trans (map_zero φ).symm))
  have hspan : Submodule.span K (φ '' ((F ∙ x : Submodule F E) : Set E)) = K ∙ φ x := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [LinearMap.map_smul, ← algebraMap_smul K]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rintro _ rfl
      exact Submodule.subset_span ⟨x, Submodule.mem_span_singleton_self x, rfl⟩
  rw [← hVeq, QMatroid.ofLinearMap_rk_apply, hspan, finrank_span_singleton hφx]

private lemma det_zero_of_ofLinearMap_rk_eq_one {F K E : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (φ : E →ₗ[F] (Fin 2 → K)) {U : Submodule F E}
    (hU : (QMatroid.ofLinearMap K φ).rk U = 1) {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    φ u 0 * φ v 1 - φ u 1 * φ v 0 = 0 := by
  by_cases hφv : φ v = 0
  · simp [hφv]
  · let S := Submodule.span K (φ '' (U : Set E))
    have hle : K ∙ φ v ≤ S := span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨v, hv, rfl⟩))
    have hEq : K ∙ φ v = S := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton hφv]; exact hU.symm)
    have huS : φ u ∈ K ∙ φ v := hEq.symm ▸ Submodule.subset_span ⟨u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp huS with ⟨c, hc⟩
    have hc0 : c * φ v 0 = φ u 0 := congrFun hc 0
    have hc1 : c * φ v 1 = φ u 1 := congrFun hc 1
    rw [← hc0, ← hc1]; ring

private lemma exists_notMem_span_singleton_of_finrank_eq_two {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] {U : Submodule F E}
    (hU : Module.finrank F U = 2) (u : E) :
    ∃ v ∈ U, ∀ c : F, c • u ≠ v := by
  have hnotle : ¬ U ≤ F ∙ u := by
    intro hle; have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank F (F ∙ u) ≤ 1 := by
      by_cases hu0 : u = 0
      · rw [hu0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
      · rw [finrank_span_singleton hu0]
    omega
  obtain ⟨v, hvU, hvnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  exact ⟨v, hvU, fun c hc ↦ hvnot (hc ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩

private lemma mem_span_pair_iff {F E : Type*} [CommRing F] [AddCommGroup E] [Module F E]
    (u v x : E) :
    x ∈ Submodule.span F ({u, v} : Set E) ↔ ∃ a b : F, a • u + b • v = x := by
  rw [Submodule.span_insert, Submodule.mem_sup]
  constructor
  · rintro ⟨_, hx1, _, hx2, rfl⟩
    rw [Submodule.mem_span_singleton] at hx1 hx2
    obtain ⟨a, rfl⟩ := hx1; obtain ⟨b, rfl⟩ := hx2; exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a • u, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
      b • v, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, rfl⟩

end Helpers

/-! ### 4. Partial 2-Spread Structure of `f27_M2` -/

section ExampleM2

/-- First cyclic-flat plane $W_1 = \langle e_1 + e_3,\, e_2 + e_3 + e_4 \rangle$ of `f27_M2`. -/
def f27_W1 : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 0, 1, 0], ![0, 1, 1, 1]}

/-- Unfolded definition of `f27_W1`. -/
theorem f27_W1_def : f27_W1 = Submodule.span (ZMod 2) {![1, 0, 1, 0], ![0, 1, 1, 1]} := rfl

/-- Second cyclic-flat plane $W_2 = \langle e_1 + e_3 + e_4,\, e_2 \rangle$ of `f27_M2`. -/
def f27_W2 : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 0, 1, 1], ![0, 1, 0, 0]}

/-- Unfolded definition of `f27_W2`. -/
theorem f27_W2_def : f27_W2 = Submodule.span (ZMod 2) {![1, 0, 1, 1], ![0, 1, 0, 0]} := rfl

/-- Third cyclic-flat plane $W_3 = \langle e_3,\, e_4 \rangle$ of `f27_M2`. -/
def f27_W3 : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) {![0, 0, 1, 0], ![0, 0, 0, 1]}

/-- Unfolded definition of `f27_W3`. -/
theorem f27_W3_def : f27_W3 = Submodule.span (ZMod 2) {![0, 0, 1, 0], ![0, 0, 0, 1]} := rfl

/-- The 3-plane partial 2-spread `{f27_W1, f27_W2, f27_W3}` in `Fin 4 → ZMod 2`. -/
def f27_spread : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := {f27_W1, f27_W2, f27_W3}

/-- Unfolded definition of `f27_spread`. -/
theorem f27_spread_def : f27_spread = {f27_W1, f27_W2, f27_W3} := rfl

/-- `f27_W1` has dimension `2`. -/
theorem f27_W1_finrank : Module.finrank (ZMod 2) f27_W1 = 2 :=
  finrank_span_pair_eq_two (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    fun c hc ↦ by have h1 := congrFun hc 1; simp at h1

/-- `f27_W2` has dimension `2`. -/
theorem f27_W2_finrank : Module.finrank (ZMod 2) f27_W2 = 2 :=
  finrank_span_pair_eq_two (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    fun c hc ↦ by have h1 := congrFun hc 1; simp at h1

/-- `f27_W3` has dimension `2`. -/
theorem f27_W3_finrank : Module.finrank (ZMod 2) f27_W3 = 2 :=
  finrank_span_pair_eq_two (fun h ↦ by have h2 := congrFun h 2; simp at h2)
    fun c hc ↦ by have h3 := congrFun hc 3; simp at h3

private lemma eq_zero_of_mem_W1 {x : Fin 4 → ZMod 2} (hx : x ∈ f27_W1)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) : x = 0 := by
  rw [f27_W1_def, mem_span_pair_iff] at hx; obtain ⟨a, b, rfl⟩ := hx
  have ha : a = 0 := by simpa using hx0
  have hb : b = 0 := by simpa using hx1
  subst ha hb; simp

private lemma eq_zero_of_mem_W2 {x : Fin 4 → ZMod 2} (hx : x ∈ f27_W2)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) : x = 0 := by
  rw [f27_W2_def, mem_span_pair_iff] at hx; obtain ⟨a, b, rfl⟩ := hx
  have ha : a = 0 := by simpa using hx0
  have hb : b = 0 := by simpa using hx1
  subst ha hb; simp

private lemma f27_W1_inf_W2 : f27_W1 ⊓ f27_W2 = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ?_
  change x ∈ f27_W1 at hx1; change x ∈ f27_W2 at hx2
  rw [f27_W1_def, mem_span_pair_iff] at hx1; rw [f27_W2_def, mem_span_pair_iff] at hx2
  obtain ⟨a, b, rfl⟩ := hx1; obtain ⟨c, d, hcd⟩ := hx2
  have h0 : c = a := by simpa using congrFun hcd 0
  have h1 : d = b := by simpa using congrFun hcd 1
  have h2 : c = a + b := by simpa [Matrix.cons_val_two] using congrFun hcd 2
  have h3 : c = b := by simpa [Matrix.cons_val_three] using congrFun hcd 3
  subst c d
  have hab : a = 0 ∧ b = 0 := by generalize a = a₀, b = b₀ at h2 h3 ⊢; revert a₀ b₀; decide
  obtain ⟨rfl, rfl⟩ := hab; simp

private lemma inf_W3_eq_bot {A : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hA : ∀ x ∈ A, x 0 = 0 → x 1 = 0 → x = 0) : A ⊓ f27_W3 = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨hxA, hx3⟩ ↦ ?_
  change x ∈ f27_W3 at hx3; rw [f27_W3_def, mem_span_pair_iff] at hx3
  obtain ⟨c, d, rfl⟩ := hx3; exact hA _ hxA (by simp) (by simp)

private lemma f27_W1_inf_W3 : f27_W1 ⊓ f27_W3 = ⊥ := inf_W3_eq_bot fun _ hy ↦ eq_zero_of_mem_W1 hy
private lemma f27_W2_inf_W3 : f27_W2 ⊓ f27_W3 = ⊥ := inf_W3_eq_bot fun _ hy ↦ eq_zero_of_mem_W2 hy

private lemma ne_of_inf_eq_bot_of_finrank_two {A B : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hinf : A ⊓ B = ⊥) (hA : Module.finrank (ZMod 2) A = 2) : A ≠ B := fun h ↦ by
  have hbot : A = ⊥ := by simpa [h] using hinf
  rw [hbot, finrank_bot] at hA; omega

/-- `{f27_W1, f27_W2, f27_W3}` is a partial 2-spread in `Fin 4 → ZMod 2`. -/
theorem f27_spread_isPartialSpread : QMatroid.IsPartialSpread 2 f27_spread := by
  rw [QMatroid.isPartialSpread_iff, f27_spread_def]
  refine ⟨?_, ?_⟩
  · rintro V (rfl | rfl | rfl)
    exacts [f27_W1_finrank, f27_W2_finrank, f27_W3_finrank]
  · rintro V (rfl | rfl | rfl) W (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · exact f27_W1_inf_W2
    · exact f27_W1_inf_W3
    · rw [inf_comm]; exact f27_W1_inf_W2
    · exact absurd rfl hne
    · exact f27_W2_inf_W3
    · rw [inf_comm]; exact f27_W1_inf_W3
    · rw [inf_comm]; exact f27_W2_inf_W3
    · exact absurd rfl hne

/-- The partial 2-spread `f27_spread` has cardinality `3`. -/
theorem f27_spread_ncard : f27_spread.ncard = 3 := by
  rw [f27_spread_def, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · simp [ne_of_inf_eq_bot_of_finrank_two f27_W2_inf_W3 f27_W2_finrank]
  · simp [ne_of_inf_eq_bot_of_finrank_two f27_W1_inf_W2 f27_W1_finrank,
      ne_of_inf_eq_bot_of_finrank_two f27_W1_inf_W3 f27_W1_finrank]

private lemma map_f27_G2_apply (x : Fin 4 → ZMod 2) :
    QMatroid.matrixToLinearMap (ZMod 2) f27_G2 x =
      ![algebraMap (ZMod 2) GF8 (x 0 + x 2) + algebraMap (ZMod 2) GF8 (x 2 + x 3) * ω8,
        algebraMap (ZMod 2) GF8 (x 1) + algebraMap (ZMod 2) GF8 (x 2) * ω8 +
          algebraMap (ZMod 2) GF8 (x 2 + x 3) * ω8 ^ 2] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, QMatroid.matrixToLinearMap_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, f27_G2_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_add, ω8_cube]; ring
  · simp only [Fin.mk_one, Fin.isValue, QMatroid.matrixToLinearMap_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, f27_G2_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_add, ω8_pow_four]; ring

private lemma map_f27_G2_injective :
    Function.Injective (QMatroid.matrixToLinearMap (ZMod 2) f27_G2) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, map_f27_G2_apply] at hx
  have h0 : algebraMap (ZMod 2) GF8 (x 0 + x 2) + algebraMap (ZMod 2) GF8 (x 2 + x 3) * ω8 +
      algebraMap (ZMod 2) GF8 0 * ω8 ^ 2 = 0 := by simpa using congrFun hx 0
  have h1 : algebraMap (ZMod 2) GF8 (x 1) + algebraMap (ZMod 2) GF8 (x 2) * ω8 +
      algebraMap (ZMod 2) GF8 (x 2 + x 3) * ω8 ^ 2 = 0 := by simpa using congrFun hx 1
  obtain ⟨h02, h23, _⟩ := (gf8_eq_zero_iff _ _ _).mp h0
  obtain ⟨hx1, hx2, _⟩ := (gf8_eq_zero_iff _ _ _).mp h1
  ext j; fin_cases j <;> simp_all

/-- `f27_M2` has rank `1` on `f27_W1`. -/
theorem f27_M2_rk_W1 : f27_M2.rk f27_W1 = 1 := by
  rw [f27_M2_def, QMatroid.ofMatrix_def, f27_W1_def]
  refine ofLinearMap_rk_span_pair_eq_one (QMatroid.matrixToLinearMap (ZMod 2) f27_G2)
    (w := ![1, ω8 ^ 3]) (c₁ := ω8) (c₂ := 1)
    (fun h ↦ by have h0 := congrFun h 0; simp at h0) one_ne_zero ?_ ?_
  · ext i; fin_cases i
    · rw [map_f27_G2_apply]; simp [gf8_add_self]
    · rw [map_f27_G2_apply]; simp [ω8_cube]; ring
  · ext i; fin_cases i
    · rw [map_f27_G2_apply]; simp [Matrix.cons_val_two, Matrix.cons_val_three, gf8_add_self]
    · rw [map_f27_G2_apply]
      simp [Matrix.cons_val_two, Matrix.cons_val_three, ω8_cube, gf8_add_self]; ring

/-- `f27_M2` has rank `1` on `f27_W2`. -/
theorem f27_M2_rk_W2 : f27_M2.rk f27_W2 = 1 := by
  rw [f27_M2_def, QMatroid.ofMatrix_def, f27_W2_def]
  refine ofLinearMap_rk_span_pair_eq_one (QMatroid.matrixToLinearMap (ZMod 2) f27_G2)
    (w := ![0, 1]) (c₁ := ω8) (c₂ := 1)
    (fun h ↦ by have h1 := congrFun h 1; simp at h1) one_ne_zero ?_ ?_
  · ext i; fin_cases i <;>
      (rw [map_f27_G2_apply]; simp [Matrix.cons_val_two, Matrix.cons_val_three, gf8_add_self])
  · ext i; fin_cases i <;>
      (rw [map_f27_G2_apply]; simp [Matrix.cons_val_two, Matrix.cons_val_three])

/-- `f27_M2` has rank `1` on `f27_W3`. -/
theorem f27_M2_rk_W3 : f27_M2.rk f27_W3 = 1 := by
  rw [f27_M2_def, QMatroid.ofMatrix_def, f27_W3_def]
  refine ofLinearMap_rk_span_pair_eq_one (QMatroid.matrixToLinearMap (ZMod 2) f27_G2)
    (w := ![1, ω8]) (c₁ := ω8 ^ 3) (c₂ := ω8)
    (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    (fun h ↦ by
      have h0 := (gf8_eq_zero_iff 0 1 0).mp (by simpa using h)
      exact one_ne_zero h0.2.1) ?_ ?_
  · ext i; fin_cases i
    · rw [map_f27_G2_apply]; simp [Matrix.cons_val_two, Matrix.cons_val_three, ω8_cube]; ring
    · rw [map_f27_G2_apply]
      suffices ω8 + ω8 ^ 2 = ω8 ^ 3 * ω8 by
        simpa [Matrix.cons_val_two, Matrix.cons_val_three]
      rw [ω8_cube]; ring
  · ext i; fin_cases i
    · rw [map_f27_G2_apply]; simp [Matrix.cons_val_two, Matrix.cons_val_three]
    · rw [map_f27_G2_apply]; simp [Matrix.cons_val_two, Matrix.cons_val_three]; ring

private lemma zmod_two_det_id1 (u0 u1 u2 u3 v0 v1 v2 v3 : ZMod 2) :
    (u0 + u2) * v2 + (u2 + u3) * v1 + (v0 + v2) * u2 + (v2 + v3) * u1 =
      u0 * v2 + v0 * u2 + (u2 + u3) * v1 + (v2 + v3) * u1 := by
  revert u0 u1 u2 u3 v0 v1 v2 v3; decide

private lemma zmod_two_det_id2 (u0 u2 u3 v0 v2 v3 : ZMod 2) :
    (u0 + u2) * (v2 + v3) + (u2 + u3) * v2 + (v0 + v2) * (u2 + u3) + (v2 + v3) * u2 =
      u0 * (v2 + v3) + v0 * (u2 + u3) := by
  revert u0 u2 u3 v0 v2 v3; decide

private lemma f27_M2_det_eq_zero_iff (u v : Fin 4 → ZMod 2) :
    QMatroid.matrixToLinearMap (ZMod 2) f27_G2 u 0 *
        QMatroid.matrixToLinearMap (ZMod 2) f27_G2 v 1 -
      QMatroid.matrixToLinearMap (ZMod 2) f27_G2 u 1 *
        QMatroid.matrixToLinearMap (ZMod 2) f27_G2 v 0 = 0 ↔
      (u 0 + u 2) * v 1 + (v 0 + v 2) * u 1 = 0 ∧
      u 0 * v 2 + v 0 * u 2 + (u 2 + u 3) * v 1 + (v 2 + v 3) * u 1 = 0 ∧
      u 0 * (v 2 + v 3) + v 0 * (u 2 + u 3) = 0 := by
  rw [map_f27_G2_apply u, map_f27_G2_apply v, gf8_sub_eq_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set A_u := algebraMap (ZMod 2) GF8 (u 0 + u 2); set B_u := algebraMap (ZMod 2) GF8 (u 2 + u 3)
  set C_u := algebraMap (ZMod 2) GF8 (u 1); set D_u := algebraMap (ZMod 2) GF8 (u 2)
  set A_v := algebraMap (ZMod 2) GF8 (v 0 + v 2); set B_v := algebraMap (ZMod 2) GF8 (v 2 + v 3)
  set C_v := algebraMap (ZMod 2) GF8 (v 1); set D_v := algebraMap (ZMod 2) GF8 (v 2)
  have hcubic : B_u * B_v * ω8 ^ 3 + B_v * B_u * ω8 ^ 3 = 0 := by
    rw [show B_v * B_u * ω8 ^ 3 = B_u * B_v * ω8 ^ 3 by ring, gf8_add_self]
  have hexp :
      (A_u + B_u * ω8) * (C_v + D_v * ω8 + B_v * ω8 ^ 2) +
        (C_u + D_u * ω8 + B_u * ω8 ^ 2) * (A_v + B_v * ω8) =
      algebraMap (ZMod 2) GF8 ((u 0 + u 2) * v 1 + (v 0 + v 2) * u 1) +
        algebraMap (ZMod 2) GF8
          (u 0 * v 2 + v 0 * u 2 + (u 2 + u 3) * v 1 + (v 2 + v 3) * u 1) * ω8 +
        algebraMap (ZMod 2) GF8 (u 0 * (v 2 + v 3) + v 0 * (u 2 + u 3)) * ω8 ^ 2 := by
    calc (A_u + B_u * ω8) * (C_v + D_v * ω8 + B_v * ω8 ^ 2) +
          (C_u + D_u * ω8 + B_u * ω8 ^ 2) * (A_v + B_v * ω8)
      _ = (A_u * C_v + A_v * C_u) + (A_u * D_v + B_u * C_v + A_v * D_u + B_v * C_u) * ω8 +
            (A_u * B_v + B_u * D_v + A_v * B_u + B_v * D_u) * ω8 ^ 2 +
            (B_u * B_v * ω8 ^ 3 + B_v * B_u * ω8 ^ 3) := by ring
      _ = _ := by
          rw [hcubic, add_zero, ← zmod_two_det_id1, ← zmod_two_det_id2]
          simp only [A_u, B_u, C_u, D_u, A_v, B_v, C_v, D_v, map_add, map_mul]
  rw [hexp, gf8_eq_zero_iff]

private lemma f27_M2_plane_mem_spread {U : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) U = 2) (hrk : f27_M2.rk U = 1) :
    U ∈ f27_spread := by
  have hdet : ∀ u ∈ U, ∀ v ∈ U,
      (u 0 + u 2) * v 1 + (v 0 + v 2) * u 1 = 0 ∧
      u 0 * v 2 + v 0 * u 2 + (u 2 + u 3) * v 1 + (v 2 + v 3) * u 1 = 0 ∧
      u 0 * (v 2 + v 3) + v 0 * (u 2 + u 3) = 0 := fun u hu v hv ↦ by
    rw [← f27_M2_det_eq_zero_iff u v]
    exact det_zero_of_ofLinearMap_rk_eq_one (QMatroid.matrixToLinearMap (ZMod 2) f27_G2)
      ((f27_M2_def.trans (QMatroid.ofMatrix_def f27_G2)) ▸ hrk) hu hv
  have hspan_eq {w₁ w₂ : Fin 4 → ZMod 2} (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U)
      (hsp : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({w₁, w₂} : Set _)) = 2) :
      U = Submodule.span (ZMod 2) {w₁, w₂} :=
    (Submodule.eq_of_le_of_finrank_eq
      (span_le.mpr (by rintro z (rfl | rfl); exacts [hw₁, hw₂])) (hsp.trans hdim.symm)).symm
  by_cases h0 : ∃ u ∈ U, u 0 ≠ 0
  · obtain ⟨u, huU, hu0⟩ := h0
    have hu0_eq : u 0 = 1 := (zmod_two_eq_zero_or_one (u 0)).resolve_left hu0
    obtain ⟨v', hv'U, hv'_not⟩ := exists_notMem_span_singleton_of_finrank_eq_two hdim u
    let v : Fin 4 → ZMod 2 := if v' 0 = 0 then v' else v' + u
    have hvU : v ∈ U := by dsimp only [v]; split_ifs; exacts [hv'U, U.add_mem hv'U huU]
    have hv0 : v 0 = 0 := by
      dsimp only [v]; split_ifs with h
      · exact h
      · have hv'1 : v' 0 = 1 := (zmod_two_eq_zero_or_one (v' 0)).resolve_left h
        simp only [Pi.add_apply, hv'1, hu0_eq]; decide
    have hv_not : ∀ c : ZMod 2, c • u ≠ v := fun c hc ↦ by
      dsimp only [v] at hc; split_ifs at hc with h
      · exact hv'_not c hc
      · exact hv'_not (c + 1) (by
          ext j; have hj := congrFun hc j
          simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hj ⊢
          generalize c = c₀, u j = u₀, v' j = v₀ at hj ⊢; revert c₀ u₀ v₀; decide)
    obtain ⟨_, he1, he2⟩ := hdet u huU v hvU
    have hv23 : v 2 = v 3 :=
      (zmod_two_add_eq_zero_iff (v 2) (v 3)).mp (by simpa [hu0_eq, hv0] using he2)
    have hv1 : v 1 = 1 := by
      by_contra hv1_ne
      have hv1_0 : v 1 = 0 := (zmod_two_eq_zero_or_one (v 1)).resolve_right hv1_ne
      have hv2_0 : v 2 = 0 := by
        simpa [hu0_eq, hv0, hv1_0, hv23, zmod_two_add_self] using he1
      exact hv_not 0 (by ext j; fin_cases j <;> simp [hv0, hv1_0, hv2_0, hv23.symm.trans hv2_0])
    let c : ZMod 2 := v 2
    have hv_eq : v = ![0, 1, c, c] := by
      ext j; fin_cases j <;> simp [c, hv0, hv1, hv23, Matrix.cons_val_two, Matrix.cons_val_three]
    let u' : Fin 4 → ZMod 2 := u + u 1 • v
    have hu'U : u' ∈ U := U.add_mem huU (U.smul_mem (u 1) hvU)
    have hu'0 : u' 0 = 1 := by simp [u', hu0_eq, hv0]
    have hu'1 : u' 1 = 0 := by simp [u', hv1, zmod_two_add_self]
    obtain ⟨he0', he1', _⟩ := hdet u' hu'U v hvU
    have hu'2 : u' 2 = 1 :=
      ((zmod_two_add_eq_zero_iff 1 (u' 2)).mp (by simpa [hu'0, hu'1, hv0, hv1] using he0')).symm
    have hsum3 : c + (1 + u' 3) = 0 := by
      simpa [hu'0, hu'1, hu'2, hv0, hv1, hv23, c, zmod_two_add_self] using he1'
    rcases zmod_two_eq_zero_or_one c with hc | hc
    · have hu'3 : u' 3 = 1 :=
        ((zmod_two_add_eq_zero_iff 1 (u' 3)).mp (by simpa [hc] using hsum3)).symm
      have hv_W2 : v = ![0, 1, 0, 0] := by simpa [hc] using hv_eq
      have hu'_W2 : u' = ![1, 0, 1, 1] := by
        ext j; fin_cases j <;>
          simp [hu'0, hu'1, hu'2, hu'3, Matrix.cons_val_two, Matrix.cons_val_three]
      rw [f27_spread_def]
      exact Or.inr (Or.inl (hspan_eq (hu'_W2 ▸ hu'U) (hv_W2 ▸ hvU) f27_W2_finrank))
    · have hu'3 : u' 3 = 0 := by
        have h13 : (1 : ZMod 2) = 1 + u' 3 := (zmod_two_add_eq_zero_iff 1 (1 + u' 3)).mp
          (by simpa [hc] using hsum3)
        generalize u' 3 = x₀ at h13 ⊢; revert x₀; decide
      have hv_W1 : v = ![0, 1, 1, 1] := by simpa [hc] using hv_eq
      have hu'_W1 : u' = ![1, 0, 1, 0] := by
        ext j; fin_cases j <;>
          simp [hu'0, hu'1, hu'2, hu'3, Matrix.cons_val_two, Matrix.cons_val_three]
      rw [f27_spread_def]
      exact Or.inl (hspan_eq (hu'_W1 ▸ hu'U) (hv_W1 ▸ hvU) f27_W1_finrank)
  · push Not at h0
    by_cases h1 : ∃ v ∈ U, v 1 ≠ 0
    · obtain ⟨v, hvU, hv1⟩ := h1
      have hv0 : v 0 = 0 := h0 v hvU
      have hv1_eq : v 1 = 1 := (zmod_two_eq_zero_or_one (v 1)).resolve_left hv1
      obtain ⟨u, huU, hu_not⟩ := exists_notMem_span_singleton_of_finrank_eq_two hdim v
      let u' : Fin 4 → ZMod 2 := u + u 1 • v
      have hu'U : u' ∈ U := U.add_mem huU (U.smul_mem (u 1) hvU)
      have hu'0 : u' 0 = 0 := h0 u' hu'U
      have hu'1 : u' 1 = 0 := by simp [u', hv1_eq, zmod_two_add_self]
      obtain ⟨he0', he1', _⟩ := hdet u' hu'U v hvU
      have hu'2 : u' 2 = 0 := by simpa [hu'0, hu'1, hv0, hv1_eq] using he0'
      have hu'3 : u' 3 = 0 := by
        have hsum : u' 2 + u' 3 = 0 := by simpa [hu'0, hu'1, hv0, hv1_eq] using he1'
        simpa [hu'2] using hsum
      have hu'_zero : u' = 0 := by ext j; fin_cases j <;> simp [hu'0, hu'1, hu'2, hu'3]
      exact absurd (by
        ext j; have hj := congrFun hu'_zero j
        simp only [u', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        generalize u j = uj, u 1 = u1, v j = vj at hj ⊢; revert uj u1 vj; decide) (hu_not (u 1))
    · push Not at h1
      have hle : U ≤ f27_W3 := fun u huU ↦ by
        rw [f27_W3_def, mem_span_pair_iff]; refine ⟨u 2, u 3, ?_⟩
        ext j; fin_cases j <;>
          simp [h0 u huU, h1 u huU, Matrix.cons_val_two, Matrix.cons_val_three]
      rw [f27_spread_def]
      exact Or.inr (Or.inr (Submodule.eq_of_le_of_finrank_eq hle
        (hdim.trans f27_W3_finrank.symm)))

/-- `f27_M2` has no loops (`f27_M2.closure ⊥ = ⊥`). -/
theorem f27_M2_closure_bot : f27_M2.closure ⊥ = ⊥ := by
  rw [QMatroid.closure_bot_eq_bot_iff, f27_M2_def, QMatroid.ofMatrix_def]
  intro V hV; exact ofLinearMap_rk_eq_one_of_injective_of_finrank_eq_one _ map_f27_G2_injective hV

private lemma f27_M2_rk_of_finrank_three {H : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hH : Module.finrank (ZMod 2) H = 3) : f27_M2.rk H = 2 := by
  have hle2 : f27_M2.rk H ≤ 2 := (f27_M2.rk_le_rank H).trans_eq f27_M2_rank
  have hrk_plane {P : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
      (hP2 : Module.finrank (ZMod 2) P = 2) (hP_not : P ∉ f27_spread) : f27_M2.rk P = 2 := by
    obtain ⟨L, hLP, hL1⟩ :=
      Submodule.exists_le_and_finrank_eq P (by omega : 1 ≤ Module.finrank (ZMod 2) P)
    have hLrk := (QMatroid.closure_bot_eq_bot_iff f27_M2).mp f27_M2_closure_bot L hL1
    have hlo : 1 ≤ f27_M2.rk P := by rw [← hLrk]; exact f27_M2.rk_mono hLP
    have hhi : f27_M2.rk P ≤ 2 := (f27_M2.rk_le_rank P).trans_eq f27_M2_rank
    have hne1 : f27_M2.rk P ≠ 1 := fun h1 ↦ hP_not (f27_M2_plane_mem_spread hP2 h1)
    omega
  obtain ⟨U, hUH, hUdim⟩ :=
    Submodule.exists_le_and_finrank_eq H (by omega : 2 ≤ Module.finrank (ZMod 2) H)
  by_cases hU_mem : U ∈ f27_spread
  · obtain ⟨L, hLU, hLdim⟩ :=
      Submodule.exists_le_and_finrank_eq U (by omega : 1 ≤ Module.finrank (ZMod 2) U)
    have hnot : ¬ H ≤ U := fun hHU ↦ by have := Submodule.finrank_mono hHU; omega
    obtain ⟨x, hxH, hxU⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    let U' := L ⊔ (ZMod 2) ∙ x
    have hU'H : U' ≤ H := sup_le (le_trans hLU hUH) (span_le.mpr (Set.singleton_subset_iff.mpr hxH))
    have hU'dim : Module.finrank (ZMod 2) U' = 2 := by
      rw [Submodule.finrank_sup_span_singleton (fun hx ↦ hxU (hLU hx)), hLdim]
    have hU'_ne : U' ≠ U := fun hEq ↦ hxU (hEq ▸ mem_sup_right (mem_span_singleton_self x))
    have hU'_not : U' ∉ f27_spread := fun hmem ↦ by
      have hinf := f27_spread_isPartialSpread.inf_eq_bot hmem hU_mem hU'_ne
      have hL_le : L ≤ U' ⊓ U := le_inf le_sup_left hLU
      rw [hinf] at hL_le; have := Submodule.finrank_mono hL_le; rw [hLdim, finrank_bot] at this
      omega
    have := (hrk_plane hU'dim hU'_not) ▸ f27_M2.rk_mono hU'H; omega
  · have := (hrk_plane hUdim hU_mem) ▸ f27_M2.rk_mono hUH; omega

/-- `f27_M2` is full (`f27_M2.cyc ⊤ = ⊤`). -/
theorem f27_M2_cyc_top : f27_M2.cyc ⊤ = ⊤ := by
  rw [QMatroid.cyc_top_eq_top_iff, f27_M2_rank, Module.finrank_fin_fun]
  intro V hV; exact f27_M2_rk_of_finrank_three (by omega)

/-- `f27_M2` coincides with the rank-`2` partial 2-spread $q$-matroid associated to `f27_spread`. -/
theorem f27_M2_eq_ofPartialTwoSpread :
    f27_M2 = QMatroid.ofPartialTwoSpread (by rw [Module.finrank_fin_fun])
      f27_spread_isPartialSpread := by
  have heq := QMatroid.eq_ofPartialTwoSpread_of_finrank_one_three
    (M := f27_M2) (by rw [Module.finrank_fin_fun]) f27_M2_rank
    ((QMatroid.closure_bot_eq_bot_iff f27_M2).mp f27_M2_closure_bot)
    (fun V hV ↦ f27_M2_rk_of_finrank_three hV)
  have hset : {V : Submodule (ZMod 2) (Fin 4 → ZMod 2) |
      Module.finrank (ZMod 2) V = 2 ∧ f27_M2.rk V = 1} = f27_spread := by
    ext V; refine ⟨fun ⟨hdim, hrk⟩ ↦ f27_M2_plane_mem_spread hdim hrk, fun hV ↦ ?_⟩
    rw [f27_spread_def] at hV; rcases hV with rfl | rfl | rfl
    · exact ⟨f27_W1_finrank, f27_M2_rk_W1⟩
    · exact ⟨f27_W2_finrank, f27_M2_rk_W2⟩
    · exact ⟨f27_W3_finrank, f27_M2_rk_W3⟩
  rw [heq]; refine QMatroid.ext_rk fun V ↦ ?_
  by_cases hV : V ∈ f27_spread
  · rw [QMatroid.ofPartialTwoSpread_rk_of_mem _ _ (hset.symm ▸ hV),
      QMatroid.ofPartialTwoSpread_rk_of_mem _ _ hV]
  · rw [QMatroid.ofPartialTwoSpread_rk_of_not_mem _ _ (hset ▸ hV),
      QMatroid.ofPartialTwoSpread_rk_of_not_mem _ _ hV]

/-- Characterization of the 5 cyclic flats of `f27_M2`: `⊥`, `⊤`, `f27_W1`, `f27_W2`, `f27_W3`. -/
theorem f27_M2_isCyclicFlat_iff (Z : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
    f27_M2.IsCyclicFlat Z ↔
      Z = ⊥ ∨ Z = ⊤ ∨ Z = f27_W1 ∨ Z = f27_W2 ∨ Z = f27_W3 := by
  rw [f27_M2_eq_ofPartialTwoSpread, QMatroid.ofPartialTwoSpread_isCyclicFlat_iff, f27_spread_def]
  simp

end ExampleM2

/-! ### 5. Cyclic-Flat and Direct-Sum Structure of `f27_M1` and `f27_M` -/

section ExampleM1AndM

/-- The cyclic core plane $Z_1 = \langle e_1 + e_3,\, e_2 + e_3 \rangle$ of `f27_M1`. -/
def f27_Z1 : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 0, 1], ![0, 1, 1]}

/-- Unfolded definition of `f27_Z1`. -/
theorem f27_Z1_def : f27_Z1 = Submodule.span (ZMod 2) {![1, 0, 1], ![0, 1, 1]} := rfl

/-- `f27_Z1` has dimension `2`. -/
theorem f27_Z1_finrank : Module.finrank (ZMod 2) f27_Z1 = 2 :=
  finrank_span_pair_eq_two (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    fun c hc ↦ by have h1 := congrFun hc 1; simp at h1

private lemma map_f27_G1_apply (x : Fin 3 → ZMod 2) :
    QMatroid.matrixToLinearMap (ZMod 2) f27_G1 x =
      ![algebraMap (ZMod 2) GF8 (x 0 + x 2) + algebraMap (ZMod 2) GF8 (x 2) * ω8,
        algebraMap (ZMod 2) GF8 (x 1) + algebraMap (ZMod 2) GF8 (x 2) * ω8] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, QMatroid.matrixToLinearMap_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, f27_G1_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_add, ω8_cube]; ring
  · simp only [Fin.mk_one, Fin.isValue, QMatroid.matrixToLinearMap_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, f27_G1_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add]; ring

private lemma map_f27_G1_injective :
    Function.Injective (QMatroid.matrixToLinearMap (ZMod 2) f27_G1) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, map_f27_G1_apply] at hx
  have h0 : algebraMap (ZMod 2) GF8 (x 0 + x 2) + algebraMap (ZMod 2) GF8 (x 2) * ω8 +
      algebraMap (ZMod 2) GF8 0 * ω8 ^ 2 = 0 := by simpa using congrFun hx 0
  have h1 : algebraMap (ZMod 2) GF8 (x 1) + algebraMap (ZMod 2) GF8 (x 2) * ω8 +
      algebraMap (ZMod 2) GF8 0 * ω8 ^ 2 = 0 := by simpa using congrFun hx 1
  obtain ⟨h02, hx2, _⟩ := (gf8_eq_zero_iff _ _ _).mp h0
  obtain ⟨hx1, _, _⟩ := (gf8_eq_zero_iff _ _ _).mp h1
  ext j; fin_cases j <;> simp_all

/-- `f27_M1` has rank `1` on `f27_Z1`. -/
theorem f27_M1_rk_Z1 : f27_M1.rk f27_Z1 = 1 := by
  rw [f27_M1_def, QMatroid.ofMatrix_def, f27_Z1_def]
  refine ofLinearMap_rk_span_pair_eq_one (QMatroid.matrixToLinearMap (ZMod 2) f27_G1)
    (w := ![1, 1]) (c₁ := ω8) (c₂ := ω8 ^ 3)
    (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    (fun h ↦ by
      have h0 := (gf8_eq_zero_iff 1 1 0).mp (by simpa [ω8_cube, add_comm] using h)
      exact one_ne_zero h0.1) ?_ ?_
  · rw [map_f27_G1_apply]; ext i; fin_cases i <;> simp [Matrix.cons_val_two, gf8_add_self]
  · rw [map_f27_G1_apply]; ext i; fin_cases i <;> simp [Matrix.cons_val_two, ω8_cube, add_comm]

/-- `f27_M1` has no loops (`f27_M1.closure ⊥ = ⊥`). -/
theorem f27_M1_closure_bot : f27_M1.closure ⊥ = ⊥ := by
  rw [QMatroid.closure_bot_eq_bot_iff, f27_M1_def, QMatroid.ofMatrix_def]
  intro V hV; exact ofLinearMap_rk_eq_one_of_injective_of_finrank_eq_one _ map_f27_G1_injective hV

/-- `f27_Z1` is a cyclic flat of `f27_M1`. -/
theorem f27_M1_isCyclicFlat_Z1 : f27_M1.IsCyclicFlat f27_Z1 := by
  rw [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic, QMatroid.isFlat_def,
    QMatroid.isCyclic_iff_forall_codim_one]
  refine ⟨fun x hx ↦ ?_, fun W hW hdim ↦ ?_⟩
  · have hsup : f27_Z1 ⊔ (ZMod 2) ∙ x = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Submodule.finrank_sup_span_singleton hx, f27_Z1_finrank, Module.finrank_fin_fun])
    rw [f27_M1_rk_Z1, hsup, f27_M1.rk_top, f27_M1_rank]; omega
  · rw [f27_Z1_finrank] at hdim
    have hW1 : Module.finrank (ZMod 2) W = 1 := by omega
    rw [f27_M1_rk_Z1, (QMatroid.closure_bot_eq_bot_iff f27_M1).mp f27_M1_closure_bot W hW1]

/-- The cyclic core of `⊤` in `f27_M1` is `f27_Z1`. -/
theorem f27_M1_cyc_top : f27_M1.cyc ⊤ = f27_Z1 := by
  have hle : f27_Z1 ≤ f27_M1.cyc ⊤ := f27_M1_isCyclicFlat_Z1.isOpen.le_cyc le_top
  have hne : f27_M1.cyc ⊤ ≠ ⊤ := fun htop ↦ by
    have hcod := (QMatroid.cyc_top_eq_top_iff f27_M1).mp htop f27_Z1
      (by rw [f27_Z1_finrank, Module.finrank_fin_fun])
    rw [f27_M1_rk_Z1, f27_M1_rank] at hcod; omega
  have hlt_dim := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top, Module.finrank_fin_fun] at hlt_dim
  have hge_dim := Submodule.finrank_mono hle
  rw [f27_Z1_finrank] at hge_dim
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [f27_Z1_finrank]; omega)).symm

/-- The cyclic flats of `f27_M1` are precisely `⊥` and `f27_Z1`. -/
theorem f27_M1_isCyclicFlat_iff (Z : Submodule (ZMod 2) (Fin 3 → ZMod 2)) :
    f27_M1.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = f27_Z1 := by
  refine ⟨fun hZ ↦ ?_, ?_⟩
  · have hle_Z1 : Z ≤ f27_Z1 := f27_M1_cyc_top ▸ hZ.isOpen.le_cyc le_top
    have hle2 : Module.finrank (ZMod 2) Z ≤ 2 :=
      (Submodule.finrank_mono hle_Z1).trans_eq f27_Z1_finrank
    by_cases h0 : Module.finrank (ZMod 2) Z = 0
    · exact Or.inl (finrank_eq_zero.mp h0)
    · by_cases h1 : Module.finrank (ZMod 2) Z = 1
      · exfalso
        have hbot := (f27_M1.isOpen_iff_forall_codim_one Z).mp hZ.isOpen ⊥ bot_le
          (by rw [finrank_bot, h1])
        rw [f27_M1.rk_bot,
          (QMatroid.closure_bot_eq_bot_iff f27_M1).mp f27_M1_closure_bot Z h1] at hbot; omega
      · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hle_Z1 (by rw [f27_Z1_finrank]; omega))
  · rintro (rfl | rfl)
    · rw [← f27_M1_closure_bot]; exact ⟨f27_M1.isFlat_closure ⊥, f27_M1.isOpen_bot.isOpen_closure⟩
    · exact f27_M1_isCyclicFlat_Z1

private def f27_equiv1 :
    ((Fin 1 → ZMod 2) × (Fin 2 → ZMod 2)) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun p := ![p.2 0, p.2 1, p.1 0 + p.2 0 + p.2 1]
  invFun x := (![x 0 + x 1 + x 2], ![x 0, x 1])
  left_inv p := by
    rcases p with ⟨a, b⟩; ext i <;> fin_cases i <;> dsimp only
    · change ![b 0 + b 1 + (a 0 + b 0 + b 1)] 0 = a 0
      simp only [Matrix.cons_val_zero]
      generalize a 0 = a₀, b 0 = b₀, b 1 = b₁; revert a₀ b₀ b₁; decide
    · simp
    · simp
  right_inv x := by
    ext j; fin_cases j <;> dsimp only
    · simp
    · simp
    · change ![x 0, x 1, (x 0 + x 1 + x 2) + x 0 + x 1] 2 = x 2
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      generalize x 0 = x₀, x 1 = x₁, x 2 = x₂; revert x₀ x₁ x₂; decide
  map_add' p q := by
    ext j; fin_cases j <;> simp [Matrix.cons_val_two, add_assoc, add_left_comm]
  map_smul' c p := by
    ext j; fin_cases j <;> simp [Matrix.cons_val_two, mul_add]

private lemma f27_equiv1_map_bot_prod_top :
    ((⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)).prod
      (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))).map f27_equiv1.toLinearMap = f27_Z1 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
    change a ∈ (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) at ha
    rw [Submodule.mem_bot] at ha; subst ha
    rw [f27_Z1_def, mem_span_pair_iff]; refine ⟨b 0, b 1, ?_⟩
    ext j; fin_cases j <;> simp [f27_equiv1, Matrix.cons_val_two]
  · rw [f27_Z1_def, span_le]
    rintro z (rfl | rfl)
    · refine ⟨(0, ![1, 0]), ⟨Submodule.zero_mem _, Submodule.mem_top⟩, ?_⟩
      ext j; fin_cases j <;> simp [f27_equiv1, Matrix.cons_val_two]
    · refine ⟨(0, ![0, 1]), ⟨Submodule.zero_mem _, Submodule.mem_top⟩, ?_⟩
      ext j; fin_cases j <;> simp [f27_equiv1, Matrix.cons_val_two]

/-- `f27_M1` is linearly equivalent to `U₁(𝔽₂) ⊕ U₁(𝔽₂²)`. -/
theorem f27_M1_isEquiv_uniform_directSum :
    f27_M1.IsEquiv
      ((QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1).directSum
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)) := by
  let U₁ := QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1
  let U₂ := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1
  let M' := (U₁.directSum U₂).mapEquiv f27_equiv1
  have hU₁_free : U₁ = QMatroid.free (ZMod 2) (Fin 1 → ZMod 2) := by
    rw [QMatroid.free_def, Module.finrank_fin_fun]
  have hU₂_cf := QMatroid.uniform_isCyclicFlat_iff (F := ZMod 2) (E := Fin 2 → ZMod 2)
    1 (by decide) (by rw [Module.finrank_fin_fun]; decide)
  have hM'_cf : ∀ Z : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      M'.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = f27_Z1 := fun Z ↦ by
    have hmap : (Z.map f27_equiv1.symm.toLinearMap).map f27_equiv1.toLinearMap = Z := by
      rw [← Submodule.map_comp]; ext x; simp
    have heq : M'.IsCyclicFlat Z ↔
        (U₁.directSum U₂).IsCyclicFlat (Z.map f27_equiv1.symm.toLinearMap) := by
      conv_lhs => rw [← hmap]
      exact (QMatroid.mapEquivEquiv (U₁.directSum U₂) f27_equiv1).map_isCyclicFlat_iff _
    rw [heq, QMatroid.directSum_isCyclicFlat_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨Z₁, Z₂, hZ₁, hZ₂, hZeq⟩
      rw [hU₁_free, QMatroid.free_isCyclicFlat_iff] at hZ₁; rw [hU₂_cf] at hZ₂
      rcases hZ₁ with rfl; rcases hZ₂ with rfl | rfl
      · left; rw [← hmap, hZeq, Submodule.prod_bot, Submodule.map_bot]
      · right; rw [← hmap, hZeq, f27_equiv1_map_bot_prod_top]
    · rintro (rfl | rfl)
      · exact ⟨⊥, ⊥, by rw [hU₁_free, QMatroid.free_isCyclicFlat_iff],
          (hU₂_cf ⊥).mpr (Or.inl rfl), by rw [Submodule.map_bot, Submodule.prod_bot]⟩
      · exact ⟨⊥, ⊤, by rw [hU₁_free, QMatroid.free_isCyclicFlat_iff],
          (hU₂_cf ⊤).mpr (Or.inr rfl),
          by rw [← f27_equiv1_map_bot_prod_top, ← Submodule.map_comp]; ext x; simp⟩
  have heq_M : M' = f27_M1 := by
    refine QMatroid.ext_of_isCyclicFlat (fun Z ↦ (hM'_cf Z).trans (f27_M1_isCyclicFlat_iff Z).symm)
      fun Z hZ ↦ ?_
    rcases (hM'_cf Z).mp hZ with rfl | rfl
    · rw [M'.rk_bot, f27_M1.rk_bot]
    · rw [f27_M1_rk_Z1, ← f27_equiv1_map_bot_prod_top]
      change ((U₁.directSum U₂).mapEquiv f27_equiv1).rk _ = _
      rw [QMatroid.mapEquiv_rk_map, QMatroid.directSum_rk_prod, QMatroid.uniform_rk_apply,
        QMatroid.uniform_rk_apply, finrank_bot, finrank_top, Module.finrank_fin_fun]; decide
  exact heq_M ▸ ⟨(QMatroid.mapEquivEquiv (U₁.directSum U₂) f27_equiv1).symm⟩

/-- Characterization of the 10 cyclic flats of `f27_M = f27_M1.directSum f27_M2`. -/
theorem f27_M_isCyclicFlat_iff
    (Z : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 4 → ZMod 2))) :
    f27_M.IsCyclicFlat Z ↔
      ∃ Z₁ Z₂, (Z₁ = ⊥ ∨ Z₁ = f27_Z1) ∧
        (Z₂ = ⊥ ∨ Z₂ = ⊤ ∨ Z₂ = f27_W1 ∨ Z₂ = f27_W2 ∨ Z₂ = f27_W3) ∧ Z = Z₁.prod Z₂ := by
  rw [f27_M_def, f27_M1.directSum_isCyclicFlat_iff f27_M2]
  simp only [f27_M1_isCyclicFlat_iff, f27_M2_isCyclicFlat_iff]

/-- The top cyclic core of `f27_M` is `f27_Z1.prod ⊤`. -/
theorem f27_M_cyc_top : f27_M.cyc ⊤ = f27_Z1.prod ⊤ := by
  rw [f27_M_def, f27_M1.directSum_cyc_top f27_M2, f27_M1_cyc_top, f27_M2_cyc_top]

/-- `f27_M` has no loops (`f27_M.closure ⊥ = ⊥`). -/
theorem f27_M_closure_bot : f27_M.closure ⊥ = ⊥ := by
  rw [f27_M_def, f27_M1.directSum_closure_bot f27_M2, f27_M1_closure_bot, f27_M2_closure_bot,
    Submodule.prod_bot]

/-- Irreducible direct-sum decomposition `f27_M ≈ (U₁(𝔽₂) ⊕ U₁(𝔽₂²)) ⊕ f27_M2`. -/
theorem f27_M_isEquiv_irreducible_directSum :
    f27_M.IsEquiv
      (((QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1).directSum
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).directSum f27_M2) :=
  f27_M1_isEquiv_uniform_directSum.directSum (QMatroid.isEquiv_refl f27_M2)

end ExampleM1AndM

/-! ### 6. Cyclic Core and Separation of `f27_N` -/

section ExampleN

private lemma map_f27_G_injective :
    Function.Injective (QMatroid.matrixToLinearMap (ZMod 2) f27_G) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  let x₁ : Fin 3 → ZMod 2 := fun i ↦ x (Fin.castAdd 4 i)
  let x₂ : Fin 4 → ZMod 2 := fun j ↦ x (Fin.natAdd 3 j)
  have hx₁ : QMatroid.matrixToLinearMap (ZMod 2) f27_G1 x₁ = 0 := by
    ext i; have hi := congrFun hx (Fin.castAdd 2 i)
    rw [f27_G_def, matrixToLinearMap_blockDiagMatrix_castAdd] at hi; exact hi
  have hx₂ : QMatroid.matrixToLinearMap (ZMod 2) f27_G2 x₂ = 0 := by
    ext i; have hi := congrFun hx (Fin.natAdd 2 i)
    rw [f27_G_def, matrixToLinearMap_blockDiagMatrix_natAdd] at hi; exact hi
  have h10 : x₁ = 0 := map_f27_G1_injective (hx₁.trans (map_zero _).symm)
  have h20 : x₂ = 0 := map_f27_G2_injective (hx₂.trans (map_zero _).symm)
  ext k; obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 3) (n := 4)).surjective k
  cases s with
  | inl i => rw [finSumFinEquiv_apply_left]; exact congrFun h10 i
  | inr j => rw [finSumFinEquiv_apply_right]; exact congrFun h20 j

/-- The 6-dimensional cyclic-flat hyperplane `(f27_Z1.prod ⊤).map (sumProdFinEquiv (ZMod 2) 3 4)`
in `Fin 7 → ZMod 2`. -/
def f27_H6 : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  (f27_Z1.prod ⊤).map (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap

/-- Unfolded definition of `f27_H6`. -/
theorem f27_H6_def :
    f27_H6 = (f27_Z1.prod ⊤).map (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap := rfl

/-- `f27_H6` has dimension `6`. -/
theorem f27_H6_finrank : Module.finrank (ZMod 2) f27_H6 = 6 := by
  rw [f27_H6_def,
    ← (Submodule.equivMapOfInjective (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap
      (sumProdFinEquiv (ZMod 2) 3 4).injective _).finrank_eq,
    (f27_Z1.prodEquiv (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).finrank_eq,
    Module.finrank_prod, f27_Z1_finrank, finrank_top, Module.finrank_fin_fun]

/-- `f27_N` has no loops (`f27_N.closure ⊥ = ⊥`). -/
theorem f27_N_closure_bot : f27_N.closure ⊥ = ⊥ := by
  rw [QMatroid.closure_bot_eq_bot_iff, f27_N_def, QMatroid.ofMatrix_def]
  intro V hV; exact ofLinearMap_rk_eq_one_of_injective_of_finrank_eq_one _ map_f27_G_injective hV

/-- `f27_N` has rank `3` on `f27_H6`. -/
theorem f27_N_rk_H6 : f27_N.rk f27_H6 = 3 := by
  rw [f27_N_def, f27_G_def, f27_H6_def, blockDiag_rk_map_prod, ← f27_M1_def, ← f27_M2_def,
    f27_M1_rk_Z1, f27_M2.rk_top, f27_M2_rank]

/-- `f27_H6` is a cyclic flat of `f27_N`. -/
theorem f27_N_isCyclicFlat_H6 : f27_N.IsCyclicFlat f27_H6 := by
  rw [f27_N_def, f27_G_def, f27_H6_def]
  exact blockDiag_isCyclicFlat_of_prod f27_G1 f27_G2 f27_M1_isCyclicFlat_Z1
    ⟨f27_M2.isFlat_top, (f27_M2.isOpen_iff_isCyclic ⊤).mpr f27_M2_cyc_top⟩

private lemma notMem_f27_H6_of_sum_ne_zero {v : Fin 7 → ZMod 2}
    (hv : v 0 + v 1 + v 2 ≠ 0) : v ∉ f27_H6 := by
  intro hm; rw [f27_H6_def] at hm
  rcases Submodule.mem_map.mp hm with ⟨⟨p₁, p₂⟩, ⟨hp₁, -⟩, hp_eq⟩
  simp only [LinearEquiv.coe_coe] at hp_eq
  have h1 : p₁ ∈ f27_Z1 := hp₁; rw [f27_Z1_def, mem_span_pair_iff] at h1
  obtain ⟨a, b, rfl⟩ := h1
  have hv0 : v 0 = a := by
    have h := congrFun hp_eq (Fin.castAdd 4 0)
    rw [sumProdFinEquiv_apply_castAdd] at h; simpa using h.symm
  have hv1 : v 1 = b := by
    have h := congrFun hp_eq (Fin.castAdd 4 1)
    rw [sumProdFinEquiv_apply_castAdd] at h; simpa using h.symm
  have hv2 : v 2 = a + b := by
    have h := congrFun hp_eq (Fin.castAdd 4 2)
    rw [sumProdFinEquiv_apply_castAdd] at h; simpa [Matrix.cons_val_two] using h.symm
  apply hv; rw [hv0, hv1, hv2]; fin_cases a <;> fin_cases b <;> decide

/-- The vector `(0, 0, 1, 0, 0, 1, 0)` does not lie in the cyclic core `f27_N.cyc ⊤`. -/
theorem f27_N_not_mem_cyc_top : (![0, 0, 1, 0, 0, 1, 0] : Fin 7 → ZMod 2) ∉ f27_N.cyc ⊤ := by
  let v : Fin 7 → ZMod 2 := ![0, 0, 1, 0, 0, 1, 0]
  have hv_not : v ∉ f27_H6 := notMem_f27_H6_of_sum_ne_zero (by simp [v, Matrix.cons_val_two])
  have hsup : f27_H6 ⊔ (ZMod 2) ∙ v = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Submodule.finrank_sup_span_singleton hv_not, f27_H6_finrank, Module.finrank_fin_fun])
  intro hmem
  have hrk := (f27_N.mem_cyc_iff ⊤ v).mp hmem |>.2 f27_H6 le_top hsup
  rw [f27_N_rk_H6, f27_N.rk_top, f27_N_rank] at hrk; omega

/-- The top cyclic core `f27_N.cyc ⊤` equals the 6-dimensional hyperplane `f27_H6`. -/
theorem f27_N_cyc_top : f27_N.cyc ⊤ = f27_H6 := by
  have hle : f27_H6 ≤ f27_N.cyc ⊤ := f27_N_isCyclicFlat_H6.isOpen.le_cyc le_top
  have hne : f27_N.cyc ⊤ ≠ ⊤ := fun htop ↦
    f27_N_not_mem_cyc_top (htop.symm ▸ Submodule.mem_top)
  have hlt_dim := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top, Module.finrank_fin_fun] at hlt_dim
  have hge_dim := Submodule.finrank_mono hle
  rw [f27_H6_finrank] at hge_dim
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [f27_H6_finrank]; omega)).symm

/-- The cyclic core `f27_N.cyc ⊤` has dimension `6`. -/
theorem f27_N_finrank_cyc_top : Module.finrank (ZMod 2) (f27_N.cyc ⊤) = 6 := by
  rw [f27_N_cyc_top, f27_H6_finrank]

/-- A 2-dimensional subspace of `Fin 7 → ZMod 2` separating `f27_N` from `f27_M`. -/
def f27_sepPlane : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 0, 1, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 1, 1]}

/-- Unfolded definition of `f27_sepPlane`. -/
theorem f27_sepPlane_def :
    f27_sepPlane =
      Submodule.span (ZMod 2) {![1, 0, 1, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 1, 1]} := rfl

private lemma f27_sepPlane_finrank : Module.finrank (ZMod 2) f27_sepPlane = 2 :=
  finrank_span_pair_eq_two (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    fun c hc ↦ by have h1 := congrFun hc 1; simp at h1

private lemma sep_u_castAdd :
    (fun i : Fin 3 ↦ (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → ZMod 2) (Fin.castAdd 4 i)) =
      ![1, 0, 1] := by ext i; fin_cases i <;> rfl

private lemma sep_v_castAdd :
    (fun i : Fin 3 ↦ (![1, 1, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) (Fin.castAdd 4 i)) =
      ![1, 1, 0] := by ext i; fin_cases i <;> rfl

private lemma sep_u_natAdd :
    (fun j : Fin 4 ↦ (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → ZMod 2) (Fin.natAdd 3 j)) =
      ![0, 0, 0, 1] := by ext j; fin_cases j <;> rfl

private lemma sep_v_natAdd :
    (fun j : Fin 4 ↦ (![1, 1, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) (Fin.natAdd 3 j)) =
      ![0, 0, 1, 1] := by ext j; fin_cases j <;> rfl

/-- `f27_sepPlane` is dependent in `f27_N` (`f27_N.rk f27_sepPlane = 1 < 2`). -/
theorem f27_sepPlane_not_isIndep_N : ¬ f27_N.IsIndep f27_sepPlane := by
  have hG (v : Fin 7 → ZMod 2) :
      QMatroid.matrixToLinearMap (ZMod 2) f27_G v =
        ![QMatroid.matrixToLinearMap (ZMod 2) f27_G1 (fun j ↦ v (Fin.castAdd 4 j)) 0,
          QMatroid.matrixToLinearMap (ZMod 2) f27_G1 (fun j ↦ v (Fin.castAdd 4 j)) 1,
          QMatroid.matrixToLinearMap (ZMod 2) f27_G2 (fun j ↦ v (Fin.natAdd 3 j)) 0,
          QMatroid.matrixToLinearMap (ZMod 2) f27_G2 (fun j ↦ v (Fin.natAdd 3 j)) 1] := by
    rw [f27_G_def]; ext i; fin_cases i <;> dsimp only
    · exact matrixToLinearMap_blockDiagMatrix_castAdd f27_G1 f27_G2 v 0
    · exact matrixToLinearMap_blockDiagMatrix_castAdd f27_G1 f27_G2 v 1
    · exact matrixToLinearMap_blockDiagMatrix_natAdd f27_G1 f27_G2 v 0
    · exact matrixToLinearMap_blockDiagMatrix_natAdd f27_G1 f27_G2 v 1
  have hrk : f27_N.rk f27_sepPlane = 1 := by
    rw [f27_N_def, QMatroid.ofMatrix_def, f27_sepPlane_def]
    refine ofLinearMap_rk_span_pair_eq_one (QMatroid.matrixToLinearMap (ZMod 2) f27_G)
      (w := ![1, 1, 1, ω8]) (c₁ := ω8) (c₂ := 1)
      (fun h ↦ by have h0 := congrFun h 0; simp at h0) one_ne_zero ?_ ?_
    · rw [hG, sep_u_castAdd, sep_u_natAdd, map_f27_G1_apply, map_f27_G2_apply]
      ext i; fin_cases i <;>
        (dsimp only; simp [Matrix.cons_val_two, Matrix.cons_val_three, gf8_add_self, sq])
    · rw [hG, sep_v_castAdd, sep_v_natAdd, map_f27_G1_apply, map_f27_G2_apply]
      ext i; fin_cases i <;>
        (dsimp only; simp [Matrix.cons_val_two, Matrix.cons_val_three, gf8_add_self])
  rw [QMatroid.isIndep_def, hrk, f27_sepPlane_finrank]; decide

private lemma inf_prod_eq_bot_of_fst_two_zero
    {P' : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 4 → ZMod 2))}
    (hP'_mem : ∀ w ∈ P', ∃ a b : ZMod 2,
      w = (a • (![1, 0, 1] : Fin 3 → ZMod 2) + b • (![1, 1, 0] : Fin 3 → ZMod 2),
           a • (![0, 0, 0, 1] : Fin 4 → ZMod 2) + b • (![0, 0, 1, 1] : Fin 4 → ZMod 2)))
    {Z₁ : Submodule (ZMod 2) (Fin 3 → ZMod 2)} {Z₂ : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hZ₂ : ∀ y ∈ Z₂, y 0 = 0 → y 1 = 0 → y = 0) :
    P' ⊓ Z₁.prod Z₂ = ⊥ := by
  refine eq_bot_iff.mpr fun w ⟨hwP, hwZ⟩ ↦ ?_
  obtain ⟨a, b, rfl⟩ := hP'_mem w hwP
  have hy := hZ₂ _ hwZ.2 (by simp) (by simp)
  have hb : b = 0 := by simpa [Matrix.cons_val_two] using congrFun hy 2
  have hab : a + b = 0 := by simpa [Matrix.cons_val_three] using congrFun hy 3
  subst hb; simp only [add_zero] at hab; subst hab; simp

/-- `f27_sepPlane` is independent in `f27_M` (transported along `sumProdFinEquiv`). -/
theorem f27_sepPlane_isIndep_M :
    (f27_M.mapEquiv (sumProdFinEquiv (ZMod 2) 3 4)).IsIndep f27_sepPlane := by
  let e := sumProdFinEquiv (ZMod 2) 3 4
  let P' : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 4 → ZMod 2)) :=
    f27_sepPlane.map e.symm.toLinearMap
  have hP'_finrank : Module.finrank (ZMod 2) P' = 2 := by
    have h1 :=
      (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective f27_sepPlane).finrank_eq
    linarith [f27_sepPlane_finrank]
  have hP'_mem : ∀ w ∈ P', ∃ a b : ZMod 2,
      w = (a • (![1, 0, 1] : Fin 3 → ZMod 2) + b • (![1, 1, 0] : Fin 3 → ZMod 2),
           a • (![0, 0, 0, 1] : Fin 4 → ZMod 2) + b • (![0, 0, 1, 1] : Fin 4 → ZMod 2)) := by
    rintro w ⟨x, hx, rfl⟩
    change x ∈ f27_sepPlane at hx; rw [f27_sepPlane_def, mem_span_pair_iff] at hx
    obtain ⟨a, b, rfl⟩ := hx
    refine ⟨a, b, ?_⟩
    dsimp only [e, LinearEquiv.coe_coe]
    rw [sumProdFinEquiv_symm_apply]
    exact Prod.ext
      (by ext i; fin_cases i <;> rfl)
      (by ext j; fin_cases j <;> rfl)
  have hInd_P' : f27_M.IsIndep P' := by
    rw [QMatroid.isIndep_iff_forall_isCyclicFlat]; intro Z hZ
    obtain ⟨Z₁, Z₂, hZ₁, hZ₂, rfl⟩ := (f27_M_isCyclicFlat_iff Z).mp hZ
    rcases hZ₁ with rfl | rfl
    · have hinf : P' ⊓ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod Z₂ = ⊥ := by
        refine eq_bot_iff.mpr fun w ⟨hwP, hwZ⟩ ↦ ?_
        obtain ⟨a, b, rfl⟩ := hP'_mem w hwP
        have hw1 := hwZ.1
        have h1 : b = 0 := by simpa using congrFun hw1 1
        have h2 : a = 0 := by simpa [Matrix.cons_val_two] using congrFun hw1 2
        subst h1 h2; simp
      rw [hinf, finrank_bot]; exact Nat.zero_le _
    · have hle2 : Module.finrank (ZMod 2) ↥(P' ⊓ f27_Z1.prod Z₂) ≤ 2 :=
        (Submodule.finrank_mono inf_le_left).trans_eq hP'_finrank
      rcases hZ₂ with rfl | rfl | rfl | rfl | rfl
      · rw [inf_prod_eq_bot_of_fst_two_zero hP'_mem fun _ hy _ _ ↦ hy, finrank_bot]; omega
      · rw [f27_M_def, f27_M1.directSum_rk_prod f27_M2, f27_M1_rk_Z1, f27_M2.rk_top, f27_M2_rank]
        omega
      · rw [inf_prod_eq_bot_of_fst_two_zero hP'_mem (fun _ hy ↦ eq_zero_of_mem_W1 hy), finrank_bot]
        omega
      · rw [inf_prod_eq_bot_of_fst_two_zero hP'_mem (fun _ hy ↦ eq_zero_of_mem_W2 hy), finrank_bot]
        omega
      · rw [f27_M_def, f27_M1.directSum_rk_prod f27_M2, f27_M1_rk_Z1, f27_M2_rk_W3]; omega
  have hmap_back : P'.map e.toLinearMap = f27_sepPlane := by
    dsimp only [P']; rw [← Submodule.map_comp]; ext x; simp
  change (f27_M.mapEquiv e).IsIndep f27_sepPlane; rw [← hmap_back]
  exact ((QMatroid.mapEquivEquiv f27_M e).map_isIndep_iff P').mpr hInd_P'

/-- The block-diagonal representation `f27_N` differs from the direct sum `f27_M`. -/
theorem f27_N_ne_mapEquiv_M :
    f27_N ≠ f27_M.mapEquiv (sumProdFinEquiv (ZMod 2) 3 4) := fun hEq ↦
  f27_sepPlane_not_isIndep_N (hEq ▸ f27_sepPlane_isIndep_M)

end ExampleN

end Papers.arxiv_2302_02260
