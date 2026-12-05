module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.BlockNormalForm
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.RankOneOrder
public import Papers.arxiv_2303_00862.TraceGroup

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Ring

/-!
# Orbit Equivalence under `G(τ)` and Weighted-Digraph Conjugation

Formalization of the explicit `traceAction` algebra isomorphism, the weighted-digraph conjugation
description of `G_P(τ)`, preservation of `IsBlockTraceMatrix` under `G(τ)`, and the `G(τ)`-orbit
characterization of isomorphism in `E(τ)` from Calderón Martín, Fernández Ouaridi, and Kaygorodov,
*Non-degenerate evolution algebras* (`arXiv:2303.00862v1`), proved under standard Lean axioms.

## Main declarations

- **Action isomorphism & digraph conjugation**: `colOfMatrixEquivOfTraceAction`,
  `hadamardSq_permMatrix`, `inv_permMatrix_eq_transpose`, `traceAction_permMatrix_eq_conj`,
  `matrixDigraph_iso_traceAction_permMatrix`, `traceAction_permMatrix_weight`
- **Orbit equivalence in `E(τ)`**: `traceAction_mem_isBlockTraceMatrix`,
  `equiv_colOfMatrix_iff_exists_traceGroup`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Section 2):
  - Remark `\label{groups}`(i)–(iii) (lines 662–686): `colOfMatrixEquivOfTraceAction`,
    `traceAction_mem_isBlockTraceMatrix`, `equiv_colOfMatrix_iff_exists_traceGroup`.
  - Weighted-digraph conjugation under `G_P(τ)` (lines 761–764): `hadamardSq_permMatrix`,
    `inv_permMatrix_eq_transpose`, `traceAction_permMatrix_eq_conj`,
    `matrixDigraph_iso_traceAction_permMatrix`, `traceAction_permMatrix_weight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### Orbits of `G(τ)` on `IsBlockTraceMatrix` and weighted-digraph conjugation -/

section TraceOrbits

private theorem colOfMatrixEquivOfTraceAction_map_mul {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hrep : HasRepeatedBlockCols M) {g : GL (BlockIdx τ) F} (hg : g ∈ traceGroup F iRoot τ)
    (x y : colOfMatrix (traceAction g M)) :
    (Matrix.toLinOfInv (colStdBasis (traceAction g M)) (colStdBasis M)
        (Units.mul_inv g) (Units.inv_mul g)) (x * y) =
      (Matrix.toLinOfInv (colStdBasis (traceAction g M)) (colStdBasis M)
          (Units.mul_inv g) (Units.inv_mul g)) x *
        (Matrix.toLinOfInv (colStdBasis (traceAction g M)) (colStdBasis M)
          (Units.mul_inv g) (Units.inv_mul g)) y := by
  let M' := traceAction g M
  let b' := colStdBasis M'; let b := colStdBasis M
  let eLin : colOfMatrix M' ≃ₗ[F] colOfMatrix M :=
    Matrix.toLinOfInv b' b (Units.mul_inv g) (Units.inv_mul g)
  have htoMat : LinearMap.toMatrix b' b eLin.toLinearMap =
      (g : Matrix (BlockIdx τ) (BlockIdx τ) F) := by
    rw [show eLin.toLinearMap = Matrix.toLin b' b (g : Matrix _ _ F) from rfl,
      LinearMap.toMatrix_toLin]
  have hf_basis (j k : BlockIdx τ) : eLin (b' j) k =
      (g : Matrix (BlockIdx τ) (BlockIdx τ) F) k j := by
    simpa [LinearMap.toMatrix_apply, b', b] using congrArg (fun N ↦ N k j) htoMat
  have hgM : (g : Matrix (BlockIdx τ) (BlockIdx τ) F) * M' =
      M * hadamardSq (g : Matrix (BlockIdx τ) (BlockIdx τ) F) := by
    dsimp only [M']; rw [traceAction_eq_gl_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h1 : (g : Matrix (BlockIdx τ) (BlockIdx τ) F) *
        ((g⁻¹ : GL (BlockIdx τ) F) : Matrix (BlockIdx τ) (BlockIdx τ) F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [h1, Matrix.one_mul]
  have hmul_b (p q : BlockIdx τ) : eLin (b' p * b' q) = eLin (b' p) * eLin (b' q) := by
    by_cases hpq : p = q
    · subst hpq; funext k
      have h1 : eLin (b' p * b' p) k =
          ((g : Matrix (BlockIdx τ) (BlockIdx τ) F) * M') k p := by
        rw [mul_self_eq_sum_colStructureMatrix b' p, colStructureMatrix_stdBasis, map_sum,
          colOfMatrix_sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, colOfMatrix_smul_apply, hf_basis r k]; ring
      have h2 : (eLin (b' p) * eLin (b' p)) k =
          (M * hadamardSq (g : Matrix (BlockIdx τ) (BlockIdx τ) F)) k p := by
        rw [colOfMatrix_mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hf_basis p i, hadamardSq_apply, sq]
      rw [h1, h2, hgM]
    · rw [isNaturalBasis_colStdBasis M' p q hpq, map_zero]; funext k
      rw [colOfMatrix_zero_apply, colOfMatrix_mul_apply]
      simpa only [hf_basis] using (ortho_weighted_of_mem_traceGroup hrep hg p q hpq k).symm
  change eLin (x * y) = eLin x * eLin y
  rw [colOfMatrix_mul_eq_sum_basis x y, map_sum]
  conv_rhs => rw [(b'.sum_repr x).symm, (b'.sum_repr y).symm]
  rw [map_sum, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  exact congrArg (_ • ·) (hmul_b i j)

/-- Explicit algebra isomorphism `colOfMatrix (traceAction g M) ≃ₙₐ[F] colOfMatrix M` induced by
any `g ∈ traceGroup F iRoot τ` on a repeated-column block matrix `M`. -/
noncomputable def colOfMatrixEquivOfTraceAction {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hrep : HasRepeatedBlockCols M) {g : GL (BlockIdx τ) F} (hg : g ∈ traceGroup F iRoot τ) :
    colOfMatrix (traceAction g M) ≃ₙₐ[F] colOfMatrix M :=
  { Matrix.toLinOfInv (colStdBasis (traceAction g M)) (colStdBasis M)
        (Units.mul_inv g) (Units.inv_mul g) with
    map_mul' := colOfMatrixEquivOfTraceAction_map_mul hrep hg }

@[simp, grind =] theorem colOfMatrixEquivOfTraceAction_basis {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hrep : HasRepeatedBlockCols M) {g : GL (BlockIdx τ) F} (hg : g ∈ traceGroup F iRoot τ)
    (j k : BlockIdx τ) :
    colOfMatrixEquivOfTraceAction hrep hg (colStdBasis (traceAction g M) j) k =
      (g : Matrix (BlockIdx τ) (BlockIdx τ) F) k j := by
  have htoMat : LinearMap.toMatrix (colStdBasis (traceAction g M)) (colStdBasis M)
      (Matrix.toLin (colStdBasis (traceAction g M)) (colStdBasis M)
        (g : Matrix (BlockIdx τ) (BlockIdx τ) F)) =
      (g : Matrix (BlockIdx τ) (BlockIdx τ) F) :=
    LinearMap.toMatrix_toLin _ _ _
  have hev : (colOfMatrixEquivOfTraceAction hrep hg (colStdBasis (traceAction g M) j)) =
      Matrix.toLin (colStdBasis (traceAction g M)) (colStdBasis M)
        (g : Matrix (BlockIdx τ) (BlockIdx τ) F) (colStdBasis (traceAction g M) j) := rfl
  rw [hev]
  have hlt := congrArg (fun N ↦ N k j) htoMat
  rw [LinearMap.toMatrix_apply, colStdBasis_repr_apply] at hlt
  exact hlt

/-- `hadamardSq (π.permMatrix R) = π.permMatrix R` for any permutation `π` (line 763). -/
theorem hadamardSq_permMatrix {ι R : Type*} [DecidableEq ι] [Semiring R] (π : Equiv.Perm ι) :
    hadamardSq (π.permMatrix R) = π.permMatrix R := by
  ext i j; rw [hadamardSq_apply, permMatrix_apply_eq]; split_ifs <;> simp

/-- `(π.permMatrix F)⁻¹ = (π.permMatrix F).transpose` for any permutation `π` (line 763). -/
theorem inv_permMatrix_eq_transpose {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (π : Equiv.Perm ι) : (π.permMatrix F)⁻¹ = (π.permMatrix F).transpose := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Conjugation formula for permutation matrices (line 763): `traceAction p M` equals both
`Pᵀ * M * P` and `M.submatrix π.symm π.symm`. -/
theorem traceAction_permMatrix_eq_conj {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (π : Equiv.Perm ι) {p : GL ι F} (hp : (p : Matrix ι ι F) = π.permMatrix F)
    (M : Matrix ι ι F) :
    traceAction p M = (π.permMatrix F).transpose * M * π.permMatrix F ∧
      traceAction p M = M.submatrix π.symm π.symm := by
  have h1 : traceAction p M = (π.permMatrix F).transpose * M * π.permMatrix F := by
    rw [traceAction_eq_inv_mul, hp, inv_permMatrix_eq_transpose, hadamardSq_permMatrix]
  refine ⟨h1, ?_⟩
  have ht : (π.permMatrix F).transpose = Equiv.Perm.permMatrix F π.symm :=
    Matrix.transpose_permMatrix π
  rw [h1]; ext i j; rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_eq_single (π.symm j)]
  · rw [permMatrix_apply_eq_one _ (π.apply_symm_apply j), mul_one, Matrix.mul_apply,
      Fintype.sum_eq_single (π.symm i)]
    · rw [ht, permMatrix_apply_eq_one _ rfl, one_mul]
    · intro a ha; rw [ht, permMatrix_apply_eq_zero _ ha.symm, zero_mul]
  · intro b hb; rw [permMatrix_apply_eq_zero _
      (fun h ↦ hb (π.injective (h.trans (π.apply_symm_apply j).symm))), mul_zero]

/-- Weighted-digraph isomorphism under `G_P(τ)` (lines 761–764): the permutation `π` gives a
digraph isomorphism `matrixDigraph M ≃g matrixDigraph (traceAction p M)` preserving edge weights. -/
def matrixDigraph_iso_traceAction_permMatrix {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (π : Equiv.Perm ι) {p : GL ι F} (hp : (p : Matrix ι ι F) = π.permMatrix F)
    (M : Matrix ι ι F) :
    (EvolutionAlgebra.matrixDigraph M).Iso (EvolutionAlgebra.matrixDigraph (traceAction p M)) where
  toEquiv := π
  map_rel_iff' := fun {a b} ↦ by
    rw [EvolutionAlgebra.matrixDigraph_adj, EvolutionAlgebra.matrixDigraph_adj,
      (traceAction_permMatrix_eq_conj π hp M).2, Matrix.submatrix_apply, π.symm_apply_apply,
      π.symm_apply_apply]

theorem traceAction_permMatrix_weight {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (π : Equiv.Perm ι) {p : GL ι F} (hp : (p : Matrix ι ι F) = π.permMatrix F)
    (M : Matrix ι ι F) (i j : ι) : traceAction p M (π i) (π j) = M i j := by
  rw [(traceAction_permMatrix_eq_conj π hp M).2, Matrix.submatrix_apply, π.symm_apply_apply,
    π.symm_apply_apply]

private theorem isBlockTraceMatrix_traceAction_diag {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M) {d : GL (BlockIdx τ) F}
    (hd : d ∈ blockDiagSubgroup F iRoot τ) :
    IsBlockTraceMatrix F iRoot τ (traceAction d M) := by
  rcases (isBlockTraceMatrix_iff.mp hM) with ⟨hdiag, hrep, hnd, hspan2⟩
  rcases mem_blockDiagSubgroup_iff.mp hd with ⟨D, hdM, hAut⟩
  have hAut' : ∀ k : Fin τ.length,
      (∃ φ : (τ.get k).toAlg F iRoot ≃ₙₐ[F] (τ.get k).toAlg F iRoot, autMatrix φ = D k) ∧
        (∃ lam : F, lam ≠ 0 ∧
          (D k).transpose * D k = lam • (1 : Matrix (Fin (τ.get k).dim) (Fin (τ.get k).dim) F)) :=
    fun k ↦ isBlockAutMatrix_iff.mp (hAut k)
  have hd_tr : d ∈ traceGroup F iRoot τ := blockDiagSubgroup_le_traceGroup F iRoot τ hd
  have hdInv : ((d⁻¹ : GL (BlockIdx τ) F) : Matrix (BlockIdx τ) (BlockIdx τ) F) =
      Matrix.blockDiagonal' (fun k ↦ (D k)⁻¹) := by
    have hmul : Matrix.blockDiagonal' (fun k ↦ (D k)⁻¹) *
        (d : Matrix (BlockIdx τ) (BlockIdx τ) F) = 1 := by
      rw [hdM, ← Matrix.blockDiagonal'_mul]
      have h1 : (fun k ↦ (D k)⁻¹ * D k) = fun _ ↦ 1 := funext fun k ↦ by
        rcases (hAut' k).2 with ⟨l, hl, hC⟩
        exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_of_transpose_mul_self_smul hl hC))
      rw [h1, show (fun _ : Fin τ.length ↦ (1 : Matrix _ _ F)) = 1 from rfl,
        Matrix.blockDiagonal'_one]
    have hinv : ((d⁻¹ : GL (BlockIdx τ) F) : Matrix (BlockIdx τ) (BlockIdx τ) F) =
        (d : Matrix (BlockIdx τ) (BlockIdx τ) F)⁻¹ :=
      (Matrix.inv_eq_left_inv (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])).symm
    rw [hinv, Matrix.inv_eq_left_inv hmul]
  have hhad : hadamardSq (d : Matrix (BlockIdx τ) (BlockIdx τ) F) =
      Matrix.blockDiagonal' (fun k ↦ hadamardSq (D k)) := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; rw [hadamardSq_apply, hdM]; by_cases hk : k₁ = k₂
    · subst hk; simp [Matrix.blockDiagonal'_apply_eq, hadamardSq_apply]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk]
  have hMhad (q : BlockIdx τ) (k : Fin τ.length) (j : Fin (τ.get k).dim) :
      (M * hadamardSq (d : Matrix (BlockIdx τ) (BlockIdx τ) F)) q ⟨k, j⟩ =
        (Classical.choose (hAut' k).2) * M q ⟨k, j⟩ := by
    rw [hhad, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single k]
    · have hlam := (Classical.choose_spec (hAut' k).2).2
      have hsum : ∑ i : Fin (τ.get k).dim, (D k i j) ^ 2 = Classical.choose (hAut' k).2 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrArg (fun N ↦ N j j) hlam
      calc ∑ i : Fin (τ.get k).dim, M q ⟨k, i⟩ * Matrix.blockDiagonal' (fun k ↦ hadamardSq (D k))
            ⟨k, i⟩ ⟨k, j⟩
          = ∑ i : Fin (τ.get k).dim, M q ⟨k, j⟩ * (D k i j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            rw [hasRepeatedBlockCols_iff.mp hrep q k i j, Matrix.blockDiagonal'_apply_eq,
              hadamardSq_apply]
        _ = M q ⟨k, j⟩ * ∑ i : Fin (τ.get k).dim, (D k i j) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (Classical.choose (hAut' k).2) * M q ⟨k, j⟩ := by rw [hsum, mul_comm]
    · intro k' hk'; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk', mul_zero]
  have hrep' : HasRepeatedBlockCols (traceAction d M) :=
      hasRepeatedBlockCols_iff.mpr fun p k j₁ j₂ ↦ by
    rw [traceAction_eq_gl_inv, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hMhad q k j₁, hMhad q k j₂, hasRepeatedBlockCols_iff.mp hrep q k j₁ j₂]
  let φ := colOfMatrixEquivOfTraceAction hrep hd_tr
  refine isBlockTraceMatrix_iff.mpr ⟨fun k i j ↦ ?_, hrep',
    (NonAssocAlgebra.isNonDegenerate_congr φ).mpr hnd, fun k₁ k₂ hk j₁ j₂ ↦ ?_⟩
  · rw [traceAction_eq_gl_inv, hdInv, hhad, Matrix.mul_assoc, Matrix.mul_apply,
      ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single k]
    · have hinner (m : Fin (τ.get k).dim) :
          (M * Matrix.blockDiagonal' (fun k ↦ hadamardSq (D k))) ⟨k, m⟩ ⟨k, j⟩ =
            ((τ.get k).toMatrix F iRoot * hadamardSq (D k)) m j := by
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
          Fintype.sum_eq_single k]
        · refine Finset.sum_congr rfl fun r _ ↦ by
            rw [hdiag k m r, Matrix.blockDiagonal'_apply_eq]
        · intro k' hk'; refine Finset.sum_eq_zero fun r _ ↦ by
            rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk', mul_zero]
      have hblock : ∑ m : Fin (τ.get k).dim,
          Matrix.blockDiagonal' (fun k ↦ (D k)⁻¹) ⟨k, i⟩ ⟨k, m⟩ *
            (M * Matrix.blockDiagonal' (fun k ↦ hadamardSq (D k))) ⟨k, m⟩ ⟨k, j⟩ =
          ((D k)⁻¹ * ((τ.get k).toMatrix F iRoot * hadamardSq (D k))) i j := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun m _ ↦ by
          rw [Matrix.blockDiagonal'_apply_eq, hinner m]
      rw [hblock]
      rcases (hAut' k).1 with ⟨ψ, hψ⟩
      have hmulψ : D k * (τ.get k).toMatrix F iRoot =
          (τ.get k).toMatrix F iRoot * hadamardSq (D k) := by
        have hch := toMatrix_mul_colStructureMatrix (colStdBasis ((τ.get k).toMatrix F iRoot))
          ((colStdBasis _).map (NonAssocAlgebra.toLinearEquiv ψ)) (isNaturalBasis_colStdBasis _)
        have hinv (z : (τ.get k).toAlg F iRoot) :
            (NonAssocAlgebra.toLinearEquiv ψ).symm (ψ z) = z :=
          (NonAssocAlgebra.toLinearEquiv ψ).symm_apply_eq.mpr rfl
        have hstr : colStructureMatrix ((colStdBasis ((τ.get k).toMatrix F iRoot)).map
            (NonAssocAlgebra.toLinearEquiv ψ)) = (τ.get k).toMatrix F iRoot := by
          ext a b; rw [colStructureMatrix_apply]
          simp only [Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
            NonAssocAlgebra.toLinearEquiv_apply, ← map_mul ψ, hinv, colStdBasis_repr_apply]
          rw [colStdBasis_mul_self_apply]
        rwa [colStructureMatrix_stdBasis, hstr, ← autMatrix_def, hψ] at hch
      rw [← hmulψ, ← Matrix.mul_assoc]
      rcases (hAut' k).2 with ⟨l, hl, hC⟩
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_of_transpose_mul_self_smul hl hC)), Matrix.one_mul]
    · intro k' hk'; refine Finset.sum_eq_zero fun m _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul]
  · have himg (k : Fin τ.length) (j : Fin (τ.get k).dim) :
        φ (colStdBasis (traceAction d M) ⟨k, j⟩ * colStdBasis (traceAction d M) ⟨k, j⟩) =
          (Classical.choose (hAut' k).2) • (colStdBasis M ⟨k, j⟩ * colStdBasis M ⟨k, j⟩) := by
      have hmulM : (d : Matrix (BlockIdx τ) (BlockIdx τ) F) * traceAction d M =
          M * hadamardSq (d : Matrix (BlockIdx τ) (BlockIdx τ) F) := by
        rw [traceAction_eq_gl_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        have h1 : (d : Matrix (BlockIdx τ) (BlockIdx τ) F) *
            ((d⁻¹ : GL (BlockIdx τ) F) : Matrix (BlockIdx τ) (BlockIdx τ) F) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [h1, Matrix.one_mul]
      funext q
      have h1 : φ (colStdBasis (traceAction d M) ⟨k, j⟩ *
            colStdBasis (traceAction d M) ⟨k, j⟩) q =
          ((d : Matrix (BlockIdx τ) (BlockIdx τ) F) * traceAction d M) q ⟨k, j⟩ := by
        rw [mul_self_eq_sum_colStructureMatrix (colStdBasis (traceAction d M)) ⟨k, j⟩,
          colStructureMatrix_stdBasis, map_sum, colOfMatrix_sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, colOfMatrix_smul_apply]
        have hfb : φ (colStdBasis (traceAction d M) r) q =
            (d : Matrix (BlockIdx τ) (BlockIdx τ) F) q r :=
          colOfMatrixEquivOfTraceAction_basis hrep hd_tr r q
        rw [hfb]; ring
      rw [h1, hmulM, hMhad q k j, colOfMatrix_smul_apply, colStdBasis_mul_self_apply]
    let u₁ := colStdBasis (traceAction d M) ⟨k₁, j₁⟩ * colStdBasis (traceAction d M) ⟨k₁, j₁⟩
    let u₂ := colStdBasis (traceAction d M) ⟨k₂, j₂⟩ * colStdBasis (traceAction d M) ⟨k₂, j₂⟩
    let v₁ := colStdBasis M ⟨k₁, j₁⟩ * colStdBasis M ⟨k₁, j₁⟩
    let v₂ := colStdBasis M ⟨k₂, j₂⟩ * colStdBasis M ⟨k₂, j₂⟩
    have hmap : (Submodule.span F (insert u₁ {u₂})).map
          (NonAssocAlgebra.toLinearEquiv φ).toLinearMap =
        Submodule.span F (insert v₁ {v₂}) := by
      rw [Submodule.map_span, Set.image_pair]
      simp only [LinearEquiv.coe_coe, NonAssocAlgebra.toLinearEquiv_apply, u₁, u₂,
        himg k₁ j₁, himg k₂ j₂]
      have hnz1 := (Classical.choose_spec (hAut' k₁).2).1
      have hnz2 := (Classical.choose_spec (hAut' k₂).2).1
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ (rfl | rfl)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
      · rintro _ (rfl | rfl)
        · rw [show v₁ = (Classical.choose (hAut' k₁).2)⁻¹ •
              (Classical.choose (hAut' k₁).2 • v₁) by simp [hnz1]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
        · rw [show v₂ = (Classical.choose (hAut' k₂).2)⁻¹ •
              (Classical.choose (hAut' k₂).2 • v₂) by simp [hnz2]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
    change Module.finrank F (Submodule.span F (insert u₁ {u₂})) = 2
    rw [← (Submodule.equivMapOfInjective (NonAssocAlgebra.toLinearEquiv φ).toLinearMap
      (NonAssocAlgebra.toLinearEquiv φ).injective _).symm.finrank_eq, hmap]
    exact hspan2 k₁ k₂ hk j₁ j₂

private theorem toMatrix_cast {F : Type*} [Field F] {iRoot : F}
    {t₁ t₂ : CanonicalRankOneType} (ht : t₁ = t₂) (i j : Fin t₂.dim) :
    t₁.toMatrix F iRoot (Fin.cast (by rw [ht]) i) (Fin.cast (by rw [ht]) j) =
      t₂.toMatrix F iRoot i j := by
  subst ht; rfl

private theorem isBlockTraceMatrix_traceAction_perm {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M) {p : GL (BlockIdx τ) F}
    (hp : p ∈ blockPermSubgroup F τ) :
    IsBlockTraceMatrix F iRoot τ (traceAction p M) := by
  rcases (isBlockTraceMatrix_iff.mp hM) with ⟨hdiag, hrep, hnd, hspan2⟩
  rcases mem_blockPermSubgroup_iff.mp hp with ⟨σ, hσ, hpM⟩
  let π := blockPermEquiv σ hσ
  have hsub : traceAction p M = M.submatrix π.symm π.symm :=
    (traceAction_permMatrix_eq_conj π hpM M).2
  have hp_tr : p ∈ traceGroup F iRoot τ :=
    blockPermSubgroup_le_traceGroup F iRoot τ (mem_blockPermSubgroup_iff.mpr ⟨σ, hσ, hpM⟩)
  let φ : colOfMatrix (traceAction p M) ≃ₙₐ[F] colOfMatrix M :=
    colOfMatrixEquivOfTraceAction hrep hp_tr
  refine isBlockTraceMatrix_iff.mpr
    ⟨fun k i j ↦ ?_, hasRepeatedBlockCols_iff.mpr fun q k j₁ j₂ ↦ ?_,
      (NonAssocAlgebra.isNonDegenerate_congr φ).mpr hnd, fun k₁ k₂ hk j₁ j₂ ↦ ?_⟩
  · rw [hsub, Matrix.submatrix_apply]
    change M ⟨σ.symm k, Fin.cast _ i⟩ ⟨σ.symm k, Fin.cast _ j⟩ = _
    rw [hdiag (σ.symm k)]
    have hEq : τ.get (σ.symm k) = τ.get k := by
      have h := hσ (σ.symm k); rw [σ.apply_symm_apply] at h; exact h.symm
    exact toMatrix_cast hEq i j
  · rw [hsub, Matrix.submatrix_apply, Matrix.submatrix_apply]
    exact (hasRepeatedBlockCols_iff.mp hrep) (π.symm q) (σ.symm k) _ _
  · have himg (k : Fin τ.length) (j : Fin (τ.get k).dim) :
        φ (colStdBasis (traceAction p M) ⟨k, j⟩ * colStdBasis (traceAction p M) ⟨k, j⟩) =
          colStdBasis M (π.symm ⟨k, j⟩) * colStdBasis M (π.symm ⟨k, j⟩) := by
      funext q
      rw [mul_self_eq_sum_colStructureMatrix (colStdBasis (traceAction p M)) ⟨k, j⟩,
        colStructureMatrix_stdBasis, map_sum, colOfMatrix_sum_apply, colStdBasis_mul_self_apply]
      have hfb (r : BlockIdx τ) : φ (colStdBasis (traceAction p M) r) q =
          (p : Matrix (BlockIdx τ) (BlockIdx τ) F) q r :=
        colOfMatrixEquivOfTraceAction_basis hrep hp_tr r q
      rw [Finset.sum_eq_single (π q)]
      · rw [map_smul, colOfMatrix_smul_apply, hfb, hpM, permMatrix_apply_eq_one _ rfl,
          mul_one, hsub, Matrix.submatrix_apply, π.symm_apply_apply]
      · intro r _ hr; rw [map_smul, colOfMatrix_smul_apply, hfb, hpM,
          permMatrix_apply_eq_zero _ hr.symm, mul_zero]
      · intro hq; exact (hq (Finset.mem_univ _)).elim
    let u₁ := colStdBasis (traceAction p M) ⟨k₁, j₁⟩ * colStdBasis (traceAction p M) ⟨k₁, j₁⟩
    let u₂ := colStdBasis (traceAction p M) ⟨k₂, j₂⟩ * colStdBasis (traceAction p M) ⟨k₂, j₂⟩
    let v₁ := colStdBasis M (π.symm ⟨k₁, j₁⟩) * colStdBasis M (π.symm ⟨k₁, j₁⟩)
    let v₂ := colStdBasis M (π.symm ⟨k₂, j₂⟩) * colStdBasis M (π.symm ⟨k₂, j₂⟩)
    have hmap : (Submodule.span F (insert u₁ {u₂})).map
          (NonAssocAlgebra.toLinearEquiv φ).toLinearMap =
        Submodule.span F (insert v₁ {v₂}) := by
      rw [Submodule.map_span, Set.image_pair]
      simp only [LinearEquiv.coe_coe, NonAssocAlgebra.toLinearEquiv_apply, u₁, u₂,
        himg k₁ j₁, himg k₂ j₂]; rfl
    change Module.finrank F (Submodule.span F (insert u₁ {u₂})) = 2
    rw [← (Submodule.equivMapOfInjective (NonAssocAlgebra.toLinearEquiv φ).toLinearMap
      (NonAssocAlgebra.toLinearEquiv φ).injective _).symm.finrank_eq, hmap]
    exact hspan2 (σ.symm k₁) (σ.symm k₂) (σ.symm.injective.ne hk) _ _

/-- `traceGroup F iRoot τ` preserves `IsBlockTraceMatrix F iRoot τ`
(Remark `\label{groups}`(iii)). -/
theorem traceAction_mem_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M) {g : GL (BlockIdx τ) F}
    (hg : g ∈ traceGroup F iRoot τ) :
    IsBlockTraceMatrix F iRoot τ (traceAction g M) := by
  rcases (mem_traceGroup_iff.mp hg) with ⟨d, hd, p, hp, rfl⟩
  rw [traceAction_mul (isBlockTraceMatrix_iff.mp hM).2.1
    (blockDiagSubgroup_le_traceGroup F iRoot τ hd) p]
  exact isBlockTraceMatrix_traceAction_perm (isBlockTraceMatrix_traceAction_diag hM hd) hp

/-- Orbit characterization of isomorphism in `E(τ)` (Remark `\label{groups}`(i), (iii)):
two block-canonical structure matrices `M, M'` with valid trace `τ` define isomorphic evolution
algebras if and only if `M' = traceAction g M` for some `g ∈ traceGroup F iRoot τ`. -/
theorem equiv_colOfMatrix_iff_exists_traceGroup {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) {τ : List CanonicalRankOneType} (hval : ∀ t ∈ τ, t.IsValid)
    {M M' : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M) (hM' : IsBlockTraceMatrix F iRoot τ M') :
    Nonempty (colOfMatrix M ≃ₙₐ[F] colOfMatrix M') ↔
      ∃ g ∈ traceGroup F iRoot τ, traceAction g M = M' := by
  constructor
  · rintro ⟨ψ⟩
    have hM_ := isBlockTraceMatrix_iff.mp hM
    have hM'_ := isBlockTraceMatrix_iff.mp hM'
    let b := colStdBasis M; have hb := isNaturalBasis_colStdBasis M
    let b' := (colStdBasis M').map (NonAssocAlgebra.toLinearEquiv ψ.symm)
    have hb' : EvolutionAlgebra.IsNaturalBasis b' := fun p₁ p₂ hp ↦ by
      simp only [b', Module.Basis.map_apply, NonAssocAlgebra.toLinearEquiv_apply,
        ← map_mul ψ.symm, isNaturalBasis_colStdBasis M' p₁ p₂ hp, map_zero]
    have hE := isStandardDecomp_blockSubmodule hval hM
    have hE'_M' := isStandardDecomp_blockSubmodule hval hM'
    let E' : Fin τ.length → Submodule F (colOfMatrix M) := fun k ↦
      (blockSubmodule M' k).map (NonAssocAlgebra.toLinearEquiv ψ.symm).toLinearMap
    have hE' : IsStandardDecomp F (colOfMatrix M) E' := isStandardDecomp_map hE'_M' ψ.symm
    have hadapt' (k : Fin τ.length) :
        Submodule.span F (Set.range fun j : Fin (τ.get k).dim ↦ b' ⟨k, j⟩) = E' k := by
      dsimp only [E']; rw [blockSubmodule_def, Submodule.map_span]; congr 1; ext x; simp [b']
    obtain ⟨σ, D, π₀, hσ, hzero, hmatC, _⟩ :=
      exists_blockDiagonal_mul_permMatrix_toMatrix (isEvolutionAlgebra_colOfMatrix M) hM_.2.2.1
        hE hE' b b' hb' (fun _ ↦ (blockSubmodule_def M _).symm) hadapt'
    have hτ_eq : ∀ k : Fin τ.length, τ.get (σ k) = τ.get k := fun k ↦ by
      have hmap_k : ∀ j : Fin τ.length,
          (blockSubmodule M' j).map (NonAssocAlgebra.toLinearEquiv ψ.symm).toLinearMap =
            blockSubmodule M (σ j) := hσ
      have hEq1 : AssocAlg hE'_M'.isInternal k ≃ₙₐ[F] AssocAlg hE.isInternal (σ k) :=
        assocAlgEquivOfMap hE'_M'.isInternal hE.isInternal ψ.symm σ hmap_k k
      have htag1 := (canonicalRankOneType_congr (assocAlgEquivBlockToAlg hM'_.1 k)).trans
        (canonicalRankOneType_toAlg hi (hval _ (List.get_mem τ k)))
      have htag2 := (canonicalRankOneType_congr (assocAlgEquivBlockToAlg hM_.1 (σ k))).trans
        (canonicalRankOneType_toAlg hi (hval _ (List.get_mem τ (σ k))))
      exact (htag2.symm.trans (canonicalRankOneType_congr hEq1).symm).trans htag1
    have hτ_symm : ∀ k : Fin τ.length, τ.get (σ.symm k) = τ.get k := fun k ↦ by
      have h := hτ_eq (σ.symm k); rw [σ.apply_symm_apply] at h; exact h.symm
    let π : Equiv.Perm (BlockIdx τ) := blockPermEquiv σ.symm hτ_symm
    let C : Matrix (BlockIdx τ) (BlockIdx τ) F := b.toMatrix b'
    let g : GL (BlockIdx τ) F :=
      ⟨C, b'.toMatrix b, Module.Basis.toMatrix_mul_toMatrix_flip b b',
        Module.Basis.toMatrix_mul_toMatrix_flip b' b⟩
    have hinv_apply (z : colOfMatrix M') :
        (NonAssocAlgebra.toLinearEquiv ψ.symm).symm (ψ.symm z) = z :=
      (NonAssocAlgebra.toLinearEquiv ψ.symm).symm_apply_eq.mpr rfl
    have hstr' : colStructureMatrix b' = M' := by
      ext p q; rw [colStructureMatrix_apply]
      simp only [b', Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        NonAssocAlgebra.toLinearEquiv_apply, ← map_mul ψ.symm, hinv_apply, colStdBasis_repr_apply,
        colStdBasis_mul_self_apply]
    have hM'_eq : traceAction g M = M' := by
      rw [traceAction_eq_inv_mul, ← hstr', colStructureMatrix_changeBasis b b' hb,
        colStructureMatrix_stdBasis]
    let p : GL (BlockIdx τ) F :=
      ⟨π.permMatrix F, (π⁻¹).permMatrix F,
        by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
        by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
    have hp : p ∈ blockPermSubgroup F τ := mem_blockPermSubgroup_iff.mpr ⟨σ.symm, hτ_symm, rfl⟩
    let D' : ∀ k : Fin τ.length, Matrix (Fin (τ.get k).dim) (Fin (τ.get k).dim) F := fun k ↦
      Matrix.of fun j₁ j₂ ↦ C ⟨k, j₁⟩ (π ⟨k, j₂⟩)
    have hC_fac : C = Matrix.blockDiagonal' D' * π.permMatrix F := by
      ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
      rw [Matrix.mul_apply, Fintype.sum_eq_single (π.symm ⟨k₂, j₂⟩)]
      · rw [permMatrix_apply_eq_one _ (π.apply_symm_apply _), mul_one]
        change C ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ =
          Matrix.blockDiagonal' D' ⟨k₁, j₁⟩ ⟨σ k₂, Fin.cast _ j₂⟩
        by_cases hk : k₁ = σ k₂
        · subst hk; rw [Matrix.blockDiagonal'_apply_eq]
          change C ⟨σ k₂, j₁⟩ ⟨k₂, j₂⟩ = C ⟨σ k₂, j₁⟩ (π (π.symm ⟨k₂, j₂⟩))
          rw [π.apply_symm_apply]
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk]; exact hzero k₁ k₂ j₁ j₂ hk
      · intro q hq; rw [permMatrix_apply_eq_zero _
          (fun h ↦ hq (π.injective (h.trans (π.apply_symm_apply _).symm))), mul_zero]
    let d : GL (BlockIdx τ) F := g * p⁻¹
    have hdM : (d : Matrix (BlockIdx τ) (BlockIdx τ) F) = Matrix.blockDiagonal' D' := by
      rw [Units.val_mul]
      change C * (π⁻¹).permMatrix F = Matrix.blockDiagonal' D'
      rw [hC_fac, Matrix.mul_assoc, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one, Matrix.mul_one]
    have hM'' : IsBlockTraceMatrix F iRoot τ (traceAction p⁻¹ M') :=
      isBlockTraceMatrix_traceAction_perm hM' (inv_mem hp)
    have hM''_ := isBlockTraceMatrix_iff.mp hM''
    have hhad_fac : hadamardSq C =
        Matrix.blockDiagonal' (fun k ↦ hadamardSq (D' k)) * π.permMatrix F := by
      ext ⟨k₁, i₁⟩ q; rw [hadamardSq_apply, hC_fac, Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_eq_single (π.symm q), Fintype.sum_eq_single (π.symm q)]
      · rw [permMatrix_apply_eq_one _ (π.apply_symm_apply q), mul_one, mul_one]
        rcases hq : π.symm q with ⟨kq, jq⟩
        by_cases hk : k₁ = kq
        · subst hk; simp [Matrix.blockDiagonal'_apply_eq, hadamardSq_apply]
        · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk]
      · intro r hr; rw [permMatrix_apply_eq_zero _
          (fun h ↦ hr (π.injective (h.trans (π.apply_symm_apply q).symm))), mul_zero]
      · intro r hr; rw [permMatrix_apply_eq_zero _
          (fun h ↦ hr (π.injective (h.trans (π.apply_symm_apply q).symm))), mul_zero]
    have hd_mul : Matrix.blockDiagonal' D' * traceAction p⁻¹ M' =
        M * Matrix.blockDiagonal' (fun k ↦ hadamardSq (D' k)) := by
      have hgM' : C * M' = M * hadamardSq C := by
        have hch := toMatrix_mul_colStructureMatrix b b' hb
        rwa [colStructureMatrix_stdBasis, hstr'] at hch
      have hact_p : traceAction p⁻¹ M' = π.permMatrix F * M' * (π⁻¹).permMatrix F := by
        rw [traceAction_eq_gl_inv, inv_inv]
        change π.permMatrix F * M' * hadamardSq ((π⁻¹).permMatrix F) = _
        rw [hadamardSq_permMatrix]
      calc Matrix.blockDiagonal' D' * traceAction p⁻¹ M'
          = (Matrix.blockDiagonal' D' * π.permMatrix F) * M' * (π⁻¹).permMatrix F := by
            rw [hact_p, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (M * (Matrix.blockDiagonal' (fun k ↦ hadamardSq (D' k)) * π.permMatrix F)) *
            (π⁻¹).permMatrix F := by rw [← hC_fac, hgM', hhad_fac]
        _ = M * Matrix.blockDiagonal' (fun k ↦ hadamardSq (D' k)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.permMatrix_mul, inv_mul_cancel,
              Matrix.permMatrix_one, Matrix.mul_one]
    have hd_mem : d ∈ blockDiagSubgroup F iRoot τ := by
      refine mem_blockDiagSubgroup_iff.mpr ⟨D', hdM, fun k ↦ isBlockAutMatrix_iff.mpr ?_⟩
      have hpos : 0 < (τ.get k).dim := (hval _ (List.get_mem τ k)).dim_pos
      let j0 : Fin (τ.get k).dim := ⟨0, hpos⟩
      let v_k : colOfMatrix M := b ⟨k, j0⟩ * b ⟨k, j0⟩
      have hv_nz : v_k ≠ 0 :=
        (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hM_.2.2.1 ⟨k, j0⟩
      have hb_sq (i : Fin (τ.get k).dim) : b ⟨k, i⟩ * b ⟨k, i⟩ = v_k :=
        funext fun r ↦ by
          dsimp only [b, v_k]
          rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply,
            hasRepeatedBlockCols_iff.mp hM_.2.1]
      have hvec (j : Fin (τ.get k).dim) :
          b' (π ⟨k, j⟩) = ∑ i : Fin (τ.get k).dim, D' k i j • b ⟨k, i⟩ := by
        rw [(b.sum_toMatrix_smul_self b' (π ⟨k, j⟩)).symm, ← Finset.univ_sigma_univ,
          Finset.sum_sigma, Fintype.sum_eq_single k]
        · rfl
        · intro k' hk'; refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : k' ≠ σ (σ.symm k) := by rwa [σ.apply_symm_apply]
          have hz : C ⟨k', i⟩ (π ⟨k, j⟩) = 0 := hzero k' (σ.symm k) i _ hne
          change C ⟨k', i⟩ (π ⟨k, j⟩) • b ⟨k', i⟩ = 0; rw [hz, zero_smul]
      have hprod (j₁ j₂ : Fin (τ.get k).dim) :
          b' (π ⟨k, j₁⟩) * b' (π ⟨k, j₂⟩) =
            (∑ i : Fin (τ.get k).dim, D' k i j₁ * D' k i j₂) • v_k := by
        rw [hvec j₁, hvec j₂, Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hb_sq i]
        · intro i' _ hi'; rw [smul_mul_assoc, mul_smul_comm,
            hb ⟨k, i⟩ ⟨k, i'⟩ (fun h ↦ hi'.symm (eq_of_heq (Sigma.mk.inj h).2)),
            smul_zero, smul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      let lam : F := ∑ i : Fin (τ.get k).dim, D' k i j0 * D' k i j0
      have hlam_nz : lam ≠ 0 := fun h0 ↦ by
        have hsq0 : b' (π ⟨k, j0⟩) * b' (π ⟨k, j0⟩) = 0 := by
          rw [hprod j0 j0]; dsimp only [lam] at h0; rw [h0, zero_smul]
        exact (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b' hb').mp
          hM_.2.2.1 (π ⟨k, j0⟩) hsq0
      have hDtD : (D' k).transpose * D' k = lam • (1 : Matrix (Fin (τ.get k).dim) _ F) := by
        ext j₁ j₂; rw [Matrix.mul_apply, Matrix.smul_apply]
        by_cases hj : j₁ = j₂
        · subst hj; simp only [Matrix.transpose_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          have hsq_eq : b' (π ⟨k, j₁⟩) * b' (π ⟨k, j₁⟩) = b' (π ⟨k, j0⟩) * b' (π ⟨k, j0⟩) := by
            simp only [b', Module.Basis.map_apply, NonAssocAlgebra.toLinearEquiv_apply,
              ← map_mul ψ.symm]
            congr 1; funext r
            rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply]
            exact (hasRepeatedBlockCols_iff.mp hM'_.2.1) r (σ.symm k) _ _
          rw [hprod j₁ j₁, hprod j0 j0] at hsq_eq
          have hsub : ((∑ i, D' k i j₁ * D' k i j₁) - lam) • v_k = 0 := by
            rw [sub_smul]; dsimp only [lam]; rw [hsq_eq, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_nz)
        · simp only [Matrix.transpose_apply, Matrix.one_apply_ne hj, smul_zero]
          have h0 : b' (π ⟨k, j₁⟩) * b' (π ⟨k, j₂⟩) = 0 :=
            hb' _ _ (π.injective.ne fun h ↦ hj (eq_of_heq (Sigma.mk.inj h).2))
          rw [hprod j₁ j₂, smul_eq_zero] at h0
          exact h0.resolve_right hv_nz
      have hblock_mul : D' k * (τ.get k).toMatrix F iRoot =
          (τ.get k).toMatrix F iRoot * hadamardSq (D' k) := by
        ext i j
        have h := congrArg (fun N ↦ N ⟨k, i⟩ ⟨k, j⟩) hd_mul
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
          Finset.sum_sigma, Fintype.sum_eq_single k, Fintype.sum_eq_single k] at h
        · rw [Matrix.mul_apply, Matrix.mul_apply]
          refine (Finset.sum_congr rfl fun m _ ↦ ?_).symm.trans
            (h.trans (Finset.sum_congr rfl fun m _ ↦ ?_))
          · rw [Matrix.blockDiagonal'_apply_eq, hM''_.1 k m j]
          · rw [hM_.1 k i m, Matrix.blockDiagonal'_apply_eq]
        · intro k' hk'; refine Finset.sum_eq_zero fun m _ ↦ by
            rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk', mul_zero]
        · intro k' hk'; refine Finset.sum_eq_zero fun m _ ↦ by
            rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul]
      have hrep_tk (t : CanonicalRankOneType) :
          ∀ r i₁ i₂ : Fin t.dim, t.toMatrix F iRoot r i₁ = t.toMatrix F iRoot r i₂ := by
        cases t with
        | O n =>
          intro (r : Fin n) (i₁ : Fin n) (i₂ : Fin n)
          rw [CanonicalRankOneType.toMatrix_O, zeroAlgMatrix_apply, zeroAlgMatrix_apply]
        | E n =>
          intro (r : Fin n) (i₁ : Fin n) (i₂ : Fin n)
          rw [CanonicalRankOneType.toMatrix_E, eAlgMatrix_apply, eAlgMatrix_apply]
        | I n =>
          intro (r : Fin n) (i₁ : Fin n) (i₂ : Fin n)
          rw [CanonicalRankOneType.toMatrix_I, iAlgMatrix_apply, iAlgMatrix_apply]
      refine ⟨exists_aut_colOfMatrix_of_mul_eq (isUnit_of_transpose_mul_self_smul hlam_nz hDtD)
        hblock_mul fun p₁ p₂ hpq r ↦ ?_, ⟨lam, hlam_nz, hDtD⟩⟩
      have ho : ∑ i : Fin (τ.get k).dim, D' k i p₁ * D' k i p₂ = 0 := by
        have h := congrArg (fun N ↦ N p₁ p₂) hDtD
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne hpq, smul_zero] at h
        simpa [Matrix.transpose_apply] using h
      calc ∑ i : Fin (τ.get k).dim, (τ.get k).toMatrix F iRoot r i * (D' k i p₁ * D' k i p₂)
          = ∑ i : Fin (τ.get k).dim, (τ.get k).toMatrix F iRoot r j0 * (D' k i p₁ * D' k i p₂) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hrep_tk (τ.get k) r i j0]
        _ = (τ.get k).toMatrix F iRoot r j0 * ∑ i, D' k i p₁ * D' k i p₂ :=
            (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [ho, mul_zero]
    exact ⟨g, mem_traceGroup_iff.mpr ⟨d, hd_mem, p, hp, by simp [d]⟩, hM'_eq⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(colOfMatrixEquivOfTraceAction (isBlockTraceMatrix_iff.mp hM).2.1 hg).symm⟩

end TraceOrbits

end Papers.arxiv_2303_00862
