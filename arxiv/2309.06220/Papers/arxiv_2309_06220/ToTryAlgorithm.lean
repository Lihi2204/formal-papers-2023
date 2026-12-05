module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06220.Algorithm
public import Papers.arxiv_2309_06220.IsotropicSubspaces

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Candidate Transformation Subalgorithm (`ToTry`)

Formalization of Algorithm 2.3 (`\label{alg:totry}`), the dual analogue of Lemma 3.1(ii),
existence of valid coordinate-change representatives on `1`-, `2`-, and `3`-dimensional
`G`-isotropic subspaces, right-`GL_4(𝒪)`-coset uniqueness per branch via `keylemma`, and full
`dualQuad` / `pglInvTranspose` compatibility from Tom Fisher and Mengzhen Liu, *Minimisation of
2-coverings of genus 2 Jacobians* (`arXiv:2309.06220`, Sections 2, 3, and 5), proved under standard
Lean axioms in `namespace Papers.«arxiv-2309.06220»`.

## Main declarations

* `permGL`: permutation matrices in `GL (Fin 4) R`.
* `ToTryBranch`, `dualBranch`, `toTryOpMat`, `toTryQuad`: branch enumeration and operations.
* `IsToTryTrans`, `toTrySet`: relation and `PGL_4(K)` set of Algorithm 2.3 candidates.
* `lemma_cc_two_three_dual`: dual analogue of Lemma 3.1(ii) for `spanFin6 {2, 4, 5}`.
* `exists_isToTryTrans_of_dim_one`, `exists_isToTryTrans_of_dim_two`,
  `exists_isToTryTrans_of_dim_three`: existence on every `G`-isotropic subspace of dim `1..3`.
* `isToTryTrans_right_coset_unique`, `valQuad_eq_of_isToTryTrans`,
  `rankQuad_redQuad_lift_eq_of_isToTryTrans`: right-`GL_4(𝒪)`-coset uniqueness per branch.
* `isToTryTrans_map_bG`, `exists_dual_mem_toTrySet_of_mem`,
  `exists_mem_toTrySet_valQuad_pos_dualQuad_iff`: duality bijection under `bG` / `dualQuad`.

## Source correspondence

`main.tex` (`arXiv:2309.06220`):
- Section 2, Algorithm 2.3 (`\label{alg:totry}`, lines 329–348).
- Section 3 (`\label{rem:dual}`, lines 466–492).
- Section 5 (`\label{keylemma}`, lines 659–675). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Permutation Matrices in `GL (Fin 4) R` -/

section PermGL

/-- The `4 × 4` permutation matrix in `GL (Fin 4) R` attached to `σ : Equiv.Perm (Fin 4)`,
sending standard basis vector `e_j` to `e_{σ j}`. -/
def permGL (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 4)) : GL (Fin 4) R where
  val := (1 : Matrix (Fin 4) (Fin 4) R).submatrix id σ
  inv := (1 : Matrix (Fin 4) (Fin 4) R).submatrix id σ.symm
  val_inv := by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  inv_val := by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

/-- Definitional matrix of `permGL R σ`. -/
theorem permGL_def (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 4)) :
    (permGL R σ).1 = (1 : Matrix (Fin 4) (Fin 4) R).submatrix id σ := by rfl

/-- Entrywise formula for `permGL R σ`. -/
@[simp] theorem coe_permGL_apply {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : (permGL R σ).1 i j = if i = σ j then 1 else 0 := by
  simp [permGL_def, Matrix.one_apply]

/-- Entrywise formula for `(permGL R σ)⁻¹`. -/
@[simp] theorem coe_permGL_inv_apply {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : ((permGL R σ)⁻¹ : GL (Fin 4) R).1 i j = if σ i = j then 1 else 0 := by
  change ((1 : Matrix (Fin 4) (Fin 4) R).submatrix id σ.symm) i j = _
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, Equiv.eq_symm_apply]

/-- Ring homomorphisms preserve `permGL`. -/
@[simp] theorem map_permGL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (σ : Equiv.Perm (Fin 4)) :
    Matrix.GeneralLinearGroup.map φ (permGL R σ) = permGL S σ := by
  apply Units.ext; ext i j
  change φ ((permGL R σ).1 i j) = (permGL S σ).1 i j
  simp only [coe_permGL_apply]
  split_ifs <;> simp

/-- Permutation matrices are orthogonal: `glInvTranspose (permGL R σ) = permGL R σ`. -/
@[simp] theorem glInvTranspose_permGL {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4)) :
    glInvTranspose (permGL R σ) = permGL R σ := by
  apply Units.ext; ext i j
  rw [coe_glInvTranspose, Matrix.transpose_apply, coe_permGL_inv_apply, coe_permGL_apply]
  simp only [@eq_comm _ i]

/-- Conjugating a diagonal matrix by `(permGL R σ)⁻¹` and `permGL R σ` permutes its diagonal by
`σ`. -/
theorem permGL_inv_mul_diagonal_mul_permGL {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4))
    (d : Fin 4 → R) :
    ((permGL R σ)⁻¹ : GL (Fin 4) R).1 * Matrix.diagonal d * (permGL R σ).1 =
      Matrix.diagonal (d ∘ σ) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [coe_permGL_inv_apply, Matrix.mul_apply, Matrix.diagonal_apply, coe_permGL_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Function.comp_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, σ.injective.ne hij]
  · intro x _ hx; simp [hx.symm]
  · simp

private def swap0213 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

private theorem permGL_swap0213_mul_self (R : Type*) [CommRing R] :
    permGL R swap0213 * permGL R swap0213 = 1 := by
  apply Units.ext; ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [swap0213, Equiv.swap_apply_def]

private theorem permGL_revPerm_mul_self (R : Type*) [CommRing R] :
    permGL R Fin.revPerm * permGL R Fin.revPerm = 1 := by
  apply Units.ext; ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp

private theorem wedge2_permGL_swap0213_e0 (k : Type*) [Field k] :
    wedge2 (permGL k swap0213).1 *ᵥ Pi.single 0 (1 : k) = Pi.single 5 1 := by
  ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases p <;> simp [wedge2_apply, swap0213, Equiv.swap_apply_def]

private theorem wedge2_permGL_revPerm_single (k : Type*) [Field k] :
    wedge2 (permGL k Fin.revPerm).1 *ᵥ Pi.single 0 (1 : k) = -Pi.single 5 1 ∧
    wedge2 (permGL k Fin.revPerm).1 *ᵥ Pi.single 1 (1 : k) = -Pi.single 4 1 ∧
    wedge2 (permGL k Fin.revPerm).1 *ᵥ Pi.single 2 (1 : k) = -Pi.single 2 1 ∧
    wedge2 (permGL k Fin.revPerm).1 *ᵥ Pi.single 3 (1 : k) = -Pi.single 3 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext p <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;>
    fin_cases p <;> simp [wedge2_apply]

end PermGL

/-! ### 2. Branches, Operations, and Candidate Transformation Relation (`alg:totry`) -/

section ToTryDefs

/-- The three operation branches used by Algorithm 2.3 (`\label{alg:totry}`). -/
inductive ToTryBranch : Type
  | op1
  | op2
  | op3
  deriving DecidableEq, Repr

/-- The dual branch under `dualQuad` / `pglInvTranspose`: swaps `op1` and `op3` and fixes `op2`. -/
def dualBranch : ToTryBranch → ToTryBranch
  | .op1 => .op3
  | .op2 => .op2
  | .op3 => .op1

/-- Definitional equations for `dualBranch`. -/
@[simp] theorem dualBranch_op1 : dualBranch .op1 = .op3 := by rfl
@[simp] theorem dualBranch_op2 : dualBranch .op2 = .op2 := by rfl
@[simp] theorem dualBranch_op3 : dualBranch .op3 = .op1 := by rfl

/-- `dualBranch` is an involution. -/
@[simp] theorem dualBranch_dualBranch (b : ToTryBranch) : dualBranch (dualBranch b) = b := by
  cases b <;> rfl

/-- The diagonal matrix in `GL (Fin 4) K` associated to each `ToTryBranch`. -/
noncomputable def toTryOpMat (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) : ToTryBranch → GL (Fin 4) K
  | .op1 => op1Mat 𝒪 π hπ
  | .op2 => op2Mat 𝒪 π hπ
  | .op3 => op3Mat 𝒪 π hπ

/-- Definitional equations for `toTryOpMat`. -/
@[simp] theorem toTryOpMat_op1 (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) :
    toTryOpMat 𝒪 (K := K) π hπ .op1 = op1Mat 𝒪 π hπ := by rfl

@[simp] theorem toTryOpMat_op2 (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) :
    toTryOpMat 𝒪 (K := K) π hπ .op2 = op2Mat 𝒪 π hπ := by rfl

@[simp] theorem toTryOpMat_op3 (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) :
    toTryOpMat 𝒪 (K := K) π hπ .op3 = op3Mat 𝒪 π hπ := by rfl

private theorem op1Mat_coe_eq_diagPrefixPi (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K]
    [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) :
    (op1Mat 𝒪 (K := K) π hπ).1 = diagPrefixPi 𝒪 K π 3 := by
  ext i j
  rw [op1Mat_def, coe_diagPi, diagPrefixPi_apply]
  fin_cases i <;> fin_cases j <;> simp [op1Weight_def]

private theorem op2Mat_coe_eq_diagPrefixPi (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K]
    [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) :
    (op2Mat 𝒪 (K := K) π hπ).1 = diagPrefixPi 𝒪 K π 2 := by
  ext i j
  rw [op2Mat_def, coe_diagPi, diagPrefixPi_apply]
  fin_cases i <;> fin_cases j <;> simp [op2Weight_def]

private theorem op3Mat_coe_eq_diagPrefixPi (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K]
    [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) :
    (op3Mat 𝒪 (K := K) π hπ).1 = diagPrefixPi 𝒪 K π 1 := by
  ext i j
  rw [op3Mat_def, coe_diagPi, diagPrefixPi_apply]
  fin_cases i <;> fin_cases j <;> simp [op3Weight_def]

private theorem diagPrefixPiInv_eq_inv (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K]
    [Algebra 𝒪 K] [IsFractionRing 𝒪 K] {π : 𝒪} (hπ : π ≠ 0) (r : ℕ) (M : GL (Fin 4) K)
    (hM : M.1 = diagPrefixPi 𝒪 K π r) : (M⁻¹ : GL (Fin 4) K).1 = diagPrefixPiInv 𝒪 K π r := by
  have hpi : algebraMap 𝒪 K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ
  have hmul : diagPrefixPi 𝒪 K π r * diagPrefixPiInv 𝒪 K π r = 1 := by
    rw [diagPrefixPi_def, diagPrefixPiInv_def, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp [hpi]
  have hinv := congrArg (fun X ↦ (M⁻¹ : GL (Fin 4) K).1 * X) hmul
  rw [← Matrix.mul_assoc, ← hM, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at hinv
  exact hinv.symm

/-- Quadratic-form operation associated to each `ToTryBranch`. -/
noncomputable def toTryQuad (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    (π : 𝒪) : ToTryBranch → QuadraticForm K (Fin 6 → K) → QuadraticForm K (Fin 6 → K)
  | .op1 => op1Quad 𝒪 π
  | .op2 => op2Quad 𝒪 π
  | .op3 => op3Quad 𝒪 π

/-- Evaluation of `toTryQuad` agrees with `quadPGLAct` by `toTryOpMat`. -/
theorem toTryQuad_eq_quadPGLAct (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) (b : ToTryBranch)
    (H : QuadraticForm K (Fin 6 → K)) :
    toTryQuad 𝒪 π b H =
      quadPGLAct H (Matrix.ProjGenLinGroup.mk (toTryOpMat 𝒪 π hπ b)) := by
  rw [quadPGLAct_mk]
  cases b
  · exact op1Quad_eq_act 𝒪 π hπ H
  · exact op2Quad_eq_act 𝒪 π hπ H
  · exact op3Quad_eq_act 𝒪 π hπ H

/-- Relation expressing that `(U, P)` is a valid candidate transformation produced by Algorithm 2.3
(`\label{alg:totry}`) on subspace `W ≤ k⁶` along branch `branch`. -/
def IsToTryTrans (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (branch : ToTryBranch) (U : GL (Fin 4) 𝒪) (P : GL (Fin 4) K) : Prop :=
  let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
  P = Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * toTryOpMat 𝒪 π hπ branch ∧
    ((Module.finrank (IsLocalRing.ResidueField 𝒪) W = 1 ∧ branch = .op2 ∧
        W.comap (wedge2 U_bar.1).mulVecLin =
          Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1}) ∨
     (Module.finrank (IsLocalRing.ResidueField 𝒪) W = 2 ∧
        (branch = .op1 ∨ branch = .op3) ∧
        W.comap (wedge2 U_bar.1).mulVecLin =
          Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 1 1}) ∨
     (Module.finrank (IsLocalRing.ResidueField 𝒪) W = 3 ∧
        ((branch = .op1 ∧ W.comap (wedge2 U_bar.1).mulVecLin = alphaPlane _) ∨
         (branch = .op3 ∧ W.comap (wedge2 U_bar.1).mulVecLin = betaPlane _))))

/-- Definitional unfolding of `IsToTryTrans`. -/
theorem isToTryTrans_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (branch : ToTryBranch) (U : GL (Fin 4) 𝒪) (P : GL (Fin 4) K) :
    IsToTryTrans 𝒪 π hπ W branch U P ↔
      let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
      P = Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * toTryOpMat 𝒪 π hπ branch ∧
        ((Module.finrank (IsLocalRing.ResidueField 𝒪) W = 1 ∧ branch = .op2 ∧
            W.comap (wedge2 U_bar.1).mulVecLin =
              Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1}) ∨
         (Module.finrank (IsLocalRing.ResidueField 𝒪) W = 2 ∧
            (branch = .op1 ∨ branch = .op3) ∧
            W.comap (wedge2 U_bar.1).mulVecLin =
              Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 1 1}) ∨
         (Module.finrank (IsLocalRing.ResidueField 𝒪) W = 3 ∧
            ((branch = .op1 ∧ W.comap (wedge2 U_bar.1).mulVecLin = alphaPlane _) ∨
             (branch = .op3 ∧ W.comap (wedge2 U_bar.1).mulVecLin = betaPlane _)))) := by
  rfl

/-- The set of `PGL_4(K)` candidate transformations suggested by Algorithm 2.3 on `W`. -/
def toTrySet (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) :
    Set (Matrix.ProjGenLinGroup (Fin 4) K) :=
  {P | ∃ (branch : ToTryBranch) (U : GL (Fin 4) 𝒪) (Pgl : GL (Fin 4) K),
    Matrix.ProjGenLinGroup.mk Pgl = P ∧ IsToTryTrans 𝒪 π hπ W branch U Pgl}

/-- Definitional unfolding of `toTrySet`. -/
theorem toTrySet_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) :
    toTrySet 𝒪 (K := K) π hπ W =
      {P | ∃ (branch : ToTryBranch) (U : GL (Fin 4) 𝒪) (Pgl : GL (Fin 4) K),
        Matrix.ProjGenLinGroup.mk Pgl = P ∧ IsToTryTrans 𝒪 π hπ W branch U Pgl} := by
  rfl

/-- Membership characterization for `toTrySet`. -/
@[simp] theorem mem_toTrySet_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (P : Matrix.ProjGenLinGroup (Fin 4) K) :
    P ∈ toTrySet 𝒪 π hπ W ↔
      ∃ (branch : ToTryBranch) (U : GL (Fin 4) 𝒪) (Pgl : GL (Fin 4) K),
        Matrix.ProjGenLinGroup.mk Pgl = P ∧ IsToTryTrans 𝒪 π hπ W branch U Pgl := by
  rfl

/-- Equivalence between `W.comap (wedge2 U_bar.1).mulVecLin = S` and
`S.map (wedge2 U_bar.1).mulVecLin = W`. -/
theorem comap_wedge2_eq_iff_map_eq {k : Type*} [Field k] (U : GL (Fin 4) k)
    (W S : Submodule k (Fin 6 → k)) :
    W.comap (wedge2 U.1).mulVecLin = S ↔ S.map (wedge2 U.1).mulVecLin = W := by
  have h1 (X Y : Submodule k (Fin 6 → k)) (V : GL (Fin 4) k)
      (h : X.comap (wedge2 V.1).mulVecLin = Y) : Y.map (wedge2 V.1).mulVecLin = X := by
    rw [← h, comap_wedge2_eq_map_inv, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← wedge2_mul,
      V.mul_inv, wedge2_one, Matrix.mulVecLin_one, Submodule.map_id]
  refine ⟨h1 W S U, fun h ↦ ?_⟩
  rw [comap_wedge2_eq_map_inv, ← h, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← wedge2_mul,
    U.inv_mul, wedge2_one, Matrix.mulVecLin_one, Submodule.map_id]

private theorem finrank_span_single_pair_ne {k : Type*} [Field k] {i j : Fin 6} (hij : i ≠ j) :
    Module.finrank k (Submodule.span k {(Pi.single i (1 : k) : Fin 6 → k), Pi.single j 1}) = 2 := by
  rw [show Submodule.span k {(Pi.single i (1 : k) : Fin 6 → k), Pi.single j 1} =
      spanFin6 {i, j} by rw [spanFin6_def]; congr 1; ext; simp,
    finrank_spanFin6, Finset.card_pair hij]

section StandardWitnesses

variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)

/-- `U = 1` is valid on `span {e₀}` for `.op2`. -/
theorem isToTryTrans_one_span_e0 :
    IsToTryTrans 𝒪 (K := K) π hπ
      (Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1})
      .op2 1 (op2Mat 𝒪 π hπ) := by
  refine ⟨by simp, Or.inl ⟨finrank_span_singleton (by simp), rfl, ?_⟩⟩
  simp

/-- `U = 1` is valid on `span {e₀, e₁}` for `.op1`. -/
theorem isToTryTrans_one_span_e01_op1 :
    IsToTryTrans 𝒪 (K := K) π hπ
      (Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 1 1})
      .op1 1 (op1Mat 𝒪 π hπ) := by
  refine ⟨by simp, Or.inr (Or.inl ⟨finrank_span_single_pair_ne (by decide), Or.inl rfl, ?_⟩)⟩
  simp

/-- `U = 1` is valid on `span {e₀, e₁}` for `.op3`. -/
theorem isToTryTrans_one_span_e01_op3 :
    IsToTryTrans 𝒪 (K := K) π hπ
      (Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 1 1})
      .op3 1 (op3Mat 𝒪 π hπ) := by
  refine ⟨by simp, Or.inr (Or.inl ⟨finrank_span_single_pair_ne (by decide), Or.inr rfl, ?_⟩)⟩
  simp

/-- `U = 1` is valid on `alphaPlane` for `.op1`. -/
theorem isToTryTrans_one_alphaPlane :
    IsToTryTrans 𝒪 (K := K) π hπ
      (alphaPlane (IsLocalRing.ResidueField 𝒪)) .op1 1 (op1Mat 𝒪 π hπ) := by
  refine ⟨by simp, Or.inr (Or.inr ⟨finrank_alphaPlane _, Or.inl ⟨rfl, ?_⟩⟩)⟩
  simp

/-- `U = 1` is valid on `betaPlane` for `.op3`. -/
theorem isToTryTrans_one_betaPlane :
    IsToTryTrans 𝒪 (K := K) π hπ
      (betaPlane (IsLocalRing.ResidueField 𝒪)) .op3 1 (op3Mat 𝒪 π hπ) := by
  refine ⟨by simp, Or.inr (Or.inr ⟨finrank_betaPlane _, Or.inr ⟨rfl, ?_⟩⟩)⟩
  simp

end StandardWitnesses

/-- Covariance of `IsToTryTrans` under an integral coordinate change `U₀ : GL (Fin 4) 𝒪`. -/
theorem isToTryTrans_comap_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (U₀ : GL (Fin 4) 𝒪) (branch : ToTryBranch) (U : GL (Fin 4) 𝒪) (P : GL (Fin 4) K) :
    let U₀_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₀
    let U₀_K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀
    IsToTryTrans 𝒪 π hπ (W.comap (wedge2 U₀_bar.1).mulVecLin) branch U P ↔
      IsToTryTrans 𝒪 π hπ W branch (U₀ * U) (U₀_K * P) := by
  intro U₀_bar U₀_K
  have hdim : Module.finrank (IsLocalRing.ResidueField 𝒪)
      (W.comap (wedge2 U₀_bar.1).mulVecLin) =
      Module.finrank (IsLocalRing.ResidueField 𝒪) W := by
    rw [comap_wedge2_eq_map_inv, finrank_map_wedge2]
  have hcomap :
      (W.comap (wedge2 U₀_bar.1).mulVecLin).comap
          (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).1).mulVecLin =
        W.comap
          (wedge2
            (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) (U₀ * U)).1).mulVecLin := by
    rw [← Submodule.comap_comp, ← Matrix.mulVecLin_mul, ← wedge2_mul,
      ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul]
  have hP :
      P = Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * toTryOpMat 𝒪 π hπ branch ↔
        U₀_K * P =
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) (U₀ * U) *
            toTryOpMat 𝒪 π hπ branch := by
    rw [map_mul, mul_assoc]
    exact (mul_right_inj U₀_K).symm
  rw [isToTryTrans_def, isToTryTrans_def]
  dsimp only
  rw [hdim, hcomap, ← hP]

/-- Covariance of `toTrySet` under an integral coordinate change `U₀ : GL (Fin 4) 𝒪`. -/
theorem toTrySet_comap (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (U₀ : GL (Fin 4) 𝒪) :
    let U₀_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₀
    let P₀ : Matrix.ProjGenLinGroup (Fin 4) K :=
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀)
    toTrySet 𝒪 (K := K) π hπ W =
      (fun P ↦ P₀ * P) '' toTrySet 𝒪 π hπ (W.comap (wedge2 U₀_bar.1).mulVecLin) := by
  intro U₀_bar P₀
  let U₀_K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀
  ext Q
  simp only [mem_toTrySet_iff, Set.mem_image]
  constructor
  · rintro ⟨branch, U, Pgl, rfl, htr⟩
    refine ⟨Matrix.ProjGenLinGroup.mk (U₀_K⁻¹ * Pgl),
      ⟨branch, U₀⁻¹ * U, U₀_K⁻¹ * Pgl, rfl, ?_⟩, ?_⟩
    · exact (isToTryTrans_comap_iff 𝒪 π hπ W U₀ branch (U₀⁻¹ * U) (U₀_K⁻¹ * Pgl)).mpr
        (by simpa [U₀_K] using htr)
    · rw [← map_mul Matrix.ProjGenLinGroup.mk, mul_inv_cancel_left]
  · rintro ⟨P, ⟨branch, U, Pgl, rfl, htr⟩, rfl⟩
    refine ⟨branch, U₀ * U, U₀_K * Pgl, map_mul Matrix.ProjGenLinGroup.mk _ _, ?_⟩
    exact (isToTryTrans_comap_iff 𝒪 π hπ W U₀ branch U Pgl).mp htr

end ToTryDefs

/-! ### 3. Dual of Lemma 3.1(ii) and Existence of Candidate Transformations -/

section ExistenceAndDualCC

private theorem map_bG_le_map_bG_iff {k : Type*} [Field k] (U V : Submodule k (Fin 6 → k)) :
    U.map (bG k).mulVecLin ≤ V.map (bG k).mulVecLin ↔ U ≤ V := by
  refine ⟨fun h u hu ↦ ?_, Submodule.map_mono⟩
  obtain ⟨u', hu', heq⟩ := h ⟨u, hu, rfl⟩
  have hinv := congrArg (bG k *ᵥ ·) heq
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, bG_mul_self, Matrix.one_mulVec] at hinv
  exact hinv ▸ hu'

/-- Dual analogue of Lemma 3.1(ii): for `dim W = 2` or `3`, `(∧^2 P)(W)` lies in
`⟨e_{23}, e_{24}, e_{34}⟩ = spanFin6 {2, 4, 5}` iff `(glInvTranspose P)(V₀(W.map bG)) = ⟨e₁⟩`. -/
theorem lemma_cc_two_three_dual {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hW : Module.finrank k W = 2 ∨ Module.finrank k W = 3) (P : GL (Fin 4) k) :
    W.map (wedge2 P.1).mulVecLin ≤ spanFin6 {2, 4, 5} ↔
      (subspaceV0 (W.map (bG k).mulVecLin)).map (glInvTranspose P).1.mulVecLin =
        Submodule.span k {Pi.single 0 1} := by
  let Q := glInvTranspose P
  let W_dual := W.map (bG k).mulVecLin
  have hW_dual_dim : Module.finrank k W_dual = 2 ∨ Module.finrank k W_dual = 3 := by
    let e : (Fin 6 → k) ≃ₗ[k] (Fin 6 → k) :=
      { toLinearMap := (bG k).mulVecLin, invFun := (bG k).mulVecLin
        left_inv := fun z ↦ by simp [Matrix.mulVec_mulVec]
        right_inv := fun z ↦ by simp [Matrix.mulVec_mulVec] }
    have hdim : Module.finrank k W_dual = Module.finrank k W :=
      (e.submoduleMap W).finrank_eq.symm
    rwa [hdim]
  have hspan :
      (spanFin6 (k := k) {2, 4, 5}).map (bG k).mulVecLin =
        Submodule.span k {Pi.single 0 1, Pi.single 1 1, Pi.single 3 1} := by
    rw [show Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 1 1, Pi.single 3 1} =
        spanFin6 {0, 1, 3} by rw [spanFin6_def]; congr 1; ext; simp]
    ext z
    simp_rw [Submodule.mem_map, mem_spanFin6_iff, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩ i hi
      rw [bG_mulVec]
      fin_cases i
      · simp at hi
      · simp at hi
      · exact hw 3 (by decide)
      · simp at hi
      · simp [hw 1 (by decide)]
      · exact hw 0 (by decide)
    · intro hz
      refine ⟨bG k *ᵥ z, fun i hi ↦ ?_, by simp [Matrix.mulVec_mulVec]⟩
      rw [bG_mulVec]
      fin_cases i
      · exact hz 5 (by decide)
      · simp [hz 4 (by decide)]
      · simp at hi
      · exact hz 2 (by decide)
      · simp at hi
      · simp at hi
  rw [← lemma_cc_two_three W_dual hW_dual_dim Q, ← hspan]
  have hconj :
      W_dual.map (wedge2 Q.1).mulVecLin =
        (W.map (wedge2 P.1).mulVecLin).map (bG k).mulVecLin := by
    have hmat : wedge2 Q.1 = (P.det : k)⁻¹ • (bG k * wedge2 P.1 * bG k) := by
      dsimp only [Q]
      rw [coe_glInvTranspose, wedge2_inv_transpose_field]
    have hdet : (P.det : k) ≠ 0 := P.det.ne_zero
    ext z
    simp only [W_dual, Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨(P.det : k)⁻¹ • (wedge2 P.1 *ᵥ w),
        ⟨(P.det : k)⁻¹ • w, W.smul_mem _ hw, by simp [Matrix.mulVec_smul]⟩, ?_⟩
      symm
      calc
        wedge2 Q.1 *ᵥ (bG k *ᵥ w)
            = (P.det : k)⁻¹ • ((bG k * wedge2 P.1 * bG k) *ᵥ (bG k *ᵥ w)) := by
              rw [hmat, Matrix.smul_mulVec]
        _ = (P.det : k)⁻¹ • ((bG k * wedge2 P.1) *ᵥ w) := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, bG_mul_self, Matrix.mul_one]
        _ = bG k *ᵥ ((P.det : k)⁻¹ • (wedge2 P.1 *ᵥ w)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨bG k *ᵥ ((P.det : k) • w), ⟨(P.det : k) • w, W.smul_mem _ hw, rfl⟩, ?_⟩
      calc
        wedge2 Q.1 *ᵥ (bG k *ᵥ ((P.det : k) • w))
            = (P.det : k)⁻¹ • ((bG k * wedge2 P.1 * bG k) *ᵥ (bG k *ᵥ ((P.det : k) • w))) := by
              rw [hmat, Matrix.smul_mulVec]
        _ = (P.det : k)⁻¹ • ((bG k * wedge2 P.1) *ᵥ ((P.det : k) • w)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, bG_mul_self, Matrix.mul_one]
        _ = bG k *ᵥ (wedge2 P.1 *ᵥ w) := by
              rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hdet, one_smul,
                ← Matrix.mulVec_mulVec]
  rw [hconj, map_bG_le_map_bG_iff]

/-- Every `1`-dimensional `G`-isotropic subspace `W ≤ k⁶` admits an Algorithm 2.3 witness. -/
theorem exists_isToTryTrans_of_dim_one (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (hW : Module.finrank (IsLocalRing.ResidueField 𝒪) W = 1)
    (hiso : QuadraticMap.IsTotallyIsotropic (kleinG (IsLocalRing.ResidueField 𝒪)) W) :
    ∃ (U : GL (Fin 4) 𝒪) (P : GL (Fin 4) K), IsToTryTrans 𝒪 π hπ W .op2 U P := by
  obtain ⟨A, hA⟩ := exists_gl_wedge2_map_eq_e0 W hW hiso
  obtain ⟨U, hU⟩ := gl_map_residue_surjective (𝒪 := 𝒪) A⁻¹
  refine ⟨U, Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * op2Mat 𝒪 π hπ, rfl,
    Or.inl ⟨hW, rfl, ?_⟩⟩
  rw [comap_wedge2_eq_map_inv, show (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U)⁻¹ =
    A by rw [hU, inv_inv], hA]

/-- Every `2`-dimensional `G`-isotropic subspace `W ≤ k⁶` admits an integral `U` valid for both
Operation 1 and Operation 3. -/
theorem exists_isToTryTrans_of_dim_two (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (hW : Module.finrank (IsLocalRing.ResidueField 𝒪) W = 2)
    (hiso : QuadraticMap.IsTotallyIsotropic (kleinG (IsLocalRing.ResidueField 𝒪)) W) :
    ∃ U : GL (Fin 4) 𝒪,
      IsToTryTrans 𝒪 (K := K) π hπ W .op1 U
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * op1Mat 𝒪 π hπ) ∧
      IsToTryTrans 𝒪 (K := K) π hπ W .op3 U
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * op3Mat 𝒪 π hπ) := by
  obtain ⟨A, hA⟩ := exists_gl_wedge2_map_eq_e01 W hW hiso
  obtain ⟨U, hU⟩ := gl_map_residue_surjective (𝒪 := 𝒪) A⁻¹
  have hmap : W.comap
      (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).1).mulVecLin =
      Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 1 1} := by
    rw [comap_wedge2_eq_map_inv, show (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U)⁻¹ =
      A by rw [hU, inv_inv], hA]
  exact ⟨U, ⟨rfl, Or.inr (Or.inl ⟨hW, Or.inl rfl, hmap⟩)⟩,
    ⟨rfl, Or.inr (Or.inl ⟨hW, Or.inr rfl, hmap⟩)⟩⟩

/-- Every `3`-dimensional `G`-isotropic subspace `W ≤ k⁶` admits an Algorithm 2.3 witness along
`.op1` or `.op3`. -/
theorem exists_isToTryTrans_of_dim_three (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (hW : Module.finrank (IsLocalRing.ResidueField 𝒪) W = 3)
    (hiso : QuadraticMap.IsTotallyIsotropic (kleinG (IsLocalRing.ResidueField 𝒪)) W) :
    ∃ (branch : ToTryBranch) (U : GL (Fin 4) 𝒪) (P : GL (Fin 4) K),
      (branch = .op1 ∨ branch = .op3) ∧ IsToTryTrans 𝒪 π hπ W branch U P := by
  obtain ⟨A, hA⟩ := exists_gl_wedge2_map_eq_e012_or_e013 W hW hiso
  obtain ⟨U, hU⟩ := gl_map_residue_surjective (𝒪 := 𝒪) A⁻¹
  have hAinv : (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U)⁻¹ = A := by
    rw [hU, inv_inv]
  rcases hA with hα | hβ
  · refine ⟨.op1, U, Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * op1Mat 𝒪 π hπ,
      Or.inl rfl, rfl, Or.inr (Or.inr ⟨hW, Or.inl ⟨rfl, ?_⟩⟩)⟩
    rw [comap_wedge2_eq_map_inv, hAinv, hα, alphaPlane_def]
  · refine ⟨.op3, U, Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * op3Mat 𝒪 π hπ,
      Or.inr rfl, rfl, Or.inr (Or.inr ⟨hW, Or.inr ⟨rfl, ?_⟩⟩)⟩
    rw [comap_wedge2_eq_map_inv, hAinv, hβ, betaPlane_def]

/-- `toTrySet 𝒪 π hπ W` is nonempty whenever `W` is totally `G`-isotropic with
`1 ≤ dim W ≤ 3`. -/
theorem toTrySet_nonempty_of_isTotallyIsotropic (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (h1 : 1 ≤ Module.finrank (IsLocalRing.ResidueField 𝒪) W)
    (h3 : Module.finrank (IsLocalRing.ResidueField 𝒪) W ≤ 3)
    (hiso : QuadraticMap.IsTotallyIsotropic (kleinG (IsLocalRing.ResidueField 𝒪)) W) :
    (toTrySet 𝒪 (K := K) π hπ W).Nonempty := by
  have hcases : Module.finrank (IsLocalRing.ResidueField 𝒪) W = 1 ∨
      Module.finrank (IsLocalRing.ResidueField 𝒪) W = 2 ∨
      Module.finrank (IsLocalRing.ResidueField 𝒪) W = 3 := by omega
  rcases hcases with hd | hd | hd
  · obtain ⟨U, P, htr⟩ := exists_isToTryTrans_of_dim_one 𝒪 (K := K) π hπ W hd hiso
    exact ⟨Matrix.ProjGenLinGroup.mk P, (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op2, U, P, rfl, htr⟩⟩
  · obtain ⟨U, htr, _⟩ := exists_isToTryTrans_of_dim_two 𝒪 (K := K) π hπ W hd hiso
    exact ⟨Matrix.ProjGenLinGroup.mk _, (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op1, U, _, rfl, htr⟩⟩
  · obtain ⟨b, U, P, _, htr⟩ := exists_isToTryTrans_of_dim_three 𝒪 (K := K) π hπ W hd hiso
    exact ⟨Matrix.ProjGenLinGroup.mk P, (mem_toTrySet_iff _ _ _ _ _).mpr ⟨b, U, P, rfl, htr⟩⟩

/-- Any subspace `W` admitting an `IsToTryTrans` witness is totally `G`-isotropic of dimension
between `1` and `3`. -/
theorem finrank_and_isTotallyIsotropic_of_isToTryTrans (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} {hπ : π ≠ 0}
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    {branch : ToTryBranch} {U : GL (Fin 4) 𝒪} {P : GL (Fin 4) K}
    (h : IsToTryTrans 𝒪 π hπ W branch U P) :
    1 ≤ Module.finrank (IsLocalRing.ResidueField 𝒪) W ∧
      Module.finrank (IsLocalRing.ResidueField 𝒪) W ≤ 3 ∧
      QuadraticMap.IsTotallyIsotropic (kleinG (IsLocalRing.ResidueField 𝒪)) W := by
  let k := IsLocalRing.ResidueField 𝒪
  let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
  have hback (S : Submodule k (Fin 6 → k)) (hS : QuadraticMap.IsTotallyIsotropic (kleinG k) S)
      (heq : W.comap (wedge2 U_bar.1).mulVecLin = S) :
      QuadraticMap.IsTotallyIsotropic (kleinG k) W := by
    rw [← (comap_wedge2_eq_iff_map_eq U_bar W S).mp heq]
    exact isTotallyIsotropic_map_wedge2 S hS U_bar
  have hiso_e0 : QuadraticMap.IsTotallyIsotropic (kleinG k)
      (Submodule.span k {Pi.single 0 (1 : k)}) :=
    QuadraticMap.isTotallyIsotropic_span_singleton_iff.mpr (by simp [kleinG_apply])
  have hiso_e01 : QuadraticMap.IsTotallyIsotropic (kleinG k)
      (Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1}) := by
    rw [show Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 1 1} = spanFin6 {0, 1}
      by rw [spanFin6_def]; congr 1; ext; simp]
    rw [QuadraticMap.isTotallyIsotropic_iff]; intro z hz
    have hz' := (mem_spanFin6_iff {0, 1} z).mp hz
    simp [kleinG_apply, hz' 2 (by decide), hz' 4 (by decide), hz' 5 (by decide)]
  rcases h with ⟨_, ⟨hd, _, heq⟩ | ⟨hd, _, heq⟩ | ⟨hd, hbr⟩⟩
  · exact ⟨by omega, by omega, hback _ hiso_e0 heq⟩
  · exact ⟨by omega, by omega, hback _ hiso_e01 heq⟩
  · rcases hbr with ⟨_, heq⟩ | ⟨_, heq⟩
    · exact ⟨by omega, by omega, hback _ (isTotallyIsotropic_alphaPlane k) heq⟩
    · exact ⟨by omega, by omega, hback _ (isTotallyIsotropic_betaPlane k) heq⟩

end ExistenceAndDualCC

/-! ### 4. Right-`GL_4(𝒪)`-Coset Uniqueness per Branch (`keylemma`) -/

section CosetUniqueness

/-- `bivectorKernel (span {e₀, e₁})` equals `span {e₃}` inside `k⁴`. -/
theorem bivectorKernel_span_e0_e1 (k : Type*) [Field k] :
    bivectorKernel (Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1}) =
      Submodule.span k {Pi.single 3 (1 : k)} := by
  ext v
  rw [mem_bivectorKernel_span, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have h0 := hv (Pi.single 0 1) (by simp)
    have h1 := hv (Pi.single 1 1) (by simp)
    have hv0 : v 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, altMatrix_apply] using congrFun h0 1
    have hv1 : v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, altMatrix_apply] using congrFun h0 0
    have hv2 : v 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, altMatrix_apply] using congrFun h1 0
    exact ⟨v 3, by ext i; fin_cases i <;> simp [hv0, hv1, hv2]⟩
  · rintro ⟨c, rfl⟩ w hw
    rcases hw with rfl | rfl <;>
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, altMatrix_apply]

private theorem spanFin4_three_map_le_of_bivectorKernel_eq {k : Type*} [Field k]
    {S : Submodule k (Fin 6 → k)} (hbk : bivectorKernel S = Submodule.span k {Pi.single 3 1})
    (A : GL (Fin 4) k) (hS : S.map (wedge2 A.1).mulVecLin = S) :
    (spanFin4 (k := k) 3).map A.1.mulVecLin ≤ spanFin4 3 := by
  have hcomap : (Submodule.span k {Pi.single (3 : Fin 4) (1 : k)}).comap (A.1ᵀ).mulVecLin =
      Submodule.span k {Pi.single 3 1} := by
    rw [← hbk, ← bivectorKernel_map_wedge2, hS]
  have hmem : Pi.single (3 : Fin 4) (1 : k) ∈
      (Submodule.span k {Pi.single (3 : Fin 4) (1 : k)}).comap (A.1ᵀ).mulVecLin :=
    (congrArg (Pi.single (3 : Fin 4) (1 : k) ∈ ·) hcomap).mpr
      (Submodule.mem_span_singleton_self _)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hrow (j : Fin 4) (hj : (j : ℕ) < 3) : A.1 3 j = 0 := by
    have hjc := congrFun hc j
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hjc
    simp only [Matrix.transpose_apply, Pi.single_apply, Fin.isValue, Pi.smul_apply,
      smul_eq_mul] at hjc
    have hne : j ≠ 3 := by omega
    simpa [hne] using hjc.symm
  intro v hv
  rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
  rw [mem_spanFin4_iff] at hu ⊢
  intro i hi
  have hi3 : i = 3 := by omega
  subst hi3
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : (j : ℕ) < 3
  · rw [hrow j hj, zero_mul]
  · rw [hu j (Nat.le_of_not_lt hj), mul_zero]

private theorem spanFin4_one_map_le_of_map_le_span013 {k : Type*} [Field k]
    {S : Submodule k (Fin 6 → k)} (hdim : Module.finrank k S = 2 ∨ Module.finrank k S = 3)
    (hle : S ≤ Submodule.span k {Pi.single 0 1, Pi.single 1 1, Pi.single 3 1})
    (A : GL (Fin 4) k) (hS : S.map (wedge2 A.1).mulVecLin = S) :
    (spanFin4 (k := k) 1).map A.1.mulVecLin ≤ spanFin4 1 := by
  have hv0_1 : subspaceV0 S = Submodule.span k {Pi.single 0 1} := by
    have h1 := (lemma_cc_two_three S hdim 1).mp (by simpa using hle)
    simpa using h1
  have hv0_A : (subspaceV0 S).map A.1.mulVecLin = Submodule.span k {Pi.single 0 1} :=
    (lemma_cc_two_three S hdim A).mp (hS.le.trans hle)
  rw [show spanFin4 (k := k) 1 = Submodule.span k {Pi.single 0 1} by
    rw [spanFin4_def]; congr 1; ext v
    exact ⟨by rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp at hi ⊢,
      by rintro rfl; exact ⟨0, by decide, rfl⟩⟩]
  rw [hv0_1] at hv0_A
  exact hv0_A.le

private theorem spanFin4_two_map_le_of_map_e0 {k : Type*} [Field k] (A : GL (Fin 4) k)
    (hS : (Submodule.span k {Pi.single 0 (1 : k)}).map (wedge2 A.1).mulVecLin =
      Submodule.span k {Pi.single 0 1}) :
    (spanFin4 (k := k) 2).map A.1.mulVecLin ≤ spanFin4 2 := by
  have he0_ne : (Pi.single 0 (1 : k) : Fin 6 → k) ≠ 0 := by simp
  have hr1 : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k)}) = 1 :=
    finrank_span_singleton he0_ne
  have hV0_1 : subspaceV0 (Submodule.span k {Pi.single 0 (1 : k)}) =
      Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
    have h1 : (Submodule.span k {Pi.single 0 (1 : k)}).map
        (wedge2 (1 : GL (Fin 4) k).1).mulVecLin =
        Submodule.span k {Pi.single 0 1} := by
      rw [Matrix.GeneralLinearGroup.coe_one, wedge2_one, Matrix.mulVecLin_one, Submodule.map_id]
    have hcc := (lemma_cc_one _ hr1 1).mp h1
    rwa [Matrix.GeneralLinearGroup.coe_one, Matrix.mulVecLin_one, Submodule.map_id] at hcc
  have hV0_A := (lemma_cc_one _ hr1 A).mp hS
  have hspan2 : spanFin4 (k := k) 2 = Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
    rw [spanFin4_def]; congr 1; ext v
    exact ⟨by rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp at hi ⊢,
      by rintro (rfl | rfl) <;> [exact ⟨0, by decide, rfl⟩; exact ⟨1, by decide, rfl⟩]⟩
  rw [hspan2]
  conv_lhs => rw [← hV0_1]
  exact hV0_A.le

private theorem keylemma_opMat (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] {π : 𝒪} (hπ : Irreducible π)
    (r : ℕ) (opM : GL (Fin 4) K) (hopM : opM.1 = diagPrefixPi 𝒪 K π r) (A : GL (Fin 4) 𝒪)
    (hstab : (spanFin4 (k := IsLocalRing.ResidueField 𝒪) r).map
      (A.1.map (IsLocalRing.residue 𝒪)).mulVecLin ≤ spanFin4 r) :
    ∃ Q : GL (Fin 4) 𝒪,
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) A * opM =
        opM * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q := by
  rw [spanFin4_def] at hstab
  obtain ⟨Q, hQ⟩ := (keylemma (K := K) hπ r A).mpr hstab
  refine ⟨Q, Units.ext ?_⟩
  have hAmap : (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) A).1 =
      A.1.map (algebraMap 𝒪 K) := rfl
  have hQmap : (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q).1 =
      Q.1.map (algebraMap 𝒪 K) := rfl
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hAmap, hQmap, hQ,
    ← diagPrefixPiInv_eq_inv 𝒪 hπ.ne_zero r opM hopM, ← hopM, Matrix.mul_assoc,
    ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one,
    Matrix.mul_one]

/-- **Right-`GL_4(𝒪)`-coset uniqueness**: for any fixed subspace `W` and branch `branch`, any two
Algorithm 2.3 candidates differ on the right by an element of `GL_4(𝒪)`. -/
theorem isToTryTrans_right_coset_unique (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π)
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    {branch : ToTryBranch} {U₁ U₂ : GL (Fin 4) 𝒪} {P₁ P₂ : GL (Fin 4) K}
    (h1 : IsToTryTrans 𝒪 π hπ.ne_zero W branch U₁ P₁)
    (h2 : IsToTryTrans 𝒪 π hπ.ne_zero W branch U₂ P₂) :
    ∃ Q : GL (Fin 4) 𝒪, P₂ = P₁ * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q := by
  let k := IsLocalRing.ResidueField 𝒪
  let U₁_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₁
  let U₂_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₂
  let A : GL (Fin 4) 𝒪 := U₁⁻¹ * U₂
  let A_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) A
  have hA_bar : A_bar = U₁_bar⁻¹ * U₂_bar := by simp [A, A_bar, U₁_bar, U₂_bar]
  have hstab_from (S : Submodule k (Fin 6 → k))
      (heq1 : W.comap (wedge2 U₁_bar.1).mulVecLin = S)
      (heq2 : W.comap (wedge2 U₂_bar.1).mulVecLin = S) :
      S.map (wedge2 A_bar.1).mulVecLin = S := by
    have hm1 := (comap_wedge2_eq_iff_map_eq U₁_bar W S).mp heq1
    have hm2 := (comap_wedge2_eq_iff_map_eq U₂_bar W S).mp heq2
    rw [hA_bar, Matrix.GeneralLinearGroup.coe_mul, wedge2_mul, Matrix.mulVecLin_mul,
      Submodule.map_comp, hm2, ← hm1, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← wedge2_mul,
      U₁_bar.inv_mul, wedge2_one, Matrix.mulVecLin_one, Submodule.map_id]
  have finish {r : ℕ} (hstab : (spanFin4 (k := k) r).map A_bar.1.mulVecLin ≤ spanFin4 r)
      (hopM : (toTryOpMat 𝒪 (K := K) π hπ.ne_zero branch).1 = diagPrefixPi 𝒪 K π r) :
      ∃ Q : GL (Fin 4) 𝒪, P₂ = P₁ * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q := by
    obtain ⟨Q, hQ⟩ := keylemma_opMat 𝒪 hπ r (toTryOpMat 𝒪 π hπ.ne_zero branch) hopM A
      (by simpa [A_bar] using hstab)
    refine ⟨Q, ?_⟩
    rw [h2.1, h1.1, show Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₂ =
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₁ *
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) A by simp [A], mul_assoc, hQ, ← mul_assoc]
  rcases h1.2 with ⟨hd1, rfl, heq1⟩ | ⟨hd1, hbr1, heq1⟩ | ⟨hd1, hbr1⟩ <;>
    rcases h2.2 with ⟨hd2, hbr2, heq2⟩ | ⟨hd2, hbr2, heq2⟩ | ⟨hd2, hbr2⟩
  · exact finish (spanFin4_two_map_le_of_map_e0 A_bar (hstab_from _ heq1 heq2))
      (op2Mat_coe_eq_diagPrefixPi 𝒪 π hπ.ne_zero)
  · omega
  · omega
  · omega
  · have hS := hstab_from _ heq1 heq2
    rcases hbr1 with rfl | rfl
    · exact finish (spanFin4_three_map_le_of_bivectorKernel_eq (bivectorKernel_span_e0_e1 k)
        A_bar hS) (op1Mat_coe_eq_diagPrefixPi 𝒪 π hπ.ne_zero)
    · refine finish (spanFin4_one_map_le_of_map_le_span013
        (Or.inl (finrank_span_single_pair_ne (by decide))) ?_ A_bar hS)
        (op3Mat_coe_eq_diagPrefixPi 𝒪 π hπ.ne_zero)
      exact Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto)
  · omega
  · omega
  · omega
  · rcases hbr1 with ⟨rfl, heq1⟩ | ⟨rfl, heq1⟩ <;> rcases hbr2 with ⟨hb2, heq2⟩ | ⟨hb2, heq2⟩
    · have hS := hstab_from _ heq1 heq2
      exact finish (spanFin4_three_map_le_of_bivectorKernel_eq (bivectorKernel_alphaPlane k)
        A_bar hS) (op1Mat_coe_eq_diagPrefixPi 𝒪 π hπ.ne_zero)
    · cases hb2
    · cases hb2
    · have hS := hstab_from _ heq1 heq2
      refine finish (spanFin4_one_map_le_of_map_le_span013 (Or.inr (finrank_betaPlane k)) ?_
        A_bar hS) (op3Mat_coe_eq_diagPrefixPi 𝒪 π hπ.ne_zero)
      rw [betaPlane_def]

/-- Valuation of `quadPGLAct (mapQuad _ H) (mk P)` is independent of the representative `U` for
a fixed `(W, branch)`. -/
theorem valQuad_eq_of_isToTryTrans (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    {branch : ToTryBranch} {U₁ U₂ : GL (Fin 4) 𝒪} {P₁ P₂ : GL (Fin 4) K}
    (h1 : IsToTryTrans 𝒪 π hπ.ne_zero W branch U₁ P₁)
    (h2 : IsToTryTrans 𝒪 π hπ.ne_zero W branch U₂ P₂) :
    valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (Matrix.ProjGenLinGroup.mk P₂)) =
      valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (Matrix.ProjGenLinGroup.mk P₁)) := by
  obtain ⟨Q, rfl⟩ := isToTryTrans_right_coset_unique 𝒪 hπ h1 h2
  rw [map_mul Matrix.ProjGenLinGroup.mk, valQuad_quadPGLAct_mul_glO]

/-- Residue rank of `liftIntegralAct 𝒪 H (mk P) hP` is independent of the representative `U` for
a fixed `(W, branch)`. -/
theorem rankQuad_redQuad_lift_eq_of_isToTryTrans (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    {branch : ToTryBranch} {U₁ U₂ : GL (Fin 4) 𝒪} {P₁ P₂ : GL (Fin 4) K}
    (h1 : IsToTryTrans 𝒪 π hπ.ne_zero W branch U₁ P₁)
    (h2 : IsToTryTrans 𝒪 π hπ.ne_zero W branch U₂ P₂)
    (hP1 : 0 ≤ valQuad 𝒪
      (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (Matrix.ProjGenLinGroup.mk P₁)))
    (hP2 : 0 ≤ valQuad 𝒪
      (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (Matrix.ProjGenLinGroup.mk P₂))) :
    rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk P₂) hP2)) =
      rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk P₁) hP1)) := by
  obtain ⟨Q, hQ⟩ := isToTryTrans_right_coset_unique 𝒪 hπ h1 h2
  have hmk : Matrix.ProjGenLinGroup.mk P₂ =
      Matrix.ProjGenLinGroup.mk P₁ *
        Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
    rw [hQ, map_mul Matrix.ProjGenLinGroup.mk]
  have hP12 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk P₁ *
        Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q))) := by
    rwa [← hmk]
  have hlft : liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk P₂) hP2 =
      quadGLOAct (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk P₁) hP1) Q := by
    rw [← liftIntegralAct_mul_glO 𝒪 H (Matrix.ProjGenLinGroup.mk P₁) Q hP1 hP12,
      liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, hmk]
  rw [hlft, rankQuad_redQuad_quadGLOAct]

/-- For `dim W = 3`, branches `.op1` and `.op3` cannot simultaneously satisfy `IsToTryTrans`. -/
theorem not_isToTryTrans_op1_and_op3_of_dim_three (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} {hπ : π ≠ 0}
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    (hW : Module.finrank (IsLocalRing.ResidueField 𝒪) W = 3)
    {U₁ U₂ : GL (Fin 4) 𝒪} {P₁ P₂ : GL (Fin 4) K}
    (h1 : IsToTryTrans 𝒪 π hπ W .op1 U₁ P₁) (h2 : IsToTryTrans 𝒪 π hπ W .op3 U₂ P₂) :
    False := by
  let U₁_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₁
  let U₂_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₂
  rcases h1.2 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, hbr1⟩
  · omega
  · omega
  · rcases hbr1 with ⟨_, heq1⟩ | ⟨hb1, _⟩
    · rcases h2.2 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, hbr2⟩
      · omega
      · omega
      · rcases hbr2 with ⟨hb2, _⟩ | ⟨_, heq2⟩
        · cases hb2
        · have hm1 := (comap_wedge2_eq_iff_map_eq U₁_bar W _).mp heq1
          have hm2 := (comap_wedge2_eq_iff_map_eq U₂_bar W _).mp heq2
          refine not_exists_wedge2_map_alphaPlane_eq_betaPlane (IsLocalRing.ResidueField 𝒪)
            ⟨U₂_bar⁻¹ * U₁_bar, ?_⟩
          rw [Matrix.GeneralLinearGroup.coe_mul, wedge2_mul, Matrix.mulVecLin_mul,
            Submodule.map_comp, hm1, ← hm2, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
            ← wedge2_mul, U₂_bar.inv_mul, wedge2_one, Matrix.mulVecLin_one, Submodule.map_id]
    · cases hb1

end CosetUniqueness

/-! ### 5. Full Duality Compatibility (`dualQuad` / `pglInvTranspose`) -/

section DualityCompatibility

private def dualPerm : ToTryBranch → Equiv.Perm (Fin 4)
  | .op1 => Fin.revPerm
  | .op2 => swap0213
  | .op3 => Fin.revPerm

private theorem permGL_dualPerm_mul_self (R : Type*) [CommRing R] (b : ToTryBranch) :
    permGL R (dualPerm b) * permGL R (dualPerm b) = 1 := by
  cases b
  · exact permGL_revPerm_mul_self R
  · exact permGL_swap0213_mul_self R
  · exact permGL_revPerm_mul_self R

private theorem pgl_glInvTranspose_toTryOpMat (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K]
    [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) (b : ToTryBranch) :
    Matrix.ProjGenLinGroup.mk
        (glInvTranspose (toTryOpMat 𝒪 (K := K) π hπ b) * permGL K (dualPerm b)) =
      Matrix.ProjGenLinGroup.mk
        (permGL K (dualPerm b) * toTryOpMat 𝒪 (K := K) π hπ (dualBranch b)) := by
  have hpi : algebraMap 𝒪 K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ
  let c : Kˣ := Units.mk0 (algebraMap 𝒪 K π)⁻¹ (inv_ne_zero hpi)
  suffices hmat :
      permGL K (dualPerm b) * glInvTranspose (toTryOpMat 𝒪 (K := K) π hπ b) *
          permGL K (dualPerm b) =
        Matrix.GeneralLinearGroup.scalar (Fin 4) c *
          toTryOpMat 𝒪 (K := K) π hπ (dualBranch b) by
    have hmul := congrArg (fun X ↦ permGL K (dualPerm b) * X) hmat
    rw [← mul_assoc (permGL K (dualPerm b)), ← mul_assoc (permGL K (dualPerm b)),
      permGL_dualPerm_mul_self, one_mul, Matrix.GeneralLinearGroup.scalar_commute,
      ← mul_assoc] at hmul
    have hmk := congrArg Matrix.ProjGenLinGroup.mk hmul
    simp only [map_mul Matrix.ProjGenLinGroup.mk, Matrix.ProjGenLinGroup.mk_scalar, mul_one]
      at hmk
    exact hmk
  apply Units.ext
  have hinv_eq : (permGL K (dualPerm b))⁻¹ = permGL K (dualPerm b) := by
    rw [inv_eq_iff_mul_eq_one]; exact permGL_dualPerm_mul_self K b
  nth_rw 1 [← hinv_eq]
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
  have hinvT (w : Fin 4 → ℤ) :
      (glInvTranspose (diagPi 𝒪 (K := K) π hπ w)).1 =
        Matrix.diagonal fun i ↦ (algebraMap 𝒪 K π ^ w i)⁻¹ := by
    rw [coe_glInvTranspose, show (diagPi 𝒪 (K := K) π hπ w)⁻¹ = diagPi 𝒪 π hπ (-w) from
      inv_eq_of_mul_eq_one_right <| Units.ext <| by
        ext i j; by_cases hij : i = j
        · subst hij; simp [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hpi)]
        · simp [hij], coe_diagPi, Matrix.diagonal_transpose]
    ext i j; simp [Matrix.diagonal_apply, zpow_neg]
  cases b
  · rw [toTryOpMat_op1, op1Mat_def, hinvT, permGL_inv_mul_diagonal_mul_permGL,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, dualBranch_op1, toTryOpMat_op3, op3Mat_def, coe_diagPi,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dualPerm, op1Weight_def, op3Weight_def, c, hpi]
  · rw [toTryOpMat_op2, op2Mat_def, hinvT, permGL_inv_mul_diagonal_mul_permGL,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, dualBranch_op2, toTryOpMat_op2, op2Mat_def, coe_diagPi,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dualPerm, swap0213, Equiv.swap_apply_def, op2Weight_def, c, hpi]
  · rw [toTryOpMat_op3, op3Mat_def, hinvT, permGL_inv_mul_diagonal_mul_permGL,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, dualBranch_op3, toTryOpMat_op1, op1Mat_def, coe_diagPi,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dualPerm, op1Weight_def, op3Weight_def, c, hpi]

private theorem map_wedge2_glInvTranspose {k : Type*} [Field k] (U : GL (Fin 4) k)
    (T : Submodule k (Fin 6 → k)) :
    T.map (wedge2 (glInvTranspose U).1).mulVecLin =
      ((T.map (bG k).mulVecLin).map (wedge2 U.1).mulVecLin).map (bG k).mulVecLin := by
  have hmat : wedge2 (glInvTranspose U).1 = (U.det : k)⁻¹ • (bG k * wedge2 U.1 * bG k) := by
    rw [coe_glInvTranspose, wedge2_inv_transpose_field]
  have hdet : (U.det : k) ≠ 0 := U.det.ne_zero
  ext z
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨wedge2 U.1 *ᵥ (bG k *ᵥ ((U.det : k)⁻¹ • w)),
      ⟨bG k *ᵥ ((U.det : k)⁻¹ • w), ⟨(U.det : k)⁻¹ • w, T.smul_mem _ hw, rfl⟩, rfl⟩, ?_⟩
    symm
    calc
      wedge2 (glInvTranspose U).1 *ᵥ w
          = ((U.det : k)⁻¹ • (bG k * wedge2 U.1 * bG k)) *ᵥ w := by rw [hmat]
      _ = (U.det : k)⁻¹ • (bG k *ᵥ (wedge2 U.1 *ᵥ (bG k *ᵥ w))) := by
            rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = bG k *ᵥ (wedge2 U.1 *ᵥ (bG k *ᵥ ((U.det : k)⁻¹ • w))) := by
            rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul]
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(U.det : k) • w, T.smul_mem _ hw, ?_⟩
    calc
      wedge2 (glInvTranspose U).1 *ᵥ ((U.det : k) • w)
          = ((U.det : k)⁻¹ • (bG k * wedge2 U.1 * bG k)) *ᵥ ((U.det : k) • w) := by rw [hmat]
      _ = ((U.det : k)⁻¹ * U.det) • ((bG k * wedge2 U.1 * bG k) *ᵥ w) := by
            rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
      _ = bG k *ᵥ (wedge2 U.1 *ᵥ (bG k *ᵥ w)) := by
            rw [inv_mul_cancel₀ hdet, one_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem map_bG_permGL_subspaces {k : Type*} [Field k] :
    ((Submodule.span k {Pi.single 0 (1 : k)}).map
        (wedge2 (permGL k swap0213).1).mulVecLin).map (bG k).mulVecLin =
      Submodule.span k {Pi.single 0 1} ∧
    ((Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1}).map
        (wedge2 (permGL k Fin.revPerm).1).mulVecLin).map (bG k).mulVecLin =
      Submodule.span k {Pi.single 0 1, Pi.single 1 1} ∧
    ((betaPlane k).map (wedge2 (permGL k Fin.revPerm).1).mulVecLin).map (bG k).mulVecLin =
      alphaPlane k ∧
    ((alphaPlane k).map (wedge2 (permGL k Fin.revPerm).1).mulVecLin).map (bG k).mulVecLin =
      betaPlane k := by
  have he (i : Fin 6) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) :
      (bG k *ᵥ (wedge2 (permGL k Fin.revPerm).1 *ᵥ Pi.single i (1 : k))) =
        match i with
        | 0 => -Pi.single 0 1
        | 1 => Pi.single 1 1
        | 2 => -Pi.single 3 1
        | 3 => -Pi.single 2 1
        | 4 => 0
        | 5 => 0 := by
    have hrev := wedge2_permGL_revPerm_single k
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hrev.1, Matrix.mulVec_neg, bG_mulVec]; ext p; fin_cases p <;> simp
    · rw [hrev.2.1, Matrix.mulVec_neg, bG_mulVec]; ext p; fin_cases p <;> simp
    · rw [hrev.2.2.1, Matrix.mulVec_neg, bG_mulVec]; ext p; fin_cases p <;> simp
    · rw [hrev.2.2.2, Matrix.mulVec_neg, bG_mulVec]; ext p; fin_cases p <;> simp
  have h1 :
      ((Submodule.span k {Pi.single 0 (1 : k)}).map
          (wedge2 (permGL k swap0213).1).mulVecLin).map (bG k).mulVecLin =
        Submodule.span k {Pi.single 0 1} := by
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, Submodule.map_span, Set.image_singleton,
      Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, wedge2_permGL_swap0213_e0, bG_mulVec]
    congr 1; ext z; simp only [Set.mem_singleton_iff]; constructor
    · rintro rfl; ext p; fin_cases p <;> simp
    · rintro rfl; ext p; fin_cases p <;> simp
  have h2 :
      ((Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1}).map
          (wedge2 (permGL k Fin.revPerm).1).mulVecLin).map (bG k).mulVecLin =
        Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, rfl | rfl, rfl⟩
      · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 0 (Or.inl rfl)]
        exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 1 (Or.inr (Or.inl rfl))]
        exact Submodule.subset_span (by simp)
    · rintro _ (rfl | rfl)
      · have hm : -(Pi.single 0 (1 : k) : Fin 6 → k) ∈ Submodule.span k
            ((bG k * wedge2 (permGL k Fin.revPerm).1).mulVecLin ''
              {Pi.single 0 (1 : k), Pi.single 1 1}) :=
          Submodule.subset_span ⟨Pi.single 0 1, by simp, by
            rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 0 (Or.inl rfl)]⟩
        simpa using Submodule.neg_mem _ hm
      · refine Submodule.subset_span ⟨Pi.single 1 1, by simp, ?_⟩
        rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 1 (Or.inr (Or.inl rfl))]
  have h3 :
      ((betaPlane k).map (wedge2 (permGL k Fin.revPerm).1).mulVecLin).map (bG k).mulVecLin =
        alphaPlane k := by
    rw [betaPlane_def, alphaPlane_def, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
      Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
      · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 0 (Or.inl rfl)]
        exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 1 (Or.inr (Or.inl rfl))]
        exact Submodule.subset_span (by simp)
      · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 3 (Or.inr (Or.inr (Or.inr rfl)))]
        exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · rintro _ (rfl | rfl | rfl)
      · have hm : -(Pi.single 0 (1 : k) : Fin 6 → k) ∈ Submodule.span k
            ((bG k * wedge2 (permGL k Fin.revPerm).1).mulVecLin ''
              {Pi.single 0 (1 : k), Pi.single 1 1, Pi.single 3 1}) :=
          Submodule.subset_span ⟨Pi.single 0 1, by simp, by
            rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 0 (Or.inl rfl)]⟩
        simpa using Submodule.neg_mem _ hm
      · refine Submodule.subset_span ⟨Pi.single 1 1, by simp, ?_⟩
        rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 1 (Or.inr (Or.inl rfl))]
      · have hm : -(Pi.single 2 (1 : k) : Fin 6 → k) ∈ Submodule.span k
            ((bG k * wedge2 (permGL k Fin.revPerm).1).mulVecLin ''
              {Pi.single 0 (1 : k), Pi.single 1 1, Pi.single 3 1}) :=
          Submodule.subset_span ⟨Pi.single 3 1, by simp, by
            rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
              he 3 (Or.inr (Or.inr (Or.inr rfl)))]⟩
        simpa using Submodule.neg_mem _ hm
  have h4 :
      ((alphaPlane k).map (wedge2 (permGL k Fin.revPerm).1).mulVecLin).map (bG k).mulVecLin =
        betaPlane k := by
    rw [alphaPlane_def, betaPlane_def, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
      Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
      · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 0 (Or.inl rfl)]
        exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 1 (Or.inr (Or.inl rfl))]
        exact Submodule.subset_span (by simp)
      · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 2 (Or.inr (Or.inr (Or.inl rfl)))]
        exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · rintro _ (rfl | rfl | rfl)
      · have hm : -(Pi.single 0 (1 : k) : Fin 6 → k) ∈ Submodule.span k
            ((bG k * wedge2 (permGL k Fin.revPerm).1).mulVecLin ''
              {Pi.single 0 (1 : k), Pi.single 1 1, Pi.single 2 1}) :=
          Submodule.subset_span ⟨Pi.single 0 1, by simp, by
            rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 0 (Or.inl rfl)]⟩
        simpa using Submodule.neg_mem _ hm
      · refine Submodule.subset_span ⟨Pi.single 1 1, by simp, ?_⟩
        rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, he 1 (Or.inr (Or.inl rfl))]
      · have hm : -(Pi.single 3 (1 : k) : Fin 6 → k) ∈ Submodule.span k
            ((bG k * wedge2 (permGL k Fin.revPerm).1).mulVecLin ''
              {Pi.single 0 (1 : k), Pi.single 1 1, Pi.single 2 1}) :=
          Submodule.subset_span ⟨Pi.single 2 1, by simp, by
            rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
              he 2 (Or.inr (Or.inr (Or.inl rfl)))]⟩
        simpa using Submodule.neg_mem _ hm
  exact ⟨h1, h2, h3, h4⟩

/-- Explicit duality transformation of an Algorithm 2.3 witness `(U, P)` on `W` under `bG`. -/
theorem isToTryTrans_map_bG (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    {b : ToTryBranch} {U : GL (Fin 4) 𝒪} {P : GL (Fin 4) K} (h : IsToTryTrans 𝒪 π hπ W b U P) :
    ∃ (Q : GL (Fin 4) 𝒪) (U' : GL (Fin 4) 𝒪) (P' : GL (Fin 4) K),
      IsToTryTrans 𝒪 π hπ (W.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin)
        (dualBranch b) U' P' ∧
      pglInvTranspose (Matrix.ProjGenLinGroup.mk P) =
        Matrix.ProjGenLinGroup.mk P' *
          Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := permGL 𝒪 (dualPerm b)
  let U' := glInvTranspose U * Q
  let P' := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U' * toTryOpMat 𝒪 π hπ (dualBranch b)
  refine ⟨Q, U', P', ⟨rfl, ?_⟩, ?_⟩
  · let e : (Fin 6 → k) ≃ₗ[k] (Fin 6 → k) :=
      { toLinearMap := (bG k).mulVecLin, invFun := (bG k).mulVecLin
        left_inv := fun z ↦ by simp [Matrix.mulVec_mulVec]
        right_inv := fun z ↦ by simp [Matrix.mulVec_mulVec] }
    have hdim : Module.finrank k (W.map (bG k).mulVecLin) = Module.finrank k W :=
      (e.submoduleMap W).finrank_eq.symm
    let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
    let U'_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U'
    have hU'_bar : U'_bar = glInvTranspose U_bar * permGL k (dualPerm b) := by
      simp only [U'_bar, U', U_bar, Q, map_mul, map_glInvTranspose, map_permGL]; rfl
    have hstep (S S' : Submodule k (Fin 6 → k))
        (heq : W.comap (wedge2 U_bar.1).mulVecLin = S)
        (hperm : ((S'.map (wedge2 (permGL k (dualPerm b)).1).mulVecLin).map
          (bG k).mulVecLin) = S) :
        (W.map (bG k).mulVecLin).comap (wedge2 U'_bar.1).mulVecLin = S' := by
      rw [comap_wedge2_eq_iff_map_eq, hU'_bar, Matrix.GeneralLinearGroup.coe_mul, wedge2_mul,
        Matrix.mulVecLin_mul, Submodule.map_comp, map_wedge2_glInvTranspose, hperm,
        (comap_wedge2_eq_iff_map_eq U_bar W S).mp heq]
    have hp := map_bG_permGL_subspaces (k := k)
    rcases h.2 with ⟨hd, rfl, heq⟩ | ⟨hd, hbr, heq⟩ | ⟨hd, hbr⟩
    · exact Or.inl ⟨hdim.trans hd, rfl, hstep _ _ heq hp.1⟩
    · rcases hbr with rfl | rfl
      · exact Or.inr (Or.inl ⟨hdim.trans hd, Or.inr rfl, hstep _ _ heq hp.2.1⟩)
      · exact Or.inr (Or.inl ⟨hdim.trans hd, Or.inl rfl, hstep _ _ heq hp.2.1⟩)
    · rcases hbr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · exact Or.inr (Or.inr ⟨hdim.trans hd, Or.inr ⟨rfl, hstep _ _ heq hp.2.2.1⟩⟩)
      · exact Or.inr (Or.inr ⟨hdim.trans hd, Or.inl ⟨rfl, hstep _ _ heq hp.2.2.2⟩⟩)
  · have hinvT :
        Matrix.ProjGenLinGroup.mk (glInvTranspose (toTryOpMat 𝒪 (K := K) π hπ b)) =
          Matrix.ProjGenLinGroup.mk (permGL K (dualPerm b)) *
            Matrix.ProjGenLinGroup.mk (toTryOpMat 𝒪 (K := K) π hπ (dualBranch b)) *
            Matrix.ProjGenLinGroup.mk (permGL K (dualPerm b)) := by
      have hp := congrArg (· * Matrix.ProjGenLinGroup.mk (permGL K (dualPerm b)))
        (pgl_glInvTranspose_toTryOpMat 𝒪 π hπ b)
      simpa only [← map_mul Matrix.ProjGenLinGroup.mk, mul_assoc, permGL_dualPerm_mul_self,
        mul_one] using hp
    have hpermK :
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q = permGL K (dualPerm b) :=
      map_permGL (algebraMap 𝒪 K) (dualPerm b)
    rw [pglInvTranspose_mk, h.1, map_mul, glInvTranspose_mul, ← map_glInvTranspose,
      map_mul Matrix.ProjGenLinGroup.mk, hinvT]
    simp only [U', hpermK, map_mul, map_mul Matrix.ProjGenLinGroup.mk, mul_assoc]

/-- Every `P ∈ toTrySet 𝒪 π hπ W` has its projective inverse-transpose lying in
`toTrySet 𝒪 π hπ (W.map (bG k).mulVecLin)` up to right multiplication by `GL_4(𝒪)`. -/
theorem exists_dual_mem_toTrySet_of_mem (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0)
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    {P : Matrix.ProjGenLinGroup (Fin 4) K} (hP : P ∈ toTrySet 𝒪 π hπ W) :
    ∃ P' ∈ toTrySet 𝒪 (K := K) π hπ (W.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin),
      ∃ Q : GL (Fin 4) 𝒪,
        pglInvTranspose P = P' *
          Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
  rw [mem_toTrySet_iff] at hP
  rcases hP with ⟨b, U, Pgl, rfl, htr⟩
  obtain ⟨Q, U', P', htr', heq⟩ := isToTryTrans_map_bG 𝒪 π hπ htr
  exact ⟨Matrix.ProjGenLinGroup.mk P',
    (mem_toTrySet_iff _ _ _ _ _).mpr ⟨dualBranch b, U', P', rfl, htr'⟩, Q, heq⟩

/-- Positive valuation on `toTrySet` is invariant under passing to `dualQuad H` and
`W.map (bG k).mulVecLin`. -/
theorem exists_mem_toTrySet_valQuad_pos_dualQuad_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) :
    (∃ P ∈ toTrySet 𝒪 (K := K) π hπ (W.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin),
        0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H)) P)) ↔
      (∃ P ∈ toTrySet 𝒪 (K := K) π hπ W,
        0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) := by
  have himp (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪))
      (W₀ : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) :
      (∃ P ∈ toTrySet 𝒪 (K := K) π hπ W₀,
          0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H₀) P)) →
        ∃ P' ∈ toTrySet 𝒪 (K := K) π hπ (W₀.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin),
          0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H₀)) P') := by
    rintro ⟨P, hP, hpos⟩
    obtain ⟨P', hP', Q, hPQ⟩ := exists_dual_mem_toTrySet_of_mem 𝒪 π hπ hP
    refine ⟨P', hP', ?_⟩
    rwa [← valQuad_quadPGLAct_mul_glO 𝒪 (mapQuad (algebraMap 𝒪 K) (dualQuad H₀)) P' Q, ← hPQ,
      mapQuad_dualQuad, ← dualQuad_quadPGLAct, valQuad_dualQuad]
  refine ⟨fun h ↦ ?_, himp H W⟩
  have h0 := himp (dualQuad H) (W.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin) h
  rwa [dualQuad_dualQuad, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, bG_mul_self,
    Matrix.mulVecLin_one, Submodule.map_id] at h0

/-- Existence of a `0 ≤ valQuad` candidate in `toTrySet` attaining a given residue rank `r` is
invariant under passing to `dualQuad H` and `W.map (bG k).mulVecLin`. -/
theorem exists_mem_toTrySet_valQuad_nonneg_rankQuad_dualQuad_iff (𝒪 : Type*) [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) (r : ℕ) :
    (∃ P ∈ toTrySet 𝒪 (K := K) π hπ (W.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin),
        ∃ hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H)) P),
          rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 (dualQuad H) P hP)) = r) ↔
      (∃ P ∈ toTrySet 𝒪 (K := K) π hπ W,
        ∃ hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P),
          rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) = r) := by
  have himp (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪))
      (W₀ : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) :
      (∃ P ∈ toTrySet 𝒪 (K := K) π hπ W₀,
          ∃ hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H₀) P),
            rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H₀ P hP)) = r) →
        ∃ P' ∈ toTrySet 𝒪 (K := K) π hπ (W₀.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin),
          ∃ hP' : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H₀)) P'),
            rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 (dualQuad H₀) P' hP')) = r := by
    rintro ⟨P, hP, hnonneg, hrk⟩
    obtain ⟨P', hP', Q, hPQ⟩ := exists_dual_mem_toTrySet_of_mem 𝒪 π hπ hP
    have hnonneg_dual :
        0 ≤ valQuad 𝒪
          (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H₀)) (pglInvTranspose P)) := by
      rwa [mapQuad_dualQuad, ← dualQuad_quadPGLAct, valQuad_dualQuad]
    have hnonneg' : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H₀)) P') := by
      rwa [← valQuad_quadPGLAct_mul_glO 𝒪 (mapQuad (algebraMap 𝒪 K) (dualQuad H₀)) P' Q, ← hPQ]
    refine ⟨P', hP', hnonneg', ?_⟩
    have hlft :
        liftIntegralAct 𝒪 (dualQuad H₀) (pglInvTranspose P) hnonneg_dual =
          quadGLOAct (liftIntegralAct 𝒪 (dualQuad H₀) P' hnonneg') Q := by
      rw [← liftIntegralAct_mul_glO 𝒪 (dualQuad H₀) P' Q hnonneg' (by rwa [← hPQ])]
      apply (liftIntegralAct_eq_iff _ _ _ _ _).mpr
      rw [mapQuad_algebraMap_liftIntegralAct, hPQ]
    rw [← rankQuad_redQuad_quadGLOAct 𝒪 (liftIntegralAct 𝒪 (dualQuad H₀) P' hnonneg') Q, ← hlft,
      ← dualQuad_liftIntegralAct 𝒪 H₀ P hnonneg hnonneg_dual, rankQuad_redQuad_dualQuad, hrk]
  refine ⟨fun h ↦ ?_, himp H W⟩
  have h0 := himp (dualQuad H) (W.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin) h
  rwa [dualQuad_dualQuad, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, bG_mul_self,
    Matrix.mulVecLin_one, Submodule.map_id] at h0

end DualityCompatibility

end Papers.arxiv_2309_06220
