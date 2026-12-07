module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Becker, Katharina Rauthmann, Lutz
   Pauli, Philipp Knechtges, "An Eigenvalue-Free Implementation of the Log-Conformation
   Formulation", arXiv:2308.09394 (v2), https://arxiv.org/abs/2308.09394, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105133. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2308_09394.AdjointCalculus
public import Papers.arxiv_2308_09394.ScalarFunctions
public import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Three-Dimensional Matrix Representation and Algorithm for $f(\mathrm{ad}\,\mathbf{\Psi})$

This module formalizes the dimension reduction, scaled-Frobenius orthonormal skew-symmetric basis,
explicit 3D vector and matrix representations ($\mathbf{v}$, $\mathbf{X}$, $\mathbf{Y}$),
functional calculus intertwining, exactness of the eigenvalue-free 3D algorithm, and
two-dimensional block-diagonal specialization from `main.tex`
(arXiv:2308.09394v2), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `skewE`, `skewEquiv3`, `packSymm3`, `unpackSymm3`, `symmEquiv6`: orthonormal basis under
  `scaledFrobInner`, symmetric packing/unpacking, and linear equivalences via `MazurTangent`
  (`Matrix.finrank_skewSymmSubmodule_fin`, `Matrix.finrank_symmSubmodule_fin`).
* `adOpSymmRestricted`, `rank_adOpSymmRestricted_le_three`, `fOpAdSubOneSymm`,
  `rank_fOpAdSubOneSymm_le_three`: rank-3 upper bounds for $(\mathrm{ad}\,\mathbf{\Psi})^{2k}$
  ($k \ge 1$) and $f(\mathrm{ad}\,\mathbf{\Psi}) - \mathbf{1}$ on symmetric matrices.
* `vecV3`, `matX3`, `matY63`, `matX3_posSemidef`, `matX3_quarter_posSemidef`: explicit formulas
  and positive semidefiniteness.
* `toEuclideanLin_cfc_eq_mulVec`, `skewFrobEmbed`, `hOpAd2_skewEquiv3`, `algFopAdWith`,
  `algFopAdExact`, `algFopAdExact_eq_packSymm3_fOpAd`: Euclidean functional-calculus bridge,
  intertwining, and exactness of `algFopAdExact`.
* `matX3_twoDim_zero_blocks`, `vecV3_twoDim_zero`,
  `cfc_scalarH_quarter_matX3_mulVec_twoDim`, `cfc_scalarH_quarter_matX3_mulVec_twoDim_exp`,
  `fOpAd_twoDim_exp`, `algorithm3d_joint_nonvacuity`: 2D specialization and 3D non-vacuity.

## Source correspondence

* `main.tex` (Section 3, lines 435–437, 463, 480–485): `skewE`, `skewEquiv3`, `packSymm3`,
  `symmEquiv6`, finrank and rank-3 bounds.
* `main.tex` (Section 3, lines 501–539, `\label{eqn:defv1}`–`\label{eqn:defY}`): `vecV3`, `matX3`,
  `matX3_posSemidef`, `matY63`.
* `main.tex` (Section 3, lines 450–461, 487–499):
  `toEuclideanLin_cfc_eq_mulVec`, `skewFrobEmbed`, `hOpAd2_skewEquiv3`,
  `algFopAdExact_eq_packSymm3_fOpAd`.
* `main.tex` (Section 3, lines 543–549): 2D specialization (`matX3_twoDim_zero_blocks`,
  `vecV3_twoDim_zero`, `cfc_scalarH_quarter_matX3_mulVec_twoDim_exp`, `fOpAd_twoDim_exp`).
-/

public section

namespace Papers.arxiv_2308_09394

open Matrix
open scoped Matrix.Norms.Frobenius

private theorem scaledFrobInner_smul_left {n : Type*} [Fintype n] (c : ℝ)
    (A B : Matrix n n ℝ) :
    scaledFrobInner (c • A) B = c * scaledFrobInner A B := by
  simp only [scaledFrobInner_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  ring

private theorem scaledFrobInner_smul_right {n : Type*} [Fintype n] (c : ℝ)
    (A B : Matrix n n ℝ) :
    scaledFrobInner A (c • B) = c * scaledFrobInner A B := by
  simp only [scaledFrobInner_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

private theorem scaledFrobInner_sum_left {n ι : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix n n ℝ) (B : Matrix n n ℝ) :
    scaledFrobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, scaledFrobInner (f i) B := by
  simp only [scaledFrobInner_apply, Matrix.transpose_sum, Finset.sum_mul, Matrix.trace_sum,
    Finset.mul_sum]

private theorem scaledFrobInner_sum_right {n ι : Type*} [Fintype n] (s : Finset ι)
    (A : Matrix n n ℝ) (f : ι → Matrix n n ℝ) :
    scaledFrobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, scaledFrobInner A (f i) := by
  simp only [scaledFrobInner_apply, Finset.mul_sum, Matrix.trace_sum]

/-! ### 1. Skew-Symmetric Basis, Symmetric Packing, and Rank-3 Bound -/

section BasisAndRank

/-- Orthonormal basis $\{\mathbf{E}_1, \mathbf{E}_2, \mathbf{E}_3\}$ of skew-symmetric
$3\times 3$ real matrices with respect to the scaled Frobenius inner product. -/
def skewE : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 1, 0; -1, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; -1, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, -1, 0]]

/-- Unapplied definitional unfolding of `skewE`. -/
theorem skewE_def :
    skewE =
      ![!![0, 1, 0; -1, 0, 0; 0, 0, 0],
        !![0, 0, 1; 0, 0, 0; -1, 0, 0],
        !![0, 0, 0; 0, 0, 1; 0, -1, 0]] := by
  rfl

/-- Pointwise formula for `skewE`. -/
@[simp]
theorem skewE_apply (i : Fin 3) :
    skewE i =
      ![!![0, 1, 0; -1, 0, 0; 0, 0, 0],
        !![0, 0, 1; 0, 0, 0; -1, 0, 0],
        !![0, 0, 0; 0, 0, 1; 0, -1, 0]] i := by
  rfl

/-- Each basis matrix `skewE i` is skew-symmetric. -/
theorem skewE_isSkewSymm (i : Fin 3) : (skewE i).IsSkewSymm := by
  rw [Matrix.isSkewSymm_def]
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [skewE_apply]

/-- Orthonormality of `skewE` with respect to `scaledFrobInner`. -/
theorem skewE_scaledFrobInner (i j : Fin 3) :
    scaledFrobInner (skewE i) (skewE j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [scaledFrobInner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three, skewE_apply] <;> norm_num

private def fin3StrictUpperEquiv : Fin 3 ≃ {p : Fin 3 × Fin 3 // p.1 < p.2} where
  toFun := ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]
  invFun p := if p.1 = (0, 1) then 0 else if p.1 = (0, 2) then 1 else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

private def fin3UpperEquiv : Fin 6 ≃ {p : Fin 3 × Fin 3 // p.1 ≤ p.2} where
  toFun :=
    ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
      ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 2), by decide⟩]
  invFun p :=
    if p.1 = (0, 0) then 0
    else if p.1 = (0, 1) then 1
    else if p.1 = (0, 2) then 2
    else if p.1 = (1, 1) then 3
    else if p.1 = (1, 2) then 4
    else 5
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Linear equivalence identifying `Fin 3 → ℝ` with `Matrix.skewSymmSubmodule (Fin 3) ℝ` via
`Matrix.skewSymmStrictUpperLinearEquiv` (`MazurTangent`). -/
noncomputable def skewEquiv3 : (Fin 3 → ℝ) ≃ₗ[ℝ] Matrix.skewSymmSubmodule (Fin 3) ℝ :=
  (LinearEquiv.funCongrLeft ℝ ℝ fin3StrictUpperEquiv.symm).trans
    (Matrix.skewSymmStrictUpperLinearEquiv (Fin 3) (by norm_num : IsUnit (2 : ℝ))).symm

/-- Matrix-level evaluation of `skewEquiv3 v`. -/
@[simp]
theorem skewEquiv3_apply (v : Fin 3 → ℝ) :
    (skewEquiv3 v : Matrix (Fin 3) (Fin 3) ℝ) = ∑ k : Fin 3, v k • skewE k := by
  ext r c
  change
    ((Matrix.skewSymmStrictUpperLinearEquiv (Fin 3) (by norm_num : IsUnit (2 : ℝ))).symm
        (fun p ↦ v (fin3StrictUpperEquiv.symm p)) : Matrix (Fin 3) (Fin 3) ℝ) r c =
      (∑ k : Fin 3, v k • skewE k) r c
  fin_cases r <;> fin_cases c
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_self, Fin.sum_univ_three, skewE_apply]
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_lt, Fin.sum_univ_three, skewE_apply,
      fin3StrictUpperEquiv]
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_lt, Fin.sum_univ_three, skewE_apply,
      fin3StrictUpperEquiv]
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_gt, Fin.sum_univ_three, skewE_apply,
      fin3StrictUpperEquiv]
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_self, Fin.sum_univ_three, skewE_apply]
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_lt, Fin.sum_univ_three, skewE_apply,
      fin3StrictUpperEquiv]
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_gt, Fin.sum_univ_three, skewE_apply,
      fin3StrictUpperEquiv]
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_gt, Fin.sum_univ_three, skewE_apply,
      fin3StrictUpperEquiv]
  · simp [Matrix.skewSymmStrictUpperLinearEquiv_symm_apply_self, Fin.sum_univ_three, skewE_apply]

/-- Unapplied definitional unfolding of `skewEquiv3`. -/
theorem skewEquiv3_def :
    (skewEquiv3 : (Fin 3 → ℝ) → Matrix.skewSymmSubmodule (Fin 3) ℝ) =
      fun v ↦
        ⟨∑ k : Fin 3, v k • skewE k,
          Submodule.sum_mem _ fun k _ ↦
            Submodule.smul_mem _ _
              (Matrix.mem_skewSymmSubmodule_iff.mpr (skewE_isSkewSymm k).transpose_eq)⟩ := by
  funext v
  exact Subtype.ext (skewEquiv3_apply v)

/-- Pointwise inverse formula for `skewEquiv3`. -/
@[simp]
theorem skewEquiv3_symm_apply (A : Matrix.skewSymmSubmodule (Fin 3) ℝ) (k : Fin 3) :
    skewEquiv3.symm A k = scaledFrobInner (skewE k) A.1 := by
  have hskew : A.1ᵀ = -A.1 := Matrix.mem_skewSymmSubmodule_iff.mp A.2
  have hskew_ij : ∀ i j : Fin 3, A.1 i j = -A.1 j i := fun i j ↦ by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hskew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  change Matrix.skewSymmStrictUpperLinearEquiv (Fin 3) (by norm_num : IsUnit (2 : ℝ)) A
      (fin3StrictUpperEquiv k) = scaledFrobInner (skewE k) A.1
  rw [Matrix.skewSymmStrictUpperLinearEquiv_apply]
  fin_cases k <;>
    simp [fin3StrictUpperEquiv, scaledFrobInner_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_three, skewE_apply, hskew_ij 1 0, hskew_ij 2 0,
      hskew_ij 2 1] <;>
    ring

/-- `skewEquiv3` sends the `k`-th standard unit vector to `skewE k`. -/
theorem skewEquiv3_single_one (k : Fin 3) :
    (skewEquiv3 (Pi.single k (1 : ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) = skewE k := by
  rw [skewEquiv3_apply]
  fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [skewE_apply, Fin.sum_univ_three]

/-- `skewEquiv3` is an isometry from the standard dot product on `Fin 3 → ℝ` to
`scaledFrobInner`. -/
theorem scaledFrobInner_skewEquiv3 (u v : Fin 3 → ℝ) :
    scaledFrobInner (skewEquiv3 u).1 (skewEquiv3 v).1 = u ⬝ᵥ v := by
  rw [skewEquiv3_apply, skewEquiv3_apply, scaledFrobInner_sum_left]
  simp_rw [scaledFrobInner_sum_right, scaledFrobInner_smul_left, scaledFrobInner_smul_right,
    skewE_scaledFrobInner]
  simp [dotProduct]

/-- Packing map extracting the six upper-triangular entries of a $3\times 3$ matrix. -/
def packSymm3 : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun A := ![A 0 0, A 0 1, A 0 2, A 1 1, A 1 2, A 2 2]
  map_add' A B := by
    ext k
    fin_cases k <;> rfl
  map_smul' c A := by
    ext k
    fin_cases k <;> rfl

/-- Unapplied definitional unfolding of `packSymm3`. -/
theorem packSymm3_def :
    (packSymm3 : Matrix (Fin 3) (Fin 3) ℝ → Fin 6 → ℝ) =
      fun A ↦ ![A 0 0, A 0 1, A 0 2, A 1 1, A 1 2, A 2 2] := by
  rfl

/-- Pointwise formula for `packSymm3`. -/
@[simp]
theorem packSymm3_apply (A : Matrix (Fin 3) (Fin 3) ℝ) :
    packSymm3 A = ![A 0 0, A 0 1, A 0 2, A 1 1, A 1 2, A 2 2] := by
  rfl

/-- Unpacking map reconstructing a symmetric $3\times 3$ matrix from a 6-vector. -/
def unpackSymm3 : (Fin 6 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun w := !![w 0, w 1, w 2; w 1, w 3, w 4; w 2, w 4, w 5]
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_smul' c w := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- Unapplied definitional unfolding of `unpackSymm3`. -/
theorem unpackSymm3_def :
    (unpackSymm3 : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) =
      fun w ↦ !![w 0, w 1, w 2; w 1, w 3, w 4; w 2, w 4, w 5] := by
  rfl

/-- Pointwise formula for `unpackSymm3`. -/
@[simp]
theorem unpackSymm3_apply (w : Fin 6 → ℝ) :
    unpackSymm3 w = !![w 0, w 1, w 2; w 1, w 3, w 4; w 2, w 4, w 5] := by
  rfl

/-- Every matrix reconstructed by `unpackSymm3` is symmetric. -/
theorem unpackSymm3_isSymm (w : Fin 6 → ℝ) : (unpackSymm3 w).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unpackSymm3_apply]

/-- `unpackSymm3 (packSymm3 A) = A` for symmetric $3\times 3$ matrices. -/
theorem unpackSymm3_packSymm3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    unpackSymm3 (packSymm3 A) = A := by
  have h10 : A 1 0 = A 0 1 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hA.eq
  have h20 : A 2 0 = A 0 2 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2) hA.eq
  have h21 : A 2 1 = A 1 2 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 2) hA.eq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unpackSymm3_apply, packSymm3_apply, h10, h20, h21]

/-- `packSymm3 (unpackSymm3 w) = w` for all `w : Fin 6 → ℝ`. -/
theorem packSymm3_unpackSymm3 (w : Fin 6 → ℝ) : packSymm3 (unpackSymm3 w) = w := by
  ext k
  fin_cases k <;> simp [packSymm3_apply, unpackSymm3_apply]

/-- Linear equivalence identifying `Matrix.symmSubmodule (Fin 3) ℝ` with `Fin 6 → ℝ` via
`Matrix.symmUpperLinearEquiv` (`MazurTangent`). -/
noncomputable def symmEquiv6 : Matrix.symmSubmodule (Fin 3) ℝ ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  (Matrix.symmUpperLinearEquiv (Fin 3) ℝ).trans (LinearEquiv.funCongrLeft ℝ ℝ fin3UpperEquiv)

/-- Pointwise formula for `symmEquiv6`. -/
@[simp]
theorem symmEquiv6_apply (A : Matrix.symmSubmodule (Fin 3) ℝ) : symmEquiv6 A = packSymm3 A.1 := by
  ext k
  change Matrix.symmUpperLinearEquiv (Fin 3) ℝ A (fin3UpperEquiv k) = packSymm3 A.1 k
  rw [Matrix.symmUpperLinearEquiv_apply]
  fin_cases k <;> rfl

/-- Unapplied definitional unfolding of `symmEquiv6`. -/
theorem symmEquiv6_def :
    (symmEquiv6 : Matrix.symmSubmodule (Fin 3) ℝ → Fin 6 → ℝ) = fun A ↦ packSymm3 A.1 :=
  funext symmEquiv6_apply

/-- Matrix-level inverse formula for `symmEquiv6`. -/
@[simp]
theorem symmEquiv6_symm_apply (w : Fin 6 → ℝ) :
    (symmEquiv6.symm w : Matrix (Fin 3) (Fin 3) ℝ) = unpackSymm3 w := by
  ext i j
  change ((Matrix.symmUpperLinearEquiv (Fin 3) ℝ).symm
      (fun p ↦ w (fin3UpperEquiv.symm p)) : Matrix (Fin 3) (Fin 3) ℝ) i j =
    unpackSymm3 w i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.symmUpperLinearEquiv_symm_apply_le, Matrix.symmUpperLinearEquiv_symm_apply_ge,
      fin3UpperEquiv, unpackSymm3_apply]

/-- For symmetric `Ψ` and `B`, even powers `(adOp Ψ ^ (2 * k)) B` remain symmetric. -/
theorem adOp_even_pow_mem_isSymm {n : Type*} [Fintype n]
    {Ψ B : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (k : ℕ) (hB : B.IsSymm) :
    ((adOp Ψ ^ (2 * k)) B).IsSymm := by
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, mul_apply_eq_comp]
    exact adOp_sq_mem_isSymm hΨ ih

/-- Restriction of `(adOp Ψ) ^ (2 * k)` to `Matrix.symmSubmodule (Fin 3) ℝ`. -/
noncomputable def adOpSymmRestricted {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) (k : ℕ) :
    Matrix.symmSubmodule (Fin 3) ℝ →ₗ[ℝ] Matrix.symmSubmodule (Fin 3) ℝ where
  toFun B :=
    ⟨(adOp Ψ ^ (2 * k)) B.1,
      Matrix.mem_symmSubmodule_iff.mpr
        (adOp_even_pow_mem_isSymm hΨ k (Matrix.mem_symmSubmodule_iff.mp B.2))⟩
  map_add' A B := Subtype.ext (map_add (adOp Ψ ^ (2 * k)) A.1 B.1)
  map_smul' c A := Subtype.ext (map_smul (adOp Ψ ^ (2 * k)) c A.1)

/-- Unapplied definitional unfolding of `adOpSymmRestricted`. -/
theorem adOpSymmRestricted_def {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) (k : ℕ) :
    (adOpSymmRestricted hΨ k :
        Matrix.symmSubmodule (Fin 3) ℝ → Matrix.symmSubmodule (Fin 3) ℝ) =
      fun B ↦
        ⟨(adOp Ψ ^ (2 * k)) B.1,
          Matrix.mem_symmSubmodule_iff.mpr
            (adOp_even_pow_mem_isSymm hΨ k (Matrix.mem_symmSubmodule_iff.mp B.2))⟩ := by
  rfl

/-- Matrix-level action of `adOpSymmRestricted`. -/
@[simp]
theorem adOpSymmRestricted_apply {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) (k : ℕ)
    (B : Matrix.symmSubmodule (Fin 3) ℝ) :
    (adOpSymmRestricted hΨ k B : Matrix (Fin 3) (Fin 3) ℝ) = (adOp Ψ ^ (2 * k)) B.1 := by
  rfl

private noncomputable def adOpSkewToSymm {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) :
    Matrix.skewSymmSubmodule (Fin 3) ℝ →ₗ[ℝ] Matrix.symmSubmodule (Fin 3) ℝ where
  toFun A :=
    ⟨adOp Ψ A.1, Matrix.mem_symmSubmodule_iff.mpr (adOp_mem_isSymm_of_isSkewSymm hΨ
      ((Matrix.isSkewSymm_def _).mpr (Matrix.mem_skewSymmSubmodule_iff.mp A.2)))⟩
  map_add' A B := Subtype.ext (map_add (adOp Ψ) A.1 B.1)
  map_smul' c A := Subtype.ext (map_smul (adOp Ψ) c A.1)

private theorem rank_adOpSkewToSymm_le_three {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) :
    Module.finrank ℝ (LinearMap.range (adOpSkewToSymm hΨ)) ≤ 3 := by
  calc
    Module.finrank ℝ (LinearMap.range (adOpSkewToSymm hΨ))
        ≤ Module.finrank ℝ (Matrix.skewSymmSubmodule (Fin 3) ℝ) := LinearMap.finrank_range_le _
    _ = 3 := by
        simpa using Matrix.finrank_skewSymmSubmodule_fin (A := ℝ) 3 (by norm_num : IsUnit (2 : ℝ))

/-- Rank-3 bound: for `k ≥ 1`, the restriction of `(adOp Ψ) ^ (2 * k)` to symmetric
$3\times 3$ matrices has rank at most $3$. -/
theorem rank_adOpSymmRestricted_le_three {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm)
    {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (LinearMap.range (adOpSymmRestricted hΨ k)) ≤ 3 := by
  have hsub :
      LinearMap.range (adOpSymmRestricted hΨ k) ≤ LinearMap.range (adOpSkewToSymm hΨ) := by
    rintro _ ⟨B, rfl⟩
    have hpow : 2 * k = 1 + (1 + 2 * (k - 1)) := by omega
    have hsym : ((adOp Ψ ^ (2 * (k - 1))) B.1).IsSymm :=
      adOp_even_pow_mem_isSymm hΨ (k - 1) (Matrix.mem_symmSubmodule_iff.mp B.2)
    have hskew : (adOp Ψ ((adOp Ψ ^ (2 * (k - 1))) B.1)).IsSkewSymm :=
      adOp_mem_skewSymm_of_isSymm hΨ hsym
    refine ⟨⟨adOp Ψ ((adOp Ψ ^ (2 * (k - 1))) B.1),
      Matrix.mem_skewSymmSubmodule_iff.mpr hskew.transpose_eq⟩, ?_⟩
    ext r c
    change (adOp Ψ (adOp Ψ ((adOp Ψ ^ (2 * (k - 1))) B.1))) r c =
      ((adOp Ψ ^ (2 * k)) B.1) r c
    rw [hpow, pow_add, pow_add, pow_one, mul_apply_eq_comp, mul_apply_eq_comp]
  exact (Submodule.finrank_mono hsub).trans (rank_adOpSkewToSymm_le_three hΨ)

/-- Restriction of `B ↦ fOpAd Ψ hΨ B - B` to `Matrix.symmSubmodule (Fin 3) ℝ`. -/
noncomputable def fOpAdSubOneSymm {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) :
    Matrix.symmSubmodule (Fin 3) ℝ →ₗ[ℝ] Matrix.symmSubmodule (Fin 3) ℝ where
  toFun B :=
    ⟨fOpAd Ψ hΨ B.1 - B.1,
      Submodule.sub_mem _
        (Matrix.mem_symmSubmodule_iff.mpr
          (fOpAd_isSymm_of_isSymm hΨ (Matrix.mem_symmSubmodule_iff.mp B.2)))
        B.2⟩
  map_add' A B := by
    ext r c
    simp [map_add]
    ring
  map_smul' c A := by
    ext r c
    simp [map_smul, smul_sub]

/-- Unapplied definitional unfolding of `fOpAdSubOneSymm`. -/
theorem fOpAdSubOneSymm_def {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) :
    (fOpAdSubOneSymm hΨ : Matrix.symmSubmodule (Fin 3) ℝ → Matrix.symmSubmodule (Fin 3) ℝ) =
      fun B ↦
        ⟨fOpAd Ψ hΨ B.1 - B.1,
          Submodule.sub_mem _
            (Matrix.mem_symmSubmodule_iff.mpr
              (fOpAd_isSymm_of_isSymm hΨ (Matrix.mem_symmSubmodule_iff.mp B.2)))
            B.2⟩ := by
  rfl

/-- Matrix-level action of `fOpAdSubOneSymm`. -/
@[simp]
theorem fOpAdSubOneSymm_apply {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm)
    (B : Matrix.symmSubmodule (Fin 3) ℝ) :
    (fOpAdSubOneSymm hΨ B : Matrix (Fin 3) (Fin 3) ℝ) = fOpAd Ψ hΨ B.1 - B.1 := by
  rfl

/-- Rank-3 bound: `fOpAd Ψ hΨ - 1` restricted to symmetric $3\times 3$ matrices has rank
at most $3$. -/
theorem rank_fOpAdSubOneSymm_le_three {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) :
    Module.finrank ℝ (LinearMap.range (fOpAdSubOneSymm hΨ)) ≤ 3 := by
  have hsub : LinearMap.range (fOpAdSubOneSymm hΨ) ≤ LinearMap.range (adOpSkewToSymm hΨ) := by
    rintro _ ⟨B, rfl⟩
    have hskew1 : (adOp Ψ B.1).IsSkewSymm :=
      adOp_mem_skewSymm_of_isSymm hΨ (Matrix.mem_symmSubmodule_iff.mp B.2)
    have hskew2 : ((1 / 4 : ℝ) • hOpAd2 Ψ hΨ (adOp Ψ B.1)).IsSkewSymm :=
      (hOpAd2_isSkewSymm_of_isSkewSymm hΨ hskew1).smul
    refine ⟨⟨(1 / 4 : ℝ) • hOpAd2 Ψ hΨ (adOp Ψ B.1),
      Matrix.mem_skewSymmSubmodule_iff.mpr hskew2.transpose_eq⟩, ?_⟩
    ext r c
    change (adOp Ψ ((1 / 4 : ℝ) • hOpAd2 Ψ hΨ (adOp Ψ B.1))) r c =
      (fOpAd Ψ hΨ B.1 - B.1) r c
    rw [map_smul, fOpAd_eq_add_quarter_ad_hOpAd2_ad Ψ hΨ B.1, add_sub_cancel_left]
  exact (Submodule.finrank_mono hsub).trans (rank_adOpSkewToSymm_le_three hΨ)

end BasisAndRank

/-! ### 2. Explicit 3D Vector and Matrix Representations -/

section ExplicitRepresentations

/-- Explicit 3-vector representation $\mathbf{v}$ of $\mathrm{ad}\,\mathbf{\Psi}\,\epsilon$. -/
def vecV3 (Ψ eps : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![-eps 0 0 * Ψ 0 1 + eps 0 1 * Ψ 0 0 - eps 0 1 * Ψ 1 1 - eps 0 2 * Ψ 1 2 +
      eps 1 1 * Ψ 0 1 + eps 1 2 * Ψ 0 2,
    -eps 0 0 * Ψ 0 2 - eps 0 1 * Ψ 1 2 + eps 0 2 * Ψ 0 0 - eps 0 2 * Ψ 2 2 +
      eps 1 2 * Ψ 0 1 + eps 2 2 * Ψ 0 2,
    -eps 0 1 * Ψ 0 2 + eps 0 2 * Ψ 0 1 - eps 1 1 * Ψ 1 2 + eps 1 2 * Ψ 1 1 -
      eps 1 2 * Ψ 2 2 + eps 2 2 * Ψ 1 2]

/-- Unapplied definitional unfolding of `vecV3`. -/
theorem vecV3_def :
    vecV3 = fun Ψ eps : Matrix (Fin 3) (Fin 3) ℝ ↦
      ![-eps 0 0 * Ψ 0 1 + eps 0 1 * Ψ 0 0 - eps 0 1 * Ψ 1 1 - eps 0 2 * Ψ 1 2 +
          eps 1 1 * Ψ 0 1 + eps 1 2 * Ψ 0 2,
        -eps 0 0 * Ψ 0 2 - eps 0 1 * Ψ 1 2 + eps 0 2 * Ψ 0 0 - eps 0 2 * Ψ 2 2 +
          eps 1 2 * Ψ 0 1 + eps 2 2 * Ψ 0 2,
        -eps 0 1 * Ψ 0 2 + eps 0 2 * Ψ 0 1 - eps 1 1 * Ψ 1 2 + eps 1 2 * Ψ 1 1 -
          eps 1 2 * Ψ 2 2 + eps 2 2 * Ψ 1 2] := by
  rfl

/-- Pointwise formula for `vecV3`. -/
@[simp]
theorem vecV3_apply (Ψ eps : Matrix (Fin 3) (Fin 3) ℝ) :
    vecV3 Ψ eps =
      ![-eps 0 0 * Ψ 0 1 + eps 0 1 * Ψ 0 0 - eps 0 1 * Ψ 1 1 - eps 0 2 * Ψ 1 2 +
          eps 1 1 * Ψ 0 1 + eps 1 2 * Ψ 0 2,
        -eps 0 0 * Ψ 0 2 - eps 0 1 * Ψ 1 2 + eps 0 2 * Ψ 0 0 - eps 0 2 * Ψ 2 2 +
          eps 1 2 * Ψ 0 1 + eps 2 2 * Ψ 0 2,
        -eps 0 1 * Ψ 0 2 + eps 0 2 * Ψ 0 1 - eps 1 1 * Ψ 1 2 + eps 1 2 * Ψ 1 1 -
          eps 1 2 * Ψ 2 2 + eps 2 2 * Ψ 1 2] := by
  rfl

private theorem symm3_entries {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    M 1 0 = M 0 1 ∧ M 2 0 = M 0 2 ∧ M 2 1 = M 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg (fun N : Matrix (Fin 3) (Fin 3) ℝ ↦ N 0 1) hM.eq
  · simpa using congrArg (fun N : Matrix (Fin 3) (Fin 3) ℝ ↦ N 0 2) hM.eq
  · simpa using congrArg (fun N : Matrix (Fin 3) (Fin 3) ℝ ↦ N 1 2) hM.eq

/-- Each entry `vecV3 Ψ eps i` equals `scaledFrobInner (skewE i) (adOp Ψ eps)` for symmetric
`Ψ` and `eps`. -/
theorem vecV3_eq_scaledFrobInner {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hΨ : Ψ.IsSymm) (heps : eps.IsSymm) (i : Fin 3) :
    vecV3 Ψ eps i = scaledFrobInner (skewE i) (adOp Ψ eps) := by
  obtain ⟨hΨ10, hΨ20, hΨ21⟩ := symm3_entries hΨ
  obtain ⟨he10, he20, he21⟩ := symm3_entries heps
  fin_cases i <;>
    simp [vecV3_apply, scaledFrobInner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      adOp_apply, Fin.sum_univ_three, skewE_apply, hΨ10, hΨ20, hΨ21, he10, he20, he21] <;> ring

/-- Reconstruction of `adOp Ψ eps` from `vecV3 Ψ eps` via `skewEquiv3`. -/
theorem skewEquiv3_vecV3 {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hΨ : Ψ.IsSymm) (heps : eps.IsSymm) :
    (skewEquiv3 (vecV3 Ψ eps) : Matrix (Fin 3) (Fin 3) ℝ) = adOp Ψ eps := by
  let A : Matrix.skewSymmSubmodule (Fin 3) ℝ :=
    ⟨adOp Ψ eps,
      Matrix.mem_skewSymmSubmodule_iff.mpr (adOp_mem_skewSymm_of_isSymm hΨ heps).transpose_eq⟩
  have hv : vecV3 Ψ eps = skewEquiv3.symm A := by
    ext i
    rw [skewEquiv3_symm_apply]
    exact vecV3_eq_scaledFrobInner hΨ heps i
  change (skewEquiv3 (vecV3 Ψ eps) : Matrix (Fin 3) (Fin 3) ℝ) = A.1
  rw [hv, skewEquiv3.apply_symm_apply]

/-- Explicit $3\times 3$ matrix representation $\mathbf{X}$ of $\mathrm{ad}^2\mathbf{\Psi}$ on
skew-symmetric $3\times 3$ matrices. -/
def matX3 (Ψ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Ψ 0 0 ^ 2 - 2 * Ψ 0 0 * Ψ 1 1 + 4 * Ψ 0 1 ^ 2 + Ψ 0 2 ^ 2 + Ψ 1 1 ^ 2 + Ψ 1 2 ^ 2,
      -2 * Ψ 0 0 * Ψ 1 2 + 3 * Ψ 0 1 * Ψ 0 2 + Ψ 1 1 * Ψ 1 2 + Ψ 1 2 * Ψ 2 2,
      -Ψ 0 0 * Ψ 0 2 - 3 * Ψ 0 1 * Ψ 1 2 + 2 * Ψ 0 2 * Ψ 1 1 - Ψ 0 2 * Ψ 2 2;
     -2 * Ψ 0 0 * Ψ 1 2 + 3 * Ψ 0 1 * Ψ 0 2 + Ψ 1 1 * Ψ 1 2 + Ψ 1 2 * Ψ 2 2,
      Ψ 0 0 ^ 2 - 2 * Ψ 0 0 * Ψ 2 2 + Ψ 0 1 ^ 2 + 4 * Ψ 0 2 ^ 2 + Ψ 1 2 ^ 2 + Ψ 2 2 ^ 2,
      Ψ 0 0 * Ψ 0 1 + Ψ 0 1 * Ψ 1 1 - 2 * Ψ 0 1 * Ψ 2 2 + 3 * Ψ 0 2 * Ψ 1 2;
     -Ψ 0 0 * Ψ 0 2 - 3 * Ψ 0 1 * Ψ 1 2 + 2 * Ψ 0 2 * Ψ 1 1 - Ψ 0 2 * Ψ 2 2,
      Ψ 0 0 * Ψ 0 1 + Ψ 0 1 * Ψ 1 1 - 2 * Ψ 0 1 * Ψ 2 2 + 3 * Ψ 0 2 * Ψ 1 2,
      Ψ 0 1 ^ 2 + Ψ 0 2 ^ 2 + Ψ 1 1 ^ 2 - 2 * Ψ 1 1 * Ψ 2 2 + 4 * Ψ 1 2 ^ 2 + Ψ 2 2 ^ 2]

/-- Unapplied definitional unfolding of `matX3`. -/
theorem matX3_def :
    matX3 = fun Ψ : Matrix (Fin 3) (Fin 3) ℝ ↦
      !![Ψ 0 0 ^ 2 - 2 * Ψ 0 0 * Ψ 1 1 + 4 * Ψ 0 1 ^ 2 + Ψ 0 2 ^ 2 + Ψ 1 1 ^ 2 + Ψ 1 2 ^ 2,
          -2 * Ψ 0 0 * Ψ 1 2 + 3 * Ψ 0 1 * Ψ 0 2 + Ψ 1 1 * Ψ 1 2 + Ψ 1 2 * Ψ 2 2,
          -Ψ 0 0 * Ψ 0 2 - 3 * Ψ 0 1 * Ψ 1 2 + 2 * Ψ 0 2 * Ψ 1 1 - Ψ 0 2 * Ψ 2 2;
         -2 * Ψ 0 0 * Ψ 1 2 + 3 * Ψ 0 1 * Ψ 0 2 + Ψ 1 1 * Ψ 1 2 + Ψ 1 2 * Ψ 2 2,
          Ψ 0 0 ^ 2 - 2 * Ψ 0 0 * Ψ 2 2 + Ψ 0 1 ^ 2 + 4 * Ψ 0 2 ^ 2 + Ψ 1 2 ^ 2 + Ψ 2 2 ^ 2,
          Ψ 0 0 * Ψ 0 1 + Ψ 0 1 * Ψ 1 1 - 2 * Ψ 0 1 * Ψ 2 2 + 3 * Ψ 0 2 * Ψ 1 2;
         -Ψ 0 0 * Ψ 0 2 - 3 * Ψ 0 1 * Ψ 1 2 + 2 * Ψ 0 2 * Ψ 1 1 - Ψ 0 2 * Ψ 2 2,
          Ψ 0 0 * Ψ 0 1 + Ψ 0 1 * Ψ 1 1 - 2 * Ψ 0 1 * Ψ 2 2 + 3 * Ψ 0 2 * Ψ 1 2,
          Ψ 0 1 ^ 2 + Ψ 0 2 ^ 2 + Ψ 1 1 ^ 2 - 2 * Ψ 1 1 * Ψ 2 2 + 4 * Ψ 1 2 ^ 2 + Ψ 2 2 ^ 2] := by
  rfl

/-- Pointwise formula for `matX3`. -/
@[simp]
theorem matX3_apply (Ψ : Matrix (Fin 3) (Fin 3) ℝ) :
    matX3 Ψ =
      !![Ψ 0 0 ^ 2 - 2 * Ψ 0 0 * Ψ 1 1 + 4 * Ψ 0 1 ^ 2 + Ψ 0 2 ^ 2 + Ψ 1 1 ^ 2 + Ψ 1 2 ^ 2,
          -2 * Ψ 0 0 * Ψ 1 2 + 3 * Ψ 0 1 * Ψ 0 2 + Ψ 1 1 * Ψ 1 2 + Ψ 1 2 * Ψ 2 2,
          -Ψ 0 0 * Ψ 0 2 - 3 * Ψ 0 1 * Ψ 1 2 + 2 * Ψ 0 2 * Ψ 1 1 - Ψ 0 2 * Ψ 2 2;
         -2 * Ψ 0 0 * Ψ 1 2 + 3 * Ψ 0 1 * Ψ 0 2 + Ψ 1 1 * Ψ 1 2 + Ψ 1 2 * Ψ 2 2,
          Ψ 0 0 ^ 2 - 2 * Ψ 0 0 * Ψ 2 2 + Ψ 0 1 ^ 2 + 4 * Ψ 0 2 ^ 2 + Ψ 1 2 ^ 2 + Ψ 2 2 ^ 2,
          Ψ 0 0 * Ψ 0 1 + Ψ 0 1 * Ψ 1 1 - 2 * Ψ 0 1 * Ψ 2 2 + 3 * Ψ 0 2 * Ψ 1 2;
         -Ψ 0 0 * Ψ 0 2 - 3 * Ψ 0 1 * Ψ 1 2 + 2 * Ψ 0 2 * Ψ 1 1 - Ψ 0 2 * Ψ 2 2,
          Ψ 0 0 * Ψ 0 1 + Ψ 0 1 * Ψ 1 1 - 2 * Ψ 0 1 * Ψ 2 2 + 3 * Ψ 0 2 * Ψ 1 2,
          Ψ 0 1 ^ 2 + Ψ 0 2 ^ 2 + Ψ 1 1 ^ 2 - 2 * Ψ 1 1 * Ψ 2 2 + 4 * Ψ 1 2 ^ 2 + Ψ 2 2 ^ 2] := by
  rfl

/-- `matX3 Ψ` is always a symmetric $3\times 3$ matrix. -/
theorem matX3_isSymm (Ψ : Matrix (Fin 3) (Fin 3) ℝ) : (matX3 Ψ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX3_apply]

/-- For symmetric `Ψ`, `matX3 Ψ i j` equals
`scaledFrobInner (skewE i) ((adOp Ψ ^ 2) (skewE j))`. -/
theorem matX3_eq_scaledFrobInner {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) (i j : Fin 3) :
    matX3 Ψ i j = scaledFrobInner (skewE i) ((adOp Ψ ^ 2) (skewE j)) := by
  obtain ⟨hΨ10, hΨ20, hΨ21⟩ := symm3_entries hΨ
  fin_cases i <;> fin_cases j <;>
    simp [matX3_apply, scaledFrobInner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, sq, Fin.sum_univ_three, skewE_apply,
      hΨ10, hΨ20, hΨ21] <;> ring

/-- Quadratic form identity `v ⬝ᵥ (matX3 Ψ *ᵥ v) = ‖adOp Ψ (skewEquiv3 v)‖_{sF}^2`. -/
theorem dotProduct_matX3_mulVec {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (matX3 Ψ *ᵥ v) =
      scaledFrobInner (adOp Ψ (skewEquiv3 v).1) (adOp Ψ (skewEquiv3 v).1) := by
  have hsum : (skewEquiv3 v : Matrix (Fin 3) (Fin 3) ℝ) = ∑ j : Fin 3, v j • skewE j :=
    skewEquiv3_apply v
  have had : adOp Ψ (skewEquiv3 v).1 = ∑ j : Fin 3, v j • adOp Ψ (skewE j) := by
    rw [hsum, map_sum]
    simp_rw [map_smul]
  have hsq : ∀ i j : Fin 3,
      scaledFrobInner (adOp Ψ (skewE i)) (adOp Ψ (skewE j)) = matX3 Ψ i j := fun i j ↦ by
    rw [matX3_eq_scaledFrobInner hΨ i j, sq, mul_apply_eq_comp]
    exact (adOp_scaledFrobInner_selfAdjoint hΨ (skewE i) (adOp Ψ (skewE j))).symm
  rw [had, scaledFrobInner_sum_left]
  simp_rw [scaledFrobInner_sum_right, scaledFrobInner_smul_left, scaledFrobInner_smul_right, hsq]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For symmetric `Ψ`, `matX3 Ψ` is positive semidefinite. -/
theorem matX3_posSemidef {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) :
    (matX3 Ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (matX3_isSymm Ψ)) fun v ↦ ?_
  rw [star_trivial, dotProduct_matX3_mulVec hΨ v, scaledFrobInner_eq_half_frobInner]
  exact mul_nonneg (by norm_num) (real_inner_self_nonneg (x := adOp Ψ (skewEquiv3 v).1))

/-- For symmetric `Ψ`, `(1 / 4 : ℝ) • matX3 Ψ` is positive semidefinite. -/
theorem matX3_quarter_posSemidef {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) :
    ((1 / 4 : ℝ) • matX3 Ψ).PosSemidef :=
  (matX3_posSemidef hΨ).smul (by norm_num)

/-- Explicit $6\times 3$ matrix representation $\mathbf{Y}$ of $\mathrm{ad}\,\mathbf{\Psi}$ from
skew-symmetric $3\times 3$ matrices to symmetric $3\times 3$ matrices. -/
def matY63 (Ψ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  !![-2 * Ψ 0 1, -2 * Ψ 0 2, 0;
     Ψ 0 0 - Ψ 1 1, -Ψ 1 2, -Ψ 0 2;
     -Ψ 1 2, Ψ 0 0 - Ψ 2 2, Ψ 0 1;
     2 * Ψ 0 1, 0, -2 * Ψ 1 2;
     Ψ 0 2, Ψ 0 1, Ψ 1 1 - Ψ 2 2;
     0, 2 * Ψ 0 2, 2 * Ψ 1 2]

/-- Unapplied definitional unfolding of `matY63`. -/
theorem matY63_def :
    matY63 = fun Ψ : Matrix (Fin 3) (Fin 3) ℝ ↦
      !![-2 * Ψ 0 1, -2 * Ψ 0 2, 0;
         Ψ 0 0 - Ψ 1 1, -Ψ 1 2, -Ψ 0 2;
         -Ψ 1 2, Ψ 0 0 - Ψ 2 2, Ψ 0 1;
         2 * Ψ 0 1, 0, -2 * Ψ 1 2;
         Ψ 0 2, Ψ 0 1, Ψ 1 1 - Ψ 2 2;
         0, 2 * Ψ 0 2, 2 * Ψ 1 2] := by
  rfl

/-- Pointwise formula for `matY63`. -/
@[simp]
theorem matY63_apply (Ψ : Matrix (Fin 3) (Fin 3) ℝ) :
    matY63 Ψ =
      !![-2 * Ψ 0 1, -2 * Ψ 0 2, 0;
         Ψ 0 0 - Ψ 1 1, -Ψ 1 2, -Ψ 0 2;
         -Ψ 1 2, Ψ 0 0 - Ψ 2 2, Ψ 0 1;
         2 * Ψ 0 1, 0, -2 * Ψ 1 2;
         Ψ 0 2, Ψ 0 1, Ψ 1 1 - Ψ 2 2;
         0, 2 * Ψ 0 2, 2 * Ψ 1 2] := by
  rfl

/-- Matrix-vector product `matY63 Ψ *ᵥ v` equals `packSymm3 (adOp Ψ (skewEquiv3 v))` for
symmetric `Ψ`. -/
theorem matY63_mulVec {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) (v : Fin 3 → ℝ) :
    matY63 Ψ *ᵥ v = packSymm3 (adOp Ψ (skewEquiv3 v : Matrix (Fin 3) (Fin 3) ℝ)) := by
  obtain ⟨hΨ10, hΨ20, hΨ21⟩ := symm3_entries hΨ
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three, matY63_apply,
      packSymm3_apply, adOp_apply, Matrix.mul_apply, skewEquiv3_apply, skewE_apply,
      hΨ10, hΨ20, hΨ21] <;> ring

end ExplicitRepresentations

/-! ### 3. Functional Calculus Intertwining and Algorithm Exactness -/

section AlgorithmExactness

/-- General bridge between `LinearMap.IsSymmetric.cfc` on `EuclideanSpace ℝ m` and
`Matrix.cfc` multiplication for any finite real symmetric matrix. -/
theorem toEuclideanLin_cfc_eq_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsSymm) (phi : ℝ → ℝ) (v : m → ℝ) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hM)).cfc phi (WithLp.toLp 2 v) =
      WithLp.toLp 2 ((cfc phi M) *ᵥ v) := by
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hcfc := hH.toEuclideanLin_cfc phi
  have h := congrArg (fun L : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m ↦ L (WithLp.toLp 2 v))
    hcfc
  rw [Matrix.toLpLin_apply] at h
  exact h.symm

/-- Linear embedding of `EuclideanSpace ℝ (Fin 3)` into `EuclideanSpace ℝ (Fin 3 × Fin 3)`
via `skewEquiv3` and `frobEquiv (Fin 3)`. -/
noncomputable def skewFrobEmbed :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) where
  toFun v := frobEquiv (Fin 3) (skewEquiv3 v.ofLp).1
  map_add' u v := by
    simp [WithLp.ofLp_add]
  map_smul' c v := by
    simp [WithLp.ofLp_smul]

/-- Unapplied definitional unfolding of `skewFrobEmbed`. -/
theorem skewFrobEmbed_def :
    (skewFrobEmbed : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3 × Fin 3)) =
      fun v ↦ frobEquiv (Fin 3) (skewEquiv3 v.ofLp).1 := by
  rfl

/-- Pointwise formula for `skewFrobEmbed`. -/
@[simp]
theorem skewFrobEmbed_apply (v : EuclideanSpace ℝ (Fin 3)) :
    skewFrobEmbed v = frobEquiv (Fin 3) (skewEquiv3 v.ofLp).1 := by
  rfl

/-- Compatibility `skewEquiv3 (matX3 Ψ *ᵥ v) = (adOp Ψ ^ 2) (skewEquiv3 v)` for symmetric `Ψ`. -/
theorem skewEquiv3_matX3_mulVec {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm)
    (v : Fin 3 → ℝ) :
    (skewEquiv3 (matX3 Ψ *ᵥ v) : Matrix (Fin 3) (Fin 3) ℝ) =
      (adOp Ψ ^ 2) (skewEquiv3 v).1 := by
  let B : Matrix.skewSymmSubmodule (Fin 3) ℝ :=
    ⟨(adOp Ψ ^ 2) (skewEquiv3 v).1,
      Matrix.mem_skewSymmSubmodule_iff.mpr
        (adOp_sq_mem_isSkewSymm hΨ
          ((Matrix.isSkewSymm_def _).mpr
            (Matrix.mem_skewSymmSubmodule_iff.mp (skewEquiv3 v).2))).transpose_eq⟩
  have hvec : matX3 Ψ *ᵥ v = skewEquiv3.symm B := by
    ext i
    rw [skewEquiv3_symm_apply]
    change (matX3 Ψ *ᵥ v) i = scaledFrobInner (skewE i) ((adOp Ψ ^ 2) (skewEquiv3 v).1)
    have hsum : (skewEquiv3 v : Matrix (Fin 3) (Fin 3) ℝ) = ∑ j : Fin 3, v j • skewE j :=
      skewEquiv3_apply v
    rw [hsum, map_sum]
    simp_rw [map_smul, scaledFrobInner_sum_right, scaledFrobInner_smul_right,
      ← matX3_eq_scaledFrobInner hΨ i]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  change (skewEquiv3 (matX3 Ψ *ᵥ v) : Matrix (Fin 3) (Fin 3) ℝ) = B.1
  rw [hvec, skewEquiv3.apply_symm_apply]

/-- Intertwining between `(1 / 4 : ℝ) • matX3 Ψ` and `(1 / 4 : ℝ) • (adOpE Ψ ^ 2)` via
`skewFrobEmbed`. -/
theorem skewFrobEmbed_comp_quarter_matX3 {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) :
    skewFrobEmbed ∘ₗ Matrix.toEuclideanLin ((1 / 4 : ℝ) • matX3 Ψ) =
      ((1 / 4 : ℝ) • (adOpE Ψ ^ 2)) ∘ₗ skewFrobEmbed := by
  ext v p
  simp only [LinearMap.comp_apply, skewFrobEmbed_apply, Matrix.toLpLin_apply,
    LinearMap.smul_apply, sq, mul_apply_eq_comp, adOpE_apply_frobEquiv, map_smul]
  have hsq : adOp Ψ (adOp Ψ (skewEquiv3 v.ofLp).1) = (adOp Ψ ^ 2) (skewEquiv3 v.ofLp).1 := by
    rw [sq, mul_apply_eq_comp]
  rw [WithLp.ofLp_toLp, hsq, ← skewEquiv3_matX3_mulVec hΨ v.ofLp]

/-- Exact operator-to-matrix correspondence on skew-symmetric $3\times 3$ matrices:
`hOpAd2 Ψ hΨ (skewEquiv3 v) = skewEquiv3 (cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ) *ᵥ v)`. -/
theorem hOpAd2_skewEquiv3 {Ψ : Matrix (Fin 3) (Fin 3) ℝ} (hΨ : Ψ.IsSymm) (v : Fin 3 → ℝ) :
    hOpAd2 Ψ hΨ (skewEquiv3 v).1 =
      (skewEquiv3 (cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ) *ᵥ v)).1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := (1 / 4 : ℝ) • matX3 Ψ
  have hM : M.IsSymm := (matX3_isSymm Ψ).smul (1 / 4 : ℝ)
  have hT : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM)
  have hT' : ((1 / 4 : ℝ) • (adOpE Ψ ^ 2)).IsSymmetric := adOpE_quarter_sq_isSymmetric hΨ
  have hinter : skewFrobEmbed ∘ₗ Matrix.toEuclideanLin M =
      ((1 / 4 : ℝ) • (adOpE Ψ ^ 2)) ∘ₗ skewFrobEmbed :=
    skewFrobEmbed_comp_quarter_matX3 hΨ
  have hcfc := hT.comp_cfc_eq_cfc_comp hT' hinter scalarH
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) ↦
    L (WithLp.toLp 2 v)) hcfc
  simp only [LinearMap.comp_apply] at hval
  rw [toEuclideanLin_cfc_eq_mulVec hM scalarH v, skewFrobEmbed_apply, WithLp.ofLp_toLp,
    skewFrobEmbed_apply, WithLp.ofLp_toLp] at hval
  have hval' := congrArg (frobEquiv (Fin 3)).symm hval
  rw [(frobEquiv (Fin 3)).symm_apply_apply] at hval'
  rw [hOpAd2_apply]
  exact hval'.symm

/-- Parametric 3D matrix-vector formulation of $f(\mathrm{ad}\,\mathbf{\Psi})\,\epsilon$ given
an approximation $\mathbf{Z} \approx h(\frac{1}{4}\mathbf{X})$. -/
noncomputable def algFopAdWith (Z : Matrix (Fin 3) (Fin 3) ℝ)
    (Ψ eps : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  packSymm3 eps + (1 / 4 : ℝ) • (matY63 Ψ *ᵥ (Z *ᵥ vecV3 Ψ eps))

/-- Unapplied definitional unfolding of `algFopAdWith`. -/
theorem algFopAdWith_def (Z : Matrix (Fin 3) (Fin 3) ℝ) :
    algFopAdWith Z = fun Ψ eps : Matrix (Fin 3) (Fin 3) ℝ ↦
      packSymm3 eps + (1 / 4 : ℝ) • (matY63 Ψ *ᵥ (Z *ᵥ vecV3 Ψ eps)) := by
  rfl

/-- Pointwise formula for `algFopAdWith`. -/
@[simp]
theorem algFopAdWith_apply (Z Ψ eps : Matrix (Fin 3) (Fin 3) ℝ) :
    algFopAdWith Z Ψ eps =
      packSymm3 eps + (1 / 4 : ℝ) • (matY63 Ψ *ᵥ (Z *ᵥ vecV3 Ψ eps)) := by
  rfl

/-- Exact 3D formulation using `Z = cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ)`. -/
noncomputable def algFopAdExact (Ψ eps : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  algFopAdWith (cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ)) Ψ eps

/-- Unapplied definitional unfolding of `algFopAdExact`. -/
theorem algFopAdExact_def :
    algFopAdExact = fun Ψ eps : Matrix (Fin 3) (Fin 3) ℝ ↦
      algFopAdWith (cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ)) Ψ eps := by
  rfl

/-- Pointwise formula for `algFopAdExact`. -/
@[simp]
theorem algFopAdExact_apply (Ψ eps : Matrix (Fin 3) (Fin 3) ℝ) :
    algFopAdExact Ψ eps = algFopAdWith (cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ)) Ψ eps := by
  rfl

/-- Exactness theorem: `algFopAdExact Ψ eps` equals `packSymm3 (fOpAd Ψ hPsi eps)` for all
symmetric $3\times 3$ matrices `Ψ` and `eps`. -/
theorem algFopAdExact_eq_packSymm3_fOpAd {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hPsi : Ψ.IsSymm) (heps : eps.IsSymm) :
    algFopAdExact Ψ eps = packSymm3 (fOpAd Ψ hPsi eps) := by
  rw [algFopAdExact_apply, algFopAdWith_apply, matY63_mulVec hPsi,
    ← hOpAd2_skewEquiv3 hPsi (vecV3 Ψ eps), skewEquiv3_vecV3 hPsi heps,
    ← map_smul packSymm3, ← map_add packSymm3,
    ← fOpAd_eq_add_quarter_ad_hOpAd2_ad Ψ hPsi eps]

/-- Matrix-level exactness: `unpackSymm3 (algFopAdExact Ψ eps) = fOpAd Ψ hPsi eps`. -/
theorem unpackSymm3_algFopAdExact {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hPsi : Ψ.IsSymm) (heps : eps.IsSymm) :
    unpackSymm3 (algFopAdExact Ψ eps) = fOpAd Ψ hPsi eps := by
  rw [algFopAdExact_eq_packSymm3_fOpAd hPsi heps]
  exact unpackSymm3_packSymm3 (fOpAd_isSymm_of_isSymm hPsi heps)

end AlgorithmExactness

/-! ### 4. Two-Dimensional Block-Diagonal Specialization and Joint Non-Vacuity -/

section TwoDimAndNonVacuity

/-- Block-diagonal reduction of `matX3 Ψ` in the two-dimensional case (`Ψ 0 2 = 0` and
`Ψ 1 2 = 0`). -/
theorem matX3_twoDim_zero_blocks {Ψ : Matrix (Fin 3) (Fin 3) ℝ}
    (h02 : Ψ 0 2 = 0) (h12 : Ψ 1 2 = 0) :
    matX3 Ψ 0 1 = 0 ∧ matX3 Ψ 0 2 = 0 ∧ matX3 Ψ 1 0 = 0 ∧ matX3 Ψ 2 0 = 0 := by
  simp [matX3_apply, h02, h12]

/-- Vector reduction of `vecV3 Ψ eps` in the two-dimensional case. -/
theorem vecV3_twoDim_zero {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hΨ02 : Ψ 0 2 = 0) (hΨ12 : Ψ 1 2 = 0) (heps02 : eps 0 2 = 0) (heps12 : eps 1 2 = 0) :
    vecV3 Ψ eps 1 = 0 ∧ vecV3 Ψ eps 2 = 0 := by
  simp [vecV3_apply, hΨ02, hΨ12, heps02, heps12]

/-- In the two-dimensional block-diagonal case, `cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ) *ᵥ vecV3`
reduces to a single scalar evaluation `scalarH (matX3 Ψ 0 0 / 4) * vecV3 Ψ eps 0`. -/
theorem cfc_scalarH_quarter_matX3_mulVec_twoDim {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hΨ02 : Ψ 0 2 = 0) (hΨ12 : Ψ 1 2 = 0) (heps02 : eps 0 2 = 0) (heps12 : eps 1 2 = 0) :
    cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ) *ᵥ vecV3 Ψ eps =
      ![scalarH (matX3 Ψ 0 0 / 4) * vecV3 Ψ eps 0, 0, 0] := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := (1 / 4 : ℝ) • matX3 Ψ
  have hM : M.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((matX3_isSymm Ψ).smul (1 / 4 : ℝ))
  have hblk := matX3_twoDim_zero_blocks hΨ02 hΨ12
  have hv := vecV3_twoDim_zero hΨ02 hΨ12 heps02 heps12
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have heig : M.toEuclideanLin e0 = (matX3 Ψ 0 0 / 4) • e0 := by
    rw [Matrix.toLpLin_apply]
    ext i
    fin_cases i <;>
      simp [M, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        hblk.2.2.1, hblk.2.2.2, -matX3_apply]; ring
  have hcfc_e0' := hM.toEuclideanLin_cfc_apply_of_apply_eq_smul scalarH heig
  have hv_eq : vecV3 Ψ eps = vecV3 Ψ eps 0 • ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [hv.1, hv.2]
  rw [hv_eq, Matrix.mulVec_smul]
  have hcfc_vec : cfc scalarH M *ᵥ ![1, 0, 0] = scalarH (matX3 Ψ 0 0 / 4) • ![1, 0, 0] := by
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i) hcfc_e0'
    rw [Matrix.toLpLin_apply] at hi
    exact hi
  rw [hcfc_vec, smul_smul, mul_comm]
  ext i
  fin_cases i <;> simp

/-- Explicit exponential formula in the two-dimensional block-diagonal case when
`0 < matX3 Ψ 0 0`. -/
theorem cfc_scalarH_quarter_matX3_mulVec_twoDim_exp {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hΨ02 : Ψ 0 2 = 0) (hΨ12 : Ψ 1 2 = 0) (heps02 : eps 0 2 = 0) (heps12 : eps 1 2 = 0)
    (hx : 0 < matX3 Ψ 0 0) :
    cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ) *ᵥ vecV3 Ψ eps =
      ![(1 / (matX3 Ψ 0 0 / 4)) *
          (Real.sqrt (matX3 Ψ 0 0 / 4) +
            2 * Real.sqrt (matX3 Ψ 0 0 / 4) /
              (Real.exp (2 * Real.sqrt (matX3 Ψ 0 0 / 4)) - 1) - 1) *
          vecV3 Ψ eps 0, 0, 0] := by
  rw [cfc_scalarH_quarter_matX3_mulVec_twoDim hΨ02 hΨ12 heps02 heps12,
    scalarH_eq_exp_form (by positivity : 0 < matX3 Ψ 0 0 / 4)]

/-- Full two-dimensional exponential formula for `packSymm3 (fOpAd Ψ hPsi eps)` when
`0 < matX3 Ψ 0 0`. -/
theorem fOpAd_twoDim_exp {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hPsi : Ψ.IsSymm) (heps : eps.IsSymm)
    (hΨ02 : Ψ 0 2 = 0) (hΨ12 : Ψ 1 2 = 0) (heps02 : eps 0 2 = 0) (heps12 : eps 1 2 = 0)
    (hx : 0 < matX3 Ψ 0 0) :
    packSymm3 (fOpAd Ψ hPsi eps) =
      packSymm3 eps +
        (1 / 4 : ℝ) • (matY63 Ψ *ᵥ
          ![(1 / (matX3 Ψ 0 0 / 4)) *
              (Real.sqrt (matX3 Ψ 0 0 / 4) +
                2 * Real.sqrt (matX3 Ψ 0 0 / 4) /
                  (Real.exp (2 * Real.sqrt (matX3 Ψ 0 0 / 4)) - 1) - 1) *
              vecV3 Ψ eps 0, 0, 0]) := by
  rw [← algFopAdExact_eq_packSymm3_fOpAd hPsi heps, algFopAdExact_apply, algFopAdWith_apply,
    cfc_scalarH_quarter_matX3_mulVec_twoDim_exp hΨ02 hΨ12 heps02 heps12 hx]

/-- Fixed-point characterization: for symmetric `Ψ`, `fOpAd Ψ hΨ B = B ↔ adOp Ψ B = 0`. -/
theorem fOpAd_eq_self_iff_adOp_eq_zero {n : Type*} [Fintype n] {Ψ B : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) :
    fOpAd Ψ hΨ B = B ↔ adOp Ψ B = 0 := by
  classical
  constructor
  · intro hfix
    let T := adOpE Ψ
    have hT : T.IsSymmetric := adOpE_isSymmetric hΨ
    let u := frobEquiv n B
    have hu_fix : hT.cfc scalarF u = u := by
      have h := congrArg (frobEquiv n) hfix
      simpa [T, u, fOpAd_apply, cfcAdOp_apply] using h
    have hsub : hT.cfc (fun x ↦ scalarF x - 1) u = 0 := by
      have hfun : (fun x ↦ scalarF x - 1) = scalarF + (fun _ ↦ (-1 : ℝ)) := by
        funext x
        simp [sub_eq_add_neg]
      rw [hfun, hT.cfc_add, hT.cfc_const, LinearMap.add_apply, hu_fix, LinearMap.smul_apply,
        one_apply_eq_self, RCLike.ofReal_real_eq_id, id_eq, neg_one_smul, add_neg_cancel]
    let b := hT.eigenvectorBasis rfl
    let μ := hT.eigenvalues rfl
    have hcoord : ∀ k, μ k * @inner ℝ (EuclideanSpace ℝ (n × n)) _ (b k) u = 0 := by
      intro k
      have hk : @inner ℝ (EuclideanSpace ℝ (n × n)) _ (b k)
          (hT.cfc (fun x ↦ scalarF x - 1) u) = 0 := by
        rw [hsub, inner_zero_right]
      rw [← hT.isSymmetric_cfc (fun x ↦ scalarF x - 1), hT.cfc_apply_eigenvectorBasis rfl,
        real_inner_smul_left] at hk
      rcases eq_or_ne (μ k) 0 with hμ0 | hμne
      · simp [hμ0]
      · have hgt : 1 < scalarF (μ k) := one_lt_scalarF_of_ne_zero hμne
        have hne : scalarF (μ k) - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have hiu : @inner ℝ (EuclideanSpace ℝ (n × n)) _ (b k) u = 0 :=
          (mul_eq_zero.mp hk).resolve_left hne
        simp [hiu]
    have hTu : T u = 0 := by
      rw [← b.sum_repr' (T u)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk' : @inner ℝ (EuclideanSpace ℝ (n × n)) _ (b k) (T u) = 0 := by
        rw [← hT, hT.apply_eigenvectorBasis rfl, real_inner_smul_left]
        exact hcoord k
      simp [hk']
    have hB : adOp Ψ B = (frobEquiv n).symm (T u) := by
      rw [show T u = frobEquiv n (adOp Ψ B) from adOpE_apply_frobEquiv Ψ B,
        (frobEquiv n).symm_apply_apply]
    rw [hB, hTu, map_zero]
  · intro had
    rw [fOpAd_eq_add_quarter_ad_hOpAd2_ad Ψ hΨ B, had, map_zero, map_zero, smul_zero, add_zero]

/-- Joint non-vacuity witness on a genuine non-diagonal, non-commuting pair of symmetric
$3\times 3$ matrices `(Ψ₀, eps₀)` satisfying all standing hypotheses and exact 3D algorithm
agreement. -/
theorem algorithm3d_joint_nonvacuity :
    ∃ (Ψ₀ eps₀ : Matrix (Fin 3) (Fin 3) ℝ) (hΨ₀ : Ψ₀.IsSymm),
      eps₀.IsSymm ∧
      Ψ₀ 0 1 ≠ 0 ∧ Ψ₀ 1 2 ≠ 0 ∧ eps₀ 0 1 ≠ 0 ∧ eps₀ 0 2 ≠ 0 ∧
      adOp Ψ₀ eps₀ ≠ 0 ∧
      fOpAd Ψ₀ hΨ₀ eps₀ ≠ eps₀ ∧
      algFopAdExact Ψ₀ eps₀ = packSymm3 (fOpAd Ψ₀ hΨ₀ eps₀) := by
  let Ψ₀ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 2, 1; 0, 1, 3]
  let eps₀ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 1, 0; 1, 0, 2]
  have hΨ₀ : Ψ₀.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ψ₀]
  have heps₀ : eps₀.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eps₀]
  have had : adOp Ψ₀ eps₀ ≠ 0 := by
    intro h0
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h0
    simp [adOp_apply, Ψ₀, eps₀] at h01
    norm_num at h01
  have hfop : fOpAd Ψ₀ hΨ₀ eps₀ ≠ eps₀ := by
    intro hfix
    exact had ((fOpAd_eq_self_iff_adOp_eq_zero hΨ₀).mp hfix)
  refine ⟨Ψ₀, eps₀, hΨ₀, heps₀, ?_, ?_, ?_, ?_, had, hfop,
    algFopAdExact_eq_packSymm3_fOpAd hΨ₀ heps₀⟩ <;>
    simp [Ψ₀, eps₀]

end TwoDimAndNonVacuity

end Papers.arxiv_2308_09394
