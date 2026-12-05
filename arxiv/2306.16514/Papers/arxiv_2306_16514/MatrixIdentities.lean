module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Paulina Sepulveda-Salas, Maciej
   Paszyński, "Solver algorithm for stabilized space-time formulation of advection-dominated
   diffusion problem", arXiv:2306.16514, https://arxiv.org/abs/2306.16514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2306_16514.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Section 5 Galerkin Matrix Identities and Source Discrepancy Witnesses

This module formalizes the three discrete block-matrix identities in Section 5 of
`arXiv:2306.16514` (`camwa.tex`, lines 724–961), together with
exact characterizations and concrete counterexamples documenting two algebraic discrepancies in
the source paper:

1. **Unconditional Schur cancellation (`L901–961`)**: For any basis `e : Fin N → W^{1,2}(Ω_T)` and
   `n ≤ N` with invertible mass matrix `M`, `M_{φσ} = P_int M` and `M_φ = P_int M P_intᵀ`,
   yielding `M_{φσ} M⁻¹ M_{φσ}ᵀ = M_φ` unconditionally, together with the explicit `2 × 2`
   interior/boundary block partition decomposition.
2. **Orthogonal-projection residual defect (`L724–792`)**: The Schur difference
   `K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y` is always symmetric positive semidefinite and satisfies the
   exact Pythagoras defect formula
   `cᵀ (K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y) c =`
   `‖ℒ_x u_h - P_{U_h}(ℒ_x u_h)‖² + ‖ℒ_y u_h - P_{U_h}(ℒ_y u_h)‖²`.
   Consequently, `K = L_xᵀ M⁻¹ L_x + L_yᵀ M⁻¹ L_y` holds iff `ℒ_x(V_h), ℒ_y(V_h) ⊆ U_h`, and
   fails on `(0, 1)³` for the polynomial bubble `x(1 - x)y(1 - y)t(1 - t)`.
3. **Space-time stiffness factorization (`L816–880`) and `\eqref{eq:matrices}` (`L513–514`)**:
   Whenever `M` is invertible, each `A_γ` is skew-symmetric (`A_γᵀ = -A_γ`), and `∂_γ(U_h) ⊆ U_h`,
   we obtain `A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ = S`. A trigonometric witness on
   `(0, 2π)³` satisfies this factorization while falsifying the typographical misprint
   `S = A_x + A_y + A_t` in `\eqref{eq:matrices}` (`L513–514`).

## Main declarations

* `projInt`, `phiSigmaMassMatrix_eq_proj_mul_massMatrix`,
  `phiMassMatrix_eq_proj_mul_massMatrix_mul_transpose`,
  `phiSigmaMassMatrix_mul_inv_mul_transpose`, `boundaryMassMatrix`, `mixedBoundaryMassMatrix`,
  `massMatrix_submatrix_finSumFinEquiv`, `schur_block_inverse_equations`.
* `Uₕ`, `dotProduct_mulVec_advDiffMatrix_transpose_inv_mul`,
  `dotProduct_mulVec_kStiffMatrix_sub_proj_eq`, `posSemidef_kStiffMatrix_sub_proj`,
  `kStiffMatrix_sub_proj_eq_zero_iff`, `exists_kStiffMatrix_sub_proj_ne_zero`.
* `spaceTimeStiffMatrix_eq_sum_deriv_mul_inv_mul_transpose`,
  `exists_stiffMatrix_deriv_factorization_witness`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16514

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Matrix

/-! ### 1. Unconditional Schur Cancellation `M_{φσ} M⁻¹ M_{φσ}ᵀ = M_φ` (`L901–961`) -/

section SchurCancellation

variable {ΩT : Opens SpaceTimePoint} {N n m : ℕ}

/-- Restriction selector matrix `P_int ∈ ℝ^{n × N}` embedding interior indices `Fin n` into
`Fin N` via `Fin.castLE hn`. -/
def projInt (hn : n ≤ N) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if Fin.castLE hn i = j then 1 else 0

theorem projInt_def (hn : n ≤ N) :
    projInt hn = Matrix.of fun i j ↦ if Fin.castLE hn i = j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem projInt_apply (hn : n ≤ N) (i : Fin n) (j : Fin N) :
    projInt hn i j = if Fin.castLE hn i = j then 1 else 0 := by
  rfl

/-- Right-orthogonality `P_int P_intᵀ = I_n` of the interior index selector matrix. -/
theorem projInt_mul_transpose (hn : n ≤ N) : projInt hn * (projInt hn)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, projInt_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Fin.castLE hn i ≠ Fin.castLE hn j := fun h ↦ hij (Fin.castLE_injective hn h)
    simp [hij, hne]

/-- Row-selection identity `M_{φσ} = P_int M` (`L916`). -/
theorem phiSigmaMassMatrix_eq_proj_mul_massMatrix (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) :
    phiSigmaMassMatrix hn e = projInt hn * massMatrix e := by
  ext i j
  simp only [phiSigmaMassMatrix_apply, Matrix.mul_apply, projInt_apply, massMatrix_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Principal-submatrix identity `M_φ = P_int M P_intᵀ` (`L910–926`). -/
theorem phiMassMatrix_eq_proj_mul_massMatrix_mul_transpose (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) :
    phiMassMatrix hn e = projInt hn * massMatrix e * (projInt hn)ᵀ := by
  rw [← phiSigmaMassMatrix_eq_proj_mul_massMatrix]
  ext i j
  simp only [phiMassMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    phiSigmaMassMatrix_apply, projInt_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- **Unconditional Schur cancellation (`L901–961`)**: Whenever `massMatrix e` is invertible,
`M_{φσ} M⁻¹ M_{φσ}ᵀ = M_φ` holds unconditionally without requiring `ℒ_α` invariance or boundary
conditions. -/
theorem phiSigmaMassMatrix_mul_inv_mul_transpose {hn : n ≤ N} {e : Fin N → W1p volume ΩT 2}
    (hM : IsUnit (massMatrix e)) :
    phiSigmaMassMatrix hn e * (massMatrix e)⁻¹ * (phiSigmaMassMatrix hn e)ᵀ =
      phiMassMatrix hn e := by
  have hMdet : IsUnit (massMatrix e).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [phiSigmaMassMatrix_eq_proj_mul_massMatrix, Matrix.transpose_mul,
    phiMassMatrix_eq_proj_mul_massMatrix_mul_transpose]
  calc projInt hn * massMatrix e * (massMatrix e)⁻¹ * ((massMatrix e)ᵀ * (projInt hn)ᵀ)
      = projInt hn * (massMatrix e * (massMatrix e)⁻¹) * (massMatrix e)ᵀ * (projInt hn)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = projInt hn * (1 : Matrix (Fin N) (Fin N) ℝ) * (massMatrix e)ᵀ * (projInt hn)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hMdet]
    _ = projInt hn * massMatrix e * (projInt hn)ᵀ := by
          rw [Matrix.mul_one, (isSymm_massMatrix e).eq]

/-- Boundary-boundary Gram mass block `M_∂ ∈ ℝ^{m × m}` (`L913`, `L924`). -/
def boundaryMassMatrix (e : Fin (n + m) → W1p volume ΩT 2) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.gramMass W1p.valueL.toLinearMap (e ∘ Fin.natAdd n)

@[simp, grind =]
theorem boundaryMassMatrix_apply (e : Fin (n + m) → W1p volume ΩT 2) (i j : Fin m) :
    boundaryMassMatrix e i j =
      ⟪W1p.value (e (Fin.natAdd n j)), W1p.value (e (Fin.natAdd n i))⟫_ℝ := by
  simp [boundaryMassMatrix, Matrix.gramMass_apply]

/-- Interior-boundary mixed Gram mass block `M_{φ∂} ∈ ℝ^{n × m}` (`L912`, `L925`). -/
def mixedBoundaryMassMatrix (e : Fin (n + m) → W1p volume ΩT 2) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪W1p.value (e (Fin.natAdd n j)), W1p.value (e (Fin.castAdd m i))⟫_ℝ

@[simp, grind =]
theorem mixedBoundaryMassMatrix_apply (e : Fin (n + m) → W1p volume ΩT 2)
    (i : Fin n) (j : Fin m) :
    mixedBoundaryMassMatrix e i j =
      ⟪W1p.value (e (Fin.natAdd n j)), W1p.value (e (Fin.castAdd m i))⟫_ℝ := by
  rfl

private lemma fin_castLE_add_right (i : Fin n) :
    Fin.castLE (Nat.le_add_right n m) i = Fin.castAdd m i :=
  rfl

/-- Explicit `2 × 2` interior/boundary block decomposition of `massMatrix e` (`L910–914`). -/
theorem massMatrix_submatrix_finSumFinEquiv (e : Fin (n + m) → W1p volume ΩT 2) :
    (massMatrix e).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (phiMassMatrix (Nat.le_add_right n m) e) (mixedBoundaryMassMatrix e)
        (mixedBoundaryMassMatrix e)ᵀ (boundaryMassMatrix e) := by
  ext (i | i) (j | j)
  · simp [Matrix.fromBlocks_apply₁₁, fin_castLE_add_right]
  · simp [Matrix.fromBlocks_apply₁₂]
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      massMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      mixedBoundaryMassMatrix_apply]
    exact real_inner_comm _ _
  · simp [Matrix.fromBlocks_apply₂₂]

/-- Explicit `1 × 2` interior/boundary block decomposition `M_{φσ} = [M_φ, M_{φ∂}]` (`L916–919`).
-/
theorem phiSigmaMassMatrix_submatrix_finSumFinEquiv (e : Fin (n + m) → W1p volume ΩT 2)
    (i : Fin n) (k : Fin n ⊕ Fin m) :
    phiSigmaMassMatrix (Nat.le_add_right n m) e i (finSumFinEquiv k) =
      Sum.elim (phiMassMatrix (Nat.le_add_right n m) e i) (mixedBoundaryMassMatrix e i) k := by
  cases k <;> simp [fin_castLE_add_right]

/-- Explicit block-inverse equations `A M_φ + B M_{φ∂}ᵀ = I` and `C M_φ + D M_{φ∂}ᵀ = 0` from
Section 5 (`L927–936`). -/
theorem schur_block_inverse_equations {e : Fin (n + m) → W1p volume ΩT 2}
    (hM : IsUnit (massMatrix e)) :
    let Minv := (massMatrix e)⁻¹.submatrix finSumFinEquiv finSumFinEquiv
    Minv.toBlocks₁₁ * phiMassMatrix (Nat.le_add_right n m) e +
        Minv.toBlocks₁₂ * (mixedBoundaryMassMatrix e)ᵀ = 1 ∧
      Minv.toBlocks₂₁ * phiMassMatrix (Nat.le_add_right n m) e +
        Minv.toBlocks₂₂ * (mixedBoundaryMassMatrix e)ᵀ = 0 := by
  intro Minv
  have hMdet : IsUnit (massMatrix e).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hinv_mul : Minv * (massMatrix e).submatrix finSumFinEquiv finSumFinEquiv = 1 := by
    rw [Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hMdet, Matrix.submatrix_one_equiv]
  have hblocks :
      Minv = Matrix.fromBlocks Minv.toBlocks₁₁ Minv.toBlocks₁₂ Minv.toBlocks₂₁ Minv.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks Minv).symm
  rw [hblocks, massMatrix_submatrix_finSumFinEquiv, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at hinv_mul
  exact ⟨congrArg Matrix.toBlocks₁₁ hinv_mul, congrArg Matrix.toBlocks₂₁ hinv_mul⟩

end SchurCancellation

/-! ### 2. Orthogonal-Projection Residual Defect and Exactness Criterion (`L724–792`) -/

section AdvectionDiffusionSchurDefect

variable {ΩT : Opens SpaceTimePoint} {N n : ℕ}

/-- Discrete `L²(Ω_T)` subspace `U_h = span{e_0, …, e_{N-1}}` spanned by the basis values. -/
def Uₕ (e : Fin N → W1p volume ΩT 2) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :=
  Submodule.span ℝ (Set.range fun i ↦ W1p.value (e i))

theorem Uₕ_def (e : Fin N → W1p volume ΩT 2) :
    Uₕ e = Submodule.span ℝ (Set.range fun i ↦ W1p.value (e i)) := by
  rfl

instance finiteDimensional_Uₕ (e : Fin N → W1p volume ΩT 2) : FiniteDimensional ℝ (Uₕ e) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private abbrev L2ΩT (ΩT : Opens SpaceTimePoint) : Type :=
  Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))

private lemma exists_starProjection_coeffs (e : Fin N → W1p volume ΩT 2) (z : L2ΩT ΩT) :
    ∃ a : Fin N → ℝ,
      ((Uₕ e).starProjection z : L2ΩT ΩT) = ∑ k : Fin N, a k • W1p.value (e k) ∧
      ∀ i : Fin N, (massMatrix e *ᵥ a) i = ⟪z, W1p.value (e i)⟫_ℝ := by
  have hmem :
      ((Uₕ e).starProjection z : L2ΩT ΩT) ∈
        Submodule.span ℝ (Set.range fun i ↦ W1p.value (e i)) :=
    Submodule.coe_mem _
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hmem
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, ha.symm, fun i ↦ ?_⟩
  have hortho :
      ⟪z - ((Uₕ e).starProjection z : L2ΩT ΩT), W1p.value (e i)⟫_ℝ = 0 :=
    (Uₕ e).starProjection_inner_eq_zero z (W1p.value (e i)) (Submodule.subset_span ⟨i, rfl⟩)
  have hproj_inner :
      ⟪((Uₕ e).starProjection z : L2ΩT ΩT), W1p.value (e i)⟫_ℝ = ⟪z, W1p.value (e i)⟫_ℝ := by
    rw [inner_sub_left, sub_eq_zero] at hortho
    exact hortho.symm
  rw [← hproj_inner, ← ha]
  simp only [Matrix.mulVec, dotProduct, massMatrix_apply, sum_inner, real_inner_smul_left]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma advDiffMatrix_mulVec_apply (ε βc : ℝ) (γ : Fin 3) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) (d : Fin n → ℝ) (i : Fin N) :
    (advDiffMatrix ε βc γ hn e *ᵥ d) i =
      ⟪advDiffCompOp ε βc γ (∑ j : Fin n, d j • e (Fin.castLE hn j)), W1p.value (e i)⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, advDiffMatrix_apply, map_sum, map_smul, sum_inner,
    real_inner_smul_left]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Bilinear projection identity (`L760–780`)**: Rather than `[ℒ_α u_h] = M⁻¹ L_α [u_h]` (which
requires `ℒ_α u_h ∈ U_h`), `M⁻¹ L_α [u_h]` represents the `L²`-orthogonal projection
`P_{U_h}(ℒ_α u_h)` onto `U_h`, so
`cᵀ L_γᵀ M⁻¹ L_γ d = ⟪P_{U_h}(ℒ_γ u_h), P_{U_h}(ℒ_γ w_h)⟫_{L²}`. -/
theorem dotProduct_mulVec_advDiffMatrix_transpose_inv_mul
    {e : Fin N → W1p volume ΩT 2} {hn : n ≤ N} (hM : IsUnit (massMatrix e))
    (ε βc : ℝ) (γ : Fin 3) (c d : Fin n → ℝ) :
    dotProduct c
        (((advDiffMatrix ε βc γ hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε βc γ hn e) *ᵥ d) =
      ⟪((Uₕ e).starProjection
          (advDiffCompOp ε βc γ (∑ j : Fin n, d j • e (Fin.castLE hn j))) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))),
        ((Uₕ e).starProjection
          (advDiffCompOp ε βc γ (∑ i : Fin n, c i • e (Fin.castLE hn i))) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))⟫_ℝ := by
  let u_h := ∑ j : Fin n, d j • e (Fin.castLE hn j)
  let w_h := ∑ i : Fin n, c i • e (Fin.castLE hn i)
  let zu := advDiffCompOp ε βc γ u_h
  let zw := advDiffCompOp ε βc γ w_h
  obtain ⟨a, ha_sum, ha_mass⟩ := exists_starProjection_coeffs e zu
  have hMdet : IsUnit (massMatrix e).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hMa : massMatrix e *ᵥ a = advDiffMatrix ε βc γ hn e *ᵥ d := by
    ext i
    rw [ha_mass i, advDiffMatrix_mulVec_apply]
  have ha_eq : ((massMatrix e)⁻¹ * advDiffMatrix ε βc γ hn e) *ᵥ d = a := by
    calc ((massMatrix e)⁻¹ * advDiffMatrix ε βc γ hn e) *ᵥ d
        = (massMatrix e)⁻¹ *ᵥ (advDiffMatrix ε βc γ hn e *ᵥ d) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = (massMatrix e)⁻¹ *ᵥ (massMatrix e *ᵥ a) := by rw [← hMa]
      _ = ((massMatrix e)⁻¹ * massMatrix e) *ᵥ a := Matrix.mulVec_mulVec _ _ _
      _ = a := by rw [Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mulVec]
  have hquad :
      dotProduct c
          (((advDiffMatrix ε βc γ hn e)ᵀ * (massMatrix e)⁻¹ *
              advDiffMatrix ε βc γ hn e) *ᵥ d) =
        ⟪zw, ((Uₕ e).starProjection zu : L2ΩT ΩT)⟫_ℝ := by
    have hca :
        dotProduct c ((advDiffMatrix ε βc γ hn e)ᵀ *ᵥ a) =
          dotProduct (advDiffMatrix ε βc γ hn e *ᵥ c) a := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [Matrix.mul_assoc, (Matrix.mulVec_mulVec _ _ _).symm, ha_eq, hca, ha_sum, inner_sum]
    simp only [dotProduct, advDiffMatrix_mulVec_apply, real_inner_smul_right]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hquad]
  have hidemp :
      ((Uₕ e).starProjection ((Uₕ e).starProjection zu : L2ΩT ΩT) : L2ΩT ΩT) =
        ((Uₕ e).starProjection zu : L2ΩT ΩT) :=
    (Uₕ e).starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
  calc ⟪zw, ((Uₕ e).starProjection zu : L2ΩT ΩT)⟫_ℝ
      = ⟪zw, ((Uₕ e).starProjection ((Uₕ e).starProjection zu : L2ΩT ΩT) : L2ΩT ΩT)⟫_ℝ := by
          rw [hidemp]
    _ = ⟪((Uₕ e).starProjection zw : L2ΩT ΩT), ((Uₕ e).starProjection zu : L2ΩT ΩT)⟫_ℝ :=
          ((Uₕ e).inner_starProjection_left_eq_right zw ((Uₕ e).starProjection zu)).symm
    _ = ⟪((Uₕ e).starProjection zu : L2ΩT ΩT), ((Uₕ e).starProjection zw : L2ΩT ΩT)⟫_ℝ :=
          real_inner_comm _ _

private lemma norm_sq_sub_norm_sq_starProjection
    (z : L2ΩT ΩT) (e : Fin N → W1p volume ΩT 2) :
    ‖z‖ ^ 2 - ‖((Uₕ e).starProjection z : L2ΩT ΩT)‖ ^ 2 =
      ‖z - ((Uₕ e).starProjection z : L2ΩT ΩT)‖ ^ 2 := by
  have hortho :
      ⟪((Uₕ e).starProjection z : L2ΩT ΩT), z - ((Uₕ e).starProjection z : L2ΩT ΩT)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Uₕ e).starProjection_inner_eq_zero z _ (Submodule.coe_mem _)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho
  simp only [← sq, add_sub_cancel] at hpyth
  linarith

private lemma dotProduct_mulVec_advDiffOpX_self
    {e : Fin N → W1p volume ΩT 2} (hn : n ≤ N) (hM : IsUnit (massMatrix e))
    (ε : ℝ) (β : SpacePoint) (c : Fin n → ℝ) :
    dotProduct c
        (((advDiffMatrix ε (β 0) 0 hn e)ᵀ * (massMatrix e)⁻¹ *
            advDiffMatrix ε (β 0) 0 hn e) *ᵥ c) =
      ‖((Uₕ e).starProjection
          (advDiffOpX ε β (∑ j : Fin n, c j • e (Fin.castLE hn j))) : L2ΩT ΩT)‖ ^ 2 := by
  rw [dotProduct_mulVec_advDiffMatrix_transpose_inv_mul (hn := hn) hM,
    real_inner_self_eq_norm_sq, advDiffOpX_apply, advDiffCompOp_apply]

private lemma dotProduct_mulVec_advDiffOpY_self
    {e : Fin N → W1p volume ΩT 2} (hn : n ≤ N) (hM : IsUnit (massMatrix e))
    (ε : ℝ) (β : SpacePoint) (c : Fin n → ℝ) :
    dotProduct c
        (((advDiffMatrix ε (β 1) 1 hn e)ᵀ * (massMatrix e)⁻¹ *
            advDiffMatrix ε (β 1) 1 hn e) *ᵥ c) =
      ‖((Uₕ e).starProjection
          (advDiffOpY ε β (∑ j : Fin n, c j • e (Fin.castLE hn j))) : L2ΩT ΩT)‖ ^ 2 := by
  rw [dotProduct_mulVec_advDiffMatrix_transpose_inv_mul (hn := hn) hM,
    real_inner_self_eq_norm_sq, advDiffOpY_apply, advDiffCompOp_apply]

private lemma quad_sub_sub_eq (K A B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {x₁ y₁ b₁ b₂ : ℝ}
    (hK : dotProduct c (K *ᵥ c) = x₁ + y₁)
    (hA : dotProduct c (A *ᵥ c) = b₁)
    (hB : dotProduct c (B *ᵥ c) = b₂) :
    dotProduct c ((K - A - B) *ᵥ c) = (x₁ - b₁) + (y₁ - b₂) := by
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, hK, hA, hB]
  ring

/-- **Exact Pythagoras defect formula (`L724–792`)**: The quadratic form of
`K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y` equals the sum of squared `L²`-orthogonal projection residuals
of `ℒ_x u_h` and `ℒ_y u_h` outside `U_h`. -/
theorem dotProduct_mulVec_kStiffMatrix_sub_proj_eq
    {e : Fin N → W1p volume ΩT 2} {hn : n ≤ N} (hM : IsUnit (massMatrix e))
    (ε : ℝ) (β : SpacePoint) (c : Fin n → ℝ) :
    let u_h := ∑ j : Fin n, c j • e (Fin.castLE hn j)
    dotProduct c
        ((kStiffMatrix ε β hn e -
            (advDiffMatrix ε (β 0) 0 hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε (β 0) 0 hn e -
            (advDiffMatrix ε (β 1) 1 hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε (β 1) 1 hn e) *ᵥ
          c) =
      ‖advDiffOpX ε β u_h -
          ((Uₕ e).starProjection (advDiffOpX ε β u_h) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 +
        ‖advDiffOpY ε β u_h -
          ((Uₕ e).starProjection (advDiffOpY ε β u_h) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 := by
  intro u_h
  have hK :
      dotProduct c (kStiffMatrix ε β hn e *ᵥ c) =
        ‖advDiffOpX ε β u_h‖ ^ 2 + ‖advDiffOpY ε β u_h‖ ^ 2 := by
    rw [kStiffMatrix_def, Matrix.add_mulVec, dotProduct_add,
      Matrix.dotProduct_mulVec_gramMass_self, Matrix.dotProduct_mulVec_gramMass_self]
    rfl
  have hLx :
      dotProduct c
          (((advDiffMatrix ε (β 0) 0 hn e)ᵀ * (massMatrix e)⁻¹ *
              advDiffMatrix ε (β 0) 0 hn e) *ᵥ c) =
        ‖((Uₕ e).starProjection (advDiffOpX ε β u_h) : L2ΩT ΩT)‖ ^ 2 :=
    dotProduct_mulVec_advDiffOpX_self hn hM ε β c
  have hLy :
      dotProduct c
          (((advDiffMatrix ε (β 1) 1 hn e)ᵀ * (massMatrix e)⁻¹ *
              advDiffMatrix ε (β 1) 1 hn e) *ᵥ c) =
        ‖((Uₕ e).starProjection (advDiffOpY ε β u_h) : L2ΩT ΩT)‖ ^ 2 :=
    dotProduct_mulVec_advDiffOpY_self hn hM ε β c
  calc dotProduct c
        ((kStiffMatrix ε β hn e -
            (advDiffMatrix ε (β 0) 0 hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε (β 0) 0 hn e -
            (advDiffMatrix ε (β 1) 1 hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε (β 1) 1 hn e) *ᵥ
          c)
      = (‖advDiffOpX ε β u_h‖ ^ 2 -
          ‖((Uₕ e).starProjection (advDiffOpX ε β u_h) : L2ΩT ΩT)‖ ^ 2) +
          (‖advDiffOpY ε β u_h‖ ^ 2 -
          ‖((Uₕ e).starProjection (advDiffOpY ε β u_h) : L2ΩT ΩT)‖ ^ 2) :=
        quad_sub_sub_eq _ _ _ c hK hLx hLy
    _ = ‖advDiffOpX ε β u_h -
          ((Uₕ e).starProjection (advDiffOpX ε β u_h) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 +
          ‖advDiffOpY ε β u_h -
          ((Uₕ e).starProjection (advDiffOpY ε β u_h) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 :=
        congrArg₂ (· + ·)
          (norm_sq_sub_norm_sq_starProjection (advDiffOpX ε β u_h) e)
          (norm_sq_sub_norm_sq_starProjection (advDiffOpY ε β u_h) e)

private lemma isSymm_kStiffMatrix_sub_proj
    {e : Fin N → W1p volume ΩT 2} (hn : n ≤ N) (ε : ℝ) (β : SpacePoint) :
    (kStiffMatrix ε β hn e -
        (advDiffMatrix ε (β 0) 0 hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε (β 0) 0 hn e -
        (advDiffMatrix ε (β 1) 1 hn e)ᵀ * (massMatrix e)⁻¹ *
          advDiffMatrix ε (β 1) 1 hn e).IsSymm := by
  have hMinv : (massMatrix e)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_massMatrix e).eq]
  have hterm : ∀ (βc : ℝ) (γ : Fin 3),
      ((advDiffMatrix ε βc γ hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε βc γ hn e).IsSymm := by
    intro βc γ
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMinv.eq, Matrix.mul_assoc]
  exact ((isSymm_kStiffMatrix ε β hn e).sub (hterm (β 0) 0)).sub (hterm (β 1) 1)

/-- **Positive semidefiniteness of the Schur residual (`L724–792`)**: Whenever `massMatrix e` is
invertible, `K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y` is symmetric positive semidefinite. -/
theorem posSemidef_kStiffMatrix_sub_proj
    {e : Fin N → W1p volume ΩT 2} {hn : n ≤ N} (hM : IsUnit (massMatrix e))
    (ε : ℝ) (β : SpacePoint) :
    (kStiffMatrix ε β hn e -
        (advDiffMatrix ε (β 0) 0 hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε (β 0) 0 hn e -
        (advDiffMatrix ε (β 1) 1 hn e)ᵀ * (massMatrix e)⁻¹ *
          advDiffMatrix ε (β 1) 1 hn e).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_kStiffMatrix_sub_proj hn ε β)) fun c ↦ ?_
  rw [star_trivial, dotProduct_mulVec_kStiffMatrix_sub_proj_eq hM]
  positivity

private lemma isSymm_eq_zero_of_forall_dotProduct_mulVec_eq_zero
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hquad : ∀ c : Fin n → ℝ, dotProduct c (A *ᵥ c) = 0) : A = 0 := by
  have hbilin : ∀ c d : Fin n → ℝ, dotProduct c (A *ᵥ d) = 0 := by
    intro c d
    have hcd := hquad (c + d)
    have hc := hquad c
    have hd := hquad d
    have hsym : dotProduct d (A *ᵥ c) = dotProduct c (A *ᵥ d) := hA.dotProduct_mulVec_comm
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym] at hcd
    linarith
  ext i j
  have hij := hbilin
    (Pi.single (M := fun _ : Fin n ↦ ℝ) i 1) (Pi.single (M := fun _ : Fin n ↦ ℝ) j 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hij

/-- **Exactness criterion for `K = L_xᵀ M⁻¹ L_x + L_yᵀ M⁻¹ L_y` (`L724–792`)**: When `M` is
invertible, `K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y = 0` holds **if and only if** `ℒ_x(V_h) ⊆ U_h` and
`ℒ_y(V_h) ⊆ U_h`. -/
theorem kStiffMatrix_sub_proj_eq_zero_iff
    {e : Fin N → W1p volume ΩT 2} {hn : n ≤ N} (hM : IsUnit (massMatrix e))
    (ε : ℝ) (β : SpacePoint) :
    (kStiffMatrix ε β hn e -
        (advDiffMatrix ε (β 0) 0 hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε (β 0) 0 hn e -
        (advDiffMatrix ε (β 1) 1 hn e)ᵀ * (massMatrix e)⁻¹ * advDiffMatrix ε (β 1) 1 hn e = 0) ↔
      ∀ j : Fin n,
        advDiffOpX ε β (e (Fin.castLE hn j)) ∈ Uₕ e ∧
          advDiffOpY ε β (e (Fin.castLE hn j)) ∈ Uₕ e := by
  refine ⟨fun hD j ↦ ?_, fun hinv ↦ ?_⟩
  · have hsum :
        (∑ k : Fin n, (Pi.single (M := fun _ : Fin n ↦ ℝ) j 1) k • e (Fin.castLE hn k)) =
          e (Fin.castLE hn j) := by
      simp
    have hq_lhs :
        dotProduct (Pi.single (M := fun _ : Fin n ↦ ℝ) j 1)
          ((kStiffMatrix ε β hn e -
              (advDiffMatrix ε (β 0) 0 hn e)ᵀ * (massMatrix e)⁻¹ *
                advDiffMatrix ε (β 0) 0 hn e -
              (advDiffMatrix ε (β 1) 1 hn e)ᵀ * (massMatrix e)⁻¹ *
                advDiffMatrix ε (β 1) 1 hn e) *ᵥ
            (Pi.single (M := fun _ : Fin n ↦ ℝ) j 1)) = 0 := by
      rw [hD, Matrix.zero_mulVec, dotProduct_zero]
    have hq_congr := congrArg
      (fun φ : W1p volume ΩT 2 ↦
        ‖advDiffOpX ε β φ - ((Uₕ e).starProjection (advDiffOpX ε β φ) : L2ΩT ΩT)‖ ^ 2 +
          ‖advDiffOpY ε β φ - ((Uₕ e).starProjection (advDiffOpY ε β φ) : L2ΩT ΩT)‖ ^ 2)
      hsum
    have hq :
        ‖advDiffOpX ε β (e (Fin.castLE hn j)) -
            ((Uₕ e).starProjection (advDiffOpX ε β (e (Fin.castLE hn j))) :
              Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 +
          ‖advDiffOpY ε β (e (Fin.castLE hn j)) -
            ((Uₕ e).starProjection (advDiffOpY ε β (e (Fin.castLE hn j))) :
              Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 = 0 :=
      hq_congr.symm.trans
        ((dotProduct_mulVec_kStiffMatrix_sub_proj_eq (hn := hn) hM ε β
          (Pi.single (M := fun _ : Fin n ↦ ℝ) j 1)).symm.trans hq_lhs)
    have hx0_nonneg :
        0 ≤ ‖advDiffOpX ε β (e (Fin.castLE hn j)) -
          ((Uₕ e).starProjection (advDiffOpX ε β (e (Fin.castLE hn j))) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 :=
      sq_nonneg _
    have hy0_nonneg :
        0 ≤ ‖advDiffOpY ε β (e (Fin.castLE hn j)) -
          ((Uₕ e).starProjection (advDiffOpY ε β (e (Fin.castLE hn j))) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 :=
      sq_nonneg _
    have hx0 :
        ‖advDiffOpX ε β (e (Fin.castLE hn j)) -
          ((Uₕ e).starProjection (advDiffOpX ε β (e (Fin.castLE hn j))) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 = 0 := by
      linarith
    have hy0 :
        ‖advDiffOpY ε β (e (Fin.castLE hn j)) -
          ((Uₕ e).starProjection (advDiffOpY ε β (e (Fin.castLE hn j))) :
            Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))‖ ^ 2 = 0 := by
      linarith
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm] at hx0 hy0
    exact ⟨(Uₕ e).starProjection_eq_self_iff.mp hx0, (Uₕ e).starProjection_eq_self_iff.mp hy0⟩
  · refine isSymm_eq_zero_of_forall_dotProduct_mulVec_eq_zero
      (isSymm_kStiffMatrix_sub_proj hn ε β) fun c ↦ ?_
    let u_h := ∑ j : Fin n, c j • e (Fin.castLE hn j)
    have hxu : advDiffOpX ε β u_h ∈ Uₕ e := by
      simp only [u_h, map_sum, map_smul]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hinv j).1
    have hyu : advDiffOpY ε β u_h ∈ Uₕ e := by
      simp only [u_h, map_sum, map_smul]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hinv j).2
    have hpx :
        ‖advDiffOpX ε β u_h - ((Uₕ e).starProjection (advDiffOpX ε β u_h) : L2ΩT ΩT)‖ ^ 2 = 0 :=
      (congrArg (fun z : L2ΩT ΩT ↦ ‖advDiffOpX ε β u_h - z‖ ^ 2)
        ((Uₕ e).starProjection_eq_self_iff.mpr hxu)).trans (by simp)
    have hpy :
        ‖advDiffOpY ε β u_h - ((Uₕ e).starProjection (advDiffOpY ε β u_h) : L2ΩT ΩT)‖ ^ 2 = 0 :=
      (congrArg (fun z : L2ΩT ΩT ↦ ‖advDiffOpY ε β u_h - z‖ ^ 2)
        ((Uₕ e).starProjection_eq_self_iff.mpr hyu)).trans (by simp)
    exact (dotProduct_mulVec_kStiffMatrix_sub_proj_eq (hn := hn) hM ε β c).trans
      (by rw [hpx, hpy, add_zero])

private def unitCubeDomain : Opens SpaceTimePoint :=
  spaceTimeDomain unitSquare 1

private lemma mem_unitCubeDomain {a b c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    (WithLp.toLp 2 ![a, b, c] : SpaceTimePoint) ∈ (unitCubeDomain : Set SpaceTimePoint) := by
  change (WithLp.toLp 2 ![a, b, c] : SpaceTimePoint) ∈ spaceTimeDomain unitSquare 1
  rw [mem_spaceTimeDomain_iff]
  change WithLp.toLp 2 ![a, b] ∈ unitSquare ∧ 0 < c ∧ c < 1
  rw [mem_unitSquare_iff]
  refine ⟨fun i ↦ ?_, hc0, hc1⟩
  fin_cases i <;> simp [ha0, ha1, hb0, hb1]

private def spaceTimeBubbleFun (p : SpaceTimePoint) : ℝ :=
  p 0 * (1 - p 0) * (p 1 * (1 - p 1)) * (p 2 * (1 - p 2))

private lemma contDiff_spaceTimeBubbleFun : ContDiff ℝ ⊤ spaceTimeBubbleFun := by
  have heq : spaceTimeBubbleFun = fun p ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) p *
        (1 - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) p) *
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) p *
          (1 - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) p)) *
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) p *
          (1 - EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) p)) := rfl
  rw [heq]
  fun_prop

private noncomputable def w1pOfSmoothOnBounded {U : Opens SpaceTimePoint}
    (hb : Bornology.IsBounded (U : Set SpaceTimePoint))
    {f : SpaceTimePoint → ℝ} (hf : ContDiff ℝ ⊤ f) : W1p volume U 2 :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := U) (p := 2)
    isOpen_univ (hf.of_le le_top).contDiffOn hb.isCompact_closure subset_closure
    (subset_univ _)).choose

private lemma value_w1pOfSmoothOnBounded_ae {U : Opens SpaceTimePoint}
    (hb : Bornology.IsBounded (U : Set SpaceTimePoint))
    {f : SpaceTimePoint → ℝ} (hf : ContDiff ℝ ⊤ f) :
    W1p.value (w1pOfSmoothOnBounded hb hf) =ᵐ[volume.restrict U] f :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := U) (p := 2)
    isOpen_univ (hf.of_le le_top).contDiffOn hb.isCompact_closure subset_closure
    (subset_univ _)).choose_spec.1

private lemma gradient_w1pOfSmoothOnBounded_ae {U : Opens SpaceTimePoint}
    (hb : Bornology.IsBounded (U : Set SpaceTimePoint))
    {f : SpaceTimePoint → ℝ} (hf : ContDiff ℝ ⊤ f) :
    W1p.gradient (w1pOfSmoothOnBounded hb hf) =ᵐ[volume.restrict U] gradient f :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := U) (p := 2)
    isOpen_univ (hf.of_le le_top).contDiffOn hb.isCompact_closure subset_closure
    (subset_univ _)).choose_spec.2

private noncomputable def spaceTimeBubbleW1p : W1p volume unitCubeDomain 2 :=
  w1pOfSmoothOnBounded (isBounded_spaceTimeDomain isBounded_unitSquare 1)
    contDiff_spaceTimeBubbleFun

private lemma ae_eq_zero_of_continuousOn_open {U : Opens SpaceTimePoint} {g : SpaceTimePoint → ℝ}
    (hg : ContinuousOn g (U : Set SpaceTimePoint))
    (hae : g =ᵐ[volume.restrict (U : Set SpaceTimePoint)] 0) :
    ∀ p ∈ (U : Set SpaceTimePoint), g p = 0 := by
  intro p hp
  by_contra hne
  have hopen : IsOpen ((U : Set SpaceTimePoint) ∩ {x | g x ≠ 0}) :=
    hg.isOpen_inter_preimage U.isOpen isOpen_ne
  have hmeas0 : volume ((U : Set SpaceTimePoint) ∩ {x | g x ≠ 0}) = 0 := by
    have h1 : volume.restrict (U : Set SpaceTimePoint) {x | g x ≠ 0} = 0 := ae_iff.1 hae
    rwa [Measure.restrict_apply' U.isOpen.measurableSet, inter_comm] at h1
  have hempty := (hopen.measure_eq_zero_iff volume).1 hmeas0
  exact Set.notMem_empty p (hempty ▸ ⟨hp, hne⟩)

/-- **Concrete counterexample to `K = L_xᵀ M⁻¹ L_x + L_yᵀ M⁻¹ L_y` (`L724–792`)**: On
`Ω_T = (0, 1)³` with `N = 1, n = 1`, `e 0` given by the bubble `x(1 - x)y(1 - y)t(1 - t)`,
`ε = 1`, and `β = 0`, `massMatrix e` is invertible (`IsUnit (massMatrix e)`) while
`K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y ≠ 0` because `ℒ_x e_0 = -∂_x e_0 ∉ span{e_0}`. -/
theorem exists_kStiffMatrix_sub_proj_ne_zero :
    ∃ (e : Fin 1 → W1p volume (spaceTimeDomain unitSquare 1) 2) (ε : ℝ) (β : SpacePoint),
      IsUnit (massMatrix e) ∧
        kStiffMatrix ε β (le_rfl) e -
          (advDiffMatrix ε (β 0) 0 (le_rfl) e)ᵀ * (massMatrix e)⁻¹ *
            advDiffMatrix ε (β 0) 0 (le_rfl) e -
          (advDiffMatrix ε (β 1) 1 (le_rfl) e)ᵀ * (massMatrix e)⁻¹ *
            advDiffMatrix ε (β 1) 1 (le_rfl) e ≠ 0 := by
  let e : Fin 1 → W1p volume unitCubeDomain 2 := fun _ ↦ spaceTimeBubbleW1p
  have hval_ae :
      W1p.value spaceTimeBubbleW1p =ᵐ[volume.restrict unitCubeDomain] spaceTimeBubbleFun :=
    value_w1pOfSmoothOnBounded_ae _ _
  have hgrad_ae :
      W1p.gradient spaceTimeBubbleW1p =ᵐ[volume.restrict unitCubeDomain]
        gradient spaceTimeBubbleFun :=
    gradient_w1pOfSmoothOnBounded_ae _ _
  have hM : IsUnit (massMatrix e) := by
    have hval_ne : W1p.value spaceTimeBubbleW1p ≠ 0 := by
      intro hzero
      have hae : spaceTimeBubbleFun =ᵐ[volume.restrict (unitCubeDomain : Set SpaceTimePoint)] 0 :=
        hval_ae.symm.trans
          (hzero ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (unitCubeDomain : Set SpaceTimePoint)))
      have hall := ae_eq_zero_of_continuousOn_open
        contDiff_spaceTimeBubbleFun.continuous.continuousOn hae
      have h0 := hall _ (mem_unitCubeDomain (a := 1 / 2) (b := 1 / 2) (c := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      norm_num [spaceTimeBubbleFun] at h0
    have hdet : (massMatrix e).det ≠ 0 := by
      rw [Matrix.det_fin_one, massMatrix_apply, real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hval_ne)
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  refine ⟨e, 1, 0, hM, fun heq ↦ ?_⟩
  have hinv := ((kStiffMatrix_sub_proj_eq_zero_iff hM 1 0).mp heq 0).1
  rw [Uₕ_def, Submodule.mem_span_range_iff_exists_fun ℝ] at hinv
  obtain ⟨c, hc⟩ := hinv
  rw [Fin.sum_univ_one, advDiffOpX_apply, PiLp.zero_apply, zero_smul, add_zero] at hc
  have hgrad0 : ∀ p : SpaceTimePoint,
      (gradient spaceTimeBubbleFun p).ofLp 0 =
        (1 - 2 * p 0) * (p 1 * (1 - p 1)) * (p 2 * (1 - p 2)) := by
    intro p
    have hd1 : HasDerivAt
        (fun s : ℝ ↦ spaceTimeBubbleFun (p + s • EuclideanSpace.single 0 (1 : ℝ)))
        ((1 - 2 * p 0) * (p 1 * (1 - p 1)) * (p 2 * (1 - p 2))) 0 := by
      have heq_s :
          (fun s : ℝ ↦ spaceTimeBubbleFun (p + s • EuclideanSpace.single 0 (1 : ℝ))) =
            fun s : ℝ ↦ ((p 0 + s) * (1 - (p 0 + s))) *
              ((p 1 * (1 - p 1)) * (p 2 * (1 - p 2))) := by
        ext s
        simp [spaceTimeBubbleFun, mul_assoc]
      rw [heq_s]
      have hs0 : HasDerivAt (fun s : ℝ ↦ (p 0 + s) * (1 - (p 0 + s))) (1 - 2 * p 0) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ p 0 + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
        convert hlin.mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hlin) using 1
        simp; ring
      convert hs0.mul_const ((p 1 * (1 - p 1)) * (p 2 * (1 - p 2))) using 1
      ring
    have hdiff : DifferentiableAt ℝ spaceTimeBubbleFun p :=
      (contDiff_spaceTimeBubbleFun.differentiable (by simp)) p
    have hline :
        lineDeriv ℝ spaceTimeBubbleFun p (EuclideanSpace.single 0 (1 : ℝ)) =
          (1 - 2 * p 0) * (p 1 * (1 - p 1)) * (p 2 * (1 - p 2)) := by
      simpa [lineDeriv, zero_smul, add_zero] using hd1.deriv
    rw [hdiff.lineDeriv_eq_fderiv, ← inner_gradient_left, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul] at hline
    exact hline
  dsimp only [e] at hc
  have hc_ae :
      ((c 0 • W1p.value spaceTimeBubbleW1p : L2ΩT unitCubeDomain) : SpaceTimePoint → ℝ) =ᵐ[
        volume.restrict (unitCubeDomain : Set SpaceTimePoint)]
        (((-1 : ℝ) • w1pPartialL volume unitCubeDomain 0 spaceTimeBubbleW1p :
          L2ΩT unitCubeDomain) : SpaceTimePoint → ℝ) :=
    Filter.EventuallyEq.of_eq
      (congrArg (fun u : L2ΩT unitCubeDomain ↦ (u : SpaceTimePoint → ℝ)) hc)
  have hae_eq :
      (fun p : SpaceTimePoint ↦
        c 0 * spaceTimeBubbleFun p +
          (1 - 2 * p 0) * (p 1 * (1 - p 1)) * (p 2 * (1 - p 2))) =ᵐ[
        volume.restrict (unitCubeDomain : Set SpaceTimePoint)] 0 := by
    filter_upwards [hc_ae, Lp.coeFn_smul (c 0) (W1p.value spaceTimeBubbleW1p),
      Lp.coeFn_smul (-1 : ℝ) (w1pPartialL volume unitCubeDomain 0 spaceTimeBubbleW1p),
      hval_ae, w1pPartialL_apply_ae 0 spaceTimeBubbleW1p, hgrad_ae] with p hpc hsm1 hsm2 hv hp hg
    rw [hsm1, hsm2] at hpc
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, Pi.zero_apply] at hpc ⊢
    rw [hv, hp, hg, hgrad0] at hpc
    linarith
  have hcont : Continuous
      (fun p : SpaceTimePoint ↦
        c 0 * spaceTimeBubbleFun p +
          (1 - 2 * p 0) * (p 1 * (1 - p 1)) * (p 2 * (1 - p 2))) := by
    have heq :
        (fun p : SpaceTimePoint ↦
          c 0 * spaceTimeBubbleFun p +
            (1 - 2 * p 0) * (p 1 * (1 - p 1)) * (p 2 * (1 - p 2))) =
        fun p ↦
          c 0 * spaceTimeBubbleFun p +
            (1 - 2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) p) *
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) p *
                (1 - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) p)) *
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) p *
                (1 - EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) p)) := rfl
    rw [heq]
    have hcb := contDiff_spaceTimeBubbleFun.continuous
    fun_prop
  have hall := ae_eq_zero_of_continuousOn_open hcont.continuousOn hae_eq
  have h1 := hall _ (mem_unitCubeDomain (a := 1 / 2) (b := 1 / 2) (c := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := hall _ (mem_unitCubeDomain (a := 1 / 4) (b := 1 / 2) (c := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num [spaceTimeBubbleFun] at h1 h2
  linarith

end AdvectionDiffusionSchurDefect

/-! ### 3. Stiffness Matrix Identity `A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ = S` (`L816–880`)
and `\eqref{eq:matrices}` Misprint (`L513–514`) -/

section StiffnessFactorization

variable {ΩT : Opens SpaceTimePoint} {N : ℕ}

/-- Identification `A_γ = L_γ(-1, 0)` of the partial derivative matrix with the pure-diffusion
advection-diffusion matrix at `ε = -1`, `β_c = 0`. -/
theorem derivMatrix_eq_advDiffMatrix (γ : Fin 3) (e : Fin N → W1p volume ΩT 2) :
    derivMatrix γ e = advDiffMatrix (-1) 0 γ le_rfl e := by
  ext i j
  simp [derivMatrix_apply, advDiffMatrix_apply, advDiffCompOp_apply]

/-- **Space-time stiffness matrix factorization (`L816–880`)**: Whenever `massMatrix e` is
invertible, each `A_γ` is skew-symmetric (`A_γᵀ = -A_γ`, corresponding to vanishing boundary terms
in integration by parts), and `∂_γ(U_h) ⊆ U_h`, we have
`A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ = S`. -/
theorem spaceTimeStiffMatrix_eq_sum_deriv_mul_inv_mul_transpose
    {e : Fin N → W1p volume ΩT 2} (hM : IsUnit (massMatrix e))
    (hskew : ∀ γ : Fin 3, (derivMatrix γ e)ᵀ = -derivMatrix γ e)
    (hinv : ∀ γ : Fin 3, ∀ j : Fin N, w1pPartialL volume ΩT γ (e j) ∈ Uₕ e) :
    derivMatrix 0 e * (massMatrix e)⁻¹ * (derivMatrix 0 e)ᵀ +
        derivMatrix 1 e * (massMatrix e)⁻¹ * (derivMatrix 1 e)ᵀ +
        derivMatrix 2 e * (massMatrix e)⁻¹ * (derivMatrix 2 e)ᵀ =
      spaceTimeStiffMatrix e := by
  have hterm : ∀ γ : Fin 3,
      derivMatrix γ e * (massMatrix e)⁻¹ * (derivMatrix γ e)ᵀ =
        Matrix.gramMass (w1pPartialL volume ΩT γ).toLinearMap e := by
    intro γ
    ext i j
    have h1 :
        (derivMatrix γ e * (massMatrix e)⁻¹ * (derivMatrix γ e)ᵀ) i j =
          dotProduct (Pi.single (M := fun _ : Fin N ↦ ℝ) i 1)
            (((derivMatrix γ e)ᵀ * (massMatrix e)⁻¹ * derivMatrix γ e) *ᵥ
              (Pi.single (M := fun _ : Fin N ↦ ℝ) j 1)) := by
      have hskew_eq :
          derivMatrix γ e * (massMatrix e)⁻¹ * (derivMatrix γ e)ᵀ =
            (derivMatrix γ e)ᵀ * (massMatrix e)⁻¹ * derivMatrix γ e := by
        calc derivMatrix γ e * (massMatrix e)⁻¹ * (derivMatrix γ e)ᵀ
            = (-(derivMatrix γ e)ᵀ) * (massMatrix e)⁻¹ * (-derivMatrix γ e) := by
                rw [hskew γ, neg_neg]
          _ = (derivMatrix γ e)ᵀ * (massMatrix e)⁻¹ * derivMatrix γ e := by
                simp
      rw [hskew_eq]
      simp [dotProduct, Pi.single_apply]
    rw [h1, derivMatrix_eq_advDiffMatrix, dotProduct_mulVec_advDiffMatrix_transpose_inv_mul hM]
    have hsum_j :
        advDiffCompOp (-1) 0 γ
            (∑ k : Fin N, (Pi.single (M := fun _ : Fin N ↦ ℝ) j 1) k • e (Fin.castLE le_rfl k)) =
          w1pPartialL volume ΩT γ (e j) := by
      simp [advDiffCompOp_apply]
    have hsum_i :
        advDiffCompOp (-1) 0 γ
            (∑ k : Fin N, (Pi.single (M := fun _ : Fin N ↦ ℝ) i 1) k • e (Fin.castLE le_rfl k)) =
          w1pPartialL volume ΩT γ (e i) := by
      simp [advDiffCompOp_apply]
    rw [hsum_j, hsum_i, (Uₕ e).starProjection_eq_self_iff.mpr (hinv γ j),
      (Uₕ e).starProjection_eq_self_iff.mpr (hinv γ i), Matrix.gramMass_apply,
      ContinuousLinearMap.coe_coe]
  rw [hterm 0, hterm 1, hterm 2, spaceTimeStiffMatrix_eq_sum_gramMass, Fin.sum_univ_three]

private def squareTwoPi : Opens SpacePoint where
  carrier := {x | ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < 2 * Real.pi}
  is_open' := by
    have hEq :
        {x : SpacePoint | ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < 2 * Real.pi} =
          ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Ioo (0 : ℝ) (2 * Real.pi) := by
      ext x; simp [mem_Ioo]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

private lemma isBounded_squareTwoPi : Bornology.IsBounded (squareTwoPi : Set SpacePoint) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt 2 * (2 * Real.pi), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have h0 := hx 0
  have h1 := hx 1
  have hb0 : ‖x 0‖ ^ 2 ≤ (2 * Real.pi) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [h0.1, h0.2]
  have hb1 : ‖x 1‖ ^ 2 ≤ (2 * Real.pi) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [h1.1, h1.2]
  calc Real.sqrt (∑ i : Fin 2, ‖x i‖ ^ 2)
      ≤ Real.sqrt (2 * (2 * Real.pi) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [Fin.sum_univ_two]
          linarith
    _ = Real.sqrt 2 * (2 * Real.pi) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hpi]

private def cubeTwoPiDomain : Opens SpaceTimePoint :=
  spaceTimeDomain squareTwoPi (2 * Real.pi)

private lemma isBounded_cubeTwoPiDomain :
    Bornology.IsBounded (cubeTwoPiDomain : Set SpaceTimePoint) :=
  isBounded_spaceTimeDomain isBounded_squareTwoPi (2 * Real.pi)

private lemma cubeTwoPiDomain_eq :
    (cubeTwoPiDomain : Set SpaceTimePoint) =
      {p : SpaceTimePoint | ∀ i : Fin 3, 0 < p i ∧ p i < 2 * Real.pi} := by
  ext p
  simp only [cubeTwoPiDomain, SetLike.mem_coe, mem_spaceTimeDomain_iff, squareTwoPi, Opens.coe_mk]
  refine ⟨fun ⟨hxy, ht0, ht1⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, h 2⟩⟩
  · fin_cases i <;> [exact hxy 0; exact hxy 1; exact ⟨ht0, ht1⟩]
  · fin_cases i <;> [exact h 0; exact h 1]

private noncomputable def coord0W1p {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    W1p volume cubeTwoPiDomain 2 :=
  w1pOfSmoothOnBounded isBounded_cubeTwoPiDomain
    (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)

private lemma partial_coord0W1p {f f' : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hf' : ContDiff ℝ ⊤ f')
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (γ : Fin 3) :
    w1pPartialL volume cubeTwoPiDomain γ (coord0W1p hf) =
      if γ = 0 then W1p.value (coord0W1p hf') else 0 := by
  have hgrad : ∀ p : SpaceTimePoint,
      gradient (f ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p =
        f' (p 0) • EuclideanSpace.single 0 (1 : ℝ) := by
    intro p
    have hfd : HasFDerivAt (f ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))
        (f' (p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
      (hd (p 0)).comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    ext j
    have hin :
        ⟪gradient (f ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p,
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
          fderiv ℝ (f ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p
            (EuclideanSpace.single j (1 : ℝ)) :=
      inner_gradient_left
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, hfd.fderiv] at hin
    rw [hin]
    fin_cases j <;> simp
  dsimp only [coord0W1p]
  fin_cases γ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, one_ne_zero,
      Fin.reduceEq] <;>
    ext1
  · filter_upwards [w1pPartialL_apply_ae 0
        (w1pOfSmoothOnBounded isBounded_cubeTwoPiDomain
          (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)),
      gradient_w1pOfSmoothOnBounded_ae isBounded_cubeTwoPiDomain
        (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff),
      value_w1pOfSmoothOnBounded_ae isBounded_cubeTwoPiDomain
        (hf'.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)] with p hp hg hv
    rw [hp, hg, hgrad p, hv]
    simp
  · filter_upwards [w1pPartialL_apply_ae 1
        (w1pOfSmoothOnBounded isBounded_cubeTwoPiDomain
          (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)),
      gradient_w1pOfSmoothOnBounded_ae isBounded_cubeTwoPiDomain
        (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff),
      Lp.coeFn_zero ℝ 2 (volume.restrict (cubeTwoPiDomain : Set SpaceTimePoint))] with p hp hg h0
    rw [hp, hg, hgrad p, h0]
    simp
  · filter_upwards [w1pPartialL_apply_ae 2
        (w1pOfSmoothOnBounded isBounded_cubeTwoPiDomain
          (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)),
      gradient_w1pOfSmoothOnBounded_ae isBounded_cubeTwoPiDomain
        (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff),
      Lp.coeFn_zero ℝ 2 (volume.restrict (cubeTwoPiDomain : Set SpaceTimePoint))] with p hp hg h0
    rw [hp, hg, hgrad p, h0]
    simp

private def sep3 (f₀ f₁ f₂ : ℝ → ℝ) : Fin 3 → ℝ → ℝ
  | 0 => f₀
  | 1 => f₁
  | 2 => f₂

private lemma setIntegral_cubeTwoPi_sep (g : Fin 3 → ℝ → ℝ) :
    ∫ p in (cubeTwoPiDomain : Set SpaceTimePoint), ∏ i : Fin 3, g i (p i) =
      ∏ i : Fin 3, ∫ t in (0 : ℝ)..2 * Real.pi, g i t := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hpre :
      (WithLp.toLp 2 : (Fin 3 → ℝ) → SpaceTimePoint) ⁻¹'
          (cubeTwoPiDomain : Set SpaceTimePoint) =
        Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi) := by
    ext x
    rw [Set.mem_preimage, cubeTwoPiDomain_eq]
    simp [Set.mem_pi, mem_Ioo]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding, hpre]
  have hind :
      (fun x : Fin 3 → ℝ ↦
        (Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)).indicator
          (fun y ↦ ∏ i : Fin 3, g i (y i)) x) =
      fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, (Ioo (0 : ℝ) (2 * Real.pi)).indicator (g i) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi fun _ : Fin 3 ↦ Ioo (0 : ℝ) (2 * Real.pi)
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) (g i)).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo), hind,
    integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hpi]

private lemma inner_coord0W1p {f g : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ⟪W1p.value (coord0W1p hf), W1p.value (coord0W1p hg)⟫_ℝ =
      4 * Real.pi ^ 2 * ∫ t in (0 : ℝ)..2 * Real.pi, f t * g t := by
  rw [L2.inner_def]
  dsimp only [coord0W1p]
  have hae :
      (fun p : SpaceTimePoint ↦
        ⟪W1p.value (w1pOfSmoothOnBounded isBounded_cubeTwoPiDomain
            (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)) p,
          W1p.value (w1pOfSmoothOnBounded isBounded_cubeTwoPiDomain
            (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)) p⟫_ℝ) =ᵐ[
        volume.restrict (cubeTwoPiDomain : Set SpaceTimePoint)]
      fun p : SpaceTimePoint ↦
        ∏ i : Fin 3, sep3 (fun t ↦ f t * g t) (fun _ ↦ 1) (fun _ ↦ 1) i (p i) := by
    filter_upwards [value_w1pOfSmoothOnBounded_ae isBounded_cubeTwoPiDomain
        (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff),
      value_w1pOfSmoothOnBounded_ae isBounded_cubeTwoPiDomain
        (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)] with p hfp hgp
    rw [hfp, hgp]
    simp [sep3, Fin.prod_univ_three, mul_comm]
  rw [integral_congr_ae hae, setIntegral_cubeTwoPi_sep, Fin.prod_univ_three]
  simp only [sep3, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

private noncomputable def trigCosW1p : W1p volume cubeTwoPiDomain 2 :=
  coord0W1p Real.contDiff_cos

private noncomputable def trigSinW1p : W1p volume cubeTwoPiDomain 2 :=
  coord0W1p Real.contDiff_sin

private lemma partial_trigCosW1p (γ : Fin 3) :
    w1pPartialL volume cubeTwoPiDomain γ trigCosW1p =
      if γ = 0 then -W1p.value trigSinW1p else 0 := by
  rw [trigCosW1p, partial_coord0W1p Real.contDiff_cos Real.contDiff_sin.neg
    (fun x ↦ Real.hasDerivAt_cos x)]
  split_ifs with hγ
  · dsimp only [trigSinW1p, coord0W1p]
    ext1
    filter_upwards [Lp.coeFn_neg
        (W1p.value (w1pOfSmoothOnBounded isBounded_cubeTwoPiDomain
          (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff))),
      value_w1pOfSmoothOnBounded_ae isBounded_cubeTwoPiDomain
        (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff),
      value_w1pOfSmoothOnBounded_ae isBounded_cubeTwoPiDomain
        (Real.contDiff_sin.neg.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)]
      with p hn hs hns
    rw [hn, Pi.neg_apply, hs, hns]
    simp
  · rfl

private lemma partial_trigSinW1p (γ : Fin 3) :
    w1pPartialL volume cubeTwoPiDomain γ trigSinW1p =
      if γ = 0 then W1p.value trigCosW1p else 0 :=
  partial_coord0W1p Real.contDiff_sin Real.contDiff_cos (fun x ↦ Real.hasDerivAt_sin x) γ

private lemma inner_trigCos_trigCos :
    ⟪W1p.value trigCosW1p, W1p.value trigCosW1p⟫_ℝ = 4 * Real.pi ^ 3 := by
  rw [trigCosW1p, inner_coord0W1p]
  simp only [← sq, integral_cos_sq, sub_zero, Real.sin_two_pi, Real.sin_zero, mul_zero]
  ring

private lemma inner_trigSin_trigSin :
    ⟪W1p.value trigSinW1p, W1p.value trigSinW1p⟫_ℝ = 4 * Real.pi ^ 3 := by
  rw [trigSinW1p, inner_coord0W1p]
  simp only [← sq, integral_sin_sq, sub_zero, Real.sin_two_pi, Real.sin_zero, zero_mul]
  ring

private lemma inner_trigSin_trigCos :
    ⟪W1p.value trigSinW1p, W1p.value trigCosW1p⟫_ℝ = 0 := by
  rw [trigSinW1p, trigCosW1p, inner_coord0W1p, integral_sin_mul_cos₁]
  simp only [Real.sin_two_pi, Real.sin_zero]
  ring

private lemma inner_trigCos_trigSin :
    ⟪W1p.value trigCosW1p, W1p.value trigSinW1p⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_trigSin_trigCos

private noncomputable def trigBasis : Fin 2 → W1p volume cubeTwoPiDomain 2
  | 0 => trigCosW1p
  | 1 => trigSinW1p

/-- **Non-vacuous witness on `(0, 2π)³` for `S = A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ` and
discrepancy witness for `\eqref{eq:matrices}` (`L513–514`)**: On `(0, 2π)³` with `N = 2` basis
`e = ![cos(x), sin(x)]`, `massMatrix e = (4π³) I₂` is invertible, each `A_γ` is skew-symmetric,
`∂_γ(U_h) ⊆ U_h`, and `A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ = S`, whereas
`A_x + A_y + A_t ≠ S` (documenting the typographical misprint in `\eqref{eq:matrices}`
`L513–514`). -/
theorem exists_stiffMatrix_deriv_factorization_witness :
    ∃ (Ω : Opens SpacePoint) (T : ℝ)
      (e : Fin 2 → W1p volume (spaceTimeDomain Ω T) 2),
      IsUnit (massMatrix e) ∧
        (∀ γ : Fin 3, (derivMatrix γ e)ᵀ = -derivMatrix γ e) ∧
        (∀ γ : Fin 3, ∀ j : Fin 2, w1pPartialL volume (spaceTimeDomain Ω T) γ (e j) ∈ Uₕ e) ∧
        derivMatrix 0 e * (massMatrix e)⁻¹ * (derivMatrix 0 e)ᵀ +
          derivMatrix 1 e * (massMatrix e)⁻¹ * (derivMatrix 1 e)ᵀ +
          derivMatrix 2 e * (massMatrix e)⁻¹ * (derivMatrix 2 e)ᵀ =
          spaceTimeStiffMatrix e ∧
        derivMatrix 0 e + derivMatrix 1 e + derivMatrix 2 e ≠ spaceTimeStiffMatrix e := by
  have hM_eq : massMatrix trigBasis = (4 * Real.pi ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [trigBasis, Fin.zero_eta, Fin.mk_one, massMatrix_apply, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
        inner_trigCos_trigCos, inner_trigSin_trigSin, inner_trigSin_trigCos,
        inner_trigCos_trigSin]
  have hpi3 : (4 * Real.pi ^ 3 : ℝ) ≠ 0 := by positivity
  have hM : IsUnit (massMatrix trigBasis) := by
    rw [hM_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one]
    exact Ne.isUnit (pow_ne_zero 2 hpi3)
  have hskew : ∀ γ : Fin 3, (derivMatrix γ trigBasis)ᵀ = -derivMatrix γ trigBasis := by
    intro γ
    fin_cases γ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [trigBasis, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.transpose_apply,
        Matrix.neg_apply, derivMatrix_apply, partial_trigCosW1p, partial_trigSinW1p, ↓reduceIte,
        one_ne_zero, Fin.reduceEq, inner_neg_left, inner_zero_left, neg_zero, neg_neg,
        inner_trigCos_trigCos, inner_trigSin_trigSin, inner_trigSin_trigCos,
        inner_trigCos_trigSin]
  have hinv : ∀ γ : Fin 3, ∀ j : Fin 2,
      w1pPartialL volume cubeTwoPiDomain γ (trigBasis j) ∈ Uₕ trigBasis := by
    intro γ j
    have hmem0 : W1p.value trigCosW1p ∈ Uₕ trigBasis := Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
    have hmem1 : W1p.value trigSinW1p ∈ Uₕ trigBasis := Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
    fin_cases γ <;> fin_cases j
    · simpa [trigBasis, partial_trigCosW1p] using (Uₕ trigBasis).neg_mem hmem1
    · simpa [trigBasis, partial_trigSinW1p] using hmem0
    · simp [trigBasis, partial_trigCosW1p]
    · simp [trigBasis, partial_trigSinW1p]
    · simp [trigBasis, partial_trigCosW1p]
    · simp [trigBasis, partial_trigSinW1p]
  have hfact := spaceTimeStiffMatrix_eq_sum_deriv_mul_inv_mul_transpose hM hskew hinv
  have hne :
      derivMatrix 0 trigBasis + derivMatrix 1 trigBasis + derivMatrix 2 trigBasis ≠
        spaceTimeStiffMatrix trigBasis := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have hS00 : spaceTimeStiffMatrix trigBasis 0 0 = 4 * Real.pi ^ 3 := by
      rw [spaceTimeStiffMatrix_eq_sum_gramMass]
      simp only [trigBasis, Fin.sum_univ_three, Matrix.sum_apply, Matrix.gramMass_apply,
        ContinuousLinearMap.coe_coe, partial_trigCosW1p, ↓reduceIte, one_ne_zero, Fin.reduceEq,
        inner_zero_left, inner_neg_left, inner_neg_right, neg_neg, inner_trigSin_trigSin,
        add_zero]
    have hA00 :
        (derivMatrix 0 trigBasis + derivMatrix 1 trigBasis + derivMatrix 2 trigBasis) 0 0 = 0 :=
      by simp [trigBasis, derivMatrix_apply, partial_trigCosW1p, inner_trigSin_trigCos]
    rw [hA00, hS00] at h00
    exact hpi3 h00.symm
  exact ⟨squareTwoPi, 2 * Real.pi, trigBasis, hM, hskew, hinv, hfact, hne⟩

end StiffnessFactorization

end Papers.arxiv_2306_16514
