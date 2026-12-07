/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Toward a certified
   greedy Loewner framework with minimal sampling", arXiv:2303.01015v3,
   https://arxiv.org/abs/2303.01015v3, DOI: https://doi.org/10.1007/s10444-023-10091-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BarycentricRational
public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic

import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Descriptor LTI Transfer Functions, Matrix Barycentric Formats, and Error Criteria

This module develops the foundational descriptor system, matrix-valued barycentric rational
representation, linearized Loewner/MRI fitting, and ideal error/residual theory for
frequency-domain rational model order reduction:

1. **Descriptor LTI system and resolvent identities**:
   `pencilResolvent` ($\Phi(z) = (zE - A)^{-1}$), `stateTransfer` ($G(z) = \Phi(z)B$),
   identification of $G$ as the $C = I_n$ specialization of `Matrix.pencilTransfer`,
   frequency-domain unique solvability of descriptor LTI systems, and resolvent
   divided-difference identities.
2. **Matrix-valued rational and barycentric formats**:
   basis-expanded rational evaluation `basisRationalEval`, general barycentric evaluation
   `barycentricGeneralEval` with removable-discontinuity limits at support points, and
   interpolatory barycentric evaluation `barycentricInterpEval` with exact support interpolation,
   left/right matrix-multiplication linearity, and a two-way equivalence with type
   $[S - 1 / S - 1]$ interpolating matrix rational functions.
3. **SISO/MIMO Loewner and MRI fitting objectives**:
   Frobenius-norm linearized Loewner objective `mimoLoewnerObjective`, existence of unit-norm
   global minimizers, SISO exact zero-residual specialization via `Complex.loewnerMatrix`, and
   Minimal Rational Interpolation `mriObjective` including the spurious zero-minimum phenomenon
   when $pm < S$.
4. **Adjusted relative error and state relative residual**:
   `adjustedRelError`, continuous supremum `maxAdjustedRelErrorOn`, discrete grid maximum
   `gridMaxAdjustedRelError`, pole blowup of the ideal relative error (both abstractly and
   instantiated for `barycentricInterpEval`), and state residual `stateResidual` / relative
   residual `stateRelResidual`.

## Main declarations

All local declarations live in `namespace Papers.arxiv_2303_01015`:

* `pencilResolvent`, `stateTransfer`, `lti_descriptor_system_iff`,
  `smul_pencilResolvent_mul_stateTransfer`, `smul_mul_pencilResolvent_mul_stateTransfer`:
  descriptor LTI resolvent, state transfer function, unique frequency-domain solvability, and
  divided-difference identities.
* `basisRationalEval`, `barycentricMatrixNum`, `barycentricGeneralEval`,
  `tendsto_barycentricDen_inv_smul_barycentricMatrixNum_support`,
  `continuousAt_barycentricGeneralEval_support`: basis-expanded and general matrix barycentric
  rational formats with removable-singularity elimination.
* `barycentricInterpEval`, `mul_barycentricInterpEval`, `barycentricInterpEval_mul`,
  `barycentricInterpEval_eq_poly_quotient`, `exists_barycentric_weights_of_poly_interp`:
  interpolatory matrix barycentric expansion, matrix-multiplication linearity, and
  characterization of interpolating type $[S-1/S-1]$ matrix rational functions.
* `mimoLoewnerObjective`, `exists_unit_minimizer_mimoLoewnerObjective`,
  `mimoLoewnerObjective_fin_one_eq`, `exists_unit_mimoLoewnerObjective_eq_zero_fin_one`,
  `mriObjective`, `exists_unit_minimizer_mriObjective`,
  `exists_unit_mriObjective_eq_zero_of_card_mul_lt`: MIMO/SISO Loewner and MRI fitting
  objectives, minimizer attainment, and spurious nullspace solutions.
* `adjustedRelError`, `maxAdjustedRelErrorOn`, `gridMaxAdjustedRelError`,
  `tendsto_adjustedRelError_atTop_of_tendsto_norm_atTop`,
  `tendsto_norm_barycentricInterpEval_atTop_of_den_eq_zero`,
  `not_bddAbove_adjustedRelError_barycentricInterpEval_of_pole`, `stateResidual`,
  `stateRelResidual`, `stateRelResidual_stateTransfer`: $\delta$-adjusted relative error,
  discrete/continuous termination criteria, surrogate pole blowup, and state relative residual.

## Source correspondence

Corresponds to `arXiv:2303.01015v3` (`paper.tex`),
Section 2 and Subsection 2.1, under standard Lean
axioms:

* `\label{eq:lti}`, `\label{eq:ltit}`: `pencilResolvent`, `stateTransfer`,
  `pencilTransfer_eq_mul_stateTransfer`, `pencilTransfer_one_C`, `lti_descriptor_system_iff`,
  `smul_pencilResolvent_mul_stateTransfer`, `smul_mul_pencilResolvent_mul_stateTransfer`.
* `\label{eq:rational}`: `basisRationalEval`.
* `\label{eq:baryval}`: `barycentricMatrixNum`, `barycentricGeneralEval`,
  `barycentricGeneralEval_of_forall_ne`, `barycentricGeneralEval_support`,
  `tendsto_barycentricDen_inv_smul_barycentricMatrixNum_support`,
  `continuousAt_barycentricGeneralEval_support`.
* `\label{eq:baryint}`: `barycentricInterpEval`, `barycentricInterpEval_support`,
  `barycentricInterpEval_of_notMem_range`, `mul_barycentricInterpEval`,
  `barycentricInterpEval_mul`, `barycentricInterpEval_eq_poly_quotient`,
  `exists_barycentric_weights_of_poly_interp`.
* `\label{eq:mimolf}`: `mimoLoewnerObjective`, `exists_unit_minimizer_mimoLoewnerObjective`,
  `mimoLoewnerObjective_fin_one_eq`, `exists_unit_mimoLoewnerObjective_eq_zero_fin_one`,
  `mriObjective`, `exists_unit_minimizer_mriObjective`,
  `exists_unit_mriObjective_eq_zero_of_card_mul_lt`.
* `\label{sec:ideal}`, `\label{eq:termination}`: `adjustedRelError`,
  `adjustedRelError_barycentricInterpEval_support`, `maxAdjustedRelErrorOn`,
  `gridMaxAdjustedRelError`, `gridMaxAdjustedRelError_lt_iff`,
  `tendsto_adjustedRelError_atTop_of_tendsto_norm_atTop`,
  `not_bddAbove_adjustedRelError_of_tendsto_norm_atTop`,
  `tendsto_norm_barycentricInterpEval_atTop_of_den_eq_zero`,
  `not_bddAbove_adjustedRelError_barycentricInterpEval_of_pole`.
* `\label{eq:residual}`: `stateResidual`, `stateRelResidual`, `stateResidual_stateTransfer`,
  `stateRelResidual_stateTransfer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01015

open Filter Matrix Polynomial Set Topology

/-! ### 1. Descriptor LTI System and Resolvent Identities -/

section DescriptorLTI

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Resolvent matrix `(z • E - A)⁻¹` of a descriptor matrix pencil `(E, A)` at frequency `z`. -/
noncomputable def pencilResolvent (E A : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (z • E - A)⁻¹

/-- Definitional formula for `pencilResolvent`. -/
theorem pencilResolvent_def (E A : Matrix n n ℂ) (z : ℂ) :
    pencilResolvent E A z = (z • E - A)⁻¹ := by rfl

/-- Entrywise formula for `pencilResolvent`. -/
@[simp, grind =]
theorem pencilResolvent_apply (E A : Matrix n n ℂ) (z : ℂ) (i j : n) :
    pencilResolvent E A z i j = (z • E - A)⁻¹ i j := by rfl

/-- When `z • E - A` is a unit, `(z • E - A) * pencilResolvent E A z = 1`. -/
theorem sub_mul_pencilResolvent {E A : Matrix n n ℂ} {z : ℂ} (hz : IsUnit (z • E - A)) :
    (z • E - A) * pencilResolvent E A z = 1 := by
  rw [pencilResolvent_def]
  exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hz)

/-- When `z • E - A` is a unit, `pencilResolvent E A z * (z • E - A) = 1`. -/
theorem pencilResolvent_mul_sub {E A : Matrix n n ℂ} {z : ℂ} (hz : IsUnit (z • E - A)) :
    pencilResolvent E A z * (z • E - A) = 1 := by
  rw [pencilResolvent_def]
  exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hz)

/-- State transfer function `G(z) = (z • E - A)⁻¹ * B` of a descriptor LTI system `(E, A, B)`. -/
noncomputable def stateTransfer (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (z : ℂ) :
    Matrix n m ℂ :=
  (z • E - A)⁻¹ * B

/-- Definitional formula for `stateTransfer`. -/
theorem stateTransfer_def (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (z : ℂ) :
    stateTransfer E A B z = (z • E - A)⁻¹ * B := by rfl

/-- Entrywise formula for `stateTransfer`. -/
@[simp, grind =]
theorem stateTransfer_apply (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (z : ℂ) (i : n) (j : m) :
    stateTransfer E A B z i j = ((z • E - A)⁻¹ * B) i j := by rfl

/-- The state transfer function vanishes when `B = 0`. -/
@[simp, grind =]
theorem stateTransfer_zero_B (E A : Matrix n n ℂ) (z : ℂ) :
    stateTransfer E A (0 : Matrix n m ℂ) z = 0 := by
  simp [stateTransfer_def]

/-- Factorization of `stateTransfer` through `pencilResolvent`. -/
theorem stateTransfer_eq_pencilResolvent_mul (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (z : ℂ) :
    stateTransfer E A B z = pencilResolvent E A z * B := by rfl

/-- When `z • E - A` is a unit, `(z • E - A) * stateTransfer E A B z = B`. -/
theorem sub_mul_stateTransfer {E A : Matrix n n ℂ} (B : Matrix n m ℂ) {z : ℂ}
    (hz : IsUnit (z • E - A)) :
    (z • E - A) * stateTransfer E A B z = B := by
  rw [stateTransfer_eq_pencilResolvent_mul, ← Matrix.mul_assoc, sub_mul_pencilResolvent hz,
    Matrix.one_mul]

/-- If `z • E - A` is a unit and `B ≠ 0`, then `stateTransfer E A B z ≠ 0`. -/
theorem stateTransfer_ne_zero_of_ne_zero {E A : Matrix n n ℂ} {B : Matrix n m ℂ} {z : ℂ}
    (hz : IsUnit (z • E - A)) (hB : B ≠ 0) :
    stateTransfer E A B z ≠ 0 := by
  intro hG
  apply hB
  rw [← sub_mul_stateTransfer B hz, hG, Matrix.mul_zero]

/-- Output transfer function factorization `H(z) = C * G(z)`. -/
theorem pencilTransfer_eq_mul_stateTransfer (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (z : ℂ) :
    pencilTransfer E A B C z = C * stateTransfer E A B z := by
  rw [pencilTransfer_def, stateTransfer_def, Matrix.mul_assoc]

/-- Setting `C = 1` in `Matrix.pencilTransfer` recovers `stateTransfer`. -/
theorem pencilTransfer_one_C (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (z : ℂ) :
    pencilTransfer E A B (1 : Matrix n n ℂ) z = stateTransfer E A B z := by
  rw [pencilTransfer_eq_mul_stateTransfer, Matrix.one_mul]

/-- Frequency-domain unique solvability of the descriptor LTI system
`z • (E *ᵥ x) = A *ᵥ x + B *ᵥ u`, `y = C *ᵥ x` when `z • E - A` is invertible. -/
theorem lti_descriptor_system_iff [Fintype m]
    {E A : Matrix n n ℂ} {B : Matrix n m ℂ} {C : Matrix p n ℂ} {z : ℂ}
    (hz : IsUnit (z • E - A)) (u : m → ℂ) (x : n → ℂ) (y : p → ℂ) :
    (z • (E *ᵥ x) = A *ᵥ x + B *ᵥ u ∧ y = C *ᵥ x) ↔
      (x = stateTransfer E A B z *ᵥ u ∧ y = pencilTransfer E A B C z *ᵥ u) := by
  have hsub : (z • E - A) *ᵥ x = z • (E *ᵥ x) - A *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  constructor
  · rintro ⟨hx, hy⟩
    have hmul : (z • E - A) *ᵥ x = B *ᵥ u := by
      rw [hsub, hx, add_sub_cancel_left]
    have hx_eq : x = stateTransfer E A B z *ᵥ u := by
      calc
        x = (1 : Matrix n n ℂ) *ᵥ x := (one_mulVec x).symm
        _ = (pencilResolvent E A z * (z • E - A)) *ᵥ x := by
            rw [pencilResolvent_mul_sub hz]
        _ = pencilResolvent E A z *ᵥ ((z • E - A) *ᵥ x) := (mulVec_mulVec _ _ _).symm
        _ = pencilResolvent E A z *ᵥ (B *ᵥ u) := by rw [hmul]
        _ = stateTransfer E A B z *ᵥ u := by
            rw [stateTransfer_eq_pencilResolvent_mul, mulVec_mulVec]
    refine ⟨hx_eq, ?_⟩
    rw [hy, hx_eq, pencilTransfer_eq_mul_stateTransfer, mulVec_mulVec]
  · rintro ⟨hx, hy⟩
    have hmul : (z • E - A) *ᵥ x = B *ᵥ u := by
      rw [hx, mulVec_mulVec, sub_mul_stateTransfer B hz]
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_iff_eq_add', ← hsub, hmul]
    · rw [hy, hx, pencilTransfer_eq_mul_stateTransfer, mulVec_mulVec]

/-- Resolvent divided-difference identity for `stateTransfer`:
`(z - w) • (Φ(z) * E * G(w)) = G(w) - G(z)` when `z • E - A` and `w • E - A` are units. -/
theorem smul_pencilResolvent_mul_stateTransfer {E A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {z w : ℂ} (hz : IsUnit (z • E - A)) (hw : IsUnit (w • E - A)) :
    (z - w) • (pencilResolvent E A z * E * stateTransfer E A B w) =
      stateTransfer E A B w - stateTransfer E A B z := by
  have hzw : (z - w) • E = (z • E - A) - (w • E - A) := by
    rw [sub_smul]
    abel
  calc
    (z - w) • (pencilResolvent E A z * E * stateTransfer E A B w)
        = pencilResolvent E A z * ((z - w) • E) * stateTransfer E A B w := by
            rw [← Matrix.smul_mul, Matrix.mul_smul]
    _ = pencilResolvent E A z * ((z • E - A) - (w • E - A)) * stateTransfer E A B w := by
            rw [hzw]
    _ = (pencilResolvent E A z * (z • E - A)) * stateTransfer E A B w -
          pencilResolvent E A z * ((w • E - A) * stateTransfer E A B w) := by
            rw [Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc (pencilResolvent E A z) (w • E - A)]
    _ = (1 : Matrix n n ℂ) * stateTransfer E A B w - pencilResolvent E A z * B := by
            rw [pencilResolvent_mul_sub hz, sub_mul_stateTransfer B hw]
    _ = stateTransfer E A B w - stateTransfer E A B z := by
            rw [Matrix.one_mul, ← stateTransfer_eq_pencilResolvent_mul]

/-- Output transfer divided-difference identity:
`(z - w) • (C * Φ(z) * E * G(w)) = H(w) - H(z)` when `z • E - A` and `w • E - A` are units. -/
theorem smul_mul_pencilResolvent_mul_stateTransfer {E A : Matrix n n ℂ} {B : Matrix n m ℂ}
    (C : Matrix p n ℂ) {z w : ℂ} (hz : IsUnit (z • E - A)) (hw : IsUnit (w • E - A)) :
    (z - w) • (C * pencilResolvent E A z * E * stateTransfer E A B w) =
      pencilTransfer E A B C w - pencilTransfer E A B C z := by
  calc
    (z - w) • (C * pencilResolvent E A z * E * stateTransfer E A B w)
        = C * ((z - w) • (pencilResolvent E A z * E * stateTransfer E A B w)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_assoc]
    _ = C * (stateTransfer E A B w - stateTransfer E A B z) := by
            rw [smul_pencilResolvent_mul_stateTransfer hz hw]
    _ = pencilTransfer E A B C w - pencilTransfer E A B C z := by
            rw [Matrix.mul_sub, pencilTransfer_eq_mul_stateTransfer,
              pencilTransfer_eq_mul_stateTransfer]

end DescriptorLTI

/-! ### 2. Matrix-Valued Rational and Barycentric Formats -/

section MatrixRational

variable {p m k : Type*}

/-- Basis-expanded matrix-valued rational function
`H̃(z) = (∑ i, q_i φ_den_i(z))⁻¹ • ∑ i, φ_num_i(z) • P_i`. -/
noncomputable def basisRationalEval {M N : ℕ} (P_coeff : Fin (M + 1) → Matrix p m ℂ)
    (q_coeff : Fin (N + 1) → ℂ) (φ_num : Fin (M + 1) → ℂ → ℂ) (φ_den : Fin (N + 1) → ℂ → ℂ)
    (z : ℂ) : Matrix p m ℂ :=
  (∑ i, q_coeff i * φ_den i z)⁻¹ • ∑ i, φ_num i z • P_coeff i

/-- Definitional formula for `basisRationalEval`. -/
theorem basisRationalEval_def {M N : ℕ} (P_coeff : Fin (M + 1) → Matrix p m ℂ)
    (q_coeff : Fin (N + 1) → ℂ) (φ_num : Fin (M + 1) → ℂ → ℂ) (φ_den : Fin (N + 1) → ℂ → ℂ)
    (z : ℂ) :
    basisRationalEval P_coeff q_coeff φ_num φ_den z =
      (∑ i, q_coeff i * φ_den i z)⁻¹ • ∑ i, φ_num i z • P_coeff i := by rfl

/-- Entrywise formula for `basisRationalEval`. -/
@[simp, grind =]
theorem basisRationalEval_apply {M N : ℕ} (P_coeff : Fin (M + 1) → Matrix p m ℂ)
    (q_coeff : Fin (N + 1) → ℂ) (φ_num : Fin (M + 1) → ℂ → ℂ) (φ_den : Fin (N + 1) → ℂ → ℂ)
    (z : ℂ) (a : p) (b : m) :
    basisRationalEval P_coeff q_coeff φ_num φ_den z a b =
      (∑ i, q_coeff i * φ_den i z)⁻¹ * ∑ i, φ_num i z * P_coeff i a b := by
  simp [basisRationalEval_def, Matrix.sum_apply]

/-- Matrix barycentric numerator sum `∑ j, (z - ζ j)⁻¹ • P j`. -/
noncomputable def barycentricMatrixNum {r : ℕ} (ζ : Fin (r + 1) → ℂ)
    (P : Fin (r + 1) → Matrix p m ℂ) (z : ℂ) : Matrix p m ℂ :=
  ∑ j, (z - ζ j)⁻¹ • P j

/-- Definitional formula for `barycentricMatrixNum`. -/
theorem barycentricMatrixNum_def {r : ℕ} (ζ : Fin (r + 1) → ℂ)
    (P : Fin (r + 1) → Matrix p m ℂ) (z : ℂ) :
    barycentricMatrixNum ζ P z = ∑ j, (z - ζ j)⁻¹ • P j := by rfl

/-- Entrywise formula for `barycentricMatrixNum`. -/
@[simp, grind =]
theorem barycentricMatrixNum_apply {r : ℕ} (ζ : Fin (r + 1) → ℂ)
    (P : Fin (r + 1) → Matrix p m ℂ) (z : ℂ) (a : p) (b : m) :
    barycentricMatrixNum ζ P z a b = ∑ j, (z - ζ j)⁻¹ * P j a b := by
  simp [barycentricMatrixNum_def, Matrix.sum_apply]

/-- General matrix barycentric evaluation with removable-discontinuity elimination at support
points `ζ j`, evaluating entrywise via `Complex.barycentricEval`. -/
noncomputable def barycentricGeneralEval {r : ℕ} (ζ : Fin (r + 1) → ℂ)
    (P : Fin (r + 1) → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) (z : ℂ) : Matrix p m ℂ :=
  Matrix.of fun a b ↦ Complex.barycentricEval ζ (fun j ↦ P j a b / q j) q z

/-- Definitional formula for `barycentricGeneralEval`. -/
theorem barycentricGeneralEval_def {r : ℕ} (ζ : Fin (r + 1) → ℂ)
    (P : Fin (r + 1) → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) (z : ℂ) :
    barycentricGeneralEval ζ P q z =
      Matrix.of fun a b ↦ Complex.barycentricEval ζ (fun j ↦ P j a b / q j) q z := by rfl

/-- Entrywise formula for `barycentricGeneralEval`. -/
@[simp, grind =]
theorem barycentricGeneralEval_apply {r : ℕ} (ζ : Fin (r + 1) → ℂ)
    (P : Fin (r + 1) → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) (z : ℂ) (a : p) (b : m) :
    barycentricGeneralEval ζ P q z a b =
      Complex.barycentricEval ζ (fun j ↦ P j a b / q j) q z := by rfl

private lemma barycentricDen_inv_mul_matrixNum_entry {r : ℕ} (ζ : Fin (r + 1) → ℂ)
    (P : Fin (r + 1) → Matrix p m ℂ) {q : Fin (r + 1) → ℂ} (hq : ∀ j, q j ≠ 0)
    (z : ℂ) (a : p) (b : m) :
    ((Complex.barycentricDen ζ q z)⁻¹ • barycentricMatrixNum ζ P z) a b =
      Complex.barycentricNum ζ (fun j ↦ P j a b / q j) q z /
        Complex.barycentricDen ζ q z := by
  rw [Matrix.smul_apply, barycentricMatrixNum_apply, Complex.barycentricNum_def, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_cancel₀ _ (hq j), div_eq_inv_mul]

/-- Off the support points, `barycentricGeneralEval` equals
`(Complex.barycentricDen ζ q z)⁻¹ • barycentricMatrixNum ζ P z` when all weights are nonzero. -/
theorem barycentricGeneralEval_of_forall_ne {r : ℕ} {ζ : Fin (r + 1) → ℂ}
    {P : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ} (hq : ∀ j, q j ≠ 0) {z : ℂ}
    (hz : ∀ j, z ≠ ζ j) :
    barycentricGeneralEval ζ P q z =
      (Complex.barycentricDen ζ q z)⁻¹ • barycentricMatrixNum ζ P z := by
  ext a b
  rw [barycentricGeneralEval_apply, Complex.barycentricEval_of_forall_ne hz,
    barycentricDen_inv_mul_matrixNum_entry ζ P hq]

/-- Off `Set.range ζ`, `barycentricGeneralEval` equals
`(Complex.barycentricDen ζ q z)⁻¹ • barycentricMatrixNum ζ P z` when all weights are nonzero. -/
theorem barycentricGeneralEval_of_notMem_range {r : ℕ} {ζ : Fin (r + 1) → ℂ}
    {P : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ} (hq : ∀ j, q j ≠ 0) {z : ℂ}
    (hz : z ∉ Set.range ζ) :
    barycentricGeneralEval ζ P q z =
      (Complex.barycentricDen ζ q z)⁻¹ • barycentricMatrixNum ζ P z :=
  barycentricGeneralEval_of_forall_ne hq fun j hj ↦ hz ⟨j, hj.symm⟩

/-- At a support node `ζ i` with `q i ≠ 0` and `ζ` injective,
`barycentricGeneralEval ζ P q (ζ i) = (q i)⁻¹ • P i`. -/
@[simp]
theorem barycentricGeneralEval_support {r : ℕ} {ζ : Fin (r + 1) → ℂ}
    {P : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ}
    (hζ : Function.Injective ζ) {i : Fin (r + 1)} (hqi : q i ≠ 0) :
    barycentricGeneralEval ζ P q (ζ i) = (q i)⁻¹ • P i := by
  ext a b
  simp [Complex.barycentricEval_support hζ hqi, div_eq_inv_mul]

/-- Removable-discontinuity limit for `barycentricGeneralEval`: along `𝓝[≠] (ζ i)`, the
barycentric quotient `(Complex.barycentricDen ζ q z)⁻¹ • barycentricMatrixNum ζ P z` tends to
`(q i)⁻¹ • P i`. -/
theorem tendsto_barycentricDen_inv_smul_barycentricMatrixNum_support {r : ℕ}
    {ζ : Fin (r + 1) → ℂ} {P : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ}
    (hζ : Function.Injective ζ) (hq : ∀ j, q j ≠ 0) (i : Fin (r + 1)) :
    Tendsto (fun z ↦ (Complex.barycentricDen ζ q z)⁻¹ • barycentricMatrixNum ζ P z)
      (𝓝[≠] (ζ i)) (𝓝 ((q i)⁻¹ • P i)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  have hlim : Tendsto
      (fun z ↦ Complex.barycentricNum ζ (fun j ↦ P j a b / q j) q z /
        Complex.barycentricDen ζ q z)
      (𝓝[≠] (ζ i)) (𝓝 (P i a b / q i)) :=
    Complex.tendsto_barycentricEval_support hζ (hq i)
  simpa only [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul] using
    hlim.congr fun z ↦ (barycentricDen_inv_mul_matrixNum_entry ζ P hq z a b).symm

/-- Continuity of `barycentricGeneralEval` at a support node `ζ i` with `q i ≠ 0` when
`ζ` is injective. -/
theorem continuousAt_barycentricGeneralEval_support {r : ℕ} {ζ : Fin (r + 1) → ℂ}
    {P : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ}
    (hζ : Function.Injective ζ) {i : Fin (r + 1)} (hqi : q i ≠ 0) :
    ContinuousAt (barycentricGeneralEval ζ P q) (ζ i) := by
  rw [ContinuousAt]
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  exact (Complex.continuousAt_barycentricEval_support hζ hqi).tendsto

/-- Interpolatory matrix barycentric expansion with nodes `z_nodes`, sample matrices `F`, and
barycentric weights `q`. -/
noncomputable def barycentricInterpEval {r : ℕ} (z_nodes : Fin (r + 1) → ℂ)
    (F : Fin (r + 1) → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) (z : ℂ) : Matrix p m ℂ :=
  Matrix.of fun a b ↦ Complex.barycentricEval z_nodes (fun j ↦ F j a b) q z

/-- Definitional formula for `barycentricInterpEval`. -/
theorem barycentricInterpEval_def {r : ℕ} (z_nodes : Fin (r + 1) → ℂ)
    (F : Fin (r + 1) → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) (z : ℂ) :
    barycentricInterpEval z_nodes F q z =
      Matrix.of fun a b ↦ Complex.barycentricEval z_nodes (fun j ↦ F j a b) q z := by rfl

/-- Entrywise formula for `barycentricInterpEval`. -/
@[simp, grind =]
theorem barycentricInterpEval_apply {r : ℕ} (z_nodes : Fin (r + 1) → ℂ)
    (F : Fin (r + 1) → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) (z : ℂ) (a : p) (b : m) :
    barycentricInterpEval z_nodes F q z a b =
      Complex.barycentricEval z_nodes (fun j ↦ F j a b) q z := by rfl

/-- When all weights `q j` are nonzero, `barycentricInterpEval` coincides with
`barycentricGeneralEval` with numerator matrices `fun j ↦ q j • F j`. -/
theorem barycentricInterpEval_eq_barycentricGeneralEval {r : ℕ} (z_nodes : Fin (r + 1) → ℂ)
    (F : Fin (r + 1) → Matrix p m ℂ) {q : Fin (r + 1) → ℂ} (hq : ∀ j, q j ≠ 0) (z : ℂ) :
    barycentricInterpEval z_nodes F q z =
      barycentricGeneralEval z_nodes (fun j ↦ q j • F j) q z := by
  ext a b
  simp only [barycentricInterpEval_apply, barycentricGeneralEval_apply, Matrix.smul_apply,
    smul_eq_mul, mul_div_cancel_left₀ _ (hq _)]

/-- At a support node `z_nodes j` with `q j ≠ 0` and `z_nodes` injective,
`barycentricInterpEval z_nodes F q (z_nodes j) = F j`. -/
@[simp]
theorem barycentricInterpEval_support {r : ℕ} {z_nodes : Fin (r + 1) → ℂ}
    {F : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ}
    (hz : Function.Injective z_nodes) {j : Fin (r + 1)} (hq : q j ≠ 0) :
    barycentricInterpEval z_nodes F q (z_nodes j) = F j := by
  ext a b
  exact Complex.barycentricEval_support hz hq

/-- Away from all support nodes `z_nodes j`, `barycentricInterpEval` equals the barycentric ratio
`(Complex.barycentricDen z_nodes q z)⁻¹ • ∑ j, (q j / (z - z_nodes j)) • F j`. -/
theorem barycentricInterpEval_of_forall_ne {r : ℕ} (z_nodes : Fin (r + 1) → ℂ)
    (F : Fin (r + 1) → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) {z : ℂ}
    (hz : ∀ j, z ≠ z_nodes j) :
    barycentricInterpEval z_nodes F q z =
      (Complex.barycentricDen z_nodes q z)⁻¹ • ∑ j, (q j / (z - z_nodes j)) • F j := by
  ext a b
  rw [barycentricInterpEval_apply, Complex.barycentricEval_of_forall_ne hz,
    Complex.barycentricNum_def, div_eq_inv_mul]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Off `Set.range z_nodes`, `barycentricInterpEval` equals
`(Complex.barycentricDen z_nodes q z)⁻¹ • ∑ j, (q j / (z - z_nodes j)) • F j`. -/
theorem barycentricInterpEval_of_notMem_range {r : ℕ} (z_nodes : Fin (r + 1) → ℂ)
    (F : Fin (r + 1) → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) {z : ℂ}
    (hz : z ∉ Set.range z_nodes) :
    barycentricInterpEval z_nodes F q z =
      (Complex.barycentricDen z_nodes q z)⁻¹ • ∑ j, (q j / (z - z_nodes j)) • F j :=
  barycentricInterpEval_of_forall_ne z_nodes F q fun j hj ↦ hz ⟨j, hj.symm⟩

/-- Continuity of `barycentricInterpEval` at a support node `z_nodes j` with `q j ≠ 0`
when `z_nodes` is injective. -/
theorem continuousAt_barycentricInterpEval_support {r : ℕ} {z_nodes : Fin (r + 1) → ℂ}
    {F : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ}
    (hz : Function.Injective z_nodes) {j : Fin (r + 1)} (hq : q j ≠ 0) :
    ContinuousAt (barycentricInterpEval z_nodes F q) (z_nodes j) := by
  rw [ContinuousAt]
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  exact (Complex.continuousAt_barycentricEval_support hz hq).tendsto

/-- Left matrix multiplication commutes with `barycentricInterpEval` off `Set.range z_nodes`
without any assumptions on the weights `q`. -/
theorem mul_barycentricInterpEval_of_notMem_range [Fintype p] {r : ℕ}
    (C : Matrix k p ℂ) (z_nodes : Fin (r + 1) → ℂ) (G_samples : Fin (r + 1) → Matrix p m ℂ)
    (q : Fin (r + 1) → ℂ) {z : ℂ} (hz : z ∉ Set.range z_nodes) :
    C * barycentricInterpEval z_nodes G_samples q z =
      barycentricInterpEval z_nodes (fun j ↦ C * G_samples j) q z := by
  have hz' : ∀ j, z ≠ z_nodes j := fun j hj ↦ hz ⟨j, hj.symm⟩
  ext a b
  simp only [Matrix.mul_apply, barycentricInterpEval_apply,
    Complex.barycentricEval_of_forall_ne hz', Complex.barycentricNum_def, div_eq_mul_inv]
  calc
    ∑ x : p, C a x * ((∑ j, q j * G_samples j x b * (z - z_nodes j)⁻¹) *
        (Complex.barycentricDen z_nodes q z)⁻¹)
        = (∑ x : p, ∑ j : Fin (r + 1), C a x * (q j * G_samples j x b * (z - z_nodes j)⁻¹)) *
            (Complex.barycentricDen z_nodes q z)⁻¹ := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = (∑ j : Fin (r + 1), q j * (∑ x : p, C a x * G_samples j x b) * (z - z_nodes j)⁻¹) *
          (Complex.barycentricDen z_nodes q z)⁻¹ := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring

/-- Left matrix multiplication commutes globally with `barycentricInterpEval` when
`z_nodes` is injective and all weights are nonzero. -/
theorem mul_barycentricInterpEval [Fintype p] {r : ℕ}
    (C : Matrix k p ℂ) {z_nodes : Fin (r + 1) → ℂ} (G_samples : Fin (r + 1) → Matrix p m ℂ)
    {q : Fin (r + 1) → ℂ} (hz : Function.Injective z_nodes) (hq : ∀ j, q j ≠ 0) (z : ℂ) :
    C * barycentricInterpEval z_nodes G_samples q z =
      barycentricInterpEval z_nodes (fun j ↦ C * G_samples j) q z := by
  by_cases hmem : z ∈ Set.range z_nodes
  · obtain ⟨j, rfl⟩ := hmem
    rw [barycentricInterpEval_support hz (hq j), barycentricInterpEval_support hz (hq j)]
  · exact mul_barycentricInterpEval_of_notMem_range C z_nodes G_samples q hmem

/-- Right matrix multiplication commutes with `barycentricInterpEval` off `Set.range z_nodes`
without any assumptions on the weights `q`. -/
theorem barycentricInterpEval_mul_of_notMem_range [Fintype m] {r : ℕ}
    (z_nodes : Fin (r + 1) → ℂ) (G_samples : Fin (r + 1) → Matrix p m ℂ)
    (q : Fin (r + 1) → ℂ) (D : Matrix m k ℂ) {z : ℂ} (hz : z ∉ Set.range z_nodes) :
    barycentricInterpEval z_nodes G_samples q z * D =
      barycentricInterpEval z_nodes (fun j ↦ G_samples j * D) q z := by
  have hz' : ∀ j, z ≠ z_nodes j := fun j hj ↦ hz ⟨j, hj.symm⟩
  ext a b
  simp only [Matrix.mul_apply, barycentricInterpEval_apply,
    Complex.barycentricEval_of_forall_ne hz', Complex.barycentricNum_def, div_eq_mul_inv]
  calc
    ∑ x : m, (∑ j, q j * G_samples j a x * (z - z_nodes j)⁻¹) *
        (Complex.barycentricDen z_nodes q z)⁻¹ * D x b
        = ∑ x : m, (∑ j : Fin (r + 1),
            q j * G_samples j a x * (z - z_nodes j)⁻¹ * D x b) *
            (Complex.barycentricDen z_nodes q z)⁻¹ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_right_comm, Finset.sum_mul]
    _ = (∑ x : m, ∑ j : Fin (r + 1), q j * G_samples j a x * (z - z_nodes j)⁻¹ * D x b) *
          (Complex.barycentricDen z_nodes q z)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (∑ j : Fin (r + 1), q j * (∑ x : m, G_samples j a x * D x b) * (z - z_nodes j)⁻¹) *
          (Complex.barycentricDen z_nodes q z)⁻¹ := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring

/-- Right matrix multiplication commutes globally with `barycentricInterpEval` when
`z_nodes` is injective and all weights are nonzero. -/
theorem barycentricInterpEval_mul [Fintype m] {r : ℕ}
    {z_nodes : Fin (r + 1) → ℂ} (G_samples : Fin (r + 1) → Matrix p m ℂ)
    {q : Fin (r + 1) → ℂ} (D : Matrix m k ℂ) (hz : Function.Injective z_nodes)
    (hq : ∀ j, q j ≠ 0) (z : ℂ) :
    barycentricInterpEval z_nodes G_samples q z * D =
      barycentricInterpEval z_nodes (fun j ↦ G_samples j * D) q z := by
  by_cases hmem : z ∈ Set.range z_nodes
  · obtain ⟨j, rfl⟩ := hmem
    rw [barycentricInterpEval_support hz (hq j), barycentricInterpEval_support hz (hq j)]
  · exact barycentricInterpEval_mul_of_notMem_range z_nodes G_samples q D hmem

private lemma eval_barycentricPoly_support {r : ℕ} (t g : Fin (r + 1) → ℂ) (k : Fin (r + 1)) :
    (∑ i, C (g i) * ∏ j ∈ Finset.univ.erase i, (X - C (t j))).eval (t k) =
      g k * ∏ j ∈ Finset.univ.erase k, (t k - t j) := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X]
  refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
  have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  rw [Finset.prod_eq_zero hmem (sub_self (t k)), mul_zero]

private lemma eval_barycentricNumPoly_support {r : ℕ} (t f β : Fin (r + 1) → ℂ)
    (k : Fin (r + 1)) :
    (Complex.barycentricNumPoly t f β).eval (t k) =
      β k * f k * ∏ j ∈ Finset.univ.erase k, (t k - t j) := by
  rw [Complex.barycentricNumPoly_def]
  exact eval_barycentricPoly_support t (fun i ↦ β i * f i) k

private lemma eval_barycentricDenPoly_support {r : ℕ} (t β : Fin (r + 1) → ℂ)
    (k : Fin (r + 1)) :
    (Complex.barycentricDenPoly t β).eval (t k) =
      β k * ∏ j ∈ Finset.univ.erase k, (t k - t j) := by
  rw [Complex.barycentricDenPoly_def]
  exact eval_barycentricPoly_support t β k

private lemma eq_of_natDegree_le_of_eval_eq {r : ℕ} {z_nodes : Fin (r + 1) → ℂ}
    (hz : Function.Injective z_nodes) {f g : ℂ[X]} (hf : f.natDegree ≤ r)
    (hg : g.natDegree ≤ r) (heval : ∀ j, f.eval (z_nodes j) = g.eval (z_nodes j)) :
    f = g := by
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (f - g).natDegree ≤ r := (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  let s : Finset ℂ := Finset.univ.image z_nodes
  have hs_sub : ∀ z ∈ s, z ∈ (f - g).roots := by
    intro z hzs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzs
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, heval j, sub_self]
  have hcard_le : s.card ≤ (f - g).natDegree := by
    calc
      s.card ≤ (f - g).roots.toFinset.card := Finset.card_le_card fun z hzs ↦
          Multiset.mem_toFinset.mpr (hs_sub z hzs)
      _ ≤ (f - g).roots.card := Multiset.toFinset_card_le _
      _ ≤ (f - g).natDegree := Polynomial.card_roots' _
  have hcard_eq : s.card = r + 1 := by
    rw [Finset.card_image_of_injective _ hz, Finset.card_fin]
  omega

/-- Forward characterization of interpolatory matrix barycentric rational functions: clearing nodal
denominators gives numerator and denominator polynomials of degree at most `r`, exact support
interpolation, and equality with the matrix polynomial quotient wherever the denominator
polynomial is nonzero. -/
theorem barycentricInterpEval_eq_poly_quotient {r : ℕ} {z_nodes : Fin (r + 1) → ℂ}
    (F : Fin (r + 1) → Matrix p m ℂ) {q : Fin (r + 1) → ℂ}
    (hz : Function.Injective z_nodes) (hq : ∀ j, q j ≠ 0) :
    (Complex.barycentricDenPoly z_nodes q).natDegree ≤ r ∧
      (∀ a b, (Complex.barycentricNumPoly z_nodes (fun j ↦ F j a b) q).natDegree ≤ r) ∧
      (∀ j, barycentricInterpEval z_nodes F q (z_nodes j) = F j) ∧
      ∀ z, (Complex.barycentricDenPoly z_nodes q).eval z ≠ 0 →
        barycentricInterpEval z_nodes F q z =
          ((Complex.barycentricDenPoly z_nodes q).eval z)⁻¹ •
            Matrix.of (fun a b ↦
              (Complex.barycentricNumPoly z_nodes (fun j ↦ F j a b) q).eval z) := by
  refine ⟨Complex.natDegree_barycentricDenPoly_le z_nodes q,
    fun a b ↦ Complex.natDegree_barycentricNumPoly_le z_nodes (fun j ↦ F j a b) q,
    fun j ↦ barycentricInterpEval_support hz (hq j), fun z hden ↦ ?_⟩
  ext a b
  rw [barycentricInterpEval_apply,
    Complex.barycentricEval_eq_poly_div_of_denPoly_ne_zero hz hden,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, div_eq_inv_mul]

/-- Converse characterization of type `[S - 1 / S - 1]` interpolating matrix rational functions:
any interpolating matrix polynomial quotient `(Q_poly.eval z)⁻¹ • P_poly(z)` of degree at most
`r` with `Q_poly` nonvanishing on `z_nodes` is represented by `barycentricInterpEval` with
nonzero weights `q`. -/
theorem exists_barycentric_weights_of_poly_interp {r : ℕ} {z_nodes : Fin (r + 1) → ℂ}
    (hz : Function.Injective z_nodes) (Q_poly : ℂ[X]) (hQ_deg : Q_poly.natDegree ≤ r)
    (hQ_ne : ∀ j, Q_poly.eval (z_nodes j) ≠ 0) (P_poly : Matrix p m ℂ[X])
    (hP_deg : ∀ a b, (P_poly a b).natDegree ≤ r) (F : Fin (r + 1) → Matrix p m ℂ)
    (hinterp : ∀ j,
      (Q_poly.eval (z_nodes j))⁻¹ • Matrix.of (fun a b ↦ (P_poly a b).eval (z_nodes j)) = F j) :
    ∃ q : Fin (r + 1) → ℂ,
      (∀ j, q j ≠ 0) ∧
      Complex.barycentricDenPoly z_nodes q = Q_poly ∧
      (∀ a b, Complex.barycentricNumPoly z_nodes (fun j ↦ F j a b) q = P_poly a b) ∧
      ∀ z, Q_poly.eval z ≠ 0 →
        barycentricInterpEval z_nodes F q z =
          (Q_poly.eval z)⁻¹ • Matrix.of (fun a b ↦ (P_poly a b).eval z) := by
  let nodal : Fin (r + 1) → ℂ := fun k ↦ ∏ j ∈ Finset.univ.erase k, (z_nodes k - z_nodes j)
  have hnodal_ne : ∀ k, nodal k ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hj)).symm
  let q : Fin (r + 1) → ℂ := fun k ↦ Q_poly.eval (z_nodes k) / nodal k
  have hq_ne : ∀ j, q j ≠ 0 := fun j ↦ div_ne_zero (hQ_ne j) (hnodal_ne j)
  have hden_eq : Complex.barycentricDenPoly z_nodes q = Q_poly := by
    refine eq_of_natDegree_le_of_eval_eq hz
      (Complex.natDegree_barycentricDenPoly_le z_nodes q) hQ_deg fun k ↦ ?_
    rw [eval_barycentricDenPoly_support z_nodes q k]
    exact div_mul_cancel₀ _ (hnodal_ne k)
  have hnum_eq : ∀ a b, Complex.barycentricNumPoly z_nodes (fun j ↦ F j a b) q = P_poly a b := by
    intro a b
    refine eq_of_natDegree_le_of_eval_eq hz
      (Complex.natDegree_barycentricNumPoly_le z_nodes (fun j ↦ F j a b) q) (hP_deg a b)
      fun k ↦ ?_
    rw [eval_barycentricNumPoly_support z_nodes (fun j ↦ F j a b) q k]
    have hFk : F k a b = (Q_poly.eval (z_nodes k))⁻¹ * (P_poly a b).eval (z_nodes k) := by
      have h := congrFun (congrFun (hinterp k) a) b
      simpa only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] using h.symm
    calc
      q k * F k a b * nodal k
          = (q k * nodal k) * F k a b := by ring
      _ = Q_poly.eval (z_nodes k) * ((Q_poly.eval (z_nodes k))⁻¹ * (P_poly a b).eval (z_nodes k)) :=
          by rw [div_mul_cancel₀ _ (hnodal_ne k), hFk]
      _ = (P_poly a b).eval (z_nodes k) := mul_inv_cancel_left₀ (hQ_ne k) _
  refine ⟨q, hq_ne, hden_eq, hnum_eq, fun z hQz ↦ ?_⟩
  have hden_ne : (Complex.barycentricDenPoly z_nodes q).eval z ≠ 0 := by
    rwa [hden_eq]
  ext a b
  rw [barycentricInterpEval_apply,
    Complex.barycentricEval_eq_poly_div_of_denPoly_ne_zero hz hden_ne,
    hden_eq, hnum_eq a b, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, div_eq_inv_mul]

end MatrixRational

/-! ### 3. SISO/MIMO Loewner and MRI Fitting Objectives -/

section FittingObjectives

open scoped Matrix.Norms.Frobenius

private lemma isCompact_unitSpherePi (r : ℕ) :
    IsCompact {q : Fin (r + 1) → ℂ | ∑ j, ‖q j‖ ^ 2 = 1} := by
  have hclosed : IsClosed {q : Fin (r + 1) → ℂ | ∑ j, ‖q j‖ ^ 2 = 1} :=
    isClosed_eq (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).norm.pow 2)
      continuous_const
  refine (isCompact_closedBall (0 : Fin (r + 1) → ℂ) 1).of_isClosed_subset hclosed ?_
  intro q hq
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hsum : ∑ i : Fin (r + 1), ‖q i‖ ^ 2 = 1 := hq
  have hsq : ‖q j‖ ^ 2 ≤ 1 := by
    have hle : ‖q j‖ ^ 2 ≤ ∑ i : Fin (r + 1), ‖q i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖q i‖) (Finset.mem_univ j)
    linarith
  nlinarith [norm_nonneg (q j)]

private lemma nonempty_unitSpherePi (r : ℕ) :
    {q : Fin (r + 1) → ℂ | ∑ j, ‖q j‖ ^ 2 = 1}.Nonempty := by
  refine ⟨fun j ↦ if j = 0 then 1 else 0, ?_⟩
  change ∑ j : Fin (r + 1), ‖if j = 0 then (1 : ℂ) else 0‖ ^ 2 = 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact (h0 (Finset.mem_univ 0)).elim

private lemma exists_unit_norm_of_ne_zero {r : ℕ} {v : Fin (r + 1) → ℂ} (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∑ j, ‖(c • v) j‖ ^ 2 = 1 := by
  let s : ℝ := ∑ j, ‖v j‖ ^ 2
  have hs_pos : 0 < s := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have hterm : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
    exact hterm.trans_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ j₀))
  let t : ℝ := Real.sqrt s
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  refine ⟨((t⁻¹ : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (inv_ne_zero ht_pos.ne'), ?_⟩
  have hnorm : ∀ j, ‖(((t⁻¹ : ℝ) : ℂ) • v) j‖ ^ 2 = (t ^ 2)⁻¹ * ‖v j‖ ^ 2 := by
    intro j
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_pow]
  simp_rw [hnorm, ← Finset.mul_sum]
  change (t ^ 2)⁻¹ * s = 1
  rw [Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']

variable {p m : Type*} [Fintype p] [Fintype m]

/-- Linearized least-squares MIMO Loewner objective
`∑ l, ‖∑ j, q_j (H_left_l - H_right_j) / (z_left_l - z_right_j)‖²`. -/
noncomputable def mimoLoewnerObjective {r s : ℕ} (z_right : Fin (r + 1) → ℂ)
    (H_right : Fin (r + 1) → Matrix p m ℂ) (z_left : Fin s → ℂ)
    (H_left : Fin s → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) : ℝ :=
  ∑ l : Fin s, ‖∑ j : Fin (r + 1), q j • ((z_left l - z_right j)⁻¹ • (H_left l - H_right j))‖ ^ 2

/-- Definitional formula for `mimoLoewnerObjective`. -/
theorem mimoLoewnerObjective_def {r s : ℕ} (z_right : Fin (r + 1) → ℂ)
    (H_right : Fin (r + 1) → Matrix p m ℂ) (z_left : Fin s → ℂ)
    (H_left : Fin s → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) :
    mimoLoewnerObjective z_right H_right z_left H_left q =
      ∑ l : Fin s,
        ‖∑ j : Fin (r + 1), q j • ((z_left l - z_right j)⁻¹ • (H_left l - H_right j))‖ ^ 2 := by
  rfl

/-- `mimoLoewnerObjective` is always nonnegative. -/
theorem mimoLoewnerObjective_nonneg {r s : ℕ} (z_right : Fin (r + 1) → ℂ)
    (H_right : Fin (r + 1) → Matrix p m ℂ) (z_left : Fin s → ℂ)
    (H_left : Fin s → Matrix p m ℂ) (q : Fin (r + 1) → ℂ) :
    0 ≤ mimoLoewnerObjective z_right H_right z_left H_left q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Continuity of `mimoLoewnerObjective` in the barycentric weight vector `q`. -/
theorem continuous_mimoLoewnerObjective {r s : ℕ} (z_right : Fin (r + 1) → ℂ)
    (H_right : Fin (r + 1) → Matrix p m ℂ) (z_left : Fin s → ℂ)
    (H_left : Fin s → Matrix p m ℂ) :
    Continuous (mimoLoewnerObjective z_right H_right z_left H_left) := by
  have hdef : mimoLoewnerObjective z_right H_right z_left H_left = fun q ↦
      ∑ l : Fin s,
        ‖∑ j : Fin (r + 1), q j • ((z_left l - z_right j)⁻¹ • (H_left l - H_right j))‖ ^ 2 :=
    funext fun q ↦ mimoLoewnerObjective_def z_right H_right z_left H_left q
  rw [hdef]
  refine continuous_finsetSum _ fun l _ ↦ ?_
  exact (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const).norm.pow 2

/-- Existence of a unit-norm global minimizer for `mimoLoewnerObjective`. -/
theorem exists_unit_minimizer_mimoLoewnerObjective {r s : ℕ} (z_right : Fin (r + 1) → ℂ)
    (H_right : Fin (r + 1) → Matrix p m ℂ) (z_left : Fin s → ℂ)
    (H_left : Fin s → Matrix p m ℂ) :
    ∃ q : Fin (r + 1) → ℂ, (∑ j, ‖q j‖ ^ 2 = 1) ∧
      ∀ q' : Fin (r + 1) → ℂ, ∑ j, ‖q' j‖ ^ 2 = 1 →
        mimoLoewnerObjective z_right H_right z_left H_left q ≤
          mimoLoewnerObjective z_right H_right z_left H_left q' := by
  obtain ⟨q, hq_mem, hq_min⟩ := (isCompact_unitSpherePi r).exists_isMinOn
    (nonempty_unitSpherePi r)
    (continuous_mimoLoewnerObjective z_right H_right z_left H_left).continuousOn
  exact ⟨q, hq_mem, fun q' hq' ↦ hq_min hq'⟩

/-- In the SISO case (`p = Fin 1`, `m = Fin 1`), `mimoLoewnerObjective` equals the squared
Euclidean norm of `Complex.loewnerMatrix *ᵥ q`. -/
theorem mimoLoewnerObjective_fin_one_eq {r s : ℕ} (z_right : Fin (r + 1) → ℂ)
    (H_right : Fin (r + 1) → Matrix (Fin 1) (Fin 1) ℂ) (z_left : Fin s → ℂ)
    (H_left : Fin s → Matrix (Fin 1) (Fin 1) ℂ) (q : Fin (r + 1) → ℂ) :
    mimoLoewnerObjective z_right H_right z_left H_left q =
      ∑ l : Fin s,
        ‖(Complex.loewnerMatrix z_left (fun l' ↦ H_left l' 0 0) z_right
            (fun j ↦ H_right j 0 0)).mulVec q l‖ ^ 2 := by
  rw [mimoLoewnerObjective_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum_normSq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Complex.normSq_eq_norm_sq, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Complex.loewnerMatrix_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- In the SISO case (`p = Fin 1`, `m = Fin 1`), `mimoLoewnerObjective ... q = 0` if and only if
`q` lies in the nullspace of `Complex.loewnerMatrix`. -/
theorem mimoLoewnerObjective_fin_one_eq_zero_iff {r s : ℕ} (z_right : Fin (r + 1) → ℂ)
    (H_right : Fin (r + 1) → Matrix (Fin 1) (Fin 1) ℂ) (z_left : Fin s → ℂ)
    (H_left : Fin s → Matrix (Fin 1) (Fin 1) ℂ) (q : Fin (r + 1) → ℂ) :
    mimoLoewnerObjective z_right H_right z_left H_left q = 0 ↔
      (Complex.loewnerMatrix z_left (fun l ↦ H_left l 0 0) z_right
        (fun j ↦ H_right j 0 0)).mulVec q = 0 := by
  rw [mimoLoewnerObjective_fin_one_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨funext, congrFun⟩

/-- SISO exact interpolation attainment: for `s = r` left points (`S - 1` points for `S = r + 1`
right points), there exists a unit-norm weight vector `q` with `mimoLoewnerObjective ... q = 0`. -/
theorem exists_unit_mimoLoewnerObjective_eq_zero_fin_one {r : ℕ} (z_right : Fin (r + 1) → ℂ)
    (H_right : Fin (r + 1) → Matrix (Fin 1) (Fin 1) ℂ) (z_left : Fin r → ℂ)
    (H_left : Fin r → Matrix (Fin 1) (Fin 1) ℂ) :
    ∃ q : Fin (r + 1) → ℂ, (∑ j, ‖q j‖ ^ 2 = 1) ∧
      mimoLoewnerObjective z_right H_right z_left H_left q = 0 := by
  obtain ⟨q, hq_norm, hq_ker⟩ := Complex.exists_unit_loewnerMatrix_mulVec_zero (Nat.lt_succ_self r)
    z_left (fun l ↦ H_left l 0 0) z_right (fun j ↦ H_right j 0 0)
  exact ⟨q, hq_norm, (mimoLoewnerObjective_fin_one_eq_zero_iff _ _ _ _ _).2 hq_ker⟩

/-- Minimal Rational Interpolation (MRI) objective `‖∑ j, q_j H(z_j)‖²`. -/
noncomputable def mriObjective {r : ℕ} (H_samples : Fin (r + 1) → Matrix p m ℂ)
    (q : Fin (r + 1) → ℂ) : ℝ :=
  ‖∑ j : Fin (r + 1), q j • H_samples j‖ ^ 2

/-- Definitional formula for `mriObjective`. -/
theorem mriObjective_def {r : ℕ} (H_samples : Fin (r + 1) → Matrix p m ℂ)
    (q : Fin (r + 1) → ℂ) :
    mriObjective H_samples q = ‖∑ j : Fin (r + 1), q j • H_samples j‖ ^ 2 := by rfl

/-- `mriObjective` is always nonnegative. -/
theorem mriObjective_nonneg {r : ℕ} (H_samples : Fin (r + 1) → Matrix p m ℂ)
    (q : Fin (r + 1) → ℂ) :
    0 ≤ mriObjective H_samples q :=
  sq_nonneg _

/-- Continuity of `mriObjective` in `q`. -/
theorem continuous_mriObjective {r : ℕ} (H_samples : Fin (r + 1) → Matrix p m ℂ) :
    Continuous (mriObjective H_samples) := by
  have hdef : mriObjective H_samples = fun q ↦ ‖∑ j : Fin (r + 1), q j • H_samples j‖ ^ 2 :=
    funext fun q ↦ mriObjective_def H_samples q
  rw [hdef]
  exact (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const).norm.pow 2

/-- Existence of a unit-norm global minimizer for `mriObjective`. -/
theorem exists_unit_minimizer_mriObjective {r : ℕ} (H_samples : Fin (r + 1) → Matrix p m ℂ) :
    ∃ q : Fin (r + 1) → ℂ, (∑ j, ‖q j‖ ^ 2 = 1) ∧
      ∀ q' : Fin (r + 1) → ℂ, ∑ j, ‖q' j‖ ^ 2 = 1 →
        mriObjective H_samples q ≤ mriObjective H_samples q' := by
  obtain ⟨q, hq_mem, hq_min⟩ := (isCompact_unitSpherePi r).exists_isMinOn
    (nonempty_unitSpherePi r) (continuous_mriObjective H_samples).continuousOn
  exact ⟨q, hq_mem, fun q' hq' ↦ hq_min hq'⟩

/-- Spurious zero-minimum theorem for MRI: whenever `Fintype.card p * Fintype.card m < r + 1`,
there exists a unit-norm weight vector `q` such that `∑ j, q j • H_samples j = 0`, and hence
`mriObjective H_samples q = 0`. -/
theorem exists_unit_mriObjective_eq_zero_of_card_mul_lt {r : ℕ}
    (H_samples : Fin (r + 1) → Matrix p m ℂ) (hcard : Fintype.card p * Fintype.card m < r + 1) :
    ∃ q : Fin (r + 1) → ℂ, (∑ j, ‖q j‖ ^ 2 = 1) ∧
      (∑ j : Fin (r + 1), q j • H_samples j = 0) ∧ mriObjective H_samples q = 0 := by
  let L : (Fin (r + 1) → ℂ) →ₗ[ℂ] (p × m → ℂ) :=
    { toFun := fun q x ↦ (∑ j : Fin (r + 1), q j • H_samples j) x.1 x.2
      map_add' := fun q₁ q₂ ↦ by
        ext ⟨a, b⟩
        simp [Matrix.sum_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by
        ext ⟨a, b⟩
        simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc] }
  have hrk : Module.finrank ℂ (LinearMap.range L) + Module.finrank ℂ (LinearMap.ker L) = r + 1 := by
    simpa [Module.finrank_fintype_fun_eq_card] using L.finrank_range_add_finrank_ker
  have hrng : Module.finrank ℂ (LinearMap.range L) ≤ Fintype.card p * Fintype.card m := by
    calc
      Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (p × m → ℂ) :=
        (LinearMap.range L).finrank_le
      _ = Fintype.card p * Fintype.card m := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod]
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨c, hc_ne, hunit⟩ := exists_unit_norm_of_ne_zero hv_ne
  have hv_sum : ∑ j : Fin (r + 1), v j • H_samples j = 0 := by
    ext a b
    exact congrFun (LinearMap.mem_ker.mp hv_mem) (a, b)
  have hq_sum : ∑ j : Fin (r + 1), (c • v) j • H_samples j = 0 := by
    calc
      ∑ j : Fin (r + 1), (c • v) j • H_samples j
          = c • ∑ j : Fin (r + 1), v j • H_samples j := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Pi.smul_apply, smul_eq_mul, mul_smul]
      _ = 0 := by rw [hv_sum, smul_zero]
  refine ⟨c • v, hunit, hq_sum, ?_⟩
  rw [mriObjective_def, hq_sum, norm_zero, sq, mul_zero]

end FittingObjectives

/-! ### 4. Adjusted Relative Error and State Relative Residual -/

section IdealError

open scoped Matrix.Norms.Frobenius

variable {p m : Type*} [Fintype p] [Fintype m]

/-- `δ`-adjusted relative error `ε(H̃, z) = ‖H̃(z) - H(z)‖ / (‖H(z)‖ + δ)`. -/
noncomputable def adjustedRelError (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ) (z : ℂ) : ℝ :=
  ‖H_surr z - H z‖ / (‖H z‖ + δ)

/-- Definitional formula for `adjustedRelError`. -/
theorem adjustedRelError_def (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ) (z : ℂ) :
    adjustedRelError H_surr H δ z = ‖H_surr z - H z‖ / (‖H z‖ + δ) := by rfl

/-- When `0 ≤ δ`, `adjustedRelError` is nonnegative. -/
theorem adjustedRelError_nonneg (H_surr H : ℂ → Matrix p m ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (z : ℂ) :
    0 ≤ adjustedRelError H_surr H δ z :=
  div_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hδ)

/-- The `δ`-adjusted relative error of a function against itself vanishes identically. -/
@[simp]
theorem adjustedRelError_self (H : ℂ → Matrix p m ℂ) (δ : ℝ) (z : ℂ) :
    adjustedRelError H H δ z = 0 := by
  simp [adjustedRelError_def]

/-- Exact vanishing of `adjustedRelError` for `barycentricInterpEval` at every
interpolated support point `z_nodes j` with nonzero weight `q j ≠ 0`. -/
theorem adjustedRelError_barycentricInterpEval_support {r : ℕ} {z_nodes : Fin (r + 1) → ℂ}
    {F : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ} (H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (hz : Function.Injective z_nodes) {j : Fin (r + 1)} (hq : q j ≠ 0)
    (hF : F j = H (z_nodes j)) :
    adjustedRelError (barycentricInterpEval z_nodes F q) H δ (z_nodes j) = 0 := by
  rw [adjustedRelError_def, barycentricInterpEval_support hz hq, hF, sub_self, norm_zero, zero_div]

/-- Continuous domain supremum `sSup (adjustedRelError H_surr H δ '' Ω)`. -/
noncomputable def maxAdjustedRelErrorOn (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ) (Ω : Set ℂ) : ℝ :=
  sSup (adjustedRelError H_surr H δ '' Ω)

/-- Definitional formula for `maxAdjustedRelErrorOn`. -/
theorem maxAdjustedRelErrorOn_def (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ) (Ω : Set ℂ) :
    maxAdjustedRelErrorOn H_surr H δ Ω = sSup (adjustedRelError H_surr H δ '' Ω) := by rfl

/-- When `Ω` is nonempty, `adjustedRelError` is bounded above on `Ω`, and `0 ≤ δ`,
`maxAdjustedRelErrorOn` is nonnegative. -/
theorem maxAdjustedRelErrorOn_nonneg (H_surr H : ℂ → Matrix p m ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    {Ω : Set ℂ} (hΩ : Ω.Nonempty) (hbdd : BddAbove (adjustedRelError H_surr H δ '' Ω)) :
    0 ≤ maxAdjustedRelErrorOn H_surr H δ Ω := by
  obtain ⟨z, hz⟩ := hΩ
  exact le_csSup_of_le hbdd ⟨z, hz, rfl⟩ (adjustedRelError_nonneg H_surr H hδ z)

/-- Pointwise bound by `maxAdjustedRelErrorOn` when the image on `Ω` is bounded above. -/
theorem adjustedRelError_le_maxAdjustedRelErrorOn (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    {Ω : Set ℂ} (hbdd : BddAbove (adjustedRelError H_surr H δ '' Ω)) {z : ℂ} (hz : z ∈ Ω) :
    adjustedRelError H_surr H δ z ≤ maxAdjustedRelErrorOn H_surr H δ Ω :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Non-strict continuous termination equivalence on `Ω`: when `Ω` is nonempty and the error is
bounded above on `Ω`, `maxAdjustedRelErrorOn H_surr H δ Ω ≤ tol` iff every `z ∈ Ω` satisfies
`adjustedRelError H_surr H δ z ≤ tol`. -/
theorem maxAdjustedRelErrorOn_le_iff (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    {Ω : Set ℂ} (hΩ : Ω.Nonempty) (hbdd : BddAbove (adjustedRelError H_surr H δ '' Ω))
    (tol : ℝ) :
    maxAdjustedRelErrorOn H_surr H δ Ω ≤ tol ↔
      ∀ z ∈ Ω, adjustedRelError H_surr H δ z ≤ tol := by
  rw [maxAdjustedRelErrorOn_def, csSup_le_iff hbdd (hΩ.image _)]
  exact ⟨fun h z hz ↦ h _ ⟨z, hz, rfl⟩, fun h _ ⟨z, hz, heq⟩ ↦ heq ▸ h z hz⟩

/-- If `maxAdjustedRelErrorOn H_surr H δ Ω < tol` and the image is bounded above, then every
frequency `z ∈ Ω` has adjusted relative error strictly below `tol`. -/
theorem adjustedRelError_lt_of_maxAdjustedRelErrorOn_lt (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    {Ω : Set ℂ} (hbdd : BddAbove (adjustedRelError H_surr H δ '' Ω)) {tol : ℝ}
    (hmax : maxAdjustedRelErrorOn H_surr H δ Ω < tol) {z : ℂ} (hz : z ∈ Ω) :
    adjustedRelError H_surr H δ z < tol :=
  (adjustedRelError_le_maxAdjustedRelErrorOn H_surr H δ hbdd hz).trans_lt hmax

/-- Discrete test-grid maximum `max_l ε(H̃, z_test l)` over a nonempty finite grid
`Fin (s' + 1)`. -/
noncomputable def gridMaxAdjustedRelError {s' : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_test : Fin (s' + 1) → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l ↦ adjustedRelError H_surr H δ (z_test l)

/-- Definitional formula for `gridMaxAdjustedRelError`. -/
theorem gridMaxAdjustedRelError_def {s' : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_test : Fin (s' + 1) → ℂ) :
    gridMaxAdjustedRelError H_surr H δ z_test =
      Finset.univ.sup' Finset.univ_nonempty fun l ↦ adjustedRelError H_surr H δ (z_test l) := by rfl

/-- When `0 ≤ δ`, `gridMaxAdjustedRelError` is nonnegative. -/
theorem gridMaxAdjustedRelError_nonneg {s' : ℕ} (H_surr H : ℂ → Matrix p m ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (z_test : Fin (s' + 1) → ℂ) :
    0 ≤ gridMaxAdjustedRelError H_surr H δ z_test :=
  (adjustedRelError_nonneg H_surr H hδ (z_test 0)).trans
    (Finset.le_sup' (fun l ↦ adjustedRelError H_surr H δ (z_test l)) (Finset.mem_univ 0))

/-- Pointwise bound of each test-grid error by `gridMaxAdjustedRelError`. -/
theorem adjustedRelError_le_gridMaxAdjustedRelError {s' : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_test : Fin (s' + 1) → ℂ) (l : Fin (s' + 1)) :
    adjustedRelError H_surr H δ (z_test l) ≤ gridMaxAdjustedRelError H_surr H δ z_test :=
  Finset.le_sup' (fun k ↦ adjustedRelError H_surr H δ (z_test k)) (Finset.mem_univ l)

/-- Discrete termination condition equivalence: `gridMaxAdjustedRelError H_surr H δ z_test < tol`
if and only if every test frequency has adjusted relative error strictly below `tol`. -/
theorem gridMaxAdjustedRelError_lt_iff {s' : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_test : Fin (s' + 1) → ℂ) (tol : ℝ) :
    gridMaxAdjustedRelError H_surr H δ z_test < tol ↔
      ∀ l, adjustedRelError H_surr H δ (z_test l) < tol := by
  rw [gridMaxAdjustedRelError_def, Finset.sup'_lt_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Non-strict discrete termination equivalence on a finite test grid. -/
theorem gridMaxAdjustedRelError_le_iff {s' : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_test : Fin (s' + 1) → ℂ) (tol : ℝ) :
    gridMaxAdjustedRelError H_surr H δ z_test ≤ tol ↔
      ∀ l, adjustedRelError H_surr H δ (z_test l) ≤ tol := by
  rw [gridMaxAdjustedRelError_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Surrogate-pole unboundedness: if `0 < δ`, `H` is continuous at `z_pole`, and `‖H_surr z‖ → ∞`
along `𝓝[≠] z_pole`, then `adjustedRelError H_surr H δ z → ∞` along `𝓝[≠] z_pole`. -/
theorem tendsto_adjustedRelError_atTop_of_tendsto_norm_atTop {H_surr H : ℂ → Matrix p m ℂ} {δ : ℝ}
    {z_pole : ℂ} (hδ : 0 < δ) (hH : ContinuousAt H z_pole)
    (hpole : Tendsto (fun z ↦ ‖H_surr z‖) (𝓝[≠] z_pole) atTop) :
    Tendsto (adjustedRelError H_surr H δ) (𝓝[≠] z_pole) atTop := by
  rw [tendsto_atTop]
  intro R
  let M : ℝ := ‖H z_pole‖ + 1
  have hH_bound : ∀ᶠ z in 𝓝[≠] z_pole, ‖H z‖ ≤ M := by
    have hlt : ∀ᶠ z in 𝓝 z_pole, ‖H z‖ < M :=
      hH.norm.tendsto.eventually (eventually_lt_nhds (lt_add_one ‖H z_pole‖))
    exact (hlt.filter_mono nhdsWithin_le_nhds).mono fun _ hz ↦ hz.le
  let K : ℝ := max 0 R * (M + δ) + M
  have hsurr_ge : ∀ᶠ z in 𝓝[≠] z_pole, K ≤ ‖H_surr z‖ :=
    hpole.eventually (eventually_ge_atTop K)
  filter_upwards [hH_bound, hsurr_ge] with z hHz hsurr
  have hMδ_pos : 0 < M + δ := by positivity
  have hden_pos : 0 < ‖H z‖ + δ := by positivity
  have hden_le : ‖H z‖ + δ ≤ M + δ := by gcongr
  have hnum_ge : max 0 R * (M + δ) ≤ ‖H_surr z - H z‖ := by
    have htri : ‖H_surr z‖ - ‖H z‖ ≤ ‖H_surr z - H z‖ := norm_sub_norm_le (H_surr z) (H z)
    linarith
  have hdiv1 : max 0 R ≤ ‖H_surr z - H z‖ / (M + δ) := (le_div_iff₀ hMδ_pos).mpr hnum_ge
  have hdiv2 : ‖H_surr z - H z‖ / (M + δ) ≤ adjustedRelError H_surr H δ z := by
    rw [adjustedRelError_def]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le
  exact (le_max_right 0 R).trans (hdiv1.trans hdiv2)

/-- Near a surrogate pole where `‖H_surr z‖ → ∞` and `H` is continuous, the adjusted relative
error is unbounded above. -/
theorem not_bddAbove_adjustedRelError_of_tendsto_norm_atTop {H_surr H : ℂ → Matrix p m ℂ} {δ : ℝ}
    {z_pole : ℂ} (hδ : 0 < δ) (hH : ContinuousAt H z_pole)
    (hpole : Tendsto (fun z ↦ ‖H_surr z‖) (𝓝[≠] z_pole) atTop) :
    ¬ BddAbove (Set.range (adjustedRelError H_surr H δ)) := by
  intro ⟨B, hB⟩
  have hev := (tendsto_adjustedRelError_atTop_of_tendsto_norm_atTop hδ hH hpole).eventually
    (eventually_gt_atTop B)
  obtain ⟨z, hz⟩ := hev.exists
  exact hz.not_ge (hB ⟨z, rfl⟩)

/-- Concrete surrogate-pole norm blowup for `barycentricInterpEval`: if `z_nodes` is injective,
`z_pole ∉ Set.range z_nodes`, the barycentric denominator vanishes at `z_pole`, and the matrix
barycentric numerator `barycentricMatrixNum z_nodes (fun j ↦ q j • F j) z_pole` is nonzero, then
`‖barycentricInterpEval z_nodes F q z‖ → ∞` along `𝓝[≠] z_pole`. -/
theorem tendsto_norm_barycentricInterpEval_atTop_of_den_eq_zero {r : ℕ}
    {z_nodes : Fin (r + 1) → ℂ} {F : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ}
    {z_pole : ℂ} (hz_inj : Function.Injective z_nodes) (hz_pole : z_pole ∉ Set.range z_nodes)
    (hden0 : Complex.barycentricDen z_nodes q z_pole = 0)
    (hnum_ne : barycentricMatrixNum z_nodes (fun j ↦ q j • F j) z_pole ≠ 0) :
    Tendsto (fun z ↦ ‖barycentricInterpEval z_nodes F q z‖) (𝓝[≠] z_pole) atTop := by
  have hq_exists : ∃ j₀, q j₀ ≠ 0 := by
    by_contra hq_all
    push Not at hq_all
    apply hnum_ne
    rw [barycentricMatrixNum_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hq_all j, zero_smul, smul_zero]
  obtain ⟨j₀, hj₀⟩ := hq_exists
  have hdenPoly_ne : Complex.barycentricDenPoly z_nodes q ≠ 0 := by
    intro hzero
    have heval : (Complex.barycentricDenPoly z_nodes q).eval (z_nodes j₀) = 0 := by
      rw [hzero, Polynomial.eval_zero]
    rw [eval_barycentricDenPoly_support] at heval
    have hprod_ne : (∏ j ∈ Finset.univ.erase j₀, (z_nodes j₀ - z_nodes j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (hz_inj.ne (Finset.ne_of_mem_erase hj)).symm
    exact mul_ne_zero hj₀ hprod_ne heval
  have hev_notMem : ∀ᶠ z in 𝓝[≠] z_pole, z ∉ Set.range z_nodes := by
    have hopen : IsOpen (Set.range z_nodes)ᶜ := (Set.finite_range z_nodes).isClosed.isOpen_compl
    exact nhdsWithin_le_nhds (hopen.mem_nhds hz_pole)
  have hev_den_ne : ∀ᶠ z in 𝓝[≠] z_pole, Complex.barycentricDen z_nodes q z ≠ 0 := by
    let badFin : Finset ℂ := (Complex.barycentricDenPoly z_nodes q).roots.toFinset.erase z_pole
    have hopen : IsOpen (badFin : Set ℂ)ᶜ := badFin.finite_toSet.isClosed.isOpen_compl
    have hmem : z_pole ∈ (badFin : Set ℂ)ᶜ := by simp [badFin]
    have hnotBad : ∀ᶠ z in 𝓝[≠] z_pole, z ∉ (badFin : Set ℂ) :=
      nhdsWithin_le_nhds (hopen.mem_nhds hmem)
    filter_upwards [hev_notMem, hnotBad, self_mem_nhdsWithin] with z hz_range hz_notBad hz_ne
    intro hdenz
    have hroot : z ∈ (Complex.barycentricDenPoly z_nodes q).roots := by
      rw [Polynomial.mem_roots hdenPoly_ne, Polynomial.IsRoot,
        Complex.eval_barycentricDenPoly_eq z_nodes q hz_range, hdenz, mul_zero]
    exact hz_notBad (Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨hz_ne, Multiset.mem_toFinset.mpr hroot⟩))
  have hden_cont : ContinuousAt (Complex.barycentricDen z_nodes q) z_pole := by
    have hdef : Complex.barycentricDen z_nodes q = fun z ↦ ∑ j, q j / (z - z_nodes j) :=
      funext fun z ↦ Complex.barycentricDen_def z_nodes q z
    rw [hdef, ContinuousAt]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr fun h ↦ hz_pole ⟨j, h.symm⟩)).tendsto
  have hden_inv_atTop :
      Tendsto (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖⁻¹) (𝓝[≠] z_pole) atTop := by
    have hnorm_zero :
        Tendsto (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) (𝓝[≠] z_pole) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [hden0] using hden_cont.norm.tendsto.mono_left nhdsWithin_le_nhds
      · exact hev_den_ne.mono fun z hz ↦ norm_pos_iff.mpr hz
    exact tendsto_inv_nhdsGT_zero.comp hnorm_zero
  have hnum_cont : ContinuousAt (barycentricMatrixNum z_nodes (fun j ↦ q j • F j)) z_pole := by
    have hdef : barycentricMatrixNum z_nodes (fun j ↦ q j • F j) =
        fun z ↦ ∑ j, (z - z_nodes j)⁻¹ • (q j • F j) :=
      funext fun z ↦ barycentricMatrixNum_def z_nodes (fun j ↦ q j • F j) z
    rw [hdef, ContinuousAt]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr fun h ↦ hz_pole ⟨j, h.symm⟩)).smul continuousAt_const).tendsto
  have hnum_lim :
      Tendsto (fun z ↦ ‖barycentricMatrixNum z_nodes (fun j ↦ q j • F j) z‖)
        (𝓝[≠] z_pole) (𝓝 ‖barycentricMatrixNum z_nodes (fun j ↦ q j • F j) z_pole‖) :=
    hnum_cont.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hprod :
      Tendsto (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖⁻¹ *
        ‖barycentricMatrixNum z_nodes (fun j ↦ q j • F j) z‖) (𝓝[≠] z_pole) atTop :=
    Filter.Tendsto.atTop_mul_pos (norm_pos_iff.mpr hnum_ne) hden_inv_atTop hnum_lim
  refine hprod.congr' ?_
  filter_upwards [hev_notMem] with z hz_range
  rw [barycentricInterpEval_of_notMem_range z_nodes F q hz_range, norm_smul, norm_inv]
  congr 2
  rw [barycentricMatrixNum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_inv_mul, mul_smul]

/-- Concrete surrogate-pole unboundedness for `barycentricInterpEval`: if `0 < δ`, `H` is
continuous at a genuine surrogate pole `z_pole ∉ Set.range z_nodes` (where the barycentric
denominator vanishes while the matrix numerator does not), then the `δ`-adjusted relative error
of `barycentricInterpEval z_nodes F q` is unbounded above. -/
theorem not_bddAbove_adjustedRelError_barycentricInterpEval_of_pole {r : ℕ}
    {z_nodes : Fin (r + 1) → ℂ} {F : Fin (r + 1) → Matrix p m ℂ} {q : Fin (r + 1) → ℂ}
    {H : ℂ → Matrix p m ℂ} {δ : ℝ} {z_pole : ℂ} (hδ : 0 < δ) (hH : ContinuousAt H z_pole)
    (hz_inj : Function.Injective z_nodes) (hz_pole : z_pole ∉ Set.range z_nodes)
    (hden0 : Complex.barycentricDen z_nodes q z_pole = 0)
    (hnum_ne : barycentricMatrixNum z_nodes (fun j ↦ q j • F j) z_pole ≠ 0) :
    ¬ BddAbove (Set.range (adjustedRelError (barycentricInterpEval z_nodes F q) H δ)) :=
  not_bddAbove_adjustedRelError_of_tendsto_norm_atTop hδ hH
    (tendsto_norm_barycentricInterpEval_atTop_of_den_eq_zero hz_inj hz_pole hden0 hnum_ne)

end IdealError

section StateResidual

open scoped Matrix.Norms.Frobenius

variable {n m : Type*} [Fintype n]

/-- State residual `(z • E - A) * G_surr z - B` of a surrogate state transfer function `G_surr`. -/
noncomputable def stateResidual (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (G_surr : ℂ → Matrix n m ℂ) (z : ℂ) : Matrix n m ℂ :=
  (z • E - A) * G_surr z - B

/-- Definitional formula for `stateResidual`. -/
theorem stateResidual_def (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (G_surr : ℂ → Matrix n m ℂ) (z : ℂ) :
    stateResidual E A B G_surr z = (z • E - A) * G_surr z - B := by rfl

/-- Entrywise formula for `stateResidual`. -/
@[simp, grind =]
theorem stateResidual_apply (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (G_surr : ℂ → Matrix n m ℂ) (z : ℂ) (i : n) (j : m) :
    stateResidual E A B G_surr z i j = ((z • E - A) * G_surr z - B) i j := by rfl

/-- Exact vanishing of `stateResidual` on the true state transfer function
`stateTransfer E A B` whenever `z • E - A` is invertible. -/
@[simp]
theorem stateResidual_stateTransfer [DecidableEq n] {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z : ℂ} (hz : IsUnit (z • E - A)) :
    stateResidual E A B (stateTransfer E A B) z = 0 := by
  rw [stateResidual_def, sub_mul_stateTransfer B hz, sub_self]

/-- Characterization of zero state residual when `z • E - A` is invertible. -/
theorem stateResidual_eq_zero_iff [DecidableEq n] {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {G_surr : ℂ → Matrix n m ℂ} {z : ℂ} (hz : IsUnit (z • E - A)) :
    stateResidual E A B G_surr z = 0 ↔ G_surr z = stateTransfer E A B z := by
  constructor
  · intro hres
    rw [stateResidual_def, sub_eq_zero] at hres
    calc
      G_surr z = 1 * G_surr z := (Matrix.one_mul _).symm
      _ = (pencilResolvent E A z * (z • E - A)) * G_surr z := by
          rw [pencilResolvent_mul_sub hz]
      _ = pencilResolvent E A z * ((z • E - A) * G_surr z) := Matrix.mul_assoc _ _ _
      _ = stateTransfer E A B z := by rw [hres, stateTransfer_eq_pencilResolvent_mul]
  · intro hG
    rw [stateResidual_def, hG, sub_mul_stateTransfer B hz, sub_self]

/-- Relative state residual norm `ρ(G̃, z) = ‖(z • E - A) * G̃(z) - B‖ / ‖B‖`. -/
noncomputable def stateRelResidual [Fintype m] (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (G_surr : ℂ → Matrix n m ℂ) (z : ℂ) : ℝ :=
  ‖stateResidual E A B G_surr z‖ / ‖B‖

/-- Definitional formula for `stateRelResidual`. -/
theorem stateRelResidual_def [Fintype m] (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (G_surr : ℂ → Matrix n m ℂ) (z : ℂ) :
    stateRelResidual E A B G_surr z = ‖stateResidual E A B G_surr z‖ / ‖B‖ := by rfl

/-- `stateRelResidual` is always nonnegative. -/
theorem stateRelResidual_nonneg [Fintype m] (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (G_surr : ℂ → Matrix n m ℂ) (z : ℂ) :
    0 ≤ stateRelResidual E A B G_surr z :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact vanishing of the relative state residual `ρ(G, z) = 0` on the true state transfer
function whenever `z • E - A` is invertible. -/
@[simp]
theorem stateRelResidual_stateTransfer [Fintype m] [DecidableEq n] {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z : ℂ} (hz : IsUnit (z • E - A)) :
    stateRelResidual E A B (stateTransfer E A B) z = 0 := by
  rw [stateRelResidual_def, stateResidual_stateTransfer hz, norm_zero, zero_div]

end StateResidual

end Papers.arxiv_2303_01015

