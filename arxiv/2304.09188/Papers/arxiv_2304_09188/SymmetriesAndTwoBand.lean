module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Stålhammar, Cristiane Morais Smith,
   "Fractal Nodal Band Structures", arXiv:2304.09188 (v1), https://arxiv.org/abs/2304.09188v1,
   DOI: https://doi.org/10.1103/PhysRevResearch.5.043043. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Pauli
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2304_09188.MultibrotLemniscate

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Discrete Non-Hermitian Symmetries, Two-Band EP2s, and 2D Fractal Models

This module formalizes the $2 \times 2$ degeneracy classification, Fermi surface criteria,
discrete non-Hermitian symmetries, and two-dimensional Multibrot and Newton fractal models from
Section 2, Section 5, and Appendix A.1 of Stålhammar and Morais Smith (`arXiv:2304.09188v1`).

## Main declarations

* `HasRepeatedEigenvalue2`, `IsExceptionalPoint2`, `IsNondefectiveDegeneracy2`: characterization
  of repeated eigenvalues, defective second-order exceptional points (`EP2`), and nondefective
  degeneracies (`ONP`) for $2 \times 2$ complex matrices, including non-diagonalizability,
  coalescence onto a 1D eigenspace, and invariance under identity shifts $c_0 I_2$.
* `eigenvalueSq`: the squared energy $E^2 = d_0^2 + d_1^2 + d_2^2$ of a traceless two-band
  Hamiltonian $\mathbf{d} \cdot \boldsymbol{\sigma}$, together with the equivalence between
  $\mathrm{Re}(E) = 0$ ($E \ne 0$) and $E^2 < 0$, and between $\mathrm{Im}(E) = 0$ ($E \ne 0$)
  and $E^2 > 0$ when $E^2 \in \mathbb{R}$.
* `IsPTSymmetric`, `IsPseudoHermitian`, `IsChiralSymmetric`, `IsParticleHoleSymmetric`: the four
  discrete symmetries `Eqs. (A1)–(A4)` parameterized by $U \in \mathrm{U}(2)$, with concrete
  unitary operators `unitaryOne`, `unitaryPauliX`, `unitaryPauliZ` and complete Pauli-vector iff
  classifications (`Eqs. (3), (A5)–(A8)`).
* `ptTwoBandHam`, `psHTwoBandHam`, `csTwoBandHam`, `cpTwoBandHam`: the four parameterized
  symmetry-protected two-band Hamiltonians and their `EP2` conditions `Eqs. (4), (A9)–(A12)`.
* `ptFractalHam2D`, `psHFractalHam2D`, `csFractalHam2D`, `cpFractalHam2D`, `ptNewtonHam2D`:
  the 2D Multibrot and Newton fractal models (`Eqs. (5), (A13)–(A16)`, Section 5), proving
  `EP2` coincidence with the lemniscates for $r \ne 0$ and the Fermi surface / imaginary Fermi
  surface exchange between $(\mathcal{PT}, \mathrm{CS})$ and $(\mathrm{psH}, \mathcal{CP})$.

## Source correspondence

* `Main_Resub.tex` (`arXiv:2304.09188v1`):
  - Section 1 (`line 111`) & Section 2 (`lines 140–152`) & Section 4 (`line 220`):
    `HasRepeatedEigenvalue2`, `IsExceptionalPoint2`, `IsNondefectiveDegeneracy2`, identity-shift
    invariance, and eigenvalue/eigenvector coalescence.
  - Section 2 (`lines 136, 152`, Fig. 1) & Appendix A.1 (`lines 500, 507`, Fig. 6):
    `eigenvalueSq`, Fermi surface (`Re(E) = 0`), and imaginary Fermi surface (`Im(E) = 0`).
  - Section 2 `Eqs. (3)–(5)` & Appendix A.1 `Eqs. (A1)–(A16)`: discrete symmetry operators,
    Pauli classifications, parameterized two-band Hamiltonians, Multibrot fractal Hamiltonians,
    and Fermi-surface exchange.
  - Section 5 (`lines 247–252`, Fig. 4): `ptNewtonHam2D` and
    `isExceptionalPoint2_ptNewtonHam2D_iff`.
-/

public section

namespace Papers.arxiv_2304_09188

open Matrix

/-! ### 1. General $2 \times 2$ Exceptional Points of Order 2 and Nondefective Degeneracies -/

/-- A $2 \times 2$ complex matrix $H$ has a repeated eigenvalue if its characteristic discriminant
vanishes: $(\mathrm{tr}\,H)^2 = 4 \det H$. -/
def HasRepeatedEigenvalue2 (H : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  H.trace ^ 2 = 4 * H.det

/-- Definitional equality for `HasRepeatedEigenvalue2`. -/
theorem hasRepeatedEigenvalue2_def (H : Matrix (Fin 2) (Fin 2) ℂ) :
    HasRepeatedEigenvalue2 H = (H.trace ^ 2 = 4 * H.det) := by rfl

/-- Equivalence characterization of `HasRepeatedEigenvalue2`. -/
theorem hasRepeatedEigenvalue2_iff (H : Matrix (Fin 2) (Fin 2) ℂ) :
    HasRepeatedEigenvalue2 H ↔ H.trace ^ 2 = 4 * H.det := by rfl

/-- Cayley-Hamilton / traceless square identity for $H - (\mathrm{tr}\,H / 2) I_2$:
$(H - \frac{\mathrm{tr}\,H}{2} I_2)^2 = \frac{(\mathrm{tr}\,H)^2 - 4 \det H}{4} I_2$. -/
theorem sub_half_trace_smul_one_sq (H : Matrix (Fin 2) (Fin 2) ℂ) :
    (H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((H.trace ^ 2 - 4 * H.det) / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two] <;> ring

/-- A $2 \times 2$ matrix $H$ has a repeated eigenvalue iff
$(H - \frac{\mathrm{tr}\,H}{2} I_2)^2 = 0$. -/
theorem hasRepeatedEigenvalue2_iff_sub_sq_eq_zero (H : Matrix (Fin 2) (Fin 2) ℂ) :
    HasRepeatedEigenvalue2 H ↔
      (H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  rw [hasRepeatedEigenvalue2_iff, sub_half_trace_smul_one_sq]
  constructor
  · intro h
    have hnum : (H.trace ^ 2 - 4 * H.det) / 4 = 0 := by rw [h, sub_self, zero_div]
    rw [hnum, zero_smul]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    linear_combination 4 * h00

/-- If `HasRepeatedEigenvalue2 H`, then $H.\mathrm{charpoly} = (X - E)^2$ with
$E = \mathrm{tr}\,H / 2$. -/
theorem charpoly_eq_sq_of_hasRepeatedEigenvalue2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : HasRepeatedEigenvalue2 H) :
    H.charpoly = (Polynomial.X - Polynomial.C (H.trace / 2)) ^ 2 := by
  rw [hasRepeatedEigenvalue2_iff] at hH
  rw [Matrix.charpoly_fin_two]
  have hdet : H.det = (H.trace / 2) ^ 2 := by linear_combination -hH / 4
  have hmid : (2 : Polynomial ℂ) * Polynomial.X * Polynomial.C (H.trace / 2) =
      Polynomial.C H.trace * Polynomial.X := by
    rw [← Polynomial.C_ofNat, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← Polynomial.C_mul,
      show (2 : ℂ) * (H.trace / 2) = H.trace by ring]
  rw [hdet, sub_sq, ← Polynomial.C_pow, hmid]

/-- A $2 \times 2$ matrix has repeated eigenvalue iff its characteristic polynomial is a square
$(X - C\,E)^2$. -/
theorem hasRepeatedEigenvalue2_iff_charpoly (H : Matrix (Fin 2) (Fin 2) ℂ) :
    HasRepeatedEigenvalue2 H ↔ ∃ E : ℂ, H.charpoly = (Polynomial.X - Polynomial.C E) ^ 2 := by
  constructor
  · intro hH
    exact ⟨H.trace / 2, charpoly_eq_sq_of_hasRepeatedEigenvalue2 hH⟩
  · rintro ⟨E, hpoly⟩
    rw [Matrix.charpoly_fin_two] at hpoly
    have hc1 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 1) hpoly
    have hc0 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 0) hpoly
    have hsq : (Polynomial.X - Polynomial.C E) ^ 2 =
        Polynomial.X ^ 2 - Polynomial.C (2 * E) * Polynomial.X + Polynomial.C (E ^ 2) := by
      rw [sub_sq, ← Polynomial.C_pow, ← Polynomial.C_ofNat, mul_assoc, mul_comm Polynomial.X,
        ← mul_assoc, ← Polynomial.C_mul]
    rw [hsq] at hc1 hc0
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc1 hc0
    norm_num at hc1 hc0
    rw [hasRepeatedEigenvalue2_iff, hc1, hc0]
    ring

/-- A $2 \times 2$ complex matrix $H$ hosts a second-order exceptional point (`EP2`) when its
eigenvalues coalesce (`HasRepeatedEigenvalue2 H`) and $H$ is defective:
$H - (\mathrm{tr}\,H / 2) I_2 \ne 0$. -/
def IsExceptionalPoint2 (H : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  HasRepeatedEigenvalue2 H ∧ H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0

/-- Definitional equality for `IsExceptionalPoint2`. -/
theorem isExceptionalPoint2_def (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsExceptionalPoint2 H =
      (HasRepeatedEigenvalue2 H ∧
        H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0) := by rfl

/-- Equivalence characterization of `IsExceptionalPoint2`. -/
theorem isExceptionalPoint2_iff (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsExceptionalPoint2 H ↔
      HasRepeatedEigenvalue2 H ∧
        H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by rfl

/-- Nilpotent characterization of `IsExceptionalPoint2`: $N^2 = 0$ and $N \ne 0$ for
$N = H - (\mathrm{tr}\,H / 2) I_2$. -/
theorem isExceptionalPoint2_iff_sub_sq_eq_zero_and_ne_zero (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsExceptionalPoint2 H ↔
      (H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧
        H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  rw [isExceptionalPoint2_iff, hasRepeatedEigenvalue2_iff_sub_sq_eq_zero]

/-- A $2 \times 2$ complex matrix $H$ hosts a nondefective degeneracy (`ONP` or nondefective
intersection point) when its eigenvalues coalesce and $H = (\mathrm{tr}\,H / 2) I_2$. -/
def IsNondefectiveDegeneracy2 (H : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  HasRepeatedEigenvalue2 H ∧ H = (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional equality for `IsNondefectiveDegeneracy2`. -/
theorem isNondefectiveDegeneracy2_def (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsNondefectiveDegeneracy2 H =
      (HasRepeatedEigenvalue2 H ∧
        H = (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Equivalence characterization of `IsNondefectiveDegeneracy2`. -/
theorem isNondefectiveDegeneracy2_iff (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsNondefectiveDegeneracy2 H ↔
      HasRepeatedEigenvalue2 H ∧
        H = (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Scalar multiples of the identity automatically have a repeated eigenvalue. -/
theorem isNondefectiveDegeneracy2_iff_eq_smul_one (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsNondefectiveDegeneracy2 H ↔ H = (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [isNondefectiveDegeneracy2_iff, hasRepeatedEigenvalue2_iff_sub_sq_eq_zero]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have h0 : H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := sub_eq_zero.mpr h
  rw [h0, zero_mul]

/-- Dichotomy: every repeated eigenvalue of a $2 \times 2$ matrix is either an `EP2` or a
nondefective degeneracy. -/
theorem hasRepeatedEigenvalue2_iff_ep2_or_nondefective (H : Matrix (Fin 2) (Fin 2) ℂ) :
    HasRepeatedEigenvalue2 H ↔ IsExceptionalPoint2 H ∨ IsNondefectiveDegeneracy2 H := by
  rw [isExceptionalPoint2_iff, isNondefectiveDegeneracy2_iff, ← sub_eq_zero]
  tauto

/-- `IsExceptionalPoint2` and `IsNondefectiveDegeneracy2` are mutually exclusive. -/
theorem not_isExceptionalPoint2_and_isNondefectiveDegeneracy2 (H : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ (IsExceptionalPoint2 H ∧ IsNondefectiveDegeneracy2 H) := by
  rintro ⟨⟨_, hne⟩, ⟨_, heq⟩⟩
  exact hne (sub_eq_zero.mpr heq)

/-- A $2 \times 2$ matrix with a repeated eigenvalue is diagonalizable iff it is nondefective
($H = (\mathrm{tr}\,H / 2) I_2$). -/
theorem diagonalizable_iff_of_hasRepeatedEigenvalue2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : HasRepeatedEigenvalue2 H) :
    (∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (δ : Fin 2 → ℂ),
        (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ *
          (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = H) ↔
      H = (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · rintro ⟨P, δ, hdiag⟩
    have hmul : H * (P : Matrix (Fin 2) (Fin 2) ℂ) =
        (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ := by
      calc
        H * (P : Matrix (Fin 2) (Fin 2) ℂ)
            = (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ *
                (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [hdiag]
        _ = (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ *
              ((↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ)) := by
          simp [Matrix.mul_assoc]
        _ = (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ *
              (↑(P⁻¹ * P) : Matrix (Fin 2) (Fin 2) ℂ) := rfl
        _ = (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ := by simp
    have hPdet : (P : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit P) |>.ne_zero
    have hchar : H.charpoly = (Matrix.diagonal δ).charpoly :=
      Matrix.charpoly_eq_of_mul_eq_mul hPdet hmul
    rw [charpoly_eq_sq_of_hasRepeatedEigenvalue2 hH, Matrix.charpoly_diagonal] at hchar
    have hδ : ∀ i : Fin 2, δ i = H.trace / 2 := by
      intro i
      have hev := congr_arg (Polynomial.eval (δ i)) hchar
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_mul, Fin.prod_univ_two] at hev
      have hprod : (δ i - δ 0) * (δ i - δ 1) = 0 := by fin_cases i <;> simp [sub_self]
      rw [hprod] at hev
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hev)
    have hdiag_eq : Matrix.diagonal δ = (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hδ]
    calc
      H = (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ *
            (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) := hdiag.symm
      _ = (P : Matrix (Fin 2) (Fin 2) ℂ) *
            ((H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hdiag_eq]
      _ = (H.trace / 2) •
            ((P : Matrix (Fin 2) (Fin 2) ℂ) * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (H.trace / 2) • (↑(P * P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) := rfl
      _ = (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  · intro heq
    refine ⟨1, fun _ ↦ H.trace / 2, ?_⟩
    rw [heq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Every `IsExceptionalPoint2` matrix is non-diagonalizable (defective). -/
theorem not_diagonalizable_of_isExceptionalPoint2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hEP : IsExceptionalPoint2 H) :
    ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (δ : Fin 2 → ℂ),
        (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ *
          (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = H := by
  rw [diagonalizable_iff_of_hasRepeatedEigenvalue2 hEP.1]
  exact fun heq ↦ hEP.2 (sub_eq_zero.mpr heq)

/-- Equivalence: `IsExceptionalPoint2 H` iff $H$ has a repeated eigenvalue and is not
diagonalizable. -/
theorem isExceptionalPoint2_iff_hasRepeatedEigenvalue2_and_not_diagonalizable
    (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsExceptionalPoint2 H ↔
      HasRepeatedEigenvalue2 H ∧
        ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (δ : Fin 2 → ℂ),
            (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ *
              (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = H :=
  ⟨fun hEP ↦ ⟨hEP.1, not_diagonalizable_of_isExceptionalPoint2 hEP⟩,
   fun ⟨hH, hnd⟩ ↦ ⟨hH, fun hsub ↦
     hnd ((diagonalizable_iff_of_hasRepeatedEigenvalue2 hH).mpr (sub_eq_zero.mp hsub))⟩⟩

/-- Every `IsNondefectiveDegeneracy2` matrix is diagonalizable. -/
theorem diagonalizable_of_isNondefectiveDegeneracy2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hND : IsNondefectiveDegeneracy2 H) :
    ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (δ : Fin 2 → ℂ),
      (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal δ *
        (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = H :=
  (diagonalizable_iff_of_hasRepeatedEigenvalue2 hND.1).mpr hND.2

private theorem toLin'_sub_half_trace (H : Matrix (Fin 2) (Fin 2) ℂ) :
    (H.toLin' : Module.End ℂ (Fin 2 → ℂ)) - (H.trace / 2) • 1 =
      (H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toLin' := by
  ext v i
  simp [Matrix.toLin'_apply]

/-- At any repeated eigenvalue of a $2 \times 2$ matrix, the only possible eigenvalue of
`H.toLin'` is $\mathrm{tr}\,H / 2$. -/
theorem eq_half_trace_of_hasEigenvalue_of_hasRepeatedEigenvalue2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : HasRepeatedEigenvalue2 H) {μ : ℂ} (hμ : Module.End.HasEigenvalue H.toLin' μ) :
    μ = H.trace / 2 := by
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
  let N := H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hNv : N *ᵥ v = (μ - H.trace / 2) • v := by
    simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_mem, sub_smul]
  have hNN : N * N = 0 := (hasRepeatedEigenvalue2_iff_sub_sq_eq_zero H).mp hH
  have h0 : (μ - H.trace / 2) ^ 2 • v = 0 := by
    calc
      (μ - H.trace / 2) ^ 2 • v = (μ - H.trace / 2) • ((μ - H.trace / 2) • v) := by
        rw [sq, mul_smul]
      _ = (μ - H.trace / 2) • (N *ᵥ v) := by rw [hNv]
      _ = N *ᵥ ((μ - H.trace / 2) • v) := (Matrix.mulVec_smul N (μ - H.trace / 2) v).symm
      _ = N *ᵥ (N *ᵥ v) := by rw [hNv]
      _ = (N * N) *ᵥ v := Matrix.mulVec_mulVec v N N
      _ = 0 := by rw [hNN, Matrix.zero_mulVec]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((smul_eq_zero.mp h0).resolve_right hv_ne))

private lemma mulVec_single_one_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (M *ᵥ Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec_apply]

/-- If `HasRepeatedEigenvalue2 H`, then $\mathrm{tr}\,H / 2$ is indeed an eigenvalue of
`H.toLin'`. -/
theorem hasEigenvalue_half_trace_of_hasRepeatedEigenvalue2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : HasRepeatedEigenvalue2 H) :
    Module.End.HasEigenvalue H.toLin' (H.trace / 2) := by
  let N := H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hNN : N * N = 0 := (hasRepeatedEigenvalue2_iff_sub_sq_eq_zero H).mp hH
  by_cases hN0 : N = 0
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single 0 1)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · have hH_eq : H = (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.mp hN0
      rw [Matrix.toLin'_apply]
      nth_rw 1 [hH_eq]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    · intro h0
      have h00 := congr_fun h0 0
      simp at h00
  · have hij : ∃ i j : Fin 2, N i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hN0 (Matrix.ext h)
    rcases hij with ⟨i, j, hij⟩
    let w : Fin 2 → ℂ := Pi.single j 1
    let u : Fin 2 → ℂ := N *ᵥ w
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hui := congr_fun hu0 i
      dsimp only [u, w] at hui
      rw [mulVec_single_one_apply, Pi.zero_apply] at hui
      exact hij hui
    have hNu : N *ᵥ u = 0 := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hNN, Matrix.zero_mulVec]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hu_ne⟩
    rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
    change ((H.toLin' : Module.End ℂ (Fin 2 → ℂ)) - (H.trace / 2) • 1) u = 0
    rw [toLin'_sub_half_trace, Matrix.toLin'_apply]
    exact hNu

/-- Complete eigenvalue characterization for matrices with a repeated eigenvalue:
`Module.End.HasEigenvalue H.toLin' μ ↔ μ = H.trace / 2`. -/
theorem hasEigenvalue_iff_of_hasRepeatedEigenvalue2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : HasRepeatedEigenvalue2 H) (μ : ℂ) :
    Module.End.HasEigenvalue H.toLin' μ ↔ μ = H.trace / 2 :=
  ⟨eq_half_trace_of_hasEigenvalue_of_hasRepeatedEigenvalue2 hH,
    fun h ↦ h ▸ hasEigenvalue_half_trace_of_hasRepeatedEigenvalue2 hH⟩

/-- At an `IsExceptionalPoint2`, the eigenspace of the coalesced eigenvalue $\mathrm{tr}\,H / 2$
is strictly 1-dimensional. -/
theorem finrank_eigenspace_of_isExceptionalPoint2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hEP : IsExceptionalPoint2 H) :
    Module.finrank ℂ (Module.End.eigenspace H.toLin' (H.trace / 2)) = 1 := by
  let V := Module.End.eigenspace H.toLin' (H.trace / 2)
  have hpos : 0 < Module.finrank ℂ V := by
    have heig := hasEigenvalue_half_trace_of_hasRepeatedEigenvalue2 hEP.1
    rw [Module.End.hasEigenvalue_iff] at heig
    simpa only [finrank_bot] using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr heig)
  have hlt_top : V < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hker :
        LinearMap.ker (H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toLin' = ⊤ := by
      rw [← toLin'_sub_half_trace, ← Module.End.eigenspace_def]
      exact htop
    rw [LinearMap.ker_eq_top] at hker
    exact hEP.2 (Matrix.toLin'.injective (by simp [hker]))
  have hlt2 : Module.finrank ℂ V < 2 := by
    simpa only [finrank_top, Module.finrank_fin_fun] using
      Submodule.finrank_lt_finrank_of_lt hlt_top
  dsimp only [V] at hpos hlt2
  omega

/-- At an `IsExceptionalPoint2`, all eigenvectors coalesce onto a single 1D line: any two
eigenvectors of `H.toLin'` are scalar multiples of each other. -/
theorem eigenvectors_collinear_of_isExceptionalPoint2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hEP : IsExceptionalPoint2 H) {μ₁ μ₂ : ℂ} {v₁ v₂ : Fin 2 → ℂ}
    (hv₁ : Module.End.HasEigenvector H.toLin' μ₁ v₁)
    (hv₂ : Module.End.HasEigenvector H.toLin' μ₂ v₂) :
    ∃ c : ℂ, v₂ = c • v₁ := by
  have hμ₁ : μ₁ = H.trace / 2 :=
    eq_half_trace_of_hasEigenvalue_of_hasRepeatedEigenvalue2 hEP.1
      (Module.End.hasEigenvalue_of_hasEigenvector hv₁)
  have hμ₂ : μ₂ = H.trace / 2 :=
    eq_half_trace_of_hasEigenvalue_of_hasRepeatedEigenvalue2 hEP.1
      (Module.End.hasEigenvalue_of_hasEigenvector hv₂)
  let V := Module.End.eigenspace H.toLin' (H.trace / 2)
  have h1 : v₁ ∈ V := by dsimp only [V]; rw [← hμ₁]; exact hv₁.1
  have h2 : v₂ ∈ V := by dsimp only [V]; rw [← hμ₂]; exact hv₂.1
  obtain ⟨⟨v₀, _⟩, _, hspan⟩ :=
    (finrank_eq_one_iff' (K := ℂ) (V := V)).mp (finrank_eigenspace_of_isExceptionalPoint2 hEP)
  obtain ⟨c₁, hc₁⟩ := hspan ⟨v₁, h1⟩
  obtain ⟨c₂, hc₂⟩ := hspan ⟨v₂, h2⟩
  have hv₁' : c₁ • v₀ = v₁ := congr_arg Subtype.val hc₁
  have hv₂' : c₂ • v₀ = v₂ := congr_arg Subtype.val hc₂
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hv₁.2 (by simpa [h0] using hv₁'.symm)
  refine ⟨c₂ / c₁, ?_⟩
  rw [← hv₂', ← hv₁', smul_smul, div_mul_cancel₀ c₂ hc₁_ne]

/-- At a nondefective degeneracy (`ONP`), the eigenspace of $\mathrm{tr}\,H / 2$ is the entire
space $\mathbb{C}^2$. -/
theorem eigenspace_of_isNondefectiveDegeneracy2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hND : IsNondefectiveDegeneracy2 H) :
    Module.End.eigenspace H.toLin' (H.trace / 2) = ⊤ := by
  have h0 : H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := sub_eq_zero.mpr hND.2
  rw [Module.End.eigenspace_def, toLin'_sub_half_trace, h0, map_zero, LinearMap.ker_zero]

/-- At a nondefective degeneracy, the eigenspace has dimension 2. -/
theorem finrank_eigenspace_of_isNondefectiveDegeneracy2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hND : IsNondefectiveDegeneracy2 H) :
    Module.finrank ℂ (Module.End.eigenspace H.toLin' (H.trace / 2)) = 2 := by
  rw [eigenspace_of_isNondefectiveDegeneracy2 hND, finrank_top, Module.finrank_fin_fun]

/-- For a traceless matrix `pauliVec d`, `HasRepeatedEigenvalue2` is equivalent to
$(\mathbf{d} \cdot \boldsymbol{\sigma})^2 = 0$. -/
theorem hasRepeatedEigenvalue2_pauliVec_iff_sq_eq_zero (d : Fin 3 → ℂ) :
    HasRepeatedEigenvalue2 (pauliVec d) ↔ pauliVec d * pauliVec d = 0 := by
  rw [hasRepeatedEigenvalue2_iff_sub_sq_eq_zero, trace_pauliVec, zero_div, zero_smul, sub_zero]

/-- For a traceless matrix `pauliVec d`, `IsExceptionalPoint2` is equivalent to nilpotency
$(\mathbf{d} \cdot \boldsymbol{\sigma})^2 = 0$ with
$\mathbf{d} \cdot \boldsymbol{\sigma} \ne 0$. -/
theorem isExceptionalPoint2_pauliVec_iff (d : Fin 3 → ℂ) :
    IsExceptionalPoint2 (pauliVec d) ↔ pauliVec d * pauliVec d = 0 ∧ pauliVec d ≠ 0 := by
  rw [isExceptionalPoint2_iff_sub_sq_eq_zero_and_ne_zero, trace_pauliVec, zero_div, zero_smul,
    sub_zero]

/-- For a traceless matrix `pauliVec d`, `IsNondefectiveDegeneracy2` holds iff
`pauliVec d = 0`. -/
theorem isNondefectiveDegeneracy2_pauliVec_iff (d : Fin 3 → ℂ) :
    IsNondefectiveDegeneracy2 (pauliVec d) ↔ pauliVec d = 0 := by
  rw [isNondefectiveDegeneracy2_iff_eq_smul_one, trace_pauliVec, zero_div, zero_smul]

/-- Shifting a $2 \times 2$ Hamiltonian by $c_0 I_2$ leaves $H - (\mathrm{tr}\,H / 2) I_2$
invariant. -/
theorem sub_half_trace_smul_one_add_smul_one (H : Matrix (Fin 2) (Fin 2) ℂ) (c₀ : ℂ) :
    (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
        ((H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace / 2) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      H - (H.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have htr : (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = H.trace + 2 * c₀ := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [smul_eq_mul, mul_comm]
  rw [htr]
  have hhalf : (H.trace + 2 * c₀) / 2 = H.trace / 2 + c₀ := by ring
  rw [hhalf, add_smul]
  abel

/-- Adding $c_0 I_2$ preserves `HasRepeatedEigenvalue2` (justifying neglecting $c_0 I_2$ in
Eq. (3)). -/
theorem hasRepeatedEigenvalue2_add_smul_one (H : Matrix (Fin 2) (Fin 2) ℂ) (c₀ : ℂ) :
    HasRepeatedEigenvalue2 (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      HasRepeatedEigenvalue2 H := by
  rw [hasRepeatedEigenvalue2_iff_sub_sq_eq_zero, hasRepeatedEigenvalue2_iff_sub_sq_eq_zero,
    sub_half_trace_smul_one_add_smul_one]

/-- Adding $c_0 I_2$ preserves `IsExceptionalPoint2`. -/
theorem isExceptionalPoint2_add_smul_one (H : Matrix (Fin 2) (Fin 2) ℂ) (c₀ : ℂ) :
    IsExceptionalPoint2 (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      IsExceptionalPoint2 H := by
  rw [isExceptionalPoint2_iff, isExceptionalPoint2_iff, hasRepeatedEigenvalue2_add_smul_one,
    sub_half_trace_smul_one_add_smul_one]

/-- Adding $c_0 I_2$ preserves `IsNondefectiveDegeneracy2`. -/
theorem isNondefectiveDegeneracy2_add_smul_one (H : Matrix (Fin 2) (Fin 2) ℂ) (c₀ : ℂ) :
    IsNondefectiveDegeneracy2 (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      IsNondefectiveDegeneracy2 H := by
  rw [isNondefectiveDegeneracy2_iff, isNondefectiveDegeneracy2_iff,
    hasRepeatedEigenvalue2_add_smul_one, ← sub_eq_zero, ← sub_eq_zero (a := H),
    sub_half_trace_smul_one_add_smul_one]

/-- Adding $c_0 I_2$ shifts every eigenvalue of $H$ by $c_0$. -/
theorem hasEigenvalue_add_smul_one_iff (H : Matrix (Fin 2) (Fin 2) ℂ) (c₀ μ : ℂ) :
    Module.End.HasEigenvalue (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toLin' μ ↔
      Module.End.HasEigenvalue H.toLin' (μ - c₀) := by
  have hlin : (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toLin' =
      H.toLin' + c₀ • LinearMap.id := by
    ext v i
    simp [Matrix.toLin'_apply]
  rw [hlin, Module.End.hasEigenvalue_add_iff]

/-- At a repeated eigenvalue, adding $c_0 I_2$ shifts the coalesced eigenvalue from
$\mathrm{tr}\,H / 2$ to $\mathrm{tr}\,H / 2 + c_0$ in the characteristic polynomial. -/
theorem charpoly_add_smul_one_of_hasRepeatedEigenvalue2 {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : HasRepeatedEigenvalue2 H) (c₀ : ℂ) :
    (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).charpoly =
      (Polynomial.X - Polynomial.C (H.trace / 2 + c₀)) ^ 2 := by
  rw [charpoly_eq_sq_of_hasRepeatedEigenvalue2
    ((hasRepeatedEigenvalue2_add_smul_one H c₀).mpr hH)]
  have htr : (H + c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace / 2 = H.trace / 2 + c₀ := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [smul_eq_mul]
    ring
  rw [htr]

/-! ### 2. Squared Energy, Fermi Surface (`Re(E) = 0`), and Imaginary FS (`Im(E) = 0`) -/

/-- Squared energy $E^2 = d_0^2 + d_1^2 + d_2^2$ for a traceless two-band Pauli vector
$\mathbf{d} \cdot \boldsymbol{\sigma}$. -/
def eigenvalueSq (d : Fin 3 → ℂ) : ℂ :=
  d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2

/-- Definitional unfolding of `eigenvalueSq`. -/
theorem eigenvalueSq_def (d : Fin 3 → ℂ) :
    eigenvalueSq d = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by rfl

@[simp]
theorem eigenvalueSq_vec (a b c : ℂ) :
    eigenvalueSq ![a, b, c] = a ^ 2 + b ^ 2 + c ^ 2 := by rfl

/-- Determinant of `pauliVec d` in terms of `eigenvalueSq d`. -/
theorem det_pauliVec_eq_neg_eigenvalueSq (d : Fin 3 → ℂ) :
    (pauliVec d).det = -eigenvalueSq d :=
  det_pauliVec d

/-- Characteristic polynomial of `pauliVec d` in terms of `eigenvalueSq d`. -/
theorem charpoly_pauliVec_eq (d : Fin 3 → ℂ) :
    (pauliVec d).charpoly = Polynomial.X ^ 2 - Polynomial.C (eigenvalueSq d) :=
  charpoly_pauliVec d

/-- `HasRepeatedEigenvalue2` for `pauliVec d` holds iff `eigenvalueSq d = 0`. -/
theorem hasRepeatedEigenvalue2_pauliVec_iff (d : Fin 3 → ℂ) :
    HasRepeatedEigenvalue2 (pauliVec d) ↔ eigenvalueSq d = 0 := by
  rw [hasRepeatedEigenvalue2_pauliVec_iff_sq_eq_zero, pauliVec_sq_eq_zero_iff, eigenvalueSq_def]

/-- `IsExceptionalPoint2` for `pauliVec d` holds iff `eigenvalueSq d = 0` and at least one
component of `d` is nonzero. -/
theorem isExceptionalPoint2_pauliVec_iff_eigenvalueSq (d : Fin 3 → ℂ) :
    IsExceptionalPoint2 (pauliVec d) ↔
      eigenvalueSq d = 0 ∧ (d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0) := by
  rw [isExceptionalPoint2_pauliVec_iff, pauliVec_sq_eq_zero_iff, ← eigenvalueSq_def,
    ne_eq, pauliVec_eq_zero_iff]
  tauto

/-- A scalar $E \in \mathbb{C}$ is an eigenvalue of `pauliVec d` if and only if
$E^2 = \text{eigenvalueSq } d$. -/
theorem hasEigenvalue_pauliVec_iff (d : Fin 3 → ℂ) (E : ℂ) :
    Module.End.HasEigenvalue (pauliVec d).toLin' E ↔ E ^ 2 = eigenvalueSq d := by
  constructor
  · intro hE
    obtain ⟨v, hv_mem, hv_ne⟩ := hE.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
    have hsq : (pauliVec d * pauliVec d) *ᵥ v = E ^ 2 • v := by
      calc
        (pauliVec d * pauliVec d) *ᵥ v = pauliVec d *ᵥ (pauliVec d *ᵥ v) :=
          (Matrix.mulVec_mulVec v (pauliVec d) (pauliVec d)).symm
        _ = pauliVec d *ᵥ (E • v) := by rw [hv_mem]
        _ = E • (pauliVec d *ᵥ v) := Matrix.mulVec_smul (pauliVec d) E v
        _ = E ^ 2 • v := by rw [hv_mem, smul_smul, sq]
    rw [pauliVec_sq, ← eigenvalueSq_def, Matrix.smul_mulVec, Matrix.one_mulVec] at hsq
    exact (smul_left_injective ℂ hv_ne hsq).symm
  · intro hE2
    have hprod :
        (pauliVec d - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (pauliVec d + E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      rw [pauliVec_sq, ← eigenvalueSq_def, ← sq, hE2]
      abel
    by_cases hplus : pauliVec d + E • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0
    · have htr := congr_arg Matrix.trace hplus
      simp only [Matrix.trace_add, trace_pauliVec, zero_add, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.trace_zero] at htr
      have hE0 : E = 0 := by linear_combination htr / 2
      have hd0 : pauliVec d = 0 := by simpa [hE0] using hplus
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single 0 1)
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · simp [hd0, hE0]
      · intro h0
        have h00 := congr_fun h0 0
        simp at h00
    · obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2,
          (pauliVec d + E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j ≠ 0 := by
        by_contra h
        push Not at h
        exact hplus (Matrix.ext h)
      let v : Fin 2 → ℂ := (pauliVec d + E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ Pi.single j 1
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hvi := congr_fun hv0 i
        dsimp only [v] at hvi
        rw [mulVec_single_one_apply, Pi.zero_apply] at hvi
        exact hij hvi
      have hv_eig : (pauliVec d).toLin' v = E • v := by
        have hmul : (pauliVec d - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 := by
          calc
            (pauliVec d - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v
                = (pauliVec d - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
                    ((pauliVec d + E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ Pi.single j 1) := rfl
            _ = ((pauliVec d - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
                    (pauliVec d + E • (1 : Matrix (Fin 2) (Fin 2) ℂ))) *ᵥ Pi.single j 1 :=
              Matrix.mulVec_mulVec (Pi.single j 1) _ _
            _ = 0 := by rw [hprod, Matrix.zero_mulVec]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
        exact hmul
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hv_eig, hv_ne⟩

/-- Away from $E = 0$, a complex number $z$ has a purely imaginary square root ($E \ne 0$,
$\mathrm{Re}(E) = 0$) iff $z$ is a strictly negative real number. -/
theorem exists_sq_eq_and_ne_zero_and_re_eq_zero_iff (z : ℂ) :
    (∃ E : ℂ, E ^ 2 = z ∧ E ≠ 0 ∧ E.re = 0) ↔ z.im = 0 ∧ z.re < 0 := by
  constructor
  · rintro ⟨E, rfl, hE_ne, hE_re⟩
    have hE_im : E.im ≠ 0 := fun h0 ↦ hE_ne (Complex.ext hE_re h0)
    refine ⟨?_, ?_⟩
    · simp [sq, hE_re]
    · simp [sq, hE_re, mul_self_pos.mpr hE_im]
  · rintro ⟨hz_im, hz_re⟩
    refine ⟨Complex.I * (Real.sqrt (-z.re) : ℂ), ?_, ?_, ?_⟩
    · apply Complex.ext
      · simp [sq, Real.mul_self_sqrt (le_of_lt (neg_pos.mpr hz_re))]
      · simp [sq, hz_im]
    · intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        one_mul, mul_zero, Complex.zero_im] at him
      have hpos : 0 < Real.sqrt (-z.re) := Real.sqrt_pos.mpr (neg_pos.mpr hz_re)
      linarith
    · simp

/-- Away from $E = 0$, a complex number $z$ has a nonzero real square root ($E \ne 0$,
$\mathrm{Im}(E) = 0$) iff $z$ is a strictly positive real number. -/
theorem exists_sq_eq_and_ne_zero_and_im_eq_zero_iff (z : ℂ) :
    (∃ E : ℂ, E ^ 2 = z ∧ E ≠ 0 ∧ E.im = 0) ↔ z.im = 0 ∧ 0 < z.re := by
  constructor
  · rintro ⟨E, rfl, hE_ne, hE_im⟩
    have hE_re : E.re ≠ 0 := fun h0 ↦ hE_ne (Complex.ext h0 hE_im)
    refine ⟨?_, ?_⟩
    · simp [sq, hE_im]
    · simp [sq, hE_im, mul_self_pos.mpr hE_re]
  · rintro ⟨hz_im, hz_re⟩
    refine ⟨(Real.sqrt z.re : ℂ), ?_, ?_, ?_⟩
    · apply Complex.ext
      · simp [sq, Real.mul_self_sqrt (le_of_lt hz_re)]
      · simp [sq, hz_im]
    · intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.ofReal_re, Complex.zero_re] at hre
      have hpos : 0 < Real.sqrt z.re := Real.sqrt_pos.mpr hz_re
      linarith
    · simp

/-- Including $E = 0$, $\mathrm{Re}(E) = 0$ with $E^2 = z$ holds iff $z \in (-\infty, 0]$. -/
theorem exists_sq_eq_and_re_eq_zero_iff (z : ℂ) :
    (∃ E : ℂ, E ^ 2 = z ∧ E.re = 0) ↔ z.im = 0 ∧ z.re ≤ 0 := by
  constructor
  · rintro ⟨E, rfl, hE_re⟩
    refine ⟨by simp [sq, hE_re], by simp [sq, hE_re, mul_self_nonneg]⟩
  · rintro ⟨hz_im, hz_re⟩
    rcases eq_or_lt_of_le hz_re with h0 | hlt
    · exact ⟨0, by apply Complex.ext <;> simp [h0, hz_im], rfl⟩
    · obtain ⟨E, hE2, _, hEre⟩ := (exists_sq_eq_and_ne_zero_and_re_eq_zero_iff z).mpr ⟨hz_im, hlt⟩
      exact ⟨E, hE2, hEre⟩

/-- Including $E = 0$, $\mathrm{Im}(E) = 0$ with $E^2 = z$ holds iff $z \in [0, \infty)$. -/
theorem exists_sq_eq_and_im_eq_zero_iff (z : ℂ) :
    (∃ E : ℂ, E ^ 2 = z ∧ E.im = 0) ↔ z.im = 0 ∧ 0 ≤ z.re := by
  constructor
  · rintro ⟨E, rfl, hE_im⟩
    refine ⟨by simp [sq, hE_im], by simp [sq, hE_im, mul_self_nonneg]⟩
  · rintro ⟨hz_im, hz_re⟩
    rcases eq_or_lt_of_le hz_re with h0 | hlt
    · exact ⟨0, by apply Complex.ext <;> simp [h0, hz_im], rfl⟩
    · obtain ⟨E, hE2, _, hEim⟩ := (exists_sq_eq_and_ne_zero_and_im_eq_zero_iff z).mpr ⟨hz_im, hlt⟩
      exact ⟨E, hE2, hEim⟩

/-- Fermi surface criterion (`Fig. 1` & `Fig. 6`): for real squared spectrum
(`(eigenvalueSq d).im = 0`), $\mathrm{Re}(E) = 0$ ($E \ne 0$) holds iff $E^2 < 0$. -/
theorem fermiSurface_eigenvalueSq_iff {d : Fin 3 → ℂ} (hreal : (eigenvalueSq d).im = 0) :
    (∃ E : ℂ, E ^ 2 = eigenvalueSq d ∧ E ≠ 0 ∧ E.re = 0) ↔ (eigenvalueSq d).re < 0 := by
  rw [exists_sq_eq_and_ne_zero_and_re_eq_zero_iff]
  simp [hreal]

/-- Imaginary Fermi surface criterion (`Appendix A.1`, line 500): for real squared spectrum,
$\mathrm{Im}(E) = 0$ ($E \ne 0$) holds iff $E^2 > 0$. -/
theorem imagFermiSurface_eigenvalueSq_iff {d : Fin 3 → ℂ} (hreal : (eigenvalueSq d).im = 0) :
    (∃ E : ℂ, E ^ 2 = eigenvalueSq d ∧ E ≠ 0 ∧ E.im = 0) ↔ 0 < (eigenvalueSq d).re := by
  rw [exists_sq_eq_and_ne_zero_and_im_eq_zero_iff]
  simp [hreal]

/-- Fermi surface criterion directly in terms of eigenvalues of `pauliVec d`. -/
theorem fermiSurface_pauliVec_iff {d : Fin 3 → ℂ} (hreal : (eigenvalueSq d).im = 0) :
    (∃ E : ℂ, Module.End.HasEigenvalue (pauliVec d).toLin' E ∧ E ≠ 0 ∧ E.re = 0) ↔
      (eigenvalueSq d).re < 0 := by
  simp_rw [hasEigenvalue_pauliVec_iff]
  exact fermiSurface_eigenvalueSq_iff hreal

/-- Imaginary Fermi surface criterion directly in terms of eigenvalues of `pauliVec d`. -/
theorem imagFermiSurface_pauliVec_iff {d : Fin 3 → ℂ} (hreal : (eigenvalueSq d).im = 0) :
    (∃ E : ℂ, Module.End.HasEigenvalue (pauliVec d).toLin' E ∧ E ≠ 0 ∧ E.im = 0) ↔
      0 < (eigenvalueSq d).re := by
  simp_rw [hasEigenvalue_pauliVec_iff]
  exact imagFermiSurface_eigenvalueSq_iff hreal

/-! ### 3. Discrete Non-Hermitian Symmetries and Pauli Classifications (Eqs. 3, A1–A8) -/

/-- $\mathcal{PT}$ symmetry (`Eq. (A1)`): $U H U^{-1} = H^*$, written
$U H U^\dagger = H.\mathrm{map\ star}$ for $U \in \mathrm{U}(2)$. -/
def IsPTSymmetric (U : Matrix.unitaryGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ) = H.map star

/-- Pseudo-Hermiticity (`Eq. (A2)`): $U H U^{-1} = H^\dagger$. -/
def IsPseudoHermitian (U : Matrix.unitaryGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    Prop :=
  (U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ) = Hᴴ

/-- Chiral symmetry (`Eq. (A3)`): $U H U^{-1} = -H^\dagger$. -/
def IsChiralSymmetric (U : Matrix.unitaryGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    Prop :=
  (U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ) = -Hᴴ

/-- Particle-hole symmetry (`Eq. (A4)`): $U H U^{-1} = -H^*$. -/
def IsParticleHoleSymmetric (U : Matrix.unitaryGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    Prop :=
  (U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ) = -(H.map star)

theorem isPTSymmetric_iff (U : Matrix.unitaryGroup (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsPTSymmetric U H ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ) =
        H.map star := by rfl

theorem isPseudoHermitian_iff (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsPseudoHermitian U H ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ) = Hᴴ := by rfl

theorem isChiralSymmetric_iff (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsChiralSymmetric U H ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ) = -Hᴴ := by rfl

theorem isParticleHoleSymmetric_iff (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsParticleHoleSymmetric U H ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ) =
        -(H.map star) := by rfl

private lemma unitary_coe_inv_eq_star (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = star (U : Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.inv_eq_right_inv ((Matrix.mem_unitaryGroup_iff).mp U.2)

/-- $\mathcal{PT}$ symmetry (`Eq. (A1)`) in inverse form $U H U^{-1} = H^*$. -/
theorem isPTSymmetric_iff_mul_inv (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsPTSymmetric U H ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) * H * (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        H.map star := by
  rw [isPTSymmetric_iff, unitary_coe_inv_eq_star]

/-- Pseudo-Hermiticity (`Eq. (A2)`) in inverse form $U H U^{-1} = H^\dagger$. -/
theorem isPseudoHermitian_iff_mul_inv (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsPseudoHermitian U H ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) * H * (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = Hᴴ := by
  rw [isPseudoHermitian_iff, unitary_coe_inv_eq_star]

/-- Chiral symmetry (`Eq. (A3)`) in inverse form $U H U^{-1} = -H^\dagger$. -/
theorem isChiralSymmetric_iff_mul_inv (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsChiralSymmetric U H ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) * H * (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = -Hᴴ := by
  rw [isChiralSymmetric_iff, unitary_coe_inv_eq_star]

/-- Particle-hole symmetry (`Eq. (A4)`) in inverse form $U H U^{-1} = -H^*$. -/
theorem isParticleHoleSymmetric_iff_mul_inv (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsParticleHoleSymmetric U H ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) * H * (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        -(H.map star) := by
  rw [isParticleHoleSymmetric_iff, unitary_coe_inv_eq_star]

/-- Any of the four discrete symmetries forces $\det H \in \mathbb{R}$, so for traceless $H$
the squared energy $E^2 = -\det H$ is always real (reducing the `EP2` condition from two real
equations to one). -/
theorem det_im_eq_zero_of_discreteSymmetry {U : Matrix.unitaryGroup (Fin 2) ℂ}
    {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : IsPTSymmetric U H ∨ IsPseudoHermitian U H ∨ IsChiralSymmetric U H ∨
      IsParticleHoleSymmetric U H) :
    H.det.im = 0 := by
  have hdet_conj :
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * H * star (U : Matrix (Fin 2) (Fin 2) ℂ)).det = H.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    have hU : (U : Matrix (Fin 2) (Fin 2) ℂ).det *
        (star (U : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
      rw [← Matrix.det_mul, (Matrix.mem_unitaryGroup_iff).mp U.2, Matrix.det_one]
    linear_combination H.det * hU
  have hdet_map : (H.map star).det = star H.det := by simp [Matrix.det_fin_two]
  have hdet_conjT : (Hᴴ).det = star H.det := by simp [Matrix.det_conjTranspose]
  have hstar : star H.det = H.det := by
    rcases hsym with hPT | hpsH | hCS | hCP
    · have h := congr_arg Matrix.det hPT
      rw [hdet_conj, hdet_map] at h
      exact h.symm
    · have h := congr_arg Matrix.det hpsH
      rw [hdet_conj, hdet_conjT] at h
      exact h.symm
    · have h := congr_arg Matrix.det hCS
      rw [hdet_conj, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul, hdet_conjT] at h
      exact h.symm
    · have h := congr_arg Matrix.det hCP
      rw [hdet_conj, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul, hdet_map] at h
      exact h.symm
  exact Complex.conj_eq_iff_im.mp hstar

/-- The identity unitary operator $U_{\mathcal{PT}} = \sigma^0 = I_2 \in \mathrm{U}(2)$. -/
def unitaryOne : Matrix.unitaryGroup (Fin 2) ℂ :=
  1

/-- The Pauli-$\sigma^x$ unitary operator $U_{\mathrm{psH}} = U_{\mathcal{CP}} = \sigma^x \in
\mathrm{U}(2)$. -/
def unitaryPauliX : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.pauliXFin ℂ, (Matrix.mem_unitaryGroup_iff).mpr (by
    rw [Matrix.star_eq_conjTranspose, (Matrix.isHermitian_pauliXFin ℂ).eq,
      Matrix.pauliXFin_mul_pauliXFin])⟩

/-- The Pauli-$\sigma^z$ unitary operator $U_{\mathrm{CS}} = \sigma^z \in \mathrm{U}(2)$. -/
def unitaryPauliZ : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.pauliZFin ℂ, (Matrix.mem_unitaryGroup_iff).mpr (by
    rw [Matrix.star_eq_conjTranspose, (Matrix.isHermitian_pauliZFin ℂ).eq,
      Matrix.pauliZFin_mul_pauliZFin])⟩

@[simp]
theorem unitaryOne_coe : (unitaryOne : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by rfl

@[simp]
theorem unitaryPauliX_coe : (unitaryPauliX : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.pauliXFin ℂ := by
  rfl

@[simp]
theorem unitaryPauliZ_coe : (unitaryPauliZ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.pauliZFin ℂ := by
  rfl

/-- With $U_{\mathcal{PT}} = I_2$, $\mathcal{PT}$ symmetry holds iff $H$ has purely real
entries (Section 2, line 140). -/
theorem isPTSymmetric_unitaryOne_iff_real_entries (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsPTSymmetric unitaryOne H ↔ ∀ i j : Fin 2, (H i j).im = 0 := by
  rw [isPTSymmetric_iff, unitaryOne_coe, one_mul, star_one, mul_one]
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun h i) j
    simp only [Matrix.map_apply, Complex.star_def] at hij
    exact Complex.conj_eq_iff_im.mp hij.symm
  · intro him
    ext i j
    simp only [Matrix.map_apply, Complex.star_def]
    exact (Complex.conj_eq_iff_im.mpr (him i j)).symm

private theorem eq_conj_iff_im_eq_zero {z : ℂ} : z = star z ↔ z.im = 0 := by
  rw [eq_comm, Complex.star_def, Complex.conj_eq_iff_im]

private theorem eq_neg_conj_iff_re_eq_zero {z : ℂ} : z = -star z ↔ z.re = 0 := by
  rw [Complex.star_def, Complex.ext_iff]
  simp only [Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg, and_true]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Complete classification of $\mathcal{PT}$-symmetric traceless two-band matrices (`Eq. (3)` &
`Eq. (A5)`): $d_0, d_2 \in \mathbb{R}$ and $d_1 \in i\mathbb{R}$. -/
theorem isPTSymmetric_pauliVec_iff (d : Fin 3 → ℂ) :
    IsPTSymmetric unitaryOne (pauliVec d) ↔
      (d 0).im = 0 ∧ (d 1).re = 0 ∧ (d 2).im = 0 := by
  rw [isPTSymmetric_iff, unitaryOne_coe, one_mul, star_one, mul_one, map_star_pauliVec,
    ← sub_eq_zero]
  have hsub :
      pauliVec d - pauliVec ![star (d 0), -star (d 1), star (d 2)] =
        pauliVec ![d 0 - star (d 0), d 1 - (-star (d 1)), d 2 - star (d 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsub, pauliVec_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_eq_zero,
    eq_conj_iff_im_eq_zero, eq_neg_conj_iff_re_eq_zero]

/-- Complete classification of pseudo-Hermitian traceless two-band matrices with
$U_{\mathrm{psH}} = \sigma^x$ (`Eq. (A6)`):
$d_0 \in \mathbb{R}$ and $d_1, d_2 \in i\mathbb{R}$. -/
theorem isPseudoHermitian_pauliVec_iff (d : Fin 3 → ℂ) :
    IsPseudoHermitian unitaryPauliX (pauliVec d) ↔
      (d 0).im = 0 ∧ (d 1).re = 0 ∧ (d 2).re = 0 := by
  rw [isPseudoHermitian_iff, unitaryPauliX_coe, Matrix.star_eq_conjTranspose,
    (Matrix.isHermitian_pauliXFin ℂ).eq, pauliXFin_conj_pauliVec, conjTranspose_pauliVec,
    ← sub_eq_zero]
  have hsub :
      pauliVec ![d 0, -d 1, -d 2] - pauliVec ![star (d 0), star (d 1), star (d 2)] =
        pauliVec ![d 0 - star (d 0), -(d 1 - (-star (d 1))), -(d 2 - (-star (d 2)))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsub, pauliVec_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_eq_zero,
    sub_eq_zero, eq_conj_iff_im_eq_zero, eq_neg_conj_iff_re_eq_zero]

/-- Complete classification of chirally symmetric traceless two-band matrices with
$U_{\mathrm{CS}} = \sigma^z$ (`Eq. (A7)`): $d_0, d_1 \in \mathbb{R}$ and $d_2 \in i\mathbb{R}$. -/
theorem isChiralSymmetric_pauliVec_iff (d : Fin 3 → ℂ) :
    IsChiralSymmetric unitaryPauliZ (pauliVec d) ↔
      (d 0).im = 0 ∧ (d 1).im = 0 ∧ (d 2).re = 0 := by
  rw [isChiralSymmetric_iff, unitaryPauliZ_coe, Matrix.star_eq_conjTranspose,
    (Matrix.isHermitian_pauliZFin ℂ).eq, pauliZFin_conj_pauliVec, conjTranspose_pauliVec,
    ← sub_eq_zero]
  have hsub :
      pauliVec ![-d 0, -d 1, d 2] - (-pauliVec ![star (d 0), star (d 1), star (d 2)]) =
        pauliVec ![-(d 0 - star (d 0)), -(d 1 - star (d 1)), d 2 - (-star (d 2))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsub, pauliVec_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_eq_zero,
    sub_eq_zero, eq_conj_iff_im_eq_zero, eq_neg_conj_iff_re_eq_zero]

/-- Complete classification of particle-hole symmetric traceless two-band matrices with
$U_{\mathcal{CP}} = \sigma^x$ (`Eq. (A8)`):
$d_0, d_1 \in i\mathbb{R}$ and $d_2 \in \mathbb{R}$. -/
theorem isParticleHoleSymmetric_pauliVec_iff (d : Fin 3 → ℂ) :
    IsParticleHoleSymmetric unitaryPauliX (pauliVec d) ↔
      (d 0).re = 0 ∧ (d 1).re = 0 ∧ (d 2).im = 0 := by
  rw [isParticleHoleSymmetric_iff, unitaryPauliX_coe, Matrix.star_eq_conjTranspose,
    (Matrix.isHermitian_pauliXFin ℂ).eq, pauliXFin_conj_pauliVec, map_star_pauliVec, ← sub_eq_zero]
  have hsub :
      pauliVec ![d 0, -d 1, -d 2] - (-pauliVec ![star (d 0), -star (d 1), star (d 2)]) =
        pauliVec ![d 0 - (-star (d 0)), -(d 1 - (-star (d 1))), -(d 2 - star (d 2))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsub, pauliVec_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_eq_zero,
    sub_eq_zero, eq_conj_iff_im_eq_zero, eq_neg_conj_iff_re_eq_zero]

/-! ### 4. Parameterized Two-Band Hamiltonians and EP2 Criteria (Eqs. 3–4, A5–A12) -/

/-- $\mathcal{PT}$-symmetric two-band Hamiltonian `Eq. (3)` / `Eq. (A5)`:
$H_{\mathcal{PT}}^{2b} = d_{R,x}\sigma^x + i d_{I,y}\sigma^y + d_{R,z}\sigma^z$. -/
def ptTwoBandHam (dRx dIy dRz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliVec ![(dRx : ℂ), Complex.I * (dIy : ℂ), (dRz : ℂ)]

/-- Pseudo-Hermitian two-band Hamiltonian `Eq. (A6)`:
$H_{\mathrm{psH}} = d_{R,x}\sigma^x + i d_{I,y}\sigma^y + i d_{I,z}\sigma^z$. -/
def psHTwoBandHam (dRx dIy dIz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliVec ![(dRx : ℂ), Complex.I * (dIy : ℂ), Complex.I * (dIz : ℂ)]

/-- Chirally symmetric two-band Hamiltonian `Eq. (A7)`:
$H_{\mathrm{CS}} = d_{R,x}\sigma^x + d_{R,y}\sigma^y + i d_{I,z}\sigma^z$. -/
def csTwoBandHam (dRx dRy dIz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliVec ![(dRx : ℂ), (dRy : ℂ), Complex.I * (dIz : ℂ)]

/-- Particle-hole symmetric two-band Hamiltonian `Eq. (A8)`:
$H_{\mathcal{CP}} = i d_{I,x}\sigma^x + i d_{I,y}\sigma^y + d_{R,z}\sigma^z$. -/
def cpTwoBandHam (dIx dIy dRz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliVec ![Complex.I * (dIx : ℂ), Complex.I * (dIy : ℂ), (dRz : ℂ)]

theorem ptTwoBandHam_def (dRx dIy dRz : ℝ) :
    ptTwoBandHam dRx dIy dRz = pauliVec ![(dRx : ℂ), Complex.I * (dIy : ℂ), (dRz : ℂ)] := by
  rfl

theorem psHTwoBandHam_def (dRx dIy dIz : ℝ) :
    psHTwoBandHam dRx dIy dIz =
      pauliVec ![(dRx : ℂ), Complex.I * (dIy : ℂ), Complex.I * (dIz : ℂ)] := by rfl

theorem csTwoBandHam_def (dRx dRy dIz : ℝ) :
    csTwoBandHam dRx dRy dIz = pauliVec ![(dRx : ℂ), (dRy : ℂ), Complex.I * (dIz : ℂ)] := by rfl

theorem cpTwoBandHam_def (dIx dIy dRz : ℝ) :
    cpTwoBandHam dIx dIy dRz =
      pauliVec ![Complex.I * (dIx : ℂ), Complex.I * (dIy : ℂ), (dRz : ℂ)] := by rfl

@[simp]
theorem trace_ptTwoBandHam (dRx dIy dRz : ℝ) : (ptTwoBandHam dRx dIy dRz).trace = 0 := by
  rw [ptTwoBandHam_def, trace_pauliVec]

@[simp]
theorem trace_psHTwoBandHam (dRx dIy dIz : ℝ) : (psHTwoBandHam dRx dIy dIz).trace = 0 := by
  rw [psHTwoBandHam_def, trace_pauliVec]

@[simp]
theorem trace_csTwoBandHam (dRx dRy dIz : ℝ) : (csTwoBandHam dRx dRy dIz).trace = 0 := by
  rw [csTwoBandHam_def, trace_pauliVec]

@[simp]
theorem trace_cpTwoBandHam (dIx dIy dRz : ℝ) : (cpTwoBandHam dIx dIy dRz).trace = 0 := by
  rw [cpTwoBandHam_def, trace_pauliVec]

theorem isPTSymmetric_ptTwoBandHam (dRx dIy dRz : ℝ) :
    IsPTSymmetric unitaryOne (ptTwoBandHam dRx dIy dRz) := by
  rw [ptTwoBandHam_def, isPTSymmetric_pauliVec_iff]; simp

theorem isPseudoHermitian_psHTwoBandHam (dRx dIy dIz : ℝ) :
    IsPseudoHermitian unitaryPauliX (psHTwoBandHam dRx dIy dIz) := by
  rw [psHTwoBandHam_def, isPseudoHermitian_pauliVec_iff]; simp

theorem isChiralSymmetric_csTwoBandHam (dRx dRy dIz : ℝ) :
    IsChiralSymmetric unitaryPauliZ (csTwoBandHam dRx dRy dIz) := by
  rw [csTwoBandHam_def, isChiralSymmetric_pauliVec_iff]; simp

theorem isParticleHoleSymmetric_cpTwoBandHam (dIx dIy dRz : ℝ) :
    IsParticleHoleSymmetric unitaryPauliX (cpTwoBandHam dIx dIy dRz) := by
  rw [cpTwoBandHam_def, isParticleHoleSymmetric_pauliVec_iff]; simp

/-- Squared energy of `ptTwoBandHam`: $E^2 = d_{R,x}^2 + d_{R,z}^2 - d_{I,y}^2$. -/
theorem eigenvalueSq_ptTwoBand (dRx dIy dRz : ℝ) :
    eigenvalueSq ![(dRx : ℂ), Complex.I * (dIy : ℂ), (dRz : ℂ)] =
      ((dRx ^ 2 + dRz ^ 2 - dIy ^ 2 : ℝ) : ℂ) := by
  simp only [eigenvalueSq_vec, mul_pow, Complex.I_sq, neg_one_mul]
  push_cast
  ring

/-- Squared energy of `psHTwoBandHam`: $E^2 = d_{R,x}^2 - d_{I,y}^2 - d_{I,z}^2$. -/
theorem eigenvalueSq_psHTwoBand (dRx dIy dIz : ℝ) :
    eigenvalueSq ![(dRx : ℂ), Complex.I * (dIy : ℂ), Complex.I * (dIz : ℂ)] =
      ((dRx ^ 2 - (dIy ^ 2 + dIz ^ 2) : ℝ) : ℂ) := by
  simp only [eigenvalueSq_vec, mul_pow, Complex.I_sq, neg_one_mul]
  push_cast
  ring

/-- Squared energy of `csTwoBandHam`: $E^2 = d_{R,x}^2 + d_{R,y}^2 - d_{I,z}^2$. -/
theorem eigenvalueSq_csTwoBand (dRx dRy dIz : ℝ) :
    eigenvalueSq ![(dRx : ℂ), (dRy : ℂ), Complex.I * (dIz : ℂ)] =
      ((dRx ^ 2 + dRy ^ 2 - dIz ^ 2 : ℝ) : ℂ) := by
  simp only [eigenvalueSq_vec, mul_pow, Complex.I_sq, neg_one_mul]
  push_cast
  ring

/-- Squared energy of `cpTwoBandHam`: $E^2 = d_{R,z}^2 - d_{I,x}^2 - d_{I,y}^2$. -/
theorem eigenvalueSq_cpTwoBand (dIx dIy dRz : ℝ) :
    eigenvalueSq ![Complex.I * (dIx : ℂ), Complex.I * (dIy : ℂ), (dRz : ℂ)] =
      ((dRz ^ 2 - (dIx ^ 2 + dIy ^ 2) : ℝ) : ℂ) := by
  simp only [eigenvalueSq_vec, mul_pow, Complex.I_sq, neg_one_mul]
  push_cast
  ring

theorem hasEigenvalue_ptTwoBandHam_iff (dRx dIy dRz : ℝ) (E : ℂ) :
    Module.End.HasEigenvalue (ptTwoBandHam dRx dIy dRz).toLin' E ↔
      E ^ 2 = ((dRx ^ 2 + dRz ^ 2 - dIy ^ 2 : ℝ) : ℂ) := by
  rw [ptTwoBandHam_def, hasEigenvalue_pauliVec_iff, eigenvalueSq_ptTwoBand]

theorem hasEigenvalue_psHTwoBandHam_iff (dRx dIy dIz : ℝ) (E : ℂ) :
    Module.End.HasEigenvalue (psHTwoBandHam dRx dIy dIz).toLin' E ↔
      E ^ 2 = ((dRx ^ 2 - (dIy ^ 2 + dIz ^ 2) : ℝ) : ℂ) := by
  rw [psHTwoBandHam_def, hasEigenvalue_pauliVec_iff, eigenvalueSq_psHTwoBand]

theorem hasEigenvalue_csTwoBandHam_iff (dRx dRy dIz : ℝ) (E : ℂ) :
    Module.End.HasEigenvalue (csTwoBandHam dRx dRy dIz).toLin' E ↔
      E ^ 2 = ((dRx ^ 2 + dRy ^ 2 - dIz ^ 2 : ℝ) : ℂ) := by
  rw [csTwoBandHam_def, hasEigenvalue_pauliVec_iff, eigenvalueSq_csTwoBand]

theorem hasEigenvalue_cpTwoBandHam_iff (dIx dIy dRz : ℝ) (E : ℂ) :
    Module.End.HasEigenvalue (cpTwoBandHam dIx dIy dRz).toLin' E ↔
      E ^ 2 = ((dRz ^ 2 - (dIx ^ 2 + dIy ^ 2) : ℝ) : ℂ) := by
  rw [cpTwoBandHam_def, hasEigenvalue_pauliVec_iff, eigenvalueSq_cpTwoBand]

private theorem sq_add_sq_eq_sq_and_ne_zero {a b c : ℝ} :
    (a ^ 2 + b ^ 2 = c ^ 2 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)) ↔ a ^ 2 + b ^ 2 = c ^ 2 ∧ c ≠ 0 := by
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, fun hc ↦ ?_⟩
    rw [hc] at h
    norm_num at h
    have ha : a = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b])
    have hb : b = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b])
    rcases hne with h0 | h1 | h2
    · exact h0 ha
    · exact h1 hb
    · exact h2 hc
  · rintro ⟨h, hc⟩
    exact ⟨h, Or.inr (Or.inr hc)⟩

/-- `Eq. (4)` / `Eq. (A9)` (repeated eigenvalue): $d_{R,x}^2 + d_{R,z}^2 = d_{I,y}^2$. -/
theorem hasRepeatedEigenvalue2_ptTwoBandHam_iff (dRx dIy dRz : ℝ) :
    HasRepeatedEigenvalue2 (ptTwoBandHam dRx dIy dRz) ↔ dRx ^ 2 + dRz ^ 2 = dIy ^ 2 := by
  rw [ptTwoBandHam_def, hasRepeatedEigenvalue2_pauliVec_iff, eigenvalueSq_ptTwoBand]
  exact_mod_cast sub_eq_zero

/-- Genuine `EP2` condition for `ptTwoBandHam`: $d_{R,x}^2 + d_{R,z}^2 = d_{I,y}^2$ and
$d_{I,y} \ne 0$. -/
theorem isExceptionalPoint2_ptTwoBandHam_iff (dRx dIy dRz : ℝ) :
    IsExceptionalPoint2 (ptTwoBandHam dRx dIy dRz) ↔
      dRx ^ 2 + dRz ^ 2 = dIy ^ 2 ∧ dIy ≠ 0 := by
  rw [ptTwoBandHam_def, isExceptionalPoint2_pauliVec_iff_eigenvalueSq, eigenvalueSq_ptTwoBand]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    Complex.ofReal_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or, sub_eq_zero]
  simpa [or_comm, or_left_comm] using sq_add_sq_eq_sq_and_ne_zero (a := dRx) (b := dRz) (c := dIy)

/-- `Eq. (A10)` (repeated eigenvalue): $d_{I,y}^2 + d_{I,z}^2 = d_{R,x}^2$. -/
theorem hasRepeatedEigenvalue2_psHTwoBandHam_iff (dRx dIy dIz : ℝ) :
    HasRepeatedEigenvalue2 (psHTwoBandHam dRx dIy dIz) ↔ dIy ^ 2 + dIz ^ 2 = dRx ^ 2 := by
  rw [psHTwoBandHam_def, hasRepeatedEigenvalue2_pauliVec_iff, eigenvalueSq_psHTwoBand]
  norm_cast
  rw [sub_eq_zero, eq_comm]

/-- Genuine `EP2` condition for `psHTwoBandHam`: $d_{I,y}^2 + d_{I,z}^2 = d_{R,x}^2$ and
$d_{R,x} \ne 0$. -/
theorem isExceptionalPoint2_psHTwoBandHam_iff (dRx dIy dIz : ℝ) :
    IsExceptionalPoint2 (psHTwoBandHam dRx dIy dIz) ↔
      dIy ^ 2 + dIz ^ 2 = dRx ^ 2 ∧ dRx ≠ 0 := by
  rw [psHTwoBandHam_def, isExceptionalPoint2_pauliVec_iff_eigenvalueSq, eigenvalueSq_psHTwoBand]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    Complex.ofReal_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or, sub_eq_zero]
  rw [eq_comm]
  simpa [or_comm, or_left_comm] using sq_add_sq_eq_sq_and_ne_zero (a := dIy) (b := dIz) (c := dRx)

/-- `Eq. (A11)` (repeated eigenvalue): $d_{R,x}^2 + d_{R,y}^2 = d_{I,z}^2$. -/
theorem hasRepeatedEigenvalue2_csTwoBandHam_iff (dRx dRy dIz : ℝ) :
    HasRepeatedEigenvalue2 (csTwoBandHam dRx dRy dIz) ↔ dRx ^ 2 + dRy ^ 2 = dIz ^ 2 := by
  rw [csTwoBandHam_def, hasRepeatedEigenvalue2_pauliVec_iff, eigenvalueSq_csTwoBand]
  exact_mod_cast sub_eq_zero

/-- Genuine `EP2` condition for `csTwoBandHam`: $d_{R,x}^2 + d_{R,y}^2 = d_{I,z}^2$ and
$d_{I,z} \ne 0$. -/
theorem isExceptionalPoint2_csTwoBandHam_iff (dRx dRy dIz : ℝ) :
    IsExceptionalPoint2 (csTwoBandHam dRx dRy dIz) ↔
      dRx ^ 2 + dRy ^ 2 = dIz ^ 2 ∧ dIz ≠ 0 := by
  rw [csTwoBandHam_def, isExceptionalPoint2_pauliVec_iff_eigenvalueSq, eigenvalueSq_csTwoBand]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    Complex.ofReal_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or, sub_eq_zero]
  exact sq_add_sq_eq_sq_and_ne_zero

/-- `Eq. (A12)` (repeated eigenvalue): $d_{I,x}^2 + d_{I,y}^2 = d_{R,z}^2$. -/
theorem hasRepeatedEigenvalue2_cpTwoBandHam_iff (dIx dIy dRz : ℝ) :
    HasRepeatedEigenvalue2 (cpTwoBandHam dIx dIy dRz) ↔ dIx ^ 2 + dIy ^ 2 = dRz ^ 2 := by
  rw [cpTwoBandHam_def, hasRepeatedEigenvalue2_pauliVec_iff, eigenvalueSq_cpTwoBand]
  norm_cast
  rw [sub_eq_zero, eq_comm]

/-- Genuine `EP2` condition for `cpTwoBandHam`: $d_{I,x}^2 + d_{I,y}^2 = d_{R,z}^2$ and
$d_{R,z} \ne 0$. -/
theorem isExceptionalPoint2_cpTwoBandHam_iff (dIx dIy dRz : ℝ) :
    IsExceptionalPoint2 (cpTwoBandHam dIx dIy dRz) ↔
      dIx ^ 2 + dIy ^ 2 = dRz ^ 2 ∧ dRz ≠ 0 := by
  rw [cpTwoBandHam_def, isExceptionalPoint2_pauliVec_iff_eigenvalueSq, eigenvalueSq_cpTwoBand]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    Complex.ofReal_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or, sub_eq_zero]
  rw [eq_comm]
  exact sq_add_sq_eq_sq_and_ne_zero

/-- Every $\mathcal{PT}$-symmetric traceless $2 \times 2$ Hamiltonian is of the form
`ptTwoBandHam`. -/
theorem exists_ptTwoBandHam_of_isPTSymmetric {H : Matrix (Fin 2) (Fin 2) ℂ} (htr : H.trace = 0)
    (hsym : IsPTSymmetric unitaryOne H) :
    ∃ dRx dIy dRz : ℝ, H = ptTwoBandHam dRx dIy dRz := by
  obtain ⟨d, rfl⟩ := exists_pauliVec_of_trace_eq_zero htr
  obtain ⟨h0, h1, h2⟩ := (isPTSymmetric_pauliVec_iff d).mp hsym
  refine ⟨(d 0).re, (d 1).im, (d 2).re, ?_⟩
  rw [ptTwoBandHam_def]
  congr 1; ext k; fin_cases k <;> simp [Complex.ext_iff, h0, h1, h2]

/-- Every pseudo-Hermitian ($U_{\mathrm{psH}} = \sigma^x$) traceless $2 \times 2$ Hamiltonian
is of the form `psHTwoBandHam`. -/
theorem exists_psHTwoBandHam_of_isPseudoHermitian {H : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : H.trace = 0) (hsym : IsPseudoHermitian unitaryPauliX H) :
    ∃ dRx dIy dIz : ℝ, H = psHTwoBandHam dRx dIy dIz := by
  obtain ⟨d, rfl⟩ := exists_pauliVec_of_trace_eq_zero htr
  obtain ⟨h0, h1, h2⟩ := (isPseudoHermitian_pauliVec_iff d).mp hsym
  refine ⟨(d 0).re, (d 1).im, (d 2).im, ?_⟩
  rw [psHTwoBandHam_def]
  congr 1; ext k; fin_cases k <;> simp [Complex.ext_iff, h0, h1, h2]

/-- Every chirally symmetric ($U_{\mathrm{CS}} = \sigma^z$) traceless $2 \times 2$ Hamiltonian
is of the form `csTwoBandHam`. -/
theorem exists_csTwoBandHam_of_isChiralSymmetric {H : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : H.trace = 0) (hsym : IsChiralSymmetric unitaryPauliZ H) :
    ∃ dRx dRy dIz : ℝ, H = csTwoBandHam dRx dRy dIz := by
  obtain ⟨d, rfl⟩ := exists_pauliVec_of_trace_eq_zero htr
  obtain ⟨h0, h1, h2⟩ := (isChiralSymmetric_pauliVec_iff d).mp hsym
  refine ⟨(d 0).re, (d 1).re, (d 2).im, ?_⟩
  rw [csTwoBandHam_def]
  congr 1; ext k; fin_cases k <;> simp [Complex.ext_iff, h0, h1, h2]

/-- Every particle-hole symmetric ($U_{\mathcal{CP}} = \sigma^x$) traceless $2 \times 2$
Hamiltonian is of the form `cpTwoBandHam`. -/
theorem exists_cpTwoBandHam_of_isParticleHoleSymmetric {H : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : H.trace = 0) (hsym : IsParticleHoleSymmetric unitaryPauliX H) :
    ∃ dIx dIy dRz : ℝ, H = cpTwoBandHam dIx dIy dRz := by
  obtain ⟨d, rfl⟩ := exists_pauliVec_of_trace_eq_zero htr
  obtain ⟨h0, h1, h2⟩ := (isParticleHoleSymmetric_pauliVec_iff d).mp hsym
  refine ⟨(d 0).im, (d 1).im, (d 2).re, ?_⟩
  rw [cpTwoBandHam_def]
  congr 1; ext k; fin_cases k <;> simp [Complex.ext_iff, h0, h1, h2]

/-! ### 5. 2D Multibrot and Newton Fractal Models & Fermi Surface Exchange -/

/-- 2D $\mathcal{PT}$-symmetric Multibrot fractal Hamiltonian (`Eq. (5)` & `Eq. (A13)`):
$\mathcal{H}_{\mathcal{PT}} = \mathrm{Re}[F_n(c, d)]\sigma^x + \mathrm{Im}[F_n(c, d)]\sigma^z +
i r \sigma^y$. -/
def ptFractalHam2D (d n : ℕ) (r : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ptTwoBandHam (multibrotIter d n c).re r (multibrotIter d n c).im

/-- 2D pseudo-Hermitian Multibrot fractal Hamiltonian (`Eq. (A14)`):
$\mathcal{H}_{\mathrm{psH}} = i \mathrm{Re}[F_n(c, d)]\sigma^y + i \mathrm{Im}[F_n(c, d)]\sigma^z +
r \sigma^x$. -/
def psHFractalHam2D (d n : ℕ) (r : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  psHTwoBandHam r (multibrotIter d n c).re (multibrotIter d n c).im

/-- 2D chirally symmetric Multibrot fractal Hamiltonian (`Eq. (A15)`):
$\mathcal{H}_{\mathrm{CS}} = \mathrm{Re}[F_n(c, d)]\sigma^x + \mathrm{Im}[F_n(c, d)]\sigma^y +
i r \sigma^z$. -/
def csFractalHam2D (d n : ℕ) (r : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  csTwoBandHam (multibrotIter d n c).re (multibrotIter d n c).im r

/-- 2D particle-hole symmetric Multibrot fractal Hamiltonian (`Eq. (A16)`):
$\mathcal{H}_{\mathcal{CP}} = i \mathrm{Re}[F_n(c, d)]\sigma^x + i \mathrm{Im}[F_n(c, d)]\sigma^y
+ r \sigma^z$. -/
def cpFractalHam2D (d n : ℕ) (r : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cpTwoBandHam (multibrotIter d n c).re (multibrotIter d n c).im r

/-- 2D $\mathcal{PT}$-symmetric damped Newton fractal Hamiltonian (Section 5, `Fig. 4`):
substituting `newtonIter p a n z` into `Eq. (5)`. -/
noncomputable def ptNewtonHam2D (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ptTwoBandHam (newtonIter p a n z).re r (newtonIter p a n z).im

theorem ptFractalHam2D_def (d n : ℕ) (r : ℝ) (c : ℂ) :
    ptFractalHam2D d n r c =
      ptTwoBandHam (multibrotIter d n c).re r (multibrotIter d n c).im := by rfl

theorem psHFractalHam2D_def (d n : ℕ) (r : ℝ) (c : ℂ) :
    psHFractalHam2D d n r c =
      psHTwoBandHam r (multibrotIter d n c).re (multibrotIter d n c).im := by rfl

theorem csFractalHam2D_def (d n : ℕ) (r : ℝ) (c : ℂ) :
    csFractalHam2D d n r c =
      csTwoBandHam (multibrotIter d n c).re (multibrotIter d n c).im r := by rfl

theorem cpFractalHam2D_def (d n : ℕ) (r : ℝ) (c : ℂ) :
    cpFractalHam2D d n r c =
      cpTwoBandHam (multibrotIter d n c).re (multibrotIter d n c).im r := by rfl

theorem ptNewtonHam2D_def (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :
    ptNewtonHam2D p a n r z =
      ptTwoBandHam (newtonIter p a n z).re r (newtonIter p a n z).im := by rfl

theorem isPTSymmetric_ptFractalHam2D (d n : ℕ) (r : ℝ) (c : ℂ) :
    IsPTSymmetric unitaryOne (ptFractalHam2D d n r c) := by
  rw [ptFractalHam2D_def]; exact isPTSymmetric_ptTwoBandHam _ _ _

theorem isPseudoHermitian_psHFractalHam2D (d n : ℕ) (r : ℝ) (c : ℂ) :
    IsPseudoHermitian unitaryPauliX (psHFractalHam2D d n r c) := by
  rw [psHFractalHam2D_def]; exact isPseudoHermitian_psHTwoBandHam _ _ _

theorem isChiralSymmetric_csFractalHam2D (d n : ℕ) (r : ℝ) (c : ℂ) :
    IsChiralSymmetric unitaryPauliZ (csFractalHam2D d n r c) := by
  rw [csFractalHam2D_def]; exact isChiralSymmetric_csTwoBandHam _ _ _

theorem isParticleHoleSymmetric_cpFractalHam2D (d n : ℕ) (r : ℝ) (c : ℂ) :
    IsParticleHoleSymmetric unitaryPauliX (cpFractalHam2D d n r c) := by
  rw [cpFractalHam2D_def]; exact isParticleHoleSymmetric_cpTwoBandHam _ _ _

theorem isPTSymmetric_ptNewtonHam2D (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :
    IsPTSymmetric unitaryOne (ptNewtonHam2D p a n r z) := by
  rw [ptNewtonHam2D_def]; exact isPTSymmetric_ptTwoBandHam _ _ _

/-- For $r \ne 0$, the `EP2` locus of `ptFractalHam2D` is `multibrotLemniscate d n r`. -/
theorem isExceptionalPoint2_ptFractalHam2D_iff (d n : ℕ) {r : ℝ} (hr : r ≠ 0) (c : ℂ) :
    IsExceptionalPoint2 (ptFractalHam2D d n r c) ↔ c ∈ multibrotLemniscate d n r := by
  rw [ptFractalHam2D_def, isExceptionalPoint2_ptTwoBandHam_iff, mem_multibrotLemniscate_iff]
  simp [hr]

/-- For $r \ne 0$, the `EP2` locus of `psHFractalHam2D` is `multibrotLemniscate d n r`. -/
theorem isExceptionalPoint2_psHFractalHam2D_iff (d n : ℕ) {r : ℝ} (hr : r ≠ 0) (c : ℂ) :
    IsExceptionalPoint2 (psHFractalHam2D d n r c) ↔ c ∈ multibrotLemniscate d n r := by
  rw [psHFractalHam2D_def, isExceptionalPoint2_psHTwoBandHam_iff, mem_multibrotLemniscate_iff]
  simp [hr]

/-- For $r \ne 0$, the `EP2` locus of `csFractalHam2D` is `multibrotLemniscate d n r`. -/
theorem isExceptionalPoint2_csFractalHam2D_iff (d n : ℕ) {r : ℝ} (hr : r ≠ 0) (c : ℂ) :
    IsExceptionalPoint2 (csFractalHam2D d n r c) ↔ c ∈ multibrotLemniscate d n r := by
  rw [csFractalHam2D_def, isExceptionalPoint2_csTwoBandHam_iff, mem_multibrotLemniscate_iff]
  simp [hr]

/-- For $r \ne 0$, the `EP2` locus of `cpFractalHam2D` is `multibrotLemniscate d n r`. -/
theorem isExceptionalPoint2_cpFractalHam2D_iff (d n : ℕ) {r : ℝ} (hr : r ≠ 0) (c : ℂ) :
    IsExceptionalPoint2 (cpFractalHam2D d n r c) ↔ c ∈ multibrotLemniscate d n r := by
  rw [cpFractalHam2D_def, isExceptionalPoint2_cpTwoBandHam_iff, mem_multibrotLemniscate_iff]
  simp [hr]

/-- For $r \ne 0$ and $z$ in the regular Newton domain `IsNewtonDomain p a n z`, the `EP2` locus
of `ptNewtonHam2D` is `newtonLemniscate p a n r`. -/
theorem isExceptionalPoint2_ptNewtonHam2D_iff (p : Polynomial ℂ) (a : ℂ) (n : ℕ) {r : ℝ}
    (hr : r ≠ 0) (z : ℂ) (hz : IsNewtonDomain p a n z) :
    IsExceptionalPoint2 (ptNewtonHam2D p a n r z) ↔ z ∈ newtonLemniscate p a n r := by
  rw [ptNewtonHam2D_def, isExceptionalPoint2_ptTwoBandHam_iff, mem_newtonLemniscate_iff]
  simp [hr, hz]

/-- For $r = 0$, `ptFractalHam2D` has no `EP2`s: every zero of $E^2$ is a nondefective `ONP`. -/
theorem not_isExceptionalPoint2_ptFractalHam2D_zero (d n : ℕ) (c : ℂ) :
    ¬ IsExceptionalPoint2 (ptFractalHam2D d n 0 c) := by
  rw [ptFractalHam2D_def, isExceptionalPoint2_ptTwoBandHam_iff]
  simp

/-- Squared-energy formula for `ptFractalHam2D`: $E^2 = |F_n(c, d)|^2 - r^2$. -/
theorem hasEigenvalue_ptFractalHam2D_iff (d n : ℕ) (r : ℝ) (c E : ℂ) :
    Module.End.HasEigenvalue (ptFractalHam2D d n r c).toLin' E ↔
      E ^ 2 =
        (((multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 - r ^ 2 : ℝ) : ℂ) := by
  rw [ptFractalHam2D_def, hasEigenvalue_ptTwoBandHam_iff]

/-- Squared-energy formula for `csFractalHam2D`: $E^2 = |F_n(c, d)|^2 - r^2$. -/
theorem hasEigenvalue_csFractalHam2D_iff (d n : ℕ) (r : ℝ) (c E : ℂ) :
    Module.End.HasEigenvalue (csFractalHam2D d n r c).toLin' E ↔
      E ^ 2 =
        (((multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 - r ^ 2 : ℝ) : ℂ) := by
  rw [csFractalHam2D_def, hasEigenvalue_csTwoBandHam_iff]

/-- Squared-energy formula for `psHFractalHam2D`: $E^2 = r^2 - |F_n(c, d)|^2$. -/
theorem hasEigenvalue_psHFractalHam2D_iff (d n : ℕ) (r : ℝ) (c E : ℂ) :
    Module.End.HasEigenvalue (psHFractalHam2D d n r c).toLin' E ↔
      E ^ 2 =
        ((r ^ 2 - ((multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2) : ℝ) : ℂ) := by
  rw [psHFractalHam2D_def, hasEigenvalue_psHTwoBandHam_iff]

/-- Squared-energy formula for `cpFractalHam2D`: $E^2 = r^2 - |F_n(c, d)|^2$. -/
theorem hasEigenvalue_cpFractalHam2D_iff (d n : ℕ) (r : ℝ) (c E : ℂ) :
    Module.End.HasEigenvalue (cpFractalHam2D d n r c).toLin' E ↔
      E ^ 2 =
        ((r ^ 2 - ((multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2) : ℝ) : ℂ) := by
  rw [cpFractalHam2D_def, hasEigenvalue_cpTwoBandHam_iff]

/-- For `ptFractalHam2D`, the Fermi surface ($\mathrm{Re}(E) = 0, E \ne 0$) is
`multibrotInterior d n r`. -/
theorem fermiSurface_ptFractalHam2D_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    (∃ E : ℂ, Module.End.HasEigenvalue (ptFractalHam2D d n r c).toLin' E ∧
        E ≠ 0 ∧ E.re = 0) ↔
      c ∈ multibrotInterior d n r := by
  simp_rw [hasEigenvalue_ptFractalHam2D_iff, exists_sq_eq_and_ne_zero_and_re_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, mem_multibrotInterior_iff,
    sub_lt_zero]

/-- For `ptFractalHam2D`, the imaginary Fermi surface ($\mathrm{Im}(E) = 0, E \ne 0$) is
`multibrotExterior d n r`. -/
theorem imagFermiSurface_ptFractalHam2D_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    (∃ E : ℂ, Module.End.HasEigenvalue (ptFractalHam2D d n r c).toLin' E ∧
        E ≠ 0 ∧ E.im = 0) ↔
      c ∈ multibrotExterior d n r := by
  simp_rw [hasEigenvalue_ptFractalHam2D_iff, exists_sq_eq_and_ne_zero_and_im_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, mem_multibrotExterior_iff, sub_pos]

/-- For `csFractalHam2D`, the Fermi surface ($\mathrm{Re}(E) = 0, E \ne 0$) is
`multibrotInterior d n r`. -/
theorem fermiSurface_csFractalHam2D_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    (∃ E : ℂ, Module.End.HasEigenvalue (csFractalHam2D d n r c).toLin' E ∧
        E ≠ 0 ∧ E.re = 0) ↔
      c ∈ multibrotInterior d n r := by
  simp_rw [hasEigenvalue_csFractalHam2D_iff, exists_sq_eq_and_ne_zero_and_re_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, mem_multibrotInterior_iff,
    sub_lt_zero]

/-- For `csFractalHam2D`, the imaginary Fermi surface ($\mathrm{Im}(E) = 0, E \ne 0$) is
`multibrotExterior d n r`. -/
theorem imagFermiSurface_csFractalHam2D_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    (∃ E : ℂ, Module.End.HasEigenvalue (csFractalHam2D d n r c).toLin' E ∧
        E ≠ 0 ∧ E.im = 0) ↔
      c ∈ multibrotExterior d n r := by
  simp_rw [hasEigenvalue_csFractalHam2D_iff, exists_sq_eq_and_ne_zero_and_im_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, mem_multibrotExterior_iff, sub_pos]

/-- For `psHFractalHam2D`, the Fermi surface ($\mathrm{Re}(E) = 0, E \ne 0$) is exchanged to
`multibrotExterior d n r` (`Appendix A.1`, lines 500–508). -/
theorem fermiSurface_psHFractalHam2D_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    (∃ E : ℂ, Module.End.HasEigenvalue (psHFractalHam2D d n r c).toLin' E ∧
        E ≠ 0 ∧ E.re = 0) ↔
      c ∈ multibrotExterior d n r := by
  simp_rw [hasEigenvalue_psHFractalHam2D_iff, exists_sq_eq_and_ne_zero_and_re_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, mem_multibrotExterior_iff,
    sub_lt_zero]

/-- For `psHFractalHam2D`, the imaginary Fermi surface ($\mathrm{Im}(E) = 0, E \ne 0$) is exchanged
to `multibrotInterior d n r`. -/
theorem imagFermiSurface_psHFractalHam2D_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    (∃ E : ℂ, Module.End.HasEigenvalue (psHFractalHam2D d n r c).toLin' E ∧
        E ≠ 0 ∧ E.im = 0) ↔
      c ∈ multibrotInterior d n r := by
  simp_rw [hasEigenvalue_psHFractalHam2D_iff, exists_sq_eq_and_ne_zero_and_im_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, mem_multibrotInterior_iff, sub_pos]

/-- For `cpFractalHam2D`, the Fermi surface ($\mathrm{Re}(E) = 0, E \ne 0$) is exchanged to
`multibrotExterior d n r` (`Appendix A.1`, lines 500–508). -/
theorem fermiSurface_cpFractalHam2D_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    (∃ E : ℂ, Module.End.HasEigenvalue (cpFractalHam2D d n r c).toLin' E ∧
        E ≠ 0 ∧ E.re = 0) ↔
      c ∈ multibrotExterior d n r := by
  simp_rw [hasEigenvalue_cpFractalHam2D_iff, exists_sq_eq_and_ne_zero_and_re_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, mem_multibrotExterior_iff,
    sub_lt_zero]

/-- For `cpFractalHam2D`, the imaginary Fermi surface ($\mathrm{Im}(E) = 0, E \ne 0$) is exchanged
to `multibrotInterior d n r`. -/
theorem imagFermiSurface_cpFractalHam2D_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    (∃ E : ℂ, Module.End.HasEigenvalue (cpFractalHam2D d n r c).toLin' E ∧
        E ≠ 0 ∧ E.im = 0) ↔
      c ∈ multibrotInterior d n r := by
  simp_rw [hasEigenvalue_cpFractalHam2D_iff, exists_sq_eq_and_ne_zero_and_im_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, mem_multibrotInterior_iff, sub_pos]

/-- For `ptNewtonHam2D` on the regular Newton domain `IsNewtonDomain p a n z`, the Fermi surface
($\mathrm{Re}(E) = 0, E \ne 0$) is the interior $|z_n|^2 < r^2$ of the Newton lemniscate. -/
theorem fermiSurface_ptNewtonHam2D_iff (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) (z : ℂ)
    (_hz : IsNewtonDomain p a n z) :
    (∃ E : ℂ, Module.End.HasEigenvalue (ptNewtonHam2D p a n r z).toLin' E ∧
        E ≠ 0 ∧ E.re = 0) ↔
      (newtonIter p a n z).re ^ 2 + (newtonIter p a n z).im ^ 2 < r ^ 2 := by
  rw [ptNewtonHam2D_def]
  simp_rw [hasEigenvalue_ptTwoBandHam_iff, exists_sq_eq_and_ne_zero_and_re_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, sub_lt_zero]

/-- For `ptNewtonHam2D` on the regular Newton domain `IsNewtonDomain p a n z`, the imaginary
Fermi surface ($\mathrm{Im}(E) = 0, E \ne 0$) is the exterior $|z_n|^2 > r^2$ of the Newton
lemniscate. -/
theorem imagFermiSurface_ptNewtonHam2D_iff (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) (z : ℂ)
    (_hz : IsNewtonDomain p a n z) :
    (∃ E : ℂ, Module.End.HasEigenvalue (ptNewtonHam2D p a n r z).toLin' E ∧
        E ≠ 0 ∧ E.im = 0) ↔
      r ^ 2 < (newtonIter p a n z).re ^ 2 + (newtonIter p a n z).im ^ 2 := by
  rw [ptNewtonHam2D_def]
  simp_rw [hasEigenvalue_ptTwoBandHam_iff, exists_sq_eq_and_ne_zero_and_im_eq_zero_iff]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, sub_pos]

/-- $|d - 1|$-fold discrete rotational invariance of the `EP2` locus of `ptFractalHam2D`
for $d \ge 2$ and $r \ne 0$. -/
theorem isExceptionalPoint2_ptFractalHam2D_mul_rootOfUnity {d : ℕ} (hd : 2 ≤ d) {ζ : ℂ}
    (hζ : ζ ^ (d - 1) = 1) (n : ℕ) {r : ℝ} (hr : r ≠ 0) (c : ℂ) :
    IsExceptionalPoint2 (ptFractalHam2D d n r (ζ * c)) ↔
      IsExceptionalPoint2 (ptFractalHam2D d n r c) := by
  simp only [isExceptionalPoint2_ptFractalHam2D_iff d n hr,
    mem_multibrotLemniscate_mul_rootOfUnity hd hζ]

/-- Non-vacuity and domain-regularity witness for `Fig. 4(a)` ($p(z) = z^3 - 1$, $a = 1$,
$n = 5$, $r = 2$): there exists $z$ with $p'(z_k) \ne 0$ at every step where
`ptNewtonHam2D` hosts a genuine defective `EP2`. -/
theorem exists_ptNewtonHam2D_ep2_fig4_a :
    ∃ z : ℂ, IsNewtonDomain (Polynomial.X ^ 3 - 1) 1 5 z ∧
      IsExceptionalPoint2 (ptNewtonHam2D (Polynomial.X ^ 3 - 1) 1 5 2 z) := by
  rcases exists_newtonLemniscate_fig4_a with ⟨z, hdom, hmem⟩
  exact ⟨z, hdom, (isExceptionalPoint2_ptNewtonHam2D_iff _ _ _ (by norm_num) z hdom).mpr hmem⟩

/-- Non-vacuity and domain-regularity witness for `Fig. 4(b)` ($p(z) = z^3 - 1$, $a = -1/2$,
$n = 5$, $r = 2$): there exists $z$ with $p'(z_k) \ne 0$ at every step where
`ptNewtonHam2D` hosts a genuine defective `EP2`. -/
theorem exists_ptNewtonHam2D_ep2_fig4_b :
    ∃ z : ℂ, IsNewtonDomain (Polynomial.X ^ 3 - 1) (-(1 / 2 : ℂ)) 5 z ∧
      IsExceptionalPoint2 (ptNewtonHam2D (Polynomial.X ^ 3 - 1) (-(1 / 2 : ℂ)) 5 2 z) := by
  rcases exists_newtonLemniscate_fig4_b with ⟨z, hdom, hmem⟩
  exact ⟨z, hdom, (isExceptionalPoint2_ptNewtonHam2D_iff _ _ _ (by norm_num) z hdom).mpr hmem⟩

/-- At $z = 1$, for any $a \in \mathbb{C}$, `IsNewtonDomain (X^3 - 1) a 5 1` holds and
$z = 1$ lies inside the Fermi surface of `ptNewtonHam2D (X^3 - 1) a 5 2`. -/
theorem fermiSurface_ptNewtonHam2D_fig4_one (a : ℂ) (n : ℕ) :
    IsNewtonDomain (Polynomial.X ^ 3 - 1) a n 1 ∧
      ∃ E : ℂ, Module.End.HasEigenvalue
        (ptNewtonHam2D (Polynomial.X ^ 3 - 1) a n 2 1).toLin' E ∧ E ≠ 0 ∧ E.re = 0 := by
  rcases newtonIter_cubic_one a n with ⟨hfix, hdom⟩
  refine ⟨hdom, (fermiSurface_ptNewtonHam2D_iff _ a n 2 1 hdom).mpr ?_⟩
  rw [hfix]; norm_num

end Papers.arxiv_2304_09188
