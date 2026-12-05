module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, "An Accelerated Lyapunov
   Function for Polyak's Heavy-Ball on Convex Quadratics", arXiv:2301.05799 (v1),
   https://arxiv.org/abs/2301.05799. Original paper copyright (c) 2023 Antonio Orvieto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Convex Quadratic Objectives, Spectral Step-Size Bounds, and Momentum Algorithms

Foundational matrix-analytic, convex-quadratic, and discrete-time algorithm definitions for Antonio
Orvieto, *An Accelerated Lyapunov Function for Polyak's Heavy-Ball on Convex Quadratics*
(`arXiv:2301.05799v1`), formalized under standard Lean axioms inside
`Papers.arxiv_2301_05799` using the canonical `Matrix.IsHermitian.maxEigenvalue` carrier.

## Main declarations

* **Spectral step-size bounds and block Schur complements**:
  `isGreatest_spectrum_maxEigenvalue`, `maxEigenvalue_nonneg`, `posSemidef_quadPoly_iff`,
  `posSemidef_sub_sq_iff_eigenvalues`, `posSemidef_sub_sq_of_mul_maxEigenvalue_le`,
  `posSemidef_sub_sq_of_le_div_maxEigenvalue`, `posSemidef_sub_sq_iff_mul_maxEigenvalue_le`,
  `posSemidef_scaled_sub_sq_iff_eigenvalues`, `posSemidef_scaled_sub_sq_of_mul_maxEigenvalue_le`,
  `posSemidef_fromBlocks_neg_half_smul_iff`, `fromBlocks_tilde_schur_eq`,
  `posSemidef_fromBlocks_tilde_iff`.
* **Convex quadratic objectives**:
  `quadObj` (`_def`, `_apply`, `_self`), `fStar_le_quadObj_of_posSemidef`,
  `isMinOn_quadObj_of_posSemidef`, `hasFDerivAt_quadObj`, `hasGradientAt_quadObj`,
  `differentiable_quadObj`, `gradient_quadObj`, `convexOn_quadObj`, `hasLipschitzGrad_quadObj`,
  `hasLipschitzGrad_maxEigenvalue_quadObj`.
* **Discrete momentum optimization algorithms**:
  `agdMomentum` (`_def`, `_apply`), `polyakConstMomentum` (`_def`, `_apply`),
  `velocitySeq` (`_def`, `_apply`, `smul_velocitySeq_eq`), `IsAGDTraj`, `IsPolyakHBTraj`,
  `IsHBrTraj`, `IsHB2Traj`, `isHB2Traj_iff_isHBrTraj`, `IsAGDrTraj` (each with `_def`/`_iff`),
  `hbIterates` (`_neg_one`, `_zero`, `_succ`, `isHBrTraj_hbIterates`, `eq_hbIterates_of_isHBrTraj`),
  `agdrIterates` (`_neg_one`, `_zero`, `_succ`, `isAGDrTraj_agdrIterates`),
  `exists_isPolyakHBTraj`, `isAGDTraj_of_isAGDrTraj_three`, `exists_isAGDTraj`.

## Source correspondence

From `main.tex`:
* Sec. 1 (`lines 55–101`): `\tag{\texttt{AGD}}` (`agdMomentum`, `IsAGDTraj`, `exists_isAGDTraj`),
  `\tag{\texttt{HB}}` (`polyakConstMomentum`, `IsPolyakHBTraj`, `exists_isPolyakHBTraj`).
* Sec. 2 (`lines 165–170`) & Sec. 2.2 (`\label{sec:quadratic_invariants_disc}`, `lines 224–318`):
  `quadObj` calculus/smoothness; `\tag{\texttt{HB}$2$}` (`IsHB2Traj`,
  `isHB2Traj_iff_isHBrTraj`), `velocitySeq`, `\label{eq:B_matrix}` (`posSemidef_fromBlocks_*`,
  `posSemidef_sub_sq_*`).
* Sec. 3 (`\label{sec:gener_quadratic}`, `lines 321–513`): `\tag{\texttt{HB}$r$}` &
  `\tag{\texttt{AGD}$r$}` (`IsHBrTraj`, `IsAGDrTraj`, `hbIterates`, `agdrIterates`,
  `isAGDTraj_of_isAGDrTraj_three`); scaled Schur complement $\tilde{P}$ and $\tilde{B}(c)$
  (`fromBlocks_tilde_schur_eq`, `posSemidef_fromBlocks_tilde_iff`, `posSemidef_scaled_sub_sq_*`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05799

open Matrix
open scoped InnerProductSpace

section SpectralBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `hA.maxEigenvalue` is the greatest element of `spectrum ℝ A`. -/
theorem isGreatest_spectrum_maxEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : IsGreatest (spectrum ℝ A) hA.maxEigenvalue := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact hA.isGreatest_range_eigenvalues_maxEigenvalue

/-- The largest eigenvalue of a positive semidefinite real matrix is nonnegative. -/
theorem maxEigenvalue_nonneg [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ hA.1.maxEigenvalue := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hA.eigenvalues_nonneg i).trans (hA.1.eigenvalues_le_maxEigenvalue i)

/-- Spectral characterization of positive semidefiniteness for quadratic matrix polynomials
`a • 1 + b • A + c • A ^ 2` of a real Hermitian matrix `A`. -/
theorem posSemidef_quadPoly_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a b c : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • A + c • (A ^ 2)).PosSemidef ↔
      ∀ i : ι, 0 ≤ a + b * hA.eigenvalues i + c * hA.eigenvalues i ^ 2 := by
  let U := hA.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hspec : A = φ (diagonal hA.eigenvalues) := by simpa [φ, U] using hA.spectral_theorem
  have hpoly : a • (1 : Matrix ι ι ℝ) + b • A + c • (A ^ 2) =
      φ (diagonal fun i ↦ a + b * hA.eigenvalues i + c * hA.eigenvalues i ^ 2) := by
    have hdiag : a • (1 : Matrix ι ι ℝ) + b • diagonal hA.eigenvalues +
        c • (diagonal hA.eigenvalues) ^ 2 =
        diagonal fun i ↦ a + b * hA.eigenvalues i + c * hA.eigenvalues i ^ 2 := by
      ext i j
      by_cases hij : i = j <;> simp [diagonal_pow, hij]
    rw [← hdiag, map_add, map_add, map_smul, map_smul, map_smul, map_one, map_pow, ← hspec]
  rw [hpoly, Unitary.conjStarAlgAut_apply]
  simpa using (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := U))).trans posSemidef_diagonal_iff

/-- Eigenvalue characterization of `(A - (h ^ 2 / 4) • A ^ 2).PosSemidef` for a positive
semidefinite matrix `A`. -/
theorem posSemidef_sub_sq_iff_eigenvalues {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (h : ℝ) :
    (A - (h ^ 2 / 4) • A ^ 2).PosSemidef ↔
      ∀ i : ι, hA.1.eigenvalues i = 0 ∨ h ^ 2 * hA.1.eigenvalues i ≤ 4 := by
  have heq : A - (h ^ 2 / 4) • A ^ 2 =
      (0 : ℝ) • (1 : Matrix ι ι ℝ) + (1 : ℝ) • A + (-(h ^ 2 / 4)) • A ^ 2 := by
    simp [sub_eq_add_neg, neg_smul]
  rw [heq, posSemidef_quadPoly_iff hA.1]
  refine forall_congr' fun i ↦ ?_
  have hnonneg : 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg i
  have hcalc : 0 + 1 * hA.1.eigenvalues i + -(h ^ 2 / 4) * hA.1.eigenvalues i ^ 2 =
      hA.1.eigenvalues i * (4 - h ^ 2 * hA.1.eigenvalues i) / 4 := by ring
  rw [hcalc]
  rcases hnonneg.eq_or_lt with h0 | hpos
  · simp [← h0]
  · constructor
    · intro hle
      right
      have hsub := nonneg_of_mul_nonneg_right (by linarith :
        0 ≤ hA.1.eigenvalues i * (4 - h ^ 2 * hA.1.eigenvalues i)) hpos
      linarith
    · rintro (h0 | hle)
      · exact absurd h0 hpos.ne'
      · exact div_nonneg (mul_nonneg hpos.le (sub_nonneg.2 hle)) (by norm_num)

/-- Step-size condition `h ^ 2 * hA.1.maxEigenvalue ≤ 4` implies
`(A - (h ^ 2 / 4) • A ^ 2).PosSemidef`. -/
theorem posSemidef_sub_sq_of_mul_maxEigenvalue_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {h : ℝ} (hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4) :
    (A - (h ^ 2 / 4) • A ^ 2).PosSemidef := by
  rw [posSemidef_sub_sq_iff_eigenvalues hA]
  exact fun i ↦ Or.inr
    ((mul_le_mul_of_nonneg_left (hA.1.eigenvalues_le_maxEigenvalue i) (sq_nonneg h)).trans hstep)

/-- Step-size condition `h ^ 2 ≤ 4 / hA.1.maxEigenvalue` (for `0 < hA.1.maxEigenvalue`) implies
`(A - (h ^ 2 / 4) • A ^ 2).PosSemidef`. -/
theorem posSemidef_sub_sq_of_le_div_maxEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hpos : 0 < hA.1.maxEigenvalue) {h : ℝ}
    (hstep : h ^ 2 ≤ 4 / hA.1.maxEigenvalue) :
    (A - (h ^ 2 / 4) • A ^ 2).PosSemidef :=
  posSemidef_sub_sq_of_mul_maxEigenvalue_le hA ((le_div_iff₀ hpos).1 hstep)

/-- Exact equivalence `(A - (h ^ 2 / 4) • A ^ 2).PosSemidef ↔ h ^ 2 * hA.1.maxEigenvalue ≤ 4`
for any positive semidefinite real matrix `A` on a nonempty finite index type. -/
theorem posSemidef_sub_sq_iff_mul_maxEigenvalue_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (h : ℝ) :
    (A - (h ^ 2 / 4) • A ^ 2).PosSemidef ↔ h ^ 2 * hA.1.maxEigenvalue ≤ 4 := by
  refine ⟨fun hpsd ↦ ?_, posSemidef_sub_sq_of_mul_maxEigenvalue_le hA⟩
  rcases (maxEigenvalue_nonneg hA).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    norm_num
  · rw [posSemidef_sub_sq_iff_eigenvalues hA] at hpsd
    obtain ⟨i, hi⟩ := hA.1.isGreatest_range_eigenvalues_maxEigenvalue.1
    rcases hpsd i with hi0 | hle
    · exact absurd (hi.symm.trans hi0) hpos.ne'
    · rwa [hi] at hle

/-- Eigenvalue characterization of positive semidefiniteness for
`h ^ 2 • A * ((1 - c) • 1 - (h ^ 2 / 4) • A)`. -/
theorem posSemidef_scaled_sub_sq_iff_eigenvalues {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (c h : ℝ) :
    (h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A)).PosSemidef ↔
      ∀ i : ι, h = 0 ∨ hA.1.eigenvalues i = 0 ∨ h ^ 2 * hA.1.eigenvalues i ≤ 4 * (1 - c) := by
  have heq : h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A) =
      (0 : ℝ) • (1 : Matrix ι ι ℝ) + (h ^ 2 * (1 - c)) • A + (-(h ^ 4 / 4)) • A ^ 2 := by
    rw [smul_mul_assoc, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, ← sq, smul_sub,
      smul_smul, smul_smul, zero_smul, zero_add, sub_eq_add_neg, neg_smul,
      show h ^ 2 * (h ^ 2 / 4) = h ^ 4 / 4 by ring]
  rw [heq, posSemidef_quadPoly_iff hA.1]
  refine forall_congr' fun i ↦ ?_
  have hnonneg : 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg i
  have hcalc : 0 + h ^ 2 * (1 - c) * hA.1.eigenvalues i +
      -(h ^ 4 / 4) * hA.1.eigenvalues i ^ 2 =
      h ^ 2 * hA.1.eigenvalues i * (4 * (1 - c) - h ^ 2 * hA.1.eigenvalues i) / 4 := by ring
  rw [hcalc]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · rcases hnonneg.eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hprod_pos : 0 < h ^ 2 * hA.1.eigenvalues i := mul_pos (sq_pos_of_ne_zero hh) hpos
      constructor
      · intro hle
        right; right
        have hsub := nonneg_of_mul_nonneg_right (by linarith :
          0 ≤ h ^ 2 * hA.1.eigenvalues i * (4 * (1 - c) - h ^ 2 * hA.1.eigenvalues i)) hprod_pos
        linarith
      · rintro (hh0 | h0 | hle)
        · exact absurd hh0 hh
        · exact absurd h0 hpos.ne'
        · exact div_nonneg (mul_nonneg hprod_pos.le (sub_nonneg.2 hle)) (by norm_num)

/-- Step-size condition `h ^ 2 * hA.1.maxEigenvalue ≤ 4 * (1 - c)` implies
`(h ^ 2 • A * ((1 - c) • 1 - (h ^ 2 / 4) • A)).PosSemidef`. -/
theorem posSemidef_scaled_sub_sq_of_mul_maxEigenvalue_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {c h : ℝ} (hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4 * (1 - c)) :
    (h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A)).PosSemidef := by
  rw [posSemidef_scaled_sub_sq_iff_eigenvalues hA]
  exact fun i ↦ Or.inr <| Or.inr
    ((mul_le_mul_of_nonneg_left (hA.1.eigenvalues_le_maxEigenvalue i) (sq_nonneg h)).trans hstep)

/-- Schur complement characterization of positive semidefiniteness for the block matrix
`[A, -(h / 2) • A; -(h / 2) • A, 1]` of any real symmetric matrix `A`. -/
theorem posSemidef_fromBlocks_neg_half_smul_iff {A : Matrix ι ι ℝ} (hA : A.IsSymm) (h : ℝ) :
    (Matrix.fromBlocks A (-(h / 2) • A) (-(h / 2) • A) (1 : Matrix ι ι ℝ)).PosSemidef ↔
      (A - (h ^ 2 / 4) • A ^ 2).PosSemidef := by
  let _ : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  have hB : (-(h / 2) • A)ᴴ = -(h / 2) • A := by
    rw [conjTranspose_smul, star_trivial, conjTranspose_eq_transpose_of_trivial, hA.eq]
  have hschur : (-(h / 2) • A) * (1 : Matrix ι ι ℝ)⁻¹ * (-(h / 2) • A) = (h ^ 2 / 4) • A ^ 2 := by
    rw [inv_one, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, sq (A : Matrix ι ι ℝ),
      show -(h / 2) * -(h / 2) = h ^ 2 / 4 by ring]
  have hfrom := PosDef.fromBlocks₂₂ A (-(h / 2) • A) (PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  rwa [hB, hschur] at hfrom

/-- Algebraic identity for the bottom-right Schur complement of the shifted block matrix
`[1 - (c * h ^ 2) • A, -(1 - (h ^ 2 / 2) • A); -(1 - (h ^ 2 / 2) • A), 1]`. -/
theorem fromBlocks_tilde_schur_eq (A : Matrix ι ι ℝ) (c h : ℝ) :
    ((1 : Matrix ι ι ℝ) - (c * h ^ 2) • A) -
        (-(1 - (h ^ 2 / 2) • A)) * (1 : Matrix ι ι ℝ)⁻¹ * (-(1 - (h ^ 2 / 2) • A)) =
      h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A) := by
  have hL1 : (-(1 - (h ^ 2 / 2) • A)) * (1 : Matrix ι ι ℝ)⁻¹ * (-(1 - (h ^ 2 / 2) • A)) =
      (1 : Matrix ι ι ℝ) - h ^ 2 • A + (h ^ 4 / 4) • A ^ 2 := by
    rw [inv_one, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_smul, ← sq (A : Matrix ι ι ℝ),
      show (h ^ 2 / 2) * (h ^ 2 / 2) = h ^ 4 / 4 by ring]
    rw [show (1 : Matrix ι ι ℝ) - (h ^ 2 / 2) • A - ((h ^ 2 / 2) • A - (h ^ 4 / 4) • A ^ 2) =
      (1 : Matrix ι ι ℝ) - (h ^ 2 / 2 + h ^ 2 / 2) • A + (h ^ 4 / 4) • A ^ 2 by
        rw [add_smul]; abel,
      show h ^ 2 / 2 + h ^ 2 / 2 = h ^ 2 by ring]
  have hR1 : h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A) =
      (h ^ 2 - c * h ^ 2) • A - (h ^ 4 / 4) • A ^ 2 := by
    rw [smul_mul_assoc, mul_sub, mul_smul_comm, Matrix.mul_one, mul_smul_comm,
      ← sq (A : Matrix ι ι ℝ), smul_sub, smul_smul, smul_smul,
      show h ^ 2 * (1 - c) = h ^ 2 - c * h ^ 2 by ring,
      show h ^ 2 * (h ^ 2 / 4) = h ^ 4 / 4 by ring]
  rw [hL1, hR1, sub_smul]
  abel

/-- Schur complement characterization of positive semidefiniteness for the shifted block matrix
`[1 - (c * h ^ 2) • A, -(1 - (h ^ 2 / 2) • A); -(1 - (h ^ 2 / 2) • A), 1]` of any real
symmetric matrix `A`. -/
theorem posSemidef_fromBlocks_tilde_iff {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c h : ℝ) :
    (Matrix.fromBlocks ((1 : Matrix ι ι ℝ) - (c * h ^ 2) • A) (-(1 - (h ^ 2 / 2) • A))
        (-(1 - (h ^ 2 / 2) • A)) (1 : Matrix ι ι ℝ)).PosSemidef ↔
      (h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A)).PosSemidef := by
  let _ : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  have hB : (-(1 - (h ^ 2 / 2) • A))ᴴ = -(1 - (h ^ 2 / 2) • A) := by
    rw [conjTranspose_neg, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial,
      conjTranspose_eq_transpose_of_trivial, hA.eq]
  have hfrom := PosDef.fromBlocks₂₂ ((1 : Matrix ι ι ℝ) - (c * h ^ 2) • A)
    (-(1 - (h ^ 2 / 2) • A)) (PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  rwa [hB, fromBlocks_tilde_schur_eq] at hfrom

end SpectralBounds

section QuadraticObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Convex quadratic objective `q ↦ fStar + (1 / 2) * ⟪q - qStar, A.toEuclideanLin (q - qStar)⟫_ℝ`
on `EuclideanSpace ℝ ι`. -/
def quadObj (A : Matrix ι ι ℝ) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    (q : EuclideanSpace ℝ ι) : ℝ :=
  fStar + (1 / 2 : ℝ) * ⟪q - qStar, A.toEuclideanLin (q - qStar)⟫_ℝ

/-- Unfolded formula for `quadObj`. -/
theorem quadObj_def (A : Matrix ι ι ℝ) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    (q : EuclideanSpace ℝ ι) :
    quadObj A qStar fStar q =
      fStar + (1 / 2 : ℝ) * ⟪q - qStar, A.toEuclideanLin (q - qStar)⟫_ℝ := by rfl

/-- Evaluation formula for `quadObj`. -/
@[simp, grind =]
theorem quadObj_apply (A : Matrix ι ι ℝ) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    (q : EuclideanSpace ℝ ι) :
    quadObj A qStar fStar q =
      fStar + (1 / 2 : ℝ) * ⟪q - qStar, A.toEuclideanLin (q - qStar)⟫_ℝ := by rfl

/-- At `qStar`, `quadObj A qStar fStar` evaluates to `fStar`. -/
theorem quadObj_self (A : Matrix ι ι ℝ) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) :
    quadObj A qStar fStar qStar = fStar := by
  simp

private lemma inner_toEuclideanLin_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simpa using hA.dotProduct_mulVec_nonneg x.ofLp

/-- When `A` is positive semidefinite, `fStar` lower bounds `quadObj A qStar fStar`
everywhere. -/
theorem fStar_le_quadObj_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) (q : EuclideanSpace ℝ ι) :
    fStar ≤ quadObj A qStar fStar q := by
  rw [quadObj_def]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (inner_toEuclideanLin_nonneg hA (q - qStar))]

/-- When `A` is positive semidefinite, `qStar` is a global minimizer of
`quadObj A qStar fStar`. -/
theorem isMinOn_quadObj_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) :
    IsMinOn (quadObj A qStar fStar) Set.univ qStar := fun q _ ↦ by
  rw [quadObj_self]
  exact fStar_le_quadObj_of_posSemidef hA qStar fStar q

private lemma hasFDerivAt_quadObj_general (A : Matrix ι ι ℝ) (qStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (q : EuclideanSpace ℝ ι) :
    HasFDerivAt (quadObj A qStar fStar)
      ((1 / 2 : ℝ) • (innerSL ℝ (A.toEuclideanLin (q - qStar)) +
        innerSL ℝ (A.transpose.toEuclideanLin (q - qStar)))) q := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ x - qStar)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) q := (hasFDerivAt_id q).sub_const qStar
  have hT : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin (x - qStar)) T q := by
    simpa [T, Function.comp_def] using T.hasFDerivAt.comp q hsub
  refine ((hsub.inner ℝ hT).const_smul (1 / 2 : ℝ)).const_add fStar |>.congr_fderiv ?_
  ext v
  have hTadj :
      ⟪q - qStar, A.toEuclideanLin v⟫_ℝ = ⟪A.transpose.toEuclideanLin (q - qStar), v⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm,
      ← Matrix.inner_toEuclideanCLM (A := A.transpose), Matrix.toEuclideanCLM_apply,
      real_inner_comm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    smul_eq_mul, innerSL_apply_apply, Matrix.toEuclideanCLM_apply, T]
  rw [hTadj, real_inner_comm v (A.toEuclideanLin (q - qStar))]
  ring

/-- Fréchet derivative of `quadObj A qStar fStar` when `A` is symmetric. -/
theorem hasFDerivAt_quadObj {A : Matrix ι ι ℝ} (hA : A.IsSymm) (qStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (q : EuclideanSpace ℝ ι) :
    HasFDerivAt (quadObj A qStar fStar) (innerSL ℝ (A.toEuclideanLin (q - qStar))) q := by
  refine (hasFDerivAt_quadObj_general A qStar fStar q).congr_fderiv ?_
  ext v
  simp [hA.eq, real_inner_comm]
  ring

/-- Gradient predicate `HasGradientAt` for `quadObj A qStar fStar` when `A` is symmetric. -/
theorem hasGradientAt_quadObj {A : Matrix ι ι ℝ} (hA : A.IsSymm) (qStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (q : EuclideanSpace ℝ ι) :
    HasGradientAt (quadObj A qStar fStar) (A.toEuclideanLin (q - qStar)) q := by
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (A.toEuclideanLin (q - qStar)) =
      innerSL ℝ (A.toEuclideanLin (q - qStar)) := by
    ext w
    simp
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact hasFDerivAt_quadObj hA qStar fStar q

/-- `quadObj A qStar fStar` is everywhere Fréchet differentiable for any matrix `A`. -/
theorem differentiable_quadObj (A : Matrix ι ι ℝ) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) :
    Differentiable ℝ (quadObj A qStar fStar) := fun q ↦
  (hasFDerivAt_quadObj_general A qStar fStar q).differentiableAt

/-- Gradient formula `gradient (quadObj A qStar fStar) q = A.toEuclideanLin (q - qStar)` when
`A` is symmetric. -/
@[simp]
theorem gradient_quadObj {A : Matrix ι ι ℝ} (hA : A.IsSymm) (qStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (q : EuclideanSpace ℝ ι) :
    gradient (quadObj A qStar fStar) q = A.toEuclideanLin (q - qStar) :=
  (hasGradientAt_quadObj hA qStar fStar q).gradient

/-- When `A` is positive semidefinite, `quadObj A qStar fStar` is convex on `Set.univ`. -/
theorem convexOn_quadObj {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (qStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) : ConvexOn ℝ Set.univ (quadObj A qStar fStar) := by
  have hgrad : ∀ q ∈ Set.univ, DifferentiableAt ℝ (quadObj A qStar fStar) q := fun q _ ↦
    differentiable_quadObj A qStar fStar q
  have hhess : ∀ q ∈ Set.univ,
      HasFDerivAt (gradient (quadObj A qStar fStar)) (Matrix.toEuclideanCLM (𝕜 := ℝ) A) q := by
    intro q _
    have hfun : gradient (quadObj A qStar fStar) =
        fun x : EuclideanSpace ℝ ι ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - qStar) := by
      ext x
      simp [gradient_quadObj hA.1.isSymm]
    rw [hfun]
    simpa [Function.comp_def] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const qStar)
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ hgrad hhess ?_
  intro q _ v
  simpa [Matrix.toEuclideanCLM_apply, real_inner_comm] using inner_toEuclideanLin_nonneg hA v

open scoped Matrix.Norms.L2Operator in
/-- When `A` is positive semidefinite, `quadObj A qStar fStar` has `‖A‖`-Lipschitz gradient in
the `ℓ²` operator norm. -/
theorem hasLipschitzGrad_quadObj {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) :
    TauCeti.HasLipschitzGrad ‖A‖ (quadObj A qStar fStar) (gradient (quadObj A qStar fStar)) := by
  refine ⟨norm_nonneg A, fun q ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_quadObj hA.1.isSymm]
    exact hasFDerivAt_quadObj hA.1.isSymm qStar fStar q
  · rw [gradient_quadObj hA.1.isSymm, gradient_quadObj hA.1.isSymm, ← map_sub,
      show (x - qStar) - (y - qStar) = x - y by abel, ← Matrix.toEuclideanCLM_apply]
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (x - y)

open scoped Matrix.Norms.L2Operator in
/-- When `A` is positive semidefinite on a nonempty finite index type, `quadObj A qStar fStar`
has `hA.1.maxEigenvalue`-Lipschitz gradient. -/
theorem hasLipschitzGrad_maxEigenvalue_quadObj [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) :
    TauCeti.HasLipschitzGrad hA.1.maxEigenvalue (quadObj A qStar fStar)
      (gradient (quadObj A qStar fStar)) := by
  rw [← hA.l2_opNorm_eq_maxEigenvalue]
  exact hasLipschitzGrad_quadObj hA qStar fStar

end QuadraticObjective

section MomentumSchedules

/-- Nesterov's momentum schedule `β_k = (k - 1) / (k + 2)`. -/
def agdMomentum (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 2)

/-- Defining formula for `agdMomentum`. -/
theorem agdMomentum_def (k : ℕ) : agdMomentum k = ((k : ℝ) - 1) / ((k : ℝ) + 2) := by rfl

/-- Evaluation formula for `agdMomentum`. -/
@[simp]
theorem agdMomentum_apply (k : ℕ) : agdMomentum k = ((k : ℝ) - 1) / ((k : ℝ) + 2) := by rfl

/-- Polyak's constant heavy-ball momentum parameter `((√L - √μ) / (√L + √μ)) ^ 2`. -/
def polyakConstMomentum (L μ : ℝ) : ℝ :=
  ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ 2

/-- Defining formula for `polyakConstMomentum`. -/
theorem polyakConstMomentum_def (L μ : ℝ) :
    polyakConstMomentum L μ = ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ 2 := by
  rfl

/-- Evaluation formula for `polyakConstMomentum`. -/
@[simp]
theorem polyakConstMomentum_apply (L μ : ℝ) :
    polyakConstMomentum L μ = ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ 2 := by
  rfl

end MomentumSchedules

section VelocitySeq

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Discrete velocity `p_k = (q_k - q_{k-1}) / h` for a `ℤ`-indexed iterate sequence `q`. -/
def velocitySeq (h : ℝ) (q : ℤ → E) (k : ℤ) : E :=
  (1 / h) • (q k - q (k - 1))

/-- Defining formula for `velocitySeq`. -/
theorem velocitySeq_def (h : ℝ) (q : ℤ → E) (k : ℤ) :
    velocitySeq h q k = (1 / h) • (q k - q (k - 1)) := by rfl

/-- Evaluation formula for `velocitySeq`. -/
@[simp, grind =]
theorem velocitySeq_apply (h : ℝ) (q : ℤ → E) (k : ℤ) :
    velocitySeq h q k = (1 / h) • (q k - q (k - 1)) := by rfl

/-- Scaled velocity identity `h • velocitySeq h q k = q k - q (k - 1)` when `h ≠ 0`. -/
theorem smul_velocitySeq_eq {h : ℝ} (hh : h ≠ 0) (q : ℤ → E) (k : ℤ) :
    h • velocitySeq h q k = q k - q (k - 1) := by
  rw [velocitySeq_apply, smul_smul, mul_one_div_cancel hh, one_smul]

end VelocitySeq

section MomentumAlgorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Trajectory predicate for Nesterov's accelerated gradient descent (`AGD`) with step-size
`h ^ 2` starting from `p 0 = 0`. -/
def IsAGDTraj (f : E → ℝ) (h : ℝ) (q p : ℕ → E) : Prop :=
  p 0 = 0 ∧
    ∀ k : ℕ,
      q (k + 1) = q k + (agdMomentum k * h) • p k -
        h ^ 2 • gradient f (q k + (agdMomentum k * h) • p k) ∧
      p (k + 1) = (1 / h) • (q (k + 1) - q k)

/-- Defining formula for `IsAGDTraj`. -/
theorem isAGDTraj_def (f : E → ℝ) (h : ℝ) (q p : ℕ → E) :
    IsAGDTraj f h q p =
      (p 0 = 0 ∧ ∀ k : ℕ,
        q (k + 1) = q k + (agdMomentum k * h) • p k -
          h ^ 2 • gradient f (q k + (agdMomentum k * h) • p k) ∧
        p (k + 1) = (1 / h) • (q (k + 1) - q k)) := by rfl

/-- Characterization of `IsAGDTraj`. -/
@[simp, grind =]
theorem isAGDTraj_iff {f : E → ℝ} {h : ℝ} {q p : ℕ → E} :
    IsAGDTraj f h q p ↔
      p 0 = 0 ∧ ∀ k : ℕ,
        q (k + 1) = q k + (agdMomentum k * h) • p k -
          h ^ 2 • gradient f (q k + (agdMomentum k * h) • p k) ∧
        p (k + 1) = (1 / h) • (q (k + 1) - q k) := by rfl

/-- Trajectory predicate for Polyak's heavy-ball method (`HB`) with momentum schedule `β` and
step-size `h ^ 2`. -/
def IsPolyakHBTraj (f : E → ℝ) (h : ℝ) (β : ℕ → ℝ) (q p : ℕ → E) : Prop :=
  ∀ k : ℕ,
    q (k + 1) = q k + (β k * h) • p k - h ^ 2 • gradient f (q k) ∧
      p (k + 1) = (1 / h) • (q (k + 1) - q k)

/-- Defining formula for `IsPolyakHBTraj`. -/
theorem isPolyakHBTraj_def (f : E → ℝ) (h : ℝ) (β : ℕ → ℝ) (q p : ℕ → E) :
    IsPolyakHBTraj f h β q p =
      (∀ k : ℕ,
        q (k + 1) = q k + (β k * h) • p k - h ^ 2 • gradient f (q k) ∧
          p (k + 1) = (1 / h) • (q (k + 1) - q k)) := by rfl

/-- Characterization of `IsPolyakHBTraj`. -/
@[simp, grind =]
theorem isPolyakHBTraj_iff {f : E → ℝ} {h : ℝ} {β : ℕ → ℝ} {q p : ℕ → E} :
    IsPolyakHBTraj f h β q p ↔
      ∀ k : ℕ,
        q (k + 1) = q k + (β k * h) • p k - h ^ 2 • gradient f (q k) ∧
          p (k + 1) = (1 / h) • (q (k + 1) - q k) := by rfl

/-- Trajectory predicate for the generalized heavy-ball method `HB_r` with friction parameter `r`
and step-size `h ^ 2` on `ℤ`-indexed iterates `(q_k)_{k ≥ -1}`. -/
def IsHBrTraj (f : E → ℝ) (r h : ℝ) (q : ℤ → E) : Prop :=
  ∀ k : ℕ,
    q ((k : ℤ) + 1) =
      q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
        (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) • gradient f (q (k : ℤ))

/-- Defining formula for `IsHBrTraj`. -/
theorem isHBrTraj_def (f : E → ℝ) (r h : ℝ) (q : ℤ → E) :
    IsHBrTraj f r h q =
      (∀ k : ℕ,
        q ((k : ℤ) + 1) =
          q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
            (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) • gradient f (q (k : ℤ))) := by
  rfl

/-- Characterization of `IsHBrTraj`. -/
@[simp, grind =]
theorem isHBrTraj_iff {f : E → ℝ} {r h : ℝ} {q : ℤ → E} :
    IsHBrTraj f r h q ↔
      ∀ k : ℕ,
        q ((k : ℤ) + 1) =
          q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
            (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) • gradient f (q (k : ℤ)) := by
  rfl

/-- Trajectory predicate for the Störmer–Verlet heavy-ball method `HB2` (`r = 2`) with step-size
`h ^ 2` on `ℤ`-indexed iterates `(q_k)_{k ≥ -1}`. -/
def IsHB2Traj (f : E → ℝ) (h : ℝ) (q : ℤ → E) : Prop :=
  ∀ k : ℕ,
    q ((k : ℤ) + 1) =
      q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
        (h ^ 2 * ((k : ℝ) / ((k : ℝ) + 1))) • gradient f (q (k : ℤ))

/-- Defining formula for `IsHB2Traj`. -/
theorem isHB2Traj_def (f : E → ℝ) (h : ℝ) (q : ℤ → E) :
    IsHB2Traj f h q =
      (∀ k : ℕ,
        q ((k : ℤ) + 1) =
          q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
            (h ^ 2 * ((k : ℝ) / ((k : ℝ) + 1))) • gradient f (q (k : ℤ))) := by
  rfl

/-- Characterization of `IsHB2Traj`. -/
@[simp, grind =]
theorem isHB2Traj_iff {f : E → ℝ} {h : ℝ} {q : ℤ → E} :
    IsHB2Traj f h q ↔
      ∀ k : ℕ,
        q ((k : ℤ) + 1) =
          q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
            (h ^ 2 * ((k : ℝ) / ((k : ℝ) + 1))) • gradient f (q (k : ℤ)) := by
  rfl

/-- `HB2` coincides with `HB_r` at `r = 2`. -/
theorem isHB2Traj_iff_isHBrTraj (f : E → ℝ) (h : ℝ) (q : ℤ → E) :
    IsHB2Traj f h q ↔ IsHBrTraj f 2 h q := by
  simp only [isHB2Traj_iff, isHBrTraj_iff]
  refine forall_congr' fun k ↦ ?_
  rw [show (k : ℝ) + 2 - 1 = (k : ℝ) + 1 by ring, show (k : ℝ) + (2 - 2) / 2 = (k : ℝ) by ring]

/-- Trajectory predicate for the high-friction accelerated gradient method `AGD_r` with parameter
`r` and step-size `h ^ 2` on `ℤ`-indexed iterates `(q_k)_{k ≥ -1}`. -/
def IsAGDrTraj (f : E → ℝ) (r h : ℝ) (q : ℤ → E) : Prop :=
  ∀ k : ℕ,
    q ((k : ℤ) + 1) =
      q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
        h ^ 2 • gradient f
          (q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)))

/-- Defining formula for `IsAGDrTraj`. -/
theorem isAGDrTraj_def (f : E → ℝ) (r h : ℝ) (q : ℤ → E) :
    IsAGDrTraj f r h q =
      (∀ k : ℕ, q ((k : ℤ) + 1) =
        q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
          h ^ 2 • gradient f
            (q (k : ℤ) +
              (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)))) := by
  rfl

/-- Characterization of `IsAGDrTraj`. -/
@[simp, grind =]
theorem isAGDrTraj_iff {f : E → ℝ} {r h : ℝ} {q : ℤ → E} :
    IsAGDrTraj f r h q ↔
      ∀ k : ℕ, q ((k : ℤ) + 1) =
        q (k : ℤ) + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
          h ^ 2 • gradient f
            (q (k : ℤ) +
              (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1))) := by
  rfl

/-- Canonical `ℤ`-indexed iterate sequence generated by `HB_r` starting from `q 0 = q₀` and
`q (-1) = qNeg1` (defaulting to `qNeg1` for `k < -1`). -/
def hbIterates (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) : ℤ → E
  | Int.ofNat n =>
    (Nat.rec (motive := fun _ ↦ E × E) (q₀, qNeg1)
      (fun k p ↦
        (p.1 + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (p.1 - p.2) -
          (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) • gradient f p.1,
         p.1)) n).1
  | Int.negSucc _ => qNeg1

/-- Value of `hbIterates` at index `-1`. -/
@[simp]
theorem hbIterates_neg_one (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) :
    hbIterates f r h q₀ qNeg1 (-1) = qNeg1 := by rfl

/-- Value of `hbIterates` at index `0`. -/
@[simp]
theorem hbIterates_zero (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) :
    hbIterates f r h q₀ qNeg1 0 = q₀ := by rfl

private lemma hbIterates_pair_snd (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) (n : ℕ) :
    (Nat.rec (motive := fun _ ↦ E × E) (q₀, qNeg1)
      (fun k p ↦
        (p.1 + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (p.1 - p.2) -
          (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) • gradient f p.1,
         p.1)) n).2 = hbIterates f r h q₀ qNeg1 ((n : ℤ) - 1) := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = Int.ofNat m by rw [Int.ofNat_eq_natCast]; omega]
    rfl

/-- Recurrence relation satisfied by `hbIterates` at step `k : ℕ`. -/
theorem hbIterates_succ (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) (k : ℕ) :
    hbIterates f r h q₀ qNeg1 ((k : ℤ) + 1) =
      hbIterates f r h q₀ qNeg1 (k : ℤ) +
        (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) •
          (hbIterates f r h q₀ qNeg1 (k : ℤ) - hbIterates f r h q₀ qNeg1 ((k : ℤ) - 1)) -
        (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) •
          gradient f (hbIterates f r h q₀ qNeg1 (k : ℤ)) := by
  have hk : ((k : ℤ) + 1) = Int.ofNat (k + 1) := by rw [Int.ofNat_eq_natCast]; omega
  rw [hk, hbIterates]
  dsimp only
  rw [hbIterates_pair_snd]
  rfl

/-- `hbIterates` satisfies `IsHBrTraj`. -/
theorem isHBrTraj_hbIterates (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) :
    IsHBrTraj f r h (hbIterates f r h q₀ qNeg1) :=
  isHBrTraj_iff.mpr (hbIterates_succ f r h q₀ qNeg1)

/-- Any `IsHBrTraj` trajectory coincides with `hbIterates` initialized at `q 0` and `q (-1)`
for all indices `-1 ≤ k`. -/
theorem eq_hbIterates_of_isHBrTraj {f : E → ℝ} {r h : ℝ} {q : ℤ → E} (hq : IsHBrTraj f r h q)
    {k : ℤ} (hk : -1 ≤ k) :
    q k = hbIterates f r h (q 0) (q (-1)) k := by
  have hq' := isHBrTraj_iff.mp hq
  have hpair : ∀ n : ℕ,
      q ((n : ℤ) - 1) = hbIterates f r h (q 0) (q (-1)) ((n : ℤ) - 1) ∧
        q (n : ℤ) = hbIterates f r h (q 0) (q (-1)) (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · simpa [Nat.cast_succ] using ih.2
      · rw [Nat.cast_succ, hq' m, hbIterates_succ, ih.1, ih.2]
  cases k with
  | ofNat n => exact (hpair n).2
  | negSucc n =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- Canonical `ℤ`-indexed iterate sequence generated by `AGD_r` starting from `q 0 = q₀` and
`q (-1) = qNeg1` (defaulting to `qNeg1` for `k < -1`). -/
def agdrIterates (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) : ℤ → E
  | Int.ofNat n =>
    (Nat.rec (motive := fun _ ↦ E × E) (q₀, qNeg1)
      (fun k p ↦
        let y := p.1 + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (p.1 - p.2)
        (y - h ^ 2 • gradient f y, p.1)) n).1
  | Int.negSucc _ => qNeg1

/-- Value of `agdrIterates` at index `-1`. -/
@[simp]
theorem agdrIterates_neg_one (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) :
    agdrIterates f r h q₀ qNeg1 (-1) = qNeg1 := by rfl

/-- Value of `agdrIterates` at index `0`. -/
@[simp]
theorem agdrIterates_zero (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) :
    agdrIterates f r h q₀ qNeg1 0 = q₀ := by rfl

private lemma agdrIterates_pair_snd (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) (n : ℕ) :
    (Nat.rec (motive := fun _ ↦ E × E) (q₀, qNeg1)
      (fun k p ↦
        let y := p.1 + (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (p.1 - p.2)
        (y - h ^ 2 • gradient f y, p.1)) n).2 =
      agdrIterates f r h q₀ qNeg1 ((n : ℤ) - 1) := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = Int.ofNat m by rw [Int.ofNat_eq_natCast]; omega]
    rfl

/-- Recurrence relation satisfied by `agdrIterates` at step `k : ℕ`. -/
theorem agdrIterates_succ (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) (k : ℕ) :
    agdrIterates f r h q₀ qNeg1 ((k : ℤ) + 1) =
      agdrIterates f r h q₀ qNeg1 (k : ℤ) +
        (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) •
          (agdrIterates f r h q₀ qNeg1 (k : ℤ) - agdrIterates f r h q₀ qNeg1 ((k : ℤ) - 1)) -
        h ^ 2 • gradient f
          (agdrIterates f r h q₀ qNeg1 (k : ℤ) +
            (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) •
              (agdrIterates f r h q₀ qNeg1 (k : ℤ) -
                agdrIterates f r h q₀ qNeg1 ((k : ℤ) - 1))) := by
  have hk : ((k : ℤ) + 1) = Int.ofNat (k + 1) := by rw [Int.ofNat_eq_natCast]; omega
  rw [hk, agdrIterates]
  dsimp only
  rw [agdrIterates_pair_snd]
  rfl

/-- `agdrIterates` satisfies `IsAGDrTraj`. -/
theorem isAGDrTraj_agdrIterates (f : E → ℝ) (r h : ℝ) (q₀ qNeg1 : E) :
    IsAGDrTraj f r h (agdrIterates f r h q₀ qNeg1) :=
  isAGDrTraj_iff.mpr (agdrIterates_succ f r h q₀ qNeg1)

/-- Existence of a `IsPolyakHBTraj` trajectory for any initial position `q₀` and velocity `p₀`. -/
theorem exists_isPolyakHBTraj (f : E → ℝ) (h : ℝ) (β : ℕ → ℝ) (q₀ p₀ : E) :
    ∃ q p : ℕ → E, q 0 = q₀ ∧ p 0 = p₀ ∧ IsPolyakHBTraj f h β q p := by
  let step : ℕ → E × E → E × E := fun k qp ↦
    let qNext := qp.1 + (β k * h) • qp.2 - h ^ 2 • gradient f qp.1
    (qNext, (1 / h) • (qNext - qp.1))
  let seq : ℕ → E × E := fun n ↦ Nat.rec (motive := fun _ ↦ E × E) (q₀, p₀) step n
  exact ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, rfl, rfl, isPolyakHBTraj_iff.mpr fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Any `AGD_r` trajectory at `r = 3` with `h ≠ 0` and `q (-1) = q 0` yields an `AGD` trajectory
in position-velocity form `(k ↦ q k, k ↦ velocitySeq h q k)`. -/
theorem isAGDTraj_of_isAGDrTraj_three {f : E → ℝ} {h : ℝ} (hh : h ≠ 0) {q : ℤ → E}
    (hinit : q (-1) = q 0) (hq : IsAGDrTraj f 3 h q) :
    IsAGDTraj f h (fun k ↦ q k) (fun k ↦ velocitySeq h q k) := by
  rw [isAGDTraj_iff]
  refine ⟨?_, fun k ↦ ⟨?_, ?_⟩⟩
  · simp [velocitySeq_apply, hinit]
  · have hvel : (agdMomentum k * h) • velocitySeq h q (k : ℤ) =
        (((k : ℝ) - 1) / ((k : ℝ) + 3 - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) := by
      rw [mul_smul, smul_velocitySeq_eq hh, agdMomentum_apply,
        show (k : ℝ) + 3 - 1 = (k : ℝ) + 2 by ring]
    rw [Nat.cast_add, Nat.cast_one, hvel]
    exact (isAGDrTraj_iff.mp hq) k
  · rw [velocitySeq_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Existence of a `IsAGDTraj` trajectory for any objective `f`, step parameter `h`, and initial
position `q₀`. -/
theorem exists_isAGDTraj (f : E → ℝ) (h : ℝ) (q₀ : E) :
    ∃ q p : ℕ → E, q 0 = q₀ ∧ IsAGDTraj f h q p := by
  by_cases hh : h = 0
  · subst hh
    refine ⟨fun _ ↦ q₀, fun _ ↦ 0, rfl, isAGDTraj_iff.mpr ⟨rfl, fun _ ↦ ?_⟩⟩
    simp
  · let qZ := agdrIterates f 3 h q₀ q₀
    refine ⟨fun k ↦ qZ k, fun k ↦ velocitySeq h qZ k, rfl, ?_⟩
    exact isAGDTraj_of_isAGDrTraj_three hh rfl (isAGDrTraj_agdrIterates f 3 h q₀ q₀)

end MomentumAlgorithms

end Papers.arxiv_2301_05799

end
