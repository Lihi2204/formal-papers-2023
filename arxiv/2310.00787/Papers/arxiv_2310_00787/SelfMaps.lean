module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "Linear Fractional
   Self-Maps of the Unit Ball in $\mathbb{C}^N$", arXiv:2310.00787,
   https://arxiv.org/abs/2310.00787v1, DOI: https://doi.org/10.4153/S0008439523000887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00787.Basic
public import Papers.arxiv_2310_00787.Automorphisms
public import Papers.arxiv_2310_00787.Ellipsoid

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Perturbation Lemma, Ellipsoid Factorization, and Multi-Dimensional Self-Map Criteria

This module formalizes the first part of Section 6 (*Linear Fractional Self-Maps of
$\mathbb{B}^N$*) of Michael R. Pilla, *Linear Fractional Self-Maps of the Unit Ball in
$\mathbb{C}^N$* (`arXiv:2310.00787`):

* The perturbation-matrix inversion lemma (`betaProj`, `omegaMatrix`, `isUnit_omegaMatrix`,
  `omegaMatrix_inv`, `omegaMatrix_inv_eq_betaProj`) proved via Sherman–Morrison
  (`Matrix.sherman_morrison_isUnit_add_smul_iff`, `Matrix.sherman_morrison_inv_add_smul_vecMulVec`),
  together with its identification with the linear numerator block of `unitBallMobiusLFM`
  (`unitBallMobiusLFM_A_eq_omegaMatrix`).
* The exact Möbius–affine factorization of any linear fractional map with $\|C\| < \|D\|$ into an
  affine map composed with Rudin's involutive ball automorphism (`LinearFractionalMap.ballShift`,
  `LinearFractionalMap.ellipsoidScale`, `LinearFractionalMap.ellipsoidStretch`,
  `LinearFractionalMap.ellipsoidCenter`, `LinearFractionalMap.ellipsoidLinear`,
  `LinearFractionalMap.matrix_comp_unitBallMobiusLFM_ballShift`,
  `LinearFractionalMap.apply_eq_ellipsoid_factorization`).
* Sharp necessary and sufficient characterizations of invertible linear fractional self-maps of
  $\mathbb{B}^n$ (`LinearFractionalMap.selfMap_ball_iff_forall_closedBall`,
  `LinearFractionalMap.selfMap_ball_iff_forall_sphere`,
  `LinearFractionalMap.selfMap_ball_iff_forall_sphere_abs`) and the linear-case specialization
  (`LinearFractionalMap.selfMap_ball_linear_iff`).

## Main declarations

* `betaProj`, `omegaMatrix`, `isUnit_omegaMatrix`, `omegaMatrix_inv`,
  `omegaMatrix_inv_eq_betaProj`, `unitBallMobiusLFM_A_eq_omegaMatrix`.
* `LinearFractionalMap.ballShift`, `LinearFractionalMap.ellipsoidScale`,
  `LinearFractionalMap.ellipsoidStretch`, `LinearFractionalMap.ellipsoidCenterNum`,
  `LinearFractionalMap.ellipsoidLinearNum`, `LinearFractionalMap.ellipsoidCenter`,
  `LinearFractionalMap.ellipsoidLinear`,
  `LinearFractionalMap.matrix_comp_unitBallMobiusLFM_ballShift`,
  `LinearFractionalMap.apply_eq_ellipsoid_factorization`,
  `LinearFractionalMap.image_ball_eq_ellipsoid`.
* `LinearFractionalMap.selfMap_ball_iff_forall_closedBall`,
  `LinearFractionalMap.selfMap_ball_iff_forall_sphere`,
  `LinearFractionalMap.selfMap_ball_iff_forall_sphere_abs`,
  `LinearFractionalMap.selfMap_ball_linear_iff`.

## Source correspondence

* `main.tex` (`arXiv:2310.00787`, Section 6):
  * Lemma : `betaProj`, `omegaMatrix`, `isUnit_omegaMatrix`, `omegaMatrix_inv`,
    `omegaMatrix_inv_eq_betaProj`.
  * Main theorem and linear case (repaired sharp formulations):
    `LinearFractionalMap.matrix_comp_unitBallMobiusLFM_ballShift`,
    `LinearFractionalMap.apply_eq_ellipsoid_factorization`,
    `LinearFractionalMap.selfMap_ball_iff_forall_closedBall`,
    `LinearFractionalMap.selfMap_ball_iff_forall_sphere`,
    `LinearFractionalMap.selfMap_ball_iff_forall_sphere_abs`,
    `LinearFractionalMap.selfMap_ball_linear_iff`.

## Formalization Notes

* See `README.md#formalization-notes` and `Papers/arxiv_2310_00787/ExampleAndErrata.lean` for
  compiling counterexamples to the printed Section 6 theorem and linear-case criterion, together
  with the sharp repairs proved here.
-/

public section

namespace Papers.arxiv_2310_00787

open Complex
open scoped Matrix

noncomputable section

/-! ### Perturbation-Matrix Inversion Lemma -/

section ShermanMorrisonLemma

variable {n : ℕ}

/-- Rank-one orthogonal projection matrix $\beta = \frac{1}{\|\alpha\|^2} \alpha \alpha^*$ onto
the span of `α` in `EuclideanSpace ℂ (Fin n)`. -/
def betaProj (α : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  (((‖α‖ ^ 2 : ℝ) : ℂ)⁻¹) • Matrix.vecMulVec α.ofLp (star α.ofLp)

/-- Unfolded definition of `betaProj`. -/
theorem betaProj_def (α : EuclideanSpace ℂ (Fin n)) :
    betaProj α = (((‖α‖ ^ 2 : ℝ) : ℂ)⁻¹) • Matrix.vecMulVec α.ofLp (star α.ofLp) := by rfl

/-- Perturbation matrix $\Omega_n(\alpha) = s \beta - s I - \beta$ with
$s = \sqrt{1 - \|\alpha\|^2}$ and $\beta = \frac{1}{\|\alpha\|^2} \alpha \alpha^*$. -/
def omegaMatrix (α : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  let s : ℂ := (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ)
  s • betaProj α - s • (1 : Matrix (Fin n) (Fin n) ℂ) - betaProj α

/-- Unfolded definition of `omegaMatrix`. -/
theorem omegaMatrix_def (α : EuclideanSpace ℂ (Fin n)) :
    omegaMatrix α =
      let s : ℂ := (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ)
      s • betaProj α - s • (1 : Matrix (Fin n) (Fin n) ℂ) - betaProj α := by rfl

private lemma star_dotProduct_self_eq_norm_sq {n : ℕ} (α : EuclideanSpace ℂ (Fin n)) :
    star α.ofLp ⬝ᵥ α.ofLp = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : inner ℂ α α = ((‖α‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K α).trans (Complex.ofReal_pow ‖α‖ 2).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  rw [← h1]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma omegaMatrix_eq_add_smul_vecMulVec (α : EuclideanSpace ℂ (Fin n)) :
    omegaMatrix α =
      (-(Real.sqrt (1 - ‖α‖ ^ 2) : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        (((Real.sqrt (1 - ‖α‖ ^ 2) - 1 : ℝ) : ℂ) / ((‖α‖ ^ 2 : ℝ) : ℂ)) •
          Matrix.vecMulVec α.ofLp (star α.ofLp) := by
  rw [omegaMatrix_def, betaProj_def]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, div_eq_mul_inv, smul_smul]
  module

private lemma isUnit_neg_smul_one {s : ℂ} (hs : s ≠ 0) :
    IsUnit ((-s) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ((-s) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = (-s)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hmul : (-s) • (1 : Matrix (Fin n) (Fin n) ℂ) * ((-s)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (neg_ne_zero.mpr hs), one_smul]
  have hmul' : ((-s)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) * ((-s) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (neg_ne_zero.mpr hs), one_smul]
  exact ⟨⟨⟨_, _, hmul, hmul'⟩, rfl⟩, Matrix.inv_eq_right_inv hmul⟩

/-- For $\alpha \in \mathbb{B}^n \setminus \{0\}$, the perturbation matrix `omegaMatrix α` is
invertible, verified via the Sherman–Morrison invertibility criterion. -/
theorem isUnit_omegaMatrix {α : EuclideanSpace ℂ (Fin n)}
    (hα_ball : α ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (hα_ne : α ≠ 0) :
    IsUnit (omegaMatrix α) := by
  have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα_ball
  have hs_pos : 0 < Real.sqrt (1 - ‖α‖ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg α])
  have hs_ne : (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hα2_ne : ((‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hα_ne)).ne'
  obtain ⟨hA, hA_inv⟩ := isUnit_neg_smul_one (n := n) hs_ne
  rw [omegaMatrix_eq_add_smul_vecMulVec, Matrix.sherman_morrison_isUnit_add_smul_iff hA, hA_inv,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    star_dotProduct_self_eq_norm_sq]
  have hval : (1 : ℂ) + ((Real.sqrt (1 - ‖α‖ ^ 2) - 1 : ℝ) : ℂ) / ((‖α‖ ^ 2 : ℝ) : ℂ) *
      ((-(Real.sqrt (1 - ‖α‖ ^ 2) : ℂ))⁻¹ * ((‖α‖ ^ 2 : ℝ) : ℂ)) =
      (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ)⁻¹ := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hs_ne, hα2_ne]
    ring
  rw [hval]
  exact inv_ne_zero hs_ne

/-- **Sherman–Morrison Perturbation Lemma**: for $\alpha \in \mathbb{B}^n \setminus \{0\}$ and
$s = \sqrt{1 - \|\alpha\|^2}$,
$$(\Omega_n(\alpha))^{-1} = -\frac{1}{s \|\alpha\|^2}\bigl(\|\alpha\|^2 I +
(s - 1) \alpha \alpha^*\bigr).$$ -/
theorem omegaMatrix_inv {α : EuclideanSpace ℂ (Fin n)}
    (hα_ball : α ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (hα_ne : α ≠ 0) :
    (omegaMatrix α)⁻¹ =
      -(((Real.sqrt (1 - ‖α‖ ^ 2) * ‖α‖ ^ 2 : ℝ) : ℂ)⁻¹) •
        (((‖α‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
          ((Real.sqrt (1 - ‖α‖ ^ 2) - 1 : ℝ) : ℂ) • Matrix.vecMulVec α.ofLp (star α.ofLp)) := by
  have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα_ball
  have hs_pos : 0 < Real.sqrt (1 - ‖α‖ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg α])
  have hs_ne : (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hα2_ne : ((‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hα_ne)).ne'
  obtain ⟨hA, hA_inv⟩ := isUnit_neg_smul_one (n := n) hs_ne
  let s : ℂ := (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ)
  have hs_ne' : s ≠ 0 := hs_ne
  have hden : (1 : ℂ) + ((Real.sqrt (1 - ‖α‖ ^ 2) - 1 : ℝ) : ℂ) / ((‖α‖ ^ 2 : ℝ) : ℂ) *
      (star α.ofLp ⬝ᵥ (((-s) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *ᵥ α.ofLp)) = s⁻¹ := by
    rw [hA_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_norm_sq]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    change (1 : ℂ) + (s - 1) / ((‖α‖ ^ 2 : ℝ) : ℂ) * ((-s)⁻¹ * ((‖α‖ ^ 2 : ℝ) : ℂ)) = s⁻¹
    field_simp [hs_ne', hα2_ne]
    ring
  rw [omegaMatrix_eq_add_smul_vecMulVec,
    Matrix.sherman_morrison_inv_add_smul_vecMulVec hA _ (by rw [hden]; exact inv_ne_zero hs_ne),
    hden, hA_inv]
  have hmul : Matrix.vecMulVec (((-s)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ α.ofLp)
      (star α.ofLp ᵥ* ((-s)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ))) =
      ((-s)⁻¹ * (-s)⁻¹) • Matrix.vecMulVec α.ofLp (star α.ofLp) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMul_smul, Matrix.vecMul_one]
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    ring
  rw [hmul, smul_smul, sub_eq_add_neg, ← neg_smul, smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1
    rw [Complex.ofReal_mul]
    change (-s)⁻¹ = -(s * ((‖α‖ ^ 2 : ℝ) : ℂ))⁻¹ * ((‖α‖ ^ 2 : ℝ) : ℂ)
    field_simp [hs_ne, hα2_ne]
  · congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    change -((s - 1) / ((‖α‖ ^ 2 : ℝ) : ℂ) / s⁻¹ * ((-s)⁻¹ * (-s)⁻¹)) =
      -(s * ((‖α‖ ^ 2 : ℝ) : ℂ))⁻¹ * (s - 1)
    field_simp [hs_ne, hα2_ne]

/-- Projection form of the Sherman–Morrison inverse:
$(\Omega_n(\alpha))^{-1} = -\frac{1}{s}\bigl(I + (s - 1)\beta\bigr)$. -/
theorem omegaMatrix_inv_eq_betaProj {α : EuclideanSpace ℂ (Fin n)}
    (hα_ball : α ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (hα_ne : α ≠ 0) :
    (omegaMatrix α)⁻¹ =
      -((Real.sqrt (1 - ‖α‖ ^ 2) : ℂ)⁻¹) •
        ((1 : Matrix (Fin n) (Fin n) ℂ) +
          ((Real.sqrt (1 - ‖α‖ ^ 2) - 1 : ℝ) : ℂ) • betaProj α) := by
  have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα_ball
  have hs_ne : (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg α])).ne'
  have hα2_ne : ((‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hα_ne)).ne'
  rw [omegaMatrix_inv hα_ball hα_ne, betaProj_def]
  simp only [Complex.ofReal_mul, smul_add, smul_smul]
  congr 1
  · congr 1; field_simp [hs_ne, hα2_ne]
  · congr 1; field_simp [hs_ne, hα2_ne]

/-- On $\mathbb{B}^n \setminus \{0\}$, the linear numerator block of `unitBallMobiusLFM α`
coincides with `omegaMatrix α`. -/
theorem unitBallMobiusLFM_A_eq_omegaMatrix {α : EuclideanSpace ℂ (Fin n)}
    (hα_ball : α ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (hα_ne : α ≠ 0) :
    (unitBallMobiusLFM α).A = omegaMatrix α := by
  have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα_ball
  have hs_nonneg : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have h1s_ne : (1 : ℂ) + (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [Real.sqrt_nonneg (1 - ‖α‖ ^ 2)])
  have hα2_ne : ((‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hα_ne)).ne'
  have hs_sq : (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ) ^ 2 = 1 - ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs_nonneg, Complex.ofReal_sub, Complex.ofReal_one]
  have hcoeff : -(((1 + Real.sqrt (1 - ‖α‖ ^ 2) : ℝ)⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (1 - ‖α‖ ^ 2) - 1 : ℝ) : ℂ) / ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub,
      Complex.ofReal_one, eq_div_iff hα2_ne]
    have hα2_eq : ((‖α‖ ^ 2 : ℝ) : ℂ) =
        (1 - (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ)) * (1 + (Real.sqrt (1 - ‖α‖ ^ 2) : ℂ)) := by
      linear_combination hs_sq
    rw [hα2_eq]
    field_simp [h1s_ne]
    ring
  rw [unitBallMobiusLFM_def, omegaMatrix_eq_add_smul_vecMulVec]
  dsimp only
  rw [neg_add, ← neg_smul, ← neg_smul, hcoeff]

end ShermanMorrisonLemma

/-! ### Exact Möbius–Affine Ellipsoid Factorization -/

namespace LinearFractionalMap

section EllipsoidFactorization

variable {n : ℕ}

/-- Canonical shift center $\alpha = -\overline{D}^{-1} C \in \mathbb{C}^n$ such that
$\langle z, C\rangle + D = D (1 - \langle z, \alpha\rangle)$. -/
def ballShift (φ : LinearFractionalMap n) : EuclideanSpace ℂ (Fin n) :=
  -((starRingEnd ℂ φ.D)⁻¹) • φ.C

/-- Unfolded definition of `LinearFractionalMap.ballShift`. -/
theorem ballShift_def (φ : LinearFractionalMap n) :
    φ.ballShift = -((starRingEnd ℂ φ.D)⁻¹) • φ.C := by rfl

/-- Scale parameter $s = \sqrt{\|D\|^2 - \|C\|^2} / \|D\| \in (0, 1]$ associated with `φ`. -/
def ellipsoidScale (φ : LinearFractionalMap n) : ℝ :=
  Real.sqrt (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) / ‖φ.D‖

/-- Unfolded definition of `LinearFractionalMap.ellipsoidScale`. -/
theorem ellipsoidScale_def (φ : LinearFractionalMap n) :
    φ.ellipsoidScale = Real.sqrt (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) / ‖φ.D‖ := by rfl

/-- Smooth case-free stretch matrix $T_\phi = s I + \frac{1}{(1 + s)\|D\|^2} C C^*$, which
coincides with $s I + (1 - s)\frac{C C^*}{\|C\|^2}$ whenever $C \neq 0$ and with $I$ when
$C = 0$. -/
def ellipsoidStretch (φ : LinearFractionalMap n) : Matrix (Fin n) (Fin n) ℂ :=
  (φ.ellipsoidScale : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
    (((((1 + φ.ellipsoidScale) * ‖φ.D‖ ^ 2 : ℝ) : ℂ)⁻¹)) •
      Matrix.vecMulVec φ.C.ofLp (star φ.C.ofLp)

/-- Unfolded definition of `LinearFractionalMap.ellipsoidStretch`. -/
theorem ellipsoidStretch_def (φ : LinearFractionalMap n) :
    φ.ellipsoidStretch =
      (φ.ellipsoidScale : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        (((((1 + φ.ellipsoidScale) * ‖φ.D‖ ^ 2 : ℝ) : ℂ)⁻¹)) •
          Matrix.vecMulVec φ.C.ofLp (star φ.C.ofLp) := by rfl

/-- Cleared ellipsoid center numerator $B \overline{D} - A C$. -/
def ellipsoidCenterNum (φ : LinearFractionalMap n) : EuclideanSpace ℂ (Fin n) :=
  starRingEnd ℂ φ.D • φ.B - WithLp.toLp 2 (φ.A *ᵥ φ.C.ofLp)

/-- Unfolded definition of `LinearFractionalMap.ellipsoidCenterNum`. -/
theorem ellipsoidCenterNum_def (φ : LinearFractionalMap n) :
    φ.ellipsoidCenterNum = starRingEnd ℂ φ.D • φ.B - WithLp.toLp 2 (φ.A *ᵥ φ.C.ofLp) := by rfl

/-- Cleared ellipsoid linear-map numerator $K_\phi = B C^* - A D T_\phi$. -/
def ellipsoidLinearNum (φ : LinearFractionalMap n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec φ.B.ofLp (star φ.C.ofLp) - φ.D • (φ.A * φ.ellipsoidStretch)

/-- Unfolded definition of `LinearFractionalMap.ellipsoidLinearNum`. -/
theorem ellipsoidLinearNum_def (φ : LinearFractionalMap n) :
    φ.ellipsoidLinearNum =
      Matrix.vecMulVec φ.B.ofLp (star φ.C.ofLp) - φ.D • (φ.A * φ.ellipsoidStretch) := by rfl

/-- Center $M_\phi = \frac{B \overline{D} - A C}{\|D\|^2 - \|C\|^2}$ of the image ellipsoid
$\phi(\mathbb{B}^n)$. -/
def ellipsoidCenter (φ : LinearFractionalMap n) : EuclideanSpace ℂ (Fin n) :=
  (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ)⁻¹) • φ.ellipsoidCenterNum

/-- Unfolded definition of `LinearFractionalMap.ellipsoidCenter`. -/
theorem ellipsoidCenter_def (φ : LinearFractionalMap n) :
    φ.ellipsoidCenter = (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ)⁻¹) • φ.ellipsoidCenterNum := by rfl

/-- Linear shape matrix
$L_\phi = \frac{\overline{D}}{D} \frac{B C^* - A D T_\phi}{\|D\|^2 - \|C\|^2}$ such that
$\phi(\phi_\alpha(w)) = L_\phi w + M_\phi$. -/
def ellipsoidLinear (φ : LinearFractionalMap n) : Matrix (Fin n) (Fin n) ℂ :=
  ((starRingEnd ℂ φ.D / φ.D) * (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ)⁻¹)) • φ.ellipsoidLinearNum

/-- Unfolded definition of `LinearFractionalMap.ellipsoidLinear`. -/
theorem ellipsoidLinear_def (φ : LinearFractionalMap n) :
    φ.ellipsoidLinear =
      ((starRingEnd ℂ φ.D / φ.D) * (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ)⁻¹)) •
        φ.ellipsoidLinearNum := by rfl

/-- Phase-scaled bridge between `(φ.ellipsoidLinear, φ.ellipsoidCenter)` and the cleared
numerators `(φ.ellipsoidLinearNum, φ.ellipsoidCenterNum)`. -/
theorem ellipsoidLinear_mulVec_add_center_eq (φ : LinearFractionalMap n)
    (w : EuclideanSpace ℂ (Fin n)) :
    WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + φ.ellipsoidCenter =
      (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ)⁻¹) •
        (φ.ellipsoidCenterNum +
          WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ ((starRingEnd ℂ φ.D / φ.D) • w).ofLp)) := by
  ext i
  have hsmul : ((starRingEnd ℂ φ.D / φ.D) • w).ofLp = (starRingEnd ℂ φ.D / φ.D) • w.ofLp := rfl
  rw [ellipsoidLinear_def, ellipsoidCenter_def, hsmul, Matrix.mulVec_smul]
  simp only [Matrix.smul_mulVec, PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- When `‖φ.C‖ < ‖φ.D‖`, the shift center `φ.ballShift` lies in the open unit ball. -/
theorem ballShift_mem_ball {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    φ.ballShift ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  rw [mem_ball_zero_iff, ballShift_def, norm_smul, norm_neg, norm_inv, Complex.norm_conj,
    inv_mul_eq_div]
  exact (div_lt_one hD_pos).mpr hCD

/-- Under `‖φ.C‖ < ‖φ.D‖`, `φ.ellipsoidScale` equals `√(1 - ‖φ.ballShift‖ ^ 2)`. -/
theorem ellipsoidScale_eq_sqrt_ballShift {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    φ.ellipsoidScale = Real.sqrt (1 - ‖φ.ballShift‖ ^ 2) := by
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  have hnorm : ‖φ.ballShift‖ = ‖φ.C‖ / ‖φ.D‖ := by
    rw [ballShift_def, norm_smul, norm_neg, norm_inv, Complex.norm_conj, inv_mul_eq_div]
  rw [ellipsoidScale_def, hnorm, div_pow,
    show 1 - ‖φ.C‖ ^ 2 / ‖φ.D‖ ^ 2 = (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) / ‖φ.D‖ ^ 2 by
      field_simp [hD_pos.ne'],
    Real.sqrt_div (by nlinarith [norm_nonneg φ.C]), Real.sqrt_sq hD_pos.le]

/-- Under `‖φ.C‖ < ‖φ.D‖`, `φ.ellipsoidScale` is strictly positive. -/
theorem ellipsoidScale_pos {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    0 < φ.ellipsoidScale := by
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  rw [ellipsoidScale_def]
  exact div_pos (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg φ.C])) hD_pos

private lemma ellipsoidScale_sq_mul_norm_D_sq {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    φ.ellipsoidScale ^ 2 * ‖φ.D‖ ^ 2 = ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  have hD2_ne : ‖φ.D‖ ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos.ne'
  rw [ellipsoidScale_def, div_pow, Real.sq_sqrt (by nlinarith [norm_nonneg φ.C]),
    div_mul_cancel₀ _ hD2_ne]

/-- For `φ.C ≠ 0` and `‖φ.C‖ < ‖φ.D‖`, `φ.ellipsoidStretch` coincides with
$s I + (1 - s)\frac{C C^*}{\|C\|^2}$. -/
theorem ellipsoidStretch_eq_of_C_ne_zero {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖)
    (hC : φ.C ≠ 0) :
    φ.ellipsoidStretch =
      (φ.ellipsoidScale : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        ((1 - φ.ellipsoidScale : ℝ) : ℂ) • betaProj φ.C := by
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  have h1s_pos : 0 < 1 + φ.ellipsoidScale := by linarith [ellipsoidScale_pos hCD]
  have hC_pos : 0 < ‖φ.C‖ := norm_pos_iff.mpr hC
  have hs_sq := ellipsoidScale_sq_mul_norm_D_sq hCD
  have hreal : ((1 + φ.ellipsoidScale) * ‖φ.D‖ ^ 2)⁻¹ = (1 - φ.ellipsoidScale) * (‖φ.C‖ ^ 2)⁻¹ := by
    have h1s_ne : 1 + φ.ellipsoidScale ≠ 0 := h1s_pos.ne'
    have hD2_ne : ‖φ.D‖ ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos.ne'
    have hC2_ne : ‖φ.C‖ ^ 2 ≠ 0 := pow_ne_zero 2 hC_pos.ne'
    field_simp [h1s_ne, hD2_ne, hC2_ne]
    nlinarith
  rw [ellipsoidStretch_def, betaProj_def, smul_smul]
  congr 1
  congr 1
  exact_mod_cast hreal

/-- When `φ.C = 0` and `φ.D ≠ 0`, `φ.ellipsoidStretch = 1`. -/
theorem ellipsoidStretch_eq_one_of_C_eq_zero {φ : LinearFractionalMap n} (hC : φ.C = 0)
    (hD : φ.D ≠ 0) :
    φ.ellipsoidStretch = 1 := by
  have hD_pos : 0 < ‖φ.D‖ := norm_pos_iff.mpr hD
  have hs : φ.ellipsoidScale = 1 := by
    rw [ellipsoidScale_def, hC, norm_zero, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq hD_pos.le, div_self hD_pos.ne']
  rw [ellipsoidStretch_def, hs, hC]
  ext i j
  simp

/-- The linear block of `unitBallMobiusLFM φ.ballShift` equals `-φ.ellipsoidStretch` whenever
`‖φ.C‖ < ‖φ.D‖`. -/
theorem unitBallMobiusLFM_ballShift_A {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    (unitBallMobiusLFM φ.ballShift).A = -φ.ellipsoidStretch := by
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  have hD_ne : φ.D ≠ 0 := norm_pos_iff.mp hD_pos
  have hD_sq : ((‖φ.D‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ φ.D * φ.D := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [unitBallMobiusLFM_def, ellipsoidStretch_def, ← ellipsoidScale_eq_sqrt_ballShift hCD]
  dsimp only
  congr 1
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, ballShift_def, PiLp.smul_apply,
    Pi.star_apply, smul_eq_mul, star_mul', star_neg, star_inv₀, Complex.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.ofReal_mul]
  rw [hD_sq]
  have h1s_ne : (1 + φ.ellipsoidScale : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [ellipsoidScale_pos hCD])
  have hcD_ne : starRingEnd ℂ φ.D ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hD_ne
  rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [h1s_ne, hD_ne, hcD_ne]

private lemma denom_ne_zero_of_norm_C_lt_norm_D {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    0 < ‖φ.D‖ ∧ φ.D ≠ 0 ∧ starRingEnd ℂ φ.D ≠ 0 ∧ 0 < ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 ∧
      (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ φ.D) ≠ 0 := by
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  have hD_ne : φ.D ≠ 0 := norm_pos_iff.mp hD_pos
  have hcD_ne : starRingEnd ℂ φ.D ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hD_ne
  have hΔ_pos : 0 < ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by nlinarith [norm_nonneg φ.C]
  exact ⟨hD_pos, hD_ne, hcD_ne, hΔ_pos,
    div_ne_zero (Complex.ofReal_ne_zero.mpr hΔ_pos.ne') hcD_ne⟩

/-- **Exact Matrix Factorization Theorem**: for any `φ` with `‖φ.C‖ < ‖φ.D‖`, multiplying `φ.matrix`
on the right by the Möbius matrix `(unitBallMobiusLFM φ.ballShift).matrix` produces a scalar
multiple of the affine block matrix `fromBlocks φ.ellipsoidLinear φ.ellipsoidCenter 0 1`. -/
theorem matrix_comp_unitBallMobiusLFM_ballShift {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    φ.matrix * (unitBallMobiusLFM φ.ballShift).matrix =
      (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ φ.D) •
        Matrix.fromBlocks φ.ellipsoidLinear
          (Matrix.replicateCol Unit φ.ellipsoidCenter.ofLp) 0 1 := by
  obtain ⟨hD_pos, hD_ne, hcD_ne, hΔ_pos, -⟩ := denom_ne_zero_of_norm_C_lt_norm_D hCD
  have hΔ_ne : ((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  have hD_sq : ((‖φ.D‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ φ.D * φ.D := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hBα : (unitBallMobiusLFM φ.ballShift).B = φ.ballShift := rfl
  have hDα : (unitBallMobiusLFM φ.ballShift).D = 1 := rfl
  have hstarCα : star (unitBallMobiusLFM φ.ballShift).C.ofLp = φ.D⁻¹ • star φ.C.ofLp := by
    ext j
    change star (-φ.ballShift.ofLp j) = _
    simp [ballShift_def]
  have hCT : star φ.C.ofLp ᵥ* φ.ellipsoidStretch = star φ.C.ofLp := by
    have h1s_pos : 0 < 1 + φ.ellipsoidScale := by linarith [ellipsoidScale_pos hCD]
    have hs_sq := ellipsoidScale_sq_mul_norm_D_sq hCD
    have hcoeff : (φ.ellipsoidScale : ℂ) +
        ((((1 + φ.ellipsoidScale) * ‖φ.D‖ ^ 2 : ℝ) : ℂ)⁻¹) * ((‖φ.C‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hreal : φ.ellipsoidScale + ((1 + φ.ellipsoidScale) * ‖φ.D‖ ^ 2)⁻¹ * ‖φ.C‖ ^ 2 = 1 := by
        have h1s_ne : 1 + φ.ellipsoidScale ≠ 0 := h1s_pos.ne'
        have hD2_ne : ‖φ.D‖ ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos.ne'
        field_simp [h1s_ne, hD2_ne]
        nlinarith
      exact_mod_cast hreal
    rw [ellipsoidStretch_def, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, star_dotProduct_self_eq_norm_sq, smul_smul,
      ← add_smul, hcoeff, one_smul]
  rw [matrix_def, matrix_def, Matrix.fromBlocks_multiply, unitBallMobiusLFM_ballShift_A hCD,
    hBα, hDα, hstarCα]
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply,
      smul_eq_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Matrix.smul_apply, ellipsoidLinear_def, ellipsoidLinearNum_def, Matrix.sub_apply,
      Matrix.vecMulVec_apply]
    field_simp [hD_ne, hcD_ne, hΔ_ne]
    ring
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.of_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, mul_one, Matrix.smul_apply, ellipsoidCenter_def,
      ellipsoidCenterNum_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ballShift_def]
    change ∑ x, φ.A i x * (-(starRingEnd ℂ φ.D)⁻¹ * φ.C.ofLp x) + φ.B.ofLp i =
      ((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ φ.D *
        ((((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ)⁻¹) *
          (starRingEnd ℂ φ.D * φ.B.ofLp i - (φ.A *ᵥ φ.C.ofLp) i))
    have hsum : ∑ x, φ.A i x * (-(starRingEnd ℂ φ.D)⁻¹ * φ.C.ofLp x) =
        -(starRingEnd ℂ φ.D)⁻¹ * (φ.A *ᵥ φ.C.ofLp) i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    field_simp [hcD_ne, hΔ_ne]
    ring
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply,
      Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.smul_apply,
      Matrix.zero_apply, mul_zero]
    change -(star φ.C.ofLp ᵥ* φ.ellipsoidStretch) j + φ.D * (φ.D⁻¹ * star φ.C.ofLp j) = 0
    rw [hCT, ← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul, neg_add_cancel]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.of_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, ballShift_def, PiLp.smul_apply]
    have hsum : ∑ x, star φ.C.ofLp x * (-(starRingEnd ℂ φ.D)⁻¹ * φ.C.ofLp x) =
        -(starRingEnd ℂ φ.D)⁻¹ * (star φ.C.ofLp ⬝ᵥ φ.C.ofLp) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, star_dotProduct_self_eq_norm_sq, Complex.ofReal_sub, hD_sq]
    field_simp [hcD_ne]
    ring

/-- Under `‖φ.C‖ < ‖φ.D‖`, the ellipsoid shape matrix `φ.ellipsoidLinear` is invertible if and only
if `φ.matrix` is invertible. -/
theorem isUnit_ellipsoidLinear_iff {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    IsUnit φ.ellipsoidLinear ↔ IsUnit φ.matrix := by
  obtain ⟨-, -, -, -, hscal_ne⟩ := denom_ne_zero_of_norm_C_lt_norm_D hCD
  have hmob_unit : IsUnit (unitBallMobiusLFM φ.ballShift).matrix :=
    isUnit_unitBallMobiusLFM_matrix φ.ballShift (ballShift_mem_ball hCD)
  have hdet_eq : (φ.matrix * (unitBallMobiusLFM φ.ballShift).matrix).det =
      (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ φ.D) ^ (n + 1) *
        φ.ellipsoidLinear.det := by
    rw [matrix_comp_unitBallMobiusLFM_ballShift hCD, Matrix.det_smul, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_unit, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero]
  have hmob_det : (unitBallMobiusLFM φ.ballShift).matrix.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hmob_unit)
  rw [Matrix.det_mul] at hdet_eq
  constructor
  · intro hL hφ0
    rw [hφ0, zero_mul] at hdet_eq
    exact mul_ne_zero (pow_ne_zero (n + 1) hscal_ne) hL hdet_eq.symm
  · intro hφ hL0
    rw [hL0, mul_zero] at hdet_eq
    exact mul_ne_zero hφ hmob_det hdet_eq

/-- Under `‖φ.C‖ < ‖φ.D‖`, composing `φ` with `unitBallMobiusLFM φ.ballShift` yields the exact
affine map `w ↦ φ.ellipsoidLinear *ᵥ w + φ.ellipsoidCenter` on the closed unit ball. -/
theorem apply_comp_unitBallMobiusLFM_ballShift {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
    φ.apply ((unitBallMobiusLFM φ.ballShift).apply w) =
      WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + φ.ellipsoidCenter := by
  have hα : φ.ballShift ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := ballShift_mem_ball hCD
  have hw_dom : w ∈ (unitBallMobiusLFM φ.ballShift).domain :=
    closedBall_subset_domain_unitBallMobiusLFM φ.ballShift hα hw
  have hmob_cl : (unitBallMobiusLFM φ.ballShift).apply w ∈ Metric.closedBall 0 1 :=
    mapsTo_closedBall_unitBallMobiusLFM hα hw
  have hφ_dom : (unitBallMobiusLFM φ.ballShift).apply w ∈ φ.domain :=
    (poleFree_closedBall_iff φ).mpr hCD hmob_cl
  have hcomp := apply_comp hw_dom hφ_dom
  rw [← hcomp.2]
  obtain ⟨-, -, -, -, hc_ne⟩ := denom_ne_zero_of_norm_C_lt_norm_D hCD
  let c : ℂ := ((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ φ.D
  have hc_ne' : c ≠ 0 := hc_ne
  have hmat : (φ.comp (unitBallMobiusLFM φ.ballShift)).matrix =
      c • Matrix.fromBlocks φ.ellipsoidLinear
        (Matrix.replicateCol Unit φ.ellipsoidCenter.ofLp) 0 1 := by
    rw [matrix_comp]
    exact matrix_comp_unitBallMobiusLFM_ballShift hCD
  have hA : (φ.comp (unitBallMobiusLFM φ.ballShift)).A = c • φ.ellipsoidLinear := by
    ext i j
    have hij := congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inl j)
    simpa [matrix_def] using hij
  have hB : (φ.comp (unitBallMobiusLFM φ.ballShift)).B = c • φ.ellipsoidCenter := by
    ext i
    have hi := congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inr ())
    simpa [matrix_def] using hi
  have hC : (φ.comp (unitBallMobiusLFM φ.ballShift)).C = 0 := by
    ext j
    have hj := congr_fun (congr_fun hmat (Sum.inr ())) (Sum.inl j)
    have hconj : starRingEnd ℂ ((φ.comp (unitBallMobiusLFM φ.ballShift)).C j) = 0 := by
      simpa [matrix_def] using hj
    have hconj' := congrArg (starRingEnd ℂ) hconj
    simpa using hconj'
  have hD : (φ.comp (unitBallMobiusLFM φ.ballShift)).D = c := by
    have h := congr_fun (congr_fun hmat (Sum.inr ())) (Sum.inr ())
    simpa [matrix_def] using h
  rw [apply_def, denom_apply, num_apply, hA, hB, hC, hD]
  ext i
  simp [Matrix.smul_mulVec, inv_mul_cancel_left₀ hc_ne']

/-- **Exact Ellipsoid Factorization on $\overline{\mathbb{B}^n}$**: for every $z$ in the closed unit
ball, $\phi(z) = L_\phi \phi_\alpha(z) + M_\phi$. -/
theorem apply_eq_ellipsoid_factorization {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
    φ.apply z =
      WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ ((unitBallMobiusLFM φ.ballShift).apply z).ofLp) +
        φ.ellipsoidCenter := by
  have hα := ballShift_mem_ball hCD
  have hmob_cl := mapsTo_closedBall_unitBallMobiusLFM hα hz
  have hinv :
      (unitBallMobiusLFM φ.ballShift).apply ((unitBallMobiusLFM φ.ballShift).apply z) = z := by
    let ψ := unitBallMobiusLFM φ.ballShift
    have hz_dom : z ∈ ψ.domain := closedBall_subset_domain_unitBallMobiusLFM _ hα hz
    have hmob_dom : ψ.apply z ∈ ψ.domain :=
      closedBall_subset_domain_unitBallMobiusLFM _ hα hmob_cl
    rw [← (apply_comp hz_dom hmob_dom).2]
    let c : ℂ := ((1 - ‖φ.ballShift‖ ^ 2 : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := by
      have hlt : ‖φ.ballShift‖ < 1 := mem_ball_zero_iff.mp hα
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg φ.ballShift])
    have hmat : (ψ.comp ψ).matrix = c • (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ) := by
      rw [matrix_comp]
      exact unitBallMobiusLFM_matrix_mul_self _ hα
    have hcomp_eq :
        ψ.comp ψ = ofMatrix (c • (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ)) := by
      rw [← ofMatrix_matrix (ψ.comp ψ), hmat]
    have hC0 : (ofMatrix (c • (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ))).C = 0 := by
      ext i; simp [ofMatrix_def]
    have hB0 : (ofMatrix (c • (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ))).B = 0 := by
      ext i; simp [ofMatrix_def]
    have hD : (ofMatrix (c • (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ))).D = c := by
      simp [ofMatrix_def]
    have hA : (ofMatrix (c • (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ))).A = c • 1 := by
      ext i j; simp [ofMatrix_def, Matrix.one_apply]
    rw [hcomp_eq, apply_def, denom_apply, num_apply, hC0, hB0, hD, hA,
      inner_zero_left, zero_add, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp [inv_mul_cancel_left₀ hc_ne]
  simpa only [hinv] using apply_comp_unitBallMobiusLFM_ballShift hCD hmob_cl

/-- Exact image of the open unit ball under `φ` with `‖φ.C‖ < ‖φ.D‖`, expressed in terms of
`φ.ellipsoidCenterNum` and `φ.ellipsoidLinearNum`. -/
theorem image_ball_eq_ellipsoid {φ : LinearFractionalMap n} (hCD : ‖φ.C‖ < ‖φ.D‖) :
    φ.apply '' Metric.ball 0 1 =
      (fun u : EuclideanSpace ℂ (Fin n) ↦
        (((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ)⁻¹) •
          (φ.ellipsoidCenterNum + WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ u.ofLp))) ''
        Metric.ball 0 1 := by
  have hα := ballShift_mem_ball hCD
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  let ζ : ℂ := starRingEnd ℂ φ.D / φ.D
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [norm_div, Complex.norm_conj, div_self hD_pos.ne']
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz_cl := Metric.ball_subset_closedBall hz
    rw [apply_eq_ellipsoid_factorization hCD hz_cl, ellipsoidLinear_mulVec_add_center_eq]
    refine ⟨ζ • (unitBallMobiusLFM φ.ballShift).apply z, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, hζ_norm, one_mul]
    exact mem_ball_zero_iff.mp (mapsTo_ball_unitBallMobiusLFM hα hz)
  · rintro ⟨u, hu, rfl⟩
    let w : EuclideanSpace ℂ (Fin n) := ζ⁻¹ • u
    have hw : w ∈ Metric.ball 0 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, hζ_norm, inv_one, one_mul]
      exact mem_ball_zero_iff.mp hu
    refine ⟨(unitBallMobiusLFM φ.ballShift).apply w, mapsTo_ball_unitBallMobiusLFM hα hw, ?_⟩
    rw [apply_comp_unitBallMobiusLFM_ballShift hCD (Metric.ball_subset_closedBall hw),
      ellipsoidLinear_mulVec_add_center_eq]
    have hζw : (starRingEnd ℂ φ.D / φ.D) • w = u := by
      change ζ • (ζ⁻¹ • u) = u
      rw [smul_smul, mul_inv_cancel₀ hζ_ne, one_smul]
    rw [hζw]

end EllipsoidFactorization

/-! ### Repaired Multi-Dimensional Self-Map Criteria -/

section SelfMapCriteria

variable {n : ℕ}

private lemma affine_mapsTo_ball_iff_closedBall_of_ne_zero
    {L : Matrix (Fin n) (Fin n) ℂ} {M : EuclideanSpace ℂ (Fin n)} (hL : L ≠ 0) :
    Set.MapsTo (fun w : EuclideanSpace ℂ (Fin n) ↦ WithLp.toLp 2 (L *ᵥ w.ofLp) + M)
        (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ ≤ 1 → ‖WithLp.toLp 2 (L *ᵥ w.ofLp) + M‖ ≤ 1 := by
  let f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun w ↦ WithLp.toLp 2 (L *ᵥ w.ofLp) + M
  have hf_cont : Continuous f :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin L)).add continuous_const
  constructor
  · intro hmap w hw
    have hw_cl : w ∈ closure (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
      rw [closure_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero, Metric.mem_closedBall,
        dist_zero_right]
      exact hw
    have hsub : f '' closure (Metric.ball 0 1) ⊆ Metric.closedBall 0 1 :=
      (image_closure_subset_closure_image hf_cont).trans <|
        (closure_mono hmap.image_subset).trans <| by
          rw [closure_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero]
    exact mem_closedBall_zero_iff.mp (hsub ⟨w, hw_cl, rfl⟩)
  · intro hle w hw
    rw [mem_ball_zero_iff] at hw ⊢
    have hv_ex : ∃ v : EuclideanSpace ℂ (Fin n), WithLp.toLp 2 (L *ᵥ v.ofLp) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hL
      ext i j
      have hj := congr_arg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i)
        (hall (WithLp.toLp 2 (Pi.single j 1)))
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hj
    obtain ⟨v, hv_ne⟩ := hv_ex
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hv_ne (by simp [hv0])
    let t : ℝ := (1 - ‖w‖) / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hw) (mul_pos two_pos hv_pos)
    have htv_le : ‖(t : ℂ) • v‖ ≤ 1 - ‖w‖ := by
      rw [norm_smul, Complex.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      field_simp [hv_pos.ne']
      linarith
    have hplus_le : ‖w + (t : ℂ) • v‖ ≤ 1 := by
      have := norm_add_le w ((t : ℂ) • v); linarith
    have hminus_le : ‖w - (t : ℂ) • v‖ ≤ 1 := by
      have := norm_sub_le w ((t : ℂ) • v); linarith
    let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (L *ᵥ w.ofLp) + M
    let y : EuclideanSpace ℂ (Fin n) := (t : ℂ) • WithLp.toLp 2 (L *ᵥ v.ofLp)
    have hfx_plus : WithLp.toLp 2 (L *ᵥ (w + (t : ℂ) • v).ofLp) + M = x + y := by
      ext i; simp [x, y, Matrix.mulVec_add, Matrix.mulVec_smul]; ring
    have hfx_minus : WithLp.toLp 2 (L *ᵥ (w - (t : ℂ) • v).ofLp) + M = x - y := by
      ext i; simp [x, y, Matrix.mulVec_sub, Matrix.mulVec_smul]; ring
    have h1 : ‖x + y‖ ≤ 1 := by rw [← hfx_plus]; exact hle _ hplus_le
    have h2 : ‖x - y‖ ≤ 1 := by rw [← hfx_minus]; exact hle _ hminus_le
    have hy_pos : 0 < ‖y‖ := by
      rw [norm_smul, Complex.norm_of_nonneg ht_pos.le]
      exact mul_pos ht_pos (norm_pos_iff.mpr hv_ne)
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) x y
    have hsq_lt : ‖x‖ ^ 2 < 1 := by
      have h1sq : ‖x + y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x + y)]
      have h2sq : ‖x - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - y)]
      nlinarith [sq_pos_of_pos hy_pos]
    nlinarith [norm_nonneg x]

private lemma norm_add_sq_eq_lawOfCosines (x y : EuclideanSpace ℂ (Fin n)) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (inner ℂ x y).re := by
  have h := norm_add_sq (𝕜 := ℂ) x y
  rw [RCLike.re_to_complex] at h
  linarith [sq ‖x + y‖, sq ‖x‖, sq ‖y‖]

private lemma forall_closedBall_affine_iff_sphere (hn : 0 < n)
    (L : Matrix (Fin n) (Fin n) ℂ) (M : EuclideanSpace ℂ (Fin n)) (R : ℝ) (hR : 0 ≤ R) :
    (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ ≤ 1 → ‖M + WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ≤ R) ↔
      (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
        ‖M‖ ^ 2 + ‖WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ^ 2 +
          2 * (inner ℂ M (WithLp.toLp 2 (L *ᵥ w.ofLp))).re ≤ R ^ 2) := by
  constructor
  · intro h w hw
    rw [← norm_add_sq_eq_lawOfCosines]
    have hle := h w hw.le
    nlinarith [norm_nonneg (M + WithLp.toLp 2 (L *ᵥ w.ofLp))]
  · intro hs w hw
    have hs_norm : ∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 →
        ‖M + WithLp.toLp 2 (L *ᵥ u.ofLp)‖ ≤ R := fun u hu ↦ by
      have hsq : ‖M + WithLp.toLp 2 (L *ᵥ u.ofLp)‖ ^ 2 ≤ R ^ 2 := by
        rw [norm_add_sq_eq_lawOfCosines]; exact hs u hu
      nlinarith [norm_nonneg (M + WithLp.toLp 2 (L *ᵥ u.ofLp))]
    by_cases hw0 : w = 0
    · subst hw0
      let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he : ‖e‖ = 1 := by simp [e]
      have hneg : ‖-e‖ = 1 := by rw [norm_neg, he]
      have h1 := hs_norm e he
      have h2 := hs_norm (-e) hneg
      have hmid : (2 : ℂ) • M =
          (M + WithLp.toLp 2 (L *ᵥ e.ofLp)) + (M + WithLp.toLp 2 (L *ᵥ (-e).ofLp)) := by
        ext i; simp [Matrix.mulVec_neg]; ring
      have htri : 2 * ‖M‖ ≤ 2 * R := by
        calc 2 * ‖M‖ = ‖(2 : ℂ) • M‖ := by rw [norm_smul, Complex.norm_ofNat]
          _ ≤ ‖M + WithLp.toLp 2 (L *ᵥ e.ofLp)‖ + ‖M + WithLp.toLp 2 (L *ᵥ (-e).ofLp)‖ := by
            rw [hmid]; exact norm_add_le _ _
          _ ≤ R + R := add_le_add h1 h2
          _ = 2 * R := by ring
      simpa using (by linarith : ‖M‖ ≤ R)
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℂ (Fin n) := ((‖w‖ : ℝ) : ℂ)⁻¹ • w
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_of_nonneg hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
      have h1 := hs_norm u hu
      have h2 := hs_norm (-u) (by rw [norm_neg, hu])
      let a : ℝ := (1 + ‖w‖) / 2
      let b : ℝ := (1 - ‖w‖) / 2
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have hcomb : M + WithLp.toLp 2 (L *ᵥ w.ofLp) =
          (a : ℂ) • (M + WithLp.toLp 2 (L *ᵥ u.ofLp)) +
            (b : ℂ) • (M + WithLp.toLp 2 (L *ᵥ (-u).ofLp)) := by
        have hw_u : w = ((‖w‖ : ℝ) : ℂ) • u := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne'), one_smul]
        have hLw : WithLp.toLp 2 (L *ᵥ w.ofLp) =
            ((‖w‖ : ℝ) : ℂ) • WithLp.toLp 2 (L *ᵥ u.ofLp) := by
          conv_lhs => rw [hw_u]
          ext i
          change (L *ᵥ (((‖w‖ : ℝ) : ℂ) • u.ofLp)) i = _
          rw [Matrix.mulVec_smul]
          rfl
        have hLneg : WithLp.toLp 2 (L *ᵥ (-u).ofLp) = -WithLp.toLp 2 (L *ᵥ u.ofLp) := by
          ext i; change (L *ᵥ (-u.ofLp)) i = _; rw [Matrix.mulVec_neg]; rfl
        rw [hLw, hLneg]
        ext i
        simp only [a, b, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
          Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_ofNat]
        ring
      calc ‖M + WithLp.toLp 2 (L *ᵥ w.ofLp)‖
          ≤ ‖(a : ℂ) • (M + WithLp.toLp 2 (L *ᵥ u.ofLp))‖ +
              ‖(b : ℂ) • (M + WithLp.toLp 2 (L *ᵥ (-u).ofLp))‖ := by
            rw [hcomb]; exact norm_add_le _ _
        _ = a * ‖M + WithLp.toLp 2 (L *ᵥ u.ofLp)‖ + b * ‖M + WithLp.toLp 2 (L *ᵥ (-u).ofLp)‖ := by
            rw [norm_smul, norm_smul, Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb]
        _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
            (mul_le_mul_of_nonneg_left h2 hb)
        _ = R := by dsimp [a, b]; ring

/-- **Repaired Multi-Dimensional Self-Map Criterion (Closed-Ball Form)**: an invertible linear
fractional map `φ` with `‖φ.C‖ < ‖φ.D‖` maps the open unit ball into itself if and only if
$$\|(B \overline{D} - A C) + K_\phi w\| \le \|D\|^2 - \|C\|^2$$
for all $w \in \overline{\mathbb{B}^n}$. -/
theorem selfMap_ball_iff_forall_closedBall {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix)
    (hCD : ‖φ.C‖ < ‖φ.D‖) :
    Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ ≤ 1 →
        ‖φ.ellipsoidCenterNum + WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp)‖ ≤
          ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by
  have hΔ_pos : 0 < ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by nlinarith [norm_nonneg φ.C]
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  let ζ : ℂ := starRingEnd ℂ φ.D / φ.D
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [norm_div, Complex.norm_conj, div_self hD_pos.ne']
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  have hmap_iff : Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
      Set.MapsTo (fun w : EuclideanSpace ℂ (Fin n) ↦
        WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + φ.ellipsoidCenter)
        (Metric.ball 0 1) (Metric.ball 0 1) := by
    have hα := ballShift_mem_ball hCD
    constructor
    · intro hmap w hw
      have hw_mob := mapsTo_ball_unitBallMobiusLFM hα hw
      dsimp only
      rw [← apply_comp_unitBallMobiusLFM_ballShift hCD (Metric.ball_subset_closedBall hw)]
      exact hmap hw_mob
    · intro hmap z hz
      rw [apply_eq_ellipsoid_factorization hCD (Metric.ball_subset_closedBall hz)]
      exact hmap (mapsTo_ball_unitBallMobiusLFM hα hz)
  rw [hmap_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _ w _; simp [Subsingleton.elim (φ.ellipsoidCenterNum + _) 0, hΔ_pos.le]
    · intro _ w _; rw [mem_ball_zero_iff]; simp [Subsingleton.elim _ (0 : EuclideanSpace ℂ (Fin 0))]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hL_ne : φ.ellipsoidLinear ≠ 0 := by
      have hL_unit : IsUnit φ.ellipsoidLinear := (isUnit_ellipsoidLinear_iff hCD).mpr hφ
      intro h0
      have hdet : φ.ellipsoidLinear.det = 0 := by rw [h0, Matrix.det_zero]
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hL_unit) hdet
    rw [affine_mapsTo_ball_iff_closedBall_of_ne_zero hL_ne]
    have hnorm_eq : ∀ w : EuclideanSpace ℂ (Fin n),
        ‖WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + φ.ellipsoidCenter‖ =
          ‖φ.ellipsoidCenterNum + WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ (ζ • w).ofLp)‖ /
            (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) := fun w ↦ by
      rw [ellipsoidLinear_mulVec_add_center_eq, norm_smul, norm_inv,
        Complex.norm_of_nonneg hΔ_pos.le, inv_mul_eq_div]
    constructor
    · intro h u hu
      have hle := h (ζ⁻¹ • u) (by rwa [norm_smul, norm_inv, hζ_norm, inv_one, one_mul])
      rw [hnorm_eq, smul_smul, mul_inv_cancel₀ hζ_ne, one_smul, div_le_one hΔ_pos] at hle
      exact hle
    · intro h w hw
      rw [hnorm_eq, div_le_one hΔ_pos]
      exact h (ζ • w) (by rwa [norm_smul, hζ_norm, one_mul])

/-- **Repaired Multi-Dimensional Self-Map Criterion (Law-of-Cosines Form on $\mathbb{S}^{2n-1}$)**:
for $n > 0$ and invertible `φ` with `‖φ.C‖ < ‖φ.D‖`, `φ` maps $\mathbb{B}^n$ into itself if and
only if for every unit vector $w$ (`‖w‖ = 1`),
$$\|B\overline{D} - AC\|^2 + \|K_\phi w\|^2 + 2\,\mathrm{Re}\langle B\overline{D} - AC, K_\phi w
\rangle \le (\|D\|^2 - \|C\|^2)^2.$$ -/
theorem selfMap_ball_iff_forall_sphere (hn : 0 < n) {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (hCD : ‖φ.C‖ < ‖φ.D‖) :
    Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
        ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp)‖ ^ 2 +
          2 * (inner ℂ φ.ellipsoidCenterNum (WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp))).re ≤
            (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 := by
  have hΔ_nonneg : 0 ≤ ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by nlinarith [norm_nonneg φ.C]
  rw [selfMap_ball_iff_forall_closedBall hφ hCD]
  exact forall_closedBall_affine_iff_sphere hn φ.ellipsoidLinearNum φ.ellipsoidCenterNum _ hΔ_nonneg

/-- Phase-maximized form of the repaired multi-dimensional self-map criterion: for $n > 0$ and
invertible `φ` with `‖φ.C‖ < ‖φ.D‖`, `φ` maps $\mathbb{B}^n$ into itself if and only if for every
unit vector $w$ (`‖w‖ = 1`),
$$\|B\overline{D} - AC\|^2 + \|K_\phi w\|^2 + 2\,\|\langle B\overline{D} - AC, K_\phi w\rangle\|
\le (\|D\|^2 - \|C\|^2)^2.$$ -/
theorem selfMap_ball_iff_forall_sphere_abs (hn : 0 < n) {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (hCD : ‖φ.C‖ < ‖φ.D‖) :
    Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
        ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp)‖ ^ 2 +
          2 * ‖inner ℂ φ.ellipsoidCenterNum (WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp))‖ ≤
            (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 := by
  rw [selfMap_ball_iff_forall_sphere hn hφ hCD]
  constructor
  · intro h w hw
    let z : ℂ := inner ℂ φ.ellipsoidCenterNum (WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp))
    by_cases hz : z = 0
    · simpa [z, hz] using h w hw
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : ℂ := (‖z‖ : ℂ) / z
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_div, Complex.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
      have hspec := h (u • w) (by rw [norm_smul, hu_norm, hw, mul_one])
      have hvec : WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ (u • w).ofLp) =
          u • WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp) := by
        ext i; change (φ.ellipsoidLinearNum *ᵥ (u • w.ofLp)) i = _; rw [Matrix.mulVec_smul]; rfl
      rw [hvec, norm_smul, hu_norm, one_mul, inner_smul_right] at hspec
      have huz : u * z = (‖z‖ : ℂ) := by dsimp only [u]; field_simp [hz]
      simpa only [z, huz, Complex.ofReal_re] using hspec
  · intro h w hw
    have hre : (inner ℂ φ.ellipsoidCenterNum
        (WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp))).re ≤
        ‖inner ℂ φ.ellipsoidCenterNum (WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp))‖ :=
      Complex.re_le_norm _
    linarith [h w hw]

/-- **Repaired Linear-Case Criterion**: an invertible affine map $z \mapsto Az + B$ (`C = 0, D = 1`)
maps $\mathbb{B}^n$ into itself if and only if for all unit vectors $w$ (`‖w‖ = 1`),
$$\|B\|^2 + \|A w\|^2 + 2\,\mathrm{Re}\langle B, A w\rangle \le 1.$$ -/
theorem selfMap_ball_linear_iff (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A)
    (B : EuclideanSpace ℂ (Fin n)) :
    Set.MapsTo (fun z : EuclideanSpace ℂ (Fin n) ↦ WithLp.toLp 2 (A *ᵥ z.ofLp) + B)
        (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
        ‖B‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ w.ofLp)‖ ^ 2 +
          2 * (inner ℂ B (WithLp.toLp 2 (A *ᵥ w.ofLp))).re ≤ 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hA_ne : A ≠ 0 := by
    intro h0
    have hdet : A.det = 0 := by rw [h0, Matrix.det_zero]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hA) hdet
  rw [affine_mapsTo_ball_iff_closedBall_of_ne_zero hA_ne]
  simpa only [add_comm, one_pow] using forall_closedBall_affine_iff_sphere hn A B 1 zero_le_one

end SelfMapCriteria

end LinearFractionalMap

end

end Papers.arxiv_2310_00787
