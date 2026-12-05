module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Optimality of Split Covariance Intersection
   Fusion", arXiv:2307.14741, https://arxiv.org/abs/2307.14741. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14741.MatrixCalculus
public import Papers.arxiv_2307_14741.Model
public import Mathlib.Analysis.Matrix.Order

/-!
# Bar–Shalom–Campo Fusion and Minimal Volume of Conservative Bounds

This module formalizes the Bar–Shalom–Campo optimal linear fusion for a fixed cross-covariance,
its alternative covariance and Woodbury precision representations, compactness and continuity over
the split-admissible cross-covariance set, and the minimal quadratic form `g` and minimal volume
`V^*` circumscribed by every conservative bound (`arXiv:2307.14741`, Sections 2 and 4, and
Appendix A.1).

## Main declarations

* `Papers.arxiv_2307_14741.barShalomR`, `Papers.arxiv_2307_14741.barShalomGainA`,
  `Papers.arxiv_2307_14741.barShalomGainB`, `Papers.arxiv_2307_14741.barShalomMSE`:
  Bar–Shalom–Campo innovation covariance `R`, optimal gains `(K_A^*, K_B^*)`, and MSE matrix
  `C_F^*`, with unbiasedness (`isUnbiasedGains_barShalomGains`) and Loewner optimality
  (`fusedMSE_sub_barShalomMSE_eq`, `barShalomMSE_le_fusedMSE`).
* `Papers.arxiv_2307_14741.barShalomMSE_eq_sub_A`,
  `Papers.arxiv_2307_14741.barShalomMSE_eq_sub_B`,
  `Papers.arxiv_2307_14741.barShalomMSE_eq_add_AB`,
  `Papers.arxiv_2307_14741.barShalomMSE_zero_eq`: alternative covariance forms and the
  uncorrelated Information Filter limit `(C_A⁻¹ + C_B⁻¹)⁻¹`.
* `Papers.arxiv_2307_14741.barShalomInfo`,
  `Papers.arxiv_2307_14741.barShalomInfo_eq_woodbury_B`,
  `Papers.arxiv_2307_14741.barShalomInfo_eq_woodbury_A`: precision matrix `M_F^*` and its
  Woodbury expansions.
* `Papers.arxiv_2307_14741.isCompact_admissibleSplit`,
  `Papers.arxiv_2307_14741.nonempty_admissibleSplit`,
  `Papers.arxiv_2307_14741.continuousOn_barShalomInfo`: compactness, nonemptiness, and
  continuity of `barShalomInfo` on `admissibleSplit P_A P_B`.
* `Papers.arxiv_2307_14741.minQuadForm`, `Papers.arxiv_2307_14741.minimalVolume`,
  `Papers.arxiv_2307_14741.le_minQuadForm_of_conservative`,
  `Papers.arxiv_2307_14741.minimalVolume_subset_ellipsoid`,
  `Papers.arxiv_2307_14741.minimalVolume_subset_ellipsoid_iff_le_minQuadForm`: minimal
  quadratic form `g`, minimal volume `V^*`, and containment in every conservative ellipsoid.

## Source correspondence

* Section 2 (Background), eqs. (3a)–(3c): `barShalomMSE_eq_sub_A`, `barShalomGainA`,
  `barShalomGainB`, `barShalomR`, `barShalomMSE_zero_eq`.
* Section 4 (Minimal volume of conservative upper-bounds), Lemma 4, eqs. (15)–(21), Lemma 5,
  eqs. (24a)–(24c), and Woodbury step in Proof of Theorem 8: `barShalomMSE_le_fusedMSE`,
  `barShalomMSE_eq_sub_A`,
  `barShalomMSE_eq_sub_B`, `barShalomMSE_eq_add_AB`, `barShalomInfo_eq_woodbury_B`,
  `barShalomInfo_eq_woodbury_A`, `minQuadForm`, `minimalVolume`, `minimalVolume_subset_ellipsoid`.
* Appendix A.1: `fusedMSE_sub_barShalomMSE_eq`.

## Formalization Notes

* Proof of Theorem 8, Case 1 (`cros_optimality_2023.tex`):
  the displayed Woodbury identity for `M_F^*(P_AB)` writes a `-` sign before
  `(I - B(1) P_AB^T) R_B⁻¹ (I - P_AB B(1))`; applying the subtractive Woodbury identity
  (`woodbury_sub`) to `barShalomMSE_eq_sub_B` yields a `+` sign, formalized in
  `barShalomInfo_eq_woodbury_B`.
-/

@[expose] public section

namespace Papers.arxiv_2307_14741

open Matrix Topology
open scoped MatrixOrder

noncomputable section

section BarShalomAlgebra

variable {ι : Type*}

/-- Innovation covariance `R = C_A + C_B - P_AB - P_ABᵀ` in the Bar–Shalom–Campo formula. -/
def barShalomR (C_A C_B P_AB : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  C_A + C_B - P_AB - P_ABᵀ

theorem barShalomR_def (C_A C_B P_AB : Matrix ι ι ℝ) :
    barShalomR C_A C_B P_AB = C_A + C_B - P_AB - P_ABᵀ := rfl

theorem barShalomR_isSymm {C_A C_B P_AB : Matrix ι ι ℝ} (hA : C_A.IsSymm) (hB : C_B.IsSymm) :
    (barShalomR C_A C_B P_AB).IsSymm := by
  rw [Matrix.IsSymm, barShalomR_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_transpose, hA.eq, hB.eq]
  abel

section FintypeAlgebra

variable [Fintype ι] [DecidableEq ι]

/-- Factorization `barShalomR C_A C_B P_AB = fusedMSE C_A C_B P_AB 1 (-1)`. -/
theorem barShalomR_eq_fusedMSE (C_A C_B P_AB : Matrix ι ι ℝ) :
    barShalomR C_A C_B P_AB = fusedMSE C_A C_B P_AB 1 (-1) := by
  rw [barShalomR_def, fusedMSE_def]
  simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  abel

/-- Block congruence `P_A + P_B - P_AB - P_ABᵀ = [1 | -1] * [P_A P_AB; P_ABᵀ P_B] * [1 | -1]ᵀ`. -/
theorem barShalomR_eq_fromCols_mul (C_A C_B P_AB : Matrix ι ι ℝ) :
    barShalomR C_A C_B P_AB =
      Matrix.fromCols (1 : Matrix ι ι ℝ) (-1) * Matrix.fromBlocks C_A P_AB P_ABᵀ C_B *
        (Matrix.fromCols (1 : Matrix ι ι ℝ) (-1))ᵀ := by
  rw [barShalomR_eq_fusedMSE, fusedMSE_eq_fromCols_mul]

private lemma posSemidef_submatrix_inl {m n : Type*} {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (h : (Matrix.fromBlocks A B C D).PosSemidef) :
    A.PosSemidef :=
  h.submatrix Sum.inl

private lemma posSemidef_submatrix_inr {m n : Type*} {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (h : (Matrix.fromBlocks A B C D).PosSemidef) :
    D.PosSemidef :=
  h.submatrix Sum.inr

end FintypeAlgebra

section FiniteAlgebra

variable [Finite ι]

theorem barShalomR_posSemidef {C_A C_B P_AB : Matrix ι ι ℝ}
    (hBlk : (Matrix.fromBlocks C_A P_AB P_ABᵀ C_B).PosSemidef) :
    (barShalomR C_A C_B P_AB).PosSemidef := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [barShalomR_eq_fusedMSE]
  exact posSemidef_fusedMSE hBlk

theorem barShalomR_posDef_of_posDef_block {C_A C_B P_AB : Matrix ι ι ℝ}
    (hBlk : (Matrix.fromBlocks C_A P_AB P_ABᵀ C_B).PosDef) :
    (barShalomR C_A C_B P_AB).PosDef := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [barShalomR_eq_fromCols_mul]
  have hinj :
      Function.Injective (Matrix.fromCols (1 : Matrix ι ι ℝ) (-1 : Matrix ι ι ℝ)).vecMul := by
    intro x y hxy
    ext j
    have h := congrFun hxy (Sum.inl j)
    simpa [Matrix.vecMul, Matrix.fromCols, dotProduct, Matrix.one_apply] using h
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hBlk.mul_mul_conjTranspose_same
      (B := Matrix.fromCols (1 : Matrix ι ι ℝ) (-1 : Matrix ι ι ℝ)) hinj

theorem barShalomR_posDef_of_split {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hQ : (Q_A + Q_B).PosDef) (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    (barShalomR (P_A + Q_A) (P_B + Q_B) P_AB).PosDef := by
  have heq : barShalomR (P_A + Q_A) (P_B + Q_B) P_AB =
      barShalomR P_A P_B P_AB + (Q_A + Q_B) := by
    simp only [barShalomR_def]
    abel
  rw [heq]
  exact hQ.posSemidef_add (barShalomR_posSemidef ((mem_admissibleSplit_iff P_A P_B P_AB).mp hPAB))

theorem barShalomR_posDef {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    (barShalomR (P_A + Q_A) (P_B + Q_B) P_AB).PosDef :=
  barShalomR_posDef_of_split (hQA.add hQB) hPAB

end FiniteAlgebra

section FintypeGainsAndMSE

variable [Fintype ι] [DecidableEq ι]

/-- Optimal first gain `K_A^* = (C_B - P_ABᵀ) * R⁻¹` in the Bar–Shalom–Campo formula. -/
def barShalomGainA (C_A C_B P_AB : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (C_B - P_ABᵀ) * (barShalomR C_A C_B P_AB)⁻¹

theorem barShalomGainA_def (C_A C_B P_AB : Matrix ι ι ℝ) :
    barShalomGainA C_A C_B P_AB = (C_B - P_ABᵀ) * (barShalomR C_A C_B P_AB)⁻¹ := rfl

/-- Optimal second gain `K_B^* = (C_A - P_AB) * R⁻¹` in the Bar–Shalom–Campo formula. -/
def barShalomGainB (C_A C_B P_AB : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (C_A - P_AB) * (barShalomR C_A C_B P_AB)⁻¹

theorem barShalomGainB_def (C_A C_B P_AB : Matrix ι ι ℝ) :
    barShalomGainB C_A C_B P_AB = (C_A - P_AB) * (barShalomR C_A C_B P_AB)⁻¹ := rfl

theorem isUnbiasedGains_barShalomGains {C_A C_B P_AB : Matrix ι ι ℝ}
    (hR : IsUnit (barShalomR C_A C_B P_AB)) :
    IsUnbiasedGains (barShalomGainA C_A C_B P_AB) (barShalomGainB C_A C_B P_AB) := by
  rw [isUnbiasedGains_iff, barShalomGainA_def, barShalomGainB_def, ← Matrix.add_mul]
  have hsum : (C_B - P_ABᵀ) + (C_A - P_AB) = barShalomR C_A C_B P_AB := by
    rw [barShalomR_def]
    abel
  rw [hsum]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR)

theorem barShalomGainB_eq_one_sub {C_A C_B P_AB : Matrix ι ι ℝ}
    (hR : IsUnit (barShalomR C_A C_B P_AB)) :
    barShalomGainB C_A C_B P_AB = 1 - barShalomGainA C_A C_B P_AB :=
  eq_sub_of_add_eq' (isUnbiasedGains_barShalomGains hR).add_eq_one

/-- Optimal fused MSE matrix `C_F^*(P_AB) = C_F(K^*, P_AB)` for a fixed cross-covariance. -/
def barShalomMSE (C_A C_B P_AB : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fusedMSE C_A C_B P_AB (barShalomGainA C_A C_B P_AB) (barShalomGainB C_A C_B P_AB)

theorem barShalomMSE_def (C_A C_B P_AB : Matrix ι ι ℝ) :
    barShalomMSE C_A C_B P_AB =
      fusedMSE C_A C_B P_AB (barShalomGainA C_A C_B P_AB) (barShalomGainB C_A C_B P_AB) := rfl

theorem barShalomMSE_isSymm {C_A C_B P_AB : Matrix ι ι ℝ} (hA : C_A.IsSymm) (hB : C_B.IsSymm) :
    (barShalomMSE C_A C_B P_AB).IsSymm :=
  fusedMSE_symm hA hB

private lemma fusedMSE_eq_quadA {C_A C_B P_AB K_A K_B : Matrix ι ι ℝ}
    (hK : IsUnbiasedGains K_A K_B) :
    fusedMSE C_A C_B P_AB K_A K_B =
      K_A * barShalomR C_A C_B P_AB * K_Aᵀ - K_A * (C_B - P_AB) - (C_B - P_ABᵀ) * K_Aᵀ + C_B := by
  have hKB : K_B = 1 - K_A := eq_sub_of_add_eq' hK.add_eq_one
  rw [fusedMSE_def, barShalomR_def, hKB, Matrix.transpose_sub, Matrix.transpose_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul]
  abel

private lemma fusedMSE_eq_quadB {C_A C_B P_AB K_A K_B : Matrix ι ι ℝ}
    (hK : IsUnbiasedGains K_A K_B) :
    fusedMSE C_A C_B P_AB K_A K_B =
      K_B * barShalomR C_A C_B P_AB * K_Bᵀ - K_B * (C_A - P_ABᵀ) - (C_A - P_AB) * K_Bᵀ + C_A := by
  have hKA : K_A = 1 - K_B := eq_sub_of_add_eq hK.add_eq_one
  rw [fusedMSE_def, barShalomR_def, hKA, Matrix.transpose_sub, Matrix.transpose_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul]
  abel

/-- Alternative covariance form `C_F^*(P_AB) = C_A - (C_A - P_AB) R⁻¹ (C_A - P_ABᵀ)`. -/
theorem barShalomMSE_eq_sub_A {C_A C_B P_AB : Matrix ι ι ℝ}
    (hR : IsUnit (barShalomR C_A C_B P_AB)) :
    barShalomMSE C_A C_B P_AB =
      C_A - (C_A - P_AB) * (barShalomR C_A C_B P_AB)⁻¹ * (C_A - P_ABᵀ) := by
  rw [barShalomMSE_def, fusedMSE_eq_quadB (isUnbiasedGains_barShalomGains hR)]
  have hKR : barShalomGainB C_A C_B P_AB * barShalomR C_A C_B P_AB = C_A - P_AB := by
    rw [barShalomGainB_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR), Matrix.mul_one]
  rw [hKR]
  have hcancel : (C_A - P_AB) * (barShalomGainB C_A C_B P_AB)ᵀ -
      barShalomGainB C_A C_B P_AB * (C_A - P_ABᵀ) -
      (C_A - P_AB) * (barShalomGainB C_A C_B P_AB)ᵀ + C_A =
      C_A - barShalomGainB C_A C_B P_AB * (C_A - P_ABᵀ) := by abel
  rw [hcancel, barShalomGainB_def, Matrix.mul_assoc]

/-- Alternative covariance form `C_F^*(P_AB) = C_B - (C_B - P_ABᵀ) R⁻¹ (C_B - P_AB)`. -/
theorem barShalomMSE_eq_sub_B {C_A C_B P_AB : Matrix ι ι ℝ}
    (hR : IsUnit (barShalomR C_A C_B P_AB)) :
    barShalomMSE C_A C_B P_AB =
      C_B - (C_B - P_ABᵀ) * (barShalomR C_A C_B P_AB)⁻¹ * (C_B - P_AB) := by
  rw [barShalomMSE_def, fusedMSE_eq_quadA (isUnbiasedGains_barShalomGains hR)]
  have hKR : barShalomGainA C_A C_B P_AB * barShalomR C_A C_B P_AB = C_B - P_ABᵀ := by
    rw [barShalomGainA_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR), Matrix.mul_one]
  rw [hKR]
  have hcancel : (C_B - P_ABᵀ) * (barShalomGainA C_A C_B P_AB)ᵀ -
      barShalomGainA C_A C_B P_AB * (C_B - P_AB) -
      (C_B - P_ABᵀ) * (barShalomGainA C_A C_B P_AB)ᵀ + C_B =
      C_B - barShalomGainA C_A C_B P_AB * (C_B - P_AB) := by abel
  rw [hcancel, barShalomGainA_def, Matrix.mul_assoc]

/-- Alternative covariance form `C_F^*(P_AB) = P_AB + (C_A - P_AB) R⁻¹ (C_B - P_AB)`. -/
theorem barShalomMSE_eq_add_AB {C_A C_B P_AB : Matrix ι ι ℝ}
    (hR : IsUnit (barShalomR C_A C_B P_AB)) :
    barShalomMSE C_A C_B P_AB =
      P_AB + (C_A - P_AB) * (barShalomR C_A C_B P_AB)⁻¹ * (C_B - P_AB) := by
  rw [barShalomMSE_eq_sub_B hR]
  have hsum : (C_B - P_ABᵀ) + (C_A - P_AB) = barShalomR C_A C_B P_AB := by
    rw [barShalomR_def]
    abel
  have hadd : (C_B - P_ABᵀ) * (barShalomR C_A C_B P_AB)⁻¹ * (C_B - P_AB) +
      (C_A - P_AB) * (barShalomR C_A C_B P_AB)⁻¹ * (C_B - P_AB) = C_B - P_AB := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, hsum,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR), Matrix.one_mul]
  have hsub : (C_B - P_ABᵀ) * (barShalomR C_A C_B P_AB)⁻¹ * (C_B - P_AB) =
      (C_B - P_AB) - (C_A - P_AB) * (barShalomR C_A C_B P_AB)⁻¹ * (C_B - P_AB) :=
    eq_sub_of_add_eq hadd
  rw [hsub]
  abel

/-- Completing-the-square identity for the Bar–Shalom–Campo optimality lemma. -/
theorem fusedMSE_sub_barShalomMSE_eq {C_A C_B P_AB K_A K_B : Matrix ι ι ℝ}
    (hR : IsUnit (barShalomR C_A C_B P_AB)) (hK : IsUnbiasedGains K_A K_B) :
    fusedMSE C_A C_B P_AB K_A K_B - barShalomMSE C_A C_B P_AB =
      (K_A - barShalomGainA C_A C_B P_AB) * barShalomR C_A C_B P_AB *
        (K_Aᵀ - (barShalomR C_A C_B P_AB)⁻¹ * (C_B - P_AB)) := by
  let _ : Invertible (barShalomR C_A C_B P_AB) := hR.invertible
  let R := barShalomR C_A C_B P_AB
  let S := C_B - P_ABᵀ
  let S' := C_B - P_AB
  calc fusedMSE C_A C_B P_AB K_A K_B - barShalomMSE C_A C_B P_AB
      = (K_A * R * K_Aᵀ - K_A * S' - S * K_Aᵀ + C_B) - (C_B - S * R⁻¹ * S') := by
          rw [fusedMSE_eq_quadA hK, barShalomMSE_eq_sub_B hR]
    _ = K_A * R * K_Aᵀ - K_A * S' - S * K_Aᵀ + S * R⁻¹ * S' := by abel
    _ = (K_A * R - S) * (K_Aᵀ - R⁻¹ * S') := by
          conv_rhs =>
            rw [Matrix.sub_mul, Matrix.mul_sub (K_A * R), Matrix.mul_sub S,
              Matrix.mul_assoc K_A R (R⁻¹ * S'), ← Matrix.mul_assoc R R⁻¹ S',
              Matrix.mul_inv_of_invertible, Matrix.one_mul, ← Matrix.mul_assoc S R⁻¹ S']
          abel
    _ = (K_A - S * R⁻¹) * R * (K_Aᵀ - R⁻¹ * S') := by
          conv_rhs =>
            rw [Matrix.sub_mul, Matrix.mul_assoc S R⁻¹ R, Matrix.inv_mul_of_invertible,
              Matrix.mul_one]

/-- Bar–Shalom–Campo Loewner optimality for arbitrary symmetric covariances with positive
semidefinite invertible innovation `R`. -/
theorem barShalomMSE_le_fusedMSE {C_A C_B P_AB K_A K_B : Matrix ι ι ℝ}
    (hA : C_A.IsSymm) (hB : C_B.IsSymm) (hR : (barShalomR C_A C_B P_AB).PosSemidef)
    (hRu : IsUnit (barShalomR C_A C_B P_AB)) (hK : IsUnbiasedGains K_A K_B) :
    barShalomMSE C_A C_B P_AB ≤ fusedMSE C_A C_B P_AB K_A K_B := by
  rw [Matrix.le_iff, fusedMSE_sub_barShalomMSE_eq hRu hK]
  have hRs : (barShalomR C_A C_B P_AB).IsSymm := barShalomR_isSymm hA hB
  have htrans : (K_A - barShalomGainA C_A C_B P_AB)ᵀ =
      K_Aᵀ - (barShalomR C_A C_B P_AB)⁻¹ * (C_B - P_AB) := by
    rw [barShalomGainA_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_transpose, hRs.inv.eq, hB.eq]
  rw [← htrans]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hR.mul_mul_conjTranspose_same (K_A - barShalomGainA C_A C_B P_AB)

/-- Bar–Shalom–Campo Loewner optimality specialized to split covariances. -/
theorem barShalomMSE_le_fusedMSE_of_split {P_A Q_A P_B Q_B P_AB K_A K_B : Matrix ι ι ℝ}
    (hQA : Q_A.PosSemidef) (hQB : Q_B.PosSemidef) (hQ : (Q_A + Q_B).PosDef)
    (hPAB : P_AB ∈ admissibleSplit P_A P_B) (hK : IsUnbiasedGains K_A K_B) :
    barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB ≤
      fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B := by
  have hBlk := (mem_admissibleSplit_iff P_A P_B P_AB).mp hPAB
  have hPAs : P_A.IsSymm := (posSemidef_submatrix_inl hBlk).isHermitian.isSymm
  have hPBs : P_B.IsSymm := (posSemidef_submatrix_inr hBlk).isHermitian.isSymm
  have hCAs : (P_A + Q_A).IsSymm := hPAs.add hQA.isHermitian.isSymm
  have hCBs : (P_B + Q_B).IsSymm := hPBs.add hQB.isHermitian.isSymm
  have hR : (barShalomR (P_A + Q_A) (P_B + Q_B) P_AB).PosDef :=
    barShalomR_posDef_of_split hQ hPAB
  exact barShalomMSE_le_fusedMSE hCAs hCBs hR.posSemidef hR.isUnit hK

/-- Bar–Shalom–Campo Loewner optimality when both uncorrelated parts are positive definite. -/
theorem barShalomMSE_le_fusedMSE_of_posDef_split {P_A Q_A P_B Q_B P_AB K_A K_B : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hPAB : P_AB ∈ admissibleSplit P_A P_B)
    (hK : IsUnbiasedGains K_A K_B) :
    barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB ≤
      fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B :=
  barShalomMSE_le_fusedMSE_of_split hQA.posSemidef hQB.posSemidef (hQA.add hQB) hPAB hK

/-- Uncorrelated specialization (`P_AB = 0`): Bar–Shalom–Campo fusion recovers the Information
Filter covariance `(C_A⁻¹ + C_B⁻¹)⁻¹`. -/
theorem barShalomMSE_zero_eq {C_A C_B : Matrix ι ι ℝ} (hCA : C_A.PosDef) (hCB : C_B.PosDef) :
    barShalomMSE C_A C_B 0 = (C_A⁻¹ + C_B⁻¹)⁻¹ := by
  have hR : IsUnit (barShalomR C_A C_B 0) := by
    simpa [barShalomR_def] using (hCA.add hCB).isUnit
  rw [barShalomMSE_eq_sub_A hR]
  simp only [barShalomR_def, Matrix.transpose_zero, sub_zero]
  rw [← hCA.parallelSum_eq_sub_quadOverLin hCB, hCA.parallelSum_eq_inv_add_inv hCB]

end FintypeGainsAndMSE

end BarShalomAlgebra

section InfoAndWoodbury

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive definiteness of the Bar–Shalom–Campo MSE matrix under split covariances with
positive-definite uncorrelated components. -/
theorem barShalomMSE_posDef_of_split {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    (barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB).PosDef := by
  have hR : (barShalomR (P_A + Q_A) (P_B + Q_B) P_AB).PosDef :=
    barShalomR_posDef hQA hQB hPAB
  exact posDef_fusedMSE_of_split ((mem_admissibleSplit_iff P_A P_B P_AB).mp hPAB) hQA hQB
    (isUnbiasedGains_barShalomGains hR.isUnit)

/-- Precision matrix `M_F^*(P_AB) = C_F^*(P_AB)⁻¹` of the Bar–Shalom–Campo optimal fusion. -/
def barShalomInfo (C_A C_B P_AB : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (barShalomMSE C_A C_B P_AB)⁻¹

theorem barShalomInfo_def (C_A C_B P_AB : Matrix ι ι ℝ) :
    barShalomInfo C_A C_B P_AB = (barShalomMSE C_A C_B P_AB)⁻¹ := rfl

theorem barShalomInfo_isSymm {C_A C_B P_AB : Matrix ι ι ℝ} (hA : C_A.IsSymm) (hB : C_B.IsSymm) :
    (barShalomInfo C_A C_B P_AB).IsSymm :=
  (barShalomMSE_isSymm hA hB).inv

theorem barShalomInfo_posDef_of_split {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    (barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB).PosDef :=
  (barShalomMSE_posDef_of_split hQA hQB hPAB).inv

/-- Woodbury precision identity (Case 1 form): for split covariances with `Q_A, Q_B > 0` and
`P_AB ∈ admissibleSplit P_A P_B`, the Schur complement `R_B = C_A - P_AB C_B⁻¹ P_ABᵀ` is positive
definite and `M_F^*(P_AB) = C_B⁻¹ + (1 - C_B⁻¹ P_ABᵀ) R_B⁻¹ (1 - P_AB C_B⁻¹)`. -/
theorem barShalomInfo_eq_woodbury_B {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    let C_A := P_A + Q_A
    let C_B := P_B + Q_B
    let R_B := C_A - P_AB * C_B⁻¹ * P_ABᵀ
    R_B.PosDef ∧
      barShalomInfo C_A C_B P_AB =
        C_B⁻¹ + (1 - C_B⁻¹ * P_ABᵀ) * R_B⁻¹ * (1 - P_AB * C_B⁻¹) := by
  intro C_A C_B R_B
  have hBlk := (mem_admissibleSplit_iff P_A P_B P_AB).mp hPAB
  have hPB : P_B.PosSemidef := posSemidef_submatrix_inr hBlk
  have hCB : C_B.PosDef := Matrix.PosDef.posSemidef_add hPB hQB
  have hleB : P_B ≤ C_B := Matrix.le_iff.mpr (by
    simp only [C_B, add_sub_cancel_left]
    exact hQB.posSemidef)
  have hBlkB : (Matrix.fromBlocks P_A P_AB P_ABᵀ C_B).PosSemidef :=
    (mem_admissibleGeneral_iff P_A C_B P_AB).mp
      (admissibleSplit_subset_admissibleGeneral le_rfl hleB hPAB)
  have hschur : P_AB * C_B⁻¹ * P_ABᵀ ≤ P_A :=
    (posSemidef_fromBlocks_iff_mul_inv_transpose_le hCB).mp hBlkB
  have hRB : R_B.PosDef := by
    have heq : R_B = (P_A - P_AB * C_B⁻¹ * P_ABᵀ) + Q_A := by simp only [R_B, C_A]; abel
    rw [heq]
    exact Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hschur) hQA
  have hR : (barShalomR C_A C_B P_AB).PosDef := barShalomR_posDef hQA hQB hPAB
  let _ : Invertible (barShalomR C_A C_B P_AB) := hR.isUnit.invertible
  let _ : Invertible C_B := hCB.isUnit.invertible
  have hD_eq : (barShalomR C_A C_B P_AB)⁻¹⁻¹ - (C_B - P_AB) * C_B⁻¹ * (C_B - P_ABᵀ) = R_B := by
    rw [Matrix.inv_inv_of_invertible (barShalomR C_A C_B P_AB)]
    have hmul : (C_B - P_AB) * C_B⁻¹ * (C_B - P_ABᵀ) =
        C_B - P_ABᵀ - P_AB + P_AB * C_B⁻¹ * P_ABᵀ := by
      rw [Matrix.sub_mul, Matrix.mul_inv_of_invertible, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_assoc P_AB C_B⁻¹, Matrix.inv_mul_of_invertible, Matrix.mul_one]
      abel
    rw [hmul, barShalomR_def]
    simp only [R_B]
    abel
  have hD : IsUnit ((barShalomR C_A C_B P_AB)⁻¹⁻¹ - (C_B - P_AB) * C_B⁻¹ * (C_B - P_ABᵀ)) := by
    rw [hD_eq]
    exact hRB.isUnit
  refine ⟨hRB, ?_⟩
  rw [barShalomInfo_def, barShalomMSE_eq_sub_B hR.isUnit,
    woodbury_sub (C_B - P_ABᵀ) (C_B - P_AB) hCB.isUnit hR.inv.isUnit hD, hD_eq]
  have hU : C_B⁻¹ * (C_B - P_ABᵀ) = 1 - C_B⁻¹ * P_ABᵀ := by
    rw [Matrix.mul_sub, Matrix.inv_mul_of_invertible]
  have hV : (C_B - P_AB) * C_B⁻¹ = 1 - P_AB * C_B⁻¹ := by
    rw [Matrix.sub_mul, Matrix.mul_inv_of_invertible]
  calc C_B⁻¹ + C_B⁻¹ * (C_B - P_ABᵀ) * R_B⁻¹ * (C_B - P_AB) * C_B⁻¹
      = C_B⁻¹ + (C_B⁻¹ * (C_B - P_ABᵀ)) * R_B⁻¹ * ((C_B - P_AB) * C_B⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = C_B⁻¹ + (1 - C_B⁻¹ * P_ABᵀ) * R_B⁻¹ * (1 - P_AB * C_B⁻¹) := by rw [hU, hV]

/-- Woodbury precision identity (Case 2 form): for split covariances with `Q_A, Q_B > 0` and
`P_AB ∈ admissibleSplit P_A P_B`, the Schur complement `R_A = C_B - P_ABᵀ C_A⁻¹ P_AB` is positive
definite and `M_F^*(P_AB) = C_A⁻¹ + (1 - C_A⁻¹ P_AB) R_A⁻¹ (1 - P_ABᵀ C_A⁻¹)`. -/
theorem barShalomInfo_eq_woodbury_A {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    let C_A := P_A + Q_A
    let C_B := P_B + Q_B
    let R_A := C_B - P_ABᵀ * C_A⁻¹ * P_AB
    R_A.PosDef ∧
      barShalomInfo C_A C_B P_AB =
        C_A⁻¹ + (1 - C_A⁻¹ * P_AB) * R_A⁻¹ * (1 - P_ABᵀ * C_A⁻¹) := by
  intro C_A C_B R_A
  have hBlk := (mem_admissibleSplit_iff P_A P_B P_AB).mp hPAB
  have hPA : P_A.PosSemidef := posSemidef_submatrix_inl hBlk
  have hCA : C_A.PosDef := Matrix.PosDef.posSemidef_add hPA hQA
  have hleA : P_A ≤ C_A := Matrix.le_iff.mpr (by
    simp only [C_A, add_sub_cancel_left]
    exact hQA.posSemidef)
  have hBlkA : (Matrix.fromBlocks C_A P_AB P_ABᵀ P_B).PosSemidef :=
    (mem_admissibleGeneral_iff C_A P_B P_AB).mp
      (admissibleSplit_subset_admissibleGeneral hleA le_rfl hPAB)
  have hschur : P_ABᵀ * C_A⁻¹ * P_AB ≤ P_B := by
    have hq := (hCA.posSemidef_fromBlocks_iff_quadOverLin_le P_AB P_B).mp
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hBlkA)
    simpa only [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial] using hq
  have hRA : R_A.PosDef := by
    have heq : R_A = (P_B - P_ABᵀ * C_A⁻¹ * P_AB) + Q_B := by simp only [R_A, C_B]; abel
    rw [heq]
    exact Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hschur) hQB
  have hR : (barShalomR C_A C_B P_AB).PosDef := barShalomR_posDef hQA hQB hPAB
  let _ : Invertible (barShalomR C_A C_B P_AB) := hR.isUnit.invertible
  let _ : Invertible C_A := hCA.isUnit.invertible
  have hD_eq : (barShalomR C_A C_B P_AB)⁻¹⁻¹ - (C_A - P_ABᵀ) * C_A⁻¹ * (C_A - P_AB) = R_A := by
    rw [Matrix.inv_inv_of_invertible (barShalomR C_A C_B P_AB)]
    have hmul : (C_A - P_ABᵀ) * C_A⁻¹ * (C_A - P_AB) =
        C_A - P_AB - P_ABᵀ + P_ABᵀ * C_A⁻¹ * P_AB := by
      rw [Matrix.sub_mul, Matrix.mul_inv_of_invertible, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_assoc P_ABᵀ C_A⁻¹, Matrix.inv_mul_of_invertible, Matrix.mul_one]
      abel
    rw [hmul, barShalomR_def]
    simp only [R_A]
    abel
  have hD : IsUnit ((barShalomR C_A C_B P_AB)⁻¹⁻¹ - (C_A - P_ABᵀ) * C_A⁻¹ * (C_A - P_AB)) := by
    rw [hD_eq]
    exact hRA.isUnit
  refine ⟨hRA, ?_⟩
  rw [barShalomInfo_def, barShalomMSE_eq_sub_A hR.isUnit,
    woodbury_sub (C_A - P_AB) (C_A - P_ABᵀ) hCA.isUnit hR.inv.isUnit hD, hD_eq]
  have hU : C_A⁻¹ * (C_A - P_AB) = 1 - C_A⁻¹ * P_AB := by
    rw [Matrix.mul_sub, Matrix.inv_mul_of_invertible]
  have hV : (C_A - P_ABᵀ) * C_A⁻¹ = 1 - P_ABᵀ * C_A⁻¹ := by
    rw [Matrix.sub_mul, Matrix.mul_inv_of_invertible]
  calc C_A⁻¹ + C_A⁻¹ * (C_A - P_AB) * R_A⁻¹ * (C_A - P_ABᵀ) * C_A⁻¹
      = C_A⁻¹ + (C_A⁻¹ * (C_A - P_AB)) * R_A⁻¹ * ((C_A - P_ABᵀ) * C_A⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = C_A⁻¹ + (1 - C_A⁻¹ * P_AB) * R_A⁻¹ * (1 - P_ABᵀ * C_A⁻¹) := by rw [hU, hV]

end InfoAndWoodbury

section CompactnessAndContinuity

variable {ι : Type*}

/-- Compactness of the split-admissible cross-covariance set `admissibleSplit P_A P_B`. -/
theorem isCompact_admissibleSplit [Finite ι] (P_A P_B : Matrix ι ι ℝ) :
    IsCompact (admissibleSplit P_A P_B) := by
  rw [admissibleSplit_def]
  exact isCompact_setOf_fromBlocks_posSemidef P_A P_B

/-- Nonemptiness of `admissibleSplit P_A P_B` when `P_A, P_B` are positive semidefinite. -/
theorem nonempty_admissibleSplit [Finite ι] {P_A P_B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) :
    (admissibleSplit P_A P_B).Nonempty :=
  ⟨0, zero_mem_admissibleSplit hPA hPB⟩

private lemma continuous_matrix_adjugate [Fintype ι] [DecidableEq ι] :
    Continuous (adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp_rw [Matrix.adjugate_apply]
  refine Continuous.matrix_det ?_
  refine continuous_pi fun r => continuous_pi fun c => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hr : r = j
  · subst hr
    simpa only [↓reduceIte] using continuous_const
  · simp only [hr, ↓reduceIte]
    exact (continuous_apply c).comp (continuous_apply r)

private lemma continuousOn_matrix_inv_comp [Fintype ι] [DecidableEq ι] {X : Type*}
    [TopologicalSpace X] {f : X → Matrix ι ι ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hdet : ∀ x ∈ s, (f x).det ≠ 0) :
    ContinuousOn (fun x => (f x)⁻¹) s := by
  have heq : (fun x => (f x)⁻¹) = fun x => (f x).det⁻¹ • (f x).adjugate := by
    ext x i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (ContinuousOn.inv₀ (continuous_id.matrix_det.comp_continuousOn hf) hdet).smul
    (continuous_matrix_adjugate.comp_continuousOn hf)

private lemma continuousOn_finset_sum_local {X κ : Type*} [TopologicalSpace X]
    {u : Finset κ} {f : κ → X → ℝ} {s : Set X}
    (hf : ∀ k ∈ u, ContinuousOn (f k) s) :
    ContinuousOn (fun x => ∑ k ∈ u, f k x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a u ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).add
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma continuous_matrix_mul_comp [Fintype ι] {X : Type*} [TopologicalSpace X]
    {f g : X → Matrix ι ι ℝ} {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x * g x) s := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuousOn_finset_sum_local fun k _ => ?_
  exact ((continuousOn_pi.mp (continuousOn_pi.mp hf i)) k).mul
    ((continuousOn_pi.mp (continuousOn_pi.mp hg k)) j)

/-- Continuity of the Bar–Shalom–Campo precision matrix `P_AB ↦ M_F^*(P_AB)` on
`admissibleSplit P_A P_B` when `Q_A, Q_B > 0`. -/
theorem continuousOn_barShalomInfo [Fintype ι] [DecidableEq ι] {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) :
    ContinuousOn (fun P_AB => barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB)
      (admissibleSplit P_A P_B) := by
  let C_A := P_A + Q_A
  let C_B := P_B + Q_B
  have hcontId : ContinuousOn (fun P_AB : Matrix ι ι ℝ => P_AB) (admissibleSplit P_A P_B) :=
    continuousOn_id
  have hcontT : ContinuousOn (fun P_AB : Matrix ι ι ℝ => P_ABᵀ) (admissibleSplit P_A P_B) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      ((continuous_apply i).comp (continuous_apply j)).continuousOn
  have hcontR : ContinuousOn (fun P_AB => barShalomR C_A C_B P_AB) (admissibleSplit P_A P_B) := by
    simp only [barShalomR_def]
    exact ((continuousOn_const.sub hcontId).sub hcontT)
  have hdetR : ∀ P_AB ∈ admissibleSplit P_A P_B, (barShalomR C_A C_B P_AB).det ≠ 0 :=
    fun P_AB hP => (barShalomR_posDef hQA hQB hP).det_pos.ne'
  have hcontRinv : ContinuousOn (fun P_AB => (barShalomR C_A C_B P_AB)⁻¹)
      (admissibleSplit P_A P_B) :=
    continuousOn_matrix_inv_comp hcontR hdetR
  have hcontKA : ContinuousOn (fun P_AB => barShalomGainA C_A C_B P_AB)
      (admissibleSplit P_A P_B) :=
    continuous_matrix_mul_comp (continuousOn_const.sub hcontT) hcontRinv
  have hcontKB : ContinuousOn (fun P_AB => barShalomGainB C_A C_B P_AB)
      (admissibleSplit P_A P_B) :=
    continuous_matrix_mul_comp (continuousOn_const.sub hcontId) hcontRinv
  have hcontKAt : ContinuousOn (fun P_AB => (barShalomGainA C_A C_B P_AB)ᵀ)
      (admissibleSplit P_A P_B) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (continuousOn_pi.mp (continuousOn_pi.mp hcontKA j)) i
  have hcontKBt : ContinuousOn (fun P_AB => (barShalomGainB C_A C_B P_AB)ᵀ)
      (admissibleSplit P_A P_B) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (continuousOn_pi.mp (continuousOn_pi.mp hcontKB j)) i
  have hcontMSE : ContinuousOn (fun P_AB => barShalomMSE C_A C_B P_AB)
      (admissibleSplit P_A P_B) := by
    simp only [barShalomMSE_def, fusedMSE_def]
    exact (((continuous_matrix_mul_comp (continuous_matrix_mul_comp hcontKA continuousOn_const)
        hcontKAt).add
      (continuous_matrix_mul_comp (continuous_matrix_mul_comp hcontKA hcontId) hcontKBt)).add
      (continuous_matrix_mul_comp (continuous_matrix_mul_comp hcontKB hcontT) hcontKAt)).add
      (continuous_matrix_mul_comp (continuous_matrix_mul_comp hcontKB continuousOn_const) hcontKBt)
  have hdetMSE : ∀ P_AB ∈ admissibleSplit P_A P_B, (barShalomMSE C_A C_B P_AB).det ≠ 0 :=
    fun P_AB hP => (barShalomMSE_posDef_of_split hQA hQB hP).det_pos.ne'
  simpa only [barShalomInfo_def] using continuousOn_matrix_inv_comp hcontMSE hdetMSE

end CompactnessAndContinuity

section MinimalVolume

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Minimal precision quadratic form
`g(x) = inf_{P_AB ∈ A_Split} xᵀ M_F^*(P_AB) x`. -/
def minQuadForm (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  sInf ((fun P_AB => x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x) ''
    admissibleSplit P_A P_B)

theorem minQuadForm_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (x : ι → ℝ) :
    minQuadForm P_A Q_A P_B Q_B x =
      sInf ((fun P_AB => x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x) ''
        admissibleSplit P_A P_B) := rfl

/-- Minimal volume `V^* = ⋃_{P_AB ∈ A_Split} E(C_F^*(P_AB))` contained in every conservative
bound's ellipsoid. -/
def minimalVolume (P_A Q_A P_B Q_B : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  ⋃ P_AB ∈ admissibleSplit P_A P_B, ellipsoid (barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB)

theorem minimalVolume_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) :
    minimalVolume P_A Q_A P_B Q_B =
      ⋃ P_AB ∈ admissibleSplit P_A P_B,
        ellipsoid (barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB) := rfl

@[simp, grind =]
theorem mem_minimalVolume_iff (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ∈ minimalVolume P_A Q_A P_B Q_B ↔
      ∃ P_AB ∈ admissibleSplit P_A P_B,
        x ∈ ellipsoid (barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB) := by
  simp [minimalVolume_def]

private lemma continuousOn_quadForm_barShalomInfo {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (x : ι → ℝ) :
    ContinuousOn (fun P_AB => x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x)
      (admissibleSplit P_A P_B) := by
  have hcont := continuousOn_barShalomInfo (P_A := P_A) (P_B := P_B) hQA hQB
  simp only [dotProduct, Matrix.mulVec]
  refine continuousOn_finset_sum_local fun i _ => continuousOn_const.mul ?_
  refine continuousOn_finset_sum_local fun j _ => ?_
  exact ((continuousOn_pi.mp (continuousOn_pi.mp hcont i)) j).mul continuousOn_const

private lemma bddBelow_image_barShalomInfo {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (x : ι → ℝ) :
    BddBelow ((fun P_AB => x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x) ''
      admissibleSplit P_A P_B) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P_AB, hPAB, rfl⟩
  exact by simpa only [star_trivial] using
    (barShalomInfo_posDef_of_split hQA hQB hPAB).posSemidef.dotProduct_mulVec_nonneg x

/-- Attainment of the minimum defining `g(x)` on `admissibleSplit P_A P_B`. -/
theorem exists_mem_admissibleSplit_minQuadForm_eq {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef)
    (x : ι → ℝ) :
    ∃ P_AB ∈ admissibleSplit P_A P_B,
      minQuadForm P_A Q_A P_B Q_B x =
        x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x := by
  obtain ⟨y, hy, hle⟩ :=
    ((isCompact_admissibleSplit P_A P_B).image_of_continuousOn
      (continuousOn_quadForm_barShalomInfo hQA hQB x)).exists_isLeast
        ((nonempty_admissibleSplit hPA hPB).image _)
  rcases hy with ⟨P_AB, hPAB, rfl⟩
  exact ⟨P_AB, hPAB, IsLeast.csInf_eq ⟨⟨P_AB, hPAB, rfl⟩, hle⟩⟩

theorem minQuadForm_le {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hPAB : P_AB ∈ admissibleSplit P_A P_B) (x : ι → ℝ) :
    minQuadForm P_A Q_A P_B Q_B x ≤
      x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x :=
  csInf_le (bddBelow_image_barShalomInfo hQA hQB x) ⟨P_AB, hPAB, rfl⟩

theorem le_minQuadForm_iff {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef)
    (x : ι → ℝ) (r : ℝ) :
    r ≤ minQuadForm P_A Q_A P_B Q_B x ↔
      ∀ P_AB ∈ admissibleSplit P_A P_B,
        r ≤ x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x := by
  rw [minQuadForm_def, le_csInf_iff (bddBelow_image_barShalomInfo hQA hQB x)
    ((nonempty_admissibleSplit hPA hPB).image _)]
  exact ⟨fun h P_AB hP => h _ ⟨P_AB, hP, rfl⟩, by rintro h _ ⟨P_AB, hP, rfl⟩; exact h P_AB hP⟩

@[simp]
theorem minQuadForm_zero (P_A Q_A P_B Q_B : Matrix ι ι ℝ) :
    minQuadForm P_A Q_A P_B Q_B 0 = 0 := by
  rw [minQuadForm_def]
  simp only [zero_dotProduct]
  by_cases hne : (admissibleSplit P_A P_B).Nonempty
  · rw [Set.Nonempty.image_const hne, csInf_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]

theorem minQuadForm_pos {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) :
    0 < minQuadForm P_A Q_A P_B Q_B x := by
  obtain ⟨P_AB, hPAB, heq⟩ := exists_mem_admissibleSplit_minQuadForm_eq hPA hPB hQA hQB x
  rw [heq]
  exact by simpa only [star_trivial] using
    (barShalomInfo_posDef_of_split hQA hQB hPAB).dotProduct_mulVec_pos hx

theorem minQuadForm_nonneg {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef)
    (x : ι → ℝ) :
    0 ≤ minQuadForm P_A Q_A P_B Q_B x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (minQuadForm_pos hPA hPB hQA hQB hx).le

private lemma sInf_image_mul_of_pos {a : ℝ} (ha : 0 < a) (S : Set ℝ) :
    sInf ((fun r => a * r) '' S) = a * sInf S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddBelow S
    · have hbdd' : BddBelow ((fun r => a * r) '' S) := by
        obtain ⟨m, hm⟩ := hbdd
        exact ⟨a * m, by rintro _ ⟨r, hr, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hr) ha.le⟩
      apply le_antisymm
      · refine (div_le_iff₀' ha).mp ?_
        refine le_csInf hne fun r hr => (div_le_iff₀' ha).mpr ?_
        exact csInf_le hbdd' ⟨r, hr, rfl⟩
      · refine le_csInf (hne.image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd hr) ha.le
    · have hbdd' : ¬ BddBelow ((fun r => a * r) '' S) := by
        rintro ⟨m, hm⟩
        refine hbdd ⟨a⁻¹ * m, fun r hr => ?_⟩
        have h1 : m ≤ a * r := hm ⟨r, hr, rfl⟩
        calc a⁻¹ * m ≤ a⁻¹ * (a * r) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
          _ = r := inv_mul_cancel_left₀ ha.ne' r
      rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hbdd', mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty, mul_zero]

theorem minQuadForm_smul (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    minQuadForm P_A Q_A P_B Q_B (t • x) = t ^ 2 * minQuadForm P_A Q_A P_B Q_B x := by
  by_cases ht : t = 0
  · subst ht; simp
  have hquad : ∀ P_AB,
      (t • x) ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ (t • x) =
        t ^ 2 * (x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x) := by
    intro P_AB
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq]
    ring
  rw [minQuadForm_def, minQuadForm_def]
  simp_rw [hquad]
  have himg :
      (fun P_AB => t ^ 2 * (x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x)) ''
        admissibleSplit P_A P_B =
      (fun r => t ^ 2 * r) ''
        ((fun P_AB => x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x) ''
          admissibleSplit P_A P_B) := by
    ext r
    simp only [Set.mem_image]
    exact ⟨fun ⟨P, hP, hr⟩ => ⟨_, ⟨P, hP, rfl⟩, hr⟩,
      fun ⟨_, ⟨P, hP, rfl⟩, hr⟩ => ⟨P, hP, hr⟩⟩
  rw [himg, sInf_image_mul_of_pos (sq_pos_of_ne_zero ht)]

/-- Sublevel-set characterization `V^* = {x | g(x) ≤ 1}` of the minimal volume. -/
theorem minimalVolume_eq_setOf_minQuadForm_le {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) :
    minimalVolume P_A Q_A P_B Q_B = {x | minQuadForm P_A Q_A P_B Q_B x ≤ 1} := by
  ext x
  rw [mem_minimalVolume_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P_AB, hPAB, hx⟩
    rw [mem_ellipsoid_iff] at hx
    exact (minQuadForm_le hQA hQB hPAB x).trans hx
  · intro hx
    obtain ⟨P_AB, hPAB, heq⟩ := exists_mem_admissibleSplit_minQuadForm_eq hPA hPB hQA hQB x
    exact ⟨P_AB, hPAB, by rwa [mem_ellipsoid_iff, ← barShalomInfo_def, ← heq]⟩

/-- For any conservative fusion `(K_A, K_B, B_F)`, `xᵀ B_F⁻¹ x ≤ g(x)` for all `x`. -/
theorem le_minQuadForm_of_conservative {P_A Q_A P_B Q_B K_A K_B B_F : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef)
    (hCons : IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F) (x : ι → ℝ) :
    x ⬝ᵥ B_F⁻¹ *ᵥ x ≤ minQuadForm P_A Q_A P_B Q_B x := by
  rw [le_minQuadForm_iff hPA hPB hQA hQB]
  intro P_AB hPAB
  have hle1 : barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB ≤
      fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B :=
    barShalomMSE_le_fusedMSE_of_posDef_split hQA hQB hPAB hCons.1
  have hle : barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB ≤ B_F :=
    hle1.trans (hCons.2.2 P_AB hPAB)
  have hinv : B_F⁻¹ ≤ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB :=
    (posDef_inv_le_inv_iff (barShalomMSE_posDef_of_split hQA hQB hPAB) hCons.2.1).mpr hle
  have hBinvSym : B_F⁻¹.IsSymm := hCons.2.1.inv.isHermitian.isSymm
  have hMinfSym : (barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB).IsSymm :=
    (barShalomInfo_posDef_of_split hQA hQB hPAB).isHermitian.isSymm
  exact (le_iff_dotProduct_mulVec_of_isSymm hBinvSym hMinfSym).mp hinv x

/-- Containment `V^* ⊆ E(B)` holds iff `xᵀ B⁻¹ x ≤ g(x)` for all `x`. -/
theorem minimalVolume_subset_ellipsoid_iff_le_minQuadForm {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) :
    minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B ↔
      ∀ x, x ⬝ᵥ B⁻¹ *ᵥ x ≤ minQuadForm P_A Q_A P_B Q_B x := by
  rw [minimalVolume_def, Set.iUnion₂_subset_iff]
  have hBinvSym : B⁻¹.IsSymm := hB.inv.isHermitian.isSymm
  constructor
  · intro h x
    rw [le_minQuadForm_iff hPA hPB hQA hQB]
    intro P_AB hPAB
    have hinv : B⁻¹ ≤ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB :=
      (ellipsoid_subset_ellipsoid_iff_inv_le (barShalomMSE_posDef_of_split hQA hQB hPAB) hB).mp
        (h P_AB hPAB)
    have hMinfSym : (barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB).IsSymm :=
      (barShalomInfo_posDef_of_split hQA hQB hPAB).isHermitian.isSymm
    exact (le_iff_dotProduct_mulVec_of_isSymm hBinvSym hMinfSym).mp hinv x
  · intro h P_AB hPAB
    refine (ellipsoid_subset_ellipsoid_iff_inv_le
      (barShalomMSE_posDef_of_split hQA hQB hPAB) hB).mpr ?_
    have hMinfSym : (barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB).IsSymm :=
      (barShalomInfo_posDef_of_split hQA hQB hPAB).isHermitian.isSymm
    rw [← barShalomInfo_def, le_iff_dotProduct_mulVec_of_isSymm hBinvSym hMinfSym]
    intro x
    exact (h x).trans (minQuadForm_le hQA hQB hPAB x)

/-- Minimal volume lemma: every conservative bound's ellipsoid contains `V^*`. -/
theorem minimalVolume_subset_ellipsoid {P_A Q_A P_B Q_B K_A K_B B_F : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef)
    (hCons : IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F) :
    minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B_F :=
  (minimalVolume_subset_ellipsoid_iff_le_minQuadForm hPA hPB hQA hQB hCons.2.1).mpr
    (le_minQuadForm_of_conservative hPA hPB hQA hQB hCons)

end MinimalVolume

end

end Papers.arxiv_2307_14741
