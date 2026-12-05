module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh and Hamid Reza Moradi,
   "Numerical radius bounds via the Euclidean operator radius and norm", arXiv:2310.03966 (v1),
   https://arxiv.org/abs/2310.03966. Original paper copyright (c) 2023 Mohammad Sababheh and Hamid
   Reza Moradi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.Modulus
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockIdentities
import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.BlockCartesian
import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.Invariance
import Papers.arxiv_2310_03966.EuclideanRadiusBounds

/-!
# Numerical Radius Bounds and Real-Part Estimates

Formalization in Lean under standard Lean axioms of the first part of Section 2.4 ("Applications
towards the numerical radius", lines 621–802) of Mohammad Sababheh and Hamid Reza Moradi,
*Numerical radius bounds via the Euclidean operator radius and norm* (`arXiv:2310.03966v1`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2310_03966`:
- `numericalRadius_sq_le_half_opNorm_sq_add_half_sq`: Dragomir's quadratic numerical radius bound
  `w(T) ^ 2 ≤ (1 / 2) * ‖T‖ ^ 2 + (1 / 2) * w(T ^ 2)`.
- `numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq`,
  `numericalRadius_eq_half_sqrt_cartesian_of_isStarNormal`, and
  `half_sqrt_cartesian_modulus_sq_le_half_opNorm_sq_add_half_sq`: Cartesian modulus-square
  numerical radius bound, normal sharpness (`= ‖T‖`), and refinement of Dragomir's bound.
- `numericalRadius_blockOp_offDiag_sq_le_max_cartesian` and
  `numericalRadius_blockOp_offDiag_sq_eq_of_isStarNormal`: off-diagonal `2 × 2` block numerical
  radius bound via Cartesian moduli and normal sharpness when `B = A†`.
- `numericalRadius_add_sq_le_sqrt_fourth_cartesian`, `norm_realPart_sq_le_quarter_sqrt_cartesian`,
  `norm_cartesianSlice_sq_le_quarter_sqrt_cartesian`, and
  `numericalRadius_le_half_sqrt_cartesian_of_norm_realPart_sq_le`: sum-of-operators numerical
  radius bound, real-part bound, Cartesian-slice bound, and phase-rotation recovery of the
  Cartesian modulus-square numerical radius bound.

## Source correspondence

`main.tex` (`arXiv:2310.03966v1`, Section 2.4, lines 621–802):
- Corollary 2.2 (`\label{8}`, eq. `\eqref{eq_upper_bound_2}`, lines 622–629) →
  `numericalRadius_sq_le_half_opNorm_sq_add_half_sq`.
- Corollary 2.3 (`\label{9}`, eq. `\eqref{18}`, lines 674–680) and Remark (i)–(ii)
  (lines 682–695) → `numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq`,
  `numericalRadius_eq_half_sqrt_cartesian_of_isStarNormal`,
  `half_sqrt_cartesian_modulus_sq_le_half_opNorm_sq_add_half_sq`.
- Corollary 2.4 (`\label{19}`, lines 719–728) and Remark `\label{rem_main_block}` (i)
  (line 734) → `numericalRadius_blockOp_offDiag_sq_le_max_cartesian`,
  `numericalRadius_blockOp_offDiag_sq_eq_of_isStarNormal`.
- Proposition 2.1 (`\label{13}`, eq. `\eqref{16}`, lines 772–797) and Remark (lines 798–800) →
  `numericalRadius_add_sq_le_sqrt_fourth_cartesian`, `norm_realPart_sq_le_quarter_sqrt_cartesian`,
  `norm_cartesianSlice_sq_le_quarter_sqrt_cartesian`,
  `numericalRadius_le_half_sqrt_cartesian_of_norm_realPart_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_03966

open InnerProductSpace ContinuousLinearMap PaperLib.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

/-! ### Shared Algebraic and Normal-Operator Helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma comp_self_eq_sq (T : H →L[ℂ] H) : T ∘L T = T ^ 2 := by rw [sq, mul_def]

private lemma norm_modulus_sq_eq_opNorm_sq (T : H →L[ℂ] H) : ‖T.modulus ^ 2‖ = ‖T‖ ^ 2 := by
  rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint,
    CStarRing.norm_star_mul_self, ← sq]

private lemma norm_modulus_adjoint_sq_eq_opNorm_sq (T : H →L[ℂ] H) :
    ‖(T†).modulus ^ 2‖ = ‖T‖ ^ 2 := by
  rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, ← mul_def, ← star_eq_adjoint,
    CStarRing.norm_self_mul_star, ← sq]

private lemma norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = √2 := by
  have h := Complex.norm_add_mul_I 1 1
  rwa [Complex.ofReal_one, one_mul, show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num] at h

private lemma modulus_smul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (B : H →L[ℂ] H) :
    (u • B).modulus = B.modulus := by
  refine eq_modulus_iff.mpr ⟨(u • B).isPositive_modulus, ?_⟩
  rw [modulus_comp_modulus, adjoint.map_smulₛₗ, comp_smul, smul_comp,
    smul_smul, mul_comm u _, Complex.conj_mul', hu, ← Complex.ofReal_pow, one_pow,
    Complex.ofReal_one, one_smul]

private lemma modulus_adjoint_smul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (B : H →L[ℂ] H) :
    ((u • B)†).modulus = (B†).modulus := by
  rw [adjoint.map_smulₛₗ]
  exact modulus_smul_of_norm_eq_one (by simpa using hu) (B†)

private lemma numericalRadius_eq_opNorm_of_normal (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius = ‖T‖ := by
  refine le_antisymm T.numericalRadius_le_opNorm ?_
  calc ‖T‖ = (‖T‖₊ : ℝ) := rfl
    _ = (‖T‖₊ : ENNReal).toReal := (ENNReal.coe_toReal ‖T‖₊).symm
    _ = (spectralRadius ℂ T).toReal := by rw [IsStarNormal.spectralRadius_eq_nnNorm T]
    _ ≤ T.numericalRadius := T.toReal_spectralRadius_le_numericalRadius

private lemma modulus_adjoint_eq_of_normal (T : H →L[ℂ] H) [IsStarNormal T] :
    (T†).modulus = T.modulus := by
  refine eq_modulus_iff.mpr ⟨(T†).isPositive_modulus, ?_⟩
  rw [modulus_comp_modulus, adjoint_adjoint, ← mul_def, ← mul_def, ← star_eq_adjoint,
    IsStarNormal.star_comm_self.eq]

private lemma numericalRadius_sq_of_normal (T : H →L[ℂ] H) [IsStarNormal T] :
    (T ^ 2).numericalRadius = ‖T‖ ^ 2 := by
  have hcomm : Commute (star T) T := IsStarNormal.star_comm_self
  have : IsStarNormal (T ^ 2) := ⟨by rw [star_pow]; exact (hcomm.pow_left 2).pow_right 2⟩
  have hnorm : ‖T ^ 2‖ = ‖T‖ ^ 2 := by
    have h1 : ‖T ^ 2‖ ^ 2 = ‖star (T ^ 2) * (T ^ 2)‖ := by rw [sq, CStarRing.norm_star_mul_self]
    have h2 : star (T ^ 2) * (T ^ 2) = (star T * T) * (star T * T) :=
      calc star (T ^ 2) * (T ^ 2)
          = (star T * star T) * (T * T) := by rw [star_pow, sq, sq]
        _ = star T * ((star T * T) * T) := by rw [mul_assoc, ← mul_assoc (star T) T T]
        _ = star T * ((T * star T) * T) := by rw [hcomm.eq]
        _ = (star T * T) * (star T * T) := by simp only [mul_assoc]
    have h3 : ‖(star T * T) * (star T * T)‖ = (‖T‖ ^ 2) ^ 2 := by
      rw [(IsSelfAdjoint.star_mul_self T).norm_mul_self, CStarRing.norm_star_mul_self, ← sq]
    rw [h2, h3] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp h1
  rw [numericalRadius_eq_opNorm_of_normal (T ^ 2), hnorm]

private lemma numericalRadius_modulus_sq_add_I_smul_adjoint_of_normal
    (T : H →L[ℂ] H) [IsStarNormal T] :
    (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius = √2 * ‖T‖ ^ 2 := by
  rw [modulus_adjoint_eq_of_normal T,
    show T.modulus ^ 2 + Complex.I • T.modulus ^ 2 =
      ((1 : ℂ) + Complex.I) • (T.modulus ^ 2) by rw [add_smul, one_smul],
    numericalRadius_smul, norm_one_add_I,
    (T.isSelfAdjoint_modulus.pow 2).numericalRadius_eq_opNorm, norm_modulus_sq_eq_opNorm_sq]

end Helpers

/-! ### Dragomir's Quadratic Numerical Radius Bound (Corollary 2.2) -/

section Corollary22

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Dragomir's quadratic numerical radius bound**: for every bounded linear operator
`T : H →L[ℂ] H` on a complete complex Hilbert space,
`T.numericalRadius ^ 2 ≤ (1 / 2) * ‖T‖ ^ 2 + (1 / 2) * (T ^ 2).numericalRadius`. -/
theorem numericalRadius_sq_le_half_opNorm_sq_add_half_sq (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤ (1 / 2) * ‖T‖ ^ 2 + (1 / 2) * (T ^ 2).numericalRadius := by
  have h := euclideanOpRadiusPair_sq_le_sqrt_numericalRadius_opNorm T (T†)
  rw [euclideanOpRadiusPair_self_adjoint, mul_pow, Real.sq_sqrt zero_le_two,
    numericalRadius_adjoint, LinearIsometryEquiv.norm_map, adjoint_adjoint, comp_self_eq_sq] at h
  set B : ℝ := 2 * ‖T‖ ^ 2 + 2 * (T ^ 2).numericalRadius
  have hT2n := (T ^ 2).numericalRadius_nonneg
  have hB_nn : 0 ≤ B := by positivity
  rw [show T.numericalRadius ^ 2 * ‖T‖ ^ 2 + T.numericalRadius ^ 2 * ‖T‖ ^ 2 +
      2 * T.numericalRadius * T.numericalRadius * (T ^ 2).numericalRadius =
      T.numericalRadius ^ 2 * B by dsimp only [B]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq T.numericalRadius_nonneg] at h
  rcases eq_or_lt_of_le T.numericalRadius_nonneg with hw0 | hw_pos
  · rw [← hw0, zero_pow two_ne_zero]; positivity
  · have hw_le : T.numericalRadius ≤ (1 / 2) * √B := by nlinarith
    have hsq := pow_le_pow_left₀ T.numericalRadius_nonneg hw_le 2
    rw [mul_pow, Real.sq_sqrt hB_nn] at hsq
    dsimp only [B] at hsq; linarith

end Corollary22

/-! ### Cartesian Modulus-Square Numerical Radius Bound (Corollary 2.3) -/

section Corollary23

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Cartesian modulus-square numerical radius bound**: for every bounded linear operator
`T : H →L[ℂ] H` on a complete complex Hilbert space,
`T.numericalRadius ≤
  (1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
    2 * (T ^ 2).numericalRadius)`. -/
theorem numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq (T : H →L[ℂ] H) :
    T.numericalRadius ≤
      (1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
        2 * (T ^ 2).numericalRadius) := by
  have h := euclideanOpRadiusPair_sq_le_sqrt_fourth_cartesian T (T†)
  rw [euclideanOpRadiusPair_self_adjoint, mul_pow, Real.sq_sqrt zero_le_two,
    numericalRadius_adjoint, adjoint_adjoint, comp_self_eq_sq] at h
  have hfourth : √(T.numericalRadius ^ 4 + T.numericalRadius ^ 4) = √2 * T.numericalRadius ^ 2 := by
    rw [← two_mul, Real.sqrt_mul zero_le_two,
      show T.numericalRadius ^ 4 = (T.numericalRadius ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  set B : ℝ := √2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
    2 * (T ^ 2).numericalRadius
  have hcart_n := (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius_nonneg
  have hT2n := (T ^ 2).numericalRadius_nonneg
  have hB_nn : 0 ≤ B := by positivity
  rw [hfourth,
    show √2 * T.numericalRadius ^ 2 *
        (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
      2 * T.numericalRadius * T.numericalRadius * (T ^ 2).numericalRadius =
      T.numericalRadius ^ 2 * B by dsimp only [B]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq T.numericalRadius_nonneg] at h
  rcases eq_or_lt_of_le T.numericalRadius_nonneg with hw0 | hw_pos
  · rw [← hw0]; positivity
  · nlinarith

/-- Sharpness of `numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq` for normal
operators: if `IsStarNormal T`, both sides equal `‖T‖`. -/
theorem numericalRadius_eq_half_sqrt_cartesian_of_isStarNormal
    (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius = ‖T‖ ∧
      (1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
        2 * (T ^ 2).numericalRadius) = ‖T‖ := by
  refine ⟨numericalRadius_eq_opNorm_of_normal T, ?_⟩
  rw [numericalRadius_modulus_sq_add_I_smul_adjoint_of_normal T, numericalRadius_sq_of_normal T]
  have hrad : √2 * (√2 * ‖T‖ ^ 2) + 2 * ‖T‖ ^ 2 = (2 * ‖T‖) ^ 2 := by
    calc √2 * (√2 * ‖T‖ ^ 2) + 2 * ‖T‖ ^ 2
        = (√2 * √2) * ‖T‖ ^ 2 + 2 * ‖T‖ ^ 2 := by ring
      _ = 2 * ‖T‖ ^ 2 + 2 * ‖T‖ ^ 2 := by rw [Real.mul_self_sqrt zero_le_two]
      _ = (2 * ‖T‖) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (by positivity)]; ring

/-- `numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq` refines Dragomir's quadratic
bound `numericalRadius_sq_le_half_opNorm_sq_add_half_sq`. -/
theorem half_sqrt_cartesian_modulus_sq_le_half_opNorm_sq_add_half_sq (T : H →L[ℂ] H) :
    ((1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
      2 * (T ^ 2).numericalRadius)) ^ 2 ≤
    (1 / 2) * ‖T‖ ^ 2 + (1 / 2) * (T ^ 2).numericalRadius := by
  have hcart_n := (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius_nonneg
  have hT2n := (T ^ 2).numericalRadius_nonneg
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hcart_le :
      (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ≤ √2 * ‖T‖ ^ 2 := by
    refine (numericalRadius_add_I_smul_le_sqrt
      (T.isSelfAdjoint_modulus.pow 2) ((T†).isSelfAdjoint_modulus.pow 2)).trans ?_
    have hnorm_le : ‖(T.modulus ^ 2) ^ 2 + ((T†).modulus ^ 2) ^ 2‖ ≤ 2 * ‖T‖ ^ 4 := by
      have h1 : ‖(T.modulus ^ 2) ^ 2‖ ≤ ‖T‖ ^ 4 := by
        rw [sq, mul_def]
        exact (opNorm_comp_le _ _).trans_eq (by rw [norm_modulus_sq_eq_opNorm_sq]; ring)
      have h2 : ‖((T†).modulus ^ 2) ^ 2‖ ≤ ‖T‖ ^ 4 := by
        rw [sq, mul_def]
        exact (opNorm_comp_le _ _).trans_eq (by rw [norm_modulus_adjoint_sq_eq_opNorm_sq]; ring)
      linarith [norm_add_le ((T.modulus ^ 2) ^ 2) (((T†).modulus ^ 2) ^ 2)]
    calc √‖(T.modulus ^ 2) ^ 2 + ((T†).modulus ^ 2) ^ 2‖
        ≤ √(2 * ‖T‖ ^ 4) := Real.sqrt_le_sqrt hnorm_le
      _ = √2 * ‖T‖ ^ 2 := by
          rw [Real.sqrt_mul zero_le_two, show ‖T‖ ^ 4 = (‖T‖ ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg _)]
  have hmul :
      √2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ≤ 2 * ‖T‖ ^ 2 := by
    calc √2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius
        ≤ √2 * (√2 * ‖T‖ ^ 2) := mul_le_mul_of_nonneg_left hcart_le (Real.sqrt_nonneg 2)
      _ = (√2 * √2) * ‖T‖ ^ 2 := by ring
      _ = 2 * ‖T‖ ^ 2 := by rw [Real.mul_self_sqrt zero_le_two]
  linarith

end Corollary23

/-! ### Off-Diagonal `2 × 2` Block Cartesian Bound (Corollary 2.4) -/

section Corollary24

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Off-diagonal `2 × 2` block Cartesian numerical radius bound**: for bounded operators
`A, B : H →L[ℂ] H` on a complete complex Hilbert space,
`(blockOp 0 A (B†) 0).numericalRadius ^ 2 ≤
  (√2 / 4) * max (((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius)
    ((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius) +
  (1 / 2) * max (A ∘L B†).numericalRadius (B† ∘L A).numericalRadius`. -/
theorem numericalRadius_blockOp_offDiag_sq_le_max_cartesian (A B : H →L[ℂ] H) :
    (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius ^ 2 ≤
      (√2 / 4) * max
        (((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius)
        ((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius) +
      (1 / 2) * max (A ∘L B†).numericalRadius (B† ∘L A).numericalRadius := by
  set M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp (0 : H →L[ℂ] H) A (B†) 0
  have hM := numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq M
  have hM_sq : M.numericalRadius ^ 2 ≤
      (1 / 4) * (√2 * (M.modulus ^ 2 + Complex.I • (M†).modulus ^ 2).numericalRadius +
        2 * (M ^ 2).numericalRadius) := by
    have hcart_n := (M.modulus ^ 2 + Complex.I • (M†).modulus ^ 2).numericalRadius_nonneg
    have hM2n := (M ^ 2).numericalRadius_nonneg
    have hsq := pow_le_pow_left₀ M.numericalRadius_nonneg hM 2
    rwa [mul_pow, Real.sq_sqrt (by positivity),
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hsq
  have hM2 : M ^ 2 = blockOp (A ∘L B†) 0 0 (B† ∘L A) := by
    dsimp only [M]; rw [sq, mul_def, blockOp_comp_blockOp]; simp
  have hM_mod : M.modulus ^ 2 = blockOp ((B†).modulus ^ 2) 0 0 (A.modulus ^ 2) := by
    rw [sq, mul_def, modulus_comp_modulus]
    dsimp only [M]
    rw [adjoint_blockOp, blockOp_comp_blockOp]
    simp only [LinearIsometryEquiv.map_zero, adjoint_adjoint, zero_comp, comp_zero, zero_add,
      add_zero]
    congr 1
    · rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint]
    · rw [sq, mul_def, modulus_comp_modulus]
  have hMadj_mod : (M†).modulus ^ 2 = blockOp ((A†).modulus ^ 2) 0 0 (B.modulus ^ 2) := by
    rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint]
    dsimp only [M]
    rw [adjoint_blockOp, blockOp_comp_blockOp]
    simp only [LinearIsometryEquiv.map_zero, adjoint_adjoint, zero_comp, comp_zero, zero_add,
      add_zero]
    congr 1
    · rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint]
    · rw [sq, mul_def, modulus_comp_modulus]
  have hM_cart : M.modulus ^ 2 + Complex.I • (M†).modulus ^ 2 =
      blockOp ((B†).modulus ^ 2 + Complex.I • (A†).modulus ^ 2) 0 0
        (A.modulus ^ 2 + Complex.I • B.modulus ^ 2) := by
    simp [hM_mod, hMadj_mod, ← blockOp_smul, ← blockOp_add]
  rw [hM2, numericalRadius_blockOp_diag, hM_cart, numericalRadius_blockOp_diag,
    numericalRadius_add_I_smul_comm ((A†).isSelfAdjoint_modulus.pow 2)
      ((B†).isSelfAdjoint_modulus.pow 2)] at hM_sq
  exact hM_sq.trans_eq (by ring)

/-- Sharpness of `numericalRadius_blockOp_offDiag_sq_le_max_cartesian`: when `B = A†` and
`IsStarNormal A`, both sides equal `‖A‖ ^ 2`. -/
theorem numericalRadius_blockOp_offDiag_sq_eq_of_isStarNormal
    (A : H →L[ℂ] H) [IsStarNormal A] :
    (blockOp (0 : H →L[ℂ] H) A ((A†)†) 0).numericalRadius ^ 2 = ‖A‖ ^ 2 ∧
      (√2 / 4) * max
        (((A†).modulus ^ 2 + Complex.I • ((A†)†).modulus ^ 2).numericalRadius)
        ((A.modulus ^ 2 + Complex.I • (A†).modulus ^ 2).numericalRadius) +
      (1 / 2) * max (A ∘L (A†)†).numericalRadius ((A†)† ∘L A).numericalRadius = ‖A‖ ^ 2 := by
  have hlhs : (blockOp (0 : H →L[ℂ] H) A ((A†)†) 0).numericalRadius ^ 2 = ‖A‖ ^ 2 := by
    rw [adjoint_adjoint, numericalRadius_blockOp_offDiag_self,
      numericalRadius_eq_opNorm_of_normal A]
  refine ⟨hlhs, ?_⟩
  rw [adjoint_adjoint, comp_self_eq_sq, numericalRadius_sq_of_normal A,
    numericalRadius_add_I_smul_comm (A.isSelfAdjoint_modulus.pow 2)
      ((A†).isSelfAdjoint_modulus.pow 2),
    numericalRadius_modulus_sq_add_I_smul_adjoint_of_normal A, max_self, max_self]
  calc (√2 / 4) * (√2 * ‖A‖ ^ 2) + (1 / 2) * ‖A‖ ^ 2
      = ((√2 * √2) / 4 + 1 / 2) * ‖A‖ ^ 2 := by ring
    _ = ‖A‖ ^ 2 := by rw [Real.mul_self_sqrt zero_le_two]; norm_num

end Corollary24

/-! ### Sum Bound, Real-Part Bound, and Phase-Rotation Recovery (Proposition 2.1) -/

section Proposition21

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Sum-of-operators numerical radius bound**: for bounded operators `A, B : H →L[ℂ] H` on a
complete complex Hilbert space,
`(A + B).numericalRadius ^ 2 ≤
  √(√(A.numericalRadius ^ 4 + B.numericalRadius ^ 4) *
      (A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius +
    2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) +
  2 * A.numericalRadius * B.numericalRadius`. -/
theorem numericalRadius_add_sq_le_sqrt_fourth_cartesian (A B : H →L[ℂ] H) :
    (A + B).numericalRadius ^ 2 ≤
      √(√(A.numericalRadius ^ 4 + B.numericalRadius ^ 4) *
          (A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius +
        2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) +
      2 * A.numericalRadius * B.numericalRadius := by
  set R : ℝ := √(√(A.numericalRadius ^ 4 + B.numericalRadius ^ 4) *
      (A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius +
    2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) +
    2 * A.numericalRadius * B.numericalRadius
  have hR_nn : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two A.numericalRadius_nonneg) B.numericalRadius_nonneg)
  have hw_le : (A + B).numericalRadius ≤ √R := by
    rw [numericalRadius_le_iff (Real.sqrt_nonneg R)]
    intro x hx
    refine Real.le_sqrt_of_sq_le ?_
    have htri : ‖⟪x, (A + B) x⟫_ℂ‖ ≤ ‖⟪x, A x⟫_ℂ‖ + ‖⟪x, B x⟫_ℂ‖ := by
      rw [add_apply, inner_add_right]; exact norm_add_le _ _
    have hsq1 : ‖⟪x, (A + B) x⟫_ℂ‖ ^ 2 ≤
        (‖⟪x, A x⟫_ℂ‖ ^ 2 + ‖⟪x, B x⟫_ℂ‖ ^ 2) + 2 * ‖⟪x, A x⟫_ℂ‖ * ‖⟪x, B x⟫_ℂ‖ := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
    have hA_le : ‖⟪x, A x⟫_ℂ‖ ≤ A.numericalRadius := by
      simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x
    have hB_le : ‖⟪x, B x⟫_ℂ‖ ≤ B.numericalRadius := by
      simpa [hx] using B.norm_inner_apply_self_le_numericalRadius x
    have hAn := A.numericalRadius_nonneg
    have hcross : 2 * ‖⟪x, A x⟫_ℂ‖ * ‖⟪x, B x⟫_ℂ‖ ≤ 2 * A.numericalRadius * B.numericalRadius := by
      gcongr
    have hfourth := norm_inner_sq_add_le_sqrt_fourth_cartesian A B hx
    dsimp only [R]; linarith
  exact (pow_le_pow_left₀ (A + B).numericalRadius_nonneg hw_le 2).trans_eq (Real.sq_sqrt hR_nn)

/-- **Real-part norm bound**: for every bounded linear operator `T : H →L[ℂ] H` on a complete
complex Hilbert space,
`‖(ℜ T : H →L[ℂ] H)‖ ^ 2 ≤
  (1 / 4) * √(√2 * T.numericalRadius ^ 2 *
      (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
    2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius) +
  (1 / 2) * T.numericalRadius ^ 2`. -/
theorem norm_realPart_sq_le_quarter_sqrt_cartesian (T : H →L[ℂ] H) :
    ‖(ℜ T : H →L[ℂ] H)‖ ^ 2 ≤
      (1 / 4) * √(√2 * T.numericalRadius ^ 2 *
          (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
        2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius) +
      (1 / 2) * T.numericalRadius ^ 2 := by
  have hre_norm : ‖(ℜ T : H →L[ℂ] H)‖ = (1 / 2) * (T + T†).numericalRadius := by
    have hsa : IsSelfAdjoint (T + T†) := by
      rw [isSelfAdjoint_iff, star_add, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, add_comm]
    rw [realPart_apply_coe, star_eq_adjoint, norm_smul, Real.norm_of_nonneg (by positivity),
      ← hsa.numericalRadius_eq_opNorm, one_div]
  have hsum := numericalRadius_add_sq_le_sqrt_fourth_cartesian T (T†)
  rw [numericalRadius_adjoint, adjoint_adjoint, comp_self_eq_sq] at hsum
  have hfourth : √(T.numericalRadius ^ 4 + T.numericalRadius ^ 4) = √2 * T.numericalRadius ^ 2 := by
    rw [← two_mul, Real.sqrt_mul zero_le_two,
      show T.numericalRadius ^ 4 = (T.numericalRadius ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  rw [hfourth, show 2 * T.numericalRadius * T.numericalRadius = 2 * T.numericalRadius ^ 2 by ring]
    at hsum
  rw [hre_norm, mul_pow]
  linarith

/-- Applying `norm_realPart_sq_le_quarter_sqrt_cartesian` to the phase-rotated operator
`Complex.exp (-(θ * Complex.I)) • T` bounds every Cartesian slice `‖T.cartesianSlice θ‖ ^ 2`. -/
theorem norm_cartesianSlice_sq_le_quarter_sqrt_cartesian (T : H →L[ℂ] H) (θ : ℝ) :
    ‖cartesianSlice T θ‖ ^ 2 ≤
      (1 / 4) * √(√2 * T.numericalRadius ^ 2 *
          (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
        2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius) +
      (1 / 2) * T.numericalRadius ^ 2 := by
  set u : ℂ := Complex.exp (-(θ * Complex.I))
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hslice : cartesianSlice T θ = (ℜ (u • T) : H →L[ℂ] H) :=
    (realPart_exp_neg_mul_I_smul T θ).symm
  have h := norm_realPart_sq_le_quarter_sqrt_cartesian (u • T)
  have hw_rot : (u • T).numericalRadius = T.numericalRadius := by
    rw [numericalRadius_smul, hu, one_mul]
  have hsq_rot : ((u • T) ^ 2).numericalRadius = (T ^ 2).numericalRadius := by
    rw [sq, sq, mul_def, mul_def, smul_comp, comp_smul, smul_smul, numericalRadius_smul,
      norm_mul, hu, mul_one, one_mul]
  rw [← hslice, hw_rot, hsq_rot, modulus_smul_of_norm_eq_one hu T,
    modulus_adjoint_smul_of_norm_eq_one hu T] at h
  exact h

/-- Taking the supremum over all angles `θ : ℝ` in
`norm_cartesianSlice_sq_le_quarter_sqrt_cartesian` recovers
`numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq`. -/
theorem numericalRadius_le_half_sqrt_cartesian_of_norm_realPart_sq_le (T : H →L[ℂ] H) :
    T.numericalRadius ≤
      (1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
        2 * (T ^ 2).numericalRadius) := by
  set B : ℝ := √2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
    2 * (T ^ 2).numericalRadius
  have hcart_n := (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius_nonneg
  have hT2n := (T ^ 2).numericalRadius_nonneg
  have hB_nn : 0 ≤ B := by positivity
  set R : ℝ := (1 / 4) * √(T.numericalRadius ^ 2 * B) + (1 / 2) * T.numericalRadius ^ 2
  have hR_nn : 0 ≤ R := by positivity
  have hw_sq : T.numericalRadius ^ 2 ≤ R := by
    have hw_le : T.numericalRadius ≤ √R := by
      rw [numericalRadius_eq_sSup_norm_cartesianSlice T]
      refine Real.sSup_le ?_ (Real.sqrt_nonneg R)
      rintro _ ⟨θ, rfl⟩
      refine Real.le_sqrt_of_sq_le
        ((norm_cartesianSlice_sq_le_quarter_sqrt_cartesian T θ).trans_eq ?_)
      dsimp only [R, B]; congr 3; ring
    exact (pow_le_pow_left₀ T.numericalRadius_nonneg hw_le 2).trans_eq (Real.sq_sqrt hR_nn)
  dsimp only [R] at hw_sq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq T.numericalRadius_nonneg] at hw_sq
  rcases eq_or_lt_of_le T.numericalRadius_nonneg with hw0 | hw_pos
  · rw [← hw0]; positivity
  · nlinarith

end Proposition21

end Papers.arxiv_2310_03966
