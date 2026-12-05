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

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.Modulus
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockIdentities
import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.BlockCartesian
import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.Invariance
import Papers.arxiv_2310_03966.EuclideanNormBounds
import Papers.arxiv_2310_03966.EuclideanRadiusBounds

/-!
# Symmetric Cartesian, Off-Diagonal Block Bounds, and `Fin 2` Witnesses

Formalization in Lean under standard Lean axioms of the symmetric Cartesian-square, sum-norm,
off-diagonal block, and single-operator Cartesian-modulus bounds in Section 2.4 ("Applications
towards the numerical radius", lines 803–935), together with the concrete `Fin 2` separation and
strict comparison witnesses from the remarks of Section 2.4 (lines 647–655, 695–707, and 820–860)
of Mohammad Sababheh and Hamid Reza Moradi, *Numerical radius bounds via the Euclidean operator
radius and norm* (`arXiv:2310.03966v1`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2310_03966`:
- `numericalRadius_sq_le_half_sqrt_cartesian_sq_add` and
  `numericalRadius_sq_eq_half_sqrt_cartesian_sq_of_isStarNormal`: symmetric Cartesian-square
  numerical radius bound and normal sharpness (`= ‖T‖ ^ 2`, square root `= ‖T‖`).
- `opNorm_add_sq_le_sqrt_cartesian_modulus_add`,
  `numericalRadius_blockOp_offDiag_sq_le_quarter_cartesian_modulus`,
  `numericalRadius_sq_le_quarter_sqrt_cartesian_modulus_add`, and
  `numericalRadius_sq_eq_quarter_sqrt_cartesian_modulus_of_isStarNormal`: Cartesian-modulus
  norm-of-sum bound, off-diagonal `2 × 2` block numerical radius bound, single-operator
  specialization, and normal sharpness.
- `exists_half_opNorm_sq_add_half_sq_lt_kittaneh_finTwo`: concrete `Fin 2` witness
  `T = rankOne ℂ (e₀ + e₁) e₀` showing Dragomir's quadratic bound strictly improves on
  `(1 / 2) * ‖|T| ^ 2 + |T†| ^ 2‖`.
- `three_smul_jordanShiftFinTwo_kittaneh_lt_cartesian` and
  `three_smul_jordanShiftFinTwo_cartesian_sqrt_lt_cartesian_sq`: concrete `Fin 2` witnesses at
  `T = (3 : ℝ) • jordanShiftFinTwo` comparing Kittaneh's modulus-sum bound and the two Cartesian
  modulus-square bounds.

## Source correspondence

`main.tex` (`arXiv:2310.03966v1`, Section 2.4):
- Remark 2.9 (i) (after Corollary 2.2, lines 647–655) →
  `exists_half_opNorm_sq_add_half_sq_lt_kittaneh_finTwo`.
- Remark 2.10 (iii) (after Corollary 2.3, lines 695–707) →
  `three_smul_jordanShiftFinTwo_kittaneh_lt_cartesian`.
- Corollary 2.5 (lines 804–807) and Remark 2.13 (i), (iv) (lines 809–860) →
  `numericalRadius_sq_le_half_sqrt_cartesian_sq_add`,
  `numericalRadius_sq_eq_half_sqrt_cartesian_sq_of_isStarNormal`,
  `three_smul_jordanShiftFinTwo_cartesian_sqrt_lt_cartesian_sq`.
- Corollary 2.6 (lines 862–926) →
  `opNorm_add_sq_le_sqrt_cartesian_modulus_add`,
  `numericalRadius_blockOp_offDiag_sq_le_quarter_cartesian_modulus`.
- Corollary 2.7 (lines 929–935) →
  `numericalRadius_sq_le_quarter_sqrt_cartesian_modulus_add`,
  `numericalRadius_sq_eq_quarter_sqrt_cartesian_modulus_of_isStarNormal`.
-/

public section

namespace Papers.arxiv_2310_03966

open InnerProductSpace ContinuousLinearMap PaperLib.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

/-! ### Algebraic and Normal-Operator Helpers -/

section BlockHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma blockCompSelfEqSq (T : H →L[ℂ] H) : T ∘L T = T ^ 2 := by rw [sq, mul_def]

private lemma blockNormModulusSqEqOpNormSq (T : H →L[ℂ] H) : ‖T.modulus ^ 2‖ = ‖T‖ ^ 2 := by
  rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint,
    CStarRing.norm_star_mul_self, ← sq]

private lemma blockNormOneAddI : ‖(1 : ℂ) + Complex.I‖ = √2 := by
  have h := Complex.norm_add_mul_I 1 1
  rwa [Complex.ofReal_one, one_mul, show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num] at h

private lemma blockModulusSmulOfNormEqOne {u : ℂ} (hu : ‖u‖ = 1) (B : H →L[ℂ] H) :
    (u • B).modulus = B.modulus := by
  refine eq_modulus_iff.mpr ⟨(u • B).isPositive_modulus, ?_⟩
  rw [modulus_comp_modulus, adjoint.map_smulₛₗ, comp_smul, smul_comp,
    smul_smul, mul_comm u _, Complex.conj_mul', hu, ← Complex.ofReal_pow, one_pow,
    Complex.ofReal_one, one_smul]

private lemma blockModulusAdjointSmulOfNormEqOne {u : ℂ} (hu : ‖u‖ = 1) (B : H →L[ℂ] H) :
    ((u • B)†).modulus = (B†).modulus := by
  rw [adjoint.map_smulₛₗ]
  exact blockModulusSmulOfNormEqOne (by simpa using hu) (B†)

private lemma blockNumericalRadiusEqOpNormOfNormal (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius = ‖T‖ := by
  refine le_antisymm T.numericalRadius_le_opNorm ?_
  calc ‖T‖ = (‖T‖₊ : ℝ) := rfl
    _ = (‖T‖₊ : ENNReal).toReal := (ENNReal.coe_toReal ‖T‖₊).symm
    _ = (spectralRadius ℂ T).toReal := by rw [IsStarNormal.spectralRadius_eq_nnNorm T]
    _ ≤ T.numericalRadius := T.toReal_spectralRadius_le_numericalRadius

private lemma blockModulusAdjointEqOfNormal (T : H →L[ℂ] H) [IsStarNormal T] :
    (T†).modulus = T.modulus := by
  refine eq_modulus_iff.mpr ⟨(T†).isPositive_modulus, ?_⟩
  rw [modulus_comp_modulus, adjoint_adjoint, ← mul_def, ← mul_def, ← star_eq_adjoint,
    IsStarNormal.star_comm_self.eq]

private lemma blockNumericalRadiusSqOfNormal (T : H →L[ℂ] H) [IsStarNormal T] :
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
  rw [blockNumericalRadiusEqOpNormOfNormal (T ^ 2), hnorm]

private lemma blockNumericalRadiusModulusSqAddIOfNormal
    (T : H →L[ℂ] H) [IsStarNormal T] :
    (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius = √2 * ‖T‖ ^ 2 := by
  rw [blockModulusAdjointEqOfNormal T,
    show T.modulus ^ 2 + Complex.I • T.modulus ^ 2 =
      ((1 : ℂ) + Complex.I) • (T.modulus ^ 2) by rw [add_smul, one_smul],
    numericalRadius_smul, blockNormOneAddI,
    (T.isSelfAdjoint_modulus.pow 2).numericalRadius_eq_opNorm, blockNormModulusSqEqOpNormSq]

private lemma blockNumericalRadiusModulusAddIOfNormal
    (T : H →L[ℂ] H) [IsStarNormal T] :
    (T.modulus + Complex.I • (T†).modulus).numericalRadius = √2 * ‖T‖ := by
  rw [blockModulusAdjointEqOfNormal T,
    show T.modulus + Complex.I • T.modulus =
      ((1 : ℂ) + Complex.I) • T.modulus by rw [add_smul, one_smul],
    numericalRadius_smul, blockNormOneAddI,
    T.isSelfAdjoint_modulus.numericalRadius_eq_opNorm, T.norm_modulus]

end BlockHelpers

/-! ### Symmetric Cartesian-Square Bound (Corollary 2.5) -/

section Corollary25

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Symmetric Cartesian-square numerical radius bound**: for every bounded linear operator
`T : H →L[ℂ] H` on a complete complex Hilbert space,
`T.numericalRadius ^ 2 ≤
  (1 / 2) * √((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
    2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius)`. -/
theorem numericalRadius_sq_le_half_sqrt_cartesian_sq_add (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤
      (1 / 2) * √((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
        2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius) := by
  have h := euclideanOpRadiusPair_sq_le_sqrt_cartesian_modulus_sq_mul T (T†)
  rw [euclideanOpRadiusPair_self_adjoint, mul_pow, Real.sq_sqrt zero_le_two,
    numericalRadius_adjoint, adjoint_adjoint, blockCompSelfEqSq,
    numericalRadius_add_I_smul_comm (T.isSelfAdjoint_modulus.pow 2)
      ((T†).isSelfAdjoint_modulus.pow 2), ← sq,
    show 2 * T.numericalRadius * T.numericalRadius = 2 * T.numericalRadius ^ 2 by ring] at h
  linarith

/-- Sharpness of `numericalRadius_sq_le_half_sqrt_cartesian_sq_add` for normal operators:
if `IsStarNormal T`, both sides equal `‖T‖ ^ 2` and their square roots equal `‖T‖`. -/
theorem numericalRadius_sq_eq_half_sqrt_cartesian_sq_of_isStarNormal
    (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius ^ 2 = ‖T‖ ^ 2 ∧
      (1 / 2) * √((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
        2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius) = ‖T‖ ^ 2 ∧
      √((1 / 2) * √((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
        2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius)) = ‖T‖ := by
  have hw := blockNumericalRadiusEqOpNormOfNormal T
  have hrhs : (1 / 2) * √((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
      2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius) = ‖T‖ ^ 2 := by
    rw [blockNumericalRadiusModulusSqAddIOfNormal T, blockNumericalRadiusSqOfNormal T,
      hw, mul_pow, Real.sq_sqrt zero_le_two,
      show 2 * (‖T‖ ^ 2) ^ 2 + 2 * ‖T‖ ^ 2 * ‖T‖ ^ 2 = (2 * ‖T‖ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  refine ⟨by rw [hw], hrhs, ?_⟩
  rw [hrhs, Real.sqrt_sq (norm_nonneg T)]

end Corollary25

/-! ### Off-Diagonal Block and Single-Operator Cartesian-Modulus Bounds (Corollaries 2.6 & 2.7) -/

section Corollaries26And27

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Norm-of-sum Cartesian-modulus bound**: for bounded linear operators `A, B : H →L[ℂ] H` on a
complete complex Hilbert space,
`‖A + B‖ ^ 2 ≤
  √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
      ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
    (A.modulus + Complex.I • B.modulus).numericalRadius *
      ((A†).modulus + Complex.I • (B†).modulus).numericalRadius * (B ∘L A†).numericalRadius) +
  √(‖A.modulus ^ 2 + B.modulus ^ 2‖ * ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖)`. -/
theorem opNorm_add_sq_le_sqrt_cartesian_modulus_add (A B : H →L[ℂ] H) :
    ‖A + B‖ ^ 2 ≤
      √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
          ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
        (A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius * (B ∘L A†).numericalRadius) +
      √(‖A.modulus ^ 2 + B.modulus ^ 2‖ * ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖) := by
  set R : ℝ :=
    √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
        ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
      (A.modulus + Complex.I • B.modulus).numericalRadius *
        ((A†).modulus + Complex.I • (B†).modulus).numericalRadius * (B ∘L A†).numericalRadius) +
    √(‖A.modulus ^ 2 + B.modulus ^ 2‖ * ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖)
  have hR_nn : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hunit_bound : ∀ {x y : H}, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪y, (A + B) x⟫_ℂ‖ ^ 2 ≤ R := by
    intro x y hx hy
    have htri : ‖⟪y, (A + B) x⟫_ℂ‖ ≤ ‖⟪y, A x⟫_ℂ‖ + ‖⟪y, B x⟫_ℂ‖ := by
      rw [add_apply, inner_add_right]; exact norm_add_le _ _
    have hsq1 : ‖⟪y, (A + B) x⟫_ℂ‖ ^ 2 ≤
        (‖⟪y, A x⟫_ℂ‖ ^ 2 + ‖⟪y, B x⟫_ℂ‖ ^ 2) + 2 * ‖⟪y, A x⟫_ℂ‖ * ‖⟪y, B x⟫_ℂ‖ := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
    set a₁ : ℝ := (⟪x, A.modulus x⟫_ℂ).re
    set a₂ : ℝ := (⟪y, (A†).modulus y⟫_ℂ).re
    set b₁ : ℝ := (⟪x, B.modulus x⟫_ℂ).re
    set b₂ : ℝ := (⟪y, (B†).modulus y⟫_ℂ).re
    have ha₁ : 0 ≤ a₁ := A.isPositive_modulus.re_inner_nonneg_right x
    have ha₂ : 0 ≤ a₂ := (A†).isPositive_modulus.re_inner_nonneg_right y
    have hb₁ : 0 ≤ b₁ := B.isPositive_modulus.re_inner_nonneg_right x
    have hb₂ : 0 ≤ b₂ := (B†).isPositive_modulus.re_inner_nonneg_right y
    have ham : 2 * ‖⟪y, A x⟫_ℂ‖ * ‖⟪y, B x⟫_ℂ‖ ≤ a₁ * a₂ + b₁ * b₂ := by
      have hmul : ‖⟪y, A x⟫_ℂ‖ * ‖⟪y, B x⟫_ℂ‖ ≤ (√a₁ * √a₂) * (√b₁ * √b₂) := by
        calc ‖⟪y, A x⟫_ℂ‖ * ‖⟪y, B x⟫_ℂ‖
            ≤ √(a₁ * a₂) * √(b₁ * b₂) :=
              mul_le_mul (norm_inner_apply_le_sqrt_modulus_inner A x y)
                (norm_inner_apply_le_sqrt_modulus_inner B x y)
                (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = (√a₁ * √a₂) * (√b₁ * √b₂) := by rw [Real.sqrt_mul ha₁, Real.sqrt_mul hb₁]
      have hsq := sq_nonneg (√a₁ * √a₂ - √b₁ * √b₂)
      have ha_sq : (√a₁ * √a₂) ^ 2 = a₁ * a₂ := by
        rw [mul_pow, Real.sq_sqrt ha₁, Real.sq_sqrt ha₂]
      have hb_sq : (√b₁ * √b₂) ^ 2 = b₁ * b₂ := by
        rw [mul_pow, Real.sq_sqrt hb₁, Real.sq_sqrt hb₂]
      linarith
    have hcs : a₁ * a₂ + b₁ * b₂ ≤ √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)])
    have hquad_le : ∀ {P : H →L[ℂ] H} {z : H}, IsSelfAdjoint P → ‖z‖ = 1 →
        (⟪z, P z⟫_ℂ).re ^ 2 ≤ (⟪z, (P ^ 2) z⟫_ℂ).re := fun {P z} hP hz ↦ by
      have hre : (⟪z, P z⟫_ℂ).re ^ 2 ≤ ‖⟪z, P z⟫_ℂ‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      have hnorm : ‖⟪z, P z⟫_ℂ‖ ^ 2 ≤ ‖P z‖ ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa [hz] using norm_inner_le_norm z (P z)
      have hsqP : ‖P z‖ ^ 2 = (⟪z, (P ^ 2) z⟫_ℂ).re := by
        rw [sq P, mul_def, comp_apply, ← hP.isSymmetric.apply_clm z (P z),
          norm_sq_eq_re_inner (𝕜 := ℂ)]
        rfl
      linarith
    have hsum_op_le : ∀ {P Q : H →L[ℂ] H} {z : H}, IsSelfAdjoint P → IsSelfAdjoint Q → ‖z‖ = 1 →
        (⟪z, P z⟫_ℂ).re ^ 2 + (⟪z, Q z⟫_ℂ).re ^ 2 ≤ ‖P ^ 2 + Q ^ 2‖ := fun {P Q z} hP hQ hz ↦ by
      have hsum : (⟪z, P z⟫_ℂ).re ^ 2 + (⟪z, Q z⟫_ℂ).re ^ 2 ≤
          (⟪z, (P ^ 2 + Q ^ 2) z⟫_ℂ).re := by
        rw [add_apply, inner_add_right, Complex.add_re]
        exact add_le_add (hquad_le hP hz) (hquad_le hQ hz)
      have h1 : ‖⟪z, (P ^ 2 + Q ^ 2) z⟫_ℂ‖ ≤ ‖P ^ 2 + Q ^ 2‖ := by
        calc ‖⟪z, (P ^ 2 + Q ^ 2) z⟫_ℂ‖
            ≤ ‖z‖ * ‖(P ^ 2 + Q ^ 2) z‖ := norm_inner_le_norm z _
          _ ≤ ‖z‖ * (‖P ^ 2 + Q ^ 2‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left ((P ^ 2 + Q ^ 2).le_opNorm z) (norm_nonneg z)
          _ = ‖P ^ 2 + Q ^ 2‖ := by rw [hz]; ring
      exact hsum.trans ((Complex.re_le_norm _).trans h1)
    have hprod_le : √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) ≤
        √(‖A.modulus ^ 2 + B.modulus ^ 2‖ * ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖) := by
      rw [Real.sqrt_mul (norm_nonneg _)]
      exact mul_le_mul
        (Real.sqrt_le_sqrt (hsum_op_le A.isSelfAdjoint_modulus B.isSelfAdjoint_modulus hx))
        (Real.sqrt_le_sqrt
          (hsum_op_le (A†).isSelfAdjoint_modulus (B†).isSelfAdjoint_modulus hy))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h14 := norm_inner_unit_pair_sq_add_le_sqrt_cartesian_modulus A B hx hy
    dsimp only [R]; linarith
  have hnorm_le : ‖A + B‖ ≤ √R := by
    refine opNorm_le_bound (A + B) (Real.sqrt_nonneg R) fun x ↦ ?_
    by_cases hx0 : x = 0; · simp [hx0]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hxpos.ne']
    have hu_bound : ‖(A + B) u‖ ≤ √R := by
      by_cases hAu : (A + B) u = 0; · rw [hAu, norm_zero]; exact Real.sqrt_nonneg R
      have hAupos : 0 < ‖(A + B) u‖ := norm_pos_iff.mpr hAu
      let v : H := ((‖(A + B) u‖⁻¹ : ℝ) : ℂ) • (A + B) u
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hAupos.ne']
      have hinner_eq : ⟪v, (A + B) u⟫_ℂ = ((‖(A + B) u‖ : ℝ) : ℂ) := by
        dsimp only [v]
        rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, sq, ← mul_assoc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hAupos.ne', Complex.ofReal_one, one_mul]
      have hnorm_inner : ‖⟪v, (A + B) u⟫_ℂ‖ = ‖(A + B) u‖ := by
        rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact hnorm_inner ▸ Real.le_sqrt_of_sq_le (hunit_bound hu hv)
    calc ‖(A + B) x‖
        = ‖x‖ * ‖(A + B) u‖ := by
            conv_lhs =>
              rw [show x = (‖x‖ : ℂ) • u by
                rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hxpos.ne',
                  Complex.ofReal_one, one_smul],
                map_smul, norm_smul, Complex.norm_real, norm_norm]
      _ ≤ ‖x‖ * √R := mul_le_mul_of_nonneg_left hu_bound (norm_nonneg x)
      _ = √R * ‖x‖ := mul_comm _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (Real.sq_sqrt hR_nn)

/-- **Off-diagonal `2 × 2` block Cartesian-modulus bound**: for bounded linear operators
`A, B : H →L[ℂ] H` on a complete complex Hilbert space,
`(blockOp 0 A (B†) 0).numericalRadius ^ 2 ≤
  (1 / 4) * √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
      ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
    (A.modulus + Complex.I • B.modulus).numericalRadius *
      ((A†).modulus + Complex.I • (B†).modulus).numericalRadius * (B ∘L A†).numericalRadius) +
  (1 / 4) * √(‖A.modulus ^ 2 + B.modulus ^ 2‖ * ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖)`. -/
theorem numericalRadius_blockOp_offDiag_sq_le_quarter_cartesian_modulus (A B : H →L[ℂ] H) :
    (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius ^ 2 ≤
      (1 / 4) * √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
          ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
        (A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius * (B ∘L A†).numericalRadius) +
      (1 / 4) * √(‖A.modulus ^ 2 + B.modulus ^ 2‖ * ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖) := by
  set R : ℝ :=
    (1 / 4) * √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
        ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
      (A.modulus + Complex.I • B.modulus).numericalRadius *
        ((A†).modulus + Complex.I • (B†).modulus).numericalRadius * (B ∘L A†).numericalRadius) +
    (1 / 4) * √(‖A.modulus ^ 2 + B.modulus ^ 2‖ * ‖(A†).modulus ^ 2 + (B†).modulus ^ 2‖)
  have hR_nn : 0 ≤ R := add_nonneg (by positivity) (by positivity)
  have hw_le : (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius ≤ √R := by
    rw [numericalRadius_blockOp_eq_half_sSup A B]
    have hsSup : sSup (Set.range fun θ : ℝ ↦ ‖A + Complex.exp (θ * Complex.I) • B‖) ≤ 2 * √R := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      set u : ℂ := Complex.exp (θ * Complex.I)
      have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hphase := opNorm_add_sq_le_sqrt_cartesian_modulus_add A (u • B)
      have hBA_rot : ((u • B) ∘L A†).numericalRadius = (B ∘L A†).numericalRadius := by
        rw [smul_comp, numericalRadius_smul, hu, one_mul]
      rw [blockModulusSmulOfNormEqOne hu B, blockModulusAdjointSmulOfNormEqOne hu B, hBA_rot]
        at hphase
      have hsq_4R : ‖A + u • B‖ ^ 2 ≤ (2 * √R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hR_nn]; dsimp only [R]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_4R
    linarith
  have hM_nn := (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius_nonneg
  exact (pow_le_pow_left₀ hM_nn hw_le 2).trans_eq (Real.sq_sqrt hR_nn)

/-- **Cartesian-modulus numerical radius bound**: for every bounded linear operator
`T : H →L[ℂ] H` on a complete complex Hilbert space,
`T.numericalRadius ^ 2 ≤
  (1 / 4) * (√((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
      (T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2 * (T ^ 2).numericalRadius) +
    ‖T.modulus ^ 2 + (T†).modulus ^ 2‖)`. -/
theorem numericalRadius_sq_le_quarter_sqrt_cartesian_modulus_add (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤
      (1 / 4) * (√((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
          (T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2 * (T ^ 2).numericalRadius) +
        ‖T.modulus ^ 2 + (T†).modulus ^ 2‖) := by
  have h := numericalRadius_blockOp_offDiag_sq_le_quarter_cartesian_modulus T (T†)
  have hTadj_sq : ((T†) ∘L (T†)).numericalRadius = (T ^ 2).numericalRadius := by
    have hadj : (T ^ 2)† = (T†) ∘L (T†) := by rw [sq, mul_def, adjoint_comp]
    rw [← hadj, numericalRadius_adjoint]
  rw [adjoint_adjoint, numericalRadius_blockOp_offDiag_self,
    numericalRadius_add_I_smul_comm (T.isSelfAdjoint_modulus.pow 2)
      ((T†).isSelfAdjoint_modulus.pow 2),
    numericalRadius_add_I_smul_comm T.isSelfAdjoint_modulus (T†).isSelfAdjoint_modulus,
    hTadj_sq, ← sq, ← sq, add_comm ((T†).modulus ^ 2) (T.modulus ^ 2),
    Real.sqrt_mul_self (norm_nonneg _)] at h
  exact h.trans_eq (by ring)

/-- Sharpness of `numericalRadius_sq_le_quarter_sqrt_cartesian_modulus_add` for normal operators:
if `IsStarNormal T`, both sides equal `‖T‖ ^ 2` and their square roots equal `‖T‖`. -/
theorem numericalRadius_sq_eq_quarter_sqrt_cartesian_modulus_of_isStarNormal
    (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius ^ 2 = ‖T‖ ^ 2 ∧
      (1 / 4) * (√((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
          (T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2 * (T ^ 2).numericalRadius) +
        ‖T.modulus ^ 2 + (T†).modulus ^ 2‖) = ‖T‖ ^ 2 ∧
      √((1 / 4) * (√((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
          (T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2 * (T ^ 2).numericalRadius) +
        ‖T.modulus ^ 2 + (T†).modulus ^ 2‖)) = ‖T‖ := by
  have hw := blockNumericalRadiusEqOpNormOfNormal T
  have hnorm_sum : ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ = 2 * ‖T‖ ^ 2 := by
    rw [blockModulusAdjointEqOfNormal T, ← two_smul ℝ (T.modulus ^ 2), norm_smul,
      Real.norm_of_nonneg zero_le_two, blockNormModulusSqEqOpNormSq]
  have hrhs : (1 / 4) * (√((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
      (T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2 * (T ^ 2).numericalRadius) +
      ‖T.modulus ^ 2 + (T†).modulus ^ 2‖) = ‖T‖ ^ 2 := by
    rw [blockNumericalRadiusModulusSqAddIOfNormal T,
      blockNumericalRadiusModulusAddIOfNormal T,
      blockNumericalRadiusSqOfNormal T, hnorm_sum, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
      show 2 * (‖T‖ ^ 2) ^ 2 + 2 * ‖T‖ ^ 2 * ‖T‖ ^ 2 = (2 * ‖T‖ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  refine ⟨by rw [hw], hrhs, ?_⟩
  rw [hrhs, Real.sqrt_sq (norm_nonneg T)]

end Corollaries26And27

/-! ### `Fin 2` Separation and Strict Comparison Witnesses -/

section FinTwoWitnesses

private abbrev E₂Block := EuclideanSpace ℂ (Fin 2)

private noncomputable def e₀Block : E₂Block := EuclideanSpace.single 0 1
private noncomputable def e₁Block : E₂Block := EuclideanSpace.single 1 1

private lemma norm_e₀Block : ‖e₀Block‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
private lemma norm_e₁Block : ‖e₁Block‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1

private lemma inner_e₀Block_self : ⟪e₀Block, e₀Block⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_e₀Block, RCLike.ofReal_one, one_pow]

private lemma inner_e₁Block_self : ⟪e₁Block, e₁Block⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_e₁Block, RCLike.ofReal_one, one_pow]

private lemma inner_e₀Block_e₁Block : ⟪e₀Block, e₁Block⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)

private lemma inner_e₁Block_e₀Block : ⟪e₁Block, e₀Block⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)

private lemma inner_e₀Block_apply (x : E₂Block) : ⟪e₀Block, x⟫_ℂ = x.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₀Block]

private lemma inner_e₁Block_apply (x : E₂Block) : ⟪e₁Block, x⟫_ℂ = x.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₁Block]

private lemma rankOne_comp_rankOne_block (u v w z : E₂Block) :
    (rankOne ℂ u v) ∘L (rankOne ℂ w z) = ⟪v, w⟫_ℂ • rankOne ℂ u z := by
  ext x i
  simp only [comp_apply, rankOne_apply, smul_apply, inner_smul_right, smul_smul, mul_comm ⟪z, x⟫_ℂ]

private lemma modulus_sq_rankOne_block {u : E₂Block} (hu : ‖u‖ = 1) (v : E₂Block) :
    (rankOne ℂ u v).modulus ^ 2 = rankOne ℂ v v := by
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  rw [sq, mul_def, modulus_comp_modulus, adjoint_rankOne, rankOne_comp_rankOne_block, huu, one_smul]

private lemma rankOne_e₀Block_add_e₁Block :
    rankOne ℂ e₀Block e₀Block + rankOne ℂ e₁Block e₁Block = (1 : E₂Block →L[ℂ] E₂Block) := by
  ext x i
  simp only [add_apply, rankOne_apply, inner_e₀Block_apply, inner_e₁Block_apply]
  fin_cases i <;> simp [e₀Block, e₁Block]

private lemma three_smul_jordanShiftFinTwo_props :
    let T : E₂Block →L[ℂ] E₂Block := (3 : ℝ) • jordanShiftFinTwo
    T ^ 2 = 0 ∧
      T.modulus = (3 : ℝ) • rankOne ℂ e₁Block e₁Block ∧
      (T†).modulus = (3 : ℝ) • rankOne ℂ e₀Block e₀Block ∧
      (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius = 9 := by
  dsimp only
  set T : E₂Block →L[ℂ] E₂Block := (3 : ℝ) • jordanShiftFinTwo
  have hTc : T = (3 : ℂ) • rankOne ℂ e₀Block e₁Block := by
    ext x i; simp [T, jordanShiftFinTwo_def, e₀Block, e₁Block]
  have hT2 : T ^ 2 = 0 := by
    rw [sq, mul_def, hTc, smul_comp, comp_smul, rankOne_comp_rankOne_block, inner_e₁Block_e₀Block,
      zero_smul, smul_zero, smul_zero]
  have hT_mod : T.modulus = (3 : ℝ) • rankOne ℂ e₁Block e₁Block := by
    refine (eq_modulus_iff.mpr
      ⟨(isPositive_rankOne_self e₁Block).smul_of_nonneg (RCLike.ofReal_nonneg.mpr (by norm_num)),
        ?_⟩).symm
    change ((3 : ℝ) • rankOne ℂ e₁Block e₁Block) ∘L ((3 : ℝ) • rankOne ℂ e₁Block e₁Block) = T† ∘L T
    rw [← Complex.coe_smul, show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num,
      hTc, adjoint.map_smulₛₗ, adjoint_rankOne,
      smul_comp, comp_smul, smul_comp, comp_smul, smul_smul, smul_smul]
    congr 1
    · simp only [map_ofNat]
    · simp only [rankOne_comp_rankOne_block, inner_e₀Block_self, inner_e₁Block_self, one_smul]
  have hTadj_mod : (T†).modulus = (3 : ℝ) • rankOne ℂ e₀Block e₀Block := by
    refine (eq_modulus_iff.mpr
      ⟨(isPositive_rankOne_self e₀Block).smul_of_nonneg (RCLike.ofReal_nonneg.mpr (by norm_num)),
        ?_⟩).symm
    change ((3 : ℝ) • rankOne ℂ e₀Block e₀Block) ∘L ((3 : ℝ) • rankOne ℂ e₀Block e₀Block) =
      (T†)† ∘L T†
    rw [← Complex.coe_smul, show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num,
      adjoint_adjoint, hTc, adjoint.map_smulₛₗ,
      adjoint_rankOne, smul_comp, comp_smul, smul_comp, comp_smul, smul_smul, smul_smul]
    congr 1
    · simp only [map_ofNat]
    · simp only [rankOne_comp_rankOne_block, inner_e₀Block_self, inner_e₁Block_self, one_smul]
  have hP₀_sq : (rankOne ℂ e₀Block e₀Block) ^ 2 = rankOne ℂ e₀Block e₀Block := by
    rw [sq, mul_def, rankOne_comp_rankOne_block, inner_e₀Block_self, one_smul]
  have hP₁_sq : (rankOne ℂ e₁Block e₁Block) ^ 2 = rankOne ℂ e₁Block e₁Block := by
    rw [sq, mul_def, rankOne_comp_rankOne_block, inner_e₁Block_self, one_smul]
  set D : E₂Block →L[ℂ] E₂Block :=
    rankOne ℂ e₁Block e₁Block + Complex.I • rankOne ℂ e₀Block e₀Block
  have hcart_eq : T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2 = (9 : ℂ) • D := by
    rw [hT_mod, hTadj_mod, smul_pow, smul_pow, hP₀_sq, hP₁_sq, ← Complex.coe_smul,
      ← Complex.coe_smul]
    ext x i
    simp only [D, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  have hdiag_rad : D.numericalRadius = 1 := by
    refine le_antisymm ((D.numericalRadius_le_iff zero_le_one).mpr fun x hx ↦ ?_) ?_
    · have hinner : ⟪x, D x⟫_ℂ =
          ((‖x.ofLp 1‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((‖x.ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
        simp only [D, add_apply, smul_apply, rankOne_apply, inner_add_right, inner_smul_right,
          ← inner_conj_symm x e₁Block, ← inner_conj_symm x e₀Block, inner_e₀Block_apply,
          inner_e₁Block_apply]
        rw [mul_comm (x.ofLp 1), RCLike.conj_mul, mul_comm (x.ofLp 0), RCLike.conj_mul,
          Complex.ofReal_pow, Complex.ofReal_pow]
        rfl
      have hx_sq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = 1 := by
        have h := hx
        rw [← sq_eq_sq₀ (norm_nonneg x) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two] at h
        exact h
      rw [hinner, mul_comm Complex.I, Complex.norm_add_mul_I]
      refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
      nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
    · have h := D.norm_inner_apply_self_le_numericalRadius e₁Block
      have he₁_in : ⟪e₁Block, D e₁Block⟫_ℂ = 1 := by
        simp only [D, add_apply, smul_apply, rankOne_apply, inner_add_right, inner_smul_right,
          inner_e₁Block_self, inner_e₀Block_e₁Block]
        norm_num
      rw [he₁_in, norm_one, norm_e₁Block, one_pow, mul_one] at h
      exact h
  have hcart_rad : (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius = 9 := by
    rw [hcart_eq, numericalRadius_smul, hdiag_rad, mul_one]; norm_num
  exact ⟨hT2, hT_mod, hTadj_mod, hcart_rad⟩

/-- Concrete `Fin 2` witness (`T = rankOne ℂ (e₀ + e₁) e₀`, matrix `[[1, 0], [1, 0]]`) showing
that Dragomir's bound `(1 / 2) * ‖T‖ ^ 2 + (1 / 2) * (T ^ 2).numericalRadius = 1 + (1 + √2) / 4`
is strictly sharper than `(1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖`. -/
theorem exists_half_opNorm_sq_add_half_sq_lt_kittaneh_finTwo :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖T‖ ^ 2 = 2 ∧ T ^ 2 = T ∧ T.numericalRadius = (1 + √2) / 2 ∧
      (1 / 2) * ‖T‖ ^ 2 + (1 / 2) * (T ^ 2).numericalRadius <
        (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ := by
  let v : E₂Block := e₀Block + e₁Block
  let T : E₂Block →L[ℂ] E₂Block := rankOne ℂ v e₀Block
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    dsimp only [v]
    rw [norm_add_sq (𝕜 := ℂ), norm_e₀Block, norm_e₁Block, inner_e₀Block_e₁Block]; norm_num
  have hv_norm : ‖v‖ = √2 := by rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]
  have he₀v : ⟪e₀Block, v⟫_ℂ = 1 := by
    dsimp only [v]; rw [inner_add_right, inner_e₀Block_self, inner_e₀Block_e₁Block, add_zero]
  have hT_norm_sq : ‖T‖ ^ 2 = 2 := by
    dsimp only [T]; rw [norm_rankOne, norm_e₀Block, mul_one, hv_sq]
  have hT_sq : T ^ 2 = T := by
    dsimp only [T]; rw [sq, mul_def, rankOne_comp_rankOne_block, he₀v, one_smul]
  have hT_rad : T.numericalRadius = (1 + √2) / 2 := by
    dsimp only [T]; rw [numericalRadius_rankOne, hv_norm, norm_e₀Block, he₀v, norm_one]; ring
  set S : E₂Block →L[ℂ] E₂Block := T.modulus ^ 2 + (T†).modulus ^ 2
  have hTmod_sq : T.modulus ^ 2 = (2 : ℂ) • rankOne ℂ e₀Block e₀Block := by
    have hvv : ⟪v, v⟫_ℂ = 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hv_sq]
      norm_num
    dsimp only [T]
    rw [sq, mul_def, modulus_comp_modulus, adjoint_rankOne, rankOne_comp_rankOne_block, hvv]
  have hTadj_mod_sq : (T†).modulus ^ 2 = rankOne ℂ v v := by
    dsimp only [T]; rw [adjoint_rankOne, modulus_sq_rankOne_block norm_e₀Block v]
  let w : E₂Block := (2 : ℂ) • e₀Block + e₁Block
  have hw_sq : ‖w‖ ^ 2 = 5 := by
    dsimp only [w]
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_e₀Block, norm_e₁Block, inner_smul_left,
      inner_e₀Block_e₁Block]
    norm_num
  have hw_pos : 0 < ‖w‖ := by
    by_contra h0
    have hwn : ‖w‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg w)
    rw [hwn] at hw_sq; norm_num at hw_sq
  let u : E₂Block := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ hw_pos.ne']
  have he₀w : ⟪e₀Block, w⟫_ℂ = 2 := by
    dsimp only [w]
    rw [inner_add_right, inner_smul_right, inner_e₀Block_self, inner_e₀Block_e₁Block]; norm_num
  have hvw : ⟪v, w⟫_ℂ = 3 := by
    dsimp only [v, w]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_e₀Block_self, inner_e₀Block_e₁Block, inner_e₁Block_e₀Block, inner_e₁Block_self]
    norm_num
  have hwSw : ⟪w, S w⟫_ℂ = 17 := by
    dsimp only [S]
    rw [hTmod_sq, hTadj_mod_sq, add_apply, smul_apply, rankOne_apply, rankOne_apply,
      inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      ← inner_conj_symm w e₀Block, ← inner_conj_symm w v, he₀w, hvw]
    simp only [map_ofNat]; norm_num
  have hS_lower : 17 / 5 ≤ ‖S‖ := by
    have hinner_u : ⟪u, S u⟫_ℂ = ((17 / 5 : ℝ) : ℂ) := by
      dsimp only [u]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hwSw,
        ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_pow, hw_sq]
      push_cast; ring
    have hle := (@norm_inner_le_norm ℂ E₂Block _ _ _ u (S u)).trans
      (mul_le_mul_of_nonneg_left (S.le_opNorm u) (norm_nonneg u))
    rw [hinner_u, hu, one_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hle
    exact hle
  refine ⟨T, hT_norm_sq, hT_sq, hT_rad, ?_⟩
  rw [hT_norm_sq, hT_sq, hT_rad]
  have hsqrt2 : √2 < 9 / 5 := by
    rw [show (9 / 5 : ℝ) = √((9 / 5 : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

/-- Concrete `Fin 2` separation witness (`T = (3 : ℝ) • jordanShiftFinTwo`) where Kittaneh's
modulus-sum bound `(1 / 2) * ‖T.modulus + (T†).modulus‖ = 3 / 2` is strictly smaller than the
Cartesian modulus-square bound of `numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq`. -/
theorem three_smul_jordanShiftFinTwo_kittaneh_lt_cartesian :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (3 : ℝ) • jordanShiftFinTwo
    (1 / 2) * ‖T.modulus + (T†).modulus‖ = 3 / 2 ∧
      (1 / 2) * ‖T.modulus + (T†).modulus‖ <
        (1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
          2 * (T ^ 2).numericalRadius) := by
  dsimp only
  set T : E₂Block →L[ℂ] E₂Block := (3 : ℝ) • jordanShiftFinTwo
  obtain ⟨hT2, hT_mod, hTadj_mod, hcart_rad⟩ := three_smul_jordanShiftFinTwo_props
  have hkitt : (1 / 2) * ‖T.modulus + (T†).modulus‖ = 3 / 2 := by
    rw [hT_mod, hTadj_mod, ← smul_add, add_comm, rankOne_e₀Block_add_e₁Block, norm_smul, norm_one,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨hkitt, ?_⟩
  change (1 / 2) * ‖T.modulus + (T†).modulus‖ <
    (1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
      2 * (T ^ 2).numericalRadius)
  rw [hkitt, hcart_rad, hT2, numericalRadius_zero, mul_zero, add_zero]
  have h3_lt : (3 : ℝ) < √(√2 * 9) := by
    rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [Real.sqrt_pos.mpr zero_lt_two, Real.sq_sqrt zero_le_two])
  linarith

/-- Concrete `Fin 2` strict comparison witness (`T = (3 : ℝ) • jordanShiftFinTwo`) showing that
the squared bound of `numericalRadius_le_half_sqrt_sqrt_two_cartesian_modulus_sq` (`9 * √2 / 4`)
is strictly sharper than `numericalRadius_sq_le_half_sqrt_cartesian_sq_add` (`9 / 2`). -/
theorem three_smul_jordanShiftFinTwo_cartesian_sqrt_lt_cartesian_sq :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (3 : ℝ) • jordanShiftFinTwo
    ((1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
        2 * (T ^ 2).numericalRadius)) ^ 2 = 9 * √2 / 4 ∧
      (1 / 2) * √((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
        2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius) = 9 / 2 ∧
      ((1 / 2) * √(√2 * (T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius +
          2 * (T ^ 2).numericalRadius)) ^ 2 <
        (1 / 2) * √((T.modulus ^ 2 + Complex.I • (T†).modulus ^ 2).numericalRadius ^ 2 +
          2 * T.numericalRadius ^ 2 * (T ^ 2).numericalRadius) := by
  dsimp only
  obtain ⟨hT2, _, _, hcart_rad⟩ := three_smul_jordanShiftFinTwo_props
  rw [hcart_rad, hT2, numericalRadius_zero, mul_zero, add_zero, mul_zero, add_zero,
    mul_pow, Real.sq_sqrt (by positivity), Real.sqrt_sq (by positivity)]
  have hlt2 : √2 < 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  refine ⟨by ring, by norm_num, by linarith⟩

end FinTwoWitnesses

end Papers.arxiv_2310_03966
