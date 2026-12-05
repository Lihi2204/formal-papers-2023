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

public import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.BlockCartesian
public import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.Defs
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.Invariance

/-!
# Cartesian Decomposition, Accretive-Dissipative Identity, and Off-Diagonal Block Bounds

Formalization in Lean under standard Lean axioms of the second half of Section 2.4 ("Bounds for
the numerical radius") and the corresponding Introduction chain of Mohammad Sababheh and Hamid
Reza Moradi, *Numerical radius bounds via the Euclidean operator radius and norm*
(`arXiv:2310.03966v1`).

For bounded linear operators `A, B, T : H →L[ℂ] H` on a complex Hilbert space `H`, this module
establishes:
- Constructive proofs from Kato's mixed Cauchy–Schwarz inequality of the modulus-Cartesian
  upper bounds on `euclideanOpNormPair A B` and `euclideanOpRadiusPair A B`.
- The squared Cartesian numerical-radius chain comparing `T.numericalRadius ^ 2`,
  `euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ^ 2`,
  `((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ^ 2`, and
  `(1 / 2) * ‖T† ∘L T + T ∘L T†‖`.
- The exact Euclidean operator norm identity
  `euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) = T.numericalRadius` for
  accretive-dissipative operators (together with a non-normal witness on
  `EuclideanSpace ℂ (Fin 2)`), and the normal-operator collapse to `‖T‖`.
- Adjoint-pair refinements `T.numericalRadius ≤ (√2 / 2) * euclideanOpNormPair T (T†)` and
  off-diagonal `2 × 2` block numerical-radius bounds, including the repaired six-step Cartesian
  block chain, its accretive-dissipative specialization refining `‖T‖ ≤ √2 * T.numericalRadius`,
  and the norm-asymmetry bound
  `(blockOp 0 A (B†) 0).numericalRadius ≤ euclideanOpNormPair A B - |‖A‖ - ‖B‖| / 2`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2310_03966`:
- `euclideanOpNormPair_le_sqrt_numericalRadius_modulus_cartesian`,
  `euclideanOpRadiusPair_le_euclideanOpNormPair_and_modulus_cartesian`: modulus-Cartesian upper
  bounds on the Euclidean operator norm and radius of a pair `(A, B)`.
- `numericalRadius_sq_cartesian_chain`: full squared Cartesian chain from `T.numericalRadius ^ 2`
  to `(1 / 2) * ‖T† ∘L T + T ∘L T†‖`.
- `euclideanOpNormPair_realPart_imaginaryPart_eq_of_isAccretiveDissipative` and
  `exists_accretiveDissipative_not_normal_euclideanOpNormPair_eq_finTwo`: exact identity
  `‖(ℜ T, ℑ T)‖_e = w(T)` for accretive-dissipative operators and a non-normal `Fin 2` witness.
- `euclideanOpNormPair_realPart_imaginaryPart_eq_opNorm_of_isStarNormal`: collapse
  `‖(ℜ T, ℑ T)‖_e = w(|ℜ T| + I • |ℑ T|) = ‖T‖` for normal operators.
- `euclideanOpRadiusPair_self_adjoint_le_chain`,
  `numericalRadius_le_half_sqrt_two_euclideanOpNormPair_adjoint`: adjoint-pair refinements via
  `(T, T†)`.
- `numericalRadius_blockOp_offDiag_le_half_sqrt_two_euclideanOpNormPair`,
  `numericalRadius_blockOp_offDiag_le_modulus_cartesian`,
  `cartesian_blockOp_numericalRadius_chain`, `accretiveDissipative_blockOp_chain`: off-diagonal
  `2 × 2` block bounds, the six-step Cartesian block chain, and its accretive-dissipative form.
- `counterexample_literal_realPart_typo_lower_finTwo`,
  `counterexample_literal_realPart_typo_upper_finTwo`: concrete `EuclideanSpace ℂ (Fin 2)`
  counterexamples (`T = Complex.I • 1` and `T = 1`) refuting both literal `|ℜ T| + i |ℜ T|`
  inequalities.
- `numericalRadius_blockOp_offDiag_le_euclideanOpNormPair_sub`: off-diagonal block bound
  `w([[0, A], [B†, 0]]) ≤ ‖(A, B)‖_e - |‖A‖ - ‖B‖| / 2`.

## Source correspondence

`main.tex` (`arXiv:2310.03966v1`, Abstract line 45, Introduction
lines 125–135, and Section 2.4 lines 945–1075; declarations in `Papers.arxiv_2310_03966`):
- Eqs. `\eqref{24}` and `\eqref{23}` (lines 950–959) →
  `euclideanOpNormPair_le_sqrt_numericalRadius_modulus_cartesian`,
  `euclideanOpRadiusPair_le_euclideanOpNormPair_and_modulus_cartesian`.
- Corollary 2.8 (`\label{22}`, lines 945–971) →
  `numericalRadius_sq_le_euclideanOpNormPair_realPart_imaginaryPart_sq`,
  `euclideanOpNormPair_realPart_imaginaryPart_sq_le_modulus_sq`,
  `numericalRadius_modulus_realPart_imaginaryPart_sq_le_half_norm`,
  `numericalRadius_sq_cartesian_chain`.
- Corollary 2.9 (unlabelled, lines 974–976; Abstract line 45) →
  `euclideanOpNormPair_realPart_imaginaryPart_eq_of_isAccretiveDissipative`,
  `exists_accretiveDissipative_not_normal_euclideanOpNormPair_eq_finTwo`.
- Corollary 2.10 (unlabelled, lines 978–980) →
  `euclideanOpNormPair_realPart_imaginaryPart_eq_opNorm_of_isStarNormal`.
- Remark 2.6 (i) (unlabelled, lines 985–991) →
  `euclideanOpRadiusPair_self_adjoint_le_chain`,
  `numericalRadius_le_half_sqrt_two_euclideanOpNormPair_adjoint`.
- Off-diagonal block bounds and Remark 2.6 (ii) (lines 125–135 and 992–1036) →
  `numericalRadius_blockOp_offDiag_le_half_sqrt_two_euclideanOpNormPair`,
  `numericalRadius_blockOp_offDiag_le_modulus_cartesian`,
  `cartesian_blockOp_numericalRadius_chain`,
  `counterexample_literal_realPart_typo_lower_finTwo`,
  `counterexample_literal_realPart_typo_upper_finTwo`.
- Remark 2.6 (iii) (lines 1037–1047) →
  `accretiveDissipative_blockOp_chain`,
  `opNorm_le_sqrt_two_mul_numericalRadius_of_isAccretiveDissipative`.
- Theorem 2.7 (unlabelled, lines 1054–1075) →
  `numericalRadius_blockOp_offDiag_le_euclideanOpNormPair_sub`,
  `numericalRadius_blockOp_one_zero_eq_euclideanOpNormPair_sub_finTwo`.

## Formalization Notes

In `arXiv:2310.03966v1`, the fourth expression in the displayed chain of the Introduction (line
131) and Remark 2.6 (ii) (line 999) is printed with a repeated real-part modulus
$\frac{\sqrt{2}}{2}\omega(|\Re T| + \mathrm{i}|\Re T|)$, whereas lines 1027 and 1031 of the
authors' proof derive and use $\frac{\sqrt{2}}{2}\omega(|\Re T| + \mathrm{i}|\Im T|)$. Both
inequalities adjacent to the literal printed expression fail on `EuclideanSpace ℂ (Fin 2)`:
- At `T = Complex.I • 1`, `ℜ T = 0` and `ℑ T = 1`, giving `(√2 / 2) * ‖(ℜ T, ℑ T)‖_e = √2 / 2`
  while `(√2 / 2) * w(|ℜ T| + I • |ℜ T|) = 0`
  (`counterexample_literal_realPart_typo_lower_finTwo`).
- At `T = 1`, `ℜ T = 1` and `ℑ T = 0`, giving `(√2 / 2) * w(|ℜ T| + I • |ℜ T|) = 1` while
  `(√2 / 2) * √‖(ℜ T) ^ 2 + (ℑ T) ^ 2‖ = √2 / 2`
  (`counterexample_literal_realPart_typo_upper_finTwo`).
Replacing the second `|ℜ T|` by `|ℑ T|` matches lines 1027 and 1031 of the proof and holds for
every bounded operator `T : H →L[ℂ] H` (`cartesian_blockOp_numericalRadius_chain`).
-/

public section

namespace Papers.arxiv_2310_03966

open InnerProductSpace ContinuousLinearMap PaperLib.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

/-! ### Modulus-Cartesian Upper Bounds for Operator Pairs -/

section ModulusCartesianBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Quadratic-form reality and nonnegativity for the operator modulus `S.modulus` at any vector
`x : H`, together with the mixed Cauchy–Schwarz inequality at exponent `1 / 2`. -/
private lemma inner_modulus_eq_ofReal_re_and_nonneg (S : H →L[ℂ] H) (x : H) :
    0 ≤ (⟪x, S.modulus x⟫_ℂ).re ∧ ⟪x, S.modulus x⟫_ℂ = ((⟪x, S.modulus x⟫_ℂ).re : ℂ) := by
  have hsymm : ⟪S.modulus x, x⟫_ℂ = ⟪x, S.modulus x⟫_ℂ := S.isSelfAdjoint_modulus.isSymmetric x x
  have hrpow : ‖(S.modulus ^ (1 / 2 : ℝ)) x‖ ^ 2 = (⟪x, S.modulus x⟫_ℂ).re := by
    have h := norm_rpow_apply_sq S.modulus_nonneg (t := (1 / 2 : ℝ)) (by positivity) x
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      CFC.rpow_one S.modulus S.modulus_nonneg, hsymm] at h
    exact h
  have him : (⟪x, S.modulus x⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp ((inner_conj_symm (S.modulus x) x).trans hsymm)
  exact ⟨hrpow ▸ sq_nonneg _, Complex.ext (by simp) (by simp [him])⟩

/-- Mixed Cauchy–Schwarz inequality in quadratic-form form for `S : H →L[ℂ] H`:
`‖⟪y, S x⟫_ℂ‖ ^ 2 ≤ (⟪x, S.modulus x⟫_ℂ).re * (⟪y, (S†).modulus y⟫_ℂ).re`. -/
private lemma norm_inner_sq_le_re_inner_modulus_mul (S : H →L[ℂ] H) (x y : H) :
    ‖⟪y, S x⟫_ℂ‖ ^ 2 ≤ (⟪x, S.modulus x⟫_ℂ).re * (⟪y, (S†).modulus y⟫_ℂ).re := by
  have hkato := norm_inner_sq_le_re_inner_rpow_modulus_mul S (t := (1 / 2 : ℝ)) (by norm_num) x y
  rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    show (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 by norm_num,
    CFC.rpow_one S.modulus S.modulus_nonneg, CFC.rpow_one (S†).modulus (S†).modulus_nonneg,
    S.isSelfAdjoint_modulus.isSymmetric.apply_clm x x,
    (S†).isSelfAdjoint_modulus.isSymmetric.apply_clm y y] at hkato
  rwa [norm_inner_symm]

/-- Pointwise quadratic-form bound by the numerical radius of the modulus-Cartesian operator
`A.modulus + Complex.I • B.modulus` on a unit vector `x : H`. -/
private lemma sqrt_re_inner_modulus_sq_add_le_numericalRadius (A B : H →L[ℂ] H) {x : H}
    (hx : ‖x‖ = 1) :
    √((⟪x, A.modulus x⟫_ℂ).re ^ 2 + (⟪x, B.modulus x⟫_ℂ).re ^ 2) ≤
      (A.modulus + Complex.I • B.modulus).numericalRadius := by
  set a : ℝ := (⟪x, A.modulus x⟫_ℂ).re
  set b : ℝ := (⟪x, B.modulus x⟫_ℂ).re
  have hinner : ⟪x, (A.modulus + Complex.I • B.modulus) x⟫_ℂ = (a : ℂ) + Complex.I * (b : ℂ) := by
    rw [add_apply, smul_apply, inner_add_right, inner_smul_right,
      (inner_modulus_eq_ofReal_re_and_nonneg A x).2,
      (inner_modulus_eq_ofReal_re_and_nonneg B x).2]
  have hnorm : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
  have hnr := (A.modulus + Complex.I • B.modulus).norm_inner_apply_self_le_numericalRadius x
  rwa [hinner, hnorm, hx, one_pow, mul_one] at hnr

/-- Modulus-Cartesian upper bound on the Euclidean operator norm of a pair `(A, B)`:
`‖(A, B)‖_e ≤ √(w(|A| + I • |B|) * w(|A†| + I • |B†|))`. -/
theorem euclideanOpNormPair_le_sqrt_numericalRadius_modulus_cartesian (A B : H →L[ℂ] H) :
    euclideanOpNormPair A B ≤
      √((A.modulus + Complex.I • B.modulus).numericalRadius *
        ((A†).modulus + Complex.I • (B†).modulus).numericalRadius) := by
  set w₁ : ℝ := (A.modulus + Complex.I • B.modulus).numericalRadius
  set w₂ : ℝ := ((A†).modulus + Complex.I • (B†).modulus).numericalRadius
  refine Real.le_sqrt_of_sq_le ((euclideanOpNormPair_sq_le_iff
    (mul_nonneg (numericalRadius_nonneg _) (numericalRadius_nonneg _))).mpr fun x y hx hy ↦ ?_)
  set a₁ : ℝ := (⟪x, A.modulus x⟫_ℂ).re
  set b₁ : ℝ := (⟪x, B.modulus x⟫_ℂ).re
  set a₂ : ℝ := (⟪y, (A†).modulus y⟫_ℂ).re
  set b₂ : ℝ := (⟪y, (B†).modulus y⟫_ℂ).re
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)])
  calc ‖⟪y, A x⟫_ℂ‖ ^ 2 + ‖⟪y, B x⟫_ℂ‖ ^ 2
      ≤ a₁ * a₂ + b₁ * b₂ := add_le_add (norm_inner_sq_le_re_inner_modulus_mul A x y)
          (norm_inner_sq_le_re_inner_modulus_mul B x y)
    _ ≤ √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) := hcs
    _ ≤ w₁ * w₂ := mul_le_mul (sqrt_re_inner_modulus_sq_add_le_numericalRadius A B hx)
          (sqrt_re_inner_modulus_sq_add_le_numericalRadius (A†) (B†) hy)
          (Real.sqrt_nonneg _) (numericalRadius_nonneg _)

/-- Joint comparison bounding the Euclidean operator radius by the Euclidean operator norm and the
modulus-Cartesian numerical-radius geometric mean. -/
theorem euclideanOpRadiusPair_le_euclideanOpNormPair_and_modulus_cartesian (A B : H →L[ℂ] H) :
    euclideanOpRadiusPair A B ≤ euclideanOpNormPair A B ∧
      euclideanOpNormPair A B ≤
        √((A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius) :=
  ⟨euclideanOpRadiusPair_le_euclideanOpNormPair A B,
    euclideanOpNormPair_le_sqrt_numericalRadius_modulus_cartesian A B⟩

end ModulusCartesianBounds

/-! ### Cartesian Numerical-Radius Chain, Accretive-Dissipative Identity, and Normal Collapse -/

section CartesianDecompositionBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a self-adjoint operator `S : H →L[ℂ] H`, the square of `S.modulus` equals `S ^ 2`. -/
private lemma modulus_sq_eq_sq_of_isSelfAdjoint {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    S.modulus ^ 2 = S ^ 2 := by
  rw [sq, sq, mul_def, mul_def, modulus_comp_modulus, ← star_eq_adjoint, hS.star_eq]

/-- Unsquared lower bound `w(T) ≤ ‖(ℜ T, ℑ T)‖_e` from the Cartesian decomposition of `T`. -/
theorem numericalRadius_le_euclideanOpNormPair_realPart_imaginaryPart (T : H →L[ℂ] H) :
    T.numericalRadius ≤ euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) := by
  rw [← euclideanOpRadiusPair_realPart_imaginaryPart T]
  exact euclideanOpRadiusPair_le_euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H)

/-- Unsquared modulus-Cartesian upper bound `‖(ℜ T, ℑ T)‖_e ≤ w(|ℜ T| + I • |ℑ T|)` for the
Cartesian components of `T`. -/
theorem euclideanOpNormPair_realPart_imaginaryPart_le_modulus_cartesian (T : H →L[ℂ] H) :
    euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ≤
      ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius := by
  have h := euclideanOpNormPair_le_sqrt_numericalRadius_modulus_cartesian
    (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H)
  have hR_adj : (ℜ T : H →L[ℂ] H)† = (ℜ T : H →L[ℂ] H) := by
    rw [← star_eq_adjoint, (ℜ T).2.star_eq]
  have hI_adj : (ℑ T : H →L[ℂ] H)† = (ℑ T : H →L[ℂ] H) := by
    rw [← star_eq_adjoint, (ℑ T).2.star_eq]
  rw [hR_adj, hI_adj, Real.sqrt_mul_self (numericalRadius_nonneg _)] at h
  exact h

/-- Squared lower bound `w(T) ^ 2 ≤ ‖(ℜ T, ℑ T)‖_e ^ 2`. -/
theorem numericalRadius_sq_le_euclideanOpNormPair_realPart_imaginaryPart_sq (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤ euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ^ 2 :=
  pow_le_pow_left₀ T.numericalRadius_nonneg
    (numericalRadius_le_euclideanOpNormPair_realPart_imaginaryPart T) 2

/-- Squared middle bound `‖(ℜ T, ℑ T)‖_e ^ 2 ≤ w(|ℜ T| + I • |ℑ T|) ^ 2`. -/
theorem euclideanOpNormPair_realPart_imaginaryPart_sq_le_modulus_sq (T : H →L[ℂ] H) :
    euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ^ 2 ≤
      ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ^ 2 :=
  pow_le_pow_left₀ (euclideanOpNormPair_nonneg _ _)
    (euclideanOpNormPair_realPart_imaginaryPart_le_modulus_cartesian T) 2

/-- Squared upper bound `w(|ℜ T| + I • |ℑ T|) ^ 2 ≤ (1 / 2) * ‖T† ∘L T + T ∘L T†‖`. -/
theorem numericalRadius_modulus_realPart_imaginaryPart_sq_le_half_norm (T : H →L[ℂ] H) :
    ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ^ 2 ≤
      (1 / 2) * ‖T† ∘L T + T ∘L T†‖ := by
  calc ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ^ 2
      ≤ ‖(ℜ T : H →L[ℂ] H).modulus ^ 2 + (ℑ T : H →L[ℂ] H).modulus ^ 2‖ :=
        numericalRadius_sq_add_I_smul_le (isSelfAdjoint_modulus _) (isSelfAdjoint_modulus _)
    _ = ‖(ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2‖ := by
        rw [modulus_sq_eq_sq_of_isSelfAdjoint (ℜ T).2, modulus_sq_eq_sq_of_isSelfAdjoint (ℑ T).2]
    _ = (1 / 2) * ‖T† ∘L T + T ∘L T†‖ := norm_realPart_sq_add_imaginaryPart_sq T

/-- Full squared Cartesian chain for `T : H →L[ℂ] H`:
`w(T) ^ 2 ≤ ‖(ℜ T, ℑ T)‖_e ^ 2 ≤ w(|ℜ T| + I • |ℑ T|) ^ 2 ≤ (1 / 2) * ‖T† ∘L T + T ∘L T†‖`. -/
theorem numericalRadius_sq_cartesian_chain (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤ euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ^ 2 ∧
      euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ^ 2 ≤
        ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ^ 2 ∧
      ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ^ 2 ≤
        (1 / 2) * ‖T† ∘L T + T ∘L T†‖ :=
  ⟨numericalRadius_sq_le_euclideanOpNormPair_realPart_imaginaryPart_sq T,
    euclideanOpNormPair_realPart_imaginaryPart_sq_le_modulus_sq T,
    numericalRadius_modulus_realPart_imaginaryPart_sq_le_half_norm T⟩

/-- For an accretive-dissipative Hilbert-space operator `T`, the Euclidean operator norm of its
Cartesian pair `(ℜ T, ℑ T)` equals its numerical radius `T.numericalRadius`. -/
theorem euclideanOpNormPair_realPart_imaginaryPart_eq_of_isAccretiveDissipative
    {T : H →L[ℂ] H} (hT : IsAccretiveDissipative T) :
    euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) = T.numericalRadius := by
  refine le_antisymm ?_ (numericalRadius_le_euclideanOpNormPair_realPart_imaginaryPart T)
  calc euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H)
      ≤ ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius :=
        euclideanOpNormPair_realPart_imaginaryPart_le_modulus_cartesian T
    _ = ((ℜ T : H →L[ℂ] H) + Complex.I • (ℑ T : H →L[ℂ] H)).numericalRadius := by
        rw [hT.modulus_realPart_eq, hT.modulus_imaginaryPart_eq]
    _ = T.numericalRadius := by rw [realPart_add_I_smul_imaginaryPart]

/-- Non-normal intended-domain witness on `EuclideanSpace ℂ (Fin 2)`: the shifted Jordan block
`T = (2 + Complex.I) • 1 + jordanShiftFinTwo` is accretive-dissipative, not normal, and satisfies
`euclideanOpNormPair (ℜ T) (ℑ T) = T.numericalRadius`. -/
theorem exists_accretiveDissipative_not_normal_euclideanOpNormPair_eq_finTwo :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsAccretiveDissipative T ∧ ¬ IsStarNormal T ∧
        euclideanOpNormPair
          (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (ℑ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          T.numericalRadius := by
  refine ⟨(2 + Complex.I) • 1 + jordanShiftFinTwo,
    isAccretiveDissipative_two_add_I_smul_one_add_jordanShiftFinTwo,
    not_isStarNormal_two_add_I_smul_one_add_jordanShiftFinTwo, ?_⟩
  exact euclideanOpNormPair_realPart_imaginaryPart_eq_of_isAccretiveDissipative
    isAccretiveDissipative_two_add_I_smul_one_add_jordanShiftFinTwo

/-- The numerical radius of a normal Hilbert-space operator equals its operator norm. -/
private lemma numericalRadius_eq_opNorm_of_isStarNormal (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius = ‖T‖ := by
  refine le_antisymm T.numericalRadius_le_opNorm ?_
  calc ‖T‖ = (‖T‖₊ : ℝ) := rfl
    _ = (‖T‖₊ : ENNReal).toReal := (ENNReal.coe_toReal ‖T‖₊).symm
    _ = (spectralRadius ℂ T).toReal := by
        rw [IsStarNormal.spectralRadius_eq_nnNorm T]
    _ ≤ T.numericalRadius := T.toReal_spectralRadius_le_numericalRadius

/-- For a normal Hilbert-space operator `T`, the Euclidean operator norm of `(ℜ T, ℑ T)` and the
numerical radius of `|ℜ T| + I • |ℑ T|` both coincide with the operator norm `‖T‖`. -/
theorem euclideanOpNormPair_realPart_imaginaryPart_eq_opNorm_of_isStarNormal
    (T : H →L[ℂ] H) [IsStarNormal T] :
    euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) =
        ((ℜ T : H →L[ℂ] H).modulus +
          Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ∧
      ((ℜ T : H →L[ℂ] H).modulus +
          Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius = ‖T‖ := by
  have hnr : T.numericalRadius = ‖T‖ := numericalRadius_eq_opNorm_of_isStarNormal T
  have hle₁ : ‖T‖ ≤ euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) :=
    hnr ▸ numericalRadius_le_euclideanOpNormPair_realPart_imaginaryPart T
  have hle₂ : euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ≤
      ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius :=
    euclideanOpNormPair_realPart_imaginaryPart_le_modulus_cartesian T
  have hsymm_norm : (1 / 2) * ‖T† ∘L T + T ∘L T†‖ = ‖T‖ ^ 2 := by
    have hcomm : T ∘L T† = T† ∘L T := by
      rw [← mul_def, ← mul_def, ← star_eq_adjoint, IsStarNormal.star_comm_self.eq.symm]
    have htwo : T† ∘L T + T† ∘L T = (2 : ℝ) • (T† ∘L T) := (two_smul ℝ (T† ∘L T)).symm
    rw [hcomm, htwo, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_def,
      ← star_eq_adjoint, CStarRing.norm_star_mul_self, ← sq]
    ring
  have hsq₃ : ((ℜ T : H →L[ℂ] H).modulus +
        Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ^ 2 ≤ ‖T‖ ^ 2 :=
    (numericalRadius_modulus_realPart_imaginaryPart_sq_le_half_norm T).trans_eq hsymm_norm
  have hle₃ : ((ℜ T : H →L[ℂ] H).modulus +
        Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ≤ ‖T‖ := by
    have h := Real.sqrt_le_sqrt hsq₃
    rwa [Real.sqrt_sq (numericalRadius_nonneg _), Real.sqrt_sq (norm_nonneg T)] at h
  have heq₂ : ((ℜ T : H →L[ℂ] H).modulus +
        Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius = ‖T‖ :=
    le_antisymm hle₃ (hle₁.trans hle₂)
  have heq₁ : euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) = ‖T‖ :=
    le_antisymm (hle₂.trans hle₃) hle₁
  exact ⟨heq₁.trans heq₂.symm, heq₂⟩

end CartesianDecompositionBounds

/-! ### Adjoint-Pair Refinements and Off-Diagonal `2 × 2` Block Numerical-Radius Chains -/

section AdjointAndBlockChains

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint-pair chain `√2 * w(T) = w_e(T, T†) ≤ ‖(T, T†)‖_e ≤ w(|T| + I • |T†|)`. -/
theorem euclideanOpRadiusPair_self_adjoint_le_chain (T : H →L[ℂ] H) :
    √2 * T.numericalRadius = euclideanOpRadiusPair T (T†) ∧
      euclideanOpRadiusPair T (T†) ≤ euclideanOpNormPair T (T†) ∧
      euclideanOpNormPair T (T†) ≤
        (T.modulus + Complex.I • (T†).modulus).numericalRadius := by
  refine ⟨(euclideanOpRadiusPair_self_adjoint T).symm,
    euclideanOpRadiusPair_le_euclideanOpNormPair T (T†), ?_⟩
  have h := euclideanOpNormPair_le_sqrt_numericalRadius_modulus_cartesian T (T†)
  have hcomm : ((T†).modulus + Complex.I • ((T†)†).modulus).numericalRadius =
      (T.modulus + Complex.I • (T†).modulus).numericalRadius := by
    rw [adjoint_adjoint]
    exact numericalRadius_add_I_smul_comm T.isSelfAdjoint_modulus (T†).isSelfAdjoint_modulus
  rw [hcomm, Real.sqrt_mul_self (numericalRadius_nonneg _)] at h
  exact h

private lemma sqrt_two_mul_half_sqrt_two : √2 * (√2 / 2) = 1 := by
  rw [mul_div_assoc', Real.mul_self_sqrt (by positivity), div_self two_ne_zero]

private lemma half_sqrt_two_mul_sqrt_two : (√2 / 2) * √2 = 1 := by
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by positivity), div_self two_ne_zero]

/-- Normalized adjoint-pair numerical-radius refinement:
`w(T) ≤ (√2 / 2) * ‖(T, T†)‖_e ≤ (√2 / 2) * w(|T| + I • |T†|)`. -/
theorem numericalRadius_le_half_sqrt_two_euclideanOpNormPair_adjoint (T : H →L[ℂ] H) :
    T.numericalRadius ≤ (√2 / 2) * euclideanOpNormPair T (T†) ∧
      (√2 / 2) * euclideanOpNormPair T (T†) ≤
        (√2 / 2) * (T.modulus + Complex.I • (T†).modulus).numericalRadius := by
  obtain ⟨h₁, h₂, h₃⟩ := euclideanOpRadiusPair_self_adjoint_le_chain T
  refine ⟨?_, mul_le_mul_of_nonneg_left h₃ (by positivity)⟩
  calc T.numericalRadius = ((√2 / 2) * √2) * T.numericalRadius := by
        rw [half_sqrt_two_mul_sqrt_two, one_mul]
    _ = (√2 / 2) * (√2 * T.numericalRadius) := mul_assoc _ _ _
    _ ≤ (√2 / 2) * euclideanOpNormPair T (T†) :=
        mul_le_mul_of_nonneg_left (h₁.le.trans h₂) (by positivity)

/-- Upper bound on the numerical radius of an off-diagonal `2 × 2` block operator in terms of
the Euclidean operator norm: `w([[0, A], [B†, 0]]) ≤ (√2 / 2) * ‖(A, B)‖_e`. -/
theorem numericalRadius_blockOp_offDiag_le_half_sqrt_two_euclideanOpNormPair (A B : H →L[ℂ] H) :
    (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius ≤ (√2 / 2) * euclideanOpNormPair A B := by
  rw [numericalRadius_blockOp_eq_half_sSup A B]
  have hsup : sSup (Set.range fun θ : ℝ ↦ ‖A + Complex.exp (θ * Complex.I) • B‖) ≤
      √2 * euclideanOpNormPair A B := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    set c₁ : ℂ := ((√2 / 2 : ℝ) : ℂ)
    set c₂ : ℂ := ((√2 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)
    have hc₁ : ‖c₁‖ = √2 / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc₂ : ‖c₂‖ = √2 / 2 := by rw [norm_mul, hc₁, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsq : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    have hle := norm_smul_add_smul_le_euclideanOpNormPair (c₁ := c₁) (c₂ := c₂) A B
      (by rw [hc₁, hc₂, hsq]; norm_num)
    rw [show c₁ • A + c₂ • B = ((√2 / 2 : ℝ) : ℂ) • (A + Complex.exp (θ * Complex.I) • B) by
      rw [smul_add, smul_smul], norm_smul, hc₁] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2)
    rwa [← mul_assoc, sqrt_two_mul_half_sqrt_two, one_mul] at hmul
  exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (by ring)

/-- Off-diagonal `2 × 2` block numerical-radius chain through the Euclidean operator norm and
the modulus-Cartesian numerical-radius geometric mean. -/
theorem numericalRadius_blockOp_offDiag_le_modulus_cartesian (A B : H →L[ℂ] H) :
    (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius ≤ (√2 / 2) * euclideanOpNormPair A B ∧
      (√2 / 2) * euclideanOpNormPair A B ≤
        (√2 / 2) * √((A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius) :=
  ⟨numericalRadius_blockOp_offDiag_le_half_sqrt_two_euclideanOpNormPair A B,
    mul_le_mul_of_nonneg_left
      (euclideanOpNormPair_le_sqrt_numericalRadius_modulus_cartesian A B) (by positivity)⟩

/-- Lower bound `(1 / 2) * ‖T‖ ≤ w([[0, ℜ T], [ℑ T, 0]])` for the Cartesian off-diagonal block
operator of `T`. -/
theorem half_opNorm_le_numericalRadius_blockOp_realPart_imaginaryPart (T : H →L[ℂ] H) :
    (1 / 2) * ‖T‖ ≤
      (blockOp (0 : H →L[ℂ] H) (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) 0).numericalRadius := by
  have hI_adj : (ℑ T : H →L[ℂ] H)† = (ℑ T : H →L[ℂ] H) := by
    rw [← star_eq_adjoint, (ℑ T).2.star_eq]
  rw [← hI_adj, numericalRadius_blockOp_eq_half_sSup (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H)]
  refine mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_range_norm_add_exp_mul_I _ _) ⟨Real.pi / 2, ?_⟩) (by positivity)
  dsimp only
  have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    simpa [div_mul_eq_mul_div] using Complex.exp_pi_div_two_mul_I
  rw [hexp, realPart_add_I_smul_imaginaryPart]

/-- Six-step Cartesian off-diagonal block numerical-radius chain for `T : H →L[ℂ] H`:
`(1 / 2) * ‖T‖ ≤ w([[0, ℜ T], [ℑ T, 0]]) ≤ (√2 / 2) * ‖(ℜ T, ℑ T)‖_e ≤`
`(√2 / 2) * w(|ℜ T| + I • |ℑ T|) ≤ (√2 / 2) * √‖(ℜ T) ^ 2 + (ℑ T) ^ 2‖ ≤`
`(√2 / 2) * √(‖ℜ T‖ ^ 2 + ‖ℑ T‖ ^ 2) ≤ w(T)`. -/
theorem cartesian_blockOp_numericalRadius_chain (T : H →L[ℂ] H) :
    (1 / 2) * ‖T‖ ≤
        (blockOp (0 : H →L[ℂ] H) (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) 0).numericalRadius ∧
      (blockOp (0 : H →L[ℂ] H) (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) 0).numericalRadius ≤
        (√2 / 2) * euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ∧
      (√2 / 2) * euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ≤
        (√2 / 2) *
          ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ∧
      (√2 / 2) *
          ((ℜ T : H →L[ℂ] H).modulus + Complex.I • (ℑ T : H →L[ℂ] H).modulus).numericalRadius ≤
        (√2 / 2) * √‖(ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2‖ ∧
      (√2 / 2) * √‖(ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2‖ ≤
        (√2 / 2) * √(‖(ℜ T : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H)‖ ^ 2) ∧
      (√2 / 2) * √(‖(ℜ T : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H)‖ ^ 2) ≤
        T.numericalRadius := by
  set R : H →L[ℂ] H := (ℜ T : H →L[ℂ] H)
  set J : H →L[ℂ] H := (ℑ T : H →L[ℂ] H)
  have hJ_adj : J† = J := by rw [← star_eq_adjoint, (ℑ T).2.star_eq]
  have hstep2 : (blockOp (0 : H →L[ℂ] H) R J 0).numericalRadius ≤
      (√2 / 2) * euclideanOpNormPair R J := by
    conv_lhs => rw [← hJ_adj]
    exact numericalRadius_blockOp_offDiag_le_half_sqrt_two_euclideanOpNormPair R J
  have hstep4 : (√2 / 2) * (R.modulus + Complex.I • J.modulus).numericalRadius ≤
      (√2 / 2) * √‖R ^ 2 + J ^ 2‖ := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := numericalRadius_add_I_smul_le_sqrt R.isSelfAdjoint_modulus J.isSelfAdjoint_modulus
    rwa [modulus_sq_eq_sq_of_isSelfAdjoint (ℜ T).2,
      modulus_sq_eq_sq_of_isSelfAdjoint (ℑ T).2] at h
  have hstep5 : (√2 / 2) * √‖R ^ 2 + J ^ 2‖ ≤ (√2 / 2) * √(‖R‖ ^ 2 + ‖J‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have hR_sq : ‖R ^ 2‖ ≤ ‖R‖ ^ 2 := by rw [sq, mul_def, sq]; exact opNorm_comp_le R R
    have hJ_sq : ‖J ^ 2‖ ≤ ‖J‖ ^ 2 := by rw [sq, mul_def, sq]; exact opNorm_comp_le J J
    exact (norm_add_le _ _).trans (add_le_add hR_sq hJ_sq)
  have hstep6 : (√2 / 2) * √(‖R‖ ^ 2 + ‖J‖ ^ 2) ≤ T.numericalRadius := by
    have hR_le : ‖R‖ ≤ T.numericalRadius := by
      simpa [R, cartesianSlice_zero_angle T] using norm_cartesianSlice_le_numericalRadius T 0
    have hJ_le : ‖J‖ ≤ T.numericalRadius := by
      simpa [J, cartesianSlice_pi_div_two T] using
        norm_cartesianSlice_le_numericalRadius T (Real.pi / 2)
    have hsum_le : ‖R‖ ^ 2 + ‖J‖ ^ 2 ≤ (√2 * T.numericalRadius) ^ 2 := by
      have hR2 := pow_le_pow_left₀ (norm_nonneg R) hR_le 2
      have hJ2 := pow_le_pow_left₀ (norm_nonneg J) hJ_le 2
      have hsq2 : (√2 * T.numericalRadius) ^ 2 = 2 * T.numericalRadius ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hsqrt_le : √(‖R‖ ^ 2 + ‖J‖ ^ 2) ≤ √2 * T.numericalRadius :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) T.numericalRadius_nonneg))
    exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq
      (by rw [← mul_assoc, half_sqrt_two_mul_sqrt_two, one_mul])
  exact ⟨half_opNorm_le_numericalRadius_blockOp_realPart_imaginaryPart T, hstep2,
    mul_le_mul_of_nonneg_left
      (euclideanOpNormPair_realPart_imaginaryPart_le_modulus_cartesian T) (by positivity),
    hstep4, hstep5, hstep6⟩

/-- Accretive-dissipative refinement of `‖T‖ ≤ √2 * w(T)` through the off-diagonal Cartesian
block operator and the Euclidean operator norm of `(ℜ T, ℑ T)`. -/
theorem accretiveDissipative_blockOp_chain {T : H →L[ℂ] H} (hT : IsAccretiveDissipative T) :
    (√2 / 2) * ‖T‖ ≤
        √2 * (blockOp (0 : H →L[ℂ] H) (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) 0).numericalRadius ∧
      √2 * (blockOp (0 : H →L[ℂ] H) (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) 0).numericalRadius ≤
        euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ∧
      euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ≤ T.numericalRadius ∧
      ‖T‖ ≤ √2 * T.numericalRadius := by
  obtain ⟨hc₁, hc₂, _, _, _, _⟩ := cartesian_blockOp_numericalRadius_chain T
  have h₁ : (√2 / 2) * ‖T‖ ≤
      √2 * (blockOp (0 : H →L[ℂ] H) (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) 0).numericalRadius := by
    have hm := mul_le_mul_of_nonneg_left hc₁ (Real.sqrt_nonneg 2)
    rwa [← mul_assoc, show √2 * (1 / 2 : ℝ) = √2 / 2 by ring] at hm
  have h₂ : √2 *
      (blockOp (0 : H →L[ℂ] H) (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) 0).numericalRadius ≤
      euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) := by
    have hm := mul_le_mul_of_nonneg_left hc₂ (Real.sqrt_nonneg 2)
    rwa [← mul_assoc, sqrt_two_mul_half_sqrt_two, one_mul] at hm
  have h₃ : euclideanOpNormPair (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) ≤ T.numericalRadius :=
    (euclideanOpNormPair_realPart_imaginaryPart_eq_of_isAccretiveDissipative hT).le
  have h₄ : ‖T‖ ≤ √2 * T.numericalRadius := by
    have hm := mul_le_mul_of_nonneg_left ((h₁.trans h₂).trans h₃) (Real.sqrt_nonneg 2)
    rwa [← mul_assoc, sqrt_two_mul_half_sqrt_two, one_mul] at hm
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Operator-norm bound `‖T‖ ≤ √2 * T.numericalRadius` for an accretive-dissipative operator. -/
theorem opNorm_le_sqrt_two_mul_numericalRadius_of_isAccretiveDissipative
    {T : H →L[ℂ] H} (hT : IsAccretiveDissipative T) :
    ‖T‖ ≤ √2 * T.numericalRadius :=
  (accretiveDissipative_blockOp_chain hT).2.2.2

end AdjointAndBlockChains

/-! ### Counterexamples to the Repeated Real-Part Typo on `EuclideanSpace ℂ (Fin 2)` -/

section ErrataCounterexamples

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` (witnessed by `T = Complex.I • 1`, where
`ℜ T = 0` and `ℑ T = 1`) refuting the literal lower inequality
`(√2 / 2) * ‖(ℜ T, ℑ T)‖_e ≤ (√2 / 2) * w(|ℜ T| + I • |ℜ T|)`. -/
theorem counterexample_literal_realPart_typo_lower_finTwo :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ¬ ((√2 / 2) * euclideanOpNormPair
            (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
            (ℑ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          (√2 / 2) * ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus +
            Complex.I • (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus
            ).numericalRadius) := by
  set E₂ := EuclideanSpace ℂ (Fin 2)
  refine ⟨Complex.I • (1 : E₂ →L[ℂ] E₂), ?_⟩
  have h1_sa : IsSelfAdjoint (1 : E₂ →L[ℂ] E₂) := IsSelfAdjoint.one (E₂ →L[ℂ] E₂)
  have hR : (ℜ (Complex.I • (1 : E₂ →L[ℂ] E₂)) : E₂ →L[ℂ] E₂) = 0 := by
    simp [realPart_I_smul, h1_sa.imaginaryPart]
  have hJ : (ℑ (Complex.I • (1 : E₂ →L[ℂ] E₂)) : E₂ →L[ℂ] E₂) = 1 := by
    rw [imaginaryPart_I_smul, h1_sa.coe_realPart]
  rw [hR, hJ, euclideanOpNormPair_zero_left, norm_one, mul_one, modulus_zero, smul_zero,
    add_zero, numericalRadius_zero, mul_zero]
  exact not_le.mpr (by positivity)

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` (witnessed by `T = 1`, where `ℜ T = 1` and
`ℑ T = 0`) refuting the literal upper inequality
`(√2 / 2) * w(|ℜ T| + I • |ℜ T|) ≤ (√2 / 2) * √‖(ℜ T) ^ 2 + (ℑ T) ^ 2‖`. -/
theorem counterexample_literal_realPart_typo_upper_finTwo :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ¬ ((√2 / 2) * ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus +
            Complex.I • (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus
            ).numericalRadius ≤
          (√2 / 2) * √‖(ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2 +
            (ℑ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2‖) := by
  set E₂ := EuclideanSpace ℂ (Fin 2)
  refine ⟨(1 : E₂ →L[ℂ] E₂), ?_⟩
  have h1_sa : IsSelfAdjoint (1 : E₂ →L[ℂ] E₂) := IsSelfAdjoint.one (E₂ →L[ℂ] E₂)
  have hR : (ℜ (1 : E₂ →L[ℂ] E₂) : E₂ →L[ℂ] E₂) = 1 := h1_sa.coe_realPart
  have hJ : (ℑ (1 : E₂ →L[ℂ] E₂) : E₂ →L[ℂ] E₂) = 0 := by simp [h1_sa.imaginaryPart]
  have hcomb : (1 : E₂ →L[ℂ] E₂) + Complex.I • (1 : E₂ →L[ℂ] E₂) =
      (1 + Complex.I) • (1 : E₂ →L[ℂ] E₂) := by rw [add_smul, one_smul]
  have hnorm_1I : ‖(1 + Complex.I : ℂ)‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  rw [hR, hJ, modulus_one, hcomb, numericalRadius_smul, numericalRadius_one, mul_one, hnorm_1I,
    half_sqrt_two_mul_sqrt_two, one_pow, zero_pow two_ne_zero, add_zero, norm_one,
    Real.sqrt_one, mul_one]
  intro hle
  have hlt : √2 < (2 : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

end ErrataCounterexamples

/-! ### Off-Diagonal Block Numerical-Radius Bound with Norm-Asymmetry Subtraction -/

section NormAsymmetryBlockBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Off-diagonal `2 × 2` block numerical-radius bound with norm-asymmetry subtraction:
`w([[0, A], [B†, 0]]) ≤ ‖(A, B)‖_e - |‖A‖ - ‖B‖| / 2`. -/
theorem numericalRadius_blockOp_offDiag_le_euclideanOpNormPair_sub (A B : H →L[ℂ] H) :
    (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius ≤
      euclideanOpNormPair A B - |‖A‖ - ‖B‖| / 2 := by
  have hmax : max ‖A‖ ‖B‖ ≤ euclideanOpNormPair A B := max_opNorm_le_euclideanOpNormPair A B
  have hblock : 2 * (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius ≤ ‖A‖ + ‖B‖ :=
    two_mul_numericalRadius_blockOp_le_norm_add_norm A B
  have hmax_eq : (‖A‖ + ‖B‖) / 2 + |‖A‖ - ‖B‖| / 2 = max ‖A‖ ‖B‖ := by
    rcases le_total ‖A‖ ‖B‖ with hAB | hBA
    · rw [max_eq_right hAB, abs_of_nonpos (sub_nonpos.mpr hAB)]; ring
    · rw [max_eq_left hBA, abs_of_nonneg (sub_nonneg.mpr hBA)]; ring
  linarith

/-- Exact attainment on `EuclideanSpace ℂ (Fin 2)`: for `A = 1` and `B = 0`, both sides of
`numericalRadius_blockOp_offDiag_le_euclideanOpNormPair_sub` equal `1 / 2`, strictly improving on
`euclideanOpNormPair 1 0 = 1`. -/
theorem numericalRadius_blockOp_one_zero_eq_euclideanOpNormPair_sub_finTwo :
    (blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 1
        ((0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))†) 0).numericalRadius =
      euclideanOpNormPair
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 0 -
        |‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ -
          ‖(0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖| / 2 := by
  rw [map_zero, numericalRadius_blockOp_one_zero, euclideanOpNormPair_zero_right, norm_one,
    norm_zero, sub_zero, abs_one]
  norm_num

end NormAsymmetryBlockBound

end Papers.arxiv_2310_03966
