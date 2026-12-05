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
public import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.Defs
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.Modulus
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockIdentities
import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.Invariance
import PaperLib.Analysis.InnerProductSpace.KatoInequality
import Papers.arxiv_2310_03966.GeneralizedCauchySchwarz

/-!
# Preliminaries and Upper Bounds for the Euclidean Operator Radius

Formalization in Lean under standard Lean axioms of Section 1 introductory operator bounds and
lemmas (lines 68–176) and Section 2.2 ("Upper bounds for $\omega_e(\cdot,\cdot)$", lines 268–505)
of Mohammad Sababheh and Hamid Reza Moradi, *Numerical radius bounds via the Euclidean operator
radius and norm* (`arXiv:2310.03966v1`). Mathlib's inner product `⟪u, v⟫_ℂ` is conjugate-linear
in the first slot ($\langle u, v \rangle_{\mathrm{paper}} = \langle v, u \rangle_{\mathbb{C}}$).

## Main declarations

- `Papers.arxiv_2310_03966.half_opNorm_le_numericalRadius_and_le_opNorm`,
  `Papers.arxiv_2310_03966.half_norm_modulus_add_sq_le_half_norm_modulus_sq_add`,
  `Papers.arxiv_2310_03966.numericalRadius_le_half_norm_modulus_add_and_sq_le`: equivalence of
  numerical radius and operator norm, Kittaneh's modulus bounds, and convexity comparison.
- `Papers.arxiv_2310_03966.numericalRadius_blockOp_offDiag_eq_half_sSup`,
  `Papers.arxiv_2310_03966.numericalRadius_blockOp_offDiag_le_half_add`,
  `Papers.arxiv_2310_03966.norm_inner_apply_le_sqrt_modulus_inner`,
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_le_sqrt_numericalRadius_mul_opNorm_add`,
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_le_sqrt_half_opNorm_sq_add_of_sq_eq_zero`:
  off-diagonal block numerical radius formula, mixed Schwarz inequality, and introductory
  `w_e(A, B)` bounds (including square-zero operators).
- `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_sqrt_numericalRadius_opNorm`,
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq`,
  `Papers.arxiv_2310_03966.numericalRadius_sq_le_quarter_of_thm22`,
  `Papers.arxiv_2310_03966.thm22_rhs_le_thm21_rhs_of_numericalRadius_le`,
  `Papers.arxiv_2310_03966.exists_thm21_rhs_lt_thm22_rhs_finTwo`:
  operator-norm and adjoint-modulus upper bounds for `w_e(A, B) ^ 2`, specialization `A = T,
  B = T†`, conditional dominance when `w(A ∘L B†) ≤ w(B† ∘L A)`, and `Fin 2` counterexample.
- `Papers.arxiv_2310_03966.norm_inner_sq_add_le_sqrt_fourth_cartesian`,
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_sqrt_fourth_cartesian`,
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_sqrt_cartesian_modulus_sq_mul`,
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_norm_modulus_sq_add`,
  `Papers.arxiv_2310_03966.jordanShiftFinTwo_radius_bounds_lt_modulus_sq_add`,
  `Papers.arxiv_2310_03966.exists_norm_modulus_sq_add_lt_radius_bounds_finTwo`:
  Cartesian modulus-square bounds for `w_e(A, B) ^ 2`, Popescu's modulus-square bound, and
  two-sided `Fin 2` incomparability witnesses.

## Source correspondence

`main.tex` (`arXiv:2310.03966v1`, lines 68–176 and 268–505):
- Eq. `(1.1)` (`\label{eq_intro_equiv}`, line 69) →
  `Papers.arxiv_2310_03966.half_opNorm_le_numericalRadius_and_le_opNorm`.
- Eqs. `(1.2)`–`(1.3)` (`\label{eq_kitt_1}`, lines 78–86) →
  `Papers.arxiv_2310_03966.half_norm_modulus_add_sq_le_half_norm_modulus_sq_add`,
  `Papers.arxiv_2310_03966.numericalRadius_le_half_norm_modulus_add_and_sq_le`.
- Lemma 1.1 (`\label{lem_hirz}`, lines 147–153) →
  `Papers.arxiv_2310_03966.numericalRadius_blockOp_offDiag_eq_half_sSup`,
  `Papers.arxiv_2310_03966.numericalRadius_blockOp_offDiag_le_half_add`.
- Lemma 1.2 (lines 157–160) → `Papers.arxiv_2310_03966.norm_inner_apply_le_sqrt_modulus_inner`.
- Eq. `(1.4)` (`\label{3}`, lines 163–175) →
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_le_sqrt_numericalRadius_mul_opNorm_add`,
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_le_sqrt_half_opNorm_sq_add_of_sq_eq_zero`.
- Theorem 2.1 (`\label{2}`, lines 270–286) →
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_sqrt_numericalRadius_opNorm`.
- Remark 2.4 (`\label{rem_main_pop}`, eq. `\eqref{eq_rem_pop}`) and Remark 2.5 →
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_norm_modulus_sq_add`,
  `Papers.arxiv_2310_03966.jordanShiftFinTwo_radius_bounds_lt_modulus_sq_add`,
  `Papers.arxiv_2310_03966.exists_norm_modulus_sq_add_lt_radius_bounds_finTwo`.
- Theorem 2.2 (`\label{28}`, lines 337–361) →
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq`,
  `Papers.arxiv_2310_03966.numericalRadius_sq_le_quarter_of_thm22`.
- Theorem 2.3 (`\label{7}`, eq. `\eqref{12}`, lines 383–404) →
  `Papers.arxiv_2310_03966.norm_inner_sq_add_le_sqrt_fourth_cartesian`,
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_sqrt_fourth_cartesian`.
- Theorem 2.4 (`\label{thm_main_weee}`, lines 447–469) →
  `Papers.arxiv_2310_03966.euclideanOpRadiusPair_sq_le_sqrt_cartesian_modulus_sq_mul`.

## Formalization Notes

- Lines 336 and 364 (`arXiv:2310.03966v1`) assert unconditionally that Theorem 2.2
  refines Theorem 2.1. Both theorems hold unconditionally, and Theorem 2.2 refines
  Theorem 2.1 whenever `w(A ∘L B†) ≤ w(B† ∘L A)` (`thm22_rhs_le_thm21_rhs_of_numericalRadius_le`).
  However, Theorem 2.1 uses `w(B^* A)` whereas Theorem 2.2 uses `w(A B^*)`: for `A = E_{11}` and
  `B = E_{21}` on `EuclideanSpace ℂ (Fin 2)`, Theorem 2.1 RHS `= √5 / 2 < √(3 / 2) =` Theorem 2.2
  RHS (`exists_thm21_rhs_lt_thm22_rhs_finTwo`).
-/

public section

namespace Papers.arxiv_2310_03966

open InnerProductSpace ContinuousLinearMap PaperLib.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

/-! ### Introductory Preliminaries and Square-Zero Observations -/

section IntroInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Norm equivalence between the numerical radius and the operator norm on a complex inner product
space: `(1 / 2) * ‖T‖ ≤ T.numericalRadius ∧ T.numericalRadius ≤ ‖T‖`. -/
theorem half_opNorm_le_numericalRadius_and_le_opNorm (T : H →L[ℂ] H) :
    (1 / 2) * ‖T‖ ≤ T.numericalRadius ∧ T.numericalRadius ≤ ‖T‖ :=
  ⟨by linarith [T.half_opNorm_le_numericalRadius], T.numericalRadius_le_opNorm⟩

/-- For any bounded operators `A, B : H →L[ℂ] H`, the binary Euclidean operator radius satisfies
`euclideanOpRadiusPair A B ≤ √(A.numericalRadius * ‖A‖ + B.numericalRadius * ‖B‖)`. -/
theorem euclideanOpRadiusPair_le_sqrt_numericalRadius_mul_opNorm_add (A B : H →L[ℂ] H) :
    euclideanOpRadiusPair A B ≤ √(A.numericalRadius * ‖A‖ + B.numericalRadius * ‖B‖) := by
  refine (euclideanOpRadiusPair_le_sqrt_add_sq A B).trans (Real.sqrt_le_sqrt ?_)
  have hA : A.numericalRadius ^ 2 ≤ A.numericalRadius * ‖A‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_left A.numericalRadius_le_opNorm A.numericalRadius_nonneg
  have hB : B.numericalRadius ^ 2 ≤ B.numericalRadius * ‖B‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_left B.numericalRadius_le_opNorm B.numericalRadius_nonneg
  exact add_le_add hA hB

/-- If `A, B : H →L[ℂ] H` are square-zero operators (`A ^ 2 = 0` and `B ^ 2 = 0`), then
`euclideanOpRadiusPair A B ≤ √((‖A‖ ^ 2 + ‖B‖ ^ 2) / 2)`. -/
theorem euclideanOpRadiusPair_le_sqrt_half_opNorm_sq_add_of_sq_eq_zero {A B : H →L[ℂ] H}
    (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) :
    euclideanOpRadiusPair A B ≤ √((‖A‖ ^ 2 + ‖B‖ ^ 2) / 2) := by
  refine (euclideanOpRadiusPair_le_sqrt_numericalRadius_mul_opNorm_add A B).trans_eq ?_
  rw [numericalRadius_eq_half_opNorm_of_sq_eq_zero hA,
    numericalRadius_eq_half_opNorm_of_sq_eq_zero hB]
  congr 1; ring

private lemma norm_inner_apply_le_numericalRadius_of_unit (T : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    ‖⟪x, T x⟫_ℂ‖ ≤ T.numericalRadius := by
  simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x

end IntroInnerProduct

section IntroHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma inner_modulus_sq_eq_ofReal_norm_sq (T : H →L[ℂ] H) (x : H) :
    ⟪x, (T.modulus ^ 2) x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
  rw [sq, mul_def, modulus_comp_modulus, comp_apply, adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl

private lemma inner_modulus_adjoint_sq_eq_ofReal_norm_sq (T : H →L[ℂ] H) (x : H) :
    ⟪x, ((T†).modulus ^ 2) x⟫_ℂ = ((‖(T†) x‖ ^ 2 : ℝ) : ℂ) := by
  rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, comp_apply, ← adjoint_inner_left,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl

/-- Convexity comparison between Kittaneh's modulus-sum and modulus-square numerical radius bounds:
`((1 / 2) * ‖T.modulus + (T†).modulus‖) ^ 2 ≤ (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖`. -/
theorem half_norm_modulus_add_sq_le_half_norm_modulus_sq_add (T : H →L[ℂ] H) :
    ((1 / 2) * ‖T.modulus + (T†).modulus‖) ^ 2 ≤
      (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ := by
  set S : H →L[ℂ] H := T.modulus ^ 2 + (T†).modulus ^ 2
  have hbound : ‖T.modulus + (T†).modulus‖ ≤ √(2 * ‖S‖) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have htri : ‖(T.modulus + (T†).modulus) x‖ ≤ ‖T x‖ + ‖(T†) x‖ := by
      simpa [norm_modulus_apply] using norm_add_le (T.modulus x) ((T†).modulus x)
    have hquad : ‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2 ≤ ‖S‖ * ‖x‖ ^ 2 := by
      have hinner : ⟪x, S x⟫_ℂ = ((‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [add_apply, inner_add_right, inner_modulus_sq_eq_ofReal_norm_sq,
          inner_modulus_adjoint_sq_eq_ofReal_norm_sq, Complex.ofReal_add]
      calc ‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2
          = ‖⟪x, S x⟫_ℂ‖ := by
            rw [hinner, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ ‖x‖ * (‖S‖ * ‖x‖) := (norm_inner_le_norm x (S x)).trans
            (mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x))
        _ = ‖S‖ * ‖x‖ ^ 2 := by ring
    have hsq : ‖(T.modulus + (T†).modulus) x‖ ^ 2 ≤ (√(2 * ‖S‖) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖T x‖ - ‖(T†) x‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith

/-- Kittaneh's modulus-sum and modulus-square upper bounds for the numerical radius of `T`. -/
theorem numericalRadius_le_half_norm_modulus_add_and_sq_le (T : H →L[ℂ] H) :
    T.numericalRadius ≤ (1 / 2) * ‖T.modulus + (T†).modulus‖ ∧
      T.numericalRadius ^ 2 ≤ (1 / 2) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ :=
  ⟨T.numericalRadius_le_half_norm_modulus_add,
    (pow_le_pow_left₀ T.numericalRadius_nonneg T.numericalRadius_le_half_norm_modulus_add 2).trans
      (half_norm_modulus_add_sq_le_half_norm_modulus_sq_add T)⟩

/-- **Hirzallah–Kittaneh–Shebrawi off-diagonal block numerical radius formula**: for bounded
operators `A, B : H →L[ℂ] H`, `(blockOp 0 A (B†) 0).numericalRadius` equals
`(1 / 2) * sSup (Set.range fun θ : ℝ ↦ ‖A + exp (θ * I) • B‖)`. -/
theorem numericalRadius_blockOp_offDiag_eq_half_sSup (A B : H →L[ℂ] H) :
    (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius =
      (1 / 2) * sSup (Set.range fun θ : ℝ ↦ ‖A + Complex.exp (θ * Complex.I) • B‖) :=
  numericalRadius_blockOp_eq_half_sSup A B

/-- Triangle-inequality consequence `(blockOp 0 A (B†) 0).numericalRadius ≤ (‖A‖ + ‖B‖) / 2`. -/
theorem numericalRadius_blockOp_offDiag_le_half_add (A B : H →L[ℂ] H) :
    (blockOp (0 : H →L[ℂ] H) A (B†) 0).numericalRadius ≤ (‖A‖ + ‖B‖) / 2 := by
  rw [numericalRadius_blockOp_offDiag_eq_half_sSup]
  have hsSup : sSup (Set.range fun θ : ℝ ↦ ‖A + Complex.exp (θ * Complex.I) • B‖) ≤ ‖A‖ + ‖B‖ := by
    refine csSup_le (Set.range_nonempty _) fun _ ⟨θ, hθ⟩ ↦ hθ ▸ ?_
    simpa [norm_smul, Complex.norm_exp_ofReal_mul_I] using
      norm_add_le A (Complex.exp (θ * Complex.I) • B)
  linarith

/-- **Mixed Schwarz inequality**: for any bounded operator `T : H →L[ℂ] H` and `x, y : H`,
`‖⟪y, T x⟫_ℂ‖ ≤ √((⟪x, T.modulus x⟫_ℂ).re * (⟪y, (T†).modulus y⟫_ℂ).re)`. -/
theorem norm_inner_apply_le_sqrt_modulus_inner (T : H →L[ℂ] H) (x y : H) :
    ‖⟪y, T x⟫_ℂ‖ ≤ √((⟪x, T.modulus x⟫_ℂ).re * (⟪y, (T†).modulus y⟫_ℂ).re) := by
  have h := T.norm_inner_sq_le_re_inner_rpow_modulus_mul (t := (1 / 2 : ℝ)) (by norm_num) x y
  norm_num [CFC.rpow_one T.modulus T.modulus_nonneg,
    CFC.rpow_one (T†).modulus (T†).modulus_nonneg] at h
  rw [norm_inner_symm]
  refine Real.le_sqrt_of_sq_le (h.trans_eq ?_)
  rw [← inner_conj_symm x (T.modulus x), ← inner_conj_symm y ((T†).modulus y),
    Complex.conj_re, Complex.conj_re]

end IntroHilbert

/-! ### Upper Bounds for the Binary Euclidean Operator Radius -/

section UpperBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_inner_apply_apply_eq_comp_adjoint (A B : H →L[ℂ] H) (x : H) :
    ‖⟪A x, B x⟫_ℂ‖ = ‖⟪x, (B† ∘L A) x⟫_ℂ‖ := by
  rw [norm_inner_symm, comp_apply, adjoint_inner_right]

private lemma modulus_adjoint_sq_eq_mul_star (T : H →L[ℂ] H) :
    (T†).modulus ^ 2 = T * star T := by
  rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, star_eq_adjoint, mul_def]

private lemma norm_inner_sq_add_le_sqrt_of_bound (A B : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) {C : ℝ}
    (hC : ‖⟪x, A x⟫_ℂ‖ ^ 2 * ‖A x‖ ^ 2 + ‖⟪x, B x⟫_ℂ‖ ^ 2 * ‖B x‖ ^ 2 ≤ C) :
    ‖⟪x, A x⟫_ℂ‖ ^ 2 + ‖⟪x, B x⟫_ℂ‖ ^ 2 ≤
      √(C + 2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) := by
  have hcs := norm_inner_unit_sq_add_le (𝕜 := ℂ) (A x) (B x) hx
  rw [norm_inner_symm (A x) x, norm_inner_symm (B x) x,
    norm_inner_apply_apply_eq_comp_adjoint] at hcs
  refine hcs.trans (Real.sqrt_le_sqrt ?_)
  have hwA := norm_inner_apply_le_numericalRadius_of_unit A hx
  have hwB := norm_inner_apply_le_numericalRadius_of_unit B hx
  have hwBA := norm_inner_apply_le_numericalRadius_of_unit (B† ∘L A) hx
  have hAn := A.numericalRadius_nonneg
  have hBn := B.numericalRadius_nonneg
  have hcross : 2 * ‖⟪x, A x⟫_ℂ‖ * ‖⟪x, B x⟫_ℂ‖ * ‖⟪x, (B† ∘L A) x⟫_ℂ‖ ≤
      2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius := by gcongr
  linarith

/-- Upper bound for `euclideanOpRadiusPair A B ^ 2` in terms of numerical radii and operator norms:
`euclideanOpRadiusPair A B ^ 2 ≤ √(w(A)^2 * ‖A‖^2 + w(B)^2 * ‖B‖^2 + 2 * w(A) * w(B) * w(B† ∘L A))`.
-/
theorem euclideanOpRadiusPair_sq_le_sqrt_numericalRadius_opNorm (A B : H →L[ℂ] H) :
    euclideanOpRadiusPair A B ^ 2 ≤
      √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
        2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) := by
  rw [euclideanOpRadiusPair_sq_le_iff (Real.sqrt_nonneg _)]
  intro x hx
  refine norm_inner_sq_add_le_sqrt_of_bound A B hx ?_
  have hwA := norm_inner_apply_le_numericalRadius_of_unit A hx
  have hwB := norm_inner_apply_le_numericalRadius_of_unit B hx
  have hAx : ‖A x‖ ≤ ‖A‖ := by simpa [hx] using A.le_opNorm x
  have hBx : ‖B x‖ ≤ ‖B‖ := by simpa [hx] using B.le_opNorm x
  gcongr

private lemma norm_smul_modulus_adjoint_sq_add_le (A B : H →L[ℂ] H) {c₁ c₂ d₁ d₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h₁ : c₁ ≤ d₁) (h₂ : c₂ ≤ d₂) :
    ‖c₁ • (A†).modulus ^ 2 + c₂ • (B†).modulus ^ 2‖ ≤
      ‖d₁ • (A†).modulus ^ 2 + d₂ • (B†).modulus ^ 2‖ := by
  set P : H →L[ℂ] H := (A†).modulus ^ 2
  set Q : H →L[ℂ] H := (B†).modulus ^ 2
  have hPsa : IsSelfAdjoint P := (A†).isSelfAdjoint_modulus.pow 2
  have hQsa : IsSelfAdjoint Q := (B†).isSelfAdjoint_modulus.pow 2
  have hM₁sa : IsSelfAdjoint (c₁ • P + c₂ • Q) := by
    simp [isSelfAdjoint_iff, hPsa.star_eq, hQsa.star_eq]
  rw [← hM₁sa.numericalRadius_eq_opNorm, numericalRadius_le_iff (norm_nonneg _)]
  intro u hu
  have hMu : ∀ r₁ r₂ : ℝ,
      ⟪u, (r₁ • P + r₂ • Q) u⟫_ℂ = ((r₁ * ‖(A†) u‖ ^ 2 + r₂ * ‖(B†) u‖ ^ 2 : ℝ) : ℂ) :=
    fun r₁ r₂ ↦ by
      rw [add_apply, smul_apply, smul_apply, ← Complex.coe_smul, ← Complex.coe_smul,
        inner_add_right, inner_smul_right, inner_smul_right,
        inner_modulus_adjoint_sq_eq_ofReal_norm_sq, inner_modulus_adjoint_sq_eq_ofReal_norm_sq]
      push_cast; ring
  have hd_nn : 0 ≤ d₁ * ‖(A†) u‖ ^ 2 + d₂ * ‖(B†) u‖ ^ 2 :=
    add_nonneg (mul_nonneg (hc₁.trans h₁) (sq_nonneg _)) (mul_nonneg (hc₂.trans h₂) (sq_nonneg _))
  calc ‖⟪u, (c₁ • P + c₂ • Q) u⟫_ℂ‖
      = c₁ * ‖(A†) u‖ ^ 2 + c₂ * ‖(B†) u‖ ^ 2 := by
        rw [hMu, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ d₁ * ‖(A†) u‖ ^ 2 + d₂ * ‖(B†) u‖ ^ 2 := by gcongr
    _ = ‖⟪u, (d₁ • P + d₂ • Q) u⟫_ℂ‖ := by
        rw [hMu, Complex.norm_real, Real.norm_of_nonneg hd_nn]
    _ ≤ ‖d₁ • P + d₂ • Q‖ := by
        refine (norm_inner_le_norm u _).trans ?_
        simpa [hu] using mul_le_mul_of_nonneg_left ((d₁ • P + d₂ • Q).le_opNorm u) (norm_nonneg u)

/-- Adjoint-modulus upper bound for `euclideanOpRadiusPair A B ^ 2`:
`euclideanOpRadiusPair A B ^ 2 ≤
  √(‖w(A)^2 • |A†|^2 + w(B)^2 • |B†|^2‖ + 2 * w(A) * w(B) * w(A ∘L B†))`. -/
theorem euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq (A B : H →L[ℂ] H) :
    euclideanOpRadiusPair A B ^ 2 ≤
      √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
          (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
        2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) := by
  rw [euclideanOpRadiusPair_sq_le_iff (Real.sqrt_nonneg _)]
  intro x hx
  have hvec := norm_inner_unit_sq_add_le_norm_smul_add (𝕜 := ℂ) (A x) (B x) hx
  set α : ℂ := ⟪A x, x⟫_ℂ
  set β : ℂ := ⟪B x, x⟫_ℂ
  set X : H →L[ℂ] H := α • A + β • B
  have hle_X : ‖⟪x, A x⟫_ℂ‖ ^ 2 + ‖⟪x, B x⟫_ℂ‖ ^ 2 ≤ ‖X‖ := by
    rw [← norm_inner_symm (A x) x, ← norm_inner_symm (B x) x]
    exact hvec.trans (by simpa [X, hx] using X.le_opNorm x)
  set Z : H →L[ℂ] H := (α * conj β) • (A ∘L B†)
  have hXX_eq : X * star X =
      ((‖α‖ ^ 2) • (A†).modulus ^ 2 + (‖β‖ ^ 2) • (B†).modulus ^ 2) +
        (2 : ℝ) • (ℜ Z : H →L[ℂ] H) := by
    have hZ2 : (2 : ℝ) • (ℜ Z : H →L[ℂ] H) = Z + star Z := by
      rw [realPart_apply_coe, smul_smul]; norm_num
    have hPA : (‖α‖ ^ 2) • (A†).modulus ^ 2 = (α * conj α) • (A * star A) := by
      rw [modulus_adjoint_sq_eq_mul_star, ← Complex.coe_smul, Complex.mul_conj',
        Complex.ofReal_pow]
    have hPB : (‖β‖ ^ 2) • (B†).modulus ^ 2 = (β * conj β) • (B * star B) := by
      rw [modulus_adjoint_sq_eq_mul_star, ← Complex.coe_smul, Complex.mul_conj',
        Complex.ofReal_pow]
    have hZstar : star Z = (β * conj α) • (B * star A) := by
      dsimp only [Z]
      rw [star_smul, star_eq_adjoint, adjoint_comp, adjoint_adjoint, RCLike.star_def, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (conj α) β, star_eq_adjoint,
        mul_def]
    have hZ_def : Z = (α * conj β) • (A * star B) := by
      dsimp only [Z]; rw [star_eq_adjoint, mul_def]
    rw [hZ2, hPA, hPB, hZstar, hZ_def]
    dsimp only [X]
    rw [star_add, star_smul, star_smul, RCLike.star_def, add_mul, mul_add, mul_add,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]
    abel
  have hX_sq : ‖X‖ ^ 2 ≤
      ‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
          (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
        2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius := by
    have hcstar : ‖X‖ ^ 2 = ‖X * star X‖ := by rw [sq, CStarRing.norm_self_mul_star]
    have hα_le : ‖α‖ ≤ A.numericalRadius := by
      rw [norm_inner_symm]; exact norm_inner_apply_le_numericalRadius_of_unit A hx
    have hβ_le : ‖β‖ ≤ B.numericalRadius := by
      rw [norm_inner_symm]; exact norm_inner_apply_le_numericalRadius_of_unit B hx
    have hterm1 := norm_smul_modulus_adjoint_sq_add_le A B (sq_nonneg _) (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) hα_le 2) (pow_le_pow_left₀ (norm_nonneg _) hβ_le 2)
    have hterm2 : ‖(2 : ℝ) • (ℜ Z : H →L[ℂ] H)‖ ≤
        2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius := by
      have hre : ‖(ℜ Z : H →L[ℂ] H)‖ ≤ Z.numericalRadius := by
        rw [← cartesianSlice_zero_angle]; exact norm_cartesianSlice_le_numericalRadius Z 0
      have hAn := A.numericalRadius_nonneg
      have hABn := (A ∘L B†).numericalRadius_nonneg
      have hZ_rad : Z.numericalRadius ≤
          A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius := by
        dsimp only [Z]
        rw [numericalRadius_smul, norm_mul, RCLike.norm_conj]
        gcongr
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    rw [hcstar, hXX_eq]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  exact hle_X.trans (Real.le_sqrt_of_sq_le hX_sq)

/-- Substituting `A = T` and `B = T†` in `euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq`
recovers `T.numericalRadius ^ 2 ≤ (1 / 4) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ +
  (1 / 2) * (T ^ 2).numericalRadius`. -/
theorem numericalRadius_sq_le_quarter_of_thm22 (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤
      (1 / 4) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ + (1 / 2) * (T ^ 2).numericalRadius := by
  have h := euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq T (T†)
  rw [euclideanOpRadiusPair_self_adjoint, mul_pow, Real.sq_sqrt zero_le_two,
    numericalRadius_adjoint, adjoint_adjoint] at h
  have hTT : T ∘L T = T ^ 2 := by rw [sq, mul_def]
  have hsum : (T.numericalRadius ^ 2) • (T†).modulus ^ 2 +
      (T.numericalRadius ^ 2) • T.modulus ^ 2 =
      (T.numericalRadius ^ 2) • (T.modulus ^ 2 + (T†).modulus ^ 2) := by
    rw [smul_add, add_comm]
  set Bnd : ℝ := ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ + 2 * (T ^ 2).numericalRadius
  have hT2n := (T ^ 2).numericalRadius_nonneg
  have hBnd_nn : 0 ≤ Bnd := by positivity
  rw [hTT, hsum, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    show T.numericalRadius ^ 2 * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ +
      2 * T.numericalRadius * T.numericalRadius * (T ^ 2).numericalRadius =
      T.numericalRadius ^ 2 * Bnd by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq T.numericalRadius_nonneg] at h
  rcases eq_or_lt_of_le T.numericalRadius_nonneg with hw0 | hw_pos
  · rw [← hw0, zero_pow two_ne_zero]; positivity
  · have hw_le : T.numericalRadius ≤ (1 / 2) * √Bnd := by nlinarith
    have hsq := pow_le_pow_left₀ T.numericalRadius_nonneg hw_le 2
    rw [mul_pow, Real.sq_sqrt hBnd_nn] at hsq
    dsimp only [Bnd] at hsq; linarith

/-- Whenever `(A ∘L B†).numericalRadius ≤ (B† ∘L A).numericalRadius`, the upper bound of
`euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq` is at most that of
`euclideanOpRadiusPair_sq_le_sqrt_numericalRadius_opNorm`. -/
theorem thm22_rhs_le_thm21_rhs_of_numericalRadius_le {A B : H →L[ℂ] H}
    (h : (A ∘L B†).numericalRadius ≤ (B† ∘L A).numericalRadius) :
    √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
        (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
      2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) ≤
    √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
      2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) := by
  refine Real.sqrt_le_sqrt ?_
  have hmod_norm : ∀ X : H →L[ℂ] H, ‖(X†).modulus ^ 2‖ = ‖X‖ ^ 2 := fun X ↦ by
    rw [modulus_adjoint_sq_eq_mul_star, CStarRing.norm_self_mul_star, ← sq]
  have h1 : ‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
      (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ ≤
      A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _), hmod_norm A, hmod_norm B]
  have h2 := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg zero_le_two A.numericalRadius_nonneg) B.numericalRadius_nonneg)
  linarith

private lemma sqrt_norm_pow_four_add_eq_norm_inner_modulus_sq_add_I (A B : H →L[ℂ] H) (x : H) :
    √(‖A x‖ ^ 4 + ‖B x‖ ^ 4) = ‖⟪x, (A.modulus ^ 2 + Complex.I • B.modulus ^ 2) x⟫_ℂ‖ := by
  have hinner : ⟪x, (A.modulus ^ 2 + Complex.I • B.modulus ^ 2) x⟫_ℂ =
      ((‖A x‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((‖B x‖ ^ 2 : ℝ) : ℂ) := by
    rw [add_apply, smul_apply, inner_add_right, inner_smul_right,
      inner_modulus_sq_eq_ofReal_norm_sq, inner_modulus_sq_eq_ofReal_norm_sq]
  rw [hinner]
  refine Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _) |>.mpr ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  ring

private lemma mul_add_mul_le_sqrt_sq_add_mul_sqrt_sq_add (a b c d : ℝ) :
    a * c + b * d ≤ √(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - b * c)])

/-- Unit-vector inequality underlying the fourth-power Cartesian modulus bound: for `‖x‖ = 1`,
`‖⟪x, A x⟫_ℂ‖ ^ 2 + ‖⟪x, B x⟫_ℂ‖ ^ 2 ≤
  √(√(w(A)^4 + w(B)^4) * w(|A|^2 + I • |B|^2) + 2 * w(A) * w(B) * w(B† ∘L A))`. -/
theorem norm_inner_sq_add_le_sqrt_fourth_cartesian (A B : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    ‖⟪x, A x⟫_ℂ‖ ^ 2 + ‖⟪x, B x⟫_ℂ‖ ^ 2 ≤
      √(√(A.numericalRadius ^ 4 + B.numericalRadius ^ 4) *
          (A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius +
        2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) := by
  refine norm_inner_sq_add_le_sqrt_of_bound A B hx ?_
  have hwA := norm_inner_apply_le_numericalRadius_of_unit A hx
  have hwB := norm_inner_apply_le_numericalRadius_of_unit B hx
  have hcart := norm_inner_apply_le_numericalRadius_of_unit
    (A.modulus ^ 2 + Complex.I • B.modulus ^ 2) hx
  have hcauchy := mul_add_mul_le_sqrt_sq_add_mul_sqrt_sq_add
    (‖⟪x, A x⟫_ℂ‖ ^ 2) (‖⟪x, B x⟫_ℂ‖ ^ 2) (‖A x‖ ^ 2) (‖B x‖ ^ 2)
  rw [show (‖⟪x, A x⟫_ℂ‖ ^ 2) ^ 2 + (‖⟪x, B x⟫_ℂ‖ ^ 2) ^ 2 =
      ‖⟪x, A x⟫_ℂ‖ ^ 4 + ‖⟪x, B x⟫_ℂ‖ ^ 4 by ring,
    show (‖A x‖ ^ 2) ^ 2 + (‖B x‖ ^ 2) ^ 2 = ‖A x‖ ^ 4 + ‖B x‖ ^ 4 by ring,
    sqrt_norm_pow_four_add_eq_norm_inner_modulus_sq_add_I] at hcauchy
  exact hcauchy.trans (by gcongr)

/-- Fourth-power Cartesian modulus upper bound for `euclideanOpRadiusPair A B ^ 2`:
`euclideanOpRadiusPair A B ^ 2 ≤
  √(√(w(A)^4 + w(B)^4) * w(|A|^2 + I • |B|^2) + 2 * w(A) * w(B) * w(B† ∘L A))`. -/
theorem euclideanOpRadiusPair_sq_le_sqrt_fourth_cartesian (A B : H →L[ℂ] H) :
    euclideanOpRadiusPair A B ^ 2 ≤
      √(√(A.numericalRadius ^ 4 + B.numericalRadius ^ 4) *
          (A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius +
        2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) := by
  rw [euclideanOpRadiusPair_sq_le_iff (Real.sqrt_nonneg _)]
  exact fun _ hx ↦ norm_inner_sq_add_le_sqrt_fourth_cartesian A B hx

/-- Symmetric Cartesian modulus-square upper bound for `euclideanOpRadiusPair A B ^ 2`:
`euclideanOpRadiusPair A B ^ 2 ≤
  √(w(|A|^2 + I • |B|^2) * w(|A†|^2 + I • |B†|^2) + 2 * w(A) * w(B) * w(B† ∘L A))`. -/
theorem euclideanOpRadiusPair_sq_le_sqrt_cartesian_modulus_sq_mul (A B : H →L[ℂ] H) :
    euclideanOpRadiusPair A B ^ 2 ≤
      √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
          ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
        2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) := by
  rw [euclideanOpRadiusPair_sq_le_iff (Real.sqrt_nonneg _)]
  intro x hx
  refine norm_inner_sq_add_le_sqrt_of_bound A B hx ?_
  have hAadj : ‖⟪x, A x⟫_ℂ‖ ≤ ‖(A†) x‖ := by
    rw [← adjoint_inner_left]; simpa [hx] using norm_inner_le_norm ((A†) x) x
  have hBadj : ‖⟪x, B x⟫_ℂ‖ ≤ ‖(B†) x‖ := by
    rw [← adjoint_inner_left]; simpa [hx] using norm_inner_le_norm ((B†) x) x
  have hstep1 : ‖⟪x, A x⟫_ℂ‖ ^ 2 * ‖A x‖ ^ 2 + ‖⟪x, B x⟫_ℂ‖ ^ 2 * ‖B x‖ ^ 2 ≤
      ‖A x‖ ^ 2 * ‖(A†) x‖ ^ 2 + ‖B x‖ ^ 2 * ‖(B†) x‖ ^ 2 := by
    have h1 : ‖⟪x, A x⟫_ℂ‖ ^ 2 * ‖A x‖ ^ 2 ≤ ‖(A†) x‖ ^ 2 * ‖A x‖ ^ 2 := by gcongr
    have h2 : ‖⟪x, B x⟫_ℂ‖ ^ 2 * ‖B x‖ ^ 2 ≤ ‖(B†) x‖ ^ 2 * ‖B x‖ ^ 2 := by gcongr
    linarith
  have hcauchy := mul_add_mul_le_sqrt_sq_add_mul_sqrt_sq_add
    (‖A x‖ ^ 2) (‖B x‖ ^ 2) (‖(A†) x‖ ^ 2) (‖(B†) x‖ ^ 2)
  rw [show (‖A x‖ ^ 2) ^ 2 + (‖B x‖ ^ 2) ^ 2 = ‖A x‖ ^ 4 + ‖B x‖ ^ 4 by ring,
    show (‖(A†) x‖ ^ 2) ^ 2 + (‖(B†) x‖ ^ 2) ^ 2 = ‖(A†) x‖ ^ 4 + ‖(B†) x‖ ^ 4 by ring,
    sqrt_norm_pow_four_add_eq_norm_inner_modulus_sq_add_I A B x,
    sqrt_norm_pow_four_add_eq_norm_inner_modulus_sq_add_I (A†) (B†) x] at hcauchy
  have hcart1 := norm_inner_apply_le_numericalRadius_of_unit
    (A.modulus ^ 2 + Complex.I • B.modulus ^ 2) hx
  have hcart2 := norm_inner_apply_le_numericalRadius_of_unit
    ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2) hx
  have hc1n := (A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius_nonneg
  exact (hstep1.trans hcauchy).trans (by gcongr)

/-- Popescu's modulus-square upper bound
`euclideanOpRadiusPair A B ^ 2 ≤ ‖A.modulus ^ 2 + B.modulus ^ 2‖`. -/
theorem euclideanOpRadiusPair_sq_le_norm_modulus_sq_add (A B : H →L[ℂ] H) :
    euclideanOpRadiusPair A B ^ 2 ≤ ‖A.modulus ^ 2 + B.modulus ^ 2‖ :=
  ContinuousLinearMap.euclideanOpRadiusPair_sq_le_norm_modulus_sq_add A B

end UpperBounds

/-! ### `Fin 2` Counterexample and Incomparability Witnesses -/

section FinTwoWitnesses

private abbrev H₂ := EuclideanSpace ℂ (Fin 2)

private noncomputable def e₀ : H₂ := EuclideanSpace.single 0 1
private noncomputable def e₁ : H₂ := EuclideanSpace.single 1 1

private lemma norm_e₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
private lemma norm_e₁ : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1

private lemma inner_e₀_self : ⟪e₀, e₀⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_e₀, RCLike.ofReal_one, one_pow]

private lemma inner_e₁_self : ⟪e₁, e₁⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_e₁, RCLike.ofReal_one, one_pow]

private lemma inner_e₀_e₁ : ⟪e₀, e₁⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)

private lemma inner_e₁_e₀ : ⟪e₁, e₀⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)

private lemma inner_e₀_apply (x : H₂) : ⟪e₀, x⟫_ℂ = x.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₀]

private lemma inner_e₁_apply (x : H₂) : ⟪e₁, x⟫_ℂ = x.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₁]

private lemma rankOne_comp_rankOne (u v w z : H₂) :
    (rankOne ℂ u v) ∘L (rankOne ℂ w z) = ⟪v, w⟫_ℂ • rankOne ℂ u z := by
  ext x i
  simp only [comp_apply, rankOne_apply, smul_apply, inner_smul_right, smul_smul, mul_comm ⟪z, x⟫_ℂ]

private lemma modulus_sq_rankOne {u : H₂} (hu : ‖u‖ = 1) (v : H₂) :
    (rankOne ℂ u v).modulus ^ 2 = rankOne ℂ v v := by
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  rw [sq, mul_def, modulus_comp_modulus, adjoint_rankOne, rankOne_comp_rankOne, huu, one_smul]

private lemma rankOne_e₀_add_rankOne_e₁ :
    rankOne ℂ e₀ e₀ + rankOne ℂ e₁ e₁ = (1 : H₂ →L[ℂ] H₂) := by
  ext x i
  simp only [add_apply, rankOne_apply, inner_e₀_apply, inner_e₁_apply]
  fin_cases i <;> simp [e₀, e₁]

private lemma norm_diag_rankOne {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    ‖a • rankOne ℂ e₀ e₀ + b • rankOne ℂ e₁ e₁‖ = a := by
  set D : H₂ →L[ℂ] H₂ := a • rankOne ℂ e₀ e₀ + b • rankOne ℂ e₁ e₁
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound D ha fun x ↦ ?_
    have hDx : D x = (a : ℂ) • (x.ofLp 0 • e₀) + (b : ℂ) • (x.ofLp 1 • e₁) := by
      simp [D, rankOne_apply, inner_e₀_apply, inner_e₁_apply, Complex.coe_smul]
    have horth : ⟪(a : ℂ) • (x.ofLp 0 • e₀), (b : ℂ) • (x.ofLp 1 • e₁)⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_e₀_e₁]
      simp
    have hsq : ‖D x‖ ^ 2 ≤ (a * ‖x‖) ^ 2 := by
      have hx_sq : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [hDx, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
        norm_smul, norm_smul, norm_smul, norm_smul, norm_e₀, norm_e₁, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        mul_pow, hx_sq]
      nlinarith [pow_le_pow_left₀ hb hba 2, sq_nonneg ‖x.ofLp 1‖]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg x))).mp hsq
  · have hDe₀ : D e₀ = (a : ℂ) • e₀ := by
      dsimp only [D]
      rw [add_apply, smul_apply, smul_apply, rankOne_apply, rankOne_apply, inner_e₀_self,
        inner_e₁_e₀, one_smul, zero_smul, smul_zero, add_zero, Complex.coe_smul]
    have hle := D.le_opNorm e₀
    rw [hDe₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, norm_e₀, mul_one, mul_one]
      at hle
    exact hle

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` (`A = rankOne ℂ e₀ e₀`, `B = rankOne ℂ e₁ e₀`)
where the upper bound in `euclideanOpRadiusPair_sq_le_sqrt_numericalRadius_opNorm` (`√5 / 2`) is
strictly smaller than that in `euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq`
(`√(3 / 2)`). -/
theorem exists_thm21_rhs_lt_thm22_rhs_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
          2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) = √5 / 2 ∧
      √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
          (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
          2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) = √(3 / 2) ∧
      √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
          2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) <
        √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
            (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
          2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) := by
  let A : H₂ →L[ℂ] H₂ := rankOne ℂ e₀ e₀
  let B : H₂ →L[ℂ] H₂ := rankOne ℂ e₁ e₀
  have hA_norm : ‖A‖ = 1 := by rw [norm_rankOne, norm_e₀, mul_one]
  have hB_norm : ‖B‖ = 1 := by rw [norm_rankOne, norm_e₁, norm_e₀, mul_one]
  have hA_rad : A.numericalRadius = 1 := by
    rw [numericalRadius_rankOne, norm_e₀, inner_e₀_self, norm_one]; norm_num
  have hB_rad : B.numericalRadius = 1 / 2 := by
    rw [numericalRadius_rankOne, norm_e₁, norm_e₀, inner_e₀_e₁, norm_zero]; norm_num
  have hBA : B† ∘L A = 0 := by
    dsimp only [A, B]; rw [adjoint_rankOne, rankOne_comp_rankOne, inner_e₁_e₀, zero_smul]
  have hAB_rad : (A ∘L B†).numericalRadius = 1 / 2 := by
    have hAB : A ∘L B† = rankOne ℂ e₀ e₁ := by
      dsimp only [A, B]; rw [adjoint_rankOne, rankOne_comp_rankOne, inner_e₀_self, one_smul]
    rw [hAB, numericalRadius_rankOne, norm_e₀, norm_e₁, inner_e₁_e₀, norm_zero]; norm_num
  have hA_mod : (A†).modulus ^ 2 = rankOne ℂ e₀ e₀ := by
    dsimp only [A]; rw [adjoint_rankOne, modulus_sq_rankOne norm_e₀]
  have hB_mod : (B†).modulus ^ 2 = rankOne ℂ e₁ e₁ := by
    dsimp only [B]; rw [adjoint_rankOne, modulus_sq_rankOne norm_e₀]
  have hrhs1 : √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
      2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) = √5 / 2 := by
    rw [hA_rad, hB_rad, hA_norm, hB_norm, hBA, numericalRadius_zero,
      show (1 : ℝ) ^ 2 * 1 ^ 2 + (1 / 2) ^ 2 * 1 ^ 2 + 2 * 1 * (1 / 2) * 0 = 5 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hrhs2 : √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
      (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
      2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) = √(3 / 2) := by
    rw [hA_rad, hB_rad, hA_mod, hB_mod, hAB_rad,
      norm_diag_rankOne (by positivity) (by positivity) (by norm_num)]
    congr 1; norm_num
  refine ⟨A, B, hrhs1, hrhs2, ?_⟩
  rw [hrhs1, hrhs2, show √5 / 2 = √(5 / 4) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- On `EuclideanSpace ℂ (Fin 2)` with `A = jordanShiftFinTwo` and `B = jordanShiftFinTwo†`,
`euclideanOpRadiusPair A B ^ 2 = 1 / 2` attains equality in
`euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq`, while
`euclideanOpRadiusPair_sq_le_sqrt_numericalRadius_opNorm` gives `√2 / 2 < 1 =
‖A.modulus ^ 2 + B.modulus ^ 2‖`. -/
theorem jordanShiftFinTwo_radius_bounds_lt_modulus_sq_add :
    let A := jordanShiftFinTwo
    let B := jordanShiftFinTwo†
    euclideanOpRadiusPair A B ^ 2 = 1 / 2 ∧
      √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
          (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
        2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) = 1 / 2 ∧
      √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
        2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) = √2 / 2 ∧
      ‖A.modulus ^ 2 + B.modulus ^ 2‖ = 1 ∧
      √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
        2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) <
          ‖A.modulus ^ 2 + B.modulus ^ 2‖ := by
  dsimp only
  set J : H₂ →L[ℂ] H₂ := jordanShiftFinTwo
  have hJ_eq : J = rankOne ℂ e₀ e₁ := jordanShiftFinTwo_def
  have hJJ : J ∘L J = 0 := by rw [hJ_eq, rankOne_comp_rankOne, inner_e₁_e₀, zero_smul]
  have hmod_sum : J.modulus ^ 2 + (J†).modulus ^ 2 = 1 := by
    rw [hJ_eq, adjoint_rankOne, modulus_sq_rankOne norm_e₀, modulus_sq_rankOne norm_e₁,
      add_comm, rankOne_e₀_add_rankOne_e₁]
  have hwe : euclideanOpRadiusPair J (J†) ^ 2 = 1 / 2 := by
    rw [euclideanOpRadiusPair_self_adjoint, mul_pow, Real.sq_sqrt zero_le_two,
      numericalRadius_jordanShiftFinTwo]; norm_num
  have hrhs2 : √(‖(J.numericalRadius ^ 2) • (J†).modulus ^ 2 +
      ((J†).numericalRadius ^ 2) • ((J†)†).modulus ^ 2‖ +
      2 * J.numericalRadius * (J†).numericalRadius * (J ∘L (J†)†).numericalRadius) = 1 / 2 := by
    rw [numericalRadius_adjoint, adjoint_adjoint, hJJ, numericalRadius_zero, ← smul_add,
      add_comm ((J†).modulus ^ 2), hmod_sum, norm_smul, norm_one, mul_one,
      numericalRadius_jordanShiftFinTwo, Real.norm_of_nonneg (by positivity),
      show (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * (1 / 2) * 0 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hrhs1 : √(J.numericalRadius ^ 2 * ‖J‖ ^ 2 + (J†).numericalRadius ^ 2 * ‖J†‖ ^ 2 +
      2 * J.numericalRadius * (J†).numericalRadius * ((J†)† ∘L J).numericalRadius) = √2 / 2 := by
    rw [numericalRadius_adjoint, LinearIsometryEquiv.norm_map, adjoint_adjoint, hJJ,
      numericalRadius_zero, numericalRadius_jordanShiftFinTwo, norm_jordanShiftFinTwo,
      show (1 / 2 : ℝ) ^ 2 * 1 ^ 2 + (1 / 2) ^ 2 * 1 ^ 2 + 2 * (1 / 2) * (1 / 2) * 0 =
        2 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hpop : ‖J.modulus ^ 2 + (J†).modulus ^ 2‖ = 1 := by rw [hmod_sum, norm_one]
  refine ⟨hwe, hrhs2, hrhs1, hpop, ?_⟩
  rw [hrhs1, hpop]
  have hlt2 : √2 < 2 := by
    calc √2 < √(2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  linarith

/-- Converse incomparability witness on `EuclideanSpace ℂ (Fin 2)` (`A = rankOne ℂ e₀ e₀`,
`B = jordanShiftFinTwo`) where Popescu's bound `‖A.modulus ^ 2 + B.modulus ^ 2‖ = 1` is strictly
smaller than both `euclideanOpRadiusPair_sq_le_sqrt_norm_modulus_adjoint_sq` (`√5 / 2`) and
`euclideanOpRadiusPair_sq_le_sqrt_numericalRadius_opNorm` (`√7 / 2`). -/
theorem exists_norm_modulus_sq_add_lt_radius_bounds_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖A.modulus ^ 2 + B.modulus ^ 2‖ = 1 ∧
      √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
          (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
        2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) = √5 / 2 ∧
      √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
        2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) = √7 / 2 ∧
      ‖A.modulus ^ 2 + B.modulus ^ 2‖ <
        √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
            (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
          2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) := by
  let A : H₂ →L[ℂ] H₂ := rankOne ℂ e₀ e₀
  let B : H₂ →L[ℂ] H₂ := jordanShiftFinTwo
  have hB_eq : B = rankOne ℂ e₀ e₁ := jordanShiftFinTwo_def
  have hA_norm : ‖A‖ = 1 := by rw [norm_rankOne, norm_e₀, mul_one]
  have hA_rad : A.numericalRadius = 1 := by
    rw [numericalRadius_rankOne, norm_e₀, inner_e₀_self, norm_one]; norm_num
  have hAB : A ∘L B† = 0 := by
    dsimp only [A]; rw [hB_eq, adjoint_rankOne, rankOne_comp_rankOne, inner_e₀_e₁, zero_smul]
  have hBA_rad : (B† ∘L A).numericalRadius = 1 / 2 := by
    have hBA : B† ∘L A = B† := by
      dsimp only [A]; rw [hB_eq, adjoint_rankOne, rankOne_comp_rankOne, inner_e₀_self, one_smul]
    rw [hBA, numericalRadius_adjoint, numericalRadius_jordanShiftFinTwo]
  have hpop : ‖A.modulus ^ 2 + B.modulus ^ 2‖ = 1 := by
    dsimp only [A]
    rw [hB_eq, modulus_sq_rankOne norm_e₀, modulus_sq_rankOne norm_e₀,
      rankOne_e₀_add_rankOne_e₁, norm_one]
  have hrhs2 : √(‖(A.numericalRadius ^ 2) • (A†).modulus ^ 2 +
      (B.numericalRadius ^ 2) • (B†).modulus ^ 2‖ +
      2 * A.numericalRadius * B.numericalRadius * (A ∘L B†).numericalRadius) = √5 / 2 := by
    have hAadj_mod : (A†).modulus ^ 2 = rankOne ℂ e₀ e₀ := by
      dsimp only [A]; rw [adjoint_rankOne, modulus_sq_rankOne norm_e₀]
    have hBadj_mod : (B†).modulus ^ 2 = rankOne ℂ e₀ e₀ := by
      rw [hB_eq, adjoint_rankOne, modulus_sq_rankOne norm_e₁]
    rw [hA_rad, numericalRadius_jordanShiftFinTwo, hAadj_mod, hBadj_mod, ← add_smul, norm_smul,
      norm_rankOne, norm_e₀, mul_one, mul_one, hAB, numericalRadius_zero,
      Real.norm_of_nonneg (by positivity),
      show (1 : ℝ) ^ 2 + (1 / 2) ^ 2 + 2 * 1 * (1 / 2) * 0 = 5 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hrhs1 : √(A.numericalRadius ^ 2 * ‖A‖ ^ 2 + B.numericalRadius ^ 2 * ‖B‖ ^ 2 +
      2 * A.numericalRadius * B.numericalRadius * (B† ∘L A).numericalRadius) = √7 / 2 := by
    rw [hA_rad, numericalRadius_jordanShiftFinTwo, hA_norm, norm_jordanShiftFinTwo, hBA_rad,
      show (1 : ℝ) ^ 2 * 1 ^ 2 + (1 / 2) ^ 2 * 1 ^ 2 + 2 * 1 * (1 / 2) * (1 / 2) =
        7 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨A, B, hpop, hrhs2, hrhs1, ?_⟩
  rw [hpop, hrhs2]
  have hgt2 : 2 < √5 := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ < √5 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

end FinTwoWitnesses

end Papers.arxiv_2310_03966
