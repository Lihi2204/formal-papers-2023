module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. M Rashid, Feras Bani-Ahmad, "An
   estimate for the numerical radius of the Hilbert space operators and a numerical radius
   inequality", arXiv:2307.11135 (v1), https://arxiv.org/abs/2307.11135. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import Papers.arxiv_2307_11135.Defs
import Mathlib.Analysis.CStarAlgebra.Matrix
import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import PaperLib.Analysis.InnerProductSpace.KatoInequality
import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import PaperLib.Analysis.PositiveOperator.JensenCFC
import PaperLib.Analysis.PositiveOperator.OperatorConvexity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Numerical Radius Inequalities for Sums and Products of Operators (`arXiv:2307.11135v1`, Section 2)

This module formalizes Section 2 (`MOHD-1.tex:228-451`, items 2.1–2.15) of M. H. M. Rashid and
Feras Bani-Ahmad, *An estimate for the numerical radius of the Hilbert space operators and a
numerical radius inequality* (`arXiv:2307.11135v1`), under standard Lean axioms.

## Source correspondence

`MOHD-1.tex`:
- Lemma 2.1, Eq. (11) (`MOHD-1.tex:228-233`) → `lemma_in_prod`.
- Theorem 2.2 and Corollaries 2.3–2.4 (`MOHD-1.tex:235-286`) → `thmA1`,
  `cor_norm_adjoint_mul_add_mul_adjoint_sq`, `cor_numericalRadius_sq_adjoint_mul_add`.
- Lemma 2.5 (`MOHD-1.tex:290-296`) → `lemma_D1`, `lemma_D1_eq_iff`.
- Lemma 2.6 (`MOHD-1.tex:301-308`) → `lemma_Holder_ge_one`, `lemma_Holder_le_one`,
  `lemma_Holder_neg`.
- Lemma 2.7, Eq. (14) (`MOHD-1.tex:312-319`) → `lemma_yahya1_convex`,
  `lemma_yahya1_concave`.
- Lemma 2.8, Eq. (15) (`MOHD-1.tex:322-328`) → `lemma_yahya2`.
- Theorem 2.9, Eqs. (16)–(17) (`MOHD-1.tex:330-341`) → `thm_Rahma1_T1`,
  `thm_Rahma1_T2`.
- Lemma 2.10 (`MOHD-1.tex:366-371`) → `lemma_Mohd1`.
- Lemma 2.11 (`MOHD-1.tex:373-376`) → `lemma_Mohd2`.
- Theorem 2.12 and Corollary 2.13 (`MOHD-1.tex:378-427`) → `thm_Prof1`,
  `cor_Prof1_polar`, `cor_Prof1_polarFactor`.
- Remark 2.14 and Example 2.15 (`MOHD-1.tex:429-451`) →
  `remark_Rahma23_i`, `remark_Rahma23_ii`, `remark_Rahma23_iii`, `example_2_15`.

## Formalization notes

* In Lemma 2.1 (`MOHD-1.tex:231`), the inequality omits modulus bars on the left-hand
  inner products and omits the homogeneity factor `‖η‖ ^ 2` on `‖⟪ξ, ζ⟫‖`; `lemma_in_prod` states
  the homogeneous form used in the proof of Theorem 2.2 (and
  `counterexample_lemma_in_prod` in `ErrataCounterexamples.lean` refutes the unscaled display).
* In Theorem 2.2 (`MOHD-1.tex:240`), the middle term is printed as `w(C D^* A^* B)`, whereas
  `⟪C D^* ζ, A^* B ζ⟫ = ⟪ζ, D C^* A^* B ζ⟫` yields `w(D C^* A^* B)` as stated in Corollary 2.4
  (`MOHD-1.tex:284`); `thmA1` proves the repaired `w(D C^* A^* B)` bound and
  `counterexample_thmA1_transposed_order` in `ErrataCounterexamples.lean` refutes the un-repaired
  term.
* In Theorem 2.12 and Corollary 2.13 (`MOHD-1.tex:378-388, 417-427`), the hypothesis `ψ 0 = 0`
  required by Lemma 2.11 (`MOHD-1.tex:409-410`) is omitted from the statements; `thm_Prof1`,
  `cor_Prof1_polar`, and `cor_Prof1_polarFactor` include `ψ 0 = 0` (with `IsUnit T` guarding
  negative modulus powers in `cor_Prof1_polar`, and generalizing away the redundant `1 ≤ α + β`
  constraint in both polar corollaries). The `ψ 0 ≠ 0` counterexamples appear in
  `ErrataCounterexamples.lean`. In Remark 2.14(iii) (`MOHD-1.tex:442`), `MI` is a stray
  typographical symbol for the identity operator `I`, and in Example 2.15
  (`MOHD-1.tex:450`), `7.94` is a truncated decimal approximation to `257 * √3 / 56 ≈ 7.948876`.
-/

public section

namespace Papers.arxiv_2307_11135

open scoped InnerProductSpace InnerProduct

/-! ### Two-Vector Inner-Product Lemma and Norm/Numerical-Radius Sum Bounds -/

section InnerProdAndSumBounds

/-- Homogeneous Dragomir two-vector inner-product bound: for `ξ, ζ, η` in a complex inner product
space,
`‖⟪η, ξ⟫_ℂ‖ ^ 2 + ‖⟪η, ζ⟫_ℂ‖ ^ 2 ≤ ‖η‖ ^ 2 * max (‖ξ‖ ^ 2) (‖ζ‖ ^ 2) + ‖η‖ ^ 2 * ‖⟪ξ, ζ⟫_ℂ‖`. -/
theorem lemma_in_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ξ ζ η : H) :
    ‖⟪η, ξ⟫_ℂ‖ ^ 2 + ‖⟪η, ζ⟫_ℂ‖ ^ 2 ≤
      ‖η‖ ^ 2 * max (‖ξ‖ ^ 2) (‖ζ‖ ^ 2) + ‖η‖ ^ 2 * ‖⟪ξ, ζ⟫_ℂ‖ := by
  have h := InnerProductSpace.norm_inner_sq_add_norm_inner_sq_le_max (𝕜 := ℂ) ξ ζ η
  rw [norm_inner_symm η ξ, norm_inner_symm η ζ]
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma modulus_sq_eq_adjoint_comp (T : H →L[ℂ] H) :
    T.modulus ^ 2 = T† ∘L T := by
  rw [sq, ContinuousLinearMap.mul_def, T.modulus_comp_modulus]

private lemma re_inner_modulus_sq (T : H →L[ℂ] H) (ζ : H) :
    RCLike.re ⟪ζ, (T.modulus ^ 2) ζ⟫_ℂ = ‖T ζ‖ ^ 2 := by
  rw [modulus_sq_eq_adjoint_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq (𝕜 := ℂ)]

omit [CompleteSpace H] in
private lemma abs_re_inner_le_opNorm_of_norm_eq_one (X : H →L[ℂ] H) {ζ : H} (hζ : ‖ζ‖ = 1) :
    |RCLike.re ⟪ζ, X ζ⟫_ℂ| ≤ ‖X‖ := by
  calc
    |RCLike.re ⟪ζ, X ζ⟫_ℂ| ≤ ‖⟪ζ, X ζ⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖ζ‖ * ‖X ζ‖ := norm_inner_le_norm ζ (X ζ)
    _ ≤ ‖ζ‖ * (‖X‖ * ‖ζ‖) :=
        mul_le_mul_of_nonneg_left (X.le_opNorm ζ) (norm_nonneg ζ)
    _ = ‖X‖ := by rw [hζ]; ring

private lemma norm_inner_adjoint_mul_add_sq_le (A B C D : H →L[ℂ] H) {ξ ζ : H}
    (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) :
    ‖⟪ζ, (B† ∘L A + D ∘L C†) ξ⟫_ℂ‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖(A† ∘L B).modulus ^ 2 + (C ∘L D†).modulus ^ 2‖ +
          ‖(A† ∘L B).modulus ^ 2 - (C ∘L D†).modulus ^ 2‖) +
        (D ∘L C† ∘L A† ∘L B).numericalRadius +
        2 * ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ * ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ := by
  have htri : ‖⟪ζ, (B† ∘L A + D ∘L C†) ξ⟫_ℂ‖ ≤
      ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ + ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ := by
    rw [add_apply, inner_add_right]
    exact norm_add_le _ _
  have hsq : ‖⟪ζ, (B† ∘L A + D ∘L C†) ξ⟫_ℂ‖ ^ 2 ≤
      ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ ^ 2 + ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ ^ 2 +
        2 * ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ * ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ := by
    have hnn : 0 ≤ ‖⟪ζ, (B† ∘L A + D ∘L C†) ξ⟫_ℂ‖ := norm_nonneg _
    nlinarith
  have hadj₁ : ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ = ‖⟪ξ, (A† ∘L B) ζ⟫_ℂ‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, norm_inner_symm]
  have hadj₂ : ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ = ‖⟪ξ, (C ∘L D†) ζ⟫_ℂ‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, norm_inner_symm]
  have hin := lemma_in_prod ((A† ∘L B) ζ) ((C ∘L D†) ζ) ξ
  rw [hξ, one_pow, one_mul, one_mul, ← hadj₁, ← hadj₂] at hin
  set σ : ℝ := ‖(A† ∘L B) ζ‖ ^ 2
  set τ : ℝ := ‖(C ∘L D†) ζ‖ ^ 2
  have hmax : max σ τ = (1 / 2 : ℝ) * ((σ + τ) + |σ - τ|) := by
    rcases le_total σ τ with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  set X : H →L[ℂ] H := (A† ∘L B).modulus ^ 2
  set Y : H →L[ℂ] H := (C ∘L D†).modulus ^ 2
  have hσ_re : σ = RCLike.re ⟪ζ, X ζ⟫_ℂ := (re_inner_modulus_sq (A† ∘L B) ζ).symm
  have hτ_re : τ = RCLike.re ⟪ζ, Y ζ⟫_ℂ := (re_inner_modulus_sq (C ∘L D†) ζ).symm
  have hsum_le : σ + τ ≤ ‖X + Y‖ := by
    have hre : σ + τ = RCLike.re ⟪ζ, (X + Y) ζ⟫_ℂ := by
      rw [hσ_re, hτ_re, add_apply, inner_add_right, map_add]
    exact hre.trans_le ((le_abs_self _).trans (abs_re_inner_le_opNorm_of_norm_eq_one (X + Y) hζ))
  have hdiff_le : |σ - τ| ≤ ‖X - Y‖ := by
    have hre : σ - τ = RCLike.re ⟪ζ, (X - Y) ζ⟫_ℂ := by
      rw [hσ_re, hτ_re, sub_apply, inner_sub_right, map_sub]
    rw [hre]
    exact abs_re_inner_le_opNorm_of_norm_eq_one (X - Y) hζ
  have hcross : ‖⟪(A† ∘L B) ζ, (C ∘L D†) ζ⟫_ℂ‖ ≤ (D ∘L C† ∘L A† ∘L B).numericalRadius := by
    have hinner : ⟪(C ∘L D†) ζ, (A† ∘L B) ζ⟫_ℂ = ⟪ζ, (D ∘L C† ∘L A† ∘L B) ζ⟫_ℂ := by
      calc
        ⟪(C ∘L D†) ζ, (A† ∘L B) ζ⟫_ℂ = ⟪(D†) ζ, (C†) ((A† ∘L B) ζ)⟫_ℂ := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪ζ, (D ∘L C† ∘L A† ∘L B) ζ⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint]
            rfl
    rw [norm_inner_symm, hinner]
    have hw := (D ∘L C† ∘L A† ∘L B).norm_inner_apply_self_le_numericalRadius ζ
    rwa [hζ, one_pow, mul_one] at hw
  linarith

/-- Operator-norm square inequality for `B† ∘L A + D ∘L C†` in terms of `|A† ∘L B| ^ 2`,
`|C ∘L D†| ^ 2`, `(D ∘L C† ∘L A† ∘L B).numericalRadius`, and `2 * ‖B† ∘L A‖ * ‖D ∘L C†‖`. -/
theorem thmA1 (A B C D : H →L[ℂ] H) :
    ‖B† ∘L A + D ∘L C†‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖(A† ∘L B).modulus ^ 2 + (C ∘L D†).modulus ^ 2‖ +
          ‖(A† ∘L B).modulus ^ 2 - (C ∘L D†).modulus ^ 2‖) +
        (D ∘L C† ∘L A† ∘L B).numericalRadius +
        2 * ‖B† ∘L A‖ * ‖D ∘L C†‖ := by
  set T : H →L[ℂ] H := B† ∘L A + D ∘L C†
  set R : ℝ :=
    (1 / 2 : ℝ) * (‖(A† ∘L B).modulus ^ 2 + (C ∘L D†).modulus ^ 2‖ +
        ‖(A† ∘L B).modulus ^ 2 - (C ∘L D†).modulus ^ 2‖) +
      (D ∘L C† ∘L A† ∘L B).numericalRadius +
      2 * ‖B† ∘L A‖ * ‖D ∘L C†‖
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have hw : 0 ≤ (D ∘L C† ∘L A† ∘L B).numericalRadius :=
      ContinuousLinearMap.numericalRadius_nonneg _
    positivity
  have hop : ‖T‖ ≤ √R := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg R) fun v ↦ ?_
    by_cases hTv : T v = 0
    · rw [hTv, norm_zero]
      positivity
    · have hv : v ≠ 0 := by
        rintro rfl
        exact hTv (map_zero T)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set ξ : H := (‖v‖⁻¹ : ℝ) • v
      have hξ : ‖ξ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      have hTξ_eq : T ξ = (‖v‖⁻¹ : ℝ) • T v := by
        dsimp only [ξ]
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
      have hTξ_pos : 0 < ‖T ξ‖ := by
        rw [hTξ_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
        exact mul_pos (inv_pos.mpr hv_pos) (norm_pos_iff.mpr hTv)
      set ζ : H := (‖T ξ‖⁻¹ : ℝ) • T ξ
      have hζ : ‖ζ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTξ_pos),
          inv_mul_cancel₀ hTξ_pos.ne']
      have hinner_Tξ : ‖⟪ζ, T ξ⟫_ℂ‖ = ‖T ξ‖ := by
        dsimp only [ζ]
        rw [← Complex.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
        simp
        field_simp [hTξ_pos.ne']
      have hpt := norm_inner_adjoint_mul_add_sq_le A B C D hξ hζ
      have hb₁ : ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ ≤ ‖B† ∘L A‖ := by
        calc
          ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ ≤ ‖ζ‖ * ‖(B† ∘L A) ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖ζ‖ * (‖B† ∘L A‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left ((B† ∘L A).le_opNorm ξ) (norm_nonneg ζ)
          _ = ‖B† ∘L A‖ := by rw [hζ, hξ]; ring
      have hb₂ : ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ ≤ ‖D ∘L C†‖ := by
        calc
          ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ ≤ ‖ζ‖ * ‖(D ∘L C†) ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖ζ‖ * (‖D ∘L C†‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left ((D ∘L C†).le_opNorm ξ) (norm_nonneg ζ)
          _ = ‖D ∘L C†‖ := by rw [hζ, hξ]; ring
      have hprod : 2 * ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ * ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ ≤
          2 * ‖B† ∘L A‖ * ‖D ∘L C†‖ := by
        have h1 : ‖⟪ζ, (B† ∘L A) ξ⟫_ℂ‖ * ‖⟪ζ, (D ∘L C†) ξ⟫_ℂ‖ ≤ ‖B† ∘L A‖ * ‖D ∘L C†‖ :=
          mul_le_mul hb₁ hb₂ (norm_nonneg _) (norm_nonneg _)
        linarith
      have hTξ_sq : ‖T ξ‖ ^ 2 ≤ R := by
        rw [← hinner_Tξ]
        exact hpt.trans (by dsimp only [R]; linarith)
      have hTξ_le : ‖T ξ‖ ≤ √R := by
        rw [← Real.sqrt_sq (norm_nonneg (T ξ))]
        exact Real.sqrt_le_sqrt hTξ_sq
      have hTv_eq : ‖T v‖ = ‖T ξ‖ * ‖v‖ := by
        rw [hTξ_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          mul_comm ‖v‖⁻¹, mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
      rw [hTv_eq]
      exact mul_le_mul_of_nonneg_right hTξ_le hv_pos.le
  calc
    ‖T‖ ^ 2 ≤ (√R) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hop 2
    _ = R := Real.sq_sqrt hR_nn

/-- Self-specialization `A = B = C = D = S` bounding `‖S† ∘L S + S ∘L S†‖ ^ 2`. -/
theorem cor_norm_adjoint_mul_add_mul_adjoint_sq (S : H →L[ℂ] H) :
    ‖S† ∘L S + S ∘L S†‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖S.modulus ^ 4 + (S†).modulus ^ 4‖ +
          ‖S.modulus ^ 4 - (S†).modulus ^ 4‖) +
        ((S†).modulus ^ 4).numericalRadius +
        2 * ‖S.modulus ^ 2‖ * ‖(S†).modulus ^ 2‖ := by
  have hmain := thmA1 S S S S
  have hmod₁ : (S† ∘L S).modulus = S.modulus ^ 2 := by
    have hpos : (S† ∘L S).IsPositive := by
      rw [← ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.star_eq_adjoint]
      exact star_mul_self_nonneg S
    rw [hpos.modulus_eq, modulus_sq_eq_adjoint_comp]
  have hmod₂ : (S ∘L S†).modulus = (S†).modulus ^ 2 := by
    have hpos : (S ∘L S†).IsPositive := by
      rw [← ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.star_eq_adjoint]
      exact mul_star_self_nonneg S
    rw [hpos.modulus_eq, modulus_sq_eq_adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hpow₁ : ((S† ∘L S).modulus) ^ 2 = S.modulus ^ 4 := by
    rw [hmod₁, ← pow_mul]
  have hpow₂ : ((S ∘L S†).modulus) ^ 2 = (S†).modulus ^ 4 := by
    rw [hmod₂, ← pow_mul]
  have hnorm₁ : ‖S† ∘L S‖ = ‖S.modulus ^ 2‖ := by rw [modulus_sq_eq_adjoint_comp]
  have hnorm₂ : ‖S ∘L S†‖ = ‖(S†).modulus ^ 2‖ := by
    rw [modulus_sq_eq_adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hw_le : (S ∘L S† ∘L S† ∘L S).numericalRadius ≤ ((S†).modulus ^ 4).numericalRadius := by
    have hsa : IsSelfAdjoint ((S†).modulus ^ 4) := (S†).isSelfAdjoint_modulus.pow 4
    rw [hsa.numericalRadius_eq_opNorm]
    have h4 : (S†).modulus ^ 4 = ((S†).modulus ^ 2) * ((S†).modulus ^ 2) := by
      rw [← pow_add]
    have hsa2 : IsSelfAdjoint ((S†).modulus ^ 2) := (S†).isSelfAdjoint_modulus.pow 2
    have hnorm4 : ‖(S†).modulus ^ 4‖ = ‖S‖ ^ 4 := by
      nth_rw 1 [h4]
      nth_rw 1 [← hsa2.star_eq]
      rw [CStarRing.norm_star_mul_self, ← sq, ← hnorm₂, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.star_eq_adjoint, CStarRing.norm_self_mul_star]
      ring
    have hprod_eq : S ∘L S† ∘L S† ∘L S = (S * star S) * (star S * S) := by
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      rfl
    calc
      (S ∘L S† ∘L S† ∘L S).numericalRadius ≤ ‖S ∘L S† ∘L S† ∘L S‖ :=
          ContinuousLinearMap.numericalRadius_le_opNorm _
      _ = ‖(S * star S) * (star S * S)‖ := by rw [hprod_eq]
      _ ≤ ‖S * star S‖ * ‖star S * S‖ := norm_mul_le _ _
      _ = ‖S‖ ^ 4 := by
          rw [CStarRing.norm_self_mul_star, CStarRing.norm_star_mul_self]
          ring
      _ = ‖(S†).modulus ^ 4‖ := hnorm4.symm
  rw [hpow₁, hpow₂, hnorm₁, hnorm₂] at hmain
  linarith

/-- Numerical-radius square inequality for `B† ∘L A + D ∘L C†` obtained by specializing the
two-vector estimate to coinciding unit vectors `ξ = ζ`. -/
theorem cor_numericalRadius_sq_adjoint_mul_add (A B C D : H →L[ℂ] H) :
    (B† ∘L A + D ∘L C†).numericalRadius ^ 2 ≤
      (1 / 2 : ℝ) * (‖(A† ∘L B).modulus ^ 2 + (C ∘L D†).modulus ^ 2‖ +
          ‖(A† ∘L B).modulus ^ 2 - (C ∘L D†).modulus ^ 2‖) +
        (D ∘L C† ∘L A† ∘L B).numericalRadius +
        2 * (B† ∘L A).numericalRadius * (D ∘L C†).numericalRadius := by
  set R : ℝ :=
    (1 / 2 : ℝ) * (‖(A† ∘L B).modulus ^ 2 + (C ∘L D†).modulus ^ 2‖ +
        ‖(A† ∘L B).modulus ^ 2 - (C ∘L D†).modulus ^ 2‖) +
      (D ∘L C† ∘L A† ∘L B).numericalRadius +
      2 * (B† ∘L A).numericalRadius * (D ∘L C†).numericalRadius
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have hw0 : 0 ≤ (D ∘L C† ∘L A† ∘L B).numericalRadius :=
      ContinuousLinearMap.numericalRadius_nonneg _
    have hw1 : 0 ≤ (B† ∘L A).numericalRadius := ContinuousLinearMap.numericalRadius_nonneg _
    have hw2 : 0 ≤ (D ∘L C†).numericalRadius := ContinuousLinearMap.numericalRadius_nonneg _
    positivity
  have hw_le : (B† ∘L A + D ∘L C†).numericalRadius ≤ √R := by
    rw [ContinuousLinearMap.numericalRadius_le_iff (Real.sqrt_nonneg R)]
    intro ζ hζ
    have hpt := norm_inner_adjoint_mul_add_sq_le A B C D hζ hζ
    have hb₁ : ‖⟪ζ, (B† ∘L A) ζ⟫_ℂ‖ ≤ (B† ∘L A).numericalRadius := by
      have h := (B† ∘L A).norm_inner_apply_self_le_numericalRadius ζ
      rwa [hζ, one_pow, mul_one] at h
    have hb₂ : ‖⟪ζ, (D ∘L C†) ζ⟫_ℂ‖ ≤ (D ∘L C†).numericalRadius := by
      have h := (D ∘L C†).norm_inner_apply_self_le_numericalRadius ζ
      rwa [hζ, one_pow, mul_one] at h
    have hprod : 2 * ‖⟪ζ, (B† ∘L A) ζ⟫_ℂ‖ * ‖⟪ζ, (D ∘L C†) ζ⟫_ℂ‖ ≤
        2 * (B† ∘L A).numericalRadius * (D ∘L C†).numericalRadius := by
      have h1 : ‖⟪ζ, (B† ∘L A) ζ⟫_ℂ‖ * ‖⟪ζ, (D ∘L C†) ζ⟫_ℂ‖ ≤
          (B† ∘L A).numericalRadius * (D ∘L C†).numericalRadius :=
        mul_le_mul hb₁ hb₂ (norm_nonneg _) (ContinuousLinearMap.numericalRadius_nonneg _)
      linarith
    have hsq : ‖⟪ζ, (B† ∘L A + D ∘L C†) ζ⟫_ℂ‖ ^ 2 ≤ R :=
      hpt.trans (by dsimp only [R]; linarith)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  calc
    (B† ∘L A + D ∘L C†).numericalRadius ^ 2 ≤ (√R) ^ 2 :=
        pow_le_pow_left₀ (ContinuousLinearMap.numericalRadius_nonneg _) hw_le 2
    _ = R := Real.sq_sqrt hR_nn

/-! ### Four-Operator Schwarz Inequality, Hölder–McCarthy, Mond–Pečarić, and Convex Norm Bounds -/

/-- Four-operator Cauchy–Schwarz inequality bounding `‖⟪ζ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ^ 2` by
`re ⟪ξ, |B ∘L A| ^ 2 ξ⟫ * re ⟪ζ, |(D ∘L C)†| ^ 2 ζ⟫`. -/
theorem lemma_D1 (A B C D : H →L[ℂ] H) (ξ ζ : H) :
    ‖⟪ζ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪ξ, ((B ∘L A).modulus ^ 2) ξ⟫_ℂ *
        RCLike.re ⟪ζ, (((D ∘L C)†).modulus ^ 2) ζ⟫_ℂ := by
  have hinner : ⟪ζ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ = ⟪((D ∘L C)†) ζ, (B ∘L A) ξ⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [hinner, re_inner_modulus_sq, re_inner_modulus_sq]
  have hcs : ‖⟪((D ∘L C)†) ζ, (B ∘L A) ξ⟫_ℂ‖ ≤ ‖((D ∘L C)†) ζ‖ * ‖(B ∘L A) ξ‖ :=
    norm_inner_le_norm _ _
  calc
    ‖⟪((D ∘L C)†) ζ, (B ∘L A) ξ⟫_ℂ‖ ^ 2 ≤ (‖((D ∘L C)†) ζ‖ * ‖(B ∘L A) ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖(B ∘L A) ξ‖ ^ 2 * ‖((D ∘L C)†) ζ‖ ^ 2 := by ring

/-- Equality characterization for `lemma_D1`: equality holds if and only if `B (A ξ)` and
`C† (D† ζ)` are linearly dependent over `ℂ`. -/
theorem lemma_D1_eq_iff (A B C D : H →L[ℂ] H) (ξ ζ : H) :
    ‖⟪ζ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ^ 2 =
      RCLike.re ⟪ξ, ((B ∘L A).modulus ^ 2) ξ⟫_ℂ *
        RCLike.re ⟪ζ, (((D ∘L C)†).modulus ^ 2) ζ⟫_ℂ ↔
      ¬ LinearIndependent ℂ ![B (A ξ), (C†) ((D†) ζ)] := by
  have hinner : ⟪ζ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ = ⟪(C†) ((D†) ζ), B (A ξ)⟫_ℂ := by
    have h1 : ⟪ζ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ = ⟪((D ∘L C)†) ζ, (B ∘L A) ξ⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [h1, ContinuousLinearMap.adjoint_comp]
    rfl
  have hre₁ : RCLike.re ⟪ξ, ((B ∘L A).modulus ^ 2) ξ⟫_ℂ = ‖B (A ξ)‖ ^ 2 :=
    re_inner_modulus_sq (B ∘L A) ξ
  have hre₂ : RCLike.re ⟪ζ, (((D ∘L C)†).modulus ^ 2) ζ⟫_ℂ = ‖(C†) ((D†) ζ)‖ ^ 2 := by
    rw [re_inner_modulus_sq, ContinuousLinearMap.adjoint_comp]
    rfl
  rw [hinner, hre₁, hre₂, norm_inner_symm]
  set u : H := B (A ξ)
  set v : H := (C†) ((D†) ζ)
  have hsq_iff : ‖⟪u, v⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 ↔ ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
    rw [← mul_pow]
    exact sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hsq_iff]
  by_cases hu : u = 0
  · rw [hu, inner_zero_left, norm_zero, norm_zero, zero_mul]
    simp only [true_iff]
    intro hli
    exact hli.ne_zero 0 (by simp)
  · by_cases hv : v = 0
    · rw [hv, inner_zero_right, norm_zero, norm_zero, mul_zero]
      simp only [true_iff]
      intro hli
      exact hli.ne_zero 1 (by simp)
    · rw [norm_inner_eq_norm_iff hu hv]
      constructor
      · rintro ⟨c, -, hc_eq⟩ hli
        have hrel : (-c) • u + (1 : ℂ) • v = 0 := by
          rw [hc_eq]
          module
        have h := LinearIndependent.pair_iff.mp hli (-c) 1 hrel
        exact one_ne_zero h.2
      · intro hdep
        rw [LinearIndependent.pair_iff] at hdep
        push Not at hdep
        rcases hdep with ⟨s, t, hst, hne⟩
        by_cases ht : t = 0
        · rw [ht, zero_smul, add_zero, smul_eq_zero] at hst
          rcases hst with hs | h_abs
          · exact False.elim (hne hs ht)
          · exact False.elim (hu h_abs)
        · refine ⟨-t⁻¹ * s, ?_, ?_⟩
          · intro hc
            have hs : s = 0 := by
              have hmul := congrArg (fun z : ℂ ↦ -t * z) hc
              simp only [mul_zero, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ ht, one_mul] at hmul
              exact hmul
            rw [hs, zero_smul, zero_add, smul_eq_zero] at hst
            exact hv (hst.resolve_left ht)
          · have hv_eq : t • v = (-s) • u := by
              rw [add_comm] at hst
              simpa [neg_smul] using eq_neg_iff_add_eq_zero.mpr hst
            calc
              v = t⁻¹ • (t • v) := by rw [inv_smul_smul₀ ht]
              _ = (-t⁻¹ * s) • u := by rw [hv_eq, smul_smul]; ring_nf

/-- Hölder–McCarthy superadditivity on unit vectors for `0 ≤ T` and `1 ≤ r`. -/
theorem lemma_Holder_ge_one {T : H →L[ℂ] H} (hT : 0 ≤ T) {r : ℝ} (hr : 1 ≤ r)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    (RCLike.re ⟪ξ, T ξ⟫_ℂ) ^ r ≤ RCLike.re ⟪ξ, (T ^ r) ξ⟫_ℂ :=
  ContinuousLinearMap.re_inner_rpow_le hT hr hξ

/-- Hölder–McCarthy concavity bound on unit vectors for `0 ≤ T` and `0 < r ≤ 1`. -/
theorem lemma_Holder_le_one {T : H →L[ℂ] H} (hT : 0 ≤ T) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪ξ, (T ^ r) ξ⟫_ℂ ≤ (RCLike.re ⟪ξ, T ξ⟫_ℂ) ^ r :=
  ContinuousLinearMap.re_inner_le_rpow hT hr0 hr1 hξ

/-- Negative-exponent Hölder–McCarthy inequality on unit vectors for invertible `0 ≤ T` and
`r < 0`. -/
theorem lemma_Holder_neg {T : H →L[ℂ] H} (hT : 0 ≤ T) (hT_unit : IsUnit T) {r : ℝ} (hr : r < 0)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    (RCLike.re ⟪ξ, T ξ⟫_ℂ) ^ r ≤ RCLike.re ⟪ξ, (T ^ r) ξ⟫_ℂ := by
  have hsp : IsStrictlyPositive T := hT_unit.isStrictlyPositive hT
  exact ContinuousLinearMap.re_inner_rpow_le_of_neg hsp hr hξ

/-- Mond–Pečarić operator Jensen inequality on unit vectors for convex `ψ` on a set `J` containing
`spectrum ℝ T`. -/
theorem lemma_yahya1_convex {T : H →L[ℂ] H} {J : Set ℝ} {ψ : ℝ → ℝ}
    (hT : IsSelfAdjoint T) (hspec : spectrum ℝ T ⊆ J) (hψ : ConvexOn ℝ J ψ)
    (hψ_cont : ContinuousOn ψ (spectrum ℝ T)) {ξ : H} (hξ : ‖ξ‖ = 1) :
    ψ (RCLike.re ⟪ξ, T ξ⟫_ℂ) ≤ RCLike.re ⟪ξ, cfc ψ T ξ⟫_ℂ :=
  ContinuousLinearMap.map_re_inner_le_re_inner_cfc hT hspec hψ hψ_cont hξ

/-- Concave Mond–Pečarić operator Jensen inequality on unit vectors. -/
theorem lemma_yahya1_concave {T : H →L[ℂ] H} {J : Set ℝ} {ψ : ℝ → ℝ}
    (hT : IsSelfAdjoint T) (hspec : spectrum ℝ T ⊆ J) (hψ : ConcaveOn ℝ J ψ)
    (hψ_cont : ContinuousOn ψ (spectrum ℝ T)) {ξ : H} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪ξ, cfc ψ T ξ⟫_ℂ ≤ ψ (RCLike.re ⟪ξ, T ξ⟫_ℂ) :=
  ContinuousLinearMap.re_inner_cfc_le_map_re_inner hT hspec hψ hψ_cont hξ

/-- Aujla–Silva operator-norm subadditivity for nonnegative monotone convex `ψ` on `[0, ∞)` and
positive operators `T, S` with weight `μ ∈ (0, 1)`. -/
theorem lemma_yahya2 {T S : H →L[ℂ] H} (hT : 0 ≤ T) (hS : 0 ≤ S)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) {ψ : ℝ → ℝ}
    (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) :
    ‖cfc ψ (μ • T + (1 - μ) • S)‖ ≤ ‖μ • cfc ψ T + (1 - μ) • cfc ψ S‖ := by
  have h := ContinuousLinearMap.norm_cfc_weightedAdd_le hS hT ⟨hμ.1.le, hμ.2.le⟩
    hψ_conv hψ_mono hψ_nn
  simpa [add_comm] using h

private lemma cfc_rpow_of_rpow {X : H →L[ℂ] H} (hX : 0 ≤ X) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    cfc (fun t : ℝ ↦ t ^ r) (X ^ s) = X ^ (s * r) := by
  have hs_cont : Continuous (fun t : ℝ ↦ t ^ s) :=
    continuous_iff_continuousAt.mpr fun x ↦ Real.continuousAt_rpow_const x s (Or.inr hs)
  have hr_cont : Continuous (fun t : ℝ ↦ t ^ r) :=
    continuous_iff_continuousAt.mpr fun x ↦ Real.continuousAt_rpow_const x r (Or.inr hr)
  have hX_sa : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg hX
  rw [CFC.rpow_eq_cfc_real hX, CFC.rpow_eq_cfc_real hX,
    ← cfc_comp' (fun t : ℝ ↦ t ^ r) (fun t : ℝ ↦ t ^ s) X
      hr_cont.continuousOn hs_cont.continuousOn hX_sa]
  refine cfc_congr fun t ht ↦ ?_
  exact (Real.rpow_mul (spectrum_nonneg_of_nonneg hX ht) s r).symm

private lemma rpow_rpow_eq_sq {P : H →L[ℂ] H} (hP : 0 ≤ P) {s : ℝ} (hs : 0 < s) :
    (P ^ (2 / s)) ^ s = P ^ (2 : ℕ) := by
  have hPs : 0 ≤ P ^ (2 / s) := CFC.rpow_nonneg
  rw [CFC.rpow_eq_cfc_real hPs, cfc_rpow_of_rpow hP (by positivity) hs.le,
    div_mul_cancel₀ 2 hs.ne', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    CFC.rpow_natCast P 2 hP]

private lemma numericalRadius_sq_le_weightedAdd_rpow (A B C D : H →L[ℂ] H)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    (D ∘L C ∘L B ∘L A).numericalRadius ^ 2 ≤
      ‖μ • ((B ∘L A).modulus ^ (2 / μ)) +
        (1 - μ) • (((D ∘L C)†).modulus ^ (2 / (1 - μ)))‖ := by
  set P : H →L[ℂ] H := (B ∘L A).modulus
  set Q : H →L[ℂ] H := ((D ∘L C)†).modulus
  set M : H →L[ℂ] H := μ • (P ^ (2 / μ)) + (1 - μ) • (Q ^ (2 / (1 - μ)))
  have hP : 0 ≤ P := (B ∘L A).modulus_nonneg
  have hQ : 0 ≤ Q := ((D ∘L C)†).modulus_nonneg
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hw_le : (D ∘L C ∘L B ∘L A).numericalRadius ≤ √‖M‖ := by
    rw [ContinuousLinearMap.numericalRadius_le_iff (Real.sqrt_nonneg _)]
    intro ξ hξ
    have hD1 := lemma_D1 A B C D ξ ξ
    have hPrpow : 0 ≤ P ^ (2 / μ) := CFC.rpow_nonneg
    have hQrpow : 0 ≤ Q ^ (2 / (1 - μ)) := CFC.rpow_nonneg
    have hP_le : RCLike.re ⟪ξ, (P ^ 2) ξ⟫_ℂ ≤ (RCLike.re ⟪ξ, (P ^ (2 / μ)) ξ⟫_ℂ) ^ μ := by
      rw [← rpow_rpow_eq_sq hP hμ.1]
      exact lemma_Holder_le_one hPrpow hμ.1 hμ.2.le hξ
    have hQ_le : RCLike.re ⟪ξ, (Q ^ 2) ξ⟫_ℂ ≤
        (RCLike.re ⟪ξ, (Q ^ (2 / (1 - μ))) ξ⟫_ℂ) ^ (1 - μ) := by
      rw [← rpow_rpow_eq_sq hQ h1μ]
      exact lemma_Holder_le_one hQrpow h1μ (by linarith [hμ.1]) hξ
    have ha_nn : 0 ≤ RCLike.re ⟪ξ, (P ^ (2 / μ)) ξ⟫_ℂ := by
      have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hPrpow).re_inner_nonneg_right ξ
      simpa using h
    have hb_nn : 0 ≤ RCLike.re ⟪ξ, (Q ^ (2 / (1 - μ))) ξ⟫_ℂ := by
      have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hQrpow).re_inner_nonneg_right ξ
      simpa using h
    have hmul : RCLike.re ⟪ξ, (P ^ 2) ξ⟫_ℂ * RCLike.re ⟪ξ, (Q ^ 2) ξ⟫_ℂ ≤
        (RCLike.re ⟪ξ, (P ^ (2 / μ)) ξ⟫_ℂ) ^ μ *
          (RCLike.re ⟪ξ, (Q ^ (2 / (1 - μ))) ξ⟫_ℂ) ^ (1 - μ) :=
      mul_le_mul hP_le hQ_le (by rw [re_inner_modulus_sq]; positivity)
        (Real.rpow_nonneg ha_nn μ)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hμ.1.le h1μ.le ha_nn hb_nn
      (add_sub_cancel μ 1)
    have hre_M : μ * RCLike.re ⟪ξ, (P ^ (2 / μ)) ξ⟫_ℂ +
        (1 - μ) * RCLike.re ⟪ξ, (Q ^ (2 / (1 - μ))) ξ⟫_ℂ = RCLike.re ⟪ξ, M ξ⟫_ℂ := by
      dsimp only [M]
      rw [add_apply, ← Complex.coe_smul, ← Complex.coe_smul,
        smul_apply, smul_apply, inner_add_right,
        inner_smul_right, inner_smul_right]
      simp
    have hM_le : RCLike.re ⟪ξ, M ξ⟫_ℂ ≤ ‖M‖ :=
      (le_abs_self _).trans (abs_re_inner_le_opNorm_of_norm_eq_one M hξ)
    have hsq : ‖⟪ξ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ^ 2 ≤ ‖M‖ := by
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  calc
    (D ∘L C ∘L B ∘L A).numericalRadius ^ 2 ≤ (√‖M‖) ^ 2 :=
        pow_le_pow_left₀ (ContinuousLinearMap.numericalRadius_nonneg _) hw_le 2
    _ = ‖M‖ := Real.sq_sqrt (norm_nonneg M)

/-- Convex-function numerical-radius square bound for a four-operator product `D ∘L C ∘L B ∘L A`
with weight `μ ∈ (0, 1)`. -/
theorem thm_Rahma1_T1 [Nontrivial H] (A B C D : H →L[ℂ] H) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) :
    ψ ((D ∘L C ∘L B ∘L A).numericalRadius ^ 2) ≤
      ‖μ • cfc ψ ((B ∘L A).modulus ^ (2 / μ)) +
        (1 - μ) • cfc ψ (((D ∘L C)†).modulus ^ (2 / (1 - μ)))‖ := by
  set P : H →L[ℂ] H := (B ∘L A).modulus ^ (2 / μ)
  set Q : H →L[ℂ] H := (((D ∘L C)†).modulus ^ (2 / (1 - μ)))
  have hP : 0 ≤ P := CFC.rpow_nonneg
  have hQ : 0 ≤ Q := CFC.rpow_nonneg
  have hM : 0 ≤ μ • P + (1 - μ) • Q :=
    add_nonneg (smul_nonneg hμ.1.le hP) (smul_nonneg (sub_nonneg.mpr hμ.2.le) hQ)
  have hT3 := numericalRadius_sq_le_weightedAdd_rpow A B C D hμ
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
    Real.continuousOn_Ici_of_monotoneOn_convexOn hψ_mono hψ_conv
  calc
    ψ ((D ∘L C ∘L B ∘L A).numericalRadius ^ 2) ≤ ψ ‖μ • P + (1 - μ) • Q‖ :=
        hψ_mono (sq_nonneg _) (norm_nonneg _) hT3
    _ = ‖cfc ψ (μ • P + (1 - μ) • Q)‖ :=
        (ContinuousLinearMap.norm_cfc_of_monotoneOn hM hψ_cont hψ_mono hψ_nn).symm
    _ ≤ ‖μ • cfc ψ P + (1 - μ) • cfc ψ Q‖ :=
        lemma_yahya2 hP hQ hμ hψ_conv hψ_mono hψ_nn

/-- Power specialization `ψ(t) = t ^ r` (`1 ≤ r`) bounding
`(D ∘L C ∘L B ∘L A).numericalRadius ^ (2 * r)`. -/
theorem thm_Rahma1_T2 (A B C D : H →L[ℂ] H) {μ r : ℝ}
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 ≤ r) :
    (D ∘L C ∘L B ∘L A).numericalRadius ^ (2 * r) ≤
      ‖μ • ((B ∘L A).modulus ^ (2 * r / μ)) +
        (1 - μ) • (((D ∘L C)†).modulus ^ (2 * r / (1 - μ)))‖ := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton,
      Real.zero_rpow (by linarith : 2 * r ≠ 0)]
    exact norm_nonneg _
  · have hr0 : 0 ≤ r := zero_le_one.trans hr
    have h1 := thm_Rahma1_T1 A B C D hμ (convexOn_rpow hr)
      (fun a ha b _ hab ↦ Real.rpow_le_rpow ha hab hr0)
      (fun t ht ↦ Real.rpow_nonneg ht r)
    have hlhs : ((D ∘L C ∘L B ∘L A).numericalRadius ^ 2) ^ r =
        (D ∘L C ∘L B ∘L A).numericalRadius ^ (2 * r) := by
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (ContinuousLinearMap.numericalRadius_nonneg _), Nat.cast_ofNat]
    have hrhs₁ : cfc (fun t : ℝ ↦ t ^ r) ((B ∘L A).modulus ^ (2 / μ)) =
        (B ∘L A).modulus ^ (2 * r / μ) := by
      rw [cfc_rpow_of_rpow (B ∘L A).modulus_nonneg (by linarith [div_pos zero_lt_two hμ.1]) hr0,
        div_mul_eq_mul_div]
    have hrhs₂ : cfc (fun t : ℝ ↦ t ^ r) (((D ∘L C)†).modulus ^ (2 / (1 - μ))) =
        ((D ∘L C)†).modulus ^ (2 * r / (1 - μ)) := by
      have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
      rw [cfc_rpow_of_rpow ((D ∘L C)†).modulus_nonneg (by positivity) hr0, div_mul_eq_mul_div]
    rwa [hlhs, hrhs₁, hrhs₂] at h1

end InnerProdAndSumBounds

/-! ### Separated Arithmetic–Geometric Mean Refinement and Convex Subhomogeneity -/

section SeparatedRefinement

/-- Separated scalar refinement of the arithmetic-geometric mean inequality: when `0 < δ < Δ`
separates `min μ ν ≤ δ` from `Δ ≤ max μ ν` for `μ, ν > 0`,
`(Δ + δ) / (2 * √(δ * Δ)) * √(μ * ν) ≤ (μ + ν) / 2`. -/
theorem lemma_Mohd1 {μ ν δ Δ : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hmin : min μ ν ≤ δ) (hδΔ : δ < Δ) (hmax : Δ ≤ max μ ν) :
    (Δ + δ) / (2 * √(δ * Δ)) * √(μ * ν) ≤ (μ + ν) / 2 := by
  have hδΔ_pos : 0 < δ * Δ := mul_pos hδ hΔ
  have hμν_pos : 0 < μ * ν := mul_pos hμ hν
  have hsqrt_pos : 0 < √(δ * Δ) := Real.sqrt_pos.mpr hδΔ_pos
  have hpoly : (Δ + δ) ^ 2 * (μ * ν) ≤ (μ + ν) ^ 2 * (δ * Δ) := by
    rcases le_total μ ν with hμν | hνμ
    · have hμδ : μ ≤ δ := by rwa [min_eq_left hμν] at hmin
      have hΔν : Δ ≤ ν := by rwa [max_eq_right hμν] at hmax
      have hf₁ : 0 ≤ δ * ν - μ * Δ := by
        have h := mul_le_mul hμδ hΔν hΔ.le hδ.le
        linarith
      have hf₂ : 0 ≤ Δ * ν - μ * δ := by
        have hμΔ : μ ≤ Δ := hμδ.trans hδΔ.le
        have h := mul_le_mul hμΔ (hδΔ.le.trans hΔν) hδ.le hΔ.le
        linarith
      have hprod : 0 ≤ (δ * ν - μ * Δ) * (Δ * ν - μ * δ) := mul_nonneg hf₁ hf₂
      linarith [show (μ + ν) ^ 2 * (δ * Δ) - (Δ + δ) ^ 2 * (μ * ν) =
        (δ * ν - μ * Δ) * (Δ * ν - μ * δ) by ring]
    · have hνδ : ν ≤ δ := by rwa [min_eq_right hνμ] at hmin
      have hΔμ : Δ ≤ μ := by rwa [max_eq_left hνμ] at hmax
      have hf₁ : 0 ≤ δ * μ - ν * Δ := by
        have h := mul_le_mul hνδ hΔμ hΔ.le hδ.le
        linarith
      have hf₂ : 0 ≤ Δ * μ - ν * δ := by
        have hνΔ : ν ≤ Δ := hνδ.trans hδΔ.le
        have h := mul_le_mul hνΔ (hδΔ.le.trans hΔμ) hδ.le hΔ.le
        linarith
      have hprod : 0 ≤ (δ * μ - ν * Δ) * (Δ * μ - ν * δ) := mul_nonneg hf₁ hf₂
      linarith [show (μ + ν) ^ 2 * (δ * Δ) - (Δ + δ) ^ 2 * (μ * ν) =
        (δ * μ - ν * Δ) * (Δ * μ - ν * δ) by ring]
  have hmul_le : (Δ + δ) * √(μ * ν) ≤ (μ + ν) * √(δ * Δ) := by
    have hsq : ((Δ + δ) * √(μ * ν)) ^ 2 ≤ ((μ + ν) * √(δ * Δ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hμν_pos.le, Real.sq_sqrt hδΔ_pos.le]
      exact hpoly
    have hnn₁ : 0 ≤ (Δ + δ) * √(μ * ν) := by positivity
    have hnn₂ : 0 ≤ (μ + ν) * √(δ * Δ) := by positivity
    nlinarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < 2 * √(δ * Δ)) zero_lt_two]
  linarith

/-- Subhomogeneity of convex functions vanishing at `0`: for `ψ` convex on `[0, ∞)` with `ψ 0 = 0`
and `α ∈ [0, 1]`, `ψ (α * t) ≤ α * ψ t` for all `t ≥ 0`. -/
theorem lemma_Mohd2 {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Ici 0) ψ) (hψ0 : ψ 0 = 0)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    ψ (α * t) ≤ α * ψ t := by
  have h := hψ.2 (le_refl (0 : ℝ)) ht (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)
  simp only [smul_eq_mul, mul_zero, zero_add, hψ0] at h
  exact h

end SeparatedRefinement

/-! ### Separated Convex Numerical-Radius Bounds, Polar Corollary, Remarks, and Example -/

section SeparatedOperatorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma re_inner_nonneg_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) (ξ : H) :
    0 ≤ RCLike.re ⟪ξ, P ξ⟫_ℂ := by
  have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).re_inner_nonneg_right ξ
  simpa using h

omit [CompleteSpace H] in
private lemma re_inner_le_const_of_le_smul_one {P : H →L[ℂ] H} {c : ℝ}
    (hle : P ≤ c • (1 : H →L[ℂ] H)) {ξ : H} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪ξ, P ξ⟫_ℂ ≤ c := by
  have hdiff : 0 ≤ c • (1 : H →L[ℂ] H) - P := sub_nonneg.mpr hle
  have hre := re_inner_nonneg_of_nonneg hdiff ξ
  rw [sub_apply, ← Complex.coe_smul, smul_apply] at hre
  have hone : (1 : H →L[ℂ] H) ξ = ξ := rfl
  rw [hone, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ] at hre
  simp only [one_pow, RCLike.ofReal_one, mul_one, map_sub, RCLike.re_to_complex,
    Complex.ofReal_re] at hre
  change 0 ≤ c - RCLike.re ⟪ξ, P ξ⟫_ℂ at hre
  linarith

omit [CompleteSpace H] in
private lemma const_le_re_inner_of_smul_one_le {P : H →L[ℂ] H} {c : ℝ}
    (hle : c • (1 : H →L[ℂ] H) ≤ P) {ξ : H} (hξ : ‖ξ‖ = 1) :
    c ≤ RCLike.re ⟪ξ, P ξ⟫_ℂ := by
  have hdiff : 0 ≤ P - c • (1 : H →L[ℂ] H) := sub_nonneg.mpr hle
  have hre := re_inner_nonneg_of_nonneg hdiff ξ
  rw [sub_apply, ← Complex.coe_smul, smul_apply] at hre
  have hone : (1 : H →L[ℂ] H) ξ = ξ := rfl
  rw [hone, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ] at hre
  simp only [one_pow, RCLike.ofReal_one, mul_one, map_sub, RCLike.re_to_complex,
    Complex.ofReal_re] at hre
  change 0 ≤ RCLike.re ⟪ξ, P ξ⟫_ℂ - c at hre
  linarith

private lemma two_mul_sqrt_div_add_le_one {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) :
    2 * √(δ * Δ) / (δ + Δ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have hsq : 0 ≤ (√δ - √Δ) ^ 2 := sq_nonneg _
  have hsub : (√δ - √Δ) ^ 2 = δ + Δ - 2 * √(δ * Δ) := by
    rw [sub_sq, Real.sq_sqrt hδ.le, Real.sq_sqrt hΔ.le, mul_assoc 2, ← Real.sqrt_mul hδ.le]
    ring
  linarith

private lemma numericalRadius_convex_bound [Nontrivial H] {P Q M : H →L[ℂ] H} {δ Δ : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hw_le : M.numericalRadius ≤ √(δ * Δ) / (δ + Δ) * ‖P + Q‖) {ψ : ℝ → ℝ}
    (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) (hψ0 : ψ 0 = 0) :
    ψ M.numericalRadius ≤ √(δ * Δ) / (δ + Δ) * ‖cfc ψ P + cfc ψ Q‖ := by
  set α : ℝ := 2 * √(δ * Δ) / (δ + Δ)
  have hα_nn : 0 ≤ α := by positivity
  have hα_le : α ≤ 1 := two_mul_sqrt_div_add_le_one hδ hΔ
  have hmean : 0 ≤ (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q :=
    add_nonneg (smul_nonneg (by norm_num) hP) (smul_nonneg (by norm_num) hQ)
  have hhalf_eq : ‖(1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q‖ = (1 / 2 : ℝ) * ‖P + Q‖ := by
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hw_alpha : M.numericalRadius ≤ α * ‖(1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q‖ := by
    rw [hhalf_eq]
    have hcoeff : α * (1 / 2 : ℝ) = √(δ * Δ) / (δ + Δ) := by dsimp only [α]; ring
    exact hw_le.trans_eq (by rw [← hcoeff]; ring)
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
    Real.continuousOn_Ici_of_monotoneOn_convexOn hψ_mono hψ_conv
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub1 : (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 := by norm_num
  calc
    ψ M.numericalRadius ≤ ψ (α * ‖(1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q‖) :=
        hψ_mono (ContinuousLinearMap.numericalRadius_nonneg _)
          (mul_nonneg hα_nn (norm_nonneg _)) hw_alpha
    _ ≤ α * ψ ‖(1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q‖ :=
        lemma_Mohd2 hψ_conv hψ0 ⟨hα_nn, hα_le⟩ (norm_nonneg _)
    _ = α * ‖cfc ψ ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q)‖ := by
        rw [ContinuousLinearMap.norm_cfc_of_monotoneOn hmean hψ_cont hψ_mono hψ_nn]
    _ ≤ α * ‖(1 / 2 : ℝ) • cfc ψ P + (1 / 2 : ℝ) • cfc ψ Q‖ := by
        have hAS := lemma_yahya2 hP hQ hhalf_mem hψ_conv hψ_mono hψ_nn
        rw [hsub1] at hAS
        exact mul_le_mul_of_nonneg_left hAS hα_nn
    _ = √(δ * Δ) / (δ + Δ) * ‖cfc ψ P + cfc ψ Q‖ := by
        rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        dsimp only [α]; ring

/-- Separated convex numerical-radius inequality for a four-operator product `D ∘L C ∘L B ∘L A`
when `|B ∘L A| ^ 2` and `|(D ∘L C)†| ^ 2` are separated by `0 < δ < Δ`. -/
theorem thm_Prof1 (A B C D : H →L[ℂ] H) {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hsep :
      (IsStrictlyPositive ((B ∘L A).modulus ^ 2) ∧
        (B ∘L A).modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ ((D ∘L C)†).modulus ^ 2) ∨
      (IsStrictlyPositive (((D ∘L C)†).modulus ^ 2) ∧
        ((D ∘L C)†).modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ (B ∘L A).modulus ^ 2))
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) (hψ0 : ψ 0 = 0) :
    ψ (D ∘L C ∘L B ∘L A).numericalRadius ≤
      √(δ * Δ) / (δ + Δ) *
        ‖cfc ψ ((B ∘L A).modulus ^ 2) + cfc ψ (((D ∘L C)†).modulus ^ 2)‖ := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton, hψ0]
    positivity
  · set P : H →L[ℂ] H := (B ∘L A).modulus ^ 2
    set Q : H →L[ℂ] H := ((D ∘L C)†).modulus ^ 2
    have hP : 0 ≤ P := by
      dsimp only [P]
      rw [modulus_sq_eq_adjoint_comp, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.star_eq_adjoint]
      exact star_mul_self_nonneg _
    have hQ : 0 ≤ Q := by
      dsimp only [Q]
      rw [modulus_sq_eq_adjoint_comp, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.star_eq_adjoint]
      exact star_mul_self_nonneg _
    have hw_le : (D ∘L C ∘L B ∘L A).numericalRadius ≤ √(δ * Δ) / (δ + Δ) * ‖P + Q‖ := by
      have hfac_nn : 0 ≤ √(δ * Δ) / (δ + Δ) := by positivity
      rw [ContinuousLinearMap.numericalRadius_le_iff (mul_nonneg hfac_nn (norm_nonneg _))]
      intro ξ hξ
      have hξ_ne : ξ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hξ
        exact zero_ne_one hξ
      set μ : ℝ := RCLike.re ⟪ξ, P ξ⟫_ℂ
      set ν : ℝ := RCLike.re ⟪ξ, Q ξ⟫_ℂ
      have hsep_scalar : 0 < μ ∧ 0 < ν ∧ min μ ν ≤ δ ∧ Δ ≤ max μ ν := by
        rcases hsep with ⟨hPsp, hPδ, hΔQ⟩ | ⟨hQsp, hQδ, hΔP⟩
        · have hμ_pos : 0 < μ := ContinuousLinearMap.re_inner_pos_of_isStrictlyPositive hPsp hξ_ne
          have hμδ : μ ≤ δ := re_inner_le_const_of_le_smul_one hPδ hξ
          have hΔν : Δ ≤ ν := const_le_re_inner_of_smul_one_le hΔQ hξ
          have hμν : μ ≤ ν := hμδ.trans (hδΔ.le.trans hΔν)
          exact ⟨hμ_pos, hΔ.trans_le hΔν, by rwa [min_eq_left hμν], by rwa [max_eq_right hμν]⟩
        · have hν_pos : 0 < ν := ContinuousLinearMap.re_inner_pos_of_isStrictlyPositive hQsp hξ_ne
          have hνδ : ν ≤ δ := re_inner_le_const_of_le_smul_one hQδ hξ
          have hΔμ : Δ ≤ μ := const_le_re_inner_of_smul_one_le hΔP hξ
          have hνμ : ν ≤ μ := hνδ.trans (hδΔ.le.trans hΔμ)
          exact ⟨hΔ.trans_le hΔμ, hν_pos, by rwa [min_eq_right hνμ], by rwa [max_eq_left hνμ]⟩
      have hMohd := lemma_Mohd1 hsep_scalar.1 hsep_scalar.2.1 hδ hΔ
        hsep_scalar.2.2.1 hδΔ hsep_scalar.2.2.2
      have hnorm_le : ‖⟪ξ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ≤ √(μ * ν) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (lemma_D1 A B C D ξ ξ)
      have hbound : √(μ * ν) ≤ √(δ * Δ) / (δ + Δ) * (μ + ν) := by
        have hpos_den : 0 < δ + Δ := by positivity
        have hpos_sq : 0 < √(δ * Δ) := Real.sqrt_pos.mpr (mul_pos hδ hΔ)
        have h2 : (δ + Δ) / (2 * √(δ * Δ)) * √(μ * ν) ≤ (μ + ν) / 2 := by
          rwa [add_comm δ Δ]
        have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hpos_sq hpos_den).le
        have hl : √(δ * Δ) / (δ + Δ) * ((δ + Δ) / (2 * √(δ * Δ)) * √(μ * ν)) =
            √(μ * ν) / 2 := by field_simp [hpos_den.ne', hpos_sq.ne']
        rw [hl] at h3
        linarith
      have hsum_op : μ + ν ≤ ‖P + Q‖ := by
        have hsum_re : μ + ν = RCLike.re ⟪ξ, (P + Q) ξ⟫_ℂ := by
          dsimp only [μ, ν]; rw [add_apply, inner_add_right, map_add]
        rw [hsum_re]
        exact (le_abs_self _).trans (abs_re_inner_le_opNorm_of_norm_eq_one (P + Q) hξ)
      calc
        ‖⟪ξ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ≤ √(μ * ν) := hnorm_le
        _ ≤ √(δ * Δ) / (δ + Δ) * (μ + ν) := hbound
        _ ≤ √(δ * Δ) / (δ + Δ) * ‖P + Q‖ :=
            mul_le_mul_of_nonneg_left hsum_op hfac_nn
    exact numericalRadius_convex_bound hP hQ hδ hΔ hw_le hψ_conv hψ_mono hψ_nn hψ0

private lemma norm_sqrt_mul_sqrt_le_of_sep {X Y : H →L[ℂ] H} {δ Δ : ℝ}
    (hX : 0 ≤ X) (hXδ : X ≤ δ • (1 : H →L[ℂ] H)) (hΔY : Δ • (1 : H →L[ℂ] H) ≤ Y)
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    ‖CFC.sqrt X * CFC.sqrt Y‖ ≤ √(δ * Δ) / (δ + Δ) * ‖X + Y‖ := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [Subsingleton.elim (CFC.sqrt X * CFC.sqrt Y) 0, norm_zero]
    positivity
  · set c : ℝ := ‖X + Y‖
    have hY0 : 0 ≤ Y := le_trans (smul_nonneg hΔ.le zero_le_one) hΔY
    have hXY : Y ≤ X + Y := le_add_of_nonneg_left hX
    have hY_norm : Δ ≤ ‖Y‖ := by
      have h1 : ‖Δ • (1 : H →L[ℂ] H)‖ = Δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔ, norm_one, mul_one]
      rw [← h1]
      exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hΔY (smul_nonneg hΔ.le zero_le_one)
    have hc_ge_Y : ‖Y‖ ≤ c := CStarAlgebra.norm_le_norm_of_le_of_nonneg hXY hY0
    have hc_ge_Δ : Δ ≤ c := hY_norm.trans hc_ge_Y
    have hc_pos : 0 < c := hΔ.trans_le hc_ge_Δ
    have hsqrtY_sa : IsSelfAdjoint (CFC.sqrt Y) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Y)
    have hY_sa : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg hY0
    have hconj₁ : CFC.sqrt Y * X * CFC.sqrt Y ≤ δ • Y := by
      have h1 : CFC.sqrt Y * X * CFC.sqrt Y ≤
          CFC.sqrt Y * (δ • (1 : H →L[ℂ] H)) * CFC.sqrt Y := by
        have h := star_left_conjugate_le_conjugate hXδ (CFC.sqrt Y)
        rwa [hsqrtY_sa.star_eq, mul_assoc, mul_assoc] at h
      have h2 : CFC.sqrt Y * (δ • (1 : H →L[ℂ] H)) * CFC.sqrt Y = δ • Y := by
        rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
          CFC.sqrt_mul_sqrt_self Y hY0]
      exact h1.trans_eq h2
    have hXY_le_c : X + Y ≤ c • (1 : H →L[ℂ] H) := by
      have h := (IsSelfAdjoint.of_nonneg (add_nonneg hX hY0)).le_algebraMap_norm_self
      rwa [Algebra.algebraMap_eq_smul_one] at h
    have hX_le_sub : X ≤ c • (1 : H →L[ℂ] H) - Y := le_sub_iff_add_le.mpr hXY_le_c
    have hconj₂ : CFC.sqrt Y * X * CFC.sqrt Y ≤ c • Y - Y ^ 2 := by
      have h1 : CFC.sqrt Y * X * CFC.sqrt Y ≤
          CFC.sqrt Y * (c • (1 : H →L[ℂ] H) - Y) * CFC.sqrt Y := by
        have h := star_left_conjugate_le_conjugate hX_le_sub (CFC.sqrt Y)
        rwa [hsqrtY_sa.star_eq, mul_assoc, mul_assoc] at h
      have h2 : CFC.sqrt Y * (c • (1 : H →L[ℂ] H) - Y) * CFC.sqrt Y = c • Y - Y ^ 2 := by
        have hy_comm : Y * CFC.sqrt Y = CFC.sqrt Y * Y := by
          calc
            Y * CFC.sqrt Y = (CFC.sqrt Y * CFC.sqrt Y) * CFC.sqrt Y := by
                rw [CFC.sqrt_mul_sqrt_self Y hY0]
            _ = CFC.sqrt Y * (CFC.sqrt Y * CFC.sqrt Y) := mul_assoc _ _ _
            _ = CFC.sqrt Y * Y := by rw [CFC.sqrt_mul_sqrt_self Y hY0]
        rw [mul_sub, sub_mul, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
          CFC.sqrt_mul_sqrt_self Y hY0, mul_assoc (CFC.sqrt Y) Y (CFC.sqrt Y), hy_comm,
          ← mul_assoc (CFC.sqrt Y) (CFC.sqrt Y) Y, CFC.sqrt_mul_sqrt_self Y hY0, ← sq]
      exact h1.trans_eq h2
    have hconj_nn : 0 ≤ CFC.sqrt Y * X * CFC.sqrt Y := by
      have h := star_left_conjugate_nonneg hX (CFC.sqrt Y)
      rwa [hsqrtY_sa.star_eq, mul_assoc] at h
    have hspecY : spectrum ℝ Y ⊆ Set.Icc Δ c :=
      (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hY_sa Δ c).mp
        ⟨hΔY, (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hY0 hc_pos.le).mp hc_ge_Y⟩
    have hquad_eq : c • Y - Y ^ 2 = cfc (fun t : ℝ ↦ t * (c - t)) Y := by
      have h1 : c • Y = cfc (fun t : ℝ ↦ c * t) Y := (cfc_const_mul_id c Y).symm
      have h2 : Y ^ 2 = cfc (fun t : ℝ ↦ t ^ 2) Y := (cfc_pow_id (R := ℝ) Y 2).symm
      rw [h1, h2, ← cfc_sub (R := ℝ) (A := H →L[ℂ] H)
        (fun t : ℝ ↦ c * t) (fun t : ℝ ↦ t ^ 2) Y]
      exact cfc_congr fun t _ ↦ by ring
    have hbound_op : CFC.sqrt Y * X * CFC.sqrt Y ≤
        (δ * Δ / (δ + Δ) ^ 2 * c ^ 2) • (1 : H →L[ℂ] H) := by
      have hconst : (δ * Δ / (δ + Δ) ^ 2 * c ^ 2) • (1 : H →L[ℂ] H) =
          cfc (fun _ : ℝ ↦ δ * Δ / (δ + Δ) ^ 2 * c ^ 2) Y := by
        rw [cfc_const _ Y, Algebra.algebraMap_eq_smul_one]
      by_cases hcase : c ≤ δ + Δ
      · have hcfc_le : cfc (fun t : ℝ ↦ t * (c - t)) Y ≤
            (δ * Δ / (δ + Δ) ^ 2 * c ^ 2) • (1 : H →L[ℂ] H) := by
          rw [hconst, cfc_le_iff _ _ Y]
          intro t ht
          have htΔ : Δ ≤ t := (hspecY ht).1
          have ht1 : t * (c - t) ≤ Δ * (c - Δ) := by
            nlinarith [mul_nonneg (sub_nonneg.mpr htΔ) (by linarith : 0 ≤ t + Δ - c)]
          have ht2 : Δ * (c - Δ) ≤ δ * Δ / (δ + Δ) ^ 2 * c ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (δ + Δ) ^ 2)]
            have hpos1 : 0 ≤ Δ * (δ + Δ) - δ * c := by nlinarith
            have hpos2 : 0 ≤ δ + Δ - c := sub_nonneg.mpr hcase
            have hid : (δ * Δ) * c ^ 2 - Δ * (c - Δ) * (δ + Δ) ^ 2 =
                Δ * (Δ * (δ + Δ) - δ * c) * (δ + Δ - c) := by ring
            nlinarith [mul_nonneg (mul_nonneg hΔ.le hpos1) hpos2]
          exact ht1.trans ht2
        exact hconj₂.trans (hquad_eq.trans_le hcfc_le)
      · have hc_gt : δ + Δ < c := lt_of_not_ge hcase
        set θ : ℝ := δ / (c - δ)
        have hcδ_pos : 0 < c - δ := by linarith
        have hθ_pos : 0 < θ := div_pos hδ hcδ_pos
        have hθ_lt : θ < 1 := (div_lt_one hcδ_pos).mpr (by linarith)
        have hconv : CFC.sqrt Y * X * CFC.sqrt Y ≤ (1 - θ) • (δ • Y) + θ • (c • Y - Y ^ 2) := by
          have h1 := smul_le_smul_of_nonneg_left hconj₁ (sub_nonneg.mpr hθ_lt.le)
          have h2 := smul_le_smul_of_nonneg_left hconj₂ hθ_pos.le
          calc
            CFC.sqrt Y * X * CFC.sqrt Y =
                (1 - θ) • (CFC.sqrt Y * X * CFC.sqrt Y) + θ • (CFC.sqrt Y * X * CFC.sqrt Y) := by
                rw [← add_smul, sub_add_cancel, one_smul]
            _ ≤ (1 - θ) • (δ • Y) + θ • (c • Y - Y ^ 2) := add_le_add h1 h2
        have hcfc_eq : (1 - θ) • (δ • Y) + θ • (c • Y - Y ^ 2) =
            cfc (fun t : ℝ ↦ (1 - θ) * δ * t + θ * (t * (c - t))) Y := by
          have h1θ : (1 - θ) • (δ • Y) = cfc (fun t : ℝ ↦ (1 - θ) * (δ * t)) Y := by
            rw [← cfc_const_mul_id δ Y, ← cfc_const_mul (1 - θ) (fun t : ℝ ↦ δ * t) Y]
          have hθ : θ • (c • Y - Y ^ 2) = cfc (fun t : ℝ ↦ θ * (t * (c - t))) Y := by
            rw [hquad_eq, ← cfc_const_mul θ (fun t : ℝ ↦ t * (c - t)) Y]
          have hc1 : ContinuousOn (fun t : ℝ ↦ (1 - θ) * (δ * t)) (spectrum ℝ Y) :=
            (continuous_const.mul (continuous_const.mul continuous_id)).continuousOn
          have hc2 : ContinuousOn (fun t : ℝ ↦ θ * (t * (c - t))) (spectrum ℝ Y) :=
            (continuous_const.mul
              (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
          rw [h1θ, hθ, ← cfc_add (R := ℝ) (A := H →L[ℂ] H)
            (fun t ↦ (1 - θ) * (δ * t)) (fun t ↦ θ * (t * (c - t))) (a := Y) hc1 hc2]
          exact cfc_congr fun t _ ↦ by ring
        have hcfc_le : cfc (fun t : ℝ ↦ (1 - θ) * δ * t + θ * (t * (c - t))) Y ≤
            (δ * Δ / (δ + Δ) ^ 2 * c ^ 2) • (1 : H →L[ℂ] H) := by
          rw [hconst, cfc_le_iff _ _ Y]
          intro t _
          have hquad : (1 - θ) * δ * t + θ * (t * (c - t)) =
              δ * (c - δ) - θ * (t - (c - δ)) ^ 2 := by
            dsimp only [θ]; field_simp [hcδ_pos.ne']; ring
          have hle1 : (1 - θ) * δ * t + θ * (t * (c - t)) ≤ δ * (c - δ) := by
            rw [hquad]; nlinarith [mul_nonneg hθ_pos.le (sq_nonneg (t - (c - δ)))]
          have hle2 : δ * (c - δ) ≤ δ * Δ / (δ + Δ) ^ 2 * c ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (δ + Δ) ^ 2)]
            have hid : (δ * Δ) * c ^ 2 - δ * (c - δ) * (δ + Δ) ^ 2 =
                δ * (c - (δ + Δ)) * (Δ * c - δ * (δ + Δ)) := by ring
            nlinarith [mul_nonneg (mul_nonneg hδ.le (by linarith : 0 ≤ c - (δ + Δ)))
              (by nlinarith : 0 ≤ Δ * c - δ * (δ + Δ))]
          exact hle1.trans hle2
        exact hconv.trans (hcfc_eq.trans_le hcfc_le)
    have hnorm_sq : ‖CFC.sqrt X * CFC.sqrt Y‖ ^ 2 ≤ (√(δ * Δ) / (δ + Δ) * c) ^ 2 := by
      have hstar : star (CFC.sqrt X * CFC.sqrt Y) * (CFC.sqrt X * CFC.sqrt Y) =
          CFC.sqrt Y * X * CFC.sqrt Y := by
        have hsqrtX_sa : IsSelfAdjoint (CFC.sqrt X) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)
        rw [star_mul, hsqrtX_sa.star_eq, hsqrtY_sa.star_eq, mul_assoc, ← mul_assoc (CFC.sqrt X),
          CFC.sqrt_mul_sqrt_self X hX, ← mul_assoc]
      have hrhs_norm : ‖(δ * Δ / (δ + Δ) ^ 2 * c ^ 2) • (1 : H →L[ℂ] H)‖ =
          (√(δ * Δ) / (δ + Δ) * c) ^ 2 := by
        rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt (mul_pos hδ hΔ).le]
      rw [sq, ← CStarRing.norm_star_mul_self, hstar]
      exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hbound_op hconj_nn).trans_eq hrhs_norm
    rw [← Real.sqrt_sq (norm_nonneg (CFC.sqrt X * CFC.sqrt Y)),
      ← Real.sqrt_sq (by positivity : 0 ≤ √(δ * Δ) / (δ + Δ) * c)]
    exact Real.sqrt_le_sqrt hnorm_sq

private lemma isStrictlyPositive_modulus_of_isUnit {T : H →L[ℂ] H} (hT : IsUnit T) :
    IsStrictlyPositive T.modulus := by
  have hsq : T.modulus * T.modulus = star T * T := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      ← ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint]
  have hu : IsUnit (T.modulus * T.modulus) := hsq ▸ hT.star.mul hT
  obtain ⟨u, hu_eq⟩ := hu
  have hcomm : (u⁻¹ : (H →L[ℂ] H)ˣ) * T.modulus = T.modulus * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
    have h1 : T.modulus * (u : H →L[ℂ] H) = (u : H →L[ℂ] H) * T.modulus := by
      rw [hu_eq, mul_assoc]
    calc (u⁻¹ : (H →L[ℂ] H)ˣ) * T.modulus
        = (u⁻¹ : (H →L[ℂ] H)ˣ) * T.modulus * ((u : H →L[ℂ] H) * (u⁻¹ : (H →L[ℂ] H)ˣ)) := by
          simp
      _ = (u⁻¹ : (H →L[ℂ] H)ˣ) * (T.modulus * (u : H →L[ℂ] H)) * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
          simp only [mul_assoc]
      _ = (u⁻¹ : (H →L[ℂ] H)ˣ) * ((u : H →L[ℂ] H) * T.modulus) * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
          rw [h1]
      _ = T.modulus * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
          simp [← mul_assoc]
  have hmod_unit : IsUnit T.modulus := isUnit_iff_exists.mpr ⟨T.modulus * (u⁻¹ : (H →L[ℂ] H)ˣ),
    by rw [← mul_assoc, ← hu_eq, Units.mul_inv],
    by rw [mul_assoc, hcomm, ← mul_assoc, ← hu_eq, Units.mul_inv]⟩
  exact hmod_unit.isStrictlyPositive T.modulus_nonneg

private lemma rpow_modulus_sub_one_comp (T : H →L[ℂ] H) (hT : IsUnit T) (γ : ℝ) :
    T ∘L (T.modulus ^ (γ - 1)) = T.polarFactor ∘L (T.modulus ^ γ) := by
  have hm_unit : IsUnit T.modulus := (isStrictlyPositive_modulus_of_isUnit hT).isUnit
  have h1 : T.modulus ^ (1 + (γ - 1)) = T.modulus * (T.modulus ^ (γ - 1)) := by
    rw [CFC.rpow_add hm_unit, CFC.rpow_one T.modulus T.modulus_nonneg]
  rw [show (1 : ℝ) + (γ - 1) = γ by ring] at h1
  calc
    T ∘L (T.modulus ^ (γ - 1)) =
        (T.polarFactor ∘L T.modulus) ∘L (T.modulus ^ (γ - 1)) := by rw [T.polarFactor_comp_modulus]
    _ = T.polarFactor ∘L (T.modulus * (T.modulus ^ (γ - 1))) := rfl
    _ = T.polarFactor ∘L (T.modulus ^ γ) := by rw [← h1]

private lemma sqrt_rpow_two_mul {P : H →L[ℂ] H} (hP : 0 ≤ P) {t : ℝ} (ht : 0 ≤ t) :
    CFC.sqrt (P ^ (2 * t)) = P ^ t := by
  rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real (CFC.rpow_nonneg : 0 ≤ P ^ (2 * t)),
    cfc_rpow_of_rpow hP (by positivity) (by norm_num)]
  congr 1
  ring

/-- Separated convex polar-power corollary of `thm_Prof1` for invertible `T` with `0 ≤ α, β`.
Generalizes the paper's `1 ≤ α + β` assumption since invertibility renders all real powers of
`T.modulus` well-defined for nonnegative `α, β`. -/
theorem cor_Prof1_polar (T : H →L[ℂ] H) (hT : IsUnit T) {α β δ Δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hsep :
      (IsStrictlyPositive (T.modulus ^ (2 * β)) ∧
        T.modulus ^ (2 * β) ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ (T†).modulus ^ (2 * α)) ∨
      (IsStrictlyPositive ((T†).modulus ^ (2 * α)) ∧
        (T†).modulus ^ (2 * α) ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ T.modulus ^ (2 * β)))
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) (hψ0 : ψ 0 = 0) :
    ψ ((T ∘L (T.modulus ^ (β - 1)) ∘L T ∘L (T.modulus ^ (α - 1))).numericalRadius) ≤
      √(Δ * δ) / (Δ + δ) *
        ‖cfc ψ (T.modulus ^ (2 * β)) + cfc ψ ((T†).modulus ^ (2 * α))‖ := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton, hψ0]
    positivity
  · set M : H →L[ℂ] H := T ∘L (T.modulus ^ (β - 1)) ∘L T ∘L (T.modulus ^ (α - 1))
    set X : H →L[ℂ] H := T.modulus ^ (2 * β)
    set Y : H →L[ℂ] H := (T†).modulus ^ (2 * α)
    have hX : 0 ≤ X := CFC.rpow_nonneg
    have hY : 0 ≤ Y := CFC.rpow_nonneg
    have hsqrtX : CFC.sqrt X = T.modulus ^ β := sqrt_rpow_two_mul T.modulus_nonneg hβ
    have hsqrtY : CFC.sqrt Y = (T†).modulus ^ α := sqrt_rpow_two_mul (T†).modulus_nonneg hα
    have hM_eq : M = T.polarFactor ∘L (T.modulus ^ β) ∘L ((T†).modulus ^ α) ∘L T.polarFactor := by
      calc
        M = (T ∘L (T.modulus ^ (β - 1))) ∘L (T ∘L (T.modulus ^ (α - 1))) := rfl
        _ = (T.polarFactor ∘L (T.modulus ^ β)) ∘L (T.polarFactor ∘L (T.modulus ^ α)) := by
            rw [rpow_modulus_sub_one_comp T hT α, rpow_modulus_sub_one_comp T hT β]
        _ = T.polarFactor ∘L (T.modulus ^ β) ∘L (((T†).modulus ^ α) ∘L T.polarFactor) := by
            rw [← T.polarFactor_comp_rpow_modulus hα]; rfl
    have hnormM : ‖M‖ ≤ ‖CFC.sqrt X * CFC.sqrt Y‖ := by
      rw [hM_eq]
      calc
        ‖T.polarFactor ∘L (T.modulus ^ β) ∘L ((T†).modulus ^ α) ∘L T.polarFactor‖ ≤
            ‖T.polarFactor‖ * ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α) ∘L T.polarFactor‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α) ∘L T.polarFactor‖ :=
            mul_le_mul_of_nonneg_right T.norm_polarFactor_le_one (norm_nonneg _)
        _ = ‖((T.modulus ^ β) ∘L ((T†).modulus ^ α)) ∘L T.polarFactor‖ := by rw [one_mul]; rfl
        _ ≤ ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α)‖ * ‖T.polarFactor‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α)‖ * 1 :=
            mul_le_mul_of_nonneg_left T.norm_polarFactor_le_one (norm_nonneg _)
        _ = ‖CFC.sqrt X * CFC.sqrt Y‖ := by
            rw [mul_one, ← hsqrtX, ← hsqrtY, ContinuousLinearMap.mul_def]
    have hsep_norm : ‖CFC.sqrt X * CFC.sqrt Y‖ ≤ √(Δ * δ) / (Δ + δ) * ‖X + Y‖ := by
      rw [mul_comm Δ δ, add_comm Δ δ]
      rcases hsep with ⟨-, hXδ, hΔY⟩ | ⟨-, hYδ, hΔX⟩
      · exact norm_sqrt_mul_sqrt_le_of_sep hX hXδ hΔY hδ hδΔ
      · have hnorm_star : ‖CFC.sqrt X * CFC.sqrt Y‖ = ‖CFC.sqrt Y * CFC.sqrt X‖ := by
          rw [← norm_star, star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Y)).star_eq,
            (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)).star_eq]
        rw [hnorm_star, add_comm X Y]
        exact norm_sqrt_mul_sqrt_le_of_sep hY hYδ hΔX hδ hδΔ
    have hw_le : M.numericalRadius ≤ √(Δ * δ) / (Δ + δ) * ‖X + Y‖ :=
      (ContinuousLinearMap.numericalRadius_le_opNorm M).trans (hnormM.trans hsep_norm)
    exact numericalRadius_convex_bound hX hY hΔ hδ hw_le hψ_conv hψ_mono hψ_nn hψ0

/-- Separated convex polar-factor corollary of `thm_Prof1` for arbitrary bounded operators `T`
with `0 ≤ α, β` (dropping invertibility by writing `U |T|^β U |T|^α`). -/
theorem cor_Prof1_polarFactor (T : H →L[ℂ] H) {α β δ Δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hsep :
      (IsStrictlyPositive (T.modulus ^ (2 * β)) ∧
        T.modulus ^ (2 * β) ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ (T†).modulus ^ (2 * α)) ∨
      (IsStrictlyPositive ((T†).modulus ^ (2 * α)) ∧
        (T†).modulus ^ (2 * α) ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ T.modulus ^ (2 * β)))
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) (hψ0 : ψ 0 = 0) :
    ψ ((T.polarFactor ∘L (T.modulus ^ β) ∘L T.polarFactor ∘L (T.modulus ^ α)).numericalRadius) ≤
      √(Δ * δ) / (Δ + δ) *
        ‖cfc ψ (T.modulus ^ (2 * β)) + cfc ψ ((T†).modulus ^ (2 * α))‖ := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton, hψ0]
    positivity
  · set M : H →L[ℂ] H :=
      T.polarFactor ∘L (T.modulus ^ β) ∘L T.polarFactor ∘L (T.modulus ^ α)
    set X : H →L[ℂ] H := T.modulus ^ (2 * β)
    set Y : H →L[ℂ] H := (T†).modulus ^ (2 * α)
    have hX : 0 ≤ X := CFC.rpow_nonneg
    have hY : 0 ≤ Y := CFC.rpow_nonneg
    have hsqrtX : CFC.sqrt X = T.modulus ^ β := sqrt_rpow_two_mul T.modulus_nonneg hβ
    have hsqrtY : CFC.sqrt Y = (T†).modulus ^ α := sqrt_rpow_two_mul (T†).modulus_nonneg hα
    have hM_eq :
        M = T.polarFactor ∘L (T.modulus ^ β) ∘L ((T†).modulus ^ α) ∘L T.polarFactor := by
      rw [← T.polarFactor_comp_rpow_modulus hα]
    have hnormM : ‖M‖ ≤ ‖CFC.sqrt X * CFC.sqrt Y‖ := by
      rw [hM_eq]
      calc
        ‖T.polarFactor ∘L (T.modulus ^ β) ∘L ((T†).modulus ^ α) ∘L T.polarFactor‖ ≤
            ‖T.polarFactor‖ * ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α) ∘L T.polarFactor‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α) ∘L T.polarFactor‖ :=
            mul_le_mul_of_nonneg_right T.norm_polarFactor_le_one (norm_nonneg _)
        _ = ‖((T.modulus ^ β) ∘L ((T†).modulus ^ α)) ∘L T.polarFactor‖ := by rw [one_mul]; rfl
        _ ≤ ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α)‖ * ‖T.polarFactor‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α)‖ * 1 :=
            mul_le_mul_of_nonneg_left T.norm_polarFactor_le_one (norm_nonneg _)
        _ = ‖CFC.sqrt X * CFC.sqrt Y‖ := by
            rw [mul_one, ← hsqrtX, ← hsqrtY, ContinuousLinearMap.mul_def]
    have hsep_norm : ‖CFC.sqrt X * CFC.sqrt Y‖ ≤ √(Δ * δ) / (Δ + δ) * ‖X + Y‖ := by
      rw [mul_comm Δ δ, add_comm Δ δ]
      rcases hsep with ⟨-, hXδ, hΔY⟩ | ⟨-, hYδ, hΔX⟩
      · exact norm_sqrt_mul_sqrt_le_of_sep hX hXδ hΔY hδ hδΔ
      · have hnorm_star : ‖CFC.sqrt X * CFC.sqrt Y‖ = ‖CFC.sqrt Y * CFC.sqrt X‖ := by
          rw [← norm_star, star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Y)).star_eq,
            (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)).star_eq]
        rw [hnorm_star, add_comm X Y]
        exact norm_sqrt_mul_sqrt_le_of_sep hY hYδ hΔX hδ hδΔ
    have hw_le : M.numericalRadius ≤ √(Δ * δ) / (Δ + δ) * ‖X + Y‖ :=
      (ContinuousLinearMap.numericalRadius_le_opNorm M).trans (hnormM.trans hsep_norm)
    exact numericalRadius_convex_bound hX hY hΔ hδ hw_le hψ_conv hψ_mono hψ_nn hψ0

private lemma cfc_rpow_modulus_sq_eq {P : H →L[ℂ] H} (hP : 0 ≤ P) {r : ℝ} (hr : 1 ≤ r) :
    cfc (fun t : ℝ ↦ t ^ r) (P ^ 2) = P ^ (2 * r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [show P ^ 2 = P ^ (2 : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast P 2 hP],
    cfc_rpow_of_rpow hP (by norm_num) hr0]

/-- Separated power specialization (`ψ(t) = t ^ r` with `1 ≤ r`) of the four-operator bound. -/
theorem remark_Rahma23_i (A B C D : H →L[ℂ] H) {δ Δ r : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hr : 1 ≤ r)
    (hsep :
      (IsStrictlyPositive ((B ∘L A).modulus ^ 2) ∧
        (B ∘L A).modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ ((D ∘L C)†).modulus ^ 2) ∨
      (IsStrictlyPositive (((D ∘L C)†).modulus ^ 2) ∧
        ((D ∘L C)†).modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ (B ∘L A).modulus ^ 2)) :
    (D ∘L C ∘L B ∘L A).numericalRadius ^ r ≤
      √(Δ * δ) / (Δ + δ) *
        ‖(B ∘L A).modulus ^ (2 * r) + ((D ∘L C)†).modulus ^ (2 * r)‖ := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have h := thm_Prof1 A B C D hδ hδΔ hsep (convexOn_rpow hr)
    (fun a ha b _ hab ↦ Real.rpow_le_rpow ha hab hr0) (fun t ht ↦ Real.rpow_nonneg ht r)
    (Real.zero_rpow (zero_lt_one.trans_le hr).ne')
  rwa [cfc_rpow_modulus_sq_eq (B ∘L A).modulus_nonneg hr,
    cfc_rpow_modulus_sq_eq ((D ∘L C)†).modulus_nonneg hr,
    mul_comm δ Δ, add_comm δ Δ] at h

/-- Two-operator separated power specialization bounding `(S† ∘L T).numericalRadius ^ r`. -/
theorem remark_Rahma23_ii (S T : H →L[ℂ] H) {δ Δ r : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hr : 1 ≤ r)
    (hsep :
      (IsStrictlyPositive (T.modulus ^ 2) ∧
        T.modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ S.modulus ^ 2) ∨
      (IsStrictlyPositive (S.modulus ^ 2) ∧
        S.modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ T.modulus ^ 2)) :
    (S† ∘L T).numericalRadius ^ r ≤
      √(Δ * δ) / (Δ + δ) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ := by
  have h1 : (1 : H →L[ℂ] H) ∘L T = T := rfl
  have h2 : ((1 : H →L[ℂ] H) ∘L S†)† = S := by
    change (S†)† = S; exact ContinuousLinearMap.adjoint_adjoint S
  have h3 : (1 : H →L[ℂ] H) ∘L (S†) ∘L (1 : H →L[ℂ] H) ∘L T = S† ∘L T := rfl
  have hsep' := hsep
  rw [← h1, ← h2] at hsep'
  have h := remark_Rahma23_i T 1 (S†) 1 hδ hδΔ hr hsep'
  rwa [h3, h1, h2] at h

/-- Single-operator separated power specialization bounding `T.numericalRadius ^ r`. -/
theorem remark_Rahma23_iii (T : H →L[ℂ] H) {δ Δ r : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hr : 1 ≤ r)
    (hsep :
      (IsStrictlyPositive (T.modulus ^ 2) ∧
        T.modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ (1 : H →L[ℂ] H)) ∨
      ((1 : H →L[ℂ] H) ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ T.modulus ^ 2)) :
    T.numericalRadius ^ r ≤ √(Δ * δ) / (Δ + δ) * ‖T.modulus ^ (2 * r) + (1 : H →L[ℂ] H)‖ := by
  have h1 : (1 : H →L[ℂ] H) ∘L T = T := rfl
  have h2 : (((1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H))†).modulus = 1 := by
    have hid1 : (1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H) = 1 := rfl
    rw [hid1, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.modulus_one]
  have h3 : (1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H) ∘L T = T := rfl
  have hsep' :
      (IsStrictlyPositive (((1 : H →L[ℂ] H) ∘L T).modulus ^ 2) ∧
        ((1 : H →L[ℂ] H) ∘L T).modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ (((1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H))†).modulus ^ 2) ∨
      (IsStrictlyPositive ((((1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H))†).modulus ^ 2) ∧
        (((1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H))†).modulus ^ 2 ≤ δ • (1 : H →L[ℂ] H) ∧
        Δ • (1 : H →L[ℂ] H) ≤ ((1 : H →L[ℂ] H) ∘L T).modulus ^ 2) := by
    rw [h1, h2, one_pow]
    rcases hsep with h | h
    · exact Or.inl h
    · exact Or.inr ⟨isStrictlyPositive_one, h⟩
  have h := remark_Rahma23_i T 1 1 1 hδ hδΔ hr hsep'
  rwa [h3, h1, h2, CFC.one_rpow] at h

end SeparatedOperatorBounds

/-! ### Explicit `2 × 2` Numerical Example -/

section Example215

private noncomputable def exampleSMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (3 / 2 : ℂ) else (1 / 2 : ℂ)

private noncomputable def exampleTMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℂ) else 0

/-- `2 × 2` test operator `S = [[3/2, 1/2], [1/2, 3/2]]` on `EuclideanSpace ℂ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleS :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) exampleSMat

/-- `2 × 2` test operator `T = (1/2) I` on `EuclideanSpace ℂ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleT :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) exampleTMat

/-- Coordinate action of `exampleS` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exampleS_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    exampleS x i =
      if i = 0 then (3 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1
      else (1 / 2 : ℂ) * x 0 + (3 / 2 : ℂ) * x 1 := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) exampleSMat x i = _
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [exampleSMat]

/-- Scalar-identity characterization of `exampleT`. -/
theorem exampleT_eq :
    exampleT = (1 / 2 : ℝ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  ext x i
  change Matrix.toEuclideanCLM (𝕜 := ℂ) exampleTMat x i =
    ((1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) x i
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, ← Complex.coe_smul, smul_apply]
  fin_cases i <;> simp [exampleTMat]

private lemma finTwo_coord_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma finTwo_inner_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [inner, mul_comm]

private lemma finTwo_opNorm_selfAdjoint_le
    {A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} {c : ℝ}
    (hc : 0 ≤ c) (hsa : IsSelfAdjoint A)
    (hle : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 → |RCLike.re ⟪x, A x⟫_ℂ| ≤ c) :
    ‖A‖ ≤ c := by
  rw [← hsa.numericalRadius_eq_opNorm, ContinuousLinearMap.numericalRadius_le_iff hc]
  intro x hx
  have hsym : A.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have him : (⟪x, A x⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪x, A x⟫_ℂ = ⟪x, A x⟫_ℂ := by
      rw [inner_conj_symm]
      exact hsym x x
    have him' := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him'
    linarith
  have hnorm : ‖⟪x, A x⟫_ℂ‖ = |RCLike.re ⟪x, A x⟫_ℂ| := by
    have hre : ⟪x, A x⟫_ℂ = ((⟪x, A x⟫_ℂ).re : ℂ) := Complex.ext rfl him
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    rfl
  rw [hnorm]
  exact hle x hx

/-- Concrete `2 × 2` verification of the separated product inequality with `S = [[3/2, 1/2],
[1/2, 3/2]]`, `T = (1/2) I`, `r = 2`, `δ = 3/10`, `Δ = 4/10`: `w(S† ∘L T) ^ 2 = 1 ≤ 257 √3 / 56 =
√(Δ δ) / (Δ + δ) * ‖|S| ^ 4 + |T| ^ 4‖`. -/
theorem example_2_15 :
    (exampleS† ∘L exampleT).numericalRadius ^ (2 : ℝ) = 1 ∧
      ‖exampleT.modulus ^ (4 : ℝ) + exampleS.modulus ^ (4 : ℝ)‖ = 257 / 16 ∧
      √((4 / 10 : ℝ) * (3 / 10 : ℝ)) / ((4 / 10 : ℝ) + (3 / 10 : ℝ)) *
          ‖exampleT.modulus ^ (4 : ℝ) + exampleS.modulus ^ (4 : ℝ)‖ =
        257 * √3 / 56 ∧
      (exampleS† ∘L exampleT).numericalRadius ^ (2 : ℝ) ≤
        √((4 / 10 : ℝ) * (3 / 10 : ℝ)) / ((4 / 10 : ℝ) + (3 / 10 : ℝ)) *
          ‖exampleT.modulus ^ (4 : ℝ) + exampleS.modulus ^ (4 : ℝ)‖ := by
  have hSmat_adj : exampleSMat.conjTranspose = exampleSMat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exampleSMat]
  have hS_adj : exampleS† = exampleS := by
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) exampleSMat)† =
      Matrix.toEuclideanCLM (𝕜 := ℂ) exampleSMat
    rw [Matrix.adjoint_toEuclideanCLM, hSmat_adj]
  have hT_eq : exampleT = (1 / 2 : ℝ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    ext x i
    change Matrix.toEuclideanCLM (𝕜 := ℂ) exampleTMat x i =
      ((1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) x i
    rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, ← Complex.coe_smul, smul_apply]
    fin_cases i <;> simp [exampleTMat]
  have hS_sa : IsSelfAdjoint exampleS := ContinuousLinearMap.isSelfAdjoint_iff'.mpr hS_adj
  have hSx0 : ∀ x : EuclideanSpace ℂ (Fin 2),
      exampleS x 0 = (3 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1 :=
    fun x ↦ by
      change Matrix.toEuclideanCLM (𝕜 := ℂ) exampleSMat x 0 = _
      rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; simp [exampleSMat]
  have hSx1 : ∀ x : EuclideanSpace ℂ (Fin 2),
      exampleS x 1 = (1 / 2 : ℂ) * x 0 + (3 / 2 : ℂ) * x 1 :=
    fun x ↦ by
      change Matrix.toEuclideanCLM (𝕜 := ℂ) exampleSMat x 1 = _
      rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; simp [exampleSMat]
  have hS_quad : ∀ x : EuclideanSpace ℂ (Fin 2),
      RCLike.re ⟪x, exampleS x⟫_ℂ = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + (1 / 2 : ℝ) * ‖x 0 + x 1‖ ^ 2 :=
    fun x ↦ by
      rw [finTwo_inner_eq, hSx0 x, hSx1 x]
      simp only [RCLike.re_to_complex, map_add, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im]
      norm_num; ring
  have hS_pos : 0 ≤ exampleS := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
    refine ⟨hS_sa.isSymmetric, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    change 0 ≤ RCLike.re ⟪exampleS x, x⟫_ℂ
    rw [inner_re_symm, hS_quad x]; positivity
  have hS_mod : exampleS.modulus = exampleS :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hS_pos).modulus_eq
  have hT_mod : exampleT.modulus = (1 / 2 : ℝ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    have hT_pos : 0 ≤ exampleT := by rw [hT_eq]; exact smul_nonneg (by norm_num) zero_le_one
    rw [(ContinuousLinearMap.nonneg_iff_isPositive.mp hT_pos).modulus_eq, hT_eq]
  have hST_sa : IsSelfAdjoint (exampleS† ∘L exampleT) := by
    rw [hS_adj, hT_eq, ContinuousLinearMap.comp_smul, show exampleS ∘L 1 = exampleS from rfl]
    exact IsSelfAdjoint.smul (by simp : IsSelfAdjoint (1 / 2 : ℝ)) hS_sa
  set u : EuclideanSpace ℂ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm ![(1 / √2 : ℂ), (1 / √2 : ℂ)]
  have hu0 : u 0 = (1 / √2 : ℂ) := rfl
  have hu1 : u 1 = (1 / √2 : ℂ) := rfl
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [finTwo_coord_sq, hu0, hu1]
      simp only [one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg u]
  have hSu : exampleS u = (2 : ℂ) • u := by
    ext i
    fin_cases i
    · change exampleS u 0 = ((2 : ℂ) • u) 0
      rw [hSx0 u, hu0, hu1, PiLp.smul_apply, smul_eq_mul, hu0]; ring
    · change exampleS u 1 = ((2 : ℂ) • u) 1
      rw [hSx1 u, hu0, hu1, PiLp.smul_apply, smul_eq_mul, hu1]; ring
  have hS_norm : ‖exampleS‖ = 2 := by
    apply le_antisymm
    · refine finTwo_opNorm_selfAdjoint_le (by norm_num) hS_sa fun x hx ↦ ?_
      have hpar : ‖x 0 + x 1‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
        have h := sq_nonneg ‖x 0 - x 1‖
        have hid2 : ‖x 0 + x 1‖ ^ 2 + ‖x 0 - x 1‖ ^ 2 = 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
          ring
        linarith
      have h1 : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by rw [← finTwo_coord_sq, hx, one_pow]
      rw [hS_quad x, abs_of_nonneg (by positivity)]
      linarith
    · have h2 : ‖exampleS u‖ = 2 := by rw [hSu, norm_smul, Complex.norm_ofNat, hu_norm, mul_one]
      calc
        (2 : ℝ) = ‖exampleS u‖ := h2.symm
        _ ≤ ‖exampleS‖ * ‖u‖ := exampleS.le_opNorm u
        _ = ‖exampleS‖ := by rw [hu_norm, mul_one]
  have hw_sq : (exampleS† ∘L exampleT).numericalRadius ^ (2 : ℝ) = 1 := by
    have hw : (exampleS† ∘L exampleT).numericalRadius = 1 := by
      rw [hST_sa.numericalRadius_eq_opNorm, hS_adj, hT_eq, ContinuousLinearMap.comp_smul,
        show exampleS ∘L 1 = exampleS from rfl, norm_smul, hS_norm, Real.norm_eq_abs]
      norm_num
    rw [hw, Real.one_rpow]
  have hS4 : exampleS.modulus ^ (4 : ℝ) = exampleS ^ 4 := by
    rw [hS_mod, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast exampleS 4 hS_pos]
  have hT4 : exampleT.modulus ^ (4 : ℝ) =
      (1 / 16 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [hT_mod, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      CFC.rpow_natCast _ 4 (smul_nonneg (by norm_num) zero_le_one), smul_pow, one_pow]
    norm_num
  have hnorm_sum : ‖exampleT.modulus ^ (4 : ℝ) + exampleS.modulus ^ (4 : ℝ)‖ = 257 / 16 := by
    have hS4u : (exampleS ^ 4) u = (16 : ℂ) • u := by
      have hpow : ∀ n : ℕ, (exampleS ^ n) u = ((2 : ℂ) ^ n) • u := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hSu, smul_smul]; ring_nf
      simpa [show (2 : ℂ) ^ 4 = 16 by norm_num] using hpow 4
    have hS4_norm : ‖exampleS ^ 4‖ = 16 := by
      apply le_antisymm
      · exact (norm_pow_le' exampleS (by decide)).trans (by rw [hS_norm]; norm_num)
      · calc
          (16 : ℝ) = ‖(16 : ℂ) • u‖ := by rw [norm_smul, Complex.norm_ofNat, hu_norm, mul_one]
          _ = ‖(exampleS ^ 4) u‖ := by rw [hS4u]
          _ ≤ ‖exampleS ^ 4‖ * ‖u‖ := (exampleS ^ 4).le_opNorm u
          _ = ‖exampleS ^ 4‖ := by rw [hu_norm, mul_one]
    rw [hT4, hS4]
    apply le_antisymm
    · calc
        ‖(1 / 16 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            exampleS ^ 4‖ ≤
            ‖(1 / 16 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ +
              ‖exampleS ^ 4‖ := norm_add_le _ _
        _ = 257 / 16 := by
            rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
              hS4_norm]
            norm_num
    · have happly : ((1 / 16 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)) + exampleS ^ 4) u = ((257 / 16 : ℝ) : ℂ) • u := by
        rw [add_apply, ← Complex.coe_smul, smul_apply]
        have hone : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) u = u := rfl
        rw [hone, hS4u, ← add_smul]; norm_num
      calc
        (257 / 16 : ℝ) = ‖((257 / 16 : ℝ) : ℂ) • u‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
            hu_norm, mul_one]
        _ = ‖((1 / 16 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            exampleS ^ 4) u‖ := by rw [happly]
        _ ≤ ‖(1 / 16 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            exampleS ^ 4‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
        _ = ‖(1 / 16 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            exampleS ^ 4‖ := by rw [hu_norm, mul_one]
  have hsqrt_calc : √((4 / 10 : ℝ) * (3 / 10 : ℝ)) / ((4 / 10 : ℝ) + (3 / 10 : ℝ)) *
      (257 / 16) = 257 * √3 / 56 := by
    rw [show (4 / 10 : ℝ) * (3 / 10 : ℝ) = (2 / 10 : ℝ) ^ 2 * 3 by norm_num,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  have hle : (1 : ℝ) ≤ 257 * √3 / 56 := by
    have h3 : (1 : ℝ) ≤ √3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  exact ⟨hw_sq, hnorm_sum, by rw [hnorm_sum]; exact hsqrt_calc,
    by rw [hw_sq, hnorm_sum, hsqrt_calc]; exact hle⟩

end Example215

end Papers.arxiv_2307_11135
