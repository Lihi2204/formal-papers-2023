module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Mandal, Bibhas Adhikari, "A
   characterization of orthogonal permutative matrices of order 4", arXiv:2303.06467v1,
   https://arxiv.org/abs/2303.06467v1, DOI: https://doi.org/10.1016/j.laa.2022.08.032. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06467.ComplexClassification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Real, Trigonometric, and Rational Characterizations of Order-4 OPMs

Real radical, trigonometric, and rational parametric characterizations of orthogonal permutative
matrices (OPMs) of order `4` for Mandal and Adhikari, *A characterization of orthogonal
permutative matrices of order 4* (`arXiv:2303.06467`), proved under standard Lean axioms.

## Main declarations

- General template OPM equivalences over `[CommRing R] [NoZeroDivisors R] [CharZero R]`:
  `isOrthogonalPermutative_opmMatMPlus_iff`, `isOrthogonalPermutative_opmMatMMinus_iff`,
  `isOrthogonalPermutative_opmMatNPlus_iff`, `isOrthogonalPermutative_opmMatNMinus_iff`, and their
  `(1 ⊕ 𝒫_3)`-left-multiplied and `P_{(23)}`-, `P_{(24)}`-conjugated forms.
- Real OPM characterization (`\label{cor:real gp}`):
  `real_curve_plus_iff`, `real_curve_minus_iff`, all 12 real parametric template OPM equivalences
  `isOrthogonalPermutative_mul_*_real_iff`, explicit radical set characterizations
  `opmFourX_real_eq`, `opmFourY_real_eq`, `opmFourZ_real_eq`, and full order-`4` real OPM
  characterization `isOrthogonalPermutative_real_iff`.
- Trigonometric parametrizations (`\label{coin:x1}`, `\label{coin:y1}`, `\label{coin:z1}`):
  `real_curve_plus_iff_trig`, `real_curve_minus_iff_trig`, `real_curve_trig_iff`,
  `opmFourX₁Trig_eq_opmFourX₁`, `opmFourY₁Trig_eq_opmFourY₁`, `opmFourZ₁Trig_eq_opmFourZ₁`.
- Rational OPM characterization (`\label{cor:rational gp}` — erratum disproof and sharp repairs):
  `corRationalLiteralSet`, `corRationalLiteralSet_subset_opmFour`,
  `counterexample_cor_rational_opm_pole`, `rat_curve_plus_iff`, `rat_curve_minus_iff`,
  `rat_curve_plus_iff_pm`, `rat_curve_minus_iff_pm`, all 12 rational parametric template OPM
  equivalences `isOrthogonalPermutative_mul_*_rat_iff`, repaired set characterizations
  `mem_opmFourX_rat_iff`, `mem_opmFourY_rat_iff`, `mem_opmFourZ_rat_iff`, and full order-`4`
  rational OPM characterization `isOrthogonalPermutative_rat_iff`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
- Corollary (`\label{cor:real gp}`, lines 506–515).
- Trigonometric parametrizations (`\label{coin:x1}`, `\label{coin:y1}`, `\label{coin:z1}`,
  lines 517–521).
- Corollary (`\label{cor:rational gp}`, lines 524–542).

## Formalization notes

In `arXiv:2303.06467v1`, Corollary 2.7 (`\label{cor:rational gp}`, lines 530–532) writes
`x = (r^2 - 1) / (2 (r^2 + 1))` without the `±` sign (or the stereographic pole `x = 1/2`), which
misses the rational points with `x = 1/2` (such as `(x, z) = (1/2, -1/2)` on `x^2 + z^2 + z = 0`,
corresponding to `X - 2 Y = 0` in line 527). Theorem `counterexample_cor_rational_opm_pole`
exhibits the genuine rational OPM `opmMatMMinus (1/2) (-1/2) ∈ opmFourX₂ ℚ ⊆ opmFourX ℚ` lying
outside `corRationalLiteralSet`, and `rat_curve_plus_iff` / `rat_curve_minus_iff` (as well as
`rat_curve_plus_iff_pm` / `rat_curve_minus_iff_pm`) establish the sharp `↔` characterizations.
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Parametric template OPM equivalences over characteristic-zero domains -/

section ParametricTemplateEquivalences

section Permutativity

variable {R : Type*} [Ring R]

private lemma isPermutative_opmMatMPlus (x z : R) : (opmMatMPlus x z).IsPermutative := by
  rw [isPermutative_iff_row_zero]
  intro i
  fin_cases i
  · exact ⟨1, fun j ↦ by fin_cases j <;> simp [opmMatMPlus_eq]⟩
  · exact ⟨permFour12_34, fun j ↦ by fin_cases j <;> simp [opmMatMPlus_eq]⟩
  · exact ⟨permFour1324, fun j ↦ by fin_cases j <;> simp [opmMatMPlus_eq]⟩
  · exact ⟨permFour1423, fun j ↦ by fin_cases j <;> simp [opmMatMPlus_eq]⟩

private lemma isPermutative_opmMatMMinus (x z : R) : (opmMatMMinus x z).IsPermutative := by
  rw [isPermutative_iff_row_zero]
  intro i
  fin_cases i
  · exact ⟨1, fun j ↦ by fin_cases j <;> simp [opmMatMMinus_eq]⟩
  · exact ⟨permFour12_34, fun j ↦ by fin_cases j <;> simp [opmMatMMinus_eq]⟩
  · exact ⟨permFour1324, fun j ↦ by fin_cases j <;> simp [opmMatMMinus_eq]⟩
  · exact ⟨permFour1423, fun j ↦ by fin_cases j <;> simp [opmMatMMinus_eq]⟩

private lemma isPermutative_opmMatNPlus (x z : R) : (opmMatNPlus x z).IsPermutative := by
  rw [isPermutative_iff_row_zero]
  intro i
  fin_cases i
  · exact ⟨1, fun j ↦ by fin_cases j <;> simp [opmMatNPlus_eq]⟩
  · exact ⟨permFour12_34, fun j ↦ by fin_cases j <;> simp [opmMatNPlus_eq]⟩
  · exact ⟨permFour1324, fun j ↦ by fin_cases j <;> simp [opmMatNPlus_eq]⟩
  · exact ⟨permFour1423, fun j ↦ by fin_cases j <;> simp [opmMatNPlus_eq]⟩

private lemma isPermutative_opmMatNMinus (x z : R) : (opmMatNMinus x z).IsPermutative := by
  rw [isPermutative_iff_row_zero]
  intro i
  fin_cases i
  · exact ⟨1, fun j ↦ by fin_cases j <;> simp [opmMatNMinus_eq]⟩
  · exact ⟨permFour12_34, fun j ↦ by fin_cases j <;> simp [opmMatNMinus_eq]⟩
  · exact ⟨permFour1324, fun j ↦ by fin_cases j <;> simp [opmMatNMinus_eq]⟩
  · exact ⟨permFour1423, fun j ↦ by fin_cases j <;> simp [opmMatNMinus_eq]⟩

end Permutativity

section PermInvariance

variable {R : Type*} [CommRing R]

private lemma isOrthogonalPermutative_permMatrix_mul_iff (σ : Equiv.Perm (Fin 4))
    (A : Matrix (Fin 4) (Fin 4) R) :
    (σ.permMatrix R * A).IsOrthogonalPermutative ↔ A.IsOrthogonalPermutative := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.permMatrix_mul σ⟩
  have h' := h.permMatrix_mul σ⁻¹
  have heq : σ⁻¹.permMatrix R * (σ.permMatrix R * A) = A := by
    ext i j
    rw [permMatrix_mul_apply, permMatrix_mul_apply, Equiv.Perm.inv_def, σ.apply_symm_apply]
  rwa [heq] at h'

private lemma isOrthogonalPermutative_mul_permMatrix_iff (σ : Equiv.Perm (Fin 4))
    (A : Matrix (Fin 4) (Fin 4) R) :
    (A * σ.permMatrix R).IsOrthogonalPermutative ↔ A.IsOrthogonalPermutative := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_permMatrix σ⟩
  have h' := h.mul_permMatrix σ⁻¹
  have heq : A * σ.permMatrix R * σ⁻¹.permMatrix R = A := by
    ext i j
    rw [mul_permMatrix_apply, mul_permMatrix_apply, Equiv.Perm.inv_def, Equiv.symm_symm,
      σ.symm_apply_apply]
  rwa [heq] at h'

/-- Left multiplication by `P ∈ 1 ⊕ 𝒫_3` preserves and reflects `IsOrthogonalPermutative`. -/
theorem isOrthogonalPermutative_onePlusPermThree_mul_iff {P A : Matrix (Fin 4) (Fin 4) R}
    (hP : P ∈ onePlusPermThree R) :
    (P * A).IsOrthogonalPermutative ↔ A.IsOrthogonalPermutative := by
  obtain ⟨σ, _, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  exact isOrthogonalPermutative_permMatrix_mul_iff σ A

/-- Conjugation by `σ.permMatrix R` and left multiplication by `P ∈ 1 ⊕ 𝒫_3` preserve and reflect
`IsOrthogonalPermutative`. -/
theorem isOrthogonalPermutative_onePlusPermThree_mul_conj_iff {P B : Matrix (Fin 4) (Fin 4) R}
    (hP : P ∈ onePlusPermThree R) (σ : Equiv.Perm (Fin 4)) :
    (P * (σ.permMatrix R * B * σ.permMatrix R)).IsOrthogonalPermutative ↔
      B.IsOrthogonalPermutative := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP,
    isOrthogonalPermutative_mul_permMatrix_iff, isOrthogonalPermutative_permMatrix_mul_iff]

end PermInvariance

section BaseBlocks

variable {R : Type*} [CommRing R]

private lemma isOrthogonalPermutative_opmMatMPlus_of_curve {x z : R}
    (hxz : x ^ 2 + z ^ 2 - z = 0) : (opmMatMPlus x z).IsOrthogonalPermutative := by
  rw [isOrthogonalPermutative_iff]
  refine ⟨(mem_orthogonalGroup_iff (Fin 4) R).mpr ?_, isPermutative_opmMatMPlus x z⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [opmMatMPlus_eq, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
      cons_val_zero, cons_val_one, cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      one_apply_eq, one_apply_ne]
  all_goals first | ring1 | linear_combination 2 * hxz | linear_combination -2 * hxz

private lemma isOrthogonalPermutative_opmMatMMinus_of_curve {x z : R}
    (hxz : x ^ 2 + z ^ 2 + z = 0) : (opmMatMMinus x z).IsOrthogonalPermutative := by
  rw [isOrthogonalPermutative_iff]
  refine ⟨(mem_orthogonalGroup_iff (Fin 4) R).mpr ?_, isPermutative_opmMatMMinus x z⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [opmMatMMinus_eq, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
      cons_val_zero, cons_val_one, cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      one_apply_eq, one_apply_ne]
  all_goals first | ring1 | linear_combination 2 * hxz | linear_combination -2 * hxz

private lemma isOrthogonalPermutative_opmMatNPlus_of_curve {x z : R}
    (hxz : x ^ 2 + z ^ 2 - x = 0) : (opmMatNPlus x z).IsOrthogonalPermutative := by
  rw [isOrthogonalPermutative_iff]
  refine ⟨(mem_orthogonalGroup_iff (Fin 4) R).mpr ?_, isPermutative_opmMatNPlus x z⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [opmMatNPlus_eq, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
      cons_val_zero, cons_val_one, cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      one_apply_eq, one_apply_ne]
  all_goals first | ring1 | linear_combination 2 * hxz | linear_combination -2 * hxz

private lemma isOrthogonalPermutative_opmMatNMinus_of_curve {x z : R}
    (hxz : x ^ 2 + z ^ 2 + x = 0) : (opmMatNMinus x z).IsOrthogonalPermutative := by
  rw [isOrthogonalPermutative_iff]
  refine ⟨(mem_orthogonalGroup_iff (Fin 4) R).mpr ?_, isPermutative_opmMatNMinus x z⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [opmMatNMinus_eq, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
      cons_val_zero, cons_val_one, cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      one_apply_eq, one_apply_ne]
  all_goals first | ring1 | linear_combination 2 * hxz | linear_combination -2 * hxz

end BaseBlocks

section CharZeroDomain

variable {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]

/-- Over a characteristic-zero domain, `opmMatMPlus x z` is an OPM iff `x^2 + z^2 - z = 0`. -/
theorem isOrthogonalPermutative_opmMatMPlus_iff (x z : R) :
    (opmMatMPlus x z).IsOrthogonalPermutative ↔ x ^ 2 + z ^ 2 - z = 0 := by
  refine ⟨fun h ↦ ?_, isOrthogonalPermutative_opmMatMPlus_of_curve⟩
  have h00 :=
    congrArg (fun M ↦ M 0 0) ((mem_orthogonalGroup_iff (Fin 4) R).mp h.mem_orthogonalGroup)
  simp only [opmMatMPlus_eq, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
    cons_val_zero, cons_val_one, cons_val, one_apply_eq] at h00
  have h2 : (2 : R) * (x ^ 2 + z ^ 2 - z) = 0 := by linear_combination h00
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Over a characteristic-zero domain, `opmMatMMinus x z` is an OPM iff `x^2 + z^2 + z = 0`. -/
theorem isOrthogonalPermutative_opmMatMMinus_iff (x z : R) :
    (opmMatMMinus x z).IsOrthogonalPermutative ↔ x ^ 2 + z ^ 2 + z = 0 := by
  refine ⟨fun h ↦ ?_, isOrthogonalPermutative_opmMatMMinus_of_curve⟩
  have h00 :=
    congrArg (fun M ↦ M 0 0) ((mem_orthogonalGroup_iff (Fin 4) R).mp h.mem_orthogonalGroup)
  simp only [opmMatMMinus_eq, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
    cons_val_zero, cons_val_one, cons_val, one_apply_eq] at h00
  have h2 : (2 : R) * (x ^ 2 + z ^ 2 + z) = 0 := by linear_combination h00
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Over a characteristic-zero domain, `opmMatNPlus z x` is an OPM iff `x^2 + z^2 - z = 0`. -/
theorem isOrthogonalPermutative_opmMatNPlus_iff (x z : R) :
    (opmMatNPlus z x).IsOrthogonalPermutative ↔ x ^ 2 + z ^ 2 - z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isOrthogonalPermutative_opmMatNPlus_of_curve (by linear_combination h)⟩
  have h00 :=
    congrArg (fun M ↦ M 0 0) ((mem_orthogonalGroup_iff (Fin 4) R).mp h.mem_orthogonalGroup)
  simp only [opmMatNPlus_eq, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
    cons_val_zero, cons_val_one, cons_val, one_apply_eq] at h00
  have h2 : (2 : R) * (x ^ 2 + z ^ 2 - z) = 0 := by linear_combination h00
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Over a characteristic-zero domain, `opmMatNMinus z x` is an OPM iff `x^2 + z^2 + z = 0`. -/
theorem isOrthogonalPermutative_opmMatNMinus_iff (x z : R) :
    (opmMatNMinus z x).IsOrthogonalPermutative ↔ x ^ 2 + z ^ 2 + z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isOrthogonalPermutative_opmMatNMinus_of_curve (by linear_combination h)⟩
  have h00 :=
    congrArg (fun M ↦ M 0 0) ((mem_orthogonalGroup_iff (Fin 4) R).mp h.mem_orthogonalGroup)
  simp only [opmMatNMinus_eq, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
    cons_val_zero, cons_val_one, cons_val, one_apply_eq] at h00
  have h2 : (2 : R) * (x ^ 2 + z ^ 2 + z) = 0 := by linear_combination h00
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end CharZeroDomain

end ParametricTemplateEquivalences

/-! ### 2. Characterization of real OPMs (Corollary 2.5, `\label{cor:real gp}`) -/

section RealCharacterization

/-- Real radical characterization of the circle `x^2 + z^2 - z = 0` (`s = +`). -/
theorem real_curve_plus_iff (x z : ℝ) :
    x ^ 2 + z ^ 2 - z = 0 ↔
      z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z))) := by
  constructor
  · intro h
    have hz0 : 0 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg z]
    have hz1 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (z - 1)]
    have hnonneg : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1)
    have hxsq : x ^ 2 = (Real.sqrt (z * (1 - z))) ^ 2 := by
      rw [Real.sq_sqrt hnonneg]
      linear_combination h
    exact ⟨⟨hz0, hz1⟩, sq_eq_sq_iff_eq_or_eq_neg.mp hxsq⟩
  · rintro ⟨⟨hz0, hz1⟩, rfl | rfl⟩
    · have hsq := Real.sq_sqrt (mul_nonneg hz0 (sub_nonneg.mpr hz1))
      linear_combination hsq
    · have hsq := Real.sq_sqrt (mul_nonneg hz0 (sub_nonneg.mpr hz1))
      linear_combination hsq

/-- Real radical characterization of the circle `x^2 + z^2 + z = 0` (`s = -`). -/
theorem real_curve_minus_iff (x z : ℝ) :
    x ^ 2 + z ^ 2 + z = 0 ↔
      z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z))) := by
  have heq : x ^ 2 + z ^ 2 + z = x ^ 2 + (-z) ^ 2 - (-z) := by ring
  have hrad : (-z) * (1 - -z) = -z * (1 + z) := by ring
  have hicc : -z ∈ Set.Icc (0 : ℝ) 1 ↔ z ∈ Set.Icc (-1 : ℝ) 0 := by
    simp only [Set.mem_Icc]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq, real_curve_plus_iff, hicc, hrad]

/-- Real OPM characterization for `P * opmMatMPlus x z`. -/
theorem isOrthogonalPermutative_mul_opmMatMPlus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * opmMatMPlus x z).IsOrthogonalPermutative ↔
      z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP, isOrthogonalPermutative_opmMatMPlus_iff,
    real_curve_plus_iff]

/-- Real OPM characterization for `P * opmMatNPlus z x`. -/
theorem isOrthogonalPermutative_mul_opmMatNPlus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * opmMatNPlus z x).IsOrthogonalPermutative ↔
      z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP, isOrthogonalPermutative_opmMatNPlus_iff,
    real_curve_plus_iff]

/-- Real OPM characterization for `P * opmMatMMinus x z`. -/
theorem isOrthogonalPermutative_mul_opmMatMMinus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * opmMatMMinus x z).IsOrthogonalPermutative ↔
      z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP, isOrthogonalPermutative_opmMatMMinus_iff,
    real_curve_minus_iff]

/-- Real OPM characterization for `P * opmMatNMinus z x`. -/
theorem isOrthogonalPermutative_mul_opmMatNMinus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * opmMatNMinus z x).IsOrthogonalPermutative ↔
      z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP, isOrthogonalPermutative_opmMatNMinus_iff,
    real_curve_minus_iff]

/-- Real OPM characterization for `P * (P_{(23)} M^+_{x,z} P_{(23)})`. -/
theorem isOrthogonalPermutative_mul_conj23_opmMatMPlus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * (permFour23.permMatrix ℝ * opmMatMPlus x z *
      permFour23.permMatrix ℝ)).IsOrthogonalPermutative ↔
      z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour23,
    isOrthogonalPermutative_opmMatMPlus_iff, real_curve_plus_iff]

/-- Real OPM characterization for `P * (P_{(23)} N^+_{z,x} P_{(23)})`. -/
theorem isOrthogonalPermutative_mul_conj23_opmMatNPlus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * (permFour23.permMatrix ℝ * opmMatNPlus z x *
      permFour23.permMatrix ℝ)).IsOrthogonalPermutative ↔
      z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour23,
    isOrthogonalPermutative_opmMatNPlus_iff, real_curve_plus_iff]

/-- Real OPM characterization for `P * (P_{(23)} M^-_{x,z} P_{(23)})`. -/
theorem isOrthogonalPermutative_mul_conj23_opmMatMMinus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * (permFour23.permMatrix ℝ * opmMatMMinus x z *
      permFour23.permMatrix ℝ)).IsOrthogonalPermutative ↔
      z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour23,
    isOrthogonalPermutative_opmMatMMinus_iff, real_curve_minus_iff]

/-- Real OPM characterization for `P * (P_{(23)} N^-_{z,x} P_{(23)})`. -/
theorem isOrthogonalPermutative_mul_conj23_opmMatNMinus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * (permFour23.permMatrix ℝ * opmMatNMinus z x *
      permFour23.permMatrix ℝ)).IsOrthogonalPermutative ↔
      z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour23,
    isOrthogonalPermutative_opmMatNMinus_iff, real_curve_minus_iff]

/-- Real OPM characterization for `P * (P_{(24)} M^+_{x,z} P_{(24)})`. -/
theorem isOrthogonalPermutative_mul_conj24_opmMatMPlus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * (permFour24.permMatrix ℝ * opmMatMPlus x z *
      permFour24.permMatrix ℝ)).IsOrthogonalPermutative ↔
      z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour24,
    isOrthogonalPermutative_opmMatMPlus_iff, real_curve_plus_iff]

/-- Real OPM characterization for `P * (P_{(24)} N^+_{z,x} P_{(24)})`. -/
theorem isOrthogonalPermutative_mul_conj24_opmMatNPlus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * (permFour24.permMatrix ℝ * opmMatNPlus z x *
      permFour24.permMatrix ℝ)).IsOrthogonalPermutative ↔
      z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour24,
    isOrthogonalPermutative_opmMatNPlus_iff, real_curve_plus_iff]

/-- Real OPM characterization for `P * (P_{(24)} M^-_{x,z} P_{(24)})`. -/
theorem isOrthogonalPermutative_mul_conj24_opmMatMMinus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * (permFour24.permMatrix ℝ * opmMatMMinus x z *
      permFour24.permMatrix ℝ)).IsOrthogonalPermutative ↔
      z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour24,
    isOrthogonalPermutative_opmMatMMinus_iff, real_curve_minus_iff]

/-- Real OPM characterization for `P * (P_{(24)} N^-_{z,x} P_{(24)})`. -/
theorem isOrthogonalPermutative_mul_conj24_opmMatNMinus_real_iff {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ onePlusPermThree ℝ) (x z : ℝ) :
    (P * (permFour24.permMatrix ℝ * opmMatNMinus z x *
      permFour24.permMatrix ℝ)).IsOrthogonalPermutative ↔
      z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z))) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour24,
    isOrthogonalPermutative_opmMatNMinus_iff, real_curve_minus_iff]

/-- Explicit real radical set characterization of `opmFourX ℝ`. -/
theorem opmFourX_real_eq :
    opmFourX ℝ = {A | ∃ P ∈ onePlusPermThree ℝ, ∃ x z : ℝ,
      ((z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z)))) ∧
        (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x)) ∨
      ((z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z)))) ∧
        (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x))} := by
  ext A
  simp only [mem_opmFourX_iff, Set.mem_ofPred_eq, real_curve_plus_iff, real_curve_minus_iff]

/-- Explicit real radical set characterization of `opmFourY ℝ`. -/
theorem opmFourY_real_eq :
    opmFourY ℝ = {A | ∃ P ∈ onePlusPermThree ℝ, ∃ x z : ℝ,
      ((z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z)))) ∧
        (A = P * (permFour23.permMatrix ℝ * opmMatMPlus x z * permFour23.permMatrix ℝ) ∨
          A = P * (permFour23.permMatrix ℝ * opmMatNPlus z x * permFour23.permMatrix ℝ))) ∨
      ((z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z)))) ∧
        (A = P * (permFour23.permMatrix ℝ * opmMatMMinus x z * permFour23.permMatrix ℝ) ∨
          A = P * (permFour23.permMatrix ℝ * opmMatNMinus z x * permFour23.permMatrix ℝ)))} := by
  ext A
  simp only [mem_opmFourY_iff, Set.mem_ofPred_eq, real_curve_plus_iff, real_curve_minus_iff]

/-- Explicit real radical set characterization of `opmFourZ ℝ`. -/
theorem opmFourZ_real_eq :
    opmFourZ ℝ = {A | ∃ P ∈ onePlusPermThree ℝ, ∃ x z : ℝ,
      ((z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z)))) ∧
        (A = P * (permFour24.permMatrix ℝ * opmMatMPlus x z * permFour24.permMatrix ℝ) ∨
          A = P * (permFour24.permMatrix ℝ * opmMatNPlus z x * permFour24.permMatrix ℝ))) ∨
      ((z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z)))) ∧
        (A = P * (permFour24.permMatrix ℝ * opmMatMMinus x z * permFour24.permMatrix ℝ) ∨
          A = P * (permFour24.permMatrix ℝ * opmMatNMinus z x * permFour24.permMatrix ℝ)))} := by
  ext A
  simp only [mem_opmFourZ_iff, Set.mem_ofPred_eq, real_curve_plus_iff, real_curve_minus_iff]

/-- Complete real radical characterization of `4 × 4` orthogonal permutative matrices: a real
`4 × 4` matrix `A` is orthogonal permutative if and only if it belongs to one of the explicit
radical families `opmFourX ℝ`, `opmFourY ℝ`, or `opmFourZ ℝ`. -/
theorem isOrthogonalPermutative_real_iff {A : Matrix (Fin 4) (Fin 4) ℝ} :
    A.IsOrthogonalPermutative ↔
      ∃ P ∈ onePlusPermThree ℝ, ∃ x z : ℝ,
        ((z ∈ Set.Icc 0 1 ∧ (x = Real.sqrt (z * (1 - z)) ∨ x = -Real.sqrt (z * (1 - z)))) ∧
          (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x ∨
            A = P * (permFour23.permMatrix ℝ * opmMatMPlus x z * permFour23.permMatrix ℝ) ∨
            A = P * (permFour23.permMatrix ℝ * opmMatNPlus z x * permFour23.permMatrix ℝ) ∨
            A = P * (permFour24.permMatrix ℝ * opmMatMPlus x z * permFour24.permMatrix ℝ) ∨
            A = P * (permFour24.permMatrix ℝ * opmMatNPlus z x * permFour24.permMatrix ℝ))) ∨
        ((z ∈ Set.Icc (-1) 0 ∧ (x = Real.sqrt (-z * (1 + z)) ∨ x = -Real.sqrt (-z * (1 + z)))) ∧
          (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x ∨
            A = P * (permFour23.permMatrix ℝ * opmMatMMinus x z * permFour23.permMatrix ℝ) ∨
            A = P * (permFour23.permMatrix ℝ * opmMatNMinus z x * permFour23.permMatrix ℝ) ∨
            A = P * (permFour24.permMatrix ℝ * opmMatMMinus x z * permFour24.permMatrix ℝ) ∨
            A = P * (permFour24.permMatrix ℝ * opmMatNMinus z x * permFour24.permMatrix ℝ))) := by
  rw [isOrthogonalPermutative_fin_four_iff, opmFourX_real_eq, opmFourY_real_eq, opmFourZ_real_eq]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨P, hP, x, z, ⟨hp, hA⟩ | ⟨hm, hA⟩⟩ | ⟨P, hP, x, z, ⟨hp, hA⟩ | ⟨hm, hA⟩⟩) |
      ⟨P, hP, x, z, ⟨hp, hA⟩ | ⟨hm, hA⟩⟩)
    · exact ⟨P, hP, x, z, Or.inl ⟨hp, hA.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
    · exact ⟨P, hP, x, z, Or.inr ⟨hm, hA.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
    · exact ⟨P, hP, x, z, Or.inl ⟨hp, hA.elim
        (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩⟩
    · exact ⟨P, hP, x, z, Or.inr ⟨hm, hA.elim
        (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩⟩
    · exact ⟨P, hP, x, z, Or.inl ⟨hp, hA.elim
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)⟩⟩
    · exact ⟨P, hP, x, z, Or.inr ⟨hm, hA.elim
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)⟩⟩
  · rintro ⟨P, hP, x, z, ⟨hp, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
      ⟨hm, rfl | rfl | rfl | rfl | rfl | rfl⟩⟩
    · exact Or.inl (Or.inl ⟨P, hP, x, z, Or.inl ⟨hp, Or.inl rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨P, hP, x, z, Or.inl ⟨hp, Or.inr rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨P, hP, x, z, Or.inl ⟨hp, Or.inl rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨P, hP, x, z, Or.inl ⟨hp, Or.inr rfl⟩⟩)
    · exact Or.inr ⟨P, hP, x, z, Or.inl ⟨hp, Or.inl rfl⟩⟩
    · exact Or.inr ⟨P, hP, x, z, Or.inl ⟨hp, Or.inr rfl⟩⟩
    · exact Or.inl (Or.inl ⟨P, hP, x, z, Or.inr ⟨hm, Or.inl rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨P, hP, x, z, Or.inr ⟨hm, Or.inr rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨P, hP, x, z, Or.inr ⟨hm, Or.inl rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨P, hP, x, z, Or.inr ⟨hm, Or.inr rfl⟩⟩)
    · exact Or.inr ⟨P, hP, x, z, Or.inr ⟨hm, Or.inl rfl⟩⟩
    · exact Or.inr ⟨P, hP, x, z, Or.inr ⟨hm, Or.inr rfl⟩⟩

end RealCharacterization

/-! ### 3. Trigonometric parametrizations (`\label{coin:x1}`–`\label{coin:z1}`) -/

section TrigParametrizations

/-- Trigonometric parametrization of `x^2 + z^2 - z = 0` (`r = -1`) over `[-π, π]`. -/
theorem real_curve_plus_iff_trig (x z : ℝ) :
    x ^ 2 + z ^ 2 - z = 0 ↔
      ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
        x = 1 / 2 * Real.sin θ ∧ z = 1 / 2 * (1 + Real.cos θ) := by
  constructor
  · intro h
    have hz0 : 0 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg z]
    have hz1 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (z - 1)]
    let θ₀ : ℝ := Real.arccos (2 * z - 1)
    have hθ₀_nonneg : 0 ≤ θ₀ := Real.arccos_nonneg _
    have hθ₀_le_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi _
    have hcos : Real.cos θ₀ = 2 * z - 1 :=
      Real.cos_arccos (by linarith) (by linarith)
    have hxsq : x ^ 2 = (1 / 2 * Real.sin θ₀) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ₀
      rw [hcos] at hsc
      linear_combination h - hsc / 4
    have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hx | hx
    · exact ⟨θ₀, ⟨by linarith, hθ₀_le_pi⟩, hx, by linarith⟩
    · refine ⟨-θ₀, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [Real.sin_neg]; linarith
      · rw [Real.cos_neg]; linarith
  · rintro ⟨θ, _, rfl, rfl⟩
    linear_combination (Real.sin_sq_add_cos_sq θ) / 4

/-- Trigonometric parametrization of `x^2 + z^2 + z = 0` (`r = 1`) over `[-π, π]`. -/
theorem real_curve_minus_iff_trig (x z : ℝ) :
    x ^ 2 + z ^ 2 + z = 0 ↔
      ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
        x = 1 / 2 * Real.sin θ ∧ z = -(1 / 2) * (1 - Real.cos θ) := by
  constructor
  · intro h
    have hz0 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg (z + 1)]
    have hz1 : z ≤ 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    let θ₀ : ℝ := Real.arccos (1 + 2 * z)
    have hθ₀_nonneg : 0 ≤ θ₀ := Real.arccos_nonneg _
    have hθ₀_le_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi _
    have hcos : Real.cos θ₀ = 1 + 2 * z :=
      Real.cos_arccos (by linarith) (by linarith)
    have hxsq : x ^ 2 = (1 / 2 * Real.sin θ₀) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ₀
      rw [hcos] at hsc
      linear_combination h - hsc / 4
    have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hx | hx
    · exact ⟨θ₀, ⟨by linarith, hθ₀_le_pi⟩, hx, by linarith⟩
    · refine ⟨-θ₀, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [Real.sin_neg]; linarith
      · rw [Real.cos_neg]; linarith
  · rintro ⟨θ, _, rfl, rfl⟩
    linear_combination (Real.sin_sq_add_cos_sq θ) / 4

/-- Unified trigonometric circle parametrization for `r ∈ {1, -1}` (`main.tex` line 517). -/
theorem real_curve_trig_iff {r : ℝ} (hr : r = 1 ∨ r = -1) (x z : ℝ) :
    x ^ 2 + z ^ 2 + r * z = 0 ↔
      ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
        x = 1 / 2 * Real.sin θ ∧ z = -(r / 2) * (1 - r * Real.cos θ) := by
  rcases hr with rfl | rfl
  · simpa using real_curve_minus_iff_trig x z
  · have hlhs : x ^ 2 + z ^ 2 + -1 * z = x ^ 2 + z ^ 2 - z := by ring
    rw [hlhs, real_curve_plus_iff_trig]
    refine exists_congr fun θ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor <;> intro hz <;> linarith

/-- Exact set equality `(𝒳_1)_θ = 𝒳_1(ℝ)`. -/
theorem opmFourX₁Trig_eq_opmFourX₁ : opmFourX₁Trig = opmFourX₁ ℝ := by
  ext A
  rw [mem_opmFourX₁Trig_iff, mem_opmFourX₁_iff]
  have hmat (θ : ℝ) :
      Matrix.of
        ![![1 / 2 * Real.sin θ, -(1 / 2 * Real.sin θ),
            1 / 2 * (1 + Real.cos θ), 1 / 2 * (1 - Real.cos θ)],
          ![-(1 / 2 * Real.sin θ), 1 / 2 * Real.sin θ,
            1 / 2 * (1 - Real.cos θ), 1 / 2 * (1 + Real.cos θ)],
          ![1 / 2 * (1 + Real.cos θ), 1 / 2 * (1 - Real.cos θ),
            -(1 / 2 * Real.sin θ), 1 / 2 * Real.sin θ],
          ![1 / 2 * (1 - Real.cos θ), 1 / 2 * (1 + Real.cos θ),
            1 / 2 * Real.sin θ, -(1 / 2 * Real.sin θ)]] =
        opmMatMPlus (1 / 2 * Real.sin θ) (1 / 2 * (1 + Real.cos θ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [opmMatMPlus_eq] <;> ring
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [hmat θ]
    exact ⟨_, _, (real_curve_plus_iff_trig _ _).mpr ⟨θ, hθ, rfl, rfl⟩, rfl⟩
  · rintro ⟨x, z, hxz, rfl⟩
    obtain ⟨θ, hθ, rfl, rfl⟩ := (real_curve_plus_iff_trig x z).mp hxz
    exact ⟨θ, hθ, (hmat θ).symm⟩

/-- Exact set equality `(𝒴_1)_θ = 𝒴_1(ℝ)`. -/
theorem opmFourY₁Trig_eq_opmFourY₁ : opmFourY₁Trig = opmFourY₁ ℝ := by
  ext A
  rw [mem_opmFourY₁Trig_iff, mem_opmFourY₁_iff]
  have hmat (θ : ℝ) :
      Matrix.of
        ![![1 / 2 * Real.sin θ, 1 / 2 * (1 + Real.cos θ),
            -(1 / 2 * Real.sin θ), 1 / 2 * (1 - Real.cos θ)],
          ![1 / 2 * (1 + Real.cos θ), -(1 / 2 * Real.sin θ),
            1 / 2 * (1 - Real.cos θ), 1 / 2 * Real.sin θ],
          ![-(1 / 2 * Real.sin θ), 1 / 2 * (1 - Real.cos θ),
            1 / 2 * Real.sin θ, 1 / 2 * (1 + Real.cos θ)],
          ![1 / 2 * (1 - Real.cos θ), 1 / 2 * Real.sin θ,
            1 / 2 * (1 + Real.cos θ), -(1 / 2 * Real.sin θ)]] =
        permFour23.permMatrix ℝ *
          opmMatMPlus (1 / 2 * Real.sin θ) (1 / 2 * (1 + Real.cos θ)) *
          permFour23.permMatrix ℝ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [opmMatMPlus_eq, mul_permMatrix_apply, permMatrix_mul_apply] <;> ring
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [hmat θ]
    exact ⟨_, _, (real_curve_plus_iff_trig _ _).mpr ⟨θ, hθ, rfl, rfl⟩, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨θ, hθ, rfl, rfl⟩ := (real_curve_plus_iff_trig x y).mp hxy
    exact ⟨θ, hθ, (hmat θ).symm⟩

/-- Exact set equality `(𝒵_1)_θ = 𝒵_1(ℝ)`. -/
theorem opmFourZ₁Trig_eq_opmFourZ₁ : opmFourZ₁Trig = opmFourZ₁ ℝ := by
  ext A
  rw [mem_opmFourZ₁Trig_iff, mem_opmFourZ₁_iff]
  have hmat (θ : ℝ) :
      Matrix.of
        ![![1 / 2 * Real.sin θ, 1 / 2 * (1 + Real.cos θ),
            1 / 2 * (1 - Real.cos θ), -(1 / 2 * Real.sin θ)],
          ![1 / 2 * (1 + Real.cos θ), -(1 / 2 * Real.sin θ),
            1 / 2 * Real.sin θ, 1 / 2 * (1 - Real.cos θ)],
          ![1 / 2 * (1 - Real.cos θ), 1 / 2 * Real.sin θ,
            -(1 / 2 * Real.sin θ), 1 / 2 * (1 + Real.cos θ)],
          ![-(1 / 2 * Real.sin θ), 1 / 2 * (1 - Real.cos θ),
            1 / 2 * (1 + Real.cos θ), 1 / 2 * Real.sin θ]] =
        permFour24.permMatrix ℝ *
          opmMatMPlus (1 / 2 * Real.sin θ) (1 / 2 * (1 - Real.cos θ)) *
          permFour24.permMatrix ℝ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [opmMatMPlus_eq, mul_permMatrix_apply, permMatrix_mul_apply] <;> ring
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [hmat θ]
    refine ⟨1 / 2 * Real.sin θ, 1 / 2 * (1 - Real.cos θ), ?_, rfl⟩
    linear_combination (Real.sin_sq_add_cos_sq θ) / 4
  · rintro ⟨x, y, hxy, rfl⟩
    have hxy' : x ^ 2 + (1 - y) ^ 2 - (1 - y) = 0 := by linear_combination hxy
    obtain ⟨θ, hθ, hx, h1y⟩ := (real_curve_plus_iff_trig x (1 - y)).mp hxy'
    have hy : y = 1 / 2 * (1 - Real.cos θ) := by linarith
    rw [hx, hy]
    exact ⟨θ, hθ, (hmat θ).symm⟩

end TrigParametrizations

/-! ### 4. Rational OPMs — erratum disproof and sharp repairs -/

section RationalCharacterization

/-- The literal set of `4 × 4` rational matrices produced by the unaugmented stereographic formula
`x = (r^2 - 1) / (2 (r^2 + 1))`, `z = ± 1/2 ± r / (r^2 + 1)`. -/
def corRationalLiteralSet : Set (Matrix (Fin 4) (Fin 4) ℚ) :=
  {A | ∃ P ∈ onePlusPermThree ℚ, ∃ r : ℚ,
    (let x := (r ^ 2 - 1) / (2 * (r ^ 2 + 1))
      ∃ z : ℚ, (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) ∧
        (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x ∨
          A = P * (permFour23.permMatrix ℚ * opmMatMPlus x z * permFour23.permMatrix ℚ) ∨
          A = P * (permFour23.permMatrix ℚ * opmMatNPlus z x * permFour23.permMatrix ℚ) ∨
          A = P * (permFour24.permMatrix ℚ * opmMatMPlus x z * permFour24.permMatrix ℚ) ∨
          A = P * (permFour24.permMatrix ℚ * opmMatNPlus z x * permFour24.permMatrix ℚ))) ∨
    (let x := (r ^ 2 - 1) / (2 * (r ^ 2 + 1))
      ∃ z : ℚ, (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) ∧
        (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x ∨
          A = P * (permFour23.permMatrix ℚ * opmMatMMinus x z * permFour23.permMatrix ℚ) ∨
          A = P * (permFour23.permMatrix ℚ * opmMatNMinus z x * permFour23.permMatrix ℚ) ∨
          A = P * (permFour24.permMatrix ℚ * opmMatMMinus x z * permFour24.permMatrix ℚ) ∨
          A = P * (permFour24.permMatrix ℚ * opmMatNMinus z x * permFour24.permMatrix ℚ)))}

theorem corRationalLiteralSet_def :
    corRationalLiteralSet =
      {A | ∃ P ∈ onePlusPermThree ℚ, ∃ r : ℚ,
        (let x := (r ^ 2 - 1) / (2 * (r ^ 2 + 1))
          ∃ z : ℚ, (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) ∧
            (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x ∨
              A = P * (permFour23.permMatrix ℚ * opmMatMPlus x z * permFour23.permMatrix ℚ) ∨
              A = P * (permFour23.permMatrix ℚ * opmMatNPlus z x * permFour23.permMatrix ℚ) ∨
              A = P * (permFour24.permMatrix ℚ * opmMatMPlus x z * permFour24.permMatrix ℚ) ∨
              A = P * (permFour24.permMatrix ℚ * opmMatNPlus z x * permFour24.permMatrix ℚ))) ∨
        (let x := (r ^ 2 - 1) / (2 * (r ^ 2 + 1))
          ∃ z : ℚ, (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) ∧
            (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x ∨
              A = P * (permFour23.permMatrix ℚ * opmMatMMinus x z * permFour23.permMatrix ℚ) ∨
              A = P * (permFour23.permMatrix ℚ * opmMatNMinus z x * permFour23.permMatrix ℚ) ∨
              A = P * (permFour24.permMatrix ℚ * opmMatMMinus x z * permFour24.permMatrix ℚ) ∨
              A = P * (permFour24.permMatrix ℚ * opmMatNMinus z x * permFour24.permMatrix ℚ)))} :=
  by rfl

@[simp, grind =] theorem mem_corRationalLiteralSet_iff {A : Matrix (Fin 4) (Fin 4) ℚ} :
    A ∈ corRationalLiteralSet ↔ ∃ P ∈ onePlusPermThree ℚ, ∃ r : ℚ,
      (let x := (r ^ 2 - 1) / (2 * (r ^ 2 + 1))
        ∃ z : ℚ, (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) ∧
          (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x ∨
            A = P * (permFour23.permMatrix ℚ * opmMatMPlus x z * permFour23.permMatrix ℚ) ∨
            A = P * (permFour23.permMatrix ℚ * opmMatNPlus z x * permFour23.permMatrix ℚ) ∨
            A = P * (permFour24.permMatrix ℚ * opmMatMPlus x z * permFour24.permMatrix ℚ) ∨
            A = P * (permFour24.permMatrix ℚ * opmMatNPlus z x * permFour24.permMatrix ℚ))) ∨
      (let x := (r ^ 2 - 1) / (2 * (r ^ 2 + 1))
        ∃ z : ℚ, (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) ∧
          (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x ∨
            A = P * (permFour23.permMatrix ℚ * opmMatMMinus x z * permFour23.permMatrix ℚ) ∨
            A = P * (permFour23.permMatrix ℚ * opmMatNMinus z x * permFour23.permMatrix ℚ) ∨
            A = P * (permFour24.permMatrix ℚ * opmMatMMinus x z * permFour24.permMatrix ℚ) ∨
            A = P * (permFour24.permMatrix ℚ * opmMatNMinus z x * permFour24.permMatrix ℚ))) :=
  by rfl

private lemma rat_param_plus_eq (r z : ℚ)
    (hz : z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) :
    ((r ^ 2 - 1) / (2 * (r ^ 2 + 1))) ^ 2 + z ^ 2 - z = 0 := by
  have hd : r ^ 2 + 1 ≠ 0 := by positivity
  rcases hz with rfl | rfl <;> field_simp <;> ring

private lemma rat_param_minus_eq (r z : ℚ)
    (hz : z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) :
    ((r ^ 2 - 1) / (2 * (r ^ 2 + 1))) ^ 2 + z ^ 2 + z = 0 := by
  have hd : r ^ 2 + 1 ≠ 0 := by positivity
  rcases hz with rfl | rfl <;> field_simp <;> ring

/-- Every matrix in `corRationalLiteralSet` belongs to `opmFourX ℚ ∪ opmFourY ℚ ∪ opmFourZ ℚ`. -/
theorem corRationalLiteralSet_subset_opmFour :
    corRationalLiteralSet ⊆ opmFourX ℚ ∪ opmFourY ℚ ∪ opmFourZ ℚ := by
  intro A hA
  rcases mem_corRationalLiteralSet_iff.mp hA with
    ⟨P, hP, r, ⟨z, hz, hform⟩ | ⟨z, hz, hform⟩⟩
  · have hc := rat_param_plus_eq r z hz
    rcases hform with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ((mem_opmFourX_iff ℚ).mpr ⟨P, hP, _, z, Or.inl ⟨hc, Or.inl rfl⟩⟩))
    · exact Or.inl (Or.inl ((mem_opmFourX_iff ℚ).mpr ⟨P, hP, _, z, Or.inl ⟨hc, Or.inr rfl⟩⟩))
    · exact Or.inl (Or.inr ((mem_opmFourY_iff ℚ).mpr ⟨P, hP, _, z, Or.inl ⟨hc, Or.inl rfl⟩⟩))
    · exact Or.inl (Or.inr ((mem_opmFourY_iff ℚ).mpr ⟨P, hP, _, z, Or.inl ⟨hc, Or.inr rfl⟩⟩))
    · exact Or.inr ((mem_opmFourZ_iff ℚ).mpr ⟨P, hP, _, z, Or.inl ⟨hc, Or.inl rfl⟩⟩)
    · exact Or.inr ((mem_opmFourZ_iff ℚ).mpr ⟨P, hP, _, z, Or.inl ⟨hc, Or.inr rfl⟩⟩)
  · have hc := rat_param_minus_eq r z hz
    rcases hform with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ((mem_opmFourX_iff ℚ).mpr ⟨P, hP, _, z, Or.inr ⟨hc, Or.inl rfl⟩⟩))
    · exact Or.inl (Or.inl ((mem_opmFourX_iff ℚ).mpr ⟨P, hP, _, z, Or.inr ⟨hc, Or.inr rfl⟩⟩))
    · exact Or.inl (Or.inr ((mem_opmFourY_iff ℚ).mpr ⟨P, hP, _, z, Or.inr ⟨hc, Or.inl rfl⟩⟩))
    · exact Or.inl (Or.inr ((mem_opmFourY_iff ℚ).mpr ⟨P, hP, _, z, Or.inr ⟨hc, Or.inr rfl⟩⟩))
    · exact Or.inr ((mem_opmFourZ_iff ℚ).mpr ⟨P, hP, _, z, Or.inr ⟨hc, Or.inl rfl⟩⟩)
    · exact Or.inr ((mem_opmFourZ_iff ℚ).mpr ⟨P, hP, _, z, Or.inr ⟨hc, Or.inr rfl⟩⟩)

/-- Counterexample to unaugmented stereographic necessity: `opmMatMMinus (1 / 2) (-(1 / 2))` is a
rational OPM in `opmFourX₂ ℚ ⊆ opmFourX ℚ`, yet lies outside `corRationalLiteralSet` because
`(x, z) = (1 / 2, -1 / 2)` is the stereographic pole of `x = (r^2 - 1) / (2 (r^2 + 1))`. -/
theorem counterexample_cor_rational_opm_pole :
    (opmMatMMinus (1 / 2 : ℚ) (-(1 / 2) : ℚ)).IsOrthogonalPermutative ∧
      opmMatMMinus (1 / 2 : ℚ) (-(1 / 2) : ℚ) ∈ opmFourX₂ ℚ ∧
      opmMatMMinus (1 / 2 : ℚ) (-(1 / 2) : ℚ) ∈ opmFourX ℚ ∧
      opmMatMMinus (1 / 2 : ℚ) (-(1 / 2) : ℚ) ∉ corRationalLiteralSet := by
  refine ⟨(isOrthogonalPermutative_opmMatMMinus_iff _ _).mpr (by norm_num),
    (mem_opmFourX₂_iff ℚ).mpr ⟨1 / 2, -(1 / 2), by norm_num, rfl⟩,
    (mem_opmFourX_iff ℚ).mpr ⟨1, one_mem_onePlusPermThree, 1 / 2, -(1 / 2),
      Or.inr ⟨by norm_num, Or.inl (Matrix.one_mul _).symm⟩⟩, ?_⟩
  intro hmem
  let W : Matrix (Fin 4) (Fin 4) ℚ := opmMatMMinus (1 / 2 : ℚ) (-(1 / 2) : ℚ)
  have hWsum : W 0 0 + W 0 1 + W 0 2 + W 0 3 = -1 := by
    simp [W, opmMatMMinus_eq]
  have hW00 : W 0 0 = 1 / 2 := by
    simp [W, opmMatMMinus_eq]
  rcases mem_corRationalLiteralSet_iff.mp hmem with
    ⟨P, hP, r, ⟨z, _, hform⟩ | ⟨z, hz, hform⟩⟩
  · have hrow : ∀ B : Matrix (Fin 4) (Fin 4) ℚ, (P * B) 0 = B 0 := fun _ ↦
      mul_row_zero_of_mem_onePlusPermThree hP
    have hsum1 : W 0 0 + W 0 1 + W 0 2 + W 0 3 = 1 := by
      rcases hform with hW | hW | hW | hW | hW | hW <;>
        · change W = _ at hW
          rw [hW, hrow]
          simp only [opmMatMPlus_eq, opmMatNPlus_eq, mul_permMatrix_apply, permMatrix_mul_apply,
            permFour23_apply, permFour24_apply, permFour23_symm, permFour24_symm, of_apply,
            cons_val_zero, cons_val_one, cons_val]
          ring1
    linarith
  · have h00_lt : W 0 0 < 1 / 2 := by
      have hd : (0 : ℚ) < r ^ 2 + 1 := by positivity
      have hx_lt : (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hz_lt : z < 1 / 2 := by
        rcases hz with rfl | rfl
        · have hle : r / (r ^ 2 + 1) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hd (by norm_num)]
            nlinarith [sq_nonneg (r - 1)]
          linarith
        · have hge : (-1 : ℚ) / 2 ≤ r / (r ^ 2 + 1) := by
            rw [div_le_div_iff₀ (by norm_num) hd]
            nlinarith [sq_nonneg (r + 1)]
          linarith
      rcases hform with hW | hW | hW | hW | hW | hW <;>
        · change W = _ at hW
          rw [hW, mul_apply_zero_of_mem_onePlusPermThree hP]
          simp only [opmMatMMinus_eq, opmMatNMinus_eq, mul_permMatrix_apply, permMatrix_mul_apply,
            permFour23_apply, permFour24_apply, permFour23_symm, permFour24_symm, of_apply,
            cons_val_zero]
          first | exact hx_lt | exact hz_lt
    linarith

/-- Sharp rational parametrization of `x^2 + z^2 - z = 0` (`s = +`), restoring the stereographic
pole `(1 / 2, 1 / 2)`. -/
theorem rat_curve_plus_iff (x z : ℚ) :
    x ^ 2 + z ^ 2 - z = 0 ↔
      (x = 1 / 2 ∧ z = 1 / 2) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) := by
  constructor
  · intro h
    by_cases hx : x = 1 / 2
    · subst hx
      have hz2 : (z - 1 / 2) ^ 2 = 0 := by linear_combination h
      exact Or.inl ⟨rfl, by nlinarith [sq_eq_zero_iff.mp hz2]⟩
    · right
      have hne : 1 - 2 * x ≠ 0 := fun h0 ↦ hx (by linarith)
      let r : ℚ := (2 * z - 1) / (1 - 2 * x)
      have hr : r * (1 - 2 * x) = 2 * z - 1 := div_mul_cancel₀ _ hne
      have hd : r ^ 2 + 1 ≠ 0 := by positivity
      have hprod : (1 - 2 * x) * ((1 - 2 * x) * (r ^ 2 + 1)) = (1 - 2 * x) * 2 := by
        calc
          (1 - 2 * x) * ((1 - 2 * x) * (r ^ 2 + 1))
              = (r * (1 - 2 * x)) ^ 2 + (1 - 2 * x) ^ 2 := by ring
          _ = (2 * z - 1) ^ 2 + (1 - 2 * x) ^ 2 := by rw [hr]
          _ = (1 - 2 * x) * 2 := by linear_combination 4 * h
      have hkey : (1 - 2 * x) * (r ^ 2 + 1) = 2 := mul_left_cancel₀ hne hprod
      refine ⟨r, ?_, Or.inl ?_⟩
      · rw [eq_div_iff (mul_ne_zero two_ne_zero hd)]
        linear_combination -hkey
      · have hz_eq : (2 * z - 1) * (r ^ 2 + 1) = 2 * r := by
          calc
            (2 * z - 1) * (r ^ 2 + 1) = r * ((1 - 2 * x) * (r ^ 2 + 1)) := by
              rw [← hr]; ring
            _ = 2 * r := by rw [hkey]; ring
        have hz' : z - 1 / 2 = r / (r ^ 2 + 1) := by
          rw [eq_div_iff hd]
          linear_combination hz_eq / 2
        linarith
  · rintro (⟨rfl, rfl⟩ | ⟨r, rfl, hz⟩)
    · norm_num
    · exact rat_param_plus_eq r z hz

/-- Sharp rational parametrization of `x^2 + z^2 + z = 0` (`s = -`), restoring the stereographic
pole `(1 / 2, -(1 / 2))`. -/
theorem rat_curve_minus_iff (x z : ℚ) :
    x ^ 2 + z ^ 2 + z = 0 ↔
      (x = 1 / 2 ∧ z = -(1 / 2)) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) := by
  have heq : x ^ 2 + z ^ 2 + z = x ^ 2 + (-z) ^ 2 - (-z) := by ring
  rw [heq, rat_curve_plus_iff]
  refine or_congr (and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    (exists_congr fun r ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- Equivalent `±`-signed rational parametrization of `x^2 + z^2 - z = 0` (absorbing the pole at
`r = 0`). -/
theorem rat_curve_plus_iff_pm (x z : ℚ) :
    x ^ 2 + z ^ 2 - z = 0 ↔
      ∃ r : ℚ,
        (x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∨ x = -(r ^ 2 - 1) / (2 * (r ^ 2 + 1))) ∧
          (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) := by
  rw [rat_curve_plus_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨r, hx, hz⟩)
    · exact ⟨0, Or.inr (by norm_num), Or.inl (by norm_num)⟩
    · exact ⟨r, Or.inl hx, hz⟩
  · rintro ⟨r, rfl | rfl, hz⟩
    · exact Or.inr ⟨r, rfl, hz⟩
    · have hc : (-(r ^ 2 - 1) / (2 * (r ^ 2 + 1))) ^ 2 + z ^ 2 - z = 0 := by
        have h1 := rat_param_plus_eq r z hz
        linear_combination h1
      exact (rat_curve_plus_iff _ _).mp hc

/-- Equivalent `±`-signed rational parametrization of `x^2 + z^2 + z = 0` (absorbing the pole at
`r = 0`). -/
theorem rat_curve_minus_iff_pm (x z : ℚ) :
    x ^ 2 + z ^ 2 + z = 0 ↔
      ∃ r : ℚ,
        (x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∨ x = -(r ^ 2 - 1) / (2 * (r ^ 2 + 1))) ∧
          (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) := by
  have heq : x ^ 2 + z ^ 2 + z = x ^ 2 + (-z) ^ 2 - (-z) := by ring
  rw [heq, rat_curve_plus_iff_pm]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- Repaired rational OPM characterization for `P * opmMatMPlus x z`. -/
theorem isOrthogonalPermutative_mul_opmMatMPlus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * opmMatMPlus x z).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = 1 / 2) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP, isOrthogonalPermutative_opmMatMPlus_iff,
    rat_curve_plus_iff]

/-- Repaired rational OPM characterization for `P * opmMatNPlus z x`. -/
theorem isOrthogonalPermutative_mul_opmMatNPlus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * opmMatNPlus z x).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = 1 / 2) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP, isOrthogonalPermutative_opmMatNPlus_iff,
    rat_curve_plus_iff]

/-- Repaired rational OPM characterization for `P * opmMatMMinus x z`. -/
theorem isOrthogonalPermutative_mul_opmMatMMinus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * opmMatMMinus x z).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = -(1 / 2)) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP, isOrthogonalPermutative_opmMatMMinus_iff,
    rat_curve_minus_iff]

/-- Repaired rational OPM characterization for `P * opmMatNMinus z x`. -/
theorem isOrthogonalPermutative_mul_opmMatNMinus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * opmMatNMinus z x).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = -(1 / 2)) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_iff hP, isOrthogonalPermutative_opmMatNMinus_iff,
    rat_curve_minus_iff]

/-- Repaired rational OPM characterization for `P * (P_{(23)} M^+_{x,z} P_{(23)})`. -/
theorem isOrthogonalPermutative_mul_conj23_opmMatMPlus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * (permFour23.permMatrix ℚ * opmMatMPlus x z *
      permFour23.permMatrix ℚ)).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = 1 / 2) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour23,
    isOrthogonalPermutative_opmMatMPlus_iff, rat_curve_plus_iff]

/-- Repaired rational OPM characterization for `P * (P_{(23)} N^+_{z,x} P_{(23)})`. -/
theorem isOrthogonalPermutative_mul_conj23_opmMatNPlus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * (permFour23.permMatrix ℚ * opmMatNPlus z x *
      permFour23.permMatrix ℚ)).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = 1 / 2) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour23,
    isOrthogonalPermutative_opmMatNPlus_iff, rat_curve_plus_iff]

/-- Repaired rational OPM characterization for `P * (P_{(23)} M^-_{x,z} P_{(23)})`. -/
theorem isOrthogonalPermutative_mul_conj23_opmMatMMinus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * (permFour23.permMatrix ℚ * opmMatMMinus x z *
      permFour23.permMatrix ℚ)).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = -(1 / 2)) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour23,
    isOrthogonalPermutative_opmMatMMinus_iff, rat_curve_minus_iff]

/-- Repaired rational OPM characterization for `P * (P_{(23)} N^-_{z,x} P_{(23)})`. -/
theorem isOrthogonalPermutative_mul_conj23_opmMatNMinus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * (permFour23.permMatrix ℚ * opmMatNMinus z x *
      permFour23.permMatrix ℚ)).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = -(1 / 2)) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour23,
    isOrthogonalPermutative_opmMatNMinus_iff, rat_curve_minus_iff]

/-- Repaired rational OPM characterization for `P * (P_{(24)} M^+_{x,z} P_{(24)})`. -/
theorem isOrthogonalPermutative_mul_conj24_opmMatMPlus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * (permFour24.permMatrix ℚ * opmMatMPlus x z *
      permFour24.permMatrix ℚ)).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = 1 / 2) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour24,
    isOrthogonalPermutative_opmMatMPlus_iff, rat_curve_plus_iff]

/-- Repaired rational OPM characterization for `P * (P_{(24)} N^+_{z,x} P_{(24)})`. -/
theorem isOrthogonalPermutative_mul_conj24_opmMatNPlus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * (permFour24.permMatrix ℚ * opmMatNPlus z x *
      permFour24.permMatrix ℚ)).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = 1 / 2) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour24,
    isOrthogonalPermutative_opmMatNPlus_iff, rat_curve_plus_iff]

/-- Repaired rational OPM characterization for `P * (P_{(24)} M^-_{x,z} P_{(24)})`. -/
theorem isOrthogonalPermutative_mul_conj24_opmMatMMinus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * (permFour24.permMatrix ℚ * opmMatMMinus x z *
      permFour24.permMatrix ℚ)).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = -(1 / 2)) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour24,
    isOrthogonalPermutative_opmMatMMinus_iff, rat_curve_minus_iff]

/-- Repaired rational OPM characterization for `P * (P_{(24)} N^-_{z,x} P_{(24)})`. -/
theorem isOrthogonalPermutative_mul_conj24_opmMatNMinus_rat_iff {P : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : P ∈ onePlusPermThree ℚ) (x z : ℚ) :
    (P * (permFour24.permMatrix ℚ * opmMatNMinus z x *
      permFour24.permMatrix ℚ)).IsOrthogonalPermutative ↔
      (x = 1 / 2 ∧ z = -(1 / 2)) ∨
        ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
          (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1)) := by
  rw [isOrthogonalPermutative_onePlusPermThree_mul_conj_iff hP permFour24,
    isOrthogonalPermutative_opmMatNMinus_iff, rat_curve_minus_iff]

/-- Repaired rational parametric characterization of `opmFourX ℚ`. -/
theorem mem_opmFourX_rat_iff (A : Matrix (Fin 4) (Fin 4) ℚ) :
    A ∈ opmFourX ℚ ↔ ∃ P ∈ onePlusPermThree ℚ, ∃ x z : ℚ,
      (((x = 1 / 2 ∧ z = 1 / 2) ∨
          ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
            (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1))) ∧
        (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x)) ∨
      (((x = 1 / 2 ∧ z = -(1 / 2)) ∨
          ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
            (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1))) ∧
        (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x)) := by
  simp only [mem_opmFourX_iff, rat_curve_plus_iff, rat_curve_minus_iff]

/-- Repaired rational parametric characterization of `opmFourY ℚ`. -/
theorem mem_opmFourY_rat_iff (A : Matrix (Fin 4) (Fin 4) ℚ) :
    A ∈ opmFourY ℚ ↔ ∃ P ∈ onePlusPermThree ℚ, ∃ x z : ℚ,
      (((x = 1 / 2 ∧ z = 1 / 2) ∨
          ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
            (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1))) ∧
        (A = P * (permFour23.permMatrix ℚ * opmMatMPlus x z * permFour23.permMatrix ℚ) ∨
          A = P * (permFour23.permMatrix ℚ * opmMatNPlus z x * permFour23.permMatrix ℚ))) ∨
      (((x = 1 / 2 ∧ z = -(1 / 2)) ∨
          ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
            (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1))) ∧
        (A = P * (permFour23.permMatrix ℚ * opmMatMMinus x z * permFour23.permMatrix ℚ) ∨
          A = P * (permFour23.permMatrix ℚ * opmMatNMinus z x * permFour23.permMatrix ℚ))) := by
  simp only [mem_opmFourY_iff, rat_curve_plus_iff, rat_curve_minus_iff]

/-- Repaired rational parametric characterization of `opmFourZ ℚ`. -/
theorem mem_opmFourZ_rat_iff (A : Matrix (Fin 4) (Fin 4) ℚ) :
    A ∈ opmFourZ ℚ ↔ ∃ P ∈ onePlusPermThree ℚ, ∃ x z : ℚ,
      (((x = 1 / 2 ∧ z = 1 / 2) ∨
          ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
            (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1))) ∧
        (A = P * (permFour24.permMatrix ℚ * opmMatMPlus x z * permFour24.permMatrix ℚ) ∨
          A = P * (permFour24.permMatrix ℚ * opmMatNPlus z x * permFour24.permMatrix ℚ))) ∨
      (((x = 1 / 2 ∧ z = -(1 / 2)) ∨
          ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
            (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1))) ∧
        (A = P * (permFour24.permMatrix ℚ * opmMatMMinus x z * permFour24.permMatrix ℚ) ∨
          A = P * (permFour24.permMatrix ℚ * opmMatNMinus z x * permFour24.permMatrix ℚ))) := by
  simp only [mem_opmFourZ_iff, rat_curve_plus_iff, rat_curve_minus_iff]

/-- Complete repaired rational parametric characterization of `4 × 4` orthogonal permutative
matrices over `ℚ`, restoring the stereographic poles `(1 / 2, 1 / 2)` and `(1 / 2, -(1 / 2))`. -/
theorem isOrthogonalPermutative_rat_iff {A : Matrix (Fin 4) (Fin 4) ℚ} :
    A.IsOrthogonalPermutative ↔
      ∃ P ∈ onePlusPermThree ℚ, ∃ x z : ℚ,
        (((x = 1 / 2 ∧ z = 1 / 2) ∨
            ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
              (z = 1 / 2 + r / (r ^ 2 + 1) ∨ z = 1 / 2 - r / (r ^ 2 + 1))) ∧
          (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x ∨
            A = P * (permFour23.permMatrix ℚ * opmMatMPlus x z * permFour23.permMatrix ℚ) ∨
            A = P * (permFour23.permMatrix ℚ * opmMatNPlus z x * permFour23.permMatrix ℚ) ∨
            A = P * (permFour24.permMatrix ℚ * opmMatMPlus x z * permFour24.permMatrix ℚ) ∨
            A = P * (permFour24.permMatrix ℚ * opmMatNPlus z x * permFour24.permMatrix ℚ))) ∨
        (((x = 1 / 2 ∧ z = -(1 / 2)) ∨
            ∃ r : ℚ, x = (r ^ 2 - 1) / (2 * (r ^ 2 + 1)) ∧
              (z = -(1 / 2) + r / (r ^ 2 + 1) ∨ z = -(1 / 2) - r / (r ^ 2 + 1))) ∧
          (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x ∨
            A = P * (permFour23.permMatrix ℚ * opmMatMMinus x z * permFour23.permMatrix ℚ) ∨
            A = P * (permFour23.permMatrix ℚ * opmMatNMinus z x * permFour23.permMatrix ℚ) ∨
            A = P * (permFour24.permMatrix ℚ * opmMatMMinus x z * permFour24.permMatrix ℚ) ∨
            A = P * (permFour24.permMatrix ℚ * opmMatNMinus z x * permFour24.permMatrix ℚ))) := by
  rw [isOrthogonalPermutative_fin_four_iff]
  simp only [Set.mem_union, mem_opmFourX_rat_iff, mem_opmFourY_rat_iff, mem_opmFourZ_rat_iff]
  constructor
  · rintro ((⟨P, hP, x, z, ⟨hp, hA⟩ | ⟨hm, hA⟩⟩ | ⟨P, hP, x, z, ⟨hp, hA⟩ | ⟨hm, hA⟩⟩) |
      ⟨P, hP, x, z, ⟨hp, hA⟩ | ⟨hm, hA⟩⟩)
    · exact ⟨P, hP, x, z, Or.inl ⟨hp, hA.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
    · exact ⟨P, hP, x, z, Or.inr ⟨hm, hA.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
    · exact ⟨P, hP, x, z, Or.inl ⟨hp, hA.elim
        (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩⟩
    · exact ⟨P, hP, x, z, Or.inr ⟨hm, hA.elim
        (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩⟩
    · exact ⟨P, hP, x, z, Or.inl ⟨hp, hA.elim
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)⟩⟩
    · exact ⟨P, hP, x, z, Or.inr ⟨hm, hA.elim
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)⟩⟩
  · rintro ⟨P, hP, x, z, ⟨hp, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
      ⟨hm, rfl | rfl | rfl | rfl | rfl | rfl⟩⟩
    · exact Or.inl (Or.inl ⟨P, hP, x, z, Or.inl ⟨hp, Or.inl rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨P, hP, x, z, Or.inl ⟨hp, Or.inr rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨P, hP, x, z, Or.inl ⟨hp, Or.inl rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨P, hP, x, z, Or.inl ⟨hp, Or.inr rfl⟩⟩)
    · exact Or.inr ⟨P, hP, x, z, Or.inl ⟨hp, Or.inl rfl⟩⟩
    · exact Or.inr ⟨P, hP, x, z, Or.inl ⟨hp, Or.inr rfl⟩⟩
    · exact Or.inl (Or.inl ⟨P, hP, x, z, Or.inr ⟨hm, Or.inl rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨P, hP, x, z, Or.inr ⟨hm, Or.inr rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨P, hP, x, z, Or.inr ⟨hm, Or.inl rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨P, hP, x, z, Or.inr ⟨hm, Or.inr rfl⟩⟩)
    · exact Or.inr ⟨P, hP, x, z, Or.inr ⟨hm, Or.inl rfl⟩⟩
    · exact Or.inr ⟨P, hP, x, z, Or.inr ⟨hm, Or.inr rfl⟩⟩

end RationalCharacterization

end Papers.arxiv_2303_06467
