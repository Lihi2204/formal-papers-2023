module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Elliott, Witold A. Krzymień,
   "Corrections, Improvements, and Comments on Some Gradshteyn and Ryzhik Integrals",
   arXiv:2307.14546 (v1), https://arxiv.org/abs/2307.14546. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14546.ComplexParams

/-!
# Comments, Corrections, and Extensions of Other G&R Integrals (`arXiv:2307.14546v1`, Section 6)

Formalization of all nine Gradshteyn–Ryzhik integrals analyzed in Section 6 of Elliott and
Krzymień (`arXiv:2307.14546v1`), including
half-period mirror-symmetry relations, real and complex extensions, degenerate `m = 0` and
`p' = 0` boundary cases, and sign-error / correction results for 3.937 3 and 3.937 4:

* Subsection 6.1: Integral 1 (G&R 3.931 4), extended to `±p'` and
  arbitrary complex `p' : ℂ`.
* Subsection 6.2: Integrals 2 & 3 (G&R 3.932 1 & 3.931 2),
  identifying the `m = 0` boundary error (`0` and `π` instead of `π / 2`) and complex `p' : ℂ`.
* Subsection 6.3: Integral 4 (G&R 3.936 1), verified for all `m : ℕ`
  and complex `p' : ℂ`.
* Subsection 6.4: Integrals 5 & 6 (G&R 3.936 2 & 3.936 3),
  removing the `p' > 0` restriction and extending to complex `p' : ℂ`.
* Subsection 6.5: Integral 7 (G&R 3.936 4), extended to `e^{p cos x}
  sin(p sin x ± m x) = 0` for arbitrary complex `p : ℂ` and `m : ℕ`.
* Subsection 6.6: Integrals 8 & 9 (G&R 3.937 3 & 3.937 4),
  proving the exact `Real.arctan2`/`Complex.arg` formulas, the `p < 0` with odd `m` sign error
  of the original `atan(q / p)` formula, and the three complex-parameter forms.

## Main declarations

* `Papers.arxiv_2307_14546.gr3931_4_half_period`, `gr3931_4_general`: Integral 1.
* `Papers.arxiv_2307_14546.gr3932_1_half_period`, `gr3932_1_exact`, `gr3932_1_pos`,
  `gr3932_1_zero`, `gr3931_2_half_period`, `gr3931_2_exact`, `gr3931_2_pos`,
  `gr3931_2_zero`: Integrals 2 & 3.
* `Papers.arxiv_2307_14546.gr3936_1_half_period`, `gr3936_1`: Integral 4.
* `Papers.arxiv_2307_14546.gr3936_2`, `gr3936_3`: Integrals 5 & 6.
* `Papers.arxiv_2307_14546.gr3936_4`, `gr3936_4_general`: Integral 7.
* `Papers.arxiv_2307_14546.gr3937_3_correct_atan2`, `gr3937_3_correct_arg`,
  `gr3937_4_correct_atan2`, `gr3937_4_correct_arg`, `gr3937_3_old_neg_p`,
  `gr3937_4_old_neg_p`, `gr3937_3_cplx`, `gr3937_4_cplx`: Integrals 8 & 9
  (`\label{eq:3.937_3}`–`\label{eq:3.937_4_cmplx}`).

## Source correspondence

* `main_RCE090123_formatted.tex`:
  - Section 6: Subsections `\label{subsec:3.931_4}` through
    `\label{subsec:3.937_3_4}` and Equations `\label{eq:3.931_4}` through
    `\label{eq:3.937_4_cmplx}`.

## Formalization Notes

None (note in Section 6.2 that the source paper cites G&R Eq. 3.931 2 in prose while labeling it
Integral 3 alongside 3.932 1, and in Section 6.3 writes "whether $p$ is real or complex" meaning
$p'$).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14546

open Complex MeasureTheory Real

/-! ### Helper lemma: mirror symmetry on `[0, π]` vs `[π, 2π]` -/

private lemma integral_two_pi_eq_two_mul_integral_pi (g : ℝ → ℂ) (hg : Continuous g)
    (hsym : ∀ x : ℝ, g (2 * Real.pi - x) = g x) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), g x) = 2 * ∫ x in (0 : ℝ)..Real.pi, g x := by
  have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi), g x) =
      (∫ x in (0 : ℝ)..Real.pi, g x) + ∫ x in Real.pi..(2 * Real.pi), g x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 Real.pi)
      (hg.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hrefl : (∫ x in Real.pi..(2 * Real.pi), g x) = ∫ x in (0 : ℝ)..Real.pi, g x := by
    have hsub := intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    have h1 : (2 * Real.pi - Real.pi : ℝ) = Real.pi := by ring
    have h2 : (2 * Real.pi - 0 : ℝ) = 2 * Real.pi := by ring
    rw [h1, h2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ ↦ hsym x
  rw [hsplit, hrefl, two_mul]

private lemma cos_two_pi_sub_ofReal (x : ℝ) :
    Complex.cos ((2 * Real.pi - x : ℝ) : ℂ) = Complex.cos (x : ℂ) := by
  rw [← Complex.ofReal_cos, Real.cos_two_pi_sub, Complex.ofReal_cos]

private lemma sin_two_pi_sub_ofReal (x : ℝ) :
    Complex.sin ((2 * Real.pi - x : ℝ) : ℂ) = -Complex.sin (x : ℂ) := by
  rw [← Complex.ofReal_sin, Real.sin_two_pi_sub, Complex.ofReal_neg, Complex.ofReal_sin]

/-! ### Subsection 6.1: Integral 1 (G&R 3.931 4) -/

/-- Half-period mirror symmetry for Integral 1 (complex `p'` and both signs `±`). -/
theorem gr3931_4_half_period (s p' : ℂ) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (s * Complex.cos x) * Complex.cos (p' * Complex.sin x)) =
      (1 / 2 : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (s * Complex.cos x) * Complex.cos (p' * Complex.sin x) := by
  have h := integral_two_pi_eq_two_mul_integral_pi
    (fun x : ℝ ↦ Complex.exp (s * Complex.cos x) * Complex.cos (p' * Complex.sin x))
    (by fun_prop) fun x ↦ by
      rw [cos_two_pi_sub_ofReal, sin_two_pi_sub_ofReal, mul_neg, Complex.cos_neg]
  rw [h]
  ring

/-- Generalized Integral 1: holds for any complex `p' : ℂ` and either
sign of `exp(± p' cos x)`, evaluating to `2π` on `[0, 2π]` and `π` on `[0, π]`. -/
theorem gr3931_4_general (s p' : ℂ) (hs : s = p' ∨ s = -p') :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (s * Complex.cos x) * Complex.cos (p' * Complex.sin x)) = 2 * Real.pi ∧
      (∫ x in (0 : ℝ)..Real.pi,
          Complex.exp (s * Complex.cos x) * Complex.cos (p' * Complex.sin x)) = Real.pi := by
  have h2pi : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (s * Complex.cos x) * Complex.cos (p' * Complex.sin x)) = 2 * Real.pi := by
    have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (s * Complex.cos x) * Complex.cos (p' * Complex.sin x)) =
        cosIntegral s 0 0 p' 0 := by
      rw [cosIntegral_def]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp
    rw [heq, cosIntegral_cplx_eq_hypergeometric0F1]
    rcases hs with rfl | rfl
    · have hA1 : cplxParamA1 s 0 0 s = s.re := by rw [cplxParamA1_def]; simp
      have hA2 : cplxParamA2 s 0 0 s = s.re := by rw [cplxParamA2_def]; simp
      have hB1 : cplxParamB1 s 0 0 s = s.im := by rw [cplxParamB1_def]; simp
      have hB2 : cplxParamB2 s 0 0 s = s.im := by rw [cplxParamB2_def]; simp
      have hC1 : cplxParamC1 s 0 0 s = 0 := by rw [cplxParamC1_def]; simp
      have hC2 : cplxParamC2 s 0 0 s = 0 := by rw [cplxParamC2_def]; simp
      have hD1 : cplxParamD1 s 0 0 s = 0 := by rw [cplxParamD1_def]; simp; ring
      have hD2 : cplxParamD2 s 0 0 s = 0 := by rw [cplxParamD2_def]; simp; ring
      rw [hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
      simp [Complex.hypergeometric0F1_zero_right]
      ring
    · have hA1 : cplxParamA1 (-p') 0 0 p' = 0 := by simp [cplxParamA1_def]
      have hA2 : cplxParamA2 (-p') 0 0 p' = 0 := by simp [cplxParamA2_def]
      have hB1 : cplxParamB1 (-p') 0 0 p' = 0 := by simp [cplxParamB1_def]
      have hB2 : cplxParamB2 (-p') 0 0 p' = 0 := by simp [cplxParamB2_def]
      have hC1 : cplxParamC1 (-p') 0 0 p' = 0 := by simp [cplxParamC1_def]
      have hC2 : cplxParamC2 (-p') 0 0 p' = 0 := by simp [cplxParamC2_def]
      have hD1 : cplxParamD1 (-p') 0 0 p' = 0 := by simp [cplxParamD1_def]; ring
      have hD2 : cplxParamD2 (-p') 0 0 p' = 0 := by simp [cplxParamD2_def]; ring
      rw [hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
      simp [Complex.hypergeometric0F1_zero_right]
      ring
  refine ⟨h2pi, ?_⟩
  rw [gr3931_4_half_period, h2pi]
  ring

/-- Real specialization of Integral 1. -/
theorem gr3931_4_real (s p' : ℝ) (hs : s = p' ∨ s = -p') :
    (∫ x in (0 : ℝ)..Real.pi, Real.exp (s * Real.cos x) * Real.cos (p' * Real.sin x)) = Real.pi ∧
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.exp (s * Real.cos x) * Real.cos (p' * Real.sin x)) = Real.pi := by
  have hsC : (s : ℂ) = (p' : ℂ) ∨ (s : ℂ) = -(p' : ℂ) := by
    rcases hs with rfl | rfl <;> simp
  obtain ⟨h2pi, hpi⟩ := gr3931_4_general (s : ℂ) (p' : ℂ) hsC
  have hcpi : ((∫ x in (0 : ℝ)..Real.pi,
      Real.exp (s * Real.cos x) * Real.cos (p' * Real.sin x) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    convert hpi using 2 with x
    push_cast; simp
  have hc2pi : ((∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.exp (s * Real.cos x) * Real.cos (p' * Real.sin x) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    convert h2pi using 2 with x
    push_cast; simp
  have hrpi := Complex.ofReal_injective hcpi
  have hr2pi := Complex.ofReal_injective (by simpa using hc2pi :
    ((∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.exp (s * Real.cos x) * Real.cos (p' * Real.sin x) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ))
  refine ⟨hrpi, ?_⟩
  rw [hr2pi]
  ring

/-! ### Subsection 6.2: Integrals 2 & 3 (G&R 3.932 1 & 3.931 2, `\label{eq:3.932_1}`–`2`) -/

/-- Half-period mirror symmetry for Integral 2 (complex `p' : ℂ`, `m : ℕ`). -/
theorem gr3932_1_half_period (p' : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.sin (p' * Complex.sin x) *
          Complex.sin (m * x)) =
      (1 / 2 : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p' * Complex.cos x) * Complex.sin (p' * Complex.sin x) *
          Complex.sin (m * x) := by
  have h := integral_two_pi_eq_two_mul_integral_pi
    (fun x : ℝ ↦ Complex.exp (p' * Complex.cos x) * Complex.sin (p' * Complex.sin x) *
      Complex.sin (m * x))
    (by fun_prop) fun x ↦ by
      have hsinm : Complex.sin ((m : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ)) =
          -Complex.sin ((m : ℂ) * (x : ℂ)) := by
        rw [show (m : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ) =
            ((m * (2 * Real.pi) - m * x : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin, Real.sin_sub]
        have h2m : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
        have hc2m : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
          rw [h2m, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]
        have hs2m : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
          rw [h2m, Real.sin_nat_mul_pi]
        rw [hs2m, hc2m, zero_mul, one_mul, zero_sub, Complex.ofReal_neg, Complex.ofReal_sin]
        push_cast; rfl
      rw [cos_two_pi_sub_ofReal, sin_two_pi_sub_ofReal, mul_neg, Complex.sin_neg, hsinm]
      ring
  rw [h]
  ring

/-- Half-period mirror symmetry for Integral 3 (complex `p' : ℂ`, `m : ℕ`). -/
theorem gr3931_2_half_period (p' : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x) *
          Complex.cos (m * x)) =
      (1 / 2 : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x) *
          Complex.cos (m * x) := by
  have h := integral_two_pi_eq_two_mul_integral_pi
    (fun x : ℝ ↦ Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x) *
      Complex.cos (m * x))
    (by fun_prop) fun x ↦ by
      have hcosm : Complex.cos ((m : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ)) =
          Complex.cos ((m : ℂ) * (x : ℂ)) := by
        rw [show (m : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ) =
            ((m * (2 * Real.pi) - m * x : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos, Real.cos_sub]
        have h2m : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
        have hc2m : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
          rw [h2m, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]
        have hs2m : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
          rw [h2m, Real.sin_nat_mul_pi]
        rw [hs2m, hc2m, one_mul, zero_mul, add_zero, Complex.ofReal_cos]
        push_cast; rfl
      rw [cos_two_pi_sub_ofReal, sin_two_pi_sub_ofReal, hcosm, mul_neg, Complex.cos_neg]
  rw [h]
  ring

private lemma cosIntegral_p'_p'_eq (p' : ℂ) (m : ℕ) :
    cosIntegral p' 0 0 p' m = 2 * Real.pi * p' ^ m / (m.factorial : ℂ) := by
  rw [cosIntegral_cplx_eq_hypergeometric0F1]
  have hA1 : cplxParamA1 p' 0 0 p' = p'.re := by rw [cplxParamA1_def]; simp
  have hA2 : cplxParamA2 p' 0 0 p' = p'.re := by rw [cplxParamA2_def]; simp
  have hB1 : cplxParamB1 p' 0 0 p' = p'.im := by rw [cplxParamB1_def]; simp
  have hB2 : cplxParamB2 p' 0 0 p' = p'.im := by rw [cplxParamB2_def]; simp
  have hC1 : cplxParamC1 p' 0 0 p' = 0 := by rw [cplxParamC1_def]; simp
  have hC2 : cplxParamC2 p' 0 0 p' = 0 := by rw [cplxParamC2_def]; simp
  have hD1 : cplxParamD1 p' 0 0 p' = 0 := by rw [cplxParamD1_def]; simp; ring
  have hD2 : cplxParamD2 p' 0 0 p' = 0 := by rw [cplxParamD2_def]; simp; ring
  rw [hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
  have hp : (p'.re : ℂ) + I * (p'.im : ℂ) = p' := by apply Complex.ext <;> simp
  rw [hp]
  simp only [ofReal_zero, mul_zero, add_zero, Complex.hypergeometric0F1_zero_right, mul_one]
  ring

private lemma cosIntegral_p'_neg_p'_eq (p' : ℂ) (m : ℕ) :
    cosIntegral p' 0 0 (-p') m = if m = 0 then 2 * Real.pi else 0 := by
  rw [cosIntegral_cplx_eq_hypergeometric0F1]
  have hA1 : cplxParamA1 p' 0 0 (-p') = 0 := by simp [cplxParamA1_def]
  have hA2 : cplxParamA2 p' 0 0 (-p') = 0 := by simp [cplxParamA2_def]
  have hB1 : cplxParamB1 p' 0 0 (-p') = 0 := by simp [cplxParamB1_def]
  have hB2 : cplxParamB2 p' 0 0 (-p') = 0 := by simp [cplxParamB2_def]
  have hC1 : cplxParamC1 p' 0 0 (-p') = 0 := by simp [cplxParamC1_def]
  have hC2 : cplxParamC2 p' 0 0 (-p') = 0 := by simp [cplxParamC2_def]
  have hD1 : cplxParamD1 p' 0 0 (-p') = 0 := by simp [cplxParamD1_def]; ring
  have hD2 : cplxParamD2 p' 0 0 (-p') = 0 := by simp [cplxParamD2_def]; ring
  rw [hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Complex.hypergeometric0F1_zero_right]; ring
  · simp [hm.ne']

/-- Exact evaluation of Integral 2 (G&R 3.932 1) for all complex `p' : ℂ` and `m : ℕ`:
equals `π p'^m / (2 m!)` when `m > 0`, and `0` when `m = 0`. -/
theorem gr3932_1_exact (p' : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.sin (p' * Complex.sin x) *
          Complex.sin (m * x)) =
      if m = 0 then 0 else Real.pi * p' ^ m / (2 * (m.factorial : ℂ)) := by
  rw [gr3932_1_half_period]
  have htrig : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p' * Complex.cos x) * Complex.sin (p' * Complex.sin x) *
          Complex.sin (m * x)) =
      (1 / 2 : ℂ) * (cosIntegral p' 0 0 p' m - cosIntegral p' 0 0 (-p') m) := by
    rw [cosIntegral_def, cosIntegral_def,
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp (p' * Complex.cos x + 0 * Complex.sin x) *
              Complex.cos (0 * Complex.cos x + p' * Complex.sin x - m * x)).intervalIntegrable
          0 (2 * Real.pi))
        ((by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp (p' * Complex.cos x + 0 * Complex.sin x) *
              Complex.cos (0 * Complex.cos x + (-p') * Complex.sin x - m * x)).intervalIntegrable
          0 (2 * Real.pi)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hprod : Complex.sin (p' * Complex.sin x) * Complex.sin (m * x) =
        (Complex.cos (p' * Complex.sin x - m * x) -
          Complex.cos (p' * Complex.sin x + m * x)) / 2 := by
      rw [Complex.cos_sub, Complex.cos_add]; ring
    simp only [zero_mul, add_zero, zero_add, neg_mul]
    rw [mul_assoc, hprod,
      show -(p' * Complex.sin x) - m * x = -(p' * Complex.sin x + m * x) by ring,
      Complex.cos_neg]
    ring
  rw [htrig, cosIntegral_p'_p'_eq, cosIntegral_p'_neg_p'_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [hm.ne']; ring

/-- Integral 2 for `m > 0`. -/
theorem gr3932_1_pos (p' : ℂ) {m : ℕ} (hm : 0 < m) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.sin (p' * Complex.sin x) *
          Complex.sin (m * x)) =
      Real.pi * p' ^ m / (2 * (m.factorial : ℂ)) := by
  rw [gr3932_1_exact, ite_eq_right (fun h ↦ absurd h hm.ne')]

/-- Integral 2 at `m = 0` gives `0` (refuting the uncorrected `π / 2` formula at `m = 0`). -/
theorem gr3932_1_zero (p' : ℂ) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.sin (p' * Complex.sin x) *
          Complex.sin ((0 : ℕ) * x)) = 0 := by
  simp

/-- Exact evaluation of Integral 3 (G&R 3.931 2) for all complex `p' : ℂ` and `m : ℕ`:
equals `π p'^m / (2 m!)` when `m > 0`, and `π` when `m = 0`. -/
theorem gr3931_2_exact (p' : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x) *
          Complex.cos (m * x)) =
      if m = 0 then (Real.pi : ℂ) else Real.pi * p' ^ m / (2 * (m.factorial : ℂ)) := by
  rw [gr3931_2_half_period]
  have htrig : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x) *
          Complex.cos (m * x)) =
      (1 / 2 : ℂ) * (cosIntegral p' 0 0 p' m + cosIntegral p' 0 0 (-p') m) := by
    rw [cosIntegral_def, cosIntegral_def,
      ← intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp (p' * Complex.cos x + 0 * Complex.sin x) *
              Complex.cos (0 * Complex.cos x + p' * Complex.sin x - m * x)).intervalIntegrable
          0 (2 * Real.pi))
        ((by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp (p' * Complex.cos x + 0 * Complex.sin x) *
              Complex.cos (0 * Complex.cos x + (-p') * Complex.sin x - m * x)).intervalIntegrable
          0 (2 * Real.pi)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hprod : Complex.cos (p' * Complex.sin x) * Complex.cos (m * x) =
        (Complex.cos (p' * Complex.sin x - m * x) +
          Complex.cos (p' * Complex.sin x + m * x)) / 2 := by
      rw [Complex.cos_sub, Complex.cos_add]; ring
    simp only [zero_mul, add_zero, zero_add, neg_mul]
    rw [mul_assoc, hprod,
      show -(p' * Complex.sin x) - m * x = -(p' * Complex.sin x + m * x) by ring,
      Complex.cos_neg]
    ring
  rw [htrig, cosIntegral_p'_p'_eq, cosIntegral_p'_neg_p'_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; ring
  · simp [hm.ne']; ring

/-- Integral 3 for `m > 0`. -/
theorem gr3931_2_pos (p' : ℂ) {m : ℕ} (hm : 0 < m) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x) *
          Complex.cos (m * x)) =
      Real.pi * p' ^ m / (2 * (m.factorial : ℂ)) := by
  rw [gr3931_2_exact, ite_eq_right (fun h ↦ absurd h hm.ne')]

/-- Integral 3 at `m = 0` reduces to Integral 1 and equals `π ≠ π / 2`. -/
theorem gr3931_2_zero (p' : ℂ) :
    (∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x) *
          Complex.cos ((0 : ℕ) * x)) = Real.pi := by
  simpa using gr3931_2_exact p' 0

/-! ### Subsection 6.3: Integral 4 (G&R 3.936 1) -/

/-- Half-period mirror symmetry for Integral 4 (complex `p' : ℂ`, `m : ℕ`). -/
theorem gr3936_1_half_period (p' : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x - m * x)) =
      2 * ∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x - m * x) := by
  refine integral_two_pi_eq_two_mul_integral_pi _ (by fun_prop) fun x ↦ ?_
  have hcos : Complex.cos ((2 * Real.pi - x : ℝ) : ℂ) = Complex.cos (x : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_two_pi_sub, Complex.ofReal_cos]
  have hsin : Complex.sin ((2 * Real.pi - x : ℝ) : ℂ) = -Complex.sin (x : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_two_pi_sub, Complex.ofReal_neg, Complex.ofReal_sin]
  have harg : p' * (-Complex.sin (x : ℂ)) - (m : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ) =
      -(p' * Complex.sin (x : ℂ) - (m : ℂ) * (x : ℂ)) - ((m * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcos, hsin, harg, Complex.cos_sub]
  have h2m : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
  have hsm : Complex.sin ((m * (2 * Real.pi) : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, h2m, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  have hcm : Complex.cos ((m * (2 * Real.pi) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_cos, h2m, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow,
      Complex.ofReal_one]
  rw [hsm, hcm, Complex.cos_neg]
  ring

/-- Integral 4 (G&R 3.936 1): verified for all `m : ℕ` and `p' : ℂ`. -/
theorem gr3936_1 (p' : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x - m * x)) =
      2 * Real.pi * p' ^ m / (m.factorial : ℂ) := by
  have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (p' * Complex.cos x) * Complex.cos (p' * Complex.sin x - m * x)) =
      cosIntegral p' 0 0 p' m := by
    rw [cosIntegral_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp
  rw [heq, cosIntegral_p'_p'_eq]

/-! ### Subsection 6.4: Integrals 5 & 6 (G&R 3.936 2 & 3.936 3, `\label{eq:3.936_2}`–`3`) -/

/-- Integral 5 (G&R 3.936 2): valid for all `m : ℕ` and all `p' : ℂ`
without the `p' > 0` restriction. -/
theorem gr3936_2 (p' : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p' * Complex.sin x) * Complex.sin (p' * Complex.cos x + m * x)) =
      (2 * Real.pi * p' ^ m / (m.factorial : ℂ)) * Complex.sin (m * Real.pi / 2) := by
  have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (p' * Complex.sin x) * Complex.sin (p' * Complex.cos x + m * x)) =
      -sinIntegral 0 p' (-p') 0 m := by
    rw [sinIntegral_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [zero_mul, zero_add, add_zero, neg_mul]
    rw [show -(p' * Complex.cos x) - m * x = -(p' * Complex.cos x + m * x) by ring,
      Complex.sin_neg]
    ring
  rw [heq, sinIntegral_cplx_eq_hypergeometric0F1]
  have hA1 : cplxParamA1 0 p' (-p') 0 = -p'.im := by rw [cplxParamA1_def]; simp; ring
  have hA2 : cplxParamA2 0 p' (-p') 0 = p'.im := by rw [cplxParamA2_def]; simp
  have hB1 : cplxParamB1 0 p' (-p') 0 = p'.re := by rw [cplxParamB1_def]; simp
  have hB2 : cplxParamB2 0 p' (-p') 0 = -p'.re := by rw [cplxParamB2_def]; simp; ring
  have hC1 : cplxParamC1 0 p' (-p') 0 = 0 := by rw [cplxParamC1_def]; simp
  have hC2 : cplxParamC2 0 p' (-p') 0 = 0 := by rw [cplxParamC2_def]; simp
  have hD1 : cplxParamD1 0 p' (-p') 0 = 0 := by rw [cplxParamD1_def]; simp; ring
  have hD2 : cplxParamD2 0 p' (-p') 0 = 0 := by rw [cplxParamD2_def]; simp; ring
  rw [hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
  have hp : (p'.re : ℂ) + I * (p'.im : ℂ) = p' := by apply Complex.ext <;> simp
  have h1 : ((-p'.im : ℝ) : ℂ) + I * (p'.re : ℂ) = I * p' := by
    conv_rhs => rw [← hp]
    push_cast; ring_nf; simp only [I_sq]; ring
  have h2 : (p'.im : ℂ) + I * ((-p'.re : ℝ) : ℂ) = (-I) * p' := by
    conv_rhs => rw [← hp]
    push_cast; ring_nf; simp only [I_sq]; ring
  rw [h1, h2]
  simp only [ofReal_zero, mul_zero, add_zero, Complex.hypergeometric0F1_zero_right, mul_one]
  set θ : ℂ := (m : ℂ) * Real.pi / 2
  have hsin_def : Complex.sin θ = (Complex.exp (-θ * I) - Complex.exp (θ * I)) * I / 2 := rfl
  have hI_exp : Complex.exp (θ * I) = I ^ m := by
    rw [show θ * I = (m : ℂ) * (Real.pi / 2 * I) by dsimp only [θ]; ring,
      Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have hI_neg_exp : Complex.exp (-θ * I) = (-I) ^ m := by
    rw [show -θ * I = (m : ℂ) * (-(Real.pi / 2 * I)) by dsimp only [θ]; ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hsin_def, hI_exp, hI_neg_exp, mul_pow, mul_pow,
    show (-I : ℂ) ^ m = (-1 : ℂ) ^ m * I ^ m by rw [← mul_pow]; ring]
  have hI : I ≠ 0 := I_ne_zero
  field_simp [hI]
  ring

/-- Integral 6 (G&R 3.936 3): valid for all `m : ℕ` and all `p' : ℂ`
without the `p' > 0` restriction. -/
theorem gr3936_3 (p' : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p' * Complex.sin x) * Complex.cos (p' * Complex.cos x + m * x)) =
      (2 * Real.pi * p' ^ m / (m.factorial : ℂ)) * Complex.cos (m * Real.pi / 2) := by
  have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (p' * Complex.sin x) * Complex.cos (p' * Complex.cos x + m * x)) =
      cosIntegral 0 p' (-p') 0 m := by
    rw [cosIntegral_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [zero_mul, zero_add, add_zero, neg_mul]
    rw [show -(p' * Complex.cos x) - m * x = -(p' * Complex.cos x + m * x) by ring,
      Complex.cos_neg]
  rw [heq, cosIntegral_cplx_eq_hypergeometric0F1]
  have hA1 : cplxParamA1 0 p' (-p') 0 = -p'.im := by rw [cplxParamA1_def]; simp; ring
  have hA2 : cplxParamA2 0 p' (-p') 0 = p'.im := by rw [cplxParamA2_def]; simp
  have hB1 : cplxParamB1 0 p' (-p') 0 = p'.re := by rw [cplxParamB1_def]; simp
  have hB2 : cplxParamB2 0 p' (-p') 0 = -p'.re := by rw [cplxParamB2_def]; simp; ring
  have hC1 : cplxParamC1 0 p' (-p') 0 = 0 := by rw [cplxParamC1_def]; simp
  have hC2 : cplxParamC2 0 p' (-p') 0 = 0 := by rw [cplxParamC2_def]; simp
  have hD1 : cplxParamD1 0 p' (-p') 0 = 0 := by rw [cplxParamD1_def]; simp; ring
  have hD2 : cplxParamD2 0 p' (-p') 0 = 0 := by rw [cplxParamD2_def]; simp; ring
  rw [hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
  have hp : (p'.re : ℂ) + I * (p'.im : ℂ) = p' := by apply Complex.ext <;> simp
  have h1 : ((-p'.im : ℝ) : ℂ) + I * (p'.re : ℂ) = I * p' := by
    conv_rhs => rw [← hp]
    push_cast; ring_nf; simp only [I_sq]; ring
  have h2 : (p'.im : ℂ) + I * ((-p'.re : ℝ) : ℂ) = (-I) * p' := by
    conv_rhs => rw [← hp]
    push_cast; ring_nf; simp only [I_sq]; ring
  rw [h1, h2]
  simp only [ofReal_zero, mul_zero, add_zero, Complex.hypergeometric0F1_zero_right, mul_one]
  set θ : ℂ := (m : ℂ) * Real.pi / 2
  have hcos_def : Complex.cos θ = (Complex.exp (θ * I) + Complex.exp (-θ * I)) / 2 := rfl
  have hI_exp : Complex.exp (θ * I) = I ^ m := by
    rw [show θ * I = (m : ℂ) * (Real.pi / 2 * I) by dsimp only [θ]; ring,
      Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have hI_neg_exp : Complex.exp (-θ * I) = (-I) ^ m := by
    rw [show -θ * I = (m : ℂ) * (-(Real.pi / 2 * I)) by dsimp only [θ]; ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hcos_def, hI_exp, hI_neg_exp, mul_pow, mul_pow,
    show (-I : ℂ) ^ m = (-1 : ℂ) ^ m * I ^ m by rw [← mul_pow]; ring]
  ring

/-! ### Subsection 6.5: Integral 7 (G&R 3.936 4) -/

/-- Generalized Integral 7:
`∫₀^{2π} exp(p cos x) sin(p sin x ± m x) dx = 0` for all complex `p : ℂ` and `m : ℕ`. -/
theorem gr3936_4_general (p : ℂ) (m : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x) * Complex.sin (p * Complex.sin x + s * m * x)) = 0 := by
  rcases hs with rfl | rfl
  · have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x) *
          Complex.sin (p * Complex.sin x + (1 : ℝ) * m * x)) =
        -sinIntegral p 0 0 (-p) m := by
      rw [sinIntegral_def, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [ofReal_one, one_mul, zero_mul, add_zero, zero_add, neg_mul]
      rw [show p * Complex.sin x + (m : ℂ) * x = -(-(p * Complex.sin x) - (m : ℂ) * x) by ring,
        Complex.sin_neg]
      ring
    rw [heq, sinIntegral_cplx_eq_hypergeometric0F1]
    have hA : cplxParamA1 p 0 0 (-p) = cplxParamA2 p 0 0 (-p) := by
      simp [cplxParamA1_def, cplxParamA2_def]
    have hB : cplxParamB1 p 0 0 (-p) = cplxParamB2 p 0 0 (-p) := by
      simp [cplxParamB1_def, cplxParamB2_def]
    have hC : cplxParamC1 p 0 0 (-p) = cplxParamC2 p 0 0 (-p) := by
      simp [cplxParamC1_def, cplxParamC2_def]
    have hD : cplxParamD1 p 0 0 (-p) = cplxParamD2 p 0 0 (-p) := by
      simp [cplxParamD1_def, cplxParamD2_def]
    rw [hA, hB, hC, hD, sub_self, mul_zero, neg_zero]
  · have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x) *
          Complex.sin (p * Complex.sin x + (-1 : ℝ) * m * x)) =
        sinIntegral p 0 0 p m := by
      rw [sinIntegral_def]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [sub_eq_add_neg]
    rw [heq, sinIntegral_cplx_eq_hypergeometric0F1]
    have hA : cplxParamA1 p 0 0 p = cplxParamA2 p 0 0 p := by
      simp [cplxParamA1_def, cplxParamA2_def]
    have hB : cplxParamB1 p 0 0 p = cplxParamB2 p 0 0 p := by
      simp [cplxParamB1_def, cplxParamB2_def]
    have hC : cplxParamC1 p 0 0 p = cplxParamC2 p 0 0 p := by
      simp [cplxParamC1_def, cplxParamC2_def]
    have hD : cplxParamD1 p 0 0 p = cplxParamD2 p 0 0 p := by
      simp [cplxParamD1_def, cplxParamD2_def]
    rw [hA, hB, hC, hD, sub_self, mul_zero]

/-- Original Integral 7 (G&R 3.936 4):
`∫₀^{2π} exp(cos x) sin(m x - sin x) dx = 0`. -/
theorem gr3936_4 (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.cos x) * Complex.sin (m * x - Complex.sin x)) = 0 := by
  have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.cos x) * Complex.sin (m * x - Complex.sin x)) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((1 : ℂ) * Complex.cos x) *
          Complex.sin ((1 : ℂ) * Complex.sin x + (-1 : ℝ) * m * x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [one_mul, ofReal_neg, ofReal_one, neg_mul]
    rw [show (m : ℂ) * x - Complex.sin x = -(Complex.sin x + -((m : ℂ) * x)) by ring,
      Complex.sin_neg]
    ring
  rw [heq, gr3936_4_general 1 m (-1) (Or.inr rfl), neg_zero]

/-- Reversed-sign Integral 7:
`∫₀^{2π} exp(p cos x) sin(m x - p sin x) dx = 0` for all `p : ℂ` and `m : ℕ`. -/
theorem gr3936_4_rev (p : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x) * Complex.sin (m * x - p * Complex.sin x)) = 0 := by
  have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (p * Complex.cos x) * Complex.sin (m * x - p * Complex.sin x)) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x) *
          Complex.sin (p * Complex.sin x + (-1 : ℝ) * m * x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [ofReal_neg, ofReal_one, neg_mul]
    rw [show (m : ℂ) * x - p * Complex.sin x = -(p * Complex.sin x + -((m : ℂ) * x)) by ring,
      Complex.sin_neg]
    ring
  rw [heq, gr3936_4_general p m (-1) (Or.inr rfl), neg_zero]

/-! ### Subsection 6.6: Integrals 8 & 9 (G&R 3.937 3 & 3.937 4, `\label{eq:3.937_3}`–`4`) -/

/-- Complex-parameter Integral 8 (`\label{eq:3.937_3_cmplx_v1}` & `\label{eq:3.937_3_cmplx_v3}`):
equals `(i π / m!) [(p - i q)^m - (p + i q)^m]`. -/
theorem gr3937_3_cplx (p q : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x + q * Complex.sin x) *
          Complex.sin (q * Complex.cos x - p * Complex.sin x + m * x)) =
      (I * Real.pi / (m.factorial : ℂ)) * ((p - I * q) ^ m - (p + I * q) ^ m) := by
  have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (p * Complex.cos x + q * Complex.sin x) *
        Complex.sin (q * Complex.cos x - p * Complex.sin x + m * x)) =
      -sinIntegral p q (-q) p m := by
    rw [sinIntegral_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show q * Complex.cos x - p * Complex.sin x + (m : ℂ) * x =
      -((-q) * Complex.cos x + p * Complex.sin x - (m : ℂ) * x) by ring, Complex.sin_neg]
    ring
  rw [heq, sinIntegral_cplx_eq_hypergeometric0F1]
  have hp : (p.re : ℂ) + I * (p.im : ℂ) = p := by apply Complex.ext <;> simp
  have hq : (q.re : ℂ) + I * (q.im : ℂ) = q := by apply Complex.ext <;> simp
  have h1 : ((cplxParamA1 p q (-q) p : ℂ) + I * (cplxParamB1 p q (-q) p : ℂ)) = p + I * q := by
    rw [cplxParamA1_def, cplxParamB1_def]
    simp only [Complex.neg_re, Complex.neg_im]
    conv_rhs => rw [← hp, ← hq]
    push_cast; ring_nf; simp only [I_sq]; ring
  have h2 : ((cplxParamA2 p q (-q) p : ℂ) + I * (cplxParamB2 p q (-q) p : ℂ)) = p - I * q := by
    rw [cplxParamA2_def, cplxParamB2_def]
    simp only [Complex.neg_re, Complex.neg_im]
    conv_rhs => rw [← hp, ← hq]
    push_cast; ring_nf; simp only [I_sq]; ring
  have hC1 : cplxParamC1 p q (-q) p = 0 := by
    rw [cplxParamC1_def]; simp only [Complex.neg_re, Complex.neg_im]; ring
  have hC2 : cplxParamC2 p q (-q) p = 0 := by
    rw [cplxParamC2_def]; simp only [Complex.neg_re, Complex.neg_im]; ring
  have hD1 : cplxParamD1 p q (-q) p = 0 := by
    rw [cplxParamD1_def]; simp only [Complex.neg_re, Complex.neg_im]; ring
  have hD2 : cplxParamD2 p q (-q) p = 0 := by
    rw [cplxParamD2_def]; simp only [Complex.neg_re, Complex.neg_im]; ring
  rw [h1, h2, hC1, hC2, hD1, hD2]
  simp only [ofReal_zero, mul_zero, add_zero, Complex.hypergeometric0F1_zero_right, mul_one]
  ring

/-- Complex-parameter Integral 9 (`\label{eq:3.937_4_cmplx_v1}` & `\label{eq:3.937_4_cmplx_v3}`):
equals `(π / m!) [(p - i q)^m + (p + i q)^m]`. -/
theorem gr3937_4_cplx (p q : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x + q * Complex.sin x) *
          Complex.cos (q * Complex.cos x - p * Complex.sin x + m * x)) =
      (Real.pi / (m.factorial : ℂ)) * ((p - I * q) ^ m + (p + I * q) ^ m) := by
  have heq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (p * Complex.cos x + q * Complex.sin x) *
        Complex.cos (q * Complex.cos x - p * Complex.sin x + m * x)) =
      cosIntegral p q (-q) p m := by
    rw [cosIntegral_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show q * Complex.cos x - p * Complex.sin x + (m : ℂ) * x =
      -((-q) * Complex.cos x + p * Complex.sin x - (m : ℂ) * x) by ring, Complex.cos_neg]
  rw [heq, cosIntegral_cplx_eq_hypergeometric0F1]
  have hp : (p.re : ℂ) + I * (p.im : ℂ) = p := by apply Complex.ext <;> simp
  have hq : (q.re : ℂ) + I * (q.im : ℂ) = q := by apply Complex.ext <;> simp
  have h1 : ((cplxParamA1 p q (-q) p : ℂ) + I * (cplxParamB1 p q (-q) p : ℂ)) = p + I * q := by
    rw [cplxParamA1_def, cplxParamB1_def]
    simp only [Complex.neg_re, Complex.neg_im]
    conv_rhs => rw [← hp, ← hq]
    push_cast; ring_nf; simp only [I_sq]; ring
  have h2 : ((cplxParamA2 p q (-q) p : ℂ) + I * (cplxParamB2 p q (-q) p : ℂ)) = p - I * q := by
    rw [cplxParamA2_def, cplxParamB2_def]
    simp only [Complex.neg_re, Complex.neg_im]
    conv_rhs => rw [← hp, ← hq]
    push_cast; ring_nf; simp only [I_sq]; ring
  have hC1 : cplxParamC1 p q (-q) p = 0 := by
    rw [cplxParamC1_def]; simp only [Complex.neg_re, Complex.neg_im]; ring
  have hC2 : cplxParamC2 p q (-q) p = 0 := by
    rw [cplxParamC2_def]; simp only [Complex.neg_re, Complex.neg_im]; ring
  have hD1 : cplxParamD1 p q (-q) p = 0 := by
    rw [cplxParamD1_def]; simp only [Complex.neg_re, Complex.neg_im]; ring
  have hD2 : cplxParamD2 p q (-q) p = 0 := by
    rw [cplxParamD2_def]; simp only [Complex.neg_re, Complex.neg_im]; ring
  rw [h1, h2, hC1, hC2, hD1, hD2]
  simp only [ofReal_zero, mul_zero, add_zero, Complex.hypergeometric0F1_zero_right, mul_one]
  ring

private lemma norm_ofReal_add_I_mul_rpow (p q : ℝ) (m : ℕ) :
    ((‖(p : ℂ) + I * (q : ℂ)‖ : ℝ) ^ m : ℝ) = (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) := by
  have hnorm : ‖(p : ℂ) + I * (q : ℂ)‖ = Real.sqrt (p ^ 2 + q ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  rw [hnorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma ofReal_add_I_mul_pow_polar (x y : ℝ) (m : ℕ) :
    ((x : ℂ) + I * (y : ℂ)) ^ m =
      (((x ^ 2 + y ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (I * (m : ℂ) * Complex.arg ((x : ℂ) + I * (y : ℂ))) := by
  set z : ℂ := (x : ℂ) + I * (y : ℂ)
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow, ← Complex.ofReal_pow, norm_ofReal_add_I_mul_rpow, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- Polar complex-parameter Integral 8. -/
theorem gr3937_3_cplx_polar (p q : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x + q * Complex.sin x) *
          Complex.sin (q * Complex.cos x - p * Complex.sin x + m * x)) =
      (I * Real.pi / (m.factorial : ℂ)) *
        (((((p.re + q.im) ^ 2 + (p.im - q.re) ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (I * (m : ℂ) *
              Complex.arg (((p.re + q.im : ℝ) : ℂ) + I * ((p.im - q.re : ℝ) : ℂ))) -
          ((((p.re - q.im) ^ 2 + (p.im + q.re) ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (I * (m : ℂ) *
              Complex.arg (((p.re - q.im : ℝ) : ℂ) + I * ((p.im + q.re : ℝ) : ℂ)))) := by
  rw [gr3937_3_cplx, ← ofReal_add_I_mul_pow_polar, ← ofReal_add_I_mul_pow_polar]
  have hp : (p.re : ℂ) + I * (p.im : ℂ) = p := by apply Complex.ext <;> simp
  have hq : (q.re : ℂ) + I * (q.im : ℂ) = q := by apply Complex.ext <;> simp
  have h1 : (((p.re + q.im : ℝ) : ℂ) + I * ((p.im - q.re : ℝ) : ℂ)) = p - I * q := by
    conv_rhs => rw [← hp, ← hq]
    push_cast; ring_nf; simp only [I_sq]; ring
  have h2 : (((p.re - q.im : ℝ) : ℂ) + I * ((p.im + q.re : ℝ) : ℂ)) = p + I * q := by
    conv_rhs => rw [← hp, ← hq]
    push_cast; ring_nf; simp only [I_sq]; ring
  rw [h1, h2]

/-- Polar complex-parameter Integral 9. -/
theorem gr3937_4_cplx_polar (p q : ℂ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x + q * Complex.sin x) *
          Complex.cos (q * Complex.cos x - p * Complex.sin x + m * x)) =
      (Real.pi / (m.factorial : ℂ)) *
        (((((p.re + q.im) ^ 2 + (p.im - q.re) ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (I * (m : ℂ) *
              Complex.arg (((p.re + q.im : ℝ) : ℂ) + I * ((p.im - q.re : ℝ) : ℂ))) +
          ((((p.re - q.im) ^ 2 + (p.im + q.re) ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (I * (m : ℂ) *
              Complex.arg (((p.re - q.im : ℝ) : ℂ) + I * ((p.im + q.re : ℝ) : ℂ)))) := by
  rw [gr3937_4_cplx, ← ofReal_add_I_mul_pow_polar, ← ofReal_add_I_mul_pow_polar]
  have hp : (p.re : ℂ) + I * (p.im : ℂ) = p := by apply Complex.ext <;> simp
  have hq : (q.re : ℂ) + I * (q.im : ℂ) = q := by apply Complex.ext <;> simp
  have h1 : (((p.re + q.im : ℝ) : ℂ) + I * ((p.im - q.re : ℝ) : ℂ)) = p - I * q := by
    conv_rhs => rw [← hp, ← hq]
    push_cast; ring_nf; simp only [I_sq]; ring
  have h2 : (((p.re - q.im : ℝ) : ℂ) + I * ((p.im + q.re : ℝ) : ℂ)) = p + I * q := by
    conv_rhs => rw [← hp, ← hq]
    push_cast; ring_nf; simp only [I_sq]; ring
  rw [h1, h2]

private lemma ofReal_add_I_mul_pow_sub_conj (p q : ℝ) (m : ℕ) :
    (((p : ℂ) + I * (q : ℂ)) ^ m - ((p : ℂ) - I * (q : ℂ)) ^ m) =
      2 * I * (((p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
        Real.sin ((m : ℝ) * Complex.arg ((p : ℂ) + I * (q : ℂ))) : ℝ) : ℂ) := by
  set z : ℂ := (p : ℂ) + I * (q : ℂ)
  have hconj : (p : ℂ) - I * (q : ℂ) = starRingEnd ℂ z := by
    dsimp only [z]
    simp [sub_eq_add_neg]
  rw [hconj, ← map_pow, Complex.sub_conj]
  have hpolar : z ^ m = ((‖z‖ ^ m : ℝ) : ℂ) *
      Complex.exp ((((m : ℝ) * Complex.arg z : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hre_im : (z ^ m).im = (‖z‖ ^ m : ℝ) * Real.sin ((m : ℝ) * Complex.arg z) := by
    rw [hpolar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hre_im, norm_ofReal_add_I_mul_rpow]
  push_cast
  ring

private lemma ofReal_add_I_mul_pow_add_conj (p q : ℝ) (m : ℕ) :
    (((p : ℂ) + I * (q : ℂ)) ^ m + ((p : ℂ) - I * (q : ℂ)) ^ m) =
      2 * (((p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
        Real.cos ((m : ℝ) * Complex.arg ((p : ℂ) + I * (q : ℂ))) : ℝ) : ℂ) := by
  set z : ℂ := (p : ℂ) + I * (q : ℂ)
  have hconj : (p : ℂ) - I * (q : ℂ) = starRingEnd ℂ z := by
    dsimp only [z]
    simp [sub_eq_add_neg]
  rw [hconj, ← map_pow, Complex.add_conj]
  have hpolar : z ^ m = ((‖z‖ ^ m : ℝ) : ℂ) *
      Complex.exp ((((m : ℝ) * Complex.arg z : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hre_val : (z ^ m).re = (‖z‖ ^ m : ℝ) * Real.cos ((m : ℝ) * Complex.arg z) := by
    rw [hpolar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hre_val, norm_ofReal_add_I_mul_rpow]
  push_cast
  ring

/-- Corrected real-parameter Integral 8 via `Complex.arg (p + i q)`: valid for all `p, q : ℝ`
and `m : ℕ`, including `p ≤ 0`. -/
theorem gr3937_3_correct_arg (p q : ℝ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.exp (p * Real.cos x + q * Real.sin x) *
          Real.sin (q * Real.cos x - p * Real.sin x + m * x)) =
      (2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
        Real.sin ((m : ℝ) * Complex.arg ((p : ℂ) + I * (q : ℂ))) := by
  apply Complex.ofReal_injective
  have hcast :
      (((∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.exp (p * Real.cos x + q * Real.sin x) *
            Real.sin (q * Real.cos x - p * Real.sin x + m * x)) : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((p : ℂ) * Complex.cos x + (q : ℂ) * Complex.sin x) *
            Complex.sin ((q : ℂ) * Complex.cos x - (p : ℂ) * Complex.sin x + m * x) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Complex.ofReal_exp, Complex.ofReal_sin, Complex.ofReal_cos]
  have hneg : ((p : ℂ) - I * (q : ℂ)) ^ m - ((p : ℂ) + I * (q : ℂ)) ^ m =
      -(((p : ℂ) + I * (q : ℂ)) ^ m - ((p : ℂ) - I * (q : ℂ)) ^ m) := by ring
  rw [hcast, gr3937_3_cplx, hneg, ofReal_add_I_mul_pow_sub_conj]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

/-- Corrected real-parameter Integral 8 using `Real.arctan2 q p`. -/
theorem gr3937_3_correct_atan2 (p q : ℝ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.exp (p * Real.cos x + q * Real.sin x) *
          Real.sin (q * Real.cos x - p * Real.sin x + m * x)) =
      (2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
        Real.sin ((m : ℝ) * Real.arctan2 q p) := by
  rw [gr3937_3_correct_arg, Real.arctan2_def, mul_comm I (q : ℂ)]

/-- Corrected real-parameter Integral 9 via `Complex.arg (p + i q)`: valid for all `p, q : ℝ`
and `m : ℕ`, including `p ≤ 0`. -/
theorem gr3937_4_correct_arg (p q : ℝ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.exp (p * Real.cos x + q * Real.sin x) *
          Real.cos (q * Real.cos x - p * Real.sin x + m * x)) =
      (2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
        Real.cos ((m : ℝ) * Complex.arg ((p : ℂ) + I * (q : ℂ))) := by
  apply Complex.ofReal_injective
  have hcast :
      (((∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.exp (p * Real.cos x + q * Real.sin x) *
            Real.cos (q * Real.cos x - p * Real.sin x + m * x)) : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((p : ℂ) * Complex.cos x + (q : ℂ) * Complex.sin x) *
            Complex.cos ((q : ℂ) * Complex.cos x - (p : ℂ) * Complex.sin x + m * x) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Complex.ofReal_exp, Complex.ofReal_sin, Complex.ofReal_cos]
  rw [hcast, gr3937_4_cplx, add_comm (((p : ℂ) - I * (q : ℂ)) ^ m),
    ofReal_add_I_mul_pow_add_conj]
  push_cast
  ring

/-- Corrected real-parameter Integral 9 using `Real.arctan2 q p`. -/
theorem gr3937_4_correct_atan2 (p q : ℝ) (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.exp (p * Real.cos x + q * Real.sin x) *
          Real.cos (q * Real.cos x - p * Real.sin x + m * x)) =
      (2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
        Real.cos ((m : ℝ) * Real.arctan2 q p) := by
  rw [gr3937_4_correct_arg, Real.arctan2_def, mul_comm I (q : ℂ)]

private lemma arctan2_neg_second (q : ℝ) {p : ℝ} (hp : p < 0) :
    Real.arctan2 q p = Real.arctan (q / p) + if 0 ≤ q then Real.pi else -Real.pi := by
  rcases lt_trichotomy 0 q with hq | rfl | hq
  · have hq0 : 0 ≤ q := le_of_lt hq
    split_ifs
    rw [arctan2_of_im_pos hq p]
    have hinv : Real.arctan (p / q) = -(Real.pi / 2) - Real.arctan (q / p) := by
      have hneg : p / q < 0 := div_neg_of_neg_of_pos hp hq
      have h := Real.arctan_inv_of_neg hneg
      rw [inv_div] at h
      linarith
    linarith
  · simp [Real.arctan2_def, Complex.arg_ofReal_of_neg hp]
  · split_ifs with hle
    · exfalso; linarith
    · rw [arctan2_of_im_neg hq p]
      have hinv : Real.arctan (p / q) = Real.pi / 2 - Real.arctan (q / p) := by
        have hpos : 0 < p / q := div_pos_of_neg_of_neg hp hq
        have h := Real.arctan_inv_of_pos hpos
        rw [inv_div] at h
        linarith
      linarith

/-- Sign-error relation for G&R 3.937 3: when `p < 0`, the original
`arctan(q / p)` formula differs from the true integral by `(-1)^m` (a sign flip for odd `m`). -/
theorem gr3937_3_old_neg_p (p q : ℝ) (m : ℕ) (hp : p < 0) :
    (2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
        Real.sin ((m : ℝ) * Real.arctan (q / p)) =
      (-1 : ℝ) ^ m *
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.exp (p * Real.cos x + q * Real.sin x) *
            Real.sin (q * Real.cos x - p * Real.sin x + m * x)) := by
  rw [gr3937_3_correct_atan2, arctan2_neg_second q hp]
  split_ifs with hq
  · rw [mul_add, Real.sin_add_nat_mul_pi]
    have h1 : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; norm_num
    linear_combination -((2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
      Real.sin ((m : ℝ) * Real.arctan (q / p))) * h1
  · rw [mul_add, mul_neg, ← sub_eq_add_neg, Real.sin_sub_nat_mul_pi]
    have h1 : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; norm_num
    linear_combination -((2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
      Real.sin ((m : ℝ) * Real.arctan (q / p))) * h1

/-- Sign-error relation for G&R 3.937 4: when `p < 0`, the original
`arctan(q / p)` formula differs from the true integral by `(-1)^m` (a sign flip for odd `m`). -/
theorem gr3937_4_old_neg_p (p q : ℝ) (m : ℕ) (hp : p < 0) :
    (2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
        Real.cos ((m : ℝ) * Real.arctan (q / p)) =
      (-1 : ℝ) ^ m *
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.exp (p * Real.cos x + q * Real.sin x) *
            Real.cos (q * Real.cos x - p * Real.sin x + m * x)) := by
  rw [gr3937_4_correct_atan2, arctan2_neg_second q hp]
  split_ifs with hq
  · rw [mul_add, Real.cos_add_nat_mul_pi]
    have h1 : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; norm_num
    linear_combination -((2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
      Real.cos ((m : ℝ) * Real.arctan (q / p))) * h1
  · rw [mul_add, mul_neg, ← sub_eq_add_neg, Real.cos_sub_nat_mul_pi]
    have h1 : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; norm_num
    linear_combination -((2 * Real.pi / (m.factorial : ℝ)) * (p ^ 2 + q ^ 2) ^ ((m : ℝ) / 2) *
      Real.cos ((m : ℝ) * Real.arctan (q / p))) * h1

end Papers.arxiv_2307_14546

end
