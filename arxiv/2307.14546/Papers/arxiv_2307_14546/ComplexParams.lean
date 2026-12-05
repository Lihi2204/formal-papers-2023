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

public import Papers.arxiv_2307_14546.Derivation

/-!
# Complex-Parameter Integrals (`arXiv:2307.14546v1`, Section 5)

Formalization of the complex-parameter extensions (`p, q, a, b : ℂ`) from the second half of
Section 5 of Elliott and Krzymień (`arXiv:2307.14546v1`):

* Decomposition of Eq. (5.7) into `f₁` (`e^{+imx}`) and `f₂` (`e^{-imx}`)
  with `sinIntegral = (i / 2) * (f₁ - f₂)` and `cosIntegral = (1 / 2) * (f₁ + f₂)`.
* Explicit formulas Eqs. (5.8) and (5.9) in terms of the
  eight real constants `A₁, A₂, B₁, B₂, C₁, C₂, D₁, D₂` (Eq. (5.10)).
* Reduction to the real-parameter formulas (Eqs. (5.5)–(5.6))
  when `p.im = q.im = a.im = b.im = 0`.
* Complex-parameter uncombined / Gradshteyn–Ryzhik discussion (Eq. (2.9)
  requiring `(b - p)² + (a + q)² ≠ 0`).

## Main declarations

* `Papers.arxiv_2307_14546.cplxBranchPlus`, `cplxBranchMinus`: shifted parameter integrals `f₁`
  and `f₂` of Eq. (5.7).
* `Papers.arxiv_2307_14546.sinIntegral_eq_branch_sub`, `cosIntegral_eq_branch_add`: exact
  decompositions `sinIntegral = (i / 2) * (f₁ - f₂)` and `cosIntegral = (1 / 2) * (f₁ + f₂)`.
* `Papers.arxiv_2307_14546.cplxBranchPlus_eq_hypergeometric0F1`,
  `cplxBranchMinus_eq_hypergeometric0F1`: evaluation of `f₁` and `f₂` via `A₁..D₂`.
* `Papers.arxiv_2307_14546.sinIntegral_cplx_eq_hypergeometric0F1`,
  `cosIntegral_cplx_eq_hypergeometric0F1`: complex-parameter formulas (Eqs. (5.8)–(5.9)).
* `Papers.arxiv_2307_14546.cplxParams_ofReal`: real-parameter specialization
  `A₁ = A₂ = A'`, `B₁ = -B'`, `B₂ = B'`, `C₁ = C₂ = C'`, `D₁ = -D'`, `D₂ = D'`.

## Source correspondence

* `main_RCE090123_formatted.tex`:
  - Section 5 (`Improved Expressions for Integrals`, complex-parameter extension):
    Eqs. (5.7)–(5.10), and the real specialization identities.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14546

open Complex MeasureTheory Real

/-! ### Complex-parameter integrals `f₁` and `f₂` -/

/-- The `f₁` branch integral with `e^{+imx}` in `\label{eq:sin_int_cplx_init}`:
`∫₀^{2π} exp(((p_R+a_I)+i(p_I-a_R)) cos x + ((q_R+b_I)+i(q_I-b_R)) sin x) e^{imx} dx`. -/
def cplxBranchPlus (p q a b : ℂ) (m : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    Complex.exp
        ((((p.re + a.im : ℝ) : ℂ) + I * ((p.im - a.re : ℝ) : ℂ)) * Complex.cos x +
          (((q.re + b.im : ℝ) : ℂ) + I * ((q.im - b.re : ℝ) : ℂ)) * Complex.sin x) *
      Complex.exp (I * (m : ℂ) * (x : ℂ))

/-- Unfolding lemma for `cplxBranchPlus`. -/
theorem cplxBranchPlus_def (p q a b : ℂ) (m : ℕ) :
    cplxBranchPlus p q a b m =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp
            ((((p.re + a.im : ℝ) : ℂ) + I * ((p.im - a.re : ℝ) : ℂ)) * Complex.cos x +
              (((q.re + b.im : ℝ) : ℂ) + I * ((q.im - b.re : ℝ) : ℂ)) * Complex.sin x) *
          Complex.exp (I * (m : ℂ) * (x : ℂ)) := by rfl

/-- The `f₂` branch integral with `e^{-imx}` in `\label{eq:sin_int_cplx_init}`:
`∫₀^{2π} exp(((p_R-a_I)+i(p_I+a_R)) cos x + ((q_R-b_I)+i(q_I+b_R)) sin x) e^{-imx} dx`. -/
def cplxBranchMinus (p q a b : ℂ) (m : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    Complex.exp
        ((((p.re - a.im : ℝ) : ℂ) + I * ((p.im + a.re : ℝ) : ℂ)) * Complex.cos x +
          (((q.re - b.im : ℝ) : ℂ) + I * ((q.im + b.re : ℝ) : ℂ)) * Complex.sin x) *
      Complex.exp (-(I * (m : ℂ) * (x : ℂ)))

/-- Unfolding lemma for `cplxBranchMinus`. -/
theorem cplxBranchMinus_def (p q a b : ℂ) (m : ℕ) :
    cplxBranchMinus p q a b m =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp
            ((((p.re - a.im : ℝ) : ℂ) + I * ((p.im + a.re : ℝ) : ℂ)) * Complex.cos x +
              (((q.re - b.im : ℝ) : ℂ) + I * ((q.im + b.re : ℝ) : ℂ)) * Complex.sin x) *
          Complex.exp (-(I * (m : ℂ) * (x : ℂ))) := by rfl

private lemma exp_shift_plus_eq (p q a b : ℂ) (m : ℕ) (x : ℝ) :
    Complex.exp (p * Complex.cos x + q * Complex.sin x) *
        Complex.exp (-(I * (a * Complex.cos x + b * Complex.sin x - m * x))) =
      Complex.exp
          ((((p.re + a.im : ℝ) : ℂ) + I * ((p.im - a.re : ℝ) : ℂ)) * Complex.cos x +
            (((q.re + b.im : ℝ) : ℂ) + I * ((q.im - b.re : ℝ) : ℂ)) * Complex.sin x) *
        Complex.exp (I * (m : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hp : (p.re : ℂ) + I * (p.im : ℂ) = p := by apply Complex.ext <;> simp
  have hq : (q.re : ℂ) + I * (q.im : ℂ) = q := by apply Complex.ext <;> simp
  have ha : (a.re : ℂ) + I * (a.im : ℂ) = a := by apply Complex.ext <;> simp
  have hb : (b.re : ℂ) + I * (b.im : ℂ) = b := by apply Complex.ext <;> simp
  calc p * Complex.cos x + q * Complex.sin x +
          -(I * (a * Complex.cos x + b * Complex.sin x - m * x))
      = ((p.re : ℂ) + I * (p.im : ℂ)) * Complex.cos x +
          ((q.re : ℂ) + I * (q.im : ℂ)) * Complex.sin x +
          -(I * (((a.re : ℂ) + I * (a.im : ℂ)) * Complex.cos x +
            ((b.re : ℂ) + I * (b.im : ℂ)) * Complex.sin x - m * x)) := by rw [hp, hq, ha, hb]
    _ = (((p.re + a.im : ℝ) : ℂ) + I * ((p.im - a.re : ℝ) : ℂ)) * Complex.cos x +
          (((q.re + b.im : ℝ) : ℂ) + I * ((q.im - b.re : ℝ) : ℂ)) * Complex.sin x +
          I * (m : ℂ) * (x : ℂ) := by
        push_cast; ring_nf; simp only [I_sq]; ring

private lemma exp_shift_minus_eq (p q a b : ℂ) (m : ℕ) (x : ℝ) :
    Complex.exp (p * Complex.cos x + q * Complex.sin x) *
        Complex.exp (I * (a * Complex.cos x + b * Complex.sin x - m * x)) =
      Complex.exp
          ((((p.re - a.im : ℝ) : ℂ) + I * ((p.im + a.re : ℝ) : ℂ)) * Complex.cos x +
            (((q.re - b.im : ℝ) : ℂ) + I * ((q.im + b.re : ℝ) : ℂ)) * Complex.sin x) *
        Complex.exp (-(I * (m : ℂ) * (x : ℂ))) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hp : (p.re : ℂ) + I * (p.im : ℂ) = p := by apply Complex.ext <;> simp
  have hq : (q.re : ℂ) + I * (q.im : ℂ) = q := by apply Complex.ext <;> simp
  have ha : (a.re : ℂ) + I * (a.im : ℂ) = a := by apply Complex.ext <;> simp
  have hb : (b.re : ℂ) + I * (b.im : ℂ) = b := by apply Complex.ext <;> simp
  calc p * Complex.cos x + q * Complex.sin x +
          I * (a * Complex.cos x + b * Complex.sin x - m * x)
      = ((p.re : ℂ) + I * (p.im : ℂ)) * Complex.cos x +
          ((q.re : ℂ) + I * (q.im : ℂ)) * Complex.sin x +
          I * (((a.re : ℂ) + I * (a.im : ℂ)) * Complex.cos x +
            ((b.re : ℂ) + I * (b.im : ℂ)) * Complex.sin x - m * x) := by rw [hp, hq, ha, hb]
    _ = (((p.re - a.im : ℝ) : ℂ) + I * ((p.im + a.re : ℝ) : ℂ)) * Complex.cos x +
          (((q.re - b.im : ℝ) : ℂ) + I * ((q.im + b.re : ℝ) : ℂ)) * Complex.sin x +
          -(I * (m : ℂ) * (x : ℂ)) := by
        push_cast; ring_nf; simp only [I_sq]; ring

/-- Decomposition `sinIntegral p q a b m = (i / 2) * (f₁ - f₂)`. -/
theorem sinIntegral_eq_branch_sub (p q a b : ℂ) (m : ℕ) :
    sinIntegral p q a b m = (I / 2) * (cplxBranchPlus p q a b m - cplxBranchMinus p q a b m) := by
  rw [sinIntegral_def, cplxBranchPlus_def, cplxBranchMinus_def,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp
              ((((p.re + a.im : ℝ) : ℂ) + I * ((p.im - a.re : ℝ) : ℂ)) * Complex.cos x +
                (((q.re + b.im : ℝ) : ℂ) + I * ((q.im - b.re : ℝ) : ℂ)) * Complex.sin x) *
            Complex.exp (I * (m : ℂ) * (x : ℂ))).intervalIntegrable 0 (2 * Real.pi))
      ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp
              ((((p.re - a.im : ℝ) : ℂ) + I * ((p.im + a.re : ℝ) : ℂ)) * Complex.cos x +
                (((q.re - b.im : ℝ) : ℂ) + I * ((q.im + b.re : ℝ) : ℂ)) * Complex.sin x) *
            Complex.exp (-(I * (m : ℂ) * (x : ℂ)))).intervalIntegrable 0 (2 * Real.pi)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← exp_shift_plus_eq, ← exp_shift_minus_eq]
  set θ : ℂ := a * Complex.cos x + b * Complex.sin x - m * x
  have hsin : Complex.sin θ = (Complex.exp (-θ * I) - Complex.exp (θ * I)) * I / 2 := rfl
  rw [hsin, neg_mul]
  have hI : I ≠ 0 := I_ne_zero
  field_simp [hI]

/-- Decomposition `cosIntegral p q a b m = (f₁ + f₂) / 2` (Section 5, complex parameters). -/
theorem cosIntegral_eq_branch_add (p q a b : ℂ) (m : ℕ) :
    cosIntegral p q a b m = (cplxBranchPlus p q a b m + cplxBranchMinus p q a b m) / 2 := by
  rw [cosIntegral_def, cplxBranchPlus_def, cplxBranchMinus_def,
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp
              ((((p.re + a.im : ℝ) : ℂ) + I * ((p.im - a.re : ℝ) : ℂ)) * Complex.cos x +
                (((q.re + b.im : ℝ) : ℂ) + I * ((q.im - b.re : ℝ) : ℂ)) * Complex.sin x) *
            Complex.exp (I * (m : ℂ) * (x : ℂ))).intervalIntegrable 0 (2 * Real.pi))
      ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp
              ((((p.re - a.im : ℝ) : ℂ) + I * ((p.im + a.re : ℝ) : ℂ)) * Complex.cos x +
                (((q.re - b.im : ℝ) : ℂ) + I * ((q.im + b.re : ℝ) : ℂ)) * Complex.sin x) *
            Complex.exp (-(I * (m : ℂ) * (x : ℂ)))).intervalIntegrable 0 (2 * Real.pi)),
    div_eq_mul_inv, mul_comm _ (2 : ℂ)⁻¹, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← exp_shift_plus_eq, ← exp_shift_minus_eq]
  set θ : ℂ := a * Complex.cos x + b * Complex.sin x - m * x
  have hcos : Complex.cos θ = (Complex.exp (θ * I) + Complex.exp (-θ * I)) / 2 := rfl
  rw [hcos, neg_mul, show θ * I = I * θ by ring]
  ring

/-! ### Evaluation of `f₁` and `f₂` in terms of `A₁, A₂, B₁, B₂, C₁, C₂, D₁, D₂` -/

/-- Closed-form evaluation of `f₂`:
`cplxBranchMinus p q a b m = (2 π / m!) * (A₂ + i B₂)^m * ₀F₁(; m + 1; C₂ + i D₂)`. -/
theorem cplxBranchMinus_eq_hypergeometric0F1 (p q a b : ℂ) (m : ℕ) :
    cplxBranchMinus p q a b m =
      (2 * Real.pi / (m.factorial : ℂ)) *
        ((cplxParamA2 p q a b : ℂ) + I * (cplxParamB2 p q a b : ℂ)) ^ m *
        Complex.hypergeometric0F1 ((m : ℂ) + 1)
          ((cplxParamC2 p q a b : ℂ) + I * (cplxParamD2 p q a b : ℂ)) := by
  have heq : cplxBranchMinus p q a b m =
      complexIntegral (p.re - a.im : ℝ) (q.re - b.im : ℝ)
        (p.im + a.re : ℝ) (q.im + b.re : ℝ) m := by
    rw [cplxBranchMinus_def, complexIntegral_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq, complexIntegral_eq_compact]
  congr 1
  · congr 2
    rw [paramA'_def, paramB'_def, cplxParamA2_def, cplxParamB2_def]
    push_cast
    ring
  · congr 1
    rw [paramC'_def, paramD'_def, cplxParamC2_def, cplxParamD2_def]
    push_cast
    ring

/-- Closed-form evaluation of `f₁` via conjugation (`\overline{f₁}`):
`cplxBranchPlus p q a b m = (2 π / m!) * (A₁ + i B₁)^m * ₀F₁(; m + 1; C₁ + i D₁)`. -/
theorem cplxBranchPlus_eq_hypergeometric0F1 (p q a b : ℂ) (m : ℕ) :
    cplxBranchPlus p q a b m =
      (2 * Real.pi / (m.factorial : ℂ)) *
        ((cplxParamA1 p q a b : ℂ) + I * (cplxParamB1 p q a b : ℂ)) ^ m *
        Complex.hypergeometric0F1 ((m : ℂ) + 1)
          ((cplxParamC1 p q a b : ℂ) + I * (cplxParamD1 p q a b : ℂ)) := by
  have hconj_eq : starRingEnd ℂ (cplxBranchPlus p q a b m) =
      complexIntegral (p.re + a.im : ℝ) (q.re + b.im : ℝ)
        (-(p.im - a.re) : ℝ) (-(q.im - b.re) : ℝ) m := by
    rw [cplxBranchPlus_def, complexIntegral_def]
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp
            ((((p.re + a.im : ℝ) : ℂ) + I * ((p.im - a.re : ℝ) : ℂ)) * Complex.cos x +
              (((q.re + b.im : ℝ) : ℂ) + I * ((q.im - b.re : ℝ) : ℂ)) * Complex.sin x) *
          Complex.exp (I * (m : ℂ) * (x : ℂ))).intervalIntegrable 0 (2 * Real.pi))
    change Complex.conjCLE.toContinuousLinearMap _ = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change starRingEnd ℂ _ = _
    rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hval := congrArg (starRingEnd ℂ) hconj_eq
  rw [starRingEnd_self_apply] at hval
  rw [hval, complexIntegral_eq_compact]
  have hm : ∀ n : ℕ, ((m : ℝ) + 1) + n ≠ 0 := fun n ↦ by positivity
  have hconj_hg := hypergeometric0F1_ofReal_conj hm
    (paramC' (p.re + a.im : ℝ) (q.re + b.im : ℝ) (-(p.im - a.re) : ℝ) (-(q.im - b.re) : ℝ) +
      I * paramD' (p.re + a.im : ℝ) (q.re + b.im : ℝ) (-(p.im - a.re) : ℝ) (-(q.im - b.re) : ℝ))
  rw [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] at hconj_hg
  have hconj_fac : starRingEnd ℂ (2 * (Real.pi : ℂ) / (m.factorial : ℂ)) =
      2 * Real.pi / (m.factorial : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat]
  rw [map_mul, map_mul, hconj_fac, map_pow, ← hconj_hg]
  congr 1
  · congr 2
    rw [paramA'_def, paramB'_def, cplxParamA1_def, cplxParamB1_def]
    simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  · congr 1
    rw [paramC'_def, paramD'_def, cplxParamC1_def, cplxParamD1_def]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    push_cast
    ring

/-- Complex-parameter sine integral: valid for all
`p, q, a, b : ℂ` and `m : ℕ`. -/
theorem sinIntegral_cplx_eq_hypergeometric0F1 (p q a b : ℂ) (m : ℕ) :
    sinIntegral p q a b m =
      (I * Real.pi / (m.factorial : ℂ)) *
        (((cplxParamA1 p q a b : ℂ) + I * (cplxParamB1 p q a b : ℂ)) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1)
              ((cplxParamC1 p q a b : ℂ) + I * (cplxParamD1 p q a b : ℂ)) -
          ((cplxParamA2 p q a b : ℂ) + I * (cplxParamB2 p q a b : ℂ)) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1)
              ((cplxParamC2 p q a b : ℂ) + I * (cplxParamD2 p q a b : ℂ))) := by
  rw [sinIntegral_eq_branch_sub, cplxBranchPlus_eq_hypergeometric0F1,
    cplxBranchMinus_eq_hypergeometric0F1]
  ring

/-- Complex-parameter cosine integral: valid for all
`p, q, a, b : ℂ` and `m : ℕ`. -/
theorem cosIntegral_cplx_eq_hypergeometric0F1 (p q a b : ℂ) (m : ℕ) :
    cosIntegral p q a b m =
      (Real.pi / (m.factorial : ℂ)) *
        (((cplxParamA1 p q a b : ℂ) + I * (cplxParamB1 p q a b : ℂ)) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1)
              ((cplxParamC1 p q a b : ℂ) + I * (cplxParamD1 p q a b : ℂ)) +
          ((cplxParamA2 p q a b : ℂ) + I * (cplxParamB2 p q a b : ℂ)) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1)
              ((cplxParamC2 p q a b : ℂ) + I * (cplxParamD2 p q a b : ℂ))) := by
  rw [cosIntegral_eq_branch_add, cplxBranchPlus_eq_hypergeometric0F1,
    cplxBranchMinus_eq_hypergeometric0F1]
  ring

/-! ### Reduction of `cplxParams` to real parameters (Section 5, p. 11) -/

/-- When `p, q, a, b` are real, `A₁ = A₂ = A'`, `B₁ = -B'`, `B₂ = B'`, `C₁ = C₂ = C'`,
`D₁ = -D'`, and `D₂ = D'`. -/
theorem cplxParams_ofReal (p q a b : ℝ) :
    (cplxParamA1 p q a b : ℂ) = paramA' p q a b ∧
      (cplxParamA2 p q a b : ℂ) = paramA' p q a b ∧
      (cplxParamB1 p q a b : ℂ) = -paramB' p q a b ∧
      (cplxParamB2 p q a b : ℂ) = paramB' p q a b ∧
      (cplxParamC1 p q a b : ℂ) = paramC' p q a b ∧
      (cplxParamC2 p q a b : ℂ) = paramC' p q a b ∧
      (cplxParamD1 p q a b : ℂ) = -paramD' p q a b ∧
      (cplxParamD2 p q a b : ℂ) = paramD' p q a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cplxParamA1_def, cplxParamA2_def, cplxParamB1_def, cplxParamB2_def,
      cplxParamC1_def, cplxParamC2_def, cplxParamD1_def, cplxParamD2_def,
      paramA'_def, paramB'_def, paramC'_def, paramD'_def] <;>
    ring

/-- On real parameters, `f₂` simplifies to `complexIntegral` (Section 5, p. 11). -/
theorem cplxBranchMinus_ofReal (p q a b : ℝ) (m : ℕ) :
    cplxBranchMinus p q a b m = complexIntegral p q a b m := by
  rw [cplxBranchMinus_def, complexIntegral_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_add]
  ring

/-- On real parameters, `f₁` simplifies to `starRingEnd ℂ (complexIntegral p q a b m)`
(Section 5, p. 11). -/
theorem cplxBranchPlus_ofReal (p q a b : ℝ) (m : ℕ) :
    cplxBranchPlus p q a b m = starRingEnd ℂ (complexIntegral p q a b m) := by
  rw [cplxBranchPlus_def, complexIntegral_def]
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((p : ℂ) * Complex.cos x + (q : ℂ) * Complex.sin x) *
        Complex.exp (I * ((a : ℂ) * Complex.cos x + (b : ℂ) * Complex.sin x - m * x)))
      |>.intervalIntegrable 0 (2 * Real.pi))
  change _ = Complex.conjCLE.toContinuousLinearMap _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  change _ = starRingEnd ℂ _
  rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_sub, map_add, map_mul,
    map_sub, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- On real parameters, `sinIntegral_cplx_eq_hypergeometric0F1` specializes directly to
`sinIntegral_ofReal_eq_hypergeometric0F1`. -/
theorem sinIntegral_cplx_ofReal_eq_new (p q a b : ℝ) (m : ℕ) :
    sinIntegral p q a b m =
      (I * Real.pi / (m.factorial : ℂ)) *
        ((paramA' p q a b - I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b - I * paramD' p q a b) -
          (paramA' p q a b + I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b + I * paramD' p q a b)) := by
  obtain ⟨hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2⟩ := cplxParams_ofReal p q a b
  rw [sinIntegral_cplx_eq_hypergeometric0F1, hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
  ring_nf

/-- On real parameters, `cosIntegral_cplx_eq_hypergeometric0F1` specializes directly to
`cosIntegral_ofReal_eq_hypergeometric0F1`. -/
theorem cosIntegral_cplx_ofReal_eq_new (p q a b : ℝ) (m : ℕ) :
    cosIntegral p q a b m =
      (Real.pi / (m.factorial : ℂ)) *
        ((paramA' p q a b - I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b - I * paramD' p q a b) +
          (paramA' p q a b + I * paramB' p q a b) ^ m *
            Complex.hypergeometric0F1 ((m : ℂ) + 1) (paramC' p q a b + I * paramD' p q a b)) := by
  obtain ⟨hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2⟩ := cplxParams_ofReal p q a b
  rw [cosIntegral_cplx_eq_hypergeometric0F1, hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
  ring_nf

private lemma cpow_half_mul_eq_or_neg (u v : ℂ) :
    (u * v) ^ ((1 : ℂ) / 2) = u ^ ((1 : ℂ) / 2) * v ^ ((1 : ℂ) / 2) ∨
      (u * v) ^ ((1 : ℂ) / 2) = -(u ^ ((1 : ℂ) / 2) * v ^ ((1 : ℂ) / 2)) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow, show ((1 : ℂ) / 2) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
    ← Complex.cpow_mul_nat, ← Complex.cpow_mul_nat, ← Complex.cpow_mul_nat]
  norm_num

private lemma cpow_nat_half_mul_eq_or_neg (u v : ℂ) (m : ℕ) :
    (u * v) ^ ((m : ℂ) / 2) = u ^ ((m : ℂ) / 2) * v ^ ((m : ℂ) / 2) ∨
      (u * v) ^ ((m : ℂ) / 2) = -(u ^ ((m : ℂ) / 2) * v ^ ((m : ℂ) / 2)) := by
  have hp : ∀ z : ℂ, z ^ ((m : ℂ) / 2) = (z ^ ((1 : ℂ) / 2)) ^ m := fun z ↦ by
    rw [show (1 : ℂ) / 2 = ((2 : ℕ) : ℂ)⁻¹ by norm_num, ← Complex.cpow_mul_nat]
    congr 1; push_cast; ring
  rw [hp (u * v), hp u, hp v, ← mul_pow]
  rcases cpow_half_mul_eq_or_neg u v with h | h
  · left; rw [h]
  · rw [h, neg_pow]
    rcases neg_one_pow_eq_or ℂ m with hm | hm <;> simp [hm]

private lemma cpow_neg_nat_half_mul_eq_or_neg (u v : ℂ) (m : ℕ) :
    (u * v) ^ (-(m : ℂ) / 2) = u ^ (-(m : ℂ) / 2) * v ^ (-(m : ℂ) / 2) ∨
      (u * v) ^ (-(m : ℂ) / 2) = -(u ^ (-(m : ℂ) / 2) * v ^ (-(m : ℂ) / 2)) := by
  have hneg : ∀ z : ℂ, z ^ (-(m : ℂ) / 2) = (z ^ ((m : ℂ) / 2))⁻¹ := fun z ↦ by
    rw [show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring, Complex.cpow_neg]
  rw [hneg (u * v), hneg u, hneg v, ← mul_inv]
  rcases cpow_nat_half_mul_eq_or_neg u v m with h | h
  · left; rw [h]
  · right; rw [h, neg_inv]

private lemma ofReal_pos_mul_cpow' {r : ℝ} (hr : 0 < r) (w s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  by_cases hw : w = 0
  · subst hw; by_cases hs : s = 0 <;> simp [hs]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hw),
    Complex.cpow_def_of_ne_zero hrC, Complex.cpow_def_of_ne_zero hw,
    Complex.log_ofReal_mul hr hw, ← Complex.ofReal_log hr.le, add_mul, Complex.exp_add]

/-- Complex-parameter behavior of `grOldF` (`\label{eq:f_Im_final}`, Section 5, final paragraph):
for any complex `p, q, a, b : ℂ` with `(b - p)² + (a + q)² ≠ 0` and `m : ℕ`, `grOldF p q a b m`
still agrees with `complexIntegral p q a b m` up to sign (`±1`). -/
theorem grOldF_cplx_eq_or_neg (p q a b : ℂ) (m : ℕ)
    (hY : (b - p) ^ 2 + (a + q) ^ 2 ≠ 0) :
    grOldF p q a b m = complexIntegral p q a b m ∨
      grOldF p q a b m = -complexIntegral p q a b m := by
  set X : ℂ := paramX p q a b
  set Y : ℂ := paramY p q a b
  set Y' : ℂ := paramYAlgConj p q a b
  have hYY' : Y * Y' = ((b - p) ^ 2 + (a + q) ^ 2) / 4 := paramY_mul_paramYAlgConj p q a b
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hYY'
    rcases div_eq_zero_iff.mp hYY'.symm with hsum | h4
    · exact hY hsum
    · norm_num at h4
  have hY'0 : Y' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hYY'
    rcases div_eq_zero_iff.mp hYY'.symm with hsum | h4
    · exact hY hsum
    · norm_num at h4
  have h4YY' : (b - p) ^ 2 + (a + q) ^ 2 = ((4 : ℝ) : ℂ) * (Y * Y') := by
    push_cast; linear_combination -4 * hYY'
  have h4XY' : paramA p q a b - I * paramB p q a b = ((4 : ℝ) : ℂ) * (X * Y') := by
    have h := paramX_mul_paramYAlgConj p q a b
    push_cast; linear_combination -4 * h
  have h4XY : paramC p q a b + I * paramD p q a b = ((4 : ℝ) : ℂ) * (X * Y) := by
    have h := four_mul_paramX_mul_paramY p q a b
    push_cast; linear_combination -h
  have h2 : (2 : ℂ) = ((4 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have h4_cancel : ((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) = 1 := by
    rw [show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring,
      ← Complex.cpow_add _ _ (by norm_num), neg_add_cancel, Complex.cpow_zero]
  have hY'_cancel : Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2) = 1 := by
    rw [show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring,
      ← Complex.cpow_add _ _ hY'0, add_neg_cancel, Complex.cpow_zero]
  have hbessel_sign :
      Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) =
        Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))) ∨
      Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) =
        -Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))) := by
    rw [h4XY, ofReal_pos_mul_cpow' (by norm_num : (0 : ℝ) < 4), ← h2]
    rcases cpow_half_mul_eq_or_neg X Y with h | h
    · left; rw [h]
    · rw [h, mul_neg, ← Int.cast_natCast m, Complex.besselI_int_neg, zpow_natCast]
      rcases neg_one_pow_eq_or ℂ m with hm | hm
      · left; rw [hm, one_mul]
      · right; rw [hm, neg_one_mul]
  rw [grOldF_def, complexIntegral_eq_besselI_uncombined p q a b m hY0]
  change 2 * Real.pi * ((b - p) ^ 2 + (a + q) ^ 2) ^ (-(m : ℂ) / 2) *
      (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
      Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) =
    2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
      Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))) ∨
    2 * Real.pi * ((b - p) ^ 2 + (a + q) ^ 2) ^ (-(m : ℂ) / 2) *
      (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
      Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) =
    -(2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
      Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))))
  rw [h4YY', h4XY', ofReal_pos_mul_cpow' (by norm_num : (0 : ℝ) < 4),
    ofReal_pos_mul_cpow' (by norm_num : (0 : ℝ) < 4)]
  rcases cpow_neg_nat_half_mul_eq_or_neg Y Y' m with h3 | h3 <;>
    rcases cpow_nat_half_mul_eq_or_neg X Y' m with h1 | h1 <;>
    rcases hbessel_sign with h2b | h2b <;>
    rw [h3, h1, h2b]
  · left
    calc 2 * Real.pi * (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) *
          (Y ^ (-(m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2))) *
          (((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * (X ^ ((m : ℂ) / 2) * Y' ^ ((m : ℂ) / 2))) *
          Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))
        = 2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
            (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
            (Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2)) *
            Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))) := by ring
      _ = _ := by rw [h4_cancel, hY'_cancel]; ring
  · right
    calc 2 * Real.pi * (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) *
          (Y ^ (-(m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2))) *
          (((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * (X ^ ((m : ℂ) / 2) * Y' ^ ((m : ℂ) / 2))) *
          -Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))
        = -(2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
            (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
            (Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2)) *
            Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))) := by ring
      _ = _ := by rw [h4_cancel, hY'_cancel]; ring
  · right
    calc 2 * Real.pi * (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) *
          (Y ^ (-(m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2))) *
          (((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * -(X ^ ((m : ℂ) / 2) * Y' ^ ((m : ℂ) / 2))) *
          Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))
        = -(2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
            (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
            (Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2)) *
            Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))) := by ring
      _ = _ := by rw [h4_cancel, hY'_cancel]; ring
  · left
    calc 2 * Real.pi * (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) *
          (Y ^ (-(m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2))) *
          (((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * -(X ^ ((m : ℂ) / 2) * Y' ^ ((m : ℂ) / 2))) *
          -Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))
        = 2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
            (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
            (Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2)) *
            Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))) := by ring
      _ = _ := by rw [h4_cancel, hY'_cancel]; ring
  · right
    calc 2 * Real.pi * (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) *
          -(Y ^ (-(m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2))) *
          (((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * (X ^ ((m : ℂ) / 2) * Y' ^ ((m : ℂ) / 2))) *
          Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))
        = -(2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
            (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
            (Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2)) *
            Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))) := by ring
      _ = _ := by rw [h4_cancel, hY'_cancel]; ring
  · left
    calc 2 * Real.pi * (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) *
          -(Y ^ (-(m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2))) *
          (((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * (X ^ ((m : ℂ) / 2) * Y' ^ ((m : ℂ) / 2))) *
          -Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))
        = 2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
            (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
            (Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2)) *
            Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))) := by ring
      _ = _ := by rw [h4_cancel, hY'_cancel]; ring
  · left
    calc 2 * Real.pi * (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) *
          -(Y ^ (-(m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2))) *
          (((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * -(X ^ ((m : ℂ) / 2) * Y' ^ ((m : ℂ) / 2))) *
          Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))
        = 2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
            (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
            (Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2)) *
            Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))) := by ring
      _ = _ := by rw [h4_cancel, hY'_cancel]; ring
  · right
    calc 2 * Real.pi * (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) *
          -(Y ^ (-(m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2))) *
          (((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * -(X ^ ((m : ℂ) / 2) * Y' ^ ((m : ℂ) / 2))) *
          -Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))
        = -(2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
            (((4 : ℝ) : ℂ) ^ (-(m : ℂ) / 2) * ((4 : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
            (Y' ^ ((m : ℂ) / 2) * Y' ^ (-(m : ℂ) / 2)) *
            Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)))) := by ring
      _ = _ := by rw [h4_cancel, hY'_cancel]; ring

end Papers.arxiv_2307_14546

end
