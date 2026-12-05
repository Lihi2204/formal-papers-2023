module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "An Explicit Fourth-Order
   Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity",
   arXiv:2308.10357, https://arxiv.org/abs/2308.10357v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10357.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Von Neumann Symbol Stability and Root Asymptotics (`arXiv:2308.10357v1`, §3)

Semi-discrete hybrid-variable (HV) spatial discretization for the 1D linear advection equation,
amplification symbol matrix `C_θ`, characteristic polynomial, root separation
(`lm:anal_sc_sw_diff`), right-half-plane root localization (`lm:anal_sc_sw_stab`), and fifth-order
Taylor/Puiseux root expansions `μ₁(θ), μ₂(θ)` from Section 3 of Xianyi Zeng, *An Explicit
Fourth-Order Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity*
(`arXiv:2308.10357v1`), proved under standard Lean axioms.

## Main declarations

* `ddoLeftComplex`, `IsSemiDiscreteAdvectionSol`: semi-discrete 1D linear advection HV ODE system
  (`eq:anal_adv_ode`).
* `advectionSymbolA`, `advectionSymbolB`, `advectionSymbolMatrix`: dispersion symbol entries
  `a(θ)`, `b(θ)` and amplification matrix `C_θ` (`eq:anal_adv_amp_mat`).
* `charPolyAdvection`, `IsAdvectionCharRoots`, `norm_sub_roots_charPoly_ge_three`,
  `re_root_charPoly_nonneg`: characteristic polynomial (`eq:anal_adv_char`), uniform root
  separation `|μ₁ - μ₂| ≥ 3` (Lemma 3.2, `lm:anal_sc_sw_diff`), and nonnegativity `Re(μ) ≥ 0`
  (Lemma 3.3, `lm:anal_sc_sw_stab`).
* `advectionRootRemC1`, `advectionRoot1`, `advectionRoot2`, `advectionRootRemC2`: bounded
  remainder functions `c₁(θ)` and `c₂(θ)` and characteristic roots `μ₁(θ) = i θ - (1/2) c₂(θ) θ⁵`
  and `μ₂(θ) = b(θ) - i θ + (1/2) c₂(θ) θ⁵` (`eq:anal_adv_sqrt`–`eq:anal_adv_c2`).

## Source correspondence

* `section_anal.tex`:
  - `eq:anal_adv`–`eq:anal_adv_amp_mat` (L3–63): `ddoLeftComplex`, `IsSemiDiscreteAdvectionSol`,
    `advectionSymbolA`, `advectionSymbolB`, `advectionSymbolMatrix`.
  - `eq:anal_adv_char`–`eq:anal_adv_c2` (L71–99): `charPolyAdvection`, `IsAdvectionCharRoots`,
    `advectionRootRemC1`, `advectionRoot1`, `advectionRoot2`, `advectionRootRemC2`.
  - `lm:anal_sc_sw_diff` (L144–154): `norm_sub_roots_charPoly_ge_three`,
    `exists_pos_lt_norm_sub_roots_charPoly`.
  - `lm:anal_sc_sw_stab` (L155–175): `re_root_charPoly_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

open scoped Matrix

private lemma norm_three_sum_le (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_three_sub_le (a b c : ℂ) : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_sub_le (a - b) c, norm_sub_le a b]

private lemma norm_exp_I_real (t : ℝ) : ‖Complex.exp (Complex.I * t)‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_real (t : ℝ) : ‖Complex.exp (-Complex.I * t)‖ = 1 := by
  have h1 : (-Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I]

/-! ### Semi-Discrete 1D Linear Advection System and Dispersion Symbol -/

section AdvectionSymbol

/-- Complex-valued leftward-biased third-order Hermite discrete differential operator
`[D_x^- u]_j = (u_{j-1} - (7/2) ū_{j-1/2} + 2 u_j + (1/2) ū_{j+1/2}) / h`
(`eq:anal_adv_ode`). -/
noncomputable def ddoLeftComplex (h : ℝ) (uNode uCell : ℤ → ℂ) (j : ℤ) : ℂ :=
  (uNode (j - 1) - (7 / 2 : ℂ) * uCell (j - 1) + 2 * uNode j + (1 / 2 : ℂ) * uCell j) / (h : ℂ)

theorem ddoLeftComplex_def (h : ℝ) (uNode uCell : ℤ → ℂ) (j : ℤ) :
    ddoLeftComplex h uNode uCell j =
      (uNode (j - 1) - (7 / 2 : ℂ) * uCell (j - 1) + 2 * uNode j +
        (1 / 2 : ℂ) * uCell j) / (h : ℂ) := by rfl

@[simp]
theorem ddoLeftComplex_apply (h : ℝ) (uNode uCell : ℤ → ℂ) (j : ℤ) :
    ddoLeftComplex h uNode uCell j =
      (uNode (j - 1) - (7 / 2 : ℂ) * uCell (j - 1) + 2 * uNode j +
        (1 / 2 : ℂ) * uCell j) / (h : ℂ) := by rfl

/-- `ddoLeftComplex` agrees with the generic vector-valued operator `ddoLeft` over `ℂ`. -/
theorem ddoLeftComplex_eq_ddoLeft (h : ℝ) (uNode uCell : ℤ → ℂ) (j : ℤ) :
    ddoLeftComplex h uNode uCell j = ddoLeft h uNode uCell j := by
  rw [ddoLeftComplex_def, ddoLeft_def, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]

/-- Predicate asserting that nodal values `wNode j t = w_j(t)` and cell averages
`wCell j t = w̄_{j+1/2}(t)` satisfy the semi-discrete 1D linear advection HV ODE system
(`eq:anal_adv_ode`) for all `j : ℤ` and `t : ℝ`. -/
def IsSemiDiscreteAdvectionSol (lam h : ℝ) (wNode wCell : ℤ → ℝ → ℂ) : Prop :=
  ∀ (j : ℤ) (t : ℝ),
    HasDerivAt (wCell j) (-(lam / h) * (wNode (j + 1) t - wNode j t)) t ∧
      HasDerivAt (wNode j) (-lam * ddoLeftComplex h (fun k ↦ wNode k t) (fun k ↦ wCell k t) j) t

theorem isSemiDiscreteAdvectionSol_def (lam h : ℝ) (wNode wCell : ℤ → ℝ → ℂ) :
    IsSemiDiscreteAdvectionSol lam h wNode wCell ↔
      ∀ (j : ℤ) (t : ℝ),
        HasDerivAt (wCell j) (-(lam / h) * (wNode (j + 1) t - wNode j t)) t ∧
          HasDerivAt (wNode j)
            (-lam * ddoLeftComplex h (fun k ↦ wNode k t) (fun k ↦ wCell k t) j) t :=
  by rfl

/-- Lower-left entry `a(θ) = (-8 + 7 e^{-iθ} + e^{iθ}) / (2 i θ)` (with `a(0) = -3`) of the HV
amplification symbol matrix `C_θ` (`eq:anal_adv_amp_mat`). -/
noncomputable def advectionSymbolA (θ : ℝ) : ℂ :=
  if θ = 0 then -3
  else (-8 + 7 * Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ)) / (2 * Complex.I * θ)

theorem advectionSymbolA_def (θ : ℝ) :
    advectionSymbolA θ =
      if θ = 0 then -3
      else (-8 + 7 * Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ)) /
        (2 * Complex.I * θ) := by rfl

@[simp]
theorem advectionSymbolA_zero : advectionSymbolA 0 = -3 := by
  simp [advectionSymbolA_def]

theorem advectionSymbolA_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    advectionSymbolA θ =
      (-8 + 7 * Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ)) /
        (2 * Complex.I * θ) := by
  rw [advectionSymbolA_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]

/-- Lower-right entry `b(θ) = 2 + e^{-iθ}` of the HV amplification symbol matrix `C_θ`
(`eq:anal_adv_amp_mat`). -/
noncomputable def advectionSymbolB (θ : ℝ) : ℂ :=
  2 + Complex.exp (-Complex.I * θ)

theorem advectionSymbolB_def (θ : ℝ) :
    advectionSymbolB θ = 2 + Complex.exp (-Complex.I * θ) := by rfl

@[simp]
theorem advectionSymbolB_apply (θ : ℝ) :
    advectionSymbolB θ = 2 + Complex.exp (-Complex.I * θ) := by rfl

theorem advectionSymbolB_zero : advectionSymbolB 0 = 3 := by
  simp
  norm_num

/-- `2 × 2` Fourier amplification matrix `C_θ = [[0, i θ], [a(θ), b(θ)]]` of the semi-discrete
HV advection scheme (`eq:anal_adv_amp_mat`). -/
noncomputable def advectionSymbolMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I * θ; advectionSymbolA θ, advectionSymbolB θ]

theorem advectionSymbolMatrix_def (θ : ℝ) :
    advectionSymbolMatrix θ =
      !![0, Complex.I * θ; advectionSymbolA θ, advectionSymbolB θ] := by rfl

/-- Exact identity `(i θ) a(θ) = -4 + (7/2) e^{-iθ} + (1/2) e^{iθ}`, valid for all `θ : ℝ`
including `θ = 0`. -/
theorem I_mul_mul_advectionSymbolA (θ : ℝ) :
    Complex.I * (θ : ℂ) * advectionSymbolA θ =
      -4 + (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * θ) := by
  by_cases hθ : θ = 0
  · subst hθ
    simp
    norm_num
  · rw [advectionSymbolA_of_ne_zero hθ]
    have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    have hden : (2 : ℂ) * Complex.I * (θ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hθc
    field_simp [hden, hθc]
    ring

end AdvectionSymbol

/-! ### Characteristic Polynomial, Root Separation, and Stability
(`lm:anal_sc_sw_diff`, `lm:anal_sc_sw_stab`) -/

section CharacteristicRoots

/-- Characteristic polynomial `P_θ(μ) = μ² - (2 + e^{-iθ}) μ + 4 - (7/2) e^{-iθ} - (1/2) e^{iθ}`
of `C_θ` (`eq:anal_adv_char`). -/
noncomputable def charPolyAdvection (θ : ℝ) (μ : ℂ) : ℂ :=
  μ ^ 2 - (2 + Complex.exp (-Complex.I * θ)) * μ +
    (4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) - (1 / 2 : ℂ) * Complex.exp (Complex.I * θ))

theorem charPolyAdvection_def (θ : ℝ) (μ : ℂ) :
    charPolyAdvection θ μ =
      μ ^ 2 - (2 + Complex.exp (-Complex.I * θ)) * μ +
        (4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * θ)) := by rfl

@[simp]
theorem charPolyAdvection_apply (θ : ℝ) (μ : ℂ) :
    charPolyAdvection θ μ =
      μ ^ 2 - (2 + Complex.exp (-Complex.I * θ)) * μ +
        (4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * θ)) := by rfl

/-- Expression of `charPolyAdvection θ μ` in terms of the symbol entries `a(θ)` and `b(θ)`. -/
theorem charPolyAdvection_eq_symbol (θ : ℝ) (μ : ℂ) :
    charPolyAdvection θ μ =
      μ ^ 2 - advectionSymbolB θ * μ - Complex.I * (θ : ℂ) * advectionSymbolA θ := by
  rw [charPolyAdvection_def, advectionSymbolB_def, I_mul_mul_advectionSymbolA]
  ring

/-- Predicate asserting that `μ₁, μ₂ : ℂ` are the two roots of `charPolyAdvection θ`, i.e.,
`P_θ(μ) = (μ - μ₁)(μ - μ₂)` for all `μ : ℂ`. -/
def IsAdvectionCharRoots (θ : ℝ) (μ₁ μ₂ : ℂ) : Prop :=
  ∀ μ : ℂ, charPolyAdvection θ μ = (μ - μ₁) * (μ - μ₂)

theorem isAdvectionCharRoots_def (θ : ℝ) (μ₁ μ₂ : ℂ) :
    IsAdvectionCharRoots θ μ₁ μ₂ ↔
      ∀ μ : ℂ, charPolyAdvection θ μ = (μ - μ₁) * (μ - μ₂) := Iff.rfl

theorem isAdvectionCharRoots_symm {θ : ℝ} {μ₁ μ₂ : ℂ} (h : IsAdvectionCharRoots θ μ₁ μ₂) :
    IsAdvectionCharRoots θ μ₂ μ₁ := fun μ ↦ by rw [h μ]; ring

/-- Vieta's formulas characterizing pairs of roots of `charPolyAdvection θ`. -/
theorem isAdvectionCharRoots_iff_vieta (θ : ℝ) (μ₁ μ₂ : ℂ) :
    IsAdvectionCharRoots θ μ₁ μ₂ ↔
      μ₁ + μ₂ = 2 + Complex.exp (-Complex.I * θ) ∧
        μ₁ * μ₂ = 4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * θ) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [charPolyAdvection_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, zero_add, zero_sub, one_pow, mul_one] at h0 h1
    have hprod : μ₁ * μ₂ =
        4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * θ) := by
      calc μ₁ * μ₂ = -μ₁ * -μ₂ := by ring
        _ = 4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
              (1 / 2 : ℂ) * Complex.exp (Complex.I * θ) := h0.symm
    have hsum : μ₁ + μ₂ = 2 + Complex.exp (-Complex.I * θ) := by
      have h1' : (1 - μ₁) * (1 - μ₂) = 1 - (μ₁ + μ₂) + μ₁ * μ₂ := by ring
      rw [h1', hprod] at h1
      set C := 4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
        (1 / 2 : ℂ) * Complex.exp (Complex.I * θ)
      have h2 := congrArg (fun x : ℂ ↦ C + 1 - x) h1
      calc μ₁ + μ₂ = C + 1 - (1 - (μ₁ + μ₂) + C) := by ring
        _ = C + 1 - (1 - (2 + Complex.exp (-Complex.I * θ)) + C) := h2.symm
        _ = 2 + Complex.exp (-Complex.I * θ) := by ring
    exact ⟨hsum, hprod⟩
  · rintro ⟨hsum, hprod⟩ μ
    rw [charPolyAdvection_apply, ← hsum, ← hprod]
    ring

theorem charPolyAdvection_eq_zero_of_isAdvectionCharRoots_left {θ : ℝ} {μ₁ μ₂ : ℂ}
    (h : IsAdvectionCharRoots θ μ₁ μ₂) : charPolyAdvection θ μ₁ = 0 := by
  rw [h μ₁, sub_self, zero_mul]

theorem charPolyAdvection_eq_zero_of_isAdvectionCharRoots_right {θ : ℝ} {μ₁ μ₂ : ℂ}
    (h : IsAdvectionCharRoots θ μ₁ μ₂) : charPolyAdvection θ μ₂ = 0 := by
  rw [h μ₂, sub_self, mul_zero]

private lemma exp_I_mul_eq_cos_sin (θ : ℝ) :
    Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I ∧
      Complex.exp (-Complex.I * θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have hpos : Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have hneg : Complex.exp (-Complex.I * θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have h1 : (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  exact ⟨hpos, hneg⟩

private lemma normSq_diff_sq_charPoly (θ : ℝ) {μ₁ μ₂ : ℂ} (h : IsAdvectionCharRoots θ μ₁ μ₂) :
    Complex.normSq ((μ₁ - μ₂) ^ 2) =
      425 - 456 * Real.cos θ + 96 * Real.cos θ ^ 2 + 16 * Real.cos θ ^ 3 := by
  rcases (isAdvectionCharRoots_iff_vieta θ μ₁ μ₂).mp h with ⟨hsum, hprod⟩
  rcases exp_I_mul_eq_cos_sin θ with ⟨hpos, hneg⟩
  have hdiff : (μ₁ - μ₂) ^ 2 =
      ((2 * Real.cos θ ^ 2 + 20 * Real.cos θ - 13 : ℝ) : ℂ) +
        ((-2 * Real.sin θ * (Real.cos θ + 8) : ℝ) : ℂ) * Complex.I := by
    have hsq : (μ₁ - μ₂) ^ 2 = (μ₁ + μ₂) ^ 2 - 4 * (μ₁ * μ₂) := by ring
    rw [hsq, hsum, hprod, hpos, hneg]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sq]
      norm_num [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
      linear_combination -hsc
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sq]
      norm_num [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
  rw [hdiff, Complex.normSq_add_mul_I]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  linear_combination (4 * (Real.cos θ + 8) ^ 2) * hsc

/-- **Lemma 3.2 (`lm:anal_sc_sw_diff`)**: The two roots `μ₁, μ₂` of the HV characteristic
polynomial satisfy `3 ≤ ‖μ₁ - μ₂‖` uniformly for all `θ : ℝ`. -/
theorem norm_sub_roots_charPoly_ge_three (θ : ℝ) {μ₁ μ₂ : ℂ}
    (h : IsAdvectionCharRoots θ μ₁ μ₂) : 3 ≤ ‖μ₁ - μ₂‖ := by
  have hcos_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hpoly :
      81 ≤ 425 - 456 * Real.cos θ + 96 * Real.cos θ ^ 2 + 16 * Real.cos θ ^ 3 := by
    have hfac :
        (425 - 456 * Real.cos θ + 96 * Real.cos θ ^ 2 + 16 * Real.cos θ ^ 3) - 81 =
          8 * (1 - Real.cos θ) * (43 - 14 * Real.cos θ - 2 * Real.cos θ ^ 2) := by ring
    have h1 : 0 ≤ 1 - Real.cos θ := by linarith
    have h2 : 0 ≤ 43 - 14 * Real.cos θ - 2 * Real.cos θ ^ 2 := by nlinarith
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) h1) h2]
  have hnorm4 : (81 : ℝ) ≤ ‖μ₁ - μ₂‖ ^ 4 := by
    have hns : Complex.normSq ((μ₁ - μ₂) ^ 2) = ‖μ₁ - μ₂‖ ^ 4 := by
      rw [Complex.normSq_eq_norm_sq, norm_pow]
      ring
    linarith [normSq_diff_sq_charPoly θ h]
  have hnonneg : 0 ≤ ‖μ₁ - μ₂‖ := norm_nonneg _
  have hsq : 9 ≤ ‖μ₁ - μ₂‖ ^ 2 := by nlinarith [sq_nonneg (‖μ₁ - μ₂‖ ^ 2 - 9)]
  nlinarith [sq_nonneg (‖μ₁ - μ₂‖ - 3)]

/-- Corollary of Lemma 3.2 (`lm:anal_sc_sw_diff`): there exists `C > 0` (`C = 2`) such that
`C < ‖μ₁ - μ₂‖` for all `θ : ℝ` and all root pairs `μ₁, μ₂`. -/
theorem exists_pos_lt_norm_sub_roots_charPoly :
    ∃ C > 0, ∀ (θ : ℝ) (μ₁ μ₂ : ℂ), IsAdvectionCharRoots θ μ₁ μ₂ → C < ‖μ₁ - μ₂‖ := by
  refine ⟨2, by norm_num, fun θ μ₁ μ₂ h ↦ ?_⟩
  linarith [norm_sub_roots_charPoly_ge_three θ h]

/-- **Lemma 3.3 (`lm:anal_sc_sw_stab`)**: Every root `μ` of `charPolyAdvection θ` lies in the
closed right half-plane `0 ≤ μ.re` for all `θ : ℝ`. -/
theorem re_root_charPoly_nonneg (θ : ℝ) {μ : ℂ} (h : charPolyAdvection θ μ = 0) : 0 ≤ μ.re := by
  rcases exp_I_mul_eq_cos_sin θ with ⟨hpos, hneg⟩
  have hcos_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  by_cases hc1 : Real.cos θ = 1
  · have hs0 : Real.sin θ = 0 := sq_eq_zero_iff.mp (by rw [hsc, hc1]; ring)
    have hfac : charPolyAdvection θ μ = μ * (μ - 3) := by
      rw [charPolyAdvection_apply, hpos, hneg, hc1, hs0]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero] at h
    rcases h with rfl | rfl
    · simp
    · norm_num
  · have hc_lt : Real.cos θ < 1 := lt_of_le_of_ne hcos_hi hc1
    by_contra hre_lt
    push Not at hre_lt
    have hre : Complex.re (charPolyAdvection θ μ) = 0 := by rw [h, Complex.zero_re]
    have him : Complex.im (charPolyAdvection θ μ) = 0 := by rw [h, Complex.zero_im]
    rw [charPolyAdvection_apply, hpos, hneg] at hre him
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, zero_div, mul_zero,
      mul_one, sub_zero, add_zero, zero_add, zero_sub, sq] at hre him
    set x := μ.re
    set y := μ.im
    set c := Real.cos θ
    set s := Real.sin θ
    have hR1 : y ^ 2 + s * y = x ^ 2 - (2 + c) * x + (4 - 4 * c) := by linarith
    have hI1 : (2 * x - (2 + c)) * y = -s * (x + 3) := by linarith
    have hElim :
        (x ^ 2 - (2 + c) * x + (4 - 4 * c)) * (2 * x - (2 + c)) ^ 2 -
          (1 - c ^ 2) * (x + 3) * (5 + c - x) = 0 := by
      calc
        (x ^ 2 - (2 + c) * x + (4 - 4 * c)) * (2 * x - (2 + c)) ^ 2 -
            (1 - c ^ 2) * (x + 3) * (5 + c - x)
            = (y ^ 2 + s * y) * (2 * x - (2 + c)) ^ 2 -
                s ^ 2 * (x + 3) * (5 + c - x) := by rw [hR1, hsc]
        _ = ((2 * x - (2 + c)) * y) ^ 2 + s * ((2 * x - (2 + c)) * y) * (2 * x - (2 + c)) -
                s ^ 2 * (x + 3) * (5 + c - x) := by ring
        _ = (-s * (x + 3)) ^ 2 + s * (-s * (x + 3)) * (2 * x - (2 + c)) -
                s ^ 2 * (x + 3) * (5 + c - x) := by rw [hI1]
        _ = 0 := by ring
    have hdecomp :
        (x ^ 2 - (2 + c) * x + (4 - 4 * c)) * (2 * x - (2 + c)) ^ 2 -
            (1 - c ^ 2) * (x + 3) * (5 + c - x) =
          4 * (x ^ 2) ^ 2 + 8 * (2 + c) * (-x) * x ^ 2 +
            ((2 * c + 1) ^ 2 + 36) * x ^ 2 +
            (42 - 3 * c - 12 * c ^ 2) * (-x) + (1 - c) ^ 3 := by ring
    have h1 : 0 ≤ 4 * (x ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ 8 * (2 + c) * (-x) * x ^ 2 := by
      have : 0 ≤ 2 + c := by linarith
      have : 0 ≤ -x := by linarith
      positivity
    have h3 : 0 ≤ ((2 * c + 1) ^ 2 + 36) * x ^ 2 := by positivity
    have h4 : 0 ≤ (42 - 3 * c - 12 * c ^ 2) * (-x) := by
      have : 0 ≤ 42 - 3 * c - 12 * c ^ 2 := by nlinarith
      have : 0 ≤ -x := by linarith
      positivity
    have h5 : 0 < (1 - c) ^ 3 := by
      have : 0 < 1 - c := by linarith
      positivity
    linarith

end CharacteristicRoots

/-! ### Taylor Remainder `c₁(θ)` and Puiseux Root Expansions `μ₁(θ), μ₂(θ)`
(`eq:anal_adv_sqrt`–`eq:anal_adv_c2`) -/

section RootAsymptotics

private noncomputable def taylorNum0 (t : ℝ) : ℂ :=
  -8 + 7 * Complex.exp (-Complex.I * t) + Complex.exp (Complex.I * t) +
    4 * Complex.I * t + 2 * Complex.I * t * Complex.exp (-Complex.I * t) + 2 * (t : ℂ) ^ 2

private noncomputable def taylorNum1 (t : ℝ) : ℂ :=
  -5 * Complex.I * Complex.exp (-Complex.I * t) + Complex.I * Complex.exp (Complex.I * t) +
    4 * Complex.I + 2 * (t : ℂ) * Complex.exp (-Complex.I * t) + 4 * (t : ℂ)

private noncomputable def taylorNum2 (t : ℝ) : ℂ :=
  -3 * Complex.exp (-Complex.I * t) - Complex.exp (Complex.I * t) -
    2 * Complex.I * (t : ℂ) * Complex.exp (-Complex.I * t) + 4

private noncomputable def taylorNum3 (t : ℝ) : ℂ :=
  Complex.I * Complex.exp (-Complex.I * t) - Complex.I * Complex.exp (Complex.I * t) -
    2 * (t : ℂ) * Complex.exp (-Complex.I * t)

private noncomputable def taylorNum4 (t : ℝ) : ℂ :=
  -Complex.exp (-Complex.I * t) + Complex.exp (Complex.I * t) +
    2 * Complex.I * (t : ℂ) * Complex.exp (-Complex.I * t)

private noncomputable def taylorNum5 (t : ℝ) : ℂ :=
  3 * Complex.I * Complex.exp (-Complex.I * t) + Complex.I * Complex.exp (Complex.I * t) +
    2 * (t : ℂ) * Complex.exp (-Complex.I * t)

private lemma hasDerivAt_ofReal_complex (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  Complex.ofRealCLM.hasDerivAt

private lemma hasDerivAt_cexp_neg_I (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * s))
      (-Complex.I * Complex.exp (-Complex.I * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
    simpa using (hasDerivAt_ofReal_complex t).const_mul (-Complex.I)
  exact ((Complex.hasDerivAt_exp (-Complex.I * (t : ℂ))).comp t h1).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_cexp_pos_I (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s))
      (Complex.I * Complex.exp (Complex.I * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (hasDerivAt_ofReal_complex t).const_mul Complex.I
  exact ((Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp t h1).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_taylorNum0 (t : ℝ) : HasDerivAt taylorNum0 (taylorNum1 t) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
    have hmul := (hasDerivAt_ofReal_complex t).mul (hasDerivAt_ofReal_complex t)
    convert hmul using 1
    · ext s; simp [sq]
    · ring
  have htot :=
    (((((hasDerivAt_const t (-8 : ℂ)).add ((hasDerivAt_cexp_neg_I t).const_mul (7 : ℂ))).add
      (hasDerivAt_cexp_pos_I t)).add
        ((hasDerivAt_ofReal_complex t).const_mul (4 * Complex.I))).add
      (((hasDerivAt_ofReal_complex t).const_mul (2 * Complex.I)).mul
        (hasDerivAt_cexp_neg_I t))).add (hsq.const_mul (2 : ℂ))
  exact htot.congr_deriv (by dsimp only [taylorNum1]; ring_nf; simp only [Complex.I_sq]; ring)

private lemma hasDerivAt_taylorNum1 (t : ℝ) : HasDerivAt taylorNum1 (taylorNum2 t) t := by
  have htot :=
    (((((hasDerivAt_cexp_neg_I t).const_mul (-5 * Complex.I)).add
      ((hasDerivAt_cexp_pos_I t).const_mul Complex.I)).add
      (hasDerivAt_const t (4 * Complex.I))).add
      (((hasDerivAt_ofReal_complex t).const_mul (2 : ℂ)).mul (hasDerivAt_cexp_neg_I t))).add
      ((hasDerivAt_ofReal_complex t).const_mul (4 : ℂ))
  exact htot.congr_deriv (by dsimp only [taylorNum2]; ring_nf; simp only [Complex.I_sq]; ring)

private lemma hasDerivAt_taylorNum2 (t : ℝ) : HasDerivAt taylorNum2 (taylorNum3 t) t := by
  have htot :=
    ((((hasDerivAt_cexp_neg_I t).const_mul (-3 : ℂ)).sub (hasDerivAt_cexp_pos_I t)).sub
      (((hasDerivAt_ofReal_complex t).const_mul (2 * Complex.I)).mul
        (hasDerivAt_cexp_neg_I t))).add (hasDerivAt_const t (4 : ℂ))
  exact htot.congr_deriv (by dsimp only [taylorNum3]; ring_nf; simp only [Complex.I_sq]; ring)

private lemma hasDerivAt_taylorNum3 (t : ℝ) : HasDerivAt taylorNum3 (taylorNum4 t) t := by
  have htot :=
    (((hasDerivAt_cexp_neg_I t).const_mul Complex.I).sub
      ((hasDerivAt_cexp_pos_I t).const_mul Complex.I)).sub
      (((hasDerivAt_ofReal_complex t).const_mul (2 : ℂ)).mul (hasDerivAt_cexp_neg_I t))
  exact htot.congr_deriv (by dsimp only [taylorNum4]; ring_nf; simp only [Complex.I_sq]; ring)

private lemma hasDerivAt_taylorNum4 (t : ℝ) : HasDerivAt taylorNum4 (taylorNum5 t) t := by
  have htot :=
    ((hasDerivAt_cexp_neg_I t).neg.add (hasDerivAt_cexp_pos_I t)).add
      (((hasDerivAt_ofReal_complex t).const_mul (2 * Complex.I)).mul (hasDerivAt_cexp_neg_I t))
  exact htot.congr_deriv (by dsimp only [taylorNum5]; ring_nf; simp only [Complex.I_sq]; ring)

private lemma norm_le_of_hasDerivAt_bound {f f' : ℝ → ℂ} {M : ℝ} {k : ℕ}
    (hf0 : f 0 = 0) (hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s) (hM : 0 ≤ M)
    {t : ℝ} (hbound : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖f' s‖ ≤ M * |s| ^ k) :
    ‖f t‖ ≤ M * |t| ^ (k + 1) := by
  have hbound' : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖f' s‖ ≤ M * |t| ^ k := by
    intro s hs
    have habs : |s| ≤ |t| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]
        exact le_trans h2 (le_abs_self t)
      · rw [abs_of_nonpos h2]
        exact le_trans (neg_le_neg h1) (neg_le_abs t)
    exact le_trans (hbound s hs)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) habs k) hM)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound' (convex_uIcc 0 t)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  linarith [show M * |t| ^ (k + 1) = M * |t| ^ k * |t| by rw [pow_succ]; ring]

private lemma norm_taylorNum0_le {θ : ℝ} (hθ : |θ| ≤ 1) : ‖taylorNum0 θ‖ ≤ 6 * |θ| ^ 5 := by
  have hb5 : ∀ s : ℝ, |s| ≤ 1 → ‖taylorNum5 s‖ ≤ 6 * |s| ^ 0 := by
    intro s hs
    simp only [pow_zero, mul_one, taylorNum5]
    refine le_trans (norm_three_sum_le _ _ _) ?_
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, norm_exp_neg_I_real,
      norm_exp_I_real, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hs_le : ∀ {t : ℝ}, |t| ≤ 1 → ∀ s ∈ Set.uIcc (0 : ℝ) t, |s| ≤ 1 := by
    intro t ht s hs
    rw [abs_le] at ht ⊢
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hb4 : ∀ t : ℝ, |t| ≤ 1 → ‖taylorNum4 t‖ ≤ 6 * |t| ^ 1 := fun t ht ↦
    norm_le_of_hasDerivAt_bound (by dsimp [taylorNum4]; simp) hasDerivAt_taylorNum4 (by norm_num)
      fun s hs ↦ hb5 s (hs_le ht s hs)
  have hb3 : ∀ t : ℝ, |t| ≤ 1 → ‖taylorNum3 t‖ ≤ 6 * |t| ^ 2 := fun t ht ↦
    norm_le_of_hasDerivAt_bound (by dsimp [taylorNum3]; simp) hasDerivAt_taylorNum3 (by norm_num)
      fun s hs ↦ hb4 s (hs_le ht s hs)
  have hb2 : ∀ t : ℝ, |t| ≤ 1 → ‖taylorNum2 t‖ ≤ 6 * |t| ^ 3 := fun t ht ↦
    norm_le_of_hasDerivAt_bound (by dsimp [taylorNum2]; simp; norm_num) hasDerivAt_taylorNum2
      (by norm_num) fun s hs ↦ hb3 s (hs_le ht s hs)
  have hb1 : ∀ t : ℝ, |t| ≤ 1 → ‖taylorNum1 t‖ ≤ 6 * |t| ^ 4 := fun t ht ↦
    norm_le_of_hasDerivAt_bound (by dsimp [taylorNum1]; simp; ring) hasDerivAt_taylorNum1
      (by norm_num) fun s hs ↦ hb2 s (hs_le ht s hs)
  exact norm_le_of_hasDerivAt_bound (by dsimp [taylorNum0]; simp; norm_num) hasDerivAt_taylorNum0
    (by norm_num) fun s hs ↦ hb1 s (hs_le hθ s hs)

/-- Fourth-order Taylor remainder `c₁(θ)` satisfying `a(θ) + b(θ) = i θ + c₁(θ) θ⁴`
(`section_anal.tex` L76–79). -/
noncomputable def advectionRootRemC1 (θ : ℝ) : ℂ :=
  if θ = 0 then (1 / 60 : ℂ)
  else (advectionSymbolA θ + advectionSymbolB θ - Complex.I * θ) / (θ : ℂ) ^ 4

theorem advectionRootRemC1_def (θ : ℝ) :
    advectionRootRemC1 θ =
      if θ = 0 then (1 / 60 : ℂ)
      else (advectionSymbolA θ + advectionSymbolB θ - Complex.I * θ) / (θ : ℂ) ^ 4 := by rfl

@[simp]
theorem advectionRootRemC1_zero : advectionRootRemC1 0 = (1 / 60 : ℂ) := by
  simp [advectionRootRemC1_def]

/-- Exact fourth-order consistency identity `a(θ) + b(θ) = i θ + c₁(θ) θ⁴` (`section_anal.tex`
L77). -/
theorem advectionSymbolA_add_advectionSymbolB_eq (θ : ℝ) :
    advectionSymbolA θ + advectionSymbolB θ =
      Complex.I * θ + advectionRootRemC1 θ * (θ : ℂ) ^ 4 := by
  by_cases hθ : θ = 0
  · subst hθ
    simp
    norm_num
  · rw [advectionRootRemC1_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]
    have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    have hθc4 : (θ : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hθc
    field_simp [hθc4, hθc]
    ring

/-- Global uniform bound `‖c₁(θ)‖ ≤ 12` for all `θ : ℝ`. -/
theorem norm_advectionRootRemC1_le (θ : ℝ) : ‖advectionRootRemC1 θ‖ ≤ 12 := by
  by_cases hθ : θ = 0
  · subst hθ
    rw [advectionRootRemC1_zero]
    norm_num
  · rw [advectionRootRemC1_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]
    have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    have habs_pos : 0 < |θ| := abs_pos.mpr hθ
    by_cases hle : |θ| ≤ 1
    · have hnum :
          advectionSymbolA θ + advectionSymbolB θ - Complex.I * θ =
            taylorNum0 θ / (2 * Complex.I * (θ : ℂ)) := by
        rw [advectionSymbolA_of_ne_zero hθ, advectionSymbolB_def]
        dsimp [taylorNum0]
        have hden : (2 : ℂ) * Complex.I * (θ : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hθc
        field_simp [hden, hθc]
        simp only [Complex.I_sq]
        ring
      rw [hnum, norm_div, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
      have h0 := norm_taylorNum0_le hle
      rw [div_le_iff₀ (by positivity)]
      calc
        ‖taylorNum0 θ‖ / (2 * |θ|) ≤ (6 * |θ| ^ 5) / (2 * |θ|) :=
          div_le_div_of_nonneg_right h0 (by positivity)
        _ = 3 * |θ| ^ 4 := by field_simp [habs_pos.ne']; ring
        _ ≤ 12 * |θ| ^ 4 := by
          have : 0 ≤ |θ| ^ 4 := by positivity
          linarith
    · push Not at hle
      have hA : ‖advectionSymbolA θ‖ ≤ 8 := by
        rw [advectionSymbolA_of_ne_zero hθ, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        have htop :
            ‖(-8 : ℂ) + 7 * Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ)‖ ≤ 16 := by
          refine le_trans (norm_three_sum_le _ _ _) ?_
          simp only [norm_neg, norm_mul, Complex.norm_ofNat, norm_exp_neg_I_real, norm_exp_I_real]
          norm_num
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hB : ‖advectionSymbolB θ‖ ≤ 3 := by
        rw [advectionSymbolB_def]
        refine le_trans (norm_add_le _ _) ?_
        simp only [Complex.norm_ofNat, norm_exp_neg_I_real]
        norm_num
      have htop2 : ‖advectionSymbolA θ + advectionSymbolB θ - Complex.I * θ‖ ≤ 12 * |θ| ^ 4 := by
        have htri :
            ‖advectionSymbolA θ + advectionSymbolB θ - Complex.I * θ‖ ≤
              ‖advectionSymbolA θ‖ + ‖advectionSymbolB θ‖ + ‖Complex.I * θ‖ := by
          linarith [norm_sub_le (advectionSymbolA θ + advectionSymbolB θ) (Complex.I * θ),
            norm_add_le (advectionSymbolA θ) (advectionSymbolB θ)]
        have hIθ : ‖Complex.I * (θ : ℂ)‖ = |θ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hp_sq : |θ| ≤ |θ| ^ 2 := by nlinarith
        have hp1 : |θ| ≤ |θ| ^ 4 := by nlinarith [sq_nonneg |θ|]
        have hp2 : 1 ≤ |θ| ^ 4 := by linarith
        linarith
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
      exact htop2

/-- Existence of a global uniform bound `C₁ > 0` on `‖c₁(θ)‖` (`section_anal.tex` L79). -/
theorem exists_bound_advectionRootRemC1 : ∃ C₁ > 0, ∀ θ : ℝ, ‖advectionRootRemC1 θ‖ ≤ C₁ :=
  ⟨12, by norm_num, norm_advectionRootRemC1_le⟩

private lemma isAdvectionCharRoots_quad (θ : ℝ) :
    let b := 2 + Complex.exp (-Complex.I * θ)
    let d := 4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
      (1 / 2 : ℂ) * Complex.exp (Complex.I * θ)
    let w := Classical.choose (IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * d) Nat.zero_lt_two)
    IsAdvectionCharRoots θ ((b + w) / 2) ((b - w) / 2) := by
  intro b d w
  rw [isAdvectionCharRoots_iff_vieta]
  have hw : w ^ 2 = b ^ 2 - 4 * d :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * d) Nat.zero_lt_two)
  exact ⟨by ring, by linear_combination -hw / 4⟩

/-- Physical characteristic root `μ₁(θ) = i θ - (1/2) c₂(θ) θ⁵` of `charPolyAdvection θ`, chosen
as the root closer to `i θ` (`eq:anal_adv_eigs`). -/
noncomputable def advectionRoot1 (θ : ℝ) : ℂ :=
  let b := 2 + Complex.exp (-Complex.I * θ)
  let d := 4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
    (1 / 2 : ℂ) * Complex.exp (Complex.I * θ)
  let w := Classical.choose (IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * d) Nat.zero_lt_two)
  let r1 := (b + w) / 2
  let r2 := (b - w) / 2
  if ‖r1 - Complex.I * θ‖ ≤ ‖r2 - Complex.I * θ‖ then r1 else r2

/-- Parasitic characteristic root `μ₂(θ) = b(θ) - i θ + (1/2) c₂(θ) θ⁵` of `charPolyAdvection θ`
(`eq:anal_adv_eigs`). -/
noncomputable def advectionRoot2 (θ : ℝ) : ℂ :=
  let b := 2 + Complex.exp (-Complex.I * θ)
  let d := 4 - (7 / 2 : ℂ) * Complex.exp (-Complex.I * θ) -
    (1 / 2 : ℂ) * Complex.exp (Complex.I * θ)
  let w := Classical.choose (IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * d) Nat.zero_lt_two)
  let r1 := (b + w) / 2
  let r2 := (b - w) / 2
  if ‖r1 - Complex.I * θ‖ ≤ ‖r2 - Complex.I * θ‖ then r2 else r1

/-- `advectionRoot1 θ` and `advectionRoot2 θ` form a root pair of `charPolyAdvection θ` for every
`θ : ℝ`. -/
theorem isAdvectionCharRoots_advectionRoot (θ : ℝ) :
    IsAdvectionCharRoots θ (advectionRoot1 θ) (advectionRoot2 θ) := by
  dsimp [advectionRoot1, advectionRoot2]
  split_ifs
  · exact isAdvectionCharRoots_quad θ
  · exact isAdvectionCharRoots_symm (isAdvectionCharRoots_quad θ)

theorem norm_advectionRoot1_sub_le_advectionRoot2_sub (θ : ℝ) :
    ‖advectionRoot1 θ - Complex.I * θ‖ ≤ ‖advectionRoot2 θ - Complex.I * θ‖ := by
  dsimp [advectionRoot1, advectionRoot2]
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

/-- Lower bound `3 / 2 ≤ ‖μ₂(θ) - i θ‖` for all `θ : ℝ`. -/
theorem three_halves_le_norm_advectionRoot2_sub (θ : ℝ) :
    (3 / 2 : ℝ) ≤ ‖advectionRoot2 θ - Complex.I * θ‖ := by
  have hsep := norm_sub_roots_charPoly_ge_three θ (isAdvectionCharRoots_advectionRoot θ)
  have hle := norm_advectionRoot1_sub_le_advectionRoot2_sub θ
  have htri :
      ‖advectionRoot1 θ - advectionRoot2 θ‖ ≤
        ‖advectionRoot1 θ - Complex.I * θ‖ + ‖advectionRoot2 θ - Complex.I * θ‖ := by
    have heq :
        advectionRoot1 θ - advectionRoot2 θ =
          (advectionRoot1 θ - Complex.I * θ) - (advectionRoot2 θ - Complex.I * θ) := by ring
    rw [heq]
    exact norm_sub_le _ _
  linarith

private lemma advectionRoot_sub_prod_eq (θ : ℝ) :
    (advectionRoot1 θ - Complex.I * θ) * (advectionRoot2 θ - Complex.I * θ) =
      -Complex.I * advectionRootRemC1 θ * (θ : ℂ) ^ 5 := by
  have hroot := (isAdvectionCharRoots_advectionRoot θ) (Complex.I * θ)
  have hsym := charPolyAdvection_eq_symbol θ (Complex.I * θ)
  have hab := advectionSymbolA_add_advectionSymbolB_eq θ
  calc
    (advectionRoot1 θ - Complex.I * θ) * (advectionRoot2 θ - Complex.I * θ)
        = (Complex.I * θ - advectionRoot1 θ) * (Complex.I * θ - advectionRoot2 θ) := by ring
    _ = charPolyAdvection θ (Complex.I * θ) := hroot.symm
    _ = (Complex.I * θ) ^ 2 - advectionSymbolB θ * (Complex.I * θ) -
          Complex.I * (θ : ℂ) * advectionSymbolA θ := hsym
    _ = Complex.I * (θ : ℂ) * (Complex.I * θ - (advectionSymbolA θ + advectionSymbolB θ)) := by
          ring
    _ = Complex.I * (θ : ℂ) * (-advectionRootRemC1 θ * (θ : ℂ) ^ 4) := by rw [hab]; ring
    _ = -Complex.I * advectionRootRemC1 θ * (θ : ℂ) ^ 5 := by ring

/-- Bounded fifth-order root expansion remainder `c₂(θ)` (`eq:anal_adv_sqrt`–`eq:anal_adv_c2`). -/
noncomputable def advectionRootRemC2 (θ : ℝ) : ℂ :=
  2 * Complex.I * advectionRootRemC1 θ / (advectionRoot2 θ - Complex.I * θ)

theorem advectionRootRemC2_def (θ : ℝ) :
    advectionRootRemC2 θ =
      2 * Complex.I * advectionRootRemC1 θ / (advectionRoot2 θ - Complex.I * θ) := by rfl

/-- Fifth-order Puiseux/Taylor expansion `μ₁(θ) = i θ - (1/2) c₂(θ) θ⁵` (`eq:anal_adv_eigs`). -/
theorem advectionRoot1_eq (θ : ℝ) :
    advectionRoot1 θ = Complex.I * θ - (1 / 2 : ℂ) * advectionRootRemC2 θ * (θ : ℂ) ^ 5 := by
  have hne : advectionRoot2 θ - Complex.I * θ ≠ 0 := by
    intro h0
    have hge := three_halves_le_norm_advectionRoot2_sub θ
    rw [h0, norm_zero] at hge
    linarith
  have hprod := advectionRoot_sub_prod_eq θ
  rw [advectionRootRemC2_def]
  have h1 :
      (1 / 2 : ℂ) * (2 * Complex.I * advectionRootRemC1 θ / (advectionRoot2 θ - Complex.I * θ)) *
          (θ : ℂ) ^ 5 =
        -((advectionRoot1 θ - Complex.I * θ) * (advectionRoot2 θ - Complex.I * θ)) /
          (advectionRoot2 θ - Complex.I * θ) := by
    calc
      (1 / 2 : ℂ) * (2 * Complex.I * advectionRootRemC1 θ / (advectionRoot2 θ - Complex.I * θ)) *
            (θ : ℂ) ^ 5
          = -(-Complex.I * advectionRootRemC1 θ * (θ : ℂ) ^ 5) /
              (advectionRoot2 θ - Complex.I * θ) := by ring
      _ = -((advectionRoot1 θ - Complex.I * θ) * (advectionRoot2 θ - Complex.I * θ)) /
              (advectionRoot2 θ - Complex.I * θ) := by rw [hprod]
  rw [h1, neg_div, mul_div_cancel_right₀ _ hne]
  ring

/-- Fifth-order expansion `μ₂(θ) = b(θ) - i θ + (1/2) c₂(θ) θ⁵` (`eq:anal_adv_eigs`). -/
theorem advectionRoot2_eq (θ : ℝ) :
    advectionRoot2 θ =
      advectionSymbolB θ - Complex.I * θ + (1 / 2 : ℂ) * advectionRootRemC2 θ * (θ : ℂ) ^ 5 := by
  rcases (isAdvectionCharRoots_iff_vieta θ (advectionRoot1 θ) (advectionRoot2 θ)).mp
    (isAdvectionCharRoots_advectionRoot θ) with ⟨hsum, _⟩
  have h1 := advectionRoot1_eq θ
  rw [advectionSymbolB_def]
  linear_combination hsum - h1

/-- Quadratic identity `2 (b(θ) - 2 i θ) c₂(θ) + c₂(θ)² θ⁵ = 4 i c₁(θ)` (`eq:anal_adv_c2`). -/
theorem advectionRootRemC2_quadratic_eq (θ : ℝ) :
    2 * (advectionSymbolB θ - 2 * Complex.I * θ) * advectionRootRemC2 θ +
      advectionRootRemC2 θ ^ 2 * (θ : ℂ) ^ 5 = 4 * Complex.I * advectionRootRemC1 θ := by
  have hne : advectionRoot2 θ - Complex.I * θ ≠ 0 := by
    intro h0
    have hge := three_halves_le_norm_advectionRoot2_sub θ
    rw [h0, norm_zero] at hge
    linarith
  have h2 := advectionRoot2_eq θ
  have hlin :
      2 * (advectionSymbolB θ - 2 * Complex.I * θ) + advectionRootRemC2 θ * (θ : ℂ) ^ 5 =
        2 * (advectionRoot2 θ - Complex.I * θ) := by
    rw [h2]
    ring
  calc
    2 * (advectionSymbolB θ - 2 * Complex.I * θ) * advectionRootRemC2 θ +
        advectionRootRemC2 θ ^ 2 * (θ : ℂ) ^ 5
        = advectionRootRemC2 θ *
            (2 * (advectionSymbolB θ - 2 * Complex.I * θ) +
              advectionRootRemC2 θ * (θ : ℂ) ^ 5) := by
          ring
    _ = advectionRootRemC2 θ * (2 * (advectionRoot2 θ - Complex.I * θ)) := by rw [hlin]
    _ = (2 * Complex.I * advectionRootRemC1 θ / (advectionRoot2 θ - Complex.I * θ)) *
          (2 * (advectionRoot2 θ - Complex.I * θ)) := by rw [advectionRootRemC2_def]
    _ = 4 * Complex.I * advectionRootRemC1 θ := by
          field_simp [hne]
          ring

/-- Global uniform bound `‖c₂(θ)‖ ≤ 16` for all `θ : ℝ`. -/
theorem norm_advectionRootRemC2_le (θ : ℝ) : ‖advectionRootRemC2 θ‖ ≤ 16 := by
  rw [advectionRootRemC2_def, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one]
  have hc1 := norm_advectionRootRemC1_le θ
  have hden := three_halves_le_norm_advectionRoot2_sub θ
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Existence of a global uniform bound `C₂ > 0` on `‖c₂(θ)‖` (`section_anal.tex` L84). -/
theorem exists_bound_advectionRootRemC2 : ∃ C₂ > 0, ∀ θ : ℝ, ‖advectionRootRemC2 θ‖ ≤ C₂ :=
  ⟨16, by norm_num, norm_advectionRootRemC2_le⟩

private lemma norm_root_le_five_of_vieta {θ : ℝ} {r₁ r₂ : ℂ}
    (h : IsAdvectionCharRoots θ r₁ r₂) : ‖r₁‖ ≤ 5 := by
  rcases (isAdvectionCharRoots_iff_vieta θ r₁ r₂).mp h with ⟨hsum, hprod⟩
  have hsum_b : ‖r₁ + r₂‖ ≤ 3 := by
    rw [hsum]
    refine le_trans (norm_add_le _ _) ?_
    simp only [Complex.norm_ofNat, norm_exp_neg_I_real]
    norm_num
  have hprod_b : ‖r₁ * r₂‖ ≤ 8 := by
    rw [hprod]
    refine le_trans (norm_three_sub_le _ _ _) ?_
    simp only [norm_mul, Complex.norm_ofNat, norm_div, norm_exp_neg_I_real, norm_exp_I_real]
    norm_num
  have hsq : ‖r₁‖ ^ 2 ≤ 3 * ‖r₁‖ + 8 := by
    have heq : r₁ ^ 2 = (r₁ + r₂) * r₁ - r₁ * r₂ := by ring
    calc
      ‖r₁‖ ^ 2 = ‖r₁ ^ 2‖ := (norm_pow r₁ 2).symm
      _ = ‖(r₁ + r₂) * r₁ - r₁ * r₂‖ := by rw [heq]
      _ ≤ ‖(r₁ + r₂) * r₁‖ + ‖r₁ * r₂‖ := norm_sub_le _ _
      _ = ‖r₁ + r₂‖ * ‖r₁‖ + ‖r₁ * r₂‖ := by rw [norm_mul]
      _ ≤ 3 * ‖r₁‖ + 8 := add_le_add (mul_le_mul_of_nonneg_right hsum_b (norm_nonneg _)) hprod_b
  nlinarith [norm_nonneg r₁]

theorem norm_advectionRoot1_le (θ : ℝ) : ‖advectionRoot1 θ‖ ≤ 5 :=
  norm_root_le_five_of_vieta (isAdvectionCharRoots_advectionRoot θ)

theorem norm_advectionRoot2_le (θ : ℝ) : ‖advectionRoot2 θ‖ ≤ 5 :=
  norm_root_le_five_of_vieta (isAdvectionCharRoots_symm (isAdvectionCharRoots_advectionRoot θ))

theorem norm_advectionRoot1_le_nine_mul_abs (θ : ℝ) : ‖advectionRoot1 θ‖ ≤ 9 * |θ| := by
  by_cases hle : |θ| ≤ 1
  · rw [advectionRoot1_eq]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hp : |θ| ^ 5 ≤ |θ| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg θ) hle (by decide : 1 ≤ 5)
    have hc2 := norm_advectionRootRemC2_le θ
    have hprod : ‖advectionRootRemC2 θ‖ * |θ| ^ 5 ≤ 16 * |θ| := by
      nlinarith [abs_nonneg θ, norm_nonneg (advectionRootRemC2 θ)]
    linarith
  · push Not at hle
    linarith [norm_advectionRoot1_le θ]

end RootAsymptotics

end Papers.arxiv_2308_10357
