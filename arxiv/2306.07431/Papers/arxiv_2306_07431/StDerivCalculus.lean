module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v1), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2306_07431.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Calculus of the $(s,t)$-Derivative Operator $\mathbf{D}_{s,t}$

This module formalizes Section 2.3 (Examples 2–3 and Proposition 3, lines 270–307) of Ronald
Orozco López, *Deformed Newton's $(s,t)$-Binomial Series and Generating Functions of Generalized
Central Binomial Coefficients and Generalized Catalan Numbers* (`arXiv:2306.07431v1`).

## Main declarations

- `phi_of_disc_eq_zero`, `phi'_of_disc_eq_zero`, `genFibSeq_of_disc_eq_zero`: characteristic
  roots and generalized Fibonacci sequence in the degenerate discriminant case $s^2 + 4t = 0$.
- `stDeriv_pow`, `stDeriv_pow_eq_genFibSeq`: $\mathbf{D}_{s,t}(x^n) = \{n\}_{s,t} x^{n-1}$
  for $s^2 + 4t \ne 0$ and unconditionally for all $s, t \in \mathbb{C}$ (Example 2).
- `stDeriv_exp_pos_disc`, `stDeriv_exp_zero_disc`, `stDeriv_exp_neg_disc`,
  `stDeriv_exp_at_zero`, `tendsto_stDeriv_exp_zero`, `continuous_stDeriv_exp`,
  `hasDerivAt_stDeriv_exp_zero`, `differentiable_stDeriv_exp`: evaluation of
  $\mathbf{D}_{s,t}(e^x)$ across all three discriminant regimes $s^2 + 4t > 0$, $s^2 + 4t = 0$,
  and $s^2 + 4t < 0$, together with continuity and differentiability on all of $\mathbb{C}$
  (Example 3).
- `stDeriv_linear`, `stDeriv_mul₁`, `stDeriv_mul₂`, `stDeriv_div₁`, `stDeriv_div₂`, and their
  `_at_zero` and `_of_disc_eq_zero` companions: linearity, product rules, and quotient rules
  for $\mathbf{D}_{s,t}$ across all regimes (Proposition 3).

## Source correspondence

- Section 2.3, Example 2 (lines 270–276): `stDeriv_pow`, `stDeriv_pow_eq_genFibSeq`.
- Section 2.3, Example 3 (lines 278–289): `stDeriv_exp_pos_disc`, `stDeriv_exp_zero_disc`,
  `stDeriv_exp_neg_disc`, `stDeriv_exp_at_zero`, `tendsto_stDeriv_exp_zero`,
  `continuous_stDeriv_exp`, `hasDerivAt_stDeriv_exp_zero`, `differentiable_stDeriv_exp`.
- Section 2.3, Proposition 3 (lines 292–307): `stDeriv_linear`, `stDeriv_mul₁`, `stDeriv_mul₂`,
  `stDeriv_mul₁_at_zero`, `stDeriv_mul₂_at_zero`, `stDeriv_mul₁_of_disc_eq_zero`,
  `stDeriv_mul₂_of_disc_eq_zero`, `stDeriv_div₁`, `stDeriv_div₂`, `stDeriv_div₁_at_zero`,
  `stDeriv_div₂_at_zero`, `stDeriv_div₁_of_disc_eq_zero`, `stDeriv_div₂_of_disc_eq_zero`.
-/

namespace Papers.arxiv_2306_07431

public section

/-! ### Degenerate Discriminant ($s^2 + 4t = 0$) Preliminaries -/

/-- When $s^2 + 4t = 0$, the positive-branch characteristic root satisfies
$\varphi_{s,t} = s / 2$. -/
lemma phi_of_disc_eq_zero {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) : phi s t = s / 2 := by
  simp only [phi_def, hd, Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0), add_zero]

/-- When $s^2 + 4t = 0$, the conjugate characteristic root satisfies $\varphi'_{s,t} = s / 2$. -/
lemma phi'_of_disc_eq_zero {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) : phi' s t = s / 2 := by
  simp only [phi'_def, hd, Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0), sub_zero]

/-- In the degenerate case $s^2 + 4t = 0$, the $(s,t)$-Fibonacci sequence satisfies
$\{n\}_{s,t} = n (s/2)^{n-1}$ for every $n \in \mathbb{N}$. -/
theorem genFibSeq_of_disc_eq_zero {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) (n : ℕ) :
    genFibSeq s t n = (n : ℂ) * (s / 2) ^ (n - 1) := by
  have ht : t = -(s ^ 2 / 4) := by linear_combination hd / 4
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genFibSeq_succ_succ, ih1, ih2, ht]
    cases n with
    | zero =>
      simp
      ring
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

/-! ### Example 2: $(s,t)$-Derivative of Monomials $x^n$ -/

/-- Example 2 (lines 270–276): $\mathbf{D}_{s,t}(x^n) = \{n\}_{s,t} x^{n-1}$ for
$n \in \mathbb{N}$ when $s^2 + 4t \ne 0$. -/
theorem stDeriv_pow {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (n : ℕ) (x : ℂ) :
    stDeriv s t (fun z : ℂ => z ^ n) x = genFib s t n * x ^ (n - 1) := by
  by_cases hx : x = 0
  · subst hx
    rw [stDeriv_at_zero hd]
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp [genFib_one hd]
      | succ k => simp
  · rw [stDeriv_of_disc_ne_zero hd _ hx, mul_pow, mul_pow, ← sub_mul, genFib_def,
      Complex.cpow_natCast, Complex.cpow_natCast]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hpow : x ^ (m + 1) / x = x ^ m := by
        rw [pow_succ, mul_div_cancel_right₀ _ hx]
      calc
        ((phi s t ^ (m + 1) - phi' s t ^ (m + 1)) * x ^ (m + 1)) /
            ((phi s t - phi' s t) * x) =
          ((phi s t ^ (m + 1) - phi' s t ^ (m + 1)) / (phi s t - phi' s t)) *
            (x ^ (m + 1) / x) := by
          field_simp [phi_sub_phi'_ne_zero hd, hx]
        _ = ((phi s t ^ (m + 1) - phi' s t ^ (m + 1)) / (phi s t - phi' s t)) * x ^ m := by
          rw [hpow]

/-- Example 2 (unconditional form across all $s, t \in \mathbb{C}$, including $s^2 + 4t = 0$):
$\mathbf{D}_{s,t}(x^n) = \{n\}_{s,t} x^{n-1}$ using the recursive sequence `genFibSeq`. -/
theorem stDeriv_pow_eq_genFibSeq (s t : ℂ) (n : ℕ) (x : ℂ) :
    stDeriv s t (fun z : ℂ => z ^ n) x = genFibSeq s t n * x ^ (n - 1) := by
  by_cases hd : s ^ 2 + 4 * t = 0
  · rw [stDeriv_of_disc_eq_zero hd, (hasDerivAt_pow n ((s / 2) * x)).deriv,
      genFibSeq_of_disc_eq_zero hd, mul_pow]
    ring
  · rw [stDeriv_pow hd n x, genFib_natCast hd n]

/-! ### Example 3: $(s,t)$-Derivative of the Exponential Function $e^x$ -/

/-- Example 3 (lines 278–289), case $s^2 + 4t > 0$ for real $s, t$:
$\mathbf{D}_{s,t}(e^x) = \frac{2 e^{sx/2}}{\sqrt{s^2+4t}\,x}
\sinh\left(\frac{\sqrt{s^2+4t}}{2} x\right)$ for $x \ne 0$. -/
theorem stDeriv_exp_pos_disc {s t : ℝ} (hd : 0 < s ^ 2 + 4 * t) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t Complex.exp x =
      2 * Complex.exp ((s : ℂ) * x / 2) / ((Real.sqrt (s ^ 2 + 4 * t) : ℂ) * x) *
        Complex.sinh ((Real.sqrt (s ^ 2 + 4 * t) : ℂ) / 2 * x) := by
  have hd0 : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) ≠ 0 := by
    exact_mod_cast hd.ne'
  have hsqrt : (((s : ℂ) ^ 2 + 4 * (t : ℂ)) ^ ((1 : ℂ) / 2)) =
      (Real.sqrt (s ^ 2 + 4 * t) : ℂ) := by
    have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Real.sqrt_eq_rpow, Complex.ofReal_cpow hd.le]
    norm_num
  have hdiff : phi s t - phi' s t = (Real.sqrt (s ^ 2 + 4 * t) : ℂ) := by
    rw [phi_sub_phi', hsqrt]
  have hφ : phi s t * x = (s : ℂ) * x / 2 + (Real.sqrt (s ^ 2 + 4 * t) : ℂ) / 2 * x := by
    simp only [phi_def, hsqrt]
    ring
  have hφ' : phi' s t * x = (s : ℂ) * x / 2 - (Real.sqrt (s ^ 2 + 4 * t) : ℂ) / 2 * x := by
    simp only [phi'_def, hsqrt]
    ring
  rw [stDeriv_of_disc_ne_zero hd0 _ hx, hdiff, hφ, hφ', Complex.exp_add, Complex.exp_sub,
    Complex.sinh]
  have hsq : (Real.sqrt (s ^ 2 + 4 * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hd)
  field_simp [hsq, hx]
  rw [sq, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- Example 3 (line 284), degenerate case $s^2 + 4t = 0$:
$\mathbf{D}_{s,t}(e^x) = e^{(s/2) x}$. -/
theorem stDeriv_exp_zero_disc {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) (x : ℂ) :
    stDeriv s t Complex.exp x = Complex.exp ((s / 2) * x) := by
  rw [stDeriv_of_disc_eq_zero hd, Complex.deriv_exp]

/-- Example 3 (line 285), case $s^2 + 4t < 0$ for real $s, t$:
$\mathbf{D}_{s,t}(e^x) = \frac{2 e^{sx/2}}{\sqrt{-s^2-4t}\,x}
\sin\left(\frac{\sqrt{-s^2-4t}}{2} x\right)$ for $x \ne 0$. -/
theorem stDeriv_exp_neg_disc {s t : ℝ} (hd : s ^ 2 + 4 * t < 0) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t Complex.exp x =
      2 * Complex.exp ((s : ℂ) * x / 2) / ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * x) *
        Complex.sin ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) / 2 * x) := by
  have hd0 : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) ≠ 0 := by
    exact_mod_cast hd.ne
  have hpos : 0 < -s ^ 2 - 4 * t := by linarith
  have hsqrt : (((s : ℂ) ^ 2 + 4 * (t : ℂ)) ^ ((1 : ℂ) / 2)) =
      (Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * Complex.I := by
    have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = (-((-s ^ 2 - 4 * t : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hcast]
    have hsq : ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * Complex.I) ^ 2 =
        -((-s ^ 2 - 4 * t : ℝ) : ℂ) := by
      calc
        ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * Complex.I) ^ 2 =
            ((Real.sqrt (-s ^ 2 - 4 * t) ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 := by
              push_cast
              ring
        _ = ((-s ^ 2 - 4 * t : ℝ) : ℂ) * (-1) := by
            rw [Real.sq_sqrt hpos.le, Complex.I_sq]
        _ = -((-s ^ 2 - 4 * t : ℝ) : ℂ) := by ring
    have harg1 : -(Real.pi / 2) < ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * Complex.I).arg := by
      have hp : 0 < Real.sqrt (-s ^ 2 - 4 * t) := Real.sqrt_pos.mpr hpos
      have hargI : ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * Complex.I).arg = Real.pi / 2 := by
        rw [Complex.arg_real_mul _ hp, Complex.arg_I]
      rw [hargI]
      linarith [Real.pi_pos]
    have harg2 : ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * Complex.I).arg ≤ Real.pi / 2 := by
      have hp : 0 < Real.sqrt (-s ^ 2 - 4 * t) := Real.sqrt_pos.mpr hpos
      rw [Complex.arg_real_mul _ hp, Complex.arg_I]
    have hinv := Complex.pow_cpow_nat_inv
      (x := (Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * Complex.I) (n := 2) harg1 harg2
    simpa [hsq, one_div] using hinv
  have hdiff : phi s t - phi' s t = (Real.sqrt (-s ^ 2 - 4 * t) : ℂ) * Complex.I := by
    rw [phi_sub_phi', hsqrt]
  have hφ : phi s t * x =
      (s : ℂ) * x / 2 + ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) / 2 * x) * Complex.I := by
    simp only [phi_def, hsqrt]
    ring
  have hφ' : phi' s t * x =
      (s : ℂ) * x / 2 - ((Real.sqrt (-s ^ 2 - 4 * t) : ℂ) / 2 * x) * Complex.I := by
    simp only [phi'_def, hsqrt]
    ring
  rw [stDeriv_of_disc_ne_zero hd0 _ hx, hdiff, hφ, hφ', Complex.exp_add, Complex.exp_sub,
    Complex.sin, neg_mul, Complex.exp_neg]
  have hsq : (Real.sqrt (-s ^ 2 - 4 * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  field_simp [hsq, Complex.I_ne_zero, hx, Complex.exp_ne_zero]
  rw [Complex.I_sq]
  ring

/-- Example 3: $(\mathbf{D}_{s,t} e^x)(0) = 1$ for all $s, t \in \mathbb{C}$. -/
theorem stDeriv_exp_at_zero (s t : ℂ) : stDeriv s t Complex.exp 0 = 1 := by
  by_cases hd : s ^ 2 + 4 * t = 0
  · simp [stDeriv_exp_zero_disc hd]
  · simp [stDeriv_at_zero hd]

/-- Example 3 (line 288): $\lim_{x \to 0} (\mathbf{D}_{s,t} e^x)(x) = 1$ for all
$s, t \in \mathbb{C}$. -/
theorem tendsto_stDeriv_exp_zero (s t : ℂ) :
    Filter.Tendsto (stDeriv s t Complex.exp) (nhds 0) (nhds 1) := by
  by_cases hd : s ^ 2 + 4 * t = 0
  · have hfn : stDeriv s t Complex.exp = fun x : ℂ => Complex.exp ((s / 2) * x) :=
      funext (stDeriv_exp_zero_disc hd)
    rw [hfn]
    have hcont : Continuous (fun x : ℂ => Complex.exp ((s / 2) * x)) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa using (hcont.continuousAt (x := 0)).tendsto
  · have hφ : HasDerivAt (fun z : ℂ => Complex.exp (phi s t * z)) (phi s t) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => phi s t * z) (phi s t) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (phi s t)
      simpa using h1.cexp
    have hφ' : HasDerivAt (fun z : ℂ => Complex.exp (phi' s t * z)) (phi' s t) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => phi' s t * z) (phi' s t) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (phi' s t)
      simpa using h1.cexp
    have hdiff := (hφ.sub hφ').tendsto_slope_zero
    have hdiv := hdiff.div_const (phi s t - phi' s t)
    rw [div_self (phi_sub_phi'_ne_zero hd)] at hdiv
    have heq :
        (fun x : ℂ =>
          (x⁻¹ • ((Complex.exp (phi s t * (0 + x)) - Complex.exp (phi' s t * (0 + x))) -
            (Complex.exp (phi s t * 0) - Complex.exp (phi' s t * 0)))) /
            (phi s t - phi' s t)) =ᶠ[nhdsWithin 0 {0}ᶜ]
          stDeriv s t Complex.exp := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      rw [stDeriv_of_disc_ne_zero hd _ hx0, smul_eq_mul]
      simp only [zero_add, mul_zero, Complex.exp_zero, sub_self, sub_zero]
      field_simp [phi_sub_phi'_ne_zero hd, hx0]
    have htend : Filter.Tendsto (stDeriv s t Complex.exp) (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
      hdiv.congr' heq
    rw [← stDeriv_exp_at_zero s t] at htend ⊢
    exact (continuousWithinAt_compl_self.mp htend).tendsto

/-- Example 3 (line 288): $\mathbf{D}_{s,t}(e^x)$ is continuous on $\mathbb{C}$ for all
$s, t \in \mathbb{C}$. -/
theorem continuous_stDeriv_exp (s t : ℂ) : Continuous (stDeriv s t Complex.exp) := by
  by_cases hd : s ^ 2 + 4 * t = 0
  · have hfn : stDeriv s t Complex.exp = fun x : ℂ => Complex.exp ((s / 2) * x) :=
      funext (stDeriv_exp_zero_disc hd)
    rw [hfn]
    exact Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      change Filter.Tendsto (stDeriv s t Complex.exp) (nhds 0)
        (nhds (stDeriv s t Complex.exp 0))
      rw [stDeriv_exp_at_zero]
      exact tendsto_stDeriv_exp_zero s t
    · have hcont : ContinuousAt
          (fun z : ℂ =>
            (Complex.exp (phi s t * z) - Complex.exp (phi' s t * z)) /
              ((phi s t - phi' s t) * z)) x := by
        refine ContinuousAt.div ?_ ?_ (mul_ne_zero (phi_sub_phi'_ne_zero hd) hx)
        · exact (Complex.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousAt.sub
            (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
        · exact (continuous_const.mul continuous_id).continuousAt
      refine hcont.congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
      exact (stDeriv_of_disc_ne_zero hd _ hz).symm

private lemma tendsto_exp_sub_one_sub_div_sq (a : ℂ) :
    Filter.Tendsto (fun x : ℂ => (Complex.exp (a * x) - 1 - a * x) / x ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (a ^ 2 / 2)) := by
  have hball : ∀ᶠ x : ℂ in nhdsWithin (0 : ℂ) {0}ᶜ, ‖a * x‖ ≤ 1 := by
    have hcont : ContinuousAt (fun x : ℂ => ‖a * x‖) 0 :=
      (continuous_const.mul continuous_id).norm.continuousAt
    have hmem : ∀ᶠ x : ℂ in nhds (0 : ℂ), ‖a * x‖ < 1 :=
      hcont.eventually (gt_mem_nhds (show ‖a * 0‖ < 1 by simp))
    exact nhdsWithin_le_nhds (hmem.mono fun x hx => le_of_lt hx)
  have hbound : ∀ᶠ x : ℂ in nhdsWithin (0 : ℂ) {0}ᶜ,
      ‖(Complex.exp (a * x) - 1 - a * x) / x ^ 2 - a ^ 2 / 2‖ ≤
        ‖a‖ ^ 3 * (2 / 9 : ℝ) * ‖x‖ := by
    filter_upwards [hball, self_mem_nhdsWithin] with x hax hx
    have hx0 : x ≠ 0 := hx
    have h3 := Complex.exp_bound (x := a * x) hax (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one] at h3
    norm_num at h3
    have hid : (Complex.exp (a * x) - 1 - a * x) / x ^ 2 - a ^ 2 / 2 =
        (Complex.exp (a * x) - (1 + a * x + (a * x) ^ 2 / 2)) / x ^ 2 := by
      field_simp [hx0]
      ring
    have hnx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    rw [hid, norm_div, norm_pow, div_le_iff₀ hnx2]
    calc
      ‖Complex.exp (a * x) - (1 + a * x + (a * x) ^ 2 / 2)‖ ≤
          (‖a‖ * ‖x‖) ^ 3 * (2 / 9 : ℝ) := h3
      _ = ‖a‖ ^ 3 * (2 / 9 : ℝ) * ‖x‖ * ‖x‖ ^ 2 := by
          rw [mul_pow]
          ring
  have hlim : Filter.Tendsto (fun x : ℂ => ‖a‖ ^ 3 * (2 / 9 : ℝ) * ‖x‖)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℂ => ‖a‖ ^ 3 * (2 / 9 : ℝ) * ‖x‖)
        (nhds (0 : ℂ)) (nhds (‖a‖ ^ 3 * (2 / 9 : ℝ) * ‖(0 : ℂ)‖)) :=
      ((continuous_const.mul continuous_norm).continuousAt).tendsto
    simp only [norm_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-- Example 3 (line 288): $\mathbf{D}_{s,t}(e^x)$ is differentiable at $0$ with derivative
$s/2$ for all $s, t \in \mathbb{C}$. -/
theorem hasDerivAt_stDeriv_exp_zero (s t : ℂ) :
    HasDerivAt (stDeriv s t Complex.exp) (s / 2) 0 := by
  by_cases hd : s ^ 2 + 4 * t = 0
  · have hfn : stDeriv s t Complex.exp = fun x : ℂ => Complex.exp ((s / 2) * x) :=
      funext (stDeriv_exp_zero_disc hd)
    rw [hfn]
    have h1 : HasDerivAt (fun x : ℂ => (s / 2) * x) (s / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (s / 2)
    simpa using h1.cexp
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hdiff :=
      ((tendsto_exp_sub_one_sub_div_sq (phi s t)).sub
        (tendsto_exp_sub_one_sub_div_sq (phi' s t))).div_const (phi s t - phi' s t)
    have hval : (phi s t ^ 2 / 2 - phi' s t ^ 2 / 2) / (phi s t - phi' s t) = s / 2 := by
      have hne := phi_sub_phi'_ne_zero hd
      have hsum := phi_add_phi' s t
      have hsq : phi s t ^ 2 - phi' s t ^ 2 = (phi s t - phi' s t) * s := by
        linear_combination (phi s t - phi' s t) * hsum
      calc
        (phi s t ^ 2 / 2 - phi' s t ^ 2 / 2) / (phi s t - phi' s t) =
            ((phi s t ^ 2 - phi' s t ^ 2) / 2) / (phi s t - phi' s t) := by ring
        _ = ((phi s t - phi' s t) * s / 2) / (phi s t - phi' s t) := by rw [hsq]
        _ = s / 2 := by field_simp [hne]
    rw [hval] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    rw [zero_add, stDeriv_of_disc_ne_zero hd _ hx0, stDeriv_exp_at_zero, smul_eq_mul]
    field_simp [phi_sub_phi'_ne_zero hd, hx0]
    ring

/-- Example 3 (line 288): $\mathbf{D}_{s,t}(e^x)$ is differentiable on all of $\mathbb{C}$
(hence $(s,t)$-differentiable on $\mathbb{R}$) for all $s, t \in \mathbb{C}$. -/
theorem differentiable_stDeriv_exp (s t : ℂ) :
    Differentiable ℂ (stDeriv s t Complex.exp) := by
  by_cases hd : s ^ 2 + 4 * t = 0
  · have hfn : stDeriv s t Complex.exp = fun x : ℂ => Complex.exp ((s / 2) * x) :=
      funext (stDeriv_exp_zero_disc hd)
    rw [hfn]
    exact (differentiable_id.const_mul (s / 2)).cexp
  · intro x
    by_cases hx : x = 0
    · subst hx
      exact (hasDerivAt_stDeriv_exp_zero s t).differentiableAt
    · have hdiff : DifferentiableAt ℂ
          (fun z : ℂ =>
            (Complex.exp (phi s t * z) - Complex.exp (phi' s t * z)) /
              ((phi s t - phi' s t) * z)) x := by
        refine DifferentiableAt.div ?_ ?_ (mul_ne_zero (phi_sub_phi'_ne_zero hd) hx)
        · exact (differentiableAt_id.const_mul (phi s t)).cexp.sub
            (differentiableAt_id.const_mul (phi' s t)).cexp
        · exact differentiableAt_id.const_mul (phi s t - phi' s t)
      refine hdiff.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
      exact stDeriv_of_disc_ne_zero hd _ hz

/-! ### Proposition 3: Linearity, Product Rules, and Quotient Rules -/

/-- Proposition 3(1) (line 295): linearity of $\mathbf{D}_{s,t}$. -/
theorem stDeriv_linear (s t α β : ℂ) {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f (if s ^ 2 + 4 * t = 0 then (s / 2) * x else 0))
    (hg : DifferentiableAt ℂ g (if s ^ 2 + 4 * t = 0 then (s / 2) * x else 0)) :
    stDeriv s t (fun z => α * f z + β * g z) x =
      α * stDeriv s t f x + β * stDeriv s t g x := by
  by_cases hd : s ^ 2 + 4 * t = 0
  · simp only [hd, ↓reduceIte] at hf hg
    rw [stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd]
    change deriv ((fun z => α * f z) + (fun z => β * g z)) ((s / 2) * x) = _
    rw [deriv_add (hf.const_mul α) (hg.const_mul β), deriv_const_mul α hf, deriv_const_mul β hg]
  · simp only [hd, ↓reduceIte] at hf hg
    by_cases hx : x = 0
    · subst hx
      rw [stDeriv_at_zero hd, stDeriv_at_zero hd, stDeriv_at_zero hd]
      change deriv ((fun z => α * f z) + (fun z => β * g z)) 0 = _
      rw [deriv_add (hf.const_mul α) (hg.const_mul β), deriv_const_mul α hf, deriv_const_mul β hg]
    · rw [stDeriv_of_disc_ne_zero hd _ hx, stDeriv_of_disc_ne_zero hd _ hx,
        stDeriv_of_disc_ne_zero hd _ hx]
      ring

/-- Proposition 3(2) (line 296): first $(s,t)$-product rule
$\mathbf{D}_{s,t}(fg)(x) = f(\varphi_{s,t}x)(\mathbf{D}_{s,t}g)(x) +
g(\varphi'_{s,t}x)(\mathbf{D}_{s,t}f)(x)$ for $s^2 + 4t \ne 0$ and $x \ne 0$. -/
theorem stDeriv_mul₁ {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun z => f z * g z) x =
      f (phi s t * x) * stDeriv s t g x + g (phi' s t * x) * stDeriv s t f x := by
  rw [stDeriv_of_disc_ne_zero hd _ hx, stDeriv_of_disc_ne_zero hd _ hx,
    stDeriv_of_disc_ne_zero hd _ hx]
  ring

/-- Proposition 3(3) (line 297): second $(s,t)$-product rule
$\mathbf{D}_{s,t}(fg)(x) = f(\varphi'_{s,t}x)(\mathbf{D}_{s,t}g)(x) +
g(\varphi_{s,t}x)(\mathbf{D}_{s,t}f)(x)$ for $s^2 + 4t \ne 0$ and $x \ne 0$. -/
theorem stDeriv_mul₂ {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun z => f z * g z) x =
      f (phi' s t * x) * stDeriv s t g x + g (phi s t * x) * stDeriv s t f x := by
  rw [stDeriv_of_disc_ne_zero hd _ hx, stDeriv_of_disc_ne_zero hd _ hx,
    stDeriv_of_disc_ne_zero hd _ hx]
  ring

/-- Proposition 3(2) at $x = 0$ when $s^2 + 4t \ne 0$. -/
theorem stDeriv_mul₁_at_zero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) :
    stDeriv s t (fun z => f z * g z) 0 =
      f (phi s t * 0) * stDeriv s t g 0 + g (phi' s t * 0) * stDeriv s t f 0 := by
  rw [stDeriv_at_zero hd, stDeriv_at_zero hd, stDeriv_at_zero hd]
  change deriv (f * g) 0 = f (phi s t * 0) * deriv g 0 + g (phi' s t * 0) * deriv f 0
  rw [deriv_mul hf hg, mul_zero, mul_zero]
  ring

/-- Proposition 3(3) at $x = 0$ when $s^2 + 4t \ne 0$. -/
theorem stDeriv_mul₂_at_zero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) :
    stDeriv s t (fun z => f z * g z) 0 =
      f (phi' s t * 0) * stDeriv s t g 0 + g (phi s t * 0) * stDeriv s t f 0 := by
  rw [stDeriv_at_zero hd, stDeriv_at_zero hd, stDeriv_at_zero hd]
  change deriv (f * g) 0 = f (phi' s t * 0) * deriv g 0 + g (phi s t * 0) * deriv f 0
  rw [deriv_mul hf hg, mul_zero, mul_zero]
  ring

/-- Proposition 3(2) in the degenerate discriminant case $s^2 + 4t = 0$. -/
theorem stDeriv_mul₁_of_disc_eq_zero {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f ((s / 2) * x)) (hg : DifferentiableAt ℂ g ((s / 2) * x)) :
    stDeriv s t (fun z => f z * g z) x =
      f (phi s t * x) * stDeriv s t g x + g (phi' s t * x) * stDeriv s t f x := by
  rw [stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd,
    phi_of_disc_eq_zero hd, phi'_of_disc_eq_zero hd]
  change deriv (f * g) ((s / 2) * x) =
    f ((s / 2) * x) * deriv g ((s / 2) * x) + g ((s / 2) * x) * deriv f ((s / 2) * x)
  rw [deriv_mul hf hg]
  ring

/-- Proposition 3(3) in the degenerate discriminant case $s^2 + 4t = 0$. -/
theorem stDeriv_mul₂_of_disc_eq_zero {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f ((s / 2) * x)) (hg : DifferentiableAt ℂ g ((s / 2) * x)) :
    stDeriv s t (fun z => f z * g z) x =
      f (phi' s t * x) * stDeriv s t g x + g (phi s t * x) * stDeriv s t f x := by
  rw [stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd,
    phi_of_disc_eq_zero hd, phi'_of_disc_eq_zero hd]
  change deriv (f * g) ((s / 2) * x) =
    f ((s / 2) * x) * deriv g ((s / 2) * x) + g ((s / 2) * x) * deriv f ((s / 2) * x)
  rw [deriv_mul hf hg]
  ring

/-- Proposition 3(4) (line 300): first $(s,t)$-quotient rule
$\mathbf{D}_{s,t}(f/g)(x) = \frac{g(\varphi_{s,t}x)(\mathbf{D}_{s,t}f)(x) -
f(\varphi_{s,t}x)(\mathbf{D}_{s,t}g)(x)}{g(\varphi_{s,t}x)g(\varphi'_{s,t}x)}$
for $s^2 + 4t \ne 0$ and $x \ne 0$. -/
theorem stDeriv_div₁ {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (hg1 : g (phi s t * x) ≠ 0) (hg2 : g (phi' s t * x) ≠ 0) :
    stDeriv s t (fun z => f z / g z) x =
      (g (phi s t * x) * stDeriv s t f x - f (phi s t * x) * stDeriv s t g x) /
        (g (phi s t * x) * g (phi' s t * x)) := by
  have hdiff := phi_sub_phi'_ne_zero hd
  have hg2' : g (x * phi' s t) ≠ 0 := by rwa [mul_comm]
  rw [stDeriv_of_disc_ne_zero hd _ hx, stDeriv_of_disc_ne_zero hd _ hx,
    stDeriv_of_disc_ne_zero hd _ hx]
  field_simp [hdiff, hx, hg1, hg2, hg2']
  ring

/-- Proposition 3(5) (line 304): second $(s,t)$-quotient rule
$\mathbf{D}_{s,t}(f/g)(x) = \frac{g(\varphi'_{s,t}x)(\mathbf{D}_{s,t}f)(x) -
f(\varphi'_{s,t}x)(\mathbf{D}_{s,t}g)(x)}{g(\varphi_{s,t}x)g(\varphi'_{s,t}x)}$
for $s^2 + 4t \ne 0$ and $x \ne 0$. -/
theorem stDeriv_div₂ {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (f g : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (hg1 : g (phi s t * x) ≠ 0) (hg2 : g (phi' s t * x) ≠ 0) :
    stDeriv s t (fun z => f z / g z) x =
      (g (phi' s t * x) * stDeriv s t f x - f (phi' s t * x) * stDeriv s t g x) /
        (g (phi s t * x) * g (phi' s t * x)) := by
  have hdiff := phi_sub_phi'_ne_zero hd
  have hg2' : g (x * phi' s t) ≠ 0 := by rwa [mul_comm]
  rw [stDeriv_of_disc_ne_zero hd _ hx, stDeriv_of_disc_ne_zero hd _ hx,
    stDeriv_of_disc_ne_zero hd _ hx]
  field_simp [hdiff, hx, hg1, hg2, hg2']
  ring

/-- Proposition 3(4) at $x = 0$ when $s^2 + 4t \ne 0$. -/
theorem stDeriv_div₁_at_zero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    stDeriv s t (fun z => f z / g z) 0 =
      (g (phi s t * 0) * stDeriv s t f 0 - f (phi s t * 0) * stDeriv s t g 0) /
        (g (phi s t * 0) * g (phi' s t * 0)) := by
  rw [stDeriv_at_zero hd, stDeriv_at_zero hd, stDeriv_at_zero hd]
  change deriv (f / g) 0 =
    (g (phi s t * 0) * deriv f 0 - f (phi s t * 0) * deriv g 0) /
      (g (phi s t * 0) * g (phi' s t * 0))
  rw [deriv_div hf hg hg0, mul_zero, mul_zero]
  ring

/-- Proposition 3(5) at $x = 0$ when $s^2 + 4t \ne 0$. -/
theorem stDeriv_div₂_at_zero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    stDeriv s t (fun z => f z / g z) 0 =
      (g (phi' s t * 0) * stDeriv s t f 0 - f (phi' s t * 0) * stDeriv s t g 0) /
        (g (phi s t * 0) * g (phi' s t * 0)) := by
  rw [stDeriv_at_zero hd, stDeriv_at_zero hd, stDeriv_at_zero hd]
  change deriv (f / g) 0 =
    (g (phi' s t * 0) * deriv f 0 - f (phi' s t * 0) * deriv g 0) /
      (g (phi s t * 0) * g (phi' s t * 0))
  rw [deriv_div hf hg hg0, mul_zero, mul_zero]
  ring

/-- Proposition 3(4) in the degenerate discriminant case $s^2 + 4t = 0$. -/
theorem stDeriv_div₁_of_disc_eq_zero {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f ((s / 2) * x)) (hg : DifferentiableAt ℂ g ((s / 2) * x))
    (hgx : g ((s / 2) * x) ≠ 0) :
    stDeriv s t (fun z => f z / g z) x =
      (g (phi s t * x) * stDeriv s t f x - f (phi s t * x) * stDeriv s t g x) /
        (g (phi s t * x) * g (phi' s t * x)) := by
  rw [stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd,
    phi_of_disc_eq_zero hd, phi'_of_disc_eq_zero hd]
  change deriv (f / g) ((s / 2) * x) =
    (g ((s / 2) * x) * deriv f ((s / 2) * x) - f ((s / 2) * x) * deriv g ((s / 2) * x)) /
      (g ((s / 2) * x) * g ((s / 2) * x))
  rw [deriv_div hf hg hgx]
  ring

/-- Proposition 3(5) in the degenerate discriminant case $s^2 + 4t = 0$. -/
theorem stDeriv_div₂_of_disc_eq_zero {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f ((s / 2) * x)) (hg : DifferentiableAt ℂ g ((s / 2) * x))
    (hgx : g ((s / 2) * x) ≠ 0) :
    stDeriv s t (fun z => f z / g z) x =
      (g (phi' s t * x) * stDeriv s t f x - f (phi' s t * x) * stDeriv s t g x) /
        (g (phi s t * x) * g (phi' s t * x)) := by
  rw [stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd, stDeriv_of_disc_eq_zero hd,
    phi_of_disc_eq_zero hd, phi'_of_disc_eq_zero hd]
  change deriv (f / g) ((s / 2) * x) =
    (g ((s / 2) * x) * deriv f ((s / 2) * x) - f ((s / 2) * x) * deriv g ((s / 2) * x)) /
      (g ((s / 2) * x) * g ((s / 2) * x))
  rw [deriv_div hf hg hgx]
  ring

end

end Papers.arxiv_2306_07431
