module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Normalized Gompertz
   wavelets and their application", arXiv:2307.01867, https://arxiv.org/abs/2307.01867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum

/-!
# The Gompertz Function and Its Higher Derivatives

Formalization of Sections 1 and 2 of Grzegorz Rządkowski, *"Normalized Gompertz wavelets and their
application"* (`arXiv:2307.01867`, `Gompertz_G_Rzadkowski.tex`, lines 69–152):

- The Gompertz function `gompertzFun` (`x(t) = xMax * exp(-exp(-s * (t - t₀)))`, Eq. `(2b)`),
  its first-order autonomous differential equation `gompertzFun_deriv_eq`
  (`x'(t) = s * x(t) * log (xMax / x(t))`, Eq. `(2a)`), and the inflection point
  `gompertzInflectionPoint` (`t₀ = log (log (xMax / x₀)) / s`) determined by `x(0) = x₀`.
- Stirling numbers of the second kind (`Nat.stirlingSecond`), their explicit alternating-sum
  formulas (`stirlingSecond_cast_eq_sum`, `stirlingSecond_cast_eq_sum_sub`), their exponential
  generating function (`hasSum_stirlingSecond_egf`), and Table 1 values for `n ≤ 7`
  (`stirlingSecond_table1_values`).
- The general `n`-th derivative formula (`iteratedDeriv_gompertzFun`, Eq. `(2c)`), the explicit
  second and third derivatives (`iteratedDeriv_two_gompertzFun`, `iteratedDeriv_three_gompertzFun`,
  Eqs. `(2d)` and `(2e)`), the inflection value `gompertzFun_inflection` (`x(t₀) = xMax / exp 1`),
  and the smaller zero `gompertzThirdDerivZero` (`t₁ = t₀ - log ((3 + √5) / 2) / s`) of the third
  derivative (`iteratedDeriv_three_gompertzFun_zero`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2307_01867

noncomputable section

/-! ### Gompertz Function, ODE `(2a)`, and Inflection Point -/

/-- The Gompertz function `x(t) = xMax * exp(-exp(-s * (t - t₀)))` (Eq. `(2b)`), with saturation
level `xMax`, growth rate `s`, and inflection point `t₀`. -/
def gompertzFun (xMax s t₀ t : ℝ) : ℝ :=
  xMax * Real.exp (-Real.exp (-s * (t - t₀)))

/-- Definitional unfolding lemma for `gompertzFun`. -/
@[simp]
theorem gompertzFun_apply (xMax s t₀ t : ℝ) :
    gompertzFun xMax s t₀ t = xMax * Real.exp (-Real.exp (-s * (t - t₀))) :=
  rfl

/-- The Gompertz function is strictly positive whenever `0 < xMax`. -/
theorem gompertzFun_pos {xMax : ℝ} (hx : 0 < xMax) (s t₀ t : ℝ) :
    0 < gompertzFun xMax s t₀ t :=
  mul_pos hx (Real.exp_pos _)

/-- For `0 < xMax`, `log (xMax / gompertzFun xMax s t₀ t) = exp (-s * (t - t₀))`. -/
theorem log_div_gompertzFun {xMax : ℝ} (hx : 0 < xMax) (s t₀ t : ℝ) :
    Real.log (xMax / gompertzFun xMax s t₀ t) = Real.exp (-s * (t - t₀)) := by
  rw [gompertzFun_apply, div_mul_cancel_left₀ hx.ne', ← Real.exp_neg, neg_neg, Real.log_exp]

/-- The inflection point `t₀ = log (log (xMax / x₀)) / s` determined by the initial condition
`x(0) = x₀` (Section 1, p. 2). -/
def gompertzInflectionPoint (xMax x₀ s : ℝ) : ℝ :=
  Real.log (Real.log (xMax / x₀)) / s

/-- Definitional unfolding lemma for `gompertzInflectionPoint`. -/
@[simp]
theorem gompertzInflectionPoint_apply (xMax x₀ s : ℝ) :
    gompertzInflectionPoint xMax x₀ s = Real.log (Real.log (xMax / x₀)) / s :=
  rfl

/-- The Gompertz function is differentiable everywhere with derivative
`s * gompertzFun xMax s t₀ t * exp (-s * (t - t₀))`. -/
theorem hasDerivAt_gompertzFun (xMax s t₀ t : ℝ) :
    HasDerivAt (gompertzFun xMax s t₀)
      (s * gompertzFun xMax s t₀ t * Real.exp (-s * (t - t₀))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -s * (u - t₀)) (-s) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-s)
  have h2 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-s * (u - t₀)))
      (s * Real.exp (-s * (t - t₀))) t := by
    convert h1.exp.neg using 1
    ring
  refine (h2.exp.const_mul xMax).congr_deriv ?_
  rw [gompertzFun_apply]
  ring

/-- The Gompertz function satisfies the autonomous first-order differential equation
`x'(t) = s * x(t) * log (xMax / x(t))` (Eq. `(2a)`) when `0 < xMax`. -/
theorem gompertzFun_deriv_eq {xMax : ℝ} (hx : 0 < xMax) (s t₀ t : ℝ) :
    deriv (gompertzFun xMax s t₀) t =
      s * gompertzFun xMax s t₀ t * Real.log (xMax / gompertzFun xMax s t₀ t) := by
  rw [(hasDerivAt_gompertzFun xMax s t₀ t).deriv, log_div_gompertzFun hx]

/-- Evaluating the Gompertz function at `t = 0` with `t₀ = gompertzInflectionPoint xMax x₀ s`
recovers the initial value `x₀` when `0 < x₀ < xMax` and `s ≠ 0` (Section 1, p. 2). -/
theorem gompertzFun_zero_of_inflection {xMax x₀ s : ℝ} (hx₀ : 0 < x₀) (hx : x₀ < xMax)
    (hs : s ≠ 0) :
    gompertzFun xMax s (gompertzInflectionPoint xMax x₀ s) 0 = x₀ := by
  have hdiv : 1 < xMax / x₀ := (one_lt_div hx₀).mpr hx
  have hlog : 0 < Real.log (xMax / x₀) := Real.log_pos hdiv
  have hxMax : xMax ≠ 0 := (hx₀.trans hx).ne'
  simp only [gompertzFun_apply, gompertzInflectionPoint_apply, zero_sub, mul_neg]
  rw [neg_mul, neg_neg, mul_div_cancel₀ _ hs, Real.exp_log hlog, Real.exp_neg,
    Real.exp_log (zero_lt_one.trans hdiv), inv_div, mul_div_cancel₀ _ hxMax]

/-- At the inflection point `t = t₀`, the Gompertz function takes the value `xMax / exp 1`
(Section 2, p. 3). -/
theorem gompertzFun_inflection (xMax s t₀ : ℝ) :
    gompertzFun xMax s t₀ t₀ = xMax / Real.exp 1 := by
  simp [gompertzFun_apply, Real.exp_neg, div_eq_mul_inv]

/-! ### Stirling Numbers of the Second Kind (Section 2) -/

private theorem factorial_mul_stirlingSecond_eq_sum (n k : ℕ) :
    (k.factorial : ℝ) * (Nat.stirlingSecond n k : ℝ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j : ℝ) ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero]
      have hbin := add_pow (1 : ℝ) (-1 : ℝ) (m + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero m)] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, Finset.sum_range_one]
      simp [zero_pow (Nat.succ_ne_zero n)]
    | succ m =>
      have hrec : ((m + 1).factorial : ℝ) * (Nat.stirlingSecond (n + 1) (m + 1) : ℝ) =
          (m + 1 : ℝ) * (((m + 1).factorial : ℝ) * (Nat.stirlingSecond n (m + 1) : ℝ)) +
            (m + 1 : ℝ) * ((m.factorial : ℝ) * (Nat.stirlingSecond n m : ℝ)) := by
        rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.factorial_succ,
          Nat.cast_mul]
        push_cast
        ring
      have hsplit1 :
          ∑ j ∈ Finset.range (m + 2),
            (m + 1 : ℝ) * ((-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * (j : ℝ) ^ n) =
          (∑ i ∈ Finset.range m, (m + 1 : ℝ) * ((-1 : ℝ) ^ (m + 1 - (i + 1)) *
              ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n)) +
            (m + 1 : ℝ) * ((m + 1 : ℝ) ^ n) +
            (m + 1 : ℝ) * ((-1 : ℝ) ^ (m + 1) * (0 : ℝ) ^ n) := by
        rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
        simp [Nat.choose_self]
      have hsplit2 :
          ∑ j ∈ Finset.range (m + 1),
            (m + 1 : ℝ) * ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ n) =
          (∑ i ∈ Finset.range m, (m + 1 : ℝ) * ((-1 : ℝ) ^ (m - (i + 1)) *
              (m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n)) +
            (m + 1 : ℝ) * ((-1 : ℝ) ^ m * (0 : ℝ) ^ n) := by
        rw [Finset.sum_range_succ' _ m]
        simp
      have hsplitR :
          ∑ j ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * (j : ℝ) ^ (n + 1) =
          (∑ i ∈ Finset.range m, (-1 : ℝ) ^ (m + 1 - (i + 1)) *
              ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (n + 1)) +
            (m + 1 : ℝ) ^ (n + 1) +
            (-1 : ℝ) ^ (m + 1) * (0 : ℝ) ^ (n + 1) := by
        rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
        simp [Nat.choose_self]
      have htail :
          ∑ i ∈ Finset.range m,
            ((m + 1 : ℝ) * ((-1 : ℝ) ^ (m + 1 - (i + 1)) *
                ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n) +
              (m + 1 : ℝ) * ((-1 : ℝ) ^ (m - (i + 1)) *
                (m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n)) =
          ∑ i ∈ Finset.range m,
            (-1 : ℝ) ^ (m + 1 - (i + 1)) *
              ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (n + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hsub : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by omega
        have hch1 : ((m + 1).choose (i + 1) : ℝ) = (m.choose (i + 1) : ℝ) + (m.choose i : ℝ) := by
          have hc : (m + 1).choose (i + 1) = m.choose (i + 1) + m.choose i := by
            rw [Nat.choose_succ_succ, Nat.add_comm]
          exact_mod_cast hc
        have habs : ((i + 1 : ℕ) : ℝ) * ((m + 1).choose (i + 1) : ℝ) =
            (m + 1 : ℝ) * (m.choose i : ℝ) := by
          have ha : (i + 1) * (m + 1).choose (i + 1) = (m + 1) * m.choose i := by
            rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq]
          exact_mod_cast ha
        rw [hsub, pow_succ (-1 : ℝ)]
        calc
          (m + 1 : ℝ) * ((-1 : ℝ) ^ (m - (i + 1)) * (-1) *
              ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n) +
            (m + 1 : ℝ) * ((-1 : ℝ) ^ (m - (i + 1)) *
              (m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ n)
            = (-1 : ℝ) ^ (m - (i + 1)) * (-1) *
                ((m + 1 : ℝ) * (((m + 1).choose (i + 1) : ℝ) - (m.choose (i + 1) : ℝ))) *
                ((i + 1 : ℕ) : ℝ) ^ n := by ring
          _ = (-1 : ℝ) ^ (m - (i + 1)) * (-1) * ((m + 1 : ℝ) * (m.choose i : ℝ)) *
                ((i + 1 : ℕ) : ℝ) ^ n := by rw [hch1, add_sub_cancel_left]
          _ = (-1 : ℝ) ^ (m - (i + 1)) * (-1) *
                (((i + 1 : ℕ) : ℝ) * ((m + 1).choose (i + 1) : ℝ)) *
                ((i + 1 : ℕ) : ℝ) ^ n := by rw [habs]
          _ = (-1 : ℝ) ^ (m - (i + 1)) * (-1) *
                ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (n + 1) := by
              rw [pow_succ ((i + 1 : ℕ) : ℝ)]
              ring
      have h0 : (m + 1 : ℝ) * ((-1 : ℝ) ^ (m + 1) * (0 : ℝ) ^ n) +
          (m + 1 : ℝ) * ((-1 : ℝ) ^ m * (0 : ℝ) ^ n) =
          (-1 : ℝ) ^ (m + 1) * (0 : ℝ) ^ (n + 1) := by
        cases n with
        | zero =>
          simp only [pow_zero, mul_one, pow_succ]
          ring
        | succ n' =>
          simp [zero_pow (Nat.succ_ne_zero n')]
      have hlast : (m + 1 : ℝ) * ((m + 1 : ℝ) ^ n) = (m + 1 : ℝ) ^ (n + 1) := by
        rw [pow_succ (m + 1 : ℝ)]
        ring
      rw [hrec, ih (m + 1), ih m, Finset.mul_sum, Finset.mul_sum, hsplit1, hsplit2, hsplitR,
        ← htail, ← hlast, ← h0, Finset.sum_add_distrib]
      ring

/-- Explicit alternating-sum formula for Stirling numbers of the second kind (Section 2, p. 2):
`{n \brace k} = (1 / k!) ∑_{j=0}^k (-1)^(k - j) C(k, j) j^n`. -/
theorem stirlingSecond_cast_eq_sum (n k : ℕ) :
    (Nat.stirlingSecond n k : ℝ) = ((k.factorial : ℝ))⁻¹ *
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j : ℝ) ^ n := by
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← factorial_mul_stirlingSecond_eq_sum, inv_mul_cancel_left₀ hfac]

/-- Reversed-index alternating-sum formula for Stirling numbers of the second kind (Section 2,
p. 2): `{n \brace k} = (1 / k!) ∑_{j=0}^k (-1)^j C(k, j) (k - j)^n`. -/
theorem stirlingSecond_cast_eq_sum_sub (n k : ℕ) :
    (Nat.stirlingSecond n k : ℝ) = ((k.factorial : ℝ))⁻¹ *
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k - j : ℕ) : ℝ) ^ n := by
  rw [stirlingSecond_cast_eq_sum]
  congr 1
  rw [← Finset.sum_range_reflect
    (fun j ↦ (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j : ℝ) ^ n) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hjk, Nat.choose_symm hjk]

/-- Exponential generating function for Stirling numbers of the second kind (Section 2, p. 2):
`∑_{n=0}^∞ {n \brace k} w^n / n! = (exp w - 1)^k / k!`. -/
theorem hasSum_stirlingSecond_egf (k : ℕ) (w : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecond n k : ℝ) * w ^ n / (n.factorial : ℝ))
      ((Real.exp w - 1) ^ k / (k.factorial : ℝ)) := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j : ℝ) ^ n *
        w ^ n / (n.factorial : ℝ))
        ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * Real.exp (j * w)) := by
    intro j _
    have hexp : HasSum (fun n : ℕ ↦ ((j : ℝ) * w) ^ n / (n.factorial : ℝ))
        (Real.exp ((j : ℝ) * w)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((j : ℝ) * w)
    convert hexp.mul_left ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) using 2 with n
    rw [mul_pow]
    ring
  have hsum := (hasSum_sum hterm).mul_left ((k.factorial : ℝ))⁻¹
  have hbin : ((k.factorial : ℝ))⁻¹ *
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * Real.exp ((j : ℝ) * w) =
      (Real.exp w - 1) ^ k / (k.factorial : ℝ) := by
    have hpow := add_pow (Real.exp w) (-1 : ℝ) k
    have hsum_eq : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * Real.exp ((j : ℝ) * w) =
        ∑ j ∈ Finset.range (k + 1),
          (Real.exp w) ^ j * (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.exp_nat_mul]
      ring
    rw [hsum_eq, ← hpow, ← sub_eq_add_neg, div_eq_inv_mul]
  rw [hbin] at hsum
  convert hsum using 2 with n
  rw [stirlingSecond_cast_eq_sum n k, mul_assoc, mul_div_assoc, Finset.sum_mul]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Verification of the nontrivial entries of Table 1 (`n ≤ 7`, `2 ≤ k < n`) for Stirling
numbers of the second kind (Section 2, Table 1). -/
theorem stirlingSecond_table1_values :
    Nat.stirlingSecond 3 2 = 3 ∧
    Nat.stirlingSecond 4 2 = 7 ∧
    Nat.stirlingSecond 4 3 = 6 ∧
    Nat.stirlingSecond 5 2 = 15 ∧
    Nat.stirlingSecond 5 3 = 25 ∧
    Nat.stirlingSecond 5 4 = 10 ∧
    Nat.stirlingSecond 6 2 = 31 ∧
    Nat.stirlingSecond 6 3 = 90 ∧
    Nat.stirlingSecond 6 4 = 65 ∧
    Nat.stirlingSecond 6 5 = 15 ∧
    Nat.stirlingSecond 7 2 = 63 ∧
    Nat.stirlingSecond 7 3 = 301 ∧
    Nat.stirlingSecond 7 4 = 350 ∧
    Nat.stirlingSecond 7 5 = 140 ∧
    Nat.stirlingSecond 7 6 = 21 := by
  decide

/-! ### Higher Derivatives of the Gompertz Function (Eqs. `(2c)`–`(2e)`) -/

/-- The Gompertz function is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_gompertzFun (xMax s t₀ : ℝ) :
    ContDiff ℝ ⊤ (gompertzFun xMax s t₀) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp.neg.exp)

private theorem hasDerivAt_gompertzFun_mul_exp_pow (xMax s t₀ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ gompertzFun xMax s t₀ u * Real.exp (-s * (u - t₀)) ^ k)
      (s * gompertzFun xMax s t₀ t *
        (Real.exp (-s * (t - t₀)) ^ (k + 1) - (k : ℝ) * Real.exp (-s * (t - t₀)) ^ k)) t := by
  have hu : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * (u - t₀)))
      (-s * Real.exp (-s * (t - t₀))) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -s * (u - t₀)) (-s) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-s)
    convert hlin.exp using 1
    ring
  have hupow : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * (u - t₀)) ^ k)
      ((k : ℝ) * Real.exp (-s * (t - t₀)) ^ (k - 1) * (-s * Real.exp (-s * (t - t₀)))) t :=
    hu.pow k
  convert (hasDerivAt_gompertzFun xMax s t₀ t).mul hupow using 1
  cases k with
  | zero => simp [pow_one]
  | succ k' =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private theorem iteratedDeriv_gompertzFun_exp (xMax s t₀ : ℝ) (m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) (gompertzFun xMax s t₀) t =
      s ^ (m + 1) * gompertzFun xMax s t₀ t *
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - k) * (Nat.stirlingSecond (m + 1) k : ℝ) *
            Real.exp (-s * (t - t₀)) ^ k := by
  induction m generalizing t with
  | zero =>
    rw [zero_add, iteratedDeriv_one, (hasDerivAt_gompertzFun xMax s t₀ t).deriv]
    have hs11 : Nat.stirlingSecond 1 1 = 1 := by decide
    simp [Finset.Icc_self, hs11]
  | succ m ih =>
    have hfun : iteratedDeriv (m + 1) (gompertzFun xMax s t₀) =
        fun u : ℝ ↦ s ^ (m + 1) *
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (m + 1 - k) * (Nat.stirlingSecond (m + 1) k : ℝ) *
              (gompertzFun xMax s t₀ u * Real.exp (-s * (u - t₀)) ^ k) := by
      ext u
      rw [ih u, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [iteratedDeriv_succ, hfun]
    have hderiv : HasDerivAt
        (fun u : ℝ ↦ s ^ (m + 1) *
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (m + 1 - k) * (Nat.stirlingSecond (m + 1) k : ℝ) *
              (gompertzFun xMax s t₀ u * Real.exp (-s * (u - t₀)) ^ k))
        (s ^ (m + 1) *
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (m + 1 - k) * (Nat.stirlingSecond (m + 1) k : ℝ) *
              (s * gompertzFun xMax s t₀ t *
                (Real.exp (-s * (t - t₀)) ^ (k + 1) -
                  (k : ℝ) * Real.exp (-s * (t - t₀)) ^ k))) t := by
      simpa using (HasDerivAt.sum fun k _ ↦
        (hasDerivAt_gompertzFun_mul_exp_pow xMax s t₀ k t).const_mul _).const_mul (s ^ (m + 1))
    rw [hderiv.deriv]
    set u := Real.exp (-s * (t - t₀))
    have hfactor : s ^ (m + 1) *
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - k) * (Nat.stirlingSecond (m + 1) k : ℝ) *
            (s * gompertzFun xMax s t₀ t * (u ^ (k + 1) - (k : ℝ) * u ^ k)) =
        s ^ (m + 2) * gompertzFun xMax s t₀ t *
          ((∑ k ∈ Finset.Icc 1 (m + 1),
              (-1 : ℝ) ^ (m + 1 - k) * (Nat.stirlingSecond (m + 1) k : ℝ) * u ^ (k + 1)) -
            (∑ k ∈ Finset.Icc 1 (m + 1),
              (-1 : ℝ) ^ (m + 1 - k) * (k : ℝ) * (Nat.stirlingSecond (m + 1) k : ℝ) *
                u ^ k)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, pow_succ s]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfactor]
    congr 1
    have hsum1 : ∑ k ∈ Finset.Icc 1 (m + 1),
        (-1 : ℝ) ^ (m + 1 - k) * (Nat.stirlingSecond (m + 1) k : ℝ) * u ^ (k + 1) =
        ∑ k ∈ Finset.Icc 1 (m + 2),
          (-1 : ℝ) ^ (m + 2 - k) * (Nat.stirlingSecond (m + 1) (k - 1) : ℝ) * u ^ k := by
      have hshift : ∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - k) * (Nat.stirlingSecond (m + 1) k : ℝ) * u ^ (k + 1) =
          ∑ k ∈ Finset.Icc 2 (m + 2),
            (-1 : ℝ) ^ (m + 2 - k) * (Nat.stirlingSecond (m + 1) (k - 1) : ℝ) * u ^ k := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h
          omega
        · intro j hj
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _
          simp only [Nat.add_sub_cancel]
          have hsub : m + 2 - (k + 1) = m + 1 - k := by omega
          rw [hsub]
      have herase : (Finset.Icc 1 (m + 2)).erase 1 = Finset.Icc 2 (m + 2) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_Icc]
        omega
      rw [← Finset.add_sum_erase (Finset.Icc 1 (m + 2)) _
        (Finset.left_mem_Icc.mpr (by omega : 1 ≤ m + 2)), herase, ← hshift]
      simp [Nat.stirlingSecond_succ_zero]
    have hsum2 : -(∑ k ∈ Finset.Icc 1 (m + 1),
        (-1 : ℝ) ^ (m + 1 - k) * (k : ℝ) * (Nat.stirlingSecond (m + 1) k : ℝ) * u ^ k) =
        ∑ k ∈ Finset.Icc 1 (m + 2),
          (-1 : ℝ) ^ (m + 2 - k) * (k : ℝ) * (Nat.stirlingSecond (m + 1) k : ℝ) * u ^ k := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (m + 1)), Nat.cast_zero,
        mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      have hsub : m + 2 - k = (m + 1 - k) + 1 := by omega
      rw [hsub, pow_succ (-1 : ℝ)]
      ring
    rw [sub_eq_add_neg, hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [Nat.stirlingSecond_succ_left (m + 1) k hk1, Nat.cast_add, Nat.cast_mul]
    ring

/-- Explicit formula for the `n`-th derivative (`1 ≤ n`) of the Gompertz function in terms of
Stirling numbers of the second kind (Eq. `(2c)`):
`x^(n)(t) = s^n x(t) ∑_{k=1}^n (-1)^(n - k) {n \brace k} log^k (xMax / x(t))`. -/
theorem iteratedDeriv_gompertzFun {n : ℕ} (hn : 1 ≤ n) {xMax : ℝ} (hx : 0 < xMax)
    (s t₀ t : ℝ) :
    iteratedDeriv n (gompertzFun xMax s t₀) t =
      s ^ n * gompertzFun xMax s t₀ t *
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (n - k) * (Nat.stirlingSecond n k : ℝ) *
            Real.log (xMax / gompertzFun xMax s t₀ t) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedDeriv_gompertzFun_exp]
  simp only [log_div_gompertzFun hx]

/-- Explicit formula for the second derivative of the Gompertz function (Eq. `(2d)`):
`x''(t) = s^2 x(t) log(xMax / x(t)) (-1 + log(xMax / x(t)))`. -/
theorem iteratedDeriv_two_gompertzFun {xMax : ℝ} (hx : 0 < xMax) (s t₀ t : ℝ) :
    iteratedDeriv 2 (gompertzFun xMax s t₀) t =
      s ^ 2 * gompertzFun xMax s t₀ t * Real.log (xMax / gompertzFun xMax s t₀ t) *
        (-1 + Real.log (xMax / gompertzFun xMax s t₀ t)) := by
  rw [iteratedDeriv_gompertzFun (by omega) hx]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hs21 : Nat.stirlingSecond 2 1 = 1 := by decide
  have hs22 : Nat.stirlingSecond 2 2 = 1 := by decide
  rw [hs21, hs22]
  simp only [Nat.cast_one]
  ring

/-- Explicit formula for the third derivative of the Gompertz function (Eq. `(2e)`):
`x'''(t) = s^3 x(t) log(xMax / x(t)) (1 - 3 log(xMax / x(t)) + log^2(xMax / x(t)))`. -/
theorem iteratedDeriv_three_gompertzFun {xMax : ℝ} (hx : 0 < xMax) (s t₀ t : ℝ) :
    iteratedDeriv 3 (gompertzFun xMax s t₀) t =
      s ^ 3 * gompertzFun xMax s t₀ t * Real.log (xMax / gompertzFun xMax s t₀ t) *
        (1 - 3 * Real.log (xMax / gompertzFun xMax s t₀ t) +
          Real.log (xMax / gompertzFun xMax s t₀ t) ^ 2) := by
  rw [iteratedDeriv_gompertzFun (by omega) hx]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hs31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs32 : Nat.stirlingSecond 3 2 = 3 := by decide
  have hs33 : Nat.stirlingSecond 3 3 = 1 := by decide
  rw [hs31, hs32, hs33]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  ring

/-- The second derivative of the Gompertz function vanishes at the inflection point `t = t₀`
(Section 2, p. 3). -/
theorem iteratedDeriv_two_gompertzFun_inflection (xMax s t₀ : ℝ) :
    iteratedDeriv 2 (gompertzFun xMax s t₀) t₀ = 0 := by
  rw [iteratedDeriv_gompertzFun_exp xMax s t₀ 1 t₀]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hs21 : Nat.stirlingSecond 2 1 = 1 := by decide
  have hs22 : Nat.stirlingSecond 2 2 = 1 := by decide
  rw [hs21, hs22]
  simp

/-- The smaller of the two zeros of the third derivative of the Gompertz function,
`t₁ = t₀ - log ((3 + √5) / 2) / s` (Section 2, p. 3). -/
def gompertzThirdDerivZero (t₀ s : ℝ) : ℝ :=
  t₀ - Real.log ((3 + Real.sqrt 5) / 2) / s

/-- Definitional unfolding lemma for `gompertzThirdDerivZero`. -/
@[simp]
theorem gompertzThirdDerivZero_apply (t₀ s : ℝ) :
    gompertzThirdDerivZero t₀ s = t₀ - Real.log ((3 + Real.sqrt 5) / 2) / s :=
  rfl

/-- At `t₁ = gompertzThirdDerivZero t₀ s` (`s ≠ 0`), the Gompertz function evaluates to
`xMax * exp(-((3 + √5) / 2))` (Section 2, p. 3). -/
theorem gompertzFun_thirdDerivZero (xMax : ℝ) {s : ℝ} (hs : s ≠ 0) (t₀ : ℝ) :
    gompertzFun xMax s t₀ (gompertzThirdDerivZero t₀ s) =
      xMax * Real.exp (-((3 + Real.sqrt 5) / 2)) := by
  have hpos : 0 < (3 + Real.sqrt 5) / 2 := by
    have := Real.sqrt_nonneg 5
    linarith
  simp only [gompertzFun_apply, gompertzThirdDerivZero_apply, sub_sub_cancel_left, mul_neg]
  rw [neg_mul, neg_neg, mul_div_cancel₀ _ hs, Real.exp_log hpos]

/-- The third derivative of the Gompertz function vanishes at `t₁ = gompertzThirdDerivZero t₀ s`
when `0 < xMax` and `s ≠ 0` (Section 2, p. 3). -/
theorem iteratedDeriv_three_gompertzFun_zero {xMax : ℝ} (hx : 0 < xMax) {s : ℝ} (hs : s ≠ 0)
    (t₀ : ℝ) :
    iteratedDeriv 3 (gompertzFun xMax s t₀) (gompertzThirdDerivZero t₀ s) = 0 := by
  have hpos : 0 < (3 + Real.sqrt 5) / 2 := by
    have := Real.sqrt_nonneg 5
    linarith
  have hlog : Real.log (xMax / gompertzFun xMax s t₀ (gompertzThirdDerivZero t₀ s)) =
      (3 + Real.sqrt 5) / 2 := by
    rw [log_div_gompertzFun hx]
    simp only [gompertzThirdDerivZero_apply, sub_sub_cancel_left, mul_neg]
    rw [neg_mul, neg_neg, mul_div_cancel₀ _ hs, Real.exp_log hpos]
  rw [iteratedDeriv_three_gompertzFun hx, hlog]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : 1 - 3 * ((3 + Real.sqrt 5) / 2) + ((3 + Real.sqrt 5) / 2) ^ 2 = 0 := by
    linear_combination (1 / 4 : ℝ) * hsq
  rw [hquad, mul_zero]

end

end Papers.arxiv_2307_01867
