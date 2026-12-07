module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Alireza Hosseini, Kamal
   Jamshidi, "An Alternative Approach to Inverse Z-Transform of Rational Functions",
   arXiv:2310.09808, https://arxiv.org/abs/2310.09808. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ZTransform
public import Papers.arxiv_2310_09808.Combinatorics
public import Papers.arxiv_2310_09808.ComplexPoles

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2310_09808.RationalTransforms

/-!
# Illustrative Examples Comparing Inverse Z-Transform Methods

This module formalizes Section 4 (`Example 4.1` and `Example 4.2`) of Vaez--Hosseini--Jamshidi
(`arXiv:2310.09808v3`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, under
standard Lean axioms.

## Main declarations (`main.tex`, `arXiv:2310.09808v3`)

- Section 4, Example 4.1 (`X(z) = 1 / (z^2 + 1)`, L333--367):
  - Proposed method (`\eqref{proposed1}`): `Papers.arxiv_2310_09808.example1_proposed_eval`,
    `Papers.arxiv_2310_09808.example1_proposed_zTransform`.
  - Moreira--Basilio method (`\eqref{moreira11}`, `\eqref{moreira12}`):
    `Papers.arxiv_2310_09808.example1_moreira_decomp`,
    `Papers.arxiv_2310_09808.example1_moreira_mul_z`,
    `Papers.arxiv_2310_09808.example1_moreira_zTransform`.
  - Jurić method (L355--366): `Papers.arxiv_2310_09808.example1_juric_zTransform`,
    `Papers.arxiv_2310_09808.example1_methods_agree`.
- Section 4, Example 4.2 (`X(z) = (A z + B) / (z^2 - 2 a z + (a^2 + b^2))^3`, L368--407):
  - Proposed method: `Papers.arxiv_2310_09808.example2_proposed_zTransform`,
    `Papers.arxiv_2310_09808.example2S0`, `Papers.arxiv_2310_09808.example2S1`,
    `Papers.arxiv_2310_09808.example2S2`, `Papers.arxiv_2310_09808.example2_expanded_eq`.
  - Moreira--Basilio and Jurić reductions (L397, L405):
    `Papers.arxiv_2310_09808.example2_moreira_A11`,
    `Papers.arxiv_2310_09808.example2_juric_conj_pair`.
  - Counterexample to typographical display slips in Example 4.2 (L370, L383--388):
    `Papers.arxiv_2310_09808.example2_source_display_counterexample`.

## Formalization Notes

- In Example 4.2 (`main.tex` L370), the display writes $x[n] = A f_0[n] + B f_0[n+1]$ with $A$
  and $B$ swapped relative to $X(z) = (A z + B)/(z^2 - 2az + (a^2+b^2))^3$ and Corollary
  `\ref{general_cor}` ($x[n] = A f_0[n+1] + B f_0[n]$).
- In the expanded $k = 3$ display (`main.tex` L383--388), the sine arguments
  $\sin((n - 2j)\theta)$ and $\sin((n - 2j - 1)\theta)$ are swapped between the $A r$ and $B$
  terms in $S_0$, $S_1$, $S_2$ (with $\sin((n-5)\theta)$ duplicated in $S_2$), and the
  alternating sign $(-1)^1 = -1$ on $S_1$ is omitted in $S_0 + S_1 + S_2$.
  `example2_source_display_counterexample` exhibits a concrete numerical counterexample at
  $A = 1, B = 0, r = 1, \theta = \pi/2, n = 6$, while `example2_expanded_eq` proves the sharp
  corrected expansion.
-/

@[expose] public section

namespace Papers.arxiv_2310_09808

open scoped Finset
open Complex

/-! ### Section 4, Example 4.1: $X(z) = \frac{1}{z^2 + 1}$ -/

private lemma sin_sub_one_mul_pi_div_two (n : ℕ) :
    Real.sin (((n : ℝ) - 1) * (Real.pi / 2)) = -Real.cos ((n : ℝ) * Real.pi / 2) := by
  have harg : ((n : ℝ) - 1) * (Real.pi / 2) = (n : ℝ) * Real.pi / 2 - Real.pi / 2 := by ring
  rw [harg, Real.sin_sub_pi_div_two]

/-- **Example 4.1 (`\eqref{proposed1}`)**: evaluating `paperF0` at $r = 1$, $\theta = \pi / 2$, and
$k = 1$ yields $u[n - 2]\sin((n - 1)\pi/2) = -u[n - 2]\cos(n\pi/2)$ for every $n \in \mathbb{N}$. -/
theorem example1_proposed_eval (n : ℕ) :
    paperF0 1 (Real.pi / 2) 1 n =
      if 2 ≤ n then -Real.cos ((n : ℝ) * Real.pi / 2) else 0 := by
  by_cases hn : n < 2
  · rw [paperF0_eq_zero_of_lt (by omega : n < 2 * 1), ite_eq_right (by omega)]
  · rw [paperF0_def, ite_eq_left (by omega)]
    simp only [Nat.sub_self, pow_zero, one_pow, mul_one, Real.sin_pi_div_two,
      Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero,
      paperChoose_zero_right]
    have h1 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
    have h2 : (0 : ℤ) ≤ (n : ℤ) - 2 := by omega
    rw [ite_eq_left h1]
    have hsub2 : (n : ℤ) - ((1 : ℕ) + 1 + 0) = (n : ℤ) - 2 := by omega
    rw [hsub2, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl, paperChoose_zero_right, ite_eq_left h2]
    norm_num
    exact sin_sub_one_mul_pi_div_two n

/-- **Example 4.1 (proposed unilateral Z-transform)**: `paperF0 1 (Real.pi / 2) 1` has unilateral
Z-transform $z \mapsto 1 / (z^2 + 1)$ on $\{z \in \mathbb{C} : 1 < \|z\|\}$. -/
theorem example1_proposed_zTransform :
    HasUnilateralZTransformOn (fun n : ℕ ↦ (paperF0 1 (Real.pi / 2) 1 n : ℂ))
      (fun z : ℂ ↦ 1 / (z ^ 2 + 1)) 1 := by
  have h := hasUnilateralZTransformOn_paperF0 (a := 0) (b := 1) (r := 1) (θ := Real.pi / 2)
    (k := 1) le_rfl zero_lt_one (by simp) (by simp) (by simp)
  refine h.congr fun z _ ↦ ?_
  simp only [ofReal_zero, ofReal_one, pow_one]
  ring_nf

/-- **Example 4.1 (`\eqref{moreira11}`)**: partial fraction decomposition of
$\frac{1}{z(z^2 + 1)}$ over $\mathbb{C}$ away from $\{0, i, -i\}$. -/
theorem example1_moreira_decomp {z : ℂ} (hz0 : z ≠ 0) (hzi : z ≠ I) (hzni : z ≠ -I) :
    1 / (z * (z ^ 2 + 1)) =
      1 / z + (-1 / 2 : ℂ) / (z - I) + (-1 / 2 : ℂ) / (z + I) := by
  have hsub1 : z - I ≠ 0 := sub_ne_zero.mpr hzi
  have hsub2 : z + I ≠ 0 := by
    intro h0
    apply hzni
    linear_combination h0
  have hfac : (z - I) * (z + I) = z ^ 2 + 1 := by
    linear_combination -I_sq
  have hprod : z * (z ^ 2 + 1) ≠ 0 :=
    mul_ne_zero hz0 (by rw [← hfac]; exact mul_ne_zero hsub1 hsub2)
  apply mul_left_cancel₀ hprod
  calc
    z * (z ^ 2 + 1) * (1 / (z * (z ^ 2 + 1))) = 1 := mul_one_div_cancel hprod
    _ = (z - I) * (z + I) + (-1 / 2 : ℂ) * z * (z + I) + (-1 / 2 : ℂ) * z * (z - I) := by
      rw [hfac]
      ring
    _ = z * (z ^ 2 + 1) * (1 / z + (-1 / 2 : ℂ) / (z - I) + (-1 / 2 : ℂ) / (z + I)) := by
      rw [← hfac]
      field_simp [hz0, hsub1, hsub2]

/-- **Example 4.1 (Moreira--Basilio decomposition of $1 / (z^2 + 1)$)**: multiplying
`\eqref{moreira11}` by $z$ gives
$1 / (z^2 + 1) = 1 + \frac{(-1/2) z}{z - i} + \frac{(-1/2) z}{z + i}$. -/
theorem example1_moreira_mul_z {z : ℂ} (hz0 : z ≠ 0) (hzi : z ≠ I) (hzni : z ≠ -I) :
    1 / (z ^ 2 + 1) =
      1 + ((-1 / 2 : ℂ) * z) / (z - I) + ((-1 / 2 : ℂ) * z) / (z + I) := by
  have h := congrArg (fun w : ℂ ↦ z * w) (example1_moreira_decomp hz0 hzi hzni)
  have h1 : z * (1 / (z * (z ^ 2 + 1))) = 1 / (z ^ 2 + 1) := by
    field_simp [hz0]
  have h2 :
      z * (1 / z + (-1 / 2 : ℂ) / (z - I) + (-1 / 2 : ℂ) / (z + I)) =
        1 + ((-1 / 2 : ℂ) * z) / (z - I) + ((-1 / 2 : ℂ) * z) / (z + I) := by
    rw [mul_add, mul_add, mul_one_div_cancel hz0]
    ring
  rw [← h1, ← h2]
  exact h

/-- **Example 4.1 (`\eqref{moreira12}`)**: Moreira--Basilio's partial fraction expansion yields
$x[n] = \delta[n] - \cos(n \pi / 2)$ for $X(z) = 1 / (z^2 + 1)$ on $\{1 < \|z\|\}$. -/
theorem example1_moreira_zTransform :
    HasUnilateralZTransformOn
      (fun n : ℕ ↦ unitImpulse (n : ℤ) - Complex.cos ((n : ℝ) * Real.pi / 2))
      (fun z : ℂ ↦ 1 / (z ^ 2 + 1)) 1 := by
  have h0 := hasUnilateralZTransformOn_unitImpulse.mono (r := 0) (r' := 1) zero_le_one
  have hc := hasUnilateralZTransformOn_moreira_complex_single (-1 / 2) 1 (Real.pi / 2) 0
    zero_le_one
  have hsum := h0.add hc
  have hseq : (fun n : ℕ ↦
      unitImpulse (n : ℤ) + 2 * ((-1 / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ n *
        Complex.cos ((n : ℂ) * (Real.pi / 2 : ℝ) + (0 : ℝ))) =
      fun n : ℕ ↦ unitImpulse (n : ℤ) - Complex.cos ((n : ℝ) * Real.pi / 2) := by
    funext n
    simp only [ofReal_one, one_pow, mul_one, ofReal_zero, add_zero, ofReal_div, ofReal_neg,
      ofReal_ofNat]
    have hcos :
        Complex.cos ((n : ℂ) * ((Real.pi : ℂ) / 2)) =
          Complex.cos (((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) := by
      congr 1
      push_cast
      ring
    rw [hcos]
    push_cast
    ring
  rw [hseq] at hsum
  refine hsum.congr fun z hz ↦ ?_
  have h1lt : (1 : ℝ) < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h1lt)
  have hzi : z ≠ I := fun h ↦ by simp [h] at h1lt
  have hzni : z ≠ -I := fun h ↦ by simp [h] at h1lt
  rw [example1_moreira_mul_z hz0 hzi hzni]
  have hce : Complex.exp ((Real.pi : ℂ) / 2 * I) = I := by
    rw [Complex.exp_mul_I]
    norm_num [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hcen : Complex.exp (-((Real.pi : ℂ) / 2) * I) = -I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    norm_num [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp only [ofReal_one, ofReal_zero, ofReal_div, ofReal_neg, ofReal_ofNat, zero_mul, neg_zero,
    Complex.exp_zero, mul_one, one_mul]
  rw [hce, hcen]
  ring

private lemma half_I_pow_add_neg_I_pow (n : ℕ) :
    (I ^ n + (-I) ^ n) / 2 = Complex.cos ((n : ℝ) * Real.pi / 2) := by
  have hi : I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I]
    norm_num [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hni : -I = Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * I)) := by
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * I) = (-(Real.pi / 2 : ℝ)) * I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    norm_num [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [show (-I) ^ n = (Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * I))) ^ n by rw [← hni],
    show I ^ n = (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I)) ^ n by rw [← hi],
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    show (n : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * I) =
      (((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    show (n : ℂ) * -(((Real.pi / 2 : ℝ) : ℂ) * I) =
      (-((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- **Example 4.1 (Jurić's method, L355--366)**: Jurić's formula gives
$x[n] = \delta[n] - \frac{i^n + (-i)^n}{2} = \delta[n] - \cos(n\pi/2)$ on $\{1 < \|z\|\}$. -/
theorem example1_juric_zTransform :
    HasUnilateralZTransformOn
      (fun n : ℕ ↦ unitImpulse (n : ℤ) - (I ^ n + (-I) ^ n) / 2)
      (fun z : ℂ ↦ 1 / (z ^ 2 + 1)) 1 := by
  have h := example1_moreira_zTransform
  have hseq : (fun n : ℕ ↦ unitImpulse (n : ℤ) - Complex.cos ((n : ℝ) * Real.pi / 2)) =
      fun n : ℕ ↦ unitImpulse (n : ℤ) - (I ^ n + (-I) ^ n) / 2 := by
    funext n
    rw [half_I_pow_add_neg_I_pow]
  rwa [hseq] at h

/-- **Example 4.1 (Agreement of all three methods, L353 & L366)**: for every $n \in \mathbb{N}$,
`paperF0 1 (Real.pi / 2) 1 n` coincides with $\delta[n] - \cos(n \pi / 2)$. -/
theorem example1_methods_agree (n : ℕ) :
    (paperF0 1 (Real.pi / 2) 1 n : ℂ) =
      unitImpulse (n : ℤ) - Complex.cos ((n : ℝ) * Real.pi / 2) := by
  have h := example1_proposed_zTransform.eq_of_eqOn example1_moreira_zTransform fun _ _ ↦ rfl
  exact congrFun h n

/-! ### Section 4, Example 4.2: $X(z) = \frac{A z + B}{(z^2 - 2az + (a^2 + b^2))^3}$ -/

/-- **Example 4.2 (proposed unilateral Z-transform, L369--370)**: for $a = r \cos\theta$,
$b = r \sin\theta$ with $r > 0$ and $\sin\theta \ne 0$, `paperG A B r θ 3` has unilateral
Z-transform $z \mapsto (A z + B) / (z^2 - 2az + (a^2 + b^2))^3$ on $\{r < \|z\|\}$. -/
theorem example2_proposed_zTransform (A B : ℝ) {a b r θ : ℝ}
    (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) :
    HasUnilateralZTransformOn (fun n : ℕ ↦ (paperG A B r θ 3 n : ℂ))
      (fun z : ℂ ↦
        ((A : ℂ) * z + (B : ℂ)) /
          (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ 3) r :=
  hasUnilateralZTransformOn_paperG A B (by decide : 1 ≤ 3) hr hsin ha hb

/-- Sharp $j = 0$ summand $S_0$ in the $k = 3$ expansion of Example 4.2. -/
noncomputable def example2S0 (A B r θ : ℝ) (n : ℕ) : ℝ :=
  A * r * (paperChoose ((n : ℤ) - 3) 2 : ℝ) * Real.sin ((n : ℝ) * θ) +
    B * (paperChoose ((n : ℤ) - 4) 2 : ℝ) * Real.sin (((n : ℝ) - 1) * θ)

/-- Sharp $j = 1$ summand $S_1$ in the $k = 3$ expansion of Example 4.2. -/
noncomputable def example2S1 (A B r θ : ℝ) (n : ℕ) : ℝ :=
  A * r * (paperChoose (n : ℤ) 1 : ℝ) * (paperChoose ((n : ℤ) - 4) 1 : ℝ) *
      Real.sin (((n : ℝ) - 2) * θ) +
    B * (paperChoose ((n : ℤ) - 1) 1 : ℝ) * (paperChoose ((n : ℤ) - 5) 1 : ℝ) *
      Real.sin (((n : ℝ) - 3) * θ)

/-- Sharp $j = 2$ summand $S_2$ in the $k = 3$ expansion of Example 4.2. -/
noncomputable def example2S2 (A B r θ : ℝ) (n : ℕ) : ℝ :=
  A * r * (paperChoose (n : ℤ) 2 : ℝ) * Real.sin (((n : ℝ) - 4) * θ) +
    B * (paperChoose ((n : ℤ) - 1) 2 : ℝ) * Real.sin (((n : ℝ) - 5) * θ)

private lemma sin_five_mul_sub_five_sin_three_add_ten_sin (θ : ℝ) :
    Real.sin (5 * θ) - 5 * Real.sin (3 * θ) + 10 * Real.sin θ = 16 * Real.sin θ ^ 5 := by
  have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul']
    linear_combination Real.cos_sq_add_sin_sq θ
  have hs3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, hs2, hc2]
    have hpyth := Real.cos_sq_add_sin_sq θ
    linear_combination 2 * Real.sin θ * hpyth
  have hs4 : Real.sin (4 * θ) = 4 * Real.sin θ * Real.cos θ * (1 - 2 * Real.sin θ ^ 2) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, hs2, hc2]
    ring
  have hc4 : Real.cos (4 * θ) = 1 - 8 * Real.sin θ ^ 2 + 8 * Real.sin θ ^ 4 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul', hs2, hc2]
    have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linear_combination Real.cos_sq_add_sin_sq θ
    ring_nf
    rw [hcos]
    ring
  have hs5 : Real.sin (5 * θ) = 5 * Real.sin θ - 20 * Real.sin θ ^ 3 + 16 * Real.sin θ ^ 5 := by
    rw [show 5 * θ = 4 * θ + θ by ring, Real.sin_add, hs4, hc4]
    have hpyth := Real.cos_sq_add_sin_sq θ
    linear_combination 4 * Real.sin θ * (1 - 2 * Real.sin θ ^ 2) * hpyth
  rw [hs5, hs3]
  ring

private lemma paperF0_three_six {r θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    paperF0 r θ 3 6 = 1 := by
  rw [paperF0_def]
  simp only [Nat.reduceMul, Nat.sub_self, pow_zero, mul_one, show 3 - 1 = 2 by rfl,
    show 2 * 3 - 1 = 5 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  norm_num [paperChoose_def, Nat.choose_two_right]
  have hring :
      (2 : ℝ) / (2 * Real.sin θ) ^ 5 *
          (Real.sin (5 * θ) + -(5 * Real.sin (3 * θ)) + 10 * Real.sin θ) =
        (Real.sin (5 * θ) - 5 * Real.sin (3 * θ) + 10 * Real.sin θ) /
          (16 * Real.sin θ ^ 5) := by ring
  rw [hring, sin_five_mul_sub_five_sin_three_add_ten_sin]
  have hpow_ne : (16 : ℝ) * Real.sin θ ^ 5 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 5 hsin)
  exact div_self hpow_ne

private lemma paperF0_three_ge_six (r θ : ℝ) {n : ℕ} (hn : 6 ≤ n) :
    paperF0 r θ 3 n =
      r ^ (n - 6) / (16 * Real.sin θ ^ 5) *
        ((paperChoose ((n : ℤ) - 4) 2 : ℝ) * Real.sin (((n : ℝ) - 1) * θ) -
          (paperChoose ((n : ℤ) - 1) 1 : ℝ) * (paperChoose ((n : ℤ) - 5) 1 : ℝ) *
            Real.sin (((n : ℝ) - 3) * θ) +
          (paperChoose ((n : ℤ) - 1) 2 : ℝ) * Real.sin (((n : ℝ) - 5) * θ)) := by
  rw [paperF0_def]
  simp only [Nat.reduceMul, show 3 - 1 = 2 by rfl, show 2 * 3 - 1 = 5 by rfl,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [paperChoose_zero_right]
  rw [ite_eq_left (by omega : 1 ≤ n), ite_eq_left hn, sub_sub, sub_sub]
  norm_num
  ring

/-- **Example 4.2 (Expanded $k = 3$ formula)**: for all $n \in \mathbb{N}$ and $\sin\theta \ne 0$,
`paperG A B r θ 3 n` equals $A \delta[n - 5]$ plus the $n \ge 6$ sum
$\frac{r^{n-6}}{16 \sin^5\theta}(S_0 - S_1 + S_2)$. -/
theorem example2_expanded_eq (A B r θ : ℝ) (hsin : Real.sin θ ≠ 0) (n : ℕ) :
    paperG A B r θ 3 n =
      (if n = 5 then A else 0) +
        (if 6 ≤ n then
          r ^ (n - 6) / (16 * Real.sin θ ^ 5) *
            (example2S0 A B r θ n - example2S1 A B r θ n + example2S2 A B r θ n)
        else 0) := by
  rw [paperG_eq_paperF0]
  by_cases hn5 : n < 5
  · rw [paperF0_eq_zero_of_lt (by omega : n + 1 < 2 * 3),
      paperF0_eq_zero_of_lt (by omega : n < 2 * 3), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring
  · by_cases heq5 : n = 5
    · subst heq5
      rw [paperF0_three_six hsin, paperF0_eq_zero_of_lt (by decide : 5 < 2 * 3),
        ite_eq_left rfl, ite_eq_right (by decide)]
      ring
    · have hn6 : 6 ≤ n := by omega
      rw [ite_eq_right heq5, ite_eq_left hn6, zero_add, paperF0_three_ge_six r θ hn6,
        paperF0_three_ge_six r θ (by omega : 6 ≤ n + 1)]
      have hpow : r ^ (n + 1 - 6) = r ^ (n - 6) * r := by
        rw [show n + 1 - 6 = (n - 6) + 1 by omega, pow_succ]
      rw [hpow, example2S0, example2S1, example2S2]
      have hc1 : ((n + 1 : ℕ) : ℤ) - 4 = (n : ℤ) - 3 := by omega
      have hc2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      have hc3 : ((n + 1 : ℕ) : ℤ) - 5 = (n : ℤ) - 4 := by omega
      have ha1 : (((n + 1 : ℕ) : ℝ) - 1) * θ = (n : ℝ) * θ := by push_cast; ring
      have ha2 : (((n + 1 : ℕ) : ℝ) - 3) * θ = ((n : ℝ) - 2) * θ := by push_cast; ring
      have ha3 : (((n + 1 : ℕ) : ℝ) - 5) * θ = ((n : ℝ) - 4) * θ := by push_cast; ring
      rw [hc1, hc2, hc3, ha1, ha2, ha3]
      ring

/-- **Example 4.2 (Moreira--Basilio residue coefficient $A_{1,1}$, L397)**:
evaluating $z Y(z) = \frac{A z + B}{(z^2 - 2az + (a^2 + b^2))^3}$ at $z = 0$ yields $B / r^6$. -/
theorem example2_moreira_A11 (A B : ℝ) {a b r θ : ℝ}
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) :
    ((A : ℂ) * 0 + (B : ℂ)) /
        ((0 : ℂ) ^ 2 - 2 * (a : ℂ) * 0 + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ 3 =
      (B : ℂ) / (r : ℂ) ^ 6 := by
  have hsq : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = (r : ℂ) ^ 2 := by
    rw [ha, hb]
    push_cast
    have hpyth := Real.cos_sq_add_sin_sq θ
    have hpythC : (Complex.cos (θ : ℂ)) ^ 2 + (Complex.sin (θ : ℂ)) ^ 2 = 1 := by
      exact_mod_cast hpyth
    linear_combination (r : ℂ) ^ 2 * hpythC
  rw [hsq]
  ring

/-- **Example 4.2 (Jurić conjugate-pole pairing, L405)**: when $z_3 = \overline{z_2}$ and
$c_{3, 2-j} = \overline{c_{2, 2-j}}$, the conjugate pole sums combine into
$2 \mathfrak{Re}\!\left(\sum_{j=0}^2 c_{2, 2-j} \binom{n}{j} z_2^{n-j}\right)$. -/
theorem example2_juric_conj_pair (c₂ : ℕ → ℂ) (z₂ : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range 3, c₂ j * (Nat.choose n j : ℂ) * z₂ ^ (n - j)) +
        (∑ j ∈ Finset.range 3, star (c₂ j) * (Nat.choose n j : ℂ) * (star z₂) ^ (n - j)) =
      2 * ((∑ j ∈ Finset.range 3, c₂ j * (Nat.choose n j : ℂ) * z₂ ^ (n - j)).re : ℂ) := by
  set S : ℂ := ∑ j ∈ Finset.range 3, c₂ j * (Nat.choose n j : ℂ) * z₂ ^ (n - j)
  have hconj :
      (∑ j ∈ Finset.range 3, star (c₂ j) * (Nat.choose n j : ℂ) * (star z₂) ^ (n - j)) =
        star S := by
    dsimp only [S]
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_mul, star_pow, star_natCast]
    ring
  rw [hconj]
  exact_mod_cast Complex.add_conj S

/-- **Counterexample to typographical slips in Example 4.2 (`main.tex` L370 and L383--388)**:
for $A = 1$, $B = 0$, $r = 1$, $\theta = \pi / 2$, and $n = 6$, the true inverse Z-transform
of $z / (z^2 + 1)^3$ at $n = 6$ is `paperG 1 0 1 (Real.pi / 2) 3 6 = 0`, whereas the unedited
display `1 * paperF0 1 (Real.pi / 2) 3 6 + 0 * paperF0 1 (Real.pi / 2) 3 7` (L370) equals `1`,
and the unedited $S_0 + S_1 + S_2$ formula with swapped sine arguments and $+ S_1$ (L383--388)
evaluates to `3 / 8`. -/
theorem example2_source_display_counterexample :
    paperG 1 0 1 (Real.pi / 2) 3 6 = 0 ∧
      (1 : ℝ) * paperF0 1 (Real.pi / 2) 3 6 + 0 * paperF0 1 (Real.pi / 2) 3 7 = 1 ∧
      (1 : ℝ) ^ (6 - 6) / (16 * Real.sin (Real.pi / 2) ^ 5) *
        (((1 : ℝ) * 1 * (paperChoose 3 2 : ℝ) * Real.sin (5 * (Real.pi / 2)) +
            0 * (paperChoose 2 2 : ℝ) * Real.sin (6 * (Real.pi / 2))) +
          ((1 : ℝ) * 1 * (paperChoose 6 1 : ℝ) * (paperChoose 2 1 : ℝ) *
              Real.sin (3 * (Real.pi / 2)) +
            0 * (paperChoose 5 1 : ℝ) * (paperChoose 1 1 : ℝ) * Real.sin (4 * (Real.pi / 2))) +
          ((1 : ℝ) * 1 * (paperChoose 6 2 : ℝ) * Real.sin (1 * (Real.pi / 2)) +
            0 * (paperChoose 5 2 : ℝ) * Real.sin (1 * (Real.pi / 2)))) = 3 / 8 := by
  have hf6 : paperF0 1 (Real.pi / 2) 3 6 = 1 := paperF0_three_six (by simp)
  have hf7 : paperF0 1 (Real.pi / 2) 3 7 = 0 := by
    rw [paperF0_three_ge_six 1 (Real.pi / 2) (by decide)]
    have h1 : Real.sin (((7 : ℕ) - 1 : ℝ) * (Real.pi / 2)) = 0 := by
      have : ((7 : ℕ) - 1 : ℝ) * (Real.pi / 2) = (3 : ℕ) * Real.pi := by push_cast; ring
      rw [this]
      exact Real.sin_nat_mul_pi 3
    have h2 : Real.sin (((7 : ℕ) - 3 : ℝ) * (Real.pi / 2)) = 0 := by
      have : ((7 : ℕ) - 3 : ℝ) * (Real.pi / 2) = (2 : ℕ) * Real.pi := by push_cast; ring
      rw [this]
      exact Real.sin_nat_mul_pi 2
    have h3 : Real.sin (((7 : ℕ) - 5 : ℝ) * (Real.pi / 2)) = 0 := by
      have : ((7 : ℕ) - 5 : ℝ) * (Real.pi / 2) = (1 : ℕ) * Real.pi := by push_cast; ring
      rw [this]
      exact Real.sin_nat_mul_pi 1
    rw [h1, h2, h3]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [paperG_eq_paperF0, hf6, hf7]
    ring
  · rw [hf6, hf7]
    ring
  · have hs5 : Real.sin (5 * (Real.pi / 2)) = 1 := by
      rw [show (5 : ℝ) * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi_div_two]
    have hs3 : Real.sin (3 * (Real.pi / 2)) = -1 := by
      rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    simp only [Real.sin_pi_div_two, one_mul, zero_mul, add_zero, hs5, hs3]
    norm_num [paperChoose_def, Nat.choose_two_right]

end Papers.arxiv_2310_09808
