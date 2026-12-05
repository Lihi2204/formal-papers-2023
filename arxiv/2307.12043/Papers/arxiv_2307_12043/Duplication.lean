module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Aycock, "Euler and the
   Duplication Formula for the Gamma-Function", arXiv:2307.12043 (v1),
   https://arxiv.org/abs/2307.12043v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12043.Asymptotics
public import Papers.arxiv_2307_12043.Defs

/-!
# Derivation of Legendre's Duplication Formula from Euler's Formulas

Formalization of Section 3 and the concluding remarks (Section 4) of Alexander Aycock's note
*Euler and the Duplication Formula for the Gamma-Function* (`arXiv:2307.12043v1`), deriving
Legendre's duplication formula for the $\Gamma$-function directly from Euler's constant
relations $A = \frac{BC}{\sqrt{e}}$ and $B = C k \sqrt{e}$ with $k = \Delta(1/2)$.

## Main declarations

- `Papers.arxiv_2307_12043.constA_eq_constB_sq_div_delta_half_mul_exp_neg_one`:
  elimination of $C$ yielding $A = \frac{B^2}{\Delta(1/2)} e^{-1}$.
- `Papers.arxiv_2307_12043.substituted_const_relation`:
  explicit substituted identity relating $A$, $B$, and $k = \Delta(1/2)$ in terms of
  $\Gamma(a/b)$, $\Gamma(a/(2b))$, and $\Gamma(1/2 + a/(2b))$.
- `Papers.arxiv_2307_12043.inv_Gamma_div_eq_sqrt_two_pi_mul_two_rpow_div`:
  simplified reciprocal identity
  $\frac{1}{\Gamma(a/b)} = \frac{\sqrt{2\pi} \cdot 2^{1/2 - a/b}}
  {\Gamma(a/(2b)) \Gamma(1/2 + a/(2b))}$.
- `Papers.arxiv_2307_12043.legendre_duplication_of_ratio`:
  Legendre's duplication formula at $x = a/b$ for any $a, b > 0$.
- `Papers.arxiv_2307_12043.legendre_duplication`:
  Legendre's duplication formula
  $\Gamma(x) = \frac{2^{x-1}}{\sqrt{\pi}} \Gamma(x/2) \Gamma(x/2 + 1/2)$
  for all $x > 0$.
- `Papers.arxiv_2307_12043.gauss_multiplication_n1`,
  `Papers.arxiv_2307_12043.gauss_multiplication_n2`:
  specialization of Gauss's multiplication formula from Section 4 to $n = 1$ and $n = 2$.

## Source correspondence

- `constK_eq_formula`: Section 3.1, `eq: Value k`.
- `constA_eq_constB_sq_div_delta_half_mul_exp_neg_one`: Section 3.2, `eq: Relation AB`.
- `constB_eq_formula`: Section 3.2, `eq: Constant B`.
- `substituted_const_relation`: Section 3.2, unnumbered display following `eq: Constant B`.
- `inv_Gamma_div_eq_sqrt_two_pi_mul_two_rpow_div`: Section 3.2, second unnumbered display.
- `legendre_duplication_of_ratio`, `legendre_duplication`: Section 1
  `eq: Legendre Duplication Formula` and Section 3.2 final display.
- `gauss_multiplication_n1`, `gauss_multiplication_n2`: Section 4, concluding multiplication
  formula remark.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12043

/-! ### Elimination of $C$ and substitution of explicit constants -/

/-- Elimination of $C$ between $A = \frac{BC}{\sqrt{e}}$ and $B = C k \sqrt{e}$ with
$k = \Delta(1/2)$, yielding $A = \frac{B^2}{\Delta(1/2)} e^{-1}$. -/
theorem constA_eq_constB_sq_div_delta_half_mul_exp_neg_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    constA a b = constB a b ^ 2 / deltaEuler a b (1 / 2) * Real.exp (-1) := by
  have hrelA := constA_eq_constB_mul_constC_div_sqrt_exp ha hb
  have hrelB := constB_eq_constC_mul_constK_mul_sqrt_exp ha hb
  have hk_pos : 0 < constK a b := constK_pos ha hb
  have hsqrt_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hC_eq : constC a b = constB a b / (constK a b * Real.sqrt (Real.exp 1)) := by
    rw [hrelB]
    field_simp [hk_pos.ne', hsqrt_pos.ne']
  rw [hrelA, hC_eq, constK_def]
  have hsq : Real.sqrt (Real.exp 1) ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_pos 1).le
  rw [Real.exp_neg]
  calc
    constB a b * (constB a b / (deltaEuler a b (1 / 2) * Real.sqrt (Real.exp 1))) /
        Real.sqrt (Real.exp 1)
        = constB a b ^ 2 / (deltaEuler a b (1 / 2) * Real.sqrt (Real.exp 1) ^ 2) := by ring
    _ = constB a b ^ 2 / (deltaEuler a b (1 / 2) * Real.exp 1) := by rw [hsq]
    _ = constB a b ^ 2 / deltaEuler a b (1 / 2) * (Real.exp 1)⁻¹ := by ring

/-- Substituted constant relation obtained by inserting the explicit Gamma-function expressions
for $A$, $B$, and $k = \Delta(1/2)$ into $A = \frac{B^2}{\Delta(1/2)} e^{-1}$. -/
theorem substituted_const_relation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (2 * Real.pi) / Real.Gamma (a / b) * Real.exp (1 - a / b) *
        b ^ (1 / 2 - a / b) =
      (Real.sqrt (2 * Real.pi) / Real.Gamma (a / (2 * b)) * (2 * b) ^ (1 / 2 - a / (2 * b)) *
          Real.exp (1 - a / (2 * b))) ^ 2 /
        ((2 * b) ^ ((1 : ℝ) / 2) / Real.Gamma (a / (2 * b)) *
          Real.Gamma (1 / 2 + a / (2 * b))) *
        Real.exp (-1) := by
  have h := constA_eq_constB_sq_div_delta_half_mul_exp_neg_one ha hb
  rw [constA_def, constB_eq_formula, ← constK_def, constK_eq_formula] at h
  exact h

/-- Simplified reciprocal identity for $\Gamma(a/b)$ after cancelling common factors of
$\sqrt{2\pi}$, $e$, $b$, and $\Gamma(a/(2b))$. -/
theorem inv_Gamma_div_eq_sqrt_two_pi_mul_two_rpow_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.Gamma (a / b))⁻¹ =
      Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (1 / 2 - a / b) /
        (Real.Gamma (a / (2 * b)) * Real.Gamma (1 / 2 + a / (2 * b))) := by
  have hsub := substituted_const_relation ha hb
  have h2b : 0 < 2 * b := mul_pos zero_lt_two hb
  have hab : 0 < a / b := div_pos ha hb
  have hab2 : 0 < a / (2 * b) := div_pos ha h2b
  have hhalf : 0 < 1 / 2 + a / (2 * b) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hgam2 : Real.Gamma (a / (2 * b)) ≠ 0 := (Real.Gamma_pos_of_pos hab2).ne'
  have hgam3 : Real.Gamma (1 / 2 + a / (2 * b)) ≠ 0 := (Real.Gamma_pos_of_pos hhalf).ne'
  have hb_ne : b ^ (1 / 2 - a / b) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hexp_lhs : Real.exp (1 - a / b) ≠ 0 := Real.exp_ne_zero _
  have h2b_split : (2 * b) ^ (1 / 2 - a / (2 * b)) =
      (2 : ℝ) ^ (1 / 2 - a / (2 * b)) * b ^ (1 / 2 - a / (2 * b)) :=
    Real.mul_rpow zero_le_two hb.le
  have h2_half_split : (2 * b) ^ ((1 : ℝ) / 2) =
      (2 : ℝ) ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) :=
    Real.mul_rpow zero_le_two hb.le
  have h2_pow_simplify :
      ((2 : ℝ) ^ (1 / 2 - a / (2 * b))) ^ 2 / (2 : ℝ) ^ ((1 : ℝ) / 2) =
        (2 : ℝ) ^ (1 / 2 - a / b) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two, ← Real.rpow_sub zero_lt_two]
    congr 1
    field_simp [hb.ne']
    ring
  have hb_pow_simplify :
      (b ^ (1 / 2 - a / (2 * b))) ^ 2 / b ^ ((1 : ℝ) / 2) = b ^ (1 / 2 - a / b) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le, ← Real.rpow_sub hb]
    congr 1
    field_simp [hb.ne']
    ring
  have hexp_simplify :
      (Real.exp (1 - a / (2 * b))) ^ 2 * Real.exp (-1) = Real.exp (1 - a / b) := by
    rw [← Real.exp_nat_mul (1 - a / (2 * b)) 2, ← Real.exp_add]
    congr 1
    field_simp [hb.ne']
    ring
  have hrhs_simpl :
      (Real.sqrt (2 * Real.pi) / Real.Gamma (a / (2 * b)) * (2 * b) ^ (1 / 2 - a / (2 * b)) *
          Real.exp (1 - a / (2 * b))) ^ 2 /
        ((2 * b) ^ ((1 : ℝ) / 2) / Real.Gamma (a / (2 * b)) *
          Real.Gamma (1 / 2 + a / (2 * b))) *
        Real.exp (-1) =
      (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (1 / 2 - a / b) /
        (Real.Gamma (a / (2 * b)) * Real.Gamma (1 / 2 + a / (2 * b)))) *
        (Real.sqrt (2 * Real.pi) * Real.exp (1 - a / b) * b ^ (1 / 2 - a / b)) := by
    rw [h2b_split, h2_half_split]
    calc
      (Real.sqrt (2 * Real.pi) / Real.Gamma (a / (2 * b)) *
            ((2 : ℝ) ^ (1 / 2 - a / (2 * b)) * b ^ (1 / 2 - a / (2 * b))) *
            Real.exp (1 - a / (2 * b))) ^ 2 /
          ((2 : ℝ) ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) / Real.Gamma (a / (2 * b)) *
            Real.Gamma (1 / 2 + a / (2 * b))) *
          Real.exp (-1)
          = (Real.sqrt (2 * Real.pi) /
              (Real.Gamma (a / (2 * b)) * Real.Gamma (1 / 2 + a / (2 * b)))) *
            (((2 : ℝ) ^ (1 / 2 - a / (2 * b))) ^ 2 / (2 : ℝ) ^ ((1 : ℝ) / 2)) *
            ((b ^ (1 / 2 - a / (2 * b))) ^ 2 / b ^ ((1 : ℝ) / 2)) *
            ((Real.exp (1 - a / (2 * b))) ^ 2 * Real.exp (-1)) *
            Real.sqrt (2 * Real.pi) := by
          field_simp [hgam2, hgam3, (Real.rpow_pos_of_pos zero_lt_two ((1 : ℝ) / 2)).ne',
            (Real.rpow_pos_of_pos hb ((1 : ℝ) / 2)).ne']
      _ = (Real.sqrt (2 * Real.pi) /
              (Real.Gamma (a / (2 * b)) * Real.Gamma (1 / 2 + a / (2 * b)))) *
            (2 : ℝ) ^ (1 / 2 - a / b) *
            b ^ (1 / 2 - a / b) *
            Real.exp (1 - a / b) *
            Real.sqrt (2 * Real.pi) := by
          rw [h2_pow_simplify, hb_pow_simplify, hexp_simplify]
      _ = (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (1 / 2 - a / b) /
            (Real.Gamma (a / (2 * b)) * Real.Gamma (1 / 2 + a / (2 * b)))) *
            (Real.sqrt (2 * Real.pi) * Real.exp (1 - a / b) * b ^ (1 / 2 - a / b)) := by
          ring
  rw [hrhs_simpl] at hsub
  have hlhs_rearr :
      Real.sqrt (2 * Real.pi) / Real.Gamma (a / b) * Real.exp (1 - a / b) *
          b ^ (1 / 2 - a / b) =
        (Real.Gamma (a / b))⁻¹ *
          (Real.sqrt (2 * Real.pi) * Real.exp (1 - a / b) * b ^ (1 / 2 - a / b)) := by
    ring
  rw [hlhs_rearr] at hsub
  have hcommon_ne :
      Real.sqrt (2 * Real.pi) * Real.exp (1 - a / b) * b ^ (1 / 2 - a / b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsqrt_pos.ne' hexp_lhs) hb_ne
  exact mul_right_cancel₀ hcommon_ne hsub

/-! ### Legendre's duplication formula -/

/-- Legendre's duplication formula at the ratio $x = a/b$ for arbitrary parameters $a, b > 0$. -/
theorem legendre_duplication_of_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.Gamma (a / b) =
      (2 : ℝ) ^ (a / b - 1) / Real.sqrt Real.pi *
        Real.Gamma ((a / b) / 2) * Real.Gamma ((a / b) / 2 + 1 / 2) := by
  have hinv := inv_Gamma_div_eq_sqrt_two_pi_mul_two_rpow_div ha hb
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h2_ne : (2 : ℝ) ^ (1 / 2 - a / b) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hrecip := congrArg Inv.inv hinv
  rw [inv_inv, inv_div] at hrecip
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have h2_rel : ((2 : ℝ) ^ (1 / 2 - a / b) * Real.sqrt 2)⁻¹ = (2 : ℝ) ^ (a / b - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add zero_lt_two, ← Real.rpow_neg zero_le_two]
    congr 1
    ring
  have harg1 : a / (2 * b) = (a / b) / 2 := by
    field_simp [hb.ne']
  have harg2 : 1 / 2 + a / (2 * b) = (a / b) / 2 + 1 / 2 := by
    rw [harg1, add_comm]
  rw [hrecip, hsqrt2pi, harg2, harg1]
  calc
    Real.Gamma ((a / b) / 2) * Real.Gamma ((a / b) / 2 + 1 / 2) /
        (Real.sqrt 2 * Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - a / b))
        = ((2 : ℝ) ^ (1 / 2 - a / b) * Real.sqrt 2)⁻¹ / Real.sqrt Real.pi *
            Real.Gamma ((a / b) / 2) * Real.Gamma ((a / b) / 2 + 1 / 2) := by
          field_simp [hsqrt2_ne, hsqrt_pi_ne, h2_ne]
    _ = (2 : ℝ) ^ (a / b - 1) / Real.sqrt Real.pi *
            Real.Gamma ((a / b) / 2) * Real.Gamma ((a / b) / 2 + 1 / 2) := by
          rw [h2_rel]

/-- Legendre's duplication formula for the $\Gamma$-function:
$$\Gamma(x) = \frac{2^{x - 1}}{\sqrt{\pi}} \Gamma\left(\frac{x}{2}\right)
  \Gamma\left(\frac{x}{2} + \frac{1}{2}\right)$$
for every positive real $x > 0$, derived via Euler's functions $\Gamma_E, \Delta, \Theta$
by setting $a = x$ and $b = 1$. -/
theorem legendre_duplication {x : ℝ} (hx : 0 < x) :
    Real.Gamma x =
      (2 : ℝ) ^ (x - 1) / Real.sqrt Real.pi *
        Real.Gamma (x / 2) * Real.Gamma (x / 2 + 1 / 2) := by
  simpa using legendre_duplication_of_ratio hx zero_lt_one

/-! ### Concluding multiplication-formula specializations ($n = 1, 2$) -/

/-- The $n = 1$ specialization of Gauss's multiplication formula reduces to
$\Gamma(x) = \Gamma(x)$. -/
theorem gauss_multiplication_n1 (x : ℝ) :
    Real.Gamma x =
      Real.sqrt ((1 : ℝ) / (2 * Real.pi) ^ (1 - 1)) * (1 : ℝ) ^ (x - 1) *
        ∏ k ∈ Finset.range 1, Real.Gamma ((x + k) / 1) := by
  simp

/-- The $n = 2$ specialization of Gauss's multiplication formula coincides with Legendre's
duplication formula for $x > 0$. -/
theorem gauss_multiplication_n2 {x : ℝ} (hx : 0 < x) :
    Real.Gamma x =
      Real.sqrt ((2 : ℝ) / (2 * Real.pi) ^ (2 - 1)) * (2 : ℝ) ^ (x - 1) *
        ∏ k ∈ Finset.range 2, Real.Gamma ((x + k) / 2) := by
  rw [legendre_duplication hx, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt ((2 : ℝ) / (2 * Real.pi) ^ (2 - 1)) = (Real.sqrt Real.pi)⁻¹ := by
    have h1 : (2 : ℝ) / (2 * Real.pi) ^ (2 - 1) = Real.pi⁻¹ := by
      rw [show 2 - 1 = 1 by norm_num, pow_one]
      field_simp [hpi.ne']
    rw [h1, Real.sqrt_inv]
  rw [hsqrt]
  simp only [one_mul, Nat.cast_zero, add_zero, Nat.cast_one]
  have hhalf : (x + 1) / 2 = x / 2 + 1 / 2 := by ring
  rw [hhalf]
  ring

end Papers.arxiv_2307_12043
