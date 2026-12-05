module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiraku Kawanoue, "On a conjecture of
   Feigin, Wang and Yoshinaga", arXiv:2311.09045, https://arxiv.org/abs/2311.09045. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09045.Defs

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence Relations for $\widetilde{f_i^m}(x, y)$

This module establishes the auxiliary tail-sum identity `termM` (Section 2 of `arXiv:2311.09045`,
lines 185–338), Lemma 1 (`termM_eq_of_le`), and Proposition 1 (`fTilde_recurrence`). All proofs
use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_09045.termM`: the partial-sum difference $M_{i,m,l}$.
* `Papers.arxiv_2311_09045.termM_eq` (and `termM_eq_of_le`): Lemma 1, the closed form of
  $M_{i,m,l}$ for all $l \in \mathbb{N}$ and $m + i \ge 0$.
* `Papers.arxiv_2311_09045.termM_zero_eq`: specialization of Lemma 1 to $l = 0$.
* `Papers.arxiv_2311_09045.partialS_recurrence`: recurrence relation for $S_{i,m,0}$.
* `Papers.arxiv_2311_09045.fTilde_recurrence`: Proposition 1, the recurrence relation for
  $\widetilde{f_i^m}(x, y)$.
-/

public section

namespace Papers.arxiv_2311_09045

noncomputable section

open MvPolynomial

/-- Auxiliary partial-sum combination $M_{i,m,l} = -2 S_{i+1,m,l}
+ (x^2 + y^2 - (i+m+1)^2 - i^2) S_{i,m,l} - \frac{2i-1}{2m+2} S_{i-1,m+1,l+1}$. -/
def termM (i : ℤ) (m l : ℕ) : MvPolynomial (Fin 2) ℚ :=
  -2 * partialS (i + 1) m l +
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C (((i + m + 1 : ℤ) : ℚ) ^ 2 + (i : ℚ) ^ 2)) * partialS i m l -
    MvPolynomial.C ((2 * (i : ℚ) - 1) / (2 * m + 2)) * partialS (i - 1) (m + 1) (l + 1)

/-- Definitional unfolding of `termM`. -/
lemma termM_def (i : ℤ) (m l : ℕ) :
    termM i m l =
      -2 * partialS (i + 1) m l +
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C (((i + m + 1 : ℤ) : ℚ) ^ 2 + (i : ℚ) ^ 2)) * partialS i m l -
        MvPolynomial.C ((2 * (i : ℚ) - 1) / (2 * m + 2)) * partialS (i - 1) (m + 1) (l + 1) := by
  rfl

/-- For `m < l`, all tail sums in `termM i m l` vanish, so `termM i m l = 0`. -/
theorem termM_eq_zero_of_lt {i : ℤ} {m l : ℕ} (h : m < l) : termM i m l = 0 := by
  rw [termM_def, partialS_eq_zero_of_lt h, partialS_eq_zero_of_lt h,
    partialS_eq_zero_of_lt (Nat.add_lt_add_right h 1)]
  ring

/-- One-step recurrence relating `termM i m l` and `termM i m (l + 1)` for `l ≤ m`. -/
theorem termM_succ_step (i : ℤ) (m l : ℕ) (hl : l ≤ m) :
    termM i m l =
      -2 * termF (i + 1) m l +
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C (((i + m + 1 : ℤ) : ℚ) ^ 2 + (i : ℚ) ^ 2)) * termF i m l -
        MvPolynomial.C ((2 * (i : ℚ) - 1) / (2 * m + 2)) *
          termF (i - 1) (m + 1) (l + 1) +
        termM i m (l + 1) := by
  rw [termM_def, termM_def, partialS_eq_termF_add hl, partialS_eq_termF_add hl,
    partialS_eq_termF_add (Nat.succ_le_succ hl)]
  ring

private lemma eval_termF (v : Fin 2 → ℚ) (i : ℤ) (m u : ℕ) :
    MvPolynomial.eval v (termF i m u) =
      ((m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
        descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1)) *
      descPoch (v 0 + (((m : ℤ) + i + u : ℤ) : ℚ)) (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat *
      descPoch (v 1 + (((m : ℤ) + i : ℤ) : ℚ)) (m - u) *
      descPoch (v 1 + ((-i - u - 1 : ℤ) : ℚ)) (m - u) := by
  rw [termF_def]
  simp [descPoch_map]

private lemma descPoch_add_one_add_two {R : Type*} [CommRing R] (x a : R) (n : ℕ)
    (hn : (n : R) = 2 * a + 1) :
    descPoch (x + a + 1) (n + 2) = (x ^ 2 - (a + 1) ^ 2) * descPoch (x + a) n := by
  rw [descPoch_succ_left, add_sub_cancel_right, descPoch_succ_right, hn]
  ring

private lemma int_add_half_ne_zero (z : ℤ) : (z : ℚ) + 1 / 2 ≠ 0 := by
  intro hz
  have h2 : ((2 * z + 1 : ℤ) : ℚ) = 0 := by
    push_cast
    linear_combination 2 * hz
  have hZ : 2 * z + 1 = 0 := Int.cast_eq_zero.mp h2
  omega

private lemma two_mul_int_add_one_ne_zero (z : ℤ) : (2 * (z : ℚ) + 1) ≠ 0 := by
  intro hz
  have h2 : ((2 * z + 1 : ℤ) : ℚ) = 0 := by
    push_cast
    exact hz
  have hZ : 2 * z + 1 = 0 := Int.cast_eq_zero.mp h2
  omega

private lemma div_mul_div_d0 (a b c d0 : ℚ) : a / (b * d0 / c) = (a / d0) * (c / b) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private lemma div_mul_d0 (a b d0 : ℚ) : a / (b * d0) = (a / d0) * (1 / b) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma case_zero_bracket (x y m i : ℚ) (hA32 : 4 * m + 2 * i + 3 ≠ 0) :
    -2 * ((2 * m + 2 * i + 1) / (4 * m + 2 * i + 3)) * (x ^ 2 - (2 * m + i + 1) ^ 2) +
      (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) +
      (2 * i - 1) / (4 * m + 2 * i + 3) * (x ^ 2 - (2 * m + i + 1) ^ 2) =
      y ^ 2 + (m * (2 * m + 2 * i + m + 2) - i ^ 2) := by
  apply mul_right_cancel₀ hA32
  have hc1 : (2 * m + 2 * i + 1) / (4 * m + 2 * i + 3) * (4 * m + 2 * i + 3) =
      2 * m + 2 * i + 1 :=
    div_mul_cancel₀ _ hA32
  have hc2 : (2 * i - 1) / (4 * m + 2 * i + 3) * (4 * m + 2 * i + 3) = 2 * i - 1 :=
    div_mul_cancel₀ _ hA32
  calc
    (-2 * ((2 * m + 2 * i + 1) / (4 * m + 2 * i + 3)) * (x ^ 2 - (2 * m + i + 1) ^ 2) +
        (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) +
        (2 * i - 1) / (4 * m + 2 * i + 3) * (x ^ 2 - (2 * m + i + 1) ^ 2)) *
        (4 * m + 2 * i + 3)
      = -2 * ((2 * m + 2 * i + 1) / (4 * m + 2 * i + 3) * (4 * m + 2 * i + 3)) *
          (x ^ 2 - (2 * m + i + 1) ^ 2) +
        (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (4 * m + 2 * i + 3) +
        ((2 * i - 1) / (4 * m + 2 * i + 3) * (4 * m + 2 * i + 3)) *
          (x ^ 2 - (2 * m + i + 1) ^ 2) := by ring
    _ = -2 * (2 * m + 2 * i + 1) * (x ^ 2 - (2 * m + i + 1) ^ 2) +
        (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (4 * m + 2 * i + 3) +
        (2 * i - 1) * (x ^ 2 - (2 * m + i + 1) ^ 2) := by rw [hc1, hc2]
    _ = (y ^ 2 + (m * (2 * m + 2 * i + m + 2) - i ^ 2)) * (4 * m + 2 * i + 3) := by ring

private lemma case_zero_alg (x y m i fac pow px d0 : ℚ)
    (hA32 : 4 * m + 2 * i + 3 ≠ 0) (hm1 : m + 1 ≠ 0) :
    -2 * (pow * fac / ((2 * m + i + 3 / 2) * d0 / (m + i + 1 / 2)) *
        ((x ^ 2 - (2 * m + i + 1) ^ 2) * px)) +
      (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (pow * fac / d0 * px) -
      (2 * i - 1) / (2 * m + 2) * (-pow * ((m + 1) * fac) / ((2 * m + i + 3 / 2) * d0) *
        ((x ^ 2 - (2 * m + i + 1) ^ 2) * px)) =
      pow * fac / d0 * (y ^ 2 + (m * (2 * m + 2 * i + m + 2) - i ^ 2)) * px := by
  have h1 : 2 * m + i + 3 / 2 = (4 * m + 2 * i + 3) / 2 := by ring
  have h2 : m + i + 1 / 2 = (2 * m + 2 * i + 1) / 2 := by ring
  have hm2 : 2 * m + 2 = 2 * (m + 1) := by ring
  have hred : (2 * i - 1) / (2 * (m + 1)) * ((m + 1) / ((4 * m + 2 * i + 3) / 2)) =
      (2 * i - 1) / (4 * m + 2 * i + 3) := by
    field_simp
  have hfrac : ((2 * m + 2 * i + 1) / 2) / ((4 * m + 2 * i + 3) / 2) =
      (2 * m + 2 * i + 1) / (4 * m + 2 * i + 3) := by
    field_simp
  rw [h1, h2, hm2, div_mul_div_d0 _ _ _ d0, div_mul_d0 _ _ d0, hfrac]
  have hb := case_zero_bracket x y m i hA32
  calc
    -2 * (pow * fac / d0 * ((2 * m + 2 * i + 1) / (4 * m + 2 * i + 3)) *
        ((x ^ 2 - (2 * m + i + 1) ^ 2) * px)) +
      (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (pow * fac / d0 * px) -
      (2 * i - 1) / (2 * (m + 1)) * (-pow * ((m + 1) * fac) / d0 *
        (1 / ((4 * m + 2 * i + 3) / 2)) * ((x ^ 2 - (2 * m + i + 1) ^ 2) * px))
      = (pow * fac / d0 * px) *
          (-2 * ((2 * m + 2 * i + 1) / (4 * m + 2 * i + 3)) * (x ^ 2 - (2 * m + i + 1) ^ 2) +
            (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) +
            ((2 * i - 1) / (2 * (m + 1)) * ((m + 1) / ((4 * m + 2 * i + 3) / 2))) *
              (x ^ 2 - (2 * m + i + 1) ^ 2)) := by ring
    _ = (pow * fac / d0 * px) *
          (-2 * ((2 * m + 2 * i + 1) / (4 * m + 2 * i + 3)) * (x ^ 2 - (2 * m + i + 1) ^ 2) +
            (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) +
            (2 * i - 1) / (4 * m + 2 * i + 3) * (x ^ 2 - (2 * m + i + 1) ^ 2)) := by
        rw [hred]
    _ = (pow * fac / d0 * px) * (y ^ 2 + (m * (2 * m + 2 * i + m + 2) - i ^ 2)) := by
        rw [hb]
    _ = pow * fac / d0 * (y ^ 2 + (m * (2 * m + 2 * i + m + 2) - i ^ 2)) * px := by ring

private lemma case_succ_bracket (x y m i l : ℚ)
    (hA32 : 2 * m + 2 * i + 2 * l + 3 ≠ 0) (hl1 : l + 1 ≠ 0) :
    -2 * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
        (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (m + i + 1) ^ 2) +
      (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (y ^ 2 - (l + i + 1) ^ 2) +
      (2 * i - 1) * (m + 1) / ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) *
        (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (l + i + 1) ^ 2) -
      (m - l) / (l + 1) * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
        (y ^ 2 + ((l + 1) * (2 * m + 2 * i + (l + 1) + 2) - i ^ 2)) *
        (x ^ 2 - (m + i + l + 1) ^ 2) =
      (y ^ 2 + (l * (2 * m + 2 * i + l + 2) - i ^ 2)) * (y ^ 2 - (l + i + 1) ^ 2) := by
  have hK : (l + 1) * (2 * m + 2 * i + 2 * l + 3) ≠ 0 := mul_ne_zero hl1 hA32
  apply mul_right_cancel₀ hK
  have hcA : (2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3) *
      (2 * m + 2 * i + 2 * l + 3) = 2 * i + 2 * l + 1 :=
    div_mul_cancel₀ _ hA32
  have hcL : (m - l) / (l + 1) * (l + 1) = m - l := div_mul_cancel₀ _ hl1
  have hcK : ((2 * i - 1) * (m + 1)) / ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) *
      ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) = (2 * i - 1) * (m + 1) :=
    div_mul_cancel₀ _ hK
  calc
    (-2 * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
          (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (m + i + 1) ^ 2) +
        (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (y ^ 2 - (l + i + 1) ^ 2) +
        (2 * i - 1) * (m + 1) / ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) *
          (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (l + i + 1) ^ 2) -
        (m - l) / (l + 1) * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
          (y ^ 2 + ((l + 1) * (2 * m + 2 * i + (l + 1) + 2) - i ^ 2)) *
          (x ^ 2 - (m + i + l + 1) ^ 2)) *
        ((l + 1) * (2 * m + 2 * i + 2 * l + 3))
      = -2 * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3) *
            (2 * m + 2 * i + 2 * l + 3)) * (l + 1) *
          (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (m + i + 1) ^ 2) +
        (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (y ^ 2 - (l + i + 1) ^ 2) *
          ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) +
        ((2 * i - 1) * (m + 1) / ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) *
            ((l + 1) * (2 * m + 2 * i + 2 * l + 3))) *
          (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (l + i + 1) ^ 2) -
        ((m - l) / (l + 1) * (l + 1)) *
          ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3) *
            (2 * m + 2 * i + 2 * l + 3)) *
          (y ^ 2 + ((l + 1) * (2 * m + 2 * i + (l + 1) + 2) - i ^ 2)) *
          (x ^ 2 - (m + i + l + 1) ^ 2) := by ring
    _ = -2 * (2 * i + 2 * l + 1) * (l + 1) *
          (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (m + i + 1) ^ 2) +
        (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (y ^ 2 - (l + i + 1) ^ 2) *
          ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) +
        (2 * i - 1) * (m + 1) *
          (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (l + i + 1) ^ 2) -
        (m - l) * (2 * i + 2 * l + 1) *
          (y ^ 2 + ((l + 1) * (2 * m + 2 * i + (l + 1) + 2) - i ^ 2)) *
          (x ^ 2 - (m + i + l + 1) ^ 2) := by rw [hcA, hcL, hcK]
    _ = (y ^ 2 + (l * (2 * m + 2 * i + l + 2) - i ^ 2)) * (y ^ 2 - (l + i + 1) ^ 2) *
          ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) := by ring

private lemma case_succ_alg (x y m i l ch fac pow px py1 py2 d0 : ℚ)
    (hA32 : 2 * m + 2 * i + 2 * l + 3 ≠ 0) (hl1 : l + 1 ≠ 0) (hm1 : m + 1 ≠ 0) :
    -2 * (ch * pow * fac / ((m + i + l + 3 / 2) * d0 / (i + l + 1 / 2)) *
        ((x ^ 2 - (m + i + l + 1) ^ 2) * px) * ((y + m + i + 1) * py1) *
        (py2 * (y - m - i - 1))) +
      (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) *
        (ch * pow * fac / d0 * px * (py1 * (y + l + i + 1)) *
          ((y - i - l - 1) * py2)) -
      (2 * i - 1) / (2 * m + 2) *
        ((m + 1) * ch / (l + 1) * (-pow) * ((m + 1) * fac) /
          ((m + i + l + 3 / 2) * d0) *
          ((x ^ 2 - (m + i + l + 1) ^ 2) * px) * (py1 * (y + l + i + 1)) *
          ((y - i - l - 1) * py2)) +
      ch * (m - l) / (l + 1) * (-pow) * fac / ((m + i + l + 3 / 2) * d0 / (i + l + 1 / 2)) *
        (y ^ 2 + ((l + 1) * (2 * m + 2 * i + (l + 1) + 2) - i ^ 2)) *
        ((x ^ 2 - (m + i + l + 1) ^ 2) * px) * py1 * py2 =
      ch * pow * fac / d0 * (y ^ 2 + (l * (2 * m + 2 * i + l + 2) - i ^ 2)) *
        px * (py1 * (y + l + i + 1)) * ((y - i - l - 1) * py2) := by
  have h1 : m + i + l + 3 / 2 = (2 * m + 2 * i + 2 * l + 3) / 2 := by ring
  have h2 : i + l + 1 / 2 = (2 * i + 2 * l + 1) / 2 := by ring
  have hm2 : 2 * m + 2 = 2 * (m + 1) := by ring
  have hfrac1 : ((2 * i + 2 * l + 1) / 2) / ((2 * m + 2 * i + 2 * l + 3) / 2) =
      (2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3) := by
    field_simp
  have hfrac2 : (2 * i - 1) / (2 * (m + 1)) * ((m + 1) / (l + 1) * (m + 1) /
      ((2 * m + 2 * i + 2 * l + 3) / 2)) =
      (2 * i - 1) * (m + 1) / ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) := by
    field_simp
  rw [h1, h2, hm2, div_mul_div_d0 _ _ _ d0, div_mul_d0 _ _ d0, div_mul_div_d0 _ _ _ d0, hfrac1]
  have hyA : (y + m + i + 1) * (y - m - i - 1) = y ^ 2 - (m + i + 1) ^ 2 := by ring
  have hyB : (y + l + i + 1) * (y - i - l - 1) = y ^ 2 - (l + i + 1) ^ 2 := by ring
  have hb := case_succ_bracket x y m i l hA32 hl1
  calc
    -2 * (ch * pow * fac / d0 * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
        ((x ^ 2 - (m + i + l + 1) ^ 2) * px) * ((y + m + i + 1) * py1) *
        (py2 * (y - m - i - 1))) +
      (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) *
        (ch * pow * fac / d0 * px * (py1 * (y + l + i + 1)) * ((y - i - l - 1) * py2)) -
      (2 * i - 1) / (2 * (m + 1)) *
        ((m + 1) * ch / (l + 1) * (-pow) * ((m + 1) * fac) / d0 *
          (1 / ((2 * m + 2 * i + 2 * l + 3) / 2)) *
          ((x ^ 2 - (m + i + l + 1) ^ 2) * px) * (py1 * (y + l + i + 1)) *
          ((y - i - l - 1) * py2)) +
      ch * (m - l) / (l + 1) * (-pow) * fac / d0 *
        ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
        (y ^ 2 + ((l + 1) * (2 * m + 2 * i + (l + 1) + 2) - i ^ 2)) *
        ((x ^ 2 - (m + i + l + 1) ^ 2) * px) * py1 * py2
      = (ch * pow * fac / d0 * px * py1 * py2) *
          (-2 * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
              (x ^ 2 - (m + i + l + 1) ^ 2) * ((y + m + i + 1) * (y - m - i - 1)) +
            (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * ((y + l + i + 1) * (y - i - l - 1)) +
            ((2 * i - 1) / (2 * (m + 1)) * ((m + 1) / (l + 1) * (m + 1) /
              ((2 * m + 2 * i + 2 * l + 3) / 2))) *
              (x ^ 2 - (m + i + l + 1) ^ 2) * ((y + l + i + 1) * (y - i - l - 1)) -
            (m - l) / (l + 1) * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
              (y ^ 2 + ((l + 1) * (2 * m + 2 * i + (l + 1) + 2) - i ^ 2)) *
              (x ^ 2 - (m + i + l + 1) ^ 2)) := by ring
    _ = (ch * pow * fac / d0 * px * py1 * py2) *
          (-2 * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
              (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (m + i + 1) ^ 2) +
            (x ^ 2 + y ^ 2 - ((i + m + 1) ^ 2 + i ^ 2)) * (y ^ 2 - (l + i + 1) ^ 2) +
            (2 * i - 1) * (m + 1) / ((l + 1) * (2 * m + 2 * i + 2 * l + 3)) *
              (x ^ 2 - (m + i + l + 1) ^ 2) * (y ^ 2 - (l + i + 1) ^ 2) -
            (m - l) / (l + 1) * ((2 * i + 2 * l + 1) / (2 * m + 2 * i + 2 * l + 3)) *
              (y ^ 2 + ((l + 1) * (2 * m + 2 * i + (l + 1) + 2) - i ^ 2)) *
              (x ^ 2 - (m + i + l + 1) ^ 2)) := by rw [hyA, hyB, hfrac2]
    _ = (ch * pow * fac / d0 * px * py1 * py2) *
          ((y ^ 2 + (l * (2 * m + 2 * i + l + 2) - i ^ 2)) * (y ^ 2 - (l + i + 1) ^ 2)) := by
        rw [hb]
    _ = ch * pow * fac / d0 * (y ^ 2 + (l * (2 * m + 2 * i + l + 2) - i ^ 2)) *
          px * (py1 * (y + l + i + 1)) * ((y - i - l - 1) * py2) := by
        rw [← hyB]; ring

private lemma termM_eq_of_sub {i : ℤ} {m d : ℕ} (hi : 0 ≤ m + i) :
    ∀ l : ℕ, l + d = m →
      termM i m l =
        MvPolynomial.C ((m.choose l : ℚ) * (-1 : ℚ) ^ l * (m.factorial : ℚ) /
          descPoch ((((m : ℤ) + i + l : ℤ) : ℚ) + 1 / 2) (m + 1)) *
        (MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C ((l : ℚ) * (2 * m + 2 * i + l + 2) - (i : ℚ) ^ 2)) *
        descPoch (MvPolynomial.X 0 + MvPolynomial.C (((m : ℤ) + i + l : ℤ) : ℚ))
          (2 * (m : ℤ) + 2 * i + 2 * l + 1).toNat *
        descPoch (MvPolynomial.X 1 + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) (m - l) *
        descPoch (MvPolynomial.X 1 + MvPolynomial.C ((-i - l - 1 : ℤ) : ℚ)) (m - l) := by
  induction d with
  | zero =>
    intro l hl
    have hlm : l = m := by omega
    subst l
    rw [termM_succ_step i m m le_rfl, termM_eq_zero_of_lt (Nat.lt_succ_self m), add_zero]
    apply MvPolynomial.funext
    intro v
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, eval_X, eval_C,
      eval_termF, descPoch_map]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, descPoch_zero, mul_one]
    set n : ℕ := (2 * (m : ℤ) + 2 * i + 2 * (m : ℤ) + 1).toNat
    have hn1 : (2 * (m : ℤ) + 2 * (i + 1) + 2 * (m : ℤ) + 1).toNat = n + 2 := by
      dsimp [n]; omega
    have hn2 : (2 * ((m + 1 : ℕ) : ℤ) + 2 * (i - 1) + 2 * ((m + 1 : ℕ) : ℤ) + 1).toNat =
        n + 2 := by
      dsimp [n]; omega
    have hn_z : (n : ℤ) = 2 * (m : ℤ) + 2 * i + 2 * (m : ℤ) + 1 := by
      dsimp [n]; omega
    have hn_q : (n : ℚ) = 2 * (2 * (m : ℚ) + (i : ℚ)) + 1 := by
      rw [← Int.cast_natCast, hn_z]
      push_cast
      ring
    have hx_add1 : v 0 + (((m : ℤ) + (i + 1) + (m : ℤ) : ℤ) : ℚ) =
        v 0 + (2 * (m : ℚ) + (i : ℚ)) + 1 := by
      push_cast; ring
    have hx_add2 : v 0 + ((((m + 1 : ℕ) : ℤ) + (i - 1) + ((m + 1 : ℕ) : ℤ) : ℤ) : ℚ) =
        v 0 + (2 * (m : ℚ) + (i : ℚ)) + 1 := by
      push_cast; ring
    have hx_base : v 0 + (((m : ℤ) + i + (m : ℤ) : ℤ) : ℚ) =
        v 0 + (2 * (m : ℚ) + (i : ℚ)) := by
      push_cast; ring
    rw [hn1, hn2, hx_add1, hx_add2, hx_base,
      descPoch_add_one_add_two (v 0) (2 * (m : ℚ) + (i : ℚ)) n hn_q]
    set px : ℚ := descPoch (v 0 + (2 * (m : ℚ) + (i : ℚ))) n
    have hd_arg1 : (((m : ℤ) + (i + 1) + (m : ℤ) : ℤ) : ℚ) + 1 / 2 =
        (((2 * (m : ℤ) + i + 1 : ℤ) : ℚ) + 1 / 2) := by
      push_cast; ring
    have hd_arg2 : (((m : ℤ) + i + (m : ℤ) : ℤ) : ℚ) + 1 / 2 =
        (((2 * (m : ℤ) + i : ℤ) : ℚ) + 1 / 2) := by
      push_cast; ring
    have hd_arg3 : ((((m + 1 : ℕ) : ℤ) + (i - 1) + ((m + 1 : ℕ) : ℤ) : ℤ) : ℚ) + 1 / 2 =
        (((2 * (m : ℤ) + i + 1 : ℤ) : ℚ) + 1 / 2) := by
      push_cast; ring
    rw [hd_arg1, hd_arg2, hd_arg3]
    set d0 : ℚ := descPoch (((2 * (m : ℤ) + i : ℤ) : ℚ) + 1 / 2) (m + 1)
    set d1 : ℚ := descPoch (((2 * (m : ℤ) + i + 1 : ℤ) : ℚ) + 1 / 2) (m + 1)
    set d2 : ℚ := descPoch (((2 * (m : ℤ) + i + 1 : ℤ) : ℚ) + 1 / 2) (m + 2)
    have hmi : ((m : ℚ) + (i : ℚ) + 1 / 2) ≠ 0 := by
      intro h
      apply int_add_half_ne_zero ((m : ℤ) + i)
      push_cast
      linear_combination h
    have hd2_eq : d2 = (2 * (m : ℚ) + (i : ℚ) + 3 / 2) * d0 := by
      dsimp [d2, d0]
      conv_lhs => rw [descPoch_succ_left]
      have h1 : (((2 * (m : ℤ) + i + 1 : ℤ) : ℚ) + 1 / 2) - 1 =
          (((2 * (m : ℤ) + i : ℤ) : ℚ) + 1 / 2) := by
        push_cast; ring
      have h2 : (((2 * (m : ℤ) + i + 1 : ℤ) : ℚ) + 1 / 2) =
          2 * (m : ℚ) + (i : ℚ) + 3 / 2 := by
        push_cast; ring
      rw [h1, h2]
    have hd1_mul : d1 * ((m : ℚ) + (i : ℚ) + 1 / 2) = d2 := by
      dsimp [d1, d2]
      conv_rhs => rw [descPoch_succ_right]
      have h1 : (((2 * (m : ℤ) + i + 1 : ℤ) : ℚ) + 1 / 2) - ((m + 1 : ℕ) : ℚ) =
          (m : ℚ) + (i : ℚ) + 1 / 2 := by
        push_cast; ring
      rw [h1]
    have hd1_eq : d1 = (2 * (m : ℚ) + (i : ℚ) + 3 / 2) * d0 / ((m : ℚ) + (i : ℚ) + 1 / 2) :=
      eq_div_of_mul_eq hmi (hd1_mul.trans hd2_eq)
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow : (-1 : ℚ) ^ (m + 1) = -(-1 : ℚ) ^ m := by ring
    have hA32 : 4 * (m : ℚ) + 2 * (i : ℚ) + 3 ≠ 0 := by
      intro h
      apply two_mul_int_add_one_ne_zero (2 * (m : ℤ) + i + 1)
      push_cast
      linear_combination h
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    rw [hd2_eq, hd1_eq, hfac, hpow]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact case_zero_alg (v 0) (v 1) (m : ℚ) (i : ℚ) (m.factorial : ℚ) ((-1 : ℚ) ^ m)
      px d0 hA32 hm1
  | succ d ih =>
    intro l hd
    have hl : l ≤ m := by omega
    have hl1 : l + 1 + d = m := by omega
    rw [termM_succ_step i m l hl, ih (l + 1) hl1]
    apply MvPolynomial.funext
    intro v
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, eval_X, eval_C,
      eval_termF, descPoch_map]
    have hm_sub : m - l = d + 1 := by omega
    have hm1_sub : m + 1 - (l + 1) = d + 1 := by omega
    have hm_sub1 : m - (l + 1) = d := by omega
    rw [hm_sub, hm1_sub, hm_sub1]
    set n : ℕ := (2 * (m : ℤ) + 2 * i + 2 * (l : ℤ) + 1).toNat
    have hn1 : (2 * (m : ℤ) + 2 * (i + 1) + 2 * (l : ℤ) + 1).toNat = n + 2 := by
      dsimp [n]; omega
    have hn2 : (2 * ((m + 1 : ℕ) : ℤ) + 2 * (i - 1) + 2 * ((l + 1 : ℕ) : ℤ) + 1).toNat =
        n + 2 := by
      dsimp [n]; omega
    have hn3 : (2 * (m : ℤ) + 2 * i + 2 * ((l + 1 : ℕ) : ℤ) + 1).toNat = n + 2 := by
      dsimp [n]; omega
    have hn_z : (n : ℤ) = 2 * (m : ℤ) + 2 * i + 2 * (l : ℤ) + 1 := by
      dsimp [n]; omega
    have hn_q : (n : ℚ) = 2 * ((m : ℚ) + (i : ℚ) + (l : ℚ)) + 1 := by
      rw [← Int.cast_natCast, hn_z]
      push_cast
      ring
    have hx_add1 : v 0 + (((m : ℤ) + (i + 1) + (l : ℤ) : ℤ) : ℚ) =
        v 0 + ((m : ℚ) + (i : ℚ) + (l : ℚ)) + 1 := by
      push_cast; ring
    have hx_add2 : v 0 + ((((m + 1 : ℕ) : ℤ) + (i - 1) + ((l + 1 : ℕ) : ℤ) : ℤ) : ℚ) =
        v 0 + ((m : ℚ) + (i : ℚ) + (l : ℚ)) + 1 := by
      push_cast; ring
    have hx_add3 : v 0 + (((m : ℤ) + i + ((l + 1 : ℕ) : ℤ) : ℤ) : ℚ) =
        v 0 + ((m : ℚ) + (i : ℚ) + (l : ℚ)) + 1 := by
      push_cast; ring
    have hx_base : v 0 + (((m : ℤ) + i + (l : ℤ) : ℤ) : ℚ) =
        v 0 + ((m : ℚ) + (i : ℚ) + (l : ℚ)) := by
      push_cast; ring
    rw [hn1, hn2, hn3, hx_add1, hx_add2, hx_add3, hx_base,
      descPoch_add_one_add_two (v 0) ((m : ℚ) + (i : ℚ) + (l : ℚ)) n hn_q]
    set px : ℚ := descPoch (v 0 + ((m : ℚ) + (i : ℚ) + (l : ℚ))) n
    have hy1_1 : descPoch (v 1 + (((m : ℤ) + (i + 1) : ℤ) : ℚ)) (d + 1) =
        (v 1 + (m : ℚ) + (i : ℚ) + 1) * descPoch (v 1 + (((m : ℤ) + i : ℤ) : ℚ)) d := by
      rw [descPoch_succ_left]
      congr 1
      · push_cast; ring
      · congr 1
        push_cast; ring
    have hy1_2 : descPoch (v 1 + (((m : ℤ) + i : ℤ) : ℚ)) (d + 1) =
        descPoch (v 1 + (((m : ℤ) + i : ℤ) : ℚ)) d * (v 1 + (l : ℚ) + (i : ℚ) + 1) := by
      rw [descPoch_succ_right]
      congr 1
      have hmd : (m : ℚ) - (d : ℚ) = (l : ℚ) + 1 := by
        have h1 : (m : ℤ) - (d : ℤ) = (l : ℤ) + 1 := by omega
        exact_mod_cast h1
      push_cast
      linear_combination hmd
    have hy1_3 : descPoch (v 1 + ((((m + 1 : ℕ) : ℤ) + (i - 1) : ℤ) : ℚ)) (d + 1) =
        descPoch (v 1 + (((m : ℤ) + i : ℤ) : ℚ)) d * (v 1 + (l : ℚ) + (i : ℚ) + 1) := by
      have harg : ((((m + 1 : ℕ) : ℤ) + (i - 1) : ℤ) : ℚ) = (((m : ℤ) + i : ℤ) : ℚ) := by
        push_cast; ring
      rw [harg, hy1_2]
    have hy2_1 : descPoch (v 1 + ((-(i + 1) - (l : ℤ) - 1 : ℤ) : ℚ)) (d + 1) =
        descPoch (v 1 + ((-i - ((l + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ)) d *
          (v 1 - (m : ℚ) - (i : ℚ) - 1) := by
      have harg : ((-(i + 1) - (l : ℤ) - 1 : ℤ) : ℚ) = ((-i - ((l + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ) := by
        push_cast; ring
      rw [harg, descPoch_succ_right]
      congr 1
      have hld : -(l : ℚ) - (d : ℚ) - 2 = -(m : ℚ) - 1 := by
        have h1 : -(l : ℤ) - (d : ℤ) - 2 = -(m : ℤ) - 1 := by omega
        exact_mod_cast h1
      push_cast
      linear_combination hld
    have hy2_2 : descPoch (v 1 + ((-i - (l : ℤ) - 1 : ℤ) : ℚ)) (d + 1) =
        (v 1 - (i : ℚ) - (l : ℚ) - 1) *
          descPoch (v 1 + ((-i - ((l + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ)) d := by
      rw [descPoch_succ_left]
      congr 1
      · push_cast; ring
      · congr 1
        push_cast; ring
    have hy2_3 : descPoch (v 1 + ((-(i - 1) - ((l + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ)) (d + 1) =
        (v 1 - (i : ℚ) - (l : ℚ) - 1) *
          descPoch (v 1 + ((-i - ((l + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ)) d := by
      have harg : ((-(i - 1) - ((l + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ) =
          ((-i - (l : ℤ) - 1 : ℤ) : ℚ) := by
        push_cast; ring
      rw [harg, hy2_2]
    rw [hy1_1, hy1_2, hy1_3, hy2_1, hy2_2, hy2_3]
    set py1 : ℚ := descPoch (v 1 + (((m : ℤ) + i : ℤ) : ℚ)) d
    set py2 : ℚ := descPoch (v 1 + ((-i - ((l + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ)) d
    have hd_arg1 : (((m : ℤ) + (i + 1) + (l : ℤ) : ℤ) : ℚ) + 1 / 2 =
        (((m : ℤ) + i + l + 1 : ℤ) : ℚ) + 1 / 2 := by
      push_cast; ring
    have hd_arg2 : ((((m + 1 : ℕ) : ℤ) + (i - 1) + ((l + 1 : ℕ) : ℤ) : ℤ) : ℚ) + 1 / 2 =
        (((m : ℤ) + i + l + 1 : ℤ) : ℚ) + 1 / 2 := by
      push_cast; ring
    have hd_arg3 : (((m : ℤ) + i + ((l + 1 : ℕ) : ℤ) : ℤ) : ℚ) + 1 / 2 =
        (((m : ℤ) + i + l + 1 : ℤ) : ℚ) + 1 / 2 := by
      push_cast; ring
    rw [hd_arg1, hd_arg2, hd_arg3]
    set d0 : ℚ := descPoch ((((m : ℤ) + i + l : ℤ) : ℚ) + 1 / 2) (m + 1)
    set d1 : ℚ := descPoch ((((m : ℤ) + i + l + 1 : ℤ) : ℚ) + 1 / 2) (m + 1)
    set d2 : ℚ := descPoch ((((m : ℤ) + i + l + 1 : ℤ) : ℚ) + 1 / 2) (m + 2)
    have hil : ((i : ℚ) + (l : ℚ) + 1 / 2) ≠ 0 := by
      intro h
      apply int_add_half_ne_zero (i + l)
      push_cast
      linear_combination h
    have hd2_eq : d2 = ((m : ℚ) + (i : ℚ) + (l : ℚ) + 3 / 2) * d0 := by
      dsimp [d2, d0]
      conv_lhs => rw [descPoch_succ_left]
      have h1 : (((m : ℤ) + i + l + 1 : ℤ) : ℚ) + 1 / 2 - 1 =
          (((m : ℤ) + i + l : ℤ) : ℚ) + 1 / 2 := by
        push_cast; ring
      have h2 : (((m : ℤ) + i + l + 1 : ℤ) : ℚ) + 1 / 2 =
          (m : ℚ) + (i : ℚ) + (l : ℚ) + 3 / 2 := by
        push_cast; ring
      rw [h1, h2]
    have hd1_mul : d1 * ((i : ℚ) + (l : ℚ) + 1 / 2) = d2 := by
      dsimp [d1, d2]
      conv_rhs => rw [descPoch_succ_right]
      have h1 : (((m : ℤ) + i + l + 1 : ℤ) : ℚ) + 1 / 2 - ((m + 1 : ℕ) : ℚ) =
          (i : ℚ) + (l : ℚ) + 1 / 2 := by
        push_cast; ring
      rw [h1]
    have hd1_eq : d1 = ((m : ℚ) + (i : ℚ) + (l : ℚ) + 3 / 2) * d0 /
        ((i : ℚ) + (l : ℚ) + 1 / 2) :=
      eq_div_of_mul_eq hil (hd1_mul.trans hd2_eq)
    have hl1_ne : ((l : ℚ) + 1) ≠ 0 := by positivity
    have hch1 : (m.choose (l + 1) : ℚ) =
        (m.choose l : ℚ) * ((m : ℚ) - (l : ℚ)) / ((l : ℚ) + 1) := by
      apply eq_div_of_mul_eq hl1_ne
      have hnat := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq m l)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hl] at hnat
      exact hnat
    have hch2 : ((m + 1).choose (l + 1) : ℚ) =
        ((m : ℚ) + 1) * (m.choose l : ℚ) / ((l : ℚ) + 1) := by
      apply eq_div_of_mul_eq hl1_ne
      have hnat := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq m l)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hnat
      exact hnat.symm
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow : (-1 : ℚ) ^ (l + 1) = -(-1 : ℚ) ^ l := by ring
    have hA32 : 2 * (m : ℚ) + 2 * (i : ℚ) + 2 * (l : ℚ) + 3 ≠ 0 := by
      intro h
      apply two_mul_int_add_one_ne_zero ((m : ℤ) + i + l + 1)
      push_cast
      linear_combination h
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    rw [hd2_eq, hd1_eq, hch1, hch2, hfac, hpow]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
    exact case_succ_alg (v 0) (v 1) (m : ℚ) (i : ℚ) (l : ℚ) (m.choose l : ℚ)
      (m.factorial : ℚ) ((-1 : ℚ) ^ l) px py1 py2 d0 hA32 hl1_ne hm1

/-- Explicit closed form of $M_{i,m,l}$ for $0 \le m + i$ and $l \le m$. -/
theorem termM_eq_of_le {i : ℤ} {m l : ℕ} (hi : 0 ≤ m + i) (hl : l ≤ m) :
    termM i m l =
      MvPolynomial.C ((m.choose l : ℚ) * (-1 : ℚ) ^ l * (m.factorial : ℚ) /
        descPoch ((((m : ℤ) + i + l : ℤ) : ℚ) + 1 / 2) (m + 1)) *
      (MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C ((l : ℚ) * (2 * m + 2 * i + l + 2) - (i : ℚ) ^ 2)) *
      descPoch (MvPolynomial.X 0 + MvPolynomial.C (((m : ℤ) + i + l : ℤ) : ℚ))
        (2 * (m : ℤ) + 2 * i + 2 * l + 1).toNat *
      descPoch (MvPolynomial.X 1 + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) (m - l) *
      descPoch (MvPolynomial.X 1 + MvPolynomial.C ((-i - l - 1 : ℤ) : ℚ)) (m - l) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
  exact termM_eq_of_sub hi l hd.symm

/-- Explicit closed form of $M_{i,m,l}$ for all $l \in \mathbb{N}$ when $0 \le m + i$
(vanishing on both sides for $m < l$ via $\binom{m}{l} = 0$). -/
theorem termM_eq {i : ℤ} {m l : ℕ} (hi : 0 ≤ m + i) :
    termM i m l =
      MvPolynomial.C ((m.choose l : ℚ) * (-1 : ℚ) ^ l * (m.factorial : ℚ) /
        descPoch ((((m : ℤ) + i + l : ℤ) : ℚ) + 1 / 2) (m + 1)) *
      (MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C ((l : ℚ) * (2 * m + 2 * i + l + 2) - (i : ℚ) ^ 2)) *
      descPoch (MvPolynomial.X 0 + MvPolynomial.C (((m : ℤ) + i + l : ℤ) : ℚ))
        (2 * (m : ℤ) + 2 * i + 2 * l + 1).toNat *
      descPoch (MvPolynomial.X 1 + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) (m - l) *
      descPoch (MvPolynomial.X 1 + MvPolynomial.C ((-i - l - 1 : ℤ) : ℚ)) (m - l) := by
  by_cases hl : l ≤ m
  · exact termM_eq_of_le hi hl
  · have hlt : m < l := Nat.lt_of_not_ge hl
    rw [termM_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Specialization of `termM_eq` to $l = 0$. -/
theorem termM_zero_eq (i : ℤ) (m : ℕ) (hi : 0 ≤ m + i) :
    termM i m 0 =
      MvPolynomial.C ((m.factorial : ℚ) / descPoch (((m : ℤ) + i : ℚ) + 1 / 2) (m + 1)) *
      descPoch (MvPolynomial.X 0 + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ))
        (2 * (m : ℤ) + 2 * i + 1).toNat *
      descPoch (MvPolynomial.X 1 + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) (m + 1) *
      descPoch (MvPolynomial.X 1 - MvPolynomial.C (i : ℚ)) (m + 1) := by
  rw [termM_eq_of_le hi (Nat.zero_le m)]
  have hy1 : descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ))
      (m + 1) =
      descPoch (MvPolynomial.X 1 + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) m *
        (MvPolynomial.X 1 + MvPolynomial.C (i : ℚ)) := by
    rw [descPoch_succ_right]
    congr 1
    simp only [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
      sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
    congr 2
    push_cast; ring
  have hy2 : descPoch (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (i : ℚ)) (m + 1) =
      (MvPolynomial.X 1 - MvPolynomial.C (i : ℚ)) *
        descPoch (MvPolynomial.X 1 + MvPolynomial.C ((-i - (0 : ℕ) - 1 : ℤ) : ℚ)) m := by
    rw [descPoch_succ_left]
    congr 1
    congr 1
    simp only [sub_eq_add_neg, add_assoc, ← map_one (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
      ← map_neg, ← map_add]
    congr 2
    push_cast; ring
  rw [hy1, hy2]
  have hz0 : (m : ℤ) + i + ((0 : ℕ) : ℤ) = (m : ℤ) + i := by omega
  have hc2 : (2 * (m : ℤ) + 2 * i + 2 * (0 : ℕ) + 1).toNat =
      (2 * (m : ℤ) + 2 * i + 1).toNat := by omega
  have hc3 : (((0 : ℕ) : ℚ) * (2 * m + 2 * i + (0 : ℕ) + 2) - (i : ℚ) ^ 2) =
      -((i : ℚ) ^ 2) := by push_cast; ring
  have hc4 : (m.choose 0 : ℚ) * (-1 : ℚ) ^ 0 * (m.factorial : ℚ) /
      descPoch ((((m : ℤ) + i + (0 : ℕ) : ℤ) : ℚ) + 1 / 2) (m + 1) =
      (m.factorial : ℚ) / descPoch (((m : ℤ) + i : ℚ) + 1 / 2) (m + 1) := by
    rw [hz0, Nat.choose_zero_right, Nat.cast_one, pow_zero]
    simp only [Int.cast_add, Int.cast_natCast, one_mul]
  rw [hc4, hz0, hc2, hc3, Nat.sub_zero]
  have hsq : MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C (-((i : ℚ) ^ 2)) =
      (MvPolynomial.X 1 + MvPolynomial.C (i : ℚ)) *
        (MvPolynomial.X 1 - MvPolynomial.C (i : ℚ)) := by
    rw [map_neg, map_pow]
    ring
  rw [hsq]
  ring

private lemma two_mul_int_sub_one_ne_zero (i : ℤ) : (2 * (i : ℚ) - 1) ≠ 0 := by
  intro h
  have h2 : ((2 * i - 1 : ℤ) : ℚ) = 0 := by
    push_cast
    exact h
  have hZ : 2 * i - 1 = 0 := Int.cast_eq_zero.mp h2
  omega

private lemma mul_termF_pred_succ_zero (i : ℤ) (m : ℕ) (hi : 0 ≤ m + i) :
    MvPolynomial.C ((2 * (i : ℚ) - 1) / (2 * m + 2)) * termF (i - 1) (m + 1) 0 =
      termM i m 0 := by
  rw [termM_zero_eq i m hi]
  apply MvPolynomial.funext
  intro v
  simp only [map_mul, eval_C, eval_termF, descPoch_map]
  simp only [map_add, map_sub, eval_X, eval_C]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  have harg_x : v 0 + ((((m + 1 : ℕ) : ℤ) + (i - 1) + (0 : ℕ) : ℤ) : ℚ) =
      v 0 + (((m : ℤ) + i : ℤ) : ℚ) := by
    push_cast; ring
  have harg_y1 : v 1 + ((((m + 1 : ℕ) : ℤ) + (i - 1) : ℤ) : ℚ) =
      v 1 + (((m : ℤ) + i : ℤ) : ℚ) := by
    push_cast; ring
  have harg_y2 : v 1 + ((-(i - 1) - (0 : ℕ) - 1 : ℤ) : ℚ) = v 1 - (i : ℚ) := by
    push_cast; ring
  have harg_n : (2 * ((m + 1 : ℕ) : ℤ) + 2 * (i - 1) + 2 * (0 : ℕ) + 1).toNat =
      (2 * (m : ℤ) + 2 * i + 1).toNat := by
    omega
  have harg_d : ((((m + 1 : ℕ) : ℤ) + (i - 1) + (0 : ℕ) : ℤ) : ℚ) + 1 / 2 =
      ((m : ℤ) + i : ℚ) + 1 / 2 := by
    push_cast; ring
  rw [harg_x, harg_y1, harg_y2, harg_n, harg_d]
  set px : ℚ := descPoch (v 0 + (((m : ℤ) + i : ℤ) : ℚ)) (2 * (m : ℤ) + 2 * i + 1).toNat
  set py1 : ℚ := descPoch (v 1 + (((m : ℤ) + i : ℤ) : ℚ)) (m + 1)
  set py2 : ℚ := descPoch (v 1 - (i : ℚ)) (m + 1)
  set d0 : ℚ := descPoch (((m : ℤ) + i : ℚ) + 1 / 2) (m + 1)
  have hd_succ : descPoch (((m : ℤ) + i : ℚ) + 1 / 2) (m + 2) =
      d0 * ((2 * (i : ℚ) - 1) / 2) := by
    dsimp [d0]
    rw [descPoch_succ_right]
    congr 1
    push_cast; ring
  have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h2i : (2 * (i : ℚ) - 1) ≠ 0 := two_mul_int_sub_one_ne_zero i
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2 : 2 * (m : ℚ) + 2 = 2 * ((m : ℚ) + 1) := by ring
  have hd0 : d0 ≠ 0 := by
    dsimp [d0]
    simpa [Int.cast_add, Int.cast_natCast] using
      descPoch_halfInt_ne_zero (K := ℚ) ((m : ℤ) + i) (m + 1)
  rw [hd_succ, hfac, hm2]
  field_simp

/-- Recurrence relation for `partialS` at `l = 0` when `0 ≤ m + i`. -/
theorem partialS_recurrence {i : ℤ} {m : ℕ} (hi : 0 ≤ m + i) :
    MvPolynomial.C ((2 * (i : ℚ) - 1) / (2 * m + 2)) * partialS (i - 1) (m + 1) 0 =
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C (((i + m + 1 : ℤ) : ℚ) ^ 2 + (i : ℚ) ^ 2)) * partialS i m 0 -
      2 * partialS (i + 1) m 0 := by
  have h0 : partialS (i - 1) (m + 1) 0 =
      termF (i - 1) (m + 1) 0 + partialS (i - 1) (m + 1) 1 :=
    partialS_eq_termF_add (Nat.zero_le (m + 1))
  rw [h0, mul_add, mul_termF_pred_succ_zero i m hi, termM_def]
  ring

/-- Polynomial recurrence relation for $\widetilde{f_i^m}(x, y)$ when `1 ≤ i`. -/
theorem fTilde_recurrence {i m : ℕ} (hi : 1 ≤ i) :
    MvPolynomial.C ((2 * (i : ℚ) - 1) / (2 * m + 2)) * fTilde (i - 1) (m + 1) =
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C (((i + m + 1 : ℕ) : ℚ) ^ 2 + (i : ℚ) ^ 2)) * fTilde i m -
      2 * fTilde (i + 1) m := by
  have hiZ : 0 ≤ (m : ℤ) + (i : ℤ) := by omega
  have hS := partialS_recurrence (i := (i : ℤ)) (m := m) hiZ
  have hi_sub : (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
  have hi_add : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by omega
  rw [hi_sub, hi_add, ← two_mul_fTilde_eq_partialS_zero,
    ← two_mul_fTilde_eq_partialS_zero, ← two_mul_fTilde_eq_partialS_zero] at hS
  have hcast : (((i : ℤ) + m + 1 : ℤ) : ℚ) = ((i + m + 1 : ℕ) : ℚ) := by
    push_cast; ring
  rw [hcast] at hS
  have h2 :
      (2 : MvPolynomial (Fin 2) ℚ) *
        (MvPolynomial.C ((2 * (i : ℚ) - 1) / (2 * m + 2)) * fTilde (i - 1) (m + 1)) =
      (2 : MvPolynomial (Fin 2) ℚ) *
        ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C (((i + m + 1 : ℕ) : ℚ) ^ 2 + (i : ℚ) ^ 2)) * fTilde i m -
        2 * fTilde (i + 1) m) := by
    linear_combination hS
  have hc : MvPolynomial.C (1 / 2 : ℚ) * (2 : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, ← map_mul]
    norm_num
  have hres := congrArg (MvPolynomial.C (1 / 2 : ℚ) * ·) h2
  rw [← mul_assoc (MvPolynomial.C (1 / 2 : ℚ)) 2,
    ← mul_assoc (MvPolynomial.C (1 / 2 : ℚ)) 2, hc, one_mul, one_mul] at hres
  exact hres

end

end Papers.arxiv_2311_09045
