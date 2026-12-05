module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Sum-free sets in
   $Z_5^n$", arXiv:2301.06750 (v2), https://arxiv.org/abs/2301.06750v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Fourier Analysis on `Z_5^n` and Algebraic Character Bounds

This module formalizes the discrete Fourier-analytic and real-algebraic ingredients for the
proof of the main stability theorem (`Theorem \ref{t:main}`) in Section 2 (`main.tex`,
lines 366–420) of Vsevolod F. Lev, *Sum-free sets in $\Z_5^n$* (`arXiv:2301.06750v2`):

1. **Explicit 5th root of unity and additive character on `ZMod 5` (`zeta5`, `zmod5Char`)**:
   Construction of the primitive 5th root of unity
   $\zeta_5 = \frac{\sqrt{5}-1}{4} + i \frac{\sqrt{10 + 2\sqrt{5}}}{4}$ in `ℂ`, the group
   homomorphism `zmod5Char : ZMod 5 → ℂ`, conjugation symmetry `star_zmod5Char`, injectivity at
   `1` (`zmod5Char_eq_one_iff`), and exact real parts (`zmod5Char_re_zero`, ...,
   `zmod5Char_re_four`).
2. **Discrete Fourier analysis on `Fin n → ZMod 5` (`charFn`, `fourierCoeff`)**:
   Character orthogonality (`sum_charFn`), the principal coefficient (`fourierCoeff_zero`),
   Parseval's identity (`sum_normSq_fourierCoeff`), the sum-free cubic character-sum identity
   (`sum_cubic_fourierCoeff_of_isSumFree`), and existence of a nontrivial frequency $r \ne 0$
   satisfying $\Re(\hat{1}_A(r)) \le -\frac{\alpha^2}{1 - \alpha}$
   (`exists_ne_zero_fourierCoeff_re_le`).
3. **Real algebraic inequality (`real_trig_contradiction`)**:
   Strict inequality
   $-\frac{5\alpha^2}{1-\alpha} < (5\alpha - 0.9)\frac{\sqrt{5}-1}{4} + 0.9(-\frac{\sqrt{5}+1}{4})$
   for every $\alpha \in [0.3, 1)$.

## Main definitions

- `zeta5`, `zmod5Char`: explicit primitive 5th root of unity and additive character on `ZMod 5`.
- `charFn`, `charFn_def`: additive characters on `Fin n → ZMod 5`.
- `fourierCoeff`, `fourierCoeff_def`: normalized Fourier coefficients on `Fin n → ZMod 5`.

## Main results

- `zeta5_pow_five`, `zeta5_pow_four`: 5th-root relations for `zeta5`.
- `zmod5Char_zero`, `zmod5Char_add`, `star_zmod5Char`, `zmod5Char_eq_one_iff`,
  `zmod5Char_re_zero`, `zmod5Char_re_one`, `zmod5Char_re_two`, `zmod5Char_re_three`,
  `zmod5Char_re_four`: algebraic properties and exact real parts of `zmod5Char`.
- `sum_charFn`, `fourierCoeff_zero`, `sum_normSq_fourierCoeff`: character orthogonality and
  Parseval's identity.
- `sum_cubic_fourierCoeff_of_isSumFree`, `exists_ne_zero_fourierCoeff_re_le`: cubic sum-free
  identity and existence of a nontrivial frequency with negative real part.
- `real_trig_contradiction`: strict real algebraic bound for `3 / 10 ≤ α < 1`.

## Source correspondence

Compiled `main.tex` (`arXiv:2301.06750v2`):
- Section 2 (`main.tex`, lines 366–420): Fourier orthogonality, Parseval's identity, cubic sum-free
  Fourier identity, and cosine estimates in the proof of `Theorem \ref{t:main}`.
-/

public section

namespace Papers.arxiv_2301_06750

open Finset
open scoped BigOperators

/-! ### 1. Explicit 5th root of unity and additive character on `ZMod 5` -/

section ZMod5Char

private noncomputable def c1 : ℝ := (Real.sqrt 5 - 1) / 4

private noncomputable def c2 : ℝ := -(Real.sqrt 5 + 1) / 4

private noncomputable def s1 : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5) / 4

private noncomputable def s2 : ℝ := Real.sqrt (10 - 2 * Real.sqrt 5) / 4

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5

private lemma sqrt5_gt_one : 1 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma ten_sub_two_sqrt5_pos : 0 < 10 - 2 * Real.sqrt 5 := by
  linarith [sqrt5_lt_three]

private lemma ten_add_two_sqrt5_nonneg : 0 ≤ 10 + 2 * Real.sqrt 5 := by
  linarith [sqrt5_nonneg]

private lemma s1_sq : s1 ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
  simp only [s1, div_pow, Real.sq_sqrt ten_add_two_sqrt5_nonneg]
  norm_num

private lemma s2_sq : s2 ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
  simp only [s2, div_pow, Real.sq_sqrt (le_of_lt ten_sub_two_sqrt5_pos)]
  norm_num

private lemma c1_sq_add_s1_sq : c1 ^ 2 + s1 ^ 2 = 1 := by
  simp only [c1]
  rw [s1_sq]
  ring_nf
  rw [sqrt5_sq]
  ring

private lemma c2_sq_add_s2_sq : c2 ^ 2 + s2 ^ 2 = 1 := by
  simp only [c2]
  rw [s2_sq]
  ring_nf
  rw [sqrt5_sq]
  ring

private lemma c1_sq_sub_s1_sq : c1 ^ 2 - s1 ^ 2 = c2 := by
  simp only [c1, c2]
  rw [s1_sq]
  ring_nf
  rw [sqrt5_sq]
  ring

private lemma two_mul_c1_mul_s1 : 2 * c1 * s1 = s2 := by
  have hc1_nonneg : 0 ≤ c1 := by
    simp only [c1]
    linarith [sqrt5_gt_one]
  have hs1_nonneg : 0 ≤ s1 := by
    simp only [s1]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hs2_nonneg : 0 ≤ s2 := by
    simp only [s2]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have h2c1s1_nonneg : 0 ≤ 2 * c1 * s1 :=
    mul_nonneg (mul_nonneg (by norm_num) hc1_nonneg) hs1_nonneg
  have hsq : (2 * c1 * s1) ^ 2 = s2 ^ 2 := by
    have hpow3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
        _ = 5 * Real.sqrt 5 := by rw [sqrt5_sq]
    calc (2 * c1 * s1) ^ 2
        = 4 * c1 ^ 2 * s1 ^ 2 := by ring
      _ = 4 * ((Real.sqrt 5 - 1) / 4) ^ 2 * ((10 + 2 * Real.sqrt 5) / 16) := by
          rw [s1_sq]; rfl
      _ = (2 * Real.sqrt 5 ^ 3 + 6 * Real.sqrt 5 ^ 2 - 18 * Real.sqrt 5 + 10) / 64 := by ring
      _ = (10 - 2 * Real.sqrt 5) / 16 := by rw [hpow3, sqrt5_sq]; ring
      _ = s2 ^ 2 := s2_sq.symm
  rw [← Real.sqrt_sq h2c1s1_nonneg, hsq, Real.sqrt_sq hs2_nonneg]

private lemma s2_mul_s1 : s2 * s1 = Real.sqrt 5 / 4 := by
  have hs1_nonneg : 0 ≤ s1 := by
    simp only [s1]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hs2_nonneg : 0 ≤ s2 := by
    simp only [s2]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have h5_nonneg : 0 ≤ Real.sqrt 5 / 4 := div_nonneg sqrt5_nonneg (by norm_num)
  have hsq : (s2 * s1) ^ 2 = (Real.sqrt 5 / 4) ^ 2 := by
    calc (s2 * s1) ^ 2 = s2 ^ 2 * s1 ^ 2 := by ring
      _ = ((10 - 2 * Real.sqrt 5) / 16) * ((10 + 2 * Real.sqrt 5) / 16) := by rw [s2_sq, s1_sq]
      _ = (100 - 4 * Real.sqrt 5 ^ 2) / 256 := by ring
      _ = 5 / 16 := by rw [sqrt5_sq]; norm_num
      _ = Real.sqrt 5 ^ 2 / 16 := by rw [sqrt5_sq]
      _ = (Real.sqrt 5 / 4) ^ 2 := by ring
  rw [← Real.sqrt_sq (mul_nonneg hs2_nonneg hs1_nonneg), hsq, Real.sqrt_sq h5_nonneg]

private lemma c2_mul_c1_sub_s2_mul_s1 : c2 * c1 - s2 * s1 = c2 := by
  rw [s2_mul_s1]
  simp only [c1, c2]
  ring_nf
  rw [sqrt5_sq]
  ring

private lemma c2_mul_s1_add_s2_mul_c1 : c2 * s1 + s2 * c1 = -s2 := by
  have h1 : c2 + 2 * c1 ^ 2 = -(2 * c1) := by
    simp only [c1, c2]
    ring_nf
    rw [sqrt5_sq]
    ring
  calc c2 * s1 + s2 * c1
      = c2 * s1 + (2 * c1 * s1) * c1 := by rw [two_mul_c1_mul_s1]
    _ = (c2 + 2 * c1 ^ 2) * s1 := by ring
    _ = -(2 * c1 * s1) := by rw [h1]; ring
    _ = -s2 := by rw [two_mul_c1_mul_s1]

/-- The primitive 5th root of unity `exp (2 * π * I / 5)` defined algebraically in `ℂ`. -/
noncomputable def zeta5 : ℂ := ⟨c1, s1⟩

private lemma zeta5_sq : zeta5 ^ 2 = ⟨c2, s2⟩ := by
  rw [sq, zeta5, Complex.mk_mul_mk]
  refine Complex.ext ?_ ?_
  · simp only
    rw [← sq, ← sq]
    exact c1_sq_sub_s1_sq
  · simp only
    have hmul : c1 * s1 + s1 * c1 = 2 * c1 * s1 := by ring
    rw [hmul, two_mul_c1_mul_s1]

private lemma zeta5_cube : zeta5 ^ 3 = ⟨c2, -s2⟩ := by
  rw [pow_succ, zeta5_sq, zeta5, Complex.mk_mul_mk]
  exact Complex.ext c2_mul_c1_sub_s2_mul_s1 c2_mul_s1_add_s2_mul_c1

/-- `zeta5` satisfies `zeta5 ^ 5 = 1`. -/
theorem zeta5_pow_five : zeta5 ^ 5 = 1 := by
  have h5 : zeta5 ^ 5 = zeta5 ^ 3 * zeta5 ^ 2 := by ring
  rw [h5, zeta5_cube, zeta5_sq, Complex.mk_mul_mk]
  refine Complex.ext ?_ ?_
  · simp only [Complex.one_re, neg_mul, sub_neg_eq_add, ← sq]
    exact c2_sq_add_s2_sq
  · simp only [Complex.one_im]
    ring

private lemma zeta5_mul_star : zeta5 * star zeta5 = 1 := by
  change zeta5 * starRingEnd ℂ zeta5 = 1
  rw [Complex.mul_conj]
  refine Complex.ext ?_ ?_
  · simp only [Complex.ofReal_re, Complex.one_re, zeta5, Complex.normSq_mk, ← sq]
    exact c1_sq_add_s1_sq
  · simp

private lemma zeta5_ne_zero : zeta5 ≠ 0 := by
  intro h0
  have h1 := zeta5_pow_five
  rw [h0, zero_pow (by norm_num)] at h1
  exact zero_ne_one h1

/-- `zeta5 ^ 4 = star zeta5`. -/
theorem zeta5_pow_four : zeta5 ^ 4 = star zeta5 := by
  have h1 : zeta5 * zeta5 ^ 4 = 1 := by
    calc zeta5 * zeta5 ^ 4 = zeta5 ^ 5 := by ring
      _ = 1 := zeta5_pow_five
  exact mul_left_cancel₀ zeta5_ne_zero (h1.trans zeta5_mul_star.symm)

/-- The canonical additive character `ZMod 5 → ℂ` sending `j` to `zeta5 ^ j.val`. -/
noncomputable def zmod5Char (j : ZMod 5) : ℂ := zeta5 ^ j.val

/-- Definitional unfolding of `zmod5Char`. -/
theorem zmod5Char_def (j : ZMod 5) : zmod5Char j = zeta5 ^ j.val := by
  unfold zmod5Char
  rfl

/-- `zmod5Char` sends `0` to `1`. -/
theorem zmod5Char_zero : zmod5Char 0 = 1 := by
  simp [zmod5Char]

/-- `zmod5Char` turns addition in `ZMod 5` into multiplication in `ℂ`. -/
theorem zmod5Char_add (i j : ZMod 5) : zmod5Char (i + j) = zmod5Char i * zmod5Char j := by
  simp only [zmod5Char, ZMod.val_add]
  have hpow : zeta5 ^ (i.val + j.val) = zeta5 ^ ((i.val + j.val) % 5) := by
    conv_lhs => rw [← Nat.div_add_mod (i.val + j.val) 5]
    rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
  rw [← hpow, pow_add]

/-- Complex conjugation of `zmod5Char j` negates the argument in `ZMod 5`. -/
theorem star_zmod5Char (j : ZMod 5) : star (zmod5Char j) = zmod5Char (-j) := by
  have hmul_star : zmod5Char j * star (zmod5Char j) = 1 := by
    simp only [zmod5Char, star_pow]
    rw [← mul_pow, zeta5_mul_star, one_pow]
  have hne : zmod5Char j ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul_star
    exact zero_ne_one hmul_star
  have hmul_neg : zmod5Char j * zmod5Char (-j) = 1 := by
    rw [← zmod5Char_add, add_neg_cancel, zmod5Char_zero]
  exact mul_left_cancel₀ hne (hmul_star.trans hmul_neg.symm)

/-- Exact real part `(zmod5Char 0).re = 1`. -/
theorem zmod5Char_re_zero : (zmod5Char 0).re = 1 := by
  rw [zmod5Char_zero, Complex.one_re]

/-- Exact real part `(zmod5Char 1).re = (Real.sqrt 5 - 1) / 4`. -/
theorem zmod5Char_re_one : (zmod5Char 1).re = (Real.sqrt 5 - 1) / 4 := by
  have hval : (1 : ZMod 5).val = 1 := rfl
  rw [zmod5Char_def, hval, pow_one, zeta5]
  rfl

/-- Exact real part `(zmod5Char 2).re = -(Real.sqrt 5 + 1) / 4`. -/
theorem zmod5Char_re_two : (zmod5Char 2).re = -(Real.sqrt 5 + 1) / 4 := by
  have hval : (2 : ZMod 5).val = 2 := rfl
  rw [zmod5Char_def, hval, zeta5_sq]
  rfl

/-- Exact real part `(zmod5Char 3).re = -(Real.sqrt 5 + 1) / 4`. -/
theorem zmod5Char_re_three : (zmod5Char 3).re = -(Real.sqrt 5 + 1) / 4 := by
  have hval : (3 : ZMod 5).val = 3 := rfl
  rw [zmod5Char_def, hval, zeta5_cube]
  rfl

/-- Exact real part `(zmod5Char 4).re = (Real.sqrt 5 - 1) / 4`. -/
theorem zmod5Char_re_four : (zmod5Char 4).re = (Real.sqrt 5 - 1) / 4 := by
  have hval : (4 : ZMod 5).val = 4 := rfl
  rw [zmod5Char_def, hval, zeta5_pow_four, Complex.star_def, Complex.conj_re, zeta5]
  rfl

/-- `zmod5Char j = 1` if and only if `j = 0`. -/
theorem zmod5Char_eq_one_iff (j : ZMod 5) : zmod5Char j = 1 ↔ j = 0 := by
  constructor
  · intro h
    fin_cases j
    · rfl
    · have hre : (zmod5Char 1).re = 1 := congrArg Complex.re h
      rw [zmod5Char_re_one] at hre
      linarith [sqrt5_lt_three]
    · have hre : (zmod5Char 2).re = 1 := congrArg Complex.re h
      rw [zmod5Char_re_two] at hre
      linarith [sqrt5_nonneg]
    · have hre : (zmod5Char 3).re = 1 := congrArg Complex.re h
      rw [zmod5Char_re_three] at hre
      linarith [sqrt5_nonneg]
    · have hre : (zmod5Char 4).re = 1 := congrArg Complex.re h
      rw [zmod5Char_re_four] at hre
      linarith [sqrt5_lt_three]
  · rintro rfl
    exact zmod5Char_zero

end ZMod5Char

/-! ### 2. Additive characters and normalized Fourier coefficients on `Fin n → ZMod 5` -/

section Fourier

/-- The additive character on `Fin n → ZMod 5` indexed by frequency `r : Fin n → ZMod 5`,
sending `x` to `zmod5Char (∑ i, r i * x i)`. -/
noncomputable def charFn {n : ℕ} (r x : Fin n → ZMod 5) : ℂ :=
  zmod5Char (∑ i : Fin n, r i * x i)

/-- Definitional unfolding of `charFn`. -/
theorem charFn_def {n : ℕ} (r x : Fin n → ZMod 5) :
    charFn r x = zmod5Char (∑ i : Fin n, r i * x i) := by
  unfold charFn
  rfl

/-- The normalized Fourier coefficient `5⁻ⁿ ∑ a ∈ A, charFn r a` of a finite subset
`A ⊆ Fin n → ZMod 5`. -/
noncomputable def fourierCoeff {n : ℕ} (A : Finset (Fin n → ZMod 5))
    (r : Fin n → ZMod 5) : ℂ :=
  ((5 : ℂ) ^ n)⁻¹ * ∑ a ∈ A, charFn r a

/-- Definitional unfolding of `fourierCoeff`. -/
theorem fourierCoeff_def {n : ℕ} (A : Finset (Fin n → ZMod 5)) (r : Fin n → ZMod 5) :
    fourierCoeff A r = ((5 : ℂ) ^ n)⁻¹ * ∑ a ∈ A, charFn r a := by
  unfold fourierCoeff
  rfl

private lemma charFn_zero_left {n : ℕ} (x : Fin n → ZMod 5) : charFn 0 x = 1 := by
  simp [charFn, zmod5Char_zero]

private lemma charFn_zero_right {n : ℕ} (r : Fin n → ZMod 5) : charFn r 0 = 1 := by
  simp [charFn, zmod5Char_zero]

private lemma charFn_add_left {n : ℕ} (r₁ r₂ x : Fin n → ZMod 5) :
    charFn (r₁ + r₂) x = charFn r₁ x * charFn r₂ x := by
  have hsum : ∑ i : Fin n, (r₁ + r₂) i * x i =
      (∑ i : Fin n, r₁ i * x i) + (∑ i : Fin n, r₂ i * x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [add_mul]
  dsimp only [charFn]
  rw [hsum, zmod5Char_add]

private lemma charFn_add_right {n : ℕ} (r x y : Fin n → ZMod 5) :
    charFn r (x + y) = charFn r x * charFn r y := by
  have hsum : ∑ i : Fin n, r i * (x + y) i =
      (∑ i : Fin n, r i * x i) + (∑ i : Fin n, r i * y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_add]
  dsimp only [charFn]
  rw [hsum, zmod5Char_add]

private lemma charFn_neg_right {n : ℕ} (r x : Fin n → ZMod 5) :
    charFn r (-x) = star (charFn r x) := by
  have hsum : ∑ i : Fin n, r i * (-x) i = -(∑ i : Fin n, r i * x i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  dsimp only [charFn]
  rw [hsum, star_zmod5Char]

/-- Character orthogonality on `Fin n → ZMod 5`. -/
theorem sum_charFn {n : ℕ} (x : Fin n → ZMod 5) :
    ∑ r : Fin n → ZMod 5, charFn r x = if x = 0 then (5 ^ n : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [charFn_zero_right]
  · have hex : ∃ i : Fin n, x i ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨i₀, hi₀⟩ := hex
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let r₀ : Fin n → ZMod 5 := Pi.single i₀ (x i₀)⁻¹
    have hdot : ∑ i : Fin n, r₀ i * x i = 1 := by
      have hsingle : ∀ i : Fin n, r₀ i * x i = if i = i₀ then 1 else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp [r₀, inv_mul_cancel₀ hi₀]
        · simp [r₀, hi]
      simp [hsingle]
    have hne1 : charFn r₀ x ≠ 1 := by
      dsimp only [charFn]
      rw [hdot, ne_eq, zmod5Char_eq_one_iff]
      decide
    set S : ℂ := ∑ r : Fin n → ZMod 5, charFn r x
    have hshift : charFn r₀ x * S = S := by
      calc charFn r₀ x * S
          = ∑ r : Fin n → ZMod 5, charFn r₀ x * charFn r x := Finset.mul_sum _ _ _
        _ = ∑ r : Fin n → ZMod 5, charFn (r₀ + r) x :=
          Finset.sum_congr rfl fun r _ ↦ (charFn_add_left r₀ r x).symm
        _ = S := Equiv.sum_comp (Equiv.addLeft r₀) (fun r ↦ charFn r x)
    have hzero : (charFn r₀ x - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)

/-- Value of the normalized Fourier coefficient at frequency `0`. -/
theorem fourierCoeff_zero {n : ℕ} (A : Finset (Fin n → ZMod 5)) :
    fourierCoeff A 0 = ((5 : ℂ) ^ n)⁻¹ * (#A : ℂ) := by
  simp [fourierCoeff, charFn_zero_left]

/-- Parseval's identity for the normalized Fourier coefficients of `A ⊆ Fin n → ZMod 5`. -/
theorem sum_normSq_fourierCoeff {n : ℕ} (A : Finset (Fin n → ZMod 5)) :
    ∑ r : Fin n → ZMod 5, ‖fourierCoeff A r‖ ^ 2 = (#A : ℝ) / (5 ^ n : ℝ) := by
  have h5ne : ((5 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hcomplex : ∑ r : Fin n → ZMod 5, fourierCoeff A r * star (fourierCoeff A r) =
      ((5 : ℂ) ^ n)⁻¹ * (#A : ℂ) := by
    have hterm : ∀ r : Fin n → ZMod 5,
        fourierCoeff A r * star (fourierCoeff A r) =
          (((5 : ℂ) ^ n)⁻¹) ^ 2 *
            ∑ a ∈ A, ∑ b ∈ A, charFn r (a - b) := by
      intro r
      have hstar : star (fourierCoeff A r) = ((5 : ℂ) ^ n)⁻¹ * ∑ b ∈ A, charFn r (-b) := by
        dsimp only [fourierCoeff]
        change starRingEnd ℂ (((5 : ℂ) ^ n)⁻¹ * ∑ b ∈ A, charFn r b) = _
        rw [map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
        simp only [← Complex.star_def, ← charFn_neg_right]
      rw [hstar]
      dsimp only [fourierCoeff]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sub_eq_add_neg, charFn_add_right]
      ring
    calc ∑ r : Fin n → ZMod 5, fourierCoeff A r * star (fourierCoeff A r)
        = ∑ r : Fin n → ZMod 5, (((5 : ℂ) ^ n)⁻¹) ^ 2 *
            ∑ a ∈ A, ∑ b ∈ A, charFn r (a - b) := Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = (((5 : ℂ) ^ n)⁻¹) ^ 2 *
            ∑ a ∈ A, ∑ b ∈ A, ∑ r : Fin n → ZMod 5, charFn r (a - b) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = (((5 : ℂ) ^ n)⁻¹) ^ 2 *
            ∑ a ∈ A, ∑ b ∈ A, (if a - b = 0 then (5 ^ n : ℂ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          exact sum_charFn (a - b)
      _ = (((5 : ℂ) ^ n)⁻¹) ^ 2 * ((#A : ℂ) * (5 ^ n : ℂ)) := by
          congr 1
          have hinner : ∀ a ∈ A,
              ∑ b ∈ A, (if a - b = 0 then (5 ^ n : ℂ) else 0) = (5 ^ n : ℂ) := by
            intro a ha
            have hcond : ∀ b ∈ A,
                (if a - b = 0 then (5 ^ n : ℂ) else 0) = if b = a then (5 ^ n : ℂ) else 0 := by
              intro b _
              by_cases hba : b = a
              · subst hba; simp
              · have hab : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
                simp [hba, hab]
            rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq' A a]
            simp [ha]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      _ = ((5 : ℂ) ^ n)⁻¹ * (#A : ℂ) := by
          field_simp [h5ne]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.re_sum] at hre
  have hnorm_re : ∀ r : Fin n → ZMod 5,
      (fourierCoeff A r * star (fourierCoeff A r)).re = ‖fourierCoeff A r‖ ^ 2 := by
    intro r
    change (fourierCoeff A r * starRingEnd ℂ (fourierCoeff A r)).re = ‖fourierCoeff A r‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [hnorm_re] at hre
  have hrhs : (((5 : ℂ) ^ n)⁻¹ * (#A : ℂ)).re = (#A : ℝ) / (5 ^ n : ℝ) := by
    have hcast : ((5 : ℂ) ^ n)⁻¹ * (#A : ℂ) = ↑((#A : ℝ) / (5 ^ n : ℝ)) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
  rw [hre, hrhs]

/-- For a sum-free set `A ⊆ Fin n → ZMod 5`, the cubic Fourier sum
`∑ r, fourierCoeff A r * star (fourierCoeff A r) * fourierCoeff A r` vanishes identically. -/
theorem sum_cubic_fourierCoeff_of_isSumFree {n : ℕ}
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5))) :
    ∑ r : Fin n → ZMod 5,
      fourierCoeff A r * star (fourierCoeff A r) * fourierCoeff A r = 0 := by
  have hterm : ∀ r : Fin n → ZMod 5,
      fourierCoeff A r * star (fourierCoeff A r) * fourierCoeff A r =
        (((5 : ℂ) ^ n)⁻¹) ^ 3 *
          ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, charFn r (a - b + c) := by
    intro r
    have hstar : star (fourierCoeff A r) = ((5 : ℂ) ^ n)⁻¹ * ∑ b ∈ A, charFn r (-b) := by
      dsimp only [fourierCoeff]
      change starRingEnd ℂ (((5 : ℂ) ^ n)⁻¹ * ∑ b ∈ A, charFn r b) = _
      rw [map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
      simp only [← Complex.star_def, ← charFn_neg_right]
    rw [hstar]
    dsimp only [fourierCoeff]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sub_eq_add_neg, add_assoc, charFn_add_right, charFn_add_right]
    ring
  calc ∑ r : Fin n → ZMod 5,
        fourierCoeff A r * star (fourierCoeff A r) * fourierCoeff A r
      = ∑ r : Fin n → ZMod 5, (((5 : ℂ) ^ n)⁻¹) ^ 3 *
          ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, charFn r (a - b + c) :=
        Finset.sum_congr rfl fun r _ ↦ hterm r
    _ = (((5 : ℂ) ^ n)⁻¹) ^ 3 *
          ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ r : Fin n → ZMod 5, charFn r (a - b + c) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = (((5 : ℂ) ^ n)⁻¹) ^ 3 *
          ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, (0 : ℂ) := by
        congr 1
        refine Finset.sum_congr rfl fun a ha ↦
          Finset.sum_congr rfl fun b hb ↦
          Finset.sum_congr rfl fun c hc ↦ ?_
        rw [sum_charFn]
        have hne0 : a - b + c ≠ 0 := by
          intro h0
          have hsum_eq : a + c = b := by
            have h1 : a - b + c + b = 0 + b := congrArg (· + b) h0
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
          exact hA ha hc (hsum_eq ▸ hb)
        simp [hne0]
    _ = 0 := by simp

/-- Existence of a non-principal frequency `r ≠ 0` such that
`(fourierCoeff A r).re ≤ -α ^ 2 / (1 - α)`, where `α = #A / 5 ^ n`. -/
theorem exists_ne_zero_fourierCoeff_re_le {n : ℕ}
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hA_pos : 0 < #A) (hA_lt : #A < 5 ^ n) :
    ∃ r : Fin n → ZMod 5, r ≠ 0 ∧
      let α : ℝ := (#A : ℝ) / (5 ^ n : ℝ)
      (fourierCoeff A r).re ≤ -α ^ 2 / (1 - α) := by
  let α : ℝ := (#A : ℝ) / (5 ^ n : ℝ)
  have h5pos : (0 : ℝ) < (5 ^ n : ℝ) := pow_pos (by norm_num) n
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA_pos) h5pos
  have hα_lt1 : α < 1 := by
    rw [div_lt_one h5pos]
    exact_mod_cast hA_lt
  have h0_eq : fourierCoeff A 0 = (α : ℂ) := by
    rw [fourierCoeff_zero]
    push_cast [α]
    ring
  have h0_re : (fourierCoeff A 0).re = α := by rw [h0_eq, Complex.ofReal_re]
  have h0_normSq : ‖fourierCoeff A 0‖ ^ 2 = α ^ 2 := by
    rw [h0_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let U : Finset (Fin n → ZMod 5) := Finset.univ.erase 0
  have hparseval_U : ∑ r ∈ U, ‖fourierCoeff A r‖ ^ 2 = α * (1 - α) := by
    have hp := sum_normSq_fourierCoeff A
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → ZMod 5)),
      h0_normSq] at hp
    change α ^ 2 + ∑ r ∈ U, ‖fourierCoeff A r‖ ^ 2 = α at hp
    linarith
  have hcubic_re : ∑ r ∈ U, ‖fourierCoeff A r‖ ^ 2 * (fourierCoeff A r).re = -α ^ 3 := by
    have hc := congrArg Complex.re (sum_cubic_fourierCoeff_of_isSumFree hA)
    rw [Complex.re_sum, Complex.zero_re] at hc
    have hterm_re : ∀ r : Fin n → ZMod 5,
        (fourierCoeff A r * star (fourierCoeff A r) * fourierCoeff A r).re =
          ‖fourierCoeff A r‖ ^ 2 * (fourierCoeff A r).re := by
      intro r
      change (fourierCoeff A r * starRingEnd ℂ (fourierCoeff A r) * fourierCoeff A r).re =
        ‖fourierCoeff A r‖ ^ 2 * (fourierCoeff A r).re
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
    simp only [hterm_re] at hc
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → ZMod 5)),
      h0_normSq, h0_re] at hc
    change α ^ 2 * α + ∑ r ∈ U, ‖fourierCoeff A r‖ ^ 2 * (fourierCoeff A r).re = 0 at hc
    linarith
  have hcomb : ∑ r ∈ U, ‖fourierCoeff A r‖ ^ 2 *
      ((1 - α) * (fourierCoeff A r).re + α ^ 2) = 0 := by
    have hdist : ∀ r ∈ U,
        ‖fourierCoeff A r‖ ^ 2 * ((1 - α) * (fourierCoeff A r).re + α ^ 2) =
          (1 - α) * (‖fourierCoeff A r‖ ^ 2 * (fourierCoeff A r).re) +
            α ^ 2 * ‖fourierCoeff A r‖ ^ 2 := fun r _ ↦ by ring
    rw [Finset.sum_congr rfl hdist, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hcubic_re, hparseval_U]
    ring
  by_contra hall
  push Not at hall
  have hpos_sum : 0 < ∑ r ∈ U, ‖fourierCoeff A r‖ ^ 2 *
      ((1 - α) * (fourierCoeff A r).re + α ^ 2) := by
    have hnonneg : ∀ r ∈ U,
        0 ≤ ‖fourierCoeff A r‖ ^ 2 * ((1 - α) * (fourierCoeff A r).re + α ^ 2) := by
      intro r hr
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hgt : -α ^ 2 / (1 - α) < (fourierCoeff A r).re := not_le.mp (hall r hr0)
      have hlin : 0 < (1 - α) * (fourierCoeff A r).re + α ^ 2 := by
        have h1 : -α ^ 2 < (1 - α) * (fourierCoeff A r).re := by
          have := (div_lt_iff₀ (by linarith : 0 < 1 - α)).mp hgt
          linarith
        linarith
      exact mul_nonneg (sq_nonneg _) (le_of_lt hlin)
    have hex_pos : ∃ r ∈ U, 0 < ‖fourierCoeff A r‖ ^ 2 := by
      by_contra hno
      push Not at hno
      have h0sum : ∑ r ∈ U, ‖fourierCoeff A r‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun r hr ↦ le_antisymm (hno r hr) (sq_nonneg _)
      rw [hparseval_U] at h0sum
      have hpos_prod : 0 < α * (1 - α) := mul_pos hα_pos (sub_pos.mpr hα_lt1)
      linarith
    obtain ⟨r₁, hr₁U, hr₁_pos⟩ := hex_pos
    have hr₁0 : r₁ ≠ 0 := (Finset.mem_erase.mp hr₁U).1
    have hgt₁ : -α ^ 2 / (1 - α) < (fourierCoeff A r₁).re := not_le.mp (hall r₁ hr₁0)
    have hlin₁ : 0 < (1 - α) * (fourierCoeff A r₁).re + α ^ 2 := by
      have h1 : -α ^ 2 < (1 - α) * (fourierCoeff A r₁).re := by
        have := (div_lt_iff₀ (by linarith : 0 < 1 - α)).mp hgt₁
        linarith
      linarith
    exact Finset.sum_pos' hnonneg ⟨r₁, hr₁U, mul_pos hr₁_pos hlin₁⟩
  linarith

end Fourier

/-! ### 3. Real algebraic bound for `3 / 10 ≤ α < 1` -/

section RealTrigBound

/-- Strict algebraic inequality for `3 / 10 ≤ α < 1`:
`-5 * α ^ 2 / (1 - α) < (5 * α - 9 / 10) * ((√5 - 1) / 4) + (9 / 10) * (-(√5 + 1) / 4)`. -/
theorem real_trig_contradiction {α : ℝ} (hα_ge : 3 / 10 ≤ α) (hα_lt : α < 1) :
    -5 * α ^ 2 / (1 - α) <
      (5 * α - 9 / 10) * ((Real.sqrt 5 - 1) / 4) +
        (9 / 10) * (-(Real.sqrt 5 + 1) / 4) := by
  rw [div_lt_iff₀ (by linarith : 0 < 1 - α)]
  set s : ℝ := Real.sqrt 5
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg 5
  have hs_lt : s < 25 / 7 := by
    rw [show s = Real.sqrt 5 from rfl, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdiff :
      ((5 * α - 9 / 10) * ((s - 1) / 4) + (9 / 10) * (-(s + 1) / 4)) * (1 - α) - (-5 * α ^ 2) =
        ((25 - 5 * s) * (α - 3 / 10) ^ 2 + (10 + 19 / 5 * s) * (α - 3 / 10) +
          (3 / 4 - 21 / 100 * s)) / 4 := by
    ring
  have hpos1 : 0 ≤ (25 - 5 * s) * (α - 3 / 10) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hpos2 : 0 ≤ (10 + 19 / 5 * s) * (α - 3 / 10) :=
    mul_nonneg (by linarith) (by linarith)
  have hpos3 : 0 < 3 / 4 - 21 / 100 * s := by linarith
  linarith

end RealTrigBound

end Papers.arxiv_2301_06750
