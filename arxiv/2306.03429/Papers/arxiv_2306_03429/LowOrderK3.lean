module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2306_03429.BoundaryClassification

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Low-Order Alternating Gibbs Measures for `k = 3` and Root-Multiplicity Claims

This module formalizes the `n = 2` diagonal root-multiplicity claim at `λ = 2^k` and the
complete `k = 3`, `m + r = 1` classification (`(m, r) = (1, 0)` and `(0, 1)`) from Section 2 and
Section 2.1 of `arXiv:2306.03429v1` (`HC-2-AGM.tex`, lines 337 and 363–434), including
Statement 2 and Theorem 3 together with the exact resolution of the `λ = 8` errata.

## Main declarations

* `Papers.arxiv_2306_03429.altSol_eq_of_eq_of_add_eq_sub_two_two_pow`: when `m = r` and
  `m + r = k - 2`, no non-diagonal solution exists at `lam = 2 ^ k` (where `lam * tiSol k lam = 1`).
* `Papers.arxiv_2306_03429.altSol_three_one_zero_eight`,
  `Papers.arxiv_2306_03429.not_lines337_three_one_zero`: counterexample refuting line 337 for
  `m ≠ r` (`k = 3, m = 1, r = 0, lam = 8`).
* `Papers.arxiv_2306_03429.cubic310`, `Papers.arxiv_2306_03429.cubic310_depressed`,
  `Papers.arxiv_2306_03429.cardanoDisc310`, `Papers.arxiv_2306_03429.vieta_cubic310`,
  `Papers.arxiv_2306_03429.vieta_cubic310_two_pos`: faithful cubic polynomial reduction,
  depressed cubic shift, Cardano discriminant, and Vieta sign analysis for `(3, 1, 0)`.
* `Papers.arxiv_2306_03429.altCritLambda_three_one`,
  `Papers.arxiv_2306_03429.altSol_three_one_zero_crit`,
  `Papers.arxiv_2306_03429.altSol_three_zero_one_crit`: critical activity `27 / 4` and exact
  critical alternating solutions.
* `Papers.arxiv_2306_03429.statement2_lt`, `Papers.arxiv_2306_03429.statement2_eq`,
  `Papers.arxiv_2306_03429.statement2_gt_ne`,
  `Papers.arxiv_2306_03429.statement2_eight_erratum`: Statement 2 for `k = 3`, `(1, 0)/(0, 1)`.
* `Papers.arxiv_2306_03429.theorem3_lt`, `Papers.arxiv_2306_03429.theorem3_eq`,
  `Papers.arxiv_2306_03429.theorem3_gt_ne`,
  `Papers.arxiv_2306_03429.theorem3_eight_erratum`: Theorem 3 for `k = 3`, `(1, 0)/(0, 1)`.

## Source correspondence

Formalizes `HC-2-AGM.tex` lines 337 and 363–434 (equations `\label{e11}`,
Statement 2, Remark 4, and Theorem 3).

## Formalization Notes

1. Line 337 asserts that when `m + r = k - 2` (`n = 2`) and `λ x̃ = 1` (i.e., `λ = 2 ^ k`), there is
   no non-TI AGM. This holds in the symmetric case `m = r`
   (`altSol_eq_of_eq_of_add_eq_sub_two_two_pow`), but fails when `m ≠ r`: at `k = 3, m = 1, r = 0,
   λ = 8`, `8 * tiSol 3 8 = 1` while `((√5 - 2) / 8, (√5 + 2) / 8)` solves `AltSol 3 1 0 8`
   (`not_lines337_three_one_zero`).
2. Consequently, at `λ = 8 > 27 / 4`, the `u = 1` root of `(1 + u)^3 / u = 8` yields the diagonal
   TI pair `(1 / 8, 1 / 8) = (tiSol 3 8, tiSol 3 8)`, so Statement 2 and Theorem 3 have `2` rather
   than `3` distinct solutions/AGMs at `λ = 8` (`statement2_eight_erratum`,
   `theorem3_eight_erratum`), while `3` distinct solutions/AGMs occur for all `λ > 27 / 4` with
   `λ ≠ 8` (`statement2_gt_ne`, `theorem3_gt_ne`).
3. In the cubic/Cardano/Vieta discussion (lines 396–410): expanding `(1 + λ x)³ - λ² x` gives
   linear term `λ (3 - λ) x` (`cubic310_expand`), Cardano discriminant
   `D = (1 / 4 - λ / 27) / λ⁴` (`cardanoDisc310_eq_depressed`, vanishing at `λ = 27 / 4` rather
   than `(1 / 4 - 1 / (27 λ)) / λ⁴`, `printed_disc310_crit_ne_zero`), and Vieta product
   `x₁ x₂ x₃ = -1 / λ³` (`vieta_cubic310`).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2306_03429

/-! ### Section 1: Symmetric `n = 2` Multiplicity at `λ = 2^k` and Line 337 Counterexample -/

/-- In the symmetric `n = 2` boundary case (`m = r` and `m + r = k - 2`) at `lam = 2 ^ k`
(where `lam * tiSol k lam = 1`), every solution of `AltSol k m m (2 ^ k)` is diagonal. -/
theorem altSol_eq_of_eq_of_add_eq_sub_two_two_pow {k m : ℕ} (hk : 2 ≤ k) (hm : m + m = k - 2)
    {x y : ℝ} (h : AltSol k m m (2 ^ k) x y) :
    x = y := by
  by_contra hne
  have hlam : (0 : ℝ) < 2 ^ k := by positivity
  have hm_le : m ≤ k := by omega
  have hmm_le : m + m ≤ k := by omega
  have hrat := altSol_ratio_le hm_le hm_le hmm_le hlam h
  rw [show k - m - m = 2 by omega] at hrat
  have hsub := sub_mul_altRatioPoly 2 (2 ^ k) x y
  rw [altRatioPoly_two, sub_eq_zero.mpr hrat] at hsub
  have hmul_one : ((2 : ℝ) ^ k) ^ 2 * x * y = 1 := by
    have h0 := (mul_eq_zero.mp hsub.symm).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    linarith
  set u : ℝ := (2 : ℝ) ^ k * x
  have hu_pos : 0 < u := mul_pos hlam h.1
  have huv : u * ((2 : ℝ) ^ k * y) = 1 := by
    dsimp [u]
    linarith
  have hly : (2 : ℝ) ^ k * y = u⁻¹ := eq_inv_of_mul_eq_one_right huv
  have hax : 0 < 1 + (2 : ℝ) ^ k * x := by linarith
  have hay : 0 < 1 + (2 : ℝ) ^ k * y := by linarith [mul_pos hlam h.2.1]
  have hpow_eq : (1 + u) ^ k = (2 : ℝ) ^ k * u ^ (m + 1) := by
    have hx_eq := h.2.2.1
    have hmul : x * (1 + (2 : ℝ) ^ k * x) ^ m * (1 + (2 : ℝ) ^ k * y) ^ (k - m) = 1 := by
      calc
        x * (1 + (2 : ℝ) ^ k * x) ^ m * (1 + (2 : ℝ) ^ k * y) ^ (k - m)
            = ((1 + (2 : ℝ) ^ k * x)⁻¹ ^ m * (1 + (2 : ℝ) ^ k * y)⁻¹ ^ (k - m)) *
                (1 + (2 : ℝ) ^ k * x) ^ m * (1 + (2 : ℝ) ^ k * y) ^ (k - m) := by
              nth_rw 1 [hx_eq]
        _ = ((1 + (2 : ℝ) ^ k * x)⁻¹ ^ m * (1 + (2 : ℝ) ^ k * x) ^ m) *
              ((1 + (2 : ℝ) ^ k * y)⁻¹ ^ (k - m) * (1 + (2 : ℝ) ^ k * y) ^ (k - m)) := by ring
        _ = 1 := by
              rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hax.ne'),
                inv_pow, inv_mul_cancel₀ (pow_ne_zero (k - m) hay.ne'), mul_one]
    have h1y : 1 + (2 : ℝ) ^ k * y = (1 + u) / u := by
      rw [hly]
      field_simp [hu_pos.ne']
      ring
    have hx_u : x = u / (2 : ℝ) ^ k := by
      dsimp [u]
      field_simp [hlam.ne']
    have hkm : (k - m : ℕ) = m + 2 := by omega
    rw [hkm, h1y, show 1 + (2 : ℝ) ^ k * x = 1 + u from rfl, hx_u] at hmul
    have hpow_split : (1 + u) ^ k = (1 + u) ^ m * (1 + u) ^ (m + 2) := by
      rw [← pow_add, show m + (m + 2) = k by omega]
    have hsimp : u / (2 : ℝ) ^ k * (1 + u) ^ m * ((1 + u) / u) ^ (m + 2) =
        (1 + u) ^ k / ((2 : ℝ) ^ k * u ^ (m + 1)) := by
      rw [div_pow, hpow_split]
      field_simp [hlam.ne', hu_pos.ne']
      ring
    rw [hsimp, div_eq_one_iff_eq (by positivity)] at hmul
    exact hmul
  have hk_mul : k = 2 * (m + 1) := by omega
  have hpow2 : ((1 + u) ^ 2) ^ (m + 1) = (4 * u) ^ (m + 1) := by
    calc
      ((1 + u) ^ 2) ^ (m + 1) = (1 + u) ^ (2 * (m + 1)) := by rw [← pow_mul]
      _ = (1 + u) ^ k := by rw [← hk_mul]
      _ = (2 : ℝ) ^ (2 * (m + 1)) * u ^ (m + 1) := by rw [hpow_eq, hk_mul]
      _ = ((2 : ℝ) ^ 2) ^ (m + 1) * u ^ (m + 1) := by rw [pow_mul]
      _ = (4 * u) ^ (m + 1) := by norm_num [← mul_pow]
  have hsq : (1 + u) ^ 2 = 4 * u :=
    (pow_left_inj₀ (by positivity) (by positivity) (Nat.succ_ne_zero m)).mp hpow2
  have hu1 : u = 1 := by nlinarith
  have hx_eq_y : x = y := by
    have h1 : (2 : ℝ) ^ k * x = 1 := hu1
    have h2 : (2 : ℝ) ^ k * y = 1 := by rw [hly, hu1, inv_one]
    exact mul_left_cancel₀ hlam.ne' (h1.trans h2.symm)
  exact hne hx_eq_y

/-- At `lam = 2 ^ k`, the unique translation-invariant solution satisfies `lam * tiSol k lam = 1`.
-/
theorem two_pow_mul_tiSol_two_pow (k : ℕ) :
    (2 : ℝ) ^ k * tiSol k (2 ^ k) = 1 := by
  rw [tiSol_two_pow, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- Explicit non-diagonal solution of `AltSol 3 1 0 8`: `((√5 - 2) / 8, (√5 + 2) / 8)`. -/
theorem altSol_three_one_zero_eight :
    AltSol 3 1 0 8 ((Real.sqrt 5 - 2) / 8) ((Real.sqrt 5 + 2) / 8) := by
  rw [altSol_iff]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hxpos : 0 < (Real.sqrt 5 - 2) / 8 := by linarith
  have hypos : 0 < (Real.sqrt 5 + 2) / 8 := by linarith
  have hax : 1 + 8 * ((Real.sqrt 5 - 2) / 8) = Real.sqrt 5 - 1 := by ring
  have hay : 1 + 8 * ((Real.sqrt 5 + 2) / 8) = Real.sqrt 5 + 3 := by ring
  have hax_ne : Real.sqrt 5 - 1 ≠ 0 := by linarith
  have hay_ne : Real.sqrt 5 + 3 ≠ 0 := by linarith
  have hmul1 : ((Real.sqrt 5 - 2) / 8) * (Real.sqrt 5 - 1) * (Real.sqrt 5 + 3) ^ 2 = 1 := by
    linear_combination ((Real.sqrt 5 ^ 2 + 3 * Real.sqrt 5 - 2) / 8) * hsq5
  have hmul2 : ((Real.sqrt 5 + 2) / 8) * (Real.sqrt 5 - 1) ^ 3 = 1 := by
    linear_combination ((Real.sqrt 5 ^ 2 - Real.sqrt 5 + 2) / 8) * hsq5
  refine ⟨hxpos, hypos, ?_, ?_⟩
  · rw [pow_one, show 3 - 1 = 2 by rfl, hax, hay, inv_pow]
    have hden : (Real.sqrt 5 - 1) * (Real.sqrt 5 + 3) ^ 2 ≠ 0 := by positivity
    rw [← mul_inv]
    exact eq_inv_of_mul_eq_one_left (by linarith)
  · rw [pow_zero, one_mul, show 3 - 0 = 3 by rfl, hax, inv_pow]
    exact eq_inv_of_mul_eq_one_left (by linarith)

/-- Explicit non-diagonal solution of `AltSol 3 0 1 8`: `((√5 + 2) / 8, (√5 - 2) / 8)`. -/
theorem altSol_three_zero_one_eight :
    AltSol 3 0 1 8 ((Real.sqrt 5 + 2) / 8) ((Real.sqrt 5 - 2) / 8) :=
  altSol_swap.mp altSol_three_one_zero_eight

/-- At `k = 3, m = 1, r = 0, lam = 8` (where `m + r = k - 2` and `m ≠ r`), we have
`8 * tiSol 3 8 = 1` (the diagonal root is a multiple root of `altRatioPoly 2 8 x x = 0`), yet
there exists a non-diagonal solution `((√5 - 2) / 8, (√5 + 2) / 8)`. -/
theorem not_lines337_three_one_zero :
    8 * tiSol 3 8 = 1 ∧
      ∃ x y : ℝ, x ≠ y ∧ AltSol 3 1 0 8 x y := by
  refine ⟨?_, (Real.sqrt 5 - 2) / 8, (Real.sqrt 5 + 2) / 8, ?_, altSol_three_one_zero_eight⟩
  · simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using two_pow_mul_tiSol_two_pow 3
  · linarith

/-! ### Section 2: Cubic Reduction, Depressed Shift, and Vieta Analysis for `(3, 1, 0)` -/

/-- The cubic polynomial `f(x) = (1 + lam * x)^3 - lam^2 * x` governing non-diagonal solutions of
the `k = 3, m = 1, r = 0` alternating system. -/
def cubic310 (lam x : ℝ) : ℝ :=
  (1 + lam * x) ^ 3 - lam ^ 2 * x

/-- Definitional expansion of `cubic310`. -/
theorem cubic310_def :
    cubic310 = fun lam x ↦ (1 + lam * x) ^ 3 - lam ^ 2 * x := by
  rfl

/-- Application identity for `cubic310`. -/
@[simp, grind =]
theorem cubic310_apply (lam x : ℝ) :
    cubic310 lam x = (1 + lam * x) ^ 3 - lam ^ 2 * x := by
  rfl

/-- Expanded cubic form `lam^3 * x^3 + 3 * lam^2 * x^2 + lam * (3 - lam) * x + 1`. -/
theorem cubic310_expand (lam x : ℝ) :
    cubic310 lam x = lam ^ 3 * x ^ 3 + 3 * lam ^ 2 * x ^ 2 + lam * (3 - lam) * x + 1 := by
  rw [cubic310_apply]
  ring

/-- Depressed cubic identity under `x = q - lam⁻¹`. -/
theorem cubic310_depressed {lam : ℝ} (hlam : lam ≠ 0) (q : ℝ) :
    cubic310 lam (q - lam⁻¹) = lam ^ 3 * q ^ 3 - lam ^ 2 * q + lam := by
  rw [cubic310_apply]
  field_simp [hlam]
  ring

/-- Under `lam^2 * x * y = 1`, `(1 + lam * y)^3 - lam^3 * y^2` equals
`cubic310 lam x / (lam^3 * x^3)`. -/
theorem cubic310_swap_eq {lam x y : ℝ} (hlam : lam ≠ 0) (hx : x ≠ 0)
    (hxy : lam ^ 2 * x * y = 1) :
    (1 + lam * y) ^ 3 - lam ^ 3 * y ^ 2 = cubic310 lam x / (lam ^ 3 * x ^ 3) := by
  have hy : y = 1 / (lam ^ 2 * x) := eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hlam) hx)
    (by linarith)
  rw [hy, cubic310_apply]
  field_simp [hlam, hx]
  ring

/-- Any positive pair `(x, y)` satisfying `lam^2 * x * y = 1` and `cubic310 lam x = 0` solves
`AltSol 3 1 0 lam x y`. -/
theorem altSol_three_one_zero_of_cubic {lam x y : ℝ} (hlam : 0 < lam) (hx : 0 < x)
    (hxy : lam ^ 2 * x * y = 1) (hcub : cubic310 lam x = 0) :
    AltSol 3 1 0 lam x y := by
  have hy : 0 < y := by
    have h1 : 0 < (lam ^ 2 * x) * y := by linarith
    exact pos_of_mul_pos_right h1 (by positivity)
  have hax : 0 < 1 + lam * x := by nlinarith
  have hay : 0 < 1 + lam * y := by nlinarith
  have hcub' : (1 + lam * x) ^ 3 = lam ^ 2 * x := sub_eq_zero.mp (cubic310_apply lam x ▸ hcub)
  have h1y : 1 + lam * y = (1 + lam * x) / (lam * x) := by
    have hly : lam * y = (lam * x)⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
    rw [hly]
    field_simp [hlam.ne', hx.ne']
    ring
  rw [altSol_iff]
  refine ⟨hx, hy, ?_, ?_⟩
  · rw [pow_one, show 3 - 1 = 2 by rfl, h1y, inv_div, div_pow]
    calc
      x = x * ((1 + lam * x) ^ 3 / (lam ^ 2 * x)) := by
          rw [hcub', div_self (by positivity), mul_one]
      _ = (1 + lam * x)⁻¹ * ((lam * x) ^ 2 / (1 + lam * x) ^ 2) := by
          field_simp [hlam.ne', hx.ne', hax.ne']
          linear_combination ((1 + lam * x) ^ 3 + lam ^ 2 * x) * hcub'
  · rw [pow_zero, one_mul, show 3 - 0 = 3 by rfl, inv_pow, hcub']
    exact eq_inv_of_mul_eq_one_left (by linarith)

/-- Polynomial equivalence for non-diagonal solutions of `AltSol 3 1 0 lam`: `x ≠ y` requires
`lam * x ≠ 1` (relevant at `lam = 8`). -/
theorem altSol_three_one_zero_ne_iff_cubic {lam x y : ℝ} (hlam : 0 < lam) :
    AltSol 3 1 0 lam x y ∧ x ≠ y ↔
      0 < x ∧ 0 < y ∧ lam * x ≠ 1 ∧ lam ^ 2 * x * y = 1 ∧ cubic310 lam x = 0 := by
  constructor
  · rintro ⟨hsol, hne⟩
    have hrat := altSol_ratio_le (by omega : 1 ≤ 3) (by omega : 0 ≤ 3) (by omega : 1 + 0 ≤ 3)
      hlam hsol
    rw [show 3 - 1 - 0 = 2 by rfl] at hrat
    have hsub := sub_mul_altRatioPoly 2 lam x y
    rw [altRatioPoly_two, sub_eq_zero.mpr hrat] at hsub
    have hxy : lam ^ 2 * x * y = 1 := by
      have h0 := (mul_eq_zero.mp hsub.symm).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
      linarith
    have hlx_ne : lam * x ≠ 1 := by
      intro hlx1
      have hly1 : lam * y = 1 := by nlinarith
      exact hne (mul_left_cancel₀ hlam.ne' (hlx1.trans hly1.symm))
    have hax : 0 < 1 + lam * x := by nlinarith [hsol.1]
    have hcub : cubic310 lam x = 0 := by
      have hy_eq := hsol.2.2.2
      rw [pow_zero, one_mul, show 3 - 0 = 3 by rfl, inv_pow] at hy_eq
      have hy_mul : y * (1 + lam * x) ^ 3 = 1 := by
        rw [hy_eq]
        exact inv_mul_cancel₀ (pow_ne_zero 3 hax.ne')
      rw [cubic310_apply]
      have hl2 : lam ^ 2 * x * (y * (1 + lam * x) ^ 3) = (1 + lam * x) ^ 3 := by
        calc
          lam ^ 2 * x * (y * (1 + lam * x) ^ 3) = (lam ^ 2 * x * y) * (1 + lam * x) ^ 3 := by
            ring
          _ = (1 + lam * x) ^ 3 := by rw [hxy, one_mul]
      rw [hy_mul, mul_one] at hl2
      linarith
    exact ⟨hsol.1, hsol.2.1, hlx_ne, hxy, hcub⟩
  · rintro ⟨hx, hy, hlx_ne, hxy, hcub⟩
    refine ⟨altSol_three_one_zero_of_cubic hlam hx hxy hcub, ?_⟩
    intro heq
    subst heq
    have hlx_pos : 0 < lam * x := mul_pos hlam hx
    have hsq : (lam * x) ^ 2 = 1 := by linarith
    have hlx1 : lam * x = 1 := by nlinarith
    exact hlx_ne hlx1

/-- Cardano discriminant `D = (1 / 4 - lam / 27) / lam ^ 4` of the depressed monic cubic
`q^3 - lam⁻¹ * q + lam⁻² = 0` obtained from `cubic310_depressed`. -/
noncomputable def cardanoDisc310 (lam : ℝ) : ℝ :=
  (1 / 4 - lam / 27) / lam ^ 4

/-- Definitional expansion of `cardanoDisc310`. -/
theorem cardanoDisc310_def :
    cardanoDisc310 = fun lam ↦ (1 / 4 - lam / 27) / lam ^ 4 := by
  rfl

/-- Application identity for `cardanoDisc310`. -/
@[simp, grind =]
theorem cardanoDisc310_apply (lam : ℝ) :
    cardanoDisc310 lam = (1 / 4 - lam / 27) / lam ^ 4 := by
  rfl

/-- `cardanoDisc310 lam` equals `(Q / 2)^2 + (P / 3)^3` for `q^3 + P * q + Q = 0` with
`P = -1 / lam` and `Q = 1 / lam^2`. -/
theorem cardanoDisc310_eq_depressed {lam : ℝ} (hlam : lam ≠ 0) :
    (1 / (2 * lam ^ 2)) ^ 2 + (-1 / (3 * lam)) ^ 3 = cardanoDisc310 lam := by
  rw [cardanoDisc310_apply]
  field_simp [hlam]
  ring

/-- `cardanoDisc310 lam > 0 ↔ lam < 27 / 4` for `lam > 0`. -/
theorem cardanoDisc310_gt_zero_iff {lam : ℝ} (hlam : 0 < lam) :
    0 < cardanoDisc310 lam ↔ lam < 27 / 4 := by
  rw [cardanoDisc310_apply, div_pos_iff_of_pos_right (pow_pos hlam 4)]
  constructor <;> intro h <;> linarith

/-- `cardanoDisc310 lam = 0 ↔ lam = 27 / 4` for `lam > 0`. -/
theorem cardanoDisc310_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) :
    cardanoDisc310 lam = 0 ↔ lam = 27 / 4 := by
  rw [cardanoDisc310_apply, div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hlam.ne')]
  constructor <;> intro h <;> linarith

/-- `cardanoDisc310 lam < 0 ↔ 27 / 4 < lam` for `lam > 0`. -/
theorem cardanoDisc310_lt_zero_iff {lam : ℝ} (hlam : 0 < lam) :
    cardanoDisc310 lam < 0 ↔ 27 / 4 < lam := by
  have hden : 0 < lam ^ 4 := pow_pos hlam 4
  rw [cardanoDisc310_apply, div_neg_iff]
  simp only [not_lt_of_gt hden, and_false, false_or, and_iff_left hden]
  constructor <;> intro h <;> linarith

/-- At the critical parameter `lam = 27 / 4`, the expression `(1 / 4 - 1 / (27 * lam)) / lam ^ 4`
is nonzero (`≠ 0`), whereas `cardanoDisc310 (27 / 4) = 0`. -/
theorem printed_disc310_crit_ne_zero :
    (1 / 4 - 1 / (27 * (27 / 4 : ℝ))) / (27 / 4 : ℝ) ^ 4 ≠ 0 ∧
      cardanoDisc310 (27 / 4) = 0 := by
  rw [cardanoDisc310_apply]
  norm_num

/-- Exact factorization of `cubic310` at the critical parameter `lam = 27 / 4`. -/
theorem cubic310_crit_factor (x : ℝ) :
    cubic310 (27 / 4) x = (27 / 4) ^ 3 * (x - 2 / 27) ^ 2 * (x + 16 / 27) := by
  rw [cubic310_apply]
  ring

/-- Exact factorization of `cubic310` at `lam = 8`. -/
theorem cubic310_eight_factor (x : ℝ) :
    cubic310 8 x = (8 * x - 1) * (64 * x ^ 2 + 32 * x - 1) := by
  rw [cubic310_apply]
  ring

/-- Vieta's formulas for `cubic310 lam x` with linear coefficient `lam * (3 - lam)`. -/
theorem vieta_cubic310 {lam x₁ x₂ x₃ : ℝ} (hlam : lam ≠ 0)
    (hfac : ∀ x : ℝ, cubic310 lam x = lam ^ 3 * ((x - x₁) * (x - x₂) * (x - x₃))) :
    x₁ + x₂ + x₃ = -3 / lam ∧
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = (3 - lam) / lam ^ 2 ∧
      x₁ * x₂ * x₃ = -1 / lam ^ 3 := by
  have hpoly : ∀ x : ℝ,
      lam ^ 3 * (x ^ 3 + 3 / lam * x ^ 2 + (3 - lam) / lam ^ 2 * x + 1 / lam ^ 3) =
        lam ^ 3 * (x ^ 3 - (x₁ + x₂ + x₃) * x ^ 2 + (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * x -
          x₁ * x₂ * x₃) := by
    intro x
    calc
      lam ^ 3 * (x ^ 3 + 3 / lam * x ^ 2 + (3 - lam) / lam ^ 2 * x + 1 / lam ^ 3)
          = cubic310 lam x := by rw [cubic310_expand]; field_simp [hlam]
      _ = lam ^ 3 * ((x - x₁) * (x - x₂) * (x - x₃)) := hfac x
      _ = lam ^ 3 * (x ^ 3 - (x₁ + x₂ + x₃) * x ^ 2 + (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * x -
            x₁ * x₂ * x₃) := by ring
  have hdiff : ∀ x : ℝ,
      ((x₁ + x₂ + x₃) + 3 / lam) * x ^ 2 -
        ((x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - (3 - lam) / lam ^ 2) * x +
        (x₁ * x₂ * x₃ + 1 / lam ^ 3) = 0 := by
    intro x
    have hc := mul_left_cancel₀ (pow_ne_zero 3 hlam) (hpoly x)
    linarith
  have h0 := hdiff 0
  have h1 := hdiff 1
  have hm1 := hdiff (-1)
  have hprod : x₁ * x₂ * x₃ = -1 / lam ^ 3 := by
    linear_combination h0
  have hsum : x₁ + x₂ + x₃ = -3 / lam := by
    linear_combination (h1 + hm1) / 2 - h0
  have hpair : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = (3 - lam) / lam ^ 2 := by
    linear_combination (hm1 - h1) / 2
  exact ⟨hsum, hpair, hprod⟩

/-- Vieta sign argument: whenever `27 / 4 < lam` and `cubic310 lam`
splits over `ℝ` with roots `x₁, x₂, x₃`, exactly two of the three roots are positive. -/
theorem vieta_cubic310_two_pos {lam x₁ x₂ x₃ : ℝ} (hlam : 27 / 4 < lam)
    (hfac : ∀ x : ℝ, cubic310 lam x = lam ^ 3 * ((x - x₁) * (x - x₂) * (x - x₃))) :
    (0 < x₁ ∧ 0 < x₂ ∧ x₃ < 0) ∨ (0 < x₁ ∧ 0 < x₃ ∧ x₂ < 0) ∨ (0 < x₂ ∧ 0 < x₃ ∧ x₁ < 0) := by
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨hsum, hpair, hprod⟩ := vieta_cubic310 hlam_pos.ne' hfac
  have hprod_neg : x₁ * x₂ * x₃ < 0 := by
    rw [hprod, neg_div, neg_lt_zero]
    positivity
  have hpair_neg : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ < 0 := by
    rw [hpair]
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos hlam_pos 2)
  have hx1_ne : x₁ ≠ 0 := by rintro rfl; simp at hprod_neg
  have hx2_ne : x₂ ≠ 0 := by rintro rfl; simp at hprod_neg
  have hx3_ne : x₃ ≠ 0 := by rintro rfl; simp at hprod_neg
  rcases lt_or_gt_of_ne hx1_ne with h1 | h1 <;>
    rcases lt_or_gt_of_ne hx2_ne with h2 | h2 <;>
    rcases lt_or_gt_of_ne hx3_ne with h3 | h3
  · exfalso; nlinarith
  · exfalso; have : 0 < x₁ * x₂ * x₃ := mul_pos (mul_pos_of_neg_of_neg h1 h2) h3; linarith
  · exfalso
    have : 0 < x₁ * x₂ * x₃ := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h2) h3
    linarith
  · exact Or.inr (Or.inr ⟨h2, h3, h1⟩)
  · exfalso
    have : 0 < x₁ * x₂ * x₃ := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) h3
    linarith
  · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
  · exact Or.inl ⟨h1, h2, h3⟩
  · exfalso; have : 0 < x₁ * x₂ * x₃ := mul_pos (mul_pos h1 h2) h3; linarith

/-! ### Section 3: Critical Solutions, Statement 2, Erratum at `λ = 8`, and Theorem 3 -/

/-- Exact critical activity parameter for `k = 3, m = 1, r = 0`: `altCritLambda 3 1 = 27 / 4`. -/
theorem altCritLambda_three_one : altCritLambda 3 1 = 27 / 4 := by
  rw [altCritLambda_def]
  norm_num

/-- Exact critical activity parameter for `k = 3, m = 0, r = 1`: `altCritLambda 3 0 = 27 / 4`. -/
theorem altCritLambda_three_zero : altCritLambda 3 0 = 27 / 4 := by
  rw [altCritLambda_def]
  norm_num

/-- Critical non-diagonal solution `(2 / 27, 8 / 27)` for `k = 3, m = 1, r = 0` at `lam = 27 / 4`.
-/
theorem altSol_three_one_zero_crit : AltSol 3 1 0 (27 / 4) (2 / 27) (8 / 27) := by
  rw [altSol_iff]
  norm_num

/-- Critical non-diagonal solution `(8 / 27, 2 / 27)` for `k = 3, m = 0, r = 1` at `lam = 27 / 4`.
-/
theorem altSol_three_zero_one_crit : AltSol 3 0 1 (27 / 4) (8 / 27) (2 / 27) :=
  altSol_swap.mp altSol_three_one_zero_crit

private lemma altSolSet_ncard_swap (k m r : ℕ) (lam : ℝ) :
    (AltSolSet k m r lam).ncard = (AltSolSet k r m lam).ncard := by
  refine Set.ncard_congr (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simpa [mem_altSolSet] using altSol_swap.mp hp)
    (fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ _ _ hab ↦ by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.2 hab.1)
    (fun q hq ↦ ⟨(q.2, q.1), by simpa [mem_altSolSet] using altSol_swap.mpr hq, rfl⟩)

/-- For `k = 3` and `(m, r) ∈ {(1, 0), (0, 1)}`, if `0 < lam < 27 / 4`, then
`AltSolSet 3 m r lam` consists solely of the unique diagonal TI solution
`(tiSol 3 lam, tiSol 3 lam)`. -/
theorem statement2_lt {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1)) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam : lam < 27 / 4) :
    AltSolSet 3 m r lam = {(tiSol 3 lam, tiSol 3 lam)} ∧
      (AltSolSet 3 m r lam).ncard = 1 := by
  have hadd : m + r = 3 - 2 := by omega
  have hcrit : lam < altCritLambda 3 m := by
    rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [altCritLambda_three_one]
    · rwa [altCritLambda_three_zero]
  have hset := altSolSet_eq_singleton_of_lt_crit (by omega : 2 ≤ 3) hadd hlam_pos hcrit
  exact ⟨hset, by rw [hset, Set.ncard_singleton]⟩

/-- For `(3, 1, 0)`, at `lam = 27 / 4`, `AltSolSet 3 1 0 (27 / 4)` equals the
two-element set `{(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (2 / 27, 8 / 27)}`. -/
theorem statement2_eq_three_one_zero :
    AltSolSet 3 1 0 (27 / 4) = {(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (2 / 27, 8 / 27)} ∧
      (AltSolSet 3 1 0 (27 / 4)).ncard = 2 := by
  have hsub : {(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (2 / 27, 8 / 27)} ⊆
      AltSolSet 3 1 0 (27 / 4) := by
    rintro p (rfl | rfl)
    · exact (altSol_diag_iff_eq_tiSol (by omega) (by omega) (by positivity)).mpr rfl
    · exact altSol_three_one_zero_crit
  have hpair_ne : (tiSol 3 (27 / 4), tiSol 3 (27 / 4)) ≠ ((2 / 27 : ℝ), 8 / 27) := by
    intro h
    simp only [Prod.mk.injEq] at h
    linarith
  have hncard : (AltSolSet 3 1 0 (27 / 4)).ncard = 2 :=
    altSolSet_ncard_eq_two_of_ne_of_eq_crit (by omega : 2 ≤ 3) (by omega) (by omega)
      altCritLambda_three_one.symm
  have hfin : (AltSolSet 3 1 0 (27 / 4)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncard]; decide)
  have heq : AltSolSet 3 1 0 (27 / 4) = {(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (2 / 27, 8 / 27)} :=
    (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hncard, Set.ncard_pair hpair_ne]) hfin).symm
  exact ⟨heq, hncard⟩

/-- For `(3, 0, 1)`, at `lam = 27 / 4`, `AltSolSet 3 0 1 (27 / 4)` equals the
two-element set `{(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (8 / 27, 2 / 27)}`. -/
theorem statement2_eq_three_zero_one :
    AltSolSet 3 0 1 (27 / 4) = {(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (8 / 27, 2 / 27)} ∧
      (AltSolSet 3 0 1 (27 / 4)).ncard = 2 := by
  have hsub : {(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (8 / 27, 2 / 27)} ⊆
      AltSolSet 3 0 1 (27 / 4) := by
    rintro p (rfl | rfl)
    · exact (altSol_diag_iff_eq_tiSol (by omega) (by omega) (by positivity)).mpr rfl
    · exact altSol_three_zero_one_crit
  have hpair_ne : (tiSol 3 (27 / 4), tiSol 3 (27 / 4)) ≠ ((8 / 27 : ℝ), 2 / 27) := by
    intro h
    simp only [Prod.mk.injEq] at h
    linarith
  have hncard : (AltSolSet 3 0 1 (27 / 4)).ncard = 2 :=
    altSolSet_ncard_eq_two_of_ne_of_eq_crit (by omega : 2 ≤ 3) (by omega) (by omega)
      altCritLambda_three_zero.symm
  have hfin : (AltSolSet 3 0 1 (27 / 4)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncard]; decide)
  have heq : AltSolSet 3 0 1 (27 / 4) = {(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (8 / 27, 2 / 27)} :=
    (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hncard, Set.ncard_pair hpair_ne]) hfin).symm
  exact ⟨heq, hncard⟩

/-- For `k = 3`, `(m, r) ∈ {(1, 0), (0, 1)}`, at `lam = 27 / 4`,
`AltSolSet 3 m r (27 / 4)` consists of the TI solution and one non-diagonal solution. -/
theorem statement2_eq {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1)) :
    ∃ x' y' : ℝ, x' ≠ y' ∧
      AltSolSet 3 m r (27 / 4) = {(tiSol 3 (27 / 4), tiSol 3 (27 / 4)), (x', y')} ∧
      (AltSolSet 3 m r (27 / 4)).ncard = 2 := by
  rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨2 / 27, 8 / 27, by norm_num, statement2_eq_three_one_zero⟩
  · exact ⟨8 / 27, 2 / 27, by norm_num, statement2_eq_three_zero_one⟩

/-- For `k = 3` and `(m, r) ∈ {(1, 0), (0, 1)}`, if `27 / 4 < lam` and
`lam ≠ 8`, then `AltSolSet 3 m r lam` has cardinality `3`, consisting of
`(tiSol 3 lam, tiSol 3 lam)` and two distinct non-diagonal solutions. -/
theorem statement2_gt_ne {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1)) {lam : ℝ}
    (hlam : 27 / 4 < lam) (hne : lam ≠ 8) :
    (AltSolSet 3 m r lam).ncard = 3 ∧
      ∃ x₁ y₁ x₂ y₂ : ℝ, x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧ (x₁, y₁) ≠ (x₂, y₂) ∧
        AltSolSet 3 m r lam = {(tiSol 3 lam, tiSol 3 lam), (x₁, y₁), (x₂, y₂)} := by
  have hadd : m + r = 3 - 2 := by omega
  have hcrit : altCritLambda 3 m < lam := by
    rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [altCritLambda_three_one]
    · rwa [altCritLambda_three_zero]
  have hlam_pos : 0 < lam := by linarith
  have hne_pow : lam ≠ (2 : ℝ) ^ 3 := by simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using hne
  have hncard : (AltSolSet 3 m r lam).ncard = 3 :=
    altSolSet_ncard_eq_three_of_gt_crit_ne_two_pow (by omega : 2 ≤ 3) hadd hcrit hne_pow
  obtain ⟨⟨u₁, ⟨hu₁_Ioo, hu₁_eq⟩, _⟩, ⟨u₂, ⟨hu₂_gt, hu₂_eq⟩, _⟩⟩ :=
    existsUnique_altParamFn_eq_of_gt_crit (by omega : m + 2 ≤ 3) hcrit
  have hu₁_pos : 0 < u₁ := hu₁_Ioo.1
  have hu₀_nonneg : (0 : ℝ) ≤ ((3 - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
  have hu₂_pos : 0 < u₂ := lt_of_le_of_lt hu₀_nonneg hu₂_gt
  have hu₁_ne : u₁ ≠ 1 := by
    rintro rfl
    exact hne_pow (hu₁_eq.symm.trans (altParamFn_one 3 m))
  have hu₂_ne : u₂ ≠ 1 := by
    rintro rfl
    exact hne_pow (hu₂_eq.symm.trans (altParamFn_one 3 m))
  have hu₁₂_ne : u₁ ≠ u₂ := (lt_trans hu₁_Ioo.2 hu₂_gt).ne
  set x₁ : ℝ := u₁ ^ (r + 2) / (1 + u₁) ^ 3
  set y₁ : ℝ := u₁ ^ r / (1 + u₁) ^ 3
  set x₂ : ℝ := u₂ ^ (r + 2) / (1 + u₂) ^ 3
  set y₂ : ℝ := u₂ ^ r / (1 + u₂) ^ 3
  have hmul_x : ∀ {u : ℝ}, 0 < u → altParamFn 3 m u = lam →
      lam * (u ^ (r + 2) / (1 + u) ^ 3) = u := by
    intro u hu hfn
    rw [← hfn, altParamFn_def, show 3 - m - 1 = r + 1 by omega, pow_succ _ (r + 1)]
    have h1u : 0 < 1 + u := by linarith
    field_simp [hu.ne', h1u.ne']
  have hlx₁ : lam * x₁ = u₁ := hmul_x hu₁_pos hu₁_eq
  have hlx₂ : lam * x₂ = u₂ := hmul_x hu₂_pos hu₂_eq
  have hsol1 : AltSol 3 m r lam x₁ y₁ ∧ x₁ ≠ y₁ :=
    (altSol_iff_of_add_eq_sub_two (by omega : 2 ≤ 3) hadd hlam_pos).mpr
      (by dsimp only; rw [hlx₁]; exact ⟨hu₁_pos, hu₁_ne, hu₁_eq, rfl, rfl⟩)
  have hsol2 : AltSol 3 m r lam x₂ y₂ ∧ x₂ ≠ y₂ :=
    (altSol_iff_of_add_eq_sub_two (by omega : 2 ≤ 3) hadd hlam_pos).mpr
      (by dsimp only; rw [hlx₂]; exact ⟨hu₂_pos, hu₂_ne, hu₂_eq, rfl, rfl⟩)
  have hne12 : (x₁, y₁) ≠ (x₂, y₂) := by
    intro heq
    have hx12 : x₁ = x₂ := congrArg Prod.fst heq
    exact hu₁₂_ne (hlx₁.symm.trans (by rw [hx12, hlx₂]))
  have hne01 : (tiSol 3 lam, tiSol 3 lam) ≠ (x₁, y₁) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    exact hsol1.2 (heq.1.symm.trans heq.2)
  have hne02 : (tiSol 3 lam, tiSol 3 lam) ≠ (x₂, y₂) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    exact hsol2.2 (heq.1.symm.trans heq.2)
  have hsub : {(tiSol 3 lam, tiSol 3 lam), (x₁, y₁), (x₂, y₂)} ⊆ AltSolSet 3 m r lam := by
    rintro p (rfl | rfl | rfl)
    · exact (altSol_diag_iff_eq_tiSol (by omega) (by omega) hlam_pos).mpr rfl
    · exact hsol1.1
    · exact hsol2.1
  have hfin : (AltSolSet 3 m r lam).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncard]; decide)
  have htriple_card :
      ({(tiSol 3 lam, tiSol 3 lam), (x₁, y₁), (x₂, y₂)} : Set (ℝ × ℝ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02]), Set.ncard_pair hne12]
  have heq : AltSolSet 3 m r lam = {(tiSol 3 lam, tiSol 3 lam), (x₁, y₁), (x₂, y₂)} :=
    (Set.eq_of_subset_of_ncard_le hsub (by rw [hncard, htriple_card]) hfin).symm
  exact ⟨hncard, x₁, y₁, x₂, y₂, hsol1.2, hsol2.2, hne12, heq⟩

/-- At `lam = 8`, `AltSolSet 3 1 0 8` and `AltSolSet 3 0 1 8` have
cardinality `2` rather than `3`, because the `u = 1` branch coincides with
`(tiSol 3 8, tiSol 3 8) = (1 / 8, 1 / 8)`. -/
theorem statement2_eight_erratum :
    tiSol 3 8 = 1 / 8 ∧
      (AltSolSet 3 1 0 8).ncard = 2 ∧
      AltSolSet 3 1 0 8 = {(1 / 8, 1 / 8), ((Real.sqrt 5 - 2) / 8, (Real.sqrt 5 + 2) / 8)} ∧
      (AltSolSet 3 0 1 8).ncard = 2 ∧
      AltSolSet 3 0 1 8 = {(1 / 8, 1 / 8), ((Real.sqrt 5 + 2) / 8, (Real.sqrt 5 - 2) / 8)} := by
  have hti : tiSol 3 8 = 1 / 8 := by
    have h := tiSol_two_pow 3
    norm_num at h
    exact h
  have hcard10 : (AltSolSet 3 1 0 8).ncard = 2 :=
    altSolSet_ncard_eq_two_of_ne_of_eq_two_pow (by omega : 2 ≤ 3) (by omega) (by omega)
      (by norm_num)
  have hcard01 : (AltSolSet 3 0 1 8).ncard = 2 := by
    rw [← altSolSet_ncard_swap 3 1 0 8]
    exact hcard10
  have hne10 : ((1 / 8 : ℝ), 1 / 8) ≠ ((Real.sqrt 5 - 2) / 8, (Real.sqrt 5 + 2) / 8) := by
    intro h
    simp only [Prod.mk.injEq] at h
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hne01 : ((1 / 8 : ℝ), 1 / 8) ≠ ((Real.sqrt 5 + 2) / 8, (Real.sqrt 5 - 2) / 8) := by
    intro h
    simp only [Prod.mk.injEq] at h
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsub10 : {(1 / 8, 1 / 8), ((Real.sqrt 5 - 2) / 8, (Real.sqrt 5 + 2) / 8)} ⊆
      AltSolSet 3 1 0 8 := by
    rintro p (rfl | rfl)
    · rw [← hti]
      exact (altSol_diag_iff_eq_tiSol (by omega) (by omega) (by positivity)).mpr rfl
    · exact altSol_three_one_zero_eight
  have hsub01 : {(1 / 8, 1 / 8), ((Real.sqrt 5 + 2) / 8, (Real.sqrt 5 - 2) / 8)} ⊆
      AltSolSet 3 0 1 8 := by
    rintro p (rfl | rfl)
    · rw [← hti]
      exact (altSol_diag_iff_eq_tiSol (by omega) (by omega) (by positivity)).mpr rfl
    · exact altSol_three_zero_one_eight
  have hfin10 : (AltSolSet 3 1 0 8).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hcard10]; decide)
  have hfin01 : (AltSolSet 3 0 1 8).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hcard01]; decide)
  have heq10 : AltSolSet 3 1 0 8 =
      {(1 / 8, 1 / 8), ((Real.sqrt 5 - 2) / 8, (Real.sqrt 5 + 2) / 8)} :=
    (Set.eq_of_subset_of_ncard_le hsub10 (by rw [hcard10, Set.ncard_pair hne10]) hfin10).symm
  have heq01 : AltSolSet 3 0 1 8 =
      {(1 / 8, 1 / 8), ((Real.sqrt 5 + 2) / 8, (Real.sqrt 5 - 2) / 8)} :=
    (Set.eq_of_subset_of_ncard_le hsub01 (by rw [hcard01, Set.ncard_pair hne01]) hfin01).symm
  exact ⟨hti, hcard10, heq10, hcard01, heq01⟩

private lemma altMeasureSet_pair_of_altSolSet {k m r : ℕ} (hm : m < k) (hr : r ≤ k)
    {lam h₁ l₁ : ℝ} (hlam : 0 < lam) (hne₁ : h₁ ≠ l₁)
    (hset : AltSolSet k m r lam = {(tiSol k lam, tiSol k lam), (h₁, l₁)}) :
    ∃ μ' : Measure (HalfTree k → Bool),
      tiGibbsMeasure k hlam ≠ μ' ∧
      IsHCGibbsMeasure k lam μ' ∧
      ¬ IsTranslationInvariantMeasure hlam μ' ∧
      AltMeasureSet k m r hm.le hr hlam = {tiGibbsMeasure k hlam, μ'} ∧
      (AltMeasureSet k m r hm.le hr hlam).ncard = 2 := by
  have hsol1 : AltSol k m r lam h₁ l₁ := by
    have : (h₁, l₁) ∈ AltSolSet k m r lam := hset ▸ Or.inr rfl
    exact this
  let μ' := altMeasure k m r hlam hm.le hr h₁ l₁ hsol1
  have hti0 : IsTranslationInvariantMeasure hlam (tiGibbsMeasure k hlam) :=
    isTranslationInvariantMeasure_tiGibbsMeasure hlam
  have hti1 : ¬ IsTranslationInvariantMeasure hlam μ' :=
    (isTranslationInvariantMeasure_altMeasure_iff hm hlam h₁ l₁ hsol1).not.mpr hne₁
  have hne01 : tiGibbsMeasure k hlam ≠ μ' := fun heq ↦ hti1 (heq ▸ hti0)
  have hpair_ne : (tiSol k lam, tiSol k lam) ≠ (h₁, l₁) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    exact hne₁ (heq.1.symm.trans heq.2)
  refine ⟨μ', hne01, altMeasure_isHCGibbsMeasure hlam hm.le hr h₁ l₁ hsol1, hti1, ?_, ?_⟩
  · ext μ
    rw [mem_altMeasureSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, l, hsol, rfl⟩
      have hmem : (h, l) ∈ ({(tiSol k lam, tiSol k lam), (h₁, l₁)} : Set (ℝ × ℝ)) := hset ▸ hsol
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr hsol)
      · exact Or.inr ((altMeasure_eq_iff hm hlam hsol hsol1).mpr ⟨rfl, rfl⟩)
    · rintro (rfl | rfl)
      · exact ⟨tiSol k lam, tiSol k lam, (altSol_diag_iff_eq_tiSol hm.le hr hlam).mpr rfl,
          (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr _).symm⟩
      · exact ⟨h₁, l₁, hsol1, rfl⟩
  · rw [altMeasure_ncard_eq hm hr hlam, hset, Set.ncard_pair hpair_ne]

private lemma altMeasureSet_triple_of_altSolSet {k m r : ℕ} (hm : m < k) (hr : r ≤ k)
    {lam h₁ l₁ h₂ l₂ : ℝ} (hlam : 0 < lam) (hne₁ : h₁ ≠ l₁) (hne₂ : h₂ ≠ l₂)
    (hne₁₂ : (h₁, l₁) ≠ (h₂, l₂))
    (hset : AltSolSet k m r lam = {(tiSol k lam, tiSol k lam), (h₁, l₁), (h₂, l₂)}) :
    ∃ μ₁ μ₂ : Measure (HalfTree k → Bool),
      tiGibbsMeasure k hlam ≠ μ₁ ∧
      tiGibbsMeasure k hlam ≠ μ₂ ∧
      μ₁ ≠ μ₂ ∧
      IsHCGibbsMeasure k lam μ₁ ∧
      IsHCGibbsMeasure k lam μ₂ ∧
      ¬ IsTranslationInvariantMeasure hlam μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam μ₂ ∧
      AltMeasureSet k m r hm.le hr hlam = {tiGibbsMeasure k hlam, μ₁, μ₂} ∧
      (AltMeasureSet k m r hm.le hr hlam).ncard = 3 := by
  have hsol1 : AltSol k m r lam h₁ l₁ := by
    have : (h₁, l₁) ∈ AltSolSet k m r lam := hset ▸ Or.inr (Or.inl rfl)
    exact this
  have hsol2 : AltSol k m r lam h₂ l₂ := by
    have : (h₂, l₂) ∈ AltSolSet k m r lam := hset ▸ Or.inr (Or.inr rfl)
    exact this
  let μ₁ := altMeasure k m r hlam hm.le hr h₁ l₁ hsol1
  let μ₂ := altMeasure k m r hlam hm.le hr h₂ l₂ hsol2
  have hti0 : IsTranslationInvariantMeasure hlam (tiGibbsMeasure k hlam) :=
    isTranslationInvariantMeasure_tiGibbsMeasure hlam
  have hti1 : ¬ IsTranslationInvariantMeasure hlam μ₁ :=
    (isTranslationInvariantMeasure_altMeasure_iff hm hlam h₁ l₁ hsol1).not.mpr hne₁
  have hti2 : ¬ IsTranslationInvariantMeasure hlam μ₂ :=
    (isTranslationInvariantMeasure_altMeasure_iff hm hlam h₂ l₂ hsol2).not.mpr hne₂
  have hne01 : tiGibbsMeasure k hlam ≠ μ₁ := fun heq ↦ hti1 (heq ▸ hti0)
  have hne02 : tiGibbsMeasure k hlam ≠ μ₂ := fun heq ↦ hti2 (heq ▸ hti0)
  have hne_m12 : μ₁ ≠ μ₂ :=
    (altMeasure_eq_iff hm hlam hsol1 hsol2).not.mpr fun h ↦ hne₁₂ (Prod.ext h.1 h.2)
  have hpair01 : (tiSol k lam, tiSol k lam) ≠ (h₁, l₁) := by
    intro heq; simp only [Prod.mk.injEq] at heq; exact hne₁ (heq.1.symm.trans heq.2)
  have hpair02 : (tiSol k lam, tiSol k lam) ≠ (h₂, l₂) := by
    intro heq; simp only [Prod.mk.injEq] at heq; exact hne₂ (heq.1.symm.trans heq.2)
  refine ⟨μ₁, μ₂, hne01, hne02, hne_m12,
    altMeasure_isHCGibbsMeasure hlam hm.le hr h₁ l₁ hsol1,
    altMeasure_isHCGibbsMeasure hlam hm.le hr h₂ l₂ hsol2, hti1, hti2, ?_, ?_⟩
  · ext μ
    rw [mem_altMeasureSet, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, l, hsol, rfl⟩
      have hmem : (h, l) ∈ ({(tiSol k lam, tiSol k lam), (h₁, l₁), (h₂, l₂)} : Set (ℝ × ℝ)) :=
        hset ▸ hsol
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr hsol)
      · exact Or.inr (Or.inl ((altMeasure_eq_iff hm hlam hsol hsol1).mpr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr ((altMeasure_eq_iff hm hlam hsol hsol2).mpr ⟨rfl, rfl⟩))
    · rintro (rfl | rfl | rfl)
      · exact ⟨tiSol k lam, tiSol k lam, (altSol_diag_iff_eq_tiSol hm.le hr hlam).mpr rfl,
          (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr _).symm⟩
      · exact ⟨h₁, l₁, hsol1, rfl⟩
      · exact ⟨h₂, l₂, hsol2, rfl⟩
  · rw [altMeasure_ncard_eq hm hr hlam, hset,
      Set.ncard_insert_of_notMem (by simp [hpair01, hpair02]), Set.ncard_pair hne₁₂]

/-- When `0 < lam < 27 / 4`, for `k = 3` and `(m, r) ∈ {(1, 0), (0, 1)}`, there is a
unique alternating Hard-Core Gibbs measure, coinciding with `tiGibbsMeasure 3 hlam_pos`. -/
theorem theorem3_lt {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 3) (hr : r ≤ 3) {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam < 27 / 4) :
    IsHCGibbsMeasure 3 lam (tiGibbsMeasure 3 hlam_pos) ∧
      IsTranslationInvariantMeasure hlam_pos (tiGibbsMeasure 3 hlam_pos) ∧
      AltMeasureSet 3 m r hm hr hlam_pos = {tiGibbsMeasure 3 hlam_pos} ∧
      (AltMeasureSet 3 m r hm hr hlam_pos).ncard = 1 := by
  have hadd : m + r = 3 - 2 := by omega
  have hcrit : lam < altCritLambda 3 m := by
    rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [altCritLambda_three_one]
    · rwa [altCritLambda_three_zero]
  have hset := altMeasureSet_eq_singleton_of_lt_crit (by omega : 2 ≤ 3) hm hr hadd hlam_pos hcrit
  refine ⟨tiGibbsMeasure_isHCGibbsMeasure hlam_pos,
    isTranslationInvariantMeasure_tiGibbsMeasure hlam_pos, hset, by rw [hset, Set.ncard_singleton]⟩

/-- When `lam = 27 / 4`, for `k = 3` and `(m, r) ∈ {(1, 0), (0, 1)}`, there are
exactly two alternating Hard-Core Gibbs measures: `tiGibbsMeasure 3 hlam_pos` and one non-TI
AGM `μ'`. -/
theorem theorem3_eq {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 3) (hr : r ≤ 3) {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam = 27 / 4) :
    ∃ μ' : Measure (HalfTree 3 → Bool),
      tiGibbsMeasure 3 hlam_pos ≠ μ' ∧
      IsHCGibbsMeasure 3 lam μ' ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ' ∧
      AltMeasureSet 3 m r hm hr hlam_pos = {tiGibbsMeasure 3 hlam_pos, μ'} ∧
      (AltMeasureSet 3 m r hm hr hlam_pos).ncard = 2 := by
  subst hlam
  obtain ⟨x', y', hne, hset, _⟩ := statement2_eq hmr
  exact altMeasureSet_pair_of_altSolSet (by omega : m < 3) hr hlam_pos hne hset

/-- When `27 / 4 < lam` and `lam ≠ 8`, for `k = 3` and
`(m, r) ∈ {(1, 0), (0, 1)}`, there are exactly three alternating Hard-Core Gibbs measures:
`tiGibbsMeasure 3 hlam_pos` and two distinct non-TI AGMs `μ₁, μ₂`. -/
theorem theorem3_gt_ne {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 3) (hr : r ≤ 3) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : 27 / 4 < lam) (hne : lam ≠ 8) :
    ∃ μ₁ μ₂ : Measure (HalfTree 3 → Bool),
      tiGibbsMeasure 3 hlam_pos ≠ μ₁ ∧
      tiGibbsMeasure 3 hlam_pos ≠ μ₂ ∧
      μ₁ ≠ μ₂ ∧
      IsHCGibbsMeasure 3 lam μ₁ ∧
      IsHCGibbsMeasure 3 lam μ₂ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₂ ∧
      AltMeasureSet 3 m r hm hr hlam_pos = {tiGibbsMeasure 3 hlam_pos, μ₁, μ₂} ∧
      (AltMeasureSet 3 m r hm hr hlam_pos).ncard = 3 := by
  obtain ⟨_, x₁, y₁, x₂, y₂, hne1, hne2, hne12, hset⟩ := statement2_gt_ne hmr hlam hne
  exact altMeasureSet_triple_of_altSolSet (by omega : m < 3) hr hlam_pos hne1 hne2 hne12 hset

/-- At `lam = 8`, for `k = 3` and `(m, r) ∈ {(1, 0), (0, 1)}`, there are
exactly two alternating Hard-Core Gibbs measures (`tiGibbsMeasure 3 h8` and one non-TI AGM `μ'`),
rather than three. -/
theorem theorem3_eight_erratum {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 3) (hr : r ≤ 3) :
    let h8 : (0 : ℝ) < 8 := by positivity
    ∃ μ' : Measure (HalfTree 3 → Bool),
      tiGibbsMeasure 3 h8 ≠ μ' ∧
      IsHCGibbsMeasure 3 8 μ' ∧
      ¬ IsTranslationInvariantMeasure h8 μ' ∧
      AltMeasureSet 3 m r hm hr h8 = {tiGibbsMeasure 3 h8, μ'} ∧
      (AltMeasureSet 3 m r hm hr h8).ncard = 2 := by
  intro h8
  obtain ⟨hti, _, heq10, _, heq01⟩ := statement2_eight_erratum
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hset : AltSolSet 3 1 0 8 =
        {(tiSol 3 8, tiSol 3 8), ((Real.sqrt 5 - 2) / 8, (Real.sqrt 5 + 2) / 8)} := by
      rw [hti]; exact heq10
    exact altMeasureSet_pair_of_altSolSet (by omega : 1 < 3) hr h8 (by linarith) hset
  · have hset : AltSolSet 3 0 1 8 =
        {(tiSol 3 8, tiSol 3 8), ((Real.sqrt 5 + 2) / 8, (Real.sqrt 5 - 2) / 8)} := by
      rw [hti]; exact heq01
    exact altMeasureSet_pair_of_altSolSet (by omega : 0 < 3) hr h8 (by linarith) hset

end Papers.arxiv_2306_03429
