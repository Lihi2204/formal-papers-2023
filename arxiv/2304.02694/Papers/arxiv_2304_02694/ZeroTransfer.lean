module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02694.TransferLemma

/-!
# Main Real Zero-Transfer Theorems and D'Arcais Applications

Proofs of the left-ray and right-interval real zero-transfer theorems (Theorems 1.4 and 1.5),
the `n = 1, y = 0` boundary analysis for Equation (1.4), strict endpoint refinements for
hereditary polynomials at degree $n \ge 3$, the strict minimal-zero ratio inequality
$\tilde{\kappa}_n / (\kappa_n (n - 1)) < 1$ ($n \ge 3$) for D'Arcais polynomials, and a concrete
degree-$3$ D'Arcais root-location witness from B. Heim, M. Neuhauser, and R. Tröger, *Zeros
Transfer For Recursively defined Polynomials* (`arXiv:2304.02694v1`,
`HNT_2023_Transfer_04042023.tex`).

## Main declarations
- Left zero-transfer inequalities and boundary analysis:
  `not_theorem_1_4_strict_at_one_zero`, `theorem_1_4_inequality_of_neg`,
  `theorem_1_4_inequality_of_two_le`, `theorem_1_4_inequality_nonneg`,
  `alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix`,
  `eval_recPoly_ne_zero_of_lt_neg_mul_maxPrefix`,
  `eval_divX_recPoly_ne_zero_of_lt_neg_mul_maxPrefix`.
- Right zero-transfer theorem near $0$:
  `eval_recPoly_neg_of_eval_volterraPoly_neg`, `eval_recPoly_ne_zero_of_mem_Ioo`,
  `eval_divX_recPoly_ne_zero_of_mem_Ioo`.
- Endpoint refinements ($n \ge 3$), minimal-zero ratio bound, and degree-$3$ D'Arcais witness:
  `alternating_eval_hereditaryPoly_pos_at_endpoint_of_three_le`,
  `alternating_eval_hereditaryPoly_pos_of_le_neg_mul_of_three_le`,
  `eval_hereditaryPoly_neg_at_endpoint_of_three_le`,
  `eval_hereditaryPoly_neg_of_mem_Ico_of_three_le`,
  `dArcaisPoly_abs_root_lt_mul_sub_one`, `not_dArcaisPoly_two_strict_ratio`,
  `dArcaisPoly_three_zero_transfer_bounds`.

## Source correspondence
Source file: `HNT_2023_Transfer_04042023.tex`
(`arXiv:2304.02694v1`):
- Section 1.2, minimal-zero ratio bound $\tilde{\kappa}_n / (\kappa_n (n - 1)) < 1$ (lines 504–510)
  and Table 3 (`n = 2` equality `1.000000` on line 545, `n = 3` on line 546):
  `dArcaisPoly_abs_root_lt_mul_sub_one`, `not_dArcaisPoly_two_strict_ratio`,
  `dArcaisPoly_three_zero_transfer_bounds`.
- Section 1.3, Theorem 1.4 (`\label{links}`, `\eqref{xH}`, `\eqref{inequality}`, `\eqref{P}`,
  lines 592–615) and proof in Section 2.2 (lines 770–826):
  `not_theorem_1_4_strict_at_one_zero`, `theorem_1_4_inequality_of_neg`,
  `theorem_1_4_inequality_of_two_le`, `theorem_1_4_inequality_nonneg`,
  `alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix`,
  `eval_recPoly_ne_zero_of_lt_neg_mul_maxPrefix`,
  `eval_divX_recPoly_ne_zero_of_lt_neg_mul_maxPrefix`.
- Section 1.3, Theorem 1.5 (`\label{rechts}`, lines 622–630) and proof in Section 2.2
  (lines 828–848): `eval_recPoly_neg_of_eval_volterraPoly_neg`,
  `eval_recPoly_ne_zero_of_mem_Ioo`, `eval_divX_recPoly_ne_zero_of_mem_Ioo`.

## Formalization Notes
1. In `arXiv:2304.02694v1`, Theorem 1.4 (`\label{links}`, lines 592–609) states that for $n \ge 1$
   and $y \le x\, H(n - 1)$ (`\eqref{xH}`), the strict inequality
   $(-1)^m P_m^{g,h}(y) \ge (-1)^m \frac{y}{x\, h(m)} Q_m^g(x) > 0$ (`\eqref{inequality}`) holds
   for $1 \le m \le n$, where $H(0) = 0$ (line 590). At the boundary point $n = 1$, $y = 0$, one
   has $H(0) = 0$, so $y = 0 \le x \cdot 0 = x\, H(0)$ holds for any $x < -\kappa_1$, whereas both
   $(-1)^1 P_1^{g,h}(0)$ and $(-1)^1 \frac{0}{x\, h(1)} Q_1^g(x)$ equal $0$
   (`not_theorem_1_4_strict_at_one_zero`; note that line 691 writes $y < x < -\kappa_1$, excluding
   $y = 0$). Non-strict positivity holds unconditionally (`theorem_1_4_inequality_nonneg`), and
   strict positivity holds whenever $n \ge 2$ (`theorem_1_4_inequality_of_two_le`) or $y < 0$
   (`theorem_1_4_inequality_of_neg`).
2. In Section 1.2 (lines 504–510), the strict inequality $\tilde{\kappa}_n / (\kappa_n (n - 1)) < 1$
   requires $n \ge 3$: at $n = 2$, $P_1^\sigma(x) = Q_1^\sigma(x) = x$, $Q_2^\sigma(x) = x(x + 3)$,
   and $P_2^\sigma(x) = \frac{1}{2} x(x + 3)$, so $\kappa_2 = \tilde{\kappa}_2 = 3$ and
   $\tilde{\kappa}_2 / (\kappa_2 (2 - 1)) = 1$ (matching Table 3, line 545; formalized in
   `not_dArcaisPoly_two_strict_ratio`, with the sharp $n \ge 3$ theorem in
   `dArcaisPoly_abs_root_lt_mul_sub_one`).
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2304_02694

/-! ### Left zero-transfer inequalities and `n = 1, y = 0` boundary witness -/

/-- At `n = 1, κ = 1, x = -2, y = 0`, the D'Arcais arithmetic functions `g = σ_1` and `h = id`
satisfy every standing assumption (`IsNormalizedArith`, `IsPosArith`, `IsNonnegArith`) together
with `0 < κ`, `x < -κ`, `y ≤ x * maxPrefix h (1 - 1)`, and `0 < (-1)^m Q_m^g(x')` for all
`x' < -κ` and `m ∈ Finset.Icc 1 1`, while both `(-1)^1 P_1^{g,h}(y)` and
`(-1)^1 (y / (x * h 1)) Q_1^g(x)` vanish rather than being strictly positive. -/
theorem not_theorem_1_4_strict_at_one_zero :
    let g : ℕ → ℝ := fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ)
    let h : ℕ → ℝ := fun k ↦ (k : ℝ)
    IsNormalizedArith g ∧ IsPosArith g ∧ IsNonnegArith g ∧
      IsNormalizedArith h ∧ IsPosArith h ∧ IsNonnegArith h ∧
      (0 : ℝ) < 1 ∧ (-2 : ℝ) < -(1 : ℝ) ∧
      (0 : ℝ) ≤ (-2 : ℝ) * maxPrefix h (1 - 1) ∧
      (∀ x' : ℝ, x' < -(1 : ℝ) → ∀ m ∈ Finset.Icc 1 1,
        0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x') ∧
      (-1 : ℝ) ^ (1 : ℕ) * (recPoly g h 1).eval (0 : ℝ) = 0 ∧
      (-1 : ℝ) ^ (1 : ℕ) * ((0 : ℝ) / ((-2 : ℝ) * h 1)) * (volterraPoly g 1).eval (-2 : ℝ) = 0 ∧
      ¬ (0 < (-1 : ℝ) ^ (1 : ℕ) * ((0 : ℝ) / ((-2 : ℝ) * h 1)) *
          (volterraPoly g 1).eval (-2 : ℝ)) := by
  refine ⟨isNormalizedArith_sigma_one, isPosArith_sigma_one, isNonnegArith_sigma_one,
    isNormalizedArith_natCast, isPosArith_natCast, isNonnegArith_natCast,
    by norm_num, by norm_num, by simp, ?_, ?_, ?_, ?_⟩
  · intro x' hx' m hm
    have hm1 : m = 1 := Finset.mem_singleton.mp (by simpa using hm)
    subst hm1
    rw [volterraPoly_one_of_isNormalizedArith isNormalizedArith_sigma_one, eval_X]
    linarith
  · rw [eval_zero_recPoly_of_pos _ _ le_rfl, mul_zero]
  · simp
  · simp

/-- Sharp strict left-transfer comparison for all `m ∈ Finset.Icc 1 n` whenever `h` is
positive-valued on positive integers, `0 < κ`, `0 < (-1)^m Q_m^g(x')` for all `x' < -κ` and
`1 ≤ m ≤ n`, `x < -κ`, `y ≤ x * maxPrefix h (n - 1)`, and `y < 0`:
$$0 < (-1)^m \frac{y}{x\, h(m)} Q_m^g(x) \le (-1)^m P_m^{g,h}(y).$$ -/
theorem theorem_1_4_inequality_of_neg (g : ℕ → ℝ) {h : ℕ → ℝ} (hh : IsPosArith h) {n : ℕ}
    {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ x' < -κ, ∀ m ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x')
    {x y : ℝ} (hx : x < -κ) (hyx : y ≤ x * maxPrefix h (n - 1)) (hy : y < 0)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    0 < (-1 : ℝ) ^ m * (y / (x * h m)) * (volterraPoly g m).eval x ∧
      (-1 : ℝ) ^ m * (y / (x * h m)) * (volterraPoly g m).eval x ≤
        (-1 : ℝ) ^ m * (recPoly g h m).eval y := by
  have hh' := isPosArith_iff.mp hh
  have hx_neg : x < 0 := by linarith
  suffices hall : ∀ j, 1 ≤ j → j ≤ n →
      0 < (-1 : ℝ) ^ j * (y / (x * h j)) * (volterraPoly g j).eval x ∧
        (-1 : ℝ) ^ j * (y / (x * h j)) * (volterraPoly g j).eval x ≤
          (-1 : ℝ) ^ j * (recPoly g h j).eval y by
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    exact hall m hm1 hmn
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj1 hjn
    have hhj : 0 < h j := hh' j hj1
    have hxhj_neg : x * h j < 0 := mul_neg_of_neg_of_pos hx_neg hhj
    have hfrac_pos : 0 < y / (x * h j) := div_pos_of_neg_of_neg hy hxhj_neg
    have hQj_pos : 0 < (-1 : ℝ) ^ j * (volterraPoly g j).eval x :=
      hQ x hx j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩)
    have hleft_pos : 0 < (-1 : ℝ) ^ j * (y / (x * h j)) * (volterraPoly g j).eval x := by
      rw [mul_right_comm]
      exact mul_pos hQj_pos hfrac_pos
    refine ⟨hleft_pos, ?_⟩
    have hv := congrArg (fun t ↦ (-1 : ℝ) ^ j * t)
      (vorzeichen_field g x hy.ne hj1 fun _ hk1 _ ↦ hh.ne_zero hk1)
    rw [Finset.mul_sum] at hv
    have hsum_nonneg :
        0 ≤ ∑ k ∈ Finset.Icc 1 (j - 1),
          (-1 : ℝ) ^ j *
            ((1 - x * h k / y) * (recPoly g h k).eval y * (volterraPoly g (j - k)).eval x) := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      obtain ⟨hk1, hkj⟩ := Finset.mem_Icc.mp hk
      have hhk_le : h k ≤ maxPrefix h (n - 1) :=
        (le_maxPrefix h hk1 hkj).trans (maxPrefix_mono hh.isNonnegArith (by omega))
      have hy_le_xhk : y ≤ x * h k :=
        hyx.trans (mul_le_mul_of_nonpos_left hhk_le hx_neg.le)
      have hfactor_nonneg : 0 ≤ 1 - x * h k / y := by
        have hrew : 1 - x * h k / y = (y - x * h k) / y := by
          have hy_ne : y ≠ 0 := hy.ne
          field_simp
        rw [hrew]
        exact div_nonneg_of_nonpos (by linarith) hy.le
      obtain ⟨ih_pos, ih_le⟩ := ih k (by omega) hk1 (by omega)
      have hPk_pos : 0 < (-1 : ℝ) ^ k * (recPoly g h k).eval y := lt_of_lt_of_le ih_pos ih_le
      have hQjk_pos : 0 < (-1 : ℝ) ^ (j - k) * (volterraPoly g (j - k)).eval x :=
        hQ x hx (j - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hpow : (-1 : ℝ) ^ j = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (j - k) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hterm_eq :
          (-1 : ℝ) ^ j *
              ((1 - x * h k / y) * (recPoly g h k).eval y * (volterraPoly g (j - k)).eval x) =
            (1 - x * h k / y) * ((-1 : ℝ) ^ k * (recPoly g h k).eval y) *
              ((-1 : ℝ) ^ (j - k) * (volterraPoly g (j - k)).eval x) := by
        rw [hpow]; ring
      rw [hterm_eq]
      exact mul_nonneg (mul_nonneg hfactor_nonneg hPk_pos.le) hQjk_pos.le
    rw [← hv] at hsum_nonneg
    have hmul_le :
        (y / (x * h j)) * ((-1 : ℝ) ^ j * (volterraPoly g j).eval x) ≤
          (y / (x * h j)) * ((-1 : ℝ) ^ j * ((x * h j / y) * (recPoly g h j).eval y)) :=
      mul_le_mul_of_nonneg_left (by linarith) hfrac_pos.le
    have hlhs_eq :
        (y / (x * h j)) * ((-1 : ℝ) ^ j * (volterraPoly g j).eval x) =
          (-1 : ℝ) ^ j * (y / (x * h j)) * (volterraPoly g j).eval x := by ring
    have hrhs_eq :
        (y / (x * h j)) * ((-1 : ℝ) ^ j * ((x * h j / y) * (recPoly g h j).eval y)) =
          (-1 : ℝ) ^ j * (recPoly g h j).eval y := by
      have hy_ne : y ≠ 0 := hy.ne
      have hx_ne : x ≠ 0 := hx_neg.ne
      have hhj_ne : h j ≠ 0 := hhj.ne'
      field_simp
    rwa [hlhs_eq, hrhs_eq] at hmul_le

/-- Sharp strict left-transfer comparison for `2 ≤ n` under the literal condition
`y ≤ x * maxPrefix h (n - 1)` when `h` is positive-valued on positive integers (`0 < maxPrefix h
(n - 1)` automatically forces `y < 0`):
$$0 < (-1)^m \frac{y}{x\, h(m)} Q_m^g(x) \le (-1)^m P_m^{g,h}(y).$$ -/
theorem theorem_1_4_inequality_of_two_le (g : ℕ → ℝ) {h : ℕ → ℝ} (hh : IsPosArith h) {n : ℕ}
    (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ x' < -κ, ∀ m ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x')
    {x y : ℝ} (hx : x < -κ) (hyx : y ≤ x * maxPrefix h (n - 1))
    {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    0 < (-1 : ℝ) ^ m * (y / (x * h m)) * (volterraPoly g m).eval x ∧
      (-1 : ℝ) ^ m * (y / (x * h m)) * (volterraPoly g m).eval x ≤
        (-1 : ℝ) ^ m * (recPoly g h m).eval y := by
  have hx_neg : x < 0 := by linarith
  have hH_pos : 0 < maxPrefix h (n - 1) := maxPrefix_pos hh (by omega)
  have hy_neg : y < 0 := lt_of_le_of_lt hyx (mul_neg_of_neg_of_pos hx_neg hH_pos)
  exact theorem_1_4_inequality_of_neg g hh hκ hQ hx hyx hy_neg hm

/-- Unconditional non-strict left-transfer comparison for all `m ∈ Finset.Icc 1 n` (including the
`n = 1, y = 0` boundary point) under `y ≤ x * maxPrefix h (n - 1)`:
$$0 \le (-1)^m \frac{y}{x\, h(m)} Q_m^g(x) \le (-1)^m P_m^{g,h}(y).$$ -/
theorem theorem_1_4_inequality_nonneg (g : ℕ → ℝ) {h : ℕ → ℝ} (hh : IsPosArith h) {n : ℕ}
    {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ x' < -κ, ∀ m ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x')
    {x y : ℝ} (hx : x < -κ) (hyx : y ≤ x * maxPrefix h (n - 1))
    {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    0 ≤ (-1 : ℝ) ^ m * (y / (x * h m)) * (volterraPoly g m).eval x ∧
      (-1 : ℝ) ^ m * (y / (x * h m)) * (volterraPoly g m).eval x ≤
        (-1 : ℝ) ^ m * (recPoly g h m).eval y := by
  have hx_neg : x < 0 := by linarith
  have hy_nonpos : y ≤ 0 :=
    hyx.trans (mul_nonpos_of_nonpos_of_nonneg hx_neg.le (maxPrefix_nonneg hh.isNonnegArith (n - 1)))
  rcases lt_or_eq_of_le hy_nonpos with hy_neg | rfl
  · obtain ⟨hpos, hle⟩ := theorem_1_4_inequality_of_neg g hh hκ hQ hx hyx hy_neg hm
    exact ⟨hpos.le, hle⟩
  · obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    rw [zero_div, mul_zero, zero_mul, eval_zero_recPoly_of_pos g h hm1, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- **Left real zero-transfer theorem**: when `h` is positive-valued on positive integers,
`0 < κ`, and `0 < (-1)^m Q_m^g(x)` for all `x < -κ` and `m ∈ Finset.Icc 1 n`, every real
`y < -κ * maxPrefix h (n - 1)` satisfies `0 < (-1)^m P_m^{g,h}(y)` for all `m ∈ Finset.Icc 1 n`
(unconditionally for all `n ≥ 1`). -/
theorem alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix (g : ℕ → ℝ) {h : ℕ → ℝ}
    (hh : IsPosArith h) {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ x < -κ, ∀ m ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x)
    {y : ℝ} (hy : y < -κ * maxPrefix h (n - 1)) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    0 < (-1 : ℝ) ^ m * (recPoly g h m).eval y := by
  have hH_nonneg : 0 ≤ maxPrefix h (n - 1) := maxPrefix_nonneg hh.isNonnegArith (n - 1)
  have hy_neg : y < 0 :=
    lt_of_lt_of_le hy (mul_nonpos_of_nonpos_of_nonneg (by linarith) hH_nonneg)
  rcases eq_or_lt_of_le hH_nonneg with hH0 | hH_pos
  · have hx : -κ - 1 < -κ := by linarith
    have hyx : y ≤ (-κ - 1) * maxPrefix h (n - 1) := by rw [← hH0, mul_zero]; exact hy_neg.le
    obtain ⟨hpos, hle⟩ := theorem_1_4_inequality_of_neg g hh hκ hQ hx hyx hy_neg hm
    exact lt_of_lt_of_le hpos hle
  · have hx : y / maxPrefix h (n - 1) < -κ := (div_lt_iff₀ hH_pos).mpr hy
    have hyx : y ≤ (y / maxPrefix h (n - 1)) * maxPrefix h (n - 1) := by
      rw [div_mul_cancel₀ _ hH_pos.ne']
    obtain ⟨hpos, hle⟩ := theorem_1_4_inequality_of_neg g hh hκ hQ hx hyx hy_neg hm
    exact lt_of_lt_of_le hpos hle

/-- Zero-free open left ray for `recPoly g h m` (`m ∈ Finset.Icc 1 n`): under the hypotheses of
`alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix`, `(recPoly g h m).eval y ≠ 0` for every
`y < -κ * maxPrefix h (n - 1)`. -/
theorem eval_recPoly_ne_zero_of_lt_neg_mul_maxPrefix (g : ℕ → ℝ) {h : ℕ → ℝ} (hh : IsPosArith h)
    {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ x < -κ, ∀ m ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x)
    {y : ℝ} (hy : y < -κ * maxPrefix h (n - 1)) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    (recPoly g h m).eval y ≠ 0 := by
  intro h0
  have hpos := alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix g hh hκ hQ hy hm
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Zero-free open left ray for `(recPoly g h m).divX` (`m ∈ Finset.Icc 1 n`): under the
hypotheses of `alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix`,
`(recPoly g h m).divX.eval y ≠ 0` for every `y < -κ * maxPrefix h (n - 1)`. -/
theorem eval_divX_recPoly_ne_zero_of_lt_neg_mul_maxPrefix (g : ℕ → ℝ) {h : ℕ → ℝ}
    (hh : IsPosArith h) {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ x < -κ, ∀ m ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x)
    {y : ℝ} (hy : y < -κ * maxPrefix h (n - 1)) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    (recPoly g h m).divX.eval y ≠ 0 := by
  have hy_neg : y < 0 :=
    lt_of_lt_of_le hy
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (maxPrefix_nonneg hh.isNonnegArith (n - 1)))
  rw [eval_divX_recPoly_eq_div g h (Finset.mem_Icc.mp hm).1 hy_neg.ne]
  exact div_ne_zero (eval_recPoly_ne_zero_of_lt_neg_mul_maxPrefix g hh hκ hQ hy hm) hy_neg.ne

/-! ### Right zero-transfer theorem near `0` -/

/-- **Right real zero-transfer theorem near `0`**: when `1 ≤ h k` for all `k ≥ 1` and every
`x ∈ (μ, 0)` satisfies `Q_m^g(x) < 0` for `1 ≤ m ≤ n`, every `x ∈ (μ, 0)` also satisfies
`P_m^{g,h}(x) < 0` for `1 ≤ m ≤ n`. -/
theorem eval_recPoly_neg_of_eval_volterraPoly_neg (g : ℕ → ℝ) {h : ℕ → ℝ}
    (hh_ge : ∀ k, 1 ≤ k → 1 ≤ h k) {n : ℕ} {μ : ℝ}
    (hQ : ∀ x, μ < x → x < 0 → ∀ m ∈ Finset.Icc 1 n, (volterraPoly g m).eval x < 0)
    {x : ℝ} (hx_gt : μ < x) (hx_neg : x < 0) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    (recPoly g h m).eval x < 0 := by
  suffices hall : ∀ j, 1 ≤ j → j ≤ n → ∀ y, μ < y → y < 0 → (recPoly g h j).eval y < 0 by
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    exact hall m hm1 hmn x hx_gt hx_neg
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj1 hjn y hy_gt hy_neg
    let z : ℝ := (μ + y) / 2
    have hz_gt : μ < z := by dsimp [z]; linarith
    have hz_lt_y : z < y := by dsimp [z]; linarith
    have hz_neg : z < 0 := hz_lt_y.trans hy_neg
    have hh_ne : ∀ k, 1 ≤ k → k ≤ j → h k ≠ 0 := fun k hk1 _ ↦ by linarith [hh_ge k hk1]
    have hv := vorzeichen_field g z hy_neg.ne hj1 hh_ne
    have hsum_nonpos :
        (∑ k ∈ Finset.Icc 1 (j - 1),
          (1 - z * h k / y) * (recPoly g h k).eval y * (volterraPoly g (j - k)).eval z) ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      obtain ⟨hk1, hkj⟩ := Finset.mem_Icc.mp hk
      have hhk1 : 1 ≤ h k := hh_ge k hk1
      have hzhk_lt_y : z * h k < y := by
        have h1 : z * h k ≤ z * 1 := mul_le_mul_of_nonpos_left hhk1 hz_neg.le
        linarith
      have hfactor_neg : 1 - z * h k / y < 0 := by
        have hrew : 1 - z * h k / y = (y - z * h k) / y := by
          have hy_ne : y ≠ 0 := hy_neg.ne
          field_simp
        rw [hrew]
        exact div_neg_of_pos_of_neg (by linarith) hy_neg
      have hPk_neg : (recPoly g h k).eval y < 0 :=
        ih k (by omega) hk1 (by omega) y hy_gt hy_neg
      have hQjk_neg : (volterraPoly g (j - k)).eval z < 0 :=
        hQ z hz_gt hz_neg (j - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hfactor_neg hPk_neg) hQjk_neg).le
    rw [← hv] at hsum_nonpos
    have hQj_neg : (volterraPoly g j).eval z < 0 :=
      hQ z hz_gt hz_neg j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩)
    have hprod_neg : (z * h j / y) * (recPoly g h j).eval y < 0 := by linarith
    have hhj_pos : 0 < h j := lt_of_lt_of_le one_pos (hh_ge j hj1)
    have hcoeff_pos : 0 < z * h j / y :=
      div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hz_neg hhj_pos) hy_neg
    by_contra hnot
    push Not at hnot
    exact absurd (mul_nonneg hcoeff_pos.le hnot) (not_le_of_gt hprod_neg)

/-- Zero-free open interval `(μ, 0)` for `recPoly g h m` (`m ∈ Finset.Icc 1 n`) under the
hypotheses of `eval_recPoly_neg_of_eval_volterraPoly_neg`. -/
theorem eval_recPoly_ne_zero_of_mem_Ioo (g : ℕ → ℝ) {h : ℕ → ℝ}
    (hh_ge : ∀ k, 1 ≤ k → 1 ≤ h k) {n : ℕ} {μ : ℝ}
    (hQ : ∀ x, μ < x → x < 0 → ∀ m ∈ Finset.Icc 1 n, (volterraPoly g m).eval x < 0)
    {x : ℝ} (hx : x ∈ Set.Ioo μ 0) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    (recPoly g h m).eval x ≠ 0 :=
  (eval_recPoly_neg_of_eval_volterraPoly_neg g hh_ge hQ hx.1 hx.2 hm).ne

/-- Zero-free open interval `(μ, 0)` for `(recPoly g h m).divX` (`m ∈ Finset.Icc 1 n`) under the
hypotheses of `eval_recPoly_neg_of_eval_volterraPoly_neg`. -/
theorem eval_divX_recPoly_ne_zero_of_mem_Ioo (g : ℕ → ℝ) {h : ℕ → ℝ}
    (hh_ge : ∀ k, 1 ≤ k → 1 ≤ h k) {n : ℕ} {μ : ℝ}
    (hQ : ∀ x, μ < x → x < 0 → ∀ m ∈ Finset.Icc 1 n, (volterraPoly g m).eval x < 0)
    {x : ℝ} (hx : x ∈ Set.Ioo μ 0) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    (recPoly g h m).divX.eval x ≠ 0 := by
  rw [eval_divX_recPoly_eq_div g h (Finset.mem_Icc.mp hm).1 hx.2.ne]
  exact div_ne_zero (eval_recPoly_ne_zero_of_mem_Ioo g hh_ge hQ hx hm) hx.2.ne

/-! ### `n ≥ 3` endpoint refinements, minimal-zero ratio, and degree-`3` D'Arcais witness -/

private lemma continuous_eval_poly (p : ℝ[X]) : Continuous fun x ↦ p.eval x := by
  have heq :
      (fun x ↦ p.eval x) = fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    ext x
    exact eval_eq_sum_range x
  rw [heq]
  fun_prop

private lemma nonneg_of_continuous_of_forall_lt {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ}
    (h : ∀ x < a, 0 < f x) :
    0 ≤ f a := by
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hf.continuousAt (-f a) (neg_pos.mpr hneg)
  let x : ℝ := a - δ / 2
  have hdist : dist x a < δ := by
    rw [Real.dist_eq]
    have hsub : x - a = -(δ / 2) := by dsimp [x]; ring
    rw [hsub, abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hfx := hδ hdist
  rw [Real.dist_eq] at hfx
  have hpos := h x (by dsimp [x]; linarith)
  linarith [(abs_lt.mp hfx).2]

private lemma nonpos_of_continuous_of_forall_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (h : ∀ x, a < x → x < b → f x < 0) :
    f a ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (f a) hpos
  let ε : ℝ := min (δ / 2) ((b - a) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hab))
  have hε_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hε_ab : a + ε < b := by
    have hle : ε ≤ (b - a) / 2 := min_le_right _ _
    linarith
  have hdist : dist (a + ε) a < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    exact hε_δ
  have hfx := hδ hdist
  rw [Real.dist_eq] at hfx
  have hneg := h (a + ε) (by linarith) hε_ab
  linarith [(abs_lt.mp hfx).1]

/-- Strict positivity of `(-1)^n P_n^g(y)` at the left endpoint `y = -κ * (n - 1)` when `3 ≤ n`,
`0 < κ`, `g 2 < κ`, `g` is normalized, and `(-1)^m Q_m^g(x) > 0` for all `x < -κ` and
`m ∈ Finset.Icc 1 n`. -/
theorem alternating_eval_hereditaryPoly_pos_at_endpoint_of_three_le {g : ℕ → ℝ}
    (hg : IsNormalizedArith g) {n : ℕ} (hn : 3 ≤ n) {κ : ℝ} (hκ : 0 < κ) (hg2 : g 2 < κ)
    (hQ : ∀ x < -κ, ∀ m ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x) :
    0 < (-1 : ℝ) ^ n * (hereditaryPoly g n).eval (-κ * ((n - 1 : ℕ) : ℝ)) := by
  let y : ℝ := -κ * ((n - 1 : ℕ) : ℝ)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_neg : y < 0 := mul_neg_of_neg_of_pos (by linarith) hn1_pos
  have hPk_pos : ∀ k ∈ Finset.Icc 1 (n - 1), 0 < (-1 : ℝ) ^ k * (hereditaryPoly g k).eval y := by
    intro k hk
    obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
    have hy_lt : y < -κ * maxPrefix (fun j : ℕ ↦ (j : ℝ)) (k - 1) := by
      rw [maxPrefix_natCast]
      have hcast : ((k - 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith
    rw [hereditaryPoly_def]
    exact alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix g isPosArith_natCast hκ
      (fun x hx m hm ↦ hQ x hx m (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (by omega)⟩))
      hy_lt (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)
  have hQ_nonneg : ∀ j ∈ Finset.Icc 1 n, 0 ≤ (-1 : ℝ) ^ j * (volterraPoly g j).eval (-κ) := by
    intro j hj
    exact nonneg_of_continuous_of_forall_lt
      (continuous_const.mul (continuous_eval_poly (volterraPoly g j))) fun x hx ↦ hQ x hx j hj
  have hv := congrArg (fun t ↦ (-1 : ℝ) ^ n * t)
    (vorzeichen_field (h := fun k : ℕ ↦ (k : ℝ)) g (-κ) hy_neg.ne (by omega : 1 ≤ n)
      fun _ hk1 _ ↦ Nat.cast_ne_zero.mpr (by omega))
  simp only [← hereditaryPoly_def] at hv
  rw [Finset.mul_sum] at hv
  have hterm_eq : ∀ k ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ n *
          ((1 - -κ * (k : ℝ) / y) * (hereditaryPoly g k).eval y *
            (volterraPoly g (n - k)).eval (-κ)) =
        (1 - -κ * (k : ℝ) / y) * ((-1 : ℝ) ^ k * (hereditaryPoly g k).eval y) *
          ((-1 : ℝ) ^ (n - k) * (volterraPoly g (n - k)).eval (-κ)) := by
    intro k hk
    obtain ⟨_, hkn1⟩ := Finset.mem_Icc.mp hk
    have hpow : (-1 : ℝ) ^ n = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]; ring
  have hfactor_eq : ∀ k : ℕ,
      1 - -κ * (k : ℝ) / y = (((n - 1 : ℕ) : ℝ) - (k : ℝ)) / ((n - 1 : ℕ) : ℝ) := by
    intro k
    dsimp [y]
    have hκ_ne : κ ≠ 0 := hκ.ne'
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'
    field_simp
  have hmem_n2 : n - 2 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsingle_pos :
      0 < (-1 : ℝ) ^ n *
        ((1 - -κ * ((n - 2 : ℕ) : ℝ) / y) * (hereditaryPoly g (n - 2)).eval y *
          (volterraPoly g (n - (n - 2))).eval (-κ)) := by
    rw [hterm_eq (n - 2) hmem_n2, hfactor_eq (n - 2)]
    have hsub_eq : n - (n - 2) = 2 := by omega
    rw [hsub_eq]
    have hf1 : 0 < (((n - 1 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ)) / ((n - 1 : ℕ) : ℝ) := by
      refine div_pos ?_ hn1_pos
      have hlt : ((n - 2 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hf2 : 0 < (-1 : ℝ) ^ (n - 2) * (hereditaryPoly g (n - 2)).eval y :=
      hPk_pos (n - 2) hmem_n2
    have hf3 : 0 < (-1 : ℝ) ^ 2 * (volterraPoly g 2).eval (-κ) := by
      rw [volterraPoly_two_of_isNormalizedArith hg]
      simp only [even_two, Even.neg_pow, one_pow, one_mul, eval_mul, eval_add, eval_X, eval_C]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_pos (mul_pos hf1 hf2) hf3
  have hsum_pos :
      0 < ∑ k ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ n *
          ((1 - -κ * (k : ℝ) / y) * (hereditaryPoly g k).eval y *
            (volterraPoly g (n - k)).eval (-κ)) := by
    refine lt_of_lt_of_le hsingle_pos
      (Finset.single_le_sum
        (f := fun k : ℕ ↦ (-1 : ℝ) ^ n *
          ((1 - -κ * (k : ℝ) / y) * (hereditaryPoly g k).eval y *
            (volterraPoly g (n - k)).eval (-κ)))
        (fun k hk ↦ ?_) hmem_n2)
    rw [hterm_eq k hk, hfactor_eq k]
    obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
    have hf1 : 0 ≤ (((n - 1 : ℕ) : ℝ) - (k : ℝ)) / ((n - 1 : ℕ) : ℝ) := by
      refine div_nonneg ?_ hn1_pos.le
      have hle : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hkn1
      linarith
    exact mul_nonneg (mul_nonneg hf1 (hPk_pos k hk).le)
      (hQ_nonneg (n - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  rw [← hv] at hsum_pos
  have hQn_nonneg : 0 ≤ (-1 : ℝ) ^ n * (volterraPoly g n).eval (-κ) :=
    hQ_nonneg n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hcoeff_eq : -κ * (n : ℝ) / y = (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    dsimp [y]
    have hκ_ne : κ ≠ 0 := hκ.ne'
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'
    field_simp
  have hlhs_pos :
      0 < ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ n * (hereditaryPoly g n).eval y) := by
    have hrew :
        (-1 : ℝ) ^ n * ((-κ * (n : ℝ) / y) * (hereditaryPoly g n).eval y -
            (volterraPoly g n).eval (-κ)) =
          ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ n * (hereditaryPoly g n).eval y) -
            (-1 : ℝ) ^ n * (volterraPoly g n).eval (-κ) := by
      rw [hcoeff_eq]; ring
    linarith
  have hratio_pos : 0 < (n : ℝ) / ((n - 1 : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) hn1_pos
  by_contra hnot
  push Not at hnot
  exact absurd (mul_nonpos_of_nonneg_of_nonpos hratio_pos.le hnot) (not_le_of_gt hlhs_pos)

/-- Closed left-ray refinement for hereditary polynomials when `3 ≤ n`, `0 < κ`, `g 2 < κ`, and
`g` is normalized: for every `y ≤ -κ * (n - 1)` and `m ∈ Finset.Icc 1 n`,
`0 < (-1)^m P_m^g(y)`. -/
theorem alternating_eval_hereditaryPoly_pos_of_le_neg_mul_of_three_le {g : ℕ → ℝ}
    (hg : IsNormalizedArith g) {n : ℕ} (hn : 3 ≤ n) {κ : ℝ} (hκ : 0 < κ) (hg2 : g 2 < κ)
    (hQ : ∀ x < -κ, ∀ m ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x)
    {y : ℝ} (hy : y ≤ -κ * ((n - 1 : ℕ) : ℝ)) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    0 < (-1 : ℝ) ^ m * (hereditaryPoly g m).eval y := by
  rcases lt_or_eq_of_le hy with hy_lt | rfl
  · rw [hereditaryPoly_def]
    rw [← maxPrefix_natCast (n - 1)] at hy_lt
    exact alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix g isPosArith_natCast hκ hQ hy_lt hm
  · obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    rcases lt_or_eq_of_le hmn with hlt | rfl
    · rw [hereditaryPoly_def]
      have hy_lt_m :
          -κ * ((n - 1 : ℕ) : ℝ) < -κ * maxPrefix (fun k : ℕ ↦ (k : ℝ)) (m - 1) := by
        rw [maxPrefix_natCast]
        have hcast : ((m - 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
        nlinarith
      exact alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix g isPosArith_natCast hκ
        (fun x hx j hj ↦ hQ x hx j (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hmn⟩))
        hy_lt_m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)
    · exact alternating_eval_hereditaryPoly_pos_at_endpoint_of_three_le hg hn hκ hg2 hQ

/-- Strict negativity of `P_n^g(μ)` at the right endpoint `μ` when `3 ≤ n`, `-g 2 < μ`, `μ < 0`,
`g` is normalized, `Q_m^g(x) < 0` on `(μ, 0)` for `1 ≤ m ≤ n`, and `Q_{n-2}^g(μ) < 0`. -/
theorem eval_hereditaryPoly_neg_at_endpoint_of_three_le {g : ℕ → ℝ} (hg : IsNormalizedArith g)
    {n : ℕ} (hn : 3 ≤ n) {μ : ℝ} (hg2 : -g 2 < μ) (hμ : μ < 0)
    (hQ : ∀ x, μ < x → x < 0 → ∀ m ∈ Finset.Icc 1 n, (volterraPoly g m).eval x < 0)
    (hQn2 : (volterraPoly g (n - 2)).eval μ < 0) :
    (hereditaryPoly g n).eval μ < 0 := by
  have hhh_ge : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) ≤ (k : ℝ) := fun k hk1 ↦ Nat.one_le_cast.mpr hk1
  have hQ_nonpos : ∀ j ∈ Finset.Icc 1 n, (volterraPoly g j).eval μ ≤ 0 := fun j hj ↦
    nonpos_of_continuous_of_forall_Ioo (continuous_eval_poly (volterraPoly g j)) hμ
      fun x hx1 hx2 ↦ hQ x hx1 hx2 j hj
  have hP_nonpos : ∀ k ∈ Finset.Icc 1 n, (hereditaryPoly g k).eval μ ≤ 0 := fun k hk ↦
    nonpos_of_continuous_of_forall_Ioo (continuous_eval_poly (hereditaryPoly g k)) hμ
      fun x hx1 hx2 ↦ by
        rw [hereditaryPoly_def]
        exact eval_recPoly_neg_of_eval_volterraPoly_neg g hhh_ge hQ hx1 hx2 hk
  have hdiag := natCast_mul_eval_hereditaryPoly_sub_eval_volterraPoly g μ (by omega : 1 ≤ n)
  have hmem2 : (2 : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hP2_neg : (hereditaryPoly g 2).eval μ < 0 := by
    rw [hereditaryPoly_def, eval_recPoly_two_of_isNormalizedArith hg isNormalizedArith_natCast]
    have hdiv_neg : μ / ((2 : ℕ) : ℝ) < 0 := div_neg_of_neg_of_pos hμ (by norm_num)
    exact mul_neg_of_neg_of_pos hdiv_neg (by linarith)
  have hterm2_neg :
      (1 - ((2 : ℕ) : ℝ)) * (hereditaryPoly g 2).eval μ *
        (volterraPoly g (n - 2)).eval μ < 0 := by
    have h12 : (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [h12, neg_one_mul, neg_mul]
    exact neg_neg_of_pos (mul_pos_of_neg_of_neg hP2_neg hQn2)
  have hsum_neg :
      (∑ k ∈ Finset.Icc 1 (n - 1),
        (1 - (k : ℝ)) * (hereditaryPoly g k).eval μ * (volterraPoly g (n - k)).eval μ) < 0 := by
    refine lt_of_le_of_lt
      (Finset.sum_le_sum_of_subset_of_nonpos (Finset.singleton_subset_iff.mpr hmem2) ?_)
      (by simpa using hterm2_neg)
    intro k hk hk2
    obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
    have hk_ne2 : k ≠ 2 := Finset.notMem_singleton.mp hk2
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
    · simp
    · have h1k_nonpos : 1 - (k : ℝ) ≤ 0 := by
        have h1lt : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr hk_gt1
        linarith
      have hPk_le : (hereditaryPoly g k).eval μ ≤ 0 :=
        hP_nonpos k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
      have hQnk_le : (volterraPoly g (n - k)).eval μ ≤ 0 :=
        hQ_nonpos (n - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos h1k_nonpos hPk_le) hQnk_le
  rw [← hdiag] at hsum_neg
  have hQn_le : (volterraPoly g n).eval μ ≤ 0 :=
    hQ_nonpos n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hnP_neg : (n : ℝ) * (hereditaryPoly g n).eval μ < 0 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra hnot
  push Not at hnot
  exact absurd (mul_nonneg hn_pos.le hnot) (not_le_of_gt hnP_neg)

/-- Half-closed interval `[μ, 0)` negativity for `hereditaryPoly g n` when `3 ≤ n`, `-g 2 < μ`,
`μ < 0`, `g` is normalized, `Q_m^g(x) < 0` on `(μ, 0)` for `1 ≤ m ≤ n`, and `Q_{n-2}^g(μ) < 0`. -/
theorem eval_hereditaryPoly_neg_of_mem_Ico_of_three_le {g : ℕ → ℝ} (hg : IsNormalizedArith g)
    {n : ℕ} (hn : 3 ≤ n) {μ : ℝ} (hg2 : -g 2 < μ) (hμ : μ < 0)
    (hQ : ∀ x, μ < x → x < 0 → ∀ m ∈ Finset.Icc 1 n, (volterraPoly g m).eval x < 0)
    (hQn2 : (volterraPoly g (n - 2)).eval μ < 0) {x : ℝ} (hx : x ∈ Set.Ico μ 0) :
    (hereditaryPoly g n).eval x < 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · exact eval_hereditaryPoly_neg_at_endpoint_of_three_le hg hn hg2 hμ hQ hQn2
  · rw [hereditaryPoly_def]
    exact eval_recPoly_neg_of_eval_volterraPoly_neg g (fun k hk1 ↦ Nat.one_le_cast.mpr hk1)
      hQ hx_gt hx.2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

/-- Parametric threshold step for D'Arcais minimal-zero bounds (`n ≥ 3`; instantiated
unconditionally at `κ = dArcaisVolterraKappa n` in `dArcaisKappa_div_mul_sub_one_lt_one`): if
`0 < κ` and `0 < (-1)^m Q_m^{\sigma_1}(x)` for all `x < -κ` and `1 ≤ m ≤ n`, then every real root
`z` of `dArcaisPoly ℝ m` (`1 ≤ m ≤ n`) satisfies `|z| < κ * (n - 1)` (equivalently
`|z| / (κ * (n - 1)) < 1`). -/
theorem dArcaisPoly_abs_root_lt_mul_sub_one {n : ℕ} (hn : 3 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (hQ : ∀ x < -κ, ∀ m ∈ Finset.Icc 1 n,
      0 < (-1 : ℝ) ^ m * (volterraPoly (fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ)) m).eval x)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 n) {z : ℝ} (hz : (dArcaisPoly ℝ m).eval z = 0) :
    |z| < κ * ((n - 1 : ℕ) : ℝ) ∧ |z| / (κ * ((n - 1 : ℕ) : ℝ)) < 1 := by
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have hg2_lt_κ : (ArithmeticFunction.sigma 1 2 : ℝ) < κ :=
    gt_apply_two_of_volterraPoly_three_neg isNormalizedArith_sigma_one
      (by rw [hs2]; norm_num) (by rw [hs2, hs3]; norm_num)
      (fun x hx ↦ hQ x hx 3 (Finset.mem_Icc.mpr ⟨by omega, hn⟩))
  have hpos_denom : 0 < κ * ((n - 1 : ℕ) : ℝ) :=
    mul_pos hκ (Nat.cast_pos.mpr (by omega))
  have habs : |z| < κ * ((n - 1 : ℕ) : ℝ) := by
    rcases eq_or_ne z 0 with rfl | hzne
    · simpa using hpos_denom
    · have hz_neg : z < 0 := by
        rw [dArcaisPoly_def, hereditaryPoly_def] at hz
        exact neg_of_eval_recPoly_eq_zero isNormalizedArith_sigma_one isNonnegArith_sigma_one
          isPosArith_natCast hz hzne
      have hz_gt : -κ * ((n - 1 : ℕ) : ℝ) < z := by
        by_contra hle
        push Not at hle
        have hpos := alternating_eval_hereditaryPoly_pos_of_le_neg_mul_of_three_le
          isNormalizedArith_sigma_one hn hκ hg2_lt_κ hQ hle hm
        rw [← dArcaisPoly_def, hz, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      rw [abs_of_neg hz_neg]
      linarith
  exact ⟨habs, (div_lt_one hpos_denom).mpr habs⟩

/-- At degree `n = 2`, the minimal real zeros of `Q_2^{\sigma_1}` and `P_2^{\sigma_1}` both equal
`-3`, so `κ_2 = \tilde{κ}_2 = 3` and `\tilde{κ}_2 / (κ_2 * (2 - 1)) = 1` (confirming Table 3,
line 545, and showing that the strict `< 1` inequality in Section 1.2 requires `n ≥ 3`). -/
theorem not_dArcaisPoly_two_strict_ratio :
    let g : ℕ → ℝ := fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ)
    (volterraPoly g 2).eval (-3 : ℝ) = 0 ∧
      (∀ x < (-3 : ℝ), ∀ m ∈ Finset.Icc 1 2, 0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x) ∧
      (dArcaisPoly ℝ 2).eval (-3 : ℝ) = 0 ∧
      |(-3 : ℝ)| / ((3 : ℝ) * ((2 - 1 : ℕ) : ℝ)) = 1 ∧
      ¬ (|(-3 : ℝ)| / ((3 : ℝ) * ((2 - 1 : ℕ) : ℝ)) < 1) := by
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [volterraPoly_two_of_isNormalizedArith isNormalizedArith_sigma_one, hs2]
    simp
  · intro x hx m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · rw [volterraPoly_one_of_isNormalizedArith isNormalizedArith_sigma_one, eval_X]
      linarith
    · rw [volterraPoly_two_of_isNormalizedArith isNormalizedArith_sigma_one, hs2]
      simp only [Nat.cast_ofNat, even_two, Even.neg_pow, one_pow, one_mul, eval_mul, eval_add,
        eval_X, eval_C]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [dArcaisPoly_two]
    simp

/-- Concrete degree-`3` D'Arcais zero-transfer witness (`g = σ_1`, `h = id`, `κ = 3 + √5`,
`μ = -3 + √5`):
1. `0 < (-1)^m P_m(y)` for all `y ≤ -2 * (3 + √5)` and `1 ≤ m ≤ 3`;
2. `P_m(x) < 0` for all `x ∈ (-3 + √5, 0)` and `1 ≤ m ≤ 3`;
3. `P_3(x) < 0` on the half-closed interval `[-3 + √5, 0)`;
4. Every real root `z` of `(dArcaisPoly ℝ 3).divX` (`P_3(z) / z`) satisfies
   `-2 * (3 + √5) < z < -3 + √5`. -/
theorem dArcaisPoly_three_zero_transfer_bounds :
    (∀ y ≤ -2 * (3 + Real.sqrt 5), ∀ m ∈ Finset.Icc 1 3,
      0 < (-1 : ℝ) ^ m * (dArcaisPoly ℝ m).eval y) ∧
    (∀ x, -3 + Real.sqrt 5 < x → x < 0 → ∀ m ∈ Finset.Icc 1 3,
      (dArcaisPoly ℝ m).eval x < 0) ∧
    (∀ x ∈ Set.Ico (-3 + Real.sqrt 5) 0, (dArcaisPoly ℝ 3).eval x < 0) ∧
    (∀ z : ℝ, (dArcaisPoly ℝ 3).divX.eval z = 0 →
      -2 * (3 + Real.sqrt 5) < z ∧ z < -3 + Real.sqrt 5) := by
  let g : ℕ → ℝ := fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ)
  have hg_norm : IsNormalizedArith g := isNormalizedArith_sigma_one
  have hs2 : g 2 = 3 := by
    have h2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
    simp [g, h2]
  have hs3 : g 3 = 4 := by
    have h3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
    simp [g, h3]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hQ_left :
      ∀ x < -(3 + Real.sqrt 5), ∀ m ∈ Finset.Icc 1 3,
        0 < (-1 : ℝ) ^ m * (volterraPoly g m).eval x := by
    intro x hx m hm
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by
      obtain ⟨hm1, hm3⟩ := Finset.mem_Icc.mp hm
      omega
    rcases hm_cases with rfl | rfl | rfl
    · rw [volterraPoly_one_of_isNormalizedArith hg_norm, eval_X]
      linarith
    · rw [volterraPoly_two_of_isNormalizedArith hg_norm, hs2]
      simp only [even_two, Even.neg_pow, one_pow, one_mul, eval_mul, eval_add, eval_X, eval_C]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [volterraPoly_three_of_isNormalizedArith hg_norm, hs2, hs3]
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]
      have hpow : (-1 : ℝ) ^ 3 = -1 := by norm_num
      rw [hpow, neg_one_mul, ← neg_mul]
      have hquad : 0 < x ^ 2 + 2 * 3 * x + 4 := by
        have hlin : x + 3 < -Real.sqrt 5 := by linarith
        nlinarith [sq_nonneg (x + 3 + Real.sqrt 5)]
      exact mul_pos (by linarith) hquad
  have hQ_right :
      ∀ x, -3 + Real.sqrt 5 < x → x < 0 → ∀ m ∈ Finset.Icc 1 3,
        (volterraPoly g m).eval x < 0 := by
    intro x hx_gt hx_neg m hm
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by
      obtain ⟨hm1, hm3⟩ := Finset.mem_Icc.mp hm
      omega
    rcases hm_cases with rfl | rfl | rfl
    · rw [volterraPoly_one_of_isNormalizedArith hg_norm, eval_X]
      exact hx_neg
    · rw [volterraPoly_two_of_isNormalizedArith hg_norm, hs2, eval_mul, eval_add, eval_X, eval_C]
      exact mul_neg_of_neg_of_pos hx_neg (by linarith)
    · rw [volterraPoly_three_of_isNormalizedArith hg_norm, hs2, hs3]
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]
      have hquad : 0 < x ^ 2 + 2 * 3 * x + 4 := by
        have hlin : Real.sqrt 5 < x + 3 := by linarith
        nlinarith [sq_nonneg (x + 3 - Real.sqrt 5)]
      exact mul_neg_of_neg_of_pos hx_neg hquad
  have hleft_closed :
      ∀ y ≤ -2 * (3 + Real.sqrt 5), ∀ m ∈ Finset.Icc 1 3,
        0 < (-1 : ℝ) ^ m * (dArcaisPoly ℝ m).eval y := by
    intro y hy m hm
    rw [dArcaisPoly_def]
    have hy' : y ≤ -(3 + Real.sqrt 5) * (((3 - 1 : ℕ) : ℝ)) := by norm_num; linarith
    exact alternating_eval_hereditaryPoly_pos_of_le_neg_mul_of_three_le hg_norm le_rfl
      (by linarith) (by rw [hs2]; linarith) hQ_left hy' hm
  have hright_open :
      ∀ x, -3 + Real.sqrt 5 < x → x < 0 → ∀ m ∈ Finset.Icc 1 3,
        (dArcaisPoly ℝ m).eval x < 0 := by
    intro x hx_gt hx_neg m hm
    rw [dArcaisPoly_def, hereditaryPoly_def]
    exact eval_recPoly_neg_of_eval_volterraPoly_neg g (fun k hk1 ↦ Nat.one_le_cast.mpr hk1)
      hQ_right hx_gt hx_neg hm
  have hright_Ico :
      ∀ x ∈ Set.Ico (-3 + Real.sqrt 5) 0, (dArcaisPoly ℝ 3).eval x < 0 := by
    intro x hx
    rw [dArcaisPoly_def]
    have hQ1 : (volterraPoly g (3 - 2)).eval (-3 + Real.sqrt 5) < 0 := by
      change (volterraPoly g 1).eval (-3 + Real.sqrt 5) < 0
      rw [volterraPoly_one_of_isNormalizedArith hg_norm, eval_X]
      linarith
    exact eval_hereditaryPoly_neg_of_mem_Ico_of_three_le hg_norm le_rfl
      (by rw [hs2]; linarith) (by linarith) hQ_right hQ1 hx
  refine ⟨hleft_closed, hright_open, hright_Ico, ?_⟩
  intro z hz
  have hz_neg : z < 0 := by
    rw [dArcaisPoly_def, hereditaryPoly_def] at hz
    exact neg_of_eval_divX_recPoly_eq_zero hg_norm isNonnegArith_sigma_one isPosArith_natCast
      (by decide : 1 ≤ 3) (by rw [hs3]; norm_num) hz
  have hPz0 : (dArcaisPoly ℝ 3).eval z = 0 := by
    have hX := congrArg (eval z)
      (X_mul_divX_recPoly g (fun k : ℕ ↦ (k : ℝ)) (by decide : 1 ≤ 3))
    rw [eval_mul, eval_X, ← hereditaryPoly_def, ← dArcaisPoly_def, hz, mul_zero] at hX
    exact hX.symm
  constructor
  · by_contra hle
    push Not at hle
    have hpos := hleft_closed z hle 3 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
    rw [hPz0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hge
    push Not at hge
    have hneg := hright_Ico z ⟨hge, hz_neg⟩
    rw [hPz0] at hneg
    exact lt_irrefl 0 hneg

end Papers.arxiv_2304_02694
