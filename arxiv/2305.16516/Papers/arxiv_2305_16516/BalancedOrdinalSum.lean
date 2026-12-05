module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Neil McKay, "Ordinal Sums
   of Numbers", arXiv:2305.16516 (v1), https://arxiv.org/abs/2305.16516v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16516.OrdinalSumInt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unit-Gap Corollaries, Balanced Ordinal Sum Theorem, and Canonical-Base Formulas

Formalizes the second half of Section 4 (including Table 3) of Alexander Clow and Neil McKay's
preprint *"Ordinal Sums of Numbers"* (`arXiv:2305.16516v1`, lines 718–830) under standard Lean
axioms on top of `OrdinalSumInt`, `TowersDef`, and `Preliminaries`.

## Main declarations

- `Papers.arxiv_2305_16516.ordinalSum_nat_of_right_gap_pow`,
  `Papers.arxiv_2305_16516.ordinalSum_neg_nat_of_left_gap_pow`,
  `Papers.arxiv_2305_16516.ordinalSum_nat_of_right_gap_pow_pgame`,
  `Papers.arxiv_2305_16516.ordinalSum_neg_nat_of_left_gap_pow_pgame`,
  `Papers.arxiv_2305_16516.not_ordinalSum_nat_of_right_gap_neg_two`: unit-gap special cases of
  `GameOsInteger` (`b - G = 1 / 2^p` and `G - a = 1 / 2^p` for `p : ℕ`) and negative-exponent
  sharpness witness `{0 | 5}`.
- `Papers.arxiv_2305_16516.natToPGame_ordinalSum_equiv_add`,
  `Papers.arxiv_2305_16516.dyadic_unitFrac_eq_one_ordinalSum_neg`,
  `Papers.arxiv_2305_16516.example_unitFrac_ordinalSum_unitFrac`,
  `Papers.arxiv_2305_16516.example_oddFrac_ordinalSum_one_sub_unitFrac`: nonnegative integer base
  additivity (`m : d ≈ m + d` for `d ≥ 0`) and worked dyadic ordinal-sum identities.
- `Papers.arxiv_2305_16516.balancedOSNumber_nonneg`,
  `Papers.arxiv_2305_16516.balancedOSNumber`,
  `Papers.arxiv_2305_16516.balancedOSNumber_neg`,
  `Papers.arxiv_2305_16516.balancedOSNumber_pgame`,
  `Papers.arxiv_2305_16516.not_balancedOSNumber_of_neg_exp`: the Balanced Ordinal Sum Theorem for
  positive, nonnegative, and nonpositive canonical dyadic subordinates (on both `Dyadic` and short
  numeric `PGame` centers), plus the negative-exponent sharpness witness `{-4 | 4} : 1 ≈ 1 ≠ 2`.
- `Papers.arxiv_2305_16516.table3_row1`,
  `Papers.arxiv_2305_16516.table3_row2`,
  `Papers.arxiv_2305_16516.table3_row3`,
  `Papers.arxiv_2305_16516.table3_row4`,
  `Papers.arxiv_2305_16516.table3_row1_neg_base`,
  `Papers.arxiv_2305_16516.table3_row2_neg_base`,
  `Papers.arxiv_2305_16516.table3_row3_neg_base`,
  `Papers.arxiv_2305_16516.table3_row4_neg_base`: closed-form values for ordinal sums of numbers
  whose base is in canonical form across all sign combinations.

## Source correspondence

- `arXiv:2305.16516v1`, Section 4 (`b-G Special Case`, lines 718–735; `G-a Special Case`, lines
  737–747): `ordinalSum_nat_of_right_gap_pow`, `ordinalSum_neg_nat_of_left_gap_pow`,
  `ordinalSum_nat_of_right_gap_pow_pgame`, `ordinalSum_neg_nat_of_left_gap_pow_pgame`,
  `not_ordinalSum_nat_of_right_gap_neg_two`.
- `arXiv:2305.16516v1`, Section 4 (worked examples, lines 751–769; `m + a / 2^q = m : (a / 2^q)`
  at line 800): `natToPGame_ordinalSum_equiv_add`, `dyadic_unitFrac_eq_one_ordinalSum_neg`,
  `example_unitFrac_ordinalSum_unitFrac`, `example_oddFrac_ordinalSum_one_sub_unitFrac`.
- `arXiv:2305.16516v1`, Section 4 (`BalancedOSNumber`, lines 772–812):
  `balancedOSNumber_nonneg`, `balancedOSNumber`, `balancedOSNumber_neg`, `balancedOSNumber_pgame`,
  `not_balancedOSNumber_of_neg_exp`.
- `arXiv:2305.16516v1`, Section 4 (`tab:CFOrdinalNumbers` / Table 3 and sign remarks, lines
  815–830): `table3_row1`, `table3_row2`, `table3_row3`, `table3_row4`,
  `table3_row1_neg_base`, `table3_row2_neg_base`, `table3_row3_neg_base`, `table3_row4_neg_base`.

## Formalization Notes

- `arXiv:2305.16516v1`, Section 4 (`b-G Special Case`, `G-a Special Case`, and `BalancedOSNumber`,
  lines 719, 738, 773): the exponent `p` in `1 / 2^p` and `-1 / 2^p` must satisfy `p ≥ 0` (`p : ℕ`);
  for `p = -2`, both `{0 | 5} : 1 ≈ 2 ≠ 3` (`not_ordinalSum_nat_of_right_gap_neg_two`) and
  `dyadicBall 0 (-4) : 1 ≈ 1 ≠ 2` (`not_balancedOSNumber_of_neg_exp`) refute negative exponents.
- `arXiv:2305.16516v1`, Section 4 (`tab:CFOrdinalNumbers` / Table 3, Row 2, line 824): the integer
  base `n` in `n : -(m + b / 2^q) = n - 1 + 1 / 2^m - b / 2^(m + q + 1)` must satisfy `0 < n`
  (`table3_row2`); at `n = 0`, `0 : -(m + b / 2^q) = -(m + b / 2^q)` (see `Errata.lean`).
-/

public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame PaperLib.SetTheory.PGame

universe u

/-! ### Private Dyadic and Pre-Game Helpers -/

private def dyadicToRatHom : Dyadic →+ ℚ where
  toFun := Dyadic.toRat; map_zero' := Dyadic.toRat_zero; map_add' := Dyadic.toRat_add

private theorem dyadic_toRat_sum {ι : Type*} (s : Finset ι) (f : ι → Dyadic) :
    (∑ i ∈ s, f i).toRat = ∑ i ∈ s, (f i).toRat := map_sum dyadicToRatHom f s
private theorem dyadic_toRat_natCast (n : ℕ) : (n : Dyadic).toRat = (n : ℚ) := by
  change ((n : ℤ) : Dyadic).toRat = (n : ℚ); rw [Dyadic.toRat_intCast]; simp
private theorem dyadic_toRat_one : (1 : Dyadic).toRat = 1 := rfl
private theorem dyadic_toRat_zero : (0 : Dyadic).toRat = 0 := Dyadic.toRat_zero
private theorem dyadic_eq_of_toRat {x y : Dyadic} (h : x.toRat = y.toRat) : x = y :=
  Dyadic.toRat_inj.mp h
private theorem dyadic_lt_of_toRat {x y : Dyadic} (h : x.toRat < y.toRat) : x < y :=
  Dyadic.toRat_lt_toRat_iff.mp h
private theorem dyadic_toRat_pow (p : ℤ) :
    (Dyadic.ofIntWithPrec 1 p).toRat = (2 : ℚ) ^ (-p) := by
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul]
private theorem dyadic_pow_pos (p : ℕ) : (0 : Dyadic) < Dyadic.ofIntWithPrec 1 p := by
  apply dyadic_lt_of_toRat; rw [dyadic_toRat_zero, dyadic_toRat_pow]; exact zpow_pos (by norm_num) _
private theorem dyadic_neg_pow_lt_zero (p : ℕ) : -Dyadic.ofIntWithPrec 1 p < 0 := by
  apply dyadic_lt_of_toRat; rw [Dyadic.toRat_neg, dyadic_toRat_zero, dyadic_toRat_pow]
  exact neg_lt_zero.mpr (zpow_pos (by norm_num) _)
private theorem dyadic_zpow_step (p : ℕ) :
    (2 : ℚ) ^ (-(p : ℤ)) = 2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
  rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
private theorem dyadic_pow_sub_succ (p : ℕ) :
    Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 ((p + 1 : ℕ) : ℤ) =
      Dyadic.ofIntWithPrec 1 ((p + 1 : ℕ) : ℤ) := by
  apply dyadic_eq_of_toRat
  rw [Dyadic.toRat_sub, dyadic_toRat_pow, dyadic_toRat_pow, dyadic_zpow_step p]; ring
private theorem dyadic_lt_add_pow (x : Dyadic) (k : ℕ) : x < x + Dyadic.ofIntWithPrec 1 k := by
  apply dyadic_lt_of_toRat; rw [Dyadic.toRat_add]
  exact lt_add_of_pos_right _ (by
    rw [← dyadic_toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (dyadic_pow_pos k))
private theorem dyadic_add_sub_self (x y : Dyadic) : x + y - x = y := by
  apply dyadic_eq_of_toRat; rw [Dyadic.toRat_sub, Dyadic.toRat_add]; ring
private theorem dyadic_neg_lt_neg {a b : Dyadic} (hab : a < b) : -b < -a := dyadic_lt_of_toRat (by
  simp only [Dyadic.toRat_neg]; exact neg_lt_neg (Dyadic.toRat_lt_toRat_iff.mpr hab))
private theorem dyadic_neg_sub_neg (x y : Dyadic) : (-x) - (-y) = y - x := by
  apply dyadic_eq_of_toRat; simp only [Dyadic.toRat_sub, Dyadic.toRat_neg]; ring
private theorem dyadic_ofIntWithPrec_zero (k : ℤ) : Dyadic.ofIntWithPrec 0 k = 0 := by
  apply dyadic_eq_of_toRat
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_zero, zero_mul, dyadic_toRat_zero]
private theorem dyadic_ofIntWithPrec_two_pow_shift (q : ℕ) (r : ℤ) :
    Dyadic.ofIntWithPrec (2 ^ q) ((q : ℤ) + r) = Dyadic.ofIntWithPrec 1 r := by
  apply dyadic_eq_of_toRat
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Int.cast_one, one_mul]
  push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
private theorem dyadic_ofIntWithPrec_two_pow (q : ℕ) : Dyadic.ofIntWithPrec (2 ^ q) q = 1 := by
  have h := dyadic_ofIntWithPrec_two_pow_shift q 0; rw [add_zero] at h
  exact h.trans (by decide : Dyadic.ofIntWithPrec 1 0 = 1)
private theorem dyadic_ofIntWithPrec_two_mul (k r : ℤ) :
    Dyadic.ofIntWithPrec (2 * k) (r + 1) = Dyadic.ofIntWithPrec k r := by
  apply dyadic_eq_of_toRat
  have hstep : (2 : ℚ) ^ (-r) = 2 * (2 : ℚ) ^ (-(r + 1)) := by
    rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, hstep]
  push_cast; ring
private theorem dyadic_ofIntWithPrec_nonneg {a : ℤ} (r : ℤ) (ha : 0 ≤ a) :
    (0 : Dyadic) ≤ Dyadic.ofIntWithPrec a r := by
  rw [← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  exact mul_nonneg (by exact_mod_cast ha) (zpow_pos (by norm_num) _).le
private theorem dyadic_add_ofIntWithPrec (x : Dyadic) {k : ℤ} {p : ℕ} (d : ℕ)
    (hx : x.toRat = (k : ℚ) * (2 : ℚ) ^ (-(p : ℤ))) (a : ℤ) :
    x + Dyadic.ofIntWithPrec a ((p + d : ℕ) : ℤ) =
      Dyadic.ofIntWithPrec (k * 2 ^ d + a) ((p + d : ℕ) : ℤ) := by
  apply dyadic_eq_of_toRat
  rw [Dyadic.toRat_add, hx, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    show (2 : ℚ) ^ (-(p : ℤ)) = (2 : ℚ) ^ (d : ℤ) * (2 : ℚ) ^ (-((p + d : ℕ) : ℤ)) by
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega, zpow_natCast]
  push_cast; ring
private theorem odd_add_mul_two_pow (k a : ℤ) (d : ℕ) (hd : 0 < d) (ha : a % 2 = 1) :
    (k * 2 ^ d + a) % 2 = 1 := by
  obtain ⟨d', rfl⟩ : ∃ d' : ℕ, d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  rw [show k * 2 ^ (d' + 1) + a = 2 * (k * 2 ^ d') + a by ring]; omega

private theorem ball_zero_gt_one_equiv_one {b : Dyadic} (hb : 1 < b) :
    (ball (0 : PGame.{u}) (dyadicToPGame b)).Equiv 1 := by
  rw [← dyadicToPGame_zero, ← dyadicToPGame_one]
  refine simplicity_dyadic_cut (by decide) hb fun d' hd0 _ ↦ ?_
  rw [dyadicToPGame_one, birthday_one]; by_contra hlt; push Not at hlt
  have h0 : (dyadicToPGame d' : PGame.{u}).birthday = 0 := Order.lt_one_iff.mp hlt
  have heq0 : (dyadicToPGame d' : PGame.{u}).Equiv 0 := by
    rw [birthday_eq_zero_iff] at h0; have _ := h0.1; have _ := h0.2
    exact equiv_zero_iff.mpr ⟨isEmptyElim, isEmptyElim⟩
  rw [← dyadicToPGame_zero, dyadicToPGame_equiv_iff] at heq0; subst heq0; exact lt_irrefl _ hd0

private theorem ball_one_gt_two_equiv_two {b : Dyadic} (hb : 2 < b) :
    (ball (1 : PGame.{u}) (dyadicToPGame b)).Equiv (dyadicToPGame 2) := by
  rw [← dyadicToPGame_one]; refine simplicity_dyadic_cut (by decide) hb fun d' hd1 _ ↦ ?_
  have hbd2 : (dyadicToPGame (2 : Dyadic) : PGame.{u}).birthday = 2 := by
    change (dyadicToPGame ((2 : ℤ) : Dyadic) : PGame.{u}).birthday = 2
    rw [dyadicToPGame_intCast, birthday_intToPGame]; norm_num
  rw [hbd2]; by_contra hlt; push Not at hlt
  rw [show (2 : Ordinal.{u}) = 1 + 1 from one_add_one_eq_two.symm, Order.lt_add_one_iff] at hlt
  exact hd1.not_ge (dyadicToPGame_le_iff.mp ((le_toPGame_of_birthday_le hlt).trans
    (Ordinal.toPGame_one_equiv.le.trans (by rw [dyadicToPGame_one]))))

private theorem dyadic_rat_mul_zpow_of_measure_le (x : Dyadic) (p : ℕ) (hx : dyadicMeasure x ≤ p) :
    ∃ a : ℤ, x.toRat = (a : ℚ) * (2 : ℚ) ^ (-(p : ℤ)) := by
  cases x with
  | zero => exact ⟨0, by simp⟩
  | ofOdd nx kx _ =>
    have hkx : kx ≤ p := by rw [dyadicMeasure_ofOdd] at hx; omega
    obtain ⟨d, _⟩ : ∃ d : ℕ, (p : ℤ) - kx = d := ⟨((p : ℤ) - kx).toNat, by omega⟩
    refine ⟨nx * 2 ^ d, ?_⟩; rw [Dyadic.toRat_ofOdd_eq_mul_two_pow,
      show (2 : ℚ) ^ (-kx) = (2 : ℚ) ^ (d : ℤ) * (2 : ℚ) ^ (-(p : ℤ)) by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega]
    push_cast; rw [zpow_natCast, mul_assoc]

private theorem dyadic_ofOdd_pos_option_vals (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    Dyadic.ofIntWithPrec ((n - 1) / 2) p =
        Dyadic.ofOdd n (p + 1 : ℕ) hn - Dyadic.ofIntWithPrec 1 (p + 1) ∧
      Dyadic.ofIntWithPrec ((n + 1) / 2) p =
        Dyadic.ofOdd n (p + 1 : ℕ) hn + Dyadic.ofIntWithPrec 1 (p + 1) := by
  have hL : (2 : ℚ) * (((n - 1) / 2 : ℤ) : ℚ) = (n : ℚ) - 1 := by
    exact_mod_cast show 2 * ((n - 1) / 2) = n - 1 by omega
  have hR : (2 : ℚ) * (((n + 1) / 2 : ℤ) : ℚ) = (n : ℚ) + 1 := by
    exact_mod_cast show 2 * ((n + 1) / 2) = n + 1 by omega
  constructor <;> apply dyadic_eq_of_toRat
  · rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_sub,
      Dyadic.toRat_ofOdd_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      dyadic_zpow_step p, ← mul_assoc, mul_comm _ (2 : ℚ), hL]; push_cast; ring
  · rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_add,
      Dyadic.toRat_ofOdd_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      dyadic_zpow_step p, ← mul_assoc, mul_comm _ (2 : ℚ), hR]; push_cast; ring

private theorem dyadic_eq_ball_of_odd (x l r : Dyadic) (n : ℤ) (p : ℕ) (hn : n % 2 = 1)
    (hx : x = Dyadic.ofIntWithPrec n (p + 1)) (hl : l = x - Dyadic.ofIntWithPrec 1 (p + 1))
    (hr : r = x + Dyadic.ofIntWithPrec 1 (p + 1)) :
    (dyadicToPGame x : PGame.{u}) = ball (dyadicToPGame l) (dyadicToPGame r) := by
  subst hx hl hr
  have hodd : Dyadic.ofIntWithPrec n (p + 1) = Dyadic.ofOdd n (p + 1 : ℕ) hn := by
    apply dyadic_eq_of_toRat
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow]; simp
  rw [hodd, canonical_dyadic_eq_dyadicBall n p hn, dyadicBall_def]
  simp only [Nat.cast_add, Nat.cast_one, _root_.sub_eq_add_neg]; rfl

private theorem dyadic_odd_prec_eq_ball (A : ℤ) (P : ℕ) (hA : A % 2 = 1) :
    (dyadicToPGame (Dyadic.ofIntWithPrec A ((P + 1 : ℕ) : ℤ)) : PGame.{u}) =
      ball (dyadicToPGame (Dyadic.ofIntWithPrec ((A - 1) / 2) P))
        (dyadicToPGame (Dyadic.ofIntWithPrec ((A + 1) / 2) P)) := by
  have hodd : Dyadic.ofIntWithPrec A (P + 1) = Dyadic.ofOdd A (P + 1 : ℕ) hA := by
    apply dyadic_eq_of_toRat
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow]; simp
  obtain ⟨hL, hR⟩ := dyadic_ofOdd_pos_option_vals A P hA; rw [Nat.cast_add, Nat.cast_one]
  exact dyadic_eq_ball_of_odd _ _ _ A P hA rfl (hL.trans (by rw [← hodd]))
    (hR.trans (by rw [← hodd]))

private theorem ordinalSum_ball_equivModDom_ball {G c d l r : PGame.{u}}
    (hL : ∀ i : G.LeftMoves, G.moveLeft i ≤ l) (hR : ∀ j : G.RightMoves, r ≤ G.moveRight j)
    (hc : (G.ordinalSum c).Equiv l) (hd : (G.ordinalSum d).Equiv r) :
    (G.ordinalSum (ball c d)).EquivModDom (ball l r) := by
  rw [equivModDom_iff]
  refine ⟨forall_leftMoves_ordinalSum.mpr
      ⟨fun i ↦ ⟨default, by rw [ordinalSum_moveLeft_inl, ball_moveLeft]; exact hL i⟩,
       fun _ ↦ ⟨default, by
         rw [ordinalSum_moveLeft_inr, ball_moveLeft, ball_moveLeft]; exact hc.le⟩⟩,
    fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, by
      rw [ordinalSum_moveLeft_inr, ball_moveLeft, ball_moveLeft]; exact hc.ge⟩),
    forall_rightMoves_ordinalSum.mpr
      ⟨fun j ↦ ⟨default, by rw [ordinalSum_moveRight_inl, ball_moveRight]; exact hR j⟩,
       fun _ ↦ ⟨default, by
         rw [ordinalSum_moveRight_inr, ball_moveRight, ball_moveRight]; exact hd.ge⟩⟩,
    fun _ ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ⟨default, by
      rw [ordinalSum_moveRight_inr, ball_moveRight, ball_moveRight]; exact hd.le⟩)⟩

private theorem ball_ordinalSum_one_of_eq_right {G g b : PGame.{u}} [IsNumeric G]
    [Nonempty G.RightMoves] (hg : G.Equiv g) (hR : ∀ j : G.RightMoves, G.moveRight j = b) :
    (G.ordinalSum 1).EquivModDom (ball g b) := by
  refine (ordinalSum_one_equivModDom G).trans ?_
  rw [equivModDom_iff]; simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
  exact ⟨fun _ ↦ ⟨default, by rw [ball_moveLeft]; exact hg.le⟩,
    fun _ ↦ ⟨default, by rw [ball_moveLeft]; exact hg.ge⟩,
    fun j ↦ ⟨default, by rw [ball_moveRight, hR j]⟩,
    fun _ ↦ ⟨Classical.arbitrary G.RightMoves, by rw [ball_moveRight, hR _]⟩⟩

private theorem ball_ordinalSum_neg_one_of_eq_left {G a g : PGame.{u}} [IsNumeric G]
    [Nonempty G.LeftMoves] (hg : G.Equiv g) (hL : ∀ i : G.LeftMoves, G.moveLeft i = a) :
    (G.ordinalSum (-1)).EquivModDom (ball a g) := by
  refine (ordinalSum_neg_one_equivModDom G).trans ?_
  rw [equivModDom_iff]; simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
  exact ⟨fun i ↦ ⟨default, by rw [ball_moveLeft, hL i]⟩,
    fun _ ↦ ⟨Classical.arbitrary G.LeftMoves, by rw [ball_moveLeft, hL _]⟩,
    fun _ ↦ ⟨default, by rw [ball_moveRight]; exact hg.ge⟩,
    fun _ ↦ ⟨default, by rw [ball_moveRight]; exact hg.le⟩⟩

private theorem natToPGame_ordinalSum_one_equivModDom (m : ℕ) :
    ((natToPGame m).ordinalSum 1 : PGame.{u}).EquivModDom (natToPGame (m + 1)) := by
  cases m with
  | zero =>
    rw [natToPGame_zero, natToPGame_one]
    exact (Relabelling.zeroOrdinalSum (1 : PGame.{u})).equivModDom
  | succ n =>
    rw [equivModDom_iff]
    refine ⟨forall_leftMoves_ordinalSum.mpr
        ⟨fun _ ↦ ⟨default, by rw [ordinalSum_moveLeft_inl, natToPGame_succ_moveLeft,
            natToPGame_succ_moveLeft]; exact (natToPGame_lt_iff.mpr (Nat.lt_succ_self n)).le⟩,
         fun _ ↦ ⟨default, by rw [ordinalSum_moveLeft_inr, one_moveLeft, natToPGame_succ_moveLeft]
                              exact (ordinalSum_zero_equiv _).le⟩⟩,
      fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, by
        rw [ordinalSum_moveLeft_inr, one_moveLeft, natToPGame_succ_moveLeft]
        exact (ordinalSum_zero_equiv _).ge⟩),
      forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ j.elim, fun j' ↦ j'.elim⟩, fun j ↦ j.elim⟩

private theorem ball_neg_dyadic_equivModDom (a b g : Dyadic)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g)) :
    let G : PGame.{u} := ball (dyadicToPGame a) (dyadicToPGame b)
    let G' : PGame.{u} := ball (dyadicToPGame (-b)) (dyadicToPGame (-a))
    (-G).EquivModDom G' ∧ G.EquivModDom (-G') ∧ G'.Equiv (dyadicToPGame (-g)) := by
  intro G G'
  have hnegG : (-G).EquivModDom G' := by
    rw [show -G = ball (-dyadicToPGame b) (-dyadicToPGame a) from ball_neg _ _]
    exact ball_congr_equivModDom (dyadicToPGame_neg_equiv b).symm (dyadicToPGame_neg_equiv a).symm
  exact ⟨hnegG, by simpa only [neg_neg] using hnegG.neg,
    (hnegG.symm.equiv.trans hg.neg).trans (dyadicToPGame_neg_equiv g).symm⟩

private theorem ball_dyadic_ordinalSum_neg_eq_neg {a b g : Dyadic}
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    (k : ℤ) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum (intToPGame (-k))).Equiv
      (-((ball (dyadicToPGame (-b)) (dyadicToPGame (-a)) : PGame.{u}).ordinalSum
        (intToPGame k))) := by
  rw [neg_ordinalSum _ (intToPGame k), ← intToPGame_neg]
  exact ((ball_neg_dyadic_equivModDom a b g hg).2.1.ordinalSum_left _).equiv

private theorem pgame_ball_neg_gap_equiv (a b : PGame.{u}) :
    (-a - ball (-b) (-a)).Equiv (ball a b - a) := by
  rw [← ball_neg, PGame.sub_eq_add_neg, neg_neg, PGame.sub_eq_add_neg]; exact add_comm_equiv _ _

private theorem pgame_neg_ball_add_sub_equiv (a b x y : PGame.{u}) :
    (-(ball (-b) (-a) + x - y)).Equiv (ball a b - x + y) := by
  rw [← ball_neg, PGame.sub_eq_add_neg, PGame.neg_add, PGame.neg_add, neg_neg, neg_neg,
    PGame.sub_eq_add_neg]

private theorem ball_pgame_to_dyadic {a b : PGame.{u}} [IsShort a] [IsShort b]
    [IsNumeric a] [IsNumeric b] (hab : a < b) :
    ∃ da db dg : Dyadic, da < db ∧
      (ball a b).EquivModDom (ball (dyadicToPGame da) (dyadicToPGame db)) ∧
      (ball (dyadicToPGame da) (dyadicToPGame db) : PGame.{u}).Equiv (dyadicToPGame dg) ∧
      (ball a b).Equiv (dyadicToPGame dg) ∧ (b - ball a b).Equiv (dyadicToPGame (db - dg)) := by
  have _ : IsShort (ball a b) := ball_isShort a b
  have _ : IsNumeric (ball a b) := ball_isNumeric hab
  obtain ⟨da, hda, _⟩ := exists_dyadic_equiv_of_isShort_isNumeric a
  obtain ⟨db, hdb, _⟩ := exists_dyadic_equiv_of_isShort_isNumeric b
  obtain ⟨dg, hdg, _⟩ := exists_dyadic_equiv_of_isShort_isNumeric (ball a b)
  have hmod := ball_congr_equivModDom hda hdb
  exact ⟨da, db, dg, by rw [← dyadicToPGame_lt_iff.{u}]; exact (hda.lt_congr hdb).mp hab,
    hmod, hmod.symm.equiv.trans hdg, hdg,
    (hdb.sub_congr hdg).trans (dyadicToPGame_sub_equiv db dg).symm⟩

private theorem ball_ordinalSum_one_equivModDom {a b v : Dyadic} (hab : a < b)
    (hv : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame v)) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum 1).EquivModDom
      (ball (dyadicToPGame v) (dyadicToPGame b)) :=
  ball_ordinalSum_nat_equivModDom hab Nat.zero_lt_one (by
    simpa only [Nat.cast_one, sub_self, intToPGame_zero] using (ordinalSum_zero_equiv _).trans hv)

private theorem ball_ordinalSum_neg_one_equivModDom {a b v : Dyadic} (hab : a < b)
    (hv : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame v)) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum (-1)).EquivModDom
      (ball (dyadicToPGame a) (dyadicToPGame v)) := by
  rw [show (-1 : PGame.{u}) = intToPGame (-(1 : ℕ) : ℤ) by
    rw [intToPGame_neg, Nat.cast_one, intToPGame_one]]
  exact ball_ordinalSum_neg_nat_equivModDom hab Nat.zero_lt_one (by
    rw [show (-((1 - 1 : ℕ) : ℤ)) = 0 by omega, intToPGame_zero]
    exact (ordinalSum_zero_equiv _).trans hv)

/-! ### 1. Unit-Gap Special Cases -/

private theorem zpow_sub_sum_succ (p i : ℕ) :
    (2 : ℚ) ^ (-(p : ℤ)) - ∑ j : Fin i, (2 : ℚ) ^ (-((p + j.1 + 1 : ℕ) : ℤ)) =
      (2 : ℚ) ^ (-((p + i : ℕ) : ℤ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [sub_add_eq_sub_sub, ih, show ((p + (i + 1) : ℕ) : ℤ) = ((p + i + 1 : ℕ) : ℤ) by omega,
      dyadic_zpow_step (p + i)]; ring

private theorem sum_dyadic_pow_succ (p k : ℕ) :
    ∑ i : Fin k, Dyadic.ofIntWithPrec 1 (p + i.1 + 1) =
      Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + k) := by
  apply dyadic_eq_of_toRat
  rw [dyadic_toRat_sum, Dyadic.toRat_sub, dyadic_toRat_pow, dyadic_toRat_pow]
  have hsum := zpow_sub_sum_succ p k
  rw [show ∑ i : Fin k, (Dyadic.ofIntWithPrec 1 (p + i.1 + 1)).toRat =
      ∑ i : Fin k, (2 : ℚ) ^ (-((p + i.1 + 1 : ℕ) : ℤ)) from
    Finset.sum_congr rfl fun i _ ↦ by rw [dyadic_toRat_pow]; push_cast; rfl]
  push_cast at hsum ⊢; linarith

/-- **Right unit-gap special case.** If `ball a b` has dyadic value `g` with right gap
`b - g = 1 / 2^p` (`p : ℕ`), then `(ball a b) : k ≈ g + 1 / 2^p - 1 / 2^(p + k)` for every
`k : ℕ`. -/
theorem ordinalSum_nat_of_right_gap_pow {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    {p : ℕ} (hgap : b - g = Dyadic.ofIntWithPrec 1 p) (k : ℕ) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum (intToPGame k)).Equiv
      (dyadicToPGame (g + Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + k))) := by
  rcases k with _ | m
  · have h0 : g + Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + (0 : ℕ)) = g := by
      rw [Nat.cast_zero, add_zero, add_sub_cancel_right]
    rw [h0, Nat.cast_zero, intToPGame_zero]; exact (ordinalSum_zero_equiv _).trans hg
  · have hle : b - g ≤ 1 := by
      rw [hgap, ← Dyadic.toRat_le_toRat_iff, dyadic_toRat_one, dyadic_toRat_pow, zpow_neg,
        zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    let α : ℕ → ℕ := fun i ↦ p + i + 1
    have hα : ∀ i < m + 1, IsLeast {q : ℕ | 0 < q ∧
        (2 : ℚ) ^ (-(q : ℤ)) < (b - g).toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(α j.1 : ℤ))}
        (α i) := fun i _ ↦ by
      rw [hgap, dyadic_toRat_pow]
      simpa only [α] using
        (show IsLeast {q : ℕ | 0 < q ∧
            (2 : ℚ) ^ (-(q : ℤ)) < (2 : ℚ) ^ (-(p : ℤ)) -
              ∑ j : Fin i, (2 : ℚ) ^ (-((p + j.1 + 1 : ℕ) : ℤ))} (p + i + 1) from by
          rw [zpow_sub_sum_succ]
          refine ⟨⟨by omega, zpow_lt_zpow_right₀ (by norm_num) (by omega)⟩, fun q ⟨_, hlt⟩ ↦ ?_⟩
          by_contra hlt_q; push Not at hlt_q
          exact hlt.not_ge (zpow_le_zpow_right₀ (by norm_num) (by omega)))
    have hres := gameOsInteger_pos (Nat.succ_pos m) hab hg hle α hα
    rwa [show g + ∑ i : Fin (m + 1), Dyadic.ofIntWithPrec 1 (α i) =
        g + Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + (m + 1)) by
      have hsq := congrArg Dyadic.toRat (sum_dyadic_pow_succ p (m + 1))
      apply dyadic_eq_of_toRat; rw [Dyadic.toRat_add, Dyadic.toRat_sub, Dyadic.toRat_add]
      rw [Dyadic.toRat_sub] at hsq
      change g.toRat + (∑ i : Fin (m + 1), Dyadic.ofIntWithPrec 1 (p + i.1 + 1)).toRat = _
      rw [hsq]; push_cast; ring] at hres

/-- **Left unit-gap special case.** If `ball a b` has dyadic value `g` with left gap
`g - a = 1 / 2^p` (`p : ℕ`), then `(ball a b) : (-k) ≈ g - 1 / 2^p + 1 / 2^(p + k)` for every
`k : ℕ`. -/
theorem ordinalSum_neg_nat_of_left_gap_pow {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    {p : ℕ} (hgap : g - a = Dyadic.ofIntWithPrec 1 p) (k : ℕ) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum
      (intToPGame (-(k : ℤ)))).Equiv
      (dyadicToPGame (g - Dyadic.ofIntWithPrec 1 p + Dyadic.ofIntWithPrec 1 (p + k))) := by
  have hr := ordinalSum_nat_of_right_gap_pow.{u} (dyadic_neg_lt_neg hab)
    (ball_neg_dyadic_equivModDom a b g hg).2.2 ((dyadic_neg_sub_neg a g).trans hgap) k
  exact (ball_dyadic_ordinalSum_neg_eq_neg hg k).trans (hr.neg.trans (by
    rw [← show -(-g + Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + k)) =
        g - Dyadic.ofIntWithPrec 1 p + Dyadic.ofIntWithPrec 1 (p + k) by
      apply dyadic_eq_of_toRat
      simp only [Dyadic.toRat_neg, Dyadic.toRat_sub, Dyadic.toRat_add]; ring]
    exact (dyadicToPGame_neg_equiv _).symm))

/-- **Right unit-gap special case (short pre-game form).** If `a < b` are short numeric pre-games
and `b - ball a b ≈ 1 / 2^p` (`p : ℕ`), then `(ball a b) : k ≈ ball a b + 1 / 2^p - 1 / 2^(p + k)`
for every `k : ℕ`. -/
theorem ordinalSum_nat_of_right_gap_pow_pgame {a b : PGame.{u}} [IsShort a] [IsShort b]
    [IsNumeric a] [IsNumeric b] (hab : a < b) {p : ℕ}
    (hgap : (b - ball a b : PGame.{u}).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 1 p))) (k : ℕ) :
    ((ball a b).ordinalSum (intToPGame k)).Equiv
      (ball a b + dyadicToPGame (Dyadic.ofIntWithPrec 1 p) -
        dyadicToPGame (Dyadic.ofIntWithPrec 1 (p + k))) := by
  obtain ⟨da, db, dg, hdab, hmod, hd_g, hdg, hgap_eq⟩ := ball_pgame_to_dyadic hab
  have hr := ordinalSum_nat_of_right_gap_pow hdab hd_g
    (dyadicToPGame_equiv_iff.{u}.mp (hgap_eq.symm.trans hgap)) k
  exact ((hmod.ordinalSum_left _).equiv.trans hr).trans
    ((dyadicToPGame_sub_equiv _ _).trans (((dyadicToPGame_add_equiv _ _).trans
      (hdg.symm.add_congr (PGame.Equiv.refl _))).sub_congr (PGame.Equiv.refl _)))

/-- **Left unit-gap special case (short pre-game form).** If `a < b` are short numeric pre-games
and `ball a b - a ≈ 1 / 2^p` (`p : ℕ`), then
`(ball a b) : (-k) ≈ ball a b - 1 / 2^p + 1 / 2^(p + k)` for every `k : ℕ`. -/
theorem ordinalSum_neg_nat_of_left_gap_pow_pgame {a b : PGame.{u}} [IsShort a] [IsShort b]
    [IsNumeric a] [IsNumeric b] (hab : a < b) {p : ℕ}
    (hgap : (ball a b - a : PGame.{u}).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 1 p))) (k : ℕ) :
    ((ball a b).ordinalSum (intToPGame (-(k : ℤ)))).Equiv
      (ball a b - dyadicToPGame (Dyadic.ofIntWithPrec 1 p) +
        dyadicToPGame (Dyadic.ofIntWithPrec 1 (p + k))) := by
  have _ : IsNumeric (ball a b) := ball_isNumeric hab
  have hr := ordinalSum_nat_of_right_gap_pow_pgame (PGame.neg_lt_neg_iff.mpr hab)
    ((pgame_ball_neg_gap_equiv a b).trans hgap) k
  exact (show ((ball a b).ordinalSum (intToPGame (-(k : ℤ)))).Equiv
      (-((ball (-b) (-a)).ordinalSum (intToPGame k))) by
    rw [neg_ordinalSum, ball_neg, neg_neg, neg_neg, intToPGame_neg]).trans
    (hr.neg.trans (pgame_neg_ball_add_sub_equiv a b _ _))

/-- Counterexample showing that the right unit-gap formula `G : k ≈ G + 1 / 2^p - 1 / 2^(p + k)`
fails for negative integer exponents (`p = -2`): `G = {0 | 5}` has value `1` with right gap
`5 - 1 = 4 = 2^2`, yet `G : 1 ≈ 2` whereas `1 + 4 - 2 = 3 ≠ 2`. -/
theorem not_ordinalSum_nat_of_right_gap_neg_two :
    let G : PGame.{u} := ball 0 (dyadicToPGame 5)
    G.Equiv 1 ∧ (5 - 1 : Dyadic).toRat = (2 : ℚ) ^ (-((-2 : ℤ))) ∧
      (G.ordinalSum 1).Equiv (dyadicToPGame 2) ∧
      (1 : ℚ) + (2 : ℚ) ^ (-((-2 : ℤ))) - (2 : ℚ) ^ (-((-2 + 1 : ℤ))) ≠ 2 := by
  let G : PGame.{u} := ball 0 (dyadicToPGame 5)
  have hG1 : G.Equiv 1 := ball_zero_gt_one_equiv_one (by decide)
  have _ : IsNumeric G :=
    ball_isNumeric (by rw [← dyadicToPGame_zero, dyadicToPGame_lt_iff]; decide)
  refine ⟨hG1, by rw [show (5 - 1 : Dyadic) = 4 by decide]; norm_num; rfl,
    (ball_ordinalSum_one_of_eq_right hG1 (fun _ ↦ ball_moveRight _ _ _)).equiv.trans
      (ball_one_gt_two_equiv_two (by decide)), by norm_num⟩

/-! ### 2. Nonnegative Integer Base Formula and Worked Dyadic Examples -/

private theorem dyadic_ofOdd_nonpos_pos_eq_nat {n k : ℤ} (hn : n % 2 = 1) (hk : k ≤ 0)
    (hd : 0 < Dyadic.ofOdd n k hn) :
    ∃ m : ℕ, Dyadic.ofOdd n k hn = ((m + 1 : ℕ) : Dyadic) ∧
      (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}) = natToPGame (m + 1) := by
  have hd_eq : Dyadic.ofOdd n k hn = ((n * 2 ^ (-k).toNat : ℤ) : Dyadic) := by
    apply dyadic_eq_of_toRat; rw [Dyadic.toRat_ofOdd_eq_mul_two_pow, Dyadic.toRat_intCast,
      show (-k) = ((-k).toNat : ℤ) by omega, zpow_natCast]; push_cast; rfl
  have hzp : 0 < n * 2 ^ (-k).toNat := by
    have hq := Dyadic.toRat_lt_toRat_iff.mpr hd
    rw [hd_eq, dyadic_toRat_zero, Dyadic.toRat_intCast] at hq; exact_mod_cast hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n * 2 ^ (-k).toNat = ((m + 1 : ℕ) : ℤ) :=
    ⟨(n * 2 ^ (-k).toNat).toNat - 1, by omega⟩
  exact ⟨m, by rw [hd_eq, hm]; rfl,
    by rw [dyadicToPGame_ofOdd_nonpos n k hn hk, hm, intToPGame_ofNat]⟩

private theorem dyadicToPGame_pos_moveLeft {d : Dyadic} (hd : 0 < d) :
    Nonempty (dyadicToPGame d : PGame.{u}).LeftMoves ∧
      ∀ i : (dyadicToPGame d : PGame.{u}).LeftMoves,
        ∃ dL : Dyadic, (dyadicToPGame d : PGame.{u}).moveLeft i = dyadicToPGame dL ∧
          0 ≤ dL ∧ dL < d ∧ d ≤ 1 + dL := by
  cases d with
  | zero => exact absurd hd (lt_irrefl _)
  | ofOdd n k hn =>
    by_cases hk : k ≤ 0
    · obtain ⟨m, hm_d, hm_pg⟩ := dyadic_ofOdd_nonpos_pos_eq_nat.{u} hn hk hd
      refine ⟨⟨cast (congrArg LeftMoves hm_pg.symm) default⟩,
        fun i ↦ ⟨((m : ℤ) : Dyadic), ?_, ?_, ?_, ?_⟩⟩
      · revert i; rw [hm_pg]; exact fun j ↦ by
          rw [natToPGame_succ_moveLeft m j, ← intToPGame_ofNat, ← dyadicToPGame_intCast]
      · rw [← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_intCast]; positivity
      · exact dyadic_lt_of_toRat (by
          rw [hm_d, Dyadic.toRat_intCast, dyadic_toRat_natCast]; exact_mod_cast Nat.lt_succ_self m)
      · rw [hm_d, ← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_add, dyadic_toRat_one,
          dyadic_toRat_natCast, Dyadic.toRat_intCast]; push_cast; linarith
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
      have hn_pos : 0 < n := by
        have hq := Dyadic.toRat_lt_toRat_iff.mpr hd
        rw [dyadic_toRat_zero, Dyadic.toRat_ofOdd_eq_mul_two_pow] at hq
        exact_mod_cast pos_of_mul_pos_left hq (zpow_pos (by norm_num) _).le
      let dL : Dyadic := Dyadic.ofIntWithPrec ((n - 1) / 2) p
      have hdL_val := (dyadic_ofOdd_pos_option_vals n p hn).1
      refine ⟨⟨default⟩, fun i ↦ ⟨dL, dyadicToPGame_ofOdd_pos_moveLeft n p hn i,
        dyadic_ofIntWithPrec_nonneg p (by omega), ?_, ?_⟩⟩
      · apply dyadic_lt_of_toRat; dsimp only [dL]; rw [hdL_val, Dyadic.toRat_sub, dyadic_toRat_pow]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
        push_cast at hpos ⊢; linarith
      · rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_add, dyadic_toRat_one]; dsimp only [dL]
        rw [hdL_val, Dyadic.toRat_sub, dyadic_toRat_pow]
        have hle_half : (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) ≤ 1 / 2 :=
          (zpow_le_zpow_right₀ (by norm_num) (show (-((p + 1 : ℕ) : ℤ)) ≤ -1 by omega)).trans_eq
            (by norm_num); push_cast at hle_half ⊢; linarith

private theorem dyadicToPGame_pos_moveRight {d : Dyadic} (hd : 0 < d)
    (j : (dyadicToPGame d : PGame.{u}).RightMoves) :
    ∃ dR : Dyadic, (dyadicToPGame d : PGame.{u}).moveRight j = dyadicToPGame dR ∧
      0 ≤ dR ∧ d < dR := by
  cases d with
  | zero => exact absurd hd (lt_irrefl _)
  | ofOdd n k hn =>
    by_cases hk : k ≤ 0
    · obtain ⟨m, _, hm_pg⟩ := dyadic_ofOdd_nonpos_pos_eq_nat.{u} hn hk hd
      have hEmpty : IsEmpty (natToPGame (m + 1) : PGame.{u}).RightMoves := by infer_instance
      rw [hm_pg] at j; exact (hEmpty.false j).elim
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
      let dR : Dyadic := Dyadic.ofIntWithPrec ((n + 1) / 2) p
      have hlt : Dyadic.ofOdd n (p + 1 : ℕ) hn < dR := dyadic_lt_of_toRat (by
        dsimp only [dR]; rw [(dyadic_ofOdd_pos_option_vals n p hn).2, Dyadic.toRat_add,
          dyadic_toRat_pow]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
        push_cast at hpos ⊢; linarith)
      exact ⟨dR, dyadicToPGame_ofOdd_pos_moveRight n p hn j, (hd.trans hlt).le, hlt⟩

private theorem one_ordinalSum_dyadic_equiv_aux :
    ∀ o : Ordinal.{u}, ∀ d : Dyadic, (dyadicToPGame d : PGame.{u}).birthday = o → 0 ≤ d →
      ((1 : PGame.{u}).ordinalSum (dyadicToPGame d)).Equiv (dyadicToPGame (1 + d)) := by
  intro o
  refine WellFoundedLT.induction o (motive := fun o ↦ ∀ d : Dyadic,
    (dyadicToPGame d : PGame.{u}).birthday = o → 0 ≤ d →
      ((1 : PGame.{u}).ordinalSum (dyadicToPGame d)).Equiv (dyadicToPGame (1 + d)))
    fun o ih d hbd hd ↦ ?_
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rw [dyadicToPGame_zero, add_zero]
    exact (ordinalSum_zero_equiv 1).trans (by rw [dyadicToPGame_one])
  · have hsum_eq : (dyadicToPGame (1 + d) : PGame.{u}).Equiv (1 + dyadicToPGame d) := by
      simpa only [dyadicToPGame_one] using dyadicToPGame_add_equiv (1 : Dyadic) d
    let X : PGame.{u} := (1 : PGame.{u}).ordinalSum (dyadicToPGame d)
    let Y : PGame.{u} := 1 + dyadicToPGame d
    have hL_step : ∀ i : (dyadicToPGame d : PGame.{u}).LeftMoves,
        ∃ dL : Dyadic, dL < d ∧ d ≤ 1 + dL ∧
          (dyadicToPGame d : PGame.{u}).moveLeft i = dyadicToPGame dL ∧
          ((1 : PGame.{u}).ordinalSum (dyadicToPGame dL)).Equiv (1 + dyadicToPGame dL) := fun i ↦ by
      obtain ⟨dL, hdL_mv, hdL_nn, hdL_lt, hd_le1L⟩ := (dyadicToPGame_pos_moveLeft.{u} hd_pos).2 i
      exact ⟨dL, hdL_lt, hd_le1L, hdL_mv,
        (ih _ (by rw [← hbd, ← hdL_mv]; exact birthday_moveLeft_lt _ i) dL rfl hdL_nn).trans
          (by simpa only [dyadicToPGame_one] using dyadicToPGame_add_equiv (1 : Dyadic) dL)⟩
    have hR_step : ∀ j : (dyadicToPGame d : PGame.{u}).RightMoves,
        ∃ dR : Dyadic, d < dR ∧ (dyadicToPGame d : PGame.{u}).moveRight j = dyadicToPGame dR ∧
          ((1 : PGame.{u}).ordinalSum (dyadicToPGame dR)).Equiv (1 + dyadicToPGame dR) := fun j ↦ by
      obtain ⟨dR, hdR_mv, hdR_nn, hd_ltR⟩ := dyadicToPGame_pos_moveRight.{u} hd_pos j
      exact ⟨dR, hd_ltR, hdR_mv, (ih _ (by rw [← hbd, ← hdR_mv]; exact birthday_moveRight_lt _ j)
        dR rfl hdR_nn).trans (by
          simpa only [dyadicToPGame_one] using dyadicToPGame_add_equiv (1 : Dyadic) dR)⟩
    have hXY : X.Equiv Y := by
      refine equiv_iff_le_and_ge.mpr
        ⟨IsNumeric.le_iff_forall_lt.mpr ⟨forall_leftMoves_ordinalSum.mpr ⟨fun _ ↦ ?_, fun i ↦ ?_⟩,
            forall_rightMoves_add.mpr ⟨fun j ↦ j.elim, fun j ↦ ?_⟩⟩,
          IsNumeric.le_iff_forall_lt.mpr ⟨forall_leftMoves_add.mpr ⟨fun _ ↦ ?_, fun i ↦ ?_⟩,
            forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ j.elim, fun j ↦ ?_⟩⟩⟩
      · rw [ordinalSum_moveLeft_inl, one_moveLeft]
        exact zero_lt_one.trans_le ((add_zero_equiv 1).symm.le.trans (PGame.add_le_add_left
          (by rw [← dyadicToPGame_zero, dyadicToPGame_le_iff]; exact hd) 1))
      · obtain ⟨dL, hdL_lt, _, hdL_mv, hih⟩ := hL_step i; rw [ordinalSum_moveLeft_inr, hdL_mv]
        exact (hih.lt_congr (PGame.Equiv.refl Y)).mpr
          ((PGame.add_lt_add_iff_left 1).mpr (dyadicToPGame_lt_iff.mpr hdL_lt))
      · obtain ⟨dR, hd_ltR, hdR_mv, hih⟩ := hR_step j; rw [add_moveRight_inr, hdR_mv]
        exact ((PGame.Equiv.refl X).lt_congr hih.symm).mpr
          (ordinalSum_lt_ordinalSum_right (1 : PGame.{u}) (dyadicToPGame_lt_iff.mpr hd_ltR))
      · obtain ⟨i₀⟩ := (dyadicToPGame_pos_moveLeft.{u} hd_pos).1
        obtain ⟨dL, _, hd_le1L, hdL_mv, hih⟩ := hL_step i₀
        have hd_le_Xmv : (dyadicToPGame d : PGame.{u}) ≤
            X.moveLeft (toLeftMovesOrdinalSum.symm (Sum.inr i₀)) := by
          rw [ordinalSum_moveLeft_inr, hdL_mv]
          have h1dL : (1 + dyadicToPGame dL : PGame.{u}).Equiv (dyadicToPGame (1 + dL)) := by
            simpa only [dyadicToPGame_one] using (dyadicToPGame_add_equiv (1 : Dyadic) dL).symm
          exact (dyadicToPGame_le_iff.mpr hd_le1L).trans (h1dL.symm.trans hih.symm).le
        rw [add_moveLeft_inl, one_moveLeft]
        exact ((zero_add_equiv _).lt_congr (PGame.Equiv.refl X)).mpr
          (hd_le_Xmv.trans_lt (IsNumeric.moveLeft_lt X _))
      · obtain ⟨dL, hdL_lt, _, hdL_mv, hih⟩ := hL_step i; rw [add_moveLeft_inr, hdL_mv]
        exact (hih.symm.lt_congr (PGame.Equiv.refl X)).mpr
          (ordinalSum_lt_ordinalSum_right (1 : PGame.{u}) (dyadicToPGame_lt_iff.mpr hdL_lt))
      · obtain ⟨dR, hd_ltR, hdR_mv, hih⟩ := hR_step j; rw [ordinalSum_moveRight_inr, hdR_mv]
        exact ((PGame.Equiv.refl Y).lt_congr hih).mpr
          ((PGame.add_lt_add_iff_left 1).mpr (dyadicToPGame_lt_iff.mpr hd_ltR))
    exact hXY.trans hsum_eq.symm

/-- **Nonnegative integer base additivity.** For every `m : ℕ` and nonnegative dyadic `d ≥ 0`,
`(natToPGame m) : (dyadicToPGame d) ≈ dyadicToPGame (m + d)`. -/
theorem natToPGame_ordinalSum_equiv_add (m : ℕ) {d : Dyadic} (hd : 0 ≤ d) :
    ((natToPGame m).ordinalSum (dyadicToPGame d) : PGame.{u}).Equiv
      (dyadicToPGame ((m : Dyadic) + d)) := by
  rcases m with _ | k
  · rw [natToPGame_zero, show ((0 : ℕ) : Dyadic) = 0 from rfl, zero_add]
    exact zero_ordinalSum_equiv _
  · induction k generalizing d with
    | zero =>
      rw [natToPGame_one, show ((0 + 1 : ℕ) : Dyadic) = 1 from rfl]
      exact one_ordinalSum_dyadic_equiv_aux _ d rfl hd
    | succ k ih =>
      have hmod := (natToPGame_ordinalSum_one_equivModDom.{u} (k + 1)).symm.ordinalSum_left
        (dyadicToPGame d)
      have h1d := one_ordinalSum_dyadic_equiv_aux.{u} _ d rfl hd
      have ih' := ih (d := 1 + d) (by
        rw [← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_add, dyadic_toRat_one]
        have := Dyadic.toRat_le_toRat_iff.mpr hd; rw [dyadic_toRat_zero] at this; linarith)
      rw [show ((k + 1 : ℕ) : Dyadic) + (1 + d) = ((k + 1 + 1 : ℕ) : Dyadic) + d by
        apply dyadic_eq_of_toRat; simp only [Dyadic.toRat_add, dyadic_toRat_natCast,
          dyadic_toRat_one]; push_cast; ring] at ih'
      exact hmod.equiv.trans ((ordinalSum_assoc_equiv _ (1 : PGame.{u}) _).trans
        ((PGame.Equiv.ordinalSum_right _ h1d).trans ih'))

/-- **Unit dyadic ordinal-sum representation.** For every `q : ℕ`,
`dyadicToPGame (1 / 2^q) ≈ 1 : (-q)`. -/
theorem dyadic_unitFrac_eq_one_ordinalSum_neg (q : ℕ) :
    (dyadicToPGame (Dyadic.ofIntWithPrec 1 q) : PGame.{u}).Equiv
      ((1 : PGame).ordinalSum (intToPGame (-(q : ℤ)))) := by
  induction q with
  | zero =>
    rw [show (-(0 : ℕ) : ℤ) = 0 from rfl, intToPGame_zero,
      show Dyadic.ofIntWithPrec 1 (0 : ℕ) = 1 by decide, dyadicToPGame_one]
    exact (ordinalSum_zero_equiv 1).symm
  | succ m ih =>
    have hball := dyadic_eq_ball_of_odd.{u} (Dyadic.ofIntWithPrec 1 (m + 1)) 0
      (Dyadic.ofIntWithPrec 1 m) 1 m (by decide) rfl
      (by apply dyadic_eq_of_toRat; rw [dyadic_toRat_zero, Dyadic.toRat_sub, sub_self])
      (by apply dyadic_eq_of_toRat; rw [Dyadic.toRat_add, dyadic_toRat_pow, dyadic_toRat_pow,
        dyadic_zpow_step m]; push_cast; ring)
    rw [dyadicToPGame_zero] at hball
    have hstep : ((1 : PGame.{u}).ordinalSum (intToPGame (-((m : ℤ) + 1)))).EquivModDom
        (ball 0 ((1 : PGame.{u}).ordinalSum (intToPGame (-(m : ℤ))))) := by
      have hmL : IsEmpty (intToPGame (-((m : ℤ) + 1)) : PGame.{u}).LeftMoves := by
        rw [leftMoves_intToPGame_neg_natCast_succ]; infer_instance
      have hmR : (intToPGame (-((m : ℤ) + 1)) : PGame.{u}).RightMoves = PUnit := by
        rw [rightMoves_intToPGame_neg_natCast_succ]
      rw [equivModDom_iff]
      refine ⟨forall_leftMoves_ordinalSum.mpr ⟨fun _ ↦ ⟨default, by rw [ordinalSum_moveLeft_inl,
            one_moveLeft, ball_moveLeft]⟩, fun i' ↦ (hmL.false i').elim⟩,
        fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inl ⟨default, by rw [ordinalSum_moveLeft_inl,
          one_moveLeft, ball_moveLeft]⟩),
        forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ j.elim, fun _ ↦ ⟨default, by
          rw [ordinalSum_moveRight_inr, intToPGame_neg_natCast_succ_moveRight, ball_moveRight]⟩⟩,
        fun _ ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ⟨cast hmR.symm default, by
          rw [ordinalSum_moveRight_inr, intToPGame_neg_natCast_succ_moveRight, ball_moveRight]⟩)⟩
    rw [Nat.cast_add, Nat.cast_one, hball]
    exact (ball_congr_equivModDom (PGame.Equiv.refl 0) ih).equiv.trans hstep.symm.equiv

private theorem dyadic_odd_ordinalSum_one_info (a : ℤ) (p' : ℕ) (ha : a % 2 = 1) :
    let x : Dyadic := Dyadic.ofIntWithPrec a (p' + 1)
    ((dyadicToPGame x : PGame.{u}).ordinalSum 1).EquivModDom
        (ball (dyadicToPGame x) (dyadicToPGame (x + Dyadic.ofIntWithPrec 1 (p' + 1)))) ∧
      ((dyadicToPGame x : PGame.{u}).ordinalSum 1).Equiv
        (dyadicToPGame (x + Dyadic.ofIntWithPrec 1 (p' + 2))) := by
  intro x
  have hx_ball := dyadic_eq_ball_of_odd.{u} x _ _ a p' ha rfl rfl rfl
  have hsub : x - Dyadic.ofIntWithPrec 1 (p' + 1) < x + Dyadic.ofIntWithPrec 1 (p' + 1) := by
    apply dyadic_lt_of_toRat; rw [Dyadic.toRat_sub, Dyadic.toRat_add]
    have hpos : (0 : ℚ) < (Dyadic.ofIntWithPrec 1 (p' + 1)).toRat := by
      rw [← dyadic_toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (dyadic_pow_pos (p' + 1))
    linarith
  have hx_ball_eq : (ball (dyadicToPGame (x - Dyadic.ofIntWithPrec 1 (p' + 1)))
      (dyadicToPGame (x + Dyadic.ofIntWithPrec 1 (p' + 1))) : PGame.{u}).Equiv
      (dyadicToPGame x) := by rw [← hx_ball]
  refine ⟨by (conv_lhs => rw [hx_ball]); exact ball_ordinalSum_one_equivModDom hsub hx_ball_eq, ?_⟩
  rw [hx_ball]
  have hspec := ordinalSum_nat_of_right_gap_pow.{u} hsub hx_ball_eq
    (dyadic_add_sub_self x (Dyadic.ofIntWithPrec 1 (p' + 1))) 1
  rwa [Nat.cast_one, intToPGame_one, show ((p' + 1 : ℕ) : ℤ) = (p' : ℤ) + 1 by push_cast; rfl,
    show x + Dyadic.ofIntWithPrec 1 (p' + 1) - Dyadic.ofIntWithPrec 1 ((p' : ℤ) + 1 + 1) =
        x + Dyadic.ofIntWithPrec 1 (p' + 2) by
      rw [add_sub_assoc]; congr 1
      rw [show (p' : ℤ) + 1 + 1 = (((p' + 1) + 1 : ℕ) : ℤ) by omega,
        show (p' : ℤ) + 1 = ((p' + 1 : ℕ) : ℤ) by omega, dyadic_pow_sub_succ (p' + 1)]; congr 1]
    at hspec

/-- For any odd integer `a`, positive precision `p > 0`, and `q : ℕ`,
`(a / 2^p) : (1 / 2^q) ≈ a / 2^p + 1 / 2^(p + q + 1)`. -/
theorem example_unitFrac_ordinalSum_unitFrac (a : ℤ) {p : ℕ} (hp : 0 < p) (q : ℕ)
    (ha : a % 2 = 1) :
    ((dyadicToPGame (Dyadic.ofIntWithPrec a p)).ordinalSum
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 q)) : PGame.{u}).Equiv
      (dyadicToPGame (Dyadic.ofIntWithPrec a p + Dyadic.ofIntWithPrec 1 (p + q + 1))) := by
  obtain ⟨p', rfl⟩ : ∃ p' : ℕ, p = p' + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [show ((p' + 1 : ℕ) : ℤ) = (p' : ℤ) + 1 by push_cast; rfl,
    show (p' : ℤ) + 1 + (q : ℤ) + 1 = ((p' + 2 + q : ℕ) : ℤ) by omega]
  let x : Dyadic := Dyadic.ofIntWithPrec a (p' + 1)
  obtain ⟨hG1_mod, hG1_val⟩ := dyadic_odd_ordinalSum_one_info.{u} a p' ha
  have hstep1 := (Equiv.ordinalSum_right (dyadicToPGame x)
    (dyadic_unitFrac_eq_one_ordinalSum_neg.{u} q)).trans (ordinalSum_assoc_equiv _ 1 _).symm
  have hG2 := ordinalSum_neg_nat_of_left_gap_pow.{u} (by
    simpa only [show ((p' + 1 : ℕ) : ℤ) = (p' : ℤ) + 1 by push_cast; omega] using
      dyadic_lt_add_pow x (p' + 1)) (hG1_mod.symm.equiv.trans hG1_val) (dyadic_add_sub_self x _) q
  rw [show ((p' + 2 : ℕ) : ℤ) = (p' : ℤ) + 2 by omega,
    show x + Dyadic.ofIntWithPrec 1 (p' + 2) - Dyadic.ofIntWithPrec 1 (p' + 2) +
        Dyadic.ofIntWithPrec 1 ((p' + 2 : ℤ) + (q : ℤ)) =
        x + Dyadic.ofIntWithPrec 1 ((p' + 2 + q : ℕ) : ℤ) by rw [add_sub_cancel_right]; congr 2]
    at hG2
  exact hstep1.trans ((hG1_mod.ordinalSum_left (intToPGame (-(q : ℤ)))).equiv.trans hG2)

private theorem dyadic_one_sub_unitFrac_eq_ordinalSum {q : ℕ} (hq : 0 < q) :
    (dyadicToPGame (1 - Dyadic.ofIntWithPrec 1 q) : PGame.{u}).Equiv
      ((1 : PGame).ordinalSum ((-1 : PGame).ordinalSum (intToPGame (q - 1)))) := by
  have hassoc := (ordinalSum_assoc_equiv (1 : PGame.{u}) (-1) (intToPGame (q - 1))).symm
  have h1m1_mod : ((1 : PGame.{u}).ordinalSum (-1)).EquivModDom (ball 0 1) := by
    refine (ordinalSum_neg_one_equivModDom (1 : PGame.{u})).trans ?_
    rw [equivModDom_iff]; simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
    exact ⟨fun i ↦ ⟨default, by rw [one_moveLeft i, ball_moveLeft]⟩,
      fun _ ↦ ⟨default, by rw [one_moveLeft default, ball_moveLeft]⟩,
      fun _ ↦ ⟨default, by rw [ball_moveRight]⟩, fun _ ↦ ⟨default, by rw [ball_moveRight]⟩⟩
  have hres := ordinalSum_nat_of_right_gap_pow (a := 0) (b := 1) (g := Dyadic.ofIntWithPrec 1 1)
    (by decide) (by rw [← dyadic_eq_ball_of_odd.{u} (Dyadic.ofIntWithPrec 1 1) 0 1 1 0 (by decide)
      (by decide) (by decide) (by decide)]) (p := 1) (by decide) (q - 1)
  rw [dyadicToPGame_zero, dyadicToPGame_one, Nat.cast_one,
    show (1 : ℤ) + ((q - 1 : ℕ) : ℤ) = ((1 + (q - 1) : ℕ) : ℤ) by omega,
    show Dyadic.ofIntWithPrec 1 1 + Dyadic.ofIntWithPrec 1 1 -
        Dyadic.ofIntWithPrec 1 ((1 + (q - 1) : ℕ) : ℤ) = 1 - Dyadic.ofIntWithPrec 1 q by
      rw [show Dyadic.ofIntWithPrec 1 1 + Dyadic.ofIntWithPrec 1 1 = (1 : Dyadic) by decide,
        show ((1 + (q - 1) : ℕ) : ℤ) = (q : ℤ) by omega],
    show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega] at hres
  exact ((hassoc.trans (h1m1_mod.ordinalSum_left _).equiv).trans hres).symm

/-- For any odd integer `a`, positive precision `p > 0`, and `q : ℕ`,
`(a / 2^p) : (1 - 1 / 2^q) ≈ a / 2^p + 1 / 2^(p + 1) - 1 / 2^(p + q + 1)`. -/
theorem example_oddFrac_ordinalSum_one_sub_unitFrac (a : ℤ) {p : ℕ} (hp : 0 < p) (q : ℕ)
    (ha : a % 2 = 1) :
    ((dyadicToPGame (Dyadic.ofIntWithPrec a p)).ordinalSum
      (dyadicToPGame (1 - Dyadic.ofIntWithPrec 1 q)) : PGame.{u}).Equiv
      (dyadicToPGame (Dyadic.ofIntWithPrec a p + Dyadic.ofIntWithPrec 1 (p + 1) -
        Dyadic.ofIntWithPrec 1 (p + q + 1))) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [show Dyadic.ofIntWithPrec 1 (0 : ℕ) = 1 by decide, sub_self, dyadicToPGame_zero,
      Nat.cast_zero, add_zero, add_sub_cancel_right]
    exact ordinalSum_zero_equiv _
  obtain ⟨p', rfl⟩ : ∃ p' : ℕ, p = p' + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [show ((p' + 1 : ℕ) : ℤ) = (p' : ℤ) + 1 by push_cast; rfl,
    show (p' : ℤ) + 1 + 1 = (p' : ℤ) + 2 by omega,
    show (p' : ℤ) + 1 + (q : ℤ) + 1 = ((p' + 3 + (q - 1) : ℕ) : ℤ) by omega]
  let x : Dyadic := Dyadic.ofIntWithPrec a (p' + 1)
  obtain ⟨hG1_mod, hG1_val⟩ := dyadic_odd_ordinalSum_one_info.{u} a p' ha
  have hassoc1 := (Equiv.ordinalSum_right (dyadicToPGame x)
    (dyadic_one_sub_unitFrac_eq_ordinalSum.{u} hq)).trans
      ((ordinalSum_assoc_equiv _ 1 _).symm.trans (ordinalSum_assoc_equiv _ (-1) _).symm)
  have hsub2 : x < x + Dyadic.ofIntWithPrec 1 (p' + 1) := by
    simpa only [show ((p' + 1 : ℕ) : ℤ) = (p' : ℤ) + 1 by push_cast; omega] using
      dyadic_lt_add_pow x (p' + 1)
  have hB2_mod := (hG1_mod.ordinalSum_left (-1 : PGame.{u})).trans
    (ball_ordinalSum_neg_one_equivModDom hsub2 (hG1_mod.symm.equiv.trans hG1_val))
  have hG2_val : (((dyadicToPGame x : PGame.{u}).ordinalSum 1).ordinalSum (-1)).Equiv
      (dyadicToPGame (x + Dyadic.ofIntWithPrec 1 (p' + 3))) := by
    have hspec := ordinalSum_neg_nat_of_left_gap_pow.{u} hsub2
      (hG1_mod.symm.equiv.trans hG1_val) (dyadic_add_sub_self x _) 1
    rw [show (-(1 : ℕ) : ℤ) = -1 by rfl, intToPGame_neg, intToPGame_one,
      show ((p' + 2 : ℕ) : ℤ) = (p' : ℤ) + 2 by omega, Nat.cast_one,
      show x + Dyadic.ofIntWithPrec 1 (p' + 2) - Dyadic.ofIntWithPrec 1 (p' + 2) +
          Dyadic.ofIntWithPrec 1 ((p' : ℤ) + 2 + 1) = x + Dyadic.ofIntWithPrec 1 (p' + 3) by
        rw [add_sub_cancel_right]; congr 2] at hspec
    exact ((hG1_mod.ordinalSum_left (-1 : PGame.{u})).equiv).trans hspec
  have hG3 := ordinalSum_nat_of_right_gap_pow.{u} (by
    simpa only [show ((p' + 2 : ℕ) : ℤ) = (p' : ℤ) + 2 by push_cast; omega] using
      dyadic_lt_add_pow x (p' + 2)) (hB2_mod.symm.equiv.trans hG2_val) (by
      rw [add_sub_add_left_eq_sub, show (p' : ℤ) + 2 = ((p' + 2 : ℕ) : ℤ) by omega,
        show (p' : ℤ) + 3 = (((p' + 2) + 1 : ℕ) : ℤ) by omega, dyadic_pow_sub_succ (p' + 2)])
    (q - 1)
  rw [show ((p' + 3 : ℕ) : ℤ) = (p' : ℤ) + 3 by omega,
    show (p' : ℤ) + 3 + ((q - 1 : ℕ) : ℤ) = ((p' + 3 + (q - 1) : ℕ) : ℤ) by omega,
    show x + Dyadic.ofIntWithPrec 1 (p' + 3) + Dyadic.ofIntWithPrec 1 (p' + 3) -
        Dyadic.ofIntWithPrec 1 ((p' + 3 + (q - 1) : ℕ) : ℤ) =
        x + Dyadic.ofIntWithPrec 1 (p' + 2) -
          Dyadic.ofIntWithPrec 1 ((p' + 3 + (q - 1) : ℕ) : ℤ) by
      rw [add_assoc x, show Dyadic.ofIntWithPrec 1 (p' + 3) + Dyadic.ofIntWithPrec 1 (p' + 3) =
          Dyadic.ofIntWithPrec 1 (p' + 2) by
        apply dyadic_eq_of_toRat; rw [Dyadic.toRat_add, dyadic_toRat_pow, dyadic_toRat_pow,
          show (p' : ℤ) + 3 = ((p' + 2 + 1 : ℕ) : ℤ) by omega,
          show (p' : ℤ) + 2 = ((p' + 2 : ℕ) : ℤ) by omega, dyadic_zpow_step (p' + 2)]; ring],
    show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega] at hG3
  exact hassoc1.trans ((hB2_mod.ordinalSum_left (intToPGame (q - 1))).equiv.trans hG3)

/-! ### 3. Balanced Ordinal Sum Theorem -/

private theorem dyadicBall_neg_pow_eq_ball (n : Dyadic) (p : ℕ) :
    (dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) =
      ball (dyadicToPGame (n - Dyadic.ofIntWithPrec 1 p))
        (dyadicToPGame (n + Dyadic.ofIntWithPrec 1 p)) := by
  rw [dyadicBall_def, show n + -Dyadic.ofIntWithPrec 1 p = n - Dyadic.ofIntWithPrec 1 p from rfl,
    sub_neg_eq_add]

private theorem ordinalSum_dyadic_unit_interval_aux {G : PGame.{u}} {n : Dyadic} {p : ℕ}
    (hn_meas : dyadicMeasure n ≤ p) (hG0 : G.Equiv (dyadicToPGame n))
    (hG1 : (G.ordinalSum 1).Equiv (dyadicToPGame (n + Dyadic.ofIntWithPrec 1 (p + 1))))
    (hGL : ∀ i : G.LeftMoves, G.moveLeft i ≤ dyadicToPGame n)
    (hGR : ∀ j : G.RightMoves, dyadicToPGame (n + Dyadic.ofIntWithPrec 1 (p + 1)) ≤ G.moveRight j)
    (q : ℕ) {a : ℤ} (ha0 : 0 ≤ a) (ha1 : a ≤ 2 ^ q) :
    (G.ordinalSum (dyadicToPGame (Dyadic.ofIntWithPrec a q))).Equiv
      (dyadicToPGame (n + Dyadic.ofIntWithPrec a (p + q + 1))) := by
  have hz_step : ∀ r : ℕ, (G.ordinalSum (dyadicToPGame (Dyadic.ofIntWithPrec 0 r))).Equiv
      (dyadicToPGame (n + Dyadic.ofIntWithPrec 0 (p + r + 1))) := fun r ↦ by
    rw [dyadic_ofIntWithPrec_zero, dyadic_ofIntWithPrec_zero, add_zero, dyadicToPGame_zero]
    exact (ordinalSum_zero_equiv G).trans hG0
  have htop_step : ∀ r : ℕ, (G.ordinalSum (dyadicToPGame (Dyadic.ofIntWithPrec (2 ^ r) r))).Equiv
      (dyadicToPGame (n + Dyadic.ofIntWithPrec (2 ^ r) (p + r + 1))) := fun r ↦ by
    rw [dyadic_ofIntWithPrec_two_pow, dyadicToPGame_one,
      show (p : ℤ) + (r : ℤ) + 1 = (r : ℤ) + ((p : ℤ) + 1) by ring,
      dyadic_ofIntWithPrec_two_pow_shift r ((p : ℤ) + 1)]
    exact hG1
  induction q generalizing a with
  | zero =>
    rcases (show a = 0 ∨ a = 2 ^ 0 by norm_num at ha1 ⊢; omega) with rfl | rfl
    · exact hz_step 0
    · exact htop_step 0
  | succ q ih =>
    by_cases ha_z : a = 0
    · subst ha_z; exact hz_step (q + 1)
    · by_cases ha_top : a = 2 ^ (q + 1)
      · subst ha_top; exact htop_step (q + 1)
      · have hpow_step : (2 : ℤ) ^ (q + 1) = 2 * 2 ^ q := by ring
        rcases Int.emod_two_eq_zero_or_one a with ha_even | ha_odd
        · let k : ℤ := a / 2
          rw [show a = 2 * k by omega, show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by push_cast; rfl,
            dyadic_ofIntWithPrec_two_mul k q,
            show (p : ℤ) + ((q : ℤ) + 1) + 1 = ((p : ℤ) + (q : ℤ) + 1) + 1 by ring,
            dyadic_ofIntWithPrec_two_mul k ((p : ℤ) + (q : ℤ) + 1)]
          exact ih (by omega) (by omega)
        · let b : ℤ := (a - 1) / 2; let c : ℤ := (a + 1) / 2
          have hb0 : 0 ≤ b := by omega
          have hc1 : c ≤ 2 ^ q := by omega
          have hmod_step : (G.ordinalSum
              (dyadicToPGame (Dyadic.ofIntWithPrec a ((q + 1 : ℕ) : ℤ)))).EquivModDom
              (ball (dyadicToPGame (n + Dyadic.ofIntWithPrec b (p + q + 1)))
                (dyadicToPGame (n + Dyadic.ofIntWithPrec c (p + q + 1)))) := by
            rw [dyadic_odd_prec_eq_ball a q ha_odd]
            refine ordinalSum_ball_equivModDom_ball (fun i ↦ (hGL i).trans ?_)
              (fun j ↦ ?_) (ih hb0 (by omega)) (ih (by omega) hc1)
            · rw [dyadicToPGame_le_iff, ← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_add]
              have hb_nn := Dyadic.toRat_le_toRat_iff.mpr
                (dyadic_ofIntWithPrec_nonneg ((p : ℤ) + (q : ℤ) + 1) hb0)
              rw [dyadic_toRat_zero] at hb_nn; linarith
            · refine (dyadicToPGame_le_iff.mpr ?_).trans (hGR j)
              rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_add, Dyadic.toRat_add,
                Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, dyadic_toRat_pow]
              have h1 : (c : ℚ) * (2 : ℚ) ^ (-((p : ℤ) + (q : ℤ) + 1)) ≤
                  ((2 ^ q : ℤ) : ℚ) * (2 : ℚ) ^ (-((p : ℤ) + (q : ℤ) + 1)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (zpow_pos (by norm_num) _).le
              have h2 : ((2 ^ q : ℤ) : ℚ) * (2 : ℚ) ^ (-((p : ℤ) + (q : ℤ) + 1)) =
                  (2 : ℚ) ^ (-((p : ℤ) + 1)) := by
                push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
                congr 1; omega
              linarith
          obtain ⟨kn, hkn⟩ := dyadic_rat_mul_zpow_of_measure_le n p hn_meas
          let N : ℤ := kn * 2 ^ (q + 2) + a
          have hN_odd : N % 2 = 1 := odd_add_mul_two_pow kn a (q + 2) (by omega) ha_odd
          have hNL : (N - 1) / 2 = kn * 2 ^ (q + 1) + b := by
            rw [show N - 1 = 2 * (kn * 2 ^ (q + 1)) + (a - 1) by dsimp only [N]; ring]; omega
          have hNR : (N + 1) / 2 = kn * 2 ^ (q + 1) + c := by
            rw [show N + 1 = 2 * (kn * 2 ^ (q + 1)) + (a + 1) by dsimp only [N]; ring]; omega
          rw [show (p : ℤ) + ((q + 1 : ℕ) : ℤ) + 1 = ((p + (q + 2) : ℕ) : ℤ) by push_cast; ring,
            dyadic_add_ofIntWithPrec n (q + 2) hkn a,
            show ((p + (q + 2) : ℕ) : ℤ) = (((p + (q + 1)) + 1 : ℕ) : ℤ) by push_cast; ring,
            dyadic_odd_prec_eq_ball N (p + (q + 1)) hN_odd, hNL, hNR,
            ← dyadic_add_ofIntWithPrec n (q + 1) hkn b,
            ← dyadic_add_ofIntWithPrec n (q + 1) hkn c,
            show ((p + (q + 1) : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) + 1 by push_cast; ring]
          exact hmod_step.equiv

private theorem balancedOSNumber_case1_aux {n : Dyadic} {p : ℕ}
    (hbal : IsBalancedGame (dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}))
    (q : ℕ) {a : ℤ} (ha0 : 0 ≤ a) (ha1 : a ≤ 2 ^ q) :
    ((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
      (dyadicToPGame (Dyadic.ofIntWithPrec a q))).Equiv
      (dyadicToPGame (n + Dyadic.ofIntWithPrec a (p + q + 1))) := by
  let r : Dyadic := Dyadic.ofIntWithPrec 1 p
  have hr_pos : (0 : ℚ) < r.toRat := by
    rw [← dyadic_toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (dyadic_pow_pos p)
  have hlt : n - r < n + r :=
    dyadic_lt_of_toRat (by rw [Dyadic.toRat_sub, Dyadic.toRat_add]; linarith)
  have hB0 := dyadicBall_equiv_of_balanced (dyadic_neg_pow_lt_zero p) hbal
  have hB_ball : (ball (dyadicToPGame (n - r)) (dyadicToPGame (n + r)) : PGame.{u}).Equiv
      (dyadicToPGame n) := by rwa [← dyadicBall_neg_pow_eq_ball]
  have hB1 : ((dyadicBall n (-r) : PGame.{u}).ordinalSum 1).Equiv
      (dyadicToPGame (n + Dyadic.ofIntWithPrec 1 (p + 1))) := by
    have h1 := ordinalSum_nat_of_right_gap_pow.{u} hlt hB_ball (dyadic_add_sub_self n r) 1
    rw [Nat.cast_one, intToPGame_one, ← dyadicBall_neg_pow_eq_ball, add_sub_assoc,
      show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by push_cast; rfl, dyadic_pow_sub_succ p] at h1
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  refine ordinalSum_dyadic_unit_interval_aux (canonical_radius_grid hbal) hB0 hB1
    (fun i ↦ ?_) (fun j ↦ ?_) q ha0 ha1
  · rw [dyadicBall_moveLeft, dyadicToPGame_le_iff, ← Dyadic.toRat_le_toRat_iff,
      Dyadic.toRat_add, Dyadic.toRat_neg]; linarith
  · rw [dyadicBall_moveRight, sub_neg_eq_add, dyadicToPGame_le_iff,
      ← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_add, Dyadic.toRat_add, dyadic_toRat_pow,
      dyadic_toRat_pow]
    linarith [zpow_le_zpow_right₀ (a := (2 : ℚ)) (by norm_num)
      (show -((p : ℤ) + 1) ≤ -(p : ℤ) by omega)]

private theorem balancedOSNumber_case2_aux {n : Dyadic} {p : ℕ}
    (hbal : IsBalancedGame (dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}))
    (k q : ℕ) {a : ℤ} (ha0 : 0 ≤ a) (ha1 : a ≤ 2 ^ q) :
    ((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
      (dyadicToPGame (((k + 1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv
      (dyadicToPGame (n + Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + (k + 1 : ℕ)) +
        Dyadic.ofIntWithPrec a (p + (k + 1 : ℕ) + q + 1))) := by
  let r : Dyadic := Dyadic.ofIntWithPrec 1 p
  let m : ℕ := k + 1
  let n' : Dyadic := n + r - Dyadic.ofIntWithPrec 1 (p + m)
  have hsub_add := natToPGame_ordinalSum_equiv_add.{u} m (dyadic_ofIntWithPrec_nonneg q ha0)
  have hassoc : ((dyadicBall n (-r) : PGame.{u}).ordinalSum
      (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv
      (((dyadicBall n (-r) : PGame.{u}).ordinalSum (intToPGame m)).ordinalSum
        (dyadicToPGame (Dyadic.ofIntWithPrec a q))) := by
    rw [intToPGame_ofNat]
    exact (Equiv.ordinalSum_right _ hsub_add.symm).trans (ordinalSum_assoc_equiv _ _ _).symm
  have hr_pos : (0 : ℚ) < r.toRat := by
    rw [← dyadic_toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (dyadic_pow_pos p)
  have hlt : n - r < n + r :=
    dyadic_lt_of_toRat (by rw [Dyadic.toRat_sub, Dyadic.toRat_add]; linarith)
  have hB_eq : (ball (dyadicToPGame (n - r)) (dyadicToPGame (n + r)) : PGame.{u}).Equiv
      (dyadicToPGame n) := by
    rw [← dyadicBall_neg_pow_eq_ball]
    exact dyadicBall_equiv_of_balanced (dyadic_neg_pow_lt_zero p) hbal
  have hv_k := ordinalSum_nat_of_right_gap_pow.{u} hlt hB_eq (dyadic_add_sub_self n r) k
  have hm_mod : ((dyadicBall n (-r) : PGame.{u}).ordinalSum (intToPGame m)).EquivModDom
      (dyadicBall n' (-Dyadic.ofIntWithPrec 1 ((p + m : ℕ) : ℤ))) := by
    rw [dyadicBall_neg_pow_eq_ball n p, dyadicBall_neg_pow_eq_ball n' (p + m)]
    have hmod_raw := ball_ordinalSum_nat_equivModDom.{u} (k := m) hlt (Nat.succ_pos k)
      (by rw [show ((m : ℤ) - 1) = (k : ℤ) by dsimp only [m]; omega]; exact hv_k)
    have hL_eq : n' - Dyadic.ofIntWithPrec 1 ((p + m : ℕ) : ℤ) =
        n + r - Dyadic.ofIntWithPrec 1 (p + k) := by
      dsimp only [n', m]; apply dyadic_eq_of_toRat
      rw [Dyadic.toRat_sub, Dyadic.toRat_sub, Dyadic.toRat_sub, dyadic_toRat_pow, dyadic_toRat_pow,
        dyadic_toRat_pow, show (p : ℤ) + ((k + 1 : ℕ) : ℤ) = ((p + k + 1 : ℕ) : ℤ) by omega,
        show ((p + (k + 1) : ℕ) : ℤ) = ((p + k + 1 : ℕ) : ℤ) by omega,
        show (p : ℤ) + (k : ℤ) = ((p + k : ℕ) : ℤ) by omega, dyadic_zpow_step (p + k)]; ring
    have hR_eq : n' + Dyadic.ofIntWithPrec 1 ((p + m : ℕ) : ℤ) = n + r := by
      dsimp only [n']; rw [show ((p + m : ℕ) : ℤ) = (p : ℤ) + (m : ℤ) by push_cast; rfl,
        sub_add_cancel]
    rw [hL_eq, hR_eq]; exact hmod_raw
  have hbal' : IsBalancedGame (dyadicBall n' (-Dyadic.ofIntWithPrec 1 ((p + m : ℕ) : ℤ)) :
      PGame.{u}) := by
    obtain ⟨kn, hkn⟩ := (dyadicBall_isBalanced_pow_iff.{u} n p).mp hbal
    refine (dyadicBall_isBalanced_pow_iff.{u} n' (p + m)).mpr ⟨(kn + 1) * 2 ^ m - 1, ?_⟩
    dsimp only [n', r]
    rw [Dyadic.toRat_sub, Dyadic.toRat_add, hkn, dyadic_toRat_pow, dyadic_toRat_pow,
      show (p : ℤ) + (m : ℤ) = ((p + m : ℕ) : ℤ) by omega,
      show (2 : ℚ) ^ (-(p : ℤ)) = (2 : ℚ) ^ (m : ℤ) * (2 : ℚ) ^ (-((p + m : ℕ) : ℤ)) by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega, zpow_natCast]
    push_cast; ring
  have hc1 := balancedOSNumber_case1_aux.{u} hbal' q ha0 ha1
  rw [show n' + Dyadic.ofIntWithPrec a (((p + m : ℕ) : ℤ) + (q : ℤ) + 1) =
      n + r - Dyadic.ofIntWithPrec 1 (p + m) + Dyadic.ofIntWithPrec a (p + m + q + 1) by
    dsimp only [n']; congr 2] at hc1
  exact hassoc.trans ((hm_mod.ordinalSum_left _).equiv.trans hc1)

/-- **Balanced Ordinal Sum Theorem (nonnegative subordinate).** If `dyadicBall n (-1 / 2^p)`
(`p : ℕ`) is balanced, `m q : ℕ`, and either `0 < a < 2^q` is odd or `a = 0`, then
`dyadicBall n (-1 / 2^p) : (m + a / 2^q) ≈ n + 1 / 2^p - 1 / 2^(p + m) + a / 2^(p + m + q + 1)`. -/
theorem balancedOSNumber_nonneg {n : Dyadic} {p : ℕ}
    (hbal : IsBalancedGame (dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}))
    (m q : ℕ) {a : ℤ} (ha : (0 < a ∧ a < 2 ^ q ∧ a % 2 = 1) ∨ a = 0) :
    ((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
      (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv
      (dyadicToPGame (n + Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + m) +
        Dyadic.ofIntWithPrec a (p + m + q + 1))) := by
  have ha0 : 0 ≤ a := ha.elim (fun h ↦ h.1.le) (fun h ↦ by omega)
  have ha1 : a ≤ 2 ^ q := ha.elim (fun h ↦ h.2.1.le) (fun h ↦ by subst h; positivity)
  rcases m with _ | k
  · rw [show ((0 : ℕ) : Dyadic) = 0 from rfl, zero_add, Nat.cast_zero, add_zero,
      add_sub_cancel_right]
    exact balancedOSNumber_case1_aux hbal q ha0 ha1
  · exact balancedOSNumber_case2_aux hbal k q ha0 ha1

/-- **Balanced Ordinal Sum Theorem.** If `dyadicBall n (-1 / 2^p)` (`p : ℕ`) is balanced,
`m q : ℕ`, either `0 < a < 2^q` is odd or `a = 0`, and `0 < m + a / 2^q`, then
`dyadicBall n (-1 / 2^p) : (m + a / 2^q) ≈ n + 1 / 2^p - 1 / 2^(p + m) + a / 2^(p + m + q + 1)`. -/
theorem balancedOSNumber {n : Dyadic} {p : ℕ}
    (hbal : IsBalancedGame (dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}))
    (m q : ℕ) {a : ℤ} (ha : (0 < a ∧ a < 2 ^ q ∧ a % 2 = 1) ∨ a = 0)
    (hpos : (0 : Dyadic) < (m : Dyadic) + Dyadic.ofIntWithPrec a q) :
    ((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
      (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv
      (dyadicToPGame (n + Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + m) +
        Dyadic.ofIntWithPrec a (p + m + q + 1))) := by
  rcases m with _ | k
  · have ha_ne : a ≠ 0 := fun ha0 ↦ by
      rw [ha0, show ((0 : ℕ) : Dyadic) = 0 from rfl, zero_add, dyadic_ofIntWithPrec_zero] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨ha_pos, ha_lt, _⟩ := ha.resolve_right ha_ne
    rw [show ((0 : ℕ) : Dyadic) = 0 from rfl, zero_add, Nat.cast_zero, add_zero,
      add_sub_cancel_right]
    exact balancedOSNumber_case1_aux hbal q ha_pos.le ha_lt.le
  · exact balancedOSNumber_case2_aux hbal k q (ha.elim (fun h ↦ h.1.le) (fun h ↦ by omega))
      (ha.elim (fun h ↦ h.2.1.le) (fun h ↦ by subst h; positivity))

/-- **Balanced Ordinal Sum Theorem (nonpositive subordinate).** If `dyadicBall n (-1 / 2^p)`
(`p : ℕ`) is balanced, `m q : ℕ`, and either `0 < a < 2^q` is odd or `a = 0`, then
`dyadicBall n (-1 / 2^p) : -(m + a / 2^q) ≈ n - 1 / 2^p + 1 / 2^(p + m) - a / 2^(p + m + q + 1)`.
-/
theorem balancedOSNumber_neg {n : Dyadic} {p : ℕ}
    (hbal : IsBalancedGame (dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}))
    (m q : ℕ) {a : ℤ} (ha : (0 < a ∧ a < 2 ^ q ∧ a % 2 = 1) ∨ a = 0) :
    ((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
      (dyadicToPGame (-((m : Dyadic) + Dyadic.ofIntWithPrec a q)))).Equiv
      (dyadicToPGame (n - Dyadic.ofIntWithPrec 1 p + Dyadic.ofIntWithPrec 1 (p + m) -
        Dyadic.ofIntWithPrec a (p + m + q + 1))) := by
  let r : Dyadic := Dyadic.ofIntWithPrec 1 p
  let d : Dyadic := (m : Dyadic) + Dyadic.ofIntWithPrec a q
  have hrel_neg := (dyadicBall_neg_relabelling.{u} n (-r)).equivModDom
  have hB_mod : (dyadicBall n (-r) : PGame.{u}).EquivModDom (-(dyadicBall (-n) (-r))) := by
    simpa only [neg_neg] using hrel_neg.neg
  have hpos_dual := balancedOSNumber_nonneg.{u}
    ((isBalancedGame_congr_equivModDom hrel_neg).mp (isBalancedGame_neg_iff.mpr hbal)) m q ha
  have hlhs : ((dyadicBall n (-r) : PGame.{u}).ordinalSum (dyadicToPGame (-d))).Equiv
      (-((dyadicBall (-n) (-r) : PGame.{u}).ordinalSum (dyadicToPGame d))) := by
    rw [neg_ordinalSum]
    exact (Equiv.ordinalSum_right _ (dyadicToPGame_neg_equiv d)).trans
      (hB_mod.ordinalSum_left _).equiv
  have hsub : -(-n + r - Dyadic.ofIntWithPrec 1 (p + m) +
      Dyadic.ofIntWithPrec a (p + m + q + 1)) =
      n - r + Dyadic.ofIntWithPrec 1 (p + m) - Dyadic.ofIntWithPrec a (p + m + q + 1) := by
    apply dyadic_eq_of_toRat
    simp only [Dyadic.toRat_neg, Dyadic.toRat_add, Dyadic.toRat_sub]; ring
  exact hlhs.trans (hpos_dual.neg.trans (by rw [← hsub]; exact (dyadicToPGame_neg_equiv _).symm))

/-- **Balanced Ordinal Sum Theorem (short numeric pre-game center).** If `n` is a short numeric
pre-game, `p : ℕ`, `ball (n - 1 / 2^p) (n + 1 / 2^p)` is balanced, `m q : ℕ`, and either
`0 < a < 2^q` is odd or `a = 0`, then
`ball (n - 1 / 2^p) (n + 1 / 2^p) : (m + a / 2^q) ≈ n + 1 / 2^p - 1 / 2^(p + m) +
a / 2^(p + m + q + 1)`. -/
theorem balancedOSNumber_pgame {n : PGame.{u}} [IsShort n] [IsNumeric n] {p : ℕ}
    (hbal : IsBalancedGame (ball (n - dyadicToPGame (Dyadic.ofIntWithPrec 1 p))
      (n + dyadicToPGame (Dyadic.ofIntWithPrec 1 p))))
    (m q : ℕ) {a : ℤ} (ha : (0 < a ∧ a < 2 ^ q ∧ a % 2 = 1) ∨ a = 0) :
    ((ball (n - dyadicToPGame (Dyadic.ofIntWithPrec 1 p))
        (n + dyadicToPGame (Dyadic.ofIntWithPrec 1 p))).ordinalSum
      (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv
      (n + dyadicToPGame (Dyadic.ofIntWithPrec 1 p) -
        dyadicToPGame (Dyadic.ofIntWithPrec 1 (p + m)) +
        dyadicToPGame (Dyadic.ofIntWithPrec a (p + m + q + 1))) := by
  obtain ⟨dn, hdn, _⟩ := exists_dyadic_equiv_of_isShort_isNumeric n
  let r : Dyadic := Dyadic.ofIntWithPrec 1 p
  have hmod : (ball (n - dyadicToPGame r) (n + dyadicToPGame r)).EquivModDom
      (dyadicBall dn (-r)) := by
    rw [dyadicBall_neg_pow_eq_ball]
    exact ball_congr_equivModDom
      ((hdn.sub_congr (PGame.Equiv.refl _)).trans (dyadicToPGame_sub_equiv dn r).symm)
      ((hdn.add_congr (PGame.Equiv.refl _)).trans (dyadicToPGame_add_equiv dn r).symm)
  have hd_res := balancedOSNumber_nonneg.{u}
    ((isBalancedGame_congr_equivModDom hmod).mp hbal) m q ha
  have hrhs : (dyadicToPGame (dn + r - Dyadic.ofIntWithPrec 1 (p + m) +
      Dyadic.ofIntWithPrec a (p + m + q + 1)) : PGame.{u}).Equiv
      (n + dyadicToPGame r - dyadicToPGame (Dyadic.ofIntWithPrec 1 (p + m)) +
        dyadicToPGame (Dyadic.ofIntWithPrec a (p + m + q + 1))) :=
    (dyadicToPGame_add_equiv _ _).trans ((((dyadicToPGame_sub_equiv _ _).trans
      (((dyadicToPGame_add_equiv dn r).trans (hdn.symm.add_congr (PGame.Equiv.refl _))).sub_congr
        (PGame.Equiv.refl _))).add_congr (PGame.Equiv.refl _)))
  exact ((hmod.ordinalSum_left _).equiv.trans hd_res).trans hrhs

/-- Negative-exponent sharpness witness for the Balanced Ordinal Sum Theorem: at `n = 0, p = -2,
m = 1, q = 0, a = 0`, `dyadicBall 0 (-4) = {-4 | 4}` is balanced of value `0` and `m + a / 2^q = 1
> 0`, yet `dyadicBall 0 (-4) : 1 ≈ 1 ≠ 2`. -/
theorem not_balancedOSNumber_of_neg_exp :
    let n : Dyadic := 0; let p : ℤ := -2; let m : ℕ := 1; let q : ℕ := 0; let a : ℤ := 0
    IsBalancedGame (dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) ∧
      ((0 < a ∧ a < 2 ^ q ∧ a % 2 = 1) ∨ a = 0) ∧
      (0 : Dyadic) < (m : Dyadic) + Dyadic.ofIntWithPrec a q ∧
      ((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
        (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv 1 ∧
      ¬ (((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
          (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv
        (dyadicToPGame (n + Dyadic.ofIntWithPrec 1 p - Dyadic.ofIntWithPrec 1 (p + (m : ℤ)) +
          Dyadic.ofIntWithPrec a (p + (m : ℤ) + (q : ℤ) + 1)))) := by
  let B : PGame.{u} := dyadicBall 0 (-Dyadic.ofIntWithPrec 1 (-2))
  have hnegB : (-B).Equiv B := by
    simpa only [B, show -(0 : Dyadic) = 0 from _root_.neg_zero] using
      dyadicBall_neg_equiv.{u} 0 (-Dyadic.ofIntWithPrec 1 (-2))
  have hbal : IsBalancedGame B := isBalanced_dyadicBall_iff.mpr (by
    rw [dyadicToPGame_zero]
    exact (((PGame.Equiv.refl B).add_congr hnegB.symm).trans (add_neg_cancel_equiv B)).trans
      (add_zero_equiv 0).symm)
  have hΔ : -Dyadic.ofIntWithPrec 1 (-2) < 0 := by decide
  have _ : IsNumeric B := dyadicBall_isNumeric_iff.mpr hΔ
  have _ : Nonempty B.RightMoves := ⟨(PUnit.unit : B.RightMoves)⟩
  have hB0 : B.Equiv (dyadicToPGame 0) := dyadicBall_equiv_of_balanced hΔ hbal
  have hB1_mod : (B.ordinalSum 1).EquivModDom (ball 0 (dyadicToPGame 4)) := by
    rw [← dyadicToPGame_zero]
    exact ball_ordinalSum_one_of_eq_right hB0 fun j ↦ by rw [dyadicBall_moveRight]; congr 1
  have hsum_eq1 : (B.ordinalSum
      (dyadicToPGame (((1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec 0 0))).Equiv 1 := by
    rw [show (((1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec 0 0) = 1 by decide, dyadicToPGame_one]
    exact hB1_mod.equiv.trans (ball_zero_gt_one_equiv_one (by decide))
  refine ⟨hbal, Or.inr rfl, by decide, hsum_eq1, fun heq ↦ ?_⟩
  rw [show (0 : Dyadic) + Dyadic.ofIntWithPrec 1 (-2) -
      Dyadic.ofIntWithPrec 1 ((-2 : ℤ) + ((1 : ℕ) : ℤ)) +
      Dyadic.ofIntWithPrec 0 ((-2 : ℤ) + ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + 1) = 2 by decide] at heq
  exact (by decide : (1 : Dyadic) ≠ 2)
    (dyadicToPGame_equiv_iff.mp (by rw [dyadicToPGame_one]; exact hsum_eq1.symm.trans heq))

/-! ### 4. Canonical-Base Ordinal Sum Formulas -/

private theorem natCast_dyadic_eq_natToPGame (n : ℕ) :
    (dyadicToPGame (n : Dyadic) : PGame.{u}) = natToPGame n := by
  change (dyadicToPGame ((n : ℤ) : Dyadic) : PGame.{u}) = natToPGame n
  rw [dyadicToPGame_intCast, intToPGame_ofNat]

private theorem natToPGame_succ_ordinalSum_neg_one_equivModDom (n' : ℕ) :
    ((natToPGame (n' + 1) : PGame.{u}).ordinalSum (-1)).EquivModDom
      (dyadicBall ((n' : Dyadic) + Dyadic.ofIntWithPrec 1 1) (-Dyadic.ofIntWithPrec 1 1)) := by
  have hmod := ball_ordinalSum_neg_one_of_eq_left (G := natToPGame (n' + 1))
    (PGame.Equiv.refl _) (natToPGame_succ_moveLeft n')
  have hL : (n' : Dyadic) + Dyadic.ofIntWithPrec 1 1 + (-Dyadic.ofIntWithPrec 1 1) =
      (n' : Dyadic) := by
    apply dyadic_eq_of_toRat; simp only [Dyadic.toRat_add, Dyadic.toRat_neg]; ring
  have hR : (n' : Dyadic) + Dyadic.ofIntWithPrec 1 1 - (-Dyadic.ofIntWithPrec 1 1) =
      ((n' + 1 : ℕ) : Dyadic) := by
    apply dyadic_eq_of_toRat
    rw [Dyadic.toRat_sub, Dyadic.toRat_add, Dyadic.toRat_neg, dyadic_toRat_natCast,
      dyadic_toRat_natCast, dyadic_toRat_pow]; push_cast; norm_num; ring
  rwa [dyadicBall_def, hL, hR, natCast_dyadic_eq_natToPGame, natCast_dyadic_eq_natToPGame]

private theorem natToPGame_succ_half_isBalanced (n' : ℕ) :
    IsBalancedGame (dyadicBall ((n' : Dyadic) + Dyadic.ofIntWithPrec 1 1)
      (-Dyadic.ofIntWithPrec 1 1) : PGame.{u}) := by
  refine (dyadicBall_isBalanced_pow_iff.{u} ((n' : Dyadic) + Dyadic.ofIntWithPrec 1 1) 1).mpr
    ⟨2 * (n' : ℤ) + 1, ?_⟩
  rw [Dyadic.toRat_add, dyadic_toRat_natCast, dyadic_toRat_pow]; push_cast; norm_num; ring

private theorem natToPGame_succ_ordinalSum_neg_frac_aux (n' q : ℕ) {b : ℤ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 2 ^ q) :
    ((natToPGame (n' + 1) : PGame.{u}).ordinalSum
      (dyadicToPGame (-Dyadic.ofIntWithPrec b q))).Equiv
      (dyadicToPGame (((n' + 1 : ℕ) : Dyadic) - Dyadic.ofIntWithPrec b (q + 1))) := by
  let G : PGame.{u} := -(natToPGame (n' + 1))
  let z0 : ℤ := -((n' + 1 : ℕ) : ℤ)
  let m0 : Dyadic := (z0 : Dyadic)
  have hG0 : G.Equiv (dyadicToPGame m0) := by
    dsimp only [G, m0]; rw [dyadicToPGame_intCast]; dsimp only [z0]
    rw [intToPGame_neg, intToPGame_ofNat]
  have hG1 : (G.ordinalSum 1).Equiv
      (dyadicToPGame (m0 + Dyadic.ofIntWithPrec 1 ((0 : ℕ) + 1))) := by
    have h1 := ((natToPGame_succ_ordinalSum_neg_one_equivModDom.{u} n').equiv.trans
      (dyadicBall_equiv_of_balanced (dyadic_neg_pow_lt_zero 1)
        (natToPGame_succ_half_isBalanced n'))).neg.trans (dyadicToPGame_neg_equiv _).symm
    rw [neg_ordinalSum, neg_neg] at h1
    rwa [show -((n' : Dyadic) + Dyadic.ofIntWithPrec 1 1) =
        m0 + Dyadic.ofIntWithPrec 1 ((0 : ℕ) + 1) by
      dsimp only [m0]; rw [Nat.cast_zero, zero_add]; apply dyadic_eq_of_toRat
      rw [Dyadic.toRat_neg, Dyadic.toRat_add, Dyadic.toRat_add, dyadic_toRat_natCast,
        Dyadic.toRat_intCast, dyadic_toRat_pow]; dsimp only [z0]; push_cast; norm_num; ring] at h1
  have hmeas : dyadicMeasure m0 ≤ 0 := by dsimp only [m0]; rw [dyadicMeasure_intCast]
  have hpos := ordinalSum_dyadic_unit_interval_aux hmeas hG0 hG1
    (forall_leftMoves_neg.mpr isEmptyElim) (forall_rightMoves_neg.mpr fun i ↦ by
      rw [moveRight_neg, natToPGame_succ_moveLeft, ← natCast_dyadic_eq_natToPGame]
      refine (dyadicToPGame_le_iff.mpr ?_).trans (dyadicToPGame_neg_equiv (n' : Dyadic)).le
      dsimp only [m0]; rw [Nat.cast_zero, zero_add, ← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_add,
        Dyadic.toRat_neg, Dyadic.toRat_intCast, dyadic_toRat_natCast, dyadic_toRat_pow]
      dsimp only [z0]; push_cast; norm_num; linarith) q hb0 hb1
  have hlhs : ((natToPGame (n' + 1) : PGame.{u}).ordinalSum
      (dyadicToPGame (-Dyadic.ofIntWithPrec b q))).Equiv
      (-(G.ordinalSum (dyadicToPGame (Dyadic.ofIntWithPrec b q)))) := by
    dsimp only [G]; rw [neg_ordinalSum, neg_neg]
    exact Equiv.ordinalSum_right _ (dyadicToPGame_neg_equiv _)
  have hrhs : -(m0 + Dyadic.ofIntWithPrec b ((0 : ℕ) + (q : ℤ) + 1)) =
      ((n' + 1 : ℕ) : Dyadic) - Dyadic.ofIntWithPrec b (q + 1) := by
    dsimp only [m0]; rw [Nat.cast_zero, zero_add]; apply dyadic_eq_of_toRat
    rw [Dyadic.toRat_neg, Dyadic.toRat_add, Dyadic.toRat_sub, Dyadic.toRat_intCast,
      dyadic_toRat_natCast]; dsimp only [z0]; push_cast; ring
  exact hlhs.trans (hpos.neg.trans (by rw [← hrhs]; exact (dyadicToPGame_neg_equiv _).symm))

private theorem canonical_nonint_eq_dyadicBall (n p : ℕ) {a : ℤ}
    (ha : 0 < a ∧ a < 2 ^ p ∧ a % 2 = 1) :
    let x : Dyadic := (n : Dyadic) + Dyadic.ofIntWithPrec a p
    (dyadicToPGame x : PGame.{u}) = dyadicBall x (-Dyadic.ofIntWithPrec 1 p) ∧
      IsBalancedGame (dyadicBall x (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) := by
  intro x
  have hp_pos : 0 < p := by
    by_contra hp0; have hpz : p = 0 := by omega
    subst hpz; norm_num at ha; omega
  obtain ⟨p', rfl⟩ : ∃ p' : ℕ, p = p' + 1 := ⟨p - 1, (Nat.sub_add_cancel hp_pos).symm⟩
  let N : ℤ := (n : ℤ) * 2 ^ (p' + 1) + a
  have hN_odd : N % 2 = 1 := odd_add_mul_two_pow (n : ℤ) a (p' + 1) (by omega) ha.2.2
  have hn_rat : (n : Dyadic).toRat = ((n : ℤ) : ℚ) * (2 : ℚ) ^ (-((0 : ℕ) : ℤ)) := by
    rw [dyadic_toRat_natCast]; simp
  have hx_odd : x = Dyadic.ofOdd N (p' + 1 : ℕ) hN_odd := by
    have hadd := dyadic_add_ofIntWithPrec (n : Dyadic) (p' + 1) hn_rat a
    rw [zero_add] at hadd; dsimp only [x]; rw [hadd]; apply dyadic_eq_of_toRat
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow]
  refine ⟨?_, dyadicBall_isBalanced_of_dyadicMeasure_le
    (by rw [hx_odd, dyadicMeasure_ofOdd]; omega)⟩
  conv_lhs => rw [hx_odd]
  rw [canonical_dyadic_eq_dyadicBall N p' hN_odd, ← hx_odd]

/-- **Canonical nonnegative integer base with nonnegative subordinate.** For all `n m q : ℕ` and
either odd `0 < b < 2^q` or `b = 0`, `n : (m + b / 2^q) ≈ n + m + b / 2^q`. -/
theorem table3_row1 (n m q : ℕ) {b : ℤ} (hb : (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∨ b = 0) :
    ((intToPGame (n : ℤ)).ordinalSum
      (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec b q)) : PGame.{u}).Equiv
      (dyadicToPGame ((n : Dyadic) + (m : Dyadic) + Dyadic.ofIntWithPrec b q)) := by
  have hb0 : 0 ≤ b := hb.elim (fun h ↦ h.1.le) (fun h ↦ by omega)
  have hd : (0 : Dyadic) ≤ (m : Dyadic) + Dyadic.ofIntWithPrec b q := by
    rw [← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_add, dyadic_toRat_natCast]
    have h1 := Dyadic.toRat_le_toRat_iff.mpr (dyadic_ofIntWithPrec_nonneg q hb0)
    rw [dyadic_toRat_zero] at h1; positivity
  rw [intToPGame_ofNat, add_assoc]; exact natToPGame_ordinalSum_equiv_add n hd

/-- **Canonical positive integer base with nonpositive subordinate.** For all `n > 0`, `m q : ℕ`,
and either odd `0 < b < 2^q` or `b = 0`,
`n : -(m + b / 2^q) ≈ n - 1 + 1 / 2^m - b / 2^(m + q + 1)`. -/
theorem table3_row2 {n : ℕ} (hn : 0 < n) (m q : ℕ) {b : ℤ}
    (hb : (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∨ b = 0) :
    ((intToPGame (n : ℤ)).ordinalSum
      (dyadicToPGame (-((m : Dyadic) + Dyadic.ofIntWithPrec b q))) : PGame.{u}).Equiv
      (dyadicToPGame ((n : Dyadic) - 1 + Dyadic.ofIntWithPrec 1 m -
        Dyadic.ofIntWithPrec b (m + q + 1))) := by
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [intToPGame_ofNat]
  rcases m with _ | m'
  · rw [show ((0 : ℕ) : Dyadic) = 0 from rfl, zero_add, Nat.cast_zero, zero_add,
      show Dyadic.ofIntWithPrec 1 (0 : ℤ) = (1 : Dyadic) by decide, sub_add_cancel]
    exact natToPGame_succ_ordinalSum_neg_frac_aux.{u} n' q
      (hb.elim (fun h ↦ h.1.le) (fun h ↦ by omega))
      (hb.elim (fun h ↦ h.2.1.le) (fun h ↦ by subst h; positivity))
  · have hb0 : 0 ≤ b := hb.elim (fun h ↦ h.1.le) (fun h ↦ by omega)
    let d' : Dyadic := (m' : Dyadic) + Dyadic.ofIntWithPrec b q
    have hd' : (0 : Dyadic) ≤ d' := by
      rw [← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_add, dyadic_toRat_natCast]
      have h1 := Dyadic.toRat_le_toRat_iff.mpr (dyadic_ofIntWithPrec_nonneg q hb0)
      rw [dyadic_toRat_zero] at h1; positivity
    have h1_add : (((m' + 1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec b q) = 1 + d' := by
      dsimp only [d']; apply dyadic_eq_of_toRat
      simp only [Dyadic.toRat_add, dyadic_toRat_natCast, dyadic_toRat_one]; push_cast; ring
    have h1_ord : ((1 : PGame.{u}).ordinalSum (dyadicToPGame d')).Equiv
        (dyadicToPGame (1 + d')) := by
      rw [← natToPGame_one]; exact natToPGame_ordinalSum_equiv_add.{u} 1 hd'
    have hneg_sub : (dyadicToPGame (-(1 + d')) : PGame.{u}).Equiv
        ((-1 : PGame.{u}).ordinalSum (dyadicToPGame (-d'))) := by
      have hneg1 := (dyadicToPGame_neg_equiv.{u} (1 + d')).trans h1_ord.symm.neg
      rw [neg_ordinalSum] at hneg1
      exact hneg1.trans (Equiv.ordinalSum_right _ (dyadicToPGame_neg_equiv d').symm)
    have hassoc : ((natToPGame (n' + 1) : PGame.{u}).ordinalSum
        (dyadicToPGame (-(((m' + 1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec b q)))).Equiv
        (((natToPGame (n' + 1) : PGame.{u}).ordinalSum (-1)).ordinalSum
          (dyadicToPGame (-d'))) := by
      rw [h1_add]
      exact (Equiv.ordinalSum_right _ hneg_sub).trans (ordinalSum_assoc_equiv _ (-1) _).symm
    have hbal_step := balancedOSNumber_neg.{u} (natToPGame_succ_half_isBalanced n') m' q hb
    rw [show ((n' : Dyadic) + Dyadic.ofIntWithPrec 1 1 - Dyadic.ofIntWithPrec 1 ((1 : ℕ) : ℤ) +
        Dyadic.ofIntWithPrec 1 (((1 : ℕ) : ℤ) + (m' : ℤ)) -
        Dyadic.ofIntWithPrec b (((1 : ℕ) : ℤ) + (m' : ℤ) + (q : ℤ) + 1)) =
        (((n' + 1 : ℕ) : Dyadic) - 1 + Dyadic.ofIntWithPrec 1 ((m' + 1 : ℕ) : ℤ) -
          Dyadic.ofIntWithPrec b (((m' + 1 : ℕ) : ℤ) + (q : ℤ) + 1)) by
      rw [Nat.cast_one, show (1 : ℤ) + (m' : ℤ) = ((m' + 1 : ℕ) : ℤ) by push_cast; ring]
      apply dyadic_eq_of_toRat
      simp only [Dyadic.toRat_add, Dyadic.toRat_sub, dyadic_toRat_natCast, dyadic_toRat_one]
      push_cast; ring] at hbal_step
    exact hassoc.trans
      (((natToPGame_succ_ordinalSum_neg_one_equivModDom.{u} n').ordinalSum_left _).equiv.trans
        hbal_step)

/-- **Canonical positive non-integer base with nonnegative subordinate.** For all `n m p q : ℕ`,
odd `0 < a < 2^p`, and either odd `0 < b < 2^q` or `b = 0`,
`(n + a / 2^p) : (m + b / 2^q) ≈ n + (a + 1) / 2^p - 1 / 2^(p + m) + b / 2^(p + m + q + 1)`. -/
theorem table3_row3 (n m p q : ℕ) {a b : ℤ} (ha : 0 < a ∧ a < 2 ^ p ∧ a % 2 = 1)
    (hb : (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∨ b = 0) :
    ((dyadicToPGame ((n : Dyadic) + Dyadic.ofIntWithPrec a p)).ordinalSum
      (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec b q)) : PGame.{u}).Equiv
      (dyadicToPGame ((n : Dyadic) + Dyadic.ofIntWithPrec (a + 1) p -
        Dyadic.ofIntWithPrec 1 (p + m) + Dyadic.ofIntWithPrec b (p + m + q + 1))) := by
  obtain ⟨hx_eq, hbal⟩ := canonical_nonint_eq_dyadicBall.{u} n p ha; rw [hx_eq]
  have hres := balancedOSNumber_nonneg.{u} hbal m q hb
  rwa [show (n : Dyadic) + Dyadic.ofIntWithPrec a p + Dyadic.ofIntWithPrec 1 p =
      (n : Dyadic) + Dyadic.ofIntWithPrec (a + 1) p by
    apply dyadic_eq_of_toRat
    simp only [Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; push_cast; ring]
    at hres

/-- **Canonical positive non-integer base with nonpositive subordinate.** For all `n m p q : ℕ`,
odd `0 < a < 2^p`, and either odd `0 < b < 2^q` or `b = 0`,
`(n + a / 2^p) : -(m + b / 2^q) ≈ n + (a - 1) / 2^p + 1 / 2^(p + m) - b / 2^(p + m + q + 1)`. -/
theorem table3_row4 (n m p q : ℕ) {a b : ℤ} (ha : 0 < a ∧ a < 2 ^ p ∧ a % 2 = 1)
    (hb : (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∨ b = 0) :
    ((dyadicToPGame ((n : Dyadic) + Dyadic.ofIntWithPrec a p)).ordinalSum
      (dyadicToPGame (-((m : Dyadic) + Dyadic.ofIntWithPrec b q))) : PGame.{u}).Equiv
      (dyadicToPGame ((n : Dyadic) + Dyadic.ofIntWithPrec (a - 1) p +
        Dyadic.ofIntWithPrec 1 (p + m) - Dyadic.ofIntWithPrec b (p + m + q + 1))) := by
  obtain ⟨hx_eq, hbal⟩ := canonical_nonint_eq_dyadicBall.{u} n p ha; rw [hx_eq]
  have hres := balancedOSNumber_neg.{u} hbal m q hb
  rwa [show (n : Dyadic) + Dyadic.ofIntWithPrec a p - Dyadic.ofIntWithPrec 1 p =
      (n : Dyadic) + Dyadic.ofIntWithPrec (a - 1) p by
    apply dyadic_eq_of_toRat
    simp only [Dyadic.toRat_sub, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    push_cast; ring] at hres

/-- **Canonical nonpositive integer base with nonpositive subordinate.** For all `n m q : ℕ` and
either odd `0 < b < 2^q` or `b = 0`, `(-n) : -(m + b / 2^q) ≈ -(n + m + b / 2^q)`. -/
theorem table3_row1_neg_base (n m q : ℕ) {b : ℤ}
    (hb : (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∨ b = 0) :
    ((intToPGame (-(n : ℤ))).ordinalSum
      (dyadicToPGame (-((m : Dyadic) + Dyadic.ofIntWithPrec b q))) : PGame.{u}).Equiv
      (dyadicToPGame (-((n : Dyadic) + (m : Dyadic) + Dyadic.ofIntWithPrec b q))) := by
  rw [intToPGame_neg]
  exact ((Equiv.ordinalSum_right _ (dyadicToPGame_neg_equiv _)).trans
    (by rw [← neg_ordinalSum]; exact (table3_row1 n m q hb).neg)).trans
    (dyadicToPGame_neg_equiv _).symm

/-- **Canonical negative integer base with nonnegative subordinate.** For all `n > 0`, `m q : ℕ`,
and either odd `0 < b < 2^q` or `b = 0`,
`(-n) : (m + b / 2^q) ≈ -(n - 1 + 1 / 2^m - b / 2^(m + q + 1))`. -/
theorem table3_row2_neg_base {n : ℕ} (hn : 0 < n) (m q : ℕ) {b : ℤ}
    (hb : (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∨ b = 0) :
    ((intToPGame (-(n : ℤ))).ordinalSum
      (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec b q)) : PGame.{u}).Equiv
      (dyadicToPGame (-((n : Dyadic) - 1 + Dyadic.ofIntWithPrec 1 m -
        Dyadic.ofIntWithPrec b (m + q + 1)))) := by
  let d : Dyadic := (m : Dyadic) + Dyadic.ofIntWithPrec b q
  rw [intToPGame_neg]
  exact ((Equiv.ordinalSum_right _
      ((dyadicToPGame_neg_equiv d).neg.trans (by rw [neg_neg])).symm).trans
    (by rw [← neg_ordinalSum]; exact (table3_row2 hn m q hb).neg)).trans
    (dyadicToPGame_neg_equiv _).symm

/-- **Canonical negative non-integer base with nonpositive subordinate.** For all `n m p q : ℕ`,
odd `0 < a < 2^p`, and either odd `0 < b < 2^q` or `b = 0`,
`-(n + a / 2^p) : -(m + b / 2^q) ≈ -(n + (a + 1) / 2^p - 1 / 2^(p + m) + b / 2^(p + m + q + 1))`.
-/
theorem table3_row3_neg_base (n m p q : ℕ) {a b : ℤ} (ha : 0 < a ∧ a < 2 ^ p ∧ a % 2 = 1)
    (hb : (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∨ b = 0) :
    ((dyadicToPGame (-((n : Dyadic) + Dyadic.ofIntWithPrec a p))).ordinalSum
      (dyadicToPGame (-((m : Dyadic) + Dyadic.ofIntWithPrec b q))) : PGame.{u}).Equiv
      (dyadicToPGame (-((n : Dyadic) + Dyadic.ofIntWithPrec (a + 1) p -
        Dyadic.ofIntWithPrec 1 (p + m) + Dyadic.ofIntWithPrec b (p + m + q + 1)))) := by
  let x : Dyadic := (n : Dyadic) + Dyadic.ofIntWithPrec a p
  have hbase := ((dyadicToPGameNegRelabelling x).equivModDom.ordinalSum_left
    (dyadicToPGame (-((m : Dyadic) + Dyadic.ofIntWithPrec b q)))).equiv
  exact (hbase.trans ((Equiv.ordinalSum_right _ (dyadicToPGame_neg_equiv _)).trans
    (by rw [← neg_ordinalSum]; exact (table3_row3 n m p q ha hb).neg))).trans
    (dyadicToPGame_neg_equiv _).symm

/-- **Canonical negative non-integer base with nonnegative subordinate.** For all `n m p q : ℕ`,
odd `0 < a < 2^p`, and either odd `0 < b < 2^q` or `b = 0`,
`-(n + a / 2^p) : (m + b / 2^q) ≈ -(n + (a - 1) / 2^p + 1 / 2^(p + m) - b / 2^(p + m + q + 1))`.
-/
theorem table3_row4_neg_base (n m p q : ℕ) {a b : ℤ} (ha : 0 < a ∧ a < 2 ^ p ∧ a % 2 = 1)
    (hb : (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∨ b = 0) :
    ((dyadicToPGame (-((n : Dyadic) + Dyadic.ofIntWithPrec a p))).ordinalSum
      (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec b q)) : PGame.{u}).Equiv
      (dyadicToPGame (-((n : Dyadic) + Dyadic.ofIntWithPrec (a - 1) p +
        Dyadic.ofIntWithPrec 1 (p + m) - Dyadic.ofIntWithPrec b (p + m + q + 1)))) := by
  let x : Dyadic := (n : Dyadic) + Dyadic.ofIntWithPrec a p
  let d : Dyadic := (m : Dyadic) + Dyadic.ofIntWithPrec b q
  have hbase := ((dyadicToPGameNegRelabelling x).equivModDom.ordinalSum_left
    (dyadicToPGame d)).equiv
  exact (hbase.trans ((Equiv.ordinalSum_right _
      ((dyadicToPGame_neg_equiv d).neg.trans (by rw [neg_neg])).symm).trans
    (by rw [← neg_ordinalSum]; exact (table3_row4 n m p q ha hb).neg))).trans
    (dyadicToPGame_neg_equiv _).symm

end Papers.arxiv_2305_16516

end
