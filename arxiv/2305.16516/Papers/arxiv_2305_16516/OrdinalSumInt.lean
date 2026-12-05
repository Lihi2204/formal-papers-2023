module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Neil McKay, "Ordinal Sums
   of Numbers", arXiv:2305.16516 (v1), https://arxiv.org/abs/2305.16516v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2305_16516.TowersDef
public import Papers.arxiv_2305_16516.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Values of Ordinal Sums: Zero Characterization, Unit Subordinates, and Integer Subordinates

Formalizes the first half of Section 4 of Alexander Clow and Neil McKay's preprint
*"Ordinal Sums of Numbers"* (`arXiv:2305.16516v1`, lines 642–715, through `GameOsInteger`) under
standard Lean axioms on top of `TowersDef` and `Preliminaries`.

## Main declarations

- `Papers.arxiv_2305_16516.ordinalSum_pos_of_base_pos`,
  `Papers.arxiv_2305_16516.ordinalSum_neg_of_base_neg`,
  `Papers.arxiv_2305_16516.ordinalSum_equiv_zero_iff`: sign preservation and zero
  characterization (`G : H ≈ 0 ↔ G ≈ 0 ∧ H ≈ 0`).
- `Papers.arxiv_2305_16516.example_unbalanced_sum_balanced`,
  `Papers.arxiv_2305_16516.example_balanced_sum_unbalanced`: balancedness separation examples.
- `Papers.arxiv_2305_16516.leastDyadicExp`,
  `Papers.arxiv_2305_16516.balancedNumbersColon1_right`,
  `Papers.arxiv_2305_16516.balancedNumbersColon1_left`,
  `Papers.arxiv_2305_16516.balancedNumbersColon1_right_pgame`,
  `Papers.arxiv_2305_16516.balancedNumbersColon1_left_pgame`,
  `Papers.arxiv_2305_16516.not_balancedNumbersColon1_without_gap_le_one`: unit subordinate lemma
  `BalancedNumbersColon1` and gap-bound sharpness witness `{0 | 4}`.
- `Papers.arxiv_2305_16516.ball_ordinalSum_nat_equivModDom`,
  `Papers.arxiv_2305_16516.ball_ordinalSum_neg_nat_equivModDom`,
  `Papers.arxiv_2305_16516.greedyExpSeq`,
  `Papers.arxiv_2305_16516.gameOsInteger_pos`,
  `Papers.arxiv_2305_16516.gameOsInteger_neg`,
  `Papers.arxiv_2305_16516.gameOsInteger_pos_pgame`,
  `Papers.arxiv_2305_16516.gameOsInteger_neg_pgame`: inductive ball reduction, greedy dyadic
  exponents, and the General Ordinal Sum Theorem (`GameOsInteger`).

## Source correspondence

- `arXiv:2305.16516v1`, Section 4 (lines 642–656): `ordinalSum_equiv_zero_iff`,
  `example_unbalanced_sum_balanced`, `example_balanced_sum_unbalanced`.
- `arXiv:2305.16516v1`, Section 4 (`BalancedNumbersColon1`, lines 659–679):
  `balancedNumbersColon1_right`, `balancedNumbersColon1_left`,
  `balancedNumbersColon1_right_pgame`, `balancedNumbersColon1_left_pgame`,
  `not_balancedNumbersColon1_without_gap_le_one`.
- `arXiv:2305.16516v1`, Section 4 (`GameOsInteger`, lines 682–715): `greedyExpSeq`,
  `gameOsInteger_pos`, `gameOsInteger_neg`, `gameOsInteger_pos_pgame`, `gameOsInteger_neg_pgame`.

## Formalization Notes

- `arXiv:2305.16516v1`, Section 4 (`GameOsInteger`, second part, line 687): the clause for `G : -k`
  omits `\beta_i > 0`, tacitly carried over from `\alpha_i > 0` in the first part and `q > 0` in
  `BalancedNumbersColon1`.
-/

public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame PaperLib.SetTheory PaperLib.SetTheory.PGame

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

/-- Numeric instance on `ball a b` when `a < b`. -/
theorem ball_isNumeric {a b : PGame.{u}} [IsNumeric a] [IsNumeric b] (hab : a < b) :
    IsNumeric (ball a b) := ball_isNumeric_iff.mpr ⟨hab, inferInstance, inferInstance⟩

private theorem ball_zero_gt_one_equiv_one {b : Dyadic} (hb : 1 < b) :
    (ball (0 : PGame.{u}) (dyadicToPGame b)).Equiv 1 := by
  rw [← dyadicToPGame_zero, ← dyadicToPGame_one]
  refine simplicity_dyadic_cut (by decide) hb fun d' hd0 _ ↦ ?_
  rw [dyadicToPGame_one, birthday_one]
  by_contra hlt; push Not at hlt
  have h0 : (dyadicToPGame d' : PGame.{u}).birthday = 0 := Order.lt_one_iff.mp hlt
  have heq0 : (dyadicToPGame d' : PGame.{u}).Equiv 0 := by
    rw [birthday_eq_zero_iff] at h0; have _ := h0.1; have _ := h0.2
    exact equiv_zero_iff.mpr ⟨isEmptyElim, isEmptyElim⟩
  rw [← dyadicToPGame_zero, dyadicToPGame_equiv_iff] at heq0
  exact (by subst heq0; exact lt_irrefl _ hd0)

private theorem ball_one_gt_two_equiv_two {b : Dyadic} (hb : 2 < b) :
    (ball (1 : PGame.{u}) (dyadicToPGame b)).Equiv (dyadicToPGame 2) := by
  rw [← dyadicToPGame_one]; refine simplicity_dyadic_cut (by decide) hb fun d' hd1 _ ↦ ?_
  have hbd2 : (dyadicToPGame (2 : Dyadic) : PGame.{u}).birthday = 2 := by
    change (dyadicToPGame ((2 : ℤ) : Dyadic) : PGame.{u}).birthday = 2
    rw [dyadicToPGame_intCast, birthday_intToPGame]; norm_num
  rw [hbd2]; by_contra hlt; push Not at hlt
  have hle1 : (dyadicToPGame d' : PGame.{u}).birthday ≤ 1 := by
    rw [show (2 : Ordinal.{u}) = 1 + 1 from one_add_one_eq_two.symm, Order.lt_add_one_iff] at hlt
    exact hlt
  exact hd1.not_ge (dyadicToPGame_le_iff.mp ((le_toPGame_of_birthday_le hle1).trans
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

private theorem pgame_neg_ball_add_equiv (a b x : PGame.{u}) :
    (-(ball (-b) (-a) + x)).Equiv (ball a b - x) := by
  rw [← ball_neg, PGame.neg_add, neg_neg, PGame.sub_eq_add_neg]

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

/-! ### 1. Zero Characterization for Ordinal Sums of Numbers -/

/-- **Strict positivity under positive base.** -/
theorem ordinalSum_pos_of_base_pos {G H : PGame.{u}} [IsNumeric G] [IsNumeric H] (hG : 0 < G) :
    0 < G.ordinalSum H := by
  rcases lf_iff_exists_le.mp (lt_iff_le_and_lf.mp hG).2 with ⟨i, hi⟩ | ⟨j, _⟩
  · have hmove : (0 : PGame.{u}) ≤
        (G.ordinalSum H).moveLeft (toLeftMovesOrdinalSum.symm (Sum.inl i)) := by
      rw [ordinalSum_moveLeft_inl]; exact hi
    exact IsNumeric.lf_iff_lt.mp (lf_of_le_moveLeft hmove)
  · exact j.elim

/-- **Strict negativity under negative base.** -/
theorem ordinalSum_neg_of_base_neg {G H : PGame.{u}} [IsNumeric G] [IsNumeric H] (hG : G < 0) :
    G.ordinalSum H < 0 := by
  have hpos : (0 : PGame.{u}) < (-G).ordinalSum (-H) :=
    ordinalSum_pos_of_base_pos (by simpa only [neg_zero] using PGame.neg_lt_neg_iff.mpr hG)
  rw [← neg_ordinalSum] at hpos; exact PGame.neg_lt_neg_iff.mp (by simpa only [neg_zero] using hpos)

/-- **Zero characterization for ordinal sums of numbers.** -/
theorem ordinalSum_equiv_zero_iff {G H : PGame.{u}} [IsNumeric G] [IsNumeric H] :
    (G.ordinalSum H).Equiv 0 ↔ G.Equiv 0 ∧ H.Equiv 0 := by
  constructor
  · intro heq
    have hG0 : G.Equiv 0 := by
      rcases lt_trichotomy (Surreal.mk G) 0 with hlt | heqs | hgt
      · exact absurd heq.ge (ordinalSum_neg_of_base_neg (Surreal.mk_lt_mk.mp hlt)).not_ge
      · exact Surreal.mk_eq_mk.mp heqs
      · exact absurd heq.le (ordinalSum_pos_of_base_pos (Surreal.mk_lt_mk.mp hgt)).not_ge
    exact ⟨hG0, (ordinalSum_equiv_ordinalSum_iff_right G H 0).mp
      (heq.trans (hG0.symm.trans (ordinalSum_zero_equiv G).symm))⟩
  · rintro ⟨hG0, hH0⟩
    exact ((Equiv.ordinalSum_right G hH0).trans (ordinalSum_zero_equiv G)).trans hG0

/-! ### 2. Balanced and Unbalanced Ordinal Sum Examples -/

private theorem ball_dyadic_cut_zero {a b : Dyadic} (ha : a < 0) (hb : 0 < b) :
    (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv 0 := by
  have _ : IsNumeric (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}) :=
    ball_isNumeric (dyadicToPGame_lt_iff.mpr (ha.trans hb))
  refine (IsNumeric.equiv_of_fits_of_not_fits (x := ball (dyadicToPGame a) (dyadicToPGame b))
    (z := 0) (fits_iff.mpr
      ⟨fun _ ↦ by rw [ball_moveLeft, ← dyadicToPGame_zero, dyadicToPGame_lt_iff]; exact ha,
       fun _ ↦ by rw [ball_moveRight, ← dyadicToPGame_zero, dyadicToPGame_lt_iff]; exact hb⟩)
    isEmptyElim isEmptyElim).symm

private theorem not_isBalanced_dyadicBall_of_zero {m Δ : Dyadic} (hΔ : Δ < 0) (hm : m ≠ 0)
    (h0 : (dyadicBall m Δ : PGame.{u}).Equiv 0) :
    ¬ IsBalancedGame (dyadicBall m Δ : PGame.{u}) := by
  rw [isBalanced_dyadicBall_iff_equiv hΔ]; intro h
  have h1 : (dyadicToPGame m : PGame.{u}).Equiv (dyadicToPGame 0) := by
    rw [dyadicToPGame_zero]; exact h.symm.trans h0
  exact hm (dyadicToPGame_equiv_iff.mp h1)

/-- Unbalanced numeric summands `{-1/2 | 1}` and `{-1 | 1/2}` whose ordinal sum reduces modulo
domination to the balanced ball `dyadicBall 0 (-1/4)` of value `0`. -/
theorem example_unbalanced_sum_balanced :
    let G : PGame.{u} := ball (dyadicToPGame (-Dyadic.ofIntWithPrec 1 1)) 1
    let H : PGame.{u} := ball (-1) (dyadicToPGame (Dyadic.ofIntWithPrec 1 1))
    ¬ IsBalancedGame G ∧ ¬ IsBalancedGame H ∧
      (G.ordinalSum H).EquivModDom (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 2)) ∧
      IsBalancedGame (G.ordinalSum H) ∧ (G.ordinalSum H).Equiv 0 := by
  let G : PGame.{u} := ball (dyadicToPGame (-Dyadic.ofIntWithPrec 1 1)) 1
  let H : PGame.{u} := ball (-1) (dyadicToPGame (Dyadic.ofIntWithPrec 1 1))
  have hneg1 : (-1 : PGame.{u}) = dyadicToPGame (-1) := by
    change _ = dyadicToPGame ((-1 : ℤ) : Dyadic)
    rw [dyadicToPGame_intCast, intToPGame_neg, intToPGame_one]
  have _ : IsNumeric G := by
    refine ball_isNumeric ?_; rw [← dyadicToPGame_one, dyadicToPGame_lt_iff]; decide
  have _ : IsNumeric H := ball_isNumeric (by rw [hneg1, dyadicToPGame_lt_iff]; decide)
  have hG0 : G.Equiv 0 := by
    simpa only [G, dyadicToPGame_one] using
      ball_dyadic_cut_zero (a := -Dyadic.ofIntWithPrec 1 1) (b := 1) (by decide) (by decide)
  have hH0 : H.Equiv 0 := by
    simpa only [H, hneg1] using
      ball_dyadic_cut_zero (a := -1) (b := Dyadic.ofIntWithPrec 1 1) (by decide) (by decide)
  have hmG : G = dyadicBall (Dyadic.ofIntWithPrec 1 2) (-Dyadic.ofIntWithPrec 3 2) := by
    rw [dyadicBall_def, show Dyadic.ofIntWithPrec 1 2 + (-Dyadic.ofIntWithPrec 3 2) =
        -Dyadic.ofIntWithPrec 1 1 by decide,
      show Dyadic.ofIntWithPrec 1 2 - (-Dyadic.ofIntWithPrec 3 2) = 1 by decide, dyadicToPGame_one]
  have hmH : H = dyadicBall (-Dyadic.ofIntWithPrec 1 2) (-Dyadic.ofIntWithPrec 3 2) := by
    rw [dyadicBall_def, show -Dyadic.ofIntWithPrec 1 2 + (-Dyadic.ofIntWithPrec 3 2) = -1 by decide,
      show -Dyadic.ofIntWithPrec 1 2 - (-Dyadic.ofIntWithPrec 3 2) = Dyadic.ofIntWithPrec 1 1 by
        decide, ← hneg1]
  have hm1_ball : (dyadicToPGame (-Dyadic.ofIntWithPrec 1 2) : PGame.{u}) =
      ball (dyadicToPGame (-Dyadic.ofIntWithPrec 1 1)) 0 := by
    simpa only [dyadicToPGame_zero] using dyadic_eq_ball_of_odd (-Dyadic.ofIntWithPrec 1 2)
      (-Dyadic.ofIntWithPrec 1 1) 0 (-1) 1 (by decide) (by decide) (by decide) (by decide)
  have hq_ball : (dyadicToPGame (Dyadic.ofIntWithPrec 1 2) : PGame.{u}) =
      ball 0 (dyadicToPGame (Dyadic.ofIntWithPrec 1 1)) := by
    simpa only [dyadicToPGame_zero] using dyadic_eq_ball_of_odd (Dyadic.ofIntWithPrec 1 2)
      0 (Dyadic.ofIntWithPrec 1 1) 1 1 (by decide) (by decide) (by decide) (by decide)
  have hhalf_ball : (dyadicToPGame (Dyadic.ofIntWithPrec 1 1) : PGame.{u}) = ball 0 1 := by
    simpa only [dyadicToPGame_zero, dyadicToPGame_one] using dyadic_eq_ball_of_odd
      (Dyadic.ofIntWithPrec 1 1) 0 1 1 0 (by decide) (by decide) (by decide) (by decide)
  have hGm1 : (G.ordinalSum (-1)).Equiv (dyadicToPGame (-Dyadic.ofIntWithPrec 1 2)) :=
    (ball_ordinalSum_neg_one_of_eq_left hG0 (fun _ ↦ ball_moveLeft _ _ _)).equiv.trans
      (by rw [hm1_ball])
  have hGp1 : (G.ordinalSum 1).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 1 1)) :=
    (ball_ordinalSum_one_of_eq_right hG0 (fun _ ↦ ball_moveRight _ _ _)).equiv.trans
      (by rw [hhalf_ball])
  have hGhalf : (G.ordinalSum (dyadicToPGame (Dyadic.ofIntWithPrec 1 1))).Equiv
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 2)) := by
    have hmod := ordinalSum_ball_equivModDom_ball (G := G) (c := 0) (d := 1) (l := 0)
      (r := dyadicToPGame (Dyadic.ofIntWithPrec 1 1))
      (fun _ ↦ by rw [ball_moveLeft, ← dyadicToPGame_zero, dyadicToPGame_le_iff]; decide)
      (fun _ ↦ by rw [ball_moveRight, ← dyadicToPGame_one, dyadicToPGame_le_iff]; decide)
      ((ordinalSum_zero_equiv G).trans hG0) hGp1
    rw [hhalf_ball]; exact hmod.equiv.trans (by rw [hq_ball])
  have hsum_mod : (G.ordinalSum H).EquivModDom (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 2)) := by
    rw [dyadicBall_def, zero_add, sub_neg_eq_add]
    exact ordinalSum_ball_equivModDom_ball
      (fun _ ↦ by rw [ball_moveLeft, dyadicToPGame_le_iff]; decide)
      (fun _ ↦ by rw [ball_moveRight, ← dyadicToPGame_one, dyadicToPGame_le_iff]; decide)
      hGm1 hGhalf
  have hbal_tgt : IsBalancedGame (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 2) : PGame.{u}) :=
    dyadicBall_isBalanced_of_dyadicMeasure_le (by rw [dyadicMeasure_zero]; exact Nat.zero_le 2)
  have hnG : ¬ IsBalancedGame G := by
    rw [hmG]; exact not_isBalanced_dyadicBall_of_zero (by decide) (by decide) (hmG ▸ hG0)
  have hnH : ¬ IsBalancedGame H := by
    rw [hmH]; exact not_isBalanced_dyadicBall_of_zero (by decide) (by decide) (hmH ▸ hH0)
  exact ⟨hnG, hnH, hsum_mod, (isBalancedGame_congr_equivModDom hsum_mod).mpr hbal_tgt,
    by have h := hsum_mod.equiv.trans (dyadicBall_equiv_of_balanced (by decide) hbal_tgt)
       rwa [dyadicToPGame_zero] at h⟩

private theorem balanced_half_sum_special_one_aux {S : PGame.{u}}
    (hS : S.EquivModDom (ball 0 (dyadicToPGame 2))) :
    IsBalancedGame S ∧
      ¬ IsBalancedGame ((dyadicToPGame (Dyadic.ofIntWithPrec 1 1) : PGame.{u}).ordinalSum S) := by
  let B : PGame.{u} := dyadicToPGame (Dyadic.ofIntWithPrec 1 1)
  have hB_ball : B = ball 0 1 := by
    simpa only [dyadicToPGame_zero, dyadicToPGame_one] using dyadic_eq_ball_of_odd
      (Dyadic.ofIntWithPrec 1 1) 0 1 1 0 (by decide) (by decide) (by decide) (by decide)
  have hball02_eq : (ball (0 : PGame.{u}) (dyadicToPGame 2)).Equiv 1 :=
    ball_zero_gt_one_equiv_one (by decide)
  have hball02_db : (ball (0 : PGame.{u}) (dyadicToPGame 2)) = dyadicBall 1 (-1) := by
    rw [dyadicBall_def, show (1 : Dyadic) + (-1) = 0 by decide,
      show (1 : Dyadic) - (-1) = 2 by decide, dyadicToPGame_zero]
  have hbalS : IsBalancedGame S := by
    refine (isBalancedGame_congr_equivModDom hS).mpr ?_
    rw [hball02_db]; refine (isBalanced_dyadicBall_iff_equiv (by decide)).mpr ?_
    rw [← hball02_db, dyadicToPGame_one]; exact hball02_eq
  have hB1 : (B.ordinalSum 1).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 3 2)) := by
    have h34 : (dyadicToPGame (Dyadic.ofIntWithPrec 3 2) : PGame.{u}) = ball B 1 := by
      simpa only [dyadicToPGame_one] using dyadic_eq_ball_of_odd (Dyadic.ofIntWithPrec 3 2)
        (Dyadic.ofIntWithPrec 1 1) 1 3 1 (by decide) (by decide) (by decide) (by decide)
    have _ : IsNumeric (ball (0 : PGame.{u}) 1) := ball_isNumeric zero_lt_one
    have hmod := ball_ordinalSum_one_of_eq_right (G := ball (0 : PGame.{u}) 1) (g := B) (b := 1)
      (by rw [hB_ball]) (fun _ ↦ ball_moveRight _ _ _)
    rw [← hB_ball] at hmod; exact hmod.equiv.trans (by rw [h34])
  have hB2 : (B.ordinalSum (dyadicToPGame 2)).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 7 3)) := by
    have h2 : (dyadicToPGame 2 : PGame.{u}) = natToPGame 2 := by
      change (dyadicToPGame ((2 : ℤ) : Dyadic) : PGame.{u}) = _; rw [dyadicToPGame_intCast]; rfl
    have h78 : (dyadicToPGame (Dyadic.ofIntWithPrec 7 3) : PGame.{u}) =
        ball (dyadicToPGame (Dyadic.ofIntWithPrec 3 2)) 1 := by
      simpa only [dyadicToPGame_one] using dyadic_eq_ball_of_odd (Dyadic.ofIntWithPrec 7 3)
        (Dyadic.ofIntWithPrec 3 2) 1 7 2 (by decide) (by decide) (by decide) (by decide)
    have hmod : ((ball (0 : PGame.{u}) 1).ordinalSum (natToPGame 2)).EquivModDom
        (ball (dyadicToPGame (Dyadic.ofIntWithPrec 3 2)) 1) := by
      rw [equivModDom_iff]
      refine ⟨forall_leftMoves_ordinalSum.mpr ⟨fun _ ↦ ⟨default, by
            rw [ordinalSum_moveLeft_inl, ball_moveLeft, ball_moveLeft, ← dyadicToPGame_zero,
              dyadicToPGame_le_iff]; decide⟩,
          fun _ ↦ ⟨default, by
            rw [ordinalSum_moveLeft_inr, natToPGame_succ_moveLeft 1, natToPGame_one, ball_moveLeft]
            exact hB_ball ▸ hB1.le⟩⟩,
        fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, by
          rw [ordinalSum_moveLeft_inr, natToPGame_succ_moveLeft 1, natToPGame_one, ball_moveLeft]
          exact hB_ball ▸ hB1.ge⟩),
        forall_rightMoves_ordinalSum.mpr ⟨fun _ ↦ ⟨default, by
          rw [ordinalSum_moveRight_inl, ball_moveRight, ball_moveRight]⟩, fun j' ↦ j'.elim⟩,
        fun _ ↦ exists_rightMoves_ordinalSum.mpr (Or.inl ⟨default, by
          rw [ordinalSum_moveRight_inl, ball_moveRight, ball_moveRight]⟩)⟩
    rw [← hB_ball] at hmod; rw [h2]; exact hmod.equiv.trans (by rw [h78])
  have hsum_mod : (B.ordinalSum S).EquivModDom
      (dyadicBall (Dyadic.ofIntWithPrec 11 4) (-Dyadic.ofIntWithPrec 3 4)) := by
    refine (hS.ordinalSum_right B).trans ?_
    rw [dyadicBall_def, hB_ball,
      show Dyadic.ofIntWithPrec 11 4 + (-Dyadic.ofIntWithPrec 3 4) = Dyadic.ofIntWithPrec 1 1 by
        decide,
      show Dyadic.ofIntWithPrec 11 4 - (-Dyadic.ofIntWithPrec 3 4) = Dyadic.ofIntWithPrec 7 3 by
        decide]
    exact ordinalSum_ball_equivModDom_ball
      (fun _ ↦ by rw [ball_moveLeft, ← dyadicToPGame_zero, dyadicToPGame_le_iff]; decide)
      (fun _ ↦ by rw [ball_moveRight, ← dyadicToPGame_one, dyadicToPGame_le_iff]; decide)
      (by rw [← hB_ball]; exact ordinalSum_zero_equiv B) (by rw [← hB_ball]; exact hB2)
  refine ⟨hbalS, fun hbal ↦ ?_⟩
  have hsum_val1 := dyadicBall_equiv_of_balanced (by decide)
    ((isBalancedGame_congr_equivModDom hsum_mod).mp hbal)
  have hsum_val2 : (B.ordinalSum S).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 3 2)) :=
    (Equiv.ordinalSum_right B (hS.equiv.trans hball02_eq)).trans hB1
  exact absurd (dyadicToPGame_equiv_iff.mp ((hsum_val1.symm.trans hsum_mod.symm.equiv).trans
    hsum_val2)) (by decide)

private theorem story_two_one_equivModDom :
    (Story.toPGame ⟨2, 1⟩ : PGame.{u}).EquivModDom (ball 0 (dyadicToPGame 2)) := by
  have h20 : ((⟨2, 0⟩ : Story).toPGame : PGame.{u}).Equiv (dyadicToPGame 2) := by
    refine (Story.toPGame_equiv_intToPGame ⟨2, 0⟩).trans ?_
    change (intToPGame ((2 : ℤ) : ℤ) : PGame.{u}).Equiv (dyadicToPGame ((2 : ℤ) : Dyadic))
    rw [dyadicToPGame_intCast]
  have h11 : ((⟨1, 1⟩ : Story).toPGame : PGame.{u}).Equiv 0 := by
    have hv : ({ blue := 1, red := 1 } : Story).value = 0 := by decide
    simpa only [hv, intToPGame_zero] using Story.toPGame_equiv_intToPGame ⟨1, 1⟩
  let i₀ := Story.leftMovesEquiv ⟨2, 1⟩ (ULift.up ⟨(), by decide⟩)
  let j₀ := Story.rightMovesEquiv ⟨2, 1⟩ (ULift.up ⟨(), by decide⟩)
  rw [equivModDom_iff]
  refine ⟨fun i ↦ ⟨default, by
      rw [Story.toPGame_moveLeft ⟨2, 1⟩ (by decide) i, ball_moveLeft]; exact h11.le⟩,
    fun _ ↦ ⟨i₀, by
      rw [Story.toPGame_moveLeft ⟨2, 1⟩ (by decide) i₀, ball_moveLeft]; exact h11.ge⟩,
    fun j ↦ ⟨default, by
      rw [Story.toPGame_moveRight ⟨2, 1⟩ (by decide) j, ball_moveRight]; exact h20.ge⟩,
    fun _ ↦ ⟨j₀, by
      rw [Story.toPGame_moveRight ⟨2, 1⟩ (by decide) j₀, ball_moveRight]; exact h20.le⟩⟩

private theorem specialInt_one_equivModDom :
    (specialInt 1 : PGame.{u}).EquivModDom (ball 0 (dyadicToPGame 2)) := by
  have h2 : (dyadicToPGame 2 : PGame.{u}) = intToPGame 2 := by
    change (dyadicToPGame ((2 : ℤ) : Dyadic) : PGame.{u}) = _; exact dyadicToPGame_intCast 2
  have hz : (Story.toPGame ⟨1, 1⟩ : PGame.{u}).Equiv 0 := by
    rw [← specialZero_eq_story]; exact specialZero_equiv
  have hL : ∀ i : (Story.toPGame ⟨1, 1⟩ : PGame.{u}).LeftMoves,
      ((1 : PGame.{u}) + (Story.toPGame ⟨1, 1⟩).moveLeft i).Equiv 0 := fun i ↦ by
    rw [Story.toPGame_moveLeft ⟨1, 1⟩ (by decide) i]
    have hv : ({ blue := 0, red := 1 } : Story).value = -1 := by decide
    have h01 := Story.toPGame_equiv_intToPGame.{u} ⟨0, 1⟩
    rw [hv, intToPGame_neg, intToPGame_one] at h01
    exact ((PGame.Equiv.refl (1 : PGame.{u})).add_congr h01).trans (add_neg_cancel_equiv 1)
  have hR : ∀ j : (Story.toPGame ⟨1, 1⟩ : PGame.{u}).RightMoves,
      ((1 : PGame.{u}) + (Story.toPGame ⟨1, 1⟩).moveRight j).Equiv (dyadicToPGame 2) := fun j ↦ by
    rw [Story.toPGame_moveRight ⟨1, 1⟩ (by decide) j, h2]
    have hv : ({ blue := 1, red := 0 } : Story).value = 1 := by decide
    have h10 := Story.toPGame_equiv_intToPGame.{u} ⟨1, 0⟩
    rw [hv, intToPGame_one] at h10
    exact ((PGame.Equiv.refl (1 : PGame.{u})).add_congr h10).trans (intToPGame_add_equiv 1 1).symm
  let j₀ := Story.rightMovesEquiv ⟨1, 1⟩ (ULift.up ⟨(), by decide⟩)
  rw [specialInt_def, intToPGame_one, specialZero_eq_story, equivModDom_iff]
  refine ⟨forall_leftMoves_add.mpr
      ⟨fun _ ↦ ⟨default, by
        rw [add_moveLeft_inl, one_moveLeft, ball_moveLeft]
        exact (zero_add_equiv _).le.trans hz.le⟩,
       fun i ↦ ⟨default, by rw [add_moveLeft_inr, ball_moveLeft]; exact (hL i).le⟩⟩,
    fun _ ↦ exists_leftMoves_add.mpr (Or.inl ⟨default, by
      rw [add_moveLeft_inl, one_moveLeft, ball_moveLeft]; exact hz.ge.trans (zero_add_equiv _).ge⟩),
    forall_rightMoves_add.mpr ⟨fun j ↦ j.elim,
      fun j ↦ ⟨default, by rw [add_moveRight_inr, ball_moveRight]; exact (hR j).ge⟩⟩,
    fun _ ↦ exists_rightMoves_add.mpr (Or.inr ⟨j₀, by
      rw [add_moveRight_inr, ball_moveRight]; exact (hR j₀).le⟩)⟩

/-- Balanced summands `1/2` and `specialInt 1` (or `Story.toPGame ⟨2, 1⟩`) whose ordinal sum is
not balanced. -/
theorem example_balanced_sum_unbalanced :
    IsBalancedGame (dyadicToPGame (Dyadic.ofIntWithPrec 1 1) : PGame.{u}) ∧
      IsBalancedGame (specialInt 1 : PGame.{u}) ∧
      IsBalancedGame (Story.toPGame ⟨2, 1⟩ : PGame.{u}) ∧
      ¬ IsBalancedGame ((dyadicToPGame (Dyadic.ofIntWithPrec 1 1) : PGame.{u}).ordinalSum
          (specialInt 1)) ∧
      ¬ IsBalancedGame ((dyadicToPGame (Dyadic.ofIntWithPrec 1 1) : PGame.{u}).ordinalSum
          (Story.toPGame ⟨2, 1⟩)) := by
  have hhalf_bal : IsBalancedGame (dyadicToPGame (Dyadic.ofIntWithPrec 1 1) : PGame.{u}) := by
    have hodd : Dyadic.ofIntWithPrec 1 1 = Dyadic.ofOdd 1 (0 + 1 : ℕ) (by decide) := by decide
    rw [hodd, canonical_dyadic_eq_dyadicBall 1 0 (by decide)]
    exact dyadicBall_isBalanced_of_dyadicMeasure_le (by rw [dyadicMeasure_ofOdd]; omega)
  have h1 := balanced_half_sum_special_one_aux.{u} specialInt_one_equivModDom
  have h2 := balanced_half_sum_special_one_aux.{u} story_two_one_equivModDom
  exact ⟨hhalf_bal, h1.1, h2.1, h1.2, h2.2⟩

/-! ### 3. Unit Subordinate Lemma and Sharpness -/

private theorem exists_pos_two_pow_lt_dyadic (x : Dyadic) (hx : 0 < x) :
    ∃ p : ℕ, 0 < p ∧ (2 : ℚ) ^ (-(p : ℤ)) < x.toRat := by
  have hxq : (0 : ℚ) < x.toRat := by
    rw [← dyadic_toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr hx
  let p : ℕ := x.toRat.den + 1
  have hden_lt_q : (x.toRat.den : ℚ) < (2 : ℚ) ^ p := by
    exact_mod_cast (Nat.lt_succ_self x.toRat.den).trans Nat.lt_two_pow_self
  have hnum_ge : (1 : ℚ) ≤ (x.toRat.num : ℚ) := by exact_mod_cast Rat.num_pos.mpr hxq
  have hden_pos : (0 : ℚ) < (x.toRat.den : ℚ) := by exact_mod_cast x.toRat.pos
  refine ⟨p, Nat.succ_pos _, ?_⟩; rw [zpow_neg, zpow_natCast]
  calc ((2 : ℚ) ^ p)⁻¹ < (x.toRat.den : ℚ)⁻¹ := inv_strictAnti₀ hden_pos hden_lt_q
    _ ≤ (x.toRat.num : ℚ) / (x.toRat.den : ℚ) := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hnum_ge hden_pos.le
    _ = x.toRat := Rat.num_div_den x.toRat

/-- For `x > 0`, `leastDyadicExp x hx` is the least `p > 0` with `2^(-p) < x.toRat`. -/
def leastDyadicExp (x : Dyadic) (hx : 0 < x) : ℕ :=
  by classical exact Nat.find (exists_pos_two_pow_lt_dyadic x hx)

/-- `leastDyadicExp x hx` is strictly positive. -/
theorem leastDyadicExp_pos (x : Dyadic) (hx : 0 < x) : 0 < leastDyadicExp x hx := by
  classical exact (Nat.find_spec (exists_pos_two_pow_lt_dyadic x hx)).1

/-- `(2 : ℚ) ^ (-(leastDyadicExp x hx : ℤ)) < x.toRat`. -/
theorem leastDyadicExp_lt (x : Dyadic) (hx : 0 < x) :
    (2 : ℚ) ^ (-(leastDyadicExp x hx : ℤ)) < x.toRat := by
  classical exact (Nat.find_spec (exists_pos_two_pow_lt_dyadic x hx)).2

/-- Minimality of `leastDyadicExp x hx`. -/
theorem leastDyadicExp_le (x : Dyadic) (hx : 0 < x) {p : ℕ} (hp : 0 < p)
    (hlt : (2 : ℚ) ^ (-(p : ℤ)) < x.toRat) : leastDyadicExp x hx ≤ p := by
  classical exact Nat.find_min' (exists_pos_two_pow_lt_dyadic x hx) ⟨hp, hlt⟩

/-- `leastDyadicExp x hx` is the least element of `{p : ℕ | 0 < p ∧ 2^(-p) < x.toRat}`. -/
theorem leastDyadicExp_spec (x : Dyadic) (hx : 0 < x) :
    IsLeast {p : ℕ | 0 < p ∧ (2 : ℚ) ^ (-(p : ℤ)) < x.toRat} (leastDyadicExp x hx) :=
  ⟨⟨leastDyadicExp_pos x hx, leastDyadicExp_lt x hx⟩,
    fun _ ⟨hp, hlt⟩ ↦ leastDyadicExp_le x hx hp hlt⟩

/-- Uniqueness of `leastDyadicExp x hx`. -/
theorem leastDyadicExp_unique (x : Dyadic) (hx : 0 < x) {p : ℕ} (hp : 0 < p)
    (hlt : (2 : ℚ) ^ (-(p : ℤ)) < x.toRat)
    (hmin : ∀ q : ℕ, 0 < q → (2 : ℚ) ^ (-(q : ℤ)) < x.toRat → p ≤ q) :
    p = leastDyadicExp x hx :=
  le_antisymm (hmin _ (leastDyadicExp_pos x hx) (leastDyadicExp_lt x hx))
    (leastDyadicExp_le x hx hp hlt)

/-- When `x ≤ 1`, `x.toRat ≤ (2 : ℚ) ^ (-((leastDyadicExp x hx - 1 : ℕ) : ℤ))`. -/
theorem le_two_pow_pred_leastDyadicExp {x : Dyadic} (hx : 0 < x) (hle : x ≤ 1) :
    x.toRat ≤ (2 : ℚ) ^ (-((leastDyadicExp x hx - 1 : ℕ) : ℤ)) := by
  have hp := leastDyadicExp_pos x hx
  rcases Nat.eq_or_lt_of_le hp with h1 | hgt1
  · have hq : x.toRat ≤ 1 := by
      have := Dyadic.toRat_le_toRat_iff.mpr hle; rwa [dyadic_toRat_one] at this
    simpa [← h1] using hq
  · by_contra hlt; push Not at hlt; exact absurd (leastDyadicExp_le x hx (by omega) hlt) (by omega)

/-- For `p : ℕ`, the least positive exponent `q` with `2 ^ (-q) < 2 ^ (-p)` is `p + 1`. -/
theorem leastDyadicExp_of_pow (p : ℕ) (hp : (0 : Dyadic) < Dyadic.ofIntWithPrec 1 p) :
    leastDyadicExp (Dyadic.ofIntWithPrec 1 p) hp = p + 1 := by
  refine (leastDyadicExp_unique (Dyadic.ofIntWithPrec 1 p) hp
    (Nat.succ_pos p) ?_ ?_).symm
  · rw [dyadic_toRat_pow]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  · intro q _ hlt; rw [dyadic_toRat_pow] at hlt; by_contra hlt_q; push Not at hlt_q
    exact hlt.not_ge (zpow_le_zpow_right₀ (by norm_num) (by omega))

/-- **Unit subordinate formula (`+1`).** If `ball a b` has value `g` with `b - g ≤ 1` and `p > 0`
is the least positive integer satisfying `2^(-p) < b - g`, then `(ball a b) : 1 ≈ g + 2^(-p)`. -/
theorem balancedNumbersColon1_right {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    (hle : b - g ≤ 1) {p : ℕ} (hp : 0 < p) (hlt : (2 : ℚ) ^ (-(p : ℤ)) < (b - g).toRat)
    (hmin : ∀ q : ℕ, 0 < q → (2 : ℚ) ^ (-(q : ℤ)) < (b - g).toRat → p ≤ q) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum 1).Equiv
      (dyadicToPGame (g + Dyadic.ofIntWithPrec 1 p)) := by
  let G : PGame.{u} := ball (dyadicToPGame a) (dyadicToPGame b)
  have _ : IsNumeric G := ball_isNumeric (dyadicToPGame_lt_iff.mpr hab)
  have hag : a < g := by
    rw [← dyadicToPGame_lt_iff.{u}]
    have hltL := ((PGame.Equiv.refl _).lt_congr hg).mp (IsNumeric.moveLeft_lt G PUnit.unit)
    rwa [show G.moveLeft PUnit.unit = dyadicToPGame a from ball_moveLeft _ _ _] at hltL
  have hgb : g < b := by
    rw [← dyadicToPGame_lt_iff.{u}]
    have hltR := (hg.symm.lt_congr (PGame.Equiv.refl _)).mpr (IsNumeric.lt_moveRight G PUnit.unit)
    rwa [show G.moveRight PUnit.unit = dyadicToPGame b from ball_moveRight _ _ _] at hltR
  have hbg_pos : 0 < b - g := dyadic_lt_of_toRat (by
    rw [dyadic_toRat_zero, Dyadic.toRat_sub]; exact sub_pos.mpr (Dyadic.toRat_lt_toRat_iff.mpr hgb))
  have hp_eq : p = leastDyadicExp (b - g) hbg_pos :=
    leastDyadicExp_unique (b - g) hbg_pos hp hlt hmin
  have hle_pred : (b - g).toRat ≤ (2 : ℚ) ^ (-((p - 1 : ℕ) : ℤ)) := by
    simpa only [← hp_eq] using le_two_pow_pred_leastDyadicExp hbg_pos hle
  obtain ⟨pm, rfl⟩ : ∃ pm : ℕ, p = pm + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [Nat.add_sub_cancel] at hle_pred
  have hmeas_g : dyadicMeasure g ≤ pm := by
    cases hmg : g with
    | zero => change dyadicMeasure 0 ≤ pm; rw [dyadicMeasure_zero]; exact Nat.zero_le _
    | ofOdd ng kg hng =>
      by_cases hk : kg ≤ 0
      · rw [dyadicMeasure_ofOdd]; omega
      · obtain ⟨mg, rfl⟩ : ∃ mg : ℕ, kg = (mg + 1 : ℕ) := ⟨(kg - 1).toNat, by omega⟩
        obtain ⟨d₀, ⟨_, _, hd₀_min, hd₀_eq⟩, _⟩ := dyadicToPGame_cut_equiv.{u} a b hab
        have hd₀_g : g = d₀ :=
          dyadicToPGame_equiv_iff.mp (hg.symm.trans (by simpa only [G, ball_def] using hd₀_eq))
        let dR : Dyadic := Dyadic.ofIntWithPrec ((ng + 1) / 2) mg
        have hdR_val : dR = Dyadic.ofOdd ng (mg + 1 : ℕ) hng + Dyadic.ofIntWithPrec 1 (mg + 1) :=
          (dyadic_ofOdd_pos_option_vals ng mg hng).2
        have hdR_bd : (dyadicToPGame dR : PGame.{u}).birthday <
            (dyadicToPGame g : PGame.{u}).birthday := by
          rw [hmg, ← dyadicToPGame_ofOdd_pos_moveRight ng mg hng default]
          exact birthday_moveRight_lt _ default
        have hb_le_dR : b ≤ dR := by
          by_contra hlt_b; rw [Dyadic.not_le] at hlt_b
          exact hdR_bd.not_ge (hd₀_g ▸ hd₀_min dR
            (hag.trans (by rw [hmg, hdR_val]; exact dyadic_lt_add_pow _ _)) hlt_b)
        have hbg_le : (b - g).toRat ≤ (2 : ℚ) ^ (-((mg + 1 : ℕ) : ℤ)) := by
          have hr : b.toRat ≤ (Dyadic.ofOdd ng (mg + 1 : ℕ) hng +
              Dyadic.ofIntWithPrec 1 (mg + 1)).toRat :=
            hdR_val ▸ Dyadic.toRat_le_toRat_iff.mpr hb_le_dR
          rw [Dyadic.toRat_add, dyadic_toRat_pow, ← hmg] at hr
          rw [Dyadic.toRat_sub]; push_cast at hr ⊢; linarith
        have hmg_lt : mg + 1 < pm + 1 := by
          by_contra hge; push Not at hge
          exact (hlt.trans_le hbg_le).not_ge (zpow_le_zpow_right₀ (by norm_num) (by omega))
        rw [dyadicMeasure_ofOdd]; omega
  obtain ⟨kg, hkg⟩ := dyadic_rat_mul_zpow_of_measure_le g pm hmeas_g
  let d : Dyadic := g + Dyadic.ofIntWithPrec 1 (pm + 1)
  have hd_odd : d = Dyadic.ofOdd (2 * kg + 1) (((pm + 1 : ℕ) : ℤ)) (by omega) := by
    apply dyadic_eq_of_toRat; rw [Dyadic.toRat_add, hkg, dyadic_toRat_pow,
      Dyadic.toRat_ofOdd_eq_mul_two_pow, dyadic_zpow_step pm]; push_cast; ring
  have hd_L : ∀ i : (dyadicToPGame d : PGame.{u}).LeftMoves,
      (dyadicToPGame d : PGame.{u}).moveLeft i = dyadicToPGame g := fun i ↦ by
    have hL_eq : Dyadic.ofIntWithPrec (((2 * kg + 1) - 1) / 2) pm = g := by
      apply dyadic_eq_of_toRat
      rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, hkg, show ((2 * kg + 1) - 1) / 2 = kg by omega]
    have hmv : ∀ j : (dyadicToPGame (Dyadic.ofOdd (2 * kg + 1) (pm + 1 : ℕ) (by omega)) :
        PGame.{u}).LeftMoves,
        (dyadicToPGame (Dyadic.ofOdd (2 * kg + 1) (pm + 1 : ℕ) (by omega)) : PGame.{u}).moveLeft j
          = dyadicToPGame g := fun j ↦ by
      rw [dyadicToPGame_ofOdd_pos_moveLeft.{u} (2 * kg + 1) pm (by omega) j, hL_eq]
    revert i; rw [hd_odd]; exact hmv
  have hd_R : ∀ j : (dyadicToPGame d : PGame.{u}).RightMoves,
      (dyadicToPGame d : PGame.{u}).moveRight j =
        dyadicToPGame (g + Dyadic.ofIntWithPrec 1 pm) := fun j ↦ by
    have hR_eq : Dyadic.ofIntWithPrec (((2 * kg + 1) + 1) / 2) pm =
        g + Dyadic.ofIntWithPrec 1 pm := by
      apply dyadic_eq_of_toRat; rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_add,
        hkg, dyadic_toRat_pow, show ((2 * kg + 1) + 1) / 2 = kg + 1 by omega]; push_cast; ring
    have hmv : ∀ k : (dyadicToPGame (Dyadic.ofOdd (2 * kg + 1) (pm + 1 : ℕ) (by omega)) :
        PGame.{u}).RightMoves,
        (dyadicToPGame (Dyadic.ofOdd (2 * kg + 1) (pm + 1 : ℕ) (by omega)) : PGame.{u}).moveRight k
          = dyadicToPGame (g + Dyadic.ofIntWithPrec 1 pm) := fun k ↦ by
      rw [dyadicToPGame_ofOdd_pos_moveRight.{u} (2 * kg + 1) pm (by omega) k, hR_eq]
    revert j; rw [hd_odd]; exact hmv
  let cut : PGame.{u} := ball (dyadicToPGame g) (dyadicToPGame b)
  have _ : IsNumeric cut := ball_isNumeric (dyadicToPGame_lt_iff.mpr hgb)
  have hcut_eq : cut.Equiv (dyadicToPGame d) := by
    refine (IsNumeric.equiv_of_fits_of_not_fits (x := cut) (z := dyadicToPGame d) ?_ ?_ ?_).symm
    · refine fits_iff.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [ball_moveLeft, dyadicToPGame_lt_iff]; exact dyadic_lt_add_pow g (pm + 1)
      · rw [ball_moveRight, dyadicToPGame_lt_iff]; apply dyadic_lt_of_toRat; dsimp only [d]
        rw [Dyadic.toRat_add, dyadic_toRat_pow]
        rw [Dyadic.toRat_sub] at hlt; push_cast at hlt ⊢; linarith
    · intro i hfits; have hlt_g := (fits_iff.mp hfits).1 default
      rw [ball_moveLeft, hd_L i] at hlt_g; exact lt_irrefl _ hlt_g
    · intro j hfits; have hlt_b := (fits_iff.mp hfits).2 default
      rw [ball_moveRight, hd_R j, dyadicToPGame_lt_iff, ← Dyadic.toRat_lt_toRat_iff,
        Dyadic.toRat_add, dyadic_toRat_pow] at hlt_b
      rw [Dyadic.toRat_sub] at hle_pred; linarith
  exact (ball_ordinalSum_one_of_eq_right hg (fun _ ↦ ball_moveRight _ _ _)).equiv.trans hcut_eq

/-- **Unit subordinate formula (`-1`).** If `ball a b` has value `g` with `g - a ≤ 1` and `q > 0`
is the least positive integer satisfying `2^(-q) < g - a`, then `(ball a b) : (-1) ≈ g - 2^(-q)`. -/
theorem balancedNumbersColon1_left {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    (hle : g - a ≤ 1) {q : ℕ} (hq : 0 < q) (hlt : (2 : ℚ) ^ (-(q : ℤ)) < (g - a).toRat)
    (hmin : ∀ r : ℕ, 0 < r → (2 : ℚ) ^ (-(r : ℤ)) < (g - a).toRat → q ≤ r) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum (-1)).Equiv
      (dyadicToPGame (g - Dyadic.ofIntWithPrec 1 q)) := by
  have hgap_eq := dyadic_neg_sub_neg a g
  have hr := balancedNumbersColon1_right.{u} (dyadic_neg_lt_neg hab)
    (ball_neg_dyadic_equivModDom a b g hg).2.2 (hgap_eq ▸ hle) hq (hgap_eq ▸ hlt)
    fun r hr hlt' ↦ hmin r hr (hgap_eq ▸ hlt')
  have hsub : -(-g + Dyadic.ofIntWithPrec 1 q) = g - Dyadic.ofIntWithPrec 1 q := by
    apply dyadic_eq_of_toRat; simp only [Dyadic.toRat_neg, Dyadic.toRat_add, Dyadic.toRat_sub]; ring
  have hneg := ball_dyadic_ordinalSum_neg_eq_neg hg 1; rw [intToPGame_one] at hneg
  exact hneg.trans (hr.neg.trans (by rw [← hsub]; exact (dyadicToPGame_neg_equiv _).symm))

/-- **Unit subordinate formula (`+1`, short pre-game form).** -/
theorem balancedNumbersColon1_right_pgame {a b : PGame.{u}} [IsShort a] [IsShort b]
    [IsNumeric a] [IsNumeric b] (hab : a < b) (hle : b - ball a b ≤ 1) {p : ℕ} (hp : 0 < p)
    (hlt : (dyadicToPGame (Dyadic.ofIntWithPrec 1 p) : PGame.{u}) < b - ball a b)
    (hmin : ∀ q : ℕ, 0 < q →
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 q) : PGame.{u}) < b - ball a b → p ≤ q) :
    ((ball a b).ordinalSum 1).Equiv (ball a b + dyadicToPGame (Dyadic.ofIntWithPrec 1 p)) := by
  obtain ⟨da, db, dg, hdab, hmod, hd_g, hdg, hgap_eq⟩ := ball_pgame_to_dyadic hab
  have hd_le : db - dg ≤ 1 := by
    rw [← dyadicToPGame_le_iff.{u}, dyadicToPGame_one]
    exact (hgap_eq.le_congr (PGame.Equiv.refl 1)).mp hle
  have hd_lt : ∀ q : ℕ, (dyadicToPGame (Dyadic.ofIntWithPrec 1 q) : PGame.{u}) < b - ball a b ↔
      (2 : ℚ) ^ (-(q : ℤ)) < (db - dg).toRat := fun q ↦ by
    rw [(PGame.Equiv.refl _).lt_congr hgap_eq, dyadicToPGame_lt_iff, ← Dyadic.toRat_lt_toRat_iff,
      dyadic_toRat_pow]
  have hr := balancedNumbersColon1_right hdab hd_g hd_le hp ((hd_lt p).mp hlt)
    fun q hq hq_lt ↦ hmin q hq ((hd_lt q).mpr hq_lt)
  exact ((hmod.ordinalSum_left 1).equiv.trans hr).trans
    ((dyadicToPGame_add_equiv dg _).trans (hdg.symm.add_congr (PGame.Equiv.refl _)))

/-- **Unit subordinate formula (`-1`, short pre-game form).** -/
theorem balancedNumbersColon1_left_pgame {a b : PGame.{u}} [IsShort a] [IsShort b]
    [IsNumeric a] [IsNumeric b] (hab : a < b) (hle : ball a b - a ≤ 1) {q : ℕ} (hq : 0 < q)
    (hlt : (dyadicToPGame (Dyadic.ofIntWithPrec 1 q) : PGame.{u}) < ball a b - a)
    (hmin : ∀ r : ℕ, 0 < r →
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 r) : PGame.{u}) < ball a b - a → q ≤ r) :
    ((ball a b).ordinalSum (-1)).Equiv (ball a b - dyadicToPGame (Dyadic.ofIntWithPrec 1 q)) := by
  have _ : IsNumeric (ball a b) := ball_isNumeric hab
  have hgap_eq := pgame_ball_neg_gap_equiv a b
  have hlt' : ∀ r : ℕ, (dyadicToPGame (Dyadic.ofIntWithPrec 1 r) : PGame.{u}) <
      -a - ball (-b) (-a) ↔
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 r) : PGame.{u}) < ball a b - a := fun _ ↦
    (PGame.Equiv.refl _).lt_congr hgap_eq
  have hr := balancedNumbersColon1_right_pgame (PGame.neg_lt_neg_iff.mpr hab)
    ((hgap_eq.le_congr (PGame.Equiv.refl 1)).mpr hle) hq ((hlt' q).mpr hlt)
    fun r hr hlt_r ↦ hmin r hr ((hlt' r).mp hlt_r)
  have hneg_lhs : ((ball a b).ordinalSum (-1)).Equiv (-((ball (-b) (-a)).ordinalSum 1)) := by
    rw [neg_ordinalSum, ball_neg, neg_neg, neg_neg]
  exact hneg_lhs.trans (hr.neg.trans (pgame_neg_ball_add_equiv a b _))

/-- Gap-bound sharpness witness `{0 | 4}`: `G = {0 | 4}` has value `1` (`4 - 1 = 3 > 1`) and
`G : 1 ≈ 2`, whereas `1 + 2^(-p) < 2` for every `p > 0`. -/
theorem not_balancedNumbersColon1_without_gap_le_one :
    let G : PGame.{u} := ball 0 (dyadicToPGame 4)
    G.Equiv 1 ∧ (G.ordinalSum 1).Equiv (dyadicToPGame 2) ∧
      ∀ p : ℕ, 0 < p → (1 : ℚ) + (2 : ℚ) ^ (-(p : ℤ)) < 2 := by
  let G : PGame.{u} := ball 0 (dyadicToPGame 4)
  have hG1 : G.Equiv 1 := ball_zero_gt_one_equiv_one (by decide)
  have hG1_sum : (G.ordinalSum 1).Equiv (dyadicToPGame 2) := by
    have _ : IsNumeric G := by
      refine ball_isNumeric ?_; rw [← dyadicToPGame_zero, dyadicToPGame_lt_iff]; decide
    exact (ball_ordinalSum_one_of_eq_right hG1 (fun _ ↦ ball_moveRight _ _ _)).equiv.trans
      (ball_one_gt_two_equiv_two (by decide))
  refine ⟨hG1, hG1_sum, fun p hp ↦ ?_⟩
  have hhalf : (2 : ℚ) ^ (-(p : ℤ)) ≤ 1 / 2 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_eq
    (by norm_num : (2 : ℚ) ^ (-1 : ℤ) = 1 / 2)
  linarith

/-! ### 4. General Ordinal Sum Theorem -/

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
         fun _ ↦ ⟨default, by
           rw [ordinalSum_moveLeft_inr, one_moveLeft, natToPGame_succ_moveLeft]
           exact (ordinalSum_zero_equiv _).le⟩⟩,
      fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, by
        rw [ordinalSum_moveLeft_inr, one_moveLeft, natToPGame_succ_moveLeft]
        exact (ordinalSum_zero_equiv _).ge⟩),
      forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ j.elim, fun j' ↦ j'.elim⟩, fun j ↦ j.elim⟩

private theorem ordinalSum_natToPGame_moveRight_eq (G : PGame.{u}) (m : ℕ) :
    (∀ j : (G.ordinalSum (natToPGame m)).RightMoves,
      ∃ j₀ : G.RightMoves, (G.ordinalSum (natToPGame m)).moveRight j = G.moveRight j₀) ∧
    (∀ j₀ : G.RightMoves, ∃ j : (G.ordinalSum (natToPGame m)).RightMoves,
      (G.ordinalSum (natToPGame m)).moveRight j = G.moveRight j₀) := by
  refine ⟨fun j ↦ ?_,
    fun j₀ ↦ ⟨toRightMovesOrdinalSum.symm (Sum.inl j₀), ordinalSum_moveRight_inl _ _⟩⟩
  obtain ⟨s, rfl⟩ := toRightMovesOrdinalSum.symm.surjective j
  rcases s with j₀ | j'
  · exact ⟨j₀, ordinalSum_moveRight_inl _ _⟩
  · have hEmpty : IsEmpty (natToPGame m : PGame.{u}).RightMoves := inferInstance
    exact (hEmpty.false j').elim

/-- Inductive ball-reduction helper (short pre-game positive integer form). -/
theorem ball_ordinalSum_nat_equivModDom_pgame {a b v : PGame.{u}} [IsNumeric a] [IsNumeric b]
    (hab : a < b) {k : ℕ} (hk : 0 < k)
    (hv : ((ball a b).ordinalSum (intToPGame (k - 1))).Equiv v) :
    ((ball a b).ordinalSum (intToPGame k)).EquivModDom (ball v b) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, intToPGame_ofNat] at hv
  let G : PGame.{u} := ball a b; have _ : IsNumeric G := ball_isNumeric hab
  have h1 : (G.ordinalSum (intToPGame (m + 1))).EquivModDom
      (G.ordinalSum ((natToPGame m).ordinalSum 1)) := by
    rw [show (m + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, intToPGame_ofNat]
    exact (natToPGame_ordinalSum_one_equivModDom m).symm.ordinalSum_right G
  have h2 : (G.ordinalSum ((natToPGame m).ordinalSum 1)).EquivModDom
      ((G.ordinalSum (natToPGame m)).ordinalSum 1) :=
    (Relabelling.ordinalSumAssoc G (natToPGame m) 1).symm.equivModDom
  have hR := ordinalSum_natToPGame_moveRight_eq G m
  have h4 : (mk PUnit (G.ordinalSum (natToPGame m)).RightMoves
      (fun _ ↦ G.ordinalSum (natToPGame m)) (G.ordinalSum (natToPGame m)).moveRight).EquivModDom
      (ball v b) := by
    rw [equivModDom_iff]; simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
    refine ⟨fun _ ↦ ⟨default, by rw [ball_moveLeft]; exact hv.le⟩,
      fun _ ↦ ⟨default, by rw [ball_moveLeft]; exact hv.ge⟩, fun j ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨j₀, hj₀⟩ := hR.1 j; exact ⟨default, by rw [hj₀, ball_moveRight, ball_moveRight]⟩
    · obtain ⟨j, hj⟩ := hR.2 default; exact ⟨j, by rw [hj, ball_moveRight, ball_moveRight]⟩
  exact h1.trans (h2.trans ((ordinalSum_one_equivModDom _).trans h4))

/-- Inductive ball-reduction helper (dyadic positive integer form). -/
theorem ball_ordinalSum_nat_equivModDom {a b v : Dyadic} (hab : a < b) {k : ℕ} (hk : 0 < k)
    (hv : ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum
      (intToPGame (k - 1))).Equiv (dyadicToPGame v)) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum
      (intToPGame k)).EquivModDom (ball (dyadicToPGame v) (dyadicToPGame b)) :=
  ball_ordinalSum_nat_equivModDom_pgame (dyadicToPGame_lt_iff.mpr hab) hk hv

/-- Inductive ball-reduction helper (short pre-game negative integer form). -/
theorem ball_ordinalSum_neg_nat_equivModDom_pgame {a b v : PGame.{u}} [IsNumeric a] [IsNumeric b]
    (hab : a < b) {k : ℕ} (hk : 0 < k)
    (hv : ((ball a b).ordinalSum (intToPGame (-((k - 1 : ℕ) : ℤ)))).Equiv v) :
    ((ball a b).ordinalSum (intToPGame (-(k : ℤ)))).EquivModDom (ball a v) := by
  have heq : ((-(ball a b)).ordinalSum (intToPGame ((k : ℤ) - 1))).Equiv
      (-((ball a b).ordinalSum (intToPGame (-((k - 1 : ℕ) : ℤ))))) := by
    rw [neg_ordinalSum, show (-((k - 1 : ℕ) : ℤ)) = -((k : ℤ) - 1) by omega, intToPGame_neg,
      neg_neg]
  have hneg := (ball_ordinalSum_nat_equivModDom_pgame (v := -v) (PGame.neg_lt_neg_iff.mpr hab) hk
    (by rw [← ball_neg]; exact heq.trans hv.neg)).neg
  rw [neg_ordinalSum, ball_neg, neg_neg, neg_neg, ← intToPGame_neg, ball_neg, neg_neg,
    neg_neg] at hneg; exact hneg

/-- Inductive ball-reduction helper (dyadic negative integer form). -/
theorem ball_ordinalSum_neg_nat_equivModDom {a b v : Dyadic} (hab : a < b) {k : ℕ} (hk : 0 < k)
    (hv : ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum
      (intToPGame (-((k - 1 : ℕ) : ℤ)))).Equiv (dyadicToPGame v)) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum
      (intToPGame (-(k : ℤ)))).EquivModDom (ball (dyadicToPGame a) (dyadicToPGame v)) :=
  ball_ordinalSum_neg_nat_equivModDom_pgame (dyadicToPGame_lt_iff.mpr hab) hk hv

private def greedyState (r : Dyadic) (hr : 0 < r) : ℕ → { d : Dyadic // 0 < d }
  | 0 => ⟨r, hr⟩
  | i + 1 =>
    let st := greedyState r hr i; let p := leastDyadicExp st.1 st.2
    ⟨st.1 - Dyadic.ofIntWithPrec 1 p, dyadic_lt_of_toRat (by
      rw [dyadic_toRat_zero, Dyadic.toRat_sub, dyadic_toRat_pow]
      exact sub_pos.mpr (leastDyadicExp_lt st.1 st.2))⟩

/-- Greedy positive dyadic exponent sequence `greedyExpSeq r hr : ℕ → ℕ`. -/
def greedyExpSeq (r : Dyadic) (hr : 0 < r) (i : ℕ) : ℕ :=
  leastDyadicExp (greedyState r hr i).1 (greedyState r hr i).2

/-- Every term of `greedyExpSeq r hr` is strictly positive. -/
theorem greedyExpSeq_pos (r : Dyadic) (hr : 0 < r) (i : ℕ) : 0 < greedyExpSeq r hr i :=
  leastDyadicExp_pos _ _

private theorem greedyState_eq_sub (r : Dyadic) (hr : 0 < r) (i : ℕ) :
    (greedyState r hr i).1 = r - ∑ j : Fin i, Dyadic.ofIntWithPrec 1 (greedyExpSeq r hr j.1) := by
  induction i with
  | zero => simp [greedyState]
  | succ i ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    change (greedyState r hr i).1 - Dyadic.ofIntWithPrec 1 (greedyExpSeq r hr i) = _
    rw [ih]; apply dyadic_eq_of_toRat; simp only [Dyadic.toRat_sub, Dyadic.toRat_add]; ring

private theorem greedyState_toRat (r : Dyadic) (hr : 0 < r) (i : ℕ) :
    (greedyState r hr i).1.toRat =
      r.toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(greedyExpSeq r hr j.1 : ℤ)) := by
  rw [greedyState_eq_sub, Dyadic.toRat_sub, dyadic_toRat_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ dyadic_toRat_pow _

private theorem greedyState_le_self (r : Dyadic) (hr : 0 < r) (i : ℕ) :
    (greedyState r hr i).1 ≤ r := by
  rw [greedyState_eq_sub, ← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_sub, dyadic_toRat_sum]
  have hnn : 0 ≤ ∑ j : Fin i, (Dyadic.ofIntWithPrec 1 (greedyExpSeq r hr j.1)).toRat :=
    Finset.sum_nonneg fun j _ ↦ by rw [dyadic_toRat_pow]; exact (zpow_pos (by norm_num) _).le
  linarith

/-- Strict positivity of the remainder `r - ∑ j < i, 2^(-greedyExpSeq r hr j)`. -/
theorem greedyExpSeq_sum_lt (r : Dyadic) (hr : 0 < r) (i : ℕ) :
    ∑ j : Fin i, (2 : ℚ) ^ (-(greedyExpSeq r hr j.1 : ℤ)) < r.toRat := by
  have hpos : (0 : ℚ) < (greedyState r hr i).1.toRat := by
    rw [← dyadic_toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (greedyState r hr i).2
  rw [greedyState_toRat] at hpos; linarith

/-- Least-exponent characterization of `greedyExpSeq r hr i` on the `i`-th dyadic remainder. -/
theorem greedyExpSeq_spec (r : Dyadic) (hr : 0 < r) (i : ℕ) :
    IsLeast {p : ℕ | 0 < p ∧
      (2 : ℚ) ^ (-(p : ℤ)) < r.toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(greedyExpSeq r hr j.1 : ℤ))}
      (greedyExpSeq r hr i) := by
  rw [← greedyState_toRat r hr i]; exact leastDyadicExp_spec _ _

/-- Uniqueness of any sequence `α : ℕ → ℕ` satisfying the greedy `IsLeast` condition up to `k`. -/
theorem eq_greedyExpSeq_of_isLeast {r : Dyadic} (hr : 0 < r) {k : ℕ} {α : ℕ → ℕ}
    (hα : ∀ i < k, IsLeast {p : ℕ | 0 < p ∧
      (2 : ℚ) ^ (-(p : ℤ)) < r.toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(α j.1 : ℤ))} (α i)) :
    ∀ i < k, α i = greedyExpSeq r hr i := by
  intro i; induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hik
    have hsum_eq : ∑ j : Fin i, (2 : ℚ) ^ (-(α j.1 : ℤ)) =
        ∑ j : Fin i, (2 : ℚ) ^ (-(greedyExpSeq r hr j.1 : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [ih j.1 j.2 (j.2.trans hik)]
    have h1 := hα i hik; have h2 := greedyExpSeq_spec r hr i; rw [hsum_eq] at h1
    exact le_antisymm (h1.2 h2.1) (h2.2 h1.1)

private theorem gameOsInteger_greedy_aux {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    (hr : 0 < b - g) (hle : b - g ≤ 1) (k : ℕ) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum (intToPGame k)).Equiv
      (dyadicToPGame (g + ∑ i : Fin k, Dyadic.ofIntWithPrec 1 (greedyExpSeq (b - g) hr i.1))) := by
  let G : PGame.{u} := ball (dyadicToPGame a) (dyadicToPGame b); let r : Dyadic := b - g
  let s : ℕ → Dyadic := fun m ↦ g + ∑ i : Fin m, Dyadic.ofIntWithPrec 1 (greedyExpSeq r hr i.1)
  have hs_gap : ∀ m : ℕ, b - s m = (greedyState r hr m).1 := fun m ↦ by
    rw [greedyState_eq_sub]; dsimp only [r, s]; apply dyadic_eq_of_toRat
    rw [Dyadic.toRat_sub, Dyadic.toRat_sub, Dyadic.toRat_sub, Dyadic.toRat_add]; ring
  have hs_lt : ∀ m : ℕ, s m < b := fun m ↦ dyadic_lt_of_toRat (by
    have hpos : (0 : ℚ) < (b - s m).toRat := by
      rw [hs_gap m, ← dyadic_toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (greedyState r hr m).2
    rw [Dyadic.toRat_sub] at hpos; linarith)
  have hs_le1 : ∀ m : ℕ, b - s m ≤ 1 := fun m ↦ by
    rw [hs_gap m]; exact (greedyState_le_self r hr m).trans hle
  change (G.ordinalSum (intToPGame k)).Equiv (dyadicToPGame (s k))
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · simp only [s, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero,
        intToPGame_zero]; exact (ordinalSum_zero_equiv G).trans hg
    · rcases m with _ | n
      · have hs1 : s 1 = g + Dyadic.ofIntWithPrec 1 (greedyExpSeq r hr 0) := by
          dsimp only [s]; rw [Fin.sum_univ_one]; rfl
        change (G.ordinalSum (intToPGame 1)).Equiv (dyadicToPGame (s 1))
        rw [intToPGame_one, hs1]; have hspec := greedyExpSeq_spec r hr 0
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hspec
        exact balancedNumbersColon1_right hab hg hle hspec.1.1 hspec.1.2
          fun q hq hlt ↦ hspec.2 ⟨hq, hlt⟩
      · have hG'_mod : (G.ordinalSum (intToPGame (n + 1))).EquivModDom
            (ball (dyadicToPGame (s n)) (dyadicToPGame b)) :=
          ball_ordinalSum_nat_equivModDom hab (Nat.succ_pos n) (by
            simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using ih n (by omega))
        have hspec := greedyExpSeq_spec r hr (n + 1)
        rw [← show (b - s (n + 1)).toRat =
            r.toRat - ∑ j : Fin (n + 1), (2 : ℚ) ^ (-(greedyExpSeq r hr j.1 : ℤ)) by
          rw [hs_gap (n + 1), greedyState_toRat]] at hspec
        have hcol1 := balancedNumbersColon1_right (hs_lt n)
          (hG'_mod.symm.equiv.trans (ih (n + 1) (by omega))) (hs_le1 (n + 1))
          hspec.1.1 hspec.1.2 fun q hq hlt ↦ hspec.2 ⟨hq, hlt⟩
        have hs_step : s (n + 1) + Dyadic.ofIntWithPrec 1 (greedyExpSeq r hr (n + 1)) =
            s (n + 1 + 1) := by
          dsimp only [s]
          rw [Fin.sum_univ_castSucc (n := n + 1)]; simp only [Fin.val_castSucc, Fin.val_last]
          rw [← add_assoc]
        have hsum_step : (G.ordinalSum (intToPGame ((n + 1 + 1 : ℕ) : ℤ))).Equiv
            ((ball (dyadicToPGame (s n)) (dyadicToPGame b) : PGame.{u}).ordinalSum 1) := by
          have h1 : (G.ordinalSum (intToPGame ((n + 1 + 1 : ℕ) : ℤ))).EquivModDom
              (G.ordinalSum ((natToPGame (n + 1)).ordinalSum 1)) := by
            rw [intToPGame_ofNat]
            exact (natToPGame_ordinalSum_one_equivModDom (n + 1)).symm.ordinalSum_right G
          have h3 : ((G.ordinalSum (natToPGame (n + 1))).ordinalSum 1).EquivModDom
              ((ball (dyadicToPGame (s n)) (dyadicToPGame b) : PGame.{u}).ordinalSum 1) := by
            rw [← intToPGame_ofNat]; exact hG'_mod.ordinalSum_left 1
          exact (h1.trans
            ((Relabelling.ordinalSumAssoc G (natToPGame (n + 1)) 1).symm.equivModDom.trans
              h3)).equiv
        exact hsum_step.trans (by rwa [hs_step] at hcol1)

/-- **General Ordinal Sum Theorem (positive integer subordinate).** If `k > 0`, `ball a b` has
value `g` with `b - g ≤ 1`, and each `α i` (`i < k`) is the least positive integer with
`2^(-α i) < b - g - ∑ j < i, 2^(-α j)`, then `(ball a b) : k ≈ g + ∑ i < k, 2^(-α i)`. -/
theorem gameOsInteger_pos {k : ℕ} (hk : 0 < k) {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    (hle : b - g ≤ 1) (α : ℕ → ℕ)
    (hα : ∀ i < k, IsLeast {p : ℕ | 0 < p ∧
      (2 : ℚ) ^ (-(p : ℤ)) < (b - g).toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(α j.1 : ℤ))} (α i)) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum (intToPGame k)).Equiv
      (dyadicToPGame (g + ∑ i : Fin k, Dyadic.ofIntWithPrec 1 (α i))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  let G : PGame.{u} := ball (dyadicToPGame a) (dyadicToPGame b)
  have _ : IsNumeric G := ball_isNumeric (dyadicToPGame_lt_iff.mpr hab)
  have hgb : g < b := by
    rw [← dyadicToPGame_lt_iff.{u}]
    have hltR := (hg.symm.lt_congr (PGame.Equiv.refl _)).mpr (IsNumeric.lt_moveRight G PUnit.unit)
    rwa [show G.moveRight PUnit.unit = dyadicToPGame b from ball_moveRight _ _ _] at hltR
  have hr : 0 < b - g := dyadic_lt_of_toRat (by
    rw [dyadic_toRat_zero, Dyadic.toRat_sub]; exact sub_pos.mpr (Dyadic.toRat_lt_toRat_iff.mpr hgb))
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [eq_greedyExpSeq_of_isLeast hr hα i.1 i.2]]
  exact gameOsInteger_greedy_aux hab hg hr hle (m + 1)

/-- **General Ordinal Sum Theorem (positive subordinate, additive pre-game form).** -/
theorem gameOsInteger_pos_add {k : ℕ} (hk : 0 < k) {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    (hle : b - g ≤ 1) (α : ℕ → ℕ)
    (hα : ∀ i < k, IsLeast {p : ℕ | 0 < p ∧
      (2 : ℚ) ^ (-(p : ℤ)) < (b - g).toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(α j.1 : ℤ))} (α i)) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum (intToPGame k)).Equiv
      (dyadicToPGame g + dyadicToPGame (∑ i : Fin k, Dyadic.ofIntWithPrec 1 (α i))) :=
  (gameOsInteger_pos hk hab hg hle α hα).trans (dyadicToPGame_add_equiv _ _)

/-- **General Ordinal Sum Theorem (positive subordinate, surreal value form).** -/
theorem gameOsInteger_pos_surreal {k : ℕ} (hk : 0 < k) {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    (hle : b - g ≤ 1) (α : ℕ → ℕ)
    (hα : ∀ i < k, IsLeast {p : ℕ | 0 < p ∧
      (2 : ℚ) ^ (-(p : ℤ)) < (b - g).toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(α j.1 : ℤ))} (α i)) :
    let G : PGame.{u} := ball (dyadicToPGame a) (dyadicToPGame b)
    have _ : IsNumeric G := ball_isNumeric (dyadicToPGame_lt_iff.mpr hab)
    Surreal.mk (G.ordinalSum (intToPGame k)) =
      Surreal.mk (dyadicToPGame g) +
        ∑ i : Fin k, Surreal.ofDyadic (Dyadic.ofIntWithPrec 1 (α i)) := by
  intro G _; have heq := gameOsInteger_pos hk hab hg hle α hα; rw [← Surreal.mk_eq_mk] at heq
  rw [heq, Surreal.mk_dyadicToPGame, map_add, map_sum]; rfl

/-- **General Ordinal Sum Theorem (negative integer subordinate).** If `k > 0`, `ball a b` has
value `g` with `g - a ≤ 1`, and each `β i` (`i < k`) is the least positive integer with
`2^(-β i) < g - a - ∑ j < i, 2^(-β j)`, then `(ball a b) : (-k) ≈ g - ∑ i < k, 2^(-β i)`. -/
theorem gameOsInteger_neg {k : ℕ} (hk : 0 < k) {a b g : Dyadic} (hab : a < b)
    (hg : (ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).Equiv (dyadicToPGame g))
    (hle : g - a ≤ 1) (β : ℕ → ℕ)
    (hβ : ∀ i < k, IsLeast {p : ℕ | 0 < p ∧
      (2 : ℚ) ^ (-(p : ℤ)) < (g - a).toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(β j.1 : ℤ))} (β i)) :
    ((ball (dyadicToPGame a) (dyadicToPGame b) : PGame.{u}).ordinalSum
      (intToPGame (-(k : ℤ)))).Equiv
      (dyadicToPGame (g - ∑ i : Fin k, Dyadic.ofIntWithPrec 1 (β i))) := by
  have hgap_eq := dyadic_neg_sub_neg a g
  have hr := gameOsInteger_pos.{u} hk (dyadic_neg_lt_neg hab)
    (ball_neg_dyadic_equivModDom a b g hg).2.2 (hgap_eq ▸ hle) β fun i hi ↦ hgap_eq ▸ hβ i hi
  have hsub : -(-g + ∑ i : Fin k, Dyadic.ofIntWithPrec 1 (β i)) =
      g - ∑ i : Fin k, Dyadic.ofIntWithPrec 1 (β i) := by
    apply dyadic_eq_of_toRat; simp only [Dyadic.toRat_neg, Dyadic.toRat_add, Dyadic.toRat_sub]; ring
  exact (ball_dyadic_ordinalSum_neg_eq_neg hg k).trans
    (hr.neg.trans (by rw [← hsub]; exact (dyadicToPGame_neg_equiv _).symm))

/-- **General Ordinal Sum Theorem (positive subordinate, short pre-game form).** -/
theorem gameOsInteger_pos_pgame {k : ℕ} (hk : 0 < k) {a b : PGame.{u}} [IsShort a] [IsShort b]
    [IsNumeric a] [IsNumeric b] (hab : a < b) (hle : b - ball a b ≤ 1) (α : ℕ → ℕ)
    (hα : ∀ i < k, IsLeast {p : ℕ | 0 < p ∧
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 p) : PGame.{u}) <
        b - ball a b - dyadicToPGame (∑ j : Fin i, Dyadic.ofIntWithPrec 1 (α j.1))} (α i)) :
    ((ball a b).ordinalSum (intToPGame k)).Equiv
      (ball a b + dyadicToPGame (∑ i : Fin k, Dyadic.ofIntWithPrec 1 (α i))) := by
  obtain ⟨da, db, dg, hdab, hmod, hd_g, hdg, hgap_eq⟩ := ball_pgame_to_dyadic hab
  have hd_le : db - dg ≤ 1 := by
    rw [← dyadicToPGame_le_iff.{u}, dyadicToPGame_one]
    exact (hgap_eq.le_congr (PGame.Equiv.refl 1)).mp hle
  have hset_eq : ∀ i : ℕ,
      {p : ℕ | 0 < p ∧ (dyadicToPGame (Dyadic.ofIntWithPrec 1 p) : PGame.{u}) <
        b - ball a b - dyadicToPGame (∑ j : Fin i, Dyadic.ofIntWithPrec 1 (α j.1))} =
      {p : ℕ | 0 < p ∧ (2 : ℚ) ^ (-(p : ℤ)) <
        (db - dg).toRat - ∑ j : Fin i, (2 : ℚ) ^ (-(α j.1 : ℤ))} := fun i ↦ by
    ext p; refine and_congr_right fun _ ↦ ?_
    have hrem : (b - ball a b - dyadicToPGame (∑ j : Fin i, Dyadic.ofIntWithPrec 1 (α j.1))).Equiv
        (dyadicToPGame (db - dg - ∑ j : Fin i, Dyadic.ofIntWithPrec 1 (α j.1))) :=
      (hgap_eq.sub_congr (PGame.Equiv.refl _)).trans (dyadicToPGame_sub_equiv _ _).symm
    rw [(PGame.Equiv.refl _).lt_congr hrem, dyadicToPGame_lt_iff, ← Dyadic.toRat_lt_toRat_iff,
      dyadic_toRat_pow, Dyadic.toRat_sub, dyadic_toRat_sum,
      Finset.sum_congr rfl fun j _ ↦ dyadic_toRat_pow _]
  have hr := gameOsInteger_pos hk hdab hd_g hd_le α fun i hi ↦ by
    simpa only [hset_eq i] using hα i hi
  exact ((hmod.ordinalSum_left _).equiv.trans hr).trans
    ((dyadicToPGame_add_equiv _ _).trans (hdg.symm.add_congr (PGame.Equiv.refl _)))

/-- **General Ordinal Sum Theorem (negative subordinate, short pre-game form).** -/
theorem gameOsInteger_neg_pgame {k : ℕ} (hk : 0 < k) {a b : PGame.{u}} [IsShort a] [IsShort b]
    [IsNumeric a] [IsNumeric b] (hab : a < b) (hle : ball a b - a ≤ 1) (β : ℕ → ℕ)
    (hβ : ∀ i < k, IsLeast {p : ℕ | 0 < p ∧
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 p) : PGame.{u}) <
        ball a b - a - dyadicToPGame (∑ j : Fin i, Dyadic.ofIntWithPrec 1 (β j.1))} (β i)) :
    ((ball a b).ordinalSum (intToPGame (-(k : ℤ)))).Equiv
      (ball a b - dyadicToPGame (∑ i : Fin k, Dyadic.ofIntWithPrec 1 (β i))) := by
  have _ : IsNumeric (ball a b) := ball_isNumeric hab
  have hgap_eq := pgame_ball_neg_gap_equiv a b
  have hset_eq : ∀ i : ℕ,
      {p : ℕ | 0 < p ∧ (dyadicToPGame (Dyadic.ofIntWithPrec 1 p) : PGame.{u}) <
        -a - ball (-b) (-a) - dyadicToPGame (∑ j : Fin i, Dyadic.ofIntWithPrec 1 (β j.1))} =
      {p : ℕ | 0 < p ∧ (dyadicToPGame (Dyadic.ofIntWithPrec 1 p) : PGame.{u}) <
        ball a b - a - dyadicToPGame (∑ j : Fin i, Dyadic.ofIntWithPrec 1 (β j.1))} := fun i ↦ by
    ext p; exact and_congr_right fun _ ↦
      (PGame.Equiv.refl _).lt_congr (hgap_eq.sub_congr (PGame.Equiv.refl _))
  have hr := gameOsInteger_pos_pgame hk (PGame.neg_lt_neg_iff.mpr hab)
    ((hgap_eq.le_congr (PGame.Equiv.refl 1)).mpr hle) β fun i hi ↦ by
      simpa only [hset_eq i] using hβ i hi
  have hneg_lhs : ((ball a b).ordinalSum (intToPGame (-(k : ℤ)))).Equiv
      (-((ball (-b) (-a)).ordinalSum (intToPGame k))) := by
    rw [neg_ordinalSum, ball_neg, neg_neg, neg_neg, intToPGame_neg]
  exact hneg_lhs.trans (hr.neg.trans (pgame_neg_ball_add_equiv a b _))

end Papers.arxiv_2305_16516

end

