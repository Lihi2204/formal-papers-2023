module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Neil McKay, "Ordinal Sums
   of Numbers", arXiv:2305.16516 (v1), https://arxiv.org/abs/2305.16516v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16516.TowersDef
public import Papers.arxiv_2305_16516.Preliminaries

import Mathlib.Tactic.Linarith

/-!
# Formalization Notes Counterexamples for Ordinal Sums of Numbers

This module provides compiling, self-contained formal counterexamples on canonical pre-game,
dyadic, and tower carriers for five compiled-source statement discrepancies in Alexander Clow and
Neil McKay's preprint *"Ordinal Sums of Numbers"* (`arXiv:2305.16516v1`), proved under standard
Lean axioms:

1. **Canonical-radius hypothesis (`prop: canonical radius`, `main.tex` line 461)**:
   the statement asks that `a` be balanced (or `p = 0`) rather than odd (or `p = 0`). Since every
   integer is balanced (for example `dyadicBall 2 (-1) = {1 | 3}` has value `2`), `m = 1 = 2 / 2^1`
   with `a = 2, p = 1` admits the balanced ball `dyadicBall 1 (-1) = {0 | 2}` of radius
   `Δ = -1 < -1 / 2^1` (`erratum1_prop_canonical_radius_counterexample`).
2. **Same-sign hypothesis in story subtraction (`Lemma n-mTeq0+k`, `main.tex` line 492)**:
   without assuming that `n` and `m` have the same sign (`0 < n * m`), taking `n = 1, m = -1, k = 2`
   makes both `intToPGame 1` and `intToPGame (-m) = intToPGame 1` positive integers with empty
   `RightMoves`. Hence `intToPGame 1 + intToPGame 1` is not equivalent modulo domination to
   `{1 | 3}` or `specialInt 2`, and `(intToPGame 1 + intToPGame 1) : 1` has value `3` whereas
   `(specialInt 2) : 1` has value `5 / 2` (`erratum2_n_sub_m_counterexample`,
   `erratum2_ordinalSum_values`).
3. **Sign and exponent in tower constructions (`Corollary canonicalTower`, `main.tex` line 564,
   and `LeaningTower` proof step, lines 545–555)**:
   - Every tower whose stories all have nonnegative integer value represents a nonnegative pre-game
     (`tower_nonneg_of_stories_nonneg`), so the non-integer canonical dyadic `-1 / 2` cannot be
     represented by any tower built from `specialZero`, `1`, and `specialInt k` with `k > 0`
     (`erratum3_canonicalTower_counterexample`).
   - In the inductive step of `LeaningTower`, when `x = a / 2^p` has `a ≡ 1 (mod 4)` and integer
     left option `z = x - 2^(-p)` (so `a - 1 = 2^l * c` with `l > p`, for example `x = 9 / 4`
     with `a = 9, p = 2, z = 2, l = 3`), placing `l - 1 = 2` copies of `specialZero` on
     `dyadicBall 2 (-1)` produces `dyadicBall 2 (-1 / 4)` rather than `dyadicBall 2 (-1 / 2)`, so
     the resulting tower has value `17 / 8 ≠ 9 / 4` (`erratum3_proof_exponent_counterexample`,
     `erratum3_proof_exponent_tower_counterexample`).
4. **Positivity hypothesis on integer bases in Table 3 (`Table 3, Row 2`, `main.tex` line 824)**:
   the formula `n : -(m + b / 2^q) = n - 1 + 1 / 2^m - b / 2^(m + q + 1)` omits `0 < n`. At
   `n = 0`, `0 : -(m + b / 2^q) = -(m + b / 2^q)`, which disagrees with the formula both for
   non-integer subordinates such as `m = 1, b = 1, q = 1` (`-3 / 2 ≠ -5 / 8`,
   `erratum4_table3_row2_counterexample`) and for integer subordinates such as `m = 2, b = 0, q = 0`
   (`-2 ≠ -3 / 4`, `erratum4_table3_row2_int_counterexample`).
5. **Nonnegative dyadic exponent in unit-gap and balanced-ball formulas (`underline0 on Top`,
   `b-G Special Case`, `G-a Special Case`, and `BalancedOSNumber`, `main.tex` lines 507, 719, 738,
   773)**:
   the exponent `p` in `1 / 2^p` and `-1 / 2^p` is unquantified (tacitly assuming `p ≥ 0`). For
   negative integer exponents such as `p = -2` (`1 / 2^(-2) = 4`), `dyadicBall 0 (-4) = {-4 | 4}`
   is balanced of value `n = 0`, yet for `m = 1, a = 0, q = 0` (`m + a / 2^q = 1 > 0`),
   `dyadicBall 0 (-4) : 1 ≈ {0 | 4} ≈ 1`, whereas `0 + 4 - 2 + 0 = 2 ≠ 1`
   (`erratum5_balancedOSNumber_neg_exp_counterexample`), and similarly
   `dyadicBall 0 (-4) : specialZero ≜ {-1 | 1} = dyadicBall 0 (-1) ≙ dyadicBall 0 (-2)`
   (`erratum5_underline0_on_top_neg_exp_counterexample`).

## Main declarations

- `Papers.arxiv_2305_16516.erratum1_prop_canonical_radius_counterexample`: counterexample to
  `prop: canonical radius` without oddness of `a`.
- `Papers.arxiv_2305_16516.erratum2_n_sub_m_counterexample`,
  `Papers.arxiv_2305_16516.erratum2_ordinalSum_values`: counterexample to `Lemma n-mTeq0+k` when
  `n > 0 > m`.
- `Papers.arxiv_2305_16516.specialZero_equivModDom_ball`,
  `Papers.arxiv_2305_16516.dyadicBall_ordinalSum_specialZero_equivModDom`,
  `Papers.arxiv_2305_16516.tower_nonneg_of_stories_nonneg`,
  `Papers.arxiv_2305_16516.erratum3_canonicalTower_counterexample`,
  `Papers.arxiv_2305_16516.erratum3_proof_exponent_counterexample`,
  `Papers.arxiv_2305_16516.erratum3_proof_exponent_tower_counterexample`: counterexamples to
  `Corollary canonicalTower` for negative dyadics and to the `l - 1` exponent in `LeaningTower`.
- `Papers.arxiv_2305_16516.erratum4_table3_row2_counterexample`,
  `Papers.arxiv_2305_16516.erratum4_table3_row2_int_counterexample`: counterexamples to
  `Table 3, Row 2` when `n = 0`.
- `Papers.arxiv_2305_16516.erratum5_balancedOSNumber_neg_exp_counterexample`,
  `Papers.arxiv_2305_16516.erratum5_underline0_on_top_neg_exp_counterexample`: counterexamples to
  `BalancedOSNumber`, `underline0 on Top`, and the unit-gap special cases for negative integer
  exponent `p = -2`.

## Source correspondence

- `arXiv:2305.16516v1`, Section 2.3 (`prop: canonical radius`, line 461):
  `erratum1_prop_canonical_radius_counterexample`.
- `arXiv:2305.16516v1`, Section 3 (`n-mTeq0+k`, line 492):
  `erratum2_n_sub_m_counterexample`, `erratum2_ordinalSum_values`.
- `arXiv:2305.16516v1`, Section 3 (`LeaningTower`, lines 545–555; `canonicalTower`, line 564):
  `erratum3_canonicalTower_counterexample`, `erratum3_proof_exponent_counterexample`,
  `erratum3_proof_exponent_tower_counterexample`.
- `arXiv:2305.16516v1`, Section 4 (`tab:CFOrdinalNumbers`, Row 2, line 824):
  `erratum4_table3_row2_counterexample`, `erratum4_table3_row2_int_counterexample`.
- `arXiv:2305.16516v1`, Sections 3–4 (`underline0 on Top`, `b-G Special Case`, `G-a Special Case`,
  `BalancedOSNumber`, lines 507, 719, 738, 773):
  `erratum5_balancedOSNumber_neg_exp_counterexample`,
  `erratum5_underline0_on_top_neg_exp_counterexample`.

## Formalization Notes

All five items documented above are formalized in this module with explicit witnesses satisfying
all standing hypotheses of the preprint.
-/

public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame

universe u

/-! ### Private Helpers -/

private theorem dyadic_toRat_ofNat (n : ℕ) :
    (OfNat.ofNat n : Dyadic).toRat = (n : ℚ) := by
  change ((n : ℤ) : Dyadic).toRat = (n : ℚ)
  rw [Dyadic.toRat_intCast]
  simp

private theorem dyadic_toRat_natCast (n : ℕ) : (n : Dyadic).toRat = (n : ℚ) := by simp

private theorem dyadic_toRat_one : (1 : Dyadic).toRat = 1 := by
  change ((1 : ℤ) : Dyadic).toRat = 1
  rw [Dyadic.toRat_intCast]
  simp

private theorem dyadic_neg_one_lt_zero : (-1 : Dyadic) < 0 := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg, dyadic_toRat_one, Dyadic.toRat_zero]
  norm_num

private theorem dyadic_pow_pos (p : ℕ) : (0 : Dyadic) < Dyadic.ofIntWithPrec 1 p := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Int.cast_one, one_mul]
  exact zpow_pos (by norm_num) _

private theorem dyadic_neg_pow_lt_zero (p : ℕ) : -Dyadic.ofIntWithPrec 1 p < 0 := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg, Dyadic.toRat_zero]
  exact neg_lt_zero.mpr
    (by rw [← Dyadic.toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (dyadic_pow_pos p))

private theorem dyadic_rat_mul_zpow_of_measure_le (x : Dyadic) (p : ℕ)
    (hx : dyadicMeasure x ≤ p) :
    ∃ a : ℤ, x.toRat = (a : ℚ) * (2 : ℚ) ^ (-(p : ℤ)) := by
  cases x with
  | zero => exact ⟨0, by simp⟩
  | ofOdd nx kx _ =>
    have hkx : kx ≤ p := by rw [dyadicMeasure_ofOdd] at hx; omega
    obtain ⟨d, _⟩ : ∃ d : ℕ, (p : ℤ) - kx = d := ⟨((p : ℤ) - kx).toNat, by omega⟩
    refine ⟨nx * 2 ^ d, ?_⟩
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow,
      show (2 : ℚ) ^ (-kx) = (2 : ℚ) ^ (d : ℤ) * (2 : ℚ) ^ (-(p : ℤ)) by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega]
    push_cast
    rw [zpow_natCast, mul_assoc]

private theorem dyadic_zpow_step (p : ℕ) :
    (2 : ℚ) ^ (-(p : ℤ)) = 2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
  rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 1
  omega

private theorem dyadic_eq_intCast_of_measure_zero {d : Dyadic} (hd : dyadicMeasure d = 0) :
    ∃ z : ℤ, d = (z : Dyadic) := by
  cases d with
  | zero => exact ⟨0, rfl⟩
  | ofOdd n k hn =>
    have hk : k ≤ 0 := by rw [dyadicMeasure_ofOdd] at hd; omega
    exact ⟨n * 2 ^ (-k).toNat, dyadic_ofOdd_nonpos_eq_intCast n k hn hk⟩

/-! ### 1. Canonical Radius Without Oddness -/

/-- Counterexample showing that the canonical-radius lower bound `-2^(-p) ≤ Δ` can fail when `a`
is balanced rather than odd (`p > 0`). For `m = 1 = 2 / 2^1` (`a = 2`, `p = 1`) and `Δ = -1`,
`dyadicBall 1 (-1)` is numeric and balanced, `a = 2` admits the balanced ball `dyadicBall 2 (-1)`
of value `2`, and yet `Δ < -2^(-1)`. -/
theorem erratum1_prop_canonical_radius_counterexample :
    let m : Dyadic := 1
    let a : ℤ := 2
    let p : ℕ := 1
    let Δ : Dyadic := -1
    m ≠ 0 ∧ Δ < 0 ∧
      IsNumeric (dyadicBall m Δ : PGame.{u}) ∧
      IsBalancedGame (dyadicBall m Δ : PGame.{u}) ∧
      IsBalancedGame (dyadicBall (a : Dyadic) (-1) : PGame.{u}) ∧
      (dyadicBall (a : Dyadic) (-1) : PGame.{u}).Equiv (dyadicToPGame (a : Dyadic)) ∧
      m.toRat = (a : ℚ) * (2 : ℚ) ^ (-(p : ℤ)) ∧
      Δ.toRat < -(2 : ℚ) ^ (-(p : ℤ)) := by
  obtain ⟨hm_ne, hΔ_lt, hbal1, hbal_a, hrat, hlt⟩ := not_canonical_radius_without_odd.{u}
  exact ⟨hm_ne, hΔ_lt, dyadicBall_isNumeric_iff.mpr hΔ_lt, hbal1, hbal_a,
    dyadicBall_equiv_of_balanced dyadic_neg_one_lt_zero hbal_a, hrat, hlt⟩

/-! ### 2. Opposite-Sign Subtraction in Story Reduction -/

/-- Counterexample showing that `intToPGame n + intToPGame (-m)` need not reduce modulo domination
to `{k - 1 | k + 1}` or `specialInt k` when `n` and `m` have opposite signs (`n > 0 > m`). At
`n = 1`, `m = -1`, `k = 2`, both summands are positive integers with empty `RightMoves`, so
`intToPGame 1 + intToPGame 1` fails `EquivModDom` against both `{1 | 3}` and `specialInt 2`, and
`(intToPGame 1 + intToPGame 1) : 1` is not Conway-equivalent to `(specialInt 2) : 1`. -/
theorem erratum2_n_sub_m_counterexample :
    let n : ℤ := 1
    let m : ℤ := -1
    let k : ℤ := 2
    n ≠ 0 ∧ m ≠ 0 ∧ n > m ∧ n - m = k ∧
      ¬ ((intToPGame n + intToPGame (-m) : PGame.{u}).EquivModDom
        (ball (intToPGame (k - 1)) (intToPGame (k + 1)))) ∧
      ¬ ((intToPGame n + intToPGame (-m) : PGame.{u}).EquivModDom (specialInt k)) ∧
      ¬ (((intToPGame n + intToPGame (-m) : PGame.{u}).ordinalSum 1).Equiv
        ((specialInt k).ordinalSum 1)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro h
    have h1R : IsEmpty (intToPGame (1 : ℤ) : PGame.{u}).RightMoves := by
      rw [intToPGame_one]
      exact instIsEmptyRightMovesOne
    have hGR : IsEmpty (intToPGame (1 : ℤ) + intToPGame (-(-1 : ℤ)) : PGame.{u}).RightMoves :=
      ⟨fun j ↦ (toRightMovesAdd j).elim h1R.false
        (by rw [show -(-1 : ℤ) = 1 by decide]; exact h1R.false)⟩
    obtain ⟨j, _⟩ := (equivModDom_iff.mp h).2.2.2 PUnit.unit
    exact hGR.false j
  · intro h
    have h1R : IsEmpty (intToPGame (1 : ℤ) : PGame.{u}).RightMoves := by
      rw [intToPGame_one]
      exact instIsEmptyRightMovesOne
    have hGR : IsEmpty (intToPGame (1 : ℤ) + intToPGame (-(-1 : ℤ)) : PGame.{u}).RightMoves :=
      ⟨fun j ↦ (toRightMovesAdd j).elim h1R.false
        (by rw [show -(-1 : ℤ) = 1 by decide]; exact h1R.false)⟩
    have hsp_eq : (specialInt 2 : PGame.{u}) = intToPGame 2 + (1 + -1) := by
      rw [specialInt_def, specialZero_def, PGame.sub_eq_add_neg]
    rw [hsp_eq] at h
    let j₀ : (intToPGame 2 + (1 + -1 : PGame.{u})).RightMoves :=
      toRightMovesAdd.symm (Sum.inr (toRightMovesAdd.symm
        (Sum.inr (toRightMovesNeg.symm (default : (1 : PGame.{u}).LeftMoves)))))
    obtain ⟨j, _⟩ := (equivModDom_iff.mp h).2.2.2 j₀
    exact hGR.false j
  · intro heq
    have hm1 : (-(-1 : ℤ)) = 1 := by decide
    let G : PGame.{u} := intToPGame 1 + intToPGame (-(-1 : ℤ))
    have hG_num : IsNumeric G := by dsimp only [G]; infer_instance
    have h1R : IsEmpty (intToPGame (1 : ℤ) : PGame.{u}).RightMoves := by
      rw [intToPGame_one]
      exact instIsEmptyRightMovesOne
    have hGR : IsEmpty G.RightMoves :=
      ⟨fun j ↦ (toRightMovesAdd j).elim h1R.false (by rw [hm1]; exact h1R.false)⟩
    have hG_eq2 : G.Equiv (intToPGame 2) := by
      dsimp only [G]
      rw [hm1]
      exact (intToPGame_add_equiv 1 1).symm
    have h3_le_G1 : (intToPGame 3 : PGame.{u}) ≤ G.ordinalSum 1 := by
      refine IsNumeric.le_iff_forall_lt.mpr ⟨fun i ↦ ?_, forall_rightMoves_ordinalSum.mpr
        ⟨fun j ↦ (hGR.false j).elim, fun j' ↦ j'.elim⟩⟩
      have h3_succ : (3 : ℤ) = ((2 : ℕ) : ℤ) + 1 := rfl
      have hi : (intToPGame 3 : PGame.{u}).moveLeft i = intToPGame 2 := by
        cases h3_succ
        exact intToPGame_natCast_succ_moveLeft 2 i
      rw [hi]
      have hG0_lt : (G.ordinalSum 0 : PGame.{u}) < G.ordinalSum 1 := by
        simpa only [ordinalSum_moveLeft_inr, one_moveLeft] using
          IsNumeric.moveLeft_lt (G.ordinalSum 1) (toLeftMovesOrdinalSum.symm (Sum.inr default))
      exact ((hG_eq2.symm.trans (ordinalSum_zero_equiv G).symm).lt_congr
        (PGame.Equiv.refl _)).mpr hG0_lt
    have hS1_lt_3 : ((specialInt 2 : PGame.{u}).ordinalSum 1) < intToPGame 3 := by
      have hsp_ex : ∃ j₀ : (specialInt 2 : PGame.{u}).RightMoves,
          ((specialInt 2 : PGame.{u}).moveRight j₀).Equiv (intToPGame 3) := by
        rw [specialInt_def, specialZero_def, PGame.sub_eq_add_neg]
        refine ⟨toRightMovesAdd.symm (Sum.inr (toRightMovesAdd.symm
          (Sum.inr (toRightMovesNeg.symm (default : (1 : PGame.{u}).LeftMoves))))), ?_⟩
        rw [add_moveRight_inr, add_moveRight_inr, moveRight_neg, one_moveLeft, PGame.neg_zero,
          ← intToPGame_one]
        exact ((PGame.Equiv.refl _).add_congr (add_zero_equiv (intToPGame 1))).trans
          (intToPGame_add_equiv 2 1).symm
      obtain ⟨j₀, hj₀⟩ := hsp_ex
      have hlt_mv : ((specialInt 2 : PGame.{u}).ordinalSum 1) <
          (specialInt 2 : PGame.{u}).moveRight j₀ := by
        simpa only [ordinalSum_moveRight_inl] using
          IsNumeric.lt_moveRight ((specialInt 2 : PGame.{u}).ordinalSum 1)
            (toRightMovesOrdinalSum.symm (Sum.inl j₀))
      exact ((PGame.Equiv.refl _).lt_congr hj₀).mp hlt_mv
    exact (hS1_lt_3.trans_le h3_le_G1).not_ge heq.le

/-- Exact values separating the ordinal sums at `n = 1, m = -1, k = 2`:
`(intToPGame 1 + intToPGame 1) : 1` has value `3`, whereas `(specialInt 2) : 1` has value
`5 / 2`. -/
theorem erratum2_ordinalSum_values :
    (((intToPGame (1 : ℤ) + intToPGame (-(-1 : ℤ)) : PGame.{u}).ordinalSum 1).Equiv
      (intToPGame 3)) ∧
    (((specialInt 2 : PGame.{u}).ordinalSum 1).Equiv
      (dyadicToPGame (Dyadic.ofIntWithPrec 5 1))) := by
  have hm1 : (-(-1 : ℤ)) = 1 := by decide
  let G : PGame.{u} := intToPGame 1 + intToPGame (-(-1 : ℤ))
  have hG_num : IsNumeric G := by dsimp only [G]; infer_instance
  have h1R : IsEmpty (intToPGame (1 : ℤ) : PGame.{u}).RightMoves := by
    rw [intToPGame_one]
    exact instIsEmptyRightMovesOne
  have hGR : IsEmpty G.RightMoves :=
    ⟨fun j ↦ (toRightMovesAdd j).elim h1R.false (by rw [hm1]; exact h1R.false)⟩
  have hG_eq2 : G.Equiv (intToPGame 2) := by
    dsimp only [G]
    rw [hm1]
    exact (intToPGame_add_equiv 1 1).symm
  constructor
  · have hmod := ordinalSum_one_equivModDom G
    have hmk_num : IsNumeric (mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight) :=
      isNumeric_mk_iff.mpr ⟨fun _ j ↦ (hGR.false j).elim, fun _ ↦ hG_num,
        fun j ↦ (hGR.false j).elim⟩
    have h3R : IsEmpty (intToPGame (3 : ℤ) : PGame.{u}).RightMoves := by
      rw [show (3 : ℤ) = (3 : ℕ) from rfl, intToPGame_ofNat]
      exact instIsEmptyRightMovesNatToPGame 3
    have hcut_eq : (mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight).Equiv (intToPGame 3) := by
      refine equiv_iff_le_and_ge.mpr
        ⟨IsNumeric.le_iff_forall_lt.mpr ⟨fun _ ↦ ?_, fun j ↦ (h3R.false j).elim⟩,
         IsNumeric.le_iff_forall_lt.mpr ⟨fun i ↦ ?_, fun j ↦ (hGR.false j).elim⟩⟩
      · change G < intToPGame 3
        exact (hG_eq2.lt_congr (PGame.Equiv.refl (intToPGame 3))).mpr
          (intToPGame_lt_iff.mpr (by decide))
      · have h3_succ : (3 : ℤ) = ((2 : ℕ) : ℤ) + 1 := rfl
        have hi : (intToPGame 3 : PGame.{u}).moveLeft i = intToPGame 2 := by
          cases h3_succ
          exact intToPGame_natCast_succ_moveLeft 2 i
        rw [hi]
        have hlt_mk : G < mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight :=
          IsNumeric.moveLeft_lt (mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight)
            (PUnit.unit : (mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight).LeftMoves)
        exact ((hG_eq2.symm.lt_congr (PGame.Equiv.refl _)).mpr hlt_mk)
    exact hmod.equiv.trans hcut_eq
  · have hmod := ordinalSum_one_equivModDom (specialInt 2 : PGame.{u})
    have hsp_eq2 : (specialInt 2 : PGame.{u}).Equiv (dyadicToPGame 2) := by
      change (specialInt 2 : PGame.{u}).Equiv (dyadicToPGame ((2 : ℤ) : Dyadic))
      rw [dyadicToPGame_intCast]
      exact specialInt_equiv 2
    have hsp_R : ∀ j : (specialInt 2 : PGame.{u}).RightMoves,
        ((specialInt 2 : PGame.{u}).moveRight j).Equiv (dyadicToPGame 3) := by
      rw [specialInt_def, specialZero_def, PGame.sub_eq_add_neg]
      intro j
      have h2R : IsEmpty (intToPGame (2 : ℤ) : PGame.{u}).RightMoves := by
        rw [show (2 : ℤ) = (2 : ℕ) from rfl, intToPGame_ofNat]
        exact instIsEmptyRightMovesNatToPGame 2
      have h1R' : IsEmpty (1 : PGame.{u}).RightMoves := instIsEmptyRightMovesOne
      obtain ⟨s₁, hs₁⟩ := toRightMovesAdd.symm.surjective j
      rw [← hs₁]
      rcases s₁ with a | b
      · exact (h2R.false a).elim
      · rw [add_moveRight_inr]
        obtain ⟨s₂, hs₂⟩ := toRightMovesAdd.symm.surjective b
        rw [← hs₂]
        rcases s₂ with c | d
        · exact (h1R'.false c).elim
        · rw [add_moveRight_inr]
          obtain ⟨i₁, hi₁⟩ := toRightMovesNeg.symm.surjective d
          rw [← hi₁, moveRight_neg, one_moveLeft, PGame.neg_zero]
          change (intToPGame 2 + (1 + 0) : PGame.{u}).Equiv (dyadicToPGame ((3 : ℤ) : Dyadic))
          rw [dyadicToPGame_intCast, ← intToPGame_one]
          exact ((PGame.Equiv.refl _).add_congr (add_zero_equiv _)).trans
            (intToPGame_add_equiv 2 1).symm
    have hj₀_ex : ∃ _ : (specialInt 2 : PGame.{u}).RightMoves, True := by
      rw [specialInt_def, specialZero_def, PGame.sub_eq_add_neg]
      exact ⟨toRightMovesAdd.symm (Sum.inr (toRightMovesAdd.symm
        (Sum.inr (toRightMovesNeg.symm (default : (1 : PGame.{u}).LeftMoves))))), trivial⟩
    obtain ⟨j₀, _⟩ := hj₀_ex
    have hball_mod :
        (mk PUnit (specialInt 2 : PGame.{u}).RightMoves (fun _ ↦ specialInt 2)
          (specialInt 2 : PGame.{u}).moveRight).EquivModDom
          (ball (dyadicToPGame 2) (dyadicToPGame 3)) := by
      rw [equivModDom_iff]
      simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk,
        leftMoves_ball, rightMoves_ball]
      exact ⟨fun _ ↦ ⟨PUnit.unit, hsp_eq2.le⟩, fun _ ↦ ⟨PUnit.unit, hsp_eq2.ge⟩,
        fun j ↦ ⟨PUnit.unit, (hsp_R j).ge⟩, fun _ ↦ ⟨j₀, (hsp_R j₀).le⟩⟩
    have h5_eq : (ball (dyadicToPGame 2) (dyadicToPGame 3) : PGame.{u}) =
        dyadicToPGame (Dyadic.ofIntWithPrec 5 1) := by
      have h5 : Dyadic.ofIntWithPrec 5 1 = Dyadic.ofOdd 5 (0 + 1 : ℕ) (by decide) := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
          Dyadic.toRat_ofOdd_eq_mul_two_pow]
        norm_num
      have h2 : Dyadic.ofIntWithPrec ((5 - 1) / 2) (0 : ℕ) = 2 := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, dyadic_toRat_ofNat]
        norm_num
      have h3 : Dyadic.ofIntWithPrec ((5 + 1) / 2) (0 : ℕ) = 3 := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, dyadic_toRat_ofNat]
        norm_num
      rw [h5, dyadicToPGame_ofOdd_pos 5 0 (by decide), h2, h3, ball_def]
    exact (hmod.trans hball_mod).equiv.trans (by rw [h5_eq])

/-! ### 3. Tower Signs and Inductive Exponents -/

/-- `specialZero` (`1 - 1`) is equivalent modulo domination to the two-option ball `{-1 | 1}`. -/
theorem specialZero_equivModDom_ball :
    (specialZero : PGame.{u}).EquivModDom (ball (-1 : PGame.{u}) (1 : PGame.{u})) := by
  rw [specialZero_def, PGame.sub_eq_add_neg, equivModDom_iff]
  have h1R : IsEmpty (1 : PGame.{u}).RightMoves := instIsEmptyRightMovesOne
  have hm1L : IsEmpty (-1 : PGame.{u}).LeftMoves :=
    ⟨fun i ↦ h1R.false (toLeftMovesNeg i)⟩
  refine ⟨forall_leftMoves_add.mpr
      ⟨fun _ ↦ ⟨(default : (ball (-1 : PGame.{u}) 1).LeftMoves), ?_⟩,
        fun i ↦ (hm1L.false i).elim⟩,
    fun _ ↦ ⟨toLeftMovesAdd.symm (Sum.inl default), ?_⟩,
    forall_rightMoves_add.mpr ⟨fun j ↦ (h1R.false j).elim,
      forall_rightMoves_neg.mpr
        fun _ ↦ ⟨(default : (ball (-1 : PGame.{u}) 1).RightMoves), ?_⟩⟩,
    fun _ ↦ ⟨toRightMovesAdd.symm (Sum.inr (toRightMovesNeg.symm default)), ?_⟩⟩
  · rw [add_moveLeft_inl, one_moveLeft, ball_moveLeft]
    exact (zero_add_equiv (-1 : PGame.{u})).le
  · rw [add_moveLeft_inl, one_moveLeft, ball_moveLeft]
    exact (zero_add_equiv (-1 : PGame.{u})).ge
  · rw [add_moveRight_inr, moveRight_neg, one_moveLeft, PGame.neg_zero, ball_moveRight]
    exact (add_zero_equiv (1 : PGame.{u})).ge
  · rw [add_moveRight_inr, moveRight_neg, one_moveLeft, PGame.neg_zero, ball_moveRight]
    exact (add_zero_equiv (1 : PGame.{u})).le

/-- Placing `specialZero` on top of a balanced canonical dyadic ball `dyadicBall m (-1 / 2^p)`
(when `dyadicMeasure m ≤ p`) halves its radius to `dyadicBall m (-1 / 2^(p + 1))` modulo
domination. -/
theorem dyadicBall_ordinalSum_specialZero_equivModDom {m : Dyadic} {p : ℕ}
    (hm : dyadicMeasure m ≤ p) :
    ((dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum specialZero).EquivModDom
      (dyadicBall m (-Dyadic.ofIntWithPrec 1 (p + 1))) := by
  let r : Dyadic := Dyadic.ofIntWithPrec 1 p
  let r' : Dyadic := Dyadic.ofIntWithPrec 1 (p + 1)
  let G : PGame.{u} := dyadicBall m (-r)
  have hr_neg : -r < 0 := dyadic_neg_pow_lt_zero p
  have hG_num : IsNumeric G := dyadicBall_isNumeric_iff.mpr hr_neg
  have hG_eq : G.Equiv (dyadicToPGame m) :=
    dyadicBall_equiv_of_balanced hr_neg (dyadicBall_isBalanced_of_dyadicMeasure_le hm)
  obtain ⟨k, hk⟩ := dyadic_rat_mul_zpow_of_measure_le m p hm
  have hm_sub : m - r = Dyadic.ofIntWithPrec (k - 1) p := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, hk, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul, Int.cast_sub, Int.cast_one,
      sub_mul, one_mul]
  have hm_eq_prec : m = Dyadic.ofIntWithPrec k p := by
    rw [← Dyadic.toRat_inj, hk, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  have hm_add : m + r = Dyadic.ofIntWithPrec (k + 1) p := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_add, hk, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul, Int.cast_add, Int.cast_one,
      add_mul, one_mul]
  have hm_sub' : m - r' = Dyadic.ofOdd (2 * k - 1) (p + 1 : ℕ) (by omega) := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, hk, Dyadic.toRat_ofOdd_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul, dyadic_zpow_step p]
    push_cast
    linarith
  have hm_add' : m + r' = Dyadic.ofOdd (2 * k + 1) (p + 1 : ℕ) (by omega) := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_add, hk, Dyadic.toRat_ofOdd_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul, dyadic_zpow_step p]
    push_cast
    linarith
  have hcut_sub :
      (ball (dyadicToPGame (m - r)) (dyadicToPGame m) : PGame.{u}) =
        dyadicToPGame (m - r') := by
    have hL : (2 * k - 1 - 1) / 2 = k - 1 := by omega
    have hR : (2 * k - 1 + 1) / 2 = k := by omega
    rw [hm_sub', dyadicToPGame_ofOdd_pos (2 * k - 1) p (by omega), hL, hR, ← hm_sub, ← hm_eq_prec,
      ball_def]
  have hcut_add :
      (ball (dyadicToPGame m) (dyadicToPGame (m + r)) : PGame.{u}) =
        dyadicToPGame (m + r') := by
    have hL : (2 * k + 1 - 1) / 2 = k := by omega
    have hR : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hm_add', dyadicToPGame_ofOdd_pos (2 * k + 1) p (by omega), hL, hR, ← hm_eq_prec, ← hm_add,
      ball_def]
  have hi₀_ex : ∃ _ : G.LeftMoves, True := by
    dsimp only [G]; rw [dyadicBall_def]; exact ⟨default, trivial⟩
  obtain ⟨i₀, _⟩ := hi₀_ex
  have hj₀_ex : ∃ _ : G.RightMoves, True := by
    dsimp only [G]; rw [dyadicBall_def]; exact ⟨default, trivial⟩
  obtain ⟨j₀, _⟩ := hj₀_ex
  have hG_m1 : (G.ordinalSum (-1)).Equiv (dyadicToPGame (m - r')) := by
    have h1 := ordinalSum_neg_one_equivModDom G
    have h2 : (mk G.LeftMoves PUnit G.moveLeft (fun _ ↦ G)).EquivModDom
        (ball (dyadicToPGame (m - r)) (dyadicToPGame m)) := by
      rw [equivModDom_iff]
      simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk,
        leftMoves_ball, rightMoves_ball]
      have hmvL : ∀ i : G.LeftMoves, G.moveLeft i = dyadicToPGame (m - r) := by
        intro i
        dsimp only [G]
        rw [dyadicBall_moveLeft, show m + -r = m - r from rfl]
      exact ⟨fun i ↦ ⟨PUnit.unit, (hmvL i).le⟩, fun _ ↦ ⟨i₀, (hmvL i₀).ge⟩,
        fun _ ↦ ⟨PUnit.unit, hG_eq.ge⟩, fun _ ↦ ⟨PUnit.unit, hG_eq.le⟩⟩
    exact (h1.trans h2).equiv.trans (by rw [hcut_sub])
  have hG_p1 : (G.ordinalSum 1).Equiv (dyadicToPGame (m + r')) := by
    have h1 := ordinalSum_one_equivModDom G
    have h2 : (mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight).EquivModDom
        (ball (dyadicToPGame m) (dyadicToPGame (m + r))) := by
      rw [equivModDom_iff]
      simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk,
        leftMoves_ball, rightMoves_ball]
      have hmvR : ∀ j : G.RightMoves, G.moveRight j = dyadicToPGame (m + r) := by
        intro j
        dsimp only [G]
        rw [dyadicBall_moveRight, sub_neg_eq_add]
      exact ⟨fun _ ↦ ⟨PUnit.unit, hG_eq.le⟩, fun _ ↦ ⟨PUnit.unit, hG_eq.ge⟩,
        fun j ↦ ⟨PUnit.unit, (hmvR j).ge⟩, fun _ ↦ ⟨j₀, (hmvR j₀).le⟩⟩
    exact (h1.trans h2).equiv.trans (by rw [hcut_add])
  have hstep1 : (G.ordinalSum specialZero).EquivModDom (G.ordinalSum (ball (-1) 1)) :=
    specialZero_equivModDom_ball.ordinalSum_right G
  have hstep2 : (G.ordinalSum (ball (-1) 1)).EquivModDom
      (ball (G.ordinalSum (-1)) (G.ordinalSum 1)) := by
    rw [equivModDom_iff]
    refine ⟨forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ ⟨default, ?_⟩, fun _ ↦ ⟨default, ?_⟩⟩,
      fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, ?_⟩),
      forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ⟨default, ?_⟩, fun _ ↦ ⟨default, ?_⟩⟩,
      fun _ ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ⟨default, ?_⟩)⟩
    · rw [ordinalSum_moveLeft_inl, ball_moveLeft]
      exact (moveLeft_lt_ordinalSum_base G (-1) i).le
    · rw [ordinalSum_moveLeft_inr, ball_moveLeft, ball_moveLeft]
    · rw [ordinalSum_moveLeft_inr, ball_moveLeft, ball_moveLeft]
    · rw [ordinalSum_moveRight_inl, ball_moveRight]
      exact (ordinalSum_lt_moveRight_base G 1 j).le
    · rw [ordinalSum_moveRight_inr, ball_moveRight, ball_moveRight]
    · rw [ordinalSum_moveRight_inr, ball_moveRight, ball_moveRight]
  have hstep3 : (ball (G.ordinalSum (-1)) (G.ordinalSum 1)).EquivModDom
      (dyadicBall m (-r')) := by
    rw [dyadicBall_def, show m + -r' = m - r' from rfl, sub_neg_eq_add]
    exact ball_congr_equivModDom hG_m1 hG_p1
  exact (hstep1.trans hstep2).trans hstep3

/-- Every tower in Teetering Towers whose stories all have nonnegative integer value represents a
nonnegative pre-game. -/
theorem tower_nonneg_of_stories_nonneg (T : Tower) (hT : ∀ s ∈ T, 0 ≤ s.value) :
    (0 : PGame.{u}) ≤ T.toPGame := by
  induction T with
  | nil => rw [Tower.toPGame_nil]
  | cons s rest ih =>
    have hs : (0 : PGame.{u}) ≤ s.toPGame := by
      have hval : (0 : ℤ) ≤ s.value := hT s List.mem_cons_self
      exact (intToPGame_le_iff.mpr hval).trans (Story.toPGame_equiv_intToPGame s).ge
    cases rest with
    | nil => rwa [Tower.toPGame_singleton]
    | cons s' rest' =>
      rw [Tower.toPGame_cons_cons]
      have hrest : (0 : PGame.{u}) ≤ Tower.toPGame (s' :: rest') :=
        ih fun t ht ↦ hT t (List.mem_cons_of_mem s ht)
      exact hs.trans ((ordinalSum_zero_equiv s.toPGame).ge.trans
        (ordinalSum_le_ordinalSum_right s.toPGame hrest))

/-- Counterexample showing that a negative non-integer canonical dyadic rational (such as `-1 / 2`)
cannot be represented even up to Conway equivalence by any tower built from `specialZero`, `1`, and
positive `specialInt k` stories. -/
theorem erratum3_canonicalTower_counterexample :
    let x : Dyadic := -Dyadic.ofIntWithPrec 1 1
    x ≠ 0 ∧ 0 < dyadicMeasure x ∧
      ¬ ∃ T : Tower, (T.toPGame : PGame.{u}).Equiv (dyadicToPGame x) ∧
        ∀ s ∈ T, s = ⟨1, 1⟩ ∨ s = ⟨1, 0⟩ ∨ ∃ k : ℕ, 0 < k ∧ s = ⟨k + 1, 1⟩ := by
  intro x
  have hx_rat : x.toRat = -(1 / 2 : ℚ) := by
    change (-Dyadic.ofIntWithPrec 1 1).toRat = _
    rw [Dyadic.toRat_neg, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    norm_num
  have hx_ne : x ≠ 0 := fun h ↦ by
    have hq := congrArg Dyadic.toRat h
    rw [hx_rat, Dyadic.toRat_zero] at hq
    norm_num at hq
  have hx_meas : 0 < dyadicMeasure x := by
    by_contra h0
    have hmeas0 : dyadicMeasure x = 0 := by omega
    obtain ⟨z, hz⟩ := dyadic_eq_intCast_of_measure_zero hmeas0
    have hq := congrArg Dyadic.toRat hz
    rw [hx_rat, Dyadic.toRat_intCast] at hq
    have hint : (2 : ℚ) * (z : ℚ) = -1 := by linarith
    have hint_z : 2 * z = -1 := by exact_mod_cast hint
    omega
  refine ⟨hx_ne, hx_meas, ?_⟩
  rintro ⟨T, hTeq, hstories⟩
  have hnonneg_stories : ∀ s ∈ T, 0 ≤ s.value := by
    intro s hs
    rcases hstories s hs with rfl | rfl | ⟨k, _, rfl⟩
    · rw [Story.value_def]; decide
    · rw [Story.value_def]; decide
    · rw [Story.value_def]; dsimp only; omega
  have hT0 : (0 : PGame.{u}) ≤ T.toPGame := tower_nonneg_of_stories_nonneg T hnonneg_stories
  have h0x : (0 : Dyadic) ≤ x := by
    rw [← dyadicToPGame_le_iff.{u}, dyadicToPGame_zero]
    exact hT0.trans hTeq.le
  have hq0 := Dyadic.toRat_le_toRat_iff.mpr h0x
  rw [Dyadic.toRat_zero, hx_rat] at hq0
  norm_num at hq0

private theorem dyadicBall_two_neg_quarter_ordinalSum_one_equiv :
    ((dyadicBall (2 : Dyadic) (-Dyadic.ofIntWithPrec 1 2) : PGame.{u}).ordinalSum 1).Equiv
      (dyadicToPGame (Dyadic.ofIntWithPrec 17 3)) := by
  let G : PGame.{u} := dyadicBall 2 (-Dyadic.ofIntWithPrec 1 2)
  have hr_neg : -Dyadic.ofIntWithPrec 1 2 < 0 := dyadic_neg_pow_lt_zero 2
  have hG_num : IsNumeric G := dyadicBall_isNumeric_iff.mpr hr_neg
  have hG_eq2 : G.Equiv (dyadicToPGame 2) :=
    dyadicBall_equiv_of_balanced hr_neg
      (dyadicBall_isBalanced_of_dyadicMeasure_le (by
        rw [show (2 : Dyadic) = ((2 : ℤ) : Dyadic) from rfl, dyadicMeasure_intCast]
        omega))
  have hadd : (2 : Dyadic) - (-Dyadic.ofIntWithPrec 1 2) = Dyadic.ofIntWithPrec 9 2 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, Dyadic.toRat_neg, dyadic_toRat_ofNat,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    norm_num
  have hmod1 : (G.ordinalSum 1).EquivModDom
      (mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight) :=
    ordinalSum_one_equivModDom G
  have hj₀_ex : ∃ _ : G.RightMoves, True := by
    dsimp only [G]; rw [dyadicBall_def]; exact ⟨default, trivial⟩
  obtain ⟨j₀, _⟩ := hj₀_ex
  have hmod2 : (mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight).EquivModDom
      (ball (dyadicToPGame 2) (dyadicToPGame (Dyadic.ofIntWithPrec 9 2))) := by
    rw [equivModDom_iff]
    simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk,
      leftMoves_ball, rightMoves_ball]
    have hmvR : ∀ j : G.RightMoves, G.moveRight j = dyadicToPGame (Dyadic.ofIntWithPrec 9 2) := by
      intro j
      dsimp only [G]
      rw [dyadicBall_moveRight, hadd]
    exact ⟨fun _ ↦ ⟨PUnit.unit, hG_eq2.le⟩, fun _ ↦ ⟨PUnit.unit, hG_eq2.ge⟩,
      fun j ↦ ⟨PUnit.unit, (hmvR j).ge⟩, fun _ ↦ ⟨j₀, (hmvR j₀).le⟩⟩
  have h17 : (ball (dyadicToPGame 2) (dyadicToPGame (Dyadic.ofIntWithPrec 9 2)) : PGame.{u}) =
      dyadicToPGame (Dyadic.ofIntWithPrec 17 3) := by
    have h17_eq : Dyadic.ofIntWithPrec 17 3 = Dyadic.ofOdd 17 (2 + 1 : ℕ) (by decide) := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
        Dyadic.toRat_ofOdd_eq_mul_two_pow]
      norm_num
    have hL : Dyadic.ofIntWithPrec ((17 - 1) / 2) (2 : ℕ) = 2 := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, dyadic_toRat_ofNat]
      norm_num
    have hR : Dyadic.ofIntWithPrec ((17 + 1) / 2) (2 : ℕ) = Dyadic.ofIntWithPrec 9 2 := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
        Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
      norm_num
    rw [h17_eq, dyadicToPGame_ofOdd_pos 17 2 (by decide), hL, hR, ball_def]
  exact (hmod1.trans hmod2).equiv.trans (by rw [h17])

/-- Counterexample to the `l - 1` exponent in the inductive tower proof at `x = 9 / 4` (`a = 9`,
`p = 2`, `z = 2`, `l = 3`): placing `l - 1 = 2` copies of `specialZero` on `dyadicBall 2 (-1)`
yields `dyadicBall 2 (-1 / 4)` rather than `dyadicBall 2 (-1 / 2)`, and stacking `1` on top gives
value `17 / 8` rather than `9 / 4`. -/
theorem erratum3_proof_exponent_counterexample :
    let x : Dyadic := Dyadic.ofIntWithPrec 9 2
    let a : ℤ := 9
    let p : ℕ := 2
    let z : Dyadic := x - Dyadic.ofIntWithPrec 1 p
    let l : ℕ := 3
    x.toRat = (a : ℚ) * (2 : ℚ) ^ (-(p : ℤ)) ∧
      a - 1 = (2 : ℤ) ^ l ∧
      z = 2 ∧
      ((dyadicBall z (-1) : PGame.{u}).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum specialZero)).EquivModDom
        (dyadicBall z (-Dyadic.ofIntWithPrec 1 2)) ∧
      ¬ ((dyadicBall z (-1) : PGame.{u}).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum specialZero)).EquivModDom
        (dyadicBall z (-Dyadic.ofIntWithPrec 1 1)) ∧
      (((dyadicBall z (-1) : PGame.{u}).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum specialZero)).ordinalSum 1).Equiv
        (dyadicToPGame (Dyadic.ofIntWithPrec 17 3)) ∧
      ¬ (((dyadicBall z (-1) : PGame.{u}).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum specialZero)).ordinalSum 1).Equiv
        (dyadicToPGame x) := by
  intro x a p z l
  have hz_eq : z = 2 := by
    dsimp only [z, x, p]
    rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, dyadic_toRat_ofNat]
    norm_num
  have hm2 : dyadicMeasure (2 : Dyadic) = 0 := by
    change dyadicMeasure ((2 : ℤ) : Dyadic) = 0
    exact dyadicMeasure_intCast 2
  have h1_eq : (1 : Dyadic) = Dyadic.ofIntWithPrec 1 0 := by
    rw [← Dyadic.toRat_inj, dyadic_toRat_one, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    norm_num
  have hstep1 :
      ((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum specialZero).EquivModDom
        (dyadicBall 2 (-Dyadic.ofIntWithPrec 1 1)) := by
    rw [h1_eq]
    exact dyadicBall_ordinalSum_specialZero_equivModDom (by rw [hm2])
  have hstep2 :
      ((dyadicBall (2 : Dyadic) (-Dyadic.ofIntWithPrec 1 1) : PGame.{u}).ordinalSum
        specialZero).EquivModDom (dyadicBall 2 (-Dyadic.ofIntWithPrec 1 2)) :=
    dyadicBall_ordinalSum_specialZero_equivModDom (by rw [hm2]; omega)
  have hassoc :
      ((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum specialZero)).EquivModDom
        (dyadicBall 2 (-Dyadic.ofIntWithPrec 1 2)) :=
    (Relabelling.ordinalSumAssoc (dyadicBall (2 : Dyadic) (-1))
      specialZero specialZero).symm.equivModDom.trans ((hstep1.ordinalSum_left specialZero).trans
        hstep2)
  have heq_17 :
      (((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum specialZero)).ordinalSum 1).Equiv
        (dyadicToPGame (Dyadic.ofIntWithPrec 17 3)) :=
    (hassoc.ordinalSum_left 1).equiv.trans dyadicBall_two_neg_quarter_ordinalSum_one_equiv
  rw [hz_eq]
  refine ⟨?_, by decide, rfl, hassoc, ?_, heq_17, ?_⟩
  · dsimp only [x, a, p]
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    norm_num
  · intro hbad
    have hdiff := hassoc.symm.trans hbad
    rw [dyadicBall_def 2 (-Dyadic.ofIntWithPrec 1 1), dyadicBall_equivModDom_ball_iff] at hdiff
    have hq := congrArg Dyadic.toRat hdiff.1
    rw [Dyadic.toRat_add, Dyadic.toRat_add, Dyadic.toRat_neg, Dyadic.toRat_neg,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hq
    norm_num at hq
  · intro hbad
    have h17_9 : (dyadicToPGame (Dyadic.ofIntWithPrec 17 3) : PGame.{u}).Equiv
        (dyadicToPGame (Dyadic.ofIntWithPrec 9 2)) := heq_17.symm.trans hbad
    rw [dyadicToPGame_equiv_iff] at h17_9
    have hq := congrArg Dyadic.toRat h17_9
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hq
    norm_num at hq

/-- Concrete `Tower` realization of `erratum3_proof_exponent_counterexample`: the four-story
tower `[⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩]` (corresponding to `T_z : specialZero : specialZero : 1`
for `z = 2`, `l = 3`) has value `17 / 8 ≠ 9 / 4`. -/
theorem erratum3_proof_exponent_tower_counterexample :
    let T : Tower := [⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩]
    (T.toPGame : PGame.{u}).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 17 3)) ∧
      ¬ (T.toPGame : PGame.{u}).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 9 2)) := by
  let T : Tower := [⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩]
  have h10_mod : (Story.toPGame ⟨1, 0⟩ : PGame.{u}).EquivModDom 1 := by
    rw [Story.toPGame_def, natToPGame_zero, natToPGame_one, PGame.neg_zero]
    exact (Relabelling.addZero (1 : PGame.{u})).equivModDom
  have h31_mod : (Story.toPGame ⟨3, 1⟩ : PGame.{u}).EquivModDom (dyadicBall (2 : Dyadic) (-1)) := by
    have h21 : (2 : Dyadic) + (-1) = 1 := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_neg, dyadic_toRat_ofNat,
        dyadic_toRat_one]
      norm_num
    have h23 : (2 : Dyadic) - (-1) = 3 := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, Dyadic.toRat_neg, dyadic_toRat_ofNat,
        dyadic_toRat_one, dyadic_toRat_ofNat]
      norm_num
    rw [dyadicBall_def, h21, h23, equivModDom_iff]
    let i₀ : ((⟨3, 1⟩ : Story).toPGame : PGame.{u}).LeftMoves :=
      Story.leftMovesEquiv ⟨3, 1⟩ (ULift.up ⟨(), by decide⟩)
    let j₀ : ((⟨3, 1⟩ : Story).toPGame : PGame.{u}).RightMoves :=
      Story.rightMovesEquiv ⟨3, 1⟩ (ULift.up ⟨(), by decide⟩)
    have hL_val : ∀ i : ((⟨3, 1⟩ : Story).toPGame : PGame.{u}).LeftMoves,
        (((⟨3, 1⟩ : Story).toPGame : PGame.{u}).moveLeft i).Equiv (dyadicToPGame 1) := by
      intro i
      rw [Story.toPGame_moveLeft ⟨3, 1⟩ (by decide) i, dyadicToPGame_one, ← intToPGame_one]
      exact Story.toPGame_equiv_intToPGame ⟨2, 1⟩
    have hR_val : ∀ j : ((⟨3, 1⟩ : Story).toPGame : PGame.{u}).RightMoves,
        (((⟨3, 1⟩ : Story).toPGame : PGame.{u}).moveRight j).Equiv (dyadicToPGame 3) := by
      intro j
      rw [Story.toPGame_moveRight ⟨3, 1⟩ (by decide) j]
      change (Story.toPGame ⟨3, 0⟩ : PGame.{u}).Equiv (dyadicToPGame ((3 : ℤ) : Dyadic))
      rw [dyadicToPGame_intCast]
      exact Story.toPGame_equiv_intToPGame ⟨3, 0⟩
    simp only [leftMoves_ball, rightMoves_ball]
    exact ⟨fun i ↦ ⟨PUnit.unit, (hL_val i).le⟩,
      fun _ ↦ ⟨i₀, (hL_val i₀).ge⟩,
      fun j ↦ ⟨PUnit.unit, (hR_val j).ge⟩,
      fun _ ↦ ⟨j₀, (hR_val j₀).le⟩⟩
  have h11 : (Story.toPGame ⟨1, 1⟩ : PGame.{u}) = specialZero := specialZero_eq_story.symm
  have hT_mod : (T.toPGame : PGame.{u}).EquivModDom
      (((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum specialZero)).ordinalSum 1) := by
    have h1 : (T.toPGame : PGame.{u}) =
        (Story.toPGame ⟨3, 1⟩).ordinalSum
          ((specialZero : PGame.{u}).ordinalSum
            (specialZero.ordinalSum (Story.toPGame ⟨1, 0⟩))) := by
      dsimp only [T]
      rw [Tower.toPGame_cons_cons, Tower.toPGame_cons_cons, Tower.toPGame_cons_cons,
        Tower.toPGame_singleton, h11]
    have h2 : ((Story.toPGame ⟨3, 1⟩).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum
          (specialZero.ordinalSum (Story.toPGame ⟨1, 0⟩)))).EquivModDom
        ((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum
          ((specialZero : PGame.{u}).ordinalSum (specialZero.ordinalSum 1))) :=
      h31_mod.ordinalSum_congr ((EquivModDom.refl specialZero).ordinalSum_congr
        ((EquivModDom.refl specialZero).ordinalSum_congr h10_mod))
    have h3 : ((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum
        ((specialZero : PGame.{u}).ordinalSum (specialZero.ordinalSum 1))).EquivModDom
        (((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum
          ((specialZero : PGame.{u}).ordinalSum specialZero)).ordinalSum 1) := by
      have ha1 : ((specialZero : PGame.{u}).ordinalSum
          ((specialZero : PGame.{u}).ordinalSum 1)).EquivModDom
          (((specialZero : PGame.{u}).ordinalSum specialZero).ordinalSum 1) :=
        (Relabelling.ordinalSumAssoc (specialZero : PGame.{u}) specialZero 1).symm.equivModDom
      have ha2 : ((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum
          (((specialZero : PGame.{u}).ordinalSum specialZero).ordinalSum 1)).EquivModDom
          (((dyadicBall (2 : Dyadic) (-1) : PGame.{u}).ordinalSum
            ((specialZero : PGame.{u}).ordinalSum specialZero)).ordinalSum 1) :=
        (Relabelling.ordinalSumAssoc (dyadicBall (2 : Dyadic) (-1))
          ((specialZero : PGame.{u}).ordinalSum specialZero) 1).symm.equivModDom
      exact ((EquivModDom.refl _).ordinalSum_congr ha1).trans ha2
    rw [h1]
    exact h2.trans h3
  have hT_17 : (T.toPGame : PGame.{u}).Equiv (dyadicToPGame (Dyadic.ofIntWithPrec 17 3)) :=
    hT_mod.equiv.trans erratum3_proof_exponent_counterexample.{u}.2.2.2.2.2.1
  refine ⟨hT_17, fun hbad ↦ ?_⟩
  exact erratum3_proof_exponent_counterexample.{u}.2.2.2.2.2.2 (hT_mod.symm.equiv.trans hbad)

/-! ### 4. Zero-Base Exception in Canonical-Base Ordinal Sums -/

/-- Counterexample showing that the formula for `n : -(m + b / 2^q)` with `n, m, b ≥ 0` and
`0 < b < 2^q` odd fails at `n = 0` (`m = 1, b = 1, q = 1`): `0 : -(3 / 2) = -3 / 2 ≠ -5 / 8`. -/
theorem erratum4_table3_row2_counterexample :
    let n : ℕ := 0
    let m : ℕ := 1
    let b : ℤ := 1
    let q : ℕ := 1
    (0 < b ∧ b < 2 ^ q ∧ b % 2 = 1) ∧
      ¬ (((intToPGame (n : ℤ)).ordinalSum
          (dyadicToPGame (-((m : Dyadic) + Dyadic.ofIntWithPrec b q))) : PGame.{u}).Equiv
        (dyadicToPGame ((n : Dyadic) - 1 + Dyadic.ofIntWithPrec 1 m -
          Dyadic.ofIntWithPrec b (m + q + 1)))) := by
  refine ⟨by decide, fun heq ↦ ?_⟩
  have hzero : ((intToPGame ((0 : ℕ) : ℤ)).ordinalSum
      (dyadicToPGame (-(((1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec 1 1))) : PGame.{u}).Equiv
      (dyadicToPGame (-(((1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec 1 1))) := by
    rw [Nat.cast_zero, intToPGame_zero]
    exact zero_ordinalSum_equiv _
  have hdy := dyadicToPGame_equiv_iff.mp (hzero.symm.trans heq)
  have hq := congrArg Dyadic.toRat hdy
  rw [Dyadic.toRat_neg, Dyadic.toRat_add, Dyadic.toRat_sub, Dyadic.toRat_add, Dyadic.toRat_sub,
    dyadic_toRat_natCast, dyadic_toRat_natCast, dyadic_toRat_one,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hq
  norm_num at hq

/-- Integer-subordinate counterexample to the same `n : -(m + b / 2^q)` formula at `n = 0`,
`m = 2`, `b = 0`, `q = 0`: `0 : -2 = -2 ≠ -3 / 4`. -/
theorem erratum4_table3_row2_int_counterexample :
    let n : ℕ := 0
    let m : ℕ := 2
    let b : ℤ := 0
    let q : ℕ := 0
    (0 ≤ b ∧ b < 2 ^ q ∧ (0 : Dyadic) < (m : Dyadic) + Dyadic.ofIntWithPrec b q) ∧
      ¬ (((intToPGame (n : ℤ)).ordinalSum
          (dyadicToPGame (-((m : Dyadic) + Dyadic.ofIntWithPrec b q))) : PGame.{u}).Equiv
        (dyadicToPGame ((n : Dyadic) - 1 + Dyadic.ofIntWithPrec 1 m -
          Dyadic.ofIntWithPrec b (m + q + 1)))) := by
  refine ⟨⟨by decide, by decide, ?_⟩, fun heq ↦ ?_⟩
  · rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, Dyadic.toRat_add, dyadic_toRat_natCast,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    norm_num
  · have hzero : ((intToPGame ((0 : ℕ) : ℤ)).ordinalSum
        (dyadicToPGame (-(((2 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec 0 0))) : PGame.{u}).Equiv
        (dyadicToPGame (-(((2 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec 0 0))) := by
      rw [Nat.cast_zero, intToPGame_zero]
      exact zero_ordinalSum_equiv _
    have hdy := dyadicToPGame_equiv_iff.mp (hzero.symm.trans heq)
    have hq := congrArg Dyadic.toRat hdy
    rw [Dyadic.toRat_neg, Dyadic.toRat_add, Dyadic.toRat_sub, Dyadic.toRat_add, Dyadic.toRat_sub,
      dyadic_toRat_natCast, dyadic_toRat_natCast, dyadic_toRat_one,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hq
    norm_num at hq

/-! ### 5. Negative-Exponent Exception in Balanced Ordinal Sums -/

/-- Counterexample showing that the balanced-ball ordinal-sum formula for
`dyadicBall n (-1 / 2^p) : (m + a / 2^q)` fails for negative integer exponents `p < 0`: at
`n = 0, p = -2, m = 1, q = 0, a = 0`, `dyadicBall 0 (-4) = {-4 | 4}` is balanced of value `0`, yet
`dyadicBall 0 (-4) : 1 ≈ {0 | 4} ≈ 1 ≠ 2`. -/
theorem erratum5_balancedOSNumber_neg_exp_counterexample :
    let n : Dyadic := 0
    let p : ℤ := -2
    let m : ℕ := 1
    let q : ℕ := 0
    let a : ℤ := 0
    IsBalancedGame (dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) ∧
      ((0 < a ∧ a < 2 ^ q ∧ a % 2 = 1) ∨ a = 0) ∧
      (0 : Dyadic) < (m : Dyadic) + Dyadic.ofIntWithPrec a q ∧
      ((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
        (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv 1 ∧
      ¬ (((dyadicBall n (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
          (dyadicToPGame ((m : Dyadic) + Dyadic.ofIntWithPrec a q))).Equiv
        (dyadicToPGame (n + Dyadic.ofIntWithPrec 1 p -
          Dyadic.ofIntWithPrec 1 (p + (m : ℤ)) +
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
  have hB0 : B.Equiv (dyadicToPGame 0) := dyadicBall_equiv_of_balanced hΔ hbal
  have hB1_mod : (B.ordinalSum 1).EquivModDom (ball (dyadicToPGame 0) (dyadicToPGame 4)) := by
    refine (ordinalSum_one_equivModDom B).trans ?_
    rw [equivModDom_iff]
    simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
    have hR4 : ∀ j : B.RightMoves, B.moveRight j = dyadicToPGame 4 := fun j ↦ by
      rw [dyadicBall_moveRight]; congr 1
    exact ⟨fun _ ↦ ⟨default, by rw [ball_moveLeft]; exact hB0.le⟩,
      fun _ ↦ ⟨default, by rw [ball_moveLeft]; exact hB0.ge⟩,
      fun j ↦ ⟨default, by rw [ball_moveRight, hR4 j]⟩,
      fun _ ↦ ⟨(PUnit.unit : B.RightMoves),
        by rw [ball_moveRight, hR4 (PUnit.unit : B.RightMoves)]⟩⟩
  have hcut1 : (ball (dyadicToPGame 0) (dyadicToPGame 4) : PGame.{u}).Equiv (dyadicToPGame 1) := by
    refine simplicity_dyadic_cut (a := 0) (b := 4) (d := 1) (by decide) (by decide)
      fun d' hd0 _ ↦ ?_
    rw [dyadicToPGame_one, birthday_one]
    by_contra hlt; push Not at hlt
    have h0 : (dyadicToPGame d' : PGame.{u}).birthday = 0 := Order.lt_one_iff.mp hlt
    have heq0 : (dyadicToPGame d' : PGame.{u}).Equiv 0 := by
      rw [birthday_eq_zero_iff] at h0; have _ := h0.1; have _ := h0.2
      exact equiv_zero_iff.mpr ⟨isEmptyElim, isEmptyElim⟩
    rw [← dyadicToPGame_zero, dyadicToPGame_equiv_iff] at heq0
    subst heq0; exact lt_irrefl _ hd0
  have hsub1 : (((1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec 0 0) = 1 := by decide
  have hsum_eq1 : (B.ordinalSum
      (dyadicToPGame (((1 : ℕ) : Dyadic) + Dyadic.ofIntWithPrec 0 0))).Equiv 1 := by
    rw [hsub1, dyadicToPGame_one]
    exact hB1_mod.equiv.trans (hcut1.trans (by rw [dyadicToPGame_one]))
  refine ⟨hbal, Or.inr rfl, by decide, hsum_eq1, fun heq ↦ ?_⟩
  have hrhs : (0 : Dyadic) + Dyadic.ofIntWithPrec 1 (-2) -
      Dyadic.ofIntWithPrec 1 ((-2 : ℤ) + ((1 : ℕ) : ℤ)) +
      Dyadic.ofIntWithPrec 0 ((-2 : ℤ) + ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + 1) = 2 := by decide
  rw [hrhs] at heq
  have h12 : (dyadicToPGame 1 : PGame.{u}).Equiv (dyadicToPGame 2) := by
    rw [dyadicToPGame_one]; exact hsum_eq1.symm.trans heq
  have hd12 : (1 : Dyadic) = 2 := dyadicToPGame_equiv_iff.mp h12
  exact (by decide : (1 : Dyadic) ≠ 2) hd12

/-- Counterexample showing that Lemma `underline0 on Top`
(`B(m, -1 / 2^p) : \underline{0} ≜ B(m, -1 / 2^(p + 1))`) fails for negative integer exponents
`p < 0`: at `m = 0, p = -2`, `dyadicBall 0 (-4) = {-4 | 4}` is balanced of value `0`, yet
`dyadicBall 0 (-4) : 1 ≈ 1` and `dyadicBall 0 (-4) : (-1) ≈ -1`, so
`dyadicBall 0 (-4) : specialZero ≜ {-1 | 1} = dyadicBall 0 (-1)` and is not equivalent modulo
domination to `dyadicBall 0 (-2) = {-2 | 2}`. -/
theorem erratum5_underline0_on_top_neg_exp_counterexample :
    let m : Dyadic := 0
    let p : ℤ := -2
    IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) ∧
      ((dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
        specialZero).EquivModDom (dyadicBall m (-Dyadic.ofIntWithPrec 1 (0 : ℤ))) ∧
      ¬ ((dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}).ordinalSum
        specialZero).EquivModDom (dyadicBall m (-Dyadic.ofIntWithPrec 1 (p + 1))) := by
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
  have hB0 : B.Equiv (dyadicToPGame 0) := dyadicBall_equiv_of_balanced hΔ hbal
  have hB1_mod : (B.ordinalSum 1).EquivModDom (ball (dyadicToPGame 0) (dyadicToPGame 4)) := by
    refine (ordinalSum_one_equivModDom B).trans ?_
    rw [equivModDom_iff]
    simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
    have hR4 : ∀ j : B.RightMoves, B.moveRight j = dyadicToPGame 4 := fun j ↦ by
      rw [dyadicBall_moveRight]; congr 1
    exact ⟨fun _ ↦ ⟨default, by rw [ball_moveLeft]; exact hB0.le⟩,
      fun _ ↦ ⟨default, by rw [ball_moveLeft]; exact hB0.ge⟩,
      fun j ↦ ⟨default, by rw [ball_moveRight, hR4 j]⟩,
      fun _ ↦ ⟨(PUnit.unit : B.RightMoves),
        by rw [ball_moveRight, hR4 (PUnit.unit : B.RightMoves)]⟩⟩
  have hBm1_mod :
      (B.ordinalSum (-1)).EquivModDom (ball (dyadicToPGame (-4)) (dyadicToPGame 0)) := by
    refine (ordinalSum_neg_one_equivModDom B).trans ?_
    rw [equivModDom_iff]
    simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
    have hL4 : ∀ i : B.LeftMoves, B.moveLeft i = dyadicToPGame (-4) := fun i ↦ by
      rw [dyadicBall_moveLeft]; congr 1
    exact ⟨fun i ↦ ⟨default, by rw [ball_moveLeft, hL4 i]⟩,
      fun _ ↦ ⟨(PUnit.unit : B.LeftMoves),
        by rw [ball_moveLeft, hL4 (PUnit.unit : B.LeftMoves)]⟩,
      fun _ ↦ ⟨default, by rw [ball_moveRight]; exact hB0.ge⟩,
      fun _ ↦ ⟨default, by rw [ball_moveRight]; exact hB0.le⟩⟩
  have hcut1 : (ball (dyadicToPGame 0) (dyadicToPGame 4) : PGame.{u}).Equiv (dyadicToPGame 1) := by
    refine simplicity_dyadic_cut (a := 0) (b := 4) (d := 1) (by decide) (by decide)
      fun d' hd0 _ ↦ ?_
    rw [dyadicToPGame_one, birthday_one]
    by_contra hlt; push Not at hlt
    have h0 : (dyadicToPGame d' : PGame.{u}).birthday = 0 := Order.lt_one_iff.mp hlt
    have heq0 : (dyadicToPGame d' : PGame.{u}).Equiv 0 := by
      rw [birthday_eq_zero_iff] at h0; have _ := h0.1; have _ := h0.2
      exact equiv_zero_iff.mpr ⟨isEmptyElim, isEmptyElim⟩
    rw [← dyadicToPGame_zero, dyadicToPGame_equiv_iff] at heq0
    subst heq0; exact lt_irrefl _ hd0
  have hcutm1 :
      (ball (dyadicToPGame (-4)) (dyadicToPGame 0) : PGame.{u}).Equiv (dyadicToPGame (-1)) := by
    refine simplicity_dyadic_cut (a := -4) (b := 0) (d := -1) (by decide) (by decide)
      fun d' _ hd0 ↦ ?_
    have hbm1 : (dyadicToPGame (-1) : PGame.{u}).birthday = 1 := by
      rw [show (-1 : Dyadic) = ((-1 : ℤ) : Dyadic) from rfl, dyadicToPGame_intCast,
        intToPGame_neg, intToPGame_one, birthday_neg, birthday_one]
    rw [hbm1]
    by_contra hlt; push Not at hlt
    have h0 : (dyadicToPGame d' : PGame.{u}).birthday = 0 := Order.lt_one_iff.mp hlt
    have heq0 : (dyadicToPGame d' : PGame.{u}).Equiv 0 := by
      rw [birthday_eq_zero_iff] at h0; have _ := h0.1; have _ := h0.2
      exact equiv_zero_iff.mpr ⟨isEmptyElim, isEmptyElim⟩
    rw [← dyadicToPGame_zero, dyadicToPGame_equiv_iff] at heq0
    subst heq0; exact lt_irrefl _ hd0
  have hB_p1 : (B.ordinalSum 1).Equiv (dyadicToPGame 1) := hB1_mod.equiv.trans hcut1
  have hB_m1 : (B.ordinalSum (-1)).Equiv (dyadicToPGame (-1)) := hBm1_mod.equiv.trans hcutm1
  have hstep1 : (B.ordinalSum specialZero).EquivModDom (B.ordinalSum (ball (-1) 1)) :=
    specialZero_equivModDom_ball.ordinalSum_right B
  have hstep2 : (B.ordinalSum (ball (-1) 1)).EquivModDom
      (ball (B.ordinalSum (-1)) (B.ordinalSum 1)) := by
    rw [equivModDom_iff]
    refine ⟨forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ ⟨default, ?_⟩, fun _ ↦ ⟨default, ?_⟩⟩,
      fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, ?_⟩),
      forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ⟨default, ?_⟩, fun _ ↦ ⟨default, ?_⟩⟩,
      fun _ ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ⟨default, ?_⟩)⟩
    · rw [ordinalSum_moveLeft_inl, ball_moveLeft]
      exact (moveLeft_lt_ordinalSum_base B (-1) i).le
    · rw [ordinalSum_moveLeft_inr, ball_moveLeft, ball_moveLeft]
    · rw [ordinalSum_moveLeft_inr, ball_moveLeft, ball_moveLeft]
    · rw [ordinalSum_moveRight_inl, ball_moveRight]
      exact (ordinalSum_lt_moveRight_base B 1 j).le
    · rw [ordinalSum_moveRight_inr, ball_moveRight, ball_moveRight]
    · rw [ordinalSum_moveRight_inr, ball_moveRight, ball_moveRight]
  have hstep3 : (ball (B.ordinalSum (-1)) (B.ordinalSum 1)).EquivModDom
      (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 (0 : ℤ))) := by
    rw [dyadicBall_def]
    have hL0 : (0 : Dyadic) + -Dyadic.ofIntWithPrec 1 (0 : ℤ) = -1 := by decide
    have hR0 : (0 : Dyadic) - -Dyadic.ofIntWithPrec 1 (0 : ℤ) = 1 := by decide
    rw [hL0, hR0]
    exact ball_congr_equivModDom hB_m1 hB_p1
  have hmod1 : (B.ordinalSum specialZero).EquivModDom
      (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 (0 : ℤ))) :=
    (hstep1.trans hstep2).trans hstep3
  refine ⟨hbal, hmod1, fun hmod2 ↦ ?_⟩
  have hball_eq : (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 (0 : ℤ)) : PGame.{u}).EquivModDom
      (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 ((-2 : ℤ) + 1))) :=
    hmod1.symm.trans hmod2
  obtain ⟨_, _, hR, _⟩ := equivModDom_iff.mp hball_eq
  have hj₀_ex : ∃ _ : (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 (0 : ℤ)) : PGame.{u}).RightMoves,
      True := by
    rw [dyadicBall_def]; exact ⟨default, trivial⟩
  obtain ⟨j₀, _⟩ := hj₀_ex
  obtain ⟨j, hj⟩ := hR j₀
  rw [dyadicBall_moveRight, dyadicBall_moveRight] at hj
  have h21 : (2 : Dyadic) ≤ 1 := by
    have hle := dyadicToPGame_le_iff.mp hj
    have hR2 : (0 : Dyadic) - -Dyadic.ofIntWithPrec 1 ((-2 : ℤ) + 1) = 2 := by decide
    have hR1 : (0 : Dyadic) - -Dyadic.ofIntWithPrec 1 (0 : ℤ) = 1 := by decide
    rwa [hR2, hR1] at hle
  exact (by decide : ¬ ((2 : Dyadic) ≤ 1)) h21

end Papers.arxiv_2305_16516

end
