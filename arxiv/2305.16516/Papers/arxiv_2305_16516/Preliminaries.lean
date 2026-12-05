module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Neil McKay, "Ordinal Sums
   of Numbers", arXiv:2305.16516 (v1), https://arxiv.org/abs/2305.16516v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Game.Dyadic.ShortSurreal
public import PaperLib.SetTheory.Game.OrdinalSum

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Preliminaries on Ordinal Sums Modulo Domination, Numbers, and Balls

This module formalizes Section 2 of Alexander Clow and Neil McKay's preprint
*"Ordinal Sums of Numbers"* (`arXiv:2305.16516v1`) under standard Lean axioms:

1. **Equivalence modulo domination (`EquivModDom`)**: equivalence refinement
   `equivModDom_equiv`, dominated-option elimination (`TeqImpDomRed`) for single Left/Right
   options, `insertLeft`/`insertRight`, general subtypes, and `Fin`-indexed move sets, Clow's
   ordinal-sum congruence theorem (`TeqBaseImpOSTeq`) and its equality corollary
   (`TeqBaseImpOSeq`), the converse separation example `{0 | 3}` vs `{1/2 | 3}` under `· : 1`,
   canonical short forms `IsCanonical`, and McKay's non-reversible-options congruence theorem
   (`McKay's Theorem`).
2. **Fundamental results about numbers**: Conway's Simplicity Theorem on dyadic and numeric cuts
   (`simplicity_dyadic_cut`, `simplicity_number_cut`), strict domination of base Left/Right
   options in ordinal sums (`OptionDominationInOrdSumsOfNumbers`), unit ordinal-sum reductions
   `G : 1` and `G : (-1)` (`OS1Dom`), and reduction of any short game with numeric options and
   nonempty move sets to a two-option dyadic cut (`Teq=Number`).
3. **Balls and balanced games**: two-option interval pre-games `ball x y` and dyadic balls
   `dyadicBall m Δ = {m + Δ | m - Δ}`, balancedness predicates `IsBalancedBall` and
   `IsBalancedGame`, verification of all benchmarks in Tables 1 and 2, the midpoint theorem
   `equiv_midpoint_of_balanced` (`BalcendImpliesEQ`), the repaired canonical-radius bound
   `canonical_radius_of_isBalanced` (`prop: canonical radius`) together with its necessity witness,
   and the exact dyadic-grid characterization `dyadicBall_isBalanced_pow_iff`.

## Main declarations

- `Papers.arxiv_2305_16516.equivModDom_remove_dominated_left`,
  `Papers.arxiv_2305_16516.equivModDom_remove_dominated_right`,
  `Papers.arxiv_2305_16516.equivModDom_ordinalSum_left`,
  `Papers.arxiv_2305_16516.equivModDom_ordinalSum_right`,
  `Papers.arxiv_2305_16516.ordinalSum_equiv_of_equivModDom`,
  `Papers.arxiv_2305_16516.IsCanonical`,
  `Papers.arxiv_2305_16516.mckay_ordinalSum_equiv`: Section 2.1 equivalence modulo domination,
  Clow's congruence theorem, and McKay's theorem.
- `Papers.arxiv_2305_16516.simplicity_dyadic_cut`,
  `Papers.arxiv_2305_16516.moveLeft_lt_ordinalSum`,
  `Papers.arxiv_2305_16516.ordinalSum_lt_moveRight`,
  `Papers.arxiv_2305_16516.ordinalSum_one_equivModDom`,
  `Papers.arxiv_2305_16516.ordinalSum_neg_one_equivModDom`,
  `Papers.arxiv_2305_16516.equivModDom_cut_of_numeric_options`: Section 2.2 simplicity,
  option domination in ordinal sums, and cut reduction.
- `Papers.arxiv_2305_16516.ball`, `Papers.arxiv_2305_16516.dyadicBall`,
  `Papers.arxiv_2305_16516.IsBalancedBall`, `Papers.arxiv_2305_16516.IsBalancedGame`,
  `Papers.arxiv_2305_16516.equiv_midpoint_of_balanced`,
  `Papers.arxiv_2305_16516.canonical_radius_of_isBalanced`,
  `Papers.arxiv_2305_16516.canonical_radius_grid`,
  `Papers.arxiv_2305_16516.dyadicBall_isBalanced_pow_iff`: Section 2.3 interval balls,
  balancedness, canonical radius bounds, and dyadic-grid characterization.

## Source correspondence

- `arXiv:2305.16516v1`, Section 2.1 (`TeqImpDomRed`, `TeqBaseImpOSTeq`, `TeqBaseImpOSeq`, lines
  357–359 converse example, `McKay's Theorem`).
- `arXiv:2305.16516v1`, Section 2.2 (`Simplicity Theorem`, `OptionDominationInOrdSumsOfNumbers`,
  `OS1Dom`, `Teq=Number`).
- `arXiv:2305.16516v1`, Section 2.3 (`Table 1`, `Table 2`, `BalcendImpliesEQ`,
  `prop: canonical radius`).

## Formalization Notes

- `arXiv:2305.16516v1`, Section 2.3, `prop: canonical radius` (line 461): the hypothesis for
  `m = a / 2^p ≠ 0` reads "where `a` is balanced or `p = 0`", which is an editorial slip for
  "where `a` is odd or `p = 0`" (with `p ≥ 0`). Without oddness of `a` (for instance `m = 1 =
  2 / 2^1` with `p = 1`, where `a = 2` admits the balanced ball `{1 | 3}` of value `2`),
  `dyadicBall 1 (-1) = {0 | 2}` is balanced with radius `Δ = -1 < -1 / 2^1`
  (`not_canonical_radius_without_odd`). The repaired statement `canonical_radius_of_isBalanced`
  uses `a % 2 ≠ 0 ∨ p = 0` for `p : ℕ`. In addition, line 468 defines the canonical radius of an
  integer as `1` rather than `-1` before writing `-1 / 2^j`; `canonicalRadius` uses `-1` for
  integers (`dyadicMeasure d = 0`).
-/

@[expose] public noncomputable section

universe u

namespace Papers.arxiv_2305_16516

open SetTheory PGame PaperLib.SetTheory.PGame

/-! ### Private Dyadic Helpers -/

private theorem dyadic_toRat_ofNat (n : ℕ) :
    (OfNat.ofNat n : Dyadic).toRat = (n : ℚ) := by
  change ((n : ℤ) : Dyadic).toRat = (n : ℚ); rw [Dyadic.toRat_intCast]; simp

private theorem dyadic_toRat_one : (1 : Dyadic).toRat = 1 := by
  change ((1 : ℤ) : Dyadic).toRat = 1; rw [Dyadic.toRat_intCast]; simp

private theorem dyadic_half_val : (Dyadic.ofIntWithPrec 1 1).toRat = (1 / 2 : ℚ) := by
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; norm_num

private theorem dyadic_zpow_step (p : ℕ) :
    (2 : ℚ) ^ (-(p : ℤ)) = 2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
  rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega

private theorem dyadic_ofIntWithPrec_div_two_sub (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    (Dyadic.ofIntWithPrec ((n - 1) / 2) p).toRat =
      (Dyadic.ofOdd n (p + 1 : ℕ) hn).toRat - (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow,
    dyadic_zpow_step p]
  have hdiv : (2 : ℚ) * (((n - 1) / 2 : ℤ) : ℚ) = ((n - 1 : ℤ) : ℚ) := by
    exact_mod_cast show 2 * ((n - 1) / 2) = n - 1 by omega
  rw [← mul_assoc, mul_comm (((n - 1) / 2 : ℤ) : ℚ) 2, hdiv]
  have hcast : ((n - 1 : ℤ) : ℚ) = (n : ℚ) - 1 := by push_cast; rfl
  rw [hcast, sub_mul, one_mul, Nat.cast_add, Nat.cast_one]

private theorem dyadic_ofIntWithPrec_div_two_add (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    (Dyadic.ofIntWithPrec ((n + 1) / 2) p).toRat =
      (Dyadic.ofOdd n (p + 1 : ℕ) hn).toRat + (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow,
    dyadic_zpow_step p]
  have hdiv : (2 : ℚ) * (((n + 1) / 2 : ℤ) : ℚ) = ((n + 1 : ℤ) : ℚ) := by
    exact_mod_cast show 2 * ((n + 1) / 2) = n + 1 by omega
  rw [← mul_assoc, mul_comm (((n + 1) / 2 : ℤ) : ℚ) 2, hdiv]
  have hcast : ((n + 1 : ℤ) : ℚ) = (n : ℚ) + 1 := by push_cast; rfl
  rw [hcast, add_mul, one_mul, Nat.cast_add, Nat.cast_one]

private theorem dyadic_birthday_ge_one_of_gt_zero {d : Dyadic} (hd : 0 < d) :
    (1 : Ordinal.{u}) ≤ (dyadicToPGame d : PGame.{u}).birthday := by
  by_contra hlt; push Not at hlt
  have h0 : (dyadicToPGame d : PGame.{u}).birthday = 0 := Order.lt_one_iff.mp hlt
  have heq0 : (dyadicToPGame d : PGame.{u}).Equiv 0 := by
    rw [birthday_eq_zero_iff] at h0; have _ := h0.1; have _ := h0.2
    exact equiv_zero_iff.mpr ⟨isEmptyElim, isEmptyElim⟩
  rw [← dyadicToPGame_zero, dyadicToPGame_equiv_iff] at heq0
  subst heq0; exact lt_irrefl (0 : Dyadic) hd

private theorem dyadic_birthday_ge_two_of_gt_one {d : Dyadic} (hd : 1 < d) :
    (2 : Ordinal.{u}) ≤ (dyadicToPGame d : PGame.{u}).birthday := by
  by_contra hlt; push Not at hlt
  have hle1 : (dyadicToPGame d : PGame.{u}).birthday ≤ 1 := by
    have h2 : (2 : Ordinal.{u}) = 1 + 1 := one_add_one_eq_two.symm
    rw [h2, Order.lt_add_one_iff] at hlt; exact hlt
  have hd_le1 : (dyadicToPGame d : PGame.{u}) ≤ dyadicToPGame 1 :=
    (le_toPGame_of_birthday_le hle1).trans
      (Ordinal.toPGame_one_equiv.le.trans (by rw [dyadicToPGame_one]))
  exact hd.not_ge (dyadicToPGame_le_iff.mp hd_le1)

/-! ### Section 2.1: Equivalence Modulo Domination -/

/-- Equivalence modulo domination refines Conway equivalence (`G ≜ H → G = H`). -/
theorem equivModDom_equiv {G H : PGame.{u}} (h : G.EquivModDom H) : G.Equiv H := h.equiv

/-- Equivalence modulo domination implies `G ≤ H`. -/
theorem equivModDom_le {G H : PGame.{u}} (h : G.EquivModDom H) : G ≤ H := h.le

/-- Equivalence modulo domination implies `H ≤ G`. -/
theorem equivModDom_ge {G H : PGame.{u}} (h : G.EquivModDom H) : H ≤ G := h.ge

/-- Conway equivalence does not imply equivalence modulo domination: `{-1 | 1}.Equiv 0` while
`¬ ({-1 | 1}).EquivModDom 0`. -/
theorem equiv_not_implies_equivModDom :
    ∃ G H : PGame.{u}, G.Equiv H ∧ ¬ G.EquivModDom H := exists_equiv_not_equivModDom

/-- **Dominated option insertion (Left).** Adjoining a Left option dominated by an existing Left
option preserves equivalence modulo domination. -/
theorem equivModDom_insertLeft_of_dominated {G G' : PGame.{u}} (i : G.LeftMoves)
    (hdom : G' ≤ G.moveLeft i) : (G.insertLeft G').EquivModDom G :=
  insertLeft_equivModDom_of_le_moveLeft i hdom

/-- **Dominated option insertion (Right).** Adjoining a Right option dominated by an existing Right
option preserves equivalence modulo domination. -/
theorem equivModDom_insertRight_of_dominated {G G'' : PGame.{u}} (j : G.RightMoves)
    (hdom : G.moveRight j ≤ G'') : (G.insertRight G'').EquivModDom G :=
  insertRight_equivModDom_of_moveRight_le j hdom

/-- **Dominated option elimination (subtype form).** Retaining subsets of Left and Right moves
that dominate every discarded option yields a pre-game equivalent modulo domination to `G`. -/
theorem equivModDom_remove_dominated_subtype (G : PGame.{u})
    {pL : G.LeftMoves → Prop} {pR : G.RightMoves → Prop}
    (hpL : ∀ i, ∃ i', pL i' ∧ G.moveLeft i ≤ G.moveLeft i')
    (hpR : ∀ j, ∃ j', pR j' ∧ G.moveRight j' ≤ G.moveRight j) :
    G.EquivModDom
      (mk {i // pL i} {j // pR j} (fun i ↦ G.moveLeft i.1) (fun j ↦ G.moveRight j.1)) :=
  (subtype_equivModDom G hpL hpR).symm

/-- **Dominated option elimination (Left).** Removing a single Left option `i₀` dominated by
another Left option `i₁ ≠ i₀` yields a pre-game equivalent modulo domination to `G`. -/
theorem equivModDom_remove_dominated_left {G : PGame.{u}} (i₀ : G.LeftMoves)
    (hdom : ∃ i₁ : G.LeftMoves, i₁ ≠ i₀ ∧ G.moveLeft i₀ ≤ G.moveLeft i₁) :
    G.EquivModDom
      (mk {i : G.LeftMoves // i ≠ i₀} G.RightMoves (fun i ↦ G.moveLeft i.1) G.moveRight) := by
  classical
  refine equivModDom_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ⟨i.1, le_rfl⟩,
    fun j ↦ ⟨j, le_rfl⟩, fun j ↦ ⟨j, le_rfl⟩⟩
  by_cases hi : i = i₀
  · subst hi; obtain ⟨i₁, hne, hle⟩ := hdom; exact ⟨⟨i₁, hne⟩, hle⟩
  · exact ⟨⟨i, hi⟩, le_rfl⟩

/-- **Dominated option elimination (Right).** Removing a single Right option `j₀` dominated by
another Right option `j₁ ≠ j₀` yields a pre-game equivalent modulo domination to `G`. -/
theorem equivModDom_remove_dominated_right {G : PGame.{u}} (j₀ : G.RightMoves)
    (hdom : ∃ j₁ : G.RightMoves, j₁ ≠ j₀ ∧ G.moveRight j₁ ≤ G.moveRight j₀) :
    G.EquivModDom
      (mk G.LeftMoves {j : G.RightMoves // j ≠ j₀} G.moveLeft (fun j ↦ G.moveRight j.1)) := by
  classical
  refine equivModDom_iff.mpr ⟨fun i ↦ ⟨i, le_rfl⟩, fun i ↦ ⟨i, le_rfl⟩,
    fun j ↦ ?_, fun j ↦ ⟨j.1, le_rfl⟩⟩
  by_cases hj : j = j₀
  · subst hj; obtain ⟨j₁, hne, hle⟩ := hdom; exact ⟨⟨j₁, hne⟩, hle⟩
  · exact ⟨⟨j, hj⟩, le_rfl⟩

private theorem fin_exists_succAbove_eq {n : ℕ} (i₀ i : Fin (n + 1)) (hne : i ≠ i₀) :
    ∃ k : Fin n, i₀.succAbove k = i := by
  by_cases h : i.1 < i₀.1
  · refine ⟨⟨i.1, by omega⟩, ?_⟩
    dsimp [Fin.succAbove]; split_ifs with hlt
    · ext; simp
    · exfalso; exact hlt (Fin.lt_def.mpr h)
  · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
    dsimp [Fin.succAbove]; split_ifs with hlt
    · exfalso; have hlt' : i.1 - 1 < i₀.1 := Fin.lt_def.mp hlt
      have hne' : i.1 ≠ i₀.1 := fun heq ↦ hne (Fin.ext heq); omega
    · ext; simp; have hne' : i.1 ≠ i₀.1 := fun heq ↦ hne (Fin.ext heq); omega

/-- **Dominated option elimination (Left, `Fin`-indexed).** Removing a dominated Left option at
index `i₀ : Fin (n + 1)` via `Fin.succAbove` preserves equivalence modulo domination. -/
theorem equivModDom_remove_dominated_left_fin {n : ℕ} {R : Type u}
    (fL : Fin (n + 1) → PGame.{u}) (fR : R → PGame.{u}) (i₀ : Fin (n + 1))
    (hdom : ∃ i₁ : Fin (n + 1), i₁ ≠ i₀ ∧ fL i₀ ≤ fL i₁) :
    (mk (ULift.{u} (Fin (n + 1))) R (fun i ↦ fL i.down) fR).EquivModDom
      (mk (ULift.{u} (Fin n)) R (fun k ↦ fL (i₀.succAbove k.down)) fR) := by
  classical
  rw [equivModDom_iff]
  simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
  refine ⟨fun i ↦ ?_, fun k ↦ ⟨⟨i₀.succAbove k.down⟩, le_rfl⟩,
    fun j ↦ ⟨j, le_rfl⟩, fun j ↦ ⟨j, le_rfl⟩⟩
  by_cases hi : i.down = i₀
  · obtain ⟨i₁, hne, hle⟩ := hdom
    obtain ⟨k, hk⟩ := fin_exists_succAbove_eq i₀ i₁ hne
    exact ⟨⟨k⟩, by simpa only [hi, hk] using hle⟩
  · obtain ⟨k, hk⟩ := fin_exists_succAbove_eq i₀ i.down hi
    exact ⟨⟨k⟩, by simp only [hk, le_rfl]⟩

/-- **Dominated option elimination (Right, `Fin`-indexed).** Removing a dominated Right option at
index `j₀ : Fin (n + 1)` via `Fin.succAbove` preserves equivalence modulo domination. -/
theorem equivModDom_remove_dominated_right_fin {L : Type u} {n : ℕ}
    (fL : L → PGame.{u}) (fR : Fin (n + 1) → PGame.{u}) (j₀ : Fin (n + 1))
    (hdom : ∃ j₁ : Fin (n + 1), j₁ ≠ j₀ ∧ fR j₁ ≤ fR j₀) :
    (mk L (ULift.{u} (Fin (n + 1))) fL (fun j ↦ fR j.down)).EquivModDom
      (mk L (ULift.{u} (Fin n)) fL (fun k ↦ fR (j₀.succAbove k.down))) := by
  classical
  rw [equivModDom_iff]
  simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
  refine ⟨fun i ↦ ⟨i, le_rfl⟩, fun i ↦ ⟨i, le_rfl⟩,
    fun j ↦ ?_, fun k ↦ ⟨⟨j₀.succAbove k.down⟩, le_rfl⟩⟩
  by_cases hj : j.down = j₀
  · obtain ⟨j₁, hne, hle⟩ := hdom
    obtain ⟨k, hk⟩ := fin_exists_succAbove_eq j₀ j₁ hne
    exact ⟨⟨k⟩, by simpa only [hj, hk] using hle⟩
  · obtain ⟨k, hk⟩ := fin_exists_succAbove_eq j₀ j.down hj
    exact ⟨⟨k⟩, by simp only [hk, le_rfl]⟩

/-- **Clow's theorem (base congruence).** If `G.EquivModDom H`, then
`(G.ordinalSum K).EquivModDom (H.ordinalSum K)` for every pre-game `K`. -/
theorem equivModDom_ordinalSum_left {G H : PGame.{u}} (h : G.EquivModDom H) (K : PGame.{u}) :
    (G.ordinalSum K).EquivModDom (H.ordinalSum K) := h.ordinalSum_left K

/-- **Clow's theorem (subordinate congruence).** If `G.EquivModDom H`, then
`(K.ordinalSum G).EquivModDom (K.ordinalSum H)` for every pre-game `K`. -/
theorem equivModDom_ordinalSum_right {G H : PGame.{u}} (h : G.EquivModDom H) (K : PGame.{u}) :
    (K.ordinalSum G).EquivModDom (K.ordinalSum H) := h.ordinalSum_right K

/-- **Clow's congruence theorem.** If `G.EquivModDom H`, then for every pre-game `K`,
`(G.ordinalSum K).EquivModDom (H.ordinalSum K)` and
`(K.ordinalSum G).EquivModDom (K.ordinalSum H)`. -/
theorem equivModDom_ordinalSum {G H : PGame.{u}} (h : G.EquivModDom H) (K : PGame.{u}) :
    (G.ordinalSum K).EquivModDom (H.ordinalSum K) ∧
      (K.ordinalSum G).EquivModDom (K.ordinalSum H) :=
  ⟨h.ordinalSum_left K, h.ordinalSum_right K⟩

/-- **Ordinal-sum equality from equivalence modulo domination.** If `G.EquivModDom H`, then
`(G.ordinalSum K).Equiv (H.ordinalSum K)` for every pre-game `K`. -/
theorem ordinalSum_equiv_of_equivModDom {G H : PGame.{u}} (h : G.EquivModDom H) (K : PGame.{u}) :
    (G.ordinalSum K).Equiv (H.ordinalSum K) := (h.ordinalSum_left K).equiv

/-- Subordinate ordinal-sum equality from equivalence modulo domination. -/
theorem ordinalSum_equiv_of_equivModDom_right {G H : PGame.{u}} (h : G.EquivModDom H)
    (K : PGame.{u}) : (K.ordinalSum G).Equiv (K.ordinalSum H) := (h.ordinalSum_right K).equiv

private theorem dyadic_zero_lt_half : (0 : Dyadic) < Dyadic.ofIntWithPrec 1 1 := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, dyadic_half_val]; norm_num

private theorem dyadic_half_lt_one : Dyadic.ofIntWithPrec 1 1 < 1 := by
  rw [← Dyadic.toRat_lt_toRat_iff, dyadic_half_val, dyadic_toRat_one]; norm_num

private theorem dyadic_one_lt_three : (1 : Dyadic) < 3 := by
  rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_one, dyadic_toRat_ofNat]; norm_num

private theorem cut_three_equiv_one {a : Dyadic} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame 3) : PGame.{u}).Equiv 1 := by
  have ha3 : a < 3 := ha1.trans dyadic_one_lt_three
  let cut : PGame.{u} := mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame 3)
  have _ : IsNumeric cut := isNumeric_mk_iff.mpr
    ⟨fun _ _ ↦ dyadicToPGame_lt_iff.mpr ha3, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  refine (IsNumeric.equiv_of_fits_of_not_fits (x := cut) (z := 1) ?_ ?_ isEmptyElim).symm
  · refine fits_mk_iff.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [← dyadicToPGame_one]; exact dyadicToPGame_lt_iff.mpr ha1
    · rw [← dyadicToPGame_one]; exact dyadicToPGame_lt_iff.mpr dyadic_one_lt_three
  · intro _ hfits; rw [one_moveLeft] at hfits
    have hlt : (dyadicToPGame a : PGame.{u}) < 0 := (fits_mk_iff.mp hfits).1 PUnit.unit
    rw [← dyadicToPGame_zero, dyadicToPGame_lt_iff] at hlt; exact hlt.not_ge ha0

private theorem cut_three_ordinalSum_one_equivModDom {a : Dyadic} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ((mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame 3) : PGame.{u}).ordinalSum
      1).EquivModDom
      (mk PUnit PUnit (fun _ ↦ (1 : PGame.{u})) (fun _ ↦ dyadicToPGame 3)) := by
  let cut : PGame.{u} := mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame 3)
  let tgt : PGame.{u} := mk PUnit PUnit (fun _ ↦ (1 : PGame.{u})) (fun _ ↦ dyadicToPGame 3)
  have hsum0_eq : (cut.ordinalSum (0 : PGame.{u})).Equiv 1 :=
    (ordinalSum_zero_equiv cut).trans (cut_three_equiv_one ha0 ha1)
  rw [equivModDom_iff]
  refine ⟨forall_leftMoves_ordinalSum.mpr ⟨fun _ ↦ ⟨(PUnit.unit : tgt.LeftMoves), ?_⟩,
      fun _ ↦ ⟨(PUnit.unit : tgt.LeftMoves), ?_⟩⟩,
    fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, ?_⟩),
    forall_rightMoves_ordinalSum.mpr ⟨fun _ ↦ ⟨(PUnit.unit : tgt.RightMoves), ?_⟩,
      fun j' ↦ j'.elim⟩,
    fun _ ↦ ?_⟩
  · rw [ordinalSum_moveLeft_inl]; change (dyadicToPGame a : PGame.{u}) ≤ 1
    rw [← dyadicToPGame_one]; exact dyadicToPGame_le_iff.mpr ha1.le
  · rw [ordinalSum_moveLeft_inr, one_moveLeft]; exact hsum0_eq.le
  · rw [ordinalSum_moveLeft_inr, one_moveLeft]; exact hsum0_eq.ge
  · rw [ordinalSum_moveRight_inl]; rfl
  · refine exists_rightMoves_ordinalSum.mpr ?_
    have j0 : (mk PUnit.{u + 1} PUnit.{u + 1}
        (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame 3)).RightMoves := PUnit.unit
    refine Or.inl ⟨j0, ?_⟩
    rw [ordinalSum_moveRight_inl]; change dyadicToPGame 3 ≤ dyadicToPGame 3; exact le_rfl

/-- Converse-failure benchmark (first game): `{0 | 3}.Equiv 1`. -/
theorem converse_ex_zero_three_equiv_one :
    (mk PUnit PUnit (fun _ ↦ (0 : PGame.{u})) (fun _ ↦ dyadicToPGame 3)).Equiv 1 := by
  simpa only [dyadicToPGame_zero] using cut_three_equiv_one (a := 0) le_rfl (by
    rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, dyadic_toRat_one]; norm_num)

/-- Converse-failure benchmark (second game): `{1/2 | 3}.Equiv 1`. -/
theorem converse_ex_half_three_equiv_one :
    (mk PUnit PUnit (fun _ ↦ dyadicToPGame (Dyadic.ofIntWithPrec 1 1))
      (fun _ ↦ dyadicToPGame 3)).Equiv 1 :=
  cut_three_equiv_one dyadic_zero_lt_half.le dyadic_half_lt_one

/-- `{0 | 3}` and `{1/2 | 3}` are not equivalent modulo domination. -/
theorem converse_ex_not_equivModDom :
    ¬ (mk PUnit PUnit (fun _ ↦ (0 : PGame.{u})) (fun _ ↦ dyadicToPGame 3)).EquivModDom
      (mk PUnit PUnit (fun _ ↦ dyadicToPGame (Dyadic.ofIntWithPrec 1 1))
        (fun _ ↦ dyadicToPGame 3)) := by
  intro h; rw [equivModDom_iff] at h
  simp only [leftMoves_mk, moveLeft_mk] at h
  obtain ⟨_, hle⟩ := h.2.1 PUnit.unit
  rw [← dyadicToPGame_zero, dyadicToPGame_le_iff] at hle
  exact dyadic_zero_lt_half.not_ge hle

/-- `{0 | 3} : 1` is equivalent modulo domination to `{1 | 3}`. -/
theorem converse_ex_zero_three_ordinalSum_one :
    ((mk PUnit PUnit (fun _ ↦ (0 : PGame.{u})) (fun _ ↦ dyadicToPGame 3)).ordinalSum
      1).EquivModDom
      (mk PUnit PUnit (fun _ ↦ (1 : PGame.{u})) (fun _ ↦ dyadicToPGame 3)) := by
  simpa only [dyadicToPGame_zero] using cut_three_ordinalSum_one_equivModDom (a := 0) le_rfl (by
    rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, dyadic_toRat_one]; norm_num)

/-- `{1/2 | 3} : 1` is equivalent modulo domination to `{1 | 3}`. -/
theorem converse_ex_half_three_ordinalSum_one :
    ((mk PUnit PUnit (fun _ ↦ dyadicToPGame (Dyadic.ofIntWithPrec 1 1))
      (fun _ ↦ dyadicToPGame 3)).ordinalSum 1).EquivModDom
      (mk PUnit PUnit (fun _ ↦ (1 : PGame.{u})) (fun _ ↦ dyadicToPGame 3)) :=
  cut_three_ordinalSum_one_equivModDom dyadic_zero_lt_half.le dyadic_half_lt_one

/-- Counterexample showing the converses of ordinal-sum congruence (`EquivModDom` and `Equiv`)
fail: `{0 | 3}` and `{1/2 | 3}` both equal `1` and satisfy `¬ {0 | 3} ≜ {1/2 | 3}`, yet
`({0 | 3} : 1) ≜ {1 | 3} ≜ ({1/2 | 3} : 1)`. -/
theorem converse_ex_ordinalSum_equivModDom :
    let g₀ : PGame.{u} := mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ dyadicToPGame 3)
    let g₁ : PGame.{u} :=
      mk PUnit PUnit (fun _ ↦ dyadicToPGame (Dyadic.ofIntWithPrec 1 1)) (fun _ ↦ dyadicToPGame 3)
    let g₂ : PGame.{u} := mk PUnit PUnit (fun _ ↦ 1) (fun _ ↦ dyadicToPGame 3)
    g₀.Equiv 1 ∧ g₁.Equiv 1 ∧ ¬ g₀.EquivModDom g₁ ∧
      (g₀.ordinalSum 1).EquivModDom g₂ ∧ (g₁.ordinalSum 1).EquivModDom g₂ ∧
      (g₀.ordinalSum 1).EquivModDom (g₁.ordinalSum 1) ∧
      (g₀.ordinalSum 1).Equiv (g₁.ordinalSum 1) :=
  ⟨converse_ex_zero_three_equiv_one, converse_ex_half_three_equiv_one,
    converse_ex_not_equivModDom, converse_ex_zero_three_ordinalSum_one,
    converse_ex_half_three_ordinalSum_one,
    converse_ex_zero_three_ordinalSum_one.trans converse_ex_half_three_ordinalSum_one.symm,
    (converse_ex_zero_three_ordinalSum_one.trans
      converse_ex_half_three_ordinalSum_one.symm).equiv⟩

/-- A short pre-game is in *canonical form* (`IsCanonical`) if it has no dominated (or duplicate)
Left or Right options, has no reversible options (`HasNoReversibleOptions`), and every option is
hereditarily canonical. -/
inductive IsCanonical : PGame.{u} → Prop
  | mk {g : PGame.{u}} [IsShort g]
      (hdomL : ∀ i₁ i₂ : g.LeftMoves, i₁ ≠ i₂ → ¬ g.moveLeft i₁ ≤ g.moveLeft i₂)
      (hdomR : ∀ j₁ j₂ : g.RightMoves, j₁ ≠ j₂ → ¬ g.moveRight j₂ ≤ g.moveRight j₁)
      (hrev : g.HasNoReversibleOptions)
      (hL : ∀ i, IsCanonical (g.moveLeft i))
      (hR : ∀ j, IsCanonical (g.moveRight j)) : IsCanonical g

/-- Recursive characterization of `IsCanonical`. -/
theorem isCanonical_iff {g : PGame.{u}} :
    IsCanonical g ↔
      IsShort g ∧
      (∀ i₁ i₂ : g.LeftMoves, i₁ ≠ i₂ → ¬ g.moveLeft i₁ ≤ g.moveLeft i₂) ∧
      (∀ j₁ j₂ : g.RightMoves, j₁ ≠ j₂ → ¬ g.moveRight j₂ ≤ g.moveRight j₁) ∧
      g.HasNoReversibleOptions ∧
      (∀ i, IsCanonical (g.moveLeft i)) ∧
      (∀ j, IsCanonical (g.moveRight j)) :=
  ⟨fun h ↦ by cases h with | @mk g hs hL hR hr ihL ihR => exact ⟨hs, hL, hR, hr, ihL, ihR⟩,
    fun ⟨hs, hL, hR, hr, ihL, ihR⟩ ↦ @IsCanonical.mk g hs hL hR hr ihL ihR⟩

/-- Every canonical pre-game is short. -/
theorem IsCanonical.isShort {g : PGame.{u}} (h : IsCanonical g) : IsShort g :=
  (isCanonical_iff.mp h).1

/-- Every canonical pre-game has no reversible options. -/
theorem IsCanonical.hasNoReversibleOptions {g : PGame.{u}} (h : IsCanonical g) :
    g.HasNoReversibleOptions := (isCanonical_iff.mp h).2.2.2.1

/-- `0` is in canonical form. -/
theorem isCanonical_zero : IsCanonical (0 : PGame.{u}) :=
  IsCanonical.mk (fun i ↦ i.elim) (fun j ↦ j.elim) hasNoReversibleOptions_zero
    (fun i ↦ i.elim) (fun j ↦ j.elim)

/-- `1` is in canonical form. -/
theorem isCanonical_one : IsCanonical (1 : PGame.{u}) :=
  IsCanonical.mk
    (fun i₁ i₂ hne ↦ False.elim (hne (Subsingleton.elim i₁ i₂)))
    (fun j ↦ j.elim) hasNoReversibleOptions_one
    (fun i ↦ by rw [one_moveLeft]; exact isCanonical_zero) (fun j ↦ j.elim)

/-- Canonical form is preserved by negation. -/
theorem IsCanonical.neg {g : PGame.{u}} (hg : IsCanonical g) : IsCanonical (-g) := by
  induction hg with
  | @mk g hs hdomL hdomR hrev _ _ ihL ihR =>
    have _ : IsShort (-g) := @instIsShortNeg g hs
    refine IsCanonical.mk ?_ ?_ (hasNoReversibleOptions_neg_iff.mpr hrev) ?_ ?_
    · rw [forall_leftMoves_neg]; intro j₁; rw [forall_leftMoves_neg]; intro j₂ hne
      rw [moveLeft_neg, moveLeft_neg, neg_le_neg_iff]
      exact hdomR j₁ j₂ (fun h ↦ hne (congrArg toLeftMovesNeg.symm h))
    · rw [forall_rightMoves_neg]; intro i₁; rw [forall_rightMoves_neg]; intro i₂ hne
      rw [moveRight_neg, moveRight_neg, neg_le_neg_iff]
      exact hdomL i₁ i₂ (fun h ↦ hne (congrArg toRightMovesNeg.symm h))
    · rw [forall_leftMoves_neg]; intro j; rw [moveLeft_neg]; exact ihR j
    · rw [forall_rightMoves_neg]; intro i; rw [moveRight_neg]; exact ihL i

private theorem natToPGame_hasNoReversibleOptions (n : ℕ) :
    (natToPGame n : PGame.{u}).HasNoReversibleOptions := by
  cases n with
  | zero => exact hasNoReversibleOptions_zero
  | succ n =>
    refine ⟨fun ⟨i, j, _⟩ ↦ ?_, fun ⟨j, _⟩ ↦ j.elim⟩
    revert j; rw [natToPGame_succ_moveLeft]; exact isEmptyElim

/-- Every canonical natural-number pre-game `natToPGame n` is in canonical form. -/
theorem natToPGame_isCanonical (n : ℕ) : IsCanonical (natToPGame n : PGame.{u}) := by
  induction n with
  | zero => rw [natToPGame_zero]; exact isCanonical_zero
  | succ n ih =>
    refine IsCanonical.mk
      (fun i₁ i₂ hne ↦ False.elim (hne (Subsingleton.elim i₁ i₂)))
      (fun j ↦ j.elim) (natToPGame_hasNoReversibleOptions (n + 1)) ?_ (fun j ↦ j.elim)
    intro i; rw [natToPGame_succ_moveLeft]; exact ih

/-- Every canonical integer pre-game `intToPGame a` is in canonical form. -/
theorem intToPGame_isCanonical (a : ℤ) : IsCanonical (intToPGame a : PGame.{u}) := by
  cases a with
  | ofNat n => change IsCanonical (natToPGame n); exact natToPGame_isCanonical n
  | negSucc n => exact (natToPGame_isCanonical (n + 1)).neg

/-- Every canonical dyadic pre-game `dyadicToPGame d` is in canonical form. -/
theorem dyadicToPGame_isCanonical (d : Dyadic) : IsCanonical (dyadicToPGame d : PGame.{u}) := by
  suffices ∀ m : ℕ, ∀ d : Dyadic, dyadicMeasure d ≤ m → IsCanonical (dyadicToPGame d : PGame.{u})
    from this (dyadicMeasure d) d le_rfl
  intro m; induction m with
  | zero =>
    intro d hd; cases d with
    | zero => rw [Dyadic.zero_eq, dyadicToPGame_zero]; exact isCanonical_zero
    | ofOdd n k hn =>
      rw [dyadicToPGame_ofOdd_nonpos n k hn (by simp only [dyadicMeasure] at hd; omega)]
      exact intToPGame_isCanonical _
  | succ m ih =>
    intro d hd; cases d with
    | zero => rw [Dyadic.zero_eq, dyadicToPGame_zero]; exact isCanonical_zero
    | ofOdd n k hn =>
      by_cases hk : k ≤ 0
      · rw [dyadicToPGame_ofOdd_nonpos n k hn hk]; exact intToPGame_isCanonical _
      · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
        have hpm : p ≤ m := by simp only [dyadicMeasure] at hd; omega
        refine IsCanonical.mk
          (fun i₁ i₂ hne ↦ False.elim (hne (Subsingleton.elim i₁ i₂)))
          (fun j₁ j₂ hne ↦ False.elim (hne (Subsingleton.elim j₁ j₂)))
          (dyadicToPGame_hasNoReversibleOptions _)
          (fun i ↦ by
            rw [dyadicToPGame_ofOdd_pos_moveLeft]
            exact ih _ ((dyadicMeasure_ofIntWithPrec_le _ p).trans hpm))
          (fun j ↦ by
            rw [dyadicToPGame_ofOdd_pos_moveRight]
            exact ih _ ((dyadicMeasure_ofIntWithPrec_le _ p).trans hpm))

/-- **McKay's theorem (general non-reversible form).** If `G` and `K` have no reversible options
and `G.Equiv K`, then `(G.ordinalSum H).Equiv (K.ordinalSum H)` for all `H`. -/
theorem mckay_ordinalSum_equiv_of_hasNoReversibleOptions {G K : PGame.{u}}
    (hG : G.HasNoReversibleOptions) (hK : K.HasNoReversibleOptions) (heq : G.Equiv K)
    (H : PGame.{u}) : (G.ordinalSum H).Equiv (K.ordinalSum H) :=
  ordinalSum_equiv_of_hasNoReversibleOptions hG hK heq H

/-- **McKay's theorem (canonical-form version).** If `G` has no reversible options and `K` is in
canonical form with `G.Equiv K`, then `(G.ordinalSum H).Equiv (K.ordinalSum H)` for all `H`. -/
theorem mckay_ordinalSum_equiv_of_isCanonical {G K : PGame.{u}}
    (hG : G.HasNoReversibleOptions) (hK : IsCanonical K) (heq : G.Equiv K) (H : PGame.{u}) :
    (G.ordinalSum H).Equiv (K.ordinalSum H) :=
  ordinalSum_equiv_of_hasNoReversibleOptions hG hK.hasNoReversibleOptions heq H

/-- **McKay's theorem (dyadic canonical base).** If `G` has no reversible options and is
Conway-equivalent to a canonical dyadic pre-game `dyadicToPGame d`, then
`(G.ordinalSum H).Equiv ((dyadicToPGame d).ordinalSum H)` for every `H`. -/
theorem mckay_ordinalSum_equiv {G : PGame.{u}} (hG : G.HasNoReversibleOptions) {d : Dyadic}
    (heq : G.Equiv (dyadicToPGame d)) (H : PGame.{u}) :
    (G.ordinalSum H).Equiv ((dyadicToPGame d).ordinalSum H) :=
  mckay_ordinalSum_equiv_of_isCanonical hG (dyadicToPGame_isCanonical d) heq H

/-! ### Section 2.2: Fundamental Results About Numbers -/

/-- **Conway's Simplicity Theorem on dyadic cuts (existence and uniqueness).** For any
`a < b : Dyadic`, there is a unique `d : Dyadic` in `(a, b)` minimizing
`(dyadicToPGame d).birthday`, and `{dyadicToPGame a | dyadicToPGame b}.Equiv (dyadicToPGame d)`.
-/
theorem existsUnique_simplicity_dyadic_cut (a b : Dyadic) (hab : a < b) :
    ∃! d : Dyadic, a < d ∧ d < b ∧
      (∀ d' : Dyadic, a < d' → d' < b →
        (dyadicToPGame d : PGame.{u}).birthday ≤ (dyadicToPGame d' : PGame.{u}).birthday) ∧
      (mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame b) : PGame.{u}).Equiv
        (dyadicToPGame d) :=
  dyadicToPGame_cut_equiv a b hab

/-- **Conway's Simplicity Theorem on dyadic cuts.** If `d : Dyadic` lies in `(a, b)` and minimizes
`(dyadicToPGame ·).birthday` on `(a, b)`, then
`{dyadicToPGame a | dyadicToPGame b}.Equiv (dyadicToPGame d)`. -/
theorem simplicity_dyadic_cut {a b d : Dyadic} (ha : a < d) (hb : d < b)
    (hmin : ∀ d' : Dyadic, a < d' → d' < b →
      (dyadicToPGame d : PGame.{u}).birthday ≤ (dyadicToPGame d' : PGame.{u}).birthday) :
    (mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame b) : PGame.{u}).Equiv
      (dyadicToPGame d) := by
  let cut : PGame.{u} := mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame b)
  have _ : IsNumeric cut := isNumeric_mk_iff.mpr
    ⟨fun _ _ ↦ dyadicToPGame_lt_iff.mpr (ha.trans hb), fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  have hnot : ∀ (g : PGame.{u}) [IsShort g] [IsNumeric g],
      g.birthday < (dyadicToPGame d : PGame.{u}).birthday →
      ¬ g.Fits cut := by
    intro g _ _ hbd hfits
    obtain ⟨d', hd', _⟩ := exists_dyadic_equiv_of_isShort_isNumeric g
    have hbd_lt : (dyadicToPGame d' : PGame.{u}).birthday <
        (dyadicToPGame d : PGame.{u}).birthday :=
      (dyadicToPGame_minimal_birthday d' _ hd'.symm).trans_lt hbd
    have ha' : a < d' := dyadicToPGame_lt_iff.mp
      (((PGame.Equiv.refl (dyadicToPGame a)).lt_congr hd').mp ((fits_mk_iff.mp hfits).1 PUnit.unit))
    have hb' : d' < b := dyadicToPGame_lt_iff.mp
      ((hd'.lt_congr (PGame.Equiv.refl (dyadicToPGame b))).mp
        ((fits_mk_iff.mp hfits).2 PUnit.unit))
    exact hbd_lt.not_ge (hmin d' ha' hb')
  refine (IsNumeric.equiv_of_fits_of_not_fits
    (fits_mk_iff.mpr ⟨fun _ ↦ dyadicToPGame_lt_iff.mpr ha,
      fun _ ↦ dyadicToPGame_lt_iff.mpr hb⟩)
    (fun i ↦ hnot _ (birthday_moveLeft_lt _ i))
    (fun j ↦ hnot _ (birthday_moveRight_lt _ j))).symm

/-- **Conway's Simplicity Theorem on numeric cuts.** For any numeric pre-games `a < b`, there
exists a numeric pre-game `x` in `(a, b)` of minimal birthday in `(a, b)` such that
`{a | b}.Equiv x`. -/
theorem simplicity_number_cut {a b : PGame.{u}} [IsNumeric a] [IsNumeric b] (hab : a < b) :
    ∃ x : PGame.{u}, ∃ _ : IsNumeric x, a < x ∧ x < b ∧
      (∀ (w : PGame.{u}) [IsNumeric w], a < w → w < b → x.birthday ≤ w.birthday) ∧
      (mk PUnit PUnit (fun _ ↦ a) (fun _ ↦ b)).Equiv x := by
  let cut : PGame.{u} := mk PUnit PUnit (fun _ ↦ a) (fun _ ↦ b)
  have _ : IsNumeric cut := isNumeric_mk_iff.mpr
    ⟨fun _ _ ↦ hab, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  obtain ⟨x, hx_num, hx_fits, hx_min, hx_eq⟩ := IsNumeric.exists_minimal_birthday_fits cut
  refine ⟨x, hx_num, (fits_mk_iff.mp hx_fits).1 PUnit.unit,
    (fits_mk_iff.mp hx_fits).2 PUnit.unit, fun w hw haw hwb ↦ ?_, hx_eq.symm⟩
  exact @hx_min w hw (fits_mk_iff.mpr ⟨fun _ ↦ haw, fun _ ↦ hwb⟩)

/-- **Strict base-Left domination for arbitrary subordinate.** For any numeric pre-game `G`, any
pre-game `K`, and any Left move `i` of `G`, `G.moveLeft i < G.ordinalSum K`. -/
theorem moveLeft_lt_ordinalSum_base (G : PGame.{u}) [IsNumeric G] (K : PGame.{u})
    (i : G.LeftMoves) : G.moveLeft i < G.ordinalSum K := by
  refine lt_iff_le_and_lf.mpr ⟨le_of_forall_lf (fun i' ↦ ?_) ?_, ?_⟩
  · have hlt : (G.moveLeft i).moveLeft i' < G.moveLeft i := IsNumeric.moveLeft_lt (G.moveLeft i) i'
    exact lf_of_le_moveLeft (y := G.ordinalSum K) (i := toLeftMovesOrdinalSum.symm (Sum.inl i))
      (by rw [ordinalSum_moveLeft_inl]; exact hlt.le)
  · refine forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ?_, fun l ↦ ?_⟩
    · rw [ordinalSum_moveRight_inl]
      exact IsNumeric.lf_iff_lt.mpr (IsNumeric.moveLeft_lt_moveRight G i j)
    · rw [ordinalSum_moveRight_inr]
      exact lf_of_le_moveLeft (y := G.ordinalSum (K.moveRight l))
        (i := toLeftMovesOrdinalSum.symm (Sum.inl i)) (by rw [ordinalSum_moveLeft_inl])
  · exact lf_of_le_moveLeft (y := G.ordinalSum K) (i := toLeftMovesOrdinalSum.symm (Sum.inl i))
      (by rw [ordinalSum_moveLeft_inl])

/-- **Strict option domination in ordinal sums (Left).** When `G` is numeric, every Left option
`G.moveLeft i` is strictly dominated in `G.ordinalSum H` by every ordinal-sum move
`G.ordinalSum (H.moveLeft k)`. -/
theorem moveLeft_lt_ordinalSum (G : PGame.{u}) [IsNumeric G] (H : PGame.{u})
    (i : G.LeftMoves) (k : H.LeftMoves) : G.moveLeft i < G.ordinalSum (H.moveLeft k) :=
  moveLeft_lt_ordinalSum_base G (H.moveLeft k) i

/-- **Strict base-Right domination for arbitrary subordinate.** For any numeric pre-game `G`, any
pre-game `K`, and any Right move `j` of `G`, `G.ordinalSum K < G.moveRight j`. -/
theorem ordinalSum_lt_moveRight_base (G : PGame.{u}) [IsNumeric G] (K : PGame.{u})
    (j : G.RightMoves) : G.ordinalSum K < G.moveRight j := by
  have hlt := moveLeft_lt_ordinalSum_base (-G) (-K) (toLeftMovesNeg.symm j)
  rw [moveLeft_neg, ← neg_ordinalSum, neg_lt_neg_iff] at hlt
  exact hlt

/-- **Strict option domination in ordinal sums (Right).** When `G` is numeric, every Right option
`G.moveRight j` strictly dominates every ordinal-sum move `G.ordinalSum (H.moveRight l)` in
`G.ordinalSum H`. -/
theorem ordinalSum_lt_moveRight (G : PGame.{u}) [IsNumeric G] (H : PGame.{u})
    (j : G.RightMoves) (l : H.RightMoves) : G.ordinalSum (H.moveRight l) < G.moveRight j :=
  ordinalSum_lt_moveRight_base G (H.moveRight l) j

/-- **Unit subordinate reduction (`+1`).** If `G` is numeric, then
`(G.ordinalSum 1).EquivModDom {G | Gᴿ}`. -/
theorem ordinalSum_one_equivModDom (G : PGame.{u}) [IsNumeric G] :
    (G.ordinalSum 1).EquivModDom (mk PUnit G.RightMoves (fun _ ↦ G) G.moveRight) := by
  rw [equivModDom_iff]
  simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
  refine ⟨forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ ⟨PUnit.unit, ?_⟩, fun _ ↦ ⟨PUnit.unit, ?_⟩⟩,
    fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, ?_⟩),
    forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ⟨j, ?_⟩, fun j' ↦ j'.elim⟩,
    fun j ↦ exists_rightMoves_ordinalSum.mpr (Or.inl ⟨j, ?_⟩)⟩
  · rw [ordinalSum_moveLeft_inl]; exact (IsNumeric.moveLeft_lt G i).le
  · rw [ordinalSum_moveLeft_inr, one_moveLeft]; exact (ordinalSum_zero_equiv G).le
  · rw [ordinalSum_moveLeft_inr, one_moveLeft]; exact (ordinalSum_zero_equiv G).ge
  · rw [ordinalSum_moveRight_inl]
  · rw [ordinalSum_moveRight_inl]

/-- **Unit subordinate reduction (`-1`).** If `G` is numeric, then
`(G.ordinalSum (-1)).EquivModDom {Gᴸ | G}`. -/
theorem ordinalSum_neg_one_equivModDom (G : PGame.{u}) [IsNumeric G] :
    (G.ordinalSum (-1)).EquivModDom (mk G.LeftMoves PUnit G.moveLeft (fun _ ↦ G)) := by
  rw [equivModDom_iff]
  simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
  refine ⟨forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ ⟨i, ?_⟩, fun i' ↦ (toLeftMovesNeg i').elim⟩,
    fun i ↦ exists_leftMoves_ordinalSum.mpr (Or.inl ⟨i, ?_⟩),
    forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ⟨PUnit.unit, ?_⟩, fun _ ↦ ⟨PUnit.unit, ?_⟩⟩,
    fun _ ↦ exists_rightMoves_ordinalSum.mpr
      (Or.inr ⟨toRightMovesNeg.symm (default : (1 : PGame.{u}).LeftMoves), ?_⟩)⟩
  · rw [ordinalSum_moveLeft_inl]
  · rw [ordinalSum_moveLeft_inl]
  · rw [ordinalSum_moveRight_inl]; exact (IsNumeric.lt_moveRight G j).le
  · rw [ordinalSum_moveRight_inr, moveRight_neg', one_moveLeft, PGame.neg_zero]
    exact (ordinalSum_zero_equiv G).ge
  · rw [ordinalSum_moveRight_inr, moveRight_neg, one_moveLeft, PGame.neg_zero]
    exact (ordinalSum_zero_equiv G).le

/-- **Cut reduction for short games with numeric options.** Any short pre-game `G` in which both
players have at least one move and all immediate options are numeric is equivalent modulo
domination to `{dyadicToPGame a | dyadicToPGame b}` for some `a b : Dyadic`. -/
theorem equivModDom_cut_of_numeric_options (G : PGame.{u}) [IsShort G]
    [Nonempty G.LeftMoves] [Nonempty G.RightMoves]
    (hL : ∀ i, IsNumeric (G.moveLeft i)) (hR : ∀ j, IsNumeric (G.moveRight j)) :
    ∃ a b : Dyadic, G.EquivModDom
      (mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame b)) := by
  have _ : Fintype G.LeftMoves := Fintype.ofFinite G.LeftMoves
  have _ : Fintype G.RightMoves := Fintype.ofFinite G.RightMoves
  have hExL : ∀ i : G.LeftMoves, ∃ d : Dyadic, (G.moveLeft i).Equiv (dyadicToPGame d) :=
    fun i ↦ by have _ := IsShort.moveLeft G i; have _ := hL i; exact
      (exists_dyadic_equiv_of_isShort_isNumeric (G.moveLeft i)).exists
  have hExR : ∀ j : G.RightMoves, ∃ d : Dyadic, (G.moveRight j).Equiv (dyadicToPGame d) :=
    fun j ↦ by have _ := IsShort.moveRight G j; have _ := hR j; exact
      (exists_dyadic_equiv_of_isShort_isNumeric (G.moveRight j)).exists
  choose fL hfL using hExL; choose fR hfR using hExR
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ fL Finset.univ_nonempty
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ fR Finset.univ_nonempty
  refine ⟨fL i₀, fR j₀, ?_⟩
  rw [equivModDom_iff]
  simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
  refine ⟨fun i ↦ ⟨PUnit.unit, (hfL i).le.trans (dyadicToPGame_le_iff.mpr
      (hi₀ i (Finset.mem_univ i)))⟩,
    fun _ ↦ ⟨i₀, (hfL i₀).ge⟩,
    fun j ↦ ⟨PUnit.unit, (dyadicToPGame_le_iff.mpr (hj₀ j (Finset.mem_univ j))).trans (hfR j).ge⟩,
    fun _ ↦ ⟨j₀, (hfR j₀).le⟩⟩

/-- **Cut reduction for short numeric games.** If `G` is short, numeric, and both players have
nonempty move sets, then `G` is equivalent modulo domination to a cut `{a | b}` with `a < b`. -/
theorem equivModDom_cut_of_numeric (G : PGame.{u}) [IsShort G] [IsNumeric G]
    [Nonempty G.LeftMoves] [Nonempty G.RightMoves] :
    ∃ a b : Dyadic, a < b ∧ G.EquivModDom
      (mk PUnit PUnit (fun _ ↦ dyadicToPGame a) (fun _ ↦ dyadicToPGame b)) := by
  obtain ⟨a, b, hmod⟩ := equivModDom_cut_of_numeric_options G
    (fun i ↦ IsNumeric.moveLeft G i) (fun j ↦ IsNumeric.moveRight G j)
  refine ⟨a, b, ?_, hmod⟩
  rw [equivModDom_iff] at hmod
  simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk] at hmod
  obtain ⟨i, hi⟩ := hmod.2.1 PUnit.unit
  obtain ⟨j, hj⟩ := hmod.2.2.2 PUnit.unit
  rw [← dyadicToPGame_lt_iff.{u}]
  exact hi.trans_lt ((IsNumeric.moveLeft_lt_moveRight G i j).trans_le hj)

/-! ### Section 2.3: Balls and Balanced Games -/

/-- A two-option interval pre-game `{x | y}` with unique Left option `x` and unique Right
option `y`. -/
def ball (x y : PGame.{u}) : PGame.{u} := mk PUnit PUnit (fun _ ↦ x) (fun _ ↦ y)

/-- Definitional unfolding of `ball`. -/
theorem ball_def (x y : PGame.{u}) : ball x y = mk PUnit PUnit (fun _ ↦ x) (fun _ ↦ y) := rfl

@[simp, grind =] theorem leftMoves_ball (x y : PGame.{u}) : (ball x y).LeftMoves = PUnit := rfl
@[simp, grind =] theorem rightMoves_ball (x y : PGame.{u}) : (ball x y).RightMoves = PUnit := rfl

instance instUniqueLeftMovesBall (x y : PGame.{u}) : Unique (ball x y).LeftMoves :=
  inferInstanceAs (Unique PUnit)
instance instUniqueRightMovesBall (x y : PGame.{u}) : Unique (ball x y).RightMoves :=
  inferInstanceAs (Unique PUnit)

@[simp, grind =] theorem ball_moveLeft (x y : PGame.{u}) (i : (ball x y).LeftMoves) :
    (ball x y).moveLeft i = x := rfl
@[simp, grind =] theorem ball_moveRight (x y : PGame.{u}) (j : (ball x y).RightMoves) :
    (ball x y).moveRight j = y := rfl

instance ball_isShort (x y : PGame.{u}) [IsShort x] [IsShort y] : IsShort (ball x y) :=
  isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

@[simp, grind =] theorem ball_isShort_iff {x y : PGame.{u}} :
    IsShort (ball x y) ↔ IsShort x ∧ IsShort y := by
  rw [ball_def, isShort_mk_iff]
  exact ⟨fun ⟨_, _, hL, hR⟩ ↦ ⟨hL PUnit.unit, hR PUnit.unit⟩,
    fun ⟨hx, hy⟩ ↦ ⟨inferInstance, inferInstance, fun _ ↦ hx, fun _ ↦ hy⟩⟩

@[simp, grind =] theorem ball_isNumeric_iff {x y : PGame.{u}} :
    IsNumeric (ball x y) ↔ x < y ∧ IsNumeric x ∧ IsNumeric y := by
  rw [ball_def, isNumeric_mk_iff]
  exact ⟨fun ⟨hLR, hL, hR⟩ ↦ ⟨hLR PUnit.unit PUnit.unit, hL PUnit.unit, hR PUnit.unit⟩,
    fun ⟨hlt, hx, hy⟩ ↦ ⟨fun _ _ ↦ hlt, fun _ ↦ hx, fun _ ↦ hy⟩⟩

@[simp, grind =] theorem ball_neg (x y : PGame.{u}) : -(ball x y) = ball (-y) (-x) := rfl

/-- Structural relabelling identifying `-(ball x y)` with `ball (-y) (-x)`. -/
def ball_neg_relabelling (x y : PGame.{u}) : Relabelling (-(ball x y)) (ball (-y) (-x)) :=
  Relabelling.refl _

/-- Conway equivalence identifying `-(ball x y)` with `ball (-y) (-x)`. -/
theorem ball_neg_equiv (x y : PGame.{u}) : (-(ball x y)).Equiv (ball (-y) (-x)) :=
  PGame.Equiv.refl _

/-- Two two-option balls are equivalent modulo domination iff their Left and Right options are
Conway-equivalent. -/
theorem ball_equivModDom_iff {x y x' y' : PGame.{u}} :
    (ball x y).EquivModDom (ball x' y') ↔ x.Equiv x' ∧ y.Equiv y' := by
  rw [equivModDom_iff]; constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨_, hxx'⟩ := h1 PUnit.unit; obtain ⟨_, hx'x⟩ := h2 PUnit.unit
    obtain ⟨_, hy'y⟩ := h3 PUnit.unit; obtain ⟨_, hyy'⟩ := h4 PUnit.unit
    exact ⟨⟨hxx', hx'x⟩, ⟨hyy', hy'y⟩⟩
  · rintro ⟨hx, hy⟩
    exact ⟨fun _ ↦ ⟨PUnit.unit, hx.le⟩, fun _ ↦ ⟨PUnit.unit, hx.ge⟩,
      fun _ ↦ ⟨PUnit.unit, hy.ge⟩, fun _ ↦ ⟨PUnit.unit, hy.le⟩⟩

/-- Congruence of `ball` with respect to `Equiv` in both options up to `EquivModDom`. -/
theorem ball_congr_equivModDom {x y x' y' : PGame.{u}} (hx : x.Equiv x') (hy : y.Equiv y') :
    (ball x y).EquivModDom (ball x' y') := ball_equivModDom_iff.mpr ⟨hx, hy⟩

/-- The canonical dyadic ball `B(m, Δ) = {m + Δ | m - Δ}` with canonical dyadic options. -/
def dyadicBall (m Δ : Dyadic) : PGame.{u} :=
  ball (dyadicToPGame (m + Δ)) (dyadicToPGame (m - Δ))

/-- Definitional unfolding of `dyadicBall`. -/
theorem dyadicBall_def (m Δ : Dyadic) :
    dyadicBall m Δ = ball (dyadicToPGame (m + Δ)) (dyadicToPGame (m - Δ)) := rfl

@[simp, grind =]
theorem dyadicBall_moveLeft (m Δ : Dyadic) (i : (dyadicBall m Δ : PGame.{u}).LeftMoves) :
    (dyadicBall m Δ : PGame.{u}).moveLeft i = dyadicToPGame (m + Δ) := rfl

@[simp, grind =]
theorem dyadicBall_moveRight (m Δ : Dyadic) (j : (dyadicBall m Δ : PGame.{u}).RightMoves) :
    (dyadicBall m Δ : PGame.{u}).moveRight j = dyadicToPGame (m - Δ) := rfl

instance dyadicBall_isShort (m Δ : Dyadic) : IsShort (dyadicBall m Δ : PGame.{u}) := by
  rw [dyadicBall_def]; infer_instance

@[simp, grind =]
theorem dyadicBall_isNumeric_iff {m Δ : Dyadic} :
    IsNumeric (dyadicBall m Δ : PGame.{u}) ↔ Δ < 0 := by
  rw [dyadicBall_def, ball_isNumeric_iff]
  refine ⟨fun ⟨hlt, _, _⟩ ↦ ?_, fun hΔ ↦ ⟨?_, inferInstance, inferInstance⟩⟩
  · rw [dyadicToPGame_lt_iff, ← Dyadic.toRat_lt_toRat_iff,
      Dyadic.toRat_add, Dyadic.toRat_sub] at hlt
    rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero]; linarith
  · rw [dyadicToPGame_lt_iff, ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add, Dyadic.toRat_sub]
    have hq := Dyadic.toRat_lt_toRat_iff.mpr hΔ; rw [Dyadic.toRat_zero] at hq; linarith

/-- Structural relabelling identifying `-(dyadicBall m Δ)` with `dyadicBall (-m) Δ`. -/
def dyadicBall_neg_relabelling (m Δ : Dyadic) :
    Relabelling (-(dyadicBall m Δ : PGame.{u})) (dyadicBall (-m) Δ) := by
  refine Relabelling.mk (_root_.Equiv.refl PUnit) (_root_.Equiv.refl PUnit)
    (fun _ ↦ ?_) (fun _ ↦ ?_)
  · change Relabelling (-(dyadicToPGame (m - Δ) : PGame.{u})) (dyadicToPGame (-m + Δ))
    rw [show -m + Δ = -(m - Δ) by
      rw [_root_.neg_sub, _root_.sub_eq_add_neg, _root_.add_comm]]
    exact (dyadicToPGameNegRelabelling (m - Δ)).symm
  · change Relabelling (-(dyadicToPGame (m + Δ) : PGame.{u})) (dyadicToPGame (-m - Δ))
    rw [show -m - Δ = -(m + Δ) by rw [_root_.neg_add, _root_.sub_eq_add_neg]]
    exact (dyadicToPGameNegRelabelling (m + Δ)).symm

/-- Conway equivalence identifying `-(dyadicBall m Δ)` with `dyadicBall (-m) Δ`. -/
theorem dyadicBall_neg_equiv (m Δ : Dyadic) :
    (-(dyadicBall m Δ : PGame.{u})).Equiv (dyadicBall (-m) Δ) :=
  (dyadicBall_neg_relabelling m Δ).equiv

@[simp, grind =]
theorem dyadicBall_equivModDom_ball_iff {m Δ a b : Dyadic} :
    (dyadicBall m Δ : PGame.{u}).EquivModDom (ball (dyadicToPGame a) (dyadicToPGame b)) ↔
      m + Δ = a ∧ m - Δ = b := by
  rw [dyadicBall_def, ball_equivModDom_iff, dyadicToPGame_equiv_iff, dyadicToPGame_equiv_iff]

private theorem dyadic_midpoint_coords (a b : Dyadic) :
    let m : Dyadic := (a + b) * Dyadic.ofIntWithPrec 1 1
    let Δ : Dyadic := (a - b) * Dyadic.ofIntWithPrec 1 1
    m + Δ = a ∧ m - Δ = b ∧ m + m = a + b ∧ (a < b → Δ < 0) := by
  intro m Δ
  have hm_rat : m.toRat = (a.toRat + b.toRat) * (1 / 2) := by
    change ((a + b) * Dyadic.ofIntWithPrec 1 1).toRat = _
    rw [Dyadic.toRat_mul, Dyadic.toRat_add, dyadic_half_val]
  have hΔ_rat : Δ.toRat = (a.toRat - b.toRat) * (1 / 2) := by
    change ((a - b) * Dyadic.ofIntWithPrec 1 1).toRat = _
    rw [Dyadic.toRat_mul, Dyadic.toRat_sub, dyadic_half_val]
  refine ⟨?_, ?_, ?_, fun hab ↦ ?_⟩
  · rw [← Dyadic.toRat_inj, Dyadic.toRat_add, hm_rat, hΔ_rat]; linarith
  · rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, hm_rat, hΔ_rat]; linarith
  · rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_add, hm_rat]; linarith
  · rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, hΔ_rat]
    linarith [Dyadic.toRat_lt_toRat_iff.mpr hab]

/-- Every short numeric game with nonempty Left and Right move sets is equivalent modulo
domination to a numeric `dyadicBall m Δ` with `Δ < 0`. -/
theorem equivModDom_dyadicBall_of_numeric (G : PGame.{u}) [IsShort G] [IsNumeric G]
    [Nonempty G.LeftMoves] [Nonempty G.RightMoves] :
    ∃ m Δ : Dyadic, Δ < 0 ∧ G.EquivModDom (dyadicBall m Δ) := by
  obtain ⟨a, b, hab, hmod⟩ := equivModDom_cut_of_numeric G
  let m : Dyadic := (a + b) * Dyadic.ofIntWithPrec 1 1
  let Δ : Dyadic := (a - b) * Dyadic.ofIntWithPrec 1 1
  obtain ⟨hplus, hminus, _, hΔ⟩ := dyadic_midpoint_coords a b
  exact ⟨m, Δ, hΔ hab, by simpa only [m, Δ, dyadicBall_def, ball_def, hplus, hminus] using hmod⟩

/-- The canonical form of a non-integer dyadic `n / 2^(p + 1)` (`n` odd) equals
`dyadicBall (n / 2^(p + 1)) (-1 / 2^(p + 1))` literally as pre-game trees. -/
theorem canonical_dyadic_eq_dyadicBall (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}) =
      dyadicBall (Dyadic.ofOdd n (p + 1 : ℕ) hn) (-Dyadic.ofIntWithPrec 1 ((p + 1 : ℕ) : ℤ)) := by
  have hsub : Dyadic.ofOdd n (p + 1 : ℕ) hn + (-Dyadic.ofIntWithPrec 1 ((p + 1 : ℕ) : ℤ)) =
      Dyadic.ofIntWithPrec ((n - 1) / 2) p := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_neg,
      dyadic_ofIntWithPrec_div_two_sub n p hn, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Int.cast_one, one_mul]; linarith
  have hadd : Dyadic.ofOdd n (p + 1 : ℕ) hn - (-Dyadic.ofIntWithPrec 1 ((p + 1 : ℕ) : ℤ)) =
      Dyadic.ofIntWithPrec ((n + 1) / 2) p := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, Dyadic.toRat_neg,
      dyadic_ofIntWithPrec_div_two_add n p hn, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Int.cast_one, one_mul]; linarith
  rw [dyadicBall_def, hsub, hadd, dyadicToPGame_ofOdd_pos n p hn, ball_def]

/-- A ball `G` centered at `m` is *balanced* (`IsBalancedBall G m`) if `G + G` is
Conway-equivalent to `m + m`. -/
def IsBalancedBall (G m : PGame.{u}) : Prop := (G + G).Equiv (m + m)

/-- Definitional unfolding of `IsBalancedBall`. -/
theorem isBalancedBall_def (G m : PGame.{u}) : IsBalancedBall G m = (G + G).Equiv (m + m) := rfl

/-- Logical equivalence unfolding `IsBalancedBall`. -/
theorem isBalancedBall_iff {G m : PGame.{u}} : IsBalancedBall G m ↔ (G + G).Equiv (m + m) := Iff.rfl

/-- A pre-game `G` is *balanced* (`IsBalancedGame G`) if it is equivalent modulo domination to a
balanced canonical dyadic ball `ball (dyadicToPGame a) (dyadicToPGame b)` satisfying
`ball a b + ball a b ≈ a + b`. -/
def IsBalancedGame (G : PGame.{u}) : Prop :=
  ∃ a b : Dyadic, G.EquivModDom (ball.{u} (dyadicToPGame a) (dyadicToPGame b)) ∧
    (ball.{u} (dyadicToPGame a) (dyadicToPGame b) +
      ball.{u} (dyadicToPGame a) (dyadicToPGame b)).Equiv
        (dyadicToPGame.{u} a + dyadicToPGame.{u} b)

/-- Definitional unfolding of `IsBalancedGame`. -/
theorem isBalancedGame_def (G : PGame.{u}) :
    IsBalancedGame G =
      (∃ a b : Dyadic, G.EquivModDom (ball.{u} (dyadicToPGame a) (dyadicToPGame b)) ∧
        (ball.{u} (dyadicToPGame a) (dyadicToPGame b) +
          ball.{u} (dyadicToPGame a) (dyadicToPGame b)).Equiv
            (dyadicToPGame.{u} a + dyadicToPGame.{u} b)) := rfl

/-- Midpoint characterization of `IsBalancedGame`: `G` is balanced if and only if `G` is
equivalent modulo domination to a balanced `dyadicBall m Δ`. -/
theorem isBalancedGame_iff_dyadicBall {G : PGame.{u}} :
    IsBalancedGame G ↔
      ∃ m Δ : Dyadic, G.EquivModDom (dyadicBall.{u} m Δ) ∧
        IsBalancedBall (dyadicBall.{u} m Δ) (dyadicToPGame.{u} m) := by
  constructor
  · rintro ⟨a, b, hmod, hbal⟩
    let m : Dyadic := (a + b) * Dyadic.ofIntWithPrec 1 1
    let Δ : Dyadic := (a - b) * Dyadic.ofIntWithPrec 1 1
    obtain ⟨hm_plus, hm_minus, hmm, _⟩ := dyadic_midpoint_coords a b
    refine ⟨m, Δ, by simpa only [m, Δ, dyadicBall_def, hm_plus, hm_minus] using hmod, ?_⟩
    rw [isBalancedBall_iff, dyadicBall_def]
    dsimp only [m, Δ]; rw [hm_plus, hm_minus]
    have h1 : (dyadicToPGame.{u} a + dyadicToPGame.{u} b).Equiv (dyadicToPGame.{u} (a + b)) :=
      (dyadicToPGame_add_equiv.{u} a b).symm
    have h2 : (dyadicToPGame.{u} _).Equiv _ := dyadicToPGame_add_equiv.{u} m m
    dsimp only [m] at h2; rw [hmm] at h2; exact hbal.trans (h1.trans h2)
  · rintro ⟨m, Δ, hmod, hbal⟩
    refine ⟨m + Δ, m - Δ, hmod, ?_⟩
    have hmm : (m + Δ) + (m - Δ) = m + m := by
      rw [← Dyadic.toRat_inj]; simp only [Dyadic.toRat_add, Dyadic.toRat_sub]; linarith
    have h1 : (dyadicToPGame.{u} m + dyadicToPGame.{u} m).Equiv (dyadicToPGame.{u} (m + m)) :=
      (dyadicToPGame_add_equiv.{u} m m).symm
    have h2 : (dyadicToPGame.{u} ((m + Δ) + (m - Δ))).Equiv
        (dyadicToPGame.{u} (m + Δ) + dyadicToPGame.{u} (m - Δ)) :=
      dyadicToPGame_add_equiv.{u} (m + Δ) (m - Δ)
    rw [hmm] at h2; rw [← dyadicBall_def]; exact hbal.trans (h1.trans h2)

/-- Balancedness is invariant under equivalence modulo domination. -/
theorem isBalancedGame_congr_equivModDom {G H : PGame.{u}} (h : G.EquivModDom H) :
    IsBalancedGame G ↔ IsBalancedGame H :=
  ⟨fun ⟨a, b, hmod, hbal⟩ ↦ ⟨a, b, h.symm.trans hmod, hbal⟩,
   fun ⟨a, b, hmod, hbal⟩ ↦ ⟨a, b, h.trans hmod, hbal⟩⟩

/-- Balancedness is invariant under negation. -/
@[simp, grind =]
theorem isBalancedGame_neg_iff {G : PGame.{u}} : IsBalancedGame (-G) ↔ IsBalancedGame G := by
  suffices ∀ H : PGame.{u}, IsBalancedGame H → IsBalancedGame (-H) from
    ⟨fun h ↦ by simpa only [neg_neg] using this (-G) h, this G⟩
  rintro H ⟨a, b, hmod, hbal⟩
  refine ⟨-b, -a, ?_, ?_⟩
  · refine hmod.neg.trans ?_; rw [ball_neg]
    exact ball_congr_equivModDom (dyadicToPGame_neg_equiv b).symm (dyadicToPGame_neg_equiv a).symm
  · have hcongr : (ball.{u} (dyadicToPGame (-b)) (dyadicToPGame (-a))).Equiv
        (-(ball.{u} (dyadicToPGame a) (dyadicToPGame b))) := by
      rw [ball_neg]
      exact (ball_congr_equivModDom (dyadicToPGame_neg_equiv.{u} b)
        (dyadicToPGame_neg_equiv.{u} a)).equiv
    have hneg_add : (-(ball.{u} (dyadicToPGame a) (dyadicToPGame b)) +
        -(ball.{u} (dyadicToPGame a) (dyadicToPGame b))).Equiv
        (-(dyadicToPGame.{u} a + dyadicToPGame.{u} b)) := by rw [← PGame.neg_add]; exact hbal.neg
    have hneg_rhs : (-(dyadicToPGame.{u} a + dyadicToPGame.{u} b)).Equiv
        (dyadicToPGame.{u} (-b) + dyadicToPGame.{u} (-a)) := by
      rw [PGame.neg_add]; exact (add_comm_equiv _ _).trans
        ((dyadicToPGame_neg_equiv.{u} b).symm.add_congr (dyadicToPGame_neg_equiv.{u} a).symm)
    exact ((hcongr.add_congr hcongr).trans hneg_add).trans hneg_rhs

/-- A `dyadicBall m Δ` is balanced iff `(dyadicBall m Δ + dyadicBall m Δ) ≈ (m + m)`. -/
theorem isBalanced_dyadicBall_iff {m Δ : Dyadic} :
    IsBalancedGame (dyadicBall m Δ : PGame.{u}) ↔
      (dyadicBall m Δ + dyadicBall m Δ : PGame.{u}).Equiv (dyadicToPGame m + dyadicToPGame m) := by
  constructor
  · intro h; obtain ⟨m', Δ', hmod, hbal⟩ := isBalancedGame_iff_dyadicBall.mp h
    rw [dyadicBall_def m' Δ', dyadicBall_equivModDom_ball_iff] at hmod
    have h1 := congrArg Dyadic.toRat hmod.1; have h2 := congrArg Dyadic.toRat hmod.2
    rw [Dyadic.toRat_add, Dyadic.toRat_add] at h1; rw [Dyadic.toRat_sub, Dyadic.toRat_sub] at h2
    have hm_eq : m = m' := by rw [← Dyadic.toRat_inj]; linarith
    have hΔ_eq : Δ = Δ' := by rw [← Dyadic.toRat_inj]; linarith
    subst hm_eq hΔ_eq; exact hbal
  · intro hbal; exact isBalancedGame_iff_dyadicBall.mpr ⟨m, Δ, EquivModDom.refl _, hbal⟩

/-- **Balanced midpoint theorem (`BalcendImpliesEQ`).** If `G` and `m` are numeric and
`(G + G).Equiv (m + m)`, then `G.Equiv m`. -/
theorem equiv_midpoint_of_balanced {G m : PGame.{u}} [IsNumeric G] [IsNumeric m]
    (hbal : (G + G).Equiv (m + m)) : G.Equiv m := by
  let s : Surreal.{u} := Surreal.mk G; let t : Surreal.{u} := Surreal.mk m
  have hst : s + s = t + t := by
    rw [← Surreal.mk_add, ← Surreal.mk_add, Surreal.mk_eq_mk]; exact hbal
  have heq : s = t := by
    rcases lt_trichotomy s t with hlt | heq | hgt
    · exact False.elim ((add_lt_add hlt hlt).ne hst)
    · exact heq
    · exact False.elim ((add_lt_add hgt hgt).ne' hst)
  exact Surreal.mk_eq_mk.mp heq

/-- If `Δ < 0` and `dyadicBall m Δ` is balanced, then `(dyadicBall m Δ).Equiv (dyadicToPGame m)`.
-/
theorem dyadicBall_equiv_of_balanced {m Δ : Dyadic} (hΔ : Δ < 0)
    (hbal : IsBalancedGame (dyadicBall m Δ : PGame.{u})) :
    (dyadicBall m Δ : PGame.{u}).Equiv (dyadicToPGame m) := by
  have _ : IsNumeric (dyadicBall m Δ : PGame.{u}) := dyadicBall_isNumeric_iff.mpr hΔ
  exact equiv_midpoint_of_balanced (isBalanced_dyadicBall_iff.mp hbal)

/-- For a numeric dyadic ball (`Δ < 0`), balancedness is equivalent to having value `m`. -/
theorem isBalanced_dyadicBall_iff_equiv {m Δ : Dyadic} (hΔ : Δ < 0) :
    IsBalancedGame (dyadicBall m Δ : PGame.{u}) ↔
      (dyadicBall m Δ : PGame.{u}).Equiv (dyadicToPGame m) :=
  ⟨dyadicBall_equiv_of_balanced hΔ, fun heq ↦ isBalanced_dyadicBall_iff.mpr (heq.add_congr heq)⟩

/-! #### Benchmarks from Tables 1 and 2 -/

private theorem not_isNumeric_dyadic_add_star (d : Dyadic) :
    ¬ IsNumeric (dyadicToPGame d + PGame.star : PGame.{u}) := by
  intro h
  have hlt := @IsNumeric.moveLeft_lt_moveRight _ h
    (toLeftMovesAdd.symm (Sum.inr (default : (PGame.star : PGame.{u}).LeftMoves)))
    (toRightMovesAdd.symm (Sum.inr (default : (PGame.star : PGame.{u}).RightMoves)))
  rw [add_moveLeft_inr, add_moveRight_inr, star_moveLeft, star_moveRight] at hlt
  exact lt_irrefl _ hlt

private theorem dyadicToPGame_two_moveLeft
    (i : (dyadicToPGame (2 : Dyadic) : PGame.{u}).LeftMoves) :
    (dyadicToPGame (2 : Dyadic) : PGame.{u}).moveLeft i = 1 := by
  have h2 : (dyadicToPGame (2 : Dyadic) : PGame.{u}) = natToPGame 2 := by
    change (dyadicToPGame ((2 : ℤ) : Dyadic) : PGame.{u}) = _; rw [dyadicToPGame_intCast]; rfl
  have h2mk := h2.trans (natToPGame_succ 1)
  rw [moveLeft_of_eq_mk h2mk (congrArg LeftMoves h2mk) i, natToPGame_one]

private theorem dyadicToPGame_two_rightEmpty :
    IsEmpty (dyadicToPGame (2 : Dyadic) : PGame.{u}).RightMoves := by
  have h2 : (dyadicToPGame (2 : Dyadic) : PGame.{u}) = natToPGame 2 := by
    change (dyadicToPGame ((2 : ℤ) : Dyadic) : PGame.{u}) = _; rw [dyadicToPGame_intCast]; rfl
  rw [h2]; infer_instance

private theorem dyadicBall_two_neg_one_eq :
    (dyadicBall 2 (-1) : PGame.{u}) = ball (dyadicToPGame 1) (dyadicToPGame 3) := by
  have h21 : (2 : Dyadic) + (-1) = 1 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_neg, dyadic_toRat_ofNat,
      dyadic_toRat_one]; norm_num
  have h23 : (2 : Dyadic) - (-1) = 3 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, Dyadic.toRat_neg, dyadic_toRat_ofNat,
      dyadic_toRat_one, dyadic_toRat_ofNat]; norm_num
  rw [dyadicBall_def, h21, h23]

private theorem dyadic_neg_one_lt_zero : (-1 : Dyadic) < 0 := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg, dyadic_toRat_one, Dyadic.toRat_zero]; norm_num

private theorem dyadic_birthday_two :
    (dyadicToPGame (2 : Dyadic) : PGame.{u}).birthday = 2 := by
  change (dyadicToPGame ((2 : ℤ) : Dyadic) : PGame.{u}).birthday = 2
  rw [dyadicToPGame_intCast, birthday_intToPGame]; norm_num

/-- Table 1, row 1: `{1 | 3*}` has value `2` and is not numeric as a pre-game tree. -/
theorem table1_row1 :
    let g : PGame.{u} := ball 1 (dyadicToPGame 3 + PGame.star)
    g.Equiv (dyadicToPGame 2) ∧ ¬ IsNumeric g := by
  have _ := dyadicToPGame_two_rightEmpty.{u}
  refine ⟨equiv_iff_le_and_ge.mpr ⟨le_of_forall_lf (fun _ ↦ ?_) isEmptyElim,
    le_of_forall_lf (fun i ↦ ?_) (fun _ ↦ ?_)⟩, ?_⟩
  · rw [ball_moveLeft, ← dyadicToPGame_one]
    exact IsNumeric.lf_iff_lt.mpr (dyadicToPGame_lt_iff.mpr (by
      rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_one, dyadic_toRat_ofNat]; norm_num))
  · rw [dyadicToPGame_two_moveLeft]
    exact lf_of_le_moveLeft (y := ball 1 (dyadicToPGame 3 + PGame.star))
      (i := (default : (ball (1 : PGame.{u}) (dyadicToPGame 3 + PGame.star)).LeftMoves))
      (by rw [ball_moveLeft])
  · rw [ball_moveRight]
    refine lf_of_le_moveLeft (y := dyadicToPGame 3 + PGame.star)
      (i := toLeftMovesAdd.symm (Sum.inr (default : (PGame.star : PGame.{u}).LeftMoves))) ?_
    rw [add_moveLeft_inr, star_moveLeft]
    have h23 : (dyadicToPGame 2 : PGame.{u}) ≤ dyadicToPGame 3 := dyadicToPGame_le_iff.mpr (by
      rw [← Dyadic.toRat_le_toRat_iff, dyadic_toRat_ofNat, dyadic_toRat_ofNat]; norm_num)
    exact h23.trans (add_zero_equiv _).symm.le
  · intro hg; have _ := @IsNumeric.moveRight _ hg (default : (ball (1 : PGame.{u}) _).RightMoves)
    exact not_isNumeric_dyadic_add_star 3 (by simpa only [ball_moveRight] using ‹_›)

/-- Table 1, row 2: `{1 | 3, 4}` is numeric and reduces modulo domination to
`{1 | 3} = dyadicBall 2 (-1)` of value `2`. -/
theorem table1_row2 :
    let g : PGame.{u} := mk PUnit (ULift.{u} Bool) (fun _ ↦ dyadicToPGame 1)
      (fun b ↦ if b.down then dyadicToPGame 3 else dyadicToPGame 4)
    IsNumeric g ∧ g.EquivModDom (dyadicBall 2 (-1)) ∧ g.Equiv (dyadicToPGame 2) := by
  let g : PGame.{u} := mk PUnit (ULift.{u} Bool) (fun _ ↦ dyadicToPGame 1)
    (fun b ↦ if b.down then dyadicToPGame 3 else dyadicToPGame 4)
  have h13 : (1 : Dyadic) < 3 := dyadic_one_lt_three
  have h14 : (1 : Dyadic) < 4 := by
    rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_one, dyadic_toRat_ofNat]; norm_num
  have h34 : (3 : Dyadic) ≤ 4 := by
    rw [← Dyadic.toRat_le_toRat_iff, dyadic_toRat_ofNat, dyadic_toRat_ofNat]; norm_num
  have hnum : IsNumeric g := isNumeric_mk_iff.mpr
    ⟨fun _ b ↦ by by_cases hb : b.down <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] <;>
        exact dyadicToPGame_lt_iff.mpr (by assumption),
     fun _ ↦ inferInstance,
     fun b ↦ by by_cases hb : b.down <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] <;>
       infer_instance⟩
  have hmod : g.EquivModDom (dyadicBall 2 (-1)) := by
    rw [dyadicBall_two_neg_one_eq, ball_def, equivModDom_iff]
    simp only [g, leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
    refine ⟨fun _ ↦ ⟨PUnit.unit, le_rfl⟩, fun _ ↦ ⟨PUnit.unit, le_rfl⟩,
      fun b ↦ ⟨PUnit.unit, ?_⟩, fun _ ↦ ⟨ULift.up true, by simp⟩⟩
    rcases b with ⟨_ | _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact dyadicToPGame_le_iff.mpr h34
    · simp only [↓reduceIte, le_rfl]
  refine ⟨hnum, hmod, hmod.equiv.trans (dyadicBall_equiv_of_balanced dyadic_neg_one_lt_zero
    (isBalanced_dyadicBall_iff.mpr ?_))⟩
  rw [dyadicBall_two_neg_one_eq]
  have heq2 : (ball (dyadicToPGame 1) (dyadicToPGame 3) : PGame.{u}).Equiv (dyadicToPGame 2) :=
    simplicity_dyadic_cut (a := 1) (b := 3) (d := 2)
      (by rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_one, dyadic_toRat_ofNat]; norm_num)
      (by rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_ofNat, dyadic_toRat_ofNat]; norm_num)
      fun _ hd1 _ ↦ by rw [dyadic_birthday_two]; exact dyadic_birthday_ge_two_of_gt_one hd1
  exact heq2.add_congr heq2

/-- Table 1, row 3: `{1 | 5} = dyadicBall 3 (-2)` has value `2` and is not balanced. -/
theorem table1_row3 :
    (dyadicBall 3 (-2) : PGame.{u}) = ball (dyadicToPGame 1) (dyadicToPGame 5) ∧
      (dyadicBall 3 (-2) : PGame.{u}).Equiv (dyadicToPGame 2) ∧
      ¬ IsBalancedGame (dyadicBall 3 (-2) : PGame.{u}) := by
  have hL : (3 : Dyadic) + (-2) = 1 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_neg, dyadic_toRat_one,
      dyadic_toRat_ofNat, dyadic_toRat_ofNat]; norm_num
  have hR : (3 : Dyadic) - (-2) = 5 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, Dyadic.toRat_neg, dyadic_toRat_ofNat,
      dyadic_toRat_ofNat, dyadic_toRat_ofNat]; norm_num
  have hball : (dyadicBall 3 (-2) : PGame.{u}) = ball (dyadicToPGame 1) (dyadicToPGame 5) := by
    rw [dyadicBall_def, hL, hR]
  have hm2 : (-2 : Dyadic) < 0 := by
    rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg, dyadic_toRat_ofNat, Dyadic.toRat_zero]
    norm_num
  have h2_eq : (dyadicBall 3 (-2) : PGame.{u}).Equiv (dyadicToPGame 2) := by
    rw [hball]
    exact simplicity_dyadic_cut (a := 1) (b := 5) (d := 2)
      (by rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_one, dyadic_toRat_ofNat]; norm_num)
      (by rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_ofNat, dyadic_toRat_ofNat]; norm_num)
      fun _ hd1 _ ↦ by rw [dyadic_birthday_two]; exact dyadic_birthday_ge_two_of_gt_one hd1
  refine ⟨hball, h2_eq, fun hbal ↦ ?_⟩
  have h23 : (2 : Dyadic) = 3 :=
    dyadicToPGame_equiv_iff.mp (h2_eq.symm.trans (dyadicBall_equiv_of_balanced hm2 hbal))
  have h23q := congrArg Dyadic.toRat h23
  rw [dyadic_toRat_ofNat, dyadic_toRat_ofNat] at h23q; norm_num at h23q

/-- Table 1, rows 4 and 5: `dyadicBall 2 (-1) = {1 | 3}` is a balanced ball of value `2`, and
`dyadicToPGame 2` is its canonical form. -/
theorem table1_row4_row5 :
    (dyadicBall 2 (-1) : PGame.{u}) = ball (dyadicToPGame 1) (dyadicToPGame 3) ∧
      IsBalancedGame (dyadicBall 2 (-1) : PGame.{u}) ∧
      (dyadicBall 2 (-1) : PGame.{u}).Equiv (dyadicToPGame 2) ∧
      IsCanonical (dyadicToPGame 2 : PGame.{u}) := by
  have heq2 : (dyadicBall 2 (-1) : PGame.{u}).Equiv (dyadicToPGame 2) :=
    table1_row2.{u}.2.1.symm.equiv.trans table1_row2.{u}.2.2
  exact ⟨dyadicBall_two_neg_one_eq,
    (isBalanced_dyadicBall_iff_equiv dyadic_neg_one_lt_zero).mpr heq2,
    heq2, dyadicToPGame_isCanonical 2⟩

/-- Table 2, row 1: `dyadicBall (3/4) (-1/4) = {1/2 | 1}` is balanced with value `3/4`. -/
theorem table2_row1 :
    let m : Dyadic := Dyadic.ofIntWithPrec 3 2
    let Δ : Dyadic := -Dyadic.ofIntWithPrec 1 2
    (dyadicBall m Δ : PGame.{u}) =
      ball (dyadicToPGame (Dyadic.ofIntWithPrec 1 1)) (dyadicToPGame 1) ∧
      IsBalancedGame (dyadicBall m Δ : PGame.{u}) ∧
      (dyadicBall m Δ : PGame.{u}).Equiv (dyadicToPGame m) := by
  let m : Dyadic := Dyadic.ofIntWithPrec 3 2; let Δ : Dyadic := -Dyadic.ofIntWithPrec 1 2
  have hm_eq : m = Dyadic.ofOdd 3 (1 + 1 : ℕ) (by decide) := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofOdd_eq_mul_two_pow]; rfl
  have heq : (dyadicBall m Δ : PGame.{u}).Equiv (dyadicToPGame m) := by
    rw [← show (dyadicToPGame m : PGame.{u}) = dyadicBall m Δ from by
      rw [hm_eq]; exact canonical_dyadic_eq_dyadicBall 3 1 (by decide)]
  have hm_plus : m + Δ = Dyadic.ofIntWithPrec 1 1 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_neg,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; norm_num
  have hm_minus : m - Δ = 1 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, Dyadic.toRat_neg,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      dyadic_toRat_one]; norm_num
  have hΔ_neg : Δ < 0 := by
    rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_zero]; norm_num
  exact ⟨by rw [dyadicBall_def, hm_plus, hm_minus],
    (isBalanced_dyadicBall_iff_equiv hΔ_neg).mpr heq, heq⟩

/-- Table 2, row 2: `dyadicBall 2 (-1) = {1 | 3}` is balanced with value `2`. -/
theorem table2_row2 :
    (dyadicBall 2 (-1) : PGame.{u}) = ball (dyadicToPGame 1) (dyadicToPGame 3) ∧
      IsBalancedGame (dyadicBall 2 (-1) : PGame.{u}) ∧
      (dyadicBall 2 (-1) : PGame.{u}).Equiv (dyadicToPGame 2) :=
  ⟨table1_row4_row5.1, table1_row4_row5.2.1, table1_row4_row5.2.2.1⟩

/-- Table 2, row 3: `dyadicBall 0 (-1) = {-1 | 1}` is balanced with value `0`. -/
theorem table2_row3 :
    (dyadicBall 0 (-1) : PGame.{u}) = ball (dyadicToPGame (-1)) (dyadicToPGame 1) ∧
      IsBalancedGame (dyadicBall 0 (-1) : PGame.{u}) ∧
      (dyadicBall 0 (-1) : PGame.{u}).Equiv 0 := by
  have hball : (dyadicBall 0 (-1) : PGame.{u}) = ball (dyadicToPGame (-1)) (dyadicToPGame 1) := by
    rw [dyadicBall_def, zero_add, zero_sub, neg_neg]
  have heq : (dyadicBall 0 (-1) : PGame.{u}).Equiv 0 := by
    rw [hball]
    have h1 : (dyadicToPGame (-1 : Dyadic) : PGame.{u}) = (-1 : PGame.{u}) := by
      change (dyadicToPGame ((-1 : ℤ) : Dyadic) : PGame.{u}) = -1
      rw [dyadicToPGame_intCast, intToPGame_neg, intToPGame_one]
    rw [h1, dyadicToPGame_one]; exact mk_neg_one_one_equiv_zero
  have heq0 : (dyadicBall 0 (-1) : PGame.{u}).Equiv (dyadicToPGame 0) := by rwa [dyadicToPGame_zero]
  exact ⟨hball, (isBalanced_dyadicBall_iff_equiv dyadic_neg_one_lt_zero).mpr heq0, heq⟩

/-- Table 2, row 4: `dyadicBall 0 1 = {1 | -1}` (`±1`) is a non-numeric balanced ball. -/
theorem table2_row4 :
    (dyadicBall 0 1 : PGame.{u}) = ball 1 (-1) ∧
      IsBalancedGame (dyadicBall 0 1 : PGame.{u}) ∧
      ¬ IsNumeric (dyadicBall 0 1 : PGame.{u}) := by
  have h1 : (dyadicToPGame (-1 : Dyadic) : PGame.{u}) = (-1 : PGame.{u}) := by
    change (dyadicToPGame ((-1 : ℤ) : Dyadic) : PGame.{u}) = -1
    rw [dyadicToPGame_intCast, intToPGame_neg, intToPGame_one]
  have hball : (dyadicBall 0 1 : PGame.{u}) = ball 1 (-1) := by
    rw [dyadicBall_def, zero_add, zero_sub, dyadicToPGame_one, h1]
  have hneg_self : (-(dyadicBall 0 1 : PGame.{u})).Equiv (dyadicBall 0 1) := by
    have h := dyadicBall_neg_equiv.{u} 0 1
    rwa [show -(0 : Dyadic) = 0 from _root_.neg_zero] at h
  have hsum0 : (dyadicBall 0 1 + dyadicBall 0 1 : PGame.{u}).Equiv
      (dyadicToPGame 0 + dyadicToPGame 0) := by
    rw [dyadicToPGame_zero]
    exact (((PGame.Equiv.refl _).add_congr hneg_self.symm).trans
      (add_neg_cancel_equiv (dyadicBall 0 1))).trans (add_zero_equiv 0).symm
  refine ⟨hball, isBalanced_dyadicBall_iff.mpr hsum0, ?_⟩
  rw [dyadicBall_isNumeric_iff]
  intro hlt; have hq := Dyadic.toRat_lt_toRat_iff.mpr hlt
  rw [dyadic_toRat_one, Dyadic.toRat_zero] at hq; norm_num at hq

/-! #### Canonical Radius Bounds and Dyadic-Grid Characterization -/

/-- The canonical radius of a dyadic rational `d`: `-1` when `d` is an integer (`dyadicMeasure d
= 0`), and `-1 / 2^(dyadicMeasure d)` otherwise. -/
def canonicalRadius (d : Dyadic) : Dyadic :=
  if dyadicMeasure d = 0 then -1 else -Dyadic.ofIntWithPrec 1 (dyadicMeasure d)

/-- Definitional unfolding of `canonicalRadius`. -/
theorem canonicalRadius_def (d : Dyadic) :
    canonicalRadius d =
      if dyadicMeasure d = 0 then -1 else -Dyadic.ofIntWithPrec 1 (dyadicMeasure d) := rfl

/-- For every dyadic rational `d`, `canonicalRadius d < 0`. -/
theorem canonicalRadius_lt_zero (d : Dyadic) : canonicalRadius d < 0 := by
  rw [canonicalRadius_def]; split_ifs
  · exact dyadic_neg_one_lt_zero
  · rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_zero, Int.cast_one, one_mul]
    exact neg_lt_zero.mpr (zpow_pos (by norm_num) _)

private theorem dyadic_rat_mul_zpow_of_measure_le (x : Dyadic) (p : ℕ) (hx : dyadicMeasure x ≤ p) :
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
    push_cast; rw [zpow_natCast, mul_assoc]

private theorem dyadic_measure_le_of_rat_mul_zpow {x : Dyadic} {k : ℤ} {p : ℕ}
    (hx : x.toRat = (k : ℚ) * (2 : ℚ) ^ (-(p : ℤ))) : dyadicMeasure x ≤ p := by
  have heq : x = Dyadic.ofIntWithPrec k p := by
    rw [← Dyadic.toRat_inj, hx, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  rw [heq]; exact dyadicMeasure_ofIntWithPrec_le k p

/-- **Canonical-radius lower bound.** If `m ≠ 0`, `Δ < 0`, `dyadicBall m Δ` is balanced, and
`m = a / 2^p` with `p : ℕ` and `a % 2 ≠ 0 ∨ p = 0` (`a` odd or `p = 0`), then `-2^(-p) ≤ Δ < 0`. -/
theorem canonical_radius_of_isBalanced {m Δ : Dyadic} (hm : m ≠ 0) (hΔ : Δ < 0)
    (hbal : IsBalancedGame (dyadicBall m Δ : PGame.{u})) {a : ℤ} {p : ℕ}
    (hma : m.toRat = (a : ℚ) * (2 : ℚ) ^ (-(p : ℤ))) (ha : a % 2 ≠ 0 ∨ p = 0) :
    -(2 : ℚ) ^ (-(p : ℤ)) ≤ Δ.toRat ∧ Δ < 0 := by
  refine ⟨?_, hΔ⟩; by_contra hlt_q; push Not at hlt_q
  have heq_bal : (dyadicBall m Δ : PGame.{u}).Equiv (dyadicToPGame m) :=
    dyadicBall_equiv_of_balanced hΔ hbal
  have hmin_interval : ∀ d' : Dyadic, m + Δ < d' → d' < m - Δ →
      (dyadicToPGame m : PGame.{u}).birthday ≤ (dyadicToPGame d' : PGame.{u}).birthday := by
    have hlt_ends : m + Δ < m - Δ := by
      rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add, Dyadic.toRat_sub]
      have hΔq := Dyadic.toRat_lt_toRat_iff.mpr hΔ; rw [Dyadic.toRat_zero] at hΔq; linarith
    obtain ⟨d₀, ⟨_, _, hd₀_min, hd₀_eq⟩, _⟩ := dyadicToPGame_cut_equiv.{u} (m + Δ) (m - Δ) hlt_ends
    have hm_d0 : m = d₀ := dyadicToPGame_equiv_iff.mp
      (heq_bal.symm.trans (by simpa only [dyadicBall_def, ball_def] using hd₀_eq))
    intro d' ha' hb'; rw [hm_d0]; exact hd₀_min d' ha' hb'
  rcases p with _ | q
  · have hm_int : m = (a : Dyadic) := by rw [← Dyadic.toRat_inj, hma, Dyadic.toRat_intCast]; simp
    have ha_ne : a ≠ 0 := fun ha0 ↦ hm (by rw [hm_int, ha0]; rfl)
    have hΔ_neg1 : Δ.toRat < -1 := by simpa using hlt_q
    let d' : Dyadic := if a < 0 then ((a + 1 : ℤ) : Dyadic) else ((a - 1 : ℤ) : Dyadic)
    have hd'_in : m + Δ < d' ∧ d' < m - Δ := by
      dsimp only [d']; split_ifs <;>
        · rw [← Dyadic.toRat_lt_toRat_iff, ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add,
            Dyadic.toRat_sub, hm_int, Dyadic.toRat_intCast, Dyadic.toRat_intCast]
          push_cast; constructor <;> linarith
    have hbd_lt : (dyadicToPGame d' : PGame.{u}).birthday <
        (dyadicToPGame m : PGame.{u}).birthday := by
      dsimp only [d']; split_ifs <;>
        · rw [hm_int, dyadicToPGame_intCast, dyadicToPGame_intCast,
            birthday_intToPGame, birthday_intToPGame]
          exact Nat.cast_lt.mpr (by omega)
    exact hbd_lt.not_ge (hmin_interval d' hd'_in.1 hd'_in.2)
  · have ha_odd : a % 2 = 1 :=
      ha.elim (fun hmod ↦ by omega) (fun hz ↦ absurd hz (Nat.succ_ne_zero q))
    have hm_eq : m = Dyadic.ofOdd a (q + 1 : ℕ) ha_odd := by
      rw [← Dyadic.toRat_inj, hma, Dyadic.toRat_ofOdd_eq_mul_two_pow]
    let d' : Dyadic := Dyadic.ofIntWithPrec ((a - 1) / 2) q
    have hd'_rat : d'.toRat = m.toRat - (2 : ℚ) ^ (-((q + 1 : ℕ) : ℤ)) := by
      rw [hm_eq, dyadic_ofIntWithPrec_div_two_sub a q ha_odd]
    have hd'_in : m + Δ < d' ∧ d' < m - Δ := by
      rw [← Dyadic.toRat_lt_toRat_iff, ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add,
        Dyadic.toRat_sub, hd'_rat]
      have hΔq := Dyadic.toRat_lt_toRat_iff.mpr hΔ; rw [Dyadic.toRat_zero] at hΔq
      have hstep : (0 : ℚ) < (2 : ℚ) ^ (-((q + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
      constructor <;> linarith
    have hbd_lt : (dyadicToPGame d' : PGame.{u}).birthday <
        (dyadicToPGame m : PGame.{u}).birthday := by
      rw [hm_eq, ← dyadicToPGame_ofOdd_pos_moveLeft a q ha_odd default]
      exact birthday_moveLeft_lt _ default
    exact hbd_lt.not_ge (hmin_interval d' hd'_in.1 hd'_in.2)

/-- Necessity witness for the repaired hypothesis in `canonical_radius_of_isBalanced`: taking
`m = 1 = 2 / 2^1` (`a = 2`, `p = 1`) and `Δ = -1`, `dyadicBall 1 (-1)` is balanced and `a = 2`
admits the balanced ball `dyadicBall 2 (-1)` of value `2`, yet `Δ < -1 / 2^1`. -/
theorem not_canonical_radius_without_odd :
    let m : Dyadic := 1; let a : ℤ := 2; let p : ℕ := 1; let Δ : Dyadic := -1
    m ≠ 0 ∧ Δ < 0 ∧ IsBalancedGame (dyadicBall m Δ : PGame.{u}) ∧
      IsBalancedGame (dyadicBall (a : Dyadic) (-1) : PGame.{u}) ∧
      m.toRat = (a : ℚ) * (2 : ℚ) ^ (-(p : ℤ)) ∧ Δ.toRat < -(2 : ℚ) ^ (-(p : ℤ)) := by
  have hm_ne : (1 : Dyadic) ≠ 0 := fun h ↦ by
    have hq := congrArg Dyadic.toRat h; rw [dyadic_toRat_one, Dyadic.toRat_zero] at hq
    norm_num at hq
  have hbal1 : IsBalancedGame (dyadicBall 1 (-1) : PGame.{u}) := by
    refine (isBalanced_dyadicBall_iff_equiv dyadic_neg_one_lt_zero).mpr ?_
    rw [dyadicBall_def,
      show (1 : Dyadic) + (-1) = 0 by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_neg, dyadic_toRat_one,
          Dyadic.toRat_zero]; norm_num,
      show (1 : Dyadic) - (-1) = 2 by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_sub, Dyadic.toRat_neg, dyadic_toRat_one,
          dyadic_toRat_ofNat]; norm_num]
    refine simplicity_dyadic_cut (a := 0) (b := 2) (d := 1)
      (by rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, dyadic_toRat_one]; norm_num)
      (by rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_one, dyadic_toRat_ofNat]; norm_num)
      fun _ hd0 _ ↦ by
        rw [dyadicToPGame_one, birthday_one]; exact dyadic_birthday_ge_one_of_gt_zero hd0
  refine ⟨hm_ne, dyadic_neg_one_lt_zero, hbal1, table1_row4_row5.2.1, ?_, ?_⟩
  · rw [dyadic_toRat_one]; norm_num
  · rw [Dyadic.toRat_neg, dyadic_toRat_one]; norm_num

private theorem dyadic_fits_of_mem_ball {m d' : Dyadic} {p : ℕ} (hmp : dyadicMeasure m ≤ p)
    (hlo : m - Dyadic.ofIntWithPrec 1 p < d') (hhi : d' < m + Dyadic.ofIntWithPrec 1 p) :
    (dyadicToPGame d' : PGame.{u}).Fits (dyadicToPGame m) := by
  let r : Dyadic := Dyadic.ofIntWithPrec 1 p
  have hr_le1 : r.toRat ≤ 1 := by
    change (Dyadic.ofIntWithPrec 1 p).toRat ≤ 1
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hloq : m.toRat - r.toRat < d'.toRat := by
    have := Dyadic.toRat_lt_toRat_iff.mpr hlo; rwa [Dyadic.toRat_sub] at this
  have hhiq : d'.toRat < m.toRat + r.toRat := by
    have := Dyadic.toRat_lt_toRat_iff.mpr hhi; rwa [Dyadic.toRat_add] at this
  cases m with
  | zero =>
    change (dyadicToPGame d' : PGame.{u}).Fits (dyadicToPGame 0)
    rw [dyadicToPGame_zero]; exact fits_iff.mpr ⟨isEmptyElim, isEmptyElim⟩
  | ofOdd n k hn =>
    by_cases hk : k ≤ 0
    · set z : ℤ := n * 2 ^ (-k).toNat
      have hz_dy : Dyadic.ofOdd n k hn = (z : Dyadic) := dyadic_ofOdd_nonpos_eq_intCast n k hn hk
      have hmq : (Dyadic.ofOdd n k hn).toRat = (z : ℚ) := by rw [hz_dy, Dyadic.toRat_intCast]
      rw [dyadicToPGame_ofOdd_nonpos n k hn hk]
      change (dyadicToPGame d' : PGame.{u}).Fits (intToPGame z)
      rcases lt_trichotomy z 0 with hz_neg | hz0 | hz_pos
      · obtain ⟨a, ha⟩ : ∃ a : ℕ, z = -((a : ℤ) + 1) := ⟨(-z).toNat - 1, by omega⟩
        rw [ha]; have _ : IsEmpty (intToPGame (-((a : ℤ) + 1)) : PGame.{u}).LeftMoves := by
          rw [leftMoves_intToPGame_neg_natCast_succ]; infer_instance
        refine fits_iff.mpr ⟨isEmptyElim, fun _ ↦ ?_⟩
        rw [intToPGame_neg_natCast_succ_moveRight, ← dyadicToPGame_intCast, dyadicToPGame_lt_iff,
          ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_intCast]
        have : ((-(a : ℤ) : ℤ) : ℚ) = (z : ℚ) + 1 := by
          exact_mod_cast show (-(a : ℤ)) = z + 1 by omega
        linarith
      · rw [hz0, intToPGame_zero]; exact fits_iff.mpr ⟨isEmptyElim, isEmptyElim⟩
      · obtain ⟨a, ha⟩ : ∃ a : ℕ, z = ((a : ℤ) + 1) := ⟨z.toNat - 1, by omega⟩
        rw [ha]; have _ : IsEmpty (intToPGame ((a : ℤ) + 1) : PGame.{u}).RightMoves := by
          rw [rightMoves_intToPGame_natCast_succ]; infer_instance
        refine fits_iff.mpr ⟨fun _ ↦ ?_, isEmptyElim⟩
        rw [intToPGame_natCast_succ_moveLeft, ← dyadicToPGame_intCast, dyadicToPGame_lt_iff,
          ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_intCast]
        have : ((a : ℤ) : ℚ) = (z : ℚ) - 1 := by exact_mod_cast show (a : ℤ) = z - 1 by omega
        linarith
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = (q + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
      have hqp : q + 1 ≤ p := by rw [dyadicMeasure_ofOdd] at hmp; omega
      have hpow_le : r.toRat ≤ (2 : ℚ) ^ (-((q + 1 : ℕ) : ℤ)) := by
        change (Dyadic.ofIntWithPrec 1 p).toRat ≤ _
        rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul, zpow_neg, zpow_neg,
          zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hqp)
      refine fits_iff.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [dyadicToPGame_ofOdd_pos_moveLeft, dyadicToPGame_lt_iff, ← Dyadic.toRat_lt_toRat_iff,
          dyadic_ofIntWithPrec_div_two_sub n q hn]; linarith
      · rw [dyadicToPGame_ofOdd_pos_moveRight, dyadicToPGame_lt_iff, ← Dyadic.toRat_lt_toRat_iff,
          dyadic_ofIntWithPrec_div_two_add n q hn]; linarith

private theorem dyadic_pow_pos (p : ℕ) : (0 : Dyadic) < Dyadic.ofIntWithPrec 1 p := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Int.cast_one, one_mul]; exact zpow_pos (by norm_num) _

private theorem dyadic_neg_pow_lt_zero (p : ℕ) : -Dyadic.ofIntWithPrec 1 p < 0 := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg, Dyadic.toRat_zero]
  exact neg_lt_zero.mpr
    (by rw [← Dyadic.toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (dyadic_pow_pos p))

/-- If `dyadicMeasure m ≤ p`, then `dyadicBall m (-1 / 2^p)` is balanced (and equals `m`). -/
theorem dyadicBall_isBalanced_of_dyadicMeasure_le {m : Dyadic} {p : ℕ}
    (hm : dyadicMeasure m ≤ p) :
    IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) := by
  let r : Dyadic := Dyadic.ofIntWithPrec 1 p
  have hr_pos : (0 : Dyadic) < r := dyadic_pow_pos p
  refine (isBalanced_dyadicBall_iff_equiv (dyadic_neg_pow_lt_zero p)).mpr ?_
  rw [dyadicBall_def, ball_def, show m + -r = m - r from rfl, sub_neg_eq_add]
  refine simplicity_dyadic_cut (a := m - r) (b := m + r) (d := m) ?_ ?_ fun d' ha hb ↦ ?_
  · rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_sub]
    have hq := Dyadic.toRat_lt_toRat_iff.mpr hr_pos; rw [Dyadic.toRat_zero] at hq; linarith
  · rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add]
    have hq := Dyadic.toRat_lt_toRat_iff.mpr hr_pos; rw [Dyadic.toRat_zero] at hq; linarith
  · exact dyadicToPGame_birthday_le_of_fits m (dyadicToPGame d') inferInstance
      (dyadic_fits_of_mem_ball hm ha hb)

/-- If `dyadicBall m (-1 / 2^p)` is balanced, then `dyadicMeasure m ≤ p`. -/
theorem canonical_radius_grid {m : Dyadic} {p : ℕ}
    (hbal : IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u})) :
    dyadicMeasure m ≤ p := by
  by_cases hm0 : m = 0
  · subst hm0; rw [dyadicMeasure_zero]; exact Nat.zero_le p
  · cases m with
    | zero => exact absurd rfl hm0
    | ofOdd n k hn =>
      by_cases hk : k ≤ 0
      · rw [dyadic_ofOdd_nonpos_eq_intCast n k hn hk, dyadicMeasure_intCast]; exact Nat.zero_le p
      · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = (q + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
        have hrad := canonical_radius_of_isBalanced hm0 (dyadic_neg_pow_lt_zero p) hbal
          (@Dyadic.toRat_ofOdd_eq_mul_two_pow n (q + 1 : ℕ) hn) (Or.inl (by omega))
        rw [Dyadic.toRat_neg, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul,
          _root_.neg_le_neg_iff] at hrad
        have hle_zpow : -(p : ℤ) ≤ -((q + 1 : ℕ) : ℤ) := by
          by_contra hlt; push Not at hlt
          exact (zpow_lt_zpow_right₀ (by norm_num) hlt).not_ge hrad.1
        rw [dyadicMeasure_ofOdd]; omega

/-- Exact precision characterization: `dyadicBall m (-1 / 2^p)` is balanced if and only if
`dyadicMeasure m ≤ p`. -/
theorem dyadicBall_isBalanced_pow_iff_dyadicMeasure (m : Dyadic) (p : ℕ) :
    IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) ↔
      dyadicMeasure m ≤ p := ⟨canonical_radius_grid, dyadicBall_isBalanced_of_dyadicMeasure_le⟩

/-- **Balanced dyadic-grid theorem.** For any `m : Dyadic` and `p : ℕ`, `dyadicBall m (-1 / 2^p)`
is balanced if and only if `m` is an integer multiple of `2^(-p)`. -/
theorem dyadicBall_isBalanced_pow_iff (m : Dyadic) (p : ℕ) :
    IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) ↔
      ∃ k : ℤ, m.toRat = (k : ℚ) * (2 : ℚ) ^ (-(p : ℤ)) :=
  (dyadicBall_isBalanced_pow_iff_dyadicMeasure m p).trans
    ⟨dyadic_rat_mul_zpow_of_measure_le m p, fun ⟨_, hk⟩ ↦ dyadic_measure_le_of_rat_mul_zpow hk⟩

/-- Every canonical dyadic ball `dyadicBall d (canonicalRadius d)` is balanced and equivalent to
`dyadicToPGame d`. -/
theorem dyadicBall_canonicalRadius_isBalanced (d : Dyadic) :
    IsBalancedGame (dyadicBall d (canonicalRadius d) : PGame.{u}) ∧
      (dyadicBall d (canonicalRadius d) : PGame.{u}).Equiv (dyadicToPGame d) := by
  have hbal : IsBalancedGame (dyadicBall d (canonicalRadius d) : PGame.{u}) := by
    rw [canonicalRadius_def]; split_ifs with hd
    · rw [show (-1 : Dyadic) = -Dyadic.ofIntWithPrec 1 0 by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_neg,
          Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, dyadic_toRat_one]; norm_num]
      exact dyadicBall_isBalanced_of_dyadicMeasure_le (by omega)
    · exact dyadicBall_isBalanced_of_dyadicMeasure_le le_rfl
  exact ⟨hbal, dyadicBall_equiv_of_balanced (canonicalRadius_lt_zero d) hbal⟩

end Papers.arxiv_2305_16516

end
