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

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numbers as Towers: Forms, Canonical Leaning Towers, and Hackenbush

Section 3 of Clow and McKay's *"Ordinal Sums of Numbers"* (`arXiv:2305.16516v1`) formalized under
standard Lean axioms on top of `TowersDef` and `Preliminaries`.

## Main declarations

- Special zero: `specialZero_equivModDom_cut`, `specialZero_equivModDom_dyadicBall`,
  `int_sub_self_equivModDom_specialZero`, `story_diag_equivModDom_specialZero`.
- Sign & zero towers: `tower_toPGame_pos_of_head_pos`, `tower_toPGame_neg_of_head_neg`,
  `tower_toPGame_equiv_zero_iff`, `tower_brickPGame_equiv_zero_iff`,
  `tower_toPGame_nonneg_of_forall_nonneg`.
- Mixed stories: `specialInt_equivModDom_ball`, `story_equivModDom_ball_int`,
  `story_equivModDom_specialInt`, `int_sub_equivModDom_ball`, `int_sub_equivModDom_specialInt`,
  `story_classification`.
- Appending `\underline{0}` and `1`: `dyadicBall_ordinalSum_specialZero`,
  `dyadicBall_ordinalSum_one`, `not_underline0_on_top_without_balanced`.
- Leaning towers: `leaningTower_strong`, `leaningTower`, `canonicalTower`.
- Figures & Hackenbush: `figOneEighthTower`, `figThirteenSixteenthsTower`, `stalkGraph`,
  `monochromatic_tower_equiv_hackenbush`, `figHackenbushTowers_equiv_monochromatic`,
  `figSumOfTowers_nonmonochromatic`, `not_exists_stalk_equivModDom_figSumOfTowers_third`.

## Source correspondence & errata

- Section 3 (`n-nTeq1-1` l.478; zero towers l.490; `n-mTeq0+k` l.492; classification l.503;
  `underline0 on Top` ll.507, 529; `LeaningTower` l.535; `canonicalTower` l.564;
  `fig:AllPositiveTower` l.573; Hackenbush comparison ll.261, 309, 474).
- Errata: `n-mTeq0+k` requires `0 < n * m` (`not_int_sub_equivModDom_specialInt_of_opp_sign`);
  `canonicalTower` requires `0 < x` (`not_canonicalTower_of_neg`).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame

universe u

/-! ### Private Dyadic and Pre-Game Helpers -/

private theorem dyadic_toRat_one_aux : (1 : Dyadic).toRat = 1 := by
  change ((1 : ℤ) : Dyadic).toRat = 1; rw [Dyadic.toRat_intCast]; simp

private theorem dyadic_pow_pos_aux (p : ℕ) : (0 : Dyadic) < Dyadic.ofIntWithPrec 1 p := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Int.cast_one, one_mul]; exact zpow_pos (by norm_num) _

private theorem dyadic_neg_pow_lt_zero_aux (p : ℕ) : -Dyadic.ofIntWithPrec 1 p < 0 := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg, Dyadic.toRat_zero, neg_lt_zero,
    ← Dyadic.toRat_zero]; exact Dyadic.toRat_lt_toRat_iff.mpr (dyadic_pow_pos_aux p)

private theorem dyadicToPGame_neg_one_eq : (dyadicToPGame (-1 : Dyadic) : PGame.{u}) = -1 := by
  change (dyadicToPGame ((-1 : ℤ) : Dyadic) : PGame.{u}) = -1
  rw [dyadicToPGame_intCast, intToPGame_neg, intToPGame_one]

private theorem neg_pow_zero_eq_neg_one : -Dyadic.ofIntWithPrec 1 (0 : ℕ) = (-1 : Dyadic) := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_neg,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, dyadic_toRat_one_aux]; norm_num

private theorem dyadic_ofIntWithPrec_two_mul_step (p : ℕ) : Dyadic.ofIntWithPrec 1 p =
    Dyadic.ofIntWithPrec 1 (p + 1) + Dyadic.ofIntWithPrec 1 (p + 1) := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_add]
  simp only [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul]
  have hpow : (2 : ℚ) ^ (-(p : ℤ)) = 2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
  push_cast at hpow ⊢; rw [hpow]; ring

private theorem canonicalRadius_eq_neg_pow (d : Dyadic) :
    canonicalRadius d = -Dyadic.ofIntWithPrec 1 (dyadicMeasure d) := by
  rw [canonicalRadius_def]; split_ifs with h; · rw [h]; exact neg_pow_zero_eq_neg_one.symm
  · rfl

private theorem dyadicBall_shift_center (m : Dyadic) (p : ℕ) :
    let r := Dyadic.ofIntWithPrec 1 p; let r' := Dyadic.ofIntWithPrec 1 (p + 1)
    (m - r') + (-r') = m - r ∧ (m - r') - (-r') = m ∧
      (m + r') + (-r') = m ∧ (m + r') - (-r') = m + r := by
  intro r r'
  have hr : r.toRat = r'.toRat + r'.toRat := by
    change (Dyadic.ofIntWithPrec 1 p).toRat =
      (Dyadic.ofIntWithPrec 1 (p + 1)).toRat + (Dyadic.ofIntWithPrec 1 (p + 1)).toRat
    rw [dyadic_ofIntWithPrec_two_mul_step p, Dyadic.toRat_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [← Dyadic.toRat_inj]; simp only [Dyadic.toRat_add,
    Dyadic.toRat_sub, Dyadic.toRat_neg]; linarith

private theorem dyadic_rat_mul_zpow_of_measure (x : Dyadic) (p : ℕ) (hx : dyadicMeasure x ≤ p) :
    ∃ a : ℤ, x.toRat = (a : ℚ) * (2 : ℚ) ^ (-(p : ℤ)) :=
  (dyadicBall_isBalanced_pow_iff.{0} x p).mp (dyadicBall_isBalanced_of_dyadicMeasure_le.{0} hx)

private theorem dyadic_measure_sub_add_step {m : Dyadic} {p : ℕ} (hm : dyadicMeasure m ≤ p) :
    dyadicMeasure (m - Dyadic.ofIntWithPrec 1 (p + 1)) ≤ p + 1 ∧
      dyadicMeasure (m + Dyadic.ofIntWithPrec 1 (p + 1)) ≤ p + 1 := by
  obtain ⟨a, ha⟩ := dyadic_rat_mul_zpow_of_measure m p hm
  have hpow : (2 : ℚ) ^ (-(p : ℤ)) = 2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
  have hr : (Dyadic.ofIntWithPrec 1 (p + 1)).toRat = (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_one, one_mul]; push_cast; rfl
  constructor <;>
    refine canonical_radius_grid.{0} ((dyadicBall_isBalanced_pow_iff.{0} _ (p + 1)).mpr ?_)
  · refine ⟨2 * a - 1, ?_⟩; rw [Dyadic.toRat_sub, ha, hpow, hr]; push_cast; ring
  · refine ⟨2 * a + 1, ?_⟩; rw [Dyadic.toRat_add, ha, hpow, hr]; push_cast; ring

private theorem equiv_congr {a b c d : PGame.{u}} (hab : a.Equiv b) (hcd : c.Equiv d) :
    a.Equiv c ↔ b.Equiv d :=
  ⟨fun hac ↦ hab.symm.trans (hac.trans hcd), fun hbd ↦ hab.trans (hbd.trans hcd.symm)⟩

/-! ### 1. Special Zero Forms (`Lemma n-nTeq1-1`) -/

/-- `specialZero = 1 - 1` is equivalent modulo domination to `ball (-1) 1`. -/
theorem specialZero_equivModDom_cut : (specialZero : PGame.{u}).EquivModDom (ball (-1) 1) := by
  rw [specialZero_eq_story]
  have heqL : ((⟨0, 1⟩ : Story).toPGame : PGame.{u}).Equiv (-1) :=
    (Story.toPGame_equiv_intToPGame ⟨0, 1⟩).trans
      (by rw [show (⟨0, 1⟩ : Story).value = -1 from rfl]; rfl)
  have heqR : ((⟨1, 0⟩ : Story).toPGame : PGame.{u}).Equiv 1 :=
    (Story.toPGame_equiv_intToPGame ⟨1, 0⟩).trans
      (by rw [show (⟨1, 0⟩ : Story).value = 1 from rfl, intToPGame_one])
  have hi0 := Story.leftMovesEquiv ⟨1, 1⟩ (ULift.up ⟨(), Nat.zero_lt_one⟩)
  have hj0 := Story.rightMovesEquiv ⟨1, 1⟩ (ULift.up ⟨(), Nat.zero_lt_one⟩)
  rw [equivModDom_iff]
  refine ⟨fun i ↦ ⟨default, by
      rw [Story.toPGame_moveLeft _ Nat.zero_lt_one i, ball_moveLeft]; exact heqL.le⟩,
    fun _ ↦ ⟨hi0, by
      rw [Story.toPGame_moveLeft _ Nat.zero_lt_one hi0, ball_moveLeft]; exact heqL.ge⟩,
    fun j ↦ ⟨default, by
      rw [Story.toPGame_moveRight _ Nat.zero_lt_one j, ball_moveRight]; exact heqR.ge⟩,
    fun _ ↦ ⟨hj0, by
      rw [Story.toPGame_moveRight _ Nat.zero_lt_one hj0, ball_moveRight]; exact heqR.le⟩⟩

/-- `specialZero = 1 - 1` is equivalent modulo domination to `dyadicBall 0 (-1)`. -/
theorem specialZero_equivModDom_dyadicBall :
    (specialZero : PGame.{u}).EquivModDom (dyadicBall 0 (-1)) := by
  rw [show (dyadicBall 0 (-1) : PGame.{u}) = ball (-1) 1 by
    rw [dyadicBall_def, zero_add, zero_sub, neg_neg, dyadicToPGame_neg_one_eq, dyadicToPGame_one]]
  exact specialZero_equivModDom_cut

private theorem int_natCast_succ_sub_self_equivModDom_ball (k : ℕ) :
    (intToPGame (k + 1 : ℤ) + intToPGame (-(k + 1 : ℤ)) : PGame.{u}).EquivModDom (ball (-1) 1) := by
  have heqL : (intToPGame (k : ℤ) + intToPGame (-(k + 1 : ℤ)) : PGame.{u}).Equiv (-1) := by
    have ha := (intToPGame_add_equiv (k : ℤ) (-(k + 1 : ℤ))).symm
    rwa [show (k : ℤ) + -(k + 1 : ℤ) = -1 by omega] at ha
  have heqR : (intToPGame (k + 1 : ℤ) + intToPGame (-(k : ℤ)) : PGame.{u}).Equiv 1 := by
    have ha := (intToPGame_add_equiv (k + 1 : ℤ) (-(k : ℤ))).symm
    rwa [show (k + 1 : ℤ) + -(k : ℤ) = 1 by omega, intToPGame_one] at ha
  have hRE : IsEmpty (intToPGame (k + 1 : ℤ) : PGame.{u}).RightMoves := by
    rw [rightMoves_intToPGame_natCast_succ]; infer_instance
  have hLE : IsEmpty (intToPGame (-(k + 1 : ℤ)) : PGame.{u}).LeftMoves := by
    rw [leftMoves_intToPGame_neg_natCast_succ]; infer_instance
  have hi0 : (intToPGame (k + 1 : ℤ) : PGame.{u}).LeftMoves :=
    cast (leftMoves_intToPGame_natCast_succ k).symm PUnit.unit
  have hj0 : (intToPGame (-(k + 1 : ℤ)) : PGame.{u}).RightMoves :=
    cast (rightMoves_intToPGame_neg_natCast_succ k).symm PUnit.unit
  rw [equivModDom_iff]
  refine ⟨forall_leftMoves_add.mpr ⟨fun _ ↦ ⟨default,
      by rw [add_moveLeft_inl, intToPGame_natCast_succ_moveLeft, ball_moveLeft]; exact heqL.le⟩,
      fun i' ↦ (hLE.false i').elim⟩,
    fun _ ↦ exists_leftMoves_add.mpr (Or.inl ⟨hi0,
      by rw [add_moveLeft_inl, intToPGame_natCast_succ_moveLeft, ball_moveLeft]; exact heqL.ge⟩),
    forall_rightMoves_add.mpr ⟨fun j ↦ (hRE.false j).elim, fun _ ↦ ⟨default, by
      rw [add_moveRight_inr, intToPGame_neg_natCast_succ_moveRight, ball_moveRight]
      exact heqR.ge⟩⟩,
    fun _ ↦ exists_rightMoves_add.mpr (Or.inr ⟨hj0, by
      rw [add_moveRight_inr, intToPGame_neg_natCast_succ_moveRight, ball_moveRight]
      exact heqR.le⟩)⟩

/-- **Lemma `n-nTeq1-1`:** for every nonzero integer `n`, `intToPGame n + intToPGame (-n)` is
equivalent modulo domination to `specialZero = 1 - 1`. -/
theorem int_sub_self_equivModDom_specialZero (n : ℤ) (hn : n ≠ 0) :
    (intToPGame n + intToPGame (-n) : PGame.{u}).EquivModDom specialZero := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rcases m with _ | k
    · exact absurd rfl hn
    · exact (int_natCast_succ_sub_self_equivModDom_ball k).trans specialZero_equivModDom_cut.symm
  · rcases m with _ | k
    · exact absurd rfl hn
    · have hcomm : (intToPGame (-((k + 1 : ℕ) : ℤ)) +
          intToPGame (-(-((k + 1 : ℕ) : ℤ))) : PGame.{u}).EquivModDom
          (intToPGame (k + 1 : ℤ) + intToPGame (-(k + 1 : ℤ))) := by
        rw [_root_.neg_neg, Int.natCast_add, Int.natCast_one]
        exact (Relabelling.addComm _ _).equivModDom
      exact hcomm.trans ((int_natCast_succ_sub_self_equivModDom_ball k).trans
        specialZero_equivModDom_cut.symm)

/-- Every nonempty balanced diagonal story `⟨n, n⟩` (`0 < n`) is equivalent modulo domination to
`specialZero = 1 - 1`. -/
theorem story_diag_equivModDom_specialZero (n : ℕ) (hn : 0 < n) :
    (Story.toPGame ⟨n, n⟩ : PGame.{u}).EquivModDom specialZero := by
  rw [show (Story.toPGame ⟨n, n⟩ : PGame.{u}) = intToPGame (n : ℤ) + intToPGame (-(n : ℤ)) by
    rw [Story.toPGame_def, intToPGame_ofNat, intToPGame_neg, intToPGame_ofNat]]
  exact int_sub_self_equivModDom_specialZero (n : ℤ) (Int.natCast_ne_zero.mpr hn.ne')

/-! ### 2. Towers of Value Zero and Ordinal-Sum Sign Preservation -/

private theorem ordinalSum_pos_of_base_pos_aux {G : PGame.{u}} (hG : (0 : PGame.{u}) < G)
    (H : PGame.{u}) : (0 : PGame.{u}) < G.ordinalSum H := by
  obtain ⟨hGR, hGL⟩ := zero_lt_iff.mp hG
  induction H with
  | mk _ _ _ _ _ ihR =>
    refine zero_lt_iff.mpr ⟨forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩,
      exists_leftMoves_ordinalSum.mpr ?_⟩
    · rw [ordinalSum_moveRight_inl]; exact hGR j
    · rw [ordinalSum_moveRight_inr]; exact (lt_iff_le_and_lf.mp (ihR j')).2
    · obtain ⟨i₀, hi₀⟩ := hGL; exact Or.inl ⟨i₀, by rw [ordinalSum_moveLeft_inl]; exact hi₀⟩

private theorem ordinalSum_neg_of_base_neg_aux {G : PGame.{u}} (hG : G < (0 : PGame.{u}))
    (H : PGame.{u}) : G.ordinalSum H < (0 : PGame.{u}) := by
  have hpos := ordinalSum_pos_of_base_pos_aux (by
    have h1 := PGame.neg_lt_neg_iff.mpr hG; rwa [PGame.neg_zero] at h1 : (0 : PGame.{u}) < -G) (-H)
  rw [← neg_ordinalSum, ← PGame.neg_zero] at hpos; exact PGame.neg_lt_neg_iff.mp hpos

/-- If the head story `s` has `0 < s.value`, then `0 < s.toPGame.ordinalSum H` for every `H`. -/
theorem tower_toPGame_pos_of_head_pos {s : Story} (hs : 0 < s.value) (H : PGame.{u}) :
    (0 : PGame.{u}) < s.toPGame.ordinalSum H :=
  ordinalSum_pos_of_base_pos_aux (((PGame.Equiv.refl 0).lt_congr s.toPGame_equiv_intToPGame).mpr
    (by rw [← intToPGame_zero]; exact intToPGame_lt_iff.mpr hs)) H

/-- If the head story `s` has `s.value < 0`, then `s.toPGame.ordinalSum H < 0` for every `H`. -/
theorem tower_toPGame_neg_of_head_neg {s : Story} (hs : s.value < 0) (H : PGame.{u}) :
    s.toPGame.ordinalSum H < (0 : PGame.{u}) :=
  ordinalSum_neg_of_base_neg_aux ((s.toPGame_equiv_intToPGame.lt_congr (PGame.Equiv.refl 0)).mpr
    (by rw [← intToPGame_zero]; exact intToPGame_lt_iff.mpr hs)) H

private theorem ordinalSum_equiv_zero_iff_aux {G H : PGame.{u}} [IsNumeric G] :
    (G.ordinalSum H).Equiv 0 ↔ G.Equiv 0 ∧ H.Equiv 0 := by
  refine ⟨fun hsum ↦ ?_, fun ⟨hG, hH⟩ ↦
    ((PGame.Equiv.ordinalSum_right G hH).trans (ordinalSum_zero_equiv G)).trans hG⟩
  have hG0 : G.Equiv 0 := by
    rcases lt_or_equiv_or_gt_or_fuzzy G 0 with hlt | heq | hgt | hfuzz <;>
      [exact False.elim (not_equiv_of_lt (ordinalSum_neg_of_base_neg_aux hlt H) hsum); exact heq;
        exact False.elim (not_equiv_of_lt (ordinalSum_pos_of_base_pos_aux hgt H) hsum.symm);
        exact False.elim (IsNumeric.not_fuzzy G 0 hfuzz)]
  exact ⟨hG0, (ordinalSum_equiv_ordinalSum_iff_right G H 0).mp
    (hsum.trans ((ordinalSum_zero_equiv G).trans hG0).symm)⟩

/-- A tower `T.toPGame` has value `0` if and only if every story in `T` has net value `0`. -/
theorem tower_toPGame_equiv_zero_iff (T : Tower) :
    (Tower.toPGame T : PGame.{u}).Equiv 0 ↔ ∀ s ∈ T, s.value = 0 := by
  induction T with
  | nil => rw [Tower.toPGame_nil]; exact ⟨fun _ _ h ↦ by simp at h, fun _ ↦ PGame.Equiv.refl 0⟩
  | cons s rest ih =>
    have hs0 : (s.toPGame : PGame.{u}).Equiv 0 ↔ s.value = 0 := by
      have he := equiv_congr s.toPGame_equiv_intToPGame (PGame.Equiv.refl 0)
      rwa [← intToPGame_zero, intToPGame_equiv_iff] at he
    rw [equiv_congr (Tower.toPGame_cons_equiv s rest) (PGame.Equiv.refl 0),
      ordinalSum_equiv_zero_iff_aux, hs0, ih, List.forall_mem_cons]

/-- Direct brick-removal tower semantics `T.brickPGame` has value `0` iff every story in `T` has
net value `0`. -/
theorem tower_brickPGame_equiv_zero_iff (T : Tower) :
    (Tower.brickPGame T : PGame.{u}).Equiv 0 ↔ ∀ s ∈ T, s.value = 0 :=
  ⟨fun h ↦ (tower_toPGame_equiv_zero_iff T).mp ((Tower.brickPGame_equiv_toPGame T).symm.trans h),
    fun h ↦ (Tower.brickPGame_equiv_toPGame T).trans ((tower_toPGame_equiv_zero_iff T).mpr h)⟩

/-- Every tower whose stories all have non-negative value defines a non-negative pre-game. -/
theorem tower_toPGame_nonneg_of_forall_nonneg {T : Tower} (h : ∀ s ∈ T, 0 ≤ s.value) :
    (0 : PGame.{u}) ≤ Tower.toPGame T := by
  induction T with
  | nil => rw [Tower.toPGame_nil]
  | cons s rest ih =>
    have hrest := ih fun s' hs' ↦ h s' (List.mem_cons_of_mem _ hs')
    have hcons := (Tower.toPGame_cons_equiv s rest).ge
    rcases lt_or_eq_of_le (h s List.mem_cons_self) with hpos | hz
    · exact (tower_toPGame_pos_of_head_pos hpos (Tower.toPGame rest)).le.trans hcons
    · have hs0 : (0 : PGame.{u}) ≤ s.toPGame := by
        rw [← intToPGame_zero]
        exact (intToPGame_le_iff.mpr hz.le).trans s.toPGame_equiv_intToPGame.symm.le
      exact ((hs0.trans (ordinalSum_zero_equiv s.toPGame).symm.le).trans
        (ordinalSum_le_ordinalSum_right s.toPGame hrest)).trans hcons

/-! ### 3. Mixed Stories and Lemma `n-mTeq0+k` -/

private theorem specialInt_equivModDom_ball_of_pos {k : ℤ} (hk : 0 < k) :
    (specialInt k : PGame.{u}).EquivModDom (ball (intToPGame (k - 1)) (intToPGame (k + 1))) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, k = ((a : ℤ) + 1) := ⟨k.toNat - 1, by omega⟩
  subst ha; rw [specialInt_def, specialZero_eq_story]
  have hL0 : (intToPGame (a : ℤ) + (⟨1, 1⟩ : Story).toPGame : PGame.{u}).Equiv
      (intToPGame (a : ℤ)) := by
    rw [← specialZero_eq_story]
    exact ((PGame.Equiv.refl _).add_congr specialZero_equiv).trans (add_zero_equiv _)
  have hL1 : (intToPGame ((a : ℤ) + 1) + (⟨0, 1⟩ : Story).toPGame : PGame.{u}).Equiv
      (intToPGame (a : ℤ)) := by
    have ha1 := (intToPGame_add_equiv ((a : ℤ) + 1) (-1)).symm
    rw [show ((a : ℤ) + 1) + -1 = (a : ℤ) by omega] at ha1
    exact ((PGame.Equiv.refl _).add_congr ((Story.toPGame_equiv_intToPGame ⟨0, 1⟩).trans
      (by rw [show (⟨0, 1⟩ : Story).value = -1 from rfl]))).trans ha1
  have hR1 : (intToPGame ((a : ℤ) + 1) + (⟨1, 0⟩ : Story).toPGame : PGame.{u}).Equiv
      (intToPGame (((a : ℤ) + 1) + 1)) :=
    ((PGame.Equiv.refl _).add_congr ((Story.toPGame_equiv_intToPGame ⟨1, 0⟩).trans
      (by rw [show (⟨1, 0⟩ : Story).value = 1 from rfl]))).trans
      (intToPGame_add_equiv ((a : ℤ) + 1) 1).symm
  have hRE : IsEmpty (intToPGame ((a : ℤ) + 1) : PGame.{u}).RightMoves := by
    rw [rightMoves_intToPGame_natCast_succ]; infer_instance
  have hiS := Story.leftMovesEquiv ⟨1, 1⟩ (ULift.up ⟨(), Nat.zero_lt_one⟩)
  have hjS := Story.rightMovesEquiv ⟨1, 1⟩ (ULift.up ⟨(), Nat.zero_lt_one⟩)
  rw [equivModDom_iff, show ((a : ℤ) + 1 : ℤ) - 1 = (a : ℤ) by omega]
  refine ⟨forall_leftMoves_add.mpr ⟨fun _ ↦ ⟨default, by
        rw [add_moveLeft_inl, intToPGame_natCast_succ_moveLeft, ball_moveLeft]; exact hL0.le⟩,
      fun _ ↦ ⟨default, by
        rw [add_moveLeft_inr, Story.toPGame_moveLeft _ Nat.zero_lt_one, ball_moveLeft]
        exact hL1.le⟩⟩,
    fun _ ↦ exists_leftMoves_add.mpr (Or.inr ⟨hiS, by
      rw [add_moveLeft_inr, Story.toPGame_moveLeft _ Nat.zero_lt_one, ball_moveLeft]
      exact hL1.ge⟩),
    forall_rightMoves_add.mpr ⟨fun j ↦ (hRE.false j).elim, fun _ ↦ ⟨default, by
      rw [add_moveRight_inr, Story.toPGame_moveRight _ Nat.zero_lt_one, ball_moveRight]
      exact hR1.ge⟩⟩,
    fun _ ↦ exists_rightMoves_add.mpr (Or.inr ⟨hjS, by
      rw [add_moveRight_inr, Story.toPGame_moveRight _ Nat.zero_lt_one, ball_moveRight]
      exact hR1.le⟩)⟩

/-- For every integer `k : ℤ`, `specialInt k = k + \underline{0}` is equivalent modulo domination
to the two-option interval `{k - 1 | k + 1}`. -/
theorem specialInt_equivModDom_ball (k : ℤ) : (specialInt k : PGame.{u}).EquivModDom
    (ball (intToPGame (k - 1)) (intToPGame (k + 1))) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hneg_s : (-(specialZero : PGame.{u})).EquivModDom specialZero := by
      have h1 := specialZero_equivModDom_cut.{u}.neg
      rw [ball_neg, _root_.neg_neg] at h1; exact h1.trans specialZero_equivModDom_cut.symm
    have hm := (specialInt_equivModDom_ball_of_pos (show 0 < -k by omega)).neg
    rw [specialInt_def, PGame.neg_add, ← intToPGame_neg, _root_.neg_neg, ball_neg,
      ← intToPGame_neg, ← intToPGame_neg, show -(-k + 1) = k - 1 by omega,
      show -(-k - 1) = k + 1 by omega] at hm
    exact (show (specialInt k : PGame.{u}).EquivModDom (intToPGame k + -specialZero) by
      rw [specialInt_def]; exact (EquivModDom.refl _).add_congr hneg_s.symm).trans hm
  · rw [specialInt_def, intToPGame_zero, show (0 : ℤ) - 1 = -(1 : ℤ) by omega,
      show (0 : ℤ) + 1 = 1 by omega, intToPGame_neg, intToPGame_one]
    exact (Relabelling.zeroAdd _).equivModDom.trans specialZero_equivModDom_cut
  · exact specialInt_equivModDom_ball_of_pos hk

/-- Any story `s` with both blue and red bricks (`0 < s.blue` and `0 < s.red`) is equivalent
modulo domination to `{s.value - 1 | s.value + 1}`. -/
theorem story_equivModDom_ball_int (s : Story) (hb : 0 < s.blue) (hr : 0 < s.red) :
    (s.toPGame : PGame.{u}).EquivModDom
      (ball (intToPGame (s.value - 1)) (intToPGame (s.value + 1))) := by
  have heqL : ((⟨s.blue - 1, s.red⟩ : Story).toPGame : PGame.{u}).Equiv
      (intToPGame (s.value - 1)) := by
    refine (Story.toPGame_equiv_intToPGame ⟨s.blue - 1, s.red⟩).trans ?_
    rw [Story.value_def, Story.value_def, intToPGame_equiv_iff]; push_cast; omega
  have heqR : ((⟨s.blue, s.red - 1⟩ : Story).toPGame : PGame.{u}).Equiv
      (intToPGame (s.value + 1)) := by
    refine (Story.toPGame_equiv_intToPGame ⟨s.blue, s.red - 1⟩).trans ?_
    rw [Story.value_def, Story.value_def, intToPGame_equiv_iff]; push_cast; omega
  have hi0 := s.leftMovesEquiv (ULift.up ⟨(), hb⟩)
  have hj0 := s.rightMovesEquiv (ULift.up ⟨(), hr⟩)
  rw [equivModDom_iff]
  refine ⟨fun i ↦ ⟨(default : (ball _ _).LeftMoves),
      by rw [Story.toPGame_moveLeft s hb i, ball_moveLeft]; exact heqL.le⟩,
    fun _ ↦ ⟨hi0, by rw [Story.toPGame_moveLeft s hb hi0, ball_moveLeft]; exact heqL.ge⟩,
    fun j ↦ ⟨(default : (ball _ _).RightMoves),
      by rw [Story.toPGame_moveRight s hr j, ball_moveRight]; exact heqR.ge⟩,
    fun _ ↦ ⟨hj0, by rw [Story.toPGame_moveRight s hr hj0, ball_moveRight]; exact heqR.le⟩⟩

/-- Any story `s` with both blue and red bricks (`0 < s.blue` and `0 < s.red`) is equivalent
modulo domination to `specialInt s.value = s.value + \underline{0}`. -/
theorem story_equivModDom_specialInt (s : Story) (hb : 0 < s.blue) (hr : 0 < s.red) :
    (s.toPGame : PGame.{u}).EquivModDom (specialInt s.value) :=
  (story_equivModDom_ball_int s hb hr).trans (specialInt_equivModDom_ball s.value).symm

/-- Same-sign integer difference `intToPGame n + intToPGame (-m)` (`0 < n * m`) is equivalent
modulo domination to `{n - m - 1 | n - m + 1}`. -/
theorem int_sub_equivModDom_ball (n m : ℤ) (hsign : 0 < n * m) :
    (intToPGame n + intToPGame (-m) : PGame.{u}).EquivModDom
      (ball (intToPGame (n - m - 1)) (intToPGame (n - m + 1))) := by
  rcases mul_pos_iff.mp hsign with ⟨hn, hm⟩ | ⟨hn, hm⟩
  · let s : Story := ⟨n.toNat, m.toNat⟩
    rw [show (intToPGame n + intToPGame (-m) : PGame.{u}) = s.toPGame by
        rw [Story.toPGame_def, ← intToPGame_ofNat n.toNat, ← intToPGame_ofNat m.toNat,
          ← intToPGame_neg, Int.toNat_of_nonneg hn.le, Int.toNat_of_nonneg hm.le],
      show n - m = s.value by
        rw [Story.value_def]; change n - m = (n.toNat : ℤ) - m.toNat
        rw [Int.toNat_of_nonneg hn.le, Int.toNat_of_nonneg hm.le]]
    exact story_equivModDom_ball_int s (Int.lt_toNat.mpr hn) (Int.lt_toNat.mpr hm)
  · let s : Story := ⟨(-m).toNat, (-n).toNat⟩
    have hs_comm : (intToPGame n + intToPGame (-m) : PGame.{u}).EquivModDom s.toPGame := by
      rw [show (s.toPGame : PGame.{u}) = intToPGame (-m) + intToPGame n by
        rw [Story.toPGame_def, ← intToPGame_ofNat (-m).toNat, ← intToPGame_ofNat (-n).toNat,
          ← intToPGame_neg, Int.toNat_of_nonneg (by omega : 0 ≤ -m),
          Int.toNat_of_nonneg (by omega : 0 ≤ -n), _root_.neg_neg]]
      exact (Relabelling.addComm _ _).equivModDom
    rw [show n - m = s.value by
      rw [Story.value_def]; change n - m = ((-m).toNat : ℤ) - (-n).toNat
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -m), Int.toNat_of_nonneg (by omega : 0 ≤ -n)]; omega]
    exact hs_comm.trans (story_equivModDom_ball_int s
      (Int.lt_toNat.mpr (by omega)) (Int.lt_toNat.mpr (by omega)))

/-- For nonzero same-sign integers `n, m` (`0 < n * m`) with `m < n`, letting `k := n - m`,
`intToPGame n + intToPGame (-m)` is equivalent modulo domination to `{k - 1 | k + 1}` and to
`specialInt k = k + \underline{0}`. -/
theorem int_sub_equivModDom_specialInt (n m : ℤ) (hsign : 0 < n * m) (hmn : m < n) : let k := n - m
    (intToPGame n + intToPGame (-m) : PGame.{u}).EquivModDom
      (ball (intToPGame (k - 1)) (intToPGame (k + 1))) ∧
    (intToPGame n + intToPGame (-m) : PGame.{u}).EquivModDom (specialInt k) := by
  intro k; have hball := int_sub_equivModDom_ball n m hsign
  exact ⟨hball, hball.trans (specialInt_equivModDom_ball_of_pos (sub_pos.mpr hmn)).symm⟩

/-- Witness showing `0 < n * m` cannot be dropped from `int_sub_equivModDom_specialInt`: for
`n = 1` and `m = -1`, `1 + 1` has no Right moves and is not `EquivModDom` to `specialInt 2`. -/
theorem not_int_sub_equivModDom_specialInt_of_opp_sign :
    let n : ℤ := 1; let m : ℤ := -1; let k := n - m
    n ≠ 0 ∧ m ≠ 0 ∧ m < n ∧
      ¬ (intToPGame n + intToPGame (-m) : PGame.{u}).EquivModDom (specialInt k) := by
  refine ⟨by omega, by omega, by omega, fun h ↦ ?_⟩
  have hR : ∀ j : (intToPGame (1 : ℤ) + intToPGame (-(-1 : ℤ)) : PGame.{u}).RightMoves, False := by
    intro j; rcases toRightMovesAdd j with j₁ | j₂
    · exact (show IsEmpty (intToPGame (1 : ℤ) : PGame.{u}).RightMoves by
        rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, intToPGame_ofNat, rightMoves_natToPGame]
        infer_instance).false j₁
    · exact (show IsEmpty (intToPGame (-(-1 : ℤ)) : PGame.{u}).RightMoves by
        rw [_root_.neg_neg, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, intToPGame_ofNat,
          rightMoves_natToPGame]; infer_instance).false j₂
  obtain ⟨j, _⟩ := (equivModDom_iff.mp h).2.2.2 (toRightMovesAdd.symm
    (Sum.inr (toRightMovesAdd.symm (Sum.inr (toRightMovesNeg.symm default)))))
  exact hR j

/-- **Story classification:** every story `s` is structurally relabelled to an integer canonical
form `intToPGame s.value` or is equivalent modulo domination to `specialInt s.value`. -/
theorem story_classification (s : Story) :
    Nonempty (Relabelling (s.toPGame : PGame.{u}) (intToPGame s.value)) ∨
      (s.toPGame : PGame.{u}).EquivModDom (specialInt s.value) := by
  by_cases hb : s.blue = 0
  · refine Or.inl ⟨?_⟩; have hv : s.value = -(s.red : ℤ) := by rw [Story.value_def, hb]; omega
    rw [Story.toPGame_def, hb, hv, natToPGame_zero, intToPGame_neg, intToPGame_ofNat]
    exact Relabelling.zeroAdd _
  · by_cases hr : s.red = 0
    · refine Or.inl ⟨?_⟩; have hv : s.value = (s.blue : ℤ) := by rw [Story.value_def, hr]; omega
      rw [Story.toPGame_def, hr, hv, natToPGame_zero, PGame.neg_zero, intToPGame_ofNat]
      exact Relabelling.addZero _
    · exact Or.inr (story_equivModDom_specialInt s (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hr))

/-! ### 4. Appending `\underline{0}` on Top -/

private theorem ordinalSum_ball_negOne_one_equivModDom (B : PGame.{u}) [IsNumeric B] :
    (B.ordinalSum (ball (-1 : PGame.{u}) 1)).EquivModDom
      (ball (B.ordinalSum (-1)) (B.ordinalSum 1)) := by
  rw [equivModDom_iff]
  refine ⟨forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ ⟨default, by
        rw [ordinalSum_moveLeft_inl, ball_moveLeft]
        exact (moveLeft_lt_ordinalSum B (ball (-1 : PGame.{u}) 1) i default).le⟩,
      fun _ ↦ ⟨default, by rw [ordinalSum_moveLeft_inr, ball_moveLeft, ball_moveLeft]⟩⟩,
    fun _ ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ⟨default, by
      rw [ordinalSum_moveLeft_inr, ball_moveLeft, ball_moveLeft]⟩),
    forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ⟨default, by
        rw [ordinalSum_moveRight_inl, ball_moveRight]
        exact (ordinalSum_lt_moveRight B (ball (-1 : PGame.{u}) 1) j default).le⟩,
      fun _ ↦ ⟨default, by rw [ordinalSum_moveRight_inr, ball_moveRight, ball_moveRight]⟩⟩,
    fun _ ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ⟨default, by
      rw [ordinalSum_moveRight_inr, ball_moveRight, ball_moveRight]⟩)⟩

/-- If `dyadicBall m (-1 / 2^p)` is balanced, then
`(dyadicBall m (-1 / 2^p)).ordinalSum specialZero` is equivalent modulo domination to
`dyadicBall m (-1 / 2^(p + 1))`, which is also balanced. -/
theorem dyadicBall_ordinalSum_specialZero (m : Dyadic) (p : ℕ)
    (hbal : IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u})) :
    ((dyadicBall m (-Dyadic.ofIntWithPrec 1 p)).ordinalSum specialZero : PGame.{u}).EquivModDom
      (dyadicBall m (-Dyadic.ofIntWithPrec 1 (p + 1))) ∧
    IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 (p + 1)) : PGame.{u}) := by
  have hm_meas : dyadicMeasure m ≤ p := canonical_radius_grid hbal
  refine ⟨?_, dyadicBall_isBalanced_of_dyadicMeasure_le (hm_meas.trans (Nat.le_succ p))⟩
  let r := Dyadic.ofIntWithPrec 1 p; let r' := Dyadic.ofIntWithPrec 1 (p + 1)
  let B : PGame.{u} := dyadicBall m (-r)
  have _ : IsNumeric B := dyadicBall_isNumeric_iff.mpr (dyadic_neg_pow_lt_zero_aux p)
  have hB_eq : B.Equiv (dyadicToPGame m) :=
    dyadicBall_equiv_of_balanced (dyadic_neg_pow_lt_zero_aux p) hbal
  have hmeas_lr := dyadic_measure_sub_add_step hm_meas
  obtain ⟨hL1, hL2, hR1, hR2⟩ := dyadicBall_shift_center m p
  have iB : B.LeftMoves := by dsimp only [B]; rw [dyadicBall_def, ball_def]; exact PUnit.unit
  have jB : B.RightMoves := by dsimp only [B]; rw [dyadicBall_def, ball_def]; exact PUnit.unit
  have hL_eq : (B.ordinalSum (-1) : PGame.{u}).Equiv (dyadicToPGame (m - r')) := by
    have hB_left : (mk B.LeftMoves PUnit B.moveLeft (fun _ ↦ B) : PGame.{u}).Equiv
        (dyadicBall (m - r') (-r')) := by
      rw [show (dyadicBall (m - r') (-r') : PGame.{u}) =
          ball (dyadicToPGame (m - r)) (dyadicToPGame m) by rw [dyadicBall_def, hL1, hL2], ball_def]
      exact equivModDom_equiv (equivModDom_iff.mpr ⟨fun _ ↦ ⟨PUnit.unit, le_rfl⟩,
        fun _ ↦ ⟨iB, le_rfl⟩, fun _ ↦ ⟨PUnit.unit, hB_eq.ge⟩, fun _ ↦ ⟨PUnit.unit, hB_eq.le⟩⟩)
    exact ((ordinalSum_neg_one_equivModDom B).equiv.trans hB_left).trans
      (dyadicBall_equiv_of_balanced (dyadic_neg_pow_lt_zero_aux (p + 1))
        (dyadicBall_isBalanced_of_dyadicMeasure_le hmeas_lr.1))
  have hR_eq : (B.ordinalSum 1 : PGame.{u}).Equiv (dyadicToPGame (m + r')) := by
    have hB_right : (mk PUnit B.RightMoves (fun _ ↦ B) B.moveRight : PGame.{u}).Equiv
        (dyadicBall (m + r') (-r')) := by
      rw [show (dyadicBall (m + r') (-r') : PGame.{u}) =
          ball (dyadicToPGame m) (dyadicToPGame (m + r)) by rw [dyadicBall_def, hR1, hR2], ball_def]
      exact equivModDom_equiv (equivModDom_iff.mpr ⟨fun _ ↦ ⟨PUnit.unit, hB_eq.le⟩,
        fun _ ↦ ⟨PUnit.unit, hB_eq.ge⟩, fun _ ↦ ⟨PUnit.unit, le_rfl⟩, fun _ ↦ ⟨jB, le_rfl⟩⟩)
    exact ((ordinalSum_one_equivModDom B).equiv.trans hB_right).trans
      (dyadicBall_equiv_of_balanced (dyadic_neg_pow_lt_zero_aux (p + 1))
        (dyadicBall_isBalanced_of_dyadicMeasure_le hmeas_lr.2))
  exact (EquivModDom.ordinalSum_right specialZero_equivModDom_cut B).trans
    ((ordinalSum_ball_negOne_one_equivModDom B).trans
      (by rw [dyadicBall_def]; exact ball_congr_equivModDom hL_eq hR_eq))

/-- Appending `1` to a balanced dyadic ball `dyadicBall m (-1 / 2^p)` shifts its midpoint by
`+1 / 2^(p + 1)` and halves its radius to `-1 / 2^(p + 1)`. -/
theorem dyadicBall_ordinalSum_one (m : Dyadic) (p : ℕ)
    (hbal : IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u})) :
    ((dyadicBall m (-Dyadic.ofIntWithPrec 1 p)).ordinalSum 1 : PGame.{u}).EquivModDom
      (dyadicBall (m + Dyadic.ofIntWithPrec 1 (p + 1)) (-Dyadic.ofIntWithPrec 1 (p + 1))) ∧
    IsBalancedGame (dyadicBall (m + Dyadic.ofIntWithPrec 1 (p + 1))
      (-Dyadic.ofIntWithPrec 1 (p + 1)) : PGame.{u}) := by
  have hm_meas : dyadicMeasure m ≤ p := canonical_radius_grid hbal
  refine ⟨?_, dyadicBall_isBalanced_of_dyadicMeasure_le (dyadic_measure_sub_add_step hm_meas).2⟩
  let r := Dyadic.ofIntWithPrec 1 p; let r' := Dyadic.ofIntWithPrec 1 (p + 1)
  let B : PGame.{u} := dyadicBall m (-r)
  have _ : IsNumeric B := dyadicBall_isNumeric_iff.mpr (dyadic_neg_pow_lt_zero_aux p)
  have hB_eq : B.Equiv (dyadicToPGame m) :=
    dyadicBall_equiv_of_balanced (dyadic_neg_pow_lt_zero_aux p) hbal
  obtain ⟨_, _, hR1, hR2⟩ := dyadicBall_shift_center m p
  have jB : B.RightMoves := by dsimp only [B]; rw [dyadicBall_def, ball_def]; exact PUnit.unit
  refine (ordinalSum_one_equivModDom B).trans ?_
  rw [show (dyadicBall (m + r') (-r') : PGame.{u}) =
      ball (dyadicToPGame m) (dyadicToPGame (m + r)) by rw [dyadicBall_def, hR1, hR2],
    ball_def, equivModDom_iff]
  exact ⟨fun _ ↦ ⟨PUnit.unit, hB_eq.le⟩, fun _ ↦ ⟨PUnit.unit, hB_eq.ge⟩,
    fun _ ↦ ⟨PUnit.unit, le_rfl⟩, fun _ ↦ ⟨jB, le_rfl⟩⟩

/-- Balancedness cannot be dropped from `dyadicBall_ordinalSum_specialZero`: for `m = 1/2` and
`p = 0`, `dyadicBall (1/2) (-1)` is not balanced and
`(dyadicBall (1/2) (-1)).ordinalSum specialZero` has value `0 ≠ 1/2`. -/
theorem not_underline0_on_top_without_balanced :
    let m := Dyadic.ofIntWithPrec 1 1; let p : ℕ := 0
    ¬ IsBalancedGame (dyadicBall m (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) ∧
    ¬ ((dyadicBall m (-Dyadic.ofIntWithPrec 1 p)).ordinalSum specialZero : PGame.{u}).EquivModDom
      (dyadicBall m (-Dyadic.ofIntWithPrec 1 (p + 1))) ∧
    ¬ ((dyadicBall m (-Dyadic.ofIntWithPrec 1 p)).ordinalSum specialZero : PGame.{u}).Equiv
      (dyadicBall m (-Dyadic.ofIntWithPrec 1 (p + 1))) := by
  let m := Dyadic.ofIntWithPrec 1 1; let B : PGame.{u} := dyadicBall m (-Dyadic.ofIntWithPrec 1 0)
  have hnot_bal : ¬ IsBalancedGame B := by
    intro hbal; obtain ⟨a, ha⟩ := dyadic_rat_mul_zpow_of_measure m 0 (canonical_radius_grid hbal)
    have hq : m.toRat = (1 / 2 : ℚ) := by rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; norm_num
    rw [hq, show (-(0 : ℕ) : ℤ) = 0 from rfl, zpow_zero, mul_one] at ha
    have h2z : (2 : ℤ) * a = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * a = 1)
    omega
  have hB_num : IsNumeric B := dyadicBall_isNumeric_iff.mpr (dyadic_neg_pow_lt_zero_aux 0)
  have hB0 : B.Equiv 0 := by
    rw [show B = mk PUnit PUnit (fun _ ↦ dyadicToPGame (m + (-Dyadic.ofIntWithPrec 1 0)))
        (fun _ ↦ dyadicToPGame (m - (-Dyadic.ofIntWithPrec 1 0))) from dyadicBall_def _ _,
      ← dyadicToPGame_zero]
    refine simplicity_dyadic_cut ?_ ?_
      (fun _ _ _ ↦ by rw [dyadicToPGame_zero, birthday_zero]; exact zero_le)
    · rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add, Dyadic.toRat_neg,
        Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
        Dyadic.toRat_zero]; norm_num
    · rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_sub, Dyadic.toRat_neg,
        Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
        Dyadic.toRat_zero]; norm_num
  have hL_lt0 : (B.ordinalSum (-1) : PGame.{u}) < 0 := by
    have _ : IsNumeric (mk B.LeftMoves PUnit B.moveLeft (fun _ ↦ B)) := isNumeric_mk_iff.mpr
      ⟨fun _ _ ↦ IsNumeric.moveLeft_lt B PUnit.unit, fun _ ↦ inferInstance, fun _ ↦ hB_num⟩
    have hlt := IsNumeric.lt_moveRight (mk B.LeftMoves PUnit B.moveLeft (fun _ ↦ B)) PUnit.unit
    rw [moveRight_mk] at hlt
    exact ((ordinalSum_neg_one_equivModDom B).equiv.symm.lt_congr hB0).mp hlt
  have hR_gt0 : (0 : PGame.{u}) < B.ordinalSum 1 := by
    have _ : IsNumeric (mk PUnit B.RightMoves (fun _ ↦ B) B.moveRight) := isNumeric_mk_iff.mpr
      ⟨fun _ _ ↦ IsNumeric.lt_moveRight B PUnit.unit, fun _ ↦ hB_num, fun _ ↦ inferInstance⟩
    have hlt := IsNumeric.moveLeft_lt (mk PUnit B.RightMoves (fun _ ↦ B) B.moveRight) PUnit.unit
    rw [moveLeft_mk] at hlt; exact (hB0.lt_congr (ordinalSum_one_equivModDom B).equiv.symm).mp hlt
  have hsum_eq0 : (B.ordinalSum specialZero : PGame.{u}).Equiv 0 := by
    have hball_eq := equivModDom_equiv ((EquivModDom.ordinalSum_right
      specialZero_equivModDom_cut B).trans (ordinalSum_ball_negOne_one_equivModDom B))
    have hnum_ball : IsNumeric (ball (B.ordinalSum (-1)) (B.ordinalSum 1) : PGame.{u}) :=
      ball_isNumeric_iff.mpr ⟨hL_lt0.trans hR_gt0, inferInstance, inferInstance⟩
    rw [ball_def] at hnum_ball
    exact hball_eq.trans (IsNumeric.equiv_of_fits_minimal_birthday
      (fits_mk_iff.mpr ⟨fun _ ↦ hL_lt0, fun _ ↦ hR_gt0⟩)
      (fun _ _ _ ↦ by rw [birthday_zero]; exact zero_le)).symm
  have hnot_eq : ¬ (B.ordinalSum specialZero : PGame.{u}).Equiv
      (dyadicBall m (-Dyadic.ofIntWithPrec 1 1)) := by
    intro heq
    have hm1 := dyadicBall_equiv_of_balanced (dyadic_neg_pow_lt_zero_aux 1)
      (dyadicBall_isBalanced_of_dyadicMeasure_le (dyadicMeasure_ofIntWithPrec_le 1 1))
    have h0m : (dyadicToPGame (0 : Dyadic) : PGame.{u}).Equiv (dyadicToPGame m) := by
      rw [dyadicToPGame_zero]; exact hsum_eq0.symm.trans (heq.trans hm1)
    have h0_eq_m := congrArg Dyadic.toRat (dyadicToPGame_equiv_iff.mp h0m)
    rw [Dyadic.toRat_zero, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at h0_eq_m
    norm_num at h0_eq_m
  exact ⟨hnot_bal, fun hmod ↦ hnot_eq hmod.equiv, hnot_eq⟩

/-! ### 5. Leaning Towers and Canonical Towers (`LeaningTower`, `canonicalTower`) -/

/-- Concatenation of towers `A ++ B` corresponds to `A.toPGame.ordinalSum B.toPGame` modulo
domination (in fact via structural `Relabelling`). -/
theorem tower_toPGame_append_equivModDom (A B : Tower) :
    (Tower.toPGame (A ++ B) : PGame.{u}).EquivModDom
      ((Tower.toPGame A).ordinalSum (Tower.toPGame B)) := by
  rw [Tower.toPGame_def, Tower.toPGame_def, Tower.toPGame_def, List.map_append]
  exact (Relabelling.listOrdinalSumAppend _ _).equivModDom

private theorem list_replicate_succ_append {α : Type*} (k : ℕ) (x : α) :
    List.replicate (k + 1) x = List.replicate k x ++ [x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [List.replicate_succ, ih]
    rw [← List.cons_append, ← List.replicate_succ]

private theorem tower_append_replicate_specialZero {z : Dyadic} {B : Tower} {p₀ : ℕ}
    (hp₀ : dyadicMeasure z ≤ p₀)
    (hB : (Tower.toPGame B : PGame.{u}).EquivModDom (dyadicBall z (-Dyadic.ofIntWithPrec 1 p₀))) :
    ∀ k : ℕ, (Tower.toPGame (B ++ List.replicate k ⟨1, 1⟩) : PGame.{u}).EquivModDom
      (dyadicBall z (-Dyadic.ofIntWithPrec 1 (p₀ + k)))
  | 0 => by simpa using hB
  | k + 1 => by
    rw [list_replicate_succ_append, ← List.append_assoc]
    have h1 := tower_toPGame_append_equivModDom (B ++ List.replicate k ⟨1, 1⟩) [⟨1, 1⟩]
    have h2 := EquivModDom.ordinalSum_left (tower_append_replicate_specialZero hp₀ hB k)
      (Tower.toPGame [⟨1, 1⟩])
    rw [Tower.toPGame_singleton, ← specialZero_eq_story] at h2
    exact h1.trans (h2.trans (dyadicBall_ordinalSum_specialZero.{u} z (p₀ + k)
      (dyadicBall_isBalanced_of_dyadicMeasure_le (hp₀.trans (Nat.le_add_right p₀ k)))).1)

private theorem story_one_zero_equivModDom :
    (Story.toPGame ⟨1, 0⟩ : PGame.{u}).EquivModDom 1 := by
  rw [Story.toPGame_def, natToPGame_one, natToPGame_zero, PGame.neg_zero]
  exact (Relabelling.addZero 1).equivModDom

private theorem zero_tower_spec : ∃ T : Tower, T ≠ [] ∧
    (Tower.toPGame T : PGame.{u}).EquivModDom (dyadicBall 0 (canonicalRadius 0)) ∧
    (Tower.toPGame T : PGame.{u}).Equiv (dyadicToPGame 0) ∧ (∀ s ∈ T, 0 ≤ s.value) ∧
    (∀ i : Fin T.length, T[i] = ⟨1, 1⟩ ∨ T[i] = ⟨1, 0⟩ ∨
      (i.1 = 0 ∧ ∃ k : ℕ, 0 < k ∧ T[i] = ⟨k + 1, 1⟩)) := by
  refine ⟨[⟨1, 1⟩], by simp, ?_, ?_, ?_, fun i ↦ Or.inl (by simp [Fin.eq_zero i])⟩
  · rw [Tower.toPGame_singleton, ← specialZero_eq_story, canonicalRadius_eq_neg_pow,
      dyadicMeasure_zero, neg_pow_zero_eq_neg_one]; exact specialZero_equivModDom_dyadicBall
  · rw [Tower.toPGame_singleton, ← specialZero_eq_story, dyadicToPGame_zero]
    exact specialZero_equiv
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; rw [Story.value_def]; decide

private theorem leaningTower_strong_aux (m : ℕ) :
    ∀ d : Dyadic, dyadicMeasure d ≤ m → 0 ≤ d → ∃ T : Tower, T ≠ [] ∧
      (Tower.toPGame T : PGame.{u}).EquivModDom (dyadicBall d (canonicalRadius d)) ∧
      (Tower.toPGame T : PGame.{u}).Equiv (dyadicToPGame d) ∧ (∀ s ∈ T, 0 ≤ s.value) ∧
      (∀ i : Fin T.length, T[i] = ⟨1, 1⟩ ∨ T[i] = ⟨1, 0⟩ ∨
        (i.1 = 0 ∧ ∃ k : ℕ, 0 < k ∧ T[i] = ⟨k + 1, 1⟩)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro d hm hd; cases d with
    | zero => rw [Dyadic.zero_eq]; exact zero_tower_spec
    | ofOdd a j ha =>
      by_cases hj : j ≤ 0
      · let n : ℤ := a * 2 ^ (-j).toNat
        have hn_eq : Dyadic.ofOdd a j ha = (n : Dyadic) :=
          dyadic_ofOdd_nonpos_eq_intCast a j ha hj
        have hn0 : 0 ≤ n := by
          have hq := Dyadic.toRat_le_toRat_iff.mpr hd
          rw [hn_eq, Dyadic.toRat_zero, Dyadic.toRat_intCast] at hq; exact_mod_cast hq
        rcases eq_or_lt_of_le hn0 with hn_zero | hn_pos
        · rw [show Dyadic.ofOdd a j ha = 0 by rw [hn_eq, ← hn_zero]; rfl]; exact zero_tower_spec
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < k ∧ n = (k : ℤ) := ⟨n.toNat, by omega, by omega⟩
          refine ⟨[⟨k + 1, 1⟩], by simp, ?_, ?_, ?_,
            fun i ↦ Or.inr (Or.inr ⟨by simp [Fin.eq_zero i], k, hk.1, by simp [Fin.eq_zero i]⟩)⟩
          · have hmod := story_equivModDom_ball_int.{u} ⟨k + 1, 1⟩ (Nat.succ_pos k) Nat.zero_lt_one
            have hv : (⟨k + 1, 1⟩ : Story).value = n := by rw [Story.value_def]; dsimp; omega
            have hrad : canonicalRadius (Dyadic.ofOdd a j ha) = -1 := by
              rw [canonicalRadius_def, hn_eq, dyadicMeasure_intCast]; simp
            have hball : dyadicBall (Dyadic.ofOdd a j ha) (canonicalRadius (Dyadic.ofOdd a j ha)) =
                ball (intToPGame (n - 1)) (intToPGame (n + 1)) := by
              rw [hrad, hn_eq, dyadicBall_def, ← dyadicToPGame_intCast (n - 1),
                ← dyadicToPGame_intCast (n + 1)]
              congr 2 <;> · rw [← Dyadic.toRat_inj]; simp only [Dyadic.toRat_add, Dyadic.toRat_sub,
                Dyadic.toRat_neg, Dyadic.toRat_intCast, dyadic_toRat_one_aux]; push_cast; ring
            rw [hv] at hmod; rw [Tower.toPGame_singleton, hball]; exact hmod
          · rw [Tower.toPGame_singleton, hn_eq, dyadicToPGame_intCast]
            refine (Story.toPGame_equiv_intToPGame ⟨k + 1, 1⟩).trans ?_
            rw [Story.value_def, intToPGame_equiv_iff]; dsimp; omega
          · intro s hs; simp only [List.mem_singleton] at hs; subst hs
            rw [Story.value_def]; dsimp; omega
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, j = (q + 1 : ℕ) := ⟨(j - 1).toNat, by omega⟩
        subst hq; rcases m with _ | m'
        · simp only [dyadicMeasure] at hm; omega
        · have ha_pos : 0 < a := by
            have hqr := Dyadic.toRat_lt_toRat_iff.mpr (lt_of_le_of_ne hd (fun h0 ↦ by
              have := congrArg Dyadic.toRat h0.symm
              rw [Dyadic.toRat_zero, Dyadic.toRat_ofOdd_eq_mul_two_pow] at this
              rcases mul_eq_zero.mp this with ha0 | hp0
              · exact absurd (by exact_mod_cast ha0 : a = 0) (by omega)
              · exact (zpow_pos (by norm_num) _).ne' hp0))
            rw [Dyadic.toRat_zero, Dyadic.toRat_ofOdd_eq_mul_two_pow] at hqr
            exact_mod_cast pos_of_mul_pos_left hqr (zpow_pos (by norm_num) _).le
          let z := Dyadic.ofIntWithPrec ((a - 1) / 2) q
          have hz_nonneg : 0 ≤ z := by
            rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_zero,
              Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
            exact mul_nonneg (by exact_mod_cast show (0 : ℤ) ≤ (a - 1) / 2 by omega)
              (zpow_pos (by norm_num) _).le
          obtain ⟨Tz, _, hTz_ball, _, hTz_nonneg, hTz_form⟩ := ih m' (Nat.lt_succ_self m') z
            ((dyadicMeasure_ofIntWithPrec_le _ q).trans (by simp only [dyadicMeasure] at hm; omega))
            hz_nonneg
          let r : ℕ := q - dyadicMeasure z
          have hT1_ball : (Tower.toPGame (Tz ++ List.replicate r (⟨1, 1⟩ : Story)) :
              PGame.{u}).EquivModDom (dyadicBall z (-Dyadic.ofIntWithPrec 1 q)) := by
            have hTz_ball' : (Tower.toPGame Tz : PGame.{u}).EquivModDom
                (dyadicBall z (-Dyadic.ofIntWithPrec 1 (dyadicMeasure z))) := by
              rwa [← canonicalRadius_eq_neg_pow z]
            rw [← Nat.add_sub_of_le (dyadicMeasure_ofIntWithPrec_le _ q)]
            exact tower_append_replicate_specialZero le_rfl hTz_ball' r
          have hrad : -Dyadic.ofIntWithPrec 1 (q + 1) =
              canonicalRadius (Dyadic.ofOdd a (q + 1 : ℕ) ha) := by
            rw [canonicalRadius_eq_neg_pow, dyadicMeasure_ofOdd]; rfl
          have hT_ball : (Tower.toPGame (Tz ++ List.replicate r (⟨1, 1⟩ : Story) ++ [⟨1, 0⟩]) :
              PGame.{u}).EquivModDom (dyadicBall (Dyadic.ofOdd a (q + 1 : ℕ) ha)
                (canonicalRadius (Dyadic.ofOdd a (q + 1 : ℕ) ha))) := by
            have h1s : (Tower.toPGame [⟨1, 0⟩] : PGame.{u}).EquivModDom 1 := by
              rw [Tower.toPGame_singleton]; exact story_one_zero_equivModDom
            have hstep := (dyadicBall_ordinalSum_one.{u} z q
              (dyadicBall_isBalanced_of_dyadicMeasure_le (dyadicMeasure_ofIntWithPrec_le _ q))).1
            have hz_add : z + Dyadic.ofIntWithPrec 1 (q + 1) = Dyadic.ofOdd a (q + 1 : ℕ) ha := by
              rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
                Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow]
              have hpow : (2 : ℚ) ^ (-(q : ℤ)) = 2 * (2 : ℚ) ^ (-((q + 1 : ℕ) : ℤ)) := by
                rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
              have h2d : (2 : ℚ) * (((a - 1) / 2 : ℤ) : ℚ) = ((a - 1 : ℤ) : ℚ) := by
                exact_mod_cast show 2 * ((a - 1) / 2) = a - 1 by omega
              rw [hpow, ← mul_assoc, mul_comm (((a - 1) / 2 : ℤ) : ℚ) 2, h2d]; push_cast; ring
            rw [hz_add, hrad] at hstep
            exact (tower_toPGame_append_equivModDom _ [⟨1, 0⟩]).trans
              ((EquivModDom.ordinalSum_congr hT1_ball h1s).trans hstep)
          have hT_eq : (Tower.toPGame (Tz ++ List.replicate r (⟨1, 1⟩ : Story) ++ [⟨1, 0⟩]) :
              PGame.{u}).Equiv (dyadicToPGame (Dyadic.ofOdd a (q + 1 : ℕ) ha)) := by
            have hT_ball' := hT_ball; rw [← hrad] at hT_ball'
            rw [canonical_dyadic_eq_dyadicBall.{u} a q ha]; exact hT_ball'.equiv
          refine ⟨Tz ++ List.replicate r (⟨1, 1⟩ : Story) ++ [⟨1, 0⟩], by simp, hT_ball, hT_eq,
            ?_, ?_⟩
          · intro s hs; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
            rcases hs with (hsTz | ⟨_, rfl⟩) | rfl <;> [exact hTz_nonneg s hsTz; decide; decide]
          · intro i
            have hlen1 : (Tz ++ List.replicate r (⟨1, 1⟩ : Story)).length = Tz.length + r := by
              simp [List.length_append, List.length_replicate]
            by_cases hi1 : i.1 < Tz.length
            · have hget : (Tz ++ List.replicate r (⟨1, 1⟩ : Story) ++ [⟨1, 0⟩])[i] = Tz[i.1] := by
                simp only [Fin.getElem_fin]
                rw [List.getElem_append_left (by rw [hlen1]; omega), List.getElem_append_left hi1]
              rcases hTz_form ⟨i.1, hi1⟩ with h11 | h10 | ⟨hi0, k, hk, hk1⟩ <;>
                [exact Or.inl (hget.trans h11); exact Or.inr (Or.inl (hget.trans h10));
                  exact Or.inr (Or.inr ⟨hi0, k, hk, hget.trans hk1⟩)]
            · by_cases hi2 : i.1 < Tz.length + r
              · refine Or.inl ?_; simp only [Fin.getElem_fin]
                rw [List.getElem_append_left (by rw [hlen1]; exact hi2),
                  List.getElem_append_right (Nat.le_of_not_lt hi1)]; simp [List.getElem_replicate]
              · refine Or.inr (Or.inl ?_); simp only [Fin.getElem_fin]
                rw [List.getElem_append_right (by rw [hlen1]; omega)]; simp

/-- **Strong Leaning Tower theorem:** for every non-negative dyadic rational `d ≥ 0`, there
exists a nonempty tower `T` equivalent modulo domination to `dyadicBall d (canonicalRadius d)`
whose stories are all non-negative and of the form `⟨1, 1⟩`, `⟨1, 0⟩`, or (at index `0` only)
`⟨k + 1, 1⟩` with `0 < k`. -/
theorem leaningTower_strong (d : Dyadic) (hd : 0 ≤ d) : ∃ T : Tower, T ≠ [] ∧
    (Tower.toPGame T : PGame.{u}).EquivModDom (dyadicBall d (canonicalRadius d)) ∧
    (Tower.toPGame T : PGame.{u}).Equiv (dyadicToPGame d) ∧ (∀ s ∈ T, 0 ≤ s.value) ∧
    (∀ i : Fin T.length, T[i] = ⟨1, 1⟩ ∨ T[i] = ⟨1, 0⟩ ∨
      (i.1 = 0 ∧ ∃ k : ℕ, 0 < k ∧ T[i] = ⟨k + 1, 1⟩)) :=
  leaningTower_strong_aux (dyadicMeasure d) d le_rfl hd

/-- **Leaning Tower theorem:** for every dyadic rational `x ≥ 0`, there exists a nonempty tower
`T` of value `x` in which every story has non-negative value. -/
theorem leaningTower (x : Dyadic) (hx : 0 ≤ x) : ∃ T : Tower, T ≠ [] ∧
    (Tower.toPGame T : PGame.{u}).Equiv (dyadicToPGame x) ∧ ∀ s ∈ T, 0 ≤ s.value := by
  obtain ⟨T, hne, _, heq, hnonneg, _⟩ := leaningTower_strong x hx; exact ⟨T, hne, heq, hnonneg⟩

/-- **Canonical Leaning Tower representation:** for every positive non-integer dyadic rational `x`
(`0 < x` and `0 < dyadicMeasure x`), there exists a nonempty tower `T` equivalent modulo
domination to `dyadicToPGame x` whose stories are `⟨1, 1⟩` (`\underline{0}`), `⟨1, 0⟩` (`1`), or
(at bottom index `0` only) `⟨k + 1, 1⟩` (`\underline{k}`, `k > 0`). -/
theorem canonicalTower (x : Dyadic) (hx : 0 < x) (hmeas : 0 < dyadicMeasure x) :
    ∃ T : Tower, T ≠ [] ∧ (Tower.toPGame T : PGame.{u}).EquivModDom (dyadicToPGame x) ∧
      ∀ i : Fin T.length, T[i] = ⟨1, 1⟩ ∨ T[i] = ⟨1, 0⟩ ∨
        (i.1 = 0 ∧ ∃ k : ℕ, 0 < k ∧ T[i] = ⟨k + 1, 1⟩ ∧
          (T[i].toPGame : PGame.{u}).EquivModDom (specialInt k)) := by
  obtain ⟨T, hne, hball, _, _, hform⟩ := leaningTower_strong x hx.le
  have hcan : (dyadicToPGame x : PGame.{u}) = dyadicBall x (canonicalRadius x) := by
    cases x with
    | zero => simp [dyadicMeasure] at hmeas
    | ofOdd n j hn =>
      by_cases hj : j ≤ 0
      · have h0 : dyadicMeasure (Dyadic.ofOdd n j hn) = 0 := by
          change j.toNat = 0; exact Int.toNat_of_nonpos hj
        omega
      · obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = (q + 1 : ℕ) := ⟨(j - 1).toNat, by omega⟩
        rw [canonicalRadius_eq_neg_pow, dyadicMeasure_ofOdd]
        exact canonical_dyadic_eq_dyadicBall n q hn
  rw [← hcan] at hball; refine ⟨T, hne, hball, fun i ↦ ?_⟩
  rcases hform i with h11 | h10 | ⟨hi0, k, hk, hk1⟩
  · exact Or.inl h11
  · exact Or.inr (Or.inl h10)
  · refine Or.inr (Or.inr ⟨hi0, k, hk, hk1, ?_⟩)
    rw [hk1, show (k : ℤ) = (⟨k + 1, 1⟩ : Story).value by rw [Story.value_def]; dsimp only; omega]
    exact story_equivModDom_specialInt ⟨k + 1, 1⟩ (Nat.succ_pos k) Nat.zero_lt_one

/-- Witness showing `0 < x` cannot be omitted in `canonicalTower`: for `x = -1 / 2`, no tower
from `⟨1, 1⟩`, `⟨1, 0⟩`, and `⟨k + 1, 1⟩` (`0 < k`) can equal `dyadicToPGame x`. -/
theorem not_canonicalTower_of_neg : let x : Dyadic := -Dyadic.ofIntWithPrec 1 1
    x < 0 ∧ 0 < dyadicMeasure x ∧
      ¬ ∃ T : Tower, (Tower.toPGame T : PGame.{u}).Equiv (dyadicToPGame x) ∧
        ∀ s ∈ T, s = ⟨1, 1⟩ ∨ s = ⟨1, 0⟩ ∨ ∃ k : ℕ, 0 < k ∧ s = ⟨k + 1, 1⟩ := by
  refine ⟨dyadic_neg_pow_lt_zero_aux 1, ?_, ?_⟩
  · rw [show -Dyadic.ofIntWithPrec 1 1 = Dyadic.ofOdd (-1) 1 (by omega) by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
        Dyadic.toRat_ofOdd_eq_mul_two_pow]; norm_num, dyadicMeasure_ofOdd]; decide
  · rintro ⟨T, heq, hform⟩
    have hnonneg : (0 : PGame.{u}) ≤ Tower.toPGame T := by
      refine tower_toPGame_nonneg_of_forall_nonneg fun s hs ↦ ?_
      rcases hform s hs with rfl | rfl | ⟨k, _, rfl⟩ <;>
        [decide; decide; (rw [Story.value_def]; dsimp; omega)]
    have hlt : (Tower.toPGame T : PGame.{u}) < 0 := by
      have h0 : (dyadicToPGame (-Dyadic.ofIntWithPrec 1 1) : PGame.{u}) < 0 := by
        rw [← dyadicToPGame_zero]; exact dyadicToPGame_lt_iff.mpr (dyadic_neg_pow_lt_zero_aux 1)
      exact (heq.symm.lt_congr (PGame.Equiv.refl 0)).mp h0
    exact hlt.not_ge hnonneg

/-! ### 6. Figure 4 Benchmarks and Hackenbush Stalk Comparison -/

private theorem tower_step_one {T : Tower} {m : Dyadic} {p : ℕ} (hm : dyadicMeasure m ≤ p)
    (hT : (Tower.toPGame T : PGame.{u}).EquivModDom (dyadicBall m (-Dyadic.ofIntWithPrec 1 p))) :
    (Tower.toPGame (T ++ [⟨1, 0⟩]) : PGame.{u}).EquivModDom
      (dyadicBall (m + Dyadic.ofIntWithPrec 1 (p + 1)) (-Dyadic.ofIntWithPrec 1 (p + 1))) := by
  have h1s : (Tower.toPGame [⟨1, 0⟩] : PGame.{u}).EquivModDom 1 := by
    rw [Tower.toPGame_singleton]; exact story_one_zero_equivModDom
  exact (tower_toPGame_append_equivModDom T [⟨1, 0⟩]).trans
    ((EquivModDom.ordinalSum_congr hT h1s).trans
      (dyadicBall_ordinalSum_one m p (dyadicBall_isBalanced_of_dyadicMeasure_le hm)).1)

private theorem tower_step_zero {T : Tower} {m : Dyadic} {p : ℕ} (hm : dyadicMeasure m ≤ p)
    (hT : (Tower.toPGame T : PGame.{u}).EquivModDom (dyadicBall m (-Dyadic.ofIntWithPrec 1 p))) :
    (Tower.toPGame (T ++ [⟨1, 1⟩]) : PGame.{u}).EquivModDom
      (dyadicBall m (-Dyadic.ofIntWithPrec 1 (p + 1))) := by
  have h0s : (Tower.toPGame [⟨1, 1⟩] : PGame.{u}).EquivModDom specialZero := by
    rw [Tower.toPGame_singleton, ← specialZero_eq_story]
  exact (tower_toPGame_append_equivModDom T [⟨1, 1⟩]).trans
    ((EquivModDom.ordinalSum_congr hT h0s).trans
      (dyadicBall_ordinalSum_specialZero m p (dyadicBall_isBalanced_of_dyadicMeasure_le hm)).1)

/-- Left tower of Figure 4 (`fig:AllPositiveTower`): `[⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩]`,
representing `\underline{0} : \underline{0} : \underline{0} : 1` of value `1 / 8`. -/
def figOneEighthTower : Tower := [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩]

/-- Definitional unfolding of `figOneEighthTower`. -/
theorem figOneEighthTower_def : figOneEighthTower = [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩] := rfl

private theorem fig_ball_start : (Tower.toPGame [⟨1, 1⟩] : PGame.{u}).EquivModDom
    (dyadicBall 0 (-Dyadic.ofIntWithPrec 1 (0 : ℕ))) := by
  rw [Tower.toPGame_singleton, ← specialZero_eq_story, neg_pow_zero_eq_neg_one]
  exact specialZero_equivModDom_dyadicBall

private theorem fig_dyadicBall_toPGame (n : ℤ) (q : ℕ) (p : ℤ) (hp : p = ((q + 1 : ℕ) : ℤ))
    (hn : n % 2 = 1) :
    (dyadicBall (Dyadic.ofIntWithPrec n p) (-Dyadic.ofIntWithPrec 1 p) : PGame.{u}) =
      dyadicToPGame (Dyadic.ofIntWithPrec n p) := by
  subst hp
  rw [show Dyadic.ofIntWithPrec n ((q + 1 : ℕ) : ℤ) = Dyadic.ofOdd n (q + 1 : ℕ) hn by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofOdd_eq_mul_two_pow]]
  exact (canonical_dyadic_eq_dyadicBall n q hn).symm

/-- Figure 4 (left): `figOneEighthTower` is equivalent modulo domination (hence Conway-equivalent)
to `dyadicToPGame (1 / 8)`. -/
theorem figOneEighthTower_equiv : (Tower.toPGame figOneEighthTower : PGame.{u}).EquivModDom
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 3)) ∧
    (Tower.toPGame figOneEighthTower : PGame.{u}).Equiv
      (dyadicToPGame (Dyadic.ofIntWithPrec 1 3)) := by
  have hfull := tower_step_one (by rw [dyadicMeasure_zero]; exact Nat.zero_le 2)
    (tower_step_zero (by rw [dyadicMeasure_zero]; exact Nat.zero_le 1)
      (tower_step_zero (by rw [dyadicMeasure_zero]) fig_ball_start.{u}))
  change (Tower.toPGame figOneEighthTower : PGame.{u}).EquivModDom
    (dyadicBall (0 + Dyadic.ofIntWithPrec 1 3) (-Dyadic.ofIntWithPrec 1 3)) at hfull
  rw [zero_add, fig_dyadicBall_toPGame 1 2 3 rfl (by omega)] at hfull; exact ⟨hfull, hfull.equiv⟩

/-- Right tower of Figure 4 (`fig:AllPositiveTower`):
`[⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩]`, representing
`\underline{0} : 1 : 1 : \underline{0} : 1` of value `13 / 16`. -/
def figThirteenSixteenthsTower : Tower := [⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩]

/-- Definitional unfolding of `figThirteenSixteenthsTower`. -/
theorem figThirteenSixteenthsTower_def :
    figThirteenSixteenthsTower = [⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩] := rfl

private theorem fig_ofIntWithPrec_add (a₁ a₂ c p₁ p₂ p₃ : ℤ)
    (h : (a₁ : ℚ) * (2 : ℚ) ^ (-p₁) + (a₂ : ℚ) * (2 : ℚ) ^ (-p₂) =
      (c : ℚ) * (2 : ℚ) ^ (-p₃)) :
    Dyadic.ofIntWithPrec a₁ p₁ + Dyadic.ofIntWithPrec a₂ p₂ = Dyadic.ofIntWithPrec c p₃ := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; exact h

/-- Figure 4 (right): `figThirteenSixteenthsTower` is equivalent modulo domination (hence
Conway-equivalent) to `dyadicToPGame (13 / 16)`. -/
theorem figThirteenSixteenthsTower_equiv :
    (Tower.toPGame figThirteenSixteenthsTower : PGame.{u}).EquivModDom
      (dyadicToPGame (Dyadic.ofIntWithPrec 13 4)) ∧
    (Tower.toPGame figThirteenSixteenthsTower : PGame.{u}).Equiv
      (dyadicToPGame (Dyadic.ofIntWithPrec 13 4)) := by
  have h2 := tower_step_one (by rw [dyadicMeasure_zero]) fig_ball_start.{u}; rw [zero_add] at h2
  have h3 := tower_step_one (dyadicMeasure_ofIntWithPrec_le 1 1) h2
  change (Tower.toPGame [⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩] : PGame.{u}).EquivModDom
    (dyadicBall (Dyadic.ofIntWithPrec 1 1 + Dyadic.ofIntWithPrec 1 2)
      (-Dyadic.ofIntWithPrec 1 2)) at h3
  rw [fig_ofIntWithPrec_add 1 1 3 1 2 2 (by norm_num)] at h3
  have h5 := tower_step_one ((dyadicMeasure_ofIntWithPrec_le 3 2).trans (Nat.le_succ 2))
    (tower_step_zero (dyadicMeasure_ofIntWithPrec_le 3 2) h3)
  change (Tower.toPGame figThirteenSixteenthsTower : PGame.{u}).EquivModDom
    (dyadicBall (Dyadic.ofIntWithPrec 3 2 + Dyadic.ofIntWithPrec 1 4)
      (-Dyadic.ofIntWithPrec 1 4)) at h5
  rw [fig_ofIntWithPrec_add 3 1 13 2 4 4 (by norm_num),
    fig_dyadicBall_toPGame 13 3 4 rfl (by omega)] at h5; exact ⟨h5, h5.equiv⟩

/-- Color sequence associated with a single story `s` (blue bricks followed by red bricks). -/
def storyColors (s : Story) : List HackenbushColor :=
  List.replicate s.blue .blue ++ List.replicate s.red .red

/-- Definitional unfolding of `storyColors`. -/
theorem storyColors_def (s : Story) :
    storyColors s = List.replicate s.blue .blue ++ List.replicate s.red .red := rfl

/-- Color sequence associated with a tower `T` from bottom (`head`) to top (`last`). -/
def towerColors (T : Tower) : List HackenbushColor := (T.map storyColors).flatten

/-- Definitional unfolding of `towerColors`. -/
theorem towerColors_def (T : Tower) : towerColors T = (T.map storyColors).flatten := rfl

/-- Rooted path edge list starting at vertex `v` with successive edge colors `cs`. -/
def stalkEdgesFrom (v : ℕ) : List HackenbushColor → List HackenbushEdge
  | [] => []
  | c :: cs => ⟨v, v + 1, c⟩ :: stalkEdgesFrom (v + 1) cs

/-- Definitional unfolding of `stalkEdgesFrom` on `[]`. -/
theorem stalkEdgesFrom_nil (v : ℕ) : stalkEdgesFrom v [] = [] := rfl

/-- Recursive unfolding of `stalkEdgesFrom` on `c :: cs`. -/
theorem stalkEdgesFrom_cons (v : ℕ) (c : HackenbushColor) (cs : List HackenbushColor) :
    stalkEdgesFrom v (c :: cs) = ⟨v, v + 1, c⟩ :: stalkEdgesFrom (v + 1) cs := rfl

/-- Blue-Red Hackenbush stalk graph associated with a tower `T` rooted at vertex `0`. -/
def stalkGraph (T : Tower) : HackenbushGraph := ⟨stalkEdgesFrom 0 (towerColors T)⟩

/-- Definitional unfolding of `stalkGraph`. -/
theorem stalkGraph_def (T : Tower) : stalkGraph T = ⟨stalkEdgesFrom 0 (towerColors T)⟩ := rfl

private theorem stalkEdgesFrom_length (v : ℕ) : ∀ cs : List HackenbushColor,
    (stalkEdgesFrom v cs).length = cs.length
  | [] => rfl
  | _ :: cs => by
    simp only [stalkEdgesFrom_cons, List.length_cons, stalkEdgesFrom_length (v + 1) cs]

private theorem stalkEdgesFrom_getElem : ∀ (v : ℕ) (cs : List HackenbushColor) (i : ℕ)
    (hi : i < (stalkEdgesFrom v cs).length), (stalkEdgesFrom v cs)[i] =
      ⟨v + i, v + i + 1, cs[i]'(by rwa [← stalkEdgesFrom_length v cs])⟩
  | _, [], _, hi => by simp [stalkEdgesFrom_nil] at hi
  | v, _ :: _, 0, _ => by simp [stalkEdgesFrom_cons]
  | v, _ :: cs, i + 1, hi => by
    simp only [stalkEdgesFrom_cons, List.getElem_cons_succ]
    rw [stalkEdgesFrom_getElem (v + 1) cs i (by simpa [stalkEdgesFrom_cons] using hi)]
    congr 1 <;> omega

private theorem stalkEdgesFrom_color_eq {cs : List HackenbushColor} {i : ℕ}
    (hi : i < (stalkEdgesFrom 0 cs).length) :
    ((stalkEdgesFrom 0 cs)[i]'hi).color = cs[i]'(by rwa [← stalkEdgesFrom_length 0 cs]) := by
  rw [stalkEdgesFrom_getElem 0 cs i hi]

private theorem stalkEdgesFrom_append : ∀ (v : ℕ) (cs₁ cs₂ : List HackenbushColor),
    stalkEdgesFrom v (cs₁ ++ cs₂) = stalkEdgesFrom v cs₁ ++ stalkEdgesFrom (v + cs₁.length) cs₂
  | _, [], _ => by simp [stalkEdgesFrom_nil]
  | v, c :: cs₁, cs₂ => by
    simp only [stalkEdgesFrom_cons, List.cons_append, List.length_cons,
      stalkEdgesFrom_append (v + 1) cs₁ cs₂]
    rw [show v + 1 + cs₁.length = v + (cs₁.length + 1) by omega]

private theorem stalkEdgesFrom_mem_bounds : ∀ {v : ℕ} {cs : List HackenbushColor}
    {e : HackenbushEdge}, e ∈ stalkEdgesFrom v cs →
      v ≤ e.src ∧ e.dst = e.src + 1 ∧ e.dst ≤ v + cs.length
  | _, [], _, he => by simp [stalkEdgesFrom_nil] at he
  | v, c :: cs, e, he => by
    rw [stalkEdgesFrom_cons] at he; rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨le_rfl, rfl, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := stalkEdgesFrom_mem_bounds he'; exact ⟨by omega, h2, by simp; omega⟩

private theorem stalkEdgesFrom_reachable_le (cs : List HackenbushColor) {w : ℕ}
    (hw : w ≤ cs.length) : HackenbushGraph.Reachable (stalkEdgesFrom 0 cs) w := by
  induction w with
  | zero => exact HackenbushGraph.reachable_zero _
  | succ w ih =>
    have hw' : w < (stalkEdgesFrom 0 cs).length := by rw [stalkEdgesFrom_length]; omega
    refine Relation.ReflTransGen.tail (ih (by omega)) ⟨⟨w, w + 1, cs[w]⟩, ?_, Or.inl ⟨rfl, rfl⟩⟩
    have hmem : (stalkEdgesFrom 0 cs)[w]'hw' ∈ stalkEdgesFrom 0 cs := List.getElem_mem hw'
    rwa [stalkEdgesFrom_getElem 0 cs w hw', Nat.zero_add] at hmem

private theorem reachable_append_left_edges {l₁ l₂ : List HackenbushEdge} {v : ℕ}
    (h : HackenbushGraph.Reachable l₁ v) : HackenbushGraph.Reachable (l₁ ++ l₂) v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    rcases huv with ⟨e, he, dir⟩
    exact Relation.ReflTransGen.tail ih ⟨e, List.mem_append_left l₂ he, dir⟩

private theorem reachable_invariant_edges {edges : List HackenbushEdge} (P : ℕ → Prop) (h0 : P 0)
    (hstep : ∀ e ∈ edges, (P e.src → P e.dst) ∧ (P e.dst → P e.src)) {v : ℕ}
    (hv : HackenbushGraph.Reachable edges v) : P v := by
  induction hv with
  | refl => exact h0
  | tail _ huv ih =>
    rcases huv with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      [exact (hstep e he).1 ih; exact (hstep e he).2 ih]

private theorem prune_stalkEdgesFrom_eraseIdx (cs : List HackenbushColor) (k : ℕ)
    (hk : k < cs.length) :
    HackenbushGraph.prune ((stalkEdgesFrom 0 cs).eraseIdx k) = stalkEdgesFrom 0 (cs.take k) := by
  classical
  have htake_len : (cs.take k).length = k := List.length_take_of_le hk.le
  have hsplit_edges : stalkEdgesFrom 0 cs = stalkEdgesFrom 0 (cs.take k) ++
      (⟨k, k + 1, cs[k]⟩ :: stalkEdgesFrom (k + 1) (cs.drop (k + 1))) := by
    conv_lhs => rw [← List.take_append_drop k cs, List.drop_eq_getElem_cons hk]
    rw [stalkEdgesFrom_append, Nat.zero_add, htake_len, stalkEdgesFrom_cons]
  have herase : (stalkEdgesFrom 0 cs).eraseIdx k =
      stalkEdgesFrom 0 (cs.take k) ++ stalkEdgesFrom (k + 1) (cs.drop (k + 1)) := by
    rw [hsplit_edges, List.eraseIdx_append_of_length_le (by rw [stalkEdgesFrom_length, htake_len]),
      stalkEdgesFrom_length, htake_len, Nat.sub_self, List.eraseIdx_zero, List.tail_cons]
  rw [herase, HackenbushGraph.prune_eq_filter_reachable, List.filter_append]
  have hle_k : ∀ v, HackenbushGraph.Reachable
      (stalkEdgesFrom 0 (cs.take k) ++ stalkEdgesFrom (k + 1) (cs.drop (k + 1))) v → v ≤ k := by
    intro v hv; refine reachable_invariant_edges (· ≤ k) (Nat.zero_le k) (fun e he ↦ ?_) hv
    rcases List.mem_append.mp he with he1 | he2
    · obtain ⟨_, _, h3⟩ := stalkEdgesFrom_mem_bounds he1; rw [Nat.zero_add, htake_len] at h3
      exact ⟨fun _ ↦ h3, fun _ ↦ by omega⟩
    · obtain ⟨h1, _, _⟩ := stalkEdgesFrom_mem_bounds he2; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hnil : (stalkEdgesFrom (k + 1) (cs.drop (k + 1))).filter (fun e ↦ decide
      (HackenbushGraph.Reachable (stalkEdgesFrom 0 (cs.take k) ++
          stalkEdgesFrom (k + 1) (cs.drop (k + 1))) e.src ∧
        HackenbushGraph.Reachable (stalkEdgesFrom 0 (cs.take k) ++
          stalkEdgesFrom (k + 1) (cs.drop (k + 1))) e.dst)) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; obtain ⟨h1, _, _⟩ := stalkEdgesFrom_mem_bounds he
    simp only [decide_eq_true_eq, not_and]; intro hsrc _; have := hle_k _ hsrc; omega
  rw [hnil, List.append_nil, List.filter_eq_self]; intro e he
  obtain ⟨_, _, h3⟩ := stalkEdgesFrom_mem_bounds he; rw [Nat.zero_add, htake_len] at h3
  simp only [decide_eq_true_eq]
  have hr : ∀ w ≤ k, HackenbushGraph.Reachable (stalkEdgesFrom 0 (cs.take k) ++
      stalkEdgesFrom (k + 1) (cs.drop (k + 1))) w := fun w hw ↦
    reachable_append_left_edges (stalkEdgesFrom_reachable_le (cs.take k) (by rw [htake_len]; omega))
  exact ⟨hr _ (by omega), hr _ h3⟩

private def relabellingOfEq' {a b : PGame.{u}} (h : a = b) : Relabelling a b :=
  h ▸ Relabelling.refl a

private abbrev stalkMk (edges : List HackenbushEdge) : PGame.{u} :=
  PGame.mk (ULift.{u} { i : Fin edges.length // edges[i].color = .blue })
    (ULift.{u} { j : Fin edges.length // edges[j].color = .red })
    (fun i ↦ HackenbushGraph.edgesToPGame (HackenbushGraph.prune (edges.eraseIdx i.down.1)))
    (fun j ↦ HackenbushGraph.edgesToPGame (HackenbushGraph.prune (edges.eraseIdx j.down.1)))

private def stalkMkLeftEquiv (e : List HackenbushEdge) :
    (stalkMk.{u} e).LeftMoves ≃ ULift.{u} { i : Fin e.length // e[i].color = .blue } :=
  Equiv.refl _

private def stalkMkRightEquiv (e : List HackenbushEdge) :
    (stalkMk.{u} e).RightMoves ≃ ULift.{u} { j : Fin e.length // e[j].color = .red } :=
  Equiv.refl _

private theorem stalkMk_moveLeft (e : List HackenbushEdge) (i : (stalkMk.{u} e).LeftMoves) :
    (stalkMk.{u} e).moveLeft i = HackenbushGraph.edgesToPGame
      (HackenbushGraph.prune (e.eraseIdx (stalkMkLeftEquiv e i).down.1.1)) := rfl

private theorem stalkMk_moveRight (e : List HackenbushEdge) (j : (stalkMk.{u} e).RightMoves) :
    (stalkMk.{u} e).moveRight j = HackenbushGraph.edgesToPGame
      (HackenbushGraph.prune (e.eraseIdx (stalkMkRightEquiv e j).down.1.1)) := rfl

private def stalkColorSumEquiv (cs₁ cs₂ : List HackenbushColor) (c : HackenbushColor) :
    ULift.{u} { i : Fin (stalkEdgesFrom 0 (cs₁ ++ cs₂)).length //
        (stalkEdgesFrom 0 (cs₁ ++ cs₂))[i].color = c } ≃
      ULift.{u} { i : Fin (stalkEdgesFrom 0 cs₁).length // (stalkEdgesFrom 0 cs₁)[i].color = c } ⊕
      ULift.{u} { j : Fin (stalkEdgesFrom 0 cs₂).length //
        (stalkEdgesFrom 0 cs₂)[j].color = c } where
  toFun p :=
    if h : p.down.1.1 < cs₁.length then
      have h1 : p.down.1.1 < (stalkEdgesFrom 0 cs₁).length := by
        rw [stalkEdgesFrom_length 0 cs₁]; exact h
      Sum.inl (ULift.up ⟨⟨p.down.1.1, h1⟩, (stalkEdgesFrom_color_eq h1).trans (by
        have hp := (stalkEdgesFrom_color_eq p.down.1.isLt).symm.trans p.down.2
        rwa [List.getElem_append_left h] at hp)⟩)
    else
      have hp_lt : p.down.1.1 < (cs₁ ++ cs₂).length := by
        simpa only [stalkEdgesFrom_length] using p.down.1.isLt
      have h2' : p.down.1.1 - cs₁.length < cs₂.length := by rw [List.length_append] at hp_lt; omega
      have h2 : p.down.1.1 - cs₁.length < (stalkEdgesFrom 0 cs₂).length := by
        rw [stalkEdgesFrom_length 0 cs₂]; exact h2'
      Sum.inr (ULift.up ⟨⟨p.down.1.1 - cs₁.length, h2⟩, (stalkEdgesFrom_color_eq h2).trans (by
        have hp := (stalkEdgesFrom_color_eq p.down.1.isLt).symm.trans p.down.2
        rwa [List.getElem_append_right (Nat.le_of_not_lt h)] at hp)⟩)
  invFun
    | Sum.inl ⟨⟨⟨i, hi⟩, hcol⟩⟩ =>
      have hi1 : i < cs₁.length := by rwa [stalkEdgesFrom_length 0 cs₁] at hi
      have hall : i < (stalkEdgesFrom 0 (cs₁ ++ cs₂)).length := by
        rw [stalkEdgesFrom_length 0 (cs₁ ++ cs₂), List.length_append]; omega
      ULift.up ⟨⟨i, hall⟩, (stalkEdgesFrom_color_eq hall).trans
        (by rw [List.getElem_append_left hi1]; exact (stalkEdgesFrom_color_eq hi).symm.trans hcol)⟩
    | Sum.inr ⟨⟨⟨j, hj⟩, hcol⟩⟩ =>
      have hj2 : j < cs₂.length := by rwa [stalkEdgesFrom_length 0 cs₂] at hj
      have hall : cs₁.length + j < (stalkEdgesFrom 0 (cs₁ ++ cs₂)).length := by
        rw [stalkEdgesFrom_length 0 (cs₁ ++ cs₂), List.length_append]; omega
      ULift.up ⟨⟨cs₁.length + j, hall⟩, (stalkEdgesFrom_color_eq hall).trans (by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa only [Nat.add_sub_cancel_left] using (stalkEdgesFrom_color_eq hj).symm.trans hcol)⟩
  left_inv p := by dsimp only; split_ifs <;> [rfl; (ext; dsimp only; omega)]
  right_inv s := by
    rcases s with ⟨⟨⟨i, hi⟩, _⟩⟩ | ⟨⟨⟨j, hj⟩, _⟩⟩
    · have hi1 : i < cs₁.length := by rwa [stalkEdgesFrom_length 0 cs₁] at hi
      dsimp only; simp only [hi1, ↓reduceDIte]
    · have hn : ¬ cs₁.length + j < cs₁.length := by omega
      dsimp only; simp only [hn, ↓reduceDIte]; congr 1; ext; dsimp only; omega

private theorem stalkColorSumEquiv_of_lt (cs₁ cs₂ : List HackenbushColor) (c : HackenbushColor)
    (p : ULift.{u} { i : Fin (stalkEdgesFrom 0 (cs₁ ++ cs₂)).length //
      (stalkEdgesFrom 0 (cs₁ ++ cs₂))[i].color = c }) (hlt : p.down.1.1 < cs₁.length)
    (h1 : p.down.1.1 < (stalkEdgesFrom 0 cs₁).length) :
    stalkColorSumEquiv.{u} cs₁ cs₂ c p = Sum.inl (ULift.up ⟨⟨p.down.1.1, h1⟩,
      (stalkEdgesFrom_color_eq h1).trans (by
        have hp := (stalkEdgesFrom_color_eq p.down.1.isLt).symm.trans p.down.2
        rwa [List.getElem_append_left hlt] at hp)⟩) := by
  dsimp only [stalkColorSumEquiv, Equiv.coe_fn_mk]; split_ifs with h <;> [rfl; exact absurd hlt h]

private theorem stalkColorSumEquiv_of_not_lt (cs₁ cs₂ : List HackenbushColor) (c : HackenbushColor)
    (p : ULift.{u} { i : Fin (stalkEdgesFrom 0 (cs₁ ++ cs₂)).length //
      (stalkEdgesFrom 0 (cs₁ ++ cs₂))[i].color = c }) (hlt : ¬ p.down.1.1 < cs₁.length)
    (h2 : p.down.1.1 - cs₁.length < (stalkEdgesFrom 0 cs₂).length) :
    stalkColorSumEquiv.{u} cs₁ cs₂ c p = Sum.inr (ULift.up ⟨⟨p.down.1.1 - cs₁.length, h2⟩,
      (stalkEdgesFrom_color_eq h2).trans (by
        have hp := (stalkEdgesFrom_color_eq p.down.1.isLt).symm.trans p.down.2
        rwa [List.getElem_append_right (Nat.le_of_not_lt hlt)] at hp)⟩) := by
  dsimp only [stalkColorSumEquiv, Equiv.coe_fn_mk]; split_ifs with h <;> [exact absurd h hlt; rfl]

private def emptyStalkRelabelling : Relabelling (stalkMk.{u} []) (0 : PGame.{u}) :=
  @Relabelling.mk (stalkMk []) (0 : PGame.{u})
    { toFun := fun i ↦ i.down.1.elim0, invFun := PEmpty.elim,
      left_inv := fun i ↦ i.down.1.elim0, right_inv := fun x ↦ x.elim }
    { toFun := fun j ↦ j.down.1.elim0, invFun := PEmpty.elim,
      left_inv := fun j ↦ j.down.1.elim0, right_inv := fun x ↦ x.elim }
    (fun i ↦ i.down.1.elim0) (fun j ↦ (PEmpty.elim : PEmpty.{u + 1} → _) j)

private def stalkAppendRelabellingAux :
    ∀ (n : ℕ) (cs₁ cs₂ : List HackenbushColor), cs₂.length ≤ n →
      (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (cs₁ ++ cs₂)) : PGame.{u}).Relabelling
        ((HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 cs₁)).ordinalSum
          (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 cs₂)))
  | 0, cs₁, cs₂, hlen => by
    obtain rfl : cs₂ = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen); rw [List.append_nil]
    have h0 : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 []) : PGame.{u}) = stalkMk [] :=
      HackenbushGraph.edgesToPGame_def _
    exact (Relabelling.ordinalSumZero _).symm.trans ((Relabelling.refl _).ordinalSumCongr
      ((relabellingOfEq' h0).trans emptyStalkRelabelling).symm)
  | m + 1, cs₁, cs₂, _ => by
    have hlhs : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (cs₁ ++ cs₂)) : PGame.{u}) =
        stalkMk (stalkEdgesFrom 0 (cs₁ ++ cs₂)) := HackenbushGraph.edgesToPGame_def _
    have h1 : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 cs₁) : PGame.{u}) =
        stalkMk (stalkEdgesFrom 0 cs₁) := HackenbushGraph.edgesToPGame_def _
    have h2 : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 cs₂) : PGame.{u}) =
        stalkMk (stalkEdgesFrom 0 cs₂) := HackenbushGraph.edgesToPGame_def _
    let eL : (stalkMk.{u} (stalkEdgesFrom 0 (cs₁ ++ cs₂))).LeftMoves ≃
        ((stalkMk.{u} (stalkEdgesFrom 0 cs₁)).ordinalSum
          (stalkMk.{u} (stalkEdgesFrom 0 cs₂))).LeftMoves :=
      (stalkMkLeftEquiv _).trans ((stalkColorSumEquiv.{u} cs₁ cs₂ .blue).trans
        ((Equiv.sumCongr (stalkMkLeftEquiv _).symm (stalkMkLeftEquiv _).symm).trans
          toLeftMovesOrdinalSum.symm))
    let eR : (stalkMk.{u} (stalkEdgesFrom 0 (cs₁ ++ cs₂))).RightMoves ≃
        ((stalkMk.{u} (stalkEdgesFrom 0 cs₁)).ordinalSum
          (stalkMk.{u} (stalkEdgesFrom 0 cs₂))).RightMoves :=
      (stalkMkRightEquiv _).trans ((stalkColorSumEquiv.{u} cs₁ cs₂ .red).trans
        ((Equiv.sumCongr (stalkMkRightEquiv _).symm (stalkMkRightEquiv _).symm).trans
          toRightMovesOrdinalSum.symm))
    let mid : Relabelling (stalkMk.{u} (stalkEdgesFrom 0 (cs₁ ++ cs₂)))
        ((stalkMk.{u} (stalkEdgesFrom 0 cs₁)).ordinalSum (stalkMk.{u} (stalkEdgesFrom 0 cs₂))) := by
      refine @Relabelling.mk _ _ eL eR (fun i ↦ ?_) (fun j ↦ ?_)
      · let i' := stalkMkLeftEquiv _ i
        have hi_lt : i'.down.1.1 < (cs₁ ++ cs₂).length := by
          simpa only [stalkEdgesFrom_length] using i'.down.1.isLt
        by_cases hlt : i'.down.1.1 < cs₁.length
        · have h1lt : i'.down.1.1 < (stalkEdgesFrom 0 cs₁).length := by
            rw [stalkEdgesFrom_length 0 cs₁]; exact hlt
          have heL : eL i = toLeftMovesOrdinalSum.symm (Sum.inl ((stalkMkLeftEquiv _).symm
              (ULift.up ⟨⟨i'.down.1.1, h1lt⟩, (stalkEdgesFrom_color_eq h1lt).trans (by
                have hp := (stalkEdgesFrom_color_eq i'.down.1.isLt).symm.trans i'.down.2
                rwa [List.getElem_append_left hlt] at hp)⟩))) := by
            dsimp only [eL, Equiv.coe_trans, Function.comp_apply, Equiv.sumCongr_apply]
            rw [stalkColorSumEquiv_of_lt cs₁ cs₂ .blue i' hlt h1lt]; rfl
          rw [heL, ordinalSum_moveLeft_inl, stalkMk_moveLeft, stalkMk_moveLeft,
            Equiv.apply_symm_apply, prune_stalkEdgesFrom_eraseIdx (cs₁ ++ cs₂) i'.down.1.1 hi_lt,
            prune_stalkEdgesFrom_eraseIdx cs₁ i'.down.1.1 hlt, List.take_append_of_le_length hlt.le]
          exact Relabelling.refl _
        · have hsub_lt : i'.down.1.1 - cs₁.length < cs₂.length := by
            rw [List.length_append] at hi_lt; omega
          have h2lt : i'.down.1.1 - cs₁.length < (stalkEdgesFrom 0 cs₂).length := by
            rw [stalkEdgesFrom_length 0 cs₂]; exact hsub_lt
          have heL : eL i = toLeftMovesOrdinalSum.symm (Sum.inr ((stalkMkLeftEquiv _).symm
              (ULift.up ⟨⟨i'.down.1.1 - cs₁.length, h2lt⟩, (stalkEdgesFrom_color_eq h2lt).trans (by
                have hp := (stalkEdgesFrom_color_eq i'.down.1.isLt).symm.trans i'.down.2
                rwa [List.getElem_append_right (Nat.le_of_not_lt hlt)] at hp)⟩))) := by
            dsimp only [eL, Equiv.coe_trans, Function.comp_apply, Equiv.sumCongr_apply]
            rw [stalkColorSumEquiv_of_not_lt cs₁ cs₂ .blue i' hlt h2lt]; rfl
          rw [heL, ordinalSum_moveLeft_inr, stalkMk_moveLeft, stalkMk_moveLeft,
            Equiv.apply_symm_apply, prune_stalkEdgesFrom_eraseIdx (cs₁ ++ cs₂) i'.down.1.1 hi_lt,
            prune_stalkEdgesFrom_eraseIdx cs₂ (i'.down.1.1 - cs₁.length) hsub_lt,
            List.take_append, List.take_of_length_le (Nat.le_of_not_lt hlt)]
          exact (stalkAppendRelabellingAux m cs₁ (cs₂.take (i'.down.1.1 - cs₁.length))
            (by rw [List.length_take]; omega)).trans
            ((relabellingOfEq' h1).ordinalSumCongr (Relabelling.refl _))
      · cases hjs : toRightMovesOrdinalSum j with
        | inl j₁ =>
          have hj : j = toRightMovesOrdinalSum.symm (Sum.inl j₁) :=
            (Equiv.eq_symm_apply toRightMovesOrdinalSum).mpr hjs
          let k : ℕ := (stalkMkRightEquiv _ j₁).down.1.1
          have hk1 : k < cs₁.length := by
            rw [← stalkEdgesFrom_length 0 cs₁]; exact (stalkMkRightEquiv _ j₁).down.1.isLt
          have hk_all : k < (cs₁ ++ cs₂).length := by rw [List.length_append]; omega
          have heR : (stalkMkRightEquiv _ (eR.symm (toRightMovesOrdinalSum.symm
              (Sum.inl j₁)))).down.1.1 = k := rfl
          rw [hj, ordinalSum_moveRight_inl, stalkMk_moveRight, stalkMk_moveRight, heR,
            prune_stalkEdgesFrom_eraseIdx (cs₁ ++ cs₂) k hk_all,
            prune_stalkEdgesFrom_eraseIdx cs₁ k hk1, List.take_append_of_le_length hk1.le]
          exact Relabelling.refl _
        | inr j₂ =>
          have hj : j = toRightMovesOrdinalSum.symm (Sum.inr j₂) :=
            (Equiv.eq_symm_apply toRightMovesOrdinalSum).mpr hjs
          let k : ℕ := (stalkMkRightEquiv _ j₂).down.1.1
          have hk2 : k < cs₂.length := by
            rw [← stalkEdgesFrom_length 0 cs₂]; exact (stalkMkRightEquiv _ j₂).down.1.isLt
          have hk_all : cs₁.length + k < (cs₁ ++ cs₂).length := by rw [List.length_append]; omega
          have heR : (stalkMkRightEquiv _ (eR.symm (toRightMovesOrdinalSum.symm
              (Sum.inr j₂)))).down.1.1 = cs₁.length + k := rfl
          rw [hj, ordinalSum_moveRight_inr, stalkMk_moveRight, stalkMk_moveRight, heR,
            prune_stalkEdgesFrom_eraseIdx (cs₁ ++ cs₂) (cs₁.length + k) hk_all,
            prune_stalkEdgesFrom_eraseIdx cs₂ k hk2, List.take_append,
            List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact (stalkAppendRelabellingAux m cs₁ (cs₂.take k)
            (by rw [List.length_take]; omega)).trans
            ((relabellingOfEq' h1).ordinalSumCongr (Relabelling.refl _))
    exact (relabellingOfEq' hlhs).trans
      (mid.trans ((relabellingOfEq' h1.symm).ordinalSumCongr (relabellingOfEq' h2.symm)))

private theorem stalkEdgesFrom_replicate_ne_empty (n : ℕ) {c₁ c₂ : HackenbushColor}
    (hne : c₁ ≠ c₂) (i : ULift.{u} { i : Fin (stalkEdgesFrom 0 (List.replicate n c₁)).length //
      (stalkEdgesFrom 0 (List.replicate n c₁))[i].color = c₂ }) : False := by
  have hi := (stalkEdgesFrom_color_eq i.down.1.isLt).symm.trans i.down.2
  rw [List.getElem_replicate] at hi; exact hne hi

private theorem stalkEdgesFrom_replicate_blue_equivModDom :
    ∀ b : ℕ, (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (List.replicate b .blue)) :
      PGame.{u}).EquivModDom (natToPGame b)
  | 0 => by
    rw [List.replicate_zero, stalkEdgesFrom_nil, natToPGame_zero, HackenbushGraph.edgesToPGame_def]
    exact emptyStalkRelabelling.equivModDom
  | b + 1 => by
    rw [HackenbushGraph.edgesToPGame_def, equivModDom_iff]
    simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
    have hb_len : b < (stalkEdgesFrom 0 (List.replicate (b + 1) .blue)).length := by
      rw [stalkEdgesFrom_length, List.length_replicate]; exact Nat.lt_succ_self b
    have hcol_b : ((stalkEdgesFrom 0 (List.replicate (b + 1) .blue))[b]'hb_len).color = .blue := by
      rw [stalkEdgesFrom_color_eq hb_len]; simp
    refine ⟨fun i ↦ ⟨default, ?_⟩, fun _ ↦ ⟨ULift.up ⟨⟨b, hb_len⟩, hcol_b⟩, ?_⟩,
      fun j ↦ (stalkEdgesFrom_replicate_ne_empty (b + 1) (by decide) j).elim,
      fun j ↦ (IsEmpty.false j).elim⟩
    · have hi' : i.down.1.1 < (List.replicate (b + 1) HackenbushColor.blue).length := by
        simpa only [stalkEdgesFrom_length] using i.down.1.isLt
      have hmin : min i.down.1.1 (b + 1) ≤ b := by rw [List.length_replicate] at hi'; omega
      rw [prune_stalkEdgesFrom_eraseIdx _ i.down.1.1 hi', List.take_replicate,
        natToPGame_succ_moveLeft]
      exact (stalkEdgesFrom_replicate_blue_equivModDom (min i.down.1.1 (b + 1))).le.trans
        (natToPGame_le_iff.mpr hmin)
    · have hb' : b < (List.replicate (b + 1) HackenbushColor.blue).length := by
        rw [List.length_replicate]; exact Nat.lt_succ_self b
      rw [prune_stalkEdgesFrom_eraseIdx _ b hb', List.take_replicate, min_eq_left (Nat.le_succ b),
        natToPGame_succ_moveLeft]; exact (stalkEdgesFrom_replicate_blue_equivModDom b).ge

private theorem stalkEdgesFrom_replicate_red_equivModDom :
    ∀ r : ℕ, (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (List.replicate r .red)) :
      PGame.{u}).EquivModDom (-(natToPGame r))
  | 0 => by
    rw [List.replicate_zero, stalkEdgesFrom_nil, natToPGame_zero, PGame.neg_zero,
      HackenbushGraph.edgesToPGame_def]; exact emptyStalkRelabelling.equivModDom
  | r + 1 => by
    rw [HackenbushGraph.edgesToPGame_def, equivModDom_iff]
    simp only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk]
    have hr_len : r < (stalkEdgesFrom 0 (List.replicate (r + 1) .red)).length := by
      rw [stalkEdgesFrom_length, List.length_replicate]; exact Nat.lt_succ_self r
    have hcol_r : ((stalkEdgesFrom 0 (List.replicate (r + 1) .red))[r]'hr_len).color = .red := by
      rw [stalkEdgesFrom_color_eq hr_len]; simp
    have hLE_neg : IsEmpty (-(natToPGame (r + 1) : PGame.{u})).LeftMoves := by
      rw [← intToPGame_ofNat, ← intToPGame_neg, show -(((r + 1 : ℕ) : ℤ)) = -((r : ℤ) + 1) by omega,
        leftMoves_intToPGame_neg_natCast_succ]; infer_instance
    refine ⟨fun i ↦ (stalkEdgesFrom_replicate_ne_empty (r + 1) (by decide) i).elim,
      fun i ↦ (hLE_neg.false i).elim, fun j ↦ ⟨toRightMovesNeg.symm default, ?_⟩, fun j' ↦ ?_⟩
    · have hj' : j.down.1.1 < (List.replicate (r + 1) HackenbushColor.red).length := by
        simpa only [stalkEdgesFrom_length] using j.down.1.isLt
      have hmin : min j.down.1.1 (r + 1) ≤ r := by rw [List.length_replicate] at hj'; omega
      rw [prune_stalkEdgesFrom_eraseIdx _ j.down.1.1 hj', List.take_replicate, moveRight_neg,
        natToPGame_succ_moveLeft]
      exact (PGame.neg_le_neg_iff.mpr (natToPGame_le_iff.mpr hmin)).trans
        (stalkEdgesFrom_replicate_red_equivModDom (min j.down.1.1 (r + 1))).ge
    · obtain ⟨i', rfl⟩ := toRightMovesNeg.symm.surjective j'
      have hr' : r < (List.replicate (r + 1) HackenbushColor.red).length := by
        rw [List.length_replicate]; exact Nat.lt_succ_self r
      refine ⟨ULift.up ⟨⟨r, hr_len⟩, hcol_r⟩, ?_⟩
      rw [Subsingleton.elim i' default, prune_stalkEdgesFrom_eraseIdx _ r hr', List.take_replicate,
        min_eq_left (Nat.le_succ r), moveRight_neg, natToPGame_succ_moveLeft]
      exact (stalkEdgesFrom_replicate_red_equivModDom r).le

/-- Every monochromatic tower `T` (`∀ s ∈ T, s.blue = 0 ∨ s.red = 0`) is equivalent modulo
domination to the Blue-Red Hackenbush stalk `(stalkGraph T).toPGame`. -/
theorem monochromatic_tower_equivModDom_hackenbush (T : Tower)
    (hmono : ∀ s ∈ T, s.blue = 0 ∨ s.red = 0) :
    ((stalkGraph T).toPGame : PGame.{u}).EquivModDom (Tower.toPGame T) := by
  induction T with
  | nil =>
    rw [stalkGraph_def, HackenbushGraph.toPGame_def, towerColors_def, List.map_nil,
      List.flatten_nil, stalkEdgesFrom_nil, Tower.toPGame_nil, HackenbushGraph.edgesToPGame_def]
    exact emptyStalkRelabelling.equivModDom
  | cons s rest ih =>
    have ih_rest := ih fun s' hs' ↦ hmono s' (List.mem_cons_of_mem _ hs')
    have hs_story : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (storyColors s)) :
        PGame.{u}).EquivModDom s.toPGame := by
      rcases hmono s List.mem_cons_self with hb | hr
      · rw [storyColors_def, hb, List.replicate_zero, List.nil_append, Story.toPGame_def, hb,
          natToPGame_zero]
        exact (stalkEdgesFrom_replicate_red_equivModDom s.red).trans
          (Relabelling.zeroAdd _).symm.equivModDom
      · rw [storyColors_def, hr, List.replicate_zero, List.append_nil, Story.toPGame_def, hr,
          natToPGame_zero, PGame.neg_zero]
        exact (stalkEdgesFrom_replicate_blue_equivModDom s.blue).trans
          (Relabelling.addZero _).symm.equivModDom
    rw [show (stalkGraph (s :: rest)).toPGame = HackenbushGraph.edgesToPGame
        (stalkEdgesFrom 0 (storyColors s ++ towerColors rest)) by
      rw [stalkGraph_def, HackenbushGraph.toPGame_def, towerColors_def, List.map_cons,
        List.flatten_cons, towerColors_def]]
    have hrel := (stalkAppendRelabellingAux (towerColors rest).length
      (storyColors s) (towerColors rest) le_rfl).equivModDom
    change (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (storyColors s ++
      towerColors rest))).EquivModDom ((HackenbushGraph.edgesToPGame (stalkEdgesFrom 0
      (storyColors s))).ordinalSum (stalkGraph rest).toPGame) at hrel
    have hcons : (Tower.toPGame (s :: rest) : PGame.{u}).EquivModDom
        (s.toPGame.ordinalSum (Tower.toPGame rest)) := by
      rw [Tower.toPGame_def, Tower.toPGame_def, List.map_cons]
      exact (Relabelling.listOrdinalSumCons _ _).equivModDom
    exact hrel.trans ((EquivModDom.ordinalSum_congr hs_story ih_rest).trans hcons.symm)

/-- Every monochromatic tower `T` (`∀ s ∈ T, s.blue = 0 ∨ s.red = 0`) is Conway-equivalent to the
Blue-Red Hackenbush stalk `(stalkGraph T).toPGame`. -/
theorem monochromatic_tower_equiv_hackenbush (T : Tower)
    (hmono : ∀ s ∈ T, s.blue = 0 ∨ s.red = 0) :
    ((stalkGraph T).toPGame : PGame.{u}).Equiv (Tower.toPGame T) :=
  (monochromatic_tower_equivModDom_hackenbush T hmono).equiv

/-- Figure 3 (`figHackenbushTowers`) is Conway-equivalent to a monochromatic Teetering Towers
position and to the disjunctive sum of the corresponding Blue-Red Hackenbush stalk games. -/
theorem figHackenbushTowers_equiv_monochromatic : (figHackenbushTowers.toPGame : PGame.{u}).Equiv
      (TeeteringPosition.toPGame [[⟨0, 2⟩, ⟨0, 1⟩], [⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩], [⟨2, 0⟩]]) ∧
    (figHackenbushTowers.toPGame : PGame.{u}).Equiv ((stalkGraph [⟨0, 2⟩, ⟨0, 1⟩]).toPGame +
      (stalkGraph [⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩]).toPGame + (stalkGraph [⟨2, 0⟩]).toPGame) := by
  have hfig : figHackenbushTowers = [[⟨0, 2⟩, ⟨0, 1⟩], [⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩], [⟨4, 2⟩]] := rfl
  have h42_20 : (Tower.toPGame [⟨4, 2⟩] : PGame.{u}).Equiv (Tower.toPGame [⟨2, 0⟩]) := by
    rw [Tower.toPGame_singleton, Tower.toPGame_singleton, Story.toPGame_equiv_iff]; decide
  have hpos : (figHackenbushTowers.toPGame : PGame.{u}).Equiv (TeeteringPosition.toPGame
      [[⟨0, 2⟩, ⟨0, 1⟩], [⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩], [⟨2, 0⟩]]) := by
    rw [hfig]; simp only [TeeteringPosition.toPGame_cons, TeeteringPosition.toPGame_nil]
    exact (PGame.Equiv.refl _).add_congr
      ((PGame.Equiv.refl _).add_congr (h42_20.add_congr (PGame.Equiv.refl 0)))
  have hS1 := (monochromatic_tower_equiv_hackenbush.{u} [⟨0, 2⟩, ⟨0, 1⟩] (by decide)).symm
  have hS2 := (monochromatic_tower_equiv_hackenbush.{u} [⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩] (by decide)).symm
  have hS3 := (monochromatic_tower_equiv_hackenbush.{u} [⟨2, 0⟩] (by decide)).symm
  have hsum : (TeeteringPosition.toPGame
      [[⟨0, 2⟩, ⟨0, 1⟩], [⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩], [⟨2, 0⟩]] : PGame.{u}).Equiv
      ((stalkGraph [⟨0, 2⟩, ⟨0, 1⟩]).toPGame + (stalkGraph [⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩]).toPGame +
        (stalkGraph [⟨2, 0⟩]).toPGame) := by
    simp only [TeeteringPosition.toPGame_cons, TeeteringPosition.toPGame_nil]
    exact (hS1.add_congr (hS2.add_congr ((hS3.add_congr (PGame.Equiv.refl 0)).trans
      (add_zero_equiv _)))).trans (add_assoc_equiv _ _ _).symm
  exact ⟨hpos, hpos.trans hsum⟩

/-- Figure 2 (`figSumOfTowers`) is non-monochromatic: every tower in `figSumOfTowers` has a
base story with both Left (blue) and Right (red) moves, whereas every story of a monochromatic
tower and every single-edge rooted Hackenbush graph has empty Left or empty Right move set. -/
theorem figSumOfTowers_nonmonochromatic :
    (∀ T ∈ figSumOfTowers, ∃ s, T.head? = some s ∧ 0 < s.blue ∧ 0 < s.red ∧
      Nonempty (s.toPGame : PGame.{u}).LeftMoves ∧
      Nonempty (s.toPGame : PGame.{u}).RightMoves) ∧
    ¬ (∀ T ∈ figSumOfTowers, ∀ s ∈ T, s.blue = 0 ∨ s.red = 0) ∧
    (∀ T : Tower, (∀ s ∈ T, s.blue = 0 ∨ s.red = 0) →
      ∀ s ∈ T, IsEmpty (s.toPGame : PGame.{u}).LeftMoves ∨
        IsEmpty (s.toPGame : PGame.{u}).RightMoves) ∧
    (∀ v : ℕ, ∀ c : HackenbushColor,
      IsEmpty ((HackenbushGraph.mk [⟨0, v, c⟩]).toPGame : PGame.{u}).LeftMoves ∨
        IsEmpty ((HackenbushGraph.mk [⟨0, v, c⟩]).toPGame : PGame.{u}).RightMoves) := by
  have hfig : figSumOfTowers = [[⟨1, 2⟩, ⟨2, 2⟩], [⟨2, 2⟩, ⟨3, 2⟩, ⟨0, 1⟩], [⟨5, 3⟩]] := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT; rw [hfig] at hT; simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> exact ⟨_, rfl, by decide, by decide,
      ⟨Story.leftMovesEquiv _ (ULift.up ⟨(), by decide⟩)⟩,
      ⟨Story.rightMovesEquiv _ (ULift.up ⟨(), by decide⟩)⟩⟩
  · intro h; have : (⟨1, 2⟩ : Story).blue = 0 ∨ (⟨1, 2⟩ : Story).red = 0 :=
      h [⟨1, 2⟩, ⟨2, 2⟩] (by rw [hfig]; simp) ⟨1, 2⟩ (by simp)
    revert this; decide
  · intro T hmono s hs; rcases hmono s hs with hb | hr
    · exact Or.inl (Story.isEmpty_leftMoves_of_blue_eq_zero s hb)
    · exact Or.inr (Story.isEmpty_rightMoves_of_red_eq_zero s hr)
  · intro v c; rw [HackenbushGraph.toPGame_def, HackenbushGraph.edgesToPGame_def]
    cases c
    · refine Or.inr ⟨fun j ↦ ?_⟩; have hc := j.down.2; simp at hc
    · refine Or.inl ⟨fun i ↦ ?_⟩; have hc := i.down.2; simp at hc

private theorem split_first_red : ∀ cs : List HackenbushColor, (∃ c ∈ cs, c = .red) →
    ∃ (b : ℕ) (tail : List HackenbushColor), cs = List.replicate b .blue ++ .red :: tail
  | [], ⟨_, h, _⟩ => by simp at h
  | .red :: tail, _ => ⟨0, tail, by simp⟩
  | .blue :: rest, ⟨c, hc, hred⟩ => by
    rcases List.mem_cons.mp hc with rfl | hc'
    · cases hred
    · obtain ⟨b, tail, htail⟩ := split_first_red rest ⟨c, hc', hred⟩
      exact ⟨b + 1, tail, by rw [List.replicate_succ, List.cons_append, htail]⟩

/-- No Blue-Red Hackenbush stalk has the form modulo domination of the third tower `[⟨5, 3⟩]` of
`figSumOfTowers` (`specialInt 2`). -/
theorem not_exists_stalk_equivModDom_figSumOfTowers_third : ¬ ∃ cs : List HackenbushColor,
    (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 cs) : PGame.{u}).EquivModDom
      (Tower.toPGame [⟨5, 3⟩]) := by
  rintro ⟨cs, hmod⟩; rw [Tower.toPGame_singleton] at hmod
  have hhasR : ∃ c ∈ cs, c = .red := by
    rw [HackenbushGraph.edgesToPGame_def] at hmod
    obtain ⟨j, _⟩ := (equivModDom_iff.mp hmod).2.2.2
      ((Story.rightMovesEquiv ⟨5, 3⟩) (ULift.up ⟨(), by decide⟩))
    have hj_lt : j.down.1.1 < cs.length := by simpa only [stalkEdgesFrom_length] using j.down.1.isLt
    exact ⟨cs[j.down.1.1], List.getElem_mem hj_lt,
      (stalkEdgesFrom_color_eq j.down.1.isLt).symm.trans j.down.2⟩
  obtain ⟨b, tail, rfl⟩ := split_first_red cs hhasR
  have hsplit1 := (stalkAppendRelabellingAux (.red :: tail).length (List.replicate b .blue)
    (.red :: tail) le_rfl).equiv
  have hsplit2 := (stalkAppendRelabellingAux tail.length [.red] tail le_rfl).equiv
  have hblue := (stalkEdgesFrom_replicate_blue_equivModDom.{u} b).equiv
  have hred : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 [.red]) : PGame.{u}).Equiv (-1) := by
    simpa using (stalkEdgesFrom_replicate_red_equivModDom.{u} 1).equiv
  have hlt0 : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (.red :: tail)) : PGame.{u}) < 0 :=
    (hsplit2.lt_congr (PGame.Equiv.refl 0)).mpr (ordinalSum_neg_of_base_neg_aux
      ((hred.lt_congr (PGame.Equiv.refl 0)).mpr neg_one_lt_zero) _)
  have heq_two : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0
      (List.replicate b .blue ++ .red :: tail)) : PGame.{u}).Equiv (intToPGame 2) :=
    hmod.equiv.trans ((Story.toPGame_equiv_intToPGame.{u} ⟨5, 3⟩).trans
      (by rw [show (⟨5, 3⟩ : Story).value = 2 from rfl]))
  rcases b with _ | b
  · rw [List.replicate_zero, List.nil_append] at heq_two
    have hlt2 : (0 : PGame.{u}) < intToPGame 2 := by
      rw [← intToPGame_zero]; exact intToPGame_lt_iff.mpr (by omega)
    exact lt_irrefl (0 : PGame.{u}) ((hlt2.trans_le heq_two.ge).trans hlt0)
  · have h_upper : (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0
        (List.replicate (b + 1) .blue ++ .red :: tail)) : PGame.{u}) < natToPGame (b + 1) := by
      have h0eq := (ordinalSum_zero_equiv
        (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (List.replicate (b + 1) .blue)))).trans
        hblue
      exact (hsplit1.symm.lt_congr h0eq).mp (ordinalSum_lt_ordinalSum_right
        (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (List.replicate (b + 1) .blue))) hlt0)
    have h_lower : (natToPGame b : PGame.{u}) < HackenbushGraph.edgesToPGame
        (stalkEdgesFrom 0 (List.replicate (b + 1) .blue ++ .red :: tail)) := by
      have hL : (natToPGame b : PGame.{u}) < (natToPGame (b + 1)).ordinalSum
          (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (.red :: tail))) := by
        simpa only [natToPGame_succ_moveLeft] using moveLeft_lt_ordinalSum_base (natToPGame (b + 1))
          (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (.red :: tail))) default
      have hbase := ((stalkEdgesFrom_replicate_blue_equivModDom.{u} (b + 1)).symm.ordinalSum_left
        (HackenbushGraph.edgesToPGame (stalkEdgesFrom 0 (.red :: tail)))).equiv
      exact (hL.trans_le hbase.le).trans_le hsplit1.ge
    have hlt_b : (intToPGame (b : ℤ) : PGame.{u}) < intToPGame 2 := by
      rw [intToPGame_ofNat]; exact h_lower.trans_le heq_two.le
    have hlt_b1 : (intToPGame 2 : PGame.{u}) < intToPGame ((b + 1 : ℕ) : ℤ) := by
      rw [intToPGame_ofNat]; exact heq_two.symm.le.trans_lt h_upper
    rw [intToPGame_lt_iff] at hlt_b hlt_b1; omega

end Papers.arxiv_2305_16516

end
