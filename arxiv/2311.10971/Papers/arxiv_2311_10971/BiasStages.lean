module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Tetrationally Compact
   Entanglement Purification", arXiv:2311.10971, https://arxiv.org/abs/2311.10971. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10971.StagingBoosting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Bias Boosting Stage and Bias Busting Stage

Formalization of Section 2.5 ("Bias Boosting Stage", `main.tex:408-499`) and Section 2.6
("Bias Busting Stage", `main.tex:501-593`) of Craig Gidney, *Tetrationally Compact Entanglement
Purification* (`arXiv:2311.10971`).

## Main definitions

* `Papers.arxiv_2311_10971.symXZ`: normalized odds vector `[1, x, y, x]` with equal `X`/`Z` odds.
* `Papers.arxiv_2311_10971.biasBoostIter`, `biasBoostFailProb`: `n`-fold `Y`-basis streaming
  boosting and its exact cumulative discard probability.
* `Papers.arxiv_2311_10971.biasBustPair`, `biasBustIter`, `biasBustFailProb`: alternating
  `X`-then-`Z` boost pair, its `n`-fold iteration, and its exact cumulative discard probability.
* `Papers.arxiv_2311_10971.biasBoostReps`, `biasBustReps`: repetition counts
  `⌊(1/a)^(1/3)⌋ - 1` and `⌈(1/2) log_β(α)⌉` from Sections 2.5–2.6.

## Main results

* `biasBoostStep_exact`, `biasBoostStep_ratio_bounds`, `biasBoostStep_discardProb_eq`,
  `discardProb_Y_le_two_add_two`: Equations (11)–(12) (`main.tex:414-439`).
* `biasBoostIter_ratio_bounds`, `biasBoostStage_self_bounds`, `biasBoost_exp_ineq`:
  Equations (13)–(14) (`main.tex:445-491`), proved directly on exact un-decayed iterates.
* `biasBoostStage_first_max_discard`, `biasBoostStage_failProb_le`: `main.tex:493` and
  Equation (15) (`main.tex:496-498`).
* `biasBustPair_exact`, `biasBustPair_ratio_bounds`, `biasBustPair_discardProb_le`,
  `biasBustPair_discardProb_le_ten_beta`: Equations (16)–(17) (`main.tex:510-552`).
* `biasBustIter_ratio_bounds`, `biasBustStage_four_alpha`, `biasBustStage_reps_le`,
  `biasBustStage_failProb_le`: Equations (18)–(19) (`main.tex:558-591`).
-/

public section

namespace Papers.arxiv_2311_10971

/-! ### Helper definitions -/

/-- Normalized odds vector `[1, x, y, x]` with equal `X` and `Z` odds (`main.tex:411`). -/
def symXZ (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : PosOdds :=
  PosOdds.mkNorm x y x hx hy hx

/-- `n`-fold left-associative `Y`-basis streaming boost starting from `u` against booster `A`. -/
def biasBoostIter (u A : PosOdds) : ℕ → PosOdds
  | 0 => u
  | n + 1 => PosOdds.distill .Y (biasBoostIter u A n) A

@[simp] theorem biasBoostIter_zero (u A : PosOdds) : biasBoostIter u A 0 = u := by
  rw [biasBoostIter]

@[simp] theorem biasBoostIter_succ (u A : PosOdds) (n : ℕ) :
    biasBoostIter u A (n + 1) = PosOdds.distill .Y (biasBoostIter u A n) A := by
  rw [biasBoostIter]

/-- Exact cumulative probability of discarding at least once during `n` sequential `Y`-boosts. -/
noncomputable def biasBoostFailProb (u A : PosOdds) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      1 - (1 - biasBoostFailProb u A n) *
        (1 - discardProb .Y (biasBoostIter u A n).toOddsVec A.toOddsVec)

/-- Single alternating `X`-then-`Z` bias-busting pair `(u ⊕_X B) ⊕_Z B` (`main.tex:511-515`). -/
@[expose] def biasBustPair (u B : PosOdds) : PosOdds :=
  PosOdds.distill .Z (PosOdds.distill .X u B) B

theorem biasBustPair_eq_distill (u B : PosOdds) :
    biasBustPair u B = PosOdds.distill .Z (PosOdds.distill .X u B) B := by
  rw [biasBustPair]

/-- `n`-fold iteration of alternating `X`-then-`Z` bias-busting pairs against booster `B`. -/
def biasBustIter (u B : PosOdds) : ℕ → PosOdds
  | 0 => u
  | n + 1 => biasBustPair (biasBustIter u B n) B

@[simp] theorem biasBustIter_zero (u B : PosOdds) : biasBustIter u B 0 = u := by
  rw [biasBustIter]

@[simp] theorem biasBustIter_succ (u B : PosOdds) (n : ℕ) :
    biasBustIter u B (n + 1) = biasBustPair (biasBustIter u B n) B := by
  rw [biasBustIter]

/-- Exact failure probability of a single alternating `X`-then-`Z` boost pair. -/
noncomputable def biasBustPairFailProb (u B : PosOdds) : ℝ :=
  1 - (1 - discardProb .X u.toOddsVec B.toOddsVec) *
    (1 - discardProb .Z (PosOdds.distill .X u B).toOddsVec B.toOddsVec)

/-- Exact cumulative failure probability across `n` alternating `X`-then-`Z` boost pairs. -/
noncomputable def biasBustFailProb (u B : PosOdds) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      1 - (1 - biasBustFailProb u B n) * (1 - biasBustPairFailProb (biasBustIter u B n) B)

/-- Repetition count `⌊(1 / a)^(1/3)⌋ - 1` for the Bias Boosting Stage (`main.tex:443`). -/
@[expose] noncomputable def biasBoostReps (a : ℝ) : ℕ :=
  ⌊(1 / a) ^ (1 / 3 : ℝ)⌋₊ - 1

theorem biasBoostReps_eq_floor_sub_one (a : ℝ) :
    biasBoostReps a = ⌊(1 / a) ^ (1 / 3 : ℝ)⌋₊ - 1 := by
  rw [biasBoostReps]

/-- Repetition count `⌈(1 / 2) * log_β(α)⌉` for the Bias Busting Stage (`main.tex:556`). -/
@[expose] noncomputable def biasBustReps (α β : ℝ) : ℕ :=
  ⌈(1 / 2 : ℝ) * (Real.log α / Real.log β)⌉₊

theorem biasBustReps_eq_ceil (α β : ℝ) :
    biasBustReps α β = ⌈(1 / 2 : ℝ) * (Real.log α / Real.log β)⌉₊ := by
  rw [biasBustReps]

private theorem union_bound_step {p q a b : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (ha : p ≤ a) (hb : q ≤ b) :
    1 - (1 - p) * (1 - q) ≤ a + b := by
  nlinarith

theorem biasBoostFailProb_nonneg (u A : PosOdds) (n : ℕ) : 0 ≤ biasBoostFailProb u A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [biasBoostFailProb]
    have h1 : 1 - biasBoostFailProb u A n ≤ 1 := by linarith
    have h2 : 1 - discardProb .Y (biasBoostIter u A n).toOddsVec A.toOddsVec ≤ 1 := by
      linarith [discardProb_nonneg .Y (biasBoostIter u A n).toOddsVec A.toOddsVec]
    have h2nn : 0 ≤ 1 - discardProb .Y (biasBoostIter u A n).toOddsVec A.toOddsVec := by
      linarith [discardProb_le_one .Y (biasBoostIter u A n).toOddsVec A.toOddsVec]
    nlinarith

theorem biasBoostFailProb_lt_one (u A : PosOdds) (n : ℕ) : biasBoostFailProb u A n < 1 := by
  induction n with
  | zero => norm_num [biasBoostFailProb]
  | succ n ih =>
    rw [biasBoostFailProb]
    have h1 : 0 < 1 - biasBoostFailProb u A n := by linarith
    have h2 : 0 < 1 - discardProb .Y (biasBoostIter u A n).toOddsVec A.toOddsVec := by
      linarith [discardProb_lt_one_of_w_pos .Y (biasBoostIter u A n).w_pos A.w_pos]
    nlinarith

theorem biasBustPairFailProb_nonneg (u B : PosOdds) : 0 ≤ biasBustPairFailProb u B := by
  rw [biasBustPairFailProb]
  have h1 := discardProb_nonneg .X u.toOddsVec B.toOddsVec
  have h2 := discardProb_nonneg .Z (PosOdds.distill .X u B).toOddsVec B.toOddsVec
  have h2' := discardProb_le_one .Z (PosOdds.distill .X u B).toOddsVec B.toOddsVec
  nlinarith

theorem biasBustPairFailProb_lt_one (u B : PosOdds) : biasBustPairFailProb u B < 1 := by
  rw [biasBustPairFailProb]
  have h1 : 0 < 1 - discardProb .X u.toOddsVec B.toOddsVec := by
    linarith [discardProb_lt_one_of_w_pos .X u.w_pos B.w_pos]
  have h2 : 0 < 1 - discardProb .Z (PosOdds.distill .X u B).toOddsVec B.toOddsVec := by
    linarith [discardProb_lt_one_of_w_pos .Z (PosOdds.distill .X u B).w_pos B.w_pos]
  nlinarith

theorem biasBustPairFailProb_le_sum (u B : PosOdds) :
    biasBustPairFailProb u B ≤
      discardProb .X u.toOddsVec B.toOddsVec +
        discardProb .Z (PosOdds.distill .X u B).toOddsVec B.toOddsVec := by
  rw [biasBustPairFailProb]
  exact union_bound_step
    (discardProb_nonneg .X _ _) (discardProb_nonneg .Z _ _) le_rfl le_rfl

theorem biasBustFailProb_nonneg (u B : PosOdds) (n : ℕ) : 0 ≤ biasBustFailProb u B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [biasBustFailProb]
    have h1 := biasBustPairFailProb_nonneg (biasBustIter u B n) B
    have h2 := biasBustPairFailProb_lt_one (biasBustIter u B n) B
    nlinarith

theorem biasBustFailProb_lt_one (u B : PosOdds) (n : ℕ) : biasBustFailProb u B n < 1 := by
  induction n with
  | zero => norm_num [biasBustFailProb]
  | succ n ih =>
    rw [biasBustFailProb]
    have h1 : 0 < 1 - biasBustFailProb u B n := by linarith
    have h2 : 0 < 1 - biasBustPairFailProb (biasBustIter u B n) B := by
      linarith [biasBustPairFailProb_lt_one (biasBustIter u B n) B]
    nlinarith

/-! ### Section 2.5: Bias Boosting Stage (`main.tex:408-499`) -/

/-- Equation (11) (`main.tex:414-423`): exact coordinates of `[1, x, y, x] ⊕_Y [1, a, a, a]`. -/
theorem biasBoostStep_exact {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    let out := PosOdds.distill .Y (symXZ x y hx hy) (PosOdds.depolarizing a ha)
    out.w = 1 + a * y ∧ out.x = 2 * a * x ∧ out.y = y + a ∧ out.z = 2 * a * x := by
  intro out
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [out, symXZ, PosOdds.distill_Y_w]; ring
  · simp [out, symXZ, PosOdds.distill_Y_x]; ring
  · simp [out, symXZ, PosOdds.distill_Y_y]; ring
  · simp [out, symXZ, PosOdds.distill_Y_z]; ring

/-- Decay step of Equation (11) (`main.tex:424-429`): `[1 + ay, 2ax, y + a, 2ax]` dominates
`[1, 2ax, y + a, 2ax]` componentwise. -/
theorem biasBoostStep_oddsComponentLE {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    OddsComponentLE
      (PosOdds.distill .Y (symXZ x y hx hy) (PosOdds.depolarizing a ha)).toOddsVec
      (symXZ (2 * a * x) (y + a) (by positivity) (by linarith)).toOddsVec := by
  have ⟨hw, hx', hy', hz'⟩ := biasBoostStep_exact hx hy ha
  rw [oddsComponentLE_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw]; simp only [symXZ, PosOdds.mkNorm_w]; nlinarith
  · rw [hx']; simp only [symXZ, PosOdds.mkNorm_x]; exact le_rfl
  · rw [hy']; simp only [symXZ, PosOdds.mkNorm_y]; exact le_rfl
  · rw [hz']; simp only [symXZ, PosOdds.mkNorm_z]; exact le_rfl

/-- General un-decayed ratio bound for a single `Y`-basis boost: works for arbitrary states `u, A`
satisfying coordinate-ratio upper bounds `u.xRatio, u.zRatio ≤ x`, `u.yRatio ≤ y`, and
`A.xRatio, A.yRatio, A.zRatio ≤ a`. -/
theorem biasBoostStep_ratio_bounds {u A : PosOdds} {x y a : ℝ}
    (hx : u.xRatio ≤ x) (hy : u.yRatio ≤ y) (hz : u.zRatio ≤ x)
    (hAx : A.xRatio ≤ a) (hAy : A.yRatio ≤ a) (hAz : A.zRatio ≤ a) :
    (PosOdds.distill .Y u A).xRatio ≤ 2 * a * x ∧
    (PosOdds.distill .Y u A).yRatio ≤ y + a ∧
    (PosOdds.distill .Y u A).zRatio ≤ 2 * a * x := by
  have ⟨hx', hy', hz'⟩ := distill_Y_ratio_bounds u A
  have ha0 : 0 ≤ a := le_trans A.xRatio_nonneg hAx
  have hux := u.xRatio_nonneg
  have huz := u.zRatio_nonneg
  have hAx0 := A.xRatio_nonneg
  have hAz0 := A.zRatio_nonneg
  refine ⟨?_, by linarith, ?_⟩
  · nlinarith
  · nlinarith

/-- Equation (12) (`main.tex:432-439`): exact discard probability of `[1, x, y, x] ★_Y [1, a, a, a]`
(with the denominator `(1 + x + y + x)(1 + 3a)` matching `z = x` on the LHS) and upper bound
`≤ 2a + 2x`. -/
theorem biasBoostStep_discardProb_eq {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    discardProb .Y (symXZ x y hx hy).toOddsVec (PosOdds.depolarizing a ha).toOddsVec =
      (2 * a * (1 + y) + 2 * x * (1 + a)) / ((1 + x + y + x) * (1 + a + a + a)) := by
  rw [discardProb_Y, OddsVec.total_eq, OddsVec.total_eq]
  simp only [symXZ, PosOdds.mkNorm_w, PosOdds.mkNorm_x, PosOdds.mkNorm_y, PosOdds.mkNorm_z,
    PosOdds.depolarizing_w, PosOdds.depolarizing_x, PosOdds.depolarizing_y, PosOdds.depolarizing_z]
  ring

/-- General un-decayed Equation (12) bound: for any `u, A : PosOdds` with
`u.xRatio, u.zRatio ≤ x` and `A.xRatio, A.zRatio ≤ a`, `u ★_Y A ≤ 2a + 2x`. -/
theorem discardProb_Y_le_two_add_two {u A : PosOdds} {x a : ℝ}
    (hux : u.xRatio ≤ x) (huz : u.zRatio ≤ x)
    (hAx : A.xRatio ≤ a) (hAz : A.zRatio ≤ a) :
    discardProb .Y u.toOddsVec A.toOddsVec ≤ 2 * a + 2 * x := by
  rw [discardProb_Y]
  have huw : 0 < u.w := u.w_pos
  have hAw : 0 < A.w := A.w_pos
  have hut : 0 < u.total := u.total_pos'
  have hAt : 0 < A.total := A.total_pos'
  have hux' : u.x ≤ x * u.w := (div_le_iff₀ huw).1 (by rwa [← OddsVec.xRatio_eq])
  have huz' : u.z ≤ x * u.w := (div_le_iff₀ huw).1 (by rwa [← OddsVec.zRatio_eq])
  have hAx' : A.x ≤ a * A.w := (div_le_iff₀ hAw).1 (by rwa [← OddsVec.xRatio_eq])
  have hAz' : A.z ≤ a * A.w := (div_le_iff₀ hAw).1 (by rwa [← OddsVec.zRatio_eq])
  have hu_le : u.w + u.y ≤ u.total := by
    rw [OddsVec.total_eq]; linarith [u.x_nonneg, u.z_nonneg]
  have hA_le : A.w + A.y ≤ A.total := by
    rw [OddsVec.total_eq]; linarith [A.x_nonneg, A.z_nonneg]
  have huw_le : u.w ≤ u.total := by
    rw [OddsVec.total_eq]; linarith [u.x_nonneg, u.y_nonneg, u.z_nonneg]
  have hAw_le : A.w ≤ A.total := by
    rw [OddsVec.total_eq]; linarith [A.x_nonneg, A.y_nonneg, A.z_nonneg]
  rw [div_le_iff₀ (mul_pos hut hAt)]
  have h1 : (u.w + u.y) * (A.x + A.z) ≤ u.total * (2 * a * A.total) := by
    have hAxz : A.x + A.z ≤ 2 * a * A.w := by linarith
    have ha0 : 0 ≤ a := le_trans A.xRatio_nonneg hAx
    have hAxz' : A.x + A.z ≤ 2 * a * A.total := by nlinarith
    exact mul_le_mul hu_le hAxz' (by linarith [A.x_nonneg, A.z_nonneg]) (le_of_lt hut)
  have h2 : (u.x + u.z) * (A.w + A.y) ≤ (2 * x * u.total) * A.total := by
    have huxz : u.x + u.z ≤ 2 * x * u.w := by linarith
    have hx0 : 0 ≤ x := le_trans u.xRatio_nonneg hux
    have huxz' : u.x + u.z ≤ 2 * x * u.total := by nlinarith
    exact mul_le_mul huxz' hA_le (by linarith [A.w_nonneg, A.y_nonneg]) (by positivity)
  linarith

/-- Equation (13) (`main.tex:445-463`): un-decayed ratio bounds after `n` sequential `Y`-boosts. -/
theorem biasBoostIter_ratio_bounds {u A : PosOdds} {x y a : ℝ}
    (hx : u.xRatio ≤ x) (hy : u.yRatio ≤ y) (hz : u.zRatio ≤ x)
    (hAx : A.xRatio ≤ a) (hAy : A.yRatio ≤ a) (hAz : A.zRatio ≤ a) (n : ℕ) :
    (biasBoostIter u A n).xRatio ≤ (2 * a) ^ n * x ∧
    (biasBoostIter u A n).yRatio ≤ y + n * a ∧
    (biasBoostIter u A n).zRatio ≤ (2 * a) ^ n * x := by
  induction n with
  | zero =>
    simp only [biasBoostIter, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hx, hy, hz⟩
  | succ n ih =>
    rw [biasBoostIter]
    have ⟨h1, h2, h3⟩ := biasBoostStep_ratio_bounds ih.1 ih.2.1 ih.2.2 hAx hAy hAz
    refine ⟨?_, ?_, ?_⟩
    · calc (PosOdds.distill .Y (biasBoostIter u A n) A).xRatio
          ≤ 2 * a * ((2 * a) ^ n * x) := h1
        _ = (2 * a) ^ (n + 1) * x := by rw [pow_succ']; ring
    · push_cast; linarith
    · calc (PosOdds.distill .Y (biasBoostIter u A n) A).zRatio
          ≤ 2 * a * ((2 * a) ^ n * x) := h3
        _ = (2 * a) ^ (n + 1) * x := by rw [pow_succ']; ring

/-- First decay of Equation (14) (`main.tex:467-484`): boosting `A` with itself `m - 1` times
(`m ≥ 1`) suppresses `X` and `Z` ratios to `(1/2) (2a)^m` and raises `Y` ratio to `a * m`. -/
theorem biasBoostIter_self_bounds {A : PosOdds} {a : ℝ}
    (hAx : A.xRatio ≤ a) (hAy : A.yRatio ≤ a) (hAz : A.zRatio ≤ a)
    {m : ℕ} (hm : 1 ≤ m) :
    (biasBoostIter A A (m - 1)).xRatio ≤ (1 / 2 : ℝ) * (2 * a) ^ m ∧
    (biasBoostIter A A (m - 1)).yRatio ≤ a * m ∧
    (biasBoostIter A A (m - 1)).zRatio ≤ (1 / 2 : ℝ) * (2 * a) ^ m := by
  have ⟨h1, h2, h3⟩ := biasBoostIter_ratio_bounds hAx hAy hAz hAx hAy hAz (m - 1)
  have hpow : (2 * a) ^ (m - 1) * a = (1 / 2 : ℝ) * (2 * a) ^ m := by
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hadd : a + ((m - 1 : ℕ) : ℝ) * a = a * (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [hpow] at h1 h3
  rw [hadd] at h2
  exact ⟨h1, h2, h3⟩

/-- Key analytic inequality behind Equation (14) (`main.tex:485-491`): for `0 < a ≤ 1/8`, letting
`t = (1/a)^(1/3)` and `m = ⌊t⌋₊`, we have `(1/2) (2a)^m ≤ exp(-t)` and `a * m ≤ a^(2/3)`. -/
theorem biasBoost_exp_ineq {a : ℝ} (ha0 : 0 < a) (ha8 : a ≤ 1 / 8) :
    let t := (1 / a) ^ (1 / 3 : ℝ)
    let m := ⌊t⌋₊
    2 ≤ m ∧ (1 / 2 : ℝ) * (2 * a) ^ m ≤ Real.exp (-t) ∧ a * (m : ℝ) ≤ a ^ (2 / 3 : ℝ) := by
  intro t m
  have ht_ge : (2 : ℝ) ≤ t := by
    have h8 : (8 : ℝ) ≤ 1 / a := by
      rw [le_div_iff₀ ha0]; linarith
    have h2 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul
        (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have hm_ge : 2 ≤ m := Nat.le_floor ht_ge
  have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (le_of_lt ht_pos)
  have ht_sub_le : t - 1 ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have hm_ge_half : t / 2 ≤ (m : ℝ) := by linarith
  -- Cube identity `t ^ 3 = 1 / a`, so `a = t⁻¹ ^ 3`.
  have ht3 : t ^ (3 : ℝ) = 1 / a := by
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have ha_eq : a = (t ^ (3 : ℝ))⁻¹ := by rw [ht3, one_div, inv_inv]
  -- Bound `a * m ≤ a^(2/3)`.
  have hy_bound : a * (m : ℝ) ≤ a ^ (2 / 3 : ℝ) := by
    have h1 : a * (m : ℝ) ≤ a * t := mul_le_mul_of_nonneg_left hm_le_t (le_of_lt ha0)
    have h2 : a * t = a ^ (2 / 3 : ℝ) := by
      dsimp only [t]
      rw [one_div, Real.inv_rpow (le_of_lt ha0), ← Real.rpow_neg (le_of_lt ha0),
        mul_comm, ← Real.rpow_add_one (ne_of_gt ha0)]
      norm_num
    linarith
  -- Bound `(1/2) * (2a)^m ≤ exp(-t)` by taking logs!
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h2a_pos : 0 < 2 * a := by positivity
  have hlhs_pos : 0 < (1 / 2 : ℝ) * (2 * a) ^ m := by positivity
  have hexp_bound : (1 / 2 : ℝ) * (2 * a) ^ m ≤ Real.exp (-t) := by
    rw [← Real.log_le_iff_le_exp hlhs_pos]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (ne_of_gt ha0), one_div, Real.log_inv]
    have hloga : Real.log a = -3 * Real.log t := by
      rw [ha_eq, Real.log_inv, Real.log_rpow ht_pos]
      ring
    rw [hloga]
    -- Goal: `-log 2 + m * (log 2 + -3 * log t) ≤ -t`, i.e., `t ≤ m * (3 * log t - log 2) + log 2`.
    have hlogt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht_ge
    by_cases ht3' : t ≤ 3
    · have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have hcoef : 2 * Real.log 2 ≤ 3 * Real.log t - Real.log 2 := by linarith
      nlinarith
    · push Not at ht3'
      have hlog3_gt : (1 : ℝ) < Real.log 3 := by
        have h3 : Real.exp 1 < 3 := by
          have := Real.exp_one_lt_d9; linarith
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) h3
      have hlogt_gt : 1 < Real.log t := lt_trans hlog3_gt (Real.log_lt_log (by norm_num) ht3')
      have hlog2_lt : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have hcoef : 2 < 3 * Real.log t - Real.log 2 := by linarith
      nlinarith
  exact ⟨hm_ge, hexp_bound, hy_bound⟩

/-- Sharper analytic inequality for `0 < a ≤ 1/64`: `12 * ((1/2) * (2a)^m) ≤ exp(-t)`, showing that
even after Bias Busting multiplies `α` by `4` and summing all 3 error coordinates multiplies by `3`,
the resulting infidelity is still at most `exp(-a^(-1/3))` (`main.tex:603`). -/
theorem biasBoost_exp_ineq_sharp {a : ℝ} (ha0 : 0 < a) (ha64 : a ≤ 1 / 64) :
    let t := (1 / a) ^ (1 / 3 : ℝ)
    let m := ⌊t⌋₊
    4 ≤ m ∧ 6 * (2 * a) ^ m ≤ Real.exp (-t) ∧ a * (m : ℝ) ≤ a ^ (2 / 3 : ℝ) := by
  intro t m
  have ha8 : a ≤ 1 / 8 := by linarith
  have ⟨_, _, hy_bound⟩ := biasBoost_exp_ineq ha0 ha8
  have ht_ge : (4 : ℝ) ≤ t := by
    have h64 : (64 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
    have h4 : (4 : ℝ) = (64 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul
        (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by norm_num) h64 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have hm_ge : 4 ≤ m := Nat.le_floor ht_ge
  have hm_ge_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have ht_sub_le : t - 1 ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have hm_ge_3q : 3 * t / 4 ≤ (m : ℝ) := by linarith
  have ht3 : t ^ (3 : ℝ) = 1 / a := by
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have ha_eq : a = (t ^ (3 : ℝ))⁻¹ := by rw [ht3, one_div, inv_inv]
  have hlhs_pos : 0 < 6 * (2 * a) ^ m := by positivity
  have hexp_bound : 6 * (2 * a) ^ m ≤ Real.exp (-t) := by
    rw [← Real.log_le_iff_le_exp hlhs_pos]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (ne_of_gt ha0)]
    have hloga : Real.log a = -3 * Real.log t := by
      rw [ha_eq, Real.log_inv, Real.log_rpow ht_pos]
      ring
    rw [hloga]
    have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    have hlogt_ge : 2 * Real.log 2 ≤ Real.log t := by
      rw [← hlog4]; exact Real.log_le_log (by norm_num) ht_ge
    have hlog6_lt : Real.log 6 < 2 := by
      have h6 : (6 : ℝ) < Real.exp 2 := by
        have he := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (by norm_num) h6
    -- `3 * log t - log 2 ≥ 5 * log 2 > 3.45`, so `m * (3 log t - log 2) - log 6 > t` for `t ≥ 4`.
    have hcoef : (34 / 10 : ℝ) < 3 * Real.log t - Real.log 2 := by linarith
    nlinarith
  exact ⟨hm_ge, hexp_bound, hy_bound⟩

/-- Full Equation (14) (`main.tex:467-491`): starting from any state `A` with error ratios `≤ a`
(`0 < a ≤ 1/8`), performing `biasBoostReps a = ⌊(1/a)^(1/3)⌋ - 1` self `Y`-boosts achieves
`X` and `Z` ratios `≤ exp(-a^(-1/3))` and `Y` ratio `≤ a^(2/3)`. -/
theorem biasBoostStage_self_bounds {A : PosOdds} {a : ℝ}
    (ha0 : 0 < a) (ha8 : a ≤ 1 / 8)
    (hAx : A.xRatio ≤ a) (hAy : A.yRatio ≤ a) (hAz : A.zRatio ≤ a) :
    (biasBoostIter A A (biasBoostReps a)).xRatio ≤ Real.exp (-((1 / a) ^ (1 / 3 : ℝ))) ∧
    (biasBoostIter A A (biasBoostReps a)).yRatio ≤ a ^ (2 / 3 : ℝ) ∧
    (biasBoostIter A A (biasBoostReps a)).zRatio ≤ Real.exp (-((1 / a) ^ (1 / 3 : ℝ))) := by
  have ⟨hm2, hexp, hy⟩ := biasBoost_exp_ineq ha0 ha8
  have hm1 : 1 ≤ ⌊(1 / a) ^ (1 / 3 : ℝ)⌋₊ := by omega
  have ⟨h1, h2, h3⟩ := biasBoostIter_self_bounds hAx hAy hAz hm1
  exact ⟨le_trans h1 hexp, le_trans h2 hy, le_trans h3 hexp⟩

/-- Prose monotonicity claim on `main.tex:493`: in the depolarizing bias-boosting sequence starting
from `A = [1, a, a, a]` (`0 < a ≤ 1/2`), the first boost is the most likely to discard. -/
theorem biasBoostStage_first_max_discard {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 1 / 2) (k : ℕ) :
    let A := PosOdds.depolarizing a (le_of_lt ha0)
    discardProb .Y (biasBoostIter A A k).toOddsVec A.toOddsVec ≤
      discardProb .Y A.toOddsVec A.toOddsVec := by
  intro A
  -- By induction, `u_k` satisfies `u_k.x = u_k.z`, `u_k.xRatio ≤ a`, and `a ≤ u_k.yRatio`.
  have hinv : ∀ j : ℕ,
      (biasBoostIter A A j).x = (biasBoostIter A A j).z ∧
      (biasBoostIter A A j).xRatio ≤ a ∧
      a ≤ (biasBoostIter A A j).yRatio ∧
      (biasBoostIter A A j).yRatio ≤ 1 := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [biasBoostIter, A], ?_, ?_, ?_⟩
      · rw [OddsVec.xRatio_eq]; simp [biasBoostIter, A]
      · rw [OddsVec.yRatio_eq]; simp [biasBoostIter, A]
      · rw [OddsVec.yRatio_eq]; simp [biasBoostIter, A]; linarith
    | succ j ih =>
      rcases ih with ⟨hxz, hxr, hyr_ge, hyr_le⟩
      set u := biasBoostIter A A j
      have huw : 0 < u.w := u.w_pos
      have hstep_eq : (PosOdds.distill .Y u A).x = (PosOdds.distill .Y u A).z := by
        rw [PosOdds.distill_Y_x, PosOdds.distill_Y_z]
        simp only [A, PosOdds.depolarizing_x, PosOdds.depolarizing_z, hxz]
      have hzr : u.zRatio ≤ a := by rw [OddsVec.zRatio_eq, ← hxz, ← OddsVec.xRatio_eq]; exact hxr
      have hAx : A.xRatio ≤ a := by rw [OddsVec.xRatio_eq]; simp [A]
      have hAy : A.yRatio ≤ a := by rw [OddsVec.yRatio_eq]; simp [A]
      have hAz : A.zRatio ≤ a := by rw [OddsVec.zRatio_eq]; simp [A]
      have ⟨hxr', _, _⟩ := biasBoostStep_ratio_bounds hxr le_rfl hzr hAx hAy hAz
      have hxr_a : (PosOdds.distill .Y u A).xRatio ≤ a := by nlinarith
      have hy_ge' : a ≤ (PosOdds.distill .Y u A).yRatio := by
        rw [OddsVec.yRatio_eq, PosOdds.distill_Y_w, PosOdds.distill_Y_y]
        simp only [A, PosOdds.depolarizing_w, PosOdds.depolarizing_y]
        have hden : 0 < u.w * 1 + u.y * a := by nlinarith [u.y_nonneg]
        rw [le_div_iff₀ hden]
        have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
        nlinarith [mul_nonneg u.y_nonneg h1a2]
      have hy_le' : (PosOdds.distill .Y u A).yRatio ≤ 1 := by
        rw [OddsVec.yRatio_eq, PosOdds.distill_Y_w, PosOdds.distill_Y_y]
        simp only [A, PosOdds.depolarizing_w, PosOdds.depolarizing_y]
        have hden : 0 < u.w * 1 + u.y * a := by nlinarith [u.y_nonneg]
        have huy : u.y ≤ u.w := (div_le_one huw).1 (by rwa [← OddsVec.yRatio_eq])
        rw [div_le_one hden]
        nlinarith
      exact ⟨hstep_eq, hxr_a, hy_ge', hy_le'⟩
  rcases hinv k with ⟨hxz, hxr, hyr_ge, _⟩
  set u := biasBoostIter A A k
  have huw : 0 < u.w := u.w_pos
  have hux : u.x ≤ a * u.w := (div_le_iff₀ huw).1 (by rwa [← OddsVec.xRatio_eq])
  have huy : a * u.w ≤ u.y := (le_div_iff₀ huw).1 (by rwa [← OddsVec.yRatio_eq])
  have htotA : A.total = 1 + 3 * a := by rw [OddsVec.total_eq]; simp [A]; ring
  have htotA_pos : 0 < 1 + 3 * a := by linarith
  rw [discardProb_Y, discardProb_Y, htotA]
  simp only [A, PosOdds.depolarizing_w, PosOdds.depolarizing_x, PosOdds.depolarizing_y,
    PosOdds.depolarizing_z]
  rw [div_le_div_iff₀ (mul_pos u.total_pos' htotA_pos) (mul_pos htotA_pos htotA_pos),
    OddsVec.total_eq]
  rw [← hxz]
  have hdiff_nn : 0 ≤ (1 + 3 * a) * (1 - a) * (a * u.w - u.x + a * (u.y - u.x)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  linarith

/-- Equation (15) (`main.tex:496-498`): cumulative discard probability of `n` sequential `Y`-boosts
starting from `A` (with error ratios `≤ a ≤ 1/2`) is at most `4 * a * n`; for
`n = biasBoostReps a = ⌊(1/a)^(1/3)⌋ - 1` this is at most `4 * a^(2/3)`. -/
theorem biasBoostIter_failProb_le {A : PosOdds} {a : ℝ}
    (ha0 : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hAx : A.xRatio ≤ a) (hAy : A.yRatio ≤ a) (hAz : A.zRatio ≤ a) (n : ℕ) :
    biasBoostFailProb A A n ≤ 4 * a * (n : ℝ) := by
  induction n with
  | zero => simp [biasBoostFailProb]
  | succ n ih =>
    rw [biasBoostFailProb]
    have ⟨hxn, _, hzn⟩ := biasBoostIter_ratio_bounds hAx hAy hAz hAx hAy hAz n
    have hpow_le : (2 * a) ^ n * a ≤ a := by
      have h1 : (2 * a) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith
    have hstep := discardProb_Y_le_two_add_two (le_trans hxn hpow_le) (le_trans hzn hpow_le) hAx hAz
    have hub := union_bound_step
      (biasBoostFailProb_nonneg A A n) (discardProb_nonneg .Y _ _) ih hstep
    push_cast
    linarith

/-- Equation (15) specialized to `biasBoostReps a`: failure probability is at most `4 * a^(2/3)`. -/
theorem biasBoostStage_failProb_le {A : PosOdds} {a : ℝ}
    (ha0 : 0 < a) (ha8 : a ≤ 1 / 8)
    (hAx : A.xRatio ≤ a) (hAy : A.yRatio ≤ a) (hAz : A.zRatio ≤ a) :
    biasBoostFailProb A A (biasBoostReps a) ≤ 4 * a ^ (2 / 3 : ℝ) := by
  have h1 := biasBoostIter_failProb_le (le_of_lt ha0) (by linarith) hAx hAy hAz (biasBoostReps a)
  have ⟨hm2, _, hy⟩ := biasBoost_exp_ineq ha0 ha8
  have hcast : ((biasBoostReps a : ℕ) : ℝ) ≤ (⌊(1 / a) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast Nat.sub_le _ 1
  calc biasBoostFailProb A A (biasBoostReps a)
      ≤ 4 * a * (biasBoostReps a : ℝ) := h1
    _ ≤ 4 * a * (⌊(1 / a) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by nlinarith
    _ = 4 * (a * (⌊(1 / a) ^ (1 / 3 : ℝ)⌋₊ : ℝ)) := by ring
    _ ≤ 4 * a ^ (2 / 3 : ℝ) := by linarith

/-! ### Section 2.6: Bias Busting Stage (`main.tex:501-593`) -/

/-- Equation (16) (`main.tex:510-521`): exact coordinates of
`([1, x, y, x] ⊕_X [1, α, β, α]) ⊕_Z [1, α, β, α]`. -/
theorem biasBustPair_exact {x y α β : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let out := biasBustPair (symXZ x y hx hy) (symXZ α β hα hβ)
    out.w = 1 + α * (x + x * β + y * α) ∧
    out.x = x * β + α * (β + y * β + x * α) ∧
    out.y = y * β ^ 2 + α * (x + x * β + α) ∧
    out.z = x * β + α * (1 + y + x * α) := by
  intro out
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [out, biasBustPair, symXZ, PosOdds.distill_Z_w, PosOdds.distill_X_w, PosOdds.distill_X_z]
    ring
  · simp [out, biasBustPair, symXZ, PosOdds.distill_Z_x, PosOdds.distill_X_x, PosOdds.distill_X_y]
    ring
  · simp [out, biasBustPair, symXZ, PosOdds.distill_Z_y, PosOdds.distill_X_x, PosOdds.distill_X_y]
    ring
  · simp [out, biasBustPair, symXZ, PosOdds.distill_Z_z, PosOdds.distill_X_w, PosOdds.distill_X_z]
    ring

/-- General un-decayed ratio bounds for Equation (16) (`main.tex:522-528`): works for arbitrary
un-decayed states `u, B : PosOdds` with `u.xRatio, u.zRatio ≤ x`, `u.yRatio ≤ y`,
`B.xRatio, B.zRatio ≤ α`, `B.yRatio ≤ β`, and `x ≤ 1`, `y ≤ 2/3`, `α ≤ 1/4`, `β ≤ 1/3`. -/
theorem biasBustPair_ratio_bounds {u B : PosOdds} {x y α β : ℝ}
    (hx_le : x ≤ 1) (hy_le : y ≤ 2 / 3) (hα_le : α ≤ 1 / 4) (hβ_le : β ≤ 1 / 3)
    (hux : u.xRatio ≤ x) (huy : u.yRatio ≤ y) (huz : u.zRatio ≤ x)
    (hBx : B.xRatio ≤ α) (hBy : B.yRatio ≤ β) (hBz : B.zRatio ≤ α) :
    (biasBustPair u B).xRatio ≤ x * β + 2 * α ∧
    (biasBustPair u B).yRatio ≤ y * β ^ 2 + 2 * α ∧
    (biasBustPair u B).zRatio ≤ x * β + 2 * α := by
  have hx0 : 0 ≤ x := le_trans u.xRatio_nonneg hux
  have hy0 : 0 ≤ y := le_trans u.yRatio_nonneg huy
  have hα0 : 0 ≤ α := le_trans B.xRatio_nonneg hBx
  have hβ0 : 0 ≤ β := le_trans B.yRatio_nonneg hBy
  set u1 := PosOdds.distill .X u B
  have ⟨hx1, hy1, hz1⟩ := distill_X_ratio_bounds u B
  have hx1' : u1.xRatio ≤ x + α := by linarith
  have hy1' : u1.yRatio ≤ y * β + x * α := by
    have h1 : u.yRatio * B.yRatio ≤ y * β := mul_le_mul huy hBy B.yRatio_nonneg hy0
    have h2 : u.zRatio * B.zRatio ≤ x * α := mul_le_mul huz hBz B.zRatio_nonneg hx0
    linarith
  have hz1' : u1.zRatio ≤ y * α + x * β := by
    have h1 : u.yRatio * B.zRatio ≤ y * α := mul_le_mul huy hBz B.zRatio_nonneg hy0
    have h2 : u.zRatio * B.yRatio ≤ x * β := mul_le_mul huz hBy B.yRatio_nonneg hx0
    linarith
  have ⟨hx2, hy2, hz2⟩ := distill_Z_ratio_bounds u1 B
  refine ⟨?_, ?_, ?_⟩
  · have h1 : u1.xRatio * B.yRatio ≤ (x + α) * β :=
      mul_le_mul hx1' hBy B.yRatio_nonneg (by linarith)
    have h2 : u1.yRatio * B.xRatio ≤ (y * β + x * α) * α :=
      mul_le_mul hy1' hBx B.xRatio_nonneg (by positivity)
    have hyβ : y * β ≤ 2 / 9 := by nlinarith
    have hxα : x * α ≤ 1 / 4 := by nlinarith
    change (PosOdds.distill .Z u1 B).xRatio ≤ _
    nlinarith
  · have h1 : u1.xRatio * B.xRatio ≤ (x + α) * α :=
      mul_le_mul hx1' hBx B.xRatio_nonneg (by linarith)
    have h2 : u1.yRatio * B.yRatio ≤ (y * β + x * α) * β :=
      mul_le_mul hy1' hBy B.yRatio_nonneg (by positivity)
    have hxβ : x * β ≤ 1 / 3 := by nlinarith
    change (PosOdds.distill .Z u1 B).yRatio ≤ _
    nlinarith
  · change (PosOdds.distill .Z u1 B).zRatio ≤ _
    nlinarith

/-- Equation (17), first inequality (`main.tex:533-550`): for any `u, B : PosOdds` with
`u.xRatio, u.zRatio ≤ x`, `u.yRatio ≤ y`, `B.xRatio, B.zRatio ≤ α`, `B.yRatio ≤ β`, and
`0 ≤ α, β ≤ 1`, the sum of the two discard probabilities in a bias-busting pair is at most
`8x + 4y + 4α + 4β`. -/
theorem biasBustPair_discardProb_le {u B : PosOdds} {x y α β : ℝ}
    (hα_le : α ≤ 1) (hβ_le : β ≤ 1)
    (hux : u.xRatio ≤ x) (huy : u.yRatio ≤ y) (huz : u.zRatio ≤ x)
    (hBx : B.xRatio ≤ α) (hBy : B.yRatio ≤ β) (hBz : B.zRatio ≤ α) :
    discardProb .X u.toOddsVec B.toOddsVec +
      discardProb .Z (PosOdds.distill .X u B).toOddsVec B.toOddsVec ≤
      8 * x + 4 * y + 4 * α + 4 * β := by
  have hx0 : 0 ≤ x := le_trans u.xRatio_nonneg hux
  have hy0 : 0 ≤ y := le_trans u.yRatio_nonneg huy
  have hα0 : 0 ≤ α := le_trans B.xRatio_nonneg hBx
  have hβ0 : 0 ≤ β := le_trans B.yRatio_nonneg hBy
  -- Helper: `discardProb .X u B ≤ u.yRatio + u.zRatio + B.yRatio + B.zRatio`.
  have hX_le : discardProb .X u.toOddsVec B.toOddsVec ≤ x + y + α + β := by
    rw [discardProb_X]
    have huw := u.w_pos; have hBw := B.w_pos
    have hut := u.total_pos'; have hBt := B.total_pos'
    have huy' : u.y ≤ y * u.w := (div_le_iff₀ huw).1 (by rwa [← OddsVec.yRatio_eq])
    have huz' : u.z ≤ x * u.w := (div_le_iff₀ huw).1 (by rwa [← OddsVec.zRatio_eq])
    have hBy' : B.y ≤ β * B.w := (div_le_iff₀ hBw).1 (by rwa [← OddsVec.yRatio_eq])
    have hBz' : B.z ≤ α * B.w := (div_le_iff₀ hBw).1 (by rwa [← OddsVec.zRatio_eq])
    have hu_le : u.w + u.x ≤ u.total := by
      rw [OddsVec.total_eq]; linarith [u.y_nonneg, u.z_nonneg]
    have hB_le : B.w + B.x ≤ B.total := by
      rw [OddsVec.total_eq]; linarith [B.y_nonneg, B.z_nonneg]
    have huw_le : u.w ≤ u.total := by
      rw [OddsVec.total_eq]; linarith [u.x_nonneg, u.y_nonneg, u.z_nonneg]
    have hBw_le : B.w ≤ B.total := by
      rw [OddsVec.total_eq]; linarith [B.x_nonneg, B.y_nonneg, B.z_nonneg]
    rw [div_le_iff₀ (mul_pos hut hBt)]
    have h1 : (u.w + u.x) * (B.y + B.z) ≤ u.total * ((α + β) * B.total) := by
      have hByz : B.y + B.z ≤ (α + β) * B.total := by nlinarith
      exact mul_le_mul hu_le hByz (by linarith [B.y_nonneg, B.z_nonneg]) (le_of_lt hut)
    have h2 : (u.y + u.z) * (B.w + B.x) ≤ ((x + y) * u.total) * B.total := by
      have huyz : u.y + u.z ≤ (x + y) * u.total := by nlinarith
      exact mul_le_mul huyz hB_le (by linarith [B.w_nonneg, B.x_nonneg]) (by positivity)
    linarith
  -- Helper: `discardProb .Z u1 B ≤ u1.xRatio + u1.yRatio + B.xRatio + B.yRatio`.
  set u1 := PosOdds.distill .X u B
  have ⟨hx1, hy1, _⟩ := distill_X_ratio_bounds u B
  have hx1' : u1.xRatio ≤ x + α := by linarith
  have hy1' : u1.yRatio ≤ y * β + x * α := by
    have h1 : u.yRatio * B.yRatio ≤ y * β := mul_le_mul huy hBy B.yRatio_nonneg hy0
    have h2 : u.zRatio * B.zRatio ≤ x * α := mul_le_mul huz hBz B.zRatio_nonneg hx0
    linarith
  have hZ_le : discardProb .Z u1.toOddsVec B.toOddsVec ≤ (x + α) + (y * β + x * α) + α + β := by
    rw [discardProb_Z]
    have huw := u1.w_pos; have hBw := B.w_pos
    have hut := u1.total_pos'; have hBt := B.total_pos'
    have hu1x' : u1.x ≤ (x + α) * u1.w := (div_le_iff₀ huw).1 (by rwa [← OddsVec.xRatio_eq])
    have hu1y' : u1.y ≤ (y * β + x * α) * u1.w := (div_le_iff₀ huw).1 (by rwa [← OddsVec.yRatio_eq])
    have hBx' : B.x ≤ α * B.w := (div_le_iff₀ hBw).1 (by rwa [← OddsVec.xRatio_eq])
    have hBy' : B.y ≤ β * B.w := (div_le_iff₀ hBw).1 (by rwa [← OddsVec.yRatio_eq])
    have hu_le : u1.w + u1.z ≤ u1.total := by
      rw [OddsVec.total_eq]; linarith [u1.x_nonneg, u1.y_nonneg]
    have hB_le : B.w + B.z ≤ B.total := by
      rw [OddsVec.total_eq]; linarith [B.x_nonneg, B.y_nonneg]
    have huw_le : u1.w ≤ u1.total := by
      rw [OddsVec.total_eq]; linarith [u1.x_nonneg, u1.y_nonneg, u1.z_nonneg]
    have hBw_le : B.w ≤ B.total := by
      rw [OddsVec.total_eq]; linarith [B.x_nonneg, B.y_nonneg, B.z_nonneg]
    rw [div_le_iff₀ (mul_pos hut hBt)]
    have h1 : (u1.w + u1.z) * (B.x + B.y) ≤ u1.total * ((α + β) * B.total) := by
      have hBxy : B.x + B.y ≤ (α + β) * B.total := by nlinarith
      exact mul_le_mul hu_le hBxy (by linarith [B.x_nonneg, B.y_nonneg]) (le_of_lt hut)
    have h2 : (u1.x + u1.y) * (B.w + B.z) ≤ ((x + α + (y * β + x * α)) * u1.total) * B.total := by
      have hnn : 0 ≤ x + α + (y * β + x * α) := by positivity
      have hu1xy : u1.x + u1.y ≤ (x + α + (y * β + x * α)) * u1.total := by nlinarith
      exact mul_le_mul hu1xy hB_le (by linarith [B.w_nonneg, B.z_nonneg]) (by positivity)
    linarith
  nlinarith

/-- Equation (17), second inequality (`main.tex:551`): when `y ≤ β`, `x ≤ 4α`, and `α ≤ β / 20`,
the pair failure probability is at most `10 β`. -/
theorem biasBustPair_discardProb_le_ten_beta {u B : PosOdds} {x y α β : ℝ}
    (hβ_le : β ≤ 1) (hy_le : y ≤ β) (hx_le : x ≤ 4 * α) (hαβ : α ≤ β / 20)
    (hux : u.xRatio ≤ x) (huy : u.yRatio ≤ y) (huz : u.zRatio ≤ x)
    (hBx : B.xRatio ≤ α) (hBy : B.yRatio ≤ β) (hBz : B.zRatio ≤ α) :
    biasBustPairFailProb u B ≤ 10 * β := by
  have hβ0 : 0 ≤ β := le_trans B.yRatio_nonneg hBy
  have hα_le : α ≤ 1 := by linarith
  have h1 := biasBustPairFailProb_le_sum u B
  have h2 := biasBustPair_discardProb_le hα_le hβ_le hux huy huz hBx hBy hBz
  linarith

/-- General inductive ratio bounds across `n` alternating `X`-then-`Z` bias-busting pairs starting
from `B` (`B.xRatio, B.zRatio ≤ α`, `B.yRatio ≤ β`, `0 ≤ α`, `3 * α ≤ β`, `β ≤ 1/3`):
for every `n`, `xRatio, zRatio ≤ 4α` and `yRatio ≤ β^(2n + 1) + 3α`. -/
theorem biasBustIter_ratio_bounds {B : PosOdds} {α β : ℝ}
    (hα0 : 0 ≤ α) (hαβ : 3 * α ≤ β) (hβ3 : β ≤ 1 / 3)
    (hBx : B.xRatio ≤ α) (hBy : B.yRatio ≤ β) (hBz : B.zRatio ≤ α) (n : ℕ) :
    (biasBustIter B B n).xRatio ≤ 4 * α ∧
    (biasBustIter B B n).yRatio ≤ β ^ (2 * n + 1) + 3 * α ∧
    (biasBustIter B B n).zRatio ≤ 4 * α := by
  have hβ0 : 0 ≤ β := by linarith
  have hα_le : α ≤ 1 / 4 := by linarith
  induction n with
  | zero =>
    simp only [biasBustIter, mul_zero, zero_add, pow_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  | succ n ih =>
    rw [biasBustIter]
    have hpow_le : β ^ (2 * n + 1) ≤ β := by
      have h1 : β ^ (2 * n + 1) ≤ β ^ 1 :=
        pow_le_pow_of_le_one hβ0 (by linarith) (by omega)
      simpa using h1
    have hx_le : 4 * α ≤ 1 := by linarith
    have hy_le : β ^ (2 * n + 1) + 3 * α ≤ 2 / 3 := by linarith
    have ⟨h1, h2, h3⟩ := biasBustPair_ratio_bounds hx_le hy_le hα_le hβ3
      ih.1 ih.2.1 ih.2.2 hBx hBy hBz
    refine ⟨by nlinarith, ?_, by nlinarith⟩
    have hpow_succ : β ^ (2 * n + 1) * β ^ 2 = β ^ (2 * (n + 1) + 1) := by
      rw [← pow_add]; ring_nf
    have hβ2 : β ^ 2 ≤ 1 / 9 := by nlinarith
    nlinarith

/-- Equation (18) (`main.tex:558-581`): after `n` alternating `X`-then-`Z` boost pairs with
`β^(2n) ≤ α` (in particular `n = biasBustReps α β = ⌈(1/2) log_β(α)⌉`), all three error ratios
drop below `4 α`. -/
theorem biasBustStage_four_alpha {B : PosOdds} {α β : ℝ}
    (hα0 : 0 < α) (hαβ : 3 * α ≤ β) (hβ3 : β ≤ 1 / 3)
    (hBx : B.xRatio ≤ α) (hBy : B.yRatio ≤ β) (hBz : B.zRatio ≤ α)
    {n : ℕ} (hn : (1 / 2 : ℝ) * (Real.log α / Real.log β) ≤ (n : ℝ)) :
    (biasBustIter B B n).xRatio ≤ 4 * α ∧
    (biasBustIter B B n).yRatio ≤ 4 * α ∧
    (biasBustIter B B n).zRatio ≤ 4 * α := by
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  have hlogβ_neg : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have ⟨hx, hy, hz⟩ := biasBustIter_ratio_bounds (le_of_lt hα0) hαβ hβ3 hBx hBy hBz n
  have hpow_le : β ^ (2 * n) ≤ α := by
    rw [← Real.log_le_log_iff (by positivity) hα0, Real.log_pow]
    have hmul : (2 * n : ℝ) * Real.log β ≤ Real.log α := by
      have h1 : Real.log α / Real.log β ≤ 2 * (n : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonpos_right h1 (le_of_lt hlogβ_neg)
      rwa [div_mul_cancel₀ _ (ne_of_lt hlogβ_neg)] at h2
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hmul
  have hy' : β ^ (2 * n + 1) ≤ α := by
    rw [pow_succ]
    nlinarith
  exact ⟨hx, by linarith, hz⟩

/-- Equation (18) instantiated at `n = biasBustReps α β = ⌈(1/2) log_β(α)⌉`. -/
theorem biasBustStage_four_alpha_reps {B : PosOdds} {α β : ℝ}
    (hα0 : 0 < α) (hαβ : 3 * α ≤ β) (hβ3 : β ≤ 1 / 3)
    (hBx : B.xRatio ≤ α) (hBy : B.yRatio ≤ β) (hBz : B.zRatio ≤ α) :
    (biasBustIter B B (biasBustReps α β)).xRatio ≤ 4 * α ∧
    (biasBustIter B B (biasBustReps α β)).yRatio ≤ 4 * α ∧
    (biasBustIter B B (biasBustReps α β)).zRatio ≤ 4 * α :=
  biasBustStage_four_alpha hα0 hαβ hβ3 hBx hBy hBz (Nat.le_ceil _)

/-- Bound on the bias-busting repetition count (`main.tex:584`): for `0 < a ≤ 1/8`, with
`β = a^(2/3)` and `α = exp(-a^(-1/3))`, both `(1/2) log_β(α)` and `⌈(1/2) log_β(α)⌉` are at most
`(1/a)^(1/3)`. -/
theorem biasBustStage_reps_le {a : ℝ} (ha0 : 0 < a) (ha8 : a ≤ 1 / 8) :
    let t := (1 / a) ^ (1 / 3 : ℝ)
    let α := Real.exp (-t)
    let β := a ^ (2 / 3 : ℝ)
    (1 / 2 : ℝ) * (Real.log α / Real.log β) ≤ t ∧
    ((biasBustReps α β : ℕ) : ℝ) ≤ t := by
  intro t α β
  have ht_ge : (2 : ℝ) ≤ t := by
    have h8 : (8 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
    have h2 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul
        (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have ht3 : t ^ (3 : ℝ) = 1 / a := by
    dsimp only [t]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have ha_eq : a = (t ^ (3 : ℝ))⁻¹ := by rw [ht3, one_div, inv_inv]
  have hlogβ : Real.log β = -2 * Real.log t := by
    dsimp only [β]
    rw [Real.log_rpow ha0, ha_eq, Real.log_inv, Real.log_rpow ht_pos]
    ring
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogt_ge : (69 / 100 : ℝ) < Real.log t := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht_ge
    linarith
  have hval : (1 / 2 : ℝ) * (Real.log α / Real.log β) = t / (4 * Real.log t) := by
    dsimp only [α]
    rw [Real.log_exp, hlogβ]
    field_simp [ne_of_gt hlogt_pos]
    ring
  have hhalf : t / (4 * Real.log t) ≤ t / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hlt_sub : t / (4 * Real.log t) ≤ t - 1 := by linarith
  refine ⟨by linarith, ?_⟩
  rw [biasBustReps, hval]
  have hceil_lt : (⌈t / (4 * Real.log t)⌉₊ : ℝ) < t / (4 * Real.log t) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-- For `0 < a ≤ 1/1000`, the bias-boost output bounds `α = exp(-a^(-1/3))` and `β = a^(2/3)`
satisfy `20 * α ≤ β` and `β ≤ 1/100` (`main.tex:554`). -/
theorem biasBoost_alpha_le_beta_div_twenty {a : ℝ} (ha0 : 0 < a) (ha1000 : a ≤ 1 / 1000) :
    let t := (1 / a) ^ (1 / 3 : ℝ)
    20 * Real.exp (-t) ≤ a ^ (2 / 3 : ℝ) ∧ a ^ (2 / 3 : ℝ) ≤ 1 / 100 := by
  intro t
  have ht_ge : (10 : ℝ) ≤ t := by
    have h1000 : (1000 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
    have h10 : (10 : ℝ) = (1000 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul
        (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    rw [h10]
    exact Real.rpow_le_rpow (by norm_num) h1000 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have ht3 : t ^ (3 : ℝ) = 1 / a := by
    dsimp only [t]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hβ_eq : a ^ (2 / 3 : ℝ) = (t ^ 2)⁻¹ := by
    have ha_eq : a = (t ^ (3 : ℝ))⁻¹ := by rw [ht3, one_div, inv_inv]
    rw [ha_eq, Real.inv_rpow (by positivity), ← Real.rpow_mul (le_of_lt ht_pos)]
    norm_num
  have hβ_le : a ^ (2 / 3 : ℝ) ≤ 1 / 100 := by
    rw [hβ_eq, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith : (100 : ℝ) ≤ t ^ 2)
  -- `20 * exp(-t) ≤ t⁻² ⇔ 20 * t² ≤ exp(t)`, proved via `t^8 / 8! ≤ exp(t)` for `t ≥ 10`.
  have hexp_ge : 20 * t ^ 2 ≤ Real.exp t := by
    have htay : t ^ 8 / (Nat.factorial 8 : ℝ) ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp t (le_of_lt ht_pos) 8
    have ht6 : (10 : ℝ) ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ (by norm_num) ht_ge 6
    have hfac : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hfac] at htay
    have hmul : 20 * t ^ 2 ≤ t ^ 8 / 40320 := by
      have : 20 * 40320 * t ^ 2 ≤ t ^ 6 * t ^ 2 := by nlinarith [sq_nonneg t]
      linarith [show t ^ 6 * t ^ 2 = t ^ 8 by ring]
    linarith
  have h20 : 20 * Real.exp (-t) ≤ a ^ (2 / 3 : ℝ) := by
    rw [hβ_eq, Real.exp_neg]
    have hmul : 20 * (Real.exp t)⁻¹ ≤ (t ^ 2)⁻¹ := by
      rw [mul_inv_le_iff₀ (Real.exp_pos t)]
      have := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.2 (sq_nonneg t))
      rwa [mul_comm (t ^ 2)⁻¹, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one] at this
    exact hmul
  exact ⟨h20, hβ_le⟩

/-- Equation (19) (`main.tex:583-589`): cumulative discard probability across `n` bias-busting
pairs starting from `B` (with `B.xRatio, B.zRatio ≤ α`, `B.yRatio ≤ β`, `20 * α ≤ β`,
`β ≤ 1 / 3`) is at most `10 * β * n`. -/
theorem biasBustIter_failProb_le {B : PosOdds} {α β : ℝ}
    (hα0 : 0 ≤ α) (hαβ : 20 * α ≤ β) (hβ3 : β ≤ 1 / 3)
    (hBx : B.xRatio ≤ α) (hBy : B.yRatio ≤ β) (hBz : B.zRatio ≤ α) (n : ℕ) :
    biasBustFailProb B B n ≤ 10 * β * (n : ℝ) := by
  have hβ0 : 0 ≤ β := by linarith
  induction n with
  | zero => simp [biasBustFailProb]
  | succ n ih =>
    rw [biasBustFailProb]
    have ⟨hxn, hyn, hzn⟩ := biasBustIter_ratio_bounds hα0 (by linarith) hβ3 hBx hBy hBz n
    have hpow_le : β ^ (2 * n + 1) ≤ β := by
      have h1 : β ^ (2 * n + 1) ≤ β ^ 1 := pow_le_pow_of_le_one hβ0 (by linarith) (by omega)
      simpa using h1
    -- For `n = 0`: `y_0 ≤ β`; for `n ≥ 1`: `β^(2n+1) + 3α ≤ β^3 + 3(β/20) ≤ β/9 + 3β/20 ≤ β`!
    have hyn_le_β : (biasBustIter B B n).yRatio ≤ β := by
      cases n with
      | zero => simpa [biasBustIter] using hBy
      | succ k =>
        have hpow3 : β ^ (2 * (k + 1) + 1) ≤ β ^ 3 :=
          pow_le_pow_of_le_one hβ0 (by linarith) (by omega)
        have hβ3_le : β ^ 3 ≤ β / 9 := by
          have hβ2 : β ^ 2 ≤ 1 / 9 := by nlinarith
          nlinarith [mul_nonneg hβ0 (sub_nonneg.2 hβ2)]
        linarith
    have hstep := biasBustPair_discardProb_le_ten_beta (by linarith) le_rfl le_rfl (by linarith)
      hxn hyn_le_β hzn hBx hBy hBz
    have hub := union_bound_step
      (biasBustFailProb_nonneg B B n) (biasBustPairFailProb_nonneg _ _) ih hstep
    push_cast
    linarith

/-- Equation (19) specialized to the output of a Bias Boosting stage (`0 < a ≤ 1/1000`):
the Bias Busting failure probability is at most `10 * a^(1/3) = 10 * √(a^(2/3))`
(`main.tex:588`). -/
theorem biasBustStage_failProb_le {B : PosOdds} {a : ℝ}
    (ha0 : 0 < a) (ha1000 : a ≤ 1 / 1000)
    (hBx : B.xRatio ≤ Real.exp (-((1 / a) ^ (1 / 3 : ℝ))))
    (hBy : B.yRatio ≤ a ^ (2 / 3 : ℝ))
    (hBz : B.zRatio ≤ Real.exp (-((1 / a) ^ (1 / 3 : ℝ)))) :
    let α := Real.exp (-((1 / a) ^ (1 / 3 : ℝ)))
    let β := a ^ (2 / 3 : ℝ)
    biasBustFailProb B B (biasBustReps α β) ≤ 10 * a ^ (1 / 3 : ℝ) ∧
    10 * a ^ (1 / 3 : ℝ) = 10 * Real.sqrt β := by
  intro α β
  have ⟨h20, hβ100⟩ := biasBoost_alpha_le_beta_div_twenty ha0 ha1000
  have ⟨_, hreps⟩ := biasBustStage_reps_le ha0 (by linarith)
  have h1 := biasBustIter_failProb_le (le_of_lt (Real.exp_pos _)) h20 (by linarith) hBx hBy hBz
    (biasBustReps α β)
  have hβ_pos : 0 ≤ β := Real.rpow_nonneg (le_of_lt ha0) _
  have hprod : β * (1 / a) ^ (1 / 3 : ℝ) = a ^ (1 / 3 : ℝ) := by
    dsimp only [β]
    rw [one_div, Real.inv_rpow (le_of_lt ha0), ← Real.rpow_neg (le_of_lt ha0), ← Real.rpow_add ha0]
    norm_num
  have hsqrt : Real.sqrt β = a ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [β]
    rw [← Real.rpow_mul (le_of_lt ha0)]
    norm_num
  refine ⟨?_, by rw [hsqrt]⟩
  calc biasBustFailProb B B (biasBustReps α β)
      ≤ 10 * β * (biasBustReps α β : ℝ) := h1
    _ ≤ 10 * β * (1 / a) ^ (1 / 3 : ℝ) := by nlinarith
    _ = 10 * (β * (1 / a) ^ (1 / 3 : ℝ)) := by ring
    _ = 10 * a ^ (1 / 3 : ℝ) := by rw [hprod]

/-- Threshold characterization on `main.tex:591`: `10 * a^(1/3) < 1/2` holds iff `a < 1/8000`
(`0.0125%`, slightly above `0.01%`). -/
theorem biasBust_failProb_lt_half_iff {a : ℝ} (ha0 : 0 < a) :
    10 * a ^ (1 / 3 : ℝ) < 1 / 2 ↔ a < 1 / 8000 := by
  have h20 : (1 / 20 : ℝ) = (1 / 8000 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (1 / 8000 : ℝ) = (1 / 20 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    norm_num
  constructor
  · intro h
    have h1 : a ^ (1 / 3 : ℝ) < (1 / 8000 : ℝ) ^ (1 / 3 : ℝ) := by linarith
    exact (Real.rpow_lt_rpow_iff (le_of_lt ha0) (by norm_num) (by norm_num)).1 h1
  · intro h
    have h1 : a ^ (1 / 3 : ℝ) < (1 / 8000 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (le_of_lt ha0) h (by norm_num)
    linarith

end Papers.arxiv_2311_10971
