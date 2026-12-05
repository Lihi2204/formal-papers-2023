module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "GM-rule
   and its applications to impartial games", arXiv:2311.03257, https://arxiv.org/abs/2311.03257.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03257.Games
public import Papers.arxiv_2311_03257.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pursuit of the Leaders, Range Absorption, and Finish-Line Stopping Times

This module formalizes under standard Lean axioms the pre-periodic pursuit-of-the-leaders
dynamics in the large-range regime `ℓ < vecRange x`, the exact partition of any GM-sequence into a
finite transient prefix `S_0 = {0, …, N}` and an absorbing periodic tail `S_∞ = {N + 1, …}` with a
quantitative step bound (linear in `vecRange x` and `ℓ` for fixed `n`, polynomial jointly), the
unconditional first-return divisibility law for pivots, and the finish-line stopping time
`gmFinishSteps` together with its exact coincidence with `mRuleSteps` for Exact Slow NIM
`NIM(n, n - 1)`.

## Main declarations

- `Papers.«arxiv-2311.03257».IsLeader`, `Papers.«arxiv-2311.03257».maxLeader`,
  `Papers.«arxiv-2311.03257».leaderCount`, `Papers.«arxiv-2311.03257».HasLeaderMultipleOf`:
  leader set `{i | x i - x (firstIdx n) ≤ ℓ}`, maximal leader, leader count `m(x, ℓ)`, warm-up
  bound `exists_le_pred_hasLeaderMultipleOf_gmSeq`, and leader-set monotonicity along `gmSeq`.
- `Papers.«arxiv-2311.03257».prefixVec`, `Papers.«arxiv-2311.03257».prefixVec_gmSeq_and_tail_eq`,
  `Papers.«arxiv-2311.03257».gmSeq_mul_leader_block`,
  `Papers.«arxiv-2311.03257».leaderCount_add_one_le_after_block`: prefix coupling over `m * ℓ`
  moves, exact `b * (m * ℓ)` leader-block jump formulas, and leader-set expansion within one
  additional `m * ℓ` block.
- `Papers.«arxiv-2311.03257».exists_le_vecRange_gmSeq_le`,
  `Papers.«arxiv-2311.03257».firstSmallRangeStep`, `Papers.«arxiv-2311.03257».lastLargeRangeStep`,
  `Papers.«arxiv-2311.03257».vecRange_gmSeq_le_iff_lastLargeRangeStep_lt`,
  `Papers.«arxiv-2311.03257».existsUnique_lastLargeRangeStep`,
  `Papers.«arxiv-2311.03257».lastLargeRangeStep_le`,
  `Papers.«arxiv-2311.03257».exists_first_return_gmPivot`: quantitative absorption into
  `{y | vecRange y ≤ ℓ}`, exact `S_0` / `S_∞` threshold characterization, and unconditional pivot
  return-step divisibility.
- `Papers.«arxiv-2311.03257».HasFinishCount`, `Papers.«arxiv-2311.03257».gmFinishSteps`,
  `Papers.«arxiv-2311.03257».hasFinishCount_gmSeq_iff_gmFinishSteps_le`,
  `Papers.«arxiv-2311.03257».gmFinishSteps_period_jump`,
  `Papers.«arxiv-2311.03257».gmFinishSteps_leader_block_dichotomy`,
  `Papers.«arxiv-2311.03257».gmFinishSteps_leader_block_of_one`,
  `Papers.«arxiv-2311.03257».mRuleSteps_eq_gmFinishSteps`: finish-line predicate, stopping time,
  fast period-jump and leader-block dichotomy reductions, and cross-section identity with
  `mRuleSteps`.
- `Papers.«arxiv-2311.03257».sec26_leader_join_exceeds_ell_steps_counterexample`,
  `Papers.«arxiv-2311.03257».sec26_block_jump_overshoots_entry_counterexample`,
  `Papers.«arxiv-2311.03257».sec27_finish_never_reached_n_eq_one_counterexample`,
  `Papers.«arxiv-2311.03257».sec27_branch_swap_counterexample`,
  `Papers.«arxiv-2311.03257».sec27_finish_block_drop_and_rem_counterexample`: verified boundary
  counterexamples.

## Source correspondence

- `main.tex`, Section 1(iv) (lines 263–284), Section 2.4 Lemma 3
  (`\label{l3}`, lines 728–764), Section 2.6 (`\label{ss-racing}`, lines 842–905), Section 2.7
  (lines 906–937), and Section 4 (lines 1158–1171).

## Formalization notes

- In Section 2.6 (`\label{ss-racing}`, lines 896–899), after `q * (m * ℓ)` moves with
  `q = ⌊(x_{m+1} - x_m) / ℓ⌋`, coordinate `m + 1` satisfies `z_{m+1} - z_m < ℓ` (hence
  `z_{m+1} - z_1 < 2 * ℓ`), and joins the leader set within at most `m * ℓ` further moves rather
  than `ℓ` moves (`sec26_leader_join_exceeds_ell_steps_counterexample` on `![2, 3, 5, 7]` for
  `n = 4, ℓ = 3`; repaired in `leaderCount_add_one_le_after_block`). Moreover, the `q * (m * ℓ)`
  leader-block jump can step strictly past the exact entry step `N + 1` of `S_∞` while remaining
  inside the absorbing set `S_∞` (`sec26_block_jump_overshoots_entry_counterexample` on `![0, 9]`
  for `n = 2, ℓ = 3`, where `N + 1 = 6` while `q * (m * ℓ) = 9`). Line 903 also writes
  `range(x^N) ≤ ℓ` as a typographical slip for `range(x^N) > ℓ` when describing the last vector of
  `S_0` (compare lines 848–849).
- In Section 2.7 (lines 909–935), reaching `d` coordinates at most `c` from an unfinished vector
  requires `2 ≤ n` (`sec27_finish_never_reached_n_eq_one_counterexample` at `n = d = 1, ℓ = 2`,
  `x = ![2]`, where the unique coordinate is pivotal at every move); lines 929–934 interchange
  the `<` and `≥` branch conditions when comparing the finish estimate with the catch-up estimate
  (`sec27_branch_swap_counterexample` on `![0, 2, 10]` for `n = 3, ℓ = 2, d = 2`); and per `m * ℓ`
  block, coordinate `x_d` drops by `Δ = (m - 1) * ℓ` when `d ≤ m` and `Δ = m * ℓ` when `d > m`
  (rather than `ℓ` per block as in `N_1 = m * ℓ * ⌊x_d / ℓ⌋`), with at most `m * ℓ` remaining steps
  after the last safe block jump rather than `ℓ` (`sec27_finish_block_drop_and_rem_counterexample`
  on `![2, 4, 4, 100]` for `n = 4, ℓ = 2, d = 2`; repaired in `gmFinishSteps_leader_block_dichotomy`
  and `gmFinishSteps_leader_block_of_one`).
-/

@[expose] public section

namespace Papers.arxiv_2311_03257

/-! ### Leaders, maximal leader, warm-up bound, and leader-set persistence -/

/-- Coordinate `i : Fin n` is a leader of `x : Fin n → ℤ` with parameter `ℓ` if its distance from
the first coordinate satisfies `x i - x (firstIdx n) ≤ ℓ`. -/
def IsLeader {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) : Prop :=
  x i - x (firstIdx n) ≤ ℓ

/-- Definitional unfolding of `IsLeader`. -/
theorem isLeader_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    IsLeader ℓ x i = (x i - x (firstIdx n) ≤ ℓ) := rfl

/-- Characterization of `IsLeader ℓ x i` via `x i - x (firstIdx n) ≤ ℓ`. -/
@[grind =] theorem isLeader_iff {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    IsLeader ℓ x i ↔ x i - x (firstIdx n) ≤ ℓ := Iff.rfl

/-- Decidability of `IsLeader ℓ x i`. -/
instance instDecidableIsLeader {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    Decidable (IsLeader ℓ x i) :=
  decidable_of_iff _ (isLeader_iff ℓ x i).symm

/-- The first coordinate `firstIdx n` is always a leader for every `ℓ : ℕ`. -/
@[simp] theorem isLeader_firstIdx {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    IsLeader ℓ x (firstIdx n) := by
  rw [isLeader_iff, sub_self]; exact Int.natCast_nonneg ℓ

/-- The maximal leader index in `Fin n`, defined as the greatest index `i` satisfying
`x i - x (firstIdx n) ≤ ℓ`. -/
def maxLeader {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : Fin n :=
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i - x (firstIdx n) ≤ ℓ)
  have hS : S.Nonempty := ⟨firstIdx n, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isLeader_firstIdx ℓ x⟩⟩
  S.max' hS

/-- The number of leaders up to `maxLeader ℓ x`, valued in `{1, …, n}`. -/
def leaderCount {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : ℕ :=
  (maxLeader ℓ x).1 + 1

/-- Definitional unfolding of `leaderCount`. -/
theorem leaderCount_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    leaderCount ℓ x = (maxLeader ℓ x).1 + 1 := rfl

/-- `maxLeader ℓ x` is always a leader of `x`. -/
theorem isLeader_maxLeader {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    IsLeader ℓ x (maxLeader ℓ x) := by
  unfold maxLeader
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i - x (firstIdx n) ≤ ℓ)
  have hS : S.Nonempty := ⟨firstIdx n, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isLeader_firstIdx ℓ x⟩⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).2

/-- Every leader index `i` is bounded above by `maxLeader ℓ x`. -/
theorem le_maxLeader_of_isLeader {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {i : Fin n}
    (hi : IsLeader ℓ x i) : i ≤ maxLeader ℓ x := by
  unfold maxLeader
  set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x j - x (firstIdx n) ≤ ℓ)
  have hS : S.Nonempty := ⟨firstIdx n, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isLeader_firstIdx ℓ x⟩⟩
  exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Every vector `x : Fin n → ℤ` has `1 ≤ leaderCount ℓ x`. -/
theorem one_le_leaderCount {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    1 ≤ leaderCount ℓ x := Nat.succ_le_succ (Nat.zero_le _)

/-- Every vector `x : Fin n → ℤ` has `leaderCount ℓ x ≤ n`. -/
theorem leaderCount_le {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    leaderCount ℓ x ≤ n := (maxLeader ℓ x).2

/-- On a monotone vector `x`, `IsLeader ℓ x` is downward-closed in `Fin n`. -/
theorem isLeader_of_le_of_monotone {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hmono : Monotone x) {i j : Fin n} (hij : i ≤ j) (hj : IsLeader ℓ x j) :
    IsLeader ℓ x i := by
  rw [isLeader_iff] at hj ⊢
  linarith [hmono hij]

/-- On a monotone vector `x`, `i` is a leader if and only if `i.1 < leaderCount ℓ x`. -/
theorem isLeader_iff_lt_leaderCount {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hmono : Monotone x) (i : Fin n) :
    IsLeader ℓ x i ↔ i.1 < leaderCount ℓ x := by
  rw [leaderCount_def, Nat.lt_succ_iff]
  exact ⟨fun hi ↦ le_maxLeader_of_isLeader hi,
    fun hle ↦ isLeader_of_le_of_monotone hmono hle (isLeader_maxLeader ℓ x)⟩

/-- On a monotone vector `x`, all `n` coordinates are leaders if and only if `vecRange x ≤ ℓ`. -/
theorem leaderCount_eq_iff_vecRange_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hmono : Monotone x) :
    leaderCount ℓ x = n ↔ vecRange x ≤ ℓ := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [vecRange_def, ← isLeader_iff ℓ x (lastIdx n), isLeader_iff_lt_leaderCount hmono (lastIdx n),
    val_lastIdx]
  have hle := leaderCount_le ℓ x
  omega

/-- On a monotone vector `x`, the leaders form a proper prefix `leaderCount ℓ x < n` if and only if
`ℓ < vecRange x`. -/
theorem leaderCount_lt_iff_lt_vecRange {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hmono : Monotone x) :
    leaderCount ℓ x < n ↔ (ℓ : ℤ) < vecRange x := by
  have hle := leaderCount_le ℓ x
  rw [← not_le (a := vecRange x), ← leaderCount_eq_iff_vecRange_le hmono]
  omega

/-- Predicate asserting that `x : Fin n → ℤ` contains a leader coordinate divisible by `ℓ`. -/
def HasLeaderMultipleOf {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, IsLeader ℓ x i ∧ (ℓ : ℤ) ∣ x i

/-- Definitional unfolding of `HasLeaderMultipleOf`. -/
theorem hasLeaderMultipleOf_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    HasLeaderMultipleOf ℓ x = (∃ i : Fin n, IsLeader ℓ x i ∧ (ℓ : ℤ) ∣ x i) := rfl

/-- Characterization of `HasLeaderMultipleOf ℓ x`. -/
@[grind =] theorem hasLeaderMultipleOf_iff {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    HasLeaderMultipleOf ℓ x ↔ ∃ i : Fin n, IsLeader ℓ x i ∧ (ℓ : ℤ) ∣ x i := Iff.rfl

/-- Decidability of `HasLeaderMultipleOf ℓ x` on finite integer vectors. -/
instance instDecidableHasLeaderMultipleOf {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    Decidable (HasLeaderMultipleOf ℓ x) :=
  decidable_of_iff _ (hasLeaderMultipleOf_iff ℓ x).symm

/-- Every vector satisfying `HasLeaderMultipleOf ℓ x` also satisfies `HasMultipleOf ℓ x`. -/
theorem HasLeaderMultipleOf.hasMultipleOf {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h : HasLeaderMultipleOf ℓ x) : HasMultipleOf ℓ x := by
  rcases h with ⟨i, -, hi⟩
  exact ⟨i, hi⟩

/-- On a monotone vector with `vecRange x ≤ ℓ`, `HasMultipleOf ℓ x` gives `HasLeaderMultipleOf ℓ x`.
-/
theorem hasLeaderMultipleOf_of_vecRange_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ) :
    HasLeaderMultipleOf ℓ x := by
  rcases hmult with ⟨i, hi⟩
  exact ⟨i, (sub_le_vecRange hmono (firstIdx n) i).trans hrange, hi⟩

/-- Warm-up bound: when `2 ≤ ℓ` and `HasMultipleOf ℓ x`, within at most `ℓ - 1` GM-moves a leader
coordinate divisible by `ℓ` appears. -/
theorem exists_le_pred_hasLeaderMultipleOf_gmSeq {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmult : HasMultipleOf ℓ x) :
    ∃ t₀ ≤ ℓ - 1, HasLeaderMultipleOf ℓ (gmSeq ℓ x t₀) := by
  by_contra hnone
  push Not at hnone
  have hfirst : ∀ t ≤ ℓ - 1, gmSeq ℓ x t (firstIdx n) = x (firstIdx n) - (t : ℤ) := fun t ht ↦
    gmSeq_of_forall_ne_gmPivot ℓ x t (firstIdx n) fun s hs hpiv ↦
      hnone s (by omega) ⟨firstIdx n, isLeader_firstIdx ℓ _,
        hpiv ▸ gmPivot_dvd (hasMultipleOf_gmSeq hmult s)⟩
  have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := by omega
  let t₀ : ℕ := (x (firstIdx n) % (ℓ : ℤ)).toNat
  have ht₀_cast : (t₀ : ℤ) = x (firstIdx n) % (ℓ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hℓ_pos.ne')
  have ht₀_le : t₀ ≤ ℓ - 1 := by
    have := Int.emod_lt_of_pos (x (firstIdx n)) hℓ_pos; omega
  have hdvd : (ℓ : ℤ) ∣ gmSeq ℓ x t₀ (firstIdx n) := by
    rw [hfirst t₀ ht₀_le, ht₀_cast]
    exact ⟨x (firstIdx n) / (ℓ : ℤ), by linarith [Int.mul_ediv_add_emod (x (firstIdx n)) (ℓ : ℤ)]⟩
  exact hnone t₀ ht₀_le ⟨firstIdx n, isLeader_firstIdx ℓ _, hdvd⟩

/-- Whenever `HasLeaderMultipleOf ℓ x` holds, the GM-pivot `gmPivot ℓ x` is itself a leader. -/
theorem isLeader_gmPivot {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hlead : HasLeaderMultipleOf ℓ x) :
    IsLeader ℓ x (gmPivot ℓ x) := by
  rcases hlead with ⟨i, hi_lead, hi_dvd⟩
  rw [isLeader_iff] at hi_lead ⊢
  linarith [gmPivot_le_of_dvd hi_dvd]

/-- When `HasLeaderMultipleOf ℓ x` and `ℓ < vecRange x`, the GM-pivot is distinct from `lastIdx n`.
-/
theorem gmPivot_ne_lastIdx_of_lt_vecRange {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hlead : HasLeaderMultipleOf ℓ x) (hrange : (ℓ : ℤ) < vecRange x) :
    gmPivot ℓ x ≠ lastIdx n := by
  have hp := isLeader_gmPivot hlead
  rw [isLeader_iff] at hp
  rw [vecRange_def] at hrange
  intro heq
  rw [heq] at hp
  linarith

/-- When `HasLeaderMultipleOf ℓ x` and `ℓ < vecRange x`, one GM-move does not increase `vecRange`.
-/
theorem vecRange_gmMove_le_of_lt_vecRange {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hlead : HasLeaderMultipleOf ℓ x) (hrange : (ℓ : ℤ) < vecRange x) :
    vecRange (gmMove ℓ x) ≤ vecRange x :=
  vecRange_gmMove_le_of_gmPivot_ne_lastIdx (gmPivot_ne_lastIdx_of_lt_vecRange hlead hrange)

/-- When `2 ≤ ℓ` and `HasLeaderMultipleOf ℓ x`, every leader of `x` remains a leader of
`gmMove ℓ x`. -/
theorem isLeader_gmMove_of_isLeader {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {i : Fin n}
    (hℓ : 2 ≤ ℓ) (hlead : HasLeaderMultipleOf ℓ x) (hi : IsLeader ℓ x i) :
    IsLeader ℓ (gmMove ℓ x) i := by
  by_cases hi_piv : i = gmPivot ℓ x
  · subst hi_piv
    by_cases hp : gmPivot ℓ x = firstIdx n
    · rw [hp]; exact isLeader_firstIdx ℓ _
    · rw [isLeader_iff] at hi ⊢
      have hp_dvd : (ℓ : ℤ) ∣ x (gmPivot ℓ x) := gmPivot_dvd hlead.hasMultipleOf
      have hne_eq : x (gmPivot ℓ x) - x (firstIdx n) ≠ ℓ := fun heq ↦ by
        have hx0 : x (firstIdx n) = x (gmPivot ℓ x) - (ℓ : ℤ) := by linarith
        have hle0 := gmPivot_le_of_dvd (hx0 ▸ dvd_sub hp_dvd (dvd_refl (ℓ : ℤ)))
        omega
      rw [gmMove_gmPivot ℓ x, gmMove_of_ne ℓ x (Ne.symm hp)]
      omega
  · rw [isLeader_iff] at hi ⊢
    rw [gmMove_of_ne ℓ x hi_piv]
    linarith [sub_one_le_gmMove ℓ x (firstIdx n)]

/-- When `2 ≤ ℓ`, `HasLeaderMultipleOf ℓ` is preserved by `gmMove ℓ`. -/
theorem hasLeaderMultipleOf_gmMove {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hlead : HasLeaderMultipleOf ℓ x) :
    HasLeaderMultipleOf ℓ (gmMove ℓ x) :=
  ⟨gmPivot ℓ x, isLeader_gmMove_of_isLeader hℓ hlead (isLeader_gmPivot hlead),
    by simpa [gmMove_gmPivot] using gmPivot_dvd hlead.hasMultipleOf⟩

/-- When `2 ≤ ℓ`, `HasLeaderMultipleOf ℓ` persists at every step of `gmSeq ℓ x`. -/
theorem hasLeaderMultipleOf_gmSeq {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hlead : HasLeaderMultipleOf ℓ x) (t : ℕ) :
    HasLeaderMultipleOf ℓ (gmSeq ℓ x t) := by
  induction t with
  | zero => exact hlead
  | succ t ih => rw [gmSeq_succ]; exact hasLeaderMultipleOf_gmMove hℓ ih

/-- When `2 ≤ ℓ` and `HasLeaderMultipleOf ℓ x`, `leaderCount ℓ` does not decrease under `gmMove ℓ`.
-/
theorem leaderCount_le_gmMove {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hlead : HasLeaderMultipleOf ℓ x) :
    leaderCount ℓ x ≤ leaderCount ℓ (gmMove ℓ x) :=
  Nat.succ_le_succ (le_maxLeader_of_isLeader
    (isLeader_gmMove_of_isLeader hℓ hlead (isLeader_maxLeader ℓ x)))

/-- When `2 ≤ ℓ` and `HasLeaderMultipleOf ℓ x`, `t ↦ leaderCount ℓ (gmSeq ℓ x t)` is monotone. -/
theorem leaderCount_gmSeq_mono {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hlead : HasLeaderMultipleOf ℓ x) :
    Monotone (fun t : ℕ ↦ leaderCount ℓ (gmSeq ℓ x t)) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [gmSeq_succ]; exact leaderCount_le_gmMove hℓ (hasLeaderMultipleOf_gmSeq hℓ hlead t)

/-! ### Prefix coupling, macro-block jumps, and leader-set expansion -/

/-- The length-`m` prefix `(x 0, …, x (m - 1))` of a vector `x : Fin n → ℤ` for `m ≤ n`. -/
def prefixVec {n : ℕ} (m : ℕ) (hm : m ≤ n) (x : Fin n → ℤ) : Fin m → ℤ :=
  fun i ↦ x ⟨i.1, i.2.trans_le hm⟩

/-- Definitional unfolding of `prefixVec`. -/
theorem prefixVec_def {n : ℕ} (m : ℕ) (hm : m ≤ n) (x : Fin n → ℤ) :
    prefixVec m hm x = fun i ↦ x ⟨i.1, i.2.trans_le hm⟩ := rfl

/-- Coordinatewise evaluation of `prefixVec`. -/
@[simp, grind =] theorem prefixVec_apply {n : ℕ} (m : ℕ) (hm : m ≤ n) (x : Fin n → ℤ)
    (i : Fin m) :
    prefixVec m hm x i = x ⟨i.1, i.2.trans_le hm⟩ := rfl

/-- Any prefix of a monotone vector `x : Fin n → ℤ` is monotone. -/
theorem monotone_prefixVec {n : ℕ} {m : ℕ} (hm : m ≤ n) {x : Fin n → ℤ} (hmono : Monotone x) :
    Monotone (prefixVec m hm x) := fun _ _ hij ↦ hmono hij

private theorem vecRange_prefixVec {n m : ℕ} [NeZero n] [NeZero m] (hm : m ≤ n) (x : Fin n → ℤ) :
    vecRange (prefixVec m hm x) = x ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (NeZero.pos m)
      Nat.one_pos) hm⟩ - x (firstIdx n) := rfl

private theorem gmMove_prefix_step_of_tail_gt {n m ℓ : ℕ} [NeZero n] [NeZero m] (hm : m ≤ n)
    {x : Fin n → ℤ} (hy_mult : HasMultipleOf ℓ (prefixVec m hm x))
    (htail : ∀ i : Fin n, m ≤ i.1 →
      prefixVec m hm x (gmPivot ℓ (prefixVec m hm x)) < x i) :
    prefixVec m hm (gmMove ℓ x) = gmMove ℓ (prefixVec m hm x) ∧
      ∀ i : Fin n, m ≤ i.1 → gmMove ℓ x i = x i - 1 := by
  let y := prefixVec m hm x
  let py : Fin m := gmPivot ℓ y
  let px : Fin n := ⟨py.1, py.2.trans_le hm⟩
  have hpx : gmPivot ℓ x = px := gmPivot_eq_of_isPivot (gmPivot_dvd hy_mult)
    (fun j hj_dvd ↦ if hj : j.1 < m then gmPivot_le_of_dvd (x := y) (j := ⟨j.1, hj⟩) hj_dvd
      else (htail j (Nat.le_of_not_lt hj)).le)
    (fun j hj_dvd hj_eq ↦ if hj : j.1 < m then
      le_gmPivot_of_dvd_of_eq (x := y) (j := ⟨j.1, hj⟩) hj_dvd hj_eq
      else absurd hj_eq (htail j (Nat.le_of_not_lt hj)).ne')
  refine ⟨funext fun i ↦ ?_, fun i hi ↦ gmMove_of_ne ℓ x fun heq ↦ by
    rw [hpx] at heq; have hv := congrArg Fin.val heq; dsimp [px] at hv; omega⟩
  rw [prefixVec_apply, gmMove_apply, gmMove_apply, hpx]
  have heq_iff : (⟨i.1, i.2.trans_le hm⟩ : Fin n) = px ↔ i = py := by
    constructor <;> intro h <;> ext <;> simpa [px] using congrArg Fin.val h
  simp only [heq_iff, py, y, prefixVec_apply]

private theorem gmMove_prefix_step_of_gmPivot_lt {n m ℓ : ℕ} [NeZero n] [NeZero m] (hm : m ≤ n)
    {x : Fin n → ℤ} (hmult : HasMultipleOf ℓ x) (hp : (gmPivot ℓ x).1 < m) :
    prefixVec m hm (gmMove ℓ x) = gmMove ℓ (prefixVec m hm x) ∧
      ∀ i : Fin n, m ≤ i.1 → gmMove ℓ x i = x i - 1 := by
  let py : Fin m := ⟨(gmPivot ℓ x).1, hp⟩
  have hpy_eq : gmPivot ℓ (prefixVec m hm x) = py := gmPivot_eq_of_isPivot (gmPivot_dvd hmult)
    (fun j hj_dvd ↦ gmPivot_le_of_dvd (x := x) (j := ⟨j.1, j.2.trans_le hm⟩) hj_dvd)
    (fun j hj_dvd hj_eq ↦ le_gmPivot_of_dvd_of_eq (x := x) (j := ⟨j.1, j.2.trans_le hm⟩)
      hj_dvd hj_eq)
  refine ⟨funext fun i ↦ ?_, fun i hi ↦ gmMove_of_ne ℓ x fun heq ↦ by rw [heq] at hi; omega⟩
  rw [prefixVec_apply, gmMove_apply, gmMove_apply, hpy_eq]
  have heq_iff : (⟨i.1, i.2.trans_le hm⟩ : Fin n) = gmPivot ℓ x ↔ i = py := by
    constructor <;> intro h <;> ext <;> simpa [py] using congrArg Fin.val h
  simp only [heq_iff, prefixVec_apply]

/-- One-block prefix coupling: if the first `m` coordinates (`1 ≤ m < n`) of a monotone vector `x`
have range at most `ℓ` and contain a multiple of `ℓ`, while coordinate `m` exceeds coordinate
`m - 1` by at least `ℓ`, then during the first `m * ℓ` GM-moves the prefix evolves identically to
`gmSeq ℓ (prefixVec m hm.le x)` and every coordinate `i` with `m ≤ i.1` decreases by `1` at every
step. -/
theorem prefixVec_gmSeq_and_tail_eq {n m ℓ : ℕ} [NeZero n] [NeZero m] (hm : m < n)
    {x : Fin n → ℤ} (hℓ : 2 ≤ ℓ) (hmono : Monotone x)
    (hrange_pref : x ⟨m - 1, by omega⟩ - x (firstIdx n) ≤ ℓ)
    (hmult_pref : HasMultipleOf ℓ (prefixVec m hm.le x))
    (hgap : (ℓ : ℤ) ≤ x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) :
    ∀ t ≤ m * ℓ,
      prefixVec m hm.le (gmSeq ℓ x t) = gmSeq ℓ (prefixVec m hm.le x) t ∧
        ∀ i : Fin n, m ≤ i.1 → gmSeq ℓ x t i = x i - (t : ℤ) := by
  let y : Fin m → ℤ := prefixVec m hm.le x
  have hy_mono : Monotone y := monotone_prefixVec hm.le hmono
  have hy_range : vecRange y ≤ ℓ := by rwa [vecRange_prefixVec hm.le x]
  let S_all : Finset ℕ := (Finset.range (m * ℓ)).filter
    (fun s ↦ gmPivot ℓ (gmSeq ℓ y s) = lastIdx m)
  have hS_all_card : S_all.card = ℓ := by
    have hper := gmSeq_sub_gmSeq_add_period hℓ hy_mono hmult_pref hy_range (lastIdx m) 0
    rw [gmSeq_zero, Nat.zero_add, gmSeq_apply_eq_sub_card ℓ y (m * ℓ) (lastIdx m)] at hper
    set R_all : Finset ℕ := (Finset.range (m * ℓ)).filter
      (fun s ↦ ¬ gmPivot ℓ (gmSeq ℓ y s) = lastIdx m)
    have hR_nat : R_all.card = (m - 1) * ℓ := by exact_mod_cast (by linarith :
      (R_all.card : ℤ) = ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ))
    have hpart : S_all.card + R_all.card = m * ℓ := by
      simpa [S_all, R_all, Finset.card_range] using
        Finset.card_filter_add_card_filter_not (s := Finset.range (m * ℓ))
          (p := fun s ↦ gmPivot ℓ (gmSeq ℓ y s) = lastIdx m)
    have hmul : m * ℓ = ℓ + (m - 1) * ℓ := by
      calc m * ℓ = (1 + (m - 1)) * ℓ := by rw [Nat.add_sub_of_le (NeZero.pos m)]
        _ = ℓ + (m - 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]
    omega
  intro t
  induction t with
  | zero => intro _; exact ⟨rfl, fun _ _ ↦ by simp⟩
  | succ t ih =>
    intro ht_succ
    have ht_lt : t < m * ℓ := Nat.lt_of_succ_le ht_succ
    obtain ⟨hpref_t, htail_t⟩ := ih ht_lt.le
    let S_t : Finset ℕ := (Finset.range t).filter (fun s ↦ gmPivot ℓ (gmSeq ℓ y s) = lastIdx m)
    have hsub : S_t ⊆ S_all := Finset.filter_subset_filter _ (Finset.range_mono ht_lt.le)
    have hcard_le : S_t.card ≤ ℓ := hS_all_card ▸ Finset.card_le_card hsub
    have hy_last : gmSeq ℓ y t (lastIdx m) = x ⟨m - 1, by omega⟩ - (t : ℤ) + (S_t.card : ℤ) := by
      rw [gmSeq_apply_eq_sub_card ℓ y t (lastIdx m)]
      set R_t : Finset ℕ := (Finset.range t).filter
        (fun s ↦ ¬ gmPivot ℓ (gmSeq ℓ y s) = lastIdx m)
      have hpart_t : S_t.card + R_t.card = t := by
        simpa [S_t, R_t, Finset.card_range] using
          Finset.card_filter_add_card_filter_not (s := Finset.range t)
            (p := fun s ↦ gmPivot ℓ (gmSeq ℓ y s) = lastIdx m)
      have hpart_int : (S_t.card : ℤ) + (R_t.card : ℤ) = (t : ℤ) := by exact_mod_cast hpart_t
      have hyl : y (lastIdx m) = x ⟨m - 1, by omega⟩ := rfl
      rw [hyl]; linarith
    have hx_m : gmSeq ℓ x t ⟨m, hm⟩ = x ⟨m, hm⟩ - (t : ℤ) := htail_t ⟨m, hm⟩ le_rfl
    have hmono_xt := monotone_gmSeq ℓ hmono t
    have hmono_yt := monotone_gmSeq ℓ hy_mono t
    have hmult_yt := hasMultipleOf_gmSeq hmult_pref t
    have htail_gt : ∀ i : Fin n, m ≤ i.1 →
        gmSeq ℓ y t (gmPivot ℓ (gmSeq ℓ y t)) < gmSeq ℓ x t i := fun i hi ↦ by
      have hmi : gmSeq ℓ x t ⟨m, hm⟩ ≤ gmSeq ℓ x t i := hmono_xt hi
      rcases lt_or_eq_of_le hcard_le with hlt_c | heq_c
      · have hlt_cast : (S_t.card : ℤ) < (ℓ : ℤ) := by exact_mod_cast hlt_c
        linarith [hmono_yt (le_lastIdx (gmPivot ℓ (gmSeq ℓ y t)))]
      · have hS_eq : S_t = S_all := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hnot_last : gmPivot ℓ (gmSeq ℓ y t) ≠ lastIdx m := fun hpiv_last ↦ by
          have hmem : t ∈ S_all := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, hpiv_last⟩
          rw [← hS_eq] at hmem
          exact (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1).false
        have heq_cast : (S_t.card : ℤ) = (ℓ : ℤ) := by exact_mod_cast heq_c
        linarith [lt_of_gmPivot_lt hmult_yt hmono_yt (lt_lastIdx_iff.mpr hnot_last)]
    have hstep := gmMove_prefix_step_of_tail_gt (ℓ := ℓ) hm.le
      (by rwa [hpref_t] : HasMultipleOf ℓ (prefixVec m hm.le (gmSeq ℓ x t)))
      (by simpa only [hpref_t] using htail_gt)
    exact ⟨by rw [gmSeq_succ, gmSeq_succ, hstep.1, hpref_t],
      fun i hi ↦ by rw [gmSeq_succ, hstep.2 i hi, htail_t i hi]; push_cast; ring⟩

/-- One-block jump formula: under the hypotheses of `prefixVec_gmSeq_and_tail_eq`, after `m * ℓ`
GM-moves every coordinate `i` with `i.1 < m` decreases by `(m - 1) * ℓ` and every coordinate `i`
with `m ≤ i.1` decreases by `m * ℓ`. -/
theorem gmSeq_leader_block {n m ℓ : ℕ} [NeZero n] [NeZero m] (hm : m < n)
    {x : Fin n → ℤ} (hℓ : 2 ≤ ℓ) (hmono : Monotone x)
    (hrange_pref : x ⟨m - 1, by omega⟩ - x (firstIdx n) ≤ ℓ)
    (hmult_pref : HasMultipleOf ℓ (prefixVec m hm.le x))
    (hgap : (ℓ : ℤ) ≤ x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) (i : Fin n) :
    gmSeq ℓ x (m * ℓ) i =
      if i.1 < m then x i - ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) else x i - (m : ℤ) * (ℓ : ℤ) := by
  obtain ⟨hpref, htail⟩ := prefixVec_gmSeq_and_tail_eq hm hℓ hmono hrange_pref hmult_pref hgap
    (m * ℓ) le_rfl
  split_ifs with hi
  · let y := prefixVec m hm.le x
    have hy_range : vecRange y ≤ ℓ := by rwa [vecRange_prefixVec hm.le x]
    have hper := gmSeq_sub_gmSeq_add_period hℓ (monotone_prefixVec hm.le hmono) hmult_pref
      hy_range ⟨i.1, hi⟩ 0
    rw [gmSeq_zero, Nat.zero_add] at hper
    have hval := congrFun hpref ⟨i.1, hi⟩
    simp only [prefixVec_apply] at hval
    have hxi : y ⟨i.1, hi⟩ = x i := rfl
    linarith
  · rw [htail i (Nat.le_of_not_lt hi)]; push_cast; ring

/-- Iterated `b`-block jump formula: when `2 ≤ ℓ`, `Monotone x`, `HasLeaderMultipleOf ℓ x`, and
`m := leaderCount ℓ x < n`, for every `b ≤ ((x ⟨m, hm⟩ - x ⟨m - 1, _⟩) / ℓ).toNat` and `i : Fin n`,
after `b * (m * ℓ)` GM-moves coordinate `i` equals `x i - b * (m - 1) * ℓ` if `i.1 < m` and
`x i - b * m * ℓ` if `m ≤ i.1`. -/
theorem gmSeq_mul_leader_block {n ℓ : ℕ} [NeZero n] {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hlead : HasLeaderMultipleOf ℓ x)
    (hm : leaderCount ℓ x < n) {b : ℕ}
    (hb : b ≤ ((x ⟨leaderCount ℓ x, hm⟩ -
      x ⟨leaderCount ℓ x - 1, by have := one_le_leaderCount ℓ x; omega⟩) / (ℓ : ℤ)).toNat)
    (i : Fin n) :
    gmSeq ℓ x (b * (leaderCount ℓ x * ℓ)) i =
      if i.1 < leaderCount ℓ x then
        x i - (b : ℤ) * ((leaderCount ℓ x - 1 : ℕ) : ℤ) * (ℓ : ℤ)
      else
        x i - (b : ℤ) * (leaderCount ℓ x : ℤ) * (ℓ : ℤ) := by
  set m : ℕ := leaderCount ℓ x
  have hm1 : 1 ≤ m := one_le_leaderCount ℓ x
  have : NeZero m := ⟨by omega⟩
  induction b generalizing i with
  | zero => simp
  | succ b ih =>
    have hb_le : b ≤ ((x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) / (ℓ : ℤ)).toNat := Nat.le_of_succ_le hb
    set zb : Fin n → ℤ := gmSeq ℓ x (b * (m * ℓ))
    have hzb_mono : Monotone zb := monotone_gmSeq ℓ hmono (b * (m * ℓ))
    have hzb_first : zb (firstIdx n) =
        x (firstIdx n) - (b : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
      have h := ih hb_le (firstIdx n); rw [val_firstIdx, ite_eq_left (by omega)] at h; exact h
    have hzb_m1 : zb ⟨m - 1, by omega⟩ =
        x ⟨m - 1, by omega⟩ - (b : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
      have h := ih hb_le ⟨m - 1, by omega⟩; dsimp only at h
      rw [ite_eq_left (by omega)] at h; exact h
    have hzb_m : zb ⟨m, hm⟩ = x ⟨m, hm⟩ - (b : ℤ) * (m : ℤ) * (ℓ : ℤ) := by
      have h := ih hb_le ⟨m, hm⟩; dsimp only at h
      rw [ite_eq_right (by omega)] at h; exact h
    have hrange_zb : zb ⟨m - 1, by omega⟩ - zb (firstIdx n) ≤ ℓ := by
      have hmax : IsLeader ℓ x (maxLeader ℓ x) := isLeader_maxLeader ℓ x
      rw [isLeader_iff] at hmax
      have heq_idx : (⟨m - 1, by omega⟩ : Fin n) = maxLeader ℓ x := by ext; dsimp [m, leaderCount]
      rw [hzb_m1, hzb_first, heq_idx]; linarith
    have hmult_zb : HasMultipleOf ℓ (prefixVec m hm.le zb) := by
      rcases hlead with ⟨i₀, hi₀_lead, hi₀_dvd⟩
      have hi₀_lt : i₀.1 < m := (isLeader_iff_lt_leaderCount hmono i₀).mp hi₀_lead
      refine ⟨⟨i₀.1, hi₀_lt⟩, ?_⟩
      have hval : prefixVec m hm.le zb ⟨i₀.1, hi₀_lt⟩ = zb i₀ := rfl
      have hzb_i₀ : zb i₀ = x i₀ - (b : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
        have h := ih hb_le i₀; rw [ite_eq_left hi₀_lt] at h; exact h
      rw [hval, hzb_i₀]
      exact dvd_sub hi₀_dvd ⟨(b : ℤ) * ((m - 1 : ℕ) : ℤ), by ring⟩
    have hgap_zb : (ℓ : ℤ) ≤ zb ⟨m, hm⟩ - zb ⟨m - 1, by omega⟩ := by
      have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := by omega
      have hdiff_nonneg : 0 ≤ x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩ :=
        sub_nonneg.mpr (hmono (by change m - 1 ≤ m; omega))
      have hb_succ_le : ((b + 1 : ℕ) : ℤ) ≤ (x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) / (ℓ : ℤ) := by
        have hcast := Int.toNat_of_nonneg (Int.ediv_nonneg hdiff_nonneg hℓ_pos.le)
        have hb' : ((b + 1 : ℕ) : ℤ) ≤
            (((x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) / (ℓ : ℤ)).toNat : ℤ) := by exact_mod_cast hb
        linarith
      have hmul_le : ((b + 1 : ℕ) : ℤ) * (ℓ : ℤ) ≤ x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩ :=
        (mul_le_mul_of_nonneg_right hb_succ_le hℓ_pos.le).trans
          (by linarith [Int.mul_ediv_add_emod (x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) (ℓ : ℤ),
            Int.emod_nonneg (x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) hℓ_pos.ne'])
      have hcast_m : ((m : ℤ) - ((m - 1 : ℕ) : ℤ)) = 1 := by omega
      rw [hzb_m, hzb_m1]
      have hsub_eq : (x ⟨m, hm⟩ - (b : ℤ) * (m : ℤ) * (ℓ : ℤ)) -
          (x ⟨m - 1, by omega⟩ - (b : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ)) =
          (x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) -
            (b : ℤ) * ((m : ℤ) - ((m - 1 : ℕ) : ℤ)) * (ℓ : ℤ) := by ring
      rw [hsub_eq, hcast_m]; push_cast at hmul_le; linarith
    have hstep := gmSeq_leader_block hm hℓ hzb_mono hrange_zb hmult_zb hgap_zb i
    have hsplit : (b + 1) * (m * ℓ) = b * (m * ℓ) + m * ℓ := by ring
    have hzb_i := ih hb_le i
    rw [hsplit, gmSeq_add]
    change gmSeq ℓ zb (m * ℓ) i = _
    rw [hstep]
    change zb i = _ at hzb_i
    rw [hzb_i]; split_ifs <;> { push_cast; ring }

private theorem gmSeq_mul_leader_block_of_lt {n ℓ : ℕ} [NeZero n] {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hlead : HasLeaderMultipleOf ℓ x)
    (hm : leaderCount ℓ x < n) {b : ℕ}
    (hb : b ≤ ((x ⟨leaderCount ℓ x, hm⟩ -
      x ⟨leaderCount ℓ x - 1, by have := one_le_leaderCount ℓ x; omega⟩) / (ℓ : ℤ)).toNat)
    {i : Fin n} (hi : i.1 < leaderCount ℓ x) :
    gmSeq ℓ x (b * (leaderCount ℓ x * ℓ)) i =
      x i - (b : ℤ) * ((leaderCount ℓ x - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
  rw [gmSeq_mul_leader_block hℓ hmono hlead hm hb i, ite_eq_left hi]

private theorem gmSeq_mul_leader_block_of_le {n ℓ : ℕ} [NeZero n] {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hlead : HasLeaderMultipleOf ℓ x)
    (hm : leaderCount ℓ x < n) {b : ℕ}
    (hb : b ≤ ((x ⟨leaderCount ℓ x, hm⟩ -
      x ⟨leaderCount ℓ x - 1, by have := one_le_leaderCount ℓ x; omega⟩) / (ℓ : ℤ)).toNat)
    {i : Fin n} (hi : leaderCount ℓ x ≤ i.1) :
    gmSeq ℓ x (b * (leaderCount ℓ x * ℓ)) i =
      x i - (b : ℤ) * (leaderCount ℓ x : ℤ) * (ℓ : ℤ) := by
  rw [gmSeq_mul_leader_block hℓ hmono hlead hm hb i, ite_eq_right (not_lt.mpr hi)]

/-- Leader-set expansion after the macro-block jump: under `2 ≤ ℓ`, `Monotone x`,
`HasLeaderMultipleOf ℓ x`, and `m := leaderCount ℓ x < n`, with
`q := ((x ⟨m, hm⟩ - x ⟨m - 1, _⟩) / ℓ).toNat` and `z := gmSeq ℓ x (q * (m * ℓ))`, coordinate `m`
satisfies `z ⟨m, hm⟩ - z ⟨m - 1, _⟩ < ℓ` and `z ⟨m, hm⟩ - z (firstIdx n) < 2 * ℓ`, and within
`m * ℓ` further moves `m + 1 ≤ leaderCount ℓ (gmSeq ℓ x (q * (m * ℓ) + m * ℓ))`. -/
theorem leaderCount_add_one_le_after_block {n ℓ : ℕ} [NeZero n] {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hlead : HasLeaderMultipleOf ℓ x)
    (hm : leaderCount ℓ x < n) :
    let m := leaderCount ℓ x
    let q := ((x ⟨m, hm⟩ -
      x ⟨m - 1, by have := one_le_leaderCount ℓ x; omega⟩) / (ℓ : ℤ)).toNat
    let z := gmSeq ℓ x (q * (m * ℓ))
    z ⟨m, hm⟩ - z ⟨m - 1, by have := one_le_leaderCount ℓ x; omega⟩ < (ℓ : ℤ) ∧
      z ⟨m, hm⟩ - z (firstIdx n) < 2 * (ℓ : ℤ) ∧
      m + 1 ≤ leaderCount ℓ (gmSeq ℓ x (q * (m * ℓ) + m * ℓ)) := by
  dsimp only
  set m : ℕ := leaderCount ℓ x
  have hm1 : 1 ≤ m := one_le_leaderCount ℓ x
  have : NeZero m := ⟨by omega⟩
  set q : ℕ := ((x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) / (ℓ : ℤ)).toNat
  set z : Fin n → ℤ := gmSeq ℓ x (q * (m * ℓ))
  have hz_first : z (firstIdx n) = x (firstIdx n) - (q : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) :=
    gmSeq_mul_leader_block_of_lt hℓ hmono hlead hm le_rfl (by simp; omega)
  have hz_m1 : z ⟨m - 1, by omega⟩ =
      x ⟨m - 1, by omega⟩ - (q : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) :=
    gmSeq_mul_leader_block_of_lt hℓ hmono hlead hm le_rfl (by dsimp; omega)
  have hz_m : z ⟨m, hm⟩ = x ⟨m, hm⟩ - (q : ℤ) * (m : ℤ) * (ℓ : ℤ) :=
    gmSeq_mul_leader_block_of_le hℓ hmono hlead hm le_rfl le_rfl
  have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := by omega
  have hdiff_nonneg : 0 ≤ x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩ :=
    sub_nonneg.mpr (hmono (by change m - 1 ≤ m; omega))
  have hq_cast : (q : ℤ) = (x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) / (ℓ : ℤ) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hdiff_nonneg hℓ_pos.le)
  have hcast_m : ((m : ℤ) - ((m - 1 : ℕ) : ℤ)) = 1 := by omega
  have hgap_lt : z ⟨m, hm⟩ - z ⟨m - 1, by omega⟩ < (ℓ : ℤ) := by
    rw [hz_m, hz_m1]
    have hsub_eq : (x ⟨m, hm⟩ - (q : ℤ) * (m : ℤ) * (ℓ : ℤ)) -
        (x ⟨m - 1, by omega⟩ - (q : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ)) =
        (x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) -
          (q : ℤ) * ((m : ℤ) - ((m - 1 : ℕ) : ℤ)) * (ℓ : ℤ) := by ring
    rw [hsub_eq, hcast_m, mul_one, hq_cast]
    linarith [Int.emod_lt_of_pos (x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) hℓ_pos,
      Int.mul_ediv_add_emod (x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) (ℓ : ℤ)]
  have hz_pref_le : z ⟨m - 1, by omega⟩ - z (firstIdx n) ≤ (ℓ : ℤ) := by
    have hmax : IsLeader ℓ x (maxLeader ℓ x) := isLeader_maxLeader ℓ x
    rw [isLeader_iff] at hmax
    have heq_idx : (⟨m - 1, by omega⟩ : Fin n) = maxLeader ℓ x := by ext; dsimp [m, leaderCount]
    rw [hz_m1, hz_first, heq_idx]; linarith
  have hdist_lt : z ⟨m, hm⟩ - z (firstIdx n) < 2 * (ℓ : ℤ) := by linarith
  refine ⟨hgap_lt, hdist_lt, ?_⟩
  rw [gmSeq_add]
  change m + 1 ≤ leaderCount ℓ (gmSeq ℓ z (m * ℓ))
  have hz_mono : Monotone z := monotone_gmSeq ℓ hmono (q * (m * ℓ))
  have hz_lead : HasLeaderMultipleOf ℓ z := hasLeaderMultipleOf_gmSeq hℓ hlead (q * (m * ℓ))
  by_cases hex : ∃ t < m * ℓ, m ≤ (gmPivot ℓ (gmSeq ℓ z t)).1
  · rcases hex with ⟨t, ht_lt, ht_ge⟩
    have hp_lt_cnt : (gmPivot ℓ (gmSeq ℓ z t)).1 < leaderCount ℓ (gmSeq ℓ z t) :=
      (isLeader_iff_lt_leaderCount (monotone_gmSeq ℓ hz_mono t) _).mp
        (isLeader_gmPivot (hasLeaderMultipleOf_gmSeq hℓ hz_lead t))
    have hmono_cnt : leaderCount ℓ (gmSeq ℓ z t) ≤ leaderCount ℓ (gmSeq ℓ z (m * ℓ)) :=
      leaderCount_gmSeq_mono hℓ hz_lead ht_lt.le
    omega
  · push Not at hex
    have hcouple : ∀ t ≤ m * ℓ,
        prefixVec m hm.le (gmSeq ℓ z t) = gmSeq ℓ (prefixVec m hm.le z) t ∧
          ∀ i : Fin n, m ≤ i.1 → gmSeq ℓ z t i = z i - (t : ℤ) := by
      intro t; induction t with
      | zero => intro _; exact ⟨rfl, fun _ _ ↦ by simp⟩
      | succ t ih =>
        intro ht_succ
        have ht_lt : t < m * ℓ := Nat.lt_of_succ_le ht_succ
        obtain ⟨hpref_t, htail_t⟩ := ih ht_lt.le
        have hstep := gmMove_prefix_step_of_gmPivot_lt hm.le
          (hasMultipleOf_gmSeq hz_lead.hasMultipleOf t) (hex t ht_lt)
        exact ⟨by rw [gmSeq_succ, gmSeq_succ, hstep.1, hpref_t],
          fun i hi ↦ by rw [gmSeq_succ, hstep.2 i hi, htail_t i hi]; push_cast; ring⟩
    obtain ⟨hpref_end, htail_end⟩ := hcouple (m * ℓ) le_rfl
    have hyz_mult : HasMultipleOf ℓ (prefixVec m hm.le z) :=
      ⟨⟨(gmPivot ℓ z).1, hex 0 (Nat.mul_pos hm1 (by omega))⟩, gmPivot_dvd hz_lead.hasMultipleOf⟩
    have hyz_range : vecRange (prefixVec m hm.le z) ≤ ℓ := by rwa [vecRange_prefixVec hm.le z]
    have hper := gmSeq_sub_gmSeq_add_period hℓ (monotone_prefixVec hm.le hz_mono) hyz_mult
      hyz_range (firstIdx m) 0
    rw [gmSeq_zero, Nat.zero_add] at hper
    have hfirst_end : gmSeq ℓ z (m * ℓ) (firstIdx n) =
        z (firstIdx n) - ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
      have hval := congrFun hpref_end (firstIdx m)
      have h0 : prefixVec m hm.le (gmSeq ℓ z (m * ℓ)) (firstIdx m) =
          gmSeq ℓ z (m * ℓ) (firstIdx n) := rfl
      have h0z : prefixVec m hm.le z (firstIdx m) = z (firstIdx n) := rfl
      rw [h0] at hval; rw [h0z] at hper; linarith
    have hm_end : gmSeq ℓ z (m * ℓ) ⟨m, hm⟩ = z ⟨m, hm⟩ - (m : ℤ) * (ℓ : ℤ) := by
      rw [htail_end ⟨m, hm⟩ le_rfl]; push_cast; ring
    have hisLead_m : IsLeader ℓ (gmSeq ℓ z (m * ℓ)) ⟨m, hm⟩ := by
      rw [isLeader_iff, hm_end, hfirst_end]
      have hsub : (z ⟨m, hm⟩ - (m : ℤ) * (ℓ : ℤ)) -
          (z (firstIdx n) - ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ)) =
          (z ⟨m, hm⟩ - z (firstIdx n)) - ((m : ℤ) - ((m - 1 : ℕ) : ℤ)) * (ℓ : ℤ) := by ring
      rw [hsub, hcast_m, one_mul]; linarith
    have hlt_cnt : m < leaderCount ℓ (gmSeq ℓ z (m * ℓ)) :=
      (isLeader_iff_lt_leaderCount (monotone_gmSeq ℓ hz_mono (m * ℓ)) ⟨m, hm⟩).mp hisLead_m
    omega

/-! ### Quantitative absorption, transient/periodic partition, and unconditional pivot return -/

private theorem vecRange_gmSeq_le_of_forall_gt {n ℓ : ℕ} [NeZero n] {z : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hz_lead : HasLeaderMultipleOf ℓ z) {k : ℕ}
    (hgt : (ℓ : ℤ) < vecRange (gmSeq ℓ z k)) :
    vecRange (gmSeq ℓ z k) ≤ vecRange z := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hgt_k : (ℓ : ℤ) < vecRange (gmSeq ℓ z k) := by
      by_contra hle
      have habs := vecRange_gmMove_le_of_le hℓ
        (hasMultipleOf_gmSeq hz_lead.hasMultipleOf k) (not_lt.mp hle)
      rw [← gmSeq_succ] at habs; omega
    rw [gmSeq_succ]
    exact (vecRange_gmMove_le_of_lt_vecRange (hasLeaderMultipleOf_gmSeq hℓ hz_lead k) hgt_k).trans
      (ih hgt_k)

private theorem exists_le_vecRange_gmSeq_le_of_hasLeaderMultipleOf {n ℓ : ℕ} [NeZero n]
    {y : Fin n → ℤ} (hℓ : 2 ≤ ℓ) (hmono : Monotone y) (hlead : HasLeaderMultipleOf ℓ y) :
    ∃ J : ℕ, J ≤ (n - 1) * (vecRange y).toNat + (n - leaderCount ℓ y) * n * ℓ ∧
      vecRange (gmSeq ℓ y J) ≤ ℓ := by
  generalize hk : n - leaderCount ℓ y = k
  induction k using Nat.strongRecOn generalizing y with
  | ind k ih =>
    rcases eq_or_lt_of_le (leaderCount_le ℓ y) with heq | hm
    · exact ⟨0, Nat.zero_le _, by simpa using (leaderCount_eq_iff_vecRange_le hmono).mp heq⟩
    · set m : ℕ := leaderCount ℓ y
      have hm1 : 1 ≤ m := one_le_leaderCount ℓ y
      set q : ℕ := ((y ⟨m, hm⟩ - y ⟨m - 1, by omega⟩) / (ℓ : ℤ)).toNat
      set J₁ : ℕ := q * (m * ℓ) + m * ℓ
      set z : Fin n → ℤ := gmSeq ℓ y (q * (m * ℓ))
      set w : Fin n → ℤ := gmSeq ℓ y J₁
      have hz_range : vecRange z = vecRange y - (q : ℤ) * (ℓ : ℤ) := by
        have hz0 : z (firstIdx n) = y (firstIdx n) - (q : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) :=
          gmSeq_mul_leader_block_of_lt hℓ hmono hlead hm le_rfl (by simp; omega)
        have hzlast : z (lastIdx n) = y (lastIdx n) - (q : ℤ) * (m : ℤ) * (ℓ : ℤ) :=
          gmSeq_mul_leader_block_of_le hℓ hmono hlead hm le_rfl (by simp; omega)
        have hcast_m : ((m : ℤ) - ((m - 1 : ℕ) : ℤ)) = 1 := by omega
        rw [vecRange_def, vecRange_def, hzlast, hz0]
        have hsub : (y (lastIdx n) - (q : ℤ) * (m : ℤ) * (ℓ : ℤ)) -
            (y (firstIdx n) - (q : ℤ) * ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ)) =
            (y (lastIdx n) - y (firstIdx n)) -
              (q : ℤ) * ((m : ℤ) - ((m - 1 : ℕ) : ℤ)) * (ℓ : ℤ) := by ring
        rw [hsub, hcast_m, mul_one]
      have hz_nonneg : 0 ≤ vecRange z := vecRange_nonneg (monotone_gmSeq ℓ hmono _)
      have hy_nonneg : 0 ≤ vecRange y := vecRange_nonneg hmono
      have hq_ell_le : q * ℓ ≤ (vecRange y).toNat := by
        have h1 : ((q * ℓ : ℕ) : ℤ) ≤ ((vecRange y).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hy_nonneg]; push_cast; linarith
        exact_mod_cast h1
      have hm_le_pred : m ≤ n - 1 := by omega
      have hqm_le : q * (m * ℓ) ≤ (n - 1) * (vecRange y).toNat := by
        calc q * (m * ℓ) = m * (q * ℓ) := by ring
          _ ≤ (n - 1) * (vecRange y).toNat := Nat.mul_le_mul hm_le_pred hq_ell_le
      have hml_le : m * ℓ ≤ n * ℓ := Nat.mul_le_mul_right ℓ hm.le
      have hk_pos : 1 ≤ k := by omega
      rcases le_or_gt (vecRange w) (ℓ : ℤ) with hw_le | hw_gt
      · refine ⟨J₁, ?_, hw_le⟩
        have h1n : 1 * (n * ℓ) ≤ k * (n * ℓ) := Nat.mul_le_mul_right (n * ℓ) hk_pos
        have hknn : k * (n * ℓ) = k * n * ℓ := by ring
        dsimp only [J₁]; linarith
      · have hw_eq_z : w = gmSeq ℓ z (m * ℓ) := gmSeq_add ℓ y (q * (m * ℓ)) (m * ℓ)
        have hw_le_z : vecRange w ≤ vecRange z := by
          rw [hw_eq_z] at hw_gt ⊢
          exact vecRange_gmSeq_le_of_forall_gt hℓ
            (hasLeaderMultipleOf_gmSeq hℓ hlead (q * (m * ℓ))) hw_gt
        have hw_nonneg : 0 ≤ vecRange w := vecRange_nonneg (monotone_gmSeq ℓ hmono J₁)
        have htonat_sum : (vecRange w).toNat + q * ℓ ≤ (vecRange y).toNat := by
          have hsum_int : (((vecRange w).toNat + q * ℓ : ℕ) : ℤ) ≤ ((vecRange y).toNat : ℤ) := by
            push_cast; rw [Int.toNat_of_nonneg hw_nonneg, Int.toNat_of_nonneg hy_nonneg]; linarith
          exact_mod_cast hsum_int
        have hexp : m + 1 ≤ leaderCount ℓ w :=
          (leaderCount_add_one_le_after_block hℓ hmono hlead hm).2.2
        have hk' : n - leaderCount ℓ w < k := by omega
        obtain ⟨J₂, hJ₂_le, hJ₂_range⟩ := ih (n - leaderCount ℓ w) hk'
          (monotone_gmSeq ℓ hmono J₁) (hasLeaderMultipleOf_gmSeq hℓ hlead J₁) rfl
        change J₂ ≤ (n - 1) * (vecRange w).toNat + (n - leaderCount ℓ w) * n * ℓ at hJ₂_le
        refine ⟨J₁ + J₂, ?_, by rw [gmSeq_add]; exact hJ₂_range⟩
        have hterm2 : (n - leaderCount ℓ w) * n * ℓ ≤ (k - 1) * n * ℓ :=
          Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_right n (by omega))
        have hqm_eq : q * (m * ℓ) ≤ (n - 1) * (q * ℓ) := by
          calc q * (m * ℓ) = m * (q * ℓ) := by ring
            _ ≤ (n - 1) * (q * ℓ) := Nat.mul_le_mul_right (q * ℓ) hm_le_pred
        have hcomb1 : (n - 1) * (q * ℓ) + (n - 1) * (vecRange w).toNat ≤
            (n - 1) * (vecRange y).toNat := by
          rw [← Nat.mul_add, Nat.add_comm (q * ℓ)]
          exact Nat.mul_le_mul_left (n - 1) htonat_sum
        have hcomb2 : n * ℓ + (k - 1) * n * ℓ = k * n * ℓ := by
          calc n * ℓ + (k - 1) * n * ℓ = (1 + (k - 1)) * (n * ℓ) := by ring
            _ = k * (n * ℓ) := by rw [Nat.add_sub_of_le hk_pos]
            _ = k * n * ℓ := by ring
        dsimp only [J₁]; linarith

/-- Quantitative range-absorption theorem: for any `2 ≤ ℓ`, monotone `x : Fin n → ℤ`, and
`HasMultipleOf ℓ x`, there exists `J ≤ (n - 1) * (vecRange x).toNat + 2 * n ^ 2 * ℓ` such that
`vecRange (gmSeq ℓ x J) ≤ ℓ`. -/
theorem exists_le_vecRange_gmSeq_le {n ℓ : ℕ} [NeZero n] {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) :
    ∃ J : ℕ, J ≤ (n - 1) * (vecRange x).toNat + 2 * n ^ 2 * ℓ ∧
      vecRange (gmSeq ℓ x J) ≤ ℓ := by
  rcases exists_le_pred_hasLeaderMultipleOf_gmSeq hℓ hmult with ⟨t₀, ht₀_le, hlead₀⟩
  set y := gmSeq ℓ x t₀
  obtain ⟨J', hJ'_le, hJ'_range⟩ := exists_le_vecRange_gmSeq_le_of_hasLeaderMultipleOf hℓ
    (monotone_gmSeq ℓ hmono t₀) hlead₀
  change J' ≤ (n - 1) * (vecRange y).toNat + (n - leaderCount ℓ y) * n * ℓ at hJ'_le
  refine ⟨t₀ + J', ?_, by rw [gmSeq_add]; exact hJ'_range⟩
  have hy_add : vecRange y ≤ vecRange x + (t₀ : ℤ) := vecRange_gmSeq_le_add ℓ x t₀
  have hy_tonat : (vecRange y).toNat ≤ (vecRange x).toNat + ℓ := by
    have hy_nn : 0 ≤ vecRange y := vecRange_nonneg (monotone_gmSeq ℓ hmono t₀)
    have h_int : ((vecRange y).toNat : ℤ) ≤ (((vecRange x).toNat + ℓ : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hy_nn, Int.toNat_of_nonneg (vecRange_nonneg hmono)]
      omega
    exact_mod_cast h_int
  have hterm1 : (n - 1) * (vecRange y).toNat ≤ (n - 1) * (vecRange x).toNat + (n - 1) * ℓ :=
    (Nat.mul_le_mul_left (n - 1) hy_tonat).trans_eq (Nat.mul_add _ _ _)
  have hterm2 : (n - leaderCount ℓ y) * n * ℓ ≤ n ^ 2 * ℓ := by
    calc (n - leaderCount ℓ y) * n * ℓ ≤ n * n * ℓ :=
          Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_right n (Nat.sub_le _ _))
      _ = n ^ 2 * ℓ := by ring
  have hterm3 : t₀ + (n - 1) * ℓ ≤ n ^ 2 * ℓ := by
    have hn1 : 1 ≤ n := NeZero.pos n
    have hsum_le : t₀ + (n - 1) * ℓ ≤ n * ℓ := by
      calc t₀ + (n - 1) * ℓ ≤ ℓ + (n - 1) * ℓ := by omega
        _ = (1 + (n - 1)) * ℓ := by ring
        _ = n * ℓ := by rw [Nat.add_sub_of_le hn1]
    exact hsum_le.trans (Nat.mul_le_mul_right ℓ (by nlinarith : n ≤ n ^ 2))
  have h2sq : 2 * n ^ 2 * ℓ = n ^ 2 * ℓ + n ^ 2 * ℓ := by ring
  linarith

/-- The first step `j : ℕ` at which `gmSeq ℓ x j` enters the absorbing region `vecRange ≤ ℓ`. -/
noncomputable def firstSmallRangeStep {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : ℕ :=
  sInf {j : ℕ | vecRange (gmSeq ℓ x j) ≤ ℓ}

/-- Definitional unfolding of `firstSmallRangeStep`. -/
theorem firstSmallRangeStep_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    firstSmallRangeStep ℓ x = sInf {j : ℕ | vecRange (gmSeq ℓ x j) ≤ ℓ} := rfl

/-- The last large-range step `N := firstSmallRangeStep ℓ x - 1` (`0` by convention when
`vecRange x ≤ ℓ`). -/
noncomputable def lastLargeRangeStep {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : ℕ :=
  firstSmallRangeStep ℓ x - 1

/-- Definitional unfolding of `lastLargeRangeStep`. -/
theorem lastLargeRangeStep_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    lastLargeRangeStep ℓ x = firstSmallRangeStep ℓ x - 1 := rfl

/-- At `firstSmallRangeStep ℓ x`, `gmSeq ℓ x` has range at most `ℓ` whenever `2 ≤ ℓ`,
`Monotone x`, and `HasMultipleOf ℓ x`. -/
theorem vecRange_gmSeq_firstSmallRangeStep_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) :
    vecRange (gmSeq ℓ x (firstSmallRangeStep ℓ x)) ≤ ℓ := by
  rcases exists_le_vecRange_gmSeq_le hℓ hmono hmult with ⟨J, -, hJ⟩
  exact Nat.sInf_mem (s := {j : ℕ | vecRange (gmSeq ℓ x j) ≤ ℓ}) ⟨J, hJ⟩

/-- Upper bound on `firstSmallRangeStep ℓ x` (linear in `vecRange x` and `ℓ` for fixed `n`, and
polynomial in `n, ℓ, vecRange x`) for `2 ≤ ℓ`, `Monotone x`, and `HasMultipleOf ℓ x`. -/
theorem firstSmallRangeStep_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) :
    firstSmallRangeStep ℓ x ≤ (n - 1) * (vecRange x).toNat + 2 * n ^ 2 * ℓ := by
  rcases exists_le_vecRange_gmSeq_le hℓ hmono hmult with ⟨J, hJ_le, hJ_range⟩
  exact (Nat.sInf_le hJ_range).trans hJ_le

/-- Exact threshold characterization of `firstSmallRangeStep ℓ x`: when `2 ≤ ℓ`, `Monotone x`, and
`HasMultipleOf ℓ x`, `vecRange (gmSeq ℓ x j) ≤ ℓ` holds if and only if
`firstSmallRangeStep ℓ x ≤ j`. -/
theorem vecRange_gmSeq_le_iff_firstSmallRangeStep_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (j : ℕ) :
    vecRange (gmSeq ℓ x j) ≤ ℓ ↔ firstSmallRangeStep ℓ x ≤ j := by
  refine ⟨fun hj ↦ Nat.sInf_le hj, fun hle ↦ ?_⟩
  let M := firstSmallRangeStep ℓ x
  rw [(by omega : j = M + (j - M)), gmSeq_add]
  exact vecRange_gmSeq_le_of_le hℓ (hasMultipleOf_gmSeq hmult M)
    (vecRange_gmSeq_firstSmallRangeStep_le hℓ hmono hmult) (j - M)

/-- When `2 ≤ ℓ`, `Monotone x`, and `HasMultipleOf ℓ x`, `firstSmallRangeStep ℓ x = 0` holds if and
only if `vecRange x ≤ ℓ`. -/
theorem firstSmallRangeStep_eq_zero_iff {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) :
    firstSmallRangeStep ℓ x = 0 ↔ vecRange x ≤ ℓ := by
  have h := vecRange_gmSeq_le_iff_firstSmallRangeStep_le hℓ hmono hmult 0
  rw [gmSeq_zero, Nat.le_zero] at h
  exact h.symm

/-- When `vecRange x ≤ ℓ`, `lastLargeRangeStep ℓ x = 0` by convention (`S_0` is empty). -/
theorem lastLargeRangeStep_eq_zero_of_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hrange : vecRange x ≤ ℓ) :
    lastLargeRangeStep ℓ x = 0 := by
  have h0 : firstSmallRangeStep ℓ x ≤ 0 := Nat.sInf_le (by simpa using hrange)
  rw [lastLargeRangeStep_def]; omega

/-- When `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `ℓ < vecRange x`,
`firstSmallRangeStep ℓ x = lastLargeRangeStep ℓ x + 1`. -/
theorem firstSmallRangeStep_eq_succ_lastLargeRangeStep {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : (ℓ : ℤ) < vecRange x) :
    firstSmallRangeStep ℓ x = lastLargeRangeStep ℓ x + 1 := by
  have hne : firstSmallRangeStep ℓ x ≠ 0 := fun h0 ↦
    not_le_of_gt hrange ((firstSmallRangeStep_eq_zero_iff hℓ hmono hmult).mp h0)
  rw [lastLargeRangeStep_def]; omega

/-- Partition into `S_0 = {0, …, N}` and `S_∞ = {N + 1, …}` when `ℓ < vecRange x` (with `2 ≤ ℓ`,
`Monotone x`, `HasMultipleOf ℓ x`): `vecRange (gmSeq ℓ x j) ≤ ℓ` if and only if
`lastLargeRangeStep ℓ x < j`. -/
theorem vecRange_gmSeq_le_iff_lastLargeRangeStep_lt {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : (ℓ : ℤ) < vecRange x)
    (j : ℕ) :
    vecRange (gmSeq ℓ x j) ≤ ℓ ↔ lastLargeRangeStep ℓ x < j := by
  rw [vecRange_gmSeq_le_iff_firstSmallRangeStep_le hℓ hmono hmult j,
    firstSmallRangeStep_eq_succ_lastLargeRangeStep hℓ hmono hmult hrange]
  omega

/-- Complementary characterization of `S_0` when `ℓ < vecRange x` (with `2 ≤ ℓ`, `Monotone x`,
`HasMultipleOf ℓ x`): `ℓ < vecRange (gmSeq ℓ x j)` if and only if `j ≤ lastLargeRangeStep ℓ x`. -/
theorem lt_vecRange_gmSeq_iff_le_lastLargeRangeStep {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : (ℓ : ℤ) < vecRange x)
    (j : ℕ) :
    (ℓ : ℤ) < vecRange (gmSeq ℓ x j) ↔ j ≤ lastLargeRangeStep ℓ x := by
  rw [← not_le, vecRange_gmSeq_le_iff_lastLargeRangeStep_lt hℓ hmono hmult hrange j, not_lt]

/-- Existence and uniqueness of the transition threshold `N` when `ℓ < vecRange x` (with `2 ≤ ℓ`,
`Monotone x`, `HasMultipleOf ℓ x`): `lastLargeRangeStep ℓ x` is the unique `N : ℕ` satisfying
`∀ j, vecRange (gmSeq ℓ x j) ≤ ℓ ↔ N < j`. -/
theorem existsUnique_lastLargeRangeStep {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x)
    (hrange : (ℓ : ℤ) < vecRange x) :
    ∃! N : ℕ, ∀ j : ℕ, vecRange (gmSeq ℓ x j) ≤ ℓ ↔ N < j := by
  refine ⟨lastLargeRangeStep ℓ x,
    vecRange_gmSeq_le_iff_lastLargeRangeStep_lt hℓ hmono hmult hrange, fun N hN ↦ ?_⟩
  have h1 := (hN (N + 1)).mpr (Nat.lt_succ_self N)
  rw [vecRange_gmSeq_le_iff_lastLargeRangeStep_lt hℓ hmono hmult hrange] at h1
  have h2 := (vecRange_gmSeq_le_iff_lastLargeRangeStep_lt hℓ hmono hmult hrange
    (lastLargeRangeStep ℓ x + 1)).mpr (Nat.lt_succ_self _)
  rw [hN] at h2
  omega

/-- Quantitative upper bound on `lastLargeRangeStep ℓ x` (linear in `vecRange x` and `ℓ` for fixed
`n`, and polynomial in `n, ℓ, vecRange x`) for `2 ≤ ℓ`, `Monotone x`, and `HasMultipleOf ℓ x`. -/
theorem lastLargeRangeStep_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) :
    lastLargeRangeStep ℓ x ≤ (n - 1) * (vecRange x).toNat + 2 * n ^ 2 * ℓ :=
  (Nat.sub_le _ 1).trans (firstSmallRangeStep_le hℓ hmono hmult)

/-- Unconditional first-return theorem for GM-pivots (without requiring `vecRange x ≤ ℓ`): when
`2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `i` is pivotal at step `j` but non-pivotal at step
`j + 1`, there exists a unique first return step `j' > j` at which `i` becomes pivotal again, and
`j' = j + c * ℓ + 1` for some `c ≥ 1`. -/
theorem exists_first_return_gmPivot {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    {i : Fin n} {j : ℕ} (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x)
    (hpiv_j : gmPivot ℓ (gmSeq ℓ x j) = i)
    (hpiv_succ : gmPivot ℓ (gmSeq ℓ x (j + 1)) ≠ i) :
    ∃! j' : ℕ, j < j' ∧ gmPivot ℓ (gmSeq ℓ x j') = i ∧
      (∀ t : ℕ, j < t → t < j' → gmPivot ℓ (gmSeq ℓ x t) ≠ i) ∧
      ∃ c : ℕ, 1 ≤ c ∧ j' = j + c * ℓ + 1 := by
  let M : ℕ := max (j + 1) (firstSmallRangeStep ℓ x)
  have hM_range : vecRange (gmSeq ℓ x M) ≤ ℓ :=
    (vecRange_gmSeq_le_iff_firstSmallRangeStep_le hℓ hmono hmult M).mpr (le_max_right _ _)
  obtain ⟨k, -, hk_s⟩ := exists_lt_period_gmWord_eq_s hℓ (monotone_gmSeq ℓ hmono M)
    (hasMultipleOf_gmSeq hmult M) hM_range i
  have hpiv_Mk : gmPivot ℓ (gmSeq ℓ x (M + k)) = i := by
    rw [gmWord_eq_s_iff, ← gmSeq_add] at hk_s; exact hk_s
  let S : Set ℕ := {t : ℕ | j < t ∧ gmPivot ℓ (gmSeq ℓ x t) = i}
  have hne : S.Nonempty := ⟨M + k, by have : j + 1 ≤ M := le_max_left _ _; omega, hpiv_Mk⟩
  let j' : ℕ := sInf S
  have hj'_mem : j' ∈ S := Nat.sInf_mem hne
  have hfirst : ∀ t : ℕ, j < t → t < j' → gmPivot ℓ (gmSeq ℓ x t) ≠ i := fun t hjt htj' hpiv_t ↦
    not_le_of_gt htj' (Nat.sInf_le ⟨hjt, hpiv_t⟩)
  obtain ⟨c, hc1, hj'_eq⟩ := exists_c_eq_add_mul_ell_add_one_of_first_return hmult hpiv_j
    hpiv_succ hj'_mem.1 hj'_mem.2 hfirst
  refine ⟨j', ⟨hj'_mem.1, hj'_mem.2, hfirst, c, hc1, hj'_eq⟩, fun j'' ⟨hj''1, hj''2, hj''3, _⟩ ↦ ?_⟩
  rcases lt_trichotomy j'' j' with hlt | heq | hgt
  · exact (hfirst j'' hj''1 hlt hj''2).elim
  · exact heq
  · exact (hj''3 j' hj'_mem.1 hgt hj'_mem.2).elim

/-! ### Finish-line stopping time and cross-section bridge to `mRuleSteps` -/

/-- Finish-line predicate asserting that at least `d` coordinates of `x : Fin n → ℤ` are bounded
above by the finish level `c : ℤ`. -/
def HasFinishCount {n : ℕ} (d : ℕ) (c : ℤ) (x : Fin n → ℤ) : Prop :=
  d ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ c)).card

/-- Definitional unfolding of `HasFinishCount`. -/
theorem hasFinishCount_def {n : ℕ} (d : ℕ) (c : ℤ) (x : Fin n → ℤ) :
    HasFinishCount d c x = (d ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ c)).card) := rfl

/-- Characterization of `HasFinishCount d c x` via coordinate count at most `c`. -/
@[grind =] theorem hasFinishCount_iff {n : ℕ} (d : ℕ) (c : ℤ) (x : Fin n → ℤ) :
    HasFinishCount d c x ↔ d ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ c)).card := Iff.rfl

/-- Decidability of `HasFinishCount d c x` on finite integer vectors. -/
instance instDecidableHasFinishCount {n : ℕ} (d : ℕ) (c : ℤ) (x : Fin n → ℤ) :
    Decidable (HasFinishCount d c x) :=
  decidable_of_iff _ (hasFinishCount_iff d c x).symm

/-- For `1 ≤ d ≤ n` and a monotone vector `x : Fin n → ℤ`, `HasFinishCount d c x` holds if and only
if the `d`-th smallest coordinate `x ⟨d - 1, _⟩` is at most `c`. -/
theorem hasFinishCount_iff_of_monotone {n d : ℕ} {c : ℤ} {x : Fin n → ℤ}
    (hd1 : 1 ≤ d) (hd : d ≤ n) (hmono : Monotone x) :
    HasFinishCount d c x ↔ x ⟨d - 1, by omega⟩ ≤ c := by
  rw [hasFinishCount_iff]
  set id : Fin n := ⟨d - 1, by omega⟩
  constructor
  · intro hcard
    by_contra hgt
    let emb : Fin (d - 1) ↪ Fin n :=
      ⟨fun k ↦ ⟨k.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : Finset.univ.filter (fun i : Fin n ↦ x i ≤ c) ⊆ Finset.univ.map emb := fun i hi ↦ by
      have hxi : x i ≤ c := (Finset.mem_filter.mp hi).2
      have hlt : i.1 < d - 1 := by
        by_contra hge
        have hle : x id ≤ x i := hmono (by change d - 1 ≤ i.1; omega)
        linarith
      exact Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_fin] at hle
    omega
  · intro hle
    let emb : Fin d ↪ Fin n :=
      ⟨fun k ↦ ⟨k.1, k.2.trans_le hd⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : Finset.univ.map emb ⊆ Finset.univ.filter (fun i : Fin n ↦ x i ≤ c) := fun i hi ↦ by
      rcases Finset.mem_map.mp hi with ⟨k, -, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmono (by change k.1 ≤ d - 1; omega : emb k ≤ id)).trans hle⟩
    simpa [Finset.card_map] using Finset.card_le_card hsub

/-- `HasFinishCount d c` is forward-invariant under one GM-move. -/
theorem HasFinishCount.gmMove {n ℓ d : ℕ} [NeZero n] {c : ℤ} {x : Fin n → ℤ}
    (h : HasFinishCount d c x) : HasFinishCount d c (gmMove ℓ x) := by
  refine h.trans (Finset.card_le_card fun i hi ↦ ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (gmMove_le ℓ x i).trans (Finset.mem_filter.mp hi).2⟩

/-- `HasFinishCount d c` is forward-invariant along `gmSeq ℓ x`. -/
theorem HasFinishCount.gmSeq {n ℓ d : ℕ} [NeZero n] {c : ℤ} {x : Fin n → ℤ}
    (h : HasFinishCount d c x) (j : ℕ) : HasFinishCount d c (gmSeq ℓ x j) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [gmSeq_succ]; exact ih.gmMove

/-- Eventual finish-line reachability: when `2 ≤ n`, `2 ≤ ℓ`, `d ≤ n`, `Monotone x`, and
`HasMultipleOf ℓ x`, some step of `gmSeq ℓ x` satisfies `HasFinishCount d c`. -/
theorem exists_hasFinishCount_gmSeq {n ℓ d : ℕ} [NeZero n] (c : ℤ) {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) (hd : d ≤ n) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) :
    ∃ j : ℕ, HasFinishCount d c (gmSeq ℓ x j) := by
  let M : ℕ := firstSmallRangeStep ℓ x
  set y : Fin n → ℤ := gmSeq ℓ x M
  have hy_mono : Monotone y := monotone_gmSeq ℓ hmono M
  have hy_mult : HasMultipleOf ℓ y := hasMultipleOf_gmSeq hmult M
  have hy_range : vecRange y ≤ ℓ := vecRange_gmSeq_firstSmallRangeStep_le hℓ hmono hmult
  let m : ℕ := (y (lastIdx n) - c).toNat
  refine ⟨M + m * (n * ℓ), ?_⟩
  rw [hasFinishCount_iff]
  have hall : ∀ i : Fin n, gmSeq ℓ x (M + m * (n * ℓ)) i ≤ c := fun i ↦ by
    have hper := gmSeq_add_mul_period hℓ hy_mono hy_mult hy_range i 0 m
    rw [Nat.zero_add, gmSeq_zero] at hper
    rw [gmSeq_add]; change gmSeq ℓ y (m * (n * ℓ)) i ≤ c; rw [hper]
    have hstep_ge : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
      have h1 : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
      have h2 : (1 : ℤ) ≤ (ℓ : ℤ) := by omega
      nlinarith
    have hm_ge : y (lastIdx n) - c ≤ (m : ℤ) := by dsimp [m]; omega
    have hmul_ge : (m : ℤ) ≤ (m : ℤ) * ((n - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      nlinarith
    linarith [hy_mono (le_lastIdx i)]
  rw [Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_fin]
  exact hd

/-- Stopping time `gmFinishSteps ℓ d c x`: the least step `j : ℕ` at which `gmSeq ℓ x j` has at
least `d` coordinates bounded above by `c`. -/
noncomputable def gmFinishSteps {n : ℕ} [NeZero n] (ℓ d : ℕ) (c : ℤ) (x : Fin n → ℤ) : ℕ :=
  sInf {j : ℕ | HasFinishCount d c (gmSeq ℓ x j)}

/-- Definitional unfolding of `gmFinishSteps`. -/
theorem gmFinishSteps_def {n : ℕ} [NeZero n] (ℓ d : ℕ) (c : ℤ) (x : Fin n → ℤ) :
    gmFinishSteps ℓ d c x = sInf {j : ℕ | HasFinishCount d c (gmSeq ℓ x j)} := rfl

/-- Exact threshold characterization of `gmFinishSteps`: when `2 ≤ n`, `2 ≤ ℓ`, `d ≤ n`,
`Monotone x`, and `HasMultipleOf ℓ x`, `HasFinishCount d c (gmSeq ℓ x j)` holds if and only if
`gmFinishSteps ℓ d c x ≤ j`. -/
theorem hasFinishCount_gmSeq_iff_gmFinishSteps_le {n ℓ d : ℕ} [NeZero n] {c : ℤ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) (hd : d ≤ n) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x)
    (j : ℕ) :
    HasFinishCount d c (gmSeq ℓ x j) ↔ gmFinishSteps ℓ d c x ≤ j := by
  refine ⟨fun hj ↦ Nat.sInf_le hj, fun hle ↦ ?_⟩
  let K := gmFinishSteps ℓ d c x
  have hne : {t : ℕ | HasFinishCount d c (gmSeq ℓ x t)}.Nonempty :=
    exists_hasFinishCount_gmSeq c hn hℓ hd hmono hmult
  have hK : HasFinishCount d c (gmSeq ℓ x K) := Nat.sInf_mem hne
  rw [(by omega : j = K + (j - K)), gmSeq_add]
  exact hK.gmSeq (j - K)

private theorem gmFinishSteps_eq_add_of_not_hasFinishCount {n ℓ d : ℕ} [NeZero n] {c : ℤ}
    {x : Fin n → ℤ} (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) (hd : d ≤ n)
    (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) {B : ℕ}
    (hnot : ¬ HasFinishCount d c (gmSeq ℓ x B)) :
    gmFinishSteps ℓ d c x = B + gmFinishSteps ℓ d c (gmSeq ℓ x B) := by
  set y := gmSeq ℓ x B
  have hy_mono : Monotone y := monotone_gmSeq ℓ hmono B
  have hy_mult : HasMultipleOf ℓ y := hasMultipleOf_gmSeq hmult B
  have hB_lt : B < gmFinishSteps ℓ d c x :=
    Nat.lt_of_not_ge ((hasFinishCount_gmSeq_iff_gmFinishSteps_le hn hℓ hd hmono hmult B).not.mp
      hnot)
  set K₁ := gmFinishSteps ℓ d c x
  set K₂ := gmFinishSteps ℓ d c y
  have hK₁_le : K₁ ≤ B + K₂ := by
    apply (hasFinishCount_gmSeq_iff_gmFinishSteps_le hn hℓ hd hmono hmult (B + K₂)).mp
    rw [gmSeq_add]
    exact (hasFinishCount_gmSeq_iff_gmFinishSteps_le hn hℓ hd hy_mono hy_mult K₂).mpr le_rfl
  have hBK₂_le : B + K₂ ≤ K₁ := by
    have hK₁_fin : HasFinishCount d c (gmSeq ℓ x K₁) :=
      (hasFinishCount_gmSeq_iff_gmFinishSteps_le hn hℓ hd hmono hmult K₁).mpr le_rfl
    rw [(by omega : K₁ = B + (K₁ - B)), gmSeq_add] at hK₁_fin
    have hle := (hasFinishCount_gmSeq_iff_gmFinishSteps_le hn hℓ hd hy_mono hy_mult (K₁ - B)).mp
      hK₁_fin
    omega
  omega

/-- Fast period-jump reduction for `gmFinishSteps` in the absorbing regime `vecRange x ≤ ℓ`: when
`2 ≤ n`, `2 ≤ ℓ`, `1 ≤ d ≤ n`, `Monotone x`, `HasMultipleOf ℓ x`, and `c < x ⟨d - 1, _⟩`, jumping
by `b := ((x ⟨d - 1, _⟩ - c - 1) / ((n - 1) * ℓ)).toNat` full periods of `n * ℓ` moves leaves at
most one period `n * ℓ` remaining until termination. -/
theorem gmFinishSteps_period_jump {n ℓ d : ℕ} [NeZero n] {c : ℤ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) (hd1 : 1 ≤ d) (hd : d ≤ n)
    (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (hc : c < x ⟨d - 1, by omega⟩) :
    let b := ((x ⟨d - 1, by omega⟩ - c - 1) / (((n - 1 : ℕ) : ℤ) * (ℓ : ℤ))).toNat
    gmFinishSteps ℓ d c x = b * (n * ℓ) + gmFinishSteps ℓ d c (gmSeq ℓ x (b * (n * ℓ))) ∧
      gmFinishSteps ℓ d c (gmSeq ℓ x (b * (n * ℓ))) ≤ n * ℓ := by
  dsimp only
  set id : Fin n := ⟨d - 1, by omega⟩
  set P : ℤ := ((n - 1 : ℕ) : ℤ) * (ℓ : ℤ)
  have hP_pos : 0 < P := mul_pos (by omega) (by omega)
  set b : ℕ := ((x id - c - 1) / P).toNat
  have hb_cast : (b : ℤ) = (x id - c - 1) / P :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith) hP_pos.le)
  set B : ℕ := b * (n * ℓ)
  set y : Fin n → ℤ := gmSeq ℓ x B
  have hy_mono : Monotone y := monotone_gmSeq ℓ hmono B
  have hy_mult : HasMultipleOf ℓ y := hasMultipleOf_gmSeq hmult B
  have hy_id : y id = x id - (b : ℤ) * P := by
    have h := gmSeq_add_mul_period hℓ hmono hmult hrange id 0 b
    rw [Nat.zero_add, gmSeq_zero] at h
    simpa [y, B, P, mul_assoc] using h
  have hy_gt : c < y id := by
    rw [hy_id, hb_cast]
    linarith [Int.emod_nonneg (x id - c - 1) hP_pos.ne', Int.mul_ediv_add_emod (x id - c - 1) P]
  have hnot_B : ¬ HasFinishCount d c y :=
    (hasFinishCount_iff_of_monotone hd1 hd hy_mono).not.mpr (not_le_of_gt hy_gt)
  refine ⟨gmFinishSteps_eq_add_of_not_hasFinishCount hn hℓ hd hmono hmult hnot_B, ?_⟩
  apply (hasFinishCount_gmSeq_iff_gmFinishSteps_le hn hℓ hd hy_mono hy_mult (n * ℓ)).mp
  rw [hasFinishCount_iff_of_monotone hd1 hd (monotone_gmSeq ℓ hy_mono (n * ℓ))]
  have hy_next : gmSeq ℓ y (n * ℓ) id = y id - P := by
    have hper := gmSeq_sub_gmSeq_add_period hℓ hy_mono hy_mult
      (vecRange_gmSeq_le_of_le hℓ hmult hrange B) id 0
    rw [gmSeq_zero, Nat.zero_add] at hper
    dsimp only [P]; linarith
  rw [hy_next, hy_id, hb_cast]
  linarith [Int.emod_lt_of_pos (x id - c - 1) hP_pos, Int.mul_ediv_add_emod (x id - c - 1) P]

/-- Racing-toward-the-finish-line dichotomy in the large-range regime (`leaderCount ℓ x < n`) when
the per-block drop `Δ` of coordinate `d - 1` is positive (`2 ≤ leaderCount ℓ x ∨ 2 ≤ d`): comparing
the finish-block quotient `q₁ = ⌊(x ⟨d - 1, _⟩ - c - 1) / Δ⌋` against the catch-up quotient
`q = ⌊(x ⟨m, _⟩ - x ⟨m - 1, _⟩) / ℓ⌋`, if `q₁ < q` then the sequence finishes within `m * ℓ` moves
after `q₁ * (m * ℓ)`, whereas if `q ≤ q₁` then it reaches `q * (m * ℓ)` unfinished and expands
`leaderCount` within `m * ℓ` further moves. -/
theorem gmFinishSteps_leader_block_dichotomy {n ℓ d : ℕ} [NeZero n] {c : ℤ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) (hd1 : 1 ≤ d) (hd : d ≤ n)
    (hmono : Monotone x) (hlead : HasLeaderMultipleOf ℓ x)
    (hm : leaderCount ℓ x < n) (hc : c < x ⟨d - 1, by omega⟩)
    (hΔ : 2 ≤ leaderCount ℓ x ∨ 2 ≤ d) :
    let m := leaderCount ℓ x
    let q := ((x ⟨m, hm⟩ -
      x ⟨m - 1, by have := one_le_leaderCount ℓ x; omega⟩) / (ℓ : ℤ)).toNat
    let Δ : ℤ := if d - 1 < m then ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) else (m : ℤ) * (ℓ : ℤ)
    let q₁ := ((x ⟨d - 1, by omega⟩ - c - 1) / Δ).toNat
    0 < Δ ∧
      (q₁ < q →
        gmFinishSteps ℓ d c x =
            q₁ * (m * ℓ) + gmFinishSteps ℓ d c (gmSeq ℓ x (q₁ * (m * ℓ))) ∧
          gmFinishSteps ℓ d c (gmSeq ℓ x (q₁ * (m * ℓ))) ≤ m * ℓ) ∧
      (q ≤ q₁ →
        gmFinishSteps ℓ d c x =
            q * (m * ℓ) + gmFinishSteps ℓ d c (gmSeq ℓ x (q * (m * ℓ))) ∧
          m + 1 ≤ leaderCount ℓ (gmSeq ℓ x (q * (m * ℓ) + m * ℓ))) := by
  dsimp only
  set m : ℕ := leaderCount ℓ x
  have hm1 : 1 ≤ m := one_le_leaderCount ℓ x
  set id : Fin n := ⟨d - 1, by omega⟩
  set q : ℕ := ((x ⟨m, hm⟩ - x ⟨m - 1, by omega⟩) / (ℓ : ℤ)).toNat
  set Δ : ℤ := if d - 1 < m then ((m - 1 : ℕ) : ℤ) * (ℓ : ℤ) else (m : ℤ) * (ℓ : ℤ)
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]; split_ifs with hlt <;> exact mul_pos (by omega) (by omega)
  set q₁ : ℕ := ((x id - c - 1) / Δ).toNat
  have hq₁_cast : (q₁ : ℤ) = (x id - c - 1) / Δ :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith) hΔ_pos.le)
  have hid_block : ∀ b ≤ q, gmSeq ℓ x (b * (m * ℓ)) id = x id - (b : ℤ) * Δ := fun b hb ↦ by
    have h := gmSeq_mul_leader_block hℓ hmono hlead hm hb id
    dsimp only [id, Δ] at h ⊢
    split_ifs at h ⊢ <;> { rw [h]; ring }
  refine ⟨hΔ_pos, fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have hq₁_gt : c < gmSeq ℓ x (q₁ * (m * ℓ)) id := by
      rw [hid_block q₁ hlt.le, hq₁_cast]
      linarith [Int.emod_nonneg (x id - c - 1) hΔ_pos.ne', Int.mul_ediv_add_emod (x id - c - 1) Δ]
    have hnot : ¬ HasFinishCount d c (gmSeq ℓ x (q₁ * (m * ℓ))) :=
      (hasFinishCount_iff_of_monotone hd1 hd (monotone_gmSeq ℓ hmono _)).not.mpr
        (not_le_of_gt hq₁_gt)
    refine ⟨gmFinishSteps_eq_add_of_not_hasFinishCount hn hℓ hd hmono hlead.hasMultipleOf hnot, ?_⟩
    apply (hasFinishCount_gmSeq_iff_gmFinishSteps_le hn hℓ hd (monotone_gmSeq ℓ hmono _)
      (hasMultipleOf_gmSeq hlead.hasMultipleOf _) (m * ℓ)).mp
    rw [← gmSeq_add, (by ring : q₁ * (m * ℓ) + m * ℓ = (q₁ + 1) * (m * ℓ)),
      hasFinishCount_iff_of_monotone hd1 hd (monotone_gmSeq ℓ hmono _)]
    change gmSeq ℓ x ((q₁ + 1) * (m * ℓ)) id ≤ c
    rw [hid_block (q₁ + 1) hlt]
    push_cast; rw [hq₁_cast]
    linarith [Int.emod_lt_of_pos (x id - c - 1) hΔ_pos, Int.mul_ediv_add_emod (x id - c - 1) Δ]
  · have hq_le_q₁ : (q : ℤ) * Δ ≤ (q₁ : ℤ) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hΔ_pos.le
    have hq_gt : c < gmSeq ℓ x (q * (m * ℓ)) id := by
      rw [hid_block q le_rfl]; rw [hq₁_cast] at hq_le_q₁
      linarith [Int.emod_nonneg (x id - c - 1) hΔ_pos.ne', Int.mul_ediv_add_emod (x id - c - 1) Δ]
    have hnot : ¬ HasFinishCount d c (gmSeq ℓ x (q * (m * ℓ))) :=
      (hasFinishCount_iff_of_monotone hd1 hd (monotone_gmSeq ℓ hmono _)).not.mpr
        (not_le_of_gt hq_gt)
    exact ⟨gmFinishSteps_eq_add_of_not_hasFinishCount hn hℓ hd hmono hlead.hasMultipleOf hnot,
      (leaderCount_add_one_le_after_block hℓ hmono hlead hm).2.2⟩

/-- Companion singleton-leader `d = 1` reduction (`leaderCount ℓ x = 1`): when `c < x (firstIdx n)`,
the first coordinate remains fixed at `x (firstIdx n)` across all `q * ℓ` catch-up moves, so
`gmFinishSteps ℓ 1 c x = q * ℓ + gmFinishSteps ℓ 1 c (gmSeq ℓ x (q * ℓ))` and `leaderCount` reaches
at least `2` within `ℓ` further moves. -/
theorem gmFinishSteps_leader_block_of_one {n ℓ : ℕ} [NeZero n] {c : ℤ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hlead : HasLeaderMultipleOf ℓ x)
    (hm1 : leaderCount ℓ x = 1) (hc : c < x (firstIdx n)) :
    let q := ((x ⟨1, by omega⟩ - x (firstIdx n)) / (ℓ : ℤ)).toNat
    gmSeq ℓ x (q * ℓ) (firstIdx n) = x (firstIdx n) ∧
      gmFinishSteps ℓ 1 c x = q * ℓ + gmFinishSteps ℓ 1 c (gmSeq ℓ x (q * ℓ)) ∧
      2 ≤ leaderCount ℓ (gmSeq ℓ x (q * ℓ + ℓ)) := by
  dsimp only
  have hm_lt : leaderCount ℓ x < n := by omega
  set q : ℕ := ((x ⟨1, by omega⟩ - x (firstIdx n)) / (ℓ : ℤ)).toNat
  have hq_eq : q = ((x ⟨leaderCount ℓ x, hm_lt⟩ -
      x ⟨leaderCount ℓ x - 1, by omega⟩) / (ℓ : ℤ)).toNat := by
    have hi1 : (⟨leaderCount ℓ x, hm_lt⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext hm1
    have hi0 : (⟨leaderCount ℓ x - 1, by omega⟩ : Fin n) = firstIdx n := Fin.ext (by simp [hm1])
    rw [hi1, hi0]
  have hfirst : gmSeq ℓ x (q * ℓ) (firstIdx n) = x (firstIdx n) := by
    have h := gmSeq_mul_leader_block_of_lt hℓ hmono hlead hm_lt (le_of_eq hq_eq)
      (i := firstIdx n) (by simp [hm1])
    simpa [hm1] using h
  have hnot : ¬ HasFinishCount 1 c (gmSeq ℓ x (q * ℓ)) := by
    rw [hasFinishCount_iff_of_monotone le_rfl (by omega) (monotone_gmSeq ℓ hmono _)]
    change ¬ gmSeq ℓ x (q * ℓ) (firstIdx n) ≤ c
    rw [hfirst]; linarith
  have hexp := (leaderCount_add_one_le_after_block hℓ hmono hlead hm_lt).2.2
  rw [← hq_eq, hm1, one_mul] at hexp
  exact ⟨hfirst,
    gmFinishSteps_eq_add_of_not_hasFinishCount hn hℓ (by omega) hmono hlead.hasMultipleOf hnot,
    hexp⟩

/-- Cross-section identity: for `2 ≤ n` and any stone-pile vector `x : Fin n → ℕ` (without sorting
or parity assumptions), the M-rule stopping time `mRuleSteps x` of Exact Slow NIM `NIM(n, n - 1)`
equals `gmFinishSteps 2 2 0 (natToIntVec x)`. -/
theorem mRuleSteps_eq_gmFinishSteps {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n → ℕ) :
    mRuleSteps x = gmFinishSteps 2 2 0 (natToIntVec x) := by
  have hfin_iff : ∀ y : Fin n → ℕ, HasFinishCount 2 0 (natToIntVec y) ↔ IsNimSubOneTerminal y := by
    intro y
    rw [hasFinishCount_iff, isNimSubOneTerminal_iff]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ natToIntVec y i ≤ 0) =
        Finset.univ.filter (fun i : Fin n ↦ y i = 0) :=
      Finset.filter_congr fun i _ ↦ by simp only [natToIntVec_apply]; omega
    rw [hfilt]
  let k := mRuleSteps x
  let S : Set ℕ := {j : ℕ | HasFinishCount 2 0 (gmSeq 2 (natToIntVec x) j)}
  have hk_mem : k ∈ S := by
    change HasFinishCount 2 0 (gmSeq 2 (natToIntVec x) k)
    rw [natToIntVec_mRuleMove_iterate (le_rfl : k ≤ mRuleSteps x), hfin_iff]
    exact isNimSubOneTerminal_iterate_mRuleSteps hn x
  have hle : gmFinishSteps 2 2 0 (natToIntVec x) ≤ k := Nat.sInf_le hk_mem
  have hge : k ≤ gmFinishSteps 2 2 0 (natToIntVec x) := by
    by_contra hlt
    have hlt' : gmFinishSteps 2 2 0 (natToIntVec x) < k := Nat.lt_of_not_ge hlt
    have hmem : HasFinishCount 2 0 (gmSeq 2 (natToIntVec x)
        (gmFinishSteps 2 2 0 (natToIntVec x))) := Nat.sInf_mem (s := S) ⟨k, hk_mem⟩
    rw [natToIntVec_mRuleMove_iterate hlt'.le, hfin_iff] at hmem
    exact not_isNimSubOneTerminal_iterate_of_lt hlt' hmem
  exact le_antisymm hge hle

/-! ### Statement-discrepancy counterexamples -/

private theorem gmStep_eq {n : ℕ} [NeZero n] (ℓ j : ℕ) (x y z : Fin n → ℤ) (p : Fin n)
    (hj : gmSeq ℓ x j = y)
    (h : (ℓ : ℤ) ∣ y p ∧ (∀ q : Fin n, (ℓ : ℤ) ∣ y q → y p ≤ y q) ∧
      (∀ q : Fin n, (ℓ : ℤ) ∣ y q → y q = y p → q ≤ p) ∧
      (∀ i : Fin n, (if i = p then y i else y i - 1) = z i)) :
    gmSeq ℓ x (j + 1) = z := by
  have hp : gmPivot ℓ y = p := gmPivot_eq_of_isPivot h.1 h.2.1 h.2.2.1
  rw [gmSeq_succ, hj]; ext i; rw [gmMove_apply, hp, h.2.2.2 i]

/-- On `![2, 3, 5, 7]` (`n = 4, ℓ = 3`), which satisfies `Monotone`, `HasLeaderMultipleOf 3`,
`leaderCount 3 x = 3`, and `((x 3 - x 2) / 3).toNat = 0`, after `ℓ = 3` moves the state is
`![0, 2, 2, 4]` with `leaderCount = 3` (`vecRange = 4 > 3`), and coordinate `3` joins the leaders
only at move `4 ≤ 3 * 3 = 9`. -/
theorem sec26_leader_join_exceeds_ell_steps_counterexample :
    let x : Fin 4 → ℤ := ![2, 3, 5, 7]
    Monotone x ∧ HasLeaderMultipleOf 3 x ∧ leaderCount 3 x = 3 ∧
      ((x 3 - x 2) / (3 : ℤ)).toNat = 0 ∧
      gmSeq 3 x 3 = ![0, 2, 2, 4] ∧ leaderCount 3 (gmSeq 3 x 3) = 3 ∧
      3 < vecRange (gmSeq 3 x 3) ∧
      gmSeq 3 x 4 = ![0, 1, 1, 3] ∧ leaderCount 3 (gmSeq 3 x 4) = 4 := by
  dsimp only
  let x : Fin 4 → ℤ := ![2, 3, 5, 7]
  have hmono : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hlead : HasLeaderMultipleOf 3 x := ⟨1, by decide, ⟨1, rfl⟩⟩
  have h1 := gmStep_eq 3 0 x x ![1, 3, 4, 6] 1 rfl (by decide)
  have h2 := gmStep_eq 3 1 x ![1, 3, 4, 6] ![0, 3, 3, 5] 1 h1 (by decide)
  have h3 := gmStep_eq 3 2 x ![0, 3, 3, 5] ![0, 2, 2, 4] 0 h2 (by decide)
  have h4 := gmStep_eq 3 3 x ![0, 2, 2, 4] ![0, 1, 1, 3] 0 h3 (by decide)
  have hcnt0 : leaderCount 3 x = 3 := by
    have hm2 : IsLeader 3 x 2 := by decide
    have hm3 : ¬ IsLeader 3 x 3 := by decide
    have h2' := (isLeader_iff_lt_leaderCount hmono 2).mp hm2
    have h3' := (isLeader_iff_lt_leaderCount hmono 3).not.mp hm3
    dsimp only [Fin.val_two] at h2'
    have hv3 : (3 : Fin 4).1 = 3 := rfl
    rw [hv3] at h3'; omega
  have hcnt3 : leaderCount 3 (gmSeq 3 x 3) = 3 := by
    have hle : leaderCount 3 (gmSeq 3 x 0) ≤ leaderCount 3 (gmSeq 3 x 3) :=
      leaderCount_gmSeq_mono (by omega) hlead (Nat.zero_le 3)
    rw [gmSeq_zero, hcnt0] at hle
    have hlt : leaderCount 3 (gmSeq 3 x 3) < 4 :=
      (leaderCount_lt_iff_lt_vecRange (monotone_gmSeq 3 hmono 3)).mpr
        (by rw [h3, vecRange_apply]; decide)
    omega
  have hcnt4 : leaderCount 3 (gmSeq 3 x 4) = 4 :=
    (leaderCount_eq_iff_vecRange_le (monotone_gmSeq 3 hmono 4)).mpr
      (by rw [h4, vecRange_apply]; decide)
  exact ⟨hmono, hlead, hcnt0, by decide, h3, hcnt3, by rw [h3, vecRange_apply]; decide, h4, hcnt4⟩

/-- On `![0, 9]` (`n = 2, ℓ = 3`), which satisfies `Monotone`, `HasLeaderMultipleOf 3`, and
`leaderCount 3 x = 1`, the `q * (m * ℓ) = 9` leader-block jump lands on `![0, 0]`, `3` moves
strictly past `firstSmallRangeStep 3 x = 6` (`lastLargeRangeStep 3 x = 5`, `gmSeq 3 x 6 = ![0, 3]`).
-/
theorem sec26_block_jump_overshoots_entry_counterexample :
    let x : Fin 2 → ℤ := ![0, 9]
    Monotone x ∧ HasLeaderMultipleOf 3 x ∧ leaderCount 3 x = 1 ∧
      ((x 1 - x 0) / (3 : ℤ)).toNat * (leaderCount 3 x * 3) = 9 ∧
      lastLargeRangeStep 3 x = 5 ∧ firstSmallRangeStep 3 x = 6 ∧
      gmSeq 3 x 6 = ![0, 3] ∧ gmSeq 3 x 9 = ![0, 0] := by
  dsimp only
  let x : Fin 2 → ℤ := ![0, 9]
  have hmono : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hlead : HasLeaderMultipleOf 3 x := ⟨0, by decide, ⟨0, rfl⟩⟩
  have hcnt : leaderCount 3 x = 1 := by
    have hlt : leaderCount 3 x < 2 :=
      (leaderCount_lt_iff_lt_vecRange hmono).mpr (by rw [vecRange_apply]; decide)
    have hge := one_le_leaderCount 3 x
    omega
  have h1 := gmStep_eq 3 0 x x ![0, 8] 0 rfl (by decide)
  have h2 := gmStep_eq 3 1 x ![0, 8] ![0, 7] 0 h1 (by decide)
  have h3 := gmStep_eq 3 2 x ![0, 7] ![0, 6] 0 h2 (by decide)
  have h4 := gmStep_eq 3 3 x ![0, 6] ![0, 5] 0 h3 (by decide)
  have h5 := gmStep_eq 3 4 x ![0, 5] ![0, 4] 0 h4 (by decide)
  have h6 := gmStep_eq 3 5 x ![0, 4] ![0, 3] 0 h5 (by decide)
  have h7 := gmStep_eq 3 6 x ![0, 3] ![0, 2] 0 h6 (by decide)
  have h8 := gmStep_eq 3 7 x ![0, 2] ![0, 1] 0 h7 (by decide)
  have h9 := gmStep_eq 3 8 x ![0, 1] ![0, 0] 0 h8 (by decide)
  have hfirst6 : firstSmallRangeStep 3 x = 6 := by
    have hle6 : firstSmallRangeStep 3 x ≤ 6 :=
      (vecRange_gmSeq_le_iff_firstSmallRangeStep_le (by omega) hmono hlead.hasMultipleOf 6).mp
        (by rw [h6, vecRange_apply]; decide)
    have hnot5 : ¬ (firstSmallRangeStep 3 x ≤ 5) :=
      (vecRange_gmSeq_le_iff_firstSmallRangeStep_le (by omega) hmono hlead.hasMultipleOf 5).not.mp
        (by rw [h5, vecRange_apply]; decide)
    omega
  have hlast5 : lastLargeRangeStep 3 x = 5 := by rw [lastLargeRangeStep_def, hfirst6]
  exact ⟨hmono, hlead, hcnt, by rw [hcnt]; decide, hlast5, hfirst6, h6, h9⟩

/-- At `n = 1, d = 1, ℓ = 2`, the monotone vector `![2] : Fin 1 → ℤ` satisfies `HasMultipleOf 2`
and `0 < (![2] : Fin 1 → ℤ) 0`, yet `gmSeq 2 ![2] j = ![2]` for all `j : ℕ`, so
`HasFinishCount 1 0` is never reached (`2 ≤ n` is essential in `exists_hasFinishCount_gmSeq`). -/
theorem sec27_finish_never_reached_n_eq_one_counterexample :
    let x : Fin 1 → ℤ := ![2]
    Monotone x ∧ HasMultipleOf 2 x ∧ (∀ j : ℕ, gmSeq 2 x j = x) ∧
      ∀ j : ℕ, ¬ HasFinishCount 1 0 (gmSeq 2 x j) := by
  dsimp only
  let x : Fin 1 → ℤ := ![2]
  have hmono : Monotone x := fun i j _ ↦ by fin_cases i; fin_cases j; rfl
  have hseq : ∀ j : ℕ, gmSeq 2 x j = x := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [gmSeq_succ, ih]; ext i
      rw [gmMove_apply, Subsingleton.elim i (gmPivot 2 x), ite_eq_left rfl]
  refine ⟨hmono, ⟨0, ⟨1, rfl⟩⟩, hseq, fun j ↦ ?_⟩
  rw [hseq j, hasFinishCount_iff_of_monotone le_rfl le_rfl hmono]
  decide

/-- On `![0, 2, 10]` (`n = 3, ℓ = 2, d = 2`), which satisfies `Monotone`, `HasLeaderMultipleOf 2`,
`¬ HasFinishCount 2 0 x`, and `leaderCount 2 x = 2`, the finish-step estimate
`N₁ = 2 * 2 * (x 1 / 2).toNat = 4` is strictly less than the catch-up estimate
`N₂ = 2 * 2 * ((x 2 - x 1) / 2).toNat = 16`, and the sequence already finishes at step `2 ≤ N₁`
while `leaderCount` remains `2` throughout steps `0, …, N₁` (confirming that `N₁ < N₂` is the
finishing branch rather than the leader-expansion branch). -/
theorem sec27_branch_swap_counterexample :
    let x : Fin 3 → ℤ := ![0, 2, 10]
    let m := leaderCount 2 x
    let N₁ := m * 2 * (x 1 / (2 : ℤ)).toNat
    let N₂ := m * 2 * ((x 2 - x 1) / (2 : ℤ)).toNat
    Monotone x ∧ HasLeaderMultipleOf 2 x ∧ ¬ HasFinishCount 2 0 x ∧ m = 2 ∧
      N₁ = 4 ∧ N₂ = 16 ∧ N₁ < N₂ ∧ gmFinishSteps 2 2 0 x = 2 ∧
      HasFinishCount 2 0 (gmSeq 2 x N₁) ∧ leaderCount 2 (gmSeq 2 x N₁) = 2 := by
  dsimp only
  let x : Fin 3 → ℤ := ![0, 2, 10]
  have hmono : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hlead : HasLeaderMultipleOf 2 x := ⟨0, by decide, ⟨0, rfl⟩⟩
  have hcnt : leaderCount 2 x = 2 := by
    have hm1 : IsLeader 2 x 1 := by decide
    have hm2 : ¬ IsLeader 2 x 2 := by decide
    have h1' := (isLeader_iff_lt_leaderCount hmono 1).mp hm1
    have h2' := (isLeader_iff_lt_leaderCount hmono 2).not.mp hm2
    dsimp only [Fin.val_one, Fin.val_two] at h1' h2'; omega
  have hs1 := gmStep_eq 2 0 x x ![0, 1, 9] 0 rfl (by decide)
  have hs2 := gmStep_eq 2 1 x ![0, 1, 9] ![0, 0, 8] 0 hs1 (by decide)
  have hs3 := gmStep_eq 2 2 x ![0, 0, 8] ![-1, 0, 7] 1 hs2 (by decide)
  have hs4 := gmStep_eq 2 3 x ![-1, 0, 7] ![-2, 0, 6] 1 hs3 (by decide)
  have hfin2 : gmFinishSteps 2 2 0 x = 2 := by
    have hle2 : gmFinishSteps 2 2 0 x ≤ 2 :=
      (hasFinishCount_gmSeq_iff_gmFinishSteps_le (by omega) (by omega) (by omega)
        hmono hlead.hasMultipleOf 2).mp (by rw [hs2]; decide)
    have hnot1 : ¬ (gmFinishSteps 2 2 0 x ≤ 1) :=
      (hasFinishCount_gmSeq_iff_gmFinishSteps_le (by omega) (by omega) (by omega)
        hmono hlead.hasMultipleOf 1).not.mp (by rw [hs1]; decide)
    omega
  have hcnt4 : leaderCount 2 (gmSeq 2 x 4) = 2 := by
    have hle : leaderCount 2 (gmSeq 2 x 0) ≤ leaderCount 2 (gmSeq 2 x 4) :=
      leaderCount_gmSeq_mono (by omega) hlead (Nat.zero_le 4)
    rw [gmSeq_zero, hcnt] at hle
    have hlt : leaderCount 2 (gmSeq 2 x 4) < 3 :=
      (leaderCount_lt_iff_lt_vecRange (monotone_gmSeq 2 hmono 4)).mpr
        (by rw [hs4, vecRange_apply]; decide)
    omega
  have hN1 : leaderCount 2 x * 2 * (x 1 / (2 : ℤ)).toNat = 4 := by rw [hcnt]; decide
  have hN2 : leaderCount 2 x * 2 * ((x 2 - x 1) / (2 : ℤ)).toNat = 16 := by rw [hcnt]; decide
  refine ⟨hmono, hlead, by decide, hcnt, hN1, hN2, by rw [hN1, hN2]; omega, hfin2, ?_, ?_⟩
  · rw [hN1, hs4]; decide
  · rw [hN1]; exact hcnt4

/-- On `![2, 4, 4, 100]` (`n = 4, ℓ = 2, d = 2, c = 0`), which satisfies `Monotone`,
`HasLeaderMultipleOf 2`, `¬ HasFinishCount 2 0 x`, and `leaderCount 2 x = 3`, the sequence finishes
at step `4`: `m * 2 * (x 1 / 2).toNat = 12` overshoots finishing (because leader coordinate `x 1`
drops by `Δ = (m - 1) * 2 = 4` per `6`-move block, giving `q₁ = 0`), and the remainder from
`q₁ * 6 = 0` is `4 > 2 = ℓ` (bounded by `m * ℓ = 6`, not `ℓ`). -/
theorem sec27_finish_block_drop_and_rem_counterexample :
    let x : Fin 4 → ℤ := ![2, 4, 4, 100]
    let m := leaderCount 2 x
    Monotone x ∧ HasLeaderMultipleOf 2 x ∧ ¬ HasFinishCount 2 0 x ∧ m = 3 ∧
      m * 2 * (x 1 / (2 : ℤ)).toNat = 12 ∧ ((x 1 - 1) / (4 : ℤ)).toNat = 0 ∧
      gmFinishSteps 2 2 0 x = 4 ∧ 2 < gmFinishSteps 2 2 0 x := by
  dsimp only
  let x : Fin 4 → ℤ := ![2, 4, 4, 100]
  have hmono : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hlead : HasLeaderMultipleOf 2 x := ⟨0, by decide, ⟨1, rfl⟩⟩
  have hcnt : leaderCount 2 x = 3 := by
    have hm2 : IsLeader 2 x 2 := by decide
    have hm3 : ¬ IsLeader 2 x 3 := by decide
    have h2' := (isLeader_iff_lt_leaderCount hmono 2).mp hm2
    have h3' := (isLeader_iff_lt_leaderCount hmono 3).not.mp hm3
    have hv2 : (2 : Fin 4).1 = 2 := rfl
    have hv3 : (3 : Fin 4).1 = 3 := rfl
    rw [hv2] at h2'; rw [hv3] at h3'; omega
  have hs1 := gmStep_eq 2 0 x x ![2, 3, 3, 99] 0 rfl (by decide)
  have hs2 := gmStep_eq 2 1 x ![2, 3, 3, 99] ![2, 2, 2, 98] 0 hs1 (by decide)
  have hs3 := gmStep_eq 2 2 x ![2, 2, 2, 98] ![1, 1, 2, 97] 2 hs2 (by decide)
  have hs4 := gmStep_eq 2 3 x ![1, 1, 2, 97] ![0, 0, 2, 96] 2 hs3 (by decide)
  have hfin : gmFinishSteps 2 2 0 x = 4 := by
    have hle4 : gmFinishSteps 2 2 0 x ≤ 4 :=
      (hasFinishCount_gmSeq_iff_gmFinishSteps_le (by omega) (by omega) (by omega)
        hmono hlead.hasMultipleOf 4).mp (by rw [hs4]; decide)
    have hnot3 : ¬ (gmFinishSteps 2 2 0 x ≤ 3) :=
      (hasFinishCount_gmSeq_iff_gmFinishSteps_le (by omega) (by omega) (by omega)
        hmono hlead.hasMultipleOf 3).not.mp (by rw [hs3]; decide)
    omega
  exact ⟨hmono, hlead, by decide, hcnt, by rw [hcnt]; decide, by decide, hfin, by rw [hfin]; omega⟩

end Papers.arxiv_2311_03257

