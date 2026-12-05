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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations of the GM-Rule and the Range Lemma

This module formalizes under standard Lean axioms the foundational definitions, invariants,
fallback conventions, and range bounds for the Gurvich–Naumova GM-rule on `Fin n → ℤ`.
Given `n ≥ 1` (`[NeZero n]`) and `ℓ ≥ 2`, `gmPivot ℓ x` selects the rightmost minimal multiple of
`ℓ` in `x` (or the rightmost maximum entry when none exists), `gmMove ℓ x` keeps the pivotal entry
and reduces all other entries by `1`, and `gmSeq ℓ x` iterates `gmMove ℓ`.

## Main declarations

- `Papers.«arxiv-2311.03257».firstIdx`, `Papers.«arxiv-2311.03257».lastIdx`,
  `Papers.«arxiv-2311.03257».vecRange`, `Papers.«arxiv-2311.03257».cyclicPredEquiv`: endpoints,
  vector range, and cyclic shifts on `Fin n` with `ZMod n` compatibility.
- `Papers.«arxiv-2311.03257».HasMultipleOf`, `Papers.«arxiv-2311.03257».gmPivot`,
  `Papers.«arxiv-2311.03257».gmPivotalEntry`, `Papers.«arxiv-2311.03257».gmPivot_eq_iff`:
  divisibility predicate, GM-pivot, pivotal entry, and uniqueness characterization.
- `Papers.«arxiv-2311.03257».gmMove`, `Papers.«arxiv-2311.03257».gmSeq`,
  `Papers.«arxiv-2311.03257».gmMoveReduceAll`,
  `Papers.«arxiv-2311.03257».gmSeq_ne_self_of_two_le`,
  `Papers.«arxiv-2311.03257».iterate_gmMoveReduceAll_ne_self`,
  `Papers.«arxiv-2311.03257».not_gmMove_two_eq_of_not_hasMultipleOf`: GM-move, GM-sequence,
  invariants, fallback conventions, irreturnability, and predecessor exclusion.
- `Papers.«arxiv-2311.03257».vecRange_gmSeq_le_of_le`,
  `Papers.«arxiv-2311.03257».vecRange_gmSeq_sub_le`,
  `Papers.«arxiv-2311.03257».exists_vecRange_sub_vecRange_gmSeq_ge`: Range `ℓ` Lemma and contrast.

## Source correspondence

- `main.tex`, Section 1 (`\label{s0}`, lines 176–240), Remark 1
  (lines 212–227), Section 2.1 Lemma 1 (`\label{l2}`, lines 327–371), and Table 1
  (`\label{tab:sub1}`).

## Formalization notes

- In Remark 1 (`main.tex`, lines 212–227), under the fallback rule keeping `x_n`, reaching a
  multiple of `ℓ` within `ℓ - 1` moves and irreturnability both require `2 ≤ n`; at `n = 1, ℓ = 2`,
  `![1] : Fin 1 → ℤ` satisfies `gmSeq 2 ![1] k = ![1]` for all `k`
  (`remark1_keep_last_n_eq_one_counterexample`).
- In Remark 1, while every vector `x` lacking a multiple of `ℓ` is irreturnable along forward
  trajectories (`gmSeq_ne_self_of_two_le` for `2 ≤ n` and `iterate_gmMoveReduceAll_ne_self` for
  `1 ≤ n`) and has no predecessor at all when `ℓ = 2` (`not_gmMove_two_eq_of_not_hasMultipleOf`,
  `not_gmMoveReduceAll_two_eq_of_not_hasMultipleOf`), for `ℓ ≥ 3` a fallback move from another
  multiple-free monotone vector `y` can enter `x` (`remark1_predecessor_ell_three_counterexample`:
  `gmMove 3 ![2, 4] = ![1, 4]` and `gmMoveReduceAll 3 ![2, 5] = ![1, 4]`).
-/

@[expose] public section

namespace Papers.arxiv_2311_03257

/-! ### Endpoint indices, vector range, and cyclic shifts on `Fin n` -/

/-- The first coordinate index `0` in `Fin n` for a positive vector length `n`. -/
def firstIdx (n : ℕ) [NeZero n] : Fin n := ⟨0, NeZero.pos n⟩

/-- The last coordinate index `n - 1` in `Fin n` for a positive vector length `n`. -/
def lastIdx (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Definitional unfolding of `firstIdx`. -/
theorem firstIdx_def (n : ℕ) [NeZero n] : firstIdx n = ⟨0, NeZero.pos n⟩ := rfl

/-- Definitional unfolding of `lastIdx`. -/
theorem lastIdx_def (n : ℕ) [NeZero n] :
    lastIdx n = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := rfl

/-- The underlying natural number of `firstIdx n` is `0`. -/
@[simp, grind =] theorem val_firstIdx (n : ℕ) [NeZero n] : (firstIdx n).1 = 0 := rfl

/-- The underlying natural number of `lastIdx n` is `n - 1`. -/
@[simp, grind =] theorem val_lastIdx (n : ℕ) [NeZero n] : (lastIdx n).1 = n - 1 := rfl

/-- Every index in `Fin n` is at least `firstIdx n`. -/
@[simp] theorem firstIdx_le {n : ℕ} [NeZero n] (i : Fin n) : firstIdx n ≤ i := Nat.zero_le i.1

/-- Every index in `Fin n` is at most `lastIdx n`. -/
@[simp] theorem le_lastIdx {n : ℕ} [NeZero n] (i : Fin n) : i ≤ lastIdx n := by
  change i.1 ≤ n - 1; omega

/-- An index bounded above by `firstIdx n` equals `firstIdx n`. -/
theorem eq_firstIdx_of_le {n : ℕ} [NeZero n] {i : Fin n} (h : i ≤ firstIdx n) :
    i = firstIdx n := le_antisymm h (firstIdx_le i)

/-- An index bounded below by `lastIdx n` equals `lastIdx n`. -/
theorem eq_lastIdx_of_le {n : ℕ} [NeZero n] {i : Fin n} (h : lastIdx n ≤ i) :
    i = lastIdx n := le_antisymm (le_lastIdx i) h

/-- Strict inequality `firstIdx n < i` holds if and only if `i ≠ firstIdx n`. -/
theorem firstIdx_lt_iff {n : ℕ} [NeZero n] {i : Fin n} : firstIdx n < i ↔ i ≠ firstIdx n :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (firstIdx_le i) h.symm⟩

/-- Strict inequality `i < lastIdx n` holds if and only if `i ≠ lastIdx n`. -/
theorem lt_lastIdx_iff {n : ℕ} [NeZero n] {i : Fin n} : i < lastIdx n ↔ i ≠ lastIdx n :=
  ⟨ne_of_lt, fun h ↦ lt_of_le_of_ne (le_lastIdx i) h⟩

/-- When `2 ≤ n`, `firstIdx n` is strictly less than `lastIdx n`. -/
theorem firstIdx_lt_lastIdx {n : ℕ} [NeZero n] (hn : 2 ≤ n) : firstIdx n < lastIdx n := by
  change 0 < n - 1; omega

/-- When `2 ≤ n`, `firstIdx n` and `lastIdx n` are distinct. -/
theorem firstIdx_ne_lastIdx {n : ℕ} [NeZero n] (hn : 2 ≤ n) : firstIdx n ≠ lastIdx n :=
  (firstIdx_lt_lastIdx hn).ne

/-- When `n = 1`, `firstIdx n` and `lastIdx n` coincide. -/
theorem firstIdx_eq_lastIdx {n : ℕ} [NeZero n] (hn : n = 1) : firstIdx n = lastIdx n := by
  ext; simp [hn]

/-- The range `x (lastIdx n) - x (firstIdx n)` of an integer vector `x : Fin n → ℤ`. -/
def vecRange {n : ℕ} [NeZero n] (x : Fin n → ℤ) : ℤ := x (lastIdx n) - x (firstIdx n)

/-- Definitional unfolding of `vecRange`. -/
theorem vecRange_def {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    vecRange x = x (lastIdx n) - x (firstIdx n) := rfl

/-- Evaluation of `vecRange` as the difference of endpoint coordinates. -/
@[simp, grind =] theorem vecRange_apply {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    vecRange x = x (lastIdx n) - x (firstIdx n) := rfl

/-- The range of a monotone vector is nonnegative. -/
theorem vecRange_nonneg {n : ℕ} [NeZero n] {x : Fin n → ℤ} (hx : Monotone x) : 0 ≤ vecRange x :=
  sub_nonneg.mpr (hx (firstIdx_le (lastIdx n)))

/-- Any pairwise entry difference of a monotone vector is bounded above by `vecRange x`. -/
theorem sub_le_vecRange {n : ℕ} [NeZero n] {x : Fin n → ℤ} (hx : Monotone x) (i j : Fin n) :
    x j - x i ≤ vecRange x := by
  rw [vecRange_def]; linarith [hx (firstIdx_le i), hx (le_lastIdx j)]

/-- On a subsingleton index type `Fin n`, every vector has range `0`. -/
theorem vecRange_eq_zero_of_subsingleton {n : ℕ} [NeZero n] [Subsingleton (Fin n)]
    (x : Fin n → ℤ) : vecRange x = 0 := by
  rw [vecRange_def, Subsingleton.elim (lastIdx n) (firstIdx n), sub_self]

/-- When `n = 1`, every vector `x : Fin n → ℤ` has range `0`. -/
theorem vecRange_eq_zero_of_eq_one {n : ℕ} [NeZero n] (hn : n = 1) (x : Fin n → ℤ) :
    vecRange x = 0 := by rw [vecRange_def, firstIdx_eq_lastIdx hn, sub_self]

/-- If `vecRange x ≠ 0`, the dimension `n` is at least `2`. -/
theorem two_le_of_vecRange_ne_zero {n : ℕ} [NeZero n] {x : Fin n → ℤ} (h : vecRange x ≠ 0) :
    2 ≤ n := by
  have hnpos : 0 < n := NeZero.pos n
  by_contra hn; exact h (vecRange_eq_zero_of_eq_one (by omega) x)

/-- Cyclic predecessor on `Fin n`, sending `0` to `n - 1` and `i > 0` to `i - 1`. -/
def cyclicPred {n : ℕ} [NeZero n] (i : Fin n) : Fin n :=
  if _ : i.1 = 0 then lastIdx n else ⟨i.1 - 1, by omega⟩

/-- Cyclic successor on `Fin n`, sending `n - 1` to `0` and `i < n - 1` to `i + 1`. -/
def cyclicSucc {n : ℕ} [NeZero n] (i : Fin n) : Fin n :=
  if _ : i.1 + 1 = n then firstIdx n else ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `cyclicPred`. -/
theorem cyclicPred_def {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicPred i = if _ : i.1 = 0 then lastIdx n else ⟨i.1 - 1, by omega⟩ := rfl

/-- Definitional unfolding of `cyclicSucc`. -/
theorem cyclicSucc_def {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicSucc i = if _ : i.1 + 1 = n then firstIdx n else ⟨i.1 + 1, by omega⟩ := rfl

/-- `cyclicPred` maps `firstIdx n` to `lastIdx n`. -/
@[simp, grind =] theorem cyclicPred_firstIdx (n : ℕ) [NeZero n] :
    cyclicPred (firstIdx n) = lastIdx n := by simp [cyclicPred]

/-- On any index distinct from `firstIdx n`, `cyclicPred` subtracts `1` from the coordinate. -/
theorem val_cyclicPred_of_ne_firstIdx {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ firstIdx n) :
    (cyclicPred i).1 = i.1 - 1 := by
  have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [cyclicPred, hi0]

/-- On any index distinct from `firstIdx n`, `cyclicPred i` is strictly less than `i`. -/
theorem cyclicPred_lt_of_ne_firstIdx {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ firstIdx n) :
    cyclicPred i < i := by
  have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
  change (cyclicPred i).1 < i.1; rw [val_cyclicPred_of_ne_firstIdx hi]; omega

/-- `cyclicSucc` maps `lastIdx n` to `firstIdx n`. -/
@[simp, grind =] theorem cyclicSucc_lastIdx (n : ℕ) [NeZero n] :
    cyclicSucc (lastIdx n) = firstIdx n := by
  have hn : 0 < n := NeZero.pos n; simp [cyclicSucc, (by omega : n - 1 + 1 = n)]

/-- On any index distinct from `lastIdx n`, `cyclicSucc` adds `1` to the coordinate value. -/
theorem val_cyclicSucc_of_ne_lastIdx {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ lastIdx n) :
    (cyclicSucc i).1 = i.1 + 1 := by
  have hin : i.1 + 1 ≠ n := fun h ↦ hi (Fin.ext (by simp; omega)); simp [cyclicSucc, hin]

/-- `cyclicPred` is a left inverse to `cyclicSucc`. -/
@[simp] theorem cyclicPred_cyclicSucc {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicPred (cyclicSucc i) = i := by
  have hn : 0 < n := NeZero.pos n
  by_cases hi : i = lastIdx n
  · subst hi; simp
  · ext; have hval := val_cyclicSucc_of_ne_lastIdx hi
    have hne : cyclicSucc i ≠ firstIdx n := fun h0 ↦ by rw [h0, val_firstIdx] at hval; omega
    rw [val_cyclicPred_of_ne_firstIdx hne, hval]; omega

/-- `cyclicSucc` is a left inverse to `cyclicPred`. -/
@[simp] theorem cyclicSucc_cyclicPred {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicSucc (cyclicPred i) = i := by
  have hn : 0 < n := NeZero.pos n
  by_cases hi : i = firstIdx n
  · subst hi; simp
  · ext; have hval := val_cyclicPred_of_ne_firstIdx hi
    have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    have hne : cyclicPred i ≠ lastIdx n := fun hlast ↦ by
      rw [hlast, val_lastIdx] at hval; have := i.2; omega
    rw [val_cyclicSucc_of_ne_lastIdx hne, hval]; omega

/-- Cyclic predecessor bundled as a self-equivalence of `Fin n` with inverse `cyclicSucc`. -/
def cyclicPredEquiv (n : ℕ) [NeZero n] : Fin n ≃ Fin n where
  toFun := cyclicPred; invFun := cyclicSucc
  left_inv := cyclicSucc_cyclicPred; right_inv := cyclicPred_cyclicSucc

/-- Evaluation of `cyclicPredEquiv n` is `cyclicPred`. -/
@[simp] theorem cyclicPredEquiv_apply {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicPredEquiv n i = cyclicPred i := rfl

/-- Evaluation of `(cyclicPredEquiv n).symm` is `cyclicSucc`. -/
@[simp] theorem cyclicPredEquiv_symm_apply {n : ℕ} [NeZero n] (i : Fin n) :
    (cyclicPredEquiv n).symm i = cyclicSucc i := rfl

/-- `cyclicPred` is bijective on `Fin n`. -/
theorem cyclicPred_bijective (n : ℕ) [NeZero n] : Function.Bijective (cyclicPred (n := n)) :=
  (cyclicPredEquiv n).bijective

/-- In `ZMod n`, `cyclicPred` subtracts `1` from the residue class of `i`. -/
theorem coe_val_cyclicPred {n : ℕ} [NeZero n] (i : Fin n) :
    ((cyclicPred i).1 : ZMod n) = (i.1 : ZMod n) - 1 := by
  have hn : 1 ≤ n := NeZero.pos n
  unfold cyclicPred; split_ifs with h0
  · simp [h0, Nat.cast_sub hn]
  · simp [Nat.cast_sub (by omega : 1 ≤ i.1)]

/-- In `ZMod n`, the difference between `i` and `cyclicPred i` equals `1`. -/
theorem sub_coe_val_cyclicPred {n : ℕ} [NeZero n] (i : Fin n) :
    (i.1 : ZMod n) - ((cyclicPred i).1 : ZMod n) = 1 := by rw [coe_val_cyclicPred]; ring

/-- In `ZMod n`, `k`-fold iteration of `cyclicPred` subtracts `k` from the residue class of `i`. -/
theorem coe_val_cyclicPred_iterate {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((cyclicPred (n := n))^[k] i).1 : ZMod n) = (i.1 : ZMod n) - (k : ZMod n) := by
  induction k with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply', coe_val_cyclicPred, ih, Nat.cast_add, Nat.cast_one]; ring

/-- When `2 ≤ n`, `cyclicPred` has no fixed points. -/
theorem cyclicPred_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : cyclicPred i ≠ i := by
  intro h; by_cases hi : i = firstIdx n
  · subst hi; exact (firstIdx_ne_lastIdx hn).symm (by simpa using h)
  · have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    have hv := congrArg Fin.val h; rw [val_cyclicPred_of_ne_firstIdx hi] at hv; omega

/-- Iterating `cyclicPred` `n` times returns every index in `Fin n` to itself. -/
@[simp] theorem cyclicPred_iterate_n {n : ℕ} [NeZero n] (i : Fin n) :
    (cyclicPred (n := n))^[n] i = i := by
  ext; have hz : (((cyclicPred (n := n))^[n] i).1 : ZMod n) = (i.1 : ZMod n) := by
    rw [coe_val_cyclicPred_iterate, ZMod.natCast_self, sub_zero]
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (_ : Fin n).2, Nat.mod_eq_of_lt i.2] using
    congrArg ZMod.val hz

/-- On `0, 1, …, n - 1`, iterating `cyclicPred` from `i : Fin n` is injective. -/
theorem cyclicPred_iterate_inj_of_lt {n : ℕ} [NeZero n] (i : Fin n) {a b : ℕ} (ha : a < n)
    (hb : b < n) (hab : (cyclicPred (n := n))^[a] i = (cyclicPred (n := n))^[b] i) : a = b := by
  have hz : (((cyclicPred (n := n))^[a] i).1 : ZMod n) =
      (((cyclicPred (n := n))^[b] i).1 : ZMod n) := by rw [hab]
  rw [coe_val_cyclicPred_iterate, coe_val_cyclicPred_iterate] at hz
  have hab_zmod : (a : ZMod n) = (b : ZMod n) :=
    neg_injective (add_left_cancel (a := (i.1 : ZMod n)) (by simpa [sub_eq_add_neg] using hz))
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
    congrArg ZMod.val hab_zmod

/-! ### Multiples of `ℓ`, GM-pivot, GM-move, and GM-sequence -/

/-- Predicate asserting that `x : Fin n → ℤ` has at least one entry divisible by `ℓ`. -/
def HasMultipleOf {n : ℕ} (ℓ : ℕ) (x : Fin n → ℤ) : Prop := ∃ i : Fin n, (ℓ : ℤ) ∣ x i

/-- Definitional unfolding of `HasMultipleOf`. -/
theorem hasMultipleOf_def {n : ℕ} (ℓ : ℕ) (x : Fin n → ℤ) :
    HasMultipleOf ℓ x = (∃ i : Fin n, (ℓ : ℤ) ∣ x i) := rfl

/-- Characterization of `HasMultipleOf ℓ x` by existence of `i` with `(ℓ : ℤ) ∣ x i`. -/
@[simp, grind =] theorem hasMultipleOf_iff {n : ℕ} (ℓ : ℕ) (x : Fin n → ℤ) :
    HasMultipleOf ℓ x ↔ ∃ i : Fin n, (ℓ : ℤ) ∣ x i := Iff.rfl

/-- Decidability of `HasMultipleOf ℓ x` on finite integer vectors. -/
instance instDecidableHasMultipleOf {n : ℕ} (ℓ : ℕ) (x : Fin n → ℤ) :
    Decidable (HasMultipleOf ℓ x) :=
  decidable_of_iff (∃ i : Fin n, (ℓ : ℤ) ∣ x i) (hasMultipleOf_iff ℓ x).symm

/-- The GM-pivot of `x : Fin n → ℤ` with parameter `ℓ`: the rightmost index attaining the minimal
multiple of `ℓ` in `x` if one exists, and otherwise the rightmost index attaining `max_i x_i`. -/
def gmPivot {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : Fin n :=
  if h : ∃ i : Fin n, (ℓ : ℤ) ∣ x i then
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (ℓ : ℤ) ∣ x i)
    have hS : S.Nonempty := by
      rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let m : ℤ := (S.image x).min' (hS.image x)
    have hSm : (S.filter (fun i ↦ x i = m)).Nonempty := by
      rcases Finset.mem_image.mp (Finset.min'_mem (S.image x) (hS.image x)) with ⟨i, hiS, hix⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hix⟩⟩
    (S.filter (fun i ↦ x i = m)).max' hSm
  else
    have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨firstIdx n, Finset.mem_univ _⟩
    let M : ℤ := (Finset.univ.image x).max' (hU.image x)
    have hUM : (Finset.univ.filter (fun i : Fin n ↦ x i = M)).Nonempty := by
      rcases Finset.mem_image.mp (Finset.max'_mem _ (hU.image x)) with ⟨i, _, hix⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix⟩⟩
    (Finset.univ.filter (fun i : Fin n ↦ x i = M)).max' hUM

/-- The pivotal entry `x (gmPivot ℓ x)` selected by the GM-rule. -/
def gmPivotalEntry {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : ℤ := x (gmPivot ℓ x)

/-- Definitional unfolding of `gmPivotalEntry`. -/
theorem gmPivotalEntry_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    gmPivotalEntry ℓ x = x (gmPivot ℓ x) := rfl

/-- Evaluation of `gmPivotalEntry` at the GM-pivot. -/
@[simp, grind =] theorem gmPivotalEntry_apply {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    gmPivotalEntry ℓ x = x (gmPivot ℓ x) := rfl

private theorem gmPivot_spec_of_hasMultipleOf {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h : HasMultipleOf ℓ x) :
    (ℓ : ℤ) ∣ x (gmPivot ℓ x) ∧ (∀ j : Fin n, (ℓ : ℤ) ∣ x j → x (gmPivot ℓ x) ≤ x j) ∧
    (∀ j : Fin n, (ℓ : ℤ) ∣ x j → x j = x (gmPivot ℓ x) → j ≤ gmPivot ℓ x) := by
  have hex : ∃ i : Fin n, (ℓ : ℤ) ∣ x i := h
  unfold gmPivot; simp only [hex, ↓reduceDIte]
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (ℓ : ℤ) ∣ x i)
  have hS : S.Nonempty := by
    rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  set m : ℤ := (S.image x).min' (hS.image x)
  have hSm : (S.filter (fun i ↦ x i = m)).Nonempty := by
    rcases Finset.mem_image.mp (Finset.min'_mem (S.image x) (hS.image x)) with ⟨i, hiS, hix⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hix⟩⟩
  set p : Fin n := (S.filter (fun i ↦ x i = m)).max' hSm
  have hp_mem : p ∈ S.filter (fun i ↦ x i = m) := Finset.max'_mem _ hSm
  have hp_val : x p = m := (Finset.mem_filter.mp hp_mem).2
  refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp_mem).1).2,
    fun j hj ↦ hp_val ▸ Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩),
    fun j hj heq ↦ Finset.le_max' _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, heq.trans hp_val⟩)⟩

/-- When `x` has a multiple of `ℓ`, the pivotal entry `x (gmPivot ℓ x)` is divisible by `ℓ`. -/
theorem gmPivot_dvd {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} (h : HasMultipleOf ℓ x) :
    (ℓ : ℤ) ∣ x (gmPivot ℓ x) := (gmPivot_spec_of_hasMultipleOf h).1

/-- The pivotal entry `x (gmPivot ℓ x)` is at most every entry of `x` divisible by `ℓ`. -/
theorem gmPivot_le_of_dvd {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {j : Fin n}
    (hj : (ℓ : ℤ) ∣ x j) : x (gmPivot ℓ x) ≤ x j :=
  (gmPivot_spec_of_hasMultipleOf ⟨j, hj⟩).2.1 j hj

/-- Any index `j` with `(ℓ : ℤ) ∣ x j` and `x j = x (gmPivot ℓ x)` satisfies `j ≤ gmPivot ℓ x`. -/
theorem le_gmPivot_of_dvd_of_eq {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {j : Fin n}
    (hj : (ℓ : ℤ) ∣ x j) (heq : x j = x (gmPivot ℓ x)) : j ≤ gmPivot ℓ x :=
  (gmPivot_spec_of_hasMultipleOf ⟨j, hj⟩).2.2 j hj heq

/-- Any multiple of `ℓ` strictly to the right of `gmPivot ℓ x` exceeds `x (gmPivot ℓ x)`. -/
theorem lt_of_dvd_of_gmPivot_lt {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {j : Fin n}
    (hj : (ℓ : ℤ) ∣ x j) (hlt : gmPivot ℓ x < j) : x (gmPivot ℓ x) < x j :=
  lt_of_le_of_ne (gmPivot_le_of_dvd hj) fun heq ↦
    not_le_of_gt hlt (le_gmPivot_of_dvd_of_eq hj heq.symm)

/-- When `x` is monotone and has a multiple of `ℓ`, every coordinate strictly to the right of
`gmPivot ℓ x` is strictly larger than `x (gmPivot ℓ x)`. -/
theorem lt_of_gmPivot_lt {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {j : Fin n}
    (h : HasMultipleOf ℓ x) (hmono : Monotone x) (hlt : gmPivot ℓ x < j) :
    x (gmPivot ℓ x) < x j :=
  lt_of_le_of_ne (hmono hlt.le) fun heq ↦
    not_le_of_gt hlt (le_gmPivot_of_dvd_of_eq (heq ▸ gmPivot_dvd h) heq.symm)

/-- Sufficient conditions identifying `gmPivot ℓ x` as the rightmost minimal multiple of `ℓ`. -/
theorem gmPivot_eq_of_isPivot {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {p : Fin n}
    (hp_dvd : (ℓ : ℤ) ∣ x p) (hp_min : ∀ j : Fin n, (ℓ : ℤ) ∣ x j → x p ≤ x j)
    (hp_max : ∀ j : Fin n, (ℓ : ℤ) ∣ x j → x j = x p → j ≤ p) : gmPivot ℓ x = p := by
  have hq_dvd : (ℓ : ℤ) ∣ x (gmPivot ℓ x) := gmPivot_dvd ⟨p, hp_dvd⟩
  have heq : x p = x (gmPivot ℓ x) :=
    le_antisymm (hp_min (gmPivot ℓ x) hq_dvd) (gmPivot_le_of_dvd hp_dvd)
  exact le_antisymm (hp_max (gmPivot ℓ x) hq_dvd heq.symm) (le_gmPivot_of_dvd_of_eq hp_dvd heq)

/-- Complete characterization of `gmPivot ℓ x` when `HasMultipleOf ℓ x` holds. -/
theorem gmPivot_eq_iff {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {p : Fin n}
    (h : HasMultipleOf ℓ x) :
    gmPivot ℓ x = p ↔ (ℓ : ℤ) ∣ x p ∧ (∀ j : Fin n, (ℓ : ℤ) ∣ x j → x p ≤ x j) ∧
      (∀ j : Fin n, (ℓ : ℤ) ∣ x j → x j = x p → j ≤ p) :=
  ⟨by rintro rfl; exact gmPivot_spec_of_hasMultipleOf h,
   fun ⟨hp_dvd, hp_min, hp_max⟩ ↦ gmPivot_eq_of_isPivot hp_dvd hp_min hp_max⟩

/-- Complete characterization of `gmPivot ℓ x` for monotone vectors with a multiple of `ℓ`. -/
theorem gmPivot_eq_iff_of_monotone {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {p : Fin n}
    (h : HasMultipleOf ℓ x) (hmono : Monotone x) :
    gmPivot ℓ x = p ↔ (ℓ : ℤ) ∣ x p ∧ (∀ j : Fin n, (ℓ : ℤ) ∣ x j → x p ≤ x j) ∧
      (∀ j : Fin n, p < j → x p < x j) := by
  rw [gmPivot_eq_iff h]
  refine ⟨fun ⟨hp_dvd, hp_min, hp_max⟩ ↦ ⟨hp_dvd, hp_min, fun j hj ↦ ?_⟩,
    fun ⟨hp_dvd, hp_min, hp_lt⟩ ↦ ⟨hp_dvd, hp_min, fun j _ heq ↦ ?_⟩⟩
  · exact lt_of_le_of_ne (hmono hj.le) fun heq ↦
      not_le_of_gt hj (hp_max j (heq ▸ hp_dvd) heq.symm)
  · by_contra hj; exact (hp_lt j (lt_of_not_ge hj)).ne heq.symm

private theorem gmPivot_spec_of_not_hasMultipleOf {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h : ¬ HasMultipleOf ℓ x) : (∀ j : Fin n, x j ≤ x (gmPivot ℓ x)) ∧
    (∀ j : Fin n, x j = x (gmPivot ℓ x) → j ≤ gmPivot ℓ x) := by
  have hex : ¬ ∃ i : Fin n, (ℓ : ℤ) ∣ x i := h
  unfold gmPivot; simp only [hex, ↓reduceDIte]
  have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨firstIdx n, Finset.mem_univ _⟩
  set M : ℤ := (Finset.univ.image x).max' (hU.image x)
  have hUM : (Finset.univ.filter (fun i : Fin n ↦ x i = M)).Nonempty := by
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hU.image x)) with ⟨i, _, hix⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix⟩⟩
  set p : Fin n := (Finset.univ.filter (fun i : Fin n ↦ x i = M)).max' hUM
  have hp_val : x p = M :=
    (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter (fun i ↦ x i = M)) hUM)).2
  exact ⟨fun j ↦ hp_val ▸ Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩),
    fun j heq ↦ Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hp_val⟩)⟩

/-- When `¬ HasMultipleOf ℓ x`, `x (gmPivot ℓ x)` bounds all entries of `x` from above. -/
theorem le_gmPivot_of_not_hasMultipleOf {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h : ¬ HasMultipleOf ℓ x) (j : Fin n) : x j ≤ x (gmPivot ℓ x) :=
  (gmPivot_spec_of_not_hasMultipleOf h).1 j

/-- When `¬ HasMultipleOf ℓ x`, any index attaining `x (gmPivot ℓ x)` is at most `gmPivot ℓ x`. -/
theorem le_gmPivot_of_not_hasMultipleOf_of_eq {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    {j : Fin n} (h : ¬ HasMultipleOf ℓ x) (heq : x j = x (gmPivot ℓ x)) : j ≤ gmPivot ℓ x :=
  (gmPivot_spec_of_not_hasMultipleOf h).2 j heq

/-- When `x` is monotone and has no entry divisible by `ℓ`, its GM-pivot is `lastIdx n`. -/
theorem gmPivot_of_not_hasMultipleOf_of_monotone {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h : ¬ HasMultipleOf ℓ x) (hmono : Monotone x) : gmPivot ℓ x = lastIdx n :=
  eq_lastIdx_of_le (le_gmPivot_of_not_hasMultipleOf_of_eq h
    (le_antisymm (le_gmPivot_of_not_hasMultipleOf h (lastIdx n))
      (hmono (le_lastIdx (gmPivot ℓ x)))))

/-- When `x` is monotone and has no entry divisible by `ℓ`, `gmPivot ℓ x < j` is impossible. -/
theorem lt_of_gmPivot_lt_of_not_hasMultipleOf {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    {j : Fin n} (h : ¬ HasMultipleOf ℓ x) (hmono : Monotone x) (hlt : gmPivot ℓ x < j) :
    False := by
  rw [gmPivot_of_not_hasMultipleOf_of_monotone h hmono] at hlt
  exact not_le_of_gt hlt (le_lastIdx j)

/-- One GM-move with parameter `ℓ`: keep `x (gmPivot ℓ x)` and reduce all other entries by `1`. -/
def gmMove {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ if i = gmPivot ℓ x then x i else x i - 1

/-- Definitional unfolding of `gmMove`. -/
theorem gmMove_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    gmMove ℓ x = fun i ↦ if i = gmPivot ℓ x then x i else x i - 1 := rfl

/-- Coordinatewise evaluation of `gmMove ℓ x`. -/
@[simp, grind =] theorem gmMove_apply {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    gmMove ℓ x i = if i = gmPivot ℓ x then x i else x i - 1 := rfl

/-- `gmMove ℓ x` leaves the pivotal coordinate `gmPivot ℓ x` unchanged. -/
theorem gmMove_gmPivot {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    gmMove ℓ x (gmPivot ℓ x) = x (gmPivot ℓ x) := by simp

/-- `gmMove ℓ x` decreases every non-pivotal coordinate by `1`. -/
theorem gmMove_of_ne {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) {i : Fin n}
    (hi : i ≠ gmPivot ℓ x) : gmMove ℓ x i = x i - 1 := by simp [hi]

/-- Every coordinate decreases by at most `1` under `gmMove ℓ`. -/
theorem sub_one_le_gmMove {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    x i - 1 ≤ gmMove ℓ x i := by rw [gmMove_apply]; split_ifs <;> linarith

/-- No coordinate increases under `gmMove ℓ`. -/
theorem gmMove_le {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    gmMove ℓ x i ≤ x i := by rw [gmMove_apply]; split_ifs <;> linarith

/-- One GM-move decreases the sum of all coordinates by `n - 1`. -/
theorem sum_gmMove {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    ∑ i : Fin n, gmMove ℓ x i = (∑ i : Fin n, x i) - ((n : ℤ) - 1) := by
  have hn : 1 ≤ n := NeZero.pos n
  let p := gmPivot ℓ x
  have hsplit := (Finset.add_sum_erase Finset.univ (gmMove ℓ x) (Finset.mem_univ p)).symm
  have hsplit_x := (Finset.add_sum_erase Finset.univ x (Finset.mem_univ p)).symm
  have herase : ∑ i ∈ Finset.univ.erase p, gmMove ℓ x i =
      (∑ i ∈ Finset.univ.erase p, x i) - ((n : ℤ) - 1) := by
    rw [Finset.sum_congr rfl fun i hi ↦ gmMove_of_ne ℓ x (Finset.ne_of_mem_erase hi),
      Finset.sum_sub_distrib]
    simp [p, Finset.card_erase_of_mem (Finset.mem_univ (gmPivot ℓ x)), Nat.cast_sub hn]
  rw [hsplit, herase, hsplit_x]; simp [p]; ring

/-- The infinite GM-sequence `j ↦ (gmMove ℓ)^[j] x` starting at `x`. -/
def gmSeq {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (j : ℕ) : Fin n → ℤ := (gmMove ℓ)^[j] x

/-- Definitional unfolding of `gmSeq`. -/
theorem gmSeq_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (j : ℕ) :
    gmSeq ℓ x j = (gmMove ℓ)^[j] x := rfl

/-- At step `0`, `gmSeq ℓ x 0` is the initial vector `x`. -/
@[simp, grind =] theorem gmSeq_zero {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    gmSeq ℓ x 0 = x := rfl

/-- Step `(j + 1)` of `gmSeq` is obtained by applying `gmMove ℓ` to step `j`. -/
@[grind =] theorem gmSeq_succ {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (j : ℕ) :
    gmSeq ℓ x (j + 1) = gmMove ℓ (gmSeq ℓ x j) := Function.iterate_succ_apply' (gmMove ℓ) j x

/-- Step `(j + 1)` of `gmSeq` starting at `x` equals step `j` starting at `gmMove ℓ x`. -/
theorem gmSeq_succ_left {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (j : ℕ) :
    gmSeq ℓ x (j + 1) = gmSeq ℓ (gmMove ℓ x) j := Function.iterate_succ_apply (gmMove ℓ) j x

/-- At step `1`, `gmSeq ℓ x 1` equals `gmMove ℓ x`. -/
@[simp] theorem gmSeq_one {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    gmSeq ℓ x 1 = gmMove ℓ x := rfl

/-- Semigroup addition law for `gmSeq`: `(a + b)` steps from `x` equal `b` steps from
`gmSeq ℓ x a`. -/
theorem gmSeq_add {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (a b : ℕ) :
    gmSeq ℓ x (a + b) = gmSeq ℓ (gmSeq ℓ x a) b := by
  rw [gmSeq_def, gmSeq_def, gmSeq_def, Nat.add_comm, Function.iterate_add_apply]

/-- After `k` GM-moves, coordinate `i` equals `x i` minus the number of non-pivot steps `t < k`. -/
theorem gmSeq_apply_eq_sub_card {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (k : ℕ) (i : Fin n) :
    gmSeq ℓ x k i =
      x i - ((Finset.range k).filter (fun t ↦ gmPivot ℓ (gmSeq ℓ x t) ≠ i)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gmSeq_succ, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · rw [gmMove_of_ne ℓ _ hp.symm, ih, Finset.card_insert_of_notMem (by simp)]; push_cast; ring
    · push Not at hp; rw [← hp, gmMove_gmPivot, hp, ih]

/-- In `k` GM-moves, every coordinate decreases by at most `k`. -/
theorem sub_le_gmSeq {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (k : ℕ) (i : Fin n) :
    x i - (k : ℤ) ≤ gmSeq ℓ x k i := by
  rw [gmSeq_apply_eq_sub_card]
  have hcard : ((Finset.range k).filter (fun t ↦ gmPivot ℓ (gmSeq ℓ x t) ≠ i)).card ≤ k :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
  linarith [show (((Finset.range k).filter (fun t ↦ gmPivot ℓ (gmSeq ℓ x t) ≠ i)).card : ℤ) ≤ k
    from by exact_mod_cast hcard]

/-- In `k` GM-moves, no coordinate increases above its initial value. -/
theorem gmSeq_le {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (k : ℕ) (i : Fin n) :
    gmSeq ℓ x k i ≤ x i := by
  rw [gmSeq_apply_eq_sub_card]
  linarith [Int.natCast_nonneg
    ((Finset.range k).filter (fun t ↦ gmPivot ℓ (gmSeq ℓ x t) ≠ i)).card]

/-- If `i` is never the pivot during the first `k` steps, then `gmSeq ℓ x k i = x i - k`. -/
theorem gmSeq_of_forall_ne_gmPivot {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (k : ℕ)
    (i : Fin n) (h : ∀ t < k, gmPivot ℓ (gmSeq ℓ x t) ≠ i) :
    gmSeq ℓ x k i = x i - (k : ℤ) := by
  rw [gmSeq_apply_eq_sub_card,
    Finset.filter_true_of_mem fun t ht ↦ h t (Finset.mem_range.mp ht), Finset.card_range]

/-! ### Fundamental invariants and fallback behavior -/

/-- `gmMove ℓ` preserves monotonicity of all vectors `x : Fin n → ℤ`. -/
theorem monotone_gmMove {n : ℕ} [NeZero n] (ℓ : ℕ) {x : Fin n → ℤ} (hmono : Monotone x) :
    Monotone (gmMove ℓ x) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rw [gmMove_apply, gmMove_apply]; split_ifs with hi hj hj
    · exact (hlt.ne (hi.trans hj.symm)).elim
    · subst hi; by_cases hmult : HasMultipleOf ℓ x
      · linarith [lt_of_gmPivot_lt hmult hmono hlt]
      · exact (lt_of_gmPivot_lt_of_not_hasMultipleOf hmult hmono hlt).elim
    · linarith [hmono hij]
    · linarith [hmono hij]

/-- Every term of `gmSeq ℓ x` is monotone whenever `x` is monotone. -/
theorem monotone_gmSeq {n : ℕ} [NeZero n] (ℓ : ℕ) {x : Fin n → ℤ} (hmono : Monotone x) (j : ℕ) :
    Monotone (gmSeq ℓ x j) := by
  induction j with | zero => exact hmono | succ j ih => rw [gmSeq_succ]; exact monotone_gmMove ℓ ih

/-- `gmMove ℓ` preserves the existence of an entry divisible by `ℓ`. -/
theorem hasMultipleOf_gmMove {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} (h : HasMultipleOf ℓ x) :
    HasMultipleOf ℓ (gmMove ℓ x) := ⟨gmPivot ℓ x, by simpa [gmMove_gmPivot] using gmPivot_dvd h⟩

/-- Every term of `gmSeq ℓ x` has an entry divisible by `ℓ` whenever `x` does. -/
theorem hasMultipleOf_gmSeq {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h : HasMultipleOf ℓ x) (j : ℕ) : HasMultipleOf ℓ (gmSeq ℓ x j) := by
  induction j with | zero => exact h | succ j ih => rw [gmSeq_succ]; exact hasMultipleOf_gmMove ih

/-- No GM-move from a state with a multiple of `ℓ` can enter a state lacking one. -/
theorem not_gmMove_eq_of_hasMultipleOf {n : ℕ} [NeZero n] {ℓ : ℕ} {y x : Fin n → ℤ}
    (hy : HasMultipleOf ℓ y) (hx : ¬ HasMultipleOf ℓ x) : gmMove ℓ y ≠ x :=
  fun heq ↦ hx (heq ▸ hasMultipleOf_gmMove hy)

private theorem exists_le_pred_dvd_sub_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : ℤ) {f : ℕ → ℤ}
    (hf : ∀ k ≤ ℓ - 1, f k = a - (k : ℤ)) : ∃ k ≤ ℓ - 1, (ℓ : ℤ) ∣ f k := by
  have hℓ_pos : (0 : ℤ) < ℓ := by omega
  let k : ℕ := (a % (ℓ : ℤ)).toNat
  have hk_cast : (k : ℤ) = a % (ℓ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hℓ_pos.ne')
  have hk_le : k ≤ ℓ - 1 := by have := Int.emod_lt_of_pos a hℓ_pos; omega
  exact ⟨k, hk_le, (hf k hk_le).trans (by rw [hk_cast]) ▸
    ⟨a / (ℓ : ℤ), by linarith [Int.mul_ediv_add_emod a (ℓ : ℤ)]⟩⟩

/-- When `2 ≤ n` and `1 ≤ ℓ`, starting from any monotone vector `x : Fin n → ℤ`, `gmSeq ℓ x`
reaches a vector with a multiple of `ℓ` in at most `ℓ - 1` moves. -/
theorem exists_le_pred_hasMultipleOf_gmSeq {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hmono : Monotone x) :
    ∃ k ≤ ℓ - 1, HasMultipleOf ℓ (gmSeq ℓ x k) := by
  by_contra hnone; push Not at hnone
  have hfirst : ∀ k ≤ ℓ - 1, gmSeq ℓ x k (firstIdx n) = x (firstIdx n) - (k : ℤ) := fun k hk ↦
    gmSeq_of_forall_ne_gmPivot ℓ x k (firstIdx n) fun t ht ↦ by
      rw [gmPivot_of_not_hasMultipleOf_of_monotone (hnone t (by omega)) (monotone_gmSeq ℓ hmono t)]
      exact (firstIdx_ne_lastIdx hn).symm
  rcases exists_le_pred_dvd_sub_step hℓ (x (firstIdx n)) hfirst with ⟨k, hk_le, hdvd⟩
  exact hnone k hk_le ⟨firstIdx n, hdvd⟩

/-- Alternative fallback variant: apply `gmMove ℓ x` when `HasMultipleOf ℓ x` holds, and reduce
every entry of `x` by `1` otherwise. -/
def gmMoveReduceAll {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) : Fin n → ℤ :=
  if HasMultipleOf ℓ x then gmMove ℓ x else fun i ↦ x i - 1

/-- Definitional unfolding of `gmMoveReduceAll`. -/
theorem gmMoveReduceAll_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    gmMoveReduceAll ℓ x = if HasMultipleOf ℓ x then gmMove ℓ x else fun i ↦ x i - 1 := rfl

/-- On vectors having a multiple of `ℓ`, `gmMoveReduceAll ℓ` agrees with `gmMove ℓ`. -/
theorem gmMoveReduceAll_of_hasMultipleOf {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h : HasMultipleOf ℓ x) : gmMoveReduceAll ℓ x = gmMove ℓ x := by
  rw [gmMoveReduceAll_def]; split_ifs; rfl

/-- `gmMoveReduceAll ℓ` preserves monotonicity of all vectors `x : Fin n → ℤ`. -/
theorem monotone_gmMoveReduceAll {n : ℕ} [NeZero n] (ℓ : ℕ) {x : Fin n → ℤ} (hmono : Monotone x) :
    Monotone (gmMoveReduceAll ℓ x) := by
  rw [gmMoveReduceAll_def]; split_ifs
  · exact monotone_gmMove ℓ hmono
  · intro i j hij; linarith [hmono hij]

/-- `gmMoveReduceAll ℓ` preserves the existence of an entry divisible by `ℓ`. -/
theorem hasMultipleOf_gmMoveReduceAll {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h : HasMultipleOf ℓ x) : HasMultipleOf ℓ (gmMoveReduceAll ℓ x) := by
  rw [gmMoveReduceAll_of_hasMultipleOf h]; exact hasMultipleOf_gmMove h

/-- No `gmMoveReduceAll ℓ` step from a vector with a multiple of `ℓ` can enter one lacking one. -/
theorem not_gmMoveReduceAll_eq_of_hasMultipleOf {n : ℕ} [NeZero n] {ℓ : ℕ} {y x : Fin n → ℤ}
    (hy : HasMultipleOf ℓ y) (hx : ¬ HasMultipleOf ℓ x) : gmMoveReduceAll ℓ y ≠ x :=
  fun heq ↦ hx (heq ▸ hasMultipleOf_gmMoveReduceAll hy)

/-- For all `n ≥ 1` and `1 ≤ ℓ`, iterating `gmMoveReduceAll ℓ` from any `x : Fin n → ℤ` reaches a
vector with a multiple of `ℓ` in at most `ℓ - 1` steps. -/
theorem exists_le_pred_hasMultipleOf_gmMoveReduceAll {n : ℕ} [NeZero n] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (x : Fin n → ℤ) : ∃ k ≤ ℓ - 1, HasMultipleOf ℓ ((gmMoveReduceAll ℓ)^[k] x) := by
  by_contra hnone; push Not at hnone
  have hfirst : ∀ k ≤ ℓ - 1,
      ((gmMoveReduceAll ℓ)^[k] x) (firstIdx n) = x (firstIdx n) - (k : ℤ) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ ℓ - 1 := by omega
      have hnot : ¬ HasMultipleOf ℓ ((gmMoveReduceAll ℓ)^[k] x) := hnone k hk'
      rw [Function.iterate_succ_apply', gmMoveReduceAll_def]
      split_ifs; simp only [ih hk']; push_cast; ring
  rcases exists_le_pred_dvd_sub_step hℓ (x (firstIdx n)) hfirst with ⟨k, hk_le, hdvd⟩
  exact hnone k hk_le ⟨firstIdx n, hdvd⟩

/-- Forward irreturnability under `gmSeq`: when `2 ≤ n`, every positive iterate `gmSeq ℓ x k`
(`1 ≤ k`) is strictly distinct from `x`. -/
theorem gmSeq_ne_self_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (ℓ : ℕ) (x : Fin n → ℤ)
    {k : ℕ} (hk : 1 ≤ k) : gmSeq ℓ x k ≠ x := by
  let i : Fin n := if gmPivot ℓ x = firstIdx n then lastIdx n else firstIdx n
  have hi : i ≠ gmPivot ℓ x := by
    dsimp only [i]; split_ifs with hp
    · exact hp ▸ (firstIdx_ne_lastIdx hn).symm
    · exact Ne.symm hp
  intro heq
  have h1 : gmSeq ℓ x k i ≤ gmMove ℓ x i := by
    rw [(by omega : k = 1 + (k - 1)), gmSeq_add, gmSeq_one]
    exact gmSeq_le ℓ (gmMove ℓ x) (k - 1) i
  have h2 : gmMove ℓ x i = x i - 1 := gmMove_of_ne ℓ x hi
  have h3 : gmSeq ℓ x k i = x i := congrFun heq i
  linarith

private theorem iterate_gmMoveReduceAll_le {n : ℕ} [NeZero n] (ℓ : ℕ) (y : Fin n → ℤ)
    (m : ℕ) (i : Fin n) : ((gmMoveReduceAll ℓ)^[m] y) i ≤ y i := by
  induction m generalizing y with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (gmMoveReduceAll ℓ y)).trans ?_
    rw [gmMoveReduceAll_def]; split_ifs
    · exact gmSeq_le ℓ y 1 i
    · linarith

/-- Forward irreturnability under `gmMoveReduceAll`: for all `n ≥ 1`, any vector `x` without a
multiple of `ℓ` satisfies `(gmMoveReduceAll ℓ)^[k] x ≠ x` for every `1 ≤ k`. -/
theorem iterate_gmMoveReduceAll_ne_self {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hx : ¬ HasMultipleOf ℓ x) {k : ℕ} (hk : 1 ≤ k) :
    (gmMoveReduceAll ℓ)^[k] x ≠ x := by
  intro heq
  have hle : ((gmMoveReduceAll ℓ)^[k] x) (firstIdx n) ≤ gmMoveReduceAll ℓ x (firstIdx n) := by
    rw [(by omega : k = (k - 1) + 1), Function.iterate_succ_apply]
    exact iterate_gmMoveReduceAll_le ℓ (gmMoveReduceAll ℓ x) (k - 1) (firstIdx n)
  have hstep : gmMoveReduceAll ℓ x (firstIdx n) = x (firstIdx n) - 1 := by
    rw [gmMoveReduceAll_def, ite_eq_right hx]
  have h3 : ((gmMoveReduceAll ℓ)^[k] x) (firstIdx n) = x (firstIdx n) := congrFun heq (firstIdx n)
  linarith

/-- At `ℓ = 2` and `2 ≤ n`, no `gmMove 2` from *any* vector `y : Fin n → ℤ` (whether or not `y`
contains an even entry) can enter a vector `x` with no even entry. -/
theorem not_gmMove_two_eq_of_not_hasMultipleOf {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (y : Fin n → ℤ) {x : Fin n → ℤ} (hx : ¬ HasMultipleOf 2 x) : gmMove 2 y ≠ x := by
  by_cases hy : HasMultipleOf 2 y
  · exact not_gmMove_eq_of_hasMultipleOf hy hx
  · let i : Fin n := if gmPivot 2 y = firstIdx n then lastIdx n else firstIdx n
    have hi : i ≠ gmPivot 2 y := by
      dsimp only [i]; split_ifs with hp
      · exact hp ▸ (firstIdx_ne_lastIdx hn).symm
      · exact Ne.symm hp
    have hnot_i : ¬ ((2 : ℤ) ∣ y i) := fun hd ↦ hy ⟨i, hd⟩
    have hdvd_i : (2 : ℤ) ∣ gmMove 2 y i := by rw [gmMove_of_ne 2 y hi]; omega
    exact fun heq ↦ hx ⟨i, heq ▸ hdvd_i⟩

/-- At `ℓ = 2` and `1 ≤ n`, no `gmMoveReduceAll 2` step from *any* vector `y : Fin n → ℤ` can enter
a vector `x` with no even entry. -/
theorem not_gmMoveReduceAll_two_eq_of_not_hasMultipleOf {n : ℕ} [NeZero n]
    (y : Fin n → ℤ) {x : Fin n → ℤ} (hx : ¬ HasMultipleOf 2 x) : gmMoveReduceAll 2 y ≠ x := by
  by_cases hy : HasMultipleOf 2 y
  · exact not_gmMoveReduceAll_eq_of_hasMultipleOf hy hx
  · have hnot0 : ¬ ((2 : ℤ) ∣ y (firstIdx n)) := fun hd ↦ hy ⟨firstIdx n, hd⟩
    have hdvd0 : (2 : ℤ) ∣ gmMoveReduceAll 2 y (firstIdx n) := by
      rw [gmMoveReduceAll_def, ite_eq_right hy]; omega
    exact fun heq ↦ hx ⟨firstIdx n, heq ▸ hdvd0⟩

/-- Boundary counterexample at `n = 1, ℓ = 2`: `![1] : Fin 1 → ℤ` is monotone and lacks a multiple
of `2`, yet under the keep-`x_n` fallback `gmSeq 2 ![1] k = ![1]` for every `k : ℕ`, so `2 ≤ n` is
essential for irreturnability and reaching a multiple of `ℓ` under `gmMove`. -/
theorem remark1_keep_last_n_eq_one_counterexample :
    Monotone (![1] : Fin 1 → ℤ) ∧ ¬ HasMultipleOf 2 (![1] : Fin 1 → ℤ) ∧
    (∀ k : ℕ, gmSeq 2 (![1] : Fin 1 → ℤ) k = ![1]) ∧
    (∀ k : ℕ, ¬ HasMultipleOf 2 (gmSeq 2 (![1] : Fin 1 → ℤ) k)) := by
  have hnot : ¬ HasMultipleOf 2 (![1] : Fin 1 → ℤ) := by
    rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide)
  have hseq : ∀ k : ℕ, gmSeq 2 (![1] : Fin 1 → ℤ) k = ![1] := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [gmSeq_succ, ih]; ext i
      rw [gmMove_apply, Subsingleton.elim i (gmPivot 2 ![1]), ite_eq_left rfl]
  exact ⟨fun i j _ ↦ by fin_cases i; fin_cases j; rfl, hnot, hseq,
    fun k ↦ by rw [hseq k]; exact hnot⟩

/-- Boundary counterexample at `n = 2, ℓ = 3`: `![1, 4] : Fin 2 → ℤ` is monotone and lacks a
multiple of `3`, yet the monotone multiple-free predecessors `![2, 4]` and `![2, 5]` satisfy
`gmMove 3 ![2, 4] = ![1, 4]` and `gmMoveReduceAll 3 ![2, 5] = ![1, 4]` (showing `HasMultipleOf ℓ y`
is essential in `not_gmMove_eq_of_hasMultipleOf` when `ℓ ≥ 3`). -/
theorem remark1_predecessor_ell_three_counterexample :
    let x : Fin 2 → ℤ := ![1, 4]
    let y₁ : Fin 2 → ℤ := ![2, 4]
    let y₂ : Fin 2 → ℤ := ![2, 5]
    Monotone x ∧ ¬ HasMultipleOf 3 x ∧
    Monotone y₁ ∧ ¬ HasMultipleOf 3 y₁ ∧ gmMove 3 y₁ = x ∧
    Monotone y₂ ∧ ¬ HasMultipleOf 3 y₂ ∧ gmMoveReduceAll 3 y₂ = x := by
  dsimp only
  let x : Fin 2 → ℤ := ![1, 4]
  let y₁ : Fin 2 → ℤ := ![2, 4]
  let y₂ : Fin 2 → ℤ := ![2, 5]
  have hmx : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hmy₁ : Monotone y₁ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [y₁] at hij ⊢
  have hmy₂ : Monotone y₂ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [y₂] at hij ⊢
  have hnx : ¬ HasMultipleOf 3 x := by rintro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide)
  have hny₁ : ¬ HasMultipleOf 3 y₁ := by rintro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide)
  have hny₂ : ¬ HasMultipleOf 3 y₂ := by rintro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide)
  have hp₁ : gmPivot 3 y₁ = 1 := gmPivot_of_not_hasMultipleOf_of_monotone hny₁ hmy₁
  have hm₁ : gmMove 3 y₁ = x := by ext i; rw [gmMove_apply, hp₁]; fin_cases i <;> decide
  have hm₂ : gmMoveReduceAll 3 y₂ = x := by
    ext i; rw [gmMoveReduceAll_def, ite_eq_right hny₂]; fin_cases i <;> decide
  exact ⟨hmx, hnx, hmy₁, hny₁, hm₁, hmy₂, hny₂, hm₂⟩

/-! ### One-step range change formulas and the Range `ℓ` Lemma -/

/-- When `2 ≤ n` and the GM-pivot is `firstIdx n`, one GM-move decreases `vecRange` by `1`. -/
theorem vecRange_gmMove_of_gmPivot_eq_firstIdx {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hp : gmPivot ℓ x = firstIdx n) :
    vecRange (gmMove ℓ x) = vecRange x - 1 := by
  rw [vecRange_def, vecRange_def]; simp [gmMove_apply, hp, (firstIdx_ne_lastIdx hn).symm]; ring

/-- When `2 ≤ n` and the GM-pivot is `lastIdx n`, one GM-move increases `vecRange` by `1`. -/
theorem vecRange_gmMove_of_gmPivot_eq_lastIdx {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hp : gmPivot ℓ x = lastIdx n) :
    vecRange (gmMove ℓ x) = vecRange x + 1 := by
  rw [vecRange_def, vecRange_def]; simp [gmMove_apply, hp, firstIdx_ne_lastIdx hn]; ring

/-- When `firstIdx n < gmPivot ℓ x < lastIdx n`, one GM-move preserves `vecRange`. -/
theorem vecRange_gmMove_of_between {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (h1 : firstIdx n < gmPivot ℓ x) (h2 : gmPivot ℓ x < lastIdx n) :
    vecRange (gmMove ℓ x) = vecRange x := by
  rw [vecRange_def, vecRange_def]; simp [gmMove_apply, h1.ne, h2.ne']

/-- Whenever `gmPivot ℓ x ≠ lastIdx n`, one GM-move does not increase `vecRange`. -/
theorem vecRange_gmMove_le_of_gmPivot_ne_lastIdx {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hp : gmPivot ℓ x ≠ lastIdx n) : vecRange (gmMove ℓ x) ≤ vecRange x := by
  rw [vecRange_def, vecRange_def, gmMove_of_ne ℓ x hp.symm]
  linarith [sub_one_le_gmMove ℓ x (firstIdx n)]

/-- One GM-move increases `vecRange` by at most `1`. -/
theorem vecRange_gmMove_le_add_one {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    vecRange (gmMove ℓ x) ≤ vecRange x + 1 := by
  rw [vecRange_def, vecRange_def]
  linarith [gmMove_le ℓ x (lastIdx n), sub_one_le_gmMove ℓ x (firstIdx n)]

/-- One GM-move decreases `vecRange` by at most `1`. -/
theorem sub_one_le_vecRange_gmMove {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    vecRange x - 1 ≤ vecRange (gmMove ℓ x) := by
  rw [vecRange_def, vecRange_def]
  linarith [sub_one_le_gmMove ℓ x (lastIdx n), gmMove_le ℓ x (firstIdx n)]

/-- One GM-move changes `vecRange` by at most `1` in absolute value. -/
theorem abs_vecRange_gmMove_sub_le_one {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) :
    |vecRange (gmMove ℓ x) - vecRange x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sub_one_le_vecRange_gmMove ℓ x],
    by linarith [vecRange_gmMove_le_add_one ℓ x]⟩

/-- After `j` GM-moves, `vecRange` increases by at most `j`. -/
theorem vecRange_gmSeq_le_add {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (j : ℕ) :
    vecRange (gmSeq ℓ x j) ≤ vecRange x + (j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [gmSeq_succ, Nat.cast_add, Nat.cast_one]
    linarith [vecRange_gmMove_le_add_one ℓ (gmSeq ℓ x j)]

/-- When `2 ≤ ℓ` and `HasMultipleOf ℓ x`, `vecRange x ≤ ℓ` is preserved by one GM-move. -/
theorem vecRange_gmMove_le_of_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ) :
    vecRange (gmMove ℓ x) ≤ ℓ := by
  rcases lt_or_eq_of_le hrange with hlt | heq
  · have h1 := vecRange_gmMove_le_add_one ℓ x; omega
  · suffices gmPivot ℓ x ≠ lastIdx n by
      exact (vecRange_gmMove_le_of_gmPivot_ne_lastIdx this).trans hrange
    intro hp
    have hdvd_last : (ℓ : ℤ) ∣ x (lastIdx n) := hp ▸ gmPivot_dvd hmult
    have hx_first : x (firstIdx n) = x (lastIdx n) - (ℓ : ℤ) := by
      rw [vecRange_def] at heq; linarith
    have hdvd_first : (ℓ : ℤ) ∣ x (firstIdx n) := hx_first ▸ dvd_sub hdvd_last (dvd_refl (ℓ : ℤ))
    have hle : x (lastIdx n) ≤ x (firstIdx n) := by simpa [hp] using gmPivot_le_of_dvd hdvd_first
    omega

/-- When `2 ≤ ℓ` and `HasMultipleOf ℓ x`, `{y | vecRange y ≤ ℓ}` is absorbing along `gmSeq ℓ x`. -/
theorem vecRange_gmSeq_le_of_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ) (j : ℕ) :
    vecRange (gmSeq ℓ x j) ≤ ℓ := by
  induction j with | zero => exact hrange | succ j ih =>
    rw [gmSeq_succ]; exact vecRange_gmMove_le_of_le hℓ (hasMultipleOf_gmSeq hmult j) ih

/-- Entry bounds for `j ≤ gmPivot ℓ x` when `Monotone x`, `HasMultipleOf ℓ x`, `vecRange x ≤ ℓ`. -/
theorem gmPivot_sub_lt_of_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {j : Fin n}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (hj : j ≤ gmPivot ℓ x) : x (gmPivot ℓ x) - (ℓ : ℤ) < x j ∧ x j ≤ x (gmPivot ℓ x) := by
  refine ⟨lt_of_le_of_ne ?_ fun heq ↦ ?_, hmono hj⟩
  · linarith [(sub_le_vecRange hmono j (gmPivot ℓ x)).trans hrange]
  · have hle_piv := gmPivot_le_of_dvd (heq ▸ dvd_sub (gmPivot_dvd hmult) (dvd_refl (ℓ : ℤ))); omega

/-- Entry bounds for `j > gmPivot ℓ x` when `Monotone x`, `HasMultipleOf ℓ x`, `vecRange x ≤ ℓ`. -/
theorem le_gmPivot_add_of_lt {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {j : Fin n}
    (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (hj : gmPivot ℓ x < j) : x (gmPivot ℓ x) < x j ∧ x j ≤ x (gmPivot ℓ x) + (ℓ : ℤ) :=
  ⟨lt_of_gmPivot_lt hmult hmono hj,
   by linarith [(sub_le_vecRange hmono (gmPivot ℓ x) j).trans hrange]⟩

private def HasNearMinMult {n : ℕ} [NeZero n] (ℓ : ℕ) (y : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, y i - y (firstIdx n) ≤ ℓ ∧ (ℓ : ℤ) ∣ y i

private theorem hasNearMinMult_gmMove {n : ℕ} [NeZero n] {ℓ : ℕ} {y : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hy_mult : HasMultipleOf ℓ y) (hnear : HasNearMinMult ℓ y) :
    HasNearMinMult ℓ (gmMove ℓ y) := by
  rcases hnear with ⟨i₀, hi₀_diff, hi₀_dvd⟩
  have hp_dvd : (ℓ : ℤ) ∣ y (gmPivot ℓ y) := gmPivot_dvd hy_mult
  have hp_diff : y (gmPivot ℓ y) - y (firstIdx n) ≤ ℓ := by linarith [gmPivot_le_of_dvd hi₀_dvd]
  by_cases hp : gmPivot ℓ y = firstIdx n
  · exact ⟨firstIdx n, by rw [sub_self]; omega, by simpa [hp] using hp_dvd⟩
  · refine ⟨gmPivot ℓ y, ?_, by simpa [gmMove_gmPivot] using hp_dvd⟩
    have hne_eq : y (gmPivot ℓ y) - y (firstIdx n) ≠ ℓ := fun heq ↦ by
      have hy0 : y (firstIdx n) = y (gmPivot ℓ y) - (ℓ : ℤ) := by linarith
      have hle0 := gmPivot_le_of_dvd (hy0 ▸ dvd_sub hp_dvd (dvd_refl (ℓ : ℤ))); omega
    rw [gmMove_gmPivot ℓ y, gmMove_of_ne ℓ y (Ne.symm hp)]; omega

private theorem hasNearMinMult_gmSeq {n : ℕ} [NeZero n] {ℓ : ℕ} {y : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hy_mult : HasMultipleOf ℓ y) (hnear : HasNearMinMult ℓ y) (m : ℕ) :
    HasNearMinMult ℓ (gmSeq ℓ y m) := by
  induction m with | zero => exact hnear | succ m ih =>
    rw [gmSeq_succ]; exact hasNearMinMult_gmMove hℓ (hasMultipleOf_gmSeq hy_mult m) ih

private theorem vecRange_gmMove_le_of_hasNearMinMult {n : ℕ} [NeZero n] {ℓ : ℕ} {y : Fin n → ℤ}
    (hnear : HasNearMinMult ℓ y) (hrange : (ℓ : ℤ) < vecRange y) :
    vecRange (gmMove ℓ y) ≤ vecRange y := by
  rcases hnear with ⟨i₀, hi₀_diff, hi₀_dvd⟩
  rw [vecRange_def] at hrange
  have hp_lt_last : y (gmPivot ℓ y) < y (lastIdx n) := by linarith [gmPivot_le_of_dvd hi₀_dvd]
  exact vecRange_gmMove_le_of_gmPivot_ne_lastIdx (fun h ↦ hp_lt_last.ne (congrArg y h))

private theorem vecRange_gmSeq_le_max_of_hasNearMinMult {n : ℕ} [NeZero n] {ℓ : ℕ}
    {y : Fin n → ℤ} (hℓ : 2 ≤ ℓ) (hy_mult : HasMultipleOf ℓ y) (hnear : HasNearMinMult ℓ y)
    (m : ℕ) : vecRange (gmSeq ℓ y m) ≤ max (vecRange y) (ℓ : ℤ) := by
  induction m with
  | zero => exact le_max_left _ _
  | succ m ih =>
    rw [gmSeq_succ]; rcases le_or_gt (vecRange (gmSeq ℓ y m)) (ℓ : ℤ) with hle | hgt
    · exact (vecRange_gmMove_le_of_le hℓ (hasMultipleOf_gmSeq hy_mult m) hle).trans
        (le_max_right _ _)
    · exact (vecRange_gmMove_le_of_hasNearMinMult
        (hasNearMinMult_gmSeq hℓ hy_mult hnear m) hgt).trans ih

private theorem exists_le_pred_hasNearMinMult_gmSeq {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmult : HasMultipleOf ℓ x) :
    ∃ t₀ ≤ ℓ - 1, HasNearMinMult ℓ (gmSeq ℓ x t₀) := by
  by_contra hnone; push Not at hnone
  have hfirst : ∀ t ≤ ℓ - 1, gmSeq ℓ x t (firstIdx n) = x (firstIdx n) - (t : ℤ) := fun t ht ↦
    gmSeq_of_forall_ne_gmPivot ℓ x t (firstIdx n) fun s hs hpiv ↦
      hnone s (by omega)
        ⟨firstIdx n, by rw [sub_self]; omega, hpiv ▸ gmPivot_dvd (hasMultipleOf_gmSeq hmult s)⟩
  rcases exists_le_pred_dvd_sub_step (by omega : 1 ≤ ℓ) (x (firstIdx n)) hfirst with
    ⟨t₀, ht₀_le, hdvd⟩
  exact hnone t₀ ht₀_le ⟨firstIdx n, by rw [sub_self]; omega, hdvd⟩

/-- Uniform range-increase bound along any GM-sequence: when `2 ≤ ℓ`, `x` is monotone, and `x` has
an entry divisible by `ℓ`, `vecRange (gmSeq ℓ x j) - vecRange x ≤ ℓ` for every `j : ℕ`. -/
theorem vecRange_gmSeq_sub_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (j : ℕ) :
    vecRange (gmSeq ℓ x j) - vecRange x ≤ ℓ := by
  have hnonneg : 0 ≤ vecRange x := vecRange_nonneg hmono
  rcases exists_le_pred_hasNearMinMult_gmSeq hℓ hmult with ⟨t₀, ht₀_le, hnear_t₀⟩
  rcases le_or_gt j t₀ with hjt | htj
  · have hj_add := vecRange_gmSeq_le_add ℓ x j; omega
  · rw [(by omega : j = t₀ + (j - t₀)), gmSeq_add]
    have hmax := vecRange_gmSeq_le_max_of_hasNearMinMult hℓ
      (hasMultipleOf_gmSeq hmult t₀) hnear_t₀ (j - t₀)
    have ht₀_add := vecRange_gmSeq_le_add ℓ x t₀
    linarith [hmax.trans (max_le (by omega : vecRange (gmSeq ℓ x t₀) ≤ vecRange x + ℓ)
      (by linarith : (ℓ : ℤ) ≤ vecRange x + ℓ))]

private theorem gmSeq_two_zero_nat {ℓ : ℕ} (m : ℕ) :
    gmSeq ℓ (![0, (m : ℤ)] : Fin 2 → ℤ) m = ![0, 0] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gmSeq_succ_left]; let v : Fin 2 → ℤ := ![0, ((m + 1 : ℕ) : ℤ)]
    have hpiv : gmPivot ℓ v = 0 := by
      apply gmPivot_eq_of_isPivot (by simp [v]) (fun j _ ↦ by fin_cases j <;> simp [v]; omega)
      intro j _ hj; fin_cases j
      · exact le_rfl
      · simp [v] at hj; omega
    have hstep : gmMove ℓ v = ![0, (m : ℤ)] := by
      ext i; rw [gmMove_apply, hpiv]; fin_cases i <;> simp [v]
    change gmSeq ℓ (gmMove ℓ v) m = ![0, 0]; rw [hstep, ih]

/-- In contrast to `vecRange_gmSeq_sub_le`, `vecRange x - vecRange (gmSeq ℓ x j)` can be
arbitrarily large: for every `M : ℤ` and `2 ≤ ℓ`, there exist a monotone `x : Fin 2 → ℤ` with
`HasMultipleOf ℓ x` and `j : ℕ` such that `M ≤ vecRange x - vecRange (gmSeq ℓ x j)`. -/
theorem exists_vecRange_sub_vecRange_gmSeq_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (M : ℤ) :
    ∃ (x : Fin 2 → ℤ) (j : ℕ),
      Monotone x ∧ HasMultipleOf ℓ x ∧ M ≤ vecRange x - vecRange (gmSeq ℓ x j) := by
  let m : ℕ := M.toNat * (ℓ - 1)
  refine ⟨![0, (m : ℤ)], m, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    ⟨0, by simp⟩, ?_⟩
  rw [gmSeq_two_zero_nat m]
  have hm_ge : M.toNat ≤ m :=
    (Nat.mul_one M.toNat).symm.le.trans (Nat.mul_le_mul_left M.toNat (by omega))
  simp [firstIdx, lastIdx]; omega

/-! ### Nonnegativity helper for impartial game positions and concrete benchmark check -/

/-- If `x : Fin n → ℤ` has nonnegative entries and `x i = 0`, then `x (gmPivot ℓ x) = 0` and
`i ≤ gmPivot ℓ x`. -/
theorem gmPivot_eq_zero_of_nonneg {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ} {i : Fin n}
    (hnonneg : ∀ j : Fin n, 0 ≤ x j) (hi : x i = 0) :
    x (gmPivot ℓ x) = 0 ∧ i ≤ gmPivot ℓ x := by
  have hdvd : (ℓ : ℤ) ∣ x i := by simp [hi]
  have hval : x (gmPivot ℓ x) = 0 :=
    le_antisymm ((gmPivot_le_of_dvd hdvd).trans hi.le) (hnonneg (gmPivot ℓ x))
  exact ⟨hval, le_gmPivot_of_dvd_of_eq hdvd (hi.trans hval.symm)⟩

/-- Benchmark vector `(15, 15, 17, 18)` for `n = 4` and `ℓ = 3`. -/
def benchmarkVec : Fin 4 → ℤ := ![15, 15, 17, 18]

/-- `benchmarkVec` is monotone, has a multiple of `3`, and has range `3`. -/
theorem benchmarkVec_props :
    Monotone benchmarkVec ∧ HasMultipleOf 3 benchmarkVec ∧ vecRange benchmarkVec = 3 :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [benchmarkVec] at hij ⊢,
   ⟨0, ⟨5, rfl⟩⟩, by decide⟩

private theorem step_helper (x y : Fin 4 → ℤ) (p : Fin 4)
    (hp_dvd : (3 : ℤ) ∣ x p) (hp_min : ∀ j : Fin 4, (3 : ℤ) ∣ x j → x p ≤ x j)
    (hp_max : ∀ j : Fin 4, (3 : ℤ) ∣ x j → x j = x p → j ≤ p)
    (hy : ∀ i : Fin 4, (if i = p then x i else x i - 1) = y i) :
    gmPivot 3 x = p ∧ gmMove 3 x = y :=
  have hp : gmPivot 3 x = p := gmPivot_eq_of_isPivot hp_dvd hp_min hp_max
  ⟨hp, funext fun i ↦ by rw [gmMove_apply, hp, hy i]⟩

/-- The GM-pivot of `benchmarkVec = ![15, 15, 17, 18]` for `ℓ = 3` is `1 : Fin 4`. -/
theorem gmPivot_benchmarkVec : gmPivot 3 benchmarkVec = 1 :=
  (step_helper benchmarkVec ![14, 15, 16, 17] 1 (by decide) (by decide) (by decide) (by decide)).1

/-- One GM-move from `benchmarkVec = ![15, 15, 17, 18]` for `ℓ = 3` yields `![14, 15, 16, 17]`. -/
theorem gmMove_benchmarkVec : gmMove 3 benchmarkVec = ![14, 15, 16, 17] :=
  (step_helper benchmarkVec ![14, 15, 16, 17] 1 (by decide) (by decide) (by decide) (by decide)).2

/-- After `3` GM-moves from `benchmarkVec` (`ℓ = 3`), the pivot shifts cyclically left from `1` to
`0` with state `![12, 14, 15, 15]`. -/
theorem gmSeq_three_benchmarkVec : gmSeq 3 benchmarkVec 3 = ![12, 14, 15, 15] ∧
    gmPivot 3 (gmSeq 3 benchmarkVec 3) = cyclicPred (gmPivot 3 benchmarkVec) := by
  have h2 := (step_helper ![14, 15, 16, 17] ![13, 15, 15, 16] 1 (by decide) (by decide)
    (by decide) (by decide)).2
  have h3 := (step_helper ![13, 15, 15, 16] ![12, 14, 15, 15] 2 (by decide) (by decide)
    (by decide) (by decide)).2
  have h4 := (step_helper ![12, 14, 15, 15] ![12, 13, 14, 14] 0 (by decide) (by decide)
    (by decide) (by decide)).1
  have hseq3 : gmSeq 3 benchmarkVec 3 = ![12, 14, 15, 15] := by
    rw [gmSeq_succ, gmSeq_succ, gmSeq_one, gmMove_benchmarkVec, h2, h3]
  exact ⟨hseq3, by rw [hseq3, h4, gmPivot_benchmarkVec]; decide⟩

end Papers.arxiv_2311_03257
