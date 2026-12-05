module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, Ryoga Mahara, Souta
   Sakamoto, "EFX Allocations for Indivisible Chores: Matching-Based Approach",
   arXiv:2305.04168, https://arxiv.org/abs/2305.04168. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2305_04168.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Round-Robin Algorithm for Chores (`arXiv:2305.04168`, Section 5, Algorithm 4 & Lemma 5.2)

This module formalizes the Round-Robin algorithm for indivisible chores (Algorithm 4), its
bundle-size balance property, the last-round index `r_i`, Lemma 5.2
(`\label{lem:ef1}`, citing Lemma 5.3 of Zhou and Wu 2021), and the 3-agent ordering construction
achieving any desired ordering of last rounds `r_a < r_b < r_c` when `|S| ≥ 2`.

## Main definitions

* `Papers.arxiv_2305_04168.rrChoresTurns`, `lastRound`:
  the picking rounds assigned to agent `i` under ordering `σ`, and the 1-indexed last round `r_i`
  (`0` if agent `i` receives no chore).
* `Papers.arxiv_2305_04168.roundRobinChores`, `roundRobinChoresTimed`:
  computable Algorithm 4 on any chore subset `S ⊆ Fin m` and agent ordering
  `σ : Equiv.Perm (Fin n)`, plus its `TimeM ℕ`-instrumented version.
* `Papers.arxiv_2305_04168.orderForLastRounds`:
  3-agent ordering achieving `r_{π 0} < r_{π 1} < r_{π 2}` whenever `k ≥ 2`.

## Main results

* `Papers.arxiv_2305_04168.roundRobinChores_allocatedGoods`,
  `roundRobinChores_card_le_add_one`: completeness on `S` and balance `||A_i| - |A_j|| ≤ 1`.
* `Papers.arxiv_2305_04168.lemma_ef1`: Lemma 5.2: for distinct agents
  `i, j` with `r_i < r_j`, agent `i` does not envy `j` and agent `j` is EF1 toward `i`.
* `Papers.arxiv_2305_04168.orderForLastRounds_spec`: verifies `r_{π 0} < r_{π 1} < r_{π 2}`.
-/

public section

namespace Papers.arxiv_2305_04168

open Cslib.Algorithms.Lean
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Turns and last-round index `r_i` -/

section TurnsAndLastRound

/-- Zero-indexed rounds `t : Fin k` in which agent `i : Fin n` picks under ordering `σ`. -/
@[expose] def rrChoresTurns (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (i : Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun t : Fin k => t.val % n = (σ.symm i).val

/-- One-indexed last round `r_i` in which agent `i` receives a chore under ordering `σ` over `k`
total rounds (`0` if `i` receives no chore; `\label{sec:bi-valued}`). -/
def lastRound (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) : ℕ :=
  if h : (rrChoresTurns n σ k i).Nonempty then
    ((rrChoresTurns n σ k i).max' h).val + 1
  else
    0

/-- Number of turns in `rrChoresTurns n σ k i`: `k / n + 1` if `σ⁻¹(i) < k % n`, else `k / n`. -/
theorem card_rrChoresTurns (n : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) :
    (rrChoresTurns n σ k i).card =
      if (σ.symm i).val < k % n then k / n + 1 else k / n := by
  set p := (σ.symm i).val
  have hp : p < n := (σ.symm i).isLt
  let cnt := if p < k % n then k / n + 1 else k / n
  have hbound : ∀ q : Fin cnt, q.val * n + p < k := by
    intro q
    have hdiv := Nat.div_add_mod k n
    by_cases hlt : p < k % n
    · have hq : q.val ≤ k / n := by
        have := q.isLt
        simp only [cnt, ite_eq_left hlt] at this
        omega
      calc q.val * n + p ≤ (k / n) * n + p := Nat.add_le_add_right (Nat.mul_le_mul_right n hq) p
        _ < n * (k / n) + k % n := by rw [Nat.mul_comm]; omega
        _ = k := hdiv
    · have hq : q.val + 1 ≤ k / n := by
        have := q.isLt
        simp only [cnt, ite_eq_right hlt] at this
        omega
      calc q.val * n + p < q.val * n + n := Nat.add_lt_add_left hp _
        _ = (q.val + 1) * n := by rw [Nat.add_one_mul]
        _ ≤ (k / n) * n := Nat.mul_le_mul_right n hq
        _ ≤ n * (k / n) + k % n := by rw [Nat.mul_comm]; omega
        _ = k := hdiv
  let f : Fin cnt → Fin k := fun q => ⟨q.val * n + p, hbound q⟩
  have hbij : (Finset.univ : Finset (Fin cnt)).image f = rrChoresTurns n σ k i := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, rrChoresTurns, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩
      simp only [f]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
    · intro hmod
      have hdiv_t := Nat.div_add_mod t.val n
      have hdiv_k := Nat.div_add_mod k n
      have hq_lt : t.val / n < cnt := by
        have hlt_k : n * (t.val / n) + p < n * (k / n) + k % n := by omega
        by_cases hlt : p < k % n
        · simp only [cnt, ite_eq_left hlt]
          by_contra hge
          have hge' : k / n + 1 ≤ t.val / n := by omega
          have : n * (k / n + 1) ≤ n * (t.val / n) := Nat.mul_le_mul_left n hge'
          have hrem : k % n < n := Nat.mod_lt k hn
          rw [Nat.mul_add_one] at this
          omega
        · simp only [cnt, ite_eq_right hlt]
          by_contra hge
          have hge' : k / n ≤ t.val / n := by omega
          have : n * (k / n) ≤ n * (t.val / n) := Nat.mul_le_mul_left n hge'
          omega
      refine ⟨⟨t.val / n, hq_lt⟩, Fin.ext ?_⟩
      simp only [f]
      rw [Nat.mul_comm]
      omega
  have hinj : Function.Injective f := by
    intro q₁ q₂ hEq
    have hval : q₁.val * n + p = q₂.val * n + p := congrArg Fin.val hEq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel hval))
  rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Exact closed-form formula for `lastRound n σ k i`. -/
theorem lastRound_eq (n : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) :
    lastRound n σ k i =
      if (σ.symm i).val < k % n then
        (k / n) * n + (σ.symm i).val + 1
      else if 0 < k / n then
        (k / n - 1) * n + (σ.symm i).val + 1
      else
        0 := by
  set p := (σ.symm i).val
  have hp : p < n := (σ.symm i).isLt
  have hdiv := Nat.div_add_mod k n
  have hcard : (rrChoresTurns n σ k i).card = if p < k % n then k / n + 1 else k / n :=
    card_rrChoresTurns n hn σ k i
  by_cases hlt : p < k % n
  · have hpos : 0 < (rrChoresTurns n σ k i).card := by
      rw [hcard, ite_eq_left hlt]
      exact Nat.succ_pos _
    have hne : (rrChoresTurns n σ k i).Nonempty := Finset.card_pos.mp hpos
    have ht_lt : (k / n) * n + p < k := by rw [Nat.mul_comm]; omega
    let tLast : Fin k := ⟨(k / n) * n + p, ht_lt⟩
    have htLast_mem : tLast ∈ rrChoresTurns n σ k i := by
      simp only [rrChoresTurns, Finset.mem_filter, Finset.mem_univ, true_and, tLast]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
    have htLast_max : (rrChoresTurns n σ k i).max' hne = tLast := by
      refine le_antisymm ?_ (Finset.le_max' _ tLast htLast_mem)
      refine Finset.max'_le _ _ _ fun t ht => ?_
      have hmod : t.val % n = p := (Finset.mem_filter.mp ht).2
      have hdiv_t := Nat.div_add_mod t.val n
      have hq_le : t.val / n ≤ k / n := by
        by_contra hgt
        have hge : k / n + 1 ≤ t.val / n := by omega
        have := Nat.mul_le_mul_left n hge
        have hrem := Nat.mod_lt k hn
        rw [Nat.mul_add_one] at this
        omega
      change t.val ≤ (k / n) * n + p
      have := Nat.mul_le_mul_right n hq_le
      rw [Nat.mul_comm] at hdiv_t
      omega
    simp only [lastRound, dite_eq_left hne, htLast_max, ite_eq_left hlt, tLast]
  · by_cases hQ : 0 < k / n
    · have hpos : 0 < (rrChoresTurns n σ k i).card := by rw [hcard, ite_eq_right hlt]; omega
      have hne : (rrChoresTurns n σ k i).Nonempty := Finset.card_pos.mp hpos
      have ht_lt : (k / n - 1) * n + p < k := by
        have hmul : (k / n - 1) * n + n = (k / n) * n := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hQ]
        rw [Nat.mul_comm] at hdiv
        omega
      let tLast : Fin k := ⟨(k / n - 1) * n + p, ht_lt⟩
      have htLast_mem : tLast ∈ rrChoresTurns n σ k i := by
        simp only [rrChoresTurns, Finset.mem_filter, Finset.mem_univ, true_and, tLast]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
      have htLast_max : (rrChoresTurns n σ k i).max' hne = tLast := by
        refine le_antisymm ?_ (Finset.le_max' _ tLast htLast_mem)
        refine Finset.max'_le _ _ _ fun t ht => ?_
        have hmod : t.val % n = p := (Finset.mem_filter.mp ht).2
        have hdiv_t := Nat.div_add_mod t.val n
        have hq_lt : t.val / n < k / n := by
          by_contra hge
          have hge' : k / n ≤ t.val / n := by omega
          have := Nat.mul_le_mul_left n hge'
          omega
        change t.val ≤ (k / n - 1) * n + p
        have hq_le : t.val / n ≤ k / n - 1 := by omega
        have := Nat.mul_le_mul_right n hq_le
        rw [Nat.mul_comm] at hdiv_t
        omega
      simp only [lastRound, dite_eq_left hne, htLast_max, ite_eq_right hlt, ite_eq_left hQ, tLast]
    · have hzero : (rrChoresTurns n σ k i).card = 0 := by
        rw [hcard, ite_eq_right hlt]
        exact Nat.eq_zero_of_not_pos hQ
      have hnot : ¬ (rrChoresTurns n σ k i).Nonempty := by
        rw [← Finset.card_pos]
        omega
      simp only [lastRound, dite_eq_right hnot, ite_eq_right hlt, ite_eq_right hQ]

end TurnsAndLastRound

/-! ### Algorithm 4: Round-Robin for Chores -/

section RoundRobinAlgorithm

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Remaining chores in `S` after `t` picking steps of Round-Robin. -/
def rrChoresRem (W : AdditiveValuation n m R) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => S
  | t + 1 =>
    if h : (rrChoresRem W hn σ S t).Nonempty then
      (rrChoresRem W hn σ S t).erase
        (minChore W (σ ⟨t % n, Nat.mod_lt t hn⟩) (rrChoresRem W hn σ S t) h)
    else
      ∅

private theorem card_rrChoresRem (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) :
    ∀ t ≤ S.card, (rrChoresRem W hn σ S t).card = S.card - t
  | 0, _ => by simp [rrChoresRem]
  | t + 1, ht => by
    have ih := card_rrChoresRem W hn σ S t (by omega)
    have hne : (rrChoresRem W hn σ S t).Nonempty := Finset.card_pos.mp (by omega)
    simp only [rrChoresRem, dite_eq_left hne]
    rw [Finset.card_erase_of_mem (minChore_mem W _ _ hne), ih]
    omega

private theorem rrChoresRem_antitone (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) :
    ∀ {a b : ℕ}, a ≤ b → rrChoresRem W hn σ S b ⊆ rrChoresRem W hn σ S a := by
  intro a b hab
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    simp only [rrChoresRem]
    split_ifs
    · exact (Finset.erase_subset _ _).trans ih
    · exact Finset.empty_subset _

private theorem rrChoresRem_nonempty (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) (t : Fin S.card) :
    (rrChoresRem W hn σ S t.val).Nonempty :=
  Finset.card_pos.mp (by have := card_rrChoresRem W hn σ S t.val t.isLt.le; omega)

/-- The chore picked at turn `t : Fin S.card` of Algorithm 4. -/
def rrChoresPick (W : AdditiveValuation n m R) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin m)) (t : Fin S.card) : Fin m :=
  minChore W (σ ⟨t.val % n, Nat.mod_lt t.val hn⟩) (rrChoresRem W hn σ S t.val)
    (rrChoresRem_nonempty W hn σ S t)

private theorem rrChoresPick_mem_of_le (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) {s t : Fin S.card} (hst : s ≤ t) :
    rrChoresPick W hn σ S t ∈ rrChoresRem W hn σ S s.val :=
  rrChoresRem_antitone W hn σ S hst
    (minChore_mem W _ _ (rrChoresRem_nonempty W hn σ S t))

private theorem rrChoresPick_mem_S (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) (t : Fin S.card) :
    rrChoresPick W hn σ S t ∈ S :=
  rrChoresRem_antitone W hn σ S (Nat.zero_le t.val)
    (minChore_mem W _ _ (rrChoresRem_nonempty W hn σ S t))

private theorem rrChoresPick_injective (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) :
    Function.Injective (rrChoresPick W hn σ S) := by
  have hlt_ne {a b : Fin S.card} (h : a < b)
      (heq : rrChoresPick W hn σ S a = rrChoresPick W hn σ S b) : False := by
    have hmem : rrChoresPick W hn σ S b ∈ rrChoresRem W hn σ S (a.val + 1) :=
      rrChoresRem_antitone W hn σ S h (minChore_mem W _ _ (rrChoresRem_nonempty W hn σ S b))
    rw [rrChoresRem, dite_eq_left (rrChoresRem_nonempty W hn σ S a)] at hmem
    exact (Finset.mem_erase.mp hmem).1 heq.symm
  intro s t hst
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact (hlt_ne hlt hst).elim
  · rfl
  · exact (hlt_ne hgt hst.symm).elim

private theorem weight_rrChoresPick_le_of_le (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) {s t : Fin S.card} (hst : s ≤ t) :
    W.weight (σ ⟨s.val % n, Nat.mod_lt s.val hn⟩) (rrChoresPick W hn σ S s) ≤
      W.weight (σ ⟨s.val % n, Nat.mod_lt s.val hn⟩) (rrChoresPick W hn σ S t) :=
  minChore_le W _ (rrChoresRem_nonempty W hn σ S s) (rrChoresPick_mem_of_le W hn σ S hst)

/-- **Algorithm 4**: Round-Robin allocation of chore subset `S ⊆ Fin m` under
agent ordering `σ : Equiv.Perm (Fin n)`. -/
def roundRobinChores (W : AdditiveValuation n m R) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin m)) : BundleAllocation n m where
  bundle i := (rrChoresTurns n σ S.card i).image (rrChoresPick W hn σ S)
  pairwiseDisjoint i j hij := by
    dsimp only
    refine Finset.disjoint_left.mpr fun e hei hej => ?_
    obtain ⟨ti, hti, rfl⟩ := Finset.mem_image.mp hei
    obtain ⟨tj, htj, hEq⟩ := Finset.mem_image.mp hej
    have htEq : tj = ti := rrChoresPick_injective W hn σ S hEq
    rw [htEq] at htj
    have hi_mod : ti.val % n = (σ.symm i).val := (Finset.mem_filter.mp hti).2
    have hj_mod : ti.val % n = (σ.symm j).val := (Finset.mem_filter.mp htj).2
    exact hij (σ.symm.injective (Fin.ext (hi_mod.symm.trans hj_mod)))

/-- `roundRobinChores W hn σ S` allocates precisely the chore subset `S`. -/
theorem roundRobinChores_allocatedGoods (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) :
    (roundRobinChores W hn σ S).allocatedGoods = S := by
  have himg : (Finset.univ : Finset (Fin S.card)).image (rrChoresPick W hn σ S) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      exact rrChoresPick_mem_S W hn σ S t
    · rw [Finset.card_image_of_injective _ (rrChoresPick_injective W hn σ S),
        Finset.card_univ, Fintype.card_fin]
  ext e
  rw [BundleAllocation.mem_allocatedGoods]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact rrChoresPick_mem_S W hn σ S t
  · intro he
    rw [← himg] at he
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨σ ⟨t.val % n, Nat.mod_lt t.val hn⟩, Finset.mem_image.mpr ⟨t, ?_, rfl⟩⟩
    simp [rrChoresTurns]

/-- Bundle cardinality formula for Round-Robin (`|A_i| = |rrChoresTurns i|`). -/
theorem roundRobinChores_bundle_card (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) (i : Fin n) :
    ((roundRobinChores W hn σ S).bundle i).card = (rrChoresTurns n σ S.card i).card :=
  Finset.card_image_of_injective _ (rrChoresPick_injective W hn σ S)

/-- Balance property of Round-Robin (`\label{sec:bi-valued}`, `||A_i| - |A_j|| ≤ 1`). -/
theorem roundRobinChores_card_le_add_one (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) (i j : Fin n) :
    ((roundRobinChores W hn σ S).bundle i).card ≤
      ((roundRobinChores W hn σ S).bundle j).card + 1 := by
  rw [roundRobinChores_bundle_card, roundRobinChores_bundle_card,
    card_rrChoresTurns n hn, card_rrChoresTurns n hn]
  split_ifs <;> omega

private theorem bundleVal_roundRobinChores (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) (i j : Fin n) :
    W.bundleVal i ((roundRobinChores W hn σ S).bundle j) =
      ∑ t ∈ rrChoresTurns n σ S.card j, W.weight i (rrChoresPick W hn σ S t) :=
  Finset.sum_image fun _ _ _ _ h => rrChoresPick_injective W hn σ S h

/-- Timed version of Algorithm 4 in `TimeM ℕ`:
charges `S.card * (S.card + 1)` cost comparisons and bundle updates. -/
def roundRobinChoresTimed (W : AdditiveValuation n m R) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin m)) : TimeM ℕ (BundleAllocation n m) :=
  ⟨roundRobinChores W hn σ S, S.card * (S.card + 1)⟩

theorem roundRobinChoresTimed_ret (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) :
    (roundRobinChoresTimed W hn σ S).ret = roundRobinChores W hn σ S := by rfl

theorem roundRobinChoresTimed_time (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) :
    (roundRobinChoresTimed W hn σ S).time = S.card * (S.card + 1) := by rfl

end RoundRobinAlgorithm

/-! ### Lemma 5.2 -/

section LemmaEF1

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Helper for Lemma 5.2: an injective map `φ : T → rrChoresTurns j` with `t ≤ φ t` on turns
owned by agent `i` bounds `∑_{t ∈ T} w_i(pick t) ≤ ∑_{s ∈ turns j} w_i(pick s)`. -/
private theorem sum_rrChoresTurns_le_of_injOn (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin m)) {i j : Fin n}
    {T : Finset (Fin S.card)} (hT : ∀ t ∈ T, t.val % n = (σ.symm i).val)
    {φ : Fin S.card → Fin S.card} (hmem : ∀ t ∈ T, φ t ∈ rrChoresTurns n σ S.card j)
    (hinj : Set.InjOn φ T) (hle : ∀ t ∈ T, t ≤ φ t) :
    ∑ t ∈ T, W.weight i (rrChoresPick W hn σ S t) ≤
      ∑ s ∈ rrChoresTurns n σ S.card j, W.weight i (rrChoresPick W hn σ S s) := by
  have hterm : ∀ t ∈ T,
      W.weight i (rrChoresPick W hn σ S t) ≤ W.weight i (rrChoresPick W hn σ S (φ t)) := by
    intro t ht
    have hagent : σ ⟨t.val % n, Nat.mod_lt t.val hn⟩ = i := by
      have : (⟨t.val % n, Nat.mod_lt t.val hn⟩ : Fin n) = σ.symm i := Fin.ext (hT t ht)
      rw [this, Equiv.apply_symm_apply]
    simpa only [hagent] using weight_rrChoresPick_le_of_le W hn σ S (hle t ht)
  calc ∑ t ∈ T, W.weight i (rrChoresPick W hn σ S t)
      ≤ ∑ t ∈ T, W.weight i (rrChoresPick W hn σ S (φ t)) := Finset.sum_le_sum hterm
    _ = ∑ s ∈ T.image φ, W.weight i (rrChoresPick W hn σ S s) :=
        (Finset.sum_image (f := fun s => W.weight i (rrChoresPick W hn σ S s)) hinj).symm
    _ ≤ ∑ s ∈ rrChoresTurns n σ S.card j, W.weight i (rrChoresPick W hn σ S s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
          fun _ _ _ => W.weight_nonneg i _

/-- **Lemma 5.2** (`\label{lem:ef1}`, citing Lemma 5.3 of Zhou and Wu 2021):
for any allocation `A` returned by Algorithm 4 (`roundRobinChores`) and any distinct agents `i, j`
with `r_i < r_j`, agent `i` does not envy `j` (`c_i(A_i) ≤ c_i(A_j)`) and there exists `e ∈ A_j`
such that `c_j(A_j \ {e}) ≤ c_j(A_i)`. -/
theorem lemma_ef1 (W : AdditiveValuation n m R) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin m)) {i j : Fin n} (hij : i ≠ j)
    (hr : lastRound n σ S.card i < lastRound n σ S.card j) :
    let A := roundRobinChores W hn σ S
    W.bundleVal i (A.bundle i) ≤ W.bundleVal i (A.bundle j) ∧
      ∃ e ∈ A.bundle j, W.bundleVal j (A.bundle j \ {e}) ≤ W.bundleVal j (A.bundle i) := by
  set k := S.card
  set pi := (σ.symm i).val
  set pj := (σ.symm j).val
  have hpi : pi < n := (σ.symm i).isLt
  have hpj : pj < n := (σ.symm j).isLt
  have hpne : pi ≠ pj := fun h => hij (σ.symm.injective (Fin.ext h))
  have hdiv := Nat.div_add_mod k n
  have hri : lastRound n σ k i =
      if pi < k % n then k / n * n + pi + 1
      else if 0 < k / n then (k / n - 1) * n + pi + 1 else 0 := lastRound_eq n hn σ k i
  have hrj : lastRound n σ k j =
      if pj < k % n then k / n * n + pj + 1
      else if 0 < k / n then (k / n - 1) * n + pj + 1 else 0 := lastRound_eq n hn σ k j
  have hmap_le (a b : Fin n) (T : Finset (Fin k))
      (hT : ∀ t ∈ T, t.val % n = (σ.symm a).val)
      (q : Fin k → ℕ)
      (hq_lt : ∀ t ∈ T, q t * n + (σ.symm b).val < k)
      (hq_inj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, q t₁ = q t₂ → t₁.val / n = t₂.val / n)
      (hle : ∀ t ∈ T, t.val ≤ q t * n + (σ.symm b).val) :
      ∑ t ∈ T, W.weight a (rrChoresPick W hn σ S t) ≤
        ∑ s ∈ rrChoresTurns n σ k b, W.weight a (rrChoresPick W hn σ S s) := by
    let φ : Fin k → Fin k := fun t =>
      if h : q t * n + (σ.symm b).val < k then ⟨q t * n + (σ.symm b).val, h⟩ else t
    refine sum_rrChoresTurns_le_of_injOn W hn σ S hT (φ := φ) ?_ ?_ ?_
    · intro t ht
      simp only [φ, dite_eq_left (hq_lt t ht), rrChoresTurns, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (σ.symm b).isLt]
    · intro t₁ ht₁ t₂ ht₂ hEq
      simp only [φ, dite_eq_left (hq_lt t₁ ht₁), dite_eq_left (hq_lt t₂ ht₂), Fin.ext_iff] at hEq
      have hqEq : q t₁ = q t₂ := Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel hEq)
      have hdivEq := hq_inj t₁ ht₁ t₂ ht₂ hqEq
      exact Fin.ext (by
        rw [← Nat.div_add_mod t₁.val n, ← Nat.div_add_mod t₂.val n, hdivEq, hT t₁ ht₁, hT t₂ ht₂])
    · intro t ht
      simpa only [φ, dite_eq_left (hq_lt t ht), Fin.le_iff_val_le_val] using hle t ht
  -- Show `rrChoresTurns j` is nonempty since `0 < lastRound j`
  have hrj_pos : 0 < lastRound n σ k j := by omega
  have hj_ne : (rrChoresTurns n σ k j).Nonempty := by
    by_contra h
    rw [lastRound, dite_eq_right h] at hrj_pos
    omega
  let tLast : Fin k := (rrChoresTurns n σ k j).max' hj_ne
  have htLast_mem : tLast ∈ rrChoresTurns n σ k j := Finset.max'_mem _ hj_ne
  have hsdiff :
      (roundRobinChores W hn σ S).bundle j \ {rrChoresPick W hn σ S tLast} =
        ((rrChoresTurns n σ k j) \ {tLast}).image (rrChoresPick W hn σ S) := by
    ext x
    simp only [roundRobinChores, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨t, ht, hx⟩, hne⟩
      exact ⟨t, ⟨ht, fun h => hne (hx ▸ congrArg _ h)⟩, hx⟩
    · rintro ⟨t, ⟨ht, hne⟩, hx⟩
      exact ⟨⟨t, ht, hx⟩, fun h => hne (rrChoresPick_injective W hn σ S (hx.trans h))⟩
  -- Analyze the relation between `(pi, pj)` and `k % n` forced by `lastRound i < lastRound j`
  by_cases hjm : pj < k % n
  · -- `j` gets `k / n + 1` chores; `tLast = (k / n) * n + pj`
    have htLast_val : tLast.val = (k / n) * n + pj := by
      have h1 : lastRound n σ k j = tLast.val + 1 := by simp [lastRound, dite_eq_left hj_ne, tLast]
      have h2 : lastRound n σ k j = (k / n) * n + pj + 1 := by simpa [hjm] using hrj
      omega
    by_cases him : pi < k % n
    · -- Subcase 1a: both `< k % n`, so `pi < pj`
      have hpipj : pi < pj := by
        rw [hri, hrj, ite_eq_left him, ite_eq_left hjm] at hr
        omega
      refine ⟨?_, rrChoresPick W hn σ S tLast, Finset.mem_image_of_mem _ htLast_mem, ?_⟩
      · rw [bundleVal_roundRobinChores, bundleVal_roundRobinChores]
        refine hmap_le i j (rrChoresTurns n σ k i) (fun t ht => (Finset.mem_filter.mp ht).2)
          (fun t => t.val / n) ?_ (fun _ _ _ _ h => h) ?_
        · intro t ht
          have hmod : t.val % n = pi := (Finset.mem_filter.mp ht).2
          have hdiv_t := Nat.div_add_mod t.val n
          have hq_le : t.val / n ≤ k / n := by
            by_contra hgt
            have hge : k / n + 1 ≤ t.val / n := by omega
            have := Nat.mul_le_mul_left n hge
            have hrem := Nat.mod_lt k hn
            rw [Nat.mul_add_one] at this
            omega
          have := Nat.mul_le_mul_right n hq_le
          rw [Nat.mul_comm] at hdiv
          omega
        · intro t ht
          have hmod : t.val % n = pi := (Finset.mem_filter.mp ht).2
          have hdiv_t := Nat.div_add_mod t.val n
          rw [Nat.mul_comm] at hdiv_t
          omega
      · rw [hsdiff, bundleVal_roundRobinChores, AdditiveValuation.bundleVal,
          Finset.sum_image fun _ _ _ _ h => rrChoresPick_injective W hn σ S h]
        refine hmap_le j i (rrChoresTurns n σ k j \ {tLast})
          (fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2)
          (fun t => t.val / n + 1) ?_ (fun _ _ _ _ h => by omega) ?_
        · intro t ht
          obtain ⟨ht_mem, ht_ne⟩ := Finset.mem_sdiff.mp ht
          have hmod : t.val % n = pj := (Finset.mem_filter.mp ht_mem).2
          have hdiv_t := Nat.div_add_mod t.val n
          have hle_last : t.val ≤ tLast.val := Finset.le_max' _ t ht_mem
          have hne_last : t.val ≠ tLast.val := fun h =>
            Finset.notMem_singleton.mp ht_ne (Fin.ext h)
          have hlt_last : t.val < (k / n) * n + pj := by omega
          have hq_lt : t.val / n < k / n := by
            by_contra hge
            have hge' : k / n ≤ t.val / n := by omega
            have := Nat.mul_le_mul_left n hge'
            rw [Nat.mul_comm] at hlt_last
            omega
          have hq1_le : t.val / n + 1 ≤ k / n := by omega
          have := Nat.mul_le_mul_right n hq1_le
          rw [Nat.mul_comm] at hdiv
          omega
        · intro t ht
          have hmod : t.val % n = pj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
          have hdiv_t := Nat.div_add_mod t.val n
          rw [Nat.mul_comm] at hdiv_t
          rw [Nat.add_one_mul]
          omega
    · -- Subcase 2: `pj < k % n ≤ pi`, so `card j = k / n + 1` and `card i = k / n`
      refine ⟨?_, rrChoresPick W hn σ S tLast, Finset.mem_image_of_mem _ htLast_mem, ?_⟩
      · rw [bundleVal_roundRobinChores, bundleVal_roundRobinChores]
        refine hmap_le i j (rrChoresTurns n σ k i) (fun t ht => (Finset.mem_filter.mp ht).2)
          (fun t => t.val / n + 1) ?_ (fun _ _ _ _ h => by omega) ?_
        · intro t ht
          have hmod : t.val % n = pi := (Finset.mem_filter.mp ht).2
          have hdiv_t := Nat.div_add_mod t.val n
          have hq_lt : t.val / n < k / n := by
            by_contra hge
            have hge' : k / n ≤ t.val / n := by omega
            have := Nat.mul_le_mul_left n hge'
            omega
          have hq1_le : t.val / n + 1 ≤ k / n := by omega
          have := Nat.mul_le_mul_right n hq1_le
          rw [Nat.mul_comm] at hdiv
          omega
        · intro t ht
          have hmod : t.val % n = pi := (Finset.mem_filter.mp ht).2
          have hdiv_t := Nat.div_add_mod t.val n
          rw [Nat.mul_comm] at hdiv_t
          rw [Nat.add_one_mul]
          omega
      · rw [hsdiff, bundleVal_roundRobinChores, AdditiveValuation.bundleVal,
          Finset.sum_image fun _ _ _ _ h => rrChoresPick_injective W hn σ S h]
        refine hmap_le j i (rrChoresTurns n σ k j \ {tLast})
          (fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2)
          (fun t => t.val / n) ?_ (fun _ _ _ _ h => h) ?_
        · intro t ht
          obtain ⟨ht_mem, ht_ne⟩ := Finset.mem_sdiff.mp ht
          have hmod : t.val % n = pj := (Finset.mem_filter.mp ht_mem).2
          have hdiv_t := Nat.div_add_mod t.val n
          have hle_last : t.val ≤ tLast.val := Finset.le_max' _ t ht_mem
          have hne_last : t.val ≠ tLast.val := fun h =>
            Finset.notMem_singleton.mp ht_ne (Fin.ext h)
          have hlt_last : t.val < (k / n) * n + pj := by omega
          have hq_lt : t.val / n < k / n := by
            by_contra hge
            have hge' : k / n ≤ t.val / n := by omega
            have := Nat.mul_le_mul_left n hge'
            rw [Nat.mul_comm] at hlt_last
            omega
          have hq1_le : t.val / n + 1 ≤ k / n := by omega
          have := Nat.mul_le_mul_right n hq1_le
          rw [Nat.add_one_mul] at this
          rw [Nat.mul_comm] at hdiv
          omega
        · intro t ht
          have hmod : t.val % n = pj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
          have hdiv_t := Nat.div_add_mod t.val n
          rw [Nat.mul_comm] at hdiv_t
          omega
  · -- `k % n ≤ pj`; since `lastRound j > 0`, we must have `0 < k / n` and `k % n ≤ pi < pj`
    have hQ : 0 < k / n := by
      by_contra h0
      rw [hrj, ite_eq_right hjm, ite_eq_right h0] at hrj_pos
      omega
    have him : ¬ pi < k % n := by
      intro hlt
      rw [hri, hrj, ite_eq_left hlt, ite_eq_right hjm, ite_eq_left hQ] at hr
      have hmul : (k / n - 1) * n + n = (k / n) * n := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hQ]
      omega
    have hpipj : pi < pj := by
      simp only [hri, hrj, ite_eq_right him, ite_eq_right hjm, ite_eq_left hQ] at hr
      omega
    have htLast_val : tLast.val = (k / n - 1) * n + pj := by
      have h1 : lastRound n σ k j = tLast.val + 1 := by simp [lastRound, dite_eq_left hj_ne, tLast]
      have h2 : lastRound n σ k j = (k / n - 1) * n + pj + 1 := by
        simpa [hjm, hQ] using hrj
      omega
    refine ⟨?_, rrChoresPick W hn σ S tLast, Finset.mem_image_of_mem _ htLast_mem, ?_⟩
    · rw [bundleVal_roundRobinChores, bundleVal_roundRobinChores]
      refine hmap_le i j (rrChoresTurns n σ k i) (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun t => t.val / n) ?_ (fun _ _ _ _ h => h) ?_
      · intro t ht
        have hmod : t.val % n = pi := (Finset.mem_filter.mp ht).2
        have hdiv_t := Nat.div_add_mod t.val n
        have hq_lt : t.val / n < k / n := by
          by_contra hge
          have hge' : k / n ≤ t.val / n := by omega
          have := Nat.mul_le_mul_left n hge'
          omega
        have hq1_le : t.val / n + 1 ≤ k / n := by omega
        have := Nat.mul_le_mul_right n hq1_le
        rw [Nat.add_one_mul] at this
        rw [Nat.mul_comm] at hdiv
        omega
      · intro t ht
        have hmod : t.val % n = pi := (Finset.mem_filter.mp ht).2
        have hdiv_t := Nat.div_add_mod t.val n
        rw [Nat.mul_comm] at hdiv_t
        omega
    · rw [hsdiff, bundleVal_roundRobinChores, AdditiveValuation.bundleVal,
        Finset.sum_image fun _ _ _ _ h => rrChoresPick_injective W hn σ S h]
      refine hmap_le j i (rrChoresTurns n σ k j \ {tLast})
        (fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2)
        (fun t => t.val / n + 1) ?_ (fun _ _ _ _ h => by omega) ?_
      · intro t ht
        obtain ⟨ht_mem, ht_ne⟩ := Finset.mem_sdiff.mp ht
        have hmod : t.val % n = pj := (Finset.mem_filter.mp ht_mem).2
        have hdiv_t := Nat.div_add_mod t.val n
        have hle_last : t.val ≤ tLast.val := Finset.le_max' _ t ht_mem
        have hne_last : t.val ≠ tLast.val := fun h =>
          Finset.notMem_singleton.mp ht_ne (Fin.ext h)
        have hlt_last : t.val < (k / n - 1) * n + pj := by omega
        have hq_lt : t.val / n < k / n - 1 := by
          by_contra hge
          have hge' : k / n - 1 ≤ t.val / n := by omega
          have := Nat.mul_le_mul_left n hge'
          rw [Nat.mul_comm] at hlt_last
          omega
        have hq2_le : t.val / n + 2 ≤ k / n := by omega
        have := Nat.mul_le_mul_right n hq2_le
        rw [show (t.val / n + 2) * n = (t.val / n + 1) * n + n by rw [Nat.add_one_mul]] at this
        rw [Nat.mul_comm] at hdiv
        omega
      · intro t ht
        have hmod : t.val % n = pj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
        have hdiv_t := Nat.div_add_mod t.val n
        rw [Nat.mul_comm] at hdiv_t
        rw [Nat.add_one_mul]
        omega

end LemmaEF1

/-! ### 3-agent ordering achieving any desired last-round order -/

section ThreeAgentOrdering

/-- Cyclic shift on `Fin 3` by `s` positions. -/
private def fin3Shift (s : ℕ) : Equiv.Perm (Fin 3) where
  toFun p := ⟨(p.val + s) % 3, Nat.mod_lt _ (by omega)⟩
  invFun p := ⟨(p.val + (3 - s % 3)) % 3, Nat.mod_lt _ (by omega)⟩
  left_inv p := Fin.ext (by dsimp only; omega)
  right_inv p := Fin.ext (by dsimp only; omega)

/-- Given a desired ordering `π : Equiv.Perm (Fin 3)` of the three agents and `k` chores, returns
the Round-Robin ordering `σ : Equiv.Perm (Fin 3)` achieving
`lastRound (π 0) < lastRound (π 1) < lastRound (π 2)` whenever `2 ≤ k` (used in Cases 3-1 and 3-2
of Algorithm 3). -/
def orderForLastRounds (k : ℕ) (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  (fin3Shift ((3 - k % 3) % 3)).trans π

/-- Whenever `2 ≤ k`, `orderForLastRounds k π` produces strictly increasing last rounds
`r_{π 0} < r_{π 1} < r_{π 2}`. -/
theorem orderForLastRounds_spec {k : ℕ} (hk : 2 ≤ k) (π : Equiv.Perm (Fin 3)) :
    let σ := orderForLastRounds k π
    lastRound 3 σ k (π 0) < lastRound 3 σ k (π 1) ∧
      lastRound 3 σ k (π 1) < lastRound 3 σ k (π 2) := by
  dsimp only
  have h0 := lastRound_eq 3 (by omega) (orderForLastRounds k π) k (π 0)
  have h1 := lastRound_eq 3 (by omega) (orderForLastRounds k π) k (π 1)
  have h2 := lastRound_eq 3 (by omega) (orderForLastRounds k π) k (π 2)
  have hsymm : ∀ x : Fin 3,
      ((orderForLastRounds k π).symm (π x)).val = (x.val + k % 3) % 3 := by
    intro x
    simp only [orderForLastRounds, Equiv.symm_trans_apply, Equiv.symm_apply_apply, fin3Shift,
      Equiv.coe_fn_symm_mk]
    omega
  rw [hsymm 0] at h0
  rw [hsymm 1] at h1
  rw [hsymm 2] at h2
  rw [h0, h1, h2]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have hQ : 0 < k / 3 := by omega
    simp [hm, hQ]
  · have hQ : 0 < k / 3 := by omega
    have h0' : (0 + 1) % 3 = 1 := rfl
    have h1' : (1 + 1) % 3 = 2 := rfl
    have h2' : (2 + 1) % 3 = 0 := rfl
    simp only [hm, Fin.val_zero, Fin.val_one, Fin.val_two, h0', h1', h2', hQ,
      lt_self_iff_false, ↓reduceIte, show ¬ (2 : ℕ) < 1 by omega, show (0 : ℕ) < 1 by omega]
    omega
  · have h0' : (0 + 2) % 3 = 2 := rfl
    have h1' : (1 + 2) % 3 = 0 := rfl
    have h2' : (2 + 2) % 3 = 1 := rfl
    by_cases hQ : 0 < k / 3
    · simp only [hm, Fin.val_zero, Fin.val_one, Fin.val_two, h0', h1', h2', hQ,
        lt_self_iff_false, ↓reduceIte, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega]
      omega
    · simp only [hm, Fin.val_zero, Fin.val_one, Fin.val_two, h0', h1', h2', hQ,
        lt_self_iff_false, ↓reduceIte, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega]
      omega

end ThreeAgentOrdering

end Papers.arxiv_2305_04168
