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
public import Papers.arxiv_2305_04168.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic

/-!
# EFX Allocations with at Most `2n` Chores (`arXiv:2305.04168`, Section 3)

This module formalizes Section 3 of Kobayashi, Mahara, and Sakamoto,
*EFX Allocations for Indivisible Chores: Matching-Based Approach* (`arXiv:2305.04168`):
Algorithm 1, the inductive invariant Claim 3.2,
and Theorem 3.1 (`\label{thm:2n}` / Result 1.1 `\label{res:1}`).

## Main definitions

* `Papers.arxiv_2305_04168.alg1Rem`, `alg1Held`, `alg1Init`, `alg1Round`:
  the three phases of Algorithm 1.
* `Papers.arxiv_2305_04168.alg1`, `alg1Timed`:
  computable Algorithm 1 returning a complete EFX allocation when `m ≤ 2 * n`, together with
  its `TimeM ℕ`-instrumented version.

## Main results

* `Papers.arxiv_2305_04168.claim_induction`: Claim 3.2, maintaining
  a perfect matching `X^t` in `G_{A^t}` with `|A^t_{X^t(i)}| = 1` for all `i ≥ t`.
* `Papers.arxiv_2305_04168.alg1_isComplete_and_isChoreEFX`,
  `exists_isChoreEFX_of_le_two_mul`, `alg1Timed_spec`:
  Theorem 3.1 and Result 1.1.
-/

public section

namespace Papers.arxiv_2305_04168

open Cslib.Algorithms.Lean
open Cslib.Circuits.BipartiteMatching
open Cslib.GameTheory.FairDivision.Indivisible

section Algorithm1Phases

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-! ### Phase 1: reverse-order holding loop (`for i = l, l-1, …, 1`) -/

/-- Remaining set of chores after `k` steps of the first for-loop of Algorithm 1,
where step `k` (`0 ≤ k < m - n`) lets agent `(m - n) - 1 - k` pick its minimum-cost remaining
chore. -/
def alg1Rem (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) : ℕ → Finset (Fin m)
  | 0 => Finset.univ
  | k + 1 =>
    if hk : k < m - n then
      if hne : (alg1Rem W hm k).Nonempty then
        let i : Fin n := ⟨m - n - 1 - k, by omega⟩
        (alg1Rem W hm k).erase (minChore W i (alg1Rem W hm k) hne)
      else ∅
    else alg1Rem W hm k

private theorem card_alg1Rem (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    ∀ k ≤ m - n, (alg1Rem W hm k).card = m - k
  | 0, _ => by simp [alg1Rem]
  | k + 1, hk => by
    have ih := card_alg1Rem W hm k (by omega)
    have hlt : k < m - n := by omega
    have hne : (alg1Rem W hm k).Nonempty := Finset.card_pos.mp (by omega)
    simp only [alg1Rem, dite_eq_left hlt, dite_eq_left hne]
    rw [Finset.card_erase_of_mem (minChore_mem W _ _ hne), ih]
    omega

private theorem alg1Rem_nonempty (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    {k : ℕ} (hk : k < m - n) : (alg1Rem W hm k).Nonempty :=
  Finset.card_pos.mp (by have := card_alg1Rem W hm k hk.le; omega)

private theorem alg1Rem_antitone (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    ∀ {a b : ℕ}, a ≤ b → alg1Rem W hm b ⊆ alg1Rem W hm a := by
  intro a b hab
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    simp only [alg1Rem]
    split_ifs
    · exact (Finset.erase_subset _ _).trans ih
    · exact Finset.empty_subset _
    · exact ih

/-- The chore `e_i` held by agent `i` (`0 ≤ i < m - n`) in the first for-loop of Algorithm 1. -/
def alg1Held (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) (i : Fin (m - n)) : Fin m :=
  let k := m - n - 1 - i.val
  have hk : k < m - n := by omega
  minChore W ⟨i.val, by omega⟩ (alg1Rem W hm k) (alg1Rem_nonempty W hm hk)

private theorem alg1Held_mem_rem (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    (i : Fin (m - n)) :
    alg1Held W hm i ∈ alg1Rem W hm (m - n - 1 - i.val) :=
  minChore_mem W ⟨i.val, by omega⟩ _ (alg1Rem_nonempty W hm (by omega))

private theorem alg1Held_notMem_rem_succ (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    (i : Fin (m - n)) :
    alg1Held W hm i ∉ alg1Rem W hm (m - n - 1 - i.val + 1) := by
  have hk : m - n - 1 - i.val < m - n := by omega
  have hne := alg1Rem_nonempty W hm hk
  have hidx : (⟨m - n - 1 - (m - n - 1 - i.val), by omega⟩ : Fin n) = ⟨i.val, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  simp only [alg1Rem, dite_eq_left hk, dite_eq_left hne, hidx]
  exact Finset.notMem_erase _ _

private theorem alg1Held_le_of_mem_rem (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    (i : Fin (m - n)) {e' : Fin m} (he' : e' ∈ alg1Rem W hm (m - n - 1 - i.val)) :
    W.weight ⟨i.val, by omega⟩ (alg1Held W hm i) ≤ W.weight ⟨i.val, by omega⟩ e' :=
  minChore_le W ⟨i.val, by omega⟩ (alg1Rem_nonempty W hm (by omega)) he'

private theorem alg1Rem_step_eq (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    (i : Fin (m - n)) :
    insert (alg1Held W hm i) (alg1Rem W hm (m - n - 1 - i.val + 1)) =
      alg1Rem W hm (m - n - 1 - i.val) := by
  have hk : m - n - 1 - i.val < m - n := by omega
  have hne := alg1Rem_nonempty W hm hk
  have hidx : (⟨m - n - 1 - (m - n - 1 - i.val), by omega⟩ : Fin n) = ⟨i.val, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  simp only [alg1Rem, dite_eq_left hk, dite_eq_left hne, hidx]
  exact Finset.insert_erase (alg1Held_mem_rem W hm i)

/-- The set of chores allocated after `t` rounds (`0 ≤ t ≤ m - n`) of the third for-loop of
Algorithm 1: the `min m n` initial chores plus `e_0, …, e_{t-1}`. -/
def alg1AllocatedSet (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) (t : ℕ) : Finset (Fin m) :=
  alg1Rem W hm (m - n - t)

private theorem alg1AllocatedSet_zero (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    alg1AllocatedSet W hm 0 = alg1Rem W hm (m - n) := rfl

private theorem alg1AllocatedSet_full (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    alg1AllocatedSet W hm (m - n) = Finset.univ := by
  simp [alg1AllocatedSet, alg1Rem]

private theorem alg1AllocatedSet_succ (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    {t : ℕ} (ht : t < m - n) :
    insert (alg1Held W hm ⟨t, ht⟩) (alg1AllocatedSet W hm t) = alg1AllocatedSet W hm (t + 1) := by
  have h1 : m - n - t = m - n - 1 - t + 1 := by omega
  have h2 : m - n - (t + 1) = m - n - 1 - t := by omega
  simp only [alg1AllocatedSet, h1, h2]
  exact alg1Rem_step_eq W hm ⟨t, ht⟩

private theorem alg1Held_notMem_allocatedSet (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    {t : ℕ} (ht : t < m - n) :
    alg1Held W hm ⟨t, ht⟩ ∉ alg1AllocatedSet W hm t := by
  have h1 : m - n - t = m - n - 1 - t + 1 := by omega
  simp only [alg1AllocatedSet, h1]
  exact alg1Held_notMem_rem_succ W hm ⟨t, ht⟩

private theorem alg1Held_le_of_mem_allocatedSet (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    {t : ℕ} (ht : t < m - n) {e' : Fin m} (he' : e' ∈ alg1AllocatedSet W hm t) :
    W.weight ⟨t, by omega⟩ (alg1Held W hm ⟨t, ht⟩) ≤ W.weight ⟨t, by omega⟩ e' := by
  have hsub : alg1AllocatedSet W hm t ⊆ alg1Rem W hm (m - n - 1 - t) :=
    alg1Rem_antitone W hm (by omega)
  exact alg1Held_le_of_mem_rem W hm ⟨t, ht⟩ (hsub he')

/-! ### Phase 2: singleton distribution (`for u ∈ U`) -/

/-- Canonical computable list of elements of a `Finset (Fin m)`. -/
private def finsetList (S : Finset (Fin m)) : List (Fin m) :=
  (List.finRange m).filter (fun e => decide (e ∈ S))

private theorem finsetList_nodup (S : Finset (Fin m)) : (finsetList S).Nodup :=
  (List.nodup_finRange m).filter _

private theorem mem_finsetList {S : Finset (Fin m)} {e : Fin m} :
    e ∈ finsetList S ↔ e ∈ S := by
  simp [finsetList]

private theorem finsetList_length (S : Finset (Fin m)) : (finsetList S).length = S.card := by
  have hto : (finsetList S).toFinset = S := by
    ext e
    simp [mem_finsetList]
  rw [← List.toFinset_card_of_nodup (finsetList_nodup S), hto]

/-- Allocation `A^0` produced by the second for-loop of Algorithm 1: distributes
the remaining `min m n` chores from `alg1Rem W hm (m - n)` at most one per slot `u ∈ U`. -/
def alg1Init (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) : BundleAllocation n m :=
  let L := finsetList (alg1Rem W hm (m - n))
  { bundle := fun u => if h : u.val < L.length then {L[u.val]} else ∅
    pairwiseDisjoint := fun u v huv => by
      dsimp only
      split_ifs with hu hv
      · refine Finset.disjoint_singleton.mpr fun hEq => huv ?_
        exact Fin.ext ((List.Nodup.getElem_inj_iff (finsetList_nodup _)).mp hEq)
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _ }

private theorem alg1Init_allocatedGoods (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    (alg1Init W hm).allocatedGoods = alg1Rem W hm (m - n) := by
  let L := finsetList (alg1Rem W hm (m - n))
  have hlen_eq : L.length = (alg1Rem W hm (m - n)).card := finsetList_length _
  have hlen : L.length ≤ n := by
    rw [hlen_eq, card_alg1Rem W hm (m - n) le_rfl]
    omega
  ext e
  simp only [BundleAllocation.mem_allocatedGoods, alg1Init]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with hlt
    · rw [Finset.mem_singleton.mp hu]
      exact mem_finsetList.mp (List.getElem_mem hlt)
    · exact absurd hu (Finset.notMem_empty _)
  · intro he
    have heL : e ∈ L := mem_finsetList.mpr he
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp heL
    refine ⟨⟨idx, lt_of_lt_of_le hidx hlen⟩, ?_⟩
    dsimp only
    rw [dite_eq_left hidx]
    exact Finset.mem_singleton_self _

private theorem alg1Init_card_le_one (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) (u : Fin n) :
    ((alg1Init W hm).bundle u).card ≤ 1 := by
  simp only [alg1Init]
  split_ifs <;> simp

private theorem alg1Init_card_eq_one (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    (hgt : n < m) (u : Fin n) :
    ((alg1Init W hm).bundle u).card = 1 := by
  have hlen : (finsetList (alg1Rem W hm (m - n))).length = n := by
    rw [finsetList_length, card_alg1Rem W hm (m - n) le_rfl]
    omega
  have hu : u.val < (finsetList (alg1Rem W hm (m - n))).length := by omega
  change (if h : u.val < (finsetList (alg1Rem W hm (m - n))).length then
    {(finsetList (alg1Rem W hm (m - n)))[u.val]} else (∅ : Finset (Fin m))).card = 1
  rw [dite_eq_left hu, Finset.card_singleton]

end Algorithm1Phases

section Algorithm1Main

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-! ### Phase 3: forward insertion loop (`for i = 1, 2, …, l`) -/

/-- Allocation `A^t` immediately after round `t` (`0 ≤ t ≤ m - n`) of the third for-loop of
Algorithm 1, packaged with its allocated-chore invariant. -/
def alg1RoundAux (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    ∀ t : ℕ, t ≤ m - n → { A : BundleAllocation n m // A.allocatedGoods = alg1AllocatedSet W hm t }
  | 0, _ => ⟨alg1Init W hm, alg1Init_allocatedGoods W hm⟩
  | t + 1, ht =>
    let prev := alg1RoundAux W hm t (by omega)
    have ht_lt : t < m - n := by omega
    have hn : 0 < n := by omega
    let i : Fin n := ⟨t, by omega⟩
    let u_i := minCostBundle W.toMonotoneValuation hn prev.1 i
    have hnot : alg1Held W hm ⟨t, ht_lt⟩ ∉ prev.1.allocatedGoods := by
      rw [prev.2]
      exact alg1Held_notMem_allocatedSet W hm ht_lt
    ⟨prev.1.giveGood u_i (alg1Held W hm ⟨t, ht_lt⟩) hnot, by
      rw [BundleAllocation.allocatedGoods_giveGood, prev.2]
      exact alg1AllocatedSet_succ W hm ht_lt⟩

/-- Allocation `A^t` immediately after round `t` (`0 ≤ t ≤ m - n`) of Algorithm 1. -/
def alg1Round (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) (t : ℕ) (ht : t ≤ m - n) :
    BundleAllocation n m :=
  (alg1RoundAux W hm t ht).1

private theorem alg1Round_allocatedGoods (W : AdditiveValuation n m R) (hm : m ≤ 2 * n)
    (t : ℕ) (ht : t ≤ m - n) :
    (alg1Round W hm t ht).allocatedGoods = alg1AllocatedSet W hm t :=
  (alg1RoundAux W hm t ht).2

/-! ### Claim 3.2 -/

/-- **Claim 3.2** (`\label{cl:induction}`, condition `\label{cond:01}`): when `n < m ≤ 2n`, for
every round `t ∈ {0, …, m - n}` of Algorithm 1 there exists a perfect matching `X^t` in `G_{A^t}`
such that `|A^t_{X^t(i)}| = 1` for every agent `i` with `t ≤ i`. -/
theorem claim_induction (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) (hgt : n < m) :
    ∀ (t : ℕ) (ht : t ≤ m - n),
      ∃ X : Equiv.Perm (Fin n),
        (∀ i : Fin n, efxEdge W.toMonotoneValuation (alg1Round W hm t ht) i (X i)) ∧
        (∀ i : Fin n, t ≤ i.val → ((alg1Round W hm t ht).bundle (X i)).card = 1)
  | 0, _ => by
    refine ⟨Equiv.refl (Fin n), ?_, ?_⟩
    · intro i
      exact efxEdge_of_card_le_one W.toMonotoneValuation (alg1Init_card_le_one W hm i) i
    · intro i _
      exact alg1Init_card_eq_one W hm hgt i
  | t + 1, ht => by
    have ht_lt : t < m - n := by omega
    have hn : 0 < n := by omega
    obtain ⟨X, hX_edge, hX_card⟩ := claim_induction W hm hgt t (by omega)
    let A := alg1Round W hm t (by omega)
    let a : Fin n := ⟨t, by omega⟩
    let u_a := minCostBundle W.toMonotoneValuation hn A a
    let e_a := alg1Held W hm ⟨t, ht_lt⟩
    have he_not : e_a ∉ A.allocatedGoods := by
      rw [alg1Round_allocatedGoods]
      exact alg1Held_notMem_allocatedSet W hm ht_lt
    have hA'_eq : alg1Round W hm (t + 1) ht = A.giveGood u_a e_a he_not := rfl
    have hmin_chore : ∀ e' ∈ A.allocatedGoods, W.weight a e_a ≤ W.weight a e' := by
      intro e' he'
      rw [alg1Round_allocatedGoods] at he'
      exact alg1Held_le_of_mem_allocatedSet W hm ht_lt he'
    have hmin_edge : efxMinEdge W.toMonotoneValuation A a u_a :=
      efxMinEdge_minCostBundle W.toMonotoneValuation hn A a
    obtain ⟨hself_edge, hother_edge⟩ := lemma_basic W he_not hmin_chore hmin_edge
    rw [hA'_eq]
    by_cases hcase : X a = u_a
    · -- Case 1: `(t+1, u_{t+1}) ∈ X^t`
      refine ⟨X, fun j => ?_, fun i hi => ?_⟩
      · by_cases hja : j = a
        · subst hja
          rwa [hcase]
        · exact hother_edge j (X j) (hcase ▸ X.injective.ne hja) (hX_edge j)
      · have hia : i ≠ a := fun h => by subst h; simp [a] at hi
        rw [BundleAllocation.giveGood_bundle_of_ne A e_a he_not (hcase ▸ X.injective.ne hia)]
        exact hX_card i (by omega)
    · -- Case 2: `(t+1, u_{t+1}) ∉ X^t`, swap edges of `a` and `k = X⁻¹(u_a)`
      let k : Fin n := X.symm u_a
      have hXk : X k = u_a := Equiv.apply_symm_apply X u_a
      have hka : k ≠ a := fun h => hcase (h ▸ hXk)
      have hXa_ne : X a ≠ u_a := hcase
      let X' : Equiv.Perm (Fin n) := (Equiv.swap a k).trans X
      have hXa_card : ((A.giveGood u_a e_a he_not).bundle (X a)).card = 1 := by
        rw [BundleAllocation.giveGood_bundle_of_ne A e_a he_not hXa_ne]
        exact hX_card a (le_refl t)
      refine ⟨X', fun j => ?_, fun i hi => ?_⟩
      · by_cases hja : j = a
        · subst hja
          simpa [X', hXk] using hself_edge
        · by_cases hjk : j = k
          · subst hjk
            have hX'k : X' k = X a := by simp [X']
            rw [hX'k]
            exact efxEdge_of_card_le_one W.toMonotoneValuation (by omega) k
          · have hX'j : X' j = X j := by simp [X', Equiv.swap_apply_of_ne_of_ne hja hjk]
            rw [hX'j]
            exact hother_edge j (X j) (hXk ▸ X.injective.ne hjk) (hX_edge j)
      · have hia : i ≠ a := fun h => by subst h; simp [a] at hi
        by_cases hik : i = k
        · subst hik
          simpa [X'] using hXa_card
        · have hX'i : X' i = X i := by simp [X', Equiv.swap_apply_of_ne_of_ne hia hik]
          rw [hX'i, BundleAllocation.giveGood_bundle_of_ne A e_a he_not
            (hXk ▸ X.injective.ne hik)]
          exact hX_card i (by omega)

/-! ### Algorithm 1 and Theorem 3.1 -/

/-- **Algorithm 1**: computes a complete EFX allocation of `m ≤ 2n` chores
under additive nonnegative costs via `alg1Round` and `efxFromMatching`. -/
def alg1 (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) : BundleAllocation n m :=
  efxFromMatching W.toMonotoneValuation (alg1Round W hm (m - n) le_rfl)

/-- After all `m - n` rounds of Algorithm 1, the EFX-graph `G_{A^l}` has a perfect matching. -/
theorem alg1Round_hasPerfectMatching (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    HasPerfectMatching (efxGraph W.toMonotoneValuation (alg1Round W hm (m - n) le_rfl)) := by
  by_cases hgt : n < m
  · obtain ⟨X, hX, _⟩ := claim_induction W hm hgt (m - n) le_rfl
    exact ⟨X, fun i => (efxGraph_eq_true_iff _ _ i _).mpr (hX i)⟩
  · have hzero : m - n = 0 := by omega
    have hEq : alg1Round W hm (m - n) le_rfl = alg1Init W hm := by
      have h : ∀ (k : ℕ) (hk : k ≤ m - n), k = 0 → alg1Round W hm k hk = alg1Init W hm := by
        rintro k hk rfl
        rfl
      exact h (m - n) le_rfl hzero
    refine ⟨Equiv.refl (Fin n), fun i => (efxGraph_eq_true_iff _ _ i _).mpr ?_⟩
    rw [hEq]
    exact efxEdge_of_card_le_one W.toMonotoneValuation (alg1Init_card_le_one W hm i) i

/-- **Theorem 3.1 (algorithm correctness)**: for any additive cost profile
with `m ≤ 2n`, `alg1 W hm` returns a complete EFX allocation. -/
theorem alg1_isComplete_and_isChoreEFX (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    (alg1 W hm).IsComplete ∧ IsChoreEFX W.toMonotoneValuation (alg1 W hm) := by
  have hpm := alg1Round_hasPerfectMatching W hm
  refine ⟨?_, isChoreEFX_efxFromMatching W.toMonotoneValuation hpm⟩
  rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ, alg1,
    efxFromMatching_allocatedGoods, alg1Round_allocatedGoods, alg1AllocatedSet_full]

/-- **Theorem 3.1 / Result 1.1 (existence)**: whenever
`m ≤ 2n` and each agent has an additive nonnegative cost function, a complete EFX allocation of
chores exists. -/
theorem exists_isChoreEFX_of_le_two_mul (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ IsChoreEFX W.toMonotoneValuation A :=
  ⟨alg1 W hm, alg1_isComplete_and_isChoreEFX W hm⟩

/-- Timed version of Algorithm 1 in `TimeM ℕ`:
charges `(m - n) * m` for Loop 1, `n` for Loop 2, `(m - n) * (n * m + n)` for Loop 3,
and `efxFromMatchingTimed` for building `G_A`, finding a perfect matching, and relabeling. -/
def alg1Timed (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    TimeM ℕ (BundleAllocation n m) :=
  let final := efxFromMatchingTimed W.toMonotoneValuation (alg1Round W hm (m - n) le_rfl)
  ⟨final.ret, (m - n) * m + n + (m - n) * (n * m + n) + final.time⟩

/-- **Theorem 3.1 (algorithmic + polynomial time)**:
`alg1Timed W hm` returns a complete EFX allocation in time bounded by an explicit polynomial in
`(n, m)` in the arithmetic/comparison model backed by `bipartiteMatching`. -/
theorem alg1Timed_spec (W : AdditiveValuation n m R) (hm : m ≤ 2 * n) :
    let res := alg1Timed W hm
    res.ret.IsComplete ∧
      IsChoreEFX W.toMonotoneValuation res.ret ∧
      res.time ≤
        (m - n) * m + n + (m - n) * (n * m + n) +
          (n * n * (m + n) +
            (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n) + n) := by
  have hpm := alg1Round_hasPerfectMatching W hm
  have hspec := efxFromMatchingTimed_spec W.toMonotoneValuation hpm
  have hret : (alg1Timed W hm).ret = alg1 W hm := efxFromMatchingTimed_ret _ _
  refine ⟨hret ▸ (alg1_isComplete_and_isChoreEFX W hm).1,
    hret ▸ (alg1_isComplete_and_isChoreEFX W hm).2, ?_⟩
  dsimp only [alg1Timed]
  have htime := hspec.2.2
  omega

end Algorithm1Main

end Papers.arxiv_2305_04168
