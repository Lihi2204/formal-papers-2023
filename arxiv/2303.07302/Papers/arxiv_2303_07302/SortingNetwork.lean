module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Even Transposition Block Sorting Network

This module formalizes the depth-`m` Linear Nearest Neighbour (LNN) odd-even transposition
sorting network used both in Kutin et al.'s algorithm (`p = 1`, Section 2.2) and in the block
generalization (`p ≥ 1`, Section 3 and Algorithm 1 `SortLabels`, `main.tex:625-643`).

## Main definitions

- `blockStep`: one parallel round (even or odd parity `r % 2`) of adjacent block
  compare-exchange operations on `m` blocks of size `p`.
- `blockSort`: `m` rounds of `blockStep`.
- `permStep` / `permSort`: the single-element specialization (`p = 1`) for sorting permutations
  of `Fin m` (used in Step 2 of both Kutin's algorithm and the block algorithm).

## Main results

- `blockSort_eq_blockFinset`: after `m` alternating odd-even rounds, any partition of `Fin (m * p)`
  into `m` blocks of size `p` is block-sorted (`L i = {x | i * p ≤ x < (i + 1) * p}`).
- `permSort_eq_id`: after `m` alternating odd-even rounds, any bijection `Fin m → Fin m` is
  sorted to the identity.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Partial-Sum Tropical Recurrence (0-1 Principle for Block Odd-Even Sort) -/

/-- One round of the odd-even partial-sum recurrence on `0, ..., m` with block capacity `p`
and round index `r`: interior cut `k` (`0 < k < m`) with `(k + r) % 2 = 1` updates to
`min (S (k - 1) + p) (S (k + 1))`. -/
def partialSumStep (m p r : ℕ) (S : ℕ → ℕ) (k : ℕ) : ℕ :=
  if 0 < k ∧ k < m ∧ (k + r) % 2 = 1 then min (S (k - 1) + p) (S (k + 1)) else S k

/-- `r` rounds of `partialSumStep` starting from round `0`. -/
def partialSumRun (m p : ℕ) (S : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => S
  | r + 1 => partialSumStep m p r (partialSumRun m p S r)

private theorem partialSumStep_mono {m p r : ℕ} {S₁ S₂ : ℕ → ℕ}
    (h : ∀ k ≤ m, S₁ k ≤ S₂ k) :
    ∀ k ≤ m, partialSumStep m p r S₁ k ≤ partialSumStep m p r S₂ k := by
  intro k hk
  unfold partialSumStep
  split_ifs with hc
  · exact min_le_min (Nat.add_le_add_right (h (k - 1) (by omega)) p) (h (k + 1) (by omega))
  · exact h k hk

private theorem partialSumRun_mono {m p : ℕ} {S₁ S₂ : ℕ → ℕ}
    (h : ∀ k ≤ m, S₁ k ≤ S₂ k) (r : ℕ) :
    ∀ k ≤ m, partialSumRun m p S₁ r k ≤ partialSumRun m p S₂ r k := by
  induction r with
  | zero => exact h
  | succ r ih => exact partialSumStep_mono ih

private theorem partialSumStep_scale (m p r : ℕ) (u : ℕ → ℕ) (k : ℕ) :
    partialSumStep m p r (fun j ↦ p * u j) k = p * partialSumStep m 1 r u k := by
  unfold partialSumStep
  split_ifs with hc
  · rw [← Nat.mul_add_one, Nat.mul_min_mul_left]
  · rfl

private theorem partialSumRun_scale (m p : ℕ) (u : ℕ → ℕ) (r k : ℕ) :
    partialSumRun m p (fun j ↦ p * u j) r k = p * partialSumRun m 1 u r k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [partialSumRun]
    have hfn : partialSumRun m p (fun j ↦ p * u j) r = fun j ↦ p * partialSumRun m 1 u r j :=
      funext ih
    rw [hfn, partialSumStep_scale]

/-- Lower bound function for the unit-capacity worst-case partial-sum trajectory. -/
private def lowerWave (m t r k : ℕ) : ℕ :=
  min (min k t) ((k + r + t + (if (k + r) % 2 = 0 then 1 else 0) - m) / 2)

private theorem partialSumRun_unit_ge_lowerWave (m t : ℕ) :
    ∀ r k, k ≤ m →
      lowerWave m t r k ≤ partialSumRun m 1 (fun j ↦ j + t - m) r k := by
  have hm_val : ∀ r', partialSumRun m 1 (fun j ↦ j + t - m) r' m = t := by
    intro r'
    induction r' with
    | zero => simp only [partialSumRun]; omega
    | succ r' ih' =>
      simp only [partialSumRun, partialSumStep]
      simp [ih']
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [partialSumRun, lowerWave]
    have h1 : (k + 0 + t + (if (k + 0) % 2 = 0 then 1 else 0) - m) / 2 ≤ k + t - m := by
      split_ifs <;> omega
    exact le_trans (min_le_right _ _) h1
  | succ r ih =>
    intro k hk
    simp only [partialSumRun, partialSumStep]
    split_ifs with hc
    · rcases hc with ⟨hkpos, hklt, hpar⟩
      have hL := ih (k - 1) (by omega)
      have hR := ih (k + 1) (by omega)
      have hL' : lowerWave m t (r + 1) k ≤ lowerWave m t r (k - 1) + 1 := by
        simp only [lowerWave]
        have hpar1 : (k - 1 + r) % 2 = 0 := by omega
        have hpar2 : (k + (r + 1)) % 2 = 0 := by omega
        simp only [hpar1, hpar2, ↓reduceIte]
        omega
      have hR' : lowerWave m t (r + 1) k ≤ lowerWave m t r (k + 1) := by
        simp only [lowerWave]
        have hpar1 : (k + 1 + r) % 2 = 0 := by omega
        have hpar2 : (k + (r + 1)) % 2 = 0 := by omega
        simp only [hpar1, hpar2, ↓reduceIte]
        omega
      exact le_min (le_trans hL' (Nat.add_le_add_right hL 1)) (le_trans hR' hR)
    · have hself := ih k hk
      by_cases h0 : k = 0
      · subst h0; simp [lowerWave]
      · by_cases hm : k = m
        · rw [hm, hm_val r]
          simp only [lowerWave]
          exact le_trans (min_le_left _ _) (min_le_right _ _)
        · have hpar0 : (k + r) % 2 = 0 := by omega
          have hpar1 : (k + (r + 1)) % 2 = 1 := by omega
          have heq : lowerWave m t (r + 1) k = lowerWave m t r k := by
            simp only [lowerWave, hpar0, hpar1, ↓reduceIte]
            have hne : ¬((1 : ℕ) = 0) := by omega
            simp only [hne, ↓reduceIte]
            congr 1
            have : k + (r + 1) + t = k + r + t + 1 := by omega
            rw [this]
          rw [heq]
          exact hself

/-- After `m` rounds of the odd-even partial-sum recurrence, any valid sequence `S` with
`S m ≥ t * p` and `S (k + 1) - S k ≤ p` reaches at least `min (k * p) (t * p)` at every cut `k`. -/
theorem partialSumRun_ge_min {m p t : ℕ} {S : ℕ → ℕ}
    (hS_top : t * p ≤ S m) (hS_lip : ∀ k < m, S (k + 1) ≤ S k + p) (k : ℕ) (hk : k ≤ m) :
    min (k * p) (t * p) ≤ partialSumRun m p S m k := by
  have hbase : ∀ j ≤ m, p * (j + t - m) ≤ S j := by
    intro j hj
    have hdiff : S m ≤ S j + (m - j) * p := by
      have hgen : ∀ d, j + d ≤ m → S (j + d) ≤ S j + d * p := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hjd
          have hstep : S (j + d + 1) ≤ S (j + d) + p := hS_lip (j + d) (by omega)
          have hprev : S (j + d) ≤ S j + d * p := ih (by omega)
          have hmul : (d + 1) * p = d * p + p := by ring
          have hidx : j + (d + 1) = j + d + 1 := by omega
          rw [hidx, hmul]
          omega
      have := hgen (m - j) (by omega)
      rwa [Nat.add_sub_of_le hj] at this
    by_cases hjt : m ≤ j + t
    · have : p * (j + t - m) + (m - j) * p = t * p := by
        have h1 : j + t - m + (m - j) = t := by omega
        calc p * (j + t - m) + (m - j) * p
            = (j + t - m) * p + (m - j) * p := by rw [Nat.mul_comm]
          _ = (j + t - m + (m - j)) * p := (Nat.add_mul ..).symm
          _ = t * p := by rw [h1]
      omega
    · have : j + t - m = 0 := by omega
      rw [this, mul_zero]
      exact Nat.zero_le _
  have hmono := partialSumRun_mono (p := p) hbase m k hk
  rw [partialSumRun_scale] at hmono
  have hwave := partialSumRun_unit_ge_lowerWave m t m k hk
  have hmin : min k t ≤ lowerWave m t m k := by
    simp only [lowerWave]
    split_ifs <;> omega
  have hkp : min (k * p) (t * p) = p * min k t := by
    rw [Nat.mul_comm k p, Nat.mul_comm t p, Nat.mul_min_mul_left]
  rw [hkp]
  exact le_trans (Nat.mul_le_mul_left p (le_trans hmin hwave)) hmono

/-! ## Adjacent-Block Compare-Exchange and Block Sorting Network -/

/-- The canonical block `i` in `Fin (m * p)`: all indices `x` with `i * p ≤ x < (i + 1) * p`. -/
def blockFinset (m p : ℕ) (i : Fin m) : Finset (Fin (m * p)) :=
  Finset.univ.filter fun x : Fin (m * p) ↦ i.val * p ≤ x.val ∧ x.val < (i.val + 1) * p

theorem card_blockFinset (m p : ℕ) (i : Fin m) : (blockFinset m p i).card = p := by
  have heq : blockFinset m p i =
      Finset.univ.image (fun a : Fin p ↦ (⟨i.val * p + a.val, by
        have hi := i.isLt
        have ha := a.isLt
        nlinarith⟩ : Fin (m * p))) := by
    ext x
    simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hmul : (i.val + 1) * p = i.val * p + p := by ring
      refine ⟨⟨x.val - i.val * p, by omega⟩, ?_⟩
      ext
      dsimp
      omega
    · rintro ⟨a, rfl⟩
      exact ⟨Nat.le_add_right _ _, by nlinarith [a.isLt]⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hval := congrArg Fin.val hab
    dsimp at hval
    ext
    omega

/-- Valid partition of `Fin (m * p)` into `m` pairwise disjoint label blocks of size `p`. -/
def IsBlockLabeling (m p : ℕ) (L : Fin m → Finset (Fin (m * p))) : Prop :=
  (∀ i, (L i).card = p) ∧ Pairwise fun i j ↦ Disjoint (L i) (L j)

/-- The `p` smallest elements of a finite set `S` of `Fin n`. -/
def takeSmallest {n : ℕ} (p : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).take p).toFinset

/-- All elements of `S` not among the `p` smallest. -/
def dropSmallest {n : ℕ} (p : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).drop p).toFinset

theorem takeSmallest_disjoint_dropSmallest {n : ℕ} (p : ℕ) (S : Finset (Fin n)) :
    Disjoint (takeSmallest p S) (dropSmallest p S) := by
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hsplit : (S.sort (· ≤ ·)).take p ++ (S.sort (· ≤ ·)).drop p = S.sort (· ≤ ·) :=
    List.take_append_drop p _
  rw [← hsplit, List.nodup_append] at hnd
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [takeSmallest, dropSmallest, List.mem_toFinset] at hx1 hx2
  exact hnd.2.2 x hx1 x hx2 rfl

theorem takeSmallest_union_dropSmallest {n : ℕ} (p : ℕ) (S : Finset (Fin n)) :
    takeSmallest p S ∪ dropSmallest p S = S := by
  ext x
  simp only [Finset.mem_union, takeSmallest, dropSmallest, List.mem_toFinset]
  have hsplit : (S.sort (· ≤ ·)).take p ++ (S.sort (· ≤ ·)).drop p = S.sort (· ≤ ·) :=
    List.take_append_drop p _
  rw [← List.mem_append, hsplit, Finset.mem_sort]

theorem takeSmallest_subset {n : ℕ} (p : ℕ) (S : Finset (Fin n)) :
    takeSmallest p S ⊆ S := by
  intro x hx
  rw [← takeSmallest_union_dropSmallest p S]
  exact Finset.mem_union_left _ hx

theorem dropSmallest_subset {n : ℕ} (p : ℕ) (S : Finset (Fin n)) :
    dropSmallest p S ⊆ S := by
  intro x hx
  rw [← takeSmallest_union_dropSmallest p S]
  exact Finset.mem_union_right _ hx

theorem card_takeSmallest {n : ℕ} {p : ℕ} {S : Finset (Fin n)} (hS : p ≤ S.card) :
    (takeSmallest p S).card = p := by
  have hnd : ((S.sort (· ≤ ·)).take p).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [takeSmallest, List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hS

theorem card_dropSmallest {n : ℕ} {p : ℕ} {S : Finset (Fin n)} (hS : S.card = 2 * p) :
    (dropSmallest p S).card = p := by
  have hnd : ((S.sort (· ≤ ·)).drop p).Nodup := (S.sort_nodup (· ≤ ·)).drop
  rw [dropSmallest, List.toFinset_card_of_nodup hnd, List.length_drop, Finset.length_sort, hS]
  omega

/-- Every element in `takeSmallest p S` is strictly less than every element in
`dropSmallest p S`. -/
theorem takeSmallest_lt_dropSmallest {n : ℕ} {p : ℕ} {S : Finset (Fin n)}
    {x y : Fin n} (hx : x ∈ takeSmallest p S) (hy : y ∈ dropSmallest p S) : x < y := by
  simp only [takeSmallest, dropSmallest, List.mem_toFinset] at hx hy
  have hsort : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hsplit : (S.sort (· ≤ ·)).take p ++ (S.sort (· ≤ ·)).drop p = S.sort (· ≤ ·) :=
    List.take_append_drop p _
  rw [← hsplit, List.pairwise_append] at hsort
  rw [← hsplit, List.nodup_append] at hnd
  exact lt_of_le_of_ne (hsort.2.2 x hx y hy) (hnd.2.2 x hx y hy)

/-- Counting elements below a threshold `c` in `takeSmallest p S`: it captures as many
elements `< c` as fit in capacity `p`. -/
theorem card_filter_lt_takeSmallest {n : ℕ} (p c : ℕ) {S : Finset (Fin n)} (hS : p ≤ S.card) :
    ((takeSmallest p S).filter (fun x : Fin n ↦ x.val < c)).card =
      min p (S.filter (fun x : Fin n ↦ x.val < c)).card := by
  set T := takeSmallest p S
  set D := dropSmallest p S
  have hdisj : Disjoint T D := takeSmallest_disjoint_dropSmallest p S
  have hunion : T ∪ D = S := takeSmallest_union_dropSmallest p S
  have hTcard : T.card = p := card_takeSmallest hS
  have hsplit : (S.filter (fun x : Fin n ↦ x.val < c)).card =
      (T.filter (fun x : Fin n ↦ x.val < c)).card +
      (D.filter (fun x : Fin n ↦ x.val < c)).card := by
    rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint]
    exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  by_cases hD : (D.filter (fun x : Fin n ↦ x.val < c)).card = 0
  · rw [hsplit, hD, add_zero]
    have hle : (T.filter (fun x : Fin n ↦ x.val < c)).card ≤ p := by
      rw [← hTcard]
      exact Finset.card_filter_le _ _
    exact (Nat.min_eq_right hle).symm
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hD)
    rw [Finset.mem_filter] at hy
    have hall : ∀ x ∈ T, x.val < c := fun x hx ↦
      lt_trans (takeSmallest_lt_dropSmallest hx hy.1) hy.2
    have hTf : T.filter (fun x : Fin n ↦ x.val < c) = T :=
      Finset.filter_true_of_mem hall
    rw [hTf, hTcard, hsplit, hTf, hTcard]
    omega

/-- The pairs of adjacent block indices `(i, i + 1)` active in round `r` of odd-even sort:
even rounds (`r % 2 = 0`) pair `(0, 1), (2, 3), ...`; odd rounds (`r % 2 = 1`) pair
`(1, 2), (3, 4), ...`. -/
def activeLeft (m r : ℕ) (i : Fin m) : Prop :=
  i.val % 2 = r % 2 ∧ i.val + 1 < m

instance instDecidableActiveLeft (m r : ℕ) (i : Fin m) : Decidable (activeLeft m r i) :=
  inferInstanceAs (Decidable (i.val % 2 = r % 2 ∧ i.val + 1 < m))

/-- One parallel round (round `r`) of odd-even block compare-exchange on `L`. -/
def blockStep (m p r : ℕ) (L : Fin m → Finset (Fin (m * p))) (i : Fin m) : Finset (Fin (m * p)) :=
  if h1 : i.val % 2 = r % 2 ∧ i.val + 1 < m then
    takeSmallest p (L i ∪ L ⟨i.val + 1, h1.2⟩)
  else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = r % 2 then
    dropSmallest p (L ⟨i.val - 1, by omega⟩ ∪ L i)
  else
    L i

/-- `k` rounds of `blockStep` starting from round `0`. -/
def blockSortSteps (m p : ℕ) (L : Fin m → Finset (Fin (m * p))) :
    ℕ → Fin m → Finset (Fin (m * p))
  | 0 => L
  | r + 1 => blockStep m p r (blockSortSteps m p L r)

/-- Full depth-`m` odd-even block sorting network. -/
def blockSort (m p : ℕ) (L : Fin m → Finset (Fin (m * p))) : Fin m → Finset (Fin (m * p)) :=
  blockSortSteps m p L m

private theorem blockStep_subset_pair (m p r : ℕ) (L : Fin m → Finset (Fin (m * p))) (i : Fin m) :
    ∀ x ∈ blockStep m p r L i,
      ∃ a : Fin m, (a = i ∨ (i.val % 2 = r % 2 ∧ a.val = i.val + 1) ∨
        (0 < i.val ∧ (i.val - 1) % 2 = r % 2 ∧ a.val + 1 = i.val)) ∧ x ∈ L a := by
  intro x hx
  unfold blockStep at hx
  split_ifs at hx with h1 h2
  · have hmem := takeSmallest_subset p _ hx
    rcases Finset.mem_union.mp hmem with h | h
    · exact ⟨i, Or.inl rfl, h⟩
    · exact ⟨⟨i.val + 1, h1.2⟩, Or.inr (Or.inl ⟨h1.1, rfl⟩), h⟩
  · have hmem := dropSmallest_subset p _ hx
    rcases Finset.mem_union.mp hmem with h | h
    · exact ⟨⟨i.val - 1, by omega⟩, Or.inr (Or.inr ⟨h2.1, h2.2, by dsimp; omega⟩), h⟩
    · exact ⟨i, Or.inl rfl, h⟩
  · exact ⟨i, Or.inl rfl, hx⟩

theorem isBlockLabeling_blockStep {m p r : ℕ} {L : Fin m → Finset (Fin (m * p))}
    (hL : IsBlockLabeling m p L) : IsBlockLabeling m p (blockStep m p r L) := by
  have hcard_union : ∀ (a : Fin m) (ha : a.val + 1 < m),
      (L a ∪ L ⟨a.val + 1, ha⟩).card = 2 * p := by
    intro a ha
    have hne : a ≠ ⟨a.val + 1, ha⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.card_union_of_disjoint (hL.2 hne), hL.1 a, hL.1]
    omega
  constructor
  · intro i
    unfold blockStep
    split_ifs with h1 h2
    · exact card_takeSmallest (by rw [hcard_union i h1.2]; omega)
    · have hsub : (⟨i.val - 1, by omega⟩ : Fin m).val + 1 = i.val := by dsimp; omega
      have hcast : (⟨(⟨i.val - 1, by omega⟩ : Fin m).val + 1, by omega⟩ : Fin m) = i := by
        ext; exact hsub
      have hc := hcard_union ⟨i.val - 1, by omega⟩ (by omega)
      rw [hcast] at hc
      exact card_dropSmallest hc
    · exact hL.1 i
  · intro i j hij
    by_cases hpair : (i.val % 2 = r % 2 ∧ i.val + 1 = j.val) ∨
        (j.val % 2 = r % 2 ∧ j.val + 1 = i.val)
    · rcases hpair with ⟨hi, hji⟩ | ⟨hj, hij'⟩
      · have h1 : i.val % 2 = r % 2 ∧ i.val + 1 < m := ⟨hi, hji ▸ j.isLt⟩
        have h2a : ¬(j.val % 2 = r % 2 ∧ j.val + 1 < m) := by omega
        have h2b : 0 < j.val ∧ (j.val - 1) % 2 = r % 2 := by omega
        have heq1 : (⟨i.val + 1, h1.2⟩ : Fin m) = j := Fin.ext hji
        have heq2 : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        unfold blockStep
        simp only [h1, ↓reduceDIte, h2a, h2b, heq1, heq2]
        exact takeSmallest_disjoint_dropSmallest p (L i ∪ L j)
      · have h1 : j.val % 2 = r % 2 ∧ j.val + 1 < m := ⟨hj, hij' ▸ i.isLt⟩
        have h2a : ¬(i.val % 2 = r % 2 ∧ i.val + 1 < m) := by omega
        have h2b : 0 < i.val ∧ (i.val - 1) % 2 = r % 2 := by omega
        have heq1 : (⟨j.val + 1, h1.2⟩ : Fin m) = i := Fin.ext hij'
        have heq2 : (⟨i.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        unfold blockStep
        simp only [h1, ↓reduceDIte, h2a, h2b, heq1, heq2]
        exact (takeSmallest_disjoint_dropSmallest p (L j ∪ L i)).symm
    · rw [Finset.disjoint_left]
      intro x hxi hxj
      obtain ⟨a, ha, hxa⟩ := blockStep_subset_pair m p r L i x hxi
      obtain ⟨b, hb, hxb⟩ := blockStep_subset_pair m p r L j x hxj
      have hab : a = b := by
        by_contra hne
        exact Finset.disjoint_left.mp (hL.2 hne) hxa hxb
      subst hab
      have hij_val : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv)
      rcases ha with rfl | ⟨hi1, ha1⟩ | ⟨hi2, hi3, ha2⟩ <;>
        rcases hb with hb0 | ⟨hj1, hb1⟩ | ⟨hj2, hj3, hb2⟩
      · exact hij hb0
      · exact hpair (Or.inr ⟨hj1, hb1.symm⟩)
      · exact hpair (Or.inl ⟨by omega, hb2⟩)
      · subst hb0; exact hpair (Or.inl ⟨hi1, ha1.symm⟩)
      · omega
      · omega
      · subst hb0; exact hpair (Or.inr ⟨by omega, ha2⟩)
      · omega
      · omega

theorem isBlockLabeling_blockSortSteps {m p : ℕ} {L : Fin m → Finset (Fin (m * p))}
    (hL : IsBlockLabeling m p L) (r : ℕ) : IsBlockLabeling m p (blockSortSteps m p L r) := by
  induction r with
  | zero => exact hL
  | succ r ih => exact isBlockLabeling_blockStep ih

theorem isBlockLabeling_iff {m p : ℕ} {L : Fin m → Finset (Fin (m * p))} :
    IsBlockLabeling m p L ↔
      (∀ i : Fin m, (L i).card = p) ∧ Pairwise fun i j ↦ Disjoint (L i) (L j) :=
  Iff.rfl

theorem blockSortSteps_zero {m p : ℕ} (L : Fin m → Finset (Fin (m * p))) :
    blockSortSteps m p L 0 = L := by
  rfl

theorem blockSortSteps_succ {m p : ℕ} (L : Fin m → Finset (Fin (m * p))) (r : ℕ) :
    blockSortSteps m p L (r + 1) = blockStep m p r (blockSortSteps m p L r) := by
  rfl

theorem blockSort_eq {m p : ℕ} (L : Fin m → Finset (Fin (m * p))) :
    blockSort m p L = blockSortSteps m p L m := by
  rfl

theorem blockStep_left {m p r : ℕ} (L : Fin m → Finset (Fin (m * p))) (i : Fin m)
    (hi : i.val % 2 = r % 2 ∧ i.val + 1 < m) :
    blockStep m p r L i = takeSmallest p (L i ∪ L ⟨i.val + 1, hi.2⟩) := by
  simp [blockStep, hi]

theorem blockStep_right {m p r : ℕ} (L : Fin m → Finset (Fin (m * p))) (i : Fin m)
    (hi : i.val % 2 = r % 2 ∧ i.val + 1 < m) :
    blockStep m p r L ⟨i.val + 1, hi.2⟩ = dropSmallest p (L i ∪ L ⟨i.val + 1, hi.2⟩) := by
  have h1 : ¬((⟨i.val + 1, hi.2⟩ : Fin m).val % 2 = r % 2 ∧
      (⟨i.val + 1, hi.2⟩ : Fin m).val + 1 < m) := by dsimp; omega
  have h2 : 0 < (⟨i.val + 1, hi.2⟩ : Fin m).val ∧
      ((⟨i.val + 1, hi.2⟩ : Fin m).val - 1) % 2 = r % 2 := by dsimp; omega
  have hpred : (⟨(⟨i.val + 1, hi.2⟩ : Fin m).val - 1, by dsimp; omega⟩ : Fin m) = i :=
    Fin.ext (by dsimp)
  unfold blockStep
  rw [dite_eq_right (fun hc ↦ absurd hc h1), dite_eq_left h2, hpred]

theorem blockStep_fixed {m p r : ℕ} (L : Fin m → Finset (Fin (m * p))) (i : Fin m)
    (h1 : ¬(i.val % 2 = r % 2 ∧ i.val + 1 < m))
    (h2 : ¬(0 < i.val ∧ (i.val - 1) % 2 = r % 2)) :
    blockStep m p r L i = L i := by
  simp [blockStep, h1, h2]

theorem mem_blockFinset_iff {m p : ℕ} {i : Fin m} {x : Fin (m * p)} :
    x ∈ blockFinset m p i ↔ i.val * p ≤ x.val ∧ x.val < (i.val + 1) * p := by
  simp [blockFinset]

/-- Prefix count of labels `< c` in the first `k` blocks of `L`. -/
private def prefixBelow (m p c : ℕ) (L : Fin m → Finset (Fin (m * p))) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if i.val < k then ((L i).filter fun x : Fin (m * p) ↦ x.val < c).card else 0

private theorem prefixBelow_zero (m p c : ℕ) (L : Fin m → Finset (Fin (m * p))) :
    prefixBelow m p c L 0 = 0 := by
  simp [prefixBelow]

private theorem prefixBelow_succ (m p c : ℕ) (L : Fin m → Finset (Fin (m * p)))
    (k : ℕ) (hk : k < m) :
    prefixBelow m p c L (k + 1) =
      prefixBelow m p c L k +
        ((L ⟨k, hk⟩).filter fun x : Fin (m * p) ↦ x.val < c).card := by
  unfold prefixBelow
  have hterm : ∀ i : Fin m,
      (if i.val < k + 1 then ((L i).filter fun x : Fin (m * p) ↦ x.val < c).card else 0) =
      (if i.val < k then ((L i).filter fun x : Fin (m * p) ↦ x.val < c).card else 0) +
      (if i = ⟨k, hk⟩ then ((L i).filter fun x : Fin (m * p) ↦ x.val < c).card else 0) := by
    intro i
    by_cases hik : i.val < k
    · have h1 : i.val < k + 1 := by omega
      have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [hik, h1, hne]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq; simp
      · have h1 : ¬(i.val < k + 1) := by
          have : i.val ≠ k := fun hv ↦ heq (Fin.ext hv)
          omega
        simp [hik, h1, heq]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

private theorem prefixBelow_blockStep (m p r c : ℕ) {L : Fin m → Finset (Fin (m * p))}
    (hL : IsBlockLabeling m p L) (k : ℕ) (hk : k ≤ m) :
    prefixBelow m p c (blockStep m p r L) k =
      partialSumStep m p r (prefixBelow m p c L) k := by
  have hpair_sum : ∀ (a : Fin m) (ha : a.val + 1 < m), a.val % 2 = r % 2 →
      ((blockStep m p r L a).filter fun x ↦ x.val < c).card +
        ((blockStep m p r L ⟨a.val + 1, ha⟩).filter fun x ↦ x.val < c).card =
      ((L a).filter fun x ↦ x.val < c).card +
        ((L ⟨a.val + 1, ha⟩).filter fun x ↦ x.val < c).card := by
    intro a ha hpar
    have h1 : a.val % 2 = r % 2 ∧ a.val + 1 < m := ⟨hpar, ha⟩
    have h2a : ¬((⟨a.val + 1, ha⟩ : Fin m).val % 2 = r % 2 ∧
        (⟨a.val + 1, ha⟩ : Fin m).val + 1 < m) := by dsimp; omega
    have h2b : 0 < (⟨a.val + 1, ha⟩ : Fin m).val ∧
        ((⟨a.val + 1, ha⟩ : Fin m).val - 1) % 2 = r % 2 := by dsimp; omega
    have heq : (⟨(⟨a.val + 1, ha⟩ : Fin m).val - 1, by dsimp; omega⟩ : Fin m) = a := by
      ext; dsimp
    have hL1 : blockStep m p r L a = takeSmallest p (L a ∪ L ⟨a.val + 1, ha⟩) := by
      unfold blockStep; simp [h1]
    have hL2 : blockStep m p r L ⟨a.val + 1, ha⟩ = dropSmallest p (L a ∪ L ⟨a.val + 1, ha⟩) := by
      unfold blockStep
      rw [dite_eq_right (fun hc ↦ absurd hc h2a), dite_eq_left h2b]
      simp
    rw [hL1, hL2]
    have hdisj1 := takeSmallest_disjoint_dropSmallest p (L a ∪ L ⟨a.val + 1, ha⟩)
    have hunion1 := takeSmallest_union_dropSmallest p (L a ∪ L ⟨a.val + 1, ha⟩)
    have hne : a ≠ ⟨a.val + 1, ha⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hdisj2 := hL.2 hne
    rw [← Finset.card_union_of_disjoint (hdisj1.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)),
        ← Finset.filter_union, hunion1, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj2.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))]
  have hunchanged : ∀ k ≤ m, ¬(0 < k ∧ k < m ∧ (k + r) % 2 = 1) →
      prefixBelow m p c (blockStep m p r L) k = prefixBelow m p c L k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hnot
      by_cases hk0 : k = 0
      · subst hk0; simp [prefixBelow_zero]
      · by_cases hprev : 2 ≤ k ∧ (k - 2) % 2 = r % 2
        · have hk2 : k - 2 < m := by omega
          have hk1 : k - 1 < m := by omega
          have hnot2 : ¬(0 < k - 2 ∧ k - 2 < m ∧ (k - 2 + r) % 2 = 1) := by omega
          have hrec := ih (k - 2) (by omega) (by omega) hnot2
          have hstep1 : prefixBelow m p c (blockStep m p r L) k =
              prefixBelow m p c (blockStep m p r L) (k - 2) +
                (((blockStep m p r L ⟨k - 2, hk2⟩).filter fun x ↦ x.val < c).card +
                 ((blockStep m p r L ⟨k - 1, hk1⟩).filter fun x ↦ x.val < c).card) := by
            have hk_eq : k = (k - 2 + 1) + 1 := by omega
            have hidx : (⟨k - 2 + 1, by omega⟩ : Fin m) = ⟨k - 1, hk1⟩ := Fin.ext (by dsimp; omega)
            conv_lhs => rw [hk_eq]
            rw [prefixBelow_succ _ _ _ _ (k - 2 + 1) (by omega),
                prefixBelow_succ _ _ _ _ (k - 2) hk2, hidx, Nat.add_assoc]
          have hstep2 : prefixBelow m p c L k =
              prefixBelow m p c L (k - 2) +
                (((L ⟨k - 2, hk2⟩).filter fun x ↦ x.val < c).card +
                 ((L ⟨k - 1, hk1⟩).filter fun x ↦ x.val < c).card) := by
            have hk_eq : k = (k - 2 + 1) + 1 := by omega
            have hidx : (⟨k - 2 + 1, by omega⟩ : Fin m) = ⟨k - 1, hk1⟩ := Fin.ext (by dsimp; omega)
            conv_lhs => rw [hk_eq]
            rw [prefixBelow_succ _ _ _ _ (k - 2 + 1) (by omega),
                prefixBelow_succ _ _ _ _ (k - 2) hk2, hidx, Nat.add_assoc]
          have hp_eq := hpair_sum ⟨k - 2, hk2⟩ (by dsimp; omega) hprev.2
          have hidx : (⟨(⟨k - 2, hk2⟩ : Fin m).val + 1, by dsimp; omega⟩ : Fin m) = ⟨k - 1, hk1⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hp_eq
          rw [hstep1, hstep2, hrec, hp_eq]
        · have hk1 : k - 1 < m := by omega
          have hnot1 : ¬(0 < k - 1 ∧ k - 1 < m ∧ (k - 1 + r) % 2 = 1) := by omega
          have hrec := ih (k - 1) (by omega) (by omega) hnot1
          have hfixed : blockStep m p r L ⟨k - 1, hk1⟩ = L ⟨k - 1, hk1⟩ := by
            unfold blockStep
            have ha : ¬((⟨k - 1, hk1⟩ : Fin m).val % 2 = r % 2 ∧
                (⟨k - 1, hk1⟩ : Fin m).val + 1 < m) := by dsimp; omega
            have hb : ¬(0 < (⟨k - 1, hk1⟩ : Fin m).val ∧
                ((⟨k - 1, hk1⟩ : Fin m).val - 1) % 2 = r % 2) := by dsimp; omega
            rw [dite_eq_right (fun hc ↦ absurd hc ha), dite_eq_right (fun hc ↦ absurd hc hb)]
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq]
          conv_rhs => rw [hk_eq]
          rw [prefixBelow_succ _ _ _ _ (k - 1) hk1, prefixBelow_succ _ _ _ _ (k - 1) hk1,
              hrec, hfixed]
  unfold partialSumStep
  split_ifs with hc
  · rcases hc with ⟨hkpos, hklt, hpar⟩
    have hnot_prev : ¬(0 < k - 1 ∧ k - 1 < m ∧ (k - 1 + r) % 2 = 1) := by omega
    have hprev := hunchanged (k - 1) (by omega) hnot_prev
    have hk_eq : k = (k - 1) + 1 := by omega
    have hk1_lt : k - 1 < m := by omega
    have h1 : (⟨k - 1, hk1_lt⟩ : Fin m).val % 2 = r % 2 ∧
        (⟨k - 1, hk1_lt⟩ : Fin m).val + 1 < m := by dsimp; omega
    have hidx_k : (⟨(⟨k - 1, hk1_lt⟩ : Fin m).val + 1, h1.2⟩ : Fin m) = ⟨k, hklt⟩ :=
      Fin.ext (by dsimp; omega)
    have htake : blockStep m p r L ⟨k - 1, hk1_lt⟩ =
        takeSmallest p (L ⟨k - 1, hk1_lt⟩ ∪ L ⟨k, hklt⟩) := by
      unfold blockStep
      rw [dite_eq_left h1, hidx_k]
    have hne : (⟨k - 1, hk1_lt⟩ : Fin m) ≠ ⟨k, hklt⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hcard_ge : p ≤ (L ⟨k - 1, hk1_lt⟩ ∪ L ⟨k, hklt⟩).card := by
      rw [Finset.card_union_of_disjoint (hL.2 hne), hL.1, hL.1]; omega
    conv_lhs => rw [hk_eq]
    rw [prefixBelow_succ _ _ _ _ (k - 1) hk1_lt, hprev, htake,
        card_filter_lt_takeSmallest p c hcard_ge]
    have hunion_card :
        ((L ⟨k - 1, hk1_lt⟩ ∪ L ⟨k, hklt⟩).filter fun x ↦ x.val < c).card =
        ((L ⟨k - 1, hk1_lt⟩).filter fun x ↦ x.val < c).card +
        ((L ⟨k, hklt⟩).filter fun x ↦ x.val < c).card := by
      rw [Finset.filter_union,
          Finset.card_union_of_disjoint ((hL.2 hne).mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))]
    rw [hunion_card, ← Nat.add_min_add_left]
    have hkp1 : prefixBelow m p c L (k + 1) =
        prefixBelow m p c L (k - 1) +
          (((L ⟨k - 1, hk1_lt⟩).filter fun x ↦ x.val < c).card +
           ((L ⟨k, hklt⟩).filter fun x ↦ x.val < c).card) := by
      rw [prefixBelow_succ _ _ _ _ k hklt]
      have hkm1 : prefixBelow m p c L k =
          prefixBelow m p c L (k - 1) +
            ((L ⟨k - 1, hk1_lt⟩).filter fun x ↦ x.val < c).card := by
        conv_lhs => rw [hk_eq]
        exact prefixBelow_succ _ _ _ _ (k - 1) hk1_lt
      rw [hkm1, Nat.add_assoc]
    rw [hkp1]
  · exact hunchanged k hk hc

private theorem prefixBelow_blockSortSteps (m p c : ℕ) {L : Fin m → Finset (Fin (m * p))}
    (hL : IsBlockLabeling m p L) (r k : ℕ) (hk : k ≤ m) :
    prefixBelow m p c (blockSortSteps m p L r) k =
      partialSumRun m p (prefixBelow m p c L) r k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [blockSortSteps, partialSumRun]
    rw [prefixBelow_blockStep m p r c (isBlockLabeling_blockSortSteps hL r) k hk]
    unfold partialSumStep
    split_ifs with hc
    · rw [ih (k - 1) (by omega), ih (k + 1) (by omega)]
    · exact ih k hk

private theorem biUnion_eq_univ_of_isBlockLabeling {m p : ℕ}
    {L : Fin m → Finset (Fin (m * p))} (hL : IsBlockLabeling m p L) :
    Finset.univ.biUnion L = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ hL.2 hij)]
  simp [hL.1]

private theorem prefixBelow_total {m p t : ℕ} (ht : t ≤ m) {L : Fin m → Finset (Fin (m * p))}
    (hL : IsBlockLabeling m p L) :
    prefixBelow m p (t * p) L m = t * p := by
  have h1 : prefixBelow m p (t * p) L m =
      ∑ j : Fin m, ((L j).filter fun x : Fin (m * p) ↦ x.val < t * p).card := by
    unfold prefixBelow
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  rw [h1, ← Finset.card_biUnion (fun a _ b _ hab ↦
    (hL.2 hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hfilt : Finset.univ.biUnion (fun j : Fin m ↦
      (L j).filter fun x : Fin (m * p) ↦ x.val < t * p) =
      Finset.univ.filter fun x : Fin (m * p) ↦ x.val < t * p := by
    rw [← Finset.filter_biUnion, biUnion_eq_univ_of_isBlockLabeling hL]
  rw [hfilt]
  let f : Fin (t * p) → Fin (m * p) :=
    fun x ↦ ⟨x.val, lt_of_lt_of_le x.isLt (Nat.mul_le_mul_right p ht)⟩
  have himg : (Finset.univ.filter fun x : Fin (m * p) ↦ x.val < t * p) =
      Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩; exact y.isLt
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hv := congrArg Fin.val hab
    exact Fin.ext hv

private theorem prefixBelow_le_mul {m p c : ℕ} {L : Fin m → Finset (Fin (m * p))}
    (hL : IsBlockLabeling m p L) (k : ℕ) (hk : k ≤ m) :
    prefixBelow m p c L k ≤ k * p := by
  induction k with
  | zero => simp [prefixBelow_zero]
  | succ k ih =>
    rw [prefixBelow_succ m p c L k (by omega)]
    have h1 := ih (by omega)
    have h2 : ((L ⟨k, by omega⟩).filter fun x : Fin (m * p) ↦ x.val < c).card ≤ p :=
      le_trans (Finset.card_filter_le _ _) (le_of_eq (hL.1 ⟨k, by omega⟩))
    have hmul : (k + 1) * p = k * p + p := by ring
    omega

/-- **Block odd-even transposition sorting theorem**: after `m` alternating even/odd rounds,
any block labeling of `Fin (m * p)` is completely block-sorted (`L i = blockFinset m p i`). -/
theorem blockSort_eq_blockFinset {m p : ℕ} {L : Fin m → Finset (Fin (m * p))}
    (hL : IsBlockLabeling m p L) (i : Fin m) :
    blockSort m p L i = blockFinset m p i := by
  have hLm : IsBlockLabeling m p (blockSort m p L) := isBlockLabeling_blockSortSteps hL m
  have hprefix_exact : ∀ t ≤ m,
      prefixBelow m p (t * p) (blockSort m p L) t = t * p := by
    intro t ht
    have htotal := prefixBelow_total ht hL
    have hge : t * p ≤ prefixBelow m p (t * p) (blockSort m p L) t := by
      have hlip : ∀ k < m, prefixBelow m p (t * p) L (k + 1) ≤
          prefixBelow m p (t * p) L k + p := by
        intro k hk
        rw [prefixBelow_succ m p (t * p) L k hk]
        have hle : ((L ⟨k, hk⟩).filter fun x : Fin (m * p) ↦ x.val < t * p).card ≤ p :=
          le_trans (Finset.card_filter_le _ _) (le_of_eq (hL.1 ⟨k, hk⟩))
        omega
      have := partialSumRun_ge_min (p := p) (le_of_eq htotal.symm) hlip t ht
      rw [min_self, ← prefixBelow_blockSortSteps m p (t * p) hL m t ht] at this
      exact this
    exact le_antisymm (prefixBelow_le_mul hLm t ht) hge
  have hlt_hi : ∀ x ∈ blockSort m p L i, x.val < (i.val + 1) * p := by
    have hp1 := hprefix_exact (i.val + 1) i.isLt
    rw [prefixBelow_succ m p ((i.val + 1) * p) _ i.val i.isLt] at hp1
    have hprev_le := prefixBelow_le_mul (c := (i.val + 1) * p) hLm i.val (le_of_lt i.isLt)
    have hcard_i : ((blockSort m p L i).filter
        fun x : Fin (m * p) ↦ x.val < (i.val + 1) * p).card = (blockSort m p L i).card := by
      have hmul : (i.val + 1) * p = i.val * p + p := by ring
      have hle_i : ((blockSort m p L i).filter
          fun x : Fin (m * p) ↦ x.val < (i.val + 1) * p).card ≤ p :=
        le_trans (Finset.card_filter_le _ _) (le_of_eq (hLm.1 i))
      rw [hLm.1 i]
      have hi_eq : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
      rw [hi_eq] at hp1
      omega
    have hfilt_eq : (blockSort m p L i).filter (fun x : Fin (m * p) ↦ x.val < (i.val + 1) * p) =
        blockSort m p L i :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard_i.symm)
    intro x hx
    rw [← hfilt_eq, Finset.mem_filter] at hx
    exact hx.2
  have hge_lo : ∀ x ∈ blockSort m p L i, i.val * p ≤ x.val := by
    have htotal := prefixBelow_total (le_of_lt i.isLt) hLm
    have hpre := hprefix_exact i.val (le_of_lt i.isLt)
    have hmono_k : ∀ k₁ k₂, k₁ ≤ k₂ →
        prefixBelow m p (i.val * p) (blockSort m p L) k₁ ≤
        prefixBelow m p (i.val * p) (blockSort m p L) k₂ := by
      intro k₁ k₂ h12
      unfold prefixBelow
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> omega
    have hmid : prefixBelow m p (i.val * p) (blockSort m p L) (i.val + 1) ≤ i.val * p :=
      le_trans (hmono_k (i.val + 1) m i.isLt) (le_of_eq htotal)
    rw [prefixBelow_succ m p (i.val * p) _ i.val i.isLt, hpre] at hmid
    have hzero : ((blockSort m p L i).filter fun x : Fin (m * p) ↦ x.val < i.val * p).card = 0 := by
      have hi_eq : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
      rw [hi_eq] at hmid
      omega
    intro x hx
    by_contra hlt
    push Not at hlt
    have hmem : x ∈ (blockSort m p L i).filter fun x : Fin (m * p) ↦ x.val < i.val * p :=
      Finset.mem_filter.mpr ⟨hx, hlt⟩
    exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hge_lo x hx, hlt_hi x hx⟩
  · rw [card_blockFinset, hLm.1 i]

/-! ## Single-Element Permutation Sorting Specialization (`p = 1`) -/

/-- One round (round `r`) of odd-even transposition sort on a sequence `ℓ : Fin m → Fin m`. -/
def permStep (m r : ℕ) (ℓ : Fin m → Fin m) (i : Fin m) : Fin m :=
  if h1 : i.val % 2 = r % 2 ∧ i.val + 1 < m then
    min (ℓ i) (ℓ ⟨i.val + 1, h1.2⟩)
  else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = r % 2 then
    max (ℓ ⟨i.val - 1, by omega⟩) (ℓ i)
  else
    ℓ i

/-- `k` rounds of `permStep`. -/
def permSortSteps (m : ℕ) (ℓ : Fin m → Fin m) : ℕ → Fin m → Fin m
  | 0 => ℓ
  | r + 1 => permStep m r (permSortSteps m ℓ r)

/-- Full depth-`m` odd-even transposition sort on `Fin m → Fin m`. -/
def permSort (m : ℕ) (ℓ : Fin m → Fin m) : Fin m → Fin m :=
  permSortSteps m ℓ m

theorem permSortSteps_zero {m : ℕ} (ℓ : Fin m → Fin m) : permSortSteps m ℓ 0 = ℓ := by
  rfl

theorem permSortSteps_succ {m : ℕ} (ℓ : Fin m → Fin m) (r : ℕ) :
    permSortSteps m ℓ (r + 1) = permStep m r (permSortSteps m ℓ r) := by
  rfl

theorem permSort_eq {m : ℕ} (ℓ : Fin m → Fin m) : permSort m ℓ = permSortSteps m ℓ m := by
  rfl

theorem permStep_left {m r : ℕ} (ℓ : Fin m → Fin m) (i : Fin m)
    (hi : i.val % 2 = r % 2 ∧ i.val + 1 < m) :
    permStep m r ℓ i = min (ℓ i) (ℓ ⟨i.val + 1, hi.2⟩) := by
  simp [permStep, hi]

theorem permStep_right {m r : ℕ} (ℓ : Fin m → Fin m) (i : Fin m)
    (hi : i.val % 2 = r % 2 ∧ i.val + 1 < m) :
    permStep m r ℓ ⟨i.val + 1, hi.2⟩ = max (ℓ i) (ℓ ⟨i.val + 1, hi.2⟩) := by
  have h1 : ¬((⟨i.val + 1, hi.2⟩ : Fin m).val % 2 = r % 2 ∧
      (⟨i.val + 1, hi.2⟩ : Fin m).val + 1 < m) := by dsimp; omega
  have h2 : 0 < (⟨i.val + 1, hi.2⟩ : Fin m).val ∧
      ((⟨i.val + 1, hi.2⟩ : Fin m).val - 1) % 2 = r % 2 := by dsimp; omega
  have hpred : (⟨(⟨i.val + 1, hi.2⟩ : Fin m).val - 1, by dsimp; omega⟩ : Fin m) = i :=
    Fin.ext (by dsimp)
  unfold permStep
  rw [dite_eq_right (fun hc ↦ absurd hc h1), dite_eq_left h2, hpred]

theorem permStep_fixed {m r : ℕ} (ℓ : Fin m → Fin m) (i : Fin m)
    (h1 : ¬(i.val % 2 = r % 2 ∧ i.val + 1 < m))
    (h2 : ¬(0 < i.val ∧ (i.val - 1) % 2 = r % 2)) :
    permStep m r ℓ i = ℓ i := by
  simp [permStep, h1, h2]

theorem permStep_bijective {m r : ℕ} {ℓ : Fin m → Fin m} (hℓ : Function.Bijective ℓ) :
    Function.Bijective (permStep m r ℓ) := by
  let τ : Fin m → Fin m := fun i ↦
    if h1 : i.val % 2 = r % 2 ∧ i.val + 1 < m then
      if ℓ ⟨i.val + 1, h1.2⟩ < ℓ i then ⟨i.val + 1, h1.2⟩ else i
    else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = r % 2 then
      if ℓ i < ℓ ⟨i.val - 1, by omega⟩ then ⟨i.val - 1, by omega⟩ else i
    else i
  have hcomp : permStep m r ℓ = ℓ ∘ τ := by
    funext i
    simp only [permStep, Function.comp_apply, τ]
    split_ifs with h1 hlt h2 hlt2
    · exact min_eq_right (le_of_lt hlt)
    · exact min_eq_left (le_of_not_gt hlt)
    · exact max_eq_left (le_of_lt hlt2)
    · exact max_eq_right (le_of_not_gt hlt2)
    · rfl
  have hinv : Function.Involutive τ := by
    intro i
    by_cases h1 : i.val % 2 = r % 2 ∧ i.val + 1 < m
    · by_cases hlt : ℓ ⟨i.val + 1, h1.2⟩ < ℓ i
      · have hτ1 : τ i = ⟨i.val + 1, h1.2⟩ := by simp [τ, h1, hlt]
        have h2a : ¬((⟨i.val + 1, h1.2⟩ : Fin m).val % 2 = r % 2 ∧
            (⟨i.val + 1, h1.2⟩ : Fin m).val + 1 < m) := by dsimp; omega
        have h2b : 0 < (⟨i.val + 1, h1.2⟩ : Fin m).val ∧
            ((⟨i.val + 1, h1.2⟩ : Fin m).val - 1) % 2 = r % 2 := by dsimp; omega
        have heq : (⟨(⟨i.val + 1, h1.2⟩ : Fin m).val - 1, by dsimp; omega⟩ : Fin m) = i :=
          Fin.ext (by dsimp)
        rw [hτ1]
        dsimp only [τ]
        rw [dite_eq_right (fun hc ↦ absurd hc h2a), dite_eq_left h2b]
        simp [hlt]
      · have hτ1 : τ i = i := by simp [τ, h1, hlt]
        rw [hτ1, hτ1]
    · by_cases h2 : 0 < i.val ∧ (i.val - 1) % 2 = r % 2
      · by_cases hlt2 : ℓ i < ℓ ⟨i.val - 1, by omega⟩
        · have hτ1 : τ i = ⟨i.val - 1, by omega⟩ := by simp [τ, h1, h2, hlt2]
          have h1a : (⟨i.val - 1, by omega⟩ : Fin m).val % 2 = r % 2 ∧
              (⟨i.val - 1, by omega⟩ : Fin m).val + 1 < m := by dsimp; omega
          have heq : (⟨(⟨i.val - 1, by omega⟩ : Fin m).val + 1, h1a.2⟩ : Fin m) = i :=
            Fin.ext (by dsimp; omega)
          rw [hτ1]
          dsimp only [τ]
          rw [dite_eq_left h1a]
          simp [heq, hlt2]
        · have hτ1 : τ i = i := by simp [τ, h1, h2, hlt2]
          rw [hτ1, hτ1]
      · have hτ1 : τ i = i := by simp [τ, h1, h2]
        rw [hτ1, hτ1]
  rw [hcomp]
  exact hℓ.comp hinv.bijective

theorem permSortSteps_bijective {m : ℕ} {ℓ : Fin m → Fin m} (hℓ : Function.Bijective ℓ) (r : ℕ) :
    Function.Bijective (permSortSteps m ℓ r) := by
  induction r with
  | zero => exact hℓ
  | succ r ih => exact permStep_bijective ih

private theorem takeSmallest_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    takeSmallest 1 ({a, b} : Finset (Fin n)) = {min a b} := by
  have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
  have hc1 : (takeSmallest 1 ({a, b} : Finset (Fin n))).card = 1 :=
    card_takeSmallest (by omega)
  have hc2 : (dropSmallest 1 ({a, b} : Finset (Fin n))).card = 1 :=
    card_dropSmallest (by omega)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc2
  have hlt : x < y := takeSmallest_lt_dropSmallest
    (by rw [hx]; exact Finset.mem_singleton_self x)
    (by rw [hy]; exact Finset.mem_singleton_self y)
  have hunion : ({x} : Finset (Fin n)) ∪ {y} = {a, b} := by
    rw [← hx, ← hy, takeSmallest_union_dropSmallest]
  have hx_mem : x ∈ ({a, b} : Finset (Fin n)) := by
    rw [← hunion]; simp
  have hy_mem : y ∈ ({a, b} : Finset (Fin n)) := by
    rw [← hunion]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
  rw [hx]
  rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
  · exact absurd rfl (ne_of_lt hlt)
  · simp [min_eq_left (le_of_lt hlt)]
  · simp [min_eq_right (le_of_lt hlt)]
  · exact absurd rfl (ne_of_lt hlt)

private theorem dropSmallest_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    dropSmallest 1 ({a, b} : Finset (Fin n)) = {max a b} := by
  have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
  have hc1 : (takeSmallest 1 ({a, b} : Finset (Fin n))).card = 1 :=
    card_takeSmallest (by omega)
  have hc2 : (dropSmallest 1 ({a, b} : Finset (Fin n))).card = 1 :=
    card_dropSmallest (by omega)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc2
  have hlt : x < y := takeSmallest_lt_dropSmallest
    (by rw [hx]; exact Finset.mem_singleton_self x)
    (by rw [hy]; exact Finset.mem_singleton_self y)
  have hunion : ({x} : Finset (Fin n)) ∪ {y} = {a, b} := by
    rw [← hx, ← hy, takeSmallest_union_dropSmallest]
  have hx_mem : x ∈ ({a, b} : Finset (Fin n)) := by
    rw [← hunion]; simp
  have hy_mem : y ∈ ({a, b} : Finset (Fin n)) := by
    rw [← hunion]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
  rw [hy]
  rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
  · exact absurd rfl (ne_of_lt hlt)
  · simp [max_eq_right (le_of_lt hlt)]
  · simp [max_eq_left (le_of_lt hlt)]
  · exact absurd rfl (ne_of_lt hlt)

/-- **Permutation odd-even transposition sorting theorem**: after `m` alternating even/odd
rounds, any bijection `ℓ : Fin m → Fin m` is sorted to the identity. -/
theorem permSort_eq_id {m : ℕ} {ℓ : Fin m → Fin m} (hℓ : Function.Bijective ℓ) (i : Fin m) :
    permSort m ℓ i = i := by
  let e : Fin m ≃ Fin (m * 1) := finCongr (Nat.mul_one m).symm
  have he_mono : ∀ a b : Fin m, e a ≤ e b ↔ a ≤ b := fun a b ↦ by
    change (e a).val ≤ (e b).val ↔ a.val ≤ b.val
    simp [e]
  have he_min : ∀ a b : Fin m, min (e a) (e b) = e (min a b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left ((he_mono a b).mpr h)]
    · rw [min_eq_right h, min_eq_right ((he_mono b a).mpr h)]
  have he_max : ∀ a b : Fin m, max (e a) (e b) = e (max a b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right ((he_mono a b).mpr h)]
    · rw [max_eq_left h, max_eq_left ((he_mono b a).mpr h)]
  let toBlocks : (Fin m → Fin m) → (Fin m → Finset (Fin (m * 1))) := fun f j ↦ {e (f j)}
  have hL : IsBlockLabeling m 1 (toBlocks ℓ) := by
    refine ⟨fun j ↦ Finset.card_singleton _, fun a b hab ↦ ?_⟩
    simp only [toBlocks, Finset.disjoint_singleton]
    intro heq
    exact hab (hℓ.1 (e.injective heq))
  have hstep : ∀ r, blockSortSteps m 1 (toBlocks ℓ) r = toBlocks (permSortSteps m ℓ r) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      funext j
      simp only [blockSortSteps, permSortSteps, ih]
      have hbij := permSortSteps_bijective hℓ r
      by_cases h1 : j.val % 2 = r % 2 ∧ j.val + 1 < m
      · have hne : e (permSortSteps m ℓ r j) ≠
            e (permSortSteps m ℓ r ⟨j.val + 1, h1.2⟩) := by
          intro heq
          have := hbij.1 (e.injective heq)
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        have hLHS : blockStep m 1 r (toBlocks (permSortSteps m ℓ r)) j =
            takeSmallest 1
              ({e (permSortSteps m ℓ r j), e (permSortSteps m ℓ r ⟨j.val + 1, h1.2⟩)} :
                Finset (Fin (m * 1))) := by
          unfold blockStep
          simp [h1, toBlocks]
        have hRHS : toBlocks (permStep m r (permSortSteps m ℓ r)) j =
            {e (min (permSortSteps m ℓ r j) (permSortSteps m ℓ r ⟨j.val + 1, h1.2⟩))} := by
          simp [toBlocks, permStep, h1]
        rw [hLHS, hRHS, takeSmallest_pair hne, he_min]
      · by_cases h2 : 0 < j.val ∧ (j.val - 1) % 2 = r % 2
        · have hne : e (permSortSteps m ℓ r ⟨j.val - 1, by omega⟩) ≠
              e (permSortSteps m ℓ r j) := by
            intro heq
            have := hbij.1 (e.injective heq)
            have hval := congrArg Fin.val this
            dsimp at hval; omega
          have hLHS : blockStep m 1 r (toBlocks (permSortSteps m ℓ r)) j =
              dropSmallest 1
                ({e (permSortSteps m ℓ r ⟨j.val - 1, by omega⟩), e (permSortSteps m ℓ r j)} :
                  Finset (Fin (m * 1))) := by
            unfold blockStep
            simp [h1, h2, toBlocks]
          have hRHS : toBlocks (permStep m r (permSortSteps m ℓ r)) j =
              {e (max (permSortSteps m ℓ r ⟨j.val - 1, by omega⟩) (permSortSteps m ℓ r j))} := by
            simp [toBlocks, permStep, h1, h2]
          rw [hLHS, hRHS, dropSmallest_pair hne, he_max]
        · unfold blockStep permStep
          simp [h1, h2, toBlocks]
  have hres := blockSort_eq_blockFinset hL i
  rw [blockSort, hstep m] at hres
  have hmem : e (permSort m ℓ i) ∈ blockFinset m 1 i := by
    rw [← hres]
    exact Finset.mem_singleton_self _
  rw [blockFinset, Finset.mem_filter] at hmem
  have hv := hmem.2
  simp only [Nat.mul_one, e, finCongr_apply, Fin.val_cast] at hv
  exact Fin.ext (by omega)

end Papers.arxiv_2303_07302

end
