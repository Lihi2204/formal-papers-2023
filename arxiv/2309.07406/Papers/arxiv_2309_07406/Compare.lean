module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuheng Su, Zhili Chen, "Secure and
   Scalable Circuit-based Protocol for Multi-Party Private Set Intersection", arXiv:2309.07406,
   https://arxiv.org/abs/2309.07406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Foundations.Data.BitString.Block
public import Papers.arxiv_2309_07406.Defs
public import Papers.arxiv_2309_07406.KBitonicSort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Party Sort-Compare-Shuffle (`mSCS`): Stage 2 (Compare)

This module formalizes Section 4.2 and Figure 6 of `arXiv:2309.07406`:

* **Property 1 — Non-adjacent element comparison (`nonAdjacent_eq_iff`, L733)**:
  in a sorted list `l`, `m` consecutive elements are equal iff the endpoints `l[i]` and
  `l[i + m - 1]` are equal.
* **Property 2 — Obliviousness of matched elements (`window_unique_match_and_middle`, L741)**:
  in any consecutive `(2m - 1)`-window of the sorted union of `m` duplicate-free size-`n` sets, at
  most one element occurs `m` times and its value equals the middle element `l[s + m - 1]`.
* **Exact multiset correctness (`compareTagged_correct`, `compareMasked_count_eq`)**:
  combining `n - 1` overlapping `(2m - 1)`-windows with `1` final `m`-window recovers
  `multiPartyIntersection` with multiplicity `1` (both indicator-tagged without any sentinel
  restriction, and `0^σ`-masked when `0^σ ∉ multiPartyIntersection`).
* **Genuine Zhegalkin circuits (`dupSelectWindowCircuit`, `dupSelectTailCircuit`,
  `compareCircuit`, Figure 6, L763–765)**:
  * `(2m - 1)`-duplicate-selection circuit uses `(m + 1) * σ - 1` non-free gates (`4 * σ - 1` at
    `m = 3`, Fig. 6a, L763).
  * `m`-duplicate-selection tail circuit uses `2 * σ - 1` non-free gates (L763).
  * Full Stage-2 `compareCircuit` uses `((m + 1) * σ - 1) * (n - 1) + (2 * σ - 1)` non-free gates
    (L765), specializing at `m = 3` to `(4 * n - 2) * σ - n` (L763).

## Main definitions

* `Papers.arxiv_2309_07406.IsSortedUnion`: sorted-union specification connecting Stage 1 (`kbs`)
  to Stage 2 (`compare`).
* `Papers.arxiv_2309_07406.compareTagged`, `compareMasked`: functional Stage-2 specifications.
* `Papers.arxiv_2309_07406.dupSelectWindowCircuit`, `dupSelectTailCircuit`, `compareCircuit`:
  duplicate-selection and full Compare Boolean circuits over `Zhegalkin.signature`.

## Main results

* `Papers.arxiv_2309_07406.isSortedUnion_kbs`: Stage 1 → Stage 2 soundness bridge.
* `Papers.arxiv_2309_07406.nonAdjacent_eq_iff`, `window_unique_match_and_middle`: the two sorted
  list properties of Section 4.2.
* `Papers.arxiv_2309_07406.compareTagged_correct`, `compareMasked_count_eq`: exact multiset
  recovery of `multiPartyIntersection`.
* `Papers.arxiv_2309_07406.andCost_compareCircuit`, `andCost_compareCircuit_three_parties`,
  `eval_compareCircuit`: exact non-free gate counts and circuit evaluation agreement.
-/

public section

namespace Papers.arxiv_2309_07406

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Zhegalkin

private theorem mul_window_end_lt {m n r j : ℕ} (_hm : 1 ≤ m) (hr : r + 1 < n) (hj : j < m) :
    r * m + j + m - 1 < m * n := by
  have h1 : (r + 2) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
  have h2 : (r + 2) * m = r * m + m + m := by ring
  have h3 : n * m = m * n := Nat.mul_comm n m
  omega

private theorem mul_window_span_lt {m n r : ℕ} (hm : 1 ≤ m) (hr : r + 1 < n) :
    r * m + (2 * m - 2) < m * n := by
  have h1 : (r + 2) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
  have h2 : (r + 2) * m = r * m + m + m := by ring
  have h3 : n * m = m * n := Nat.mul_comm n m
  omega

private theorem tail_start_add_eq {m n : ℕ} (hn : 1 ≤ n) :
    (n - 1) * m + m = m * n := by
  cases n with
  | zero => omega
  | succ n' => rw [Nat.add_sub_cancel, Nat.mul_comm]; ring

private theorem tail_start_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (n - 1) * m < m * n := by
  have := tail_start_add_eq (m := m) hn
  omega

private theorem mul_sub_one_lt_self {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * n - 1 < m * n := by
  have hpos : 1 ≤ m * n := Nat.mul_pos hm hn
  omega

/-! ### Sorted-list properties (Section 4.2, L733–743) -/

/-- **Property 1: Non-adjacent element comparison** (Section 4.2, L733):
in a monotonically nondecreasing list `l`, `m` consecutive elements `l[i .. i + m - 1]` are all
equal if and only if the endpoints `l[i]` and `l[i + m - 1]` are equal. -/
theorem nonAdjacent_eq_iff {α : Type*} [PartialOrder α] {N m : ℕ} {l : Fin N → α}
    (hmono : Monotone l) (i : ℕ) (hm : 1 ≤ m) (hi : i + m - 1 < N) :
    (∀ j : Fin N, i ≤ j.val → j.val ≤ i + m - 1 → l j = l ⟨i, by omega⟩) ↔
      l ⟨i, by omega⟩ = l ⟨i + m - 1, hi⟩ := by
  constructor
  · intro hall
    exact (hall ⟨i + m - 1, hi⟩ (by dsimp; omega) (by dsimp; omega)).symm
  · intro heq j hlo hhi
    have h1 : l ⟨i, by omega⟩ ≤ l j := hmono (show (⟨i, by omega⟩ : Fin N) ≤ j from hlo)
    have h2 : l j ≤ l ⟨i + m - 1, hi⟩ := hmono (show j ≤ ⟨i + m - 1, hi⟩ from hhi)
    rw [← heq] at h2
    exact le_antisymm h2 h1

/-- Predicate characterizing a sorted array `l : Fin (m * n) → α` obtained by sorting the union of
`m` duplicate-free party sets `sets : Fin m → Finset α`, each of cardinality `n`. -/
def IsSortedUnion {α : Type*} [LinearOrder α] {m n : ℕ}
    (sets : Fin m → Finset α) (l : Fin (m * n) → α) : Prop :=
  Monotone l ∧ (∀ p : Fin m, (sets p).card = n) ∧
    ∀ x : α, (List.ofFn l).count x = (Finset.univ.filter fun p : Fin m => x ∈ sets p).card

/-- Counting occurrences of `x` in `List.ofFn l` equals the cardinality of the fiber
`{j | l j = x}`. -/
theorem count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {N : ℕ}
    (l : Fin N → α) (x : α) :
    (List.ofFn l).count x = (Finset.univ.filter fun j : Fin N => l j = x).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ]
    by_cases hx : l 0 = x <;> simp [hx, Nat.add_comm]

/-- All-ones (maximum) `σ`-bit string `1^σ` under `bitStringToNat`, used to pad sorting arrays to
a power of two. -/
def allOnesBitString (σ : ℕ) : BitString σ :=
  fun _ => true

/-- Every coordinate of `allOnesBitString σ` is `true`. -/
@[simp]
theorem allOnesBitString_apply (σ : ℕ) (i : Fin σ) : allOnesBitString σ i = true := by rfl

/-- `allOnesBitString σ` achieves the maximum `bitStringToNat` value among `σ`-bit strings. -/
theorem bitStringToNat_le_allOnes :
    {σ : ℕ} → (x : BitString σ) → bitStringToNat x ≤ bitStringToNat (allOnesBitString σ)
  | 0, x => by simp only [bitStringToNat_zero, le_refl]
  | σ + 1, x => by
    rw [bitStringToNat_succ x, bitStringToNat_succ (allOnesBitString (σ + 1))]
    simp only [allOnesBitString_apply, ↓reduceIte]
    have ih := bitStringToNat_le_allOnes (Fin.init x)
    have hinit : Fin.init (allOnesBitString (σ + 1)) = allOnesBitString σ := rfl
    rw [hinit]
    cases hx : x (Fin.last σ)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih.trans (Nat.le_add_right _ _)
    · simp only [↓reduceIte]
      exact Nat.add_le_add_right ih (2 ^ σ)

private theorem bitStringToNat_lt_allOnes_of_ne {σ : ℕ} {x : BitString σ}
    (hx : x ≠ allOnesBitString σ) :
    bitStringToNat x < bitStringToNat (allOnesBitString σ) :=
  lt_of_le_of_ne (bitStringToNat_le_allOnes x) fun heq => hx (bitStringToNat_injective heq)

private theorem sum_count_ofFn_eq_card {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (u : Fin N → α) : ∑ y : α, (List.ofFn u).count y = N := by
  simp_rw [count_ofFn_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset α)) (f := u) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

/-- Padding an arbitrary-length array `v : Fin N → BitString σ` with `allOnesBitString σ` up to
`2 ^ p` (`N ≤ 2 ^ p`), running Algorithm 1 (`kbs`), and slicing the first `N` entries produces a
monotone permutation of `v`. -/
theorem kbs_padMax_prefix_perm {N p σ : ℕ} (hN : N ≤ 2 ^ p) (k : ℕ)
    (v : Fin N → BitString σ) :
    let input : Fin (2 ^ p) → BitString σ := fun idx =>
      if h : idx.val < N then v ⟨idx.val, h⟩ else allOnesBitString σ
    let sorted : Fin N → BitString σ := fun idx =>
      kbs bitStringToNat k p input (Fin.castLE hN idx)
    (List.ofFn sorted).Perm (List.ofFn v) ∧
      Monotone (fun idx => bitStringToNat (sorted idx)) := by
  intro input sorted
  let fullSorted : Fin (2 ^ p) → BitString σ := kbs bitStringToNat k p input
  have hperm_full : (List.ofFn fullSorted).Perm (List.ofFn input) :=
    kbs_perm bitStringToNat k p input
  have hmono_full : Monotone (fun idx => bitStringToNat (fullSorted idx)) :=
    monotone_kbs bitStringToNat k p input
  refine ⟨?_, fun i j hij => hmono_full (show Fin.castLE hN i ≤ Fin.castLE hN j from hij)⟩
  have hlt_N : ∀ (x : BitString σ), x ≠ allOnesBitString σ →
      ∀ j : Fin (2 ^ p), fullSorted j = x → j.val < N := by
    intro x hx j hj
    by_contra hge
    have hj_ge : N ≤ j.val := by omega
    have hN1_le : N + 1 ≤ 2 ^ p := by omega
    have hcard_lt : N + 1 ≤
        (Finset.univ.filter fun i : Fin (2 ^ p) => fullSorted i ≠ allOnesBitString σ).card := by
      let emb : Fin (N + 1) ↪ Fin (2 ^ p) :=
        ⟨Fin.castLE hN1_le, Fin.castLE_injective hN1_le⟩
      have hsub : Finset.univ.map emb ⊆
          Finset.univ.filter fun i : Fin (2 ^ p) => fullSorted i ≠ allOnesBitString σ := by
        intro i hi
        rw [Finset.mem_map] at hi
        obtain ⟨t, _, rfl⟩ := hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hle : emb t ≤ j := show (emb t).val ≤ j.val by simp [emb]; omega
        have hnat_lt : bitStringToNat (fullSorted (emb t)) <
            bitStringToNat (allOnesBitString σ) := by
          have h1 : bitStringToNat (fullSorted (emb t)) ≤ bitStringToNat (fullSorted j) :=
            hmono_full hle
          rw [hj] at h1
          exact lt_of_le_of_lt h1 (bitStringToNat_lt_allOnes_of_ne hx)
        intro heq
        rw [heq] at hnat_lt
        exact lt_irrefl _ hnat_lt
      calc
        N + 1 = (Finset.univ : Finset (Fin (N + 1))).card := (Fintype.card_fin (N + 1)).symm
        _ = (Finset.univ.map emb).card := (Finset.card_map _).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hne_card_eq :
        (Finset.univ.filter fun i : Fin (2 ^ p) => fullSorted i ≠ allOnesBitString σ).card =
        (Finset.univ.filter fun i : Fin (2 ^ p) => input i ≠ allOnesBitString σ).card := by
      have hcnt := List.perm_iff_count.mp hperm_full (allOnesBitString σ)
      rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter] at hcnt
      have hcomp1 :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ p))))
          (p := fun i => fullSorted i = allOnesBitString σ)
      have hcomp2 :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ p))))
          (p := fun i => input i = allOnesBitString σ)
      simp only [Finset.card_univ, Fintype.card_fin] at hcomp1 hcomp2
      simp only [ne_eq]
      omega
    have hinput_le :
        (Finset.univ.filter fun i : Fin (2 ^ p) => input i ≠ allOnesBitString σ).card ≤ N := by
      have hsub : (Finset.univ.filter fun i : Fin (2 ^ p) => input i ≠ allOnesBitString σ) ⊆
          Finset.univ.map ⟨Fin.castLE hN, Fin.castLE_injective hN⟩ := by
        intro i hi
        have hne := (Finset.mem_filter.mp hi).2
        have hilt : i.val < N := by
          by_contra hgei
          apply hne
          simp [input, hgei]
        rw [Finset.mem_map]
        exact ⟨⟨i.val, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      calc
        _ ≤ (Finset.univ.map ⟨Fin.castLE hN, Fin.castLE_injective hN⟩).card :=
          Finset.card_le_card hsub
        _ = (Finset.univ : Finset (Fin N)).card := Finset.card_map _
        _ = N := Fintype.card_fin N
    omega
  have hcount_ne : ∀ (x : BitString σ), x ≠ allOnesBitString σ →
      (List.ofFn sorted).count x = (List.ofFn v).count x := by
    intro x hx
    have hc1 : (List.ofFn sorted).count x = (List.ofFn fullSorted).count x := by
      rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
      refine Finset.card_bij (fun i _ => Fin.castLE hN i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
        (fun j hj => ?_)
      have hjx := (Finset.mem_filter.mp hj).2
      have hjlt := hlt_N x hx j hjx
      exact ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx⟩, Fin.ext rfl⟩
    have hc2 : (List.ofFn input).count x = (List.ofFn v).count x := by
      rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
      symm
      refine Finset.card_bij (fun i _ => Fin.castLE hN i)
        (fun i hi => ?_) (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab)) (fun j hj => ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [input, Fin.val_castLE, i.isLt, ↓reduceDIte]
        exact (Finset.mem_filter.mp hi).2
      · have hjx := (Finset.mem_filter.mp hj).2
        have hjlt : j.val < N := by
          by_contra hgej
          apply hx
          rw [← hjx]
          simp [input, hgej]
        refine ⟨⟨j.val, hjlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        simpa [input, hjlt] using hjx
    rw [hc1, List.perm_iff_count.mp hperm_full x, hc2]
  rw [List.perm_iff_count]
  intro x
  by_cases hx : x = allOnesBitString σ
  · subst hx
    have hs1 := sum_count_ofFn_eq_card sorted
    have hs2 := sum_count_ofFn_eq_card v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (allOnesBitString σ))] at hs1 hs2
    have hsum_eq :
        ∑ y ∈ Finset.univ.erase (allOnesBitString σ), (List.ofFn sorted).count y =
        ∑ y ∈ Finset.univ.erase (allOnesBitString σ), (List.ofFn v).count y :=
      Finset.sum_congr rfl fun y hy => hcount_ne y (Finset.mem_erase.mp hy).1
    omega
  · exact hcount_ne x hx

/-- **Stage 1 → Stage 2 Bridge**: sorting the concatenated duplicate-free inputs of `m` parties via
Algorithm 1 (`kbs`) — padded with `allOnesBitString σ` when `m * n < 2 ^ p` — satisfies
`IsSortedUnion` with respect to `bitStringToNat` ordering for arbitrary `m` and `n`
(`m * n ≤ 2 ^ p`). -/
theorem isSortedUnion_kbs {m n p σ : ℕ} (hmn : m * n ≤ 2 ^ p) (k : ℕ)
    (sets : Fin m → Finset (BitString σ)) (hcard : ∀ q : Fin m, (sets q).card = n)
    (enum : Fin m → Fin n → BitString σ)
    (henum_bij : ∀ q : Fin m, ∀ x : BitString σ,
      (Finset.univ.filter fun j : Fin n => enum q j = x).card = if x ∈ sets q then 1 else 0) :
    let input : Fin (2 ^ p) → BitString σ := fun idx =>
      if h : idx.val < m * n then
        let qr := finProdFinEquiv.symm ⟨idx.val, h⟩
        enum qr.1 qr.2
      else
        allOnesBitString σ
    let sorted : Fin (m * n) → BitString σ := fun idx =>
      kbs bitStringToNat k p input (Fin.castLE hmn idx)
    IsSortedUnion (α := Fin (2 ^ σ))
      (fun q => (sets q).image (bitStringEquivFin σ))
      (fun idx => bitStringEquivFin σ (sorted idx)) := by
  intro input sorted
  let v : Fin (m * n) → BitString σ := fun idx =>
    let qr := finProdFinEquiv.symm idx
    enum qr.1 qr.2
  have hinput_eq : input = fun idx : Fin (2 ^ p) =>
      if h : idx.val < m * n then v ⟨idx.val, h⟩ else allOnesBitString σ := rfl
  have hpref := kbs_padMax_prefix_perm hmn k v
  change (List.ofFn sorted).Perm (List.ofFn v) ∧
    Monotone (fun idx => bitStringToNat (sorted idx)) at hpref
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    change (bitStringEquivFin σ (sorted i)).val ≤ (bitStringEquivFin σ (sorted j)).val
    simp only [bitStringEquivFin_val]
    exact hpref.2 hij
  · intro q
    rw [Finset.card_image_of_injective _ (bitStringEquivFin σ).injective, hcard q]
  · intro y
    let x := (bitStringEquivFin σ).symm y
    have hy : bitStringEquivFin σ x = y := (bitStringEquivFin σ).apply_symm_apply y
    rw [count_ofFn_eq_card_filter]
    have hfilt : (Finset.univ.filter fun j : Fin (m * n) => bitStringEquivFin σ (sorted j) = y) =
        (Finset.univ.filter fun j : Fin (m * n) => sorted j = x) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hy, Equiv.apply_eq_iff_eq]
    rw [hfilt, ← count_ofFn_eq_card_filter, List.perm_iff_count.mp hpref.1 x,
      count_ofFn_eq_card_filter]
    have hcast_card :
        (Finset.univ.filter fun idx : Fin (m * n) => v idx = x).card =
        (Finset.univ.filter fun qr : Fin m × Fin n => enum qr.1 qr.2 = x).card := by
      refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx)
        (fun idx hidx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
        (fun a _ b _ hab => finProdFinEquiv.symm.injective hab)
        (fun qr hqr => ⟨finProdFinEquiv qr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp [v]
          rw [Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp hqr).2⟩, by simp⟩)
    rw [hcast_card]
    have hsum :
        (Finset.univ.filter fun qr : Fin m × Fin n => enum qr.1 qr.2 = x).card =
        ∑ q : Fin m, (Finset.univ.filter fun r : Fin n => enum q r = x).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum]
    have hmem : ∀ q : Fin m, (y ∈ (sets q).image (bitStringEquivFin σ)) ↔ x ∈ sets q := by
      intro q; simp [← hy]
    simp only [henum_bij, hmem, Finset.card_filter]

/-- Under `IsSortedUnion`, every element appears at most `m` times in `l`. -/
theorem IsSortedUnion.count_le {α : Type*} [LinearOrder α] {m n : ℕ}
    {sets : Fin m → Finset α} {l : Fin (m * n) → α} (h : IsSortedUnion sets l) (x : α) :
    (List.ofFn l).count x ≤ m := by
  rw [h.2.2 x]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Under `IsSortedUnion`, an element appears `m` times in `l` iff it belongs to
`multiPartyIntersection hm sets`. -/
theorem IsSortedUnion.count_eq_iff_mem_intersection {α : Type*} [LinearOrder α] {m n : ℕ}
    (hm : 0 < m) {sets : Fin m → Finset α} {l : Fin (m * n) → α} (h : IsSortedUnion sets l)
    (x : α) :
    (List.ofFn l).count x = m ↔ x ∈ multiPartyIntersection hm sets := by
  rw [h.2.2 x, mem_multiPartyIntersection]
  constructor
  · intro hcard p
    have huniv : (Finset.univ.filter fun q : Fin m => x ∈ sets q) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hp : p ∈ Finset.univ.filter fun q : Fin m => x ∈ sets q := by rw [huniv]; simp
    exact (Finset.mem_filter.mp hp).2
  · intro hall
    have huniv : (Finset.univ.filter fun q : Fin m => x ∈ sets q) = Finset.univ := by
      ext q; simp [hall q]
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Core structural lemma for Stage 2: in a sorted union `l` of `m` duplicate-free size-`n` sets
(`0 < m`), an endpoint match `l[i] = l[i + m - 1]` holds iff `l[i] ∈ multiPartyIntersection hm sets`
and `[i, i + m - 1]` is the exact set of all occurrences of `l[i]` in `l`. -/
theorem IsSortedUnion.endpoint_eq_iff {α : Type*} [LinearOrder α] {m n : ℕ} (hm : 0 < m)
    {sets : Fin m → Finset α} {l : Fin (m * n) → α} (h : IsSortedUnion sets l)
    (i : ℕ) (hi : i + m - 1 < m * n) :
    l ⟨i, by omega⟩ = l ⟨i + m - 1, hi⟩ ↔
      l ⟨i, by omega⟩ ∈ multiPartyIntersection hm sets ∧
        ∀ j : Fin (m * n), l j = l ⟨i, by omega⟩ ↔ i ≤ j.val ∧ j.val ≤ i + m - 1 := by
  set x := l ⟨i, by omega⟩
  constructor
  · intro heq
    have hall := (nonAdjacent_eq_iff h.1 i hm hi).mpr heq
    let interval : Finset (Fin (m * n)) :=
      Finset.univ.filter fun j : Fin (m * n) => i ≤ j.val ∧ j.val ≤ i + m - 1
    let occ : Finset (Fin (m * n)) :=
      Finset.univ.filter fun j : Fin (m * n) => l j = x
    have hsub : interval ⊆ occ := fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hj'.1 hj'.2⟩
    have hcard_int : interval.card = m := by
      have hbij : interval = (Finset.range m).attach.image
          (fun t => ⟨i + t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
        ext j
        simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨j.val - i, by omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, ht, hjeq⟩
          have hv := congrArg Fin.val hjeq
          dsimp at hv
          omega
      rw [hbij, Finset.card_image_of_injective _
          (fun a b hab => Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)),
        Finset.card_attach, Finset.card_range]
    have hle_m : occ.card ≤ m := by
      rw [← count_ofFn_eq_card_filter]
      exact h.count_le x
    have hge_m : m ≤ occ.card := hcard_int.ge.trans (Finset.card_le_card hsub)
    have hcard_occ : occ.card = m := le_antisymm hle_m hge_m
    have hmem : x ∈ multiPartyIntersection hm sets :=
      (h.count_eq_iff_mem_intersection hm x).mp (by rwa [count_ofFn_eq_card_filter])
    have heq_set : interval = occ := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨hmem, fun j => ?_⟩
    have hj_iff : j ∈ occ ↔ j ∈ interval := by rw [heq_set]
    simpa only [occ, interval, Finset.mem_filter, Finset.mem_univ, true_and] using hj_iff
  · rintro ⟨_, hiff⟩
    exact (hiff ⟨i + m - 1, hi⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩ |>.symm

/-- **Property 2: Obliviousness of matched elements** (Section 4.2, L741):
in any consecutive window `[s, s + 2m - 2]` of `2m - 1` elements of a sorted union `l` of `m`
duplicate-free size-`n` sets (`0 < m`),
1. at most one offset `j ∈ Fin m` produces a match `l[s + j] = l[s + j + m - 1]`, and
2. whenever a match occurs at offset `j`, its value equals the middle element `l[s + m - 1]`. -/
theorem window_unique_match_and_middle {α : Type*} [LinearOrder α] {m n : ℕ} (hm : 0 < m)
    {sets : Fin m → Finset α} {l : Fin (m * n) → α} (h : IsSortedUnion sets l)
    (s : ℕ) (hs : s + (2 * m - 2) < m * n) :
    (∀ j₁ j₂ : Fin m,
      l ⟨s + j₁.val, by omega⟩ = l ⟨s + j₁.val + m - 1, by omega⟩ →
      l ⟨s + j₂.val, by omega⟩ = l ⟨s + j₂.val + m - 1, by omega⟩ →
      j₁ = j₂) ∧
    (∀ j : Fin m,
      l ⟨s + j.val, by omega⟩ = l ⟨s + j.val + m - 1, by omega⟩ →
      l ⟨s + j.val, by omega⟩ = l ⟨s + m - 1, by omega⟩ ∧
        l ⟨s + m - 1, by omega⟩ ∈ multiPartyIntersection hm sets) := by
  have hmid : ∀ j : Fin m,
      l ⟨s + j.val, by omega⟩ = l ⟨s + j.val + m - 1, by omega⟩ →
      l ⟨s + j.val, by omega⟩ = l ⟨s + m - 1, by omega⟩ ∧
        l ⟨s + m - 1, by omega⟩ ∈ multiPartyIntersection hm sets := by
    intro j heq
    have hprop := (h.endpoint_eq_iff hm (s + j.val) (by omega)).mp heq
    have hmeq : l ⟨s + m - 1, by omega⟩ = l ⟨s + j.val, by omega⟩ :=
      (hprop.2 ⟨s + m - 1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
    exact ⟨hmeq.symm, hmeq.symm ▸ hprop.1⟩
  refine ⟨fun j₁ j₂ heq₁ heq₂ => ?_, hmid⟩
  have hm1 := (hmid j₁ heq₁).1
  have hm2 := (hmid j₂ heq₂).1
  have hprop1 := (h.endpoint_eq_iff hm (s + j₁.val) (by omega)).mp heq₁
  have hprop2 := (h.endpoint_eq_iff hm (s + j₂.val) (by omega)).mp heq₂
  have h12 : l ⟨s + j₂.val, by omega⟩ = l ⟨s + j₁.val, by omega⟩ := hm2.trans hm1.symm
  have h21 : l ⟨s + j₁.val, by omega⟩ = l ⟨s + j₂.val, by omega⟩ := h12.symm
  have hb1 := (hprop1.2 ⟨s + j₂.val, by omega⟩).mp h12
  have hb2 := (hprop2.2 ⟨s + j₁.val, by omega⟩).mp h21
  dsimp at hb1 hb2
  exact Fin.ext (by omega)

/-! ### Functional Compare Specification and Exact Multiset Correctness -/

/-- Functional indicator-tagged Compare output on `l : Fin (m * n) → α` (`0 < m`, `0 < n`):
window `r < n - 1` tests the `m` non-adjacent pairs in `[r*m, r*m + 2m - 2]` and pairs the OR-flag
with the middle element `l[r*m + m - 1]`; the final window `r = n - 1` tests `l[(n-1)*m] = l[mn-1]`
and pairs the flag with `l[mn - 1]`. -/
def compareTagged {α : Type*} [DecidableEq α] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (l : Fin (m * n) → α) : Fin n → Bool × α := fun r =>
  if hr : r.val + 1 < n then
    let flag := decide (∃ j : Fin m,
      l ⟨r.val * m + j.val, by have := mul_window_end_lt hm hr j.isLt; omega⟩ =
        l ⟨r.val * m + j.val + m - 1, mul_window_end_lt hm hr j.isLt⟩)
    (flag, l ⟨r.val * m + m - 1, by have := mul_window_span_lt hm hr; omega⟩)
  else
    let flag := decide (l ⟨(n - 1) * m, tail_start_lt hm hn⟩ =
      l ⟨m * n - 1, mul_sub_one_lt_self hm hn⟩)
    (flag, l ⟨m * n - 1, mul_sub_one_lt_self hm hn⟩)

/-- Functional masked Compare output with dummy value `dummy` (`0^σ` in Section 4.2, L743). -/
def compareMasked {α : Type*} [DecidableEq α] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (dummy : α) (l : Fin (m * n) → α) : Fin n → α := fun r =>
  let p := compareTagged hm hn l r
  if p.1 then p.2 else dummy

/-- Exact existence and uniqueness of the matching window for every intersection element:
for `x ∈ multiPartyIntersection hm sets`, there is a unique `r : Fin n` with
`compareTagged hm hn l r = (true, x)`, and every `true`-flagged output lies in the intersection. -/
theorem compareTagged_correct {α : Type*} [LinearOrder α] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {sets : Fin m → Finset α} {l : Fin (m * n) → α} (h : IsSortedUnion sets l) :
    (∀ r : Fin n, (compareTagged hm hn l r).1 = true →
      (compareTagged hm hn l r).2 ∈ multiPartyIntersection hm sets) ∧
    (∀ x ∈ multiPartyIntersection hm sets,
      ∃! r : Fin n, compareTagged hm hn l r = (true, x)) := by
  have hmatch_iff : ∀ (r : Fin n) (x : α),
      compareTagged hm hn l r = (true, x) ↔
        ∃ i : ℕ, ∃ hi : i + m - 1 < m * n,
          i / m = r.val ∧ l ⟨i, by omega⟩ = l ⟨i + m - 1, hi⟩ ∧ l ⟨i, by omega⟩ = x := by
    intro r x
    unfold compareTagged
    by_cases hr : r.val + 1 < n
    · have hspan := mul_window_span_lt hm hr
      simp only [hr, ↓reduceDIte, Prod.mk.injEq, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨j, heq⟩, hval⟩
        have hwin := (window_unique_match_and_middle hm h (r.val * m) hspan).2 j heq
        refine ⟨r.val * m + j.val, mul_window_end_lt hm hr j.isLt, ?_, heq, hwin.1.trans hval⟩
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
      · rintro ⟨i, hi, hdiv, heq, hval⟩
        have hjlt : i % m < m := Nat.mod_lt i hm
        have hieq : i = r.val * m + i % m := by
          have hdm := Nat.div_add_mod i m
          rw [hdiv, Nat.mul_comm] at hdm
          omega
        have heq' : l ⟨r.val * m + i % m, by have := mul_window_end_lt hm hr hjlt; omega⟩ =
            l ⟨r.val * m + i % m + m - 1, mul_window_end_lt hm hr hjlt⟩ := by
          convert heq using 2 <;> exact Fin.ext (by dsimp; omega)
        have hwin := (window_unique_match_and_middle hm h (r.val * m) hspan).2 ⟨i % m, hjlt⟩ heq'
        refine ⟨⟨⟨i % m, hjlt⟩, heq'⟩, ?_⟩
        rw [← hwin.1]
        convert hval using 2
        exact Fin.ext (by dsimp; omega)
    · have hreq : r.val = n - 1 := by have := r.isLt; omega
      have htail_eq := tail_start_add_eq (m := m) hn
      simp only [hr, ↓reduceDIte, Prod.mk.injEq, decide_eq_true_eq]
      constructor
      · rintro ⟨heq, hval⟩
        refine ⟨(n - 1) * m, by omega, ?_, ?_, ?_⟩
        · rw [Nat.mul_div_cancel _ hm, hreq]
        · convert heq using 2
          exact Fin.ext (by dsimp; omega)
        · exact heq.trans hval
      · rintro ⟨i, hi, hdiv, heq, hval⟩
        have hi_le : i ≤ (n - 1) * m := by omega
        have hi_ge : (n - 1) * m ≤ i := by
          have hdm := Nat.div_add_mod i m
          rw [hdiv, hreq, Nat.mul_comm] at hdm
          omega
        have hieq : i = (n - 1) * m := le_antisymm hi_le hi_ge
        have heq' : l ⟨(n - 1) * m, tail_start_lt hm hn⟩ =
            l ⟨m * n - 1, mul_sub_one_lt_self hm hn⟩ := by
          convert heq using 2 <;> exact Fin.ext (by dsimp; omega)
        refine ⟨heq', heq'.symm.trans ?_⟩
        convert hval using 2
        exact Fin.ext (by dsimp; omega)
  constructor
  · intro r hflag
    have hpair : compareTagged hm hn l r = (true, (compareTagged hm hn l r).2) :=
      Prod.ext hflag rfl
    obtain ⟨i, hi, _, heq, hval⟩ := (hmatch_iff r _).mp hpair
    rw [← hval]
    exact ((h.endpoint_eq_iff hm i hi).mp heq).1
  · intro x hx
    let occ : Finset (Fin (m * n)) := Finset.univ.filter fun j : Fin (m * n) => l j = x
    have hcard_occ : occ.card = m := by
      rw [← count_ofFn_eq_card_filter]
      exact (h.count_eq_iff_mem_intersection hm x).mpr hx
    have hne : occ.Nonempty := Finset.card_pos.mp (by omega)
    let jmin : Fin (m * n) := occ.min' hne
    have hjmin_mem : l jmin = x := (Finset.mem_filter.mp (occ.min'_mem hne)).2
    have hocc_sub : ∀ j : Fin (m * n), l j = x → jmin.val ≤ j.val := fun j hj =>
      occ.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have hlt_max : jmin.val + m - 1 < m * n := by
      have hsub : occ ⊆ Finset.univ.filter fun j : Fin (m * n) => jmin.val ≤ j.val := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hocc_sub j (Finset.mem_filter.mp hj).2⟩
      have hcard_ge : (Finset.univ.filter fun j : Fin (m * n) => jmin.val ≤ j.val).card =
          m * n - jmin.val := by
        have hbij : (Finset.univ.filter fun j : Fin (m * n) => jmin.val ≤ j.val) =
            (Finset.range (m * n - jmin.val)).attach.image
              (fun t => ⟨jmin.val + t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj; exact ⟨j.val - jmin.val, by have := j.isLt; omega, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨t, ht, hjeq⟩; have hv := congrArg Fin.val hjeq; dsimp at hv; omega
        rw [hbij, Finset.card_image_of_injective _
            (fun a b hab => Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)),
          Finset.card_attach, Finset.card_range]
      have hle := Finset.card_le_card hsub
      rw [hcard_occ, hcard_ge] at hle
      omega
    have hend : l ⟨jmin.val + m - 1, hlt_max⟩ = x := by
      by_contra hne_end
      have hgt : x < l ⟨jmin.val + m - 1, hlt_max⟩ :=
        lt_of_le_of_ne (hjmin_mem ▸ h.1 (show jmin ≤ ⟨jmin.val + m - 1, hlt_max⟩ from by
          change jmin.val ≤ jmin.val + m - 1; omega)) (Ne.symm hne_end)
      have hsub : occ ⊆ Finset.univ.filter fun j : Fin (m * n) =>
          jmin.val ≤ j.val ∧ j.val < jmin.val + m - 1 := by
        intro j hj
        have hlj : l j = x := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hocc_sub j hlj, ?_⟩
        by_contra hge
        have hle := h.1 (show (⟨jmin.val + m - 1, hlt_max⟩ : Fin (m * n)) ≤ j from by
          change jmin.val + m - 1 ≤ j.val; omega)
        rw [hlj] at hle
        exact not_lt_of_ge hle hgt
      have hcard_lt : (Finset.univ.filter fun j : Fin (m * n) =>
          jmin.val ≤ j.val ∧ j.val < jmin.val + m - 1).card = m - 1 := by
        have hbij : (Finset.univ.filter fun j : Fin (m * n) =>
            jmin.val ≤ j.val ∧ j.val < jmin.val + m - 1) =
            (Finset.range (m - 1)).attach.image
              (fun t => ⟨jmin.val + t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨j.val - jmin.val, by omega, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨t, ht, hjeq⟩; have hv := congrArg Fin.val hjeq; dsimp at hv; omega
        rw [hbij, Finset.card_image_of_injective _
            (fun a b hab => Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)),
          Finset.card_attach, Finset.card_range]
      have hle := Finset.card_le_card hsub
      rw [hcard_occ, hcard_lt] at hle
      omega
    have hr_lt : jmin.val / m < n := by
      rw [Nat.div_lt_iff_lt_mul hm]
      calc jmin.val < m * n := jmin.isLt
        _ = n * m := Nat.mul_comm m n
    refine ⟨⟨jmin.val / m, hr_lt⟩, ?_, ?_⟩
    · exact (hmatch_iff _ x).mpr ⟨jmin.val, hlt_max, rfl, hjmin_mem.trans hend.symm, hjmin_mem⟩
    · intro r' hr'
      obtain ⟨i', hi', hdiv', heq', hval'⟩ := (hmatch_iff r' x).mp hr'
      have hprop := (h.endpoint_eq_iff hm i' hi').mp heq'
      have hjmin_in : i' ≤ jmin.val := ((hprop.2 jmin).mp (hjmin_mem.trans hval'.symm)).1
      have hi'_ge : jmin.val ≤ i' := hocc_sub ⟨i', by omega⟩ hval'
      exact Fin.ext (by dsimp; rw [← hdiv', le_antisymm hjmin_in hi'_ge])

/-- **Exact multiset correctness of masked Compare (`compareMasked`)** (Section 4.2, L743):
whenever `dummy ∉ multiPartyIntersection hm sets`, every non-dummy element `x` occurs in
`compareMasked hm hn dummy l` with multiplicity `1` if `x ∈ multiPartyIntersection hm sets` and `0`
otherwise, while `dummy` occurs with multiplicity `n - (multiPartyIntersection hm sets).card`. -/
theorem compareMasked_count_eq {α : Type*} [LinearOrder α] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {sets : Fin m → Finset α} {l : Fin (m * n) → α} (h : IsSortedUnion sets l)
    {dummy : α} (hdummy : dummy ∉ multiPartyIntersection hm sets) :
    (∀ x ≠ dummy, (List.ofFn (compareMasked hm hn dummy l)).count x =
      if x ∈ multiPartyIntersection hm sets then 1 else 0) ∧
    (List.ofFn (compareMasked hm hn dummy l)).count dummy =
      n - (multiPartyIntersection hm sets).card := by
  have hcorr := compareTagged_correct hm hn h
  have hnon : ∀ x ≠ dummy, (List.ofFn (compareMasked hm hn dummy l)).count x =
      if x ∈ multiPartyIntersection hm sets then 1 else 0 := by
    intro x hxd
    rw [count_ofFn_eq_card_filter]
    by_cases hx : x ∈ multiPartyIntersection hm sets
    · simp only [hx, ↓reduceIte]
      obtain ⟨r₀, hr₀, huniq⟩ := hcorr.2 x hx
      have hsing : (Finset.univ.filter fun r : Fin n => compareMasked hm hn dummy l r = x) =
          {r₀} := by
        ext r
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, compareMasked]
        constructor
        · intro hval
          cases hf : (compareTagged hm hn l r).1 with
          | false =>
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hval
            exact False.elim (hxd hval.symm)
          | true =>
            simp only [hf, ↓reduceIte] at hval
            exact huniq r (Prod.ext hf hval)
        · rintro rfl; simp [hr₀]
      rw [hsing, Finset.card_singleton]
    · simp only [hx, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hval
      unfold compareMasked at hval
      cases hf : (compareTagged hm hn l r).1 with
      | false => simp only [hf, Bool.false_eq_true, ↓reduceIte] at hval; exact hxd hval.symm
      | true =>
        simp only [hf, ↓reduceIte] at hval
        exact hx (hval ▸ hcorr.1 r hf)
  refine ⟨hnon, ?_⟩
  rw [count_ofFn_eq_card_filter]
  have hcompl : (Finset.univ.filter fun r : Fin n => compareMasked hm hn dummy l r = dummy) =
      (Finset.univ.filter fun r : Fin n => (compareTagged hm hn l r).1 = false) := by
    ext r
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, compareMasked]
    cases hf : (compareTagged hm hn l r).1 with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_eq_false, iff_false]
      intro hval
      exact hdummy (hval ▸ hcorr.1 r hf)
  have htrue_card :
      (Finset.univ.filter fun r : Fin n => (compareTagged hm hn l r).1 = true).card =
        (multiPartyIntersection hm sets).card := by
    refine Finset.card_bij (fun r _ => (compareTagged hm hn l r).2)
      (fun r hr => hcorr.1 r (Finset.mem_filter.mp hr).2)
      (fun r₁ hr₁ r₂ hr₂ heq => ?_)
      (fun x hx => ?_)
    · have hf1 := (Finset.mem_filter.mp hr₁).2
      have hf2 := (Finset.mem_filter.mp hr₂).2
      obtain ⟨r₀, _, huniq⟩ := hcorr.2 _ (hcorr.1 r₁ hf1)
      exact (huniq r₁ (Prod.ext hf1 rfl)).trans (huniq r₂ (Prod.ext hf2 heq.symm)).symm
    · obtain ⟨r₀, hr₀, _⟩ := hcorr.2 x hx
      exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hr₀⟩,
        congrArg Prod.snd hr₀⟩
  have hpart :
      (Finset.univ.filter fun r : Fin n => (compareTagged hm hn l r).1 = true).card +
      (Finset.univ.filter fun r : Fin n => (compareTagged hm hn l r).1 = false).card = n := by
    have hdisj : Disjoint
        (Finset.univ.filter fun r : Fin n => (compareTagged hm hn l r).1 = true)
        (Finset.univ.filter fun r : Fin n => (compareTagged hm hn l r).1 = false) := by
      rw [Finset.disjoint_filter]
      intro r _ h1 h2; rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter fun r : Fin n => (compareTagged hm hn l r).1 = true) ∪
        (Finset.univ.filter fun r : Fin n => (compareTagged hm hn l r).1 = false) =
          Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases (compareTagged hm hn l r).1 <;> simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  rw [hcompl]
  omega

/-! ### Duplicate-Selection and Compare Boolean Circuits (Figure 6, L763–765) -/

/-- `(2m' + 1)`-window match-flag circuit over `Zhegalkin.signature`: computes the OR of the
`m' + 1` non-adjacent equality checks `w[j] = w[j + m']` using `(m' + 1) * (σ - 1) + m'` AND gates.
-/
def dupSelectWindowFlagCircuit (m' σ : ℕ) :
    Circuit Zhegalkin.signature ((2 * m' + 1) * σ) 1 :=
  let eqs : Circuit Zhegalkin.signature ((2 * m' + 1) * σ) (m' + 1) :=
    Circuit.pi fun j : Fin (m' + 1) =>
      let wire : Fin (σ + σ) → Fin ((2 * m' + 1) * σ) :=
        Fin.addCases
          (fun b => finProdFinEquiv (⟨j.val, by omega⟩, b))
          (fun b => finProdFinEquiv (⟨j.val + m', by omega⟩, b))
      (eqBitStringCircuit σ).comp (Circuit.wiring Zhegalkin.signature wire)
  (orFoldCircuit m').comp eqs

/-- Exact non-free gate count of `dupSelectWindowFlagCircuit m' σ`. -/
@[simp]
theorem andCost_dupSelectWindowFlagCircuit (m' σ : ℕ) :
    (dupSelectWindowFlagCircuit m' σ).program.cost andCost =
      (m' + 1) * (σ - 1) + m' := by
  simp only [dupSelectWindowFlagCircuit, Circuit.cost_program_comp, Circuit.cost_program_pi,
    Circuit.cost_program_wiring, andCost_eqBitStringCircuit, andCost_orFoldCircuit, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Evaluating `dupSelectWindowFlagCircuit m' σ` tests whether some `j : Fin (m' + 1)` satisfies
`w[j] = w[j + m']`. -/
theorem eval_dupSelectWindowFlagCircuit (m' σ : ℕ)
    (w : Fin (2 * m' + 1) → BitString σ) :
    (dupSelectWindowFlagCircuit m' σ).eval Zhegalkin.interpretation
        (BitString.blocksEquiv.symm w) 0 =
      decide (∃ j : Fin (m' + 1), w ⟨j.val, by omega⟩ = w ⟨j.val + m', by omega⟩) := by
  rw [Bool.eq_iff_iff]
  simp only [dupSelectWindowFlagCircuit, Circuit.eval_comp, eval_orFoldCircuit_eq_true,
    Circuit.eval_pi, Circuit.eval_wiring, decide_eq_true_eq]
  refine exists_congr fun j => ?_
  have hw : BitString.blocksEquiv.symm w ∘
      Fin.addCases
        (fun b : Fin σ => finProdFinEquiv ((⟨j.val, by omega⟩ : Fin (2 * m' + 1)), b))
        (fun b : Fin σ => finProdFinEquiv ((⟨j.val + m', by omega⟩ : Fin (2 * m' + 1)), b)) =
      Fin.append (w ⟨j.val, by omega⟩) (w ⟨j.val + m', by omega⟩) := by
    funext k
    cases k using Fin.addCases with
    | left b =>
      simp only [Function.comp_apply, Fin.addCases_left, BitString.blocksEquiv_symm_apply,
        Equiv.symm_apply_apply, Fin.append_left]
    | right b =>
      simp only [Function.comp_apply, Fin.addCases_right, BitString.blocksEquiv_symm_apply,
        Equiv.symm_apply_apply, Fin.append_right]
  rw [hw, eval_eqBitStringCircuit_eq_true]

/-- `(2m' + 1)`-duplicate-selection circuit (Section 4.2, Figure 6a, L743 & L763) for `m = m' + 1`
parties: outputs the middle element `w[m']` if any of the `m' + 1` non-adjacent pairs match, else
`0^σ`. -/
def dupSelectWindowCircuit (m' σ : ℕ) :
    Circuit Zhegalkin.signature ((2 * m' + 1) * σ) σ :=
  let midWire : Fin σ → Fin ((2 * m' + 1) * σ) :=
    fun b => finProdFinEquiv (⟨m', by omega⟩, b)
  (maskBitStringCircuit σ).comp
    ((dupSelectWindowFlagCircuit m' σ).append (Circuit.wiring Zhegalkin.signature midWire))

/-- Exact non-free gate count of `dupSelectWindowCircuit m' σ` (`m = m' + 1` parties, L763 & L765):
`(m + 1) * σ - 1 = (m' + 2) * σ - 1` for `σ ≥ 1`. -/
theorem andCost_dupSelectWindowCircuit (m' : ℕ) {σ : ℕ} (hσ : 1 ≤ σ) :
    (dupSelectWindowCircuit m' σ).program.cost andCost = (m' + 2) * σ - 1 := by
  simp only [dupSelectWindowCircuit, Circuit.cost_program_comp, Circuit.cost_program_append,
    Circuit.cost_program_wiring, andCost_dupSelectWindowFlagCircuit,
    andCost_maskBitStringCircuit, add_zero]
  have hmul : (m' + 1) * (σ - 1) + (m' + 1) = (m' + 1) * σ := by
    cases σ with | zero => omega | succ σ' => simp [Nat.mul_succ]
  have hmul2 : (m' + 2) * σ = (m' + 1) * σ + σ := by ring
  omega

/-- Specializing `dupSelectWindowCircuit` to `m = 3` (`m' = 2`) gives the `5`-duplicate-selection
circuit of Figure 6a with `4 * σ - 1` non-free gates (L763). -/
theorem andCost_dupSelectWindowCircuit_three {σ : ℕ} (hσ : 1 ≤ σ) :
    (dupSelectWindowCircuit 2 σ).program.cost andCost = 4 * σ - 1 :=
  andCost_dupSelectWindowCircuit 2 hσ

/-- Evaluation of `dupSelectWindowCircuit m' σ`. -/
theorem eval_dupSelectWindowCircuit (m' σ : ℕ) (w : Fin (2 * m' + 1) → BitString σ) :
    (dupSelectWindowCircuit m' σ).eval Zhegalkin.interpretation
        (BitString.blocksEquiv.symm w) =
      if ∃ j : Fin (m' + 1), w ⟨j.val, by omega⟩ = w ⟨j.val + m', by omega⟩ then
        w ⟨m', by omega⟩
      else zeroBitString σ := by
  have hflag : (dupSelectWindowFlagCircuit m' σ).eval Zhegalkin.interpretation
      (BitString.blocksEquiv.symm w) =
      ![decide (∃ j : Fin (m' + 1), w ⟨j.val, by omega⟩ = w ⟨j.val + m', by omega⟩)] := by
    funext i; fin_cases i
    exact eval_dupSelectWindowFlagCircuit m' σ w
  have hmid : BitString.blocksEquiv.symm w ∘
      (fun b : Fin σ => finProdFinEquiv ((⟨m', by omega⟩ : Fin (2 * m' + 1)), b)) =
      w ⟨m', by omega⟩ := by
    funext b
    simp only [Function.comp_apply, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  simp only [dupSelectWindowCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    hflag, hmid, eval_maskBitStringCircuit, decide_eq_true_eq]

/-- Final-window `(m' + 1)`-duplicate-selection circuit (Section 4.2, L763):
compares endpoints `w[0]` and `w[m']` and masks `w[m']`, using `2 * σ - 1` non-free gates. -/
def dupSelectTailCircuit (m' σ : ℕ) : Circuit Zhegalkin.signature ((m' + 1) * σ) σ :=
  let eqWire : Fin (σ + σ) → Fin ((m' + 1) * σ) :=
    Fin.addCases
      (fun b => finProdFinEquiv (⟨0, by omega⟩, b))
      (fun b => finProdFinEquiv (⟨m', by omega⟩, b))
  let valWire : Fin σ → Fin ((m' + 1) * σ) :=
    fun b => finProdFinEquiv (⟨m', by omega⟩, b)
  (maskBitStringCircuit σ).comp
    (((eqBitStringCircuit σ).comp (Circuit.wiring Zhegalkin.signature eqWire)).append
      (Circuit.wiring Zhegalkin.signature valWire))

/-- Exact non-free gate count of `dupSelectTailCircuit m' σ` (L763): `2 * σ - 1` for `σ ≥ 1`. -/
theorem andCost_dupSelectTailCircuit (m' : ℕ) {σ : ℕ} (hσ : 1 ≤ σ) :
    (dupSelectTailCircuit m' σ).program.cost andCost = 2 * σ - 1 := by
  simp only [dupSelectTailCircuit, Circuit.cost_program_comp, Circuit.cost_program_append,
    Circuit.cost_program_wiring, andCost_eqBitStringCircuit, andCost_maskBitStringCircuit,
    zero_add, add_zero]
  omega

/-- Evaluation of `dupSelectTailCircuit m' σ`. -/
theorem eval_dupSelectTailCircuit (m' σ : ℕ) (w : Fin (m' + 1) → BitString σ) :
    (dupSelectTailCircuit m' σ).eval Zhegalkin.interpretation
        (BitString.blocksEquiv.symm w) =
      if w ⟨0, by omega⟩ = w ⟨m', by omega⟩ then w ⟨m', by omega⟩ else zeroBitString σ := by
  have heq : BitString.blocksEquiv.symm w ∘
      Fin.addCases
        (fun b : Fin σ => finProdFinEquiv ((⟨0, by omega⟩ : Fin (m' + 1)), b))
        (fun b : Fin σ => finProdFinEquiv ((⟨m', by omega⟩ : Fin (m' + 1)), b)) =
      Fin.append (w ⟨0, by omega⟩) (w ⟨m', by omega⟩) := by
    funext k
    cases k using Fin.addCases with
    | left b =>
      simp only [Function.comp_apply, Fin.addCases_left, BitString.blocksEquiv_symm_apply,
        Equiv.symm_apply_apply, Fin.append_left]
    | right b =>
      simp only [Function.comp_apply, Fin.addCases_right, BitString.blocksEquiv_symm_apply,
        Equiv.symm_apply_apply, Fin.append_right]
  have hflag : (eqBitStringCircuit σ).eval Zhegalkin.interpretation
      (Fin.append (w ⟨0, by omega⟩) (w ⟨m', by omega⟩)) =
      ![decide (w ⟨0, by omega⟩ = w ⟨m', by omega⟩)] := by
    funext i; fin_cases i
    exact eval_eqBitStringCircuit σ _ _
  have hval : BitString.blocksEquiv.symm w ∘
      (fun b : Fin σ => finProdFinEquiv ((⟨m', by omega⟩ : Fin (m' + 1)), b)) =
      w ⟨m', by omega⟩ := by
    funext b
    simp only [Function.comp_apply, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  simp only [dupSelectTailCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    heq, hflag, hval, eval_maskBitStringCircuit, decide_eq_true_eq]

private def compareGatherWire (m' n' σ : ℕ) :
    Fin (n' * ((2 * m' + 1) * σ) + (m' + 1) * σ) → Fin (((m' + 1) * (n' + 1)) * σ) :=
  Fin.addCases
    (fun idx =>
      let rp := finProdFinEquiv.symm idx
      let tb := finProdFinEquiv.symm rp.2
      finProdFinEquiv (⟨rp.1.val * (m' + 1) + tb.1.val, by nlinarith [rp.1.isLt, tb.1.isLt]⟩, tb.2))
    (fun idx =>
      let tb := finProdFinEquiv.symm idx
      finProdFinEquiv (⟨n' * (m' + 1) + tb.1.val, by nlinarith [tb.1.isLt]⟩, tb.2))

private def compareScatterWire (n' σ : ℕ) : Fin ((n' + 1) * σ) → Fin (n' * σ + σ) := fun idx =>
  let rb := finProdFinEquiv.symm idx
  if hlt : rb.1.val < n' then
    Fin.castAdd σ (finProdFinEquiv (⟨rb.1.val, hlt⟩, rb.2))
  else
    Fin.natAdd (n' * σ) rb.2

/-- Full Stage-2 Compare circuit (Section 4.2, Figure 6b, L763 & L765):
combines `n - 1` copies of `dupSelectWindowCircuit` and `1` copy of `dupSelectTailCircuit` to
produce `n` masked `σ`-bit outputs from the sorted `m * n` elements. -/
def compareCircuit : (m n σ : ℕ) → Circuit Zhegalkin.signature ((m * n) * σ) (n * σ)
  | m, 0, σ => Circuit.pi fun _ => constFalseCircuit ((m * 0) * σ)
  | 0, n' + 1, σ => Circuit.pi fun _ => constFalseCircuit ((0 * (n' + 1)) * σ)
  | m' + 1, n' + 1, σ =>
    let core := ((dupSelectWindowCircuit m' σ).replicate n').parallel
      (dupSelectTailCircuit m' σ)
    (Circuit.wiring Zhegalkin.signature (compareScatterWire n' σ)).comp
      (core.comp (Circuit.wiring Zhegalkin.signature (compareGatherWire m' n' σ)))

/-- **Exact non-free gate count of Stage 2 (`compareCircuit`)** (Section 4.2, L765):
`((m + 1) * σ - 1) * (n - 1) + (2 * σ - 1)` for all `m ≥ 1, n ≥ 1, σ ≥ 1`. -/
theorem andCost_compareCircuit {m n σ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hσ : 1 ≤ σ) :
    (compareCircuit m n σ).program.cost andCost =
      ((m + 1) * σ - 1) * (n - 1) + (2 * σ - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [compareCircuit, Circuit.cost_program_comp, Circuit.cost_program_wiring,
        Circuit.cost_program_parallel, Circuit.cost_program_replicate,
        andCost_dupSelectWindowCircuit m' hσ, andCost_dupSelectTailCircuit m' hσ,
        zero_add, add_zero, Nat.add_sub_cancel, Nat.mul_comm]

/-- **3-party specialization of `compareCircuit`** (Section 4.2, L763):
`(4 * n - 2) * σ - n` non-free gates for `m = 3`, `n ≥ 1`, `σ ≥ 1`. -/
theorem andCost_compareCircuit_three_parties {n σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) :
    (compareCircuit 3 n σ).program.cost andCost = (4 * n - 2) * σ - n := by
  rw [andCost_compareCircuit (by omega) hn hσ]
  cases n with
  | zero => omega
  | succ n' =>
    have h1 : 4 * (n' + 1) - 2 = 4 * n' + 2 := by omega
    rw [h1, Nat.add_sub_cancel]
    have h4eq : (3 + 1) * σ - 1 = 4 * σ - 1 := rfl
    rw [h4eq]
    have h2 : (4 * σ - 1) * n' + n' = 4 * σ * n' := by
      have hadd : (4 * σ - 1 + 1) * n' = 4 * σ * n' := by rw [Nat.sub_add_cancel (by omega)]
      linarith [Nat.add_mul (4 * σ - 1) 1 n']
    have h3 : (4 * n' + 2) * σ = 4 * σ * n' + 2 * σ := by ring
    omega

/-- **Functional equivalence of `compareCircuit` and `compareMasked`** on `m * n` sorted `σ`-bit
strings (`0 < m`, `0 < n`). -/
theorem eval_compareCircuit {m n σ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (l : Fin (m * n) → BitString σ) :
    (compareCircuit m n σ).eval Zhegalkin.interpretation (BitString.blocksEquiv.symm l) =
      BitString.blocksEquiv.symm (compareMasked hm hn (zeroBitString σ) l) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases n with
    | zero => omega
    | succ n' =>
      have hwin_blk : ∀ r : Fin n',
          BitString.block ((BitString.blocksEquiv.symm l ∘ compareGatherWire m' n' σ) ∘
            Fin.castAdd ((m' + 1) * σ)) r =
          BitString.blocksEquiv.symm (fun t : Fin (2 * m' + 1) =>
            l ⟨r.val * (m' + 1) + t.val, by nlinarith [r.isLt, t.isLt]⟩) := by
        intro r
        funext idx
        obtain ⟨⟨t, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
        simp only [BitString.block_apply, Function.comp_apply, compareGatherWire, Fin.addCases_left,
          Equiv.symm_apply_apply, BitString.blocksEquiv_symm_apply]
      have htail_blk : (BitString.blocksEquiv.symm l ∘ compareGatherWire m' n' σ) ∘
          Fin.natAdd (n' * ((2 * m' + 1) * σ)) =
          BitString.blocksEquiv.symm (fun t : Fin (m' + 1) =>
            l ⟨n' * (m' + 1) + t.val, by nlinarith [t.isLt]⟩) := by
        funext idx
        obtain ⟨⟨t, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
        simp only [Function.comp_apply, compareGatherWire, Fin.addCases_right,
          Equiv.symm_apply_apply, BitString.blocksEquiv_symm_apply]
      funext idx
      obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [compareCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_parallel,
        Function.comp_apply, compareScatterWire, Equiv.symm_apply_apply,
        BitString.blocksEquiv_symm_apply, compareMasked, compareTagged]
      by_cases hr : r.val < n'
      · have hr' : r.val + 1 < n' + 1 := by omega
        simp only [hr, hr', ↓reduceDIte, Fin.append_left, Circuit.eval_replicate_apply,
          hwin_blk ⟨r.val, hr⟩, eval_dupSelectWindowCircuit]
        have heq_ex : (∃ j : Fin (m' + 1),
            l ⟨r.val * (m' + 1) + j.val, by have := mul_window_end_lt hm hr' j.isLt; omega⟩ =
              l ⟨r.val * (m' + 1) + (j.val + m'),
                by have := mul_window_end_lt hm hr' j.isLt; omega⟩) ↔
            (∃ j : Fin (m' + 1),
              l ⟨r.val * (m' + 1) + j.val, by have := mul_window_end_lt hm hr' j.isLt; omega⟩ =
                l ⟨r.val * (m' + 1) + j.val + (m' + 1) - 1, mul_window_end_lt hm hr' j.isLt⟩) := by
          refine exists_congr fun j => ?_
          have hfin : (⟨r.val * (m' + 1) + (j.val + m'),
              by have := mul_window_end_lt hm hr' j.isLt; omega⟩ : Fin ((m' + 1) * (n' + 1))) =
              ⟨r.val * (m' + 1) + j.val + (m' + 1) - 1, mul_window_end_lt hm hr' j.isLt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
        have hmid_fin : (⟨r.val * (m' + 1) + m',
            by have := mul_window_span_lt hm hr'; omega⟩ : Fin ((m' + 1) * (n' + 1))) =
            ⟨r.val * (m' + 1) + (m' + 1) - 1, by have := mul_window_span_lt hm hr'; omega⟩ :=
          Fin.ext rfl
        simp only [heq_ex, hmid_fin, decide_eq_true_eq]
      · have hr' : ¬ r.val + 1 < n' + 1 := by omega
        simp only [hr, hr', ↓reduceDIte, Fin.append_right, htail_blk, eval_dupSelectTailCircuit]
        have h0 : (⟨n' * (m' + 1) + 0,
            by have h := tail_start_lt hm hn; simp only [Nat.add_sub_cancel] at h; omega⟩ :
            Fin ((m' + 1) * (n' + 1))) =
            ⟨(n' + 1 - 1) * (m' + 1), tail_start_lt hm hn⟩ := Fin.ext rfl
        have hlast : (⟨n' * (m' + 1) + m',
            by have h := tail_start_add_eq (m := m' + 1) hn
               simp only [Nat.add_sub_cancel] at h; omega⟩ :
            Fin ((m' + 1) * (n' + 1))) =
            ⟨(m' + 1) * (n' + 1) - 1, mul_sub_one_lt_self hm hn⟩ := by
          apply Fin.ext
          change n' * (m' + 1) + m' = (m' + 1) * (n' + 1) - 1
          have : (m' + 1) * (n' + 1) = n' * (m' + 1) + m' + 1 := by ring
          omega
        simp only [h0, hlast, decide_eq_true_eq]

end Papers.arxiv_2309_07406
