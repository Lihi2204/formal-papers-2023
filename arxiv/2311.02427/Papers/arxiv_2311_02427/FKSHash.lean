module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.WordRAMBits
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FKS Static Perfect Hashing and X-Fast Trie Predecessor in `Cslib.WordRAM`

This module formalizes two static Word-RAM data structures from scratch under standard Lean axioms,
used to support `O(log log A)` rank queries in Lemma 8 (`RankSelectDS.lean`):

1. **Fredman–Komlós–Szemerédi (FKS 1984) 2-level static perfect hashing**:
   Using `h_a(x) = (a * x % p) % m` for a prime `p ∈ (max U 2, 2 * max U 2]` (via Bertrand's
   postulate) and `ZMod p` field arithmetic, any set `K` of `q` keys `< U` with values `< V` fits
   in `≤ 6 * q + 1` second-level slots (`O(q * (log U + log V))` bits) with worst-case `O(1)`
   Word-RAM lookup (`fksLookupCode`, `≤ 150` instructions).
2. **Willard (1983) X-fast trie predecessor**:
   Storing every prefix `(ℓ, k / 2^(L - ℓ))` of a strictly increasing list `K` of `q` keys `< 2^L`
   together with its contiguous index interval `[minIdx, maxIdx]` in a single FKS table gives
   `O(q * L * (L + log q))` bits and worst-case `O(log L) = O(log log U)` Word-RAM predecessor
   queries (`xfastPredCode`, `≤ 220 + 180 * (Nat.log 2 L + 2)` instructions).

## Main definitions

* `Papers.arxiv_2311_02427.FKSData`, `buildFKS`, `FKSAt`, `packFKSMem`, `fksLookupCode`:
  FKS static perfect hash table and `O(1)` Word-RAM lookup program.
* `Papers.arxiv_2311_02427.XFastData`, `buildXFast`, `XFastAt`, `packXFastMem`, `xfastPredCode`:
  X-fast trie predecessor structure and `O(log log U)` Word-RAM predecessor program.

## Main results

* `Papers.arxiv_2311_02427.fks_bits_le`, `fksLookupCode_exec`: linear-slot space bound and
  `O(1)` worst-case lookup correctness.
* `Papers.arxiv_2311_02427.xfast_bits_le`, `xfastPredCode_exec`: `O(q * L²)` bit bound and
  `O(log L)` worst-case predecessor correctness.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Universal Hash Family `h_a(x) = (a * x % p) % m` -/

/-- Universal hash function modulo prime `p` into `[0, m)`. -/
def fksHash (p a m x : ℕ) : ℕ :=
  (a * x % p) % m

/-- Helper: list sum over `List.range n` equals `Finset.sum` over `Finset.range n`. -/
private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- Helper: indexing into `((List.range n).flatMap f)` at the prefix offset of `i < n`. -/
private lemma fks_getElem_flatMap_range {α : Type*} (f : ℕ → List α) {n i r : ℕ}
    (hi : i < n) (hr : r < (f i).length) :
    let off := ((List.range i).map fun j ↦ (f j).length).sum
    off + r < ((List.range n).flatMap f).length ∧
      ((List.range n).flatMap f)[off + r]'(by
        have hsplit : List.range n =
            List.range i ++ i :: (List.range (n - i - 1)).map (i + 1 + ·) := by
          have hn : n = i + (1 + (n - i - 1)) := by omega
          conv_lhs => rw [hn, List.range_add]
          congr 1; rw [List.range_add]; simp
        rw [hsplit, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append,
          List.length_flatMap]
        omega) = (f i)[r]'hr := by
  dsimp only
  have hsplit : List.range n = List.range i ++ i :: (List.range (n - i - 1)).map (i + 1 + ·) := by
    have hn : n = i + (1 + (n - i - 1)) := by omega
    conv_lhs => rw [hn, List.range_add]
    congr 1; rw [List.range_add]; simp
  have hlen : ((List.range i).flatMap f).length =
      ((List.range i).map fun j ↦ (f j).length).sum := List.length_flatMap
  have hlt : ((List.range i).map fun j ↦ (f j).length).sum + r <
      ((List.range n).flatMap f).length := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append,
      hlen]
    omega
  refine ⟨hlt, ?_⟩
  have heq : ((List.range n).flatMap f) =
      ((List.range i).flatMap f) ++
        (f i ++ ((List.range (n - i - 1)).map (i + 1 + ·)).flatMap f) := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hcast : ∀ {l₁ l₂ : List α} (h : l₁ = l₂) (k : ℕ) (hk : k < l₁.length),
      l₁[k]'hk = l₂[k]'(h ▸ hk) := by rintro l₁ l₂ rfl _ _; rfl
  rw [hcast heq _ hlt, List.getElem_append_right (by rw [hlen]; omega)]
  have hsub : ((List.range i).map fun j ↦ (f j).length).sum + r -
      ((List.range i).flatMap f).length = r := by omega
  simp only [hsub, List.getElem_append_left hr]

/-- For prime `p`, `x ≠ y < p`, and `m ≥ 1`, at most `2 * ((p - 1) / m)` multipliers
`a ∈ [1, p)` satisfy `fksHash p a m x = fksHash p a m y`. -/
theorem card_fksHash_collisions_le {p m x y : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (hx : x < p) (hy : y < p) (hxy : x ≠ y) :
    ((Finset.Ico 1 p).filter fun a ↦ fksHash p a m x = fksHash p a m y).card ≤
      2 * ((p - 1) / m) := by
  have : Fact p.Prime := ⟨hp⟩
  let q := (p - 1) / m
  let badZ : Finset (ZMod p) :=
    ((Finset.Icc 1 q).image fun k ↦ ((k * m : ℕ) : ZMod p)) ∪
    ((Finset.Icc 1 q).image fun k ↦ -((k * m : ℕ) : ZMod p))
  have hbad_card : badZ.card ≤ 2 * q := by
    calc badZ.card
        ≤ ((Finset.Icc 1 q).image fun k ↦ ((k * m : ℕ) : ZMod p)).card +
          ((Finset.Icc 1 q).image fun k ↦ -((k * m : ℕ) : ZMod p)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 q).card + (Finset.Icc 1 q).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * q := by simp [Nat.card_Icc]; omega
  let S := (Finset.Ico 1 p).filter fun a ↦ fksHash p a m x = fksHash p a m y
  let f : ℕ → ZMod p := fun a ↦ (a : ZMod p) * ((x : ZMod p) - (y : ZMod p))
  have hzmod_cancel : ∀ (c d : ℕ), c < p → d < p →
      ((c : ZMod p) * ((x : ZMod p) - (y : ZMod p)) =
        (d : ZMod p) * ((x : ZMod p) - (y : ZMod p))) → c = d := by
    intro c d hc hd heq
    have hdiff0 : ((c : ZMod p) - (d : ZMod p)) * ((x : ZMod p) - (y : ZMod p)) = 0 := by
      rw [sub_mul]; exact sub_eq_zero.mpr heq
    have hmul_zero : ∀ u v : ZMod p, u * v = 0 → u = 0 ∨ v = 0 := by
      intro u v huv
      have hdiv : p ∣ u.val * v.val := by
        have h1 : ((u.val * v.val : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact huv
        exact (ZMod.natCast_eq_zero_iff _ p).mp h1
      rcases hp.dvd_mul.mp hdiv with h | h
      · left; rw [← ZMod.natCast_zmod_val u]; exact (ZMod.natCast_eq_zero_iff _ p).mpr h
      · right; rw [← ZMod.natCast_zmod_val v]; exact (ZMod.natCast_eq_zero_iff _ p).mpr h
    have hxy_ne : ((x : ZMod p) - (y : ZMod p)) ≠ 0 := by
      intro h
      have heq' : (x : ZMod p) = (y : ZMod p) := sub_eq_zero.mp h
      have hmod : x % p = y % p := (ZMod.natCast_eq_natCast_iff' x y p).mp heq'
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
      exact hxy hmod
    rcases hmul_zero _ _ hdiff0 with hcd | hxy0
    · have h1 : (c : ZMod p) = (d : ZMod p) := sub_eq_zero.mp hcd
      have hmod : c % p = d % p := (ZMod.natCast_eq_natCast_iff' c d p).mp h1
      rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at hmod
      exact hmod
    · exact absurd hxy0 hxy_ne
  have hmaps : Set.MapsTo f (S : Set ℕ) (badZ : Set (ZMod p)) := by
    intro a ha
    rw [Finset.mem_coe] at ha
    dsimp only [S] at ha
    rw [Finset.mem_filter, Finset.mem_Ico] at ha
    rcases ha with ⟨⟨ha1, hap⟩, hcol⟩
    dsimp only [fksHash] at hcol
    set ux := a * x % p
    set uy := a * y % p
    have hux_lt : ux < p := Nat.mod_lt _ hp.pos
    have huy_lt : uy < p := Nat.mod_lt _ hp.pos
    have hux_ne_uy : ux ≠ uy := by
      intro hEq
      have hZ : (a : ZMod p) * ((x : ZMod p) - (y : ZMod p)) =
          (0 : ZMod p) * ((x : ZMod p) - (y : ZMod p)) := by
        rw [zero_mul, mul_sub, sub_eq_zero]
        have hxZ : ((a * x : ℕ) : ZMod p) = ((a * y : ℕ) : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hEq
        simpa [Nat.cast_mul] using hxZ
      have ha0 : a = 0 := hzmod_cancel a 0 hap hp.pos (by simpa using hZ)
      omega
    have hfx : f a = (ux : ZMod p) - (uy : ZMod p) := by
      dsimp only [f]
      rw [mul_sub]
      congr 1
      · rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (Nat.mod_mod _ _).symm
      · rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (Nat.mod_mod _ _).symm
    simp only [Finset.mem_coe, badZ, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rcases lt_or_gt_of_ne hux_ne_uy with hlt | hgt
    · right
      have hdvd : m ∣ (uy - ux) := by
        have h1 := Nat.div_add_mod uy m
        have h2 := Nat.div_add_mod ux m
        refine ⟨uy / m - ux / m, ?_⟩
        rw [Nat.mul_sub]; omega
      rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        subst this; omega
      have hkq : k ≤ q := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr; rw [Nat.mul_comm]; omega
      refine ⟨k, ⟨hk1, hkq⟩, ?_⟩
      rw [hfx]
      have hkm : ((k * m : ℕ) : ZMod p) = (uy : ZMod p) - (ux : ZMod p) := by
        have hmk : m * k = k * m := Nat.mul_comm m k
        have hsum : k * m + ux = uy := by omega
        have hZ : ((k * m + ux : ℕ) : ZMod p) = (uy : ZMod p) := congrArg Nat.cast hsum
        rw [Nat.cast_add] at hZ; exact eq_sub_of_add_eq hZ
      rw [hkm, neg_sub]
    · left
      have hdvd : m ∣ (ux - uy) := by
        have h1 := Nat.div_add_mod ux m
        have h2 := Nat.div_add_mod uy m
        refine ⟨ux / m - uy / m, ?_⟩
        rw [Nat.mul_sub]; omega
      rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        subst this; omega
      have hkq : k ≤ q := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr; rw [Nat.mul_comm]; omega
      refine ⟨k, ⟨hk1, hkq⟩, ?_⟩
      rw [hfx]
      have hmk : m * k = k * m := Nat.mul_comm m k
      have hsum : k * m + uy = ux := by omega
      have hZ : ((k * m + uy : ℕ) : ZMod p) = (ux : ZMod p) := congrArg Nat.cast hsum
      rw [Nat.cast_add] at hZ; exact eq_sub_of_add_eq hZ
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe] at ha₁ ha₂; dsimp only [S] at ha₁ ha₂
    rw [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
    exact hzmod_cancel a₁ a₂ ha₁.1.2 ha₂.1.2 heq
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hbad_card

/-- Existence of a Level-1 multiplier `a ∈ [1, p)` with `∑ c_j² ≤ 2 * K.card`. -/
theorem exists_fks_level1 {p : ℕ} (hp : Nat.Prime p) (K : Finset ℕ) (hK : ∀ x ∈ K, x < p) :
    let m1 := max 1 (2 * K.card)
    ∃ a ∈ Finset.Ico 1 p,
      ∑ j ∈ Finset.range m1,
        (K.filter fun x ↦ fksHash p a m1 x = j).card ^ 2 ≤ 2 * K.card := by
  dsimp only
  set m1 := max 1 (2 * K.card)
  have hm1_pos : 1 ≤ m1 := le_max_left _ _
  by_cases hK0 : K.card = 0
  · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩, ?_⟩
    have hKe : K = ∅ := Finset.card_eq_zero.mp hK0
    simp [hKe]
  · have hq_pos : 1 ≤ K.card := by omega
    have hm1_eq : m1 = 2 * K.card := by dsimp [m1]; omega
    let colPairs : ℕ → ℕ := fun a ↦
      ∑ x ∈ K, ∑ y ∈ K.erase x, if fksHash p a m1 x = fksHash p a m1 y then 1 else 0
    have hsq_eq : ∀ a,
        ∑ j ∈ Finset.range m1, (K.filter fun x ↦ fksHash p a m1 x = j).card ^ 2 =
          K.card + colPairs a := by
      intro a
      have hsum_sq : ∀ j, (K.filter fun x ↦ fksHash p a m1 x = j).card ^ 2 =
          ∑ x ∈ K.filter (fun x ↦ fksHash p a m1 x = j),
            (K.filter fun y ↦ fksHash p a m1 y = j).card := by
        intro j; rw [Finset.sum_const, smul_eq_mul, sq]
      have h1 : ∑ j ∈ Finset.range m1, (K.filter fun x ↦ fksHash p a m1 x = j).card ^ 2 =
          ∑ x ∈ K, (K.filter fun y ↦ fksHash p a m1 y = fksHash p a m1 x).card := by
        simp_rw [hsum_sq]
        have hmaps : ∀ x ∈ K, fksHash p a m1 x ∈ Finset.range m1 := fun x _ ↦
          Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        rw [← Finset.sum_fiberwise_of_maps_to hmaps
          (fun x ↦ (K.filter fun y ↦ fksHash p a m1 y = fksHash p a m1 x).card)]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [h1]
      have h2 : ∀ x ∈ K, (K.filter fun y ↦ fksHash p a m1 y = fksHash p a m1 x).card =
          1 + ∑ y ∈ K.erase x, if fksHash p a m1 x = fksHash p a m1 y then 1 else 0 := by
        intro x hx
        have hsp : K.filter (fun y ↦ fksHash p a m1 y = fksHash p a m1 x) =
            insert x ((K.erase x).filter fun y ↦ fksHash p a m1 y = fksHash p a m1 x) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hy, heq⟩
            by_cases hyx : y = x
            · left; exact hyx
            · right; exact ⟨⟨hyx, hy⟩, heq⟩
          · rintro (rfl | ⟨⟨_, hy⟩, heq⟩)
            · exact ⟨hx, rfl⟩
            · exact ⟨hy, heq⟩
        rw [hsp, Finset.card_insert_of_notMem (by simp), Nat.add_comm 1, Finset.card_filter]
        congr 1; apply Finset.sum_congr rfl; intro y _
        by_cases h : fksHash p a m1 x = fksHash p a m1 y
        · simp [h]
        · simp [h, Ne.symm h]
      calc ∑ x ∈ K, (K.filter fun y ↦ fksHash p a m1 y = fksHash p a m1 x).card
          = ∑ x ∈ K, (1 + ∑ y ∈ K.erase x,
              if fksHash p a m1 x = fksHash p a m1 y then 1 else 0) :=
            Finset.sum_congr rfl h2
        _ = K.card + colPairs a := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have htotal : ∑ a ∈ Finset.Ico 1 p, colPairs a ≤ (K.card - 1) * (p - 1) := by
      dsimp only [colPairs]
      rw [Finset.sum_comm]
      calc ∑ x ∈ K, ∑ a ∈ Finset.Ico 1 p, ∑ y ∈ K.erase x,
              (if fksHash p a m1 x = fksHash p a m1 y then 1 else 0)
          = ∑ x ∈ K, ∑ y ∈ K.erase x,
              ((Finset.Ico 1 p).filter fun a ↦ fksHash p a m1 x = fksHash p a m1 y).card := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.card_filter]
        _ ≤ ∑ x ∈ K, ∑ _y ∈ K.erase x, (2 * ((p - 1) / m1)) := by
            apply Finset.sum_le_sum; intro x hx
            apply Finset.sum_le_sum; intro y hy
            exact card_fksHash_collisions_le hp hm1_pos (hK x hx)
              (hK y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm
        _ = K.card * ((K.card - 1) * (2 * ((p - 1) / m1))) := by
            have : ∀ x ∈ K, (K.erase x).card = K.card - 1 := fun x hx ↦ Finset.card_erase_of_mem hx
            simp_rw [Finset.sum_const, smul_eq_mul]
            rw [Finset.sum_congr rfl (fun x hx ↦ by rw [this x hx]), Finset.sum_const, smul_eq_mul]
        _ = (K.card - 1) * (m1 * ((p - 1) / m1)) := by rw [hm1_eq]; ring
        _ ≤ (K.card - 1) * (p - 1) := Nat.mul_le_mul_left _ (Nat.mul_div_le (p - 1) m1)
    by_contra hall
    push Not at hall
    have hge : ∀ a ∈ Finset.Ico 1 p, K.card + 1 ≤ colPairs a := by
      intro a ha; have := hall a ha; rw [hsq_eq a] at this; omega
    have hsum_ge : (p - 1) * (K.card + 1) ≤ ∑ a ∈ Finset.Ico 1 p, colPairs a := by
      simpa [Nat.card_Ico] using Finset.sum_le_sum hge
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hlt : (K.card - 1) * (p - 1) < (p - 1) * (K.card + 1) := by
      rw [Nat.mul_comm (p - 1)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp1
    omega

/-- Existence of an injective Level-2 multiplier `a ∈ [1, p)` into `m₂ = max 1 (2 * c²)` slots. -/
theorem exists_fks_level2 {p : ℕ} (hp : Nat.Prime p) (B : Finset ℕ) (hB : ∀ x ∈ B, x < p) :
    let m2 := max 1 (2 * B.card ^ 2)
    ∃ a ∈ Finset.Ico 1 p, Set.InjOn (fksHash p a m2) (B : Set ℕ) := by
  dsimp only
  set m2 := max 1 (2 * B.card ^ 2)
  have hm2_pos : 1 ≤ m2 := le_max_left _ _
  by_cases hB1 : B.card ≤ 1
  · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩, ?_⟩
    intro x hx y hy _
    exact Finset.card_le_one.mp hB1 x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
  · have hm2_eq : m2 = 2 * B.card ^ 2 := by
      dsimp [m2]; have : 1 ≤ B.card ^ 2 := by nlinarith
      omega
    let colPairs : ℕ → ℕ := fun a ↦
      ∑ x ∈ B, ∑ y ∈ B.erase x, if fksHash p a m2 x = fksHash p a m2 y then 1 else 0
    have htotal : ∑ a ∈ Finset.Ico 1 p, colPairs a < p - 1 := by
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      dsimp only [colPairs]
      rw [Finset.sum_comm]
      have hle1 : ∑ x ∈ B, ∑ a ∈ Finset.Ico 1 p, ∑ y ∈ B.erase x,
            (if fksHash p a m2 x = fksHash p a m2 y then 1 else 0) ≤
            B.card * ((B.card - 1) * (2 * ((p - 1) / m2))) := by
        calc ∑ x ∈ B, ∑ a ∈ Finset.Ico 1 p, ∑ y ∈ B.erase x,
                (if fksHash p a m2 x = fksHash p a m2 y then 1 else 0)
            = ∑ x ∈ B, ∑ y ∈ B.erase x,
                ((Finset.Ico 1 p).filter fun a ↦ fksHash p a m2 x = fksHash p a m2 y).card := by
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro y _
              rw [Finset.card_filter]
          _ ≤ ∑ x ∈ B, ∑ _y ∈ B.erase x, (2 * ((p - 1) / m2)) := by
              apply Finset.sum_le_sum; intro x hx
              apply Finset.sum_le_sum; intro y hy
              exact card_fksHash_collisions_le hp hm2_pos (hB x hx)
                (hB y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm
          _ = B.card * ((B.card - 1) * (2 * ((p - 1) / m2))) := by
              have : ∀ x ∈ B, (B.erase x).card = B.card - 1 := fun x hx ↦
                Finset.card_erase_of_mem hx
              simp_rw [Finset.sum_const, smul_eq_mul]
              rw [Finset.sum_congr rfl (fun x hx ↦ by rw [this x hx]), Finset.sum_const,
                smul_eq_mul]
      by_cases hq0 : (p - 1) / m2 = 0
      · exact lt_of_le_of_lt hle1 (by simp [hq0]; omega)
      · have hlt : B.card * ((B.card - 1) * (2 * ((p - 1) / m2))) <
            m2 * ((p - 1) / m2) := by
          have h1 : B.card * (B.card - 1) * 2 < 2 * B.card ^ 2 := by
            have : B.card * (B.card - 1) + B.card = B.card ^ 2 := by
              rw [sq, ← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
            omega
          have h2 : B.card * ((B.card - 1) * (2 * ((p - 1) / m2))) =
              (B.card * (B.card - 1) * 2) * ((p - 1) / m2) := by ring
          have hq_pos : 0 < (p - 1) / m2 := Nat.pos_of_ne_zero hq0
          rw [h2, hm2_eq]
          rw [hm2_eq] at hq_pos
          exact Nat.mul_lt_mul_of_pos_right h1 hq_pos
        exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt (Nat.mul_div_le (p - 1) m2))
    have hex0 : ∃ a ∈ Finset.Ico 1 p, colPairs a = 0 := by
      by_contra hall; push Not at hall
      have hge : ∀ a ∈ Finset.Ico 1 p, 1 ≤ colPairs a := fun a ha ↦ Nat.pos_of_ne_zero (hall a ha)
      have := Finset.sum_le_sum hge
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at this; omega
    rcases hex0 with ⟨a, ha, ha0⟩
    refine ⟨a, ha, ?_⟩
    intro x hx y hy heq
    by_contra hne
    have h1 : 1 ≤ colPairs a := by
      have hmemy : y ∈ B.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hy⟩
      have hinner : 1 ≤ ∑ y' ∈ B.erase x,
          if fksHash p a m2 x = fksHash p a m2 y' then 1 else 0 := by
        calc 1 = (if fksHash p a m2 x = fksHash p a m2 y then 1 else 0) := by simp [heq]
          _ ≤ ∑ y' ∈ B.erase x, if fksHash p a m2 x = fksHash p a m2 y' then 1 else 0 :=
            Finset.single_le_sum (f := fun y' ↦ if fksHash p a m2 x = fksHash p a m2 y' then 1
              else 0) (fun _ _ ↦ Nat.zero_le _) hmemy
      exact hinner.trans
        (Finset.single_le_sum (f := fun x' ↦ ∑ y' ∈ B.erase x',
          if fksHash p a m2 x' = fksHash p a m2 y' then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_coe.mp hx))
    omega

/-! ### Bit-Packed FKS Static Perfect Hash Table -/

/-- Prime modulus `p ∈ (max U 2, 2 * max U 2]` via Bertrand's postulate. -/
noncomputable def fksPrime (U : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (max U 2) (by omega))

/-- Specification of `fksPrime U`: prime and `max U 2 < fksPrime U ≤ 2 * max U 2`. -/
theorem fksPrime_spec (U : ℕ) :
    Nat.Prime (fksPrime U) ∧ max U 2 < fksPrime U ∧ fksPrime U ≤ 2 * max U 2 := by
  have h := Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (max U 2) (by omega))
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Concrete bit-packed FKS 2-level static perfect hash table for `(K, val)` on universe `[0, U)`
with values in `[0, V)`. -/
structure FKSData (U V : ℕ) (K : Finset ℕ) (val : ℕ → ℕ) where
  /-- Prime modulus `p > max U 2`. -/
  p : ℕ
  /-- Level-1 hash multiplier `a1 ∈ [1, p)`. -/
  a1 : ℕ
  /-- Number of Level-1 buckets `m1 = max 1 (2 * K.card)`. -/
  m1 : ℕ
  /-- Entry bit-width for the Level-1 directory. -/
  wDir : ℕ
  /-- Entry bit-width for the Level-2 slot array. -/
  wSlot : ℕ
  /-- Flattened Level-1 directory: `3 * m1` entries `[off_j, a2_j, m2_j]`. -/
  dirArr : List ℕ
  /-- Flattened Level-2 slot table: `2 * totalSlots` entries `[key + 1, val]` (`0` = empty). -/
  slotArr : List ℕ
  /-- Total Level-2 slots (`≤ 6 * K.card + 1`). -/
  totalSlots : ℕ
  /-- Bit-packed `dirArr ++ slotArr`. -/
  bits : List Bool

/-- Build a verified `FKSData U V K val` for any finite set `K` of keys `< U` and `val < V`. -/
noncomputable def buildFKS (U V : ℕ) (K : Finset ℕ) (hK : ∀ x ∈ K, x < U) (val : ℕ → ℕ) :
    FKSData U V K val := by
  classical
  let p := fksPrime U
  have hp_spec := fksPrime_spec U
  have hKp : ∀ x ∈ K, x < p := fun x hx ↦
    lt_of_lt_of_le (hK x hx) (le_trans (le_max_left _ _) hp_spec.2.1.le)
  let m1 := max 1 (2 * K.card)
  let a1 := Classical.choose (exists_fks_level1 hp_spec.1 K hKp)
  let bucket : ℕ → Finset ℕ := fun j ↦ K.filter fun x ↦ fksHash p a1 m1 x = j
  let m2 : ℕ → ℕ := fun j ↦ max 1 (2 * (bucket j).card ^ 2)
  let a2 : ℕ → ℕ := fun j ↦
    Classical.choose (exists_fks_level2 hp_spec.1 (bucket j)
      (fun x hx ↦ hKp x (Finset.mem_filter.mp hx).1))
  let off : ℕ → ℕ := fun j ↦ ((List.range j).map m2).sum
  let totalSlots := off m1
  let dirArr := (List.range m1).flatMap fun j ↦ [off j, a2 j, m2 j]
  let slotArr := (List.range m1).flatMap fun j ↦
    (List.range (m2 j)).flatMap fun r ↦
      match ((bucket j).filter fun x ↦ fksHash p (a2 j) (m2 j) x = r).toList with
      | x :: _ => [x + 1, val x]
      | [] => [0, 0]
  let wDir := bitWidth (max p (6 * K.card + 2))
  let wSlot := bitWidth (max U V + 1)
  let bits := encodeArray wDir dirArr ++ encodeArray wSlot slotArr
  exact ⟨p, a1, m1, wDir, wSlot, dirArr, slotArr, totalSlots, bits⟩

/-- Total Level-2 slot count is at most `6 * K.card + 1`. -/
theorem fks_totalSlots_le {U : ℕ} (V : ℕ) {K : Finset ℕ} (hK : ∀ x ∈ K, x < U) (val : ℕ → ℕ) :
    (buildFKS U V K hK val).totalSlots ≤ 6 * K.card + 1 := by
  classical
  dsimp only [buildFKS]
  set p := fksPrime U
  have hp_spec := fksPrime_spec U
  have hKp : ∀ x ∈ K, x < p := fun x hx ↦
    lt_of_lt_of_le (hK x hx) (le_trans (le_max_left _ _) hp_spec.2.1.le)
  set m1 := max 1 (2 * K.card)
  set a1 := Classical.choose (exists_fks_level1 hp_spec.1 K hKp)
  have ha1_spec := Classical.choose_spec (exists_fks_level1 hp_spec.1 K hKp)
  let bucket : ℕ → Finset ℕ := fun j ↦ K.filter fun x ↦ fksHash p a1 m1 x = j
  let m2 : ℕ → ℕ := fun j ↦ max 1 (2 * (bucket j).card ^ 2)
  rw [list_sum_map_range]
  have hle : ∑ j ∈ Finset.range m1, m2 j ≤ ∑ j ∈ Finset.range m1, (1 + 2 * (bucket j).card ^ 2) :=
    Finset.sum_le_sum fun j _ ↦ by dsimp [m2]; omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    ← Finset.mul_sum] at hle
  have hsq : ∑ j ∈ Finset.range m1, (bucket j).card ^ 2 ≤ 2 * K.card := ha1_spec.2
  have hm1_le : m1 ≤ 2 * K.card + 1 := by dsimp [m1]; omega
  change ∑ j ∈ Finset.range m1, m2 j ≤ 6 * K.card + 1
  omega

/-- Bit-length upper bound for `buildFKS U V K hK val`:
`bits.length ≤ (6 * K.card + 3) * bitWidth (max (fksPrime U) (6 * K.card + 2)) +
  (12 * K.card + 2) * bitWidth (max U V + 1)`. -/
theorem fks_bits_le {U : ℕ} (V : ℕ) {K : Finset ℕ} (hK : ∀ x ∈ K, x < U) (val : ℕ → ℕ) :
    (buildFKS U V K hK val).bits.length ≤
      (6 * K.card + 3) * bitWidth (max (fksPrime U) (6 * K.card + 2)) +
      (12 * K.card + 2) * bitWidth (max U V + 1) := by
  classical
  have hts := fks_totalSlots_le V hK val
  dsimp only [buildFKS] at hts ⊢
  rw [List.length_append, length_encodeArray, length_encodeArray]
  have hdir_len : ∀ (m1 : ℕ) (f1 f2 f3 : ℕ → ℕ),
      ((List.range m1).flatMap fun j ↦ [f1 j, f2 j, f3 j]).length = 3 * m1 := by
    intro m1 f1 f2 f3
    rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', sum_replicate_nat,
      List.length_range]
    omega
  have hslot_len : ∀ (m1 : ℕ) (m2 : ℕ → ℕ) (cell : ℕ → ℕ → List ℕ),
      (∀ j r, (cell j r).length = 2) →
      ((List.range m1).flatMap fun j ↦ (List.range (m2 j)).flatMap fun r ↦ cell j r).length =
        2 * ((List.range m1).map m2).sum := by
    intro m1 m2 cell hcell
    rw [List.length_flatMap]
    have hinner : ∀ j, ((List.range (m2 j)).flatMap fun r ↦ cell j r).length = 2 * m2 j := by
      intro j; rw [List.length_flatMap]
      simp only [hcell, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
    simp_rw [hinner]
    have hgen : ∀ l : List ℕ, (l.map fun j ↦ 2 * m2 j).sum = 2 * (l.map m2).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    exact hgen _
  rw [hdir_len, hslot_len _ _ _ (fun j r ↦ by split <;> rfl)]
  have hm1_le : 3 * max 1 (2 * K.card) ≤ 6 * K.card + 3 := by omega
  have h1 := Nat.mul_le_mul_right (bitWidth (max (fksPrime U) (6 * K.card + 2))) hm1_le
  have h2 := Nat.mul_le_mul_right (bitWidth (max U V + 1)) (Nat.mul_le_mul_left 2 hts)
  have h3 : 2 * (6 * K.card + 1) = 12 * K.card + 2 := by ring
  rw [h3] at h2
  exact Nat.add_le_add h1 h2

/-- Existential lookup specification of `buildFKS` extracting the exact bit-slice reads needed by
`fksLookupCode_exec` as plain `ℕ` values. -/
theorem fks_query_spec {U V : ℕ} {K : Finset ℕ} (hK : ∀ x ∈ K, x < U) {val : ℕ → ℕ}
    (hval : ∀ x ∈ K, val x < V) {x : ℕ} (hx : x < U) :
    let D := buildFKS U V K hK val
    let offSlots := 3 * D.m1 * D.wDir
    let j := fksHash D.p D.a1 D.m1 x
    ∃ offJ a2 m2 sk sv : ℕ,
      1 ≤ D.m1 ∧ 1 ≤ m2 ∧ D.a1 < D.p ∧ a2 < D.p ∧
      (3 * j + 2) * D.wDir + D.wDir ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (3 * j * D.wDir)).take D.wDir) = offJ ∧
      bitsToNat ((D.bits.drop ((3 * j + 1) * D.wDir)).take D.wDir) = a2 ∧
      bitsToNat ((D.bits.drop ((3 * j + 2) * D.wDir)).take D.wDir) = m2 ∧
      offSlots + (2 * (offJ + fksHash D.p a2 m2 x) + 1) * D.wSlot + D.wSlot ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (offSlots + (2 * (offJ + fksHash D.p a2 m2 x)) * D.wSlot)).take
        D.wSlot) = sk ∧
      bitsToNat ((D.bits.drop (offSlots + (2 * (offJ + fksHash D.p a2 m2 x) + 1) * D.wSlot)).take
        D.wSlot) = sv ∧
      ((x ∈ K → sk = x + 1 ∧ sv = val x) ∧ (x ∉ K → sk ≠ x + 1)) := by
  classical
  dsimp only
  have hts := fks_totalSlots_le V hK val
  set D := buildFKS U V K hK val
  set p := fksPrime U
  have hp_spec := fksPrime_spec U
  have hKp : ∀ y ∈ K, y < p := fun y hy ↦
    lt_of_lt_of_le (hK y hy) (le_trans (le_max_left _ _) hp_spec.2.1.le)
  set m1 := max 1 (2 * K.card)
  set a1 := Classical.choose (exists_fks_level1 hp_spec.1 K hKp)
  have ha1_spec := Classical.choose_spec (exists_fks_level1 hp_spec.1 K hKp)
  let bucket : ℕ → Finset ℕ := fun j' ↦ K.filter fun y ↦ fksHash p a1 m1 y = j'
  let m2f : ℕ → ℕ := fun j' ↦ max 1 (2 * (bucket j').card ^ 2)
  let a2f : ℕ → ℕ := fun j' ↦
    Classical.choose (exists_fks_level2 hp_spec.1 (bucket j')
      (fun y hy ↦ hKp y (Finset.mem_filter.mp hy).1))
  have ha2_spec : ∀ j', a2f j' ∈ Finset.Ico 1 p ∧ Set.InjOn (fksHash p (a2f j') (m2f j'))
      (bucket j' : Set ℕ) := fun j' ↦
    Classical.choose_spec (exists_fks_level2 hp_spec.1 (bucket j')
      (fun y hy ↦ hKp y (Finset.mem_filter.mp hy).1))
  let offf : ℕ → ℕ := fun j' ↦ ((List.range j').map m2f).sum
  set j := fksHash p a1 m1 x
  have hm1_pos : 1 ≤ m1 := le_max_left _ _
  have hj_lt : j < m1 := Nat.mod_lt _ (by omega)
  have hm2_pos : 1 ≤ m2f j := le_max_left _ _
  set r := fksHash p (a2f j) (m2f j) x
  have hr_lt : r < m2f j := Nat.mod_lt _ (by omega)
  let cell : ℕ → ℕ → List ℕ := fun j' r' ↦
    match ((bucket j').filter fun y ↦ fksHash p (a2f j') (m2f j') y = r').toList with
    | y :: _ => [y + 1, val y]
    | [] => [0, 0]
  have hcell_len : ∀ j' r', (cell j' r').length = 2 := fun j' r' ↦ by
    dsimp only [cell]; split <;> rfl
  let wDir := bitWidth (max p (6 * K.card + 2))
  let wSlot := bitWidth (max U V + 1)
  have hdir_len : D.dirArr.length = 3 * m1 := by
    dsimp only [D, buildFKS]; rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', sum_replicate_nat,
      List.length_range]
    dsimp only [m1]; omega
  have hdir_enc_len : (encodeArray wDir D.dirArr).length = 3 * m1 * wDir := by
    rw [length_encodeArray, hdir_len]
  have hslot_chunk_len : ∀ j', ((List.range (m2f j')).flatMap (cell j')).length = 2 * m2f j' := by
    intro j'; rw [List.length_flatMap]
    simp only [hcell_len, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
  have hgen2 : ∀ l : List ℕ, (l.map fun j' ↦ 2 * m2f j').sum = 2 * (l.map m2f).sum := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hslot_off : ((List.range j).map fun j' ↦
      ((List.range (m2f j')).flatMap (cell j')).length).sum = 2 * offf j := by
    simp_rw [hslot_chunk_len]; exact hgen2 _
  have hslot_total_len : D.slotArr.length = 2 * D.totalSlots := by
    dsimp only [D, buildFKS]; rw [List.length_flatMap]
    change ((List.range m1).map fun j' ↦ ((List.range (m2f j')).flatMap (cell j')).length).sum =
      2 * ((List.range m1).map m2f).sum
    simp_rw [hslot_chunk_len]; exact hgen2 _
  -- Bounds on `offf j`, `a2f j`, `m2f j`.
  have hoff_add_m2_le : offf j + m2f j ≤ D.totalSlots := by
    have h1 : offf j + m2f j = ((List.range (j + 1)).map m2f).sum := by
      dsimp only [offf]
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [h1]
    have h2 : ∀ a b, a ≤ b → ((List.range a).map m2f).sum ≤ ((List.range b).map m2f).sum := by
      intro a b hab
      rw [list_sum_map_range, list_sum_map_range]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    exact h2 (j + 1) m1 hj_lt
  have hs_lt : offf j + r < D.totalSlots := by omega
  have hgetD_fm : ∀ (f : ℕ → List ℕ) {n i k : ℕ}, i < n → k < (f i).length →
      ((List.range n).flatMap f).getD (((List.range i).map fun j' ↦ (f j').length).sum + k) 0 =
        (f i).getD k 0 := by
    intro f n i k hi hk
    rcases fks_getElem_flatMap_range f hi hk with ⟨h1, h2⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, h2,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hdir_get : ∀ d (hd : d < 3),
      3 * j + d < D.dirArr.length ∧
      D.dirArr[3 * j + d]'(by rw [hdir_len]; omega) =
        [offf j, a2f j, m2f j][d]'(by simp; omega) := by
    intro d hd
    have h1 : 3 * j + d < D.dirArr.length := by rw [hdir_len]; omega
    refine ⟨h1, ?_⟩
    have hoff3 : ((List.range j).map fun j' ↦ ([offf j', a2f j', m2f j'] : List ℕ).length).sum =
        3 * j := by
      simp only [List.length_cons, List.length_nil, List.map_const', sum_replicate_nat,
        List.length_range]
      omega
    have hgd := hgetD_fm (fun j' ↦ [offf j', a2f j', m2f j']) hj_lt
      (by simp; omega : d < ([offf j, a2f j, m2f j] : List ℕ).length)
    rw [hoff3] at hgd
    have hL : D.dirArr.getD (3 * j + d) 0 =
        ([offf j, a2f j, m2f j] : List ℕ).getD d 0 := hgd
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some] at hL
    exact hL
  have hdir_read : ∀ d (hd : d < 3),
      (3 * j + d) * wDir + wDir ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop ((3 * j + d) * wDir)).take wDir) =
        [offf j, a2f j, m2f j][d]'(by simp; omega) := by
    intro d hd
    have hlt := (hdir_get d hd).1
    have hbd : (3 * j + d) * wDir + wDir ≤ (encodeArray wDir D.dirArr).length := by
      rw [hdir_enc_len]
      have h1 : (3 * j + d + 1) * wDir ≤ 3 * m1 * wDir := Nat.mul_le_mul_right wDir (by omega)
      have h2 : (3 * j + d + 1) * wDir = (3 * j + d) * wDir + wDir := by ring
      omega
    have htot : (3 * j + d) * wDir + wDir ≤ D.bits.length := by
      have : (encodeArray wDir D.dirArr).length ≤ D.bits.length := by
        dsimp only [D, buildFKS, wDir, p]; rw [List.length_append]; omega
      omega
    refine ⟨htot, ?_⟩
    have hsplit : D.bits = [] ++ encodeArray wDir D.dirArr ++ encodeArray wSlot D.slotArr := by
      dsimp only [D, buildFKS, wDir, wSlot, p]; rw [List.nil_append]
    have hsl := slice_append_middle [] (encodeArray wDir D.dirArr) (encodeArray wSlot D.slotArr) hbd
    simp only [List.length_nil, Nat.zero_add] at hsl
    rw [hsplit, hsl, bitsToNat_slice_encodeArray wDir D.dirArr (3 * j + d) hlt, (hdir_get d hd).2]
    apply Nat.mod_eq_of_lt
    apply lt_two_pow_bitWidth
    have ha2_lt : a2f j < p := (Finset.mem_Ico.mp (ha2_spec j).1).2
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp <;> omega
  have hslot_get : ∀ d (hd : d < 2),
      2 * (offf j + r) + d < D.slotArr.length ∧
      D.slotArr[2 * (offf j + r) + d]'(by rw [hslot_total_len]; omega) =
        (cell j r)[d]'(by rw [hcell_len]; exact hd) := by
    intro d hd
    have h1 : 2 * (offf j + r) + d < D.slotArr.length := by rw [hslot_total_len]; omega
    refine ⟨h1, ?_⟩
    have hinoff : ((List.range r).map fun r' ↦ (cell j r').length).sum = 2 * r := by
      have hmap : ((List.range r).map fun r' ↦ (cell j r').length) = List.replicate r 2 := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp [hcell_len]
      rw [hmap, sum_replicate_nat]; ring
    have hin1' : 2 * r + d < ((List.range (m2f j)).flatMap (cell j)).length := by
      rw [hslot_chunk_len]; omega
    have hgd1 := hgetD_fm (fun j' ↦ (List.range (m2f j')).flatMap (cell j')) hj_lt hin1'
    have hgd2 := hgetD_fm (cell j) hr_lt (by rw [hcell_len]; exact hd)
    rw [hslot_off] at hgd1
    rw [hinoff] at hgd2
    have hidx : 2 * (offf j + r) + d = 2 * offf j + (2 * r + d) := by omega
    have hL : D.slotArr.getD (2 * (offf j + r) + d) 0 = (cell j r).getD d 0 := by
      rw [hidx]
      exact hgd1.trans hgd2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcell_len]; exact hd),
      Option.getD_some] at hL
    exact hL
  have hslot_read : ∀ d (hd : d < 2),
      3 * m1 * wDir + (2 * (offf j + r) + d) * wSlot + wSlot ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (3 * m1 * wDir + (2 * (offf j + r) + d) * wSlot)).take wSlot) =
        (cell j r)[d]'(by rw [hcell_len]; exact hd) := by
    intro d hd
    have hlt := (hslot_get d hd).1
    have hbd : (2 * (offf j + r) + d) * wSlot + wSlot ≤ (encodeArray wSlot D.slotArr).length := by
      rw [length_encodeArray, hslot_total_len]
      have h1 : (2 * (offf j + r) + d + 1) * wSlot ≤ 2 * D.totalSlots * wSlot :=
        Nat.mul_le_mul_right wSlot (by omega)
      have h2 : (2 * (offf j + r) + d + 1) * wSlot = (2 * (offf j + r) + d) * wSlot + wSlot := by
        ring
      omega
    have htot : 3 * m1 * wDir + (2 * (offf j + r) + d) * wSlot + wSlot ≤ D.bits.length := by
      have : D.bits.length = 3 * m1 * wDir + (encodeArray wSlot D.slotArr).length := by
        dsimp only [D, buildFKS, wDir, wSlot, p]; rw [List.length_append, ← hdir_enc_len]; rfl
      omega
    refine ⟨htot, ?_⟩
    have hsplit : D.bits = encodeArray wDir D.dirArr ++ encodeArray wSlot D.slotArr ++ [] := by
      dsimp only [D, buildFKS, wDir, wSlot, p]; rw [List.append_nil]
    rw [hsplit, ← hdir_enc_len, slice_append_middle _ _ _ hbd,
      bitsToNat_slice_encodeArray wSlot D.slotArr (2 * (offf j + r) + d) hlt, (hslot_get d hd).2]
    apply Nat.mod_eq_of_lt
    apply lt_two_pow_bitWidth
    have hgetD_cell : (cell j r)[d]'(by rw [hcell_len]; exact hd) = (cell j r).getD d 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcell_len]; exact hd),
        Option.getD_some]
    rw [hgetD_cell]
    dsimp only [cell]
    cases hmatch : ((bucket j).filter fun z ↦ fksHash p (a2f j) (m2f j) z = r).toList with
    | nil => rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp
    | cons y ys =>
      have hy_mem : y ∈ (bucket j).filter fun z ↦ fksHash p (a2f j) (m2f j) z = r := by
        rw [← Finset.mem_toList, hmatch]; simp
      have hyK : y ∈ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_mem).1).1
      have hyU := hK y hyK
      have hyV := hval y hyK
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp <;> omega
  set sk := (cell j r).getD 0 0
  set sv := (cell j r).getD 1 0
  have hsk_eq : (cell j r)[0]'(by rw [hcell_len]; omega) = sk := by
    dsimp only [sk]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
  have hsv_eq : (cell j r)[1]'(by rw [hcell_len]; omega) = sv := by
    dsimp only [sv]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
  have hd0' := (hdir_read 0 (by omega)).2
  have hd1' := (hdir_read 1 (by omega)).2
  have hd2' := (hdir_read 2 (by omega)).2
  have hs0' := (hslot_read 0 (by omega)).2
  have hs1' := (hslot_read 1 (by omega)).2
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hd0' hd1' hd2' hs0'
  rw [hsk_eq] at hs0'
  rw [hsv_eq] at hs1'
  have hp_eq : D.p = p := rfl
  have ha1_eq : D.a1 = a1 := rfl
  have hm1_eq : D.m1 = m1 := rfl
  have hwDir_eq : D.wDir = wDir := rfl
  have hwSlot_eq : D.wSlot = wSlot := rfl
  refine ⟨offf j, a2f j, m2f j, sk, sv, hm1_pos, hm2_pos, (Finset.mem_Ico.mp ha1_spec.1).2,
    (Finset.mem_Ico.mp (ha2_spec j).1).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hp_eq, ha1_eq, hm1_eq, hwDir_eq] using (hdir_read 2 (by omega)).1
  · exact hd0'
  · exact hd1'
  · exact hd2'
  · simpa only [hp_eq, ha1_eq, hm1_eq, hwDir_eq, hwSlot_eq] using (hslot_read 1 (by omega)).1
  · exact hs0'
  · exact hs1'
  · intro hxK
    have hx_sub : x ∈ (bucket j).filter fun y ↦ fksHash p (a2f j) (m2f j) y = r :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxK, rfl⟩, rfl⟩
    have hlist_ne : ((bucket j).filter fun y ↦ fksHash p (a2f j) (m2f j) y = r).toList ≠ [] := by
      intro hem
      have := Finset.mem_toList.mpr hx_sub
      rw [hem] at this; simp at this
    dsimp only [sk, sv, cell]
    cases hmatch : ((bucket j).filter fun y ↦ fksHash p (a2f j) (m2f j) y = r).toList with
    | nil => exact absurd hmatch hlist_ne
    | cons y ys =>
      have hy_sub : y ∈ (bucket j).filter fun z ↦ fksHash p (a2f j) (m2f j) z = r := by
        rw [← Finset.mem_toList, hmatch]; simp
      have hy_eq_x : y = x := (ha2_spec j).2 (Finset.mem_filter.mp hy_sub).1
        (Finset.mem_filter.mp hx_sub).1 (Finset.mem_filter.mp hy_sub).2
      subst hy_eq_x
      simp
  · intro hxnotK
    dsimp only [sk, cell]
    cases hmatch : ((bucket j).filter fun y ↦ fksHash p (a2f j) (m2f j) y = r).toList with
    | nil => simp
    | cons y ys =>
      simp only [List.getD_cons_zero]
      intro heq
      have hyx : y = x := by omega
      subst hyx
      have hy_sub : y ∈ (bucket j).filter fun z ↦ fksHash p (a2f j) (m2f j) z = r := by
        rw [← Finset.mem_toList, hmatch]; simp
      exact hxnotK (Finset.mem_filter.mp (Finset.mem_filter.mp hy_sub).1).1

/-! ### `Cslib.WordRAM` FKS Layout and `O(1)` Lookup Program -/

/-- Total `w`-bit words occupied by `buildFKS U V K hK val`. -/
@[expose] noncomputable def fksWords {U : ℕ} (V w : ℕ) {K : Finset ℕ} (hK : ∀ x ∈ K, x < U)
    (val : ℕ → ℕ) : ℕ :=
  6 + wordCount w (buildFKS U V K hK val).bits.length

/-- Formula for `fksWords`. -/
theorem fksWords_eq {U : ℕ} (V w : ℕ) {K : Finset ℕ} (hK : ∀ x ∈ K, x < U) (val : ℕ → ℕ) :
    fksWords V w hK val = 6 + wordCount w (buildFKS U V K hK val).bits.length := rfl

/-- Memory layout predicate placing `buildFKS U V K hK val` at word address `addr`:
6-word header (`p`, `a1`, `m1`, `wDir`, `wSlot`, `offSlots`) followed by `BitsAt (addr + 6) w`. -/
def FKSAt {U : ℕ} (V addr w : ℕ) {K : Finset ℕ} (hK : ∀ x ∈ K, x < U)
    (val : ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  let D := buildFKS U V K hK val
  mem (addr + 0) = D.p ∧
  mem (addr + 1) = D.a1 ∧
  mem (addr + 2) = D.m1 ∧
  mem (addr + 3) = D.wDir ∧
  mem (addr + 4) = D.wSlot ∧
  mem (addr + 5) = 3 * D.m1 * D.wDir ∧
  BitsAt (addr + 6) w D.bits mem

/-- `FKSAt` depends only on words in `[addr, addr + fksWords V w hK val)`. -/
theorem fksAt_of_eq_on {U : ℕ} (V addr w : ℕ) {K : Finset ℕ} (hK : ∀ x ∈ K, x < U)
    (val : ℕ → ℕ) {mem₁ mem₂ : ℕ → ℕ}
    (h : FKSAt V addr w hK val mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + fksWords V w hK val → mem₂ a = mem₁ a) :
    FKSAt V addr w hK val mem₂ := by
  obtain ⟨m0, m1, m2, m3, m4, m5, mB⟩ := h
  have hfw : fksWords V w hK val = 6 + wordCount w (buildFKS U V K hK val).bits.length := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact m0
  · rw [heq _ (by omega) (by omega)]; exact m1
  · rw [heq _ (by omega) (by omega)]; exact m2
  · rw [heq _ (by omega) (by omega)]; exact m3
  · rw [heq _ (by omega) (by omega)]; exact m4
  · rw [heq _ (by omega) (by omega)]; exact m5
  · rw [bitsAt_iff] at mB ⊢; intro q hq; rw [heq _ (by omega) (by omega)]; exact mB q hq

/-- Disjoint memory packer for `FKSAt` touching only `[addr, addr + fksWords V w hK val)`. -/
noncomputable def packFKSMem {U : ℕ} (V addr w : ℕ) {K : Finset ℕ} (hK : ∀ x ∈ K, x < U)
    (val : ℕ → ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let D := buildFKS U V K hK val
  let mem1 := packBitsMem (addr + 6) w D.bits mem
  fun a ↦
    if a = addr + 0 then D.p
    else if a = addr + 1 then D.a1
    else if a = addr + 2 then D.m1
    else if a = addr + 3 then D.wDir
    else if a = addr + 4 then D.wSlot
    else if a = addr + 5 then 3 * D.m1 * D.wDir
    else mem1 a

/-- `packFKSMem` satisfies `FKSAt`. -/
theorem fksAt_packFKSMem {U : ℕ} (V addr w : ℕ) {K : Finset ℕ} (hK : ∀ x ∈ K, x < U)
    (val : ℕ → ℕ) (mem : ℕ → ℕ) : FKSAt V addr w hK val (packFKSMem V addr w hK val mem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [packFKSMem]
  · simp [packFKSMem]
  · simp [packFKSMem]
  · simp [packFKSMem]
  · simp [packFKSMem]
  · simp [packFKSMem]
  · rw [bitsAt_iff]
    intro q hq
    have hneq : ∀ k < 6, addr + 6 + q ≠ addr + k := by intro k hk; omega
    dsimp only [packFKSMem]
    simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
      hneq 4 (by omega), hneq 5 (by omega), ↓reduceIte]
    exact (bitsAt_iff.mp (bitsAt_packBitsMem (addr + 6) w _ mem)) q hq

/-- `packFKSMem` leaves memory outside `[addr, addr + fksWords V w hK val)` unchanged. -/
theorem packFKSMem_eq_of_outside {U : ℕ} (V : ℕ) {addr w a : ℕ} {K : Finset ℕ}
    (hK : ∀ x ∈ K, x < U) (val : ℕ → ℕ) (mem : ℕ → ℕ)
    (hout : a < addr ∨ addr + fksWords V w hK val ≤ a) :
    packFKSMem V addr w hK val mem a = mem a := by
  dsimp only [packFKSMem, fksWords] at hout ⊢
  have hneq : ∀ k < 6, a ≠ addr + k := by intro k hk; omega
  simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
    hneq 4 (by omega), hneq 5 (by omega), ↓reduceIte]
  exact packBitsMem_eq_of_outside _ mem (by omega)

/- Register indices for `fksLookupCode` (`Fin 20`). -/
namespace FKSReg
/-- Input: base word address of `FKSAt`. -/
abbrev base : Fin 20 := 0
/-- Input: query key `x < U`. -/
abbrev key : Fin 20 := 1
/-- Output: `1` if `x ∈ K`, else `0`. -/
abbrev found : Fin 20 := 2
/-- Output: `val x` if `x ∈ K`, else `0`. -/
abbrev out : Fin 20 := 3
/-- Cached prime `p`. -/
abbrev rP : Fin 20 := 4
/-- Scratch bucket / slot index. -/
abbrev rJ : Fin 20 := 5
/-- Cached `offJ` / `storedKey`. -/
abbrev rOff : Fin 20 := 6
/-- Cached `a2`. -/
abbrev rA2 : Fin 20 := 7
/-- Cached `m2`. -/
abbrev rM2 : Fin 20 := 8
/-- Scratch temp. -/
abbrev tmp : Fin 20 := 9
/-- Injective register map embedding `ReadBitsReg` (`Fin 10`) into registers `10..19`. -/
def subMap : Fin 10 → Fin 20 := fun k ↦ ⟨10 + k.val, by omega⟩
/-- `subMap` is injective. -/
theorem subMap_injective : Function.Injective subMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [subMap] at this; omega
/-- Sub-register `base` (`10`). -/
abbrev sBase : Fin 20 := subMap ReadBitsReg.base
/-- Sub-register `pos` (`11`). -/
abbrev sPos : Fin 20 := subMap ReadBitsReg.pos
/-- Sub-register `len` (`12`). -/
abbrev sLen : Fin 20 := subMap ReadBitsReg.len
/-- Sub-register `out` (`13`). -/
abbrev sOut : Fin 20 := subMap ReadBitsReg.out
end FKSReg

/-- Fixed `Cslib.WordRAM` program performing an `O(1)`-time FKS static perfect hash table lookup
in at most `150` Word-RAM instructions (zero loops, zero memory writes). -/
def fksLookupCode : Code .standard 20 :=
  open FKSReg in
  let callRead : Code .standard 20 := readBitsCode.rename subMap
  let p1 : Code .standard 20 := ram[
    rP ← *base;
    tmp ← #1; tmp ← base + tmp; rJ ← *tmp;
    rJ ← rJ * key; rJ ← rJ % rP;
    tmp ← #2; tmp ← base + tmp; tmp ← *tmp; rJ ← rJ % tmp;
    tmp ← #6; sBase ← base + tmp;
    tmp ← #3; tmp ← base + tmp; sLen ← *tmp;
    tmp ← #3; sPos ← tmp * rJ; sPos ← sPos * sLen
  ]
  let p2 : Code .standard 20 := ram[rOff ← sOut; sPos ← sPos + sLen]
  let p3 : Code .standard 20 := ram[rA2 ← sOut; sPos ← sPos + sLen]
  let p4 : Code .standard 20 := ram[
    rM2 ← sOut;
    rJ ← rA2 * key; rJ ← rJ % rP; rJ ← rJ % rM2;
    rJ ← rOff + rJ;
    tmp ← #4; tmp ← base + tmp; sLen ← *tmp;
    tmp ← #2; sPos ← tmp * rJ; sPos ← sPos * sLen;
    tmp ← #5; tmp ← base + tmp; tmp ← *tmp; sPos ← tmp + sPos
  ]
  let p5 : Code .standard 20 := ram[rOff ← sOut; sPos ← sPos + sLen]
  let p6 : Code .standard 20 :=
    .seq (ram[tmp ← #1; tmp ← key + tmp])
      (.branch (.eq rOff tmp) (ram[found ← #1; out ← sOut]) (ram[found ← #0; out ← #0]))
  .seq p1 (.seq callRead (.seq p2 (.seq callRead (.seq p3 (.seq callRead
    (.seq p4 (.seq callRead (.seq p5 (.seq callRead p6)))))))))

private lemma fks_callRead {w addr pos len : ℕ} {bits : List Bool} {u : Data 20}
    (hw : 4 ≤ w) (hlp : 1 ≤ len) (hlt : len < w) (hbd : pos + len ≤ bits.length)
    (hbits : BitsAt (addr + 6) w bits u.mem)
    (hfit_addr : Fits w (addr + 6 + wordCount w bits.length))
    (hfit_pos : Fits w (pos + len))
    (hsb : u.regs FKSReg.sBase = addr + 6) (hsp : u.regs FKSReg.sPos = pos)
    (hsl : u.regs FKSReg.sLen = len) :
    ∃ v, ExecWithin w (readBitsCode.rename FKSReg.subMap) u v 18 ∧
      v.regs FKSReg.sOut = bitsToNat ((bits.drop pos).take len) ∧
      v.regs FKSReg.sBase = addr + 6 ∧ v.regs FKSReg.sPos = pos ∧ v.regs FKSReg.sLen = len ∧
      (∀ r : Fin 20, r.val < 10 → v.regs r = u.regs r) ∧ v.mem = u.mem := by
  rcases readBitsCode_exec (w := w) (base := addr + 6) (pos := pos) (len := len)
      (bits := bits) (x := u.comap FKSReg.subMap) (by omega) hlp hlt hbd hbits hfit_addr
      hfit_pos hsb hsp hsl with ⟨z, hz, hz_out, hz_base, hz_pos, hz_len, hz_mem⟩
  refine ⟨z.extend FKSReg.subMap u, hz.rename FKSReg.subMap_injective, ?_, ?_, ?_, ?_, ?_,
    hz_mem⟩
  · dsimp only [Data.extend, FKSReg.sOut]
    rw [FKSReg.subMap_injective.extend_apply, hz_out]
  · dsimp only [Data.extend, FKSReg.sBase]
    rw [FKSReg.subMap_injective.extend_apply, hz_base]
  · dsimp only [Data.extend, FKSReg.sPos]
    rw [FKSReg.subMap_injective.extend_apply, hz_pos]
  · dsimp only [Data.extend, FKSReg.sLen]
    rw [FKSReg.subMap_injective.extend_apply, hz_len]
  · intro r hr; dsimp only [Data.extend]; apply Function.extend_apply'
    rintro ⟨k, hk⟩; have := congrArg Fin.val hk; dsimp [FKSReg.subMap] at this; omega

private lemma fks_p1 {w addr kval p a1 m1 wDir bound : ℕ} {x : Data 20}
    (hbound : bound < 2 ^ w)
    (hwDir_pos : 1 ≤ wDir) (h1 : addr + 6 ≤ bound)
    (h2 : a1 * kval ≤ bound) (h3 : 3 * fksHash p a1 m1 kval * wDir ≤ bound)
    (hbase : x.regs FKSReg.base = addr) (hkey : x.regs FKSReg.key = kval)
    (hm0 : x.mem addr = p) (hm1 : x.mem (addr + 1) = a1)
    (hm2 : x.mem (addr + 2) = m1) (hm3 : x.mem (addr + 3) = wDir) :
    ∃ x1, ExecWithin w (open FKSReg in ram[
        rP ← *base;
        tmp ← #1; tmp ← base + tmp; rJ ← *tmp;
        rJ ← rJ * key; rJ ← rJ % rP;
        tmp ← #2; tmp ← base + tmp; tmp ← *tmp; rJ ← rJ % tmp;
        tmp ← #6; sBase ← base + tmp;
        tmp ← #3; tmp ← base + tmp; sLen ← *tmp;
        tmp ← #3; sPos ← tmp * rJ; sPos ← sPos * sLen]) x x1 18 ∧
      x1.regs FKSReg.base = addr ∧ x1.regs FKSReg.key = kval ∧ x1.regs FKSReg.rP = p ∧
      x1.regs FKSReg.sBase = addr + 6 ∧ x1.regs FKSReg.sLen = wDir ∧
      x1.regs FKSReg.sPos = 3 * fksHash p a1 m1 kval * wDir ∧ x1.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hf2 : Fits w 2 := hfit 2 (by omega)
  have hf3 : Fits w 3 := hfit 3 (by omega)
  have hf6 : Fits w 6 := hfit 6 (by omega)
  have hfb1 : Fits w (addr + 1) := hfit _ (by omega)
  have hfb2 : Fits w (addr + 2) := hfit _ (by omega)
  have hfb3 : Fits w (addr + 3) := hfit _ (by omega)
  have hfb6 : Fits w (addr + 6) := hfit _ h1
  have hfm : Fits w (a1 * kval) := hfit _ h2
  have hfmp : Fits w (a1 * kval % p) := hfit _ (by have := Nat.mod_le (a1 * kval) p; omega)
  have hfh : Fits w ((a1 * kval % p) % m1) :=
    hfit _ (by have := Nat.mod_le (a1 * kval % p) m1; have := Nat.mod_le (a1 * kval) p; omega)
  have hf3j : Fits w (3 * ((a1 * kval % p) % m1)) :=
    hfit _ (by
      have hmul : 3 * ((a1 * kval % p) % m1) ≤ 3 * fksHash p a1 m1 kval * wDir :=
        Nat.le_mul_of_pos_right _ hwDir_pos
      omega)
  have hfpos : Fits w (3 * ((a1 * kval % p) % m1) * wDir) := hfit _ h3
  wram_exec [hbase, hkey, hm0, hm1, hm2, hm3, hf1, hf2, hf3, hf6, hfb1, hfb2, hfb3,
    hfb6, hfm, hfmp, hfh, hf3j, hfpos]
  wram_simp [hbase, hkey]
  rfl

private lemma fks_adv {w pos len val bound : ℕ} {dst : Fin 20} {u : Data 20}
    (hdst : dst.val < 10) (hbound : bound < 2 ^ w) (hpos : pos + len ≤ bound)
    (hsOut : u.regs FKSReg.sOut = val) (hsPos : u.regs FKSReg.sPos = pos)
    (hsLen : u.regs FKSReg.sLen = len) :
    ∃ v, ExecWithin w (open FKSReg in ram[dst ← sOut; sPos ← sPos + sLen]) u v 2 ∧
      v.regs dst = val ∧ v.regs FKSReg.sPos = pos + len ∧
      v.regs FKSReg.sLen = len ∧ v.regs FKSReg.sBase = u.regs FKSReg.sBase ∧
      (∀ r : Fin 20, r.val < 10 → r ≠ dst → v.regs r = u.regs r) ∧ v.mem = u.mem := by
  refine WP.exists_execWithin ?_
  have hf : Fits w (pos + len) := by change pos + len < 2 ^ w; omega
  have hne_sp : dst ≠ FKSReg.sPos := by
    intro h; have := congrArg Fin.val h; dsimp [FKSReg.sPos, FKSReg.subMap] at this; omega
  have hne_sl : dst ≠ FKSReg.sLen := by
    intro h; have := congrArg Fin.val h; dsimp [FKSReg.sLen, FKSReg.subMap] at this; omega
  have hne_sb : dst ≠ FKSReg.sBase := by
    intro h; have := congrArg Fin.val h; dsimp [FKSReg.sBase, FKSReg.subMap] at this; omega
  wram_exec [hsOut, hsPos, hsLen, hf]
  refine ⟨?_, by wram_simp, ?_, ?_, ?_, rfl⟩
  · rw [Data.set_regs_of_ne hne_sp, Data.set_regs_self]
  · rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hne_sl.symm, hsLen]
  · rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hne_sb.symm]
  · intro r hr hne
    have hne' : r ≠ FKSReg.sPos := by
      intro h; have := congrArg Fin.val h; dsimp [FKSReg.sPos, FKSReg.subMap] at this; omega
    rw [Data.set_regs_of_ne hne', Data.set_regs_of_ne hne]

private lemma fks_p4 {w addr kval p offJ a2 m2 wSlot offSlots bound : ℕ} {u : Data 20}
    (hbound : bound < 2 ^ w)
    (hwSlot_pos : 1 ≤ wSlot) (h1 : addr + 5 ≤ bound)
    (h2 : a2 * kval ≤ bound)
    (h3 : offSlots + 2 * (offJ + fksHash p a2 m2 kval) * wSlot ≤ bound)
    (hbase : u.regs FKSReg.base = addr) (hkey : u.regs FKSReg.key = kval)
    (hrP : u.regs FKSReg.rP = p) (hrOff : u.regs FKSReg.rOff = offJ)
    (hrA2 : u.regs FKSReg.rA2 = a2) (hsOut : u.regs FKSReg.sOut = m2)
    (hsBase : u.regs FKSReg.sBase = addr + 6)
    (hm4 : u.mem (addr + 4) = wSlot) (hm5 : u.mem (addr + 5) = offSlots) :
    ∃ v, ExecWithin w (open FKSReg in ram[
        rM2 ← sOut;
        rJ ← rA2 * key; rJ ← rJ % rP; rJ ← rJ % rM2;
        rJ ← rOff + rJ;
        tmp ← #4; tmp ← base + tmp; sLen ← *tmp;
        tmp ← #2; sPos ← tmp * rJ; sPos ← sPos * sLen;
        tmp ← #5; tmp ← base + tmp; tmp ← *tmp; sPos ← tmp + sPos]) u v 15 ∧
      v.regs FKSReg.base = addr ∧ v.regs FKSReg.key = kval ∧
      v.regs FKSReg.sBase = addr + 6 ∧ v.regs FKSReg.sLen = wSlot ∧
      v.regs FKSReg.sPos = offSlots + 2 * (offJ + fksHash p a2 m2 kval) * wSlot ∧
      v.mem = u.mem := by
  have hfit : ∀ y, y ≤ bound → Fits w y := fun y hy ↦ by change y < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf2 : Fits w 2 := hfit 2 (by omega)
  have hf4 : Fits w 4 := hfit 4 (by omega)
  have hf5 : Fits w 5 := hfit 5 (by omega)
  have hfb4 : Fits w (addr + 4) := hfit _ (by omega)
  have hfb5 : Fits w (addr + 5) := hfit _ h1
  have hfm : Fits w (a2 * kval) := hfit _ h2
  have hfmp : Fits w (a2 * kval % p) := hfit _ (by have := Nat.mod_le (a2 * kval) p; omega)
  have hfh : Fits w ((a2 * kval % p) % m2) :=
    hfit _ (by have := Nat.mod_le (a2 * kval % p) m2; have := Nat.mod_le (a2 * kval) p; omega)
  dsimp only [fksHash] at h3
  have h2le : 2 * (offJ + (a2 * kval % p) % m2) ≤
      2 * (offJ + (a2 * kval % p) % m2) * wSlot :=
    Nat.le_mul_of_pos_right _ hwSlot_pos
  have hfs : Fits w (offJ + (a2 * kval % p) % m2) := hfit _ (by omega)
  have hf2s : Fits w (2 * (offJ + (a2 * kval % p) % m2)) := hfit _ (by omega)
  have hf2sw : Fits w (2 * (offJ + (a2 * kval % p) % m2) * wSlot) := hfit _ (by omega)
  have hfpos : Fits w (offSlots + 2 * (offJ + (a2 * kval % p) % m2) * wSlot) := hfit _ h3
  wram_exec [hbase, hkey, hrP, hrOff, hrA2, hsOut, hm4, hm5,
    hf2, hf4, hf5, hfb4, hfb5, hfm, hfmp, hfh, hfs, hf2s, hf2sw, hfpos]
  wram_simp [hbase, hkey, hsBase]
  rfl

private lemma fks_p6 {w addr kval sk sv bound : ℕ} {u : Data 20}
    (hbound : bound < 2 ^ w) (h1 : kval + 1 ≤ bound)
    (hbase : u.regs FKSReg.base = addr) (hkey : u.regs FKSReg.key = kval)
    (hrOff : u.regs FKSReg.rOff = sk) (hsOut : u.regs FKSReg.sOut = sv) :
    ∃ y, ExecWithin w (open FKSReg in
        .seq (ram[tmp ← #1; tmp ← key + tmp])
          (.branch (.eq rOff tmp) (ram[found ← #1; out ← sOut]) (ram[found ← #0; out ← #0])))
        u y 6 ∧
      y.regs FKSReg.found = (if sk = kval + 1 then 1 else 0) ∧
      y.regs FKSReg.out = (if sk = kval + 1 then sv else 0) ∧
      y.regs FKSReg.base = addr ∧ y.regs FKSReg.key = kval ∧ y.mem = u.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  have hf0 : Fits w 0 := hfit 0 (by omega)
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hfk1 : Fits w (kval + 1) := hfit _ h1
  have hprep : ∃ u1, ExecWithin w (open FKSReg in (ram[tmp ← #1; tmp ← key + tmp] :
        Code .standard 20)) u u1 2 ∧
      u1.regs FKSReg.tmp = kval + 1 ∧ u1.regs FKSReg.rOff = sk ∧ u1.regs FKSReg.sOut = sv ∧
      u1.regs FKSReg.base = addr ∧ u1.regs FKSReg.key = kval ∧ u1.mem = u.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hkey, hf1, hfk1]
    wram_simp [hbase, hkey, hrOff, hsOut]
  rcases hprep with ⟨u1, hu1, h1t, h1o, h1s, h1b, h1k, h1m⟩
  by_cases heq : sk = kval + 1
  · have hb : ∃ y, ExecWithin w (open FKSReg in (ram[found ← #1; out ← sOut] :
          Code .standard 20)) u1 y 2 ∧
        y.regs FKSReg.found = 1 ∧ y.regs FKSReg.out = sv ∧
        y.regs FKSReg.base = addr ∧ y.regs FKSReg.key = kval ∧ y.mem = u.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [h1s, hf1]
      wram_simp [h1b, h1k, h1m]
    rcases hb with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
    have hbr : ExecWithin w (open FKSReg in
          .branch (.eq rOff tmp) (ram[found ← #1; out ← sOut]) (ram[found ← #0; out ← #0]))
          u1 y 3 :=
      hy.branch_pos (by change u1.regs FKSReg.rOff = u1.regs FKSReg.tmp; rw [h1o, h1t, heq])
    exact ⟨y, (hu1.seq hbr).mono (by decide), by simp [heq, hyf], by simp [heq, hyo], hyb, hyk, hym⟩
  · have hb : ∃ y, ExecWithin w (open FKSReg in (ram[found ← #0; out ← #0] :
          Code .standard 20)) u1 y 2 ∧
        y.regs FKSReg.found = 0 ∧ y.regs FKSReg.out = 0 ∧
        y.regs FKSReg.base = addr ∧ y.regs FKSReg.key = kval ∧ y.mem = u.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hf0]
      wram_simp [h1b, h1k, h1m]
    rcases hb with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
    have hbr : ExecWithin w (open FKSReg in
          .branch (.eq rOff tmp) (ram[found ← #1; out ← sOut]) (ram[found ← #0; out ← #0]))
          u1 y 4 :=
      hy.branch_neg (by change u1.regs FKSReg.rOff ≠ u1.regs FKSReg.tmp; rw [h1o, h1t]; exact heq)
    exact ⟨y, (hu1.seq hbr).mono (by decide), by simp [heq, hyf], by simp [heq, hyo], hyb, hyk, hym⟩

/-- Plain-`ℕ` driver for `fksLookupCode`. -/
private lemma fksLookupCode_exec_core
    {w addr key p a1 m1 wDir wSlot offSlots offJ a2 m2 sk sv bound : ℕ}
    {bits : List Bool} {x : Data 20}
    (hw : 4 ≤ w) (hbound : bound < 2 ^ w)
    (hwDir_pos : 1 ≤ wDir) (hwDir_lt : wDir < w)
    (hwSlot_pos : 1 ≤ wSlot) (hwSlot_lt : wSlot < w)
    (hb1 : addr + 6 + bits.length + 16 ≤ bound)
    (hb2 : a1 * key ≤ bound) (hb3 : a2 * key ≤ bound) (hb4 : key + 1 ≤ bound)
    (hd_bd : (3 * fksHash p a1 m1 key + 2) * wDir + wDir ≤ bits.length)
    (hd0 : bitsToNat ((bits.drop (3 * fksHash p a1 m1 key * wDir)).take wDir) = offJ)
    (hd1 : bitsToNat ((bits.drop ((3 * fksHash p a1 m1 key + 1) * wDir)).take wDir) = a2)
    (hd2 : bitsToNat ((bits.drop ((3 * fksHash p a1 m1 key + 2) * wDir)).take wDir) = m2)
    (hs_bd : offSlots + (2 * (offJ + fksHash p a2 m2 key) + 1) * wSlot + wSlot ≤ bits.length)
    (hs0 : bitsToNat ((bits.drop (offSlots + (2 * (offJ + fksHash p a2 m2 key)) * wSlot)).take
      wSlot) = sk)
    (hs1 : bitsToNat ((bits.drop (offSlots + (2 * (offJ + fksHash p a2 m2 key) + 1) * wSlot)).take
      wSlot) = sv)
    (hm0 : x.mem addr = p) (hm1 : x.mem (addr + 1) = a1) (hm2 : x.mem (addr + 2) = m1)
    (hm3 : x.mem (addr + 3) = wDir) (hm4 : x.mem (addr + 4) = wSlot)
    (hm5 : x.mem (addr + 5) = offSlots)
    (hbitsAt : BitsAt (addr + 6) w bits x.mem)
    (hbase : x.regs FKSReg.base = addr) (hkey : x.regs FKSReg.key = key) :
    ∃ y, ExecWithin w fksLookupCode x y 150 ∧
      y.regs FKSReg.found = (if sk = key + 1 then 1 else 0) ∧
      y.regs FKSReg.out = (if sk = key + 1 then sv else 0) ∧
      y.regs FKSReg.base = addr ∧ y.regs FKSReg.key = key ∧ y.mem = x.mem := by
  have hle_b : ∀ v, v ≤ bits.length → v ≤ bound :=
    fun v hv ↦ le_trans hv (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hb1)
  have hfit_b : ∀ v, v ≤ bits.length → Fits w v :=
    fun v hv ↦ lt_of_le_of_lt (hle_b v hv) hbound
  have haddr6 : addr + 6 ≤ bound :=
    le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hb1
  have haddr5 : addr + 5 ≤ bound := le_trans (Nat.add_le_add_left (by decide) _) haddr6
  have hfit_addr : Fits w (addr + 6 + wordCount w bits.length) := by
    have hwc := wordCount_le (nBits := bits.length) (le_trans (by decide) hw)
    have h1 : addr + 6 + wordCount w bits.length ≤ bound := by
      have h2 : addr + 6 + (bits.length + 1) = addr + 6 + bits.length + 1 := by ring
      calc addr + 6 + wordCount w bits.length
          ≤ addr + 6 + (bits.length + 1) := Nat.add_le_add_left hwc _
        _ = addr + 6 + bits.length + 1 := h2
        _ ≤ addr + 6 + bits.length + 16 := Nat.add_le_add_left (by decide) _
        _ ≤ bound := hb1
    exact lt_of_le_of_lt h1 hbound
  have h1d : (3 * fksHash p a1 m1 key + 1) * wDir = 3 * fksHash p a1 m1 key * wDir + wDir := by
    ring
  have h2d : (3 * fksHash p a1 m1 key + 2) * wDir =
      (3 * fksHash p a1 m1 key + 1) * wDir + wDir := by ring
  have h1s : offSlots + (2 * (offJ + fksHash p a2 m2 key) + 1) * wSlot =
      offSlots + 2 * (offJ + fksHash p a2 m2 key) * wSlot + wSlot := by ring
  have hd0_bd : 3 * fksHash p a1 m1 key * wDir + wDir ≤ bits.length :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right wDir (Nat.le_add_right _ 2)) _) hd_bd
  have hd1_bd : (3 * fksHash p a1 m1 key + 1) * wDir + wDir ≤ bits.length :=
    le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right wDir (Nat.add_le_add_left (by decide) _)) _)
      hd_bd
  have hs0_bd : offSlots + 2 * (offJ + fksHash p a2 m2 key) * wSlot + wSlot ≤ bits.length :=
    le_trans (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right wSlot (Nat.le_add_right _ 1)) _) _) hs_bd
  unfold fksLookupCode
  rcases fks_p1 hbound hwDir_pos haddr6 hb2
      (hle_b _ (le_trans (Nat.le_add_right _ _) hd0_bd))
      hbase hkey hm0 hm1 hm2 hm3 with ⟨x1, hx1, h1b, h1k, h1p, h1sb, h1sl, h1sp, h1m⟩
  rcases fks_callRead hw hwDir_pos hwDir_lt hd0_bd (h1m ▸ hbitsAt) hfit_addr
      (hfit_b _ hd0_bd) h1sb h1sp h1sl with ⟨x2, hx2, h2o, h2sb, h2sp, h2sl, h2keep, h2m⟩
  rw [hd0] at h2o; rw [h1m] at h2m
  rcases fks_adv (dst := FKSReg.rOff) (by decide) hbound (hle_b _ hd0_bd) h2o h2sp h2sl with
    ⟨x3, hx3, h3off, h3sp, h3sl, h3sb, h3keep, h3m⟩
  rw [h2sb] at h3sb; rw [h2m] at h3m; rw [← h1d] at h3sp
  rcases fks_callRead hw hwDir_pos hwDir_lt hd1_bd (h3m ▸ hbitsAt) hfit_addr
      (hfit_b _ hd1_bd) h3sb h3sp h3sl with ⟨x4, hx4, h4o, h4sb, h4sp, h4sl, h4keep, h4m⟩
  rw [hd1] at h4o; rw [h3m] at h4m
  rcases fks_adv (dst := FKSReg.rA2) (by decide) hbound (hle_b _ hd1_bd) h4o h4sp h4sl with
    ⟨x5, hx5, h5a2, h5sp, h5sl, h5sb, h5keep, h5m⟩
  rw [h4sb] at h5sb; rw [h4m] at h5m; rw [← h2d] at h5sp
  rcases fks_callRead hw hwDir_pos hwDir_lt hd_bd (h5m ▸ hbitsAt) hfit_addr
      (hfit_b _ hd_bd) h5sb h5sp h5sl with ⟨x6, hx6, h6o, h6sb, _, _, h6keep, h6m⟩
  rw [hd2] at h6o; rw [h5m] at h6m
  have h6b : x6.regs FKSReg.base = addr :=
    (h6keep _ (by decide)).trans ((h5keep _ (by decide) (by decide)).trans
      ((h4keep _ (by decide)).trans ((h3keep _ (by decide) (by decide)).trans
        ((h2keep _ (by decide)).trans h1b))))
  have h6k : x6.regs FKSReg.key = key :=
    (h6keep _ (by decide)).trans ((h5keep _ (by decide) (by decide)).trans
      ((h4keep _ (by decide)).trans ((h3keep _ (by decide) (by decide)).trans
        ((h2keep _ (by decide)).trans h1k))))
  have h6p : x6.regs FKSReg.rP = p :=
    (h6keep _ (by decide)).trans ((h5keep _ (by decide) (by decide)).trans
      ((h4keep _ (by decide)).trans ((h3keep _ (by decide) (by decide)).trans
        ((h2keep _ (by decide)).trans h1p))))
  have h6off : x6.regs FKSReg.rOff = offJ :=
    (h6keep _ (by decide)).trans ((h5keep _ (by decide) (by decide)).trans
      ((h4keep _ (by decide)).trans h3off))
  have h6a2 : x6.regs FKSReg.rA2 = a2 := (h6keep _ (by decide)).trans h5a2
  rcases fks_p4 hbound hwSlot_pos haddr5 hb3
      (hle_b _ (le_trans (Nat.le_add_right _ _) hs0_bd))
      h6b h6k h6p h6off h6a2 h6o h6sb (h6m ▸ hm4) (h6m ▸ hm5) with
    ⟨x7, hx7, h7b, h7k, h7sb, h7sl, h7sp, h7m⟩
  rw [h6m] at h7m
  rcases fks_callRead hw hwSlot_pos hwSlot_lt hs0_bd (h7m ▸ hbitsAt) hfit_addr
      (hfit_b _ hs0_bd) h7sb h7sp h7sl with ⟨x8, hx8, h8o, h8sb, h8sp, h8sl, h8keep, h8m⟩
  rw [hs0] at h8o; rw [h7m] at h8m
  rcases fks_adv (dst := FKSReg.rOff) (by decide) hbound (hle_b _ hs0_bd) h8o h8sp h8sl with
    ⟨x9, hx9, h9off, h9sp, h9sl, h9sb, h9keep, h9m⟩
  rw [h8sb] at h9sb; rw [h8m] at h9m; rw [← h1s] at h9sp
  rcases fks_callRead hw hwSlot_pos hwSlot_lt hs_bd (h9m ▸ hbitsAt) hfit_addr
      (hfit_b _ hs_bd) h9sb h9sp h9sl with ⟨x10, hx10, h10o, _, _, _, h10keep, h10m⟩
  rw [hs1] at h10o; rw [h9m] at h10m
  rcases fks_p6 hbound hb4
      ((h10keep _ (by decide)).trans ((h9keep _ (by decide) (by decide)).trans
        ((h8keep _ (by decide)).trans h7b)))
      ((h10keep _ (by decide)).trans ((h9keep _ (by decide) (by decide)).trans
        ((h8keep _ (by decide)).trans h7k)))
      ((h10keep _ (by decide)).trans h9off) h10o with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
  have hseq := hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq
    (hx8.seq (hx9.seq (hx10.seq hy)))))))))
  exact ⟨y, hseq.mono (T₂ := 150) (by decide), hyf, hyo, hyb, hyk, hym.trans h10m⟩

/-- `fksLookupCode` answers static membership & value lookup in at most `150` Word-RAM
instructions (`O(1)` worst-case time) without modifying memory or `base`, `key`. -/
theorem fksLookupCode_exec {U V w addr key : ℕ} {K : Finset ℕ} (hK : ∀ z ∈ K, z < U)
    {val : ℕ → ℕ} (hval : ∀ z ∈ K, val z < V) {x : Data 20}
    (hw : 4 ≤ w)
    (hfit : Fits w (max (addr + 6 + (buildFKS U V K hK val).bits.length + 16)
      (fksPrime U * U + U + 1)))
    (hwDir_lt : (buildFKS U V K hK val).wDir < w)
    (hwSlot_lt : (buildFKS U V K hK val).wSlot < w)
    (hkey_lt : key < U)
    (hlayout : FKSAt V addr w hK val x.mem)
    (hbase : x.regs FKSReg.base = addr)
    (hkey : x.regs FKSReg.key = key) :
    ∃ y, ExecWithin w fksLookupCode x y 150 ∧
      (key ∈ K → y.regs FKSReg.found = 1 ∧ y.regs FKSReg.out = val key) ∧
      (key ∉ K → y.regs FKSReg.found = 0 ∧ y.regs FKSReg.out = 0) ∧
      y.regs FKSReg.base = addr ∧ y.regs FKSReg.key = key ∧ y.mem = x.mem := by
  classical
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hbitsAt⟩ := hlayout
  obtain ⟨offJ, a2, m2, sk, sv, _, _, ha1_lt, ha2_lt, hd_bd, hd0, hd1, hd2,
    hs_bd, hs0, hs1, hmem_in, hmem_out⟩ := fks_query_spec hK hval hkey_lt
  have hbound : max (addr + 6 + (buildFKS U V K hK val).bits.length + 16)
      (fksPrime U * U + U + 1) < 2 ^ w := hfit
  have hp_eq : (buildFKS U V K hK val).p = fksPrime U := rfl
  have hwDir_pos : 1 ≤ (buildFKS U V K hK val).wDir := one_le_bitWidth _
  have hwSlot_pos : 1 ≤ (buildFKS U V K hK val).wSlot := one_le_bitWidth _
  have ha1k : (buildFKS U V K hK val).a1 * key ≤ fksPrime U * U :=
    Nat.mul_le_mul (hp_eq ▸ ha1_lt.le) hkey_lt.le
  have ha2k : a2 * key ≤ fksPrime U * U := Nat.mul_le_mul (hp_eq ▸ ha2_lt.le) hkey_lt.le
  rcases fksLookupCode_exec_core hw hbound hwDir_pos hwDir_lt hwSlot_pos
      hwSlot_lt (le_max_left _ _) (ha1k.trans (by omega)) (ha2k.trans (by omega)) (by omega)
      hd_bd hd0 hd1 hd2 hs_bd hs0 hs1 (by simpa using hm0) hm1 hm2 hm3 hm4 hm5 hbitsAt
      hbase hkey with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
  refine ⟨y, hy, ?_, ?_, hyb, hyk, hym⟩
  · intro hin
    obtain ⟨hsk, hsv⟩ := hmem_in hin
    rw [hyf, hyo, hsk, hsv]; simp
  · intro hout
    have hne := hmem_out hout
    rw [hyf, hyo]; simp [hne]

end Papers.arxiv_2311_02427
