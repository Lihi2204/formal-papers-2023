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

public import Papers.arxiv_2311_02427.FKSHash

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Willard (1983) X-Fast Trie Predecessor in `Cslib.WordRAM`

This module formalizes an X-fast trie predecessor data structure on top of `FKSHash`
(`Papers.arxiv_2311_02427.FKSHash`):

Given a strictly increasing nonempty list `K` of `q` keys `< 2^L` (`L ≥ 1`), every prefix
`(ℓ, k / 2^(L - ℓ))` (`0 ≤ ℓ ≤ L`) together with its contiguous index range `[minIdx, maxIdx]`
is stored in a single FKS static perfect hash table (`O(q * L * (L + log q))` bits). Binary
searching the deepest present prefix level `ℓ ∈ [0, L]` yields the exact predecessor index in
worst-case `O(log L) = O(log log U)` Word-RAM instructions (`xfastPredCode`, at most
`220 + 180 * (Nat.log 2 L + 2)` instructions).

## Main definitions

* `Papers.arxiv_2311_02427.xfastNodes`, `xfastVal`, `xfastWords`, `XFastAt`, `packXFastMem`:
  X-fast trie prefix set, packed interval value, and `Cslib.WordRAM` layout.
* `Papers.arxiv_2311_02427.xfastPredCode`: fixed `Cslib.WordRAM.Code .standard 36` predecessor
  program.

## Main results

* `Papers.arxiv_2311_02427.xfast_bits_le`: explicit `O(q * L * (L + log q))` bit bound.
* `Papers.arxiv_2311_02427.xfastPredCode_exec`: exact predecessor correctness in
  `≤ 220 + 180 * (Nat.log 2 L + 2)` Word-RAM instructions.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Prefix Set, Interval Values, and Predecessor Mathematics -/

/-- All trie node keys `ℓ * 2^L + (K[i] / 2^(L - ℓ))` across levels `ℓ ∈ [0, L]`. -/
noncomputable def xfastNodes (L : ℕ) (K : List ℕ) : Finset ℕ :=
  (Finset.range (L + 1) ×ˢ Finset.range K.length).image
    fun p ↦ p.1 * 2 ^ L + K.getD p.2 0 / 2 ^ (L - p.1)

/-- Cardinality of `xfastNodes L K` is at most `(L + 1) * K.length`. -/
theorem card_xfastNodes_le (L : ℕ) (K : List ℕ) :
    (xfastNodes L K).card ≤ (L + 1) * K.length := by
  dsimp only [xfastNodes]
  exact Finset.card_image_le.trans (by simp)

/-- Every key in `xfastNodes L K` is `< (L + 1) * 2 ^ L` when all `k ∈ K` satisfy `k < 2 ^ L`. -/
theorem xfastNodes_lt {L : ℕ} {K : List ℕ} (hK : ∀ k ∈ K, k < 2 ^ L) :
    ∀ z ∈ xfastNodes L K, z < (L + 1) * 2 ^ L := by
  intro z hz
  simp only [xfastNodes, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hz
  rcases hz with ⟨⟨ℓ, i⟩, ⟨hℓ, hi⟩, rfl⟩
  have hki : K.getD i 0 < 2 ^ L := by
    rw [List.getD_eq_getElem?_getD]; simp only [hi, List.getElem?_eq_getElem, Option.getD_some]
    exact hK _ (List.getElem_mem hi)
  have hdiv : K.getD i 0 / 2 ^ (L - ℓ) < 2 ^ L :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hki
  have h1 : (ℓ + 1) * 2 ^ L ≤ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ hℓ
  have h2 : (ℓ + 1) * 2 ^ L = ℓ * 2 ^ L + 2 ^ L := by ring
  dsimp only
  omega

/-- Value stored at trie node `z`: packs `minIdx * K.length + maxIdx` of the contiguous index
interval `{ i < K.length | K[i] / 2^(L - ℓ) = pref }` where `ℓ = z / 2^L`, `pref = z % 2^L`. -/
noncomputable def xfastVal (L : ℕ) (K : List ℕ) (z : ℕ) : ℕ :=
  let ℓ := z / 2 ^ L
  let pref := z % 2 ^ L
  let S := (Finset.range K.length).filter fun i ↦ K.getD i 0 / 2 ^ (L - ℓ) = pref
  if h : S.Nonempty then S.min' h * K.length + S.max' h else 0

/-- Every `xfastVal L K z` is `< K.length * K.length + 1`. -/
theorem xfastVal_lt (L : ℕ) (K : List ℕ) (z : ℕ) :
    xfastVal L K z < K.length * K.length + 1 := by
  dsimp only [xfastVal]
  split_ifs with h
  · set S := (Finset.range K.length).filter fun i ↦
      K.getD i 0 / 2 ^ (L - z / 2 ^ L) = z % 2 ^ L
    have hmin : S.min' h < K.length :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S h)).1
    have hmax : S.max' h < K.length :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S h)).1
    have h1 : (S.min' h + 1) * K.length ≤ K.length * K.length := Nat.mul_le_mul_right _ hmin
    have h2 : (S.min' h + 1) * K.length = S.min' h * K.length + K.length := by ring
    change S.min' h * K.length + S.max' h < K.length * K.length + 1
    omega
  · omega

/-- Core X-fast trie predecessor mathematics: if `K` is strictly increasing, `K.length ≥ 1`,
`K[0] ≤ x < 2 ^ L`, and `ℓ ≤ L` is maximal with `ℓ * 2^L + (x / 2^(L - ℓ)) ∈ xfastNodes L K`,
then unpacking `(minIdx, maxIdx)` from `xfastVal L K (ℓ * 2^L + x / 2^(L - ℓ))` yields the exact
predecessor index `i < K.length` (`K[i] ≤ x`, `∀ j > i, x < K[j]`, and `1 ≤ minIdx` when
subtracting `1`). -/
theorem xfast_pred_math {L : ℕ} {K : List ℕ} (hK_ne : 1 ≤ K.length)
    (hK_sort : K.Pairwise (· < ·)) (hK_lt : ∀ k ∈ K, k < 2 ^ L)
    {x ℓ : ℕ} (hx_ge : K.getD 0 0 ≤ x) (hx_lt : x < 2 ^ L) (hℓ_le : ℓ ≤ L)
    (hin : ℓ * 2 ^ L + x / 2 ^ (L - ℓ) ∈ xfastNodes L K)
    (hmax : ℓ < L → (ℓ + 1) * 2 ^ L + x / 2 ^ (L - (ℓ + 1)) ∉ xfastNodes L K) :
    let v := xfastVal L K (ℓ * 2 ^ L + x / 2 ^ (L - ℓ))
    let minIdx := v / K.length
    let maxIdx := v % K.length
    let ans := if ℓ = L then maxIdx
      else if (x / 2 ^ (L - (ℓ + 1))) % 2 = 1 then maxIdx else minIdx - 1
    (ℓ < L → (x / 2 ^ (L - (ℓ + 1))) % 2 ≠ 1 → 1 ≤ minIdx) ∧
    ans < K.length ∧ K.getD ans 0 ≤ x ∧ ∀ j < K.length, ans < j → x < K.getD j 0 := by
  dsimp only
  have hget : ∀ i (hi : i < K.length), K.getD i 0 = K[i]'hi := by
    intro i hi; rw [List.getD_eq_getElem?_getD]
    simp only [hi, List.getElem?_eq_getElem, Option.getD_some]
  have hmono : ∀ {a b}, a < b → b < K.length → K.getD a 0 < K.getD b 0 := by
    intro a b hab hb
    rw [hget a (by omega), hget b hb]
    exact List.pairwise_iff_getElem.mp hK_sort a b (by omega) hb hab
  have hpref_lt : x / 2 ^ (L - ℓ) < 2 ^ L := lt_of_le_of_lt (Nat.div_le_self _ _) hx_lt
  have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hz_div : (ℓ * 2 ^ L + x / 2 ^ (L - ℓ)) / 2 ^ L = ℓ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2L_pos, Nat.div_eq_of_lt hpref_lt, Nat.zero_add]
  have hz_mod : (ℓ * 2 ^ L + x / 2 ^ (L - ℓ)) % 2 ^ L = x / 2 ^ (L - ℓ) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpref_lt]
  set S := (Finset.range K.length).filter fun i ↦ K.getD i 0 / 2 ^ (L - ℓ) = x / 2 ^ (L - ℓ)
  have hS_ne : S.Nonempty := by
    simp only [xfastNodes, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hin
    rcases hin with ⟨⟨ℓ', i⟩, ⟨_, hi⟩, heq⟩
    have hki : K.getD i 0 / 2 ^ (L - ℓ') < 2 ^ L := by
      have : K.getD i 0 < 2 ^ L := by rw [hget i hi]; exact hK_lt _ (List.getElem_mem hi)
      exact lt_of_le_of_lt (Nat.div_le_self _ _) this
    have hℓ_eq : ℓ' = ℓ := by
      have h1 := congrArg (· / 2 ^ L) heq
      rw [Nat.add_comm (ℓ' * _), Nat.add_mul_div_right _ _ h2L_pos,
        Nat.div_eq_of_lt hki, Nat.zero_add, hz_div] at h1
      exact h1
    subst hℓ_eq
    have hp_eq : K.getD i 0 / 2 ^ (L - ℓ') = x / 2 ^ (L - ℓ') := by
      have h1 := congrArg (· % 2 ^ L) heq
      rw [Nat.add_comm (ℓ' * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hki, hz_mod] at h1
      exact h1
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hp_eq⟩⟩
  set minIdx := S.min' hS_ne
  set maxIdx := S.max' hS_ne
  have hmin_mem : minIdx ∈ S := Finset.min'_mem S hS_ne
  have hmax_mem : maxIdx ∈ S := Finset.max'_mem S hS_ne
  have hmin_lt : minIdx < K.length := Finset.mem_range.mp (Finset.mem_filter.mp hmin_mem).1
  have hmax_lt : maxIdx < K.length := Finset.mem_range.mp (Finset.mem_filter.mp hmax_mem).1
  have hv_eq : xfastVal L K (ℓ * 2 ^ L + x / 2 ^ (L - ℓ)) = minIdx * K.length + maxIdx := by
    dsimp only [xfastVal]
    rw [hz_div, hz_mod]
    change (if h : S.Nonempty then S.min' h * K.length + S.max' h else 0) =
      minIdx * K.length + maxIdx
    simp only [hS_ne, ↓reduceDIte]
    rfl
  have hv_div : xfastVal L K (ℓ * 2 ^ L + x / 2 ^ (L - ℓ)) / K.length = minIdx := by
    rw [hv_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hmax_lt,
      Nat.zero_add]
  have hv_mod : xfastVal L K (ℓ * 2 ^ L + x / 2 ^ (L - ℓ)) % K.length = maxIdx := by
    rw [hv_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmax_lt]
  rw [hv_div, hv_mod]
  have hgt_max : ∀ j < K.length, maxIdx < j → x < K.getD j 0 := by
    intro j hj hmj
    have hnot : j ∉ S := fun hmem ↦ by have := Finset.le_max' S j hmem; omega
    have hne : K.getD j 0 / 2 ^ (L - ℓ) ≠ x / 2 ^ (L - ℓ) := fun heq ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, heq⟩)
    have hge : K.getD maxIdx 0 / 2 ^ (L - ℓ) ≤ K.getD j 0 / 2 ^ (L - ℓ) :=
      Nat.div_le_div_right (hmono hmj hj).le
    rw [(Finset.mem_filter.mp hmax_mem).2] at hge
    have hlt_div : x / 2 ^ (L - ℓ) < K.getD j 0 / 2 ^ (L - ℓ) := by omega
    by_contra hle; push Not at hle
    have := Nat.div_le_div_right (c := 2 ^ (L - ℓ)) hle; omega
  have hlt_min : ∀ j < K.length, j < minIdx → K.getD j 0 < x := by
    intro j hj hjm
    have hnot : j ∉ S := fun hmem ↦ by have := Finset.min'_le S j hmem; omega
    have hne : K.getD j 0 / 2 ^ (L - ℓ) ≠ x / 2 ^ (L - ℓ) := fun heq ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, heq⟩)
    have hle : K.getD j 0 / 2 ^ (L - ℓ) ≤ K.getD minIdx 0 / 2 ^ (L - ℓ) :=
      Nat.div_le_div_right (hmono hjm hmin_lt).le
    rw [(Finset.mem_filter.mp hmin_mem).2] at hle
    have hlt_div : K.getD j 0 / 2 ^ (L - ℓ) < x / 2 ^ (L - ℓ) := by omega
    by_contra hge; push Not at hge
    have := Nat.div_le_div_right (c := 2 ^ (L - ℓ)) hge; omega
  by_cases hℓL : ℓ = L
  · simp only [hℓL, ↓reduceIte]
    have hmax_eq : K.getD maxIdx 0 = x := by
      have h := (Finset.mem_filter.mp hmax_mem).2
      simpa [hℓL] using h
    exact ⟨fun hlt ↦ by omega, hmax_lt, hmax_eq.le, hgt_max⟩
  · simp only [hℓL, ↓reduceIte]
    have hℓ_lt : ℓ < L := by omega
    have hnot_child := hmax hℓ_lt
    set s := L - (ℓ + 1)
    have hpow : 2 ^ (L - ℓ) = 2 ^ s * 2 := by
      have : L - ℓ = s + 1 := by omega
      rw [this, pow_succ]
    have hdiv_step : ∀ a, a / 2 ^ (L - ℓ) = (a / 2 ^ s) / 2 := fun a ↦ by
      rw [hpow, Nat.div_div_eq_div_mul]
    have hno_match : ∀ i ∈ S, K.getD i 0 / 2 ^ s ≠ x / 2 ^ s := by
      intro i hi heq
      apply hnot_child
      simp only [xfastNodes, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ℓ + 1, i⟩, ⟨by omega, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩, by rw [heq]⟩
    by_cases hbit : (x / 2 ^ s) % 2 = 1
    · simp only [hbit, ↓reduceIte]
      have hmax_le : K.getD maxIdx 0 ≤ x := by
        have hpar := (Finset.mem_filter.mp hmax_mem).2
        rw [hdiv_step, hdiv_step] at hpar
        have hne := hno_match maxIdx hmax_mem
        have hdiv_lt : K.getD maxIdx 0 / 2 ^ s < x / 2 ^ s := by omega
        by_contra hgt; push Not at hgt
        have := Nat.div_le_div_right (c := 2 ^ s) hgt.le; omega
      exact ⟨fun _ hne ↦ absurd rfl hne, hmax_lt, hmax_le, hgt_max⟩
    · simp only [hbit, ↓reduceIte]
      have hbit0 : (x / 2 ^ s) % 2 = 0 := by omega
      have hmin_gt : x < K.getD minIdx 0 := by
        have hpar := (Finset.mem_filter.mp hmin_mem).2
        rw [hdiv_step, hdiv_step] at hpar
        have hne := hno_match minIdx hmin_mem
        have hdiv_gt : x / 2 ^ s < K.getD minIdx 0 / 2 ^ s := by omega
        by_contra hle; push Not at hle
        have := Nat.div_le_div_right (c := 2 ^ s) hle; omega
      have hmin_pos : 1 ≤ minIdx := by
        by_contra h0; push Not at h0
        have : minIdx = 0 := by omega
        rw [this] at hmin_gt; omega
      refine ⟨fun _ _ ↦ hmin_pos, by omega, (hlt_min (minIdx - 1) (by omega) (by omega)).le, ?_⟩
      intro j hj hlt
      by_cases hjm : j = minIdx
      · rwa [hjm]
      · exact lt_trans hmin_gt (hmono (by omega) hj)

/-- `0 ∈ xfastNodes L K` whenever `K.length ≥ 1` and all keys are `< 2^L`. -/
theorem xfast_root_mem {L : ℕ} {K : List ℕ} (hK_ne : 1 ≤ K.length)
    (hK_lt : ∀ k ∈ K, k < 2 ^ L) : 0 ∈ xfastNodes L K := by
  simp only [xfastNodes, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  have h0_lt : 0 < K.length := by omega
  have h0 : K.getD 0 0 < 2 ^ L := by
    rw [List.getD_eq_getElem?_getD]; simp only [h0_lt, List.getElem?_eq_getElem, Option.getD_some]
    exact hK_lt _ (List.getElem_mem h0_lt)
  exact ⟨⟨0, 0⟩, ⟨by omega, h0_lt⟩, by
    change 0 * 2 ^ L + K.getD 0 0 / 2 ^ (L - 0) = 0
    rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.div_eq_of_lt h0]⟩

/-- Prefix membership in `xfastNodes L K` is downward-closed in level `ℓ` for `x < 2 ^ L`. -/
theorem xfast_prefix_mono {L : ℕ} {K : List ℕ} {x ℓ₁ ℓ₂ : ℕ} (hK_lt : ∀ k ∈ K, k < 2 ^ L)
    (hx : x < 2 ^ L) (h12 : ℓ₁ ≤ ℓ₂) (h2L : ℓ₂ ≤ L)
    (hin : ℓ₂ * 2 ^ L + x / 2 ^ (L - ℓ₂) ∈ xfastNodes L K) :
    ℓ₁ * 2 ^ L + x / 2 ^ (L - ℓ₁) ∈ xfastNodes L K := by
  simp only [xfastNodes, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hin ⊢
  rcases hin with ⟨⟨ℓ', i⟩, ⟨_, hi⟩, heq⟩
  have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hki : K.getD i 0 < 2 ^ L := by
    rw [List.getD_eq_getElem?_getD]; simp only [hi, List.getElem?_eq_getElem, Option.getD_some]
    exact hK_lt _ (List.getElem_mem hi)
  have hdiv_lt : K.getD i 0 / 2 ^ (L - ℓ') < 2 ^ L := lt_of_le_of_lt (Nat.div_le_self _ _) hki
  have hdiv_x : x / 2 ^ (L - ℓ₂) < 2 ^ L := lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have hℓ_eq : ℓ' = ℓ₂ := by
    have h1 := congrArg (· / 2 ^ L) heq
    rw [Nat.add_comm (ℓ' * _), Nat.add_mul_div_right _ _ h2L_pos, Nat.div_eq_of_lt hdiv_lt,
      Nat.zero_add, Nat.add_comm (ℓ₂ * _), Nat.add_mul_div_right _ _ h2L_pos,
      Nat.div_eq_of_lt hdiv_x, Nat.zero_add] at h1
    exact h1
  subst hℓ_eq
  have hp_eq : K.getD i 0 / 2 ^ (L - ℓ') = x / 2 ^ (L - ℓ') := by
    have h1 := congrArg (· % 2 ^ L) heq
    rw [Nat.add_comm (ℓ' * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdiv_lt,
      Nat.add_comm (ℓ' * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdiv_x] at h1
    exact h1
  refine ⟨⟨ℓ₁, i⟩, ⟨by omega, hi⟩, ?_⟩
  have hpow : 2 ^ (L - ℓ₁) = 2 ^ (L - ℓ') * 2 ^ (ℓ' - ℓ₁) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hp_eq]

/-! ### `Cslib.WordRAM` Layout and Space Bound -/

/-- Total `w`-bit words occupied by an `XFastAt` layout. -/
@[expose] noncomputable def xfastWords (w L : ℕ) {K : List ℕ} (hK : ∀ k ∈ K, k < 2 ^ L) : ℕ :=
  4 + fksWords (U := (L + 1) * 2 ^ L) (K.length * K.length + 1) w
    (xfastNodes_lt hK) (xfastVal L K)

/-- Formula for `xfastWords`. -/
theorem xfastWords_eq (w L : ℕ) {K : List ℕ} (hK : ∀ k ∈ K, k < 2 ^ L) :
    xfastWords w L hK = 4 + fksWords (U := (L + 1) * 2 ^ L) (K.length * K.length + 1) w
      (xfastNodes_lt hK) (xfastVal L K) := rfl

/-- Memory predicate for `XFastAt addr w L K mem`:
4-word header (`L`, `2 ^ L`, `K.length`, `K.getD 0 0`) followed by `FKSAt (addr + 4) w`. -/
def XFastAt (addr w L : ℕ) {K : List ℕ} (hK : ∀ k ∈ K, k < 2 ^ L) (mem : ℕ → ℕ) : Prop :=
  mem (addr + 0) = L ∧
  mem (addr + 1) = 2 ^ L ∧
  mem (addr + 2) = K.length ∧
  mem (addr + 3) = K.getD 0 0 ∧
  FKSAt (U := (L + 1) * 2 ^ L) (K.length * K.length + 1) (addr + 4) w
    (xfastNodes_lt hK) (xfastVal L K) mem

/-- Disjoint memory packer for `XFastAt`. -/
noncomputable def packXFastMem (addr w L : ℕ) {K : List ℕ} (hK : ∀ k ∈ K, k < 2 ^ L)
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let mem1 := packFKSMem (U := (L + 1) * 2 ^ L) (K.length * K.length + 1) (addr + 4) w
    (xfastNodes_lt hK) (xfastVal L K) mem
  fun a ↦
    if a = addr + 0 then L
    else if a = addr + 1 then 2 ^ L
    else if a = addr + 2 then K.length
    else if a = addr + 3 then K.getD 0 0
    else mem1 a

/-- `packXFastMem` satisfies `XFastAt`. -/
theorem xfastAt_packXFastMem (addr w L : ℕ) {K : List ℕ} (hK : ∀ k ∈ K, k < 2 ^ L)
    (mem : ℕ → ℕ) : XFastAt addr w L hK (packXFastMem addr w L hK mem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [packXFastMem]
  · simp [packXFastMem]
  · simp [packXFastMem]
  · simp [packXFastMem]
  · have hf := fksAt_packFKSMem (U := (L + 1) * 2 ^ L) (K.length * K.length + 1) (addr + 4) w
      (xfastNodes_lt hK) (xfastVal L K) mem
    have heq_on : ∀ a, addr + 4 ≤ a →
        packXFastMem addr w L hK mem a =
          packFKSMem (U := (L + 1) * 2 ^ L) (K.length * K.length + 1) (addr + 4) w
            (xfastNodes_lt hK) (xfastVal L K) mem a := by
      intro a ha
      dsimp only [packXFastMem]
      have hne : ∀ k < 4, a ≠ addr + k := by intro k hk; omega
      simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
        ↓reduceIte]
    exact fksAt_of_eq_on (U := (L + 1) * 2 ^ L) (K.length * K.length + 1) (addr + 4) w
      (xfastNodes_lt hK) (xfastVal L K) hf (fun a ha _ ↦ heq_on a ha)

/-- `XFastAt` depends only on words in `[addr, addr + xfastWords w L hK)`. -/
theorem xfastAt_of_eq_on {addr w L : ℕ} {K : List ℕ} {hK : ∀ k ∈ K, k < 2 ^ L}
    {mem₁ mem₂ : ℕ → ℕ} (h : XFastAt addr w L hK mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + xfastWords w L hK → mem₂ a = mem₁ a) :
    XFastAt addr w L hK mem₂ := by
  obtain ⟨m0, m1, m2, m3, hF⟩ := h
  have hxw : xfastWords w L hK = 4 + fksWords (U := (L + 1) * 2 ^ L)
      (K.length * K.length + 1) w (xfastNodes_lt hK) (xfastVal L K) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact m0
  · rw [heq _ (by omega) (by omega)]; exact m1
  · rw [heq _ (by omega) (by omega)]; exact m2
  · rw [heq _ (by omega) (by omega)]; exact m3
  · exact fksAt_of_eq_on (U := (L + 1) * 2 ^ L) (K.length * K.length + 1) (addr + 4) w
      (xfastNodes_lt hK) (xfastVal L K) hF (fun a ha1 ha2 ↦ heq a (by omega) (by omega))

/-- `packXFastMem` leaves memory outside `[addr, addr + xfastWords w L hK)` unchanged. -/
theorem packXFastMem_eq_of_outside {addr w L a : ℕ} {K : List ℕ} (hK : ∀ k ∈ K, k < 2 ^ L)
    (mem : ℕ → ℕ) (hout : a < addr ∨ addr + xfastWords w L hK ≤ a) :
    packXFastMem addr w L hK mem a = mem a := by
  dsimp only [packXFastMem, xfastWords] at hout ⊢
  have hne : ∀ k < 4, a ≠ addr + k := by intro k hk; omega
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega), ↓reduceIte]
  exact packFKSMem_eq_of_outside _ _ _ mem (by omega)

/-- Bit-length upper bound for the FKS table inside `XFastAt` (`O(q * L * (L + log q))`). -/
theorem xfast_bits_le {L : ℕ} {K : List ℕ} (hK : ∀ k ∈ K, k < 2 ^ L) :
    (buildFKS ((L + 1) * 2 ^ L) (K.length * K.length + 1)
      (xfastNodes L K) (xfastNodes_lt hK) (xfastVal L K)).bits.length ≤
      (6 * ((L + 1) * K.length) + 3) *
        bitWidth (max (fksPrime ((L + 1) * 2 ^ L)) (6 * ((L + 1) * K.length) + 2)) +
      (12 * ((L + 1) * K.length) + 2) *
        bitWidth (max ((L + 1) * 2 ^ L) (K.length * K.length + 1) + 1) := by
  have h1 := fks_bits_le (U := (L + 1) * 2 ^ L) (K.length * K.length + 1)
    (xfastNodes_lt hK) (xfastVal L K)
  have hc := card_xfastNodes_le L K
  have hw_mono : bitWidth (max (fksPrime ((L + 1) * 2 ^ L)) (6 * (xfastNodes L K).card + 2)) ≤
      bitWidth (max (fksPrime ((L + 1) * 2 ^ L)) (6 * ((L + 1) * K.length) + 2)) := by
    rw [bitWidth_eq, bitWidth_eq]
    exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  exact h1.trans (Nat.add_le_add
    (Nat.mul_le_mul (by omega) hw_mono)
    (Nat.mul_le_mul_right _ (by omega)))

/-! ### `O(log L)` Word-RAM Predecessor Program `xfastPredCode` -/

/- Register indices for `xfastPredCode` (`Fin 36`). -/
namespace XFastReg
/-- Input: base word address of `XFastAt`. -/
abbrev base : Fin 36 := 0
/-- Input: query key `x < 2 ^ L`. -/
abbrev key : Fin 36 := 1
/-- Output: `1` if `K[0] ≤ x`, else `0`. -/
abbrev found : Fin 36 := 2
/-- Output: predecessor index `i < K.length`, or `0` if `x < K[0]`. -/
abbrev out : Fin 36 := 3
/-- Cached `L`. -/
abbrev rL : Fin 36 := 4
/-- Cached `2 ^ L`. -/
abbrev rTwoL : Fin 36 := 5
/-- Cached `K.length`. -/
abbrev rQ : Fin 36 := 6
/-- Binary search lower bound `lo`. -/
abbrev rLo : Fin 36 := 7
/-- Binary search upper bound `hi`. -/
abbrev rHi : Fin 36 := 8
/-- Cached `bestVal = xfastVal(lo, pref)`. -/
abbrev rBest : Fin 36 := 9
/-- Binary search midpoint `mid`. -/
abbrev rMid : Fin 36 := 10
/-- Loop guard `rLo + 1`. -/
abbrev rLo1 : Fin 36 := 11
/-- Constant `1`. -/
abbrev rOne : Fin 36 := 12
/-- Scratch temp 1. -/
abbrev t1 : Fin 36 := 13
/-- Scratch temp 2. -/
abbrev t2 : Fin 36 := 14
/-- Cached FKS table address `base + 4`. -/
abbrev rFKS : Fin 36 := 15
/-- Injective register map embedding `FKSReg` (`Fin 20`) into registers `16..35`. -/
def fksMap : Fin 20 → Fin 36 := fun k ↦ ⟨16 + k.val, by omega⟩
/-- `fksMap` is injective. -/
theorem fksMap_injective : Function.Injective fksMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [fksMap] at this; omega
/-- FKS sub-register `base`. -/
abbrev fBase : Fin 36 := fksMap FKSReg.base
/-- FKS sub-register `key`. -/
abbrev fKey : Fin 36 := fksMap FKSReg.key
/-- FKS sub-register `found`. -/
abbrev fFound : Fin 36 := fksMap FKSReg.found
/-- FKS sub-register `out`. -/
abbrev fOut : Fin 36 := fksMap FKSReg.out
end XFastReg

/-- Loop body of `xfastPredCode`: probes level `mid = (lo + hi) / 2` in the FKS table. -/
private def xfastLoopBody : Code .standard 36 :=
  open XFastReg in
  .seq (ram[
      rMid ← rLo + rHi; t1 ← #1; rMid ← rMid >>> t1;
      t1 ← rL - rMid; t2 ← key >>> t1;
      fBase ← rFKS; fKey ← rMid * rTwoL; fKey ← fKey + t2])
    (.seq (fksLookupCode.rename fksMap)
      (.seq (.branch (.eq fFound rOne) (ram[rLo ← rMid; rBest ← fOut]) (ram[rHi ← rMid]))
        (ram[rLo1 ← rLo + rOne])))

/-- Fixed `Cslib.WordRAM` program computing the predecessor index in an X-fast trie in at most
`220 + 180 * (Nat.log 2 L + 2)` Word-RAM instructions (`O(log L)` worst-case time). -/
def xfastPredCode : Code .standard 36 :=
  open XFastReg in
  let checkMin : Code .standard 36 := ram[
    rL ← *base;
    t1 ← #1; t1 ← base + t1; rTwoL ← *t1;
    t1 ← #2; t1 ← base + t1; rQ ← *t1;
    t1 ← #3; t1 ← base + t1; t2 ← *t1;
    rOne ← #1;
    t1 ← #4; rFKS ← base + t1
  ]
  let initRoot : Code .standard 36 :=
    .seq (ram[fBase ← rFKS; fKey ← #0])
      (.seq (fksLookupCode.rename fksMap)
        (ram[rLo ← #0; rHi ← rL + rOne; rBest ← fOut; rLo1 ← rLo + rOne]))
  let finishNotLeaf : Code .standard 36 :=
    .seq (ram[
        t1 ← rLo + rOne; t1 ← rL - t1; t2 ← key >>> t1;
        t1 ← #2; t2 ← t2 % t1])
      (.branch (.eq t2 rOne)
        (ram[found ← #1; out ← rBest % rQ])
        (ram[found ← #1; out ← rBest / rQ; out ← out - rOne]))
  let finish : Code .standard 36 :=
    .branch (.eq rLo rL) (ram[found ← #1; out ← rBest % rQ]) finishNotLeaf
  .seq checkMin
    (.branch (.lt key t2) (ram[found ← #0; out ← #0])
      (.seq initRoot (.seq (.loop (.lt rLo1 rHi) xfastLoopBody) finish)))

private lemma xfast_keep_lt16 (z : Data 20) (u : Data 36) (r : Fin 36) (hr : r.val < 16) :
    (z.extend XFastReg.fksMap u).regs r = u.regs r := by
  dsimp only [Data.extend]
  apply Function.extend_apply'
  rintro ⟨k, hk⟩; have := congrArg Fin.val hk; dsimp [XFastReg.fksMap] at this; omega

private lemma xfast_checkMin {w addr kval L twoL q k0 bound : ℕ} {x : Data 36}
    (hbound : bound < 2 ^ w) (h1 : addr + 4 ≤ bound)
    (hbase : x.regs XFastReg.base = addr) (hkey : x.regs XFastReg.key = kval)
    (hm0 : x.mem addr = L) (hm1 : x.mem (addr + 1) = twoL)
    (hm2 : x.mem (addr + 2) = q) (hm3 : x.mem (addr + 3) = k0) :
    ∃ x1, ExecWithin w (open XFastReg in ram[
        rL ← *base;
        t1 ← #1; t1 ← base + t1; rTwoL ← *t1;
        t1 ← #2; t1 ← base + t1; rQ ← *t1;
        t1 ← #3; t1 ← base + t1; t2 ← *t1;
        rOne ← #1;
        t1 ← #4; rFKS ← base + t1]) x x1 13 ∧
      x1.regs XFastReg.base = addr ∧ x1.regs XFastReg.key = kval ∧
      x1.regs XFastReg.rL = L ∧ x1.regs XFastReg.rTwoL = twoL ∧
      x1.regs XFastReg.rQ = q ∧ x1.regs XFastReg.t2 = k0 ∧
      x1.regs XFastReg.rOne = 1 ∧ x1.regs XFastReg.rFKS = addr + 4 ∧ x1.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hf2 : Fits w 2 := hfit 2 (by omega)
  have hf3 : Fits w 3 := hfit 3 (by omega)
  have hf4 : Fits w 4 := hfit 4 (by omega)
  have hfb1 : Fits w (addr + 1) := hfit _ (by omega)
  have hfb2 : Fits w (addr + 2) := hfit _ (by omega)
  have hfb3 : Fits w (addr + 3) := hfit _ (by omega)
  have hfb4 : Fits w (addr + 4) := hfit _ h1
  wram_exec [hbase, hm0, hm1, hm2, hm3, hf1, hf2, hf3, hf4, hfb1, hfb2, hfb3, hfb4]
  wram_simp [hbase, hkey]

private lemma xfast_retZero {w addr kval bound : ℕ} {u : Data 36}
    (hbound : bound < 2 ^ w) (hbase : u.regs XFastReg.base = addr)
    (hkey : u.regs XFastReg.key = kval) :
    ∃ y, ExecWithin w (open XFastReg in (ram[found ← #0; out ← #0] : Code .standard 36)) u y 2 ∧
      y.regs XFastReg.found = 0 ∧ y.regs XFastReg.out = 0 ∧
      y.regs XFastReg.base = addr ∧ y.regs XFastReg.key = kval ∧ y.mem = u.mem := by
  refine WP.exists_execWithin ?_
  have hf0 : Fits w 0 := by change 0 < 2 ^ w; omega
  wram_exec [hf0]
  wram_simp [hbase, hkey]

private lemma xfast_rootPrep {w addr bound : ℕ} {u : Data 36}
    (hbound : bound < 2 ^ w) (hrFKS : u.regs XFastReg.rFKS = addr + 4) :
    ∃ u1, ExecWithin w (open XFastReg in (ram[fBase ← rFKS; fKey ← #0] :
        Code .standard 36)) u u1 2 ∧
      u1.regs XFastReg.fBase = addr + 4 ∧ u1.regs XFastReg.fKey = 0 ∧
      (∀ r : Fin 36, r.val < 16 → u1.regs r = u.regs r) ∧ u1.mem = u.mem := by
  refine WP.exists_execWithin ?_
  have hf0 : Fits w 0 := by change 0 < 2 ^ w; omega
  wram_exec [hrFKS, hf0]
  refine ⟨by wram_simp, by wram_simp, ?_, rfl⟩
  intro r hr
  have hn1 : r ≠ XFastReg.fKey := by
    intro h; have := congrArg Fin.val h; dsimp [XFastReg.fKey, XFastReg.fksMap] at this; omega
  have hn2 : r ≠ XFastReg.fBase := by
    intro h; have := congrArg Fin.val h; dsimp [XFastReg.fBase, XFastReg.fksMap] at this; omega
  simp only [Data.set_regs_of_ne hn1, Data.set_regs_of_ne hn2]

private lemma xfast_rootPost {w addr kval L twoL q v0 bound : ℕ} {u : Data 36}
    (hbound : bound < 2 ^ w) (h1 : L + 1 ≤ bound)
    (hbase : u.regs XFastReg.base = addr) (hkey : u.regs XFastReg.key = kval)
    (hrL : u.regs XFastReg.rL = L) (hrTwoL : u.regs XFastReg.rTwoL = twoL)
    (hrQ : u.regs XFastReg.rQ = q) (hrOne : u.regs XFastReg.rOne = 1)
    (hrFKS : u.regs XFastReg.rFKS = addr + 4) (hfOut : u.regs XFastReg.fOut = v0) :
    ∃ u1, ExecWithin w (open XFastReg in
        ram[rLo ← #0; rHi ← rL + rOne; rBest ← fOut; rLo1 ← rLo + rOne]) u u1 4 ∧
      u1.regs XFastReg.base = addr ∧ u1.regs XFastReg.key = kval ∧
      u1.regs XFastReg.rL = L ∧ u1.regs XFastReg.rTwoL = twoL ∧
      u1.regs XFastReg.rQ = q ∧ u1.regs XFastReg.rOne = 1 ∧
      u1.regs XFastReg.rFKS = addr + 4 ∧ u1.regs XFastReg.rLo = 0 ∧
      u1.regs XFastReg.rHi = L + 1 ∧ u1.regs XFastReg.rBest = v0 ∧
      u1.regs XFastReg.rLo1 = 1 ∧ u1.mem = u.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf0 : Fits w 0 := hfit 0 (by omega)
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hfL1 : Fits w (L + 1) := hfit _ h1
  wram_exec [hrL, hrOne, hfOut, hf0, hf1, hfL1]
  wram_simp [hbase, hkey, hrL, hrTwoL, hrQ, hrOne, hrFKS]

private lemma xfast_midPrep {w addr kval L twoL lo hi bound : ℕ} {u : Data 36}
    (hbound : bound < 2 ^ w) (h1 : lo + hi ≤ bound) (hL_b : L + 1 ≤ bound) (h2 : (lo + hi) / 2 ≤ L)
    (h3 : (lo + hi) / 2 * twoL + kval / 2 ^ (L - (lo + hi) / 2) ≤ bound)
    (hkey : u.regs XFastReg.key = kval) (hrL : u.regs XFastReg.rL = L)
    (hrTwoL : u.regs XFastReg.rTwoL = twoL) (hrLo : u.regs XFastReg.rLo = lo)
    (hrHi : u.regs XFastReg.rHi = hi) (hrFKS : u.regs XFastReg.rFKS = addr + 4) :
    ∃ u1, ExecWithin w (open XFastReg in ram[
        rMid ← rLo + rHi; t1 ← #1; rMid ← rMid >>> t1;
        t1 ← rL - rMid; t2 ← key >>> t1;
        fBase ← rFKS; fKey ← rMid * rTwoL; fKey ← fKey + t2]) u u1 8 ∧
      u1.regs XFastReg.rMid = (lo + hi) / 2 ∧
      u1.regs XFastReg.fBase = addr + 4 ∧
      u1.regs XFastReg.fKey = (lo + hi) / 2 * twoL + kval / 2 ^ (L - (lo + hi) / 2) ∧
      (∀ r : Fin 36, r.val < 16 → r ≠ XFastReg.rMid → r ≠ XFastReg.t1 → r ≠ XFastReg.t2 →
        u1.regs r = u.regs r) ∧ u1.mem = u.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hfs : Fits w (lo + hi) := hfit _ h1
  have hfm : Fits w ((lo + hi) / 2) := hfit _ (by omega)
  have hfsh : Fits w (L - (lo + hi) / 2) := hfit _ (by omega)
  have hfp : Fits w (kval / 2 ^ (L - (lo + hi) / 2)) := hfit _ (by omega)
  have hfmul : Fits w ((lo + hi) / 2 * twoL) := hfit _ (le_trans (Nat.le_add_right _ _) h3)
  have hfk : Fits w ((lo + hi) / 2 * twoL + kval / 2 ^ (L - (lo + hi) / 2)) := hfit _ h3
  have hsh1 : (lo + hi) >>> 1 = (lo + hi) / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hsh2 : kval >>> (L - (lo + hi) / 2) = kval / 2 ^ (L - (lo + hi) / 2) :=
    Nat.shiftRight_eq_div_pow _ _
  wram_exec [hkey, hrL, hrTwoL, hrLo, hrHi, hrFKS, hf1, hfs, hsh1, hfm, hfsh, hsh2, hfp, hfmul, hfk]
  refine ⟨by wram_simp [hsh1], by wram_simp, by wram_simp [hsh1, hsh2], ?_, rfl⟩
  intro r hr hnm hnt1 hnt2
  have hnf1 : r ≠ XFastReg.fKey := by
    intro h; have := congrArg Fin.val h; dsimp [XFastReg.fKey, XFastReg.fksMap] at this; omega
  have hnf2 : r ≠ XFastReg.fBase := by
    intro h; have := congrArg Fin.val h; dsimp [XFastReg.fBase, XFastReg.fksMap] at this; omega
  simp only [Data.set_regs_of_ne hnf1, Data.set_regs_of_ne hnf2, Data.set_regs_of_ne hnt2,
    Data.set_regs_of_ne hnt1, Data.set_regs_of_ne hnm]

private lemma xfast_iterUpdate {w addr kval L twoL q lo hi best mid fnd fout bound : ℕ}
    {u : Data 36}
    (hbound : bound < 2 ^ w) (h1 : lo + 1 ≤ bound) (h2 : mid + 1 ≤ bound)
    (hbase : u.regs XFastReg.base = addr) (hkey : u.regs XFastReg.key = kval)
    (hrL : u.regs XFastReg.rL = L) (hrTwoL : u.regs XFastReg.rTwoL = twoL)
    (hrQ : u.regs XFastReg.rQ = q) (hrLo : u.regs XFastReg.rLo = lo)
    (hrHi : u.regs XFastReg.rHi = hi) (hrBest : u.regs XFastReg.rBest = best)
    (hrMid : u.regs XFastReg.rMid = mid) (hrOne : u.regs XFastReg.rOne = 1)
    (hrFKS : u.regs XFastReg.rFKS = addr + 4)
    (hfFound : u.regs XFastReg.fFound = fnd) (hfOut : u.regs XFastReg.fOut = fout) :
    ∃ z, ExecWithin w (open XFastReg in
        .seq (.branch (.eq fFound rOne) (ram[rLo ← rMid; rBest ← fOut]) (ram[rHi ← rMid]))
          (ram[rLo1 ← rLo + rOne])) u z 5 ∧
      z.regs XFastReg.base = addr ∧ z.regs XFastReg.key = kval ∧
      z.regs XFastReg.rL = L ∧ z.regs XFastReg.rTwoL = twoL ∧
      z.regs XFastReg.rQ = q ∧ z.regs XFastReg.rOne = 1 ∧ z.regs XFastReg.rFKS = addr + 4 ∧
      z.regs XFastReg.rLo = (if fnd = 1 then mid else lo) ∧
      z.regs XFastReg.rHi = (if fnd = 1 then hi else mid) ∧
      z.regs XFastReg.rBest = (if fnd = 1 then fout else best) ∧
      z.regs XFastReg.rLo1 = (if fnd = 1 then mid else lo) + 1 ∧ z.mem = u.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  by_cases hf : fnd = 1
  · have hb : ∃ u1, ExecWithin w (open XFastReg in (ram[rLo ← rMid; rBest ← fOut] :
          Code .standard 36)) u u1 2 ∧
        u1.regs XFastReg.base = addr ∧ u1.regs XFastReg.key = kval ∧
        u1.regs XFastReg.rL = L ∧ u1.regs XFastReg.rTwoL = twoL ∧
        u1.regs XFastReg.rQ = q ∧ u1.regs XFastReg.rOne = 1 ∧ u1.regs XFastReg.rFKS = addr + 4 ∧
        u1.regs XFastReg.rLo = mid ∧ u1.regs XFastReg.rHi = hi ∧
        u1.regs XFastReg.rBest = fout ∧ u1.mem = u.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hrMid, hfOut]
      wram_simp [hbase, hkey, hrL, hrTwoL, hrQ, hrHi, hrOne, hrFKS]
    rcases hb with ⟨u1, hu1, h1b, h1k, h1L, h12L, h1Q, h11, h1F, h1Lo, h1Hi, h1Best, h1m⟩
    have hp : ∃ z, ExecWithin w (open XFastReg in (ram[rLo1 ← rLo + rOne] :
          Code .standard 36)) u1 z 1 ∧
        z.regs XFastReg.base = addr ∧ z.regs XFastReg.key = kval ∧
        z.regs XFastReg.rL = L ∧ z.regs XFastReg.rTwoL = twoL ∧
        z.regs XFastReg.rQ = q ∧ z.regs XFastReg.rOne = 1 ∧ z.regs XFastReg.rFKS = addr + 4 ∧
        z.regs XFastReg.rLo = mid ∧ z.regs XFastReg.rHi = hi ∧
        z.regs XFastReg.rBest = fout ∧ z.regs XFastReg.rLo1 = mid + 1 ∧ z.mem = u.mem := by
      refine WP.exists_execWithin ?_
      have hfm1 : Fits w (mid + 1) := hfit _ h2
      wram_exec [h1Lo, h11, hfm1]
      wram_simp [h1b, h1k, h1L, h12L, h1Q, h11, h1F, h1Lo, h1Hi, h1Best, h1m]
    rcases hp with ⟨z, hz, hzb, hzk, hzL, hz2L, hzQ, hz1, hzF, hzLo, hzHi, hzBest, hzLo1, hzm⟩
    have hbr : ExecWithin w (open XFastReg in
          .branch (.eq fFound rOne) (ram[rLo ← rMid; rBest ← fOut]) (ram[rHi ← rMid])) u u1 3 :=
      hu1.branch_pos (by
        change u.regs XFastReg.fFound = u.regs XFastReg.rOne; rw [hfFound, hrOne, hf])
    exact ⟨z, (hbr.seq hz).mono (by decide), hzb, hzk, hzL, hz2L, hzQ, hz1, hzF,
      by simp [hf, hzLo], by simp [hf, hzHi], by simp [hf, hzBest], by simp [hf, hzLo1], hzm⟩
  · have hb : ∃ u1, ExecWithin w (open XFastReg in (ram[rHi ← rMid] : Code .standard 36)) u u1 1 ∧
        u1.regs XFastReg.base = addr ∧ u1.regs XFastReg.key = kval ∧
        u1.regs XFastReg.rL = L ∧ u1.regs XFastReg.rTwoL = twoL ∧
        u1.regs XFastReg.rQ = q ∧ u1.regs XFastReg.rOne = 1 ∧ u1.regs XFastReg.rFKS = addr + 4 ∧
        u1.regs XFastReg.rLo = lo ∧ u1.regs XFastReg.rHi = mid ∧
        u1.regs XFastReg.rBest = best ∧ u1.mem = u.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hrMid]
      wram_simp [hbase, hkey, hrL, hrTwoL, hrQ, hrLo, hrBest, hrOne, hrFKS]
    rcases hb with ⟨u1, hu1, h1b, h1k, h1L, h12L, h1Q, h11, h1F, h1Lo, h1Hi, h1Best, h1m⟩
    have hp : ∃ z, ExecWithin w (open XFastReg in (ram[rLo1 ← rLo + rOne] :
          Code .standard 36)) u1 z 1 ∧
        z.regs XFastReg.base = addr ∧ z.regs XFastReg.key = kval ∧
        z.regs XFastReg.rL = L ∧ z.regs XFastReg.rTwoL = twoL ∧
        z.regs XFastReg.rQ = q ∧ z.regs XFastReg.rOne = 1 ∧ z.regs XFastReg.rFKS = addr + 4 ∧
        z.regs XFastReg.rLo = lo ∧ z.regs XFastReg.rHi = mid ∧
        z.regs XFastReg.rBest = best ∧ z.regs XFastReg.rLo1 = lo + 1 ∧ z.mem = u.mem := by
      refine WP.exists_execWithin ?_
      have hfl1 : Fits w (lo + 1) := hfit _ h1
      wram_exec [h1Lo, h11, hfl1]
      wram_simp [h1b, h1k, h1L, h12L, h1Q, h11, h1F, h1Lo, h1Hi, h1Best, h1m]
    rcases hp with ⟨z, hz, hzb, hzk, hzL, hz2L, hzQ, hz1, hzF, hzLo, hzHi, hzBest, hzLo1, hzm⟩
    have hbr : ExecWithin w (open XFastReg in
          .branch (.eq fFound rOne) (ram[rLo ← rMid; rBest ← fOut]) (ram[rHi ← rMid])) u u1 3 :=
      hu1.branch_neg
        (by change u.regs XFastReg.fFound ≠ u.regs XFastReg.rOne; rw [hfFound, hrOne]; exact hf)
    exact ⟨z, (hbr.seq hz).mono (by decide), hzb, hzk, hzL, hz2L, hzQ, hz1, hzF,
      by simp [hf, hzLo], by simp [hf, hzHi], by simp [hf, hzBest], by simp [hf, hzLo1], hzm⟩

private lemma xfast_finish {w addr kval L q lo best bound : ℕ} {u : Data 36}
    (hbound : bound < 2 ^ w) (h1 : L + 2 ≤ bound) (hkey_b : kval ≤ bound)
    (hbest_b : best ≤ bound) (h2 : lo ≤ L)
    (h4 : lo < L → (kval / 2 ^ (L - (lo + 1))) % 2 ≠ 1 → 1 ≤ best / q)
    (hbase : u.regs XFastReg.base = addr) (hkey : u.regs XFastReg.key = kval)
    (hrL : u.regs XFastReg.rL = L) (hrQ : u.regs XFastReg.rQ = q)
    (hrLo : u.regs XFastReg.rLo = lo) (hrBest : u.regs XFastReg.rBest = best)
    (hrOne : u.regs XFastReg.rOne = 1) :
    ∃ y, ExecWithin w (open XFastReg in
        .branch (.eq rLo rL) (ram[found ← #1; out ← rBest % rQ])
          (.seq (ram[t1 ← rLo + rOne; t1 ← rL - t1; t2 ← key >>> t1; t1 ← #2; t2 ← t2 % t1])
            (.branch (.eq t2 rOne) (ram[found ← #1; out ← rBest % rQ])
              (ram[found ← #1; out ← rBest / rQ; out ← out - rOne])))) u y 12 ∧
      y.regs XFastReg.found = 1 ∧
      y.regs XFastReg.out = (if lo = L then best % q
        else if (kval / 2 ^ (L - (lo + 1))) % 2 = 1 then best % q else best / q - 1) ∧
      y.regs XFastReg.base = addr ∧ y.regs XFastReg.key = kval ∧ y.mem = u.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hf2 : Fits w 2 := hfit 2 (by omega)
  have hfbm : Fits w (best % q) := hfit _ (by have := Nat.mod_le best q; omega)
  have hfbd : Fits w (best / q) := hfit _ (by have := Nat.div_le_self best q; omega)
  by_cases hloL : lo = L
  · have hb : ∃ y, ExecWithin w (open XFastReg in (ram[found ← #1; out ← rBest % rQ] :
          Code .standard 36)) u y 2 ∧
        y.regs XFastReg.found = 1 ∧ y.regs XFastReg.out = best % q ∧
        y.regs XFastReg.base = addr ∧ y.regs XFastReg.key = kval ∧ y.mem = u.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hrBest, hrQ, hf1, hfbm]
      wram_simp [hbase, hkey]
    rcases hb with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
    have hbr : ExecWithin w (open XFastReg in
          .branch (.eq rLo rL) (ram[found ← #1; out ← rBest % rQ])
            (.seq (ram[t1 ← rLo + rOne; t1 ← rL - t1; t2 ← key >>> t1; t1 ← #2; t2 ← t2 % t1])
              (.branch (.eq t2 rOne) (ram[found ← #1; out ← rBest % rQ])
                (ram[found ← #1; out ← rBest / rQ; out ← out - rOne])))) u y 3 :=
      hy.branch_pos (by change u.regs XFastReg.rLo = u.regs XFastReg.rL; rw [hrLo, hrL, hloL])
    exact ⟨y, hbr.mono (by decide), hyf, by simp [hloL, hyo], hyb, hyk, hym⟩
  · have hlo_lt : lo < L := by omega
    have hprep : ∃ u1, ExecWithin w (open XFastReg in
          (ram[t1 ← rLo + rOne; t1 ← rL - t1; t2 ← key >>> t1; t1 ← #2; t2 ← t2 % t1] :
            Code .standard 36)) u u1 5 ∧
        u1.regs XFastReg.t2 = (kval / 2 ^ (L - (lo + 1))) % 2 ∧
        u1.regs XFastReg.rOne = 1 ∧ u1.regs XFastReg.rBest = best ∧
        u1.regs XFastReg.rQ = q ∧ u1.regs XFastReg.base = addr ∧
        u1.regs XFastReg.key = kval ∧ u1.mem = u.mem := by
      refine WP.exists_execWithin ?_
      have hfl1 : Fits w (lo + 1) := hfit _ (by omega)
      have hfsh : Fits w (L - (lo + 1)) := hfit _ (by omega)
      have hfkd : Fits w (kval / 2 ^ (L - (lo + 1))) :=
        hfit _ (by have := Nat.div_le_self kval (2 ^ (L - (lo + 1))); omega)
      have hfkm : Fits w ((kval / 2 ^ (L - (lo + 1))) % 2) :=
        hfit _ (by have := Nat.mod_le (kval / 2 ^ (L - (lo + 1))) 2; omega)
      have hsh : kval >>> (L - (lo + 1)) = kval / 2 ^ (L - (lo + 1)) :=
        Nat.shiftRight_eq_div_pow _ _
      wram_exec [hrLo, hrOne, hrL, hkey, hf2, hfl1, hfsh, hsh, hfkd, hfkm]
      wram_simp [hbase, hkey, hrOne, hrBest, hrQ, hsh]
    rcases hprep with ⟨u1, hu1, h1t2, h11, h1best, h1q, h1b, h1k, h1m⟩
    by_cases hbit : (kval / 2 ^ (L - (lo + 1))) % 2 = 1
    · have hb : ∃ y, ExecWithin w (open XFastReg in (ram[found ← #1; out ← rBest % rQ] :
            Code .standard 36)) u1 y 2 ∧
          y.regs XFastReg.found = 1 ∧ y.regs XFastReg.out = best % q ∧
          y.regs XFastReg.base = addr ∧ y.regs XFastReg.key = kval ∧ y.mem = u.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [h1best, h1q, hf1, hfbm]
        wram_simp [h1b, h1k, h1m]
      rcases hb with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
      have hbr1 : ExecWithin w (open XFastReg in
            .branch (.eq t2 rOne) (ram[found ← #1; out ← rBest % rQ])
              (ram[found ← #1; out ← rBest / rQ; out ← out - rOne])) u1 y 3 :=
        hy.branch_pos (by change u1.regs XFastReg.t2 = u1.regs XFastReg.rOne; rw [h1t2, h11, hbit])
      have hbr2 : ExecWithin w (open XFastReg in
            .branch (.eq rLo rL) (ram[found ← #1; out ← rBest % rQ])
              (.seq (ram[t1 ← rLo + rOne; t1 ← rL - t1; t2 ← key >>> t1; t1 ← #2; t2 ← t2 % t1])
                (.branch (.eq t2 rOne) (ram[found ← #1; out ← rBest % rQ])
                  (ram[found ← #1; out ← rBest / rQ; out ← out - rOne])))) u y 10 :=
        (hu1.seq hbr1).branch_neg
          (by change u.regs XFastReg.rLo ≠ u.regs XFastReg.rL; rw [hrLo, hrL]; exact hloL)
      exact ⟨y, hbr2.mono (by decide), hyf, by simp [hloL, hbit, hyo], hyb, hyk, hym⟩
    · have hmin1 : 1 ≤ best / q := h4 hlo_lt hbit
      have hfbd1 : Fits w (best / q - 1) := hfit _ (by have := Nat.div_le_self best q; omega)
      have hb : ∃ y, ExecWithin w (open XFastReg in
            (ram[found ← #1; out ← rBest / rQ; out ← out - rOne] : Code .standard 36)) u1 y 3 ∧
          y.regs XFastReg.found = 1 ∧ y.regs XFastReg.out = best / q - 1 ∧
          y.regs XFastReg.base = addr ∧ y.regs XFastReg.key = kval ∧ y.mem = u.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [h1best, h1q, h11, hf1, hfbd, hfbd1]
        wram_simp [h1b, h1k, h1m]
      rcases hb with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
      have hbr1 : ExecWithin w (open XFastReg in
            .branch (.eq t2 rOne) (ram[found ← #1; out ← rBest % rQ])
              (ram[found ← #1; out ← rBest / rQ; out ← out - rOne])) u1 y 5 :=
        hy.branch_neg
          (by change u1.regs XFastReg.t2 ≠ u1.regs XFastReg.rOne; rw [h1t2, h11]; exact hbit)
      have hbr2 : ExecWithin w (open XFastReg in
            .branch (.eq rLo rL) (ram[found ← #1; out ← rBest % rQ])
              (.seq (ram[t1 ← rLo + rOne; t1 ← rL - t1; t2 ← key >>> t1; t1 ← #2; t2 ← t2 % t1])
                (.branch (.eq t2 rOne) (ram[found ← #1; out ← rBest % rQ])
                  (ram[found ← #1; out ← rBest / rQ; out ← out - rOne])))) u y 12 :=
        (hu1.seq hbr1).branch_neg
          (by change u.regs XFastReg.rLo ≠ u.regs XFastReg.rL; rw [hrLo, hrL]; exact hloL)
      exact ⟨y, hbr2.mono (by decide), hyf, by simp [hloL, hbit, hyo], hyb, hyk, hym⟩

private lemma xfast_loop_exec {w addr key L bound : ℕ} {K : List ℕ} {mem0 : ℕ → ℕ}
    (hbound : bound < 2 ^ w) (hU_le : (L + 1) * 2 ^ L ≤ bound) (h2L_le : 2 * L + 4 ≤ bound)
    (hkey_lt : key < 2 ^ L)
    (hcallFKS : ∀ (u : Data 36) (hk : ℕ), hk < (L + 1) * 2 ^ L →
      u.mem = mem0 → u.regs XFastReg.fBase = addr + 4 → u.regs XFastReg.fKey = hk →
      ∃ z, ExecWithin w (fksLookupCode.rename XFastReg.fksMap) u z 150 ∧
        (hk ∈ xfastNodes L K →
          z.regs XFastReg.fFound = 1 ∧ z.regs XFastReg.fOut = xfastVal L K hk) ∧
        (hk ∉ xfastNodes L K → z.regs XFastReg.fFound = 0 ∧ z.regs XFastReg.fOut = 0) ∧
        (∀ r : Fin 36, r.val < 16 → z.regs r = u.regs r) ∧ z.mem = mem0) :
    ∀ (s : ℕ) (lo hi : ℕ) (u : Data 36),
      lo < hi → hi ≤ L + 1 → hi - lo ≤ 2 ^ s →
      lo * 2 ^ L + key / 2 ^ (L - lo) ∈ xfastNodes L K →
      (hi ≤ L → hi * 2 ^ L + key / 2 ^ (L - hi) ∉ xfastNodes L K) →
      u.mem = mem0 → u.regs XFastReg.base = addr → u.regs XFastReg.key = key →
      u.regs XFastReg.rL = L → u.regs XFastReg.rTwoL = 2 ^ L → u.regs XFastReg.rQ = K.length →
      u.regs XFastReg.rOne = 1 → u.regs XFastReg.rFKS = addr + 4 →
      u.regs XFastReg.rLo = lo → u.regs XFastReg.rHi = hi →
      u.regs XFastReg.rBest = xfastVal L K (lo * 2 ^ L + key / 2 ^ (L - lo)) →
      u.regs XFastReg.rLo1 = lo + 1 →
      ∃ z, ExecWithin w (.loop (.lt XFastReg.rLo1 XFastReg.rHi) xfastLoopBody)
          u z (170 * s + 2) ∧
        ∃ ℓ ≤ L,
          ℓ * 2 ^ L + key / 2 ^ (L - ℓ) ∈ xfastNodes L K ∧
          (ℓ < L → (ℓ + 1) * 2 ^ L + key / 2 ^ (L - (ℓ + 1)) ∉ xfastNodes L K) ∧
          z.regs XFastReg.rLo = ℓ ∧
          z.regs XFastReg.rBest = xfastVal L K (ℓ * 2 ^ L + key / 2 ^ (L - ℓ)) ∧
          z.regs XFastReg.base = addr ∧ z.regs XFastReg.key = key ∧
          z.regs XFastReg.rL = L ∧ z.regs XFastReg.rQ = K.length ∧
          z.regs XFastReg.rOne = 1 ∧ z.mem = mem0 := by
  intro s
  induction s with
  | zero =>
    intro lo hi u hlh hhi hd hin hout hmem hub huk huL _ huQ hu1 _ hulo huhi hubest hulo1
    have hhi_eq : hi = lo + 1 := by simp at hd; omega
    have hexit : ExecWithin w (.loop (.lt XFastReg.rLo1 XFastReg.rHi) xfastLoopBody) u u 2 :=
      ExecWithin.loop_exit (cond := .lt XFastReg.rLo1 XFastReg.rHi) (body := xfastLoopBody)
        (by change ¬ u.regs XFastReg.rLo1 < u.regs XFastReg.rHi; rw [hulo1, huhi]; omega)
    exact ⟨u, hexit, lo, by omega, hin, fun hlt ↦ by rw [← hhi_eq]; exact hout (by omega),
      hulo, hubest, hub, huk, huL, huQ, hu1, hmem⟩
  | succ s ih =>
    intro lo hi u hlh hhi hd hin hout hmem hub huk huL hu2L huQ hu1 huF hulo huhi hubest hulo1
    by_cases hdone : hi = lo + 1
    · have hexit : ExecWithin w (.loop (.lt XFastReg.rLo1 XFastReg.rHi) xfastLoopBody) u u 2 :=
        ExecWithin.loop_exit (cond := .lt XFastReg.rLo1 XFastReg.rHi) (body := xfastLoopBody)
          (by change ¬ u.regs XFastReg.rLo1 < u.regs XFastReg.rHi; rw [hulo1, huhi]; omega)
      exact ⟨u, hexit.mono (by omega), lo, by omega, hin,
        fun hlt ↦ by rw [← hdone]; exact hout (by omega),
        hulo, hubest, hub, huk, huL, huQ, hu1, hmem⟩
    · have hlo1_lt : lo + 1 < hi := by omega
      set mid := (lo + hi) / 2 with hmid_eq
      have hlo_mid : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hmid_le_L : mid ≤ L := by omega
      have hkey_mid_lt : mid * 2 ^ L + key / 2 ^ (L - mid) < (L + 1) * 2 ^ L := by
        have h1 : key / 2 ^ (L - mid) < 2 ^ L := lt_of_le_of_lt (Nat.div_le_self _ _) hkey_lt
        have h2 : (mid + 1) * 2 ^ L ≤ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
        have h3 : (mid + 1) * 2 ^ L = mid * 2 ^ L + 2 ^ L := by ring
        omega
      have hmid_le_b : (lo + hi) / 2 * 2 ^ L + key / 2 ^ (L - (lo + hi) / 2) ≤ bound := by
        rw [← hmid_eq]; exact le_trans hkey_mid_lt.le hU_le
      unfold xfastLoopBody
      rcases xfast_midPrep hbound (by omega) (by omega) (by rw [← hmid_eq]; exact hmid_le_L)
          hmid_le_b huk huL hu2L hulo huhi huF with ⟨u1, hu1_ex, h1mid, h1fb, h1fk, h1keep, h1mem⟩
      rw [← hmid_eq] at h1mid h1fk
      rw [hmem] at h1mem
      rcases hcallFKS u1 (mid * 2 ^ L + key / 2 ^ (L - mid)) hkey_mid_lt h1mem h1fb h1fk with
        ⟨u2, hu2_ex, h2in, h2out, h2keep, h2mem⟩
      have h2r : ∀ r : Fin 36, r.val < 16 → r ≠ XFastReg.rMid → r ≠ XFastReg.t1 →
          r ≠ XFastReg.t2 → u2.regs r = u.regs r := fun r hr h1 h2 h3 ↦
        (h2keep r hr).trans (h1keep r hr h1 h2 h3)
      have h2mid : u2.regs XFastReg.rMid = mid := (h2keep _ (by decide)).trans h1mid
      by_cases hmem_mid : mid * 2 ^ L + key / 2 ^ (L - mid) ∈ xfastNodes L K
      · obtain ⟨h2f, h2o⟩ := h2in hmem_mid
        rcases xfast_iterUpdate hbound (by omega) (by omega)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hub)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huk)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huL)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hu2L)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huQ)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hulo)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huhi)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hubest)
            h2mid
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hu1)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huF)
            h2f h2o with
          ⟨u3, hu3_ex, h3b, h3k, h3L, h32L, h3Q, h31, h3F, h3lo, h3hi, h3best, h3lo1, h3m⟩
        simp only [↓reduceIte] at h3lo h3hi h3best h3lo1
        rw [h2mem] at h3m
        have hd_next : hi - mid ≤ 2 ^ s := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
          omega
        rcases ih mid hi u3 hmid_hi hhi hd_next hmem_mid hout h3m h3b h3k h3L h32L h3Q h31 h3F
            h3lo h3hi h3best h3lo1 with ⟨z, hz, ℓ, hℓL, hℓin, hℓout, hzlo, hzbest, hzb, hzk, hzL,
            hzQ, hz1, hzm⟩
        have hbody : ExecWithin w xfastLoopBody u u3 (8 + (150 + 5)) :=
          hu1_ex.seq (hu2_ex.seq hu3_ex)
        have hiter := ExecWithin.loop_iter
          (cond := .lt XFastReg.rLo1 XFastReg.rHi)
          (by change u.regs XFastReg.rLo1 < u.regs XFastReg.rHi; rw [hulo1, huhi]; exact hlo1_lt)
          hbody hz
        exact ⟨z, hiter.mono (by omega), ℓ, hℓL, hℓin, hℓout, hzlo, hzbest, hzb, hzk, hzL,
          hzQ, hz1, hzm⟩
      · obtain ⟨h2f, h2o⟩ := h2out hmem_mid
        rcases xfast_iterUpdate hbound (by omega) (by omega)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hub)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huk)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huL)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hu2L)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huQ)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hulo)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huhi)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hubest)
            h2mid
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans hu1)
            ((h2r _ (by decide) (by decide) (by decide) (by decide)).trans huF)
            h2f h2o with
          ⟨u3, hu3_ex, h3b, h3k, h3L, h32L, h3Q, h31, h3F, h3lo, h3hi, h3best, h3lo1, h3m⟩
        simp only [Nat.zero_ne_one, ↓reduceIte] at h3lo h3hi h3best h3lo1
        rw [h2mem] at h3m
        have hd_next : mid - lo ≤ 2 ^ s := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
          omega
        rcases ih lo mid u3 hlo_mid (by omega) hd_next hin (fun _ ↦ hmem_mid) h3m h3b h3k h3L
            h32L h3Q h31 h3F h3lo h3hi h3best h3lo1 with ⟨z, hz, ℓ, hℓL, hℓin, hℓout, hzlo,
            hzbest, hzb, hzk, hzL, hzQ, hz1, hzm⟩
        have hbody : ExecWithin w xfastLoopBody u u3 (8 + (150 + 5)) :=
          hu1_ex.seq (hu2_ex.seq hu3_ex)
        have hiter := ExecWithin.loop_iter
          (cond := .lt XFastReg.rLo1 XFastReg.rHi)
          (by change u.regs XFastReg.rLo1 < u.regs XFastReg.rHi; rw [hulo1, huhi]; exact hlo1_lt)
          hbody hz
        exact ⟨z, hiter.mono (by omega), ℓ, hℓL, hℓin, hℓout, hzlo, hzbest, hzb, hzk, hzL,
          hzQ, hz1, hzm⟩

/-- `xfastPredCode` finds the exact predecessor index in a strictly increasing list `K` of keys
`< 2 ^ L` in at most `220 + 180 * (Nat.log 2 L + 2)` Word-RAM instructions (`O(log L)` time). -/
theorem xfastPredCode_exec {w addr key L : ℕ} {K : List ℕ} (hK_ne : 1 ≤ K.length)
    (hK_sort : K.Pairwise (· < ·)) (hK_lt : ∀ k ∈ K, k < 2 ^ L) {x : Data 36}
    (hw : 4 ≤ w)
    (hfit : Fits w (max
      (addr + 10 + (buildFKS ((L + 1) * 2 ^ L) (K.length * K.length + 1)
        (xfastNodes L K) (xfastNodes_lt hK_lt) (xfastVal L K)).bits.length + 16)
      (max (fksPrime ((L + 1) * 2 ^ L) * ((L + 1) * 2 ^ L) + (L + 1) * 2 ^ L + 1)
        (K.length * K.length + 2 * L + 4))))
    (hwDir_lt : (buildFKS ((L + 1) * 2 ^ L) (K.length * K.length + 1)
      (xfastNodes L K) (xfastNodes_lt hK_lt) (xfastVal L K)).wDir < w)
    (hwSlot_lt : (buildFKS ((L + 1) * 2 ^ L) (K.length * K.length + 1)
      (xfastNodes L K) (xfastNodes_lt hK_lt) (xfastVal L K)).wSlot < w)
    (hkey_lt : key < 2 ^ L)
    (hlayout : XFastAt addr w L hK_lt x.mem)
    (hbase : x.regs XFastReg.base = addr)
    (hkey : x.regs XFastReg.key = key) :
    ∃ y, ExecWithin w xfastPredCode x y (220 + 180 * (Nat.log 2 L + 2)) ∧
      (key < K.getD 0 0 → y.regs XFastReg.found = 0 ∧ y.regs XFastReg.out = 0) ∧
      (K.getD 0 0 ≤ key →
        y.regs XFastReg.found = 1 ∧
        y.regs XFastReg.out < K.length ∧
        K.getD (y.regs XFastReg.out) 0 ≤ key ∧
        ∀ j < K.length, y.regs XFastReg.out < j → key < K.getD j 0) ∧
      y.regs XFastReg.base = addr ∧ y.regs XFastReg.key = key ∧ y.mem = x.mem := by
  classical
  set U := (L + 1) * 2 ^ L
  set V := K.length * K.length + 1
  set bound := max
    (addr + 10 + (buildFKS U V (xfastNodes L K) (xfastNodes_lt hK_lt) (xfastVal L K)).bits.length +
      16)
    (max (fksPrime U * U + U + 1) (K.length * K.length + 2 * L + 4))
  have hbound : bound < 2 ^ w := hfit
  have hfitFKS : Fits w (max (addr + 4 + 6 +
      (buildFKS U V (xfastNodes L K) (xfastNodes_lt hK_lt) (xfastVal L K)).bits.length + 16)
      (fksPrime U * U + U + 1)) := by
    change _ < 2 ^ w; omega
  obtain ⟨hm0, hm1, hm2, hm3, hFKS⟩ := hlayout
  have hval_lt : ∀ z ∈ xfastNodes L K, xfastVal L K z < V := fun z _ ↦ xfastVal_lt L K z
  -- Helper: single FKS probe at `addr + 4`.
  have hcallFKS : ∀ (u : Data 36) (hk : ℕ), hk < U →
      u.mem = x.mem → u.regs XFastReg.fBase = addr + 4 → u.regs XFastReg.fKey = hk →
      ∃ z, ExecWithin w (fksLookupCode.rename XFastReg.fksMap) u z 150 ∧
        (hk ∈ xfastNodes L K →
          z.regs XFastReg.fFound = 1 ∧ z.regs XFastReg.fOut = xfastVal L K hk) ∧
        (hk ∉ xfastNodes L K → z.regs XFastReg.fFound = 0 ∧ z.regs XFastReg.fOut = 0) ∧
        (∀ r : Fin 36, r.val < 16 → z.regs r = u.regs r) ∧ z.mem = x.mem := by
    intro u hk hhk hmem hfb hfk
    have hFKS_u : FKSAt (U := U) V (addr + 4) w (xfastNodes_lt hK_lt) (xfastVal L K) u.mem := by
      rw [hmem]; exact hFKS
    rcases fksLookupCode_exec (U := U) (V := V) (w := w) (addr := addr + 4) (key := hk)
        (x := u.comap XFastReg.fksMap)
        (xfastNodes_lt hK_lt) hval_lt hw hfitFKS hwDir_lt hwSlot_lt hhk
        hFKS_u hfb hfk with ⟨w1, hw1, hwin, hwout, _, _, hwm⟩
    refine ⟨w1.extend XFastReg.fksMap u, hw1.rename XFastReg.fksMap_injective, ?_, ?_,
      fun r hr ↦ xfast_keep_lt16 w1 u r hr, hwm.trans hmem⟩
    · intro hin; obtain ⟨hf, ho⟩ := hwin hin
      exact ⟨by
          dsimp [Data.extend, XFastReg.fFound]
          rw [XFastReg.fksMap_injective.extend_apply, hf],
        by
          dsimp [Data.extend, XFastReg.fOut]
          rw [XFastReg.fksMap_injective.extend_apply, ho]⟩
    · intro hout; obtain ⟨hf, ho⟩ := hwout hout
      exact ⟨by
          dsimp [Data.extend, XFastReg.fFound]
          rw [XFastReg.fksMap_injective.extend_apply, hf],
        by
          dsimp [Data.extend, XFastReg.fOut]
          rw [XFastReg.fksMap_injective.extend_apply, ho]⟩
  unfold xfastPredCode
  rcases xfast_checkMin hbound (by omega) hbase hkey (by simpa using hm0) hm1 hm2 hm3 with
    ⟨x1, hx1, h1b, h1k, h1L, h12L, h1Q, h1t2, h11, h1F, h1m⟩
  by_cases hlt0 : key < K.getD 0 0
  · rcases xfast_retZero hbound h1b h1k with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
    exact ⟨y, (hx1.seq (hy.branch_pos (cond := .lt XFastReg.key XFastReg.t2)
        (by change x1.regs XFastReg.key < x1.regs XFastReg.t2; rw [h1k, h1t2]; exact hlt0))).mono
        (by omega),
      fun _ ↦ ⟨hyf, hyo⟩, fun hge ↦ by omega, hyb, hyk, hym.trans h1m⟩
  · have hge0 : K.getD 0 0 ≤ key := by omega
    rcases xfast_rootPrep hbound h1F with ⟨x2, hx2, h2fb, h2fk, h2k, h2m⟩
    rw [h1m] at h2m
    have h0_lt_U : 0 < U := Nat.mul_pos (by omega) (Nat.two_pow_pos L)
    rcases hcallFKS x2 0 h0_lt_U h2m h2fb h2fk with ⟨x3, hx3, h3in, _, h3k, h3m⟩
    have h0_mem : 0 ∈ xfastNodes L K := xfast_root_mem hK_ne hK_lt
    have h3out : x3.regs XFastReg.fOut = xfastVal L K 0 := (h3in h0_mem).2
    rcases xfast_rootPost hbound (by omega)
        ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h1b))
        ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h1k))
        ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h1L))
        ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h12L))
        ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h1Q))
        ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h11))
        ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h1F)) h3out with
      ⟨x4, hx4, h4b, h4k, h4L, h42L, h4Q, h41, h4F, h4lo, h4hi, h4best, h4lo1, h4m⟩
    rw [h3m] at h4m
    have hL1_pow : L + 1 - 0 ≤ 2 ^ (Nat.log 2 L + 2) := by
      have h1 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
      have h2 : 2 ^ (Nat.log 2 L + 2) = 2 * 2 ^ (Nat.log 2 L + 1) := by rw [pow_succ]; ring
      have h3 : 1 ≤ 2 ^ (Nat.log 2 L + 1) := Nat.one_le_two_pow
      omega
    have h0_eq : 0 * 2 ^ L + key / 2 ^ (L - 0) = 0 := by
      rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.div_eq_of_lt hkey_lt]
    rcases xfast_loop_exec hbound (by omega) (by omega) hkey_lt hcallFKS
        (Nat.log 2 L + 2) 0 (L + 1) x4 (by omega) le_rfl hL1_pow
        (by rwa [h0_eq]) (fun h ↦ by omega) h4m h4b h4k h4L h42L h4Q h41 h4F h4lo h4hi
        (by rwa [h0_eq]) h4lo1 with
      ⟨x5, hx5, ℓ, hℓL, hℓin, hℓout, h5lo, h5best, h5b, h5k, h5L, h5Q, h51, h5m⟩
    have hmath := xfast_pred_math hK_ne hK_sort hK_lt hge0 hkey_lt hℓL hℓin hℓout
    have hbest_le : xfastVal L K (ℓ * 2 ^ L + key / 2 ^ (L - ℓ)) ≤ bound := by
      have := xfastVal_lt L K (ℓ * 2 ^ L + key / 2 ^ (L - ℓ)); omega
    have hkey_le : key ≤ bound := by
      have hU_ge : 2 ^ L ≤ U := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rcases xfast_finish hbound (by omega) hkey_le hbest_le hℓL hmath.1
        h5b h5k h5L h5Q h5lo h5best h51 with ⟨y, hy, hyf, hyo, hyb, hyk, hym⟩
    have hinit := hx2.seq (hx3.seq hx4)
    refine ⟨y, (hx1.seq ((hinit.seq (hx5.seq hy)).branch_neg (cond := .lt XFastReg.key XFastReg.t2)
        (by change ¬ x1.regs XFastReg.key < x1.regs XFastReg.t2; rw [h1k, h1t2]; omega))).mono
        (by omega),
      fun hlt ↦ by omega, fun _ ↦ ?_, hyb, hyk, hym.trans h5m⟩
    rw [hyf, hyo]
    exact ⟨rfl, hmath.2.1, hmath.2.2.1, hmath.2.2.2⟩

end Papers.arxiv_2311_02427
