module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshi Xu, Meng Li, Runsheng Wang, Ru
   Huang, "Falcon: Accelerating Homomorphically Encrypted Convolutions for Efficient Private
   Mobile Network Inference", arXiv:2308.13189, https://arxiv.org/abs/2308.13189. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13189.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Falcon: Shortest Common Superstring Formulation and Exact Optimality of Zero-Aware Packing

Formalization of Section 4.2 (`\label{problem:gp}`, `main.tex:660-845`) of
Tianshi Xu, Meng Li, Runsheng Wang, and Ru Huang, *"Falcon: Accelerating Homomorphically
Encrypted Convolutions for Efficient Private Mobile Network Inference"* (`arXiv:2308.13189`).

## Main definitions

* `Papers.arxiv_2308_13189.prefixZeros`, `Papers.arxiv_2308_13189.suffixZeros`,
  `Papers.arxiv_2308_13189.zeroOverlap`: leading/trailing zero-channel counts and directed
  overlap-graph edge weights for Ukkonen's greedy SCS algorithm (`main.tex:798-805`).
* `Papers.arxiv_2308_13189.falconChannelPacking`: explicit channel-level superstring of length
  `falconPackedSlots C C = C + 1 + (C / 2 - 1) * (C + 2)` realizing Falcon's zero-aware greedy
  packing (`main.tex:818-844`).

## Main results

* `Papers.arxiv_2308_13189.zeroOverlap_paddedFilter`: the directed overlap weight from
  `paddedFilter C i` to `paddedFilter C j` equals `min i (C - 1 - j)` (`main.tex:799-802`).
* `Papers.arxiv_2308_13189.symmetric_pair_maximizes_overlap`: at each greedy round on active
  channels `[t, C - 1 - t]`, the symmetric pair `(C - 1 - t, t)` maximizes pairwise zero-channel
  overlap (`main.tex:818-819`).
* `Papers.arxiv_2308_13189.falconOffset_no_collision`: channel-level non-collision law for
  `falconOffset C C`: `falconOffset C C c' + c = falconOffset C C k' + k'` forces `c' = k'` and
  `c = k'` for all `c, c', k' < C` (`main.tex:838-853`).
* `Papers.arxiv_2308_13189.falconChannelPacking_valid`: `falconChannelPacking C` is a valid
  solution to Problem 4.1 (`IsValidChannelPacking`) of length `falconPackedSlots C C`.
* `Papers.arxiv_2308_13189.falconChannelPacking_optimal`: **exact global optimality** for
  Problem 4.1: every valid common superstring `P` of
  `{paddedFilter C 0, ..., paddedFilter C (C - 1)}` for even `C ≥ 2` has length at least
  `falconPackedSlots C C = C + 1 + (C / 2 - 1) * (C + 2)`.
-/

public section

namespace Papers.arxiv_2308_13189

/-! ### 1. Directed Zero-Overlap Graph and Symmetric Greedy Pairing (`main.tex:798-820`) -/

/-- Number of consecutive leading zero channels (`none`) of a channel-packing pattern. -/
def prefixZeros {α : Type*} : List (Option α) → ℕ
  | [] => 0
  | none :: xs => prefixZeros xs + 1
  | some _ :: _ => 0

/-- Number of consecutive trailing zero channels (`none`) of a channel-packing pattern. -/
def suffixZeros {α : Type*} (l : List (Option α)) : ℕ :=
  prefixZeros l.reverse

/-- Directed overlap weight from channel pattern `u` to `v` in Ukkonen's greedy SCS graph
(`main.tex:799-802`): length of the longest suffix of zero channels of `u` that is also a prefix
of zero channels of `v`. -/
def zeroOverlap {α : Type*} (u v : List (Option α)) : ℕ :=
  min (suffixZeros u) (prefixZeros v)

private lemma prefixZeros_replicate_none_append_some {α : Type*} (k : ℕ) (a : α)
    (t : List (Option α)) :
    prefixZeros (List.replicate k (none : Option α) ++ some a :: t) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, prefixZeros]
    rw [ih]

/-- The zero-padded filter `paddedFilter C i = 0^(C-1-i) W_i 0^(i)` has `C - 1 - i` leading
zero channels (`main.tex:701-702`). -/
theorem prefixZeros_paddedFilter (C : ℕ) (i : Fin C) :
    prefixZeros (paddedFilter C i) = C - 1 - i.val := by
  rw [paddedFilter_eq_replicate_cons]
  exact prefixZeros_replicate_none_append_some (C - 1 - i.val) i (List.replicate i.val none)

/-- The zero-padded filter `paddedFilter C i = 0^(C-1-i) W_i 0^(i)` has `i` trailing zero
channels (`main.tex:701-702`). -/
theorem suffixZeros_paddedFilter (C : ℕ) (i : Fin C) :
    suffixZeros (paddedFilter C i) = i.val := by
  simp only [suffixZeros, paddedFilter_reverse]
  exact prefixZeros_replicate_none_append_some i.val i (List.replicate (C - 1 - i.val) none)

/-- Directed overlap weight from `paddedFilter C i` to `paddedFilter C j` equals
`min i (C - 1 - j)` (`main.tex:799-802`). -/
theorem zeroOverlap_paddedFilter (C : ℕ) (i j : Fin C) :
    zeroOverlap (paddedFilter C i) (paddedFilter C j) = min i.val (C - 1 - j.val) := by
  simp only [zeroOverlap, suffixZeros_paddedFilter, prefixZeros_paddedFilter]

/-- Symmetric greedy-merge optimality (`main.tex:818-819`): among all remaining filters with
indices `i, j ∈ [t, C - 1 - t]`, the overlap weight `zeroOverlap (paddedFilter C i)
(paddedFilter C j)` is bounded above by `C - 1 - t` and is attained by the symmetric pair
`(C - 1 - t, t)`. -/
theorem symmetric_pair_maximizes_overlap (C t : ℕ)
    (i j : Fin C) (hi : t ≤ i.val ∧ i.val ≤ C - 1 - t) (hj : t ≤ j.val ∧ j.val ≤ C - 1 - t) :
    zeroOverlap (paddedFilter C i) (paddedFilter C j) ≤
      zeroOverlap (paddedFilter C ⟨C - 1 - t, by omega⟩) (paddedFilter C ⟨t, by omega⟩) := by
  simp only [zeroOverlap_paddedFilter]
  omega

/-- The overlap of the symmetric pair `(C - 1 - t, t)` is exactly `C - 1 - t`. -/
theorem zeroOverlap_symmetric_pair (C t : ℕ) (ht : t < C / 2) :
    zeroOverlap (paddedFilter C ⟨C - 1 - t, by omega⟩) (paddedFilter C ⟨t, by omega⟩) =
      C - 1 - t := by
  simp only [zeroOverlap_paddedFilter]
  omega

/-! ### 2. Channel-Level Non-Collision and Structure of `falconOffset` (`main.tex:838-853`) -/

private lemma falconPackedSlots_add_self (m : ℕ) (hm : 1 ≤ m) :
    falconPackedSlots (m + m) (m + m) = m * (m + m + 2) - 1 := by
  cases m with
  | zero => omega
  | succ k =>
    rw [falconPackedSlots_even, Nat.add_sub_cancel]
    have hlin : (k + 1 + (k + 1)) + 1 + k * (k + 1 + (k + 1) + 2) + 1 =
        (k + 1) * (k + 1 + (k + 1) + 2) := by ring
    omega

/-- Upper bound on `falconOffset C C c' + c'` for `c' < C` (`Even C`, `C ≥ 2`). -/
theorem falconOffset_add_self_lt_slots {C : ℕ} (hEven : Even C) (hC : 2 ≤ C)
    (c' : Fin C) : falconOffset C C c'.val + c'.val < falconPackedSlots C C := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  rw [falconPackedSlots_even]
  by_cases hge : m ≤ c'.val
  · rw [falconOffset_of_ge (by omega)]
    have hstep : m + m - 1 - c'.val ≤ m - 1 := by omega
    have hmul : (m + m + 2) * (m + m - 1 - c'.val) ≤ (m + m + 2) * (m - 1) :=
      Nat.mul_le_mul_left _ hstep
    have hcomm : (m - 1) * (m + m + 2) = (m + m + 2) * (m - 1) := Nat.mul_comm _ _
    omega
  · rw [falconOffset_of_lt (by omega)]
    have hc : c'.val ≤ m - 1 := by omega
    have hmul : c'.val * (m + m + 2) ≤ (m - 1) * (m + m + 2) := Nat.mul_le_mul_right _ hc
    have hlin : c'.val * (m + m + 1) + c'.val = c'.val * (m + m + 2) := by ring
    omega

/-- Upper bound `falconOffset C C c' < falconPackedSlots C C`. -/
theorem falconOffset_lt_slots {C : ℕ} (hEven : Even C) (hC : 2 ≤ C) (c' : Fin C) :
    falconOffset C C c'.val < falconPackedSlots C C :=
  lt_of_le_of_lt (Nat.le_add_right _ _) (falconOffset_add_self_lt_slots hEven hC c')

/-- Leading-zero clearance: `C - 1 - c' ≤ falconOffset C C c'` for all `c' < C` (`Even C`,
`C ≥ 2`). -/
theorem sub_le_falconOffset {C : ℕ} (hEven : Even C) (hC : 2 ≤ C) (c' : Fin C) :
    C - 1 - c'.val ≤ falconOffset C C c'.val := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  by_cases hge : m ≤ c'.val
  · rw [falconOffset_of_ge (by omega)]
    have h1 : 1 * (m + m - 1 - c'.val) ≤ (m + m + 2) * (m + m - 1 - c'.val) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [falconOffset_of_lt (by omega)]
    omega

/-- Fundamental channel-level non-collision theorem for `falconOffset C C` (`main.tex:838-853`):
for even `C ≥ 2` and any `c, c', k' : Fin C`, if
`falconOffset C C c' + c = falconOffset C C k' + k'`, then `c' = k'` and `c = k'`. -/
theorem falconOffset_no_collision {C : ℕ} (hEven : Even C) (hC : 2 ≤ C)
    (c c' k' : Fin C)
    (heq : falconOffset C C c'.val + c.val = falconOffset C C k'.val + k'.val) :
    c' = k' ∧ c = k' := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  have hdecomp : ∀ x : Fin (m + m),
      falconOffset (m + m) (m + m) x.val =
        if m ≤ x.val then (m + m + 2) * (m + m - 1 - x.val)
        else (m + m + 2) * x.val + (m + m - x.val) := by
    intro x
    by_cases hx : m ≤ x.val
    · rw [falconOffset_of_ge (by omega)]
      simp only [hx, ↓reduceIte]
    · rw [falconOffset_of_lt (by omega)]
      simp only [hx, ↓reduceIte]
      have hlin : (m + m + 2) * x.val + (m + m - x.val) =
          (m + m) + x.val * (m + m + 1) := by
        have hxlt : x.val ≤ m + m := by omega
        zify [hxlt]
        ring
      omega
  have hc' := hdecomp c'
  have hk' := hdecomp k'
  -- Step 1: Establish equality of pair indices t(c') = t(k') via division by (2m + 2).
  have hpair : pairIndex (m + m) c'.val = pairIndex (m + m) k'.val := by
    by_cases h1 : m ≤ c'.val <;> by_cases h2 : m ≤ k'.val
    · simp only [h1, ↓reduceIte] at hc'
      simp only [h2, ↓reduceIte] at hk'
      rw [pairIndex_of_ge (by omega), pairIndex_of_ge (by omega)]
      set t1 := m + m - 1 - c'.val
      set t2 := m + m - 1 - k'.val
      have heq' : (m + m + 2) * t1 + c.val = (m + m + 2) * t2 + k'.val := by omega
      have hdiv1 : ((m + m + 2) * t1 + c.val) / (m + m + 2) = t1 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv2 : ((m + m + 2) * t2 + k'.val) / (m + m + 2) = t2 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [← hdiv1, ← hdiv2, heq']
    · simp only [h1, ↓reduceIte] at hc'
      simp only [h2, ↓reduceIte] at hk'
      rw [pairIndex_of_ge (by omega), pairIndex_of_lt (by omega)]
      set t1 := m + m - 1 - c'.val
      set t2 := k'.val
      have heq' : (m + m + 2) * t1 + c.val = (m + m + 2) * t2 + (m + m) := by omega
      have hdiv1 : ((m + m + 2) * t1 + c.val) / (m + m + 2) = t1 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv2 : ((m + m + 2) * t2 + (m + m)) / (m + m + 2) = t2 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [← hdiv1, ← hdiv2, heq']
    · simp only [h1, ↓reduceIte] at hc'
      simp only [h2, ↓reduceIte] at hk'
      rw [pairIndex_of_lt (by omega), pairIndex_of_ge (by omega)]
      set t1 := c'.val
      set t2 := m + m - 1 - k'.val
      have heq' : (m + m + 2) * t1 + (m + m - t1 + c.val) = (m + m + 2) * t2 + k'.val := by
        omega
      by_cases hwrap : m + m - t1 + c.val < m + m + 2
      · have hdiv1 : ((m + m + 2) * t1 + (m + m - t1 + c.val)) / (m + m + 2) = t1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hwrap, Nat.add_zero]
        have hdiv2 : ((m + m + 2) * t2 + k'.val) / (m + m + 2) = t2 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have ht : t1 = t2 := by rw [← hdiv1, ← hdiv2, heq']
        omega
      · have hrew : (m + m + 2) * t1 + (m + m - t1 + c.val) =
            (m + m + 2) * (t1 + 1) + (m + m - t1 + c.val - (m + m + 2)) := by
          have : (m + m + 2) * (t1 + 1) = (m + m + 2) * t1 + (m + m + 2) := by ring
          omega
        have hdiv1 : ((m + m + 2) * (t1 + 1) + (m + m - t1 + c.val - (m + m + 2))) /
            (m + m + 2) = t1 + 1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hdiv2 : ((m + m + 2) * t2 + k'.val) / (m + m + 2) = t2 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have ht : t1 + 1 = t2 := by rw [← hdiv1, ← hdiv2, ← hrew, heq']
        have hmul : (m + m + 2) * (t1 + 1) = (m + m + 2) * t2 := by rw [ht]
        omega
    · simp only [h1, ↓reduceIte] at hc'
      simp only [h2, ↓reduceIte] at hk'
      rw [pairIndex_of_lt (by omega), pairIndex_of_lt (by omega)]
      set t1 := c'.val
      set t2 := k'.val
      have heq' : (m + m + 2) * t1 + (m + m - t1 + c.val) = (m + m + 2) * t2 + (m + m) := by
        omega
      by_cases hwrap : m + m - t1 + c.val < m + m + 2
      · have hdiv1 : ((m + m + 2) * t1 + (m + m - t1 + c.val)) / (m + m + 2) = t1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hwrap, Nat.add_zero]
        have hdiv2 : ((m + m + 2) * t2 + (m + m)) / (m + m + 2) = t2 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [← hdiv1, ← hdiv2, heq']
      · have hrew : (m + m + 2) * t1 + (m + m - t1 + c.val) =
            (m + m + 2) * (t1 + 1) + (m + m - t1 + c.val - (m + m + 2)) := by
          have : (m + m + 2) * (t1 + 1) = (m + m + 2) * t1 + (m + m + 2) := by ring
          omega
        have hdiv1 : ((m + m + 2) * (t1 + 1) + (m + m - t1 + c.val - (m + m + 2))) /
            (m + m + 2) = t1 + 1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hdiv2 : ((m + m + 2) * t2 + (m + m)) / (m + m + 2) = t2 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have ht : t1 + 1 = t2 := by rw [← hdiv1, ← hdiv2, ← hrew, heq']
        have hmul : (m + m + 2) * (t1 + 1) = (m + m + 2) * t2 := by rw [ht]
        omega
  -- Step 2: Same pair index forces the same half (upper vs lower) and exact equality.
  by_cases h1 : m ≤ c'.val <;> by_cases h2 : m ≤ k'.val
  · rw [pairIndex_of_ge (by omega), pairIndex_of_ge (by omega)] at hpair
    have hck : c' = k' := Fin.ext (by omega)
    subst hck
    exact ⟨rfl, Fin.ext (by omega)⟩
  · rw [pairIndex_of_ge (by omega), pairIndex_of_lt (by omega)] at hpair
    simp only [h1, ↓reduceIte] at hc'
    simp only [h2, ↓reduceIte] at hk'
    have : m + m - 1 - c'.val = k'.val := hpair
    rw [this] at hc'
    omega
  · rw [pairIndex_of_lt (by omega), pairIndex_of_ge (by omega)] at hpair
    simp only [h1, ↓reduceIte] at hc'
    simp only [h2, ↓reduceIte] at hk'
    have : m + m - 1 - k'.val = c'.val := hpair.symm
    rw [this] at hk'
    omega
  · rw [pairIndex_of_lt (by omega), pairIndex_of_lt (by omega)] at hpair
    have hck : c' = k' := Fin.ext hpair
    subst hck
    exact ⟨rfl, Fin.ext (by omega)⟩

/-- Injectivity of `falconOffset C C` on `Fin C` for even `C ≥ 2`. -/
theorem falconOffset_injective {C : ℕ} (hEven : Even C) (hC : 2 ≤ C) :
    Function.Injective (fun c' : Fin C ↦ falconOffset C C c'.val) := by
  intro a b hab
  dsimp only at hab
  have hzero : falconOffset C C a.val + b.val = falconOffset C C b.val + b.val := by
    rw [hab]
  exact (falconOffset_no_collision hEven hC b a b hzero).1

/-! ### 3. Explicit Construction and Validity of `falconChannelPacking` (`main.tex:818-844`) -/

private lemma div_lt_half_of_lt_slots {m p : ℕ} (hm : 1 ≤ m)
    (hp : p < falconPackedSlots (m + m) (m + m)) : p / (m + m + 2) < m := by
  rw [falconPackedSlots_add_self m hm] at hp
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

/-- Slot decoder for Falcon's zero-aware greedy channel packing of `C` channels (`Even C`,
`C ≥ 2`): places `W_{C-1-t}` at `(C + 2) * t` and `W_t` at `C + t * (C + 1)` (`main.tex:840-843`),
filling all intermediate slots with zero channels (`none`). -/
def falconSlot (C : ℕ) (hEven : Even C) (hC : 2 ≤ C) (p : Fin (falconPackedSlots C C)) :
    Option (Fin C) :=
  if p.val % (C + 2) = 0 then
    some ⟨C - 1 - p.val / (C + 2), by
      have hle : C - 1 - p.val / (C + 2) ≤ C - 1 := Nat.sub_le (C - 1) _
      omega⟩
  else if p.val % (C + 2) = C - p.val / (C + 2) then
    some ⟨p.val / (C + 2), by
      rcases hEven with ⟨m, rfl⟩
      have ht : p.val / (m + m + 2) < m := div_lt_half_of_lt_slots (by omega) p.isLt
      exact lt_of_lt_of_le ht (by omega)⟩
  else
    none

/-- Falcon's explicit zero-aware greedy channel packing of length `falconPackedSlots C C`
(`main.tex:696, 818-844`). -/
def falconChannelPacking (C : ℕ) (hEven : Even C) (hC : 2 ≤ C) : List (Option (Fin C)) :=
  List.ofFn (falconSlot C hEven hC)

/-- Length of Falcon's channel packing equals `falconPackedSlots C C = C + 1 + (C/2 - 1)(C + 2)`
(`main.tex:872`). -/
theorem falconChannelPacking_length (C : ℕ) (hEven : Even C) (hC : 2 ≤ C) :
    (falconChannelPacking C hEven hC).length = falconPackedSlots C C := by
  simp only [falconChannelPacking, List.length_ofFn]

private lemma falconSlot_eq_some_iff {C : ℕ} (hEven : Even C) (hC : 2 ≤ C)
    (p : Fin (falconPackedSlots C C)) (c' : Fin C) :
    falconSlot C hEven hC p = some c' ↔ p.val = falconOffset C C c'.val := by
  have hm_ex : ∃ m, C = m + m := hEven
  rcases hm_ex with ⟨m, hCm⟩
  have hm : 1 ≤ m := by omega
  have ht_lt : p.val / (C + 2) < m := by
    have hp'' : p.val < falconPackedSlots (m + m) (m + m) := by
      have := p.isLt; rwa [← hCm]
    have := div_lt_half_of_lt_slots hm hp''
    rwa [← hCm] at this
  have hdivmod : (C + 2) * (p.val / (C + 2)) + p.val % (C + 2) = p.val :=
    Nat.div_add_mod p.val (C + 2)
  rw [falconSlot]
  constructor
  · intro h
    by_cases h0 : p.val % (C + 2) = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at h
      have hc'ge : C / 2 ≤ c'.val := by omega
      rw [falconOffset_of_ge hc'ge]
      have ht_eq : C - 1 - c'.val = p.val / (C + 2) := by omega
      rw [ht_eq]
      omega
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : p.val % (C + 2) = C - p.val / (C + 2)
      · simp only [h1, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at h
        have hc'lt : c'.val < C / 2 := by omega
        rw [falconOffset_of_lt hc'lt]
        have hlin : (C + 2) * (p.val / (C + 2)) + (C - p.val / (C + 2)) =
            C + (p.val / (C + 2)) * (C + 1) := by
          have ht_le : p.val / (C + 2) ≤ C := by omega
          zify [ht_le]
          ring
        rw [← h]
        omega
      · simp only [h1, ↓reduceIte, reduceCtorEq] at h
  · intro hpeq
    by_cases hc'ge : C / 2 ≤ c'.val
    · rw [falconOffset_of_ge hc'ge] at hpeq
      have ht_eq : p.val / (C + 2) = C - 1 - c'.val := by
        rw [hpeq, Nat.mul_div_right _ (by omega)]
      have hr_eq : p.val % (C + 2) = 0 := by
        rw [hpeq, Nat.mul_mod_right]
      simp only [hr_eq, ↓reduceIte, Option.some.injEq, Fin.ext_iff]
      omega
    · rw [falconOffset_of_lt (by omega)] at hpeq
      have hlin : C + c'.val * (C + 1) = (C + 2) * c'.val + (C - c'.val) := by
        have hle : c'.val ≤ C := by omega
        zify [hle]
        ring
      have hpeq' : p.val = (C + 2) * c'.val + (C - c'.val) := by omega
      have hrem_lt : C - c'.val < C + 2 := by omega
      have ht_eq : p.val / (C + 2) = c'.val := by
        rw [hpeq', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      have hr_eq : p.val % (C + 2) = C - c'.val := by
        rw [hpeq', Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have h0 : p.val % (C + 2) ≠ 0 := by omega
      have h1 : p.val % (C + 2) = C - p.val / (C + 2) := by omega
      simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte, Option.some.injEq, Fin.ext_iff]
      exact ht_eq

/-- Exact characterization of non-zero entries in `falconChannelPacking`: slot `p` holds `some c'`
if and only if `p = falconOffset C C c'`. -/
theorem falconChannelPacking_getElem_eq_some_iff {C : ℕ} (hEven : Even C) (hC : 2 ≤ C)
    (p : ℕ) (hp : p < (falconChannelPacking C hEven hC).length) (c' : Fin C) :
    (falconChannelPacking C hEven hC)[p] = some c' ↔ p = falconOffset C C c'.val := by
  have hp' : p < falconPackedSlots C C := by
    rwa [falconChannelPacking_length] at hp
  have hget : (falconChannelPacking C hEven hC)[p] = falconSlot C hEven hC ⟨p, hp'⟩ := by
    simp [falconChannelPacking]
  rw [hget]
  exact falconSlot_eq_some_iff hEven hC ⟨p, hp'⟩ c'

/-- Falcon's zero-aware greedy channel packing satisfies Problem 4.1 (`IsValidChannelPacking`,
`main.tex:708-715`): every zero-padded filter `paddedFilter C i` appears as a contiguous substring
of `falconChannelPacking C`. -/
theorem falconChannelPacking_valid (C : ℕ) (hEven : Even C) (hC : 2 ≤ C) :
    IsValidChannelPacking C (falconChannelPacking C hEven hC) := by
  rw [isValidChannelPacking_iff]
  intro i
  set P := falconChannelPacking C hEven hC
  have hlen : P.length = falconPackedSlots C C := falconChannelPacking_length C hEven hC
  have hlow : C - 1 - i.val ≤ falconOffset C C i.val := sub_le_falconOffset hEven hC i
  have hhi : falconOffset C C i.val + i.val < P.length := by
    rw [hlen]
    exact falconOffset_add_self_lt_slots hEven hC i
  set start := falconOffset C C i.val - (C - 1 - i.val)
  have hstart_end : start + C ≤ P.length := by omega
  have hextract : (P.drop start).take C = paddedFilter C i := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_take, List.length_drop, paddedFilter_length]
      omega
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_drop]
      have hjC : j < C := by rwa [paddedFilter_length] at hj2
      have hjp : start + j < P.length := by omega
      have hpad_get : (paddedFilter C i)[j] = if j = C - 1 - i.val then some i else none :=
        paddedFilter_getElem C i j hj2
      rw [hpad_get]
      by_cases heqj : j = C - 1 - i.val
      · have hite : (if j = C - 1 - i.val then some i else none) = some i := by simp [heqj]
        rw [hite]
        rw [falconChannelPacking_getElem_eq_some_iff hEven hC (start + j) hjp i]
        omega
      · simp only [heqj, ↓reduceIte]
        cases hslot : P[start + j] with
        | none => rfl
        | some c' =>
          have hoff := (falconChannelPacking_getElem_eq_some_iff hEven hC (start + j) hjp c').mp
            hslot
          have hcoll : falconOffset C C c'.val + (⟨C - 1 - j, by omega⟩ : Fin C).val =
              falconOffset C C i.val + i.val := by
            simp only
            omega
          have ⟨_, hcj⟩ :=
            falconOffset_no_collision hEven hC ⟨C - 1 - j, by omega⟩ c' i hcoll
          have hval : C - 1 - j = i.val := congrArg Fin.val hcj
          omega
  rw [← hextract]
  exact ⟨P.take start, P.drop (start + C), by
    rw [List.append_assoc]
    have hdrop : (P.drop start).take C ++ P.drop (start + C) = P.drop start := by
      have h1 : P.drop (start + C) = (P.drop start).drop C := by
        rw [List.drop_drop]
      rw [h1, List.take_append_drop]
    rw [hdrop, List.take_append_drop]⟩

/-! ### 4. Exact Global Optimality of `falconChannelPacking` for Problem 4.1 (`main.tex:708-715`) -/

/-- For any Boolean sequence `B : Fin n → Bool` (`n ≥ 1`) that takes value `false` at least once,
the endpoints plus `true → true` transitions cannot exceed the total number of `true` entries:
`[B 0] + [B (last)] + #{t | B t ∧ B (t+1)} ≤ #{t | B t}`. -/
private lemma bool_seq_endpoint_trans_le {n : ℕ} (hn : 1 ≤ n) (B : Fin n → Bool)
    (hfalse : ∃ j : Fin n, B j = false) :
    (if B ⟨0, by omega⟩ = true then 1 else 0) +
      (if B ⟨n - 1, by omega⟩ = true then 1 else 0) +
      (Finset.univ.filter fun t : Fin (n - 1) ↦
        B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = true).card ≤
    (Finset.univ.filter fun t : Fin n ↦ B t = true).card := by
  have hpart :
      (Finset.univ.filter fun t : Fin n ↦ B t = true).card =
        (if B ⟨n - 1, by omega⟩ = true then 1 else 0) +
        (Finset.univ.filter fun t : Fin (n - 1) ↦
          B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = true).card +
        (Finset.univ.filter fun t : Fin (n - 1) ↦
          B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = false).card := by
    simp only [Finset.card_filter]
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ t : Fin m,
          (if B t.castSucc = true then 1 else 0) =
            (if B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = true then 1 else 0) +
            (if B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = false then 1 else 0) := by
        intro t
        have h1 : B t.castSucc = B ⟨t.val, by omega⟩ := rfl
        rw [h1]
        cases B ⟨t.val, by omega⟩ <;> cases B ⟨t.val + 1, by omega⟩ <;> rfl
      have hsum_eq :
          ∑ t : Fin m, (if B t.castSucc = true then 1 else 0) =
            (∑ t : Fin m,
              if B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = true then 1 else 0) +
            (∑ t : Fin m,
              if B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = false then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ hcast t
      rw [hsum_eq]
      have hlast : Fin.last m = ⟨m, by omega⟩ := rfl
      rw [hlast]
      ac_rfl
  have hexit :
      (if B ⟨0, by omega⟩ = true then 1 else 0) ≤
        (Finset.univ.filter fun t : Fin (n - 1) ↦
          B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = false).card := by
    by_cases h0 : B ⟨0, by omega⟩ = true
    · simp only [h0, ↓reduceIte]
      classical
      have hex : ∃ k : ℕ, ∃ hk : k < n, B ⟨k, hk⟩ = false := by
        rcases hfalse with ⟨j, hj⟩
        exact ⟨j.val, j.isLt, hj⟩
      let k0 := Nat.find hex
      have hk0_spec : ∃ hk : k0 < n, B ⟨k0, hk⟩ = false := Nat.find_spec hex
      rcases hk0_spec with ⟨hk0_lt, hk0_false⟩
      have hk0_pos : 0 < k0 := by
        by_contra hle
        have hk0_zero : k0 = 0 := by omega
        have hfin : (⟨k0, hk0_lt⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hk0_zero
        rw [hfin] at hk0_false
        exact absurd (h0.symm.trans hk0_false) (by decide)
      have hprev_not_false : ¬ (B ⟨k0 - 1, by omega⟩ = false) := by
        intro hf
        have hmin := Nat.find_min hex (show k0 - 1 < k0 by omega)
        exact hmin ⟨by omega, hf⟩
      have hprev_true : B ⟨k0 - 1, by omega⟩ = true := by
        cases hval : B ⟨k0 - 1, by omega⟩
        · exact absurd hval hprev_not_false
        · rfl
      have hmem : (⟨k0 - 1, by omega⟩ : Fin (n - 1)) ∈
          Finset.univ.filter fun t : Fin (n - 1) ↦
            B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = false := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hprev_true, ?_⟩
        have heq : (⟨k0 - 1 + 1, by omega⟩ : Fin n) = ⟨k0, hk0_lt⟩ := by
          ext; dsimp only; omega
        rw [heq]
        exact hk0_false
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    · simp only [h0]
      exact Nat.zero_le _
  omega

/-- Indicator layer-cake sum for `min a b` on bounded naturals: for `a < C`,
`min a b = ∑ k ∈ Finset.Ico 1 C, if k ≤ a ∧ k ≤ b then 1 else 0`. -/
private lemma min_eq_sum_Ico {C a b : ℕ} (ha : a < C) :
    min a b = ∑ k ∈ Finset.Ico 1 C, if k ≤ a ∧ k ≤ b then 1 else 0 := by
  have hfilter :
      (Finset.Ico 1 C).filter (fun k ↦ k ≤ a ∧ k ≤ b) = Finset.Ico 1 (min a b + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [← Finset.card_filter, hfilter, Nat.card_Ico]
  omega

/-- Helper splitting `∑ t : Fin n, f t` into `Fin (n - 1)` plus the last entry `n - 1`. -/
private lemma sum_fin_eq_init_add_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) :
    ∑ t : Fin n, f t =
      (∑ t : Fin (n - 1), f ⟨t.val, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_castSucc]
  congr 1

/-- Helper splitting `∑ t : Fin n, f t` into the first entry `0` plus `Fin (n - 1)` shifted. -/
private lemma sum_fin_eq_first_add_tail {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) :
    ∑ t : Fin n, f t =
      f ⟨0, by omega⟩ + ∑ t : Fin (n - 1), f ⟨t.val + 1, by omega⟩ := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_succ]
  rfl

/-- Core permutation overlap upper bound: for every even `C = 2m ≥ 2` and every permutation
`σ : Equiv.Perm (Fin C)`, the total adjacent overlap
`∑ t : Fin (C - 1), min (σ t) (C - 1 - σ (t + 1))` is at most `2m² - 2m + 1`. -/
theorem perm_overlap_le {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (2 * m))) :
    ∑ t : Fin (2 * m - 1),
      min (σ ⟨t.val, by omega⟩).val (2 * m - 1 - (σ ⟨t.val + 1, by omega⟩).val) ≤
    2 * m * m - 2 * m + 1 := by
  have hC_pos : 1 ≤ 2 * m := by omega
  have hlayer :
      ∑ t : Fin (2 * m - 1),
        min (σ ⟨t.val, by omega⟩).val (2 * m - 1 - (σ ⟨t.val + 1, by omega⟩).val) =
      ∑ k ∈ Finset.Ico 1 (2 * m),
        (Finset.univ.filter fun t : Fin (2 * m - 1) ↦
          k ≤ (σ ⟨t.val, by omega⟩).val ∧
            (σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - k).card := by
    trans ∑ t : Fin (2 * m - 1), ∑ k ∈ Finset.Ico 1 (2 * m),
        if k ≤ (σ ⟨t.val, by omega⟩).val ∧ k ≤ 2 * m - 1 - (σ ⟨t.val + 1, by omega⟩).val
        then 1 else 0
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact min_eq_sum_Ico (σ ⟨t.val, by omega⟩).isLt
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hlt := (σ ⟨t.val + 1, by omega⟩).isLt
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk2 : k < 2 * m := (Finset.mem_Ico.mp hk).2
      have hiff : (k ≤ 2 * m - 1 - (σ ⟨t.val + 1, by omega⟩).val) ↔
          ((σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - k) := by omega
      simp only [hiff]
  rw [hlayer]
  let N : ℕ → ℕ := fun k ↦
    (Finset.univ.filter fun t : Fin (2 * m - 1) ↦
      k ≤ (σ ⟨t.val, by omega⟩).val ∧
        (σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - k).card
  -- Step 1: Middle slice N m ≤ m.
  have hNm : N m ≤ m := by
    have hsub : N m ≤ (Finset.univ.filter fun i : Fin (2 * m) ↦ m ≤ i.val).card := by
      let f : Fin (2 * m - 1) → Fin (2 * m) := fun t ↦ σ ⟨t.val, by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have h1 := σ.injective hab
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      have hmap : (Finset.univ.filter fun t : Fin (2 * m - 1) ↦
            m ≤ (σ ⟨t.val, by omega⟩).val ∧
              (σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - m).image f ⊆
          Finset.univ.filter fun i : Fin (2 * m) ↦ m ≤ i.val := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht.1
      calc
        N m = ((Finset.univ.filter fun t : Fin (2 * m - 1) ↦
              m ≤ (σ ⟨t.val, by omega⟩).val ∧
                (σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - m).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (Finset.univ.filter fun i : Fin (2 * m) ↦ m ≤ i.val).card := Finset.card_le_card hmap
    have hcard_m : (Finset.univ.filter fun i : Fin (2 * m) ↦ m ≤ i.val).card = m := by
      have himg : (Finset.univ.filter fun i : Fin (2 * m) ↦ m ≤ i.val).image Fin.val =
          Finset.Ico m (2 * m) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      omega
    omega
  -- Step 2: Paired slices N k + N (2 * m - k) ≤ 2 * m - 1 for every 1 ≤ k < m.
  have hpair_bound : ∀ k ∈ Finset.Ico 1 m, N k + N (2 * m - k) ≤ 2 * m - 1 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkm : k < m := (Finset.mem_Ico.mp hk).2
    let B : Fin (2 * m) → Bool := fun t ↦ decide ((σ t).val < k ∨ 2 * m - k ≤ (σ t).val)
    have hB_false : ∃ j : Fin (2 * m), B j = false := by
      refine ⟨σ.symm ⟨m, by omega⟩, ?_⟩
      simp only [B, Equiv.apply_symm_apply, decide_eq_false_iff_not]
      omega
    have hB_card : (Finset.univ.filter fun t : Fin (2 * m) ↦ B t = true).card = 2 * k := by
      have hbi : (Finset.univ.filter fun t : Fin (2 * m) ↦ B t = true).card =
          (Finset.univ.filter fun i : Fin (2 * m) ↦ i.val < k ∨ 2 * m - k ≤ i.val).card := by
        rw [← Finset.card_image_of_injective _ σ.injective]
        congr 1
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, B,
          decide_eq_true_eq]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hi; exact ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩
      rw [hbi]
      have himg : (Finset.univ.filter fun i : Fin (2 * m) ↦
            i.val < k ∨ 2 * m - k ≤ i.val).image Fin.val =
          Finset.Ico 0 k ∪ Finset.Ico (2 * m - k) (2 * m) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rcases hi with h1 | h2
          · left; omega
          · right; exact ⟨h2, i.isLt⟩
        · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨x, by omega⟩, Or.inl h2, rfl⟩
          · exact ⟨⟨x, h2⟩, Or.inr h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
        Finset.card_union_of_disjoint]
      · simp only [Nat.card_Ico]; omega
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
    have hseq := bool_seq_endpoint_trans_le hC_pos B hB_false
    rw [hB_card] at hseq
    have hpt : ∀ t : Fin (2 * m - 1),
        (if k ≤ (σ ⟨t.val, by omega⟩).val ∧ (σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - k
          then 1 else 0) +
        (if 2 * m - k ≤ (σ ⟨t.val, by omega⟩).val ∧
            (σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - (2 * m - k)
          then 1 else 0) +
        (if (σ ⟨t.val, by omega⟩).val < k then 1 else 0) +
        (if 2 * m - k ≤ (σ ⟨t.val + 1, by omega⟩).val then 1 else 0) ≤
        1 + (if B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = true then 1 else 0) := by
      intro t
      have h1lt := (σ ⟨t.val, by omega⟩).isLt
      have h2lt := (σ ⟨t.val + 1, by omega⟩).isLt
      simp only [B, decide_eq_true_eq]
      split_ifs <;> omega
    have hsum_pt := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hpt t
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum_pt
    have hNk_eq : N k = ∑ t : Fin (2 * m - 1),
        if k ≤ (σ ⟨t.val, by omega⟩).val ∧ (σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - k
        then 1 else 0 := by
      simp only [N, Finset.card_filter]
    have hNCk_eq : N (2 * m - k) = ∑ t : Fin (2 * m - 1),
        if 2 * m - k ≤ (σ ⟨t.val, by omega⟩).val ∧
            (σ ⟨t.val + 1, by omega⟩).val ≤ 2 * m - 1 - (2 * m - k)
        then 1 else 0 := by
      simp only [N, Finset.card_filter]
    have hTT_eq : (Finset.univ.filter fun t : Fin (2 * m - 1) ↦
        B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = true).card =
        ∑ t : Fin (2 * m - 1),
          if B ⟨t.val, by omega⟩ = true ∧ B ⟨t.val + 1, by omega⟩ = true then 1 else 0 := by
      simp only [Finset.card_filter]
    have hX_all : ∑ t : Fin (2 * m), (if (σ t).val < k then 1 else 0) = k := by
      rw [← Finset.card_filter, ← Finset.card_image_of_injective _ σ.injective]
      have himg : ((Finset.univ.filter fun t : Fin (2 * m) ↦ (σ t).val < k).image σ).image Fin.val =
          Finset.Ico 0 k := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨i, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨Nat.zero_le _, ht⟩
        · rintro ⟨_, hx⟩; exact ⟨⟨x, by omega⟩, ⟨σ.symm ⟨x, by omega⟩, by simpa using hx,
            σ.apply_symm_apply _⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      omega
    have hY_all : ∑ t : Fin (2 * m), (if 2 * m - k ≤ (σ t).val then 1 else 0) = k := by
      rw [← Finset.card_filter, ← Finset.card_image_of_injective _ σ.injective]
      have himg :
          ((Finset.univ.filter fun t : Fin (2 * m) ↦
            2 * m - k ≤ (σ t).val).image σ).image Fin.val =
          Finset.Ico (2 * m - k) (2 * m) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨i, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨ht, (σ t).isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, ⟨σ.symm ⟨x, h2⟩, by simpa using h1,
            σ.apply_symm_apply _⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      omega
    have hX_split :
        (∑ t : Fin (2 * m - 1), if (σ ⟨t.val, by omega⟩).val < k then 1 else 0) +
        (if (σ ⟨2 * m - 1, by omega⟩).val < k then 1 else 0) = k := by
      rw [← sum_fin_eq_init_add_last hC_pos (fun t ↦ if (σ t).val < k then 1 else 0), hX_all]
    have hY_split :
        (if 2 * m - k ≤ (σ ⟨0, by omega⟩).val then 1 else 0) +
        (∑ t : Fin (2 * m - 1),
          if 2 * m - k ≤ (σ ⟨t.val + 1, by omega⟩).val then 1 else 0) = k := by
      rw [← sum_fin_eq_first_add_tail hC_pos
        (fun t ↦ if 2 * m - k ≤ (σ t).val then 1 else 0), hY_all]
    have hB0 : (if 2 * m - k ≤ (σ ⟨0, by omega⟩).val then 1 else 0) ≤
        (if B ⟨0, by omega⟩ = true then 1 else 0) := by
      simp only [B, decide_eq_true_eq]
      split_ifs <;> omega
    have hBlast : (if (σ ⟨2 * m - 1, by omega⟩).val < k then 1 else 0) ≤
        (if B ⟨2 * m - 1, by omega⟩ = true then 1 else 0) := by
      simp only [B, decide_eq_true_eq]
      split_ifs <;> omega
    omega
  -- Step 3: Partition Ico 1 (2 * m) into Ico 1 m, {m}, and Ico (m + 1) (2 * m).
  have hpart_Ico :
      ∑ k ∈ Finset.Ico 1 (2 * m), N k =
        N m + ∑ k ∈ Finset.Ico 1 m, (N k + N (2 * m - k)) := by
    have h1 : Finset.Ico 1 (2 * m) = Finset.Ico 1 m ∪ ({m} ∪ Finset.Ico (m + 1) (2 * m)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      omega
    have hd1 : Disjoint (Finset.Ico 1 m) ({m} ∪ Finset.Ico (m + 1) (2 * m)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at hk1 hk2
      omega
    have hd2 : Disjoint ({m} : Finset ℕ) (Finset.Ico (m + 1) (2 * m)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Ico]
      omega
    have hbij : ∑ k ∈ Finset.Ico (m + 1) (2 * m), N k = ∑ k ∈ Finset.Ico 1 m, N (2 * m - k) := by
      symm
      refine Finset.sum_bij (fun k _ ↦ 2 * m - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico] at hk ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Ico] at ha hb
        omega
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        refine ⟨2 * m - y, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k _
        rfl
    rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hbij,
      Finset.sum_add_distrib]
    omega
  change ∑ k ∈ Finset.Ico 1 (2 * m), N k ≤ _
  rw [hpart_Ico]
  have hsum_pairs : ∑ k ∈ Finset.Ico 1 m, (N k + N (2 * m - k)) ≤ (m - 1) * (2 * m - 1) := by
    calc
      ∑ k ∈ Finset.Ico 1 m, (N k + N (2 * m - k))
          ≤ ∑ _k ∈ Finset.Ico 1 m, (2 * m - 1) := Finset.sum_le_sum hpair_bound
      _ = (m - 1) * (2 * m - 1) := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hfinal : m + (m - 1) * (2 * m - 1) = 2 * m * m - 2 * m + 1 := by
    cases m with
    | zero => omega
    | succ r =>
      have h1 : (r + 1) + r * (2 * (r + 1) - 1) + 2 * (r + 1) =
          2 * (r + 1) * (r + 1) + 1 := by
        have : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        rw [this]
        ring
      have hge : 2 * (r + 1) ≤ 2 * (r + 1) * (r + 1) := by
        have : 2 * (r + 1) * 1 ≤ 2 * (r + 1) * (r + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      rw [hsub]
      omega
  omega

/-- Extract channel positions and zero-clearance gaps from any valid superstring solution
`IsValidChannelPacking C P` to Problem 4.1. -/
private lemma exists_positions_of_valid {C : ℕ} {P : List (Option (Fin C))}
    (hP : IsValidChannelPacking C P) :
    ∃ pos : Fin C → ℕ,
      (∀ i, C - 1 - i.val ≤ pos i) ∧
      (∀ i, pos i + i.val < P.length) ∧
      (∀ i (h : pos i < P.length), P[pos i] = some i) ∧
      (∀ i j, pos i < pos j → pos i + 1 + max i.val (C - 1 - j.val) ≤ pos j) := by
  have hwit : ∀ i : Fin C, ∃ p : ℕ,
      C - 1 - i.val ≤ p ∧ p + i.val < P.length ∧
      (∀ h : p < P.length, P[p] = some i) ∧
      (∀ q : ℕ, p - (C - 1 - i.val) ≤ q → q < p →
        ∀ hq : q < P.length, P[q] = none) ∧
      (∀ q : ℕ, p < q → q ≤ p + i.val →
        ∀ hq : q < P.length, P[q] = none) := by
    intro i
    rcases (isValidChannelPacking_iff C P).mp hP i with ⟨l1, l2, hl⟩
    refine ⟨l1.length + (C - 1 - i.val), by omega, ?_, ?_, ?_, ?_⟩
    · have hlen := congrArg List.length hl
      simp only [List.length_append, paddedFilter_length] at hlen
      omega
    · intro hp
      have hget : P[l1.length + (C - 1 - i.val)] =
          (l1 ++ paddedFilter C i ++ l2)[l1.length + (C - 1 - i.val)]'(by rwa [hl]) := by
        simp [hl]
      rw [hget]
      rw [List.getElem_append_left (by simp [paddedFilter_length]; omega)]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [paddedFilter_getElem]
      simp
    · intro q hq1 hq2 hql
      have hget : P[q] = (l1 ++ paddedFilter C i ++ l2)[q]'(by rwa [hl]) := by simp [hl]
      rw [hget]
      rw [List.getElem_append_left (by simp [paddedFilter_length]; omega)]
      rw [List.getElem_append_right (by omega)]
      rw [paddedFilter_getElem]
      have hne : q - l1.length ≠ C - 1 - i.val := by omega
      simp only [hne, ↓reduceIte]
    · intro q hq1 hq2 hql
      have hget : P[q] = (l1 ++ paddedFilter C i ++ l2)[q]'(by rwa [hl]) := by simp [hl]
      rw [hget]
      rw [List.getElem_append_left (by simp [paddedFilter_length]; omega)]
      rw [List.getElem_append_right (by omega)]
      rw [paddedFilter_getElem]
      have hne : q - l1.length ≠ C - 1 - i.val := by omega
      simp only [hne, ↓reduceIte]
  choose pos hlow hhi hsome hpre hsuf using hwit
  refine ⟨pos, hlow, hhi, hsome, ?_⟩
  intro i j hij
  have h1 : pos i + i.val < pos j := by
    by_contra hle
    have hnone := hsuf i (pos j) hij (by omega) (by have := hhi j; omega)
    have hsom := hsome j (by have := hhi j; omega)
    rw [hnone] at hsom
    exact absurd hsom (by simp)
  have h2 : pos i < pos j - (C - 1 - j.val) := by
    by_contra hle
    have hnone := hpre j (pos i) (by omega) hij (by have := hhi i; omega)
    have hsom := hsome i (by have := hhi i; omega)
    rw [hnone] at hsom
    exact absurd hsom (by simp)
  have hlowj := hlow j
  omega

/-- **Exact Global Optimality of Falcon's Zero-Aware Packing for Problem 4.1 (`\label{problem:gp}`,
`main.tex:708-715`)**: for every even `C ≥ 2`, every valid common superstring `P` of
`{paddedFilter C 0, ..., paddedFilter C (C - 1)}` satisfies
`falconPackedSlots C C ≤ P.length`, so `falconChannelPacking C` attains the exact global minimum
length `C + 1 + (C / 2 - 1) * (C + 2)`. -/
theorem falconChannelPacking_optimal {C : ℕ} (hEven : Even C) (hC : 2 ≤ C)
    (P : List (Option (Fin C))) (hP : IsValidChannelPacking C P) :
    falconPackedSlots C C ≤ P.length := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  rcases exists_positions_of_valid hP with ⟨pos, hlow, hhi, hsome, hgap⟩
  have hpos_inj : Function.Injective pos := by
    intro a b hab
    have hpa : pos a < P.length := by have := hhi a; omega
    have hpb : pos b < P.length := by have := hhi b; omega
    have ha := hsome a hpa
    have hb := hsome b hpb
    have hget : P[pos a]'hpa = P[pos b]'hpb := by congr 1
    rw [ha, hb] at hget
    exact Option.some.inj hget
  -- Sort positions to obtain σ : Equiv.Perm (Fin (m + m)) with pos ∘ σ strictly monotone.
  let S : Finset ℕ := Finset.univ.image pos
  have hScard : S.card = m + m := by
    rw [Finset.card_image_of_injective _ hpos_inj, Finset.card_univ, Fintype.card_fin]
  let eOrd : Fin (m + m) ≃o S := S.orderIsoOfFin hScard
  let ePos : Fin (m + m) ≃ S :=
    Equiv.ofBijective (fun i ↦ ⟨pos i, Finset.mem_image_of_mem pos (Finset.mem_univ i)⟩)
      ⟨fun a b h ↦ hpos_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩⟩
  let σ : Equiv.Perm (Fin (m + m)) := eOrd.toEquiv.trans ePos.symm
  have hpos_σ : ∀ t : Fin (m + m), pos (σ t) = (eOrd t).val := by
    intro t
    exact congrArg Subtype.val (ePos.apply_symm_apply (eOrd t))
  have hstrict : StrictMono (fun t : Fin (m + m) ↦ pos (σ t)) := by
    intro a b hab
    dsimp only
    rw [hpos_σ a, hpos_σ b]
    exact eOrd.strictMono hab
  -- Telescope gaps along t = 0, ..., m + m - 1.
  have htele : ∀ n (hn : n < m + m),
      (m + m - 1 - (σ ⟨0, by omega⟩).val) + n +
        ∑ t ∈ Finset.range n,
          (if h : t + 1 < m + m then
            max (σ ⟨t, by omega⟩).val (m + m - 1 - (σ ⟨t + 1, h⟩).val)
          else 0) ≤
      pos (σ ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
      exact hlow (σ ⟨0, by omega⟩)
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hstep := hgap (σ ⟨r, by omega⟩) (σ ⟨r + 1, hr⟩)
        (hstrict (show (⟨r, by omega⟩ : Fin (m + m)) < ⟨r + 1, hr⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
      rw [Finset.sum_range_succ]
      simp only [hr, ↓reduceDIte]
      omega
  have hlast := htele (m + m - 1) (by omega)
  have hlast_hi := hhi (σ ⟨m + m - 1, by omega⟩)
  have hrange_eq :
      ∑ t ∈ Finset.range (m + m - 1),
        (if h : t + 1 < m + m then
          max (σ ⟨t, by omega⟩).val (m + m - 1 - (σ ⟨t + 1, h⟩).val)
        else 0) =
      ∑ t : Fin (m + m - 1),
        max (σ ⟨t.val, by omega⟩).val (m + m - 1 - (σ ⟨t.val + 1, by omega⟩).val) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : t.val + 1 < m + m := by omega
    simp only [ht, ↓reduceDIte]
  rw [hrange_eq] at hlast
  -- Identity: sum of max + sum of min equals (m+m)*(m+m-1) minus endpoints.
  have hmax_min :
      (m + m - 1 - (σ ⟨0, by omega⟩).val) + (σ ⟨m + m - 1, by omega⟩).val +
      ∑ t : Fin (m + m - 1),
        max (σ ⟨t.val, by omega⟩).val (m + m - 1 - (σ ⟨t.val + 1, by omega⟩).val) +
      ∑ t : Fin (m + m - 1),
        min (σ ⟨t.val, by omega⟩).val (m + m - 1 - (σ ⟨t.val + 1, by omega⟩).val) =
      (m + m) * (m + m - 1) := by
    have hadd :
        (∑ t : Fin (m + m - 1),
          max (σ ⟨t.val, by omega⟩).val (m + m - 1 - (σ ⟨t.val + 1, by omega⟩).val)) +
        (∑ t : Fin (m + m - 1),
          min (σ ⟨t.val, by omega⟩).val (m + m - 1 - (σ ⟨t.val + 1, by omega⟩).val)) =
        (∑ t : Fin (m + m - 1), (σ ⟨t.val, by omega⟩).val) +
        (∑ t : Fin (m + m - 1), (m + m - 1 - (σ ⟨t.val + 1, by omega⟩).val)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact max_add_min _ _
    have h1 := sum_fin_eq_init_add_last (by omega : 1 ≤ m + m) (fun t ↦ (σ t).val)
    have h2 := sum_fin_eq_first_add_tail (by omega : 1 ≤ m + m) (fun t ↦ m + m - 1 - (σ t).val)
    have hpair_sum :
        (∑ t : Fin (m + m), (σ t).val) + (∑ t : Fin (m + m), (m + m - 1 - (σ t).val)) =
        (m + m) * (m + m - 1) := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ t : Fin (m + m), (σ t).val + (m + m - 1 - (σ t).val) = m + m - 1 := by
        intro t; have := (σ t).isLt; omega
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  -- Transport perm_overlap_le across finCongr : Fin (2 * m) ≃ Fin (m + m).
  let e2 : Fin (2 * m) ≃ Fin (m + m) := finCongr (by omega)
  let σ' : Equiv.Perm (Fin (2 * m)) := (e2.trans σ).trans e2.symm
  have hover := perm_overlap_le hm σ'
  have hover_eq :
      ∑ t : Fin (m + m - 1),
        min (σ ⟨t.val, by omega⟩).val (m + m - 1 - (σ ⟨t.val + 1, by omega⟩).val) =
      ∑ t : Fin (2 * m - 1),
        min (σ' ⟨t.val, by omega⟩).val (2 * m - 1 - (σ' ⟨t.val + 1, by omega⟩).val) := by
    let eSub : Fin (2 * m - 1) ≃ Fin (m + m - 1) := finCongr (by omega)
    rw [← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : (σ' ⟨t.val, by omega⟩).val = (σ ⟨(eSub t).val, by omega⟩).val := rfl
    have h2 : (σ' ⟨t.val + 1, by omega⟩).val = (σ ⟨(eSub t).val + 1, by omega⟩).val := rfl
    rw [h1, h2]
    congr 1
    omega
  have hslots : falconPackedSlots (m + m) (m + m) = 2 * m * m + 2 * m - 1 := by
    rw [falconPackedSlots_add_self m hm]
    have : m * (m + m + 2) = 2 * m * m + 2 * m := by ring
    rw [this]
  have hsq : (m + m) + (m + m) * (m + m - 1) = 4 * m * m := by
    cases m with
    | zero => omega
    | succ r =>
      have : r + 1 + (r + 1) - 1 = 2 * r + 1 := by omega
      rw [this]
      ring
  have h42 : 4 * m * m = 2 * (2 * m * m) := by ring
  have h2mm : 2 * m ≤ 2 * m * m := by
    have : 2 * m * 1 ≤ 2 * m * m := Nat.mul_le_mul_left (2 * m) hm
    omega
  omega

end Papers.arxiv_2308_13189
