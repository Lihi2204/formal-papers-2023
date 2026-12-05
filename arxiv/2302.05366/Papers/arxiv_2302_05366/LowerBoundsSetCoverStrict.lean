module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.SetCoverDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 6.1 (Part 1): Strict Set Cover Lower Bound (`thm:lb_setn`)

This module formalizes Theorem `thm:lb_setn` (`main.tex:831-835`) of `arXiv:2302.05366`:

1. **Complete binary tree instance (`treeSetCoverInst`, `treeRootPath`)** and exact expected-cost
   recursion `treeE α m`.
2. **Theorem `thm:lb_setn` (`setCover_strict_lower_bound`,
   `setCover_strict_lower_bound_bitBuffer`)**: for every universe size `n ≥ 1` and infusion
   parameter `0 ≤ α ≤ 1`, there exists an `n`-element set cover instance `inst` on `Fin n` such
   that every lazy, randomness-oblivious algorithm (`PMFRIAAlg` + `PMFOracle`, and hence every
   `BitBufferRIAAlg` + `BitBufferOracle`) that is strictly `c`-competitive (`b = 0`) in
   `setCoverGame inst` satisfies `min ((1 / 2) * Real.log n) (1 / (2 * α)) ≤ c`.
3. **Non-vacuity witness (`setCover_strict_lower_bound_nonvacuous`)**.

The phase-local companion to `thm:lb_setcover` lives in
`Papers.arxiv_2302_05366.LowerBoundsSetCoverPhaseLocal`, and the Case-2 refutation of
`thm:lb_setcover` without phase locality lives in `Papers.arxiv_2302_05366.LowerBoundsSetCover`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

section BinaryTreeSetCover

/-! ### Complete binary tree set cover instance (`main.tex:841-843`) -/

/-- Node index in a complete binary tree of depth `m` (heap indexing `1 ≤ v < 2^(m + 1)`):
depth `j` has `2^j` nodes; root is `1`; children of `v` are `2 * v` and `2 * v + 1`. -/
private def treeSubtree (m : ℕ) : ℕ → ℕ → Finset (Fin (2 ^ m))
  | 0, v => Finset.univ.filter fun ℓ : Fin (2 ^ m) => ℓ.val + 2 ^ m = v
  | k + 1, v => treeSubtree m k (2 * v) ∪ treeSubtree m k (2 * v + 1)

private theorem mem_treeSubtree_iff (m : ℕ) :
    ∀ (k v : ℕ) (ℓ : Fin (2 ^ m)),
      ℓ ∈ treeSubtree m k v ↔ (ℓ.val + 2 ^ m) / 2 ^ k = v := by
  intro k
  induction k with
  | zero =>
    intro v ℓ
    simp [treeSubtree]
  | succ k ih =>
    intro v ℓ
    simp only [treeSubtree, Finset.mem_union, ih]
    have hdiv : (ℓ.val + 2 ^ m) / 2 ^ (k + 1) = ((ℓ.val + 2 ^ m) / 2 ^ k) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv]
    constructor
    · rintro (h | h) <;> omega
    · intro h; omega

private theorem treeSubtree_disjoint (m k v : ℕ) :
    Disjoint (treeSubtree m k (2 * v)) (treeSubtree m k (2 * v + 1)) := by
  rw [Finset.disjoint_left]
  intro ℓ h1 h2
  rw [mem_treeSubtree_iff] at h1 h2
  omega

private theorem treeSubtree_root (m : ℕ) : treeSubtree m m 1 = Finset.univ := by
  ext ℓ
  simp only [mem_treeSubtree_iff, Finset.mem_univ, iff_true]
  have h1 : ℓ.val < 2 ^ m := ℓ.isLt
  exact Nat.div_eq_of_lt_le (by omega)
    (by rw [show (1 + 1) * 2 ^ m = 2 ^ m + 2 ^ m by ring]; omega)

private theorem card_treeSubtree (m : ℕ) :
    ∀ (k v : ℕ), 2 ^ (m - k) ≤ v → v < 2 ^ (m - k + 1) → k ≤ m →
      (treeSubtree m k v).card = 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro v hv1 hv2 _
    have hlt : v - 2 ^ m < 2 ^ m := by
      simp only [Nat.sub_zero, pow_succ] at hv1 hv2; omega
    have hsing : treeSubtree m 0 v = {⟨v - 2 ^ m, hlt⟩} := by
      ext ℓ
      simp only [mem_treeSubtree_iff, pow_zero, Nat.div_one, Finset.mem_singleton, Fin.ext_iff]
      simp only [Nat.sub_zero] at hv1
      omega
    rw [hsing, Finset.card_singleton, pow_zero]
  | succ k ih =>
    intro v hv1 hv2 hkm
    rw [treeSubtree, Finset.card_union_of_disjoint (treeSubtree_disjoint m k v)]
    have hpow1 : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
      have : m - k = (m - (k + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hpow2 : 2 ^ (m - k + 1) = 2 * 2 ^ (m - (k + 1) + 1) := by
      have : m - k + 1 = (m - (k + 1) + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [ih (2 * v) (by omega) (by omega) (by omega),
      ih (2 * v + 1) (by omega) (by omega) (by omega), pow_succ]
    ring

/-- The complete binary tree set cover instance embedded into `Fin n` (with `2^(m + 1) - 1 ≤ n`):
nodes `v ∈ [1, 2^(m + 1))` sit at index `v - 1 : Fin n`, and each leaf `ℓ : Fin (2 ^ m)` covers
all nodes on its root-to-leaf path (plus any unused dummy indices `≥ 2^(m + 1) - 1`). -/
@[expose]
def treeSetCoverInst (m n : ℕ) (_hn : 2 ^ (m + 1) - 1 ≤ n) :
    SetCoverInstance (Fin n) (Fin (2 ^ m)) where
  sets ℓ :=
    Finset.univ.filter fun e : Fin n =>
      if e.val + 1 < 2 ^ (m + 1) then
        ∃ k ≤ m, (ℓ.val + 2 ^ m) / 2 ^ k = e.val + 1
      else True
  covers_all e := by
    by_cases he : e.val + 1 < 2 ^ (m + 1)
    · have hpos : 1 ≤ e.val + 1 := Nat.succ_pos _
      set d := Nat.log 2 (e.val + 1)
      have hd_le : d ≤ m := by
        have hlt : e.val + 1 < 2 ^ (m + 1) := he
        have := Nat.log_lt_of_lt_pow (by omega) hlt
        omega
      have hpow1 : 2 ^ d ≤ e.val + 1 := Nat.pow_log_le_self 2 (by omega)
      have hpow2 : e.val + 1 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) (e.val + 1)
      set k := m - d
      have hk_le : k ≤ m := Nat.sub_le m d
      have hmk : m - k = d := by omega
      have hcard : (treeSubtree m k (e.val + 1)).card = 2 ^ k :=
        card_treeSubtree m k (e.val + 1) (by rwa [hmk]) (by rwa [hmk]) hk_le
      have hne : (treeSubtree m k (e.val + 1)).Nonempty :=
        Finset.card_pos.mp (by rw [hcard]; positivity)
      obtain ⟨ℓ, hℓ⟩ := hne
      refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [he, ↓reduceIte]
      exact ⟨k, hk_le, (mem_treeSubtree_iff m k (e.val + 1) ℓ).mp hℓ⟩
    · refine ⟨⟨0, by positivity⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [he]

/-- The node element `v - 1 : Fin n` corresponding to heap node `1 ≤ v < 2^(m + 1)`. -/
private def treeNode (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n) (v : ℕ) (hv : v < 2 ^ (m + 1)) :
    Fin n :=
  ⟨v - 1, by omega⟩

private theorem coveringSets_treeNode (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n)
    {k v : ℕ} (hk : k ≤ m) (hv1 : 2 ^ (m - k) ≤ v) (hv2 : v < 2 ^ (m - k + 1)) :
    have hv : v < 2 ^ (m + 1) :=
      lt_of_lt_of_le hv2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    (treeSetCoverInst m n hn).coveringSets (treeNode m n hn v hv) = treeSubtree m k v := by
  intro hv
  have hvpos : 1 ≤ v := lt_of_lt_of_le (by positivity : 0 < 2 ^ (m - k)) hv1
  ext ℓ
  rw [SetCoverInstance.mem_coveringSets_iff]
  simp only [treeSetCoverInst, Finset.mem_filter, Finset.mem_univ, true_and, treeNode,
    Nat.sub_add_cancel hvpos, hv, ↓reduceIte, mem_treeSubtree_iff]
  constructor
  · rintro ⟨k', hk', heq⟩
    have hbounds : 2 ^ (m - k') ≤ (ℓ.val + 2 ^ m) / 2 ^ k' ∧
        (ℓ.val + 2 ^ m) / 2 ^ k' < 2 ^ (m - k' + 1) := by
      have h1 : 2 ^ m ≤ ℓ.val + 2 ^ m := Nat.le_add_left _ _
      have h2 : ℓ.val + 2 ^ m < 2 ^ (m + 1) := by
        have := ℓ.isLt; rw [pow_succ]; omega
      have hp1 : 2 ^ (m - k') * 2 ^ k' = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hk']
      have hp2 : 2 ^ (m - k' + 1) * 2 ^ k' = 2 ^ (m + 1) := by
        rw [← pow_add, show m - k' + 1 + k' = m + 1 by omega]
      constructor
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [hp1]; exact h1)
      · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hp2]; exact h2)
    have hk_eq : k' = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : m - k + 1 ≤ m - k' := by omega
        have hp : 2 ^ (m - k + 1) ≤ 2 ^ (m - k') := Nat.pow_le_pow_right (by norm_num) hle
        omega
      · have hle : m - k' + 1 ≤ m - k := by omega
        have hp : 2 ^ (m - k' + 1) ≤ 2 ^ (m - k) := Nat.pow_le_pow_right (by norm_num) hle
        omega
    rwa [← hk_eq]
  · intro heq
    exact ⟨k, hk, heq⟩

/-- Descending path of length `k + 1` from heap node `v` (at height `k`) down to leaf `ℓ`. -/
private def treePathFrom (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n) :
    (k : ℕ) → (v : ℕ) → (v < 2 ^ (m + 1)) → Fin (2 ^ m) → List (Fin n)
  | 0, v, hv, _ => [treeNode m n hn v hv]
  | k + 1, v, hv, ℓ =>
      let child := (ℓ.val + 2 ^ m) / 2 ^ k
      have hchild : child < 2 ^ (m + 1) := by
        have hlt : ℓ.val + 2 ^ m < 2 ^ (m + 1) := by have := ℓ.isLt; rw [pow_succ]; omega
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt
      treeNode m n hn v hv :: treePathFrom m n hn k child hchild ℓ

private theorem treePathFrom_covered_by_leaf (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n) :
    ∀ (k v : ℕ) (hv : v < 2 ^ (m + 1)) (ℓ : Fin (2 ^ m)),
      k ≤ m → (ℓ.val + 2 ^ m) / 2 ^ k = v →
      (treeSetCoverInst m n hn).IsFeasibleCover (treePathFrom m n hn k v hv ℓ) {ℓ} := by
  intro k
  induction k with
  | zero =>
    intro v hv ℓ hk heq e he
    simp only [treePathFrom, List.mem_singleton] at he
    subst he
    refine ⟨ℓ, Finset.mem_singleton_self ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hvpos : 1 ≤ v := by
      have : 2 ^ m ≤ ℓ.val + 2 ^ m := Nat.le_add_left _ _
      simp only [pow_zero, Nat.div_one] at heq
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    simp only [treeNode, Nat.sub_add_cancel hvpos, hv, ↓reduceIte]
    exact ⟨0, hk, heq⟩
  | succ k ih =>
    intro v hv ℓ hk heq e he
    simp only [treePathFrom, List.mem_cons] at he
    rcases he with rfl | hrest
    · refine ⟨ℓ, Finset.mem_singleton_self ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hvpos : 1 ≤ v := by
        have hp : 2 ^ (m - (k + 1)) * 2 ^ (k + 1) = 2 ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        have h1 : 2 ^ (m - (k + 1)) ≤ v := by
          rw [← heq]; exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [hp]; omega)
        have : 1 ≤ 2 ^ (m - (k + 1)) := Nat.one_le_two_pow
        omega
      simp only [treeNode, Nat.sub_add_cancel hvpos, hv, ↓reduceIte]
      exact ⟨k + 1, hk, heq⟩
    · exact ih _ _ ℓ (by omega) rfl e hrest

/-- Every root-to-leaf path in `treeSetCoverInst` has `optCost ≤ 1`. -/
private theorem optCost_treePath_le_one (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n)
    (ℓ : Fin (2 ^ m)) :
    (setCoverGame (treeSetCoverInst m n hn)).optCost
      (treePathFrom m n hn m 1 (by
        have : 2 ≤ 2 ^ (m + 1) := by
          rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
        omega) ℓ) ≤ 1 := by
  rw [setCoverGame_optCost_eq]
  have hhv : 1 < 2 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have hfeas := treePathFrom_covered_by_leaf m n hn m 1 hhv ℓ le_rfl (by
    have h1 := ℓ.isLt
    exact Nat.div_eq_of_lt_le (by omega)
      (by rw [show (1 + 1) * 2 ^ m = 2 ^ m + 2 ^ m by ring]; omega))
  have hle := ((treeSetCoverInst m n hn).optCover_spec _).2 {ℓ} hfeas
  simpa using (Nat.cast_le.mpr hle : ((_ : ℕ) : ℝ≥0∞) ≤ (({ℓ} : Finset (Fin (2 ^ m))).card : ℝ≥0∞))

/-! ### Exact inductive lower bound `E(α, m)` on lazy randomness-oblivious algorithms -/

/-- Auxiliary sequence `h₁(α, k)`:
`h₁(α, 0) = 0`, `h₁(α, k + 1) = 1 / 2 + (1 - α / 2) * h₁(α, k)`. -/
private noncomputable def treeH1 (α : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 / 2 : ℝ) + (1 - α / 2) * treeH1 α k

/-- Exact single-tree expected cost lower bound `E(α, k) = 1 + (1 - α) * h₁(α, k)`. -/
noncomputable def treeE (α : ℝ) (k : ℕ) : ℝ :=
  1 + (1 - α) * treeH1 α k

/-- Exact additional-cost lower bound `H(α, k, s)` when `s` leaves in a height-`k` subtree are
already bought. -/
private noncomputable def treeH (α : ℝ) (k s : ℕ) : ℝ :=
  if s = 0 then treeE α k else max 0 (treeH1 α k + 1 - (s : ℝ))

private theorem treeH1_nonneg {α : ℝ} (hα1 : α ≤ 1) : ∀ k, 0 ≤ treeH1 α k
  | 0 => le_rfl
  | k + 1 => by
    simp only [treeH1]
    have ih := treeH1_nonneg hα1 k
    nlinarith

private theorem treeH1_succ_eq_avg (α : ℝ) (k : ℕ) :
    treeH1 α (k + 1) = (1 / 2 : ℝ) * (treeH1 α k + treeE α k) := by
  simp only [treeH1, treeE]; ring

private theorem treeH1_step_le_half {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) :
    treeH1 α (k + 1) ≤ treeH1 α k + 1 / 2 := by
  simp only [treeH1]
  nlinarith [treeH1_nonneg hα1 k]

private theorem treeH_nonneg {α : ℝ} (hα1 : α ≤ 1) (k s : ℕ) : 0 ≤ treeH α k s := by
  unfold treeH treeE
  split_ifs
  · nlinarith [treeH1_nonneg hα1 k]
  · exact le_max_left 0 _

private theorem treeH_covered_le_avg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k sL sR : ℕ)
    (hs : 1 ≤ sL + sR) :
    treeH α (k + 1) (sL + sR) ≤ (1 / 2 : ℝ) * (treeH α k sL + treeH α k sR) := by
  have h1 : sL + sR ≠ 0 := by omega
  unfold treeH
  simp only [h1, ↓reduceIte]
  refine max_le (by
    have hL : 0 ≤ treeH α k sL := treeH_nonneg hα1 k sL
    have hR : 0 ≤ treeH α k sR := treeH_nonneg hα1 k sR
    unfold treeH at hL hR; linarith) ?_
  by_cases hs1 : sL + sR = 1
  · have hcases : (sL = 1 ∧ sR = 0) ∨ (sL = 0 ∧ sR = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.cast_one, add_zero, ↓reduceIte, one_ne_zero, add_sub_cancel_right]
      have hmax : treeH1 α k ≤ max 0 (treeH1 α k) := le_max_right _ _
      linarith [treeH1_succ_eq_avg α k]
    · simp only [Nat.cast_one, zero_add, ↓reduceIte, one_ne_zero, add_sub_cancel_right]
      have hmax : treeH1 α k ≤ max 0 (treeH1 α k) := le_max_right _ _
      linarith [treeH1_succ_eq_avg α k]
  · have hs2 : 2 ≤ sL + sR := by omega
    have hsr : (2 : ℝ) ≤ (sL : ℝ) + (sR : ℝ) := by exact_mod_cast hs2
    by_cases hL0 : sL = 0
    · subst hL0
      have hRne : sR ≠ 0 := by omega
      simp only [↓reduceIte, hRne, zero_add]
      have hmax : treeH1 α k + 1 - (sR : ℝ) ≤ max 0 (treeH1 α k + 1 - (sR : ℝ)) := le_max_right _ _
      have hRge2 : (2 : ℝ) ≤ (sR : ℝ) := by exact_mod_cast (show 2 ≤ sR by omega)
      linarith [treeH1_succ_eq_avg α k]
    · by_cases hR0 : sR = 0
      · subst hR0
        simp only [↓reduceIte, hL0, add_zero]
        have hmax : treeH1 α k + 1 - (sL : ℝ) ≤ max 0 (treeH1 α k + 1 - (sL : ℝ)) :=
          le_max_right _ _
        have hLge2 : (2 : ℝ) ≤ (sL : ℝ) := by exact_mod_cast (show 2 ≤ sL by omega)
        linarith [treeH1_succ_eq_avg α k]
      · simp only [hL0, hR0, ↓reduceIte, Nat.cast_add]
        have hmaxL : treeH1 α k + 1 - (sL : ℝ) ≤ max 0 (treeH1 α k + 1 - (sL : ℝ)) :=
          le_max_right _ _
        have hmaxR : treeH1 α k + 1 - (sR : ℝ) ≤ max 0 (treeH1 α k + 1 - (sR : ℝ)) :=
          le_max_right _ _
        linarith [treeH1_step_le_half hα0 hα1 k]

private theorem treeH_uncovered_rand_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k aL aR : ℕ)
    (ha : 1 ≤ aL + aR) :
    1 + treeH1 α (k + 1) ≤
      ((aL + aR : ℕ) : ℝ) + (1 / 2 : ℝ) * (treeH α k aL + treeH α k aR) := by
  have h1 := treeH_covered_le_avg hα0 hα1 k aL aR ha
  have hne : aL + aR ≠ 0 := by omega
  unfold treeH at h1
  simp only [hne, ↓reduceIte] at h1
  have hmax : treeH1 α (k + 1) + 1 - ((aL + aR : ℕ) : ℝ) ≤
      max 0 (treeH1 α (k + 1) + 1 - ((aL + aR : ℕ) : ℝ)) := le_max_right _ _
  have hcast : ((aL + aR : ℕ) : ℝ) = (aL : ℝ) + (aR : ℝ) := by push_cast; ring
  have h1' : max 0 (treeH1 α (k + 1) + 1 - ((aL + aR : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * (treeH α k aL + treeH α k aR) := by
    simpa [treeH, hcast] using h1
  linarith

private theorem tsum_bind_mul_lbsc {α β : Type} (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    (∑' b, (μ.bind k) b * f b) = ∑' a, μ a * ∑' b, k a b * f b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]

private theorem tsum_pure_mul_lbsc {α : Type} (a : α) (f : α → ℝ≥0∞) :
    (∑' x, PMF.pure a x * f x) = f a := by
  rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply]

/-- Core inductive tree lower bound: for any lazy `PMFRIAAlg` + `PMFOracle` whose trajectories on
all prefixes of subtree paths from `(pastReqs, pastAns)` are feasible, the uniform average over the
`2^k` leaves `ℓ ∈ treeSubtree m k v` of expected additional sets bought inside `treeSubtree m k v`
is at least `treeH α k |(boughtCover pastAns ∩ treeSubtree m k v)|`. -/
private theorem tree_subtree_avg_sdiff_ge (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n)
    (A : PMFRIAAlg (Fin n) (Finset (Fin (2 ^ m)))) (O : PMFOracle (Fin n) (Finset (Fin (2 ^ m))))
    (hlazy : IsLazySetCoverRIA (treeSetCoverInst m n hn) A O)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (k v : ℕ) (hk : k ≤ m) (_hv1 : 2 ^ (m - k) ≤ v) (hv2 : v < 2 ^ (m - k + 1))
      (pastReqs : List (Fin n)) (pastAns : List (Finset (Fin (2 ^ m)))),
      (∀ ℓ ∈ treeSubtree m k v,
        have hv : v < 2 ^ (m + 1) :=
          lt_of_lt_of_le hv2 (Nat.pow_le_pow_right (by norm_num) (by omega))
        ∀ pre, pre <+: treePathFrom m n hn k v hv ℓ →
          ∀ ans ∈ (runFrom A O α hα0 hα1 pastReqs pre pastAns).support,
            (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans)) →
      ENNReal.ofReal ((2 ^ k : ℝ) *
        treeH α k (boughtCover pastAns ∩ treeSubtree m k v).card) ≤
      ∑ ℓ ∈ treeSubtree m k v,
        have hv : v < 2 ^ (m + 1) :=
          lt_of_lt_of_le hv2 (Nat.pow_le_pow_right (by norm_num) (by omega))
        ∑' ans, runFrom A O α hα0 hα1 pastReqs (treePathFrom m n hn k v hv ℓ) pastAns ans *
          (((boughtCover ans \ boughtCover pastAns) ∩ treeSubtree m k v).card : ℝ≥0∞) := by
  intro k
  induction k with
  | zero =>
    intro v hk hv1 hv2 pastReqs pastAns hfeas
    set hv : v < 2 ^ (m + 1) := lt_of_lt_of_le hv2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    set C := boughtCover pastAns
    set T := treeSubtree m 0 v
    have hcardT : T.card = 1 := by simpa using card_treeSubtree m 0 v hv1 hv2 hk
    obtain ⟨ℓ₀, hT_eq⟩ := Finset.card_eq_one.mp hcardT
    have hcov_eq : (treeSetCoverInst m n hn).coveringSets (treeNode m n hn v hv) = T :=
      coveringSets_treeNode m n hn hk hv1 hv2
    by_cases h0 : (C ∩ T).card = 0
    · have hℓ₀_notC : ℓ₀ ∉ C := by
        intro hmem
        have : ℓ₀ ∈ C ∩ T := Finset.mem_inter.mpr ⟨hmem, by rw [hT_eq]; simp⟩
        have := Finset.card_pos.mpr ⟨ℓ₀, this⟩
        omega
      have hH : treeH α 0 (C ∩ T).card = 1 := by simp [h0, treeH, treeE, treeH1]
      rw [hH, pow_zero, one_mul, ENNReal.ofReal_one, hT_eq, Finset.sum_singleton]
      have hge1 : ∀ ans ∈ (runFrom A O α hα0 hα1 pastReqs
            (treePathFrom m n hn 0 v hv ℓ₀) pastAns).support,
          (1 : ℝ≥0∞) ≤ (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
        intro ans hans
        have hf := hfeas ℓ₀ (by rw [hT_eq]; simp) _ (List.prefix_refl _) ans hans
          (treeNode m n hn v hv) (by simp [treePathFrom])
        obtain ⟨i, hiB, hie⟩ := hf
        have hiT : i ∈ T := by
          rw [← hcov_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩
        have hi_eq : i = ℓ₀ := by rw [hT_eq, Finset.mem_singleton] at hiT; exact hiT
        subst i
        have hmem : ℓ₀ ∈ (boughtCover ans \ C) ∩ T :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiB, hℓ₀_notC⟩, by rw [hT_eq]; simp⟩
        exact_mod_cast Finset.card_pos.mpr ⟨ℓ₀, hmem⟩
      rw [hT_eq] at hge1
      calc (1 : ℝ≥0∞) = ∑' ans, runFrom A O α hα0 hα1 pastReqs
              (treePathFrom m n hn 0 v hv ℓ₀) pastAns ans * 1 := by simp
        _ ≤ _ := by
            refine tsum_le_tsum fun ans => ?_
            by_cases hs : ans ∈ (runFrom A O α hα0 hα1 pastReqs
                (treePathFrom m n hn 0 v hv ℓ₀) pastAns).support
            · exact mul_le_mul_right (hge1 ans hs) _
            · have hzero : runFrom A O α hα0 hα1 pastReqs
                  (treePathFrom m n hn 0 v hv ℓ₀) pastAns ans = 0 := by
                simpa [PMF.mem_support_iff] using hs
              simp [hzero]
    · have hH0 : treeH α 0 (C ∩ T).card = 0 := by
        unfold treeH treeH1
        simp only [h0, ↓reduceIte, zero_add]
        have h1 : (1 : ℝ) ≤ ((C ∩ T).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        exact max_eq_left (by linarith)
      rw [hH0, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  | succ k ih =>
    intro v hk hv1 hv2 pastReqs pastAns hfeas
    set hv : v < 2 ^ (m + 1) := lt_of_lt_of_le hv2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    set e := treeNode m n hn v hv
    set C := boughtCover pastAns
    set T := treeSubtree m (k + 1) v
    set TL := treeSubtree m k (2 * v)
    set TR := treeSubtree m k (2 * v + 1)
    have hT_eq : T = TL ∪ TR := rfl
    have hdisj : Disjoint TL TR := treeSubtree_disjoint m k v
    have hcov_eq : (treeSetCoverInst m n hn).coveringSets e = T :=
      coveringSets_treeNode m n hn hk hv1 hv2
    have hpow1 : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
      have : m - k = (m - (k + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hpow2 : 2 ^ (m - k + 1) = 2 * 2 ^ (m - (k + 1) + 1) := by
      have : m - k + 1 = (m - (k + 1) + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    have hvL1 : 2 ^ (m - k) ≤ 2 * v := by omega
    have hvL2 : 2 * v < 2 ^ (m - k + 1) := by omega
    have hvR1 : 2 ^ (m - k) ≤ 2 * v + 1 := by omega
    have hvR2 : 2 * v + 1 < 2 ^ (m - k + 1) := by omega
    have hvL_lt : 2 * v < 2 ^ (m + 1) :=
      lt_of_lt_of_le hvL2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hvR_lt : 2 * v + 1 < 2 ^ (m + 1) :=
      lt_of_lt_of_le hvR2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hchild_L : ∀ ℓ ∈ TL,
        treePathFrom m n hn (k + 1) v hv ℓ = e :: treePathFrom m n hn k (2 * v) hvL_lt ℓ := by
      intro ℓ hℓ
      simp only [treePathFrom]
      congr 1
      have hdiv : (ℓ.val + 2 ^ m) / 2 ^ k = 2 * v := (mem_treeSubtree_iff m k (2 * v) ℓ).mp hℓ
      have hpf : ∀ (w₁ w₂ : ℕ) (h1 : w₁ < 2 ^ (m + 1)) (h2 : w₂ < 2 ^ (m + 1)),
          w₁ = w₂ → treePathFrom m n hn k w₁ h1 ℓ = treePathFrom m n hn k w₂ h2 ℓ := by
        rintro w₁ _ h1 h2 rfl; rfl
      exact hpf _ _ _ _ hdiv
    have hchild_R : ∀ ℓ ∈ TR,
        treePathFrom m n hn (k + 1) v hv ℓ = e :: treePathFrom m n hn k (2 * v + 1) hvR_lt ℓ := by
      intro ℓ hℓ
      simp only [treePathFrom]
      congr 1
      have hdiv : (ℓ.val + 2 ^ m) / 2 ^ k = 2 * v + 1 :=
        (mem_treeSubtree_iff m k (2 * v + 1) ℓ).mp hℓ
      have hpf : ∀ (w₁ w₂ : ℕ) (h1 : w₁ < 2 ^ (m + 1)) (h2 : w₂ < 2 ^ (m + 1)),
          w₁ = w₂ → treePathFrom m n hn k w₁ h1 ℓ = treePathFrom m n hn k w₂ h2 ℓ := by
        rintro w₁ _ h1 h2 rfl; rfl
      exact hpf _ _ _ _ hdiv
    have hchild_head : ∀ ℓ ∈ T,
        treePathFrom m n hn (k + 1) v hv ℓ = e :: (treePathFrom m n hn (k + 1) v hv ℓ).tail := by
      intro ℓ hℓ
      rcases Finset.mem_union.mp hℓ with hL | hR
      · rw [hchild_L ℓ hL]; rfl
      · rw [hchild_R ℓ hR]; rfl
    -- Relate total new sets in `T` to sets bought at step `e` plus future new sets in child subtree
    have hsplit_card : ∀ (A_step : Finset (Fin (2 ^ m))) (ans : List (Finset (Fin (2 ^ m)))),
        pastAns ++ [A_step] <+: ans → A_step ⊆ T →
        ∀ (Tsub : Finset (Fin (2 ^ m))), Tsub ⊆ T →
        (((A_step \ C).card : ℝ≥0∞) +
          (((boughtCover ans \ boughtCover (pastAns ++ [A_step])) ∩ Tsub).card : ℝ≥0∞)) ≤
          (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
      intro A_step ans hpref hAT Tsub hTsub
      have hCsub : C ⊆ boughtCover (pastAns ++ [A_step]) := by
        rw [boughtCover_append, boughtCover_singleton]; exact Finset.subset_union_left
      have hAsub : A_step ⊆ boughtCover ans := by
        rcases hpref with ⟨tail, rfl⟩
        rw [boughtCover_append, boughtCover_append, boughtCover_singleton]
        intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      have hdisj_parts : Disjoint (A_step \ C)
          ((boughtCover ans \ boughtCover (pastAns ++ [A_step])) ∩ Tsub) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hxA : x ∈ A_step := (Finset.mem_sdiff.mp hx1).1
        have hxnot : x ∉ boughtCover (pastAns ++ [A_step]) :=
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2
        rw [boughtCover_append, boughtCover_singleton] at hxnot
        exact hxnot (Finset.mem_union_right C hxA)
      have hunion_sub : (A_step \ C) ∪
          ((boughtCover ans \ boughtCover (pastAns ++ [A_step])) ∩ Tsub) ⊆
          (boughtCover ans \ C) ∩ T := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_sdiff.mp hx1 with ⟨hxA, hxnC⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hAsub hxA, hxnC⟩, hAT hxA⟩
        · rcases Finset.mem_inter.mp hx2 with ⟨hxs, hxTsub⟩
          rcases Finset.mem_sdiff.mp hxs with ⟨hxB, hxnCA⟩
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hxB, fun hxC => hxnCA (hCsub hxC)⟩, hTsub hxTsub⟩
      have hnat := (Finset.card_union_of_disjoint hdisj_parts).symm.le.trans
        (Finset.card_le_card hunion_sub)
      exact_mod_cast hnat
    -- Child-subtree IH lower bound for any fixed step answer `A_step ⊆ T` supported on both sides
    have hchild_ih : ∀ (A_step : Finset (Fin (2 ^ m))), A_step ⊆ T →
        (∀ ℓ ∈ TL, ∀ pre, pre <+: treePathFrom m n hn k (2 * v)
            (lt_of_lt_of_le hvL2 (Nat.pow_le_pow_right (by norm_num) (by omega))) ℓ →
          ∀ ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e]) pre (pastAns ++ [A_step])).support,
            (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans)) →
        (∀ ℓ ∈ TR, ∀ pre, pre <+: treePathFrom m n hn k (2 * v + 1)
            (lt_of_lt_of_le hvR2 (Nat.pow_le_pow_right (by norm_num) (by omega))) ℓ →
          ∀ ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e]) pre (pastAns ++ [A_step])).support,
            (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans)) →
        ENNReal.ofReal ((2 ^ (k + 1) : ℝ) *
          (((A_step \ C).card : ℝ) +
            (1 / 2 : ℝ) * (treeH α k ((C ∪ A_step) ∩ TL).card +
              treeH α k ((C ∪ A_step) ∩ TR).card))) ≤
        ∑ ℓ ∈ T, ∑' ans,
          runFrom A O α hα0 hα1 (pastReqs ++ [e])
            (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
            (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
      intro A_step hAT hfeasL hfeasR
      have hihL := ih (2 * v) (by omega) hvL1 hvL2 (pastReqs ++ [e]) (pastAns ++ [A_step]) hfeasL
      have hihR := ih (2 * v +
        1) (by omega) hvR1 hvR2 (pastReqs ++ [e]) (pastAns ++ [A_step]) hfeasR
      conv at hihL => lhs; rw [boughtCover_append, boughtCover_singleton]
      conv at hihR => lhs; rw [boughtCover_append, boughtCover_singleton]
      have hcardL : TL.card = 2 ^ k := card_treeSubtree m k (2 * v) hvL1 hvL2 (by omega)
      have hcardR : TR.card = 2 ^ k := card_treeSubtree m k (2 * v + 1) hvR1 hvR2 (by omega)
      have hsumL : ENNReal.ofReal ((2 ^ k : ℝ) * ((A_step \ C).card : ℝ)) +
            ENNReal.ofReal ((2 ^ k : ℝ) * treeH α k ((C ∪ A_step) ∩ TL).card) ≤
          ∑ ℓ ∈ TL, ∑' ans,
            runFrom A O α hα0 hα1 (pastReqs ++ [e])
              (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
              (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
        have htailL : ∀ ℓ ∈ TL, (treePathFrom m n hn (k + 1) v hv ℓ).tail =
            treePathFrom m n hn k (2 * v) hvL_lt ℓ := fun ℓ hℓ => by
          rw [hchild_L ℓ hℓ]; rfl
        calc ENNReal.ofReal ((2 ^ k : ℝ) * ((A_step \ C).card : ℝ)) +
                ENNReal.ofReal ((2 ^ k : ℝ) * treeH α k ((C ∪ A_step) ∩ TL).card)
            ≤ (∑ _ℓ ∈ TL, ((A_step \ C).card : ℝ≥0∞)) +
                ∑ ℓ ∈ TL, ∑' ans,
                  runFrom A O α hα0 hα1 (pastReqs ++ [e])
                    (treePathFrom m n hn k (2 * v) hvL_lt ℓ) (pastAns ++ [A_step]) ans *
                    (((boughtCover ans \ boughtCover (pastAns ++ [A_step])) ∩ TL).card : ℝ≥0∞) := by
              refine add_le_add ?_ hihL
              rw [Finset.sum_const, hcardL, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          _ = ∑ ℓ ∈ TL, ∑' ans,
                runFrom A O α hα0 hα1 (pastReqs ++ [e])
                  (treePathFrom m n hn k (2 * v) hvL_lt ℓ) (pastAns ++ [A_step]) ans *
                  (((A_step \ C).card : ℝ≥0∞) +
                    (((boughtCover ans \ boughtCover (pastAns ++ [A_step])) ∩ TL).card : ℝ≥0∞))
                      := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              simp_rw [mul_add]
              rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ ∑ ℓ ∈ TL, ∑' ans,
                runFrom A O α hα0 hα1 (pastReqs ++ [e])
                  (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
                  (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              rw [htailL ℓ hℓ]
              refine tsum_le_tsum fun ans => ?_
              by_cases hs : ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e])
                  (treePathFrom m n hn k (2 * v) hvL_lt ℓ) (pastAns ++ [A_step])).support
              · have hpref := (length_mem_support_runFrom A O α hα0 hα1 _ _ _ ans hs).2
                exact mul_le_mul_right
                  (hsplit_card A_step ans hpref hAT TL Finset.subset_union_left) _
              · have hzero : runFrom A O α hα0 hα1 (pastReqs ++ [e])
                    (treePathFrom m n hn k (2 * v) hvL_lt ℓ) (pastAns ++ [A_step]) ans = 0 := by
                  simpa [PMF.mem_support_iff] using hs
                simp [hzero]
      have hsumR : ENNReal.ofReal ((2 ^ k : ℝ) * ((A_step \ C).card : ℝ)) +
            ENNReal.ofReal ((2 ^ k : ℝ) * treeH α k ((C ∪ A_step) ∩ TR).card) ≤
          ∑ ℓ ∈ TR, ∑' ans,
            runFrom A O α hα0 hα1 (pastReqs ++ [e])
              (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
              (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
        have htailR : ∀ ℓ ∈ TR, (treePathFrom m n hn (k + 1) v hv ℓ).tail =
            treePathFrom m n hn k (2 * v + 1) hvR_lt ℓ := fun ℓ hℓ => by
          rw [hchild_R ℓ hℓ]; rfl
        calc ENNReal.ofReal ((2 ^ k : ℝ) * ((A_step \ C).card : ℝ)) +
                ENNReal.ofReal ((2 ^ k : ℝ) * treeH α k ((C ∪ A_step) ∩ TR).card)
            ≤ (∑ _ℓ ∈ TR, ((A_step \ C).card : ℝ≥0∞)) +
                ∑ ℓ ∈ TR, ∑' ans,
                  runFrom A O α hα0 hα1 (pastReqs ++ [e])
                    (treePathFrom m n hn k (2 * v + 1) hvR_lt ℓ) (pastAns ++ [A_step]) ans *
                    (((boughtCover ans \ boughtCover (pastAns ++ [A_step])) ∩ TR).card : ℝ≥0∞) := by
              refine add_le_add ?_ hihR
              rw [Finset.sum_const, hcardR, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          _ = ∑ ℓ ∈ TR, ∑' ans,
                runFrom A O α hα0 hα1 (pastReqs ++ [e])
                  (treePathFrom m n hn k (2 * v + 1) hvR_lt ℓ) (pastAns ++ [A_step]) ans *
                  (((A_step \ C).card : ℝ≥0∞) +
                    (((boughtCover ans \ boughtCover (pastAns ++ [A_step])) ∩ TR).card : ℝ≥0∞))
                      := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              simp_rw [mul_add]
              rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ ∑ ℓ ∈ TR, ∑' ans,
                runFrom A O α hα0 hα1 (pastReqs ++ [e])
                  (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
                  (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              rw [htailR ℓ hℓ]
              refine tsum_le_tsum fun ans => ?_
              by_cases hs : ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e])
                  (treePathFrom m n hn k (2 * v + 1) hvR_lt ℓ) (pastAns ++ [A_step])).support
              · have hpref := (length_mem_support_runFrom A O α hα0 hα1 _ _ _ ans hs).2
                exact mul_le_mul_right
                  (hsplit_card A_step ans hpref hAT TR Finset.subset_union_right) _
              · have hzero : runFrom A O α hα0 hα1 (pastReqs ++ [e])
                    (treePathFrom m n hn k (2 * v + 1) hvR_lt ℓ) (pastAns ++ [A_step]) ans = 0 := by
                  simpa [PMF.mem_support_iff] using hs
                simp [hzero]
      rw [hT_eq, Finset.sum_union hdisj]
      refine le_trans ?_ (add_le_add hsumL hsumR)
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (treeH_nonneg hα1 k _)),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (treeH_nonneg hα1 k _)),
        ← ENNReal.ofReal_add
          (add_nonneg (by positivity) (mul_nonneg (by positivity) (treeH_nonneg hα1 k _)))
          (add_nonneg (by positivity) (mul_nonneg (by positivity) (treeH_nonneg hα1 k _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_succ]; ring_nf; exact le_rfl
    -- Now split on whether `e` is already covered by `C` (`(C ∩ T).card > 0` vs `= 0`)
    have hcov_iff : (treeSetCoverInst m n hn).IsCovered C e ↔ (C ∩ T).Nonempty := by
      constructor
      · rintro ⟨i, hiC, hie⟩
        exact ⟨i, Finset.mem_inter.mpr ⟨hiC, hcov_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          hie⟩⟩⟩
      · rintro ⟨i, hi⟩
        have hiC := (Finset.mem_inter.mp hi).1
        have hiT : i ∈ (treeSetCoverInst m n hn).coveringSets e :=
          hcov_eq.symm ▸ (Finset.mem_inter.mp hi).2
        exact ⟨i, hiC, (Finset.mem_filter.mp hiT).2⟩
    by_cases hcov : (treeSetCoverInst m n hn).IsCovered C e
    · -- Covered case: `s = (C ∩ T).card ≥ 1`, lazy algorithm + oracle BOTH output `∅`
      have hneCT : (C ∩ T).Nonempty := hcov_iff.mp hcov
      have hs_eq : (C ∩ T).card = (C ∩ TL).card + (C ∩ TR).card := by
        rw [hT_eq, Finset.inter_union_distrib_left]
        exact Finset.card_union_of_disjoint
          (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
      have hs_pos : 1 ≤ (C ∩ TL).card + (C ∩ TR).card := by
        rw [← hs_eq]; exact Finset.card_pos.mpr hneCT
      have hmix_pure : ∀ futReqs, mixPMF α hα0 hα1 (O.oracleStep pastReqs e futReqs pastAns)
          (A.randStep pastReqs e pastAns) = PMF.pure ∅ := fun futReqs => by
        obtain ⟨hA, hO⟩ := (hlazy pastReqs e futReqs pastAns).1 hcov
        ext x; simp only [mixPMF_apply, hA, hO]
        rw [← add_mul, ← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1)]; simp
      have hstep_eq : ∀ ℓ ∈ T,
          (∑' ans, runFrom A O α hα0 hα1 pastReqs (treePathFrom m n hn (k + 1) v hv ℓ) pastAns ans *
            (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞)) =
          ∑' ans, runFrom A O α hα0 hα1 (pastReqs ++ [e])
            (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [∅]) ans *
            (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
        intro ℓ hℓ
        have hcons : treePathFrom m n hn (k + 1) v hv ℓ =
            e :: (treePathFrom m n hn (k + 1) v hv ℓ).tail := hchild_head ℓ hℓ
        conv_lhs => rw [hcons, runFrom_cons, hmix_pure, tsum_bind_mul_lbsc, tsum_pure_mul_lbsc]
      have hfeasL : ∀ ℓ ∈ TL, ∀ pre, pre <+: treePathFrom m n hn k (2 * v) hvL_lt ℓ →
          ∀ ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e]) pre (pastAns ++ [∅])).support,
            (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans) := by
        intro ℓ hℓ pre hpre ans hans
        have hpre' : e :: pre <+: treePathFrom m n hn (k + 1) v hv ℓ := by
          rw [hchild_L ℓ hℓ]; exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
        have hsup : ans ∈ (runFrom A O α hα0 hα1 pastReqs (e :: pre) pastAns).support := by
          rw [runFrom_cons, hmix_pure, PMF.mem_support_bind_iff]
          exact ⟨∅, by simp, hans⟩
        have hf := hfeas ℓ (Finset.mem_union_left TR hℓ) (e :: pre) hpre' ans hsup
        intro r hr; exact hf r (List.mem_cons_of_mem e hr)
      have hfeasR : ∀ ℓ ∈ TR, ∀ pre, pre <+: treePathFrom m n hn k (2 * v + 1) hvR_lt ℓ →
          ∀ ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e]) pre (pastAns ++ [∅])).support,
            (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans) := by
        intro ℓ hℓ pre hpre ans hans
        have hpre' : e :: pre <+: treePathFrom m n hn (k + 1) v hv ℓ := by
          rw [hchild_R ℓ hℓ]; exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
        have hsup : ans ∈ (runFrom A O α hα0 hα1 pastReqs (e :: pre) pastAns).support := by
          rw [runFrom_cons, hmix_pure, PMF.mem_support_bind_iff]
          exact ⟨∅, by simp, hans⟩
        have hf := hfeas ℓ (Finset.mem_union_right TL hℓ) (e :: pre) hpre' ans hsup
        intro r hr; exact hf r (List.mem_cons_of_mem e hr)
      rw [Finset.sum_congr rfl fun ℓ hℓ => hstep_eq ℓ hℓ]
      refine le_trans ?_ (hchild_ih ∅ (Finset.empty_subset _) hfeasL hfeasR)
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, zero_add, Finset.union_empty]
      rw [hs_eq]
      exact mul_le_mul_of_nonneg_left (treeH_covered_le_avg hα0 hα1 k _ _ hs_pos) (by positivity)
    · -- Uncovered case: `C ∩ T = ∅`, oracle pays `≥ 1`, random buys `A_step ⊆ T`
      have hCT0 : (C ∩ T).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact hcov (hcov_iff.mpr ⟨x, hx⟩)
      have hdisjCT : Disjoint C T := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp hCT0)
      have hH_eq : treeH α (k + 1) (C ∩ T).card = treeE α (k + 1) := by simp [hCT0, treeH]
      rw [hH_eq]
      have hcardT : T.card = 2 ^ (k + 1) := card_treeSubtree m (k + 1) v hv1 hv2 hk
      -- Decompose each leaf's expectation into `α * oracle + (1 - α) * random`
      have hdecomp : ∀ ℓ ∈ T,
          (∑' ans, runFrom A O α hα0 hα1 pastReqs (treePathFrom m n hn (k + 1) v hv ℓ) pastAns ans *
            (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞)) =
          ENNReal.ofReal α *
            (∑' A_step, O.oracleStep pastReqs e (treePathFrom m n hn (k +
              1) v hv ℓ).tail pastAns A_step *
              ∑' ans, runFrom A O α hα0 hα1 (pastReqs ++ [e])
                (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
                (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞)) +
          ENNReal.ofReal (1 - α) *
            (∑' A_step, A.randStep pastReqs e pastAns A_step *
              ∑' ans, runFrom A O α hα0 hα1 (pastReqs ++ [e])
                (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
                (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞)) := by
        intro ℓ hℓ
        have hcons : treePathFrom m n hn (k + 1) v hv ℓ =
            e :: (treePathFrom m n hn (k + 1) v hv ℓ).tail := hchild_head ℓ hℓ
        conv_lhs => rw [hcons, runFrom_cons, tsum_bind_mul_lbsc, tsum_mixPMF_mul]
      rw [Finset.sum_congr rfl fun ℓ hℓ => hdecomp ℓ hℓ, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      -- Bound 1: Oracle part ≥ `ENNReal.ofReal α * 2^(k + 1)` (every feasible trajectory covers
      -- `e`)
      have horc_ge : ENNReal.ofReal α * (2 ^ (k + 1) : ℝ≥0∞) ≤
          ENNReal.ofReal α * ∑ ℓ ∈ T,
            ∑' A_step, O.oracleStep pastReqs e (treePathFrom m n hn (k +
              1) v hv ℓ).tail pastAns A_step *
              ∑' ans, runFrom A O α hα0 hα1 (pastReqs ++ [e])
                (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
                (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
        rcases eq_or_lt_of_le hα0 with rfl | hαpos
        · simp
        · refine mul_le_mul_right ?_ _
          rw [show (2 ^ (k + 1) : ℝ≥0∞) = ∑ _ℓ ∈ T, (1 : ℝ≥0∞) by
            rw [Finset.sum_const, hcardT, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]]
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hcons : treePathFrom m n hn (k + 1) v hv ℓ =
              e :: (treePathFrom m n hn (k + 1) v hv ℓ).tail := hchild_head ℓ hℓ
          calc (1 : ℝ≥0∞) = ∑' A_step, O.oracleStep pastReqs e
                  (treePathFrom m n hn (k + 1) v hv ℓ).tail pastAns A_step *
                  ∑' ans, runFrom A O α hα0 hα1 (pastReqs ++ [e])
                    (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans * 1 := by
                simp only [mul_one, PMF.tsum_coe]
            _ ≤ _ := by
                refine tsum_le_tsum fun A_step => ?_
                by_cases hA : A_step ∈ (O.oracleStep pastReqs e
                    (treePathFrom m n hn (k + 1) v hv ℓ).tail pastAns).support
                · refine mul_le_mul_right (tsum_le_tsum fun ans => ?_) _
                  by_cases hans : ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e])
                      (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step])).support
                  · have hsup : ans ∈ (runFrom A O α hα0 hα1 pastReqs
                        (treePathFrom m n hn (k + 1) v hv ℓ) pastAns).support := by
                      rw [hcons, runFrom_cons, PMF.mem_support_bind_iff]
                      refine ⟨A_step, ?_, hans⟩
                      rw [PMF.mem_support_iff, mixPMF_apply]
                      have h1 : ENNReal.ofReal α ≠ 0 := by
                        simp [ENNReal.ofReal_eq_zero, not_le.mpr hαpos]
                      have h2 : O.oracleStep pastReqs e
                          (treePathFrom m n hn (k + 1) v hv ℓ).tail pastAns A_step ≠ 0 :=
                        (PMF.mem_support_iff _ _).mp hA
                      intro hsum0
                      have := (add_eq_zero.mp hsum0).1
                      exact (mul_ne_zero h1 h2) this
                    have hf := hfeas ℓ hℓ _ (List.prefix_refl _) ans hsup e
                      (by rw [hcons]; exact List.mem_cons_self)
                    obtain ⟨i, hiB, hie⟩ := hf
                    have hiT : i ∈ T := hcov_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩
                    have hinC : i ∉ C := Finset.disjoint_right.mp hdisjCT hiT
                    have hge1 : (1 : ℝ≥0∞) ≤ (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
                      exact_mod_cast Finset.card_pos.mpr
                        ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiB, hinC⟩, hiT⟩⟩
                    exact mul_le_mul_right hge1 _
                  · have h0 : runFrom A O α hα0 hα1 (pastReqs ++ [e])
                        (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans =
                          0 := by
                      simpa [PMF.mem_support_iff] using hans
                    simp [h0]
                · have h0 : O.oracleStep pastReqs e
                      (treePathFrom m n hn (k + 1) v hv ℓ).tail pastAns A_step = 0 := by
                    simpa [PMF.mem_support_iff] using hA
                  simp [h0]
      -- Bound 2: Random part ≥ `ENNReal.ofReal (1 - α) * ENNReal.ofReal (2^(k + 1) * (1 + treeH1 α
      -- (k + 1)))`
      have hrand_ge : ENNReal.ofReal (1 - α) *
            ENNReal.ofReal ((2 ^ (k + 1) : ℝ) * (1 + treeH1 α (k + 1))) ≤
          ENNReal.ofReal (1 - α) * ∑ ℓ ∈ T,
            ∑' A_step, A.randStep pastReqs e pastAns A_step *
              ∑' ans, runFrom A O α hα0 hα1 (pastReqs ++ [e])
                (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
                (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
        rcases eq_or_lt_of_le hα1 with rfl | hαlt1
        · simp
        · refine mul_le_mul_right ?_ _
          have hswap : ∀ (s : Finset (Fin (2 ^ m))) (f : Fin (2 ^ m) → Finset (Fin (2 ^ m)) → ℝ≥0∞),
              (∑ ℓ ∈ s, ∑' A_step, f ℓ A_step) = ∑' A_step, ∑ ℓ ∈ s, f ℓ A_step := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ihs => simp only [Finset.sum_insert hx, tsum_add, ihs]
          rw [hswap]
          calc ENNReal.ofReal ((2 ^ (k + 1) : ℝ) * (1 + treeH1 α (k + 1)))
              = ∑' A_step, A.randStep pastReqs e pastAns A_step *
                  ENNReal.ofReal ((2 ^ (k + 1) : ℝ) * (1 + treeH1 α (k + 1))) := by
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ ∑' A_step, ∑ ℓ ∈ T, A.randStep pastReqs e pastAns A_step *
                  ∑' ans, runFrom A O α hα0 hα1 (pastReqs ++ [e])
                    (treePathFrom m n hn (k + 1) v hv ℓ).tail (pastAns ++ [A_step]) ans *
                    (((boughtCover ans \ C) ∩ T).card : ℝ≥0∞) := by
                refine tsum_le_tsum fun A_step => ?_
                rw [← Finset.mul_sum]
                by_cases hA : A_step ∈ (A.randStep pastReqs e pastAns).support
                · refine mul_le_mul_right ?_ _
                  have hAT : A_step ⊆ T :=
                    hcov_eq ▸ (hlazy pastReqs e [] pastAns).2 hcov |>.1 A_step hA
                  have hfeasL : ∀ ℓ ∈ TL, ∀ pre, pre <+: treePathFrom m n hn k (2 * v) hvL_lt ℓ →
                      ∀ ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e]) pre
                          (pastAns ++ [A_step])).support,
                        (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans) := by
                    intro ℓ hℓ pre hpre ans hans
                    have hpre' : e :: pre <+: treePathFrom m n hn (k + 1) v hv ℓ := by
                      rw [hchild_L ℓ hℓ]; exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
                    have hsup :
                        ans ∈ (runFrom A O α hα0 hα1 pastReqs (e :: pre) pastAns).support := by
                      rw [runFrom_cons, PMF.mem_support_bind_iff]
                      refine ⟨A_step, ?_, hans⟩
                      rw [PMF.mem_support_iff, mixPMF_apply]
                      have h1 : ENNReal.ofReal (1 - α) ≠ 0 := by
                        simp [ENNReal.ofReal_eq_zero, not_le.mpr (sub_pos.mpr hαlt1)]
                      have h2 : A.randStep pastReqs e pastAns A_step ≠ 0 :=
                        (PMF.mem_support_iff _ _).mp hA
                      intro hsum0; exact (mul_ne_zero h1 h2) (add_eq_zero.mp hsum0).2
                    have hf := hfeas ℓ (Finset.mem_union_left TR hℓ) (e :: pre) hpre' ans hsup
                    intro r hr; exact hf r (List.mem_cons_of_mem e hr)
                  have hfeasR : ∀ ℓ ∈ TR, ∀ pre, pre <+: treePathFrom m n hn k (2 * v +
                    1) hvR_lt ℓ →
                      ∀ ans ∈ (runFrom A O α hα0 hα1 (pastReqs ++ [e]) pre
                          (pastAns ++ [A_step])).support,
                        (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans) := by
                    intro ℓ hℓ pre hpre ans hans
                    have hpre' : e :: pre <+: treePathFrom m n hn (k + 1) v hv ℓ := by
                      rw [hchild_R ℓ hℓ]; exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
                    have hsup :
                        ans ∈ (runFrom A O α hα0 hα1 pastReqs (e :: pre) pastAns).support := by
                      rw [runFrom_cons, PMF.mem_support_bind_iff]
                      refine ⟨A_step, ?_, hans⟩
                      rw [PMF.mem_support_iff, mixPMF_apply]
                      have h1 : ENNReal.ofReal (1 - α) ≠ 0 := by
                        simp [ENNReal.ofReal_eq_zero, not_le.mpr (sub_pos.mpr hαlt1)]
                      have h2 : A.randStep pastReqs e pastAns A_step ≠ 0 :=
                        (PMF.mem_support_iff _ _).mp hA
                      intro hsum0; exact (mul_ne_zero h1 h2) (add_eq_zero.mp hsum0).2
                    have hf := hfeas ℓ (Finset.mem_union_right TL hℓ) (e :: pre) hpre' ans hsup
                    intro r hr; exact hf r (List.mem_cons_of_mem e hr)
                  refine le_trans ?_ (hchild_ih A_step hAT hfeasL hfeasR)
                  refine ENNReal.ofReal_le_ofReal ?_
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hAsdiff : A_step \ C = A_step := (hdisjCT.mono_right hAT).symm.sdiff_eq_left
                  have hCL : (C ∪ A_step) ∩ TL = A_step ∩ TL := by
                    rw [Finset.union_inter_distrib_right,
                      Finset.disjoint_iff_inter_eq_empty.mp
                        (hdisjCT.mono_right Finset.subset_union_left),
                      Finset.empty_union]
                  have hCR : (C ∪ A_step) ∩ TR = A_step ∩ TR := by
                    rw [Finset.union_inter_distrib_right,
                      Finset.disjoint_iff_inter_eq_empty.mp
                        (hdisjCT.mono_right Finset.subset_union_right),
                      Finset.empty_union]
                  have hAcard : A_step.card = (A_step ∩ TL).card + (A_step ∩ TR).card := by
                    have hEq : A_step = (A_step ∩ TL) ∪ (A_step ∩ TR) := by
                      rw [← Finset.inter_union_distrib_left, ← hT_eq,
                        Finset.inter_eq_left.mpr hAT]
                    conv_lhs => rw [hEq]
                    exact Finset.card_union_of_disjoint
                      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
                  have hA_ne : 1 ≤ A_step.card := by
                    obtain ⟨ℓ₀, hℓ₀⟩ : T.Nonempty := Finset.card_pos.mp (by rw [hcardT]; positivity)
                    have hpre1 : [e] <+: treePathFrom m n hn (k + 1) v hv ℓ₀ := by
                      rw [hchild_head ℓ₀ hℓ₀]; exact List.cons_prefix_cons.mpr ⟨rfl,
                        List.nil_prefix⟩
                    have hsup1 : pastAns ++ [A_step] ∈
                        (runFrom A O α hα0 hα1 pastReqs [e] pastAns).support := by
                      rw [runFrom_cons, PMF.mem_support_bind_iff]
                      refine ⟨A_step, ?_, by simp [runFrom_nil]⟩
                      rw [PMF.mem_support_iff, mixPMF_apply]
                      have h1 : ENNReal.ofReal (1 - α) ≠ 0 := by
                        simp [ENNReal.ofReal_eq_zero, not_le.mpr (sub_pos.mpr hαlt1)]
                      have h2 : A.randStep pastReqs e pastAns A_step ≠ 0 :=
                        (PMF.mem_support_iff _ _).mp hA
                      intro hsum0; exact (mul_ne_zero h1 h2) (add_eq_zero.mp hsum0).2
                    have hf1 := hfeas ℓ₀ hℓ₀ [e] hpre1 (pastAns ++ [A_step]) hsup1 e
                      List.mem_cons_self
                    rw [boughtCover_append, boughtCover_singleton] at hf1
                    obtain ⟨i, hiCA, hie⟩ := hf1
                    have hiT : i ∈ T := hcov_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩
                    have hinC : i ∉ C := Finset.disjoint_right.mp hdisjCT hiT
                    have hiA : i ∈ A_step := (Finset.mem_union.mp hiCA).resolve_left hinC
                    exact Finset.card_pos.mpr ⟨i, hiA⟩
                  rw [hAsdiff, hCL, hCR, hAcard]
                  exact treeH_uncovered_rand_ge hα0 hα1 k _ _ (by omega)
                · have h0 : A.randStep pastReqs e pastAns A_step = 0 := by
                    simpa [PMF.mem_support_iff] using hA
                  simp [h0]
      refine le_trans ?_ (add_le_add horc_ge hrand_ge)
      rw [show (2 ^ (k + 1) : ℝ≥0∞) = ENNReal.ofReal (2 ^ (k + 1) : ℝ) by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hα1),
        ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (sub_nonneg.mpr hα1)
            (mul_nonneg (by positivity) (by linarith [treeH1_nonneg hα1 (k + 1)])))]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold treeE treeH1
      have : α * (2 ^ (k + 1) : ℝ) +
          (1 - α) * ((2 ^ (k + 1) : ℝ) * (1 + ((1 / 2 : ℝ) + (1 - α / 2) * treeH1 α k))) =
          (2 ^ (k + 1) : ℝ) * (1 + (1 - α) * ((1 / 2 : ℝ) + (1 - α / 2) * treeH1 α k)) := by ring
      linarith

/-! ### Analytic lower bound on `treeE α m` and Theorem `thm:lb_setn` -/

private theorem treeH1_antitone {α₁ α₂ : ℝ} (h1 : α₁ ≤ α₂) (h2 : α₂ ≤ 1) :
    ∀ k, treeH1 α₂ k ≤ treeH1 α₁ k
  | 0 => le_rfl
  | k + 1 => by
    unfold treeH1
    have ih := treeH1_antitone h1 h2 k
    have hnn := treeH1_nonneg h2 k
    nlinarith

private theorem treeE_antitone {α₁ α₂ : ℝ} (h1 : α₁ ≤ α₂) (h2 : α₂ ≤ 1) (m : ℕ) :
    treeE α₂ m ≤ treeE α₁ m := by
  unfold treeE
  have hh := treeH1_antitone h1 h2 m
  have hnn := treeH1_nonneg h2 m
  nlinarith

private theorem treeH1_closed_form {α : ℝ} (hα : 0 < α) :
    ∀ k, treeH1 α k = (1 - (1 - α / 2) ^ k) / α
  | 0 => by simp [treeH1]
  | k + 1 => by
    unfold treeH1
    rw [treeH1_closed_form hα k, pow_succ]
    field_simp [hα.ne']
    ring

private theorem treeE_closed_form {α : ℝ} (hα : 0 < α) (m : ℕ) :
    treeE α m = 1 / α - (1 / α - 1) * (1 - α / 2) ^ m := by
  unfold treeE
  rw [treeH1_closed_form hα m]
  field_simp [hα.ne']
  ring

private theorem treeE_ge_inv_two_alpha {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαlb : 1 / (((m + 2 : ℕ) : ℝ) * Real.log 2) ≤ α) :
    1 / (2 * α) ≤ treeE α m := by
  rw [treeE_closed_form hα0 m]
  set x : ℝ := (m : ℝ) * α / 2
  have hx0 : 0 ≤ x := by positivity
  have h1a : 0 ≤ 1 - α / 2 := by linarith
  have hexp_step : 1 - α / 2 ≤ Real.exp (-α / 2) := by
    have := Real.add_one_le_exp (-α / 2); linarith
  have hpow_le : (1 - α / 2) ^ m ≤ Real.exp (-x) := by
    calc (1 - α / 2) ^ m ≤ (Real.exp (-α / 2)) ^ m := pow_le_pow_left₀ h1a hexp_step m
      _ = Real.exp ((m : ℝ) * (-α / 2)) := (Real.exp_nat_mul (-α / 2) m).symm
      _ = Real.exp (-x) := by congr 1; dsimp only [x]; ring
  have hcoeff : 0 ≤ 1 / α - 1 := by
    have : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
    linarith
  have hE_ge : 1 / α - (1 / α - 1) * Real.exp (-x) ≤
      1 / α - (1 / α - 1) * (1 - α / 2) ^ m := by
    nlinarith [mul_le_mul_of_nonneg_left hpow_le hcoeff]
  refine le_trans ?_ hE_ge
  have hL_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_lt : Real.log 2 < 6932 / 10000 :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  have hL_inv : (1442 / 1000 : ℝ) ≤ 1 / Real.log 2 := by
    rw [le_div_iff₀ hL_pos]; linarith
  have hM2_pos : 0 < ((m + 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hprod_ge : 1 ≤ ((m + 2 : ℕ) : ℝ) * Real.log 2 * α := by
    have := (div_le_iff₀ hM2_pos).mp hαlb; linarith
  have h2xa : 1 / Real.log 2 ≤ 2 * x + 2 * α := by
    rw [div_le_iff₀ hL_pos]
    have hMcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [hMcast] at hprod_ge
    have h2x : 2 * x = (m : ℝ) * α := by dsimp only [x]; ring
    nlinarith
  have htaylor : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hsum
    norm_num at hsum
    linarith
  have hpoly : 2 - 1 / Real.log 2 + 2 * x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    have hsq : 0 ≤ (x - 73 / 100) ^ 2 := sq_nonneg _
    have hcub : 0 ≤ x * (x - 73 / 100) ^ 2 := mul_nonneg hx0 hsq
    nlinarith [hL_inv]
  have hkey : 2 * (1 - α) ≤ Real.exp x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul : 2 * (1 - α) * Real.exp (-x) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hkey (Real.exp_pos (-x)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  have hdiv : (1 - α) * Real.exp (-x) ≤ 1 / 2 := by linarith
  have hdiv2 : (1 / α - 1) * Real.exp (-x) ≤ 1 / (2 * α) := by
    have hEq : (1 / α - 1) * Real.exp (-x) = ((1 - α) * Real.exp (-x)) / α := by
      field_simp [hα0.ne']
    rw [hEq, show (1 : ℝ) / (2 * α) = (1 / 2) / α by ring]
    exact div_le_div_of_nonneg_right hdiv hα0.le
  have : 1 / α - 1 / (2 * α) = 1 / (2 * α) := by field_simp [hα0.ne']; ring
  linarith

/-- Analytic lower bound: for every depth `m ≥ 1` and `0 ≤ α ≤ 1`,
`min ((1 / 2) * (m + 2) * Real.log 2) (1 / (2 * α)) ≤ treeE α m` in `ℝ≥0∞`. -/
theorem treeE_ge_min_log_inv_alpha {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min (ENNReal.ofReal ((1 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ) * Real.log 2))
        (1 / (2 * ENNReal.ofReal α)) ≤
      ENNReal.ofReal (treeE α m) := by
  have hL_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_gt : (693 / 1000 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  set α₀ : ℝ := 1 / (((m + 2 : ℕ) : ℝ) * Real.log 2)
  have hM2_ge3 : (3 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 2 by omega)
  have hM2L_gt1 : 1 < ((m + 2 : ℕ) : ℝ) * Real.log 2 := by nlinarith
  have hα0_pos : 0 < α₀ := by positivity
  have hα0_le1 : α₀ ≤ 1 := (div_le_one (by linarith)).mpr hM2L_gt1.le
  by_cases hle : α₀ ≤ α
  · have hα_pos : 0 < α := lt_of_lt_of_le hα0_pos hle
    have hE := treeE_ge_inv_two_alpha hm hα_pos hα1 hle
    refine (min_le_right _ _).trans ?_
    have hinv : (1 : ℝ≥0∞) / (2 * ENNReal.ofReal α) = ENNReal.ofReal (1 / (2 * α)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [hinv]
    exact ENNReal.ofReal_le_ofReal hE
  · push Not at hle
    have hE0 : 1 / (2 * α₀) ≤ treeE α₀ m := treeE_ge_inv_two_alpha hm hα0_pos hα0_le1 le_rfl
    have hanti : treeE α₀ m ≤ treeE α m := treeE_antitone hle.le hα0_le1 m
    have hEq : 1 / (2 * α₀) = (1 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ) * Real.log 2 := by
      dsimp only [α₀]; field_simp [hM2L_gt1.ne']
    refine (min_le_left _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith

private theorem optCost_prefix_treePath_le_one (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n)
    (ℓ : Fin (2 ^ m)) {pre : List (Fin n)}
    (hpre : pre <+: treePathFrom m n hn m 1 (by
      have : 2 ≤ 2 ^ (m + 1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
      omega) ℓ) :
    (setCoverGame (treeSetCoverInst m n hn)).optCost pre ≤ 1 := by
  rw [setCoverGame_optCost_eq]
  have hhv : 1 < 2 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have hfeas_full := treePathFrom_covered_by_leaf m n hn m 1 hhv ℓ le_rfl (by
    have h1 := ℓ.isLt
    exact Nat.div_eq_of_lt_le (by omega)
      (by rw [show (1 + 1) * 2 ^ m = 2 ^ m + 2 ^ m by ring]; omega))
  have hfeas : (treeSetCoverInst m n hn).IsFeasibleCover pre {ℓ} :=
    fun e he => hfeas_full e (hpre.subset he)
  have hle := ((treeSetCoverInst m n hn).optCover_spec pre).2 {ℓ} hfeas
  simpa using (Nat.cast_le.mpr hle : ((_ : ℕ) : ℝ≥0∞) ≤ (({ℓ} : Finset (Fin (2 ^ m))).card : ℝ≥0∞))

private theorem tree_strict_lb_core (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n)
    (A : PMFRIAAlg (Fin n) (Finset (Fin (2 ^ m)))) (O : PMFOracle (Fin n) (Finset (Fin (2 ^ m))))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {c : ℝ≥0∞}
    (hlazy : IsLazySetCoverRIA (treeSetCoverInst m n hn) A O)
    (hcomp : IsStrictlyCompetitive (setCoverGame (treeSetCoverInst m n hn)) A O α hα0 hα1 c) :
    ENNReal.ofReal (treeE α m) ≤ c := by
  by_cases hc : c = ⊤
  · subst hc; exact le_top
  have hhv : 1 < 2 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have hfeas : ∀ ℓ ∈ treeSubtree m m 1,
      ∀ pre, pre <+: treePathFrom m n hn m 1 hhv ℓ →
        ∀ ans ∈ (runFrom A O α hα0 hα1 [] pre []).support,
          (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans) := by
    intro ℓ _ pre hpre ans hans
    by_contra hnot
    have hlt : expectedCost (setCoverGame (treeSetCoverInst m n hn)) A O α hα0 hα1 pre < ⊤ := by
      calc expectedCost (setCoverGame (treeSetCoverInst m n hn)) A O α hα0 hα1 pre
          ≤ c * (setCoverGame (treeSetCoverInst m n hn)).optCost pre := hcomp pre
        _ ≤ c * 1 := mul_le_mul_right (optCost_prefix_treePath_le_one m n hn ℓ hpre) c
        _ = c := mul_one c
        _ < ⊤ := lt_top_iff_ne_top.mpr hc
    have hpos : runDist A O α hα0 hα1 pre ans ≠ 0 := by
      rw [runDist_eq_runFrom]; exact (PMF.mem_support_iff _ _).mp hans
    have htop : expectedCost (setCoverGame (treeSetCoverInst m n hn)) A O α hα0 hα1 pre = ⊤ := by
      rw [expectedCost_eq_tsum, eq_top_iff]
      calc (⊤ : ℝ≥0∞) = runDist A O α hα0 hα1 pre ans * ⊤ := (ENNReal.mul_top hpos).symm
        _ = runDist A O α hα0 hα1 pre ans *
              (setCoverGame (treeSetCoverInst m n hn)).cost pre ans := by
            rw [setCoverGame_cost_of_not_feasible _ hnot]
        _ ≤ ∑' x, runDist A O α hα0 hα1 pre x *
              (setCoverGame (treeSetCoverInst m n hn)).cost pre x :=
            le_tsum (fun x => runDist A O α hα0 hα1 pre x *
              (setCoverGame (treeSetCoverInst m n hn)).cost pre x) ans
    exact hlt.ne htop
  have htree := tree_subtree_avg_sdiff_ge m n hn A O hlazy hα0 hα1 m 1 le_rfl (by simp) (by simp)
    [] [] hfeas
  have hroot : treeSubtree m m 1 = Finset.univ := treeSubtree_root m
  have hbc0 : boughtCover ([] : List (Finset (Fin (2 ^ m)))) = ∅ := rfl
  rw [hbc0] at htree
  simp only [Finset.card_empty, treeH, ↓reduceIte, Finset.sdiff_empty,
    hroot, Finset.inter_univ] at htree
  have hsum_le : (∑ ℓ : Fin (2 ^ m), ∑' ans,
        runFrom A O α hα0 hα1 [] (treePathFrom m n hn m 1 hhv ℓ) [] ans *
          ((boughtCover ans).card : ℝ≥0∞)) ≤
      (2 ^ m : ℝ≥0∞) * c := by
    calc (∑ ℓ : Fin (2 ^ m), ∑' ans,
            runFrom A O α hα0 hα1 [] (treePathFrom m n hn m 1 hhv ℓ) [] ans *
              ((boughtCover ans).card : ℝ≥0∞))
        ≤ ∑ ℓ : Fin (2 ^ m), expectedCost (setCoverGame (treeSetCoverInst m n hn)) A O α hα0 hα1
            (treePathFrom m n hn m 1 hhv ℓ) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [expectedCost_eq_tsum, runDist_eq_runFrom]
          refine tsum_le_tsum fun ans =>
            mul_le_mul_right (card_boughtCover_le_setCoverGame_cost _ _ _) _
      _ ≤ ∑ _ℓ : Fin (2 ^ m), c := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          calc expectedCost (setCoverGame (treeSetCoverInst m n hn)) A O α hα0 hα1
                (treePathFrom m n hn m 1 hhv ℓ)
              ≤ c * (setCoverGame (treeSetCoverInst m n hn)).optCost
                  (treePathFrom m n hn m 1 hhv ℓ) := hcomp _
            _ ≤ c * 1 := mul_le_mul_right (optCost_treePath_le_one m n hn ℓ) c
            _ = c := mul_one c
      _ = (2 ^ m : ℝ≥0∞) * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
  have hboth := htree.trans hsum_le
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat] at hboth
  have h2m_ne0 : (2 ^ m : ℝ≥0∞) ≠ 0 := by positivity
  have h2m_top : (2 ^ m : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  exact (ENNReal.mul_le_mul_iff_right h2m_ne0 h2m_top).mp hboth

/-- **Theorem `thm:lb_setn` (`main.tex:831-835`)**: For every universe size `n ≥ 1` and infusion
parameter `0 ≤ α ≤ 1`, there exists an `n`-element set cover instance `inst` on `Fin n` such that
every lazy, randomness-oblivious algorithm (`PMFRIAAlg` + `PMFOracle`) that is strictly
`c`-competitive (`b = 0`) in `setCoverGame inst` satisfies
`min ((1 / 2) * Real.log n) (1 / (2 * α)) ≤ c`. -/
theorem setCover_strict_lower_bound {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (m : ℕ) (hmn : 2 ^ (m + 1) - 1 ≤ n),
      ∀ (A : PMFRIAAlg (Fin n) (Finset (Fin (2 ^ m))))
        (O : PMFOracle (Fin n) (Finset (Fin (2 ^ m)))) (c : ℝ≥0∞),
        IsLazySetCoverRIA (treeSetCoverInst m n hmn) A O →
        IsStrictlyCompetitive (setCoverGame (treeSetCoverInst m n hmn)) A O α hα0 hα1 c →
        min (ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (n : ℝ)))
          (1 / (2 * ENNReal.ofReal α)) ≤ c := by
  by_cases hn3 : n < 3
  · refine ⟨0, by omega, fun A O c hlazy hcomp => ?_⟩
    have hE := tree_strict_lb_core 0 n (by omega) A O hα0 hα1 hlazy hcomp
    have hE1 : treeE α 0 = 1 := by simp [treeE, treeH1]
    rw [hE1, ENNReal.ofReal_one] at hE
    refine (min_le_left _ _).trans (le_trans ?_ hE)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnle2 : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log 2 :=
      Real.log_le_log (by exact_mod_cast hn) hnle2
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  · push Not at hn3
    set m : ℕ := Nat.log 2 (n + 1) - 1
    have hlog_ge2 : 2 ≤ Nat.log 2 (n + 1) := by
      have : 2 ^ 2 ≤ n + 1 := by omega
      exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr this
    have hm1 : 1 ≤ m := by omega
    have hm_succ : m + 1 = Nat.log 2 (n + 1) := by omega
    have hmn : 2 ^ (m + 1) - 1 ≤ n := by
      have hpow : 2 ^ (m + 1) ≤ n + 1 := by
        rw [hm_succ]; exact Nat.pow_log_le_self 2 (by omega)
      omega
    have hn_lt : (n : ℝ) ≤ (2 ^ (m + 2) : ℝ) := by
      have hlt : n + 1 < 2 ^ (m + 2) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)
        rwa [← hm_succ] at this
      exact_mod_cast (show n ≤ 2 ^ (m + 2) by omega)
    refine ⟨m, hmn, fun A O c hlazy hcomp => ?_⟩
    have hE := tree_strict_lb_core m n hmn A O hα0 hα1 hlazy hcomp
    have hlog_le : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
        (1 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 2)) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hn_lt)
      rw [Real.log_pow] at h1
      linarith
    have hmin_le :
        min (ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (n : ℝ))) (1 / (2 * ENNReal.ofReal α)) ≤
        min (ENNReal.ofReal ((1 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ) * Real.log 2))
            (1 / (2 * ENNReal.ofReal α)) :=
      min_le_min_right _ (ENNReal.ofReal_le_ofReal hlog_le)
    exact hmin_le.trans ((treeE_ge_min_log_inv_alpha hm1 hα0 hα1).trans hE)

/-- Root-to-leaf descending request sequence of length `m + 1` in `treeSetCoverInst m n hn`. -/
def treeRootPath (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n) (ℓ : Fin (2 ^ m)) : List (Fin n) :=
  treePathFrom m n hn m 1 (by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega) ℓ

/-- Every root-to-leaf path `treeRootPath m n hn ℓ` is nonempty. -/
theorem treeRootPath_ne_nil (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n) (ℓ : Fin (2 ^ m)) :
    treeRootPath m n hn ℓ ≠ [] := by
  unfold treeRootPath
  cases m <;> simp [treePathFrom]

/-- Every root-to-leaf path `treeRootPath m n hn ℓ` is feasibly covered by the single set `{ℓ}`. -/
theorem treeRootPath_covered_by_leaf (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n) (ℓ : Fin (2 ^ m)) :
    (treeSetCoverInst m n hn).IsFeasibleCover (treeRootPath m n hn ℓ) {ℓ} :=
  treePathFrom_covered_by_leaf m n hn m 1 _ ℓ le_rfl (by
    have h1 := ℓ.isLt
    exact Nat.div_eq_of_lt_le (by omega)
      (by rw [show (1 + 1) * 2 ^ m = 2 ^ m + 2 ^ m by ring]; omega))

/-- Single-tree average bought-sets lower bound: any lazy randomness-oblivious algorithm `(A, O)`
on `treeSetCoverInst m n hn` that is feasible on all prefixes of root-to-leaf paths buys at least
`treeE α m` sets on average over the `2 ^ m` leaves. -/
theorem tree_avg_bought_ge_treeE (m n : ℕ) (hn : 2 ^ (m + 1) - 1 ≤ n)
    (A : PMFRIAAlg (Fin n) (Finset (Fin (2 ^ m)))) (O : PMFOracle (Fin n) (Finset (Fin (2 ^ m))))
    (hlazy : IsLazySetCoverRIA (treeSetCoverInst m n hn) A O)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hfeas : ∀ ℓ : Fin (2 ^ m), ∀ pre, pre <+: treeRootPath m n hn ℓ →
      ∀ ans ∈ (runDist A O α hα0 hα1 pre).support,
        (treeSetCoverInst m n hn).IsFeasibleCover pre (boughtCover ans)) :
    (2 ^ m : ℝ≥0∞) * ENNReal.ofReal (treeE α m) ≤
    ∑ ℓ : Fin (2 ^ m), ∑' ans,
      runDist A O α hα0 hα1 (treeRootPath m n hn ℓ) ans * ((boughtCover ans).card : ℝ≥0∞) := by
  have htree := tree_subtree_avg_sdiff_ge m n hn A O hlazy hα0 hα1 m 1 le_rfl (by simp) (by simp)
    [] [] (fun ℓ _ pre hpre ans hans => by
      have hsup : ans ∈ (runDist A O α hα0 hα1 pre).support := by rwa [runDist_eq_runFrom]
      exact hfeas ℓ pre hpre ans hsup)
  have hroot : treeSubtree m m 1 = Finset.univ := treeSubtree_root m
  have hbc0 : boughtCover ([] : List (Finset (Fin (2 ^ m)))) = ∅ := rfl
  rw [hbc0] at htree
  simp only [Finset.card_empty, treeH, ↓reduceIte, Finset.sdiff_empty,
    hroot, Finset.inter_univ] at htree
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat] at htree
  simpa only [runDist_eq_runFrom, treeRootPath] using htree

/-- Corollary of `setCover_strict_lower_bound` (`thm:lb_setn`) specialized to bit-buffer RIA
algorithms `BitBufferRIAAlg` + `BitBufferOracle`. -/
theorem setCover_strict_lower_bound_bitBuffer {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (m : ℕ) (hmn : 2 ^ (m + 1) - 1 ≤ n),
      ∀ (A : BitBufferRIAAlg (Fin n) (Finset (Fin (2 ^ m))))
        (O : BitBufferOracle (Fin n) (Finset (Fin (2 ^ m))) A.bufLen) (c : ℝ≥0∞),
        IsLazySetCoverRIA (treeSetCoverInst m n hmn) A.toPMF (O.toPMF A) →
        A.IsStrictlyCompetitive (setCoverGame (treeSetCoverInst m n hmn)) O α hα0 hα1 c →
        min (ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (n : ℝ)))
          (1 / (2 * ENNReal.ofReal α)) ≤ c := by
  obtain ⟨m, hmn, h⟩ := setCover_strict_lower_bound hn hα0 hα1
  exact ⟨m, hmn, fun A O c hlazy hcomp => h A.toPMF (O.toPMF A) c hlazy hcomp⟩

/-- Non-vacuity witness for `setCover_strict_lower_bound` (`thm:lb_setn`): at `n = 7`, `α = 1 / 2`,
the greedy lazy deterministic algorithm (`m = 2`, buying `coveringSets e` on any uncovered `e`)
satisfies all hypotheses of `setCover_strict_lower_bound`, and `treeSetCoverInst 2 7` has `4`
sets. -/
theorem setCover_strict_lower_bound_nonvacuous :
    ∃ (n m : ℕ) (hn : 1 ≤ n) (hmn : 2 ^ (m + 1) - 1 ≤ n)
      (A : PMFRIAAlg (Fin n) (Finset (Fin (2 ^ m))))
      (O : PMFOracle (Fin n) (Finset (Fin (2 ^ m)))),
      n = 7 ∧ m = 2 ∧
      IsLazySetCoverRIA (treeSetCoverInst m n hmn) A O ∧
      IsStrictlyCompetitive (setCoverGame (treeSetCoverInst m n hmn)) A O
        (1 / 2) (by norm_num) (by norm_num) (4 : ℝ≥0∞) := by
  classical
  have hn : 1 ≤ 7 := by omega
  have hmn : 2 ^ (2 + 1) - 1 ≤ 7 := by omega
  let inst := treeSetCoverInst 2 7 hmn
  let stepFn : List (Fin 7) → Fin 7 → List (Finset (Fin (2 ^ 2))) → Finset (Fin (2 ^ 2)) :=
    fun _ e pastAns => if inst.IsCovered (boughtCover pastAns) e then ∅ else inst.coveringSets e
  let A : PMFRIAAlg (Fin 7) (Finset (Fin (2 ^ 2))) :=
    { randStep := fun pastReqs e pastAns => PMF.pure (stepFn pastReqs e pastAns) }
  let O : PMFOracle (Fin 7) (Finset (Fin (2 ^ 2))) :=
    { oracleStep := fun pastReqs e _ pastAns => PMF.pure (stepFn pastReqs e pastAns) }
  refine ⟨7, 2, hn, hmn, A, O, rfl, rfl, ?_, ?_⟩
  · intro pastReqs e futReqs pastAns
    constructor
    · intro hcov
      exact ⟨by dsimp only [A, stepFn, inst]; simp only [hcov, ↓reduceIte],
             by dsimp only [O, stepFn, inst]; simp only [hcov, ↓reduceIte]⟩
    · intro hncov
      exact ⟨fun S hS => by
               dsimp only [A, stepFn, inst] at hS
               simp only [hncov, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hS
               rw [hS],
             fun S hS => by
               dsimp only [O, stepFn, inst] at hS
               simp only [hncov, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hS
               rw [hS]⟩
  · intro σ
    by_cases hσ : σ = []
    · subst hσ
      rw [expectedCost_eq_tsum, runDist_eq_runFrom, runFrom_nil]
      rw [tsum_eq_single [] (fun x hx => by simp [PMF.pure_apply, hx])]
      rw [setCoverGame_cost_of_feasible inst rfl (inst.isFeasibleCover_nil _), boughtCover_nil]
      simp [PMF.pure_apply]
    · have hopt_pos : (1 : ℝ≥0∞) ≤ (setCoverGame inst).optCost σ := by
        rw [setCoverGame_optCost_eq]
        have hne : σ ≠ [] := hσ
        obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
        obtain ⟨i, hi, _⟩ := (inst.optCover_spec (e :: rest)).1 e List.mem_cons_self
        exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
      have hfeas_det : ∀ (rem past : List (Fin 7)) (pastAns : List (Finset (Fin (2 ^ 2)))),
          ∀ ans ∈ (runFrom A O (1 / 2) (by norm_num) (by norm_num) past rem pastAns).support,
            inst.IsFeasibleCover rem (boughtCover ans) := by
        intro rem
        induction rem with
        | nil => intro _ _ _ _ _ h; simp at h
        | cons e rest ih =>
          intro past pastAns ans hans
          rw [runFrom_cons, PMF.mem_support_bind_iff] at hans
          rcases hans with ⟨a, ha, hans'⟩
          have ha_eq : a = stepFn past e pastAns := by
            rw [PMF.mem_support_iff, mixPMF_apply] at ha
            by_contra hne
            simp [A, O, PMF.pure_apply, hne] at ha
          subst ha_eq
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · have hpref := (length_mem_support_runFrom A O (1 / 2) (by norm_num) (by norm_num)
              _ _ _ ans hans').2
            rcases hpref with ⟨tail, rfl⟩
            rw [boughtCover_append, boughtCover_append, boughtCover_singleton]
            by_cases hcov : inst.IsCovered (boughtCover pastAns) x
            · obtain ⟨i, hi, hix⟩ := hcov
              exact ⟨i, Finset.mem_union_left _ (Finset.mem_union_left _ hi), hix⟩
            · obtain ⟨i, hix⟩ := inst.covers_all x
              have hiS : i ∈ stepFn past x pastAns := by
                simp only [stepFn, hcov, ↓reduceIte]
                exact (inst.mem_coveringSets_iff).mpr hix
              exact ⟨i, Finset.mem_union_left _ (Finset.mem_union_right _ hiS), hix⟩
          · exact ih (past ++ [e]) (pastAns ++ [stepFn past e pastAns]) ans hans' x hrest
      rw [expectedCost_eq_tsum]
      calc (∑' ans, runDist A O (1 / 2) (by norm_num) (by norm_num) σ ans *
              (setCoverGame inst).cost σ ans)
          ≤ ∑' ans, runDist A O (1 / 2) (by norm_num) (by norm_num) σ ans * (4 : ℝ≥0∞) := by
            refine tsum_le_tsum fun ans => ?_
            by_cases hs : ans ∈ (runDist A O (1 / 2) (by norm_num) (by norm_num) σ).support
            · have hs' : ans ∈ (runFrom A O (1 / 2) (by norm_num) (by norm_num) [] σ []).support :=
                by rwa [← runDist_eq_runFrom]
              have hlen : ans.length = σ.length :=
                length_mem_support_runDist A O (1 / 2) (by norm_num) (by norm_num) σ hs
              have hf := hfeas_det σ [] [] ans hs'
              refine mul_le_mul_right ?_ _
              rw [setCoverGame_cost_of_feasible inst hlen hf]
              have hcard : (boughtCover ans).card ≤ 4 :=
                (Finset.card_le_univ _).trans (by simp)
              exact_mod_cast hcard
            · have h0 : runDist A O (1 / 2) (by norm_num) (by norm_num) σ ans = 0 := by
                simpa [PMF.mem_support_iff] using hs
              rw [h0]; simp
        _ = 4 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ = 4 * 1 := (mul_one 4).symm
        _ ≤ 4 * (setCoverGame inst).optCost σ := mul_le_mul_right hopt_pos 4

end BinaryTreeSetCover

end Papers.arxiv_2302_05366
