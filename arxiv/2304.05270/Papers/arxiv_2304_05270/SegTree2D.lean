module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Maria Kosche, Tore Koß,
   Florin Manea, Stefan Siemer, "Longest Common Subsequence with Gap Constraints",
   arXiv:2304.05270, https://arxiv.org/abs/2304.05270. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Heap
public import Papers.arxiv_2304_05270.RAMUtil
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 2 (`lem:2DSegmentTrees`): Iterative Bottom-Up 2D Segment Tree on a Word-RAM

This module formalizes an iterative bottom-up 2D range-max-update / point-query segment tree over
an `m × n` integer matrix on a standard-basis Word-RAM, stored as a `(2 * m) × (2 * n)` row-major
table with zero recursion and zero power-of-two padding.

* `update(l₁, r₁, l₂, r₂, val)`: updates every cell in `[l₁, r₁) × [l₂, r₂)` to `max(A[i, j], val)`
  in `O((log m + 1) * (log n + 1))` Word-RAM instructions.
* `query(i, j)`: returns the current value `A[i, j]` in `O((log m + 1) * (log n + 1))` Word-RAM
  instructions.

We also prove `segTree2D_leafOnlyQuery_counterexample`, showing that on a 2D segment tree storing
range-max tags on canonical outer × inner nodes, querying only the outer leaf node `i + m` (which
runs in `O(log n)` time, or symmetrically `O(log m)` time) fails to observe updates placed on proper
outer ancestor nodes (such as a full-matrix update on a `2 × 2` grid). Inspecting all `O(log m)`
outer ancestors takes `O(log m log n)` time per query, which still yields the exact `O(N log² N)`
time bound for Lemma 3 (`lem:inc`) and Theorem 1.

## Main definitions

* `segCover`: canonical `O(log m)` set of nodes emitted by the bottom-up segment-tree loop on
  `[L, R)`.
* `segQueryVal`, `segUpdateTable`: mathematical semantics of 2D point query and 2D range-max
  update.
* `seg2DQueryCode`, `seg2DUpdateCode`: `Code .standard 26` Word-RAM implementations.

## Main results

* `segCover_anc_iff`: exact node-covering characterization valid for every `m ≥ 1` (no power-of-two
  assumption).
* `segQueryVal_segUpdateTable`: exact 2D rectangle-update / point-query specification.
* `segTree2D_leafOnlyQuery_counterexample`: concrete `2 × 2` counterexample showing leaf-only
  `O(log m)` querying misses root-level outer updates.
* `exec_seg2DQuery`, `exec_seg2DUpdate`: `O((log m + 1) * (log n + 1))` standard-basis Word-RAM
  execution certificates.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Pure mathematical model of iterative bottom-up 1D/2D segment trees -/

/-- Canonical set of tree nodes visited by the iterative bottom-up segment-tree loop on `[L, R)`. -/
public def segCover (L R : ℕ) : Finset ℕ :=
  if _h : L < R then
    (if L % 2 = 1 then ({L} : Finset ℕ) else ∅) ∪
    (if R % 2 = 1 then ({R - 1} : Finset ℕ) else ∅) ∪
    segCover ((if L % 2 = 1 then L + 1 else L) / 2)
             ((if R % 2 = 1 then R - 1 else R) / 2)
  else ∅
termination_by R
decreasing_by split_ifs <;> omega

/-- Unfolding equation for `segCover` when `L < R`. -/
public theorem segCover_of_lt {L R : ℕ} (h : L < R) :
    segCover L R =
      (if L % 2 = 1 then ({L} : Finset ℕ) else ∅) ∪
      (if R % 2 = 1 then ({R - 1} : Finset ℕ) else ∅) ∪
      segCover ((if L % 2 = 1 then L + 1 else L) / 2)
               ((if R % 2 = 1 then R - 1 else R) / 2) := by
  rw [segCover]; simp only [h, ↓reduceDIte]

/-- `segCover L R = ∅` when `R ≤ L`. -/
public theorem segCover_of_ge {L R : ℕ} (h : R ≤ L) : segCover L R = ∅ := by
  rw [segCover]; simp only [show ¬(L < R) by omega, ↓reduceDIte]

/-- Every node `u ∈ segCover L R` satisfies `u * 2^k ≥ L` and `(u + 1) * 2^k ≤ R` for some `k`. -/
private theorem segCover_mem_bounds {L R u : ℕ} (hu : u ∈ segCover L R) :
    ∃ k : ℕ, L ≤ u * 2 ^ k ∧ (u + 1) * 2 ^ k ≤ R := by
  induction R using Nat.strong_induction_on generalizing L with
  | _ R ih =>
    by_cases hlt : L < R
    · rw [segCover_of_lt hlt] at hu
      simp only [Finset.mem_union] at hu
      rcases hu with (hL | hR) | hrec
      · split_ifs at hL with hmod
        · simp only [Finset.mem_singleton] at hL
          exact ⟨0, by omega, by omega⟩
        · simp at hL
      · split_ifs at hR with hmod
        · simp only [Finset.mem_singleton] at hR
          exact ⟨0, by omega, by omega⟩
        · simp at hR
      · set L' := if L % 2 = 1 then L + 1 else L
        set R' := if R % 2 = 1 then R - 1 else R
        have hL'ge : L ≤ L' := by simp only [L']; split_ifs <;> omega
        have hL'even : 2 * (L' / 2) = L' := by simp only [L']; split_ifs <;> omega
        have hR'le : R' ≤ R := by simp only [R']; split_ifs <;> omega
        have hR'even : 2 * (R' / 2) = R' := by simp only [R']; split_ifs <;> omega
        have hR'lt : R' / 2 < R := by omega
        obtain ⟨k, h1, h2⟩ := ih (R' / 2) hR'lt hrec
        refine ⟨k + 1, ?_, ?_⟩
        · have : L' ≤ u * 2 ^ (k + 1) := by
            calc L' = 2 * (L' / 2) := hL'even.symm
              _ ≤ 2 * (u * 2 ^ k) := Nat.mul_le_mul_left 2 h1
              _ = u * 2 ^ (k + 1) := by ring
          omega
        · have : (u + 1) * 2 ^ (k + 1) ≤ R' := by
            calc (u + 1) * 2 ^ (k + 1) = 2 * ((u + 1) * 2 ^ k) := by ring
              _ ≤ 2 * (R' / 2) := Nat.mul_le_mul_left 2 h2
              _ = R' := hR'even
          omega
    · rw [segCover_of_ge (by omega)] at hu; simp at hu

/-- Forward direction: every `x ∈ [L, R)` has an ancestor `x / 2^s ∈ segCover L R`. -/
private theorem segCover_covers_of_mem {L R x : ℕ} (hLx : L ≤ x) (hxR : x < R) :
    ∃ s : ℕ, x / 2 ^ s ∈ segCover L R := by
  induction R using Nat.strong_induction_on generalizing L x with
  | _ R ih =>
    have hlt : L < R := by omega
    rw [segCover_of_lt hlt]
    by_cases h1 : L % 2 = 1 ∧ x = L
    · exact ⟨0, by simp [h1.1, h1.2]⟩
    · by_cases h2 : R % 2 = 1 ∧ x = R - 1
      · exact ⟨0, by simp [h2.1, h2.2]⟩
      · set L' := if L % 2 = 1 then L + 1 else L
        set R' := if R % 2 = 1 then R - 1 else R
        have hLx' : L' ≤ x := by simp only [L']; split_ifs <;> omega
        have hxR' : x < R' := by simp only [R']; split_ifs <;> omega
        have hR'le : R' ≤ R := by simp only [R']; split_ifs <;> omega
        have hR'even : 2 * (R' / 2) = R' := by simp only [R']; split_ifs <;> omega
        have hdivL : L' / 2 ≤ x / 2 := Nat.div_le_div_right hLx'
        have hdivR : x / 2 < R' / 2 := by omega
        obtain ⟨s, hs⟩ := ih (R' / 2) (by omega) hdivL hdivR
        refine ⟨s + 1, Finset.mem_union_right _ ?_⟩
        have hdiv : x / 2 ^ (s + 1) = (x / 2) / 2 ^ s := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hdiv]
        exact hs

/-- Exact covering characterization for bottom-up segment trees of arbitrary size `m ≥ 1`
(no power-of-two padding needed): `i ∈ [l, r)` iff some ancestor of leaf `i + m` lies in
`segCover (l + m) (r + m)`. -/
public theorem segCover_anc_iff {m l r i : ℕ} (_hm : 1 ≤ m) (_hlr : l ≤ r) (hrm : r ≤ m)
    (hi : i < m) :
    (l ≤ i ∧ i < r) ↔ ∃ u ∈ segCover (l + m) (r + m), ∃ s : ℕ, (i + m) / 2 ^ s = u := by
  constructor
  · rintro ⟨hli, hir⟩
    obtain ⟨s, hs⟩ := segCover_covers_of_mem (L := l + m) (R := r + m) (x := i + m)
      (by omega) (by omega)
    exact ⟨(i + m) / 2 ^ s, hs, s, rfl⟩
  · rintro ⟨u, hu, s, hsu⟩
    obtain ⟨k, hk1, hk2⟩ := segCover_mem_bounds hu
    have hpow_pos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
    have hlo : u * 2 ^ s ≤ i + m := by
      rw [← hsu, Nat.mul_comm]
      exact Nat.mul_div_le (i + m) (2 ^ s)
    have hhi : i + m < (u + 1) * 2 ^ s := by
      have hlt_div : i + m < (2 ^ s) * ((i + m) / 2 ^ s + 1) := by
        have hmod := Nat.div_add_mod (i + m) (2 ^ s)
        have hmlt := Nat.mod_lt (i + m) hpow_pos
        linarith
      rw [hsu, Nat.mul_comm] at hlt_div
      exact hlt_div
    have hsk : s = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2 : 2 * 2 ^ s ≤ 2 ^ k := by
          have : s + 1 ≤ k := hlt
          calc 2 * 2 ^ s = 2 ^ (s + 1) := by ring
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) this
        have hmul : 2 * ((u + 1) * 2 ^ s) ≤ (u + 1) * 2 ^ k := by
          calc 2 * ((u + 1) * 2 ^ s) = (u + 1) * (2 * 2 ^ s) := by ring
            _ ≤ (u + 1) * 2 ^ k := Nat.mul_le_mul_left _ h2
        omega
      · have h2 : 2 * 2 ^ k ≤ 2 ^ s := by
          have : k + 1 ≤ s := hgt
          calc 2 * 2 ^ k = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) this
        have hmul : 2 * (u * 2 ^ k) ≤ u * 2 ^ s := by
          calc 2 * (u * 2 ^ k) = u * (2 * 2 ^ k) := by ring
            _ ≤ u * 2 ^ s := Nat.mul_le_mul_left _ h2
        omega
    subst hsk
    omega

/-- Every node in `segCover L R` satisfies `1 ≤ u` and `u < R` whenever `1 ≤ L`. -/
public theorem segCover_bounds {L R u : ℕ} (hL : 1 ≤ L) (hu : u ∈ segCover L R) :
    1 ≤ u ∧ u < R := by
  obtain ⟨k, hk1, hk2⟩ := segCover_mem_bounds hu
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hu1 : 1 ≤ u := by
    by_contra h0
    have : u = 0 := by omega
    subst this; simp at hk1; omega
  have huR : u < R := by
    have : u + 1 ≤ (u + 1) * 2 ^ k := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact ⟨hu1, huR⟩

/-- Number of ancestor steps `(x / 2^s)` with `x / 2^s > 0` for `x ≥ 1`. -/
public theorem div_pow_pos_iff {x s : ℕ} (hx : 1 ≤ x) :
    0 < x / 2 ^ s ↔ s ≤ Nat.log 2 x := by
  rw [Nat.div_pos_iff]
  constructor
  · rintro ⟨-, hle⟩
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hle
  · intro hle
    exact ⟨Nat.pos_of_ne_zero (by positivity),
      (Nat.le_log_iff_pow_le (by omega) (by omega)).mp hle⟩

/-- Point-query value of a 2D segment tree table `T` at `(i, j)` (`i < m`, `j < n`): maximum over
all ancestor pairs `(u, v)` of `(i + m, j + n)` with `u ≥ 1, v ≥ 1`. -/
public def segQueryVal (T : ℕ → ℕ → ℕ) (m n i j : ℕ) : ℕ :=
  (Finset.range (Nat.log 2 (i + m) + 1)).sup fun s ↦
    (Finset.range (Nat.log 2 (j + n) + 1)).sup fun t ↦
      T ((i + m) / 2 ^ s) ((j + n) / 2 ^ t)

/-- 2D range-max update on table `T` over `[l₁, r₁) × [l₂, r₂)` with value `val`. -/
public def segUpdateTable (T : ℕ → ℕ → ℕ) (m n l₁ r₁ l₂ r₂ val : ℕ) : ℕ → ℕ → ℕ :=
  fun u v ↦
    if u ∈ segCover (l₁ + m) (r₁ + m) ∧ v ∈ segCover (l₂ + n) (r₂ + n) then
      max (T u v) val
    else T u v

/-- Querying the all-zero table returns `0`. -/
public theorem segQueryVal_zero (m n i j : ℕ) :
    segQueryVal (fun _ _ ↦ 0) m n i j = 0 := by
  simp [segQueryVal]

/-- Exact specification of `segUpdateTable` under `segQueryVal`: updating `[l₁, r₁) × [l₂, r₂)`
with `val` updates `segQueryVal` to `max (old) val` on `[l₁, r₁) × [l₂, r₂)` and leaves every
other point unchanged. -/
public theorem segQueryVal_segUpdateTable (T : ℕ → ℕ → ℕ) {m n l₁ r₁ l₂ r₂ val i j : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hlr₁ : l₁ ≤ r₁) (hrm₁ : r₁ ≤ m)
    (hlr₂ : l₂ ≤ r₂) (hrm₂ : r₂ ≤ n) (hi : i < m) (hj : j < n) :
    segQueryVal (segUpdateTable T m n l₁ r₁ l₂ r₂ val) m n i j =
      if l₁ ≤ i ∧ i < r₁ ∧ l₂ ≤ j ∧ j < r₂ then
        max (segQueryVal T m n i j) val
      else segQueryVal T m n i j := by
  by_cases hin : l₁ ≤ i ∧ i < r₁ ∧ l₂ ≤ j ∧ j < r₂
  · rw [ite_eq_left hin]
    have h1 := (segCover_anc_iff hm hlr₁ hrm₁ hi).mp ⟨hin.1, hin.2.1⟩
    have h2 := (segCover_anc_iff hn hlr₂ hrm₂ hj).mp ⟨hin.2.2.1, hin.2.2.2⟩
    obtain ⟨u₀, hu₀, s₀, hs₀⟩ := h1
    obtain ⟨v₀, hv₀, t₀, ht₀⟩ := h2
    have hs₀_le : s₀ ≤ Nat.log 2 (i + m) := by
      rw [← div_pow_pos_iff (by omega), hs₀]
      exact (segCover_bounds (by omega) hu₀).1
    have ht₀_le : t₀ ≤ Nat.log 2 (j + n) := by
      rw [← div_pow_pos_iff (by omega), ht₀]
      exact (segCover_bounds (by omega) hv₀).1
    apply le_antisymm
    · simp only [segQueryVal, Finset.sup_le_iff, Finset.mem_range]
      intro s hs t ht
      simp only [segUpdateTable]
      split_ifs
      · exact max_le_max
          ((Finset.le_sup (f := fun t' ↦ T ((i + m) / 2 ^ s) ((j + n) / 2 ^ t'))
            (Finset.mem_range.mpr ht)).trans
            (Finset.le_sup (f := fun s' ↦ (Finset.range (Nat.log 2 (j + n) + 1)).sup fun t' ↦
              T ((i + m) / 2 ^ s') ((j + n) / 2 ^ t')) (Finset.mem_range.mpr hs)))
          le_rfl
      · exact ((Finset.le_sup (f := fun t' ↦ T ((i + m) / 2 ^ s) ((j + n) / 2 ^ t'))
          (Finset.mem_range.mpr ht)).trans
          (Finset.le_sup (f := fun s' ↦ (Finset.range (Nat.log 2 (j + n) + 1)).sup fun t' ↦
            T ((i + m) / 2 ^ s') ((j + n) / 2 ^ t')) (Finset.mem_range.mpr hs))).trans
          (le_max_left _ _)
    · apply max_le
      · simp only [segQueryVal, Finset.sup_le_iff, Finset.mem_range]
        intro s hs t ht
        have hle : T ((i + m) / 2 ^ s) ((j + n) / 2 ^ t) ≤
            segUpdateTable T m n l₁ r₁ l₂ r₂ val ((i + m) / 2 ^ s) ((j + n) / 2 ^ t) := by
          simp only [segUpdateTable]; split_ifs <;> simp
        exact hle.trans
          ((Finset.le_sup (f := fun t' ↦ segUpdateTable T m n l₁ r₁ l₂ r₂ val
            ((i + m) / 2 ^ s) ((j + n) / 2 ^ t')) (Finset.mem_range.mpr ht)).trans
            (Finset.le_sup (f := fun s' ↦ (Finset.range (Nat.log 2 (j + n) + 1)).sup fun t' ↦
              segUpdateTable T m n l₁ r₁ l₂ r₂ val ((i + m) / 2 ^ s') ((j + n) / 2 ^ t'))
              (Finset.mem_range.mpr hs)))
      · have hval_le : val ≤ segUpdateTable T m n l₁ r₁ l₂ r₂ val
            ((i + m) / 2 ^ s₀) ((j + n) / 2 ^ t₀) := by
          simp only [segUpdateTable, hs₀, ht₀, hu₀, hv₀, and_self, ↓reduceIte, le_max_right]
        exact hval_le.trans
          ((Finset.le_sup (f := fun t' ↦ segUpdateTable T m n l₁ r₁ l₂ r₂ val
            ((i + m) / 2 ^ s₀) ((j + n) / 2 ^ t')) (Finset.mem_range.mpr (by omega))).trans
            (Finset.le_sup (f := fun s' ↦ (Finset.range (Nat.log 2 (j + n) + 1)).sup fun t' ↦
              segUpdateTable T m n l₁ r₁ l₂ r₂ val ((i + m) / 2 ^ s') ((j + n) / 2 ^ t'))
              (Finset.mem_range.mpr (by omega))))
  · rw [ite_eq_right hin]
    simp only [segQueryVal]
    congr 1; ext s; congr 1; ext t
    simp only [segUpdateTable]
    rw [ite_eq_right]
    rintro ⟨hu, hv⟩
    have h1 := (segCover_anc_iff hm hlr₁ hrm₁ hi).mpr ⟨_, hu, s, rfl⟩
    have h2 := (segCover_anc_iff hn hlr₂ hrm₂ hj).mpr ⟨_, hv, t, rfl⟩
    exact hin ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Leaf-only outer query on a 2D segment tree (inspecting only the outer leaf `i + m` and all
inner ancestors of `j + n`). -/
public def leafOnlyOuterQuery (T : ℕ → ℕ → ℕ) (m n i j : ℕ) : ℕ :=
  (Finset.range (Nat.log 2 (j + n) + 1)).sup fun t ↦ T (i + m) ((j + n) / 2 ^ t)

/-- **Counterexample for Lemma 2 (`lem:2DSegmentTrees`, `main.tex:311-317`)**: on a `2 × 2` grid
after `update([0, 2) × [0, 2), 1)`, the exact 2D segment-tree query returns `1` at every cell,
whereas a leaf-only outer query (which inspects only the outer leaf `i + m` in `O(log n)` time)
returns `0 ≠ 1` at every cell because the update resides on the outer root ancestor `u = 1`. -/
public theorem segTree2D_leafOnlyQuery_counterexample :
    let T₀ : ℕ → ℕ → ℕ := fun _ _ ↦ 0
    let T₁ := segUpdateTable T₀ 2 2 0 2 0 2 1
    (∀ i < 2, ∀ j < 2, segQueryVal T₁ 2 2 i j = 1) ∧
    (∀ i < 2, ∀ j < 2, leafOnlyOuterQuery T₁ 2 2 i j = 0) := by
  intro T₀ T₁
  have hcov : segCover 2 4 = {1} := by
    rw [segCover_of_lt (by omega)]
    have h1 : (if 2 % 2 = 1 then ({2} : Finset ℕ) else ∅) ∪
        (if 4 % 2 = 1 then ({4 - 1} : Finset ℕ) else ∅) = ∅ := by decide
    have h2 : (if 2 % 2 = 1 then 2 + 1 else 2) / 2 = 1 := by decide
    have h3 : (if 4 % 2 = 1 then 4 - 1 else 4) / 2 = 2 := by decide
    rw [h1, h2, h3, Finset.empty_union, segCover_of_lt (by omega)]
    have h4 : (if 1 % 2 = 1 then ({1} : Finset ℕ) else ∅) ∪
        (if 2 % 2 = 1 then ({2 - 1} : Finset ℕ) else ∅) = {1} := by decide
    have h5 : (if 1 % 2 = 1 then 1 + 1 else 1) / 2 = 1 := by decide
    have h6 : (if 2 % 2 = 1 then 2 - 1 else 2) / 2 = 1 := by decide
    rw [h4, h5, h6, segCover_of_ge (by omega), Finset.union_empty]
  refine ⟨fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rw [segQueryVal_segUpdateTable T₀ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hi hj]
    simp [hi, hj, T₀, segQueryVal_zero]
  · simp only [leafOnlyOuterQuery, T₁, segUpdateTable, Nat.zero_add, hcov,
      Finset.mem_singleton, T₀]
    have hne : i + 2 ≠ 1 := by omega
    simp [hne]

/-! ## Standard-basis Word-RAM implementation of `SegTree2D` (`Fin 26`) -/

/-- Register holding `m` (row dimension of 2D segment tree / `|v|`). -/
public abbrev stM : Fin 26 := 0
/-- Register holding `n` (column dimension of 2D segment tree / `|w|`). -/
public abbrev stN : Fin 26 := 1
/-- Register holding `2 * n` (row stride of the `(2 * m) × (2 * n)` tree array). -/
public abbrev stTwoN : Fin 26 := 2
/-- Register holding base address of the `(2 * m) × (2 * n)` tree table. -/
public abbrev stBase : Fin 26 := 3
/-- Register holding constant `1`. -/
public abbrev stOne : Fin 26 := 4
/-- Register holding constant `2`. -/
public abbrev stTwo : Fin 26 := 5
/-- Register holding constant `0`. -/
public abbrev stZero : Fin 26 := 6
/-- Caller register (e.g., base address of `v`; preserved by all `SegTree2D` ops). -/
public abbrev stVBase : Fin 26 := 7
/-- Caller register (e.g., base address of `w`; preserved by all `SegTree2D` ops). -/
public abbrev stWBase : Fin 26 := 8
/-- Caller register (e.g., base address of `gc`; preserved by all `SegTree2D` ops). -/
public abbrev stGCBase : Fin 26 := 9
/-- Caller register (outer row index `i`; preserved by all `SegTree2D` ops). -/
public abbrev stI : Fin 26 := 10
/-- Caller register (inner col index `j`; preserved by all `SegTree2D` ops). -/
public abbrev stJ : Fin 26 := 11
/-- Caller register (running best answer; preserved by all `SegTree2D` ops). -/
public abbrev stAns : Fin 26 := 12
/-- Input parameter: `l₁` (or query row `i`). -/
public abbrev stL1 : Fin 26 := 13
/-- Input parameter: `r₁`. -/
public abbrev stR1 : Fin 26 := 14
/-- Input parameter: `l₂` (or query col `j`). -/
public abbrev stL2 : Fin 26 := 15
/-- Input parameter: `r₂`. -/
public abbrev stR2 : Fin 26 := 16
/-- Input parameter: update value `val`. -/
public abbrev stVal : Fin 26 := 17
/-- Output register for `seg2DQueryCode`. -/
public abbrev stRes : Fin 26 := 18
/-- Scratch register: outer tree node `u` / `L1Cur`. -/
public abbrev stU : Fin 26 := 19
/-- Scratch register: inner tree node `v` / `R1Cur`. -/
public abbrev stV : Fin 26 := 20
/-- Scratch register: inner range left pointer `L2Cur`. -/
public abbrev stL2C : Fin 26 := 21
/-- Scratch register: inner range right pointer `R2Cur`. -/
public abbrev stR2C : Fin 26 := 22
/-- Scratch register 0. -/
public abbrev stS0 : Fin 26 := 23
/-- Scratch register 1. -/
public abbrev stS1 : Fin 26 := 24
/-- Scratch register 2 (holds outer row base `stBase + u * (2 * n)`). -/
public abbrev stS2 : Fin 26 := 25

/-- Register environment invariant for 2D segment tree operations on a `(2 * m) × (2 * n)` table
stored at `base`. -/
public structure Seg2DEnv (base m n : ℕ) (st : Data 26) : Prop where
  /-- `stM = m`. -/
  hm : st.regs stM = m
  /-- `stN = n`. -/
  hn : st.regs stN = n
  /-- `stTwoN = 2 * n`. -/
  htwoN : st.regs stTwoN = 2 * n
  /-- `stBase = base`. -/
  hbase : st.regs stBase = base
  /-- `stOne = 1`. -/
  hone : st.regs stOne = 1
  /-- `stTwo = 2`. -/
  htwo : st.regs stTwo = 2
  /-- `stZero = 0`. -/
  hzero : st.regs stZero = 0

/-- Helper: preserving the 7 fixed registers of `Seg2DEnv` across an execution. -/
private theorem Seg2DEnv.of_exec {base m n w T : ℕ} {c : Code .standard 26} {x y : Data 26}
    (hx : Seg2DEnv base m n x) (he : ExecWithin w c x y T)
    (h0 : c.Preserves stM) (h1 : c.Preserves stN) (h2 : c.Preserves stTwoN)
    (h3 : c.Preserves stBase) (h4 : c.Preserves stOne) (h5 : c.Preserves stTwo)
    (h6 : c.Preserves stZero) : Seg2DEnv base m n y := by
  obtain ⟨_, -, h⟩ := he
  exact ⟨(h.regs_eq h0).trans hx.hm, (h.regs_eq h1).trans hx.hn, (h.regs_eq h2).trans hx.htwoN,
    (h.regs_eq h3).trans hx.hbase, (h.regs_eq h4).trans hx.hone, (h.regs_eq h5).trans hx.htwo,
    (h.regs_eq h6).trans hx.hzero⟩

/-- Measure `log2Steps u := if u = 0 then 0 else Nat.log 2 u + 1` drops strictly upon halving. -/
public def log2Steps (u : ℕ) : ℕ :=
  if u = 0 then 0 else Nat.log 2 u + 1

/-- Halving a positive integer strictly decreases `log2Steps`. -/
public theorem log2Steps_div_two_lt {u : ℕ} (hu : 0 < u) : log2Steps (u / 2) < log2Steps u := by
  unfold log2Steps
  have hu0 : u ≠ 0 := by omega
  rw [ite_eq_right hu0]
  by_cases h1 : u / 2 = 0
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    have hu2 : 2 ≤ u := by omega
    have hlog := Nat.log_div_base 2 u
    have hpos : 1 ≤ Nat.log 2 u := by
      have h22 : Nat.log 2 2 = 1 := by decide
      have := Nat.log_mono_right (b := 2) hu2
      omega
    omega

/-- `log2Steps` is monotone. -/
public theorem log2Steps_mono {a b : ℕ} (h : a ≤ b) : log2Steps a ≤ log2Steps b := by
  unfold log2Steps
  by_cases ha : a = 0
  · rw [ite_eq_left ha]; omega
  · have hb : b ≠ 0 := by omega
    rw [ite_eq_right ha, ite_eq_right hb]
    have := Nat.log_mono_right (b := 2) h
    omega

/-- Upper bound `log2Steps (2 * m) ≤ Nat.log 2 m + 2` for `m ≥ 1`. -/
public theorem log2Steps_two_mul_le {m : ℕ} (hm : 1 ≤ m) :
    log2Steps (2 * m) ≤ Nat.log 2 m + 2 := by
  unfold log2Steps
  have hne : 2 * m ≠ 0 := by omega
  rw [ite_eq_right hne]
  have hlog : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
    rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
  omega

/-! ### Word-RAM 2D Point Query (`seg2DQueryCode`) -/

private def seg2DQueryInner : Code .standard 26 :=
  .seq (ram[ stS0 ← stS2 + stV; stS1 ← *stS0 ])
    (.seq (.branch (.lt stRes stS1) (ram[ stRes ← stS1 ]) (ram[ stS0 ← stZero ]))
      (ram[ stV ← stV / stTwo ]))

private def seg2DQueryOuter : Code .standard 26 :=
  .seq (ram[ stS2 ← stU * stTwoN; stS2 ← stBase + stS2; stV ← stL2 + stN ])
    (.seq (.loop (.lt stZero stV) seg2DQueryInner)
      (ram[ stU ← stU / stTwo ]))

/-- Standard-basis Word-RAM subroutine computing `segQueryVal T m n i j` into `stRes` (with `i` in
`stL1` and `j` in `stL2`) in `O((log m + 1) * (log n + 1))` instructions without writing memory. -/
public def seg2DQueryCode : Code .standard 26 :=
  .seq (ram[ stRes ← #0; stU ← stL1 + stM ])
    (.loop (.lt stZero stU) seg2DQueryOuter)

/-- Helper: iterative ancestor max equals `Finset.range (Nat.log 2 x + 1) |>.sup`. -/
private theorem sup_range_step {f : ℕ → ℕ} {x : ℕ} (hx : 1 ≤ x) :
    max (f x) (if x / 2 = 0 then 0 else
      (Finset.range (Nat.log 2 (x / 2) + 1)).sup fun t ↦ f ((x / 2) / 2 ^ t)) =
      (Finset.range (Nat.log 2 x + 1)).sup fun t ↦ f (x / 2 ^ t) := by
  by_cases hx2 : x / 2 = 0
  · have hx1 : x = 1 := by omega
    subst hx1; simp
  · rw [ite_eq_right hx2]
    have hlog : Nat.log 2 x = Nat.log 2 (x / 2) + 1 := by
      have h1 : 2 ≤ x := by omega
      have := Nat.log_div_base 2 x
      have hpos : 1 ≤ Nat.log 2 x := by
        have h22 : Nat.log 2 2 = 1 := by decide
        have := Nat.log_mono_right (b := 2) h1
        omega
      omega
    conv_rhs => rw [hlog, Finset.range_add_one', Finset.sup_insert, Finset.sup_map]
    change max (f x) _ = max (f (x / 2 ^ 0)) _
    simp only [pow_zero, Nat.div_one]
    congr 1
    refine Finset.sup_congr rfl fun t _ ↦ ?_
    change f ((x / 2) / 2 ^ t) = f (x / 2 ^ (t + 1))
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]

/-- Execution certificate for `seg2DQueryCode`: runs in at most
`(Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 10 + 10) + 6` standard-basis instructions,
leaves memory unchanged, preserves all caller registers (`stVBase..stAns`, `stL1..stVal`),
and outputs `segQueryVal T m n i j` in `stRes`. -/
public theorem exec_seg2DQuery {base m n i j w : ℕ} {T : ℕ → ℕ → ℕ} {x : Data 26}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hi : i < m) (hj : j < n)
    (hEnv : Seg2DEnv base m n x)
    (hL1 : x.regs stL1 = i) (hL2 : x.regs stL2 = j)
    (hMat : MatAt base (2 * m) (2 * n) T x.mem)
    (hFit : Fits w (base + 4 * m * n + 2 * m + 2 * n + 8)) :
    ∃ y, ExecWithin w seg2DQueryCode x y
        ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 10 + 10) + 6) ∧
      y.mem = x.mem ∧
      y.regs stRes = segQueryVal T m n i j ∧
      Seg2DEnv base m n y ∧
      (∀ r : Fin 26, r ∈ ({stVBase, stWBase, stGCBase, stI, stJ, stAns,
          stL1, stR1, stL2, stR2, stVal} : Finset (Fin 26)) → y.regs r = x.regs r) := by
  have h4mn : (2 * m) * (2 * n) = 4 * m * n := by ring
  have hpre : ExecWithin w (ram[ stRes ← #0; stU ← stL1 + stM ]) x
      ((x.set stRes 0).set stU (i + m)) 2 := by
    wram_exec [hL1, hEnv.hm]
  let x0 := (x.set stRes 0).set stU (i + m)
  have hEnv0 : Seg2DEnv base m n x0 :=
    hEnv.of_exec hpre (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  -- Outer loop invariant tracking `max(stRes, remaining outer ancestors of stU)`
  let remIn (u v : ℕ) : ℕ :=
    if v = 0 then 0 else (Finset.range (Nat.log 2 v + 1)).sup fun t ↦ T u (v / 2 ^ t)
  let remOut (u : ℕ) : ℕ :=
    if u = 0 then 0 else (Finset.range (Nat.log 2 u + 1)).sup fun s ↦ remIn (u / 2 ^ s) (j + n)
  have hrem0 : remOut (i + m) = segQueryVal T m n i j := by
    have him0 : i + m ≠ 0 := by omega
    have hjn0 : j + n ≠ 0 := by omega
    simp only [remOut, remIn, segQueryVal, him0, hjn0, ↓reduceIte]
  let P_out (s : Data 26) : Prop :=
    Seg2DEnv base m n s ∧ s.mem = x.mem ∧ s.regs stL2 = j ∧ s.regs stU < 2 * m ∧
    max (s.regs stRes) (remOut (s.regs stU)) = segQueryVal T m n i j
  obtain ⟨y, hy, hPy, hstop⟩ := ExecWithin.loop_invariant
    (cond := .lt stZero stU) (body := seg2DQueryOuter)
    (T := (Nat.log 2 n + 2) * 10 + 8) P_out (fun s ↦ log2Steps (s.regs stU))
    (fun s hs hc ↦ by
      rcases hs with ⟨hsEnv, hsmem, hsL2, hsUlt, hsAcc⟩
      have hsUpos : 0 < s.regs stU := by simp only [Cond.holds_lt, hsEnv.hzero] at hc; omega
      have hrow_le : s.regs stU * (2 * n) + 2 * n ≤ 4 * m * n := by
        have h1 : (s.regs stU + 1) * (2 * n) ≤ (2 * m) * (2 * n) :=
          Nat.mul_le_mul_right (2 * n) hsUlt
        nlinarith
      have hstep1 : ExecWithin w
          (ram[ stS2 ← stU * stTwoN; stS2 ← stBase + stS2; stV ← stL2 + stN ]) s
          (((s.set stS2 (s.regs stU * (2 * n))).set stS2
            (base + s.regs stU * (2 * n))).set stV (j + n)) 3 := by
        wram_exec [hsEnv.htwoN, hsEnv.hbase, hsL2, hsEnv.hn]
      let s1 := ((s.set stS2 (s.regs stU * (2 * n))).set stS2
        (base + s.regs stU * (2 * n))).set stV (j + n)
      have hs1Env : Seg2DEnv base m n s1 :=
        hsEnv.of_exec hstep1 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      let P_in (t : Data 26) : Prop :=
        Seg2DEnv base m n t ∧ t.mem = x.mem ∧ t.regs stL2 = j ∧
        t.regs stU = s.regs stU ∧ t.regs stS2 = base + s.regs stU * (2 * n) ∧
        t.regs stV < 2 * n ∧
        max (t.regs stRes) (remIn (s.regs stU) (t.regs stV)) =
          max (s.regs stRes) (remIn (s.regs stU) (j + n))
      obtain ⟨s2, hs2, hPs2, hstopIn⟩ := ExecWithin.loop_invariant
        (cond := .lt stZero stV) (body := seg2DQueryInner) (T := 8) P_in
        (fun t ↦ log2Steps (t.regs stV))
        (fun t ht hcIn ↦ by
          rcases ht with ⟨htEnv, htmem, htL2, htU, htS2, htVlt, htAcc⟩
          have htVpos : 0 < t.regs stV := by simp only [Cond.holds_lt, htEnv.hzero] at hcIn; omega
          have hTval : t.mem (base + s.regs stU * (2 * n) + t.regs stV) =
              T (s.regs stU) (t.regs stV) := by
            rw [htmem]; exact hMat.get _ hsUlt _ htVlt
          have hload : ExecWithin w (ram[ stS0 ← stS2 + stV; stS1 ← *stS0 ]) t
              ((t.set stS0 (base + s.regs stU * (2 * n) + t.regs stV)).set stS1
                (T (s.regs stU) (t.regs stV))) 2 := by
            wram_exec [htS2, hTval]
          let t1 := (t.set stS0 (base + s.regs stU * (2 * n) + t.regs stV)).set stS1
            (T (s.regs stU) (t.regs stV))
          have hbr : ∃ t2, ExecWithin (B := .standard) w
              (.branch (.lt stRes stS1) (ram[ stRes ← stS1 ]) (ram[ stS0 ← stZero ])) t1 t2 3 ∧
              t2.mem = x.mem ∧ t2.regs stRes = max (t.regs stRes) (T (s.regs stU) (t.regs stV)) ∧
              (∀ r : Fin 26, r ≠ stRes → r ≠ stS0 → t2.regs r = t1.regs r) := by
            by_cases hlt : t.regs stRes < T (s.regs stU) (t.regs stV)
            · have hcb : (Cond.lt stRes stS1).Holds t1 := by rw [Cond.holds_lt]; exact hlt
              have hst : ExecWithin (B := .standard) w (ram[ stRes ← stS1 ]) t1
                  (t1.set stRes (T (s.regs stU) (t.regs stV))) 1 := by
                wram_exec *
              refine ⟨t1.set stRes (T (s.regs stU) (t.regs stV)),
                (ExecWithin.branch_pos hcb hst).mono (by omega), htmem,
                by change T _ _ = _; omega, fun r hr _ ↦ by simp [hr]⟩
            · have hcb : ¬(Cond.lt stRes stS1).Holds t1 := by rw [Cond.holds_lt]; exact hlt
              have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) t1
                  (t1.set stS0 0) 1 := by
                wram_exec [show t1.regs stZero = 0 from htEnv.hzero]
              refine ⟨t1.set stS0 0, (ExecWithin.branch_neg hcb hst).mono (by omega), htmem,
                by change t.regs stRes = _; omega, fun r _ hr0 ↦ by simp [hr0]⟩
          obtain ⟨t2, ht2, ht2mem, ht2Res, ht2regs⟩ := hbr
          have ht2V : t2.regs stV = t.regs stV := by rw [ht2regs _ (by decide) (by decide)]; rfl
          have ht2Two : t2.regs stTwo = 2 := by
            rw [ht2regs _ (by decide) (by decide)]; exact htEnv.htwo
          have hdiv : ExecWithin w (ram[ stV ← stV / stTwo ]) t2
              (t2.set stV (t.regs stV / 2)) 1 := by
            wram_exec [ht2V, ht2Two]
          let u := t2.set stV (t.regs stV / 2)
          have hall : ExecWithin w seg2DQueryInner t u 8 :=
            (hload.seq (ht2.seq hdiv)).mono (by omega)
          obtain ⟨_, -, he⟩ := id hall
          have hrem_step : max (T (s.regs stU) (t.regs stV))
              (remIn (s.regs stU) (t.regs stV / 2)) = remIn (s.regs stU) (t.regs stV) := by
            have hne : t.regs stV ≠ 0 := by omega
            simpa only [remIn, hne, ↓reduceIte] using
              sup_range_step (f := fun v ↦ T (s.regs stU) v) htVpos
          refine ⟨u, hall, ⟨htEnv.of_exec hall (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), ht2mem, (he.regs_eq (by decide)).trans htL2,
            (he.regs_eq (by decide)).trans htU, (he.regs_eq (by decide)).trans htS2,
            by change t.regs stV / 2 < 2 * n; omega, ?_⟩,
            by change log2Steps (t.regs stV / 2) < _; exact log2Steps_div_two_lt htVpos⟩
          change max (t2.regs stRes) (remIn (s.regs stU) (t.regs stV / 2)) = _
          rw [ht2Res, max_assoc, hrem_step, htAcc])
        ⟨hs1Env, hsmem, hsL2, rfl, rfl, by change j + n < 2 * n; omega, rfl⟩
      rcases hPs2 with ⟨hs2Env, hs2mem, hs2L2, hs2U, _, _, hs2Acc⟩
      have hs2V0 : s2.regs stV = 0 := by simp only [Cond.holds_lt, hs2Env.hzero] at hstopIn; omega
      have hs2Res : s2.regs stRes = max (s.regs stRes) (remIn (s.regs stU) (j + n)) := by
        simpa [hs2V0, remIn] using hs2Acc
      have hdivU : ExecWithin w (ram[ stU ← stU / stTwo ]) s2
          (s2.set stU (s.regs stU / 2)) 1 := by
        wram_exec [hs2U, hs2Env.htwo]
      let s3 := s2.set stU (s.regs stU / 2)
      have hallOut : ExecWithin w seg2DQueryOuter s s3 ((Nat.log 2 n + 2) * 10 + 8) := by
        have hμ : log2Steps (s1.regs stV) ≤ Nat.log 2 n + 2 := by
          change log2Steps (j + n) ≤ _
          exact (log2Steps_mono (by omega : j + n ≤ 2 * n)).trans (log2Steps_two_mul_le hn)
        have hmul : log2Steps (s1.regs stV) * (8 + 2) ≤ (Nat.log 2 n + 2) * 10 :=
          Nat.mul_le_mul_right 10 hμ
        exact (hstep1.seq (hs2.seq hdivU)).mono (by omega)
      have hremOut_step : max (remIn (s.regs stU) (j + n)) (remOut (s.regs stU / 2)) =
          remOut (s.regs stU) := by
        have hne : s.regs stU ≠ 0 := by omega
        simpa only [remOut, hne, ↓reduceIte] using
          sup_range_step (f := fun u ↦ remIn u (j + n)) hsUpos
      refine ⟨s3, hallOut, ⟨hs2Env.of_exec hdivU (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hs2mem, hs2L2,
        by change s.regs stU / 2 < 2 * m; omega, ?_⟩,
        by change log2Steps (s.regs stU / 2) < _; exact log2Steps_div_two_lt hsUpos⟩
      change max (s2.regs stRes) (remOut (s.regs stU / 2)) = _
      rw [hs2Res, max_assoc, hremOut_step, hsAcc])
    ⟨hEnv0, rfl, hL2, by change i + m < 2 * m; omega,
      by change max 0 (remOut (i + m)) = _; simp [hrem0]⟩
  rcases hPy with ⟨hyEnv, hymem, _, _, hyAcc⟩
  have hyU0 : y.regs stU = 0 := by simp only [Cond.holds_lt, hyEnv.hzero] at hstop; omega
  have hμ_out : log2Steps (x0.regs stU) ≤ Nat.log 2 m + 2 := by
    change log2Steps (i + m) ≤ _
    exact (log2Steps_mono (by omega : i + m ≤ 2 * m)).trans (log2Steps_two_mul_le hm)
  have hmul_out : log2Steps (x0.regs stU) * ((Nat.log 2 n + 2) * 10 + 8 + 2) ≤
      (Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 10 + 10) :=
    Nat.mul_le_mul_right _ hμ_out
  have hall : ExecWithin w seg2DQueryCode x y
      ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 10 + 10) + 6) :=
    (hpre.seq hy).mono (by omega)
  obtain ⟨_, -, he⟩ := id hall
  refine ⟨y, hall, hymem, by simpa [hyU0, remOut] using hyAcc, hyEnv, fun r hr ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact he.regs_eq (by decide)

/-! ### Word-RAM 2D Range-Max Update (`seg2DUpdateCode`) -/

/-- Point-max update of cell `mem[stS2 + regIdx]` with `stVal` (5 instructions). -/
private def seg2DMaxCell (regIdx : Fin 26) : Code .standard 26 :=
  .seq (ram[ stS0 ← stS2 + regIdx; stS1 ← *stS0 ])
    (.branch (.lt stS1 stVal) (ram[ *stS0 ← stVal ]) (ram[ stS0 ← stZero ]))

/-- Inner 1D segment-tree update loop on row `stU` across `[stL2, stR2)` with `stVal`. -/
private def seg2DUpdate1DBody : Code .standard 26 :=
  .seq (ram[ stS0 ← stL2C % stTwo ])
    (.seq (.branch (.eq stS0 stOne)
        (.seq (seg2DMaxCell stL2C) (ram[ stL2C ← stL2C + stOne ]))
        (ram[ stS0 ← stZero ]))
      (.seq (ram[ stS0 ← stR2C % stTwo ])
        (.seq (.branch (.eq stS0 stOne)
            (.seq (ram[ stR2C ← stR2C - stOne ]) (seg2DMaxCell stR2C))
            (ram[ stS0 ← stZero ]))
          (ram[ stL2C ← stL2C / stTwo; stR2C ← stR2C / stTwo ]))))

private def seg2DUpdate1D (regRow : Fin 26) : Code .standard 26 :=
  .seq (ram[ stS2 ← regRow * stTwoN; stS2 ← stBase + stS2;
             stL2C ← stL2 + stN; stR2C ← stR2 + stN ])
    (.loop (.lt stL2C stR2C) seg2DUpdate1DBody)

private def seg2DUpdateOuter : Code .standard 26 :=
  .seq (ram[ stS0 ← stU % stTwo ])
    (.seq (.branch (.eq stS0 stOne)
        (.seq (seg2DUpdate1D stU) (ram[ stU ← stU + stOne ]))
        (ram[ stS0 ← stZero ]))
      (.seq (ram[ stS0 ← stV % stTwo ])
        (.seq (.branch (.eq stS0 stOne)
            (.seq (ram[ stV ← stV - stOne ]) (seg2DUpdate1D stV))
            (ram[ stS0 ← stZero ]))
          (ram[ stU ← stU / stTwo; stV ← stV / stTwo ]))))

/-- Standard-basis Word-RAM subroutine applying `segUpdateTable T m n l₁ r₁ l₂ r₂ val`
in place on the `(2 * m) × (2 * n)` tree table at `stBase` in `O((log m + 1) * (log n + 1))`
instructions. -/
public def seg2DUpdateCode : Code .standard 26 :=
  .seq (ram[ stU ← stL1 + stM; stV ← stR1 + stM ])
    (.loop (.lt stU stV) seg2DUpdateOuter)

/-- Pure algebraic helper for the 3-way `max` update in one step of `segCover`. -/
private theorem seg_step_max_eq (a val : ℕ) (pL pR pRec : Prop)
    [Decidable pL] [Decidable pR] [Decidable pRec] :
    (if pRec then
      max (if pR then max (if pL then max a val else a) val
        else if pL then max a val else a) val
    else if pR then max (if pL then max a val else a) val
      else if pL then max a val else a) =
      if pL ∨ pR ∨ pRec then max a val else a := by
  by_cases hL : pL <;> by_cases hR : pR <;> by_cases hRec : pRec <;>
    simp [hL, hR, hRec]

/-- Helper: `seg2DMaxCell regIdx` updates `mem[base + u * (2 * n) + v]` to `max old val`. -/
private theorem exec_seg2DMaxCell {base m n u v val w : ℕ} {regIdx : Fin 26}
    (_hreg : regIdx = stL2C ∨ regIdx = stR2C)
    (hu : u < 2 * m) (hv : v < 2 * n)
    {x : Data 26} (hEnv : Seg2DEnv base m n x)
    (hS2 : x.regs stS2 = base + u * (2 * n)) (hIdx : x.regs regIdx = v)
    (hVal : x.regs stVal = val)
    (hFit : Fits w (base + 4 * m * n + 2 * m + 2 * n + 8)) :
    ∃ y, ExecWithin w (seg2DMaxCell regIdx) x y 5 ∧
      y.mem = Function.update x.mem (base + u * (2 * n) + v)
        (max (x.mem (base + u * (2 * n) + v)) val) ∧
      (∀ r : Fin 26, r ≠ stS0 → r ≠ stS1 → y.regs r = x.regs r) := by
  have hlt : u * (2 * n) + v < 4 * m * n := by
    have h1 := matIdx_lt hu hv; nlinarith
  have hload : ExecWithin w (ram[ stS0 ← stS2 + regIdx; stS1 ← *stS0 ]) x
      ((x.set stS0 (base + u * (2 * n) + v)).set stS1 (x.mem (base + u * (2 * n) + v))) 2 := by
    wram_exec [hS2, hIdx]
  let x1 := (x.set stS0 (base + u * (2 * n) + v)).set stS1 (x.mem (base + u * (2 * n) + v))
  by_cases hltv : x.mem (base + u * (2 * n) + v) < val
  · have hc : (Cond.lt stS1 stVal).Holds x1 := by
      rw [Cond.holds_lt]; change _ < x.regs stVal; rw [hVal]; exact hltv
    have hst : ExecWithin (B := .standard) w (ram[ *stS0 ← stVal ]) x1
        (x1.write (base + u * (2 * n) + v) val) 1 := by
      wram_exec [show x1.regs stS0 = base + u * (2 * n) + v from rfl,
        show x1.regs stVal = val from hVal]
    refine ⟨x1.write (base + u * (2 * n) + v) val,
      (hload.seq (ExecWithin.branch_pos hc hst)).mono (by omega),
      by change Function.update x.mem _ val = _; congr 1; omega,
      fun r hr0 hr1 ↦ by simp [x1, hr0, hr1]⟩
  · have hc : ¬(Cond.lt stS1 stVal).Holds x1 := by
      rw [Cond.holds_lt]; change ¬_ < x.regs stVal; rw [hVal]; exact hltv
    have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) x1 (x1.set stS0 0) 1 := by
      wram_exec [show x1.regs stZero = 0 from hEnv.hzero]
    refine ⟨x1.set stS0 0, (hload.seq (ExecWithin.branch_neg hc hst)).mono (by omega), ?_,
      fun r hr0 hr1 ↦ by simp [x1, hr0, hr1]⟩
    have hmax : max (x.mem (base + u * (2 * n) + v)) val = x.mem (base + u * (2 * n) + v) := by
      omega
    rw [hmax, Function.update_eq_self]
    rfl

/-- Applying 1D row update on row `u` over `segCover L R` to a 2D table `T`. -/
private def rowUpdateTable (T : ℕ → ℕ → ℕ) (u L R val : ℕ) : ℕ → ℕ → ℕ :=
  fun u' v' ↦ if u' = u ∧ v' ∈ segCover L R then max (T u' v') val else T u' v'

/-- Helper: one step of `rowUpdateTable` matches the 1D loop body. -/
private theorem exec_seg2DUpdate1D {base m n u l₂ r₂ val w : ℕ} {regRow : Fin 26}
    (hreg : regRow = stU ∨ regRow = stV)
    (hn : 1 ≤ n) (hu : u < 2 * m) (hlr₂ : l₂ ≤ r₂) (hrm₂ : r₂ ≤ n)
    {T : ℕ → ℕ → ℕ} {x : Data 26} (hEnv : Seg2DEnv base m n x)
    (hRow : x.regs regRow = u) (hL2 : x.regs stL2 = l₂) (hR2 : x.regs stR2 = r₂)
    (hVal : x.regs stVal = val)
    (hMat : MatAt base (2 * m) (2 * n) T x.mem)
    (hFit : Fits w (base + 4 * m * n + 2 * m + 2 * n + 8)) :
    ∃ y, ExecWithin w (seg2DUpdate1D regRow) x y ((Nat.log 2 n + 2) * 24 + 6) ∧
      MatAt base (2 * m) (2 * n) (rowUpdateTable T u (l₂ + n) (r₂ + n) val) y.mem ∧
      Modifies (Block.mk base ((2 * m) * (2 * n))).footprint x.mem y.mem ∧
      Seg2DEnv base m n y ∧
      (∀ r : Fin 26, r ≠ stS0 → r ≠ stS1 → r ≠ stS2 → r ≠ stL2C → r ≠ stR2C →
        y.regs r = x.regs r) := by
  have hrow_le : u * (2 * n) + 2 * n ≤ 4 * m * n := by
    have h1 : (u + 1) * (2 * n) ≤ (2 * m) * (2 * n) := Nat.mul_le_mul_right (2 * n) hu
    nlinarith
  have hpre : ExecWithin w
      (ram[ stS2 ← regRow * stTwoN; stS2 ← stBase + stS2;
            stL2C ← stL2 + stN; stR2C ← stR2 + stN ]) x
      ((((x.set stS2 (u * (2 * n))).set stS2 (base + u * (2 * n))).set
        stL2C (l₂ + n)).set stR2C (r₂ + n)) 4 := by
    wram_exec [hRow, hEnv.htwoN, hEnv.hbase, hL2, hEnv.hn, hR2]
  let x0 := (((x.set stS2 (u * (2 * n))).set stS2 (base + u * (2 * n))).set
    stL2C (l₂ + n)).set stR2C (r₂ + n)
  have hEnv0 : Seg2DEnv base m n x0 :=
    hEnv.of_exec hpre (by rcases hreg with rfl | rfl <;> decide)
      (by rcases hreg with rfl | rfl <;> decide) (by rcases hreg with rfl | rfl <;> decide)
      (by rcases hreg with rfl | rfl <;> decide) (by rcases hreg with rfl | rfl <;> decide)
      (by rcases hreg with rfl | rfl <;> decide) (by rcases hreg with rfl | rfl <;> decide)
  -- Loop invariant: applying `segCover (stL2C) (stR2C)` to current state produces the target table
  let target := rowUpdateTable T u (l₂ + n) (r₂ + n) val
  let P (s : Data 26) : Prop :=
    Seg2DEnv base m n s ∧ s.regs stS2 = base + u * (2 * n) ∧ s.regs stVal = val ∧
    s.regs stL2C ≤ s.regs stR2C ∧ s.regs stR2C ≤ 2 * n ∧
    (∀ u' < 2 * m, ∀ v' < 2 * n,
      (if u' = u ∧ v' ∈ segCover (s.regs stL2C) (s.regs stR2C) then
        max (s.mem (base + u' * (2 * n) + v')) val
      else s.mem (base + u' * (2 * n) + v')) = target u' v') ∧
    Modifies (Block.mk base ((2 * m) * (2 * n))).footprint x.mem s.mem ∧
    (∀ r : Fin 26, r ≠ stS0 → r ≠ stS1 → r ≠ stS2 → r ≠ stL2C → r ≠ stR2C →
      s.regs r = x.regs r)
  obtain ⟨y, hy, hPy, hstop⟩ := ExecWithin.loop_invariant
    (cond := .lt stL2C stR2C) (body := seg2DUpdate1DBody) (T := 22) P
    (fun s ↦ log2Steps (s.regs stR2C))
    (fun s hs hc ↦ by
      rcases hs with ⟨hsEnv, hsS2, hsVal, hsLR, hsRle, hsInv, hsMod, hsRegs⟩
      have hlt : s.regs stL2C < s.regs stR2C := by simpa [Cond.holds_lt] using hc
      set L := s.regs stL2C with hL_eq
      set R := s.regs stR2C with hR_eq
      -- Step A: `if L % 2 == 1`
      have hm1 : ExecWithin w (ram[ stS0 ← stL2C % stTwo ]) s (s.set stS0 (L % 2)) 1 := by
        wram_exec [← hL_eq, hsEnv.htwo]
      let s1 := s.set stS0 (L % 2)
      have hs1Env : Seg2DEnv base m n s1 :=
        hsEnv.of_exec hm1 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      set L' := if L % 2 = 1 then L + 1 else L
      have hA : ∃ s2, ExecWithin w
          (.branch (.eq stS0 stOne)
            (.seq (seg2DMaxCell stL2C) (ram[ stL2C ← stL2C + stOne ]))
            (ram[ stS0 ← stZero ])) s1 s2 8 ∧
          s2.mem = (if L % 2 = 1 then
            Function.update s.mem (base + u * (2 * n) + L)
              (max (s.mem (base + u * (2 * n) + L)) val)
            else s.mem) ∧
          s2.regs stL2C = L' ∧ s2.regs stR2C = R ∧
          s2.regs stS2 = base + u * (2 * n) ∧ s2.regs stVal = val ∧
          Seg2DEnv base m n s2 ∧
          (∀ r : Fin 26, r ≠ stS0 → r ≠ stS1 → r ≠ stL2C → s2.regs r = s.regs r) := by
        by_cases hmod : L % 2 = 1
        · have hcA : (Cond.eq stS0 stOne).Holds s1 := by
            rw [Cond.holds_eq]; change L % 2 = s.regs stOne; rw [hsEnv.hone]; exact hmod
          obtain ⟨sa, hsa, hsamem, hsaregs⟩ :=
            exec_seg2DMaxCell (Or.inl rfl) hu (by omega : L < 2 * n) hs1Env
              (show s1.regs stS2 = _ from hsS2) (show s1.regs stL2C = L from hL_eq.symm)
              (show s1.regs stVal = val from hsVal) hFit
          have hsaL : sa.regs stL2C = L := by
            rw [hsaregs _ (by decide) (by decide)]; exact hL_eq.symm
          have hsa1 : sa.regs stOne = 1 := by
            rw [hsaregs _ (by decide) (by decide)]; exact hsEnv.hone
          have hinc : ExecWithin w (ram[ stL2C ← stL2C + stOne ]) sa (sa.set stL2C (L + 1)) 1 := by
            wram_exec [hsaL, hsa1]
          let s2 := sa.set stL2C (L + 1)
          have hbr : ExecWithin w
              (.branch (.eq stS0 stOne)
                (.seq (seg2DMaxCell stL2C) (ram[ stL2C ← stL2C + stOne ]))
                (ram[ stS0 ← stZero ])) s1 s2 8 :=
            (ExecWithin.branch_pos hcA (hsa.seq hinc)).mono (by omega)
          refine ⟨s2, hbr, by simp only [hmod, ↓reduceIte]; exact hsamem,
            by simp [s2, L', hmod],
            by change sa.regs stR2C = R; rw [hsaregs _ (by decide) (by decide)]; exact hR_eq.symm,
            by change sa.regs stS2 = _; rw [hsaregs _ (by decide) (by decide)]; exact hsS2,
            by change sa.regs stVal = _; rw [hsaregs _ (by decide) (by decide)]; exact hsVal,
            hs1Env.of_exec hbr (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide),
            fun r hr0 hr1 hrL ↦ by
              change (sa.set stL2C (L + 1)).regs r = _
              simp [hrL, hsaregs r hr0 hr1, s1, hr0]⟩
        · have hcA : ¬(Cond.eq stS0 stOne).Holds s1 := by
            rw [Cond.holds_eq]; change L % 2 ≠ s.regs stOne; rw [hsEnv.hone]; exact hmod
          have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) s1 (s1.set stS0 0) 1 := by
            wram_exec [show s1.regs stZero = 0 from hsEnv.hzero]
          let s2 := s1.set stS0 0
          have hbr : ExecWithin w
              (.branch (.eq stS0 stOne)
                (.seq (seg2DMaxCell stL2C) (ram[ stL2C ← stL2C + stOne ]))
                (ram[ stS0 ← stZero ])) s1 s2 8 :=
            (ExecWithin.branch_neg hcA hst).mono (by omega)
          refine ⟨s2, hbr, by simp [hmod, s2, s1],
            by change s.regs stL2C = L'; simp [L', hmod, hL_eq.symm],
            by change s.regs stR2C = R; exact hR_eq.symm, hsS2, hsVal,
            hs1Env.of_exec hbr (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide),
            fun r hr0 _ _ ↦ by simp [s2, s1, hr0]⟩
      obtain ⟨s2, hs2, hs2mem, hs2L, hs2R, hs2S2, hs2Val, hs2Env, hs2regs⟩ := hA
      -- Step B: `if R % 2 == 1`
      have hm2 : ExecWithin w (ram[ stS0 ← stR2C % stTwo ]) s2 (s2.set stS0 (R % 2)) 1 := by
        wram_exec [hs2R, hs2Env.htwo]
      let s3 := s2.set stS0 (R % 2)
      have hs3Env : Seg2DEnv base m n s3 :=
        hs2Env.of_exec hm2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      set R' := if R % 2 = 1 then R - 1 else R
      have hB : ∃ s4, ExecWithin w
          (.branch (.eq stS0 stOne)
            (.seq (ram[ stR2C ← stR2C - stOne ]) (seg2DMaxCell stR2C))
            (ram[ stS0 ← stZero ])) s3 s4 8 ∧
          s4.mem = (if R % 2 = 1 then
            Function.update s2.mem (base + u * (2 * n) + (R - 1))
              (max (s2.mem (base + u * (2 * n) + (R - 1))) val)
            else s2.mem) ∧
          s4.regs stL2C = L' ∧ s4.regs stR2C = R' ∧
          Seg2DEnv base m n s4 ∧
          (∀ r : Fin 26, r ≠ stS0 → r ≠ stS1 → r ≠ stR2C → s4.regs r = s2.regs r) := by
        by_cases hmod : R % 2 = 1
        · have hcB : (Cond.eq stS0 stOne).Holds s3 := by
            rw [Cond.holds_eq]; change R % 2 = s2.regs stOne; rw [hs2Env.hone]; exact hmod
          have hdec : ExecWithin w (ram[ stR2C ← stR2C - stOne ]) s3 (s3.set stR2C (R - 1)) 1 := by
            wram_exec [show s3.regs stR2C = R from hs2R, show s3.regs stOne = 1 from hs2Env.hone]
          let sb := s3.set stR2C (R - 1)
          have hsbEnv : Seg2DEnv base m n sb :=
            hs3Env.of_exec hdec (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
          obtain ⟨s4, hs4, hs4mem, hs4regs⟩ :=
            exec_seg2DMaxCell (Or.inr rfl) hu (by omega : R - 1 < 2 * n) hsbEnv
              (show sb.regs stS2 = _ from hs2S2) rfl (show sb.regs stVal = val from hs2Val) hFit
          have hbr : ExecWithin w
              (.branch (.eq stS0 stOne)
                (.seq (ram[ stR2C ← stR2C - stOne ]) (seg2DMaxCell stR2C))
                (ram[ stS0 ← stZero ])) s3 s4 8 :=
            (ExecWithin.branch_pos hcB (hdec.seq hs4)).mono (by omega)
          refine ⟨s4, hbr, by simp only [hmod, ↓reduceIte]; exact hs4mem,
            by rw [hs4regs _ (by decide) (by decide)]; exact hs2L,
            by rw [hs4regs _ (by decide) (by decide)]; simp [sb, R', hmod],
            hs3Env.of_exec hbr (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide),
            fun r hr0 hr1 hrR ↦ by rw [hs4regs r hr0 hr1]; simp [sb, s3, hr0, hrR]⟩
        · have hcB : ¬(Cond.eq stS0 stOne).Holds s3 := by
            rw [Cond.holds_eq]; change R % 2 ≠ s2.regs stOne; rw [hs2Env.hone]; exact hmod
          have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) s3 (s3.set stS0 0) 1 := by
            wram_exec [show s3.regs stZero = 0 from hs2Env.hzero]
          let s4 := s3.set stS0 0
          have hbr : ExecWithin w
              (.branch (.eq stS0 stOne)
                (.seq (ram[ stR2C ← stR2C - stOne ]) (seg2DMaxCell stR2C))
                (ram[ stS0 ← stZero ])) s3 s4 8 :=
            (ExecWithin.branch_neg hcB hst).mono (by omega)
          refine ⟨s4, hbr, by simp [hmod, s4, s3], hs2L,
            by change s2.regs stR2C = R'; simp [R', hmod, hs2R],
            hs3Env.of_exec hbr (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide),
            fun r hr0 _ _ ↦ by simp [s4, s3, hr0]⟩
      obtain ⟨s4, hs4, hs4mem, hs4L, hs4R, hs4Env, hs4regs⟩ := hB
      -- Step C: halve `stL2C` and `stR2C`
      have hL'R' : L' ≤ R' ∧ R' ≤ R := by simp only [L', R']; split_ifs <;> omega
      have hhalve : ExecWithin w (ram[ stL2C ← stL2C / stTwo; stR2C ← stR2C / stTwo ]) s4
          ((s4.set stL2C (L' / 2)).set stR2C (R' / 2)) 2 := by
        wram_exec [hs4L, hs4Env.htwo, hs4R]
      let t := (s4.set stL2C (L' / 2)).set stR2C (R' / 2)
      have hall : ExecWithin w seg2DUpdate1DBody s t 22 :=
        (hm1.seq (hs2.seq (hm2.seq (hs4.seq hhalve)))).mono (by omega)
      have hmod1 : Modifies (Block.mk base ((2 * m) * (2 * n))).footprint s.mem s2.mem := by
        rw [hs2mem]; split_ifs
        · exact modifies_mat_cell hu (by omega : L < 2 * n)
        · exact fun _ _ ↦ rfl
      have hmod2 : Modifies (Block.mk base ((2 * m) * (2 * n))).footprint s2.mem t.mem := by
        change Modifies _ s2.mem s4.mem
        rw [hs4mem]; split_ifs
        · exact modifies_mat_cell hu (by omega : R - 1 < 2 * n)
        · exact fun _ _ ↦ rfl
      refine ⟨t, hall, ⟨hs4Env.of_exec hhalve (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
        by change s4.regs stS2 = _; rw [hs4regs _ (by decide) (by decide) (by decide)]; exact hs2S2,
        by change s4.regs stVal =
          _; rw [hs4regs _ (by decide) (by decide) (by decide)]; exact hs2Val,
        by change L' / 2 ≤ R' / 2; omega,
        by change R' / 2 ≤ 2 * n; omega, ?_,
        modifies_trans hsMod (modifies_trans hmod1 hmod2),
        fun r hr0 hr1 hr2 hrL hrR ↦ by
          change (s4.set stL2C (L' / 2) |>.set stR2C (R' / 2)).regs r = _
          simp only [Data.set, Function.update_of_ne hrR, Function.update_of_ne hrL]
          rw [hs4regs r hr0 hr1 hrR, hs2regs r hr0 hr1 hrL, hsRegs r hr0 hr1 hr2 hrL hrR]⟩,
        by
          change log2Steps (R' / 2) < log2Steps R
          exact (log2Steps_mono (Nat.div_le_div_right hL'R'.2)).trans_lt
            (log2Steps_div_two_lt (by omega))⟩
      -- Prove the exact table invariant across `(L, R) → (L'/2, R'/2)`
      intro u' hu' v' hv'
      have hspec := hsInv u' hu' v' hv'
      rw [← hspec]
      change (if u' = u ∧ v' ∈ segCover (L' / 2) (R' / 2) then max (s4.mem _) val
        else s4.mem _) =
        (if u' = u ∧ v' ∈ segCover L R then max (s.mem _) val else s.mem _)
      rw [segCover_of_lt hlt]
      have hmem_s2 : s2.mem (base + u' * (2 * n) + v') =
          if u' = u ∧ L % 2 = 1 ∧ v' = L then max (s.mem (base + u' * (2 * n) + v')) val
          else s.mem (base + u' * (2 * n) + v') := by
        rw [hs2mem]
        by_cases h1 : L % 2 = 1
        · rw [ite_eq_left h1]
          by_cases heq : u' = u ∧ v' = L
          · obtain ⟨rfl, rfl⟩ := heq; simp [h1]
          · have hne : u' ≠ u ∨ v' ≠ L := by tauto
            rw [update_mat_ne (by omega : L < 2 * n) hv' hne]
            have hf : ¬(u' = u ∧ L % 2 = 1 ∧ v' = L) := by tauto
            rw [ite_eq_right hf]
        · rw [ite_eq_right h1]
          have hf : ¬(u' = u ∧ L % 2 = 1 ∧ v' = L) := by tauto
          rw [ite_eq_right hf]
      have hmem_s4 : s4.mem (base + u' * (2 * n) + v') =
          if u' = u ∧ R % 2 = 1 ∧ v' = R - 1 then max (s2.mem (base + u' * (2 * n) + v')) val
          else s2.mem (base + u' * (2 * n) + v') := by
        rw [hs4mem]
        by_cases h2 : R % 2 = 1
        · rw [ite_eq_left h2]
          by_cases heq : u' = u ∧ v' = R - 1
          · obtain ⟨rfl, rfl⟩ := heq; simp [h2]
          · have hne : u' ≠ u ∨ v' ≠ R - 1 := by tauto
            rw [update_mat_ne (by omega : R - 1 < 2 * n) hv' hne]
            have hf : ¬(u' = u ∧ R % 2 = 1 ∧ v' = R - 1) := by tauto
            rw [ite_eq_right hf]
        · rw [ite_eq_right h2]
          have hf : ¬(u' = u ∧ R % 2 = 1 ∧ v' = R - 1) := by tauto
          rw [ite_eq_right hf]
      rw [hmem_s4, hmem_s2]
      by_cases huEq : u' = u
      · subst huEq
        simp only [true_and, Finset.mem_union]
        rw [seg_step_max_eq]
        congr 1; apply propext
        by_cases h1 : L % 2 = 1 <;> by_cases h2 : R % 2 = 1 <;> simp [L', R', h1, h2]; tauto
      · simp [huEq])
    ⟨hEnv0, rfl, hVal, by change l₂ + n ≤ r₂ + n; omega, by change r₂ + n ≤ 2 * n; omega,
      fun u' hu' v' hv' ↦ by
        change (if u' = u ∧ v' ∈ segCover (l₂ + n) (r₂ + n) then max (x.mem _) val else x.mem _) = _
        rw [hMat.get u' hu' v' hv']; rfl,
      fun _ _ ↦ rfl,
      fun r _ _ hr2 hrL hrR ↦ by simp [x0, hr2, hrL, hrR]⟩
  rcases hPy with ⟨hyEnv, _, _, _, _, hyInv, hyMod, hyRegs⟩
  have hge : y.regs stR2C ≤ y.regs stL2C := by simpa [Cond.holds_lt] using hstop
  have hμ : log2Steps (x0.regs stR2C) ≤ Nat.log 2 n + 2 := by
    change log2Steps (r₂ + n) ≤ _
    exact (log2Steps_mono (by omega : r₂ + n ≤ 2 * n)).trans (log2Steps_two_mul_le hn)
  have hmul : log2Steps (x0.regs stR2C) * (22 + 2) ≤ (Nat.log 2 n + 2) * 24 :=
    Nat.mul_le_mul_right 24 hμ
  refine ⟨y, (hpre.seq hy).mono (by omega), ⟨fun u' hu' v' hv' ↦ ?_⟩, hyMod, hyEnv, hyRegs⟩
  have h := hyInv u' hu' v' hv'
  rw [segCover_of_ge hge] at h
  simpa using h

/-- Execution certificate for `seg2DUpdateCode`: applies `segUpdateTable T m n l₁ r₁ l₂ r₂ val`
in place on the `(2 * m) × (2 * n)` table at `base` in at most
`(Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 48 + 26) + 6` standard-basis Word-RAM instructions,
modifying only `Block base ((2 * m) * (2 * n))` and preserving all caller registers. -/
public theorem exec_seg2DUpdate {base m n l₁ r₁ l₂ r₂ val w : ℕ} {T : ℕ → ℕ → ℕ} {x : Data 26}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hlr₁ : l₁ ≤ r₁) (hrm₁ : r₁ ≤ m)
    (hlr₂ : l₂ ≤ r₂) (hrm₂ : r₂ ≤ n)
    (hEnv : Seg2DEnv base m n x)
    (hL1 : x.regs stL1 = l₁) (hR1 : x.regs stR1 = r₁)
    (hL2 : x.regs stL2 = l₂) (hR2 : x.regs stR2 = r₂) (hVal : x.regs stVal = val)
    (hMat : MatAt base (2 * m) (2 * n) T x.mem)
    (hFit : Fits w (base + 4 * m * n + 2 * m + 2 * n + 8)) :
    ∃ y, ExecWithin w seg2DUpdateCode x y
        ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 48 + 26) + 6) ∧
      MatAt base (2 * m) (2 * n) (segUpdateTable T m n l₁ r₁ l₂ r₂ val) y.mem ∧
      Modifies (Block.mk base ((2 * m) * (2 * n))).footprint x.mem y.mem ∧
      Seg2DEnv base m n y ∧
      (∀ r : Fin 26, r ∈ ({stVBase, stWBase, stGCBase, stI, stJ, stAns,
          stL1, stR1, stL2, stR2, stVal} : Finset (Fin 26)) → y.regs r = x.regs r) := by
  have hpre : ExecWithin w (ram[ stU ← stL1 + stM; stV ← stR1 + stM ]) x
      ((x.set stU (l₁ + m)).set stV (r₁ + m)) 2 := by
    wram_exec [hL1, hEnv.hm, hR1]
  let x0 := (x.set stU (l₁ + m)).set stV (r₁ + m)
  have hEnv0 : Seg2DEnv base m n x0 :=
    hEnv.of_exec hpre (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let target := segUpdateTable T m n l₁ r₁ l₂ r₂ val
  let P (s : Data 26) : Prop :=
    Seg2DEnv base m n s ∧ s.regs stL2 = l₂ ∧ s.regs stR2 = r₂ ∧ s.regs stVal = val ∧
    s.regs stU ≤ s.regs stV ∧ s.regs stV ≤ 2 * m ∧
    (∀ u' < 2 * m, ∀ v' < 2 * n,
      (if u' ∈ segCover (s.regs stU) (s.regs stV) ∧ v' ∈ segCover (l₂ + n) (r₂ + n) then
        max (s.mem (base + u' * (2 * n) + v')) val
      else s.mem (base + u' * (2 * n) + v')) = target u' v') ∧
    Modifies (Block.mk base ((2 * m) * (2 * n))).footprint x.mem s.mem
  obtain ⟨y, hy, hPy, hstop⟩ := ExecWithin.loop_invariant
    (cond := .lt stU stV) (body := seg2DUpdateOuter)
    (T := (Nat.log 2 n + 2) * 48 + 24) P (fun s ↦ log2Steps (s.regs stV))
    (fun s hs hc ↦ by
      rcases hs with ⟨hsEnv, hsL2, hsR2, hsVal, hsUV, hsVle, hsInv, hsMod⟩
      have hlt : s.regs stU < s.regs stV := by simpa [Cond.holds_lt] using hc
      set U := s.regs stU with hU_eq
      set V := s.regs stV with hV_eq
      let Ts : ℕ → ℕ → ℕ := fun u' v' ↦ s.mem (base + u' * (2 * n) + v')
      have hMatS : MatAt base (2 * m) (2 * n) Ts s.mem := ⟨fun _ _ _ _ ↦ rfl⟩
      -- Step A: `if U % 2 == 1`
      have hm1 : ExecWithin w (ram[ stS0 ← stU % stTwo ]) s (s.set stS0 (U % 2)) 1 := by
        wram_exec [← hU_eq, hsEnv.htwo]
      let s1 := s.set stS0 (U % 2)
      have hs1Env : Seg2DEnv base m n s1 :=
        hsEnv.of_exec hm1 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      set U' := if U % 2 = 1 then U + 1 else U
      let T2 : ℕ → ℕ → ℕ :=
        if U % 2 = 1 then rowUpdateTable Ts U (l₂ + n) (r₂ + n) val else Ts
      have hA : ∃ s2, ExecWithin w
          (.branch (.eq stS0 stOne)
            (.seq (seg2DUpdate1D stU) (ram[ stU ← stU + stOne ]))
            (ram[ stS0 ← stZero ])) s1 s2 ((Nat.log 2 n + 2) * 24 + 9) ∧
          MatAt base (2 * m) (2 * n) T2 s2.mem ∧
          Modifies (Block.mk base ((2 * m) * (2 * n))).footprint s.mem s2.mem ∧
          s2.regs stU = U' ∧ s2.regs stV = V ∧
          s2.regs stL2 = l₂ ∧ s2.regs stR2 = r₂ ∧ s2.regs stVal = val ∧
          Seg2DEnv base m n s2 := by
        by_cases hmod : U % 2 = 1
        · have hcA : (Cond.eq stS0 stOne).Holds s1 := by
            rw [Cond.holds_eq]; change U % 2 = s.regs stOne; rw [hsEnv.hone]; exact hmod
          obtain ⟨sa, hsa, hsaMat, hsaMod, hsaEnv, hsaregs⟩ :=
            exec_seg2DUpdate1D (Or.inl rfl) hn (by omega : U < 2 * m) hlr₂ hrm₂ hs1Env
              (show s1.regs stU = U from hU_eq.symm) hsL2 hsR2 hsVal hMatS hFit
          have hsaU : sa.regs stU = U := by
            rw [hsaregs _ (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact hU_eq.symm
          have hinc : ExecWithin w (ram[ stU ← stU + stOne ]) sa (sa.set stU (U + 1)) 1 := by
            wram_exec [hsaU, hsaEnv.hone]
          let s2 := sa.set stU (U + 1)
          have hbr : ExecWithin w
              (.branch (.eq stS0 stOne)
                (.seq (seg2DUpdate1D stU) (ram[ stU ← stU + stOne ]))
                (ram[ stS0 ← stZero ])) s1 s2 ((Nat.log 2 n + 2) * 24 + 9) :=
            (ExecWithin.branch_pos hcA (hsa.seq hinc)).mono (by omega)
          refine ⟨s2, hbr, by change MatAt base (2 * m) (2 * n) T2 sa.mem; simpa [T2,
            hmod] using hsaMat,
            hsaMod,
            by simp [s2, U', hmod],
            by change sa.regs stV = V
               rw [hsaregs _ (by decide) (by decide) (by decide) (by decide) (by decide)]
               exact hV_eq.symm,
            by change sa.regs stL2 = l₂
               rw [hsaregs _ (by decide) (by decide) (by decide) (by decide)
                 (by decide)]; exact hsL2,
            by change sa.regs stR2 = r₂
               rw [hsaregs _ (by decide) (by decide) (by decide) (by decide)
                 (by decide)]; exact hsR2,
            by change sa.regs stVal = val
               rw [hsaregs _ (by decide) (by decide) (by decide) (by decide)
                 (by decide)]; exact hsVal,
            hsaEnv.of_exec hinc (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)⟩
        · have hcA : ¬(Cond.eq stS0 stOne).Holds s1 := by
            rw [Cond.holds_eq]; change U % 2 ≠ s.regs stOne; rw [hsEnv.hone]; exact hmod
          have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) s1 (s1.set stS0 0) 1 := by
            wram_exec [show s1.regs stZero = 0 from hsEnv.hzero]
          let s2 := s1.set stS0 0
          have hbr : ExecWithin w
              (.branch (.eq stS0 stOne)
                (.seq (seg2DUpdate1D stU) (ram[ stU ← stU + stOne ]))
                (ram[ stS0 ← stZero ])) s1 s2 ((Nat.log 2 n + 2) * 24 + 9) :=
            (ExecWithin.branch_neg hcA hst).mono (by omega)
          refine ⟨s2, hbr, by change MatAt base (2 * m) (2 * n) T2 s.mem; simpa [T2,
            hmod] using hMatS,
            fun _ _ ↦ rfl,
            by change s.regs stU = U'; simp [U', hmod, hU_eq.symm], hV_eq.symm, hsL2, hsR2, hsVal,
            hs1Env.of_exec hbr (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)⟩
      obtain ⟨s2, hs2, hMat2, hModA, hs2U, hs2V, hs2L2, hs2R2, hs2Val, hs2Env⟩ := hA
      -- Step B: `if V % 2 == 1`
      have hm2 : ExecWithin w (ram[ stS0 ← stV % stTwo ]) s2 (s2.set stS0 (V % 2)) 1 := by
        wram_exec [hs2V, hs2Env.htwo]
      let s3 := s2.set stS0 (V % 2)
      have hs3Env : Seg2DEnv base m n s3 :=
        hs2Env.of_exec hm2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      set V' := if V % 2 = 1 then V - 1 else V
      let T4 : ℕ → ℕ → ℕ :=
        if V % 2 = 1 then rowUpdateTable T2 (V - 1) (l₂ + n) (r₂ + n) val else T2
      have hB : ∃ s4, ExecWithin w
          (.branch (.eq stS0 stOne)
            (.seq (ram[ stV ← stV - stOne ]) (seg2DUpdate1D stV))
            (ram[ stS0 ← stZero ])) s3 s4 ((Nat.log 2 n + 2) * 24 + 9) ∧
          MatAt base (2 * m) (2 * n) T4 s4.mem ∧
          Modifies (Block.mk base ((2 * m) * (2 * n))).footprint s2.mem s4.mem ∧
          s4.regs stU = U' ∧ s4.regs stV = V' ∧
          s4.regs stL2 = l₂ ∧ s4.regs stR2 = r₂ ∧ s4.regs stVal = val ∧
          Seg2DEnv base m n s4 := by
        by_cases hmod : V % 2 = 1
        · have hcB : (Cond.eq stS0 stOne).Holds s3 := by
            rw [Cond.holds_eq]; change V % 2 = s2.regs stOne; rw [hs2Env.hone]; exact hmod
          have hdec : ExecWithin w (ram[ stV ← stV - stOne ]) s3 (s3.set stV (V - 1)) 1 := by
            wram_exec [show s3.regs stV = V from hs2V, show s3.regs stOne = 1 from hs2Env.hone]
          let sb := s3.set stV (V - 1)
          have hsbEnv : Seg2DEnv base m n sb :=
            hs3Env.of_exec hdec (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
          obtain ⟨s4, hs4, hs4Mat, hs4Mod, hs4Env, hs4regs⟩ :=
            exec_seg2DUpdate1D (Or.inr rfl) hn (by omega : V - 1 < 2 * m) hlr₂ hrm₂ hsbEnv
              rfl hs2L2 hs2R2 hs2Val hMat2 hFit
          have hbr : ExecWithin w
              (.branch (.eq stS0 stOne)
                (.seq (ram[ stV ← stV - stOne ]) (seg2DUpdate1D stV))
                (ram[ stS0 ← stZero ])) s3 s4 ((Nat.log 2 n + 2) * 24 + 9) :=
            (ExecWithin.branch_pos hcB (hdec.seq hs4)).mono (by omega)
          refine ⟨s4, hbr, by simpa [T4, hmod] using hs4Mat, hs4Mod,
            by rw [hs4regs _ (by decide) (by decide) (by decide) (by decide)
              (by decide)]; exact hs2U,
            by rw [hs4regs _ (by decide) (by decide) (by decide) (by decide) (by decide)]
               simp [sb, V', hmod],
            by rw [hs4regs _ (by decide) (by decide) (by decide) (by decide)
              (by decide)]; exact hs2L2,
            by rw [hs4regs _ (by decide) (by decide) (by decide) (by decide)
              (by decide)]; exact hs2R2,
            by rw [hs4regs _ (by decide) (by decide) (by decide) (by decide)
              (by decide)]; exact hs2Val,
            hs4Env⟩
        · have hcB : ¬(Cond.eq stS0 stOne).Holds s3 := by
            rw [Cond.holds_eq]; change V % 2 ≠ s2.regs stOne; rw [hs2Env.hone]; exact hmod
          have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) s3 (s3.set stS0 0) 1 := by
            wram_exec [show s3.regs stZero = 0 from hs2Env.hzero]
          let s4 := s3.set stS0 0
          have hbr : ExecWithin w
              (.branch (.eq stS0 stOne)
                (.seq (ram[ stV ← stV - stOne ]) (seg2DUpdate1D stV))
                (ram[ stS0 ← stZero ])) s3 s4 ((Nat.log 2 n + 2) * 24 + 9) :=
            (ExecWithin.branch_neg hcB hst).mono (by omega)
          refine ⟨s4, hbr, by change MatAt base (2 * m) (2 * n) T4 s2.mem; simpa [T4,
            hmod] using hMat2,
            fun _ _ ↦ rfl,
            hs2U, by change s2.regs stV = V'; simp [V', hmod, hs2V], hs2L2, hs2R2, hs2Val,
            hs3Env.of_exec hbr (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)⟩
      obtain ⟨s4, hs4, hMat4, hModB, hs4U, hs4V, hs4L2, hs4R2, hs4Val, hs4Env⟩ := hB
      -- Step C: halve `stU` and `stV`
      have hU'V' : U' ≤ V' ∧ V' ≤ V := by simp only [U', V']; split_ifs <;> omega
      have hhalve : ExecWithin w (ram[ stU ← stU / stTwo; stV ← stV / stTwo ]) s4
          ((s4.set stU (U' / 2)).set stV (V' / 2)) 2 := by
        wram_exec [hs4U, hs4Env.htwo, hs4V]
      let t := (s4.set stU (U' / 2)).set stV (V' / 2)
      have hall : ExecWithin w seg2DUpdateOuter s t ((Nat.log 2 n + 2) * 48 + 24) :=
        (hm1.seq (hs2.seq (hm2.seq (hs4.seq hhalve)))).mono (by omega)
      refine ⟨t, hall, ⟨hs4Env.of_exec hhalve (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hs4L2, hs4R2, hs4Val,
        by change U' / 2 ≤ V' / 2; omega, by change V' / 2 ≤ 2 * m; omega, ?_,
        modifies_trans hsMod (modifies_trans hModA hModB)⟩,
        by
          change log2Steps (V' / 2) < log2Steps V
          exact (log2Steps_mono (Nat.div_le_div_right hU'V'.2)).trans_lt
            (log2Steps_div_two_lt (by omega))⟩
      intro u' hu' v' hv'
      have hspec := hsInv u' hu' v' hv'
      rw [← hspec]
      change (if u' ∈ segCover (U' / 2) (V' / 2) ∧ v' ∈ segCover (l₂ + n) (r₂ + n) then
          max (s4.mem (base + u' * (2 * n) + v')) val
        else s4.mem (base + u' * (2 * n) + v')) =
        (if u' ∈ segCover U V ∧ v' ∈ segCover (l₂ + n) (r₂ + n) then
          max (Ts u' v') val
        else Ts u' v')
      rw [hMat4.get u' hu' v' hv', segCover_of_lt hlt]
      by_cases hvIn : v' ∈ segCover (l₂ + n) (r₂ + n)
      · have hT2 : T2 u' v' = if U % 2 = 1 ∧ u' = U then max (Ts u' v') val else Ts u' v' := by
          by_cases h1 : U % 2 = 1 <;> simp [T2, h1, rowUpdateTable, hvIn]
        have hT4 : T4 u' v' =
            if V % 2 = 1 ∧ u' = V - 1 then max (T2 u' v') val else T2 u' v' := by
          by_cases h2 : V % 2 = 1 <;> simp [T4, h2, rowUpdateTable, hvIn]
        simp only [hvIn, and_true, hT4, hT2, Finset.mem_union]
        rw [seg_step_max_eq]
        congr 1; apply propext
        by_cases h1 : U % 2 = 1 <;> by_cases h2 : V % 2 = 1 <;> simp [U', V', h1, h2]; tauto
      · have hT2 : T2 u' v' = Ts u' v' := by
          by_cases h1 : U % 2 = 1 <;> simp [T2, h1, rowUpdateTable, hvIn]
        have hT4 : T4 u' v' = T2 u' v' := by
          by_cases h2 : V % 2 = 1 <;> simp [T4, h2, rowUpdateTable, hvIn]
        simp only [hvIn, and_false, ↓reduceIte, hT4, hT2])
    ⟨hEnv0, hL2, hR2, hVal, by change l₁ + m ≤ r₁ + m; omega, by change r₁ + m ≤ 2 * m; omega,
      fun u' hu' v' hv' ↦ by
        change (if u' ∈ segCover (l₁ + m) (r₁ + m) ∧ v' ∈ segCover (l₂ + n) (r₂ + n) then
          max (x.mem _) val else x.mem _) = _
        rw [hMat.get u' hu' v' hv']; rfl,
      fun _ _ ↦ rfl⟩
  rcases hPy with ⟨hyEnv, _, _, _, _, _, hyInv, hyMod⟩
  have hge : y.regs stV ≤ y.regs stU := by simpa [Cond.holds_lt] using hstop
  have hμ : log2Steps (x0.regs stV) ≤ Nat.log 2 m + 2 := by
    change log2Steps (r₁ + m) ≤ _
    exact (log2Steps_mono (by omega : r₁ + m ≤ 2 * m)).trans (log2Steps_two_mul_le hm)
  have hmul : log2Steps (x0.regs stV) * ((Nat.log 2 n + 2) * 48 + 24 + 2) ≤
      (Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 48 + 26) :=
    Nat.mul_le_mul_right _ hμ
  have hall : ExecWithin w seg2DUpdateCode x y
      ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 48 + 26) + 6) :=
    (hpre.seq hy).mono (by omega)
  obtain ⟨_, -, he⟩ := id hall
  refine ⟨y, hall, ⟨fun u' hu' v' hv' ↦ ?_⟩, hyMod, hyEnv, fun r hr ↦ ?_⟩
  · have h := hyInv u' hu' v' hv'
    rw [segCover_of_ge hge] at h
    simpa using h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact he.regs_eq (by decide)

end Papers.arxiv_2304_05270
