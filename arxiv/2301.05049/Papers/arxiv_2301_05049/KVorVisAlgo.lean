module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.VorVisAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(n + (m^2 + k_c) log n)` Higher-Order Voronoi Visibility Map Algorithm (Theorem 3)

This module implements and verifies the `k`th-order Voronoi visibility map algorithm
(`arXiv:2301.05049`, Section 4.1, **Theorem 3**, `main.tex:648-650`).

Using two dynamic-order `AVLTree (Fin n)` structures `(HTop, HRest)` maintaining the partition of
the active visible viewpoints `V(t)` into the `min k |V(t)|` closest viewpoints (`HTop`) and the
remaining visible viewpoints (`HRest`), the sweep-line algorithm outputs a compact differential
representation (`KVorVisMap`) storing the initial top-`k` set on `(T.xMin, q₁)` and the
`(added, removed)` diff at each boundary vertex (`main.tex:642`), achieving
`O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` space independent of `k`.

## Main definitions

* `KVorVisUpdate`, `KVorVisMap`, `KVorVisMap.storageSize`: compact differential output format.
* `reconstructKVorVis`: reconstructs the exact contiguous open-interval decomposition from the
  initial set and boundary diffs.
* `Terrain.computeKVorVis`: complete end-to-end `k`th-order Voronoi visibility map algorithm.

## Main results

* `Terrain.theorem_kVorVis_algorithm`: **Theorem 3** (`main.tex:648-650`).
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Differential Output Representation (`main.tex:642`) -/

section KVorVisData

variable {n : ℕ}

/-- Differential change across a boundary vertex `q` of `VorVis_k(T, P)` (`main.tex:642`):
`added` enters the set of `min k |V(t)|` closest visible viewpoints and `removed` leaves it. -/
structure KVorVisUpdate (n : ℕ) where
  /-- Boundary `x`-coordinate at which the top-`k` set changes. -/
  q : ℝ
  /-- Viewpoints entering the top-`k` visible set across `q`. -/
  added : List (Fin n)
  /-- Viewpoints leaving the top-`k` visible set across `q`. -/
  removed : List (Fin n)

/-- Compact differential representation of `VorVis_k(T, P)` (`main.tex:642`): the initial set of
`min k |V(t)|` closest visible viewpoints on the leftmost interval together with left-to-right
boundary updates. -/
structure KVorVisMap (n : ℕ) where
  /-- Initial list of closest visible viewpoints on the leftmost open interval. -/
  initTop : List (Fin n)
  /-- Left-to-right sequence of differential boundary updates. -/
  updates : List (KVorVisUpdate n)

/-- Total stored size of a `KVorVisMap` (sum of initial list and all boundary diffs). -/
@[expose] def KVorVisMap.storageSize (M : KVorVisMap n) : ℕ :=
  M.initTop.length + (M.updates.map fun u ↦ 1 + u.added.length + u.removed.length).sum

/-- Reconstruct the contiguous open-interval sequence `(a, b, S)` from the initial set and
differential boundary updates by applying `(S \ removed) ∪ added` at each boundary. -/
def reconstructKVorVisAux (qPrev xMax : ℝ) (cur : Finset (Fin n)) :
    List (KVorVisUpdate n) → List (ℝ × ℝ × Finset (Fin n))
  | [] => [(qPrev, xMax, cur)]
  | u :: rest =>
      let next := (cur \ u.removed.toFinset) ∪ u.added.toFinset
      (qPrev, u.q, cur) :: reconstructKVorVisAux u.q xMax next rest

/-- Reconstruct the full contiguous open-interval decomposition of `VorVis_k(T, P)` on
`[T.xMin, T.xMax]` from a compact `KVorVisMap`. -/
def Terrain.reconstructKVorVis (T : Terrain n) (M : KVorVisMap n) :
    List (ℝ × ℝ × Finset (Fin n)) :=
  reconstructKVorVisAux T.xMin T.xMax M.initTop.toFinset M.updates

end KVorVisData

/-! ### Two-Tree Dynamic Top-`k` Maintenance Primitives -/

section TwoTreePrimitives

variable {α : Type} {n : ℕ}

/-- Erase a list of disappearing viewpoints from the two-tree partition `(HTop, HRest)`,
recording viewpoints removed from `HTop` and decrementing `cntTop`. -/
def eraseDisFromPairM [LinearOrder α] :
    List α → AVLTree α → AVLTree α → ℕ → List α →
    TimeM ℕ (AVLTree α × AVLTree α × ℕ × List α)
  | [], HTop, HRest, cntTop, rem => pure (HTop, HRest, cntTop, rem)
  | x :: xs, HTop, HRest, cntTop, rem =>
      avlContainsM x HTop >>= fun inTop ↦
        if inTop then
          avlEraseM x HTop >>= fun HTop' ↦
            eraseDisFromPairM xs HTop' HRest (cntTop - 1) (x :: rem)
        else
          avlContainsM x HRest >>= fun inRest ↦
            if inRest then
              avlEraseM x HRest >>= fun HRest' ↦
                eraseDisFromPairM xs HTop HRest' cntTop rem
            else eraseDisFromPairM xs HTop HRest cntTop rem

private theorem eraseDisFromPairM_spec [LinearOrder α] (H : ℕ)
    (hH : ∀ t : AVLTree α, AVLTree.Valid t → t.cachedHeight ≤ H) (xs : List α)
    (HTop HRest : AVLTree α) (cntTop : ℕ) (rem : List α)
    (hvT : AVLTree.Valid HTop) (hvR : AVLTree.Valid HRest)
    (hdisj : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest))
    (hcnt : cntTop = (AVLTree.elements HTop).card) :
    let res := eraseDisFromPairM xs HTop HRest cntTop rem
    let HTop' := res.ret.1
    let HRest' := res.ret.2.1
    let cnt' := res.ret.2.2.1
    let rem' := res.ret.2.2.2
    res.time ≤ xs.length * (3 * H + 3) ∧
    AVLTree.Valid HTop' ∧
    AVLTree.Valid HRest' ∧
    Disjoint (AVLTree.elements HTop') (AVLTree.elements HRest') ∧
    cnt' = (AVLTree.elements HTop').card ∧
    rem'.length ≤ rem.length + xs.length ∧
    AVLTree.elements HTop' = AVLTree.elements HTop \ xs.toFinset ∧
    AVLTree.elements HRest' = AVLTree.elements HRest \ xs.toFinset ∧
    (∀ y, y ∈ rem' ↔ y ∈ rem ∨ (y ∈ AVLTree.elements HTop ∧ y ∈ xs)) := by
  induction xs generalizing HTop HRest cntTop rem with
  | nil =>
    simp [eraseDisFromPairM, hvT, hvR, hdisj, hcnt]
  | cons x rest ih =>
    have hcT := avlContainsM_spec hvT x
    have hhT := hH HTop hvT
    have hhR := hH HRest hvR
    unfold eraseDisFromPairM
    simp only [TimeM.time_bind, TimeM.ret_bind, List.length_cons, List.toFinset_cons, List.mem_cons]
    split_ifs with hT
    · have hxT : x ∈ AVLTree.elements HTop := hcT.2.mp hT
      have hx_not_R : x ∉ AVLTree.elements HRest := Finset.disjoint_left.mp hdisj hxT
      have her := avlEraseM_spec hvT x
      set HTop1 := (avlEraseM x HTop).ret
      have hT1_el : AVLTree.elements HTop1 = (AVLTree.elements HTop).erase x := her.2.2.2
      have hdisj1 : Disjoint (AVLTree.elements HTop1) (AVLTree.elements HRest) := by
        rw [hT1_el]; exact Finset.disjoint_of_subset_left (Finset.erase_subset ..) hdisj
      have hcnt1 : cntTop - 1 = (AVLTree.elements HTop1).card := by
        rw [hT1_el, Finset.card_erase_of_mem hxT, hcnt]
      have hrec := ih HTop1 HRest (cntTop - 1) (x :: rem) her.2.2.1 hvR hdisj1 hcnt1
      dsimp only at hrec ⊢
      simp only [TimeM.time_bind, TimeM.ret_bind]
      refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
        Nat.le_trans hrec.2.2.2.2.2.1 (by simp only [List.length_cons]; omega), ?_, ?_, ?_⟩
      · have h1 := hcT.1; have h2 := her.1; have h3 := hrec.1
        nlinarith only [h1, h2, h3, hhT]
      · rw [hrec.2.2.2.2.2.2.1, hT1_el]; ext y; simp; tauto
      · rw [hrec.2.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
          List.mem_toFinset]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim
          (fun hyx ↦ hx_not_R (hyx ▸ h1)) h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inr h)⟩⟩
      · intro y; rw [hrec.2.2.2.2.2.2.2.2 y, List.mem_cons, hT1_el, Finset.mem_erase]
        by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
    · have hx_not_T : x ∉ AVLTree.elements HTop := fun h ↦ hT (hcT.2.mpr h)
      have hcR := avlContainsM_spec hvR x
      simp only [TimeM.time_bind, TimeM.ret_bind]
      split_ifs with hR
      · have hxR : x ∈ AVLTree.elements HRest := hcR.2.mp hR
        have her := avlEraseM_spec hvR x
        set HRest1 := (avlEraseM x HRest).ret
        have hR1_el : AVLTree.elements HRest1 = (AVLTree.elements HRest).erase x := her.2.2.2
        have hdisj1 : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest1) := by
          rw [hR1_el]; exact Finset.disjoint_of_subset_right (Finset.erase_subset ..) hdisj
        have hrec := ih HTop HRest1 cntTop rem hvT her.2.2.1 hdisj1 hcnt
        dsimp only at hrec ⊢
        simp only [TimeM.time_bind, TimeM.ret_bind]
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          Nat.le_trans hrec.2.2.2.2.2.1 (by omega), ?_, ?_, ?_⟩
        · have h1 := hcT.1; have h2 := hcR.1; have h3 := her.1; have h4 := hrec.1
          nlinarith only [h1, h2, h3, h4, hhT, hhR]
        · rw [hrec.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]; by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
        · rw [hrec.2.2.2.2.2.2.2.1, hR1_el]; ext y; simp; tauto
        · intro y; rw [hrec.2.2.2.2.2.2.2.2 y]
          by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
      · have hx_not_R : x ∉ AVLTree.elements HRest := fun h ↦ hR (hcR.2.mpr h)
        have hrec := ih HTop HRest cntTop rem hvT hvR hdisj hcnt
        dsimp only at hrec ⊢
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          by have := hrec.2.2.2.2.2.1; omega, ?_, ?_, ?_⟩
        · have h1 := hcT.1; have h2 := hcR.1; have h3 := hrec.1
          nlinarith only [h1, h2, h3, hhT, hhR]
        · rw [hrec.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]; by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
        · rw [hrec.2.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]; by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
        · intro y; rw [hrec.2.2.2.2.2.2.2.2 y]
          by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto

/-- Flatten bisector swap pairs into a list of endpoint viewpoints of length `2 * swaps.length`. -/
def flattenSwapEndpoints : List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | (i, j) :: rest => i :: j :: flattenSwapEndpoints rest

private theorem flattenSwapEndpoints_length (swaps : List (Fin n × Fin n)) :
    (flattenSwapEndpoints swaps).length = 2 * swaps.length := by
  induction swaps with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨i, j⟩; simp [flattenSwapEndpoints, ih]; omega

private theorem mem_flattenSwapEndpoints (swaps : List (Fin n × Fin n)) (x : Fin n) :
    x ∈ flattenSwapEndpoints swaps ↔ ∃ p ∈ swaps, x = p.1 ∨ x = p.2 := by
  induction swaps with
  | nil => simp [flattenSwapEndpoints]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    simp only [flattenSwapEndpoints, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨q, hq, h⟩)
      · exact ⟨(x, j), Or.inl rfl, Or.inl rfl⟩
      · exact ⟨(i, x), Or.inl rfl, Or.inr rfl⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, rfl | hq, h⟩
      · rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨q, hq, h⟩)

/-- Erase swap endpoints from `(HTop, HRest)`, recording both endpoints removed from `HTop` (`rem`)
and all present endpoints removed from either tree (`reinsert`). -/
def eraseSwapsFromPairM [LinearOrder α] :
    List α → AVLTree α → AVLTree α → ℕ → List α → List α →
    TimeM ℕ (AVLTree α × AVLTree α × ℕ × List α × List α)
  | [], HTop, HRest, cntTop, rem, reins => pure (HTop, HRest, cntTop, rem, reins)
  | x :: xs, HTop, HRest, cntTop, rem, reins =>
      avlContainsM x HTop >>= fun inTop ↦
        if inTop then
          avlEraseM x HTop >>= fun HTop' ↦
            eraseSwapsFromPairM xs HTop' HRest (cntTop - 1) (x :: rem) (x :: reins)
        else
          avlContainsM x HRest >>= fun inRest ↦
            if inRest then
              avlEraseM x HRest >>= fun HRest' ↦
                eraseSwapsFromPairM xs HTop HRest' cntTop rem (x :: reins)
            else eraseSwapsFromPairM xs HTop HRest cntTop rem reins

private theorem eraseSwapsFromPairM_spec [LinearOrder α] (H : ℕ)
    (hH : ∀ t : AVLTree α, AVLTree.Valid t → t.cachedHeight ≤ H) (xs : List α)
    (HTop HRest : AVLTree α) (cntTop : ℕ) (rem reins : List α)
    (hvT : AVLTree.Valid HTop) (hvR : AVLTree.Valid HRest)
    (hdisj : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest))
    (hcnt : cntTop = (AVLTree.elements HTop).card) :
    let res := eraseSwapsFromPairM xs HTop HRest cntTop rem reins
    let HTop' := res.ret.1
    let HRest' := res.ret.2.1
    let cnt' := res.ret.2.2.1
    let rem' := res.ret.2.2.2.1
    let reins' := res.ret.2.2.2.2
    res.time ≤ xs.length * (3 * H + 3) ∧
    AVLTree.Valid HTop' ∧
    AVLTree.Valid HRest' ∧
    Disjoint (AVLTree.elements HTop') (AVLTree.elements HRest') ∧
    cnt' = (AVLTree.elements HTop').card ∧
    rem'.length ≤ rem.length + xs.length ∧
    reins'.length ≤ reins.length + xs.length ∧
    AVLTree.elements HTop' = AVLTree.elements HTop \ xs.toFinset ∧
    AVLTree.elements HRest' = AVLTree.elements HRest \ xs.toFinset ∧
    (∀ y, y ∈ rem' ↔ y ∈ rem ∨ (y ∈ AVLTree.elements HTop ∧ y ∈ xs)) ∧
    (∀ y, y ∈ reins' ↔
      y ∈ reins ∨ ((y ∈ AVLTree.elements HTop ∨ y ∈ AVLTree.elements HRest) ∧ y ∈ xs)) := by
  induction xs generalizing HTop HRest cntTop rem reins with
  | nil => simp [eraseSwapsFromPairM, hvT, hvR, hdisj, hcnt]
  | cons x rest ih =>
    have hcT := avlContainsM_spec hvT x
    have hhT := hH HTop hvT
    have hhR := hH HRest hvR
    unfold eraseSwapsFromPairM
    simp only [TimeM.time_bind, TimeM.ret_bind, List.length_cons, List.toFinset_cons, List.mem_cons]
    split_ifs with hT
    · have hxT : x ∈ AVLTree.elements HTop := hcT.2.mp hT
      have hx_not_R : x ∉ AVLTree.elements HRest := Finset.disjoint_left.mp hdisj hxT
      have her := avlEraseM_spec hvT x
      set HTop1 := (avlEraseM x HTop).ret
      have hT1_el : AVLTree.elements HTop1 = (AVLTree.elements HTop).erase x := her.2.2.2
      have hdisj1 : Disjoint (AVLTree.elements HTop1) (AVLTree.elements HRest) := by
        rw [hT1_el]; exact Finset.disjoint_of_subset_left (Finset.erase_subset ..) hdisj
      have hcnt1 : cntTop - 1 = (AVLTree.elements HTop1).card := by
        rw [hT1_el, Finset.card_erase_of_mem hxT, hcnt]
      have hrec := ih HTop1 HRest (cntTop - 1) (x :: rem) (x :: reins) her.2.2.1 hvR hdisj1 hcnt1
      dsimp only at hrec ⊢
      simp only [TimeM.time_bind, TimeM.ret_bind]
      refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
        Nat.le_trans hrec.2.2.2.2.2.1 (by simp only [List.length_cons]; omega),
        Nat.le_trans hrec.2.2.2.2.2.2.1 (by simp only [List.length_cons]; omega), ?_, ?_, ?_, ?_⟩
      · have h1 := hcT.1; have h2 := her.1; have h3 := hrec.1
        nlinarith only [h1, h2, h3, hhT]
      · rw [hrec.2.2.2.2.2.2.2.1, hT1_el]; ext y; simp; tauto
      · rw [hrec.2.2.2.2.2.2.2.2.1]; ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun hyx ↦ hx_not_R (hyx ▸ h1)) h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inr h)⟩⟩
      · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.1 y, List.mem_cons, hT1_el, Finset.mem_erase]
        by_cases hyx : y = x
        · subst hyx; simp [hxT]
        · simp only [hyx, false_or, ne_eq, not_false_eq_true, true_and]
      · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.2 y, List.mem_cons, hT1_el, Finset.mem_erase]
        by_cases hyx : y = x
        · subst hyx; simp [hxT]
        · simp only [hyx, false_or, ne_eq, not_false_eq_true, true_and]
    · have hx_not_T : x ∉ AVLTree.elements HTop := fun h ↦ hT (hcT.2.mpr h)
      have hcR := avlContainsM_spec hvR x
      simp only [TimeM.time_bind, TimeM.ret_bind]
      split_ifs with hR
      · have hxR : x ∈ AVLTree.elements HRest := hcR.2.mp hR
        have her := avlEraseM_spec hvR x
        set HRest1 := (avlEraseM x HRest).ret
        have hR1_el : AVLTree.elements HRest1 = (AVLTree.elements HRest).erase x := her.2.2.2
        have hdisj1 : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest1) := by
          rw [hR1_el]; exact Finset.disjoint_of_subset_right (Finset.erase_subset ..) hdisj
        have hrec := ih HTop HRest1 cntTop rem (x :: reins) hvT her.2.2.1 hdisj1 hcnt
        dsimp only at hrec ⊢
        simp only [TimeM.time_bind, TimeM.ret_bind]
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          Nat.le_trans hrec.2.2.2.2.2.1 (by omega),
          Nat.le_trans hrec.2.2.2.2.2.2.1 (by simp only [List.length_cons]; omega), ?_, ?_, ?_, ?_⟩
        · have h1 := hcT.1; have h2 := hcR.1; have h3 := her.1; have h4 := hrec.1
          nlinarith only [h1, h2, h3, h4, hhT, hhR]
        · rw [hrec.2.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]; by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
        · rw [hrec.2.2.2.2.2.2.2.2.1, hR1_el]; ext y; simp; tauto
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.1 y]
          by_cases hyx : y = x
          · subst hyx; simp [hx_not_T]
          · simp only [hyx, false_or]
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.2 y, List.mem_cons, hR1_el, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx; simp [hxR]
          · simp only [hyx, false_or, ne_eq, not_false_eq_true, true_and]
      · have hx_not_R : x ∉ AVLTree.elements HRest := fun h ↦ hR (hcR.2.mpr h)
        have hrec := ih HTop HRest cntTop rem reins hvT hvR hdisj hcnt
        dsimp only at hrec ⊢
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          by have := hrec.2.2.2.2.2.1; omega, by have := hrec.2.2.2.2.2.2.1; omega,
          ?_, ?_, ?_, ?_⟩
        · have h1 := hcT.1; have h2 := hcR.1; have h3 := hrec.1
          nlinarith only [h1, h2, h3, hhT, hhR]
        · rw [hrec.2.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun hyx ↦ hx_not_T (hyx ▸ h1)) h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inr h)⟩⟩
        · rw [hrec.2.2.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun hyx ↦ hx_not_R (hyx ▸ h1)) h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inr h)⟩⟩
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.1 y]
          by_cases hyx : y = x
          · subst hyx; simp [hx_not_T]
          · simp only [hyx, false_or]
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.2 y]
          by_cases hyx : y = x
          · subst hyx; simp [hx_not_T, hx_not_R]
          · simp only [hyx, false_or]

/-- Insert a list of viewpoints into `HRest` (skipping any element already present in `HTop`). -/
def insertIntoRestM [LinearOrder α] :
    List α → AVLTree α → AVLTree α → TimeM ℕ (AVLTree α)
  | [], _, HRest => pure HRest
  | x :: xs, HTop, HRest =>
      avlContainsM x HTop >>= fun inTop ↦
        if inTop then insertIntoRestM xs HTop HRest
        else avlInsertM x HRest >>= fun HRest' ↦ insertIntoRestM xs HTop HRest'

private theorem insertIntoRestM_spec [LinearOrder α] (H : ℕ)
    (hH : ∀ t : AVLTree α, AVLTree.Valid t → t.cachedHeight ≤ H) (xs : List α)
    (HTop HRest : AVLTree α)
    (hvT : AVLTree.Valid HTop) (hvR : AVLTree.Valid HRest)
    (hdisj : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest)) :
    let res := insertIntoRestM xs HTop HRest
    res.time ≤ xs.length * (2 * H + 2) ∧
    AVLTree.Valid res.ret ∧
    Disjoint (AVLTree.elements HTop) (AVLTree.elements res.ret) ∧
    AVLTree.elements res.ret = AVLTree.elements HRest ∪ (xs.toFinset \ AVLTree.elements HTop) := by
  induction xs generalizing HRest with
  | nil => simp [insertIntoRestM, hvR, hdisj]
  | cons x rest ih =>
    have hcT := avlContainsM_spec hvT x
    have hhT := hH HTop hvT
    have hhR := hH HRest hvR
    unfold insertIntoRestM
    simp only [TimeM.time_bind, TimeM.ret_bind, List.length_cons, List.toFinset_cons]
    split_ifs with hT
    · have hxT : x ∈ AVLTree.elements HTop := hcT.2.mp hT
      have hrec := ih HRest hvR hdisj
      dsimp only at hrec ⊢
      refine ⟨?_, hrec.2.1, hrec.2.2.1, ?_⟩
      · have h1 := hcT.1; have h2 := hrec.1; nlinarith only [h1, h2, hhT]
      · rw [hrec.2.2.2]
        ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨Or.inr h1, h2⟩,
          fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦
            Or.inr ⟨h1.elim (fun hyx ↦ absurd (hyx ▸ hxT) h2) id, h2⟩⟩
    · have hx_not_T : x ∉ AVLTree.elements HTop := fun h ↦ hT (hcT.2.mpr h)
      have hins := avlInsertM_spec hvR x
      set HRest1 := (avlInsertM x HRest).ret
      have hR1_el : AVLTree.elements HRest1 = insert x (AVLTree.elements HRest) := hins.2.2.2
      have hdisj1 : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest1) := by
        rw [hR1_el, Finset.disjoint_insert_right]; exact ⟨hx_not_T, hdisj⟩
      have hrec := ih HRest1 hins.2.2.1 hdisj1
      dsimp only at hrec ⊢
      simp only [TimeM.time_bind, TimeM.ret_bind]
      refine ⟨?_, hrec.2.1, hrec.2.2.1, ?_⟩
      · have h1 := hcT.1; have h2 := hins.1; have h3 := hrec.1
        nlinarith only [h1, h2, h3, hhT, hhR]
      · rw [hrec.2.2.2, hR1_el]
        ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ((rfl | hR) | ⟨hy, hnt⟩)
          · exact Or.inr ⟨Or.inl rfl, hx_not_T⟩
          · exact Or.inl hR
          · exact Or.inr ⟨Or.inr hy, hnt⟩
        · rintro (hR | ⟨rfl | hy, hnt⟩)
          · exact Or.inl (Or.inr hR)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hy, hnt⟩

/-- Elements of `HRest` that are currently strictly smaller than at least one element of `HTop`. -/
private def badRest [LinearOrder α] (HTop HRest : AVLTree α) : Finset α :=
  (AVLTree.elements HRest).filter fun r ↦ ∃ a ∈ AVLTree.elements HTop, r < a

/-- Refill loop (Loop 4a): while `cntTop < k` and `HRest` is non-empty, pop `min(HRest)` and move
it into `HTop`, recording it in `added`. -/
def refillTopM [LinearOrder α] (k : ℕ) :
    ℕ → AVLTree α → AVLTree α → ℕ → List α →
    TimeM ℕ (AVLTree α × AVLTree α × ℕ × List α)
  | 0, HTop, HRest, cntTop, added => pure (HTop, HRest, cntTop, added)
  | fuel + 1, HTop, HRest, cntTop, added =>
      if cntTop < k then
        avlMinM HRest >>= fun
          | none => pure (HTop, HRest, cntTop, added)
          | some r =>
              avlEraseM r HRest >>= fun HRest' ↦
                avlInsertM r HTop >>= fun HTop' ↦
                  refillTopM k fuel HTop' HRest' (cntTop + 1) (r :: added)
      else pure (HTop, HRest, cntTop, added)

private theorem refillTopM_spec [LinearOrder α] (H : ℕ)
    (hH : ∀ t : AVLTree α, AVLTree.Valid t → t.cachedHeight ≤ H) (k : ℕ) :
    ∀ (fuel : ℕ) (HTop HRest : AVLTree α) (cntTop : ℕ) (added : List α),
      AVLTree.Valid HTop →
      AVLTree.Valid HRest →
      Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest) →
      cntTop = (AVLTree.elements HTop).card →
      cntTop ≤ k →
      min (k - cntTop) (AVLTree.elements HRest).card ≤ fuel →
      added.toFinset ⊆ AVLTree.elements HTop →
      (∀ x ∈ added, ∀ z ∈ AVLTree.elements HRest, x < z) →
      let res := refillTopM k fuel HTop HRest cntTop added
      let HTop' := res.ret.1
      let HRest' := res.ret.2.1
      let cnt' := res.ret.2.2.1
      let added' := res.ret.2.2.2
      res.time ≤ (fuel + 1) * (3 * H + 3) ∧
      AVLTree.Valid HTop' ∧
      AVLTree.Valid HRest' ∧
      Disjoint (AVLTree.elements HTop') (AVLTree.elements HRest') ∧
      cnt' = (AVLTree.elements HTop').card ∧
      cnt' = min k ((AVLTree.elements HTop).card + (AVLTree.elements HRest).card) ∧
      AVLTree.elements HTop' ∪ AVLTree.elements HRest' =
        AVLTree.elements HTop ∪ AVLTree.elements HRest ∧
      AVLTree.elements HTop' = AVLTree.elements HTop ∪ added'.toFinset ∧
      added.toFinset ⊆ added'.toFinset ∧
      added'.toFinset ⊆ AVLTree.elements HTop' ∧
      (∀ x ∈ added', ∀ z ∈ AVLTree.elements HRest', x < z) ∧
      added'.length ≤ added.length + fuel ∧
      (badRest HTop' HRest').card ≤ (badRest HTop HRest).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro HTop HRest cntTop added hvT hvR hdisj hcnt hle hfuel hadd_sub hadd_lt
    have hzero : k - cntTop = 0 ∨ (AVLTree.elements HRest).card = 0 := by
      have : min (k - cntTop) (AVLTree.elements HRest).card = 0 := Nat.le_zero.mp hfuel
      rcases min_cases (k - cntTop) (AVLTree.elements HRest).card with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        omega
    simp only [refillTopM, TimeM.time_pure, TimeM.ret_pure]
    refine ⟨Nat.zero_le _, hvT, hvR, hdisj, hcnt, ?_, trivial,
      (Finset.union_eq_left.mpr hadd_sub).symm, Finset.Subset.refl _, hadd_sub, hadd_lt,
      by omega, le_rfl⟩
    rcases hzero with h1 | h2 <;> omega
  | succ fuel ih =>
    intro HTop HRest cntTop added hvT hvR hdisj hcnt hle hfuel hadd_sub hadd_lt
    unfold refillTopM
    split_ifs with hlt
    · have hmin := avlMinM_spec hvR
      have hhT := hH HTop hvT
      have hhR := hH HRest hvR
      simp only [TimeM.time_bind, TimeM.ret_bind]
      cases hm : (avlMinM HRest).ret with
      | none =>
        rw [hm] at hmin
        have hR_emp : AVLTree.elements HRest = ∅ := hmin.2.2
        have hR_card : (AVLTree.elements HRest).card = 0 := by simp [hR_emp]
        simp only [TimeM.time_pure, TimeM.ret_pure]
        refine ⟨?_, hvT, hvR, hdisj, hcnt, by omega, trivial,
          (Finset.union_eq_left.mpr hadd_sub).symm, Finset.Subset.refl _, hadd_sub,
          fun x hx z hz ↦ by rw [hR_emp] at hz; exact absurd hz (Finset.notMem_empty z),
          by omega, le_rfl⟩
        have h1 := hmin.1; nlinarith only [h1, hhR]
      | some r =>
        rw [hm] at hmin
        have hrR : r ∈ AVLTree.elements HRest := hmin.2.2.1
        have hr_not_T : r ∉ AVLTree.elements HTop := Finset.disjoint_right.mp hdisj hrR
        have her := avlEraseM_spec hvR r
        set HRest1 := (avlEraseM r HRest).ret
        have hR1_el : AVLTree.elements HRest1 = (AVLTree.elements HRest).erase r := her.2.2.2
        have hins := avlInsertM_spec hvT r
        set HTop1 := (avlInsertM r HTop).ret
        have hT1_el : AVLTree.elements HTop1 = insert r (AVLTree.elements HTop) := hins.2.2.2
        have hdisj1 : Disjoint (AVLTree.elements HTop1) (AVLTree.elements HRest1) := by
          rw [hT1_el, hR1_el, Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase r _,
            Finset.disjoint_of_subset_right (Finset.erase_subset ..) hdisj⟩
        have hcnt1 : cntTop + 1 = (AVLTree.elements HTop1).card := by
          rw [hT1_el, Finset.card_insert_of_notMem hr_not_T, hcnt]
        have hcardR1 : (AVLTree.elements HRest1).card + 1 = (AVLTree.elements HRest).card := by
          rw [hR1_el]; exact Finset.card_erase_add_one hrR
        have hfuel1 : min (k - (cntTop + 1)) (AVLTree.elements HRest1).card ≤ fuel := by omega
        have hadd_sub1 : (r :: added).toFinset ⊆ AVLTree.elements HTop1 := by
          rw [List.toFinset_cons, hT1_el]
          exact Finset.insert_subset_insert r hadd_sub
        have hadd_lt1 : ∀ x ∈ r :: added, ∀ z ∈ AVLTree.elements HRest1, x < z := by
          intro x hx z hz
          rw [hR1_el, Finset.mem_erase] at hz
          rcases List.mem_cons.mp hx with rfl | hx_old
          · exact lt_of_le_of_ne (hmin.2.2.2 z hz.2) (Ne.symm hz.1)
          · exact hadd_lt x hx_old z hz.2
        have hbad_sub : badRest HTop1 HRest1 ⊆ badRest HTop HRest := by
          intro z hz
          simp only [badRest, Finset.mem_filter, hR1_el, hT1_el, Finset.mem_erase,
            Finset.mem_insert] at hz ⊢
          refine ⟨hz.1.2, ?_⟩
          obtain ⟨a, rfl | haT, hza⟩ := hz.2
          · exact absurd hza (not_lt_of_ge (hmin.2.2.2 z hz.1.2))
          · exact ⟨a, haT, hza⟩
        have hrec := ih HTop1 HRest1 (cntTop + 1) (r :: added) hins.2.2.1 her.2.2.1 hdisj1
          hcnt1 (by omega) hfuel1 hadd_sub1 hadd_lt1
        dsimp only at hrec ⊢
        simp only [TimeM.time_bind, TimeM.ret_bind]
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_, ?_, ?_, ?_,
          hrec.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · have h1 := hmin.1; have h2 := her.1; have h3 := hins.1; have h4 := hrec.1
          nlinarith only [h1, h2, h3, h4, hhT, hhR]
        · rw [hrec.2.2.2.2.2.1]; omega
        · rw [hrec.2.2.2.2.2.2.1, hT1_el, hR1_el]; ext y
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hyr : y = r <;> [subst hyr; skip] <;> tauto
        · rw [hrec.2.2.2.2.2.2.2.1, hT1_el]
          have hr_in : r ∈ (refillTopM k fuel HTop1 HRest1 (cntTop +
            1) (r :: added)).ret.2.2.2.toFinset :=
            hrec.2.2.2.2.2.2.2.2.1 (by simp)
          ext y; simp only [Finset.mem_union, Finset.mem_insert]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun hyr ↦ by rw [hyr]; exact Or.inr hr_in)
            Or.inl) Or.inr, fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr⟩
        · exact Finset.Subset.trans (by simp) hrec.2.2.2.2.2.2.2.2.1
        · have hlen := hrec.2.2.2.2.2.2.2.2.2.2.2.1; simp only [List.length_cons] at hlen
          change (refillTopM k fuel HTop1 HRest1 (cntTop + 1) (r :: added)).ret.2.2.2.length ≤ _
          omega
        · exact le_trans hrec.2.2.2.2.2.2.2.2.2.2.2.2 (Finset.card_le_card hbad_sub)
    · simp only [TimeM.time_pure, TimeM.ret_pure]
      exact ⟨Nat.zero_le _, hvT, hvR, hdisj, hcnt, by omega, trivial,
        (Finset.union_eq_left.mpr hadd_sub).symm, Finset.Subset.refl _, hadd_sub, hadd_lt,
        by omega, le_rfl⟩

/-- Swap-down loop (Loop 4b): while `min(HRest) < max(HTop)`, swap `min(HRest)` into `HTop` and
`max(HTop)` into `HRest`, recording the moved elements in `(added, rem4)`. -/
def swapDownM [LinearOrder α] :
    ℕ → AVLTree α → AVLTree α → List α → List α →
    TimeM ℕ (AVLTree α × AVLTree α × List α × List α)
  | 0, HTop, HRest, added, rem => pure (HTop, HRest, added, rem)
  | fuel + 1, HTop, HRest, added, rem =>
      avlMaxM HTop >>= fun
        | none => pure (HTop, HRest, added, rem)
        | some y =>
            avlMinM HRest >>= fun
              | none => pure (HTop, HRest, added, rem)
              | some r =>
                  if r < y then
                    avlEraseM y HTop >>= fun HTop1 ↦
                      avlEraseM r HRest >>= fun HRest1 ↦
                        avlInsertM r HTop1 >>= fun HTop2 ↦
                          avlInsertM y HRest1 >>= fun HRest2 ↦
                            swapDownM fuel HTop2 HRest2 (r :: added) (y :: rem)
                  else pure (HTop, HRest, added, rem)

private theorem swapDownM_spec [LinearOrder α] (H : ℕ)
    (hH : ∀ t : AVLTree α, AVLTree.Valid t → t.cachedHeight ≤ H) (S₀ : Finset α) :
    ∀ (fuel : ℕ) (HTop HRest : AVLTree α) (added rem : List α),
      AVLTree.Valid HTop →
      AVLTree.Valid HRest →
      Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest) →
      (badRest HTop HRest).card ≤ fuel →
      added.toFinset ⊆ AVLTree.elements HTop →
      (∀ x ∈ added, ∀ z ∈ AVLTree.elements HRest, x < z) →
      (∀ w ∈ rem, ∀ a ∈ AVLTree.elements HTop, a < w) →
      AVLTree.elements HTop = (S₀ \ rem.toFinset) ∪ added.toFinset →
      let res := swapDownM fuel HTop HRest added rem
      let HTop' := res.ret.1
      let HRest' := res.ret.2.1
      let added' := res.ret.2.2.1
      let rem' := res.ret.2.2.2
      res.time ≤ (fuel + 1) * (6 * H + 6) ∧
      AVLTree.Valid HTop' ∧
      AVLTree.Valid HRest' ∧
      Disjoint (AVLTree.elements HTop') (AVLTree.elements HRest') ∧
      (AVLTree.elements HTop').card = (AVLTree.elements HTop).card ∧
      AVLTree.elements HTop' ∪ AVLTree.elements HRest' =
        AVLTree.elements HTop ∪ AVLTree.elements HRest ∧
      (∀ a ∈ AVLTree.elements HTop', ∀ b ∈ AVLTree.elements HRest', a < b) ∧
      AVLTree.elements HTop' = (S₀ \ rem'.toFinset) ∪ added'.toFinset ∧
      added'.length ≤ added.length + fuel ∧
      rem'.length ≤ rem.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro HTop HRest added rem hvT hvR hdisj hfuel _ _ _ hEq
    have hbad0 : badRest HTop HRest = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    have hall : ∀ a ∈ AVLTree.elements HTop, ∀ b ∈ AVLTree.elements HRest, a < b := by
      intro a ha b hb
      have hne : a ≠ b := Finset.disjoint_left.mp hdisj ha |> fun h h' ↦ h (h' ▸ hb)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · have hmem : b ∈ badRest HTop HRest := Finset.mem_filter.mpr ⟨hb, a, ha, hgt⟩
        rw [hbad0] at hmem; exact absurd hmem (Finset.notMem_empty b)
    simp only [swapDownM, TimeM.time_pure, TimeM.ret_pure]
    exact ⟨Nat.zero_le _, hvT, hvR, hdisj, trivial, trivial, hall, hEq, by omega, by omega⟩
  | succ fuel ih =>
    intro HTop HRest added rem hvT hvR hdisj hfuel hadd_sub hadd_lt hrem_gt hEq
    have hmax := avlMaxM_spec hvT
    have hhT := hH HTop hvT
    have hhR := hH HRest hvR
    unfold swapDownM
    simp only [TimeM.time_bind, TimeM.ret_bind]
    cases hmy : (avlMaxM HTop).ret with
    | none =>
      rw [hmy] at hmax
      have hT_emp : AVLTree.elements HTop = ∅ := hmax.2.2
      simp only [TimeM.time_pure, TimeM.ret_pure]
      refine ⟨?_, hvT, hvR, hdisj, trivial, trivial,
        fun a ha ↦ by rw [hT_emp] at ha; exact absurd ha (Finset.notMem_empty a),
        hEq, by omega, by omega⟩
      have h1 := hmax.1; nlinarith only [h1, hhT]
    | some y =>
      rw [hmy] at hmax
      have hyT : y ∈ AVLTree.elements HTop := hmax.2.2.1
      have hmin := avlMinM_spec hvR
      simp only [TimeM.time_bind, TimeM.ret_bind]
      cases hmr : (avlMinM HRest).ret with
      | none =>
        rw [hmr] at hmin
        have hR_emp : AVLTree.elements HRest = ∅ := hmin.2.2
        simp only [TimeM.time_pure, TimeM.ret_pure]
        refine ⟨?_, hvT, hvR, hdisj, trivial, trivial,
          fun _ _ b hb ↦ by rw [hR_emp] at hb; exact absurd hb (Finset.notMem_empty b),
          hEq, by omega, by omega⟩
        have h1 := hmax.1; have h2 := hmin.1; nlinarith only [h1, h2, hhT, hhR]
      | some r =>
        rw [hmr] at hmin
        have hrR : r ∈ AVLTree.elements HRest := hmin.2.2.1
        have hr_not_T : r ∉ AVLTree.elements HTop := Finset.disjoint_right.mp hdisj hrR
        have hy_not_R : y ∉ AVLTree.elements HRest := Finset.disjoint_left.mp hdisj hyT
        dsimp only
        split_ifs with hlt
        · have hy_not_add : y ∉ added := fun hy ↦ lt_asymm hlt (hadd_lt y hy r hrR)
          have hr_not_rem : r ∉ rem := fun hr ↦ lt_asymm hlt (hrem_gt r hr y hyT)
          have herT := avlEraseM_spec hvT y
          set HTop1 := (avlEraseM y HTop).ret
          have hT1_el : AVLTree.elements HTop1 = (AVLTree.elements HTop).erase y := herT.2.2.2
          have herR := avlEraseM_spec hvR r
          set HRest1 := (avlEraseM r HRest).ret
          have hR1_el : AVLTree.elements HRest1 = (AVLTree.elements HRest).erase r := herR.2.2.2
          have hinsT := avlInsertM_spec herT.2.2.1 r
          set HTop2 := (avlInsertM r HTop1).ret
          have hT2_el : AVLTree.elements HTop2 = insert r ((AVLTree.elements HTop).erase y) := by
            rw [hinsT.2.2.2, hT1_el]
          have hinsR := avlInsertM_spec herR.2.2.1 y
          set HRest2 := (avlInsertM y HRest1).ret
          have hR2_el : AVLTree.elements HRest2 = insert y ((AVLTree.elements HRest).erase r) := by
            rw [hinsR.2.2.2, hR1_el]
          have hhT1 := hH HTop1 herT.2.2.1
          have hhR1 := hH HRest1 herR.2.2.1
          have hdisj2 : Disjoint (AVLTree.elements HTop2) (AVLTree.elements HRest2) := by
            rw [hT2_el, hR2_el, Finset.disjoint_left]
            intro z hzT hzR
            simp only [Finset.mem_insert, Finset.mem_erase] at hzT hzR
            rcases hzT with rfl | ⟨hzy, hzT⟩
            · rcases hzR with heq | ⟨hne, _⟩
              · exact ne_of_lt hlt heq
              · exact hne rfl
            · rcases hzR with rfl | ⟨_, hzR⟩
              · exact hzy rfl
              · exact Finset.disjoint_left.mp hdisj hzT hzR
          have hcardT2 : (AVLTree.elements HTop2).card = (AVLTree.elements HTop).card := by
            rw [hT2_el, Finset.card_insert_of_notMem (by simp [hr_not_T]),
              Finset.card_erase_of_mem hyT]
            have : 0 < (AVLTree.elements HTop).card := Finset.card_pos.mpr ⟨y, hyT⟩
            omega
          -- `badRest HTop2 HRest2 ⊆ (badRest HTop HRest).erase r`, so card strictly decreases!
          have hr_bad : r ∈ badRest HTop HRest := Finset.mem_filter.mpr ⟨hrR, y, hyT, hlt⟩
          have hbad_sub : badRest HTop2 HRest2 ⊆ (badRest HTop HRest).erase r := by
            intro z hz
            simp only [badRest, Finset.mem_filter, Finset.mem_erase, hR2_el, hT2_el,
              Finset.mem_insert] at hz ⊢
            rcases hz.1 with rfl | ⟨hzr, hzR⟩
            · obtain ⟨a, rfl | ⟨hay, haT⟩, hya⟩ := hz.2
              · exact absurd hya (not_lt_of_gt hlt)
              · exact absurd hya (not_lt_of_ge (hmax.2.2.2 a haT))
            · refine ⟨hzr, hzR, ?_⟩
              obtain ⟨a, rfl | ⟨_, haT⟩, hza⟩ := hz.2
              · exact absurd hza (not_lt_of_ge (hmin.2.2.2 z hzR))
              · exact ⟨a, haT, hza⟩
          have hfuel2 : (badRest HTop2 HRest2).card ≤ fuel := by
            have h1 := Finset.card_le_card hbad_sub
            have h2 := Finset.card_erase_add_one hr_bad
            omega
          have hadd_sub2 : (r :: added).toFinset ⊆ AVLTree.elements HTop2 := by
            intro z hz
            rw [List.toFinset_cons, Finset.mem_insert] at hz
            rw [hT2_el, Finset.mem_insert, Finset.mem_erase]
            rcases hz with rfl | hz
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h ↦ hy_not_add (List.mem_toFinset.mp (h ▸ hz)), hadd_sub hz⟩
          have hadd_lt2 : ∀ x ∈ r :: added, ∀ z ∈ AVLTree.elements HRest2, x < z := by
            intro x hx z hz
            rw [hR2_el, Finset.mem_insert, Finset.mem_erase] at hz
            rcases List.mem_cons.mp hx with rfl | hx_old
            · rcases hz with rfl | ⟨hzr, hzR⟩
              · exact hlt
              · exact lt_of_le_of_ne (hmin.2.2.2 z hzR) (Ne.symm hzr)
            · rcases hz with rfl | ⟨_, hzR⟩
              · have hxT : x ∈ AVLTree.elements HTop := hadd_sub (List.mem_toFinset.mpr hx_old)
                exact lt_of_le_of_ne (hmax.2.2.2 x hxT) (fun h ↦ hy_not_add (h ▸ hx_old))
              · exact hadd_lt x hx_old z hzR
          have hrem_gt2 : ∀ w ∈ y :: rem, ∀ a ∈ AVLTree.elements HTop2, a < w := by
            intro w hw a ha
            rw [hT2_el, Finset.mem_insert, Finset.mem_erase] at ha
            rcases List.mem_cons.mp hw with rfl | hw_old
            · rcases ha with rfl | ⟨hay, haT⟩
              · exact hlt
              · exact lt_of_le_of_ne (hmax.2.2.2 a haT) hay
            · rcases ha with rfl | ⟨_, haT⟩
              · exact lt_trans hlt (hrem_gt w hw_old y hyT)
              · exact hrem_gt w hw_old a haT
          have hEq2 : AVLTree.elements HTop2 =
              (S₀ \ (y :: rem).toFinset) ∪ (r :: added).toFinset := by
            rw [hT2_el, hEq, List.toFinset_cons, List.toFinset_cons]
            ext z
            simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
              List.mem_toFinset]
            constructor
            · rintro (rfl | ⟨hzy, ⟨hzS, hzrem⟩ | hzadd⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl ⟨hzS, fun h ↦ h.elim hzy hzrem⟩
              · exact Or.inr (Or.inr hzadd)
            · rintro (⟨hzS, hzn⟩ | rfl | hzadd)
              · push Not at hzn
                exact Or.inr ⟨hzn.1, Or.inl ⟨hzS, hzn.2⟩⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨fun h ↦ hy_not_add (h ▸ hzadd), Or.inr hzadd⟩
          have hrec := ih HTop2 HRest2 (r :: added) (y :: rem) hinsT.2.2.1 hinsR.2.2.1 hdisj2
            hfuel2 hadd_sub2 hadd_lt2 hrem_gt2 hEq2
          dsimp only at hrec ⊢
          simp only [TimeM.time_bind, TimeM.ret_bind]
          refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1.trans hcardT2, ?_,
            hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · have h1 := hmax.1; have h2 := hmin.1; have h3 := herT.1; have h4 := herR.1
            have h5 := hinsT.1; have h6 := hinsR.1; have h7 := hrec.1
            nlinarith only [h1, h2, h3, h4, h5, h6, h7, hhT, hhR, hhT1, hhR1]
          · rw [hrec.2.2.2.2.2.1, hT2_el, hR2_el]
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hzr : z = r <;> by_cases hzy : z = y
            · subst hzr; exact absurd hzy (ne_of_lt hlt)
            · subst hzr; tauto
            · subst hzy; tauto
            · tauto
          · have hlen := hrec.2.2.2.2.2.2.2.2.1; simp only [List.length_cons] at hlen
            change (swapDownM fuel HTop2 HRest2 (r :: added) (y :: rem)).ret.2.2.1.length ≤ _
            omega
          · have hlen := hrec.2.2.2.2.2.2.2.2.2; simp only [List.length_cons] at hlen
            change (swapDownM fuel HTop2 HRest2 (r :: added) (y :: rem)).ret.2.2.2.length ≤ _
            omega
        · have hyr : y < r := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hr_not_T (h ▸ hyT))
          have hall : ∀ a ∈ AVLTree.elements HTop, ∀ b ∈ AVLTree.elements HRest, a < b :=
            fun a ha b hb ↦ lt_of_le_of_lt (hmax.2.2.2 a ha) (lt_of_lt_of_le hyr (hmin.2.2.2 b hb))
          simp only [TimeM.time_pure, TimeM.ret_pure]
          refine ⟨?_, hvT, hvR, hdisj, trivial, trivial, hall, hEq, by omega, by omega⟩
          have h1 := hmax.1; have h2 := hmin.1; nlinarith only [h1, h2, hhT, hhR]

end TwoTreePrimitives

/-! ### Higher-Order Sweep-Line Loop and Theorem 3 (`main.tex:648-650`) -/

namespace Terrain

variable {n : ℕ}

/-- Sweep loop maintaining the two-tree top-`k` partition `(HTop, HRest)` and emitting compact
differential updates `KVorVisUpdate` across every event batch (`main.tex:642-646`). -/
noncomputable def kVorVisSweepLoop (T : Terrain n) (d : Fin n → ℝ → ℝ) (k : ℕ)
    (HTop HRest : AVLTree (Fin n)) (cntTop : ℕ) (tCur : ℝ) :
    List (EventBatch n) → TimeM ℕ (List (KVorVisUpdate n))
  | [] => pure []
  | b :: rest =>
      let qNext := match rest with
        | [] => T.xMax
        | b' :: _ => b'.q
      let tNext := (b.q + qNext) / 2
      let loCur := distLinearOrder d tCur
      let loNext := distLinearOrder d tNext
      @eraseDisFromPairM (Fin n) loCur b.dis HTop HRest cntTop [] >>=
        fun (HTop1, HRest1, cnt1, rem1) ↦
        @eraseSwapsFromPairM (Fin n) loCur (flattenSwapEndpoints b.swaps) HTop1 HRest1 cnt1 rem1 []
          >>= fun (HTop2, HRest2, cnt2, rem2, reins) ↦
            @insertIntoRestM (Fin n) loNext (reins ++ b.app) HTop2 HRest2 >>= fun HRest3 ↦
              let fuelRefill := b.dis.length + b.app.length + 2 * b.swaps.length
              @refillTopM (Fin n) loNext k fuelRefill HTop2 HRest3 cnt2 [] >>=
                fun (HTop4, HRest4, cnt4, add4) ↦
                  let fuelSwap := b.app.length + 2 * b.swaps.length
                  @swapDownM (Fin n) loNext fuelSwap HTop4 HRest4 add4 [] >>=
                    fun (HTop5, HRest5, add5, rem5) ↦
                      T.kVorVisSweepLoop d k HTop5 HRest5 cnt4 tNext rest >>= fun tail ↦
                        TimeM.tick 1 >>= fun _ ↦
                          pure ({ q := b.q, added := add5, removed := rem2 ++ rem5 } :: tail)

/-- Top-level generic `k`th-order Voronoi sweep engine producing a compact `KVorVisMap`. -/
noncomputable def runKVorVisSweep (T : Terrain n) (d : Fin n → ℝ → ℝ) (k : ℕ)
    (vInit : List (Fin n)) (batches : List (EventBatch n)) : TimeM ℕ (KVorVisMap n) :=
  let qFirst := match batches with
    | [] => T.xMax
    | b :: _ => b.q
  let t0 := (T.xMin + qFirst) / 2
  let lo0 := distLinearOrder d t0
  @avlInsertListM n lo0 vInit .nil >>= fun HRest0 ↦
    @refillTopM (Fin n) lo0 k vInit.length .nil HRest0 0 [] >>= fun (HTop0, HRest1, cnt0, _) ↦
      @avlToListM (Fin n) HTop0 >>= fun initTop ↦
        T.kVorVisSweepLoop d k HTop0 HRest1 cnt0 t0 batches >>= fun updates ↦
          pure { initTop := initTop, updates := updates }

/-- Helper: under Euclidean distance with `MetricBatchValid`, no two distinct visible viewpoints
have equal distance on an event-free open interval, so `distLinearOrder` agrees with `<` on `d`. -/
private theorem euclidean_no_tie_on_event_free (T : Terrain n)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (pList : List (Fin n)) (hnodup : pList.Nodup) :
    let cc := (T.computeColVis rs pList).ret
    let cands := (T.bisectorCandidates rs pList).ret
    let batches := (T.sortAndGroupEvents cc.2 cands).ret
    ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
      ∀ u ∈ Set.Ioo a b, ∀ i ∈ T.visibleFinset pList.toFinset u,
        ∀ j ∈ T.visibleFinset pList.toFinset u, i ≠ j →
          dist (T.vertices i) (T.point u) ≠ dist (T.vertices j) (T.point u) := by
  dsimp only
  intro a b ha hab hb hno u hu i hi j hj hij heq
  have hbc := T.bisectorCandidates_spec hrs pList hnodup
  have hsg := T.sortAndGroupEvents_spec (T.computeColVis rs pList).ret.2
    (T.bisectorCandidates rs pList).ret
  dsimp only at hsg
  have hu_open : u ∈ T.openDomain := T.mem_openDomain_iff.mpr
    ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
  obtain ⟨hiP, hvi⟩ := T.mem_visibleFinset.mp hi
  obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hj
  have hbis : u ∈ T.visibleBisectorPts i j := by
    rw [T.mem_visibleBisectorPts_iff]
    refine ⟨T.openDomain_subset_domain hu_open, ?_, hvi, hvj⟩
    rw [T.point_mem_perpBisector_iff]
    have hsq : dist (T.vertices i) (T.point u) ^ 2 = dist (T.vertices j) (T.point u) ^ 2 :=
      congrArg (· ^ 2) heq
    rw [dist_sq_eq_coords, dist_sq_eq_coords] at hsq
    simp only [T.vertex_zero_eq_x, T.vertex_one_eq_y, T.point_zero, T.point_one] at hsq
    linarith
  rcases hbc.2.2.2 i (List.mem_toFinset.mp hiP) j (List.mem_toFinset.mp hjP) hij u hbis with
    h1 | h2
  · obtain ⟨bt, hbt, hq, _⟩ := (hsg.2.2.2.2.2.2.2 u i j).mpr ⟨hu_open, h1⟩
    exact hno bt hbt (hq.symm ▸ hu)
  · obtain ⟨bt, hbt, hq, _⟩ := (hsg.2.2.2.2.2.2.2 u j i).mpr ⟨hu_open, h2⟩
    exact hno bt hbt (hq.symm ▸ hu)

private def KNoEventGap (xMax : ℝ) (allBatches : List (EventBatch n)) (qPrev : ℝ) :
    List (EventBatch n) → Prop
  | [] => qPrev < xMax ∧ ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo qPrev xMax
  | b :: _ => ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo qPrev b.q

/-- Specification of `kVorVisSweepLoop`: maintains the top-`k` two-tree invariant, proves exact
reconstructed `kVorVisLabel` agreement on open intervals, and establishes `O((∑|b| + |B|) log n)`
time and `O(∑|b| + |B|)` storage size independent of `k`. -/
private theorem kVorVisSweepLoop_spec (T : Terrain n) (P : Finset (Fin n)) (k : ℕ)
    (allBatches : List (EventBatch n))
    (hconst_v : ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ allBatches, bt.q ∉ Set.Ioo a b) →
      ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, T.visibleFinset P s = T.visibleFinset P t)
    (hstep_v : ∀ (b : EventBatch n) (a c : ℝ),
      b ∈ allBatches → T.xMin ≤ a → a < b.q → b.q < c → c ≤ T.xMax →
      (∀ bt ∈ allBatches, bt.q ∉ Set.Ioo a b.q) →
      (∀ bt ∈ allBatches, bt.q ∉ Set.Ioo b.q c) →
      T.visibleFinset P ((b.q + c) / 2) =
        (T.visibleFinset P ((a + b.q) / 2) \ b.dis.toFinset) ∪ b.app.toFinset)
    (hmetric : T.MetricBatchValid P (fun i t ↦ dist (T.vertices i) (T.point t)) allBatches)
    (hnotie : ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ allBatches, bt.q ∉ Set.Ioo a b) →
      ∀ u ∈ Set.Ioo a b, ∀ i ∈ T.visibleFinset P u, ∀ j ∈ T.visibleFinset P u, i ≠ j →
        dist (T.vertices i) (T.point u) ≠ dist (T.vertices j) (T.point u)) :
    let d : Fin n → ℝ → ℝ := fun i t ↦ dist (T.vertices i) (T.point t)
    ∀ (batches : List (EventBatch n)) (HTop HRest : AVLTree (Fin n)) (cntTop : ℕ) (qPrev : ℝ),
      (∀ b ∈ batches, b ∈ allBatches) →
      batches.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) →
      T.xMin ≤ qPrev →
      (∀ b ∈ batches, qPrev < b.q) →
      (∀ b ∈ batches, b.q < T.xMax) →
      KNoEventGap T.xMax allBatches qPrev batches →
      (∀ bt ∈ allBatches, qPrev < bt.q → ∃ b ∈ batches, b.q = bt.q) →
      let qCur := match batches with | [] => T.xMax | b :: _ => b.q
      let tCur := (qPrev + qCur) / 2
      let loCur := distLinearOrder d tCur
      @AVLTree.Valid (Fin n) loCur HTop →
      @AVLTree.Valid (Fin n) loCur HRest →
      Disjoint (@AVLTree.elements (Fin n) loCur HTop) (@AVLTree.elements (Fin n) loCur HRest) →
      @AVLTree.elements (Fin n) loCur HTop ∪ @AVLTree.elements (Fin n) loCur HRest =
        T.visibleFinset P tCur →
      cntTop = (@AVLTree.elements (Fin n) loCur HTop).card →
      cntTop = min k (T.visibleFinset P tCur).card →
      (∀ a ∈ @AVLTree.elements (Fin n) loCur HTop, ∀ b ∈ @AVLTree.elements (Fin n) loCur HRest,
        @LT.lt (Fin n) loCur.toLT a b) →
      let res := T.kVorVisSweepLoop d k HTop HRest cntTop tCur batches
      let segs := reconstructKVorVisAux qPrev T.xMax (@AVLTree.elements (Fin n) loCur HTop) res.ret
      res.time ≤ (batches.map EventBatch.size).sum * (68 * Nat.clog 2 n + 102) +
        batches.length * (18 * Nat.clog 2 n + 28) ∧
      (res.ret.map fun u ↦ 1 + u.added.length + u.removed.length).sum ≤
        batches.length + 10 * (batches.map EventBatch.size).sum ∧
      IsContiguousDecomp qPrev T.xMax segs ∧
      (∀ seg ∈ segs, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.kVorVisLabel P k t = some seg.2.2) := by
  intro d batches
  induction batches with
  | nil =>
    intro HTop HRest cntTop qPrev _ _ hmin _ _ hno _
    dsimp only
    intro hvT hvR hdisj hunion hcnt hmink hsep
    have hq_lt : qPrev < T.xMax := hno.1
    set tCur := (qPrev + T.xMax) / 2
    have htm : tCur ∈ Set.Ioo qPrev T.xMax :=
      ⟨by dsimp only [tCur]; linarith, by dsimp only [tCur]; linarith⟩
    simp only [kVorVisSweepLoop, TimeM.time_pure, TimeM.ret_pure, reconstructKVorVisAux,
      List.map_nil, List.sum_nil, List.length_nil, zero_mul, mul_zero, add_zero, le_rfl,
      isContiguousDecomp_singleton, List.mem_singleton, true_and, and_true]
    refine ⟨hq_lt, ?_⟩
    rintro seg rfl t ht
    rw [T.kVorVisLabel_eq_some_iff, T.isKClosestVisible_iff]
    have hVeq := hconst_v qPrev T.xMax hmin hq_lt le_rfl hno.2 tCur htm t ht
    have hord := hmetric.1 qPrev T.xMax hmin hq_lt le_rfl hno.2 tCur htm t ht
    have hsub_tCur : @AVLTree.elements (Fin n) (distLinearOrder d tCur) HTop ⊆
        T.visibleFinset P tCur := by rw [← hunion]; exact Finset.subset_union_left
    refine ⟨hVeq ▸ hsub_tCur, by rw [← hVeq, ← hcnt, hmink], fun i hi j hj hj_not ↦ ?_⟩
    have hj_cur : j ∈ T.visibleFinset P tCur := hVeq ▸ hj
    have hjR : j ∈ @AVLTree.elements (Fin n) (distLinearOrder d tCur) HRest := by
      rw [← hunion, Finset.mem_union] at hj_cur
      exact hj_cur.resolve_left hj_not
    have hlt_cur : @LT.lt (Fin n) (distLinearOrder d tCur).toLT i j := hsep i hi j hjR
    have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi)
    have hdi_lt : d i tCur < d j tCur := by
      rcases (distLinearOrder_lt d tCur i j).mp hlt_cur with h | ⟨heq, _⟩
      · exact h
      · exact absurd heq (hnotie qPrev T.xMax hmin hq_lt le_rfl hno.2 tCur htm i (hsub_tCur hi)
          j hj_cur hij)
    exact (hord i (hsub_tCur hi) j hj_cur hij).mp hdi_lt
  | cons b rest ih =>
    intro HTop HRest cntTop qPrev hsub hpair hmin hgt hlt hno hcov
    dsimp only
    intro hvT hvR hdisj hunion hcnt hmink hsep
    obtain ⟨hb_rest, hrest_pair⟩ := List.pairwise_cons.mp hpair
    have hb_in : b ∈ allBatches := hsub b (List.mem_cons_self ..)
    have hq_lt_b : qPrev < b.q := hgt b (List.mem_cons_self ..)
    have hb_lt_max : b.q < T.xMax := hlt b (List.mem_cons_self ..)
    set qNext := match rest with | [] => T.xMax | b' :: _ => b'.q
    have hb_lt_next : b.q < qNext := by
      cases rest with
      | nil => exact hb_lt_max
      | cons b' _ => exact hb_rest b' (List.mem_cons_self ..)
    have hqNext_le : qNext ≤ T.xMax := by
      cases rest with
      | nil => exact le_rfl
      | cons b' _ => exact le_of_lt (hlt b' (List.mem_cons_of_mem b (List.mem_cons_self ..)))
    have hno_next : ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo b.q qNext := by
      intro bt hbt hmem
      obtain ⟨b', hb'_in, hb'_eq⟩ := hcov bt hbt (lt_trans hq_lt_b hmem.1)
      rcases List.mem_cons.mp hb'_in with rfl | hb'_rest
      · linarith [hmem.1]
      · cases rest with
        | nil => exact List.not_mem_nil hb'_rest
        | cons b1 tail =>
          rcases List.mem_cons.mp hb'_rest with rfl | hb'_tail
          · exact lt_irrefl _ (hb'_eq ▸ hmem.2)
          · have hlt1 := (List.pairwise_cons.mp hrest_pair).1 b' hb'_tail
            dsimp only [qNext] at hmem; linarith [hmem.2]
    set tCur := (qPrev + b.q) / 2
    set tNext := (b.q + qNext) / 2
    let loCur : LinearOrder (Fin n) := distLinearOrder d tCur
    let loNext : LinearOrder (Fin n) := distLinearOrder d tNext
    set H := 2 * Nat.clog 2 n + 2
    have hH_cur : ∀ t : AVLTree (Fin n), @AVLTree.Valid (Fin n) loCur t → t.cachedHeight ≤ H :=
      fun _ hv ↦ @avlTree_fin_height_le n loCur _ hv
    have hH_next : ∀ t : AVLTree (Fin n), @AVLTree.Valid (Fin n) loNext t → t.cachedHeight ≤ H :=
      fun _ hv ↦ @avlTree_fin_height_le n loNext _ hv
    have hdis := @eraseDisFromPairM_spec (Fin n) loCur H hH_cur b.dis HTop HRest cntTop []
      hvT hvR hdisj hcnt
    dsimp only at hdis
    set r1 := @eraseDisFromPairM (Fin n) loCur b.dis HTop HRest cntTop []
    set HTop1 := r1.ret.1; set HRest1 := r1.ret.2.1
    set cnt1 := r1.ret.2.2.1; set rem1 := r1.ret.2.2.2
    have hsw := @eraseSwapsFromPairM_spec (Fin n) loCur H hH_cur (flattenSwapEndpoints b.swaps)
      HTop1 HRest1 cnt1 rem1 [] hdis.2.1 hdis.2.2.1 hdis.2.2.2.1 hdis.2.2.2.2.1
    dsimp only at hsw
    set r2 := @eraseSwapsFromPairM (Fin n) loCur (flattenSwapEndpoints b.swaps) HTop1 HRest1
      cnt1 rem1 []
    set HTop2 := r2.ret.1; set HRest2 := r2.ret.2.1
    set cnt2 := r2.ret.2.2.1; set rem2 := r2.ret.2.2.2.1; set reins := r2.ret.2.2.2.2
    have hflat_len : (flattenSwapEndpoints b.swaps).length = 2 * b.swaps.length :=
      flattenSwapEndpoints_length b.swaps
    have hT2_sub : @AVLTree.elements (Fin n) loCur HTop2 ⊆
        T.visibleFinset P tCur \ b.dis.toFinset := by
      intro x hx
      rw [hsw.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.1] at hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
      exact ⟨hunion ▸ Finset.mem_union_left _ hx.1.1, hx.1.2⟩
    have hR2_sub : @AVLTree.elements (Fin n) loCur HRest2 ⊆
        T.visibleFinset P tCur \ b.dis.toFinset := by
      intro x hx
      rw [hsw.2.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.2.1] at hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
      exact ⟨hunion ▸ Finset.mem_union_right _ hx.1.1, hx.1.2⟩
    have hT2_nosw : ∀ x ∈ @AVLTree.elements (Fin n) loCur HTop2,
        ∀ p ∈ b.swaps, x ≠ p.1 ∧ x ≠ p.2 := by
      intro x hx p hp
      rw [hsw.2.2.2.2.2.2.2.1] at hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx
      exact ⟨fun h ↦ hx.2 ((mem_flattenSwapEndpoints b.swaps x).mpr ⟨p, hp, Or.inl h⟩),
        fun h ↦ hx.2 ((mem_flattenSwapEndpoints b.swaps x).mpr ⟨p, hp, Or.inr h⟩)⟩
    have hR2_nosw : ∀ x ∈ @AVLTree.elements (Fin n) loCur HRest2,
        ∀ p ∈ b.swaps, x ≠ p.1 ∧ x ≠ p.2 := by
      intro x hx p hp
      rw [hsw.2.2.2.2.2.2.2.2.1] at hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx
      exact ⟨fun h ↦ hx.2 ((mem_flattenSwapEndpoints b.swaps x).mpr ⟨p, hp, Or.inl h⟩),
        fun h ↦ hx.2 ((mem_flattenSwapEndpoints b.swaps x).mpr ⟨p, hp, Or.inr h⟩)⟩
    have hT2_eq_sdiff : @AVLTree.elements (Fin n) loCur HTop2 =
        @AVLTree.elements (Fin n) loCur HTop \ rem2.toFinset := by
      ext x
      rw [hsw.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.1]
      simp only [Finset.mem_sdiff, List.mem_toFinset, hsw.2.2.2.2.2.2.2.2.2.1,
        hdis.2.2.2.2.2.2.2.2, List.not_mem_nil, false_or, hdis.2.2.2.2.2.2.1]
      tauto
    have hT2_v_next : @AVLTree.Valid (Fin n) loNext HTop2 :=
      avlTree_valid_transfer loCur loNext hsw.2.1 fun i hi j hj hlt_ij ↦
        hmetric.2 b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next
          i (hT2_sub hi) j (hT2_sub hj) (hT2_nosw i hi) (hT2_nosw j hj) hlt_ij
    have hR2_v_next : @AVLTree.Valid (Fin n) loNext HRest2 :=
      avlTree_valid_transfer loCur loNext hsw.2.2.1 fun i hi j hj hlt_ij ↦
        hmetric.2 b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next
          i (hR2_sub hi) j (hR2_sub hj) (hR2_nosw i hi) (hR2_nosw j hj) hlt_ij
    have hT2_el_eq : @AVLTree.elements (Fin n) loNext HTop2 =
        @AVLTree.elements (Fin n) loCur HTop2 := avlTree_elements_eq loNext loCur HTop2
    have hR2_el_eq : @AVLTree.elements (Fin n) loNext HRest2 =
        @AVLTree.elements (Fin n) loCur HRest2 := avlTree_elements_eq loNext loCur HRest2
    have hdisj2_next : Disjoint (@AVLTree.elements (Fin n) loNext HTop2)
        (@AVLTree.elements (Fin n) loNext HRest2) := by
      rw [hT2_el_eq, hR2_el_eq]; exact hsw.2.2.2.1
    have hsep2_next : ∀ a ∈ @AVLTree.elements (Fin n) loNext HTop2,
        ∀ z ∈ @AVLTree.elements (Fin n) loNext HRest2, @LT.lt (Fin n) loNext.toLT a z := by
      intro a ha z hz
      rw [hT2_el_eq] at ha; rw [hR2_el_eq] at hz
      have ha_old : a ∈ @AVLTree.elements (Fin n) loCur HTop := by
        rw [hsw.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.1] at ha
        simp only [Finset.mem_sdiff] at ha; exact ha.1.1
      have hz_old : z ∈ @AVLTree.elements (Fin n) loCur HRest := by
        rw [hsw.2.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.2.1] at hz
        simp only [Finset.mem_sdiff] at hz; exact hz.1.1
      exact hmetric.2 b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next
        a (hT2_sub ha) z (hR2_sub hz) (hT2_nosw a ha) (hR2_nosw z hz) (hsep a ha_old z hz_old)
    have hinsR := @insertIntoRestM_spec (Fin n) loNext H hH_next (reins ++ b.app) HTop2 HRest2
      hT2_v_next hR2_v_next hdisj2_next
    dsimp only at hinsR
    set HRest3 := (@insertIntoRestM (Fin n) loNext (reins ++ b.app) HTop2 HRest2).ret
    have hunion3 : @AVLTree.elements (Fin n) loNext HTop2 ∪
        @AVLTree.elements (Fin n) loNext HRest3 = T.visibleFinset P tNext := by
      set A := @AVLTree.elements (Fin n) loCur HTop
      set B := @AVLTree.elements (Fin n) loCur HRest
      have huAB : A ∪ B = T.visibleFinset P tCur := hunion
      rw [hinsR.2.2.2, hT2_el_eq, hR2_el_eq,
        hstep_v b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next, ← huAB]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
        hsw.2.2.2.2.2.2.2.1, hsw.2.2.2.2.2.2.2.2.1, hsw.2.2.2.2.2.2.2.2.2.2,
        hdis.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.2.1, List.not_mem_nil, false_or]
      constructor
      · rintro (⟨⟨hA, hnd⟩, _⟩ | ⟨⟨hB, hnd⟩, _⟩ | ⟨(⟨⟨hA, hnd⟩ | ⟨hB, hnd⟩, _⟩ | happ), _⟩)
        · exact Or.inl ⟨Or.inl hA, hnd⟩
        · exact Or.inl ⟨Or.inr hB, hnd⟩
        · exact Or.inl ⟨Or.inl hA, hnd⟩
        · exact Or.inl ⟨Or.inr hB, hnd⟩
        · exact Or.inr happ
      · rintro (⟨hA | hB, hnd⟩ | happ)
        · exact if hs : x ∈ flattenSwapEndpoints b.swaps then
            Or.inr (Or.inr ⟨Or.inl ⟨Or.inl ⟨hA, hnd⟩, hs⟩, fun h ↦ h.2 hs⟩)
          else Or.inl ⟨⟨hA, hnd⟩, hs⟩
        · exact if hs : x ∈ flattenSwapEndpoints b.swaps then
            Or.inr (Or.inr ⟨Or.inl ⟨Or.inr ⟨hB, hnd⟩, hs⟩, fun h ↦ h.2 hs⟩)
          else Or.inr (Or.inl ⟨⟨hB, hnd⟩, hs⟩)
        · exact if h1 : (x ∈ A ∧ x ∉ b.dis) ∧ x ∉ flattenSwapEndpoints b.swaps then
            Or.inl h1 else Or.inr (Or.inr ⟨Or.inr happ, h1⟩)
    have hbad3_sub : @badRest (Fin n) loNext HTop2 HRest3 ⊆
        @List.toFinset (Fin n) loNext.toDecidableEq (reins ++ b.app) := by
      intro z hz
      simp only [badRest, Finset.mem_filter, hinsR.2.2.2, Finset.mem_union, Finset.mem_sdiff] at hz
      rcases hz.1 with hzR2 | ⟨hz_in, _⟩
      · obtain ⟨a, haT2, hza⟩ := hz.2
        exact absurd hza (@lt_asymm (Fin n) loNext.toPreorder _ _ (hsep2_next a haT2 z hzR2))
      · exact hz_in
    have hbad3_card : (@badRest (Fin n) loNext HTop2 HRest3).card ≤
        b.app.length + 2 * b.swaps.length := by
      have h1 := Finset.card_le_card hbad3_sub
      have h2 := @List.toFinset_card_le (Fin n) loNext.toDecidableEq (reins ++ b.app)
      have h3 : (reins ++ b.app).length = reins.length + b.app.length := List.length_append
      have h4 := hsw.2.2.2.2.2.2.1
      simp only [List.length_nil, zero_add] at h4
      omega
    have hcnt2_le : cnt2 ≤ k := by
      have hle_top : (@AVLTree.elements (Fin n) loCur HTop2).card ≤
          (@AVLTree.elements (Fin n) loCur HTop).card :=
        Finset.card_le_card (by rw [hT2_eq_sdiff]; exact Finset.sdiff_subset)
      rw [hsw.2.2.2.2.1]; omega
    have hrefill_fuel : min (k - cnt2) (@AVLTree.elements (Fin n) loNext HRest3).card ≤
        b.dis.length + b.app.length + 2 * b.swaps.length := by
      by_cases hk_full : cntTop = k
      · have hrem_le : cntTop - cnt2 ≤ rem2.length := by
          rw [hcnt, hsw.2.2.2.2.1, hT2_eq_sdiff]
          have h1 := Finset.card_le_card_sdiff_add_card (s := @AVLTree.elements (Fin n) loCur HTop)
            (t := rem2.toFinset)
          have h2 := List.toFinset_card_le rem2
          omega
        have hrem2_len : rem2.length ≤ b.dis.length + 2 * b.swaps.length := by
          have h1 := hdis.2.2.2.2.2.1; have h2 := hsw.2.2.2.2.2.1
          simp only [List.length_nil, zero_add] at h1; omega
        exact le_trans (min_le_left ..) (by omega)
      · have hR_emp : @AVLTree.elements (Fin n) loCur HRest = ∅ := by
          have hcard_u : (@AVLTree.elements (Fin n) loCur HTop).card +
              (@AVLTree.elements (Fin n) loCur HRest).card = (T.visibleFinset P tCur).card := by
            rw [← hunion, Finset.card_union_of_disjoint hdisj]
          exact Finset.card_eq_zero.mp (by omega)
        have hR2_emp : @AVLTree.elements (Fin n) loNext HRest2 = ∅ := by
          rw [hR2_el_eq, hsw.2.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.2.1, hR_emp]; simp
        have hR3_card : (@AVLTree.elements (Fin n) loNext HRest3).card ≤
            b.app.length + 2 * b.swaps.length := by
          rw [hinsR.2.2.2, hR2_emp, @Finset.empty_union (Fin n) loNext.toDecidableEq]
          have h1 := Finset.card_le_card (@Finset.sdiff_subset (Fin n) loNext.toDecidableEq
            (@List.toFinset (Fin n) loNext.toDecidableEq (reins ++ b.app))
            (@AVLTree.elements (Fin n) loNext HTop2))
          have h2 := @List.toFinset_card_le (Fin n) loNext.toDecidableEq (reins ++ b.app)
          have h3 : (reins ++ b.app).length = reins.length + b.app.length := List.length_append
          have h4 := hsw.2.2.2.2.2.2.1; simp only [List.length_nil, zero_add] at h4; omega
        exact le_trans (min_le_right ..) (by omega)
    set fuelRefill := b.dis.length + b.app.length + 2 * b.swaps.length
    have href := @refillTopM_spec (Fin n) loNext H hH_next k fuelRefill HTop2 HRest3 cnt2 []
      hT2_v_next hinsR.2.1 hinsR.2.2.1 (by rw [hT2_el_eq]; exact hsw.2.2.2.2.1) hcnt2_le
      hrefill_fuel (by simp) (by simp)
    dsimp only at href
    set r4 := @refillTopM (Fin n) loNext k fuelRefill HTop2 HRest3 cnt2 []
    set HTop4 := r4.ret.1; set HRest4 := r4.ret.2.1
    set cnt4 := r4.ret.2.2.1; set add4 := r4.ret.2.2.2
    set fuelSwap := b.app.length + 2 * b.swaps.length
    have hswd := @swapDownM_spec (Fin n) loNext H hH_next (@AVLTree.elements (Fin n) loNext HTop2)
      fuelSwap HTop4 HRest4 add4 [] href.2.1 href.2.2.1 href.2.2.2.1
      (le_trans href.2.2.2.2.2.2.2.2.2.2.2.2 hbad3_card)
      href.2.2.2.2.2.2.2.2.2.1 href.2.2.2.2.2.2.2.2.2.2.1 (by simp)
      (by simp [href.2.2.2.2.2.2.2.1])
    dsimp only at hswd
    set r5 := @swapDownM (Fin n) loNext fuelSwap HTop4 HRest4 add4 []
    set HTop5 := r5.ret.1; set HRest5 := r5.ret.2.1
    set add5 := r5.ret.2.2.1; set rem5 := r5.ret.2.2.2
    have hunion5 : @AVLTree.elements (Fin n) loNext HTop5 ∪
        @AVLTree.elements (Fin n) loNext HRest5 = T.visibleFinset P tNext := by
      rw [← hunion3]; ext x
      have h1 := Finset.ext_iff.mp hswd.2.2.2.2.2.1 x
      have h2 := Finset.ext_iff.mp href.2.2.2.2.2.2.1 x
      simp only [Finset.mem_union] at h1 h2 ⊢; exact h1.trans h2
    have hcnt5 : cnt4 = (@AVLTree.elements (Fin n) loNext HTop5).card := by
      rw [hswd.2.2.2.2.1, href.2.2.2.2.1]
    have hmink5 : cnt4 = min k (T.visibleFinset P tNext).card := by
      rw [href.2.2.2.2.2.1, ← hunion3, Finset.card_union_of_disjoint hinsR.2.2.1]
    have hnext_set : (@AVLTree.elements (Fin n) loCur HTop \ (rem2 ++ rem5).toFinset) ∪
        add5.toFinset = @AVLTree.elements (Fin n) loNext HTop5 := by
      ext x
      have h5 := Finset.ext_iff.mp hswd.2.2.2.2.2.2.2.1 x
      have h2 := Finset.ext_iff.mp hT2_eq_sdiff x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
        hT2_el_eq] at h5 h2 ⊢
      rw [h5, h2]
      exact ⟨fun h ↦ h.elim (fun ⟨hT, hnr⟩ ↦ Or.inl ⟨⟨hT, fun h ↦ hnr (Or.inl h)⟩,
        fun h ↦ hnr (Or.inr h)⟩) Or.inr,
        fun h ↦ h.elim (fun ⟨⟨hT, h1⟩, h2⟩ ↦ Or.inl ⟨hT, fun h ↦ h.elim h1 h2⟩) Or.inr⟩
    have hcov_rest : ∀ bt ∈ allBatches, b.q < bt.q → ∃ b' ∈ rest, b'.q = bt.q := by
      intro bt hbt hlt_bt
      obtain ⟨b', hb'_in, hb'_eq⟩ := hcov bt hbt (lt_trans hq_lt_b hlt_bt)
      rcases List.mem_cons.mp hb'_in with rfl | hb'_rest
      · linarith
      · exact ⟨b', hb'_rest, hb'_eq⟩
    have hno_rest : KNoEventGap T.xMax allBatches b.q rest := by
      cases rest with
      | nil => exact ⟨hb_lt_max, hno_next⟩
      | cons b' _ => exact hno_next
    have hrec := ih HTop5 HRest5 cnt4 b.q (fun x hx ↦ hsub x (List.mem_cons_of_mem b hx)) hrest_pair
      (le_trans hmin (le_of_lt hq_lt_b)) hb_rest (fun x hx ↦ hlt x (List.mem_cons_of_mem b hx))
      hno_rest hcov_rest hswd.2.1 hswd.2.2.1 hswd.2.2.2.1 hunion5 hcnt5 hmink5
      hswd.2.2.2.2.2.2.1
    dsimp only at hrec
    have hcur_agree : ∀ t ∈ Set.Ioo qPrev b.q,
        T.kVorVisLabel P k t = some (@AVLTree.elements (Fin n) loCur HTop) := by
      intro t ht
      rw [T.kVorVisLabel_eq_some_iff, T.isKClosestVisible_iff]
      have htm : tCur ∈ Set.Ioo qPrev b.q :=
        ⟨by dsimp only [tCur]; linarith, by dsimp only [tCur]; linarith⟩
      have hVeq := hconst_v qPrev b.q hmin hq_lt_b (le_of_lt hb_lt_max) hno tCur htm t ht
      have hord := hmetric.1 qPrev b.q hmin hq_lt_b (le_of_lt hb_lt_max) hno tCur htm t ht
      have hsub_tCur : @AVLTree.elements (Fin n) loCur HTop ⊆ T.visibleFinset P tCur := by
        rw [← hunion]; exact Finset.subset_union_left
      refine ⟨hVeq ▸ hsub_tCur, by rw [← hVeq, ← hcnt, hmink], fun i hi j hj hj_not ↦ ?_⟩
      have hj_cur : j ∈ T.visibleFinset P tCur := hVeq ▸ hj
      have hjR : j ∈ @AVLTree.elements (Fin n) loCur HRest := by
        rw [← hunion, Finset.mem_union] at hj_cur
        exact hj_cur.resolve_left hj_not
      have hlt_cur : @LT.lt (Fin n) loCur.toLT i j := hsep i hi j hjR
      have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi)
      have hdi_lt : d i tCur < d j tCur := by
        rcases (distLinearOrder_lt d tCur i j).mp hlt_cur with h | ⟨heq, _⟩
        · exact h
        · exact absurd heq (hnotie qPrev b.q hmin hq_lt_b (le_of_lt hb_lt_max) hno tCur htm
            i (hsub_tCur hi) j hj_cur hij)
      exact (hord i (hsub_tCur hi) j hj_cur hij).mp hdi_lt
    unfold kVorVisSweepLoop
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      reconstructKVorVisAux, List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
    have hnext_rw : (@AVLTree.elements (Fin n) loCur HTop \ (rem2 ++ rem5).toFinset) ∪
        add5.toFinset = @AVLTree.elements (Fin n) loNext HTop5 := hnext_set
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hdis.1; have h2 := hsw.1; have h3 := hinsR.1
      have h4 := href.1; have h5 := hswd.1; have h6 := hrec.1
      have hreins_len : reins.length ≤ 2 * b.swaps.length := by
        have := hsw.2.2.2.2.2.2.1; simp only [List.length_nil, zero_add] at this; omega
      have hlen_app : (reins ++ b.app).length ≤ b.app.length + 2 * b.swaps.length := by
        rw [List.length_append]; omega
      have hmul_ins : (reins ++ b.app).length * (2 * H + 2) ≤
          (b.app.length + 2 * b.swaps.length) * (2 * H + 2) :=
        Nat.mul_le_mul_right _ hlen_app
      have hsz : b.size = b.dis.length + b.app.length + b.swaps.length := rfl
      have hfr : fuelRefill = b.dis.length + b.app.length + 2 * b.swaps.length := rfl
      have hfs : fuelSwap = b.app.length + 2 * b.swaps.length := rfl
      have hHdef : H = 2 * Nat.clog 2 n + 2 := rfl
      change r1.time + (r2.time +
        ((@insertIntoRestM (Fin n) loNext (reins ++ b.app) HTop2 HRest2).time +
          (r4.time + (r5.time +
            ((T.kVorVisSweepLoop d k HTop5 HRest5 cnt4 tNext rest).time + (1 + 0)))))) ≤ _
      nlinarith only [h1, h2, h3, h4, h5, h6, hflat_len, hmul_ins, hsz, hfr, hfs, hHdef]
    · have ha4 := href.2.2.2.2.2.2.2.2.2.2.2.1; have ha5 := hswd.2.2.2.2.2.2.2.2.1
      have hr5 := hswd.2.2.2.2.2.2.2.2.2; have hr1 := hdis.2.2.2.2.2.1; have hr2 := hsw.2.2.2.2.2.1
      have hrec_sz : ((T.kVorVisSweepLoop d k HTop5 HRest5 cnt4 tNext rest).ret.map
          fun u ↦ 1 + u.added.length + u.removed.length).sum ≤
          rest.length + 10 * (rest.map EventBatch.size).sum := hrec.2.1
      simp only [List.length_nil, zero_add, List.length_append] at ha4 ha5 hr5 hr1 hr2 ⊢
      have hsz : b.size = b.dis.length + b.app.length + b.swaps.length := rfl
      have hfr : fuelRefill = b.dis.length + b.app.length + 2 * b.swaps.length := rfl
      have hfs : fuelSwap = b.app.length + 2 * b.swaps.length := rfl
      change (1 + add5.length + (rem2.length + rem5.length)) +
        ((T.kVorVisSweepLoop d k HTop5 HRest5 cnt4 tNext rest).ret.map
          fun u ↦ 1 + u.added.length + u.removed.length).sum ≤ _
      omega
    · rw [hnext_rw]
      cases htl : reconstructKVorVisAux b.q T.xMax (@AVLTree.elements (Fin n) loNext HTop5)
          (T.kVorVisSweepLoop d k HTop5 HRest5 cnt4 tNext rest).ret with
      | nil => rw [htl] at hrec; exact False.elim ((isContiguousDecomp_nil ..).mp hrec.2.2.1)
      | cons s0 srest =>
        rw [htl] at hrec
        exact ⟨rfl, hq_lt_b, hrec.2.2.1⟩
    · rw [hnext_rw]
      rintro seg (rfl | hmem) t ht
      · exact hcur_agree t ht
      · exact hrec.2.2.2 seg hmem t ht

/-- Complete end-to-end `O(n + (m^2 + k_c) log n)`-time, `O(n + m^2 + k_c)`-space (independent
of `k`) algorithm computing the `k`th-order Voronoi visibility map `VorVis_k(T, P)`
(`arXiv:2301.05049`, Section 4.1). -/
noncomputable def computeKVorVis (T : Terrain n) (k : ℕ) (pList : List (Fin n)) :
    TimeM ℕ (KVorVisMap n) :=
  T.buildRayShooter >>= fun rs ↦
    T.computeColVis rs pList >>= fun (vInit, evs) ↦
      T.bisectorCandidates rs pList >>= fun cands ↦
        T.sortAndGroupEvents evs cands >>= fun batches ↦
          T.runKVorVisSweep (fun i t ↦ dist (T.vertices i) (T.point t)) k vInit batches

/-- **Theorem 3** (`main.tex:648-650`): The `k`th-order Voronoi visibility map `VorVis_k(T, P)` of
a 1.5D terrain can be constructed in `O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` space
(independent of `k`, using the differential representation of `main.tex:642`). -/
theorem theorem_kVorVis_algorithm (T : Terrain n) (k : ℕ) (pList : List (Fin n))
    (hnodup : pList.Nodup) (hntc : T.NoThreeCollinear) :
    let P := pList.toFinset
    let res := T.computeKVorVis k pList
    let segs := T.reconstructKVorVis res.ret
    -- 1. Correctness: reconstructed contiguous partition agrees pointwise with `kVorVisLabel`
    IsContiguousDecomp T.xMin T.xMax segs ∧
    (∀ seg ∈ segs, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.kVorVisLabel P k t = some seg.2.2) ∧
    -- 2. Space bound (independent of `k`): `O(m^2 + k_c)` stored diff entries
    res.ret.storageSize ≤ 44 * T.colVisComplexity P + 78 * P.card ^ 2 ∧
    -- 3. Time bound (independent of `k`): `O(n + (m^2 + k_c) log n)`
    res.time ≤ 4814 * n +
      (436 * Nat.clog 2 n + 642) * T.colVisComplexity P +
      (878 * Nat.clog 2 n + 1230) * P.card ^ 2 + (6 * Nat.clog 2 n + 22) := by
  set P := pList.toFinset
  set d : Fin n → ℝ → ℝ := fun i t ↦ dist (T.vertices i) (T.point t)
  have hP_card : P.card = pList.length := List.toFinset_card_of_nodup hnodup
  have hP_le_n : P.card ≤ n := by
    have := Finset.card_le_univ P; simpa [Fintype.card_fin] using this
  have hm_le_sq : P.card ≤ P.card ^ 2 := Nat.le_self_pow (by decide) P.card
  have hrs := T.buildRayShooter_spec
  set rs := T.buildRayShooter.ret
  have hcc := T.computeColVis_spec hntc hrs.2 pList hnodup
  dsimp only at hcc
  set vInit := (T.computeColVis rs pList).ret.1
  set evs := (T.computeColVis rs pList).ret.2
  have hbc := T.bisectorCandidates_spec hrs.2 pList hnodup
  set cands := (T.bisectorCandidates rs pList).ret
  have hsg := T.sortAndGroupEvents_spec evs cands
  dsimp only at hsg
  set batches := (T.sortAndGroupEvents evs cands).ret
  have hbv := T.batchVisValid_of_colVis hntc hrs.2 pList hnodup cands
  dsimp only at hbv
  have hmv := T.metricBatchValid_euclidean hntc hrs.2 pList hnodup
  dsimp only at hmv
  have hnt := T.euclidean_no_tie_on_event_free hrs.2 pList hnodup
  dsimp only at hnt
  obtain ⟨hopen, hpair, hconst_v, hinit_v, hstep_v⟩ := hbv
  set qFirst := match batches with | [] => T.xMax | b :: _ => b.q
  set t0 := (T.xMin + qFirst) / 2
  have hinit_v' : T.visibleFinset P t0 = vInit.toFinset := hinit_v
  let lo0 : LinearOrder (Fin n) := distLinearOrder d t0
  set H := 2 * Nat.clog 2 n + 2
  have hH0 : ∀ t : AVLTree (Fin n), @AVLTree.Valid (Fin n) lo0 t → t.cachedHeight ≤ H :=
    fun _ hv ↦ @avlTree_fin_height_le n lo0 _ hv
  have hins0 := @avlInsertListM_spec n lo0 vInit .nil (@AVLTree.valid_nil (Fin n) lo0)
  set HRest0 := (@avlInsertListM n lo0 vInit .nil).ret
  have hR0_el : @AVLTree.elements (Fin n) lo0 HRest0 = T.visibleFinset P t0 := by
    ext x
    simp only [hins0.2.2, @AVLTree.elements_nil (Fin n) lo0, Finset.empty_union,
      List.mem_toFinset, hinit_v']
  have hR0_card_le : (@AVLTree.elements (Fin n) lo0 HRest0).card ≤ vInit.length := by
    rw [hins0.2.2, @AVLTree.elements_nil (Fin n) lo0, Finset.empty_union]
    exact @List.toFinset_card_le (Fin n) _ vInit
  have href0 := @refillTopM_spec (Fin n) lo0 H hH0 k vInit.length .nil HRest0 0 []
    (@AVLTree.valid_nil (Fin n) lo0) hins0.2.1 (by simp) (by simp) (Nat.zero_le k)
    (le_trans (min_le_right ..) hR0_card_le) (by simp) (by simp)
  dsimp only at href0
  set r0 := @refillTopM (Fin n) lo0 k vInit.length .nil HRest0 0 []
  set HTop0 := r0.ret.1; set HRest1 := r0.ret.2.1; set cnt0 := r0.ret.2.2.1
  have hsep0 : ∀ a ∈ @AVLTree.elements (Fin n) lo0 HTop0,
      ∀ z ∈ @AVLTree.elements (Fin n) lo0 HRest1, @LT.lt (Fin n) lo0.toLT a z := by
    intro a ha z hz
    have ha_add : a ∈ r0.ret.2.2.2 := by
      have hmem := (Finset.ext_iff.mp href0.2.2.2.2.2.2.2.1 a).mp ha
      simp only [Finset.mem_union, @AVLTree.elements_nil (Fin n) lo0, Finset.notMem_empty,
        false_or, List.mem_toFinset] at hmem
      exact hmem
    exact href0.2.2.2.2.2.2.2.2.2.2.1 a ha_add z hz
  have hunion0 : @AVLTree.elements (Fin n) lo0 HTop0 ∪ @AVLTree.elements (Fin n) lo0 HRest1 =
      T.visibleFinset P t0 := by
    ext x
    have hmem := Finset.ext_iff.mp href0.2.2.2.2.2.2.1 x
    simp only [Finset.mem_union, @AVLTree.elements_nil (Fin n) lo0, Finset.notMem_empty,
      false_or, hR0_el] at hmem ⊢
    exact hmem
  have hmink0 : cnt0 = min k (T.visibleFinset P t0).card := by
    rw [href0.2.2.2.2.2.1, @AVLTree.elements_nil (Fin n) lo0, Finset.card_empty, zero_add, hR0_el]
  have htoList := @avlToListM_spec (Fin n) lo0 HTop0 href0.2.1
  have hinitTop_set : (@avlToListM (Fin n) HTop0).ret.toFinset =
      @AVLTree.elements (Fin n) lo0 HTop0 := by
    ext x; rw [List.mem_toFinset]; exact htoList.2.2.2 x
  have htop0_card_le : (@AVLTree.elements (Fin n) lo0 HTop0).card ≤ P.card :=
    Finset.card_le_card (Finset.Subset.trans (by rw [← hunion0]; exact Finset.subset_union_left)
      (fun x hx ↦ (T.mem_visibleFinset.mp hx).1))
  have hinitTop_len : (@avlToListM (Fin n) HTop0).ret.length ≤ P.card := by
    rw [htoList.2.2.1]; exact htop0_card_le
  have hno0 : KNoEventGap T.xMax batches T.xMin batches := by
    have hpair' : batches.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) := hpair
    cases hbatches : batches with
    | nil => exact ⟨T.xMin_lt_xMax, fun _ h ↦ by simp at h⟩
    | cons b rest =>
      intro bt hbt hmem
      rcases List.mem_cons.mp hbt with rfl | hrest
      · exact lt_irrefl _ hmem.2
      · rw [hbatches] at hpair'
        have hlt := (List.pairwise_cons.mp hpair').1 bt hrest
        linarith [hmem.2]
  have hloop := T.kVorVisSweepLoop_spec P k batches hconst_v hstep_v hmv hnt batches
    HTop0 HRest1 cnt0 T.xMin (fun _ h ↦ h) hpair le_rfl
    (fun b hb ↦ (T.mem_openDomain_iff.mp (hopen b hb)).1)
    (fun b hb ↦ (T.mem_openDomain_iff.mp (hopen b hb)).2)
    hno0 (fun bt hbt _ ↦ ⟨bt, hbt, rfl⟩) href0.2.1 href0.2.2.1 href0.2.2.2.1 hunion0
    href0.2.2.2.2.1 hmink0 hsep0
  dsimp only at hloop
  set L := evs.length + cands.length
  have hL_bound : L ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 := by
    have h1 : evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 := hcc.2.2.1
    have h2 := hbc.2.1; rw [← hP_card] at h2; dsimp only [L]; omega
  have hkc_le : T.colVisComplexity P ≤ 2 * n ^ 2 := by
    have h1 := T.colVisComplexity_le_sq P; have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    have hmul : P.card * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hP_le_n
    omega
  have hL_sq : L ≤ 15 * n ^ 2 := by
    have hm2 : P.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hP_le_n 2; omega
  have hclogL := clog_le_two_mul_clog_add_five T.hn hL_sq
  unfold computeKVorVis runKVorVisSweep reconstructKVorVis KVorVisMap.storageSize
  simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
  have hseg_eq : reconstructKVorVisAux T.xMin T.xMax (@avlToListM (Fin n) HTop0).ret.toFinset
      (T.kVorVisSweepLoop d k HTop0 HRest1 cnt0 t0 batches).ret =
      reconstructKVorVisAux T.xMin T.xMax (@AVLTree.elements (Fin n) lo0 HTop0)
        (T.kVorVisSweepLoop d k HTop0 HRest1 cnt0 t0 batches).ret := by rw [hinitTop_set]
  refine ⟨by rw [hseg_eq]; exact hloop.2.2.1, by rw [hseg_eq]; exact hloop.2.2.2, ?_, ?_⟩
  · have h1 : ((T.kVorVisSweepLoop d k HTop0 HRest1 cnt0 t0 batches).ret.map
        fun u ↦ 1 + u.added.length + u.removed.length).sum ≤
        batches.length + 10 * (batches.map EventBatch.size).sum := hloop.2.1
    have h2 := hsg.2.1; have h3 := hsg.2.2.1
    change (@avlToListM (Fin n) HTop0).ret.length +
      ((T.kVorVisSweepLoop d k HTop0 HRest1 cnt0 t0 batches).ret.map
        fun u ↦ 1 + u.added.length + u.removed.length).sum ≤ _
    omega
  · have h1 := hrs.1; have h4 := hsg.1; have h5 := hins0.1; have h6 := href0.1; have h7 := htoList.1
    have h2 : (T.computeColVis rs pList).time ≤ 2414 * n +
        (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + 10 := hcc.1
    have h3 : (T.bisectorCandidates rs pList).time ≤
        P.card ^ 2 * (82 * Nat.clog 2 n + 38) + P.card := by
      have := hbc.1; rw [← hP_card] at this; exact this
    have h8 : (T.kVorVisSweepLoop d k HTop0 HRest1 cnt0 t0 batches).time ≤
        (batches.map EventBatch.size).sum * (68 * Nat.clog 2 n + 102) +
          batches.length * (18 * Nat.clog 2 n + 28) := hloop.1
    have hv_le : vInit.length ≤ P.card := hcc.2.1
    have hb_len := hsg.2.1; have hb_sz := hsg.2.2.1
    have hHdef : 3 * H + 3 = 6 * Nat.clog 2 n + 9 := by dsimp only [H]; ring
    rw [hHdef] at h6
    have hmul_sg := Nat.mul_le_mul_left L hclogL
    have hmul_v1 := Nat.mul_le_mul_right (2 * Nat.clog 2 n + 3) hv_le
    have hmul_v2 := Nat.mul_le_mul_right (6 * Nat.clog 2 n + 9) (Nat.add_le_add_right hv_le 1)
    have hmul_b1 := Nat.mul_le_mul_right (68 * Nat.clog 2 n + 102) hb_sz
    have hmul_b2 := Nat.mul_le_mul_right (18 * Nat.clog 2 n + 28) hb_len
    have hmul_L := Nat.mul_le_mul_right (88 * Nat.clog 2 n + 137) hL_bound
    have hmul_m := Nat.mul_le_mul_right (8 * Nat.clog 2 n + 14) hm_le_sq
    have hexpL : L * (2 * Nat.clog 2 n + 5) + 2 * L + L * (68 * Nat.clog 2 n + 102) +
        L * (18 * Nat.clog 2 n + 28) = L * (88 * Nat.clog 2 n + 137) := by ring
    have hexpM : P.card + P.card * (2 * Nat.clog 2 n + 3) + (P.card + 1) * (6 * Nat.clog 2 n + 9) +
        P.card = P.card * (8 * Nat.clog 2 n + 14) + (6 * Nat.clog 2 n + 9) := by ring
    have hexpR : (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + P.card ^ 2 * (82 * Nat.clog 2 n + 38) +
        (4 * T.colVisComplexity P + 7 * P.card ^ 2) * (88 * Nat.clog 2 n + 137) +
        P.card ^ 2 * (8 * Nat.clog 2 n + 14) +
        (46 * Nat.clog 2 n + 60) * T.colVisComplexity P +
        (88 * Nat.clog 2 n + 139) * P.card ^ 2 =
        (436 * Nat.clog 2 n + 642) * T.colVisComplexity P +
        (878 * Nat.clog 2 n + 1230) * P.card ^ 2 := by ring
    change T.buildRayShooter.time +
      ((T.computeColVis rs pList).time +
        ((T.bisectorCandidates rs pList).time +
          ((T.sortAndGroupEvents evs cands).time +
            ((@avlInsertListM n lo0 vInit .nil).time +
              (r0.time + ((@avlToListM (Fin n) HTop0).time +
                ((T.kVorVisSweepLoop d k HTop0 HRest1 cnt0 t0 batches).time + 0))))))) ≤ _
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8, htop0_card_le,
      hmul_sg, hmul_v1, hmul_v2, hmul_b1, hmul_b2, hmul_L, hmul_m, hexpL, hexpM, hexpR,
      Nat.zero_le ((46 * Nat.clog 2 n + 60) * T.colVisComplexity P),
      Nat.zero_le ((88 * Nat.clog 2 n + 139) * P.card ^ 2)]

end Terrain

end Papers.arxiv_2301_05049
