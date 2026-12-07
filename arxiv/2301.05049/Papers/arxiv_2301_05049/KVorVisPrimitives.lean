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

public import Papers.arxiv_2301_05049.TimeSpaceM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differential `KVorVisMap` Representation and Two-Tree `TimeSpaceM` Primitives

This module defines the differential `KVorVisMap` representation (`main.tex:642`) and the
`TimeSpaceM`-accounted two-tree primitives (`eraseDisFromPairS`, `eraseSwapsFromPairS`,
`insertIntoRestS`, `refillTopS`, `swapDownS`) used by `KVorVisAlgo.lean`.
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

theorem KVorVisMap.storageSize_eq (M : KVorVisMap n) :
    M.storageSize =
      M.initTop.length + (M.updates.map fun u ↦ 1 + u.added.length + u.removed.length).sum :=
  rfl

/-- Reconstruct the contiguous open-interval sequence `(a, b, S)` from the initial set and
differential boundary updates by applying `(S \ removed) ∪ added` at each boundary. -/
def reconstructKVorVisAux (qPrev xMax : ℝ) (cur : Finset (Fin n)) :
    List (KVorVisUpdate n) → List (ℝ × ℝ × Finset (Fin n))
  | [] => [(qPrev, xMax, cur)]
  | u :: rest =>
      let next := (cur \ u.removed.toFinset) ∪ u.added.toFinset
      (qPrev, u.q, cur) :: reconstructKVorVisAux u.q xMax next rest

theorem reconstructKVorVisAux_nil (qPrev xMax : ℝ) (cur : Finset (Fin n)) :
    reconstructKVorVisAux qPrev xMax cur [] = [(qPrev, xMax, cur)] := by
  unfold reconstructKVorVisAux; rfl

theorem reconstructKVorVisAux_cons (qPrev xMax : ℝ) (cur : Finset (Fin n))
    (u : KVorVisUpdate n) (rest : List (KVorVisUpdate n)) :
    reconstructKVorVisAux qPrev xMax cur (u :: rest) =
      (qPrev, u.q, cur) ::
        reconstructKVorVisAux u.q xMax
          ((cur \ u.removed.toFinset) ∪ u.added.toFinset) rest := by rfl

/-- Reconstruct the full contiguous open-interval decomposition of `VorVis_k(T, P)` on
`[T.xMin, T.xMax]` from a compact `KVorVisMap`. -/
def Terrain.reconstructKVorVis (T : Terrain n) (M : KVorVisMap n) :
    List (ℝ × ℝ × Finset (Fin n)) :=
  reconstructKVorVisAux T.xMin T.xMax M.initTop.toFinset M.updates

theorem Terrain.reconstructKVorVis_eq (T : Terrain n) (M : KVorVisMap n) :
    T.reconstructKVorVis M =
      reconstructKVorVisAux T.xMin T.xMax M.initTop.toFinset M.updates := by rfl

end KVorVisData

/-! ### Two-Tree Dynamic Top-`k` Maintenance Primitives in `TimeSpaceM` -/

section TwoTreePrimitives

variable {α : Type} {n : ℕ}

/-- Erase a list of disappearing viewpoints from the two-tree partition `(HTop, HRest)`,
recording viewpoints removed from `HTop` and decrementing `cntTop`. -/
def eraseDisFromPairS [LinearOrder α] :
    List α → AVLTree α → AVLTree α → ℕ → List α →
    TimeSpaceM (AVLTree α × AVLTree α × ℕ × List α)
  | [], HTop, HRest, cntTop, rem => pure (HTop, HRest, cntTop, rem)
  | x :: xs, HTop, HRest, cntTop, rem =>
      avlContainsS x HTop >>= fun inTop ↦
        if inTop then
          avlEraseS x HTop >>= fun HTop' ↦
            TimeSpaceM.alloc 1 >>= fun _ ↦
              eraseDisFromPairS xs HTop' HRest (cntTop - 1) (x :: rem)
        else
          avlContainsS x HRest >>= fun inRest ↦
            if inRest then
              avlEraseS x HRest >>= fun HRest' ↦
                eraseDisFromPairS xs HTop HRest' cntTop rem
            else eraseDisFromPairS xs HTop HRest cntTop rem

theorem eraseDisFromPairS_spec [LinearOrder α] (H : ℕ)
    (hH : ∀ t : AVLTree α, AVLTree.Valid t → t.cachedHeight ≤ H) (xs : List α)
    (HTop HRest : AVLTree α) (cntTop : ℕ) (rem : List α)
    (hvT : AVLTree.Valid HTop) (hvR : AVLTree.Valid HRest)
    (hdisj : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest))
    (hcnt : cntTop = (AVLTree.elements HTop).card) :
    let res := eraseDisFromPairS xs HTop HRest cntTop rem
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
    (∀ y, y ∈ rem' ↔ y ∈ rem ∨ (y ∈ AVLTree.elements HTop ∧ y ∈ xs)) ∧
    ∀ cur, HTop.numNodes + HRest.numNodes + rem.length ≤ cur →
      let base := cur - HTop.numNodes - HRest.numNodes - rem.length
      (res.heap cur).1 = base + HTop'.numNodes + HRest'.numNodes + rem'.length ∧
      (res.heap cur).2 ≤
        base + 2 * (HTop.numNodes + HRest.numNodes) + rem.length + xs.length := by
  induction xs generalizing HTop HRest cntTop rem with
  | nil =>
    simp only [eraseDisFromPairS, TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure,
      hvT, hvR, hdisj, hcnt, List.length_nil, List.toFinset_nil, Finset.sdiff_empty,
      List.not_mem_nil, and_false, or_false, implies_true, zero_mul, add_zero, le_rfl, true_and]
    intro cur hcur; exact ⟨by omega, by omega⟩
  | cons x rest ih =>
    have hcT := avlContainsS_spec x hvT
    have hhT := hH HTop hvT
    have hhR := hH HRest hvR
    unfold eraseDisFromPairS
    simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind, List.length_cons, List.toFinset_cons,
      List.mem_cons]
    split_ifs with hT
    · have hxT : x ∈ AVLTree.elements HTop := hcT.2.1.mp hT
      have hx_not_R : x ∉ AVLTree.elements HRest := Finset.disjoint_left.mp hdisj hxT
      have her := avlEraseS_spec x hvT
      set HTop1 := (avlEraseS x HTop).ret
      have hT1_el : AVLTree.elements HTop1 = (AVLTree.elements HTop).erase x := her.2.2.1
      have hdisj1 : Disjoint (AVLTree.elements HTop1) (AVLTree.elements HRest) := by
        rw [hT1_el]; exact Finset.disjoint_of_subset_left (Finset.erase_subset ..) hdisj
      have hcnt1 : cntTop - 1 = (AVLTree.elements HTop1).card := by
        rw [hT1_el, Finset.card_erase_of_mem hxT, hcnt]
      have hrec := ih HTop1 HRest (cntTop - 1) (x :: rem) her.2.1 hvR hdisj1 hcnt1
      dsimp only at hrec ⊢
      simp only [TimeSpaceM.time_bind, TimeSpaceM.time_alloc, TimeSpaceM.ret_bind]
      refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
        Nat.le_trans hrec.2.2.2.2.2.1 (by simp only [List.length_cons]; omega), ?_, ?_, ?_, ?_⟩
      · have h1 := hcT.1; have h2 := her.1; have h3 := hrec.1
        nlinarith only [h1, h2, h3, hhT]
      · rw [hrec.2.2.2.2.2.2.1, hT1_el]; ext y; simp; tauto
      · rw [hrec.2.2.2.2.2.2.2.1]; ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun hyx ↦ hx_not_R (hyx ▸ h1)) h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inr h)⟩⟩
      · intro y; rw [hrec.2.2.2.2.2.2.2.2.1 y, List.mem_cons, hT1_el, Finset.mem_erase]
        by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
      · intro cur hcur
        have hc_h := hcT.2.2 cur
        have he_h := her.2.2.2.2 cur (by omega)
        have hT1_le : HTop1.numNodes ≤ HTop.numNodes := her.2.2.2.1
        have hrec_h := hrec.2.2.2.2.2.2.2.2.2 ((cur - HTop.numNodes + HTop1.numNodes) + 1)
          (by simp only [List.length_cons]; omega)
        simp only [TimeSpaceM.heap_bind, hc_h, hT, ↓reduceIte, TimeSpaceM.heap_alloc]
        rw [he_h.1]
        dsimp only [HTop1] at hrec_h he_h hT1_le ⊢
        simp only [List.length_cons] at hrec_h ⊢
        exact ⟨by omega, by omega⟩
    · have hx_not_T : x ∉ AVLTree.elements HTop := fun h ↦ hT (hcT.2.1.mpr h)
      have hcR := avlContainsS_spec x hvR
      simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
      split_ifs with hR
      · have hxR : x ∈ AVLTree.elements HRest := hcR.2.1.mp hR
        have her := avlEraseS_spec x hvR
        set HRest1 := (avlEraseS x HRest).ret
        have hR1_el : AVLTree.elements HRest1 = (AVLTree.elements HRest).erase x := her.2.2.1
        have hdisj1 : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest1) := by
          rw [hR1_el]; exact Finset.disjoint_of_subset_right (Finset.erase_subset ..) hdisj
        have hrec := ih HTop HRest1 cntTop rem hvT her.2.1 hdisj1 hcnt
        dsimp only at hrec ⊢
        simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          Nat.le_trans hrec.2.2.2.2.2.1 (by omega), ?_, ?_, ?_, ?_⟩
        · have h1 := hcT.1; have h2 := hcR.1; have h3 := her.1; have h4 := hrec.1
          nlinarith only [h1, h2, h3, h4, hhT, hhR]
        · rw [hrec.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]; by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
        · rw [hrec.2.2.2.2.2.2.2.1, hR1_el]; ext y; simp; tauto
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.1 y]
          by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
        · intro cur hcur
          have hc_h := hcT.2.2 cur
          have hcR_h := hcR.2.2 cur
          have he_h := her.2.2.2.2 cur (by omega)
          have hR1_le : HRest1.numNodes ≤ HRest.numNodes := her.2.2.2.1
          have hrec_h := hrec.2.2.2.2.2.2.2.2.2 (cur - HRest.numNodes + HRest1.numNodes)
            (by omega)
          simp only [TimeSpaceM.heap_bind, hc_h, hcR_h, hT, hR, Bool.false_eq_true, ↓reduceIte]
          rw [he_h.1]
          dsimp only [HRest1] at hrec_h he_h hR1_le ⊢
          exact ⟨by omega, by omega⟩
      · have hx_not_R : x ∉ AVLTree.elements HRest := fun h ↦ hR (hcR.2.1.mpr h)
        have hrec := ih HTop HRest cntTop rem hvT hvR hdisj hcnt
        dsimp only at hrec ⊢
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          by have := hrec.2.2.2.2.2.1; omega, ?_, ?_, ?_, ?_⟩
        · have h1 := hcT.1; have h2 := hcR.1; have h3 := hrec.1
          nlinarith only [h1, h2, h3, hhT, hhR]
        · rw [hrec.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun hyx ↦ hx_not_T (hyx ▸ h1)) h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inr h)⟩⟩
        · rw [hrec.2.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun hyx ↦ hx_not_R (hyx ▸ h1)) h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Or.inr h)⟩⟩
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.1 y]
          by_cases hyx : y = x
          · subst hyx; simp [hx_not_T]
          · simp only [hyx, false_or]
        · intro cur hcur
          have hc_h := hcT.2.2 cur
          have hcR_h := hcR.2.2 cur
          have hrec_h := hrec.2.2.2.2.2.2.2.2.2 cur hcur
          simp only [TimeSpaceM.heap_bind, hc_h, hcR_h, hT, hR, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, by omega⟩

/-- Flatten bisector swap pairs into a list of endpoint viewpoints of length `2 * swaps.length`. -/
def flattenSwapEndpoints : List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | (i, j) :: rest => i :: j :: flattenSwapEndpoints rest

theorem flattenSwapEndpoints_length (swaps : List (Fin n × Fin n)) :
    (flattenSwapEndpoints swaps).length = 2 * swaps.length := by
  induction swaps with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨i, j⟩; simp [flattenSwapEndpoints, ih]; omega

theorem mem_flattenSwapEndpoints (swaps : List (Fin n × Fin n)) (x : Fin n) :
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
def eraseSwapsFromPairS [LinearOrder α] :
    List α → AVLTree α → AVLTree α → ℕ → List α → List α →
    TimeSpaceM (AVLTree α × AVLTree α × ℕ × List α × List α)
  | [], HTop, HRest, cntTop, rem, reins => pure (HTop, HRest, cntTop, rem, reins)
  | x :: xs, HTop, HRest, cntTop, rem, reins =>
      avlContainsS x HTop >>= fun inTop ↦
        if inTop then
          avlEraseS x HTop >>= fun HTop' ↦
            TimeSpaceM.alloc 2 >>= fun _ ↦
              eraseSwapsFromPairS xs HTop' HRest (cntTop - 1) (x :: rem) (x :: reins)
        else
          avlContainsS x HRest >>= fun inRest ↦
            if inRest then
              avlEraseS x HRest >>= fun HRest' ↦
                TimeSpaceM.alloc 1 >>= fun _ ↦
                  eraseSwapsFromPairS xs HTop HRest' cntTop rem (x :: reins)
            else eraseSwapsFromPairS xs HTop HRest cntTop rem reins

theorem eraseSwapsFromPairS_spec [LinearOrder α] (H : ℕ)
    (hH : ∀ t : AVLTree α, AVLTree.Valid t → t.cachedHeight ≤ H) (xs : List α)
    (HTop HRest : AVLTree α) (cntTop : ℕ) (rem reins : List α)
    (hvT : AVLTree.Valid HTop) (hvR : AVLTree.Valid HRest)
    (hdisj : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest))
    (hcnt : cntTop = (AVLTree.elements HTop).card) :
    let res := eraseSwapsFromPairS xs HTop HRest cntTop rem reins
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
      y ∈ reins ∨ ((y ∈ AVLTree.elements HTop ∨ y ∈ AVLTree.elements HRest) ∧ y ∈ xs)) ∧
    ∀ cur, HTop.numNodes + HRest.numNodes + rem.length + reins.length ≤ cur →
      let base := cur - HTop.numNodes - HRest.numNodes - rem.length - reins.length
      (res.heap cur).1 = base + HTop'.numNodes + HRest'.numNodes + rem'.length + reins'.length ∧
      (res.heap cur).2 ≤ base + 2 * (HTop.numNodes + HRest.numNodes) +
        rem.length + reins.length + 2 * xs.length := by
  induction xs generalizing HTop HRest cntTop rem reins with
  | nil =>
    simp only [eraseSwapsFromPairS, TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure,
      hvT, hvR, hdisj, hcnt, List.length_nil, List.toFinset_nil, Finset.sdiff_empty,
      List.not_mem_nil, and_false, or_false, implies_true, zero_mul, mul_zero,
      add_zero, le_rfl, true_and]
    intro cur hcur; exact ⟨by omega, by omega⟩
  | cons x rest ih =>
    have hcT := avlContainsS_spec x hvT
    have hhT := hH HTop hvT
    have hhR := hH HRest hvR
    unfold eraseSwapsFromPairS
    simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind, List.length_cons, List.toFinset_cons,
      List.mem_cons]
    split_ifs with hT
    · have hxT : x ∈ AVLTree.elements HTop := hcT.2.1.mp hT
      have hx_not_R : x ∉ AVLTree.elements HRest := Finset.disjoint_left.mp hdisj hxT
      have her := avlEraseS_spec x hvT
      set HTop1 := (avlEraseS x HTop).ret
      have hT1_el : AVLTree.elements HTop1 = (AVLTree.elements HTop).erase x := her.2.2.1
      have hdisj1 : Disjoint (AVLTree.elements HTop1) (AVLTree.elements HRest) := by
        rw [hT1_el]; exact Finset.disjoint_of_subset_left (Finset.erase_subset ..) hdisj
      have hcnt1 : cntTop - 1 = (AVLTree.elements HTop1).card := by
        rw [hT1_el, Finset.card_erase_of_mem hxT, hcnt]
      have hrec := ih HTop1 HRest (cntTop - 1) (x :: rem) (x :: reins) her.2.1 hvR hdisj1 hcnt1
      dsimp only at hrec ⊢
      simp only [TimeSpaceM.time_bind, TimeSpaceM.time_alloc, TimeSpaceM.ret_bind]
      refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
        Nat.le_trans hrec.2.2.2.2.2.1 (by simp only [List.length_cons]; omega),
        Nat.le_trans hrec.2.2.2.2.2.2.1 (by simp only [List.length_cons]; omega),
        ?_, ?_, ?_, ?_, ?_⟩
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
      · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.2.1 y, List.mem_cons, hT1_el, Finset.mem_erase]
        by_cases hyx : y = x
        · subst hyx; simp [hxT]
        · simp only [hyx, false_or, ne_eq, not_false_eq_true, true_and]
      · intro cur hcur
        have hc_h := hcT.2.2 cur
        have he_h := her.2.2.2.2 cur (by omega)
        have hT1_le : HTop1.numNodes ≤ HTop.numNodes := her.2.2.2.1
        have hrec_h := hrec.2.2.2.2.2.2.2.2.2.2.2 ((cur - HTop.numNodes + HTop1.numNodes) + 2)
          (by simp only [List.length_cons]; omega)
        simp only [TimeSpaceM.heap_bind, hc_h, hT, ↓reduceIte, TimeSpaceM.heap_alloc]
        rw [he_h.1]
        dsimp only [HTop1] at hrec_h he_h hT1_le ⊢
        simp only [List.length_cons] at hrec_h ⊢
        exact ⟨by omega, by omega⟩
    · have hx_not_T : x ∉ AVLTree.elements HTop := fun h ↦ hT (hcT.2.1.mpr h)
      have hcR := avlContainsS_spec x hvR
      simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
      split_ifs with hR
      · have hxR : x ∈ AVLTree.elements HRest := hcR.2.1.mp hR
        have her := avlEraseS_spec x hvR
        set HRest1 := (avlEraseS x HRest).ret
        have hR1_el : AVLTree.elements HRest1 = (AVLTree.elements HRest).erase x := her.2.2.1
        have hdisj1 : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest1) := by
          rw [hR1_el]; exact Finset.disjoint_of_subset_right (Finset.erase_subset ..) hdisj
        have hrec := ih HTop HRest1 cntTop rem (x :: reins) hvT her.2.1 hdisj1 hcnt
        dsimp only at hrec ⊢
        simp only [TimeSpaceM.time_bind, TimeSpaceM.time_alloc, TimeSpaceM.ret_bind]
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          Nat.le_trans hrec.2.2.2.2.2.1 (by omega),
          Nat.le_trans hrec.2.2.2.2.2.2.1 (by simp only [List.length_cons]; omega),
          ?_, ?_, ?_, ?_, ?_⟩
        · have h1 := hcT.1; have h2 := hcR.1; have h3 := her.1; have h4 := hrec.1
          nlinarith only [h1, h2, h3, h4, hhT, hhR]
        · rw [hrec.2.2.2.2.2.2.2.1]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
            List.mem_toFinset]; by_cases hyx : y = x <;> [subst hyx; skip] <;> tauto
        · rw [hrec.2.2.2.2.2.2.2.2.1, hR1_el]; ext y; simp; tauto
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.1 y]
          by_cases hyx : y = x
          · subst hyx; simp [hx_not_T]
          · simp only [hyx, false_or]
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.2.1 y, List.mem_cons, hR1_el, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx; simp [hxR]
          · simp only [hyx, false_or, ne_eq, not_false_eq_true, true_and]
        · intro cur hcur
          have hc_h := hcT.2.2 cur
          have hcR_h := hcR.2.2 cur
          have he_h := her.2.2.2.2 cur (by omega)
          have hR1_le : HRest1.numNodes ≤ HRest.numNodes := her.2.2.2.1
          have hrec_h := hrec.2.2.2.2.2.2.2.2.2.2.2 ((cur - HRest.numNodes + HRest1.numNodes) + 1)
            (by simp only [List.length_cons]; omega)
          simp only [TimeSpaceM.heap_bind, hc_h, hcR_h, hT, hR, Bool.false_eq_true, ↓reduceIte,
            TimeSpaceM.heap_alloc]
          rw [he_h.1]
          dsimp only [HRest1] at hrec_h he_h hR1_le ⊢
          simp only [List.length_cons] at hrec_h ⊢
          exact ⟨by omega, by omega⟩
      · have hx_not_R : x ∉ AVLTree.elements HRest := fun h ↦ hR (hcR.2.1.mpr h)
        have hrec := ih HTop HRest cntTop rem reins hvT hvR hdisj hcnt
        dsimp only at hrec ⊢
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          by have := hrec.2.2.2.2.2.1; omega, by have := hrec.2.2.2.2.2.2.1; omega,
          ?_, ?_, ?_, ?_, ?_⟩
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
        · intro y; rw [hrec.2.2.2.2.2.2.2.2.2.2.1 y]
          by_cases hyx : y = x
          · subst hyx; simp [hx_not_T, hx_not_R]
          · simp only [hyx, false_or]
        · intro cur hcur
          have hc_h := hcT.2.2 cur
          have hcR_h := hcR.2.2 cur
          have hrec_h := hrec.2.2.2.2.2.2.2.2.2.2.2 cur hcur
          simp only [TimeSpaceM.heap_bind, hc_h, hcR_h, hT, hR, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, by omega⟩

/-- Insert a list of viewpoints into `HRest` (skipping any element already present in `HTop`). -/
def insertIntoRestS [LinearOrder α] :
    List α → AVLTree α → AVLTree α → TimeSpaceM (AVLTree α)
  | [], _, HRest => pure HRest
  | x :: xs, HTop, HRest =>
      avlContainsS x HTop >>= fun inTop ↦
        if inTop then insertIntoRestS xs HTop HRest
        else avlInsertS x HRest >>= fun HRest' ↦ insertIntoRestS xs HTop HRest'

theorem insertIntoRestS_spec [LinearOrder α] (H : ℕ)
    (hH : ∀ t : AVLTree α, AVLTree.Valid t → t.cachedHeight ≤ H) (xs : List α)
    (HTop HRest : AVLTree α)
    (hvT : AVLTree.Valid HTop) (hvR : AVLTree.Valid HRest)
    (hdisj : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest)) :
    let res := insertIntoRestS xs HTop HRest
    res.time ≤ xs.length * (2 * H + 2) ∧
    AVLTree.Valid res.ret ∧
    Disjoint (AVLTree.elements HTop) (AVLTree.elements res.ret) ∧
    AVLTree.elements res.ret = AVLTree.elements HRest ∪ (xs.toFinset \ AVLTree.elements HTop) ∧
    ∀ cur, HTop.numNodes + HRest.numNodes ≤ cur →
      let base := cur - HTop.numNodes - HRest.numNodes
      (res.heap cur).1 = base + HTop.numNodes + res.ret.numNodes ∧
      (res.heap cur).2 ≤ base + HTop.numNodes + 2 * (HRest.numNodes + xs.length) := by
  induction xs generalizing HRest with
  | nil =>
    simp only [insertIntoRestS, TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure,
      hvR, hdisj, List.length_nil, List.toFinset_nil, Finset.empty_sdiff, Finset.union_empty,
      zero_mul, add_zero, le_rfl, true_and]
    intro cur hcur; exact ⟨by omega, by omega⟩
  | cons x rest ih =>
    have hcT := avlContainsS_spec x hvT
    have hhT := hH HTop hvT
    have hhR := hH HRest hvR
    unfold insertIntoRestS
    simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind, List.length_cons, List.toFinset_cons]
    split_ifs with hT
    · have hxT : x ∈ AVLTree.elements HTop := hcT.2.1.mp hT
      have hrec := ih HRest hvR hdisj
      dsimp only at hrec ⊢
      refine ⟨?_, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
      · have h1 := hcT.1; have h2 := hrec.1; nlinarith only [h1, h2, hhT]
      · rw [hrec.2.2.2.1]
        ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨Or.inr h1, h2⟩,
          fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦
            Or.inr ⟨h1.elim (fun hyx ↦ absurd (hyx ▸ hxT) h2) id, h2⟩⟩
      · intro cur hcur
        have hc_h := hcT.2.2 cur
        have hrec_h := hrec.2.2.2.2 cur hcur
        simp only [TimeSpaceM.heap_bind, hc_h, hT, ↓reduceIte]
        exact ⟨by omega, by omega⟩
    · have hx_not_T : x ∉ AVLTree.elements HTop := fun h ↦ hT (hcT.2.1.mpr h)
      have hins := avlInsertS_spec x hvR
      set HRest1 := (avlInsertS x HRest).ret
      have hR1_el : AVLTree.elements HRest1 = insert x (AVLTree.elements HRest) := hins.2.2.1
      have hdisj1 : Disjoint (AVLTree.elements HTop) (AVLTree.elements HRest1) := by
        rw [hR1_el, Finset.disjoint_insert_right]; exact ⟨hx_not_T, hdisj⟩
      have hrec := ih HRest1 hins.2.1 hdisj1
      dsimp only at hrec ⊢
      simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
      refine ⟨?_, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
      · have h1 := hcT.1; have h2 := hins.1; have h3 := hrec.1
        nlinarith only [h1, h2, h3, hhT, hhR]
      · rw [hrec.2.2.2.1, hR1_el]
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
      · intro cur hcur
        have hc_h := hcT.2.2 cur
        have hi_h := hins.2.2.2.2 cur (by omega)
        have hR1_le : HRest1.numNodes ≤ HRest.numNodes + 1 := hins.2.2.2.1
        have hrec_h := hrec.2.2.2.2 (cur - HRest.numNodes + HRest1.numNodes) (by omega)
        simp only [TimeSpaceM.heap_bind, hc_h, hT, Bool.false_eq_true, ↓reduceIte]
        rw [hi_h.1]
        dsimp only [HRest1] at hrec_h hi_h hR1_le ⊢
        exact ⟨by omega, by omega⟩

/-- Elements of `HRest` that are currently strictly smaller than at least one element of `HTop`. -/
def badRest [LinearOrder α] (HTop HRest : AVLTree α) : Finset α :=
  (AVLTree.elements HRest).filter fun r ↦ ∃ a ∈ AVLTree.elements HTop, r < a

theorem mem_badRest [LinearOrder α] {HTop HRest : AVLTree α} {z : α} :
    z ∈ badRest HTop HRest ↔
      z ∈ AVLTree.elements HRest ∧ ∃ a ∈ AVLTree.elements HTop, z < a :=
  Finset.mem_filter

/-- Refill loop (Loop 4a): while `cntTop < k` and `HRest` is non-empty, pop `min(HRest)` and move
it into `HTop`, recording it in `added`. -/
def refillTopS [LinearOrder α] (k : ℕ) :
    ℕ → AVLTree α → AVLTree α → ℕ → List α →
    TimeSpaceM (AVLTree α × AVLTree α × ℕ × List α)
  | 0, HTop, HRest, cntTop, added => pure (HTop, HRest, cntTop, added)
  | fuel + 1, HTop, HRest, cntTop, added =>
      if cntTop < k then
        avlMinS HRest >>= fun
          | none => pure (HTop, HRest, cntTop, added)
          | some r =>
              avlEraseS r HRest >>= fun HRest' ↦
                avlInsertS r HTop >>= fun HTop' ↦
                  TimeSpaceM.alloc 1 >>= fun _ ↦
                    refillTopS k fuel HTop' HRest' (cntTop + 1) (r :: added)
      else pure (HTop, HRest, cntTop, added)

theorem refillTopS_spec [LinearOrder α] (H : ℕ)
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
      let res := refillTopS k fuel HTop HRest cntTop added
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
      (badRest HTop' HRest').card ≤ (badRest HTop HRest).card ∧
      ∀ cur, HTop.numNodes + HRest.numNodes + added.length ≤ cur →
        let base := cur - HTop.numNodes - HRest.numNodes - added.length
        (res.heap cur).1 = base + HTop'.numNodes + HRest'.numNodes + added'.length ∧
        (res.heap cur).2 ≤
          base + 2 * (HTop.numNodes + HRest.numNodes) + added.length + fuel + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro HTop HRest cntTop added hvT hvR hdisj hcnt hle hfuel hadd_sub hadd_lt
    have hzero : k - cntTop = 0 ∨ (AVLTree.elements HRest).card = 0 := by
      have : min (k - cntTop) (AVLTree.elements HRest).card = 0 := Nat.le_zero.mp hfuel
      rcases min_cases (k - cntTop) (AVLTree.elements HRest).card with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        omega
    simp only [refillTopS, TimeSpaceM.time_pure, TimeSpaceM.ret_pure]
    refine ⟨Nat.zero_le _, hvT, hvR, hdisj, hcnt, ?_, trivial,
      (Finset.union_eq_left.mpr hadd_sub).symm, Finset.Subset.refl _, hadd_sub, hadd_lt,
      by omega, le_rfl, fun cur hcur ↦ ?_⟩
    · rcases hzero with h1 | h2 <;> omega
    · simp only [TimeSpaceM.heap_pure]; omega
  | succ fuel ih =>
    intro HTop HRest cntTop added hvT hvR hdisj hcnt hle hfuel hadd_sub hadd_lt
    unfold refillTopS
    split_ifs with hlt
    · have hmin := avlMinS_spec hvR
      have hhT := hH HTop hvT
      have hhR := hH HRest hvR
      simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
      cases hm : (avlMinS HRest).ret with
      | none =>
        rw [hm] at hmin
        have hR_emp : AVLTree.elements HRest = ∅ := hmin.2.2.1
        have hR_card : (AVLTree.elements HRest).card = 0 := by simp [hR_emp]
        simp only [TimeSpaceM.time_pure, TimeSpaceM.ret_pure]
        refine ⟨?_, hvT, hvR, hdisj, hcnt, by omega, trivial,
          (Finset.union_eq_left.mpr hadd_sub).symm, Finset.Subset.refl _, hadd_sub,
          fun x hx z hz ↦ by rw [hR_emp] at hz; exact absurd hz (Finset.notMem_empty z),
          by omega, le_rfl, fun cur hcur ↦ ?_⟩
        · have h1 := hmin.1; nlinarith only [h1, hhR]
        · have hm_h := hmin.2.2.2 cur
          simp only [TimeSpaceM.heap_bind, hm_h]
          rw [hm]
          simp only [TimeSpaceM.heap_pure]
          omega
      | some r =>
        rw [hm] at hmin
        have hrR : r ∈ AVLTree.elements HRest := hmin.2.2.1.1
        have hr_not_T : r ∉ AVLTree.elements HTop := Finset.disjoint_right.mp hdisj hrR
        have her := avlEraseS_spec r hvR
        set HRest1 := (avlEraseS r HRest).ret
        have hR1_el : AVLTree.elements HRest1 = (AVLTree.elements HRest).erase r := her.2.2.1
        have hins := avlInsertS_spec r hvT
        set HTop1 := (avlInsertS r HTop).ret
        have hT1_el : AVLTree.elements HTop1 = insert r (AVLTree.elements HTop) := hins.2.2.1
        have hdisj1 : Disjoint (AVLTree.elements HTop1) (AVLTree.elements HRest1) := by
          rw [hT1_el, hR1_el, Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase r _,
            Finset.disjoint_of_subset_right (Finset.erase_subset ..) hdisj⟩
        have hcnt1 : cntTop + 1 = (AVLTree.elements HTop1).card := by
          rw [hT1_el, Finset.card_insert_of_notMem hr_not_T, hcnt]
        have hcardR1 : (AVLTree.elements HRest1).card + 1 = (AVLTree.elements HRest).card := by
          rw [hR1_el]; exact Finset.card_erase_add_one hrR
        have hsum_nodes : HTop1.numNodes + HRest1.numNodes = HTop.numNodes + HRest.numNodes := by
          rw [← AVLTree.card_elements hins.2.1.ordered, ← AVLTree.card_elements her.2.1.ordered,
            ← AVLTree.card_elements hvT.ordered, ← AVLTree.card_elements hvR.ordered]
          have hcardT1 : (AVLTree.elements HTop1).card = (AVLTree.elements HTop).card + 1 := by
            rw [hT1_el, Finset.card_insert_of_notMem hr_not_T]
          dsimp only [HTop1, HRest1] at hcardT1 hcardR1 ⊢
          omega
        have hfuel1 : min (k - (cntTop + 1)) (AVLTree.elements HRest1).card ≤ fuel := by omega
        have hadd_sub1 : (r :: added).toFinset ⊆ AVLTree.elements HTop1 := by
          rw [List.toFinset_cons, hT1_el]
          exact Finset.insert_subset_insert r hadd_sub
        have hadd_lt1 : ∀ x ∈ r :: added, ∀ z ∈ AVLTree.elements HRest1, x < z := by
          intro x hx z hz
          rw [hR1_el, Finset.mem_erase] at hz
          rcases List.mem_cons.mp hx with rfl | hx_old
          · exact lt_of_le_of_ne (hmin.2.2.1.2 z hz.2) (Ne.symm hz.1)
          · exact hadd_lt x hx_old z hz.2
        have hbad_sub : badRest HTop1 HRest1 ⊆ badRest HTop HRest := by
          intro z hz
          simp only [badRest, Finset.mem_filter, hR1_el, hT1_el, Finset.mem_erase,
            Finset.mem_insert] at hz ⊢
          refine ⟨hz.1.2, ?_⟩
          obtain ⟨a, rfl | haT, hza⟩ := hz.2
          · exact absurd hza (not_lt_of_ge (hmin.2.2.1.2 z hz.1.2))
          · exact ⟨a, haT, hza⟩
        have hrec := ih HTop1 HRest1 (cntTop + 1) (r :: added) hins.2.1 her.2.1 hdisj1
          hcnt1 (by omega) hfuel1 hadd_sub1 hadd_lt1
        dsimp only at hrec ⊢
        simp only [TimeSpaceM.time_bind, TimeSpaceM.time_alloc, TimeSpaceM.ret_bind]
        refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_, ?_, ?_, ?_,
          hrec.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
        · have h1 := hmin.1; have h2 := her.1; have h3 := hins.1; have h4 := hrec.1
          nlinarith only [h1, h2, h3, h4, hhT, hhR]
        · rw [hrec.2.2.2.2.2.1]; omega
        · rw [hrec.2.2.2.2.2.2.1, hT1_el, hR1_el]; ext y
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hyr : y = r <;> [subst hyr; skip] <;> tauto
        · rw [hrec.2.2.2.2.2.2.2.1, hT1_el]
          have hr_in : r ∈ (refillTopS k fuel HTop1 HRest1 (cntTop +
            1) (r :: added)).ret.2.2.2.toFinset :=
            hrec.2.2.2.2.2.2.2.2.1 (by simp)
          ext y; simp only [Finset.mem_union, Finset.mem_insert]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun hyr ↦ by rw [hyr]; exact Or.inr hr_in)
            Or.inl) Or.inr, fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr⟩
        · exact Finset.Subset.trans (by simp) hrec.2.2.2.2.2.2.2.2.1
        · have hlen := hrec.2.2.2.2.2.2.2.2.2.2.2.1; simp only [List.length_cons] at hlen
          change (refillTopS k fuel HTop1 HRest1 (cntTop + 1) (r :: added)).ret.2.2.2.length ≤ _
          omega
        · exact le_trans hrec.2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.card_le_card hbad_sub)
        · intro cur hcur
          have hm_h := hmin.2.2.2 cur
          have he_h := her.2.2.2.2 cur (by omega)
          have hR1_le : HRest1.numNodes ≤ HRest.numNodes := her.2.2.2.1
          have hi_h := hins.2.2.2.2 (cur - HRest.numNodes + HRest1.numNodes) (by omega)
          have hrec_h := hrec.2.2.2.2.2.2.2.2.2.2.2.2.2
            ((cur - HRest.numNodes + HRest1.numNodes - HTop.numNodes + HTop1.numNodes) + 1)
            (by simp only [List.length_cons]; omega)
          simp only [TimeSpaceM.heap_bind, hm_h]
          rw [hm]
          simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_alloc]
          rw [he_h.1, hi_h.1]
          dsimp only [HTop1, HRest1] at hrec_h he_h hi_h hR1_le hsum_nodes ⊢
          simp only [List.length_cons] at hrec_h ⊢
          have hT1_le : HTop1.numNodes ≤ HTop.numNodes + 1 := hins.2.2.2.1
          exact ⟨by omega, by omega⟩
    · simp only [TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure]
      refine ⟨Nat.zero_le _, hvT, hvR, hdisj, hcnt, by omega, trivial,
        (Finset.union_eq_left.mpr hadd_sub).symm, Finset.Subset.refl _, hadd_sub, hadd_lt,
        by omega, le_rfl, fun cur hcur ↦ ⟨by omega, by omega⟩⟩

/-- Swap-down loop (Loop 4b): while `min(HRest) < max(HTop)`, swap `min(HRest)` into `HTop` and
`max(HTop)` into `HRest`, recording the moved elements in `(added, rem4)`. -/
def swapDownS [LinearOrder α] :
    ℕ → AVLTree α → AVLTree α → List α → List α →
    TimeSpaceM (AVLTree α × AVLTree α × List α × List α)
  | 0, HTop, HRest, added, rem => pure (HTop, HRest, added, rem)
  | fuel + 1, HTop, HRest, added, rem =>
      avlMaxS HTop >>= fun
        | none => pure (HTop, HRest, added, rem)
        | some y =>
            avlMinS HRest >>= fun
              | none => pure (HTop, HRest, added, rem)
              | some r =>
                  if r < y then
                    avlEraseS y HTop >>= fun HTop1 ↦
                      avlEraseS r HRest >>= fun HRest1 ↦
                        avlInsertS r HTop1 >>= fun HTop2 ↦
                          avlInsertS y HRest1 >>= fun HRest2 ↦
                            TimeSpaceM.alloc 2 >>= fun _ ↦
                              swapDownS fuel HTop2 HRest2 (r :: added) (y :: rem)
                  else pure (HTop, HRest, added, rem)

private theorem swapDownStep_heap_arith
    {cur fuel nT nR nT1 nR1 nT2 nR2 aLen bLen p1 p2 p3 p4 rPeak : ℕ}
    (hcur : nT + nR + aLen + bLen ≤ cur)
    (hT1 : nT1 + 1 = nT) (hR1 : nR1 + 1 = nR) (hT2 : nT2 = nT) (hR2 : nR2 = nR)
    (hp1 : p1 = cur + nT1)
    (hp2 : p2 = cur - nT + nT1 + nR1)
    (hp3 : p3 = cur - nT + nT1 - nR + nR1 + nT2)
    (hp4 : p4 = cur - nT + nT1 - nR + nR1 - nT1 + nT2 + nR2)
    (hrp : rPeak ≤ cur + 2 - nT2 - nR2 - (aLen + 1) - (bLen + 1) +
      2 * (nT2 + nR2) + (aLen + 1) + (bLen + 1) + 2 * fuel) :
    max cur (max cur (max p1 (max p2 (max p3 (max p4 (max (cur + 2) rPeak)))))) ≤
      cur - nT - nR - aLen - bLen + 2 * (nT + nR) + aLen + bLen + 2 * (fuel + 1) := by
  have hc1 : nT ≤ cur := by omega
  have hc2 : nR ≤ cur - nT + nT1 := by omega
  have hc3 : nT1 ≤ cur - nT + nT1 - nR + nR1 := by omega
  have hc4 : nT2 + nR2 + (aLen + 1) + (bLen + 1) ≤ cur + 2 := by omega
  refine max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega)
    (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))))))

private theorem swapDownStep_live_arith
    {cur nT nR nT2 nR2 aLen bLen r1 r2 r3 r4 : ℕ}
    (hcur : nT + nR + aLen + bLen ≤ cur) (hT2 : nT2 = nT) (hR2 : nR2 = nR) :
    cur + 2 - nT2 - nR2 - (aLen + 1) - (bLen + 1) + r1 + r2 + r3 + r4 =
      cur - nT - nR - aLen - bLen + r1 + r2 + r3 + r4 := by
  omega

private theorem swapDownStep_heap [LinearOrder α] (fuel : ℕ)
    (HTop HRest : AVLTree α) (added rem : List α) (y r : α)
    (hmy : (avlMaxS HTop).ret = some y) (hmr : (avlMinS HRest).ret = some r)
    (hlt : r < y)
    (hmx_all : ∀ c, (avlMaxS HTop).heap c = (c, c))
    (hmn_all : ∀ c, (avlMinS HRest).heap c = (c, c))
    (hvT : AVLTree.Valid HTop) (hvR : AVLTree.Valid HRest)
    (hyT : y ∈ AVLTree.elements HTop) (hrR : r ∈ AVLTree.elements HRest)
    (hr_not_T : r ∉ AVLTree.elements HTop) (hy_not_R : y ∉ AVLTree.elements HRest)
    (herT_h : ∀ c, HTop.numNodes ≤ c →
      ((avlEraseS y HTop).heap c).1 = c - HTop.numNodes + (avlEraseS y HTop).ret.numNodes ∧
      ((avlEraseS y HTop).heap c).2 = c + (avlEraseS y HTop).ret.numNodes)
    (herR_h : ∀ c, HRest.numNodes ≤ c →
      ((avlEraseS r HRest).heap c).1 = c - HRest.numNodes + (avlEraseS r HRest).ret.numNodes ∧
      ((avlEraseS r HRest).heap c).2 = c + (avlEraseS r HRest).ret.numNodes)
    (hinsT_h : ∀ c, (avlEraseS y HTop).ret.numNodes ≤ c →
      ((avlInsertS r (avlEraseS y HTop).ret).heap c).1 =
        c - (avlEraseS y HTop).ret.numNodes +
          (avlInsertS r (avlEraseS y HTop).ret).ret.numNodes ∧
      ((avlInsertS r (avlEraseS y HTop).ret).heap c).2 =
        c + (avlInsertS r (avlEraseS y HTop).ret).ret.numNodes)
    (hinsR_h : ∀ c, (avlEraseS r HRest).ret.numNodes ≤ c →
      ((avlInsertS y (avlEraseS r HRest).ret).heap c).1 =
        c - (avlEraseS r HRest).ret.numNodes +
          (avlInsertS y (avlEraseS r HRest).ret).ret.numNodes ∧
      ((avlInsertS y (avlEraseS r HRest).ret).heap c).2 =
        c + (avlInsertS y (avlEraseS r HRest).ret).ret.numNodes)
    (hrec_all : ∀ c,
      (avlInsertS r (avlEraseS y HTop).ret).ret.numNodes +
        (avlInsertS y (avlEraseS r HRest).ret).ret.numNodes + (r :: added).length +
          (y :: rem).length ≤ c →
      let rc := swapDownS fuel (avlInsertS r (avlEraseS y HTop).ret).ret
        (avlInsertS y (avlEraseS r HRest).ret).ret (r :: added) (y :: rem)
      (rc.heap c).1 =
        c - (avlInsertS r (avlEraseS y HTop).ret).ret.numNodes -
          (avlInsertS y (avlEraseS r HRest).ret).ret.numNodes - (r :: added).length -
            (y :: rem).length + rc.ret.1.numNodes + rc.ret.2.1.numNodes +
              rc.ret.2.2.1.length + rc.ret.2.2.2.length ∧
      (rc.heap c).2 ≤
        c - (avlInsertS r (avlEraseS y HTop).ret).ret.numNodes -
          (avlInsertS y (avlEraseS r HRest).ret).ret.numNodes - (r :: added).length -
            (y :: rem).length +
          2 * ((avlInsertS r (avlEraseS y HTop).ret).ret.numNodes +
            (avlInsertS y (avlEraseS r HRest).ret).ret.numNodes) +
          (r :: added).length + (y :: rem).length + 2 * fuel) :
    ∀ cur, HTop.numNodes + HRest.numNodes + added.length + rem.length ≤ cur →
      let res := swapDownS (fuel + 1) HTop HRest added rem
      let base := cur - HTop.numNodes - HRest.numNodes - added.length - rem.length
      (res.heap cur).1 = base + res.ret.1.numNodes + res.ret.2.1.numNodes +
        res.ret.2.2.1.length + res.ret.2.2.2.length ∧
      (res.heap cur).2 ≤
        base + 2 * (HTop.numNodes + HRest.numNodes) + added.length + rem.length +
          2 * (fuel + 1) := by
  intro cur hcur
  have herT := avlEraseS_spec y hvT
  have herR := avlEraseS_spec r hvR
  have hinsT := avlInsertS_spec r herT.2.1
  have hinsR := avlInsertS_spec y herR.2.1
  have hT1_exact : (avlEraseS y HTop).ret.numNodes + 1 = HTop.numNodes := by
    rw [← AVLTree.card_elements herT.2.1.ordered, ← AVLTree.card_elements hvT.ordered,
      herT.2.2.1]
    exact Finset.card_erase_add_one hyT
  have hR1_exact : (avlEraseS r HRest).ret.numNodes + 1 = HRest.numNodes := by
    rw [← AVLTree.card_elements herR.2.1.ordered, ← AVLTree.card_elements hvR.ordered,
      herR.2.2.1]
    exact Finset.card_erase_add_one hrR
  have hT2_exact : (avlInsertS r (avlEraseS y HTop).ret).ret.numNodes = HTop.numNodes := by
    rw [← AVLTree.card_elements hinsT.2.1.ordered, ← AVLTree.card_elements hvT.ordered,
      hinsT.2.2.1, herT.2.2.1, Finset.card_insert_of_notMem (by simp [hr_not_T]),
      Finset.card_erase_of_mem hyT]
    have : 0 < (AVLTree.elements HTop).card := Finset.card_pos.mpr ⟨y, hyT⟩
    omega
  have hR2_exact : (avlInsertS y (avlEraseS r HRest).ret).ret.numNodes = HRest.numNodes := by
    rw [← AVLTree.card_elements hinsR.2.1.ordered, ← AVLTree.card_elements hvR.ordered,
      hinsR.2.2.1, herR.2.2.1, Finset.card_insert_of_notMem (by simp [hy_not_R]),
      Finset.card_erase_of_mem hrR]
    have : 0 < (AVLTree.elements HRest).card := Finset.card_pos.mpr ⟨r, hrR⟩
    omega
  clear herT herR hinsT hinsR hvT hvR hyT hrR hr_not_T hy_not_R
  have heT := herT_h cur (by omega)
  have heR := herR_h (cur - HTop.numNodes + (avlEraseS y HTop).ret.numNodes) (by omega)
  have hiT := hinsT_h
    (cur - HTop.numNodes + (avlEraseS y HTop).ret.numNodes - HRest.numNodes +
      (avlEraseS r HRest).ret.numNodes)
    (by omega)
  have hiR := hinsR_h
    (cur - HTop.numNodes + (avlEraseS y HTop).ret.numNodes - HRest.numNodes +
      (avlEraseS r HRest).ret.numNodes - (avlEraseS y HTop).ret.numNodes +
      (avlInsertS r (avlEraseS y HTop).ret).ret.numNodes)
    (by omega)
  have hc4_eq :
      cur - HTop.numNodes + (avlEraseS y HTop).ret.numNodes - HRest.numNodes +
          (avlEraseS r HRest).ret.numNodes - (avlEraseS y HTop).ret.numNodes +
        (avlInsertS r (avlEraseS y HTop).ret).ret.numNodes -
      (avlEraseS r HRest).ret.numNodes +
    (avlInsertS y (avlEraseS r HRest).ret).ret.numNodes = cur := by
    omega
  have hrec := hrec_all (cur + 2) (by simp only [List.length_cons]; omega)
  have hmx := hmx_all cur
  have hmn := hmn_all cur
  clear herT_h herR_h hinsT_h hinsR_h hrec_all hmx_all hmn_all
  unfold swapDownS
  simp only [TimeSpaceM.heap_bind, TimeSpaceM.ret_bind, hmx, hmy]
  simp only [hmn, hmr]
  simp only [hlt, ↓reduceIte, TimeSpaceM.heap_bind, TimeSpaceM.heap_alloc, TimeSpaceM.ret_bind]
  rw [heT.1, heR.1, hiT.1, hiR.1, hc4_eq]
  simp only [List.length_cons] at hrec ⊢
  exact ⟨hrec.1.trans (swapDownStep_live_arith hcur hT2_exact hR2_exact),
    swapDownStep_heap_arith hcur hT1_exact hR1_exact hT2_exact hR2_exact
      heT.2 heR.2 hiT.2 hiR.2 hrec.2⟩


theorem swapDownS_spec [LinearOrder α] (H : ℕ)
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
      let res := swapDownS fuel HTop HRest added rem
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
      rem'.length ≤ rem.length + fuel ∧
      ∀ cur, HTop.numNodes + HRest.numNodes + added.length + rem.length ≤ cur →
        let base := cur - HTop.numNodes - HRest.numNodes - added.length - rem.length
        (res.heap cur).1 = base + HTop'.numNodes + HRest'.numNodes + added'.length + rem'.length ∧
        (res.heap cur).2 ≤
          base + 2 * (HTop.numNodes + HRest.numNodes) + added.length + rem.length + 2 * fuel := by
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
    simp only [swapDownS, TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure]
    exact ⟨Nat.zero_le _, hvT, hvR, hdisj, trivial, trivial, hall, hEq, by omega, by omega,
      fun cur hcur ↦ ⟨by omega, by omega⟩⟩
  | succ fuel ih =>
    intro HTop HRest added rem hvT hvR hdisj hfuel hadd_sub hadd_lt hrem_gt hEq
    have hmax := avlMaxS_spec hvT
    have hhT := hH HTop hvT
    have hhR := hH HRest hvR
    unfold swapDownS
    simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
    cases hmy : (avlMaxS HTop).ret with
    | none =>
      rw [hmy] at hmax
      have hT_emp : AVLTree.elements HTop = ∅ := hmax.2.2.1
      simp only [TimeSpaceM.time_pure, TimeSpaceM.ret_pure]
      refine ⟨?_, hvT, hvR, hdisj, trivial, trivial,
        fun a ha ↦ by rw [hT_emp] at ha; exact absurd ha (Finset.notMem_empty a),
        hEq, by omega, by omega, fun cur hcur ↦ ?_⟩
      · have h1 := hmax.1; nlinarith only [h1, hhT]
      · have hmx_h := hmax.2.2.2 cur
        simp only [TimeSpaceM.heap_bind, hmx_h]
        rw [hmy]
        simp only [TimeSpaceM.heap_pure]
        omega
    | some y =>
      rw [hmy] at hmax
      have hyT : y ∈ AVLTree.elements HTop := hmax.2.2.1.1
      have hmin := avlMinS_spec hvR
      simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
      cases hmr : (avlMinS HRest).ret with
      | none =>
        rw [hmr] at hmin
        have hR_emp : AVLTree.elements HRest = ∅ := hmin.2.2.1
        simp only [TimeSpaceM.time_pure, TimeSpaceM.ret_pure]
        refine ⟨?_, hvT, hvR, hdisj, trivial, trivial,
          fun _ _ b hb ↦ by rw [hR_emp] at hb; exact absurd hb (Finset.notMem_empty b),
          hEq, by omega, by omega, fun cur hcur ↦ ?_⟩
        · have h1 := hmax.1; have h2 := hmin.1; nlinarith only [h1, h2, hhT, hhR]
        · have hmx_h := hmax.2.2.2 cur
          have hmn_h := hmin.2.2.2 cur
          simp only [TimeSpaceM.heap_bind, hmx_h]
          rw [hmy]
          simp only [TimeSpaceM.heap_bind, hmn_h]
          rw [hmr]
          simp only [TimeSpaceM.heap_pure]
          omega
      | some r =>
        rw [hmr] at hmin
        have hrR : r ∈ AVLTree.elements HRest := hmin.2.2.1.1
        have hr_not_T : r ∉ AVLTree.elements HTop := Finset.disjoint_right.mp hdisj hrR
        have hy_not_R : y ∉ AVLTree.elements HRest := Finset.disjoint_left.mp hdisj hyT
        dsimp only
        split_ifs with hlt
        · have hy_not_add : y ∉ added := fun hy ↦ lt_asymm hlt (hadd_lt y hy r hrR)
          have hr_not_rem : r ∉ rem := fun hr ↦ lt_asymm hlt (hrem_gt r hr y hyT)
          have herT := avlEraseS_spec y hvT
          set HTop1 := (avlEraseS y HTop).ret
          have hT1_el : AVLTree.elements HTop1 = (AVLTree.elements HTop).erase y := herT.2.2.1
          have herR := avlEraseS_spec r hvR
          set HRest1 := (avlEraseS r HRest).ret
          have hR1_el : AVLTree.elements HRest1 = (AVLTree.elements HRest).erase r := herR.2.2.1
          have hinsT := avlInsertS_spec r herT.2.1
          set HTop2 := (avlInsertS r HTop1).ret
          have hT2_el : AVLTree.elements HTop2 = insert r ((AVLTree.elements HTop).erase y) := by
            rw [hinsT.2.2.1, hT1_el]
          have hinsR := avlInsertS_spec y herR.2.1
          set HRest2 := (avlInsertS y HRest1).ret
          have hR2_el : AVLTree.elements HRest2 = insert y ((AVLTree.elements HRest).erase r) := by
            rw [hinsR.2.2.1, hR1_el]
          have hhT1 := hH HTop1 herT.2.1
          have hhR1 := hH HRest1 herR.2.1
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
          have hbad_sub : badRest HTop2 HRest2 ⊆ (badRest HTop HRest).erase r := by
            intro z hz
            simp only [badRest, Finset.mem_filter, Finset.mem_erase, hR2_el, hT2_el,
              Finset.mem_insert] at hz ⊢
            rcases hz.1 with rfl | ⟨hzr, hzR⟩
            · obtain ⟨a, rfl | ⟨hay, haT⟩, hya⟩ := hz.2
              · exact absurd hya (not_lt_of_gt hlt)
              · exact absurd hya (not_lt_of_ge (hmax.2.2.1.2 a haT))
            · refine ⟨hzr, hzR, ?_⟩
              obtain ⟨a, rfl | ⟨_, haT⟩, hza⟩ := hz.2
              · exact absurd hza (not_lt_of_ge (hmin.2.2.1.2 z hzR))
              · exact ⟨a, haT, hza⟩
          have hr_bad : r ∈ badRest HTop HRest := Finset.mem_filter.mpr ⟨hrR, y, hyT, hlt⟩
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
              · exact lt_of_le_of_ne (hmin.2.2.1.2 z hzR) (Ne.symm hzr)
            · rcases hz with rfl | ⟨_, hzR⟩
              · have hxT : x ∈ AVLTree.elements HTop := hadd_sub (List.mem_toFinset.mpr hx_old)
                exact lt_of_le_of_ne (hmax.2.2.1.2 x hxT) (fun h ↦ hy_not_add (h ▸ hx_old))
              · exact hadd_lt x hx_old z hzR
          have hrem_gt2 : ∀ w ∈ y :: rem, ∀ a ∈ AVLTree.elements HTop2, a < w := by
            intro w hw a ha
            rw [hT2_el, Finset.mem_insert, Finset.mem_erase] at ha
            rcases List.mem_cons.mp hw with rfl | hw_old
            · rcases ha with rfl | ⟨hay, haT⟩
              · exact hlt
              · exact lt_of_le_of_ne (hmax.2.2.1.2 a haT) hay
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
          have hrec := ih HTop2 HRest2 (r :: added) (y :: rem) hinsT.2.1 hinsR.2.1 hdisj2
            hfuel2 hadd_sub2 hadd_lt2 hrem_gt2 hEq2
          dsimp only at hrec ⊢
          simp only [TimeSpaceM.time_bind, TimeSpaceM.time_alloc, TimeSpaceM.ret_bind]
          refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1.trans hcardT2, ?_,
            hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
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
            change (swapDownS fuel HTop2 HRest2 (r :: added) (y :: rem)).ret.2.2.1.length ≤ _
            omega
          · have hlen := hrec.2.2.2.2.2.2.2.2.2.1; simp only [List.length_cons] at hlen
            change (swapDownS fuel HTop2 HRest2 (r :: added) (y :: rem)).ret.2.2.2.length ≤ _
            omega
          · intro cur hcur
            have hstep := swapDownStep_heap fuel HTop HRest added rem y r hmy hmr hlt
              hmax.2.2.2 hmin.2.2.2 hvT hvR hyT hrR hr_not_T hy_not_R
              herT.2.2.2.2 herR.2.2.2.2 hinsT.2.2.2.2 hinsR.2.2.2.2 hrec.2.2.2.2.2.2.2.2.2.2
              cur hcur
            unfold swapDownS at hstep
            simp only [TimeSpaceM.ret_bind, hmy, hmr, hlt, ↓reduceIte] at hstep
            exact hstep
        · have hyr : y < r := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hr_not_T (h ▸ hyT))
          have hall : ∀ a ∈ AVLTree.elements HTop, ∀ b ∈ AVLTree.elements HRest, a < b :=
            fun a ha b hb ↦
              lt_of_le_of_lt (hmax.2.2.1.2 a ha) (lt_of_lt_of_le hyr (hmin.2.2.1.2 b hb))
          simp only [TimeSpaceM.time_pure, TimeSpaceM.ret_pure]
          refine ⟨?_, hvT, hvR, hdisj, trivial, trivial, hall, hEq, by omega, by omega,
            fun cur hcur ↦ ?_⟩
          · have h1 := hmax.1; have h2 := hmin.1; nlinarith only [h1, h2, hhT, hhR]
          · have hmx_h := hmax.2.2.2 cur
            have hmn_h := hmin.2.2.2 cur
            simp only [TimeSpaceM.heap_bind, hmx_h]
            rw [hmy]
            simp only [TimeSpaceM.heap_bind, hmn_h]
            rw [hmr]
            simp only [hlt, ↓reduceIte, TimeSpaceM.heap_pure]
            exact ⟨by omega, by omega⟩

end TwoTreePrimitives

end Papers.arxiv_2301_05049
