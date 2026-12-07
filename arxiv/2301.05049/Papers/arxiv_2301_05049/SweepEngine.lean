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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sweep-Line Event Grouping and Batch Validity Interfaces

Shared `TimeM.mergeSort` event sorting and simultaneous-event grouping (`main.tex:608`) in
`TimeSpaceM`, `ColVis` complexity bound `k_c ≤ n + m * n`, and `BatchVisValid` / `MetricBatchValid`
interfaces reused across Theorems 2, 3, and 4.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Legacy `TimeM ℕ` Dynamic-Order `AVLTree` Sweep Primitives -/

section SweepPrimitives

variable {n : ℕ}

/-- Cost-accounted `AVLTree.successor` wrapper in `TimeM ℕ`. -/
def avlSuccM {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) : TimeM ℕ (Option α) :=
  TimeM.tick (AVLTree.successorVisits x t + 1) >>= fun _ ↦ pure (AVLTree.successor x t)

theorem avlSuccM_spec {α : Type*} [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t)
    (x : α) :
    (avlSuccM x t).time ≤ t.cachedHeight + 1 ∧
    (avlSuccM x t).ret = AVLTree.successor x t ∧
    OrderedSet.LeastResult ((AVLTree.elements t).filter (x < ·)) (avlSuccM x t).ret := by
  have h1 := AVLTree.successorVisits_le_cachedHeight hv.heightConsistent x
  simp only [avlSuccM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
    TimeM.ret_pure]
  exact ⟨by omega, trivial, AVLTree.successor_spec hv.ordered x⟩

/-- Query the unique strictly closest viewpoint in `H` under distance `d · t` in `O(log n)` time
by comparing the minimum and its strict successor in `H`. -/
noncomputable def queryStrictMinM (d : Fin n → ℝ → ℝ) (t : ℝ) (H : AVLTree (Fin n)) :
    TimeM ℕ (Option (Fin n)) :=
  let inst := distLinearOrder d t
  avlMinM H >>= fun
    | none => pure none
    | some i =>
        @avlSuccM (Fin n) inst i H >>= fun
          | none => pure (some i)
          | some j =>
              TimeM.tick 1 >>= fun _ ↦
                by
                  classical
                  exact pure (if d i t < d j t then some i else none)

theorem queryStrictMinM_spec (d : Fin n → ℝ → ℝ) (t : ℝ) {H : AVLTree (Fin n)}
    (hv : @AVLTree.Valid (Fin n) (distLinearOrder d t) H) :
    (queryStrictMinM d t H).time ≤ 4 * Nat.clog 2 n + 7 ∧
    ∀ i : Fin n, (queryStrictMinM d t H).ret = some i ↔
      i ∈ @AVLTree.elements (Fin n) (distLinearOrder d t) H ∧
        ∀ j ∈ @AVLTree.elements (Fin n) (distLinearOrder d t) H, j ≠ i → d i t < d j t := by
  classical
  let inst : LinearOrder (Fin n) := distLinearOrder d t
  have hh := @avlTree_fin_height_le n inst H hv
  have hmin := @avlMinM_spec (Fin n) inst H hv
  unfold queryStrictMinM
  simp only [TimeM.time_bind, TimeM.ret_bind]
  cases hm : (avlMinM H).ret with
  | none =>
    rw [hm] at hmin
    have hemp : @AVLTree.elements (Fin n) inst H = ∅ := hmin.2.2
    simp only [TimeM.time_pure, TimeM.ret_pure, hemp, Finset.notMem_empty, false_and, iff_false]
    exact ⟨by omega, fun _ h ↦ by cases h⟩
  | some a =>
    rw [hm] at hmin
    have hsucc := @avlSuccM_spec (Fin n) inst H hv a
    simp only [TimeM.time_bind, TimeM.ret_bind]
    cases hs : (@avlSuccM (Fin n) inst a H).ret with
    | none =>
      rw [hs] at hsucc
      have hemp_f : (@AVLTree.elements (Fin n) inst H).filter (@LT.lt _ inst.toLT a ·) = ∅ :=
        hsucc.2.2
      simp only [TimeM.time_pure, TimeM.ret_pure, Option.some.injEq]
      refine ⟨by omega, fun i ↦ ?_⟩
      constructor
      · rintro rfl
        refine ⟨hmin.2.2.1, fun j hj hne ↦ ?_⟩
        have hle : @LE.le _ inst.toLE a j := hmin.2.2.2 j hj
        have hlt : @LT.lt _ inst.toLT a j := @lt_of_le_of_ne _ inst.toPartialOrder _ _ hle
          (Ne.symm hne)
        have hmem : j ∈ (@AVLTree.elements (Fin n) inst H).filter (@LT.lt _ inst.toLT a ·) :=
          Finset.mem_filter.mpr ⟨hj, hlt⟩
        rw [hemp_f] at hmem; exact absurd hmem (Finset.notMem_empty j)
      · rintro ⟨hiH, _⟩
        by_contra hne
        have hle : @LE.le _ inst.toLE a i := hmin.2.2.2 i hiH
        have hlt : @LT.lt _ inst.toLT a i := @lt_of_le_of_ne _ inst.toPartialOrder _ _ hle hne
        have hmem : i ∈ (@AVLTree.elements (Fin n) inst H).filter (@LT.lt _ inst.toLT a ·) :=
          Finset.mem_filter.mpr ⟨hiH, hlt⟩
        rw [hemp_f] at hmem; exact absurd hmem (Finset.notMem_empty i)
    | some b =>
      rw [hs] at hsucc
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
        TimeM.ret_pure]
      refine ⟨by omega, fun i ↦ ?_⟩
      obtain ⟨hb_mem, hb_lt⟩ := Finset.mem_filter.mp hsucc.2.2.1
      have hda_le_b : d a t ≤ d b t := by
        rcases (distLinearOrder_lt d t a b).mp hb_lt with h | ⟨h, _⟩ <;> linarith
      split_ifs with hlt_ab
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨hmin.2.2.1, fun j hj hne ↦ ?_⟩
          have haj : @LT.lt _ inst.toLT a j := @lt_of_le_of_ne _ inst.toPartialOrder _ _
            (hmin.2.2.2 j hj) (Ne.symm hne)
          have hbj : @LE.le _ inst.toLE b j := hsucc.2.2.2 j (Finset.mem_filter.mpr ⟨hj, haj⟩)
          have hdb_le_j : d b t ≤ d j t := by
            rcases (distLinearOrder_le d t b j).mp hbj with h | ⟨h, _⟩ <;> linarith
          linarith
        · rintro ⟨hiH, hstrict⟩
          by_contra hne
          have h1 := hstrict a hmin.2.2.1 hne
          have h2 := (distLinearOrder_le d t a i).mp (hmin.2.2.2 i hiH)
          rcases h2 with h | ⟨h, _⟩ <;> linarith
      · have heq_ab : d a t = d b t := le_antisymm hda_le_b (not_lt.mp hlt_ab)
        simp only [false_iff, not_and]
        intro hiH hstrict
        by_cases hia : i = a
        · subst hia
          have hne : b ≠ i := @ne_of_gt _ inst.toPreorder _ _ hb_lt
          linarith [hstrict b hb_mem hne]
        · have h1 := hstrict a hmin.2.2.1 (Ne.symm hia)
          have h2 := (distLinearOrder_le d t a i).mp (hmin.2.2.2 i hiH)
          rcases h2 with h | ⟨h, _⟩ <;> linarith

/-- Batch insertion into an `AVLTree (Fin n)`. -/
def avlInsertListM [LinearOrder (Fin n)] :
    List (Fin n) → AVLTree (Fin n) → TimeM ℕ (AVLTree (Fin n))
  | [], H => pure H
  | x :: xs, H => avlInsertM x H >>= fun H' ↦ avlInsertListM xs H'

theorem avlInsertListM_spec [LinearOrder (Fin n)] (xs : List (Fin n)) {H : AVLTree (Fin n)}
    (hv : AVLTree.Valid H) :
    (avlInsertListM xs H).time ≤ xs.length * (2 * Nat.clog 2 n + 3) ∧
    AVLTree.Valid (avlInsertListM xs H).ret ∧
    AVLTree.elements (avlInsertListM xs H).ret = AVLTree.elements H ∪ xs.toFinset := by
  induction xs generalizing H with
  | nil => simp [avlInsertListM, hv]
  | cons x rest ih =>
    have hins := avlInsertM_spec hv x
    have hh := avlTree_fin_height_le hv
    have hrec := ih (hins.2.1 ▸ hins.2.2.1)
    simp only [avlInsertListM, TimeM.time_bind, TimeM.ret_bind, hins.2.1, List.length_cons,
      List.toFinset_cons]
    refine ⟨by have h1 := hins.1; have h2 := hrec.1; nlinarith, hrec.2.1, ?_⟩
    rw [hrec.2.2, AVLTree.elements_insert]
    ext y; simp; tauto

/-- Batch deletion from an `AVLTree (Fin n)`. -/
def avlEraseListM [LinearOrder (Fin n)] :
    List (Fin n) → AVLTree (Fin n) → TimeM ℕ (AVLTree (Fin n))
  | [], H => pure H
  | x :: xs, H => avlEraseM x H >>= fun H' ↦ avlEraseListM xs H'

theorem avlEraseListM_spec [LinearOrder (Fin n)] (xs : List (Fin n)) {H : AVLTree (Fin n)}
    (hv : AVLTree.Valid H) :
    (avlEraseListM xs H).time ≤ xs.length * (2 * Nat.clog 2 n + 3) ∧
    AVLTree.Valid (avlEraseListM xs H).ret ∧
    AVLTree.elements (avlEraseListM xs H).ret = AVLTree.elements H \ xs.toFinset := by
  induction xs generalizing H with
  | nil => simp [avlEraseListM, hv]
  | cons x rest ih =>
    have her := avlEraseM_spec hv x
    have hh := avlTree_fin_height_le hv
    have hrec := ih (her.2.1 ▸ her.2.2.1)
    simp only [avlEraseListM, TimeM.time_bind, TimeM.ret_bind, her.2.1, List.length_cons,
      List.toFinset_cons]
    refine ⟨by have h1 := her.1; have h2 := hrec.1; nlinarith, hrec.2.1, ?_⟩
    rw [hrec.2.2, AVLTree.elements_erase hv.ordered]
    ext y; simp [and_assoc]; tauto

/-- Erase each endpoint of a bisector swap pair if currently present in `H`, accumulating the
removed viewpoints for re-insertion under the post-event distance order. -/
def avlEraseSwapsM [LinearOrder (Fin n)] :
    List (Fin n × Fin n) → AVLTree (Fin n) → List (Fin n) →
    TimeM ℕ (AVLTree (Fin n) × List (Fin n))
  | [], H, acc => pure (H, acc)
  | (i, j) :: rest, H, acc =>
      avlContainsM i H >>= fun ci ↦
        (if ci then avlEraseM i H else pure H) >>= fun H₁ ↦
          let acc₁ := if ci then i :: acc else acc
          avlContainsM j H₁ >>= fun cj ↦
            (if cj then avlEraseM j H₁ else pure H₁) >>= fun H₂ ↦
              let acc₂ := if cj then j :: acc₁ else acc₁
              avlEraseSwapsM rest H₂ acc₂

theorem avlEraseSwapsM_spec [inst : LinearOrder (Fin n)] (swaps : List (Fin n × Fin n))
    {H : AVLTree (Fin n)} (hv : AVLTree.Valid H) (acc : List (Fin n)) :
    let res := avlEraseSwapsM swaps H acc
    res.time ≤ swaps.length * (8 * Nat.clog 2 n + 12) ∧
    AVLTree.Valid res.ret.1 ∧
    res.ret.2.length ≤ acc.length + 2 * swaps.length ∧
    (∀ x, x ∈ AVLTree.elements res.ret.1 ↔
      x ∈ AVLTree.elements H ∧ ∀ p ∈ swaps, x ≠ p.1 ∧ x ≠ p.2) ∧
    (∀ x, x ∈ res.ret.2 ↔
      x ∈ acc ∨ (x ∈ AVLTree.elements H ∧ ∃ p ∈ swaps, x = p.1 ∨ x = p.2)) := by
  induction swaps generalizing H acc with
  | nil => simp [avlEraseSwapsM, hv]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    have hc1 := avlContainsM_spec hv i
    have hh := avlTree_fin_height_le hv
    set H₁ := if (avlContainsM i H).ret then AVLTree.erase i H else H
    set acc₁ := if (avlContainsM i H).ret then i :: acc else acc
    have hH1_v : AVLTree.Valid H₁ := by
      dsimp only [H₁]; split_ifs
      · exact AVLTree.valid_erase hv i
      · exact hv
    have hH1_el : ∀ x, x ∈ AVLTree.elements H₁ ↔ x ∈ AVLTree.elements H ∧ x ≠ i := by
      intro x; dsimp only [H₁]; split_ifs with hci
      · rw [AVLTree.elements_erase hv.ordered, @Finset.mem_erase _ inst.toDecidableEq]; tauto
      · have hni : i ∉ AVLTree.elements H := fun h ↦ hci (hc1.2.mpr h)
        exact ⟨fun hx ↦ ⟨hx, fun h ↦ hni (h ▸ hx)⟩, And.left⟩
    have hacc1_mem :
        ∀ x, x ∈ acc₁ ↔ x ∈ acc ∨ (x ∈ AVLTree.elements H ∧ x = i) := by
      intro x; dsimp only [acc₁]; split_ifs with hci
      · rw [List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact Or.inr ⟨hc1.2.mp hci, rfl⟩
          · exact Or.inl hx
        · rintro (hx | ⟨_, rfl⟩)
          · exact Or.inr hx
          · exact Or.inl rfl
      · have hni : i ∉ AVLTree.elements H := fun h ↦ hci (hc1.2.mpr h)
        exact ⟨Or.inl, fun h ↦ h.elim id (fun ⟨hx, rfl⟩ ↦ absurd hx hni)⟩
    have hacc1_len : acc₁.length ≤ acc.length + 1 := by
      dsimp only [acc₁]; split_ifs <;> simp
    have hstep1_t : (if (avlContainsM i H).ret = true then avlEraseM i H else pure H).time ≤
        2 * Nat.clog 2 n + 3 := by
      split_ifs
      · have := (avlEraseM_spec hv i).1; omega
      · simp
    have hc2 := avlContainsM_spec hH1_v j
    have hh1 := avlTree_fin_height_le hH1_v
    set H₂ := if (avlContainsM j H₁).ret then AVLTree.erase j H₁ else H₁
    set acc₂ := if (avlContainsM j H₁).ret then j :: acc₁ else acc₁
    have hH2_v : AVLTree.Valid H₂ := by
      dsimp only [H₂]; split_ifs
      · exact AVLTree.valid_erase hH1_v j
      · exact hH1_v
    have hH2_el :
        ∀ x, x ∈ AVLTree.elements H₂ ↔ x ∈ AVLTree.elements H ∧ x ≠ i ∧ x ≠ j := by
      intro x; dsimp only [H₂]; split_ifs with hcj
      · rw [AVLTree.elements_erase hH1_v.ordered, @Finset.mem_erase _ inst.toDecidableEq, hH1_el]
        tauto
      · have hnj : j ∉ AVLTree.elements H₁ := fun h ↦ hcj (hc2.2.mpr h)
        rw [hH1_el]
        exact ⟨fun hx ↦ ⟨hx.1, hx.2, fun h ↦ hnj ((hH1_el j).mpr (h ▸ hx))⟩,
          fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    have hacc2_mem : ∀ x, x ∈ acc₂ ↔
        x ∈ acc ∨ (x ∈ AVLTree.elements H ∧ (x = i ∨ x = j)) := by
      intro x; dsimp only [acc₂]; split_ifs with hcj
      · rw [List.mem_cons, hacc1_mem]
        have hjH := (hH1_el j).mp (hc2.2.mp hcj)
        constructor
        · rintro (rfl | h | ⟨hx, rfl⟩)
          · exact Or.inr ⟨hjH.1, Or.inr rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨hx, Or.inl rfl⟩
        · rintro (h | ⟨hx, rfl | rfl⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨hx, rfl⟩)
          · exact Or.inl rfl
      · rw [hacc1_mem]
        have hnj : j ∉ AVLTree.elements H₁ := fun h ↦ hcj (hc2.2.mpr h)
        constructor
        · rintro (h | ⟨hx, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hx, Or.inl rfl⟩
        · rintro (h | ⟨hx, rfl | rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hx, rfl⟩
          · by_cases hji : x = i
            · exact Or.inr ⟨hx, hji⟩
            · exact absurd ((hH1_el x).mpr ⟨hx, hji⟩) hnj
    have hacc2_len : acc₂.length ≤ acc.length + 2 := by
      by_cases hcj : (avlContainsM j H₁).ret = true <;>
        simp only [acc₂, hcj, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    have hstep2_t :
        (if (avlContainsM j H₁).ret = true then avlEraseM j H₁ else pure H₁).time ≤
        2 * Nat.clog 2 n + 3 := by
      split_ifs
      · have := (avlEraseM_spec hH1_v j).1; omega
      · simp
    have hH1_ret :
        (if (avlContainsM i H).ret = true then avlEraseM i H else pure H).ret = H₁ := by
      dsimp only [H₁]; split_ifs
      · exact (avlEraseM_spec hv i).2.1
      · rfl
    have hH2_ret : (if (avlContainsM j H₁).ret = true then avlEraseM j H₁ else pure H₁).ret =
      H₂ := by
      dsimp only [H₂]; split_ifs
      · exact (avlEraseM_spec hH1_v j).2.1
      · rfl
    have hrec := ih hH2_v acc₂
    dsimp only at hrec ⊢
    simp only [avlEraseSwapsM, TimeM.time_bind, TimeM.ret_bind, hH1_ret, hH2_ret,
      List.length_cons, List.mem_cons]
    change _ ∧ _ ∧ (avlEraseSwapsM rest H₂ acc₂).ret.2.length ≤ _ ∧ _ ∧ _
    refine ⟨?_, hrec.2.1, by have := hrec.2.2.1; omega, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h1 := hc1.1; have h2 := hc2.1; have h3 := hrec.1; nlinarith
    · rw [hrec.2.2.2.1, hH2_el]
      constructor
      · rintro ⟨⟨hx, hxi, hxj⟩, hall⟩
        refine ⟨hx, fun q hq ↦ ?_⟩
        rcases hq with rfl | hq
        · exact ⟨hxi, hxj⟩
        · exact hall q hq
      · rintro ⟨hx, hall⟩
        obtain ⟨hxi, hxj⟩ := hall (i, j) (Or.inl rfl)
        exact ⟨⟨hx, hxi, hxj⟩, fun q hq ↦ hall q (Or.inr hq)⟩
    · rw [hrec.2.2.2.2, hacc2_mem, hH2_el]
      constructor
      · rintro ((h | ⟨hx, hij⟩) | ⟨⟨hx, _, _⟩, q, hq, hq'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hx, (i, j), Or.inl rfl, hij⟩
        · exact Or.inr ⟨hx, q, Or.inr hq, hq'⟩
      · rintro (h | ⟨hx, q, (rfl | hq), hq'⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨hx, hq'⟩)
        · by_cases hij : x = i ∨ x = j
          · exact Or.inl (Or.inr ⟨hx, hij⟩)
          · push Not at hij
            exact Or.inr ⟨⟨hx, hij.1, hij.2⟩, q, hq, hq'⟩

end SweepPrimitives

/-! ### Sweep Events, Merge-Sort, and Simultaneous-Event Grouping -/

section SweepEvents

variable {n : ℕ}

/-- Discriminated event kinds processed by the sweep line. -/
inductive SweepEventKind (n : ℕ) where
  | appear (vp : Fin n)
  | disappear (vp : Fin n)
  | bisector (i j : Fin n)
  deriving DecidableEq

/-- A single sweep-line event at `x`-coordinate `q`. -/
structure SweepEvent (n : ℕ) where
  /-- Event `x`-coordinate along the terrain. -/
  q : ℝ
  /-- Kind of visibility or bisector transition occurring at `q`. -/
  kind : SweepEventKind n

/-- Injective lexicographic sorting key for `SweepEventKind`. -/
def sweepKindKey {n : ℕ} : SweepEventKind n → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | .appear v => toLex (0, toLex (v.1, 0))
  | .disappear v => toLex (1, toLex (v.1, 0))
  | .bisector i j => toLex (2, toLex (i.1, j.1))

theorem sweepKindKey_injective {n : ℕ} : Function.Injective (@sweepKindKey n) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [sweepKindKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h <;>
    try exact absurd h.1 (by decide)
  · exact congrArg SweepEventKind.appear (Fin.ext h.2.1)
  · exact congrArg SweepEventKind.disappear (Fin.ext h.2.1)
  · exact congrArg₂ SweepEventKind.bisector (Fin.ext h.2.1) (Fin.ext h.2.2)

/-- Injective lexicographic sorting key `(q, kind)` for `SweepEvent`. -/
@[expose] def sweepEventKey {n : ℕ} (e : SweepEvent n) : ℝ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) :=
  toLex (e.q, sweepKindKey e.kind)

theorem sweepEventKey_injective {n : ℕ} : Function.Injective (@sweepEventKey n) := by
  rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
  simp only [sweepEventKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  cases h.1
  exact congrArg (SweepEvent.mk q₁) (sweepKindKey_injective h.2)

noncomputable instance instLinearOrderSweepEvent : LinearOrder (SweepEvent n) :=
  LinearOrder.lift' sweepEventKey sweepEventKey_injective

theorem sweepEvent_q_le_of_le {e₁ e₂ : SweepEvent n} (h : e₁ ≤ e₂) : e₁.q ≤ e₂.q := by
  have h' : sweepEventKey e₁ ≤ sweepEventKey e₂ := h
  rcases Prod.Lex.le_iff.mp h' with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- All simultaneous events occurring at the same coordinate `q` (`main.tex:608`). -/
structure EventBatch (n : ℕ) where
  /-- Common `x`-coordinate shared by all events in this batch. -/
  q : ℝ
  /-- Viewpoints disappearing moving right across `q`. -/
  dis : List (Fin n)
  /-- Viewpoints appearing moving right across `q`. -/
  app : List (Fin n)
  /-- Candidate viewpoint pairs `(i, j)` whose bisector meets the terrain at `q`. -/
  swaps : List (Fin n × Fin n)

/-- Total number of elementary event entries inside a batch. -/
@[expose] def EventBatch.size (b : EventBatch n) : ℕ :=
  b.dis.length + b.app.length + b.swaps.length

/-- Add a single `SweepEvent` to an `EventBatch`. -/
def addToBatch (e : SweepEvent n) (b : EventBatch n) : EventBatch n :=
  match e.kind with
  | .appear v => { b with app := v :: b.app }
  | .disappear v => { b with dis := v :: b.dis }
  | .bisector i j => { b with swaps := (i, j) :: b.swaps }

/-- Create a singleton `EventBatch` from one `SweepEvent`. -/
def singletonBatch (e : SweepEvent n) : EventBatch n :=
  addToBatch e { q := e.q, dis := [], app := [], swaps := [] }

/-- Group a `q`-sorted list of `SweepEvent`s into strictly increasing `EventBatch`es. -/
noncomputable def groupSortedAux (cur : EventBatch n) :
    List (SweepEvent n) → TimeM ℕ (List (EventBatch n))
  | [] => pure [cur]
  | e :: rest =>
      TimeM.tick 1 >>= fun _ ↦
        by
          classical
          exact if e.q = cur.q then
            groupSortedAux (addToBatch e cur) rest
          else
            groupSortedAux (singletonBatch e) rest >>= fun tail ↦
              pure (cur :: tail)

/-- Group a `q`-sorted list of `SweepEvent`s into strictly increasing `EventBatch`es. -/
noncomputable def groupSortedEvents : List (SweepEvent n) → TimeM ℕ (List (EventBatch n))
  | [] => pure []
  | e :: rest => TimeM.tick 1 >>= fun _ ↦ groupSortedAux (singletonBatch e) rest

private theorem groupSortedAux_spec (cur : EventBatch n) (l : List (SweepEvent n))
    (hcur : ∀ e ∈ l, cur.q ≤ e.q) (hsort : l.Pairwise (fun a b ↦ a.q ≤ b.q)) :
    let res := groupSortedAux cur l
    res.time ≤ l.length ∧
    res.ret.length ≤ l.length + 1 ∧
    (res.ret.map EventBatch.size).sum = cur.size + l.length ∧
    res.ret.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) ∧
    (∀ b ∈ res.ret, cur.q ≤ b.q) ∧
    (∀ b ∈ res.ret, b.q = cur.q ∨ ∃ e ∈ l, e.q = b.q) ∧
    (∀ q v, (∃ b ∈ res.ret, b.q = q ∧ v ∈ b.app) ↔
      (cur.q = q ∧ v ∈ cur.app) ∨ { q := q, kind := .appear v } ∈ l) ∧
    (∀ q v, (∃ b ∈ res.ret, b.q = q ∧ v ∈ b.dis) ↔
      (cur.q = q ∧ v ∈ cur.dis) ∨ { q := q, kind := .disappear v } ∈ l) ∧
    (∀ q i j, (∃ b ∈ res.ret, b.q = q ∧ (i, j) ∈ b.swaps) ↔
      (cur.q = q ∧ (i, j) ∈ cur.swaps) ∨ { q := q, kind := .bisector i j } ∈ l) := by
  classical
  induction l generalizing cur with
  | nil =>
    simp [groupSortedAux, EventBatch.size]
  | cons e rest ih =>
    obtain ⟨he_rest, hrest_sort⟩ := List.pairwise_cons.mp hsort
    have he_ge : cur.q ≤ e.q := hcur e (List.mem_cons_self ..)
    unfold groupSortedAux
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons, List.mem_cons]
    split_ifs with heq
    · have hadd_q : (addToBatch e cur).q = cur.q := by cases hk : e.kind <;> simp [addToBatch, hk]
      have hadd_sz : (addToBatch e cur).size = cur.size + 1 := by
        cases hk : e.kind <;> simp [addToBatch, EventBatch.size, hk] <;> omega
      have hrec := ih (addToBatch e cur)
        (fun x hx ↦ by rw [hadd_q]; exact hcur x (List.mem_cons_of_mem e hx))
        hrest_sort
      dsimp only at hrec ⊢
      refine ⟨by omega, by omega, by rw [hrec.2.2.1, hadd_sz]; omega, hrec.2.2.2.1,
        fun b hb ↦ by rw [← hadd_q]; exact hrec.2.2.2.2.1 b hb,
        fun b hb ↦ by
          rcases hrec.2.2.2.2.2.1 b hb with h | ⟨x, hx, hxq⟩
          · exact Or.inl (hadd_q ▸ h)
          · exact Or.inr ⟨x, Or.inr hx, hxq⟩, ?_, ?_, ?_⟩
      · intro q v; rw [hrec.2.2.2.2.2.2.1 q v, hadd_q]
        cases hk : e.kind with
        | appear w =>
          simp only [addToBatch, hk, List.mem_cons]
          constructor
          · rintro (⟨rfl, rfl | hv⟩ | hr)
            · exact Or.inr (Or.inl (by
                rcases e with ⟨eq, ek⟩; simp only at heq hk; subst heq hk; rfl))
            · exact Or.inl ⟨rfl, hv⟩
            · exact Or.inr (Or.inr hr)
          · rintro (⟨rfl, hv⟩ | he' | hr)
            · exact Or.inl ⟨rfl, Or.inr hv⟩
            · rcases e with ⟨eq, ek⟩; simp only at heq hk; cases he'
              simp only [SweepEventKind.appear.injEq] at hk; subst hk
              exact Or.inl ⟨heq.symm, Or.inl rfl⟩
            · exact Or.inr hr
        | disappear w =>
          simp only [addToBatch, hk]
          exact ⟨fun h ↦ h.elim Or.inl (fun hr ↦ Or.inr (Or.inr hr)),
            fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun h'' ↦ by
              rcases e with ⟨eq, ek⟩; simp only at hk; cases h''; simp at hk) Or.inr)⟩
        | bisector i j =>
          simp only [addToBatch, hk]
          exact ⟨fun h ↦ h.elim Or.inl (fun hr ↦ Or.inr (Or.inr hr)),
            fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun h'' ↦ by
              rcases e with ⟨eq, ek⟩; simp only at hk; cases h''; simp at hk) Or.inr)⟩
      · intro q v; rw [hrec.2.2.2.2.2.2.2.1 q v, hadd_q]
        cases hk : e.kind with
        | appear w =>
          simp only [addToBatch, hk]
          exact ⟨fun h ↦ h.elim Or.inl (fun hr ↦ Or.inr (Or.inr hr)),
            fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun h'' ↦ by
              rcases e with ⟨eq, ek⟩; simp only at hk; cases h''; simp at hk) Or.inr)⟩
        | disappear w =>
          simp only [addToBatch, hk, List.mem_cons]
          constructor
          · rintro (⟨rfl, rfl | hv⟩ | hr)
            · exact Or.inr (Or.inl (by
                rcases e with ⟨eq, ek⟩; simp only at heq hk; subst heq hk; rfl))
            · exact Or.inl ⟨rfl, hv⟩
            · exact Or.inr (Or.inr hr)
          · rintro (⟨rfl, hv⟩ | he' | hr)
            · exact Or.inl ⟨rfl, Or.inr hv⟩
            · rcases e with ⟨eq, ek⟩; simp only at heq hk; cases he'
              simp only [SweepEventKind.disappear.injEq] at hk; subst hk
              exact Or.inl ⟨heq.symm, Or.inl rfl⟩
            · exact Or.inr hr
        | bisector i j =>
          simp only [addToBatch, hk]
          exact ⟨fun h ↦ h.elim Or.inl (fun hr ↦ Or.inr (Or.inr hr)),
            fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun h'' ↦ by
              rcases e with ⟨eq, ek⟩; simp only at hk; cases h''; simp at hk) Or.inr)⟩
      · intro q i j; rw [hrec.2.2.2.2.2.2.2.2 q i j, hadd_q]
        cases hk : e.kind with
        | appear w =>
          simp only [addToBatch, hk]
          exact ⟨fun h ↦ h.elim Or.inl (fun hr ↦ Or.inr (Or.inr hr)),
            fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun h'' ↦ by
              rcases e with ⟨eq, ek⟩; simp only at hk; cases h''; simp at hk) Or.inr)⟩
        | disappear w =>
          simp only [addToBatch, hk]
          exact ⟨fun h ↦ h.elim Or.inl (fun hr ↦ Or.inr (Or.inr hr)),
            fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun h'' ↦ by
              rcases e with ⟨eq, ek⟩; simp only at hk; cases h''; simp at hk) Or.inr)⟩
        | bisector a b =>
          simp only [addToBatch, hk, List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, ⟨rfl, rfl⟩ | hv⟩ | hr)
            · exact Or.inr (Or.inl (by
                rcases e with ⟨eq, ek⟩; simp only at heq hk; subst heq hk; rfl))
            · exact Or.inl ⟨rfl, hv⟩
            · exact Or.inr (Or.inr hr)
          · rintro (⟨rfl, hv⟩ | he' | hr)
            · exact Or.inl ⟨rfl, Or.inr hv⟩
            · rcases e with ⟨eq, ek⟩; simp only at heq hk; cases he'
              simp only [SweepEventKind.bisector.injEq] at hk
              rcases hk with ⟨rfl, rfl⟩
              exact Or.inl ⟨heq.symm, Or.inl ⟨rfl, rfl⟩⟩
            · exact Or.inr hr
    · have hlt : cur.q < e.q := lt_of_le_of_ne he_ge (Ne.symm heq)
      have hsing_q : (singletonBatch e).q = e.q := by
        cases hk : e.kind <;> simp [singletonBatch, addToBatch, hk]
      have hsing_sz : (singletonBatch e).size = 1 := by
        cases hk : e.kind <;> simp [singletonBatch, addToBatch, EventBatch.size, hk]
      have hrec := ih (singletonBatch e) (fun x hx ↦ by rw [hsing_q]; exact he_rest x hx) hrest_sort
      dsimp only at hrec ⊢
      simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
        List.length_cons, List.map_cons, List.sum_cons, List.pairwise_cons, List.mem_cons]
      refine ⟨by omega, by omega, by rw [hrec.2.2.1, hsing_sz]; omega,
        ⟨fun b hb ↦ lt_of_lt_of_le hlt (hsing_q ▸ hrec.2.2.2.2.1 b hb), hrec.2.2.2.1⟩,
        fun b hb ↦ by
          rcases hb with rfl | hb'
          · exact le_rfl
          · exact le_of_lt (lt_of_lt_of_le hlt (hsing_q ▸ hrec.2.2.2.2.1 b hb')),
        fun b hb ↦ by
          rcases hb with rfl | hb'
          · exact Or.inl rfl
          · rcases hrec.2.2.2.2.2.1 b hb' with h | ⟨x, hx, hxq⟩
            · exact Or.inr ⟨e, Or.inl rfl, hsing_q ▸ h.symm⟩
            · exact Or.inr ⟨x, Or.inr hx, hxq⟩, ?_, ?_, ?_⟩
      · intro q v
        constructor
        · rintro ⟨b, rfl | hb, rfl, hv⟩
          · exact Or.inl ⟨rfl, hv⟩
          · rcases (hrec.2.2.2.2.2.2.1 b.q v).mp ⟨b, hb, rfl, hv⟩ with ⟨hq, hv'⟩ | hr
            · rw [hsing_q] at hq
              cases hk : e.kind <;>
                simp only [singletonBatch, addToBatch, hk, List.not_mem_nil,
                  List.mem_singleton] at hv'
              subst hv'
              exact Or.inr (Or.inl (by
                rcases e with ⟨eq, ek⟩; simp only at hq hk; subst hq hk; rfl))
            · exact Or.inr (Or.inr hr)
        · rintro (⟨rfl, hv⟩ | he' | hr)
          · exact ⟨cur, Or.inl rfl, rfl, hv⟩
          · have hmem : (singletonBatch e).q = q ∧ v ∈ (singletonBatch e).app := by
              rw [hsing_q]; cases he'; simp [singletonBatch, addToBatch]
            obtain ⟨b, hb, h1, h2⟩ := (hrec.2.2.2.2.2.2.1 q v).mpr (Or.inl hmem)
            exact ⟨b, Or.inr hb, h1, h2⟩
          · obtain ⟨b, hb, h1, h2⟩ := (hrec.2.2.2.2.2.2.1 q v).mpr (Or.inr hr)
            exact ⟨b, Or.inr hb, h1, h2⟩
      · intro q v
        constructor
        · rintro ⟨b, rfl | hb, rfl, hv⟩
          · exact Or.inl ⟨rfl, hv⟩
          · rcases (hrec.2.2.2.2.2.2.2.1 b.q v).mp ⟨b, hb, rfl, hv⟩ with ⟨hq, hv'⟩ | hr
            · rw [hsing_q] at hq
              cases hk : e.kind <;>
                simp only [singletonBatch, addToBatch, hk, List.not_mem_nil,
                  List.mem_singleton] at hv'
              subst hv'
              exact Or.inr (Or.inl (by
                rcases e with ⟨eq, ek⟩; simp only at hq hk; subst hq hk; rfl))
            · exact Or.inr (Or.inr hr)
        · rintro (⟨rfl, hv⟩ | he' | hr)
          · exact ⟨cur, Or.inl rfl, rfl, hv⟩
          · have hmem : (singletonBatch e).q = q ∧ v ∈ (singletonBatch e).dis := by
              rw [hsing_q]; cases he'; simp [singletonBatch, addToBatch]
            obtain ⟨b, hb, h1, h2⟩ := (hrec.2.2.2.2.2.2.2.1 q v).mpr (Or.inl hmem)
            exact ⟨b, Or.inr hb, h1, h2⟩
          · obtain ⟨b, hb, h1, h2⟩ := (hrec.2.2.2.2.2.2.2.1 q v).mpr (Or.inr hr)
            exact ⟨b, Or.inr hb, h1, h2⟩
      · intro q i j
        constructor
        · rintro ⟨b, rfl | hb, rfl, hv⟩
          · exact Or.inl ⟨rfl, hv⟩
          · rcases (hrec.2.2.2.2.2.2.2.2 b.q i j).mp ⟨b, hb, rfl, hv⟩ with ⟨hq, hv'⟩ | hr
            · rw [hsing_q] at hq
              cases hk : e.kind <;>
                simp only [singletonBatch, addToBatch, hk, List.not_mem_nil,
                  List.mem_singleton, Prod.mk.injEq] at hv'
              rcases hv' with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl (by
                rcases e with ⟨eq, ek⟩; simp only at hq hk; subst hq hk; rfl))
            · exact Or.inr (Or.inr hr)
        · rintro (⟨rfl, hv⟩ | he' | hr)
          · exact ⟨cur, Or.inl rfl, rfl, hv⟩
          · have hmem : (singletonBatch e).q = q ∧ (i, j) ∈ (singletonBatch e).swaps := by
              rw [hsing_q]; cases he'; simp [singletonBatch, addToBatch]
            obtain ⟨b, hb, h1, h2⟩ := (hrec.2.2.2.2.2.2.2.2 q i j).mpr (Or.inl hmem)
            exact ⟨b, Or.inr hb, h1, h2⟩
          · obtain ⟨b, hb, h1, h2⟩ := (hrec.2.2.2.2.2.2.2.2 q i j).mpr (Or.inr hr)
            exact ⟨b, Or.inr hb, h1, h2⟩

end SweepEvents

namespace Terrain

variable {n : ℕ}

/-- Complexity upper bound `k_c ≤ n + m * n ≤ 2 * n^2` ensuring `⌈log₂ |E|⌉ = O(log n)`. -/
theorem colVisComplexity_le_sq (T : Terrain n) (P : Finset (Fin n)) :
    T.colVisComplexity P ≤ n + P.card * n := by
  classical
  have hedge_bp : ∀ (i : Fin n) (k : Fin (n - 1)), ∃ S : Set ℝ, S.Subsingleton ∧
      ∀ q ∈ Set.Ioo (T.x ⟨k.1, by have := T.hn; omega⟩) (T.x ⟨k.1 + 1, by have := T.hn; omega⟩),
        q ∉ S → ∃ δ > 0, ∀ t₁ ∈ Set.Ioo (q - δ) (q + δ), ∀ t₂ ∈ Set.Ioo (q - δ) (q + δ),
          T.Visible (T.x i) t₁ ↔ T.Visible (T.x i) t₂ := by
    intro i k
    have hk : k.1 + 1 < n := by have := T.hn; omega
    set xk := T.x ⟨k.1, by omega⟩
    set xk1 := T.x ⟨k.1 + 1, hk⟩
    by_cases h1 : i.1 < k.1
    · rcases T.visible_on_open_edge_right hk h1 with hemp | hfull | ⟨a, ha, hico⟩
      · refine ⟨∅, Set.subsingleton_empty, fun q hq _ ↦
          ⟨min (q - xk) (xk1 - q), lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2),
            fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
        have h1' : t₁ ∈ Set.Ioo xk xk1 :=
          ⟨by linarith [ht₁.1, min_le_left (q - xk) (xk1 - q)],
           by linarith [ht₁.2, min_le_right (q - xk) (xk1 - q)]⟩
        have h2' : t₂ ∈ Set.Ioo xk xk1 :=
          ⟨by linarith [ht₂.1, min_le_left (q - xk) (xk1 - q)],
           by linarith [ht₂.2, min_le_right (q - xk) (xk1 - q)]⟩
        exact iff_of_false (fun h ↦ by have : t₁ ∈ (∅ : Set ℝ) := hemp ▸ ⟨h1', h⟩; exact this)
          (fun h ↦ by have : t₂ ∈ (∅ : Set ℝ) := hemp ▸ ⟨h2', h⟩; exact this)
      · refine ⟨∅, Set.subsingleton_empty, fun q hq _ ↦
          ⟨min (q - xk) (xk1 - q), lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2),
            fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
        have h1' : t₁ ∈ Set.Ioo xk xk1 :=
          ⟨by linarith [ht₁.1, min_le_left (q - xk) (xk1 - q)],
           by linarith [ht₁.2, min_le_right (q - xk) (xk1 - q)]⟩
        have h2' : t₂ ∈ Set.Ioo xk xk1 :=
          ⟨by linarith [ht₂.1, min_le_left (q - xk) (xk1 - q)],
           by linarith [ht₂.2, min_le_right (q - xk) (xk1 - q)]⟩
        exact iff_of_true (by rw [← hfull] at h1'; exact h1'.2)
          (by rw [← hfull] at h2'; exact h2'.2)
      · refine ⟨{a}, Set.subsingleton_singleton, fun q hq hne ↦ ?_⟩
        rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp hne) with hqa | haq
        · refine ⟨min (q - xk) (a - q), lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hqa),
            fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
          have h1' : t₁ ∈ Set.Ioo xk a :=
            ⟨by linarith [ht₁.1, min_le_left (q - xk) (a - q)],
             by linarith [ht₁.2, min_le_right (q - xk) (a - q)]⟩
          have h2' : t₂ ∈ Set.Ioo xk a :=
            ⟨by linarith [ht₂.1, min_le_left (q - xk) (a - q)],
             by linarith [ht₂.2, min_le_right (q - xk) (a - q)]⟩
          exact iff_of_false
            (fun h ↦ by have : t₁ ∈ Set.Ico a xk1 :=
              hico ▸ ⟨⟨h1'.1, lt_trans h1'.2 ha.2⟩, h⟩; linarith [this.1, h1'.2])
            (fun h ↦ by have : t₂ ∈ Set.Ico a xk1 :=
              hico ▸ ⟨⟨h2'.1, lt_trans h2'.2 ha.2⟩, h⟩; linarith [this.1, h2'.2])
        · refine ⟨min (q - a) (xk1 - q), lt_min (sub_pos.mpr haq) (sub_pos.mpr hq.2),
            fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
          have h1' : t₁ ∈ Set.Ico a xk1 :=
            ⟨by linarith [ht₁.1, min_le_left (q - a) (xk1 - q)],
             by linarith [ht₁.2, min_le_right (q - a) (xk1 - q)]⟩
          have h2' : t₂ ∈ Set.Ico a xk1 :=
            ⟨by linarith [ht₂.1, min_le_left (q - a) (xk1 - q)],
             by linarith [ht₂.2, min_le_right (q - a) (xk1 - q)]⟩
          exact iff_of_true (by rw [← hico] at h1'; exact h1'.2)
            (by rw [← hico] at h2'; exact h2'.2)
    · by_cases h2 : k.1 + 1 < i.1
      · rcases T.visible_on_open_edge_left hk h2 with hemp | hfull | ⟨b, hb, hioc⟩
        · refine ⟨∅, Set.subsingleton_empty, fun q hq _ ↦
            ⟨min (q - xk) (xk1 - q), lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2),
              fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
          have h1' : t₁ ∈ Set.Ioo xk xk1 :=
            ⟨by linarith [ht₁.1, min_le_left (q - xk) (xk1 - q)],
             by linarith [ht₁.2, min_le_right (q - xk) (xk1 - q)]⟩
          have h2' : t₂ ∈ Set.Ioo xk xk1 :=
            ⟨by linarith [ht₂.1, min_le_left (q - xk) (xk1 - q)],
             by linarith [ht₂.2, min_le_right (q - xk) (xk1 - q)]⟩
          exact iff_of_false (fun h ↦ by have : t₁ ∈ (∅ : Set ℝ) := hemp ▸ ⟨h1', h⟩; exact this)
            (fun h ↦ by have : t₂ ∈ (∅ : Set ℝ) := hemp ▸ ⟨h2', h⟩; exact this)
        · refine ⟨∅, Set.subsingleton_empty, fun q hq _ ↦
            ⟨min (q - xk) (xk1 - q), lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2),
              fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
          have h1' : t₁ ∈ Set.Ioo xk xk1 :=
            ⟨by linarith [ht₁.1, min_le_left (q - xk) (xk1 - q)],
             by linarith [ht₁.2, min_le_right (q - xk) (xk1 - q)]⟩
          have h2' : t₂ ∈ Set.Ioo xk xk1 :=
            ⟨by linarith [ht₂.1, min_le_left (q - xk) (xk1 - q)],
             by linarith [ht₂.2, min_le_right (q - xk) (xk1 - q)]⟩
          exact iff_of_true (by rw [← hfull] at h1'; exact h1'.2)
            (by rw [← hfull] at h2'; exact h2'.2)
        · refine ⟨{b}, Set.subsingleton_singleton, fun q hq hne ↦ ?_⟩
          rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp hne) with hqb | hbq
          · refine ⟨min (q - xk) (b - q), lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hqb),
              fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
            have h1' : t₁ ∈ Set.Ioc xk b :=
              ⟨by linarith [ht₁.1, min_le_left (q - xk) (b - q)],
               by linarith [ht₁.2, min_le_right (q - xk) (b - q)]⟩
            have h2' : t₂ ∈ Set.Ioc xk b :=
              ⟨by linarith [ht₂.1, min_le_left (q - xk) (b - q)],
               by linarith [ht₂.2, min_le_right (q - xk) (b - q)]⟩
            exact iff_of_true (by rw [← hioc] at h1'; exact h1'.2)
              (by rw [← hioc] at h2'; exact h2'.2)
          · refine ⟨min (q - b) (xk1 - q), lt_min (sub_pos.mpr hbq) (sub_pos.mpr hq.2),
              fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
            have h1' : t₁ ∈ Set.Ioo b xk1 :=
              ⟨by linarith [ht₁.1, min_le_left (q - b) (xk1 - q)],
               by linarith [ht₁.2, min_le_right (q - b) (xk1 - q)]⟩
            have h2' : t₂ ∈ Set.Ioo b xk1 :=
              ⟨by linarith [ht₂.1, min_le_left (q - b) (xk1 - q)],
               by linarith [ht₂.2, min_le_right (q - b) (xk1 - q)]⟩
            exact iff_of_false
              (fun h ↦ by have : t₁ ∈ Set.Ioc xk b :=
                hioc ▸ ⟨⟨lt_trans hb.1 h1'.1, h1'.2⟩, h⟩; linarith [this.2, h1'.1])
              (fun h ↦ by have : t₂ ∈ Set.Ioc xk b :=
                hioc ▸ ⟨⟨lt_trans hb.1 h2'.1, h2'.2⟩, h⟩; linarith [this.2, h2'.1])
      · have hfull := T.visible_on_open_edge_incident (i := i) hk (by omega)
        refine ⟨∅, Set.subsingleton_empty, fun q hq _ ↦
          ⟨min (q - xk) (xk1 - q), lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2),
            fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
        have h1' : t₁ ∈ Set.Ioo xk xk1 :=
          ⟨by linarith [ht₁.1, min_le_left (q - xk) (xk1 - q)],
           by linarith [ht₁.2, min_le_right (q - xk) (xk1 - q)]⟩
        have h2' : t₂ ∈ Set.Ioo xk xk1 :=
          ⟨by linarith [ht₂.1, min_le_left (q - xk) (xk1 - q)],
           by linarith [ht₂.2, min_le_right (q - xk) (xk1 - q)]⟩
        exact iff_of_true (by rw [← hfull] at h1'; exact h1'.2)
          (by rw [← hfull] at h2'; exact h2'.2)
  choose bp hbp_sub hbp_loc using hedge_bp
  set B : Set ℝ := ⋃ p ∈ (P ×ˢ (Finset.univ : Finset (Fin (n - 1)))), bp p.1 p.2
  have hB_fin : B.Finite := (Finset.finite_toSet _).biUnion fun p _ ↦ (hbp_sub p.1 p.2).finite
  have hsub : T.vertexXs ∪ T.colVisEvents P ⊆ T.vertexXs ∪ B := by
    rintro q (hv | he)
    · exact Or.inl hv
    · by_cases hqv : q ∈ T.vertexXs
      · exact Or.inl hqv
      · right
        rw [T.mem_colVisEvents_iff, T.isMapEvent_iff] at he
        obtain ⟨k, hk1, hk2⟩ := T.exists_edge_of_mem_domain (T.openDomain_subset_domain he.1)
        have hlo : T.x ⟨k.1, by have := T.hn; omega⟩ < q := lt_of_le_of_ne hk1 fun h ↦
          hqv (T.mem_vertexXs_iff.mpr ⟨⟨k.1, by have := T.hn; omega⟩, h⟩)
        have hhi : q < T.x ⟨k.1 + 1, by have := T.hn; omega⟩ := lt_of_le_of_ne hk2 fun h ↦
          hqv (T.mem_vertexXs_iff.mpr ⟨⟨k.1 + 1, by have := T.hn; omega⟩, h.symm⟩)
        by_contra hnotB
        have hall : ∀ i ∈ P, ∃ δ > 0, ∀ t₁ ∈ Set.Ioo (q - δ) (q + δ),
            ∀ t₂ ∈ Set.Ioo (q - δ) (q + δ), T.Visible (T.x i) t₁ ↔ T.Visible (T.x i) t₂ := by
          intro i hiP
          refine hbp_loc i k q ⟨hlo, hhi⟩ fun hmem ↦ hnotB ?_
          exact Set.mem_biUnion (x := (i, k))
            (Finset.mem_product.mpr ⟨hiP, Finset.mem_univ k⟩) hmem
        choose δ hδ_pos hδ_eq using fun i : P ↦ hall i.1 i.2
        have hex : ∃ ε > 0, ∀ i : P, ε ≤ δ i := by
          by_cases hne : P.Nonempty
          · have hne' : (Finset.univ : Finset P).Nonempty :=
              ⟨⟨hne.choose, hne.choose_spec⟩, Finset.mem_univ _⟩
            exact ⟨Finset.univ.inf' hne' δ, (Finset.lt_inf'_iff hne').mpr fun i _ ↦ hδ_pos i,
              fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
          · exact ⟨1, zero_lt_one, fun i ↦ absurd ⟨i.1, i.2⟩ hne⟩
        obtain ⟨ε, hε, hε_le⟩ := hex
        obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hdiff⟩ := he.2 ε hε
        apply hdiff; ext i; simp only [T.mem_visibleFinset]
        constructor
        · rintro ⟨hiP, hv⟩
          exact ⟨hiP, (hδ_eq ⟨i, hiP⟩ t₁
            ⟨by linarith [ht₁.1, hε_le ⟨i, hiP⟩], by linarith [ht₁.2, hε_le ⟨i, hiP⟩]⟩
            t₂ ⟨by linarith [ht₂.1, hε_le ⟨i, hiP⟩], by linarith [ht₂.2, hε_le ⟨i, hiP⟩]⟩).mp hv⟩
        · rintro ⟨hiP, hv⟩
          exact ⟨hiP, (hδ_eq ⟨i, hiP⟩ t₁
            ⟨by linarith [ht₁.1, hε_le ⟨i, hiP⟩], by linarith [ht₁.2, hε_le ⟨i, hiP⟩]⟩
            t₂ ⟨by linarith [ht₂.1, hε_le ⟨i, hiP⟩], by linarith [ht₂.2, hε_le ⟨i, hiP⟩]⟩).mpr hv⟩
  have hB_card : B.ncard ≤ P.card * n := by
    have h1_gen : ∀ S : Finset (Fin n × Fin (n - 1)),
        (⋃ p ∈ S, bp p.1 p.2).ncard ≤ ∑ p ∈ S, (bp p.1 p.2).ncard := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        have hbi : (⋃ p ∈ insert a s, bp p.1 p.2) = bp a.1 a.2 ∪ ⋃ p ∈ s, bp p.1 p.2 := by
          ext x; simp
        rw [hbi, Finset.sum_insert ha]
        calc (bp a.1 a.2 ∪ ⋃ p ∈ s, bp p.1 p.2).ncard
            ≤ (bp a.1 a.2).ncard + (⋃ p ∈ s, bp p.1 p.2).ncard := Set.ncard_union_le _ _
          _ ≤ (bp a.1 a.2).ncard + ∑ p ∈ s, (bp p.1 p.2).ncard := Nat.add_le_add_left ih _
    have h1 : B.ncard ≤
        ∑ p ∈ (P ×ˢ (Finset.univ : Finset (Fin (n - 1)))), (bp p.1 p.2).ncard :=
      h1_gen (P ×ˢ (Finset.univ : Finset (Fin (n - 1))))
    have h2 : ∑ p ∈ (P ×ˢ (Finset.univ : Finset (Fin (n - 1)))), (bp p.1 p.2).ncard ≤
        ∑ _p ∈ (P ×ˢ (Finset.univ : Finset (Fin (n - 1)))), 1 :=
      Finset.sum_le_sum fun p _ ↦ ncard_le_one_of_subsingleton (hbp_sub p.1 p.2)
    have h3 : (P ×ˢ (Finset.univ : Finset (Fin (n - 1)))).card = P.card * (n - 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, h3] at h2
    have h4 : P.card * (n - 1) ≤ P.card * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
    omega
  rw [T.colVisComplexity_eq]
  calc (T.vertexXs ∪ T.colVisEvents P).ncard
      ≤ (T.vertexXs ∪ B).ncard := Set.ncard_le_ncard hsub (T.vertexXs_finite.union hB_fin)
    _ ≤ T.vertexXs.ncard + B.ncard := Set.ncard_union_le _ _
    _ = n + B.ncard := by rw [T.vertexXs_ncard]
    _ ≤ n + P.card * n := by omega

/-- Convert `VisTransition`s and bisector candidates (filtered to `T.openDomain`) into sorted,
grouped `EventBatch`es via `TimeM.mergeSort` in `O(L log L)` time. -/
noncomputable def sortAndGroupEvents (T : Terrain n) (evs : List (VisTransition n))
    (cands : List (ℝ × Fin n × Fin n)) : TimeM ℕ (List (EventBatch n)) :=
  TimeM.tick (evs.length + cands.length + 1) >>= fun _ ↦
    let evs1 : List (SweepEvent n) :=
      evs.filterMap fun e ↦ by
        classical
        exact if T.xMin < e.q ∧ e.q < T.xMax then
          some { q := e.q, kind := if e.isAppear then .appear e.vp else .disappear e.vp }
        else none
    let evs2 : List (SweepEvent n) :=
      cands.filterMap fun c ↦ by
        classical
        exact if T.xMin < c.1 ∧ c.1 < T.xMax then
          some { q := c.1, kind := .bisector c.2.1 c.2.2 }
        else none
    TimeM.mergeSort (evs1 ++ evs2) >>= fun sorted ↦
      groupSortedEvents sorted

theorem sortAndGroupEvents_spec (T : Terrain n) (evs : List (VisTransition n))
    (cands : List (ℝ × Fin n × Fin n)) :
    let L := evs.length + cands.length
    let res := T.sortAndGroupEvents evs cands
    res.time ≤ L * Nat.clog 2 L + 2 * L + 2 ∧
    res.ret.length ≤ L ∧
    (res.ret.map EventBatch.size).sum ≤ L ∧
    res.ret.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) ∧
    (∀ b ∈ res.ret, b.q ∈ T.openDomain) ∧
    (∀ q v, (∃ b ∈ res.ret, b.q = q ∧ v ∈ b.app) ↔
      q ∈ T.openDomain ∧ { q := q, vp := v, isAppear := true } ∈ evs) ∧
    (∀ q v, (∃ b ∈ res.ret, b.q = q ∧ v ∈ b.dis) ↔
      q ∈ T.openDomain ∧ { q := q, vp := v, isAppear := false } ∈ evs) ∧
    (∀ q i j, (∃ b ∈ res.ret, b.q = q ∧ (i, j) ∈ b.swaps) ↔
      q ∈ T.openDomain ∧ (q, i, j) ∈ cands) := by
  classical
  set evs1 : List (SweepEvent n) :=
    evs.filterMap fun e ↦
      if T.xMin < e.q ∧ e.q < T.xMax then
        some { q := e.q, kind := if e.isAppear then .appear e.vp else .disappear e.vp }
      else none
  set evs2 : List (SweepEvent n) :=
    cands.filterMap fun c ↦
      if T.xMin < c.1 ∧ c.1 < T.xMax then
        some { q := c.1, kind := .bisector c.2.1 c.2.2 }
      else none
  set allEvs := evs1 ++ evs2
  have hall_len : allEvs.length ≤ evs.length + cands.length := by
    simp only [allEvs, evs1, evs2, List.length_append]
    exact Nat.add_le_add (List.length_filterMap_le ..) (List.length_filterMap_le ..)
  have hmem_all_open : ∀ e ∈ allEvs, e.q ∈ T.openDomain := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨e', _, he'⟩ := List.mem_filterMap.mp h1
      by_cases hdom : T.xMin < e'.q ∧ e'.q < T.xMax
      · simp only [hdom, and_self, ↓reduceIte, Option.some.injEq] at he'
        cases he'; exact T.mem_openDomain_iff.mpr hdom
      · simp only [hdom, ↓reduceIte, reduceCtorEq] at he'
    · obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp h2
      split_ifs at hc with hdom
      cases hc; exact T.mem_openDomain_iff.mpr hdom
  have hmem_app : ∀ q v, ({ q := q, kind := .appear v } : SweepEvent n) ∈ allEvs ↔
      q ∈ T.openDomain ∧ { q := q, vp := v, isAppear := true } ∈ evs := by
    intro q v
    simp only [allEvs, evs1, evs2, List.mem_append, List.mem_filterMap, T.mem_openDomain_iff]
    constructor
    · rintro (⟨e, he, h⟩ | ⟨c, _, h⟩)
      · split_ifs at h with hdom ha
        · cases h; rcases e with ⟨eq, evp, ea⟩; simp only at ha; subst ha; exact ⟨hdom, he⟩
        · cases h
      · split_ifs at h with hdom; cases h
    · rintro ⟨hdom, he⟩
      exact Or.inl ⟨_, he, by simp [hdom]⟩
  have hmem_dis : ∀ q v, ({ q := q, kind := .disappear v } : SweepEvent n) ∈ allEvs ↔
      q ∈ T.openDomain ∧ { q := q, vp := v, isAppear := false } ∈ evs := by
    intro q v
    simp only [allEvs, evs1, evs2, List.mem_append, List.mem_filterMap, T.mem_openDomain_iff]
    constructor
    · rintro (⟨e, he, h⟩ | ⟨c, _, h⟩)
      · split_ifs at h with hdom ha
        · cases h
        · cases h; rcases e with ⟨eq, evp, ea⟩
          have ha' : ea = false := Bool.eq_false_iff.mpr ha
          subst ha'; exact ⟨hdom, he⟩
      · split_ifs at h with hdom; cases h
    · rintro ⟨hdom, he⟩
      exact Or.inl ⟨_, he, by simp [hdom]⟩
  have hmem_bis : ∀ q i j, ({ q := q, kind := .bisector i j } : SweepEvent n) ∈ allEvs ↔
      q ∈ T.openDomain ∧ (q, i, j) ∈ cands := by
    intro q i j
    simp only [allEvs, evs1, evs2, List.mem_append, List.mem_filterMap, T.mem_openDomain_iff]
    constructor
    · rintro (⟨e, _, h⟩ | ⟨c, hc, h⟩)
      · split_ifs at h with hdom ha <;> cases h
      · split_ifs at h with hdom; cases h; exact ⟨hdom, hc⟩
    · rintro ⟨hdom, hc⟩
      exact Or.inr ⟨(q, i, j), hc, by simp [hdom]⟩
  have hms_t := TimeM.mergeSort_time allEvs
  have hms_s := TimeM.mergeSort_sorted allEvs
  have hms_p := TimeM.mergeSort_perm allEvs
  have hms_len := TimeM.mergeSort_same_length allEvs
  dsimp only at hms_t
  have hclog_le : Nat.clog 2 allEvs.length ≤ Nat.clog 2 (evs.length + cands.length) :=
    Nat.clog_mono_right 2 hall_len
  have hmul_le : allEvs.length * Nat.clog 2 allEvs.length ≤
      (evs.length + cands.length) * Nat.clog 2 (evs.length + cands.length) :=
    Nat.mul_le_mul hall_len hclog_le
  have hq_sort : (TimeM.mergeSort allEvs).ret.Pairwise (fun a b ↦ a.q ≤ b.q) :=
    hms_s.imp fun h ↦ sweepEvent_q_le_of_le h
  unfold sortAndGroupEvents
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
  change (evs.length + cands.length + 1 + ((TimeM.mergeSort allEvs).time +
    (groupSortedEvents (TimeM.mergeSort allEvs).ret).time)) ≤ _ ∧ _
  cases hsr : (TimeM.mergeSort allEvs).ret with
  | nil =>
    have hall_nil : allEvs = [] := (List.Perm.nil_eq (hsr ▸ hms_p)).symm
    simp only [groupSortedEvents, TimeM.time_pure, TimeM.ret_pure, List.length_nil, Nat.zero_le,
      List.map_nil, List.sum_nil, List.Pairwise.nil, List.not_mem_nil, false_and, exists_false,
      false_iff, false_imp_iff, implies_true, true_and]
    refine ⟨by omega, fun q v h ↦ ?_, fun q v h ↦ ?_, fun q i j h ↦ ?_⟩
    · have := (hmem_app q v).mpr h; rw [hall_nil] at this; simp at this
    · have := (hmem_dis q v).mpr h; rw [hall_nil] at this; simp at this
    · have := (hmem_bis q i j).mpr h; rw [hall_nil] at this; simp at this
  | cons e0 rest =>
    rw [hsr] at hq_sort hms_p hms_len
    obtain ⟨he0_rest, hrest_sort⟩ := List.pairwise_cons.mp hq_sort
    have hsing_q : (singletonBatch e0).q = e0.q := by
      cases hk : e0.kind <;> simp [singletonBatch, addToBatch, hk]
    have hsing_sz : (singletonBatch e0).size = 1 := by
      cases hk : e0.kind <;> simp [singletonBatch, addToBatch, EventBatch.size, hk]
    have hgrp := groupSortedAux_spec (singletonBatch e0) rest
      (fun x hx ↦ by rw [hsing_q]; exact he0_rest x hx) hrest_sort
    dsimp only at hgrp
    simp only [groupSortedEvents, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
    have hlen_sr : rest.length + 1 = allEvs.length := by simpa using hms_len
    refine ⟨by omega, by omega, by rw [hgrp.2.2.1, hsing_sz]; omega, hgrp.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases hgrp.2.2.2.2.2.1 b hb with h | ⟨x, hx, hxq⟩
      · rw [h, hsing_q]
        exact hmem_all_open e0 (hms_p.subset (List.mem_cons_self ..))
      · rw [← hxq]
        exact hmem_all_open x (hms_p.subset (List.mem_cons_of_mem e0 hx))
    · intro q v
      rw [hgrp.2.2.2.2.2.2.1 q v, hsing_q, ← hmem_app q v, ← hms_p.mem_iff, List.mem_cons]
      cases hk : e0.kind with
      | appear w =>
        simp only [singletonBatch, addToBatch, hk, List.mem_singleton]
        constructor
        · rintro (⟨rfl, rfl⟩ | h)
          · exact Or.inl (by rcases e0 with ⟨eq, ek⟩; simp only at hk; subst hk; rfl)
          · exact Or.inr h
        · rintro (he | h)
          · rcases e0 with ⟨eq, ek⟩; cases he; simp only [SweepEventKind.appear.injEq] at hk
            exact Or.inl ⟨rfl, hk⟩
          · exact Or.inr h
      | disappear w =>
        simp only [singletonBatch, addToBatch, hk, List.not_mem_nil, and_false, false_or]
        exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ by rcases e0 with ⟨_, _⟩; cases he; simp at hk) id⟩
      | bisector a b =>
        simp only [singletonBatch, addToBatch, hk, List.not_mem_nil, and_false, false_or]
        exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ by rcases e0 with ⟨_, _⟩; cases he; simp at hk) id⟩
    · intro q v
      rw [hgrp.2.2.2.2.2.2.2.1 q v, hsing_q, ← hmem_dis q v, ← hms_p.mem_iff, List.mem_cons]
      cases hk : e0.kind with
      | appear w =>
        simp only [singletonBatch, addToBatch, hk, List.not_mem_nil, and_false, false_or]
        exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ by rcases e0 with ⟨_, _⟩; cases he; simp at hk) id⟩
      | disappear w =>
        simp only [singletonBatch, addToBatch, hk, List.mem_singleton]
        constructor
        · rintro (⟨rfl, rfl⟩ | h)
          · exact Or.inl (by rcases e0 with ⟨eq, ek⟩; simp only at hk; subst hk; rfl)
          · exact Or.inr h
        · rintro (he | h)
          · rcases e0 with ⟨eq, ek⟩; cases he; simp only [SweepEventKind.disappear.injEq] at hk
            exact Or.inl ⟨rfl, hk⟩
          · exact Or.inr h
      | bisector a b =>
        simp only [singletonBatch, addToBatch, hk, List.not_mem_nil, and_false, false_or]
        exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ by rcases e0 with ⟨_, _⟩; cases he; simp at hk) id⟩
    · intro q i j
      rw [hgrp.2.2.2.2.2.2.2.2 q i j, hsing_q, ← hmem_bis q i j, ← hms_p.mem_iff, List.mem_cons]
      cases hk : e0.kind with
      | appear w =>
        simp only [singletonBatch, addToBatch, hk, List.not_mem_nil, and_false, false_or]
        exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ by rcases e0 with ⟨_, _⟩; cases he; simp at hk) id⟩
      | disappear w =>
        simp only [singletonBatch, addToBatch, hk, List.not_mem_nil, and_false, false_or]
        exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ by rcases e0 with ⟨_, _⟩; cases he; simp at hk) id⟩
      | bisector a b =>
        simp only [singletonBatch, addToBatch, hk, List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl, rfl⟩ | h)
          · exact Or.inl (by rcases e0 with ⟨eq, ek⟩; simp only at hk; subst hk; rfl)
          · exact Or.inr h
        · rintro (he | h)
          · rcases e0 with ⟨eq, ek⟩; cases he; simp only [SweepEventKind.bisector.injEq] at hk
            exact Or.inl ⟨rfl, hk.1, hk.2⟩
          · exact Or.inr h

/-- Sort and group `VisTransition`s and bisector candidates in `TimeSpaceM`, accounting for the
`O(L)` intermediate event buffers, `TimeM.mergeSort` scratch space, and grouped `EventBatch` output
footprint. -/
noncomputable def sortAndGroupEventsS (T : Terrain n) (evs : List (VisTransition n))
    (cands : List (ℝ × Fin n × Fin n)) : TimeSpaceM (List (EventBatch n)) :=
  let res := T.sortAndGroupEvents evs cands
  let L := evs.length + cands.length
  let outSz := (res.ret.map EventBatch.size).sum + res.ret.length
  TimeSpaceM.tick res.time >>= fun _ ↦
    TimeSpaceM.alloc (3 * L + outSz) >>= fun _ ↦
      TimeSpaceM.free (3 * L) >>= fun _ ↦
        pure res.ret

theorem sortAndGroupEventsS_spec (T : Terrain n) (evs : List (VisTransition n))
    (cands : List (ℝ × Fin n × Fin n)) :
    let L := evs.length + cands.length
    let res := T.sortAndGroupEventsS evs cands
    let outSz := (res.ret.map EventBatch.size).sum + res.ret.length
    res.time ≤ L * Nat.clog 2 L + 2 * L + 2 ∧
    res.ret.length ≤ L ∧
    (res.ret.map EventBatch.size).sum ≤ L ∧
    res.ret.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) ∧
    (∀ b ∈ res.ret, b.q ∈ T.openDomain) ∧
    (∀ q v, (∃ b ∈ res.ret, b.q = q ∧ v ∈ b.app) ↔
      q ∈ T.openDomain ∧ { q := q, vp := v, isAppear := true } ∈ evs) ∧
    (∀ q v, (∃ b ∈ res.ret, b.q = q ∧ v ∈ b.dis) ↔
      q ∈ T.openDomain ∧ { q := q, vp := v, isAppear := false } ∈ evs) ∧
    (∀ q i j, (∃ b ∈ res.ret, b.q = q ∧ (i, j) ∈ b.swaps) ↔
      q ∈ T.openDomain ∧ (q, i, j) ∈ cands) ∧
    ∀ cur, (res.heap cur).1 = cur + outSz ∧ (res.heap cur).2 ≤ cur + 5 * L := by
  have hsg := T.sortAndGroupEvents_spec evs cands
  refine ⟨hsg.1, hsg.2.1, hsg.2.2.1, hsg.2.2.2.1, hsg.2.2.2.2.1, hsg.2.2.2.2.2.1,
    hsg.2.2.2.2.2.2.1, hsg.2.2.2.2.2.2.2, fun cur ↦ ?_⟩
  simp only [sortAndGroupEventsS, TimeSpaceM.heap_bind, TimeSpaceM.heap_tick,
    TimeSpaceM.heap_alloc, TimeSpaceM.heap_free, TimeSpaceM.heap_pure, TimeSpaceM.ret_bind,
    TimeSpaceM.ret_pure]
  have h1 := hsg.2.1
  have h2 := hsg.2.2.1
  exact ⟨by omega, by omega⟩

theorem sortAndGroupEventsS_ret (T : Terrain n) (evs : List (VisTransition n))
    (cands : List (ℝ × Fin n × Fin n)) :
    (T.sortAndGroupEventsS evs cands).ret = (T.sortAndGroupEvents evs cands).ret := by rfl

/-! ### Generic Distance-Keyed Sweep-Line Engine (`runVorVisSweep`) -/

/-- Exact contiguous non-empty open-interval decomposition of `[a, b]`. -/
@[expose] def IsContiguousDecomp {α : Type*} (a b : ℝ) : List (ℝ × ℝ × α) → Prop
  | [] => False
  | [(l, r, _)] => l = a ∧ l < r ∧ r = b
  | (l, r, _) :: rest => l = a ∧ l < r ∧ IsContiguousDecomp r b rest

theorem isContiguousDecomp_nil {α : Type*} (a b : ℝ) :
    IsContiguousDecomp a b ([] : List (ℝ × ℝ × α)) ↔ False := Iff.rfl

theorem isContiguousDecomp_singleton {α : Type*} (a b l r : ℝ) (v : α) :
    IsContiguousDecomp a b [(l, r, v)] ↔ l = a ∧ l < r ∧ r = b := Iff.rfl

/-- Generic metric-based Voronoi owner: `some i` iff `t ∈ metricVoronoiViewshed T P d i`. -/
noncomputable def metricVorVisOwner (T : Terrain n) (P : Finset (Fin n)) (d : Fin n → ℝ → ℝ)
    (t : ℝ) : Option (Fin n) := by
  classical
  exact if h : ∃ i, t ∈ T.metricVoronoiViewshed P d i then some h.choose else none

theorem metricVorVisOwner_eq_some_iff (T : Terrain n) {P : Finset (Fin n)} {d : Fin n → ℝ → ℝ}
    {t : ℝ} {i : Fin n} :
    T.metricVorVisOwner P d t = some i ↔ t ∈ T.metricVoronoiViewshed P d i := by
  classical
  constructor
  · intro h
    simp only [metricVorVisOwner] at h
    split_ifs at h with hex
    · cases h; exact hex.choose_spec
  · intro hi
    have hex : ∃ j, t ∈ T.metricVoronoiViewshed P d j := ⟨i, hi⟩
    simp only [metricVorVisOwner, hex, ↓reduceDIte, Option.some.injEq]
    by_contra hne
    have hch := T.mem_metricVoronoiViewshed_iff.mp hex.choose_spec
    have hi' := T.mem_metricVoronoiViewshed_iff.mp hi
    linarith [hch.2.2 i hi'.1 (Ne.symm hne) hi'.2.1, hi'.2.2 hex.choose hch.1 hne hch.2.1]

theorem metricVorVisOwner_euclidean (T : Terrain n) (P : Finset (Fin n)) (t : ℝ) :
    T.metricVorVisOwner P (fun i u ↦ dist (T.vertices i) (T.point u)) t = T.vorVisOwner P t := by
  cases ho : T.vorVisOwner P t with
  | none =>
    by_contra hne
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
    have h1 := T.mem_metricVoronoiViewshed_iff.mp (T.metricVorVisOwner_eq_some_iff.mp hi)
    have h2 : t ∈ T.voronoiViewshed P i := T.mem_voronoiViewshed_iff.mpr h1
    rw [T.vorVisOwner_eq_some_iff.mpr h2] at ho; cases ho
  | some i =>
    rw [T.metricVorVisOwner_eq_some_iff, T.mem_metricVoronoiViewshed_iff]
    exact T.mem_voronoiViewshed_iff.mp (T.vorVisOwner_eq_some_iff.mp ho)


/-- Exact open-interval visibility update across a single batch `b`. -/
@[expose] def BatchVisValid (T : Terrain n) (P : Finset (Fin n)) (batches : List (EventBatch n))
    (vInit : List (Fin n)) : Prop :=
  (∀ b ∈ batches, b.q ∈ T.openDomain) ∧
  batches.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) ∧
  -- Constant visibility on every open interval between consecutive batch coordinates
  (∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
    (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, T.visibleFinset P s = T.visibleFinset P t) ∧
  -- Initial interval `(xMin, qFirst)` matches `vInit.toFinset`
  (let qFirst := match batches with | [] => T.xMax | b :: _ => b.q
   T.visibleFinset P ((T.xMin + qFirst) / 2) = vInit.toFinset) ∧
  -- Across each batch `b`, visibility transitions exactly by `(- b.dis) ∪ b.app`
  (∀ (b : EventBatch n) (a c : ℝ),
    b ∈ batches → T.xMin ≤ a → a < b.q → b.q < c → c ≤ T.xMax →
    (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b.q) →
    (∀ bt ∈ batches, bt.q ∉ Set.Ioo b.q c) →
    T.visibleFinset P ((b.q + c) / 2) =
      (T.visibleFinset P ((a + b.q) / 2) \ b.dis.toFinset) ∪ b.app.toFinset)

/-- Exact distance-ordering assumptions on `d` across event-free intervals and batches. -/
@[expose] def MetricBatchValid (T : Terrain n) (P : Finset (Fin n)) (d : Fin n → ℝ → ℝ)
    (batches : List (EventBatch n)) : Prop :=
  -- Relative strict order of `d` is constant on every event-free open interval
  (∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
    (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b,
      ∀ i ∈ T.visibleFinset P s, ∀ j ∈ T.visibleFinset P s, i ≠ j →
        (d i s < d j s ↔ d i t < d j t)) ∧
  -- Across each batch `b`, unswapped pairs that stay visible keep their `distLinearOrder`
  (∀ (b : EventBatch n) (a c : ℝ),
    b ∈ batches → T.xMin ≤ a → a < b.q → b.q < c → c ≤ T.xMax →
    (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b.q) →
    (∀ bt ∈ batches, bt.q ∉ Set.Ioo b.q c) →
    ∀ i ∈ T.visibleFinset P ((a + b.q) / 2) \ b.dis.toFinset,
      ∀ j ∈ T.visibleFinset P ((a + b.q) / 2) \ b.dis.toFinset,
        (∀ p ∈ b.swaps, i ≠ p.1 ∧ i ≠ p.2) →
        (∀ p ∈ b.swaps, j ≠ p.1 ∧ j ≠ p.2) →
        (@LT.lt (Fin n) (distLinearOrder d ((a + b.q) / 2)).toLT i j) →
        (@LT.lt (Fin n) (distLinearOrder d ((b.q + c) / 2)).toLT i j))


/-- Helper establishing `BatchVisValid` from `computeColVis_spec` and `sortAndGroupEvents_spec`
(reused by Theorem 2, Theorem 3, and Theorem 4). -/
theorem batchVisValid_of_colVis (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (pList : List (Fin n)) (hnodup : pList.Nodup)
    (cands : List (ℝ × Fin n × Fin n)) :
    let cc := (T.computeColVis rs pList).ret
    let batches := (T.sortAndGroupEvents cc.2 cands).ret
    T.BatchVisValid pList.toFinset batches cc.1 := by
  set P := pList.toFinset
  have hcc := T.computeColVis_spec hntc hrs pList hnodup
  dsimp only at hcc
  set vInit := (T.computeColVis rs pList).ret.1
  set evs := (T.computeColVis rs pList).ret.2
  have hsg := T.sortAndGroupEvents_spec evs cands
  dsimp only at hsg
  set batches := (T.sortAndGroupEvents evs cands).ret
  -- Any event-free interval for `batches` is also event-free for `evs`
  have hno_evs : ∀ a b : ℝ, (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
      ∀ e ∈ evs, e.q ∉ Set.Ioo a b := by
    intro a b hno e he hmem
    have he_open := (hcc.2.2.2.2.2.1 e he).2
    cases ha : e.isAppear
    · obtain ⟨bt, hbt, hq, _⟩ := (hsg.2.2.2.2.2.2.1 e.q e.vp).mpr ⟨he_open, ha ▸ he⟩
      exact hno bt hbt (hq.symm ▸ hmem)
    · obtain ⟨bt, hbt, hq, _⟩ := (hsg.2.2.2.2.2.1 e.q e.vp).mpr ⟨he_open, ha ▸ he⟩
      exact hno bt hbt (hq.symm ▸ hmem)
  have hconst_v : ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
      ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, T.visibleFinset P s = T.visibleFinset P t :=
    fun a b ha hab hb hno ↦ hcc.2.2.2.2.2.2.2 a b ha hab hb (hno_evs a b hno)
  refine ⟨hsg.2.2.2.2.1, hsg.2.2.2.1, hconst_v, ?_, ?_⟩
  · -- Initial open interval `(xMin, qFirst)` matches `vInit.toFinset`
    set qFirst := match batches with | [] => T.xMax | b :: _ => b.q
    have hlt : T.xMin < qFirst := by
      cases hb0 : batches with
      | nil => simp only [qFirst, hb0]; exact T.xMin_lt_xMax
      | cons b _ =>
        simp only [qFirst, hb0]
        exact (T.mem_openDomain_iff.mp (hsg.2.2.2.2.1 b (hb0 ▸ List.mem_cons_self ..))).1
    have hle : qFirst ≤ T.xMax := by
      cases hb0 : batches with
      | nil => simp only [qFirst, hb0]; exact le_rfl
      | cons b _ =>
        simp only [qFirst, hb0]
        exact le_of_lt (T.mem_openDomain_iff.mp (hsg.2.2.2.2.1 b (hb0 ▸ List.mem_cons_self ..))).2
    have hno0 : ∀ bt ∈ batches, bt.q ∉ Set.Ioo T.xMin qFirst := by
      cases hb0 : batches with
      | nil => intro _ h; simp at h
      | cons b rest =>
        simp only [qFirst, hb0]
        intro bt hbt hmem
        rcases List.mem_cons.mp hbt with rfl | hrest
        · exact lt_irrefl _ hmem.2
        · have hpw := hsg.2.2.2.1; rw [hb0] at hpw
          have := (List.pairwise_cons.mp hpw).1 bt hrest; linarith [hmem.2]
    have hmid : (T.xMin + qFirst) / 2 ∈ Set.Ioo T.xMin qFirst := ⟨by linarith, by linarith⟩
    ext i
    change i ∈ T.visibleFinset P ((T.xMin + qFirst) / 2) ↔ i ∈ vInit.toFinset
    rw [T.mem_visibleFinset, List.mem_toFinset (l := vInit), hcc.2.2.2.2.1 i,
      T.visible_xMin_iff_right_nhd hntc i]
    constructor
    · rintro ⟨hiP, hv⟩
      refine ⟨hiP, qFirst - T.xMin, sub_pos.mpr hlt, fun t ht ↦ ?_⟩
      have ht' : t ∈ Set.Ioo T.xMin qFirst := ⟨ht.1, by linarith [ht.2]⟩
      have hEq := hconst_v T.xMin qFirst le_rfl hlt hle hno0 _ hmid t ht'
      have h1 : i ∈ T.visibleFinset P ((T.xMin + qFirst) / 2) := T.mem_visibleFinset.mpr ⟨hiP, hv⟩
      rw [hEq, T.mem_visibleFinset] at h1; exact h1.2
    · rintro ⟨hiP, δ, hδ, hall⟩
      set t := T.xMin + min (δ / 2) ((qFirst - T.xMin) / 2)
      have hpos : 0 < min (δ / 2) ((qFirst - T.xMin) / 2) :=
        lt_min (by positivity) (by linarith)
      have ht1 : t ∈ Set.Ioo T.xMin (T.xMin + δ) :=
        ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith [min_le_left (δ / 2) ((qFirst -
          T.xMin) / 2)]⟩
      have ht2 : t ∈ Set.Ioo T.xMin qFirst :=
        ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith [min_le_right (δ / 2) ((qFirst -
          T.xMin) / 2)]⟩
      have hEq := hconst_v T.xMin qFirst le_rfl hlt hle hno0 t ht2 _ hmid
      have h1 : i ∈ T.visibleFinset P t := T.mem_visibleFinset.mpr ⟨hiP, hall t ht1⟩
      rw [hEq, T.mem_visibleFinset] at h1; exact h1
  · -- Across each batch `b`, visibility updates by `(- b.dis) ∪ b.app`
    intro b a c hb ha hab hbc hc hnoL hnoR
    have hb_open : b.q ∈ T.openDomain := hsg.2.2.2.2.1 b hb
    have hb_uniq : ∀ b' ∈ batches, b'.q = b.q → b' = b := by
      intro b' hb' hq
      by_contra hne
      have hlt_or_gt := (List.pairwise_iff_getElem.mp hsg.2.2.2.1)
      obtain ⟨idx1, h1, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨idx2, h2, rfl⟩ := List.getElem_of_mem hb'
      rcases lt_trichotomy idx1 idx2 with hlt | rfl | hgt
      · linarith [hlt_or_gt idx1 idx2 h1 h2 hlt]
      · exact hne rfl
      · linarith [hlt_or_gt idx2 idx1 h2 h1 hgt]
    set tL := (a + b.q) / 2
    set tR := (b.q + c) / 2
    have htL : tL ∈ Set.Ioo a b.q := ⟨by dsimp only [tL]; linarith, by dsimp only [tL]; linarith⟩
    have htR : tR ∈ Set.Ioo b.q c := ⟨by dsimp only [tR]; linarith, by dsimp only [tR]; linarith⟩
    have hL_const : ∀ u ∈ Set.Ioo a b.q, T.visibleFinset P u = T.visibleFinset P tL :=
      fun u hu ↦
        hconst_v a b.q ha hab (le_of_lt (T.mem_openDomain_iff.mp hb_open).2) hnoL u hu tL htL
    have hR_const : ∀ u ∈ Set.Ioo b.q c, T.visibleFinset P u = T.visibleFinset P tR :=
      fun u hu ↦
        hconst_v b.q c (le_of_lt (T.mem_openDomain_iff.mp hb_open).1) hbc hc hnoR u hu tR htR
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
    by_cases hiP : i ∈ P
    · have hloc := hcc.2.2.2.2.2.2.1 i hiP b.q hb_open
      have happ_iff : i ∈ b.app ↔ ∃ δ > 0, (∀ t ∈ Set.Ioo (b.q - δ) b.q, ¬ T.Visible (T.x i) t) ∧
          (∀ t ∈ Set.Ioo b.q (b.q + δ), T.Visible (T.x i) t) := by
        rw [← hloc.1]
        constructor
        · intro hi
          have ⟨_, he⟩ := (hsg.2.2.2.2.2.1 b.q i).mp ⟨b, hb, rfl, hi⟩
          exact ⟨_, he, rfl, rfl, rfl⟩
        · rintro ⟨e, he, hvp, hq, ha'⟩
          obtain ⟨b', hb', hq', hi'⟩ := (hsg.2.2.2.2.2.1 b.q i).mpr ⟨hb_open, by
            rcases e with ⟨eq, evp, ea⟩; simp only at hvp hq ha'; subst hvp hq ha'; exact he⟩
          exact (hb_uniq b' hb' hq') ▸ hi'
      have hdis_iff : i ∈ b.dis ↔ ∃ δ > 0, (∀ t ∈ Set.Ioo (b.q - δ) b.q, T.Visible (T.x i) t) ∧
          (∀ t ∈ Set.Ioo b.q (b.q + δ), ¬ T.Visible (T.x i) t) := by
        rw [← hloc.2]
        constructor
        · intro hi
          have ⟨_, he⟩ := (hsg.2.2.2.2.2.2.1 b.q i).mp ⟨b, hb, rfl, hi⟩
          exact ⟨_, he, rfl, rfl, rfl⟩
        · rintro ⟨e, he, hvp, hq, ha'⟩
          obtain ⟨b', hb', hq', hi'⟩ := (hsg.2.2.2.2.2.2.1 b.q i).mpr ⟨hb_open, by
            rcases e with ⟨eq, evp, ea⟩; simp only at hvp hq ha'; subst hvp hq ha'; exact he⟩
          exact (hb_uniq b' hb' hq') ▸ hi'
      have hvL_all : i ∈ T.visibleFinset P tL ↔ ∀ u ∈ Set.Ioo a b.q, T.Visible (T.x i) u := by
        constructor
        · intro hi u hu; rw [← hL_const u hu, T.mem_visibleFinset] at hi; exact hi.2
        · intro hall; exact T.mem_visibleFinset.mpr ⟨hiP, hall tL htL⟩
      have hvR_all : i ∈ T.visibleFinset P tR ↔ ∀ u ∈ Set.Ioo b.q c, T.Visible (T.x i) u := by
        constructor
        · intro hi u hu; rw [← hR_const u hu, T.mem_visibleFinset] at hi; exact hi.2
        · intro hall; exact T.mem_visibleFinset.mpr ⟨hiP, hall tR htR⟩
      have hnotL_all : i ∉ T.visibleFinset P tL → ∀ u ∈ Set.Ioo a b.q, ¬ T.Visible (T.x i) u := by
        intro hnot u hu hv; apply hnot
        rw [← hL_const u hu]; exact T.mem_visibleFinset.mpr ⟨hiP, hv⟩
      have hnotR_all : i ∉ T.visibleFinset P tR → ∀ u ∈ Set.Ioo b.q c, ¬ T.Visible (T.x i) u := by
        intro hnot u hu hv; apply hnot
        rw [← hR_const u hu]; exact T.mem_visibleFinset.mpr ⟨hiP, hv⟩
      by_cases hL : i ∈ T.visibleFinset P tL <;> by_cases hR : i ∈ T.visibleFinset P tR
      · -- Visible on both sides: neither appear nor disappear
        have hnd : i ∉ b.dis := fun hd ↦ by
          obtain ⟨δ, hδ, _, hRinv⟩ := hdis_iff.mp hd
          set u := b.q + min δ (c - b.q) / 2
          have hm_pos : 0 < min δ (c - b.q) := lt_min hδ (sub_pos.mpr hbc)
          exact hRinv u ⟨by dsimp only [u]; linarith,
            by dsimp only [u]; linarith [min_le_left δ (c - b.q)]⟩
            (hvR_all.mp hR u ⟨by dsimp only [u]; linarith,
              by dsimp only [u]; linarith [min_le_right δ (c - b.q)]⟩)
        simp [hL, hR, hnd]
      · -- Visible on left, invisible on right: in `b.dis`, not in `b.app`
        have hd : i ∈ b.dis := hdis_iff.mpr ⟨min (b.q - a) (c - b.q),
          lt_min (sub_pos.mpr hab) (sub_pos.mpr hbc),
          fun u hu ↦ hvL_all.mp hL u ⟨by linarith [hu.1, min_le_left (b.q - a) (c - b.q)], hu.2⟩,
          fun u hu ↦ hnotR_all hR u ⟨hu.1, by linarith [hu.2, min_le_right (b.q - a) (c - b.q)]⟩⟩
        have hna : i ∉ b.app := fun ha' ↦ by
          obtain ⟨δ, hδ, _, hRvis⟩ := happ_iff.mp ha'
          set u := b.q + min δ (c - b.q) / 2
          have hm_pos : 0 < min δ (c - b.q) := lt_min hδ (sub_pos.mpr hbc)
          exact hnotR_all hR u ⟨by dsimp only [u]; linarith,
            by dsimp only [u]; linarith [min_le_right δ (c - b.q)]⟩
            (hRvis u ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [min_le_left δ (c -
              b.q)]⟩)
        simp [hL, hR, hd, hna]
      · -- Invisible on left, visible on right: in `b.app`
        have ha' : i ∈ b.app := happ_iff.mpr ⟨min (b.q - a) (c - b.q),
          lt_min (sub_pos.mpr hab) (sub_pos.mpr hbc),
          fun u hu ↦ hnotL_all hL u ⟨by linarith [hu.1, min_le_left (b.q - a) (c - b.q)], hu.2⟩,
          fun u hu ↦ hvR_all.mp hR u ⟨hu.1, by linarith [hu.2, min_le_right (b.q - a) (c - b.q)]⟩⟩
        simp [hL, hR, ha']
      · -- Invisible on both sides: not in `b.app`
        have hna : i ∉ b.app := fun ha' ↦ by
          obtain ⟨δ, hδ, _, hRvis⟩ := happ_iff.mp ha'
          set u := b.q + min δ (c - b.q) / 2
          have hm_pos : 0 < min δ (c - b.q) := lt_min hδ (sub_pos.mpr hbc)
          exact hnotR_all hR u ⟨by dsimp only [u]; linarith,
            by dsimp only [u]; linarith [min_le_right δ (c - b.q)]⟩ (hRvis u
            ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [min_le_left δ (c - b.q)]⟩)
        simp [hL, hR, hna]
    · have hnotR : i ∉ T.visibleFinset P tR := fun h ↦ hiP (T.mem_visibleFinset.mp h).1
      have hnotL : i ∉ T.visibleFinset P tL := fun h ↦ hiP (T.mem_visibleFinset.mp h).1
      have hnotApp : i ∉ b.app := fun h ↦ by
        have ⟨_, he⟩ := (hsg.2.2.2.2.2.1 b.q i).mp ⟨b, hb, rfl, h⟩
        exact hiP (hcc.2.2.2.2.2.1 _ he).1
      simp [hnotR, hnotL, hnotApp]

/-- Helper bounding `Nat.clog 2 L ≤ 2 * Nat.clog 2 n + 5` when `L ≤ 15 * n^2`. -/
theorem clog_le_two_mul_clog_add_five {n L : ℕ} (_hn : 2 ≤ n) (hL : L ≤ 15 * n ^ 2) :
    Nat.clog 2 L ≤ 2 * Nat.clog 2 n + 5 := by
  rw [Nat.clog_le_iff_le_pow (by decide), Nat.pow_add, show (2 : ℕ) ^ 5 = 32 by norm_num]
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) n
  have hsq : n ^ 2 ≤ 2 ^ (2 * Nat.clog 2 n) := by
    rw [two_mul, Nat.pow_add, sq]; exact Nat.mul_le_mul hpow hpow
  nlinarith

end Terrain
end Papers.arxiv_2301_05049
