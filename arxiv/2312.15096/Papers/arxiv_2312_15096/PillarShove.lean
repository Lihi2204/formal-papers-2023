module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Kostitsyna, Tim Ophelders, Irene
   Parada, Tom Peters, Willem Sonke, Bettina Speckmann, "Optimal In-Place Compaction of Sliding
   Cubes", arXiv:2312.15096, https://arxiv.org/abs/2312.15096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15096.PillarShoveShort

import Mathlib.Tactic

/-!
# Linear-Move Pillar Shove Reachability and Safety

Formalization of the $O(|P|)$ caterpillar pillar shove (`main.tex:331-334`, Fig. 3 left), combined
with `pillar_shove_short_reachable` (`PillarShoveShort`) to establish that every eligible pillar
shove reaches `shove C P x' y'` in at most $14 (z_t - z_b) + 65$ valid sliding-cube moves and is
safe with explicit constant $8$ under `configPotential`.

## Main results

* `pillar_shove_reachable`: full $O(|P|)$ safe pillar shove (`main.tex:331-334`).
* `operationE_move`: Operation (e) (`enum:pillar_f`, `main.tex:337-341`), unlocking $P$'s head if
  necessary and shoving $\langle x, y, z_b .. z'_b \rangle$ via `pillar_shove_reachable`.
-/

namespace Papers.arxiv_2312_15096

public section

/-- State `J(k)` of the caterpillar loop for `zb + 7 ≤ k ≤ zt - 2`. -/
private def catState (B : Finset Coord) (x y x' y' x'' y'' zb zt k : ℤ) : Finset Coord :=
  B ∪ colInterval x y (zb + 5) (k + 1) ∪ colInterval x' y' k (zt - 1) ∪
    colInterval x'' y'' (k - 2) (k + 1)

private theorem insert_colInterval_left {cx cy a b : ℤ} (h : a ≤ b) :
    insert (cx, cy, a) (colInterval cx cy (a + 1) b) = colInterval cx cy a b := by
  ext ⟨u, v, w⟩
  simp only [Finset.mem_insert, mem_colInterval_iff, Prod.mk.injEq]; omega

private theorem insert_colInterval_right {cx cy a b : ℤ} (h : a ≤ b) :
    insert (cx, cy, b) (colInterval cx cy a (b - 1)) = colInterval cx cy a b := by
  ext ⟨u, v, w⟩
  simp only [Finset.mem_insert, mem_colInterval_iff, Prod.mk.injEq]; omega

private theorem colInterval_singleton (cx cy a : ℤ) :
    colInterval cx cy a a = {(cx, cy, a)} := by
  ext ⟨u, v, w⟩
  simp only [mem_colInterval_iff, Finset.mem_singleton, Prod.mk.injEq]; omega

/-- One 8-move caterpillar step: `catState ... k → catState ... (k - 1)` for
`zb + 8 ≤ k ≤ zt - 2`. -/
private theorem caterpillar_step {B : Finset Coord} (hB : IsConnected B)
    {x y x' y' x'' y'' zb zt k : ℤ}
    (hside1 : IsSide x y x' y') (hside2 : IsSide x y x'' y'') (hne12 : (x', y') ≠ (x'', y''))
    (hhead' : (x', y', zt) ∈ B)
    (hdisj0 : ∀ z, zb ≤ z → z ≤ zt → (x, y, z) ∉ B)
    (hdisj1 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x', y', z) ∉ B)
    (hdisj2 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x'', y'', z) ∉ B)
    (hklo : zb + 8 ≤ k) (hkhi : k ≤ zt - 2) :
    IsMoveSeq 8 (catState B x y x' y' x'' y'' zb zt k)
      (catState B x y x' y' x'' y'' zb zt (k - 1)) := by
  have h01 := isSide_ne hside1
  have h10 := isSide_ne (isSide_symm hside1)
  have h02 := isSide_ne hside2
  have h20 := isSide_ne (isSide_symm hside2)
  have h21 : (x'', y'') ≠ (x', y') := hne12.symm
  -- Move 1: slide (0, k-1) → (1, k-1) along (0, k), (1, k)
  let S0 := catState B x y x' y' x'' y'' zb zt k
  let E1 := B ∪ colInterval x' y' k (zt - 1) ∪ colInterval x y k (k + 1) ∪
    colInterval x'' y'' (k - 2) (k + 1) ∪ colInterval x y (zb + 5) (k - 2)
  have hE1_conn : IsConnected E1 := by
    have h1 := isConnected_union_colInterval hB (by omega : k ≤ zt - 1) le_rfl hhead'
      gridAdj_vert_pred
    have h2 := isConnected_union_colInterval h1 le_rfl (by omega : k ≤ k + 1)
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))
      (gridAdj_horiz (isSide_symm hside1))
    have h3 := isConnected_union_colInterval h2 (by omega : k - 2 ≤ k) (by omega : k ≤ k + 1)
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))
      (gridAdj_horiz hside2)
    exact isConnected_union_colInterval h3 (by omega : zb + 5 ≤ k - 2) le_rfl
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))
      (gridAdj_horiz (isSide_symm hside2))
  have hS0_er1 : S0.erase (x, y, k - 1) = E1 := by
    ext ⟨cx, cy, cz⟩
    simp only [S0, E1, catState, Finset.mem_erase, Finset.mem_union, mem_colInterval_iff]
    constructor
    · rintro ⟨hne, ((h | h) | h) | h⟩
      · left; left; left; left; exact h
      · by_cases hz : cz ≤ k - 2
        · right; exact ⟨h.1, h.2.1, h.2.2.1, hz⟩
        · have hne1 : cz ≠ k - 1 := fun hcz ↦ hne (by simp [h.1, h.2.1, hcz])
          left; left; right; exact ⟨h.1, h.2.1, by omega, h.2.2.2⟩
      · left; left; left; right; exact h
      · left; right; exact h
    · rintro ((((h | h) | h) | h) | h)
      · exact ⟨fun heq ↦ by
            simp only [Prod.mk.injEq] at heq
            exact hdisj0 (k - 1) (by omega) (by omega) (heq.1 ▸ heq.2.1 ▸ heq.2.2 ▸ h),
          Or.inl (Or.inl (Or.inl h))⟩
      · exact ⟨fun heq ↦ by
            simp only [Prod.mk.injEq] at heq
            exact h01 (Prod.ext (heq.1.symm.trans h.1) (heq.2.1.symm.trans h.2.1)),
          Or.inl (Or.inr h)⟩
      · exact ⟨fun heq ↦ by simp only [Prod.mk.injEq] at heq; omega,
          Or.inl (Or.inl (Or.inr ⟨h.1, h.2.1, by omega, h.2.2.2⟩))⟩
      · exact ⟨fun heq ↦ by
            simp only [Prod.mk.injEq] at heq
            exact h02 (Prod.ext (heq.1.symm.trans h.1) (heq.2.1.symm.trans h.2.1)), Or.inr h⟩
      · exact ⟨fun heq ↦ by simp only [Prod.mk.injEq] at heq; omega,
          Or.inl (Or.inl (Or.inr ⟨h.1, h.2.1, h.2.2.1, by omega⟩))⟩
  have hm1 : IsMove S0 (x, y, k - 1) (x', y', k - 1) := by
    refine isMove_horiz_slide hside1 (Or.inl (by omega : k = k - 1 + 1)) ?_ ?_ ?_ ?_
      (hS0_er1.symm ▸ hE1_conn)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
    · simp only [S0, catState, Finset.mem_union, mem_colInterval_mk]; push Not
      exact ⟨⟨⟨hdisj1 (k - 1) (by omega) (by omega), notMem_colInterval_of_ne h10⟩,
        fun _ ↦ by omega⟩, notMem_colInterval_of_ne hne12⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))
  -- Move 2: slide (0, k) → (0, k-1) along (1, k), (1, k-1)
  let S1 := applyMove S0 (x, y, k - 1) (x', y', k - 1)
  let E2 := B ∪ colInterval x' y' (k - 1) (zt - 1) ∪ {(x, y, k + 1)} ∪
    colInterval x'' y'' (k - 2) (k + 1) ∪ colInterval x y (zb + 5) (k - 2)
  have hE2_conn : IsConnected E2 := by
    have h1 := isConnected_union_colInterval hB (by omega : k - 1 ≤ zt - 1) le_rfl hhead'
      gridAdj_vert_pred
    have h2 : IsConnected (B ∪ colInterval x' y' (k - 1) (zt - 1) ∪ {(x, y, k + 1)}) := by
      rw [Finset.union_singleton]
      exact isConnected_insert_of_adj h1
        (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))
        (gridAdj_horiz (isSide_symm hside1))
    have h3 := isConnected_union_colInterval h2 (by omega : k - 2 ≤ k + 1) le_rfl
      (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (gridAdj_horiz hside2)
    exact isConnected_union_colInterval h3 (by omega : zb + 5 ≤ k - 2) le_rfl
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))
      (gridAdj_horiz (isSide_symm hside2))
  have hS1_er2 : S1.erase (x, y, k) = E2 := by
    ext ⟨cx, cy, cz⟩
    simp only [S1, S0, E2, catState, Finset.mem_erase, mem_applyMove, Finset.mem_union,
      Finset.mem_singleton, mem_colInterval_iff]
    constructor
    · rintro ⟨hnek, heq | ⟨hnek1, ((h | h) | h) | h⟩⟩
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        left; left; left; right; exact ⟨rfl, rfl, le_rfl, by omega⟩
      · left; left; left; left; exact h
      · by_cases hz : cz ≤ k - 2
        · right; exact ⟨h.1, h.2.1, h.2.2.1, hz⟩
        · have hne1 : cz ≠ k := fun hcz ↦ hnek (by simp [h.1, h.2.1, hcz])
          have hne2 : cz ≠ k - 1 := fun hcz ↦ hnek1 (by simp [h.1, h.2.1, hcz])
          left; left; right; simp only [Prod.mk.injEq]; exact ⟨h.1, h.2.1, by omega⟩
      · left; left; left; right; exact ⟨h.1, h.2.1, by omega, h.2.2.2⟩
      · left; right; exact h
    · rintro ((((h | h) | heq) | h) | h)
      · refine ⟨fun h1 ↦ ?_, Or.inr ⟨fun h2 ↦ ?_, Or.inl (Or.inl (Or.inl h))⟩⟩
        · simp only [Prod.mk.injEq] at h1
          exact hdisj0 k (by omega) (by omega) (h1.1 ▸ h1.2.1 ▸ h1.2.2 ▸ h)
        · simp only [Prod.mk.injEq] at h2
          exact hdisj0 (k - 1) (by omega) (by omega) (h2.1 ▸ h2.2.1 ▸ h2.2.2 ▸ h)
      · by_cases hz : cz = k - 1
        · exact ⟨fun h1 ↦ by
              simp only [Prod.mk.injEq] at h1
              exact h01 (Prod.ext (h1.1.symm.trans h.1) (h1.2.1.symm.trans h.2.1)),
            Or.inl (by simp [h.1, h.2.1, hz])⟩
        · exact ⟨fun h1 ↦ by
              simp only [Prod.mk.injEq] at h1
              exact h01 (Prod.ext (h1.1.symm.trans h.1) (h1.2.1.symm.trans h.2.1)),
            Or.inr ⟨fun h2 ↦ by
              simp only [Prod.mk.injEq] at h2
              exact h01 (Prod.ext (h2.1.symm.trans h.1) (h2.2.1.symm.trans h.2.1)),
              Or.inl (Or.inr ⟨h.1, h.2.1, by omega, h.2.2.2⟩)⟩⟩
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨fun h1 ↦ by simp only [Prod.mk.injEq] at h1; omega,
          Or.inr ⟨fun h2 ↦ by simp only [Prod.mk.injEq] at h2; omega,
            Or.inl (Or.inl (Or.inr ⟨rfl, rfl, by omega, le_rfl⟩))⟩⟩
      · exact ⟨fun h1 ↦ by
            simp only [Prod.mk.injEq] at h1
            exact h02 (Prod.ext (h1.1.symm.trans h.1) (h1.2.1.symm.trans h.2.1)),
          Or.inr ⟨fun h2 ↦ by
            simp only [Prod.mk.injEq] at h2
            exact h02 (Prod.ext (h2.1.symm.trans h.1) (h2.2.1.symm.trans h.2.1)), Or.inr h⟩⟩
      · exact ⟨fun h1 ↦ by simp only [Prod.mk.injEq] at h1; omega,
          Or.inr ⟨fun h2 ↦ by simp only [Prod.mk.injEq] at h2; omega,
            Or.inl (Or.inl (Or.inr ⟨h.1, h.2.1, h.2.2.1, by omega⟩))⟩⟩
  have hm2 : IsMove S1 (x, y, k) (x, y, k - 1) := by
    refine isMove_vert_slide_down hside1 ?_ ?_ ?_ ?_ (hS1_er2.symm ▸ hE2_conn)
    · exact mem_applyMove.mpr (Or.inr ⟨by simp; omega, Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))⟩)
    · intro hm; rcases mem_applyMove.mp hm with h | ⟨h, _⟩
      · simp only [Prod.mk.injEq] at h; exact h01 (Prod.ext h.1 h.2.1)
      · exact h rfl
    · exact mem_applyMove.mpr (Or.inr ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
        Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))⟩)
    · exact mem_applyMove.mpr (Or.inl rfl)
  -- Move 3: slide (2, k) → (0, k) along (2, k+1), (0, k+1)
  let S2 := applyMove S1 (x, y, k) (x, y, k - 1)
  have hS2_eq : S2 = B ∪ colInterval x' y' (k - 1) (zt - 1) ∪
      colInterval x y (zb + 5) (k - 1) ∪ {(x, y, k + 1)} ∪
      colInterval x'' y'' (k - 2) (k + 1) := by
    have h1 : S2 = insert (x, y, k - 1) E2 := by
      rw [← hS1_er2]; ext c; simp [S2, mem_applyMove, Finset.mem_erase]
    rw [h1]
    have hins := insert_colInterval_right (cx := x) (cy := y) (a := zb + 5) (b := k - 1) (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at hins
    dsimp only [E2]
    rw [← Finset.union_insert, hins]
    ac_rfl
  let E3 := B ∪ colInterval x' y' (k - 1) (zt - 1) ∪ colInterval x y (zb + 5) (k - 1) ∪
    {(x, y, k + 1)} ∪ {(x'', y'', k + 1)} ∪ colInterval x'' y'' (k - 2) (k - 1)
  have hE3_conn : IsConnected E3 := by
    have h1 := isConnected_union_colInterval hB (by omega : k - 1 ≤ zt - 1) le_rfl hhead'
      gridAdj_vert_pred
    have h2 := isConnected_union_colInterval h1 (by omega : zb + 5 ≤ k - 1) le_rfl
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))
      (gridAdj_horiz (isSide_symm hside1))
    have h3 : IsConnected (B ∪ colInterval x' y' (k - 1) (zt - 1) ∪
        colInterval x y (zb + 5) (k - 1) ∪ {(x, y, k + 1)}) := by
      rw [Finset.union_singleton]
      exact isConnected_insert_of_adj h2
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
        (gridAdj_horiz (isSide_symm hside1))
    have h4 : IsConnected (B ∪ colInterval x' y' (k - 1) (zt - 1) ∪
        colInterval x y (zb + 5) (k - 1) ∪ {(x, y, k + 1)} ∪ {(x'', y'', k + 1)}) := by
      rw [Finset.union_singleton]
      exact isConnected_insert_of_adj h3 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        (gridAdj_horiz hside2)
    exact isConnected_union_colInterval h4 (by omega : k - 2 ≤ k - 1) le_rfl
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, le_rfl⟩))))
      (gridAdj_horiz hside2)
  have hS2_er3 : S2.erase (x'', y'', k) = E3 := by
    rw [hS2_eq]
    ext ⟨cx, cy, cz⟩
    simp only [E3, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, mem_colInterval_iff]
    constructor
    · rintro ⟨hne, (((h | h) | h) | heq) | h⟩
      · left; left; left; left; left; exact h
      · left; left; left; left; right; exact h
      · left; left; left; right; exact h
      · left; left; right; exact heq
      · by_cases hz : cz = k + 1
        · left; right; simp [h.1, h.2.1, hz]
        · have hnek : cz ≠ k := fun hcz ↦ hne (by simp [h.1, h.2.1, hcz])
          right; exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
    · rintro (((((h | h) | h) | heq) | heq) | h)
      · exact ⟨fun h1 ↦ by
            simp only [Prod.mk.injEq] at h1
            exact hdisj2 k (by omega) (by omega) (h1.1 ▸ h1.2.1 ▸ h1.2.2 ▸ h),
          Or.inl (Or.inl (Or.inl (Or.inl h)))⟩
      · exact ⟨fun h1 ↦ by
            simp only [Prod.mk.injEq] at h1
            exact hne12 (Prod.ext (h.1.symm.trans h1.1) (h.2.1.symm.trans h1.2.1)),
          Or.inl (Or.inl (Or.inl (Or.inr h)))⟩
      · exact ⟨fun h1 ↦ by
            simp only [Prod.mk.injEq] at h1
            exact h02 (Prod.ext (h.1.symm.trans h1.1) (h.2.1.symm.trans h1.2.1)),
          Or.inl (Or.inl (Or.inr h))⟩
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨fun h1 ↦ by simp only [Prod.mk.injEq] at h1; exact h02 (Prod.ext h1.1 h1.2.1),
          Or.inl (Or.inr rfl)⟩
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨fun h1 ↦ by simp only [Prod.mk.injEq] at h1; omega,
          Or.inr ⟨rfl, rfl, by omega, le_rfl⟩⟩
      · exact ⟨fun h1 ↦ by simp only [Prod.mk.injEq] at h1; omega,
          Or.inr ⟨h.1, h.2.1, h.2.2.1, by omega⟩⟩
  have hm3 : IsMove S2 (x'', y'', k) (x, y, k) := by
    refine isMove_horiz_slide (isSide_symm hside2) (Or.inl rfl) ?_ ?_ ?_ ?_
      (hS2_er3.symm ▸ hE3_conn)
    · rw [hS2_eq]; exact Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)
    · rw [hS2_eq]
      simp only [Finset.mem_union, Finset.mem_singleton, mem_colInterval_mk, Prod.mk.injEq]
      push Not
      exact ⟨⟨⟨⟨hdisj0 k (by omega) (by omega), notMem_colInterval_of_ne h01⟩,
        fun _ ↦ by omega⟩, fun _ _ ↦ by omega⟩, notMem_colInterval_of_ne h02⟩
    · rw [hS2_eq]; exact Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, le_rfl⟩)
    · rw [hS2_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_singleton_self _))
  -- Move 4: slide (2, k+1) → (2, k) along (0, k+1), (0, k)
  let S3 := applyMove S2 (x'', y'', k) (x, y, k)
  let Core := B ∪ colInterval x' y' (k - 1) (zt - 1) ∪ colInterval x y (zb + 5) (k + 1)
  have hCore_conn : IsConnected Core := by
    have h1 := isConnected_union_colInterval hB (by omega : k - 1 ≤ zt - 1) le_rfl hhead'
      gridAdj_vert_pred
    exact isConnected_union_colInterval h1 (by omega : zb + 5 ≤ k) (by omega : k ≤ k + 1)
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))
      (gridAdj_horiz (isSide_symm hside1))
  have hnot_col2 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x'', y'', z) ∉ Core := by
    intro z h1 h2
    simp only [Core, Finset.mem_union]; push Not
    exact ⟨⟨hdisj2 z h1 h2, notMem_colInterval_of_ne h21⟩, notMem_colInterval_of_ne h20⟩
  have hcol0_Core : ∀ z, zb + 5 ≤ z → z ≤ k + 1 → (x, y, z) ∈ Core := fun z h1 h2 ↦
    Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨h1, h2⟩)
  let E4 := Core ∪ colInterval x'' y'' (k - 2) (k - 1)
  have hE4_conn : IsConnected E4 :=
    isConnected_union_colInterval hCore_conn (by omega : k - 2 ≤ k - 1) le_rfl
      (hcol0_Core (k - 1) (by omega) (by omega)) (gridAdj_horiz hside2)
  have hS3_eq : S3 = insert (x'', y'', k + 1) E4 := by
    have h1 : S3 = insert (x, y, k) E3 := by
      rw [← hS2_er3]; ext c; simp [S3, mem_applyMove, Finset.mem_erase]
    rw [h1]
    have hi1 := insert_colInterval_right (cx := x) (cy := y) (a := zb + 5) (b := k) (by omega)
    have hi2 := insert_colInterval_right (cx := x) (cy := y) (a := zb + 5) (b := k + 1) (by omega)
    rw [show k + 1 - 1 = k by omega] at hi2
    dsimp only [E3, E4, Core]
    have hcol : {(x, y, k)} ∪ colInterval x y (zb + 5) (k - 1) ∪ {(x, y, k + 1)} =
        colInterval x y (zb + 5) (k + 1) := by
      rw [Finset.singleton_union, hi1, Finset.union_comm, Finset.singleton_union, hi2]
    rw [← Finset.singleton_union (x := (x, y, k)),
      ← Finset.singleton_union (x := (x'', y'', k + 1)), ← hcol]
    simp only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
  have hnot_4 : (x'', y'', k + 1) ∉ E4 := by
    simp only [E4, Finset.mem_union, mem_colInterval_mk]; push Not
    exact ⟨hnot_col2 (k + 1) (by omega) (by omega), fun _ ↦ by omega⟩
  have hm4 : IsMove S3 (x'', y'', k + 1) (x'', y'', k) := by
    rw [hS3_eq]
    have hnot4' : (x'', y'', k) ∉ insert (x'', y'', k + 1) E4 := by
      rw [Finset.mem_insert]; push Not
      refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
      simp only [E4, Finset.mem_union, mem_colInterval_mk]; push Not
      exact ⟨hnot_col2 k (by omega) (by omega), fun _ ↦ by omega⟩
    have hz : k + 1 - 1 = k := by omega
    have h := isMove_vert_slide_down (isSide_symm hside2) (Finset.mem_insert_self _ _)
      (by simpa only [hz] using hnot4')
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hcol0_Core (k + 1) (by omega) le_rfl)))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hcol0_Core _ (by omega) (by omega))))
      (by rw [Finset.erase_insert hnot_4]; exact hE4_conn)
    rwa [hz] at h
  -- Move 5: slide (2, k-2) → (2, k-3) along (0, k-2), (0, k-3)
  let S4 := applyMove S3 (x'', y'', k + 1) (x'', y'', k)
  let E5 := Core ∪ colInterval x'' y'' (k - 1) k
  have hE5_conn : IsConnected E5 :=
    isConnected_union_colInterval hCore_conn le_rfl (by omega : k - 1 ≤ k)
      (hcol0_Core (k - 1) (by omega) (by omega)) (gridAdj_horiz hside2)
  have hS4_eq : S4 = insert (x'', y'', k - 2) E5 := by
    have hS4_1 : S4 = insert (x'', y'', k) E4 := by
      dsimp only [S4]; rw [hS3_eq, applyMove_insert hnot_4]
    rw [hS4_1]
    ext ⟨cx, cy, cz⟩
    simp only [E4, E5, Finset.mem_insert, Finset.mem_union, mem_colInterval_iff, Prod.mk.injEq]
    by_cases hC : (cx, cy, cz) ∈ Core <;> simp only [hC, true_or, false_or, or_true]
    omega
  have hnot5 : (x'', y'', k - 2) ∉ E5 := by
    simp only [E5, Finset.mem_union, mem_colInterval_mk]; push Not
    exact ⟨hnot_col2 (k - 2) (by omega) (by omega), fun _ ↦ by omega⟩
  have hm5 : IsMove S4 (x'', y'', k - 2) (x'', y'', k - 3) := by
    rw [hS4_eq]
    have hnot5' : (x'', y'', k - 3) ∉ insert (x'', y'', k - 2) E5 := by
      rw [Finset.mem_insert]; push Not
      refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
      simp only [E5, Finset.mem_union, mem_colInterval_mk]; push Not
      exact ⟨hnot_col2 (k - 3) (by omega) (by omega), fun _ ↦ by omega⟩
    have hz : k - 2 - 1 = k - 3 := by omega
    have h := isMove_vert_slide_down (isSide_symm hside2) (Finset.mem_insert_self _ _)
      (by simpa only [hz] using hnot5')
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (hcol0_Core (k - 2) (by omega) (by omega))))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hcol0_Core _ (by omega) (by omega))))
      (by rw [Finset.erase_insert hnot5]; exact hE5_conn)
    rwa [hz] at h
  -- Move 6: slide (2, k-1) → (2, k-2) along (0, k-1), (0, k-2)
  let S5 := applyMove S4 (x'', y'', k - 2) (x'', y'', k - 3)
  let E6 := insert (x'', y'', k) (insert (x'', y'', k - 3) Core)
  have hE6_conn : IsConnected E6 :=
    isConnected_insert_of_adj
      (isConnected_insert_of_adj hCore_conn (hcol0_Core (k - 3) (by omega) (by omega))
        (gridAdj_horiz hside2))
      (Finset.mem_insert_of_mem (hcol0_Core k (by omega) (by omega))) (gridAdj_horiz hside2)
  have hS5_eq : S5 = insert (x'', y'', k - 1) E6 := by
    have hS5_1 : S5 = insert (x'', y'', k - 3) E5 := by
      dsimp only [S5]; rw [hS4_eq, applyMove_insert hnot5]
    rw [hS5_1]
    ext ⟨cx, cy, cz⟩
    simp only [E5, E6, Finset.mem_insert, Finset.mem_union, mem_colInterval_iff, Prod.mk.injEq]
    by_cases hC : (cx, cy, cz) ∈ Core <;> simp only [hC, true_or, false_or, or_true, or_false]
    omega
  have hnot6 : (x'', y'', k - 1) ∉ E6 := by
    simp only [E6, Finset.mem_insert, Prod.mk.injEq]; push Not
    exact ⟨fun _ _ ↦ by omega, fun _ _ ↦ by omega, hnot_col2 (k - 1) (by omega) (by omega)⟩
  have hm6 : IsMove S5 (x'', y'', k - 1) (x'', y'', k - 2) := by
    rw [hS5_eq]
    have hnot6' : (x'', y'', k - 2) ∉ insert (x'', y'', k - 1) E6 := by
      simp only [E6, Finset.mem_insert, Prod.mk.injEq]; push Not
      exact ⟨fun _ _ ↦ by omega, fun _ _ ↦ by omega, fun _ _ ↦ by omega,
        hnot_col2 (k - 2) (by omega) (by omega)⟩
    have hz : k - 1 - 1 = k - 2 := by omega
    have h := isMove_vert_slide_down (isSide_symm hside2) (Finset.mem_insert_self _ _)
      (by simpa only [hz] using hnot6')
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hcol0_Core (k - 1) (by omega) (by omega)))))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hcol0_Core _ (by omega) (by omega)))))
      (by rw [Finset.erase_insert hnot6]; exact hE6_conn)
    rwa [hz] at h
  -- Move 7: slide (2, k) → (2, k-1) along (0, k), (0, k-1)
  let S6 := applyMove S5 (x'', y'', k - 1) (x'', y'', k - 2)
  let E7 := Core ∪ colInterval x'' y'' (k - 3) (k - 2)
  have hE7_conn : IsConnected E7 :=
    isConnected_union_colInterval hCore_conn (by omega : k - 3 ≤ k - 2) le_rfl
      (hcol0_Core (k - 2) (by omega) (by omega)) (gridAdj_horiz hside2)
  have hS6_eq : S6 = insert (x'', y'', k) E7 := by
    have hS6_1 : S6 = insert (x'', y'', k - 2) E6 := by
      dsimp only [S6]; rw [hS5_eq, applyMove_insert hnot6]
    rw [hS6_1]
    ext ⟨cx, cy, cz⟩
    simp only [E6, E7, Finset.mem_insert, Finset.mem_union, mem_colInterval_iff, Prod.mk.injEq]
    by_cases hC : (cx, cy, cz) ∈ Core <;> simp only [hC, true_or, false_or, or_true, or_false]
    omega
  have hnot7 : (x'', y'', k) ∉ E7 := by
    simp only [E7, Finset.mem_union, mem_colInterval_mk]; push Not
    exact ⟨hnot_col2 k (by omega) (by omega), fun _ ↦ by omega⟩
  have hm7 : IsMove S6 (x'', y'', k) (x'', y'', k - 1) := by
    rw [hS6_eq]
    have hnot7' : (x'', y'', k - 1) ∉ insert (x'', y'', k) E7 := by
      rw [Finset.mem_insert]; push Not
      refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
      simp only [E7, Finset.mem_union, mem_colInterval_mk]; push Not
      exact ⟨hnot_col2 (k - 1) (by omega) (by omega), fun _ ↦ by omega⟩
    exact isMove_vert_slide_down (isSide_symm hside2) (Finset.mem_insert_self _ _) hnot7'
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hcol0_Core k (by omega) (by omega))))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (hcol0_Core (k - 1) (by omega) (by omega))))
      (by rw [Finset.erase_insert hnot7]; exact hE7_conn)
  -- Move 8: convex transition (0, k+1) → (2, k) via (0, k) and empty (2, k+1)
  let S7 := applyMove S6 (x'', y'', k) (x'', y'', k - 1)
  let E8 := B ∪ colInterval x' y' (k - 1) (zt - 1) ∪ colInterval x y (zb + 5) k ∪
    colInterval x'' y'' (k - 3) (k - 1)
  have hE8_conn : IsConnected E8 := by
    have h1 := isConnected_union_colInterval hB (by omega : k - 1 ≤ zt - 1) le_rfl hhead'
      gridAdj_vert_pred
    have h2 := isConnected_union_colInterval h1 (by omega : zb + 5 ≤ k) le_rfl
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))
      (gridAdj_horiz (isSide_symm hside1))
    exact isConnected_union_colInterval h2 (by omega : k - 3 ≤ k - 1) le_rfl
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))
      (gridAdj_horiz hside2)
  have hS7_eq : S7 = insert (x, y, k + 1) E8 := by
    have hS7_1 : S7 = insert (x'', y'', k - 1) E7 := by
      dsimp only [S7]; rw [hS6_eq, applyMove_insert hnot7]
    rw [hS7_1]
    have hi0 := insert_colInterval_right (cx := x) (cy := y) (a := zb + 5) (b := k + 1) (by omega)
    rw [show k + 1 - 1 = k by omega] at hi0
    have hi2 := insert_colInterval_right (cx := x'') (cy := y'') (a := k - 3) (b := k - 1)
      (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at hi2
    dsimp only [E7, E8, Core]
    rw [← hi0, ← hi2]
    simp only [← Finset.singleton_union]
    ac_rfl
  have hnot8 : (x, y, k + 1) ∉ E8 := by
    simp only [E8, Finset.mem_union, mem_colInterval_mk]; push Not
    exact ⟨⟨⟨hdisj0 (k + 1) (by omega) (by omega), notMem_colInterval_of_ne h01⟩,
      fun _ ↦ by omega⟩, notMem_colInterval_of_ne h02⟩
  have hm8 : IsMove S7 (x, y, k + 1) (x'', y'', k) := by
    rw [hS7_eq]
    have hnot8_t : (x'', y'', k) ∉ insert (x, y, k + 1) E8 := by
      rw [Finset.mem_insert]; push Not
      refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
      simp only [E8, Finset.mem_union, mem_colInterval_mk]; push Not
      exact ⟨⟨⟨hdisj2 k (by omega) (by omega), notMem_colInterval_of_ne h21⟩,
        notMem_colInterval_of_ne h20⟩, fun _ ↦ by omega⟩
    have hnot8_e : (x'', y'', k + 1) ∉ insert (x, y, k + 1) E8 := by
      rw [Finset.mem_insert]; push Not
      refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; exact h20 (Prod.ext h.1 h.2.1), ?_⟩
      simp only [E8, Finset.mem_union, mem_colInterval_mk]; push Not
      exact ⟨⟨⟨hdisj2 (k + 1) (by omega) (by omega), notMem_colInterval_of_ne h21⟩,
        notMem_colInterval_of_ne h20⟩, fun _ ↦ by omega⟩
    have hz : k + 1 - 1 = k := by omega
    have h := isMove_convex_down_via_below hside2 (Finset.mem_insert_self _ _)
      (by simpa only [hz] using hnot8_t)
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))))
      hnot8_e (by rw [Finset.erase_insert hnot8]; exact hE8_conn)
    rwa [hz] at h
  have hS8_eq : applyMove S7 (x, y, k + 1) (x'', y'', k) =
      catState B x y x' y' x'' y'' zb zt (k - 1) := by
    rw [hS7_eq, applyMove_insert hnot8]
    have hi2 := insert_colInterval_right (cx := x'') (cy := y'') (a := k - 3) (b := k) (by omega)
    dsimp only [E8, catState]
    rw [show k - 1 + 1 = k by omega, show k - 1 - 2 = k - 3 by omega, ← hi2]
    ext c; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  have h8 : IsMoveSeq 1 S7 (catState B x y x' y' x'' y'' zb zt (k - 1)) := by
    have h := hm8.toSeq; rwa [hS8_eq] at h
  exact IsMoveSeq.cons hm1 (IsMoveSeq.cons hm2 (IsMoveSeq.cons hm3 (IsMoveSeq.cons hm4
    (IsMoveSeq.cons hm5 (IsMoveSeq.cons hm6 (IsMoveSeq.cons hm7 h8))))))

/-- Iterate the caterpillar step from `k₁` down to `k₂` in `8 * (k₁ - k₂)` moves. -/
private theorem caterpillar_loop {B : Finset Coord} (hB : IsConnected B)
    {x y x' y' x'' y'' zb zt k₁ k₂ : ℤ}
    (hside1 : IsSide x y x' y') (hside2 : IsSide x y x'' y'') (hne12 : (x', y') ≠ (x'', y''))
    (hhead' : (x', y', zt) ∈ B)
    (hdisj0 : ∀ z, zb ≤ z → z ≤ zt → (x, y, z) ∉ B)
    (hdisj1 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x', y', z) ∉ B)
    (hdisj2 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x'', y'', z) ∉ B)
    (hklo : zb + 7 ≤ k₂) (hkle : k₂ ≤ k₁) (hkhi : k₁ ≤ zt - 2) :
    IsMoveSeq (8 * (k₁ - k₂).toNat) (catState B x y x' y' x'' y'' zb zt k₁)
      (catState B x y x' y' x'' y'' zb zt k₂) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k₁ = k₂ + n := ⟨(k₁ - k₂).toNat, by omega⟩
  subst hn
  have htoNat : (k₂ + (n : ℤ) - k₂).toNat = n := by omega
  rw [htoNat]; clear htoNat
  induction n with
  | zero => simp [IsMoveSeq.refl]
  | succ r ih =>
    have hstep := caterpillar_step hB hside1 hside2 hne12 hhead' hdisj0 hdisj1 hdisj2
      (k := k₂ + (r + 1 : ℕ)) (by omega) (by omega)
    have hrest := ih (by omega) (by omega)
    have hk_eq : k₂ + ((r + 1 : ℕ) : ℤ) - 1 = k₂ + (r : ℤ) := by push_cast; omega
    rw [hk_eq] at hstep
    rw [show 8 * (r + 1) = 8 + 8 * r by omega]
    exact hstep.trans hrest

/-- Initialization of the caterpillar shove for `zb + 9 ≤ zt`. -/
private theorem caterpillar_init {B : Finset Coord} (hB : IsConnected B)
    {x y x' y' x'' y'' zb zt : ℤ}
    (hside1 : IsSide x y x' y') (hside2 : IsSide x y x'' y'') (hne12 : (x', y') ≠ (x'', y''))
    (hhead' : (x', y', zt) ∈ B)
    (hdisj0 : ∀ z, zb ≤ z → z ≤ zt → (x, y, z) ∉ B)
    (hdisj1 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x', y', z) ∉ B)
    (hdisj2 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x'', y'', z) ∉ B)
    (hge9 : zb + 9 ≤ zt) :
    ∃ m : ℕ, m ≤ 5 * (zt - zb).toNat ∧
      IsMoveSeq m (B ∪ colInterval x y zb zt)
        (catState B x y x' y' x'' y'' zb zt (zt - 2)) := by
  have h01 := isSide_ne hside1
  have h10 := isSide_ne (isSide_symm hside1)
  have h02 := isSide_ne hside2
  have h20 := isSide_ne (isSide_symm hside2)
  have h21 : (x'', y'') ≠ (x', y') := hne12.symm
  -- Step 1: (0, zb) → (1, zt - 1)
  let A1 := B ∪ colInterval x y (zb + 1) zt
  have hA1 : IsConnected A1 :=
    isConnected_union_colInterval hB (by omega : zb + 1 ≤ zt) le_rfl hhead'
      (gridAdj_horiz (isSide_symm hside1))
  have hseq1 : IsMoveSeq (zt - 1 - zb).toNat (insert (x, y, zb) A1) (insert (x', y', zt - 1) A1) :=
    walk_bottom_to_side_up hA1 hside1 (by omega)
      (by simp only [A1, Finset.mem_union, mem_colInterval_mk]; push Not
          exact ⟨hdisj0 zb le_rfl (by omega), fun _ ↦ by omega⟩)
      (fun z h1 h2 ↦ Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))
      (fun z h1 h2 ↦ by
        simp only [A1, Finset.mem_union]; push Not
        exact ⟨hdisj1 z h1 h2, notMem_colInterval_of_ne h10⟩)
  -- Step 2: (0, zb + 1) → (1, zt - 2)
  let A2 := B ∪ colInterval x y (zb + 2) zt ∪ colInterval x' y' (zt - 1) (zt - 1)
  have hA2 : IsConnected A2 := isConnected_two_col hB hside1 hhead' (by omega)
  have hseq2 : IsMoveSeq (zt - 2 - (zb + 1)).toNat
      (insert (x, y, zb + 1) A2) (insert (x', y', zt - 2) A2) :=
    walk_bottom_to_side_up hA2 hside1 (by omega)
      (by simp only [A2, Finset.mem_union, mem_colInterval_mk]; push Not
          exact ⟨⟨hdisj0 (zb + 1) (by omega) (by omega), fun _ ↦ by omega⟩,
            notMem_colInterval_of_ne h01⟩)
      (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
      (fun z h1 h2 ↦ by
        simp only [A2, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hdisj1 z (by omega) (by omega), notMem_colInterval_of_ne h10⟩, fun _ ↦ by omega⟩)
  -- Step 3: (0, zb + 2) → (2, zt - 2)
  let A3 := B ∪ colInterval x y (zb + 3) zt ∪ colInterval x' y' (zt - 2) (zt - 1)
  have hA3 : IsConnected A3 := isConnected_two_col hB hside1 hhead' (by omega)
  have hseq3 : IsMoveSeq (zt - 2 - (zb + 2)).toNat
      (insert (x, y, zb + 2) A3) (insert (x'', y'', zt - 2) A3) :=
    walk_bottom_to_side_up hA3 hside2 (by omega)
      (by simp only [A3, Finset.mem_union, mem_colInterval_mk]; push Not
          exact ⟨⟨hdisj0 (zb + 2) (by omega) (by omega), fun _ ↦ by omega⟩,
            notMem_colInterval_of_ne h01⟩)
      (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
      (fun z h1 h2 ↦ by
        simp only [A3, Finset.mem_union]; push Not
        exact ⟨⟨hdisj2 z (by omega) (by omega), notMem_colInterval_of_ne h20⟩,
          notMem_colInterval_of_ne h21⟩)
  -- Step 4: (0, zb + 3) → (2, zt - 3)
  let A4 := B ∪ colInterval x y (zb + 4) zt ∪ colInterval x' y' (zt - 2) (zt - 1) ∪
    colInterval x'' y'' (zt - 2) (zt - 2)
  have hA4 : IsConnected A4 :=
    isConnected_union_colInterval (isConnected_two_col hB hside1 hhead' (by omega))
      le_rfl le_rfl (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))) (gridAdj_horiz hside2)
  have hseq4 : IsMoveSeq (zt - 3 - (zb + 3)).toNat
      (insert (x, y, zb + 3) A4) (insert (x'', y'', zt - 3) A4) :=
    walk_bottom_to_side_up hA4 hside2 (by omega)
      (by simp only [A4, Finset.mem_union, mem_colInterval_mk]; push Not
          exact ⟨⟨⟨hdisj0 (zb + 3) (by omega) (by omega), fun _ ↦ by omega⟩,
            notMem_colInterval_of_ne h01⟩, notMem_colInterval_of_ne h02⟩)
      (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))))
      (fun z h1 h2 ↦ by
        simp only [A4, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨⟨hdisj2 z (by omega) (by omega), notMem_colInterval_of_ne h20⟩,
          notMem_colInterval_of_ne h21⟩, fun _ ↦ by omega⟩)
  -- Step 5: (0, zb + 4) → (2, zt - 4)
  let A5 := B ∪ colInterval x y (zb + 5) zt ∪ colInterval x' y' (zt - 2) (zt - 1) ∪
    colInterval x'' y'' (zt - 3) (zt - 2)
  have hA5 : IsConnected A5 :=
    isConnected_union_colInterval (isConnected_two_col hB hside1 hhead' (by omega))
      (by omega : zt - 3 ≤ zt - 2) le_rfl (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))) (gridAdj_horiz hside2)
  have hseq5 : IsMoveSeq (zt - 4 - (zb + 4)).toNat
      (insert (x, y, zb + 4) A5) (insert (x'', y'', zt - 4) A5) :=
    walk_bottom_to_side_up hA5 hside2 (by omega)
      (by simp only [A5, Finset.mem_union, mem_colInterval_mk]; push Not
          exact ⟨⟨⟨hdisj0 (zb + 4) (by omega) (by omega), fun _ ↦ by omega⟩,
            notMem_colInterval_of_ne h01⟩, notMem_colInterval_of_ne h02⟩)
      (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))))
      (fun z h1 h2 ↦ by
        simp only [A5, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨⟨hdisj2 z (by omega) (by omega), notMem_colInterval_of_ne h20⟩,
          notMem_colInterval_of_ne h21⟩, fun _ ↦ by omega⟩)
  -- Step 6: slide (0, zt - 1) → (2, zt - 1) along (0, zt - 2), (2, zt - 2)
  let E6 := B ∪ colInterval x' y' (zt - 2) (zt - 1) ∪ {(x, y, zt)} ∪
    colInterval x y (zb + 5) (zt - 2) ∪ colInterval x'' y'' (zt - 4) (zt - 2)
  have hE6 : IsConnected E6 := by
    have h1 := isConnected_union_colInterval hB (by omega : zt - 2 ≤ zt - 1) le_rfl hhead'
      gridAdj_vert_pred
    have h2 : IsConnected (B ∪ colInterval x' y' (zt - 2) (zt - 1) ∪ {(x, y, zt)}) := by
      rw [Finset.union_singleton]
      exact isConnected_insert_of_adj h1 (Finset.mem_union_left _ hhead')
        (gridAdj_horiz (isSide_symm hside1))
    have h3 := isConnected_union_colInterval h2 (by omega : zb + 5 ≤ zt - 2) le_rfl
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩)))
      (gridAdj_horiz (isSide_symm hside1))
    exact isConnected_union_colInterval h3 (by omega : zt - 4 ≤ zt - 2) le_rfl
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, le_rfl⟩)) (gridAdj_horiz hside2)
  have hnot6 : (x, y, zt - 1) ∉ E6 := by
    simp only [E6, Finset.mem_union, Finset.mem_singleton, mem_colInterval_mk, Prod.mk.injEq]
    push Not
    exact ⟨⟨⟨⟨hdisj0 (zt - 1) (by omega) (by omega), notMem_colInterval_of_ne h01⟩,
      fun _ _ ↦ by omega⟩, fun _ ↦ by omega⟩, notMem_colInterval_of_ne h02⟩
  have hm6 : IsMove (insert (x, y, zt - 1) E6) (x, y, zt - 1) (x'', y'', zt - 1) := by
    refine isMove_horiz_slide hside2 (Or.inr (by omega : zt - 2 = zt - 1 - 1))
      (Finset.mem_insert_self _ _) ?_ ?_ ?_ (by rw [Finset.erase_insert hnot6]; exact hE6)
    · rw [Finset.mem_insert]; push Not
      refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; exact h20 (Prod.ext h.1 h.2.1), ?_⟩
      simp only [E6, Finset.mem_union, Finset.mem_singleton, mem_colInterval_mk, Prod.mk.injEq]
      push Not
      exact ⟨⟨⟨⟨hdisj2 (zt - 1) (by omega) le_rfl, notMem_colInterval_of_ne h21⟩,
        fun h1 h2 _ ↦ h20 (Prod.ext h1 h2)⟩, notMem_colInterval_of_ne h20⟩, fun _ ↦ by omega⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, le_rfl⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, le_rfl⟩))
  -- Step 7: slide (0, zt) → (0, zt - 1) along (1, zt) ∈ B, (1, zt - 1)
  let E7 := B ∪ colInterval x' y' (zt - 2) (zt - 1) ∪ colInterval x y (zb + 5) (zt - 2) ∪
    colInterval x'' y'' (zt - 4) (zt - 1)
  have hE7 : IsConnected E7 := by
    have h1 := isConnected_union_colInterval hB (by omega : zt - 2 ≤ zt - 1) le_rfl hhead'
      gridAdj_vert_pred
    have h2 := isConnected_union_colInterval h1 (by omega : zb + 5 ≤ zt - 2) le_rfl
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))
      (gridAdj_horiz (isSide_symm hside1))
    exact isConnected_union_colInterval h2 (by omega : zt - 4 ≤ zt - 2) (by omega : zt - 2 ≤ zt - 1)
      (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, le_rfl⟩)) (gridAdj_horiz hside2)
  have hnot7 : (x, y, zt) ∉ E7 := by
    simp only [E7, Finset.mem_union, mem_colInterval_mk]; push Not
    exact ⟨⟨⟨hdisj0 zt (by omega) le_rfl, notMem_colInterval_of_ne h01⟩,
      fun _ ↦ by omega⟩, notMem_colInterval_of_ne h02⟩
  have hm7 : IsMove (insert (x, y, zt) E7) (x, y, zt) (x, y, zt - 1) := by
    refine isMove_vert_slide_down hside1 (Finset.mem_insert_self _ _) ?_ ?_ ?_
      (by rw [Finset.erase_insert hnot7]; exact hE7)
    · rw [Finset.mem_insert]; push Not
      refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
      simp only [E7, Finset.mem_union, mem_colInterval_mk]; push Not
      exact ⟨⟨⟨hdisj0 (zt - 1) (by omega) (by omega), notMem_colInterval_of_ne h01⟩,
        fun _ ↦ by omega⟩, notMem_colInterval_of_ne h02⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hhead')))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, le_rfl⟩))))
  -- Fast structural Finset equalities via `insert_colInterval_*`
  have heq0 : B ∪ colInterval x y zb zt = insert (x, y, zb) A1 := by
    dsimp only [A1]; rw [← insert_colInterval_left (by omega : zb ≤ zt)]
    ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have heq12 : insert (x', y', zt - 1) A1 = insert (x, y, zb + 1) A2 := by
    dsimp only [A1, A2]
    have h1 := insert_colInterval_left (cx := x) (cy := y) (a := zb + 1) (b := zt) (by omega)
    rw [show zb + 1 + 1 = zb + 2 by omega] at h1
    rw [← h1, colInterval_singleton]
    ext c; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have heq23 : insert (x', y', zt - 2) A2 = insert (x, y, zb + 2) A3 := by
    dsimp only [A2, A3]
    have h1 := insert_colInterval_left (cx := x) (cy := y) (a := zb + 2) (b := zt) (by omega)
    rw [show zb + 2 + 1 = zb + 3 by omega] at h1
    have h2 := insert_colInterval_left (cx := x') (cy := y') (a := zt - 2) (b := zt - 1) (by omega)
    rw [show zt - 2 + 1 = zt - 1 by omega] at h2
    rw [← h1, ← h2]
    ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have heq34 : insert (x'', y'', zt - 2) A3 = insert (x, y, zb + 3) A4 := by
    dsimp only [A3, A4]
    have h1 := insert_colInterval_left (cx := x) (cy := y) (a := zb + 3) (b := zt) (by omega)
    rw [show zb + 3 + 1 = zb + 4 by omega] at h1
    rw [← h1, colInterval_singleton]
    ext c; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have heq45 : insert (x'', y'', zt - 3) A4 = insert (x, y, zb + 4) A5 := by
    dsimp only [A4, A5]
    have h1 := insert_colInterval_left (cx := x) (cy := y) (a := zb + 4) (b := zt) (by omega)
    rw [show zb + 4 + 1 = zb + 5 by omega] at h1
    have h2 := insert_colInterval_left (cx := x'') (cy := y'') (a := zt - 3) (b := zt - 2)
      (by omega)
    rw [show zt - 3 + 1 = zt - 2 by omega] at h2
    rw [← h1, ← h2]
    simp only [← Finset.singleton_union]
    ac_rfl
  have heq56 : insert (x'', y'', zt - 4) A5 = insert (x, y, zt - 1) E6 := by
    dsimp only [A5, E6]
    have h0a := insert_colInterval_right (cx := x) (cy := y) (a := zb + 5) (b := zt - 1) (by omega)
    rw [show zt - 1 - 1 = zt - 2 by omega] at h0a
    have h0b := insert_colInterval_right (cx := x) (cy := y) (a := zb + 5) (b := zt) (by omega)
    have h2 := insert_colInterval_left (cx := x'') (cy := y'') (a := zt - 4) (b := zt - 2)
      (by omega)
    rw [show zt - 4 + 1 = zt - 3 by omega] at h2
    rw [← h0b, ← h0a, ← h2]
    simp only [← Finset.singleton_union]
    ac_rfl
  have heq67 : insert (x'', y'', zt - 1) E6 = insert (x, y, zt) E7 := by
    dsimp only [E6, E7]
    have h2 := insert_colInterval_right (cx := x'') (cy := y'') (a := zt - 4) (b := zt - 1)
      (by omega)
    rw [show zt - 1 - 1 = zt - 2 by omega] at h2
    rw [← h2]
    simp only [← Finset.singleton_union]
    ac_rfl
  have heq7end : insert (x, y, zt - 1) E7 = catState B x y x' y' x'' y'' zb zt (zt - 2) := by
    dsimp only [E7, catState]
    have h0 := insert_colInterval_right (cx := x) (cy := y) (a := zb + 5) (b := zt - 1) (by omega)
    rw [show zt - 1 - 1 = zt - 2 by omega] at h0
    rw [show zt - 2 + 1 = zt - 1 by omega, show zt - 2 - 2 = zt - 4 by omega, ← h0]
    simp only [← Finset.singleton_union]
    ac_rfl
  have h67 : IsMoveSeq 2 (insert (x, y, zt - 1) E6) (catState B x y x' y' x'' y'' zb zt (zt - 2)) :=
    IsMoveSeq.cons hm6 (by
      rw [applyMove_insert hnot6, heq67]
      have h7 := hm7.toSeq
      rwa [applyMove_insert hnot7, heq7end] at h7)
  have hfull := ((((hseq1.trans (heq12 ▸ hseq2)).trans (heq23 ▸ hseq3)).trans
    (heq34 ▸ hseq4)).trans (heq45 ▸ hseq5)).trans (heq56 ▸ h67)
  rw [← heq0] at hfull
  exact ⟨_, by omega, hfull⟩

/-- Endgame from `catState ... (zb + 7)` to `B ∪ col1[zb+7..zt-1] ∪ col0[zb..zb+7]`
in `24` moves. -/
private theorem caterpillar_endgame_prep {B : Finset Coord} (hB : IsConnected B)
    {x y x' y' x'' y'' zb zt : ℤ}
    (hside1 : IsSide x y x' y') (hside2 : IsSide x y x'' y'') (hne12 : (x', y') ≠ (x'', y''))
    (hhead' : (x', y', zt) ∈ B)
    (hdisj0 : ∀ z, zb ≤ z → z ≤ zt → (x, y, z) ∉ B)
    (hdisj2 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x'', y'', z) ∉ B)
    (hge9 : zb + 9 ≤ zt) :
    IsMoveSeq 24 (catState B x y x' y' x'' y'' zb zt (zb + 7))
      (B ∪ colInterval x' y' (zb + 7) (zt - 1) ∪ colInterval x y zb (zb + 7)) := by
  have h01 := isSide_ne hside1
  have h02 := isSide_ne hside2
  have h20 := isSide_ne (isSide_symm hside2)
  have h21 : (x'', y'') ≠ (x', y') := hne12.symm
  let B' := B ∪ colInterval x' y' (zb + 7) (zt - 1)
  have hB' : IsConnected B' :=
    isConnected_union_colInterval hB (by omega : zb + 7 ≤ zt - 1) le_rfl hhead' gridAdj_vert_pred
  have hB'7 : (x', y', zb + 7) ∈ B' :=
    Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩)
  have hB'0 : ∀ z, zb ≤ z → z ≤ zt → (x, y, z) ∉ B' := by
    intro z h1 h2; simp only [B', Finset.mem_union]; push Not
    exact ⟨hdisj0 z h1 h2, notMem_colInterval_of_ne h01⟩
  have hB'2 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x'', y'', z) ∉ B' := by
    intro z h1 h2; simp only [B', Finset.mem_union]; push Not
    exact ⟨hdisj2 z h1 h2, notMem_colInterval_of_ne h21⟩
  have hconn_end : ∀ (a c : ℤ), a ≤ zb + 7 → zb + 6 ≤ c →
      IsConnected (B' ∪ colInterval x y a (zb + 8) ∪ colInterval x'' y'' c (zb + 8)) := by
    intro a c ha hc
    have h1 := isConnected_union_colInterval hB' ha (by omega : zb + 7 ≤ zb + 8) hB'7
      (gridAdj_horiz (isSide_symm hside1))
    by_cases hcb : c ≤ zb + 8
    · exact isConnected_union_colInterval h1 hcb le_rfl
        (Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, le_rfl⟩))
        (gridAdj_horiz hside2)
    · rw [colInterval_empty_of_gt (cx := x'') (cy := y'') (by omega), Finset.union_empty]; exact h1
  -- Step 1 (1 move): (2, zb+5) → (0, zb+4)
  let E1 := B' ∪ colInterval x y (zb + 5) (zb + 8) ∪ colInterval x'' y'' (zb + 6) (zb + 8)
  have hseq1 : IsMoveSeq 1 (insert (x'', y'', zb + 5) E1) (insert (x, y, zb + 4) E1) := by
    have h := walk_side_down_to_col (hconn_end (zb + 5) (zb + 6) (by omega) le_rfl)
      (isSide_symm hside2) (z₁ := zb + 5) (z₂ := zb + 4) (by omega)
      (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
      (fun z h1 h2 ↦ by
        simp only [Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hB'2 z (by omega) (by omega), notMem_colInterval_of_ne h20⟩, fun _ ↦ by omega⟩)
      (by
        simp only [Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hB'0 (zb + 4) (by omega) (by omega), fun _ ↦ by omega⟩,
          notMem_colInterval_of_ne h02⟩)
    rwa [show (zb + 5 - (zb + 4)).toNat = 1 by omega] at h
  -- Step 2 (3 moves): (2, zb+6) → (0, zb+3)
  let E2 := B' ∪ colInterval x y (zb + 4) (zb + 8) ∪ colInterval x'' y'' (zb + 7) (zb + 8)
  have hseq2 : IsMoveSeq 3 (insert (x'', y'', zb + 6) E2) (insert (x, y, zb + 3) E2) := by
    have h := walk_side_down_to_col (hconn_end (zb + 4) (zb + 7) (by omega) (by omega))
      (isSide_symm hside2) (z₁ := zb + 6) (z₂ := zb + 3) (by omega)
      (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
      (fun z h1 h2 ↦ by
        simp only [Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hB'2 z (by omega) (by omega), notMem_colInterval_of_ne h20⟩, fun _ ↦ by omega⟩)
      (by
        simp only [Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hB'0 (zb + 3) (by omega) (by omega), fun _ ↦ by omega⟩,
          notMem_colInterval_of_ne h02⟩)
    rwa [show (zb + 6 - (zb + 3)).toNat = 3 by omega] at h
  -- Step 3 (5 moves): (2, zb+7) → (0, zb+2)
  let E3 := B' ∪ colInterval x y (zb + 3) (zb + 8) ∪ colInterval x'' y'' (zb + 8) (zb + 8)
  have hseq3 : IsMoveSeq 5 (insert (x'', y'', zb + 7) E3) (insert (x, y, zb + 2) E3) := by
    have h := walk_side_down_to_col (hconn_end (zb + 3) (zb + 8) (by omega) (by omega))
      (isSide_symm hside2) (z₁ := zb + 7) (z₂ := zb + 2) (by omega)
      (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
      (fun z h1 h2 ↦ by
        simp only [Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hB'2 z (by omega) (by omega), notMem_colInterval_of_ne h20⟩, fun _ ↦ by omega⟩)
      (by
        simp only [Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hB'0 (zb + 2) (by omega) (by omega), fun _ ↦ by omega⟩,
          notMem_colInterval_of_ne h02⟩)
    rwa [show (zb + 7 - (zb + 2)).toNat = 5 by omega] at h
  -- Step 4 (7 moves): (2, zb+8) → (0, zb+1)
  let E4 := B' ∪ colInterval x y (zb + 2) (zb + 8) ∪ colInterval x'' y'' (zb + 9) (zb + 8)
  have hseq4 : IsMoveSeq 7 (insert (x'', y'', zb + 8) E4) (insert (x, y, zb + 1) E4) := by
    have h := walk_side_down_to_col (hconn_end (zb + 2) (zb + 9) (by omega) (by omega))
      (isSide_symm hside2) (z₁ := zb + 8) (z₂ := zb + 1) (by omega)
      (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
      (fun z h1 h2 ↦ by
        simp only [Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hB'2 z (by omega) (by omega), notMem_colInterval_of_ne h20⟩, fun _ ↦ by omega⟩)
      (by
        simp only [Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hB'0 (zb + 1) (by omega) (by omega), fun _ ↦ by omega⟩,
          notMem_colInterval_of_ne h02⟩)
    rwa [show (zb + 8 - (zb + 1)).toNat = 7 by omega] at h
  -- Step 5a (1 move): convex transition (0, zb+8) → (2, zb+7) via (0, zb+7) and empty (2, zb+8)
  let E5 := B' ∪ colInterval x y (zb + 1) (zb + 7)
  have hE5 : IsConnected E5 :=
    isConnected_union_colInterval hB' (by omega : zb + 1 ≤ zb + 7) le_rfl hB'7
      (gridAdj_horiz (isSide_symm hside1))
  have hnot5 : (x, y, zb + 8) ∉ E5 := by
    simp only [E5, Finset.mem_union, mem_colInterval_mk]; push Not
    exact ⟨hB'0 (zb + 8) (by omega) (by omega), fun _ ↦ by omega⟩
  have hm5a : IsMove (insert (x, y, zb + 8) E5) (x, y, zb + 8) (x'', y'', zb + 7) := by
    have hz : zb + 8 - 1 = zb + 7 := by omega
    have hnot_t : (x'', y'', zb + 7) ∉ insert (x, y, zb + 8) E5 := by
      rw [Finset.mem_insert]; push Not
      refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
      simp only [E5, Finset.mem_union]; push Not
      exact ⟨hB'2 (zb + 7) (by omega) (by omega), notMem_colInterval_of_ne h20⟩
    have hnot_e : (x'', y'', zb + 8) ∉ insert (x, y, zb + 8) E5 := by
      rw [Finset.mem_insert]; push Not
      refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; exact h20 (Prod.ext h.1 h.2.1), ?_⟩
      simp only [E5, Finset.mem_union]; push Not
      exact ⟨hB'2 (zb + 8) (by omega) (by omega), notMem_colInterval_of_ne h20⟩
    have h := isMove_convex_down_via_below hside2 (Finset.mem_insert_self _ _)
      (by simpa only [hz] using hnot_t)
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)))
      hnot_e (by rw [Finset.erase_insert hnot5]; exact hE5)
    rwa [hz] at h
  -- Step 5b (7 moves): (2, zb+7) → (0, zb)
  have hseq5b : IsMoveSeq 7 (insert (x'', y'', zb + 7) E5) (insert (x, y, zb) E5) := by
    have h := walk_side_down_to_col hE5 (isSide_symm hside2) (z₁ := zb + 7) (z₂ := zb) (by omega)
      (fun z h1 h2 ↦ Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨h1, h2⟩))
      (fun z h1 h2 ↦ by
        simp only [E5, Finset.mem_union]; push Not
        exact ⟨hB'2 z (by omega) (by omega), notMem_colInterval_of_ne h20⟩)
      (by
        simp only [E5, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨hB'0 zb le_rfl (by omega), fun _ ↦ by omega⟩)
    rwa [show (zb + 7 - zb).toNat = 7 by omega] at h
  -- Fast structural Finset equalities
  have heq0 : catState B x y x' y' x'' y'' zb zt (zb + 7) = insert (x'', y'', zb + 5) E1 := by
    dsimp only [catState, E1, B']
    have h2 := insert_colInterval_left (cx := x'') (cy := y'') (a := zb + 5) (b := zb + 8)
      (by omega)
    rw [show zb + 5 + 1 = zb + 6 by omega] at h2
    rw [show zb + 7 + 1 = zb + 8 by omega, show zb + 7 - 2 = zb + 5 by omega, ← h2]
    ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have heq12 : insert (x, y, zb + 4) E1 = insert (x'', y'', zb + 6) E2 := by
    dsimp only [E1, E2]
    have h0 := insert_colInterval_left (cx := x) (cy := y) (a := zb + 4) (b := zb + 8) (by omega)
    rw [show zb + 4 + 1 = zb + 5 by omega] at h0
    have h2 := insert_colInterval_left (cx := x'') (cy := y'') (a := zb + 6) (b := zb + 8)
      (by omega)
    rw [show zb + 6 + 1 = zb + 7 by omega] at h2
    rw [← h0, ← h2]
    ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have heq23 : insert (x, y, zb + 3) E2 = insert (x'', y'', zb + 7) E3 := by
    dsimp only [E2, E3]
    have h0 := insert_colInterval_left (cx := x) (cy := y) (a := zb + 3) (b := zb + 8) (by omega)
    rw [show zb + 3 + 1 = zb + 4 by omega] at h0
    have h2 := insert_colInterval_left (cx := x'') (cy := y'') (a := zb + 7) (b := zb + 8)
      (by omega)
    rw [show zb + 7 + 1 = zb + 8 by omega] at h2
    rw [← h0, ← h2]
    ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have heq34 : insert (x, y, zb + 2) E3 = insert (x'', y'', zb + 8) E4 := by
    dsimp only [E3, E4]
    have h0 := insert_colInterval_left (cx := x) (cy := y) (a := zb + 2) (b := zb + 8) (by omega)
    rw [show zb + 2 + 1 = zb + 3 by omega] at h0
    rw [← h0, colInterval_singleton, colInterval_empty_of_gt (cx := x'') (cy := y'') (by omega),
      Finset.union_empty]
    ext c; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have heq45 : insert (x, y, zb + 1) E4 = insert (x, y, zb + 8) E5 := by
    dsimp only [E4, E5]
    rw [colInterval_empty_of_gt (cx := x'') (cy := y'') (by omega), Finset.union_empty]
    have h0a := insert_colInterval_left (cx := x) (cy := y) (a := zb + 1) (b := zb + 8) (by omega)
    rw [show zb + 1 + 1 = zb + 2 by omega] at h0a
    have h0b := insert_colInterval_right (cx := x) (cy := y) (a := zb + 1) (b := zb + 8) (by omega)
    rw [show zb + 8 - 1 = zb + 7 by omega] at h0b
    rw [← Finset.union_insert, h0a, ← Finset.union_insert, h0b]
  have heq5end : insert (x, y, zb) E5 =
      B ∪ colInterval x' y' (zb + 7) (zt - 1) ∪ colInterval x y zb (zb + 7) := by
    dsimp only [E5, B']
    have h0 := insert_colInterval_left (cx := x) (cy := y) (a := zb) (b := zb + 7) (by omega)
    rw [← h0]
    ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hseq5 : IsMoveSeq 8 (insert (x, y, zb + 8) E5) (insert (x, y, zb) E5) :=
    IsMoveSeq.cons hm5a (by rw [applyMove_insert hnot5]; exact hseq5b)
  rw [heq0, ← heq5end]
  exact (((hseq1.trans (heq12 ▸ hseq2)).trans (heq23 ▸ hseq3)).trans (heq34 ▸ hseq4)).trans
    (heq45 ▸ hseq5)

/-- **Pillar shove reachability and safety** (`main.tex:331-334`): Let
$P = \langle x, y, z_b .. z_t \rangle$ ($z_b < z_t$) be a non-cut subpillar of a valid nonnegative
configuration $\C$, with $(x', y', z_t) \in \C$ and two distinct sides $(x', y')$, $(x'', y'')$ of
$P$ empty on $[z_b, z_t - 1]$. Then $\shove(\C, P, (x', y'))$ is reachable in at most
$14 (z_t - z_b) + 65$ valid sliding-cube moves, is nonnegative, decreases $Z_\C$ by $z_t - z_b$,
reduces both `configPotential` (by at least $10 (z_t - z_b)$) and `repairedConfigPotential` (by at
least $27 (z_t - z_b)$), and is safe ($m \le 8 (\Pi_\C - \Pi_{\C'})$). -/
theorem pillar_shove_reachable {C : Finset Coord} (hnn : IsNonneg C)
    {P : Subpillar} (hPsub : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hlt : P.zb < P.zt) {x' y' x'' y'' : ℤ}
    (hside1 : IsSide P.x P.y x' y') (hside2 : IsSide P.x P.y x'' y'')
    (hne12 : (x', y') ≠ (x'', y''))
    (hhead' : (x', y', P.zt) ∈ C)
    (hempty1 : ∀ z : ℤ, P.zb ≤ z → z ≤ P.zt - 1 → (x', y', z) ∉ C)
    (hempty2 : ∀ z : ℤ, P.zb ≤ z → z ≤ P.zt - 1 → (x'', y'', z) ∉ C) :
    ∃ m : ℕ, m ≤ 14 * (P.zt - P.zb).toNat + 65 ∧
      IsMoveSeq m C (shove C P x' y') ∧
      IsNonneg (shove C P x' y') ∧
      coordSumZ (shove C P x' y') = coordSumZ C - (P.zt - P.zb) ∧
      configPotential (shove C P x' y') + 10 * (P.zt - P.zb) ≤ configPotential C ∧
      repairedConfigPotential (shove C P x' y') + 27 * (P.zt - P.zb) ≤
        repairedConfigPotential C ∧
      (m : ℤ) ≤ 8 * (configPotential C - configPotential (shove C P x' y')) := by
  have hshove_nn := shove_nonneg hnn hPsub hhead'
  have hZ := coordSumZ_shove hPsub hside1 hempty1
  have hpot := configPotential_shove_le hnn hPsub hlt hside1 hhead' hempty1
  have hrpot := repairedConfigPotential_shove_le hnn hPsub hlt hside1 hhead' hempty1
  by_cases hshort : P.zt - P.zb ≤ 8
  · obtain ⟨m, hm, hseq⟩ := pillar_shove_short_reachable hPsub hPnc hlt hside1 hhead' hempty1
    have hle_m : m ≤ 14 * (P.zt - P.zb).toNat + 65 := by
      have h1 : (P.zt - P.zb).toNat ≤ 8 := by omega
      have h2 : 1 ≤ (P.zt - P.zb).toNat := by omega
      nlinarith
    have hsafe : (m : ℤ) ≤ 8 * (configPotential C - configPotential (shove C P x' y')) := by
      have h1 : (P.zt - P.zb).toNat ≤ 8 := by omega
      have h2 : 1 ≤ (P.zt - P.zb).toNat := by omega
      have : m ≤ 80 * (P.zt - P.zb).toNat := by nlinarith
      omega
    exact ⟨m, hle_m, hseq, hshove_nn, hZ, hpot, hrpot, hsafe⟩
  · have hge9 : P.zb + 9 ≤ P.zt := by omega
    let B := C \ P.cubes
    have hhead'B : (x', y', P.zt) ∈ B := by
      refine Finset.mem_sdiff.mpr ⟨hhead', fun hm ↦ ?_⟩
      rw [Subpillar.mem_cubes_iff] at hm
      exact isSide_ne (isSide_symm hside1) (Prod.ext hm.1 hm.2.1)
    have hB : IsConnected B := hPnc.connected_of_nonempty ⟨_, hhead'B⟩
    have hdisj0 : ∀ z, P.zb ≤ z → z ≤ P.zt → (P.x, P.y, z) ∉ B := fun z h1 h2 hm ↦
      (Finset.mem_sdiff.mp hm).2 ((Subpillar.mem_cubes_iff P _).mpr ⟨rfl, rfl, h1, h2⟩)
    have hdisj1 : ∀ z, P.zb ≤ z → z ≤ P.zt - 1 → (x', y', z) ∉ B := fun z h1 h2 hm ↦
      hempty1 z h1 h2 (Finset.mem_sdiff.mp hm).1
    have hdisj2 : ∀ z, P.zb ≤ z → z ≤ P.zt - 1 → (x'', y'', z) ∉ B := fun z h1 h2 hm ↦
      hempty2 z h1 h2 (Finset.mem_sdiff.mp hm).1
    have hstart : C = B ∪ colInterval P.x P.y P.zb P.zt := by
      ext c; simp only [B, Finset.mem_union, Finset.mem_sdiff, mem_colInterval_iff,
        Subpillar.mem_cubes_iff]
      by_cases hc : c.1 = P.x ∧ c.2.1 = P.y ∧ P.zb ≤ c.2.2 ∧ c.2.2 ≤ P.zt
      · exact ⟨fun _ ↦ Or.inr hc, fun _ ↦ hPsub.subset ((Subpillar.mem_cubes_iff P c).mpr hc)⟩
      · simp [hc]
    obtain ⟨m1, hm1, hseq1⟩ :=
      caterpillar_init hB hside1 hside2 hne12 hhead'B hdisj0 hdisj1 hdisj2 hge9
    have hseq2 := caterpillar_loop hB hside1 hside2 hne12 hhead'B hdisj0 hdisj1 hdisj2
      (k₁ := P.zt - 2) (k₂ := P.zb + 7) le_rfl (by omega) le_rfl
    have hseq3 := caterpillar_endgame_prep hB hside1 hside2 hne12 hhead'B hdisj0 hdisj2 hge9
    let Cend := B ∪ colInterval x' y' (P.zb + 7) (P.zt - 1) ∪ colInterval P.x P.y P.zb (P.zb + 7)
    let Q : Subpillar := ⟨P.x, P.y, P.zb, P.zb + 7, by omega⟩
    have hQsub : IsSubpillar Cend Q := by
      rw [isSubpillar_iff]
      intro c hc; rw [Subpillar.mem_cubes_iff] at hc
      exact Finset.mem_union_right _ (mem_colInterval_iff.mpr hc)
    have hQnc : IsNonCutSet Cend Q.cubes := by
      rw [isNonCutSet_iff]; right
      have hsdiff : Cend \ Q.cubes = B ∪ colInterval x' y' (P.zb + 7) (P.zt - 1) := by
        ext ⟨cx, cy, cz⟩
        simp only [Cend, Q, Finset.mem_sdiff, Finset.mem_union, mem_colInterval_iff,
          Subpillar.mem_cubes_iff]
        constructor
        · rintro ⟨(h | h) | h, hnot⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact (hnot h).elim
        · rintro (h | h)
          · exact ⟨Or.inl (Or.inl h), fun hq ↦ hdisj0 cz hq.2.2.1 (by omega)
              (hq.1 ▸ hq.2.1 ▸ h)⟩
          · exact ⟨Or.inl (Or.inr h), fun hq ↦ isSide_ne hside1
              (Prod.ext (hq.1.symm.trans h.1) (hq.2.1.symm.trans h.2.1))⟩
      rw [hsdiff]
      exact isConnected_union_colInterval hB (by omega : P.zb + 7 ≤ P.zt - 1) le_rfl hhead'B
        gridAdj_vert_pred
    have hQhead' : (x', y', Q.zt) ∈ Cend :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_colInterval_mk.mpr ⟨le_rfl, by dsimp [Q]; omega⟩))
    have hQempty : ∀ z : ℤ, Q.zb ≤ z → z ≤ Q.zt - 1 → (x', y', z) ∉ Cend := by
      intro z h1 h2
      dsimp only [Q] at h1 h2
      simp only [Cend, Finset.mem_union, mem_colInterval_mk]; push Not
      exact ⟨⟨hdisj1 z h1 (by omega), fun _ ↦ by omega⟩,
        notMem_colInterval_of_ne (isSide_ne (isSide_symm hside1))⟩
    obtain ⟨m4, hm4, hseq4⟩ := pillar_shove_short_reachable hQsub hQnc (by dsimp [Q]; omega)
      hside1 hQhead' hQempty
    have hshove_eq : shove Cend Q x' y' = shove C P x' y' := by
      ext ⟨cx, cy, cz⟩
      simp only [Cend, Q, B, mem_shove_iff, Finset.mem_union, Finset.mem_sdiff, mem_colInterval_iff,
        Subpillar.mem_cubes_iff, Prod.mk.injEq]
      constructor
      · rintro (⟨((h | h) | h), hnot⟩ | h | ⟨rfl, rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h.1, h.2.1, by omega, h.2.2.2⟩)
        · exact (hnot h).elim
        · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, by omega⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · rintro (⟨hcC, hcnotP⟩ | h | ⟨rfl, rfl, rfl⟩)
        · exact Or.inl ⟨Or.inl (Or.inl ⟨hcC, hcnotP⟩), fun hq ↦ hcnotP ⟨hq.1, hq.2.1, hq.2.2.1,
            by omega⟩⟩
        · by_cases hz : P.zb + 7 ≤ cz
          · exact Or.inl ⟨Or.inl (Or.inr ⟨h.1, h.2.1, hz, h.2.2.2⟩),
              fun hq ↦ isSide_ne hside1 (Prod.ext (hq.1.symm.trans h.1) (hq.2.1.symm.trans h.2.1))⟩
          · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, by omega⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    have hm4_le : m4 ≤ 106 := by
      dsimp only [Q] at hm4
      rw [show (P.zb + 7 - P.zb).toNat = 7 by omega] at hm4
      omega
    refine ⟨m1 + 8 * (P.zt - 2 - (P.zb + 7)).toNat + 24 + m4, ?_, ?_, hshove_nn, hZ, hpot, hrpot,
      ?_⟩
    · omega
    · have hall := ((hseq1.trans hseq2).trans hseq3).trans hseq4
      rwa [← hstart, hshove_eq] at hall
    · omega

/-- **Operation (e)** (`enum:pillar_f`, `main.tex:337-341`): if `P` is a non-cut subpillar of a
valid nonnegative configuration `C` to which operation (a) does not apply and `AppliesE C P` holds,
then (after unlocking `P`'s head if necessary) the subpillar `⟨P.x, P.y, P.zb, P'.zb⟩` admits a
pillar shove in at most `14 * (P'.zb - P.zb).toNat + 66` valid moves, preserving nonnegativity,
decreasing `coordSumZ` by `P'.zb - P.zb`, and reducing `repairedConfigPotential` by at least
`12 * (P'.zb - P.zb)` safely
(`m ≤ 8 * (repairedConfigPotential C - repairedConfigPotential C')`). -/
theorem operationE_move {C : Finset Coord} (hval : IsValidConfig C)
    {P : Subpillar} (hPsub : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hnotA : ¬ AppliesA C P) (hE : AppliesE C P) :
    ∃ (P' : Subpillar) (m : ℕ) (C' : Finset Coord),
      IsSideAdjSubpillar C P P' ∧ P.zb < P'.zb ∧
      m ≤ 14 * (P'.zb - P.zb).toNat + 66 ∧
      IsMoveSeq m C C' ∧ IsNonneg C' ∧
      coordSumZ C' = coordSumZ C - (P'.zb - P.zb) ∧
      repairedConfigPotential C' + 12 * (P'.zb - P.zb) ≤ repairedConfigPotential C ∧
      (m : ℤ) ≤ 8 * (repairedConfigPotential C - repairedConfigPotential C') := by
  obtain ⟨huniq, P', hP'adj, hP'lt, hP'min, x'', y'', hside'', hne'', hnot''⟩ := appliesE_iff.mp hE
  obtain ⟨hP'p, hside1, hov⟩ := isSideAdjPillar_iff_overlap.mp hP'adj
  have hP'le := P'.hle
  have hS_le : P'.zb ≤ P.zt := by
    have : P'.zb ≤ max P.zb P'.zb := le_max_right _ _
    have : min P.zt P'.zt ≤ P.zt := min_le_left _ _
    omega
  let S : Subpillar := ⟨P.x, P.y, P.zb, P'.zb, by omega⟩
  have hSsub : IsSubpillar C S := by
    rw [isSubpillar_iff]
    intro c hc
    rw [Subpillar.mem_cubes_iff] at hc
    exact hPsub.subset ((Subpillar.mem_cubes_iff P c).mpr
      ⟨hc.1, hc.2.1, hc.2.2.1, by dsimp [S] at hc; omega⟩)
  have hhead' : (P'.x, P'.y, S.zt) ∈ C := hP'p.subset P'.bottom_mem_cubes
  have hempty1 : ∀ z : ℤ, S.zb ≤ z → z ≤ S.zt - 1 → (P'.x, P'.y, z) ∉ C := by
    intro z hz1 hz2 hc
    let Q := pillarOf C (P'.x, P'.y, z) hc
    have hQp := pillarOf_isPillar hc
    have hQc := (Subpillar.mem_cubes_iff Q _).mp (mem_pillarOf hc)
    dsimp only at hQc
    have hQadj : IsSideAdjSubpillar C P Q := isSideAdjPillar_iff_overlap.mpr
      ⟨hQp, by rw [← hQc.1, ← hQc.2.1]; exact hside1, by dsimp [S] at hz1 hz2; omega⟩
    have hQP' : Q = P' := huniq P'.x P'.y hside1 Q P' hQadj hP'adj hQc.1.symm hQc.2.1.symm rfl rfl
    have hQzb : Q.zb = P'.zb := congrArg Subpillar.zb hQP'
    dsimp [S] at hz2
    omega
  have hempty2 : ∀ z : ℤ, S.zb ≤ z → z ≤ S.zt - 1 → (x'', y'', z) ∉ C := by
    intro z hz1 hz2 hc
    let Q := pillarOf C (x'', y'', z) hc
    have hQp := pillarOf_isPillar hc
    have hQc := (Subpillar.mem_cubes_iff Q _).mp (mem_pillarOf hc)
    dsimp only at hQc
    have hQadj : IsSideAdjSubpillar C P Q := isSideAdjPillar_iff_overlap.mpr
      ⟨hQp, by rw [← hQc.1, ← hQc.2.1]; exact hside'', by dsimp [S] at hz1 hz2; omega⟩
    have hQgt : P.zb < Q.zb := by
      by_contra hle
      exact hnot'' (hQp.subset ((Subpillar.mem_cubes_iff Q _).mpr
        ⟨hQc.1, hQc.2.1, by dsimp only; omega, by dsimp only [S] at hz1; dsimp only; omega⟩))
    have hmin := hP'min Q hQadj hQgt
    dsimp [S] at hz2
    omega
  by_cases hSnc : IsNonCutSet C S.cubes
  · obtain ⟨m, hm_le, hseq, hnn', hZ, _, hrpot, _⟩ := pillar_shove_reachable hval.nonneg
      hSsub hSnc (by dsimp [S]; exact hP'lt) hside1 hside'' (Ne.symm hne'') hhead'
      hempty1 hempty2
    have hSzb_eq : S.zb = P.zb := rfl
    have hSzt_eq : S.zt = P'.zb := rfl
    rw [hSzb_eq, hSzt_eq] at hm_le hZ hrpot
    have hm_le' : m ≤ 14 * (P'.zb - P.zb).toNat + 66 := by omega
    have hrpot' : repairedConfigPotential (shove C S P'.x P'.y) + 12 * (P'.zb - P.zb) ≤
        repairedConfigPotential C := by
      have hpos : 1 ≤ P'.zb - P.zb := by omega
      nlinarith
    have hsafe : (m : ℤ) ≤ 8 * (repairedConfigPotential C -
        repairedConfigPotential (shove C S P'.x P'.y)) := by
      have h1 : 1 ≤ (P'.zb - P.zb).toNat := by omega
      have h2 : (m : ℤ) ≤ 80 * (P'.zb - P.zb) := by
        have : m ≤ 80 * (P'.zb - P.zb).toNat := by nlinarith
        omega
      omega
    exact ⟨P', m, shove C S P'.x P'.y, hP'adj, hP'lt, hm_le', hseq, hnn', hZ, hrpot', hsafe⟩
  · have hSlt : P'.zb < P.zt := by
      by_contra hge
      have heq : P'.zb = P.zt := by omega
      have hScubes : S.cubes = P.cubes := by
        ext c; simp only [S, Subpillar.mem_cubes_iff, heq]
      exact hSnc (by rwa [hScubes])
    let U : Subpillar := ⟨P.x, P.y, P'.zb + 1, P.zt, by omega⟩
    have hPU_split : C \ S.cubes = (C \ P.cubes) ∪ U.cubes := by
      ext c
      simp only [S, U, Finset.mem_sdiff, Finset.mem_union, Subpillar.mem_cubes_iff]
      constructor
      · rintro ⟨hcC, hcnotS⟩
        by_cases hcP : c.1 = P.x ∧ c.2.1 = P.y ∧ P.zb ≤ c.2.2 ∧ c.2.2 ≤ P.zt
        · right; refine ⟨hcP.1, hcP.2.1, ?_, hcP.2.2.2⟩
          by_contra hle; exact hcnotS ⟨hcP.1, hcP.2.1, hcP.2.2.1, by omega⟩
        · exact Or.inl ⟨hcC, hcP⟩
      · rintro (⟨hcC, hcnotP⟩ | hcU)
        · exact ⟨hcC, fun hcS ↦ hcnotP ⟨hcS.1, hcS.2.1, hcS.2.2.1, by omega⟩⟩
        · exact ⟨hPsub.subset ((Subpillar.mem_cubes_iff P c).mpr ⟨hcU.1, hcU.2.1, by omega,
            hcU.2.2.2⟩), fun hcS ↦ by omega⟩
    have hne_sdiff : (C \ P.cubes).Nonempty :=
      ⟨(P'.x, P'.y, P'.zb), Finset.mem_sdiff.mpr ⟨hhead',
        Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) P'.bottom_mem_cubes⟩⟩
    have hbase_conn : IsConnected (C \ P.cubes) := hPnc.connected_of_nonempty hne_sdiff
    have hnadj_U : ¬ SetsAdj U.cubes (C \ P.cubes) := by
      intro hadj
      apply hSnc
      rw [isNonCutSet_iff]; right
      rw [hPU_split]
      exact isConnected_union hbase_conn (isConnected_subpillar U)
        (Or.inr (setsAdj_iff.mpr (by
          obtain ⟨u, hu, v, hv, huv⟩ := setsAdj_iff.mp hadj
          exact ⟨v, hv, u, hu, gridAdj_symm huv⟩)))
    have hP'zt : P'.zt = P'.zb := by
      by_contra hne
      have hgt : P'.zb + 1 ≤ P'.zt := by omega
      have hmemP' : (P'.x, P'.y, P'.zb + 1) ∈ C \ P.cubes := Finset.mem_sdiff.mpr
        ⟨hP'p.subset ((Subpillar.mem_cubes_iff P' _).mpr ⟨rfl, rfl, by dsimp only; omega, hgt⟩),
          Finset.disjoint_right.mp (sideAdj_disjoint hP'adj)
            ((Subpillar.mem_cubes_iff P' _).mpr ⟨rfl, rfl, by dsimp only; omega, hgt⟩)⟩
      have hmemU : (P.x, P.y, P'.zb + 1) ∈ U.cubes :=
        (Subpillar.mem_cubes_iff U _).mpr ⟨rfl, rfl, le_rfl, hSlt⟩
      exact hnadj_U (setsAdj_iff.mpr ⟨_, hmemU, _, hmemP', gridAdj_horiz hside1⟩)
    have hP'top : IsTopmostAdjSubpillar C P P' := by
      refine isTopmostAdjPillar_iff.mpr ⟨hP'adj, fun Q hQ hx hy ↦ ?_⟩
      have hQP' : Q = P' := huniq P'.x P'.y hside1 Q P' hQ hP'adj hx hy rfl rfl
      subst hQP'; exact le_rfl
    have hPzt_eq : P.zt = P'.zb + 1 := by
      have hge : P.zt - 1 ≤ P'.zt := by
        by_contra hlt; exact hnotA (appliesA_iff.mpr ⟨P', hP'top, by omega⟩)
      omega
    let hd : Coord := (P.x, P.y, P.zt)
    let hd' : Coord := (P'.x, P'.y, P.zt)
    have hhd_U : hd ∈ U.cubes :=
      (Subpillar.mem_cubes_iff U hd).mpr ⟨rfl, rfl, by dsimp [U, hd]; omega, le_rfl⟩
    have hhd'_notC : hd' ∉ C := by
      intro hc
      have hnotP : hd' ∉ P.cubes := by
        intro hp; rw [Subpillar.mem_cubes_iff] at hp
        exact isSide_ne hside1 (Prod.ext hp.1.symm hp.2.1.symm)
      exact hnadj_U (setsAdj_iff.mpr ⟨hd, hhd_U, hd', Finset.mem_sdiff.mpr ⟨hc, hnotP⟩,
        gridAdj_horiz hside1⟩)
    have hEhd_eq : C.erase hd = (C \ P.cubes) ∪ S.cubes := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Subpillar.mem_cubes_iff]
      constructor
      · rintro ⟨hchd, hcC⟩
        by_cases hcP : c.1 = P.x ∧ c.2.1 = P.y ∧ P.zb ≤ c.2.2 ∧ c.2.2 ≤ P.zt
        · right
          have hcz : c.2.2 ≠ P.zt := fun hz ↦ hchd (by
            rcases c with ⟨cx, cy, cz⟩; simp only [Prod.mk.injEq, hd]; exact ⟨hcP.1, hcP.2.1, hz⟩)
          exact ⟨hcP.1, hcP.2.1, hcP.2.2.1, by dsimp [S]; omega⟩
        · exact Or.inl ⟨hcC, hcP⟩
      · rintro (⟨hcC, hcnotP⟩ | hcS)
        · exact ⟨fun h ↦ hcnotP (by rw [h]; exact ⟨rfl, rfl, P.hle, le_rfl⟩), hcC⟩
        · exact ⟨fun h ↦ by
              have := congrArg (fun q : Coord ↦ q.2.2) h
              dsimp [hd, S] at this hcS; omega,
            hSsub.subset ((Subpillar.mem_cubes_iff S c).mpr hcS)⟩
    have hEhd_conn : IsConnected (C.erase hd) := by
      rw [hEhd_eq]
      refine isConnected_union hbase_conn (isConnected_subpillar S) (Or.inr (setsAdj_iff.mpr
        ⟨(P'.x, P'.y, P'.zb), Finset.mem_sdiff.mpr ⟨hhead',
          Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) P'.bottom_mem_cubes⟩,
          (P.x, P.y, P'.zb), (Subpillar.mem_cubes_iff S _).mpr ⟨rfl, rfl, by dsimp [S]; omega,
            le_rfl⟩, gridAdj_horiz (isSide_symm hside1)⟩))
    let a : Coord := (P.x, P.y, P'.zb)
    let b : Coord := (P'.x, P'.y, P'.zb)
    have hcyc : IsFourCycle hd hd' b a := by
      rw [isFourCycle_iff]
      refine ⟨fun h ↦ isSide_ne hside1 (Prod.ext (congrArg (fun q : Coord ↦ q.1) h)
          (congrArg (fun q : Coord ↦ q.2.1) h)),
        fun h ↦ isSide_ne (isSide_symm hside1) (Prod.ext (congrArg (fun q : Coord ↦ q.1) h)
          (congrArg (fun q : Coord ↦ q.2.1) h)),
        gridAdj_horiz hside1, ?_, gridAdj_horiz (isSide_symm hside1), ?_⟩
      · rw [gridAdj_iff]; dsimp [hd', b]; rw [hPzt_eq]; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [a, hd]; rw [hPzt_eq]; ring_nf; norm_num
    have haC : a ∈ C := hSsub.subset ((Subpillar.mem_cubes_iff S a).mpr
      ⟨rfl, rfl, by dsimp [S, a]; omega, le_rfl⟩)
    have hmove : IsMove C hd hd' :=
      isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hPsub.subset P.top_mem_cubes, hhd'_notC, a, b,
        hcyc, haC, hhead'⟩), hEhd_conn⟩
    let C₁ := applyMove C hd hd'
    have hnn₁ : IsNonneg C₁ := by
      rw [isNonneg_iff]; intro c hc
      rcases mem_applyMove.mp hc with rfl | ⟨_, hcC⟩
      · have h1 := hval.nonneg.mem hhead'
        have h2 := hval.nonneg.mem (hPsub.subset P.top_mem_cubes)
        exact ⟨h1.1, h1.2.1, h2.2.2⟩
      · exact hval.nonneg.mem hcC
    have hSsub₁ : IsSubpillar C₁ S := by
      rw [isSubpillar_iff]
      intro c hc
      refine mem_applyMove.mpr (Or.inr ⟨fun h ↦ ?_, hSsub.subset hc⟩)
      rw [Subpillar.mem_cubes_iff] at hc
      have := congrArg (fun q : Coord ↦ q.2.2) h
      dsimp [hd, S] at this hc; omega
    have hSnc₁ : IsNonCutSet C₁ S.cubes := by
      rw [isNonCutSet_iff]; right
      have hsdiff : C₁ \ S.cubes = insert hd' (C \ P.cubes) := by
        ext c
        simp only [C₁, Finset.mem_sdiff, mem_applyMove, Finset.mem_insert, Subpillar.mem_cubes_iff]
        constructor
        · rintro ⟨rfl | ⟨hchd, hcC⟩, hcnotS⟩
          · exact Or.inl rfl
          · right; refine ⟨hcC, fun hcP ↦ ?_⟩
            have hcz : c.2.2 ≠ P.zt := fun hz ↦ hchd (by
              rcases c with ⟨cx, cy, cz⟩; simp only [Prod.mk.injEq, hd]; exact ⟨hcP.1, hcP.2.1, hz⟩)
            exact hcnotS ⟨hcP.1, hcP.2.1, hcP.2.2.1, by dsimp [S]; omega⟩
        · rintro (rfl | ⟨hcC, hcnotP⟩)
          · exact ⟨Or.inl rfl, fun hcS ↦ isSide_ne hside1 (Prod.ext hcS.1.symm hcS.2.1.symm)⟩
          · exact ⟨Or.inr ⟨fun h ↦ hcnotP (by rw [h]; exact ⟨rfl, rfl, P.hle, le_rfl⟩), hcC⟩,
              fun hcS ↦ by
                dsimp [S] at hcS
                exact hcnotP ⟨hcS.1, hcS.2.1, hcS.2.2.1, by omega⟩⟩
      rw [hsdiff]
      refine isConnected_insert_of_adj hbase_conn (Finset.mem_sdiff.mpr ⟨hhead',
        Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) P'.bottom_mem_cubes⟩) ?_
      rw [gridAdj_iff]; dsimp [S, hd']; rw [hPzt_eq]; ring_nf; norm_num
    have hhead'₁ : (P'.x, P'.y, S.zt) ∈ C₁ := by
      refine mem_applyMove.mpr (Or.inr ⟨fun h ↦ ?_, hhead'⟩)
      have := congrArg (fun q : Coord ↦ q.2.2) h
      dsimp [S, hd] at this; omega
    have hempty1₁ : ∀ z : ℤ, S.zb ≤ z → z ≤ S.zt - 1 → (P'.x, P'.y, z) ∉ C₁ := by
      intro z hz1 hz2 hm
      rcases mem_applyMove.mp hm with heq | ⟨_, hc⟩
      · have := congrArg (fun q : Coord ↦ q.2.2) heq
        dsimp [S, hd'] at hz2 this; omega
      · exact hempty1 z hz1 hz2 hc
    have hempty2₁ : ∀ z : ℤ, S.zb ≤ z → z ≤ S.zt - 1 → (x'', y'', z) ∉ C₁ := by
      intro z hz1 hz2 hm
      rcases mem_applyMove.mp hm with heq | ⟨_, hc⟩
      · exact hne'' (Prod.ext (congrArg (fun q : Coord ↦ q.1) heq)
          (congrArg (fun q : Coord ↦ q.2.1) heq))
      · exact hempty2 z hz1 hz2 hc
    obtain ⟨m₁, hm₁_le, hseq₁, hnn', hZ₁, _, hrpot₁, _⟩ := pillar_shove_reachable hnn₁
      hSsub₁ hSnc₁ (by dsimp [S]; exact hP'lt) hside1 hside'' (Ne.symm hne'') hhead'₁
      hempty1₁ hempty2₁
    have hSzb_eq : S.zb = P.zb := rfl
    have hSzt_eq : S.zt = P'.zb := rfl
    rw [hSzb_eq, hSzt_eq] at hm₁_le hZ₁ hrpot₁
    have hZ_eq : coordSumZ (shove C₁ S P'.x P'.y) = coordSumZ C - (P'.zb - P.zb) := by
      have hZ_step := coordSumZ_applyMove (hPsub.subset P.top_mem_cubes) hhd'_notC
      dsimp only [C₁, hd, hd'] at hZ₁ hZ_step ⊢; omega
    have hrpot_step : repairedConfigPotential C₁ ≤ repairedConfigPotential C + 15 := by
      have hdiff := repairedConfigPotential_applyMove (hPsub.subset P.top_mem_cubes) hhd'_notC
      have hPnn_z : 0 ≤ P.zb := (hval.nonneg.mem (hPsub.subset P.bottom_mem_cubes)).2.2
      have hzt2 : 1 < P.zt := by omega
      have hw1 : cubeWeight hd = 5 := cubeWeight_of_one_lt_z hzt2
      have hw2 : cubeWeight hd' = 5 := cubeWeight_of_one_lt_z hzt2
      rw [repairedCubePotential_eq, repairedCubePotential_eq, hw1, hw2] at hdiff
      have hs1 := (isSide_iff P.x P.y P'.x P'.y).mp hside1
      have hlin : P'.x + 3 * P'.y ≤ P.x + 3 * P.y + 3 := by
        rcases abs_cases (P.x - P'.x) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (P.y - P'.y) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      dsimp [C₁, hd, hd'] at hdiff ⊢
      linarith
    have hrpot_tot : repairedConfigPotential (shove C₁ S P'.x P'.y) + 12 * (P'.zb - P.zb) ≤
        repairedConfigPotential C := by
      have hpos : 1 ≤ P'.zb - P.zb := by omega
      nlinarith
    have hm_le' : m₁ + 1 ≤ 14 * (P'.zb - P.zb).toNat + 66 := by omega
    have hsafe : ((m₁ + 1 : ℕ) : ℤ) ≤ 8 * (repairedConfigPotential C -
        repairedConfigPotential (shove C₁ S P'.x P'.y)) := by
      have h1 : 1 ≤ (P'.zb - P.zb).toNat := by omega
      have h2 : ((m₁ + 1 : ℕ) : ℤ) ≤ 80 * (P'.zb - P.zb) := by
        have : m₁ + 1 ≤ 80 * (P'.zb - P.zb).toNat := by nlinarith
        omega
      omega
    exact ⟨P', m₁ + 1, shove C₁ S P'.x P'.y, hP'adj, hP'lt, hm_le',
      IsMoveSeq.cons hmove hseq₁, hnn', hZ_eq, hrpot_tot, hsafe⟩

end

end Papers.arxiv_2312_15096
