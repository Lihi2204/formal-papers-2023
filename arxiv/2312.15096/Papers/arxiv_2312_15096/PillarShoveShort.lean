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

public import Papers.arxiv_2312_15096.LocalReduction

import Mathlib.Tactic

/-!
# Pillar Shove Algebra, Vertical-Slide Macros, and Short-Pillar Shove

Algebraic properties of `shove`, reusable vertical-slide / convex-transition macros, and the
single-empty-side short-pillar shove construction (`main.tex:313-334`, Fig. 3 right).

## Main results

* `shove_nonneg`, `coordSumZ_shove`, `configPotential_shove_le`,
  `repairedConfigPotential_shove_le`: nonnegativity, $Z_\C$ decrease, and potential drops of
  `shove`.
* `slide_up_along_col`, `slide_down_along_col`, `walk_bottom_to_side_up`,
  `walk_side_down_to_col`: reusable multi-step column-sliding move sequences.
* `pillar_shove_short_reachable`: single-empty-side shove in at most
  $2 (z_t - z_b)^2 + (z_t - z_b) + 1$ valid moves (hence $O(1)$ moves for $|P| < 9$).
-/

namespace Papers.arxiv_2312_15096

public section

/-! ### Column intervals and grid-adjacency helpers -/

/-- A vertical column segment `(cx, cy) × [a, b]` as a `Finset Coord`. -/
def colInterval (cx cy a b : ℤ) : Finset Coord :=
  (Finset.Icc a b).image (fun z ↦ (cx, cy, z))

/-- Membership characterization for `colInterval`. -/
theorem mem_colInterval_iff {cx cy a b : ℤ} {c : Coord} :
    c ∈ colInterval cx cy a b ↔ c.1 = cx ∧ c.2.1 = cy ∧ a ≤ c.2.2 ∧ c.2.2 ≤ b := by
  rcases c with ⟨x, y, z⟩
  simp only [colInterval, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hw1, hw2⟩
  · rintro ⟨rfl, rfl, h1, h2⟩; exact ⟨z, ⟨h1, h2⟩, rfl, rfl, rfl⟩

/-- Coordinate-tuple membership in `colInterval` on the same `(cx, cy)` column. -/
theorem mem_colInterval_mk {cx cy a b z : ℤ} :
    (cx, cy, z) ∈ colInterval cx cy a b ↔ a ≤ z ∧ z ≤ b := by
  simp [mem_colInterval_iff]

/-- Non-membership in `colInterval` when `(x, y) ≠ (cx, cy)`. -/
theorem notMem_colInterval_of_ne {cx cy a b x y z : ℤ} (hne : (x, y) ≠ (cx, cy)) :
    (x, y, z) ∉ colInterval cx cy a b := by
  intro hm
  rw [mem_colInterval_iff] at hm
  exact hne (Prod.ext hm.1 hm.2.1)

/-- `colInterval cx cy a b` is empty when `b < a`. -/
theorem colInterval_empty_of_gt {cx cy a b : ℤ} (h : b < a) :
    colInterval cx cy a b = ∅ := by
  ext c; simp only [mem_colInterval_iff, Finset.notMem_empty, iff_false]; omega

/-- A nonempty `colInterval` is connected. -/
theorem isConnected_colInterval {cx cy a b : ℤ} (h : a ≤ b) :
    IsConnected (colInterval cx cy a b) := by
  have heq : colInterval cx cy a b = (Subpillar.mk cx cy a b h).cubes := by
    ext c; rw [mem_colInterval_iff, Subpillar.mem_cubes_iff]
  rw [heq]; exact isConnected_subpillar _

/-- Adding a nonempty `colInterval` adjacent to a connected set `A` preserves connectivity. -/
theorem isConnected_union_colInterval {A : Finset Coord} (hA : IsConnected A)
    {cx cy a b z : ℤ} (hz1 : a ≤ z) (hz2 : z ≤ b) {u : Coord} (huA : u ∈ A)
    (hadj : gridAdj u (cx, cy, z)) :
    IsConnected (A ∪ colInterval cx cy a b) :=
  isConnected_union hA (isConnected_colInterval (hz1.trans hz2)) (Or.inr (setsAdj_iff.mpr
    ⟨u, huA, (cx, cy, z), mem_colInterval_mk.mpr ⟨hz1, hz2⟩, hadj⟩))

/-- Inserting a single cube adjacent to a connected set `A` preserves connectivity. -/
theorem isConnected_insert_of_adj {A : Finset Coord} (hA : IsConnected A)
    {c u : Coord} (huA : u ∈ A) (hadj : gridAdj u c) :
    IsConnected (insert c A) := by
  rw [← Finset.union_singleton]
  exact isConnected_union hA (isConnected_singleton c)
    (Or.inr (setsAdj_iff.mpr ⟨u, huA, c, Finset.mem_singleton_self _, hadj⟩))

/-- Symmetry of `IsSide`. -/
theorem isSide_symm {x y x' y' : ℤ} (h : IsSide x y x' y') : IsSide x' y' x y := by
  rw [isSide_iff] at h ⊢
  rw [abs_sub_comm x' x, abs_sub_comm y' y]
  exact h

/-- Two side-adjacent columns have distinct `(x, y)` coordinates. -/
theorem isSide_ne {x y x' y' : ℤ} (h : IsSide x y x' y') : (x, y) ≠ (x', y') := by
  rw [isSide_iff] at h
  intro heq
  simp only [Prod.mk.injEq] at heq
  simp [heq.1, heq.2] at h

/-- Horizontal grid adjacency from `IsSide`. -/
theorem gridAdj_horiz {x y x' y' z : ℤ} (h : IsSide x y x' y') :
    gridAdj (x, y, z) (x', y', z) := by
  rw [gridAdj_iff]; rw [isSide_iff] at h; simpa using h

/-- Vertical upward grid adjacency. -/
theorem gridAdj_vert_succ {x y z : ℤ} : gridAdj (x, y, z) (x, y, z + 1) := by
  rw [gridAdj_iff]; dsimp; ring_nf; norm_num

/-- Vertical downward grid adjacency. -/
theorem gridAdj_vert_pred {x y z : ℤ} : gridAdj (x, y, z) (x, y, z - 1) := by
  rw [gridAdj_iff]; dsimp; ring_nf; norm_num

private theorem side_linear_bound {x y x' y' : ℤ} (h : IsSide x y x' y') :
    x' + 2 * y' ≤ x + 2 * y + 2 ∧ x' + 3 * y' ≤ x + 3 * y + 3 := by
  rw [isSide_iff] at h
  by_cases hx : x = x'
  · subst hx
    have h1 : |y - y'| = 1 := by simpa using h
    have := (abs_le.mp (le_of_eq h1)).1
    omega
  · have hx1 : 1 ≤ |x - x'| := by have := abs_pos.mpr (sub_ne_zero.mpr hx); omega
    have hy0 : |y - y'| = 0 := by have := abs_nonneg (y - y'); omega
    have hyeq : y = y' := by linarith [abs_eq_zero.mp hy0]
    have h1 : |x - x'| ≤ 1 := by omega
    have := (abs_le.mp h1).1
    omega

/-! ### Algebraic properties of `shove` -/

/-- `shove C P x' y'` preserves nonnegativity whenever `(x', y', P.zt) ∈ C`. -/
theorem shove_nonneg {C : Finset Coord} (hnn : IsNonneg C)
    {P : Subpillar} (hPsub : IsSubpillar C P) {x' y' : ℤ} (hhead' : (x', y', P.zt) ∈ C) :
    IsNonneg (shove C P x' y') := by
  rw [isNonneg_iff]; intro c hc
  rcases mem_shove_iff.mp hc with ⟨hcC, _⟩ | ⟨hx, hy, hzb, _⟩ | rfl
  · exact hnn.mem hcC
  · have h1 := hnn.mem hhead'
    have h2 := hnn.mem (hPsub.subset P.bottom_mem_cubes)
    dsimp only at h1 h2; omega
  · exact hnn.mem (hPsub.subset P.bottom_mem_cubes)

/-- Sum of `z`-coordinates changes by `-(P.zt - P.zb)` under a pillar shove (`main.tex:334`). -/
theorem coordSumZ_shove {C : Finset Coord} {P : Subpillar} (hPsub : IsSubpillar C P)
    {x' y' : ℤ} (hside : IsSide P.x P.y x' y')
    (hempty : ∀ z : ℤ, P.zb ≤ z → z ≤ P.zt - 1 → (x', y', z) ∉ C) :
    coordSumZ (shove C P x' y') = coordSumZ C - (P.zt - P.zb) := by
  have hle := P.hle
  let S' := colInterval x' y' P.zb (P.zt - 1)
  have hshove_eq : shove C P x' y' = (C \ P.cubes) ∪ (insert (P.x, P.y, P.zb) S') := by
    ext c
    simp only [S', mem_shove_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      mem_colInterval_iff]
    tauto
  have hdisj1 : Disjoint (C \ P.cubes) (insert (P.x, P.y, P.zb) S') := by
    refine Finset.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
    obtain ⟨hcC, hcnotP⟩ := Finset.mem_sdiff.mp hc1
    rcases Finset.mem_insert.mp hc2 with rfl | hcS'
    · exact hcnotP P.bottom_mem_cubes
    · rw [mem_colInterval_iff] at hcS'
      rcases c with ⟨cx, cy, cz⟩; dsimp only at hcS'
      exact hempty cz hcS'.2.2.1 hcS'.2.2.2 (hcS'.1 ▸ hcS'.2.1 ▸ hcC)
  have hbot_notS' : (P.x, P.y, P.zb) ∉ S' := notMem_colInterval_of_ne (isSide_ne hside)
  have hP_split : P.cubes = insert (P.x, P.y, P.zt) (colInterval P.x P.y P.zb (P.zt - 1)) := by
    ext c; simp only [Subpillar.mem_cubes_iff, Finset.mem_insert, mem_colInterval_iff]
    rcases c with ⟨cx, cy, cz⟩; simp only [Prod.mk.injEq]; omega
  have htop_not : (P.x, P.y, P.zt) ∉ colInterval P.x P.y P.zb (P.zt - 1) := by
    rw [mem_colInterval_mk]; omega
  have hsum_eq : ∑ c ∈ S', c.2.2 = ∑ c ∈ colInterval P.x P.y P.zb (P.zt - 1), c.2.2 := by
    simp only [S', colInterval]
    rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.injEq ..).mp ((Prod.mk.injEq ..).mp h).2 |>.2),
      Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.injEq ..).mp ((Prod.mk.injEq ..).mp h).2 |>.2)]
  have hC_split : coordSumZ C = coordSumZ (C \ P.cubes) + coordSumZ P.cubes := by
    rw [coordSumZ_eq, coordSumZ_eq, coordSumZ_eq,
      ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hPsub.subset]
  rw [coordSumZ_eq, hshove_eq, Finset.sum_union hdisj1, Finset.sum_insert hbot_notS', hsum_eq]
  rw [hC_split, coordSumZ_eq, coordSumZ_eq, hP_split, Finset.sum_insert htop_not]
  linarith

/-- A pillar shove of height `h = P.zt - P.zb ≥ 1` reduces the paper potential `configPotential`
by at least `10 * (P.zt - P.zb)`. -/
theorem configPotential_shove_le {C : Finset Coord} (hnn : IsNonneg C)
    {P : Subpillar} (hPsub : IsSubpillar C P) (hlt : P.zb < P.zt)
    {x' y' : ℤ} (hside : IsSide P.x P.y x' y') (hhead' : (x', y', P.zt) ∈ C)
    (hempty : ∀ z : ℤ, P.zb ≤ z → z ≤ P.zt - 1 → (x', y', z) ∉ C) :
    configPotential (shove C P x' y') + 10 * (P.zt - P.zb) ≤ configPotential C := by
  let S' := colInterval x' y' P.zb (P.zt - 1)
  let S0 := colInterval P.x P.y P.zb (P.zt - 1)
  have hshove_eq : shove C P x' y' = (C \ P.cubes) ∪ (insert (P.x, P.y, P.zb) S') := by
    ext c; simp only [S', mem_shove_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      mem_colInterval_iff]; tauto
  have hdisj1 : Disjoint (C \ P.cubes) (insert (P.x, P.y, P.zb) S') := by
    refine Finset.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
    obtain ⟨hcC, hcnotP⟩ := Finset.mem_sdiff.mp hc1
    rcases Finset.mem_insert.mp hc2 with rfl | hcS'
    · exact hcnotP P.bottom_mem_cubes
    · rw [mem_colInterval_iff] at hcS'; rcases c with ⟨cx, cy, cz⟩; dsimp only at hcS'
      exact hempty cz hcS'.2.2.1 hcS'.2.2.2 (hcS'.1 ▸ hcS'.2.1 ▸ hcC)
  have hbot_notS' : (P.x, P.y, P.zb) ∉ S' := notMem_colInterval_of_ne (isSide_ne hside)
  have hP_split : P.cubes = insert (P.x, P.y, P.zt) S0 := by
    ext c; simp only [Subpillar.mem_cubes_iff, Finset.mem_insert, S0, mem_colInterval_iff]
    rcases c with ⟨cx, cy, cz⟩; simp only [Prod.mk.injEq]; omega
  have htop_not : (P.x, P.y, P.zt) ∉ S0 := by rw [mem_colInterval_mk]; omega
  have hC_split : configPotential C = configPotential (C \ P.cubes) + configPotential P.cubes := by
    rw [configPotential_eq, configPotential_eq, configPotential_eq,
      ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hPsub.subset]
  rw [configPotential_eq, hshove_eq, Finset.sum_union hdisj1, Finset.sum_insert hbot_notS',
    hC_split, configPotential_eq, configPotential_eq, hP_split, Finset.sum_insert htop_not]
  have hPnn := hnn.mem (hPsub.subset P.bottom_mem_cubes)
  have hP'nn := hnn.mem hhead'
  dsimp only at hPnn hP'nn
  have hxy := (side_linear_bound hside).1
  have hdiff_sum :
      ∑ c ∈ S', cubePotential c - ∑ c ∈ S0, cubePotential c =
        ∑ z ∈ Finset.Icc P.zb (P.zt - 1),
          (cubePotential (x', y', z) - cubePotential (P.x, P.y, z)) := by
    simp only [S', S0, colInterval]
    rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.injEq ..).mp ((Prod.mk.injEq ..).mp h).2 |>.2),
      Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.injEq ..).mp ((Prod.mk.injEq ..).mp h).2 |>.2),
      Finset.sum_sub_distrib]
  have hterm_pos : ∀ z : ℤ, 1 ≤ z →
      cubePotential (x', y', z) - cubePotential (P.x, P.y, z) ≤ 10 := by
    intro z hz
    rw [cubePotential_eq, cubePotential_eq]
    by_cases hz1 : z = 1
    · have hw1 : cubeWeight (x', y', z) = 4 := cubeWeight_of_z_eq_one (by dsimp; exact hz1)
      have hw2 : cubeWeight (P.x, P.y, z) = 4 := cubeWeight_of_z_eq_one (by dsimp; exact hz1)
      rw [hw1, hw2]; dsimp; omega
    · have hw1 : cubeWeight (x', y', z) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
      have hw2 : cubeWeight (P.x, P.y, z) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
      rw [hw1, hw2]; dsimp; omega
  by_cases hzb0 : P.zb = 0
  · have hmem0 : (0 : ℤ) ∈ Finset.Icc P.zb (P.zt - 1) := Finset.mem_Icc.mpr (by omega)
    have hrest : ∑ z ∈ (Finset.Icc P.zb (P.zt - 1)).erase 0,
        (cubePotential (x', y', z) - cubePotential (P.x, P.y, z)) ≤ 10 * (P.zt - 1) := by
      calc ∑ z ∈ (Finset.Icc P.zb (P.zt - 1)).erase 0,
              (cubePotential (x', y', z) - cubePotential (P.x, P.y, z))
          ≤ ∑ _z ∈ (Finset.Icc P.zb (P.zt - 1)).erase 0, (10 : ℤ) := by
            refine Finset.sum_le_sum fun z hz ↦ hterm_pos z ?_
            obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
            rw [Finset.mem_Icc] at hm; omega
        _ = ((Finset.Icc P.zb (P.zt - 1)).erase 0).card * 10 := by simp
        _ = 10 * (P.zt - 1) := by
            rw [Finset.card_erase_of_mem hmem0, Int.card_Icc]; omega
    have hsplit_sum := Finset.add_sum_erase (Finset.Icc P.zb (P.zt - 1))
      (fun z ↦ cubePotential (x', y', z) - cubePotential (P.x, P.y, z)) hmem0
    rw [hzb0] at hdiff_sum hsplit_sum hrest ⊢
    have hw_y0 : cubeWeight (x', y', 0) ≤ 3 := cubeWeight_le_three_of_z_eq_zero rfl
    have htop_est : cubePotential (x', y', 0) + 10 * (P.zt - 1) + 10 * P.zt ≤
        cubePotential (P.x, P.y, P.zt) := by
      rw [cubePotential_eq, cubePotential_eq]
      by_cases hzt1 : P.zt = 1
      · have hw_t : cubeWeight (P.x, P.y, P.zt) = 4 := cubeWeight_of_z_eq_one (by dsimp; exact hzt1)
        rw [hw_t, hzt1]; dsimp; nlinarith
      · have hw_t : cubeWeight (P.x, P.y, P.zt) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
        rw [hw_t]; dsimp; nlinarith
    linarith
  · have hzb1 : 1 ≤ P.zb := by omega
    have hsum_le : ∑ z ∈ Finset.Icc P.zb (P.zt - 1),
        (cubePotential (x', y', z) - cubePotential (P.x, P.y, z)) ≤ 10 * (P.zt - P.zb) := by
      calc ∑ z ∈ Finset.Icc P.zb (P.zt - 1),
              (cubePotential (x', y', z) - cubePotential (P.x, P.y, z))
          ≤ ∑ _z ∈ Finset.Icc P.zb (P.zt - 1), (10 : ℤ) :=
            Finset.sum_le_sum fun z hz ↦ hterm_pos z (by rw [Finset.mem_Icc] at hz; omega)
        _ = (Finset.Icc P.zb (P.zt - 1)).card * 10 := by simp
        _ = 10 * (P.zt - P.zb) := by rw [Int.card_Icc]; omega
    have hhead : cubePotential (P.x, P.y, P.zb) + 20 * (P.zt - P.zb) ≤
        cubePotential (P.x, P.y, P.zt) := by
      rw [cubePotential_eq, cubePotential_eq]
      have hw_t : cubeWeight (P.x, P.y, P.zt) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
      rw [hw_t]
      by_cases hz1 : P.zb = 1
      · have hw_b : cubeWeight (P.x, P.y, P.zb) = 4 := cubeWeight_of_z_eq_one (by dsimp; exact hz1)
        rw [hw_b, hz1]; dsimp; omega
      · have hw_b : cubeWeight (P.x, P.y, P.zb) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
        rw [hw_b]; dsimp; omega
    linarith

/-- A pillar shove of height `h = P.zt - P.zb ≥ 1` reduces `repairedConfigPotential` by at least
`27 * (P.zt - P.zb)`. -/
theorem repairedConfigPotential_shove_le {C : Finset Coord} (hnn : IsNonneg C)
    {P : Subpillar} (hPsub : IsSubpillar C P) (hlt : P.zb < P.zt)
    {x' y' : ℤ} (hside : IsSide P.x P.y x' y') (hhead' : (x', y', P.zt) ∈ C)
    (hempty : ∀ z : ℤ, P.zb ≤ z → z ≤ P.zt - 1 → (x', y', z) ∉ C) :
    repairedConfigPotential (shove C P x' y') + 27 * (P.zt - P.zb) ≤
      repairedConfigPotential C := by
  let S' := colInterval x' y' P.zb (P.zt - 1)
  let S0 := colInterval P.x P.y P.zb (P.zt - 1)
  have hshove_eq : shove C P x' y' = (C \ P.cubes) ∪ (insert (P.x, P.y, P.zb) S') := by
    ext c; simp only [S', mem_shove_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      mem_colInterval_iff]; tauto
  have hdisj1 : Disjoint (C \ P.cubes) (insert (P.x, P.y, P.zb) S') := by
    refine Finset.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
    obtain ⟨hcC, hcnotP⟩ := Finset.mem_sdiff.mp hc1
    rcases Finset.mem_insert.mp hc2 with rfl | hcS'
    · exact hcnotP P.bottom_mem_cubes
    · rw [mem_colInterval_iff] at hcS'; rcases c with ⟨cx, cy, cz⟩; dsimp only at hcS'
      exact hempty cz hcS'.2.2.1 hcS'.2.2.2 (hcS'.1 ▸ hcS'.2.1 ▸ hcC)
  have hbot_notS' : (P.x, P.y, P.zb) ∉ S' := notMem_colInterval_of_ne (isSide_ne hside)
  have hP_split : P.cubes = insert (P.x, P.y, P.zt) S0 := by
    ext c; simp only [Subpillar.mem_cubes_iff, Finset.mem_insert, S0, mem_colInterval_iff]
    rcases c with ⟨cx, cy, cz⟩; simp only [Prod.mk.injEq]; omega
  have htop_not : (P.x, P.y, P.zt) ∉ S0 := by rw [mem_colInterval_mk]; omega
  have hC_split : repairedConfigPotential C =
      repairedConfigPotential (C \ P.cubes) + repairedConfigPotential P.cubes := by
    rw [repairedConfigPotential_eq, repairedConfigPotential_eq, repairedConfigPotential_eq,
      ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hPsub.subset]
  rw [repairedConfigPotential_eq, hshove_eq, Finset.sum_union hdisj1, Finset.sum_insert hbot_notS',
    hC_split, repairedConfigPotential_eq, repairedConfigPotential_eq, hP_split,
    Finset.sum_insert htop_not]
  have hPnn := hnn.mem (hPsub.subset P.bottom_mem_cubes)
  have hP'nn := hnn.mem hhead'
  dsimp only at hPnn hP'nn
  have hxy := (side_linear_bound hside).2
  have hdiff_sum :
      ∑ c ∈ S', repairedCubePotential c - ∑ c ∈ S0, repairedCubePotential c =
        ∑ z ∈ Finset.Icc P.zb (P.zt - 1),
          (repairedCubePotential (x', y', z) - repairedCubePotential (P.x, P.y, z)) := by
    simp only [S', S0, colInterval]
    rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.injEq ..).mp ((Prod.mk.injEq ..).mp h).2 |>.2),
      Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.injEq ..).mp ((Prod.mk.injEq ..).mp h).2 |>.2),
      Finset.sum_sub_distrib]
  have hterm_pos : ∀ z : ℤ, 1 ≤ z →
      repairedCubePotential (x', y', z) - repairedCubePotential (P.x, P.y, z) ≤ 15 := by
    intro z hz
    rw [repairedCubePotential_eq, repairedCubePotential_eq]
    by_cases hz1 : z = 1
    · have hw1 : cubeWeight (x', y', z) = 4 := cubeWeight_of_z_eq_one (by dsimp; exact hz1)
      have hw2 : cubeWeight (P.x, P.y, z) = 4 := cubeWeight_of_z_eq_one (by dsimp; exact hz1)
      rw [hw1, hw2]; dsimp; omega
    · have hw1 : cubeWeight (x', y', z) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
      have hw2 : cubeWeight (P.x, P.y, z) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
      rw [hw1, hw2]; dsimp; omega
  by_cases hzb0 : P.zb = 0
  · have hmem0 : (0 : ℤ) ∈ Finset.Icc P.zb (P.zt - 1) := Finset.mem_Icc.mpr (by omega)
    have hrest : ∑ z ∈ (Finset.Icc P.zb (P.zt - 1)).erase 0,
        (repairedCubePotential (x', y', z) - repairedCubePotential (P.x, P.y, z)) ≤
          15 * (P.zt - 1) := by
      calc ∑ z ∈ (Finset.Icc P.zb (P.zt - 1)).erase 0,
              (repairedCubePotential (x', y', z) - repairedCubePotential (P.x, P.y, z))
          ≤ ∑ _z ∈ (Finset.Icc P.zb (P.zt - 1)).erase 0, (15 : ℤ) := by
            refine Finset.sum_le_sum fun z hz ↦ hterm_pos z ?_
            obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
            rw [Finset.mem_Icc] at hm; omega
        _ = ((Finset.Icc P.zb (P.zt - 1)).erase 0).card * 15 := by simp
        _ = 15 * (P.zt - 1) := by
            rw [Finset.card_erase_of_mem hmem0, Int.card_Icc]; omega
    have hsplit_sum := Finset.add_sum_erase (Finset.Icc P.zb (P.zt - 1))
      (fun z ↦ repairedCubePotential (x', y', z) - repairedCubePotential (P.x, P.y, z)) hmem0
    rw [hzb0] at hdiff_sum hsplit_sum hrest ⊢
    have hw_y0 : cubeWeight (x', y', 0) ≤ 3 := cubeWeight_le_three_of_z_eq_zero rfl
    have htop_est : repairedCubePotential (x', y', 0) + 15 * (P.zt - 1) + 27 * P.zt ≤
        repairedCubePotential (P.x, P.y, P.zt) := by
      rw [repairedCubePotential_eq, repairedCubePotential_eq]
      by_cases hzt1 : P.zt = 1
      · have hw_t : cubeWeight (P.x, P.y, P.zt) = 4 := cubeWeight_of_z_eq_one (by dsimp; exact hzt1)
        rw [hw_t, hzt1]; dsimp; nlinarith
      · have hw_t : cubeWeight (P.x, P.y, P.zt) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
        rw [hw_t]; dsimp; nlinarith
    linarith
  · have hzb1 : 1 ≤ P.zb := by omega
    have hsum_le : ∑ z ∈ Finset.Icc P.zb (P.zt - 1),
        (repairedCubePotential (x', y', z) - repairedCubePotential (P.x, P.y, z)) ≤
          15 * (P.zt - P.zb) := by
      calc ∑ z ∈ Finset.Icc P.zb (P.zt - 1),
              (repairedCubePotential (x', y', z) - repairedCubePotential (P.x, P.y, z))
          ≤ ∑ _z ∈ Finset.Icc P.zb (P.zt - 1), (15 : ℤ) :=
            Finset.sum_le_sum fun z hz ↦ hterm_pos z (by rw [Finset.mem_Icc] at hz; omega)
        _ = (Finset.Icc P.zb (P.zt - 1)).card * 15 := by simp
        _ = 15 * (P.zt - P.zb) := by rw [Int.card_Icc]; omega
    have hhead : repairedCubePotential (P.x, P.y, P.zb) + 45 * (P.zt - P.zb) ≤
        repairedCubePotential (P.x, P.y, P.zt) := by
      rw [repairedCubePotential_eq, repairedCubePotential_eq]
      have hw_t : cubeWeight (P.x, P.y, P.zt) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
      rw [hw_t]
      by_cases hz1 : P.zb = 1
      · have hw_b : cubeWeight (P.x, P.y, P.zb) = 4 := cubeWeight_of_z_eq_one (by dsimp; exact hz1)
        rw [hw_b, hz1]; dsimp; omega
      · have hw_b : cubeWeight (P.x, P.y, P.zb) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
        rw [hw_b]; dsimp; omega
    linarith

/-! ### Reusable single-step and vertical-slide macros -/

/-- Replacing `c ∉ A` inside `insert c A` yields `insert c' A`. -/
theorem applyMove_insert {A : Finset Coord} {c c' : Coord} (hc : c ∉ A) :
    applyMove (insert c A) c c' = insert c' A := by
  ext d
  simp only [mem_applyMove, Finset.mem_insert]
  by_cases hd : d = c'
  · subst hd; simp
  · by_cases hdc : d = c
    · subst hdc; simp [hd, hc]
    · simp [hd, hdc]

/-- Vertical upward slide along a side column. -/
theorem isMove_vert_slide_up {D : Finset Coord} {cx cy sx sy z : ℤ}
    (hside : IsSide cx cy sx sy)
    (hc : (cx, cy, z) ∈ D) (hc' : (cx, cy, z + 1) ∉ D)
    (hs1 : (sx, sy, z) ∈ D) (hs2 : (sx, sy, z + 1) ∈ D)
    (hconn : IsConnected (D.erase (cx, cy, z))) :
    IsMove D (cx, cy, z) (cx, cy, z + 1) := by
  refine isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hc, hc', (sx, sy, z), (sx, sy, z + 1), ?_,
    hs1, hs2⟩), hconn⟩
  rw [isFourCycle_iff]
  refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    fun h ↦ by simp only [Prod.mk.injEq] at h; exact isSide_ne hside (Prod.ext h.1 h.2.1),
    gridAdj_vert_succ, gridAdj_horiz hside, gridAdj_symm gridAdj_vert_succ,
    gridAdj_horiz (isSide_symm hside)⟩

/-- Vertical downward slide along a side column. -/
theorem isMove_vert_slide_down {D : Finset Coord} {cx cy sx sy z : ℤ}
    (hside : IsSide cx cy sx sy)
    (hc : (cx, cy, z) ∈ D) (hc' : (cx, cy, z - 1) ∉ D)
    (hs1 : (sx, sy, z) ∈ D) (hs2 : (sx, sy, z - 1) ∈ D)
    (hconn : IsConnected (D.erase (cx, cy, z))) :
    IsMove D (cx, cy, z) (cx, cy, z - 1) := by
  refine isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hc, hc', (sx, sy, z), (sx, sy, z - 1), ?_,
    hs1, hs2⟩), hconn⟩
  rw [isFourCycle_iff]
  refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    fun h ↦ by simp only [Prod.mk.injEq] at h; exact isSide_ne hside (Prod.ext h.1 h.2.1),
    gridAdj_vert_pred, gridAdj_horiz hside, gridAdj_symm gridAdj_vert_pred,
    gridAdj_horiz (isSide_symm hside)⟩

/-- Horizontal slide between side-adjacent columns supported above or below. -/
theorem isMove_horiz_slide {D : Finset Coord} {cx cy tx ty z z' : ℤ}
    (hside : IsSide cx cy tx ty) (hz : z' = z + 1 ∨ z' = z - 1)
    (hc : (cx, cy, z) ∈ D) (hc' : (tx, ty, z) ∉ D)
    (hs1 : (cx, cy, z') ∈ D) (hs2 : (tx, ty, z') ∈ D)
    (hconn : IsConnected (D.erase (cx, cy, z))) :
    IsMove D (cx, cy, z) (tx, ty, z) := by
  have hv1 : gridAdj (cx, cy, z) (cx, cy, z') := by
    rcases hz with rfl | rfl
    · exact gridAdj_vert_succ
    · exact gridAdj_vert_pred
  have hv2 : gridAdj (tx, ty, z) (tx, ty, z') := by
    rcases hz with rfl | rfl
    · exact gridAdj_vert_succ
    · exact gridAdj_vert_pred
  refine isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hc, hc', (cx, cy, z'), (tx, ty, z'), ?_,
    hs1, hs2⟩), hconn⟩
  rw [isFourCycle_iff]
  refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    gridAdj_horiz hside, hv2, gridAdj_horiz (isSide_symm hside), gridAdj_symm hv1⟩

/-- Upward diagonal convex transition `(cx, cy, z) → (tx, ty, z + 1)`. -/
theorem isMove_convex_up {D : Finset Coord} {cx cy tx ty z : ℤ}
    (hside : IsSide cx cy tx ty)
    (hc : (cx, cy, z) ∈ D) (hc' : (tx, ty, z + 1) ∉ D)
    (hpivot : (cx, cy, z + 1) ∈ D) (hempty : (tx, ty, z) ∉ D)
    (hconn : IsConnected (D.erase (cx, cy, z))) :
    IsMove D (cx, cy, z) (tx, ty, z + 1) := by
  refine isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr
    ⟨hc, hc', (cx, cy, z + 1), (tx, ty, z), ?_, hpivot, hempty⟩), hconn⟩
  rw [isFourCycle_iff]
  refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    gridAdj_vert_succ, gridAdj_horiz hside, gridAdj_symm gridAdj_vert_succ,
    gridAdj_horiz (isSide_symm hside)⟩

/-- Downward diagonal convex transition `(cx, cy, z) → (tx, ty, z - 1)` pivoting on
`(tx, ty, z)`. -/
theorem isMove_convex_down_via_pivot {D : Finset Coord} {cx cy tx ty z : ℤ}
    (hside : IsSide cx cy tx ty)
    (hc : (cx, cy, z) ∈ D) (hc' : (tx, ty, z - 1) ∉ D)
    (hpivot : (tx, ty, z) ∈ D) (hempty : (cx, cy, z - 1) ∉ D)
    (hconn : IsConnected (D.erase (cx, cy, z))) :
    IsMove D (cx, cy, z) (tx, ty, z - 1) := by
  refine isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr
    ⟨hc, hc', (tx, ty, z), (cx, cy, z - 1), ?_, hpivot, hempty⟩), hconn⟩
  rw [isFourCycle_iff]
  refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    gridAdj_horiz hside, gridAdj_vert_pred, gridAdj_horiz (isSide_symm hside),
    gridAdj_symm gridAdj_vert_pred⟩

/-- Downward diagonal convex transition `(cx, cy, z) → (tx, ty, z - 1)` pivoting on
`(cx, cy, z - 1)`. -/
theorem isMove_convex_down_via_below {D : Finset Coord} {cx cy tx ty z : ℤ}
    (hside : IsSide cx cy tx ty)
    (hc : (cx, cy, z) ∈ D) (hc' : (tx, ty, z - 1) ∉ D)
    (hpivot : (cx, cy, z - 1) ∈ D) (hempty : (tx, ty, z) ∉ D)
    (hconn : IsConnected (D.erase (cx, cy, z))) :
    IsMove D (cx, cy, z) (tx, ty, z - 1) := by
  refine isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr
    ⟨hc, hc', (cx, cy, z - 1), (tx, ty, z), ?_, hpivot, hempty⟩), hconn⟩
  rw [isFourCycle_iff]
  refine ⟨fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    fun h ↦ by simp only [Prod.mk.injEq] at h; omega,
    gridAdj_vert_pred, gridAdj_horiz hside, gridAdj_symm gridAdj_vert_pred,
    gridAdj_horiz (isSide_symm hside)⟩

/-- Slide a single cube up column `(cx, cy)` from `z₁` to `z₂` along occupied side `(sx, sy)`. -/
theorem slide_up_along_col {A : Finset Coord} (hA : IsConnected A)
    {cx cy sx sy z₁ z₂ : ℤ} (hside : IsSide cx cy sx sy) (hle : z₁ ≤ z₂)
    (hsup : ∀ z, z₁ ≤ z → z ≤ z₂ → (sx, sy, z) ∈ A)
    (hemp : ∀ z, z₁ ≤ z → z ≤ z₂ → (cx, cy, z) ∉ A) :
    IsMoveSeq (z₂ - z₁).toNat (insert (cx, cy, z₁) A) (insert (cx, cy, z₂) A) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z₂ = z₁ + n := ⟨(z₂ - z₁).toNat, by omega⟩
  subst hn
  have htoNat : (z₁ + (n : ℤ) - z₁).toNat = n := by omega
  rw [htoNat]; clear htoNat
  induction n generalizing z₁ with
  | zero => simp [IsMoveSeq.refl]
  | succ k ih =>
    have hnot1 : (cx, cy, z₁) ∉ A := hemp z₁ le_rfl (by omega)
    have hnot2 : (cx, cy, z₁ + 1) ∉ insert (cx, cy, z₁) A := by
      rw [Finset.mem_insert]; push Not
      exact ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, hemp (z₁ + 1) (by omega) (by omega)⟩
    have hm : IsMove (insert (cx, cy, z₁) A) (cx, cy, z₁) (cx, cy, z₁ + 1) :=
      isMove_vert_slide_up hside (Finset.mem_insert_self _ _) hnot2
        (Finset.mem_insert_of_mem (hsup z₁ le_rfl (by omega)))
        (Finset.mem_insert_of_mem (hsup (z₁ + 1) (by omega) (by omega)))
        (by rw [Finset.erase_insert hnot1]; exact hA)
    have hrest : IsMoveSeq k (insert (cx, cy, z₁ + 1) A) (insert (cx, cy, z₁ + (k + 1 : ℕ)) A) := by
      have heq : z₁ + 1 + (k : ℤ) = z₁ + ((k + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [← heq]
      exact ih (by omega) (fun z h1 h2 ↦ hsup z (by omega) (by omega))
        (fun z h1 h2 ↦ hemp z (by omega) (by omega))
    exact IsMoveSeq.cons hm (by rw [applyMove_insert hnot1]; exact hrest)

/-- Slide a single cube down column `(cx, cy)` from `z₁` to `z₂` along occupied side `(sx, sy)`. -/
theorem slide_down_along_col {A : Finset Coord} (hA : IsConnected A)
    {cx cy sx sy z₁ z₂ : ℤ} (hside : IsSide cx cy sx sy) (hle : z₂ ≤ z₁)
    (hsup : ∀ z, z₂ ≤ z → z ≤ z₁ → (sx, sy, z) ∈ A)
    (hemp : ∀ z, z₂ ≤ z → z ≤ z₁ → (cx, cy, z) ∉ A) :
    IsMoveSeq (z₁ - z₂).toNat (insert (cx, cy, z₁) A) (insert (cx, cy, z₂) A) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z₁ = z₂ + n := ⟨(z₁ - z₂).toNat, by omega⟩
  subst hn
  have htoNat : (z₂ + (n : ℤ) - z₂).toNat = n := by omega
  rw [htoNat]; clear htoNat
  induction n with
  | zero => simp [IsMoveSeq.refl]
  | succ k ih =>
    have hnot1 : (cx, cy, z₂ + (k + 1 : ℕ)) ∉ A := hemp _ (by omega) le_rfl
    have hstep_z : z₂ + ((k + 1 : ℕ) : ℤ) - 1 = z₂ + (k : ℤ) := by push_cast; omega
    have hnot2 : (cx, cy, z₂ + ((k + 1 : ℕ) : ℤ) - 1) ∉ insert (cx, cy, z₂ + (k + 1 : ℕ)) A := by
      rw [Finset.mem_insert]; push Not
      exact ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
        hemp _ (by omega) (by omega)⟩
    have hm : IsMove (insert (cx, cy, z₂ + (k + 1 : ℕ)) A)
        (cx, cy, z₂ + (k + 1 : ℕ)) (cx, cy, z₂ + ((k + 1 : ℕ) : ℤ) - 1) :=
      isMove_vert_slide_down hside (Finset.mem_insert_self _ _) hnot2
        (Finset.mem_insert_of_mem (hsup _ (by omega) le_rfl))
        (Finset.mem_insert_of_mem (hsup _ (by omega) (by omega)))
        (by rw [Finset.erase_insert hnot1]; exact hA)
    have hrest := ih (by omega) (fun z h1 h2 ↦ hsup z h1 (by omega))
      (fun z h1 h2 ↦ hemp z h1 (by omega))
    exact IsMoveSeq.cons hm (by rw [applyMove_insert hnot1, hstep_z]; exact hrest)

/-- Convex-transition `(cx, cy, z₁) → (tx, ty, z₁ + 1)` and slide up to `(tx, ty, z₂)`. -/
theorem walk_bottom_to_side_up {A : Finset Coord} (hA : IsConnected A)
    {cx cy tx ty z₁ z₂ : ℤ} (hside : IsSide cx cy tx ty) (hlt : z₁ < z₂)
    (hnot1 : (cx, cy, z₁) ∉ A)
    (hsup : ∀ z, z₁ + 1 ≤ z → z ≤ z₂ → (cx, cy, z) ∈ A)
    (hemp : ∀ z, z₁ ≤ z → z ≤ z₂ → (tx, ty, z) ∉ A) :
    IsMoveSeq (z₂ - z₁).toNat (insert (cx, cy, z₁) A) (insert (tx, ty, z₂) A) := by
  have hnot_mid : (tx, ty, z₁ + 1) ∉ insert (cx, cy, z₁) A := by
    rw [Finset.mem_insert]; push Not
    exact ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, hemp (z₁ + 1) (by omega) (by omega)⟩
  have hnot_emp : (tx, ty, z₁) ∉ insert (cx, cy, z₁) A := by
    rw [Finset.mem_insert]; push Not
    exact ⟨fun h ↦ by
      simp only [Prod.mk.injEq] at h; exact isSide_ne (isSide_symm hside) (Prod.ext h.1 h.2.1),
      hemp z₁ le_rfl (by omega)⟩
  have hm1 : IsMove (insert (cx, cy, z₁) A) (cx, cy, z₁) (tx, ty, z₁ + 1) :=
    isMove_convex_up hside (Finset.mem_insert_self _ _) hnot_mid
      (Finset.mem_insert_of_mem (hsup (z₁ + 1) le_rfl (by omega))) hnot_emp
      (by rw [Finset.erase_insert hnot1]; exact hA)
  have hrest := slide_up_along_col hA (isSide_symm hside) (z₁ := z₁ + 1) (z₂ := z₂) (by omega)
    (fun z h1 h2 ↦ hsup z h1 h2) (fun z h1 h2 ↦ hemp z (by omega) h2)
  have hlen : (z₂ - (z₁ + 1)).toNat + 1 = (z₂ - z₁).toNat := by omega
  rw [← hlen]
  exact IsMoveSeq.cons hm1 (by rw [applyMove_insert hnot1]; exact hrest)

/-- Slide `(cx, cy, z₁)` down along `(tx, ty)` to `(cx, cy, z₂ + 1)` and convex-transition to
`(tx, ty, z₂)`. -/
theorem walk_side_down_to_col {A : Finset Coord} (hA : IsConnected A)
    {cx cy tx ty z₁ z₂ : ℤ} (hside : IsSide cx cy tx ty) (hlt : z₂ < z₁)
    (hsup : ∀ z, z₂ + 1 ≤ z → z ≤ z₁ → (tx, ty, z) ∈ A)
    (hemp : ∀ z, z₂ ≤ z → z ≤ z₁ → (cx, cy, z) ∉ A)
    (htgt : (tx, ty, z₂) ∉ A) :
    IsMoveSeq (z₁ - z₂).toNat (insert (cx, cy, z₁) A) (insert (tx, ty, z₂) A) := by
  have h1 := slide_down_along_col hA hside (z₁ := z₁) (z₂ := z₂ + 1) (by omega)
    (fun z h1 h2 ↦ hsup z h1 h2) (fun z h1 h2 ↦ hemp z (by omega) h2)
  have hnot_mid : (cx, cy, z₂ + 1) ∉ A := hemp (z₂ + 1) (by omega) (by omega)
  have hnot_tgt : (tx, ty, z₂) ∉ insert (cx, cy, z₂ + 1) A := by
    rw [Finset.mem_insert]; push Not
    exact ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, htgt⟩
  have hnot_emp : (cx, cy, z₂) ∉ insert (cx, cy, z₂ + 1) A := by
    rw [Finset.mem_insert]; push Not
    exact ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, hemp z₂ le_rfl (by omega)⟩
  have hm2 : IsMove (insert (cx, cy, z₂ + 1) A) (cx, cy, z₂ + 1) (tx, ty, z₂) := by
    have hz : z₂ + 1 - 1 = z₂ := by omega
    have h := isMove_convex_down_via_pivot hside (Finset.mem_insert_self _ _) (hz.symm ▸ hnot_tgt)
      (Finset.mem_insert_of_mem (hsup (z₂ + 1) le_rfl (by omega))) (hz.symm ▸ hnot_emp)
      (by rw [Finset.erase_insert hnot_mid]; exact hA)
    rwa [hz] at h
  have h2 : IsMoveSeq 1 (insert (cx, cy, z₂ + 1) A) (insert (tx, ty, z₂) A) := by
    have h := hm2.toSeq
    rwa [applyMove_insert hnot_mid] at h
  have hlen : (z₁ - (z₂ + 1)).toNat + 1 = (z₁ - z₂).toNat := by omega
  rw [← hlen]
  exact h1.trans h2

/-! ### Short-pillar shove (single empty side, valid for all heights `h ≥ 1`) -/

/-- Connectivity of a two-column shove state anchored at `(x', y', zt) ∈ B`. -/
theorem isConnected_two_col {B : Finset Coord} (hB : IsConnected B)
    {x y x' y' a d zt : ℤ} (hside : IsSide x y x' y') (hhead' : (x', y', zt) ∈ B)
    (ha : a ≤ zt) :
    IsConnected (B ∪ colInterval x y a zt ∪ colInterval x' y' d (zt - 1)) := by
  have h1 : IsConnected (B ∪ colInterval x y a zt) :=
    isConnected_union_colInterval hB ha le_rfl hhead' (gridAdj_horiz (isSide_symm hside))
  by_cases hd : d ≤ zt - 1
  · exact isConnected_union_colInterval h1 hd le_rfl (Finset.mem_union_left _ hhead')
      gridAdj_vert_pred
  · rw [colInterval_empty_of_gt (cx := x') (cy := y') (by omega), Finset.union_empty]; exact h1

private theorem state_eq_insert_col0_bot {B : Finset Coord} {x y x' y' b t' zt : ℤ}
    (hb : b ≤ zt) :
    B ∪ colInterval x y b zt ∪ colInterval x' y' t' (zt - 1) =
      insert (x, y, b) (B ∪ colInterval x y (b + 1) zt ∪ colInterval x' y' t' (zt - 1)) := by
  ext ⟨cx, cy, cz⟩
  simp only [Finset.mem_union, Finset.mem_insert, mem_colInterval_iff, Prod.mk.injEq]
  by_cases hB : (cx, cy, cz) ∈ B <;> simp only [hB, true_or, false_or, or_true]
  omega

private theorem state_eq_insert_col1_bot {B : Finset Coord} {x y x' y' b t' zt : ℤ}
    (ht' : t' ≤ zt - 1) :
    B ∪ colInterval x y b zt ∪ colInterval x' y' t' (zt - 1) =
      insert (x', y', t') (B ∪ colInterval x y b zt ∪ colInterval x' y' (t' + 1) (zt - 1)) := by
  ext ⟨cx, cy, cz⟩
  simp only [Finset.mem_union, Finset.mem_insert, mem_colInterval_iff, Prod.mk.injEq]
  by_cases hB : (cx, cy, cz) ∈ B <;> simp only [hB, true_or, false_or, or_true]
  omega

private theorem shove_phase1 {B : Finset Coord} (hB : IsConnected B)
    {x y x' y' zb zt : ℤ} (hside : IsSide x y x' y') (hhead' : (x', y', zt) ∈ B)
    (hdisj0 : ∀ z, zb ≤ z → z ≤ zt → (x, y, z) ∉ B)
    (hdisj1 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x', y', z) ∉ B)
    (b t' : ℤ) (hb : zb ≤ b) (hbt : b < t') (ht : t' ≤ zt) :
    ∃ (b₁ t₁ : ℤ) (m : ℕ),
      zb ≤ b₁ ∧ b₁ ≤ t₁ ∧ t₁ ≤ b₁ + 1 ∧ t₁ ≤ zt ∧ b₁ + t₁ = b + t' ∧
      m ≤ (t' - b).toNat * (t' - b).toNat ∧
      IsMoveSeq m (B ∪ colInterval x y b zt ∪ colInterval x' y' t' (zt - 1))
        (B ∪ colInterval x y b₁ zt ∪ colInterval x' y' t₁ (zt - 1)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t' - b = k := ⟨(t' - b).toNat, by omega⟩
  induction k using Nat.strong_induction_on generalizing b t' with
  | ind k ih =>
    by_cases hk2 : k < 2
    · exact ⟨b, t', 0, hb, by omega, by omega, ht, rfl, Nat.zero_le _, IsMoveSeq.refl _⟩
    · let A := B ∪ colInterval x y (b + 1) zt ∪ colInterval x' y' t' (zt - 1)
      have hA : IsConnected A := isConnected_two_col hB hside hhead' (by omega)
      have hnot0 : (x, y, b) ∉ A := by
        simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hdisj0 b hb (by omega), fun h ↦ by omega⟩,
          notMem_colInterval_of_ne (isSide_ne hside)⟩
      have hstep : IsMoveSeq (t' - 1 - b).toNat (insert (x, y, b) A) (insert (x', y', t' - 1) A) :=
        walk_bottom_to_side_up hA hside (by omega) hnot0
          (fun z h1 h2 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_colInterval_mk.mpr ⟨h1, by omega⟩)))
          (fun z h1 h2 ↦ by
            simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
            exact ⟨⟨hdisj1 z (by omega) (by omega),
              notMem_colInterval_of_ne (isSide_ne (isSide_symm hside))⟩, fun h ↦ by omega⟩)
      have heq1 : B ∪ colInterval x y b zt ∪ colInterval x' y' t' (zt - 1) = insert (x, y, b) A :=
        state_eq_insert_col0_bot (by omega)
      have heq2 : B ∪ colInterval x y (b + 1) zt ∪ colInterval x' y' (t' - 1) (zt - 1) =
          insert (x', y', t' - 1) A := by
        have h := state_eq_insert_col1_bot (B := B) (x := x) (y := y) (x' := x') (y' := y')
          (b := b + 1) (t' := t' - 1) (zt := zt) (by omega)
        simpa [A, sub_add_cancel] using h
      by_cases hk_eq2 : k = 2
      · refine ⟨b + 1, t' - 1, (t' - 1 - b).toNat, by omega, by omega, by omega, by omega,
          by omega, ?_, ?_⟩
        · have h1 : (t' - 1 - b).toNat = 1 := by omega
          have h2 : (t' - b).toNat = 2 := by omega
          rw [h1, h2]; norm_num
        · rw [heq1, heq2]; exact hstep
      · obtain ⟨b₁, t₁, m₂, hb₁, hbt₁, ht₁b₁, ht₁, hsum, hm₂, hseq₂⟩ :=
          ih (k - 2) (by omega) (b + 1) (t' - 1) (by omega) (by omega) (by omega) (by omega)
        refine ⟨b₁, t₁, (t' - 1 - b).toNat + m₂, hb₁, hbt₁, ht₁b₁, ht₁, by omega, ?_, ?_⟩
        · have h1 : (t' - 1 - b).toNat = k - 1 := by omega
          have h2 : (t' - b).toNat = k := by omega
          have h3 : (t' - 1 - (b + 1)).toNat = k - 2 := by omega
          rw [h1, h2]; rw [h3] at hm₂
          obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
          simp only [Nat.add_sub_cancel] at hm₂
          have : r + 2 - 1 = r + 1 := by omega
          rw [this]; nlinarith
        · rw [heq1]; exact hstep.trans (heq2 ▸ hseq₂)

private theorem shove_phase2 {B : Finset Coord} (hB : IsConnected B)
    {x y x' y' zb zt : ℤ} (hside : IsSide x y x' y') (hhead' : (x', y', zt) ∈ B)
    (hdisj0 : ∀ z, zb ≤ z → z ≤ zt → (x, y, z) ∉ B)
    (hdisj1 : ∀ z, zb ≤ z → z ≤ zt - 1 → (x', y', z) ∉ B)
    (a d : ℤ) (hd : zb ≤ d) (hda : d < a) (ha : a ≤ zt) (hsum : a + d = zb + zt) :
    ∃ m : ℕ, m ≤ (d - zb).toNat * (zt - zb).toNat ∧
      IsMoveSeq m (B ∪ colInterval x y a zt ∪ colInterval x' y' d (zt - 1))
        (B ∪ colInterval x y zt zt ∪ colInterval x' y' zb (zt - 1)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d - zb = k := ⟨(d - zb).toNat, by omega⟩
  induction k generalizing a d with
  | zero =>
    have hdeq : d = zb := by omega
    have haeq : a = zt := by omega
    subst hdeq; subst haeq
    exact ⟨0, Nat.zero_le _, IsMoveSeq.refl _⟩
  | succ r ih =>
    let A := B ∪ colInterval x y (a + 1) zt ∪ colInterval x' y' d (zt - 1)
    have hA : IsConnected A := isConnected_two_col hB hside hhead' (by omega)
    have hstep : IsMoveSeq (a - (d - 1)).toNat (insert (x, y, a) A) (insert (x', y', d - 1) A) :=
      walk_side_down_to_col hA hside (by omega)
        (fun z h1 h2 ↦ Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, by omega⟩))
        (fun z h1 h2 ↦ by
          simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
          exact ⟨⟨hdisj0 z (by omega) (by omega), fun h ↦ by omega⟩,
            notMem_colInterval_of_ne (isSide_ne hside)⟩)
        (by
          simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
          exact ⟨⟨hdisj1 (d - 1) (by omega) (by omega),
            notMem_colInterval_of_ne (isSide_ne (isSide_symm hside))⟩, fun h ↦ by omega⟩)
    have heq1 : B ∪ colInterval x y a zt ∪ colInterval x' y' d (zt - 1) = insert (x, y, a) A :=
      state_eq_insert_col0_bot ha
    have heq2 : B ∪ colInterval x y (a + 1) zt ∪ colInterval x' y' (d - 1) (zt - 1) =
        insert (x', y', d - 1) A := by
      have h := state_eq_insert_col1_bot (B := B) (x := x) (y := y) (x' := x') (y' := y')
        (b := a + 1) (t' := d - 1) (zt := zt) (by omega)
      simpa [A, sub_add_cancel] using h
    obtain ⟨m₂, hm₂, hseq₂⟩ := ih (a + 1) (d - 1) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    refine ⟨(a - (d - 1)).toNat + m₂, ?_, ?_⟩
    · have h1 : (a - (d - 1)).toNat ≤ (zt - zb).toNat := by omega
      have h2 : (d - zb).toNat = r + 1 := by omega
      have h3 : (d - 1 - zb).toNat = r := by omega
      rw [h2]; rw [h3] at hm₂; nlinarith
    · rw [heq1]; exact hstep.trans (heq2 ▸ hseq₂)

/-- **Short-pillar shove reachability** (`main.tex:333`, Fig. 3 right): for any non-cut subpillar
$P = \langle x, y, z_b .. z_t \rangle$ (`z_b < z_t`) with $(x', y', z_t) \in \C$ and side
$(x', y')$ empty on $[z_b, z_t - 1]$, $\shove(\C, P, (x', y'))$ is reachable in at most
$2 (z_t - z_b)^2 + (z_t - z_b) + 1$ valid moves using ONLY the single empty side $(x', y')$
(hence $O(1)$ moves for $|P| < 9$). -/
theorem pillar_shove_short_reachable {C : Finset Coord}
    {P : Subpillar} (hPsub : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hlt : P.zb < P.zt) {x' y' : ℤ} (hside : IsSide P.x P.y x' y')
    (hhead' : (x', y', P.zt) ∈ C)
    (hempty : ∀ z : ℤ, P.zb ≤ z → z ≤ P.zt - 1 → (x', y', z) ∉ C) :
    ∃ m : ℕ, m ≤ 2 * (P.zt - P.zb).toNat * (P.zt - P.zb).toNat + (P.zt - P.zb).toNat + 1 ∧
      IsMoveSeq m C (shove C P x' y') := by
  let B := C \ P.cubes
  have hhead'B : (x', y', P.zt) ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨hhead', fun hm ↦ ?_⟩
    rw [Subpillar.mem_cubes_iff] at hm
    exact isSide_ne (isSide_symm hside) (Prod.ext hm.1 hm.2.1)
  have hB : IsConnected B := hPnc.connected_of_nonempty ⟨_, hhead'B⟩
  have hdisj0 : ∀ z, P.zb ≤ z → z ≤ P.zt → (P.x, P.y, z) ∉ B := fun z h1 h2 hm ↦
    (Finset.mem_sdiff.mp hm).2 ((Subpillar.mem_cubes_iff P _).mpr ⟨rfl, rfl, h1, h2⟩)
  have hdisj1 : ∀ z, P.zb ≤ z → z ≤ P.zt - 1 → (x', y', z) ∉ B := fun z h1 h2 hm ↦
    hempty z h1 h2 (Finset.mem_sdiff.mp hm).1
  have hstart : C = B ∪ colInterval P.x P.y P.zb P.zt ∪ colInterval x' y' P.zt (P.zt - 1) := by
    rw [colInterval_empty_of_gt (cx := x') (cy := y') (by omega), Finset.union_empty]
    ext c; simp only [B, Finset.mem_union, Finset.mem_sdiff, mem_colInterval_iff,
      Subpillar.mem_cubes_iff]
    by_cases hc : c.1 = P.x ∧ c.2.1 = P.y ∧ P.zb ≤ c.2.2 ∧ c.2.2 ≤ P.zt
    · exact ⟨fun _ ↦ Or.inr hc, fun _ ↦ hPsub.subset ((Subpillar.mem_cubes_iff P c).mpr hc)⟩
    · simp [hc]
  obtain ⟨b₁, t₁, m₁, hb₁, hbt₁, ht₁b₁, ht₁, hsum₁, hm₁, hseq₁⟩ :=
    shove_phase1 hB hside hhead'B hdisj0 hdisj1 P.zb P.zt le_rfl hlt le_rfl
  have hmid : ∃ a₂ d₂ : ℤ, P.zb ≤ d₂ ∧ d₂ < a₂ ∧ a₂ ≤ P.zt ∧ a₂ + d₂ = P.zb + P.zt ∧
      IsMoveSeq 1 (B ∪ colInterval P.x P.y b₁ P.zt ∪ colInterval x' y' t₁ (P.zt - 1))
        (B ∪ colInterval P.x P.y a₂ P.zt ∪ colInterval x' y' d₂ (P.zt - 1)) := by
    rcases lt_or_eq_of_le hbt₁ with hlt1 | heq1
    · have ht1_eq : t₁ = b₁ + 1 := by omega
      let A := B ∪ colInterval P.x P.y (b₁ + 1) P.zt ∪ colInterval x' y' t₁ (P.zt - 1)
      have hA : IsConnected A := isConnected_two_col hB hside hhead'B (by omega)
      have hnot0 : (P.x, P.y, b₁) ∉ A := by
        simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hdisj0 b₁ hb₁ (by omega), fun h ↦ by omega⟩,
          notMem_colInterval_of_ne (isSide_ne hside)⟩
      have hnot1 : (x', y', b₁) ∉ insert (P.x, P.y, b₁) A := by
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h ↦ by
            simp only [Prod.mk.injEq] at h
            exact isSide_ne (isSide_symm hside) (Prod.ext h.1 h.2.1), ?_⟩
        simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hdisj1 b₁ hb₁ (by omega),
          notMem_colInterval_of_ne (isSide_ne (isSide_symm hside))⟩, fun h ↦ by omega⟩
      have hs1_mem : (x', y', b₁ + 1) ∈ A := by
        by_cases hzt : b₁ + 1 = P.zt
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hzt ▸ hhead'B))
        · exact Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨by omega, by omega⟩)
      have hm : IsMove (insert (P.x, P.y, b₁) A) (P.x, P.y, b₁) (x', y', b₁) :=
        isMove_horiz_slide hside (Or.inl rfl) (Finset.mem_insert_self _ _) hnot1
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩))))
          (Finset.mem_insert_of_mem hs1_mem) (by rw [Finset.erase_insert hnot0]; exact hA)
      refine ⟨b₁ + 1, b₁, hb₁, by omega, by omega, by omega, ?_⟩
      rw [state_eq_insert_col0_bot (by omega),
        state_eq_insert_col1_bot (B := B) (b := b₁ + 1) (t' := b₁) (zt := P.zt) (by omega)]
      have hA_eq : B ∪ colInterval P.x P.y (b₁ + 1) P.zt ∪
          colInterval x' y' (b₁ + 1) (P.zt - 1) = A := by simp [A, ht1_eq]
      rw [hA_eq]
      have hseq := hm.toSeq
      rwa [applyMove_insert hnot0] at hseq
    · subst heq1
      let A := B ∪ colInterval P.x P.y (b₁ + 1) P.zt ∪ colInterval x' y' b₁ (P.zt - 1)
      have hA : IsConnected A := isConnected_two_col hB hside hhead'B (by omega)
      have hnot0 : (P.x, P.y, b₁) ∉ A := by
        simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hdisj0 b₁ hb₁ (by omega), fun h ↦ by omega⟩,
          notMem_colInterval_of_ne (isSide_ne hside)⟩
      have hnot_tgt : (x', y', b₁ - 1) ∉ insert (P.x, P.y, b₁) A := by
        rw [Finset.mem_insert]; push Not
        refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
        simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hdisj1 (b₁ - 1) (by omega) (by omega),
          notMem_colInterval_of_ne (isSide_ne (isSide_symm hside))⟩, fun h ↦ by omega⟩
      have hnot_emp : (P.x, P.y, b₁ - 1) ∉ insert (P.x, P.y, b₁) A := by
        rw [Finset.mem_insert]; push Not
        refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
        simp only [A, Finset.mem_union, mem_colInterval_mk]; push Not
        exact ⟨⟨hdisj0 (b₁ - 1) (by omega) (by omega), fun h ↦ by omega⟩,
          notMem_colInterval_of_ne (isSide_ne hside)⟩
      have hm : IsMove (insert (P.x, P.y, b₁) A) (P.x, P.y, b₁) (x', y', b₁ - 1) :=
        isMove_convex_down_via_pivot hside (Finset.mem_insert_self _ _) hnot_tgt
          (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (mem_colInterval_mk.mpr ⟨le_rfl, by omega⟩)))
          hnot_emp (by rw [Finset.erase_insert hnot0]; exact hA)
      refine ⟨b₁ + 1, b₁ - 1, by omega, by omega, by omega, by omega, ?_⟩
      rw [state_eq_insert_col0_bot (by omega),
        state_eq_insert_col1_bot (B := B) (b := b₁ + 1) (t' := b₁ - 1) (zt := P.zt) (by omega)]
      have hA_eq : B ∪ colInterval P.x P.y (b₁ + 1) P.zt ∪
          colInterval x' y' (b₁ - 1 + 1) (P.zt - 1) = A := by simp [A]
      rw [hA_eq]
      have hseq := hm.toSeq
      rwa [applyMove_insert hnot0] at hseq
  obtain ⟨a₂, d₂, hd₂, hda₂, ha₂, hsum₂, hseq_mid⟩ := hmid
  obtain ⟨m₂, hm₂, hseq₂⟩ :=
    shove_phase2 hB hside hhead'B hdisj0 hdisj1 a₂ d₂ hd₂ hda₂ ha₂ hsum₂
  let A3 := B ∪ colInterval x' y' P.zb (P.zt - 1)
  have hA3 : IsConnected A3 :=
    isConnected_union_colInterval hB (by omega) le_rfl hhead'B gridAdj_vert_pred
  have hseq₃ : IsMoveSeq (P.zt - P.zb).toNat (insert (P.x, P.y, P.zt) A3)
      (insert (P.x, P.y, P.zb) A3) :=
    slide_down_along_col hA3 hside (le_of_lt hlt)
      (fun z h1 h2 ↦ by
        by_cases hzt : z = P.zt
        · exact Finset.mem_union_left _ (hzt ▸ hhead'B)
        · exact Finset.mem_union_right _ (mem_colInterval_mk.mpr ⟨h1, by omega⟩))
      (fun z h1 h2 ↦ by
        simp only [A3, Finset.mem_union]; push Not
        exact ⟨hdisj0 z h1 h2, notMem_colInterval_of_ne (isSide_ne hside)⟩)
  have heq3_start : B ∪ colInterval P.x P.y P.zt P.zt ∪ colInterval x' y' P.zb (P.zt - 1) =
      insert (P.x, P.y, P.zt) A3 := by
    ext ⟨cx, cy, cz⟩
    simp only [A3, Finset.mem_union, Finset.mem_insert, mem_colInterval_iff, Prod.mk.injEq]
    by_cases hBm : (cx, cy, cz) ∈ B <;> simp only [hBm, true_or, false_or, or_true]
    omega
  have heq3_end : insert (P.x, P.y, P.zb) A3 = shove C P x' y' := by
    ext c; simp only [A3, B, mem_shove_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
      mem_colInterval_iff]; tauto
  refine ⟨m₁ + 1 + m₂ + (P.zt - P.zb).toNat, ?_, ?_⟩
  · have hd2_le : (d₂ - P.zb).toNat ≤ (P.zt - P.zb).toNat := by omega
    have hmul : (d₂ - P.zb).toNat * (P.zt - P.zb).toNat ≤
        (P.zt - P.zb).toNat * (P.zt - P.zb).toNat := Nat.mul_le_mul_right _ hd2_le
    nlinarith
  · have hall := ((hseq₁.trans hseq_mid).trans hseq₂).trans (heq3_start ▸ hseq₃)
    rwa [← hstart, heq3_end] at hall

end

end Papers.arxiv_2312_15096
