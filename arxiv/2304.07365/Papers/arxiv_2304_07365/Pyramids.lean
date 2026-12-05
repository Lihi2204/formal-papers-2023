module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer,
"Freezing and Cold Sets for Digital Cones and Suspensions", arXiv:2304.07365 (v4),
https://arxiv.org/abs/2304.07365v4 (arXiv math.GT, 2026-07-20).
Original paper copyright (c) 2023-2026 Laurence Boxer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Topology.Digital.LimitingSets

/-!
# Freezing Sets for Digital Pyramids and Solid Pyramids

This module formalizes Section 4 (lines 854–1159) of Laurence Boxer, *"Freezing and Cold Sets
for Digital Cones and Suspensions"* (`mainJuly20.tex`,
`arXiv:2304.07365v4`), directly on `Fin 3 → ℤ` (`ℤ³`) with $26$-adjacency
`SimpleGraph.digitalGridGraph 3 3` (and `SimpleGraph.digitalGridGraph 3 1` for the
$c_1$-disconnectedness remark):

1. **Concrete 3D geometry**: `Papers.arxiv_2304_07365.gridPt`, poles
   `Papers.arxiv_2304_07365.pyramidApex` ($U$) and `Papers.arxiv_2304_07365.pyramidNadir` ($L$),
   slices `Papers.arxiv_2304_07365.pyramidSlice` ($T_i$),
   `Papers.arxiv_2304_07365.pyramidSliceCorners` ($T_i'$),
   `Papers.arxiv_2304_07365.solidPyramidSlice` ($W_i$), pyramids
   `Papers.arxiv_2304_07365.digitalPyramid` ($P_n$) and
   `Papers.arxiv_2304_07365.digitalSolidPyramid` ($Q_n$), edges
   `LR, LF, RF, RR, BL, BF, BR, BB`, faces `L, F, R, B`, and
   `Papers.arxiv_2304_07365.latticeBoundary_digitalSolidPyramid`.
2. **Surface pyramids $P_n$**: $c_1$-component structure (`not_adj_digitalPyramid_one_of_ne_z`,
   `connected_pyramidSlice_one`, `connectedComponent_digitalPyramid_one_supp`, and
   `Papers.arxiv_2304_07365.not_connected_digitalPyramid_one` for `1 ≤ n`), $c_3$-connectedness
   `Papers.arxiv_2304_07365.connected_digitalPyramid`, base necessity
   `Papers.arxiv_2304_07365.pyramidSlice_subset_of_isFreezingSet_digitalPyramid`, isomorphism
   `Papers.arxiv_2304_07365.digitalPyramidIsoBox` onto `boxSet 2 (fun _ ↦ 2 * n)`, and unique
   minimal freezing set `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalPyramid` /
   `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalPyramid` for `1 ≤ n`.
3. **Solid pyramids $Q_n$**: necessity
   `insert_apex_solidPyramidSlice_subset_of_isFreezingSet_digitalSolidPyramid` for `1 ≤ n`,
   freezing `Papers.arxiv_2304_07365.isFreezingSet_digitalSolidPyramid`, and unique minimal
   freezing set `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalSolidPyramid` /
   `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalSolidPyramid` for `1 ≤ n`.

## Main declarations

* **Geometry**: `Papers.arxiv_2304_07365.gridPt`, `Papers.arxiv_2304_07365.pyramidApex`,
  `Papers.arxiv_2304_07365.pyramidNadir`, `Papers.arxiv_2304_07365.pyramidSlice`,
  `Papers.arxiv_2304_07365.pyramidSliceCorners`,
  `Papers.arxiv_2304_07365.solidPyramidSlice`, `Papers.arxiv_2304_07365.digitalPyramid`,
  `Papers.arxiv_2304_07365.digitalSolidPyramid`,
  `Papers.arxiv_2304_07365.pyramidEdgeLR`–`Papers.arxiv_2304_07365.pyramidEdgeBB`,
  `Papers.arxiv_2304_07365.pyramidFaceL`–`Papers.arxiv_2304_07365.pyramidFaceB`,
  `Papers.arxiv_2304_07365.pyramidSlice_self_eq_union_bottomEdges`,
  `Papers.arxiv_2304_07365.digitalPyramid_eq_union_faces`,
  `Papers.arxiv_2304_07365.latticeBoundary_digitalSolidPyramid`.
* **Section 4 theorems**: `Papers.arxiv_2304_07365.not_adj_digitalPyramid_one_of_ne_z`,
  `Papers.arxiv_2304_07365.connected_pyramidSlice_one`,
  `Papers.arxiv_2304_07365.connectedComponent_digitalPyramid_one_supp`,
  `Papers.arxiv_2304_07365.not_connected_digitalPyramid_one`,
  `Papers.arxiv_2304_07365.connected_digitalPyramid`,
  `Papers.arxiv_2304_07365.connected_digitalSolidPyramid`,
  `Papers.arxiv_2304_07365.pyramidSlice_subset_of_isFreezingSet_digitalPyramid`,
  `Papers.arxiv_2304_07365.digitalPyramidIsoBox`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalPyramid`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalPyramid`,
  `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalPyramid`, and
  `insert_apex_solidPyramidSlice_subset_of_isFreezingSet_digitalSolidPyramid`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalSolidPyramid`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalSolidPyramid`,
  `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalSolidPyramid`.

## Source correspondence

Corresponds to Section 4 (lines 854–1159) of `mainJuly20.tex`
(`arXiv:2304.07365v4`):
* Lines 854–959 (`\label{solidPyramidDef}`, edges/faces, and `\label{FreezeP_nSection}`
  $c_1$-disconnectedness): `Papers.arxiv_2304_07365.pyramidSlice`,
  `Papers.arxiv_2304_07365.pyramidSliceCorners`,
  `Papers.arxiv_2304_07365.solidPyramidSlice`, `Papers.arxiv_2304_07365.digitalPyramid`,
  `Papers.arxiv_2304_07365.digitalSolidPyramid`,
  `Papers.arxiv_2304_07365.pyramidEdgeLR`–`Papers.arxiv_2304_07365.pyramidEdgeBB`,
  `Papers.arxiv_2304_07365.pyramidFaceL`–`Papers.arxiv_2304_07365.pyramidFaceB`,
  `Papers.arxiv_2304_07365.not_adj_digitalPyramid_one_of_ne_z`,
  `Papers.arxiv_2304_07365.connected_pyramidSlice_one`,
  `Papers.arxiv_2304_07365.connectedComponent_digitalPyramid_one_supp`,
  `Papers.arxiv_2304_07365.not_connected_digitalPyramid_one`.
* `Lemma 4.1` (`\label{pyramidLikeSquare}`, lines 963–980):
  `Papers.arxiv_2304_07365.digitalPyramidIsoBox`.
* `Theorem 4.3` (`\label{P_nMinFreeze}`, lines 992–1002; using `Theorem 4.2`
  `\label{uniqueRectangleFreezer}` at lines 982–990 via
  `isMinimalFreezingSet_latticeBoundary_boxSet`):
  `Papers.arxiv_2304_07365.pyramidSlice_subset_of_isFreezingSet_digitalPyramid`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalPyramid`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalPyramid`,
  `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalPyramid`.
* `Lemma 4.4` (`\label{W_nInFreezingSet}`, lines 1021–1048):
  `insert_apex_solidPyramidSlice_subset_of_isFreezingSet_digitalSolidPyramid`.
* `Theorem 4.5` (`\label{minFreezeForQ_n}`, lines 1050–1159):
  `Papers.arxiv_2304_07365.isFreezingSet_digitalSolidPyramid`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalSolidPyramid`,
  `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalSolidPyramid`.

## Scope note

* **Positive-height hypothesis `1 ≤ n`**: Following the paper's convention `ℕ = {1, 2, ...}`,
  the necessity and minimality theorems carry `1 ≤ n` in Lean (`n : ℕ` starts at `0`), since for
  `n = 0` we have `P_0 = Q_0 = {(0, 0, 0)}`, whose unique minimal freezing set is `∅`, whereas
  `T_0 = {U} ∪ W_0 = {(0, 0, 0)}`.
-/

public section

namespace Papers.arxiv_2304_07365

open SimpleGraph Combinatorics.Grid

/-! ### 1. Concrete 3D Lattice Geometry, Slices, Edges, and Faces -/

section ConcreteGeometry

/-- Concrete lattice point `(x, y, z) ∈ ℤ³` (`Fin 3 → ℤ`). -/
@[expose] def gridPt (x y z : ℤ) : Fin 3 → ℤ := ![x, y, z]

lemma gridPt_def (x y z : ℤ) : gridPt x y z = ![x, y, z] := rfl
@[simp, grind =] lemma gridPt_zero (x y z : ℤ) : gridPt x y z 0 = x := rfl
@[simp, grind =] lemma gridPt_one (x y z : ℤ) : gridPt x y z 1 = y := rfl
@[simp, grind =] lemma gridPt_two (x y z : ℤ) : gridPt x y z 2 = z := rfl

lemma gridPt_eq_iff (x₁ y₁ z₁ x₂ y₂ z₂ : ℤ) :
    gridPt x₁ y₁ z₁ = gridPt x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
    fun ⟨hx, hy, hz⟩ ↦ by subst hx; subst hy; subst hz; rfl⟩

lemma eq_gridPt (p : Fin 3 → ℤ) : p = gridPt (p 0) (p 1) (p 2) := by
  funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl

/-- The upper apex `U = (0, 0, n)` of height-`n` digital pyramids and suspensions. -/
@[expose] def pyramidApex (n : ℕ) : Fin 3 → ℤ := gridPt 0 0 (n : ℤ)

lemma pyramidApex_def (n : ℕ) : pyramidApex n = gridPt 0 0 (n : ℤ) := rfl
@[simp, grind =] lemma pyramidApex_zero (n : ℕ) : pyramidApex n 0 = 0 := rfl
@[simp, grind =] lemma pyramidApex_one (n : ℕ) : pyramidApex n 1 = 0 := rfl
@[simp, grind =] lemma pyramidApex_two (n : ℕ) : pyramidApex n 2 = (n : ℤ) := rfl

/-- The lower nadir `L = (0, 0, -n)` of height-`n` digital pyramid suspensions. -/
@[expose] def pyramidNadir (n : ℕ) : Fin 3 → ℤ := gridPt 0 0 (-(n : ℤ))

lemma pyramidNadir_def (n : ℕ) : pyramidNadir n = gridPt 0 0 (-(n : ℤ)) := rfl
@[simp, grind =] lemma pyramidNadir_zero (n : ℕ) : pyramidNadir n 0 = 0 := rfl
@[simp, grind =] lemma pyramidNadir_one (n : ℕ) : pyramidNadir n 1 = 0 := rfl
@[simp, grind =] lemma pyramidNadir_two (n : ℕ) : pyramidNadir n 2 = -(n : ℤ) := rfl

private lemma max_abs_eq_iff {a b r : ℤ} (hr : 0 ≤ r) :
    max |a| |b| = r ↔
      ((a = -r ∨ a = r) ∧ -r ≤ b ∧ b ≤ r) ∨ ((b = -r ∨ b = r) ∧ -r ≤ a ∧ a ≤ r) := by
  rw [max_def]; split_ifs with h
  · have h1 : |b| = r ↔ (b = -r ∨ b = r) := by rw [abs_eq hr, or_comm]
    have h2 : |a| ≤ r ↔ -r ≤ a ∧ a ≤ r := abs_le
    refine ⟨fun hb ↦ Or.inr ⟨h1.mp hb, h2.mp (h.trans hb.le)⟩, ?_⟩
    rintro (⟨ha, hb⟩ | ⟨hb, _⟩)
    · have hba := abs_le.mpr hb
      have har : |a| = r := by rcases ha with rfl | rfl <;> simp [abs_of_nonneg hr]
      omega
    · exact h1.mpr hb
  · have h1 : |a| = r ↔ (a = -r ∨ a = r) := by rw [abs_eq hr, or_comm]
    have h2 : |b| ≤ r ↔ -r ≤ b ∧ b ≤ r := abs_le
    refine ⟨fun ha ↦ Or.inl ⟨h1.mp ha, h2.mp (le_of_not_ge h |>.trans ha.le)⟩, ?_⟩
    rintro (⟨ha, _⟩ | ⟨hb, ha⟩)
    · exact h1.mpr ha
    · have hab := abs_le.mpr ha
      have hbr : |b| = r := by rcases hb with rfl | rfl <;> simp [abs_of_nonneg hr]
      omega

/-- The `i`-th square-border horizontal slice `T_i` at height `n - i`. -/
@[expose] def pyramidSlice (n i : ℕ) : Set (Fin 3 → ℤ) :=
  {p | ((p 0 = -(i : ℤ) ∨ p 0 = (i : ℤ)) ∧ -(i : ℤ) ≤ p 1 ∧ p 1 ≤ (i : ℤ) ∨
      (p 1 = -(i : ℤ) ∨ p 1 = (i : ℤ)) ∧ -(i : ℤ) ≤ p 0 ∧ p 0 ≤ (i : ℤ)) ∧
    p 2 = (n : ℤ) - (i : ℤ)}

lemma pyramidSlice_def (n i : ℕ) : pyramidSlice n i =
    {p | ((p 0 = -(i : ℤ) ∨ p 0 = (i : ℤ)) ∧ -(i : ℤ) ≤ p 1 ∧ p 1 ≤ (i : ℤ) ∨
        (p 1 = -(i : ℤ) ∨ p 1 = (i : ℤ)) ∧ -(i : ℤ) ≤ p 0 ∧ p 0 ≤ (i : ℤ)) ∧
      p 2 = (n : ℤ) - (i : ℤ)} := rfl

@[simp, grind =] lemma mem_pyramidSlice {n i : ℕ} {p : Fin 3 → ℤ} :
    p ∈ pyramidSlice n i ↔
      ((p 0 = -(i : ℤ) ∨ p 0 = (i : ℤ)) ∧ -(i : ℤ) ≤ p 1 ∧ p 1 ≤ (i : ℤ) ∨
        (p 1 = -(i : ℤ) ∨ p 1 = (i : ℤ)) ∧ -(i : ℤ) ≤ p 0 ∧ p 0 ≤ (i : ℤ)) ∧
      p 2 = (n : ℤ) - (i : ℤ) := Iff.rfl

/-- Coordinate maximum characterization of `pyramidSlice`. -/
theorem mem_pyramidSlice_iff_max {n i : ℕ} {p : Fin 3 → ℤ} :
    p ∈ pyramidSlice n i ↔ max |p 0| |p 1| = (i : ℤ) ∧ p 2 = (n : ℤ) - (i : ℤ) := by
  rw [mem_pyramidSlice, max_abs_eq_iff (Int.natCast_nonneg i)]

/-- The four corner points `T_i'` of the `i`-th horizontal slice `T_i`. -/
@[expose] def pyramidSliceCorners (n i : ℕ) : Set (Fin 3 → ℤ) :=
  {p | (p 0 = -(i : ℤ) ∨ p 0 = (i : ℤ)) ∧ (p 1 = -(i : ℤ) ∨ p 1 = (i : ℤ)) ∧
    p 2 = (n : ℤ) - (i : ℤ)}

lemma pyramidSliceCorners_def (n i : ℕ) : pyramidSliceCorners n i =
    {p | (p 0 = -(i : ℤ) ∨ p 0 = (i : ℤ)) ∧ (p 1 = -(i : ℤ) ∨ p 1 = (i : ℤ)) ∧
      p 2 = (n : ℤ) - (i : ℤ)} := rfl

@[simp, grind =] lemma mem_pyramidSliceCorners {n i : ℕ} {p : Fin 3 → ℤ} :
    p ∈ pyramidSliceCorners n i ↔
      (p 0 = -(i : ℤ) ∨ p 0 = (i : ℤ)) ∧ (p 1 = -(i : ℤ) ∨ p 1 = (i : ℤ)) ∧
      p 2 = (n : ℤ) - (i : ℤ) := Iff.rfl

lemma pyramidSliceCorners_subset_pyramidSlice (n i : ℕ) :
    pyramidSliceCorners n i ⊆ pyramidSlice n i := fun _ hp ↦
  ⟨Or.inl ⟨hp.1, by rcases hp.2.1 with h | h <;> omega⟩, hp.2.2⟩

/-- The `i`-th solid horizontal square slice `W_i = [-i, i]_ℤ² × {n - i}`. -/
@[expose] def solidPyramidSlice (n i : ℕ) : Set (Fin 3 → ℤ) :=
  {p | -(i : ℤ) ≤ p 0 ∧ p 0 ≤ (i : ℤ) ∧ -(i : ℤ) ≤ p 1 ∧ p 1 ≤ (i : ℤ) ∧
    p 2 = (n : ℤ) - (i : ℤ)}

lemma solidPyramidSlice_def (n i : ℕ) : solidPyramidSlice n i =
    {p | -(i : ℤ) ≤ p 0 ∧ p 0 ≤ (i : ℤ) ∧ -(i : ℤ) ≤ p 1 ∧ p 1 ≤ (i : ℤ) ∧
      p 2 = (n : ℤ) - (i : ℤ)} := rfl

@[simp, grind =] lemma mem_solidPyramidSlice {n i : ℕ} {p : Fin 3 → ℤ} :
    p ∈ solidPyramidSlice n i ↔
      -(i : ℤ) ≤ p 0 ∧ p 0 ≤ (i : ℤ) ∧ -(i : ℤ) ≤ p 1 ∧ p 1 ≤ (i : ℤ) ∧
      p 2 = (n : ℤ) - (i : ℤ) := Iff.rfl

/-- Absolute-value characterization of `solidPyramidSlice`. -/
theorem mem_solidPyramidSlice_iff_abs {n i : ℕ} {p : Fin 3 → ℤ} :
    p ∈ solidPyramidSlice n i ↔ |p 0| ≤ (i : ℤ) ∧ |p 1| ≤ (i : ℤ) ∧ p 2 = (n : ℤ) - (i : ℤ) := by
  rw [mem_solidPyramidSlice, abs_le, abs_le]; tauto

lemma pyramidSlice_subset_solidPyramidSlice (n i : ℕ) :
    pyramidSlice n i ⊆ solidPyramidSlice n i := fun _ hp ↦ by
  rw [mem_pyramidSlice_iff_max] at hp; rw [mem_solidPyramidSlice_iff_abs]
  exact ⟨le_max_left _ _ |>.trans_eq hp.1, le_max_right _ _ |>.trans_eq hp.1, hp.2⟩

/-- The surface of the height-`n` digital pyramid `P_n = ⋃_{i=0}^n T_i` in `ℤ³`. -/
@[expose] def digitalPyramid (n : ℕ) : Set (Fin 3 → ℤ) := ⋃ i ∈ Set.Iic n, pyramidSlice n i

lemma digitalPyramid_def (n : ℕ) :
    digitalPyramid n = ⋃ i ∈ Set.Iic n, pyramidSlice n i := rfl

lemma mem_digitalPyramid {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalPyramid n ↔ ∃ i ≤ n, p ∈ pyramidSlice n i := by
  simp only [digitalPyramid_def, Set.mem_iUnion, Set.mem_Iic, exists_prop]

/-- Coordinate characterization of `digitalPyramid`. -/
theorem mem_digitalPyramid_iff_coords {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalPyramid n ↔ 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ max |p 0| |p 1| = (n : ℤ) - p 2 := by
  rw [mem_digitalPyramid]; constructor
  · rintro ⟨i, hi, hp⟩; rw [mem_pyramidSlice_iff_max] at hp; omega
  · rintro ⟨hp0, hpn, hmax⟩
    refine ⟨((n : ℤ) - p 2).toNat, by omega, ?_⟩; rw [mem_pyramidSlice_iff_max]; omega

/-- The height-`n` solid digital pyramid `Q_n = ⋃_{i=0}^n W_i` in `ℤ³`. -/
@[expose] def digitalSolidPyramid (n : ℕ) : Set (Fin 3 → ℤ) :=
  ⋃ i ∈ Set.Iic n, solidPyramidSlice n i

lemma digitalSolidPyramid_def (n : ℕ) :
    digitalSolidPyramid n = ⋃ i ∈ Set.Iic n, solidPyramidSlice n i := rfl

lemma mem_digitalSolidPyramid {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalSolidPyramid n ↔ ∃ i ≤ n, p ∈ solidPyramidSlice n i := by
  simp only [digitalSolidPyramid_def, Set.mem_iUnion, Set.mem_Iic, exists_prop]

/-- Coordinate characterization of `digitalSolidPyramid`. -/
theorem mem_digitalSolidPyramid_iff_coords {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalSolidPyramid n ↔
      0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧ |p 1| ≤ (n : ℤ) - p 2 := by
  rw [mem_digitalSolidPyramid]; constructor
  · rintro ⟨i, hi, hp⟩; rw [mem_solidPyramidSlice_iff_abs] at hp; omega
  · rintro ⟨hp0, hpn, h0, h1⟩
    refine ⟨((n : ℤ) - p 2).toNat, by omega, ?_⟩; rw [mem_solidPyramidSlice_iff_abs]; omega

lemma digitalPyramid_subset_digitalSolidPyramid (n : ℕ) :
    digitalPyramid n ⊆ digitalSolidPyramid n := fun _ hp ↦ by
  rw [mem_digitalPyramid_iff_coords] at hp; rw [mem_digitalSolidPyramid_iff_coords]
  exact ⟨hp.1, hp.2.1, le_max_left _ _ |>.trans_eq hp.2.2, le_max_right _ _ |>.trans_eq hp.2.2⟩

lemma pyramidApex_mem_digitalPyramid (n : ℕ) : pyramidApex n ∈ digitalPyramid n := by
  simp [mem_digitalPyramid_iff_coords, pyramidApex_def]

lemma pyramidApex_mem_digitalSolidPyramid (n : ℕ) : pyramidApex n ∈ digitalSolidPyramid n :=
  digitalPyramid_subset_digitalSolidPyramid n (pyramidApex_mem_digitalPyramid n)

lemma pyramidSlice_subset_digitalPyramid {n i : ℕ} (hi : i ≤ n) :
    pyramidSlice n i ⊆ digitalPyramid n := fun _ hp ↦ mem_digitalPyramid.mpr ⟨i, hi, hp⟩

lemma solidPyramidSlice_subset_digitalSolidPyramid {n i : ℕ} (hi : i ≤ n) :
    solidPyramidSlice n i ⊆ digitalSolidPyramid n := fun _ hp ↦
  mem_digitalSolidPyramid.mpr ⟨i, hi, hp⟩

/-- Finiteness of `digitalSolidPyramid`. -/
theorem digitalSolidPyramid_finite (n : ℕ) : (digitalSolidPyramid n).Finite := by
  refine (intLInfBall (0 : Fin 3 → ℤ) n).finite_toSet.subset fun p hp ↦ ?_
  rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le] at hp
  rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff]
  intro i; rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]; match i with | 0 | 1 | 2 => omega

/-- Finiteness of `digitalPyramid`. -/
theorem digitalPyramid_finite (n : ℕ) : (digitalPyramid n).Finite :=
  (digitalSolidPyramid_finite n).subset (digitalPyramid_subset_digitalSolidPyramid n)

/-- Left-rear slanted edge `LR` from `(-n, -n, 0)` to `U = (0, 0, n)`. -/
@[expose] def pyramidEdgeLR (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ p 1 = -((n : ℤ) - p 2)}
lemma pyramidEdgeLR_def (n : ℕ) : pyramidEdgeLR n =
    {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ p 1 = -((n : ℤ) - p 2)} := rfl
@[simp, grind =] lemma mem_pyramidEdgeLR {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidEdgeLR n ↔
    0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ p 1 = -((n : ℤ) - p 2) := Iff.rfl

/-- Left-front slanted edge `LF` from `(n, -n, 0)` to `U = (0, 0, n)`. -/
@[expose] def pyramidEdgeLF (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ p 1 = -((n : ℤ) - p 2)}
lemma pyramidEdgeLF_def (n : ℕ) : pyramidEdgeLF n =
    {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ p 1 = -((n : ℤ) - p 2)} := rfl
@[simp, grind =] lemma mem_pyramidEdgeLF {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidEdgeLF n ↔
    0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ p 1 = -((n : ℤ) - p 2) := Iff.rfl

/-- Right-front slanted edge `RF` from `(n, n, 0)` to `U = (0, 0, n)`. -/
@[expose] def pyramidEdgeRF (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ p 1 = (n : ℤ) - p 2}
lemma pyramidEdgeRF_def (n : ℕ) : pyramidEdgeRF n =
    {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ p 1 = (n : ℤ) - p 2} := rfl
@[simp, grind =] lemma mem_pyramidEdgeRF {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidEdgeRF n ↔
    0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ p 1 = (n : ℤ) - p 2 := Iff.rfl

/-- Right-rear slanted edge `RR` from `(-n, n, 0)` to `U = (0, 0, n)`. -/
@[expose] def pyramidEdgeRR (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ p 1 = (n : ℤ) - p 2}
lemma pyramidEdgeRR_def (n : ℕ) : pyramidEdgeRR n =
    {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ p 1 = (n : ℤ) - p 2} := rfl
@[simp, grind =] lemma mem_pyramidEdgeRR {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidEdgeRR n ↔
    0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ p 1 = (n : ℤ) - p 2 := Iff.rfl

/-- Bottom-left edge `BL` from `(-n, -n, 0)` to `(n, -n, 0)`. -/
@[expose] def pyramidEdgeBL (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | -(n : ℤ) ≤ p 0 ∧ p 0 ≤ (n : ℤ) ∧ p 1 = -(n : ℤ) ∧ p 2 = 0}
lemma pyramidEdgeBL_def (n : ℕ) : pyramidEdgeBL n =
    {p | -(n : ℤ) ≤ p 0 ∧ p 0 ≤ (n : ℤ) ∧ p 1 = -(n : ℤ) ∧ p 2 = 0} := rfl
@[simp, grind =] lemma mem_pyramidEdgeBL {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidEdgeBL n ↔
    -(n : ℤ) ≤ p 0 ∧ p 0 ≤ (n : ℤ) ∧ p 1 = -(n : ℤ) ∧ p 2 = 0 := Iff.rfl

/-- Bottom-front edge `BF` from `(n, -n, 0)` to `(n, n, 0)`. -/
@[expose] def pyramidEdgeBF (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | p 0 = (n : ℤ) ∧ -(n : ℤ) ≤ p 1 ∧ p 1 ≤ (n : ℤ) ∧ p 2 = 0}
lemma pyramidEdgeBF_def (n : ℕ) : pyramidEdgeBF n =
    {p | p 0 = (n : ℤ) ∧ -(n : ℤ) ≤ p 1 ∧ p 1 ≤ (n : ℤ) ∧ p 2 = 0} := rfl
@[simp, grind =] lemma mem_pyramidEdgeBF {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidEdgeBF n ↔
    p 0 = (n : ℤ) ∧ -(n : ℤ) ≤ p 1 ∧ p 1 ≤ (n : ℤ) ∧ p 2 = 0 := Iff.rfl

/-- Bottom-right edge `BR` from `(n, n, 0)` to `(-n, n, 0)`. -/
@[expose] def pyramidEdgeBR (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | -(n : ℤ) ≤ p 0 ∧ p 0 ≤ (n : ℤ) ∧ p 1 = (n : ℤ) ∧ p 2 = 0}
lemma pyramidEdgeBR_def (n : ℕ) : pyramidEdgeBR n =
    {p | -(n : ℤ) ≤ p 0 ∧ p 0 ≤ (n : ℤ) ∧ p 1 = (n : ℤ) ∧ p 2 = 0} := rfl
@[simp, grind =] lemma mem_pyramidEdgeBR {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidEdgeBR n ↔
    -(n : ℤ) ≤ p 0 ∧ p 0 ≤ (n : ℤ) ∧ p 1 = (n : ℤ) ∧ p 2 = 0 := Iff.rfl

/-- Bottom-back edge `BB` from `(-n, n, 0)` to `(-n, -n, 0)`. -/
@[expose] def pyramidEdgeBB (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | p 0 = -(n : ℤ) ∧ -(n : ℤ) ≤ p 1 ∧ p 1 ≤ (n : ℤ) ∧ p 2 = 0}
lemma pyramidEdgeBB_def (n : ℕ) : pyramidEdgeBB n =
    {p | p 0 = -(n : ℤ) ∧ -(n : ℤ) ≤ p 1 ∧ p 1 ≤ (n : ℤ) ∧ p 2 = 0} := rfl
@[simp, grind =] lemma mem_pyramidEdgeBB {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidEdgeBB n ↔
    p 0 = -(n : ℤ) ∧ -(n : ℤ) ≤ p 1 ∧ p 1 ≤ (n : ℤ) ∧ p 2 = 0 := Iff.rfl

/-- Left triangular face `L` of the height-`n` digital pyramid (edges `BL, LR, LF`). -/
@[expose] def pyramidFaceL (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧ p 1 = -((n : ℤ) - p 2)}
lemma pyramidFaceL_def (n : ℕ) : pyramidFaceL n =
    {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧ p 1 = -((n : ℤ) - p 2)} := rfl
@[simp, grind =] lemma mem_pyramidFaceL {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidFaceL n ↔
    0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧ p 1 = -((n : ℤ) - p 2) := Iff.rfl

/-- Front triangular face `F` of the height-`n` digital pyramid (edges `BF, LF, RF`). -/
@[expose] def pyramidFaceF (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ |p 1| ≤ (n : ℤ) - p 2}
lemma pyramidFaceF_def (n : ℕ) : pyramidFaceF n =
    {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ |p 1| ≤ (n : ℤ) - p 2} := rfl
@[simp, grind =] lemma mem_pyramidFaceF {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidFaceF n ↔
    0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = (n : ℤ) - p 2 ∧ |p 1| ≤ (n : ℤ) - p 2 := Iff.rfl

/-- Right triangular face `R` of the height-`n` digital pyramid (edges `BR, RF, RR`). -/
@[expose] def pyramidFaceR (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧ p 1 = (n : ℤ) - p 2}
lemma pyramidFaceR_def (n : ℕ) : pyramidFaceR n =
    {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧ p 1 = (n : ℤ) - p 2} := rfl
@[simp, grind =] lemma mem_pyramidFaceR {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidFaceR n ↔
    0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧ p 1 = (n : ℤ) - p 2 := Iff.rfl

/-- Back triangular face `B` of the height-`n` digital pyramid (edges `BB, RR, LR`). -/
@[expose] def pyramidFaceB (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ |p 1| ≤ (n : ℤ) - p 2}
lemma pyramidFaceB_def (n : ℕ) : pyramidFaceB n =
    {p | 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ |p 1| ≤ (n : ℤ) - p 2} := rfl
@[simp, grind =] lemma mem_pyramidFaceB {n : ℕ} {p : Fin 3 → ℤ} : p ∈ pyramidFaceB n ↔
    0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ p 0 = -((n : ℤ) - p 2) ∧ |p 1| ≤ (n : ℤ) - p 2 := Iff.rfl

/-- Decomposition of the base slice `T_n` as `BL ∪ BF ∪ BR ∪ BB`. -/
theorem pyramidSlice_self_eq_union_bottomEdges (n : ℕ) :
    pyramidSlice n n = pyramidEdgeBL n ∪ pyramidEdgeBF n ∪ pyramidEdgeBR n ∪ pyramidEdgeBB n := by
  ext p; simp only [mem_pyramidSlice, Set.mem_union, mem_pyramidEdgeBL, mem_pyramidEdgeBF,
    mem_pyramidEdgeBR, mem_pyramidEdgeBB]; omega

/-- Decomposition of the surface pyramid `P_n` as the union of its four faces `L ∪ F ∪ R ∪ B`. -/
theorem digitalPyramid_eq_union_faces (n : ℕ) :
    digitalPyramid n = pyramidFaceL n ∪ pyramidFaceF n ∪ pyramidFaceR n ∪ pyramidFaceB n := by
  ext p; simp only [mem_digitalPyramid_iff_coords, Set.mem_union, mem_pyramidFaceL,
    mem_pyramidFaceF, mem_pyramidFaceR, mem_pyramidFaceB]; constructor
  · rintro ⟨h0, hn, hmax⟩; rw [max_abs_eq_iff (by omega)] at hmax; simp only [abs_le]
    rcases hmax with ⟨hpx | hpx, hpy⟩ | ⟨hpy | hpy, hpx⟩
    · exact Or.inr ⟨h0, hn, hpx, hpy⟩
    · exact Or.inl (Or.inl (Or.inr ⟨h0, hn, hpx, hpy⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨h0, hn, hpx, hpy⟩))
    · exact Or.inl (Or.inr ⟨h0, hn, hpx, hpy⟩)
  · simp only [abs_le]
    rintro (((⟨h0, hn, hpx, hpy⟩ | ⟨h0, hn, hpx, hpy⟩) | ⟨h0, hn, hpx, hpy⟩) | ⟨h0, hn, hpx, hpy⟩)
    · exact ⟨h0, hn, (max_abs_eq_iff (by omega)).mpr (Or.inr ⟨Or.inl hpy, hpx⟩)⟩
    · exact ⟨h0, hn, (max_abs_eq_iff (by omega)).mpr (Or.inl ⟨Or.inr hpx, hpy⟩)⟩
    · exact ⟨h0, hn, (max_abs_eq_iff (by omega)).mpr (Or.inr ⟨Or.inr hpy, hpx⟩)⟩
    · exact ⟨h0, hn, (max_abs_eq_iff (by omega)).mpr (Or.inl ⟨Or.inl hpx, hpy⟩)⟩

/-- Exact lattice boundary of the solid digital pyramid `Q_n`: `Bd(Q_n) = P_n ∪ W_n`. -/
theorem latticeBoundary_digitalSolidPyramid (n : ℕ) :
    latticeBoundary 3 (digitalSolidPyramid n) = digitalPyramid n ∪ solidPyramidSlice n n := by
  ext p; rw [mem_latticeBoundary, mem_digitalSolidPyramid_iff_coords, Set.mem_union,
    mem_digitalPyramid_iff_coords, mem_solidPyramidSlice_iff_abs]; constructor
  · rintro ⟨⟨hp0, hpn, h0, h1⟩, y, hy, hadj⟩
    obtain ⟨i, hrest, hi⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    rw [abs_eq zero_le_one] at hi; rw [abs_le] at h0 h1
    have hy_fail : ¬ (0 ≤ y 2 ∧ y 2 ≤ (n : ℤ) ∧
        (-(n : ℤ) + y 2 ≤ y 0 ∧ y 0 ≤ (n : ℤ) - y 2) ∧
        (-(n : ℤ) + y 2 ≤ y 1 ∧ y 1 ≤ (n : ℤ) - y 2)) := fun ⟨ha, hb, hc, hd⟩ ↦
      hy (mem_digitalSolidPyramid_iff_coords.mpr
        ⟨ha, hb, abs_le.mpr ⟨by omega, hc.2⟩, abs_le.mpr ⟨by omega, hd.2⟩⟩)
    rw [max_abs_eq_iff (by omega)]
    match i with
    | 0 =>
      have := hrest 1 (by decide); have := hrest 2 (by decide)
      exact Or.inl ⟨hp0, hpn, Or.inl ⟨by omega, h1⟩⟩
    | 1 =>
      have := hrest 0 (by decide); have := hrest 2 (by decide)
      exact Or.inl ⟨hp0, hpn, Or.inr ⟨by omega, h0⟩⟩
    | 2 =>
      have := hrest 0 (by decide); have := hrest 1 (by decide)
      by_cases hpz : p 2 = 0
      · right; rw [abs_le, abs_le]; omega
      · left; refine ⟨hp0, hpn, ?_⟩
        by_cases hax : p 0 = -((n : ℤ) - p 2) ∨ p 0 = (n : ℤ) - p 2
        · exact Or.inl ⟨hax, h1⟩
        · exact Or.inr ⟨by omega, h0⟩
  · intro hp_union
    have hp_mem : 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧ |p 1| ≤ (n : ℤ) - p 2 := by
      rcases hp_union with ⟨hp0, hpn, hmax⟩ | ⟨h0, h1, hp2⟩
      · exact ⟨hp0, hpn, le_max_left _ _ |>.trans_eq hmax, le_max_right _ _ |>.trans_eq hmax⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨hp_mem, ?_⟩; rcases hp_mem with ⟨hp0, hpn, h0, h1⟩; rw [abs_le] at h0 h1
    rcases hp_union with ⟨_, _, hmax⟩ | ⟨_, _, hp2⟩
    · rw [max_abs_eq_iff (by omega)] at hmax; rcases hmax with ⟨hax, _⟩ | ⟨hay, _⟩
      · let d : ℤ := if p 0 = (n : ℤ) - p 2 then 1 else -1
        refine ⟨p + intAxisPoint 3 0 d, ?_, ?_⟩
        · rw [mem_digitalSolidPyramid_iff_coords, abs_le]
          simp only [Pi.add_apply, intAxisPoint_apply, Fin.reduceEq, ↓reduceIte]
          dsimp [d]; split_ifs <;> omega
        · rw [intLatticeGraph_adj_iff_exists_unique_coord]
          refine ⟨0, fun j hj ↦ by simp [hj], ?_⟩
          simp only [Pi.add_apply, intAxisPoint_apply, ↓reduceIte, d]; rw [abs_eq zero_le_one]
          split_ifs <;> omega
      · let d : ℤ := if p 1 = (n : ℤ) - p 2 then 1 else -1
        refine ⟨p + intAxisPoint 3 1 d, ?_, ?_⟩
        · rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le]
          simp only [Pi.add_apply, intAxisPoint_apply, Fin.reduceEq, ↓reduceIte]
          dsimp [d]; split_ifs <;> omega
        · rw [intLatticeGraph_adj_iff_exists_unique_coord]
          refine ⟨1, fun j hj ↦ by simp [hj], ?_⟩
          simp only [Pi.add_apply, intAxisPoint_apply, ↓reduceIte, d]; rw [abs_eq zero_le_one]
          split_ifs <;> omega
    · refine ⟨p - intAxisPoint 3 2 1, ?_, ?_⟩
      · rw [mem_digitalSolidPyramid_iff_coords]
        simp only [Pi.sub_apply, intAxisPoint_apply, ↓reduceIte]; omega
      · rw [intLatticeGraph_adj_iff_exists_unique_coord]
        exact ⟨2, fun j hj ↦ by simp [hj], by simp⟩

end ConcreteGeometry

/-! ### 2. Reusable 3D Grid Adjacency, Distance, Displacement, and Segment-Pulling Helpers -/

section SharedHelpers

private lemma eq_or_abs_sub_eq_one_iff {a b : ℤ} : (a = b ∨ |a - b| = 1) ↔ |a - b| ≤ 1 := by
  rw [abs_le, abs_eq zero_le_one]; constructor
  · rintro (rfl | h) <;> omega
  · intro ⟨h1, h2⟩; by_cases heq : a = b
    · exact Or.inl heq
    · exact Or.inr (by omega)

/-- Explicit coordinate characterization of `c₃`-adjacency in `ℤ³`. -/
lemma digitalGridGraph_three_three_adj_iff {p q : Fin 3 → ℤ} :
    (digitalGridGraph 3 3).Adj p q ↔
      p ≠ q ∧ |p 0 - q 0| ≤ 1 ∧ |p 1 - q 1| ≤ 1 ∧ |p 2 - q 2| ≤ 1 := by
  rw [digitalGridGraph_adj_iff_coords]; constructor
  · rintro ⟨hne, _, hc⟩
    exact ⟨hne, eq_or_abs_sub_eq_one_iff.mp (hc 0), eq_or_abs_sub_eq_one_iff.mp (hc 1),
      eq_or_abs_sub_eq_one_iff.mp (hc 2)⟩
  · rintro ⟨hne, h0, h1, h2⟩
    refine ⟨hne, (Finset.card_filter_le _ _).trans (Finset.card_fin 3).le, fun i ↦ ?_⟩
    match i with
    | 0 => exact eq_or_abs_sub_eq_one_iff.mpr h0
    | 1 => exact eq_or_abs_sub_eq_one_iff.mpr h1
    | 2 => exact eq_or_abs_sub_eq_one_iff.mpr h2

/-- Explicit coordinate characterization of `c₂`-adjacency in `ℤ²`. -/
lemma digitalGridGraph_two_two_adj_iff {p q : Fin 2 → ℤ} :
    (digitalGridGraph 2 2).Adj p q ↔ p ≠ q ∧ |p 0 - q 0| ≤ 1 ∧ |p 1 - q 1| ≤ 1 := by
  rw [digitalGridGraph_adj_iff_coords]; constructor
  · rintro ⟨hne, _, hc⟩
    exact ⟨hne, eq_or_abs_sub_eq_one_iff.mp (hc 0), eq_or_abs_sub_eq_one_iff.mp (hc 1)⟩
  · rintro ⟨hne, h0, h1⟩
    refine ⟨hne, (Finset.card_filter_le _ _).trans (Finset.card_fin 2).le, fun i ↦ ?_⟩
    match i with
    | 0 => exact eq_or_abs_sub_eq_one_iff.mpr h0
    | 1 => exact eq_or_abs_sub_eq_one_iff.mpr h1

/-- Reflexive `c₃`-adjacency in `ℤ³` (`p = q ∨ Adj p q`) in coordinate form. -/
lemma eq_or_adj_digitalGridGraph_three_iff {p q : Fin 3 → ℤ} :
    (p = q ∨ (digitalGridGraph 3 3).Adj p q) ↔
      |p 0 - q 0| ≤ 1 ∧ |p 1 - q 1| ≤ 1 ∧ |p 2 - q 2| ≤ 1 := by
  rw [digitalGridGraph_three_three_adj_iff]; constructor
  · rintro (rfl | ⟨_, h0, h1, h2⟩)
    · simp
    · exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    by_cases hpq : p = q
    · exact Or.inl hpq
    · exact Or.inr ⟨hpq, h0, h1, h2⟩

private lemma abs_sub_le_walk_length_induce {X : Set (Fin 3 → ℤ)} {x y : X}
    (w : ((digitalGridGraph 3 3).induce X).Walk x y) (i : Fin 3) :
    |x.1 i - y.1 i| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons a b _ hadj _ ih =>
    have hadj' := digitalGridGraph_three_three_adj_iff.mp hadj
    have hstep : |a.1 i - b.1 i| ≤ 1 := by
      match i with | 0 => exact hadj'.2.1 | 1 => exact hadj'.2.2.1 | 2 => exact hadj'.2.2.2
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]; rw [abs_le] at hstep ih ⊢; omega

/-- Coordinate-wise lower bound on `edist` in any induced subgraph of `digitalGridGraph 3 3`. -/
lemma abs_sub_le_of_edist_le_induce {X : Set (Fin 3 → ℤ)} {x y : X} {d : ℕ}
    (h : ((digitalGridGraph 3 3).induce X).edist x y ≤ d) (i : Fin 3) :
    |x.1 i - y.1 i| ≤ (d : ℤ) := by
  have h1 : ((x.1 i - y.1 i).natAbs : ℕ∞) ≤ ((digitalGridGraph 3 3).induce X).edist x y :=
    le_iInf fun w ↦ Nat.cast_le.mpr (Int.ofNat_le.mp (by
      simpa [Int.natCast_natAbs] using abs_sub_le_walk_length_induce w i))
  have h2 : (x.1 i - y.1 i).natAbs ≤ d := Nat.cast_le.mp (h1.trans h)
  rw [← Int.ofNat_le, Int.natCast_natAbs] at h2; exact h2

private lemma walk_eq_of_length_eq_of_getVert {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {q₁ q₂ : G.Walk u v}, q₁.length = q₂.length →
      (∀ k ≤ q₁.length, q₁.getVert k = q₂.getVert k) → q₁ = q₂
  | .nil, .nil, _, _ => rfl
  | .cons h₁ r₁, .cons h₂ r₂, hlen, hvert => by
    have h1 : r₁.length = r₂.length := by simpa using hlen
    have hv1 := hvert 1 (by simp); simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hv1
    subst hv1; congr 1
    exact walk_eq_of_length_eq_of_getVert h1 fun k hk ↦ by
      simpa [Walk.getVert_cons_succ] using hvert (k + 1) (by simp; omega)

private def stepTowardZero (a : ℤ) : ℤ :=
  if 0 < a then a - 1 else if a < 0 then a + 1 else 0

private lemma abs_stepTowardZero_of_pos {a r : ℤ} (ha : |a| ≤ r) (hr : 1 ≤ r) :
    |stepTowardZero a| ≤ r - 1 ∧ |a - stepTowardZero a| ≤ 1 := by
  rw [abs_le] at ha; rw [abs_le, abs_le]; dsimp [stepTowardZero]; split_ifs <;> omega

private lemma edist_sub_apex_le_of_step {n : ℕ} {X : Set (Fin 3 → ℤ)}
    (hU : pyramidApex n ∈ X)
    (hbounds : ∀ p ∈ X, 0 ≤ p 2 ∧ p 2 ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - p 2 ∧
      |p 1| ≤ (n : ℤ) - p 2)
    (hstep : ∀ p ∈ X, p 2 < (n : ℤ) →
      gridPt (stepTowardZero (p 0)) (stepTowardZero (p 1)) (p 2 + 1) ∈ X) (x : X) :
    ((digitalGridGraph 3 3).induce X).edist x ⟨pyramidApex n, hU⟩ ≤ ((n : ℤ) - x.1 2).toNat := by
  suffices h : ∀ d : ℕ, ∀ y : X, ((n : ℤ) - y.1 2).toNat = d →
      ((digitalGridGraph 3 3).induce X).edist y ⟨pyramidApex n, hU⟩ ≤ d from
    h ((n : ℤ) - x.1 2).toNat x rfl
  intro d; induction d with
  | zero =>
    intro y hy0; have hyb := hbounds y.1 y.2; rw [abs_le, abs_le] at hyb
    have hyeq : y = ⟨pyramidApex n, hU⟩ := by
      apply Subtype.ext; dsimp only; rw [eq_gridPt y.1, pyramidApex_def]; congr 1 <;> omega
    simp [hyeq]
  | succ d ih =>
    intro y hy_succ; have hyb := hbounds y.1 y.2; have hlt : y.1 2 < (n : ℤ) := by omega
    let y' : Fin 3 → ℤ := gridPt (stepTowardZero (y.1 0)) (stepTowardZero (y.1 1)) (y.1 2 + 1)
    have hy'mem : y' ∈ X := hstep y.1 y.2 hlt
    have hadj : ((digitalGridGraph 3 3).induce X).Adj y ⟨y', hy'mem⟩ := by
      change (digitalGridGraph 3 3).Adj y.1 y'; rw [digitalGridGraph_three_three_adj_iff]
      have ha := abs_stepTowardZero_of_pos hyb.2.2.1 (by omega)
      have hb := abs_stepTowardZero_of_pos hyb.2.2.2 (by omega)
      exact ⟨fun h ↦ by have h2 := congrFun h 2; simp [y'] at h2,
        by simpa [y'] using ha.2, by simpa [y'] using hb.2, by simp [y']⟩
    calc ((digitalGridGraph 3 3).induce X).edist y ⟨pyramidApex n, hU⟩
        ≤ ((digitalGridGraph 3 3).induce X).edist y ⟨y', hy'mem⟩ +
            ((digitalGridGraph 3 3).induce X).edist ⟨y', hy'mem⟩ ⟨pyramidApex n, hU⟩ :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hadj).le
          (ih ⟨y', hy'mem⟩ (by simp [y']; omega))
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

/-- Shortest-path upper bound `edist x U ≤ n - x.1 2` inside `(P_n, c_3)`. -/
lemma edist_digitalPyramid_le_sub (n : ℕ) (x : digitalPyramid n) :
    ((digitalGridGraph 3 3).induce (digitalPyramid n)).edist
        x ⟨pyramidApex n, pyramidApex_mem_digitalPyramid n⟩ ≤ ((n : ℤ) - x.1 2).toNat := by
  refine edist_sub_apex_le_of_step (pyramidApex_mem_digitalPyramid n) (fun p hp ↦ ?_)
    (fun p hp hlt ↦ ?_) x
  · rw [mem_digitalPyramid_iff_coords] at hp
    exact ⟨hp.1, hp.2.1, le_max_left _ _ |>.trans_eq hp.2.2, le_max_right _ _ |>.trans_eq hp.2.2⟩
  · rw [mem_digitalPyramid_iff_coords] at hp ⊢
    simp only [gridPt_zero, gridPt_one, gridPt_two]
    have ha := abs_stepTowardZero_of_pos (le_max_left |p 0| |p 1| |>.trans_eq hp.2.2) (by omega)
    have hb := abs_stepTowardZero_of_pos (le_max_right |p 0| |p 1| |>.trans_eq hp.2.2) (by omega)
    have hr := hp.2.2; rw [max_abs_eq_iff (by omega)] at hr
    refine ⟨by omega, by omega, (max_abs_eq_iff (by omega)).mpr ?_⟩
    rw [abs_le] at ha hb; dsimp [stepTowardZero] at *
    rcases hr with ⟨hpa | hpa, hpb⟩ | ⟨hpb | hpb, hpa⟩ <;> split_ifs at * <;> omega

/-- Shortest-path upper bound `edist x U ≤ n - x.1 2` inside `(Q_n, c_3)`. -/
lemma edist_digitalSolidPyramid_le_sub (n : ℕ) (x : digitalSolidPyramid n) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist
        x ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramid n⟩ ≤ ((n : ℤ) - x.1 2).toNat := by
  refine edist_sub_apex_le_of_step (pyramidApex_mem_digitalSolidPyramid n)
    (fun p hp ↦ mem_digitalSolidPyramid_iff_coords.mp hp) (fun p hp _ ↦ ?_) x
  rw [mem_digitalSolidPyramid_iff_coords] at hp ⊢; simp only [gridPt_zero, gridPt_one, gridPt_two]
  have ha := abs_stepTowardZero_of_pos hp.2.2.1 (by omega)
  have hb := abs_stepTowardZero_of_pos hp.2.2.2 (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Contracts boundary coordinates `±n` to `±(n - 1)` while leaving interior coordinates fixed. -/
@[expose] def shrinkCoord (n : ℕ) (a : ℤ) : ℤ :=
  if a = (n : ℤ) then (n : ℤ) - 1 else if a = -(n : ℤ) then -((n : ℤ) - 1) else a

lemma shrinkCoord_def (n : ℕ) (a : ℤ) : shrinkCoord n a =
    if a = (n : ℤ) then (n : ℤ) - 1 else if a = -(n : ℤ) then -((n : ℤ) - 1) else a := rfl

lemma abs_shrinkCoord_le {n : ℕ} (hn : 1 ≤ n) {a : ℤ} (ha : |a| ≤ (n : ℤ)) :
    |shrinkCoord n a| ≤ (n : ℤ) - 1 := by
  rw [abs_le] at ha ⊢; rw [shrinkCoord_def]; split_ifs <;> omega

lemma abs_shrinkCoord_eq_of_eq {n : ℕ} (hn : 1 ≤ n) {a : ℤ} (ha : |a| = (n : ℤ)) :
    |shrinkCoord n a| = (n : ℤ) - 1 := by
  rw [abs_eq (by omega)] at ha ⊢; rw [shrinkCoord_def]; split_ifs <;> omega

lemma abs_sub_shrinkCoord_le_one {n : ℕ} {a z : ℤ} (hz : |z| ≤ (n : ℤ)) (haz : |z - a| ≤ 1) :
    |z - shrinkCoord n a| ≤ 1 := by
  rw [abs_le] at hz haz ⊢; rw [shrinkCoord_def]; split_ifs <;> omega

/-- Single-point displacement criterion showing `A` is not freezing for `(X, c_3)` when `y ∉ A`
can be moved to a distinct point `d ∈ X` within `ℓ_∞`-distance `1` of every neighbor of `y`. -/
lemma not_isFreezingSet_of_displace_coords {X : Set (Fin 3 → ℤ)} {A : Set X}
    (y d : X) (hy : y ∉ A) (hne : d ≠ y)
    (hcoords : ∀ z : X, (digitalGridGraph 3 3).Adj y.1 z.1 →
      |d.1 0 - z.1 0| ≤ 1 ∧ |d.1 1 - z.1 1| ≤ 1 ∧ |d.1 2 - z.1 2| ≤ 1) :
    ¬ ((digitalGridGraph 3 3).induce X).IsFreezingSet A := by
  classical
  intro hfreeze; let f : X → X := fun x ↦ if x = y then d else x
  have hcont : ∀ z : X, (digitalGridGraph 3 3).Adj y.1 z.1 →
      d = z ∨ ((digitalGridGraph 3 3).induce X).Adj d z := fun z hz ↦
    (eq_or_adj_digitalGridGraph_three_iff.mpr (hcoords z hz)).imp Subtype.ext id
  have hf_cont : ((digitalGridGraph 3 3).induce X).DigitalContinuous
      ((digitalGridGraph 3 3).induce X) f := by
    intro u v huv
    by_cases huy : u = y
    · subst huy; simp only [f, ↓reduceIte, huv.ne.symm]; exact hcont v huv
    · by_cases hvy : v = y
      · subst hvy; simp only [f, huy, ↓reduceIte]
        exact (hcont u huv.symm).imp Eq.symm SimpleGraph.Adj.symm
      · simp only [f, huy, ↓reduceIte, hvy]; exact Or.inr huv
  have hfix : ∀ x ∈ A, f x = x := fun x hx ↦ by
    have hxy : x ≠ y := fun h ↦ hy (h ▸ hx); simp [f, hxy]
  exact hne (by simpa [f] using congrFun (hfreeze f hf_cont hfix) y)

/-- Segment-pulling lemma along coordinate `i`: a continuous self-map fixing the endpoints of an
axis-aligned digital segment `[lo, hi]` in coordinate `i` fixes coordinate `i` along `[lo, hi]`. -/
lemma pull_segment_coord_eq {X : Set (Fin 3 → ℤ)} {f : X → X}
    (hf : ((digitalGridGraph 3 3).induce X).DigitalContinuous
      ((digitalGridGraph 3 3).induce X) f)
    (i : Fin 3) {lo hi : ℤ} (hlo_hi : lo ≤ hi) (g : ℤ → X)
    (hgi : ∀ k, lo ≤ k → k ≤ hi → (g k).1 i = k)
    (hgadj : ∀ k, lo ≤ k → k < hi → (digitalGridGraph 3 3).Adj (g k).1 (g (k + 1)).1)
    (hfix_lo : (f (g lo)).1 i = lo) (hfix_hi : (f (g hi)).1 i = hi)
    {k : ℤ} (hklo : lo ≤ k) (hkhi : k ≤ hi) : (f (g k)).1 i = k := by
  have hle : ∀ d : ℕ, ∀ m : ℤ, lo ≤ m → m ≤ hi → (m - lo).toNat = d → (f (g m)).1 i ≤ m := by
    intro d; induction d with
    | zero =>
      intro m hmlo _ hd
      have hmeq : m = lo := by omega
      subst hmeq; exact hfix_lo.le
    | succ d ih =>
      intro m hmlo hmhi hd; have ih_prev := ih (m - 1) (by omega) (by omega) (by omega)
      by_contra! hgt
      have hadj : (digitalGridGraph 3 3).Adj (g m).1 (g (m - 1)).1 := by
        simpa [sub_add_cancel] using (hgadj (m - 1) (by omega) (by omega)).symm
      have hpull := digitalGridGraph_induce_pulling_gt hf hadj i
        (by rw [hgi m hmlo hmhi, hgi (m - 1) (by omega) (by omega)]; omega)
        (by rw [hgi m hmlo hmhi]; exact hgt)
      rw [hgi (m - 1) (by omega) (by omega)] at hpull; omega
  have hge : ∀ d : ℕ, ∀ m : ℤ, lo ≤ m → m ≤ hi → (hi - m).toNat = d → m ≤ (f (g m)).1 i := by
    intro d; induction d with
    | zero =>
      intro m _ hmhi hd
      have hmeq : m = hi := by omega
      subst hmeq; exact hfix_hi.ge
    | succ d ih =>
      intro m hmlo hmhi hd; have ih_next := ih (m + 1) (by omega) (by omega) (by omega)
      by_contra! hlt
      have hpull := digitalGridGraph_induce_pulling_lt hf (hgadj m hmlo (by omega)) i
        (by rw [hgi m hmlo hmhi, hgi (m + 1) (by omega) (by omega)]; omega)
        (by rw [hgi m hmlo hmhi]; exact hlt)
      rw [hgi (m + 1) (by omega) (by omega)] at hpull; omega
  exact le_antisymm (hle (k - lo).toNat k hklo hkhi rfl) (hge (hi - k).toNat k hklo hkhi rfl)

end SharedHelpers

/-! ### 3. Section 4: Freezing Sets for Digital Pyramids and Solid Pyramids -/

section DigitalPyramidSection

/-- Distinct horizontal slices of `P_n` have no `c_1`-edges between them. -/
theorem not_adj_digitalPyramid_one_of_ne_z {n : ℕ} {p q : digitalPyramid n}
    (hz : p.1 2 ≠ q.1 2) :
    ¬ ((digitalGridGraph 3 1).induce (digitalPyramid n)).Adj p q := by
  intro hadj; change (digitalGridGraph 3 1).Adj p.1 q.1 at hadj
  rw [digitalGridGraph_one, intLatticeGraph_adj_iff_exists_unique_coord] at hadj
  obtain ⟨k, hrest, _⟩ := hadj
  have hk2 : k = 2 := by by_contra hne; exact hz (hrest 2 (fun h ↦ hne h.symm))
  subst hk2
  have h0 := hrest 0 (by decide); have h1 := hrest 1 (by decide)
  have hp := (mem_digitalPyramid_iff_coords.mp p.2).2.2
  have hq := (mem_digitalPyramid_iff_coords.mp q.2).2.2
  rw [h0, h1] at hp; omega

private lemma reachable_of_c1_seg {n i : ℕ} {lo hi : ℤ} (g : ℤ → Fin 3 → ℤ)
    (hgmem : ∀ k, lo ≤ k → k ≤ hi → g k ∈ pyramidSlice n i)
    (hgadj : ∀ k, lo ≤ k → k < hi → (digitalGridGraph 3 1).Adj (g k) (g (k + 1)))
    {k : ℤ} (hklo : lo ≤ k) (hkhi : k ≤ hi) :
    ((digitalGridGraph 3 1).induce (pyramidSlice n i)).Reachable
      ⟨g k, hgmem k hklo hkhi⟩ ⟨g hi, hgmem hi (hklo.trans hkhi) le_rfl⟩ := by
  suffices h : ∀ d : ℕ, ∀ (m : ℤ) (hmlo : lo ≤ m) (hmhi : m ≤ hi), (hi - m).toNat = d →
      ((digitalGridGraph 3 1).induce (pyramidSlice n i)).Reachable
        ⟨g m, hgmem m hmlo hmhi⟩ ⟨g hi, hgmem hi (hklo.trans hkhi) le_rfl⟩ from
    h (hi - k).toNat k hklo hkhi rfl
  intro d; induction d with
  | zero => intro m _ _ hd; rcases (by omega : m = hi) with rfl; exact Reachable.refl _
  | succ d ih =>
    intro m hmlo hmhi hd
    have hadj : ((digitalGridGraph 3 1).induce (pyramidSlice n i)).Adj
        ⟨g m, hgmem m hmlo hmhi⟩ ⟨g (m + 1), hgmem (m + 1) (by omega) (by omega)⟩ :=
      hgadj m hmlo (by omega)
    exact hadj.reachable.trans (ih (m + 1) (by omega) (by omega) (by omega))

private lemma reachable_pyramidSlice_coord {n i : ℕ} (b : Bool) (u v : ℤ)
    (hu : u = -(i : ℤ) ∨ u = (i : ℤ)) (hv0 : -(i : ℤ) ≤ v) (hv1 : v ≤ (i : ℤ)) :
    ((digitalGridGraph 3 1).induce (pyramidSlice n i)).Reachable
      ⟨gridPt (if b then u else v) (if b then v else u) ((n : ℤ) - (i : ℤ)), by
        cases b <;> simp [mem_pyramidSlice, hu, hv0, hv1]⟩
      ⟨gridPt (if b then u else (i : ℤ)) (if b then (i : ℤ) else u) ((n : ℤ) - (i : ℤ)), by
        cases b <;> simp [mem_pyramidSlice, hu]⟩ := by
  simpa using reachable_of_c1_seg (n := n) (i := i) (lo := -(i : ℤ)) (hi := (i : ℤ))
    (fun k ↦ gridPt (if b then u else k) (if b then k else u) ((n : ℤ) - (i : ℤ)))
    (fun k hkl hkh ↦ by cases b <;> simp [mem_pyramidSlice, hu, hkl, hkh])
    (fun k _ _ ↦ by
      rw [digitalGridGraph_one, intLatticeGraph_adj_iff_exists_unique_coord]
      cases b
      · exact ⟨0, fun j hj ↦ by match j with | 0 => exact (hj rfl).elim | 1 => rfl | 2 => rfl,
          by simp⟩
      · exact ⟨1, fun j hj ↦ by match j with | 0 => rfl | 1 => exact (hj rfl).elim | 2 => rfl,
          by simp⟩)
    hv0 hv1

/-- Each horizontal square-border slice `(T_i, c_1)` is `c_1`-connected. -/
theorem connected_pyramidSlice_one (n i : ℕ) :
    ((digitalGridGraph 3 1).induce (pyramidSlice n i)).Connected := by
  let c : pyramidSlice n i :=
    ⟨gridPt (i : ℤ) (i : ℤ) ((n : ℤ) - (i : ℤ)), by simp [mem_pyramidSlice]⟩
  have hreach_c : ∀ p : pyramidSlice n i,
      ((digitalGridGraph 3 1).induce (pyramidSlice n i)).Reachable p c := by
    intro p; have hp := mem_pyramidSlice.mp p.2
    have hpeq : p = ⟨gridPt (p.1 0) (p.1 1) ((n : ℤ) - (i : ℤ)), by
        rw [← hp.2, ← eq_gridPt]; exact p.2⟩ :=
      Subtype.ext (by dsimp only; rw [eq_gridPt p.1, hp.2]; rfl)
    rw [hpeq]
    rcases hp.1 with ⟨hx, hy0, hy1⟩ | ⟨hy, hx0, hx1⟩
    · refine (reachable_pyramidSlice_coord (n := n) (i := i) true (p.1 0) (p.1 1)
        hx hy0 hy1).trans ?_
      rcases hx with hxneg | hxpos
      · simp only [hxneg, ↓reduceIte]
        exact reachable_pyramidSlice_coord (n := n) (i := i) false (i : ℤ) (-(i : ℤ))
          (Or.inr rfl) le_rfl (by omega)
      · simp only [hxpos, ↓reduceIte]; exact Reachable.refl _
    · refine (reachable_pyramidSlice_coord (n := n) (i := i) false (p.1 1) (p.1 0)
        hy hx0 hx1).trans ?_
      rcases hy with hyneg | hypos
      · simp only [hyneg, Bool.false_eq_true, ↓reduceIte]
        exact reachable_pyramidSlice_coord (n := n) (i := i) true (i : ℤ) (-(i : ℤ))
          (Or.inr rfl) le_rfl (by omega)
      · simp only [hypos, Bool.false_eq_true, ↓reduceIte]; exact Reachable.refl _
  exact { preconnected := fun p q ↦ (hreach_c p).trans (hreach_c q).symm, nonempty := ⟨c⟩ }

/-- For `i ≤ n`, the `c_1`-connected component of any point of `T_i` in `(P_n, c_1)` is `T_i`. -/
theorem connectedComponent_digitalPyramid_one_supp {n i : ℕ} (hi : i ≤ n)
    (x : digitalPyramid n) (hx : x.1 ∈ pyramidSlice n i) :
    (((digitalGridGraph 3 1).induce (digitalPyramid n)).connectedComponentMk x).supp =
      Subtype.val ⁻¹' pyramidSlice n i := by
  let G := (digitalGridGraph 3 1).induce (digitalPyramid n)
  have hwalk_z : ∀ {u v : digitalPyramid n}, G.Walk u v → u.1 2 = v.1 2 := by
    intro u v w; induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      exact (by_contra fun hne ↦
        not_adj_digitalPyramid_one_of_ne_z hne hadj : a.1 2 = b.1 2).trans ih
  ext y; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_preimage]; constructor
  · rintro ⟨w⟩
    have hyz := hwalk_z w; have hxm := mem_pyramidSlice_iff_max.mp hx
    exact mem_pyramidSlice_iff_max.mpr
      ⟨(mem_digitalPyramid_iff_coords.mp y.2).2.2.trans (by omega), by omega⟩
  · intro hy
    let ι : (digitalGridGraph 3 1).induce (pyramidSlice n i) →g G :=
      ⟨fun p ↦ ⟨p.1, pyramidSlice_subset_digitalPyramid hi p.2⟩, id⟩
    obtain ⟨w⟩ := (connected_pyramidSlice_one n i).preconnected ⟨y.1, hy⟩ ⟨x.1, hx⟩
    exact ⟨w.map ι⟩

/-- For `1 ≤ n`, `(P_n, c_1)` is not connected because `U = (0, 0, n)` has no `c_1`-neighbors in
`P_n`. -/
theorem not_connected_digitalPyramid_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((digitalGridGraph 3 1).induce (digitalPyramid n)).Connected := by
  intro hconn
  let u : digitalPyramid n := ⟨pyramidApex n, pyramidApex_mem_digitalPyramid n⟩
  let v : digitalPyramid n := ⟨gridPt n 0 0, by
    rw [mem_digitalPyramid_iff_coords]; simp only [gridPt_zero, gridPt_one, gridPt_two]
    exact ⟨le_rfl, Int.natCast_nonneg n, (max_abs_eq_iff (Int.natCast_nonneg n)).mpr
      (Or.inl ⟨Or.inr rfl, by omega⟩)⟩⟩
  have huv : u ≠ v := fun h ↦ by
    have h2 := congrArg (fun p : digitalPyramid n ↦ p.1 2) h
    simp only [u, v, pyramidApex_two, gridPt_two] at h2; omega
  obtain ⟨w⟩ := hconn.preconnected u v
  obtain ⟨z, hadj, _⟩ := Walk.exists_eq_cons_of_ne huv w
  refine not_adj_digitalPyramid_one_of_ne_z (fun hz ↦ hadj.ne ?_) hadj
  have hzm := (mem_digitalPyramid_iff_coords.mp z.2).2.2
  simp only [u, pyramidApex_two] at hz
  have h0 : |z.1 0| ≤ 0 := (le_max_left _ _).trans_eq (hzm.trans (by omega))
  have h1 : |z.1 1| ≤ 0 := (le_max_right _ _).trans_eq (hzm.trans (by omega))
  rw [abs_le] at h0 h1
  apply Subtype.ext; dsimp only [u]; rw [eq_gridPt z.1, pyramidApex_def]; congr 1 <;> omega

/-- The surface digital pyramid `(P_n, c_3)` is connected for every `n : ℕ`. -/
theorem connected_digitalPyramid (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalPyramid n)).Connected :=
  { preconnected := fun x y ↦
      (reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (edist_digitalPyramid_le_sub n x))).trans
        (reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
          (edist_digitalPyramid_le_sub n y))).symm
    nonempty := ⟨⟨pyramidApex n, pyramidApex_mem_digitalPyramid n⟩⟩ }

/-- The solid digital pyramid `(Q_n, c_3)` is connected for every `n : ℕ`. -/
theorem connected_digitalSolidPyramid (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).Connected :=
  { preconnected := fun x y ↦
      (reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (edist_digitalSolidPyramid_le_sub n x))).trans
        (reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
          (edist_digitalSolidPyramid_le_sub n y))).symm
    nonempty := ⟨⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramid n⟩⟩ }

/-- For `1 ≤ n`, every freezing set for `(P_n, c_3)` contains the base slice `T_n`. -/
theorem pyramidSlice_subset_of_isFreezingSet_digitalPyramid {n : ℕ} (hn : 1 ≤ n)
    {A : Set (digitalPyramid n)}
    (hA : ((digitalGridGraph 3 3).induce (digitalPyramid n)).IsFreezingSet A) :
    Subtype.val ⁻¹' pyramidSlice n n ⊆ A := by
  intro y hy; by_contra hy_nmem
  have hy_slice : y.1 ∈ pyramidSlice n n := hy
  rw [mem_pyramidSlice_iff_max, max_abs_eq_iff (Int.natCast_nonneg n)] at hy_slice
  have h0_bound : |y.1 0| ≤ (n : ℤ) := by
    rw [abs_le]; rcases hy_slice.1 with ⟨h | h, _⟩ | ⟨_, h⟩ <;> omega
  have h1_bound : |y.1 1| ≤ (n : ℤ) := by
    rw [abs_le]; rcases hy_slice.1 with ⟨_, h⟩ | ⟨h | h, _⟩ <;> omega
  let dPt : Fin 3 → ℤ := gridPt (shrinkCoord n (y.1 0)) (shrinkCoord n (y.1 1)) 1
  have h0le := abs_shrinkCoord_le hn h0_bound; have h1le := abs_shrinkCoord_le hn h1_bound
  have hd_mem : dPt ∈ digitalPyramid n := by
    rw [mem_digitalPyramid_iff_coords]; simp only [dPt, gridPt_zero, gridPt_one, gridPt_two]
    refine ⟨by omega, by omega, (max_abs_eq_iff (by omega)).mpr ?_⟩
    rw [abs_le] at h0le h1le
    rcases hy_slice.1 with ⟨hy0 | hy0, _⟩ | ⟨hy1 | hy1, _⟩
    · have ha : |y.1 0| = (n : ℤ) := by rw [hy0, abs_neg, abs_of_nonneg (by omega)]
      have heq := abs_shrinkCoord_eq_of_eq hn ha; rw [abs_eq (by omega)] at heq
      exact Or.inl ⟨by tauto, h1le⟩
    · have ha : |y.1 0| = (n : ℤ) := by rw [hy0, abs_of_nonneg (by omega)]
      have heq := abs_shrinkCoord_eq_of_eq hn ha; rw [abs_eq (by omega)] at heq
      exact Or.inl ⟨by tauto, h1le⟩
    · have hb : |y.1 1| = (n : ℤ) := by rw [hy1, abs_neg, abs_of_nonneg (by omega)]
      have heq := abs_shrinkCoord_eq_of_eq hn hb; rw [abs_eq (by omega)] at heq
      exact Or.inr ⟨by tauto, h0le⟩
    · have hb : |y.1 1| = (n : ℤ) := by rw [hy1, abs_of_nonneg (by omega)]
      have heq := abs_shrinkCoord_eq_of_eq hn hb; rw [abs_eq (by omega)] at heq
      exact Or.inr ⟨by tauto, h0le⟩
  have hne : (⟨dPt, hd_mem⟩ : digitalPyramid n) ≠ y := fun heq ↦ by
    have h2 := congrArg (fun p : digitalPyramid n ↦ p.1 2) heq
    simp only [dPt, gridPt_two] at h2; omega
  refine not_isFreezingSet_of_displace_coords y ⟨dPt, hd_mem⟩ hy_nmem hne (fun z hz ↦ ?_) hA
  have hz_mem := z.2; rw [mem_digitalPyramid_iff_coords] at hz_mem
  have hz0 : |z.1 0| ≤ (n : ℤ) := (le_max_left _ _ |>.trans_eq hz_mem.2.2).trans (by omega)
  have hz1 : |z.1 1| ≤ (n : ℤ) := (le_max_right _ _ |>.trans_eq hz_mem.2.2).trans (by omega)
  have hadj := digitalGridGraph_three_three_adj_iff.mp hz
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [show dPt 0 = shrinkCoord n (y.1 0) from rfl, abs_sub_comm]
    exact abs_sub_shrinkCoord_le_one hz0 (by rw [abs_sub_comm]; exact hadj.2.1)
  · dsimp only; rw [show dPt 1 = shrinkCoord n (y.1 1) from rfl, abs_sub_comm]
    exact abs_sub_shrinkCoord_le_one hz1 (by rw [abs_sub_comm]; exact hadj.2.2.1)
  · simp only [dPt, gridPt_two]; rw [abs_le]; have h2 := abs_le.mp hadj.2.2.2; omega

/-- Helper membership lemma for the top-down projection into `boxSet 2 (fun _ ↦ 2 * n)`. -/
lemma digitalPyramid_mem_box {n : ℕ} {p : Fin 3 → ℤ} (hp : p ∈ digitalPyramid n) :
    ![p 0 + n, p 1 + n] ∈ boxSet 2 (fun _ ↦ 2 * n) := by
  rw [mem_digitalPyramid_iff_coords] at hp
  have hmax_le : max |p 0| |p 1| ≤ (n : ℤ) := by linarith [hp.1, hp.2.2]
  have h0 := abs_le.mp ((le_max_left |p 0| |p 1|).trans hmax_le)
  have h1 := abs_le.mp ((le_max_right |p 0| |p 1|).trans hmax_le)
  intro i; match i with | 0 => simp; omega | 1 => simp; omega

/-- Top-down coordinate projection isomorphism from `(P_n, c_3)` onto the `2`-dimensional discrete
square `([0, 2n]², c_2)`. -/
@[expose] def digitalPyramidIsoBox (n : ℕ) :
    (digitalGridGraph 3 3).induce (digitalPyramid n) ≃g
      (digitalGridGraph 2 2).induce (boxSet 2 (fun _ ↦ 2 * n)) where
  toFun p := ⟨![p.1 0 + n, p.1 1 + n], digitalPyramid_mem_box p.2⟩
  invFun q :=
    ⟨gridPt (q.1 0 - n) (q.1 1 - n) ((n : ℤ) - max |q.1 0 - n| |q.1 1 - n|), by
      have hq0 := q.2 0; have hq1 := q.2 1; push_cast at hq0 hq1
      have hmax_le : max |q.1 0 - n| |q.1 1 - n| ≤ (n : ℤ) :=
        max_le (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩)
      have hmax_nonneg : 0 ≤ max |q.1 0 - n| |q.1 1 - n| := le_max_of_le_left (abs_nonneg _)
      rw [mem_digitalPyramid_iff_coords]; simp only [gridPt_zero, gridPt_one, gridPt_two]
      exact ⟨by omega, by omega, by omega⟩⟩
  left_inv p := by
    apply Subtype.ext; have hp := p.2; rw [mem_digitalPyramid_iff_coords] at hp
    rw [eq_gridPt p.1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1
    · omega
    · omega
    · simp [hp.2.2]
  right_inv q := by
    apply Subtype.ext; funext i; match i with | 0 => simp | 1 => simp
  map_rel_iff' {p₁ p₂} := by
    change (digitalGridGraph 2 2).Adj ![p₁.1 0 + n, p₁.1 1 + n] ![p₂.1 0 + n, p₂.1 1 + n] ↔
      (digitalGridGraph 3 3).Adj p₁.1 p₂.1
    rw [digitalGridGraph_two_two_adj_iff, digitalGridGraph_three_three_adj_iff]
    have hp₁ := p₁.2; have hp₂ := p₂.2; rw [mem_digitalPyramid_iff_coords] at hp₁ hp₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; constructor
    · rintro ⟨hne, h0, h1⟩
      have hne' : p₁.1 ≠ p₂.1 := fun heq ↦ hne (by
        funext i; match i with | 0 => simp [heq] | 1 => simp [heq])
      have h0' : |p₁.1 0 - p₂.1 0| ≤ 1 := by simpa using h0
      have h1' : |p₁.1 1 - p₂.1 1| ≤ 1 := by simpa using h1
      have hstep : ∀ a b : ℤ, |a - b| ≤ 1 → |a| ≤ |b| + 1 := fun a b hab ↦ by
        linarith [abs_sub_abs_le_abs_sub a b]
      have hmax1 : max |p₁.1 0| |p₁.1 1| ≤ max |p₂.1 0| |p₂.1 1| + 1 :=
        max_le ((hstep _ _ h0').trans (by linarith [le_max_left |p₂.1 0| |p₂.1 1|]))
          ((hstep _ _ h1').trans (by linarith [le_max_right |p₂.1 0| |p₂.1 1|]))
      have hmax2 : max |p₂.1 0| |p₂.1 1| ≤ max |p₁.1 0| |p₁.1 1| + 1 :=
        max_le ((hstep _ _ (by rwa [abs_sub_comm])).trans
            (by linarith [le_max_left |p₁.1 0| |p₁.1 1|]))
          ((hstep _ _ (by rwa [abs_sub_comm])).trans
            (by linarith [le_max_right |p₁.1 0| |p₁.1 1|]))
      exact ⟨hne', h0', h1', abs_le.mpr ⟨by linarith [hp₁.2.2, hp₂.2.2, hmax1],
        by linarith [hp₁.2.2, hp₂.2.2, hmax2]⟩⟩
    · rintro ⟨hne, h0, h1, _⟩
      have hne' : (![p₁.1 0 + (n : ℤ), p₁.1 1 + n] : Fin 2 → ℤ) ≠
          ![p₂.1 0 + n, p₂.1 1 + n] := by
        intro heq; apply hne
        have heq0 := congrFun heq 0; have heq1 := congrFun heq 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq0 heq1
        have hp0 : p₁.1 0 = p₂.1 0 := by omega
        have hp1 : p₁.1 1 = p₂.1 1 := by omega
        have hmax_eq : max |p₁.1 0| |p₁.1 1| = max |p₂.1 0| |p₂.1 1| := by rw [hp0, hp1]
        have hp2 : p₁.1 2 = p₂.1 2 := by linarith [hp₁.2.2, hp₂.2.2, hmax_eq]
        rw [eq_gridPt p₁.1, eq_gridPt p₂.1, hp0, hp1, hp2]
      exact ⟨hne', by simpa using h0, by simpa using h1⟩

lemma digitalPyramidIsoBox_def (n : ℕ) :
    (digitalPyramidIsoBox n : digitalPyramid n → boxSet 2 (fun _ ↦ 2 * n)) =
      fun p ↦ ⟨![p.1 0 + n, p.1 1 + n], digitalPyramid_mem_box p.2⟩ := rfl

@[simp, grind =] lemma digitalPyramidIsoBox_apply (n : ℕ) (p : digitalPyramid n) :
    (digitalPyramidIsoBox n p).1 = ![p.1 0 + n, p.1 1 + n] := rfl

@[simp, grind =] lemma digitalPyramidIsoBox_symm_apply (n : ℕ) (q : boxSet 2 (fun _ ↦ 2 * n)) :
    ((digitalPyramidIsoBox n).symm q).1 =
      gridPt (q.1 0 - n) (q.1 1 - n) ((n : ℤ) - max |q.1 0 - n| |q.1 1 - n|) := rfl

private lemma image_pyramidSlice_digitalPyramidIsoBox (n : ℕ) :
    (digitalPyramidIsoBox n) '' (Subtype.val ⁻¹' pyramidSlice n n) =
      Subtype.val ⁻¹' latticeBoundary 2 (boxSet 2 (fun _ ↦ 2 * n)) := by
  ext q; simp only [Set.mem_image, Set.mem_preimage, mem_latticeBoundary]; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_pyramidSlice_iff_max, max_abs_eq_iff (Int.natCast_nonneg n)] at hp
    refine ⟨(digitalPyramidIsoBox n p).2, ?_⟩; simp only [digitalPyramidIsoBox_apply]
    have hcases : p.1 0 = -n ∨ p.1 0 = n ∨ p.1 1 = -n ∨ p.1 1 = n := by
      rcases hp.1 with ⟨h | h, _⟩ | ⟨h | h, _⟩ <;> tauto
    rcases hcases with h | h | h | h
    · refine ⟨![-1, p.1 1 + n], fun hm ↦ by have h0 := (hm 0).1; simp at h0,
        intLatticeGraph_adj_iff_exists_unique_coord.mpr
          ⟨0, fun j hj ↦ by match j with | 0 => exact (hj rfl).elim | 1 => rfl, by simp [h]⟩⟩
    · refine ⟨![2 * (n : ℤ) + 1, p.1 1 + n], fun hm ↦ by
        have h0 := (hm 0).2; simp only [Matrix.cons_val_zero] at h0; push_cast at h0; omega,
        intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨0, fun j hj ↦ by
          match j with | 0 => exact (hj rfl).elim | 1 => rfl, by
          simp only [Matrix.cons_val_zero]; rw [abs_eq zero_le_one]; omega⟩⟩
    · refine ⟨![p.1 0 + n, -1], fun hm ↦ by have h1 := (hm 1).1; simp at h1,
        intLatticeGraph_adj_iff_exists_unique_coord.mpr
          ⟨1, fun j hj ↦ by match j with | 0 => rfl | 1 => exact (hj rfl).elim, by simp [h]⟩⟩
    · refine ⟨![p.1 0 + n, 2 * (n : ℤ) + 1], fun hm ↦ by
        have h1 := (hm 1).2; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        push_cast at h1; omega,
        intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨1, fun j hj ↦ by
          match j with | 0 => rfl | 1 => exact (hj rfl).elim, by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [abs_eq zero_le_one]; omega⟩⟩
  · rintro ⟨hqbox, y, hy_nmem, hadj⟩
    refine ⟨(digitalPyramidIsoBox n).symm q, ?_, (digitalPyramidIsoBox n).apply_symm_apply q⟩
    rw [mem_pyramidSlice_iff_max, digitalPyramidIsoBox_symm_apply]
    simp only [gridPt_zero, gridPt_one, gridPt_two]
    obtain ⟨i, hrest, hi⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    rw [abs_eq zero_le_one] at hi
    have hq0 := hqbox 0; have hq1 := hqbox 1; push_cast at hq0 hq1
    have hy_fail : ¬ (∀ j : Fin 2, 0 ≤ y j ∧ y j ≤ (2 * n : ℕ)) := by
      simpa [mem_boxSet] using hy_nmem
    push Not at hy_fail; obtain ⟨k, hk⟩ := hy_fail
    have hki : k = i := by
      by_contra hne
      have hyk := (hrest k hne).symm; have hqk := hqbox k; push_cast at hqk; omega
    subst hki; push_cast at hk
    have hmax_eq : max |q.1 0 - (n : ℤ)| |q.1 1 - (n : ℤ)| = (n : ℤ) := by
      rw [max_abs_eq_iff (Int.natCast_nonneg n)]
      match k with | 0 => exact Or.inl ⟨by omega, by omega⟩ | 1 => exact Or.inr ⟨by omega, by omega⟩
    exact ⟨hmax_eq, by omega⟩

/-- The base slice `T_n` is a freezing set for `(P_n, c_3)` for every `n : ℕ`. -/
theorem isFreezingSet_digitalPyramid (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalPyramid n)).IsFreezingSet
      (Subtype.val ⁻¹' pyramidSlice n n) := by
  have hbd := isFreezingSet_latticeBoundary (n := 2) (X := boxSet 2 (fun _ ↦ 2 * n)) (by
    refine (intLInfBall (0 : Fin 2 → ℤ) (2 * n)).finite_toSet.subset fun x hx ↦ ?_
    rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff]
    intro i; have hi := mem_boxSet.mp hx i; rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]; omega)
    2 (by omega)
  rwa [← image_pyramidSlice_digitalPyramidIsoBox n,
    (digitalPyramidIsoBox n).isFreezingSet_image_iff] at hbd

/-- For `1 ≤ n`, the base slice `T_n` is a minimal freezing set for `(P_n, c_3)`. -/
theorem isMinimalFreezingSet_digitalPyramid {n : ℕ} (hn : 1 ≤ n) :
    ((digitalGridGraph 3 3).induce (digitalPyramid n)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' pyramidSlice n n) := by
  have hm : ∀ i : Fin 2, 1 < (fun _ : Fin 2 ↦ 2 * n) i := fun _ ↦ by dsimp; omega
  have hmin := isMinimalFreezingSet_latticeBoundary_boxSet hm
  rwa [← image_pyramidSlice_digitalPyramidIsoBox n,
    (digitalPyramidIsoBox n).isMinimalFreezingSet_image_iff] at hmin

/-- For `1 ≤ n`, `T_n` is the unique minimal freezing set for `(P_n, c_3)`. -/
theorem eq_of_isMinimalFreezingSet_digitalPyramid {n : ℕ} (hn : 1 ≤ n)
    {A : Set (digitalPyramid n)}
    (hA : ((digitalGridGraph 3 3).induce (digitalPyramid n)).IsMinimalFreezingSet A) :
    A = Subtype.val ⁻¹' pyramidSlice n n := by
  have hsub := pyramidSlice_subset_of_isFreezingSet_digitalPyramid hn hA.1
  by_contra hne
  exact hA.2 (Subtype.val ⁻¹' pyramidSlice n n)
    (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne h.symm⟩) (isFreezingSet_digitalPyramid n)

/-- For `1 ≤ n`, every freezing set for `(Q_n, c_3)` contains `{U} ∪ W_n`. -/
theorem insert_apex_solidPyramidSlice_subset_of_isFreezingSet_digitalSolidPyramid
    {n : ℕ} (hn : 1 ≤ n) {A : Set (digitalSolidPyramid n)}
    (hA : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).IsFreezingSet A) :
    Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n) ⊆ A := by
  intro y hy; by_contra hy_nmem
  rcases hy with hy_apex | hy_slice
  · have hy_eq : y.1 = pyramidApex n := hy_apex
    let dPt : Fin 3 → ℤ := gridPt 0 0 ((n : ℤ) - 1)
    have hd_mem : dPt ∈ digitalSolidPyramid n := by
      rw [mem_digitalSolidPyramid_iff_coords]
      simp only [dPt, gridPt_zero, gridPt_one, gridPt_two, abs_zero]; omega
    have hne : (⟨dPt, hd_mem⟩ : digitalSolidPyramid n) ≠ y := fun heq ↦ by
      have h2 := congrArg (fun p : digitalSolidPyramid n ↦ p.1 2) heq
      simp only [dPt, gridPt_two, hy_eq, pyramidApex_two] at h2; omega
    refine not_isFreezingSet_of_displace_coords y ⟨dPt, hd_mem⟩ hy_nmem hne (fun z hz ↦ ?_) hA
    have hz_mem := z.2; rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le] at hz_mem
    have hadj := digitalGridGraph_three_three_adj_iff.mp hz; rw [hy_eq] at hadj
    have h0 := abs_le.mp hadj.2.1; have h1 := abs_le.mp hadj.2.2.1; have h2 := abs_le.mp hadj.2.2.2
    simp only [dPt, gridPt_zero, gridPt_one, gridPt_two, pyramidApex_zero, pyramidApex_one,
      pyramidApex_two, zero_sub, abs_le] at h0 h1 h2 ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hy_w : y.1 ∈ solidPyramidSlice n n := hy_slice
    rw [mem_solidPyramidSlice_iff_abs] at hy_w
    let dPt : Fin 3 → ℤ := gridPt (shrinkCoord n (y.1 0)) (shrinkCoord n (y.1 1)) 1
    have hd_mem : dPt ∈ digitalSolidPyramid n := by
      rw [mem_digitalSolidPyramid_iff_coords]; simp only [dPt, gridPt_zero, gridPt_one, gridPt_two]
      exact ⟨by omega, by omega, abs_shrinkCoord_le hn hy_w.1, abs_shrinkCoord_le hn hy_w.2.1⟩
    have hne : (⟨dPt, hd_mem⟩ : digitalSolidPyramid n) ≠ y := fun heq ↦ by
      have h2 := congrArg (fun p : digitalSolidPyramid n ↦ p.1 2) heq
      simp only [dPt, gridPt_two] at h2; omega
    refine not_isFreezingSet_of_displace_coords y ⟨dPt, hd_mem⟩ hy_nmem hne (fun z hz ↦ ?_) hA
    have hz_mem := z.2; rw [mem_digitalSolidPyramid_iff_coords] at hz_mem
    have hadj := digitalGridGraph_three_three_adj_iff.mp hz
    have hz0 : |z.1 0| ≤ (n : ℤ) := hz_mem.2.2.1.trans (by omega)
    have hz1 : |z.1 1| ≤ (n : ℤ) := hz_mem.2.2.2.trans (by omega)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [show dPt 0 = shrinkCoord n (y.1 0) from rfl, abs_sub_comm]
      exact abs_sub_shrinkCoord_le_one hz0 (by rw [abs_sub_comm]; exact hadj.2.1)
    · dsimp only; rw [show dPt 1 = shrinkCoord n (y.1 1) from rfl, abs_sub_comm]
      exact abs_sub_shrinkCoord_le_one hz1 (by rw [abs_sub_comm]; exact hadj.2.2.1)
    · simp only [dPt, gridPt_two]; rw [abs_le]; have h2 := abs_le.mp hadj.2.2.2; omega

private lemma slanted_edge_fix_of_digitalSolidPyramid {n : ℕ}
    {f : digitalSolidPyramid n → digitalSolidPyramid n}
    (hf : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)) f)
    (hfix : ∀ x ∈ Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n), f x = x)
    (s₀ s₁ : ℤ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    {x : digitalSolidPyramid n} (hx0 : x.1 0 = s₀ * ((n : ℤ) - x.1 2))
    (hx1 : x.1 1 = s₁ * ((n : ℤ) - x.1 2)) : f x = x := by
  let G := (digitalGridGraph 3 3).induce (digitalSolidPyramid n)
  let mkV : ℕ → digitalSolidPyramid n := fun k ↦
    ⟨gridPt (s₀ * ((n : ℤ) - min (k : ℤ) n)) (s₁ * ((n : ℤ) - min (k : ℤ) n)) (min (k : ℤ) n), by
      rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le]
      simp only [gridPt_zero, gridPt_one, gridPt_two]
      rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;>
        exact ⟨le_min (Int.natCast_nonneg k) (Int.natCast_nonneg n), min_le_right _ _,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  have hwalk : ∀ d : ℕ, ∀ m ≤ n, n - m = d → ∃ p : G.Walk (mkV m) (mkV n),
      p.length = d ∧ ∀ k ≤ d, p.getVert k = mkV (m + k) := by
    intro d; induction d with
    | zero =>
      intro m hm hd
      have hmeq : m = n := by omega
      subst hmeq
      refine ⟨Walk.nil, rfl, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ d ih =>
      intro m hm hd; obtain ⟨q, hqlen, hqvert⟩ := ih (m + 1) (by omega) (by omega)
      have hadj : G.Adj (mkV m) (mkV (m + 1)) := by
        change (digitalGridGraph 3 3).Adj (mkV m).1 (mkV (m + 1)).1
        rw [digitalGridGraph_three_three_adj_iff]
        have hm0 : min (m : ℤ) n = m := min_eq_left (Int.ofNat_le.mpr hm)
        have hm1 : min ((m + 1 : ℕ) : ℤ) n = m + 1 := min_eq_left (Int.ofNat_le.mpr (by omega))
        refine ⟨fun h ↦ by have h2 := congrFun h 2; simp [mkV, hm0] at h2; omega, ?_, ?_, ?_⟩
        · rcases hs₀ with rfl | rfl <;> simp only [mkV, gridPt_zero, hm0, hm1, abs_le] <;> omega
        · rcases hs₁ with rfl | rfl <;> simp only [mkV, gridPt_one, hm0, hm1, abs_le] <;> omega
        · simp only [mkV, gridPt_two, hm0, hm1, abs_le]; omega
      refine ⟨Walk.cons hadj q, by simp [hqlen], fun k hk ↦ ?_⟩
      cases k with
      | zero => rfl
      | succ k =>
        rw [Walk.getVert_cons_succ, hqvert k (by omega), show m + 1 + k = m + (k + 1) by omega]
  obtain ⟨p, hplen, hpvert⟩ := hwalk n 0 (Nat.zero_le n) (Nat.sub_zero n)
  have hdist : G.dist (mkV 0) (mkV n) = n := by
    refine le_antisymm (le_trans (G.dist_le p) hplen.le) ?_
    obtain ⟨w, hw⟩ := p.reachable.exists_walk_length_eq_dist
    have h2 := abs_le.mp (abs_sub_le_walk_length_induce w 2)
    simp only [mkV, Nat.cast_zero, min_eq_left (Int.natCast_nonneg n), min_self, gridPt_two] at h2
    omega
  have huniq : ∀ q : G.Walk (mkV 0) (mkV n), q.length = G.dist (mkV 0) (mkV n) → q = p := by
    intro q hq; have hqlen : q.length = n := hq.trans hdist
    refine walk_eq_of_length_eq_of_getVert (hqlen.trans hplen.symm) fun k hkq ↦ ?_
    have hkn : k ≤ n := hqlen ▸ hkq; rw [hpvert k hkn, Nat.zero_add]
    have ht0 := abs_le.mp (abs_sub_le_walk_length_induce (q.take k) 0)
    have hd0 := abs_le.mp (abs_sub_le_walk_length_induce (q.drop k) 0)
    have ht1 := abs_le.mp (abs_sub_le_walk_length_induce (q.take k) 1)
    have hd1 := abs_le.mp (abs_sub_le_walk_length_induce (q.drop k) 1)
    have ht2 := abs_le.mp (abs_sub_le_walk_length_induce (q.take k) 2)
    have hd2 := abs_le.mp (abs_sub_le_walk_length_induce (q.drop k) 2)
    simp only [Walk.take_length, hqlen, min_eq_left hkn] at ht0 ht1 ht2
    simp only [Walk.drop_length, hqlen] at hd0 hd1 hd2
    have hk' : min (k : ℤ) n = k := min_eq_left (Int.ofNat_le.mpr hkn)
    have h0_eq : (q.getVert k).1 0 = (mkV k).1 0 := by
      rcases hs₀ with rfl | rfl <;>
        simp only [mkV, gridPt_zero, Nat.cast_zero, sub_zero,
          min_eq_left (Int.natCast_nonneg n), min_self, hk', one_mul, neg_one_mul] at ht0 hd0 ⊢ <;>
        omega
    have h1_eq : (q.getVert k).1 1 = (mkV k).1 1 := by
      rcases hs₁ with rfl | rfl <;>
        simp only [mkV, gridPt_one, Nat.cast_zero, sub_zero,
          min_eq_left (Int.natCast_nonneg n), min_self, hk', one_mul, neg_one_mul] at ht1 hd1 ⊢ <;>
        omega
    have h2_eq : (q.getVert k).1 2 = (mkV k).1 2 := by
      simp only [mkV, gridPt_two, Nat.cast_zero, min_eq_left (Int.natCast_nonneg n),
        min_self, hk'] at ht2 hd2 ⊢; omega
    apply Subtype.ext; rw [eq_gridPt (q.getVert k).1, eq_gridPt (mkV k).1, h0_eq, h1_eq, h2_eq]
  have hfix0 : f (mkV 0) = mkV 0 := hfix (mkV 0) (Or.inr (by
    rw [mem_solidPyramidSlice_iff_abs, abs_le, abs_le]
    rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> simp [mkV]))
  have hfixn : f (mkV n) = mkV n := hfix (mkV n) (Or.inl (by
    rw [eq_gridPt (mkV n).1, pyramidApex_def]; simp [mkV]))
  have hx_mem := x.2; rw [mem_digitalSolidPyramid_iff_coords] at hx_mem
  let k : ℕ := (x.1 2).toNat; have hkn : k ≤ n := by omega
  have hxk : x = mkV k := by
    apply Subtype.ext; rw [eq_gridPt x.1, eq_gridPt (mkV k).1]
    simp only [mkV, gridPt_zero, gridPt_one, gridPt_two, min_eq_left (Int.ofNat_le.mpr hkn)]
    have h2 : (k : ℤ) = x.1 2 := by omega
    rw [h2, hx0, hx1]
  rw [hxk]
  exact Walk.mem_support_fix_of_unique_shortest hf hfix0 hfixn (hplen.trans hdist.symm) huniq
    (by rw [← Nat.zero_add k, ← hpvert k hkn]; exact Walk.getVert_mem_support p k)

private lemma face_fix_of_digitalSolidPyramid {n : ℕ}
    {f : digitalSolidPyramid n → digitalSolidPyramid n}
    (hf : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)) f)
    (hfix : ∀ x ∈ Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n), f x = x)
    (hcoord2 : ∀ y : digitalSolidPyramid n, y.1 ∈ digitalPyramid n → (f y).1 2 = y.1 2)
    (i j : Fin 3) (hij : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ x : digitalSolidPyramid n, x.1 i = s * ((n : ℤ) - x.1 2) → f x = x := by
  have hi2 : i ≠ 2 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hj2 : j ≠ 2 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmemP : ∀ y : digitalSolidPyramid n, y.1 i = s * ((n : ℤ) - y.1 2) →
      y.1 ∈ digitalPyramid n := fun y hyi ↦ by
    have hym := y.2; rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le] at hym
    rw [mem_digitalPyramid_iff_coords]; refine ⟨hym.1, hym.2.1, (max_abs_eq_iff (by omega)).mpr ?_⟩
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl
    · exact Or.inl ⟨Or.inr (by omega), hym.2.2.2⟩
    · exact Or.inl ⟨Or.inl (by omega), hym.2.2.2⟩
    · exact Or.inr ⟨Or.inr (by omega), hym.2.2.1⟩
    · exact Or.inr ⟨Or.inl (by omega), hym.2.2.1⟩
  have hci : ∀ k : ℕ, ∀ y : digitalSolidPyramid n, y.1 2 = k →
      y.1 i = s * ((n : ℤ) - y.1 2) → (f y).1 i = y.1 i := by
    intro k; induction k with
    | zero =>
      intro y hy2 _
      have hy_w : y ∈ Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n) := by
        right; rw [mem_solidPyramidSlice_iff_abs]
        have hym := y.2; rw [mem_digitalSolidPyramid_iff_coords] at hym
        exact ⟨by omega, by omega, by omega⟩
      rw [hfix y hy_w]
    | succ k ih =>
      intro y hy2 hyi; have hym := y.2
      rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le] at hym
      have h2eq := hcoord2 y (hmemP y hyi)
      have hfy := (f y).2; rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le] at hfy
      let y' : Fin 3 → ℤ := fun a ↦
        if a = i then s * ((n : ℤ) - k) else if a = 2 then (k : ℤ) else y.1 j
      have hy'm : y' ∈ digitalSolidPyramid n := by
        rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le]
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;>
          simp only [y', ↓reduceIte, Fin.reduceEq] <;> omega
      have hadj : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).Adj y ⟨y', hy'm⟩ := by
        change (digitalGridGraph 3 3).Adj y.1 y'; rw [digitalGridGraph_three_three_adj_iff]
        refine ⟨fun h ↦ by
          have h2 := congrFun h 2; simp [y', hi2.symm] at h2; omega, ?_, ?_, ?_⟩
        · rw [abs_le]
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;>
            simp only [y', ↓reduceIte, Fin.reduceEq] <;> omega
        · rw [abs_le]
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;>
            simp only [y', ↓reduceIte, Fin.reduceEq] <;> omega
        · rw [abs_le]; simp [y', hi2.symm]; omega
      have hy'2 : (⟨y', hy'm⟩ : digitalSolidPyramid n).1 2 = k := by simp [y', hi2.symm]
      have hy'i0 : (⟨y', hy'm⟩ : digitalSolidPyramid n).1 i = s * ((n : ℤ) - k) := by simp [y']
      have ih_y' := ih ⟨y', hy'm⟩ hy'2 (by rw [hy'2]; exact hy'i0)
      have hcont : |(f y).1 i - (f ⟨y', hy'm⟩).1 i| ≤ 1 := by
        rcases hf hadj with heq | hadj'
        · simp [heq]
        · have h3 := (digitalGridGraph_three_three_adj_iff.mp hadj').2
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h3.1
          · exact h3.2.1
      rw [abs_le, ih_y', hy'i0] at hcont
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;> omega
  intro x hxi; have hxm := x.2; rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le] at hxm
  have hfx2 := hcoord2 x (hmemP x hxi); have hfxi := hci (x.1 2).toNat x (by omega) hxi
  let c := x.1 2; let r : ℤ := (n : ℤ) - c
  have hclamp : ∀ t : ℤ, -r ≤ max (-r) (min r t) ∧ max (-r) (min r t) ≤ r := fun t ↦ by
    rw [max_def, min_def]; split_ifs <;> omega
  let g : ℤ → digitalSolidPyramid n := fun t ↦
    ⟨fun a ↦ if a = j then max (-r) (min r t) else if a = i then s * r else c, by
      rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le]; have hcr := hclamp t
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;>
        simp only [↓reduceIte, Fin.reduceEq] <;> omega⟩
  have hgj : ∀ t : ℤ, -r ≤ t → t ≤ r → (g t).1 j = t := fun t htl htr ↦ by
    simp [g, max_eq_right htl, min_eq_right htr]
  have hgadj : ∀ t : ℤ, -r ≤ t → t < r → (digitalGridGraph 3 3).Adj (g t).1 (g (t + 1)).1 := by
    intro t htl htr; rw [digitalGridGraph_three_three_adj_iff]
    refine ⟨fun h ↦ by
      have hj := congrFun h j
      simp only [g, ↓reduceIte, max_eq_right htl, min_eq_right htr.le,
        max_eq_right (by omega : -r ≤ t + 1), min_eq_right (by omega : t + 1 ≤ r)] at hj
      omega, ?_, ?_, ?_⟩
    · rw [abs_le]; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [g]
      · simp [g, max_eq_right htl, min_eq_right htr.le,
          max_eq_right (by omega : -r ≤ t + 1), min_eq_right (by omega : t + 1 ≤ r)]
    · rw [abs_le]; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [g, max_eq_right htl, min_eq_right htr.le,
          max_eq_right (by omega : -r ≤ t + 1), min_eq_right (by omega : t + 1 ≤ r)]
      · simp [g]
    · rw [abs_le]; simp [g, hj2.symm, hi2.symm]
  have hfix_neg : f (g (-r)) = g (-r) := by
    have hmin_neg : max (-r) (min r (-r)) = -r := by rw [min_eq_right (by omega), max_self]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine slanted_edge_fix_of_digitalSolidPyramid hf hfix s (-1) hs (Or.inr rfl)
        (by simp [g, r]) (by dsimp only [g]; simp only [↓reduceIte, hmin_neg]; simp [r])
    · refine slanted_edge_fix_of_digitalSolidPyramid hf hfix (-1) s (Or.inr rfl) hs
        (by dsimp only [g]; simp only [↓reduceIte, hmin_neg]; simp [r]) (by simp [g, r])
  have hfix_pos : f (g r) = g r := by
    have hmin_pos : max (-r) (min r r) = r := by rw [min_self, max_eq_right (by omega)]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine slanted_edge_fix_of_digitalSolidPyramid hf hfix s 1 hs (Or.inl rfl)
        (by simp [g, r]) (by dsimp only [g]; simp only [↓reduceIte, hmin_pos]; simp [r])
    · refine slanted_edge_fix_of_digitalSolidPyramid hf hfix 1 s (Or.inl rfl) hs
        (by dsimp only [g]; simp only [↓reduceIte, hmin_pos]; simp [r]) (by simp [g, r])
  have hxjb : -r ≤ x.1 j ∧ x.1 j ≤ r := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hfxj := pull_segment_coord_eq hf j (by omega : -r ≤ r) g hgj hgadj
    (by simpa [hgj (-r) le_rfl (by omega)] using
      congrArg (fun p : digitalSolidPyramid n ↦ p.1 j) hfix_neg)
    (by simpa [hgj r (by omega) le_rfl] using
      congrArg (fun p : digitalSolidPyramid n ↦ p.1 j) hfix_pos)
    (k := x.1 j) hxjb.1 hxjb.2
  have hgx : g (x.1 j) = x := by
    apply Subtype.ext; funext a
    have hxj_eq : max (-r) (min r (x.1 j)) = x.1 j := by
      rw [min_eq_right hxjb.2, max_eq_right hxjb.1]
    dsimp only [g]; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · match a with
      | 0 => simp only [↓reduceIte, Fin.reduceEq]; exact hxi.symm
      | 1 => simp only [↓reduceIte, hxj_eq]
      | 2 => simp [c]
    · match a with
      | 0 => simp only [↓reduceIte, hxj_eq]
      | 1 => simp only [↓reduceIte, Fin.reduceEq]; exact hxi.symm
      | 2 => simp [c]
  rw [hgx] at hfxj; apply Subtype.ext; funext a
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> match a with
  | 0 => first | exact hfxi | exact hfxj
  | 1 => first | exact hfxi | exact hfxj
  | 2 => exact hfx2

/-- `{U} ∪ W_n` is a freezing set for `(Q_n, c_3)` for every `n : ℕ`. -/
theorem isFreezingSet_digitalSolidPyramid (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).IsFreezingSet
      (Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n)) := by
  have hsub_freez := isFreezingSet_latticeBoundary (n := 3) (X := digitalSolidPyramid n)
    (digitalSolidPyramid_finite n) 3 (by omega)
  intro f hf hfix; refine hsub_freez f hf fun x hx ↦ ?_
  have hbd : x.1 ∈ digitalPyramid n ∪ solidPyramidSlice n n := by
    rw [← latticeBoundary_digitalSolidPyramid n]; exact hx
  rcases hbd with hP | hW
  · let U : digitalSolidPyramid n := ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramid n⟩
    have hfixU : f U = U := hfix U (Or.inl rfl)
    have hx_ge : ∀ y : digitalSolidPyramid n, y.1 2 ≤ (f y).1 2 := fun y ↦ by
      have hle_edist : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist (f y) U ≤
          ((n : ℤ) - y.1 2).toNat := by
        calc ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist (f y) U
            = ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist (f y) (f U) := by
              rw [hfixU]
          _ ≤ ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist y U := hf.edist_le y U
          _ ≤ ((n : ℤ) - y.1 2).toNat := edist_digitalSolidPyramid_le_sub n y
      have h2 := abs_le.mp (abs_sub_le_of_edist_le_induce hle_edist 2)
      have hfy := (f y).2; have hym := y.2; rw [mem_digitalSolidPyramid_iff_coords] at hfy hym
      simp only [U, pyramidApex_two] at h2; omega
    have hx_le : ∀ k : ℕ, ∀ y : digitalSolidPyramid n, y.1 ∈ digitalPyramid n →
        y.1 2 = k → (f y).1 2 ≤ y.1 2 := by
      intro k; induction k with
      | zero =>
        intro y _ hy2
        rw [hfix y (Or.inr (by
          rw [mem_solidPyramidSlice_iff_abs]
          have hym := y.2; rw [mem_digitalSolidPyramid_iff_coords] at hym
          exact ⟨by omega, by omega, by omega⟩))]
      | succ k ih =>
        intro y hyP hy2
        have hym := y.2; rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le] at hym
        rw [mem_digitalPyramid_iff_coords] at hyP
        have hPm := hyP.2.2; rw [max_abs_eq_iff (by omega)] at hPm
        let y' : Fin 3 → ℤ :=
          if y.1 0 = (n : ℤ) - y.1 2 then gridPt (y.1 0 + 1) (y.1 1) k
          else if y.1 0 = -((n : ℤ) - y.1 2) then gridPt (y.1 0 - 1) (y.1 1) k
          else if y.1 1 = (n : ℤ) - y.1 2 then gridPt (y.1 0) (y.1 1 + 1) k
          else gridPt (y.1 0) (y.1 1 - 1) k
        have hy'P : y' ∈ digitalPyramid n := by
          rw [mem_digitalPyramid_iff_coords]; dsimp [y']
          rcases hPm with ⟨hpx | hpx, hpy⟩ | ⟨hpy | hpy, hpx⟩ <;> split_ifs <;>
            simp only [gridPt_zero, gridPt_one, gridPt_two] <;>
            refine ⟨by omega, by omega, (max_abs_eq_iff (by omega)).mpr ?_⟩ <;>
            first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩
        have hy'Q := digitalPyramid_subset_digitalSolidPyramid n hy'P
        have hadj : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).Adj y ⟨y', hy'Q⟩ := by
          change (digitalGridGraph 3 3).Adj y.1 y'; rw [digitalGridGraph_three_three_adj_iff]
          dsimp [y']; split_ifs <;> simp only [gridPt_zero, gridPt_one, gridPt_two, abs_le] <;>
            refine ⟨fun h ↦ by have h2 := congrFun h 2; simp at h2; omega,
              ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hy'2 : (⟨y', hy'Q⟩ : digitalSolidPyramid n).1 2 = k := by
          dsimp [y']; split_ifs <;> simp
        have ih_y' := ih ⟨y', hy'Q⟩ hy'P hy'2
        have hcont2 : |(f y).1 2 - (f ⟨y', hy'Q⟩).1 2| ≤ 1 := by
          rcases hf hadj with heq | hadj'
          · simp [heq]
          · exact (digitalGridGraph_three_three_adj_iff.mp hadj').2.2.2
        rw [abs_le] at hcont2; omega
    have hcoord2 : ∀ y : digitalSolidPyramid n, y.1 ∈ digitalPyramid n → (f y).1 2 = y.1 2 :=
      fun y hyP ↦ le_antisymm (hx_le (y.1 2).toNat y hyP (by
        have hy_m := y.2; rw [mem_digitalSolidPyramid_iff_coords] at hy_m; omega)) (hx_ge y)
    have hP_c := hP; rw [mem_digitalPyramid_iff_coords] at hP_c
    have hPm := hP_c.2.2; rw [max_abs_eq_iff (by omega)] at hPm
    rcases hPm with ⟨hx0 | hx0, _⟩ | ⟨hx1 | hx1, _⟩
    · exact face_fix_of_digitalSolidPyramid hf hfix hcoord2 0 1 (Or.inl ⟨rfl, rfl⟩) (-1)
        (Or.inr rfl) x (by simpa using hx0)
    · exact face_fix_of_digitalSolidPyramid hf hfix hcoord2 0 1 (Or.inl ⟨rfl, rfl⟩) 1
        (Or.inl rfl) x (by simpa using hx0)
    · exact face_fix_of_digitalSolidPyramid hf hfix hcoord2 1 0 (Or.inr ⟨rfl, rfl⟩) (-1)
        (Or.inr rfl) x (by simpa using hx1)
    · exact face_fix_of_digitalSolidPyramid hf hfix hcoord2 1 0 (Or.inr ⟨rfl, rfl⟩) 1
        (Or.inl rfl) x (by simpa using hx1)
  · exact hfix x (Or.inr hW)

/-- For `1 ≤ n`, `{U} ∪ W_n` is a minimal freezing set for `(Q_n, c_3)`. -/
theorem isMinimalFreezingSet_digitalSolidPyramid {n : ℕ} (hn : 1 ≤ n) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n)) :=
  ⟨isFreezingSet_digitalSolidPyramid n, fun _ hA' hfreeze ↦
    hA'.2 (insert_apex_solidPyramidSlice_subset_of_isFreezingSet_digitalSolidPyramid hn hfreeze)⟩

/-- For `1 ≤ n`, `{U} ∪ W_n` is the unique minimal freezing set for `(Q_n, c_3)`. -/
theorem eq_of_isMinimalFreezingSet_digitalSolidPyramid {n : ℕ} (hn : 1 ≤ n)
    {A : Set (digitalSolidPyramid n)}
    (hA : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).IsMinimalFreezingSet A) :
    A = Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n) := by
  have hsub := insert_apex_solidPyramidSlice_subset_of_isFreezingSet_digitalSolidPyramid hn hA.1
  by_contra hne
  exact hA.2 (Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n))
    (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne h.symm⟩) (isFreezingSet_digitalSolidPyramid n)

end DigitalPyramidSection

end Papers.arxiv_2304_07365
