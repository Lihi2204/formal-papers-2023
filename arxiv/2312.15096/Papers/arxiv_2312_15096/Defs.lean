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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic

/-!
# Sliding Cubes Model: Core Definitions

Core mathematical definitions and basic API for `arXiv:2312.15096`
(*Optimal In-Place Compaction of Sliding Cubes*, Section 2 and Section 3).

## Main definitions

* `Coord`, `gridAdj`, `gridGraph`, `configGraph`: 3D integer grid and configuration graph $G_\C$.
* `IsNonneg`, `IsConnected`, `IsValidConfig`, `IsFinishedCube`, `IsFinished`: configuration
  properties (`main.tex:147-174`).
* `IsFourCycle`, `IsSlide`, `IsConvexTransition`, `applyMove`, `IsMove`, `IsMoveSeqWhere`,
  `IsMoveSeq`: slides, convex transitions, and valid move sequences (`main.tex:156-163`).
* `Subpillar`, `IsSubpillar`, `IsMaxSubpillar`, `IsNonCutSet`, `pillarGraph`: vertical subpillars,
  maximal pillars, non-cut sets, and pillar graphs (`main.tex:176-181`, `main.tex:234-239`).
* `cubeWeight`, `cubePotential`, `configPotential`: cube weights $w_c$ and configuration potential
  $\Pi_\C$ (`main.tex:213-226`), alongside `repairedCubePotential` / `repairedConfigPotential`
  for the unlocking-move repair.
* `shove`, `AppliesA`–`AppliesG`, `lowHighGraph`, `IsRoot`, `IsLocallyFurthest`,
  `IsClearLow`, `IsClearingSubpillar`, `InClearingNeighborhood`: local $Z$-reduction operations,
  pillar shoves, low-high graph $\HL_\C$, and clearing pillars (`main.tex:250-522`).
-/

namespace Papers.arxiv_2312_15096

public section

/-! ### Grid coordinates and configuration graph -/

/-- A 3D integer grid coordinate `(x, y, z) ∈ ℤ³`. -/
abbrev Coord := ℤ × ℤ × ℤ

/-- Unit-distance adjacency in the 3D integer grid `ℤ³` (`main.tex:149`). -/
def gridAdj (u v : Coord) : Prop :=
  |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1

/-- Semantic characterization of `gridAdj`. -/
theorem gridAdj_iff (u v : Coord) :
    gridAdj u v ↔ |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1 :=
  Iff.rfl

/-- Decidability of unit-distance grid adjacency. -/
instance instDecidableRelGridAdj : DecidableRel gridAdj :=
  fun u v ↦ inferInstanceAs (Decidable (|u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1))

/-- `gridAdj` is irreflexive. -/
theorem gridAdj_irrefl (u : Coord) : ¬ gridAdj u u := by
  simp [gridAdj_iff]

/-- `gridAdj` is symmetric. -/
theorem gridAdj_symm {u v : Coord} (h : gridAdj u v) : gridAdj v u := by
  rw [gridAdj_iff] at h ⊢
  rw [abs_sub_comm v.1 u.1, abs_sub_comm v.2.1 u.2.1, abs_sub_comm v.2.2 u.2.2]
  exact h

/-- Explicit case split of unit-distance adjacency into the six axis-aligned steps. -/
theorem gridAdj_cases {u v : Coord} (h : gridAdj u v) :
    (v = (u.1 + 1, u.2.1, u.2.2)) ∨ (v = (u.1 - 1, u.2.1, u.2.2)) ∨
    (v = (u.1, u.2.1 + 1, u.2.2)) ∨ (v = (u.1, u.2.1 - 1, u.2.2)) ∨
    (v = (u.1, u.2.1, u.2.2 + 1)) ∨ (v = (u.1, u.2.1, u.2.2 - 1)) := by
  rcases u with ⟨x₁, y₁, z₁⟩
  rcases v with ⟨x₂, y₂, z₂⟩
  rw [gridAdj_iff] at h
  dsimp only at h
  simp only [Prod.mk.injEq]
  have hx : 0 ≤ |x₁ - x₂| := abs_nonneg _
  have hy : 0 ≤ |y₁ - y₂| := abs_nonneg _
  have hz : 0 ≤ |z₁ - z₂| := abs_nonneg _
  by_cases hx0 : |x₁ - x₂| = 0
  · have hx' : x₂ = x₁ := by linarith [abs_eq_zero.mp hx0]
    by_cases hy0 : |y₁ - y₂| = 0
    · have hy' : y₂ = y₁ := by linarith [abs_eq_zero.mp hy0]
      have hz1 : |z₁ - z₂| = 1 := by linarith
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hz1 with h1 | h1
      · right; right; right; right; right; exact ⟨hx', hy', by omega⟩
      · right; right; right; right; left; exact ⟨hx', hy', by omega⟩
    · have hypos : 1 ≤ |y₁ - y₂| := by omega
      have hy1 : |y₁ - y₂| = 1 := by linarith
      have hz0 : |z₁ - z₂| = 0 := by linarith
      have hz' : z₂ = z₁ := by linarith [abs_eq_zero.mp hz0]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hy1 with h1 | h1
      · right; right; right; left; exact ⟨hx', by omega, hz'⟩
      · right; right; left; exact ⟨hx', by omega, hz'⟩
  · have hxpos : 1 ≤ |x₁ - x₂| := by omega
    have hx1 : |x₁ - x₂| = 1 := by linarith
    have hy0 : |y₁ - y₂| = 0 := by linarith
    have hz0 : |z₁ - z₂| = 0 := by linarith
    have hy' : y₂ = y₁ := by linarith [abs_eq_zero.mp hy0]
    have hz' : z₂ = z₁ := by linarith [abs_eq_zero.mp hz0]
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hx1 with h1 | h1
    · right; left; exact ⟨by omega, hy', hz'⟩
    · left; exact ⟨by omega, hy', hz'⟩

/-- The infinite 3D grid graph $G_{\mathbb{Z}^3}$ (`main.tex:151`). -/
def gridGraph : SimpleGraph Coord where
  Adj := gridAdj
  symm := ⟨fun _ _ h ↦ gridAdj_symm h⟩
  loopless := ⟨gridAdj_irrefl⟩

/-- Adjacency in `gridGraph` is `gridAdj`. -/
@[simp]
theorem gridGraph_adj (u v : Coord) : gridGraph.Adj u v ↔ gridAdj u v := by
  rfl

/-- The induced configuration graph $G_\C$ on a finite set of cubes $\C$ (`main.tex:150`). -/
def configGraph (C : Finset Coord) : SimpleGraph (C : Set Coord) :=
  gridGraph.induce (C : Set Coord)

/-- Adjacency in `configGraph C` is `gridAdj` on the underlying coordinates. -/
@[simp]
theorem configGraph_adj {C : Finset Coord} (u v : (C : Set Coord)) :
    (configGraph C).Adj u v ↔ gridAdj u.1 v.1 := by
  rfl

/-- A configuration is nonnegative if all cubes lie in `ℕ³` (`main.tex:154`). -/
def IsNonneg (C : Finset Coord) : Prop :=
  ∀ c ∈ C, 0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2

/-- Semantic characterization of `IsNonneg`. -/
theorem isNonneg_iff {C : Finset Coord} :
    IsNonneg C ↔ ∀ c ∈ C, 0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2 :=
  Iff.rfl

/-- A configuration is connected if its induced graph $G_\C$ is connected (`main.tex:152`). -/
def IsConnected (C : Finset Coord) : Prop :=
  (configGraph C).Connected

/-- Semantic characterization of `IsConnected`. -/
theorem isConnected_iff {C : Finset Coord} :
    IsConnected C ↔ (configGraph C).Connected :=
  Iff.rfl

/-- A valid nonnegative configuration has connected $G_\C$, at least 2 cubes, and lies in `ℕ³`
(`main.tex:152-154`). -/
def IsValidConfig (C : Finset Coord) : Prop :=
  IsConnected C ∧ 2 ≤ C.card ∧ IsNonneg C

/-- Semantic characterization of `IsValidConfig`. -/
theorem isValidConfig_iff {C : Finset Coord} :
    IsValidConfig C ↔ IsConnected C ∧ 2 ≤ C.card ∧ IsNonneg C :=
  Iff.rfl

/-- A cube $c = (x, y, z)$ is finished in $\C$ if $\{0,\dots,x\}\times\{0,\dots,y\}\times
\{0,\dots,z\} \subseteq \C$ (`main.tex:173`). -/
def IsFinishedCube (C : Finset Coord) (c : Coord) : Prop :=
  ∀ x y z : ℤ, 0 ≤ x → x ≤ c.1 → 0 ≤ y → y ≤ c.2.1 → 0 ≤ z → z ≤ c.2.2 → (x, y, z) ∈ C

/-- Semantic characterization of `IsFinishedCube`. -/
theorem isFinishedCube_iff {C : Finset Coord} {c : Coord} :
    IsFinishedCube C c ↔
      ∀ x y z : ℤ, 0 ≤ x → x ≤ c.1 → 0 ≤ y → y ≤ c.2.1 → 0 ≤ z → z ≤ c.2.2 → (x, y, z) ∈ C :=
  Iff.rfl

/-- A configuration is finished if every cube in it is finished (`main.tex:173`). -/
def IsFinished (C : Finset Coord) : Prop :=
  ∀ c ∈ C, IsFinishedCube C c

/-- Semantic characterization of `IsFinished`. -/
theorem isFinished_iff {C : Finset Coord} :
    IsFinished C ↔ ∀ c ∈ C, IsFinishedCube C c :=
  Iff.rfl

/-! ### Sliding-cube moves and move sequences -/

/-- Four vertices `v₀, v₁, v₂, v₃` form a 4-cycle in $G_{\mathbb{Z}^3}$ (`main.tex:159`). -/
def IsFourCycle (v₀ v₁ v₂ v₃ : Coord) : Prop :=
  v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧ gridAdj v₀ v₁ ∧ gridAdj v₁ v₂ ∧ gridAdj v₂ v₃ ∧ gridAdj v₃ v₀

/-- Semantic characterization of `IsFourCycle`. -/
theorem isFourCycle_iff (v₀ v₁ v₂ v₃ : Coord) :
    IsFourCycle v₀ v₁ v₂ v₃ ↔
      v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧ gridAdj v₀ v₁ ∧ gridAdj v₁ v₂ ∧ gridAdj v₂ v₃ ∧ gridAdj v₃ v₀ :=
  Iff.rfl

/-- Opposite vertices of a 4-cycle in `ℤ³` differ by at most `1` in each coordinate. -/
theorem isFourCycle_coord_diff_le_one {v₀ v₁ v₂ v₃ : Coord} (h : IsFourCycle v₀ v₁ v₂ v₃) :
    |v₂.1 - v₀.1| ≤ 1 ∧ |v₂.2.1 - v₀.2.1| ≤ 1 ∧ |v₂.2.2 - v₀.2.2| ≤ 1 := by
  rcases h with ⟨h02, h13, h01, h12, h23, h30⟩
  rcases gridAdj_cases h01 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases gridAdj_cases h12 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (exfalso; apply h02; ext <;> dsimp <;> omega)
  all_goals
    first
    | (refine ⟨?_, ?_, ?_⟩ <;> (dsimp; ring_nf; norm_num; done))
    | (exfalso
       rcases gridAdj_cases h23 with rfl | rfl | rfl | rfl | rfl | rfl <;>
         (rw [gridAdj_iff] at h30; dsimp at h30 h13;
           first
           | (apply h13; ext <;> dsimp <;> omega)
           | (ring_nf at h30; norm_num at h30)))

/-- A slide replaces `c ∈ C` by `c' ∉ C` along a 4-cycle with three cubes in `C`
(`main.tex:160`). -/
def IsSlide (C : Finset Coord) (c c' : Coord) : Prop :=
  c ∈ C ∧ c' ∉ C ∧ ∃ a b : Coord, IsFourCycle c c' b a ∧ a ∈ C ∧ b ∈ C

/-- Semantic characterization of `IsSlide`. -/
theorem isSlide_iff {C : Finset Coord} {c c' : Coord} :
    IsSlide C c c' ↔
      c ∈ C ∧ c' ∉ C ∧ ∃ a b : Coord, IsFourCycle c c' b a ∧ a ∈ C ∧ b ∈ C :=
  Iff.rfl

/-- A convex transition replaces `c ∈ C` by the opposite vertex `c' ∉ C` of a 4-cycle having
exactly two adjacent cubes in `C` (`main.tex:161`). -/
def IsConvexTransition (C : Finset Coord) (c c' : Coord) : Prop :=
  c ∈ C ∧ c' ∉ C ∧ ∃ a b : Coord, IsFourCycle c a c' b ∧ a ∈ C ∧ b ∉ C

/-- Semantic characterization of `IsConvexTransition`. -/
theorem isConvexTransition_iff {C : Finset Coord} {c c' : Coord} :
    IsConvexTransition C c c' ↔
      c ∈ C ∧ c' ∉ C ∧ ∃ a b : Coord, IsFourCycle c a c' b ∧ a ∈ C ∧ b ∉ C :=
  Iff.rfl

/-- The configuration obtained by replacing cube `c` with `c'`. -/
def applyMove (C : Finset Coord) (c c' : Coord) : Finset Coord :=
  insert c' (C.erase c)

/-- Membership in `applyMove C c c'`. -/
@[simp]
theorem mem_applyMove {C : Finset Coord} {c c' x : Coord} :
    x ∈ applyMove C c c' ↔ x = c' ∨ (x ≠ c ∧ x ∈ C) := by
  simp [applyMove]

/-- A valid sliding-cube move: a slide or convex transition keeping `C \ {c}` connected
(`main.tex:162`). -/
def IsMove (C : Finset Coord) (c c' : Coord) : Prop :=
  (IsSlide C c c' ∨ IsConvexTransition C c c') ∧ IsConnected (C.erase c)

/-- Semantic characterization of `IsMove`. -/
theorem isMove_iff {C : Finset Coord} {c c' : Coord} :
    IsMove C c c' ↔ (IsSlide C c c' ∨ IsConvexTransition C c c') ∧ IsConnected (C.erase c) :=
  Iff.rfl

/-- Every valid move removes a cube in `C` and places it at a cell outside `C`. -/
theorem IsMove.mem_and_notMem {C : Finset Coord} {c c' : Coord} (h : IsMove C c c') :
    c ∈ C ∧ c' ∉ C := by
  rcases h.1 with ⟨hc, hc', _⟩ | ⟨hc, hc', _⟩ <;> exact ⟨hc, hc'⟩

/-- Every valid move changes each coordinate by at most `1`. -/
theorem IsMove.coord_diff_le_one {C : Finset Coord} {c c' : Coord} (h : IsMove C c c') :
    |c'.1 - c.1| ≤ 1 ∧ |c'.2.1 - c.2.1| ≤ 1 ∧ |c'.2.2 - c.2.2| ≤ 1 := by
  rcases h.1 with ⟨_, _, a, b, hcyc, _, _⟩ | ⟨_, _, a, b, hcyc, _, _⟩
  · have hadj : gridAdj c c' := hcyc.2.2.1
    rw [gridAdj_iff] at hadj
    rw [abs_sub_comm c'.1 c.1, abs_sub_comm c'.2.1 c.2.1, abs_sub_comm c'.2.2 c.2.2]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_nonneg (c.1 - c'.1), abs_nonneg (c.2.1 - c'.2.1),
      abs_nonneg (c.2.2 - c'.2.2)]
  · exact isFourCycle_coord_diff_le_one hcyc

/-- Every valid move preserves the number of cubes. -/
theorem IsMove.card_applyMove {C : Finset Coord} {c c' : Coord} (h : IsMove C c c') :
    (applyMove C c c').card = C.card := by
  obtain ⟨hc, hc'⟩ := h.mem_and_notMem
  have hnot : c' ∉ C.erase c := fun hm ↦ hc' (Finset.mem_of_mem_erase hm)
  rw [applyMove, Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hc]

/-- Applying a valid move yields a connected configuration. -/
theorem IsMove.connected_applyMove {C : Finset Coord} {c c' : Coord} (h : IsMove C c c') :
    IsConnected (applyMove C c c') := by
  have hconn : (configGraph (C.erase c)).Connected := h.2
  obtain ⟨hc, hc'⟩ := h.mem_and_notMem
  have hadj_ex : ∃ w ∈ C.erase c, gridAdj c' w := by
    rcases h.1 with ⟨_, _, a, b, hcyc, _, hb⟩ | ⟨_, _, a, b, hcyc, ha, _⟩
    · refine ⟨b, Finset.mem_erase.mpr ⟨hcyc.1.symm, hb⟩, hcyc.2.2.2.1⟩
    · refine ⟨a, Finset.mem_erase.mpr ⟨fun heq ↦ gridAdj_irrefl c (heq ▸ hcyc.2.2.1), ha⟩,
        gridAdj_symm hcyc.2.2.2.1⟩
  obtain ⟨w, hw, hc'w⟩ := hadj_ex
  have hsub : (C.erase c : Set Coord) ⊆ (applyMove C c c' : Set Coord) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)
  have hreach_sub : ∀ u v : (C.erase c : Set Coord),
      (configGraph (applyMove C c c')).Reachable ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ := by
    intro u v
    exact (hconn.preconnected u v).map (SimpleGraph.induceHomOfLE gridGraph hsub).toHom
  have hne : Nonempty (applyMove C c c' : Set Coord) := ⟨⟨c', Finset.mem_insert_self _ _⟩⟩
  rw [isConnected_iff]
  refine ⟨fun u v ↦ ?_⟩
  have hto_w : ∀ x : (applyMove C c c' : Set Coord),
      (configGraph (applyMove C c c')).Reachable x ⟨w, hsub hw⟩ := by
    intro x
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · refine SimpleGraph.Adj.reachable ?_
      change gridAdj x.1 w
      rw [hx]
      exact hc'w
    · exact hreach_sub ⟨x.1, hx⟩ ⟨w, hw⟩
  exact (hto_w u).trans (hto_w v).symm

/-- Every valid move is reversible. -/
theorem IsMove.symm {C : Finset Coord} {c c' : Coord} (h : IsMove C c c') :
    IsMove (applyMove C c c') c' c := by
  obtain ⟨hc, hc'⟩ := h.mem_and_notMem
  have hne : c' ≠ c := fun heq ↦ hc' (heq ▸ hc)
  have herase : (applyMove C c c').erase c' = C.erase c := by
    ext x
    simp only [Finset.mem_erase, mem_applyMove]
    constructor
    · rintro ⟨hx', rfl | ⟨hxc, hxC⟩⟩
      · exact (hx' rfl).elim
      · exact ⟨hxc, hxC⟩
    · rintro ⟨hxc, hxC⟩
      exact ⟨fun heq ↦ hc' (heq ▸ hxC), Or.inr ⟨hxc, hxC⟩⟩
  refine ⟨?_, by rw [herase]; exact h.2⟩
  rcases h.1 with ⟨_, _, a, b, hcyc, ha, hb⟩ | ⟨_, _, a, b, hcyc, ha, hb⟩
  · left
    refine ⟨Finset.mem_insert_self _ _, ?_, b, a, ?_, ?_, ?_⟩
    · simp [hne.symm]
    · exact ⟨hcyc.2.1, hcyc.1, gridAdj_symm hcyc.2.2.1, gridAdj_symm hcyc.2.2.2.2.2,
        gridAdj_symm hcyc.2.2.2.2.1, gridAdj_symm hcyc.2.2.2.1⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcyc.1.symm, hb⟩)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun heq ↦ gridAdj_irrefl c (heq ▸ hcyc.2.2.2.2.2), ha⟩)
  · right
    refine ⟨Finset.mem_insert_self _ _, ?_, a, b, ?_, ?_, ?_⟩
    · simp [hne.symm]
    · exact ⟨hcyc.1.symm, hcyc.2.1, gridAdj_symm hcyc.2.2.2.1, gridAdj_symm hcyc.2.2.1,
        gridAdj_symm hcyc.2.2.2.2.2, gridAdj_symm hcyc.2.2.2.2.1⟩
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun heq ↦ gridAdj_irrefl c (heq ▸ hcyc.2.2.1), ha⟩)
    · intro hbm
      rcases Finset.mem_insert.mp hbm with hbc' | hbm'
      · exact gridAdj_irrefl b (hbc' ▸ hcyc.2.2.2.2.1)
      · exact hb (Finset.mem_of_mem_erase hbm')

/-- A sequence of `m` valid sliding-cube moves satisfying a per-step side condition `P`. -/
inductive IsMoveSeqWhere (P : Finset Coord → Coord → Coord → Prop) :
    ℕ → Finset Coord → Finset Coord → Prop
  | refl (C : Finset Coord) : IsMoveSeqWhere P 0 C C
  | step {m : ℕ} {C C₁ C₂ : Finset Coord} {c c' : Coord}
      (hmove : IsMove C c c') (hP : P C c c') (hnext : C₁ = applyMove C c c')
      (hrest : IsMoveSeqWhere P m C₁ C₂) : IsMoveSeqWhere P (m + 1) C C₂

/-- A sequence of `m` valid sliding-cube moves in `ℤ³`. -/
def IsMoveSeq : ℕ → Finset Coord → Finset Coord → Prop :=
  IsMoveSeqWhere (fun _ _ _ ↦ True)

/-- A sequence of `m` valid sliding-cube moves that never moves cube `o`. -/
def IsMoveSeqPreserving (o : Coord) : ℕ → Finset Coord → Finset Coord → Prop :=
  IsMoveSeqWhere (fun _ c _ ↦ c ≠ o)

/-- Concatenation of two constrained move sequences. -/
theorem IsMoveSeqWhere.trans {P : Finset Coord → Coord → Coord → Prop}
    {m₁ m₂ : ℕ} {C₀ C₁ C₂ : Finset Coord}
    (h₁ : IsMoveSeqWhere P m₁ C₀ C₁) (h₂ : IsMoveSeqWhere P m₂ C₁ C₂) :
    IsMoveSeqWhere P (m₁ + m₂) C₀ C₂ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hm hP hnext _ ih =>
    rw [Nat.succ_add]
    exact IsMoveSeqWhere.step hm hP hnext (ih h₂)

/-- Concatenation of two valid move sequences. -/
theorem IsMoveSeq.trans {m₁ m₂ : ℕ} {C₀ C₁ C₂ : Finset Coord}
    (h₁ : IsMoveSeq m₁ C₀ C₁) (h₂ : IsMoveSeq m₂ C₁ C₂) :
    IsMoveSeq (m₁ + m₂) C₀ C₂ :=
  IsMoveSeqWhere.trans h₁ h₂

/-- A single valid move gives a length-1 move sequence. -/
theorem IsMove.toSeq {C : Finset Coord} {c c' : Coord} (h : IsMove C c c') :
    IsMoveSeq 1 C (applyMove C c c') :=
  IsMoveSeqWhere.step h trivial rfl (IsMoveSeqWhere.refl _)

/-- Every move sequence preserves the number of cubes. -/
theorem IsMoveSeqWhere.card_eq {P : Finset Coord → Coord → Coord → Prop}
    {m : ℕ} {C C' : Finset Coord} (h : IsMoveSeqWhere P m C C') :
    C'.card = C.card := by
  induction h with
  | refl _ => rfl
  | step hm _ hnext _ ih =>
    rw [ih, hnext, hm.card_applyMove]

/-! ### Subpillars, pillars, non-cut sets, and pillar graphs -/

/-- A nonempty vertical contiguous strip `⟨x, y, zb .. zt⟩` (`main.tex:176`). -/
@[ext]
structure Subpillar where
  /-- The `x`-coordinate of the subpillar. -/
  x : ℤ
  /-- The `y`-coordinate of the subpillar. -/
  y : ℤ
  /-- The bottom `z`-coordinate of the subpillar. -/
  zb : ℤ
  /-- The top `z`-coordinate of the subpillar. -/
  zt : ℤ
  /-- Nonemptiness invariant `zb ≤ zt`. -/
  hle : zb ≤ zt

/-- The finite set of cubes belonging to a subpillar `P`. -/
def Subpillar.cubes (P : Subpillar) : Finset Coord :=
  (Finset.Icc P.zb P.zt).image fun z ↦ (P.x, P.y, z)

/-- Membership in `P.cubes`. -/
@[simp]
theorem Subpillar.mem_cubes_iff (P : Subpillar) (c : Coord) :
    c ∈ P.cubes ↔ c.1 = P.x ∧ c.2.1 = P.y ∧ P.zb ≤ c.2.2 ∧ c.2.2 ≤ P.zt := by
  rcases c with ⟨cx, cy, cz⟩
  simp only [Subpillar.cubes, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, h1, h2⟩
  · rintro ⟨rfl, rfl, h1, h2⟩
    exact ⟨cz, ⟨h1, h2⟩, rfl, rfl, rfl⟩

/-- Every subpillar contains its bottom cube. -/
theorem Subpillar.bottom_mem_cubes (P : Subpillar) : (P.x, P.y, P.zb) ∈ P.cubes := by
  simp [P.hle]

/-- Every subpillar contains its top cube (head). -/
theorem Subpillar.top_mem_cubes (P : Subpillar) : (P.x, P.y, P.zt) ∈ P.cubes := by
  simp [P.hle]

/-- Every subpillar is nonempty. -/
theorem Subpillar.cubes_nonempty (P : Subpillar) : P.cubes.Nonempty :=
  ⟨(P.x, P.y, P.zb), P.bottom_mem_cubes⟩

/-- Two subpillars with the same cube set are equal. -/
theorem Subpillar.eq_of_cubes_eq {P Q : Subpillar} (h : P.cubes = Q.cubes) : P = Q := by
  have hp_b : (P.x, P.y, P.zb) ∈ Q.cubes := h ▸ P.bottom_mem_cubes
  have hp_t : (P.x, P.y, P.zt) ∈ Q.cubes := h ▸ P.top_mem_cubes
  have hq_b : (Q.x, Q.y, Q.zb) ∈ P.cubes := h.symm ▸ Q.bottom_mem_cubes
  have hq_t : (Q.x, Q.y, Q.zt) ∈ P.cubes := h.symm ▸ Q.top_mem_cubes
  rw [Subpillar.mem_cubes_iff] at hp_b hp_t hq_b hq_t
  dsimp only at hp_b hp_t hq_b hq_t
  ext <;> omega

/-- The cardinality of `P.cubes` is `(P.zt - P.zb + 1).toNat`. -/
theorem Subpillar.card_cubes (P : Subpillar) :
    P.cubes.card = (P.zt - P.zb + 1).toNat := by
  rw [Subpillar.cubes, Finset.card_image_of_injective]
  · rw [Int.card_Icc]
    congr 1
    omega
  · intro z₁ z₂ h
    simpa using h

/-- The head `(x, y, zt)` of a subpillar (`main.tex:177`). -/
def Subpillar.head (P : Subpillar) : Coord := (P.x, P.y, P.zt)

/-- The support `⟨x, y, zb .. zt - 1⟩` of a subpillar (`main.tex:177`). -/
def Subpillar.support (P : Subpillar) : Finset Coord := P.cubes.erase P.head

/-- `P` is a subpillar of `S` if all its cubes lie in `S` (`main.tex:176`). -/
def IsSubpillar (S : Finset Coord) (P : Subpillar) : Prop :=
  P.cubes ⊆ S

/-- Semantic characterization of `IsSubpillar`. -/
theorem isSubpillar_iff {S : Finset Coord} {P : Subpillar} :
    IsSubpillar S P ↔ P.cubes ⊆ S :=
  Iff.rfl

/-- `P` is a (maximal) pillar of `S` (`main.tex:178`). -/
def IsMaxSubpillar (S : Finset Coord) (P : Subpillar) : Prop :=
  P.cubes ⊆ S ∧ (P.x, P.y, P.zb - 1) ∉ S ∧ (P.x, P.y, P.zt + 1) ∉ S

/-- Semantic characterization of `IsMaxSubpillar`. -/
theorem isPillar_iff {S : Finset Coord} {P : Subpillar} :
    IsMaxSubpillar S P ↔ P.cubes ⊆ S ∧ (P.x, P.y, P.zb - 1) ∉ S ∧ (P.x, P.y, P.zt + 1) ∉ S :=
  Iff.rfl

/-- `IsMaxSubpillar` is equivalent to being a maximal subpillar of `S`. -/
theorem isPillar_iff_maximal {S : Finset Coord} {P : Subpillar} :
    IsMaxSubpillar S P ↔
      IsSubpillar S P ∧ ∀ Q : Subpillar, IsSubpillar S Q → P.cubes ⊆ Q.cubes → Q = P := by
  constructor
  · rintro ⟨hsub, hbelow, habove⟩
    refine ⟨hsub, fun Q hQsub hPQ ↦ ?_⟩
    have hb : (P.x, P.y, P.zb) ∈ Q.cubes := hPQ P.bottom_mem_cubes
    have ht : (P.x, P.y, P.zt) ∈ Q.cubes := hPQ P.top_mem_cubes
    rw [Subpillar.mem_cubes_iff] at hb ht
    dsimp only at hb ht
    have hqb : Q.zb = P.zb := by
      by_contra hne
      have hlt : Q.zb ≤ P.zb - 1 := by omega
      have hmem : (P.x, P.y, P.zb - 1) ∈ Q.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only
        exact ⟨hb.1, hb.2.1, hlt, by omega⟩
      exact hbelow (hQsub hmem)
    have hqt : Q.zt = P.zt := by
      by_contra hne
      have hgt : P.zt + 1 ≤ Q.zt := by omega
      have hmem : (P.x, P.y, P.zt + 1) ∈ Q.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only
        exact ⟨hb.1, hb.2.1, by omega, hgt⟩
      exact habove (hQsub hmem)
    ext
    · exact hb.1.symm
    · exact hb.2.1.symm
    · exact hqb
    · exact hqt
  · rintro ⟨hsub, hmax⟩
    have hle := P.hle
    refine ⟨hsub, ?_, ?_⟩
    · intro hmem
      let Q : Subpillar := ⟨P.x, P.y, P.zb - 1, P.zt, by omega⟩
      have hQsub : IsSubpillar S Q := by
        intro c hc
        rw [Subpillar.mem_cubes_iff] at hc
        dsimp only [Q] at hc
        rcases eq_or_lt_of_le hc.2.2.1 with hcz | hcz
        · have : c = (P.x, P.y, P.zb - 1) := by
            rcases c with ⟨cx, cy, cz⟩
            simp only [Prod.mk.injEq]
            exact ⟨hc.1, hc.2.1, hcz.symm⟩
          exact this ▸ hmem
        · exact hsub ((Subpillar.mem_cubes_iff P c).mpr ⟨hc.1, hc.2.1, by omega, hc.2.2.2⟩)
      have hPQ : P.cubes ⊆ Q.cubes := by
        intro c hc
        rw [Subpillar.mem_cubes_iff] at hc ⊢
        dsimp only [Q]
        exact ⟨hc.1, hc.2.1, by omega, hc.2.2.2⟩
      have hQP := hmax Q hQsub hPQ
      have := congrArg Subpillar.zb hQP
      dsimp only [Q] at this
      omega
    · intro hmem
      let Q : Subpillar := ⟨P.x, P.y, P.zb, P.zt + 1, by omega⟩
      have hQsub : IsSubpillar S Q := by
        intro c hc
        rw [Subpillar.mem_cubes_iff] at hc
        dsimp only [Q] at hc
        rcases eq_or_lt_of_le hc.2.2.2 with hcz | hcz
        · have : c = (P.x, P.y, P.zt + 1) := by
            rcases c with ⟨cx, cy, cz⟩
            simp only [Prod.mk.injEq]
            exact ⟨hc.1, hc.2.1, hcz⟩
          exact this ▸ hmem
        · exact hsub ((Subpillar.mem_cubes_iff P c).mpr ⟨hc.1, hc.2.1, hc.2.2.1, by omega⟩)
      have hPQ : P.cubes ⊆ Q.cubes := by
        intro c hc
        rw [Subpillar.mem_cubes_iff] at hc ⊢
        dsimp only [Q]
        exact ⟨hc.1, hc.2.1, hc.2.2.1, by omega⟩
      have hQP := hmax Q hQsub hPQ
      have := congrArg Subpillar.zt hQP
      dsimp only [Q] at this
      omega

/-- Two finite sets of cubes are adjacent if some cube in one is adjacent to some cube in the
other (`main.tex:179`). -/
def SetsAdj (A B : Finset Coord) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, gridAdj a b

/-- Semantic characterization of `SetsAdj`. -/
theorem setsAdj_iff {A B : Finset Coord} :
    SetsAdj A B ↔ ∃ a ∈ A, ∃ b ∈ B, gridAdj a b :=
  Iff.rfl

/-- `SetsAdj` is symmetric. -/
theorem SetsAdj.symm {A B : Finset Coord} (h : SetsAdj A B) : SetsAdj B A := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, gridAdj_symm hab⟩

/-- `(x', y')` is one of the four horizontal sides of `(x, y)` (`main.tex:235`). -/
def IsSide (x y x' y' : ℤ) : Prop :=
  |x - x'| + |y - y'| = 1

/-- Semantic characterization of `IsSide`. -/
theorem isSide_iff (x y x' y' : ℤ) :
    IsSide x y x' y' ↔ |x - x'| + |y - y'| = 1 :=
  Iff.rfl

/-- `IsSide` is symmetric. -/
theorem IsSide.symm {x y x' y' : ℤ} (h : IsSide x y x' y') : IsSide x' y' x y := by
  rw [isSide_iff] at h ⊢
  rw [abs_sub_comm x' x, abs_sub_comm y' y]
  exact h

/-- Two pillars sharing a cube are identical. -/
theorem IsMaxSubpillar.eq_of_mem_inter {S : Finset Coord} {P Q : Subpillar}
    (hP : IsMaxSubpillar S P) (hQ : IsMaxSubpillar S Q) {c : Coord}
    (hcP : c ∈ P.cubes) (hcQ : c ∈ Q.cubes) :
    P = Q := by
  rw [Subpillar.mem_cubes_iff] at hcP hcQ
  have hxy : Q.x = P.x ∧ Q.y = P.y := ⟨by omega, by omega⟩
  have hzb : P.zb = Q.zb := by
    by_contra hne_b
    rcases lt_or_gt_of_ne hne_b with hltb | hgtb
    · have hmem : (Q.x, Q.y, Q.zb - 1) ∈ P.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨hxy.1, hxy.2, by omega, by omega⟩
      exact hQ.2.1 (hP.1 hmem)
    · have hmem : (P.x, P.y, P.zb - 1) ∈ Q.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only
        exact ⟨hxy.1.symm, hxy.2.symm, by omega, by omega⟩
      exact hP.2.1 (hQ.1 hmem)
  have hzt : P.zt = Q.zt := by
    by_contra hne_t
    rcases lt_or_gt_of_ne hne_t with hltt | hgtt
    · have hmem : (P.x, P.y, P.zt + 1) ∈ Q.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only
        exact ⟨hxy.1.symm, hxy.2.symm, by omega, by omega⟩
      exact hP.2.2 (hQ.1 hmem)
    · have hmem : (Q.x, Q.y, Q.zt + 1) ∈ P.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨hxy.1, hxy.2, by omega, by omega⟩
      exact hQ.2.2 (hP.1 hmem)
  ext <;> omega

/-- Two distinct adjacent pillars lie on adjacent `(x, y)` columns with overlapping
`z`-intervals. -/
theorem setsAdj_pillars_iff {S : Finset Coord} {P Q : Subpillar}
    (hP : IsMaxSubpillar S P) (hQ : IsMaxSubpillar S Q) (hne : P ≠ Q) :
    SetsAdj P.cubes Q.cubes ↔ IsSide P.x P.y Q.x Q.y ∧ max P.zb Q.zb ≤ min P.zt Q.zt := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [Subpillar.mem_cubes_iff] at ha hb
    rcases gridAdj_cases hab with h | h | h | h | h | h
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : Coord ↦ p.2.1) h
      have h3 := congrArg (fun p : Coord ↦ p.2.2) h
      dsimp only at h1 h2 h3
      refine ⟨?_, by omega⟩
      rw [isSide_iff]
      have : P.x - Q.x = -1 := by omega
      have : P.y - Q.y = 0 := by omega
      simp_all
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : Coord ↦ p.2.1) h
      have h3 := congrArg (fun p : Coord ↦ p.2.2) h
      dsimp only at h1 h2 h3
      refine ⟨?_, by omega⟩
      rw [isSide_iff]
      have : P.x - Q.x = 1 := by omega
      have : P.y - Q.y = 0 := by omega
      simp_all
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : Coord ↦ p.2.1) h
      have h3 := congrArg (fun p : Coord ↦ p.2.2) h
      dsimp only at h1 h2 h3
      refine ⟨?_, by omega⟩
      rw [isSide_iff]
      have : P.x - Q.x = 0 := by omega
      have : P.y - Q.y = -1 := by omega
      simp_all
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : Coord ↦ p.2.1) h
      have h3 := congrArg (fun p : Coord ↦ p.2.2) h
      dsimp only at h1 h2 h3
      refine ⟨?_, by omega⟩
      rw [isSide_iff]
      have : P.x - Q.x = 0 := by omega
      have : P.y - Q.y = 1 := by omega
      simp_all
    · exfalso
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : Coord ↦ p.2.1) h
      have h3 := congrArg (fun p : Coord ↦ p.2.2) h
      dsimp only at h1 h2 h3
      rcases lt_or_eq_of_le ha.2.2.2 with hlt | heq
      · have hbP : b ∈ P.cubes := by
          rw [Subpillar.mem_cubes_iff]; exact ⟨by omega, by omega, by omega, by omega⟩
        exact hne (IsMaxSubpillar.eq_of_mem_inter hP hQ hbP ((Subpillar.mem_cubes_iff Q b).mpr hb))
      · have heqb : (P.x, P.y, P.zt + 1) = b := by
          rcases b with ⟨bx, by_, bz⟩
          dsimp only at h1 h2 h3 hb
          simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega⟩
        exact hP.2.2 (heqb ▸ hQ.1 ((Subpillar.mem_cubes_iff Q b).mpr hb))
    · exfalso
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : Coord ↦ p.2.1) h
      have h3 := congrArg (fun p : Coord ↦ p.2.2) h
      dsimp only at h1 h2 h3
      rcases (lt_or_eq_of_le ha.2.2.1).imp id Eq.symm with hlt | heq
      · have hbP : b ∈ P.cubes := by
          rw [Subpillar.mem_cubes_iff]; exact ⟨by omega, by omega, by omega, by omega⟩
        exact hne (IsMaxSubpillar.eq_of_mem_inter hP hQ hbP ((Subpillar.mem_cubes_iff Q b).mpr hb))
      · have heqb : (P.x, P.y, P.zb - 1) = b := by
          rcases b with ⟨bx, by_, bz⟩
          dsimp only at h1 h2 h3 hb
          simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega⟩
        exact hP.2.1 (heqb ▸ hQ.1 ((Subpillar.mem_cubes_iff Q b).mpr hb))
  · rintro ⟨hside, hov⟩
    let z := max P.zb Q.zb
    refine ⟨(P.x, P.y, z), ?_, (Q.x, Q.y, z), ?_, ?_⟩
    · rw [Subpillar.mem_cubes_iff]; dsimp only [z]; exact ⟨rfl, rfl, le_max_left _ _, by omega⟩
    · rw [Subpillar.mem_cubes_iff]; dsimp only [z]; exact ⟨rfl, rfl, le_max_right _ _, by omega⟩
    · rw [gridAdj_iff]
      rw [isSide_iff] at hside
      simpa using hside

/-- A subset of cubes `S` is non-cut in `C` if `C \ S` is empty or connected (`main.tex:237`). -/
def IsNonCutSet (C S : Finset Coord) : Prop :=
  C \ S = ∅ ∨ IsConnected (C \ S)

/-- Semantic characterization of `IsNonCutSet`. -/
theorem isNonCutSet_iff {C S : Finset Coord} :
    IsNonCutSet C S ↔ C \ S = ∅ ∨ IsConnected (C \ S) :=
  Iff.rfl

/-- A cube `c` is non-cut in `C` if `{c}` is a non-cut set. -/
def IsNonCutCube (C : Finset Coord) (c : Coord) : Prop :=
  IsNonCutSet C {c}

/-- Semantic characterization of `IsNonCutCube`. -/
theorem isNonCutCube_iff {C : Finset Coord} {c : Coord} :
    IsNonCutCube C c ↔ C.erase c = ∅ ∨ IsConnected (C.erase c) := by
  simp [IsNonCutCube, IsNonCutSet, Finset.sdiff_singleton_eq_erase]

/-- The pillar graph $\mathcal{P}_S$ whose vertices are the pillars of `S` and whose edges connect
distinct adjacent pillars (`main.tex:180`). -/
def pillarGraph (S : Finset Coord) : SimpleGraph { P : Subpillar // IsMaxSubpillar S P } where
  Adj P Q := P ≠ Q ∧ SetsAdj P.1.cubes Q.1.cubes
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `pillarGraph S`. -/
theorem pillarGraph_adj {S : Finset Coord} (P Q : { P : Subpillar // IsMaxSubpillar S P }) :
    (pillarGraph S).Adj P Q ↔ P ≠ Q ∧ SetsAdj P.1.cubes Q.1.cubes := by
  rfl

/-! ### Coordinate sums, height partition, and potential functions -/

/-- Sum of `x`-coordinates of cubes in `S` (`main.tex:213`). -/
def coordSumX (S : Finset Coord) : ℤ := ∑ c ∈ S, c.1

/-- Sum of `y`-coordinates of cubes in `S` (`main.tex:213`). -/
def coordSumY (S : Finset Coord) : ℤ := ∑ c ∈ S, c.2.1

/-- Sum of `z`-coordinates of cubes in `S` (`main.tex:213`). -/
def coordSumZ (S : Finset Coord) : ℤ := ∑ c ∈ S, c.2.2

/-- High cubes $\C_{>0} = \{(x, y, z) \in \C \mid z > 0\}$ (`main.tex:214`). -/
def highCubes (C : Finset Coord) : Finset Coord :=
  C.filter fun c ↦ 0 < c.2.2

/-- Membership in `highCubes C`. -/
@[simp]
theorem mem_highCubes {C : Finset Coord} {c : Coord} :
    c ∈ highCubes C ↔ c ∈ C ∧ 0 < c.2.2 := by
  simp [highCubes]

/-- Low cubes $\C_0 = \{(x, y, z) \in \C \mid z = 0\}$ (`main.tex:214`). -/
def lowCubes (C : Finset Coord) : Finset Coord :=
  C.filter fun c ↦ c.2.2 = 0

/-- Membership in `lowCubes C`. -/
@[simp]
theorem mem_lowCubes {C : Finset Coord} {c : Coord} :
    c ∈ lowCubes C ↔ c ∈ C ∧ c.2.2 = 0 := by
  simp [lowCubes]

/-- Weight $w_c$ of a cube $c = (c_x, c_y, c_z)$ (`main.tex:216-218`). -/
def cubeWeight (c : Coord) : ℤ :=
  if 1 < c.2.2 then 5
  else if c.2.2 = 1 then 4
  else if 1 < c.2.1 then 3
  else if c.2.1 = 1 then 2
  else 1

/-- Weight of a cube with `z > 1` is `5`. -/
theorem cubeWeight_of_one_lt_z {c : Coord} (h : 1 < c.2.2) : cubeWeight c = 5 := by
  simp [cubeWeight, h]

/-- Weight of a cube with `z = 1` is `4`. -/
theorem cubeWeight_of_z_eq_one {c : Coord} (h : c.2.2 = 1) : cubeWeight c = 4 := by
  simp [cubeWeight, h]

/-- Weight of a cube with `z = 0` and `y > 1` is `3`. -/
theorem cubeWeight_of_z_eq_zero_one_lt_y {c : Coord} (hz : c.2.2 = 0) (hy : 1 < c.2.1) :
    cubeWeight c = 3 := by
  simp [cubeWeight, hz, hy]

/-- Weight of a cube with `z = 0` and `y = 1` is `2`. -/
theorem cubeWeight_of_z_eq_zero_y_eq_one {c : Coord} (hz : c.2.2 = 0) (hy : c.2.1 = 1) :
    cubeWeight c = 2 := by
  simp [cubeWeight, hz, hy]

/-- Weight of a cube with `z = 0` and `y = 0` is `1`. -/
theorem cubeWeight_of_z_eq_zero_y_eq_zero {c : Coord} (hz : c.2.2 = 0) (hy : c.2.1 = 0) :
    cubeWeight c = 1 := by
  simp [cubeWeight, hz, hy]

/-- Every cube weight lies in `[1, 5]`. -/
theorem cubeWeight_bounds (c : Coord) : 1 ≤ cubeWeight c ∧ cubeWeight c ≤ 5 := by
  unfold cubeWeight
  split_ifs <;> omega

/-- Paper's cube potential $\Pi_c = w_c (c_x + 2 c_y + 4 c_z)$ (`main.tex:215`). -/
def cubePotential (c : Coord) : ℤ :=
  cubeWeight c * (c.1 + 2 * c.2.1 + 4 * c.2.2)

/-- Paper's configuration potential $\Pi_\C = \sum_{c \in \C} \Pi_c$ (`main.tex:219`). -/
def configPotential (C : Finset Coord) : ℤ :=
  ∑ c ∈ C, cubePotential c

/-- Repaired cube potential $\tilde\Pi_c = w_c (c_x + 3 c_y + 9 c_z)$ that strictly decreases
even during locked-pillar unlocking operations (a)–(e). -/
def repairedCubePotential (c : Coord) : ℤ :=
  cubeWeight c * (c.1 + 3 * c.2.1 + 9 * c.2.2)

/-- Repaired configuration potential $\tilde\Pi_\C = \sum_{c \in \C} \tilde\Pi_c$. -/
def repairedConfigPotential (C : Finset Coord) : ℤ :=
  ∑ c ∈ C, repairedCubePotential c

/-- Potential change of a single cube replacement `applyMove C c c'`. -/
theorem configPotential_applyMove {C : Finset Coord} {c c' : Coord}
    (hc : c ∈ C) (hc' : c' ∉ C) :
    configPotential (applyMove C c c') + cubePotential c =
      configPotential C + cubePotential c' := by
  have hnot : c' ∉ C.erase c := fun hm ↦ hc' (Finset.mem_of_mem_erase hm)
  unfold configPotential applyMove
  rw [Finset.sum_insert hnot]
  have hsum := Finset.add_sum_erase C cubePotential hc
  omega

/-- Repaired potential change of a single cube replacement `applyMove C c c'`. -/
theorem repairedConfigPotential_applyMove {C : Finset Coord} {c c' : Coord}
    (hc : c ∈ C) (hc' : c' ∉ C) :
    repairedConfigPotential (applyMove C c c') + repairedCubePotential c =
      repairedConfigPotential C + repairedCubePotential c' := by
  have hnot : c' ∉ C.erase c := fun hm ↦ hc' (Finset.mem_of_mem_erase hm)
  unfold repairedConfigPotential applyMove
  rw [Finset.sum_insert hnot]
  have hsum := Finset.add_sum_erase C repairedCubePotential hc
  omega

/-- The paper's potential $\Pi_\C$ is linearly equivalent to the sum of coordinates
`X_C + Y_C + Z_C` on nonnegative configurations (`main.tex:594`). -/
theorem configPotential_linear_equiv {C : Finset Coord} (hnn : IsNonneg C) :
    coordSumX C + coordSumY C + coordSumZ C ≤ configPotential C ∧
    configPotential C ≤ 20 * (coordSumX C + coordSumY C + coordSumZ C) := by
  unfold coordSumX coordSumY coordSumZ configPotential
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun c hc ↦ ?_
    obtain ⟨hx, hy, hz⟩ := hnn c hc
    obtain ⟨hw1, _⟩ := cubeWeight_bounds c
    unfold cubePotential
    nlinarith
  · refine Finset.sum_le_sum fun c hc ↦ ?_
    obtain ⟨hx, hy, hz⟩ := hnn c hc
    obtain ⟨_, hw5⟩ := cubeWeight_bounds c
    unfold cubePotential
    nlinarith

/-- The repaired potential $\tilde\Pi_\C$ is likewise linearly equivalent to
`X_C + Y_C + Z_C` on nonnegative configurations. -/
theorem repairedConfigPotential_linear_equiv {C : Finset Coord} (hnn : IsNonneg C) :
    coordSumX C + coordSumY C + coordSumZ C ≤ repairedConfigPotential C ∧
    repairedConfigPotential C ≤ 45 * (coordSumX C + coordSumY C + coordSumZ C) := by
  unfold coordSumX coordSumY coordSumZ repairedConfigPotential
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun c hc ↦ ?_
    obtain ⟨hx, hy, hz⟩ := hnn c hc
    obtain ⟨hw1, _⟩ := cubeWeight_bounds c
    unfold repairedCubePotential
    nlinarith
  · refine Finset.sum_le_sum fun c hc ↦ ?_
    obtain ⟨hx, hy, hz⟩ := hnn c hc
    obtain ⟨_, hw5⟩ := cubeWeight_bounds c
    unfold repairedCubePotential
    nlinarith

/-! ### Local Z-reduction operations (a)–(e), pillar shoves, and moves (f)–(g) -/

/-- `P'` is a pillar of `C` on one of the four sides of `P` adjacent to `P` (`main.tex:235-240`). -/
def IsSideAdjSubpillar (C : Finset Coord) (P P' : Subpillar) : Prop :=
  IsMaxSubpillar C P' ∧ IsSide P.x P.y P'.x P'.y ∧ SetsAdj P.cubes P'.cubes

/-- Semantic characterization of `IsSideAdjSubpillar`. -/
theorem isSideAdjPillar_iff {C : Finset Coord} {P P' : Subpillar} :
    IsSideAdjSubpillar C P P' ↔
      IsMaxSubpillar C P' ∧ IsSide P.x P.y P'.x P'.y ∧ SetsAdj P.cubes P'.cubes :=
  Iff.rfl

/-- Side adjacency between a subpillar `P` and a pillar `P'` is equivalent to lying on a side
with overlapping `z`-intervals. -/
theorem isSideAdjPillar_iff_overlap {C : Finset Coord} {P P' : Subpillar} :
    IsSideAdjSubpillar C P P' ↔
      IsMaxSubpillar C P' ∧ IsSide P.x P.y P'.x P'.y ∧ max P.zb P'.zb ≤ min P.zt P'.zt := by
  constructor
  · rintro ⟨hP', hside, a, ha, b, hb, hab⟩
    rw [Subpillar.mem_cubes_iff] at ha hb
    refine ⟨hP', hside, ?_⟩
    rcases gridAdj_cases hab with h | h | h | h | h | h
    all_goals
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : Coord ↦ p.2.1) h
      have h3 := congrArg (fun p : Coord ↦ p.2.2) h
      dsimp only at h1 h2 h3
      rw [isSide_iff] at hside
      first
      | omega
      | (have hx : P.x = P'.x := by omega
         have hy : P.y = P'.y := by omega
         simp [hx, hy] at hside)
  · rintro ⟨hP', hside, hov⟩
    refine ⟨hP', hside, ?_⟩
    let z := max P.zb P'.zb
    refine ⟨(P.x, P.y, z), ?_, (P'.x, P'.y, z), ?_, ?_⟩
    · rw [Subpillar.mem_cubes_iff]; dsimp only [z]; exact ⟨rfl, rfl, le_max_left _ _, by omega⟩
    · rw [Subpillar.mem_cubes_iff]; dsimp only [z]; exact ⟨rfl, rfl, le_max_right _ _, by omega⟩
    · rw [gridAdj_iff]; rw [isSide_iff] at hside; simpa using hside

/-- `P'` is a topmost adjacent pillar of `P` on its side (`main.tex:236`, `253`). -/
def IsTopmostAdjSubpillar (C : Finset Coord) (P P' : Subpillar) : Prop :=
  IsSideAdjSubpillar C P P' ∧
    ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → Q.x = P'.x → Q.y = P'.y → Q.zt ≤ P'.zt

/-- `P'` is a bottommost adjacent pillar of `P` on its side (`main.tex:236`, `289`). -/
def IsBottommostAdjSubpillar (C : Finset Coord) (P P' : Subpillar) : Prop :=
  IsSideAdjSubpillar C P P' ∧
    ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → Q.x = P'.x → Q.y = P'.y → P'.zb ≤ Q.zb

/-- A subpillar `P` is locked if its head has no adjacent cube in `C` other than `P`'s support
(`main.tex:268`). -/
def IsLocked (C : Finset Coord) (P : Subpillar) : Prop :=
  ∀ c ∈ C, gridAdj P.head c → c ∈ P.support

/-- Applicability of operation (a) (`enum:pillar_a`, `main.tex:251-253`). -/
def AppliesA (C : Finset Coord) (P : Subpillar) : Prop :=
  ∃ P' : Subpillar, IsTopmostAdjSubpillar C P P' ∧ P'.zt ≤ P.zt - 2

/-- Applicability of operation (b) (`enum:pillar_c`, `main.tex:265-268`). -/
def AppliesB (C : Finset Coord) (P : Subpillar) : Prop :=
  ∃ P' : Subpillar, IsSideAdjSubpillar C P P' ∧
    P.zb < P'.zb ∧ IsNonCutCube C (P.x, P.y, P'.zb - 1)

/-- Applicability of operation (c) (`enum:pillar_d`, `main.tex:280-282`). -/
def AppliesC (C : Finset Coord) (P : Subpillar) : Prop :=
  (P.x, P.y, P.zb - 1) ∉ C ∧
    ∃ P' : Subpillar, IsSideAdjSubpillar C P P' ∧ P'.zb < P.zb

/-- Applicability of operation (d) (`enum:pillar_e`, `main.tex:287-289`). -/
def AppliesD (C : Finset Coord) (P : Subpillar) : Prop :=
  (P.x, P.y, P.zb - 1) ∉ C ∧
    ∃ P' : Subpillar, IsBottommostAdjSubpillar C P P' ∧ P.zb = P'.zb ∧ 0 < P.zb

/-- The target configuration of a pillar shove $\mathrm{shove}(\C, P, (x', y'))$
(`main.tex:318`). -/
def shove (C : Finset Coord) (P : Subpillar) (x' y' : ℤ) : Finset Coord :=
  (C \ P.cubes) ∪ ((Finset.Icc P.zb (P.zt - 1)).image fun z ↦ (x', y', z)) ∪ {(P.x, P.y, P.zb)}

/-- Applicability of operation (e) (`enum:pillar_f`, `main.tex:337-341`). -/
def AppliesE (C : Finset Coord) (P : Subpillar) : Prop :=
  (∀ x' y' : ℤ, IsSide P.x P.y x' y' →
    ∀ P₁ P₂ : Subpillar, IsSideAdjSubpillar C P P₁ → IsSideAdjSubpillar C P P₂ →
      P₁.x = x' → P₁.y = y' → P₂.x = x' → P₂.y = y' → P₁ = P₂) ∧
  ∃ P' : Subpillar, IsSideAdjSubpillar C P P' ∧ P.zb < P'.zb ∧
    (∀ Q : Subpillar, IsSideAdjSubpillar C P Q → P.zb < Q.zb → P'.zb ≤ Q.zb) ∧
    ∃ x'' y'' : ℤ, IsSide P.x P.y x'' y'' ∧ (x'', y'') ≠ (P'.x, P'.y) ∧
      (x'', y'', P.zb) ∉ C

/-- None of operations (a)–(d) apply to `P`. -/
def NoLocalAtoD (C : Finset Coord) (P : Subpillar) : Prop :=
  ¬ AppliesA C P ∧ ¬ AppliesB C P ∧ ¬ AppliesC C P ∧ ¬ AppliesD C P

/-- None of operations (a)–(e) apply to `P`. -/
def NoLocalAtoE (C : Finset Coord) (P : Subpillar) : Prop :=
  NoLocalAtoD C P ∧ ¬ AppliesE C P

/-- `C` admits at least one operation of type (a)–(e) on some non-cut subpillar. -/
def AdmitsAtoE (C : Finset Coord) : Prop :=
  ∃ P : Subpillar, IsSubpillar C P ∧ IsNonCutSet C P.cubes ∧
    (AppliesA C P ∨ AppliesB C P ∨ AppliesC C P ∨ AppliesD C P ∨ AppliesE C P)

/-- Parameterized applicability of operation (f) (`enum:pillar_g`, `main.tex:363`) with respect to
a potential function `pot`. -/
def AppliesFWith (pot : Finset Coord → ℤ) (C : Finset Coord) : Prop :=
  ∃ c ∈ highCubes C, ∃ c' : Coord,
    IsMove C c c' ∧ IsNonneg (applyMove C c c') ∧ pot (applyMove C c c') < pot C

/-- Applicability of operation (f) (`enum:pillar_g`, `main.tex:363`) under the paper's potential
$\Pi_\C$. -/
def AppliesF (C : Finset Coord) : Prop :=
  AppliesFWith configPotential C

/-- Parameterized applicability of operation (g) (`enum:pillar_h`, `main.tex:490`) on a low
component `L` with respect to a potential function `pot`. -/
def AppliesGWith (pot : Finset Coord → ℤ) (C L : Finset Coord) : Prop :=
  ∃ c ∈ L, ∃ c' : Coord,
    IsMove C c c' ∧ IsNonneg (applyMove C c c') ∧ pot (applyMove C c c') < pot C

/-- Applicability of operation (g) (`enum:pillar_h`, `main.tex:490`) on a low component `L` under
the paper's potential $\Pi_\C$. -/
def AppliesG (C L : Finset Coord) : Prop :=
  AppliesGWith configPotential C L

/-! ### Low-high graph, clear low components, and clearing pillars -/

/-- A low component of `C` is a connected component of $G_{\C_0}$ (`main.tex:386`). -/
abbrev LowComp (C : Finset Coord) :=
  (configGraph (lowCubes C)).ConnectedComponent

/-- A high component of `C` is a connected component of $G_{\C_{>0}}$ (`main.tex:386`). -/
abbrev HighComp (C : Finset Coord) :=
  (configGraph (highCubes C)).ConnectedComponent

/-- The finite set of cubes belonging to a low component `L`. -/
noncomputable def lowCompCubes (C : Finset Coord) (L : LowComp C) : Finset Coord := by
  classical
  exact ((lowCubes C).attach.filter fun c ↦
    (configGraph (lowCubes C)).connectedComponentMk c = L).map
      ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership in `lowCompCubes C L`. -/
theorem mem_lowCompCubes_iff {C : Finset Coord} {L : LowComp C} {c : Coord} :
    c ∈ lowCompCubes C L ↔
      ∃ hc : c ∈ lowCubes C, (configGraph (lowCubes C)).connectedComponentMk ⟨c, hc⟩ = L := by
  classical
  simp only [lowCompCubes, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨_, hL⟩, rfl⟩
    exact ⟨hx, hL⟩
  · rintro ⟨hc, hL⟩
    exact ⟨⟨c, hc⟩, ⟨Finset.mem_attach _ _, hL⟩, rfl⟩

/-- The finite set of cubes belonging to a high component `H`. -/
noncomputable def highCompCubes (C : Finset Coord) (H : HighComp C) : Finset Coord := by
  classical
  exact ((highCubes C).attach.filter fun c ↦
    (configGraph (highCubes C)).connectedComponentMk c = H).map
      ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership in `highCompCubes C H`. -/
theorem mem_highCompCubes_iff {C : Finset Coord} {H : HighComp C} {c : Coord} :
    c ∈ highCompCubes C H ↔
      ∃ hc : c ∈ highCubes C, (configGraph (highCubes C)).connectedComponentMk ⟨c, hc⟩ = H := by
  classical
  simp only [highCompCubes, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨_, hH⟩, rfl⟩
    exact ⟨hx, hH⟩
  · rintro ⟨hc, hH⟩
    exact ⟨⟨c, hc⟩, ⟨Finset.mem_attach _ _, hH⟩, rfl⟩

/-- Vertices of the low-high graph $\mathcal{LH}_\C$: low components (`Sum.inl`) and high
components (`Sum.inr`) (`main.tex:385-386`). -/
abbrev LowHighVertex (C : Finset Coord) := LowComp C ⊕ HighComp C

/-- The set of cubes corresponding to a vertex of $\mathcal{LH}_\C$. -/
noncomputable def lhCubes (C : Finset Coord) : LowHighVertex C → Finset Coord
  | .inl L => lowCompCubes C L
  | .inr H => highCompCubes C H

/-- `lhCubes` on a low component vertex. -/
@[simp]
theorem lhCubes_inl (C : Finset Coord) (L : LowComp C) :
    lhCubes C (.inl L) = lowCompCubes C L := by
  rfl

/-- `lhCubes` on a high component vertex. -/
@[simp]
theorem lhCubes_inr (C : Finset Coord) (H : HighComp C) :
    lhCubes C (.inr H) = highCompCubes C H := by
  rfl

/-- The low-high graph $\mathcal{LH}_\C$ (`main.tex:385-386`). -/
noncomputable def lowHighGraph (C : Finset Coord) : SimpleGraph (LowHighVertex C) where
  Adj u v := u ≠ v ∧ SetsAdj (lhCubes C u) (lhCubes C v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `lowHighGraph C`. -/
theorem lowHighGraph_adj {C : Finset Coord} (u v : LowHighVertex C) :
    (lowHighGraph C).Adj u v ↔ u ≠ v ∧ SetsAdj (lhCubes C u) (lhCubes C v) := by
  rfl

/-- `R` is a valid root of $\mathcal{LH}_\C$: it contains `(0, 0, 0)` whenever `(0, 0, 0) ∈ C`
(`main.tex:450-451`). -/
def IsRoot (C : Finset Coord) (R : LowComp C) : Prop :=
  (0, 0, 0) ∈ C → (0, 0, 0) ∈ lowCompCubes C R

/-- A vertex `u` of $\mathcal{LH}_\C$ is locally furthest from `R` (belongs to $\mathcal{U}$)
if every neighbor of `u` in $\mathcal{LH}_\C$ lies strictly closer to `R` (`main.tex:453-454`). -/
def IsLocallyFurthest (C : Finset Coord) (R : LowComp C) (u : LowHighVertex C) : Prop :=
  ∀ v : LowHighVertex C, (lowHighGraph C).Adj u v →
    (lowHighGraph C).dist (.inl R) v < (lowHighGraph C).dist (.inl R) u

/-- `P` is a clearing pillar for low component `L` (`main.tex:464-465`). -/
def IsClearingSubpillar (C : Finset Coord) (L : LowComp C) (P : Subpillar) : Prop :=
  IsMaxSubpillar (C \ lowCompCubes C L) P ∧
    IsNonCutSet (C \ lowCompCubes C L) P.cubes ∧
    SetsAdj (lowCompCubes C L) P.cubes

/-- `L` is a clear low component relative to root `R` (`main.tex:464`). -/
def IsClearLow (C : Finset Coord) (R L : LowComp C) : Prop :=
  IsConnected (C \ lowCompCubes C L) ∧ L ≠ R ∧ ∃ P : Subpillar, IsClearingSubpillar C L P

/-- A coordinate `c` lies within the axis-aligned bounding box of `C` (`main.tex:504`). -/
def InBoundingBox (C : Finset Coord) (c : Coord) : Prop :=
  (∃ a ∈ C, a.1 ≤ c.1) ∧ (∃ a ∈ C, c.1 ≤ a.1) ∧
  (∃ a ∈ C, a.2.1 ≤ c.2.1) ∧ (∃ a ∈ C, c.2.1 ≤ a.2.1) ∧
  (∃ a ∈ C, a.2.2 ≤ c.2.2) ∧ (∃ a ∈ C, c.2.2 ≤ a.2.2)

/-- The clearing neighborhood $N$ of a clearing pillar `P`: grid cells `c` with `z = 1`
neighboring `P` and lying within the bounding box of `C` (`main.tex:504`). -/
def InClearingNeighborhood (C : Finset Coord) (P : Subpillar) (c : Coord) : Prop :=
  c.2.2 = 1 ∧ c ∉ P.cubes ∧ (∃ p ∈ P.cubes, gridAdj c p) ∧ InBoundingBox C c

/-- Semantic characterization of `InClearingNeighborhood`. -/
theorem inClearingNeighborhood_iff {C : Finset Coord} {P : Subpillar} {c : Coord} :
    InClearingNeighborhood C P c ↔
      c.2.2 = 1 ∧ c ∉ P.cubes ∧ (∃ p ∈ P.cubes, gridAdj c p) ∧ InBoundingBox C c :=
  Iff.rfl

/-! ### Semantic API accessors and characterizations -/

/-- Lift reachability in `configGraph A` to any superset `A ⊆ B`. -/
theorem configGraph_reachable_of_subset {A B : Finset Coord} (hAB : A ⊆ B)
    {u v : Coord} (hu : u ∈ A) (hv : v ∈ A)
    (hr : (configGraph A).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (configGraph B).Reachable ⟨u, hAB hu⟩ ⟨v, hAB hv⟩ :=
  hr.map (SimpleGraph.induceHomOfLE gridGraph (fun _ hx ↦ hAB hx)).toHom

/-- Accessor: extract `SimpleGraph.Connected` from `IsConnected`. -/
theorem IsConnected.connected {S : Finset Coord} (h : IsConnected S) :
    (configGraph S).Connected := h

/-- Accessor: extract `Preconnected` from `IsConnected`. -/
theorem IsConnected.preconnected {S : Finset Coord} (h : IsConnected S) :
    (configGraph S).Preconnected := h.connected.preconnected

/-- Accessor: extract `IsConnected` from `IsValidConfig`. -/
theorem IsValidConfig.connected {C : Finset Coord} (h : IsValidConfig C) : IsConnected C := h.1

/-- Accessor: extract `2 ≤ C.card` from `IsValidConfig`. -/
theorem IsValidConfig.two_le_card {C : Finset Coord} (h : IsValidConfig C) : 2 ≤ C.card := h.2.1

/-- Accessor: extract `IsNonneg` from `IsValidConfig`. -/
theorem IsValidConfig.nonneg {C : Finset Coord} (h : IsValidConfig C) : IsNonneg C := h.2.2

/-- Accessor: extract `P.cubes ⊆ S` from `IsSubpillar`. -/
theorem IsSubpillar.subset {S : Finset Coord} {P : Subpillar} (h : IsSubpillar S P) :
    P.cubes ⊆ S := h

/-- Accessor: extract `P.cubes ⊆ S` from `IsMaxSubpillar`. -/
theorem IsMaxSubpillar.subset {S : Finset Coord} {P : Subpillar} (h : IsMaxSubpillar S P) :
    P.cubes ⊆ S := h.1

/-- Accessor: a pillar is a subpillar. -/
theorem IsMaxSubpillar.isSubpillar {S : Finset Coord} {P : Subpillar} (h : IsMaxSubpillar S P) :
    IsSubpillar S P := h.1

/-- Accessor: `(P.x, P.y, P.zb - 1) ∉ S` for a pillar `P` of `S`. -/
theorem IsMaxSubpillar.notMem_below {S : Finset Coord} {P : Subpillar} (h : IsMaxSubpillar S P) :
    (P.x, P.y, P.zb - 1) ∉ S := h.2.1

/-- Accessor: `(P.x, P.y, P.zt + 1) ∉ S` for a pillar `P` of `S`. -/
theorem IsMaxSubpillar.notMem_above {S : Finset Coord} {P : Subpillar} (h : IsMaxSubpillar S P) :
    (P.x, P.y, P.zt + 1) ∉ S := h.2.2

/-- If `S` is a non-cut set in `C` and `C \ S` is nonempty, then `C \ S` is connected. -/
theorem IsNonCutSet.connected_of_nonempty {C S : Finset Coord}
    (hnc : IsNonCutSet C S) (hne : (C \ S).Nonempty) : IsConnected (C \ S) := by
  rcases hnc with hemp | hconn
  · exact (hne.ne_empty hemp).elim
  · exact hconn

/-- Explicit formula for `Subpillar.head`. -/
@[simp]
theorem Subpillar.head_eq (P : Subpillar) : P.head = (P.x, P.y, P.zt) := by rfl

/-- Membership in `Subpillar.support`. -/
theorem Subpillar.mem_support_iff (P : Subpillar) (c : Coord) :
    c ∈ P.support ↔ c ≠ (P.x, P.y, P.zt) ∧ c ∈ P.cubes := by
  simp [Subpillar.support, Subpillar.head]

/-- Membership in `shove C P x' y'`. -/
theorem mem_shove_iff {C : Finset Coord} {P : Subpillar} {x' y' : ℤ} {c : Coord} :
    c ∈ shove C P x' y' ↔
      (c ∈ C ∧ c ∉ P.cubes) ∨
      (c.1 = x' ∧ c.2.1 = y' ∧ P.zb ≤ c.2.2 ∧ c.2.2 ≤ P.zt - 1) ∨
      c = (P.x, P.y, P.zb) := by
  rcases c with ⟨cx, cy, cz⟩
  simp only [shove, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ((h | ⟨z, ⟨h1, h2⟩, rfl, rfl, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl, h1, h2⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨rfl, rfl, h1, h2⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨cz, ⟨h1, h2⟩, rfl, rfl, rfl⟩)
    · exact Or.inr h

/-- Semantic characterization of `IsTopmostAdjSubpillar`. -/
theorem isTopmostAdjPillar_iff {C : Finset Coord} {P P' : Subpillar} :
    IsTopmostAdjSubpillar C P P' ↔
      IsSideAdjSubpillar C P P' ∧
      ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → Q.x = P'.x → Q.y = P'.y → Q.zt ≤ P'.zt :=
  Iff.rfl

/-- Semantic characterization of `IsBottommostAdjSubpillar`. -/
theorem isBottommostAdjPillar_iff {C : Finset Coord} {P P' : Subpillar} :
    IsBottommostAdjSubpillar C P P' ↔
      IsSideAdjSubpillar C P P' ∧
      ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → Q.x = P'.x → Q.y = P'.y → P'.zb ≤ Q.zb :=
  Iff.rfl

/-- Semantic characterization of `IsLocked`. -/
theorem isLocked_iff {C : Finset Coord} {P : Subpillar} :
    IsLocked C P ↔ ∀ c ∈ C, gridAdj P.head c → c ∈ P.support :=
  Iff.rfl

/-- Semantic characterization of `AppliesA`. -/
theorem appliesA_iff {C : Finset Coord} {P : Subpillar} :
    AppliesA C P ↔ ∃ P' : Subpillar, IsTopmostAdjSubpillar C P P' ∧ P'.zt ≤ P.zt - 2 :=
  Iff.rfl

/-- Semantic characterization of `AppliesB`. -/
theorem appliesB_iff {C : Finset Coord} {P : Subpillar} :
    AppliesB C P ↔ ∃ P' : Subpillar, IsSideAdjSubpillar C P P' ∧
      P.zb < P'.zb ∧ IsNonCutCube C (P.x, P.y, P'.zb - 1) :=
  Iff.rfl

/-- Semantic characterization of `AppliesC`. -/
theorem appliesC_iff {C : Finset Coord} {P : Subpillar} :
    AppliesC C P ↔ (P.x, P.y, P.zb - 1) ∉ C ∧
      ∃ P' : Subpillar, IsSideAdjSubpillar C P P' ∧ P'.zb < P.zb :=
  Iff.rfl

/-- Semantic characterization of `AppliesD`. -/
theorem appliesD_iff {C : Finset Coord} {P : Subpillar} :
    AppliesD C P ↔ (P.x, P.y, P.zb - 1) ∉ C ∧
      ∃ P' : Subpillar, IsBottommostAdjSubpillar C P P' ∧ P.zb = P'.zb ∧ 0 < P.zb :=
  Iff.rfl

/-- Semantic characterization of `AppliesE`. -/
theorem appliesE_iff {C : Finset Coord} {P : Subpillar} :
    AppliesE C P ↔
      (∀ x' y' : ℤ, IsSide P.x P.y x' y' →
        ∀ P₁ P₂ : Subpillar, IsSideAdjSubpillar C P P₁ → IsSideAdjSubpillar C P P₂ →
          P₁.x = x' → P₁.y = y' → P₂.x = x' → P₂.y = y' → P₁ = P₂) ∧
      ∃ P' : Subpillar, IsSideAdjSubpillar C P P' ∧ P.zb < P'.zb ∧
        (∀ Q : Subpillar, IsSideAdjSubpillar C P Q → P.zb < Q.zb → P'.zb ≤ Q.zb) ∧
        ∃ x'' y'' : ℤ, IsSide P.x P.y x'' y'' ∧ (x'', y'') ≠ (P'.x, P'.y) ∧
          (x'', y'', P.zb) ∉ C :=
  Iff.rfl

/-- Semantic characterization of `NoLocalAtoD`. -/
theorem noLocalAtoD_iff {C : Finset Coord} {P : Subpillar} :
    NoLocalAtoD C P ↔ ¬ AppliesA C P ∧ ¬ AppliesB C P ∧ ¬ AppliesC C P ∧ ¬ AppliesD C P :=
  Iff.rfl

/-- Semantic characterization of `NoLocalAtoE`. -/
theorem noLocalAtoE_iff {C : Finset Coord} {P : Subpillar} :
    NoLocalAtoE C P ↔ NoLocalAtoD C P ∧ ¬ AppliesE C P :=
  Iff.rfl

/-- Semantic characterization of `AdmitsAtoE`. -/
theorem admitsAtoE_iff {C : Finset Coord} :
    AdmitsAtoE C ↔ ∃ P : Subpillar, IsSubpillar C P ∧ IsNonCutSet C P.cubes ∧
      (AppliesA C P ∨ AppliesB C P ∨ AppliesC C P ∨ AppliesD C P ∨ AppliesE C P) :=
  Iff.rfl

/-- Semantic characterization of `AppliesFWith`. -/
theorem appliesFWith_iff {pot : Finset Coord → ℤ} {C : Finset Coord} :
    AppliesFWith pot C ↔ ∃ c ∈ highCubes C, ∃ c' : Coord,
      IsMove C c c' ∧ IsNonneg (applyMove C c c') ∧ pot (applyMove C c c') < pot C :=
  Iff.rfl

/-- Semantic characterization of `AppliesF`. -/
theorem appliesF_iff {C : Finset Coord} :
    AppliesF C ↔ AppliesFWith configPotential C :=
  Iff.rfl

/-- Semantic characterization of `AppliesGWith`. -/
theorem appliesGWith_iff {pot : Finset Coord → ℤ} {C L : Finset Coord} :
    AppliesGWith pot C L ↔ ∃ c ∈ L, ∃ c' : Coord,
      IsMove C c c' ∧ IsNonneg (applyMove C c c') ∧ pot (applyMove C c c') < pot C :=
  Iff.rfl

/-- Semantic characterization of `AppliesG`. -/
theorem appliesG_iff {C L : Finset Coord} :
    AppliesG C L ↔ AppliesGWith configPotential C L :=
  Iff.rfl

/-- Semantic characterization of `IsRoot`. -/
theorem isRoot_iff {C : Finset Coord} {R : LowComp C} :
    IsRoot C R ↔ ((0, 0, 0) ∈ C → (0, 0, 0) ∈ lowCompCubes C R) :=
  Iff.rfl

/-- Semantic characterization of `IsLocallyFurthest`. -/
theorem isLocallyFurthest_iff {C : Finset Coord} {R : LowComp C} {u : LowHighVertex C} :
    IsLocallyFurthest C R u ↔
      ∀ v : LowHighVertex C, (lowHighGraph C).Adj u v →
        (lowHighGraph C).dist (.inl R) v < (lowHighGraph C).dist (.inl R) u :=
  Iff.rfl

/-- Semantic characterization of `IsClearingSubpillar`. -/
theorem isClearingPillar_iff {C : Finset Coord} {L : LowComp C} {P : Subpillar} :
    IsClearingSubpillar C L P ↔
      IsMaxSubpillar (C \ lowCompCubes C L) P ∧
      IsNonCutSet (C \ lowCompCubes C L) P.cubes ∧
      SetsAdj (lowCompCubes C L) P.cubes :=
  Iff.rfl

/-- Semantic characterization of `IsClearLow`. -/
theorem isClearLow_iff {C : Finset Coord} {R L : LowComp C} :
    IsClearLow C R L ↔
      IsConnected (C \ lowCompCubes C L) ∧ L ≠ R ∧ ∃ P : Subpillar, IsClearingSubpillar C L P :=
  Iff.rfl

/-- Semantic characterization of `InBoundingBox`. -/
theorem inBoundingBox_iff {C : Finset Coord} {c : Coord} :
    InBoundingBox C c ↔
      (∃ a ∈ C, a.1 ≤ c.1) ∧ (∃ a ∈ C, c.1 ≤ a.1) ∧
      (∃ a ∈ C, a.2.1 ≤ c.2.1) ∧ (∃ a ∈ C, c.2.1 ≤ a.2.1) ∧
      (∃ a ∈ C, a.2.2 ≤ c.2.2) ∧ (∃ a ∈ C, c.2.2 ≤ a.2.2) :=
  Iff.rfl

/-- Formula for `coordSumX`. -/
theorem coordSumX_eq (S : Finset Coord) : coordSumX S = ∑ c ∈ S, c.1 := by rfl

/-- Formula for `coordSumY`. -/
theorem coordSumY_eq (S : Finset Coord) : coordSumY S = ∑ c ∈ S, c.2.1 := by rfl

/-- Formula for `coordSumZ`. -/
theorem coordSumZ_eq (S : Finset Coord) : coordSumZ S = ∑ c ∈ S, c.2.2 := by rfl

/-- Formula for `cubePotential`. -/
theorem cubePotential_eq (c : Coord) :
    cubePotential c = cubeWeight c * (c.1 + 2 * c.2.1 + 4 * c.2.2) := by rfl

/-- Formula for `configPotential`. -/
theorem configPotential_eq (C : Finset Coord) :
    configPotential C = ∑ c ∈ C, cubePotential c := by rfl

/-- Formula for `repairedCubePotential`. -/
theorem repairedCubePotential_eq (c : Coord) :
    repairedCubePotential c = cubeWeight c * (c.1 + 3 * c.2.1 + 9 * c.2.2) := by rfl

/-- Formula for `repairedConfigPotential`. -/
theorem repairedConfigPotential_eq (C : Finset Coord) :
    repairedConfigPotential C = ∑ c ∈ C, repairedCubePotential c := by rfl

/-- Semantic characterization of `IsMoveSeq`. -/
theorem isMoveSeq_iff {m : ℕ} {C C' : Finset Coord} :
    IsMoveSeq m C C' ↔ IsMoveSeqWhere (fun _ _ _ ↦ True) m C C' :=
  Iff.rfl

/-- Semantic characterization of `IsMoveSeqPreserving`. -/
theorem isMoveSeqPreserving_iff {o : Coord} {m : ℕ} {C C' : Finset Coord} :
    IsMoveSeqPreserving o m C C' ↔ IsMoveSeqWhere (fun _ c _ ↦ c ≠ o) m C C' :=
  Iff.rfl

/-- Reflexivity of `IsMoveSeq`. -/
theorem IsMoveSeq.refl (C : Finset Coord) : IsMoveSeq 0 C C :=
  IsMoveSeqWhere.refl C

/-- Prepending a single move to a move sequence. -/
theorem IsMoveSeq.cons {m : ℕ} {C C' : Finset Coord} {c c' : Coord}
    (hm : IsMove C c c') (hrest : IsMoveSeq m (applyMove C c c') C') :
    IsMoveSeq (m + 1) C C' :=
  IsMoveSeqWhere.step hm trivial rfl hrest

/-- Accessor for `IsNonneg`. -/
theorem IsNonneg.mem {C : Finset Coord} (hnn : IsNonneg C) {c : Coord} (hc : c ∈ C) :
    0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2 :=
  hnn c hc

/-- `cubeWeight` depends only on `y` and `z`. -/
theorem cubeWeight_eq_of_yz {c₁ c₂ : Coord} (hy : c₁.2.1 = c₂.2.1) (hz : c₁.2.2 = c₂.2.2) :
    cubeWeight c₁ = cubeWeight c₂ := by
  simp [cubeWeight, hy, hz]

/-- Monotonicity of `cubeWeight` in `(z, y)` on nonnegative `z`. -/
theorem cubeWeight_mono {c₁ c₂ : Coord} (h0 : 0 ≤ c₁.2.2)
    (hz : c₁.2.2 ≤ c₂.2.2) (hyz : c₁.2.2 < c₂.2.2 ∨ c₁.2.1 ≤ c₂.2.1) :
    cubeWeight c₁ ≤ cubeWeight c₂ := by
  unfold cubeWeight
  split_ifs <;> omega

/-- Every cube at `z = 0` has weight at most `3`. -/
theorem cubeWeight_le_three_of_z_eq_zero {c : Coord} (hz : c.2.2 = 0) :
    cubeWeight c ≤ 3 := by
  unfold cubeWeight
  split_ifs <;> omega

/-- Exact formula for `cubeWeight` (for evaluating concrete coordinates). -/
theorem cubeWeight_eval (x y z : ℤ) :
    cubeWeight (x, y, z) =
      if 1 < z then 5 else if z = 1 then 4 else if 1 < y then 3 else if y = 1 then 2 else 1 := by
  rfl

/-- `coordSumZ` change of a single cube replacement `applyMove C c c'`. -/
theorem coordSumZ_applyMove {C : Finset Coord} {c c' : Coord}
    (hc : c ∈ C) (hc' : c' ∉ C) :
    coordSumZ (applyMove C c c') + c.2.2 = coordSumZ C + c'.2.2 := by
  have hnot : c' ∉ C.erase c := fun hm ↦ hc' (Finset.mem_of_mem_erase hm)
  unfold coordSumZ applyMove
  rw [Finset.sum_insert hnot]
  have hsum := Finset.add_sum_erase C (fun d : Coord ↦ d.2.2) hc
  omega

end

end Papers.arxiv_2312_15096
