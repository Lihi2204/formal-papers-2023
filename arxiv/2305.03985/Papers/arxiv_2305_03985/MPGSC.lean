module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.UnitSquares
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Lex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Minimum-Ply Geometric Set Cover Reduction (Lemma 4.1 & Theorem 4.2)

This module formalizes Section 4 (`sec-MPGSC`, `main.tex:850-889`) of Bandyapadhyay, Lochet,
Saurabh, and Xue (`arXiv:2305.03985`):

* `lem_decomp` (**Lemma 4.1**, `main.tex:859-874`): grid decomposition reducing MPGSC for unit
  squares to per-cell minimum-size geometric set cover with a `36`-factor loss in approximation
  ratio.
* `gridCellD`, `cellOfD`, `pointsInCellD`, `objsInCellD`, `cellNbhdD`, `fat_decomp_ply`:
  `d`-dimensional grid decomposition of arbitrary similarly sized fat object classes
  (`IsFatObjectClass α β C`) at any grid side length `s > 0`, using a finite `(α / (d + 1))`-net
  piercing bound.
* `gridMpgscAlg`, `gridMpgscAlg_spec`, and `thm_reduction` (**Theorem 4.2**, `main.tex:879-888`):
  step-counted `TimeM ℕ` reduction using `K^d`-way mod-congruence coloring to bound the sum of
  oracle calls by `K^d * T(n)` for any superadditive `T`, plus `O(n log n)` comparison-based grid
  bucketing via `Cslib.Algorithms.Lean.TimeM.mergeSort`.
* `unitSquares_isFat`, `similarlySizedSquares_isFat`, `unitDisks_isFat`, and
  `similarlySizedDisks_isFat`: verification that unit/similarly sized squares and disks satisfy
  `IsFatObjectClass`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Lemma 4.1: Grid Decomposition for Unit Squares (`main.tex:859-874`) -/

/-- **Lemma 4.1 (`\label{lem-decomp}`, `main.tex:859-874`)**: If for every unit grid cell `cell`,
`Qstar cell ⊆ squaresInCell Q cell` is a `c`-approximation to minimum-size set cover on
`(pointsInCell S cell, squaresInCell Q cell)`, then the union `Z = ⋃_{cell ∈ Cells} Qstar cell`
is a `(36 * c)`-approximation to MPGSC on `(S, Q)`. -/
theorem lem_decomp {S : Finset (Point 2)} {Q : Finset UnitSquare} {c : ℝ} (hc : 0 ≤ c)
    (Qstar : ℤ × ℤ → Finset UnitSquare)
    (hsub : ∀ cell, Qstar cell ⊆ squaresInCell Q cell)
    (hcov : ∀ cell, IsSetCover (pointsInCell S cell) (Qstar cell))
    (happrox : ∀ cell, ((Qstar cell).card : ℝ) ≤
      c * (minSetCoverSize (pointsInCell S cell) (squaresInCell Q cell) : ℝ)) :
    let Cells : Finset (ℤ × ℤ) := by classical exact S.image cellOf
    let Z : Finset UnitSquare := by classical exact Cells.biUnion Qstar
    Z ⊆ Q ∧ IsSetCover S Z ∧ (ply Z : ℝ) ≤ 36 * c * (mpgscOpt S Q : ℝ) := by
  classical
  dsimp only
  set Cells : Finset (ℤ × ℤ) := S.image cellOf
  set Z : Finset UnitSquare := Cells.biUnion Qstar
  have hZQ : Z ⊆ Q := by
    intro q hq
    obtain ⟨cell, _, hqc⟩ := Finset.mem_biUnion.mp hq
    exact (mem_squaresInCell_iff.mp (hsub cell hqc)).1
  have hZcov : IsSetCover S Z := by
    intro p hp
    have hcell : cellOf p ∈ Cells := Finset.mem_image_of_mem cellOf hp
    have hpcell : p ∈ pointsInCell S (cellOf p) := mem_pointsInCell_iff.mpr ⟨hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hcov (cellOf p) p hpcell
    exact ⟨q, Finset.mem_biUnion.mpr ⟨cellOf p, hcell, hq⟩, hpq⟩
  refine ⟨hZQ, hZcov, ?_⟩
  have hQcov : IsSetCover S Q := hZcov.mono_right hZQ
  obtain ⟨Zopt, hZoptQ, hZoptCov, hZoptPly⟩ := exists_mpgscOpt hQcov
  obtain ⟨p, hpPly⟩ := exists_point_pointMemb_eq_ply Z
  have hfilter_sub : Z.filter (fun q ↦ p ∈ q) ⊆ (cellNbhd (cellOf p)).biUnion Qstar := by
    intro q hq
    obtain ⟨hqZ, hpq⟩ := Finset.mem_filter.mp hq
    obtain ⟨cell, _, hqc⟩ := Finset.mem_biUnion.mp hqZ
    have hinter := (mem_squaresInCell_iff.mp (hsub cell hqc)).2
    have hnb : cell ∈ cellNbhd (cellOf p) := unitSquare_inter_gridCell_mem_cellNbhd hpq hinter
    exact Finset.mem_biUnion.mpr ⟨cell, hnb, hqc⟩
  have hne_nbhd : (cellNbhd (cellOf p)).Nonempty :=
    ⟨cellOf p, self_mem_cellNbhd _⟩
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (cellNbhd (cellOf p)) (fun cell ↦ (Qstar cell).card) hne_nbhd
  have hply_le9 : ply Z ≤ 9 * (Qstar c₀).card := by
    calc ply Z = pointMemb p Z := hpPly.symm
      _ = (Z.filter fun q ↦ p ∈ q).card := pointMemb_eq_card_filter p Z
      _ ≤ ((cellNbhd (cellOf p)).biUnion Qstar).card := Finset.card_le_card hfilter_sub
      _ ≤ ∑ cell ∈ cellNbhd (cellOf p), (Qstar cell).card := Finset.card_biUnion_le
      _ ≤ ∑ _cell ∈ cellNbhd (cellOf p), (Qstar c₀).card :=
          Finset.sum_le_sum fun cell hcell ↦ hc₀_max cell hcell
      _ = (cellNbhd (cellOf p)).card * (Qstar c₀).card := by simp
      _ = 9 * (Qstar c₀).card := by rw [card_cellNbhd]
  let Zopt_c : Finset UnitSquare := Zopt.filter fun q ↦ q ∈ squaresInCell Q c₀
  have hZopt_c_sub : Zopt_c ⊆ squaresInCell Q c₀ := fun q hq ↦ (Finset.mem_filter.mp hq).2
  have hZopt_c_cov : IsSetCover (pointsInCell S c₀) Zopt_c := by
    intro x hx
    obtain ⟨hxS, hxc⟩ := mem_pointsInCell_iff.mp hx
    obtain ⟨q, hqZ, hxq⟩ := hZoptCov x hxS
    have hxcell : x ∈ gridCell c₀.1 c₀.2 := hxc ▸ mem_gridCell_cellOf x
    have hqin : q ∈ squaresInCell Q c₀ :=
      mem_squaresInCell_iff.mpr ⟨hZoptQ hqZ, x, hxq, hxcell⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hqZ, hqin⟩, hxq⟩
  have hmin_le : minSetCoverSize (pointsInCell S c₀) (squaresInCell Q c₀) ≤ Zopt_c.card :=
    minSetCoverSize_le hZopt_c_sub hZopt_c_cov
  have hcorner_sub : Zopt_c ⊆
      Finset.univ.biUnion (fun k : Fin 4 ↦ Zopt_c.filter fun q ↦ cellCorner c₀.1 c₀.2 k ∈ q) := by
    intro q hq
    have hinter := (mem_squaresInCell_iff.mp (hZopt_c_sub hq)).2
    have hclosed : ((q : Set (Point 2)) ∩ closedGridCell c₀.1 c₀.2).Nonempty := by
      obtain ⟨x, hxq, hxc⟩ := hinter
      exact ⟨x, hxq, gridCell_subset_closedGridCell c₀.1 c₀.2 hxc⟩
    obtain ⟨k, hk⟩ := unitSquare_contains_corner_of_inter_closedGridCell hclosed
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hq, hk⟩⟩
  have hZopt_c_le4 : Zopt_c.card ≤ 4 * mpgscOpt S Q := by
    calc Zopt_c.card
        ≤ (Finset.univ.biUnion
            (fun k : Fin 4 ↦ Zopt_c.filter fun q ↦ cellCorner c₀.1 c₀.2 k ∈ q)).card :=
          Finset.card_le_card hcorner_sub
      _ ≤ ∑ k : Fin 4, (Zopt_c.filter fun q ↦ cellCorner c₀.1 c₀.2 k ∈ q).card :=
          Finset.card_biUnion_le
      _ = ∑ k : Fin 4, pointMemb (cellCorner c₀.1 c₀.2 k) Zopt_c := by
          simp_rw [pointMemb_eq_card_filter]
      _ ≤ ∑ _k : Fin 4, ply Zopt := Finset.sum_le_sum fun k _ ↦
          (pointMemb_mono (Finset.filter_subset _ _)).trans (pointMemb_le_ply _ Zopt)
      _ = 4 * mpgscOpt S Q := by simp [hZoptPly]
  have h1 : (ply Z : ℝ) ≤ 9 * ((Qstar c₀).card : ℝ) := by exact_mod_cast hply_le9
  have h2 : ((Qstar c₀).card : ℝ) ≤
      c * (minSetCoverSize (pointsInCell S c₀) (squaresInCell Q c₀) : ℝ) := happrox c₀
  have h3 : (minSetCoverSize (pointsInCell S c₀) (squaresInCell Q c₀) : ℝ) ≤ (Zopt_c.card : ℝ) :=
    by exact_mod_cast hmin_le
  have h4 : (Zopt_c.card : ℝ) ≤ 4 * (mpgscOpt S Q : ℝ) := by exact_mod_cast hZopt_c_le4
  have h23 : ((Qstar c₀).card : ℝ) ≤ c * (4 * (mpgscOpt S Q : ℝ)) :=
    h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) hc)
  linarith

/-! ### `d`-Dimensional Grid and Fat-Object Decomposition (`main.tex:876-888`) -/

/-- Half-open `d`-dimensional grid cell `∏ i, [c i * s, (c i + 1) * s)` of side length `s`. -/
@[expose] def gridCellD {d : ℕ} (s : ℝ) (c : Fin d → ℤ) : Set (Point d) :=
  { p : Point d | ∀ i : Fin d, (c i : ℝ) * s ≤ p i ∧ p i < ((c i : ℝ) + 1) * s }

/-- The unique `d`-dimensional grid cell index `i ↦ ⌊p i / s⌋` containing `p` (for `s > 0`). -/
noncomputable def cellOfD {d : ℕ} (s : ℝ) (p : Point d) : Fin d → ℤ :=
  fun i ↦ ⌊p i / s⌋

theorem mem_gridCellD_cellOfD {d : ℕ} {s : ℝ} (hs : 0 < s) (p : Point d) :
    p ∈ gridCellD s (cellOfD s p) := by
  intro i
  have h1 : (⌊p i / s⌋ : ℝ) ≤ p i / s := Int.floor_le (p i / s)
  have h2 : p i / s < (⌊p i / s⌋ : ℝ) + 1 := Int.lt_floor_add_one (p i / s)
  exact ⟨(le_div_iff₀ hs).mp h1, (div_lt_iff₀ hs).mp h2⟩

theorem cellOfD_eq_of_mem_gridCellD {d : ℕ} {s : ℝ} (hs : 0 < s) {p : Point d}
    {c : Fin d → ℤ} (h : p ∈ gridCellD s c) :
    cellOfD s p = c := by
  funext i
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hs).mpr (h i).1, (div_lt_iff₀ hs).mpr (h i).2⟩

/-- Points of `S` in `d`-dimensional grid cell `c` of side `s`. -/
noncomputable def pointsInCellD {d : ℕ} (s : ℝ) (S : Finset (Point d)) (c : Fin d → ℤ) :
    Finset (Point d) := by
  classical exact S.filter fun p ↦ cellOfD s p = c

/-- Objects of `R` intersecting `d`-dimensional grid cell `c` of side `s`. -/
noncomputable def objsInCellD {d : ℕ} {Obj : Type} [SetLike Obj (Point d)] (s : ℝ)
    (R : Finset Obj) (c : Fin d → ℤ) : Finset Obj := by
  classical exact R.filter fun r ↦ ((r : Set (Point d)) ∩ gridCellD s c).Nonempty

theorem mem_pointsInCellD_iff {d : ℕ} {s : ℝ} {S : Finset (Point d)} {c : Fin d → ℤ}
    {p : Point d} : p ∈ pointsInCellD s S c ↔ p ∈ S ∧ cellOfD s p = c := by
  classical simp [pointsInCellD]

theorem mem_objsInCellD_iff {d : ℕ} {Obj : Type} [SetLike Obj (Point d)] {s : ℝ}
    {R : Finset Obj} {c : Fin d → ℤ} {r : Obj} :
    r ∈ objsInCellD s R c ↔ r ∈ R ∧ ((r : Set (Point d)) ∩ gridCellD s c).Nonempty := by
  classical simp [objsInCellD]

/-- The `(2B + 1)^d` neighborhood of `d`-dimensional grid cells centered at `c`. -/
def cellNbhdD {d : ℕ} (B : ℕ) (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Icc (c i - (B : ℤ)) (c i + (B : ℤ))

theorem mem_cellNbhdD_iff {d : ℕ} {B : ℕ} {c c' : Fin d → ℤ} :
    c' ∈ cellNbhdD B c ↔ ∀ i : Fin d, c i - (B : ℤ) ≤ c' i ∧ c' i ≤ c i + (B : ℤ) := by
  simp [cellNbhdD, Fintype.mem_piFinset, Finset.mem_Icc]

theorem self_mem_cellNbhdD {d : ℕ} (B : ℕ) (c : Fin d → ℤ) : c ∈ cellNbhdD B c :=
  mem_cellNbhdD_iff.mpr fun _ ↦ ⟨by omega, by omega⟩

theorem card_cellNbhdD {d : ℕ} (B : ℕ) (c : Fin d → ℤ) :
    (cellNbhdD B c).card = (2 * B + 1) ^ d := by
  simp only [cellNbhdD, Fintype.card_piFinset, Int.card_Icc]
  have h1 : ∀ i : Fin d, (c i + (B : ℤ) + 1 - (c i - (B : ℤ))).toNat = 2 * B + 1 := fun _ ↦ by
    omega
  simp [h1]

/-- Coordinatewise distance bound from Euclidean distance in `Point d`. -/
theorem abs_sub_le_dist_point {d : ℕ} (p q : Point d) (i : Fin d) :
    |p i - q i| ≤ dist p q := by
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) i

/-- Euclidean distance bound from a uniform coordinatewise bound `δ ≥ 0` on `Point d`. -/
theorem dist_le_of_forall_abs_sub_le {d : ℕ} {p q : Point d} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i : Fin d, |p i - q i| ≤ δ) :
    dist p q ≤ ((d : ℝ) + 1) * δ := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖(p - q) i‖ ^ 2 ≤ (((d : ℝ) + 1) * δ) ^ 2 := by
    calc ∑ i : Fin d, ‖(p - q) i‖ ^ 2
        ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : ‖(p - q) i‖ ≤ δ := by simpa [Real.norm_eq_abs] using h i
          nlinarith [norm_nonneg ((p - q) i)]
      _ = (d : ℝ) * δ ^ 2 := by simp
      _ ≤ ((d : ℝ) + 1) ^ 2 * δ ^ 2 := by
          have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
            have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith
          exact mul_le_mul_of_nonneg_right hd (sq_nonneg δ)
      _ = (((d : ℝ) + 1) * δ) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Two points in the same object from a fat class with outer radius `β` are at distance `≤ 2β`. -/
theorem fat_dist_le_two_beta {d : ℕ} {α β : ℝ} {C : Set (Set (Point d))}
    (hfat : IsFatObjectClass α β C) {S₀ : Set (Point d)} (hS : S₀ ∈ C)
    {p q : Point d} (hp : p ∈ S₀) (hq : q ∈ S₀) :
    dist p q ≤ 2 * β := by
  obtain ⟨_, ⟨c₂, hc₂⟩⟩ := hfat.2.2 S₀ hS
  have hp2 : dist p c₂ ≤ β := Metric.mem_closedBall.mp (hc₂ hp)
  have hq2 : dist q c₂ ≤ β := Metric.mem_closedBall.mp (hc₂ hq)
  calc dist p q ≤ dist p c₂ + dist c₂ q := dist_triangle p c₂ q
    _ = dist p c₂ + dist q c₂ := by rw [dist_comm c₂ q]
    _ ≤ 2 * β := by linarith

/-- Neighborhood radius in cells for two points within distance `D`. -/
theorem cell_mem_cellNbhdD_of_dist_le {d : ℕ} {s D : ℝ} (hs : 0 < s)
    {p x : Point d} {c : Fin d → ℤ} (hdist : dist x p ≤ D) (hx : x ∈ gridCellD s c) :
    c ∈ cellNbhdD (Nat.ceil (D / s) + 1) (cellOfD s p) := by
  rw [mem_cellNbhdD_iff]
  intro i
  have hpi := mem_gridCellD_cellOfD hs p i
  have hxi := hx i
  have hcoord : |x i - p i| ≤ D := (abs_sub_le_dist_point x p i).trans hdist
  rw [abs_le] at hcoord
  set B : ℕ := Nat.ceil (D / s) + 1
  have hDs : D / s ≤ (Nat.ceil (D / s) : ℝ) := Nat.le_ceil (D / s)
  have hBs : D < (B : ℝ) * s := by
    have h1 : D / s < (B : ℝ) := by
      have : (B : ℝ) = (Nat.ceil (D / s) : ℝ) + 1 := by simp [B]
      linarith
    exact (div_lt_iff₀ hs).mp h1
  constructor
  · have hlt2 : ((cellOfD s p i - (B : ℤ) : ℤ) : ℝ) * s < ((c i : ℝ) + 1) * s := by
      have hcast : ((cellOfD s p i - (B : ℤ) : ℤ) : ℝ) = (cellOfD s p i : ℝ) - (B : ℝ) := by
        push_cast; ring
      rw [hcast]
      nlinarith [hpi.1, hxi.2, hcoord.1, hBs]
    have hlt2' : ((cellOfD s p i - (B : ℤ) : ℤ) : ℝ) < (c i : ℝ) + 1 :=
      lt_of_mul_lt_mul_right hlt2 hs.le
    have hint2 : cellOfD s p i - (B : ℤ) < c i + 1 := by exact_mod_cast hlt2'
    omega
  · have hlt2 : (c i : ℝ) * s < ((cellOfD s p i + (B : ℤ) + 1 : ℤ) : ℝ) * s := by
      have hcast : ((cellOfD s p i + (B : ℤ) + 1 : ℤ) : ℝ) =
          (cellOfD s p i : ℝ) + (B : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith [hpi.2, hxi.1, hcoord.2, hBs]
    have hlt2' : (c i : ℝ) < ((cellOfD s p i + (B : ℤ) + 1 : ℤ) : ℝ) :=
      lt_of_mul_lt_mul_right hlt2 hs.le
    have hint2 : c i < cellOfD s p i + (B : ℤ) + 1 := by exact_mod_cast hlt2'
    omega

/-- Finite piercing net radius around cell `c` for fat objects with parameters `(α, β)` and cell
side `s`: every fat object intersecting `gridCellD s c` contains a grid point of mesh
`δ = α / (d + 1)` inside `[-L, L]^d` relative to `c * s`. -/
@[expose] noncomputable def fatNetRadius (d : ℕ) (α β s : ℝ) : ℕ :=
  Nat.ceil ((s + 2 * β) / (α / ((d : ℝ) + 1))) + 1

/-- Finite piercing net index set for `d`-dimensional fat objects intersecting a grid cell. -/
noncomputable def fatNetBox (d : ℕ) (α β s : ℝ) : Finset (Fin d → ℤ) :=
  cellNbhdD (fatNetRadius d α β s) (fun _ ↦ 0)

/-- The concrete point in `ℝ^d` corresponding to net index `k` relative to cell `c`. -/
noncomputable def fatNetPoint {d : ℕ} (α s : ℝ) (c k : Fin d → ℤ) : Point d :=
  WithLp.toLp 2 (fun i : Fin d ↦ (c i : ℝ) * s + (k i : ℝ) * (α / ((d : ℝ) + 1)))

theorem fat_pierce_gridCellD {d : ℕ} {α β s : ℝ} {C : Set (Set (Point d))}
    (hfat : IsFatObjectClass α β C) (hs : 0 < s)
    {S₀ : Set (Point d)} (hS : S₀ ∈ C) {c : Fin d → ℤ}
    (hinter : (S₀ ∩ gridCellD s c).Nonempty) :
    ∃ k ∈ fatNetBox d α β s, fatNetPoint α s c k ∈ S₀ := by
  obtain ⟨x, hxS, hxc⟩ := hinter
  obtain ⟨hα, hβ, hball⟩ := hfat
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hball S₀ hS
  have hc1S : c₁ ∈ S₀ := hc₁ (Metric.mem_closedBall_self hα.le)
  have hdist : dist c₁ x ≤ 2 * β :=
    fat_dist_le_two_beta ⟨hα, hβ, hball⟩ hS hc1S hxS
  set δ : ℝ := α / ((d : ℝ) + 1)
  have hδ : 0 < δ := div_pos hα (by positivity)
  let k : Fin d → ℤ := fun i ↦ ⌊(c₁ i - (c i : ℝ) * s) / δ⌋
  have hk_mem : k ∈ fatNetBox d α β s := by
    rw [fatNetBox, mem_cellNbhdD_iff]
    intro i
    have hci := hxc i
    have hcoord : |c₁ i - x i| ≤ 2 * β := (abs_sub_le_dist_point c₁ x i).trans hdist
    rw [abs_le] at hcoord
    have hlo : -(s + 2 * β) ≤ c₁ i - (c i : ℝ) * s := by linarith [hci.1, hcoord.1]
    have hhi : c₁ i - (c i : ℝ) * s ≤ s + 2 * β := by linarith [hci.2, hcoord.2]
    set L : ℕ := fatNetRadius d α β s
    have hL_ge : (s + 2 * β) / δ + 1 ≤ (L : ℝ) := by
      have h1 : (s + 2 * β) / δ ≤ (Nat.ceil ((s + 2 * β) / δ) : ℝ) := Nat.le_ceil _
      have h2 : (L : ℝ) = (Nat.ceil ((s + 2 * β) / δ) : ℝ) + 1 := by
        simp [L, fatNetRadius, δ]
      linarith
    have hdiv_lo : -((L : ℝ) - 1) ≤ (c₁ i - (c i : ℝ) * s) / δ := by
      have : -(s + 2 * β) / δ ≤ (c₁ i - (c i : ℝ) * s) / δ :=
        div_le_div_of_nonneg_right hlo hδ.le
      rw [neg_div] at this
      linarith
    have hdiv_hi : (c₁ i - (c i : ℝ) * s) / δ ≤ (L : ℝ) - 1 := by
      have : (c₁ i - (c i : ℝ) * s) / δ ≤ (s + 2 * β) / δ :=
        div_le_div_of_nonneg_right hhi hδ.le
      linarith
    have hfl1 : ((k i : ℤ) : ℝ) ≤ (c₁ i - (c i : ℝ) * s) / δ := Int.floor_le _
    have hfl2 : (c₁ i - (c i : ℝ) * s) / δ < ((k i : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hleft : (0 - (L : ℤ) : ℤ) ≤ k i := by
      have hr : (-(L : ℤ) : ℝ) < ((k i : ℤ) : ℝ) + 1 := by push_cast; linarith
      have hi : -(L : ℤ) < k i + 1 := by exact_mod_cast hr
      omega
    have hright : k i ≤ 0 + (L : ℤ) := by
      have hr : ((k i : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by push_cast; linarith
      have hi : k i < (L : ℤ) := by exact_mod_cast hr
      omega
    exact ⟨hleft, hright⟩
  refine ⟨k, hk_mem, hc₁ (Metric.mem_closedBall.mpr ?_)⟩
  have hcoord : ∀ i : Fin d, |fatNetPoint α s c k i - c₁ i| ≤ δ := fun i ↦ by
    have hfl1 : (k i : ℝ) * δ ≤ c₁ i - (c i : ℝ) * s := (le_div_iff₀ hδ).mp (Int.floor_le _)
    have hfl2 : c₁ i - (c i : ℝ) * s < ((k i : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)
    have heq : fatNetPoint α s c k i = (c i : ℝ) * s + (k i : ℝ) * δ := rfl
    rw [heq, abs_le]
    constructor <;> linarith
  have hd_le := dist_le_of_forall_abs_sub_le hδ.le hcoord
  have hmul : ((d : ℝ) + 1) * δ = α := by
    dsimp only [δ]
    have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
  linarith

/-- Explicit constant approximation loss factor of the `d`-dimensional grid decomposition for
similarly sized fat objects with radii `(α, β)` and cell side `s`. -/
@[expose] noncomputable def fatApproxFactor (d : ℕ) (α β s : ℝ) : ℕ :=
  (2 * (Nat.ceil (2 * β / s) + 1) + 1) ^ d * (2 * fatNetRadius d α β s + 1) ^ d

/-- General `d`-dimensional grid decomposition theorem for similarly sized fat objects
(`main.tex:876-886`): combining per-cell `c`-approximate minimum-size set covers yields a
`(fatApproxFactor d α β s * c)`-approximate MPGSC solution. -/
theorem fat_decomp_ply {d : ℕ} {Obj : Type} [SetLike Obj (Point d)]
    {α β s c : ℝ} {C : Set (Set (Point d))}
    (hfat : IsFatObjectClass α β C) (hs : 0 < s) (hc : 0 ≤ c)
    {S : Finset (Point d)} {R : Finset Obj}
    (hRC : ∀ r ∈ R, (r : Set (Point d)) ∈ C)
    (Rstar : (Fin d → ℤ) → Finset Obj)
    (hsub : ∀ cell, Rstar cell ⊆ objsInCellD s R cell)
    (hcov : ∀ cell, IsSetCover (pointsInCellD s S cell) (Rstar cell))
    (happrox : ∀ cell, ((Rstar cell).card : ℝ) ≤
      c * (minSetCoverSize (pointsInCellD s S cell) (objsInCellD s R cell) : ℝ)) :
    let Cells : Finset (Fin d → ℤ) := by classical exact S.image (cellOfD s)
    let Z : Finset Obj := by classical exact Cells.biUnion Rstar
    Z ⊆ R ∧ IsSetCover S Z ∧
      (ply Z : ℝ) ≤ (fatApproxFactor d α β s : ℝ) * c * (mpgscOpt S R : ℝ) := by
  classical
  dsimp only
  set Cells : Finset (Fin d → ℤ) := S.image (cellOfD s)
  set Z : Finset Obj := Cells.biUnion Rstar
  have hZR : Z ⊆ R := by
    intro r hr
    obtain ⟨cell, _, hrc⟩ := Finset.mem_biUnion.mp hr
    exact (mem_objsInCellD_iff.mp (hsub cell hrc)).1
  have hZcov : IsSetCover S Z := by
    intro p hp
    have hcell : cellOfD s p ∈ Cells := Finset.mem_image_of_mem (cellOfD s) hp
    have hpcell : p ∈ pointsInCellD s S (cellOfD s p) := mem_pointsInCellD_iff.mpr ⟨hp, rfl⟩
    obtain ⟨r, hr, hpr⟩ := hcov (cellOfD s p) p hpcell
    exact ⟨r, Finset.mem_biUnion.mpr ⟨cellOfD s p, hcell, hr⟩, hpr⟩
  refine ⟨hZR, hZcov, ?_⟩
  have hRcov : IsSetCover S R := hZcov.mono_right hZR
  obtain ⟨Zopt, hZoptR, hZoptCov, hZoptPly⟩ := exists_mpgscOpt hRcov
  obtain ⟨p, hpPly⟩ := exists_point_pointMemb_eq_ply Z
  set B : ℕ := Nat.ceil (2 * β / s) + 1
  have hfilter_sub : Z.filter (fun r ↦ p ∈ r) ⊆ (cellNbhdD B (cellOfD s p)).biUnion Rstar := by
    intro r hr
    obtain ⟨hrZ, hpr⟩ := Finset.mem_filter.mp hr
    obtain ⟨cell, _, hrc⟩ := Finset.mem_biUnion.mp hrZ
    obtain ⟨hrR, x, hxr, hxc⟩ := mem_objsInCellD_iff.mp (hsub cell hrc)
    have hdist : dist x p ≤ 2 * β := fat_dist_le_two_beta hfat (hRC r hrR) hxr hpr
    have hnb : cell ∈ cellNbhdD B (cellOfD s p) :=
      cell_mem_cellNbhdD_of_dist_le hs hdist hxc
    exact Finset.mem_biUnion.mpr ⟨cell, hnb, hrc⟩
  have hne_nbhd : (cellNbhdD B (cellOfD s p)).Nonempty :=
    ⟨cellOfD s p, self_mem_cellNbhdD B (cellOfD s p)⟩
  obtain ⟨c₀, _, hc₀_max⟩ :=
    Finset.exists_max_image (cellNbhdD B (cellOfD s p)) (fun cell ↦ (Rstar cell).card) hne_nbhd
  have hply_le : ply Z ≤ (2 * B + 1) ^ d * (Rstar c₀).card := by
    calc ply Z = pointMemb p Z := hpPly.symm
      _ = (Z.filter fun r ↦ p ∈ r).card := pointMemb_eq_card_filter p Z
      _ ≤ ((cellNbhdD B (cellOfD s p)).biUnion Rstar).card := Finset.card_le_card hfilter_sub
      _ ≤ ∑ cell ∈ cellNbhdD B (cellOfD s p), (Rstar cell).card := Finset.card_biUnion_le
      _ ≤ ∑ _cell ∈ cellNbhdD B (cellOfD s p), (Rstar c₀).card :=
          Finset.sum_le_sum fun cell hcell ↦ hc₀_max cell hcell
      _ = (cellNbhdD B (cellOfD s p)).card * (Rstar c₀).card := by simp
      _ = (2 * B + 1) ^ d * (Rstar c₀).card := by rw [card_cellNbhdD]
  let Zopt_c : Finset Obj := Zopt.filter fun r ↦ r ∈ objsInCellD s R c₀
  have hZopt_c_sub : Zopt_c ⊆ objsInCellD s R c₀ := fun r hr ↦ (Finset.mem_filter.mp hr).2
  have hZopt_c_cov : IsSetCover (pointsInCellD s S c₀) Zopt_c := by
    intro x hx
    obtain ⟨hxS, hxc⟩ := mem_pointsInCellD_iff.mp hx
    obtain ⟨r, hrZ, hxr⟩ := hZoptCov x hxS
    have hxcell : x ∈ gridCellD s c₀ := hxc ▸ mem_gridCellD_cellOfD hs x
    have hrin : r ∈ objsInCellD s R c₀ :=
      mem_objsInCellD_iff.mpr ⟨hZoptR hrZ, x, hxr, hxcell⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hrZ, hrin⟩, hxr⟩
  have hmin_le : minSetCoverSize (pointsInCellD s S c₀) (objsInCellD s R c₀) ≤ Zopt_c.card :=
    minSetCoverSize_le hZopt_c_sub hZopt_c_cov
  have hpierce_sub : Zopt_c ⊆
      (fatNetBox d α β s).biUnion (fun k ↦ Zopt_c.filter fun r ↦ fatNetPoint α s c₀ k ∈ r) := by
    intro r hr
    obtain ⟨hrR, hinter⟩ := mem_objsInCellD_iff.mp (hZopt_c_sub hr)
    obtain ⟨k, hk, hkr⟩ := fat_pierce_gridCellD hfat hs (hRC r hrR) hinter
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hr, hkr⟩⟩
  have hZopt_c_le : Zopt_c.card ≤ (2 * fatNetRadius d α β s + 1) ^ d * mpgscOpt S R := by
    calc Zopt_c.card
        ≤ ((fatNetBox d α β s).biUnion
            (fun k ↦ Zopt_c.filter fun r ↦ fatNetPoint α s c₀ k ∈ r)).card :=
          Finset.card_le_card hpierce_sub
      _ ≤ ∑ k ∈ fatNetBox d α β s, (Zopt_c.filter fun r ↦ fatNetPoint α s c₀ k ∈ r).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ fatNetBox d α β s, pointMemb (fatNetPoint α s c₀ k) Zopt_c := by
          simp_rw [pointMemb_eq_card_filter]
      _ ≤ ∑ _k ∈ fatNetBox d α β s, ply Zopt := Finset.sum_le_sum fun k _ ↦
          (pointMemb_mono (Finset.filter_subset _ _)).trans (pointMemb_le_ply _ Zopt)
      _ = (fatNetBox d α β s).card * mpgscOpt S R := by simp [hZoptPly]
      _ = (2 * fatNetRadius d α β s + 1) ^ d * mpgscOpt S R := by
          rw [fatNetBox, card_cellNbhdD]
  have h1 : (ply Z : ℝ) ≤ ((2 * B + 1) ^ d : ℕ) * ((Rstar c₀).card : ℝ) := by
    exact_mod_cast hply_le
  have h2 : ((Rstar c₀).card : ℝ) ≤
      c * (minSetCoverSize (pointsInCellD s S c₀) (objsInCellD s R c₀) : ℝ) := happrox c₀
  have h3 : (minSetCoverSize (pointsInCellD s S c₀) (objsInCellD s R c₀) : ℝ) ≤
      (Zopt_c.card : ℝ) := by exact_mod_cast hmin_le
  have h4 : (Zopt_c.card : ℝ) ≤
      ((2 * fatNetRadius d α β s + 1) ^ d : ℕ) * (mpgscOpt S R : ℝ) := by
    exact_mod_cast hZopt_c_le
  have h23 : ((Rstar c₀).card : ℝ) ≤
      c * (((2 * fatNetRadius d α β s + 1) ^ d : ℕ) * (mpgscOpt S R : ℝ)) :=
    h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) hc)
  have hmul : (ply Z : ℝ) ≤ ((2 * B + 1) ^ d : ℕ) *
      (c * (((2 * fatNetRadius d α β s + 1) ^ d : ℕ) * (mpgscOpt S R : ℝ))) :=
    h1.trans (mul_le_mul_of_nonneg_left h23 (Nat.cast_nonneg _))
  have hfac : (fatApproxFactor d α β s : ℝ) =
      ((2 * B + 1) ^ d : ℕ) * ((2 * fatNetRadius d α β s + 1) ^ d : ℕ) := by
    simp [fatApproxFactor, B]
  rw [hfac]
  calc (ply Z : ℝ)
      ≤ ((2 * B + 1) ^ d : ℕ) *
          (c * (((2 * fatNetRadius d α β s + 1) ^ d : ℕ) * (mpgscOpt S R : ℝ))) := hmul
    _ = ((2 * B + 1) ^ d : ℕ) * ((2 * fatNetRadius d α β s + 1) ^ d : ℕ) * c *
          (mpgscOpt S R : ℝ) := by ring

/-! ### Step-Counted Grid Bucketing & Congruence Coloring (Theorem 4.2) -/

/-- Auxiliary linear-time grouping pass over a key-sorted tagged list. -/
private noncomputable def timeGroupSortedAux {d : ℕ} {Obj : Type}
    (curKey : Fin d → ℤ) (curS : List (Point d)) (curR : List Obj) :
    List ((Fin d → ℤ) × (Point d ⊕ Obj)) →
    TimeM ℕ (List ((Fin d → ℤ) × List (Point d) × List Obj))
  | [] => tickRet [(curKey, curS, curR)]
  | (k, v) :: rest => by
    classical
    exact if k = curKey then do
      TimeM.tick 1
      match v with
      | Sum.inl p => timeGroupSortedAux curKey (p :: curS) curR rest
      | Sum.inr r => timeGroupSortedAux curKey curS (r :: curR) rest
    else do
      let tail ← match v with
        | Sum.inl p => timeGroupSortedAux k [p] [] rest
        | Sum.inr r => timeGroupSortedAux k [] [r] rest
      TimeM.tick 1
      return (curKey, curS, curR) :: tail

/-- Group a key-sorted tagged list into distinct cell buckets in `O(N)` steps. -/
noncomputable def timeGroupSorted {d : ℕ} {Obj : Type} :
    List ((Fin d → ℤ) × (Point d ⊕ Obj)) →
    TimeM ℕ (List ((Fin d → ℤ) × List (Point d) × List Obj))
  | [] => tickRet []
  | (k, Sum.inl p) :: rest => do
    TimeM.tick 1
    timeGroupSortedAux k [p] [] rest
  | (k, Sum.inr r) :: rest => do
    TimeM.tick 1
    timeGroupSortedAux k [] [r] rest

private theorem timeGroupSortedAux_spec {d : ℕ} {Obj : Type}
    (curKey : Fin d → ℤ) (curS : List (Point d)) (curR : List Obj)
    (rest : List ((Fin d → ℤ) × (Point d ⊕ Obj)))
    (hge : ∀ x ∈ rest, List.ofFn curKey ≤ List.ofFn x.1)
    (hsort : rest.Pairwise (fun a b ↦ List.ofFn a.1 ≤ List.ofFn b.1)) :
    let res := (timeGroupSortedAux curKey curS curR rest).ret
    (res.map Prod.fst).Nodup ∧
    (∀ g ∈ res, List.ofFn curKey ≤ List.ofFn g.1) ∧
    (∀ c p, (∃ g ∈ res, g.1 = c ∧ p ∈ g.2.1) ↔ (c = curKey ∧ p ∈ curS) ∨ (c, Sum.inl p) ∈ rest) ∧
    (∀ c r, (∃ g ∈ res, g.1 = c ∧ r ∈ g.2.2) ↔ (c = curKey ∧ r ∈ curR) ∨ (c, Sum.inr r) ∈ rest) ∧
    (∀ (P : (Fin d → ℤ) → Bool),
      ((res.filter fun g ↦ P g.1).map fun g ↦ g.2.1.length + g.2.2.length).sum =
      (if P curKey then curS.length + curR.length else 0) +
        (rest.filter fun x ↦ P x.1).length) ∧
    res.length ≤ rest.length + 1 ∧
    (timeGroupSortedAux curKey curS curR rest).time ≤ rest.length + 1 := by
  classical
  induction rest generalizing curKey curS curR with
  | nil =>
    refine ⟨by simp [timeGroupSortedAux], fun g hg ↦ ?_, fun c p ↦ ?_, fun c r ↦ ?_,
      fun P ↦ ?_, by simp [timeGroupSortedAux], by simp [timeGroupSortedAux]⟩
    · simp only [timeGroupSortedAux, ret_tickRet, List.mem_singleton] at hg; subst hg; exact le_rfl
    · simp [timeGroupSortedAux, eq_comm]
    · simp [timeGroupSortedAux, eq_comm]
    · simp only [timeGroupSortedAux, ret_tickRet, List.filter_cons, List.filter_nil,
        List.length_nil, add_zero]
      cases P curKey <;> simp
  | cons hd tail ih =>
    rcases hd with ⟨k, v⟩
    have hsort_tail : tail.Pairwise (fun a b ↦ List.ofFn a.1 ≤ List.ofFn b.1) :=
      (List.pairwise_cons.mp hsort).2
    have hge_k : ∀ x ∈ tail, List.ofFn k ≤ List.ofFn x.1 := (List.pairwise_cons.mp hsort).1
    have hck : List.ofFn curKey ≤ List.ofFn k := hge (k, v) (List.mem_cons_self ..)
    by_cases hkeq : k = curKey
    · subst hkeq
      cases v with
      | inl p0 =>
        have hih := ih k (p0 :: curS) curR hge_k hsort_tail
        simp only [timeGroupSortedAux, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          TimeM.time_tick, List.length_cons]
        refine ⟨hih.1, hih.2.1, fun c p ↦ ?_, fun c r ↦ ?_, fun P ↦ ?_,
          by omega, by omega⟩
        · rw [hih.2.2.1]
          simp only [List.mem_cons, Prod.mk.injEq, Sum.inl.injEq]
          tauto
        · rw [hih.2.2.2.1]
          simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or]
        · rw [hih.2.2.2.2.1 P]
          simp only [List.filter_cons, List.length_cons]
          cases P k <;> simp; omega
      | inr r0 =>
        have hih := ih k curS (r0 :: curR) hge_k hsort_tail
        simp only [timeGroupSortedAux, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          TimeM.time_tick, List.length_cons]
        refine ⟨hih.1, hih.2.1, fun c p ↦ ?_, fun c r ↦ ?_, fun P ↦ ?_,
          by omega, by omega⟩
        · rw [hih.2.2.1]
          simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or]
        · rw [hih.2.2.2.1]
          simp only [List.mem_cons, Prod.mk.injEq, Sum.inr.injEq]
          tauto
        · rw [hih.2.2.2.2.1 P]
          simp only [List.filter_cons, List.length_cons]
          cases P k <;> simp; omega
    · have hck_lt : List.ofFn curKey < List.ofFn k :=
        lt_of_le_of_ne hck fun h ↦ hkeq (List.ofFn_injective h.symm)
      cases v with
      | inl p0 =>
        have hih := ih k [p0] [] hge_k hsort_tail
        simp only [timeGroupSortedAux, hkeq, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.map_cons, List.nodup_cons,
          List.mem_map, List.mem_cons, List.length_cons]
        refine ⟨⟨fun ⟨g, hg, hgk⟩ ↦ ?_, hih.1⟩, fun g hg ↦ ?_, fun c p ↦ ?_, fun c r ↦ ?_,
          fun P ↦ ?_, by omega, by omega⟩
        · have := hih.2.1 g hg
          rw [hgk] at this
          exact not_lt_of_ge this hck_lt
        · rcases hg with rfl | hg
          · exact le_rfl
          · exact hck.trans (hih.2.1 g hg)
        · constructor
          · rintro ⟨g, rfl | hg, hgc, hpg⟩
            · exact Or.inl ⟨hgc.symm, hpg⟩
            · have := (hih.2.2.1 c p).mp ⟨g, hg, hgc, hpg⟩
              simp only [List.mem_singleton] at this
              rcases this with ⟨rfl, rfl⟩ | hmem
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hmem)
          · rintro (⟨hc, hp⟩ | hmem)
            · exact ⟨(curKey, curS, curR), Or.inl rfl, hc.symm, hp⟩
            · have hin : (c = k ∧ p ∈ [p0]) ∨ (c, Sum.inl p) ∈ tail := by
                rcases hmem with hEq | htl
                · simp only [Prod.mk.injEq, Sum.inl.injEq] at hEq
                  exact Or.inl ⟨hEq.1, by simp [hEq.2]⟩
                · exact Or.inr htl
              obtain ⟨g, hg, hgc, hpg⟩ := (hih.2.2.1 c p).mpr hin
              exact ⟨g, Or.inr hg, hgc, hpg⟩
        · constructor
          · rintro ⟨g, rfl | hg, hgc, hrg⟩
            · exact Or.inl ⟨hgc.symm, hrg⟩
            · have := (hih.2.2.2.1 c r).mp ⟨g, hg, hgc, hrg⟩
              simp only [List.not_mem_nil, and_false, false_or] at this
              exact Or.inr (Or.inr this)
          · rintro (⟨hc, hr⟩ | hmem)
            · exact ⟨(curKey, curS, curR), Or.inl rfl, hc.symm, hr⟩
            · rcases hmem with hEq | htl
              · simp at hEq
              · obtain ⟨g, hg, hgc, hrg⟩ := (hih.2.2.2.1 c r).mpr (Or.inr htl)
                exact ⟨g, Or.inr hg, hgc, hrg⟩
        · simp only [List.filter_cons]
          have hP := hih.2.2.2.2.1 P
          cases hPc : P curKey <;> cases hPk : P k <;>
            simp only [hPk, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at hP ⊢ <;> omega
      | inr r0 =>
        have hih := ih k [] [r0] hge_k hsort_tail
        simp only [timeGroupSortedAux, hkeq, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.map_cons, List.nodup_cons,
          List.mem_map, List.mem_cons, List.length_cons]
        refine ⟨⟨fun ⟨g, hg, hgk⟩ ↦ ?_, hih.1⟩, fun g hg ↦ ?_, fun c p ↦ ?_, fun c r ↦ ?_,
          fun P ↦ ?_, by omega, by omega⟩
        · have := hih.2.1 g hg
          rw [hgk] at this
          exact not_lt_of_ge this hck_lt
        · rcases hg with rfl | hg
          · exact le_rfl
          · exact hck.trans (hih.2.1 g hg)
        · constructor
          · rintro ⟨g, rfl | hg, hgc, hpg⟩
            · exact Or.inl ⟨hgc.symm, hpg⟩
            · have := (hih.2.2.1 c p).mp ⟨g, hg, hgc, hpg⟩
              simp only [List.not_mem_nil, and_false, false_or] at this
              exact Or.inr (Or.inr this)
          · rintro (⟨hc, hp⟩ | hmem)
            · exact ⟨(curKey, curS, curR), Or.inl rfl, hc.symm, hp⟩
            · rcases hmem with hEq | htl
              · simp at hEq
              · obtain ⟨g, hg, hgc, hpg⟩ := (hih.2.2.1 c p).mpr (Or.inr htl)
                exact ⟨g, Or.inr hg, hgc, hpg⟩
        · constructor
          · rintro ⟨g, rfl | hg, hgc, hrg⟩
            · exact Or.inl ⟨hgc.symm, hrg⟩
            · have := (hih.2.2.2.1 c r).mp ⟨g, hg, hgc, hrg⟩
              simp only [List.mem_singleton] at this
              rcases this with ⟨rfl, rfl⟩ | hmem
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hmem)
          · rintro (⟨hc, hr⟩ | hmem)
            · exact ⟨(curKey, curS, curR), Or.inl rfl, hc.symm, hr⟩
            · have hin : (c = k ∧ r ∈ [r0]) ∨ (c, Sum.inr r) ∈ tail := by
                rcases hmem with hEq | htl
                · simp only [Prod.mk.injEq, Sum.inr.injEq] at hEq
                  exact Or.inl ⟨hEq.1, by simp [hEq.2]⟩
                · exact Or.inr htl
              obtain ⟨g, hg, hgc, hrg⟩ := (hih.2.2.2.1 c r).mpr hin
              exact ⟨g, Or.inr hg, hgc, hrg⟩
        · simp only [List.filter_cons]
          have hP := hih.2.2.2.2.1 P
          cases hPc : P curKey <;> cases hPk : P k <;>
            simp only [hPk, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at hP ⊢ <;> omega

private theorem timeGroupSorted_spec {d : ℕ} {Obj : Type}
    (xs : List ((Fin d → ℤ) × (Point d ⊕ Obj)))
    (hsort : xs.Pairwise (fun a b ↦ List.ofFn a.1 ≤ List.ofFn b.1)) :
    let res := (timeGroupSorted xs).ret
    (res.map Prod.fst).Nodup ∧
    (∀ c p, (∃ g ∈ res, g.1 = c ∧ p ∈ g.2.1) ↔ (c, Sum.inl p) ∈ xs) ∧
    (∀ c r, (∃ g ∈ res, g.1 = c ∧ r ∈ g.2.2) ↔ (c, Sum.inr r) ∈ xs) ∧
    (∀ (P : (Fin d → ℤ) → Bool),
      ((res.filter fun g ↦ P g.1).map fun g ↦ g.2.1.length + g.2.2.length).sum =
      (xs.filter fun x ↦ P x.1).length) ∧
    res.length ≤ xs.length ∧
    (timeGroupSorted xs).time ≤ xs.length + 1 := by
  cases xs with
  | nil =>
    refine ⟨by simp [timeGroupSorted], by simp [timeGroupSorted], by simp [timeGroupSorted],
      fun _ ↦ by simp [timeGroupSorted], by simp [timeGroupSorted], by simp [timeGroupSorted]⟩
  | cons hd tail =>
    rcases hd with ⟨k, v⟩
    have hge : ∀ x ∈ tail, List.ofFn k ≤ List.ofFn x.1 := (List.pairwise_cons.mp hsort).1
    have htl : tail.Pairwise (fun a b ↦ List.ofFn a.1 ≤ List.ofFn b.1) :=
      (List.pairwise_cons.mp hsort).2
    cases v with
    | inl p0 =>
      have haux := timeGroupSortedAux_spec k [p0] ([] : List Obj) tail hge htl
      simp only [timeGroupSorted, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
        List.length_cons]
      refine ⟨haux.1, fun c p ↦ ?_, fun c r ↦ ?_, fun P ↦ ?_, by omega, by omega⟩
      · rw [haux.2.2.1]
        simp only [List.mem_cons, Prod.mk.injEq, Sum.inl.injEq]
        tauto
      · rw [haux.2.2.2.1]
        simp only [List.not_mem_nil, and_false, false_or, List.mem_cons, Prod.mk.injEq,
          reduceCtorEq, false_or]
      · rw [haux.2.2.2.2.1 P]
        simp only [List.filter_cons, List.length_singleton, List.length_nil, add_zero]
        cases P k <;> simp; omega
    | inr r0 =>
      have haux := timeGroupSortedAux_spec k ([] : List (Point d)) [r0] tail hge htl
      simp only [timeGroupSorted, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
        List.length_cons]
      refine ⟨haux.1, fun c p ↦ ?_, fun c r ↦ ?_, fun P ↦ ?_, by omega, by omega⟩
      · rw [haux.2.2.1]
        simp only [List.not_mem_nil, and_false, false_or, List.mem_cons, Prod.mk.injEq,
          reduceCtorEq, false_or]
      · rw [haux.2.2.2.1]
        simp only [List.mem_cons, Prod.mk.injEq, Sum.inr.injEq]
        tauto
      · rw [haux.2.2.2.2.1 P]
        simp only [List.filter_cons, List.length_singleton, List.length_nil, zero_add]
        cases P k <;> simp; omega

/-- Congruence class `(c i mod K)` of a `d`-dimensional grid cell `c` modulo `K > 0`. -/
@[expose] def cellClass {d : ℕ} (K : ℕ) (hK : 0 < K) (c : Fin d → ℤ) : Fin d → Fin K :=
  fun i ↦ ⟨(c i % (K : ℤ)).toNat, by
    have h1 : 0 ≤ c i % (K : ℤ) := Int.emod_nonneg (c i) (by omega)
    have h2 : c i % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos (c i) (by omega)
    omega⟩

/-- Two distinct grid cells intersecting the same fat object of outer radius `β` cannot lie in
the same mod-`K` congruence class when `K = ⌈2β / s⌉ + 2`. -/
private theorem cellClass_ne_of_inter_same_fat {d : ℕ} {α β s : ℝ} {C : Set (Set (Point d))}
    (hfat : IsFatObjectClass α β C) (hs : 0 < s) {S₀ : Set (Point d)} (hS : S₀ ∈ C)
    {c₁ c₂ : Fin d → ℤ} (hne : c₁ ≠ c₂)
    (h1 : (S₀ ∩ gridCellD s c₁).Nonempty) (h2 : (S₀ ∩ gridCellD s c₂).Nonempty) :
    let K : ℕ := Nat.ceil (2 * β / s) + 2
    cellClass K (by omega) c₁ ≠ cellClass K (by omega) c₂ := by
  intro K heq
  have hex : ∃ i : Fin d, c₁ i ≠ c₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi_ne⟩ := hex
  have hmod : c₁ i % (K : ℤ) = c₂ i % (K : ℤ) := by
    have hval := congrArg (fun f : Fin d → Fin K ↦ (f i).1) heq
    simp only [cellClass] at hval
    have hnn1 : 0 ≤ c₁ i % (K : ℤ) := Int.emod_nonneg _ (by omega)
    have hnn2 : 0 ≤ c₂ i % (K : ℤ) := Int.emod_nonneg _ (by omega)
    omega
  have hdvd : (K : ℤ) ∣ (c₁ i - c₂ i) := Int.dvd_of_emod_eq_zero
    ((Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod))
  obtain ⟨m, hm⟩ := hdvd
  have hm_ne : m ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hm
    exact hi_ne (by omega)
  have habs_ge : (K : ℤ) ≤ |c₁ i - c₂ i| := by
    rw [hm, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ K by omega)]
    have hm1 : 1 ≤ |m| := by
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · rw [abs_of_neg hlt]; omega
      · rw [abs_of_pos hgt]; omega
    nlinarith
  obtain ⟨x₁, hx1S, hx1c⟩ := h1
  obtain ⟨x₂, hx2S, hx2c⟩ := h2
  have hdist : dist x₁ x₂ ≤ 2 * β := fat_dist_le_two_beta hfat hS hx1S hx2S
  have hcoord : |x₁ i - x₂ i| ≤ 2 * β := (abs_sub_le_dist_point x₁ x₂ i).trans hdist
  have hK_gt : 2 * β < ((K : ℝ) - 1) * s := by
    have hceil : 2 * β / s ≤ (Nat.ceil (2 * β / s) : ℝ) := Nat.le_ceil _
    have hKcast : (K : ℝ) = (Nat.ceil (2 * β / s) : ℝ) + 2 := by simp [K]
    have hlt : 2 * β / s < (K : ℝ) - 1 := by linarith
    exact (div_lt_iff₀ hs).mp hlt
  have hx1i := hx1c i
  have hx2i := hx2c i
  rw [abs_le] at hcoord
  by_cases hlt : c₁ i < c₂ i
  · have hdiff : (K : ℤ) ≤ c₂ i - c₁ i := by
      have : |c₁ i - c₂ i| = c₂ i - c₁ i := by rw [abs_of_neg (by omega)]; ring
      omega
    have hdiffR : (K : ℝ) ≤ (c₂ i : ℝ) - (c₁ i : ℝ) := by exact_mod_cast hdiff
    have hgap : ((K : ℝ) - 1) * s < x₂ i - x₁ i := by nlinarith [hx1i.2, hx2i.1]
    linarith
  · have hdiff : (K : ℤ) ≤ c₁ i - c₂ i := by
      have : |c₁ i - c₂ i| = c₁ i - c₂ i := abs_of_nonneg (by omega)
      omega
    have hdiffR : (K : ℝ) ≤ (c₁ i : ℝ) - (c₂ i : ℝ) := by exact_mod_cast hdiff
    have hgap : ((K : ℝ) - 1) * s < x₁ i - x₂ i := by nlinarith [hx1i.1, hx2i.2]
    linarith

/-- List of all `d`-dimensional grid cells intersected by a fat object `r` of outer radius `β`
at cell side `s`. -/
noncomputable def objCellsD {d : ℕ} {Obj : Type} [SetLike Obj (Point d)] (β s : ℝ) (r : Obj) :
    List (Fin d → ℤ) := by
  classical
  exact if h : ∃ c₂ : Point d, (r : Set (Point d)) ⊆ Metric.closedBall c₂ β then
    let c₂ := Classical.choose h
    (cellNbhdD (Nat.ceil (β / s) + 1) (cellOfD s c₂)).toList.filter fun c ↦
      decide (((r : Set (Point d)) ∩ gridCellD s c).Nonempty)
  else []

private theorem objCellsD_spec {d : ℕ} {Obj : Type} [SetLike Obj (Point d)] {α β s : ℝ}
    {C : Set (Set (Point d))} (hfat : IsFatObjectClass α β C) (hs : 0 < s)
    {r : Obj} (hrC : (r : Set (Point d)) ∈ C) :
    (objCellsD β s r).Nodup ∧
    (objCellsD β s r).length ≤ (2 * (Nat.ceil (β / s) + 1) + 1) ^ d ∧
    ∀ c : Fin d → ℤ, c ∈ objCellsD β s r ↔ ((r : Set (Point d)) ∩ gridCellD s c).Nonempty := by
  classical
  have hex : ∃ c₂ : Point d, (r : Set (Point d)) ⊆ Metric.closedBall c₂ β := (hfat.2.2 _ hrC).2
  set c₂ := Classical.choose hex
  have hc₂ : (r : Set (Point d)) ⊆ Metric.closedBall c₂ β := Classical.choose_spec hex
  have heq : objCellsD β s r =
      (cellNbhdD (Nat.ceil (β / s) + 1) (cellOfD s c₂)).toList.filter fun c ↦
        decide (((r : Set (Point d)) ∩ gridCellD s c).Nonempty) := by
    simp only [objCellsD, hex, ↓reduceDIte, c₂]
  rw [heq]
  refine ⟨(Finset.nodup_toList _).filter _, ?_, fun c ↦ ?_⟩
  · exact (List.length_filter_le _ _).trans (by
      rw [Finset.length_toList, card_cellNbhdD])
  · simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq, and_iff_right_iff_imp]
    rintro ⟨x, hxr, hxc⟩
    exact cell_mem_cellNbhdD_of_dist_le hs (Metric.mem_closedBall.mp (hc₂ hxr)) hxc

/-- Step-counted fold over cell groups, exposed locally for per-group step-sum accounting. -/
private def timeFoldlLocal {α β : Type*} (f : β → α → TimeM ℕ β) : β → List α → TimeM ℕ β
  | acc, [] => pure acc
  | acc, a :: l => do
    let acc' ← f acc a
    TimeM.tick 1
    timeFoldlLocal f acc' l

private theorem ret_timeFoldlLocal {α β : Type*} (f : β → α → TimeM ℕ β) (acc : β) (l : List α) :
    (timeFoldlLocal f acc l).ret = l.foldl (fun b a ↦ (f b a).ret) acc := by
  induction l generalizing acc with
  | nil => simp [timeFoldlLocal]
  | cons a l ih => simp [timeFoldlLocal, ih]

/-- Step-counted `d`-dimensional grid reduction algorithm (`main.tex:883-887`): assigns points and
fat objects to grid cells, sorts and groups tagged entries via `timeSortByKey` + `timeGroupSorted`,
and invokes the minimum-size set cover oracle `alg` on each nonempty cell. -/
noncomputable def gridMpgscAlg {d : ℕ} {Obj : Type} [SetLike Obj (Point d)] (β s : ℝ)
    (alg : List (Point d) → List Obj → TimeM ℕ (List Obj))
    (S : List (Point d)) (R : List Obj) : TimeM ℕ (List Obj) := do
  let sTags ← timeMap (fun p ↦ tickRet (cellOfD s p, (Sum.inl p : Point d ⊕ Obj))) S
  let rTagLists ← timeMap (fun r ↦
    timeMap (fun c ↦ tickRet (c, (Sum.inr r : Point d ⊕ Obj))) (objCellsD β s r)) R
  let allTags := sTags ++ rTagLists.flatten
  let sorted ← timeSortByKey (fun x : (Fin d → ℤ) × (Point d ⊕ Obj) ↦ List.ofFn x.1) allTags
  let groups ← timeGroupSorted sorted
  timeFoldlLocal (fun acc g ↦
    if g.2.1.isEmpty then tickRet acc
    else do
      let z ← alg g.2.1 g.2.2
      tickRet (z ++ acc)) [] groups

private theorem superadditive_zero {T : ℕ → ℕ} (hT : ∀ a b, T a + T b ≤ T (a + b)) : T 0 = 0 := by
  have := hT 0 0
  simp only [add_zero] at this
  omega

private theorem superadditive_mono {T : ℕ → ℕ} (hT : ∀ a b, T a + T b ≤ T (a + b))
    {a b : ℕ} (hab : a ≤ b) : T a ≤ T b := by
  have := hT a (b - a)
  rw [Nat.add_sub_of_le hab] at this
  omega

private theorem superadditive_sum_le {T : ℕ → ℕ} (hT : ∀ a b, T a + T b ≤ T (a + b))
    (l : List ℕ) : (l.map T).sum ≤ T l.sum := by
  induction l with
  | nil => simp [superadditive_zero hT]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih (T a)).trans (hT a l.sum)

private theorem list_sum_eq_sum_filter {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (l : List α) (g : α → κ) (f : α → ℕ) :
    (l.map f).sum = ∑ k : κ, ((l.filter fun x ↦ decide (g x = k)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    have hsplit : ∀ k : κ,
        (((if decide (g a = k) = true then a :: l.filter (fun x ↦ decide (g x = k))
          else l.filter (fun x ↦ decide (g x = k))).map f).sum) =
        (if g a = k then f a else 0) + ((l.filter fun x ↦ decide (g x = k)).map f).sum := by
      intro k
      by_cases h : g a = k <;> simp [h]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp

private theorem time_timeFoldlLocal_sum_le {α β : Type*} (f : β → α → TimeM ℕ β) (acc : β)
    (l : List α) (B : α → ℕ) (hB : ∀ b, ∀ a ∈ l, (f b a).time ≤ B a) :
    (timeFoldlLocal f acc l).time ≤ (l.map B).sum + l.length := by
  induction l generalizing acc with
  | nil => simp [timeFoldlLocal]
  | cons a l ih =>
    simp only [timeFoldlLocal, TimeM.time_bind, TimeM.time_tick, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := hB acc a (List.mem_cons_self ..)
    have h2 := ih (f acc a).ret (fun b x hx ↦ hB b x (List.mem_cons_of_mem _ hx))
    omega

private theorem clog_mul_le (M n : ℕ) :
    (M * n) * Nat.clog 2 (M * n) ≤ M * (Nat.clog 2 M + 1) * (n * Nat.clog 2 n + n) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hclog : Nat.clog 2 (M * n) ≤ Nat.clog 2 M + Nat.clog 2 n := by
      refine Nat.clog_le_iff_le_pow (by norm_num) |>.mpr ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) M) (Nat.le_pow_clog (by norm_num) n)
    have h1 : M * n * Nat.clog 2 (M * n) ≤ M * n * (Nat.clog 2 M + Nat.clog 2 n) :=
      Nat.mul_le_mul_left _ hclog
    have h2 : M * n * (Nat.clog 2 M + Nat.clog 2 n) ≤
        M * (Nat.clog 2 M + 1) * (n * Nat.clog 2 n + n) := by
      have ha : M * n * Nat.clog 2 M ≤ M * (Nat.clog 2 M + 1) * n := by
        calc M * n * Nat.clog 2 M = M * Nat.clog 2 M * n := by ring
          _ ≤ M * (Nat.clog 2 M + 1) * n :=
              Nat.mul_le_mul_right n (Nat.mul_le_mul_left M (by omega))
      have hb : M * n * Nat.clog 2 n ≤ M * (Nat.clog 2 M + 1) * (n * Nat.clog 2 n) := by
        calc M * n * Nat.clog 2 n = M * 1 * (n * Nat.clog 2 n) := by ring
          _ ≤ M * (Nat.clog 2 M + 1) * (n * Nat.clog 2 n) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M (by omega))
      have hexp : M * (Nat.clog 2 M + 1) * (n * Nat.clog 2 n + n) =
          M * (Nat.clog 2 M + 1) * (n * Nat.clog 2 n) + M * (Nat.clog 2 M + 1) * n := by ring
      have hleft : M * n * (Nat.clog 2 M + Nat.clog 2 n) =
          M * n * Nat.clog 2 M + M * n * Nat.clog 2 n := by ring
      omega
    exact h1.trans h2

/-- Correctness and step count of `gridMpgscAlg` for any cell side `s > 0`, fat object class
`IsFatObjectClass α β C`, and superadditive time bound `T`. The cell solver `alg` is only
invoked on single-cell instances `(Sc, Rc)` where all points of `Sc` lie in a common cell `cell`
and every object of `Rc` intersects `gridCellD s cell`. -/
theorem gridMpgscAlg_spec {d : ℕ} {Obj : Type} [SetLike Obj (Point d)]
    {α β s c : ℝ} {C : Set (Set (Point d))} {T : ℕ → ℕ}
    (hfat : IsFatObjectClass α β C) (hs : 0 < s) (hc : 0 ≤ c)
    (hT : ∀ a b, T a + T b ≤ T (a + b))
    (alg : List (Point d) → List Obj → TimeM ℕ (List Obj))
    (halg : ∀ (cell : Fin d → ℤ) (Sc : List (Point d)) (Rc : List Obj),
      (∀ p ∈ Sc, cellOfD s p = cell) →
      (∀ r ∈ Rc, ((r : Set (Point d)) ∩ gridCellD s cell).Nonempty) →
      (∀ r ∈ Rc, (r : Set (Point d)) ∈ C) →
      IsSetCover (toFset Sc) (toFset Rc) →
      toFset (alg Sc Rc).ret ⊆ toFset Rc ∧
      IsSetCover (toFset Sc) (toFset (alg Sc Rc).ret) ∧
      ((toFset (alg Sc Rc).ret).card : ℝ) ≤
        c * (minSetCoverSize (toFset Sc) (toFset Rc) : ℝ) ∧
      (alg Sc Rc).time ≤ T (Sc.length + Rc.length)) :
    let K : ℕ := Nat.ceil (2 * β / s) + 2
    let M : ℕ := (2 * (Nat.ceil (β / s) + 1) + 1) ^ d + 1
    ∀ (S : List (Point d)) (R : List Obj),
      (∀ r ∈ R, (r : Set (Point d)) ∈ C) →
      IsSetCover (toFset S) (toFset R) →
      let Z := (gridMpgscAlg β s alg S R).ret
      toFset Z ⊆ toFset R ∧
      IsSetCover (toFset S) (toFset Z) ∧
      (ply (toFset Z) : ℝ) ≤
        (fatApproxFactor d α β s : ℝ) * c * (mpgscOpt (toFset S) (toFset R) : ℝ) ∧
      (gridMpgscAlg β s alg S R).time ≤
        K ^ d * T (S.length + R.length) +
        (M * (Nat.clog 2 M + 1) + 7 * M) *
          ((S.length + R.length) * Nat.clog 2 (S.length + R.length) +
            (S.length + R.length)) + 1 := by
  classical
  intro K M S R hRC hcov
  dsimp only
  set sTags := S.map fun p ↦ (cellOfD s p, (Sum.inl p : Point d ⊕ Obj))
  set rTagLists := R.map fun r ↦ (objCellsD β s r).map fun c ↦ (c, (Sum.inr r : Point d ⊕ Obj))
  set allTags := sTags ++ rTagLists.flatten
  set sorted :=
    (timeSortByKey (fun x : (Fin d → ℤ) × (Point d ⊕ Obj) ↦ List.ofFn x.1) allTags).ret
  set groups := (timeGroupSorted sorted).ret
  have hperm : sorted.Perm allTags := timeSortByKey_perm _ allTags
  have hsort : sorted.Pairwise (fun a b ↦ List.ofFn a.1 ≤ List.ofFn b.1) :=
    timeSortByKey_sorted _ allTags
  have hgrp := timeGroupSorted_spec sorted hsort
  have hmem_sTags : ∀ cell p, (cell, Sum.inl p) ∈ sorted ↔ p ∈ S ∧ cellOfD s p = cell := by
    intro cell p
    rw [hperm.mem_iff]
    simp only [allTags, sTags, rTagLists, List.mem_append, List.mem_map, List.mem_flatten]
    constructor
    · rintro (⟨p', hp', hEq⟩ | ⟨l, ⟨r, _, rfl⟩, hmem⟩)
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at hEq
        exact ⟨hEq.2 ▸ hp', hEq.2 ▸ hEq.1⟩
      · simp only [List.mem_map] at hmem
        obtain ⟨_, _, hEq⟩ := hmem
        simp at hEq
    · rintro ⟨hp, rfl⟩
      exact Or.inl ⟨p, hp, rfl⟩
  have hmem_rTags : ∀ cell r,
      (cell, Sum.inr r) ∈ sorted ↔
        r ∈ R ∧ ((r : Set (Point d)) ∩ gridCellD s cell).Nonempty := by
    intro cell r
    rw [hperm.mem_iff]
    simp only [allTags, sTags, rTagLists, List.mem_append, List.mem_map, List.mem_flatten]
    constructor
    · rintro (⟨p', _, hEq⟩ | ⟨l, ⟨r', hr', rfl⟩, hmem⟩)
      · simp at hEq
      · simp only [List.mem_map, Prod.mk.injEq, Sum.inr.injEq] at hmem
        obtain ⟨c', hc', rfl, rfl⟩ := hmem
        exact ⟨hr', ((objCellsD_spec hfat hs (hRC r' hr')).2.2 c').mp hc'⟩
    · rintro ⟨hr, hinter⟩
      refine Or.inr ⟨(objCellsD β s r).map (fun c ↦ (c, Sum.inr r)), ⟨r, hr, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨cell, ((objCellsD_spec hfat hs (hRC r hr)).2.2 cell).mpr hinter, rfl⟩
  -- For every group `g ∈ groups`, its `toFset`s match `pointsInCellD` and `objsInCellD`.
  have hgrp_sets : ∀ g ∈ groups,
      toFset g.2.1 = pointsInCellD s (toFset S) g.1 ∧
      toFset g.2.2 = objsInCellD s (toFset R) g.1 := by
    intro g hg
    have huniq : ∀ g' ∈ groups, g'.1 = g.1 → g' = g := by
      intro g' hg' hEq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
      have hnd := List.nodup_iff_injective_getElem.mp hgrp.1
      have hij : (⟨j, by simp [hj]⟩ : Fin (groups.map Prod.fst).length) = ⟨i, by simp [hi]⟩ :=
        hnd (by simpa using hEq)
      have : j = i := congrArg Fin.val hij
      subst this; rfl
    constructor
    · ext p
      rw [mem_toFset, mem_pointsInCellD_iff, mem_toFset, ← hmem_sTags, ← hgrp.2.1]
      exact ⟨fun hp ↦ ⟨g, hg, rfl, hp⟩, fun ⟨g', hg', heq, hp⟩ ↦ huniq g' hg' heq ▸ hp⟩
    · ext r
      rw [mem_toFset, mem_objsInCellD_iff, mem_toFset, ← hmem_rTags, ← hgrp.2.2.1]
      exact ⟨fun hr ↦ ⟨g, hg, rfl, hr⟩, fun ⟨g', hg', heq, hr⟩ ↦ huniq g' hg' heq ▸ hr⟩
  -- Every nonempty cell `c ∈ S.image (cellOfD s)` appears as a unique group in `groups`.
  have hex_grp : ∀ cell ∈ (toFset S).image (cellOfD s),
      ∃ g ∈ groups, g.1 = cell ∧ g.2.1.isEmpty = false := by
    intro cell hcell
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hcell
    have hin : (cellOfD s p, Sum.inl p) ∈ sorted :=
      (hmem_sTags (cellOfD s p) p).mpr ⟨mem_toFset.mp hpS, rfl⟩
    obtain ⟨g, hg, hgc, hpg⟩ := (hgrp.2.1 (cellOfD s p) p).mpr hin
    refine ⟨g, hg, hgc, ?_⟩
    cases h : g.2.1 with
    | nil => simp [h] at hpg
    | cons _ _ => rfl
  -- Per-group feasibility and oracle correctness (including time bound).
  have hgrp_ok : ∀ g ∈ groups,
      toFset (if g.2.1.isEmpty then ([] : List Obj) else (alg g.2.1 g.2.2).ret) ⊆
        objsInCellD s (toFset R) g.1 ∧
      IsSetCover (pointsInCellD s (toFset S) g.1)
        (toFset (if g.2.1.isEmpty then ([] : List Obj) else (alg g.2.1 g.2.2).ret)) ∧
      ((toFset (if g.2.1.isEmpty then ([] : List Obj) else (alg g.2.1 g.2.2).ret)).card : ℝ) ≤
        c * (minSetCoverSize (pointsInCellD s (toFset S) g.1)
          (objsInCellD s (toFset R) g.1) : ℝ) ∧
      (g.2.1.isEmpty = false → (alg g.2.1 g.2.2).time ≤ T (g.2.1.length + g.2.2.length)) := by
    intro g hg
    obtain ⟨hSg, hRg⟩ := hgrp_sets g hg
    cases hemp : g.2.1.isEmpty with
    | true =>
      simp only [↓reduceIte, toFset_nil]
      have hSnil : g.2.1 = [] := List.isEmpty_iff.mp hemp
      have hSempty : pointsInCellD s (toFset S) g.1 = ∅ := by rw [← hSg, hSnil, toFset_nil]
      refine ⟨Finset.empty_subset _,
        by rw [hSempty]; intro p hp; exact (Finset.notMem_empty p hp).elim,
        by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        fun h ↦ by simp at h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSgCell : ∀ p ∈ g.2.1, cellOfD s p = g.1 := fun p hp ↦
        (mem_pointsInCellD_iff.mp (hSg ▸ mem_toFset.mpr hp)).2
      have hRgCell : ∀ r ∈ g.2.2, ((r : Set (Point d)) ∩ gridCellD s g.1).Nonempty := fun r hr ↦
        (mem_objsInCellD_iff.mp (hRg ▸ mem_toFset.mpr hr)).2
      have hRgC : ∀ r ∈ g.2.2, (r : Set (Point d)) ∈ C := fun r hr ↦
        hRC r (mem_toFset.mp (mem_objsInCellD_iff.mp (hRg ▸ mem_toFset.mpr hr)).1)
      have hcovg : IsSetCover (toFset g.2.1) (toFset g.2.2) := by
        rw [hSg, hRg]
        intro p hp
        obtain ⟨hpS, hpc⟩ := mem_pointsInCellD_iff.mp hp
        obtain ⟨r, hrR, hpr⟩ := hcov p hpS
        exact ⟨r, mem_objsInCellD_iff.mpr ⟨hrR, p, hpr, hpc ▸ mem_gridCellD_cellOfD hs p⟩, hpr⟩
      have hspec := halg g.1 g.2.1 g.2.2 hSgCell hRgCell hRgC hcovg
      rw [hSg, hRg] at hspec
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, fun _ ↦ hspec.2.2.2⟩
  let cellOut : (Fin d → ℤ) × List (Point d) × List Obj → List Obj := fun g ↦
    if g.2.1.isEmpty then [] else (alg g.2.1 g.2.2).ret
  let Rstar : (Fin d → ℤ) → Finset Obj := fun cell ↦
    if h : ∃ g ∈ groups, g.1 = cell then toFset (cellOut (Classical.choose h)) else ∅
  have hRstar_eq : ∀ g ∈ groups, Rstar g.1 = toFset (cellOut g) := by
    intro g hg
    have hex : ∃ g' ∈ groups, g'.1 = g.1 := ⟨g, hg, rfl⟩
    simp only [Rstar, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have hEq : Classical.choose hex = g := by
      obtain ⟨i, hi, heq1⟩ := List.getElem_of_mem hch.1
      obtain ⟨j, hj, heq2⟩ := List.getElem_of_mem hg
      have hnd := List.nodup_iff_injective_getElem.mp hgrp.1
      have h1 :
          (groups.map Prod.fst)[i]'(by simp [hi]) = (groups.map Prod.fst)[j]'(by simp [hj]) := by
        simp only [List.getElem_map, heq1, heq2, hch.2]
      have hij : (⟨i, by simp [hi]⟩ : Fin (groups.map Prod.fst).length) = ⟨j, by simp [hj]⟩ :=
        hnd h1
      have hij' : i = j := congrArg Fin.val hij
      subst hij'
      rw [← heq1, heq2]
    rw [hEq]
  have hret_eq : toFset (gridMpgscAlg β s alg S R).ret =
      ((toFset S).image (cellOfD s)).biUnion Rstar := by
    have hfold_ret : ∀ (gs : List ((Fin d → ℤ) × List (Point d) × List Obj)) (acc : List Obj),
        toFset (gs.foldl (fun a g ↦ if g.2.1.isEmpty then a else (alg g.2.1 g.2.2).ret ++ a) acc) =
        toFset acc ∪ (toFset gs).biUnion (fun g ↦ toFset (cellOut g)) := by
      intro gs
      induction gs with
      | nil => intro acc; simp
      | cons g gs ih =>
        intro acc
        simp only [List.foldl_cons, ih]
        ext r
        simp only [Finset.mem_union, Finset.mem_biUnion, mem_toFset, List.mem_cons]
        cases hemp : g.2.1.isEmpty with
        | true =>
          have hco : cellOut g = [] := by simp only [cellOut, hemp, ↓reduceIte]
          constructor
          · rintro (hr | ⟨a, ha, hra⟩)
            · exact Or.inl hr
            · exact Or.inr ⟨a, Or.inr ha, hra⟩
          · rintro (hr | ⟨a, rfl | ha, hra⟩)
            · exact Or.inl hr
            · rw [hco] at hra; cases hra
            · exact Or.inr ⟨a, ha, hra⟩
        | false =>
          have hco : cellOut g = (alg g.2.1 g.2.2).ret := by
            simp only [cellOut, hemp, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
          constructor
          · rintro ((hr | hr) | ⟨a, ha, hra⟩)
            · exact Or.inr ⟨g, Or.inl rfl, hco ▸ hr⟩
            · exact Or.inl hr
            · exact Or.inr ⟨a, Or.inr ha, hra⟩
          · rintro (hr | ⟨a, rfl | ha, hra⟩)
            · exact Or.inl (Or.inr hr)
            · exact Or.inl (Or.inl (hco ▸ hra))
            · exact Or.inr ⟨a, ha, hra⟩
    have halg_ret : (gridMpgscAlg β s alg S R).ret =
        groups.foldl (fun a g ↦ if g.2.1.isEmpty then a else (alg g.2.1 g.2.2).ret ++ a) [] := by
      unfold gridMpgscAlg
      simp only [TimeM.ret_bind, ret_timeMap, ret_tickRet, ret_timeFoldlLocal]
      have hsE : S.map (fun p ↦ (cellOfD s p, (Sum.inl p : Point d ⊕ Obj))) = sTags := rfl
      have hrE : R.map (fun r ↦ (objCellsD β s r).map fun c ↦ (c, (Sum.inr r : Point d ⊕ Obj))) =
          rTagLists := rfl
      rw [hsE, hrE]
      congr 1; funext a g
      by_cases h : g.2.1.isEmpty = true <;> simp [h]
    rw [halg_ret, hfold_ret, toFset_nil, Finset.empty_union]
    ext r
    simp only [Finset.mem_biUnion, mem_toFset]
    constructor
    · rintro ⟨g, hg, hrg⟩
      cases hemp : g.2.1.isEmpty with
      | true =>
        have hco : cellOut g = [] := by simp only [cellOut, hemp, ↓reduceIte]
        rw [hco] at hrg; cases hrg
      | false =>
        obtain ⟨p, hpg⟩ : ∃ p, p ∈ g.2.1 := by
          cases h : g.2.1 with
          | nil => simp [h] at hemp
          | cons p _ => exact ⟨p, List.mem_cons_self ..⟩
        have hpcell : p ∈ pointsInCellD s (toFset S) g.1 :=
          (hgrp_sets g hg).1 ▸ mem_toFset.mpr hpg
        obtain ⟨hpS, hpc⟩ := mem_pointsInCellD_iff.mp hpcell
        refine ⟨g.1, Finset.mem_image.mpr ⟨p, hpS, hpc⟩, ?_⟩
        rw [hRstar_eq g hg]
        exact mem_toFset.mpr hrg
    · rintro ⟨cell, hcell, hr⟩
      obtain ⟨g, hg, rfl, _⟩ := hex_grp cell hcell
      exact ⟨g, hg, mem_toFset.mp (hRstar_eq g hg ▸ hr)⟩
  have hdecomp := fat_decomp_ply hfat hs hc (S := toFset S) (R := toFset R)
    (fun r hr ↦ hRC r (mem_toFset.mp hr)) Rstar
    (fun cell ↦ by
      by_cases hex : ∃ g ∈ groups, g.1 = cell
      · obtain ⟨g, hg, rfl⟩ := hex
        rw [hRstar_eq g hg]
        exact (hgrp_ok g hg).1
      · simp only [Rstar, hex, ↓reduceDIte]; exact Finset.empty_subset _)
    (fun cell ↦ by
      by_cases hex : ∃ g ∈ groups, g.1 = cell
      · obtain ⟨g, hg, rfl⟩ := hex
        rw [hRstar_eq g hg]
        exact (hgrp_ok g hg).2.1
      · simp only [Rstar, hex, ↓reduceDIte]
        intro p hp
        obtain ⟨hpS, hpc⟩ := mem_pointsInCellD_iff.mp hp
        obtain ⟨g, hg, hgc, _⟩ := hex_grp cell (Finset.mem_image.mpr ⟨p, hpS, hpc⟩)
        exact (hex ⟨g, hg, hgc⟩).elim)
    (fun cell ↦ by
      by_cases hex : ∃ g ∈ groups, g.1 = cell
      · obtain ⟨g, hg, rfl⟩ := hex
        rw [hRstar_eq g hg]
        exact (hgrp_ok g hg).2.2.1
      · simp only [Rstar, hex, ↓reduceDIte, Finset.card_empty, Nat.cast_zero]; positivity)
  dsimp only at hdecomp
  rw [← hret_eq] at hdecomp
  refine ⟨hdecomp.1, hdecomp.2.1, hdecomp.2.2, ?_⟩
  -- Step count bound via `K^d`-way mod-congruence coloring + superadditivity of `T`.
  have hr_len_each : ∀ r ∈ R, (objCellsD β s r).length ≤ (2 * (Nat.ceil (β / s) + 1) + 1) ^ d :=
    fun r hr ↦ (objCellsD_spec hfat hs (hRC r hr)).2.1
  have hflat_len :
      rTagLists.flatten.length ≤ ((2 * (Nat.ceil (β / s) + 1) + 1) ^ d) * R.length := by
    have hsum : ∀ (L : List Obj),
        (∀ r ∈ L, (objCellsD β s r).length ≤ (2 * (Nat.ceil (β / s) + 1) + 1) ^ d) →
        (L.map fun r ↦ (objCellsD β s r).length).sum ≤
          ((2 * (Nat.ceil (β / s) + 1) + 1) ^ d) * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hL r (List.mem_cons_self ..)
        have h2 := ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
        nlinarith
    have hmap : rTagLists.map List.length = R.map fun r ↦ (objCellsD β s r).length := by
      simp [rTagLists]
    rw [List.length_flatten, hmap]
    exact hsum R hr_len_each
  have hall_len : allTags.length ≤ M * (S.length + R.length) := by
    have h1 : sTags.length = S.length := by simp [sTags]
    have hM1 : 1 ≤ M := by simp [M]
    have hM2 : (2 * (Nat.ceil (β / s) + 1) + 1) ^ d ≤ M := by simp [M]
    simp only [allTags, List.length_append, h1]
    nlinarith
  -- Each congruence class `κ : Fin d → Fin K` has total bucket size `≤ S.length + R.length`.
  have hKpos : 0 < K := by omega
  have hclass_sum : ∀ κ : Fin d → Fin K,
      ((groups.filter fun g ↦ decide (cellClass K hKpos g.1 = κ)).map
        fun g ↦ g.2.1.length + g.2.2.length).sum ≤ S.length + R.length := by
    intro κ
    rw [hgrp.2.2.2.1 (fun cell ↦ decide (cellClass K hKpos cell = κ))]
    have hpf : (sorted.filter fun x ↦ decide (cellClass K hKpos x.1 = κ)).length =
        (allTags.filter fun x ↦ decide (cellClass K hKpos x.1 = κ)).length :=
      (hperm.filter _).length_eq
    rw [hpf]
    simp only [allTags, List.filter_append, List.length_append]
    have hs_le : (sTags.filter fun x ↦ decide (cellClass K hKpos x.1 = κ)).length ≤ S.length :=
      (List.length_filter_le _ _).trans (by simp [sTags])
    have hr_le : (rTagLists.flatten.filter fun x ↦ decide (cellClass K hKpos x.1 = κ)).length ≤
        R.length := by
      have hsingle : ∀ r ∈ R,
          (((objCellsD β s r).map fun c ↦ (c, (Sum.inr r : Point d ⊕ Obj))).filter
            fun x ↦ decide (cellClass K hKpos x.1 = κ)).length ≤ 1 := by
        intro r hr
        have hspec := objCellsD_spec hfat hs (hRC r hr)
        have hmap_len : (((objCellsD β s r).map fun c ↦ (c, (Sum.inr r : Point d ⊕ Obj))).filter
            fun x ↦ decide (cellClass K hKpos x.1 = κ)).length =
            ((objCellsD β s r).filter fun c ↦ decide (cellClass K hKpos c = κ)).length := by
          rw [List.filter_map, List.length_map]; rfl
        rw [hmap_len]
        set fl := (objCellsD β s r).filter fun c ↦ decide (cellClass K hKpos c = κ)
        have hfl_nd : fl.Nodup := hspec.1.filter _
        cases hfl : fl with
        | nil => simp
        | cons c₁ rest =>
          cases rest with
          | nil => simp
          | cons c₂ rest' =>
            exfalso
            have hc1 : c₁ ∈ fl := by rw [hfl]; simp
            have hc2 : c₂ ∈ fl := by rw [hfl]; simp
            have hne : c₁ ≠ c₂ := by
              rw [hfl, List.nodup_cons] at hfl_nd
              exact fun h ↦ hfl_nd.1 (by simp [h])
            obtain ⟨hc1_in, hc1_cl⟩ := List.mem_filter.mp hc1
            obtain ⟨hc2_in, hc2_cl⟩ := List.mem_filter.mp hc2
            simp only [decide_eq_true_eq] at hc1_cl hc2_cl
            exact cellClass_ne_of_inter_same_fat hfat hs (hRC r hr) hne
              (hspec.2.2 c₁ |>.mp hc1_in) (hspec.2.2 c₂ |>.mp hc2_in) (hc1_cl.trans hc2_cl.symm)
      have hflat_filter : ∀ (ls : List (List ((Fin d → ℤ) × (Point d ⊕ Obj)))),
          (∀ l ∈ ls, (l.filter fun x ↦ decide (cellClass K hKpos x.1 = κ)).length ≤ 1) →
          (ls.flatten.filter fun x ↦ decide (cellClass K hKpos x.1 = κ)).length ≤ ls.length := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons l ls ih =>
          simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
          have h1 := hls l (List.mem_cons_self ..)
          have h2 := ih (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx))
          omega
      refine (hflat_filter rTagLists fun l hl ↦ ?_).trans (by simp [rTagLists])
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      exact hsingle r hr
    omega
  -- Sum of oracle calls over all groups is `≤ K^d * T (S.length + R.length)`.
  have hsum_T : (groups.map fun g ↦ T (g.2.1.length + g.2.2.length)).sum ≤
      K ^ d * T (S.length + R.length) := by
    rw [list_sum_eq_sum_filter groups (fun g ↦ cellClass K hKpos g.1)
      (fun g ↦ T (g.2.1.length + g.2.2.length))]
    calc ∑ κ : Fin d → Fin K,
            ((groups.filter fun g ↦ decide (cellClass K hKpos g.1 = κ)).map
              fun g ↦ T (g.2.1.length + g.2.2.length)).sum
        ≤ ∑ κ : Fin d → Fin K,
            T (((groups.filter fun g ↦ decide (cellClass K hKpos g.1 = κ)).map
              fun g ↦ g.2.1.length + g.2.2.length).sum) := by
          refine Finset.sum_le_sum fun κ _ ↦ ?_
          have hcomp := superadditive_sum_le hT
            ((groups.filter fun g ↦ decide (cellClass K hKpos g.1 = κ)).map
              fun g ↦ g.2.1.length + g.2.2.length)
          rw [List.map_map] at hcomp
          exact hcomp
      _ ≤ ∑ _κ : Fin d → Fin K, T (S.length + R.length) :=
          Finset.sum_le_sum fun κ _ ↦ superadditive_mono hT (hclass_sum κ)
      _ = K ^ d * T (S.length + R.length) := by
          simp [Fintype.card_fin]
  unfold gridMpgscAlg
  simp only [TimeM.time_bind]
  have ht1 : (timeMap (fun p ↦ tickRet (cellOfD s p, (Sum.inl p : Point d ⊕ Obj))) S).time ≤
      2 * S.length :=
    (time_timeMap_le _ S 1 (fun _ _ ↦ by simp)).trans (by omega)
  have ht2 : (timeMap (fun r ↦
      timeMap (fun c ↦ tickRet (c, (Sum.inr r : Point d ⊕ Obj))) (objCellsD β s r)) R).time ≤
      (2 * M + 1) * R.length := by
    refine (time_timeMap_le _ R (2 * M) fun r hr ↦ ?_).trans (by nlinarith)
    have hlen := hr_len_each r hr
    have hM2 : (2 * (Nat.ceil (β / s) + 1) + 1) ^ d ≤ M := by simp [M]
    exact (time_timeMap_le _ (objCellsD β s r) 1 (fun _ _ ↦ by simp)).trans (by nlinarith)
  have hret1 : (timeMap (fun p ↦ tickRet (cellOfD s p, (Sum.inl p : Point d ⊕ Obj))) S).ret =
      sTags := by simp [ret_timeMap, sTags]
  have hret2 : (timeMap (fun r ↦
      timeMap (fun c ↦ tickRet (c, (Sum.inr r : Point d ⊕ Obj))) (objCellsD β s r)) R).ret =
      rTagLists := by simp [ret_timeMap, rTagLists]
  rw [hret1, hret2]
  have ht3 :
      (timeSortByKey (fun x : (Fin d → ℤ) × (Point d ⊕ Obj) ↦ List.ofFn x.1) allTags).time ≤
      allTags.length * Nat.clog 2 allTags.length + allTags.length :=
    timeSortByKey_time_le _ allTags
  have ht4 : (timeGroupSorted sorted).time ≤ allTags.length + 1 :=
    hgrp.2.2.2.2.2.trans (by rw [hperm.length_eq])
  have ht5 : (timeFoldlLocal (fun acc g ↦
      if g.2.1.isEmpty then tickRet acc
      else do let z ← alg g.2.1 g.2.2; tickRet (z ++ acc)) [] groups).time ≤
      K ^ d * T (S.length + R.length) + 2 * allTags.length := by
    have hf := time_timeFoldlLocal_sum_le
      (fun acc g ↦ if g.2.1.isEmpty then tickRet acc
        else do let z ← alg g.2.1 g.2.2; tickRet (z ++ acc))
      [] groups (fun g ↦ T (g.2.1.length + g.2.2.length) + 1) fun _ g hg ↦ by
      cases hemp : g.2.1.isEmpty with
      | true =>
        simp only [↓reduceIte, time_tickRet]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, time_tickRet]
        have hspec := (hgrp_ok g hg).2.2.2 hemp
        omega
    have hmap_add : (groups.map fun g ↦ T (g.2.1.length + g.2.2.length) + 1).sum =
        (groups.map fun g ↦ T (g.2.1.length + g.2.2.length)).sum + groups.length := by
      clear hf
      induction groups with
      | nil => simp
      | cons g gs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    have hglen : groups.length ≤ allTags.length := hgrp.2.2.2.2.1.trans (by rw [hperm.length_eq])
    omega
  set n := S.length + R.length
  have hM1 : 1 ≤ M := by simp [M]
  have hsort_bound : allTags.length * Nat.clog 2 allTags.length ≤
      M * (Nat.clog 2 M + 1) * (n * Nat.clog 2 n + n) := by
    have hmono : allTags.length * Nat.clog 2 allTags.length ≤
        (M * n) * Nat.clog 2 (M * n) :=
      Nat.mul_le_mul hall_len (Nat.clog_mono_right 2 hall_len)
    exact hmono.trans (clog_mul_le M n)
  have hlin : 2 * S.length + (2 * M + 1) * R.length + 4 * allTags.length ≤
      7 * M * (n * Nat.clog 2 n + n) := by
    have hn : S.length + R.length = n := rfl
    have h1 : 2 * S.length + (2 * M + 1) * R.length + 4 * allTags.length ≤ 7 * M * n := by
      nlinarith [hM1, hn, hall_len]
    have h2 : n ≤ n * Nat.clog 2 n + n := by omega
    exact h1.trans (Nat.mul_le_mul_left (7 * M) h2)
  have hdist_mul : (M * (Nat.clog 2 M + 1) + 7 * M) * (n * Nat.clog 2 n + n) =
      M * (Nat.clog 2 M + 1) * (n * Nat.clog 2 n + n) + 7 * M * (n * Nat.clog 2 n + n) := by
    ring
  change (timeMap (fun p ↦ tickRet (cellOfD s p, (Sum.inl p : Point d ⊕ Obj))) S).time +
    ((timeMap (fun r ↦
        timeMap (fun c ↦ tickRet (c, (Sum.inr r : Point d ⊕ Obj))) (objCellsD β s r)) R).time +
      ((timeSortByKey (fun x : (Fin d → ℤ) × (Point d ⊕ Obj) ↦ List.ofFn x.1) allTags).time +
        ((timeGroupSorted sorted).time +
          (timeFoldlLocal (fun acc g ↦
            if g.2.1.isEmpty then tickRet acc
            else do let z ← alg g.2.1 g.2.2; tickRet (z ++ acc)) [] groups).time))) ≤ _
  omega

/-- **Theorem 4.2 (`\label{thm-reduction}`, `main.tex:879-888`)**: For any class `C` of similarly
sized fat objects in `ℝ^d`, if minimum-size geometric set cover with `C` admits a
`c`-approximation algorithm running in time `T(n)` for a superadditive function `T`
(`T(a) + T(b) ≤ T(a + b)`), then MPGSC with `C` admits a constant-approximation algorithm
running in time `O(T(n) + n log n)` (hence `O(T(n))` whenever `T(n) = Ω(n log n)`). -/
theorem thm_reduction {d : ℕ} {Obj : Type} [SetLike Obj (Point d)]
    {α β c : ℝ} {C : Set (Set (Point d))} {T : ℕ → ℕ}
    (hfat : IsFatObjectClass α β C) (hc : 0 ≤ c)
    (hT : ∀ a b, T a + T b ≤ T (a + b))
    (alg : List (Point d) → List Obj → TimeM ℕ (List Obj))
    (halg : ∀ (Sc : List (Point d)) (Rc : List Obj),
      (∀ r ∈ Rc, (r : Set (Point d)) ∈ C) →
      IsSetCover (toFset Sc) (toFset Rc) →
      toFset (alg Sc Rc).ret ⊆ toFset Rc ∧
      IsSetCover (toFset Sc) (toFset (alg Sc Rc).ret) ∧
      ((toFset (alg Sc Rc).ret).card : ℝ) ≤
        c * (minSetCoverSize (toFset Sc) (toFset Rc) : ℝ) ∧
      (alg Sc Rc).time ≤ T (Sc.length + Rc.length)) :
    ∃ (algMPGSC : List (Point d) → List Obj → TimeM ℕ (List Obj)) (ρ : ℝ) (C₁ C₂ : ℕ),
      0 ≤ ρ ∧
      ∀ (S : List (Point d)) (R : List Obj),
        (∀ r ∈ R, (r : Set (Point d)) ∈ C) →
        IsSetCover (toFset S) (toFset R) →
        let Z := (algMPGSC S R).ret
        toFset Z ⊆ toFset R ∧
        IsSetCover (toFset S) (toFset Z) ∧
        (ply (toFset Z) : ℝ) ≤ ρ * (mpgscOpt (toFset S) (toFset R) : ℝ) ∧
        (algMPGSC S R).time ≤
          C₁ * T (S.length + R.length) +
          C₂ * ((S.length + R.length) * Nat.clog 2 (S.length + R.length) +
            (S.length + R.length)) + 1 := by
  let K : ℕ := Nat.ceil (2 * β / α) + 2
  let M : ℕ := (2 * (Nat.ceil (β / α) + 1) + 1) ^ d + 1
  refine ⟨gridMpgscAlg β α alg, (fatApproxFactor d α β α : ℝ) * c, K ^ d,
    M * (Nat.clog 2 M + 1) + 7 * M, by positivity, fun S R hRC hcov ↦ ?_⟩
  exact gridMpgscAlg_spec hfat hfat.1 hc hT alg (fun _ Sc Rc _ _ hRc hcov' ↦ halg Sc Rc hRc hcov')
    S R hRC hcov

/-! ### Fat-Object Class Verifications for Squares and Disks -/

/-- Axis-parallel unit squares in `ℝ^2` form a similarly sized fat object class with
`(α, β) = (1 / 2, 1)`. -/
theorem unitSquares_isFat :
    IsFatObjectClass (1 / 2 : ℝ) 1 (Set.range fun Q : UnitSquare ↦ (Q : Set (Point 2))) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro _ ⟨Q, rfl⟩
  let ctr : Point 2 := mkPt2 (Q.x - 1 / 2) (Q.y - 1 / 2)
  refine ⟨⟨ctr, fun p hp ↦ ?_⟩, ⟨ctr, fun p hp ↦ ?_⟩⟩
  · have hd : dist p ctr ≤ 1 / 2 := Metric.mem_closedBall.mp hp
    have h0 : |p 0 - ctr 0| ≤ 1 / 2 := (abs_sub_le_dist_point p ctr 0).trans hd
    have h1 : |p 1 - ctr 1| ≤ 1 / 2 := (abs_sub_le_dist_point p ctr 1).trans hd
    simp only [ctr, mkPt2_zero, mkPt2_one, abs_le] at h0 h1
    simp only [SetLike.mem_coe, mem_unitSquare_iff]
    constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]
  · simp only [SetLike.mem_coe, mem_unitSquare_iff] at hp
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : (p 0 - ctr 0) ^ 2 + (p 1 - ctr 1) ^ 2 ≤ 1 ^ 2 := by
      simp only [ctr, mkPt2_zero, mkPt2_one]
      nlinarith
    have hsum : ∑ i : Fin 2, ‖(p - ctr) i‖ ^ 2 ≤ 1 ^ 2 := by
      simpa [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq zero_le_one)

/-- Similarly sized axis-parallel squares with side length in `[a, b]` (`0 < a ≤ b`) form a
similarly sized fat object class with `(α, β) = (a / 2, b)`. -/
theorem similarlySizedSquares_isFat {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsFatObjectClass (a / 2) b
      { s : Set (Point 2) |
        ∃ Q : AxisSquare, a ≤ Q.side ∧ Q.side ≤ b ∧ s = (Q : Set (Point 2)) } := by
  refine ⟨by linarith, by linarith, ?_⟩
  rintro _ ⟨Q, hQa, hQb, rfl⟩
  let ctr : Point 2 := mkPt2 (Q.x + Q.side / 2) (Q.y + Q.side / 2)
  refine ⟨⟨ctr, fun p hp ↦ ?_⟩, ⟨ctr, fun p hp ↦ ?_⟩⟩
  · have hd : dist p ctr ≤ a / 2 := Metric.mem_closedBall.mp hp
    have h0 : |p 0 - ctr 0| ≤ a / 2 := (abs_sub_le_dist_point p ctr 0).trans hd
    have h1 : |p 1 - ctr 1| ≤ a / 2 := (abs_sub_le_dist_point p ctr 1).trans hd
    simp only [ctr, mkPt2_zero, mkPt2_one, abs_le] at h0 h1
    simp only [SetLike.mem_coe, mem_axisSquare_iff]
    constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]
  · simp only [SetLike.mem_coe, mem_axisSquare_iff] at hp
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : (p 0 - ctr 0) ^ 2 + (p 1 - ctr 1) ^ 2 ≤ b ^ 2 := by
      simp only [ctr, mkPt2_zero, mkPt2_one]
      have h0 : |p 0 - (Q.x + Q.side / 2)| ≤ Q.side / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |p 1 - (Q.y + Q.side / 2)| ≤ Q.side / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h0sq : (p 0 - (Q.x + Q.side / 2)) ^ 2 ≤ (Q.side / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (p 0 - (Q.x + Q.side / 2))]
      have h1sq : (p 1 - (Q.y + Q.side / 2)) ^ 2 ≤ (Q.side / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (p 1 - (Q.y + Q.side / 2))]
      nlinarith [Q.side_pos]
    have hsum : ∑ i : Fin 2, ‖(p - ctr) i‖ ^ 2 ≤ b ^ 2 := by
      simpa [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by linarith))

/-- Disks of fixed radius `R > 0` in `ℝ^2` form a similarly sized fat object class with
`(α, β) = (R, R)`. -/
theorem unitDisks_isFat {R : ℝ} (hR : 0 < R) :
    IsFatObjectClass R R
      { s : Set (Point 2) | ∃ D : Disk, D.radius = R ∧ s = (D : Set (Point 2)) } := by
  refine ⟨hR, hR, ?_⟩
  rintro _ ⟨D, hDr, rfl⟩
  exact ⟨⟨D.center, fun p hp ↦ by simpa [SetLike.mem_coe, mem_disk_iff, hDr] using hp⟩,
    ⟨D.center, fun p hp ↦ by simpa [SetLike.mem_coe, mem_disk_iff, hDr] using hp⟩⟩

/-- Similarly sized disks with radius in `[α, β]` (`0 < α ≤ β`) form a similarly sized fat object
class with radii `(α, β)`. -/
theorem similarlySizedDisks_isFat {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    IsFatObjectClass α β
      { s : Set (Point 2) |
        ∃ D : Disk, α ≤ D.radius ∧ D.radius ≤ β ∧ s = (D : Set (Point 2)) } := by
  refine ⟨hα, by linarith, ?_⟩
  rintro _ ⟨D, hDα, hDβ, rfl⟩
  exact ⟨⟨D.center, fun p hp ↦ by
      rw [SetLike.mem_coe, mem_disk_iff]
      exact (Metric.mem_closedBall.mp hp).trans hDα⟩,
    ⟨D.center, fun p hp ↦ by
      rw [Metric.mem_closedBall]
      exact (mem_disk_iff.mp hp).trans hDβ⟩⟩

end Papers.arxiv_2305_03985
