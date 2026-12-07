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

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Voronoi Visibility Maps of 1.5D Terrains

This module defines the fundamental geometric objects from Vahideh Keikha and Maria Saumell,
*On Voronoi visibility maps of 1.5D terrains with multiple viewpoints* (`arXiv:2301.05049`,
Sections 1, 2, 4, and 5):

## Main definitions

* `Point2D`, `mkPoint`: points in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Terrain`: an `x`-monotone polygonal chain of `n ≥ 2` vertices in `ℝ²`, with piecewise-linear
  elevation `Terrain.height` and surface map `Terrain.point`.
* `Terrain.NoThreeCollinear`, `Terrain.NoEdgeOnBisector`, `Terrain.NoTripleEquidistant`,
  `Terrain.GeneralPosition`: the standing general-position assumptions of Section 1.
* `Terrain.Visible`, `Terrain.VisibleRight`, `Terrain.VisibleLeft`, `Terrain.VisibleWithin`:
  mutual visibility, one-sided visibility, and range-limited visibility on a 1.5D terrain.
* `Terrain.viewshed`, `Terrain.visibleRegion`, `Terrain.visibleViewpoints`,
  `Terrain.voronoiViewshed`: viewsheds, visibility maps, colored visibility maps, and Voronoi
  viewsheds $\mathcal{W}_{\mathcal{T}}(p, \mathcal{P})$.
* `Terrain.IsMapEvent`, `Terrain.colVisEvents`, `Terrain.vorVisEvents`,
  `Terrain.colVisComplexity`, `Terrain.vorVisComplexity`: map events and complexities `k_c`, `k_v`.
* `Terrain.IsKClosestVisible`, `Terrain.kVorVisMap`: `k`th-order Voronoi visibility map.
* `Terrain.arcLen`, `Terrain.terrainDist`, `Terrain.linkDist`: Euclidean distance along the terrain
  and link distance (Section 4.2).
* `Terrain.minVisRange`: minimum visibility range `r*` preserving `Vis(T, P)` (Section 5).
-/

public section

namespace Papers.arxiv_2301_05049

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def mkPoint (x y : ℝ) : Point2D :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := by
  rfl

@[simp]
theorem mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := by
  rfl

/-- Coordinate formula for the squared Euclidean distance between two planar points. -/
theorem dist_sq_eq_coords (p q : Point2D) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Two planar points are equal iff both coordinates agree. -/
theorem point2D_ext_iff {p q : Point2D} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Coordinate characterization of membership in the perpendicular bisector of two planar points. -/
theorem mem_perpBisector_iff_dist_sq {p q r : Point2D} :
    r ∈ AffineSubspace.perpBisector p q ↔ dist r p ^ 2 = dist r q ^ 2 := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
  constructor
  · intro h; rw [h]
  · intro h
    have h1 : 0 ≤ dist r p := dist_nonneg
    have h2 : 0 ≤ dist r q := dist_nonneg
    nlinarith

/-- A 1.5D terrain is a strictly `x`-monotone polygonal chain of `n ≥ 2` vertices in `ℝ²`. -/
@[ext]
structure Terrain (n : ℕ) where
  /-- The ordered sequence of vertices of the terrain. -/
  vertices : Fin n → Point2D
  /-- A terrain has at least two vertices (at least one edge). -/
  hn : 2 ≤ n
  /-- Vertex `x`-coordinates are strictly increasing. -/
  strictMono_x : StrictMono (fun i ↦ (vertices i) 0)

namespace Terrain

variable {n : ℕ}

/-- The `x`-coordinate of vertex `i`. -/
def x (T : Terrain n) (i : Fin n) : ℝ := (T.vertices i) 0

/-- The `y`-coordinate (height) of vertex `i`. -/
def y (T : Terrain n) (i : Fin n) : ℝ := (T.vertices i) 1

/-- Index of the leftmost vertex of `T`. -/
def firstIdx (T : Terrain n) : Fin n := ⟨0, by have := T.hn; omega⟩

/-- Index of the rightmost vertex of `T`. -/
def lastIdx (T : Terrain n) : Fin n := ⟨n - 1, by have := T.hn; omega⟩

/-- Minimum `x`-coordinate of the terrain. -/
def xMin (T : Terrain n) : ℝ := T.x T.firstIdx

/-- Maximum `x`-coordinate of the terrain. -/
def xMax (T : Terrain n) : ℝ := T.x T.lastIdx

/-- The closed `x`-projection `[xMin, xMax]` of the terrain. -/
def domain (T : Terrain n) : Set ℝ := Set.Icc T.xMin T.xMax

/-- The open `x`-projection `(xMin, xMax)` of the terrain. -/
def openDomain (T : Terrain n) : Set ℝ := Set.Ioo T.xMin T.xMax

theorem x_strictMono (T : Terrain n) : StrictMono T.x := T.strictMono_x

theorem x_injective (T : Terrain n) : Function.Injective T.x := T.strictMono_x.injective

theorem x_lt_x_iff (T : Terrain n) {i j : Fin n} : T.x i < T.x j ↔ i < j :=
  T.strictMono_x.lt_iff_lt

theorem x_le_x_iff (T : Terrain n) {i j : Fin n} : T.x i ≤ T.x j ↔ i ≤ j :=
  T.strictMono_x.le_iff_le

theorem vertex_zero_eq_x (T : Terrain n) (i : Fin n) : (T.vertices i) 0 = T.x i := by rfl

theorem vertex_one_eq_y (T : Terrain n) (i : Fin n) : (T.vertices i) 1 = T.y i := by rfl

@[simp]
theorem firstIdx_val (T : Terrain n) : T.firstIdx.1 = 0 := by rfl

@[simp]
theorem lastIdx_val (T : Terrain n) : T.lastIdx.1 = n - 1 := by rfl

theorem xMin_eq (T : Terrain n) : T.xMin = T.x T.firstIdx := by rfl

theorem xMax_eq (T : Terrain n) : T.xMax = T.x T.lastIdx := by rfl

theorem domain_eq_Icc (T : Terrain n) : T.domain = Set.Icc T.xMin T.xMax := by rfl

theorem openDomain_eq_Ioo (T : Terrain n) : T.openDomain = Set.Ioo T.xMin T.xMax := by rfl

theorem mem_domain_iff (T : Terrain n) {t : ℝ} : t ∈ T.domain ↔ T.xMin ≤ t ∧ t ≤ T.xMax := by rfl

theorem mem_openDomain_iff (T : Terrain n) {t : ℝ} :
    t ∈ T.openDomain ↔ T.xMin < t ∧ t < T.xMax := by rfl

theorem xMin_le_x (T : Terrain n) (i : Fin n) : T.xMin ≤ T.x i :=
  T.strictMono_x.monotone (Nat.zero_le i.1)

theorem x_le_xMax (T : Terrain n) (i : Fin n) : T.x i ≤ T.xMax :=
  T.strictMono_x.monotone (Nat.le_sub_one_of_lt i.2)

theorem xMin_lt_xMax (T : Terrain n) : T.xMin < T.xMax := by
  apply T.strictMono_x
  change (0 : ℕ) < n - 1
  have := T.hn
  omega

theorem x_mem_domain (T : Terrain n) (i : Fin n) : T.x i ∈ T.domain :=
  ⟨T.xMin_le_x i, T.x_le_xMax i⟩

theorem openDomain_subset_domain (T : Terrain n) : T.openDomain ⊆ T.domain :=
  @Set.Ioo_subset_Icc_self ℝ _ T.xMin T.xMax

/-- Slope of the `k`-th terrain edge from `vertices k` to `vertices (k + 1)`. -/
noncomputable def edgeSlope (T : Terrain n) (k : ℕ) (hk : k + 1 < n) : ℝ :=
  (T.y ⟨k + 1, hk⟩ - T.y ⟨k, by omega⟩) / (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩)

theorem edgeSlope_eq (T : Terrain n) (k : ℕ) (hk : k + 1 < n) :
    T.edgeSlope k hk =
      (T.y ⟨k + 1, hk⟩ - T.y ⟨k, by omega⟩) / (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩) := by rfl

/-- Affine extension of the `k`-th terrain edge evaluated at `t`. -/
noncomputable def edgeLine (T : Terrain n) (k : ℕ) (hk : k + 1 < n) (t : ℝ) : ℝ :=
  T.y ⟨k, by omega⟩ + T.edgeSlope k hk * (t - T.x ⟨k, by omega⟩)

theorem edgeLine_apply (T : Terrain n) (k : ℕ) (hk : k + 1 < n) (t : ℝ) :
    T.edgeLine k hk t = T.y ⟨k, by omega⟩ + T.edgeSlope k hk * (t - T.x ⟨k, by omega⟩) := by rfl

theorem edgeLine_sub (T : Terrain n) (k : ℕ) (hk : k + 1 < n) (s t : ℝ) :
    T.edgeLine k hk t - T.edgeLine k hk s = T.edgeSlope k hk * (t - s) := by
  simp only [T.edgeLine_apply]
  ring

theorem edgeLine_left (T : Terrain n) (k : ℕ) (hk : k + 1 < n) :
    T.edgeLine k hk (T.x ⟨k, by omega⟩) = T.y ⟨k, by omega⟩ := by
  simp [T.edgeLine_apply]

theorem edgeLine_right (T : Terrain n) (k : ℕ) (hk : k + 1 < n) :
    T.edgeLine k hk (T.x ⟨k + 1, hk⟩) = T.y ⟨k + 1, hk⟩ := by
  have hdx : T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩ ≠ 0 := by
    have hlt : T.x ⟨k, by omega⟩ < T.x ⟨k + 1, hk⟩ := T.strictMono_x (by simp)
    linarith
  unfold edgeLine edgeSlope
  field_simp [hdx]
  ring

/-- The closed `k`-th terrain edge as a line segment in `ℝ²`. -/
def edge (T : Terrain n) (k : ℕ) (hk : k + 1 < n) : Set Point2D :=
  segment ℝ (T.vertices ⟨k, by omega⟩) (T.vertices ⟨k + 1, hk⟩)

/-- Recursive helper locating the edge index `k ∈ {0, ..., n - 2}` covering `t`. -/
private noncomputable def findEdgeAux (T : Terrain n) (t : ℝ) :
    (k : ℕ) → k + 1 < n → Fin (n - 1)
  | 0, hk => ⟨0, by omega⟩
  | k + 1, hk =>
      by
        classical
        exact if T.x ⟨k + 1, by omega⟩ ≤ t then ⟨k + 1, by omega⟩
          else T.findEdgeAux t k (by omega)

/-- Edge index `k < n - 1` associated with `x`-coordinate `t` (the largest `k ≤ n - 2` with
`T.x k ≤ t`, or `0` if `t < T.xMin`). -/
noncomputable def edgeIndex (T : Terrain n) (t : ℝ) : Fin (n - 1) :=
  T.findEdgeAux t (n - 2) (by have := T.hn; omega)

private theorem findEdgeAux_le (T : Terrain n) (t : ℝ) :
    ∀ (k : ℕ) (hk : k + 1 < n), (T.findEdgeAux t k hk).1 ≤ k
  | 0, _ => le_rfl
  | k + 1, hk => by
    classical
    simp only [findEdgeAux]
    split_ifs
    · exact le_rfl
    · exact le_trans (findEdgeAux_le T t k (by omega)) (Nat.le_succ k)

private theorem findEdgeAux_eq_of_mem (T : Terrain n) {t : ℝ} :
    ∀ (m : ℕ) (hm : m + 1 < n) {k : ℕ} (hk : k ≤ m),
      T.x ⟨k, by omega⟩ ≤ t → t < T.x ⟨k + 1, by omega⟩ →
      (T.findEdgeAux t m hm).1 = k
  | 0, hm, k, hk, _, _ => by
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | m + 1, hm, k, hk, hlo, hhi => by
    classical
    simp only [findEdgeAux]
    by_cases hkm : k = m + 1
    · subst hkm
      simp only [hlo, ↓reduceIte]
    · have hkle : k ≤ m := by omega
      have hlt : t < T.x ⟨m + 1, by omega⟩ := by
        calc t < T.x ⟨k + 1, by omega⟩ := hhi
          _ ≤ T.x ⟨m + 1, by omega⟩ := T.strictMono_x.monotone (by simp; omega)
      simp only [not_le.mpr hlt, ↓reduceIte]
      exact findEdgeAux_eq_of_mem T m (by omega) hkle hlo hhi

private theorem findEdgeAux_eq_top (T : Terrain n) {t : ℝ}
    (k : ℕ) (hk : k + 1 < n) (h : T.x ⟨k, by omega⟩ ≤ t) :
    (T.findEdgeAux t k hk).1 = k := by
  cases k with
  | zero => rfl
  | succ m =>
    classical
    simp only [findEdgeAux, h, ↓reduceIte]

theorem edgeIndex_eq_of_mem (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (hlo : T.x ⟨k, by omega⟩ ≤ t) (hhi : t < T.x ⟨k + 1, hk⟩) :
    (T.edgeIndex t).1 = k :=
  T.findEdgeAux_eq_of_mem (n - 2) (by have := T.hn; omega) (by omega) hlo hhi

theorem edgeIndex_eq_last (T : Terrain n) {t : ℝ}
    (h : T.x ⟨n - 2, by have := T.hn; omega⟩ ≤ t) :
    (T.edgeIndex t).1 = n - 2 :=
  T.findEdgeAux_eq_top (n - 2) (by have := T.hn; omega) h

/-- Piecewise-linear height `τ(t)` of the 1.5D terrain at horizontal coordinate `t`. -/
noncomputable def height (T : Terrain n) (t : ℝ) : ℝ :=
  let k := T.edgeIndex t
  T.edgeLine k.1 (by have := T.hn; omega) t

theorem height_eq_edgeLine (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (hlo : T.x ⟨k, by omega⟩ ≤ t) (hhi : t ≤ T.x ⟨k + 1, hk⟩) :
    T.height t = T.edgeLine k hk t := by
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · have hidx : (T.edgeIndex t).1 = k := T.edgeIndex_eq_of_mem hk hlo hlt
    simp only [height, hidx]
  · by_cases hlast : k + 1 = n - 1
    · have hk_eq : k = n - 2 := by omega
      have hidx : (T.edgeIndex (T.x ⟨k + 1, hk⟩)).1 = n - 2 := by
        apply T.edgeIndex_eq_last
        exact T.strictMono_x.monotone (by simp; omega)
      simp only [height, hidx]
      subst hk_eq
      rfl
    · have hk2 : k + 2 < n := by omega
      have hidx : (T.edgeIndex (T.x ⟨k + 1, hk⟩)).1 = k + 1 := by
        apply T.edgeIndex_eq_of_mem hk2 le_rfl
        exact T.strictMono_x (by simp)
      simp only [height, hidx]
      rw [T.edgeLine_left (k + 1) hk2, T.edgeLine_right k hk]

@[simp]
theorem height_vertex (T : Terrain n) (i : Fin n) : T.height (T.x i) = T.y i := by
  by_cases hi : i.1 + 1 < n
  · rw [T.height_eq_edgeLine hi le_rfl
      (T.strictMono_x.monotone (show i ≤ ⟨i.1 + 1, hi⟩ from Nat.le_succ i.1)),
      T.edgeLine_left i.1 hi]
  · have hi_eq : i.1 = n - 1 := by omega
    have hk : n - 2 + 1 < n := by have := T.hn; omega
    have hidx_eq : (⟨n - 2 + 1, hk⟩ : Fin n) = i := by
      ext
      simp only [hi_eq]
      have := T.hn
      omega
    have hlo : T.x ⟨n - 2, by have := T.hn; omega⟩ ≤ T.x i :=
      T.strictMono_x.monotone (show n - 2 ≤ i.1 by have := T.hn; omega)
    have hhi : T.x i ≤ T.x ⟨n - 2 + 1, hk⟩ := by rw [hidx_eq]
    rw [T.height_eq_edgeLine hk hlo hhi, ← hidx_eq, T.edgeLine_right (n - 2) hk]

/-- For `t ≤ T.xMin`, `T.height t` agrees with the affine extension of the first terrain edge. -/
theorem height_eq_first_edgeLine_of_le (T : Terrain n) {t : ℝ} (ht : t ≤ T.xMin) :
    T.height t = T.edgeLine 0 (by have := T.hn; omega) t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hidx : (T.edgeIndex t).1 = 0 := by
      suffices ∀ m (hm : m + 1 < n), (T.findEdgeAux t m hm).1 = 0 by
        exact this (n - 2) (by have := T.hn; omega)
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hlt_m : t < T.x ⟨m + 1, by omega⟩ := lt_of_lt_of_le hlt (T.xMin_le_x _)
        classical
        simp only [findEdgeAux, not_le.mpr hlt_m, ↓reduceIte]
        exact ih (by omega)
    simp only [height, hidx]
  · exact T.height_eq_edgeLine (by have := T.hn; omega) le_rfl
      (T.strictMono_x.monotone (show (⟨0, _⟩ : Fin n) ≤ ⟨1, _⟩ by simp))

/-- For `t ≥ T.x (n - 2)`, `T.height t` agrees with the affine extension of the last edge. -/
theorem height_eq_last_edgeLine_of_ge (T : Terrain n) {t : ℝ}
    (ht : T.x ⟨n - 2, by have := T.hn; omega⟩ ≤ t) :
    T.height t = T.edgeLine (n - 2) (by have := T.hn; omega) t := by
  have hidx : (T.edgeIndex t).1 = n - 2 := T.edgeIndex_eq_last ht
  simp only [height, hidx]

/-- The unique point `(t, τ(t))` on the terrain at horizontal coordinate `t`. -/
noncomputable def point (T : Terrain n) (t : ℝ) : Point2D :=
  mkPoint t (T.height t)

@[simp]
theorem point_zero (T : Terrain n) (t : ℝ) : (T.point t) 0 = t := by rfl

@[simp]
theorem point_one (T : Terrain n) (t : ℝ) : (T.point t) 1 = T.height t := by rfl

@[simp]
theorem point_vertex (T : Terrain n) (i : Fin n) : T.point (T.x i) = T.vertices i := by
  rw [point2D_ext_iff]
  exact ⟨rfl, T.height_vertex i⟩

/-- Coordinate formula for the squared Euclidean distance from a terrain point to a vertex. -/
theorem dist_point_vertex_sq (T : Terrain n) (t : ℝ) (i : Fin n) :
    dist (T.point t) (T.vertices i) ^ 2 = (t - T.x i) ^ 2 + (T.height t - T.y i) ^ 2 := by
  rw [dist_sq_eq_coords, T.point_zero, T.point_one, T.vertex_zero_eq_x, T.vertex_one_eq_y]

/-- Coordinate formula for membership of `T.point t` in `perpBisector (vertices i) (vertices j)`. -/
theorem point_mem_perpBisector_iff (T : Terrain n) (t : ℝ) (i j : Fin n) :
    T.point t ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) ↔
      (t - T.x i) ^ 2 + (T.height t - T.y i) ^ 2 = (t - T.x j) ^ 2 + (T.height t - T.y j) ^ 2 := by
  rw [mem_perpBisector_iff_dist_sq, T.dist_point_vertex_sq, T.dist_point_vertex_sq]

/-- The terrain surface as a subset of `ℝ²`. -/
noncomputable def surface (T : Terrain n) : Set Point2D :=
  T.point '' T.domain

theorem vertex_mem_surface (T : Terrain n) (i : Fin n) : T.vertices i ∈ T.surface :=
  ⟨T.x i, T.x_mem_domain i, T.point_vertex i⟩

theorem edge_eq_image_point (T : Terrain n) (k : ℕ) (hk : k + 1 < n) :
    T.edge k hk = T.point '' Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) := by
  have hdx : 0 < T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩ := by
    have hlt : T.x ⟨k, by omega⟩ < T.x ⟨k + 1, hk⟩ :=
      T.x_strictMono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by simp)
    linarith
  ext w
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hx_val : (a • T.vertices ⟨k, by omega⟩ + b • T.vertices ⟨k + 1, hk⟩) 0 =
        a * T.x ⟨k, by omega⟩ + b * T.x ⟨k + 1, hk⟩ := by
      simp [x]
    have hy_val : (a • T.vertices ⟨k, by omega⟩ + b • T.vertices ⟨k + 1, hk⟩) 1 =
        a * T.y ⟨k, by omega⟩ + b * T.y ⟨k + 1, hk⟩ := by
      simp [y]
    set t := a * T.x ⟨k, by omega⟩ + b * T.x ⟨k + 1, hk⟩
    have hsub : t - T.x ⟨k, by omega⟩ = b * (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩) := by
      dsimp only [t]
      calc a * T.x ⟨k, by omega⟩ + b * T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩
          = (1 - b) * T.x ⟨k, by omega⟩ + b * T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩ := by
              rw [show a = 1 - b by linarith]
        _ = b * (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩) := by ring
    have hlo : T.x ⟨k, by omega⟩ ≤ t := by
      have : 0 ≤ b * (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩) := mul_nonneg hb (le_of_lt hdx)
      linarith
    have hhi : t ≤ T.x ⟨k + 1, hk⟩ := by
      have : b * (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩) ≤
          1 * (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hdx)
      linarith
    refine ⟨t, ⟨hlo, hhi⟩, ?_⟩
    rw [point2D_ext_iff, point_zero, point_one, hx_val, hy_val,
      T.height_eq_edgeLine hk hlo hhi]
    refine ⟨rfl, ?_⟩
    unfold edgeLine edgeSlope
    rw [hsub]
    have hdx_ne : T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩ ≠ 0 := ne_of_gt hdx
    field_simp [hdx_ne]
    rw [show a = 1 - b by linarith]
    ring
  · rintro ⟨t, ⟨hlo, hhi⟩, rfl⟩
    set b := (t - T.x ⟨k, by omega⟩) / (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩)
    set a := 1 - b
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hdx)
    have hb1 : b ≤ 1 := (div_le_one hdx).mpr (by linarith)
    refine ⟨a, b, by linarith, hb0, by ring, ?_⟩
    rw [point2D_ext_iff, point_zero, point_one, T.height_eq_edgeLine hk hlo hhi]
    have hdx_ne : T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩ ≠ 0 := ne_of_gt hdx
    constructor
    · change a * T.x ⟨k, by omega⟩ + b * T.x ⟨k + 1, hk⟩ = t
      dsimp only [a, b]
      field_simp [hdx_ne]
      ring
    · change a * T.y ⟨k, by omega⟩ + b * T.y ⟨k + 1, hk⟩ = T.edgeLine k hk t
      dsimp only [a, b, edgeLine, edgeSlope]
      field_simp [hdx_ne]
      ring

/-! ### Standing General-Position Assumptions (Section 1) -/

/-- No three distinct vertices of the terrain are collinear. -/
def NoThreeCollinear (T : Terrain n) : Prop :=
  ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
    ¬ Collinear ℝ ({T.vertices i, T.vertices j, T.vertices k} : Set Point2D)

/-- No edge of the terrain is contained in the perpendicular bisector of two distinct viewpoints. -/
def NoEdgeOnBisector (T : Terrain n) (P : Finset (Fin n)) : Prop :=
  ∀ (k : Fin (n - 1)), ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
    ¬ (T.edge k.1 (by have := T.hn; omega) ⊆
        (AffineSubspace.perpBisector (T.vertices i) (T.vertices j) : Set Point2D))

/-- No point on the terrain is equidistant from three or more distinct viewpoints. -/
def NoTripleEquidistant (T : Terrain n) (P : Finset (Fin n)) : Prop :=
  ∀ t ∈ T.domain, ∀ i ∈ P, ∀ j ∈ P, ∀ l ∈ P, i ≠ j → j ≠ l → i ≠ l →
    ¬ (dist (T.point t) (T.vertices i) = dist (T.point t) (T.vertices j) ∧
        dist (T.point t) (T.vertices j) = dist (T.point t) (T.vertices l))

/-- Combined standing general-position assumptions of Section 1. -/
def GeneralPosition (T : Terrain n) (P : Finset (Fin n)) : Prop :=
  T.NoThreeCollinear ∧ T.NoEdgeOnBisector P ∧ T.NoTripleEquidistant P

theorem noThreeCollinear_iff (T : Terrain n) :
    T.NoThreeCollinear ↔
      ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
        ¬ Collinear ℝ ({T.vertices i, T.vertices j, T.vertices k} : Set Point2D) := by rfl

theorem noEdgeOnBisector_iff (T : Terrain n) (P : Finset (Fin n)) :
    T.NoEdgeOnBisector P ↔
      ∀ (k : Fin (n - 1)), ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
        ¬ (T.edge k.1 (by have := T.hn; omega) ⊆
            (AffineSubspace.perpBisector (T.vertices i) (T.vertices j) : Set Point2D)) := by
  rfl

theorem noTripleEquidistant_iff (T : Terrain n) (P : Finset (Fin n)) :
    T.NoTripleEquidistant P ↔
      ∀ t ∈ T.domain, ∀ i ∈ P, ∀ j ∈ P, ∀ l ∈ P, i ≠ j → j ≠ l → i ≠ l →
        ¬ (dist (T.point t) (T.vertices i) = dist (T.point t) (T.vertices j) ∧
            dist (T.point t) (T.vertices j) = dist (T.point t) (T.vertices l)) := by rfl

theorem generalPosition_iff (T : Terrain n) (P : Finset (Fin n)) :
    T.GeneralPosition P ↔
      T.NoThreeCollinear ∧ T.NoEdgeOnBisector P ∧ T.NoTripleEquidistant P := by rfl

theorem GeneralPosition.noThreeCollinear {T : Terrain n} {P : Finset (Fin n)}
    (h : T.GeneralPosition P) : T.NoThreeCollinear := h.1

theorem GeneralPosition.noEdgeOnBisector {T : Terrain n} {P : Finset (Fin n)}
    (h : T.GeneralPosition P) : T.NoEdgeOnBisector P := h.2.1

theorem GeneralPosition.noTripleEquidistant {T : Terrain n} {P : Finset (Fin n)}
    (h : T.GeneralPosition P) : T.NoTripleEquidistant P := h.2.2

theorem NoThreeCollinear.not_collinear {T : Terrain n} (h : T.NoThreeCollinear)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ ({T.vertices i, T.vertices j, T.vertices k} : Set Point2D) :=
  h i j k hij hjk hik

theorem NoEdgeOnBisector.not_subset {T : Terrain n} {P : Finset (Fin n)}
    (h : T.NoEdgeOnBisector P) (k : Fin (n - 1)) {i j : Fin n} (hi : i ∈ P) (hj : j ∈ P)
    (hij : i ≠ j) :
    ¬ (T.edge k.1 (by have := T.hn; omega) ⊆
        (AffineSubspace.perpBisector (T.vertices i) (T.vertices j) : Set Point2D)) :=
  h k i hi j hj hij

theorem NoTripleEquidistant.not_eq {T : Terrain n} {P : Finset (Fin n)}
    (h : T.NoTripleEquidistant P) {t : ℝ} (ht : t ∈ T.domain)
    {i j l : Fin n} (hi : i ∈ P) (hj : j ∈ P) (hl : l ∈ P)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    ¬ (dist (T.point t) (T.vertices i) = dist (T.point t) (T.vertices j) ∧
        dist (T.point t) (T.vertices j) = dist (T.point t) (T.vertices l)) :=
  h t ht i hi j hj l hl hij hjl hil

/-! ### Visibility, Viewsheds, and Visibility Maps (Sections 1, 2, 4, 5) -/

/-- Two terrain points at `x`-coordinates `s` and `t` are mutually visible iff the closed segment
connecting them contains no point strictly below the terrain. -/
def Visible (T : Terrain n) (s t : ℝ) : Prop :=
  s ∈ T.domain ∧ t ∈ T.domain ∧
    ∀ w ∈ segment ℝ (T.point s) (T.point t), T.height (w 0) ≤ w 1

theorem visible_iff (T : Terrain n) {s t : ℝ} :
    T.Visible s t ↔
      s ∈ T.domain ∧ t ∈ T.domain ∧
        ∀ w ∈ segment ℝ (T.point s) (T.point t), T.height (w 0) ≤ w 1 := by rfl

theorem Visible.left_mem_domain {T : Terrain n} {s t : ℝ} (h : T.Visible s t) : s ∈ T.domain := h.1

theorem Visible.right_mem_domain {T : Terrain n} {s t : ℝ} (h : T.Visible s t) : t ∈ T.domain :=
  h.2.1

theorem Visible.symm {T : Terrain n} {s t : ℝ} (h : T.Visible s t) : T.Visible t s := by
  refine ⟨h.2.1, h.1, fun w hw ↦ h.2.2 w ?_⟩
  rwa [segment_symm]

theorem visible_comm (T : Terrain n) (s t : ℝ) : T.Visible s t ↔ T.Visible t s :=
  ⟨Visible.symm, Visible.symm⟩

theorem visible_self {T : Terrain n} {s : ℝ} (hs : s ∈ T.domain) : T.Visible s s := by
  refine ⟨hs, hs, fun w hw ↦ ?_⟩
  rw [segment_same] at hw
  rw [Set.mem_singleton_iff.mp hw]
  simp

/-- One-sided rightward visibility: viewpoint `i` can only see itself and points to its right. -/
def VisibleRight (T : Terrain n) (i : Fin n) (t : ℝ) : Prop :=
  T.x i ≤ t ∧ T.Visible (T.x i) t

theorem visibleRight_iff (T : Terrain n) {i : Fin n} {t : ℝ} :
    T.VisibleRight i t ↔ T.x i ≤ t ∧ T.Visible (T.x i) t := by rfl

/-- One-sided leftward visibility: viewpoint `i` can only see itself and points to its left. -/
def VisibleLeft (T : Terrain n) (i : Fin n) (t : ℝ) : Prop :=
  t ≤ T.x i ∧ T.Visible (T.x i) t

theorem visibleLeft_iff (T : Terrain n) {i : Fin n} {t : ℝ} :
    T.VisibleLeft i t ↔ t ≤ T.x i ∧ T.Visible (T.x i) t := by rfl

/-- Range-limited visibility: viewpoint `i` sees `T.point t` within Euclidean distance `r`. -/
def VisibleWithin (T : Terrain n) (r : ℝ) (i : Fin n) (t : ℝ) : Prop :=
  T.Visible (T.x i) t ∧ dist (T.vertices i) (T.point t) ≤ r

theorem visibleWithin_iff (T : Terrain n) {r : ℝ} {i : Fin n} {t : ℝ} :
    T.VisibleWithin r i t ↔ T.Visible (T.x i) t ∧ dist (T.vertices i) (T.point t) ≤ r := by rfl

/-- The viewshed of viewpoint `i`: all `x`-coordinates on `T` visible from `vertices i`. -/
def viewshed (T : Terrain n) (i : Fin n) : Set ℝ :=
  {t | T.Visible (T.x i) t}

theorem mem_viewshed_iff (T : Terrain n) {i : Fin n} {t : ℝ} :
    t ∈ T.viewshed i ↔ T.Visible (T.x i) t := by rfl

/-- The visible region of `Vis(T, P)`. -/
def visibleRegion (T : Terrain n) (P : Finset (Fin n)) : Set ℝ :=
  {t ∈ T.domain | ∃ i ∈ P, T.Visible (T.x i) t}

theorem mem_visibleRegion_iff (T : Terrain n) {P : Finset (Fin n)} {t : ℝ} :
    t ∈ T.visibleRegion P ↔ t ∈ T.domain ∧ ∃ i ∈ P, T.Visible (T.x i) t := by rfl

/-- The visible region of `Vis(T, P^r)` under visibility range `r`. -/
def visibleRegionWithin (T : Terrain n) (P : Finset (Fin n)) (r : ℝ) : Set ℝ :=
  {t ∈ T.domain | ∃ i ∈ P, T.VisibleWithin r i t}

theorem mem_visibleRegionWithin_iff (T : Terrain n) {P : Finset (Fin n)} {r t : ℝ} :
    t ∈ T.visibleRegionWithin P r ↔ t ∈ T.domain ∧ ∃ i ∈ P, T.VisibleWithin r i t := by rfl

/-- The finite set of viewpoints in `P` visible from `T.point t`. -/
noncomputable def visibleFinset (T : Terrain n) (P : Finset (Fin n)) (t : ℝ) : Finset (Fin n) := by
  classical
  exact P.filter (fun i ↦ T.Visible (T.x i) t)

/-- The finite set of viewpoints in `P_r` visible from `T.point t` (rightward visibility). -/
noncomputable def visibleFinsetRight (T : Terrain n) (P : Finset (Fin n)) (t : ℝ) :
    Finset (Fin n) := by
  classical
  exact P.filter (fun i ↦ T.VisibleRight i t)

/-- The finite set of viewpoints in `P_ℓ` visible from `T.point t` (leftward visibility). -/
noncomputable def visibleFinsetLeft (T : Terrain n) (P : Finset (Fin n)) (t : ℝ) :
    Finset (Fin n) := by
  classical
  exact P.filter (fun i ↦ T.VisibleLeft i t)

@[simp]
theorem mem_visibleFinset {T : Terrain n} {P : Finset (Fin n)} {t : ℝ} {i : Fin n} :
    i ∈ T.visibleFinset P t ↔ i ∈ P ∧ T.Visible (T.x i) t := by
  classical
  simp [visibleFinset]

@[simp]
theorem mem_visibleFinsetRight {T : Terrain n} {P : Finset (Fin n)} {t : ℝ} {i : Fin n} :
    i ∈ T.visibleFinsetRight P t ↔ i ∈ P ∧ T.VisibleRight i t := by
  classical
  simp [visibleFinsetRight]

@[simp]
theorem mem_visibleFinsetLeft {T : Terrain n} {P : Finset (Fin n)} {t : ℝ} {i : Fin n} :
    i ∈ T.visibleFinsetLeft P t ↔ i ∈ P ∧ T.VisibleLeft i t := by
  classical
  simp [visibleFinsetLeft]

/-- The Voronoi viewshed `W_T(p_i, P)` of viewpoint `i`: points visible from `i` that are strictly
closer to `vertices i` than to any other visible viewpoint in `P`. -/
def voronoiViewshed (T : Terrain n) (P : Finset (Fin n)) (i : Fin n) : Set ℝ :=
  {t | i ∈ P ∧ T.Visible (T.x i) t ∧
    ∀ j ∈ P, j ≠ i → T.Visible (T.x j) t →
      dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t)}

theorem mem_voronoiViewshed_iff (T : Terrain n) {P : Finset (Fin n)} {i : Fin n} {t : ℝ} :
    t ∈ T.voronoiViewshed P i ↔
      i ∈ P ∧ T.Visible (T.x i) t ∧
        ∀ j ∈ P, j ≠ i → T.Visible (T.x j) t →
          dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t) := by rfl

/-- The one-sided rightward Voronoi viewshed `W_T(p_i, P_r)`. -/
def voronoiViewshedRight (T : Terrain n) (P : Finset (Fin n)) (i : Fin n) : Set ℝ :=
  {t | i ∈ P ∧ T.VisibleRight i t ∧
    ∀ j ∈ P, j ≠ i → T.VisibleRight j t →
      dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t)}

theorem mem_voronoiViewshedRight_iff (T : Terrain n) {P : Finset (Fin n)} {i : Fin n} {t : ℝ} :
    t ∈ T.voronoiViewshedRight P i ↔
      i ∈ P ∧ T.VisibleRight i t ∧
        ∀ j ∈ P, j ≠ i → T.VisibleRight j t →
          dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t) := by rfl

/-- The one-sided leftward Voronoi viewshed `W_T(p_i, P_ℓ)`. -/
def voronoiViewshedLeft (T : Terrain n) (P : Finset (Fin n)) (i : Fin n) : Set ℝ :=
  {t | i ∈ P ∧ T.VisibleLeft i t ∧
    ∀ j ∈ P, j ≠ i → T.VisibleLeft j t →
      dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t)}

theorem mem_voronoiViewshedLeft_iff (T : Terrain n) {P : Finset (Fin n)} {i : Fin n} {t : ℝ} :
    t ∈ T.voronoiViewshedLeft P i ↔
      i ∈ P ∧ T.VisibleLeft i t ∧
        ∀ j ∈ P, j ≠ i → T.VisibleLeft j t →
          dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t) := by rfl

theorem vertex_mem_voronoiViewshed {T : Terrain n} {P : Finset (Fin n)} {i : Fin n} (hi : i ∈ P) :
    T.x i ∈ T.voronoiViewshed P i := by
  refine ⟨hi, T.visible_self (T.x_mem_domain i), fun j _ hji _ ↦ ?_⟩
  rw [T.point_vertex i, dist_self]
  exact dist_pos.mpr fun h ↦ hji (T.x_injective (by
    have h0 := congrArg (fun p : Point2D ↦ p 0) h
    simpa [x] using h0))

/-- Pointwise Voronoi label: `some i` when `t` lies in the Voronoi viewshed of `i`, else `none`. -/
noncomputable def vorVisOwner (T : Terrain n) (P : Finset (Fin n)) (t : ℝ) : Option (Fin n) := by
  classical
  exact if h : ∃ i, t ∈ T.voronoiViewshed P i then some h.choose else none

/-- Pointwise rightward Voronoi label for `VorVis(T, P_r)`. -/
noncomputable def vorVisOwnerRight (T : Terrain n) (P : Finset (Fin n)) (t : ℝ) :
    Option (Fin n) := by
  classical
  exact if h : ∃ i, t ∈ T.voronoiViewshedRight P i then some h.choose else none

/-- Pointwise leftward Voronoi label for `VorVis(T, P_ℓ)`. -/
noncomputable def vorVisOwnerLeft (T : Terrain n) (P : Finset (Fin n)) (t : ℝ) :
    Option (Fin n) := by
  classical
  exact if h : ∃ i, t ∈ T.voronoiViewshedLeft P i then some h.choose else none

theorem vorVisOwner_eq_some_iff {T : Terrain n} {P : Finset (Fin n)} {t : ℝ} {i : Fin n} :
    T.vorVisOwner P t = some i ↔ t ∈ T.voronoiViewshed P i := by
  classical
  constructor
  · intro h
    simp only [vorVisOwner] at h
    split_ifs at h with hex
    · cases h
      exact hex.choose_spec
  · intro hi
    have hex : ∃ j, t ∈ T.voronoiViewshed P j := ⟨i, hi⟩
    simp only [vorVisOwner, hex, ↓reduceDIte, Option.some.injEq]
    by_contra hne
    have hch := hex.choose_spec
    have hlt1 := hch.2.2 i hi.1 (Ne.symm hne) hi.2.1
    have hlt2 := hi.2.2 hex.choose hch.1 hne hch.2.1
    linarith

theorem vorVisOwnerRight_eq_some_iff {T : Terrain n} {P : Finset (Fin n)} {t : ℝ} {i : Fin n} :
    T.vorVisOwnerRight P t = some i ↔ t ∈ T.voronoiViewshedRight P i := by
  classical
  constructor
  · intro h
    simp only [vorVisOwnerRight] at h
    split_ifs at h with hex
    · cases h
      exact hex.choose_spec
  · intro hi
    have hex : ∃ j, t ∈ T.voronoiViewshedRight P j := ⟨i, hi⟩
    simp only [vorVisOwnerRight, hex, ↓reduceDIte, Option.some.injEq]
    by_contra hne
    have hch := hex.choose_spec
    have hlt1 := hch.2.2 i hi.1 (Ne.symm hne) hi.2.1
    have hlt2 := hi.2.2 hex.choose hch.1 hne hch.2.1
    linarith

theorem vorVisOwnerLeft_eq_some_iff {T : Terrain n} {P : Finset (Fin n)} {t : ℝ} {i : Fin n} :
    T.vorVisOwnerLeft P t = some i ↔ t ∈ T.voronoiViewshedLeft P i := by
  classical
  constructor
  · intro h
    simp only [vorVisOwnerLeft] at h
    split_ifs at h with hex
    · cases h
      exact hex.choose_spec
  · intro hi
    have hex : ∃ j, t ∈ T.voronoiViewshedLeft P j := ⟨i, hi⟩
    simp only [vorVisOwnerLeft, hex, ↓reduceDIte, Option.some.injEq]
    by_contra hne
    have hch := hex.choose_spec
    have hlt1 := hch.2.2 i hi.1 (Ne.symm hne) hi.2.1
    have hlt2 := hi.2.2 hex.choose hch.1 hne hch.2.1
    linarith

/-! ### Events and Diagram Complexities `k_c` and `k_v` -/

/-- An interior point `q ∈ (xMin, xMax)` is an event of a diagram `f : ℝ → α` if in every
neighborhood of `q` there are points strictly to the left and strictly to the right of `q` with
different diagram labels. -/
def IsMapEvent {α : Type*} (T : Terrain n) (f : ℝ → α) (q : ℝ) : Prop :=
  q ∈ T.openDomain ∧
    ∀ ε > 0, ∃ t₁ ∈ Set.Ioo (q - ε) q, ∃ t₂ ∈ Set.Ioo q (q + ε),
      t₁ ∈ T.domain ∧ t₂ ∈ T.domain ∧ f t₁ ≠ f t₂

theorem isMapEvent_iff {α : Type*} (T : Terrain n) {f : ℝ → α} {q : ℝ} :
    T.IsMapEvent f q ↔
      q ∈ T.openDomain ∧
        ∀ ε > 0, ∃ t₁ ∈ Set.Ioo (q - ε) q, ∃ t₂ ∈ Set.Ioo q (q + ε),
          t₁ ∈ T.domain ∧ t₂ ∈ T.domain ∧ f t₁ ≠ f t₂ := by rfl

/-- The set of `x`-coordinates of all vertices of `T`. -/
def vertexXs (T : Terrain n) : Set ℝ := Set.range T.x

theorem mem_vertexXs_iff (T : Terrain n) {q : ℝ} : q ∈ T.vertexXs ↔ ∃ i : Fin n, T.x i = q := by rfl

/-- Event points of `ColVis(T, P)`. -/
def colVisEvents (T : Terrain n) (P : Finset (Fin n)) : Set ℝ :=
  {q | T.IsMapEvent (T.visibleFinset P) q}

theorem mem_colVisEvents_iff (T : Terrain n) {P : Finset (Fin n)} {q : ℝ} :
    q ∈ T.colVisEvents P ↔ T.IsMapEvent (T.visibleFinset P) q := by rfl

/-- Event points of `ColVis(T, P_r)`. -/
def colVisEventsRight (T : Terrain n) (P : Finset (Fin n)) : Set ℝ :=
  {q | T.IsMapEvent (T.visibleFinsetRight P) q}

theorem mem_colVisEventsRight_iff (T : Terrain n) {P : Finset (Fin n)} {q : ℝ} :
    q ∈ T.colVisEventsRight P ↔ T.IsMapEvent (T.visibleFinsetRight P) q := by rfl

/-- Event points of `ColVis(T, P_ℓ)`. -/
def colVisEventsLeft (T : Terrain n) (P : Finset (Fin n)) : Set ℝ :=
  {q | T.IsMapEvent (T.visibleFinsetLeft P) q}

theorem mem_colVisEventsLeft_iff (T : Terrain n) {P : Finset (Fin n)} {q : ℝ} :
    q ∈ T.colVisEventsLeft P ↔ T.IsMapEvent (T.visibleFinsetLeft P) q := by rfl

/-- Event points of `VorVis(T, P)`. -/
def vorVisEvents (T : Terrain n) (P : Finset (Fin n)) : Set ℝ :=
  {q | T.IsMapEvent (T.vorVisOwner P) q}

theorem mem_vorVisEvents_iff (T : Terrain n) {P : Finset (Fin n)} {q : ℝ} :
    q ∈ T.vorVisEvents P ↔ T.IsMapEvent (T.vorVisOwner P) q := by rfl

/-- Event points of `VorVis(T, P_r)`. -/
def vorVisEventsRight (T : Terrain n) (P : Finset (Fin n)) : Set ℝ :=
  {q | T.IsMapEvent (T.vorVisOwnerRight P) q}

theorem mem_vorVisEventsRight_iff (T : Terrain n) {P : Finset (Fin n)} {q : ℝ} :
    q ∈ T.vorVisEventsRight P ↔ T.IsMapEvent (T.vorVisOwnerRight P) q := by rfl

/-- Event points of `VorVis(T, P_ℓ)`. -/
def vorVisEventsLeft (T : Terrain n) (P : Finset (Fin n)) : Set ℝ :=
  {q | T.IsMapEvent (T.vorVisOwnerLeft P) q}

theorem mem_vorVisEventsLeft_iff (T : Terrain n) {P : Finset (Fin n)} {q : ℝ} :
    q ∈ T.vorVisEventsLeft P ↔ T.IsMapEvent (T.vorVisOwnerLeft P) q := by rfl

/-- Total complexity `k_c` of `ColVis(T, P)` (terrain vertices plus event points, per Section 1). -/
noncomputable def colVisComplexity (T : Terrain n) (P : Finset (Fin n)) : ℕ :=
  (T.vertexXs ∪ T.colVisEvents P).ncard

/-- Total complexity `k_v` of `VorVis(T, P)` (terrain vertices plus event points, per Section 1). -/
noncomputable def vorVisComplexity (T : Terrain n) (P : Finset (Fin n)) : ℕ :=
  (T.vertexXs ∪ T.vorVisEvents P).ncard

theorem colVisComplexity_eq (T : Terrain n) (P : Finset (Fin n)) :
    T.colVisComplexity P = (T.vertexXs ∪ T.colVisEvents P).ncard := by rfl

theorem vorVisComplexity_eq (T : Terrain n) (P : Finset (Fin n)) :
    T.vorVisComplexity P = (T.vertexXs ∪ T.vorVisEvents P).ncard := by rfl

theorem vertexXs_finite (T : Terrain n) : T.vertexXs.Finite :=
  Set.finite_range T.x

theorem vertexXs_ncard (T : Terrain n) : T.vertexXs.ncard = n := by
  rw [vertexXs, Set.ncard_range_of_injective T.x_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### Higher-Order Voronoi Visibility Maps (Section 4.1) -/

/-- `S` is the unique set of `min k |V(t)|` strictly closest visible viewpoints at `T.point t`. -/
def IsKClosestVisible (T : Terrain n) (P : Finset (Fin n)) (k : ℕ) (t : ℝ)
    (S : Finset (Fin n)) : Prop :=
  S ⊆ T.visibleFinset P t ∧
    S.card = min k (T.visibleFinset P t).card ∧
    ∀ i ∈ S, ∀ j ∈ T.visibleFinset P t, j ∉ S →
      dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t)

theorem isKClosestVisible_iff {T : Terrain n} {P : Finset (Fin n)} {k : ℕ} {t : ℝ}
    {S : Finset (Fin n)} :
    T.IsKClosestVisible P k t S ↔
      S ⊆ T.visibleFinset P t ∧
        S.card = min k (T.visibleFinset P t).card ∧
        ∀ i ∈ S, ∀ j ∈ T.visibleFinset P t, j ∉ S →
          dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t) := by
  rfl

/-- Pointwise `k`th-order Voronoi visibility label `VorVis_k(T, P)` at `t`. -/
noncomputable def kVorVisLabel (T : Terrain n) (P : Finset (Fin n)) (k : ℕ) (t : ℝ) :
    Option (Finset (Fin n)) := by
  classical
  exact if h : ∃ S, T.IsKClosestVisible P k t S then some h.choose else none

theorem IsKClosestVisible.unique {T : Terrain n} {P : Finset (Fin n)} {k : ℕ} {t : ℝ}
    {S₁ S₂ : Finset (Fin n)} (h1 : T.IsKClosestVisible P k t S₁)
    (h2 : T.IsKClosestVisible P k t S₂) : S₁ = S₂ := by
  by_contra hne
  have hnot : ¬ (S₁ ⊆ S₂) := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [h1.2.1, h2.2.1]))
  have hnot2 : ¬ (S₂ ⊆ S₁) := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [h1.2.1, h2.2.1])).symm
  obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hnot
  obtain ⟨j, hj2, hj1⟩ := Finset.not_subset.mp hnot2
  have hlt1 := h1.2.2 i hi1 j (h2.1 hj2) hj1
  have hlt2 := h2.2.2 j hj2 i (h1.1 hi1) hi2
  linarith

theorem kVorVisLabel_eq_some_iff {T : Terrain n} {P : Finset (Fin n)} {k : ℕ} {t : ℝ}
    {S : Finset (Fin n)} :
    T.kVorVisLabel P k t = some S ↔ T.IsKClosestVisible P k t S := by
  classical
  constructor
  · intro h
    simp only [kVorVisLabel] at h
    split_ifs at h with hex
    · cases h
      exact hex.choose_spec
  · intro hS
    have hex : ∃ S', T.IsKClosestVisible P k t S' := ⟨S, hS⟩
    simp only [kVorVisLabel, hex, ↓reduceDIte, Option.some.injEq]
    exact hex.choose_spec.unique hS

/-- For `k ≥ |P|` (in particular `k = m`), `VorVis_k(T, P)` coincides with `ColVis(T, P)`. -/
theorem kVorVisLabel_of_card_le {T : Terrain n} {P : Finset (Fin n)} {k : ℕ}
    (hk : P.card ≤ k) (t : ℝ) :
    T.kVorVisLabel P k t = some (T.visibleFinset P t) := by
  rw [kVorVisLabel_eq_some_iff]
  refine ⟨Finset.Subset.refl _, ?_, fun _ _ _ hj hnj ↦ absurd hj hnj⟩
  have hle : (T.visibleFinset P t).card ≤ k :=
    le_trans (Finset.card_le_card (fun _ hi ↦ (mem_visibleFinset.mp hi).1)) hk
  exact (min_eq_right hle).symm

/-! ### Alternative Distances on a 1.5D Terrain (Section 4.2) -/

/-- Cumulative Euclidean arc length along `T` from vertex `0` to vertex `k`. -/
noncomputable def prefixArcLen (T : Terrain n) : (k : ℕ) → k < n → ℝ
  | 0, _ => 0
  | k + 1, hk =>
      T.prefixArcLen k (by omega) + dist (T.vertices ⟨k, by omega⟩) (T.vertices ⟨k + 1, hk⟩)

@[simp]
theorem prefixArcLen_zero (T : Terrain n) (h0 : 0 < n) : T.prefixArcLen 0 h0 = 0 := by rfl

theorem prefixArcLen_succ (T : Terrain n) (k : ℕ) (hk : k + 1 < n) :
    T.prefixArcLen (k + 1) hk =
      T.prefixArcLen k (by omega) +
        dist (T.vertices ⟨k, by omega⟩) (T.vertices ⟨k + 1, hk⟩) := by rfl

/-- Cumulative Euclidean arc length along `T` from `xMin` to `T.point t`. -/
noncomputable def arcLen (T : Terrain n) (t : ℝ) : ℝ :=
  let k := T.edgeIndex t
  T.prefixArcLen k.1 (by have := T.hn; omega) +
    dist (T.vertices ⟨k.1, by have := T.hn; omega⟩) (T.point t)

theorem arcLen_eq_on_edge (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (hlo : T.x ⟨k, by omega⟩ ≤ t) (hhi : t ≤ T.x ⟨k + 1, hk⟩) :
    T.arcLen t =
      T.prefixArcLen k (by omega) + dist (T.vertices ⟨k, by omega⟩) (T.point t) := by
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · have hidx : (T.edgeIndex t).1 = k := T.edgeIndex_eq_of_mem hk hlo hlt
    simp only [arcLen, hidx]
  · by_cases hlast : k + 1 = n - 1
    · have hk_eq : k = n - 2 := by omega
      have hidx : (T.edgeIndex (T.x ⟨k + 1, hk⟩)).1 = n - 2 :=
        T.edgeIndex_eq_last (T.strictMono_x.monotone (by simp; omega))
      simp only [arcLen, hidx]
      subst hk_eq
      rfl
    · have hk2 : k + 2 < n := by omega
      have hidx : (T.edgeIndex (T.x ⟨k + 1, hk⟩)).1 = k + 1 :=
        T.edgeIndex_eq_of_mem hk2 le_rfl (T.strictMono_x (by simp))
      simp only [arcLen, hidx, T.point_vertex, dist_self, add_zero, prefixArcLen_succ]

@[simp]
theorem arcLen_vertex (T : Terrain n) (i : Fin n) :
    T.arcLen (T.x i) = T.prefixArcLen i.1 i.2 := by
  by_cases hi : i.1 + 1 < n
  · rw [T.arcLen_eq_on_edge hi le_rfl
      (T.strictMono_x.monotone (show i ≤ ⟨i.1 + 1, hi⟩ from Nat.le_succ i.1)),
      T.point_vertex, dist_self, add_zero]
  · have hi_eq : i.1 = n - 1 := by omega
    have hk : n - 2 + 1 < n := by have := T.hn; omega
    have hidx_eq : (⟨n - 2 + 1, hk⟩ : Fin n) = i := by
      ext; simp only [hi_eq]; have := T.hn; omega
    have hlo : T.x ⟨n - 2, by have := T.hn; omega⟩ ≤ T.x i :=
      T.strictMono_x.monotone (show n - 2 ≤ i.1 by have := T.hn; omega)
    rw [T.arcLen_eq_on_edge hk hlo (by rw [hidx_eq]), T.point_vertex, ← hidx_eq,
      ← T.prefixArcLen_succ (n - 2) hk]

/-- Euclidean distance along the terrain between `T.point s` and `T.point t`. -/
noncomputable def terrainDist (T : Terrain n) (s t : ℝ) : ℝ :=
  |T.arcLen s - T.arcLen t|

theorem terrainDist_eq (T : Terrain n) (s t : ℝ) :
    T.terrainDist s t = |T.arcLen s - T.arcLen t| := by rfl

/-- Link distance between `T.point s` and `T.point t`: the number of terrain vertices strictly
between `min s t` and `max s t` (open portion `T(s, t)`). -/
noncomputable def linkDist (T : Terrain n) (s t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ min s t < T.x i ∧ T.x i < max s t).card

theorem linkDist_eq_card (T : Terrain n) (s t : ℝ) :
    T.linkDist s t = by
      classical
      exact (Finset.univ.filter fun i : Fin n ↦ min s t < T.x i ∧ T.x i < max s t).card := by rfl

theorem linkDist_comm (T : Terrain n) (s t : ℝ) : T.linkDist s t = T.linkDist t s := by
  classical
  rw [T.linkDist_eq_card, T.linkDist_eq_card]
  simp only [min_comm, max_comm]

theorem linkDist_self (T : Terrain n) (s : ℝ) : T.linkDist s s = 0 := by
  classical
  simp only [linkDist, min_self, max_self, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rintro ⟨h1, h2⟩
  linarith

theorem linkDist_eq_zero_of_same_edge (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {s t : ℝ}
    (hs : s ∈ Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩))
    (ht : t ∈ Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩)) :
    T.linkDist s t = 0 := by
  classical
  simp only [linkDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨h1, h2⟩
  have hlo : T.x ⟨k, by omega⟩ < T.x i := lt_of_le_of_lt (le_min hs.1 ht.1) h1
  have hhi : T.x i < T.x ⟨k + 1, hk⟩ := lt_of_lt_of_le h2 (max_le hs.2 ht.2)
  have hi1 : k < i.1 := (T.x_lt_x_iff).mp hlo
  have hi2 : i.1 < k + 1 := (T.x_lt_x_iff).mp hhi
  omega

/-- Generic metric-based Voronoi viewshed for a distance function `d : Fin n → ℝ → ℝ`. -/
def metricVoronoiViewshed (T : Terrain n) (P : Finset (Fin n)) (d : Fin n → ℝ → ℝ)
    (i : Fin n) : Set ℝ :=
  {t | i ∈ P ∧ T.Visible (T.x i) t ∧
    ∀ j ∈ P, j ≠ i → T.Visible (T.x j) t → d i t < d j t}

theorem mem_metricVoronoiViewshed_iff (T : Terrain n) {P : Finset (Fin n)} {d : Fin n → ℝ → ℝ}
    {i : Fin n} {t : ℝ} :
    t ∈ T.metricVoronoiViewshed P d i ↔
      i ∈ P ∧ T.Visible (T.x i) t ∧
        ∀ j ∈ P, j ≠ i → T.Visible (T.x j) t → d i t < d j t := by rfl

/-! ### Minimum Visibility Range `r*` (Section 5) -/

/-- Minimum visibility range `r*` such that `Vis(T, P^{r*}) = Vis(T, P^∞)`. -/
noncomputable def minVisRange (T : Terrain n) (P : Finset (Fin n)) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ T.visibleRegionWithin P r = T.visibleRegion P}

theorem minVisRange_eq (T : Terrain n) (P : Finset (Fin n)) :
    T.minVisRange P = sInf {r : ℝ | 0 ≤ r ∧ T.visibleRegionWithin P r = T.visibleRegion P} := by rfl

end Terrain

end Papers.arxiv_2301_05049
