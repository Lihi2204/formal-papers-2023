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

public import Papers.arxiv_2301_05049.EventStructure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal Reflection Symmetry of 1.5D Terrains

This module defines horizontal reflection across `x = 0` (`Terrain.reflect`) and establishes its
isometry and duality properties between leftward and rightward visibility, colored visibility maps,
and one-sided Voronoi visibility maps.

## Main definitions

* `Terrain.reflectPoint`: planar reflection `(x, y) ↦ (-x, y)`.
* `Terrain.reflect`: horizontal reflection of a 1.5D terrain reversing vertex indices via `Fin.rev`.

## Main results

* `Terrain.reflect_height`, `Terrain.reflect_point`, `Terrain.reflect_visible_iff`: exact
  preservation of terrain height, points, and mutual visibility.
* `Terrain.reflect_visibleRight_iff`, `Terrain.reflect_vorVisOwnerRight`,
  `Terrain.mem_vorVisEventsLeft_iff_reflect`, `Terrain.mem_colVisEventsLeft_iff_reflect`: exact
  left/right duality for one-sided visibility maps and Voronoi maps.
-/

public section

namespace Papers.arxiv_2301_05049

namespace Terrain

variable {n : ℕ}

/-- Reflect a planar point across the vertical axis `x = 0`. -/
noncomputable def reflectPoint (p : Point2D) : Point2D :=
  mkPoint (-(p 0)) (p 1)

@[simp]
theorem reflectPoint_zero (p : Point2D) : reflectPoint p 0 = -(p 0) := by
  simp [reflectPoint]

@[simp]
theorem reflectPoint_one (p : Point2D) : reflectPoint p 1 = p 1 := by
  simp [reflectPoint]

theorem reflectPoint_involutive (p : Point2D) : reflectPoint (reflectPoint p) = p := by
  rw [point2D_ext_iff]
  simp

theorem dist_reflectPoint (p q : Point2D) :
    dist (reflectPoint p) (reflectPoint q) = dist p q := by
  have hsq : dist (reflectPoint p) (reflectPoint q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    simp only [reflectPoint_zero, reflectPoint_one]
    ring
  have h1 : 0 ≤ dist (reflectPoint p) (reflectPoint q) := dist_nonneg
  have h2 : 0 ≤ dist p q := dist_nonneg
  nlinarith

/-- Horizontal reflection of a 1.5D terrain across `x = 0`, reversing vertex indices via
`Fin.rev`. -/
noncomputable def reflect (T : Terrain n) : Terrain n where
  vertices i := reflectPoint (T.vertices i.rev)
  hn := T.hn
  strictMono_x := by
    intro i j hij
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hx : T.x j.rev < T.x i.rev := T.x_strictMono hrev
    change (reflectPoint (T.vertices i.rev)) 0 < (reflectPoint (T.vertices j.rev)) 0
    rw [reflectPoint_zero, reflectPoint_zero, T.vertex_zero_eq_x, T.vertex_zero_eq_x]
    exact neg_lt_neg hx

@[simp]
theorem reflect_vertices (T : Terrain n) (i : Fin n) :
    T.reflect.vertices i = reflectPoint (T.vertices i.rev) := by rfl

@[simp]
theorem reflect_x (T : Terrain n) (i : Fin n) :
    T.reflect.x i = -(T.x i.rev) := by
  rw [← T.reflect.vertex_zero_eq_x, reflect_vertices, reflectPoint_zero, T.vertex_zero_eq_x]

@[simp]
theorem reflect_y (T : Terrain n) (i : Fin n) :
    T.reflect.y i = T.y i.rev := by
  rw [← T.reflect.vertex_one_eq_y, reflect_vertices, reflectPoint_one, T.vertex_one_eq_y]

theorem reflect_xMin (T : Terrain n) : T.reflect.xMin = -T.xMax := by
  rw [T.reflect.xMin_eq, T.xMax_eq, reflect_x]
  congr 2
  ext
  simp [firstIdx_val, lastIdx_val]

theorem reflect_xMax (T : Terrain n) : T.reflect.xMax = -T.xMin := by
  rw [T.reflect.xMax_eq, T.xMin_eq, reflect_x]
  congr 2
  ext
  have := T.hn
  simp [firstIdx_val, lastIdx_val, Fin.val_rev]
  omega

theorem mem_reflect_domain_iff (T : Terrain n) {t : ℝ} :
    t ∈ T.reflect.domain ↔ -t ∈ T.domain := by
  rw [T.reflect.mem_domain_iff, T.mem_domain_iff, T.reflect_xMin, T.reflect_xMax]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem mem_reflect_openDomain_iff (T : Terrain n) {t : ℝ} :
    t ∈ T.reflect.openDomain ↔ -t ∈ T.openDomain := by
  rw [T.reflect.mem_openDomain_iff, T.mem_openDomain_iff, T.reflect_xMin, T.reflect_xMax]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem reflect_edgeSlope (T : Terrain n) {k : ℕ} (hk : k + 1 < n) :
    T.reflect.edgeSlope k hk = -(T.edgeSlope (n - 2 - k) (by omega)) := by
  rw [T.reflect.edgeSlope_eq, T.edgeSlope_eq]
  have h1 : (⟨k, by omega⟩ : Fin n).rev = ⟨n - 2 - k + 1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have h2 : (⟨k + 1, hk⟩ : Fin n).rev = ⟨n - 2 - k, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  simp only [reflect_x, reflect_y, h1, h2]
  have hdx' : -T.x ⟨n - 2 - k, by omega⟩ - -T.x ⟨n - 2 - k + 1, by omega⟩ =
      T.x ⟨n - 2 - k + 1, by omega⟩ - T.x ⟨n - 2 - k, by omega⟩ := by ring
  rw [hdx', ← neg_div]
  congr 1
  ring

theorem reflect_edgeLine (T : Terrain n) {k : ℕ} (hk : k + 1 < n) (t : ℝ) :
    T.reflect.edgeLine k hk t = T.edgeLine (n - 2 - k) (by omega) (-t) := by
  rw [T.reflect.edgeLine_apply, T.edgeLine_apply, T.reflect_edgeSlope hk]
  have h1 : (⟨k, by omega⟩ : Fin n).rev = ⟨n - 2 - k + 1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  simp only [reflect_x, reflect_y, h1]
  have hright : T.edgeLine (n - 2 - k) (by omega) (T.x ⟨n - 2 - k + 1, by omega⟩) =
      T.y ⟨n - 2 - k + 1, by omega⟩ := T.edgeLine_right (n - 2 - k) (by omega)
  rw [T.edgeLine_apply] at hright
  linarith

theorem reflect_height (T : Terrain n) (t : ℝ) : T.reflect.height t = T.height (-t) := by
  by_cases hlo : t ≤ T.reflect.xMin
  · have hge : T.x ⟨n - 2, by have := T.hn; omega⟩ ≤ -t := by
      have hx_le : T.x ⟨n - 2, by have := T.hn; omega⟩ ≤ T.xMax := T.x_le_xMax _
      rw [T.reflect_xMin] at hlo
      linarith
    rw [T.reflect.height_eq_first_edgeLine_of_le hlo,
      T.height_eq_last_edgeLine_of_ge hge, T.reflect_edgeLine]
    simp
  · by_cases hhi : T.reflect.xMax ≤ t
    · have hle : -t ≤ T.xMin := by rw [T.reflect_xMax] at hhi; linarith
      rw [T.reflect.height_eq_last_edgeLine_of_ge
          (le_trans (T.reflect.x_le_xMax _) hhi),
        T.height_eq_first_edgeLine_of_le hle, T.reflect_edgeLine]
      simp
    · have ht_dom : t ∈ T.reflect.domain :=
        T.reflect.mem_domain_iff.mpr ⟨le_of_lt (not_le.mp hlo), le_of_lt (not_le.mp hhi)⟩
      obtain ⟨k, h1, h2⟩ := T.reflect.exists_edge_of_mem_domain ht_dom
      have hk : k.1 + 1 < n := by have := T.hn; omega
      have ha : (⟨k.1, by omega⟩ : Fin n).rev = ⟨n - 2 - k.1 + 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hb : (⟨k.1 + 1, hk⟩ : Fin n).rev = ⟨n - 2 - k.1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      rw [reflect_x, ha] at h1
      rw [reflect_x, hb] at h2
      rw [T.reflect.height_eq_edgeLine hk
          (by rw [reflect_x, ha]; exact h1) (by rw [reflect_x, hb]; exact h2),
        T.height_eq_edgeLine (k := n - 2 - k.1) (by omega) (by linarith) (by linarith),
        T.reflect_edgeLine hk t]

theorem reflect_point (T : Terrain n) (t : ℝ) :
    T.reflect.point t = reflectPoint (T.point (-t)) := by
  rw [point2D_ext_iff]
  simp [T.reflect_height t]

theorem reflect_visible_iff (T : Terrain n) (s t : ℝ) :
    T.reflect.Visible s t ↔ T.Visible (-s) (-t) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hneg : -t < -s := neg_lt_neg hst
    rw [T.reflect.visible_iff_cross_le hst, visible_comm, T.visible_iff_cross_le hneg,
      T.mem_reflect_domain_iff, T.mem_reflect_domain_iff]
    constructor
    · rintro ⟨hs, ht, hall⟩
      refine ⟨ht, hs, fun u hu ↦ ?_⟩
      have h := hall (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp only [T.reflect_height, neg_neg] at h
      linarith
    · rintro ⟨ht, hs, hall⟩
      refine ⟨hs, ht, fun u hu ↦ ?_⟩
      have h := hall (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp only [T.reflect_height]
      linarith
  · constructor
    · intro h; exact T.visible_self (T.mem_reflect_domain_iff.mp h.left_mem_domain)
    · intro h; exact T.reflect.visible_self (T.mem_reflect_domain_iff.mpr h.left_mem_domain)
  · have hneg : -s < -t := neg_lt_neg hts
    rw [visible_comm, T.reflect.visible_iff_cross_le hts, T.visible_iff_cross_le hneg,
      T.mem_reflect_domain_iff, T.mem_reflect_domain_iff]
    constructor
    · rintro ⟨ht, hs, hall⟩
      refine ⟨hs, ht, fun u hu ↦ ?_⟩
      have h := hall (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp only [T.reflect_height, neg_neg] at h
      linarith
    · rintro ⟨hs, ht, hall⟩
      refine ⟨ht, hs, fun u hu ↦ ?_⟩
      have h := hall (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp only [T.reflect_height]
      linarith

theorem reflect_visibleRight_iff (T : Terrain n) (i : Fin n) (t : ℝ) :
    T.reflect.VisibleRight i.rev (-t) ↔ T.VisibleLeft i t := by
  rw [T.reflect.visibleRight_iff, T.visibleLeft_iff, reflect_x, Fin.rev_rev,
    T.reflect_visible_iff, neg_neg, neg_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

theorem reflect_vorVisOwnerRight (T : Terrain n) (P : Finset (Fin n)) (t : ℝ) :
    T.reflect.vorVisOwnerRight (P.image Fin.rev) (-t) =
      (T.vorVisOwnerLeft P t).map Fin.rev := by
  have hiff : ∀ j : Fin n,
      -t ∈ T.reflect.voronoiViewshedRight (P.image Fin.rev) j ↔
        t ∈ T.voronoiViewshedLeft P j.rev := by
    intro j
    rw [T.reflect.mem_voronoiViewshedRight_iff, T.mem_voronoiViewshedLeft_iff]
    have hmem : j ∈ P.image Fin.rev ↔ j.rev ∈ P := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨a, ha, h⟩ ↦ by rw [← h, Fin.rev_rev]; exact ha,
        fun h ↦ ⟨j.rev, h, Fin.rev_rev j⟩⟩
    have hvis : T.reflect.VisibleRight j (-t) ↔ T.VisibleLeft j.rev t := by
      simpa [Fin.rev_rev] using T.reflect_visibleRight_iff j.rev t
    rw [hmem, hvis]
    constructor
    · rintro ⟨hj, hv, hall⟩
      refine ⟨hj, hv, fun k hk hkj hkv ↦ ?_⟩
      have hk_img : k.rev ∈ P.image Fin.rev := Finset.mem_image.mpr ⟨k, hk, rfl⟩
      have hne : k.rev ≠ j := fun h ↦ hkj (by rw [← h, Fin.rev_rev])
      have hlt := hall k.rev hk_img hne ((T.reflect_visibleRight_iff k t).mpr hkv)
      rw [reflect_vertices, reflect_vertices, Fin.rev_rev, reflect_point, neg_neg,
        dist_reflectPoint, dist_reflectPoint] at hlt
      exact hlt
    · rintro ⟨hj, hv, hall⟩
      refine ⟨hj, hv, fun k hk hkj hkv ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      have hne : a ≠ j.rev := fun h ↦ hkj (by rw [h, Fin.rev_rev])
      have hlt := hall a ha hne ((T.reflect_visibleRight_iff a t).mp hkv)
      rw [reflect_vertices, reflect_vertices, Fin.rev_rev, reflect_point, neg_neg,
        dist_reflectPoint, dist_reflectPoint]
      exact hlt
  cases ho : T.vorVisOwnerLeft P t with
  | none =>
    simp only [Option.map_none]
    by_contra hne
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
    have h1 := (hiff j).mp (T.reflect.vorVisOwnerRight_eq_some_iff.mp hj)
    have h2 := T.vorVisOwnerLeft_eq_some_iff.mpr h1
    rw [ho] at h2
    cases h2
  | some i =>
    simp only [Option.map_some]
    rw [T.reflect.vorVisOwnerRight_eq_some_iff, hiff, Fin.rev_rev]
    exact T.vorVisOwnerLeft_eq_some_iff.mp ho

theorem mem_vorVisEventsLeft_iff_reflect (T : Terrain n) (P : Finset (Fin n)) (q : ℝ) :
    q ∈ T.vorVisEventsLeft P ↔ -q ∈ T.reflect.vorVisEventsRight (P.image Fin.rev) := by
  rw [T.mem_vorVisEventsLeft_iff, T.reflect.mem_vorVisEventsRight_iff,
    T.isMapEvent_iff, T.reflect.isMapEvent_iff, T.mem_reflect_openDomain_iff, neg_neg]
  constructor
  · rintro ⟨hq, hne⟩
    refine ⟨hq, fun ε hε ↦ ?_⟩
    obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hdiff⟩ := hne ε hε
    refine ⟨-t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩,
      -t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩,
      T.mem_reflect_domain_iff.mpr (by simpa using hd₂),
      T.mem_reflect_domain_iff.mpr (by simpa using hd₁), ?_⟩
    rw [T.reflect_vorVisOwnerRight, T.reflect_vorVisOwnerRight]
    intro heq
    apply hdiff
    have := congrArg (Option.map Fin.rev) heq
    simp only [Option.map_map, Function.comp_def, Fin.rev_rev, Option.map_id'] at this
    exact this.symm
  · rintro ⟨hq, hne⟩
    refine ⟨hq, fun ε hε ↦ ?_⟩
    obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hdiff⟩ := hne ε hε
    refine ⟨-t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩,
      -t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩,
      T.mem_reflect_domain_iff.mp (by simpa using hd₂),
      T.mem_reflect_domain_iff.mp (by simpa using hd₁), ?_⟩
    intro heq
    apply hdiff
    have h1 := T.reflect_vorVisOwnerRight P (-t₁)
    have h2 := T.reflect_vorVisOwnerRight P (-t₂)
    simp only [neg_neg] at h1 h2
    rw [h1, h2, heq]

theorem mem_colVisEventsLeft_iff_reflect (T : Terrain n) (P : Finset (Fin n)) (q : ℝ) :
    q ∈ T.colVisEventsLeft P ↔ -q ∈ T.reflect.colVisEventsRight (P.image Fin.rev) := by
  have hV : ∀ t : ℝ, T.reflect.visibleFinsetRight (P.image Fin.rev) (-t) =
      (T.visibleFinsetLeft P t).image Fin.rev := by
    intro t
    ext j
    simp only [mem_visibleFinsetRight, Finset.mem_image, mem_visibleFinsetLeft]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hv⟩
      exact ⟨a, ⟨ha, (T.reflect_visibleRight_iff a t).mp hv⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hv⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (T.reflect_visibleRight_iff a t).mpr hv⟩
  rw [T.mem_colVisEventsLeft_iff, T.reflect.mem_colVisEventsRight_iff,
    T.isMapEvent_iff, T.reflect.isMapEvent_iff, T.mem_reflect_openDomain_iff, neg_neg]
  constructor
  · rintro ⟨hq, hne⟩
    refine ⟨hq, fun ε hε ↦ ?_⟩
    obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hdiff⟩ := hne ε hε
    refine ⟨-t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩,
      -t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩,
      T.mem_reflect_domain_iff.mpr (by simpa using hd₂),
      T.mem_reflect_domain_iff.mpr (by simpa using hd₁), ?_⟩
    rw [hV, hV]
    intro heq
    exact hdiff ((Finset.image_injective Fin.rev_injective heq).symm)
  · rintro ⟨hq, hne⟩
    refine ⟨hq, fun ε hε ↦ ?_⟩
    obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hdiff⟩ := hne ε hε
    refine ⟨-t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩,
      -t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩,
      T.mem_reflect_domain_iff.mp (by simpa using hd₂),
      T.mem_reflect_domain_iff.mp (by simpa using hd₁), ?_⟩
    intro heq
    apply hdiff
    have h1 := hV (-t₁)
    have h2 := hV (-t₂)
    simp only [neg_neg] at h1 h2
    rw [h1, h2, heq]

end Terrain

end Papers.arxiv_2301_05049
