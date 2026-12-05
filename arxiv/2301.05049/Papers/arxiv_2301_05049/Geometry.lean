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

public import Papers.arxiv_2301_05049.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental Visibility and Bisector Geometry on 1.5D Terrains

This module establishes the core geometric lemmas of Vahideh Keikha and Maria Saumell,
*On Voronoi visibility maps of 1.5D terrains with multiple viewpoints* (`arXiv:2301.05049`,
Section 2):

## Main results

* `Terrain.height_continuous`, `Terrain.point_continuous`, `Terrain.isClosed_viewshed`: continuity
  of the terrain profile and closedness of viewsheds.
* `Terrain.lemma_key_left`, `Terrain.lemma_key_right`: Lemma 1 (`lem:key`, `main.tex:338-340`).
* `Terrain.visibleBisectorPts_finite_and_ncard_le_two`: every pair of distinct viewpoints has at
  most two mutually visible intersections between their perpendicular bisector and `T`.
* `Terrain.lemma_order_claim`: Lemma 2 (`lem:order`, `main.tex:351-355`, Claim 2.1 in Ben-Moshe
  et al. 2007).
* `Terrain.visible_iff_vertices_between`, `Terrain.visible_right_iff_vertices`,
  `Terrain.visible_left_iff_vertices`: vertex-only slope characterization of terrain visibility.
-/

public section

namespace Papers.arxiv_2301_05049

namespace Terrain

variable {n : ℕ}

/-- Cardinality of a subsingleton set is at most `1`. -/
theorem ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · simp
  · simp

/-! ### Segment and Coordinate Characterization of Visibility -/

/-- For `s < t`, `T.Visible s t` holds iff `s, t ∈ T.domain` and every intermediate terrain height
lies on or below the chord connecting `T.point s` and `T.point t`. -/
theorem visible_iff_cross_le {T : Terrain n} {s t : ℝ} (hst : s < t) :
    T.Visible s t ↔
      s ∈ T.domain ∧ t ∈ T.domain ∧
        ∀ u ∈ Set.Icc s t,
          (T.height u - T.height s) * (t - s) ≤ (T.height t - T.height s) * (u - s) := by
  have hdt : 0 < t - s := sub_pos.mpr hst
  rw [T.visible_iff]
  constructor
  · rintro ⟨hs, ht, hseg⟩
    refine ⟨hs, ht, fun u hu ↦ ?_⟩
    set b := (u - s) / (t - s)
    set a := 1 - b
    have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu.1) (le_of_lt hdt)
    have hb1 : b ≤ 1 := (div_le_one hdt).mpr (sub_le_sub_right hu.2 s)
    have hw_mem : a • T.point s + b • T.point t ∈ segment ℝ (T.point s) (T.point t) :=
      ⟨a, b, by linarith, hb0, by ring, rfl⟩
    have hle := hseg _ hw_mem
    have hx_eq : (a • T.point s + b • T.point t) 0 = u := by
      have h0 : (a • T.point s + b • T.point t) 0 = a * s + b * t := by
        simp [point_zero]
      rw [h0]
      dsimp only [a, b]
      have hne : t - s ≠ 0 := ne_of_gt hdt
      field_simp [hne]
      ring
    have hy_eq : (a • T.point s + b • T.point t) 1 =
        T.height s + b * (T.height t - T.height s) := by
      have h1 : (a • T.point s + b • T.point t) 1 = a * T.height s + b * T.height t := by
        simp [point_one]
      rw [h1]
      dsimp only [a]
      ring
    rw [hx_eq, hy_eq] at hle
    have hmul : (T.height u - T.height s) ≤ b * (T.height t - T.height s) := by linarith
    have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hdt)
    have hbd : b * (T.height t - T.height s) * (t - s) =
        (T.height t - T.height s) * (u - s) := by
      dsimp only [b]
      have hne : t - s ≠ 0 := ne_of_gt hdt
      field_simp [hne]
    linarith
  · rintro ⟨hs, ht, hcross⟩
    refine ⟨hs, ht, fun w hw ↦ ?_⟩
    rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    set u := a * s + b * t
    have hx_eq : (a • T.point s + b • T.point t) 0 = u := by
      simp [u, point_zero]
    have hy_eq : (a • T.point s + b • T.point t) 1 = a * T.height s + b * T.height t := by
      simp [point_one]
    have hu_sub : u - s = b * (t - s) := by
      dsimp only [u]
      rw [show a = 1 - b by linarith]
      ring
    have hu_mem : u ∈ Set.Icc s t := ⟨by nlinarith, by nlinarith⟩
    have hc := hcross u hu_mem
    rw [hx_eq, hy_eq]
    rw [hu_sub] at hc
    have h1 : (T.height u - T.height s) * (t - s) ≤
        b * (T.height t - T.height s) * (t - s) := by linarith
    have h2 : T.height u - T.height s ≤ b * (T.height t - T.height s) :=
      le_of_mul_le_mul_right h1 hdt
    rw [show a = 1 - b by linarith]
    linarith

/-- Symmetrized cross-product characterization for `t < s`. -/
theorem visible_iff_cross_le_left {T : Terrain n} {s t : ℝ} (hts : t < s) :
    T.Visible s t ↔
      s ∈ T.domain ∧ t ∈ T.domain ∧
        ∀ u ∈ Set.Icc t s,
          (T.height u - T.height t) * (s - t) ≤ (T.height s - T.height t) * (u - t) := by
  rw [visible_comm, visible_iff_cross_le hts]
  tauto

/-- Every point of `T.domain` lies on some closed terrain edge `[x_k, x_{k+1}]`. -/
theorem exists_edge_of_mem_domain (T : Terrain n) {t : ℝ} (ht : t ∈ T.domain) :
    ∃ k : Fin (n - 1), T.x ⟨k.1, by have := T.hn; omega⟩ ≤ t ∧
      t ≤ T.x ⟨k.1 + 1, by have := T.hn; omega⟩ := by
  rw [T.mem_domain_iff] at ht
  by_cases hlast : T.x ⟨n - 2, by have := T.hn; omega⟩ ≤ t
  · refine ⟨⟨n - 2, by have := T.hn; omega⟩, hlast, ?_⟩
    have hEq : (⟨n - 2 + 1, by have := T.hn; omega⟩ : Fin n) = T.lastIdx := by
      ext; simp only [lastIdx_val]; have := T.hn; omega
    rw [hEq, ← T.xMax_eq]
    exact ht.2
  · have hlt : t < T.x ⟨n - 2, by have := T.hn; omega⟩ := not_le.mp hlast
    have hex : ∃ m : ℕ, ∃ hm : m + 1 < n,
        T.x ⟨m, by omega⟩ ≤ t ∧ t < T.x ⟨m + 1, hm⟩ := by
      suffices h : ∀ m : ℕ, (hm : m < n) → t < T.x ⟨m, hm⟩ →
          ∃ j : ℕ, ∃ hj : j + 1 < n, T.x ⟨j, by omega⟩ ≤ t ∧ t < T.x ⟨j + 1, hj⟩ by
        exact h (n - 2) (by have := T.hn; omega) hlt
      intro m
      induction m with
      | zero =>
        intro hm h0
        exfalso
        have hx0 : T.x ⟨0, hm⟩ = T.xMin := by
          rw [T.xMin_eq]; congr 1; ext; simp
        rw [hx0] at h0
        exact not_lt_of_ge ht.1 h0
      | succ m ih =>
        intro hm hsm
        by_cases hle : T.x ⟨m, by omega⟩ ≤ t
        · exact ⟨m, hm, hle, hsm⟩
        · exact ih (by omega) (not_le.mp hle)
    obtain ⟨m, hm, hlo, hhi⟩ := hex
    exact ⟨⟨m, by omega⟩, hlo, le_of_lt hhi⟩

/-- Any two points on the same terrain edge are mutually visible. -/
theorem visible_of_same_edge (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {s t : ℝ}
    (hs : s ∈ Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩))
    (ht : t ∈ Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩)) :
    T.Visible s t := by
  have hs_dom : s ∈ T.domain :=
    T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) hs.1, le_trans hs.2 (T.x_le_xMax _)⟩
  have ht_dom : t ∈ T.domain :=
    T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) ht.1, le_trans ht.2 (T.x_le_xMax _)⟩
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [visible_iff_cross_le hlt]
    refine ⟨hs_dom, ht_dom, fun u hu ↦ ?_⟩
    have hu_edge : u ∈ Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) :=
      ⟨le_trans hs.1 hu.1, le_trans hu.2 ht.2⟩
    rw [T.height_eq_edgeLine hk hu_edge.1 hu_edge.2,
      T.height_eq_edgeLine hk hs.1 hs.2,
      T.height_eq_edgeLine hk ht.1 ht.2,
      T.edgeLine_sub k hk s u, T.edgeLine_sub k hk s t]
    linarith
  · exact T.visible_self hs_dom
  · rw [visible_comm, visible_iff_cross_le hgt]
    refine ⟨ht_dom, hs_dom, fun u hu ↦ ?_⟩
    have hu_edge : u ∈ Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) :=
      ⟨le_trans ht.1 hu.1, le_trans hu.2 hs.2⟩
    rw [T.height_eq_edgeLine hk hu_edge.1 hu_edge.2,
      T.height_eq_edgeLine hk hs.1 hs.2,
      T.height_eq_edgeLine hk ht.1 ht.2,
      T.edgeLine_sub k hk t u, T.edgeLine_sub k hk t s]
    linarith

/-! ### Continuity of `Terrain.height` and `Terrain.point`, and Closedness of Viewsheds -/

private theorem continuous_edgeLine (T : Terrain n) (k : ℕ) (hk : k + 1 < n) :
    Continuous (T.edgeLine k hk) := by
  have hfn : T.edgeLine k hk =
      fun t ↦ T.y ⟨k, by omega⟩ + T.edgeSlope k hk * (t - T.x ⟨k, by omega⟩) :=
    funext (T.edgeLine_apply k hk)
  rw [hfn]
  fun_prop

/-- The piecewise-linear height function `T.height` is continuous on `ℝ`. -/
@[fun_prop]
theorem height_continuous (T : Terrain n) : Continuous T.height := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hlt0 : t₀ < T.xMin
  · have hev : T.height =ᶠ[nhds t₀] T.edgeLine 0 (by have := T.hn; omega) := by
      filter_upwards [gt_mem_nhds hlt0] with t ht
      exact T.height_eq_first_edgeLine_of_le (le_of_lt ht)
    exact (continuousAt_congr hev).mpr
      (T.continuous_edgeLine 0 (by have := T.hn; omega)).continuousAt
  · by_cases hgt : T.x ⟨n - 2, by have := T.hn; omega⟩ < t₀
    · have hev : T.height =ᶠ[nhds t₀] T.edgeLine (n - 2) (by have := T.hn; omega) := by
        filter_upwards [lt_mem_nhds hgt] with t ht
        exact T.height_eq_last_edgeLine_of_ge (le_of_lt ht)
      exact (continuousAt_congr hev).mpr
        (T.continuous_edgeLine (n - 2) (by have := T.hn; omega)).continuousAt
    · have hle0 : T.xMin ≤ t₀ := not_lt.mp hlt0
      have hle_last : t₀ ≤ T.x ⟨n - 2, by have := T.hn; omega⟩ := not_lt.mp hgt
      have ht0_dom : t₀ ∈ T.domain :=
        T.mem_domain_iff.mpr ⟨hle0, le_trans hle_last (T.x_le_xMax _)⟩
      obtain ⟨k, hlo, hhi⟩ := T.exists_edge_of_mem_domain ht0_dom
      by_cases hleft : t₀ = T.x ⟨k.1, by have := T.hn; omega⟩
      · subst hleft
        set xk := T.x ⟨k.1, by have := T.hn; omega⟩
        have hright_ev : T.height =ᶠ[nhdsWithin xk (Set.Ici xk)]
            T.edgeLine k.1 (by have := T.hn; omega) := by
          have hmem : Set.Ico xk (T.x ⟨k.1 + 1, by have := T.hn; omega⟩) ∈
              nhdsWithin xk (Set.Ici xk) :=
            Ico_mem_nhdsGE (T.x_strictMono (show (⟨k.1, _⟩ : Fin n) < ⟨k.1 + 1, _⟩ by simp))
          filter_upwards [hmem] with t ht
          exact T.height_eq_edgeLine (by have := T.hn; omega) ht.1 (le_of_lt ht.2)
        have hcr : ContinuousWithinAt T.height (Set.Ici xk) xk := by
          have hk' : k.1 + 1 < n := by have := T.hn; omega
          exact (T.continuous_edgeLine k.1 hk').continuousWithinAt.congr_of_eventuallyEq
            hright_ev (T.height_eq_edgeLine hk' le_rfl
              (T.x_strictMono.monotone (show (⟨k.1, _⟩ : Fin n) ≤ ⟨k.1 + 1, _⟩ by simp)))
        have hcl : ContinuousWithinAt T.height (Set.Iic xk) xk := by
          by_cases hk0 : k.1 = 0
          · have hx0 : xk = T.xMin := by
              dsimp only [xk]; rw [T.xMin_eq]; congr 1; ext; simp [hk0]
            have hleft_ev : T.height =ᶠ[nhdsWithin xk (Set.Iic xk)]
                T.edgeLine 0 (by have := T.hn; omega) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              exact T.height_eq_first_edgeLine_of_le (by rwa [← hx0])
            exact (T.continuous_edgeLine 0
              (by have := T.hn; omega)).continuousWithinAt.congr_of_eventuallyEq
              hleft_ev (T.height_eq_first_edgeLine_of_le (le_of_eq hx0))
          · have hkprev : k.1 - 1 + 1 < n := by have := T.hn; omega
            have hidx_eq : (⟨k.1 - 1 + 1, hkprev⟩ : Fin n) = ⟨k.1, by have := T.hn; omega⟩ := by
              ext; simp; omega
            have hleft_ev : T.height =ᶠ[nhdsWithin xk (Set.Iic xk)]
                T.edgeLine (k.1 - 1) hkprev := by
              have hlt_prev : T.x ⟨k.1 - 1, by omega⟩ < xk :=
                T.x_strictMono (show (⟨k.1 - 1, _⟩ : Fin n) < ⟨k.1, _⟩ by simp; omega)
              have hmem : Set.Ioc (T.x ⟨k.1 - 1, by omega⟩) xk ∈ nhdsWithin xk (Set.Iic xk) :=
                Ioc_mem_nhdsLE hlt_prev
              filter_upwards [hmem] with t ht
              exact T.height_eq_edgeLine hkprev (le_of_lt ht.1) (by rw [hidx_eq]; exact ht.2)
            exact (T.continuous_edgeLine (k.1 - 1) hkprev).continuousWithinAt.congr_of_eventuallyEq
              hleft_ev (T.height_eq_edgeLine hkprev
                (T.x_strictMono.monotone (show (⟨k.1 - 1, _⟩ : Fin n) ≤ ⟨k.1, _⟩ by
                  exact Nat.sub_le k.1 1))
                (by rw [hidx_eq]))
        exact continuousAt_iff_continuous_left_right.mpr ⟨hcl, hcr⟩
      · by_cases hright : t₀ = T.x ⟨k.1 + 1, by have := T.hn; omega⟩
        · subst hright
          set xk1 := T.x ⟨k.1 + 1, by have := T.hn; omega⟩
          have hcl : ContinuousWithinAt T.height (Set.Iic xk1) xk1 := by
            have hlt_prev : T.x ⟨k.1, by have := T.hn; omega⟩ < xk1 :=
              T.x_strictMono (show (⟨k.1, _⟩ : Fin n) < ⟨k.1 + 1, _⟩ by simp)
            have hmem : Set.Ioc (T.x ⟨k.1, by have := T.hn; omega⟩) xk1 ∈
                nhdsWithin xk1 (Set.Iic xk1) :=
              Ioc_mem_nhdsLE hlt_prev
            have hleft_ev : T.height =ᶠ[nhdsWithin xk1 (Set.Iic xk1)]
                T.edgeLine k.1 (by have := T.hn; omega) := by
              filter_upwards [hmem] with t ht
              exact T.height_eq_edgeLine (by have := T.hn; omega) (le_of_lt ht.1) ht.2
            exact (T.continuous_edgeLine k.1
              (by have := T.hn; omega)).continuousWithinAt.congr_of_eventuallyEq
              hleft_ev (T.height_eq_edgeLine (by have := T.hn; omega) (le_of_lt hlt_prev) le_rfl)
          have hcr : ContinuousWithinAt T.height (Set.Ici xk1) xk1 := by
            by_cases hk2 : k.1 + 2 < n
            · have hlt_next : xk1 < T.x ⟨k.1 + 2, hk2⟩ :=
                T.x_strictMono (show (⟨k.1 + 1, _⟩ : Fin n) < ⟨k.1 + 2, hk2⟩ by simp)
              have hmem : Set.Ico xk1 (T.x ⟨k.1 + 2, hk2⟩) ∈ nhdsWithin xk1 (Set.Ici xk1) :=
                Ico_mem_nhdsGE hlt_next
              have hright_ev : T.height =ᶠ[nhdsWithin xk1 (Set.Ici xk1)]
                  T.edgeLine (k.1 + 1) hk2 := by
                filter_upwards [hmem] with t ht
                exact T.height_eq_edgeLine hk2 ht.1 (le_of_lt ht.2)
              exact (T.continuous_edgeLine (k.1 + 1) hk2).continuousWithinAt.congr_of_eventuallyEq
                hright_ev (T.height_eq_edgeLine hk2 le_rfl (le_of_lt hlt_next))
            · have hle_n2 : T.x ⟨n - 2, by have := T.hn; omega⟩ ≤ xk1 :=
                T.x_strictMono.monotone (show n - 2 ≤ k.1 + 1 by have := T.hn; omega)
              have hright_ev : T.height =ᶠ[nhdsWithin xk1 (Set.Ici xk1)]
                  T.edgeLine (n - 2) (by have := T.hn; omega) := by
                filter_upwards [self_mem_nhdsWithin] with t ht
                exact T.height_eq_last_edgeLine_of_ge (le_trans hle_n2 ht)
              exact (T.continuous_edgeLine (n - 2)
                (by have := T.hn; omega)).continuousWithinAt.congr_of_eventuallyEq
                hright_ev (T.height_eq_last_edgeLine_of_ge hle_n2)
          exact continuousAt_iff_continuous_left_right.mpr ⟨hcl, hcr⟩
        · have hlo' : T.x ⟨k.1, by have := T.hn; omega⟩ < t₀ :=
            lt_of_le_of_ne hlo (Ne.symm hleft)
          have hhi' : t₀ < T.x ⟨k.1 + 1, by have := T.hn; omega⟩ :=
            lt_of_le_of_ne hhi hright
          have hev : T.height =ᶠ[nhds t₀] T.edgeLine k.1 (by have := T.hn; omega) := by
            filter_upwards [Ioo_mem_nhds hlo' hhi'] with t ht
            exact T.height_eq_edgeLine (by have := T.hn; omega) (le_of_lt ht.1) (le_of_lt ht.2)
          exact (continuousAt_congr hev).mpr
            (T.continuous_edgeLine k.1 (by have := T.hn; omega)).continuousAt

/-- The surface embedding `T.point : ℝ → Point2D` is continuous. -/
@[fun_prop]
theorem point_continuous (T : Terrain n) : Continuous T.point := by
  have hpi : Continuous (fun t ↦ (![t, T.height t] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_id
    · exact T.height_continuous
  have heq : T.point = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun t ↦ ![t, T.height t]) := by
    ext t i
    fin_cases i <;> simp
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

/-- Every viewshed `T.viewshed i` is a closed subset of `ℝ` (Section 5, `main.tex:725`). -/
theorem isClosed_viewshed (T : Terrain n) (i : Fin n) : IsClosed (T.viewshed i) := by
  have heq : T.viewshed i =
      T.domain ∩ ⋂ r ∈ Set.Icc (0 : ℝ) 1,
        {t : ℝ | T.height ((1 - r) * T.x i + r * t) ≤ (1 - r) * T.y i + r * T.height t} := by
    ext t
    simp only [T.mem_viewshed_iff, T.visible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ht, hseg⟩
      refine ⟨ht, fun r hr ↦ ?_⟩
      have hw : (1 - r) • T.point (T.x i) + r • T.point t ∈
          segment ℝ (T.point (T.x i)) (T.point t) :=
        ⟨1 - r, r, sub_nonneg.mpr hr.2, hr.1, by ring, rfl⟩
      have hle := hseg _ hw
      have hx : ((1 - r) • T.point (T.x i) + r • T.point t) 0 = (1 - r) * T.x i + r * t := by
        simp [point_zero, vertex_zero_eq_x]
      have hy : ((1 - r) • T.point (T.x i) + r • T.point t) 1 =
          (1 - r) * T.y i + r * T.height t := by
        simp [point_one, vertex_one_eq_y]
      rwa [hx, hy] at hle
    · rintro ⟨ht, hall⟩
      refine ⟨T.x_mem_domain i, ht, fun w hw ↦ ?_⟩
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      have hle := hall b ⟨hb, by linarith⟩
      have hx : ((1 - b) • T.point (T.x i) + b • T.point t) 0 = (1 - b) * T.x i + b * t := by
        simp [point_zero, vertex_zero_eq_x]
      have hy : ((1 - b) • T.point (T.x i) + b • T.point t) 1 =
          (1 - b) * T.y i + b * T.height t := by
        simp [point_one, vertex_one_eq_y]
      rwa [hx, hy]
  rw [heq, T.domain_eq_Icc]
  refine isClosed_Icc.inter (isClosed_biInter fun r _ ↦ ?_)
  exact isClosed_le (by fun_prop) (by fun_prop)

/-! ### Lemma 1 (`lem:key`, `main.tex:338-347`) -/

/-- Shared affine-bisector core for both directions of Lemma 1 (`lem:key`). -/
private theorem dist_lt_of_bisector_chord (T : Terrain n) {i j : Fin n} (hlow : T.y i < T.y j)
    {q r s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hqx : q = (1 - s) * T.x i + s * r)
    (hy_ge : T.height q ≤ (1 - s) * T.y i + s * T.height r)
    (hq_bis : T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j)) :
    dist (T.point r) (T.vertices j) < dist (T.point r) (T.vertices i) := by
  set y_w : ℝ := (1 - s) * T.y i + s * T.height r
  have hfq : (q - T.x i) ^ 2 + (T.height q - T.y i) ^ 2 =
      (q - T.x j) ^ 2 + (T.height q - T.y j) ^ 2 :=
    (T.point_mem_perpBisector_iff q i j).mp hq_bis
  have hpi_neg : -((T.x i - T.x j) ^ 2 + (T.y i - T.y j) ^ 2) < 0 := by
    have hdy : 0 < (T.y i - T.y j) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hdx : 0 ≤ (T.x i - T.x j) ^ 2 := sq_nonneg _
    linarith
  have hfw_ge : 0 ≤ 2 * (T.x j - T.x i) * q + 2 * (T.y j - T.y i) * y_w +
      (T.x i ^ 2 + T.y i ^ 2 - T.x j ^ 2 - T.y j ^ 2) := by
    have hfq' : 2 * (T.x j - T.x i) * q + 2 * (T.y j - T.y i) * T.height q +
        (T.x i ^ 2 + T.y i ^ 2 - T.x j ^ 2 - T.y j ^ 2) = 0 := by linarith
    have hdy_pos : 0 < T.y j - T.y i := sub_pos.mpr hlow
    nlinarith
  have haff : 2 * (T.x j - T.x i) * q + 2 * (T.y j - T.y i) * y_w +
      (T.x i ^ 2 + T.y i ^ 2 - T.x j ^ 2 - T.y j ^ 2) =
      (1 - s) * (-((T.x i - T.x j) ^ 2 + (T.y i - T.y j) ^ 2)) +
      s * (((r - T.x i) ^ 2 + (T.height r - T.y i) ^ 2) -
        ((r - T.x j) ^ 2 + (T.height r - T.y j) ^ 2)) := by
    rw [hqx]
    dsimp only [y_w]
    ring
  have hfr_pos : 0 < ((r - T.x i) ^ 2 + (T.height r - T.y i) ^ 2) -
      ((r - T.x j) ^ 2 + (T.height r - T.y j) ^ 2) := by
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1
    nlinarith
  have hdist_sq : dist (T.point r) (T.vertices j) ^ 2 < dist (T.point r) (T.vertices i) ^ 2 := by
    rw [T.dist_point_vertex_sq r j, T.dist_point_vertex_sq r i]
    linarith
  have hdj : 0 ≤ dist (T.point r) (T.vertices j) := dist_nonneg
  have hdi : 0 ≤ dist (T.point r) (T.vertices i) := dist_nonneg
  nlinarith

/-- **Lemma 1 (left case, `lem:key`, `main.tex:338-340`):**
If `p_i` is strictly lower than `p_j` (`T.y i < T.y j`), and `q` is an intersection point between
the perpendicular bisector `b_{i,j}` and `T` strictly to the left of `p_i`, then every point `r`
strictly to the left of `q` that is visible from `p_i` is strictly closer to `p_j` than to `p_i`. -/
theorem lemma_key_left (T : Terrain n) {i j : Fin n} (hlow : T.y i < T.y j)
    {q r : ℝ} (hq_bis : T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j))
    (hq_left : q < T.x i) (hr_left : r < q) (hvis : T.Visible (T.x i) r) :
    dist (T.point r) (T.vertices j) < dist (T.point r) (T.vertices i) := by
  have hri : r < T.x i := lt_trans hr_left hq_left
  have hcross := ((T.visible_iff_cross_le_left hri).mp hvis).2.2 q
    ⟨le_of_lt hr_left, le_of_lt hq_left⟩
  set s : ℝ := (T.x i - q) / (T.x i - r)
  have hs0 : 0 < s := div_pos (sub_pos.mpr hq_left) (sub_pos.mpr hri)
  have hs1 : s < 1 := (div_lt_one (sub_pos.mpr hri)).mpr (by linarith)
  have hdx_pos : 0 < T.x i - r := sub_pos.mpr hri
  have hdx_ne : T.x i - r ≠ 0 := ne_of_gt hdx_pos
  have hqx : q = (1 - s) * T.x i + s * r := by dsimp only [s]; field_simp [hdx_ne]; ring
  have hy_ge : T.height q ≤ (1 - s) * T.y i + s * T.height r := by
    have hq_sub : q - r = (1 - s) * (T.x i - r) := by dsimp only [s]; field_simp [hdx_ne]; ring
    rw [hq_sub] at hcross
    have h1 : (T.height q - T.height r) * (T.x i - r) ≤
        ((T.height (T.x i) - T.height r) * (1 - s)) * (T.x i - r) := by linarith
    have h2 : T.height q - T.height r ≤ (T.height (T.x i) - T.height r) * (1 - s) :=
      le_of_mul_le_mul_right h1 hdx_pos
    rw [T.height_vertex i] at h2
    linarith
  exact T.dist_lt_of_bisector_chord hlow hs0 hs1 hqx hy_ge hq_bis

/-- **Lemma 1 (right case, `lem:key`, `main.tex:338-340`):**
If `p_i` is strictly lower than `p_j` (`T.y i < T.y j`), and `q` is an intersection point between
the perpendicular bisector `b_{i,j}` and `T` strictly to the right of `p_i`, then every point `r`
strictly to the right of `q` visible from `p_i` is strictly closer to `p_j` than to `p_i`. -/
theorem lemma_key_right (T : Terrain n) {i j : Fin n} (hlow : T.y i < T.y j)
    {q r : ℝ} (hq_bis : T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j))
    (hq_right : T.x i < q) (hr_right : q < r) (hvis : T.Visible (T.x i) r) :
    dist (T.point r) (T.vertices j) < dist (T.point r) (T.vertices i) := by
  have hir : T.x i < r := lt_trans hq_right hr_right
  have hcross := ((T.visible_iff_cross_le hir).mp hvis).2.2 q
    ⟨le_of_lt hq_right, le_of_lt hr_right⟩
  set s : ℝ := (q - T.x i) / (r - T.x i)
  have hs0 : 0 < s := div_pos (sub_pos.mpr hq_right) (sub_pos.mpr hir)
  have hs1 : s < 1 := (div_lt_one (sub_pos.mpr hir)).mpr (by linarith)
  have hdx_pos : 0 < r - T.x i := sub_pos.mpr hir
  have hdx_ne : r - T.x i ≠ 0 := ne_of_gt hdx_pos
  have hqx : q = (1 - s) * T.x i + s * r := by dsimp only [s]; field_simp [hdx_ne]; ring
  have hy_ge : T.height q ≤ (1 - s) * T.y i + s * T.height r := by
    have hq_sub : q - T.x i = s * (r - T.x i) := by dsimp only [s]; field_simp [hdx_ne]
    rw [hq_sub] at hcross
    have h1 : (T.height q - T.height (T.x i)) * (r - T.x i) ≤
        ((T.height r - T.height (T.x i)) * s) * (r - T.x i) := by linarith
    have h2 : T.height q - T.height (T.x i) ≤ (T.height r - T.height (T.x i)) * s :=
      le_of_mul_le_mul_right h1 hdx_pos
    rw [T.height_vertex i] at h2
    linarith
  exact T.dist_lt_of_bisector_chord hlow hs0 hs1 hqx hy_ge hq_bis

/-- Consequence of Lemma 1: for `T.y i < T.y j`, there is no bisector intersection visible from `i`
strictly to the left of an existing bisector intersection `q < T.x i`. -/
theorem not_bisector_visible_left (T : Terrain n) {i j : Fin n} (hlow : T.y i < T.y j)
    {q r : ℝ} (hq_bis : T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j))
    (hq_left : q < T.x i) (hr_left : r < q) (hvis : T.Visible (T.x i) r) :
    T.point r ∉ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) := by
  intro hr_bis
  have hlt := T.lemma_key_left hlow hq_bis hq_left hr_left hvis
  have heq := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hr_bis
  linarith

/-- Consequence of Lemma 1: for `T.y i < T.y j`, there is no bisector intersection visible from `i`
strictly to the right of an existing bisector intersection `T.x i < q`. -/
theorem not_bisector_visible_right (T : Terrain n) {i j : Fin n} (hlow : T.y i < T.y j)
    {q r : ℝ} (hq_bis : T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j))
    (hq_right : T.x i < q) (hr_right : q < r) (hvis : T.Visible (T.x i) r) :
    T.point r ∉ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) := by
  intro hr_bis
  have hlt := T.lemma_key_right hlow hq_bis hq_right hr_right hvis
  have heq := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hr_bis
  linarith

/-- The set of points on `T` lying on `b_{i,j}` and visible from both `p_i` and `p_j`. -/
def visibleBisectorPts (T : Terrain n) (i j : Fin n) : Set ℝ :=
  {q ∈ T.domain |
    T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) ∧
    T.Visible (T.x i) q ∧ T.Visible (T.x j) q}

theorem mem_visibleBisectorPts_iff (T : Terrain n) {i j : Fin n} {q : ℝ} :
    q ∈ T.visibleBisectorPts i j ↔
      q ∈ T.domain ∧
      T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) ∧
      T.Visible (T.x i) q ∧ T.Visible (T.x j) q := by
  rfl

private theorem visibleBisectorPts_of_y_lt (T : Terrain n) {i j : Fin n} (hlow : T.y i < T.y j) :
    (T.visibleBisectorPts i j).Finite ∧ (T.visibleBisectorPts i j).ncard ≤ 2 := by
  set SL := T.visibleBisectorPts i j ∩ Set.Iio (T.x i)
  set SR := T.visibleBisectorPts i j ∩ Set.Ioi (T.x i)
  have hL_sub : SL.Subsingleton := by
    intro a ha b hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd ha.1.2.1 (T.not_bisector_visible_left hlow hb.1.2.1 hb.2 hab ha.1.2.2.1)
    · rfl
    · exact absurd hb.1.2.1 (T.not_bisector_visible_left hlow ha.1.2.1 ha.2 hba hb.1.2.2.1)
  have hR_sub : SR.Subsingleton := by
    intro a ha b hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd hb.1.2.1 (T.not_bisector_visible_right hlow ha.1.2.1 ha.2 hab hb.1.2.2.1)
    · rfl
    · exact absurd ha.1.2.1 (T.not_bisector_visible_right hlow hb.1.2.1 hb.2 hba ha.1.2.2.1)
  have hcov : T.visibleBisectorPts i j ⊆ SL ∪ SR := by
    intro q hq
    rcases lt_trichotomy q (T.x i) with hqL | rfl | hqR
    · exact Or.inl ⟨hq, hqL⟩
    · exfalso
      have hdist := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hq.2.1
      rw [T.point_vertex i, dist_self] at hdist
      have hne_v : T.vertices i ≠ T.vertices j := fun h ↦ by
        have h1 : (T.vertices i) 1 = (T.vertices j) 1 := congrArg (fun p : Point2D ↦ p 1) h
        rw [T.vertex_one_eq_y, T.vertex_one_eq_y] at h1
        linarith
      have hpos : 0 < dist (T.vertices i) (T.vertices j) := dist_pos.mpr hne_v
      linarith
    · exact Or.inr ⟨hq, hqR⟩
  have hfin : (T.visibleBisectorPts i j).Finite :=
    (hL_sub.finite.union hR_sub.finite).subset hcov
  refine ⟨hfin, ?_⟩
  calc (T.visibleBisectorPts i j).ncard
      ≤ (SL ∪ SR).ncard := Set.ncard_le_ncard hcov (hL_sub.finite.union hR_sub.finite)
    _ ≤ SL.ncard + SR.ncard := Set.ncard_union_le SL SR
    _ ≤ 1 + 1 := Nat.add_le_add (ncard_le_one_of_subsingleton hL_sub)
        (ncard_le_one_of_subsingleton hR_sub)
    _ = 2 := rfl

/-- Every pair of distinct viewpoints produces at most two mutually visible bisector intersections
on `T` (used in Theorem 1 and Section 3). -/
theorem visibleBisectorPts_finite_and_ncard_le_two (T : Terrain n) {i j : Fin n} (hij : i ≠ j) :
    (T.visibleBisectorPts i j).Finite ∧ (T.visibleBisectorPts i j).ncard ≤ 2 := by
  have hx_ne : T.x i ≠ T.x j := fun h ↦ hij (T.x_injective h)
  rcases lt_trichotomy (T.y i) (T.y j) with hlt | heq | hgt
  · exact T.visibleBisectorPts_of_y_lt hlt
  · have hsub : (T.visibleBisectorPts i j).Subsingleton := by
      intro a ha b hb
      have hsq_a := (T.point_mem_perpBisector_iff a i j).mp ha.2.1
      have hsq_b := (T.point_mem_perpBisector_iff b i j).mp hb.2.1
      rw [heq] at hsq_a hsq_b
      have hdiff : 2 * (a - b) * (T.x j - T.x i) = 0 := by linarith
      have hdx_ne : T.x j - T.x i ≠ 0 := sub_ne_zero.mpr (Ne.symm hx_ne)
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · exact absurd h2 hdx_ne
    exact ⟨hsub.finite, le_trans (ncard_le_one_of_subsingleton hsub) (by decide)⟩
  · have hsym : T.visibleBisectorPts i j = T.visibleBisectorPts j i := by
      ext q
      simp only [mem_visibleBisectorPts_iff, AffineSubspace.perpBisector_comm]
      tauto
    rw [hsym]
    exact T.visibleBisectorPts_of_y_lt hgt

/-! ### Lemma 2 (`lem:order`, `main.tex:351-355`, Order Claim) -/

/-- **Lemma 2 (Order Claim, `lem:order`, `main.tex:351-355`, Claim 2.1 in Ben-Moshe et al. 2007):**
Let `a < b < c < d` be `x`-coordinates of four points on `T`. If `a` sees `c` and `b` sees `d`,
then `a` sees `d`. -/
theorem lemma_order_claim (T : Terrain n) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : T.Visible a c) (hbd : T.Visible b d) :
    T.Visible a d := by
  have hac_lt : a < c := lt_trans hab hbc
  have hbd_lt : b < d := lt_trans hbc hcd
  have had_lt : a < d := lt_trans hac_lt hcd
  rw [visible_iff_cross_le hac_lt] at hac
  rw [visible_iff_cross_le hbd_lt] at hbd
  rw [visible_iff_cross_le had_lt]
  refine ⟨hac.1, hbd.2.1, fun u hu ↦ ?_⟩
  have hb_ac := hac.2.2 b ⟨le_of_lt hab, le_of_lt hbc⟩
  have hc_bd := hbd.2.2 c ⟨le_of_lt hbc, le_of_lt hcd⟩
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hca : 0 < c - a := sub_pos.mpr hac_lt
  have hdb : 0 < d - b := sub_pos.mpr hbd_lt
  have hba : 0 < b - a := sub_pos.mpr hab
  have hda : 0 < d - a := sub_pos.mpr had_lt
  have hslope_ac_ad :
      (T.height c - T.height a) * (d - a) ≤ (T.height d - T.height a) * (c - a) := by
    have hcomb : ((T.height d - T.height a) * (c - a) -
        (T.height c - T.height a) * (d - a)) * (c - b) =
        ((T.height c - T.height a) * (b - a) - (T.height b - T.height a) * (c - a)) * (d - c) +
        ((T.height d - T.height b) * (c - b) - (T.height c - T.height b) * (d - b)) * (c - a) := by
      ring
    nlinarith
  have hslope_ad_bd :
      (T.height d - T.height a) * (d - b) ≤ (T.height d - T.height b) * (d - a) := by
    have hcomb : ((T.height d - T.height b) * (d - a) -
        (T.height d - T.height a) * (d - b)) * (c - b) =
        ((T.height c - T.height a) * (b - a) - (T.height b - T.height a) * (c - a)) * (d - b) +
        ((T.height d - T.height b) * (c - b) - (T.height c - T.height b) * (d - b)) * (b - a) := by
      ring
    nlinarith
  by_cases huc : u ≤ c
  · have hu_ac := hac.2.2 u ⟨hu.1, huc⟩
    have hua : 0 ≤ u - a := sub_nonneg.mpr hu.1
    nlinarith
  · have hbu : b ≤ u := le_of_lt (lt_trans hbc (not_le.mp huc))
    have hu_bd := hbd.2.2 u ⟨hbu, hu.2⟩
    have hdu : 0 ≤ d - u := sub_nonneg.mpr hu.2
    have h1 : ((T.height u - T.height a) * (d - a) -
        (T.height d - T.height a) * (u - a)) * (d - b) =
        ((T.height u - T.height b) * (d - b) - (T.height d - T.height b) * (u - b)) * (d - a) +
        ((T.height d - T.height a) * (d - b) - (T.height d - T.height b) * (d - a)) * (d - u) := by
      ring
    nlinarith

/-! ### Vertex-Only Visibility Criterion -/

/-- For a piecewise-linear terrain, checking visibility between `s < t` reduces to checking only
the terrain vertices strictly between `s` and `t`. -/
theorem visible_iff_vertices_between {T : Terrain n} {s t : ℝ} (hst : s < t) :
    T.Visible s t ↔
      s ∈ T.domain ∧ t ∈ T.domain ∧
        ∀ j : Fin n, s < T.x j → T.x j < t →
          (T.y j - T.height s) * (t - s) ≤ (T.height t - T.height s) * (T.x j - s) := by
  rw [visible_iff_cross_le hst]
  constructor
  · rintro ⟨hs, ht, hall⟩
    refine ⟨hs, ht, fun j h1 h2 ↦ ?_⟩
    simpa [T.height_vertex j] using hall (T.x j) ⟨le_of_lt h1, le_of_lt h2⟩
  · rintro ⟨hs, ht, hverts⟩
    refine ⟨hs, ht, fun u hu ↦ ?_⟩
    have hs' := T.mem_domain_iff.mp hs
    have ht' := T.mem_domain_iff.mp ht
    have hu_dom : u ∈ T.domain := T.mem_domain_iff.mpr ⟨le_trans hs'.1 hu.1, le_trans hu.2 ht'.2⟩
    obtain ⟨k, hlo, hhi⟩ := T.exists_edge_of_mem_domain hu_dom
    set xL := T.x ⟨k.1, by have := T.hn; omega⟩
    set xR := T.x ⟨k.1 + 1, by have := T.hn; omega⟩
    set a := max s xL
    set b := min t xR
    have ha_le_u : a ≤ u := max_le hu.1 hlo
    have hu_le_b : u ≤ b := le_min hu.2 hhi
    have ha_edge : a ∈ Set.Icc xL xR := ⟨le_max_right _ _, le_trans ha_le_u hhi⟩
    have hb_edge : b ∈ Set.Icc xL xR := ⟨le_trans hlo hu_le_b, min_le_right _ _⟩
    have h_at_a : (T.height a - T.height s) * (t - s) ≤
        (T.height t - T.height s) * (a - s) := by
      by_cases h1 : s ≤ xL
      · have ha_eq : a = xL := max_eq_right h1
        rw [ha_eq]
        rcases eq_or_lt_of_le h1 with rfl | hlt1
        · simp
        · by_cases hxt : xL = t
          · rw [hxt]
          · have hlt2 : xL < t := lt_of_le_of_ne (le_trans hlo hu.2) hxt
            simpa [xL, T.height_vertex] using hverts ⟨k.1, by have := T.hn; omega⟩ hlt1 hlt2
      · have ha_eq : a = s := max_eq_left (le_of_lt (not_le.mp h1))
        rw [ha_eq]; simp
    have h_at_b : (T.height b - T.height s) * (t - s) ≤
        (T.height t - T.height s) * (b - s) := by
      by_cases h1 : xR ≤ t
      · have hb_eq : b = xR := min_eq_right h1
        rw [hb_eq]
        rcases eq_or_lt_of_le h1 with rfl | hlt2
        · simp
        · by_cases hsr : s = xR
          · rw [← hsr]; simp
          · have hlt1 : s < xR := lt_of_le_of_ne (le_trans hu.1 hhi) hsr
            simpa [xR, T.height_vertex] using hverts ⟨k.1 + 1, by have := T.hn; omega⟩ hlt1 hlt2
      · have hb_eq : b = t := min_eq_left (le_of_lt (not_le.mp h1))
        rw [hb_eq]
    have haff_u := T.height_eq_edgeLine (by have := T.hn; omega) hlo hhi
    have haff_a := T.height_eq_edgeLine (by have := T.hn; omega) ha_edge.1 ha_edge.2
    have haff_b := T.height_eq_edgeLine (by have := T.hn; omega) hb_edge.1 hb_edge.2
    rcases eq_or_lt_of_le (le_trans ha_le_u hu_le_b) with hab_eq | hab_lt
    · have hua : u = a := le_antisymm (by linarith) ha_le_u
      rwa [hua]
    · set m := T.edgeSlope k.1 (by have := T.hn; omega)
      have hhu : T.height u - T.height a = m * (u - a) := by
        rw [haff_u, haff_a, T.edgeLine_sub]
      have hhb : T.height b - T.height a = m * (b - a) := by
        rw [haff_b, haff_a, T.edgeLine_sub]
      have hident : ((T.height u - T.height s) * (t - s) -
          (T.height t - T.height s) * (u - s)) * (b - a) =
          ((T.height a - T.height s) * (t - s) -
            (T.height t - T.height s) * (a - s)) * (b - u) +
          ((T.height b - T.height s) * (t - s) -
            (T.height t - T.height s) * (b - s)) * (u - a) := by
        have h1 : T.height u = T.height a + m * (u - a) := by linarith
        have h2 : T.height b = T.height a + m * (b - a) := by linarith
        rw [h1, h2]; ring
      have hba : 0 < b - a := sub_pos.mpr hab_lt
      have hbu : 0 ≤ b - u := sub_nonneg.mpr hu_le_b
      have hua : 0 ≤ u - a := sub_nonneg.mpr ha_le_u
      nlinarith

/-- Rightward visibility from vertex `i` to `t > T.x i` reduces to intermediate vertices. -/
theorem visible_right_iff_vertices (T : Terrain n) {i : Fin n} {t : ℝ}
    (ht : t ∈ T.domain) (hlt : T.x i < t) :
    T.Visible (T.x i) t ↔
      ∀ j : Fin n, i < j → T.x j < t →
        (T.y j - T.y i) * (t - T.x i) ≤ (T.height t - T.y i) * (T.x j - T.x i) := by
  rw [visible_iff_vertices_between hlt]
  constructor
  · rintro ⟨_, _, hall⟩ j hij hjt
    simpa [T.height_vertex] using hall j (T.x_strictMono hij) hjt
  · intro hverts
    refine ⟨T.x_mem_domain i, ht, fun j h1 h2 ↦ ?_⟩
    simpa [T.height_vertex] using hverts j (T.x_lt_x_iff.mp h1) h2

/-- Leftward visibility from vertex `i` to `t < T.x i` reduces to intermediate vertices. -/
theorem visible_left_iff_vertices (T : Terrain n) {i : Fin n} {t : ℝ}
    (ht : t ∈ T.domain) (hlt : t < T.x i) :
    T.Visible (T.x i) t ↔
      ∀ j : Fin n, j < i → t < T.x j →
        (T.y j - T.y i) * (T.x i - t) ≤ (T.height t - T.y i) * (T.x i - T.x j) := by
  rw [visible_comm, visible_iff_vertices_between hlt]
  constructor
  · rintro ⟨_, _, hall⟩ j hji htj
    have h := hall j htj (T.x_strictMono hji)
    rw [T.height_vertex i] at h
    nlinarith
  · intro hverts
    refine ⟨ht, T.x_mem_domain i, fun j h1 h2 ↦ ?_⟩
    have h := hverts j (T.x_lt_x_iff.mp h2) h1
    rw [T.height_vertex i]
    nlinarith

end Terrain

end Papers.arxiv_2301_05049
