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

public import Papers.arxiv_2301_05049.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Level Visibility Structure and Finiteness of Map Events

This module analyzes the restriction of terrain viewsheds and perpendicular bisectors to
individual edges, proving finiteness of all diagram event sets (`ColVis`, `VorVis`, and their
one-sided variants) and characterizing type-(iii) Voronoi events.

## Main results

* `Terrain.visible_on_open_edge_right`, `Terrain.visible_on_open_edge_left`,
  `Terrain.visible_on_open_edge_incident`: exact interval shape of a viewshed on each open edge.
* `Terrain.colVisEvents_finite`, `Terrain.colVisEventsRight_finite`,
  `Terrain.colVisEventsLeft_finite`: finiteness of colored visibility map event sets.
* `Terrain.bisector_inter_edge_subsingleton`, `Terrain.allBisectorPts_finite`: under
  `NoEdgeOnBisector`, each bisector meets each edge in at most one point.
* `Terrain.vorVisEvent_mem_colVis_or_bisector`, `Terrain.vorVisEvents_finite`: every non-`ColVis`
  event of `VorVis(T, P)` is a mutually visible bisector intersection, and `VorVis(T, P)` has
  finitely many events.
-/

public section

namespace Papers.arxiv_2301_05049

namespace Terrain

variable {n : ℕ}

/-! ### Edge-Level Viewshed Structure -/

/-- On any open edge `(x_k, x_{k+1})` strictly to the right of vertex `i`, the visible points from
`i` form an upward-closed ray inside `(x_k, x_{k+1})` (either empty, the full open edge, or
`[a, x_{k+1})` for a unique `a ∈ (x_k, x_{k+1})`). -/
theorem visible_on_open_edge_right (T : Terrain n) {i : Fin n} {k : ℕ} (hk : k + 1 < n)
    (hik : i.1 < k) :
    let S := {t ∈ Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) | T.Visible (T.x i) t}
    S = ∅ ∨ S = Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) ∨
      ∃ a ∈ Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩),
        S = Set.Ico a (T.x ⟨k + 1, hk⟩) := by
  intro S
  set xk := T.x ⟨k, by omega⟩
  set xk1 := T.x ⟨k + 1, hk⟩
  have hxi_lt_xk : T.x i < xk := T.x_strictMono hik
  have hJ_nonempty : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.1 ≤ k).Nonempty :=
    ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, le_rfl⟩⟩
  set J := Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.1 ≤ k
  set M : ℝ := J.sup' hJ_nonempty (fun j ↦ (T.y j - T.y i) / (T.x j - T.x i))
  have hchar : ∀ t ∈ Set.Ioo xk xk1,
      T.Visible (T.x i) t ↔ M * (t - T.x i) ≤ T.edgeLine k hk t - T.y i := by
    intro t ht
    have ht_dom : t ∈ T.domain :=
      T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) (le_of_lt ht.1),
        le_trans (le_of_lt ht.2) (T.x_le_xMax _)⟩
    have hxi_lt_t : T.x i < t := lt_trans hxi_lt_xk ht.1
    rw [T.visible_right_iff_vertices ht_dom hxi_lt_t,
      T.height_eq_edgeLine hk (le_of_lt ht.1) (le_of_lt ht.2)]
    constructor
    · intro hall
      have hle_M : M ≤ (T.edgeLine k hk t - T.y i) / (t - T.x i) := by
        rw [Finset.sup'_le_iff]
        intro j hj
        obtain ⟨_, hij, hjk⟩ := Finset.mem_filter.mp hj
        have hjt : T.x j < t :=
          lt_of_le_of_lt (T.x_strictMono.monotone (show j ≤ ⟨k, by omega⟩ from hjk)) ht.1
        have h1 := hall j hij hjt
        have hdxj : 0 < T.x j - T.x i := sub_pos.mpr (T.x_strictMono hij)
        have hdxt : 0 < t - T.x i := sub_pos.mpr hxi_lt_t
        rw [div_le_div_iff₀ hdxj hdxt]
        exact h1
      exact (le_div_iff₀ (sub_pos.mpr hxi_lt_t)).mp hle_M
    · intro hM j hij hjt
      have hjk : j.1 ≤ k := by
        by_contra hgt
        have hkj : k + 1 ≤ j.1 := by omega
        have hxle : xk1 ≤ T.x j := T.x_strictMono.monotone (show ⟨k + 1, hk⟩ ≤ j from hkj)
        linarith [ht.2]
      have hj_mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk⟩
      have hslope_le : (T.y j - T.y i) / (T.x j - T.x i) ≤ M :=
        Finset.le_sup' (fun j ↦ (T.y j - T.y i) / (T.x j - T.x i)) hj_mem
      have hdxj : 0 < T.x j - T.x i := sub_pos.mpr (T.x_strictMono hij)
      have hdxt : 0 < t - T.x i := sub_pos.mpr hxi_lt_t
      have h1 : (T.y j - T.y i) / (T.x j - T.x i) ≤
          (T.edgeLine k hk t - T.y i) / (t - T.x i) :=
        le_trans hslope_le ((le_div_iff₀ hdxt).mpr hM)
      exact (div_le_div_iff₀ hdxj hdxt).mp h1
  set sE := T.edgeSlope k hk
  set c0 := T.y ⟨k, by omega⟩ - T.y i - M * (xk - T.x i)
  have hlin : ∀ t, T.edgeLine k hk t - T.y i - M * (t - T.x i) = (sE - M) * (t - xk) + c0 := by
    intro t; rw [T.edgeLine_apply]; dsimp only [sE, c0, xk]; ring
  have hc0_le : c0 ≤ 0 := by
    have hk_mem : (⟨k, by omega⟩ : Fin n) ∈ J :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, le_rfl⟩
    have hsk_le : (T.y ⟨k, by omega⟩ - T.y i) / (xk - T.x i) ≤ M :=
      Finset.le_sup' (fun j ↦ (T.y j - T.y i) / (T.x j - T.x i)) hk_mem
    have hdx : 0 < xk - T.x i := sub_pos.mpr hxi_lt_xk
    have := (div_le_iff₀ hdx).mp hsk_le
    dsimp only [c0]; linarith
  by_cases hslope : sE ≤ M
  · by_cases heq0 : sE = M ∧ c0 = 0
    · right; left
      ext t
      change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ t ∈ Set.Ioo xk xk1
      refine ⟨And.left, fun ht ↦ ⟨ht, (hchar t ht).mpr ?_⟩⟩
      have := hlin t
      rw [heq0.1, heq0.2] at this
      linarith
    · left
      ext t
      change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ False
      refine ⟨fun ⟨ht, hv⟩ ↦ ?_, False.elim⟩
      rw [hchar t ht] at hv
      have hval := hlin t
      have hdt : 0 < t - xk := sub_pos.mpr ht.1
      have hneg : (sE - M) * (t - xk) + c0 < 0 := by
        rcases lt_or_eq_of_le hslope with hlt_s | heq_s
        · nlinarith
        · have hc_lt : c0 < 0 := lt_of_le_of_ne hc0_le fun hc ↦ heq0 ⟨heq_s, hc⟩
          nlinarith
      linarith
  · have hMsE : 0 < sE - M := sub_pos.mpr (not_le.mp hslope)
    set a := xk - c0 / (sE - M)
    have ha_ge : xk ≤ a := by
      have hdiv : c0 / (sE - M) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc0_le (le_of_lt hMsE)
      dsimp only [a]; linarith
    by_cases ha_eq : a = xk
    · right; left
      ext t
      change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ t ∈ Set.Ioo xk xk1
      refine ⟨And.left, fun ht ↦ ⟨ht, (hchar t ht).mpr ?_⟩⟩
      have hval := hlin t
      have hc0_zero : c0 = 0 := by
        have : c0 / (sE - M) = 0 := by dsimp only [a] at ha_eq; linarith
        exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hMsE)
      have hdt : 0 < t - xk := sub_pos.mpr ht.1
      nlinarith
    · have ha_gt : xk < a := lt_of_le_of_ne ha_ge (Ne.symm ha_eq)
      by_cases ha_lt : a < xk1
      · right; right
        refine ⟨a, ⟨ha_gt, ha_lt⟩, ?_⟩
        ext t
        change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ a ≤ t ∧ t < xk1
        have ha_def : (sE - M) * (a - xk) + c0 = 0 := by
          dsimp only [a]; field_simp [ne_of_gt hMsE]; ring
        constructor
        · rintro ⟨ht, hvis⟩
          rw [hchar t ht] at hvis
          have hval := hlin t
          refine ⟨by nlinarith, ht.2⟩
        · rintro ⟨hat, htx⟩
          have ht : t ∈ Set.Ioo xk xk1 := ⟨lt_of_lt_of_le ha_gt hat, htx⟩
          refine ⟨ht, (hchar t ht).mpr ?_⟩
          have hval := hlin t
          nlinarith
      · left
        ext t
        change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ False
        refine ⟨fun ⟨ht, hvis⟩ ↦ ?_, False.elim⟩
        rw [hchar t ht] at hvis
        have hval := hlin t
        have ha_def : (sE - M) * (a - xk) + c0 = 0 := by
          dsimp only [a]; field_simp [ne_of_gt hMsE]; ring
        have hta : t < a := lt_of_lt_of_le ht.2 (not_lt.mp ha_lt)
        nlinarith

/-- Symmetric edge-level visibility structure on an open edge `(x_k, x_{k+1})` strictly to the left
of vertex `i`: the visible subset is either empty, the whole open edge, or `(x_k, b]` for a unique
`b ∈ (x_k, x_{k+1})`. -/
theorem visible_on_open_edge_left (T : Terrain n) {i : Fin n} {k : ℕ} (hk : k + 1 < n)
    (hki : k + 1 < i.1) :
    let S := {t ∈ Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) | T.Visible (T.x i) t}
    S = ∅ ∨ S = Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) ∨
      ∃ b ∈ Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩),
        S = Set.Ioc (T.x ⟨k, by omega⟩) b := by
  intro S
  set xk := T.x ⟨k, by omega⟩
  set xk1 := T.x ⟨k + 1, hk⟩
  have hxk1_lt_xi : xk1 < T.x i := T.x_strictMono hki
  have hJ_nonempty : (Finset.univ.filter fun j : Fin n ↦ k + 1 ≤ j.1 ∧ j < i).Nonempty :=
    ⟨⟨k + 1, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hki⟩⟩
  set J := Finset.univ.filter fun j : Fin n ↦ k + 1 ≤ j.1 ∧ j < i
  set M : ℝ := J.sup' hJ_nonempty (fun j ↦ (T.y j - T.y i) / (T.x i - T.x j))
  have hchar : ∀ t ∈ Set.Ioo xk xk1,
      T.Visible (T.x i) t ↔ M * (T.x i - t) ≤ T.edgeLine k hk t - T.y i := by
    intro t ht
    have ht_dom : t ∈ T.domain :=
      T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) (le_of_lt ht.1),
        le_trans (le_of_lt ht.2) (T.x_le_xMax _)⟩
    have ht_lt_xi : t < T.x i := lt_trans ht.2 hxk1_lt_xi
    rw [T.visible_left_iff_vertices ht_dom ht_lt_xi,
      T.height_eq_edgeLine hk (le_of_lt ht.1) (le_of_lt ht.2)]
    constructor
    · intro hall
      have hle_M : M ≤ (T.edgeLine k hk t - T.y i) / (T.x i - t) := by
        rw [Finset.sup'_le_iff]
        intro j hj
        obtain ⟨_, hkj, hji⟩ := Finset.mem_filter.mp hj
        have htj : t < T.x j :=
          lt_of_lt_of_le ht.2 (T.x_strictMono.monotone (show ⟨k + 1, hk⟩ ≤ j from hkj))
        have h1 := hall j hji htj
        have hdxj : 0 < T.x i - T.x j := sub_pos.mpr (T.x_strictMono hji)
        have hdxt : 0 < T.x i - t := sub_pos.mpr ht_lt_xi
        rw [div_le_div_iff₀ hdxj hdxt]
        exact h1
      exact (le_div_iff₀ (sub_pos.mpr ht_lt_xi)).mp hle_M
    · intro hM j hji htj
      have hkj : k + 1 ≤ j.1 := by
        by_contra hlt
        have hjk : j.1 ≤ k := by omega
        have hxle : T.x j ≤ xk := T.x_strictMono.monotone (show j ≤ ⟨k, by omega⟩ from hjk)
        linarith [ht.1]
      have hj_mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hji⟩
      have hslope_le : (T.y j - T.y i) / (T.x i - T.x j) ≤ M :=
        Finset.le_sup' (fun j ↦ (T.y j - T.y i) / (T.x i - T.x j)) hj_mem
      have hdxj : 0 < T.x i - T.x j := sub_pos.mpr (T.x_strictMono hji)
      have hdxt : 0 < T.x i - t := sub_pos.mpr ht_lt_xi
      have h1 : (T.y j - T.y i) / (T.x i - T.x j) ≤
          (T.edgeLine k hk t - T.y i) / (T.x i - t) :=
        le_trans hslope_le ((le_div_iff₀ hdxt).mpr hM)
      exact (div_le_div_iff₀ hdxj hdxt).mp h1
  set sE := T.edgeSlope k hk
  set c1 := T.y ⟨k + 1, hk⟩ - T.y i - M * (T.x i - xk1)
  have hlin : ∀ t, T.edgeLine k hk t - T.y i - M * (T.x i - t) = (-sE - M) * (xk1 - t) + c1 := by
    intro t
    have hre : T.edgeLine k hk t = T.y ⟨k + 1, hk⟩ - sE * (xk1 - t) := by
      have hsub := T.edgeLine_sub k hk t xk1
      rw [T.edgeLine_right k hk] at hsub
      linarith
    rw [hre]; dsimp only [c1, xk1]; ring
  have hc1_le : c1 ≤ 0 := by
    have hk1_mem : (⟨k + 1, hk⟩ : Fin n) ∈ J :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hki⟩
    have hsk_le : (T.y ⟨k + 1, hk⟩ - T.y i) / (T.x i - xk1) ≤ M :=
      Finset.le_sup' (fun j ↦ (T.y j - T.y i) / (T.x i - T.x j)) hk1_mem
    have hdx : 0 < T.x i - xk1 := sub_pos.mpr hxk1_lt_xi
    have := (div_le_iff₀ hdx).mp hsk_le
    dsimp only [c1]; linarith
  by_cases hslope : -sE ≤ M
  · by_cases heq0 : -sE = M ∧ c1 = 0
    · right; left
      ext t
      change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ t ∈ Set.Ioo xk xk1
      refine ⟨And.left, fun ht ↦ ⟨ht, (hchar t ht).mpr ?_⟩⟩
      have := hlin t
      rw [heq0.1, heq0.2] at this
      linarith
    · left
      ext t
      change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ False
      refine ⟨fun ⟨ht, hv⟩ ↦ ?_, False.elim⟩
      rw [hchar t ht] at hv
      have hval := hlin t
      have hdt : 0 < xk1 - t := sub_pos.mpr ht.2
      have hneg : (-sE - M) * (xk1 - t) + c1 < 0 := by
        rcases lt_or_eq_of_le hslope with hlt_s | heq_s
        · nlinarith
        · have hc_lt : c1 < 0 := lt_of_le_of_ne hc1_le fun hc ↦ heq0 ⟨heq_s, hc⟩
          nlinarith
      linarith
  · have hMsE : 0 < -sE - M := sub_pos.mpr (not_le.mp hslope)
    set b := xk1 + c1 / (-sE - M)
    have hb_le : b ≤ xk1 := by
      have hdiv : c1 / (-sE - M) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc1_le (le_of_lt hMsE)
      dsimp only [b]; linarith
    by_cases hb_eq : b = xk1
    · right; left
      ext t
      change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ t ∈ Set.Ioo xk xk1
      refine ⟨And.left, fun ht ↦ ⟨ht, (hchar t ht).mpr ?_⟩⟩
      have hval := hlin t
      have hc1_zero : c1 = 0 := by
        have : c1 / (-sE - M) = 0 := by dsimp only [b] at hb_eq; linarith
        exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hMsE)
      have hdt : 0 < xk1 - t := sub_pos.mpr ht.2
      nlinarith
    · have hb_lt : b < xk1 := lt_of_le_of_ne hb_le hb_eq
      by_cases hb_gt : xk < b
      · right; right
        refine ⟨b, ⟨hb_gt, hb_lt⟩, ?_⟩
        ext t
        change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ xk < t ∧ t ≤ b
        have hb_def : (-sE - M) * (xk1 - b) + c1 = 0 := by
          dsimp only [b]; field_simp [ne_of_gt hMsE]; ring
        constructor
        · rintro ⟨ht, hvis⟩
          rw [hchar t ht] at hvis
          have hval := hlin t
          refine ⟨ht.1, by nlinarith⟩
        · rintro ⟨hxt, htb⟩
          have ht : t ∈ Set.Ioo xk xk1 := ⟨hxt, lt_of_le_of_lt htb hb_lt⟩
          refine ⟨ht, (hchar t ht).mpr ?_⟩
          have hval := hlin t
          nlinarith
      · left
        ext t
        change (t ∈ Set.Ioo xk xk1 ∧ T.Visible (T.x i) t) ↔ False
        refine ⟨fun ⟨ht, hvis⟩ ↦ ?_, False.elim⟩
        rw [hchar t ht] at hvis
        have hval := hlin t
        have hb_def : (-sE - M) * (xk1 - b) + c1 = 0 := by
          dsimp only [b]; field_simp [ne_of_gt hMsE]; ring
        have hbt : b < t := lt_of_le_of_lt (not_lt.mp hb_gt) ht.1
        nlinarith

/-- On an edge incident to vertex `i`, every point of the open edge is visible from `i`. -/
theorem visible_on_open_edge_incident (T : Terrain n) {i : Fin n} {k : ℕ} (hk : k + 1 < n)
    (hinc : i.1 = k ∨ i.1 = k + 1) :
    {t ∈ Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) | T.Visible (T.x i) t} =
      Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) := by
  ext t
  change (t ∈ Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) ∧ T.Visible (T.x i) t) ↔
    t ∈ Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩)
  refine ⟨And.left, fun ht ↦ ⟨ht, ?_⟩⟩
  have hi_edge : T.x i ∈ Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩) := by
    rcases hinc with h0 | h1
    · have : i = ⟨k, by omega⟩ := Fin.ext h0
      rw [this]
      exact ⟨le_rfl, le_of_lt (lt_trans ht.1 ht.2)⟩
    · have : i = ⟨k + 1, hk⟩ := Fin.ext h1
      rw [this]
      exact ⟨le_of_lt (lt_trans ht.1 ht.2), le_rfl⟩
  exact T.visible_of_same_edge hk hi_edge ⟨le_of_lt ht.1, le_of_lt ht.2⟩

private theorem mem_Ioo_of_mem_ball {a b q t : ℝ}
    (ht : t ∈ Set.Ioo (q - min (q - a) (b - q)) (q + min (q - a) (b - q))) :
    t ∈ Set.Ioo a b :=
  ⟨by linarith [ht.1, min_le_left (q - a) (b - q)],
    by linarith [ht.2, min_le_right (q - a) (b - q)]⟩

/-- For each viewpoint `i`, there is a finite set `B` of breakpoints (at most one per open edge
plus the terrain vertices) such that `t ↦ T.Visible (T.x i) t` is locally constant off `B`. -/
theorem exists_finite_visibility_breakpoints (T : Terrain n) (i : Fin n) :
    ∃ B : Set ℝ, B.Finite ∧ T.vertexXs ⊆ B ∧
      ∀ q ∈ T.openDomain \ B, ∃ ε > 0,
        ∀ t₁ ∈ Set.Ioo (q - ε) (q + ε), ∀ t₂ ∈ Set.Ioo (q - ε) (q + ε),
          (T.Visible (T.x i) t₁ ↔ T.Visible (T.x i) t₂) := by
  have hconst_empty : ∀ {a b : ℝ},
      {t ∈ Set.Ioo a b | T.Visible (T.x i) t} = ∅ →
      ∀ q ∈ Set.Ioo a b \ (∅ : Set ℝ), ∃ ε > 0,
        ∀ t₁ ∈ Set.Ioo (q - ε) (q + ε), ∀ t₂ ∈ Set.Ioo (q - ε) (q + ε),
          (T.Visible (T.x i) t₁ ↔ T.Visible (T.x i) t₂) := by
    intro a b hemp q hq
    refine ⟨min (q - a) (b - q), lt_min (sub_pos.mpr hq.1.1) (sub_pos.mpr hq.1.2),
      fun t₁ ht₁ t₂ ht₂ ↦ iff_of_false
        (fun hv ↦ by have : t₁ ∈ (∅ : Set ℝ) := hemp ▸ ⟨mem_Ioo_of_mem_ball ht₁, hv⟩; exact this)
        (fun hv ↦ by have : t₂ ∈ (∅ : Set ℝ) := hemp ▸ ⟨mem_Ioo_of_mem_ball ht₂, hv⟩; exact this)⟩
  have hconst_full : ∀ {a b : ℝ},
      {t ∈ Set.Ioo a b | T.Visible (T.x i) t} = Set.Ioo a b →
      ∀ q ∈ Set.Ioo a b \ (∅ : Set ℝ), ∃ ε > 0,
        ∀ t₁ ∈ Set.Ioo (q - ε) (q + ε), ∀ t₂ ∈ Set.Ioo (q - ε) (q + ε),
          (T.Visible (T.x i) t₁ ↔ T.Visible (T.x i) t₂) := by
    intro a b hfull q hq
    refine ⟨min (q - a) (b - q), lt_min (sub_pos.mpr hq.1.1) (sub_pos.mpr hq.1.2),
      fun t₁ ht₁ t₂ ht₂ ↦ iff_of_true
        ((Set.ext_iff.mp hfull t₁).mpr (mem_Ioo_of_mem_ball ht₁)).2
        ((Set.ext_iff.mp hfull t₂).mpr (mem_Ioo_of_mem_ball ht₂)).2⟩
  have hedge : ∀ k : Fin (n - 1), ∃ bk : Set ℝ, bk.Finite ∧
      ∀ q ∈ Set.Ioo (T.x ⟨k.1, by have := T.hn; omega⟩)
          (T.x ⟨k.1 + 1, by have := T.hn; omega⟩) \ bk,
        ∃ ε > 0, ∀ t₁ ∈ Set.Ioo (q - ε) (q + ε), ∀ t₂ ∈ Set.Ioo (q - ε) (q + ε),
          (T.Visible (T.x i) t₁ ↔ T.Visible (T.x i) t₂) := by
    intro k
    have hk : k.1 + 1 < n := by have := T.hn; omega
    set xk := T.x ⟨k.1, by omega⟩
    set xk1 := T.x ⟨k.1 + 1, hk⟩
    by_cases h1 : i.1 < k.1
    · rcases T.visible_on_open_edge_right hk h1 with hemp | hfull | ⟨a, ha, hico⟩
      · exact ⟨∅, Set.finite_empty, hconst_empty hemp⟩
      · exact ⟨∅, Set.finite_empty, hconst_full hfull⟩
      · refine ⟨{a}, Set.finite_singleton a, fun q hq ↦ ?_⟩
        rcases lt_or_gt_of_ne hq.2 with hqa | haq
        · refine ⟨min (q - xk) (a - q), lt_min (sub_pos.mpr hq.1.1) (sub_pos.mpr hqa),
            fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
          have h1' := mem_Ioo_of_mem_ball ht₁
          have h2' := mem_Ioo_of_mem_ball ht₂
          exact iff_of_false
            (fun hv ↦ by
              have hle := ((Set.ext_iff.mp hico t₁).mp ⟨⟨h1'.1, lt_trans h1'.2 ha.2⟩, hv⟩).1
              linarith [h1'.2])
            (fun hv ↦ by
              have hle := ((Set.ext_iff.mp hico t₂).mp ⟨⟨h2'.1, lt_trans h2'.2 ha.2⟩, hv⟩).1
              linarith [h2'.2])
        · refine ⟨min (q - a) (xk1 - q), lt_min (sub_pos.mpr haq) (sub_pos.mpr hq.1.2),
            fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
          have h1' := mem_Ioo_of_mem_ball ht₁
          have h2' := mem_Ioo_of_mem_ball ht₂
          exact iff_of_true
            ((Set.ext_iff.mp hico t₁).mpr ⟨le_of_lt h1'.1, h1'.2⟩).2
            ((Set.ext_iff.mp hico t₂).mpr ⟨le_of_lt h2'.1, h2'.2⟩).2
    · by_cases h2 : k.1 + 1 < i.1
      · rcases T.visible_on_open_edge_left hk h2 with hemp | hfull | ⟨b, hb, hioc⟩
        · exact ⟨∅, Set.finite_empty, hconst_empty hemp⟩
        · exact ⟨∅, Set.finite_empty, hconst_full hfull⟩
        · refine ⟨{b}, Set.finite_singleton b, fun q hq ↦ ?_⟩
          rcases lt_or_gt_of_ne hq.2 with hqb | hbq
          · refine ⟨min (q - xk) (b - q), lt_min (sub_pos.mpr hq.1.1) (sub_pos.mpr hqb),
              fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
            have h1' := mem_Ioo_of_mem_ball ht₁
            have h2' := mem_Ioo_of_mem_ball ht₂
            exact iff_of_true
              ((Set.ext_iff.mp hioc t₁).mpr ⟨h1'.1, le_of_lt h1'.2⟩).2
              ((Set.ext_iff.mp hioc t₂).mpr ⟨h2'.1, le_of_lt h2'.2⟩).2
          · refine ⟨min (q - b) (xk1 - q), lt_min (sub_pos.mpr hbq) (sub_pos.mpr hq.1.2),
              fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
            have h1' := mem_Ioo_of_mem_ball ht₁
            have h2' := mem_Ioo_of_mem_ball ht₂
            exact iff_of_false
              (fun hv ↦ by
                have hle := ((Set.ext_iff.mp hioc t₁).mp ⟨⟨lt_trans hb.1 h1'.1, h1'.2⟩, hv⟩).2
                linarith [h1'.1])
              (fun hv ↦ by
                have hle := ((Set.ext_iff.mp hioc t₂).mp ⟨⟨lt_trans hb.1 h2'.1, h2'.2⟩, hv⟩).2
                linarith [h2'.1])
      · exact ⟨∅, Set.finite_empty, hconst_full (T.visible_on_open_edge_incident hk (by omega))⟩
  choose bk hbk_fin hbk_loc using hedge
  refine ⟨T.vertexXs ∪ ⋃ k : Fin (n - 1), bk k,
    T.vertexXs_finite.union (Set.finite_iUnion hbk_fin), Set.subset_union_left, ?_⟩
  intro q hq
  obtain ⟨k, hlo, hhi⟩ := T.exists_edge_of_mem_domain (T.openDomain_subset_domain hq.1)
  have hnotv : q ∉ T.vertexXs := fun hv ↦ hq.2 (Or.inl hv)
  have hlo' : T.x ⟨k.1, by have := T.hn; omega⟩ < q :=
    lt_of_le_of_ne hlo fun heq ↦ hnotv (T.mem_vertexXs_iff.mpr ⟨⟨k.1, by have := T.hn; omega⟩, heq⟩)
  have hhi' : q < T.x ⟨k.1 + 1, by have := T.hn; omega⟩ :=
    lt_of_le_of_ne hhi fun heq ↦
      hnotv (T.mem_vertexXs_iff.mpr ⟨⟨k.1 + 1, by have := T.hn; omega⟩, heq.symm⟩)
  have hnotbk : q ∉ bk k := fun hb ↦ hq.2 (Or.inr (Set.mem_iUnion.mpr ⟨k, hb⟩))
  exact hbk_loc k q ⟨⟨hlo', hhi'⟩, hnotbk⟩

/-! ### Finiteness of Colored Visibility and Voronoi Map Events -/

/-- `ColVis(T, P)` has finitely many event points. -/
theorem colVisEvents_finite (T : Terrain n) (P : Finset (Fin n)) :
    (T.colVisEvents P).Finite := by
  choose B hB_fin _ hB_loc using fun i : Fin n ↦ T.exists_finite_visibility_breakpoints i
  refine (Set.finite_iUnion hB_fin).subset fun q hq ↦ ?_
  rw [T.mem_colVisEvents_iff, T.isMapEvent_iff] at hq
  by_contra hnot
  have hall : ∀ i ∈ P, ∃ ε > 0,
      ∀ t₁ ∈ Set.Ioo (q - ε) (q + ε), ∀ t₂ ∈ Set.Ioo (q - ε) (q + ε),
        (T.Visible (T.x i) t₁ ↔ T.Visible (T.x i) t₂) := fun i _ ↦
    hB_loc i q ⟨hq.1, fun hi ↦ hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩
  choose ε hε_pos hε_eq using fun i : P ↦ hall i.1 i.2
  have hex : ∃ δ > 0, ∀ i : P, δ ≤ ε i := by
    by_cases hne : P.Nonempty
    · have hne' : (Finset.univ : Finset P).Nonempty :=
        ⟨⟨hne.choose, hne.choose_spec⟩, Finset.mem_univ _⟩
      exact ⟨Finset.univ.inf' hne' ε,
        (Finset.lt_inf'_iff hne').mpr fun i _ ↦ hε_pos i,
        fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, zero_lt_one, fun i ↦ absurd ⟨i.1, i.2⟩ hne⟩
  obtain ⟨δ, hδ, hδ_le⟩ := hex
  obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hne⟩ := hq.2 δ hδ
  apply hne
  ext i
  simp only [mem_visibleFinset]
  constructor
  · rintro ⟨hiP, hv⟩
    refine ⟨hiP, (hε_eq ⟨i, hiP⟩ t₁
      ⟨by linarith [ht₁.1, hδ_le ⟨i, hiP⟩], by linarith [ht₁.2, hδ_le ⟨i, hiP⟩]⟩
      t₂ ⟨by linarith [ht₂.1, hδ_le ⟨i, hiP⟩], by linarith [ht₂.2, hδ_le ⟨i, hiP⟩]⟩).mp hv⟩
  · rintro ⟨hiP, hv⟩
    refine ⟨hiP, (hε_eq ⟨i, hiP⟩ t₁
      ⟨by linarith [ht₁.1, hδ_le ⟨i, hiP⟩], by linarith [ht₁.2, hδ_le ⟨i, hiP⟩]⟩
      t₂ ⟨by linarith [ht₂.1, hδ_le ⟨i, hiP⟩], by linarith [ht₂.2, hδ_le ⟨i, hiP⟩]⟩).mpr hv⟩

/-- Every event of `ColVis(T, P_r)` outside `ColVis(T, P)` lies at the `x`-coordinate of some
viewpoint in `P`. -/
theorem colVisEventsRight_subset (T : Terrain n) (P : Finset (Fin n)) :
    T.colVisEventsRight P ⊆ T.colVisEvents P ∪ (T.x '' (P : Set (Fin n))) := by
  intro q hq
  by_cases hqp : q ∈ T.x '' (P : Set (Fin n))
  · exact Or.inr hqp
  · left
    rw [T.mem_colVisEventsRight_iff, T.isMapEvent_iff] at hq
    rw [T.mem_colVisEvents_iff, T.isMapEvent_iff]
    refine ⟨hq.1, fun ε hε ↦ ?_⟩
    have hex_δ : ∃ δ > 0, δ ≤ ε ∧ ∀ i ∈ P, δ ≤ |T.x i - q| := by
      by_cases hne : P.Nonempty
      · refine ⟨min ε (P.inf' hne fun i ↦ |T.x i - q|), ?_, min_le_left _ _, fun i hi ↦ ?_⟩
        · refine lt_min hε ((Finset.lt_inf'_iff hne).mpr fun i hi ↦ ?_)
          exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hqp ⟨i, hi, heq⟩)
        · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hi)
      · exact ⟨ε, hε, le_rfl, fun i hi ↦ absurd ⟨i, hi⟩ hne⟩
    obtain ⟨δ, hδ, hδε, hδP⟩ := hex_δ
    obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hne⟩ := hq.2 δ hδ
    refine ⟨t₁, ⟨by linarith [ht₁.1], ht₁.2⟩, t₂, ⟨ht₂.1, by linarith [ht₂.2]⟩,
      hd₁, hd₂, fun heq ↦ hne ?_⟩
    ext i
    simp only [mem_visibleFinsetRight, T.visibleRight_iff]
    constructor
    · rintro ⟨hiP, hle1, hv1⟩
      have hdist := hδP i hiP
      have hne_iq : T.x i ≠ q := fun h ↦ hqp ⟨i, hiP, h⟩
      have hlt_iq : T.x i < q := by
        rcases lt_or_gt_of_ne hne_iq with hlt | hgt
        · exact hlt
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hdist; linarith [ht₁.2]
      have hv2 : T.Visible (T.x i) t₂ := by
        have h1 : i ∈ T.visibleFinset P t₁ := mem_visibleFinset.mpr ⟨hiP, hv1⟩
        rw [heq] at h1
        exact (mem_visibleFinset.mp h1).2
      exact ⟨hiP, le_of_lt (lt_trans hlt_iq ht₂.1), hv2⟩
    · rintro ⟨hiP, hle2, hv2⟩
      have hdist := hδP i hiP
      have hne_iq : T.x i ≠ q := fun h ↦ hqp ⟨i, hiP, h⟩
      have hlt_iq : T.x i < q := by
        rcases lt_or_gt_of_ne hne_iq with hlt | hgt
        · exact hlt
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hdist; linarith [ht₂.2]
      have hle1 : T.x i ≤ t₁ := by
        rw [abs_of_neg (sub_neg.mpr hlt_iq)] at hdist; linarith [ht₁.1]
      have hv1 : T.Visible (T.x i) t₁ := by
        have h2 : i ∈ T.visibleFinset P t₂ := mem_visibleFinset.mpr ⟨hiP, hv2⟩
        rw [← heq] at h2
        exact (mem_visibleFinset.mp h2).2
      exact ⟨hiP, hle1, hv1⟩

/-- Every event of `ColVis(T, P_ℓ)` outside `ColVis(T, P)` lies at the `x`-coordinate of some
viewpoint in `P`. -/
theorem colVisEventsLeft_subset (T : Terrain n) (P : Finset (Fin n)) :
    T.colVisEventsLeft P ⊆ T.colVisEvents P ∪ (T.x '' (P : Set (Fin n))) := by
  intro q hq
  by_cases hqp : q ∈ T.x '' (P : Set (Fin n))
  · exact Or.inr hqp
  · left
    rw [T.mem_colVisEventsLeft_iff, T.isMapEvent_iff] at hq
    rw [T.mem_colVisEvents_iff, T.isMapEvent_iff]
    refine ⟨hq.1, fun ε hε ↦ ?_⟩
    have hex_δ : ∃ δ > 0, δ ≤ ε ∧ ∀ i ∈ P, δ ≤ |T.x i - q| := by
      by_cases hne : P.Nonempty
      · refine ⟨min ε (P.inf' hne fun i ↦ |T.x i - q|), ?_, min_le_left _ _, fun i hi ↦ ?_⟩
        · refine lt_min hε ((Finset.lt_inf'_iff hne).mpr fun i hi ↦ ?_)
          exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hqp ⟨i, hi, heq⟩)
        · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hi)
      · exact ⟨ε, hε, le_rfl, fun i hi ↦ absurd ⟨i, hi⟩ hne⟩
    obtain ⟨δ, hδ, hδε, hδP⟩ := hex_δ
    obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hne⟩ := hq.2 δ hδ
    refine ⟨t₁, ⟨by linarith [ht₁.1], ht₁.2⟩, t₂, ⟨ht₂.1, by linarith [ht₂.2]⟩,
      hd₁, hd₂, fun heq ↦ hne ?_⟩
    ext i
    simp only [mem_visibleFinsetLeft, T.visibleLeft_iff]
    constructor
    · rintro ⟨hiP, hle1, hv1⟩
      have hdist := hδP i hiP
      have hne_iq : T.x i ≠ q := fun h ↦ hqp ⟨i, hiP, h⟩
      have hgt_iq : q < T.x i := by
        rcases lt_or_gt_of_ne hne_iq with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hdist; linarith [ht₁.1]
        · exact hgt
      have hle2 : t₂ ≤ T.x i := by
        rw [abs_of_pos (sub_pos.mpr hgt_iq)] at hdist; linarith [ht₂.2]
      have hv2 : T.Visible (T.x i) t₂ := by
        have h1 : i ∈ T.visibleFinset P t₁ := mem_visibleFinset.mpr ⟨hiP, hv1⟩
        rw [heq] at h1
        exact (mem_visibleFinset.mp h1).2
      exact ⟨hiP, hle2, hv2⟩
    · rintro ⟨hiP, hle2, hv2⟩
      have hdist := hδP i hiP
      have hne_iq : T.x i ≠ q := fun h ↦ hqp ⟨i, hiP, h⟩
      have hgt_iq : q < T.x i := by
        rcases lt_or_gt_of_ne hne_iq with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hdist; linarith [ht₂.1]
        · exact hgt
      have hv1 : T.Visible (T.x i) t₁ := by
        have h2 : i ∈ T.visibleFinset P t₂ := mem_visibleFinset.mpr ⟨hiP, hv2⟩
        rw [← heq] at h2
        exact (mem_visibleFinset.mp h2).2
      exact ⟨hiP, le_of_lt (lt_trans ht₁.2 hgt_iq), hv1⟩

/-- `ColVis(T, P_r)` has finitely many event points. -/
theorem colVisEventsRight_finite (T : Terrain n) (P : Finset (Fin n)) :
    (T.colVisEventsRight P).Finite :=
  ((T.colVisEvents_finite P).union (P.finite_toSet.image T.x)).subset (T.colVisEventsRight_subset P)

/-- `ColVis(T, P_ℓ)` has finitely many event points. -/
theorem colVisEventsLeft_finite (T : Terrain n) (P : Finset (Fin n)) :
    (T.colVisEventsLeft P).Finite :=
  ((T.colVisEvents_finite P).union (P.finite_toSet.image T.x)).subset (T.colVisEventsLeft_subset P)

/-- Under `NoEdgeOnBisector`, a perpendicular bisector `b_{i,j}` (`i ≠ j` in `P`) intersects each
terrain edge in at most one point. -/
theorem bisector_inter_edge_subsingleton (T : Terrain n) {P : Finset (Fin n)}
    (hnb : T.NoEdgeOnBisector P) {i j : Fin n} (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j)
    (k : Fin (n - 1)) :
    {t ∈ Set.Icc (T.x ⟨k.1, by have := T.hn; omega⟩) (T.x ⟨k.1 + 1, by have := T.hn; omega⟩) |
      T.point t ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j)}.Subsingleton := by
  intro t₁ ht₁ t₂ ht₂
  by_contra hne
  have hk : k.1 + 1 < n := by have := T.hn; omega
  have hsub : T.edge k.1 hk ⊆
      (AffineSubspace.perpBisector (T.vertices i) (T.vertices j) : Set Point2D) := by
    rw [T.edge_eq_image_point k.1 hk]
    rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, T.point_mem_perpBisector_iff]
    have h1 := (T.point_mem_perpBisector_iff t₁ i j).mp ht₁.2
    have h2 := (T.point_mem_perpBisector_iff t₂ i j).mp ht₂.2
    rw [T.height_eq_edgeLine hk ht₁.1.1 ht₁.1.2, T.edgeLine_apply] at h1
    rw [T.height_eq_edgeLine hk ht₂.1.1 ht₂.1.2, T.edgeLine_apply] at h2
    rw [T.height_eq_edgeLine hk ht.1 ht.2, T.edgeLine_apply]
    set sE := T.edgeSlope k.1 hk
    set yk := T.y ⟨k.1, by omega⟩
    set xk := T.x ⟨k.1, by omega⟩
    have hf1 : 2 * ((T.x j - T.x i) + (T.y j - T.y i) * sE) * (t₁ - xk) +
        (2 * (T.x j - T.x i) * xk + 2 * (T.y j - T.y i) * yk +
          T.x i ^ 2 + T.y i ^ 2 - T.x j ^ 2 - T.y j ^ 2) = 0 := by linarith
    have hf2 : 2 * ((T.x j - T.x i) + (T.y j - T.y i) * sE) * (t₂ - xk) +
        (2 * (T.x j - T.x i) * xk + 2 * (T.y j - T.y i) * yk +
          T.x i ^ 2 + T.y i ^ 2 - T.x j ^ 2 - T.y j ^ 2) = 0 := by linarith
    have hcoeff : 2 * ((T.x j - T.x i) + (T.y j - T.y i) * sE) * (t₁ - t₂) = 0 := by linarith
    have hslope0 : (T.x j - T.x i) + (T.y j - T.y i) * sE = 0 := by
      rcases mul_eq_zero.mp hcoeff with h0 | hd
      · linarith
      · exact absurd (sub_eq_zero.mp hd) hne
    have hconst0 : 2 * (T.x j - T.x i) * xk + 2 * (T.y j - T.y i) * yk +
        T.x i ^ 2 + T.y i ^ 2 - T.x j ^ 2 - T.y j ^ 2 = 0 := by
      rw [hslope0] at hf1; linarith
    have hft : ((t - T.x i) ^ 2 + (yk + sE * (t - xk) - T.y i) ^ 2) -
        ((t - T.x j) ^ 2 + (yk + sE * (t - xk) - T.y j) ^ 2) =
        2 * ((T.x j - T.x i) + (T.y j - T.y i) * sE) * (t - xk) +
        (2 * (T.x j - T.x i) * xk + 2 * (T.y j - T.y i) * yk +
          T.x i ^ 2 + T.y i ^ 2 - T.x j ^ 2 - T.y j ^ 2) := by
      ring
    rw [hslope0, hconst0] at hft
    linarith
  exact hnb.not_subset k hi hj hij hsub

/-- Under `NoEdgeOnBisector`, the set of all terrain points equidistant from two distinct viewpoints
in `P` is finite. -/
theorem allBisectorPts_finite (T : Terrain n) {P : Finset (Fin n)}
    (hnb : T.NoEdgeOnBisector P) :
    {t ∈ T.domain | ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧
      T.point t ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j)}.Finite := by
  have hsub : {t ∈ T.domain | ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧
      T.point t ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j)} ⊆
      ⋃ (i ∈ P) (j ∈ P) (k : Fin (n - 1)),
        if i ≠ j then
          {t ∈ Set.Icc (T.x ⟨k.1, by have := T.hn; omega⟩)
              (T.x ⟨k.1 + 1, by have := T.hn; omega⟩) |
            T.point t ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j)}
        else ∅ := by
    intro t ⟨ht, i, hi, j, hj, hij, hbis⟩
    obtain ⟨k, hlo, hhi⟩ := T.exists_edge_of_mem_domain ht
    simp only [Set.mem_iUnion]
    exact ⟨i, hi, j, hj, k, by simp [hij, hlo, hhi, hbis]⟩
  refine (P.finite_toSet.biUnion fun i hi ↦ P.finite_toSet.biUnion fun j hj ↦
    Set.finite_iUnion fun k ↦ ?_).subset hsub
  split_ifs with hij
  · exact (T.bisector_inter_edge_subsingleton hnb hi hj hij k).finite
  · exact Set.finite_empty

/-- Every event of `VorVis(T, P)` that is not an event of `ColVis(T, P)` lies in
`visibleBisectorPts i j` for some distinct `i, j ∈ P` (type-(iii) events). -/
theorem vorVisEvent_mem_colVis_or_bisector (T : Terrain n) {P : Finset (Fin n)}
    {q : ℝ} (hq : q ∈ T.vorVisEvents P) (hnot : q ∉ T.colVisEvents P) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ q ∈ T.visibleBisectorPts i j := by
  rw [T.mem_vorVisEvents_iff, T.isMapEvent_iff] at hq
  have hq_open := T.mem_openDomain_iff.mp hq.1
  have hcol_const : ∃ δ > 0, ∀ t₁ ∈ Set.Ioo (q - δ) q, ∀ t₂ ∈ Set.Ioo q (q + δ),
      T.visibleFinset P t₁ = T.visibleFinset P t₂ := by
    by_contra hno
    push Not at hno
    apply hnot
    rw [T.mem_colVisEvents_iff, T.isMapEvent_iff]
    refine ⟨hq.1, fun ε hε ↦ ?_⟩
    set d := min ε (min (q - T.xMin) (T.xMax - q))
    have hd : 0 < d := lt_min hε (lt_min (sub_pos.mpr hq_open.1) (sub_pos.mpr hq_open.2))
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hno d hd
    have hle1 : d ≤ ε := min_le_left _ _
    have hle2 : d ≤ q - T.xMin := le_trans (min_le_right _ _) (min_le_left _ _)
    have hle3 : d ≤ T.xMax - q := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨t₁, ⟨by linarith [ht₁.1], ht₁.2⟩, t₂, ⟨ht₂.1, by linarith [ht₂.2]⟩,
      T.mem_domain_iff.mpr ⟨by linarith [ht₁.1], le_of_lt (lt_trans ht₁.2 hq_open.2)⟩,
      T.mem_domain_iff.mpr ⟨le_of_lt (lt_trans hq_open.1 ht₂.1), by linarith [ht₂.2]⟩, hne⟩
  obtain ⟨δ, hδ, hconst⟩ := hcol_const
  have hstep : ∀ k : ℕ, ∃ t₁ ∈ Set.Ioo (q - min δ (1 / ((k : ℝ) + 1))) q,
      ∃ t₂ ∈ Set.Ioo q (q + min δ (1 / ((k : ℝ) + 1))),
        t₁ ∈ T.domain ∧ t₂ ∈ T.domain ∧ T.vorVisOwner P t₁ ≠ T.vorVisOwner P t₂ := fun k ↦
    hq.2 (min δ (1 / ((k : ℝ) + 1))) (lt_min hδ (by positivity))
  choose t₁ ht₁ t₂ ht₂ hd₁ hd₂ hne using hstep
  have hV_const : ∀ k : ℕ, T.visibleFinset P (t₁ k) = T.visibleFinset P (t₁ 0) ∧
      T.visibleFinset P (t₂ k) = T.visibleFinset P (t₁ 0) := by
    intro k
    have hle_k : min δ (1 / ((k : ℝ) + 1)) ≤ δ := min_le_left _ _
    have hle_0 : min δ (1 / ((0 : ℝ) + 1)) ≤ δ := min_le_left _ _
    have ht1k : t₁ k ∈ Set.Ioo (q - δ) q := ⟨by linarith [(ht₁ k).1], (ht₁ k).2⟩
    have ht2k : t₂ k ∈ Set.Ioo q (q + δ) := ⟨(ht₂ k).1, by linarith [(ht₂ k).2]⟩
    have ht10 : t₁ 0 ∈ Set.Ioo (q - δ) q := ⟨by linarith [(ht₁ 0).1], (ht₁ 0).2⟩
    have ht20 : t₂ 0 ∈ Set.Ioo q (q + δ) := ⟨(ht₂ 0).1, by linarith [(ht₂ 0).2]⟩
    have e1 := hconst (t₁ k) ht1k (t₂ 0) ht20
    have e2 := hconst (t₁ 0) ht10 (t₂ 0) ht20
    have e3 := hconst (t₁ 0) ht10 (t₂ k) ht2k
    exact ⟨e1.trans e2.symm, e3.symm⟩
  set V := T.visibleFinset P (t₁ 0)
  have hV_nonempty : V.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnone : ∀ t, T.visibleFinset P t = ∅ → T.vorVisOwner P t = none := by
      intro t hvt
      by_contra hsome
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hsome
      have hmem := (T.mem_voronoiViewshed_iff).mp ((T.vorVisOwner_eq_some_iff).mp hi)
      have : i ∈ T.visibleFinset P t := mem_visibleFinset.mpr ⟨hmem.1, hmem.2.1⟩
      rw [hvt] at this
      exact Finset.notMem_empty i this
    have h1 := hnone (t₁ 0) (by rw [(hV_const 0).1, hemp])
    have h2 := hnone (t₂ 0) (by rw [(hV_const 0).2, hemp])
    exact hne 0 (h1.trans h2.symm)
  have ht1_tendsto : Filter.Tendsto t₁ Filter.atTop (nhds q) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (ht₁ k).2)]
    have h1 : q - t₁ k < min δ (1 / ((k : ℝ) + 1)) := by linarith [(ht₁ k).1]
    have h2 : min δ (1 / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h3 : 1 / ((k : ℝ) + 1) < r := by
      rw [div_lt_iff₀ hk_pos]
      have hN' : 1 / r < (k : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
      have := (div_lt_iff₀ hr).mp hN'
      linarith
    linarith
  have ht2_tendsto : Filter.Tendsto t₂ Filter.atTop (nhds q) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (ht₂ k).1)]
    have h1 : t₂ k - q < min δ (1 / ((k : ℝ) + 1)) := by linarith [(ht₂ k).2]
    have h2 : min δ (1 / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h3 : 1 / ((k : ℝ) + 1) < r := by
      rw [div_lt_iff₀ hk_pos]
      have hN' : 1 / r < (k : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
      have := (div_lt_iff₀ hr).mp hN'
      linarith
    linarith
  have hq_vis : ∀ i ∈ V, T.Visible (T.x i) q := by
    intro i hi
    rw [← T.mem_viewshed_iff]
    apply (T.isClosed_viewshed i).mem_of_tendsto ht1_tendsto
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hk : i ∈ T.visibleFinset P (t₁ k) := by rw [(hV_const k).1]; exact hi
    exact T.mem_viewshed_iff.mpr (mem_visibleFinset.mp hk).2
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    V.exists_min_image (fun i ↦ dist (T.vertices i) (T.point q)) hV_nonempty
  by_cases hex2 : ∃ j ∈ V, j ≠ i₀ ∧
      dist (T.vertices j) (T.point q) = dist (T.vertices i₀) (T.point q)
  · obtain ⟨j, hjV, hji, hdist_eq⟩ := hex2
    have hiP : i₀ ∈ P := (mem_visibleFinset.mp hi₀_mem).1
    have hjP : j ∈ P := (mem_visibleFinset.mp hjV).1
    refine ⟨i₀, hiP, j, hjP, Ne.symm hji, T.mem_visibleBisectorPts_iff.mpr
      ⟨T.openDomain_subset_domain hq.1, ?_, hq_vis i₀ hi₀_mem, hq_vis j hjV⟩⟩
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    rw [dist_comm (T.point q), dist_comm (T.point q), hdist_eq]
  · exfalso
    push Not at hex2
    have hstrict : ∀ j ∈ V, j ≠ i₀ →
        dist (T.vertices i₀) (T.point q) < dist (T.vertices j) (T.point q) := fun j hj hne ↦
      lt_of_le_of_ne (hi₀_min j hj) (Ne.symm (hex2 j hj hne))
    have hev_left : ∀ j ∈ V, j ≠ i₀ → ∀ᶠ k in Filter.atTop,
        dist (T.vertices i₀) (T.point (t₁ k)) < dist (T.vertices j) (T.point (t₁ k)) := by
      intro j hj hne
      have hc1 : Filter.Tendsto (fun k ↦ dist (T.vertices i₀) (T.point (t₁ k))) Filter.atTop
          (nhds (dist (T.vertices i₀) (T.point q))) :=
        (continuous_const.dist T.point_continuous).continuousAt.tendsto.comp ht1_tendsto
      have hc2 : Filter.Tendsto (fun k ↦ dist (T.vertices j) (T.point (t₁ k))) Filter.atTop
          (nhds (dist (T.vertices j) (T.point q))) :=
        (continuous_const.dist T.point_continuous).continuousAt.tendsto.comp ht1_tendsto
      exact hc1.eventually_lt hc2 (hstrict j hj hne)
    have hev_right : ∀ j ∈ V, j ≠ i₀ → ∀ᶠ k in Filter.atTop,
        dist (T.vertices i₀) (T.point (t₂ k)) < dist (T.vertices j) (T.point (t₂ k)) := by
      intro j hj hne
      have hc1 : Filter.Tendsto (fun k ↦ dist (T.vertices i₀) (T.point (t₂ k))) Filter.atTop
          (nhds (dist (T.vertices i₀) (T.point q))) :=
        (continuous_const.dist T.point_continuous).continuousAt.tendsto.comp ht2_tendsto
      have hc2 : Filter.Tendsto (fun k ↦ dist (T.vertices j) (T.point (t₂ k))) Filter.atTop
          (nhds (dist (T.vertices j) (T.point q))) :=
        (continuous_const.dist T.point_continuous).continuousAt.tendsto.comp ht2_tendsto
      exact hc1.eventually_lt hc2 (hstrict j hj hne)
    have hall_left : ∀ᶠ k in Filter.atTop, ∀ j ∈ V, j ≠ i₀ →
        dist (T.vertices i₀) (T.point (t₁ k)) < dist (T.vertices j) (T.point (t₁ k)) :=
      (Filter.eventually_all_finset V).mpr fun j hj ↦ by
        by_cases hji : j = i₀
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hji h
        · exact (hev_left j hj hji).mono fun k hk _ ↦ hk
    have hall_right : ∀ᶠ k in Filter.atTop, ∀ j ∈ V, j ≠ i₀ →
        dist (T.vertices i₀) (T.point (t₂ k)) < dist (T.vertices j) (T.point (t₂ k)) :=
      (Filter.eventually_all_finset V).mpr fun j hj ↦ by
        by_cases hji : j = i₀
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hji h
        · exact (hev_right j hj hji).mono fun k hk _ ↦ hk
    obtain ⟨k, hkL, hkR⟩ := (hall_left.and hall_right).exists
    have ho1 : T.vorVisOwner P (t₁ k) = some i₀ := by
      rw [vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
      have hi_tk : i₀ ∈ T.visibleFinset P (t₁ k) := by rw [(hV_const k).1]; exact hi₀_mem
      refine ⟨(mem_visibleFinset.mp hi_tk).1, (mem_visibleFinset.mp hi_tk).2,
        fun j hjP hji hjv ↦ hkL j ?_ hji⟩
      rw [← (hV_const k).1]
      exact mem_visibleFinset.mpr ⟨hjP, hjv⟩
    have ho2 : T.vorVisOwner P (t₂ k) = some i₀ := by
      rw [vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
      have hi_tk : i₀ ∈ T.visibleFinset P (t₂ k) := by rw [(hV_const k).2]; exact hi₀_mem
      refine ⟨(mem_visibleFinset.mp hi_tk).1, (mem_visibleFinset.mp hi_tk).2,
        fun j hjP hji hjv ↦ hkR j ?_ hji⟩
      rw [← (hV_const k).2]
      exact mem_visibleFinset.mpr ⟨hjP, hjv⟩
    exact hne k (ho1.trans ho2.symm)

/-- `VorVis(T, P)` has finitely many event points. -/
theorem vorVisEvents_finite (T : Terrain n) (P : Finset (Fin n)) :
    (T.vorVisEvents P).Finite := by
  have hsub : T.vorVisEvents P ⊆
      T.colVisEvents P ∪ ⋃ (i ∈ P) (j ∈ P), if i ≠ j then T.visibleBisectorPts i j else ∅ := by
    intro q hq
    by_cases hc : q ∈ T.colVisEvents P
    · exact Or.inl hc
    · right
      obtain ⟨i, hi, j, hj, hij, hbis⟩ := T.vorVisEvent_mem_colVis_or_bisector hq hc
      simp only [Set.mem_iUnion]
      exact ⟨i, hi, j, hj, by simp [hij, hbis]⟩
  refine ((T.colVisEvents_finite P).union (P.finite_toSet.biUnion fun i _ ↦
    P.finite_toSet.biUnion fun j _ ↦ ?_)).subset hsub
  split_ifs with hij
  · exact (T.visibleBisectorPts_finite_and_ncard_le_two hij).1
  · exact Set.finite_empty

end Terrain

end Papers.arxiv_2301_05049
