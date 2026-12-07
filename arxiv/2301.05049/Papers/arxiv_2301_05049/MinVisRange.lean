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

public import Papers.arxiv_2301_05049.VorVisAlgo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Visibility Range `r*` (Lemma 3 and Theorem 5)

This module formalizes Section 5 of `arXiv:2301.05049`:

* **Lemma 3 (`lem:minr`, `main.tex:714-717`)**: Under `GeneralPosition`, the minimum visibility
  range `r*` preserving `Vis(T, P^∞)` satisfies
  `r* = max_{i ∈ P} sup_{x ∈ VorVis(p_i, P^∞)} dist(p_i, x)`.
* **Theorem 5 (`main.tex:733-735`)**: Computing `r*` can be solved in `O(n + (m^2 + k_c) log n)`
  time and `O(n + m^2 + k_c)` space by first computing `VorVis(T, P^∞)` and then scanning its
  contiguous segments alongside the sorted terrain vertices in `O(n + |VorVis|)` time.

## Main definitions

* `Terrain.scanMinVisRange`: two-pointer `O(n + |segs|)` scan over sorted Voronoi visibility
  segments and sorted terrain vertices evaluating distances at segment endpoints and interior
  terrain vertices (where piecewise-linear terrain bends can maximize Euclidean distance).
* `Terrain.computeMinVisRange`: complete `O(n + (m^2 + k_c) log n)` algorithm for `r*`.

## Main results

* `Terrain.visibleRegion_eq_iUnion_closure_voronoiViewshed`: under `GeneralPosition`,
  `Vis(T, P) = ⋃ i ∈ P, closure (VorVis(p_i, P))`.
* `Terrain.lemma_minVisRange`: **Lemma 3** (`lem:minr`, `main.tex:714-717`).
* `Terrain.theorem_minVisRange_algorithm`: **Theorem 5** (`main.tex:733-735`).
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean

namespace Terrain

variable {n : ℕ}

/-! ### Viewshed Non-Isolation and Closure Characterization -/

/-- Under `NoThreeCollinear`, if viewpoint `i` sees vertex `k` strictly to its right (`i < k`),
then `i` sees an entire non-empty left-sided interval `(x_k - δ, x_k]`. -/
private theorem exists_left_nhd_visible_of_vertex_right (T : Terrain n)
    (hntc : T.NoThreeCollinear) {i k : Fin n} (hik : i < k)
    (hvis : T.Visible (T.x i) (T.x k)) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (T.x k - δ) (T.x k), T.Visible (T.x i) t := by
  have hk0 : 0 < k.1 := by omega
  have hm : (k.1 - 1) + 1 < n := by omega
  have hkm : (⟨(k.1 - 1) + 1, hm⟩ : Fin n) = k := by ext; simp; omega
  have hx_lt : T.x ⟨k.1 - 1, by omega⟩ < T.x k :=
    T.x_strictMono (show (⟨k.1 - 1, by omega⟩ : Fin n) < k by change k.1 - 1 < k.1; omega)
  by_cases hik1 : i.1 < k.1 - 1
  · -- Edge `(x_{k-1}, x_k)` lies strictly to the right of `i`; check `visible_on_open_edge_right`
    have hcase := T.visible_on_open_edge_right hm hik1
    dsimp only at hcase
    rw [hkm] at hcase
    rcases hcase with hemp | hfull | ⟨a, ha, hico⟩
    · -- Impossible: `v_k` is visible from `i` and `NoThreeCollinear` forces strict slope gap!
      exfalso
      -- Every vertex `j` with `i < j ≤ k - 1` has `slope(i, j) < slope(i, k)` strictly!
      have hstrict : ∀ j : Fin n, i < j → j.1 ≤ k.1 - 1 →
          (T.y j - T.y i) / (T.x j - T.x i) < (T.y k - T.y i) / (T.x k - T.x i) := by
        intro j hij hjk
        have hdxj : 0 < T.x j - T.x i := sub_pos.mpr (T.x_strictMono hij)
        have hdxk : 0 < T.x k - T.x i := sub_pos.mpr (T.x_strictMono hik)
        have hle := (T.visible_right_iff_vertices (T.x_mem_domain k) (T.x_strictMono hik)).mp hvis
          j hij (T.x_strictMono (show j < k by change j.1 < k.1; omega))
        rw [T.height_vertex] at hle
        have hne : (T.y j - T.y i) * (T.x k - T.x i) ≠ (T.y k - T.y i) * (T.x j - T.x i) :=
          T.noThreeCollinear_cross_ne_zero hntc (ne_of_lt hij)
            (ne_of_lt (show j < k by change j.1 < k.1; omega)) (ne_of_lt hik)
        have hlt_mul : (T.y j - T.y i) * (T.x k - T.x i) < (T.y k - T.y i) * (T.x j - T.x i) :=
          lt_of_le_of_ne hle hne
        exact (div_lt_div_iff₀ hdxj hdxk).mpr hlt_mul
      -- Hence `edgeSlope (k - 1) > slope(i, k)`!
      have hslope_k1 := hstrict ⟨k.1 - 1, by omega⟩ hik1 le_rfl
      have hdx_k1 : 0 < T.x ⟨k.1 - 1, by omega⟩ - T.x i := sub_pos.mpr (T.x_strictMono hik1)
      have hdx_k : 0 < T.x k - T.x i := sub_pos.mpr (T.x_strictMono hik)
      have hedge_gt : (T.y k - T.y i) / (T.x k - T.x i) < T.edgeSlope (k.1 - 1) hm := by
        have hmul : (T.y ⟨k.1 - 1, by omega⟩ - T.y i) * (T.x k - T.x i) <
            (T.y k - T.y i) * (T.x ⟨k.1 - 1, by omega⟩ - T.x i) :=
          (div_lt_div_iff₀ hdx_k1 hdx_k).mp hslope_k1
        rw [T.edgeSlope_eq, hkm]
        have hdx_e : 0 < T.x k - T.x ⟨k.1 - 1, by omega⟩ := sub_pos.mpr hx_lt
        rw [div_lt_div_iff₀ hdx_k hdx_e]
        nlinarith
      -- Choose `M = max_{i < j ≤ k-1} slope(i, j) < slope(i, k)`, then near `x_k` points are
      -- visible!
      let J := Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.1 ≤ k.1 - 1
      have hJne : J.Nonempty :=
        ⟨⟨k.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik1, le_rfl⟩⟩
      set M := J.sup' hJne (fun j ↦ (T.y j - T.y i) / (T.x j - T.x i))
      have hM_lt : M < (T.y k - T.y i) / (T.x k - T.x i) :=
        (Finset.sup'_lt_iff hJne).mpr fun j hj ↦ by
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
          exact hstrict j h1 h2
      have hgap_pos : 0 < (T.y k - T.y i) - M * (T.x k - T.x i) := by
        have := (lt_div_iff₀ hdx_k).mp hM_lt; linarith
      have hsE_gt_M : 0 < T.edgeSlope (k.1 - 1) hm - M := by linarith
      set δ := min ((T.x k - T.x ⟨k.1 - 1, by omega⟩) / 2)
        (((T.y k - T.y i) - M * (T.x k - T.x i)) / (2 * (T.edgeSlope (k.1 - 1) hm - M)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hgap_pos (by linarith))
      have hδ_left : δ ≤ (T.x k - T.x ⟨k.1 - 1, by omega⟩) / 2 := min_le_left ..
      set t := T.x k - δ
      have ht_oo : t ∈ Set.Ioo (T.x ⟨k.1 - 1, by omega⟩) (T.x k) :=
        ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
        ⟨le_trans (T.xMin_le_x _) (le_of_lt ht_oo.1), le_trans (le_of_lt ht_oo.2) (T.x_le_xMax _)⟩
      have hvis_t : T.Visible (T.x i) t := by
        rw [T.visible_right_iff_vertices ht_dom (lt_trans (T.x_strictMono hik1) ht_oo.1)]
        intro j hij hjt
        have hjk : j.1 ≤ k.1 - 1 := by
          by_contra hgt
          have : T.x k ≤ T.x j :=
            T.x_strictMono.monotone (show k ≤ j by change k.1 ≤ j.1; omega)
          linarith [ht_oo.2]
        have hjM : (T.y j - T.y i) / (T.x j - T.x i) ≤ M :=
          Finset.le_sup' (fun j ↦ (T.y j - T.y i) / (T.x j - T.x i))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk⟩)
        have hdxj : 0 < T.x j - T.x i := sub_pos.mpr (T.x_strictMono hij)
        have hyt : T.height t = T.y k - T.edgeSlope (k.1 - 1) hm * δ := by
          rw [T.height_eq_edgeLine hm (le_of_lt ht_oo.1) (by rw [hkm]; exact le_of_lt ht_oo.2),
            T.edgeLine_apply, T.edgeSlope_eq, hkm]
          have hne : T.x k - T.x ⟨k.1 - 1, by omega⟩ ≠ 0 := ne_of_gt (sub_pos.mpr hx_lt)
          dsimp only [t]; field_simp; ring
        have hdxt : 0 < t - T.x i := sub_pos.mpr (lt_trans (T.x_strictMono hik1) ht_oo.1)
        have hδ_le : δ ≤ ((T.y k - T.y i) - M * (T.x k - T.x i)) /
            (2 * (T.edgeSlope (k.1 - 1) hm - M)) := min_le_right ..
        have hmul_δ : δ * (2 * (T.edgeSlope (k.1 - 1) hm - M)) ≤
            (T.y k - T.y i) - M * (T.x k - T.x i) := (le_div_iff₀ (by linarith)).mp hδ_le
        have hM_le_t : M * (t - T.x i) ≤ T.height t - T.y i := by
          rw [hyt]; dsimp only [t]; nlinarith
        have hj_le_M : T.y j - T.y i ≤ M * (T.x j - T.x i) := (div_le_iff₀ hdxj).mp hjM
        nlinarith
      have : t ∈ (∅ : Set ℝ) := hemp ▸ ⟨ht_oo, hvis_t⟩
      exact this
    · refine ⟨T.x k - T.x ⟨k.1 - 1, by omega⟩, sub_pos.mpr hx_lt, fun t ht ↦ ?_⟩
      have ht' : t ∈ Set.Ioo (T.x ⟨k.1 - 1, by omega⟩) (T.x k) := ⟨by linarith [ht.1], ht.2⟩
      rw [← hfull] at ht'; exact ht'.2
    · refine ⟨T.x k - a, sub_pos.mpr ha.2, fun t ht ↦ ?_⟩
      have ht' : t ∈ Set.Ico a (T.x k) := ⟨by linarith [ht.1], ht.2⟩
      rw [← hico] at ht'; exact ht'.2
  · -- `i = k - 1`: `i` sees the entire incident edge `[x_i, x_k]`!
    have hi_eq : i = ⟨k.1 - 1, by omega⟩ := by ext; change i.1 = k.1 - 1; omega
    refine ⟨T.x k - T.x ⟨k.1 - 1, by omega⟩, sub_pos.mpr hx_lt, fun t ht ↦ ?_⟩
    rw [congrArg T.x hi_eq]
    exact T.visible_self_edge_right hm (by linarith [ht.1]) (by rw [hkm]; exact le_of_lt ht.2)

/-- Under `NoThreeCollinear`, every visible point `x ∈ T.viewshed i` is adjacent to a non-empty
open interval contained inside `T.viewshed i` (no isolated visible points). -/
theorem exists_open_interval_in_viewshed (T : Terrain n) (hntc : T.NoThreeCollinear)
    {i : Fin n} {x : ℝ} (hvis : T.Visible (T.x i) x) :
    ∀ ε > 0, ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ T.viewshed i ∧
      Set.Ioo a b ⊆ Set.Ioo (x - ε) (x + ε) := by
  intro ε hε
  have hx_dom : x ∈ T.domain := hvis.right_mem_domain
  by_cases hv : ∃ k : Fin n, T.x k = x
  · obtain ⟨k, rfl⟩ := hv
    rcases lt_trichotomy i k with hik | rfl | hki
    · obtain ⟨δ, hδ, hall⟩ := T.exists_left_nhd_visible_of_vertex_right hntc hik hvis
      set d := min δ ε
      have hd : 0 < d := lt_min hδ hε
      refine ⟨T.x k - d, T.x k, by linarith, fun t ht ↦ ?_, fun t ht ↦
        ⟨by linarith [ht.1, min_le_right δ ε], by linarith [ht.2]⟩⟩
      exact T.mem_viewshed_iff.mpr (hall t ⟨by linarith [ht.1, min_le_left δ ε], ht.2⟩)
    · -- `x = T.x i`: `n ≥ 2` so `i` has an adjacent edge on the right or on the left!
      by_cases hi1 : i.1 + 1 < n
      · have hx_lt : T.x i < T.x ⟨i.1 + 1, hi1⟩ :=
          T.x_strictMono (show i < ⟨i.1 + 1, hi1⟩ by change i.1 < i.1 + 1; omega)
        set d := min (T.x ⟨i.1 + 1, hi1⟩ - T.x i) ε
        have hd : 0 < d := lt_min (sub_pos.mpr hx_lt) hε
        refine ⟨T.x i, T.x i + d, by linarith, fun t ht ↦ ?_, fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2, min_le_right (T.x ⟨i.1 + 1, hi1⟩ - T.x i) ε]⟩⟩
        exact T.mem_viewshed_iff.mpr (T.visible_self_edge_right hi1 (le_of_lt ht.1)
          (by linarith [ht.2, min_le_left (T.x ⟨i.1 + 1, hi1⟩ - T.x i) ε]))
      · have hi0 : 0 < i.1 := by have := T.hn; omega
        have hm : (i.1 - 1) + 1 < n := by omega
        have him : (⟨(i.1 - 1) + 1, hm⟩ : Fin n) = i := by ext; simp; omega
        have hx_lt : T.x ⟨i.1 - 1, by omega⟩ < T.x i :=
          T.x_strictMono (show (⟨i.1 - 1, by omega⟩ : Fin n) < i by change i.1 - 1 < i.1; omega)
        set d := min (T.x i - T.x ⟨i.1 - 1, by omega⟩) ε
        have hd : 0 < d := lt_min (sub_pos.mpr hx_lt) hε
        refine ⟨T.x i - d, T.x i, by linarith, fun t ht ↦ ?_, fun t ht ↦
          ⟨by linarith [ht.1, min_le_right (T.x i - T.x ⟨i.1 - 1, by omega⟩) ε],
           by linarith [ht.2]⟩⟩
        rw [T.mem_viewshed_iff, ← him]
        exact T.visible_of_same_edge hm ⟨by rw [him]; exact le_of_lt hx_lt, le_rfl⟩
          ⟨by linarith [ht.1, min_le_left (T.x i - T.x ⟨i.1 - 1, by omega⟩) ε],
           by rw [him]; exact le_of_lt ht.2⟩
    · -- `k < i`: use reflection duality (`Terrain.reflect`)!
      have hntc_r : T.reflect.NoThreeCollinear := T.reflect_noThreeCollinear hntc
      have hik_r : i.rev < k.rev := Fin.rev_lt_rev.mpr hki
      have hvis_r : T.reflect.Visible (T.reflect.x i.rev) (T.reflect.x k.rev) := by
        rw [T.reflect_x, T.reflect_x, T.reflect_visible_iff]
        simpa using hvis
      obtain ⟨δ, hδ, hall⟩ := T.reflect.exists_left_nhd_visible_of_vertex_right hntc_r hik_r hvis_r
      set d := min δ ε
      have hd : 0 < d := lt_min hδ hε
      refine ⟨T.x k, T.x k + d, by linarith, fun t ht ↦ ?_, fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2, min_le_right δ ε]⟩⟩
      rw [T.mem_viewshed_iff]
      have ht_r : -t ∈ Set.Ioo (T.reflect.x k.rev - δ) (T.reflect.x k.rev) := by
        rw [T.reflect_x, Fin.rev_rev]
        exact ⟨by linarith [ht.2, min_le_left δ ε], by linarith [ht.1]⟩
      have hvr := hall (-t) ht_r
      rw [T.reflect_x, T.reflect_visible_iff] at hvr
      simpa using hvr
  · -- `x` is in the open interior of some edge `(x_k, x_{k+1})`
    obtain ⟨k, hlo, hhi⟩ := T.exists_edge_of_mem_domain hx_dom
    have hk : k.1 + 1 < n := by have := T.hn; omega
    set xk := T.x ⟨k.1, by omega⟩
    set xk1 := T.x ⟨k.1 + 1, hk⟩
    have hx_oo : x ∈ Set.Ioo xk xk1 :=
      ⟨lt_of_le_of_ne hlo fun h ↦ hv ⟨⟨k.1, by omega⟩, h⟩,
       lt_of_le_of_ne hhi fun h ↦ hv ⟨⟨k.1 + 1, hk⟩, h.symm⟩⟩
    by_cases h1 : i.1 < k.1
    · rcases T.visible_on_open_edge_right hk h1 with hemp | hfull | ⟨a, ha, hico⟩
      · exfalso; have : x ∈ (∅ : Set ℝ) := hemp ▸ ⟨hx_oo, hvis⟩; exact this
      · set d := min (xk1 - x) ε
        have hd : 0 < d := lt_min (sub_pos.mpr hx_oo.2) hε
        refine ⟨x, x + d, by linarith, fun t ht ↦ ?_, fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2, min_le_right (xk1 - x) ε]⟩⟩
        have ht' : t ∈ Set.Ioo xk xk1 :=
          ⟨lt_trans hx_oo.1 ht.1, by linarith [ht.2, min_le_left (xk1 - x) ε]⟩
        rw [← hfull] at ht'; exact T.mem_viewshed_iff.mpr ht'.2
      · have hax : a ≤ x := (show x ∈ Set.Ico a xk1 from hico ▸ ⟨hx_oo, hvis⟩).1
        set d := min (xk1 - x) ε
        have hd : 0 < d := lt_min (sub_pos.mpr hx_oo.2) hε
        refine ⟨x, x + d, by linarith, fun t ht ↦ ?_, fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2, min_le_right (xk1 - x) ε]⟩⟩
        have ht' : t ∈ Set.Ico a xk1 :=
          ⟨le_trans hax (le_of_lt ht.1), by linarith [ht.2, min_le_left (xk1 - x) ε]⟩
        rw [← hico] at ht'; exact T.mem_viewshed_iff.mpr ht'.2
    · by_cases h2 : k.1 + 1 < i.1
      · rcases T.visible_on_open_edge_left hk h2 with hemp | hfull | ⟨b, hb, hioc⟩
        · exfalso; have : x ∈ (∅ : Set ℝ) := hemp ▸ ⟨hx_oo, hvis⟩; exact this
        · set d := min (x - xk) ε
          have hd : 0 < d := lt_min (sub_pos.mpr hx_oo.1) hε
          refine ⟨x - d, x, by linarith, fun t ht ↦ ?_, fun t ht ↦
            ⟨by linarith [ht.1, min_le_right (x - xk) ε], by linarith [ht.2]⟩⟩
          have ht' : t ∈ Set.Ioo xk xk1 :=
            ⟨by linarith [ht.1, min_le_left (x - xk) ε], lt_trans ht.2 hx_oo.2⟩
          rw [← hfull] at ht'; exact T.mem_viewshed_iff.mpr ht'.2
        · have hxb : x ≤ b := (show x ∈ Set.Ioc xk b from hioc ▸ ⟨hx_oo, hvis⟩).2
          set d := min (x - xk) ε
          have hd : 0 < d := lt_min (sub_pos.mpr hx_oo.1) hε
          refine ⟨x - d, x, by linarith, fun t ht ↦ ?_, fun t ht ↦
            ⟨by linarith [ht.1, min_le_right (x - xk) ε], by linarith [ht.2]⟩⟩
          have ht' : t ∈ Set.Ioc xk b :=
            ⟨by linarith [ht.1, min_le_left (x - xk) ε], le_trans (le_of_lt ht.2) hxb⟩
          rw [← hioc] at ht'; exact T.mem_viewshed_iff.mpr ht'.2
      · have hfull := T.visible_on_open_edge_incident (i := i) hk (by omega)
        set d := min (xk1 - x) ε
        have hd : 0 < d := lt_min (sub_pos.mpr hx_oo.2) hε
        refine ⟨x, x + d, by linarith, fun t ht ↦ ?_, fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2, min_le_right (xk1 - x) ε]⟩⟩
        have ht' : t ∈ Set.Ioo xk xk1 :=
          ⟨lt_trans hx_oo.1 ht.1, by linarith [ht.2, min_le_left (xk1 - x) ε]⟩
        rw [← hfull] at ht'; exact T.mem_viewshed_iff.mpr ht'.2

/-- Under `GeneralPosition`, `Vis(T, P)` equals the union of the closures of all Voronoi viewsheds
(`main.tex:727`). -/
theorem visibleRegion_eq_iUnion_closure_voronoiViewshed (T : Terrain n) {P : Finset (Fin n)}
    (hgp : T.GeneralPosition P) :
    T.visibleRegion P = ⋃ i ∈ P, closure (T.voronoiViewshed P i) := by
  ext x
  constructor
  · intro hx
    rw [T.mem_visibleRegion_iff] at hx
    obtain ⟨_, i₀, hi₀P, hvi₀⟩ := hx
    -- Show `x ∈ closure (⋃ i ∈ P, T.voronoiViewshed P i)`
    have hcl : x ∈ closure (⋃ i ∈ P, T.voronoiViewshed P i) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, b, hab, hsub_v, hsub_eps⟩ :=
        T.exists_open_interval_in_viewshed hgp.noThreeCollinear hvi₀ ε hε
      -- The union of all pairwise bisector sets is finite under `NoEdgeOnBisector`!
      set B : Set ℝ := {t ∈ T.domain | ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧
        T.point t ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j)}
      have hB_fin : B.Finite := T.allBisectorPts_finite hgp.noEdgeOnBisector
      have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
      obtain ⟨y, hy_oo, hy_notB⟩ := (hinf.sdiff hB_fin).nonempty
      have hy_vis_i₀ : T.Visible (T.x i₀) y := T.mem_viewshed_iff.mp (hsub_v hy_oo)
      have hV_ne : (T.visibleFinset P y).Nonempty :=
        ⟨i₀, T.mem_visibleFinset.mpr ⟨hi₀P, hy_vis_i₀⟩⟩
      obtain ⟨j, hjV, hj_min⟩ :=
        Finset.exists_min_image (T.visibleFinset P y)
          (fun v ↦ dist (T.vertices v) (T.point y)) hV_ne
      obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hjV
      have hy_vor : y ∈ T.voronoiViewshed P j := by
        rw [T.mem_voronoiViewshed_iff]
        refine ⟨hjP, hvj, fun w hwP hwj hvw ↦ ?_⟩
        have hle := hj_min w (T.mem_visibleFinset.mpr ⟨hwP, hvw⟩)
        refine lt_of_le_of_ne hle fun heq ↦ hy_notB ?_
        refine ⟨hvj.right_mem_domain, j, hjP, w, hwP, Ne.symm hwj, ?_⟩
        rw [T.point_mem_perpBisector_iff]
        have hsq : dist (T.vertices j) (T.point y) ^ 2 = dist (T.vertices w) (T.point y) ^ 2 :=
          congrArg (· ^ 2) heq
        rw [dist_sq_eq_coords, dist_sq_eq_coords] at hsq
        simp only [T.vertex_zero_eq_x, T.vertex_one_eq_y, T.point_zero, T.point_one] at hsq
        linarith
      refine ⟨y, Set.mem_biUnion hjP hy_vor, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have hye := hsub_eps hy_oo
      exact ⟨by linarith [hye.2], by linarith [hye.1]⟩
    -- Finite union commutes with closure!
    have hcl_eq : ∀ S : Finset (Fin n),
        closure (⋃ i ∈ S, T.voronoiViewshed P i) = ⋃ i ∈ S, closure (T.voronoiViewshed P i) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert a s _ ih =>
        have hL : (⋃ i ∈ insert a s, T.voronoiViewshed P i) =
            T.voronoiViewshed P a ∪ ⋃ i ∈ s, T.voronoiViewshed P i := by ext t; simp
        have hR : (⋃ i ∈ insert a s, closure (T.voronoiViewshed P i)) =
            closure (T.voronoiViewshed P a) ∪ ⋃ i ∈ s, closure (T.voronoiViewshed P i) := by
          ext t; simp
        rw [hL, hR, closure_union, ih]
    exact (hcl_eq P) ▸ hcl
  · intro hx
    obtain ⟨i, hiP, hcl⟩ := Set.mem_iUnion₂.mp hx
    have hsub : T.voronoiViewshed P i ⊆ T.viewshed i := fun t ht ↦
      T.mem_viewshed_iff.mpr (T.mem_voronoiViewshed_iff.mp ht).2.1
    have hvi : T.Visible (T.x i) x :=
      T.mem_viewshed_iff.mp (((T.isClosed_viewshed i).closure_eq ▸ closure_mono hsub) hcl)
    exact T.mem_visibleRegion_iff.mpr ⟨hvi.right_mem_domain, i, hiP, hvi⟩

/-- Auxiliary boundedness: distances from vertex `i` to points of `T.domain` are bounded above. -/
private theorem bddAbove_dist_image_domain (T : Terrain n) (i : Fin n) (S : Set ℝ)
    (hS : S ⊆ T.domain) :
    BddAbove ((fun x ↦ dist (T.vertices i) (T.point x)) '' S) := by
  have hcomp : IsCompact ((fun x ↦ dist (T.vertices i) (T.point x)) '' T.domain) := by
    rw [T.domain_eq_Icc]
    exact isCompact_Icc.image (continuous_const.dist T.point_continuous)
  exact hcomp.bddAbove.mono (Set.image_mono hS)

/-- Non-negativity of `sSup ((fun x ↦ dist (T.vertices i) (T.point x)) '' S)`. -/
private theorem sSup_dist_nonneg (T : Terrain n) (i : Fin n) (S : Set ℝ) (hS : S ⊆ T.domain) :
    0 ≤ sSup ((fun x ↦ dist (T.vertices i) (T.point x)) '' S) := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact le_trans dist_nonneg
      (le_csSup (T.bddAbove_dist_image_domain i S hS) ⟨x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-! ### Lemma 3 (`lem:minr`, `main.tex:714-717`) -/

/-- **Lemma 3 (`lem:minr`, `main.tex:714-717`)**: Under `GeneralPosition` with `P.Nonempty`,
the minimum visibility range `r*` such that `Vis(T, P^{r*}) = Vis(T, P^∞)` equals
`max_{i ∈ P} sup_{x ∈ VorVis(p_i, P^∞)} dist(p_i, x)`. -/
theorem lemma_minVisRange (T : Terrain n) {P : Finset (Fin n)} (hP : P.Nonempty)
    (hgp : T.GeneralPosition P) :
    T.minVisRange P =
      P.sup' hP (fun i ↦ sSup ((fun x ↦ dist (T.vertices i) (T.point x)) '' T.voronoiViewshed P i))
        := by
  set f : Fin n → ℝ := fun i ↦
    sSup ((fun x ↦ dist (T.vertices i) (T.point x)) '' T.voronoiViewshed P i)
  set R : ℝ := P.sup' hP f
  set A : Set ℝ := {r : ℝ | 0 ≤ r ∧ T.visibleRegionWithin P r = T.visibleRegion P}
  have hsub_dom : ∀ i : Fin n, T.voronoiViewshed P i ⊆ T.domain := fun i x hx ↦
    (T.mem_voronoiViewshed_iff.mp hx).2.1.right_mem_domain
  have hR_nn : 0 ≤ R := by
    obtain ⟨i₀, hi₀⟩ := hP
    exact le_trans (T.sSup_dist_nonneg i₀ _ (hsub_dom i₀)) (Finset.le_sup' f hi₀)
  -- 1. Show `R ∈ A` (so `minVisRange P ≤ R`)
  have hR_mem : R ∈ A := by
    refine ⟨hR_nn, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨hx_dom, i, hiP, hv⟩ := T.mem_visibleRegionWithin_iff.mp hx
      exact T.mem_visibleRegion_iff.mpr ⟨hx_dom, i, hiP, (T.visibleWithin_iff.mp hv).1⟩
    · intro x hx
      rw [T.visibleRegion_eq_iUnion_closure_voronoiViewshed hgp] at hx
      obtain ⟨i, hiP, hcl⟩ := Set.mem_iUnion₂.mp hx
      have hsub_v : T.voronoiViewshed P i ⊆ T.viewshed i := fun y hy ↦
        T.mem_viewshed_iff.mpr (T.mem_voronoiViewshed_iff.mp hy).2.1
      have hvi : T.Visible (T.x i) x :=
        T.mem_viewshed_iff.mp (((T.isClosed_viewshed i).closure_eq ▸ closure_mono hsub_v) hcl)
      have hle_R : dist (T.vertices i) (T.point x) ≤ R := by
        have hclosed : IsClosed {y : ℝ | dist (T.vertices i) (T.point y) ≤ R} :=
          isClosed_le (continuous_const.dist T.point_continuous) continuous_const
        have hsub_le : T.voronoiViewshed P i ⊆ {y : ℝ | dist (T.vertices i) (T.point y) ≤ R} := by
          intro y hy
          exact le_trans
            (le_csSup (T.bddAbove_dist_image_domain i _ (hsub_dom i)) ⟨y, hy, rfl⟩)
            (Finset.le_sup' f hiP)
        exact (hclosed.closure_eq ▸ closure_mono hsub_le) hcl
      exact T.mem_visibleRegionWithin_iff.mpr
        ⟨hvi.right_mem_domain, i, hiP, T.visibleWithin_iff.mpr ⟨hvi, hle_R⟩⟩
  -- 2. Show `∀ r ∈ A, R ≤ r` (so `R ≤ minVisRange P`)
  have hR_lb : ∀ r ∈ A, R ≤ r := by
    rintro r ⟨hr_nn, hr_eq⟩
    rw [Finset.sup'_le_iff]
    intro i hiP
    by_cases hne : (T.voronoiViewshed P i).Nonempty
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hvi := (T.mem_voronoiViewshed_iff.mp hx).2.1
      have hx_vis : x ∈ T.visibleRegion P :=
        T.mem_visibleRegion_iff.mpr ⟨hvi.right_mem_domain, i, hiP, hvi⟩
      rw [← hr_eq, T.mem_visibleRegionWithin_iff] at hx_vis
      obtain ⟨_, j, hjP, hvwj⟩ := hx_vis
      obtain ⟨hvj, hdj⟩ := T.visibleWithin_iff.mp hvwj
      by_cases hji : j = i
      · subst hji; exact hdj
      · have hlt := (T.mem_voronoiViewshed_iff.mp hx).2.2 j hjP hji hvj
        linarith
    · dsimp only [f]
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
      exact hr_nn
  rw [T.minVisRange_eq]
  exact le_antisymm (csInf_le ⟨0, fun r hr ↦ hr.1⟩ hR_mem) (le_csInf ⟨R, hR_mem⟩ hR_lb)

/-- Trivial empty-viewpoint case: `T.minVisRange ∅ = 0`. -/
theorem minVisRange_empty (T : Terrain n) : T.minVisRange ∅ = 0 := by
  rw [T.minVisRange_eq]
  have h0 : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ T.visibleRegionWithin ∅ r = T.visibleRegion ∅} := by
    refine ⟨le_rfl, ?_⟩
    ext x; simp [T.mem_visibleRegionWithin_iff, T.mem_visibleRegion_iff]
  exact le_antisymm (csInf_le ⟨0, fun r hr ↦ hr.1⟩ h0) (le_csInf ⟨0, h0⟩ fun r hr ↦ hr.1)

/-! ### Edge Convexity and Two-Pointer Scan for Theorem 5 (`main.tex:733-735`) -/

/-- On any single terrain edge `[x_k, x_{k+1}]`, `t ↦ dist (p_i, T(t))` attains its maximum on any
subinterval `[a, b] ⊆ [x_k, x_{k+1}]` at one of the endpoints `a` or `b` (convexity of squared
Euclidean distance along a line segment). -/
private theorem dist_le_max_endpoints_on_edge (T : Terrain n) (i : Fin n) {k : ℕ} (hk : k + 1 < n)
    {a b t : ℝ} (ha : T.x ⟨k, by omega⟩ ≤ a) (hb : b ≤ T.x ⟨k + 1, hk⟩)
    (hat : a ≤ t) (htb : t ≤ b) :
    dist (T.vertices i) (T.point t) ≤
      max (dist (T.vertices i) (T.point a)) (dist (T.vertices i) (T.point b)) := by
  rcases eq_or_lt_of_le (le_trans hat htb) with rfl | hab
  · have hta : t = a := le_antisymm htb hat; subst hta; exact le_max_left ..
  · set lam : ℝ := (t - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hat) (le_of_lt hba)
    have hlam1 : lam ≤ 1 := (div_le_one hba).mpr (by linarith)
    have ht_eq : t = (1 - lam) * a + lam * b := by
      dsimp only [lam]; have hne : b - a ≠ 0 := ne_of_gt hba; field_simp; ring
    have heval_eq : T.height t = (1 - lam) * T.height a + lam * T.height b := by
      rw [T.height_eq_edgeLine hk (le_trans ha hat) (le_trans htb hb),
        T.height_eq_edgeLine hk ha (le_trans (le_of_lt hab) hb),
        T.height_eq_edgeLine hk (le_trans ha (le_of_lt hab)) hb,
        T.edgeLine_apply, T.edgeLine_apply, T.edgeLine_apply]
      rw [ht_eq]; ring
    set M := max (dist (T.vertices i) (T.point a)) (dist (T.vertices i) (T.point b))
    have hM0 : 0 ≤ M := le_trans dist_nonneg (le_max_left ..)
    have hsq_a : dist (T.vertices i) (T.point a) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (le_max_left ..) 2
    have hsq_b : dist (T.vertices i) (T.point b) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (le_max_right ..) 2
    have hsq_conv : dist (T.vertices i) (T.point t) ^ 2 ≤
        (1 - lam) * dist (T.vertices i) (T.point a) ^ 2 +
          lam * dist (T.vertices i) (T.point b) ^ 2 := by
      rw [dist_sq_eq_coords, dist_sq_eq_coords, dist_sq_eq_coords]
      simp only [T.vertex_zero_eq_x, T.vertex_one_eq_y, T.point_zero, T.point_one]
      rw [heval_eq, ht_eq]
      have hident :
          (1 - lam) * ((T.x i - a) ^ 2 + (T.y i - T.height a) ^ 2) +
            lam * ((T.x i - b) ^ 2 + (T.y i - T.height b) ^ 2) -
            ((T.x i - ((1 - lam) * a + lam * b)) ^ 2 +
              (T.y i - ((1 - lam) * T.height a + lam * T.height b)) ^ 2) =
          lam * (1 - lam) * ((a - b) ^ 2 + (T.height a - T.height b) ^ 2) := by ring
      have hnn : 0 ≤ lam * (1 - lam) * ((a - b) ^ 2 + (T.height a - T.height b) ^ 2) :=
        mul_nonneg (mul_nonneg hlam0 (by linarith)) (by positivity)
      linarith
    have hsq_le : dist (T.vertices i) (T.point t) ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg (dist (T.vertices i) (T.point t) - M), dist_nonneg (x :=
      T.vertices i) (y := T.point t)]

/-- On any interval `[a, b] ⊆ T.domain`, `dist(p_i, T(t))` is bounded by the maximum over `a`, `b`,
and all terrain vertices `v_k` strictly inside `(a, b)`. -/
private theorem dist_le_endpoints_or_interior_vertices (T : Terrain n) (i : Fin n)
    {a b t R : ℝ} (ha : a ∈ T.domain) (hb : b ∈ T.domain) (hat : a ≤ t) (htb : t ≤ b)
    (hRa : dist (T.vertices i) (T.point a) ≤ R)
    (hRb : dist (T.vertices i) (T.point b) ≤ R)
    (hRv : ∀ v : Fin n, a < T.x v → T.x v < b → dist (T.vertices i) (T.vertices v) ≤ R) :
    dist (T.vertices i) (T.point t) ≤ R := by
  have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.mem_domain_iff.mp ha).1 hat, le_trans htb (T.mem_domain_iff.mp hb).2⟩
  obtain ⟨k, hlo, hhi⟩ := T.exists_edge_of_mem_domain ht_dom
  have hk : k.1 + 1 < n := by have := T.hn; omega
  set l := max a (T.x ⟨k.1, by omega⟩)
  set r := min b (T.x ⟨k.1 + 1, hk⟩)
  have h1 := T.dist_le_max_endpoints_on_edge i hk (le_max_right a _) (min_le_right b _)
    (max_le hat hlo) (le_min htb hhi)
  have hl_le : dist (T.vertices i) (T.point l) ≤ R := by
    rcases le_total a (T.x ⟨k.1, by omega⟩) with hle | hge
    · rw [show l = T.x ⟨k.1, by omega⟩ from max_eq_right hle]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq]; exact hRa
      · by_cases hlt_b : T.x ⟨k.1, by omega⟩ < b
        · rw [T.point_vertex]; exact hRv ⟨k.1, by omega⟩ hlt hlt_b
        · have heq_b : b = T.x ⟨k.1, by omega⟩ := le_antisymm (not_lt.mp hlt_b) (le_trans hlo htb)
          rw [← heq_b]; exact hRb
    · rw [show l = a from max_eq_left hge]; exact hRa
  have hr_le : dist (T.vertices i) (T.point r) ≤ R := by
    rcases le_total b (T.x ⟨k.1 + 1, hk⟩) with hle | hge
    · rw [show r = b from min_eq_left hle]; exact hRb
    · rw [show r = T.x ⟨k.1 + 1, hk⟩ from min_eq_right hge]
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]; exact hRb
      · by_cases hlt_a : a < T.x ⟨k.1 + 1, hk⟩
        · rw [T.point_vertex]; exact hRv ⟨k.1 + 1, hk⟩ hlt_a hlt
        · have heq_a : a = T.x ⟨k.1 + 1, hk⟩ := le_antisymm (le_trans hat hhi) (not_lt.mp hlt_a)
          rw [← heq_a]; exact hRa
  exact le_trans h1 (max_le hl_le hr_le)

/-- Two-pointer edge index for a point `x` separated from vertices `< idx` and `≥ idx`. -/
def edgeAtPtr (idx n : ℕ) : ℕ :=
  if idx = 0 then 0 else min (idx - 1) (n - 2)

private theorem point_eq_edgeAtPtr (T : Terrain n) {idx : ℕ} {x : ℝ}
    (hx : x ∈ T.domain) (hidx : idx ≤ n)
    (hprev : ∀ v : Fin n, v.1 < idx → T.x v ≤ x)
    (hnext : ∀ v : Fin n, idx ≤ v.1 → x ≤ T.x v) :
    let e := edgeAtPtr idx n
    ∃ hk : e + 1 < n,
      T.x ⟨e, by omega⟩ ≤ x ∧ x ≤ T.x ⟨e + 1, hk⟩ ∧
      T.point x = mkPoint x (T.edgeLine e hk x) := by
  have hn := T.hn
  have hk : edgeAtPtr idx n + 1 < n := by
    unfold edgeAtPtr; split_ifs <;> omega
  have hlo : T.x ⟨edgeAtPtr idx n, by omega⟩ ≤ x := by
    unfold edgeAtPtr
    split_ifs with h0
    · rw [show (⟨0, by omega⟩ : Fin n) = T.firstIdx from Fin.ext T.firstIdx_val.symm,
        ← T.xMin_eq]
      exact (T.mem_domain_iff.mp hx).1
    · exact hprev ⟨min (idx - 1) (n - 2), by omega⟩ (by simp; omega)
  have hhi : x ≤ T.x ⟨edgeAtPtr idx n + 1, hk⟩ := by
    by_cases h0 : idx = 0
    · have heq : (⟨edgeAtPtr idx n + 1, hk⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; change edgeAtPtr idx n + 1 = 1; unfold edgeAtPtr; split_ifs; omega
      rw [heq]; exact hnext ⟨1, by omega⟩ (by simp [h0])
    · by_cases hlt : idx - 1 < n - 2
      · have heq : (⟨edgeAtPtr idx n + 1, hk⟩ : Fin n) = ⟨idx, by omega⟩ := by
          ext; change edgeAtPtr idx n + 1 = idx; unfold edgeAtPtr; split_ifs; omega
        rw [heq]; exact hnext ⟨idx, by omega⟩ (by simp)
      · have heq : (⟨edgeAtPtr idx n + 1, hk⟩ : Fin n) = T.lastIdx := by
          ext; change edgeAtPtr idx n + 1 = T.lastIdx.1
          rw [T.lastIdx_val]; unfold edgeAtPtr; split_ifs; omega
        rw [heq, ← T.xMax_eq]; exact (T.mem_domain_iff.mp hx).2
  refine ⟨hk, hlo, hhi, ?_⟩
  rw [point2D_ext_iff]
  exact ⟨by simp [T.point_zero, mkPoint_zero],
    by simp [T.point_one, mkPoint_one, T.height_eq_edgeLine hk hlo hhi]⟩

/-- Advance vertex pointer `idx` across all vertices with `T.x idx < r`, updating running maximum
`acc` with `dist (T.vertices i) (T.vertices idx)` for every vertex strictly inside `(l, r)`. -/
noncomputable def scanVertsInSeg (T : Terrain n) (opt : Option (Fin n)) (l r : ℝ) :
    ℕ → ℕ → ℝ → TimeSpaceM (ℕ × ℝ)
  | 0, idx, acc => pure (idx, acc)
  | fuel + 1, idx, acc =>
      if hidx : idx < n then
        by
          classical
          exact if T.x ⟨idx, hidx⟩ < r then
            TimeSpaceM.tick 1 >>= fun _ ↦
              let acc' := match opt with
                | none => acc
                | some i =>
                    if l < T.x ⟨idx, hidx⟩ then
                      max acc (dist (T.vertices i) (T.vertices ⟨idx, hidx⟩))
                    else acc
              T.scanVertsInSeg opt l r fuel (idx + 1) acc'
          else pure (idx, acc)
      else pure (idx, acc)

private theorem scanVertsInSeg_spec (T : Terrain n) (opt : Option (Fin n)) (l r : ℝ) :
    ∀ (fuel idx : ℕ) (acc : ℝ), n - idx ≤ fuel → idx ≤ n →
      (∀ v : Fin n, v.1 < idx → T.x v < r) →
      let res := T.scanVertsInSeg opt l r fuel idx acc
      res.time = res.ret.1 - idx ∧
      idx ≤ res.ret.1 ∧ res.ret.1 ≤ n ∧
      (∀ v : Fin n, v.1 < res.ret.1 → T.x v < r) ∧
      (∀ v : Fin n, res.ret.1 ≤ v.1 → r ≤ T.x v) ∧
      acc ≤ res.ret.2 ∧
      (∀ i : Fin n, opt = some i →
        (∀ v : Fin n, idx ≤ v.1 → l < T.x v → T.x v < r →
          dist (T.vertices i) (T.vertices v) ≤ res.ret.2) ∧
        (res.ret.2 = acc ∨ ∃ v : Fin n, l < T.x v ∧ T.x v < r ∧
          res.ret.2 = dist (T.vertices i) (T.vertices v))) ∧
      (opt = none → res.ret.2 = acc) ∧
      ∀ cur, res.heap cur = (cur, cur) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx acc hfuel hle hprev_r
    have hidx_eq : idx = n := by omega
    subst hidx_eq
    simp only [scanVertsInSeg, TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure,
      Nat.sub_self, le_rfl, true_and]
    exact ⟨hprev_r, fun v hv ↦ by omega, fun i _ ↦ ⟨fun v hv _ _ ↦ by omega, Or.inl trivial⟩,
      fun _ ↦ trivial, fun _ ↦ trivial⟩
  | succ fuel ih =>
    intro idx acc hfuel hle hprev_r
    unfold scanVertsInSeg
    by_cases hidx : idx < n
    · simp only [hidx, ↓reduceDIte]
      by_cases hxr : T.x ⟨idx, hidx⟩ < r
      · simp only [hxr, ↓reduceIte, TimeSpaceM.time_bind, TimeSpaceM.time_tick,
          TimeSpaceM.ret_bind]
        set acc' := match opt with
          | none => acc
          | some i =>
              if l < T.x ⟨idx, hidx⟩ then
                max acc (dist (T.vertices i) (T.vertices ⟨idx, hidx⟩))
              else acc
        have hacc_le : acc ≤ acc' := by
          dsimp only [acc']
          cases opt with
          | none => exact le_rfl
          | some i =>
            by_cases hlv : l < T.x ⟨idx, hidx⟩ <;> simp only [hlv, ↓reduceIte, le_rfl, le_max_left]
        have hprev_r' : ∀ v : Fin n, v.1 < idx + 1 → T.x v < r := by
          intro v hv
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hv) with heq | hlt
          · exact (show v = ⟨idx, hidx⟩ from Fin.ext heq) ▸ hxr
          · exact hprev_r v hlt
        have hrec := ih (idx + 1) acc' (by omega) (by omega) hprev_r'
        dsimp only at hrec
        refine ⟨by omega, by omega, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          le_trans hacc_le hrec.2.2.2.2.2.1, fun i hopt ↦ ?_, fun hnone ↦ ?_, fun cur ↦ ?_⟩
        · have hrec_i := hrec.2.2.2.2.2.2.1 i hopt
          constructor
          · intro v hv hlv hvr
            rcases eq_or_lt_of_le hv with heq | hlt
            · have hv_eq : v = ⟨idx, hidx⟩ := Fin.ext heq.symm
              subst hv_eq
              have hstep : dist (T.vertices i) (T.vertices ⟨idx, hidx⟩) ≤ acc' := by
                simp only [acc', hopt, hlv, ↓reduceIte]; exact le_max_right ..
              exact le_trans hstep hrec.2.2.2.2.2.1
            · exact hrec_i.1 v hlt hlv hvr
          · rcases hrec_i.2 with heq | hex
            · rw [heq]
              simp only [acc', hopt]
              split_ifs with hlv
              · rcases max_cases acc (dist (T.vertices i) (T.vertices ⟨idx, hidx⟩)) with
                  ⟨h, _⟩ | ⟨h, _⟩
                · exact Or.inl h
                · exact Or.inr ⟨⟨idx, hidx⟩, hlv, hxr, h⟩
              · exact Or.inl rfl
            · exact Or.inr hex
        · rw [hrec.2.2.2.2.2.2.2.1 hnone]; simp [acc', hnone]
        · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_tick]
          rw [hrec.2.2.2.2.2.2.2.2 cur]; simp only [max_self]
      · simp only [hxr, ↓reduceIte, TimeSpaceM.time_pure, TimeSpaceM.ret_pure,
          TimeSpaceM.heap_pure, Nat.sub_self, le_rfl, true_and]
        have hge_all : ∀ v : Fin n, idx ≤ v.1 → r ≤ T.x v := by
          intro v hv
          exact le_trans (not_lt.mp hxr)
            (T.x_strictMono.monotone (show (⟨idx, hidx⟩ : Fin n) ≤ v from hv))
        exact ⟨hle, hprev_r, hge_all, fun i _ ↦ ⟨fun v hv _ hvr ↦
          absurd hvr (not_lt_of_ge (hge_all v hv)), Or.inl trivial⟩,
          fun _ ↦ trivial, fun _ ↦ trivial⟩
    · simp only [hidx, ↓reduceDIte, TimeSpaceM.time_pure, TimeSpaceM.ret_pure,
        TimeSpaceM.heap_pure, Nat.sub_self, le_rfl, true_and]
      have hidx_eq : idx = n := by omega
      subst hidx_eq
      exact ⟨le_rfl, hprev_r, fun v hv ↦ by omega,
        fun i _ ↦ ⟨fun v hv _ _ ↦ by omega, Or.inl trivial⟩, fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- Two-pointer `O(n + |segs|)` scan across sorted Voronoi segments and sorted terrain vertices,
evaluating endpoint heights in `O(1)` via `edgeAtPtr` and `T.edgeLine`. -/
noncomputable def scanMinVisRangeAux (T : Terrain n) :
    ℕ → ℝ → List (ℝ × ℝ × Option (Fin n)) → TimeSpaceM ℝ
  | _, acc, [] => pure acc
  | idx, acc, (l, r, opt) :: rest =>
      TimeSpaceM.tick 1 >>= fun _ ↦
        let eL := edgeAtPtr idx n
        let pL := if hk : eL + 1 < n then mkPoint l (T.edgeLine eL hk l) else mkPoint l 0
        let acc1 := match opt with
          | none => acc
          | some i => max acc (dist (T.vertices i) pL)
        T.scanVertsInSeg opt l r (n - idx) idx acc1 >>= fun (idx', acc2) ↦
          let eR := edgeAtPtr idx' n
          let pR := if hk : eR + 1 < n then mkPoint r (T.edgeLine eR hk r) else mkPoint r 0
          let acc3 := match opt with
            | none => acc2
            | some i => max acc2 (dist (T.vertices i) pR)
          T.scanMinVisRangeAux idx' acc3 rest

/-- Linearly scan a `VorVis` segment decomposition to compute the maximum owner distance `r*`. -/
noncomputable def scanMinVisRange (T : Terrain n)
    (segs : List (ℝ × ℝ × Option (Fin n))) : TimeSpaceM ℝ :=
  T.scanMinVisRangeAux 0 0 segs

private theorem scanMinVisRangeAux_spec (T : Terrain n) :
    ∀ (segs : List (ℝ × ℝ × Option (Fin n))) (a : ℝ) (idx : ℕ) (acc : ℝ),
      T.xMin ≤ a →
      IsContiguousDecomp a T.xMax segs →
      idx ≤ n →
      (∀ v : Fin n, v.1 < idx → T.x v ≤ a) →
      (∀ v : Fin n, idx ≤ v.1 → a ≤ T.x v) →
      let res := T.scanMinVisRangeAux idx acc segs
      res.time ≤ segs.length + (n - idx) ∧
      acc ≤ res.ret ∧
      (∀ seg ∈ segs, ∀ i : Fin n, seg.2.2 = some i →
        ∀ t ∈ Set.Icc seg.1 seg.2.1, dist (T.vertices i) (T.point t) ≤ res.ret) ∧
      (res.ret = acc ∨ ∃ seg ∈ segs, ∃ i : Fin n, seg.2.2 = some i ∧
        ∃ t ∈ Set.Icc seg.1 seg.2.1, res.ret = dist (T.vertices i) (T.point t)) ∧
      ∀ cur, res.heap cur = (cur, cur) := by
  intro segs
  induction segs with
  | nil =>
    intro a idx acc _ hdecomp; cases hdecomp
  | cons seg rest ih =>
    intro a idx acc ha hdecomp hidx hprev hnext
    rcases seg with ⟨l, r, opt⟩
    have hlr_info : l = a ∧ l < r ∧ (rest = [] → r = T.xMax) ∧
        (rest ≠ [] → IsContiguousDecomp r T.xMax rest) := by
      cases rest with
      | nil => exact ⟨hdecomp.1, hdecomp.2.1, fun _ ↦ hdecomp.2.2, fun h ↦ absurd rfl h⟩
      | cons s' sr =>
        exact ⟨hdecomp.1, hdecomp.2.1, fun h ↦ absurd h (List.cons_ne_nil s' sr),
          fun _ ↦ hdecomp.2.2⟩
    obtain ⟨rfl, hlr, hnil_r, hcons_r⟩ := hlr_info
    have hr_le_max : r ≤ T.xMax := by
      cases rest with
      | nil => exact le_of_eq (hnil_r rfl)
      | cons s' sr =>
        have hd := hcons_r (by simp)
        have hdecomp_le : ∀ {x y : ℝ} {L : List (ℝ × ℝ × Option (Fin n))},
            IsContiguousDecomp x y L → x < y := by
          intro x y L
          induction L generalizing x with
          | nil => intro h; cases h
          | cons hd tl ihtl =>
            rcases hd with ⟨x1, x2, _⟩
            cases tl with
            | nil => intro h; linarith [h.1, h.2.1, h.2.2]
            | cons _ _ => intro h; exact lt_trans (h.1 ▸ h.2.1) (ihtl h.2.2)
        exact le_of_lt (hdecomp_le hd)
    have hl_dom : l ∈ T.domain := T.mem_domain_iff.mpr ⟨ha, le_trans (le_of_lt hlr) hr_le_max⟩
    have hr_dom : r ∈ T.domain := T.mem_domain_iff.mpr ⟨le_trans ha (le_of_lt hlr), hr_le_max⟩
    obtain ⟨hkL, _, _, hpL_eq⟩ := T.point_eq_edgeAtPtr hl_dom hidx hprev hnext
    set pL := if hk : edgeAtPtr idx n + 1 < n then
      mkPoint l (T.edgeLine (edgeAtPtr idx n) hk l) else mkPoint l 0
    have hpL : pL = T.point l := by simp only [pL, hkL, ↓reduceDIte]; exact hpL_eq.symm
    set acc1 := match opt with
      | none => acc
      | some i => max acc (dist (T.vertices i) pL)
    have hacc_le1 : acc ≤ acc1 := by
      dsimp only [acc1]; cases opt <;> [exact le_rfl; exact le_max_left ..]
    have hsv := T.scanVertsInSeg_spec opt l r (n - idx) idx acc1 le_rfl hidx
      (fun v hv ↦ lt_of_le_of_lt (hprev v hv) hlr)
    dsimp only at hsv
    set idx' := (T.scanVertsInSeg opt l r (n - idx) idx acc1).ret.1
    set acc2 := (T.scanVertsInSeg opt l r (n - idx) idx acc1).ret.2
    have hacc1_le2 : acc1 ≤ acc2 := hsv.2.2.2.2.2.1
    obtain ⟨hkR, _, _, hpR_eq⟩ := T.point_eq_edgeAtPtr hr_dom hsv.2.2.1
      (fun v hv ↦ le_of_lt (hsv.2.2.2.1 v hv)) hsv.2.2.2.2.1
    set pR := if hk : edgeAtPtr idx' n + 1 < n then
      mkPoint r (T.edgeLine (edgeAtPtr idx' n) hk r) else mkPoint r 0
    have hpR : pR = T.point r := by simp only [pR, hkR, ↓reduceDIte]; exact hpR_eq.symm
    set acc3 := match opt with
      | none => acc2
      | some i => max acc2 (dist (T.vertices i) pR)
    have hacc2_le3 : acc2 ≤ acc3 := by
      dsimp only [acc3]; cases opt <;> [exact le_rfl; exact le_max_left ..]
    have hseg_dom : ∀ i : Fin n, opt = some i →
        ∀ t ∈ Set.Icc l r, dist (T.vertices i) (T.point t) ≤ acc3 := by
      intro i hopt t ht
      refine T.dist_le_endpoints_or_interior_vertices i hl_dom hr_dom ht.1 ht.2 ?_ ?_ ?_
      · have h1 : dist (T.vertices i) (T.point l) ≤ acc1 := by
          simp only [acc1, hopt, hpL]; exact le_max_right ..
        exact le_trans h1 (le_trans hacc1_le2 hacc2_le3)
      · have h1 : dist (T.vertices i) (T.point r) ≤ acc3 := by
          simp only [acc3, hopt, hpR]; exact le_max_right ..
        exact h1
      · intro v hlv hvr
        have hidx_le : idx ≤ v.1 := by
          by_contra hlt
          exact absurd hlv (not_lt_of_ge (hprev v (by omega)))
        exact le_trans ((hsv.2.2.2.2.2.2.1 i hopt).1 v hidx_le hlv hvr) hacc2_le3
    have hacc3_real : acc3 = acc ∨
        ∃ i : Fin n, opt = some i ∧ ∃ t ∈ Set.Icc l r, acc3 = dist (T.vertices i) (T.point t) := by
      cases opt with
      | none => exact Or.inl (hsv.2.2.2.2.2.2.2.1 rfl)
      | some i =>
        dsimp only [acc3]
        rcases max_cases acc2 (dist (T.vertices i) pR) with ⟨h3, _⟩ | ⟨h3, _⟩
        · rw [h3]
          rcases (hsv.2.2.2.2.2.2.1 i rfl).2 with h1 | ⟨v, hlv, hvr, hv_eq⟩
          · rw [h1]; dsimp only [acc1]
            rcases max_cases acc (dist (T.vertices i) pL) with ⟨h, _⟩ | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr ⟨i, rfl, l, ⟨le_rfl, le_of_lt hlr⟩, by rw [← hpL]; exact h⟩
          · exact Or.inr ⟨i, rfl, T.x v, ⟨le_of_lt hlv, le_of_lt hvr⟩,
              by rw [T.point_vertex]; exact hv_eq⟩
        · exact Or.inr ⟨i, rfl, r, ⟨le_of_lt hlr, le_rfl⟩, by rw [← hpR]; exact h3⟩
    cases rest with
    | nil =>
      simp only [scanMinVisRangeAux, TimeSpaceM.time_bind, TimeSpaceM.time_tick,
        TimeSpaceM.time_pure, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, List.length_singleton,
        List.mem_singleton]
      change 1 + ((T.scanVertsInSeg opt l r (n - idx) idx acc1).time + 0) ≤ _ ∧ _
      refine ⟨by omega, le_trans hacc_le1 (le_trans hacc1_le2 hacc2_le3), ?_, ?_, fun cur ↦ ?_⟩
      · rintro seg' rfl i hopt t ht; exact hseg_dom i hopt t ht
      · rcases hacc3_real with h | ⟨i, hopt, t, ht, heq⟩
        · exact Or.inl h
        · exact Or.inr ⟨(l, r, opt), rfl, i, hopt, t, ht, heq⟩
      · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_tick, TimeSpaceM.heap_pure]
        rw [hsv.2.2.2.2.2.2.2.2 cur]; simp only [max_self]
    | cons s' sr =>
      have hrec := ih r idx' acc3 (le_trans ha (le_of_lt hlr)) (hcons_r (by simp)) hsv.2.2.1
        (fun v hv ↦ le_of_lt (hsv.2.2.2.1 v hv)) hsv.2.2.2.2.1
      dsimp only at hrec
      unfold scanMinVisRangeAux
      simp only [TimeSpaceM.time_bind, TimeSpaceM.time_tick, TimeSpaceM.ret_bind, List.length_cons]
      change 1 + ((T.scanVertsInSeg opt l r (n - idx) idx acc1).time +
        (T.scanMinVisRangeAux idx' acc3 (s' :: sr)).time) ≤ _ ∧ _
      refine ⟨by have hlen_s : (s' :: sr).length = sr.length + 1 := rfl; omega,
        le_trans (le_trans hacc_le1 (le_trans hacc1_le2 hacc2_le3)) hrec.2.1, ?_, ?_, fun cur ↦ ?_⟩
      · intro seg' hmem i hopt t ht
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact le_trans (hseg_dom i hopt t ht) hrec.2.1
        · exact hrec.2.2.1 seg' hmem' i hopt t ht
      · rcases hrec.2.2.2.1 with heq | ⟨seg', hmem, i, hopt, t, ht, hdist⟩
        · rw [heq]
          rcases hacc3_real with h | ⟨i, hopt, t, ht, hdist⟩
          · exact Or.inl h
          · exact Or.inr ⟨(l, r, opt), List.mem_cons_self .., i, hopt, t, ht, hdist⟩
        · exact Or.inr ⟨seg', List.mem_cons_of_mem _ hmem, i, hopt, t, ht, hdist⟩
      · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_tick]
        rw [hsv.2.2.2.2.2.2.2.2 cur, hrec.2.2.2.2 cur]; simp only [max_self]

/-- Complete `O(n + (m^2 + k_c) log n)`-time, `O(n + m^2 + k_c)`-space algorithm computing
`r* = T.minVisRange P` (`arXiv:2301.05049`, Section 5, **Theorem 5**). -/
noncomputable def computeMinVisRange (T : Terrain n) (pList : List (Fin n)) : TimeSpaceM ℝ :=
  T.computeVorVis pList >>= fun segs ↦
    T.scanMinVisRange segs >>= fun rStar ↦
      TimeSpaceM.free segs.length >>= fun _ ↦
        pure rStar

/-- Helper: every point in `[a, b]` outside the finite endpoint set of a contiguous decomposition
lies in the open interior `(seg.1, seg.2.1)` of some segment `seg ∈ segs`. -/
private theorem exists_seg_Ioo_of_isContiguousDecomp {α : Type*} {a b : ℝ}
    {segs : List (ℝ × ℝ × α)} (h : IsContiguousDecomp a b segs) {y : ℝ}
    (hy : y ∈ Set.Icc a b) (hne : ∀ seg ∈ segs, y ≠ seg.1 ∧ y ≠ seg.2.1) :
    ∃ seg ∈ segs, y ∈ Set.Ioo seg.1 seg.2.1 := by
  induction segs generalizing a with
  | nil => cases h
  | cons seg rest ih =>
    rcases seg with ⟨l, r, v⟩
    cases rest with
    | nil =>
      obtain ⟨rfl, hlr, rfl⟩ := h
      obtain ⟨h1, h2⟩ := hne (l, r, v) (List.mem_cons_self ..)
      exact ⟨(l, r, v), List.mem_cons_self ..,
        ⟨lt_of_le_of_ne hy.1 (Ne.symm h1), lt_of_le_of_ne hy.2 h2⟩⟩
    | cons s' sr =>
      obtain ⟨rfl, hlr, hrest⟩ := h
      obtain ⟨h1, h2⟩ := hne (l, r, v) (List.mem_cons_self ..)
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · exact ⟨(l, r, v), List.mem_cons_self .., ⟨lt_of_le_of_ne hy.1 (Ne.symm h1), hlt⟩⟩
      · obtain ⟨seg', hmem, hy'⟩ := ih hrest ⟨le_of_lt hgt, hy.2⟩
          (fun s hs ↦ hne s (List.mem_cons_of_mem _ hs))
        exact ⟨seg', List.mem_cons_of_mem _ hmem, hy'⟩

/-- **Theorem 5** (`main.tex:733-735`): The problem of computing the minimum visibility range `r*`
such that `Vis(T, P^{r*}) = Vis(T, P^∞)` can be solved in `O(n + (m^2 + k_c) log n)` time and
`O(n + m^2 + k_c)` space. -/
theorem theorem_minVisRange_algorithm (T : Terrain n) (pList : List (Fin n))
    (hnodup : pList.Nodup) (hgp : T.GeneralPosition pList.toFinset) :
    let P := pList.toFinset
    let res := T.computeMinVisRange pList
    res.ret = T.minVisRange P ∧
    res.liveSpace = 0 ∧
    res.peakSpace ≤ 35 * n + 68 * T.colVisComplexity P + 122 * P.card ^ 2 + 2 ∧
    res.time ≤ 4815 * n +
      (116 * Nat.clog 2 n + 174) * T.colVisComplexity P +
      (307 * Nat.clog 2 n + 397) * P.card ^ 2 + (5 * Nat.clog 2 n + 21) := by
  set P := pList.toFinset
  have hvv := T.theorem_vorVis_algorithm pList hnodup hgp.noThreeCollinear
  dsimp only at hvv
  set segs := (T.computeVorVis pList).ret
  have hsc := T.scanMinVisRangeAux_spec segs T.xMin 0 0 le_rfl hvv.1 (Nat.zero_le n)
    (fun _ h ↦ by omega) (fun v _ ↦ T.xMin_le_x v)
  dsimp only at hsc
  have hlive_eq : (T.computeMinVisRange pList).liveSpace =
      ((T.computeMinVisRange pList).heap 0).1 := rfl
  have hpeak_eq : (T.computeMinVisRange pList).peakSpace =
      ((T.computeMinVisRange pList).heap 0).2 := rfl
  dsimp only
  rw [hlive_eq, hpeak_eq]
  unfold computeMinVisRange scanMinVisRange
  simp only [TimeSpaceM.time_bind, TimeSpaceM.time_free, TimeSpaceM.time_pure,
    TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  refine ⟨?_, ?_, ?_, ?_⟩
  · set ans := (T.scanMinVisRangeAux 0 0 segs).ret
    by_cases hP : P.Nonempty
    · rw [T.lemma_minVisRange hP hgp]
      set f : Fin n → ℝ := fun i ↦
        sSup ((fun x ↦ dist (T.vertices i) (T.point x)) '' T.voronoiViewshed P i)
      set R : ℝ := P.sup' hP f
      have hsub_dom : ∀ i : Fin n, T.voronoiViewshed P i ⊆ T.domain := fun i x hx ↦
        (T.mem_voronoiViewshed_iff.mp hx).2.1.right_mem_domain
      have hR_nn : 0 ≤ R := by
        obtain ⟨i₀, hi₀⟩ := hP
        exact le_trans (T.sSup_dist_nonneg i₀ _ (hsub_dom i₀)) (Finset.le_sup' f hi₀)
      have hans_le : ans ≤ R := by
        rcases hsc.2.2.2.1 with h0 | ⟨seg, hseg, i, hopt, t, ht, hdist⟩
        · rw [h0]; exact hR_nn
        · rw [hdist]
          have hlr : seg.1 < seg.2.1 := by
            have hlt_all : ∀ {a b : ℝ} {L : List (ℝ × ℝ × Option (Fin n))},
                IsContiguousDecomp a b L → ∀ s ∈ L, s.1 < s.2.1 := by
              intro a b L
              induction L generalizing a with
              | nil => intro h; cases h
              | cons hd tl ihtl =>
                rcases hd with ⟨l, r, _⟩
                cases tl with
                | nil => intro h s hs; rw [List.mem_singleton.mp hs]; exact h.2.1
                | cons _ _ =>
                  intro h s hs
                  rcases List.mem_cons.mp hs with rfl | hmem
                  · exact h.2.1
                  · exact ihtl h.2.2 s hmem
            exact hlt_all hvv.1 seg hseg
          have hsub_vor : Set.Ioo seg.1 seg.2.1 ⊆ T.voronoiViewshed P i := fun u hu ↦
            T.vorVisOwner_eq_some_iff.mp ((hvv.2.1 seg hseg u hu).trans hopt)
          have hmid_mem : (seg.1 + seg.2.1) / 2 ∈ T.voronoiViewshed P i :=
            hsub_vor ⟨by linarith, by linarith⟩
          have hiP : i ∈ P := (T.mem_voronoiViewshed_iff.mp hmid_mem).1
          have ht_cl : t ∈ closure (T.voronoiViewshed P i) := by
            have hcl_Ioo : Set.Icc seg.1 seg.2.1 ⊆ closure (Set.Ioo seg.1 seg.2.1) := by
              rw [closure_Ioo (ne_of_lt hlr)]
            exact closure_mono hsub_vor (hcl_Ioo ht)
          have hclosed : IsClosed {y : ℝ | dist (T.vertices i) (T.point y) ≤ R} :=
            isClosed_le (continuous_const.dist T.point_continuous) continuous_const
          have hsub_le : T.voronoiViewshed P i ⊆ {y : ℝ | dist (T.vertices i) (T.point y) ≤ R} :=
            fun y hy ↦ le_trans
              (le_csSup (T.bddAbove_dist_image_domain i _ (hsub_dom i)) ⟨y, hy, rfl⟩)
              (Finset.le_sup' f hiP)
          exact (hclosed.closure_eq ▸ closure_mono hsub_le) ht_cl
      have hR_le : R ≤ ans := by
        rw [Finset.sup'_le_iff]
        intro i hiP
        by_cases hne : (T.voronoiViewshed P i).Nonempty
        · refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          have hclosed : IsClosed {y : ℝ | dist (T.vertices i) (T.point y) ≤ ans} :=
            isClosed_le (continuous_const.dist T.point_continuous) continuous_const
          suffices hcl : x ∈ closure {y : ℝ | dist (T.vertices i) (T.point y) ≤ ans} from by
            have hmem : x ∈ {y : ℝ | dist (T.vertices i) (T.point y) ≤ ans} :=
              hclosed.closure_eq ▸ hcl
            exact hmem
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨_, hvi, hstrict⟩ := T.mem_voronoiViewshed_iff.mp hx
          have hguard : ∀ j : P, j.1 ≠ i →
              ∃ δ > 0, ∀ y ∈ Set.Ioo (x - δ) (x + δ),
                T.Visible (T.x j.1) y →
                  dist (T.vertices i) (T.point y) < dist (T.vertices j.1) (T.point y) := by
            intro j hji
            by_cases hvj : T.Visible (T.x j.1) x
            · have hlt := hstrict j.1 j.2 hji hvj
              have hcont : Continuous (fun y ↦
                  dist (T.vertices j.1) (T.point y) - dist (T.vertices i) (T.point y)) :=
                (continuous_const.dist T.point_continuous).sub
                  (continuous_const.dist T.point_continuous)
              have hopen : IsOpen {y : ℝ |
                  0 < dist (T.vertices j.1) (T.point y) - dist (T.vertices i) (T.point y)} :=
                isOpen_lt continuous_const hcont
              obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x
                (show 0 < dist (T.vertices j.1) (T.point x) - dist (T.vertices i) (T.point x)
                  by linarith)
              refine ⟨δ, hδ, fun y hy _ ↦ ?_⟩
              have hmem : y ∈ Metric.ball x δ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
              have hpos : 0 < dist (T.vertices j.1) (T.point y) -
                  dist (T.vertices i) (T.point y) := hball hmem
              linarith
            · have hopen : IsOpen (T.viewshed j.1)ᶜ := (T.isClosed_viewshed j.1).isOpen_compl
              obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x
                (fun h ↦ hvj (T.mem_viewshed_iff.mp h))
              refine ⟨δ, hδ, fun y hy hvjy ↦ ?_⟩
              have hmem : y ∈ Metric.ball x δ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
              exact absurd (T.mem_viewshed_iff.mpr hvjy) (hball hmem)
          have hguard_all : ∀ j : P,
              ∃ δ > 0, ∀ y ∈ Set.Ioo (x - δ) (x + δ),
                j.1 ≠ i → T.Visible (T.x j.1) y →
                  dist (T.vertices i) (T.point y) < dist (T.vertices j.1) (T.point y) := by
            intro j
            by_cases hji : j.1 = i
            · exact ⟨1, zero_lt_one, fun _ _ hne ↦ absurd hji hne⟩
            · obtain ⟨δ, hδ, h⟩ := hguard j hji
              exact ⟨δ, hδ, fun y hy _ hv ↦ h y hy hv⟩
          choose δj hδj_pos hδj using hguard_all
          have hP_fin_ne : (Finset.univ : Finset P).Nonempty := ⟨⟨i, hiP⟩, Finset.mem_univ _⟩
          set δ := min ε ((Finset.univ : Finset P).inf' hP_fin_ne δj)
          have hδ_pos : 0 < δ := lt_min hε ((Finset.lt_inf'_iff hP_fin_ne).mpr fun j _ ↦ hδj_pos j)
          obtain ⟨a, b, hab, hsub_vi, hsub_δ⟩ :=
            T.exists_open_interval_in_viewshed hgp.noThreeCollinear hvi δ hδ_pos
          set E : Set ℝ := {z | ∃ s ∈ segs, z = s.1 ∨ z = s.2.1}
          have hE_fin : E.Finite := by
            have hsubE : E ⊆ (segs.map Prod.fst ++ segs.map (fun s ↦ s.2.1)).toFinset := by
              rintro z ⟨s, hs, rfl | rfl⟩
              · exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
                  (List.mem_append_left _ (List.mem_map_of_mem hs)))
              · exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
                  (List.mem_append_right _ (List.mem_map_of_mem hs)))
            exact (Finset.finite_toSet _).subset hsubE
          obtain ⟨y, hy_oo, hy_notE⟩ := ((Set.Ioo_infinite hab).sdiff hE_fin).nonempty
          have hy_vi : T.Visible (T.x i) y := T.mem_viewshed_iff.mp (hsub_vi hy_oo)
          have hy_vor : y ∈ T.voronoiViewshed P i := by
            rw [T.mem_voronoiViewshed_iff]
            refine ⟨hiP, hy_vi, fun j hjP hji hvjy ↦ ?_⟩
            have hle : δ ≤ δj ⟨j, hjP⟩ :=
              le_trans (min_le_right ..) (Finset.inf'_le δj (Finset.mem_univ (⟨j, hjP⟩ : P)))
            have hy_δ := hsub_δ hy_oo
            exact hδj ⟨j, hjP⟩ y ⟨by linarith [hy_δ.1], by linarith [hy_δ.2]⟩ hji hvjy
          obtain ⟨seg, hseg, hy_seg⟩ := exists_seg_Ioo_of_isContiguousDecomp hvv.1
            (T.mem_domain_iff.mp hy_vi.right_mem_domain)
            (fun s hs ↦ ⟨fun h ↦ hy_notE ⟨s, hs, Or.inl h⟩, fun h ↦ hy_notE ⟨s, hs, Or.inr h⟩⟩)
          have hseg_own : seg.2.2 = some i :=
            (hvv.2.1 seg hseg y hy_seg).symm.trans (T.vorVisOwner_eq_some_iff.mpr hy_vor)
          have hdist_le : dist (T.vertices i) (T.point y) ≤ ans :=
            hsc.2.2.1 seg hseg i hseg_own y ⟨le_of_lt hy_seg.1, le_of_lt hy_seg.2⟩
          refine ⟨y, hdist_le, ?_⟩
          rw [Real.dist_eq, abs_lt]
          have hy_δ := hsub_δ hy_oo
          have hδ_le_ε : δ ≤ ε := min_le_left ..
          exact ⟨by linarith [hy_δ.2, hδ_le_ε], by linarith [hy_δ.1, hδ_le_ε]⟩
        · dsimp only [f]
          rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
          exact hsc.2.1
      exact le_antisymm hans_le hR_le
    · have hP_emp : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
      rw [hP_emp, T.minVisRange_empty]
      rcases hsc.2.2.2.1 with h0 | ⟨seg, hseg, i, hopt, t, ht, _⟩
      · exact h0
      · exfalso
        have hlr : seg.1 < seg.2.1 := by
          have hlt_all : ∀ {a b : ℝ} {L : List (ℝ × ℝ × Option (Fin n))},
              IsContiguousDecomp a b L → ∀ s ∈ L, s.1 < s.2.1 := by
            intro a b L
            induction L generalizing a with
            | nil => intro h; cases h
            | cons hd tl ihtl =>
              rcases hd with ⟨l, r, _⟩
              cases tl with
              | nil => intro h s hs; rw [List.mem_singleton.mp hs]; exact h.2.1
              | cons _ _ =>
                intro h s hs
                rcases List.mem_cons.mp hs with rfl | hmem
                · exact h.2.1
                · exact ihtl h.2.2 s hmem
          exact hlt_all hvv.1 seg hseg
        have hmid_own := (hvv.2.1 seg hseg ((seg.1 + seg.2.1) / 2)
          ⟨by linarith, by linarith⟩).trans hopt
        have hiP : i ∈ P :=
          (T.mem_voronoiViewshed_iff.mp (T.vorVisOwner_eq_some_iff.mp hmid_own)).1
        rw [hP_emp] at hiP; exact Finset.notMem_empty i hiP
  · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, TimeSpaceM.heap_pure]
    have hvv_live : ((T.computeVorVis pList).heap 0).1 = segs.length := hvv.2.2.2.1
    have hsc_h : ∀ cur, (T.scanMinVisRangeAux 0 0 segs).heap cur = (cur, cur) := hsc.2.2.2.2
    rw [hsc_h ((T.computeVorVis pList).heap 0).1, hvv_live]
    exact Nat.sub_self segs.length
  · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, TimeSpaceM.heap_pure]
    have hvv_peak : ((T.computeVorVis pList).heap 0).2 ≤
        35 * n + 68 * T.colVisComplexity P + 122 * P.card ^ 2 + 2 := hvv.2.2.2.2.1
    have hvv_live : ((T.computeVorVis pList).heap 0).1 = segs.length := hvv.2.2.2.1
    have hsc_h : ∀ cur, (T.scanMinVisRangeAux 0 0 segs).heap cur = (cur, cur) := hsc.2.2.2.2
    have hseg_len : segs.length ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 + 1 := hvv.2.2.1
    rw [hsc_h ((T.computeVorVis pList).heap 0).1, hvv_live]
    exact max_le hvv_peak (max_le (by omega) (by omega))
  · change (T.computeVorVis pList).time + ((T.scanMinVisRangeAux 0 0 segs).time + (0 + 0)) ≤ _
    have h1 : (T.computeVorVis pList).time ≤ 4814 * n +
        (116 * Nat.clog 2 n + 170) * T.colVisComplexity P +
        (307 * Nat.clog 2 n + 390) * P.card ^ 2 + (5 * Nat.clog 2 n + 20) := hvv.2.2.2.2.2
    have h2 : segs.length ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 + 1 := hvv.2.2.1
    have h3 : (T.scanMinVisRangeAux 0 0 segs).time ≤ segs.length + n := by
      simpa using hsc.1
    nlinarith only [h1, h2, h3]

end Terrain

end Papers.arxiv_2301_05049
