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

public import Papers.arxiv_2301_05049.Reflection
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Upper Bounds for the Voronoi Visibility Map (Section 2)

This module proves Theorem 1 (`thm:complexity`, `main.tex:370-375`) of Vahideh Keikha and Maria
Saumell, *On Voronoi visibility maps of 1.5D terrains with multiple viewpoints*
(`arXiv:2301.05049`).

## Main results

* `Terrain.vorVisComplexity_le_colVis_add_sq`: first upper bound `k_v ≤ k_c + m^2`.
* `Terrain.vorVisEventsRight_diff_ncard_le`, `Terrain.vorVisEventsLeft_diff_ncard_le`: one-sided
  bisector-event charging bounds `≤ m - 1`.
* `Terrain.vorVisComplexity_le_two_colVis_add`: second upper bound `k_v ≤ 2 k_c + 8 m - 4`.
* `Terrain.theorem_complexity`: Theorem 1 (`thm:complexity`, `main.tex:370-375`),
  `k_v ≤ min (k_c + m^2) (2 k_c + 8 m - 4)`.
-/

public section

namespace Papers.arxiv_2301_05049

namespace Terrain

variable {n : ℕ}

/-! ### Theorem 1, Part 1: `k_v ≤ k_c + m^2` -/

private theorem ncard_biUnion_finset_le {α β : Type*} (S : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ S, (f a).Finite) :
    (⋃ a ∈ S, f a).ncard ≤ ∑ a ∈ S, (f a).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by
      ext x; simp
    rw [h1, Finset.sum_insert ha]
    calc (f a ∪ ⋃ b ∈ s, f b).ncard
        ≤ (f a).ncard + (⋃ b ∈ s, f b).ncard := Set.ncard_union_le _ _
      _ ≤ (f a).ncard + ∑ b ∈ s, (f b).ncard :=
          Nat.add_le_add_left (ih fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)) _

/-- First bound of Theorem 1: `k_v ≤ k_c + m^2`. -/
theorem vorVisComplexity_le_colVis_add_sq (T : Terrain n) (P : Finset (Fin n)) :
    T.vorVisComplexity P ≤ T.colVisComplexity P + P.card ^ 2 := by
  rw [T.vorVisComplexity_eq, T.colVisComplexity_eq]
  set pairs : Finset (Fin n × Fin n) := (P ×ˢ P).filter fun p ↦ p.1 < p.2
  have hcov : T.vertexXs ∪ T.vorVisEvents P ⊆
      (T.vertexXs ∪ T.colVisEvents P) ∪ ⋃ p ∈ pairs, T.visibleBisectorPts p.1 p.2 := by
    intro q hq
    rcases hq with hv | hev
    · exact Or.inl (Or.inl hv)
    · by_cases hc : q ∈ T.colVisEvents P
      · exact Or.inl (Or.inr hc)
      · right
        obtain ⟨i, hi, j, hj, hij, hbis⟩ := T.vorVisEvent_mem_colVis_or_bisector hev hc
        simp only [Set.mem_iUnion]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hlt⟩, hbis⟩
        · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt⟩, ?_⟩
          rw [T.mem_visibleBisectorPts_iff] at hbis ⊢
          rw [AffineSubspace.perpBisector_comm]
          exact ⟨hbis.1, hbis.2.1, hbis.2.2.2, hbis.2.2.1⟩
  have hfin_pairs : ∀ p ∈ pairs, (T.visibleBisectorPts p.1 p.2).Finite := fun p hp ↦
    (T.visibleBisectorPts_finite_and_ncard_le_two (ne_of_lt (Finset.mem_filter.mp hp).2)).1
  have hfin_rhs : ((T.vertexXs ∪ T.colVisEvents P) ∪
      ⋃ p ∈ pairs, T.visibleBisectorPts p.1 p.2).Finite :=
    (T.vertexXs_finite.union (T.colVisEvents_finite P)).union
      (pairs.finite_toSet.biUnion hfin_pairs)
  have h2pairs : 2 * pairs.card ≤ P.card ^ 2 := by
    set pairs' : Finset (Fin n × Fin n) := (P ×ˢ P).filter fun p ↦ p.2 < p.1
    have hcard_eq : pairs'.card = pairs.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro a _ b _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    have hdisj : Disjoint pairs pairs' := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hsub : pairs ∪ pairs' ⊆ P ×ˢ P :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle : (pairs ∪ pairs').card ≤ (P ×ˢ P).card := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_product, ← sq] at hle
    omega
  have hunion_le : (⋃ p ∈ pairs, T.visibleBisectorPts p.1 p.2).ncard ≤ P.card ^ 2 := by
    calc (⋃ p ∈ pairs, T.visibleBisectorPts p.1 p.2).ncard
        ≤ ∑ p ∈ pairs, (T.visibleBisectorPts p.1 p.2).ncard :=
          ncard_biUnion_finset_le pairs (fun p ↦ T.visibleBisectorPts p.1 p.2) hfin_pairs
      _ ≤ ∑ _p ∈ pairs, 2 :=
          Finset.sum_le_sum fun p hp ↦
            (T.visibleBisectorPts_finite_and_ncard_le_two
              (ne_of_lt (Finset.mem_filter.mp hp).2)).2
      _ = pairs.card * 2 := by simp
      _ ≤ P.card ^ 2 := by omega
  calc (T.vertexXs ∪ T.vorVisEvents P).ncard
      ≤ ((T.vertexXs ∪ T.colVisEvents P) ∪ ⋃ p ∈ pairs, T.visibleBisectorPts p.1 p.2).ncard :=
        Set.ncard_le_ncard hcov hfin_rhs
    _ ≤ (T.vertexXs ∪ T.colVisEvents P).ncard +
        (⋃ p ∈ pairs, T.visibleBisectorPts p.1 p.2).ncard := Set.ncard_union_le _ _
    _ ≤ (T.vertexXs ∪ T.colVisEvents P).ncard + P.card ^ 2 := Nat.add_le_add_left hunion_le _

/-! ### Theorem 1, Part 2: One-Sided Charging and Overlay Bound -/

/-- No viewpoint `p ∈ P` can be an event of `VorVis(T, P)` since it is closest on both incident
edges. -/
theorem vertex_not_mem_vorVisEvents (T : Terrain n) {P : Finset (Fin n)} {i : Fin n} (hi : i ∈ P) :
    T.x i ∉ T.vorVisEvents P := by
  intro hev
  rw [T.mem_vorVisEvents_iff, T.isMapEvent_iff] at hev
  have hi_open := T.mem_openDomain_iff.mp hev.1
  have hi_pos : 0 < i.1 := by
    by_contra h0
    have h0' : i = T.firstIdx := by ext; simp [firstIdx_val]; omega
    rw [h0', ← T.xMin_eq] at hi_open
    exact lt_irrefl _ hi_open.1
  have hi_lt : i.1 + 1 < n := by
    by_contra hlt
    have hlast : i = T.lastIdx := by ext; simp [lastIdx_val]; omega
    rw [hlast, ← T.xMax_eq] at hi_open
    exact lt_irrefl _ hi_open.2
  have hprev_lt : T.x ⟨i.1 - 1, by omega⟩ < T.x i :=
    T.x_strictMono (show (⟨i.1 - 1, by omega⟩ : Fin n) < i by simp [Fin.lt_def]; omega)
  have hnext_gt : T.x i < T.x ⟨i.1 + 1, hi_lt⟩ :=
    T.x_strictMono (show i < ⟨i.1 + 1, hi_lt⟩ by simp [Fin.lt_def])
  have hev_dist : ∀ᶠ t in nhds (T.x i), ∀ j ∈ P, j ≠ i →
      dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t) := by
    rw [Filter.eventually_all_finset]
    intro j _
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hji h
    · have h0 : dist (T.vertices i) (T.point (T.x i)) < dist (T.vertices j) (T.point (T.x i)) := by
        rw [T.point_vertex i, dist_self]
        exact dist_pos.mpr fun h ↦ hji (T.x_injective (by
          have h0' := congrArg (fun p : Point2D ↦ p 0) h
          rwa [T.vertex_zero_eq_x, T.vertex_zero_eq_x] at h0'))
      have hc1 : Continuous (fun t ↦ dist (T.vertices i) (T.point t)) :=
        continuous_const.dist T.point_continuous
      have hc2 : Continuous (fun t ↦ dist (T.vertices j) (T.point t)) :=
        continuous_const.dist T.point_continuous
      exact (hc1.continuousAt.eventually_lt hc2.continuousAt h0).mono fun _ h _ ↦ h
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_dist
  set ε := min δ (min (T.x i - T.x ⟨i.1 - 1, by omega⟩) (T.x ⟨i.1 + 1, hi_lt⟩ - T.x i))
  have hε_pos : 0 < ε :=
    lt_min hδ_pos (lt_min (sub_pos.mpr hprev_lt) (sub_pos.mpr hnext_gt))
  obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hne⟩ := hev.2 ε hε_pos
  have hown : ∀ t ∈ Set.Ioo (T.x i - ε) (T.x i + ε), T.vorVisOwner P t = some i := by
    intro t ht
    rw [T.vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
    have hvis : T.Visible (T.x i) t := by
      rcases le_total t (T.x i) with hle | hge
      · have hprev_le : T.x ⟨i.1 - 1, by omega⟩ ≤ t := by
          have : ε ≤ T.x i - T.x ⟨i.1 - 1, by omega⟩ :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          linarith [ht.1]
        have hk : i.1 - 1 + 1 < n := by omega
        have hi_eq : (⟨i.1 - 1 + 1, hk⟩ : Fin n) = i := by ext; simp; omega
        exact T.visible_of_same_edge hk
          ⟨le_of_lt hprev_lt, by rw [hi_eq]⟩ ⟨hprev_le, by rw [hi_eq]; exact hle⟩
      · have hnext_ge : t ≤ T.x ⟨i.1 + 1, hi_lt⟩ := by
          have : ε ≤ T.x ⟨i.1 + 1, hi_lt⟩ - T.x i :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [ht.2]
        exact T.visible_of_same_edge hi_lt ⟨le_rfl, le_of_lt hnext_gt⟩ ⟨hge, hnext_ge⟩
    have hlt_δ : dist t (T.x i) < δ := by
      rw [Real.dist_eq, abs_lt]
      have hεδ : ε ≤ δ := min_le_left _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨hi, hvis, fun j hj hji _ ↦ hδ_ball hlt_δ j hj hji⟩
  have h1 := hown t₁ ⟨ht₁.1, lt_trans ht₁.2 (by linarith)⟩
  have h2 := hown t₂ ⟨lt_trans (by linarith) ht₂.1, ht₂.2⟩
  exact hne (h1.trans h2.symm)

/-- If `T.x j < T.x i < q`, `T.point q ∈ b_{i,j}`, and `p_j` sees `q`, then `p_i` is strictly lower
than `p_j`. -/
private theorem y_lt_of_right_bisector_visible (T : Terrain n) {i j : Fin n} {q : ℝ}
    (hji : T.x j < T.x i) (hiq : T.x i < q)
    (hbis : T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j))
    (hvj : T.Visible (T.x j) q) : T.y i < T.y j := by
  have hsq := (T.point_mem_perpBisector_iff q i j).mp hbis
  have hident : 2 * (T.x i - T.x j) * (q - T.x i) + (T.x i - T.x j) ^ 2 +
      2 * (T.y i - T.y j) * (T.height q - T.y i) + (T.y i - T.y j) ^ 2 = 0 := by linarith
  by_contra hnot
  have hge : T.y j ≤ T.y i := not_lt.mp hnot
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [heq] at hident
    have hdx : 0 < T.x i - T.x j := sub_pos.mpr hji
    have hqdx : 0 < q - T.x i := sub_pos.mpr hiq
    nlinarith
  · have hdx : 0 < T.x i - T.x j := sub_pos.mpr hji
    have hdy : 0 < T.y i - T.y j := sub_pos.mpr hlt
    have hqdx : 0 < q - T.x i := sub_pos.mpr hiq
    have hhq_lt : T.height q < T.y i := by nlinarith
    have hcross := ((T.visible_iff_cross_le (lt_trans hji hiq)).mp hvj).2.2 (T.x i)
      ⟨le_of_lt hji, le_of_lt hiq⟩
    rw [T.height_vertex i, T.height_vertex j] at hcross
    have h1 : (T.height q - T.y j) * (T.x i - T.x j) < (T.y i - T.y j) * (q - T.x j) := by
      nlinarith
    linarith

/-- Characterization of non-`ColVis(T, P_r)` events of `VorVis(T, P_r)`. -/
private theorem vorVisEventRight_diff_exists_pair (T : Terrain n) {P : Finset (Fin n)} {q : ℝ}
    (hq : q ∈ T.vorVisEventsRight P) (hnot : q ∉ T.colVisEventsRight P) :
    ∃ δ > 0, ∃ V : Finset (Fin n),
      (∀ t ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ), T.visibleFinsetRight P t = V) ∧
      ∃ i ∈ V, ∃ j ∈ V,
        T.x j < T.x i ∧ T.x i < q ∧ T.y i < T.y j ∧
        T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) ∧
        T.Visible (T.x i) q ∧ T.Visible (T.x j) q ∧
        ∀ k ∈ V, dist (T.vertices i) (T.point q) ≤ dist (T.vertices k) (T.point q) := by
  rw [T.mem_vorVisEventsRight_iff, T.isMapEvent_iff] at hq
  have hq_open := T.mem_openDomain_iff.mp hq.1
  have hcol_const : ∃ δ > 0, ∀ t₁ ∈ Set.Ioo (q - δ) q, ∀ t₂ ∈ Set.Ioo q (q + δ),
      T.visibleFinsetRight P t₁ = T.visibleFinsetRight P t₂ := by
    by_contra hno
    push Not at hno
    apply hnot
    rw [T.mem_colVisEventsRight_iff, T.isMapEvent_iff]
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
  set V := T.visibleFinsetRight P (q - δ / 2)
  have hV_all : ∀ t ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ), T.visibleFinsetRight P t = V := by
    have htR : q + δ / 2 ∈ Set.Ioo q (q + δ) := ⟨by linarith, by linarith⟩
    have htL : q - δ / 2 ∈ Set.Ioo (q - δ) q := ⟨by linarith, by linarith⟩
    have hLR : T.visibleFinsetRight P (q - δ / 2) = T.visibleFinsetRight P (q + δ / 2) :=
      hconst _ htL _ htR
    rintro t (ht1 | ht2)
    · exact (hconst t ht1 (q + δ / 2) htR).trans hLR.symm
    · exact (hconst (q - δ / 2) htL t ht2).symm
  have hstep : ∀ k : ℕ, ∃ t₁ ∈ Set.Ioo (q - min δ (1 / ((k : ℝ) + 1))) q,
      ∃ t₂ ∈ Set.Ioo q (q + min δ (1 / ((k : ℝ) + 1))),
        t₁ ∈ T.domain ∧ t₂ ∈ T.domain ∧
          T.vorVisOwnerRight P t₁ ≠ T.vorVisOwnerRight P t₂ := fun k ↦
    hq.2 (min δ (1 / ((k : ℝ) + 1))) (lt_min hδ (by positivity))
  choose t₁ ht₁ t₂ ht₂ hd₁ hd₂ hne using hstep
  have ht1_V : ∀ k, T.visibleFinsetRight P (t₁ k) = V := fun k ↦
    hV_all (t₁ k) (Or.inl ⟨by linarith [(ht₁ k).1, min_le_left δ (1 / ((k : ℝ) + 1))], (ht₁ k).2⟩)
  have ht2_V : ∀ k, T.visibleFinsetRight P (t₂ k) = V := fun k ↦
    hV_all (t₂ k) (Or.inr ⟨(ht₂ k).1, by linarith [(ht₂ k).2, min_le_left δ (1 / ((k : ℝ) + 1))]⟩)
  have hV_nonempty : V.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnone : ∀ t, T.visibleFinsetRight P t = ∅ → T.vorVisOwnerRight P t = none := by
      intro t hvt
      by_contra hsome
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hsome
      have hmem := (T.mem_voronoiViewshedRight_iff).mp ((T.vorVisOwnerRight_eq_some_iff).mp hi)
      have : i ∈ T.visibleFinsetRight P t := mem_visibleFinsetRight.mpr ⟨hmem.1, hmem.2.1⟩
      rw [hvt] at this
      exact Finset.notMem_empty i this
    exact hne 0 ((hnone _ (by rw [ht1_V 0, hemp])).trans (hnone _ (by rw [ht2_V 0, hemp])).symm)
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
  have hq_vis : ∀ a ∈ V, T.Visible (T.x a) q := by
    intro a ha
    rw [← T.mem_viewshed_iff]
    apply (T.isClosed_viewshed a).mem_of_tendsto ht1_tendsto
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hk : a ∈ T.visibleFinsetRight P (t₁ k) := by rw [ht1_V k]; exact ha
    exact T.mem_viewshed_iff.mpr (T.visibleRight_iff.mp (mem_visibleFinsetRight.mp hk).2).2
  have hq_lt : ∀ a ∈ V, T.x a < q := by
    intro a ha
    have h0 : a ∈ T.visibleFinsetRight P (t₁ 0) := by rw [ht1_V 0]; exact ha
    exact lt_of_le_of_lt (T.visibleRight_iff.mp (mem_visibleFinsetRight.mp h0).2).1 (ht₁ 0).2
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    V.exists_min_image (fun a ↦ dist (T.vertices a) (T.point q)) hV_nonempty
  by_cases hex2 : ∃ b ∈ V, b ≠ i₀ ∧
      dist (T.vertices b) (T.point q) = dist (T.vertices i₀) (T.point q)
  · obtain ⟨b, hbV, hbi, hdist_eq⟩ := hex2
    rcases lt_or_gt_of_ne hbi with hlt | hgt
    · have hbis : T.point q ∈ AffineSubspace.perpBisector (T.vertices i₀) (T.vertices b) := by
        rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm (T.point q),
          dist_comm (T.point q), hdist_eq]
      have hy : T.y i₀ < T.y b :=
        T.y_lt_of_right_bisector_visible (T.x_strictMono hlt) (hq_lt i₀ hi₀_mem) hbis (hq_vis b hbV)
      exact ⟨δ, hδ, V, hV_all, i₀, hi₀_mem, b, hbV, T.x_strictMono hlt, hq_lt i₀ hi₀_mem, hy,
        hbis, hq_vis i₀ hi₀_mem, hq_vis b hbV, hi₀_min⟩
    · have hbis : T.point q ∈ AffineSubspace.perpBisector (T.vertices b) (T.vertices i₀) := by
        rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm (T.point q),
          dist_comm (T.point q), hdist_eq]
      have hy : T.y b < T.y i₀ :=
        T.y_lt_of_right_bisector_visible (T.x_strictMono hgt) (hq_lt b hbV) hbis (hq_vis i₀ hi₀_mem)
      exact ⟨δ, hδ, V, hV_all, b, hbV, i₀, hi₀_mem, T.x_strictMono hgt, hq_lt b hbV, hy,
        hbis, hq_vis b hbV, hq_vis i₀ hi₀_mem, fun k hk ↦ hdist_eq.symm ▸ hi₀_min k hk⟩
  · exfalso
    push Not at hex2
    have hstrict : ∀ b ∈ V, b ≠ i₀ →
        dist (T.vertices i₀) (T.point q) < dist (T.vertices b) (T.point q) := fun b hb hne ↦
      lt_of_le_of_ne (hi₀_min b hb) (Ne.symm (hex2 b hb hne))
    have hall_left : ∀ᶠ k in Filter.atTop, ∀ b ∈ V, b ≠ i₀ →
        dist (T.vertices i₀) (T.point (t₁ k)) < dist (T.vertices b) (T.point (t₁ k)) :=
      (Filter.eventually_all_finset V).mpr fun b hb ↦ by
        by_cases hbi : b = i₀
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hbi h
        · have hc1 : Filter.Tendsto (fun k ↦ dist (T.vertices i₀) (T.point (t₁ k))) Filter.atTop
              (nhds (dist (T.vertices i₀) (T.point q))) :=
            (continuous_const.dist T.point_continuous).continuousAt.tendsto.comp ht1_tendsto
          have hc2 : Filter.Tendsto (fun k ↦ dist (T.vertices b) (T.point (t₁ k))) Filter.atTop
              (nhds (dist (T.vertices b) (T.point q))) :=
            (continuous_const.dist T.point_continuous).continuousAt.tendsto.comp ht1_tendsto
          exact (hc1.eventually_lt hc2 (hstrict b hb hbi)).mono fun _ h _ ↦ h
    have hall_right : ∀ᶠ k in Filter.atTop, ∀ b ∈ V, b ≠ i₀ →
        dist (T.vertices i₀) (T.point (t₂ k)) < dist (T.vertices b) (T.point (t₂ k)) :=
      (Filter.eventually_all_finset V).mpr fun b hb ↦ by
        by_cases hbi : b = i₀
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hbi h
        · have hc1 : Filter.Tendsto (fun k ↦ dist (T.vertices i₀) (T.point (t₂ k))) Filter.atTop
              (nhds (dist (T.vertices i₀) (T.point q))) :=
            (continuous_const.dist T.point_continuous).continuousAt.tendsto.comp ht2_tendsto
          have hc2 : Filter.Tendsto (fun k ↦ dist (T.vertices b) (T.point (t₂ k))) Filter.atTop
              (nhds (dist (T.vertices b) (T.point q))) :=
            (continuous_const.dist T.point_continuous).continuousAt.tendsto.comp ht2_tendsto
          exact (hc1.eventually_lt hc2 (hstrict b hb hbi)).mono fun _ h _ ↦ h
    obtain ⟨k, hkL, hkR⟩ := (hall_left.and hall_right).exists
    have ho1 : T.vorVisOwnerRight P (t₁ k) = some i₀ := by
      rw [vorVisOwnerRight_eq_some_iff, T.mem_voronoiViewshedRight_iff]
      have hi_tk : i₀ ∈ T.visibleFinsetRight P (t₁ k) := by rw [ht1_V k]; exact hi₀_mem
      refine ⟨(mem_visibleFinsetRight.mp hi_tk).1, (mem_visibleFinsetRight.mp hi_tk).2,
        fun b hbP hbi hbv ↦ hkL b (by rw [← ht1_V k]; exact mem_visibleFinsetRight.mpr ⟨hbP, hbv⟩)
          hbi⟩
    have ho2 : T.vorVisOwnerRight P (t₂ k) = some i₀ := by
      rw [vorVisOwnerRight_eq_some_iff, T.mem_voronoiViewshedRight_iff]
      have hi_tk : i₀ ∈ T.visibleFinsetRight P (t₂ k) := by rw [ht2_V k]; exact hi₀_mem
      refine ⟨(mem_visibleFinsetRight.mp hi_tk).1, (mem_visibleFinsetRight.mp hi_tk).2,
        fun b hbP hbi hbv ↦ hkR b (by rw [← ht2_V k]; exact mem_visibleFinsetRight.mpr ⟨hbP, hbv⟩)
          hbi⟩
    exact hne k (ho1.trans ho2.symm)

/-- Charging bound for `VorVis(T, P_r)`: there are at most `m - 1` bisector events outside
`ColVis(T, P_r)` (proof of Theorem 1, `main.tex:390`). -/
theorem vorVisEventsRight_diff_ncard_le (T : Terrain n) (P : Finset (Fin n)) :
    (T.vorVisEventsRight P \ T.colVisEventsRight P).Finite ∧
      (T.vorVisEventsRight P \ T.colVisEventsRight P).ncard ≤ P.card - 1 := by
  set B := T.vorVisEventsRight P \ T.colVisEventsRight P
  by_cases hP : P.Nonempty
  · have hex : ∀ q : B, ∃ δ > 0, ∃ V : Finset (Fin n),
        (∀ t ∈ Set.Ioo (q.1 - δ) q.1 ∪ Set.Ioo q.1 (q.1 + δ), T.visibleFinsetRight P t = V) ∧
        ∃ i ∈ V, ∃ j ∈ V,
          T.x j < T.x i ∧ T.x i < q.1 ∧ T.y i < T.y j ∧
          T.point q.1 ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) ∧
          T.Visible (T.x i) q.1 ∧ T.Visible (T.x j) q.1 ∧
          ∀ k ∈ V, dist (T.vertices i) (T.point q.1) ≤ dist (T.vertices k) (T.point q.1) :=
      fun q ↦ T.vorVisEventRight_diff_exists_pair q.2.1 q.2.2
    choose δ hδ V hV i hiV j hjV hji hiq hy hbis hvi hvj hmin using hex
    have hi_mem : ∀ q : B, i q ∈ P.erase (P.min' hP) := by
      intro q
      have hiP : i q ∈ P := by
        have hmem : i q ∈ T.visibleFinsetRight P (q.1 - δ q / 2) := by
          rw [hV q _ (Or.inl ⟨by linarith [hδ q], by linarith [hδ q]⟩)]; exact hiV q
        exact (mem_visibleFinsetRight.mp hmem).1
      have hjP : j q ∈ P := by
        have hmem : j q ∈ T.visibleFinsetRight P (q.1 - δ q / 2) := by
          rw [hV q _ (Or.inl ⟨by linarith [hδ q], by linarith [hδ q]⟩)]; exact hjV q
        exact (mem_visibleFinsetRight.mp hmem).1
      have hne_min : i q ≠ P.min' hP := by
        intro heq
        have hle : P.min' hP ≤ j q := Finset.min'_le P (j q) hjP
        have hlt : j q < i q := T.x_lt_x_iff.mp (hji q)
        rw [heq] at hlt
        exact not_lt_of_ge hle hlt
      exact Finset.mem_erase.mpr ⟨hne_min, hiP⟩
    have hinj : Function.Injective i := by
      intro q₁ q₂ heq
      by_contra hne
      have hneq_val : q₁.1 ≠ q₂.1 := fun h ↦ hne (Subtype.ext h)
      suffices hno : ∀ a b : B, a.1 < b.1 → i a = i b → False by
        rcases lt_or_gt_of_ne hneq_val with hlt | hgt
        · exact hno q₁ q₂ hlt heq
        · exact hno q₂ q₁ hgt heq.symm
      intro a b hab hi_eq
      let t : ℝ := b.1 - min (δ b) (b.1 - a.1) / 2
      have hmin_pos : 0 < min (δ b) (b.1 - a.1) := lt_min (hδ b) (sub_pos.mpr hab)
      have hle1 : min (δ b) (b.1 - a.1) ≤ δ b := min_le_left _ _
      have hle2 : min (δ b) (b.1 - a.1) ≤ b.1 - a.1 := min_le_right _ _
      have ht_mem : t ∈ Set.Ioo (b.1 - δ b) b.1 :=
        ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      have ha_lt_t : a.1 < t := by dsimp only [t]; linarith
      have hi_vis_t : T.Visible (T.x (i a)) t := by
        have h1 : i b ∈ T.visibleFinsetRight P t := by rw [hV b t (Or.inl ht_mem)]; exact hiV b
        rw [← hi_eq] at h1
        exact (T.visibleRight_iff.mp (mem_visibleFinsetRight.mp h1).2).2
      have hj_vis_t : T.Visible (T.x (j a)) t :=
        T.lemma_order_claim (hji a) (hiq a) ha_lt_t (hvj a) hi_vis_t
      have hjP : j a ∈ P := by
        have h1 : j a ∈ T.visibleFinsetRight P (a.1 - δ a / 2) := by
          rw [hV a _ (Or.inl ⟨by linarith [hδ a], by linarith [hδ a]⟩)]; exact hjV a
        exact (mem_visibleFinsetRight.mp h1).1
      have hj_in_Vb : j a ∈ V b := by
        rw [← hV b t (Or.inl ht_mem), mem_visibleFinsetRight, T.visibleRight_iff]
        exact ⟨hjP, le_of_lt (lt_trans (lt_trans (hji a) (hiq a)) ha_lt_t), hj_vis_t⟩
      have hdist_lt : dist (T.point b.1) (T.vertices (j a)) <
          dist (T.point b.1) (T.vertices (i a)) :=
        T.lemma_key_right (hy a) (hbis a) (hiq a) hab (hi_eq ▸ hvi b)
      have hdist_le := hmin b (j a) hj_in_Vb
      rw [← hi_eq, dist_comm (T.vertices (i a)), dist_comm (T.vertices (j a))] at hdist_le
      linarith
    have hfin : B.Finite := Set.finite_coe_iff.mp (Finite.of_injective i hinj)
    refine ⟨hfin, ?_⟩
    classical
    rw [Set.ncard_eq_toFinset_card B hfin]
    have hcard : hfin.toFinset.card ≤ (P.erase (P.min' hP)).card := by
      refine Finset.card_le_card_of_injOn
        (fun q ↦ if h : q ∈ B then i ⟨q, h⟩ else P.min' hP) ?_ ?_
      · intro q hq
        have hqB : q ∈ B := hfin.mem_toFinset.mp hq
        simp only [hqB, ↓reduceDIte, Finset.mem_coe]
        exact hi_mem ⟨q, hqB⟩
      · intro a ha b hb heq
        have haB : a ∈ B := hfin.mem_toFinset.mp ha
        have hbB : b ∈ B := hfin.mem_toFinset.mp hb
        simp only [haB, hbB, ↓reduceDIte] at heq
        exact congrArg Subtype.val (hinj heq)
    rwa [Finset.card_erase_of_mem (Finset.min'_mem P hP)] at hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    subst hP
    have hemp : B = ∅ := by
      ext q
      simp only [B, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hq _
      rw [T.mem_vorVisEventsRight_iff, T.isMapEvent_iff] at hq
      obtain ⟨t₁, _, t₂, _, _, _, hne⟩ := hq.2 1 zero_lt_one
      have hnone : ∀ t, T.vorVisOwnerRight ∅ t = none := by
        intro t; by_contra hs
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hs
        exact Finset.notMem_empty i ((T.mem_voronoiViewshedRight_iff.mp
          (T.vorVisOwnerRight_eq_some_iff.mp hi)).1)
      exact hne ((hnone t₁).trans (hnone t₂).symm)
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩

/-- Symmetric charging bound for `VorVis(T, P_ℓ)`: at most `m - 1` bisector events outside
`ColVis(T, P_ℓ)`. -/
theorem vorVisEventsLeft_diff_ncard_le (T : Terrain n) (P : Finset (Fin n)) :
    (T.vorVisEventsLeft P \ T.colVisEventsLeft P).Finite ∧
      (T.vorVisEventsLeft P \ T.colVisEventsLeft P).ncard ≤ P.card - 1 := by
  have himg : (fun q : ℝ ↦ -q) '' (T.vorVisEventsLeft P \ T.colVisEventsLeft P) =
      T.reflect.vorVisEventsRight (P.image Fin.rev) \
        T.reflect.colVisEventsRight (P.image Fin.rev) := by
    ext x
    simp only [Set.mem_image, Set.mem_sdiff, T.mem_vorVisEventsLeft_iff_reflect,
      T.mem_colVisEventsLeft_iff_reflect]
    exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hx ↦ ⟨-x, by simpa using hx, neg_neg x⟩⟩
  have hR := T.reflect.vorVisEventsRight_diff_ncard_le (P.image Fin.rev)
  rw [Finset.card_image_of_injective P Fin.rev_injective, ← himg] at hR
  refine ⟨hR.1.of_finite_image neg_injective.injOn, ?_⟩
  rw [Set.ncard_image_of_injective _ neg_injective] at hR
  exact hR.2

theorem vorVisEventsRight_finite (T : Terrain n) (P : Finset (Fin n)) :
    (T.vorVisEventsRight P).Finite := by
  have hsub : T.vorVisEventsRight P ⊆
      T.colVisEventsRight P ∪ (T.vorVisEventsRight P \ T.colVisEventsRight P) := by
    intro q hq; by_cases h : q ∈ T.colVisEventsRight P <;> [exact Or.inl h; exact Or.inr ⟨hq, h⟩]
  exact ((T.colVisEventsRight_finite P).union (T.vorVisEventsRight_diff_ncard_le P).1).subset hsub

theorem vorVisEventsLeft_finite (T : Terrain n) (P : Finset (Fin n)) :
    (T.vorVisEventsLeft P).Finite := by
  have hsub : T.vorVisEventsLeft P ⊆
      T.colVisEventsLeft P ∪ (T.vorVisEventsLeft P \ T.colVisEventsLeft P) := by
    intro q hq; by_cases h : q ∈ T.colVisEventsLeft P <;> [exact Or.inl h; exact Or.inr ⟨hq, h⟩]
  exact ((T.colVisEventsLeft_finite P).union (T.vorVisEventsLeft_diff_ncard_le P).1).subset hsub

/-- On an open interval `(a, b) ⊆ T.openDomain` disjoint from the event set of a map `f`, there is
a single constant `c` such that `f` equals `c` on a punctured neighborhood of every point of
`(a, b)`. -/
private theorem punctured_const_of_disjoint_events {α : Type*} (T : Terrain n) (f : ℝ → α)
    {a b : ℝ} (hab : Set.Ioo a b ⊆ T.openDomain)
    (hdisj : ∀ q ∈ Set.Ioo a b, ¬ T.IsMapEvent f q) :
    ∃ c : α, ∀ q ∈ Set.Ioo a b, ∃ ε > 0,
      ∀ t ∈ Set.Ioo (q - ε) q ∪ Set.Ioo q (q + ε), f t = c := by
  by_cases hne : (Set.Ioo a b).Nonempty
  · have hloc : ∀ q : Set.Ioo a b, ∃ ε > 0, q.1 - ε ≥ a ∧ q.1 + ε ≤ b ∧
        ∀ t₁ ∈ Set.Ioo (q.1 - ε) q.1, ∀ t₂ ∈ Set.Ioo q.1 (q.1 + ε), f t₁ = f t₂ := by
      intro q
      have hnot := hdisj q.1 q.2
      rw [T.isMapEvent_iff] at hnot
      push Not at hnot
      obtain ⟨ε₀, hε₀, heq⟩ := hnot (hab q.2)
      set ε := min ε₀ (min (q.1 - a) (b - q.1))
      have hε : 0 < ε := lt_min hε₀ (lt_min (sub_pos.mpr q.2.1) (sub_pos.mpr q.2.2))
      have hle0 : ε ≤ ε₀ := min_le_left _ _
      have hle1 : ε ≤ q.1 - a := le_trans (min_le_right _ _) (min_le_left _ _)
      have hle2 : ε ≤ b - q.1 := le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨ε, hε, by linarith, by linarith, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have hd1 : t₁ ∈ T.domain := T.openDomain_subset_domain
        (hab ⟨by linarith [ht₁.1], lt_trans ht₁.2 q.2.2⟩)
      have hd2 : t₂ ∈ T.domain := T.openDomain_subset_domain
        (hab ⟨lt_trans q.2.1 ht₂.1, by linarith [ht₂.2]⟩)
      exact heq t₁ ⟨by linarith [ht₁.1], ht₁.2⟩ t₂ ⟨ht₂.1, by linarith [ht₂.2]⟩ hd1 hd2
    choose ε hε ha_le hb_le heq using hloc
    let g : Set.Ioo a b → α := fun q ↦ f (q.1 + ε q / 2)
    have hfg : ∀ q : Set.Ioo a b,
        ∀ t ∈ Set.Ioo (q.1 - ε q) q.1 ∪ Set.Ioo q.1 (q.1 + ε q), f t = g q := by
      intro q t ht
      have hR : q.1 + ε q / 2 ∈ Set.Ioo q.1 (q.1 + ε q) := ⟨by linarith [hε q], by linarith [hε q]⟩
      have hL : q.1 - ε q / 2 ∈ Set.Ioo (q.1 - ε q) q.1 := ⟨by linarith [hε q], by linarith [hε q]⟩
      rcases ht with htL | htR
      · exact heq q t htL _ hR
      · exact (heq q _ hL t htR).symm.trans (heq q _ hL _ hR)
    have hloc_const : ∀ q : Set.Ioo a b, ∀ p : Set.Ioo a b,
        |p.1 - q.1| < ε q → g p = g q := by
      intro q p hpq
      set lo := max (q.1 - ε q) (p.1 - ε p)
      set hi := min (q.1 + ε q) (p.1 + ε p)
      have hlo_lt_hi : lo < hi := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        have h1 : q.1 - ε q < p.1 := by linarith [(abs_lt.mp hpq).1]
        have h2 : p.1 < q.1 + ε q := by linarith [(abs_lt.mp hpq).2]
        exact ⟨⟨by linarith [hε q], by linarith [hε p]⟩,
          ⟨by linarith [hε p], by linarith [hε p]⟩⟩
      have hex_t : ∃ t ∈ Set.Ioo lo hi, t ≠ q.1 ∧ t ≠ p.1 := by
        let t₁ : ℝ := (3 * lo + hi) / 4
        let t₂ : ℝ := (lo + hi) / 2
        let t₃ : ℝ := (lo + 3 * hi) / 4
        have h1 : t₁ ∈ Set.Ioo lo hi := ⟨by dsimp only [t₁]; linarith, by dsimp only [t₁]; linarith⟩
        have h2 : t₂ ∈ Set.Ioo lo hi := ⟨by dsimp only [t₂]; linarith, by dsimp only [t₂]; linarith⟩
        have h3 : t₃ ∈ Set.Ioo lo hi := ⟨by dsimp only [t₃]; linarith, by dsimp only [t₃]; linarith⟩
        have h12 : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
        have h23 : t₂ < t₃ := by dsimp only [t₂, t₃]; linarith
        by_cases c1 : t₁ ≠ q.1 ∧ t₁ ≠ p.1
        · exact ⟨t₁, h1, c1⟩
        · by_cases c2 : t₂ ≠ q.1 ∧ t₂ ≠ p.1
          · exact ⟨t₂, h2, c2⟩
          · refine ⟨t₃, h3, ?_, ?_⟩ <;> intro h
            · by_cases h1q : t₁ = q.1
              · linarith
              · have h1p : t₁ = p.1 := by tauto
                by_cases h2q : t₂ = q.1
                · linarith
                · have h2p : t₂ = p.1 := by tauto
                  linarith
            · by_cases h1p : t₁ = p.1
              · linarith
              · have h1q : t₁ = q.1 := by tauto
                by_cases h2p : t₂ = p.1
                · linarith
                · have h2q : t₂ = q.1 := by tauto
                  linarith
      obtain ⟨t, ht, htq, htp⟩ := hex_t
      have ht_in_q : t ∈ Set.Ioo (q.1 - ε q) q.1 ∪ Set.Ioo q.1 (q.1 + ε q) := by
        rcases lt_or_gt_of_ne htq with hlt | hgt
        · exact Or.inl ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, hlt⟩
        · exact Or.inr ⟨hgt, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have ht_in_p : t ∈ Set.Ioo (p.1 - ε p) p.1 ∪ Set.Ioo p.1 (p.1 + ε p) := by
        rcases lt_or_gt_of_ne htp with hlt | hgt
        · exact Or.inl ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, hlt⟩
        · exact Or.inr ⟨hgt, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      exact (hfg p t ht_in_p).symm.trans (hfg q t ht_in_q)
    obtain ⟨q₀, hq₀⟩ := hne
    set c := g ⟨q₀, hq₀⟩
    have hconst_g : ∀ q : Set.Ioo a b, g q = c := by
      have hopen : IsOpen {q : Set.Ioo a b | g q = c} := by
        rw [Metric.isOpen_iff]
        intro q hq
        refine ⟨ε q, hε q, fun p hp ↦ ?_⟩
        have habs : |p.1 - q.1| < ε q := by simpa [Subtype.dist_eq, Real.dist_eq] using hp
        exact (hloc_const q p habs).trans hq
      have hopen' : IsOpen {q : Set.Ioo a b | g q ≠ c} := by
        rw [Metric.isOpen_iff]
        intro q hq
        refine ⟨ε q, hε q, fun p hp ↦ ?_⟩
        have habs : |p.1 - q.1| < ε q := by simpa [Subtype.dist_eq, Real.dist_eq] using hp
        change g p ≠ c
        rwa [hloc_const q p habs]
      have hclopen : IsClopen {q : Set.Ioo a b | g q = c} :=
        ⟨isOpen_compl_iff.mp hopen', hopen⟩
      have hne_s : ({q : Set.Ioo a b | g q = c}).Nonempty := ⟨⟨q₀, hq₀⟩, rfl⟩
      have huniv : {q : Set.Ioo a b | g q = c} = Set.univ := by
        have : ConnectedSpace (Set.Ioo a b) :=
          Subtype.connectedSpace ⟨⟨q₀, hq₀⟩, isPreconnected_Ioo⟩
        exact IsClopen.eq_univ hclopen hne_s
      intro q
      exact (Set.ext_iff.mp huniv q).mpr trivial
    refine ⟨c, fun q hq ↦ ⟨ε ⟨q, hq⟩, hε ⟨q, hq⟩, fun t ht ↦ ?_⟩⟩
    exact (hfg ⟨q, hq⟩ t ht).trans (hconst_g ⟨q, hq⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨f 0, fun q hq ↦ absurd (hne ▸ hq) (Set.notMem_empty q)⟩

/-- On any open interval `(a, b) ⊆ T.openDomain` disjoint from
`vorVisEventsRight P ∪ vorVisEventsLeft P`, under `NoEdgeOnBisector`:
(1) every point `q ∈ (a, b) ∩ vorVisEvents P` lies strictly between two viewpoints `i, j ∈ P`
(`T.x i ≤ a < q < b ≤ T.x j`), and
(2) `(a, b) ∩ vorVisEvents P` is a subsingleton. -/
private theorem inter_vorVisEvents_subsingleton_of_disjoint (T : Terrain n) {P : Finset (Fin n)}
    (hnb : T.NoEdgeOnBisector P) {a b : ℝ} (hab : Set.Ioo a b ⊆ T.openDomain)
    (hdisj : ∀ q ∈ Set.Ioo a b, q ∉ T.vorVisEventsRight P ∧ q ∉ T.vorVisEventsLeft P) :
    (∀ q ∈ Set.Ioo a b, q ∈ T.vorVisEvents P →
      ∃ i ∈ P, ∃ j ∈ P, T.x i ≤ a ∧ b ≤ T.x j) ∧
    (Set.Ioo a b ∩ T.vorVisEvents P).Subsingleton := by
  obtain ⟨cR, hcR⟩ := punctured_const_of_disjoint_events T (T.vorVisOwnerRight P) hab
    (fun q hq h ↦ (hdisj q hq).1 (T.mem_vorVisEventsRight_iff.mpr h))
  obtain ⟨cL, hcL⟩ := punctured_const_of_disjoint_events T (T.vorVisOwnerLeft P) hab
    (fun q hq h ↦ (hdisj q hq).2 (T.mem_vorVisEventsLeft_iff.mpr h))
  set Z := {t ∈ T.domain | ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧
    T.point t ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j)}
  have hZ_fin : Z.Finite := T.allBisectorPts_finite hnb
  have hnotZ_ownerR : ∀ {t}, t ∈ T.domain → t ∉ Z → T.vorVisOwnerRight P t = none →
      T.visibleFinsetRight P t = ∅ := by
    intro t ht htz hnone
    by_contra hne
    obtain ⟨i, hi_mem, hi_min⟩ :=
      (T.visibleFinsetRight P t).exists_min_image (fun k ↦ dist (T.vertices k) (T.point t))
        (Finset.nonempty_iff_ne_empty.mpr hne)
    have hsome : T.vorVisOwnerRight P t = some i := by
      rw [T.vorVisOwnerRight_eq_some_iff, T.mem_voronoiViewshedRight_iff]
      refine ⟨(mem_visibleFinsetRight.mp hi_mem).1, (mem_visibleFinsetRight.mp hi_mem).2,
        fun j hjP hji hjv ↦ ?_⟩
      have hj_mem : j ∈ T.visibleFinsetRight P t := mem_visibleFinsetRight.mpr ⟨hjP, hjv⟩
      refine lt_of_le_of_ne (hi_min j hj_mem) fun heq ↦ htz ⟨ht, i,
        (mem_visibleFinsetRight.mp hi_mem).1, j, hjP, Ne.symm hji, ?_⟩
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm (T.point t),
        dist_comm (T.point t), heq]
    rw [hnone] at hsome
    cases hsome
  have hnotZ_ownerL : ∀ {t}, t ∈ T.domain → t ∉ Z → T.vorVisOwnerLeft P t = none →
      T.visibleFinsetLeft P t = ∅ := by
    intro t ht htz hnone
    by_contra hne
    obtain ⟨i, hi_mem, hi_min⟩ :=
      (T.visibleFinsetLeft P t).exists_min_image (fun k ↦ dist (T.vertices k) (T.point t))
        (Finset.nonempty_iff_ne_empty.mpr hne)
    have hsome : T.vorVisOwnerLeft P t = some i := by
      rw [T.vorVisOwnerLeft_eq_some_iff, T.mem_voronoiViewshedLeft_iff]
      refine ⟨(mem_visibleFinsetLeft.mp hi_mem).1, (mem_visibleFinsetLeft.mp hi_mem).2,
        fun j hjP hji hjv ↦ ?_⟩
      have hj_mem : j ∈ T.visibleFinsetLeft P t := mem_visibleFinsetLeft.mpr ⟨hjP, hjv⟩
      refine lt_of_le_of_ne (hi_min j hj_mem) fun heq ↦ htz ⟨ht, i,
        (mem_visibleFinsetLeft.mp hi_mem).1, j, hjP, Ne.symm hji, ?_⟩
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm (T.point t),
        dist_comm (T.point t), heq]
    rw [hnone] at hsome
    cases hsome
  have havoidZ : ∀ q ∈ Set.Ioo a b, ∃ δ > 0,
      Set.Ioo (q - δ) (q + δ) ⊆ Set.Ioo a b ∧
      ∀ t ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ),
        t ∉ Z ∧ T.vorVisOwnerRight P t = cR ∧ T.vorVisOwnerLeft P t = cL := by
    intro q hq
    obtain ⟨εR, hεR, hR⟩ := hcR q hq
    obtain ⟨εL, hεL, hL⟩ := hcL q hq
    set Z' := hZ_fin.toFinset.erase q
    have hδZ : ∃ δZ > 0, ∀ z ∈ Z', δZ ≤ |z - q| := by
      by_cases hne : Z'.Nonempty
      · refine ⟨Z'.inf' hne fun z ↦ |z - q|, ?_, fun z hz ↦ Finset.inf'_le _ hz⟩
        change 0 < Z'.inf' hne fun z ↦ |z - q|
        rw [Finset.lt_inf'_iff hne]
        intro z hz
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1)
      · exact ⟨1, zero_lt_one, fun z hz ↦ absurd ⟨z, hz⟩ hne⟩
    obtain ⟨δZ, hδZ, hZge⟩ := hδZ
    set δ := min (min εR εL) (min δZ (min (q - a) (b - q)))
    have hδ : 0 < δ := lt_min (lt_min hεR hεL)
      (lt_min hδZ (lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2)))
    have hδ1 : δ ≤ εR := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ2 : δ ≤ εL := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ3 : δ ≤ δZ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ4 : δ ≤ q - a :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ5 : δ ≤ b - q :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨δ, hδ, fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht ↦ ?_⟩
    have htR : t ∈ Set.Ioo (q - εR) q ∪ Set.Ioo q (q + εR) := ht.imp
      (fun h ↦ ⟨by linarith [h.1], h.2⟩) (fun h ↦ ⟨h.1, by linarith [h.2]⟩)
    have htL : t ∈ Set.Ioo (q - εL) q ∪ Set.Ioo q (q + εL) := ht.imp
      (fun h ↦ ⟨by linarith [h.1], h.2⟩) (fun h ↦ ⟨h.1, by linarith [h.2]⟩)
    have ht_notZ : t ∉ Z := by
      intro htZ
      have ht_ne : t ≠ q := by rcases ht with h | h <;> linarith [h.1, h.2]
      have ht_mem : t ∈ Z' := Finset.mem_erase.mpr ⟨ht_ne, hZ_fin.mem_toFinset.mpr htZ⟩
      have hge := hZge t ht_mem
      rcases ht with h | h
      · rw [abs_of_neg (sub_neg.mpr h.2)] at hge; linarith [h.1]
      · rw [abs_of_pos (sub_pos.mpr h.1)] at hge; linarith [h.2]
    exact ⟨ht_notZ, hR t htR, hL t htL⟩
  cases cR with
  | none =>
    have hno : ∀ q ∈ Set.Ioo a b, q ∉ T.vorVisEvents P := by
      intro q hq hev
      obtain ⟨δ, hδ, _, hpt⟩ := havoidZ q hq
      rw [T.mem_vorVisEvents_iff, T.isMapEvent_iff] at hev
      obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hne⟩ := hev.2 δ hδ
      have hown : ∀ t ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ), t ∈ T.domain →
          T.vorVisOwner P t = cL := by
        intro t ht hdt
        obtain ⟨htZ, htR, htL⟩ := hpt t ht
        have hVR := hnotZ_ownerR hdt htZ htR
        cases cL with
        | none =>
          have hVL := hnotZ_ownerL hdt htZ htL
          by_contra hs
          obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hs
          have hm := T.mem_voronoiViewshed_iff.mp (T.vorVisOwner_eq_some_iff.mp hi)
          rcases le_total (T.x i) t with hle | hge
          · have : i ∈ T.visibleFinsetRight P t :=
              mem_visibleFinsetRight.mpr ⟨hm.1, T.visibleRight_iff.mpr ⟨hle, hm.2.1⟩⟩
            rw [hVR] at this; exact Finset.notMem_empty i this
          · have : i ∈ T.visibleFinsetLeft P t :=
              mem_visibleFinsetLeft.mpr ⟨hm.1, T.visibleLeft_iff.mpr ⟨hge, hm.2.1⟩⟩
            rw [hVL] at this; exact Finset.notMem_empty i this
        | some j =>
          rw [T.vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
          have hj := T.mem_voronoiViewshedLeft_iff.mp (T.vorVisOwnerLeft_eq_some_iff.mp htL)
          refine ⟨hj.1, (T.visibleLeft_iff.mp hj.2.1).2, fun k hkP hkj hkv ↦ ?_⟩
          rcases le_total (T.x k) t with hle | hge
          · have : k ∈ T.visibleFinsetRight P t :=
              mem_visibleFinsetRight.mpr ⟨hkP, T.visibleRight_iff.mpr ⟨hle, hkv⟩⟩
            rw [hVR] at this; exact absurd this (Finset.notMem_empty k)
          · exact hj.2.2 k hkP hkj (T.visibleLeft_iff.mpr ⟨hge, hkv⟩)
      exact hne ((hown t₁ (Or.inl ht₁) hd₁).trans (hown t₂ (Or.inr ht₂) hd₂).symm)
    exact ⟨fun q hq hev ↦ absurd hev (hno q hq),
      fun q₁ hq₁ _ _ ↦ absurd hq₁.2 (hno q₁ hq₁.1)⟩
  | some i =>
    cases cL with
    | none =>
      have hno : ∀ q ∈ Set.Ioo a b, q ∉ T.vorVisEvents P := by
        intro q hq hev
        obtain ⟨δ, hδ, _, hpt⟩ := havoidZ q hq
        rw [T.mem_vorVisEvents_iff, T.isMapEvent_iff] at hev
        obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hne⟩ := hev.2 δ hδ
        have hown : ∀ t ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ), t ∈ T.domain →
            T.vorVisOwner P t = some i := by
          intro t ht hdt
          obtain ⟨htZ, htR, htL⟩ := hpt t ht
          have hVL := hnotZ_ownerL hdt htZ htL
          rw [T.vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
          have hi := T.mem_voronoiViewshedRight_iff.mp (T.vorVisOwnerRight_eq_some_iff.mp htR)
          refine ⟨hi.1, (T.visibleRight_iff.mp hi.2.1).2, fun k hkP hki hkv ↦ ?_⟩
          rcases le_total (T.x k) t with hle | hge
          · exact hi.2.2 k hkP hki (T.visibleRight_iff.mpr ⟨hle, hkv⟩)
          · have : k ∈ T.visibleFinsetLeft P t :=
              mem_visibleFinsetLeft.mpr ⟨hkP, T.visibleLeft_iff.mpr ⟨hge, hkv⟩⟩
            rw [hVL] at this; exact absurd this (Finset.notMem_empty k)
        exact hne ((hown t₁ (Or.inl ht₁) hd₁).trans (hown t₂ (Or.inr ht₂) hd₂).symm)
      exact ⟨fun q hq hev ↦ absurd hev (hno q hq),
        fun q₁ hq₁ _ _ ↦ absurd hq₁.2 (hno q₁ hq₁.1)⟩
    | some j =>
      have hvis_all : ∀ q ∈ Set.Ioo a b,
          i ∈ P ∧ j ∈ P ∧ T.x i ≤ q ∧ q ≤ T.x j ∧
          T.Visible (T.x i) q ∧ T.Visible (T.x j) q := by
        intro q hq
        obtain ⟨δ, hδ, _, hpt⟩ := havoidZ q hq
        have ht0 : q + δ / 2 ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ) :=
          Or.inr ⟨by linarith, by linarith⟩
        have hi0 := T.mem_voronoiViewshedRight_iff.mp
          (T.vorVisOwnerRight_eq_some_iff.mp (hpt _ ht0).2.1)
        have hj0 := T.mem_voronoiViewshedLeft_iff.mp
          (T.vorVisOwnerLeft_eq_some_iff.mp (hpt _ ht0).2.2)
        have hseq : Filter.Tendsto (fun k : ℕ ↦ q + δ / ((k : ℝ) + 2)) Filter.atTop (nhds q) := by
          have h0 : Filter.Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.add h0
        have hseq_mem : ∀ k : ℕ, q + δ / ((k : ℝ) + 2) ∈ Set.Ioo q (q + δ) := by
          intro k
          have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hpos : 0 < δ / ((k : ℝ) + 2) := div_pos hδ (by linarith)
          exact ⟨by linarith, by
            have : δ / ((k : ℝ) + 2) < δ := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
            linarith⟩
        have hxi_le : T.x i ≤ q := by
          have htL : q - δ / 2 ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ) :=
            Or.inl ⟨by linarith, by linarith⟩
          have hiL := T.mem_voronoiViewshedRight_iff.mp
            (T.vorVisOwnerRight_eq_some_iff.mp (hpt _ htL).2.1)
          linarith [(T.visibleRight_iff.mp hiL.2.1).1]
        have hxj_ge : q ≤ T.x j := by linarith [(T.visibleLeft_iff.mp hj0.2.1).1]
        have hvi : T.Visible (T.x i) q := by
          rw [← T.mem_viewshed_iff]
          apply (T.isClosed_viewshed i).mem_of_tendsto hseq
          refine Filter.Eventually.of_forall fun k ↦ ?_
          exact T.mem_viewshed_iff.mpr (T.visibleRight_iff.mp (T.mem_voronoiViewshedRight_iff.mp
            (T.vorVisOwnerRight_eq_some_iff.mp (hpt _ (Or.inr (hseq_mem k))).2.1)).2.1).2
        have hvj : T.Visible (T.x j) q := by
          rw [← T.mem_viewshed_iff]
          apply (T.isClosed_viewshed j).mem_of_tendsto hseq
          refine Filter.Eventually.of_forall fun k ↦ ?_
          exact T.mem_viewshed_iff.mpr (T.visibleLeft_iff.mp (T.mem_voronoiViewshedLeft_iff.mp
            (T.vorVisOwnerLeft_eq_some_iff.mp (hpt _ (Or.inr (hseq_mem k))).2.2)).2.1).2
        exact ⟨hi0.1, hj0.1, hxi_le, hxj_ge, hvi, hvj⟩
      have hbis_of_ev : ∀ q ∈ Set.Ioo a b, q ∈ T.vorVisEvents P →
          T.point q ∈ AffineSubspace.perpBisector (T.vertices i) (T.vertices j) := by
        intro q hq hev
        rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
        by_contra hne_dist
        obtain ⟨δ, hδ, _, hpt⟩ := havoidZ q hq
        rw [T.mem_vorVisEvents_iff, T.isMapEvent_iff] at hev
        have hcont_i : Continuous (fun t ↦ dist (T.point t) (T.vertices i)) :=
          T.point_continuous.dist continuous_const
        have hcont_j : Continuous (fun t ↦ dist (T.point t) (T.vertices j)) :=
          T.point_continuous.dist continuous_const
        rcases lt_or_gt_of_ne hne_dist with hlt | hgt
        · obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.mp
            (hcont_i.continuousAt.eventually_lt hcont_j.continuousAt hlt)
          obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hne⟩ := hev.2 (min δ δ') (lt_min hδ hδ')
          have hown : ∀ t ∈ Set.Ioo (q - min δ δ') q ∪ Set.Ioo q (q + min δ δ'),
              T.vorVisOwner P t = some i := by
            intro t ht
            have ht' : t ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ) := ht.imp
              (fun h ↦ ⟨by linarith [h.1, min_le_left δ δ'], h.2⟩)
              (fun h ↦ ⟨h.1, by linarith [h.2, min_le_left δ δ']⟩)
            have hi := T.mem_voronoiViewshedRight_iff.mp
              (T.vorVisOwnerRight_eq_some_iff.mp (hpt t ht').2.1)
            have hj := T.mem_voronoiViewshedLeft_iff.mp
              (T.vorVisOwnerLeft_eq_some_iff.mp (hpt t ht').2.2)
            have hdt : dist t q < δ' := by
              rw [Real.dist_eq, abs_lt]
              rcases ht with h | h <;>
                exact ⟨by linarith [h.1, min_le_right δ δ'], by linarith [h.2, min_le_right δ δ']⟩
            have hij_lt : dist (T.vertices i) (T.point t) < dist (T.vertices j) (T.point t) := by
              rw [dist_comm (T.vertices i), dist_comm (T.vertices j)]; exact hball hdt
            rw [T.vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
            refine ⟨hi.1, (T.visibleRight_iff.mp hi.2.1).2, fun k hkP hki hkv ↦ ?_⟩
            rcases le_total (T.x k) t with hle | hge
            · exact hi.2.2 k hkP hki (T.visibleRight_iff.mpr ⟨hle, hkv⟩)
            · by_cases hkj : k = j
              · rwa [hkj]
              · exact lt_trans hij_lt (hj.2.2 k hkP hkj (T.visibleLeft_iff.mpr ⟨hge, hkv⟩))
          exact hne ((hown t₁ (Or.inl ht₁)).trans (hown t₂ (Or.inr ht₂)).symm)
        · obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.mp
            (hcont_j.continuousAt.eventually_lt hcont_i.continuousAt hgt)
          obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hne⟩ := hev.2 (min δ δ') (lt_min hδ hδ')
          have hown : ∀ t ∈ Set.Ioo (q - min δ δ') q ∪ Set.Ioo q (q + min δ δ'),
              T.vorVisOwner P t = some j := by
            intro t ht
            have ht' : t ∈ Set.Ioo (q - δ) q ∪ Set.Ioo q (q + δ) := ht.imp
              (fun h ↦ ⟨by linarith [h.1, min_le_left δ δ'], h.2⟩)
              (fun h ↦ ⟨h.1, by linarith [h.2, min_le_left δ δ']⟩)
            have hi := T.mem_voronoiViewshedRight_iff.mp
              (T.vorVisOwnerRight_eq_some_iff.mp (hpt t ht').2.1)
            have hj := T.mem_voronoiViewshedLeft_iff.mp
              (T.vorVisOwnerLeft_eq_some_iff.mp (hpt t ht').2.2)
            have hdt : dist t q < δ' := by
              rw [Real.dist_eq, abs_lt]
              rcases ht with h | h <;>
                exact ⟨by linarith [h.1, min_le_right δ δ'], by linarith [h.2, min_le_right δ δ']⟩
            have hji_lt : dist (T.vertices j) (T.point t) < dist (T.vertices i) (T.point t) := by
              rw [dist_comm (T.vertices i), dist_comm (T.vertices j)]; exact hball hdt
            rw [T.vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
            refine ⟨hj.1, (T.visibleLeft_iff.mp hj.2.1).2, fun k hkP hkj hkv ↦ ?_⟩
            rcases le_total (T.x k) t with hle | hge
            · by_cases hki : k = i
              · rwa [hki]
              · exact lt_trans hji_lt (hi.2.2 k hkP hki (T.visibleRight_iff.mpr ⟨hle, hkv⟩))
            · exact hj.2.2 k hkP hkj (T.visibleLeft_iff.mpr ⟨hge, hkv⟩)
          exact hne ((hown t₁ (Or.inl ht₁)).trans (hown t₂ (Or.inr ht₂)).symm)
      have hab_bounds : ∀ q ∈ Set.Ioo a b, i ∈ P ∧ j ∈ P ∧ T.x i ≤ a ∧ b ≤ T.x j := by
        intro q hq
        have h1 := hvis_all q hq
        refine ⟨h1.1, h1.2.1, ?_, ?_⟩
        · by_contra hgt
          have hlt := not_le.mp hgt
          let t : ℝ := (a + min q (T.x i)) / 2
          have hm1 : a < min q (T.x i) := lt_min hq.1 hlt
          have hm2 : min q (T.x i) ≤ q := min_le_left _ _
          have hm3 : min q (T.x i) ≤ T.x i := min_le_right _ _
          have ht : t ∈ Set.Ioo a b :=
            ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith [hq.2]⟩
          have hxi_le := (hvis_all t ht).2.2.1
          dsimp only [t] at hxi_le
          linarith
        · by_contra hlt
          have hgt := not_le.mp hlt
          let t : ℝ := (max q (T.x j) + b) / 2
          have hm1 : max q (T.x j) < b := max_lt hq.2 hgt
          have hm2 : q ≤ max q (T.x j) := le_max_left _ _
          have hm3 : T.x j ≤ max q (T.x j) := le_max_right _ _
          have ht : t ∈ Set.Ioo a b :=
            ⟨by dsimp only [t]; linarith [hq.1], by dsimp only [t]; linarith⟩
          have hxj_ge := (hvis_all t ht).2.2.2.1
          dsimp only [t] at hxj_ge
          linarith
      refine ⟨fun q hq _ ↦ ?_, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
      · obtain ⟨hiP, hjP, hia, hbj⟩ := hab_bounds q hq
        exact ⟨i, hiP, j, hjP, hia, hbj⟩
      · by_contra hne
        suffices hno : ∀ r₁ r₂, r₁ ∈ Set.Ioo a b → r₂ ∈ Set.Ioo a b →
            r₁ ∈ T.vorVisEvents P → r₂ ∈ T.vorVisEvents P → r₁ < r₂ → False by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hno q₁ q₂ hq₁.1 hq₂.1 hq₁.2 hq₂.2 hlt
          · exact hno q₂ q₁ hq₂.1 hq₁.1 hq₂.2 hq₁.2 hgt
        intro r₁ r₂ hr₁ hr₂ hev₁ hev₂ hlt
        obtain ⟨_, _, hia, hbj⟩ := hab_bounds r₁ hr₁
        have hxi_r1 : T.x i < r₁ := lt_of_le_of_lt hia hr₁.1
        have hr2_xj : r₂ < T.x j := lt_of_lt_of_le hr₂.2 hbj
        have hbis₁ := hbis_of_ev r₁ hr₁ hev₁
        have hbis₂ := hbis_of_ev r₂ hr₂ hev₂
        have hv1 := hvis_all r₁ hr₁
        have hv2 := hvis_all r₂ hr₂
        rcases lt_trichotomy (T.y i) (T.y j) with hy_lt | hy_eq | hy_gt
        · exact T.not_bisector_visible_right hy_lt hbis₁ hxi_r1 hlt hv2.2.2.2.2.1 hbis₂
        · have h1 := (T.point_mem_perpBisector_iff r₁ i j).mp hbis₁
          have h2 := (T.point_mem_perpBisector_iff r₂ i j).mp hbis₂
          rw [hy_eq] at h1 h2
          have hdx : 0 < T.x j - T.x i := sub_pos.mpr (lt_trans (lt_trans hxi_r1 hlt) hr2_xj)
          nlinarith
        · rw [AffineSubspace.perpBisector_comm] at hbis₁ hbis₂
          exact T.not_bisector_visible_left hy_gt hbis₂ hr2_xj hlt hv1.2.2.2.2.2 hbis₁

/-- If every two distinct elements of a finite set `S ⊆ ℝ` are separated by an element of a finite
set `K ⊆ ℝ`, then `S.ncard ≤ K.ncard + 1`. -/
private theorem ncard_le_succ_of_separated {S K : Set ℝ} (hS : S.Finite) (hK : K.Finite)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ u ∈ K, a < u ∧ u < b) :
    S.ncard ≤ K.ncard + 1 := by
  have hfin : ∀ (A B : Finset ℝ),
      (∀ a ∈ A, ∀ b ∈ A, a < b → ∃ u ∈ B, a < u ∧ u < b) → A.card ≤ B.card + 1 := by
    intro A
    induction hcard : A.card using Nat.strong_induction_on generalizing A with
    | _ k ih =>
      intro B hAB
      by_cases hA : A.Nonempty
      · set m := A.min' hA
        set A₁ := A.erase m
        by_cases hA₁ : A₁.Nonempty
        · set m₂ := A₁.min' hA₁
          have hm_mem : m ∈ A := Finset.min'_mem A hA
          have hm₂_mem : m₂ ∈ A := Finset.mem_of_mem_erase (Finset.min'_mem A₁ hA₁)
          have hm_lt_m₂ : m < m₂ :=
            lt_of_le_of_ne (Finset.min'_le A m₂ hm₂_mem)
              (Ne.symm (Finset.mem_erase.mp (Finset.min'_mem A₁ hA₁)).1)
          obtain ⟨u, huB, hmu, hum₂⟩ := hAB m hm_mem m₂ hm₂_mem hm_lt_m₂
          set B₁ := B.filter (u < ·)
          have hB₁_lt : B₁.card < B.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
              have hu_mem : u ∈ B₁ := heq ▸ huB
              exact lt_irrefl u (Finset.mem_filter.mp hu_mem).2⟩)
          have hA₁_card : A₁.card < k := by
            rw [← hcard, Finset.card_erase_of_mem hm_mem]
            exact Nat.sub_lt (Finset.card_pos.mpr hA) Nat.one_pos
          have hA₁_le : A₁.card ≤ B₁.card + 1 := by
            refine ih A₁.card hA₁_card A₁ rfl B₁ fun a ha b hb hab ↦ ?_
            obtain ⟨w, hwB, haw, hwb⟩ :=
              hAB a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
            have hm₂_le_a : m₂ ≤ a := Finset.min'_le A₁ a ha
            exact ⟨w, Finset.mem_filter.mpr ⟨hwB, lt_trans hum₂ (lt_of_le_of_lt hm₂_le_a haw)⟩,
              haw, hwb⟩
          have hA_eq : A.card = A₁.card + 1 := by
            rw [Finset.card_erase_of_mem hm_mem]
            exact (Nat.sub_add_cancel (Finset.card_pos.mpr hA)).symm
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hA₁
          have hA_eq : A.card = 1 := by
            have h1 : A₁.card = A.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem A hA)
            rw [hA₁, Finset.card_empty] at h1
            have hpos := Finset.card_pos.mpr hA
            omega
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        rw [← hcard, hA, Finset.card_empty]
        omega
  have h1 := hfin hS.toFinset hK.toFinset fun a ha b hb hab ↦ by
    obtain ⟨u, hu, h1, h2⟩ := hsep a (hS.mem_toFinset.mp ha) b (hS.mem_toFinset.mp hb) hab
    exact ⟨u, hK.mem_toFinset.mpr hu, h1, h2⟩
  rwa [Set.ncard_eq_toFinset_card S hS, Set.ncard_eq_toFinset_card K hK]

/-- Second bound of Theorem 1: for a nonempty viewpoint set `P` under `NoEdgeOnBisector`,
`k_v ≤ 2 k_c + 8 m - 4`. -/
theorem vorVisComplexity_le_two_colVis_add (T : Terrain n) {P : Finset (Fin n)}
    (hP : P.Nonempty) (hnb : T.NoEdgeOnBisector P) :
    T.vorVisComplexity P ≤ 2 * T.colVisComplexity P + 8 * P.card - 4 := by
  by_cases hm1 : P.card = 1
  · have hsub : T.vorVisEvents P ⊆ T.colVisEvents P := by
      intro q hq
      by_contra hnot
      obtain ⟨i, hi, j, hj, hij, _⟩ := T.vorVisEvent_mem_colVis_or_bisector hq hnot
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hm1
      rw [Finset.mem_singleton] at hi hj
      exact hij (hi.trans hj.symm)
    have hle : T.vorVisComplexity P ≤ T.colVisComplexity P := by
      rw [T.vorVisComplexity_eq, T.colVisComplexity_eq]
      exact Set.ncard_le_ncard (Set.union_subset_union_right _ hsub)
        (T.vertexXs_finite.union (T.colVisEvents_finite P))
    omega
  · have hm2 : 2 ≤ P.card := by
      have := Finset.card_pos.mpr hP; omega
    set Br := T.vorVisEventsRight P \ T.colVisEventsRight P
    set Bl := T.vorVisEventsLeft P \ T.colVisEventsLeft P
    set U := T.vorVisEventsRight P ∪ T.vorVisEventsLeft P
    set Smid := T.vorVisEvents P \ (T.colVisEvents P ∪ Br ∪ Bl)
    have hU_fin : U.Finite := (T.vorVisEventsRight_finite P).union (T.vorVisEventsLeft_finite P)
    have hSmid_fin : Smid.Finite := (T.vorVisEvents_finite P).subset Set.sdiff_subset
    have hSmid_notU : ∀ q ∈ Smid, q ∉ U := by
      intro q hq hqU
      have hqV : q ∈ T.vorVisEvents P := hq.1
      have hq_not_col : q ∉ T.colVisEvents P := fun h ↦ hq.2 (Or.inl (Or.inl h))
      have hq_not_Br : q ∉ Br := fun h ↦ hq.2 (Or.inl (Or.inr h))
      have hq_not_Bl : q ∉ Bl := fun h ↦ hq.2 (Or.inr h)
      have hq_not_P : q ∉ T.x '' (P : Set (Fin n)) := by
        rintro ⟨p, hp, rfl⟩
        exact T.vertex_not_mem_vorVisEvents hp hqV
      rcases hqU with hR | hL
      · have hcolR : q ∈ T.colVisEventsRight P := by
          by_contra hc; exact hq_not_Br ⟨hR, hc⟩
        rcases T.colVisEventsRight_subset P hcolR with hc | hp
        · exact hq_not_col hc
        · exact hq_not_P hp
      · have hcolL : q ∈ T.colVisEventsLeft P := by
          by_contra hc; exact hq_not_Bl ⟨hL, hc⟩
        rcases T.colVisEventsLeft_subset P hcolL with hc | hp
        · exact hq_not_col hc
        · exact hq_not_P hp
    set xL := T.x (P.min' hP)
    set xR := T.x (P.max' hP)
    set K := U ∩ Set.Ioo xL xR
    have hK_fin : K.Finite := hU_fin.subset Set.inter_subset_left
    have hSmid_Ioo : ∀ q ∈ Smid, q ∈ Set.Ioo xL xR := by
      intro q hq
      have hq_open : q ∈ T.openDomain := (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq.1)).1
      have hq_o := T.mem_openDomain_iff.mp hq_open
      have hδU : ∃ δ > 0, ∀ u ∈ U, δ ≤ |u - q| := by
        by_cases hne : hU_fin.toFinset.Nonempty
        · refine ⟨hU_fin.toFinset.inf' hne fun u ↦ |u - q|, ?_, fun u hu ↦
            Finset.inf'_le _ (hU_fin.mem_toFinset.mpr hu)⟩
          change 0 < hU_fin.toFinset.inf' hne fun u ↦ |u - q|
          rw [Finset.lt_inf'_iff hne]
          intro u hu
          exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦
            hSmid_notU q hq (h ▸ hU_fin.mem_toFinset.mp hu))
        · exact ⟨1, zero_lt_one, fun u hu ↦ absurd ⟨u, hU_fin.mem_toFinset.mpr hu⟩ hne⟩
      obtain ⟨δU, hδU, hUge⟩ := hδU
      set δ := min δU (min (q - T.xMin) (T.xMax - q))
      have hδ : 0 < δ := lt_min hδU (lt_min (sub_pos.mpr hq_o.1) (sub_pos.mpr hq_o.2))
      have hδ1 : δ ≤ δU := min_le_left _ _
      have hδ2 : δ ≤ q - T.xMin := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ ≤ T.xMax - q := le_trans (min_le_right _ _) (min_le_right _ _)
      have hsub : Set.Ioo (q - δ) (q + δ) ⊆ T.openDomain := fun t ht ↦
        T.mem_openDomain_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdisj : ∀ t ∈ Set.Ioo (q - δ) (q + δ),
          t ∉ T.vorVisEventsRight P ∧ t ∉ T.vorVisEventsLeft P := by
        intro t ht
        have ht_notU : t ∉ U := by
          intro htU
          have hge := hUge t htU
          rcases le_total t q with hle | hge'
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hge; linarith [ht.1]
          · rw [abs_of_nonneg (sub_nonneg.mpr hge')] at hge; linarith [ht.2]
        exact ⟨fun h ↦ ht_notU (Or.inl h), fun h ↦ ht_notU (Or.inr h)⟩
      obtain ⟨i, hiP, j, hjP, hia, hbj⟩ :=
        (T.inter_vorVisEvents_subsingleton_of_disjoint hnb hsub hdisj).1
          q ⟨by linarith, by linarith⟩ hq.1
      have h1 : xL ≤ T.x i := T.x_strictMono.monotone (Finset.min'_le P i hiP)
      have h2 : T.x j ≤ xR := T.x_strictMono.monotone (Finset.le_max' P j hjP)
      exact ⟨by linarith, by linarith⟩
    have hSmid_sep : ∀ q₁ ∈ Smid, ∀ q₂ ∈ Smid, q₁ < q₂ → ∃ u ∈ K, q₁ < u ∧ u < q₂ := by
      intro q₁ hq₁ q₂ hq₂ hlt
      by_contra hno
      push Not at hno
      have hnoU : ∀ u ∈ U, u < q₁ ∨ q₂ < u := by
        intro u hu
        have h1 : u ≠ q₁ := fun h ↦ hSmid_notU q₁ hq₁ (h ▸ hu)
        have h2 : u ≠ q₂ := fun h ↦ hSmid_notU q₂ hq₂ (h ▸ hu)
        rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
        · exact Or.inl hlt1
        · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
          · exfalso
            have hq1_I := hSmid_Ioo q₁ hq₁
            have hq2_I := hSmid_Ioo q₂ hq₂
            have huK : u ∈ K := ⟨hu, lt_trans hq1_I.1 hgt1, lt_trans hlt2 hq2_I.2⟩
            linarith [hno u huK hgt1]
          · exact Or.inr hgt2
      have hq1_o := T.mem_openDomain_iff.mp
        (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq₁.1)).1
      have hq2_o := T.mem_openDomain_iff.mp
        (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq₂.1)).1
      have hδU : ∃ δ > 0, ∀ u ∈ U, δ ≤ min |u - q₁| |u - q₂| := by
        by_cases hne : hU_fin.toFinset.Nonempty
        · refine ⟨hU_fin.toFinset.inf' hne fun u ↦ min |u - q₁| |u - q₂|, ?_, fun u hu ↦
            Finset.inf'_le _ (hU_fin.mem_toFinset.mpr hu)⟩
          change 0 < hU_fin.toFinset.inf' hne fun u ↦ min |u - q₁| |u - q₂|
          rw [Finset.lt_inf'_iff hne]
          intro u hu
          refine lt_min ?_ ?_
          · exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦
              hSmid_notU q₁ hq₁ (h ▸ hU_fin.mem_toFinset.mp hu))
          · exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦
              hSmid_notU q₂ hq₂ (h ▸ hU_fin.mem_toFinset.mp hu))
        · exact ⟨1, zero_lt_one, fun u hu ↦ absurd ⟨u, hU_fin.mem_toFinset.mpr hu⟩ hne⟩
      obtain ⟨δU, hδU, hUge⟩ := hδU
      set δ := min δU (min (q₁ - T.xMin) (T.xMax - q₂))
      have hδ : 0 < δ := lt_min hδU (lt_min (sub_pos.mpr hq1_o.1) (sub_pos.mpr hq2_o.2))
      have hδ1 : δ ≤ δU := min_le_left _ _
      have hδ2 : δ ≤ q₁ - T.xMin := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ ≤ T.xMax - q₂ := le_trans (min_le_right _ _) (min_le_right _ _)
      have hsub : Set.Ioo (q₁ - δ) (q₂ + δ) ⊆ T.openDomain := fun t ht ↦
        T.mem_openDomain_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdisj : ∀ t ∈ Set.Ioo (q₁ - δ) (q₂ + δ),
          t ∉ T.vorVisEventsRight P ∧ t ∉ T.vorVisEventsLeft P := by
        intro t ht
        have ht_notU : t ∉ U := by
          intro htU
          have hge := hUge t htU
          rcases hnoU t htU with hlt1 | hgt2
          · have h1 : δ ≤ |t - q₁| := le_trans hδ1 (le_trans hge (min_le_left _ _))
            rw [abs_of_neg (sub_neg.mpr hlt1)] at h1; linarith [ht.1]
          · have h2 : δ ≤ |t - q₂| := le_trans hδ1 (le_trans hge (min_le_right _ _))
            rw [abs_of_pos (sub_pos.mpr hgt2)] at h2; linarith [ht.2]
        exact ⟨fun h ↦ ht_notU (Or.inl h), fun h ↦ ht_notU (Or.inr h)⟩
      have hsub_ev := (T.inter_vorVisEvents_subsingleton_of_disjoint hnb hsub hdisj).2
      have heq : q₁ = q₂ := hsub_ev
        ⟨⟨by linarith, by linarith⟩, hq₁.1⟩ ⟨⟨by linarith, by linarith⟩, hq₂.1⟩
      linarith
    have hSmid_le : Smid.ncard ≤ K.ncard + 1 :=
      ncard_le_succ_of_separated hSmid_fin hK_fin hSmid_sep
    set Pmid : Finset (Fin n) := (P.erase (P.min' hP)).erase (P.max' hP)
    have hK_sub : K ⊆ T.colVisEvents P ∪ (T.x '' (Pmid : Set (Fin n))) ∪ Br ∪ Bl := by
      intro u hu
      have huI := hu.2
      have hmemPmid : u ∈ T.x '' (P : Set (Fin n)) → u ∈ T.x '' (Pmid : Set (Fin n)) := by
        rintro ⟨p, hp, rfl⟩
        refine ⟨p, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp⟩⟩, rfl⟩
        · intro heq; rw [heq] at huI; exact lt_irrefl _ huI.2
        · intro heq; rw [heq] at huI; exact lt_irrefl _ huI.1
      rcases hu.1 with hR | hL
      · by_cases hcR : u ∈ T.colVisEventsRight P
        · rcases T.colVisEventsRight_subset P hcR with hc | hp
          · exact Or.inl (Or.inl (Or.inl hc))
          · exact Or.inl (Or.inl (Or.inr (hmemPmid hp)))
        · exact Or.inl (Or.inr ⟨hR, hcR⟩)
      · by_cases hcL : u ∈ T.colVisEventsLeft P
        · rcases T.colVisEventsLeft_subset P hcL with hc | hp
          · exact Or.inl (Or.inl (Or.inl hc))
          · exact Or.inl (Or.inl (Or.inr (hmemPmid hp)))
        · exact Or.inr ⟨hL, hcL⟩
    have hBr := T.vorVisEventsRight_diff_ncard_le P
    have hBl := T.vorVisEventsLeft_diff_ncard_le P
    have hBr_le : Br.ncard ≤ P.card - 1 := hBr.2
    have hBl_le : Bl.ncard ≤ P.card - 1 := hBl.2
    have hPmid_card : Pmid.card = P.card - 2 := by
      have hne_mm : P.max' hP ≠ P.min' hP := by
        intro heq
        have hsub1 : P ⊆ {P.min' hP} := fun p hp ↦ by
          rw [Finset.mem_singleton]
          exact le_antisymm (heq ▸ Finset.le_max' P p hp) (Finset.min'_le P p hp)
        have hcard1 : P.card ≤ 1 := by simpa using Finset.card_le_card hsub1
        omega
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_mm, Finset.max'_mem P hP⟩),
        Finset.card_erase_of_mem (Finset.min'_mem P hP)]
      omega
    have hK_rhs_fin : (T.colVisEvents P ∪ (T.x '' (Pmid : Set (Fin n))) ∪ Br ∪ Bl).Finite :=
      (((T.colVisEvents_finite P).union (Pmid.finite_toSet.image T.x)).union hBr.1).union hBl.1
    have hK_le : K.ncard ≤ (T.colVisEvents P).ncard + (P.card - 2) + (P.card - 1) + (P.card - 1) :=
      calc K.ncard
          ≤ (T.colVisEvents P ∪ (T.x '' (Pmid : Set (Fin n))) ∪ Br ∪ Bl).ncard :=
            Set.ncard_le_ncard hK_sub hK_rhs_fin
        _ ≤ (T.colVisEvents P ∪ (T.x '' (Pmid : Set (Fin n))) ∪ Br).ncard + Bl.ncard :=
            Set.ncard_union_le _ _
        _ ≤ (T.colVisEvents P ∪ (T.x '' (Pmid : Set (Fin n)))).ncard + Br.ncard + Bl.ncard :=
            Nat.add_le_add_right (Set.ncard_union_le _ _) _
        _ ≤ (T.colVisEvents P).ncard + (T.x '' (Pmid : Set (Fin n))).ncard +
              Br.ncard + Bl.ncard :=
            Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _
        _ ≤ (T.colVisEvents P).ncard + (P.card - 2) + (P.card - 1) + (P.card - 1) := by
            rw [Set.ncard_image_of_injective _ T.x_injective, Set.ncard_coe_finset, hPmid_card]
            omega
    have hcol_le : (T.colVisEvents P).ncard ≤ T.colVisComplexity P := by
      rw [T.colVisComplexity_eq]
      exact Set.ncard_le_ncard Set.subset_union_right
        (T.vertexXs_finite.union (T.colVisEvents_finite P))
    have hcov : T.vertexXs ∪ T.vorVisEvents P ⊆
        (T.vertexXs ∪ T.colVisEvents P) ∪ Br ∪ Bl ∪ Smid := by
      intro q hq
      rcases hq with hv | hev
      · exact Or.inl (Or.inl (Or.inl (Or.inl hv)))
      · by_cases hc : q ∈ T.colVisEvents P
        · exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
        · by_cases h1 : q ∈ Br
          · exact Or.inl (Or.inl (Or.inr h1))
          · by_cases h2 : q ∈ Bl
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨hev, fun h ↦ by rcases h with (hc' | h1') | h2' <;> tauto⟩
    have hcov_fin : ((T.vertexXs ∪ T.colVisEvents P) ∪ Br ∪ Bl ∪ Smid).Finite :=
      (((T.vertexXs_finite.union (T.colVisEvents_finite P)).union hBr.1).union hBl.1).union
        hSmid_fin
    have hkv_le : T.vorVisComplexity P ≤
        T.colVisComplexity P + Br.ncard + Bl.ncard + Smid.ncard := by
      rw [T.vorVisComplexity_eq, T.colVisComplexity_eq]
      calc (T.vertexXs ∪ T.vorVisEvents P).ncard
          ≤ ((T.vertexXs ∪ T.colVisEvents P) ∪ Br ∪ Bl ∪ Smid).ncard :=
            Set.ncard_le_ncard hcov hcov_fin
        _ ≤ ((T.vertexXs ∪ T.colVisEvents P) ∪ Br ∪ Bl).ncard + Smid.ncard :=
            Set.ncard_union_le _ _
        _ ≤ ((T.vertexXs ∪ T.colVisEvents P) ∪ Br).ncard + Bl.ncard + Smid.ncard :=
            Nat.add_le_add_right (Set.ncard_union_le _ _) _
        _ ≤ (T.vertexXs ∪ T.colVisEvents P).ncard + Br.ncard + Bl.ncard + Smid.ncard :=
            Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _
    omega

/-- **Theorem 1 (`thm:complexity`, `main.tex:370-375`):**
Given a terrain `T` with `n` vertices and a nonempty set `P` of `m` viewpoints placed on vertices
of `T` satisfying the standing assumption `NoEdgeOnBisector`,
`k_v ≤ min (k_c + m^2) (2 * k_c + 8 * m - 4)`. -/
theorem theorem_complexity (T : Terrain n) {P : Finset (Fin n)}
    (hP : P.Nonempty) (hnb : T.NoEdgeOnBisector P) :
    T.vorVisComplexity P ≤ min (T.colVisComplexity P + P.card ^ 2)
      (2 * T.colVisComplexity P + 8 * P.card - 4) :=
  le_min (T.vorVisComplexity_le_colVis_add_sq P)
    (T.vorVisComplexity_le_two_colVis_add hP hnb)

end Terrain

end Papers.arxiv_2301_05049
