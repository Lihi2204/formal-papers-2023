module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Graph-theoretic insights on the constructability of complex entangled states",
   arXiv:2304.06407, https://arxiv.org/abs/2304.06407, DOI:
   https://doi.org/10.22331/q-2024-07-03-1396. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2304_06407.EdgePruning

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of a Large Color-Isolated Matching (Section 4.2 and Partition `R ∪ U`)

This module formalizes Section 4.2 (`main.tex:300-326`) and the initial vertex-partition analysis
of Section 4.3 (`main.tex:353-363`) of L. Sunil Chandran and Rishikesh Gajjala, *"Graph-theoretic
insights on the constructability of complex entangled states"* (`arXiv:2304.06407`, `main.tex`).

## Main results

* `Papers.arxiv_2304_06407.ExperimentGraph.card_unitDegreeColors_ge`:
  Observation (`\label{deg_obs}`, `main.tex:302-308`) — for every vertex `v`, `d(v, i) = 1` for
  at least `2μ - n + 1` feasible monochromatic colors `i`.
* `Papers.arxiv_2304_06407.ExperimentGraph.card_colorIsolatedEdges_ge`:
  Observation (`\label{large_col_iso_edges}`, `main.tex:311-318`) — an edge-minimum valid
  experiment graph has at least `(2μ - n + 1) * n / 2` color-isolated edges.
* `Papers.arxiv_2304_06407.ExperimentGraph.exists_color_card_colorIsolatedEdges_ge`:
  Theorem (`\label{large_red_matching}`, `main.tex:320-326`) — some feasible monochromatic color
  has at least `(2μ - n) * n / (2μ)` color-isolated edges.
* `Papers.arxiv_2304_06407.ExperimentGraph.card_unitColorVertices_ge_and_multiColorVertices_le`:
  Observation (`main.tex:355-360`) — `|R| ≥ (2μ - n) * n / μ` and `|U| ≤ n² / μ - n`.
* `Papers.arxiv_2304_06407.ExperimentGraph.four_le_card_unitColorVertices`:
  inline lower bound (`main.tex:362`) — when `n > 4` and `μ > n / √2`, `|R| ≥ 4`.
-/

public section

namespace Papers.arxiv_2304_06407

namespace ExperimentGraph

universe u

variable {V : Type u}

/-! ### Section 4.2: Existence of a large special matching -/

/-- The feasible monochromatic colors `i` for which vertex `v` has `d(v, i) = 1`. -/
noncomputable def unitDegreeColors [Fintype V] (G : ExperimentGraph V) (v : V) : Finset ℕ := by
  classical
  exact G.feasibleMonoColors.filter (fun i ↦ G.colorDegree v i = 1)

/-- Membership in `unitDegreeColors v`. -/
theorem mem_unitDegreeColors_iff [Fintype V] (G : ExperimentGraph V) (v : V) (i : ℕ) :
    i ∈ G.unitDegreeColors v ↔ i ∈ G.feasibleMonoColors ∧ G.colorDegree v i = 1 := by
  classical
  simp [unitDegreeColors]

/-- Observation (`\label{deg_obs}`, `main.tex:302-308`): for every vertex `v`, `d(v, i) = 1` for
at least `2μ - n + 1` feasible monochromatic colors `i`. -/
theorem card_unitDegreeColors_ge [Fintype V] {G : ExperimentGraph V} (hG : G.IsValid) (v : V) :
    2 * (G.dimension : ℤ) - (Fintype.card V : ℤ) + 1 ≤ ((G.unitDegreeColors v).card : ℤ) := by
  classical
  have : Nonempty V := ⟨v⟩
  set S := G.feasibleMonoColors
  set S₁ := G.unitDegreeColors v
  set S₂ := S \ S₁
  have hsub : S₁ ⊆ S := fun i hi ↦ ((G.mem_unitDegreeColors_iff v i).mp hi).1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hsub
  have hcard_sum : S₁.card + S₂.card = G.dimension := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hG.dimension_eq_card_feasibleMonoColors]
  have hsum1 : ∑ i ∈ S₁, G.colorDegree v i = S₁.card := by
    calc ∑ i ∈ S₁, G.colorDegree v i
        = ∑ _i ∈ S₁, 1 := Finset.sum_congr rfl fun i hi ↦
          ((G.mem_unitDegreeColors_iff v i).mp hi).2
      _ = S₁.card := by simp
  have hsum2 : 2 * S₂.card ≤ ∑ i ∈ S₂, G.colorDegree v i := by
    calc 2 * S₂.card
        = ∑ _i ∈ S₂, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ S₂, G.colorDegree v i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
          have hni₁ : i ∉ S₁ := (Finset.mem_sdiff.mp hi).2
          have hge1 : 1 ≤ G.colorDegree v i :=
            G.one_le_colorDegree_of_mem_feasibleMonoColors v hiS
          have hne1 : G.colorDegree v i ≠ 1 := fun h1 ↦
            hni₁ ((G.mem_unitDegreeColors_iff v i).mpr ⟨hiS, h1⟩)
          omega
  have htot : S₁.card + 2 * S₂.card ≤ Fintype.card V - 1 := by
    calc S₁.card + 2 * S₂.card
        ≤ (∑ i ∈ S₁, G.colorDegree v i) + (∑ i ∈ S₂, G.colorDegree v i) := by omega
      _ = ∑ i ∈ S, G.colorDegree v i := by
          rw [← Finset.sum_union hdisj, hunion]
      _ ≤ Fintype.card V - 1 := G.sum_colorDegree_le_pred_card v S
  have hposV : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- The finite set of all color-isolated edges of `G`. -/
noncomputable def colorIsolatedEdges [Fintype V] (G : ExperimentGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ G.IsColorIsolated e)

/-- Membership in `colorIsolatedEdges`. -/
theorem mem_colorIsolatedEdges_iff [Fintype V] (G : ExperimentGraph V) (e : Sym2 V) :
    e ∈ G.colorIsolatedEdges ↔ G.IsColorIsolated e := by
  classical
  simp only [colorIsolatedEdges, Finset.mem_filter, mem_edgeFinset_iff, and_iff_right_iff_imp]
  intro h
  obtain ⟨_, hi⟩ := (G.isColorIsolated_iff e).mp h
  exact hi.isMonoEdgeOfColor.mem_edgeSet

/-- The finite set of all color-isolated edges of `G` of color `c`. -/
noncomputable def colorIsolatedEdgesOfColor [Fintype V] (G : ExperimentGraph V) (c : ℕ) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ G.IsColorIsolatedOfColor e c)

/-- Membership in `colorIsolatedEdgesOfColor c`. -/
theorem mem_colorIsolatedEdgesOfColor_iff [Fintype V] (G : ExperimentGraph V) (c : ℕ)
    (e : Sym2 V) :
    e ∈ G.colorIsolatedEdgesOfColor c ↔ G.IsColorIsolatedOfColor e c := by
  classical
  simp only [colorIsolatedEdgesOfColor, Finset.mem_filter, mem_edgeFinset_iff,
    and_iff_right_iff_imp]
  intro h
  exact h.isMonoEdgeOfColor.mem_edgeSet

/-- Helper: every edge `e ∈ G.graph.edgeSet` contains exactly `2` vertices of `V`. -/
private theorem card_vertices_mem_edge [Fintype V] (G : ExperimentGraph V) {e : Sym2 V}
    (he : e ∈ G.graph.edgeSet) :
    (by classical exact (Finset.univ.filter (fun v : V ↦ v ∈ e)).card) = 2 := by
  classical
  induction e using Sym2.ind with
  | _ u w =>
    have hne : u ≠ w := G.graph.ne_of_adj (G.graph.mem_edgeSet.mp he)
    have hset : Finset.univ.filter (fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hne]

/-- Integer form of Observation (`\label{large_col_iso_edges}`, `main.tex:311-318`):
`n * (2μ - n + 1) ≤ 2 * |colorIsolatedEdges|`. -/
theorem two_mul_card_colorIsolatedEdges_ge [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) :
    (2 * (G.dimension : ℤ) - (Fintype.card V : ℤ) + 1) * (Fintype.card V : ℤ) ≤
      2 * (G.colorIsolatedEdges.card : ℤ) := by
  classical
  have hdouble :
      ∑ v : V, (G.colorIsolatedEdges.filter (fun e ↦ v ∈ e)).card =
        2 * G.colorIsolatedEdges.card := by
    calc ∑ v : V, (G.colorIsolatedEdges.filter (fun e ↦ v ∈ e)).card
        = ∑ v : V, ∑ e ∈ G.colorIsolatedEdges, if v ∈ e then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ e ∈ G.colorIsolatedEdges, ∑ v : V, if v ∈ e then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ e ∈ G.colorIsolatedEdges, (Finset.univ.filter (fun v : V ↦ v ∈ e)).card := by
            simp only [Finset.card_filter]
      _ = ∑ _e ∈ G.colorIsolatedEdges, 2 := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            obtain ⟨_, hi⟩ := (G.isColorIsolated_iff e).mp ((G.mem_colorIsolatedEdges_iff e).mp he)
            exact G.card_vertices_mem_edge hi.isMonoEdgeOfColor.mem_edgeSet
      _ = 2 * G.colorIsolatedEdges.card := by simp [mul_comm]
  have hper_v : ∀ v : V,
      (G.unitDegreeColors v).card ≤ (G.colorIsolatedEdges.filter (fun e ↦ v ∈ e)).card := by
    intro v
    have h : ∀ i ∈ G.unitDegreeColors v,
        ∃ e ∈ G.incidentColorEdges v i, True := by
      intro i hi
      have hd1 : G.colorDegree v i = 1 := ((G.mem_unitDegreeColors_iff v i).mp hi).2
      rw [G.colorDegree_eq_card_incidentColorEdges v i] at hd1
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (G.incidentColorEdges v i).card)
      exact ⟨e, he, trivial⟩
    let f : ℕ → Sym2 V := fun i ↦
      if hi : i ∈ G.unitDegreeColors v then (h i hi).choose else s(v, v)
    have hf_maps : ∀ i ∈ G.unitDegreeColors v,
        f i ∈ G.colorIsolatedEdges.filter (fun e ↦ v ∈ e) := by
      intro i hi
      have hfe : f i ∈ G.incidentColorEdges v i := by
        simp only [f, hi, ↓reduceDIte]
        exact (h i hi).choose_spec.1
      obtain ⟨he, hv, hc⟩ := (G.mem_incidentColorEdges_iff v i (f i)).mp hfe
      have hd1 : G.colorDegree v (G.colorAt he hv) = 1 := by
        rw [hc]
        exact ((G.mem_unitDegreeColors_iff v i).mp hi).2
      have hiso := G.isColorIsolated_of_colorDegree_eq_one hmin he hv hd1
      rw [Finset.mem_filter, mem_colorIsolatedEdges_iff, isColorIsolated_iff]
      exact ⟨⟨G.colorAt he hv, hiso⟩, hv⟩
    have hf_inj : Set.InjOn f (G.unitDegreeColors v : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : f i₁ ∈ G.incidentColorEdges v i₁ := by
        simp only [f, Finset.mem_coe.mp hi₁, ↓reduceDIte]
        exact (h i₁ (Finset.mem_coe.mp hi₁)).choose_spec.1
      have h2 : f i₂ ∈ G.incidentColorEdges v i₂ := by
        simp only [f, Finset.mem_coe.mp hi₂, ↓reduceDIte]
        exact (h i₂ (Finset.mem_coe.mp hi₂)).choose_spec.1
      obtain ⟨he₁, hv₁, hc₁⟩ := (G.mem_incidentColorEdges_iff v i₁ (f i₁)).mp h1
      obtain ⟨he₂, hv₂, hc₂⟩ := (G.mem_incidentColorEdges_iff v i₂ (f i₂)).mp h2
      exact hc₁.symm.trans ((G.colorAt_congr hEq he₁ he₂ hv₁ hv₂).trans hc₂)
    calc (G.unitDegreeColors v).card
        = ((G.unitDegreeColors v).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (G.colorIsolatedEdges.filter (fun e ↦ v ∈ e)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
  have hsum_int :
      (2 * (G.dimension : ℤ) - (Fintype.card V : ℤ) + 1) * (Fintype.card V : ℤ) ≤
        ∑ v : V, ((G.unitDegreeColors v).card : ℤ) := by
    calc (2 * (G.dimension : ℤ) - (Fintype.card V : ℤ) + 1) * (Fintype.card V : ℤ)
        = ∑ _v : V, (2 * (G.dimension : ℤ) - (Fintype.card V : ℤ) + 1) := by
            simp [mul_comm]
      _ ≤ ∑ v : V, ((G.unitDegreeColors v).card : ℤ) :=
            Finset.sum_le_sum fun v _ ↦ G.card_unitDegreeColors_ge hmin.isValid v
  have hsum_le :
      (∑ v : V, ((G.unitDegreeColors v).card : ℤ)) ≤
        ∑ v : V, ((G.colorIsolatedEdges.filter (fun e ↦ v ∈ e)).card : ℤ) :=
    Finset.sum_le_sum fun v _ ↦ Int.ofNat_le.mpr (hper_v v)
  have hdouble_int :
      (∑ v : V, ((G.colorIsolatedEdges.filter (fun e ↦ v ∈ e)).card : ℤ)) =
        2 * (G.colorIsolatedEdges.card : ℤ) := by
    exact_mod_cast hdouble
  linarith

/-- Observation (`\label{large_col_iso_edges}`, `main.tex:311-318`): an edge-minimum valid
experiment graph `G` has at least `(2μ - n + 1) * n / 2` color-isolated edges. -/
theorem card_colorIsolatedEdges_ge [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) :
    (2 * (G.dimension : ℝ) - (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) / 2) ≤
      (G.colorIsolatedEdges.card : ℝ) := by
  have hint := G.two_mul_card_colorIsolatedEdges_ge hmin
  have hreal :
      (2 * (G.dimension : ℝ) - (Fintype.card V : ℝ) + 1) * (Fintype.card V : ℝ) ≤
        2 * (G.colorIsolatedEdges.card : ℝ) := by
    exact_mod_cast hint
  linarith

/-- Partition of `colorIsolatedEdges` by feasible monochromatic colors in an edge-minimum valid
experiment graph. -/
theorem sum_card_colorIsolatedEdgesOfColor [Fintype V] [Nonempty V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) :
    ∑ c ∈ G.feasibleMonoColors, (G.colorIsolatedEdgesOfColor c).card =
      G.colorIsolatedEdges.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (G.feasibleMonoColors : Set ℕ)
      (G.colorIsolatedEdgesOfColor) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (G.colorIsolatedEdgesOfColor c₁) (G.colorIsolatedEdgesOfColor c₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 := ((G.mem_colorIsolatedEdgesOfColor_iff c₁ e).mp he₁).isMonoEdgeOfColor
    have h2 := ((G.mem_colorIsolatedEdgesOfColor_iff c₂ e).mp he₂).isMonoEdgeOfColor
    exact hne (h1.eq_color h2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext e
  simp only [Finset.mem_biUnion, mem_colorIsolatedEdgesOfColor_iff, mem_colorIsolatedEdges_iff,
    isColorIsolated_iff]
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, hc⟩
    have he := hc.isMonoEdgeOfColor.mem_edgeSet
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.graph.Adj a b := G.graph.mem_edgeSet.mp he
      have hcol : G.halfColor ⟨(a, b), hadj⟩ = c := by
        rw [← G.colorAt_mk_left hadj]
        exact hc.isMonoEdgeOfColor.colorAt_eq (G.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_left a b)
      rw [← hcol]
      exact G.mem_feasibleMonoColors_of_isEdgeMinimum hmin ⟨(a, b), hadj⟩

/-- Theorem (`\label{large_red_matching}`, `main.tex:320-326`): for some feasible monochromatic
color `c`, there exist at least `(2μ - n) * n / (2μ)` color-isolated edges of color `c`. -/
theorem exists_color_card_colorIsolatedEdges_ge [Fintype V] [Nonempty V]
    {G : ExperimentGraph V} (hmin : G.IsEdgeMinimum) (hpos : 0 < G.dimension) :
    ∃ c ∈ G.feasibleMonoColors,
      ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
        (2 * (G.dimension : ℝ)) ≤ ((G.colorIsolatedEdgesOfColor c).card : ℝ) := by
  have hS_card : G.feasibleMonoColors.card = G.dimension :=
    hmin.isValid.dimension_eq_card_feasibleMonoColors.symm
  have hS_ne : G.feasibleMonoColors.Nonempty :=
    Finset.card_pos.mp (hS_card.symm ▸ hpos)
  by_contra hall
  push Not at hall
  have hsum_lt :
      (∑ c ∈ G.feasibleMonoColors, ((G.colorIsolatedEdgesOfColor c).card : ℝ)) <
        ∑ _c ∈ G.feasibleMonoColors,
          ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
            (2 * (G.dimension : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hS_ne hall
  have hsum_eq :
      (∑ c ∈ G.feasibleMonoColors, ((G.colorIsolatedEdgesOfColor c).card : ℝ)) =
        (G.colorIsolatedEdges.card : ℝ) := by
    exact_mod_cast G.sum_card_colorIsolatedEdgesOfColor hmin
  rw [hsum_eq, Finset.sum_const, hS_card, nsmul_eq_mul] at hsum_lt
  have hμ_pos : (0 : ℝ) < (G.dimension : ℝ) := Nat.cast_pos.mpr hpos
  have hrhs :
      (G.dimension : ℝ) *
        (((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
          (2 * (G.dimension : ℝ))) =
        (2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) / 2) := by
    field_simp
  rw [hrhs] at hsum_lt
  have hge := G.card_colorIsolatedEdges_ge hmin
  have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### Partition `R ∪ U` (`main.tex:353-363`) -/

/-- The set `R` of vertices having color degree `1` in color `c₀` (`main.tex:354`). -/
noncomputable def unitColorVertices [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ G.colorDegree v c₀ = 1)

/-- The set `U` of vertices having color degree at least `2` in color `c₀` (`main.tex:354`). -/
noncomputable def multiColorVertices [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ 2 ≤ G.colorDegree v c₀)

/-- Membership in `unitColorVertices c₀`. -/
@[simp]
theorem mem_unitColorVertices_iff [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (v : V) :
    v ∈ G.unitColorVertices c₀ ↔ G.colorDegree v c₀ = 1 := by
  classical
  simp [unitColorVertices]

/-- Membership in `multiColorVertices c₀`. -/
@[simp]
theorem mem_multiColorVertices_iff [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (v : V) :
    v ∈ G.multiColorVertices c₀ ↔ 2 ≤ G.colorDegree v c₀ := by
  classical
  simp [multiColorVertices]

/-- `R` and `U` are disjoint. -/
theorem disjoint_unitColorVertices_multiColorVertices [Fintype V] (G : ExperimentGraph V)
    (c₀ : ℕ) :
    Disjoint (G.unitColorVertices c₀) (G.multiColorVertices c₀) := by
  rw [Finset.disjoint_left]
  intro v hvR hvU
  rw [mem_unitColorVertices_iff] at hvR
  rw [mem_multiColorVertices_iff] at hvU
  omega

/-- Every vertex belongs to either `R` or `U` when `c₀ ∈ G.feasibleMonoColors`. -/
theorem mem_unitColorVertices_or_multiColorVertices [Fintype V] [Nonempty V]
    (G : ExperimentGraph V) {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors) (v : V) :
    v ∈ G.unitColorVertices c₀ ∨ v ∈ G.multiColorVertices c₀ := by
  have hge := G.one_le_colorDegree_of_mem_feasibleMonoColors v hc₀
  rw [mem_unitColorVertices_iff, mem_multiColorVertices_iff]
  omega

/-- `|R| + |U| = |V|` when `c₀ ∈ G.feasibleMonoColors` (`main.tex:359`). -/
theorem card_unitColorVertices_add_multiColorVertices [Fintype V] [Nonempty V]
    (G : ExperimentGraph V) {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors) :
    (G.unitColorVertices c₀).card + (G.multiColorVertices c₀).card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (G.disjoint_unitColorVertices_multiColorVertices c₀)]
  have huniv : G.unitColorVertices c₀ ∪ G.multiColorVertices c₀ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact G.mem_unitColorVertices_or_multiColorVertices hc₀ v
  rw [huniv, Finset.card_univ]

/-- Two distinct `c₀`-isolated edges cannot share a vertex. -/
theorem eq_of_mem_colorIsolatedEdgesOfColor [Fintype V] (G : ExperimentGraph V) {c₀ : ℕ}
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.colorIsolatedEdgesOfColor c₀)
    (he₂ : e₂ ∈ G.colorIsolatedEdgesOfColor c₀) {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) :
    e₁ = e₂ := by
  have h1 := (G.mem_colorIsolatedEdgesOfColor_iff c₀ e₁).mp he₁
  have h2 := (G.mem_colorIsolatedEdgesOfColor_iff c₀ e₂).mp he₂
  have hd1 : (G.incidentColorEdges v c₀).card = 1 := by
    rw [← G.colorDegree_eq_card_incidentColorEdges v c₀]
    exact h1.colorDegree_eq_one hv₁
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hd1
  have hm₁ : e₁ ∈ G.incidentColorEdges v c₀ :=
    (G.mem_incidentColorEdges_iff v c₀ e₁).mpr
      ⟨h1.isMonoEdgeOfColor.mem_edgeSet, hv₁,
        h1.isMonoEdgeOfColor.colorAt_eq h1.isMonoEdgeOfColor.mem_edgeSet hv₁⟩
  have hm₂ : e₂ ∈ G.incidentColorEdges v c₀ :=
    (G.mem_incidentColorEdges_iff v c₀ e₂).mpr
      ⟨h2.isMonoEdgeOfColor.mem_edgeSet, hv₂,
        h2.isMonoEdgeOfColor.colorAt_eq h2.isMonoEdgeOfColor.mem_edgeSet hv₂⟩
  exact (Finset.mem_singleton.mp (hg ▸ hm₁)).trans (Finset.mem_singleton.mp (hg ▸ hm₂)).symm

/-- Every vertex `v ∈ R` lies on a unique `c₀`-isolated edge in an edge-minimum valid experiment
graph. -/
theorem existsUnique_colorIsolatedEdge_of_mem_unitColorVertices [Fintype V]
    {G : ExperimentGraph V} (hmin : G.IsEdgeMinimum) {c₀ : ℕ} {v : V}
    (hv : v ∈ G.unitColorVertices c₀) :
    ∃! e : Sym2 V, e ∈ G.colorIsolatedEdgesOfColor c₀ ∧ v ∈ e := by
  have hd1 : G.colorDegree v c₀ = 1 := (G.mem_unitColorVertices_iff c₀ v).mp hv
  have hcard1 : (G.incidentColorEdges v c₀).card = 1 := by
    rw [← G.colorDegree_eq_card_incidentColorEdges v c₀, hd1]
  obtain ⟨e, he_inc⟩ := Finset.card_pos.mp (by omega : 0 < (G.incidentColorEdges v c₀).card)
  obtain ⟨he, hve, hc⟩ := (G.mem_incidentColorEdges_iff v c₀ e).mp he_inc
  have hiso : G.IsColorIsolatedOfColor e c₀ := by
    have h := G.isColorIsolated_of_colorDegree_eq_one hmin he hve (hc.symm ▸ hd1)
    rwa [hc] at h
  refine ⟨e, ⟨(G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mpr hiso, hve⟩, fun e' ⟨he', hve'⟩ ↦ ?_⟩
  exact G.eq_of_mem_colorIsolatedEdgesOfColor he'
    ((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mpr hiso) hve' hve

/-- `|R| = 2 * |M|` where `M` is the set of `c₀`-isolated edges (`main.tex:359`). -/
theorem card_unitColorVertices_eq_two_mul [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) (c₀ : ℕ) :
    (G.unitColorVertices c₀).card = 2 * (G.colorIsolatedEdgesOfColor c₀).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (G.colorIsolatedEdgesOfColor c₀ : Set (Sym2 V))
      (fun e ↦ Finset.univ.filter (fun v : V ↦ v ∈ e)) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (Finset.univ.filter (fun v : V ↦ v ∈ e₁))
      (Finset.univ.filter (fun v : V ↦ v ∈ e₂))
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (G.eq_of_mem_colorIsolatedEdgesOfColor he₁ he₂
      (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2)
  have hunion :
      (G.colorIsolatedEdgesOfColor c₀).biUnion (fun e ↦ Finset.univ.filter (fun v : V ↦ v ∈ e)) =
        G.unitColorVertices c₀ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_unitColorVertices_iff]
    constructor
    · rintro ⟨e, he, hve⟩
      exact ((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp he).colorDegree_eq_one hve
    · intro hd1
      obtain ⟨e, ⟨he, hve⟩, _⟩ :=
        G.existsUnique_colorIsolatedEdge_of_mem_unitColorVertices hmin
          ((G.mem_unitColorVertices_iff c₀ v).mpr hd1)
      exact ⟨e, he, hve⟩
  rw [← hunion, Finset.card_biUnion hdisj]
  calc ∑ e ∈ G.colorIsolatedEdgesOfColor c₀, (Finset.univ.filter (fun v : V ↦ v ∈ e)).card
      = ∑ _e ∈ G.colorIsolatedEdgesOfColor c₀, 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          exact G.card_vertices_mem_edge
            ((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp he).isMonoEdgeOfColor.mem_edgeSet
    _ = 2 * (G.colorIsolatedEdgesOfColor c₀).card := by simp [mul_comm]

/-- Observation (`main.tex:355-360`): if color `c₀ ∈ G.feasibleMonoColors` has at least
`(2μ - n) * n / (2μ)` color-isolated edges, then `|R| ≥ (2μ - n) * n / μ` and
`|U| ≤ n² / μ - n`. -/
theorem card_unitColorVertices_ge_and_multiColorVertices_le [Fintype V] [Nonempty V]
    {G : ExperimentGraph V} (hmin : G.IsEdgeMinimum) {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors)
    (hpos : 0 < G.dimension)
    (hM : ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
        (2 * (G.dimension : ℝ)) ≤ ((G.colorIsolatedEdgesOfColor c₀).card : ℝ)) :
    ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
        (G.dimension : ℝ) ≤ ((G.unitColorVertices c₀).card : ℝ) ∧
      ((G.multiColorVertices c₀).card : ℝ) ≤
        ((Fintype.card V : ℝ) ^ 2) / (G.dimension : ℝ) - (Fintype.card V : ℝ) := by
  have hμ_pos : (0 : ℝ) < (G.dimension : ℝ) := Nat.cast_pos.mpr hpos
  have hR_eq : ((G.unitColorVertices c₀).card : ℝ) =
      2 * ((G.colorIsolatedEdgesOfColor c₀).card : ℝ) := by
    exact_mod_cast G.card_unitColorVertices_eq_two_mul hmin c₀
  have hRU : ((G.unitColorVertices c₀).card : ℝ) + ((G.multiColorVertices c₀).card : ℝ) =
      (Fintype.card V : ℝ) := by
    exact_mod_cast G.card_unitColorVertices_add_multiColorVertices hc₀
  have hR : ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
      (G.dimension : ℝ) ≤ ((G.unitColorVertices c₀).card : ℝ) := by
    rw [hR_eq]
    have h1 : 2 * (((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
        (2 * (G.dimension : ℝ))) =
        ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
          (G.dimension : ℝ) := by
      field_simp
    linarith
  have hU : ((G.multiColorVertices c₀).card : ℝ) ≤
      ((Fintype.card V : ℝ) ^ 2) / (G.dimension : ℝ) - (Fintype.card V : ℝ) := by
    have h2 : (Fintype.card V : ℝ) -
        ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
          (G.dimension : ℝ) =
        ((Fintype.card V : ℝ) ^ 2) / (G.dimension : ℝ) - (Fintype.card V : ℝ) := by
      field_simp
      ring
    linarith
  exact ⟨hR, hU⟩

/-- Inline bound (`main.tex:362`): if `n > 4`, `μ > n / √2`, and `|R| ≥ (2μ - n) * n / μ`, then
`|R| ≥ 4` (so at least two `c₀`-isolated edges exist). -/
theorem four_le_card_unitColorVertices [Fintype V] {G : ExperimentGraph V}
    (hG : G.IsValid) (hn : 4 < Fintype.card V)
    (hμ : (Fintype.card V : ℝ) / Real.sqrt 2 < (G.dimension : ℝ))
    {c₀ : ℕ}
    (hR : ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
        (G.dimension : ℝ) ≤ ((G.unitColorVertices c₀).card : ℝ)) :
    4 ≤ (G.unitColorVertices c₀).card := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hμ_pos_r : (0 : ℝ) < (G.dimension : ℝ) := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have : (0 : ℝ) < (Fintype.card V : ℝ) / Real.sqrt 2 := div_pos hn_pos hsqrt_pos
    linarith
  have hμ_pos : 0 < G.dimension := by exact_mod_cast hμ_pos_r
  have heven : Even (Fintype.card V) := hG.even_card_of_dimension_pos hμ_pos
  have hn6 : 6 ≤ Fintype.card V := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hn6_r : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn6
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hfrac : (Fintype.card V : ℝ) / (G.dimension : ℝ) < Real.sqrt 2 := by
    rw [div_lt_iff₀ hμ_pos_r]
    have h1 := (div_lt_iff₀ hsqrt_pos).mp hμ
    linarith
  have hgt3 : (3 : ℝ) < ((G.unitColorVertices c₀).card : ℝ) := by
    have hrew : ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
        (G.dimension : ℝ) =
        (2 - (Fintype.card V : ℝ) / (G.dimension : ℝ)) * (Fintype.card V : ℝ) := by
      field_simp
    rw [hrew] at hR
    have h1 : (2 - Real.sqrt 2) * (Fintype.card V : ℝ) <
        (2 - (Fintype.card V : ℝ) / (G.dimension : ℝ)) * (Fintype.card V : ℝ) := by
      nlinarith
    have h2 : (2 - Real.sqrt 2) * 6 ≤ (2 - Real.sqrt 2) * (Fintype.card V : ℝ) := by
      nlinarith
    have h3 : (3 : ℝ) < (2 - Real.sqrt 2) * 6 := by nlinarith
    linarith
  have hgt3_nat : 3 < (G.unitColorVertices c₀).card := by exact_mod_cast hgt3
  omega

end ExperimentGraph

end Papers.arxiv_2304_06407
