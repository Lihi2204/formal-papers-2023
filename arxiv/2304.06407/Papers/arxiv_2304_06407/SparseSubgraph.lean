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

public import Papers.arxiv_2304_06407.LargeMatching

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representative Sparse Graph and Main Theorem (Section 4.3 & Theorem 1)

This module formalizes Section 4.3 (`\label{structural_analysis}`, `main.tex:364-437`) and
Theorem 1 (`\label{main_thm}`, `main.tex:221-224`, `198`) of L. Sunil Chandran and Rishikesh
Gajjala, *"Graph-theoretic insights on the constructability of complex entangled states"*
(`arXiv:2304.06407`, `main.tex`).

## Main results

* `Papers.arxiv_2304_06407.ExperimentGraph.two_mul_dimension_le_sum`:
  Lemma (`\label{lem:sumoftwo}`, `main.tex:373-380`) — `2μ ≤ 2|U| + |E(χ)| + 1`.
* `Papers.arxiv_2304_06407.ExperimentGraph.coloringWeight_ratio_eq`:
  Observation (`main.tex:393-408`) —
  `w(vc) / w(vc') = w({u, u'})w({v, v'}) / (w({u, v})w({u', v'}))`.
* `Papers.arxiv_2304_06407.ExperimentGraph.card_inter_repSparseEdges_le_two`:
  Lemma (`\label{struct_lemma}`, `main.tex:383-413`) — at most two edges of `χ` cross between
  distinct `c₀`-isolated edges `{u, v}` and `{u', v'}`.
* `Papers.arxiv_2304_06407.ExperimentGraph.card_repSparseEdges_le`:
  Lemma (`\label{lem:boundchi}`, `main.tex:415-421`) — `|E(χ)| ≤ |R| - 1`.
* `Papers.arxiv_2304_06407.ExperimentGraph.dimension_le_div_sqrt_two_of_isEdgeMinimum`:
  Theorem (`main.tex:423-436`) — `μ ≤ n / √2` for edge-minimum valid experiment graphs with
  `n > 4`.
* `Papers.arxiv_2304_06407.ExperimentGraph.dimension_le_div_sqrt_two` and
  `Papers.arxiv_2304_06407.ExperimentGraph.not_dimension_ge_div_sqrt_two`:
  Theorem 1 (`\label{main_thm}`, `main.tex:221-224`, `198`) — no `n > 4` vertex valid experiment
  graph has dimension `d ≥ n / √2`.
-/

public section

namespace Papers.arxiv_2304_06407

namespace ExperimentGraph

universe u

variable {V : Type u}

/-! ### Construction of the representative sparse graph `χ` (`main.tex:367-371`) -/

/-- Whether vertex `u` has a neighbor `w ∈ U = multiColorVertices c₀` with `c({u, w}, u) = i`. -/
def hasMultiNeighborOfColor [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (u : V) (i : ℕ) :
    Prop :=
  ∃ w ∈ G.multiColorVertices c₀, ∃ h : G.graph.Adj u w, G.halfColor ⟨(u, w), h⟩ = i

/-- Colors `i ∈ G.feasibleMonoColors` for which `u` has no neighbor `w ∈ U` with
`c({u, w}, u) = i` (`main.tex:367`). -/
noncomputable def uncoveredColors [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (u : V) :
    Finset ℕ := by
  classical
  exact G.feasibleMonoColors.filter (fun i ↦ ¬ G.hasMultiNeighborOfColor c₀ u i)

/-- Membership in `uncoveredColors c₀ u`. -/
theorem mem_uncoveredColors_iff [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (u : V) (i : ℕ) :
    i ∈ G.uncoveredColors c₀ u ↔
      i ∈ G.feasibleMonoColors ∧ ¬ G.hasMultiNeighborOfColor c₀ u i := by
  classical
  simp [uncoveredColors]

/-- Arbitrary chosen monochromatic edge of color `i` incident on `u` (when
`i ∈ G.feasibleMonoColors`, guaranteed by `obs:monoedge`, `main.tex:367`). -/
noncomputable def chosenMonoEdge [Fintype V] (G : ExperimentGraph V) (u : V) (i : ℕ) :
    Sym2 V := by
  classical
  have : Nonempty V := ⟨u⟩
  exact if hi : i ∈ G.feasibleMonoColors then
    (G.exists_monochromatic_edge_of_mem_feasibleMonoColors u hi).choose
  else s(u, u)

/-- Specification of `chosenMonoEdge`: for `i ∈ G.feasibleMonoColors`, `chosenMonoEdge u i` is a
monochromatic edge of color `i` incident on `u`. -/
theorem chosenMonoEdge_spec [Fintype V] (G : ExperimentGraph V) (u : V) {i : ℕ}
    (hi : i ∈ G.feasibleMonoColors) :
    G.IsMonoEdgeOfColor (G.chosenMonoEdge u i) i ∧ u ∈ G.chosenMonoEdge u i := by
  classical
  have : Nonempty V := ⟨u⟩
  simp only [chosenMonoEdge, hi, ↓reduceDIte]
  exact (G.exists_monochromatic_edge_of_mem_feasibleMonoColors u hi).choose_spec

/-- The edge set `E(χ_u)` of the representative sparse graph from `u` (`main.tex:367`). -/
noncomputable def repSparseEdgesFrom [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (u : V) :
    Finset (Sym2 V) := by
  classical
  exact (G.uncoveredColors c₀ u).image (G.chosenMonoEdge u)

/-- Membership in `E(χ_u)`. -/
theorem mem_repSparseEdgesFrom_iff [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (u : V)
    (e : Sym2 V) :
    e ∈ G.repSparseEdgesFrom c₀ u ↔
      ∃ i ∈ G.uncoveredColors c₀ u, G.chosenMonoEdge u i = e := by
  classical
  simp [repSparseEdgesFrom]

/-- The edge set `E(χ) = E(χ_u) ∪ E(χ_v)` of the representative sparse graph (`main.tex:371`). -/
noncomputable def repSparseEdges [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (u v : V) :
    Finset (Sym2 V) := by
  classical
  exact G.repSparseEdgesFrom c₀ u ∪ G.repSparseEdgesFrom c₀ v

/-- Symmetry of `E(χ)` in `(u, v)`. -/
theorem repSparseEdges_comm [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (u v : V) :
    G.repSparseEdges c₀ u v = G.repSparseEdges c₀ v u := by
  classical
  exact Finset.union_comm _ _

/-- Membership in `E(χ)`. -/
theorem mem_repSparseEdges_iff [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) (u v : V)
    (e : Sym2 V) :
    e ∈ G.repSparseEdges c₀ u v ↔
      e ∈ G.repSparseEdgesFrom c₀ u ∨ e ∈ G.repSparseEdgesFrom c₀ v := by
  classical
  simp [repSparseEdges]

/-- Every edge in `E(χ_u)` lies inside `G[R]` (both endpoints belong to `unitColorVertices c₀`). -/
theorem endpoints_mem_unitColorVertices_of_mem_repSparseEdgesFrom [Fintype V]
    (G : ExperimentGraph V) {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors) {u : V}
    (huR : u ∈ G.unitColorVertices c₀) {e : Sym2 V} (he : e ∈ G.repSparseEdgesFrom c₀ u)
    {x : V} (hx : x ∈ e) :
    x ∈ G.unitColorVertices c₀ := by
  have : Nonempty V := ⟨u⟩
  obtain ⟨i, hi_unc, rfl⟩ := (G.mem_repSparseEdgesFrom_iff c₀ u e).mp he
  obtain ⟨hi_feas, hnoU⟩ := (G.mem_uncoveredColors_iff c₀ u i).mp hi_unc
  obtain ⟨hmono, hu_mem⟩ := G.chosenMonoEdge_spec u hi_feas
  by_cases hxu : x = u
  · exact hxu ▸ huR
  · rcases G.mem_unitColorVertices_or_multiColorVertices hc₀ x with hxR | hxU
    · exact hxR
    · exfalso
      have he_eq : G.chosenMonoEdge u i = s(u, x) := by
        have h1 := Sym2.other_spec hu_mem
        have hx_in : x ∈ s(u, hu_mem.other) := h1.symm ▸ hx
        rcases Sym2.mem_iff.mp hx_in with h2 | h2
        · exact (hxu h2).elim
        · rw [h2]; exact h1.symm
      have hadj : G.graph.Adj u x := G.graph.mem_edgeSet.mp (he_eq ▸ hmono.mem_edgeSet)
      have hcol : G.halfColor ⟨(u, x), hadj⟩ = i := by
        rw [← G.colorAt_mk_left hadj]
        exact (G.colorAt_congr he_eq.symm (G.graph.mem_edgeSet.mpr hadj) hmono.mem_edgeSet
          (Sym2.mem_mk_left u x) hu_mem).trans (hmono.colorAt_eq hmono.mem_edgeSet hu_mem)
      exact hnoU ⟨x, hxU, hadj, hcol⟩

/-- `|E(χ_u)| = |uncoveredColors c₀ u|` and `μ ≤ |U| + |E(χ_u)|` (`main.tex:378`). -/
private theorem dimension_le_card_multi_add_repSparseEdgesFrom [Fintype V]
    {G : ExperimentGraph V} (hG : G.IsValid) (c₀ : ℕ) (u : V) :
    G.dimension ≤ (G.multiColorVertices c₀).card + (G.repSparseEdgesFrom c₀ u).card := by
  classical
  have : Nonempty V := ⟨u⟩
  have hcard_chi : (G.repSparseEdgesFrom c₀ u).card = (G.uncoveredColors c₀ u).card := by
    unfold repSparseEdgesFrom
    refine Finset.card_image_of_injOn ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (G.chosenMonoEdge_spec u ((G.mem_uncoveredColors_iff c₀ u i₁).mp hi₁).1).1
    have h2 := (G.chosenMonoEdge_spec u ((G.mem_uncoveredColors_iff c₀ u i₂).mp hi₂).1).1
    exact h1.eq_color (hEq ▸ h2)
  set cov := G.feasibleMonoColors \ G.uncoveredColors c₀ u
  have hcov_has : ∀ i ∈ cov, G.hasMultiNeighborOfColor c₀ u i := by
    intro i hi
    have hiF : i ∈ G.feasibleMonoColors := (Finset.mem_sdiff.mp hi).1
    have hni : i ∉ G.uncoveredColors c₀ u := (Finset.mem_sdiff.mp hi).2
    by_contra hno
    exact hni ((G.mem_uncoveredColors_iff c₀ u i).mpr ⟨hiF, hno⟩)
  let g : ℕ → V := fun i ↦ if hi : i ∈ cov then (hcov_has i hi).choose else u
  have hg_mem : ∀ i ∈ cov, g i ∈ G.multiColorVertices c₀ := by
    intro i hi
    simp only [g, hi, ↓reduceDIte]
    exact (hcov_has i hi).choose_spec.1
  have hg_inj : Set.InjOn g (cov : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (hcov_has i₁ (Finset.mem_coe.mp hi₁)).choose_spec.2
    have h2 := (hcov_has i₂ (Finset.mem_coe.mp hi₂)).choose_spec.2
    have hg1 : g i₁ = (hcov_has i₁ (Finset.mem_coe.mp hi₁)).choose := by
      simp [g, Finset.mem_coe.mp hi₁]
    have hg2 : g i₂ = (hcov_has i₂ (Finset.mem_coe.mp hi₂)).choose := by
      simp [g, Finset.mem_coe.mp hi₂]
    obtain ⟨hadj₁, hc₁⟩ := h1
    obtain ⟨hadj₂, hc₂⟩ := h2
    have hweq : (hcov_has i₁ (Finset.mem_coe.mp hi₁)).choose =
        (hcov_has i₂ (Finset.mem_coe.mp hi₂)).choose := hg1.symm.trans (hEq.trans hg2)
    have hd_eq : (⟨(u, (hcov_has i₁ (Finset.mem_coe.mp hi₁)).choose), hadj₁⟩ : G.graph.Dart) =
        ⟨(u, (hcov_has i₂ (Finset.mem_coe.mp hi₂)).choose), hadj₂⟩ := by
      ext
      · rfl
      · exact hweq
    exact hc₁.symm.trans ((congrArg G.halfColor hd_eq).trans hc₂)
  have hcov_le : cov.card ≤ (G.multiColorVertices c₀).card := by
    calc cov.card
        = (cov.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (G.multiColorVertices c₀).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
  have hsub : G.uncoveredColors c₀ u ⊆ G.feasibleMonoColors :=
    fun i hi ↦ ((G.mem_uncoveredColors_iff c₀ u i).mp hi).1
  have hsum : cov.card + (G.uncoveredColors c₀ u).card = G.feasibleMonoColors.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
  rw [hG.dimension_eq_card_feasibleMonoColors, hcard_chi]
  omega

/-- For a `c₀`-isolated edge `{u, v}`, `chosenMonoEdge u c₀ = s(u, v)` and
`s(u, v) ∈ E(χ_u)`. -/
private theorem pair_mem_repSparseEdgesFrom [Fintype V] (G : ExperimentGraph V) {c₀ : ℕ}
    (hc₀ : c₀ ∈ G.feasibleMonoColors) {u v : V} (huv : G.IsColorIsolatedOfColor s(u, v) c₀) :
    G.chosenMonoEdge u c₀ = s(u, v) ∧ s(u, v) ∈ G.repSparseEdgesFrom c₀ u := by
  have hdu : G.colorDegree u c₀ = 1 := huv.colorDegree_eq_one (Sym2.mem_mk_left u v)
  have hcard1 : (G.incidentColorEdges u c₀).card = 1 := by
    rw [← G.colorDegree_eq_card_incidentColorEdges u c₀, hdu]
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
  have huv_inc : s(u, v) ∈ G.incidentColorEdges u c₀ :=
    (G.mem_incidentColorEdges_iff u c₀ s(u, v)).mpr
      ⟨huv.isMonoEdgeOfColor.mem_edgeSet, Sym2.mem_mk_left u v,
        huv.isMonoEdgeOfColor.colorAt_eq huv.isMonoEdgeOfColor.mem_edgeSet (Sym2.mem_mk_left u v)⟩
  obtain ⟨hmono, hu_mem⟩ := G.chosenMonoEdge_spec u hc₀
  have hch_inc : G.chosenMonoEdge u c₀ ∈ G.incidentColorEdges u c₀ :=
    (G.mem_incidentColorEdges_iff u c₀ (G.chosenMonoEdge u c₀)).mpr
      ⟨hmono.mem_edgeSet, hu_mem, hmono.colorAt_eq hmono.mem_edgeSet hu_mem⟩
  have hch_eq : G.chosenMonoEdge u c₀ = s(u, v) :=
    (Finset.mem_singleton.mp (hg ▸ hch_inc)).trans (Finset.mem_singleton.mp (hg ▸ huv_inc)).symm
  have hnoU : ¬ G.hasMultiNeighborOfColor c₀ u c₀ := by
    rintro ⟨w, hwU, hadj, hc⟩
    have huw_inc : s(u, w) ∈ G.incidentColorEdges u c₀ :=
      (G.mem_incidentColorEdges_iff u c₀ s(u, w)).mpr
        ⟨G.graph.mem_edgeSet.mpr hadj, Sym2.mem_mk_left u w, by rwa [G.colorAt_mk_left hadj]⟩
    have huw_eq : s(u, w) = s(u, v) :=
      (Finset.mem_singleton.mp (hg ▸ huw_inc)).trans (Finset.mem_singleton.mp (hg ▸ huv_inc)).symm
    have hwu : w = v := by
      rcases Sym2.eq_iff.mp huw_eq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (G.graph.ne_of_adj (G.graph.mem_edgeSet.mp huv.isMonoEdgeOfColor.mem_edgeSet)
          h1).elim
    have hdv1 : G.colorDegree v c₀ = 1 := huv.colorDegree_eq_one (Sym2.mem_mk_right u v)
    have hdv2 : 2 ≤ G.colorDegree v c₀ := (G.mem_multiColorVertices_iff c₀ v).mp (hwu ▸ hwU)
    omega
  refine ⟨hch_eq, (G.mem_repSparseEdgesFrom_iff c₀ u s(u, v)).mpr ?_⟩
  exact ⟨c₀, (G.mem_uncoveredColors_iff c₀ u c₀).mpr ⟨hc₀, hnoU⟩, hch_eq⟩

/-- `E(χ_u) ∩ E(χ_v) = {s(u, v)}` (`main.tex:378`). -/
theorem mem_repSparseEdgesFrom_inter_iff [Fintype V] (G : ExperimentGraph V) {c₀ : ℕ}
    (hc₀ : c₀ ∈ G.feasibleMonoColors) {u v : V} (huv : G.IsColorIsolatedOfColor s(u, v) c₀)
    (e : Sym2 V) :
    (e ∈ G.repSparseEdgesFrom c₀ u ∧ e ∈ G.repSparseEdgesFrom c₀ v) ↔ e = s(u, v) := by
  have hne : u ≠ v := G.graph.ne_of_adj (G.graph.mem_edgeSet.mp huv.isMonoEdgeOfColor.mem_edgeSet)
  constructor
  · rintro ⟨hu_mem, hv_mem⟩
    obtain ⟨i, hi, rfl⟩ := (G.mem_repSparseEdgesFrom_iff c₀ u e).mp hu_mem
    obtain ⟨j, hj, hj_eq⟩ := (G.mem_repSparseEdgesFrom_iff c₀ v _).mp hv_mem
    have hu_in : u ∈ G.chosenMonoEdge u i :=
      (G.chosenMonoEdge_spec u ((G.mem_uncoveredColors_iff c₀ u i).mp hi).1).2
    have hv_in : v ∈ G.chosenMonoEdge u i :=
      hj_eq ▸ (G.chosenMonoEdge_spec v ((G.mem_uncoveredColors_iff c₀ v j).mp hj).1).2
    have hspec := Sym2.other_spec hu_in
    have hv_in' : v ∈ s(u, hu_in.other) := hspec.symm ▸ hv_in
    rcases Sym2.mem_iff.mp hv_in' with h1 | h2
    · exact (hne h1.symm).elim
    · rw [← h2] at hspec; exact hspec.symm
  · rintro rfl
    refine ⟨(G.pair_mem_repSparseEdgesFrom hc₀ huv).2, ?_⟩
    have hvu : G.IsColorIsolatedOfColor s(v, u) c₀ := by rwa [Sym2.eq_swap]
    have hmem := (G.pair_mem_repSparseEdgesFrom hc₀ hvu).2
    rwa [Sym2.eq_swap] at hmem

/-- Lemma (`\label{lem:sumoftwo}`, `main.tex:373-380`): `2μ ≤ 2|U| + |E(χ)| + 1`. -/
theorem two_mul_dimension_le_sum [Fintype V] {G : ExperimentGraph V} (hG : G.IsValid)
    {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors) {u v : V}
    (huv : G.IsColorIsolatedOfColor s(u, v) c₀) :
    2 * G.dimension ≤ 2 * (G.multiColorVertices c₀).card + (G.repSparseEdges c₀ u v).card + 1 := by
  classical
  have hu := G.dimension_le_card_multi_add_repSparseEdgesFrom hG c₀ u
  have hv := G.dimension_le_card_multi_add_repSparseEdgesFrom hG c₀ v
  have hinter_eq : G.repSparseEdgesFrom c₀ u ∩ G.repSparseEdgesFrom c₀ v = {s(u, v)} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact G.mem_repSparseEdgesFrom_inter_iff hc₀ huv e
  have hinter : (G.repSparseEdgesFrom c₀ u ∩ G.repSparseEdgesFrom c₀ v).card = 1 := by
    rw [hinter_eq, Finset.card_singleton]
  have hunion :
      (G.repSparseEdges c₀ u v).card + 1 =
        (G.repSparseEdgesFrom c₀ u).card + (G.repSparseEdgesFrom c₀ v).card := by
    unfold repSparseEdges
    rw [← hinter]
    exact Finset.card_union_add_card_inter _ _
  omega

/-! ### Observation (`main.tex:393-408`) and Lemma `struct_lemma` (`main.tex:383-413`) -/

/-- Helper: two distinct `c₀`-isolated edges `s(u, v)` and `s(u', v')` have four pairwise distinct
endpoints. -/
private theorem four_vertices_distinct [Fintype V] (G : ExperimentGraph V) {c₀ : ℕ}
    {u v u' v' : V} (huv : G.IsColorIsolatedOfColor s(u, v) c₀)
    (hu'v' : G.IsColorIsolatedOfColor s(u', v') c₀) (hne : s(u', v') ≠ s(u, v)) :
    u ≠ v ∧ u' ≠ v' ∧ u ≠ u' ∧ u ≠ v' ∧ v ≠ u' ∧ v ≠ v' := by
  have h1 : u ≠ v := G.graph.ne_of_adj (G.graph.mem_edgeSet.mp huv.isMonoEdgeOfColor.mem_edgeSet)
  have h2 : u' ≠ v' :=
    G.graph.ne_of_adj (G.graph.mem_edgeSet.mp hu'v'.isMonoEdgeOfColor.mem_edgeSet)
  have hu_mem := (G.mem_colorIsolatedEdgesOfColor_iff c₀ s(u, v)).mpr huv
  have hu'_mem := (G.mem_colorIsolatedEdgesOfColor_iff c₀ s(u', v')).mpr hu'v'
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · intro heq; subst heq
    exact hne (G.eq_of_mem_colorIsolatedEdgesOfColor hu'_mem hu_mem
      (Sym2.mem_mk_left u v') (Sym2.mem_mk_left u v))
  · intro heq; subst heq
    exact hne (G.eq_of_mem_colorIsolatedEdgesOfColor hu'_mem hu_mem
      (Sym2.mem_mk_right u' u) (Sym2.mem_mk_left u v))
  · intro heq; subst heq
    exact hne (G.eq_of_mem_colorIsolatedEdgesOfColor hu'_mem hu_mem
      (Sym2.mem_mk_left v v') (Sym2.mem_mk_right u v))
  · intro heq; subst heq
    exact hne (G.eq_of_mem_colorIsolatedEdgesOfColor hu'_mem hu_mem
      (Sym2.mem_mk_right u' v) (Sym2.mem_mk_right u v))

/-- Auxiliary set of `c₀`-monochromatic perfect matchings on `G[U]`, used to factor `w(vc')` and
`w(vc)` in Observation (`main.tex:393-408`). -/
private noncomputable def monoMatchingsOnMulti [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter (fun P_U : Finset (Sym2 V) ↦
    (∀ e ∈ P_U, G.IsMonoEdgeOfColor e c₀ ∧ ∀ x ∈ e, x ∈ G.multiColorVertices c₀) ∧
    ∀ w ∈ G.multiColorVertices c₀, ∃! e, e ∈ P_U ∧ w ∈ e)

private theorem mem_monoMatchingsOnMulti_iff [Fintype V] (G : ExperimentGraph V) (c₀ : ℕ)
    (P_U : Finset (Sym2 V)) :
    P_U ∈ G.monoMatchingsOnMulti c₀ ↔
      (∀ e ∈ P_U, G.IsMonoEdgeOfColor e c₀ ∧ ∀ x ∈ e, x ∈ G.multiColorVertices c₀) ∧
      ∀ w ∈ G.multiColorVertices c₀, ∃! e, e ∈ P_U ∧ w ∈ e := by
  classical
  simp [monoMatchingsOnMulti]

/-- Observation (`main.tex:393-408`): when `{u, u'}, {u, v'}, {v, v'} ∈ E(χ)` have colors
`i, j, k`, the vertex coloring `vc` assigning `i` to `{u, u'}`, `k` to `{v, v'}`, and `c₀` to
all remaining vertices satisfies
`w(vc) / w(vc') = (w({u, u'}) * w({v, v'})) / (w({u, v}) * w({u', v'}))`. -/
theorem coloringWeight_ratio_eq [Fintype V] {G : ExperimentGraph V} (hmin : G.IsEdgeMinimum)
    {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors) {u v u' v' : V}
    (huv : G.IsColorIsolatedOfColor s(u, v) c₀)
    (hu'v' : G.IsColorIsolatedOfColor s(u', v') c₀)
    (hne : s(u', v') ≠ s(u, v))
    {i j k : ℕ}
    (hi_unc : i ∈ G.uncoveredColors c₀ u) (hi_eq : G.chosenMonoEdge u i = s(u, u'))
    (hj_unc : j ∈ G.uncoveredColors c₀ u) (hj_eq : G.chosenMonoEdge u j = s(u, v'))
    (hk_unc : k ∈ G.uncoveredColors c₀ v) (hk_eq : G.chosenMonoEdge v k = s(v, v')) :
    let vc : V → ℕ := fun x ↦ by
      classical
      exact if x = u ∨ x = u' then i else if x = v ∨ x = v' then k else c₀
    let vc' : V → ℕ := fun _ ↦ c₀
    G.coloringWeight vc / G.coloringWeight vc' =
      (G.edgeWeight s(u, u') * G.edgeWeight s(v, v')) /
        (G.edgeWeight s(u, v) * G.edgeWeight s(u', v')) := by
  classical
  have : Nonempty V := ⟨u⟩
  obtain ⟨huv_ne, hu'v'_ne, huu'_ne, huv'_ne, hvu'_ne, hvv'_ne⟩ :=
    G.four_vertices_distinct huv hu'v' hne
  -- Basic color facts: i ≠ j, i ≠ c₀, k ≠ c₀, and monochromatic edge facts.
  have hi_mono : G.IsMonoEdgeOfColor s(u, u') i :=
    hi_eq ▸ (G.chosenMonoEdge_spec u ((G.mem_uncoveredColors_iff c₀ u i).mp hi_unc).1).1
  have hj_mono : G.IsMonoEdgeOfColor s(u, v') j :=
    hj_eq ▸ (G.chosenMonoEdge_spec u ((G.mem_uncoveredColors_iff c₀ u j).mp hj_unc).1).1
  have hk_mono : G.IsMonoEdgeOfColor s(v, v') k :=
    hk_eq ▸ (G.chosenMonoEdge_spec v ((G.mem_uncoveredColors_iff c₀ v k).mp hk_unc).1).1
  have hij : i ≠ j := by
    intro hEq
    have hpair : s(u, u') = s(u, v') := hi_eq.symm.trans (hEq ▸ hj_eq)
    rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hu'v'_ne h2
    · exact huv'_ne h1
  have hic₀ : i ≠ c₀ := by
    intro hEq
    have hch := (G.pair_mem_repSparseEdgesFrom hc₀ huv).1
    have hpair : s(u, u') = s(u, v) := hi_eq.symm.trans (hEq ▸ hch)
    rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hvu'_ne h2.symm
    · exact huv_ne h1
  -- Set up M, M', M₀, U, R, W.
  set M := G.colorIsolatedEdgesOfColor c₀
  set M' := (M.erase s(u, v)).erase s(u', v')
  set M₀ := insert s(u, u') (insert s(v, v') M')
  set U := G.multiColorVertices c₀
  set R := G.unitColorVertices c₀
  set MU := G.monoMatchingsOnMulti c₀
  set W : ℂ := ∑ P_U ∈ MU, G.matchingWeight P_U
  intro vc vc'
  have huv_in_M : s(u, v) ∈ M := (G.mem_colorIsolatedEdgesOfColor_iff c₀ s(u, v)).mpr huv
  have hu'v'_in_M : s(u', v') ∈ M := (G.mem_colorIsolatedEdgesOfColor_iff c₀ s(u', v')).mpr hu'v'
  have hu_in_R : u ∈ R := (G.mem_unitColorVertices_iff c₀ u).mpr
    (huv.colorDegree_eq_one (Sym2.mem_mk_left u v))
  have hv_in_R : v ∈ R := (G.mem_unitColorVertices_iff c₀ v).mpr
    (huv.colorDegree_eq_one (Sym2.mem_mk_right u v))
  have hu'_in_R : u' ∈ R := (G.mem_unitColorVertices_iff c₀ u').mpr
    (hu'v'.colorDegree_eq_one (Sym2.mem_mk_left u' v'))
  have hv'_in_R : v' ∈ R := (G.mem_unitColorVertices_iff c₀ v').mpr
    (hu'v'.colorDegree_eq_one (Sym2.mem_mk_right u' v'))
  have hM_in_R : ∀ e ∈ M, ∀ x ∈ e, x ∈ R := fun e he x hx ↦
    (G.mem_unitColorVertices_iff c₀ x).mpr
      (((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp he).colorDegree_eq_one hx)
  have hM₀_in_R : ∀ e ∈ M₀, ∀ x ∈ e, x ∈ R := by
    intro e he x hx
    simp only [M₀, M', Finset.mem_insert, Finset.mem_erase] at he
    rcases he with rfl | rfl | ⟨_, _, heM⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · exact hM_in_R e heM x hx
  have hdisj_RU : Disjoint R U := G.disjoint_unitColorVertices_multiColorVertices c₀
  have hM_disj_PU : ∀ P_U ∈ MU, Disjoint M P_U := by
    intro P_U hPU
    rw [Finset.disjoint_left]
    intro e heM heU
    have hPU_spec := ((G.mem_monoMatchingsOnMulti_iff c₀ P_U).mp hPU).1 e heU
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp hdisj_RU (hM_in_R s(a, b) heM a (Sym2.mem_mk_left a b))
        (hPU_spec.2 a (Sym2.mem_mk_left a b))
  have hM₀_disj_PU : ∀ P_U ∈ MU, Disjoint M₀ P_U := by
    intro P_U hPU
    rw [Finset.disjoint_left]
    intro e heM₀ heU
    have hPU_spec := ((G.mem_monoMatchingsOnMulti_iff c₀ P_U).mp hPU).1 e heU
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp hdisj_RU (hM₀_in_R s(a, b) heM₀ a (Sym2.mem_mk_left a b))
        (hPU_spec.2 a (Sym2.mem_mk_left a b))
  -- Step 1: Factor w(vc') = W * w(M).
  have hw_vc' : G.coloringWeight vc' = W * G.matchingWeight M := by
    rw [coloringWeight_eq_sum, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun P_U _ ↦ M ∪ P_U) ?_ ?_ ?_ ?_
    · intro P_U hPU
      obtain ⟨hPU_edges, hPU_pm⟩ := (G.mem_monoMatchingsOnMulti_iff c₀ P_U).mp hPU
      rw [mem_matchingsOfColoring_iff, inducesColoring_iff, isPerfectMatching_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with heM | heU
        · exact ((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp heM).isMonoEdgeOfColor.mem_edgeSet
        · exact (hPU_edges e heU).1.mem_edgeSet
      · intro x
        rcases G.mem_unitColorVertices_or_multiColorVertices hc₀ x with hxR | hxU
        · obtain ⟨e, ⟨heM, hxe⟩, heu⟩ :=
            G.existsUnique_colorIsolatedEdge_of_mem_unitColorVertices hmin hxR
          refine ⟨e, ⟨Finset.mem_union_left _ heM, hxe⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
          rcases Finset.mem_union.mp hf with hfM | hfU
          · exact heu f ⟨hfM, hxf⟩
          · exact (Finset.disjoint_left.mp hdisj_RU hxR ((hPU_edges f hfU).2 x hxf)).elim
        · obtain ⟨e, ⟨heU, hxe⟩, heu⟩ := hPU_pm x hxU
          refine ⟨e, ⟨Finset.mem_union_right _ heU, hxe⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
          rcases Finset.mem_union.mp hf with hfM | hfU
          · exact (Finset.disjoint_left.mp hdisj_RU (hM_in_R f hfM x hxf) hxU).elim
          · exact heu f ⟨hfU, hxf⟩
      · intro x e he heE hxe
        rcases Finset.mem_union.mp he with heM | heU
        · exact ((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp heM).isMonoEdgeOfColor.colorAt_eq
            heE hxe
        · exact (hPU_edges e heU).1.colorAt_eq heE hxe
    · intro P₁ hP₁ P₂ hP₂ hEq
      have h1 := Finset.union_sdiff_cancel_left (hM_disj_PU P₁ hP₁)
      have h2 := Finset.union_sdiff_cancel_left (hM_disj_PU P₂ hP₂)
      rw [← h1, ← h2, hEq]
    · intro P hP
      have hP' := (G.mem_matchingsOfColoring_iff vc' P).mp hP
      have hM_sub : M ⊆ P := by
        intro e heM
        have hiso := (G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp heM
        have heE := hiso.isMonoEdgeOfColor.mem_edgeSet
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨f, hfP, haf⟩ := hP'.isPerfectMatching.exists_mem a
          have hfE := hP'.isPerfectMatching.subset_edgeSet hfP
          have hcf : G.colorAt hfE haf = c₀ := hP'.colorAt_eq hfP hfE haf
          have hd1 : G.colorDegree a c₀ = 1 := hiso.colorDegree_eq_one (Sym2.mem_mk_left a b)
          have hcard1 : (G.incidentColorEdges a c₀).card = 1 := by
            rw [← G.colorDegree_eq_card_incidentColorEdges a c₀, hd1]
          obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
          have hf_inc : f ∈ G.incidentColorEdges a c₀ :=
            (G.mem_incidentColorEdges_iff a c₀ f).mpr ⟨hfE, haf, hcf⟩
          have he_inc : s(a, b) ∈ G.incidentColorEdges a c₀ :=
            (G.mem_incidentColorEdges_iff a c₀ s(a, b)).mpr
              ⟨heE, Sym2.mem_mk_left a b,
                hiso.isMonoEdgeOfColor.colorAt_eq heE (Sym2.mem_mk_left a b)⟩
          have hfeq : f = s(a, b) :=
            (Finset.mem_singleton.mp (hg ▸ hf_inc)).trans
              (Finset.mem_singleton.mp (hg ▸ he_inc)).symm
          exact hfeq ▸ hfP
      refine ⟨P \ M, ?_, Finset.union_sdiff_of_subset hM_sub⟩
      rw [G.mem_monoMatchingsOnMulti_iff c₀]
      refine ⟨fun e he ↦ ?_, fun w hwU ↦ ?_⟩
      · obtain ⟨heP, henM⟩ := Finset.mem_sdiff.mp he
        have heE := hP'.isPerfectMatching.subset_edgeSet heP
        refine ⟨(G.isMonoEdgeOfColor_iff e c₀).mpr
          ⟨heE, fun x hx ↦ hP'.colorAt_eq heP heE hx⟩, fun x hx ↦ ?_⟩
        rcases G.mem_unitColorVertices_or_multiColorVertices hc₀ x with hxR | hxU
        · obtain ⟨f, ⟨hfM, hxf⟩, _⟩ :=
            G.existsUnique_colorIsolatedEdge_of_mem_unitColorVertices hmin hxR
          have hef : e = f := hP'.isPerfectMatching.eq_of_mem_of_mem heP (hM_sub hfM) hx hxf
          exact (henM (hef ▸ hfM)).elim
        · exact hxU
      · obtain ⟨e, ⟨heP, hwe⟩, heu⟩ := ((G.isPerfectMatching_iff P).mp hP'.isPerfectMatching).2 w
        have henM : e ∉ M := fun heM ↦ Finset.disjoint_left.mp hdisj_RU (hM_in_R e heM w hwe) hwU
        refine ⟨e, ⟨Finset.mem_sdiff.mpr ⟨heP, henM⟩, hwe⟩,
          fun f ⟨hf, hwf⟩ ↦ heu f ⟨(Finset.mem_sdiff.mp hf).1, hwf⟩⟩
    · intro P_U hPU
      rw [matchingWeight_eq_prod, matchingWeight_eq_prod, matchingWeight_eq_prod,
        Finset.prod_union (hM_disj_PU P_U hPU), mul_comm]
  -- Helper: vertices matched by M' are precisely R \ {u, v, u', v'}.
  have hM'_not_four : ∀ e ∈ M', ∀ x ∈ e, x ≠ u ∧ x ≠ v ∧ x ≠ u' ∧ x ≠ v' := by
    intro e heM' x hx
    have heM : e ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp heM').2).2
    have hne1 : e ≠ s(u', v') := (Finset.mem_erase.mp heM').1
    have hne2 : e ≠ s(u, v) := (Finset.mem_erase.mp (Finset.mem_erase.mp heM').2).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hEq
      exact hne2 (G.eq_of_mem_colorIsolatedEdgesOfColor heM huv_in_M (hEq ▸ hx)
        (Sym2.mem_mk_left u v))
    · intro hEq
      exact hne2 (G.eq_of_mem_colorIsolatedEdgesOfColor heM huv_in_M (hEq ▸ hx)
        (Sym2.mem_mk_right u v))
    · intro hEq
      exact hne1 (G.eq_of_mem_colorIsolatedEdgesOfColor heM hu'v'_in_M (hEq ▸ hx)
        (Sym2.mem_mk_left u' v'))
    · intro hEq
      exact hne1 (G.eq_of_mem_colorIsolatedEdgesOfColor heM hu'v'_in_M (hEq ▸ hx)
        (Sym2.mem_mk_right u' v'))
  -- Disjointness between {u, u'} and {v, v'}.
  have hdisj_uu'_vv' : ∀ x : V, ¬ ((x = u ∨ x = u') ∧ (x = v ∨ x = v')) := by
    rintro x ⟨h1 | h1, h2 | h2⟩
    · exact huv_ne (h1.symm.trans h2)
    · exact huv'_ne (h1.symm.trans h2)
    · exact hvu'_ne (h2.symm.trans h1)
    · exact hu'v'_ne (h1.symm.trans h2)
  -- Step 2: Factor w(vc) = W * w(M₀).
  have hw_vc : G.coloringWeight vc = W * G.matchingWeight M₀ := by
    rw [coloringWeight_eq_sum, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun P_U _ ↦ M₀ ∪ P_U) ?_ ?_ ?_ ?_
    · intro P_U hPU
      obtain ⟨hPU_edges, hPU_pm⟩ := (G.mem_monoMatchingsOnMulti_iff c₀ P_U).mp hPU
      rw [mem_matchingsOfColoring_iff, inducesColoring_iff, isPerfectMatching_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with heM₀ | heU
        · simp only [M₀, M', Finset.mem_insert, Finset.mem_erase] at heM₀
          rcases heM₀ with rfl | rfl | ⟨_, _, heM⟩
          · exact hi_mono.mem_edgeSet
          · exact hk_mono.mem_edgeSet
          · exact ((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp heM).isMonoEdgeOfColor.mem_edgeSet
        · exact (hPU_edges e heU).1.mem_edgeSet
      · intro x
        by_cases hxu : x = u ∨ x = u'
        · refine ⟨s(u, u'), ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
            Sym2.mem_iff.mpr hxu⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
          rcases Finset.mem_union.mp hf with hfM₀ | hfU
          · simp only [M₀, Finset.mem_insert] at hfM₀
            rcases hfM₀ with rfl | rfl | hfM'
            · rfl
            · exact (hdisj_uu'_vv' x ⟨hxu, Sym2.mem_iff.mp hxf⟩).elim
            · have h4 := hM'_not_four f hfM' x hxf
              exact (hxu.elim h4.1 h4.2.2.1).elim
          · have hxR : x ∈ R := hxu.elim (fun h ↦ h ▸ hu_in_R) (fun h ↦ h ▸ hu'_in_R)
            exact (Finset.disjoint_left.mp hdisj_RU hxR ((hPU_edges f hfU).2 x hxf)).elim
        · by_cases hxv : x = v ∨ x = v'
          · refine ⟨s(v, v'), ⟨Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
              Sym2.mem_iff.mpr hxv⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
            rcases Finset.mem_union.mp hf with hfM₀ | hfU
            · simp only [M₀, Finset.mem_insert] at hfM₀
              rcases hfM₀ with rfl | rfl | hfM'
              · exact (hdisj_uu'_vv' x ⟨Sym2.mem_iff.mp hxf, hxv⟩).elim
              · rfl
              · have h4 := hM'_not_four f hfM' x hxf
                exact (hxv.elim h4.2.1 h4.2.2.2).elim
            · have hxR : x ∈ R := hxv.elim (fun h ↦ h ▸ hv_in_R) (fun h ↦ h ▸ hv'_in_R)
              exact (Finset.disjoint_left.mp hdisj_RU hxR ((hPU_edges f hfU).2 x hxf)).elim
          · rcases G.mem_unitColorVertices_or_multiColorVertices hc₀ x with hxR | hxU
            · obtain ⟨e, ⟨heM, hxe⟩, heu⟩ :=
                G.existsUnique_colorIsolatedEdge_of_mem_unitColorVertices hmin hxR
              have heM' : e ∈ M' := by
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, heM⟩⟩
                · intro hEq
                  rcases Sym2.mem_iff.mp (hEq ▸ hxe) with hx1 | hx2
                  · exact hxu (Or.inr hx1)
                  · exact hxv (Or.inr hx2)
                · intro hEq
                  rcases Sym2.mem_iff.mp (hEq ▸ hxe) with hx1 | hx2
                  · exact hxu (Or.inl hx1)
                  · exact hxv (Or.inl hx2)
              refine ⟨e, ⟨Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem heM')), hxe⟩,
                fun f ⟨hf, hxf⟩ ↦ ?_⟩
              rcases Finset.mem_union.mp hf with hfM₀ | hfU
              · simp only [M₀, Finset.mem_insert] at hfM₀
                rcases hfM₀ with rfl | rfl | hfM'
                · exact (hxu (Sym2.mem_iff.mp hxf)).elim
                · exact (hxv (Sym2.mem_iff.mp hxf)).elim
                · exact heu f ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hfM').2).2, hxf⟩
              · exact (Finset.disjoint_left.mp hdisj_RU hxR ((hPU_edges f hfU).2 x hxf)).elim
            · obtain ⟨e, ⟨heU, hxe⟩, heu⟩ := hPU_pm x hxU
              refine ⟨e, ⟨Finset.mem_union_right _ heU, hxe⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
              rcases Finset.mem_union.mp hf with hfM₀ | hfU
              · exact (Finset.disjoint_left.mp hdisj_RU (hM₀_in_R f hfM₀ x hxf) hxU).elim
              · exact heu f ⟨hfU, hxf⟩
      · intro x e he heE hxe
        rcases Finset.mem_union.mp he with heM₀ | heU
        · simp only [M₀, Finset.mem_insert] at heM₀
          rcases heM₀ with rfl | rfl | heM'
          · have h1 := hi_mono.colorAt_eq heE hxe
            have hxu : x = u ∨ x = u' := Sym2.mem_iff.mp hxe
            simpa only [vc, hxu, ↓reduceIte] using h1
          · have h1 := hk_mono.colorAt_eq heE hxe
            have hxv : x = v ∨ x = v' := Sym2.mem_iff.mp hxe
            have hnxu : ¬ (x = u ∨ x = u') := fun h ↦ hdisj_uu'_vv' x ⟨h, hxv⟩
            simpa only [vc, hnxu, hxv, ↓reduceIte] using h1
          · have heM : e ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp heM').2).2
            have h1 :=
              ((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp heM).isMonoEdgeOfColor.colorAt_eq
                heE hxe
            have h4 := hM'_not_four e heM' x hxe
            have hnxu : ¬ (x = u ∨ x = u') := fun h ↦ h.elim h4.1 h4.2.2.1
            have hnxv : ¬ (x = v ∨ x = v') := fun h ↦ h.elim h4.2.1 h4.2.2.2
            simpa only [vc, hnxu, hnxv, ↓reduceIte] using h1
        · have hxU : x ∈ U := (hPU_edges e heU).2 x hxe
          have h1 := (hPU_edges e heU).1.colorAt_eq heE hxe
          have hnxu : ¬ (x = u ∨ x = u') := by
            rintro (h | h)
            · exact Finset.disjoint_left.mp hdisj_RU hu_in_R (h ▸ hxU)
            · exact Finset.disjoint_left.mp hdisj_RU hu'_in_R (h ▸ hxU)
          have hnxv : ¬ (x = v ∨ x = v') := by
            rintro (h | h)
            · exact Finset.disjoint_left.mp hdisj_RU hv_in_R (h ▸ hxU)
            · exact Finset.disjoint_left.mp hdisj_RU hv'_in_R (h ▸ hxU)
          simpa only [vc, hnxu, hnxv, ↓reduceIte] using h1
    · intro P₁ hP₁ P₂ hP₂ hEq
      have h1 := Finset.union_sdiff_cancel_left (hM₀_disj_PU P₁ hP₁)
      have h2 := Finset.union_sdiff_cancel_left (hM₀_disj_PU P₂ hP₂)
      rw [← h1, ← h2, hEq]
    · intro P hP
      have hP' := (G.mem_matchingsOfColoring_iff vc P).mp hP
      -- First: M' ⊆ P.
      have hM'_sub : M' ⊆ P := by
        intro e heM'
        have heM : e ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp heM').2).2
        have hiso := (G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp heM
        have heE := hiso.isMonoEdgeOfColor.mem_edgeSet
        induction e using Sym2.ind with
        | _ a b =>
          have h4 := hM'_not_four s(a, b) heM' a (Sym2.mem_mk_left a b)
          have hvc_a : vc a = c₀ := by
            have h1 : ¬ (a = u ∨ a = u') := fun h ↦ h.elim h4.1 h4.2.2.1
            have h2 : ¬ (a = v ∨ a = v') := fun h ↦ h.elim h4.2.1 h4.2.2.2
            simp only [vc, h1, h2, ↓reduceIte]
          obtain ⟨f, hfP, haf⟩ := hP'.isPerfectMatching.exists_mem a
          have hfE := hP'.isPerfectMatching.subset_edgeSet hfP
          have hcf : G.colorAt hfE haf = c₀ := (hP'.colorAt_eq hfP hfE haf).trans hvc_a
          have hd1 : G.colorDegree a c₀ = 1 := hiso.colorDegree_eq_one (Sym2.mem_mk_left a b)
          have hcard1 : (G.incidentColorEdges a c₀).card = 1 := by
            rw [← G.colorDegree_eq_card_incidentColorEdges a c₀, hd1]
          obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
          have hf_inc : f ∈ G.incidentColorEdges a c₀ :=
            (G.mem_incidentColorEdges_iff a c₀ f).mpr ⟨hfE, haf, hcf⟩
          have he_inc : s(a, b) ∈ G.incidentColorEdges a c₀ :=
            (G.mem_incidentColorEdges_iff a c₀ s(a, b)).mpr
              ⟨heE, Sym2.mem_mk_left a b,
                hiso.isMonoEdgeOfColor.colorAt_eq heE (Sym2.mem_mk_left a b)⟩
          have hfeq : f = s(a, b) :=
            (Finset.mem_singleton.mp (hg ▸ hf_inc)).trans
              (Finset.mem_singleton.mp (hg ▸ he_inc)).symm
          exact hfeq ▸ hfP
      -- Second: s(u, u') ∈ P.
      have huu'_in_P : s(u, u') ∈ P := by
        obtain ⟨f, hfP, huf⟩ := hP'.isPerfectMatching.exists_mem u
        have hfE := hP'.isPerfectMatching.subset_edgeSet hfP
        set w := huf.other
        have hf_eq : s(u, w) = f := Sym2.other_spec huf
        have hadj : G.graph.Adj u w := by rwa [← G.graph.mem_edgeSet, hf_eq]
        have hvc_u : vc u = i := by simp [vc]
        have hc_uw : G.halfColor ⟨(u, w), hadj⟩ = i := by
          rw [← G.colorAt_mk_left hadj]
          exact (G.colorAt_congr hf_eq (G.graph.mem_edgeSet.mpr hadj) hfE
            (Sym2.mem_mk_left u w) huf).trans ((hP'.colorAt_eq hfP hfE huf).trans hvc_u)
        have hwR : w ∈ R := by
          rcases G.mem_unitColorVertices_or_multiColorVertices hc₀ w with hwR | hwU
          · exact hwR
          · exact (((G.mem_uncoveredColors_iff c₀ u i).mp hi_unc).2 ⟨w, hwU, hadj, hc_uw⟩).elim
        have hwu : w ≠ u := (G.graph.ne_of_adj hadj).symm
        have hwv : w ≠ v := by
          intro hEq
          have hadj_uv : G.graph.Adj u v := hEq ▸ hadj
          have hc_uv : G.halfColor ⟨(u, v), hadj_uv⟩ = c₀ := by
            rw [← G.colorAt_mk_left hadj_uv]
            exact huv.isMonoEdgeOfColor.colorAt_eq (G.graph.mem_edgeSet.mpr hadj_uv)
              (Sym2.mem_mk_left u v)
          have hsame : G.halfColor ⟨(u, w), hadj⟩ = G.halfColor ⟨(u, v), hadj_uv⟩ := by
            subst hEq; rfl
          exact hic₀ ((hsame.symm.trans hc_uw).symm.trans hc_uv)
        have hwv' : w ≠ v' := by
          intro hEq
          have hadj_uv' : G.graph.Adj u v' := hEq ▸ hadj
          have hc_uv' : G.halfColor ⟨(u, v'), hadj_uv'⟩ = j := by
            rw [← G.colorAt_mk_left hadj_uv']
            exact hj_mono.colorAt_eq (G.graph.mem_edgeSet.mpr hadj_uv') (Sym2.mem_mk_left u v')
          have hsame : G.halfColor ⟨(u, w), hadj⟩ = G.halfColor ⟨(u, v'), hadj_uv'⟩ := by
            subst hEq; rfl
          exact hij ((hsame.symm.trans hc_uw).symm.trans hc_uv')
        have hwu' : w = u' := by
          by_contra hne_u'
          obtain ⟨e, ⟨heM, hwe⟩, _⟩ :=
            G.existsUnique_colorIsolatedEdge_of_mem_unitColorVertices hmin hwR
          have heM' : e ∈ M' := by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, heM⟩⟩
            · intro hEq
              rcases Sym2.mem_iff.mp (hEq ▸ hwe) with h | h
              · exact hne_u' h
              · exact hwv' h
            · intro hEq
              rcases Sym2.mem_iff.mp (hEq ▸ hwe) with h | h
              · exact hwu h
              · exact hwv h
          have hfeq : f = e :=
            hP'.isPerfectMatching.eq_of_mem_of_mem hfP (hM'_sub heM') (Sym2.other_mem huf) hwe
          exact (hM'_not_four e heM' u (hfeq ▸ huf)).1 rfl
        rw [← hwu', hf_eq]
        exact hfP
      -- Third: s(v, v') ∈ P.
      have hvv'_in_P : s(v, v') ∈ P := by
        obtain ⟨f, hfP, hvf⟩ := hP'.isPerfectMatching.exists_mem v
        have hfE := hP'.isPerfectMatching.subset_edgeSet hfP
        set z := hvf.other
        have hf_eq : s(v, z) = f := Sym2.other_spec hvf
        have hadj : G.graph.Adj v z := by rwa [← G.graph.mem_edgeSet, hf_eq]
        have hvc_v : vc v = k := by
          have h1 : ¬ (v = u ∨ v = u') := fun h ↦ h.elim huv_ne.symm hvu'_ne
          simp only [vc, h1, true_or, ↓reduceIte]
        have hc_vz : G.halfColor ⟨(v, z), hadj⟩ = k := by
          rw [← G.colorAt_mk_left hadj]
          exact (G.colorAt_congr hf_eq (G.graph.mem_edgeSet.mpr hadj) hfE
            (Sym2.mem_mk_left v z) hvf).trans ((hP'.colorAt_eq hfP hfE hvf).trans hvc_v)
        have hzR : z ∈ R := by
          rcases G.mem_unitColorVertices_or_multiColorVertices hc₀ z with hzR | hzU
          · exact hzR
          · exact (((G.mem_uncoveredColors_iff c₀ v k).mp hk_unc).2 ⟨z, hzU, hadj, hc_vz⟩).elim
        have hzv : z ≠ v := (G.graph.ne_of_adj hadj).symm
        have hzu : z ≠ u := by
          intro hEq
          have hfeq : f = s(u, u') :=
            hP'.isPerfectMatching.eq_of_mem_of_mem hfP huu'_in_P
              (hEq ▸ Sym2.other_mem hvf) (Sym2.mem_mk_left u u')
          exact hdisj_uu'_vv' v ⟨Sym2.mem_iff.mp (hfeq ▸ hvf), Or.inl rfl⟩
        have hzu' : z ≠ u' := by
          intro hEq
          have hfeq : f = s(u, u') :=
            hP'.isPerfectMatching.eq_of_mem_of_mem hfP huu'_in_P
              (hEq ▸ Sym2.other_mem hvf) (Sym2.mem_mk_right u u')
          exact hdisj_uu'_vv' v ⟨Sym2.mem_iff.mp (hfeq ▸ hvf), Or.inl rfl⟩
        have hzv' : z = v' := by
          by_contra hne_v'
          obtain ⟨e, ⟨heM, hze⟩, _⟩ :=
            G.existsUnique_colorIsolatedEdge_of_mem_unitColorVertices hmin hzR
          have heM' : e ∈ M' := by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, heM⟩⟩
            · intro hEq
              rcases Sym2.mem_iff.mp (hEq ▸ hze) with h | h
              · exact hzu' h
              · exact hne_v' h
            · intro hEq
              rcases Sym2.mem_iff.mp (hEq ▸ hze) with h | h
              · exact hzu h
              · exact hzv h
          have hfeq : f = e :=
            hP'.isPerfectMatching.eq_of_mem_of_mem hfP (hM'_sub heM') (Sym2.other_mem hvf) hze
          exact (hM'_not_four e heM' v (hfeq ▸ hvf)).2.1 rfl
        rw [← hzv', hf_eq]
        exact hfP
      have hM₀_sub : M₀ ⊆ P := by
        intro e he
        simp only [M₀, Finset.mem_insert] at he
        rcases he with rfl | rfl | heM'
        · exact huu'_in_P
        · exact hvv'_in_P
        · exact hM'_sub heM'
      refine ⟨P \ M₀, ?_, Finset.union_sdiff_of_subset hM₀_sub⟩
      rw [G.mem_monoMatchingsOnMulti_iff c₀]
      refine ⟨fun e he ↦ ?_, fun w hwU ↦ ?_⟩
      · obtain ⟨heP, henM₀⟩ := Finset.mem_sdiff.mp he
        have heE := hP'.isPerfectMatching.subset_edgeSet heP
        have hxU_all : ∀ x ∈ e, x ∈ U := by
          intro x hx
          rcases G.mem_unitColorVertices_or_multiColorVertices hc₀ x with hxR | hxU
          · exfalso
            by_cases hxu : x = u ∨ x = u'
            · have heq := hP'.isPerfectMatching.eq_of_mem_of_mem heP huu'_in_P hx
                (Sym2.mem_iff.mpr hxu)
              exact henM₀ (heq ▸ Finset.mem_insert_self _ _)
            · by_cases hxv : x = v ∨ x = v'
              · have heq := hP'.isPerfectMatching.eq_of_mem_of_mem heP hvv'_in_P hx
                  (Sym2.mem_iff.mpr hxv)
                exact henM₀ (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · obtain ⟨f, ⟨hfM, hxf⟩, _⟩ :=
                  G.existsUnique_colorIsolatedEdge_of_mem_unitColorVertices hmin hxR
                have hfM' : f ∈ M' := by
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hfM⟩⟩
                  · intro hEq
                    rcases Sym2.mem_iff.mp (hEq ▸ hxf) with h1 | h2
                    · exact hxu (Or.inr h1)
                    · exact hxv (Or.inr h2)
                  · intro hEq
                    rcases Sym2.mem_iff.mp (hEq ▸ hxf) with h1 | h2
                    · exact hxu (Or.inl h1)
                    · exact hxv (Or.inl h2)
                have heq := hP'.isPerfectMatching.eq_of_mem_of_mem heP (hM'_sub hfM') hx hxf
                exact henM₀ (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hfM'))
          · exact hxU
        refine ⟨(G.isMonoEdgeOfColor_iff e c₀).mpr ⟨heE, fun x hx ↦ ?_⟩, hxU_all⟩
        have hxU := hxU_all x hx
        have hnxu : ¬ (x = u ∨ x = u') := by
          rintro (h | h)
          · exact Finset.disjoint_left.mp hdisj_RU hu_in_R (h ▸ hxU)
          · exact Finset.disjoint_left.mp hdisj_RU hu'_in_R (h ▸ hxU)
        have hnxv : ¬ (x = v ∨ x = v') := by
          rintro (h | h)
          · exact Finset.disjoint_left.mp hdisj_RU hv_in_R (h ▸ hxU)
          · exact Finset.disjoint_left.mp hdisj_RU hv'_in_R (h ▸ hxU)
        have hvc_x : vc x = c₀ := by simp only [vc, hnxu, hnxv, ↓reduceIte]
        exact (hP'.colorAt_eq heP heE hx).trans hvc_x
      · obtain ⟨e, ⟨heP, hwe⟩, heu⟩ := ((G.isPerfectMatching_iff P).mp hP'.isPerfectMatching).2 w
        have henM₀ : e ∉ M₀ := fun heM₀ ↦
          Finset.disjoint_left.mp hdisj_RU (hM₀_in_R e heM₀ w hwe) hwU
        refine ⟨e, ⟨Finset.mem_sdiff.mpr ⟨heP, henM₀⟩, hwe⟩,
          fun f ⟨hf, hwf⟩ ↦ heu f ⟨(Finset.mem_sdiff.mp hf).1, hwf⟩⟩
    · intro P_U hPU
      rw [matchingWeight_eq_prod, matchingWeight_eq_prod, matchingWeight_eq_prod,
        Finset.prod_union (hM₀_disj_PU P_U hPU), mul_comm]
  -- Step 3: Compare w(M) and w(M₀) via M'.
  have hM_prod :
      G.matchingWeight M =
        G.edgeWeight s(u, v) * G.edgeWeight s(u', v') * G.matchingWeight M' := by
    rw [matchingWeight_eq_prod, matchingWeight_eq_prod]
    have h1 : G.edgeWeight s(u, v) * (∏ e ∈ M.erase s(u, v), G.edgeWeight e) =
        ∏ e ∈ M, G.edgeWeight e := Finset.mul_prod_erase M G.edgeWeight huv_in_M
    have hu'v'_in_erase : s(u', v') ∈ M.erase s(u, v) := Finset.mem_erase.mpr ⟨hne, hu'v'_in_M⟩
    have h2 : G.edgeWeight s(u', v') * (∏ e ∈ M', G.edgeWeight e) =
        ∏ e ∈ M.erase s(u, v), G.edgeWeight e :=
      Finset.mul_prod_erase (M.erase s(u, v)) G.edgeWeight hu'v'_in_erase
    rw [← h1, ← h2, mul_assoc]
  have hM₀_prod :
      G.matchingWeight M₀ =
        G.edgeWeight s(u, u') * G.edgeWeight s(v, v') * G.matchingWeight M' := by
    rw [matchingWeight_eq_prod, matchingWeight_eq_prod]
    have hne_cross : s(u, u') ≠ s(v, v') := by
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv_ne h1
      · exact huv'_ne h1
    have hnot1 : s(v, v') ∉ M' :=
      fun h ↦ (hM'_not_four s(v, v') h v (Sym2.mem_mk_left v v')).2.1 rfl
    have hnot2 : s(u, u') ∉ insert s(v, v') M' := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hne_cross h
      · exact (hM'_not_four s(u, u') h u (Sym2.mem_mk_left u u')).1 rfl
    change ∏ e ∈ insert s(u, u') (insert s(v, v') M'), G.edgeWeight e = _
    rw [Finset.prod_insert hnot2, Finset.prod_insert hnot1, mul_assoc]
  -- Step 4: Divide by w(vc') = 1 ≠ 0 and nonzero edge weights.
  have hvc'_eq_one : G.coloringWeight vc' = 1 :=
    hmin.isValid.mono_weight_eq_one ((G.mem_feasibleMonoColors_iff c₀).mp hc₀)
      (Graph.isMonochromaticColoring_const V c₀)
  have hvc'_ne : G.coloringWeight vc' ≠ 0 := by rw [hvc'_eq_one]; exact one_ne_zero
  have hW_ne : W ≠ 0 := by
    intro hW0
    rw [hW0, zero_mul] at hw_vc'
    exact hvc'_ne hw_vc'
  have hM'_ne : G.matchingWeight M' ≠ 0 :=
    G.matchingWeight_ne_zero fun e heM' ↦
      ((G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp heM').2).2).isMonoEdgeOfColor.mem_edgeSet
  have hw_uv_ne : G.edgeWeight s(u, v) ≠ 0 :=
    G.edgeWeight_ne_zero huv.isMonoEdgeOfColor.mem_edgeSet
  have hw_u'v'_ne : G.edgeWeight s(u', v') ≠ 0 :=
    G.edgeWeight_ne_zero hu'v'.isMonoEdgeOfColor.mem_edgeSet
  rw [hw_vc, hw_vc', hM₀_prod, hM_prod]
  field_simp

/-- Core contradiction step of Lemma `struct_lemma`: `E(χ)` cannot simultaneously contain
`{u, u'}`, `{u, v'}`, and `{v, v'}` when `|V| > 4`. -/
private theorem not_three_edges_in_repSparseEdges [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) (hn : 4 < Fintype.card V)
    {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors) {u v u' v' : V}
    (huv : G.IsColorIsolatedOfColor s(u, v) c₀)
    (hu'v' : G.IsColorIsolatedOfColor s(u', v') c₀)
    (hne : s(u', v') ≠ s(u, v))
    (h1 : s(u, u') ∈ G.repSparseEdges c₀ u v)
    (h2 : s(u, v') ∈ G.repSparseEdges c₀ u v)
    (h3 : s(v, v') ∈ G.repSparseEdges c₀ u v) : False := by
  classical
  have : Nonempty V := ⟨u⟩
  obtain ⟨huv_ne, hu'v'_ne, huu'_ne, huv'_ne, hvu'_ne, hvv'_ne⟩ :=
    G.four_vertices_distinct huv hu'v' hne
  have h1u : s(u, u') ∈ G.repSparseEdgesFrom c₀ u := by
    rcases (G.mem_repSparseEdges_iff c₀ u v _).mp h1 with hu_m | hv_m
    · exact hu_m
    · exfalso
      obtain ⟨r, hr, hr_eq⟩ := (G.mem_repSparseEdgesFrom_iff c₀ v _).mp hv_m
      have hv_in : v ∈ s(u, u') :=
        hr_eq ▸ (G.chosenMonoEdge_spec v ((G.mem_uncoveredColors_iff c₀ v r).mp hr).1).2
      rcases Sym2.mem_iff.mp hv_in with h | h
      · exact huv_ne h.symm
      · exact hvu'_ne h
  have h2u : s(u, v') ∈ G.repSparseEdgesFrom c₀ u := by
    rcases (G.mem_repSparseEdges_iff c₀ u v _).mp h2 with hu_m | hv_m
    · exact hu_m
    · exfalso
      obtain ⟨r, hr, hr_eq⟩ := (G.mem_repSparseEdgesFrom_iff c₀ v _).mp hv_m
      have hv_in : v ∈ s(u, v') :=
        hr_eq ▸ (G.chosenMonoEdge_spec v ((G.mem_uncoveredColors_iff c₀ v r).mp hr).1).2
      rcases Sym2.mem_iff.mp hv_in with h | h
      · exact huv_ne h.symm
      · exact hvv'_ne h
  have h3v : s(v, v') ∈ G.repSparseEdgesFrom c₀ v := by
    rcases (G.mem_repSparseEdges_iff c₀ u v _).mp h3 with hu_m | hv_m
    · exfalso
      obtain ⟨r, hr, hr_eq⟩ := (G.mem_repSparseEdgesFrom_iff c₀ u _).mp hu_m
      have hu_in : u ∈ s(v, v') :=
        hr_eq ▸ (G.chosenMonoEdge_spec u ((G.mem_uncoveredColors_iff c₀ u r).mp hr).1).2
      rcases Sym2.mem_iff.mp hu_in with h | h
      · exact huv_ne h
      · exact huv'_ne h
    · exact hv_m
  obtain ⟨i, hi_unc, hi_eq⟩ := (G.mem_repSparseEdgesFrom_iff c₀ u _).mp h1u
  obtain ⟨j, hj_unc, hj_eq⟩ := (G.mem_repSparseEdgesFrom_iff c₀ u _).mp h2u
  obtain ⟨k, hk_unc, hk_eq⟩ := (G.mem_repSparseEdgesFrom_iff c₀ v _).mp h3v
  have hi_mono : G.IsMonoEdgeOfColor s(u, u') i :=
    hi_eq ▸ (G.chosenMonoEdge_spec u ((G.mem_uncoveredColors_iff c₀ u i).mp hi_unc).1).1
  have hk_mono : G.IsMonoEdgeOfColor s(v, v') k :=
    hk_eq ▸ (G.chosenMonoEdge_spec v ((G.mem_uncoveredColors_iff c₀ v k).mp hk_unc).1).1
  have hic₀ : i ≠ c₀ := by
    intro hEq
    have hch := (G.pair_mem_repSparseEdgesFrom hc₀ huv).1
    have hpair : s(u, u') = s(u, v) := hi_eq.symm.trans (hEq ▸ hch)
    rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hvu'_ne h2.symm
    · exact huv_ne h1
  let vc : V → ℕ := fun x ↦ if x = u ∨ x = u' then i else if x = v ∨ x = v' then k else c₀
  let vc' : V → ℕ := fun _ ↦ c₀
  have hratio :=
    G.coloringWeight_ratio_eq hmin hc₀ huv hu'v' hne hi_unc hi_eq hj_unc hj_eq hk_unc hk_eq
  have hex_x : ∃ x : V, x ∉ ({u, v, u', v'} : Finset V) := by
    have hcard_le : ({u, v, u', v'} : Finset V).card ≤ 4 := by
      calc ({u, v, u', v'} : Finset V).card
          ≤ ({v, u', v'} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({u', v'} : Finset V).card + 1 + 1 := by
            have := Finset.card_insert_le v ({u', v'} : Finset V); omega
        _ ≤ ({v'} : Finset V).card + 1 + 1 + 1 := by
            have := Finset.card_insert_le u' ({v'} : Finset V); omega
        _ = 4 := by simp
    have hlt : ({u, v, u', v'} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex_x
  have hvc_x : vc x = c₀ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hnxu : ¬ (x = u ∨ x = u') := fun h ↦ h.elim hx.1 hx.2.2.1
    have hnxv : ¬ (x = v ∨ x = v') := fun h ↦ h.elim hx.2.1 hx.2.2.2
    simp only [vc, hnxu, hnxv, ↓reduceIte]
  have hvc_u : vc u = i := by simp [vc]
  have hnonmono : ¬ Graph.IsMonochromaticColoring vc := by
    intro hm
    have heq := (Graph.isMonochromaticColoring_def vc).mp hm u x
    rw [hvc_u, hvc_x] at heq
    exact hic₀ heq
  have hw0 : G.coloringWeight vc = 0 := hmin.isValid.nonmono_weight_eq_zero hnonmono
  have hvc'_eq_one : G.coloringWeight vc' = 1 :=
    hmin.isValid.mono_weight_eq_one ((G.mem_feasibleMonoColors_iff c₀).mp hc₀)
      (Graph.isMonochromaticColoring_const V c₀)
  have hnum_ne : G.edgeWeight s(u, u') * G.edgeWeight s(v, v') ≠ 0 :=
    mul_ne_zero (G.edgeWeight_ne_zero hi_mono.mem_edgeSet)
      (G.edgeWeight_ne_zero hk_mono.mem_edgeSet)
  have hden_ne : G.edgeWeight s(u, v) * G.edgeWeight s(u', v') ≠ 0 :=
    mul_ne_zero (G.edgeWeight_ne_zero huv.isMonoEdgeOfColor.mem_edgeSet)
      (G.edgeWeight_ne_zero hu'v'.isMonoEdgeOfColor.mem_edgeSet)
  have hzero : (0 : ℂ) =
      (G.edgeWeight s(u, u') * G.edgeWeight s(v, v')) /
        (G.edgeWeight s(u, v) * G.edgeWeight s(u', v')) := by
    simpa [vc, vc', hw0, hvc'_eq_one] using hratio
  exact div_ne_zero hnum_ne hden_ne hzero.symm

/-- Lemma (`\label{struct_lemma}`, `main.tex:383-413`): if `{u', v'}` is a `c₀`-isolated edge
distinct from `{u, v}` in an edge-minimum valid experiment graph on `|V| > 4` vertices, then at
most `2` of the `4` cross-edges `{u, u'}, {u, v'}, {v, u'}, {v, v'}` lie in `E(χ)`. -/
theorem card_inter_repSparseEdges_le_two [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) (hn : 4 < Fintype.card V)
    {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors) {u v u' v' : V}
    (huv : G.IsColorIsolatedOfColor s(u, v) c₀)
    (hu'v' : G.IsColorIsolatedOfColor s(u', v') c₀)
    (hne : s(u', v') ≠ s(u, v)) :
    (by classical exact
      (({s(u, u'), s(u, v'), s(v, u'), s(v, v')} : Finset (Sym2 V)) ∩
        G.repSparseEdges c₀ u v).card) ≤ 2 := by
  classical
  set S : Finset (Sym2 V) := {s(u, u'), s(u, v'), s(v, u'), s(v, v')}
  set I := S ∩ G.repSparseEdges c₀ u v
  by_contra hgt
  have hge3 : 3 ≤ I.card := by omega
  have hsub_or :
      (s(u, u') ∈ G.repSparseEdges c₀ u v ∧ s(u, v') ∈ G.repSparseEdges c₀ u v ∧
        s(v, v') ∈ G.repSparseEdges c₀ u v) ∨
      (s(u, v') ∈ G.repSparseEdges c₀ u v ∧ s(u, u') ∈ G.repSparseEdges c₀ u v ∧
        s(v, u') ∈ G.repSparseEdges c₀ u v) ∨
      (s(v, u') ∈ G.repSparseEdges c₀ u v ∧ s(v, v') ∈ G.repSparseEdges c₀ u v ∧
        s(u, v') ∈ G.repSparseEdges c₀ u v) ∨
      (s(v, v') ∈ G.repSparseEdges c₀ u v ∧ s(v, u') ∈ G.repSparseEdges c₀ u v ∧
        s(u, u') ∈ G.repSparseEdges c₀ u v) := by
    by_cases a : s(u, u') ∈ G.repSparseEdges c₀ u v <;>
    by_cases b : s(u, v') ∈ G.repSparseEdges c₀ u v <;>
    by_cases c : s(v, u') ∈ G.repSparseEdges c₀ u v <;>
    by_cases d : s(v, v') ∈ G.repSparseEdges c₀ u v
    all_goals first
      | exact Or.inl ⟨a, b, d⟩
      | exact Or.inr (Or.inl ⟨b, a, c⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨c, d, b⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨d, c, a⟩))
      | (exfalso;
         have hcard : I.card ≤ 2 := by
           have h1 : I ⊆ ({s(u, u'), s(u, v'), s(v, u'), s(v, v')} : Finset (Sym2 V)).filter
               (· ∈ G.repSparseEdges c₀ u v) := by
             intro e he
             rw [Finset.mem_filter]
             exact Finset.mem_inter.mp he
           refine le_trans (Finset.card_le_card h1) ?_
           simp only [Finset.filter_insert, Finset.filter_singleton, a, b, c, d, ↓reduceIte]
           first | exact Finset.card_le_two | simp
         omega)
  have hvu : G.IsColorIsolatedOfColor s(v, u) c₀ := by rwa [Sym2.eq_swap]
  have hv'u' : G.IsColorIsolatedOfColor s(v', u') c₀ := by rwa [Sym2.eq_swap]
  rcases hsub_or with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact G.not_three_edges_in_repSparseEdges hmin hn hc₀ huv hu'v' hne h1 h2 h3
  · exact G.not_three_edges_in_repSparseEdges hmin hn hc₀ huv hv'u'
      (by rwa [Sym2.eq_swap]) h1 h2 h3
  · rw [G.repSparseEdges_comm c₀ u v] at h1 h2 h3
    exact G.not_three_edges_in_repSparseEdges hmin hn hc₀ hvu hu'v'
      (by rwa [Sym2.eq_swap (a := v) (b := u)]) h1 h2 h3
  · rw [G.repSparseEdges_comm c₀ u v] at h1 h2 h3
    exact G.not_three_edges_in_repSparseEdges hmin hn hc₀ hvu hv'u'
      (by rwa [Sym2.eq_swap (a := v') (b := u'), Sym2.eq_swap (a := v) (b := u)]) h1 h2 h3

/-- Lemma (`\label{lem:boundchi}`, `main.tex:415-421`): `|E(χ)| ≤ |R| - 1`. -/
theorem card_repSparseEdges_le [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) (hn : 4 < Fintype.card V)
    {c₀ : ℕ} (hc₀ : c₀ ∈ G.feasibleMonoColors) {u v : V}
    (huv : G.IsColorIsolatedOfColor s(u, v) c₀) :
    (G.repSparseEdges c₀ u v).card ≤ (G.unitColorVertices c₀).card - 1 := by
  classical
  set M := G.colorIsolatedEdgesOfColor c₀
  have huv_in_M : s(u, v) ∈ M := (G.mem_colorIsolatedEdgesOfColor_iff c₀ s(u, v)).mpr huv
  have huR : u ∈ G.unitColorVertices c₀ :=
    (G.mem_unitColorVertices_iff c₀ u).mpr (huv.colorDegree_eq_one (Sym2.mem_mk_left u v))
  have hvR : v ∈ G.unitColorVertices c₀ :=
    (G.mem_unitColorVertices_iff c₀ v).mpr (huv.colorDegree_eq_one (Sym2.mem_mk_right u v))
  let cross : Sym2 V → Finset (Sym2 V) := fun e' ↦
    ({u, v} : Finset V).biUnion fun x ↦
      (Finset.univ.filter (fun y : V ↦ y ∈ e')).image fun y ↦ s(x, y)
  have hcover :
      G.repSparseEdges c₀ u v ⊆
        insert s(u, v)
          ((M.erase s(u, v)).biUnion fun e' ↦ cross e' ∩ G.repSparseEdges c₀ u v) := by
    intro e he
    by_cases heq : e = s(u, v)
    · exact Finset.mem_insert.mpr (Or.inl heq)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ?_))
      have hex_xy : ∃ x ∈ ({u, v} : Finset V), ∃ y : V,
          y ∈ G.unitColorVertices c₀ ∧ y ≠ u ∧ y ≠ v ∧ e = s(x, y) := by
        rcases (G.mem_repSparseEdges_iff c₀ u v e).mp he with heu | hev
        · obtain ⟨i, hi, rfl⟩ := (G.mem_repSparseEdgesFrom_iff c₀ u e).mp heu
          have hu_in := (G.chosenMonoEdge_spec u ((G.mem_uncoveredColors_iff c₀ u i).mp hi).1).2
          set y := hu_in.other
          have hspec : s(u, y) = G.chosenMonoEdge u i := Sym2.other_spec hu_in
          have hyR : y ∈ G.unitColorVertices c₀ :=
            G.endpoints_mem_unitColorVertices_of_mem_repSparseEdgesFrom hc₀ huR heu
              (Sym2.other_mem hu_in)
          have hadj : G.graph.Adj u y := G.graph.mem_edgeSet.mp
            (hspec.symm ▸ (G.chosenMonoEdge_spec u
              ((G.mem_uncoveredColors_iff c₀ u i).mp hi).1).1.mem_edgeSet)
          have hyu : y ≠ u := (G.graph.ne_of_adj hadj).symm
          have hyv : y ≠ v := fun h ↦ heq (hspec.symm.trans (h ▸ rfl))
          exact ⟨u, Finset.mem_insert_self _ _, y, hyR, hyu, hyv, hspec.symm⟩
        · obtain ⟨i, hi, rfl⟩ := (G.mem_repSparseEdgesFrom_iff c₀ v e).mp hev
          have hv_in := (G.chosenMonoEdge_spec v ((G.mem_uncoveredColors_iff c₀ v i).mp hi).1).2
          set y := hv_in.other
          have hspec : s(v, y) = G.chosenMonoEdge v i := Sym2.other_spec hv_in
          have hyR : y ∈ G.unitColorVertices c₀ :=
            G.endpoints_mem_unitColorVertices_of_mem_repSparseEdgesFrom hc₀ hvR hev
              (Sym2.other_mem hv_in)
          have hadj : G.graph.Adj v y := G.graph.mem_edgeSet.mp
            (hspec.symm ▸ (G.chosenMonoEdge_spec v
              ((G.mem_uncoveredColors_iff c₀ v i).mp hi).1).1.mem_edgeSet)
          have hyv : y ≠ v := (G.graph.ne_of_adj hadj).symm
          have hyu : y ≠ u := fun h ↦ heq (hspec.symm.trans (by rw [h, Sym2.eq_swap]))
          exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), y, hyR, hyu, hyv,
            hspec.symm⟩
      obtain ⟨x, hx, y, hyR, hyu, hyv, he_eq⟩ := hex_xy
      obtain ⟨e', ⟨he'M, hye'⟩, _⟩ :=
        G.existsUnique_colorIsolatedEdge_of_mem_unitColorVertices hmin hyR
      have he'ne : e' ≠ s(u, v) := by
        intro hEq
        rcases Sym2.mem_iff.mp (hEq ▸ hye') with h1 | h2
        · exact hyu h1
        · exact hyv h2
      refine ⟨e', Finset.mem_erase.mpr ⟨he'ne, he'M⟩, Finset.mem_inter.mpr ⟨?_, he⟩⟩
      simp only [cross, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨x, hx, y, hye', he_eq.symm⟩
  have hpiece : ∀ e' ∈ M.erase s(u, v), (cross e' ∩ G.repSparseEdges c₀ u v).card ≤ 2 := by
    intro e' he'
    obtain ⟨hne', he'M⟩ := Finset.mem_erase.mp he'
    have hu'v' := (G.mem_colorIsolatedEdgesOfColor_iff c₀ e').mp he'M
    induction e' using Sym2.ind with
    | _ u' v' =>
      have hcross_eq : cross s(u', v') = {s(u, u'), s(u, v'), s(v, u'), s(v, v')} := by
        ext f
        simp only [cross, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
        constructor
        · rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨u, Or.inl rfl, u', Or.inl rfl, rfl⟩
          · exact ⟨u, Or.inl rfl, v', Or.inr rfl, rfl⟩
          · exact ⟨v, Or.inr rfl, u', Or.inl rfl, rfl⟩
          · exact ⟨v, Or.inr rfl, v', Or.inr rfl, rfl⟩
      rw [hcross_eq]
      exact G.card_inter_repSparseEdges_le_two hmin hn hc₀ huv hu'v' hne'
  have hR_eq : (G.unitColorVertices c₀).card = 2 * M.card :=
    G.card_unitColorVertices_eq_two_mul hmin c₀
  have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr ⟨s(u, v), huv_in_M⟩
  have hcard_le :
      (G.repSparseEdges c₀ u v).card ≤ 1 + 2 * (M.erase s(u, v)).card := by
    calc (G.repSparseEdges c₀ u v).card
        ≤ (insert s(u, v) ((M.erase s(u, v)).biUnion
            fun e' ↦ cross e' ∩ G.repSparseEdges c₀ u v)).card := Finset.card_le_card hcover
      _ ≤ 1 + ((M.erase s(u, v)).biUnion
            fun e' ↦ cross e' ∩ G.repSparseEdges c₀ u v).card := by
            have := Finset.card_insert_le s(u, v)
              ((M.erase s(u, v)).biUnion fun e' ↦ cross e' ∩ G.repSparseEdges c₀ u v)
            omega
      _ ≤ 1 + ∑ e' ∈ M.erase s(u, v), (cross e' ∩ G.repSparseEdges c₀ u v).card :=
            Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _e' ∈ M.erase s(u, v), 2 :=
            Nat.add_le_add_left (Finset.sum_le_sum hpiece) 1
      _ = 1 + 2 * (M.erase s(u, v)).card := by simp [mul_comm]
  have herase : (M.erase s(u, v)).card = M.card - 1 := Finset.card_erase_of_mem huv_in_M
  omega

/-! ### Main Theorem (`main.tex:423-437`, `main.tex:221-224`, `main.tex:198`) -/

/-- Theorem (`main.tex:423-436`): every edge-minimum valid experiment graph on `n > 4` vertices
satisfies `μ(G) ≤ n / √2`. -/
theorem dimension_le_div_sqrt_two_of_isEdgeMinimum [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) (hn : 4 < Fintype.card V) :
    (G.dimension : ℝ) ≤ (Fintype.card V : ℝ) / Real.sqrt 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hlt
  push Not at hlt
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hn_pos_r : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hμ_pos_r : (0 : ℝ) < (G.dimension : ℝ) := by
    have : (0 : ℝ) < (Fintype.card V : ℝ) / Real.sqrt 2 := div_pos hn_pos_r hsqrt_pos
    linarith
  have hμ_pos : 0 < G.dimension := by exact_mod_cast hμ_pos_r
  obtain ⟨c₀, hc₀, hM⟩ := G.exists_color_card_colorIsolatedEdges_ge hmin hμ_pos
  obtain ⟨hR_ge, _⟩ :=
    G.card_unitColorVertices_ge_and_multiColorVertices_le hmin hc₀ hμ_pos hM
  have hR4 : 4 ≤ (G.unitColorVertices c₀).card :=
    G.four_le_card_unitColorVertices hmin.isValid hn hlt hR_ge
  have hM_card : (G.unitColorVertices c₀).card = 2 * (G.colorIsolatedEdgesOfColor c₀).card :=
    G.card_unitColorVertices_eq_two_mul hmin c₀
  have hM_ne : (G.colorIsolatedEdgesOfColor c₀).Nonempty :=
    Finset.card_pos.mp (by omega : 0 < (G.colorIsolatedEdgesOfColor c₀).card)
  obtain ⟨e, heM⟩ := hM_ne
  have huv_iso := (G.mem_colorIsolatedEdgesOfColor_iff c₀ e).mp heM
  induction e using Sym2.ind with
  | _ u v =>
    have hsum := G.two_mul_dimension_le_sum hmin.isValid hc₀ huv_iso
    have hchi := G.card_repSparseEdges_le hmin hn hc₀ huv_iso
    have hRU := G.card_unitColorVertices_add_multiColorVertices hc₀
    have h2μ_nat : 2 * G.dimension + (G.unitColorVertices c₀).card ≤ 2 * Fintype.card V := by
      omega
    have h2μ_real : 2 * (G.dimension : ℝ) ≤
        2 * (Fintype.card V : ℝ) - ((G.unitColorVertices c₀).card : ℝ) := by
      have : 2 * (G.dimension : ℝ) + ((G.unitColorVertices c₀).card : ℝ) ≤
          2 * (Fintype.card V : ℝ) := by exact_mod_cast h2μ_nat
      linarith
    have halg : 2 * (Fintype.card V : ℝ) -
        ((2 * (G.dimension : ℝ) - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) /
          (G.dimension : ℝ) =
        (Fintype.card V : ℝ) ^ 2 / (G.dimension : ℝ) := by
      field_simp
      ring
    have hle_div : 2 * (G.dimension : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / (G.dimension : ℝ) := by
      linarith
    have hsq_le : 2 * (G.dimension : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      have h1 := (le_div_iff₀ hμ_pos_r).mp hle_div
      nlinarith
    have hsq_gt : (Fintype.card V : ℝ) ^ 2 < 2 * (G.dimension : ℝ) ^ 2 := by
      have h1 := (div_lt_iff₀ hsqrt_pos).mp hlt
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    linarith

/-- Graph-theoretic form of Theorem 1 (`main.tex:198`): every valid experiment graph `G` on
`n > 4` vertices satisfies `μ(G) ≤ n / √2`. -/
theorem dimension_le_div_sqrt_two [Fintype V] {G : ExperimentGraph V}
    (hG : G.IsValid) (hn : 4 < Fintype.card V) :
    (G.dimension : ℝ) ≤ (Fintype.card V : ℝ) / Real.sqrt 2 := by
  obtain ⟨G', hG'min, hG'dim⟩ := G.exists_isEdgeMinimum hG
  rw [← hG'dim]
  exact G'.dimension_le_div_sqrt_two_of_isEdgeMinimum hG'min hn

/-- Strict inequality form of Theorem 1: since `√2` is irrational and `n > 4`, every valid
experiment graph `G` satisfies `μ(G) < n / √2`. -/
theorem dimension_lt_div_sqrt_two [Fintype V] {G : ExperimentGraph V}
    (hG : G.IsValid) (hn : 4 < Fintype.card V) :
    (G.dimension : ℝ) < (Fintype.card V : ℝ) / Real.sqrt 2 := by
  have hle := G.dimension_le_div_sqrt_two hG hn
  refine lt_of_le_of_ne hle ?_
  intro hEq
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hμ_ne : (G.dimension : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hEq
    exact (div_pos hn_pos hsqrt_pos).ne hEq
  have hrat : Real.sqrt 2 = (((Fintype.card V : ℚ) / (G.dimension : ℚ) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hμ_ne]
    have h1 := (eq_div_iff hsqrt_pos.ne').mp hEq
    linarith
  exact irrational_sqrt_two ⟨(Fintype.card V : ℚ) / (G.dimension : ℚ), hrat.symm⟩

/-- Theorem 1 (`\label{main_thm}`, `main.tex:221-224`): it is not possible to generate an `n > 4`
vertex valid experiment graph with dimension `d ≥ n / √2`. -/
theorem not_dimension_ge_div_sqrt_two [Fintype V] {G : ExperimentGraph V}
    (hG : G.IsValid) (hn : 4 < Fintype.card V) :
    ¬ ((G.dimension : ℝ) ≥ (Fintype.card V : ℝ) / Real.sqrt 2) :=
  not_le_of_gt (G.dimension_lt_div_sqrt_two hG hn)

end ExperimentGraph

end Papers.arxiv_2304_06407
