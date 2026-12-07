module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Fleischmann, Guillermo A. Gamboa Q.,
   Karthik C. S., Josef Matějka, Jakub Petr, "On Steiner Trees of the Regular Simplex",
   arXiv:2312.01252, https://arxiv.org/abs/2312.01252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SteinerTree.Basic

import Papers.arxiv_2312_01252.Defs
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Section 3 (Part 1): Lower Bound on Edges Between Adjacent Steiner Points

This module formalizes Theorem 3.1 (`arxiv.tex:188-252`) of Fleischmann, Gamboa,
Karthik C. S., Matějka, and Petr, *On Steiner Trees of the Regular Simplex* (`arXiv:2312.01252`),
proved under standard Lean axioms:

* in any optimal Steiner tree `T` in a real inner product space `E`, for any two adjacent Steiner
  points `s₁, s₂` and `L₀ = steinerPairMinNeighborDist T s₁ s₂` (the minimum distance from `s₁` or
  `s₂` to their four other neighbors in `T`), `(√6 / 2 - 1) * L₀ ≤ dist s₁ s₂`
  (`thm_3_1_steiner_edge_lower_bound`, plus the `EuclideanSpace ℝ (Fin d)` specialization
  `thm_3_1_steiner_edge_lower_bound_euclideanSpace`).

Lemma 3.2, Corollary 3.3 (and their `3`-dimensional non-full tetrahedron counterexample), and
Lemma 3.4 are formalized in `Papers.arxiv_2312_01252.CoordinateBounds`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry

/-! ### 1. Theorem 3.1: Lower Bound on Edges Between Adjacent Steiner Points -/

/-- The finite set of distances from `s₁` or `s₂` to their neighbors in `T` other than `{s₁, s₂}`
(`arxiv.tex:196`). -/
@[expose]
def steinerPairNeighborDists {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (T : SteinerTree P) (s₁ s₂ : ↥T.vertices) : Finset ℝ := by
  classical exact
    (((T.graph.neighborFinset s₁).erase s₂).image fun v : ↥T.vertices ↦ dist (s₁ : E) (v : E)) ∪
    (((T.graph.neighborFinset s₂).erase s₁).image fun v : ↥T.vertices ↦ dist (s₂ : E) (v : E))

/-- Membership characterization of `steinerPairNeighborDists`. -/
theorem mem_steinerPairNeighborDists {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    {T : SteinerTree P} {s₁ s₂ : ↥T.vertices} {r : ℝ} :
    r ∈ steinerPairNeighborDists T s₁ s₂ ↔
      (∃ v : ↥T.vertices, v ≠ s₂ ∧ T.graph.Adj s₁ v ∧ dist (s₁ : E) (v : E) = r) ∨
        (∃ v : ↥T.vertices, v ≠ s₁ ∧ T.graph.Adj s₂ v ∧ dist (s₂ : E) (v : E) = r) := by
  classical
  simp only [steinerPairNeighborDists, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
    _root_.SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (⟨v, ⟨hv_ne, hv_adj⟩, rfl⟩ | ⟨v, ⟨hv_ne, hv_adj⟩, rfl⟩)
    · exact Or.inl ⟨v, hv_ne, hv_adj, rfl⟩
    · exact Or.inr ⟨v, hv_ne, hv_adj, rfl⟩
  · rintro (⟨v, hv_ne, hv_adj, rfl⟩ | ⟨v, hv_ne, hv_adj, rfl⟩)
    · exact Or.inl ⟨v, ⟨hv_ne, hv_adj⟩, rfl⟩
    · exact Or.inr ⟨v, ⟨hv_ne, hv_adj⟩, rfl⟩

/-- The minimum distance `L₀` from `s₁` or `s₂` to their neighbors in `T` other than `{s₁, s₂}`
(`arxiv.tex:196`). -/
@[expose]
def steinerPairMinNeighborDist {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (T : SteinerTree P) (s₁ s₂ : ↥T.vertices) : ℝ :=
  sInf (steinerPairNeighborDists T s₁ s₂ : Set ℝ)

/-- Infimum expansion of `steinerPairMinNeighborDist`. -/
theorem steinerPairMinNeighborDist_eq_sInf {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (T : SteinerTree P) (s₁ s₂ : ↥T.vertices) :
    steinerPairMinNeighborDist T s₁ s₂ = sInf (steinerPairNeighborDists T s₁ s₂ : Set ℝ) :=
  rfl

/-- Lower-bound characterization of `steinerPairMinNeighborDist` when the neighbor-distance set is
nonempty. -/
theorem le_steinerPairMinNeighborDist_iff {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    {T : SteinerTree P} {s₁ s₂ : ↥T.vertices}
    (hne : (steinerPairNeighborDists T s₁ s₂).Nonempty) {c : ℝ} :
    c ≤ steinerPairMinNeighborDist T s₁ s₂ ↔
      ∀ r ∈ steinerPairNeighborDists T s₁ s₂, c ≤ r := by
  rw [steinerPairMinNeighborDist_eq_sInf]
  exact le_csInf_iff (steinerPairNeighborDists T s₁ s₂).bddBelow hne

/-- Every neighbor `v ≠ s₂` of `s₁` in `T` lies at distance at least
`steinerPairMinNeighborDist T s₁ s₂` from `s₁`. -/
theorem steinerPairMinNeighborDist_le_left {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (T : SteinerTree P) {s₁ s₂ v : ↥T.vertices} (hadj : T.graph.Adj s₁ v) (hne : v ≠ s₂) :
    steinerPairMinNeighborDist T s₁ s₂ ≤ dist (s₁ : E) (v : E) := by
  classical
  apply csInf_le (steinerPairNeighborDists T s₁ s₂).bddBelow
  rw [Finset.mem_coe, steinerPairNeighborDists, Finset.mem_union]
  refine Or.inl (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
  exact Finset.mem_erase.mpr ⟨hne, (T.graph.mem_neighborFinset _ _).mpr hadj⟩

/-- Every neighbor `v ≠ s₁` of `s₂` in `T` lies at distance at least
`steinerPairMinNeighborDist T s₁ s₂` from `s₂`. -/
theorem steinerPairMinNeighborDist_le_right {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (T : SteinerTree P) {s₁ s₂ v : ↥T.vertices} (hadj : T.graph.Adj s₂ v) (hne : v ≠ s₁) :
    steinerPairMinNeighborDist T s₁ s₂ ≤ dist (s₂ : E) (v : E) := by
  classical
  apply csInf_le (steinerPairNeighborDists T s₁ s₂).bddBelow
  rw [Finset.mem_coe, steinerPairNeighborDists, Finset.mem_union]
  refine Or.inr (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
  exact Finset.mem_erase.mpr ⟨hne, (T.graph.mem_neighborFinset _ _).mpr hadj⟩

/-- Any optimal Steiner tree containing an edge has a nonempty terminal set. -/
private lemma nonempty_terminals_of_isOptimal_adj {E : Type*} [MetricSpace E]
    {P : Finset E} {T : SteinerTree P} (hopt : T.IsOptimal)
    {u v : ↥T.vertices} (hadj : T.graph.Adj u v) : P.Nonempty := by
  classical
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  subst hnot
  let T₀ : SteinerTree (∅ : Finset E) :=
    { vertices := {(u : E)}
      subset_vertices := Finset.empty_subset _
      graph := ⊥
      isTree := (_root_.SimpleGraph.isTree_iff_connected_and_card).mpr
        ⟨{ preconnected := fun a b ↦ by
             have ha : (a : E) = (u : E) := Finset.mem_singleton.mp a.2
             have hb : (b : E) = (u : E) := Finset.mem_singleton.mp b.2
             exact Subtype.ext (ha.trans hb.symm) ▸ _root_.SimpleGraph.Reachable.refl a,
           nonempty := ⟨⟨(u : E), Finset.mem_singleton_self _⟩⟩ }, by simp⟩ }
  have h0 : T₀.cost = 0 := by
    have hEmpty : ∀ (inst : Fintype T₀.graph.edgeSet),
        @_root_.SimpleGraph.edgeFinset _ T₀.graph inst = ∅ := fun inst ↦ by
      ext x
      rw [@_root_.SimpleGraph.mem_edgeFinset _ T₀.graph x inst]
      induction x using Sym2.ind with | _ a b => exact iff_of_false id (Finset.notMem_empty _)
    rw [SteinerTree.cost_eq_sum, hEmpty _, Finset.sum_empty]
  have hpos : 0 < dist (u : E) (v : E) :=
    dist_pos.mpr fun h ↦ T.graph.ne_of_adj hadj (Subtype.ext h)
  have hle : dist (u : E) (v : E) ≤ T.cost := by
    have hmem : s(u, v) ∈ T.graph.edgeFinset := T.graph.mem_edgeFinset.mpr hadj
    rw [T.cost_eq_sum, ← edgeLength_mk (Subtype.val : ↥T.vertices → E) u v]
    exact Finset.single_le_sum (fun e _ ↦ edgeLength_nonneg _ e) hmem
  exact not_lt_of_ge (hopt.1 T₀) (by linarith)

private lemma norm_smul_add3_orth_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ d e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : ⟪e₁, d⟫ = 0) (h13 : ⟪e₁, e₂⟫ = 0) (h23 : ⟪d, e₂⟫ = 0) (α β δ : ℝ) :
    ‖α • e₁ + β • d + δ • e₂‖ ^ 2 = α ^ 2 + β ^ 2 * ‖d‖ ^ 2 + δ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁, he₂, mul_one,
    real_inner_smul_left, real_inner_smul_right, h12, h13, h23, mul_zero, add_zero]

private lemma fermat_corner_vecs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (o e₀ n₁ n₂ e_w : E) (s_len L₀ s3 γ d_half : ℝ)
    (hsum_ew : n₁ + n₂ = (2 * γ) • e_w) :
    ((o + (s_len / 2) • e₀ + L₀ • ((1 / 2 : ℝ) • e₀ + (s3 / 2) • n₁)) -
      (o + (L₀ * s3 * γ / 2 - d_half) • e_w) =
      ((s_len + L₀) / 2) • e₀ + (L₀ * s3 / 4) • (n₁ - n₂) + d_half • e_w) ∧
    ((o - (s_len / 2) • e₀ + L₀ • (-(1 / 2 : ℝ) • e₀ + (s3 / 2) • n₂)) -
      (o + (L₀ * s3 * γ / 2 - d_half) • e_w) =
      (-(s_len + L₀) / 2) • e₀ + (-(L₀ * s3 / 4)) • (n₁ - n₂) + d_half • e_w) ∧
    ((o + (s_len / 2) • e₀ + L₀ • ((1 / 2 : ℝ) • e₀ - (s3 / 2) • n₁)) -
      (o - (L₀ * s3 * γ / 2 - d_half) • e_w) =
      ((s_len + L₀) / 2) • e₀ + (-(L₀ * s3 / 4)) • (n₁ - n₂) + (-d_half) • e_w) ∧
    ((o - (s_len / 2) • e₀ + L₀ • (-(1 / 2 : ℝ) • e₀ - (s3 / 2) • n₂)) -
      (o - (L₀ * s3 * γ / 2 - d_half) • e_w) =
      (-(s_len + L₀) / 2) • e₀ + (L₀ * s3 / 4) • (n₁ - n₂) + (-d_half) • e_w) := by
  have hn₁ : n₁ = (2 * γ) • e_w - n₂ := eq_sub_of_add_eq hsum_ew
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hn₁]; module)

private lemma sum_insert_le_add {α : Type*} [DecidableEq α] (f : α → ℝ) (a : α) (s : Finset α)
    (hf : 0 ≤ f a) : ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; linarith
  · rw [Finset.sum_insert ha]

private lemma fermat_corner_sq_algebra (s_len L₀ γ X : ℝ)
    (hX_sq : X ^ 2 = (s_len + L₀) ^ 2 + 3 * L₀ ^ 2 * (1 - γ ^ 2)) :
    ((s_len + L₀) / 2) ^ 2 + (L₀ * Real.sqrt 3 / 4) ^ 2 * (4 * (1 - γ ^ 2)) +
      (X / (2 * Real.sqrt 3)) ^ 2 = (X / Real.sqrt 3) ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow, hsq3, hX_sq]
  ring

/-- Core bound for Theorem 3.1: for any `L₀ : ℝ` bounded above by the distances from `s₁` and `s₂`
to their other neighbors in an optimal Steiner tree `T`, `(√6 / 2 - 1) * L₀ ≤ dist s₁ s₂`. -/
theorem steiner_edge_lower_bound_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (T : SteinerTree P) (hopt : T.IsOptimal)
    {s₁ s₂ : ↥T.vertices} (hs₁ : (s₁ : E) ∉ P) (hs₂ : (s₂ : E) ∉ P)
    (hadj : T.graph.Adj s₁ s₂) {L₀ : ℝ}
    (hL₁ : ∀ v : ↥T.vertices, T.graph.Adj s₁ v → v ≠ s₂ → L₀ ≤ dist (s₁ : E) (v : E))
    (hL₂ : ∀ v : ↥T.vertices, T.graph.Adj s₂ v → v ≠ s₁ → L₀ ≤ dist (s₂ : E) (v : E)) :
    (Real.sqrt 6 / 2 - 1) * L₀ ≤ dist (s₁ : E) (s₂ : E) := by
  classical
  have hsqrt6_gt2 : 2 < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  by_cases hL₀_pos : L₀ ≤ 0
  · have hcoeff_pos : 0 < Real.sqrt 6 / 2 - 1 := by linarith
    have hmul_nonpos : (Real.sqrt 6 / 2 - 1) * L₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le hL₀_pos
    exact hmul_nonpos.trans dist_nonneg
  push Not at hL₀_pos
  by_contra! hlt_bound
  have hP_ne : P.Nonempty := nonempty_terminals_of_isOptimal_adj hopt hadj
  have hcand : T.IsCandidateOptimal := hopt.isCandidateOptimal hP_ne
  -- Extract the two other neighbors (a₁, b₁) of s₁ and (a₂_raw, b₂_raw) of s₂
  have hdeg₁ : (T.graph.neighborFinset s₁).card = 3 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hcand.2 s₁ hs₁
  have hdeg₂ : (T.graph.neighborFinset s₂).card = 3 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hcand.2 s₂ hs₂
  have her₁_card : ((T.graph.neighborFinset s₁).erase s₂).card = 2 := by
    have := Finset.card_erase_add_one ((T.graph.mem_neighborFinset _ _).mpr hadj); omega
  have her₂_card : ((T.graph.neighborFinset s₂).erase s₁).card = 2 := by
    have := Finset.card_erase_add_one ((T.graph.mem_neighborFinset _ _).mpr hadj.symm); omega
  obtain ⟨a₁, b₁, hab₁_ne, her₁_eq⟩ := Finset.card_eq_two.mp her₁_card
  obtain ⟨a₂_0, b₂_0, hab₂_0_ne, her₂_eq⟩ := Finset.card_eq_two.mp her₂_card
  have ha₁_er : a₁ ∈ (T.graph.neighborFinset s₁).erase s₂ :=
    her₁_eq ▸ Finset.mem_insert_self a₁ {b₁}
  have hb₁_er : b₁ ∈ (T.graph.neighborFinset s₁).erase s₂ :=
    her₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
  have ha₁_adj : T.graph.Adj s₁ a₁ :=
    (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp ha₁_er).2
  have hb₁_adj : T.graph.Adj s₁ b₁ :=
    (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb₁_er).2
  have ha₁_ne_s₂ : a₁ ≠ s₂ := (Finset.mem_erase.mp ha₁_er).1
  have hb₁_ne_s₂ : b₁ ≠ s₂ := (Finset.mem_erase.mp hb₁_er).1
  have ha₂_0_er : a₂_0 ∈ (T.graph.neighborFinset s₂).erase s₁ :=
    her₂_eq ▸ Finset.mem_insert_self a₂_0 {b₂_0}
  have hb₂_0_er : b₂_0 ∈ (T.graph.neighborFinset s₂).erase s₁ :=
    her₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂_0)
  have ha₂_0_adj : T.graph.Adj s₂ a₂_0 :=
    (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp ha₂_0_er).2
  have hb₂_0_adj : T.graph.Adj s₂ b₂_0 :=
    (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb₂_0_er).2
  -- Orthonormal decomposition at s₁ and s₂
  let s_len : ℝ := dist (s₁ : E) (s₂ : E)
  have hs₁₂_ne : (s₁ : E) ≠ (s₂ : E) := fun h ↦ T.graph.ne_of_adj hadj (Subtype.ext h)
  have hs_pos : 0 < s_len := dist_pos.mpr hs₁₂_ne
  let e₀ : E := unitVec (s₂ : E) (s₁ : E)
  have he₀_norm : ‖e₀‖ = 1 := norm_unitVec hs₁₂_ne.symm
  have hs₁_sub_s₂ : (s₁ : E) - (s₂ : E) = s_len • e₀ := by
    simp only [e₀, s_len, unitVec_eq_smul_sub, dist_comm (s₁ : E) (s₂ : E),
      smul_smul, mul_inv_cancel₀ (dist_pos.mpr hs₁₂_ne.symm).ne', one_smul]
  have hunit_s₁_s₂ : unitVec (s₁ : E) (s₂ : E) = -e₀ :=
    unitVec_symm (s₁ : E) (s₂ : E)
  let u₁ : E := unitVec (s₁ : E) (a₁ : E)
  let v₁ : E := unitVec (s₁ : E) (b₁ : E)
  have hu₁_norm : ‖u₁‖ = 1 :=
    norm_unitVec fun h ↦ T.graph.ne_of_adj ha₁_adj (Subtype.ext h)
  have hv₁_norm : ‖v₁‖ = 1 :=
    norm_unitVec fun h ↦ T.graph.ne_of_adj hb₁_adj (Subtype.ext h)
  have hN₁_eq : T.graph.neighborFinset s₁ = {s₂, a₁, b₁} := by
    rw [← Finset.insert_erase ((T.graph.mem_neighborFinset _ _).mpr hadj), her₁_eq]
  have hsum₁ : -e₀ + u₁ + v₁ = 0 := by
    have h0 := (T.sum_unitVec_and_angle_of_isCandidateOptimal hcand hs₁).1
    rw [hN₁_eq, Finset.sum_insert (by simp [ha₁_ne_s₂.symm, hb₁_ne_s₂.symm]),
      Finset.sum_pair hab₁_ne, hunit_s₁_s₂, ← add_assoc] at h0
    exact h0
  have huv₁_inner : ⟪u₁, v₁⟫ = -(1 / 2) := by
    have hsq : ‖u₁ + v₁‖ ^ 2 = 1 := by
      have h1 : u₁ + v₁ = e₀ := by
        calc u₁ + v₁ = -e₀ + u₁ + v₁ + e₀ := by abel
          _ = e₀ := by rw [hsum₁, zero_add]
      rw [h1, he₀_norm]; norm_num
    rw [norm_add_sq_real, hu₁_norm, hv₁_norm] at hsq
    linarith
  have heu₁_inner : ⟪e₀, u₁⟫ = 1 / 2 := by
    have h1 : u₁ + v₁ = e₀ := by
      calc u₁ + v₁ = -e₀ + u₁ + v₁ + e₀ := by abel
        _ = e₀ := by rw [hsum₁, zero_add]
    rw [← h1, inner_add_left, real_inner_self_eq_norm_sq, hu₁_norm, real_inner_comm u₁ v₁,
      huv₁_inner]
    norm_num
  have hev₁_inner : ⟪e₀, v₁⟫ = 1 / 2 := by
    have h1 : u₁ + v₁ = e₀ := by
      calc u₁ + v₁ = -e₀ + u₁ + v₁ + e₀ := by abel
        _ = e₀ := by rw [hsum₁, zero_add]
    rw [← h1, inner_add_left, real_inner_self_eq_norm_sq, hv₁_norm, huv₁_inner]
    norm_num
  let n₁ : E := (1 / Real.sqrt 3) • (u₁ - v₁)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hc_sqrt3 : (Real.sqrt 3 / 2) * (1 / Real.sqrt 3) = 1 / 2 := by
    field_simp [hsqrt3_pos.ne']
  have hn₁_orth : ⟪e₀, n₁⟫ = 0 := by
    simp only [n₁, real_inner_smul_right, inner_sub_right, heu₁_inner, hev₁_inner]
    ring
  have hn₁_norm : ‖n₁‖ = 1 := by
    have hdiff_sq : ‖u₁ - v₁‖ ^ 2 = 3 := by
      rw [norm_sub_sq_real, hu₁_norm, hv₁_norm, huv₁_inner]; norm_num
    have hdiff_norm : ‖u₁ - v₁‖ = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (norm_nonneg (u₁ - v₁)), hdiff_sq]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hdiff_norm,
      one_div_mul_cancel hsqrt3_pos.ne']
  have hu₁_decomp : u₁ = (1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • n₁ := by
    have h1 : u₁ + v₁ = e₀ := by
      calc u₁ + v₁ = -e₀ + u₁ + v₁ + e₀ := by abel
        _ = e₀ := by rw [hsum₁, zero_add]
    simp only [n₁, ← h1, smul_smul, hc_sqrt3]
    module
  have hv₁_decomp : v₁ = (1 / 2 : ℝ) • e₀ - (Real.sqrt 3 / 2) • n₁ := by
    have h1 : u₁ + v₁ = e₀ := by
      calc u₁ + v₁ = -e₀ + u₁ + v₁ + e₀ := by abel
        _ = e₀ := by rw [hsum₁, zero_add]
    simp only [n₁, ← h1, smul_smul, hc_sqrt3]
    module
  -- Same decomposition at s₂, then orient (a₂, b₂) so 0 ≤ ⟪n₁, n₂⟫
  let u₂_0 : E := unitVec (s₂ : E) (a₂_0 : E)
  let v₂_0 : E := unitVec (s₂ : E) (b₂_0 : E)
  let n₂_0 : E := (1 / Real.sqrt 3) • (u₂_0 - v₂_0)
  have hu₂_0_norm : ‖u₂_0‖ = 1 :=
    norm_unitVec fun h ↦ T.graph.ne_of_adj ha₂_0_adj (Subtype.ext h)
  have hv₂_0_norm : ‖v₂_0‖ = 1 :=
    norm_unitVec fun h ↦ T.graph.ne_of_adj hb₂_0_adj (Subtype.ext h)
  have hN₂_0_eq : T.graph.neighborFinset s₂ = {s₁, a₂_0, b₂_0} := by
    rw [← Finset.insert_erase ((T.graph.mem_neighborFinset _ _).mpr hadj.symm), her₂_eq]
  have hsum₂_0 : e₀ + u₂_0 + v₂_0 = 0 := by
    have h0 := (T.sum_unitVec_and_angle_of_isCandidateOptimal hcand hs₂).1
    rw [hN₂_0_eq, Finset.sum_insert (by
        simp [(Finset.mem_erase.mp ha₂_0_er).1.symm, (Finset.mem_erase.mp hb₂_0_er).1.symm]),
      Finset.sum_pair hab₂_0_ne, ← add_assoc] at h0
    exact h0
  have huv₂_0_inner : ⟪u₂_0, v₂_0⟫ = -(1 / 2) := by
    have hsq : ‖u₂_0 + v₂_0‖ ^ 2 = 1 := by
      have h1 : u₂_0 + v₂_0 = -e₀ := by
        calc u₂_0 + v₂_0 = e₀ + u₂_0 + v₂_0 - e₀ := by abel
          _ = -e₀ := by rw [hsum₂_0, zero_sub]
      rw [h1, norm_neg, he₀_norm]; norm_num
    rw [norm_add_sq_real, hu₂_0_norm, hv₂_0_norm] at hsq
    linarith
  have hn₂_0_orth : ⟪e₀, n₂_0⟫ = 0 := by
    have h1 : u₂_0 + v₂_0 = -e₀ := by
      calc u₂_0 + v₂_0 = e₀ + u₂_0 + v₂_0 - e₀ := by abel
        _ = -e₀ := by rw [hsum₂_0, zero_sub]
    have heu : ⟪e₀, u₂_0⟫ = -(1 / 2) := by
      have : e₀ = -(u₂_0 + v₂_0) := by rw [h1, neg_neg]
      rw [this, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hu₂_0_norm,
        real_inner_comm u₂_0 v₂_0, huv₂_0_inner]
      norm_num
    have hev : ⟪e₀, v₂_0⟫ = -(1 / 2) := by
      have : e₀ = -(u₂_0 + v₂_0) := by rw [h1, neg_neg]
      rw [this, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hv₂_0_norm,
        huv₂_0_inner]
      norm_num
    simp only [n₂_0, real_inner_smul_right, inner_sub_right, heu, hev]
    ring
  have hn₂_0_norm : ‖n₂_0‖ = 1 := by
    have hdiff_sq : ‖u₂_0 - v₂_0‖ ^ 2 = 3 := by
      rw [norm_sub_sq_real, hu₂_0_norm, hv₂_0_norm, huv₂_0_inner]; norm_num
    have hdiff_norm : ‖u₂_0 - v₂_0‖ = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (norm_nonneg (u₂_0 - v₂_0)), hdiff_sq]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hdiff_norm,
      one_div_mul_cancel hsqrt3_pos.ne']
  have horient : ∃ (a₂ b₂ : ↥T.vertices) (n₂ : E),
      a₂ ≠ b₂ ∧
      (T.graph.neighborFinset s₂).erase s₁ = {a₂, b₂} ∧
      ⟪e₀, n₂⟫ = 0 ∧ ‖n₂‖ = 1 ∧ 0 ≤ ⟪n₁, n₂⟫ ∧
      unitVec (s₂ : E) (a₂ : E) =
        -(1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • n₂ ∧
      unitVec (s₂ : E) (b₂ : E) =
        -(1 / 2 : ℝ) • e₀ - (Real.sqrt 3 / 2) • n₂ := by
    have h1 : u₂_0 + v₂_0 = -e₀ := by
      calc u₂_0 + v₂_0 = e₀ + u₂_0 + v₂_0 - e₀ := by abel
        _ = -e₀ := by rw [hsum₂_0, zero_sub]
    have hu_eq : u₂_0 = -(1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • n₂_0 := by
      have he : e₀ = -(u₂_0 + v₂_0) := by rw [h1, neg_neg]
      simp only [n₂_0, he, smul_smul, hc_sqrt3]
      module
    have hv_eq : v₂_0 = -(1 / 2 : ℝ) • e₀ - (Real.sqrt 3 / 2) • n₂_0 := by
      have he : e₀ = -(u₂_0 + v₂_0) := by rw [h1, neg_neg]
      simp only [n₂_0, he, smul_smul, hc_sqrt3]
      module
    by_cases hnn : 0 ≤ ⟪n₁, n₂_0⟫
    · exact ⟨a₂_0, b₂_0, n₂_0, hab₂_0_ne, her₂_eq, hn₂_0_orth, hn₂_0_norm, hnn, hu_eq, hv_eq⟩
    · refine ⟨b₂_0, a₂_0, -n₂_0, hab₂_0_ne.symm, by rw [her₂_eq, Finset.pair_comm],
        by rw [inner_neg_right, hn₂_0_orth, neg_zero], by rw [norm_neg, hn₂_0_norm],
        by rw [inner_neg_right]; linarith, ?_, ?_⟩
      · change v₂_0 = _; rw [hv_eq]; module
      · change u₂_0 = _; rw [hu_eq]; module
  obtain ⟨a₂, b₂, n₂, hab₂_ne, her₂_ab, hn₂_orth, hn₂_norm, hn₁₂_nn, hu₂_decomp, hv₂_decomp⟩ :=
    horient
  have ha₂_er : a₂ ∈ (T.graph.neighborFinset s₂).erase s₁ :=
    her₂_ab ▸ Finset.mem_insert_self a₂ {b₂}
  have hb₂_er : b₂ ∈ (T.graph.neighborFinset s₂).erase s₁ :=
    her₂_ab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
  have ha₂_adj : T.graph.Adj s₂ a₂ :=
    (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp ha₂_er).2
  have hb₂_adj : T.graph.Adj s₂ b₂ :=
    (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb₂_er).2
  have ha₂_ne_s₁ : a₂ ≠ s₁ := (Finset.mem_erase.mp ha₂_er).1
  have hb₂_ne_s₁ : b₂ ≠ s₁ := (Finset.mem_erase.mp hb₂_er).1
  -- Construct o, x₁, y₁, x₂, y₂, r₁, r₂ and verify Fermat geometry
  let γ : ℝ := ‖n₁ + n₂‖ / 2
  have hsum_n_sq : ‖n₁ + n₂‖ ^ 2 = 2 + 2 * ⟪n₁, n₂⟫ := by
    rw [norm_add_sq_real, hn₁_norm, hn₂_norm]; ring
  have hdiff_n_sq : ‖n₁ - n₂‖ ^ 2 = 4 * (1 - γ ^ 2) := by
    have h1 : ‖n₁ - n₂‖ ^ 2 = 2 - 2 * ⟪n₁, n₂⟫ := by
      rw [norm_sub_sq_real, hn₁_norm, hn₂_norm]; ring
    have h2 : γ ^ 2 = (2 + 2 * ⟪n₁, n₂⟫) / 4 := by
      simp only [γ, div_pow, hsum_n_sq]; norm_num
    linarith
  have hγ_sq_ge : 1 / 2 ≤ γ ^ 2 := by
    have h2 : γ ^ 2 = (2 + 2 * ⟪n₁, n₂⟫) / 4 := by
      simp only [γ, div_pow, hsum_n_sq]; norm_num
    linarith
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_le_one : γ ≤ 1 := by
    have : ‖n₁ + n₂‖ ≤ ‖n₁‖ + ‖n₂‖ := norm_add_le n₁ n₂
    rw [hn₁_norm, hn₂_norm] at this
    dsimp [γ]; linarith
  have hsqrt3_γ_ge : Real.sqrt 6 / 2 ≤ Real.sqrt 3 * γ := by
    have hsq : (Real.sqrt 6 / 2) ^ 2 ≤ (Real.sqrt 3 * γ) ^ 2 := by
      rw [div_pow, mul_pow, hsq6, hsq3]
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hsum_n_pos : 0 < ‖n₁ + n₂‖ := by
    by_contra! hle
    have h0 : ‖n₁ + n₂‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hγ0 : γ = 0 := by simp [γ, h0]
    rw [hγ0] at hγ_sq_ge
    norm_num at hγ_sq_ge
  let e_w : E := ‖n₁ + n₂‖⁻¹ • (n₁ + n₂)
  have he_w_norm : ‖e_w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsum_n_pos.le),
      inv_mul_cancel₀ hsum_n_pos.ne']
  have he₀_ew : ⟪e₀, e_w⟫ = 0 := by
    simp [e_w, real_inner_smul_right, inner_add_right, hn₁_orth, hn₂_orth]
  have hdiff_ew : ⟪n₁ - n₂, e_w⟫ = 0 := by
    simp only [e_w, real_inner_smul_right, inner_sub_left, inner_add_right,
      real_inner_self_eq_norm_sq, hn₁_norm, hn₂_norm, real_inner_comm n₂ n₁]
    ring
  have he₀_diff : ⟪e₀, n₁ - n₂⟫ = 0 := by
    rw [inner_sub_right, hn₁_orth, hn₂_orth, sub_zero]
  let o : E := (1 / 2 : ℝ) • ((s₁ : E) + (s₂ : E))
  have hs₁_o : (s₁ : E) = o + (s_len / 2) • e₀ := by
    have : (s₁ : E) = o + (1 / 2 : ℝ) • ((s₁ : E) - (s₂ : E)) := by simp only [o]; module
    rw [this, hs₁_sub_s₂, smul_smul]; ring_nf
  have hs₂_o : (s₂ : E) = o - (s_len / 2) • e₀ := by
    have : (s₂ : E) = o - (1 / 2 : ℝ) • ((s₁ : E) - (s₂ : E)) := by simp only [o]; module
    rw [this, hs₁_sub_s₂, smul_smul]; ring_nf
  let x₁ : E := (s₁ : E) + L₀ • unitVec (s₁ : E) (a₁ : E)
  let y₁ : E := (s₁ : E) + L₀ • unitVec (s₁ : E) (b₁ : E)
  let x₂ : E := (s₂ : E) + L₀ • unitVec (s₂ : E) (a₂ : E)
  let y₂ : E := (s₂ : E) + L₀ • unitVec (s₂ : E) (b₂ : E)
  let X : ℝ := ‖x₁ - x₂‖
  have hx₁₂_vec : x₁ - x₂ = (s_len + L₀) • e₀ + (L₀ * Real.sqrt 3 / 2) • (n₁ - n₂) := by
    change (s₁ : E) + L₀ • u₁ - ((s₂ : E) + L₀ • unitVec (s₂ : E) (a₂ : E)) = _
    rw [hu₁_decomp, hu₂_decomp, hs₁_o, hs₂_o]
    module
  have hX_sq : X ^ 2 = (s_len + L₀) ^ 2 + 3 * L₀ ^ 2 * (1 - γ ^ 2) := by
    dsimp only [X]
    rw [hx₁₂_vec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), he₀_norm, mul_one, mul_pow, hdiff_n_sq,
      real_inner_smul_left, real_inner_smul_right, he₀_diff,
      div_pow, mul_pow L₀ (Real.sqrt 3) 2, hsq3]
    ring
  let t : ℝ := L₀ * Real.sqrt 3 * γ / 2 - X / (2 * Real.sqrt 3)
  have hs_lt_γ : s_len + L₀ < Real.sqrt 3 * γ * L₀ := by
    have : (Real.sqrt 6 / 2 - 1) * L₀ ≤ (Real.sqrt 3 * γ - 1) * L₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hL₀_pos.le
    linarith
  have ht_nn : 0 ≤ t := by
    have hX_le : X ^ 2 ≤ (3 * γ * L₀) ^ 2 := by
      have h1 : (s_len + L₀) ^ 2 ≤ 3 * γ ^ 2 * L₀ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hs_lt_γ.le 2
        rw [mul_pow, mul_pow, hsq3] at this
        linarith
      have h2 : (s_len + L₀) ^ 2 + 3 * L₀ ^ 2 * (1 - γ ^ 2) ≤ 3 * L₀ ^ 2 := by
        have hid : 3 * γ ^ 2 * L₀ ^ 2 + 3 * L₀ ^ 2 * (1 - γ ^ 2) = 3 * L₀ ^ 2 := by ring
        linarith
      have h3 : 3 * L₀ ^ 2 ≤ (3 * γ * L₀) ^ 2 := by
        have h9 : (3 : ℝ) ≤ 9 * γ ^ 2 := by linarith [hγ_sq_ge]
        calc 3 * L₀ ^ 2 ≤ (9 * γ ^ 2) * L₀ ^ 2 :=
              mul_le_mul_of_nonneg_right h9 (sq_nonneg L₀)
          _ = (3 * γ * L₀) ^ 2 := by ring
      rw [hX_sq]
      exact h2.trans h3
    have hX_le' : X ≤ 3 * γ * L₀ :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hX_le
    have hdiv : X / (2 * Real.sqrt 3) ≤ (3 * γ * L₀) / (2 * Real.sqrt 3) :=
      div_le_div_of_nonneg_right hX_le' (by positivity)
    have hsimp : (3 * γ * L₀) / (2 * Real.sqrt 3) = L₀ * Real.sqrt 3 * γ / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      linear_combination 2 * γ * L₀ * (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)).symm
    dsimp [t]; linarith
  let r₁ : E := o + t • e_w
  let r₂ : E := o - t • e_w
  have hr₁₂_dist : dist r₁ r₂ = L₀ * Real.sqrt 3 * γ - X / Real.sqrt 3 := by
    have hsub : r₁ - r₂ = (2 * t) • e_w := by simp only [r₁, r₂]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), he_w_norm, mul_one]
    dsimp [t]
    field_simp [hsqrt3_pos.ne']
  have hsum_n_ew : n₁ + n₂ = (2 * γ) • e_w := by
    simp only [γ, e_w, smul_smul]
    rw [show 2 * (‖n₁ + n₂‖ / 2) * ‖n₁ + n₂‖⁻¹ = 1 by field_simp [hsum_n_pos.ne'], one_smul]
  obtain ⟨hc_vec1, hc_vec2, hc_vec3, hc_vec4⟩ :=
    fermat_corner_vecs o e₀ n₁ n₂ e_w s_len L₀ (Real.sqrt 3) γ (X / (2 * Real.sqrt 3)) hsum_n_ew
  have hcorner_alg := fermat_corner_sq_algebra s_len L₀ γ X hX_sq
  have hx₁_r₁ : dist x₁ r₁ = X / Real.sqrt 3 := by
    have hvec : x₁ - r₁ =
        ((s_len + L₀) / 2) • e₀ + (L₀ * Real.sqrt 3 / 4) • (n₁ - n₂) +
          (X / (2 * Real.sqrt 3)) • e_w := by
      change (s₁ : E) + L₀ • u₁ - (o + t • e_w) = _
      rw [hu₁_decomp, hs₁_o]; exact hc_vec1
    have hsq : ‖x₁ - r₁‖ ^ 2 = (X / Real.sqrt 3) ^ 2 := by
      rw [hvec, norm_smul_add3_orth_sq he₀_norm he_w_norm he₀_diff he₀_ew hdiff_ew, hdiff_n_sq,
        hcorner_alg]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq,
      Real.sqrt_sq (div_nonneg (norm_nonneg _) hsqrt3_pos.le)]
  have hx₂_r₁ : dist x₂ r₁ = X / Real.sqrt 3 := by
    have hvec : x₂ - r₁ =
        (-(s_len + L₀) / 2) • e₀ + (-(L₀ * Real.sqrt 3 / 4)) • (n₁ - n₂) +
          (X / (2 * Real.sqrt 3)) • e_w := by
      change (s₂ : E) + L₀ • unitVec (s₂ : E) (a₂ : E) - (o + t • e_w) = _
      rw [hu₂_decomp, hs₂_o]; exact hc_vec2
    have hsq : ‖x₂ - r₁‖ ^ 2 = (X / Real.sqrt 3) ^ 2 := by
      rw [hvec, norm_smul_add3_orth_sq he₀_norm he_w_norm he₀_diff he₀_ew hdiff_ew, hdiff_n_sq,
        neg_div, neg_sq, neg_sq, hcorner_alg]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq,
      Real.sqrt_sq (div_nonneg (norm_nonneg _) hsqrt3_pos.le)]
  have hy₁_r₂ : dist y₁ r₂ = X / Real.sqrt 3 := by
    have hvec : y₁ - r₂ =
        ((s_len + L₀) / 2) • e₀ + (-(L₀ * Real.sqrt 3 / 4)) • (n₁ - n₂) +
          (-(X / (2 * Real.sqrt 3))) • e_w := by
      change (s₁ : E) + L₀ • v₁ - (o - t • e_w) = _
      rw [hv₁_decomp, hs₁_o]; exact hc_vec3
    have hsq : ‖y₁ - r₂‖ ^ 2 = (X / Real.sqrt 3) ^ 2 := by
      rw [hvec, norm_smul_add3_orth_sq he₀_norm he_w_norm he₀_diff he₀_ew hdiff_ew, hdiff_n_sq,
        neg_sq, neg_sq, hcorner_alg]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq,
      Real.sqrt_sq (div_nonneg (norm_nonneg _) hsqrt3_pos.le)]
  have hy₂_r₂ : dist y₂ r₂ = X / Real.sqrt 3 := by
    have hvec : y₂ - r₂ =
        (-(s_len + L₀) / 2) • e₀ + (L₀ * Real.sqrt 3 / 4) • (n₁ - n₂) +
          (-(X / (2 * Real.sqrt 3))) • e_w := by
      change (s₂ : E) + L₀ • unitVec (s₂ : E) (b₂ : E) - (o - t • e_w) = _
      rw [hv₂_decomp, hs₂_o]; exact hc_vec4
    have hsq : ‖y₂ - r₂‖ ^ 2 = (X / Real.sqrt 3) ^ 2 := by
      rw [hvec, norm_smul_add3_orth_sq he₀_norm he_w_norm he₀_diff he₀_ew hdiff_ew, hdiff_n_sq,
        neg_div, neg_sq, neg_sq, hcorner_alg]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq,
      Real.sqrt_sq (div_nonneg (norm_nonneg _) hsqrt3_pos.le)]
  -- Segment stub distances along the 4 edges
  have hstub_dist : ∀ (p q : E), p ≠ q → L₀ ≤ dist p q →
      dist (p + L₀ • unitVec p q) q = dist p q - L₀ := by
    intro p q hpq hle
    have hd_pos : 0 < dist p q := dist_pos.mpr hpq
    have hdiff : p + L₀ • unitVec p q - q =
        (L₀ * (dist p q)⁻¹ - 1) • (q - p) := by
      simp only [unitVec_eq_smul_sub, smul_smul]
      calc p + (L₀ * (dist p q)⁻¹) • (q - p) - q
          = (L₀ * (dist p q)⁻¹) • (q - p) - (1 : ℝ) • (q - p) := by rw [one_smul]; abel
        _ = (L₀ * (dist p q)⁻¹ - 1) • (q - p) := (sub_smul _ _ _).symm
    have hle1 : L₀ * (dist p q)⁻¹ ≤ 1 := (div_le_one hd_pos).mpr hle
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith),
      ← dist_eq_norm, dist_comm q p]
    field_simp [hd_pos.ne']
    ring
  have hstub_a₁ : dist x₁ (a₁ : E) = dist (s₁ : E) (a₁ : E) - L₀ :=
    hstub_dist _ _ (fun h ↦ T.graph.ne_of_adj ha₁_adj (Subtype.ext h))
      (hL₁ a₁ ha₁_adj ha₁_ne_s₂)
  have hstub_b₁ : dist y₁ (b₁ : E) = dist (s₁ : E) (b₁ : E) - L₀ :=
    hstub_dist _ _ (fun h ↦ T.graph.ne_of_adj hb₁_adj (Subtype.ext h))
      (hL₁ b₁ hb₁_adj hb₁_ne_s₂)
  have hstub_a₂ : dist x₂ (a₂ : E) = dist (s₂ : E) (a₂ : E) - L₀ :=
    hstub_dist _ _ (fun h ↦ T.graph.ne_of_adj ha₂_adj (Subtype.ext h))
      (hL₂ a₂ ha₂_adj ha₂_ne_s₁)
  have hstub_b₂ : dist y₂ (b₂ : E) = dist (s₂ : E) (b₂ : E) - L₀ :=
    hstub_dist _ _ (fun h ↦ T.graph.ne_of_adj hb₂_adj (Subtype.ext h))
      (hL₂ b₂ hb₂_adj hb₂_ne_s₁)
  -- Strict algebraic cost comparison: √3 X + √3 γ L₀ - 4 L₀ < s_len
  have hstrict_fermat :
      4 * (X / Real.sqrt 3) + (L₀ * Real.sqrt 3 * γ - X / Real.sqrt 3) - 4 * L₀ < s_len := by
    have hsimp_lhs :
        4 * (X / Real.sqrt 3) + (L₀ * Real.sqrt 3 * γ - X / Real.sqrt 3) =
          Real.sqrt 3 * X + Real.sqrt 3 * γ * L₀ := by
      apply mul_right_cancel₀ hsqrt3_pos.ne'
      linear_combination 3 * div_mul_cancel₀ X hsqrt3_pos.ne' - X * hsq3
    rw [hsimp_lhs]
    let u_val : ℝ := s_len + L₀
    let c_val : ℝ := Real.sqrt 3 * γ * L₀
    let R_val : ℝ := s_len + 4 * L₀ - c_val
    have hR_pos : 0 < R_val := by
      have hc_le : c_val ≤ Real.sqrt 3 * L₀ := by
        dsimp [c_val]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hsqrt3_pos.le hγ_le_one) hL₀_pos.le
      have h3_lt4 : Real.sqrt 3 < 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hmul_lt : Real.sqrt 3 * L₀ < 4 * L₀ := mul_lt_mul_of_pos_right h3_lt4 hL₀_pos
      dsimp [R_val]; linarith
    have hpoly : R_val ^ 2 - 3 * X ^ 2 = 2 * (c_val - u_val) * (2 * c_val + u_val - 3 * L₀) := by
      have hc_sq' : 3 * L₀ ^ 2 * (1 - γ ^ 2) = 3 * L₀ ^ 2 - c_val ^ 2 := by
        dsimp [c_val]; rw [mul_pow, mul_pow, hsq3]; ring
      dsimp only [R_val, u_val]
      rw [hX_sq, hc_sq']
      ring
    have hfac1 : 0 < c_val - u_val := by dsimp [c_val, u_val]; linarith
    have hfac2 : 0 < 2 * c_val + u_val - 3 * L₀ := by
      have hc_ge : Real.sqrt 6 / 2 * L₀ ≤ c_val := by
        dsimp [c_val]; exact mul_le_mul_of_nonneg_right hsqrt3_γ_ge hL₀_pos.le
      have h6_gt : 2 * L₀ < Real.sqrt 6 * L₀ := mul_lt_mul_of_pos_right hsqrt6_gt2 hL₀_pos
      dsimp [u_val]
      linarith
    have hsq_lt : (Real.sqrt 3 * X) ^ 2 < R_val ^ 2 := by
      have hprod_pos : 0 < 2 * (c_val - u_val) * (2 * c_val + u_val - 3 * L₀) := by positivity
      rw [mul_pow, hsq3]
      linarith [hpoly, hprod_pos]
    have hlt_R : Real.sqrt 3 * X < R_val := by
      by_contra! hge
      have := pow_le_pow_left₀ hR_pos.le hge 2
      linarith
    dsimp [R_val, c_val] at hlt_R
    linarith
  -- Build the modified connected graph on W' = V_rem ⊕ Fin 6 replacing the 5 edges
  let E_del : Finset (Sym2 ↥T.vertices) :=
    {s(s₁, s₂), s(s₁, a₁), s(s₁, b₁), s(s₂, a₂), s(s₂, b₂)}
  let E_keep : Finset (Sym2 ↥T.vertices) := T.graph.edgeFinset \ E_del
  let V_rem := {v : ↥T.vertices // v ≠ s₁ ∧ v ≠ s₂}
  let W' := V_rem ⊕ Fin 6
  let f' : W' → E
    | .inl v => (v.1 : E)
    | .inr 0 => x₁
    | .inr 1 => y₁
    | .inr 2 => x₂
    | .inr 3 => y₂
    | .inr 4 => r₁
    | .inr 5 => r₂
  have ha₁_rem : a₁ ≠ s₁ ∧ a₁ ≠ s₂ := ⟨T.graph.ne_of_adj ha₁_adj.symm, ha₁_ne_s₂⟩
  have hb₁_rem : b₁ ≠ s₁ ∧ b₁ ≠ s₂ := ⟨T.graph.ne_of_adj hb₁_adj.symm, hb₁_ne_s₂⟩
  have ha₂_rem : a₂ ≠ s₁ ∧ a₂ ≠ s₂ := ⟨ha₂_ne_s₁, T.graph.ne_of_adj ha₂_adj.symm⟩
  have hb₂_rem : b₂ ≠ s₁ ∧ b₂ ≠ s₂ := ⟨hb₂_ne_s₁, T.graph.ne_of_adj hb₂_adj.symm⟩
  let E_new : Finset (Sym2 W') :=
    {s(.inl ⟨a₁, ha₁_rem⟩, .inr 0), s(.inl ⟨b₁, hb₁_rem⟩, .inr 1),
     s(.inl ⟨a₂, ha₂_rem⟩, .inr 2), s(.inl ⟨b₂, hb₂_rem⟩, .inr 3),
     s(.inr 0, .inr 4), s(.inr 2, .inr 4), s(.inr 1, .inr 5), s(.inr 3, .inr 5),
     s(.inr 4, .inr 5)}
  let E_kept_W' : Finset (Sym2 W') :=
    (Finset.univ : Finset (Sym2 V_rem)).filter (fun e ↦
      Sym2.map (Subtype.val : V_rem → ↥T.vertices) e ∈ T.graph.edgeFinset)
      |>.image (Sym2.map Sum.inl)
  let H : _root_.SimpleGraph W' :=
    _root_.SimpleGraph.fromEdgeSet ((E_kept_W' ∪ E_new : Finset (Sym2 W')) : Set (Sym2 W'))
  have hH_mem_iff : ∀ u v : W', u ≠ v → s(u, v) ∈ E_kept_W' ∪ E_new → H.Adj u v := by
    intro u v huv hmem
    rw [_root_.SimpleGraph.fromEdgeSet_adj]
    exact ⟨Finset.mem_coe.mpr hmem, huv⟩
  have hr4_reach_new : ∀ k : Fin 6, H.Reachable (.inr 4) (.inr k) := by
    have h45 : H.Adj (.inr 4) (.inr 5) :=
      hH_mem_iff _ _ (Sum.inr_injective.ne (by decide))
        (Finset.mem_union_right _ (by simp [E_new]))
    have h04 : H.Adj (.inr 0) (.inr 4) :=
      hH_mem_iff _ _ (Sum.inr_injective.ne (by decide))
        (Finset.mem_union_right _ (by simp [E_new]))
    have h24 : H.Adj (.inr 2) (.inr 4) :=
      hH_mem_iff _ _ (Sum.inr_injective.ne (by decide))
        (Finset.mem_union_right _ (by simp [E_new]))
    have h15 : H.Adj (.inr 1) (.inr 5) :=
      hH_mem_iff _ _ (Sum.inr_injective.ne (by decide))
        (Finset.mem_union_right _ (by simp [E_new]))
    have h35 : H.Adj (.inr 3) (.inr 5) :=
      hH_mem_iff _ _ (Sum.inr_injective.ne (by decide))
        (Finset.mem_union_right _ (by simp [E_new]))
    intro k
    fin_cases k
    · exact h04.symm.reachable
    · exact h45.reachable.trans h15.symm.reachable
    · exact h24.symm.reachable
    · exact h45.reachable.trans h35.symm.reachable
    · exact _root_.SimpleGraph.Reachable.refl _
    · exact h45.reachable
  have hr4_a₁ : H.Reachable (.inr 4) (.inl ⟨a₁, ha₁_rem⟩) :=
    (hr4_reach_new 0).trans (hH_mem_iff _ _ Sum.inr_ne_inl
      (Finset.mem_union_right _ (by rw [Sym2.eq_swap]; simp [E_new]))).reachable
  have hr4_b₁ : H.Reachable (.inr 4) (.inl ⟨b₁, hb₁_rem⟩) :=
    (hr4_reach_new 1).trans (hH_mem_iff _ _ Sum.inr_ne_inl
      (Finset.mem_union_right _ (by rw [Sym2.eq_swap]; simp [E_new]))).reachable
  have hr4_a₂ : H.Reachable (.inr 4) (.inl ⟨a₂, ha₂_rem⟩) :=
    (hr4_reach_new 2).trans (hH_mem_iff _ _ Sum.inr_ne_inl
      (Finset.mem_union_right _ (by rw [Sym2.eq_swap]; simp [E_new]))).reachable
  have hr4_b₂ : H.Reachable (.inr 4) (.inl ⟨b₂, hb₂_rem⟩) :=
    (hr4_reach_new 3).trans (hH_mem_iff _ _ Sum.inr_ne_inl
      (Finset.mem_union_right _ (by rw [Sym2.eq_swap]; simp [E_new]))).reachable
  have hN₂_eq : T.graph.neighborFinset s₂ = {s₁, a₂, b₂} := by
    rw [← Finset.insert_erase ((T.graph.mem_neighborFinset _ _).mpr hadj.symm), her₂_ab]
  have hr4_rem : ∀ v : V_rem, H.Reachable (.inr 4) (.inl v) := by
    intro v
    obtain ⟨wk⟩ := T.isTree.connected s₁ v.1
    have hwalk_reach : ∀ (x y : ↥T.vertices) (w : T.graph.Walk x y),
        (x = s₁ ∨ x = s₂ ∨ ∃ hx : x ≠ s₁ ∧ x ≠ s₂, H.Reachable (.inr 4) (.inl ⟨x, hx⟩)) →
        ∀ hy : y ≠ s₁ ∧ y ≠ s₂, H.Reachable (.inr 4) (.inl ⟨y, hy⟩) := by
      intro x y w
      induction w with
      | nil =>
        rintro (rfl | rfl | ⟨hx, hr⟩) hy
        · exact (hy.1 rfl).elim
        · exact (hy.2 rfl).elim
        · exact hr
      | @cons z₁ z₂ z₃ hz₁₂ rest ih =>
        intro hz₁ hy
        by_cases hz₂_s₁ : z₂ = s₁
        · subst hz₂_s₁; exact ih (Or.inl rfl) hy
        · by_cases hz₂_s₂ : z₂ = s₂
          · subst hz₂_s₂; exact ih (Or.inr (Or.inl rfl)) hy
          · have hz₂_rem : z₂ ≠ s₁ ∧ z₂ ≠ s₂ := ⟨hz₂_s₁, hz₂_s₂⟩
            have hreach_z₂ : H.Reachable (.inr 4) (.inl ⟨z₂, hz₂_rem⟩) := by
              rcases hz₁ with rfl | rfl | ⟨hz₁_rem, hr₁⟩
              · have hz₂_mem : z₂ ∈ ({s₂, a₁, b₁} : Finset ↥T.vertices) :=
                  hN₁_eq ▸ (T.graph.mem_neighborFinset _ _).mpr hz₁₂
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂_mem
                rcases hz₂_mem with rfl | rfl | rfl
                · exact (hz₂_s₂ rfl).elim
                · exact hr4_a₁
                · exact hr4_b₁
              · have hz₂_mem : z₂ ∈ ({s₁, a₂, b₂} : Finset ↥T.vertices) :=
                  hN₂_eq ▸ (T.graph.mem_neighborFinset _ _).mpr hz₁₂
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂_mem
                rcases hz₂_mem with rfl | rfl | rfl
                · exact (hz₂_s₁ rfl).elim
                · exact hr4_a₂
                · exact hr4_b₂
              · have hadj_H : H.Adj (.inl ⟨z₁, hz₁_rem⟩) (.inl ⟨z₂, hz₂_rem⟩) := by
                  refine hH_mem_iff _ _ (fun h ↦ T.graph.ne_of_adj hz₁₂
                    (congrArg Subtype.val (Sum.inl.inj h))) (Finset.mem_union_left _ ?_)
                  refine Finset.mem_image.mpr ⟨s(⟨z₁, hz₁_rem⟩, ⟨z₂, hz₂_rem⟩), ?_, rfl⟩
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (T.graph.mem_edgeFinset (e := s(z₁, z₂))).mpr hz₁₂⟩
                exact hr₁.trans hadj_H.reachable
            exact ih (Or.inr (Or.inr ⟨hz₂_rem, hreach_z₂⟩)) hy
    exact hwalk_reach s₁ v.1 wk (Or.inl rfl) v.2
  have hH_conn : H.Connected := by
    refine { preconnected := fun u w ↦ ?_, nonempty := ⟨.inr 4⟩ }
    have hu : H.Reachable (.inr 4) u := by
      rcases u with v | k
      · exact hr4_rem v
      · exact hr4_reach_new k
    have hw : H.Reachable (.inr 4) w := by
      rcases w with v | k
      · exact hr4_rem v
      · exact hr4_reach_new k
    exact hu.symm.trans hw
  have hf'_P : ∀ p ∈ P, ∃ w : W', f' w = p := by
    intro p hp
    have hp₁ : (⟨p, T.subset_vertices hp⟩ : ↥T.vertices) ≠ s₁ :=
      fun h ↦ hs₁ (congrArg Subtype.val h ▸ hp)
    have hp₂ : (⟨p, T.subset_vertices hp⟩ : ↥T.vertices) ≠ s₂ :=
      fun h ↦ hs₂ (congrArg Subtype.val h ▸ hp)
    exact ⟨.inl ⟨⟨p, T.subset_vertices hp⟩, hp₁, hp₂⟩, rfl⟩
  obtain ⟨T', _, hT'_cost⟩ := exists_steinerTree_le_edge_sum H hH_conn f' hf'_P
  -- Upper bound H.edgeFinset sum
  have hH_sub : ∀ (inst : Fintype H.edgeSet),
      @_root_.SimpleGraph.edgeFinset _ H inst ⊆ E_kept_W' ∪ E_new := by
    intro inst e he
    rw [@_root_.SimpleGraph.mem_edgeFinset _ H e inst] at he
    induction e using Sym2.ind with
    | _ u v => exact Finset.mem_coe.mp ((_root_.SimpleGraph.fromEdgeSet_adj _).mp he).1
  -- Show E_kept_W' maps injectively into E_keep = T.graph.edgeFinset \ E_del
  have hkept_sum : ∑ e ∈ E_kept_W', edgeLength f' e ≤
      ∑ e ∈ E_keep, edgeLength (Subtype.val : ↥T.vertices → E) e := by
    let F_rem : Finset (Sym2 V_rem) :=
      (Finset.univ : Finset (Sym2 V_rem)).filter fun e ↦
        Sym2.map (Subtype.val : V_rem → ↥T.vertices) e ∈ T.graph.edgeFinset
    rw [show E_kept_W' = F_rem.image (Sym2.map Sum.inl) from rfl,
      Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inl_injective h)]
    have hmap_in : ∀ e ∈ F_rem, Sym2.map (Subtype.val : V_rem → ↥T.vertices) e ∈ E_keep := by
      intro e he
      have he_T := (Finset.mem_filter.mp he).2
      refine Finset.mem_sdiff.mpr ⟨he_T, ?_⟩
      induction e using Sym2.ind with
      | _ u v =>
        change s(u.1, v.1) ∉ E_del
        intro hm
        simp only [E_del, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩) |
          (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩)
        · exact u.2.1 h
        · exact u.2.2 h
        · exact u.2.1 h
        · exact v.2.1 h
        · exact u.2.1 h
        · exact v.2.1 h
        · exact u.2.2 h
        · exact v.2.2 h
        · exact u.2.2 h
        · exact v.2.2 h
    calc ∑ e ∈ F_rem, edgeLength f' (Sym2.map Sum.inl e)
        = ∑ e ∈ F_rem.image (Sym2.map (Subtype.val : V_rem → ↥T.vertices)),
            edgeLength (Subtype.val : ↥T.vertices → E) e := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ u v =>
            change edgeLength f' s(.inl u, .inl v) =
              edgeLength (Subtype.val : ↥T.vertices → E) s(u.1, v.1)
            rw [edgeLength_mk, edgeLength_mk]
      _ ≤ ∑ e ∈ E_keep, edgeLength (Subtype.val : ↥T.vertices → E) e :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmap_in) fun e _ _ ↦ edgeLength_nonneg _ e
  -- Exact sum of the 5 deleted edges in E_del
  have hs₁_ne_s₂ : s₁ ≠ s₂ := T.graph.ne_of_adj hadj
  have hs₁_ne_a₁ : s₁ ≠ a₁ := T.graph.ne_of_adj ha₁_adj
  have hs₁_ne_b₁ : s₁ ≠ b₁ := T.graph.ne_of_adj hb₁_adj
  have hs₂_ne_b₂ : s₂ ≠ b₂ := T.graph.ne_of_adj hb₂_adj
  have hE_del_sub : E_del ⊆ T.graph.edgeFinset := by
    intro e he
    simp only [E_del, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact T.graph.mem_edgeFinset.mpr hadj
    · exact T.graph.mem_edgeFinset.mpr ha₁_adj
    · exact T.graph.mem_edgeFinset.mpr hb₁_adj
    · exact T.graph.mem_edgeFinset.mpr ha₂_adj
    · exact T.graph.mem_edgeFinset.mpr hb₂_adj
  have hdel_sum : ∑ e ∈ E_del, edgeLength (Subtype.val : ↥T.vertices → E) e =
      s_len + dist (s₁ : E) (a₁ : E) + dist (s₁ : E) (b₁ : E) +
        dist (s₂ : E) (a₂ : E) + dist (s₂ : E) (b₂ : E) := by
    have hnot1 : s(s₁, s₂) ∉ ({s(s₁, a₁), s(s₁, b₁), s(s₂, a₂), s(s₂, b₂)} :
        Finset (Sym2 ↥T.vertices)) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm
      · rcases Sym2.eq_iff.mp hm with ⟨_, h⟩ | ⟨h, _⟩
        · exact ha₁_ne_s₂ h.symm
        · exact hs₁_ne_a₁ h
      · rcases Sym2.eq_iff.mp hm with ⟨_, h⟩ | ⟨h, _⟩
        · exact hb₁_ne_s₂ h.symm
        · exact hs₁_ne_b₁ h
      · rcases Sym2.eq_iff.mp hm with ⟨h, _⟩ | ⟨h, _⟩
        · exact hs₁_ne_s₂ h
        · exact ha₂_ne_s₁ h.symm
      · rcases Sym2.eq_iff.mp hm with ⟨h, _⟩ | ⟨h, _⟩
        · exact hs₁_ne_s₂ h
        · exact hb₂_ne_s₁ h.symm
    have hnot2 : s(s₁, a₁) ∉ ({s(s₁, b₁), s(s₂, a₂), s(s₂, b₂)} :
        Finset (Sym2 ↥T.vertices)) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · rcases Sym2.eq_iff.mp hm with ⟨_, h⟩ | ⟨h, _⟩
        · exact hab₁_ne h
        · exact hs₁_ne_b₁ h
      · rcases Sym2.eq_iff.mp hm with ⟨h, _⟩ | ⟨_, h⟩
        · exact hs₁_ne_s₂ h
        · exact ha₁_ne_s₂ h
      · rcases Sym2.eq_iff.mp hm with ⟨h, _⟩ | ⟨_, h⟩
        · exact hs₁_ne_s₂ h
        · exact ha₁_ne_s₂ h
    have hnot3 : s(s₁, b₁) ∉ ({s(s₂, a₂), s(s₂, b₂)} :
        Finset (Sym2 ↥T.vertices)) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · rcases Sym2.eq_iff.mp hm with ⟨h, _⟩ | ⟨_, h⟩
        · exact hs₁_ne_s₂ h
        · exact hb₁_ne_s₂ h
      · rcases Sym2.eq_iff.mp hm with ⟨h, _⟩ | ⟨_, h⟩
        · exact hs₁_ne_s₂ h
        · exact hb₁_ne_s₂ h
    have hnot4 : s(s₂, a₂) ∉ ({s(s₂, b₂)} : Finset (Sym2 ↥T.vertices)) := by
      intro hm
      rw [Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with ⟨_, h⟩ | ⟨h, _⟩
      · exact hab₂_ne h
      · exact hs₂_ne_b₂ h
    simp only [E_del]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
      Finset.sum_insert hnot4, Finset.sum_singleton]
    simp only [edgeLength_mk, s_len]
    ring
  have hT_split : T.cost =
      ∑ e ∈ E_keep, edgeLength (Subtype.val : ↥T.vertices → E) e +
        ∑ e ∈ E_del, edgeLength (Subtype.val : ↥T.vertices → E) e := by
    rw [SteinerTree.cost_eq_sum]
    simp only [E_keep]
    exact (Finset.sum_sdiff hE_del_sub).symm
  -- Upper bound on ∑ e ∈ E_new, edgeLength f' e
  have hnew_le : ∑ e ∈ E_new, edgeLength f' e ≤
      dist x₁ (a₁ : E) + dist y₁ (b₁ : E) + dist x₂ (a₂ : E) + dist y₂ (b₂ : E) +
        dist x₁ r₁ + dist x₂ r₁ + dist y₁ r₂ + dist y₂ r₂ + dist r₁ r₂ := by
    have h1 := sum_insert_le_add (edgeLength f') s(.inl ⟨a₁, ha₁_rem⟩, .inr 0)
      {s(.inl ⟨b₁, hb₁_rem⟩, .inr 1), s(.inl ⟨a₂, ha₂_rem⟩, .inr 2),
       s(.inl ⟨b₂, hb₂_rem⟩, .inr 3), s(.inr 0, .inr 4), s(.inr 2, .inr 4),
       s(.inr 1, .inr 5), s(.inr 3, .inr 5), s(.inr 4, .inr 5)}
      (edgeLength_nonneg f' _)
    have h2 := sum_insert_le_add (edgeLength f') s(.inl ⟨b₁, hb₁_rem⟩, .inr 1)
      {s(.inl ⟨a₂, ha₂_rem⟩, .inr 2), s(.inl ⟨b₂, hb₂_rem⟩, .inr 3),
       s(.inr 0, .inr 4), s(.inr 2, .inr 4), s(.inr 1, .inr 5),
       s(.inr 3, .inr 5), s(.inr 4, .inr 5)} (edgeLength_nonneg f' _)
    have h3 := sum_insert_le_add (edgeLength f') s(.inl ⟨a₂, ha₂_rem⟩, .inr 2)
      {s(.inl ⟨b₂, hb₂_rem⟩, .inr 3), s(.inr 0, .inr 4), s(.inr 2, .inr 4),
       s(.inr 1, .inr 5), s(.inr 3, .inr 5), s(.inr 4, .inr 5)} (edgeLength_nonneg f' _)
    have h4 := sum_insert_le_add (edgeLength f') s(.inl ⟨b₂, hb₂_rem⟩, .inr 3)
      {s(.inr 0, .inr 4), s(.inr 2, .inr 4), s(.inr 1, .inr 5),
       s(.inr 3, .inr 5), s(.inr 4, .inr 5)} (edgeLength_nonneg f' _)
    have h5 := sum_insert_le_add (edgeLength f') s(.inr 0, .inr 4)
      {s(.inr 2, .inr 4), s(.inr 1, .inr 5), s(.inr 3, .inr 5), s(.inr 4, .inr 5)}
      (edgeLength_nonneg f' _)
    have h6 := sum_insert_le_add (edgeLength f') s(.inr 2, .inr 4)
      {s(.inr 1, .inr 5), s(.inr 3, .inr 5), s(.inr 4, .inr 5)} (edgeLength_nonneg f' _)
    have h7 := sum_insert_le_add (edgeLength f') s(.inr 1, .inr 5)
      {s(.inr 3, .inr 5), s(.inr 4, .inr 5)} (edgeLength_nonneg f' _)
    have h8 := sum_insert_le_add (edgeLength f') s(.inr 3, .inr 5)
      {s(.inr 4, .inr 5)} (edgeLength_nonneg f' _)
    simp only [E_new] at h1 ⊢
    simp only [Finset.sum_singleton, edgeLength_mk, f', dist_comm (a₁ : E) x₁,
      dist_comm (b₁ : E) y₁, dist_comm (a₂ : E) x₂,
        dist_comm (b₂ : E) y₂] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    linarith
  have hunion_lt_T : ∑ e ∈ E_kept_W' ∪ E_new, edgeLength f' e < T.cost := by
    have hunion_le : ∑ e ∈ E_kept_W' ∪ E_new, edgeLength f' e ≤
        ∑ e ∈ E_kept_W', edgeLength f' e + ∑ e ∈ E_new, edgeLength f' e := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg fun e (_ : e ∈ E_kept_W' ∩ E_new) ↦ edgeLength_nonneg f' e]
    calc ∑ e ∈ E_kept_W' ∪ E_new, edgeLength f' e
        ≤ ∑ e ∈ E_kept_W', edgeLength f' e + ∑ e ∈ E_new, edgeLength f' e := hunion_le
      _ ≤ ∑ e ∈ E_keep, edgeLength (Subtype.val : ↥T.vertices → E) e +
            (dist x₁ (a₁ : E) + dist y₁ (b₁ : E) + dist x₂ (a₂ : E) + dist y₂ (b₂ : E) +
              dist x₁ r₁ + dist x₂ r₁ + dist y₁ r₂ + dist y₂ r₂ + dist r₁ r₂) :=
          add_le_add hkept_sum hnew_le
      _ < T.cost := by
          rw [hT_split, hdel_sum, hstub_a₁, hstub_b₁, hstub_a₂, hstub_b₂,
            hx₁_r₁, hx₂_r₁, hy₁_r₂, hy₂_r₂, hr₁₂_dist]
          linarith [hstrict_fermat]
  exact not_lt_of_ge (hopt.1 T')
    ((hT'_cost.trans (Finset.sum_le_sum_of_subset_of_nonneg (hH_sub _)
      fun e _ _ ↦ edgeLength_nonneg f' e)).trans_lt hunion_lt_T)

/-- **Theorem 3.1 (`arxiv.tex:194-197`)**:
for any two adjacent Steiner points `s₁, s₂` in an optimal Steiner tree `T` in a real inner product
space `E`, `(√6 / 2 - 1) * steinerPairMinNeighborDist T s₁ s₂ ≤ dist s₁ s₂`. -/
theorem thm_3_1_steiner_edge_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (T : SteinerTree P) (hopt : T.IsOptimal)
    {s₁ s₂ : ↥T.vertices} (hs₁ : (s₁ : E) ∉ P) (hs₂ : (s₂ : E) ∉ P)
    (hadj : T.graph.Adj s₁ s₂) :
    (Real.sqrt 6 / 2 - 1) * steinerPairMinNeighborDist T s₁ s₂ ≤ dist (s₁ : E) (s₂ : E) :=
  steiner_edge_lower_bound_of_le T hopt hs₁ hs₂ hadj
    (fun _ hv hne ↦ steinerPairMinNeighborDist_le_left T hv hne)
    (fun _ hv hne ↦ steinerPairMinNeighborDist_le_right T hv hne)

/-- **Theorem 3.1 (`EuclideanSpace ℝ (Fin d)` specialization for `3 ≤ d`, `arxiv.tex:194-197`)**. -/
theorem thm_3_1_steiner_edge_lower_bound_euclideanSpace {d : ℕ} (_hd : 3 ≤ d)
    {P : Finset (EuclideanSpace ℝ (Fin d))} (T : SteinerTree P) (hopt : T.IsOptimal)
    {s₁ s₂ : ↥T.vertices} (hs₁ : (s₁ : EuclideanSpace ℝ (Fin d)) ∉ P)
    (hs₂ : (s₂ : EuclideanSpace ℝ (Fin d)) ∉ P) (hadj : T.graph.Adj s₁ s₂) :
    (Real.sqrt 6 / 2 - 1) * steinerPairMinNeighborDist T s₁ s₂ ≤
      dist (s₁ : EuclideanSpace ℝ (Fin d)) (s₂ : EuclideanSpace ℝ (Fin d)) :=
  thm_3_1_steiner_edge_lower_bound T hopt hs₁ hs₂ hadj

end Papers.arxiv_2312_01252
