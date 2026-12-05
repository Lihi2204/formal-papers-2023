/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.SeparatingHalfspaces

import Mathlib.Analysis.Convex.Caratheodory

/-!
# Threshold Gap Inequality (Lemma 4.10)

Formalizes the threshold gap inequality of Lemma 4.10 in Inoue–Nakamura (`arXiv:2310.19569`,
Section 4.1.5, `\label{lem:rsineq}`, `bound_v12.tex` lines 1382–1445):

- `WeightedDirectedGraph.constructedCpx_le_alphaPrimeF_sub_alphaF`: lower bound
  $\mathrm{cpx}_\sigma(v) \le \alpha'^{F}_{\Delta, v} - \alpha^{F}_{\Delta, v}$ for the Lemma 4.5
  invariants `constructedCpx`, `constructedR`, and `constructedS`.
- `WeightedDirectedGraph.StratifiedInvariants.betaVertex_eq_alphaPrimeVal_sub_cpx`: the exact
  formula $\beta_{\Delta, v} = \alpha'_{\Delta, v} - \mathrm{cpx}_\sigma(v)$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

namespace WeightedDirectedGraph


/-! ### 1. Threshold Gap Inequality (`\label{lem:rsineq}`, Section 4.1.5) -/

section ThresholdGap

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

private lemma constructedM_le_constructedS_of_mem {σ : Set (LatticeReal L)} {v u : LatticeReal L}
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v) (hu : u ∈ F) :
    G.constructedM L σ v u ≤ G.constructedS L σ v F := by
  classical
  have hu_rng : u ∈ Set.range (G.cycleNormMap L) :=
    (G.facetHalfspaceCuts_subset_powerset ((G.mem_minFacetHalfspaceCuts_iff L).mp hF).1 hu).1
  obtain ⟨q₀, rfl⟩ := hu_rng
  let U := ((G.cyclesFinset L).image (G.cycleNormMap L)).filter (· ∈ F)
  have hu_U : G.cycleNormMap L q₀ ∈ U := Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (G.mem_cyclesFinset L q₀), hu⟩
  have hw_mem : q₀.1.weight ∈ G.cycleWeightsAt L (G.cycleNormMap L q₀) :=
    (G.mem_cycleWeightsAt_iff L).mpr ⟨q₀, rfl, rfl⟩
  have hinner : G.constructedM L σ v (G.cycleNormMap L q₀) ≤
      ∑ d ∈ G.cycleWeightsAt L (G.cycleNormMap L q₀),
        (G.constructedM L σ v (G.cycleNormMap L q₀) +
          d * (G.cycleSupportCount L (G.cycleNormMap L q₀) d - 1)) := by
    calc
      G.constructedM L σ v (G.cycleNormMap L q₀) ≤
          G.constructedM L σ v (G.cycleNormMap L q₀) +
            q₀.1.weight * (G.cycleSupportCount L (G.cycleNormMap L q₀) q₀.1.weight - 1) :=
        Nat.le_add_right _ _
      _ ≤ _ := Finset.single_le_sum
        (f := fun d ↦ G.constructedM L σ v (G.cycleNormMap L q₀) +
          d * (G.cycleSupportCount L (G.cycleNormMap L q₀) d - 1))
        (fun _ _ ↦ Nat.zero_le _) hw_mem
  rw [G.constructedS_def L σ v F]
  exact hinner.trans (Finset.single_le_sum
    (f := fun u ↦ ∑ d ∈ G.cycleWeightsAt L u,
      (G.constructedM L σ v u + d * (G.cycleSupportCount L u d - 1)))
    (fun _ _ ↦ Nat.zero_le _) hu_U)

private lemma linearIndependent_of_affineIndependent_of_mem_facet [Module.Free ℤ L]
    [Module.Finite ℤ L] (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) {s : Finset (LatticeReal L)}
    (hsσ : (s : Set (LatticeReal L)) ⊆ σ)
    (haff : AffineIndependent ℝ ((↑) : s → LatticeReal L)) :
    LinearIndependent ℝ ((↑) : s → LatticeReal L) := by
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let φ_σ := facetFunctional P hP h0 σ hσ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg_sum : ∑ i : s, g i = 0 := by
    have hφ := congrArg φ_σ hg
    rw [map_zero, map_sum] at hφ
    have h1 : ∀ i : s, φ_σ (g i • i.1) = g i := fun i ↦ by
      rw [map_smul, smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ (hsσ i.2), mul_one]
    simp_rw [h1] at hφ
    exact hφ
  have hwv : Finset.univ.weightedVSub ((↑) : s → LatticeReal L) g = 0 := by
    rw [Finset.univ.weightedVSub_eq_linear_combination (p := ((↑) : s → LatticeReal L)) hg_sum]
    exact hg
  exact fun i ↦ haff Finset.univ g hg_sum hwv i (Finset.mem_univ i)

private lemma constructedCpx_le_constructedM_self [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) {v : LatticeReal L} (hvσ : v ∈ σ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v) (hvF : v ∈ F) :
    G.constructedCpx L σ v ≤ G.constructedM L σ v v := by
  classical
  have hM := (G.isMScale_def L σ v v (G.constructedM L σ v v)).mp
    (G.constructedM_spec L σ v v)
  have hlin : LinearIndependent ℝ ((↑) : ({v} : Finset (LatticeReal L)) → LatticeReal L) := by
    refine G.linearIndependent_of_affineIndependent_of_mem_facet L hG hσ
      (by simpa using hvσ) ?_
    intro s w hw _ i hi
    have hcard : s.card ≤ 1 := by
      have hsub : s ⊆ Finset.univ := Finset.subset_univ s
      have h1 := Finset.card_le_card hsub
      simpa using h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
    · exact False.elim (Finset.notMem_empty i (Finset.card_eq_zero.mp hc0 ▸ hi))
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc1
      simp only [Finset.sum_singleton] at hw
      simp only [Finset.mem_singleton] at *
      subst i
      exact hw
  have hle := hM.2 {v} (fun _ ↦ 1)
    (fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_singleton] at hx
      subst hx
      exact (G.mem_unionMinHalfspaceCuts_iff L).mpr ⟨F, hF, hvF⟩)
    hlin (Finset.mem_singleton_self v) (fun _ _ ↦ zero_le_one) (by simp) (by simp)
  have hcast : (G.constructedCpx L σ v : ℝ) ≤ (G.constructedM L σ v v : ℝ) := by linarith
  exact Nat.cast_le.mp hcast

private lemma exists_strict_convex_split_of_notMem_minCut [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) {v : LatticeReal L} (hvσ : v ∈ σ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v) (hv_notF : v ∉ F) :
    ∃ (v_F w : LatticeReal L) (t : ℝ),
      v_F ∈ F ∧
      t ∈ Set.Ioo 0 1 ∧
      w ∈ convexHull ℝ ((Set.range (G.cycleNormMap L) ∩ σ) \ F) ∧
      v = t • v_F + (1 - t) • w ∧
      (G.constructedCpx L σ v : ℝ) * t ≤ (G.constructedM L σ v v_F : ℝ) := by
  classical
  obtain ⟨v_F, hvF⟩ := G.nonempty_of_mem_minFacetHalfspaceCuts hG hσ hvσ hF
  have hchoice : ∀ F' ∈ G.minFacetHalfspaceCuts L σ v,
      ∃ x, x ∈ F' ∧ (F' = F → x = v_F) ∧ (F' ≠ F → x ∉ F) := by
    intro F' hF'
    by_cases hEq : F' = F
    · subst hEq
      exact ⟨v_F, hvF, fun _ ↦ rfl, fun hne ↦ False.elim (hne rfl)⟩
    · have hF'_min := (G.mem_minFacetHalfspaceCuts_iff L).mp hF'
      have hF_min := (G.mem_minFacetHalfspaceCuts_iff L).mp hF
      have hnot_sub : ¬ (F' ⊆ F) := fun hsub ↦
        hEq (Set.Subset.antisymm hsub (hF_min.2 F' hF'_min.1 hsub))
      obtain ⟨y, hyF', hy_notF⟩ := Set.not_subset.mp hnot_sub
      exact ⟨y, hyF', fun heq ↦ False.elim (hEq heq), fun _ ↦ hy_notF⟩
  let u : Set (LatticeReal L) → LatticeReal L := fun F' ↦
    if h : F' ∈ G.minFacetHalfspaceCuts L σ v then Classical.choose (hchoice F' h) else 0
  have huF' : ∀ F' ∈ G.minFacetHalfspaceCuts L σ v, u F' ∈ F' := fun F' hF' ↦ by
    dsimp only [u]; simp only [hF', ↓reduceDIte]; exact (Classical.choose_spec (hchoice F' hF')).1
  have hu_eq : ∀ F' ∈ G.minFacetHalfspaceCuts L σ v, F' = F → u F' = v_F := fun F' hF' hEq ↦ by
    dsimp only [u]; simp only [hF', ↓reduceDIte]
    exact (Classical.choose_spec (hchoice F' hF')).2.1 hEq
  have hu_ne : ∀ F' ∈ G.minFacetHalfspaceCuts L σ v, F' ≠ F → u F' ∉ F := fun F' hF' hNe ↦ by
    dsimp only [u]; simp only [hF', ↓reduceDIte]
    exact (Classical.choose_spec (hchoice F' hF')).2.2 hNe
  have hv_conv : v ∈ convexHull ℝ (u '' G.minFacetHalfspaceCuts L σ v) :=
    G.mem_convexHull_minFacetHalfspaceCuts hvσ u huF'
  obtain ⟨ι, _inst_fin, f, α₀, hf_mem, hf_aff, hα₀_pos, hα₀_sum, hα₀_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv_conv
  let s : Finset (LatticeReal L) := Finset.univ.image f
  let α : LatticeReal L → ℝ := fun x ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ f j = x), α₀ j
  have hs_sub : (s : Set (LatticeReal L)) ⊆ u '' G.minFacetHalfspaceCuts L σ v := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hf_mem (Set.mem_range_self j)
  have hα_pos : ∀ x ∈ s, 0 < α x := by
    intro x hx
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.sum_pos (fun j _ ↦ hα₀_pos j)
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩⟩
  have hα_sum : ∑ x ∈ s, α x = 1 := by
    dsimp only [α, s]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f) (g := f)
      (f := α₀) (fun j _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ j))]
    exact hα₀_sum
  have hα_comb : ∑ x ∈ s, α x • x = v := by
    dsimp only [α, s]
    have h1 : ∀ x ∈ Finset.univ.image f,
        (∑ j ∈ Finset.univ.filter (fun j ↦ f j = x), α₀ j) • x =
          ∑ j ∈ Finset.univ.filter (fun j ↦ f j = x), α₀ j • f j := by
      intro x _
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl h1,
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f) (g := f)
        (f := fun j ↦ α₀ j • f j) (fun j _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ j))]
    exact hα₀_comb
  let g : ι → s := fun j ↦ ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
  have hg_bij : Function.Bijective g :=
    ⟨fun a b h ↦ hf_aff.injective (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
      exact ⟨j, Subtype.ext hj⟩⟩
  have hs_aff : AffineIndependent ℝ ((↑) : s → LatticeReal L) :=
    (affineIndependent_equiv (Equiv.ofBijective g hg_bij)).mp hf_aff
  have hs_union : (s : Set (LatticeReal L)) ⊆ G.unionMinHalfspaceCuts L σ v := by
    intro x hx
    obtain ⟨F', hF', rfl⟩ := hs_sub hx
    exact (G.mem_unionMinHalfspaceCuts_iff L).mpr ⟨F', hF', huF' F' hF'⟩
  have hs_off_of_ne : ∀ x ∈ s, x ≠ v_F → x ∈ (Set.range (G.cycleNormMap L) ∩ σ) \ F := by
    intro x hx hne
    obtain ⟨F', hF', rfl⟩ := hs_sub hx
    have hF'_ne : F' ≠ F := fun hEq ↦ hne (hu_eq F' hF' hEq)
    have hF'_mem := ((G.mem_minFacetHalfspaceCuts_iff L).mp hF').1
    exact ⟨G.facetHalfspaceCuts_subset_powerset hF'_mem (huF' F' hF'), hu_ne F' hF' hF'_ne⟩
  have hv_not_conv_off : v ∉ convexHull ℝ ((Set.range (G.cycleNormMap L) ∩ σ) \ F) := by
    obtain ⟨φ₀, _, hFeq⟩ := (G.mem_facetHalfspaceCuts_iff L).mp
      ((G.mem_minFacetHalfspaceCuts_iff L).mp hF).1
    have hsub_lt : (Set.range (G.cycleNormMap L) ∩ σ) \ F ⊆ {z : LatticeReal L | φ₀ z < φ₀ v} := by
      intro z hz
      change φ₀ z < φ₀ v
      by_contra hge
      exact hz.2 (hFeq ▸ ⟨hz.1, not_lt.mp hge⟩)
    have hconv_lt : Convex ℝ {z : LatticeReal L | φ₀ z < φ₀ v} := by
      intro x hx y hy a b ha hb hab
      change φ₀ (a • x + b • y) < φ₀ v
      have hx' : φ₀ x < φ₀ v := hx
      have hy' : φ₀ y < φ₀ v := hy
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simp only [zero_mul, zero_add, one_mul]; exact hy'
      · calc
          a * φ₀ x + b * φ₀ y < a * φ₀ v + b * φ₀ v :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha_pos)
              (mul_le_mul_of_nonneg_left hy'.le hb)
          _ = (a + b) * φ₀ v := by ring
          _ = φ₀ v := by rw [hab, one_mul]
    exact fun hv_in ↦ lt_irrefl (φ₀ v) (convexHull_min hsub_lt hconv_lt hv_in)
  have hvF_mem_s : v_F ∈ s := by
    by_contra hvF_not
    have hs_off : (s : Set (LatticeReal L)) ⊆ (Set.range (G.cycleNormMap L) ∩ σ) \ F :=
      fun x hx ↦ hs_off_of_ne x hx fun hEq ↦ hvF_not (hEq ▸ hx)
    have hv_in : v ∈ convexHull ℝ ((Set.range (G.cycleNormMap L) ∩ σ) \ F) := by
      rw [← hα_comb]
      exact (convex_convexHull ℝ _).sum_mem (fun x hx ↦ (hα_pos x hx).le) hα_sum
        fun x hx ↦ subset_convexHull ℝ _ (hs_off hx)
    exact hv_not_conv_off hv_in
  let t : ℝ := α v_F
  have ht_pos : 0 < t := hα_pos v_F hvF_mem_s
  have herase_ne : (s.erase v_F).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hs_eq : s = {v_F} := by
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hvF_mem_s⟩
      by_contra hne
      have : x ∈ s.erase v_F := Finset.mem_erase.mpr ⟨hne, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    have ht1 : t = 1 := by
      have h1 := hα_sum
      rw [hs_eq, Finset.sum_singleton] at h1
      exact h1
    have hveq : v = v_F := by
      have h2 := hα_comb
      rw [hs_eq, Finset.sum_singleton] at h2
      change t • v_F = v at h2
      rw [ht1, one_smul] at h2
      exact h2.symm
    exact hv_notF (hveq ▸ hvF)
  have hsum_erase : ∑ x ∈ s.erase v_F, α x = 1 - t := by
    have hsplit := Finset.add_sum_erase s α hvF_mem_s
    linarith
  have h1t_pos : 0 < 1 - t := by
    rw [← hsum_erase]
    exact Finset.sum_pos (fun x hx ↦ hα_pos x (Finset.mem_of_mem_erase hx)) herase_ne
  let w : LatticeReal L := (1 - t)⁻¹ • ∑ x ∈ s.erase v_F, α x • x
  have hw_conv : w ∈ convexHull ℝ ((Set.range (G.cycleNormMap L) ∩ σ) \ F) := by
    dsimp only [w]
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    refine (convex_convexHull ℝ _).sum_mem
      (fun x hx ↦ mul_nonneg (inv_nonneg.mpr h1t_pos.le)
        (hα_pos x (Finset.mem_of_mem_erase hx)).le) ?_
      fun x hx ↦ subset_convexHull ℝ _
        (hs_off_of_ne x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    rw [← Finset.mul_sum, hsum_erase, inv_mul_cancel₀ h1t_pos.ne']
  have hv_split : v = t • v_F + (1 - t) • w := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul]
    exact ((Finset.add_sum_erase s (fun x ↦ α x • x) hvF_mem_s).trans hα_comb).symm
  have hs_σ : (s : Set (LatticeReal L)) ⊆ σ := by
    intro x hx
    obtain ⟨F', hF', rfl⟩ := hs_sub hx
    have hF'_mem := ((G.mem_minFacetHalfspaceCuts_iff L).mp hF').1
    exact (G.facetHalfspaceCuts_subset_powerset hF'_mem (huF' F' hF')).2
  have hlin : LinearIndependent ℝ ((↑) : s → LatticeReal L) :=
    G.linearIndependent_of_affineIndependent_of_mem_facet L hG hσ hs_σ hs_aff
  have hM := (G.isMScale_def L σ v v_F (G.constructedM L σ v v_F)).mp
    (G.constructedM_spec L σ v v_F)
  have hbound := hM.2 s α hs_union hlin hvF_mem_s (fun x hx ↦ (hα_pos x hx).le) hα_sum hα_comb
  exact ⟨v_F, w, t, hvF, ⟨ht_pos, sub_pos.mp h1t_pos⟩, hw_conv, hv_split, hbound⟩

private lemma inv_aVal_le_convex_bound [Module.Free ℤ L] [Module.Finite ℤ L]
    (hG : G.IsStronglyConnected) [Nonempty V] {Φ : V → LatticeReal L} {x₀ : V}
    (inv : G.StratifiedInvariants L Φ x₀) {σ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (v : Δ.extremePoints ℝ) {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1)
    {v_F w : LatticeReal L} {t : ℝ} (hvF : v_F ∈ F) (ht : t ∈ Set.Ioo 0 1)
    (hw : w ∈ convexHull ℝ ((Set.range (G.cycleNormMap L) ∩ σ) \ F))
    (hv_split : v.1 = t • v_F + (1 - t) • w) :
    1 ≤ (inv.aVal σ hσ Δ hΔ v F v / (1 - inv.aVal σ hσ Δ hΔ v F v)) *
      ((1 - inv.hVal σ hσ hΔ v F) / inv.hVal σ hσ hΔ v F) * t := by
  classical
  let P := G.growthPolytope L
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  have hΔsub : Δ ⊆ σ := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  have hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  let a := inv.aVal σ hσ Δ hΔ v F
  let h := inv.hVal σ hσ hΔ v F
  have ha := inv.condA σ hσ Δ hΔ v F hF
  have ha_pos : ∀ v' : Δ.extremePoints ℝ, 0 < a v' := fun v' ↦
    ((G.satisfiesCondA_def L v F a).mp ha).1 v' |>.1
  have hav_lt1 : a v < 1 := ((G.satisfiesCondA_def L v F a).mp ha).2.1.2
  have hh_pos : 0 < h := inv.hVal_pos hG σ hσ hΔ v hF
  have hh_lt1 : h < 1 := inv.hVal_lt_one hG σ hσ hΔ v hF
  let ψ : LatticeReal L →ₗ[ℝ] ℝ :=
    ∑ v' : Δ.extremePoints ℝ, (a v')⁻¹ • simplexCoord P hP h0 hσ hΔsub hΔ_simp v'
  have hψ_iff (z : LatticeReal L) :
      z ∈ basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) ↔ ψ z ≤ 1 := by
    rw [mem_basisHalfspace_scaled_iff P hP h0 hσ hΔsub hΔ_simp ha_pos]
    simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hψ_v : ψ v.1 = (a v)⁻¹ := by
    simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single v]
    · simp [simplexCoord_self]
    · intro v' _ hne
      rw [simplexCoord_eq_zero_of_ne P hP h0 hσ hΔsub hΔ_simp hne, mul_zero]
    · intro hv_not; exact False.elim (hv_not (Finset.mem_univ v))
  have hψ_vF : ψ v_F ≤ h⁻¹ := by
    have hvF_P : v_F ∈ G.growthPolytope L := by
      obtain ⟨q, rfl⟩ :=
        (G.facetHalfspaceCuts_subset_powerset ((G.mem_minFacetHalfspaceCuts_iff L).mp hF).1 hvF).1
      exact G.cycleNormMap_mem_growthPolytope (L := L) q
    have hmem : h • v_F ∈ basisHalfspace
        (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) :=
      inv.hVal_smul_growthPolytope_subset hG σ hσ hΔ v hF ⟨v_F, hvF_P, rfl⟩
    have hle1 : ψ (h • v_F) ≤ 1 := (hψ_iff _).mp hmem
    rw [map_smul, smul_eq_mul] at hle1
    calc
      ψ v_F = h⁻¹ * (h * ψ v_F) := by field_simp
      _ ≤ h⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hh_pos.le)
      _ = h⁻¹ := mul_one _
  have hψ_w : ψ w ≤ 1 := by
    have hsub_H : (Set.range (G.cycleNormMap L) ∩ σ) \ F ⊆
        basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) :=
      fun z hz ↦ ((G.satisfiesCondA_def L v F a).mp ha).2.2 ⟨hz.1.1, hz.2⟩
    have hw_H := convexHull_min hsub_H (convex_basisHalfspace _) hw
    exact (hψ_iff w).mp hw_H
  have hψ_split : (a v)⁻¹ ≤ t * h⁻¹ + (1 - t) := by
    have h1 : ψ v.1 = t * ψ v_F + (1 - t) * ψ w := by
      rw [hv_split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hψ_v] at h1
    nlinarith [ht.1, sub_pos.mpr ht.2]
  have hav_pos : 0 < a v := ha_pos v
  have h1av_pos : 0 < 1 - a v := sub_pos.mpr hav_lt1
  have h1h_pos : 0 < 1 - h := sub_pos.mpr hh_lt1
  have hclear : h ≤ t * a v + (1 - t) * a v * h := by
    have hmul := mul_le_mul_of_nonneg_left hψ_split (mul_pos hav_pos hh_pos).le
    have hL : a v * h * (a v)⁻¹ = h := by field_simp
    have hR : a v * h * (t * h⁻¹ + (1 - t)) = t * a v + (1 - t) * a v * h := by field_simp
    linarith
  have hcross : h * (1 - a v) ≤ t * a v * (1 - h) := by nlinarith
  have hrhs : (a v / (1 - a v)) * ((1 - h) / h) * t =
      (t * a v * (1 - h)) / ((1 - a v) * h) := by field_simp
  rw [hrhs, le_div_iff₀ (mul_pos h1av_pos hh_pos), one_mul]
  linarith

/-- **Lemma 4.10 (`\label{lem:rsineq}`, `bound_v12.tex` lines 1382–1445), first part** — When
$\mathrm{cpx}_\sigma(v)$, $r^F_{\sigma, v}$, and $s^F_{\sigma, v}$ are the invariants constructed
in Lemma 4.5 (`constructedCpx`, `constructedR`, `constructedS`), one has
$\mathrm{cpx}_\sigma(v) \le \alpha'^{F}_{\Delta, v} - \alpha^{F}_{\Delta, v}$. -/
theorem constructedCpx_le_alphaPrimeF_sub_alphaF (hG : G.IsStronglyConnected) [Nonempty V]
    {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1)
    (hr : inv.rVal σ v.1 F = G.constructedR L F)
    (hs : inv.sVal σ v.1 F = G.constructedS L σ v.1 F) :
    (G.constructedCpx L σ v.1 : ℝ) ≤ inv.alphaPrimeF σ hσ hΔ v F - inv.alphaF σ hσ hΔ v F := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have hΔsub : Δ ⊆ σ := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  have hvσ : v.1 ∈ σ := hΔsub (extremePoints_subset v.2)
  let a := inv.aVal σ hσ Δ hΔ v F
  let h := inv.hVal σ hσ hΔ v F
  have ha := inv.condA σ hσ Δ hΔ v F hF
  have hav_pos : 0 < a v := ((G.satisfiesCondA_def L v F a).mp ha).2.1.1
  have hav_lt1 : a v < 1 := ((G.satisfiesCondA_def L v F a).mp ha).2.1.2
  have hh_pos : 0 < h := inv.hVal_pos hG σ hσ hΔ v hF
  have hh_le_a : h ≤ a v := inv.hVal_le_aVal hG σ hσ hΔ v hF
  have hh_lt1 : h < 1 := inv.hVal_lt_one hG σ hσ hΔ v hF
  have hdiff : inv.alphaPrimeF σ hσ hΔ v F - inv.alphaF σ hσ hΔ v F =
      (a v / (1 - a v)) * ((1 - h) / h) * (G.constructedS L σ v.1 F : ℝ) := by
    rw [inv.alphaPrimeF_def, inv.alphaF_def, G.alphaStepF_def, G.alphaStepF_def, hr, hs,
      G.constructedR_apply, Nat.cast_zero]
    ring
  rw [hdiff]
  by_cases hvF : v.1 ∈ F
  · have hcpx_le_s : (G.constructedCpx L σ v.1 : ℝ) ≤ (G.constructedS L σ v.1 F : ℝ) :=
      Nat.cast_le.mpr ((G.constructedCpx_le_constructedM_self L hG hσ hvσ hF hvF).trans
        (G.constructedM_le_constructedS_of_mem L hF hvF))
    have hcoeff_ge1 : 1 ≤ (a v / (1 - a v)) * ((1 - h) / h) := by
      rw [div_mul_div_comm, one_le_div (mul_pos (sub_pos.mpr hav_lt1) hh_pos)]
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (G.constructedS L σ v.1 F)]
  · obtain ⟨v_F, w, t, hvF', ht, hw, hv_split, hcpx_t⟩ :=
      G.exists_strict_convex_split_of_notMem_minCut L hG hσ hvσ hF hvF
    have hm_le_s : (G.constructedM L σ v.1 v_F : ℝ) ≤ (G.constructedS L σ v.1 F : ℝ) :=
      Nat.cast_le.mpr (G.constructedM_le_constructedS_of_mem L hF hvF')
    have hratio := G.inv_aVal_le_convex_bound L hG inv hσ hΔ v hF hvF' ht hw hv_split
    have hcoeff_nn : 0 ≤ (a v / (1 - a v)) * ((1 - h) / h) :=
      mul_nonneg (div_nonneg hav_pos.le (sub_pos.mpr hav_lt1).le)
        (div_nonneg (sub_pos.mpr hh_lt1).le hh_pos.le)
    calc
      (G.constructedCpx L σ v.1 : ℝ) =
          (G.constructedCpx L σ v.1 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (G.constructedCpx L σ v.1 : ℝ) *
          ((a v / (1 - a v)) * ((1 - h) / h) * t) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      _ = (a v / (1 - a v)) * ((1 - h) / h) *
          ((G.constructedCpx L σ v.1 : ℝ) * t) := by ring
      _ ≤ (a v / (1 - a v)) * ((1 - h) / h) * (G.constructedS L σ v.1 F : ℝ) :=
        mul_le_mul_of_nonneg_left (hcpx_t.trans hm_le_s) hcoeff_nn

/-- **Lemma 4.10 (`\label{lem:rsineq}`, `bound_v12.tex` line 1387), second part** — Under the
same hypotheses, $\beta_{\Delta, v} = \alpha'_{\Delta, v} - \mathrm{cpx}_\sigma(v)$. -/
theorem StratifiedInvariants.betaVertex_eq_alphaPrimeVal_sub_cpx (hG : G.IsStronglyConnected)
    [Nonempty V] {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    (hcpx : inv.cpx σ v.1 = G.constructedCpx L σ v.1)
    (hr : ∀ F ∈ G.minFacetHalfspaceCuts L σ v.1, inv.rVal σ v.1 F = G.constructedR L F)
    (hs : ∀ F ∈ G.minFacetHalfspaceCuts L σ v.1, inv.sVal σ v.1 F = G.constructedS L σ v.1 F) :
    inv.betaVertex σ hσ hΔ v = inv.alphaPrimeVal σ hσ hΔ v - (inv.cpx σ v.1 : ℝ) := by
  rw [inv.betaVertex_def, max_eq_right_iff, inv.alphaVal_le_iff]
  intro F hF
  have hgap := G.constructedCpx_le_alphaPrimeF_sub_alphaF L hG inv hσ hΔ v hF (hr F hF) (hs F hF)
  have hsup := inv.alphaPrimeF_le_alphaPrimeVal σ hσ hΔ v hF
  rw [hcpx]
  linarith

end ThresholdGap

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
