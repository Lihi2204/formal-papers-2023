module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Uniqueness and homogeneity
   of non-separable Urysohn universal ultrametric spaces", arXiv:2302.00306,
   https://arxiv.org/abs/2302.00306. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00306.Petaloid

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Compactness.Compact

/-!
# Countable back-and-forth extension for Urysohn universal ultrametric spaces

This module provides dense-subset extension for bundled isometric equivalences (`IsometryEquiv`)
and proves compact ultrahomogeneity and countable uniqueness for $S$-Urysohn universal ultrametric
spaces, supporting the petal-gluing and homogeneity proofs in Section 3 of Yoshito Ishiki,
*Uniqueness and homogeneity of non-separable Urysohn universal ultrametric spaces*
(`arXiv:2302.00306`).

## Main declarations

* `IsometryEquiv.extendOfDense`: extends an `IsometryEquiv` between dense subsets of complete
  metric spaces to an `IsometryEquiv` between the ambient spaces.
* `IsUrysohnUniversalUltrametric.exists_point_extension_compact`: single-point isometric extension
  over a compact subset in an $S$-Urysohn universal ultrametric space.
* `IsUrysohnUniversalUltrametric.isCompactlyUltrahomogeneous`: every $S$-Urysohn universal
  ultrametric space is compactly ultrahomogeneous.
* `IsUrysohnUniversalUltrametric.exists_isometryEquiv`: uniqueness up to isometry for countable
  range sets.

## Source correspondence

* Section 1 (`Unique.tex`, lines 387–392): `IsUrysohnUniversalUltrametric.exists_isometryEquiv`.
* Section 3 (`Unique.tex`, line 1569): `IsUrysohnUniversalUltrametric.isCompactlyUltrahomogeneous`.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

/-- Extend a bundled isometric bijection `D ≃ᵢ E` between dense subsets of complete metric spaces
to an isometric bijection `Z ≃ᵢ W`. -/
theorem IsometryEquiv.extendOfDense {Z W : Type*} [MetricSpace Z] [MetricSpace W]
    [CompleteSpace Z] [CompleteSpace W] {D : Set Z} {E : Set W}
    (hD : Dense D) (hE : Dense E) (e : D ≃ᵢ E) :
    ∃ F : Z ≃ᵢ W, ∀ d : D, F d = e d := by
  have hg : Isometry (fun d : D ↦ (e d : W)) :=
    Isometry.of_dist_eq fun d₁ d₂ ↦ e.dist_eq d₁ d₂
  have hh : Isometry (fun y : E ↦ (e.symm y : Z)) :=
    Isometry.of_dist_eq fun y₁ y₂ ↦ e.symm.dist_eq y₁ y₂
  obtain ⟨f, hf_iso, hf_ext⟩ := Isometry.extendOfDense hD hg
  obtain ⟨g, hg_iso, hg_ext⟩ := Isometry.extendOfDense hE hh
  have hgf : ∀ z : Z, g (f z) = z := by
    have hcl : closure D ⊆ { z : Z | g (f z) = z } :=
      (isClosed_eq (hg_iso.continuous.comp hf_iso.continuous) continuous_id).closure_subset_iff.mpr
        fun d hd ↦ by
          change g (f (⟨d, hd⟩ : D)) = d
          rw [hf_ext ⟨d, hd⟩, hg_ext (e ⟨d, hd⟩), e.symm_apply_apply]
    intro z
    exact hcl (hD.closure_eq.symm ▸ Set.mem_univ z)
  have hfg : ∀ w : W, f (g w) = w := by
    have hcl : closure E ⊆ { w : W | f (g w) = w } :=
      (isClosed_eq (hf_iso.continuous.comp hg_iso.continuous) continuous_id).closure_subset_iff.mpr
        fun y hy ↦ by
          change f (g (⟨y, hy⟩ : E)) = y
          rw [hg_ext ⟨y, hy⟩, hf_ext (e.symm ⟨y, hy⟩), e.apply_symm_apply]
    intro w
    exact hcl (hE.closure_eq.symm ▸ Set.mem_univ w)
  refine ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg, isometry_toFun := hf_iso },
    hf_ext⟩

/-- One-point metric extension `α ⊕ Unit` attaching a point `inr ()` at specified distances `r x`
from `inl x` inside an $S$-valued ultrametric space `α`. -/
private def onePointUltraDist {α : Type*} [MetricSpace α] (r : α → ℝ) :
    α ⊕ Unit → α ⊕ Unit → ℝ
  | Sum.inl x, Sum.inl y => dist x y
  | Sum.inl x, Sum.inr () => r x
  | Sum.inr (), Sum.inl y => r y
  | Sum.inr (), Sum.inr () => 0

private lemma onePointUltraDist_triangle {α : Type*} [MetricSpace α] [IsUltrametricDist α]
    {r : α → ℝ}
    (hr_tri₁ : ∀ x y : α, r x ≤ max (dist x y) (r y))
    (hr_tri₂ : ∀ x y : α, dist x y ≤ max (r x) (r y))
    (u v w : α ⊕ Unit) :
    onePointUltraDist r u w ≤ max (onePointUltraDist r u v) (onePointUltraDist r v w) := by
  rcases u with x | ⟨⟩ <;> rcases v with y | ⟨⟩ <;> rcases w with z | ⟨⟩
  · exact dist_triangle_max x y z
  · exact hr_tri₁ x y
  · exact hr_tri₂ x z
  · simp [onePointUltraDist]
  · rw [onePointUltraDist, onePointUltraDist, dist_comm y z, max_comm]
    exact hr_tri₁ z y
  · have hy0 : 0 ≤ r y := by
      have h := hr_tri₂ y y
      rw [dist_self, max_self] at h
      exact h
    dsimp [onePointUltraDist]
    exact le_max_of_le_left hy0
  · dsimp [onePointUltraDist]
    exact le_max_right (0 : ℝ) (r z)
  · simp [onePointUltraDist]

@[instance_reducible]
private def onePointUltraMetricSpace {α : Type*} [MetricSpace α] [IsUltrametricDist α]
    {r : α → ℝ} (hr_pos : ∀ x : α, 0 < r x)
    (hr_tri₁ : ∀ x y : α, r x ≤ max (dist x y) (r y))
    (hr_tri₂ : ∀ x y : α, dist x y ≤ max (r x) (r y)) :
    MetricSpace (α ⊕ Unit) where
  dist := onePointUltraDist r
  dist_self u := by cases u <;> simp [onePointUltraDist]
  dist_comm u v := by
    rcases u with x | ⟨⟩ <;> rcases v with y | ⟨⟩ <;> simp [onePointUltraDist, dist_comm]
  dist_triangle u v w :=
    (onePointUltraDist_triangle hr_tri₁ hr_tri₂ u v w).trans
      (max_le_add_of_nonneg (by rcases u with x | ⟨⟩ <;> rcases v with y | ⟨⟩ <;>
        simp [onePointUltraDist, dist_nonneg, (hr_pos _).le])
        (by rcases v with y | ⟨⟩ <;> rcases w with z | ⟨⟩ <;>
          simp [onePointUltraDist, dist_nonneg, (hr_pos _).le]))
  eq_of_dist_eq_zero {u v} h := by
    rcases u with x | ⟨⟩ <;> rcases v with y | ⟨⟩
    · simp only [onePointUltraDist, dist_eq_zero] at h
      rw [h]
    · simp only [onePointUltraDist] at h
      linarith [hr_pos x]
    · simp only [onePointUltraDist] at h
      linarith [hr_pos y]
    · rfl

/-- Single-point isometric extension over a compact subset between $S$-Urysohn universal
ultrametric spaces. -/
theorem IsUrysohnUniversalUltrametric.exists_point_extension_compact
    {S : Set ℝ} (hS : IsRangeSet S) {U V : Type*} [MetricSpace U] [MetricSpace V]
    (hU : IsUrysohnUniversalUltrametric S U) (hV : IsUrysohnUniversalUltrametric S V)
    {M : Set U} {N : Set V} (hM : IsCompact M) (w : M ≃ᵢ N) (ω : U) :
    ∃ θ : V, ∀ x : M, dist (w x : V) θ = dist (x : U) ω := by
  classical
  obtain ⟨hU_ultra, hU_rval, _, _, _⟩ := isUrysohnUniversalUltrametric_iff.mp hU
  obtain ⟨hV_ultra, hV_rval, _, hV_comp, hV_inj⟩ := isUrysohnUniversalUltrametric_iff.mp hV
  have : IsUltrametricDist U := hU_ultra
  have : IsUltrametricDist V := hV_ultra
  have : CompleteSpace V := hV_comp
  by_cases hωM : ω ∈ M
  · exact ⟨(w ⟨ω, hωM⟩ : V), fun x ↦ w.dist_eq x ⟨ω, hωM⟩⟩
  by_cases hM_ne : M.Nonempty
  · obtain ⟨p, hpM, hp_min⟩ :=
      hM.exists_isMinOn hM_ne (continuous_id.dist continuous_const).continuousOn
    have hc_pos : 0 < dist p ω := by
      rw [dist_pos]
      intro hpω
      exact hωM (hpω ▸ hpM)
    have hnet : ∀ m : ℕ, ∃ F : Finset M,
        ⟨p, hpM⟩ ∈ F ∧ ∀ x : M, ∃ y ∈ F, dist x y < (1 / 2 : ℝ) ^ m := by
      intro m
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      obtain ⟨F₀, hF₀_fin, hcov₀⟩ :=
        Metric.totallyBounded_iff.mp hM.totallyBounded ((1 / 2 : ℝ) ^ m) hpos
      let G := hF₀_fin.toFinset.filter fun y ↦ (M ∩ Metric.ball y ((1 / 2 : ℝ) ^ m)).Nonempty
      let pick : U → M := fun y ↦
        if h : (M ∩ Metric.ball y ((1 / 2 : ℝ) ^ m)).Nonempty then ⟨h.some, h.some_mem.1⟩
        else ⟨p, hpM⟩
      refine ⟨insert ⟨p, hpM⟩ (G.image pick), Finset.mem_insert_self _ _, fun x ↦ ?_⟩
      have hx_cov := hcov₀ x.2
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      rcases hx_cov with ⟨y, hyF₀, hxy⟩
      have hne : (M ∩ Metric.ball y ((1 / 2 : ℝ) ^ m)).Nonempty := ⟨x.1, x.2, hxy⟩
      have hyG : y ∈ G := Finset.mem_filter.mpr ⟨hF₀_fin.mem_toFinset.mpr hyF₀, hne⟩
      refine ⟨pick y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem pick hyG), ?_⟩
      simp only [pick, hne, dite_eq_left]
      have hp_ball : hne.some ∈ Metric.ball y ((1 / 2 : ℝ) ^ m) := hne.some_mem.2
      rw [Metric.mem_ball] at hxy hp_ball
      change dist x.1 hne.some < (1 / 2 : ℝ) ^ m
      exact (dist_triangle_max x.1 y hne.some).trans_lt (max_lt hxy (dist_comm y _ ▸ hp_ball))
    choose F hFp hFcov using hnet
    let L : ℕ → Finset M := Nat.rec (F 0) (fun k prev ↦ prev ∪ F (k + 1))
    have hL_sub : ∀ m, F m ⊆ L m := by
      intro m
      cases m with
      | zero => exact Finset.Subset.rfl
      | succ k => exact Finset.subset_union_right
    have hpL : ∀ m, ⟨p, hpM⟩ ∈ L m := fun m ↦ hL_sub m (hFp m)
    have hstep0 : ∃ θ₀ : V, ∀ x ∈ L 0, dist (w x : V) θ₀ = dist (x : U) ω := by
      let A₀ : Set V := { v : V | ∃ x ∈ L 0, (w x : V) = v }
      have hA₀_fin : A₀.Finite :=
        ((L 0).finite_toSet.image fun x : M ↦ (w x : V)).subset
          fun _ ⟨x, hx, hxv⟩ ↦ ⟨x, hx, hxv⟩
      let _ : Fintype A₀ := hA₀_fin.fintype
      let r₀ : A₀ → ℝ := fun a ↦ dist (w.symm ⟨a.1, by
        rcases a.2 with ⟨x, _, hxa⟩
        exact hxa ▸ (w x).2⟩ : U) ω
      have hr₀_pos : ∀ a : A₀, 0 < r₀ a := by
        intro a
        rcases a.2 with ⟨x, _, hxa⟩
        have hmem : (w.symm ⟨a.1, hxa ▸ (w x).2⟩ : U) ∈ M := (w.symm _).2
        exact lt_of_lt_of_le hc_pos (hp_min hmem)
      have hr₀_tri₁ : ∀ a b : A₀, r₀ a ≤ max (dist a b) (r₀ b) := by
        intro a b
        rcases a.2 with ⟨x, _, hxa⟩
        rcases b.2 with ⟨y, _, hyb⟩
        have ha_eq : (w.symm ⟨a.1, hxa ▸ (w x).2⟩ : U) = x.1 := by
          have : (⟨a.1, hxa ▸ (w x).2⟩ : N) = w x := Subtype.ext hxa.symm
          rw [this, w.symm_apply_apply]
        have hb_eq : (w.symm ⟨b.1, hyb ▸ (w y).2⟩ : U) = y.1 := by
          have : (⟨b.1, hyb ▸ (w y).2⟩ : N) = w y := Subtype.ext hyb.symm
          rw [this, w.symm_apply_apply]
        dsimp [r₀]
        rw [ha_eq, hb_eq]
        have hd : dist x.1 y.1 = dist a b := by
          have hw : dist (w x : V) (w y : V) = dist x.1 y.1 := w.dist_eq x y
          rw [hxa, hyb] at hw
          exact hw.symm
        rw [← hd]
        exact dist_triangle_max x.1 y.1 ω
      have hr₀_tri₂ : ∀ a b : A₀, dist a b ≤ max (r₀ a) (r₀ b) := by
        intro a b
        rcases a.2 with ⟨x, _, hxa⟩
        rcases b.2 with ⟨y, _, hyb⟩
        have ha_eq : (w.symm ⟨a.1, hxa ▸ (w x).2⟩ : U) = x.1 := by
          have : (⟨a.1, hxa ▸ (w x).2⟩ : N) = w x := Subtype.ext hxa.symm
          rw [this, w.symm_apply_apply]
        have hb_eq : (w.symm ⟨b.1, hyb ▸ (w y).2⟩ : U) = y.1 := by
          have : (⟨b.1, hyb ▸ (w y).2⟩ : N) = w y := Subtype.ext hyb.symm
          rw [this, w.symm_apply_apply]
        dsimp [r₀]
        rw [ha_eq, hb_eq]
        have hd : dist a b = dist x.1 y.1 := by
          have hw : dist (w x : V) (w y : V) = dist x.1 y.1 := w.dist_eq x y
          rwa [hxa, hyb] at hw
        rw [hd]
        exact (dist_triangle_max x.1 ω y.1).trans (by rw [dist_comm ω y.1])
      let mB₀ : MetricSpace (A₀ ⊕ Unit) := onePointUltraMetricSpace hr₀_pos hr₀_tri₁ hr₀_tri₂
      have huB₀ : @IsUltrametricDist (A₀ ⊕ Unit) mB₀.toDist :=
        ⟨onePointUltraDist_triangle hr₀_tri₁ hr₀_tri₂⟩
      have hrA₀ : IsRValuedDist S A₀ :=
        isRValuedDist_iff.mpr fun a b ↦ (isRValuedDist_iff.mp hV_rval) a.1 b.1
      have hrB₀ : @IsRValuedDist S (A₀ ⊕ Unit) mB₀.toDist := by
        rw [isRValuedDist_iff]
        rintro (a | ⟨⟩) (b | ⟨⟩)
        · exact isRValuedDist_iff.mp hrA₀ a b
        · exact isRValuedDist_iff.mp hU_rval _ _
        · exact isRValuedDist_iff.mp hU_rval _ _
        · simpa [mB₀, onePointUltraDist] using hS.zero_mem
      obtain ⟨θ_map, hθ_iso, hθ_ext⟩ := @IsFiniteRUltrametricInjective.extend S V _ hV_inj
        A₀ (A₀ ⊕ Unit) inferInstance inferInstance inferInstance inferInstance mB₀ huB₀
        hrA₀ hrB₀ Sum.inl Subtype.val
        (Isometry.of_dist_eq fun _ _ ↦ rfl) (Isometry.of_dist_eq fun _ _ ↦ rfl)
      refine ⟨θ_map (Sum.inr ()), fun x hx ↦ ?_⟩
      let a : A₀ := ⟨(w x : V), ⟨x, hx, rfl⟩⟩
      have ha_eq : (w.symm ⟨a.1, (w x).2⟩ : U) = x.1 := by
        have : (⟨a.1, (w x).2⟩ : N) = w x := rfl
        rw [this, w.symm_apply_apply]
      have hdist : dist (θ_map (Sum.inl a)) (θ_map (Sum.inr ())) = r₀ a :=
        hθ_iso.dist_eq (Sum.inl a) (Sum.inr ())
      rw [hθ_ext a] at hdist
      change dist (w x : V) (θ_map (Sum.inr ())) = _ at hdist
      rw [hdist]
      dsimp [r₀]
      rw [ha_eq]
    let step : ∀ (m : ℕ) (θm : V) (_ : ∀ x ∈ L m, dist (w x : V) θm = dist (x : U) ω),
        { θnext : V // (∀ x ∈ L (m + 1), dist (w x : V) θnext = dist (x : U) ω) ∧
          dist θm θnext ≤ (1 / 2 : ℝ) ^ m } := by
      intro m θm hθm
      let term : M → ℝ := fun x ↦
        if dist (w x : V) θm = dist (x : U) ω then 0
        else max (dist (w x : V) θm) (dist (x : U) ω)
      have hL_ne : (L (m + 1)).Nonempty := ⟨⟨p, hpM⟩, hpL (m + 1)⟩
      let δ : ℝ := (L (m + 1)).sup' hL_ne term
      have hδ_le : δ ≤ (1 / 2 : ℝ) ^ m := by
        dsimp [δ]
        rw [Finset.sup'_le_iff]
        intro x _
        dsimp [term]
        split_ifs with heq
        · positivity
        · obtain ⟨x', hx'F, hxx'⟩ := hFcov m x
          have hx'L : x' ∈ L m := hL_sub m hx'F
          have hwm := hθm x' hx'L
          rcases le_or_gt (dist (x' : U) ω) ((1 / 2 : ℝ) ^ m) with hle | hgt
          · have h1 : dist (x : U) ω ≤ (1 / 2 : ℝ) ^ m :=
              (dist_triangle_max x.1 x'.1 ω).trans (max_le hxx'.le hle)
            have h2 : dist (w x : V) θm ≤ (1 / 2 : ℝ) ^ m := by
              have hww : dist (w x : V) (w x' : V) = dist x.1 x'.1 := w.dist_eq x x'
              exact (dist_triangle_max (w x : V) (w x' : V) θm).trans
                (max_le (hww ▸ hxx'.le) (hwm ▸ hle))
            exact max_le h2 h1
          · have hxx'_lt : dist x.1 x'.1 < dist x'.1 ω := lt_trans hxx' hgt
            have hd1 : dist x.1 ω = dist x'.1 ω := by
              have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x.1 x'.1 ω hxx'_lt.ne
              rwa [max_eq_right hxx'_lt.le] at this
            have hww_lt : dist (w x : V) (w x' : V) < dist (w x' : V) θm := by
              have hww : dist (w x : V) (w x' : V) = dist x.1 x'.1 := w.dist_eq x x'
              rw [hwm, hww]
              exact hxx'_lt
            have hd2 : dist (w x : V) θm = dist (w x' : V) θm := by
              have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist
                (w x : V) (w x' : V) θm hww_lt.ne
              rwa [max_eq_right hww_lt.le] at this
            exact (heq (hd2.trans (hwm.trans hd1.symm))).elim
      have hδ_nonneg : 0 ≤ δ := by
        have hle := Finset.le_sup' (f := term) (hpL (m + 1))
        refine le_trans ?_ hle
        dsimp [term]
        split_ifs <;> positivity
      by_cases hδ_zero : δ = 0
      · refine ⟨θm, fun x hx ↦ ?_, by rw [dist_self]; positivity⟩
        have hle : term x ≤ 0 := hδ_zero ▸ Finset.le_sup' (f := term) hx
        dsimp [term] at hle
        split_ifs at hle with heq
        · exact heq
        · exfalso
          have hpos_x : 0 < dist (x : U) ω := lt_of_lt_of_le hc_pos (hp_min x.2)
          linarith [le_max_right (dist (w x : V) θm) (dist (x : U) ω)]
      · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ_zero)
        let B₀ : Set V := (fun x : M ↦ (w x : V)) '' (L (m + 1) : Set M)
        by_cases hθm_mem : θm ∈ B₀
        · have hB₀_fin : B₀.Finite := Set.Finite.image _ (Finset.finite_toSet (L (m + 1)))
          let fB₀ : Fintype B₀ := hB₀_fin.fintype
          let r : B₀ → ℝ := fun a ↦ dist (w.symm ⟨a.1, by
            rcases a.2 with ⟨x, _, hxa⟩
            exact hxa ▸ (w x).2⟩ : U) ω
          have hr_pos : ∀ a : B₀, 0 < r a := by
            intro a
            rcases a.2 with ⟨x, _, hxa⟩
            have hmem : (w.symm ⟨a.1, hxa ▸ (w x).2⟩ : U) ∈ M := (w.symm _).2
            exact lt_of_lt_of_le hc_pos (hp_min hmem)
          have hr_tri₁ : ∀ a b : B₀, r a ≤ max (dist a b) (r b) := by
            intro a b
            rcases a.2 with ⟨x, _, hxa⟩
            rcases b.2 with ⟨y, _, hyb⟩
            have ha_eq : (w.symm ⟨a.1, hxa ▸ (w x).2⟩ : U) = x.1 := by
              have : (⟨a.1, hxa ▸ (w x).2⟩ : N) = w x := Subtype.ext hxa.symm
              rw [this, w.symm_apply_apply]
            have hb_eq : (w.symm ⟨b.1, hyb ▸ (w y).2⟩ : U) = y.1 := by
              have : (⟨b.1, hyb ▸ (w y).2⟩ : N) = w y := Subtype.ext hyb.symm
              rw [this, w.symm_apply_apply]
            dsimp [r]
            rw [ha_eq, hb_eq]
            have hd : dist x.1 y.1 = dist a b := by
              change dist x y = dist a.1 b.1
              rw [← hxa, ← hyb]
              exact (w.dist_eq x y).symm
            rw [← hd]
            exact dist_triangle_max x.1 y.1 ω
          have hr_tri₂ : ∀ a b : B₀, dist a b ≤ max (r a) (r b) := by
            intro a b
            rcases a.2 with ⟨x, _, hxa⟩
            rcases b.2 with ⟨y, _, hyb⟩
            have ha_eq : (w.symm ⟨a.1, hxa ▸ (w x).2⟩ : U) = x.1 := by
              have : (⟨a.1, hxa ▸ (w x).2⟩ : N) = w x := Subtype.ext hxa.symm
              rw [this, w.symm_apply_apply]
            have hb_eq : (w.symm ⟨b.1, hyb ▸ (w y).2⟩ : U) = y.1 := by
              have : (⟨b.1, hyb ▸ (w y).2⟩ : N) = w y := Subtype.ext hyb.symm
              rw [this, w.symm_apply_apply]
            dsimp [r]
            rw [ha_eq, hb_eq]
            have hd : dist a b = dist x.1 y.1 := by
              change dist a.1 b.1 = dist x y
              rw [← hxa, ← hyb]
              exact w.dist_eq x y
            rw [hd]
            exact (dist_triangle_max x.1 ω y.1).trans (by rw [dist_comm ω y.1])
          let mB : MetricSpace (B₀ ⊕ Unit) := onePointUltraMetricSpace hr_pos hr_tri₁ hr_tri₂
          have huB : @IsUltrametricDist (B₀ ⊕ Unit) mB.toDist :=
            ⟨onePointUltraDist_triangle hr_tri₁ hr_tri₂⟩
          have hrB₀ : IsRValuedDist S B₀ := hV_rval.subtype _
          have hrB : @IsRValuedDist S (B₀ ⊕ Unit) mB.toDist := by
            rw [isRValuedDist_iff]
            rintro (a | ⟨⟩) (b | ⟨⟩)
            · exact isRValuedDist_iff.mp hrB₀ a b
            · exact isRValuedDist_iff.mp hU_rval _ _
            · exact isRValuedDist_iff.mp hU_rval _ _
            · simpa [mB, onePointUltraDist] using hS.zero_mem
          have : Finite B₀ := hB₀_fin.to_subtype
          have hex := @IsFiniteRUltrametricInjective.extend S V _ hV_inj
            B₀ (B₀ ⊕ Unit) inferInstance inferInstance inferInstance inferInstance mB huB
            hrB₀ hrB Sum.inl Subtype.val
            (Isometry.of_dist_eq fun _ _ ↦ rfl) (Isometry.of_dist_eq fun _ _ ↦ rfl)
          let θ_map := hex.choose
          have hθ_iso := hex.choose_spec.1
          have hθ_ext := hex.choose_spec.2
          have heval : ∀ x ∈ L (m + 1), dist (w x : V) (θ_map (Sum.inr ())) = dist (x : U) ω := by
            intro x hx
            let a : B₀ := ⟨(w x : V), ⟨x, hx, rfl⟩⟩
            have ha_eq : (w.symm ⟨a.1, (w x).2⟩ : U) = x.1 := by
              have : (⟨a.1, (w x).2⟩ : N) = w x := rfl
              rw [this, w.symm_apply_apply]
            have hdist : dist (hex.choose (Sum.inl a)) (hex.choose (Sum.inr ())) = r a :=
              hθ_iso.dist_eq (Sum.inl a) (Sum.inr ())
            rw [hθ_ext a] at hdist
            change dist (w x : V) (θ_map (Sum.inr ())) = _ at hdist
            rw [hdist]
            dsimp [r]
            rw [ha_eq]
          refine ⟨θ_map (Sum.inr ()), heval, ?_⟩
          rcases hθm_mem with ⟨x₀, hx₀L, hx₀_eq⟩
          dsimp at hx₀_eq
          rw [← hx₀_eq, heval x₀ hx₀L]
          have hne : dist (w x₀ : V) θm ≠ dist x₀.1 ω := by
            rw [hx₀_eq, dist_self]
            exact ne_of_lt (lt_of_lt_of_le hc_pos (hp_min x₀.2))
          have hle := Finset.le_sup' (f := term) hx₀L
          dsimp [term] at hle
          rw [ite_eq_right] at hle
          · exact (le_max_right _ _).trans (hle.trans hδ_le)
          · intro h; exact (hne h).elim
        · let A : Set V := insert θm B₀
          have hA_fin : A.Finite := (Set.Finite.image _ (Finset.finite_toSet (L (m + 1)))).insert θm
          have hA_mem_B₀ : ∀ a : A, a.1 ≠ θm → a.1 ∈ B₀ := by
            intro a ha
            rcases a.2 with hx_eq | hB
            · exact (ha hx_eq).elim
            · exact hB
          let r : A → ℝ := fun a ↦
            if h : a.1 = θm then δ
            else dist (w.symm ⟨a.1, by
              rcases hA_mem_B₀ a h with ⟨x, _, hxa⟩
              exact hxa ▸ (w x).2⟩ : U) ω
          have hr_pos : ∀ a : A, 0 < r a := by
            intro a
            dsimp [r]
            split_ifs with h
            · exact hδ_pos
            · rcases hA_mem_B₀ a h with ⟨x, _, hxa⟩
              have hmem : (w.symm ⟨a.1, hxa ▸ (w x).2⟩ : U) ∈ M := (w.symm _).2
              exact lt_of_lt_of_le hc_pos (hp_min hmem)
          have hr_val_B₀ : ∀ (a : A) (x : M),
              x ∈ L (m + 1) → (w x : V) = a.1 → r a = dist x.1 ω := by
            intro a x hxL hxa
            have ha_ne : a.1 ≠ θm := fun h ↦ hθm_mem ⟨x, hxL, hxa.trans h⟩
            dsimp [r]
            rw [dite_eq_right]
            · have ha_eq : (w.symm ⟨a.1, by
                rcases hA_mem_B₀ a ha_ne with ⟨y, _, hya⟩
                exact hya ▸ (w y).2⟩ : U) = x.1 := by
                have : (⟨a.1, by
                  rcases hA_mem_B₀ a ha_ne with ⟨y, _, hya⟩
                  exact hya ▸ (w y).2⟩ : N) = w x := Subtype.ext hxa.symm
                rw [this, w.symm_apply_apply]
              rw [ha_eq]
            · intro h; exact (ha_ne h).elim
          have hr_tri₁ : ∀ a b : A, r a ≤ max (dist a b) (r b) := by
            intro a b
            by_cases ha : a.1 = θm
            · have hra : r a = δ := by dsimp [r]; simp [ha]
              rw [hra]
              by_cases hb : b.1 = θm
              · have hrb : r b = δ := by dsimp [r]; simp [hb]
                rw [hrb]
                exact le_max_right _ _
              · rcases hA_mem_B₀ b hb with ⟨y, hyL, hyb⟩
                have hrb : r b = dist y.1 ω := hr_val_B₀ b y hyL hyb
                rw [hrb]
                dsimp [δ]
                rw [Finset.sup'_le_iff]
                intro x hxL
                dsimp [term]
                split_ifs with heq
                · positivity
                · by_contra hlt
                  push Not at hlt
                  set M₁ : ℝ := max (dist a b) (dist y.1 ω)
                  have ha_eq : a.1 = θm := ha
                  have hdist_ab : dist a b = dist θm (w y : V) := by
                    change dist a.1 b.1 = _
                    rw [ha_eq, ← hyb]
                  have h_θy : dist θm (w y : V) ≤ M₁ := hdist_ab ▸ le_max_left _ _
                  have h_yω : dist y.1 ω ≤ M₁ := le_max_right _ _
                  have h_wxθ : dist (w x : V) θm ≤ max (dist x.1 ω) M₁ := by
                    have h1 : dist (w x : V) θm ≤
                        max (dist (w x : V) (w y : V)) (dist (w y : V) θm) :=
                      dist_triangle_max (w x : V) (w y : V) θm
                    have h2 : dist (w x : V) (w y : V) = dist x.1 y.1 := w.dist_eq x y
                    have h3 : dist x.1 y.1 ≤ max (dist x.1 ω) (dist y.1 ω) :=
                      dist_triangle_max x.1 ω y.1 |>.trans (by rw [dist_comm ω y.1])
                    rw [dist_comm (w y : V) θm] at h1
                    exact h1.trans (max_le (h2 ▸ h3.trans (max_le (le_max_left _ _)
                      (h_yω.trans (le_max_right _ _)))) (h_θy.trans (le_max_right _ _)))
                  have h_xω_gt : M₁ < dist x.1 ω := by
                    by_contra hx_le
                    push Not at hx_le
                    exact not_lt_of_ge (max_le (h_wxθ.trans (max_le hx_le le_rfl)) hx_le) hlt
                  have h_xy_eq : dist x.1 y.1 = dist x.1 ω := by
                    have hne_xy : dist x.1 ω ≠ dist ω y.1 := by
                      rw [dist_comm ω y.1]
                      exact ne_of_gt (lt_of_le_of_lt h_yω h_xω_gt)
                    have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x.1 ω y.1 hne_xy
                    rw [dist_comm ω y.1,
                      max_eq_left (le_of_lt (lt_of_le_of_lt h_yω h_xω_gt))] at this
                    exact this
                  have h_wxy_gt : dist (w y : V) θm < dist (w x : V) (w y : V) := by
                    have hww : dist (w x : V) (w y : V) = dist x.1 y.1 := w.dist_eq x y
                    rw [hww, h_xy_eq, dist_comm (w y : V) θm]
                    exact lt_of_le_of_lt h_θy h_xω_gt
                  have h_wxθ_eq : dist (w x : V) θm = dist x.1 ω := by
                    have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist
                      (w x : V) (w y : V) θm h_wxy_gt.ne'
                    rw [max_eq_left h_wxy_gt.le] at this
                    have hww : dist (w x : V) (w y : V) = dist x.1 y.1 := w.dist_eq x y
                    rw [this, hww, h_xy_eq]
                  exact heq h_wxθ_eq
            · rcases hA_mem_B₀ a ha with ⟨x, hxL, hxa⟩
              have hra : r a = dist x.1 ω := hr_val_B₀ a x hxL hxa
              rw [hra]
              by_cases hb : b.1 = θm
              · have hrb : r b = δ := by dsimp [r]; simp [hb]
                rw [hrb]
                by_cases heq : dist (w x : V) θm = dist x.1 ω
                · have hdist_ab : dist a b = dist (w x : V) θm := by
                    change dist a.1 b.1 = _
                    rw [← hxa, hb]
                  rw [hdist_ab, heq]
                  exact le_max_left _ _
                · have hle := Finset.le_sup' (f := term) hxL
                  dsimp [term] at hle
                  rw [ite_eq_right] at hle
                  · exact (le_max_right _ _).trans (hle.trans (le_max_right _ _))
                  · intro h; exact (heq h).elim
              · rcases hA_mem_B₀ b hb with ⟨y, hyL, hyb⟩
                have hrb : r b = dist y.1 ω := hr_val_B₀ b y hyL hyb
                rw [hrb]
                have hd : dist a b = dist x.1 y.1 := by
                  change dist a.1 b.1 = dist x y
                  rw [← hxa, ← hyb]
                  exact w.dist_eq x y
                rw [hd]
                exact dist_triangle_max x.1 y.1 ω
          have hr_tri₂ : ∀ a b : A, dist a b ≤ max (r a) (r b) := by
            intro a b
            by_cases ha : a.1 = θm
            · have hra : r a = δ := by dsimp [r]; simp [ha]
              rw [hra]
              by_cases hb : b.1 = θm
              · have hsub : a = b := Subtype.ext (ha.trans hb.symm)
                rw [hsub, dist_self]
                positivity
              · rcases hA_mem_B₀ b hb with ⟨y, hyL, hyb⟩
                have hrb : r b = dist y.1 ω := hr_val_B₀ b y hyL hyb
                rw [hrb]
                have hdist_ab : dist a b = dist (w y : V) θm := by
                  change dist a.1 b.1 = _
                  rw [ha, ← hyb, dist_comm]
                rw [hdist_ab]
                by_cases heq : dist (w y : V) θm = dist y.1 ω
                · rw [heq]
                  exact le_max_right _ _
                · have hle := Finset.le_sup' (f := term) hyL
                  dsimp [term] at hle
                  rw [ite_eq_right] at hle
                  · exact (le_max_left _ _).trans (hle.trans (le_max_left _ _))
                  · intro h; exact (heq h).elim
            · rcases hA_mem_B₀ a ha with ⟨x, hxL, hxa⟩
              have hra : r a = dist x.1 ω := hr_val_B₀ a x hxL hxa
              rw [hra]
              by_cases hb : b.1 = θm
              · have hrb : r b = δ := by dsimp [r]; simp [hb]
                rw [hrb]
                have hdist_ab : dist a b = dist (w x : V) θm := by
                  change dist a.1 b.1 = _
                  rw [← hxa, hb]
                rw [hdist_ab]
                by_cases heq : dist (w x : V) θm = dist x.1 ω
                · rw [heq]
                  exact le_max_left _ _
                · have hle := Finset.le_sup' (f := term) hxL
                  dsimp [term] at hle
                  rw [ite_eq_right] at hle
                  · exact (le_max_left _ _).trans (hle.trans (le_max_right _ _))
                  · intro h; exact (heq h).elim
              · rcases hA_mem_B₀ b hb with ⟨y, hyL, hyb⟩
                have hrb : r b = dist y.1 ω := hr_val_B₀ b y hyL hyb
                rw [hrb]
                have hd : dist a b = dist x.1 y.1 := by
                  change dist a.1 b.1 = dist x y
                  rw [← hxa, ← hyb]
                  exact w.dist_eq x y
                rw [hd]
                exact (dist_triangle_max x.1 ω y.1).trans (by rw [dist_comm ω y.1])
          have hδ_mem_S : δ ∈ S := by
            dsimp [δ]
            obtain ⟨x_max, hx_maxL, hx_max_eq⟩ :=
              Finset.exists_mem_eq_sup' ⟨⟨p, hpM⟩, hpL (m + 1)⟩ term
            rw [hx_max_eq]
            dsimp [term]
            split_ifs
            · exact hS.zero_mem
            · rcases max_cases (dist (w x_max : V) θm) (dist x_max.1 ω) with ⟨h, _⟩ | ⟨h, _⟩
              · rw [h]; exact isRValuedDist_iff.mp hV_rval _ _
              · rw [h]; exact isRValuedDist_iff.mp hU_rval _ _
          let mB : MetricSpace (A ⊕ Unit) := onePointUltraMetricSpace hr_pos hr_tri₁ hr_tri₂
          have huB : @IsUltrametricDist (A ⊕ Unit) mB.toDist :=
            ⟨onePointUltraDist_triangle hr_tri₁ hr_tri₂⟩
          have hrA : IsRValuedDist S A := hV_rval.subtype _
          have hrB : @IsRValuedDist S (A ⊕ Unit) mB.toDist := by
            rw [isRValuedDist_iff]
            have hr_mem : ∀ a : A, r a ∈ S := by
              intro a
              dsimp [r]
              split_ifs with h
              · exact hδ_mem_S
              · exact isRValuedDist_iff.mp hU_rval _ _
            rintro (a | ⟨⟩) (b | ⟨⟩)
            · exact isRValuedDist_iff.mp hrA a b
            · exact hr_mem a
            · exact hr_mem b
            · simpa [mB, onePointUltraDist] using hS.zero_mem
          have : Finite A := hA_fin.to_subtype
          have hex := @IsFiniteRUltrametricInjective.extend S V _ hV_inj
            A (A ⊕ Unit) inferInstance inferInstance inferInstance inferInstance mB huB
            hrA hrB Sum.inl Subtype.val
            (Isometry.of_dist_eq fun _ _ ↦ rfl) (Isometry.of_dist_eq fun _ _ ↦ rfl)
          let θ_map := hex.choose
          have hθ_iso := hex.choose_spec.1
          have hθ_ext := hex.choose_spec.2
          refine ⟨θ_map (Sum.inr ()), fun x hx ↦ ?_, ?_⟩
          · let a : A := ⟨(w x : V), Or.inr ⟨x, hx, rfl⟩⟩
            have hdist : dist (hex.choose (Sum.inl a)) (hex.choose (Sum.inr ())) = r a :=
              hθ_iso.dist_eq (Sum.inl a) (Sum.inr ())
            rw [hθ_ext a] at hdist
            change dist (w x : V) (θ_map (Sum.inr ())) = _ at hdist
            rw [hdist, hr_val_B₀ a x hx rfl]
          · let a₀ : A := ⟨θm, Or.inl rfl⟩
            have hdist : dist (hex.choose (Sum.inl a₀)) (hex.choose (Sum.inr ())) = r a₀ :=
              hθ_iso.dist_eq (Sum.inl a₀) (Sum.inr ())
            rw [hθ_ext a₀] at hdist
            change dist θm (θ_map (Sum.inr ())) = _ at hdist
            rw [hdist]
            have hra₀ : r a₀ = δ := by
              dsimp [r, a₀]
              rw [dite_eq_left rfl]
            rw [hra₀]
            exact hδ_le
    let seq : ∀ m : ℕ, { θm : V // ∀ x ∈ L m, dist (w x : V) θm = dist (x : U) ω } :=
      Nat.rec ⟨hstep0.choose, hstep0.choose_spec⟩
        (fun m prev ↦ ⟨(step m prev.1 prev.2).1, (step m prev.1 prev.2).2.1⟩)
    have hcauchy : CauchySeq (fun m ↦ (seq m).1) :=
      cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun m ↦ by
        simpa using (step m (seq m).1 (seq m).2).2.2
    obtain ⟨θ_lim, hθ_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨θ_lim, fun x ↦ ?_⟩
    have ht1 : Tendsto (fun m ↦ dist (w x : V) (seq m).1) atTop (nhds (dist (w x : V) θ_lim)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hθ_lim
    have ht2 : Tendsto (fun m ↦ dist (w x : V) (seq m).1) atTop (nhds (dist (x : U) ω)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have ht_geom : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ht_geom ε hε)
      refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
      obtain ⟨ym, hymF, hxy⟩ := hFcov m x
      change dist x.1 ym.1 < (1 / 2 : ℝ) ^ m at hxy
      have hymL : ym ∈ L m := hL_sub m hymF
      have hwm := (seq m).2 ym hymL
      rw [Real.dist_eq]
      have hww : dist (w x : V) (w ym : V) = dist x.1 ym.1 := w.dist_eq x ym
      have htri1 : dist (w x : V) (seq m).1 ≤ dist (x : U) ω + 2 * dist x.1 ym.1 := by
        have h1 := dist_triangle (w x : V) (w ym : V) (seq m).1
        have h2 := dist_triangle ym.1 x.1 ω
        rw [hww, hwm] at h1
        rw [dist_comm ym.1 x.1] at h2
        linarith
      have htri2 : dist (x : U) ω ≤ dist (w x : V) (seq m).1 + 2 * dist x.1 ym.1 := by
        have h1 := dist_triangle x.1 ym.1 ω
        have h2 := dist_triangle (w ym : V) (w x : V) (seq m).1
        rw [← hwm] at h1
        rw [dist_comm (w ym : V) (w x : V), hww] at h2
        linarith
      have habs : |dist (w x : V) (seq m).1 - dist (x : U) ω| ≤ 2 * dist x.1 ym.1 :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hN_bound := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_bound
      linarith
    exact tendsto_nhds_unique ht1 ht2
  · exact ⟨(hV.nonempty hS).some, fun x ↦ False.elim (hM_ne ⟨x.1, x.2⟩)⟩

/-- Extend a bundled isometric bijection `A ≃ᵢ B` between subsets `A ⊆ U` and `B ⊆ V` by one
point `a ∈ U` and `b ∈ V` whose distances to `A` and `B` match under `e`. -/
noncomputable def IsometryEquiv.insertPoint {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} {B : Set V} (e : A ≃ᵢ B) (a : U) (b : V)
    (hdist : ∀ x : A, dist (e x : V) b = dist (x : U) a) :
    ↑(insert a A) ≃ᵢ ↑(insert b B) := by
  classical
  by_cases haA : a ∈ A
  · have hbB : b ∈ B := by
      have hd0 : dist (e ⟨a, haA⟩ : V) b = 0 := by simpa using hdist ⟨a, haA⟩
      rw [dist_eq_zero] at hd0
      exact hd0 ▸ (e ⟨a, haA⟩).2
    have hA_eq : insert a A = A := Set.insert_eq_of_mem haA
    have hB_eq : insert b B = B := Set.insert_eq_of_mem hbB
    have hmemA : ∀ z : U, z ∈ insert a A → z ∈ A := fun z hz ↦ hA_eq ▸ hz
    have hmemB : ∀ z : V, z ∈ insert b B → z ∈ B := fun z hz ↦ hB_eq ▸ hz
    exact
      ⟨⟨fun x ↦ ⟨(e ⟨x.1, hmemA x.1 x.2⟩ : V),
          Set.mem_insert_of_mem _ (e ⟨x.1, hmemA x.1 x.2⟩).2⟩,
        fun y ↦ ⟨(e.symm ⟨y.1, hmemB y.1 y.2⟩ : U),
          Set.mem_insert_of_mem _ (e.symm ⟨y.1, hmemB y.1 y.2⟩).2⟩,
        fun x ↦ by
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, hmemA x.1 x.2⟩),
        fun y ↦ by
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hmemB y.1 y.2⟩)⟩,
       Isometry.of_dist_eq fun x₁ x₂ ↦
         e.dist_eq ⟨x₁.1, hmemA x₁.1 x₁.2⟩ ⟨x₂.1, hmemA x₂.1 x₂.2⟩⟩
  · have hbB : b ∉ B := by
      intro hbB
      have hd0 := hdist (e.symm ⟨b, hbB⟩)
      simp only [e.apply_symm_apply, dist_self] at hd0
      have hd0' : dist (e.symm ⟨b, hbB⟩ : U) a = 0 := hd0.symm
      rw [dist_eq_zero] at hd0'
      rw [← hd0'] at haA
      exact haA (e.symm ⟨b, hbB⟩).2
    have hA_mem : ∀ x : ↑(insert a A), x.1 ≠ a → x.1 ∈ A := by
      intro x hxa
      rcases x.2 with hx_eq | hxA
      · exact (hxa hx_eq).elim
      · exact hxA
    have hB_mem : ∀ y : ↑(insert b B), y.1 ≠ b → y.1 ∈ B := by
      intro y hyb
      rcases y.2 with hy_eq | hyB
      · exact (hyb hy_eq).elim
      · exact hyB
    let toF : ↑(insert a A) → ↑(insert b B) := fun x ↦
      if h : x.1 = a then ⟨b, Set.mem_insert b B⟩
      else ⟨(e ⟨x.1, hA_mem x h⟩ : V), Set.mem_insert_of_mem _ (e ⟨x.1, hA_mem x h⟩).2⟩
    let invF : ↑(insert b B) → ↑(insert a A) := fun y ↦
      if h : y.1 = b then ⟨a, Set.mem_insert a A⟩
      else ⟨(e.symm ⟨y.1, hB_mem y h⟩ : U), Set.mem_insert_of_mem _ (e.symm ⟨y.1, hB_mem y h⟩).2⟩
    have hleft : Function.LeftInverse invF toF := by
      intro x
      by_cases h1 : x.1 = a
      · have hto : toF x = ⟨b, Set.mem_insert b B⟩ := by dsimp [toF]; rw [dite_eq_left h1]
        rw [hto]
        dsimp [invF]
        rw [dite_eq_left rfl]
        exact Subtype.ext h1.symm
      · have hto : toF x =
            ⟨(e ⟨x.1, hA_mem x h1⟩ : V), Set.mem_insert_of_mem _ (e ⟨x.1, hA_mem x h1⟩).2⟩ := by
          dsimp [toF]; rw [dite_eq_right h1]
        have hne_b : (e ⟨x.1, hA_mem x h1⟩ : V) ≠ b :=
          fun h2 ↦ hbB (h2 ▸ (e ⟨x.1, hA_mem x h1⟩).2)
        rw [hto]
        dsimp [invF]
        rw [dite_eq_right hne_b]
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, hA_mem x h1⟩)
    have hright : Function.RightInverse invF toF := by
      intro y
      by_cases h1 : y.1 = b
      · have hinv : invF y = ⟨a, Set.mem_insert a A⟩ := by dsimp [invF]; rw [dite_eq_left h1]
        rw [hinv]
        dsimp [toF]
        rw [dite_eq_left rfl]
        exact Subtype.ext h1.symm
      · have hinv : invF y =
            ⟨(e.symm ⟨y.1, hB_mem y h1⟩ : U),
              Set.mem_insert_of_mem _ (e.symm ⟨y.1, hB_mem y h1⟩).2⟩ := by
          dsimp [invF]; rw [dite_eq_right h1]
        have hne_a : (e.symm ⟨y.1, hB_mem y h1⟩ : U) ≠ a :=
          fun h2 ↦ haA (h2 ▸ (e.symm ⟨y.1, hB_mem y h1⟩).2)
        rw [hinv]
        dsimp [toF]
        rw [dite_eq_right hne_a]
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hB_mem y h1⟩)
    have hiso : Isometry toF := by
      refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
      change dist (toF x₁ : V) (toF x₂ : V) = dist x₁.1 x₂.1
      by_cases h1 : x₁.1 = a
      · have hto1 : (toF x₁ : V) = b := by dsimp [toF]; rw [dite_eq_left h1]
        by_cases h2 : x₂.1 = a
        · have hto2 : (toF x₂ : V) = b := by dsimp [toF]; rw [dite_eq_left h2]
          rw [hto1, hto2, h1, h2, dist_self, dist_self]
        · have hto2 : (toF x₂ : V) = e ⟨x₂.1, hA_mem x₂ h2⟩ := by dsimp [toF]; rw [dite_eq_right h2]
          rw [hto1, hto2, h1, dist_comm b, hdist ⟨x₂.1, hA_mem x₂ h2⟩, dist_comm x₂.1 a]
      · have hto1 : (toF x₁ : V) = e ⟨x₁.1, hA_mem x₁ h1⟩ := by dsimp [toF]; rw [dite_eq_right h1]
        by_cases h2 : x₂.1 = a
        · have hto2 : (toF x₂ : V) = b := by dsimp [toF]; rw [dite_eq_left h2]
          rw [hto1, hto2, h2, hdist ⟨x₁.1, hA_mem x₁ h1⟩]
        · have hto2 : (toF x₂ : V) = e ⟨x₂.1, hA_mem x₂ h2⟩ := by dsimp [toF]; rw [dite_eq_right h2]
          rw [hto1, hto2]
          exact e.dist_eq ⟨x₁.1, hA_mem x₁ h1⟩ ⟨x₂.1, hA_mem x₂ h2⟩
    exact ⟨⟨toF, invF, hleft, hright⟩, hiso⟩

lemma insertPoint_apply_mem {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} {B : Set V} (e : A ≃ᵢ B) (a : U) (b : V)
    (hdist : ∀ x : A, dist (e x : V) b = dist (x : U) a) (x : A) :
    (IsometryEquiv.insertPoint e a b hdist ⟨x.1, Set.mem_insert_of_mem _ x.2⟩ : V) = e x := by
  classical
  dsimp [IsometryEquiv.insertPoint]
  split_ifs with haA
  · rfl
  · dsimp
    rw [dite_eq_right (fun (h : x.1 = a) ↦ haA (h ▸ x.2))]

lemma insertPoint_apply_self {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} {B : Set V} (e : A ≃ᵢ B) (a : U) (b : V)
    (hdist : ∀ x : A, dist (e x : V) b = dist (x : U) a) :
    (IsometryEquiv.insertPoint e a b hdist ⟨a, Set.mem_insert a A⟩ : V) = b := by
  classical
  dsimp [IsometryEquiv.insertPoint]
  split_ifs with haA
  · have hd0 : dist (e ⟨a, haA⟩ : V) b = 0 := by simpa using hdist ⟨a, haA⟩
    exact dist_eq_zero.mp hd0
  · dsimp
    rw [dite_eq_left rfl]

/-- Extend any isometric equivalence between compact subsets of two $S$-Urysohn universal
ultrametric spaces to a global isometric equivalence via countable back-and-forth. -/
theorem IsUrysohnUniversalUltrametric.exists_isometryEquiv_extension_compact
    {S : Set ℝ} (hS : IsRangeSet S) {U V : Type*} [MetricSpace U] [MetricSpace V]
    (hU : IsUrysohnUniversalUltrametric S U) (hV : IsUrysohnUniversalUltrametric S V)
    {M : Set U} {N : Set V} (hM : IsCompact M) (w : M ≃ᵢ N) :
    ∃ F : U ≃ᵢ V, ∀ x : M, F x = w x := by
  classical
  obtain ⟨_, _, hU_sep, hU_comp, _⟩ := isUrysohnUniversalUltrametric_iff.mp hU
  obtain ⟨_, _, hV_sep, hV_comp, _⟩ := isUrysohnUniversalUltrametric_iff.mp hV
  have : TopologicalSpace.SeparableSpace U := hU_sep
  have : TopologicalSpace.SeparableSpace V := hV_sep
  have : CompleteSpace U := hU_comp
  have : CompleteSpace V := hV_comp
  have : Nonempty U := hU.nonempty hS
  have : Nonempty V := hV.nonempty hS
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq U
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq V
  let State := Σ (A : Set U) (B : Set V), { e : A ≃ᵢ B // IsCompact A }
  let step : ∀ (k : ℕ) (st : State),
      { st' : State // ∃ (hsubA : st.1 ⊆ st'.1), st.2.1 ⊆ st'.2.1 ∧
        (∀ x : st.1, (st'.2.2.1 ⟨x.1, hsubA x.2⟩ : V) = st.2.2.1 x) ∧
        (if Even k then u (k / 2) ∈ st'.1 else v (k / 2) ∈ st'.2.1) } := by
    intro k ⟨A, B, ⟨e, hA_comp⟩⟩
    by_cases hk : Even k
    · have hex := hU.exists_point_extension_compact hS hV hA_comp e (u (k / 2))
      let θ := hex.choose
      have hθ := hex.choose_spec
      refine ⟨⟨insert (u (k / 2)) A, insert θ B,
          ⟨IsometryEquiv.insertPoint e (u (k / 2)) θ hθ, hA_comp.insert (u (k / 2))⟩⟩,
        ⟨Set.subset_insert _ _, Set.subset_insert _ _,
        fun x ↦ by
          dsimp only
          simp only [insertPoint_apply_mem], ?_⟩⟩
      simp [hk]
    · have hB_eq : B = Set.range (fun x : A ↦ (e x : V)) := by
        ext y
        simp only [Set.mem_range]
        exact ⟨fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩, fun ⟨x, hx⟩ ↦ hx ▸ (e x).2⟩
      have : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
      have hB_comp : IsCompact B :=
        hB_eq ▸ isCompact_range (continuous_subtype_val.comp e.continuous)
      have hex := hV.exists_point_extension_compact hS hU hB_comp e.symm (v (k / 2))
      let η' := hex.choose
      have hη' := hex.choose_spec
      refine ⟨⟨insert η' A, insert (v (k / 2)) B,
          ⟨(IsometryEquiv.insertPoint e.symm (v (k / 2)) η' hη').symm, hA_comp.insert η'⟩⟩,
        ⟨Set.subset_insert _ _, Set.subset_insert _ _, fun x ↦ ?_, ?_⟩⟩
      · have h1 := insertPoint_apply_mem e.symm (v (k / 2)) η' hη' (e x)
        have h2 : ((IsometryEquiv.insertPoint e.symm (v (k / 2)) η' hη').symm
            ⟨x.1, Set.mem_insert_of_mem _ x.2⟩ : V) = e x := by
          have : (IsometryEquiv.insertPoint e.symm (v (k / 2)) η' hη').symm
              (IsometryEquiv.insertPoint e.symm (v (k / 2)) η' hη'
                ⟨(e x : V), Set.mem_insert_of_mem _ (e x).2⟩) =
              ⟨(e x : V), Set.mem_insert_of_mem _ (e x).2⟩ :=
            (IsometryEquiv.insertPoint e.symm (v (k / 2)) η' hη').symm_apply_apply _
          have hsub : IsometryEquiv.insertPoint e.symm (v (k / 2)) η' hη'
              ⟨(e x : V), Set.mem_insert_of_mem _ (e x).2⟩ =
              ⟨x.1, Set.mem_insert_of_mem _ x.2⟩ := by
            apply Subtype.ext
            rw [h1]
            simp
          rw [← hsub, this]
        dsimp only
        exact h2
      · simp [hk]
  let seq : ℕ → State := Nat.rec ⟨M, N, ⟨w, hM⟩⟩ (fun k prev ↦ (step k prev).1)
  have hA_mono : ∀ m n, m ≤ n → (seq m).1 ⊆ (seq n).1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih => exact ih.trans (step k (seq k)).2.choose
  have hB_mono : ∀ m n, m ≤ n → (seq m).2.1 ⊆ (seq n).2.1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih => exact ih.trans (step k (seq k)).2.choose_spec.1
  have he_compat : ∀ m n (hmn : m ≤ n) (x : (seq m).1),
      ((seq n).2.2.1 ⟨x.1, hA_mono m n hmn x.2⟩ : V) = (seq m).2.2.1 x := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro x; rfl
    | succ k hmk ih =>
      intro x
      exact ((step k (seq k)).2.choose_spec.2.1 ⟨x.1, hA_mono m k hmk x.2⟩).trans (ih x)
  let D : Set U := ⋃ k : ℕ, (seq k).1
  let E : Set V := ⋃ k : ℕ, (seq k).2.1
  have hD_dense : Dense D := by
    refine hu.mono ?_
    rintro _ ⟨n, rfl⟩
    refine Set.mem_iUnion.mpr ⟨2 * n + 1, ?_⟩
    have hsp := (step (2 * n) (seq (2 * n))).2.choose_spec.2.2
    have hev : Even (2 * n) := even_two_mul n
    simp only [hev, ↓reduceIte, Nat.mul_div_cancel_left n (by norm_num : 0 < 2)] at hsp
    exact hsp
  have hE_dense : Dense E := by
    refine hv.mono ?_
    rintro _ ⟨n, rfl⟩
    refine Set.mem_iUnion.mpr ⟨2 * n + 2, ?_⟩
    have hsp := (step (2 * n + 1) (seq (2 * n + 1))).2.choose_spec.2.2
    have hodd : ¬ Even (2 * n + 1) := by simp
    simp only [hodd, ↓reduceIte, show (2 * n + 1) / 2 = n by omega] at hsp
    exact hsp
  let idxD : D → ℕ := fun x ↦ (Set.mem_iUnion.mp x.2).choose
  have hidxD : ∀ x : D, x.1 ∈ (seq (idxD x)).1 := fun x ↦ (Set.mem_iUnion.mp x.2).choose_spec
  let toE : D → E := fun x ↦
    ⟨((seq (idxD x)).2.2.1 ⟨x.1, hidxD x⟩ : V),
      Set.mem_iUnion.mpr ⟨idxD x, ((seq (idxD x)).2.2.1 ⟨x.1, hidxD x⟩).2⟩⟩
  have htoE_val : ∀ (k : ℕ) (x : (seq k).1),
      (toE ⟨x.1, Set.mem_iUnion.mpr ⟨k, x.2⟩⟩ : V) = (seq k).2.2.1 x := by
    intro k x
    let d : D := ⟨x.1, Set.mem_iUnion.mpr ⟨k, x.2⟩⟩
    let K := max k (idxD d)
    have h1 := he_compat k K (le_max_left _ _) x
    have h2 := he_compat (idxD d) K (le_max_right _ _) ⟨x.1, hidxD d⟩
    exact h2.symm.trans h1
  let idxE : E → ℕ := fun y ↦ (Set.mem_iUnion.mp y.2).choose
  have hidxE : ∀ y : E, y.1 ∈ (seq (idxE y)).2.1 := fun y ↦ (Set.mem_iUnion.mp y.2).choose_spec
  let invE : E → D := fun y ↦
    ⟨((seq (idxE y)).2.2.1.symm ⟨y.1, hidxE y⟩ : U),
      Set.mem_iUnion.mpr ⟨idxE y, ((seq (idxE y)).2.2.1.symm ⟨y.1, hidxE y⟩).2⟩⟩
  have hleftE : Function.LeftInverse invE toE := by
    intro d
    let k := idxD d
    let x : (seq k).1 := ⟨d.1, hidxD d⟩
    let y : (seq k).2.1 := (seq k).2.2.1 x
    let e : E := ⟨y.1, Set.mem_iUnion.mpr ⟨k, y.2⟩⟩
    have he_eq : e = toE d := Subtype.ext rfl
    rw [← he_eq]
    let K := max k (idxE e)
    have h1 : ((seq K).2.2.1.symm ⟨y.1, hB_mono k K (le_max_left _ _) y.2⟩ : U) = x.1 := by
      have : (⟨y.1, hB_mono k K (le_max_left _ _) y.2⟩ : (seq K).2.1) =
          (seq K).2.2.1 ⟨x.1, hA_mono k K (le_max_left _ _) x.2⟩ :=
        Subtype.ext (he_compat k K (le_max_left _ _) x).symm
      rw [this, (seq K).2.2.1.symm_apply_apply]
    have h2 : ((seq K).2.2.1.symm ⟨y.1, hB_mono (idxE e) K (le_max_right _ _) (hidxE e)⟩ : U) =
        ((seq (idxE e)).2.2.1.symm ⟨y.1, hidxE e⟩ : U) := by
      have hsym := he_compat (idxE e) K (le_max_right _ _)
        ((seq (idxE e)).2.2.1.symm ⟨y.1, hidxE e⟩)
      have harg : (⟨y.1, hB_mono (idxE e) K (le_max_right _ _) (hidxE e)⟩ : (seq K).2.1) =
          (seq K).2.2.1 ⟨((seq (idxE e)).2.2.1.symm ⟨y.1, hidxE e⟩ : U),
            hA_mono (idxE e) K (le_max_right _ _)
              ((seq (idxE e)).2.2.1.symm ⟨y.1, hidxE e⟩).2⟩ := by
        ext
        rw [hsym]
        simp
      rw [harg, (seq K).2.2.1.symm_apply_apply]
    ext
    exact h2.symm.trans h1
  have hrightE : Function.RightInverse invE toE := by
    intro e
    let k := idxE e
    let y : (seq k).2.1 := ⟨e.1, hidxE e⟩
    let x : (seq k).1 := (seq k).2.2.1.symm y
    have hval := htoE_val k x
    ext
    have hinv : invE e = ⟨x.1, Set.mem_iUnion.mpr ⟨k, x.2⟩⟩ := Subtype.ext rfl
    rw [hinv, hval]
    simp [x, y]
  have hisoE : Isometry toE := by
    refine Isometry.of_dist_eq fun d₁ d₂ ↦ ?_
    let K := max (idxD d₁) (idxD d₂)
    have h1 := htoE_val K ⟨d₁.1, hA_mono (idxD d₁) K (le_max_left _ _) (hidxD d₁)⟩
    have h2 := htoE_val K ⟨d₂.1, hA_mono (idxD d₂) K (le_max_right _ _) (hidxD d₂)⟩
    change dist (toE d₁ : V) (toE d₂ : V) = dist d₁.1 d₂.1
    rw [h1, h2]
    exact (seq K).2.2.1.dist_eq
      ⟨d₁.1, hA_mono (idxD d₁) K (le_max_left _ _) (hidxD d₁)⟩
      ⟨d₂.1, hA_mono (idxD d₂) K (le_max_right _ _) (hidxD d₂)⟩
  let e_inf : D ≃ᵢ E :=
    { toFun := toE, invFun := invE, left_inv := hleftE, right_inv := hrightE,
      isometry_toFun := hisoE }
  obtain ⟨F, hF_ext⟩ := IsometryEquiv.extendOfDense hD_dense hE_dense e_inf
  refine ⟨F, fun x ↦ ?_⟩
  have hxD : x.1 ∈ D := Set.mem_iUnion.mpr ⟨0, x.2⟩
  exact (hF_ext ⟨x.1, hxD⟩).trans (htoE_val 0 x)

/-- Every $S$-Urysohn universal ultrametric space is compactly ultrahomogeneous
(`Unique.tex`, line 1569; cf. Gao–Shao 2011, Corollary 6.18). -/
theorem IsUrysohnUniversalUltrametric.isCompactlyUltrahomogeneous
    {S : Set ℝ} (hS : IsRangeSet S) {U : Type*} [MetricSpace U]
    (hU : IsUrysohnUniversalUltrametric S U) :
    IsCompactlyUltrahomogeneous U := by
  rw [isCompactlyUltrahomogeneous_iff]
  intro A hA φ hφ
  let w : A ≃ᵢ Set.range φ :=
    { toEquiv := Equiv.ofInjective φ hφ.injective
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ hφ.dist_eq x y }
  obtain ⟨F, hF⟩ := hU.exists_isometryEquiv_extension_compact hS hU hA w
  exact ⟨F, fun a ↦ hF a⟩

/-- Any two $S$-Urysohn universal ultrametric spaces are isometric (`Unique.tex`, lines 387–392).
In particular, when `R` is a countable range set, any two $R$-Urysohn universal ultrametric
spaces are isometric. -/
theorem IsUrysohnUniversalUltrametric.exists_isometryEquiv
    {S : Set ℝ} (hS : IsRangeSet S) {U V : Type*} [MetricSpace U] [MetricSpace V]
    (hU : IsUrysohnUniversalUltrametric S U) (hV : IsUrysohnUniversalUltrametric S V) :
    Nonempty (U ≃ᵢ V) := by
  let w₀ : (∅ : Set U) ≃ᵢ (∅ : Set V) :=
    { toFun := fun x ↦ x.2.elim
      invFun := fun y ↦ y.2.elim
      left_inv := fun x ↦ x.2.elim
      right_inv := fun y ↦ y.2.elim
      isometry_toFun := Isometry.of_dist_eq fun x ↦ x.2.elim }
  obtain ⟨F, -⟩ := hU.exists_isometryEquiv_extension_compact hS hV isCompact_empty w₀
  exact ⟨F⟩

end Papers.arxiv_2302_00306
