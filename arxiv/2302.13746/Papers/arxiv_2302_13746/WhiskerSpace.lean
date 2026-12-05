module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynal Pashaei, Necat Gorentas, Roghayeh
   Abdi, "Topologized standard construction and locally quasinormal subgroups",
   arXiv:2302.13746, https://arxiv.org/abs/2302.13746. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13746.SubgroupDefs
import Mathlib.Tactic.Group
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Topologized Standard Construction and Locally Quasinormal Subgroups: Whisker Space and
Topologized Fundamental Groups

This module is the second part of the foundational definitions for Zeynal Pashaei, Necat Gorentas,
and Roghayeh Abdi,
*"Topologized standard construction and locally quasinormal subgroups"* (`arXiv:2302.13746`),
under standard Lean axioms. It formalizes the Peano space `WhiskerSpace x₀ H`, its endpoint
projection `whiskerProj`, canonical path lifts `standardPathLift`, and the induced quotient,
whisker, and lasso topologies on `FundamentalGroup X x₀`.

## Main declarations

* `Papers.arxiv_2302_13746.WhiskerSpace`, `whiskerBasepoint`, `whiskerMkQuotient`,
  `whiskerBasicNhds`, `whiskerProj`, `standardPathLift`, `isPathConnected_whiskerBasicNhds`:
  the standard construction `X̃_H^{wh}` as a Peano space.
* `Papers.arxiv_2302_13746.loopToStandard`, `qtopTopology`, `whiskerGroupTopology`,
  `lassoGroupTopology`, `isClosed_whiskerGroupTopology_iff`,
  `isClosed_whiskerGroupTopology_iff_disjoint_coset`: topologized fundamental groups and closed
  subgroup characterizations in `π₁^{wh}(X, x₀)`.

## Source correspondence

* Section 2 preliminaries (`main.tex` lines 249–292): `WhiskerSpace`, `whiskerProj`,
  `standardPathLift`, `loopToStandard`, `qtopTopology`, `whiskerGroupTopology`, and
  `lassoGroupTopology`.
-/

@[expose] public section
noncomputable section

open scoped Pointwise unitInterval
open Set Filter Topology TauCeti

namespace Papers.arxiv_2302_13746

/-! ### Whisker space as a Peano space and topologized fundamental groups -/

/-- Type wrapper equipping the standard construction `SubgroupQuotient x₀ H` with the whisker
topology `X̃_H^{wh}` as its canonical `TopologicalSpace` instance. -/
@[ext]
structure WhiskerSpace {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) where
  /-- Construct a point of `WhiskerSpace x₀ H` from `SubgroupQuotient x₀ H`. -/
  ofQuotient ::
  /-- Underlying point in `SubgroupQuotient x₀ H`. -/
  toQuotient : TauCeti.UniversalCover.SubgroupQuotient x₀ H

/-- The whisker topology instance on `WhiskerSpace x₀ H`. -/
instance instTopologicalSpaceWhiskerSpace {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    TopologicalSpace (WhiskerSpace x₀ H) :=
  TopologicalSpace.induced WhiskerSpace.toQuotient (whiskerTopology x₀ H)

/-- The distinguished basepoint `x̃_H` of `WhiskerSpace x₀ H`. -/
def whiskerBasepoint {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : WhiskerSpace x₀ H :=
  ⟨TauCeti.UniversalCover.SubgroupQuotient.basepoint x₀ H⟩

/-- Unfolding lemma for `whiskerBasepoint`. -/
@[simp, grind =]
theorem whiskerBasepoint_toQuotient {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    (whiskerBasepoint x₀ H).toQuotient =
      TauCeti.UniversalCover.SubgroupQuotient.basepoint x₀ H :=
  rfl

/-- Point `[α]_H` in `WhiskerSpace x₀ H` associated to a path `α : Path x₀ x`. -/
def whiskerMkQuotient {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) : WhiskerSpace x₀ H :=
  ⟨mkQuotient H α⟩

/-- Unfolding lemma for `whiskerMkQuotient`. -/
@[simp, grind =]
theorem whiskerMkQuotient_toQuotient {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    (whiskerMkQuotient H α).toQuotient = mkQuotient H α :=
  rfl

/-- At the constant path, `whiskerMkQuotient` is `whiskerBasepoint`. -/
@[simp, grind =]
theorem whiskerMkQuotient_refl {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    whiskerMkQuotient H (Path.refl x₀) = whiskerBasepoint x₀ H := by
  ext
  simp

/-- Equality of `whiskerMkQuotient` points reduces to `mkQuotient_eq_iff`. -/
@[simp, grind =]
theorem whiskerMkQuotient_eq_iff {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) {α β : Path x₀ x} :
    whiskerMkQuotient H α = whiskerMkQuotient H β ↔
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) ∈ H := by
  rw [WhiskerSpace.ext_iff, whiskerMkQuotient_toQuotient, whiskerMkQuotient_toQuotient,
    mkQuotient_eq_iff]

/-- Basic whisker neighborhood in `WhiskerSpace x₀ H`. -/
def whiskerBasicNhds {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (e : WhiskerSpace x₀ H) (U : Set X) :
    Set (WhiskerSpace x₀ H) :=
  WhiskerSpace.toQuotient ⁻¹' whiskerBasicOpen H e.toQuotient U

/-- Unfolding lemma for `whiskerBasicNhds`. -/
theorem whiskerBasicNhds_def {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (e : WhiskerSpace x₀ H) (U : Set X) :
    whiskerBasicNhds H e U = WhiskerSpace.toQuotient ⁻¹' whiskerBasicOpen H e.toQuotient U :=
  rfl

/-- Openness of `whiskerBasicNhds H e U` in `WhiskerSpace x₀ H`. -/
theorem isOpen_whiskerBasicNhds {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (e : WhiskerSpace x₀ H) {U : Set X}
    (hU : IsOpen U) (he : TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient ∈ U) :
    IsOpen (whiskerBasicNhds H e U) :=
  ⟨whiskerBasicOpen H e.toQuotient U, isOpen_whiskerBasicOpen H e.toQuotient hU he, rfl⟩

/-- Characterization of open sets in `WhiskerSpace x₀ H` via `whiskerBasicNhds`. -/
theorem isOpen_whiskerSpace_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {S : Set (WhiskerSpace x₀ H)} :
    IsOpen S ↔
      ∀ e ∈ S, ∃ U : Set X, IsOpen U ∧
        TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient ∈ U ∧
        whiskerBasicNhds H e U ⊆ S := by
  let equiv : WhiskerSpace x₀ H ≃ TauCeti.UniversalCover.SubgroupQuotient x₀ H :=
    ⟨WhiskerSpace.toQuotient, WhiskerSpace.ofQuotient, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  constructor
  · rintro ⟨T, hT, rfl⟩ e he
    obtain ⟨U, hU, heU, hsub⟩ := isOpen_whiskerTopology_iff.mp hT e.toQuotient he
    exact ⟨U, hU, heU, preimage_mono hsub⟩
  · intro h
    refine ⟨equiv.symm ⁻¹' S, isOpen_whiskerTopology_iff.mpr ?_, rfl⟩
    intro q hq
    obtain ⟨U, hU, hqU, hsub⟩ := h ⟨q⟩ hq
    exact ⟨U, hU, hqU, fun r hr ↦ hsub hr⟩

/-- The endpoint projection `p_H : WhiskerSpace x₀ H → X` is continuous. -/
def whiskerProj {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : C(WhiskerSpace x₀ H, X) where
  toFun e := TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_whiskerSpace_iff]
    intro e he
    exact ⟨U, hU, he, fun r hr ↦ subgroupQuotientProj_mem_of_mem_whiskerBasicOpen hr⟩

/-- Unfolding evaluation for `whiskerProj`. -/
@[grind =]
theorem whiskerProj_apply {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (e : WhiskerSpace x₀ H) :
    whiskerProj x₀ H e = TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient :=
  rfl

/-- `whiskerProj` sends `whiskerBasepoint` to `x₀`. -/
@[simp, grind =]
theorem whiskerProj_basepoint {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    whiskerProj x₀ H (whiskerBasepoint x₀ H) = x₀ :=
  TauCeti.UniversalCover.subgroupQuotientProj_basepoint x₀ H

/-- `whiskerProj` sends `whiskerMkQuotient H α` to the endpoint of `α`. -/
@[simp, grind =]
theorem whiskerProj_mkQuotient {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    whiskerProj x₀ H (whiskerMkQuotient H α) = x :=
  subgroupQuotientProj_mkQuotient H α

theorem continuous_whiskerMkQuotient_subpath {X : Type*} [TopologicalSpace X]
    {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    Continuous (fun t : I ↦ whiskerMkQuotient H ((α.subpath 0 t).cast α.source.symm rfl)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_def]
  intro S hS
  obtain ⟨W, hWS, hW_open, ht₀W⟩ := mem_nhds_iff.mp hS
  obtain ⟨U, hU_open, ht₀U, hUW⟩ := isOpen_whiskerSpace_iff.mp hW_open _ ht₀W
  have ht₀_in : α t₀ ∈ U := by simpa using ht₀U
  have hpre : α ⁻¹' U ∈ 𝓝 t₀ := (hU_open.preimage α.continuous).mem_nhds ht₀_in
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine mem_of_superset (Metric.ball_mem_nhds t₀ hε) fun t ht ↦ hWS (hUW ?_)
  rw [whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient,
    whiskerMkQuotient_toQuotient, mem_whiskerBasicOpen_mkQuotient_iff]
  refine ⟨α t, α.subpath t₀ t, ?_, ?_⟩
  · intro s
    apply hball
    change ((Icc.convexComb t₀ t s : I) : ℝ) ∈ Metric.ball (t₀ : ℝ) ε
    rw [Icc.coe_convexComb, Metric.mem_ball, Real.dist_eq]
    have hlt : |(t : ℝ) - t₀| < ε := ht
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hdiff : ((1 - (s : ℝ)) * t₀ + s * t) - t₀ = s * (t - t₀) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hs0]
    nlinarith [abs_nonneg ((t : ℝ) - t₀)]
  · have hsub : (((α.subpath 0 t₀).cast α.source.symm rfl).trans (α.subpath t₀ t)).Homotopic
        ((α.subpath 0 t).cast α.source.symm rfl) := by
      have h1 := Path.Homotopic.subpath_trans_subpath α 0 t₀ t
      exact h1.pathCast α.source.symm rfl
    exact (mkQuotient_eq_of_homotopic H hsub).symm

/-- The canonical lift `α̃ : Path x̃_H [α]_H` of a path `α : Path x₀ x` to `WhiskerSpace x₀ H`,
sending `t ∈ I` to `[α|_{[0, t]}]_H`. -/
def standardPathLift {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    Path (whiskerBasepoint x₀ H) (whiskerMkQuotient H α) where
  toFun t := whiskerMkQuotient H ((α.subpath 0 t).cast α.source.symm rfl)
  continuous_toFun := continuous_whiskerMkQuotient_subpath H α
  source' := by
    ext
    simp only [whiskerMkQuotient_toQuotient, whiskerBasepoint_toQuotient, ← mkQuotient_refl]
    rw [← mkQuotient_cast H ((α.subpath 0 0).cast α.source.symm rfl) α.source.symm]
    refine mkQuotient_eq_of_homotopic H ?_
    have heq : (((α.subpath 0 0).cast α.source.symm rfl).cast rfl α.source.symm :
        Path x₀ x₀) = Path.refl x₀ := by
      ext t
      simp [Path.subpath_self]
    exact heq ▸ Path.Homotopic.refl _
  target' := by
    ext
    simp only [whiskerMkQuotient_toQuotient]
    rw [← mkQuotient_cast H ((α.subpath 0 1).cast α.source.symm rfl) α.target.symm]
    refine mkQuotient_eq_of_homotopic H ?_
    have heq : (((α.subpath 0 1).cast α.source.symm rfl).cast rfl α.target.symm :
        Path x₀ x) = α := by
      ext t
      simp [Path.subpath_zero_one]
    exact Path.Homotopic.Quotient.exact (by rw [heq])

/-- Evaluation of `standardPathLift H α` at `t : I`. -/
theorem standardPathLift_apply {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) (t : I) :
    standardPathLift H α t = whiskerMkQuotient H ((α.subpath 0 t).cast α.source.symm rfl) :=
  rfl

/-- Composing `standardPathLift H α` with `whiskerProj x₀ H` recovers `α` pointwise. -/
@[simp, grind =]
theorem whiskerProj_standardPathLift {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) (t : I) :
    whiskerProj x₀ H (standardPathLift H α t) = α t := by
  rw [standardPathLift_apply, whiskerProj_mkQuotient]

/-- As paths, `(standardPathLift H α).map (whiskerProj x₀ H).continuous = α` (up to casting
the endpoint projections). -/
theorem map_whiskerProj_standardPathLift {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    ((standardPathLift H α).map (whiskerProj x₀ H).continuous).cast
        (whiskerProj_basepoint x₀ H).symm (whiskerProj_mkQuotient H α).symm = α := by
  ext t
  exact whiskerProj_standardPathLift H α t

private theorem continuous_whiskerMkQuotient_append_subpath {X : Type*} [TopologicalSpace X]
    {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) (δ : Path x y) :
    Continuous (fun t : I ↦
      whiskerMkQuotient H (α.trans ((δ.subpath 0 t).cast δ.source.symm rfl))) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_def]
  intro S hS
  obtain ⟨W, hWS, hW_open, ht₀W⟩ := mem_nhds_iff.mp hS
  obtain ⟨U, hU_open, ht₀U, hUW⟩ := isOpen_whiskerSpace_iff.mp hW_open _ ht₀W
  have ht₀_in : δ t₀ ∈ U := by simpa using ht₀U
  have hpre : δ ⁻¹' U ∈ 𝓝 t₀ := (hU_open.preimage δ.continuous).mem_nhds ht₀_in
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine mem_of_superset (Metric.ball_mem_nhds t₀ hε) fun t ht ↦ hWS (hUW ?_)
  rw [whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient,
    whiskerMkQuotient_toQuotient, mem_whiskerBasicOpen_mkQuotient_iff]
  refine ⟨δ t, δ.subpath t₀ t, ?_, ?_⟩
  · intro s
    apply hball
    change ((Icc.convexComb t₀ t s : I) : ℝ) ∈ Metric.ball (t₀ : ℝ) ε
    rw [Icc.coe_convexComb, Metric.mem_ball, Real.dist_eq]
    have hlt : |(t : ℝ) - t₀| < ε := ht
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hdiff : ((1 - (s : ℝ)) * t₀ + s * t) - t₀ = s * (t - t₀) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hs0]
    nlinarith [abs_nonneg ((t : ℝ) - t₀)]
  · have hsub : (((δ.subpath 0 t₀).cast δ.source.symm rfl).trans (δ.subpath t₀ t)).Homotopic
        ((δ.subpath 0 t).cast δ.source.symm rfl) :=
      (Path.Homotopic.subpath_trans_subpath δ 0 t₀ t).pathCast δ.source.symm rfl
    have htot := (Path.Homotopic.trans_assoc α _ _).trans ((Path.Homotopic.refl α).hcomp hsub)
    exact (mkQuotient_eq_of_homotopic H htot).symm

/-- Every basic whisker neighborhood `whiskerBasicNhds H e U` (with `p_H(e) ∈ U`) is
path-connected, unconditionally on `X`. -/
theorem isPathConnected_whiskerBasicNhds {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (e : WhiskerSpace x₀ H) {U : Set X}
    (he : whiskerProj x₀ H e ∈ U) :
    IsPathConnected (whiskerBasicNhds H e U) := by
  refine ⟨e, mem_whiskerBasicOpen_self he, ?_⟩
  intro r hr
  obtain ⟨α, hα⟩ := exists_rep_mkQuotient H e.toQuotient
  have heq : e = whiskerMkQuotient H α := WhiskerSpace.ext hα
  rw [whiskerBasicNhds_def, mem_preimage, hα, mem_whiskerBasicOpen_mkQuotient_iff] at hr
  obtain ⟨y, δ, hδ, hr_eq⟩ := hr
  have hr_mk : r = whiskerMkQuotient H (α.trans δ) := WhiskerSpace.ext hr_eq
  let γ : Path (whiskerMkQuotient H α) r :=
    { toFun := fun t ↦ whiskerMkQuotient H (α.trans ((δ.subpath 0 t).cast δ.source.symm rfl))
      continuous_toFun := continuous_whiskerMkQuotient_append_subpath H α δ
      source' := by
        ext
        simp only [whiskerMkQuotient_toQuotient]
        rw [← mkQuotient_cast H (α.trans ((δ.subpath 0 0).cast δ.source.symm rfl)) δ.source.symm]
        refine mkQuotient_eq_of_homotopic H ?_
        have heq : (α.trans ((δ.subpath 0 0).cast δ.source.symm rfl)).cast rfl δ.source.symm =
            α.trans (Path.refl (TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient)) :=
          by
            ext s
            simp [Path.trans_apply, Path.subpath_self]
        exact heq ▸ Path.Homotopic.trans_refl α
      target' := by
        rw [hr_mk]
        ext
        simp only [whiskerMkQuotient_toQuotient]
        rw [← mkQuotient_cast H (α.trans ((δ.subpath 0 1).cast δ.source.symm rfl)) δ.target.symm]
        refine mkQuotient_eq_of_homotopic H ?_
        have heq : (α.trans ((δ.subpath 0 1).cast δ.source.symm rfl)).cast rfl δ.target.symm =
            α.trans δ := by
          ext s
          simp [Path.trans_apply, Path.subpath_zero_one]
        exact heq ▸ Path.Homotopic.refl _ }
  refine ⟨γ.cast heq rfl, fun t ↦ ?_⟩
  rw [whiskerBasicNhds_def, mem_preimage]
  change (γ t).toQuotient ∈ whiskerBasicOpen H e.toQuotient U
  have hmem : (γ t).toQuotient ∈ whiskerBasicOpen H (mkQuotient H α) U := by
    change mkQuotient H (α.trans ((δ.subpath 0 t).cast δ.source.symm rfl)) ∈
      whiskerBasicOpen H (mkQuotient H α) U
    rw [mem_whiskerBasicOpen_mkQuotient_iff]
    refine ⟨δ t, (δ.subpath 0 t).cast δ.source.symm rfl, fun s ↦ ?_, rfl⟩
    simp only [Path.cast_coe, Path.coe_subpath, Function.comp_apply]
    exact hδ _
  rwa [← hα] at hmem

/-- `WhiskerSpace x₀ H` is path-connected for every topological space `X`. -/
instance instPathConnectedSpaceWhiskerSpace {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    PathConnectedSpace (WhiskerSpace x₀ H) := by
  refine PathConnectedSpace.mk ⟨whiskerBasepoint x₀ H⟩ fun e₁ e₂ ↦ ?_
  obtain ⟨α₁, hα₁⟩ := exists_rep_mkQuotient H e₁.toQuotient
  obtain ⟨α₂, hα₂⟩ := exists_rep_mkQuotient H e₂.toQuotient
  have he₁ : e₁ = whiskerMkQuotient H α₁ := WhiskerSpace.ext hα₁
  have he₂ : e₂ = whiskerMkQuotient H α₂ := WhiskerSpace.ext hα₂
  rw [he₁, he₂]
  exact ⟨(standardPathLift H α₁).symm.trans (standardPathLift H α₂)⟩

/-- `WhiskerSpace x₀ H` is connected for every topological space `X`. -/
instance instConnectedSpaceWhiskerSpace {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    ConnectedSpace (WhiskerSpace x₀ H) :=
  inferInstance

/-- `WhiskerSpace x₀ H` is locally path-connected for every topological space `X`. -/
instance instLocallyPathConnectedSpaceWhiskerSpace {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    LocallyPathConnectedSpace (WhiskerSpace x₀ H) := by
  refine LocallyPathConnectedSpace.mk fun e ↦ ?_
  refine ⟨fun S ↦ ?_⟩
  constructor
  · intro hS
    obtain ⟨W, hWS, hW_open, heW⟩ := mem_nhds_iff.mp hS
    obtain ⟨U, hU_open, heU, hUW⟩ := isOpen_whiskerSpace_iff.mp hW_open e heW
    refine ⟨whiskerBasicNhds H e U, ⟨?_, isPathConnected_whiskerBasicNhds H e heU⟩, hUW.trans hWS⟩
    exact (isOpen_whiskerBasicNhds H e hU_open heU).mem_nhds (mem_whiskerBasicOpen_self heU)
  · rintro ⟨V, ⟨hV, _⟩, hVS⟩
    exact mem_of_superset hV hVS

/-- Canonical inclusion of `FundamentalGroup X x₀` into the unquotiented standard construction
`SubgroupQuotient x₀ ⊥` over `x₀`. -/
def loopToStandard {X : Type*} [TopologicalSpace X] (x₀ : X)
    (g : FundamentalGroup X x₀) :
    TauCeti.UniversalCover.SubgroupQuotient x₀ ⊥ :=
  TauCeti.UniversalCover.subgroupQuotientMap x₀ ⊥ (TauCeti.UniversalCover.mk x₀ g.toPath)

/-- Unfolding lemma for `loopToStandard`. -/
theorem loopToStandard_def {X : Type*} [TopologicalSpace X] (x₀ : X)
    (g : FundamentalGroup X x₀) :
    loopToStandard x₀ g =
      TauCeti.UniversalCover.subgroupQuotientMap x₀ ⊥ (TauCeti.UniversalCover.mk x₀ g.toPath) :=
  rfl

/-- On a loop representative, `loopToStandard` agrees with `mkQuotient ⊥`. -/
@[simp, grind =]
theorem loopToStandard_fromPath {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : Path x₀ x₀) :
    loopToStandard x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      mkQuotient ⊥ γ := by
  rw [loopToStandard_def, mkQuotient_def, mkBasedQuotient_def,
    TauCeti.UniversalCover.ofBasedPath_ofPath]

/-- `loopToStandard x₀` is injective. -/
theorem injective_loopToStandard {X : Type*} [TopologicalSpace X] (x₀ : X) :
    Function.Injective (loopToStandard (X := X) x₀) := by
  intro g₁ g₂ h
  obtain ⟨γ₁, hγ₁⟩ := Quotient.exists_rep g₁.toPath
  obtain ⟨γ₂, hγ₂⟩ := Quotient.exists_rep g₂.toPath
  have hg₁ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) = g₁ :=
    congrArg CategoryTheory.End.of hγ₁
  have hg₂ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₂) = g₂ :=
    congrArg CategoryTheory.End.of hγ₂
  rw [← hg₁, ← hg₂] at h ⊢
  rw [loopToStandard_fromPath, loopToStandard_fromPath, mkQuotient_eq_iff, Subgroup.mem_bot,
    fromPath_mk_trans, fromPath_mk_symm] at h
  exact (inv_mul_eq_one.mp h).symm

/-- Preimage of a whisker basic open set under `loopToStandard x₀`: because `FundamentalGroup`
multiplies in reverse concatenation order (`[γ * δ] = [δ] * [γ]`), appending small loops `δ` in
`U` corresponds to left multiplication `d * g` with `d ∈ openLoopSubgroup U hx₀`. -/
theorem preimage_whiskerBasicOpen_loopToStandard {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g : FundamentalGroup X x₀) {U : Set X} (hx₀ : x₀ ∈ U) :
    loopToStandard x₀ ⁻¹' whiskerBasicOpen ⊥ (loopToStandard x₀ g) U =
      { k | ∃ d ∈ openLoopSubgroup U hx₀, k = d * g } := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
  have hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    congrArg CategoryTheory.End.of hγ
  rw [← hg, loopToStandard_fromPath]
  ext k
  obtain ⟨κ, hκ⟩ := Quotient.exists_rep k.toPath
  have hk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk κ) = k :=
    congrArg CategoryTheory.End.of hκ
  rw [← hk]
  simp only [mem_preimage, loopToStandard_fromPath, mem_whiskerBasicOpen_mkQuotient_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, δ, hδ, heq⟩
    have hy : x₀ = y := by
      simpa using congrArg (TauCeti.UniversalCover.subgroupQuotientProj x₀ (⊥ : Subgroup _)) heq
    subst hy
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ),
      fromPath_mem_openLoopSubgroup hx₀ hδ, ?_⟩
    rw [mkQuotient_eq_iff, Subgroup.mem_bot, fromPath_mk_trans, fromPath_mk_symm,
      fromPath_mk_trans] at heq
    exact (inv_mul_eq_one.mp heq).symm
  · rintro ⟨d, hd, heq⟩
    obtain ⟨δ, hδ, rfl⟩ := mem_openLoopSubgroup_iff.mp hd
    refine ⟨x₀, δ, hδ, ?_⟩
    rw [mkQuotient_eq_iff, Subgroup.mem_bot, fromPath_mk_trans, fromPath_mk_symm,
      fromPath_mk_trans, inv_mul_eq_one]
    exact heq.symm

/-- The quotient topology `π₁^{qtop}(X, x₀)` on `FundamentalGroup X x₀`, induced from the standard
construction `SubgroupQuotient x₀ ⊥` with its quotient topology `X̃^{top}`. -/
@[instance_reducible]
def qtopTopology {X : Type*} [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (FundamentalGroup X x₀) :=
  TopologicalSpace.induced (loopToStandard x₀) inferInstance

/-- Unfolding lemma for `qtopTopology`. -/
theorem qtopTopology_def {X : Type*} [TopologicalSpace X] (x₀ : X) :
    qtopTopology x₀ = TopologicalSpace.induced (loopToStandard x₀) inferInstance :=
  rfl

/-- The whisker topology `π₁^{wh}(X, x₀)` on `FundamentalGroup X x₀`, induced from
`whiskerTopology x₀ ⊥`. -/
@[instance_reducible]
def whiskerGroupTopology {X : Type*} [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (FundamentalGroup X x₀) :=
  TopologicalSpace.induced (loopToStandard x₀) (whiskerTopology x₀ ⊥)

/-- Unfolding lemma for `whiskerGroupTopology`. -/
theorem whiskerGroupTopology_def {X : Type*} [TopologicalSpace X] (x₀ : X) :
    whiskerGroupTopology x₀ =
      TopologicalSpace.induced (loopToStandard x₀) (whiskerTopology x₀ ⊥) :=
  rfl

/-- The lasso topology `π₁^l(X, x₀)` on `FundamentalGroup X x₀`, induced from
`lassoTopology x₀ ⊥`. -/
@[instance_reducible]
def lassoGroupTopology {X : Type*} [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (FundamentalGroup X x₀) :=
  TopologicalSpace.induced (loopToStandard x₀) (lassoTopology x₀ ⊥)

/-- Unfolding lemma for `lassoGroupTopology`. -/
theorem lassoGroupTopology_def {X : Type*} [TopologicalSpace X] (x₀ : X) :
    lassoGroupTopology x₀ =
      TopologicalSpace.induced (loopToStandard x₀) (lassoTopology x₀ ⊥) :=
  rfl

/-- Characterization of closed subgroups `H` in `π₁^{wh}(X, x₀)` via small-loop left translates
`d * g ∉ H` for `g ∉ H`. -/
theorem isClosed_whiskerGroupTopology_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsClosed[whiskerGroupTopology x₀] (H : Set (FundamentalGroup X x₀)) ↔
      ∀ g ∉ H, ∃ (U : Set X) (_ : IsOpen U) (hx₀ : x₀ ∈ U),
        ∀ d ∈ openLoopSubgroup U hx₀, d * g ∉ H := by
  rw [← @isOpen_compl_iff _ _ (whiskerGroupTopology x₀)]
  constructor
  · rintro ⟨T, hT, hpre⟩ g hg
    have hgT : loopToStandard x₀ g ∈ T := by
      have : g ∈ loopToStandard x₀ ⁻¹' T := by
        rw [hpre]
        exact hg
      exact this
    obtain ⟨U, hU, hx₀U, hsub⟩ := isOpen_whiskerTopology_iff.mp hT (loopToStandard x₀ g) hgT
    have hx₀ : x₀ ∈ U := by
      obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
      have hg' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
        congrArg CategoryTheory.End.of hγ
      rw [← hg', loopToStandard_fromPath, subgroupQuotientProj_mkQuotient] at hx₀U
      exact hx₀U
    refine ⟨U, hU, hx₀, fun d hd ↦ ?_⟩
    have hmem : d * g ∈ loopToStandard x₀ ⁻¹' whiskerBasicOpen ⊥ (loopToStandard x₀ g) U := by
      rw [preimage_whiskerBasicOpen_loopToStandard g hx₀]
      exact ⟨d, hd, rfl⟩
    have hcompl : d * g ∈ ((H : Set (FundamentalGroup X x₀))ᶜ) := by
      rw [← hpre]
      exact hsub hmem
    exact hcompl
  · intro h
    let T : Set (TauCeti.UniversalCover.SubgroupQuotient x₀ ⊥) :=
      ⋃ (g : FundamentalGroup X x₀) (_ : g ∉ H) (U : Set X) (_ : IsOpen U) (hx₀ : x₀ ∈ U)
        (_ : ∀ d ∈ openLoopSubgroup U hx₀, d * g ∉ H),
        whiskerBasicOpen ⊥ (loopToStandard x₀ g) U
    have hT_open : IsOpen[whiskerTopology x₀ ⊥] T := by
      dsimp only [T]
      apply @isOpen_iUnion _ _ (whiskerTopology x₀ ⊥)
      intro g
      apply @isOpen_iUnion _ _ (whiskerTopology x₀ ⊥)
      intro _
      apply @isOpen_iUnion _ _ (whiskerTopology x₀ ⊥)
      intro U
      apply @isOpen_iUnion _ _ (whiskerTopology x₀ ⊥)
      intro hU
      apply @isOpen_iUnion _ _ (whiskerTopology x₀ ⊥)
      intro hx₀
      apply @isOpen_iUnion _ _ (whiskerTopology x₀ ⊥)
      intro _
      refine isOpen_whiskerBasicOpen ⊥ (loopToStandard x₀ g) hU ?_
      obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
      have hg' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
        congrArg CategoryTheory.End.of hγ
      rw [← hg', loopToStandard_fromPath, subgroupQuotientProj_mkQuotient]
      exact hx₀
    refine ⟨T, hT_open, ?_⟩
    ext k
    simp only [T, preimage_iUnion, mem_iUnion, mem_compl_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨g, _, U, _, hx₀, hdisj, hk⟩
      rw [preimage_whiskerBasicOpen_loopToStandard g hx₀] at hk
      obtain ⟨d, hd, rfl⟩ := hk
      exact hdisj d hd
    · intro hk
      obtain ⟨U, hU, hx₀, hdisj⟩ := h k hk
      refine ⟨k, hk, U, hU, hx₀, hdisj, ?_⟩
      rw [preimage_whiskerBasicOpen_loopToStandard k hx₀]
      exact ⟨1, (openLoopSubgroup U hx₀).one_mem, (one_mul k).symm⟩

/-- Equivalent coset-disjointness form of `isClosed_whiskerGroupTopology_iff`: since both `H` and
`openLoopSubgroup U hx₀` are subgroups, `∀ d ∈ openLoopSubgroup U hx₀, d * g ∉ H` over all `g ∉ H`
is equivalent to `Disjoint (openLoopSubgroup U hx₀ : Set _) (g • (H : Set _))` over all `g ∉ H`. -/
theorem isClosed_whiskerGroupTopology_iff_disjoint_coset {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsClosed[whiskerGroupTopology x₀] (H : Set (FundamentalGroup X x₀)) ↔
      ∀ g ∉ H, ∃ (U : Set X) (_ : IsOpen U) (hx₀ : x₀ ∈ U),
        Disjoint (openLoopSubgroup U hx₀ : Set (FundamentalGroup X x₀))
          (g • (H : Set (FundamentalGroup X x₀))) := by
  rw [isClosed_whiskerGroupTopology_iff]
  constructor
  · intro h g hg
    obtain ⟨U, hU, hx₀, hdisj⟩ := h g hg
    refine ⟨U, hU, hx₀, disjoint_left.mpr fun d hd hcoset ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_smul_set.mp hcoset
    change g * k ∈ openLoopSubgroup U hx₀ at hd
    have hdinv : (g * k)⁻¹ ∈ openLoopSubgroup U hx₀ := (openLoopSubgroup U hx₀).inv_mem hd
    refine hdisj (g * k)⁻¹ hdinv ?_
    have heq : (g * k)⁻¹ * g = k⁻¹ := by group
    change (g * k)⁻¹ * g ∈ H
    rw [heq]
    exact H.inv_mem hk
  · intro h g hg
    obtain ⟨U, hU, hx₀, hdisj⟩ := h g hg
    refine ⟨U, hU, hx₀, fun d hd hmem ↦ ?_⟩
    have hdinv : d⁻¹ ∈ openLoopSubgroup U hx₀ := (openLoopSubgroup U hx₀).inv_mem hd
    refine disjoint_left.mp hdisj hdinv ?_
    rw [mem_smul_set]
    refine ⟨(d * g)⁻¹, H.inv_mem hmem, ?_⟩
    change g * (d * g)⁻¹ = d⁻¹
    group

end Papers.arxiv_2302_13746
