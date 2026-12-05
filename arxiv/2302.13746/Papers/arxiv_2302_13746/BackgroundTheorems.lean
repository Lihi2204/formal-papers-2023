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

public import Papers.arxiv_2302_13746.Defs
public import PaperLib.AlgebraicTopology.UniversalCover.WarsawCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Group
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Analysis.Convex.PathConnected

/-!
# Topologized Standard Construction and Locally Quasinormal Subgroups: Section 2 Background
Theorems and Generalized Covering Counterexamples

This module formalizes the Section 2 background characterizations and generalized covering
separation results for Zeynal Pashaei, Necat Gorentas, and Roghayeh Abdi,
*"Topologized standard construction and locally quasinormal subgroups"* (`arXiv:2302.13746v1`),
under standard Lean axioms, together with concrete counterexamples on `(Circle, 1)` documenting
the Peano domain requirement in the definition of generalized covering maps.

## Main declarations

* `Papers.arxiv_2302_13746.isOpenMap_whiskerProj`: openness of `whiskerProj x₀ H` when `X` is
  locally path-connected.
* `Papers.arxiv_2302_13746.range_mapOfEq_whiskerProj_of_hasUniquePathLifting`: recovery of
  `H = (p_H)_# π₁(X̃_H^{wh}, x̃_H)` from unique path lifting of `whiskerProj x₀ H`.
* `Papers.arxiv_2302_13746.isCoveringSubgroup_iff_exists_spanierSubgroup_le`: Spanier's covering
  subgroup characterization on Peano spaces.
* `Papers.arxiv_2302_13746.isSemicoveringSubgroup_iff_exists_pathSpanierSubgroup_le`: path-Spanier
  characterization of semicovering subgroups on locally path-connected (and hence Peano) spaces.
* `Papers.arxiv_2302_13746.isHomotopicallyPathHausdorffRel_of_isClosed_qtop`,
  `Papers.arxiv_2302_13746.isClosed_qtop_of_isHomotopicallyPathHausdorffRel`,
  `Papers.arxiv_2302_13746.isClosed_qtop_iff_isHomotopicallyPathHausdorffRel`: equivalence
  between closedness of `H` in `π₁^{qtop}(X, x₀)` and relative homotopical path-Hausdorffness.
* `Papers.arxiv_2302_13746.hasUniquePathLifting_whiskerProj_of_isHomotopicallyPathHausdorffRel`,
  `Papers.arxiv_2302_13746.hasUniquePathLifting_whiskerProj_of_isClosed_qtop`,
  `Papers.arxiv_2302_13746.isHomotopicallyHausdorffRel_of_hasUniquePathLifting_whiskerProj`,
  `Papers.arxiv_2302_13746.isGeneralizedCoveringMap_whiskerProj_iff_hasUniquePathLifting`,
  `Papers.arxiv_2302_13746.isHomotopicallyHausdorffRel_of_isGeneralizedCoveringMap_whiskerProj`,
  `isGeneralizedCoveringMap_whiskerProj_of_isHomotopicallyPathHausdorffRel`: unique path lifting,
  generalized covering characterization of `whiskerProj x₀ H`, and homotopy separation.
* `Papers.arxiv_2302_13746.UnrepairedIsGeneralizedCoveringMap`,
  `Papers.arxiv_2302_13746.isGeneralizedCoveringMap_whiskerProj_circle_bot`,
  `Papers.arxiv_2302_13746.not_unrepairedIsGeneralizedCoveringMap_circle_of_bool`,
  `Papers.arxiv_2302_13746.warsawCircle_quotient_no_lift_to_whiskerSpace`:
  positive verification and negative counterexamples on `(Circle, 1)` over `Bool` and
  `TauCeti.WarsawCircle`.

## Source correspondence

* Section 2 (`main.tex` lines 244–246, Theorem 2.1):
  `isCoveringSubgroup_iff_exists_spanierSubgroup_le`.
* Section 2 (`main.tex` lines 275–277, Theorem 2.4):
  `isSemicoveringSubgroup_iff_exists_pathSpanierSubgroup_le`.
* Section 2 (`main.tex` lines 309–311, Theorem 2.8):
  `hasUniquePathLifting_whiskerProj_of_isClosed_qtop`.
* Section 2 (`main.tex` lines 313–315, Theorem 2.9):
  `isHomotopicallyPathHausdorffRel_of_isClosed_qtop`,
  `isClosed_qtop_of_isHomotopicallyPathHausdorffRel`,
  `isClosed_qtop_iff_isHomotopicallyPathHausdorffRel`.
* Section 2 (`main.tex` lines 319–326, Proposition 2.10):
  `isGeneralizedCoveringMap_whiskerProj_iff_hasUniquePathLifting`,
  `isHomotopicallyHausdorffRel_of_isGeneralizedCoveringMap_whiskerProj`,
  `isGeneralizedCoveringMap_whiskerProj_of_isHomotopicallyPathHausdorffRel`.

## Formalization Notes

* In Definition 2.5 (`main.tex` lines 281–286, `arXiv:2302.13746v1`), item 2 quantifies over an
  unrestricted pointed map `g : (Z, z) → (X, x)` without requiring the test domain `Z` to be a
  Peano space (connected and locally path-connected, as required in Brazas, *Generalized covering
  space theories*, Definition 5.1). On the Peano space `(Circle, 1)` with trivial subgroup `⊥`,
  `whiskerProj (1 : Circle) ⊥` satisfies the repaired `IsGeneralizedCoveringMap`
  (`isGeneralizedCoveringMap_whiskerProj_circle_bot`), whereas lifting uniqueness fails over
  disconnected `Bool` (`not_unrepairedIsGeneralizedCoveringMap_circle_of_bool`) and continuous
  lifting fails over connected non-locally-path-connected `TauCeti.WarsawCircle`
  (`warsawCircle_quotient_no_lift_to_whiskerSpace`).
-/

public section
noncomputable section

open scoped Pointwise unitInterval
open Bundle Function Set Filter Topology TauCeti

namespace Papers.arxiv_2302_13746

universe u v

/-! ### Foundational properties of `whiskerProj` and path lifting -/

/-- When `X` is locally path-connected, the endpoint projection `whiskerProj x₀ H` is an open
map. -/
theorem isOpenMap_whiskerProj {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : IsOpenMap (whiskerProj x₀ H) := by
  intro S hS; rw [isOpen_iff_forall_mem_open]; rintro y ⟨e, heS, rfl⟩
  obtain ⟨U, hU_open, heU, hUS⟩ := isOpen_whiskerSpace_iff.mp hS e heS
  let x : X := TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient
  refine ⟨pathComponentIn U x, ?_, hU_open.pathComponentIn _, mem_pathComponentIn_self heU⟩
  intro z ⟨δ, hδ⟩
  obtain ⟨α, hα⟩ := exists_rep_mkQuotient H e.toQuotient
  refine ⟨whiskerMkQuotient H (α.trans δ), hUS ?_, whiskerProj_mkQuotient H (α.trans δ)⟩
  have hset : whiskerBasicOpen H e.toQuotient U = whiskerBasicOpen H (mkQuotient H α) U :=
    congrFun (congrArg (whiskerBasicOpen H) hα) U
  rw [whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient, hset,
    mem_whiskerBasicOpen_mkQuotient_iff]
  exact ⟨z, δ, hδ, rfl⟩

private theorem surjOn_whiskerProj_whiskerBasicNhds {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (e : WhiskerSpace x₀ H) {W : Set X}
    (hW : IsPathConnected W) (he : whiskerProj x₀ H e ∈ W) :
    Set.SurjOn (whiskerProj x₀ H) (whiskerBasicNhds H e W) W := by
  intro y hy
  let x : X := TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient
  obtain ⟨δ, hδ⟩ := hW.joinedIn x he y hy
  obtain ⟨α, hα⟩ := exists_rep_mkQuotient H e.toQuotient
  refine ⟨whiskerMkQuotient H (α.trans δ), ?_, whiskerProj_mkQuotient H (α.trans δ)⟩
  have hset : whiskerBasicOpen H e.toQuotient W = whiskerBasicOpen H (mkQuotient H α) W :=
    congrFun (congrArg (whiskerBasicOpen H) hα) W
  rw [whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient, hset,
    mem_whiskerBasicOpen_mkQuotient_iff]
  exact ⟨y, δ, hδ, rfl⟩

private theorem injOn_whiskerProj_whiskerBasicNhds_of_pathLoopSubgroup_le {X : Type*}
    [TopologicalSpace X] {x₀ x : X} {H : Subgroup (FundamentalGroup X x₀)} (α : Path x₀ x)
    {W : Set X} (hx : x ∈ W) (hle : pathLoopSubgroup α W hx ≤ H) :
    Set.InjOn (whiskerProj x₀ H) (whiskerBasicNhds H (whiskerMkQuotient H α) W) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient,
    mem_whiskerBasicOpen_mkQuotient_iff] at hr₁ hr₂
  obtain ⟨y₁, δ₁, hδ₁, hr₁_eq⟩ := hr₁; obtain ⟨y₂, δ₂, hδ₂, hr₂_eq⟩ := hr₂
  have hy₁ : whiskerProj x₀ H r₁ = y₁ := by
    rw [whiskerProj_apply, hr₁_eq, subgroupQuotientProj_mkQuotient]
  have hy₂ : whiskerProj x₀ H r₂ = y₂ := by
    rw [whiskerProj_apply, hr₂_eq, subgroupQuotientProj_mkQuotient]
  subst hy₁; rcases heq.trans hy₂ with rfl
  apply WhiskerSpace.ext; rw [hr₁_eq, hr₂_eq, mkQuotient_eq_iff]
  have hmem : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((α.trans (δ₁.trans δ₂.symm)).trans α.symm)) ∈
      pathLoopSubgroup α W hx := by
    rw [mem_pathLoopSubgroup_iff]; refine ⟨δ₁.trans δ₂.symm, fun t ↦ ?_, rfl⟩
    simp only [Path.trans_apply, Path.symm_apply]; split_ifs <;> [exact hδ₁ _; exact hδ₂ _]
  have hhom : Path.Homotopic.Quotient.mk ((α.trans δ₁).trans (α.trans δ₂).symm) =
      Path.Homotopic.Quotient.mk ((α.trans (δ₁.trans δ₂.symm)).trans α.symm) := by
    simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [hhom]; exact hle hmem

private theorem whiskerBasicNhds_eq_of_mem {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {e r : WhiskerSpace x₀ H} {U : Set X}
    (hr : r ∈ whiskerBasicNhds H e U) : whiskerBasicNhds H r U = whiskerBasicNhds H e U := by
  rw [whiskerBasicNhds_def, whiskerBasicNhds_def, whiskerBasicOpen_eq_of_mem hr]

private theorem whiskerMkQuotient_trans_subpath_zero {X : Type*} [TopologicalSpace X]
    {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) (δ : Path x y) :
    whiskerMkQuotient H (α.trans ((δ.subpath 0 0).cast δ.source.symm rfl)) =
      whiskerMkQuotient H α := by
  apply WhiskerSpace.ext; simp only [whiskerMkQuotient_toQuotient]
  rw [← mkQuotient_cast H (α.trans ((δ.subpath 0 0).cast δ.source.symm rfl)) δ.source.symm]
  refine mkQuotient_eq_of_homotopic H ?_
  have h0 : (α.trans ((δ.subpath 0 0).cast δ.source.symm rfl)).cast rfl δ.source.symm =
      α.trans (Path.refl x) := by ext s; simp [Path.trans_apply, Path.subpath_self]
  exact h0 ▸ Path.Homotopic.trans_refl α

private theorem continuous_whiskerMkQuotient_trans_subpath {X : Type*} [TopologicalSpace X]
    {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) (δ : Path x y) :
    Continuous (fun t : I ↦
      whiskerMkQuotient H (α.trans ((δ.subpath 0 t).cast δ.source.symm rfl))) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [ContinuousAt, tendsto_def]; intro S hS
  obtain ⟨W, hWS, hW_open, ht₀W⟩ := mem_nhds_iff.mp hS
  obtain ⟨U, hU_open, ht₀U, hUW⟩ := isOpen_whiskerSpace_iff.mp hW_open _ ht₀W
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hU_open.preimage δ.continuous).mem_nhds (by simpa using ht₀U))
  refine mem_of_superset (Metric.ball_mem_nhds t₀ hε) fun t ht ↦ hWS (hUW ?_)
  rw [whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient,
    whiskerMkQuotient_toQuotient, mem_whiskerBasicOpen_mkQuotient_iff]
  refine ⟨δ t, δ.subpath t₀ t, fun s ↦ hball ?_, ?_⟩
  · change ((Icc.convexComb t₀ t s : I) : ℝ) ∈ Metric.ball (t₀ : ℝ) ε
    rw [Icc.coe_convexComb, Metric.mem_ball, Real.dist_eq]
    have hlt : |(t : ℝ) - t₀| < ε := ht
    have hdiff : ((1 - (s : ℝ)) * t₀ + s * t) - t₀ = s * (t - t₀) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg s.2.1]; nlinarith [s.2.2, abs_nonneg ((t : ℝ) - t₀)]
  · have hsub : (((δ.subpath 0 t₀).cast δ.source.symm rfl).trans (δ.subpath t₀ t)).Homotopic
        ((δ.subpath 0 t).cast δ.source.symm rfl) :=
      (Path.Homotopic.subpath_trans_subpath δ 0 t₀ t).pathCast δ.source.symm rfl
    exact (mkQuotient_eq_of_homotopic H
      ((Path.Homotopic.trans_assoc α _ _).trans ((Path.Homotopic.refl α).hcomp hsub))).symm

private theorem hasUniquePathLifting_whiskerProj_of_basepoint {X : Type*} [TopologicalSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hbase : ∀ ⦃γ : C(I, X)⦄, γ 0 = x₀ → ∀ ⦃γ₁ γ₂ : C(I, WhiskerSpace x₀ H)⦄,
      γ₁ 0 = whiskerBasepoint x₀ H → γ₂ 0 = whiskerBasepoint x₀ H →
      whiskerProj x₀ H ∘ γ₁ = γ → whiskerProj x₀ H ∘ γ₂ = γ → γ₁ = γ₂) :
    HasUniquePathLifting (whiskerProj x₀ H) := by
  rw [hasUniquePathLifting_iff]; intro e γ hγ0 γ₁ γ₂ hγ₁0 hγ₂0 hp₁ hp₂
  obtain ⟨α, hα⟩ := exists_rep_mkQuotient H e.toQuotient
  have he_eq : e = whiskerMkQuotient H α := WhiskerSpace.ext hα
  let x : X := TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient
  let γ_path : Path x (γ 1) := ⟨γ, hγ0, rfl⟩
  let p₁ : Path (whiskerMkQuotient H α) (γ₁ 1) := ⟨γ₁, hγ₁0.trans he_eq, rfl⟩
  let p₂ : Path (whiskerMkQuotient H α) (γ₂ 1) := ⟨γ₂, hγ₂0.trans he_eq, rfl⟩
  let Γ₁ : Path (whiskerBasepoint x₀ H) (γ₁ 1) := (standardPathLift H α).trans p₁
  let Γ₂ : Path (whiskerBasepoint x₀ H) (γ₂ 1) := (standardPathLift H α).trans p₂
  have hproj₁ : whiskerProj x₀ H ∘ Γ₁.toContinuousMap = (α.trans γ_path).toContinuousMap := by
    ext s; change whiskerProj x₀ H ((standardPathLift H α).trans p₁ s) = (α.trans γ_path) s
    simp only [Path.trans_apply]
    split_ifs <;> [exact whiskerProj_standardPathLift H α _; exact congr_fun hp₁ _]
  have hproj₂ : whiskerProj x₀ H ∘ Γ₂.toContinuousMap = (α.trans γ_path).toContinuousMap := by
    ext s; change whiskerProj x₀ H ((standardPathLift H α).trans p₂ s) = (α.trans γ_path) s
    simp only [Path.trans_apply]
    split_ifs <;> [exact whiskerProj_standardPathLift H α _; exact congr_fun hp₂ _]
  have hΓ_eq : Γ₁.toContinuousMap = Γ₂.toContinuousMap :=
    hbase (α.trans γ_path).source Γ₁.source Γ₂.source hproj₁ hproj₂
  apply ContinuousMap.ext; intro u
  let s : I := ⟨(1 + (u : ℝ)) / 2, ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩
  have hs : (u : ℝ) = 2 * (s : ℝ) - 1 := by change (u : ℝ) = 2 * ((1 + (u : ℝ)) / 2) - 1; ring
  have h1 : Γ₁ s = γ₁ u := Path.trans_apply_of_eq_two_mul_sub_one (standardPathLift H α) p₁ u hs
  have h2 : Γ₂ s = γ₂ u := Path.trans_apply_of_eq_two_mul_sub_one (standardPathLift H α) p₂ u hs
  exact h1.symm.trans ((DFunLike.congr_fun hΓ_eq s).trans h2)

/-- Whenever `whiskerProj x₀ H` has unique path lifting, the image of `π₁(WhiskerSpace x₀ H, x̃_H)`
under `whiskerProj x₀ H` equals `H`. -/
theorem range_mapOfEq_whiskerProj_of_hasUniquePathLifting {X : Type*} [TopologicalSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hupl : HasUniquePathLifting (whiskerProj x₀ H)) :
    (FundamentalGroup.mapOfEq (whiskerProj x₀ H) (whiskerProj_basepoint x₀ H)).range = H := by
  apply le_antisymm
  · rintro g ⟨k, rfl⟩
    let Γ : Path (whiskerBasepoint x₀ H) (whiskerBasepoint x₀ H) := Quotient.out k.toPath
    have hk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ) = k :=
      FundamentalGroup.fromPath_mk_out k
    let γ : Path x₀ x₀ := (Γ.map (whiskerProj x₀ H).continuous).cast
      (whiskerProj_basepoint x₀ H).symm (whiskerProj_basepoint x₀ H).symm
    have hmap : FundamentalGroup.mapOfEq (whiskerProj x₀ H) (whiskerProj_basepoint x₀ H) k =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
      rw [← hk, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
    rw [hmap]
    have heq1 : Γ 1 = standardPathLift H γ 1 :=
      hupl.path_eq (whiskerProj x₀ H).continuous Γ (standardPathLift H γ)
        (fun t ↦ (whiskerProj_standardPathLift H γ t).symm) 1
    rw [Γ.target, (standardPathLift H γ).target, ← whiskerMkQuotient_refl H] at heq1
    have hmem := (whiskerMkQuotient_eq_iff H).mp heq1.symm
    have hhom : Path.Homotopic.Quotient.mk (γ.trans (Path.refl x₀).symm) =
        Path.Homotopic.Quotient.mk γ := by
      rw [Path.refl_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
    rwa [hhom] at hmem
  · intro g hg
    let γ : Path x₀ x₀ := Quotient.out g.toPath
    have hg_mk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
      FundamentalGroup.fromPath_mk_out g
    have hmk_eq : whiskerMkQuotient H γ = whiskerBasepoint x₀ H := by
      rw [← whiskerMkQuotient_refl H, whiskerMkQuotient_eq_iff, Path.refl_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl, hg_mk]; exact hg
    let Γ : Path (whiskerBasepoint x₀ H) (whiskerBasepoint x₀ H) :=
      (standardPathLift H γ).cast rfl hmk_eq.symm
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    have hpath : ((Γ.map (whiskerProj x₀ H).continuous).cast
        (whiskerProj_basepoint x₀ H).symm (whiskerProj_basepoint x₀ H).symm) = γ := by
      ext t; exact whiskerProj_standardPathLift H γ t
    exact hpath ▸ hg_mk

/-! ### Covering subgroups and Spanier subgroups -/

private structure WhiskerFiberIdx {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (x : X) where
  val : WhiskerSpace x₀ H
  prop : whiskerProj x₀ H val = x

private instance instTopologicalSpaceWhiskerFiberIdx {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (x : X) :
    TopologicalSpace (WhiskerFiberIdx x₀ H x) := ⊥

private instance instDiscreteTopologyWhiskerFiberIdx {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (x : X) :
    DiscreteTopology (WhiskerFiberIdx x₀ H x) := ⟨rfl⟩

private theorem isCoveringMap_whiskerProj_of_spanierSubgroup_le {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {𝒰 : Set (Set X)} (h𝒰 : IsOpenCover 𝒰)
    (hspan : spanierSubgroup 𝒰 x₀ ≤ H) : IsCoveringMap (whiskerProj x₀ H) := by
  rcases h𝒰 with ⟨hopen, hcov_univ⟩
  have _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have _ : Nonempty (X → WhiskerSpace x₀ H) := ⟨fun _ ↦ whiskerBasepoint x₀ H⟩
  have hopen_map : IsOpenMap (whiskerProj x₀ H) := isOpenMap_whiskerProj x₀ H
  have htriv : ∀ x : X,
      ∃ t : Trivialization (WhiskerFiberIdx x₀ H x) (whiskerProj x₀ H), x ∈ t.baseSet := by
    intro x
    obtain ⟨U₀, hU₀_mem, hxU₀⟩ := mem_sUnion.mp (hcov_univ ▸ mem_univ x)
    let V : Set X := pathComponentIn U₀ x
    have hV_open : IsOpen V := (hopen U₀ hU₀_mem).pathComponentIn x
    have hxV : x ∈ V := mem_pathComponentIn_self hxU₀
    have hV_pc : IsPathConnected V := isPathConnected_pathComponentIn hxU₀
    have hVU₀ : V ⊆ U₀ := pathComponentIn_subset
    have _ : Nonempty (WhiskerFiberIdx x₀ H x) :=
      ⟨⟨whiskerMkQuotient H (PathConnectedSpace.somePath x₀ x), whiskerProj_mkQuotient H _⟩⟩
    let sheet : WhiskerFiberIdx x₀ H x → Set (WhiskerSpace x₀ H) :=
      fun i ↦ whiskerBasicNhds H i.val V
    have hiV : ∀ i : WhiskerFiberIdx x₀ H x,
        TauCeti.UniversalCover.subgroupQuotientProj x₀ H i.val.toQuotient ∈ V := fun i ↦ by
      have hp : TauCeti.UniversalCover.subgroupQuotientProj x₀ H i.val.toQuotient = x := i.prop
      exact hp.symm ▸ hxV
    have hsheet_open : ∀ i, IsOpen (sheet i) :=
      fun i ↦ isOpen_whiskerBasicNhds H i.val hV_open (hiV i)
    have hsheet_surj : ∀ i, (sheet i).SurjOn (whiskerProj x₀ H) V :=
      fun i ↦ surjOn_whiskerProj_whiskerBasicNhds H i.val hV_pc (hiV i)
    have hsheet_inj : ∀ i, (sheet i).InjOn (whiskerProj x₀ H) := by
      intro i
      obtain ⟨α, hα⟩ := exists_rep_mkQuotient H i.val.toQuotient
      have hset : sheet i = whiskerBasicNhds H (whiskerMkQuotient H α) V :=
        congrFun (congrArg (whiskerBasicNhds H) (WhiskerSpace.ext hα)) V
      rw [hset]
      refine injOn_whiskerProj_whiskerBasicNhds_of_pathLoopSubgroup_le α (hiV i) ?_
      exact (pathLoopSubgroup_mono α hVU₀ (hiV i)).trans
        ((pathLoopSubgroup_le_spanierSubgroup hU₀_mem α (hVU₀ (hiV i))).trans hspan)
    have hopen_iff : ∀ i {W : Set X}, W ⊆ V →
        (IsOpen W ↔ IsOpen (whiskerProj x₀ H ⁻¹' W ∩ sheet i)) := by
      intro i W hWV
      refine ⟨fun hW ↦ (hW.preimage (whiskerProj x₀ H).continuous).inter (hsheet_open i),
        fun hW_pre ↦ ?_⟩
      have himg : whiskerProj x₀ H '' (whiskerProj x₀ H ⁻¹' W ∩ sheet i) = W := by
        ext w; constructor
        · rintro ⟨_, ⟨heW, -⟩, rfl⟩; exact heW
        · intro hwW
          obtain ⟨e, he_sheet, he_proj⟩ := hsheet_surj i (hWV hwW)
          exact ⟨e, ⟨by simpa [mem_preimage, he_proj] using hwW, he_sheet⟩, he_proj⟩
      exact himg ▸ hopen_map _ hW_pre
    have hdisj : Pairwise (Disjoint on sheet) := by
      intro i j hij; rw [Function.onFun, disjoint_left]; intro r hr_i hr_j; apply hij
      have hi_in_j : i.val ∈ sheet j := by
        dsimp only [sheet] at hr_i hr_j ⊢
        rw [(whiskerBasicNhds_eq_of_mem hr_j).symm, ← (whiskerBasicNhds_eq_of_mem hr_i).symm]
        exact mem_whiskerBasicOpen_self (hiV i)
      have hj_in_j : j.val ∈ sheet j := mem_whiskerBasicOpen_self (hiV j)
      have hval : i.val = j.val := hsheet_inj j hi_in_j hj_in_j (i.prop.trans j.prop.symm)
      cases i; cases j; congr
    have hexh : whiskerProj x₀ H ⁻¹' V ⊆ ⋃ i, sheet i := by
      intro r hrV
      let yr : X := TauCeti.UniversalCover.subgroupQuotientProj x₀ H r.toQuotient
      obtain ⟨δ, hδ⟩ := hV_pc.joinedIn yr hrV x hxV
      obtain ⟨α, hα⟩ := exists_rep_mkQuotient H r.toQuotient
      rw [mem_iUnion]
      refine ⟨⟨whiskerMkQuotient H (α.trans δ), whiskerProj_mkQuotient H (α.trans δ)⟩, ?_⟩
      dsimp only [sheet]
      rw [whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient,
        mem_whiskerBasicOpen_mkQuotient_iff]
      refine ⟨_, δ.symm, fun t ↦ by rw [Path.symm_apply]; exact hδ _, ?_⟩
      refine hα.trans ?_; rw [mkQuotient_eq_iff]
      have hhom : Path.Homotopic.Quotient.mk (α.trans ((α.trans δ).trans δ.symm).symm) =
          Path.Homotopic.Quotient.refl x₀ := by
        simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm]
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk δ),
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
          Path.Homotopic.Quotient.trans_symm]
      rw [hhom, fromPath_refl]; exact H.one_mem
    exact ⟨hV_open.trivializationDiscrete sheet V hopen_iff hsheet_inj hsheet_surj hdisj hexh, hxV⟩
  choose t ht using htriv
  exact IsCoveringMap.mk (whiskerProj x₀ H) (WhiskerFiberIdx x₀ H) t ht

/-- On a Peano space `X`, a subgroup `H ≤ π₁(X, x₀)` is a covering subgroup if and only if there
exists an open cover `𝒰` of `X` whose Spanier subgroup `π(𝒰, x₀)` is contained in `H`. -/
theorem isCoveringSubgroup_iff_exists_spanierSubgroup_le {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsCoveringSubgroup H ↔ ∃ 𝒰 : Set (Set X), IsOpenCover 𝒰 ∧ spanierSubgroup 𝒰 x₀ ≤ H := by
  rw [isCoveringSubgroup_iff]; constructor
  · rintro ⟨E, instE, e₀, p, hp, hcov, hrange⟩
    choose _ U hxU hU_open _ Φ hΦ using fun z : X ↦ hcov z
    refine ⟨Set.range U, ⟨fun _ ⟨z, h⟩ ↦ h ▸ hU_open z, ?_⟩, ?_⟩
    · rw [sUnion_eq_univ_iff]; exact fun z ↦ ⟨U z, ⟨z, rfl⟩, hxU z⟩
    · rw [spanierSubgroup_le_iff]; rintro W ⟨z, rfl⟩ x hx α g hg
      obtain ⟨β, hβ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hg
      let αl_map := hcov.liftPath α.toContinuousMap e₀ (α.source.trans hp.symm)
      let e₁ : E := αl_map 1
      have hp_e₁ : p e₁ = x :=
        (congr_fun (hcov.liftPath_lifts α.toContinuousMap e₀ (α.source.trans hp.symm)) 1).trans
          α.target
      let αl : Path e₀ e₁ :=
        ⟨αl_map, hcov.liftPath_zero α.toContinuousMap e₀ (α.source.trans hp.symm), rfl⟩
      let e₁_sub : ↥(p ⁻¹' U z) := ⟨e₁, by simp [hp_e₁, hx]⟩
      let s₀ := (Φ z e₁_sub).2
      have he₁_fst : (Φ z e₁_sub).1 = ⟨x, hx⟩ := Subtype.ext ((hΦ z e₁_sub).trans hp_e₁)
      let βl : Path e₁ e₁ :=
        { toFun := fun t ↦ ((Φ z).symm (⟨β t, hβ t⟩, s₀)).1
          continuous_toFun := continuous_subtype_val.comp
            ((Φ z).symm.continuous.comp ((β.continuous.subtype_mk hβ).prodMk continuous_const))
          source' := by
            have h0 : (⟨β 0, hβ 0⟩ : U z) = (Φ z e₁_sub).1 := he₁_fst ▸ Subtype.ext β.source
            change ((Φ z).symm (⟨β 0, hβ 0⟩, s₀)).1 = e₁_sub.1
            rw [h0, Prod.mk.eta, (Φ z).symm_apply_apply]
          target' := by
            have h1 : (⟨β 1, hβ 1⟩ : U z) = (Φ z e₁_sub).1 := he₁_fst ▸ Subtype.ext β.target
            change ((Φ z).symm (⟨β 1, hβ 1⟩, s₀)).1 = e₁_sub.1
            rw [h1, Prod.mk.eta, (Φ z).symm_apply_apply] }
      have hβl_proj : ∀ u : I, p (βl u) = β u := fun u ↦ by
        have hproj := hΦ z ((Φ z).symm (⟨β u, hβ u⟩, s₀))
        rw [(Φ z).apply_symm_apply] at hproj; exact hproj.symm
      let L : Path e₀ e₀ := (αl.trans βl).trans αl.symm
      rw [← hrange]; refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L), ?_⟩
      rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      have hL_proj : ((L.map p.continuous).cast hp.symm hp.symm) = (α.trans β).trans α.symm := by
        ext t; change p (((αl.trans βl).trans αl.symm) t) = ((α.trans β).trans α.symm) t
        simp only [Path.trans_apply, Path.symm_apply]; split_ifs
        · exact congr_fun (hcov.liftPath_lifts α.toContinuousMap e₀ (α.source.trans hp.symm)) _
        · exact hβl_proj _
        · exact congr_fun (hcov.liftPath_lifts α.toContinuousMap e₀ (α.source.trans hp.symm)) _
      rw [hL_proj]
  · rintro ⟨𝒰, h𝒰, hspan⟩
    have hcov_whisker := isCoveringMap_whiskerProj_of_spanierSubgroup_le h𝒰 hspan
    have hupl : HasUniquePathLifting (whiskerProj x₀ H) := by
      rw [hasUniquePathLifting_iff]; intro e γ _ γ₁ γ₂ h₁ h₂ hp₁ hp₂
      exact DFunLike.coe_injective <|
        hcov_whisker.eq_of_comp_eq γ₁.continuous γ₂.continuous (hp₁.trans hp₂.symm) 0
          (h₁.trans h₂.symm)
    exact ⟨WhiskerSpace x₀ H, inferInstance, whiskerBasepoint x₀ H, whiskerProj x₀ H,
      whiskerProj_basepoint x₀ H, hcov_whisker,
      range_mapOfEq_whiskerProj_of_hasUniquePathLifting hupl⟩

/-! ### Semicovering subgroups and path-Spanier subgroups -/

private theorem pathLoopSubgroup_ofPath_le_of_pathSpanierSubgroup_le {X : Type*}
    [TopologicalSpace X] {x₀ x : X} {H : Subgroup (FundamentalGroup X x₀)}
    {V : BasedPath x₀ → Set X} (hV : IsPathOpenCover V) (hspan : pathSpanierSubgroup V ≤ H)
    (α : Path x₀ x) (hx : x ∈ V (BasedPath.ofPath α)) :
    pathLoopSubgroup α (V (BasedPath.ofPath α)) hx ≤ H := by
  intro g hg
  obtain ⟨β, hβ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hg
  apply (pathLoopSubgroup_le_pathSpanierSubgroup (BasedPath.ofPath α)
    (hV (BasedPath.ofPath α)).2).trans hspan
  rw [mem_pathLoopSubgroup_iff]
  have hend : (BasedPath.ofPath α).endpoint = x := BasedPath.endpoint_ofPath α
  refine ⟨β.cast hend hend, hβ, ?_⟩
  apply congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr ?_)
  apply Path.Homotopic.Quotient.exact; congr 1

/-- On a locally path-connected (in particular, Peano) space `X`, a subgroup `H ≤ π₁(X, x₀)` is a
semicovering subgroup if and only if there exists a path open cover `V` of `X` whose path-Spanier
subgroup `π̃(V, x₀)` is contained in `H`. -/
theorem isSemicoveringSubgroup_iff_exists_pathSpanierSubgroup_le {X : Type u}
    [TopologicalSpace X] [LocallyPathConnectedSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsSemicoveringSubgroup H ↔
      ∃ V : BasedPath x₀ → Set X, IsPathOpenCover V ∧ pathSpanierSubgroup V ≤ H := by
  rw [isSemicoveringSubgroup_iff]
  constructor
  · rintro ⟨E, instE, e₀, p, hp, hsemi, hrange⟩
    rw [isSemicoveringMap_iff] at hsemi
    rcases hsemi with ⟨hlh, hpath, -, -⟩
    choose αl hαl_zero hαl_proj using fun α : BasedPath x₀ ↦ hpath α.toPath hp
    choose φ hφ_mem hφ_eq using fun α : BasedPath x₀ ↦ hlh (αl α 1)
    let V : BasedPath x₀ → Set X := fun α ↦ (φ α).target
    have hend_eq : ∀ α : BasedPath x₀, φ α (αl α 1) = BasedPath.endpoint α :=
      fun α ↦ (congr_fun (hφ_eq α).symm (αl α 1)).trans (congr_fun (hαl_proj α) 1)
    refine ⟨V, fun α ↦ ⟨(φ α).open_target, hend_eq α ▸ (φ α).map_source (hφ_mem α)⟩, ?_⟩
    rw [pathSpanierSubgroup_le_iff]; intro α hx g hg
    obtain ⟨β, hβ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hg
    let αl_path : Path e₀ (αl α 1) := ⟨αl α, hαl_zero α, rfl⟩
    let βl : Path (αl α 1) (αl α 1) :=
      { toFun := fun t ↦ (φ α).symm (β t)
        continuous_toFun := (φ α).continuousOn_invFun.comp_continuous β.continuous hβ
        source' := by rw [β.source, ← hend_eq α, (φ α).left_inv (hφ_mem α)]
        target' := by rw [β.target, ← hend_eq α, (φ α).left_inv (hφ_mem α)] }
    let L : Path e₀ e₀ := (αl_path.trans βl).trans αl_path.symm
    rw [← hrange]; refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    have hL_proj : ((L.map p.continuous).cast hp.symm hp.symm) =
        (α.toPath.trans β).trans α.toPath.symm := by
      ext t; change p (((αl_path.trans βl).trans αl_path.symm) t) =
        ((α.toPath.trans β).trans α.toPath.symm) t
      simp only [Path.trans_apply, Path.symm_apply]; split_ifs
      · exact congr_fun (hαl_proj α) _
      · change p ((φ α).symm (β _)) = β _; rw [hφ_eq α]; exact (φ α).right_inv (hβ _)
      · exact congr_fun (hαl_proj α) _
    rw [hL_proj]
  · rintro ⟨V, hV, hspan⟩
    have hopen_map : IsOpenMap (whiskerProj x₀ H) := isOpenMap_whiskerProj x₀ H
    have hlh : IsLocalHomeomorph (whiskerProj x₀ H) := by
      rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]; intro e
      obtain ⟨α, hα⟩ := exists_rep_mkQuotient H e.toQuotient
      have he_eq : e = whiskerMkQuotient H α := WhiskerSpace.ext hα
      let x : X := TauCeti.UniversalCover.subgroupQuotientProj x₀ H e.toQuotient
      have hxV : x ∈ V (BasedPath.ofPath α) := by simpa [x] using (hV (BasedPath.ofPath α)).2
      let S : Set (WhiskerSpace x₀ H) := whiskerBasicNhds H e (V (BasedPath.ofPath α))
      have hS_open : IsOpen S := isOpen_whiskerBasicNhds H e (hV (BasedPath.ofPath α)).1 hxV
      have hS_eq : S = whiskerBasicNhds H (whiskerMkQuotient H α) (V (BasedPath.ofPath α)) :=
        congrFun (congrArg (whiskerBasicNhds H) he_eq) _
      have hinj : Set.InjOn (whiskerProj x₀ H) S := by
        rw [hS_eq]; exact injOn_whiskerProj_whiskerBasicNhds_of_pathLoopSubgroup_le α hxV
          (pathLoopSubgroup_ofPath_le_of_pathSpanierSubgroup_le hV hspan α hxV)
      refine ⟨S, hS_open.mem_nhds (mem_whiskerBasicOpen_self hxV),
        isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
          ⟨(whiskerProj x₀ H).continuous.comp continuous_subtype_val,
            Set.injOn_iff_injective.mp hinj, hopen_map.comp hS_open.isOpenMap_subtype_val⟩⟩
    have hsep : IsSeparatedMap (whiskerProj x₀ H) := by
      intro e₁ e₂ hp_eq hne
      obtain ⟨α₁, hα₁⟩ := exists_rep_mkQuotient H e₁.toQuotient
      obtain ⟨α₂, hα₂⟩ := exists_rep_mkQuotient H e₂.toQuotient
      have he₁_eq : e₁ = whiskerMkQuotient H α₁ := WhiskerSpace.ext hα₁
      let x : X := TauCeti.UniversalCover.subgroupQuotientProj x₀ H e₁.toQuotient
      have hx_eq : TauCeti.UniversalCover.subgroupQuotientProj x₀ H e₂.toQuotient = x :=
        hp_eq.symm
      let U : Set X := V (BasedPath.ofPath α₁)
      have hxU : x ∈ U := by simpa [U, x] using (hV (BasedPath.ofPath α₁)).2
      refine ⟨whiskerBasicNhds H e₁ U, whiskerBasicNhds H e₂ U,
        isOpen_whiskerBasicNhds H e₁ (hV (BasedPath.ofPath α₁)).1 hxU,
        isOpen_whiskerBasicNhds H e₂ (hV (BasedPath.ofPath α₁)).1 (hx_eq ▸ hxU),
        mem_whiskerBasicOpen_self hxU, mem_whiskerBasicOpen_self (hx_eq ▸ hxU), ?_⟩
      rw [disjoint_left]; intro r hr₁ hr₂; apply hne
      rw [whiskerBasicNhds_def, mem_preimage, hα₁, mem_whiskerBasicOpen_mkQuotient_iff] at hr₁
      rw [whiskerBasicNhds_def, mem_preimage, hα₂, mem_whiskerBasicOpen_mkQuotient_iff] at hr₂
      obtain ⟨y₁, δ₁, hδ₁, hr₁_eq⟩ := hr₁; obtain ⟨y₂, δ₂, hδ₂, hr₂_eq⟩ := hr₂
      have hy₁ : TauCeti.UniversalCover.subgroupQuotientProj x₀ H r.toQuotient = y₁ := by
        rw [hr₁_eq, subgroupQuotientProj_mkQuotient]
      have hy₂ : TauCeti.UniversalCover.subgroupQuotientProj x₀ H r.toQuotient = y₂ := by
        rw [hr₂_eq, subgroupQuotientProj_mkQuotient]
      rcases hy₁ with rfl; rcases hy₂.symm with rfl
      let α₂' : Path x₀ x := α₂.cast rfl hx_eq.symm
      have he₂_eq' : e₂ = whiskerMkQuotient H α₂' :=
        WhiskerSpace.ext (hα₂.trans (mkQuotient_cast H α₂ hx_eq.symm).symm)
      rw [he₁_eq, he₂_eq', whiskerMkQuotient_eq_iff]
      let δ₂' : Path x _ := δ₂.cast hx_eq.symm rfl
      have hr₂_eq' : r.toQuotient = mkQuotient H (α₂'.trans δ₂') := by
        refine hr₂_eq.trans ?_; congr 1
      have hH_prod : FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((α₁.trans δ₁).trans (α₂'.trans δ₂').symm)) ∈ H :=
        (mkQuotient_eq_iff H).mp (hr₁_eq.symm.trans hr₂_eq')
      let ℓ : Path x x := δ₁.trans δ₂'.symm
      have hℓ_mem : FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((α₁.trans ℓ).trans α₁.symm)) ∈ H := by
        apply pathLoopSubgroup_ofPath_le_of_pathSpanierSubgroup_le hV hspan α₁ hxU
        rw [mem_pathLoopSubgroup_iff]
        refine ⟨ℓ, fun t ↦ ?_, rfl⟩
        simp only [ℓ, δ₂', Path.trans_apply, Path.symm_apply, Path.cast_coe]
        split_ifs <;> [exact hδ₁ _; exact hδ₂ _]
      have hhom : Path.Homotopic.Quotient.mk ((α₁.trans δ₁).trans (α₂'.trans δ₂').symm) =
          (Path.Homotopic.Quotient.mk ((α₁.trans ℓ).trans α₁.symm)).trans
            (Path.Homotopic.Quotient.mk (α₁.trans α₂'.symm)) := by
        simp only [ℓ, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α₁).symm
          (Path.Homotopic.Quotient.mk α₁),
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      rw [hhom, fromPath_trans] at hH_prod
      simpa using H.mul_mem hH_prod (H.inv_mem hℓ_mem)
    have hupl : HasUniquePathLifting (whiskerProj x₀ H) := by
      rw [hasUniquePathLifting_iff]; intro e γ _ γ₁ γ₂ h₁ h₂ hp₁ hp₂
      exact DFunLike.coe_injective <|
        hsep.eq_of_comp_eq hlh.isLocallyInjective γ₁.continuous γ₂.continuous
          (hp₁.trans hp₂.symm) 0 (h₁.trans h₂.symm)
    refine ⟨WhiskerSpace x₀ H, inferInstance, whiskerBasepoint x₀ H, whiskerProj x₀ H,
      whiskerProj_basepoint x₀ H, ?_, range_mapOfEq_whiskerProj_of_hasUniquePathLifting hupl⟩
    rw [isSemicoveringMap_iff]
    refine ⟨hlh, ?_, hupl, ?_⟩
    · intro e x y γ hpe
      obtain ⟨α, hα⟩ := exists_rep_mkQuotient H e.toQuotient
      let α' : Path x₀ x := α.cast rfl hpe.symm
      have he_eq : e = whiskerMkQuotient H α' :=
        WhiskerSpace.ext (hα.trans (mkQuotient_cast H α hpe.symm).symm)
      refine ⟨⟨fun t ↦ whiskerMkQuotient H (α'.trans ((γ.subpath 0 t).cast γ.source.symm rfl)),
        continuous_whiskerMkQuotient_trans_subpath H α' γ⟩,
        (whiskerMkQuotient_trans_subpath_zero H α' γ).trans he_eq.symm,
        funext fun _ ↦ whiskerProj_mkQuotient H _⟩
    · intro x y γ₀ γ₁ F e hpe
      obtain ⟨α, hα⟩ := exists_rep_mkQuotient H e.toQuotient
      let α' : Path x₀ x := α.cast rfl hpe.symm
      have he_eq : e = whiskerMkQuotient H α' :=
        WhiskerSpace.ext (hα.trans (mkQuotient_cast H α hpe.symm).symm)
      let g : I × I → WhiskerSpace x₀ H := fun ts ↦
        whiskerMkQuotient H (α'.trans (((F.eval ts.2).subpath 0 ts.1).cast
          (F.eval ts.2).source.symm rfl))
      have hg_zero : ∀ s : I, g (0, s) = e :=
        fun s ↦ (whiskerMkQuotient_trans_subpath_zero H α' (F.eval s)).trans he_eq.symm
      have hg_lifts : ⇑(whiskerProj x₀ H) ∘ g = ⇑(F.toContinuousMap.comp ContinuousMap.prodSwap) :=
        funext fun _ ↦ whiskerProj_mkQuotient H _
      have hg_cont : Continuous g :=
        hlh.continuous_lift hsep (F.toContinuousMap.comp ContinuousMap.prodSwap) hg_lifts
          (continuous_const.congr fun s ↦ (hg_zero s).symm)
          (fun s ↦ continuous_whiskerMkQuotient_trans_subpath H α' (F.eval s))
      let Fl : C(I × I, WhiskerSpace x₀ H) :=
        ⟨fun st ↦ g (st.2, st.1), hg_cont.comp continuous_swap⟩
      refine ⟨Fl, hg_zero 0, hg_zero, fun s ↦ ?_, funext fun _ ↦ whiskerProj_mkQuotient H _⟩
      refine hsep.const_of_comp hlh.isLocallyInjective
        (Fl.continuous.comp (Continuous.prodMk_left 1)) (fun r₁ r₂ ↦ ?_) s 0
      change whiskerProj x₀ H (g (1, r₁)) = whiskerProj x₀ H (g (1, r₂))
      simp only [g, whiskerProj_mkQuotient]
      exact ((F.eval r₁).target).trans ((F.eval r₂).target).symm

/-! ### Closed subgroups in `π₁^{qtop}` and relative homotopical path-Hausdorffness -/

private theorem exists_mem_Icc_of_partition {n : ℕ} (part : unitInterval.Partition n) (r : I) :
    ∃ i : Fin n, r ∈ Icc (part.t i.castSucc) (part.t i.succ) := by
  have haux : ∀ (k : ℕ) (t : Fin (k + 1) → I), Monotone t → t 0 ≤ r → r ≤ t (Fin.last k) →
      r = t 0 ∨ ∃ i : Fin k, r ∈ Icc (t i.castSucc) (t i.succ) := by
    intro k; induction k with
    | zero => exact fun _ _ h0 h1 ↦ Or.inl (le_antisymm h1 h0)
    | succ k ih =>
      intro t hmono h0 h1
      by_cases hlt : t (Fin.last k).castSucc ≤ r
      · exact Or.inr ⟨Fin.last k, hlt, by simpa only [Fin.succ_last] using h1⟩
      · rcases ih (t ∘ Fin.castSucc) (fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab))
            h0 (le_of_not_ge hlt) with hr0 | ⟨i₀, hi₀⟩
        · exact Or.inl hr0
        · refine Or.inr ⟨i₀.castSucc, ?_⟩
          simpa only [Function.comp_apply, Fin.castSucc_succ] using hi₀
  cases n with
  | zero => exact isEmptyElim part
  | succ m =>
    rcases haux (m + 1) part.t part.mono (part.t_zero.symm ▸ r.2.1) (part.t_last.symm ▸ r.2.2) with
      hr0 | ⟨i, hi⟩
    · exact ⟨0, by simp [hr0], hr0 ▸ Fin.castSucc_zero (n := m + 1) ▸ part.t_castSucc_le_succ 0⟩
    · exact ⟨i, hi⟩

private theorem exists_assembled_path_on_partition {X : Type*} [TopologicalSpace X] {n : ℕ}
    {t : Fin (n + 1) → I} (hstrict : StrictMono t) (ht0 : t 0 = 0) (htn : t (Fin.last n) = 1)
    (v : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (v i.castSucc) (v i.succ)) :
    ∃ lam : Path (v 0) (v (Fin.last n)),
      (∀ j : Fin (n + 1), lam (t j) = v j) ∧
      (∀ (i : Fin n) (u : I), lam (Icc.convexComb (t i.castSucc) (t i.succ) u) = seg i u) := by
  have hind : ∀ (k : ℕ), k ≤ n →
      ∃ f : ℝ → X, Continuous f ∧ (∀ j : Fin (n + 1), j.val ≤ k → f (t j) = v j) ∧
        (∀ (i : Fin n), i.val < k → ∀ u : I,
          f (Icc.convexComb (t i.castSucc) (t i.succ) u) = seg i u) := by
    intro k; induction k with
    | zero =>
      refine fun _ ↦ ⟨fun _ ↦ v 0, continuous_const, fun j hj ↦ ?_, fun _ hi ↦
        absurd hi (Nat.not_lt_zero _)⟩
      have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj); rw [hj0]
    | succ k ih =>
      intro hk1
      obtain ⟨f₀, hf₀_cont, hf₀_pt, hf₀_seg⟩ := ih (Nat.le_of_succ_le hk1)
      let ik : Fin n := ⟨k, hk1⟩
      let a : ℝ := t ik.castSucc
      let b : ℝ := t ik.succ
      have hab : a < b := hstrict ik.castSucc_lt_succ
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      let f₁ : ℝ → X := fun s ↦ if s ≤ a then f₀ s else (seg ik).extend ((s - a) / (b - a))
      have hf₁_cont : Continuous f₁ := by
        refine Continuous.if_le hf₀_cont ((seg ik).continuous_extend.comp (by fun_prop))
          continuous_id continuous_const ?_
        rintro s rfl; simp [a, hf₀_pt ik.castSucc le_rfl]
      refine ⟨f₁, hf₁_cont, ?_, ?_⟩
      · intro j hj
        rcases Nat.of_le_succ hj with hle | heq
        · have htj_le : (t j : ℝ) ≤ a := hstrict.monotone (Fin.le_iff_val_le_val.mpr hle)
          dsimp only [f₁]; rw [ite_eq_left htj_le]; exact hf₀_pt j hle
        · have hj_eq : j = ik.succ := Fin.ext heq; rw [hj_eq]
          change (if b ≤ a then f₀ b else (seg ik).extend ((b - a) / (b - a))) = v ik.succ
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hab)), div_self hba_pos.ne',
            (seg ik).extend_one]
      · intro i hi u
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hi_le : i.succ ≤ ik.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)
          have hconv_le : ((Icc.convexComb (t i.castSucc) (t i.succ) u : I) : ℝ) ≤ a :=
            (Icc.convexComb_le (hstrict i.castSucc_lt_succ).le u).trans (hstrict.monotone hi_le)
          dsimp only [f₁]; rw [ite_eq_left hconv_le]; exact hf₀_seg i hlt u
        · have hi_eq : i = ik := Fin.ext heq; subst hi_eq
          by_cases hu0 : u = 0
          · subst hu0; simp only [Icc.convexComb_zero, f₁, a, le_rfl, ↓reduceIte]
            rw [hf₀_pt ik.castSucc le_rfl]; exact (seg ik).source.symm
          · have hu_pos : (0 : ℝ) < u :=
              lt_of_le_of_ne u.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr hu0))
            have hconv_gt : a < ((Icc.convexComb (t ik.castSucc) (t ik.succ) u : I) : ℝ) := by
              rw [Icc.coe_convexComb]; change a < (1 - (u : ℝ)) * a + u * b
              have hlin : (1 - (u : ℝ)) * a + u * b = a + u * (b - a) := by ring
              linarith [mul_pos hu_pos hba_pos]
            have hcalc :
                (((Icc.convexComb (t ik.castSucc) (t ik.succ) u : I) : ℝ) - a) / (b - a) = u := by
              rw [Icc.coe_convexComb]; change ((1 - (u : ℝ)) * a + u * b - a) / (b - a) = u
              field_simp [hba_pos.ne']; ring
            dsimp only [f₁]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hconv_gt)), hcalc,
              (seg ik).extend_apply u.2]
  obtain ⟨f, hf_cont, hf_pt, hf_seg⟩ := hind n le_rfl
  refine ⟨⟨⟨fun s ↦ f s, hf_cont.comp continuous_subtype_val⟩,
    ht0 ▸ hf_pt 0 (Nat.zero_le n), htn ▸ hf_pt (Fin.last n) le_rfl⟩,
    fun j ↦ hf_pt j (Nat.le_of_lt_succ j.isLt), fun i u ↦ hf_seg i i.isLt u⟩

private theorem mapsTo_of_assembled_path {X : Type*} {n : ℕ}
    {t : Fin (n + 1) → I} (hstrict : StrictMono t) {f : I → X} (seg : Fin n → I → X)
    (hseg : ∀ (i : Fin n) (u : I), f (Icc.convexComb (t i.castSucc) (t i.succ) u) = seg i u)
    {U : Fin n → Set X} (hsegU : ∀ (i : Fin n) (u : I), seg i u ∈ U i) (i : Fin n) :
    Set.MapsTo f (Set.Icc (t i.castSucc) (t i.succ)) (U i) := by
  intro s hs
  let a : ℝ := t i.castSucc
  let b : ℝ := t i.succ
  have hba_pos : 0 < b - a := sub_pos.mpr (hstrict i.castSucc_lt_succ)
  let u : I := ⟨((s : ℝ) - a) / (b - a),
    ⟨div_nonneg (sub_nonneg.mpr hs.1) hba_pos.le,
      (div_le_one hba_pos).mpr (sub_le_sub_right (Subtype.coe_le_coe.mpr hs.2) a)⟩⟩
  have hconv : Icc.convexComb (t i.castSucc) (t i.succ) u = s := by
    apply Subtype.ext; rw [Icc.coe_convexComb]
    change (1 - ((s : ℝ) - a) / (b - a)) * a + (((s : ℝ) - a) / (b - a)) * b = s
    field_simp [hba_pos.ne']; ring
  rw [← hconv, hseg i u]; exact hsegU i u

/-- If `H ≤ π₁(X, x₀)` is closed in `π₁^{qtop}(X, x₀)`, then `X` is homotopically path-Hausdorff
relative to `H`. -/
theorem isHomotopicallyPathHausdorffRel_of_isClosed_qtop {X : Type*} [TopologicalSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hH : IsClosed[qtopTopology x₀] (H : Set (FundamentalGroup X x₀))) :
    IsHomotopicallyPathHausdorffRel X x₀ H := by
  rw [isHomotopicallyPathHausdorffRel_iff_partition]; intro x α β hαβ
  have hcompl_open : IsOpen[qtopTopology x₀] ((H : Set (FundamentalGroup X x₀))ᶜ) :=
    @isOpen_compl_iff _ _ (qtopTopology x₀) |>.mpr hH
  rw [qtopTopology_def, isOpen_induced_iff] at hcompl_open
  obtain ⟨T, hT_open, hT_pre⟩ := hcompl_open
  let Φ : Path x₀ x → TauCeti.UniversalCover.SubgroupQuotient x₀ ⊥ :=
    fun γ ↦ mkQuotient ⊥ (γ.trans β.symm)
  have hΦ_cont : Continuous Φ :=
    (continuous_mkBasedQuotient ⊥).comp
      (BasedPath.continuous_iff.mpr
        (Path.continuous_uncurry_iff.mpr (continuous_id.path_trans continuous_const)))
  have hΦ_mem : ∀ γ : Path x₀ x,
      γ ∈ Φ ⁻¹' T ↔
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans β.symm)) ∉ H := by
    intro γ; change mkQuotient ⊥ (γ.trans β.symm) ∈ T ↔ _
    rw [← loopToStandard_fromPath, ← mem_preimage, hT_pre, mem_compl_iff, SetLike.mem_coe]
  have hW_nhds : Φ ⁻¹' T ∈ 𝓝 α := (hT_open.preimage hΦ_cont).mem_nhds ((hΦ_mem α).mpr hαβ)
  rw [nhds_induced] at hW_nhds
  obtain ⟨N, hN_nhds, hN_sub⟩ := mem_comap.mp hW_nhds
  obtain ⟨S, hS_fin, hS_props, hS_sub⟩ := ContinuousMap.mem_nhds_iff.mp hN_nhds
  let U_pt : I → Set X := fun s ↦ ⋂ KU ∈ S, ⋂ (_ : s ∈ KU.1), KU.2
  have hU_pt_open : ∀ s : I, IsOpen (U_pt s) := fun s ↦
    hS_fin.isOpen_biInter fun KU hKU ↦ isOpen_iInter_of_finite fun _ ↦ (hS_props KU.1 KU.2 hKU).2.1
  let O_pt : I → Set I := fun s ↦ α ⁻¹' U_pt s ∩ ⋂ KU ∈ S, ⋂ (_ : s ∉ KU.1), KU.1ᶜ
  have hO_pt_open : ∀ s : I, IsOpen (O_pt s) := fun s ↦
    ((hU_pt_open s).preimage α.continuous).inter <|
      hS_fin.isOpen_biInter fun KU hKU ↦
        isOpen_iInter_of_finite fun _ ↦ (hS_props KU.1 KU.2 hKU).1.isClosed.isOpen_compl
  have hs_mem_O : ∀ s : I, s ∈ O_pt s := fun s ↦
    ⟨by simp only [mem_preimage, U_pt, mem_iInter]; exact fun KU hKU hsK ↦
        (hS_props KU.1 KU.2 hKU).2.2 hsK,
     by simp only [mem_iInter, mem_compl_iff]; exact fun _ _ hsnot ↦ hsnot⟩
  obtain ⟨t, ht0, ht_mono, ⟨n, hn⟩, ht_cov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hO_pt_open
      (fun s _ ↦ mem_iUnion.mpr ⟨s, hs_mem_O s⟩)
  let part : unitInterval.Partition n :=
    ⟨fun j ↦ t j, fun a b hab ↦ ht_mono hab, ht0, hn n le_rfl⟩
  choose s_idx hs_idx using fun i : Fin n ↦ ht_cov i.val
  refine ⟨n, part, fun i ↦ U_pt (s_idx i), fun i ↦ hU_pt_open (s_idx i),
    fun i r hr ↦ (hs_idx i hr).1, fun γ hγ_maps _ ↦ ?_⟩
  rw [← hΦ_mem]; refine hN_sub (hS_sub fun K V hKV r hrK ↦ ?_)
  obtain ⟨i, hri⟩ := exists_mem_Icc_of_partition part r
  have hro : r ∈ O_pt (s_idx i) := hs_idx i hri
  have hsK : s_idx i ∈ K := by
    by_contra hsnot; have h2 := hro.2; simp only [mem_iInter] at h2
    exact h2 (K, V) hKV hsnot hrK
  have hγr : γ r ∈ U_pt (s_idx i) := hγ_maps i hri
  simp only [U_pt, mem_iInter] at hγr; exact hγr (K, V) hKV hsK

private def stepPath {X : Type*} [TopologicalSpace X] (x₀ y : X)
    (hy : y ∈ closure ({x₀} : Set X)) : Path x₀ y where
  toFun t := if (t : ℝ) < 1 then x₀ else y
  continuous_toFun := by
    rw [continuous_def]; intro U hU
    by_cases hyU : y ∈ U
    · obtain ⟨w, hwU, hwx₀⟩ := mem_closure_iff.mp hy U hU hyU
      have hx₀U : x₀ ∈ U := (mem_singleton_iff.mp hwx₀) ▸ hwU
      have heq : (fun t : I ↦ if (t : ℝ) < 1 then x₀ else y) ⁻¹' U = univ := by
        ext t; simp only [mem_preimage, mem_univ, iff_true]; split_ifs <;> assumption
      exact heq ▸ isOpen_univ
    · by_cases hx₀U : x₀ ∈ U
      · have heq : (fun t : I ↦ if (t : ℝ) < 1 then x₀ else y) ⁻¹' U = Iio (1 : I) := by
          ext t; simp only [mem_preimage, mem_Iio]
          split_ifs with hlt <;> [exact iff_of_true hx₀U hlt; exact iff_of_false hyU hlt]
        exact heq ▸ isOpen_Iio
      · have heq : (fun t : I ↦ if (t : ℝ) < 1 then x₀ else y) ⁻¹' U = ∅ := by
          ext t; simp only [mem_preimage, mem_empty_iff_false, iff_false]; split_ifs <;> assumption
        exact heq ▸ isOpen_empty
  source' := by simp
  target' := by simp

private theorem stepPath_mem_of_isOpen {X : Type*} [TopologicalSpace X] {x₀ y : X}
    (hy : y ∈ closure ({x₀} : Set X)) {U : Set X} (hU : IsOpen U) (hyU : y ∈ U) (t : I) :
    stepPath x₀ y hy t ∈ U := by
  obtain ⟨w, hwU, hwx₀⟩ := mem_closure_iff.mp hy U hU hyU
  have hx₀U : x₀ ∈ U := (mem_singleton_iff.mp hwx₀) ▸ hwU
  dsimp [stepPath]; split_ifs <;> assumption

/-- On a locally path-connected (in particular, Peano) space `X`, if `X` is homotopically
path-Hausdorff relative to `H ≤ π₁(X, x₀)`, then `H` is closed in `π₁^{qtop}(X, x₀)`. -/
theorem isClosed_qtop_of_isHomotopicallyPathHausdorffRel {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (h : IsHomotopicallyPathHausdorffRel X x₀ H) :
    IsClosed[qtopTopology x₀] (H : Set (FundamentalGroup X x₀)) := by
  rw [← @isOpen_compl_iff _ _ (qtopTopology x₀), qtopTopology_def, isOpen_induced_iff]
  let O : Set (BasedPath x₀) :=
    { γ | ∀ hy : BasedPath.endpoint γ ∈ closure ({x₀} : Set X),
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.toPath.trans (stepPath x₀ (BasedPath.endpoint γ) hy).symm))
        ∉ H }
  have hO_sat : mkBasedQuotient (x₀ := x₀) ⊥ ⁻¹' (mkBasedQuotient ⊥ '' O) = O := by
    apply Subset.antisymm _ (subset_preimage_image _ _); rintro γ ⟨γ', hγ'O, hmk_eq⟩ hy
    have hend : BasedPath.endpoint γ = BasedPath.endpoint γ' := by
      have hproj := congrArg (TauCeti.UniversalCover.subgroupQuotientProj x₀ ⊥) hmk_eq
      rw [subgroupQuotientProj_mkBasedQuotient, subgroupQuotientProj_mkBasedQuotient] at hproj
      exact hproj.symm
    have hy' : BasedPath.endpoint γ' ∈ closure ({x₀} : Set X) := hend ▸ hy
    have hq_eq : mkQuotient ⊥ γ.toPath = mkQuotient ⊥ (γ'.toPath.cast rfl hend) := by
      rw [← mkBasedQuotient_ofPath, BasedPath.ofPath_toPath_self,
        ← mkBasedQuotient_ofPath, BasedPath.ofPath_cast, BasedPath.ofPath_toPath_self]
      exact hmk_eq.symm
    have hhom_γ : γ.toPath.Homotopic (γ'.toPath.cast rfl hend) := by
      rw [mkQuotient_eq_iff, Subgroup.mem_bot] at hq_eq
      have h1 : Path.Homotopic.Quotient.mk (γ.toPath.trans (γ'.toPath.cast rfl hend).symm) =
          Path.Homotopic.Quotient.refl x₀ := congrArg CategoryTheory.End.asHom hq_eq
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1
      exact Path.Homotopic.Quotient.exact (Path.Homotopic.Quotient.eq_of_trans_symm h1)
    have hloop_hom :
        (γ.toPath.trans (stepPath x₀ (BasedPath.endpoint γ) hy).symm).Homotopic
          (γ'.toPath.trans (stepPath x₀ (BasedPath.endpoint γ') hy').symm) := by
      refine (hhom_γ.hcomp (.refl _)).trans (Path.Homotopic.Quotient.exact ?_)
      congr 1; ext u; simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe]
      split_ifs
      · rfl
      · change (if ((σ ⟨2 * (u : ℝ) - 1, _⟩ : I) : ℝ) < 1 then x₀ else γ.endpoint) =
          (if ((σ ⟨2 * (u : ℝ) - 1, _⟩ : I) : ℝ) < 1 then x₀ else γ'.endpoint)
        split_ifs <;> [rfl; exact hend]
    rw [Path.Homotopic.Quotient.eq.mpr hloop_hom]; exact hγ'O hy'
  have hO_open : IsOpen O := by
    rw [isOpen_iff_forall_mem_open]; intro γ hγO
    by_cases hy : BasedPath.endpoint γ ∈ closure ({x₀} : Set X)
    · let y : X := BasedPath.endpoint γ
      obtain ⟨n, t, U, hstrict, ht0, htn, hU_open, hγU, hsep_path⟩ :=
        h γ.toPath (stepPath x₀ y hy) (hγO hy)
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
        subst hn0; exact zero_ne_one (ht0.symm.trans htn)
      let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
      have hilast_succ : ilast.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
      obtain ⟨V, hV_open, hV_pc, hγV, hV_cast, hV_succ⟩ :=
        unitInterval.exists_vertex_family hstrict.monotone hU_open hγU
      let N : Set (BasedPath x₀) :=
        { η : BasedPath x₀ |
          (∀ i : Fin n, MapsTo η (Icc (t i.castSucc) (t i.succ)) (U i)) ∧
          ∀ j : Fin (n + 1), j ≠ Fin.last n → η (t j) ∈ V j }
      have hN_open : IsOpen N := by
        have h1 : IsOpen { f : C(I, X) |
            (∀ i : Fin n, MapsTo f (Icc (t i.castSucc) (t i.succ)) (U i)) ∧
            ∀ j : Fin (n + 1), j ≠ Fin.last n → f (t j) ∈ V j } := by
          simp only [ofPred_and, ofPred_forall]
          exact (isOpen_iInter_of_finite fun i ↦
              ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (hU_open i)).inter
            (isOpen_iInter_of_finite fun j ↦
              isOpen_iInter_of_finite fun _ ↦ (hV_open j).preimage (continuous_eval_const _))
        exact h1.preimage continuous_subtype_val
      refine ⟨N, ?_, hN_open, ⟨hγU, fun j _ ↦ hγV j⟩⟩
      intro η ⟨hηU, hηV⟩ hz
      let z : X := BasedPath.endpoint η
      have hy_Ulast : y ∈ U ilast := by
        have hm := hγU ilast ⟨(hstrict ilast.castSucc_lt_succ).le, le_rfl⟩
        rwa [hilast_succ, htn, BasedPath.toPath_target] at hm
      have hz_Ulast : z ∈ U ilast := by
        have hm := hηU ilast ⟨(hstrict ilast.castSucc_lt_succ).le, le_rfl⟩
        rwa [hilast_succ, htn, ← BasedPath.endpoint_def] at hm
      choose p_mid hp_mid using fun (j : Fin (n + 1)) (hj_ne : j ≠ Fin.last n) ↦
        (hV_pc j).joinedIn _ (hγV j) _ (hηV j hj_ne)
      let ρ : ∀ j : Fin (n + 1), Path (γ.toPath (t j)) (η.toPath (t j)) := fun j ↦
        if hj0 : j = 0 then
          (Path.refl x₀).cast (by rw [hj0, ht0, γ.toPath.source])
            (by rw [hj0, ht0, η.toPath.source])
        else if hjlast : j = Fin.last n then
          ((stepPath x₀ y hy).symm.trans (stepPath x₀ z hz)).cast
            (by rw [hjlast, htn, BasedPath.toPath_target])
            (by rw [hjlast, htn, BasedPath.toPath_target])
        else p_mid j hjlast
      have hρ_castSucc_mem : ∀ (i : Fin n) (u : I), ρ i.castSucc u ∈ U i := by
        intro i u
        have hne_last : i.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last i)
        by_cases h0 : i.castSucc = 0
        · simp only [ρ, h0, ↓reduceDIte, Path.cast_coe, Path.refl_apply]
          have hx₀_eq : x₀ = γ.toPath (t i.castSucc) := by rw [h0, ht0, γ.toPath.source]
          exact hx₀_eq ▸ hV_cast i (hγV i.castSucc)
        · simp only [ρ, h0, hne_last, ↓reduceDIte]; exact hV_cast i (hp_mid i.castSucc hne_last u)
      have hρ_succ_mem : ∀ (i : Fin n) (u : I), ρ i.succ u ∈ U i := by
        intro i u
        have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
        by_cases hlast : i.succ = Fin.last n
        · have hi_eq : i = ilast := Fin.succ_injective n (hlast.trans hilast_succ.symm)
          subst hi_eq
          have hlast_ne0 : (Fin.last n : Fin (n + 1)) ≠ 0 := Fin.ne_of_val_ne hn_pos.ne'
          have hρ_last : (ρ ilast.succ : I → X) =
              (((stepPath x₀ y hy).symm.trans (stepPath x₀ z hz)) : I → X) := by
            ext s; simp only [ρ, hilast_succ, hlast_ne0, ↓reduceDIte, Path.cast_coe]
          have hval := congr_fun hρ_last u
          change ρ ilast.succ u ∈ U ilast
          rw [hval]; simp only [Path.trans_apply, Path.symm_apply]; split_ifs
          · exact stepPath_mem_of_isOpen hy (hU_open ilast) hy_Ulast _
          · exact stepPath_mem_of_isOpen hz (hU_open ilast) hz_Ulast _
        · simp only [ρ, hne0, hlast, ↓reduceDIte]; exact hV_succ i (hp_mid i.succ hlast u)
      let seg : ∀ i : Fin n, Path (γ.toPath (t i.castSucc)) (γ.toPath (t i.succ)) := fun i ↦
        (ρ i.castSucc).trans ((η.toPath.subpath (t i.castSucc) (t i.succ)).trans (ρ i.succ).symm)
      have hseg_mem : ∀ (i : Fin n) (u : I), seg i u ∈ U i := by
        intro i u; dsimp only [seg]; rw [Path.trans_apply]
        split_ifs
        · exact hρ_castSucc_mem i _
        · rw [Path.trans_apply]
          split_ifs
          · exact Path.subpath_apply_mem (fun r hr ↦ hηU i hr)
              ⟨le_rfl, (hstrict i.castSucc_lt_succ).le⟩
              ⟨(hstrict i.castSucc_lt_succ).le, le_rfl⟩ _
          · rw [Path.symm_apply]; exact hρ_succ_mem i _
      obtain ⟨lam₀, hlam₀_pt, hlam₀_seg⟩ :=
        exists_assembled_path_on_partition hstrict ht0 htn (fun j ↦ γ.toPath (t j)) seg
      let lam : Path x₀ y := lam₀.cast (by rw [ht0, γ.toPath.source]) (by rw [htn]; rfl)
      have hlam_pt : ∀ j : Fin (n + 1), lam (t j) = γ.toPath (t j) := hlam₀_pt
      have hlam_maps : ∀ i : Fin n, MapsTo lam (Icc (t i.castSucc) (t i.succ)) (U i) :=
        mapsTo_of_assembled_path hstrict (fun i u ↦ seg i u) hlam₀_seg hseg_mem
      have hnot_H := hsep_path lam hlam_maps hlam_pt
      let part : unitInterval.Partition n := ⟨t, hstrict.monotone, ht0, htn⟩
      let α_rung : ∀ j : Fin (n + 1), Path (lam (part.t j)) (η.toPath (part.t j)) :=
        fun j ↦ (ρ j).cast (hlam_pt j) rfl
      have hpasted := Path.Homotopic.trans_of_subpath_trans lam η.toPath part α_rung fun i ↦ by
        have hsub_eq : lam.subpath (part.t i.castSucc) (part.t i.succ) =
            (seg i).cast (hlam_pt i.castSucc) (hlam_pt i.succ) := by ext u; exact hlam₀_seg i u
        have hlhs : (lam.subpath (part.t i.castSucc) (part.t i.succ)).trans (α_rung i.succ) =
            ((seg i).trans (ρ i.succ)).cast (hlam_pt i.castSucc) rfl := by rw [hsub_eq]; ext u; rfl
        have hrhs : (α_rung i.castSucc).trans (η.toPath.subpath (part.t i.castSucc) (part.t i.succ))
            = ((ρ i.castSucc).trans (η.toPath.subpath (part.t i.castSucc) (part.t i.succ))).cast
                (hlam_pt i.castSucc) rfl := by ext u; rfl
        rw [hlhs, hrhs]
        refine Path.Homotopic.pathCast (Path.Homotopic.Quotient.exact ?_) (hlam_pt i.castSucc) rfl
        simp only [seg, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]; rfl
      have hα0 : (α_rung 0).cast (by rw [part.t_zero, lam.source])
          (by rw [part.t_zero, η.toPath.source]) = Path.refl x₀ := by ext u; rfl
      have hαlast : (α_rung (Fin.last n)).cast (by rw [part.t_last, lam.target])
          (by rw [part.t_last, BasedPath.toPath_target]) =
          (stepPath x₀ y hy).symm.trans (stepPath x₀ z hz) := by
        have hlast_ne0 : (Fin.last n : Fin (n + 1)) ≠ 0 := Fin.ne_of_val_ne hn_pos.ne'
        ext u; change ρ (Fin.last n) u = _; simp only [ρ, hlast_ne0, ↓reduceDIte, Path.cast_coe]
      rw [hα0, hαlast] at hpasted
      have hloop_eq : Path.Homotopic.Quotient.mk (lam.trans (stepPath x₀ y hy).symm) =
          Path.Homotopic.Quotient.mk (η.toPath.trans (stepPath x₀ z hz).symm) := by
        have hq := Path.Homotopic.Quotient.eq.mpr hpasted
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at hq ⊢
        calc
          (Path.Homotopic.Quotient.mk lam).trans
              (Path.Homotopic.Quotient.mk (stepPath x₀ y hy)).symm
              = ((Path.Homotopic.Quotient.mk lam).trans
                  ((Path.Homotopic.Quotient.mk (stepPath x₀ y hy)).symm.trans
                    (Path.Homotopic.Quotient.mk (stepPath x₀ z hz)))).trans
                  (Path.Homotopic.Quotient.mk (stepPath x₀ z hz)).symm := by
                simp only [Path.Homotopic.Quotient.trans_assoc,
                  Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
          _ = (Path.Homotopic.Quotient.mk η.toPath).trans
                (Path.Homotopic.Quotient.mk (stepPath x₀ z hz)).symm := by rw [hq]
      rwa [← hloop_eq]
    · exact ⟨BasedPath.endpoint ⁻¹' (closure ({x₀} : Set X))ᶜ, fun _ hη hz ↦ absurd hz hη,
        isClosed_closure.isOpen_compl.preimage BasedPath.continuous_endpoint, hy⟩
  refine ⟨mkBasedQuotient ⊥ '' O,
    by rwa [← (isQuotientMap_mkBasedQuotient (x₀ := x₀) ⊥).isOpen_preimage, hO_sat], ?_⟩
  ext g
  let κ : Path x₀ x₀ := Quotient.out g.toPath
  have hg_mk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk κ) = g :=
    FundamentalGroup.fromPath_mk_out g
  rw [← hg_mk, mem_preimage, loopToStandard_fromPath, mkQuotient_def, ← mem_preimage, hO_sat]
  simp only [O, Set.mem_ofPred_eq, mem_compl_iff, SetLike.mem_coe]
  have hx₀_cl : (BasedPath.ofPath κ).endpoint ∈ closure ({x₀} : Set X) :=
    (BasedPath.endpoint_ofPath κ).symm ▸ subset_closure rfl
  have hloop_κ : ∀ hy : (BasedPath.ofPath κ).endpoint ∈ closure ({x₀} : Set X),
      Path.Homotopic.Quotient.mk
        ((BasedPath.ofPath κ).toPath.trans (stepPath x₀ (BasedPath.ofPath κ).endpoint hy).symm) =
      Path.Homotopic.Quotient.mk κ := fun hy ↦ by
    have h1 : (BasedPath.ofPath κ).toPath.trans
          (stepPath x₀ (BasedPath.ofPath κ).endpoint hy).symm = κ.trans (Path.refl x₀) := by
      ext u; simp only [Path.trans_apply, BasedPath.toPath_apply, BasedPath.ofPath_apply]
      split_ifs with hhalf
      · rfl
      · rw [Path.symm_apply, Path.refl_apply]
        change (if ((σ ⟨2 * (u : ℝ) - 1, _⟩ : I) : ℝ) < 1 then x₀
          else (BasedPath.ofPath κ).endpoint) = x₀
        split_ifs <;> [rfl; exact BasedPath.endpoint_ofPath κ]
    rw [h1, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
  refine ⟨fun hκ ↦ ?_, fun hg_not hy ↦ ?_⟩
  · have h1 := hκ hx₀_cl; rwa [hloop_κ hx₀_cl] at h1
  · rwa [hloop_κ hy]

/-- On a locally path-connected (in particular, Peano) space `X`, `H ≤ π₁(X, x₀)` is closed in
`π₁^{qtop}(X, x₀)` if and only if `X` is homotopically path-Hausdorff relative to `H`. -/
theorem isClosed_qtop_iff_isHomotopicallyPathHausdorffRel {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    IsClosed[qtopTopology x₀] (H : Set (FundamentalGroup X x₀)) ↔
      IsHomotopicallyPathHausdorffRel X x₀ H :=
  ⟨isHomotopicallyPathHausdorffRel_of_isClosed_qtop,
    isClosed_qtop_of_isHomotopicallyPathHausdorffRel⟩

/-! ### Unique path lifting, generalized coverings, and relative homotopy Hausdorffness -/

private theorem mem_whiskerBasicNhds_of_continuous_curve {X : Type*} [TopologicalSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} (c : C(I, WhiskerSpace x₀ H))
    {W : Set X} (hW : IsOpen W) (hcW : ∀ u : I, whiskerProj x₀ H (c u) ∈ W) :
    c 1 ∈ whiskerBasicNhds H (c 0) W := by
  let S : Set I := { u : I | c u ∈ whiskerBasicNhds H (c 0) W }
  have hS_open : IsOpen S := (isOpen_whiskerBasicNhds H (c 0) hW (hcW 0)).preimage c.continuous
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro u hu
    refine ⟨c ⁻¹' whiskerBasicNhds H (c u) W, fun v hv hvS ↦ hu ?_,
      (isOpen_whiskerBasicNhds H (c u) hW (hcW u)).preimage c.continuous,
      mem_whiskerBasicOpen_self (hcW u)⟩
    change c u ∈ whiskerBasicNhds H (c 0) W
    rw [← whiskerBasicNhds_eq_of_mem hvS, whiskerBasicNhds_eq_of_mem hv]
    exact mem_whiskerBasicOpen_self (hcW u)
  have huniv : S = univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, mem_whiskerBasicOpen_self (hcW 0)⟩
  have h1 : (1 : I) ∈ S := huniv.symm ▸ mem_univ (1 : I); exact h1

/-- If `X` is homotopically path-Hausdorff relative to `H`, then `whiskerProj x₀ H` has the unique
path-lifting property. -/
theorem hasUniquePathLifting_whiskerProj_of_isHomotopicallyPathHausdorffRel {X : Type*}
    [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (h : IsHomotopicallyPathHausdorffRel X x₀ H) : HasUniquePathLifting (whiskerProj x₀ H) := by
  suffices hstd : ∀ ⦃x : X⦄ (γ : Path x₀ x) (Γ : C(I, WhiskerSpace x₀ H)),
      Γ 0 = whiskerBasepoint x₀ H → whiskerProj x₀ H ∘ Γ = γ → Γ 1 = whiskerMkQuotient H γ by
    refine hasUniquePathLifting_whiskerProj_of_basepoint fun γ hγ0 γ₁ γ₂ hγ₁0 hγ₂0 hp₁ hp₂ ↦ ?_
    have heq_std : ∀ (Γ : C(I, WhiskerSpace x₀ H)),
        Γ 0 = whiskerBasepoint x₀ H → whiskerProj x₀ H ∘ Γ = γ →
        ∀ t₀ : I, Γ t₀ = standardPathLift H ⟨γ, hγ0, rfl⟩ t₀ := fun Γ hΓ0 hpΓ t₀ ↦ by
      let γ_path : Path x₀ (γ 1) := ⟨γ, hγ0, rfl⟩
      let sub_γ : Path x₀ (γ t₀) := (γ_path.subpath 0 t₀).cast γ_path.source.symm rfl
      let Γ_sub : C(I, WhiskerSpace x₀ H) :=
        ⟨fun u ↦ Γ (Icc.convexComb 0 t₀ u), Γ.continuous.comp (by fun_prop)⟩
      have h1 := hstd sub_γ Γ_sub (by simpa [Γ_sub] using hΓ0)
        (funext fun u ↦ congr_fun hpΓ (Icc.convexComb 0 t₀ u))
      simpa [Γ_sub, standardPathLift_apply, sub_γ, γ_path] using h1
    apply ContinuousMap.ext; intro t₀
    exact (heq_std γ₁ hγ₁0 hp₁ t₀).trans (heq_std γ₂ hγ₂0 hp₂ t₀).symm
  intro x γ Γ hΓ0 hpΓ; by_contra hne
  obtain ⟨β₀, hβ₀⟩ := exists_rep_mkQuotient H (Γ 1).toQuotient
  have hx_eq : TauCeti.UniversalCover.subgroupQuotientProj x₀ H (Γ 1).toQuotient = x :=
    (congr_fun hpΓ 1).trans γ.target
  let β : Path x₀ x := β₀.cast rfl hx_eq.symm
  have hΓ1_eq : Γ 1 = whiskerMkQuotient H β :=
    WhiskerSpace.ext (hβ₀.trans (mkQuotient_cast H β₀ hx_eq.symm).symm)
  have hγβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans β.symm)) ∉ H :=
    fun hmem ↦ hne (hΓ1_eq.trans ((whiskerMkQuotient_eq_iff H).mpr hmem).symm)
  obtain ⟨n, t, U, hstrict, ht0, htn, hU_open, hγU, hsep_path⟩ := h γ β hγβ
  have hstep_nhds : ∀ i : Fin n,
      Γ (t i.succ) ∈ whiskerBasicNhds H (Γ (t i.castSucc)) (U i) := fun i ↦ by
    let c : C(I, WhiskerSpace x₀ H) :=
      ⟨fun u ↦ Γ (Icc.convexComb (t i.castSucc) (t i.succ) u), Γ.continuous.comp (by fun_prop)⟩
    have hc1 := mem_whiskerBasicNhds_of_continuous_curve c (hU_open i) fun u ↦ by
      change (whiskerProj x₀ H ∘ Γ) (Icc.convexComb (t i.castSucc) (t i.succ) u) ∈ U i; rw [hpΓ]
      exact hγU i ⟨Icc.le_convexComb (hstrict i.castSucc_lt_succ).le u,
        Icc.convexComb_le (hstrict i.castSucc_lt_succ).le u⟩
    simpa [c] using hc1
  have hex_seg : ∀ i : Fin n, ∃ seg : Path (γ (t i.castSucc)) (γ (t i.succ)),
      (∀ u : I, seg u ∈ U i) ∧ ∀ ξ : Path x₀ (γ (t i.castSucc)),
        Γ (t i.castSucc) = whiskerMkQuotient H ξ →
          Γ (t i.succ) = whiskerMkQuotient H (ξ.trans seg) := fun i ↦ by
    obtain ⟨ξ₀, hξ₀⟩ := exists_rep_mkQuotient H (Γ (t i.castSucc)).toQuotient
    have hproj_i : TauCeti.UniversalCover.subgroupQuotientProj x₀ H
        (Γ (t i.castSucc)).toQuotient = γ (t i.castSucc) := congr_fun hpΓ (t i.castSucc)
    let ξ₁ : Path x₀ (γ (t i.castSucc)) := ξ₀.cast rfl hproj_i.symm
    have hξ₁ : (Γ (t i.castSucc)).toQuotient = mkQuotient H ξ₁ :=
      hξ₀.trans (mkQuotient_cast H ξ₀ hproj_i.symm).symm
    have hmem_i := hstep_nhds i
    rw [whiskerBasicNhds_def, mem_preimage, hξ₁, mem_whiskerBasicOpen_mkQuotient_iff] at hmem_i
    obtain ⟨y_i, δ_i, hδ_i, hΓ_succ⟩ := hmem_i
    have hy_i : γ (t i.succ) = y_i := by
      have hp_succ : TauCeti.UniversalCover.subgroupQuotientProj x₀ H
          (Γ (t i.succ)).toQuotient = γ (t i.succ) := congr_fun hpΓ (t i.succ)
      rw [← hp_succ, hΓ_succ, subgroupQuotientProj_mkQuotient]
    let seg_i : Path (γ (t i.castSucc)) (γ (t i.succ)) := δ_i.cast rfl hy_i
    refine ⟨seg_i, fun u ↦ hδ_i u, fun ξ hξ ↦ WhiskerSpace.ext ?_⟩
    have hξ_eq : mkQuotient H ξ₁ = mkQuotient H ξ :=
      hξ₁.symm.trans (congrArg WhiskerSpace.toQuotient hξ)
    rw [hΓ_succ, whiskerMkQuotient_toQuotient]
    have hcast : mkQuotient H (ξ.trans seg_i) = mkQuotient H ((ξ.trans δ_i).cast rfl hy_i) := by
      congr 1
    rw [hcast, mkQuotient_cast, mkQuotient_eq_iff]
    have hhom : Path.Homotopic.Quotient.mk ((ξ₁.trans δ_i).trans (ξ.trans δ_i).symm) =
        Path.Homotopic.Quotient.mk (ξ₁.trans ξ.symm) := by
      simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk δ_i),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    rw [hhom]; exact (mkQuotient_eq_iff H).mp hξ_eq
  choose seg hsegU hseg_step using hex_seg
  obtain ⟨lam₀, hlam₀_pt, hlam₀_seg⟩ :=
    exists_assembled_path_on_partition hstrict ht0 htn (fun j ↦ γ (t j)) seg
  let lam : Path x₀ x := lam₀.cast (by rw [ht0, γ.source]) (by rw [htn, γ.target])
  have hlam_pt : ∀ j : Fin (n + 1), lam (t j) = γ (t j) := hlam₀_pt
  have hlam_maps : ∀ i : Fin n, MapsTo lam (Icc (t i.castSucc) (t i.succ)) (U i) :=
    mapsTo_of_assembled_path hstrict (fun i u ↦ seg i u) hlam₀_seg hsegU
  have hΓ_at_t : ∀ (k : ℕ) (hk : k ≤ n), Γ (t ⟨k, Nat.lt_succ_of_le hk⟩) =
      whiskerMkQuotient H ((lam.subpath 0 (t ⟨k, Nat.lt_succ_of_le hk⟩)).cast lam.source.symm
        (hlam_pt ⟨k, Nat.lt_succ_of_le hk⟩).symm) := by
    intro k; induction k with
    | zero =>
      intro hk
      have hj0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
      have hΓ_t0 : Γ (t 0) = whiskerBasepoint x₀ H := (congrArg Γ ht0).trans hΓ0
      rw [hj0, hΓ_t0, ← whiskerMkQuotient_refl H]
      apply WhiskerSpace.ext; simp only [whiskerMkQuotient_toQuotient]
      have hγ_t0 : γ (t 0) = x₀ := by rw [ht0, γ.source]
      rw [← mkQuotient_cast H (Path.refl x₀) hγ_t0]
      have heq : (lam.subpath 0 (t 0)).cast lam.source.symm (hlam_pt 0).symm =
          (Path.refl x₀).cast rfl hγ_t0 := by ext u; simp [ht0]
      rw [heq]
    | succ k ih =>
      intro hk1; let ik : Fin n := ⟨k, hk1⟩
      have hnext := hseg_step ik _ (ih (Nat.le_of_succ_le hk1))
      have hsucc_eq : (⟨k + 1, Nat.lt_succ_of_le hk1⟩ : Fin (n + 1)) = ik.succ := rfl
      rw [hsucc_eq, hnext]; apply WhiskerSpace.ext; simp only [whiskerMkQuotient_toQuotient]
      refine mkQuotient_eq_of_homotopic H (Path.Homotopic.Quotient.exact ?_)
      have hsub_ik : (lam.subpath (t ik.castSucc) (t ik.succ)).cast
          (hlam_pt ik.castSucc).symm (hlam_pt ik.succ).symm = seg ik := by
        ext u; exact hlam₀_seg ik u
      rw [← hsub_ik, Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.subpath_cast_trans lam 0 (t ik.castSucc) (t ik.succ)
        lam.source.symm (hlam_pt ik.castSucc).symm (hlam_pt ik.succ).symm
  have hΓ_last := hΓ_at_t n le_rfl
  have hlast_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  have hΓ_tn : Γ (t (Fin.last n)) = whiskerMkQuotient H β := (congrArg Γ htn).trans hΓ1_eq
  rw [hlast_eq, hΓ_tn] at hΓ_last
  have hlam_eq_β : whiskerMkQuotient H lam = whiskerMkQuotient H β := by
    rw [hΓ_last]; apply WhiskerSpace.ext; simp only [whiskerMkQuotient_toQuotient]
    have hγ_tn : γ (t (Fin.last n)) = x := by rw [htn, γ.target]
    rw [← mkQuotient_cast H lam hγ_tn]
    have heq : (lam.subpath 0 (t (Fin.last n))).cast lam.source.symm
        (hlam_pt (Fin.last n)).symm = lam.cast rfl hγ_tn := by ext u; simp [htn]
    rw [heq]
  exact hsep_path lam hlam_maps hlam_pt ((whiskerMkQuotient_eq_iff H).mp hlam_eq_β)

/-- If `H ≤ π₁(X, x₀)` is closed in `π₁^{qtop}(X, x₀)`, then `whiskerProj x₀ H` has the unique
path-lifting property. -/
theorem hasUniquePathLifting_whiskerProj_of_isClosed_qtop {X : Type*} [TopologicalSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hH : IsClosed[qtopTopology x₀] (H : Set (FundamentalGroup X x₀))) :
    HasUniquePathLifting (whiskerProj x₀ H) :=
  hasUniquePathLifting_whiskerProj_of_isHomotopicallyPathHausdorffRel
    (isHomotopicallyPathHausdorffRel_of_isClosed_qtop hH)

/-- If `whiskerProj x₀ H` has the unique path-lifting property, then `X` is homotopically Hausdorff
relative to `H`. -/
theorem isHomotopicallyHausdorffRel_of_hasUniquePathLifting_whiskerProj {X : Type*}
    [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hupl : HasUniquePathLifting (whiskerProj x₀ H)) : IsHomotopicallyHausdorffRel X x₀ H := by
  rw [isHomotopicallyHausdorffRel_iff_forall_notMem]; intro x α g hg
  by_contra hnot; push Not at hnot
  let κ : Path x₀ x₀ := Quotient.out g.toPath
  have hg_mk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk κ) = g :=
    FundamentalGroup.fromPath_mk_out g
  let e₁ : WhiskerSpace x₀ H := whiskerMkQuotient H (κ.trans α)
  have he₁_ne : e₁ ≠ whiskerMkQuotient H α := fun heq ↦ by
    have hmem := (whiskerMkQuotient_eq_iff H).mp heq
    have hhom : Path.Homotopic.Quotient.mk ((κ.trans α).trans α.symm) =
        Path.Homotopic.Quotient.mk κ := by
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
    rw [hhom, hg_mk] at hmem; exact hg hmem
  let c_fun : I → WhiskerSpace x₀ H :=
    fun t ↦ if t < (1 : I) then standardPathLift H α t else e₁
  have hc_cont : Continuous c_fun := by
    rw [continuous_iff_continuousAt]; intro t₀
    by_cases ht₀ : t₀ < (1 : I)
    · refine (standardPathLift H α).continuous.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds ht₀] with t ht using ite_eq_left ht
    · have ht₀1 : t₀ = 1 := le_antisymm t₀.2.2 (not_lt.mp ht₀)
      subst ht₀1; rw [ContinuousAt, tendsto_def]; intro S hS
      have hc1 : c_fun 1 = e₁ := by simp [c_fun]
      rw [hc1] at hS
      obtain ⟨W, hWS, hW_open, he₁W⟩ := mem_nhds_iff.mp hS
      obtain ⟨U, hU_open, hxU, hUW⟩ := isOpen_whiskerSpace_iff.mp hW_open e₁ he₁W
      obtain ⟨d, hd_mem, hgd_H⟩ := hnot U hU_open (by simpa [e₁] using hxU)
      obtain ⟨γ, hγU, rfl⟩ := mem_pathLoopSubgroup_iff.mp hd_mem
      have hα_in_nhds : whiskerMkQuotient H α ∈ whiskerBasicNhds H e₁ U := by
        rw [whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient]
        change mkQuotient H α ∈ whiskerBasicOpen H (mkQuotient H (κ.trans α)) U
        rw [mem_whiskerBasicOpen_mkQuotient_iff]
        refine ⟨x, γ.symm, fun u ↦ by rw [Path.symm_apply]; exact hγU _, ?_⟩
        rw [mkQuotient_eq_iff]
        have hhom : Path.Homotopic.Quotient.mk (α.trans ((κ.trans α).trans γ.symm).symm) =
            (Path.Homotopic.Quotient.mk ((α.trans γ).trans α.symm)).trans
              (Path.Homotopic.Quotient.mk κ).symm := by
          simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
        rw [hhom, fromPath_trans, fromPath_symm, hg_mk]; exact hgd_H
      have hstd_pre : standardPathLift H α ⁻¹' whiskerBasicNhds H e₁ U ∈ 𝓝 (1 : I) :=
        ((isOpen_whiskerBasicNhds H e₁ hU_open hxU).preimage
          (standardPathLift H α).continuous).mem_nhds (by simpa using hα_in_nhds)
      refine mem_of_superset hstd_pre fun t ht ↦ hWS (hUW ?_)
      dsimp only [c_fun]; split_ifs <;> [exact ht; exact mem_whiskerBasicOpen_self hxU]
  let c : C(I, WhiskerSpace x₀ H) := ⟨c_fun, hc_cont⟩
  have hc0 : c 0 = whiskerBasepoint x₀ H := by
    change c_fun 0 = whiskerBasepoint x₀ H; simp [c_fun, zero_lt_one]
  have hc_proj : whiskerProj x₀ H ∘ c = α.toContinuousMap := by
    ext t; change whiskerProj x₀ H (c_fun t) = α t; dsimp only [c_fun]
    split_ifs with hlt
    · exact whiskerProj_standardPathLift H α t
    · have ht1 : t = 1 := le_antisymm t.2.2 (not_lt.mp hlt); subst ht1; simp [e₁]
  have hc_eq : c = (standardPathLift H α).toContinuousMap :=
    hupl (α.source.trans (whiskerProj_basepoint x₀ H).symm) hc0
      (standardPathLift H α).source hc_proj (funext fun t ↦ whiskerProj_standardPathLift H α t)
  have hc1_eq := DFunLike.congr_fun hc_eq 1
  simp only [c, c_fun, ContinuousMap.coe_mk, lt_irrefl, ↓reduceIte, Path.coe_toContinuousMap,
    (standardPathLift H α).target] at hc1_eq
  exact he₁_ne hc1_eq

/-- The endpoint projection `whiskerProj x₀ H` is a generalized covering map if and only if it has
the unique path-lifting property. -/
theorem isGeneralizedCoveringMap_whiskerProj_iff_hasUniquePathLifting {X : Type u}
    [TopologicalSpace X] {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    IsGeneralizedCoveringMap (whiskerProj x₀ H) (whiskerBasepoint x₀ H) x₀ ↔
      HasUniquePathLifting (whiskerProj x₀ H) := by
  rw [isGeneralizedCoveringMap_iff]; constructor
  · rintro ⟨hp, -, -, hlift⟩
    refine hasUniquePathLifting_whiskerProj_of_basepoint fun γ hγ0 γ₁ γ₂ hγ₁0 hγ₂0 hp₁ hp₂ ↦ ?_
    have _ : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
    have _ : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace'
    have _ : ContractibleSpace (ULift.{u} I) := Homeomorph.ulift.contractibleSpace
    have _ : LocallyPathConnectedSpace (ULift.{u} I) :=
      Homeomorph.ulift.symm.locallyPathConnectedSpace
    let downMap : C(ULift.{u} I, I) := ⟨ULift.down, continuous_uliftDown⟩
    let z₀ : ULift.{u} I := ⟨0⟩
    let g : C(ULift.{u} I, X) := γ.comp downMap
    have hrange_le : (FundamentalGroup.mapOfEq g hγ0).range ≤
        (FundamentalGroup.mapOfEq (whiskerProj x₀ H) hp).range := by
      rw [TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton g hγ0]; exact bot_le
    obtain ⟨_, _, huniq⟩ := hlift z₀ g hγ0 hrange_le
    have hl₁ : (γ₁.comp downMap) z₀ = whiskerBasepoint x₀ H ∧
        (whiskerProj x₀ H).comp (γ₁.comp downMap) = g :=
      ⟨hγ₁0, ContinuousMap.ext fun w ↦ congr_fun hp₁ w.down⟩
    have hl₂ : (γ₂.comp downMap) z₀ = whiskerBasepoint x₀ H ∧
        (whiskerProj x₀ H).comp (γ₂.comp downMap) = g :=
      ⟨hγ₂0, ContinuousMap.ext fun w ↦ congr_fun hp₂ w.down⟩
    have heq_ulift : γ₁.comp downMap = γ₂.comp downMap := (huniq _ hl₁).trans (huniq _ hl₂).symm
    apply ContinuousMap.ext; intro t; exact DFunLike.congr_fun heq_ulift ⟨t⟩
  · intro hupl
    have hrange := range_mapOfEq_whiskerProj_of_hasUniquePathLifting hupl
    refine ⟨whiskerProj_basepoint x₀ H, inferInstance, inferInstance, ?_⟩
    intro Z _ _ _ z₀ g hg hle
    have hle_H : (FundamentalGroup.mapOfEq g hg).range ≤ H := hrange ▸ hle
    have _ : PathConnectedSpace Z := PathConnectedSpace.of_locallyPathConnectedSpace
    let gl_fun : Z → WhiskerSpace x₀ H := fun z ↦
      whiskerMkQuotient H (((PathConnectedSpace.somePath z₀ z).map g.continuous).cast hg.symm rfl)
    have hgl_indep : ∀ {z : Z} (β : Path z₀ z),
        gl_fun z = whiskerMkQuotient H ((β.map g.continuous).cast hg.symm rfl) := fun {z} β ↦ by
      dsimp only [gl_fun]; rw [whiskerMkQuotient_eq_iff]
      let α_z : Path z₀ z := PathConnectedSpace.somePath z₀ z
      let ℓ : Path z₀ z₀ := α_z.trans β.symm
      have hmem_H : FundamentalGroup.mapOfEq g hg
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) ∈ H :=
        hle_H ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ), rfl⟩
      rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast] at hmem_H
      have hpath_eq : (ℓ.map g.continuous).cast hg.symm hg.symm =
          ((α_z.map g.continuous).cast hg.symm rfl).trans
            ((β.map g.continuous).cast hg.symm rfl).symm := by ext u; simp [ℓ, Path.trans_apply]
      rwa [← hpath_eq]
    have hgl_cont : Continuous gl_fun := by
      rw [continuous_iff_continuousAt]; intro z; rw [ContinuousAt, tendsto_def]; intro S hS
      obtain ⟨W, hWS, hW_open, hglW⟩ := mem_nhds_iff.mp hS
      obtain ⟨U, hU_open, hgzU, hUW⟩ := isOpen_whiskerSpace_iff.mp hW_open (gl_fun z) hglW
      have hVz_nhds : pathComponentIn (g ⁻¹' U) z ∈ 𝓝 z :=
        ((hU_open.preimage g.continuous).pathComponentIn z).mem_nhds
          (mem_pathComponentIn_self (by simpa [gl_fun] using hgzU))
      refine mem_of_superset hVz_nhds fun w ⟨δ, hδ⟩ ↦ hWS (hUW ?_)
      rw [hgl_indep ((PathConnectedSpace.somePath z₀ z).trans δ),
        whiskerBasicNhds_def, mem_preimage, whiskerMkQuotient_toQuotient]
      change mkQuotient H _ ∈ whiskerBasicOpen H
        (mkQuotient H (((PathConnectedSpace.somePath z₀ z).map g.continuous).cast hg.symm rfl)) U
      rw [mem_whiskerBasicOpen_mkQuotient_iff]
      refine ⟨g w, δ.map g.continuous, fun u ↦ hδ u, ?_⟩; congr 1; ext u; simp [Path.trans_apply]
    refine ⟨⟨gl_fun, hgl_cont⟩, ⟨?_, ContinuousMap.ext fun _ ↦ whiskerProj_mkQuotient H _⟩, ?_⟩
    · change gl_fun z₀ = whiskerBasepoint x₀ H
      rw [hgl_indep (Path.refl z₀), ← whiskerMkQuotient_refl H]
      apply WhiskerSpace.ext; simp only [whiskerMkQuotient_toQuotient]
      rw [← mkQuotient_cast H (((Path.refl z₀).map g.continuous).cast hg.symm rfl) hg.symm]
      congr 1; ext u; exact hg
    · rintro gl' ⟨hgl'0, hgl'_comp⟩; apply ContinuousMap.ext; intro z
      let α : Path z₀ z := PathConnectedSpace.somePath z₀ z
      let γ : Path x₀ (g z) := (α.map g.continuous).cast hg.symm rfl
      let c₁ : C(I, WhiskerSpace x₀ H) := (α.map gl'.continuous).toContinuousMap
      let c₂ : C(I, WhiskerSpace x₀ H) := (standardPathLift H γ).toContinuousMap
      have hc₁0 : c₁ 0 = whiskerBasepoint x₀ H := by
        change gl' (α 0) = whiskerBasepoint x₀ H; rw [α.source, hgl'0]
      have hc₁_proj : whiskerProj x₀ H ∘ c₁ = γ.toContinuousMap := by
        ext u; change ((whiskerProj x₀ H).comp gl') (α u) = g (α u); rw [hgl'_comp]
      have hc_eq : c₁ = c₂ :=
        hupl (γ.source.trans (whiskerProj_basepoint x₀ H).symm) hc₁0
          (standardPathLift H γ).source hc₁_proj (funext fun u ↦ whiskerProj_standardPathLift H γ u)
      have h1 := DFunLike.congr_fun hc_eq 1
      change gl' (α 1) = standardPathLift H γ 1 at h1
      rw [α.target, (standardPathLift H γ).target] at h1; exact h1

/-- If `whiskerProj x₀ H` is a generalized covering map, then `X` is homotopically Hausdorff
relative to `H`. -/
theorem isHomotopicallyHausdorffRel_of_isGeneralizedCoveringMap_whiskerProj {X : Type u}
    [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (h : IsGeneralizedCoveringMap (whiskerProj x₀ H) (whiskerBasepoint x₀ H) x₀) :
    IsHomotopicallyHausdorffRel X x₀ H :=
  isHomotopicallyHausdorffRel_of_hasUniquePathLifting_whiskerProj
    ((isGeneralizedCoveringMap_whiskerProj_iff_hasUniquePathLifting H).mp h)

/-- If `X` is homotopically path-Hausdorff relative to `H`, then `whiskerProj x₀ H` is a
generalized covering map. -/
theorem isGeneralizedCoveringMap_whiskerProj_of_isHomotopicallyPathHausdorffRel {X : Type u}
    [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (h : IsHomotopicallyPathHausdorffRel X x₀ H) :
    IsGeneralizedCoveringMap (whiskerProj x₀ H) (whiskerBasepoint x₀ H) x₀ :=
  (isGeneralizedCoveringMap_whiskerProj_iff_hasUniquePathLifting H).mpr
    (hasUniquePathLifting_whiskerProj_of_isHomotopicallyPathHausdorffRel h)

/-! ### Counterexamples to generalized covering lifting without Peano test domains -/

/-- Variant of `IsGeneralizedCoveringMap` omitting `[ConnectedSpace Z]` and
`[LocallyPathConnectedSpace Z]` on the test space `Z`. -/
def UnrepairedIsGeneralizedCoveringMap {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] (p : C(E, X)) (e₀ : E) (x₀ : X) : Prop :=
  ∃ hp : p e₀ = x₀, ConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
    ∀ {Z : Type u} [TopologicalSpace Z] (z₀ : Z) (g : C(Z, X)) (hg : g z₀ = x₀),
      (FundamentalGroup.mapOfEq g hg).range ≤ (FundamentalGroup.mapOfEq p hp).range →
      ∃! gl : C(Z, E), gl z₀ = e₀ ∧ p.comp gl = g

/-- Definitional unfolding of `UnrepairedIsGeneralizedCoveringMap`. -/
theorem unrepairedIsGeneralizedCoveringMap_def {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] (p : C(E, X)) (e₀ : E) (x₀ : X) :
    UnrepairedIsGeneralizedCoveringMap p e₀ x₀ =
      (∃ hp : p e₀ = x₀, ConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
        ∀ {Z : Type u} [TopologicalSpace Z] (z₀ : Z) (g : C(Z, X)) (hg : g z₀ = x₀),
          (FundamentalGroup.mapOfEq g hg).range ≤ (FundamentalGroup.mapOfEq p hp).range →
          ∃! gl : C(Z, E), gl z₀ = e₀ ∧ p.comp gl = g) := by rfl

/-- Unfolding equivalence for `UnrepairedIsGeneralizedCoveringMap`. -/
@[simp, grind =]
theorem unrepairedIsGeneralizedCoveringMap_iff {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] {p : C(E, X)} {e₀ : E} {x₀ : X} :
    UnrepairedIsGeneralizedCoveringMap p e₀ x₀ ↔
      ∃ hp : p e₀ = x₀, ConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
        ∀ {Z : Type u} [TopologicalSpace Z] (z₀ : Z) (g : C(Z, X)) (hg : g z₀ = x₀),
          (FundamentalGroup.mapOfEq g hg).range ≤ (FundamentalGroup.mapOfEq p hp).range →
          ∃! gl : C(Z, E), gl z₀ = e₀ ∧ p.comp gl = g := by rfl

private theorem isCoveringMap_whiskerProj_circle_bot :
    IsCoveringMap (whiskerProj (1 : Circle) ⊥) := by
  have _ : ContractibleSpace ℝ := RealTopologicalVectorSpace.contractibleSpace
  have _ : LocallyPathConnectedSpace (univ : Set ℝ) := convex_univ.locallyPathConnectedSpace'
  have _ : LocallyPathConnectedSpace ℝ := (Homeomorph.Set.univ ℝ).locallyPathConnectedSpace
  have hcov_bot : IsCoveringSubgroup (⊥ : Subgroup (FundamentalGroup Circle 1)) := by
    rw [isCoveringSubgroup_iff]
    exact ⟨ℝ, inferInstance, 0, Circle.exp, Circle.exp_zero, Circle.isCoveringMap_exp,
      TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton Circle.exp Circle.exp_zero⟩
  have hsurj : Function.Surjective Circle.exp := fun z ↦ by
    obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective z
    exact ⟨2 * Real.pi * t, (TauCeti.unitToCircle_apply t).symm.trans ht⟩
  have _ : ConnectedSpace Circle := hsurj.connectedSpace Circle.exp.continuous
  have _ : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap hsurj).locallyPathConnectedSpace
  obtain ⟨𝒰, h𝒰, hspan⟩ := (isCoveringSubgroup_iff_exists_spanierSubgroup_le
    (⊥ : Subgroup (FundamentalGroup Circle 1))).mp hcov_bot
  exact isCoveringMap_whiskerProj_of_spanierSubgroup_le h𝒰 hspan

private theorem hasUniquePathLifting_whiskerProj_circle_bot :
    HasUniquePathLifting (whiskerProj (1 : Circle) ⊥) := by
  rw [hasUniquePathLifting_iff]; intro e γ _ γ₁ γ₂ h₁ h₂ hp₁ hp₂
  exact DFunLike.coe_injective <|
    isCoveringMap_whiskerProj_circle_bot.eq_of_comp_eq γ₁.continuous γ₂.continuous
      (hp₁.trans hp₂.symm) 0 (h₁.trans h₂.symm)

/-- On the Peano space `(Circle, 1)`, the universal whisker projection `whiskerProj (1 : Circle) ⊥`
satisfies the repaired predicate `IsGeneralizedCoveringMap`. -/
theorem isGeneralizedCoveringMap_whiskerProj_circle_bot :
    IsGeneralizedCoveringMap (whiskerProj (1 : Circle) ⊥) (whiskerBasepoint (1 : Circle) ⊥)
      (1 : Circle) :=
  (isGeneralizedCoveringMap_whiskerProj_iff_hasUniquePathLifting ⊥).mpr
    hasUniquePathLifting_whiskerProj_circle_bot

/-- Without connectedness on the test space `Z`, `whiskerProj (1 : Circle) ⊥` fails
`UnrepairedIsGeneralizedCoveringMap`: the constant map `Bool → Circle` at `1` admits two distinct
pointed continuous lifts on `Z = Bool`. -/
theorem not_unrepairedIsGeneralizedCoveringMap_circle_of_bool :
    ¬ UnrepairedIsGeneralizedCoveringMap
        (whiskerProj (1 : Circle) ⊥) (whiskerBasepoint (1 : Circle) ⊥) (1 : Circle) := by
  rintro ⟨hp, -, -, hlift⟩
  have _ : Subsingleton (FundamentalGroup Bool false) := by
    rw [TauCeti.subsingleton_fundamentalGroup_iff]; intro γ
    have hconst : γ = Path.refl false := by
      ext t
      have hconn : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
      exact hconn.subsingleton (mem_range_self t) ⟨0, γ.source⟩
    rw [hconst]
  let g : C(Bool, Circle) := ContinuousMap.const Bool 1
  have hg : g false = 1 := rfl
  have hrange_le : (FundamentalGroup.mapOfEq g hg).range ≤
      (FundamentalGroup.mapOfEq (whiskerProj (1 : Circle) ⊥) hp).range := by
    rw [TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton g hg]; exact bot_le
  obtain ⟨_, _, huniq⟩ := hlift false g hg hrange_le
  have _ : Nontrivial (FundamentalGroup Circle 1) := Circle.nontrivial_fundamentalGroup 1
  obtain ⟨k, hk_ne⟩ := exists_ne (1 : FundamentalGroup Circle 1)
  let ℓ : Path (1 : Circle) (1 : Circle) := Quotient.out k.toPath
  have hℓ_mk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = k :=
    FundamentalGroup.fromPath_mk_out k
  let e₁ : WhiskerSpace (1 : Circle) ⊥ := whiskerMkQuotient ⊥ ℓ
  have he₁_ne : e₁ ≠ whiskerBasepoint (1 : Circle) ⊥ := by
    intro heq
    rw [← whiskerMkQuotient_refl ⊥, whiskerMkQuotient_eq_iff, Subgroup.mem_bot, Path.refl_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, hℓ_mk] at heq
    exact hk_ne heq
  let gl₁ : C(Bool, WhiskerSpace (1 : Circle) ⊥) :=
    ContinuousMap.const Bool (whiskerBasepoint (1 : Circle) ⊥)
  let gl₂ : C(Bool, WhiskerSpace (1 : Circle) ⊥) :=
    ⟨fun b ↦ if b then e₁ else whiskerBasepoint (1 : Circle) ⊥, continuous_of_discreteTopology⟩
  have hl₁ : gl₁ false = whiskerBasepoint (1 : Circle) ⊥ ∧
      (whiskerProj (1 : Circle) ⊥).comp gl₁ = g :=
    ⟨rfl, ContinuousMap.ext fun _ ↦ whiskerProj_basepoint (1 : Circle) ⊥⟩
  have hl₂ : gl₂ false = whiskerBasepoint (1 : Circle) ⊥ ∧
      (whiskerProj (1 : Circle) ⊥).comp gl₂ = g :=
    ⟨rfl, ContinuousMap.ext fun b ↦ by cases b <;> simp [gl₂, e₁, g]⟩
  exact he₁_ne (DFunLike.congr_fun ((huniq gl₁ hl₁).trans (huniq gl₂ hl₂).symm) true).symm

/-- Without local path-connectedness on a connected test space `Z`, continuous lifting along
`whiskerProj (1 : Circle) ⊥` fails: the quotient map `TauCeti.WarsawCircle → Circle` admits no
continuous lift to `WhiskerSpace (1 : Circle) ⊥`. -/
theorem warsawCircle_quotient_no_lift_to_whiskerSpace :
    ¬ ∃ gl : C(TauCeti.WarsawCircle, WhiskerSpace (1 : Circle) ⊥),
        ∀ y : TauCeti.WarsawCircle, whiskerProj (1 : Circle) ⊥ (gl y) =
          TauCeti.warsawQuotientHomeomorphCircle (Quotient.mk TauCeti.warsawCollapseSetoid y) := by
  rintro ⟨gl, hgl⟩
  have he : Circle.exp 0 = whiskerProj (1 : Circle) ⊥ (whiskerBasepoint (1 : Circle) ⊥) := by
    rw [Circle.exp_zero, whiskerProj_basepoint]
  have hrange_bot : (FundamentalGroup.map (whiskerProj (1 : Circle) ⊥)
      (whiskerBasepoint (1 : Circle) ⊥)).range = ⊥ := by
    rw [TauCeti.FundamentalGroup.map_range_eq_bot_iff]; intro q
    rw [← FundamentalGroup.mapOfEq_fromPath_eq_one_iff (whiskerProj (1 : Circle) ⊥)
      (whiskerProj_basepoint (1 : Circle) ⊥) q]
    have hr := range_mapOfEq_whiskerProj_of_hasUniquePathLifting
      hasUniquePathLifting_whiskerProj_circle_bot
    exact Subgroup.mem_bot.mp ((SetLike.ext_iff.mp hr _).mp
      ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q), rfl⟩)
  have hle : (FundamentalGroup.map (whiskerProj (1 : Circle) ⊥)
      (whiskerBasepoint (1 : Circle) ⊥)).range ≤
      (FundamentalGroup.mapOfEq ⟨⇑Circle.exp, Circle.isCoveringMap_exp.continuous⟩ he).range := by
    rw [hrange_bot]; exact bot_le
  obtain ⟨Φ, ⟨-, hΦ_comp⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le he hle
  refine TauCeti.warsawCircle_quotient_no_lift TauCeti.warsawQuotientHomeomorphCircle
    ⟨fun y ↦ Φ (gl y) / (2 * Real.pi), (Φ.continuous.comp gl.continuous).div_const _, fun y ↦ ?_⟩
  have htwo_pi : (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ htwo_pi]
  exact (congr_fun hΦ_comp (gl y)).trans (hgl y)

end Papers.arxiv_2302_13746
