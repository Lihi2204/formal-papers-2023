module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Normed.LindenstraussSpace
public import PaperLib.Topology.ContinuousMap.MichaelSelection
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2311_15818.SubspaceIntersection

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# $\mathcal{A}$-$C$-Subspaces in Spaces of Continuous and Bochner Integrable Functions

Formalizes Subsection 2.2 (Theorems 2.11 and 2.14, Corollaries 2.12 and 2.13, and Proposition 2.15;
`\label{T5}`, `\label{C1}`, `\label{T6}`, `\label{P3}`) of Das and Paul (`arXiv:2311.15818v2`).

## Main declarations

* Continuous-function pullback subspaces and selection theorems: `pullbackCLM`,
  `pullbackLinearIsometry`, `pullbackVanishingAtSubmodule`, `vanishingOnSubmodule`,
  `theorem_2_11`, `corollary_2_12`, `corollary_2_13_a`.
* `C(T, Y)` into `ℓ_∞(T, X)`: `continuousMapToLpTopLinearIsometry`, `continuousMapRangeInLpTop`,
  `continuousMapSubmoduleToLpTopLinearIsometry`, `continuousMapSubmoduleRangeInLpTop`,
  `theorem_2_14`, `corollary_2_13_b`.
* Bochner `L₁` conditional-expectation subspaces: `lpSubmoduleLinearIsometry`, `lpSubmoduleRange`,
  `proposition_2_15`.

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Subsection 2.2:
  - Theorem 2.11 (`\label{T5}`, lines 399–408): `theorem_2_11`.
  - Corollary 2.12 (`\label{C1}`, lines 410–421): `corollary_2_12`.
  - Corollary 2.13 (lines 425–430): `corollary_2_13_a`, `corollary_2_13_b`.
  - Theorem 2.14 (`\label{T6}`, lines 434–446): `theorem_2_14`.
  - Proposition 2.15 (`\label{P3}`, lines 451–453): `proposition_2_15`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2311_15818

section ContinuousPullbacks

/-- Precomposition `ψ^* : C(S, X) →L[ℝ] C(K, X)` with `ψ : C(K, S)` between compact spaces. -/
noncomputable def pullbackCLM {K S : Type*} (X : Type*) [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [CompactSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ψ : C(K, S)) : C(S, X) →L[ℝ] C(K, X) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ψ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun f ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun k ↦ f.norm_coe_le_norm (ψ k)

@[simp, grind =]
theorem pullbackCLM_apply {K S : Type*} (X : Type*) [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [CompactSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ψ : C(K, S)) (f : C(S, X)) : pullbackCLM X ψ f = f.comp ψ := by simp [pullbackCLM]

/-- When `ψ : C(K, S)` is surjective between compact spaces, `ψ^* : C(S, X) →ₗᵢ[ℝ] C(K, X)` is a
linear isometry. -/
@[expose] noncomputable def pullbackLinearIsometry {K S : Type*} (X : Type*) [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace S] [CompactSpace S] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ψ : C(K, S)) (hψ : Function.Surjective ψ) : C(S, X) →ₗᵢ[ℝ] C(K, X) where
  toFun := fun f ↦ f.comp ψ
  map_add' := fun _ _ ↦ rfl; map_smul' := fun _ _ ↦ rfl
  norm_map' := fun f ↦ le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun k ↦ f.norm_coe_le_norm (ψ k))
    ((ContinuousMap.norm_le _ (norm_nonneg (f.comp ψ))).mpr fun s ↦ by
      obtain ⟨k, rfl⟩ := hψ s; exact (f.comp ψ).norm_coe_le_norm k)

@[simp, grind =]
theorem pullbackLinearIsometry_apply {K S : Type*} (X : Type*) [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace S] [CompactSpace S] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ψ : C(K, S)) (hψ : Function.Surjective ψ) (f : C(S, X)) :
    pullbackLinearIsometry X ψ hψ f = f.comp ψ := rfl

/-- The subspace `M = {ψ^* f : f ∈ C(S, X), f y₀ = 0}` of `C(K, X)`. -/
def pullbackVanishingAtSubmodule {K S : Type*} (X : Type*) [TopologicalSpace K]
    [TopologicalSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ψ : C(K, S)) (y₀ : S) : Submodule ℝ C(K, X) where
  carrier := {g : C(K, X) | ∃ f : C(S, X), f y₀ = 0 ∧ f.comp ψ = g}
  zero_mem' := ⟨0, rfl, by ext; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f₁, h₁, rfl⟩ ⟨f₂, h₂, rfl⟩; exact ⟨f₁ + f₂, by simp [h₁, h₂], by ext; rfl⟩
  smul_mem' := by rintro c _ ⟨f, hf, rfl⟩; exact ⟨c • f, by simp [hf], by ext; rfl⟩

/-- The subspace `M = {f ∈ C(T, X) : ∀ s ∈ S, f s = 0}` of functions vanishing on `S`. -/
def vanishingOnSubmodule {T : Type*} (X : Type*) [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set T) : Submodule ℝ C(T, X) where
  carrier := {f : C(T, X) | ∀ s ∈ S, f s = 0}
  zero_mem' := fun _ _ ↦ rfl; add_mem' := fun hf hg s hs ↦ by simp [hf s hs, hg s hs]
  smul_mem' := fun {c} {f} hf s hs ↦ by simp [hf s hs]

end ContinuousPullbacks

section PullbackSelection

private lemma equicontinuous_on_compact {S E : Type*} [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup E] {B : Set C(S, E)} (hB_comp : IsCompact B)
    (y₀ : S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ f ∈ B, dist (f y) (f y₀) ≤ 3 * ε / 4 := by
  obtain ⟨I, hI_cov⟩ := hB_comp.elim_finite_subcover
    (fun f : C(S, E) ↦ Metric.ball f (ε / 4)) (fun _ ↦ Metric.isOpen_ball)
    fun f _ ↦ mem_iUnion.mpr ⟨f, Metric.mem_ball_self (by positivity)⟩
  have hfin : ∀ᶠ y in 𝓝 y₀, ∀ f ∈ I, dist (f y) (f y₀) < ε / 4 := by
    rw [eventually_all_finset]
    exact fun f _ ↦
      (f.continuous.tendsto y₀).eventually (Metric.ball_mem_nhds (f y₀) (by positivity))
  refine hfin.mono fun y hy f hfB ↦ ?_
  obtain ⟨fi, hfiI, hffi⟩ := mem_iUnion₂.mp (hI_cov hfB)
  rw [Metric.mem_ball, dist_eq_norm] at hffi
  linarith [dist_triangle4 (f y) (fi y) (fi y₀) (f y₀), hy fi hfiI,
    (dist_eq_norm (f y) (fi y)).symm ▸ lt_of_le_of_lt ((f - fi).norm_coe_le_norm y) hffi,
    (dist_comm (fi y₀) (f y₀)).trans (dist_eq_norm (f y₀) (fi y₀)) ▸
      lt_of_le_of_lt ((f - fi).norm_coe_le_norm y₀) hffi]

private lemma lsc_ballInter_of_equicontinuous {T E : Type*} {X : Type u}
    [TopologicalSpace T] [CompactSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : NormedSpace.IsLindenstraussSpace X) (ι : E →ₗᵢ[ℝ] X)
    {B : Set C(T, E)} (hB_comp : IsCompact B) (r : C(T, E) → ℝ)
    (hr_nonneg : ∀ f ∈ B, 0 ≤ r f)
    (hne : ∀ t : T, (⋂ f ∈ B, Metric.closedBall (f t) (r f)).Nonempty)
    (hproj : ∀ (t : T) (x₀ : X) (a : E),
      ∃ y₀ : E, (∀ f ∈ B, ‖y₀ - f t‖ ≤ ‖x₀ - ι (f t)‖) ∧ ‖y₀ - a‖ ≤ ‖x₀ - ι a‖) :
    SetValuedMap.IsLowerSemicontinuous (fun t ↦ ⋂ f ∈ B, Metric.closedBall (f t) (r f)) := by
  rw [SetValuedMap.isLowerSemicontinuous_iff_metric]
  intro t₀ a ha ε hε
  refine (equicontinuous_on_compact hB_comp t₀ hε).mono fun t ht ↦ ?_
  let c : Option B → X := fun o ↦ o.elim (ι a) fun f ↦ ι (f.1 t)
  let rad : Option B → ℝ := fun o ↦ o.elim (3 * ε / 4) fun f ↦ r f.1
  have hc_comp : IsCompact (c '' Set.univ) := by
    rw [show c '' Set.univ = insert (ι a) ((fun f : C(T, E) ↦ ι (f t)) '' B) by
      ext x; simp only [c, Set.image_univ, Set.mem_range, Option.exists, Option.elim_none,
        Option.elim_some, Set.mem_insert_iff, Set.mem_image, Subtype.exists, exists_prop]; tauto]
    rw [show (fun f : C(T, E) ↦ ι (f t)) '' B = ι '' ((fun f : C(T, E) ↦ f t) '' B) from
      (Set.image_image _ _ _).symm]
    exact ((hB_comp.image (continuous_eval_const t)).image ι.continuous).insert (ι a)
  have h34 : 0 ≤ 3 * ε / 4 := by linarith
  have hpair : ∀ o₁ ∈ (Set.univ : Set (Option B)), ∀ o₂ ∈ (Set.univ : Set (Option B)),
      (Metric.closedBall (c o₁) (rad o₁) ∩ Metric.closedBall (c o₂) (rad o₂)).Nonempty := by
    intro o₁ _ o₂ _
    have hcross : ∀ f : B, ‖ι a - ι (f.1 t)‖ ≤ 3 * ε / 4 + r f.1 := fun f ↦ by
      have ha_f : ‖ι a - ι (f.1 t₀)‖ ≤ r f.1 := by
        rw [← map_sub, ι.norm_map]
        simpa [Metric.mem_closedBall, dist_eq_norm] using mem_iInter₂.mp ha f.1 f.2
      have hft : ‖ι (f.1 t₀) - ι (f.1 t)‖ ≤ 3 * ε / 4 := by
        rw [← map_sub, ι.norm_map, ← dist_eq_norm, dist_comm]; exact ht f.1 f.2
      calc ‖ι a - ι (f.1 t)‖
          = ‖(ι a - ι (f.1 t₀)) + (ι (f.1 t₀) - ι (f.1 t))‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖ι a - ι (f.1 t₀)‖ + ‖ι (f.1 t₀) - ι (f.1 t)‖ := norm_add_le _ _
        _ ≤ 3 * ε / 4 + r f.1 := by linarith
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact ⟨ι a, Metric.mem_closedBall_self h34, Metric.mem_closedBall_self h34⟩
      | some f =>
        exact NormedSpace.nonempty_closedBall_inter_closedBall_iff.mpr
          ⟨h34, hr_nonneg f.1 f.2, hcross f⟩
    | some f₁ =>
      cases o₂ with
      | none =>
        refine NormedSpace.nonempty_closedBall_inter_closedBall_iff.mpr ?_
        dsimp only [c, rad, Option.elim_none, Option.elim_some]
        exact ⟨hr_nonneg f₁.1 f₁.2, h34, by rw [norm_sub_rev]; linarith [hcross f₁]⟩
      | some f₂ =>
        obtain ⟨z, hz⟩ := hne t
        refine ⟨ι z, ?_, ?_⟩
        · have h1 := mem_iInter₂.mp hz f₁.1 f₁.2; dsimp only [c, rad, Option.elim_some]
          rw [Metric.mem_closedBall, dist_eq_norm] at h1 ⊢; rwa [← map_sub, ι.norm_map]
        · have h2 := mem_iInter₂.mp hz f₂.1 f₂.2; dsimp only [c, rad, Option.elim_some]
          rw [Metric.mem_closedBall, dist_eq_norm] at h2 ⊢; rwa [← map_sub, ι.norm_map]
  obtain ⟨x₀, hx₀⟩ := hX.nonempty_biInter_closedBall_of_isCompact_image hc_comp hpair
  obtain ⟨y₀, hy₀_B, hy₀_a⟩ := hproj t x₀ a
  refine ⟨y₀, mem_iInter₂.mpr fun f hfB ↦ ?_, ?_⟩
  · have h2 : ‖x₀ - ι (f t)‖ ≤ r f := by
      simpa [c, rad, Metric.mem_closedBall, dist_eq_norm] using
        mem_iInter₂.mp hx₀ (some ⟨f, hfB⟩) trivial
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hy₀_B f hfB).trans h2
  · have h2 : ‖x₀ - ι a‖ ≤ 3 * ε / 4 := by
      simpa [c, rad, Metric.mem_closedBall, dist_eq_norm] using mem_iInter₂.mp hx₀ none trivial
    rw [Metric.mem_ball, dist_eq_norm]; linarith

private lemma ballInterCorrespondence_props {K S : Type*} {X : Type u}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : NormedSpace.IsLindenstraussSpace X) (ψ : C(K, S)) (hψ : Function.Surjective ψ)
    (g : C(K, X)) {B : Set C(S, X)} (hB_comp : IsCompact B) :
    let F : S → Set X := fun y ↦ ⋂ f ∈ B, Metric.closedBall (f y) ‖g - f.comp ψ‖
    (∀ y, (F y).Nonempty) ∧ (∀ y, IsClosed (F y)) ∧ (∀ y, Convex ℝ (F y)) ∧
      SetValuedMap.IsLowerSemicontinuous F := by
  intro F
  have hne : ∀ y : S, (F y).Nonempty := fun y ↦ by
    obtain ⟨k, rfl⟩ := hψ y
    refine hX.nonempty_biInter_closedBall_of_isCompact_image
      (hB_comp.image (continuous_eval_const (ψ k))) fun f₁ _ f₂ _ ↦ ⟨g k, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact (g - f₁.comp ψ).norm_coe_le_norm k
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact (g - f₂.comp ψ).norm_coe_le_norm k
  exact ⟨hne, fun _ ↦ isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall,
    fun _ ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _,
    lsc_ballInter_of_equicontinuous hX LinearIsometry.id hB_comp _ (fun _ _ ↦ norm_nonneg _) hne
      fun _ x₀ _ ↦ ⟨x₀, fun _ _ ↦ le_rfl, le_rfl⟩⟩

/-- **Theorem 2.11 (`\label{T5}`)**: If `X` is a Lindenstrauss Banach space and `ψ : C(K, S)` is a
continuous surjection between compact Hausdorff spaces, then the range `ψ^* C(S, X)` is a
`nonemptyCompactSubsets`-`C`-subspace of `C(K, X)`. -/
theorem theorem_2_11 {K S : Type*} {X : Type u}
    [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : NormedSpace.IsLindenstraussSpace X) (ψ : C(K, S)) (hψ : Function.Surjective ψ) :
    IsACSubspace C(K, X) (LinearMap.range (pullbackCLM X ψ).toLinearMap)
      (nonemptyCompactSubsets (LinearMap.range (pullbackCLM X ψ).toLinearMap)) := by
  intro g A hA; rw [mem_nonemptyCompactSubsets_iff] at hA
  let e : C(S, X) ≃ₗᵢ[ℝ] LinearMap.range (pullbackCLM X ψ).toLinearMap :=
    (pullbackLinearIsometry X ψ hψ).equivRange
  obtain ⟨hne, hclosed, hconv, hlsc⟩ :=
    ballInterCorrespondence_props hX ψ hψ g (hA.2.image e.symm.continuous)
  obtain ⟨h, hh⟩ := SetValuedMap.exists_continuous_selection_of_compactSpace hne hclosed hconv hlsc
  refine ⟨⟨h.comp ψ, ⟨h, rfl⟩⟩, fun a ↦ (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun k ↦ ?_⟩
  have hmem := mem_iInter₂.mp (hh (ψ k)) (e.symm a.1) ⟨a.1, a.2, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  change ‖h (ψ k) - a.1.1 k‖ ≤ ‖g - a.1.1‖
  rwa [← (congrArg Subtype.val (e.apply_symm_apply a.1) : (e.symm a.1).comp ψ = a.1.1)]

/-- **Corollary 2.12 (`\label{C1}`)**: Under the hypotheses of Theorem 2.11, for a fixed point
`y₀ : S`, the subspace `M = {ψ^* f : f ∈ C(S, X), f y₀ = 0}` is a `nonemptyCompactSubsets`-`C`-
subspace of `C(K, X)`. -/
theorem corollary_2_12 {K S : Type*} {X : Type u}
    [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : NormedSpace.IsLindenstraussSpace X)
    (ψ : C(K, S)) (hψ : Function.Surjective ψ) (y₀ : S) :
    IsACSubspace C(K, X) (pullbackVanishingAtSubmodule X ψ y₀)
      (nonemptyCompactSubsets (pullbackVanishingAtSubmodule X ψ y₀)) := by
  intro g A hA; rw [mem_nonemptyCompactSubsets_iff] at hA
  let e : C(S, X) ≃ₗᵢ[ℝ] LinearMap.range (pullbackCLM X ψ).toLinearMap :=
    (pullbackLinearIsometry X ψ hψ).equivRange
  let ι : pullbackVanishingAtSubmodule X ψ y₀ →ₗᵢ[ℝ]
      LinearMap.range (pullbackCLM X ψ).toLinearMap :=
    { toFun := fun a ↦ ⟨a.1, by rcases a.2 with ⟨f, _, hf⟩; exact ⟨f, hf⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  let B : Set C(S, X) := (fun a : pullbackVanishingAtSubmodule X ψ y₀ ↦ e.symm (ι a)) '' A
  have hB_van : ∀ f ∈ B, f y₀ = 0 := by
    rintro _ ⟨a, _, rfl⟩; rcases a.2 with ⟨f, hfy₀, hfeq⟩
    have hfe : e.symm (ι a) = f := by
      rw [← (Subtype.ext hfeq : (⟨f.comp ψ, ⟨f, rfl⟩⟩ :
        LinearMap.range (pullbackCLM X ψ).toLinearMap) = ι a)]
      exact e.symm_apply_apply f
    change (e.symm (ι a)) y₀ = 0; rw [hfe, hfy₀]
  obtain ⟨hne, hclosed, hconv, hlsc⟩ :=
    ballInterCorrespondence_props hX ψ hψ g (hA.2.image (e.symm.continuous.comp ι.continuous))
  obtain ⟨h, hh, hhy₀⟩ := SetValuedMap.exists_continuous_selection_eq_of_compactSpace
    hne hclosed hconv hlsc (mem_iInter₂.mpr fun f hfB ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, hB_van f hfB, sub_zero, norm_zero]
      exact norm_nonneg _)
  refine ⟨⟨h.comp ψ, ⟨h, hhy₀, rfl⟩⟩, fun a ↦ (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    fun k ↦ ?_⟩
  have hea : (e.symm (ι a.1)).comp ψ = a.1.1 := congrArg Subtype.val (e.apply_symm_apply (ι a.1))
  have hmem := mem_iInter₂.mp (hh (ψ k)) (e.symm (ι a.1)) ⟨a.1, a.2, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  change ‖h (ψ k) - a.1.1 k‖ ≤ ‖g - a.1.1‖; rwa [← hea]

/-- **Corollary 2.13(a)**: If `X` is a Lindenstrauss Banach space, `T` is compact Hausdorff, and
`S ⊆ T` is closed, then `{f ∈ C(T, X) : f|_S = 0}` is a `nonemptyCompactSubsets`-`C`-subspace of
`C(T, X)`. -/
theorem corollary_2_13_a {T : Type*} {X : Type u}
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : NormedSpace.IsLindenstraussSpace X) {S : Set T} (hS : IsClosed S) :
    IsACSubspace C(T, X) (vanishingOnSubmodule X S)
      (nonemptyCompactSubsets (vanishingOnSubmodule X S)) := by
  classical
  intro g A hA; rw [mem_nonemptyCompactSubsets_iff] at hA
  let B : Set C(T, X) := Subtype.val '' A
  let F₀ : T → Set X := fun t ↦ ⋂ f ∈ B, Metric.closedBall (f t) ‖g - f‖
  obtain ⟨hne₀, _, _, hlsc₀⟩ := ballInterCorrespondence_props hX (ContinuousMap.id T)
    Function.surjective_id g (hA.2.image continuous_subtype_val)
  let F : T → Set X := fun t ↦ if t ∈ S then {0} else F₀ t
  have hlsc : SetValuedMap.IsLowerSemicontinuous F := by
    intro U hU
    by_cases h0U : (0 : X) ∈ U
    · have heq : {t : T | (F t ∩ U).Nonempty} = {t : T | (F₀ t ∩ U).Nonempty} := by
        ext t; dsimp only [F]; by_cases htS : t ∈ S
        · simp only [htS, ↓reduceIte, Set.mem_ofPred_eq]
          refine ⟨fun _ ↦ ⟨0, mem_iInter₂.mpr fun _ ⟨a, _, hf⟩ ↦ ?_, h0U⟩, fun _ ↦ ⟨0, rfl, h0U⟩⟩
          rw [← hf, a.2 t htS, Metric.mem_closedBall, dist_self]; exact norm_nonneg _
        · simp [htS]
      rw [heq]; exact hlsc₀ U hU
    · have heq : {t : T | (F t ∩ U).Nonempty} = {t : T | (F₀ t ∩ U).Nonempty} \ S := by
        ext t; dsimp only [F]; by_cases htS : t ∈ S <;> simp [htS, h0U]
      rw [heq]; exact (hlsc₀ U hU).sdiff hS
  obtain ⟨h, hh⟩ := SetValuedMap.exists_continuous_selection_of_compactSpace
    (fun t ↦ by dsimp only [F]; split_ifs; exacts [⟨0, rfl⟩, hne₀ t])
    (fun t ↦ by
      dsimp only [F]; split_ifs
      · exact isClosed_singleton
      · exact isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall)
    (fun t ↦ by
      dsimp only [F]; split_ifs
      · exact convex_singleton 0
      · exact convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _) hlsc
  have hhS : ∀ s ∈ S, h s = 0 := fun s hs ↦ by
    have hmem := hh s; dsimp only [F] at hmem; simpa [hs] using hmem
  refine ⟨⟨h, hhS⟩, fun a ↦ (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_⟩
  change ‖h t - a.1.1 t‖ ≤ ‖g - a.1.1‖
  by_cases htS : t ∈ S
  · rw [hhS t htS, a.1.2 t htS, sub_self, norm_zero]; exact norm_nonneg _
  · have hmem := hh t; dsimp only [F] at hmem; simp only [htS, ↓reduceIte] at hmem
    have hball := mem_iInter₂.mp hmem a.1.1 ⟨a.1, a.2, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at hball

end PullbackSelection

section ContinuousIntoLInfty

/-- Canonical linear isometry `C(T, X) →ₗᵢ[ℝ] lp (fun _ : T ↦ X) ⊤` on a compact space `T`. -/
@[expose] noncomputable def continuousMapToLpTopLinearIsometry (T X : Type*) [TopologicalSpace T]
    [CompactSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X] :
    C(T, X) →ₗᵢ[ℝ] lp (fun _ : T ↦ X) ⊤ where
  toFun := fun f ↦
    ⟨fun t ↦ f t, memℓp_infty ⟨‖f‖, by rintro _ ⟨t, rfl⟩; exact f.norm_coe_le_norm t⟩⟩
  map_add' := fun _ _ ↦ by ext; rfl
  map_smul' := fun _ _ ↦ by ext; rfl
  norm_map' := fun f ↦ le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg f) fun t ↦ f.norm_coe_le_norm t)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦
      lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero
        (⟨fun s ↦ f s, memℓp_infty ⟨‖f‖, by rintro _ ⟨s, rfl⟩; exact f.norm_coe_le_norm s⟩⟩ :
          lp (fun _ : T ↦ X) ⊤) t)

@[simp, grind =]
theorem continuousMapToLpTopLinearIsometry_apply (T X : Type*) [TopologicalSpace T]
    [CompactSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X] (f : C(T, X)) (t : T) :
    continuousMapToLpTopLinearIsometry T X f t = f t := rfl

/-- The canonical range of `C(T, X)` inside `lp (fun _ : T ↦ X) ⊤`. -/
noncomputable def continuousMapRangeInLpTop (T X : Type*) [TopologicalSpace T] [CompactSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Submodule ℝ (lp (fun _ : T ↦ X) ⊤) :=
  LinearMap.range (continuousMapToLpTopLinearIsometry T X).toLinearMap

/-- Canonical linear isometry `C(T, Y) →ₗᵢ[ℝ] lp (fun _ : T ↦ X) ⊤` for a submodule `Y ≤ X`. -/
@[expose] noncomputable def continuousMapSubmoduleToLpTopLinearIsometry {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Type*) [TopologicalSpace T] [CompactSpace T]
    (Y : Submodule ℝ X) : C(T, Y) →ₗᵢ[ℝ] lp (fun _ : T ↦ X) ⊤ :=
  (continuousMapToLpTopLinearIsometry T X).comp
    ({ toFun := fun f ↦ ⟨fun t ↦ (f t : X), continuous_subtype_val.comp f.continuous⟩
       map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl
       map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl
       norm_map' := fun f ↦ le_antisymm
         ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t ↦ f.norm_coe_le_norm t)
         ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦
           (⟨fun s ↦ (f s : X), continuous_subtype_val.comp f.continuous⟩ :
             C(T, X)).norm_coe_le_norm t) } : C(T, Y) →ₗᵢ[ℝ] C(T, X))

@[simp, grind =]
theorem continuousMapSubmoduleToLpTopLinearIsometry_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Type*) [TopologicalSpace T] [CompactSpace T]
    (Y : Submodule ℝ X) (f : C(T, Y)) (t : T) :
    continuousMapSubmoduleToLpTopLinearIsometry T Y f t = (f t : X) := rfl

/-- The canonical range of `C(T, Y)` inside `lp (fun _ : T ↦ X) ⊤`. -/
noncomputable def continuousMapSubmoduleRangeInLpTop {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Type*) [TopologicalSpace T] [CompactSpace T]
    (Y : Submodule ℝ X) : Submodule ℝ (lp (fun _ : T ↦ X) ⊤) :=
  LinearMap.range (continuousMapSubmoduleToLpTopLinearIsometry T Y).toLinearMap

/-- **Theorem 2.14 (`\label{T6}`)**: For `𝒜 ∈ {ℱ, 𝒦}`, if `X` is a Lindenstrauss Banach space,
`Y` is a closed `𝒜(Y)`-`C`-subspace of `X`, and `T` is compact Hausdorff, then `C(T, Y)` is an
`𝒜(C(T, Y))`-`C`-subspace of `ℓ_∞(T, X)`. -/
theorem theorem_2_14 {T : Type*} {X : Type u}
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : NormedSpace.IsLindenstraussSpace X) (Y : Submodule ℝ X) [CompleteSpace Y]
    {𝒜Y : Set (Set Y)} {𝒜C : Set (Set (continuousMapSubmoduleRangeInLpTop T Y))}
    (h𝒜 : (𝒜Y = nonemptyFiniteSubsets Y ∧
            𝒜C = nonemptyFiniteSubsets (continuousMapSubmoduleRangeInLpTop T Y)) ∨
          (𝒜Y = nonemptyCompactSubsets Y ∧
            𝒜C = nonemptyCompactSubsets (continuousMapSubmoduleRangeInLpTop T Y)))
    (hY : IsACSubspace X Y 𝒜Y) :
    IsACSubspace (lp (fun _ : T ↦ X) ⊤) (continuousMapSubmoduleRangeInLpTop T Y) 𝒜C := by
  intro g A hA
  let e : C(T, Y) ≃ₗᵢ[ℝ] continuousMapSubmoduleRangeInLpTop T Y :=
    (continuousMapSubmoduleToLpTopLinearIsometry T Y).equivRange
  let B : Set C(T, Y) := e.symm '' A
  obtain ⟨hB_ne, hB_comp, hB_ins⟩ : B.Nonempty ∧ IsCompact B ∧
      ∀ (t : T) (x₀ : Y), insert x₀ ((fun f : C(T, Y) ↦ f t) '' B) ∈ 𝒜Y := by
    rcases h𝒜 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [mem_nonemptyFiniteSubsets_iff] at hA
      exact ⟨hA.1.image _, (hA.2.image _).isCompact, fun t x₀ ↦ mem_nonemptyFiniteSubsets_iff.mpr
        ⟨Set.insert_nonempty _ _, ((hA.2.image _).image _).insert x₀⟩⟩
    · rw [mem_nonemptyCompactSubsets_iff] at hA
      exact ⟨hA.1.image _, hA.2.image e.symm.continuous, fun t x₀ ↦
        mem_nonemptyCompactSubsets_iff.mpr ⟨Set.insert_nonempty _ _,
          ((hA.2.image e.symm.continuous).image (continuous_eval_const t)).insert x₀⟩⟩
  let F : T → Set Y := fun t ↦ ⋂ f ∈ B, Metric.closedBall (f t) ‖g - e f‖
  have hne : ∀ t : T, (F t).Nonempty := fun t ↦ by
    obtain ⟨f₀, hf₀⟩ := hB_ne
    have hmem_ins := hB_ins t (f₀ t)
    rw [Set.insert_eq_of_mem (Set.mem_image_of_mem (fun f : C(T, Y) ↦ f t) hf₀)] at hmem_ins
    obtain ⟨y₀, hy₀⟩ := hY (g t) ((fun f : C(T, Y) ↦ f t) '' B) hmem_ins
    refine ⟨y₀, mem_iInter₂.mpr fun f hfB ↦ ?_⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
    exact (hy₀ ⟨f t, ⟨f, hfB, rfl⟩⟩).trans
      (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (g - (e f : lp (fun _ : T ↦ X) ⊤)) t)
  let ιY : Y →ₗᵢ[ℝ] X :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      norm_map' := fun _ ↦ rfl }
  have hlsc : SetValuedMap.IsLowerSemicontinuous F :=
    lsc_ballInter_of_equicontinuous hX ιY hB_comp _ (fun _ _ ↦ norm_nonneg _) hne
      fun t x₀ a ↦ by
        obtain ⟨y₀, hy₀⟩ := hY x₀ (insert a ((fun f : C(T, Y) ↦ f t) '' B)) (hB_ins t a)
        exact ⟨y₀, fun f hfB ↦ hy₀ ⟨f t, Set.mem_insert_of_mem _ ⟨f, hfB, rfl⟩⟩,
          hy₀ ⟨a, Or.inl rfl⟩⟩
  obtain ⟨h, hh⟩ := SetValuedMap.exists_continuous_selection_of_compactSpace hne
    (fun _ ↦ isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall)
    (fun _ ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _) hlsc
  refine ⟨⟨(continuousMapSubmoduleToLpTopLinearIsometry T Y h : lp (fun _ : T ↦ X) ⊤),
    ⟨h, rfl⟩⟩, fun a ↦ lp.norm_le_of_forall_le (norm_nonneg _) fun t ↦ ?_⟩
  have hmem := mem_iInter₂.mp (hh t) (e.symm a.1) ⟨a.1, a.2, rfl⟩
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at hmem
  rwa [← (congrArg Subtype.val (e.apply_symm_apply a.1) :
    (e (e.symm a.1) : lp (fun _ : T ↦ X) ⊤) = a.1.1)]

/-- **Corollary 2.13(b)**: If `X` is a Lindenstrauss Banach space and `T` is compact Hausdorff,
then `C(T, X)` is a `nonemptyCompactSubsets`-`C`-subspace of `ℓ_∞(T, X)`. -/
theorem corollary_2_13_b {T : Type*} {X : Type u}
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : NormedSpace.IsLindenstraussSpace X) :
    IsACSubspace (lp (fun _ : T ↦ X) ⊤) (continuousMapRangeInLpTop T X)
      (nonemptyCompactSubsets (continuousMapRangeInLpTop T X)) := by
  have htop_eq : continuousMapSubmoduleRangeInLpTop T (⊤ : Submodule ℝ X) =
      continuousMapRangeInLpTop T X := by
    ext g; simp only [continuousMapSubmoduleRangeInLpTop, continuousMapRangeInLpTop,
      LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
    exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨fun t ↦ (f t : X), continuous_subtype_val.comp f.continuous⟩,
      by ext t; exact congrFun (lp.ext_iff.mp hf) t⟩, fun ⟨f, hf⟩ ↦
      ⟨⟨fun t ↦ ⟨f t, trivial⟩, f.continuous.subtype_mk _⟩,
        by ext t; exact congrFun (lp.ext_iff.mp hf) t⟩⟩
  have : CompleteSpace (⊤ : Submodule ℝ X) := (isClosed_univ (X := X)).completeSpace_coe
  have h214 := theorem_2_14 (T := T) hX (⊤ : Submodule ℝ X) (Or.inr ⟨rfl, rfl⟩)
    (fun x _ _ ↦ ⟨⟨x, trivial⟩, fun _ ↦ le_rfl⟩)
  rwa [htop_eq] at h214

end ContinuousIntoLInfty

section ConditionalExpectationSubspace

/-- Canonical linear isometry `L¹(μ, Y) →ₗᵢ[ℝ] L¹(μ, X)` induced by `Y.subtypeL`. -/
@[expose] noncomputable def lpSubmoduleLinearIsometry {Ω X : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    Lp Y 1 μ →ₗᵢ[ℝ] Lp X 1 μ where
  toFun := Y.subtypeL.compLp
  map_add' := fun f g ↦ (Y.subtypeL.compLpL 1 μ).map_add f g
  map_smul' := fun c f ↦ (Y.subtypeL.compLpL 1 μ).map_smul c f
  norm_map' := fun f ↦ by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    have hnorm : (fun ω ↦ ‖(Y.subtypeL.compLp f : Ω → X) ω‖ₑ) =ᵐ[μ] fun ω ↦ ‖f ω‖ₑ :=
      (Y.subtypeL.coeFn_compLp f).mono fun ω hω ↦ by dsimp only; rw [hω]; rfl
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    exact lintegral_congr_ae hnorm

@[simp, grind =]
theorem lpSubmoduleLinearIsometry_apply {Ω X : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (f : Lp Y 1 μ) : lpSubmoduleLinearIsometry μ Y f = Y.subtypeL.compLp f := rfl

/-- The canonical range of `L¹(μ, Y)` inside `L¹(μ, X)`. -/
noncomputable def lpSubmoduleRange {Ω X : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    Submodule ℝ (Lp X 1 μ) :=
  LinearMap.range (lpSubmoduleLinearIsometry μ Y).toLinearMap

private lemma lpSubmoduleLinearIsometry_condExpL1CLM_comm {Ω X : Type*} {m₀ m' : MeasurableSpace Ω}
    (hm : m' ≤ m₀) (μ : Measure[m₀] Ω) [SigmaFinite (μ.trim hm)]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) [CompleteSpace Y] (y : Lp Y 1 μ) :
    lpSubmoduleLinearIsometry μ Y (condExpL1CLM Y hm μ y) =
      condExpL1CLM X hm μ (lpSubmoduleLinearIsometry μ Y y) := by
  refine Lp.ext ?_
  have h1 : (lpSubmoduleLinearIsometry μ Y (condExpL1CLM Y hm μ y) : Ω → X) =ᵐ[μ]
      Y.subtypeL ∘ ⇑(condExpL1CLM Y hm μ y) := Y.subtypeL.coeFn_compLp _
  have h2 : Y.subtypeL ∘ ⇑(condExpL1CLM Y hm μ y) =ᵐ[μ] Y.subtypeL ∘ μ[⇑y | m'] := by
    have hce := (condExp_ae_eq_condExpL1CLM hm (L1.integrable_coeFn y)).symm
    rw [Integrable.toL1_coeFn] at hce; exact hce.mono fun ω hω ↦ congrArg Y.subtypeL hω
  have h3 : Y.subtypeL ∘ μ[⇑y | m'] =ᵐ[μ] μ[⇑(lpSubmoduleLinearIsometry μ Y y) | m'] :=
    (Y.subtypeL.comp_condExp_comm (L1.integrable_coeFn y)).trans
      (condExp_congr_ae (Filter.EventuallyEq.symm (Y.subtypeL.coeFn_compLp y)))
  have h4 : μ[⇑(lpSubmoduleLinearIsometry μ Y y) | m'] =ᵐ[μ]
      ⇑(condExpL1CLM X hm μ (lpSubmoduleLinearIsometry μ Y y)) := by
    have hce :=
      condExp_ae_eq_condExpL1CLM hm (L1.integrable_coeFn (lpSubmoduleLinearIsometry μ Y y))
    rwa [Integrable.toL1_coeFn] at hce
  exact h1.trans (h2.trans (h3.trans h4))

private lemma norm_condExpL1CLM_le {Ω X : Type*} {m₀ m' : MeasurableSpace Ω}
    (hm : m' ≤ m₀) (μ : Measure[m₀] Ω) [SigmaFinite (μ.trim hm)]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (u : Lp X 1 μ) :
    ‖condExpL1CLM X hm μ u‖ ≤ ‖u‖ := by
  have hce := (condExp_ae_eq_condExpL1CLM hm (L1.integrable_coeFn u)).symm
  rw [Integrable.toL1_coeFn] at hce; rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hce]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_condExp_le_eLpNorm (⇑u) le_rfl)

/-- **Proposition 2.15 (`\label{P3}`)**: For a finite measure space `(Ω, m₀, μ)` and a sub-σ-algebra
`m' ≤ m₀`, if `L_1(m₀, Y)` is an `𝒜`-`C`-subspace of `L_1(m₀, X)` (for `𝒜` among `ℱ`, `𝒦`, `ℬ`,
or `𝒫`), then `L_1(m', Y)` is an `𝒜`-`C`-subspace of `L_1(m', X)` via conditional expectation. -/
theorem proposition_2_15 {Ω X : Type*} {m₀ m' : MeasurableSpace Ω}
    (hm : m' ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) [CompleteSpace Y]
    {𝒜₀ : Set (Set (lpSubmoduleRange μ Y))}
    {𝒜' : Set (Set (lpSubmoduleRange (μ.trim hm) Y))}
    (h𝒜 : (𝒜₀ = nonemptyFiniteSubsets _ ∧ 𝒜' = nonemptyFiniteSubsets _) ∨
          (𝒜₀ = nonemptyCompactSubsets _ ∧ 𝒜' = nonemptyCompactSubsets _) ∨
          (𝒜₀ = nonemptyClosedBoundedSubsets _ ∧ 𝒜' = nonemptyClosedBoundedSubsets _) ∨
          (𝒜₀ = Set.univ ∧ 𝒜' = Set.univ))
    (hL1 : IsACSubspace (Lp X 1 μ) (lpSubmoduleRange μ Y) 𝒜₀) :
    IsACSubspace (@Lp Ω X m' _ 1 (μ.trim hm)) (lpSubmoduleRange (μ.trim hm) Y) 𝒜' := by
  have : IsFiniteMeasure (μ.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_lt_top μ Set.univ⟩
  let eX := lpMeasToLpTrimLie (F := X) (𝕜 := ℝ) (m := m') (m0 := m₀) (p := 1) (μ := μ) hm
  let eY := lpMeasToLpTrimLie (F := Y) (𝕜 := ℝ) (m := m') (m0 := m₀) (p := 1) (μ := μ) hm
  let ιX : @Lp Ω X m' _ 1 (μ.trim hm) →ₗᵢ[ℝ] Lp X 1 μ :=
    { toFun := fun g ↦ (eX.symm g : Lp X 1 μ), norm_map' := fun g ↦ eX.symm.norm_map g
      map_add' := fun _ _ ↦ congrArg Subtype.val (eX.symm.map_add _ _)
      map_smul' := fun _ _ ↦ congrArg Subtype.val (eX.symm.map_smul _ _) }
  let ιY : @Lp Ω Y m' _ 1 (μ.trim hm) →ₗᵢ[ℝ] Lp Y 1 μ :=
    { toFun := fun g ↦ (eY.symm g : Lp Y 1 μ), norm_map' := fun g ↦ eY.symm.norm_map g
      map_add' := fun _ _ ↦ congrArg Subtype.val (eY.symm.map_add _ _)
      map_smul' := fun _ _ ↦ congrArg Subtype.val (eY.symm.map_smul _ _) }
  have hcomm : ∀ h : @Lp Ω Y m' _ 1 (μ.trim hm),
      ιX (lpSubmoduleLinearIsometry (μ.trim hm) Y h) =
        lpSubmoduleLinearIsometry μ Y (ιY h) := fun h ↦ by
    refine Lp.ext ?_
    have h1 : (ιX (lpSubmoduleLinearIsometry (μ.trim hm) Y h) : Ω → X) =ᵐ[μ]
        ⇑(lpSubmoduleLinearIsometry (μ.trim hm) Y h) := lpTrimToLpMeas_ae_eq (𝕜 := ℝ) hm _
    have h2 : (lpSubmoduleLinearIsometry (μ.trim hm) Y h : Ω → X) =ᵐ[μ] fun ω ↦ (h ω : X) :=
      ae_of_ae_trim hm (ContinuousLinearMap.coeFn_compLp (E := Y) (F := X) (m := m')
        (μ := μ.trim hm) (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ) Y.subtypeL h)
    have h3 : (lpSubmoduleLinearIsometry μ Y (ιY h) : Ω → X) =ᵐ[μ] fun ω ↦ ((ιY h) ω : X) :=
      ContinuousLinearMap.coeFn_compLp (E := Y) (F := X) (m := m₀) (μ := μ)
        (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ) Y.subtypeL (ιY h)
    have h4 : (fun ω ↦ ((ιY h) ω : X)) =ᵐ[μ] fun ω ↦ (h ω : X) :=
      (lpTrimToLpMeas_ae_eq (𝕜 := ℝ) hm h).mono fun ω hω ↦ congrArg Subtype.val hω
    exact h1.trans (h2.trans (h4.symm.trans h3.symm))
  let ιSub : lpSubmoduleRange (μ.trim hm) Y →ₗᵢ[ℝ] lpSubmoduleRange μ Y :=
    { toFun := fun a ↦ ⟨ιX a.1, by
        rcases a.2 with ⟨h, hh_eq⟩; exact ⟨ιY h, by rw [← hh_eq]; exact (hcomm h).symm⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (ιX.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (ιX.map_smul _ _)
      norm_map' := fun a ↦ ιX.norm_map a.1 }
  intro g' A' hA'
  have hA_mem : ιSub '' A' ∈ 𝒜₀ := by
    rcases h𝒜 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [mem_nonemptyFiniteSubsets_iff] at hA' ⊢; exact ⟨hA'.1.image _, hA'.2.image _⟩
    · rw [mem_nonemptyCompactSubsets_iff] at hA' ⊢
      exact ⟨hA'.1.image _, hA'.2.image ιSub.continuous⟩
    · rw [mem_nonemptyClosedBoundedSubsets_iff] at hA' ⊢
      have : CompleteSpace (lpSubmoduleRange (μ.trim hm) Y) :=
        ((lpSubmoduleLinearIsometry (μ.trim hm) Y).isometry.isClosedEmbedding.isClosed_range
          ).completeSpace_coe
      exact ⟨hA'.1.image _,
        (ιSub.isometry.isClosedEmbedding.isClosed_iff_image_isClosed).mp hA'.2.1,
        hA'.2.2.image ιSub.toContinuousLinearMap⟩
    · trivial
  obtain ⟨y_in, hy_in⟩ := hL1 (ιX g') (ιSub '' A') hA_mem
  rcases y_in.2 with ⟨y, hy_eq⟩
  change lpSubmoduleLinearIsometry μ Y y = y_in.1 at hy_eq
  let z : Lp Y 1 μ := condExpL1CLM Y hm μ y
  let y' : @Lp Ω Y m' _ 1 (μ.trim hm) := eY ⟨z, aestronglyMeasurable_condExpL1CLM y⟩
  have hιY_y' : ιY y' = z := congrArg Subtype.val (eY.symm_apply_apply _)
  refine ⟨⟨lpSubmoduleLinearIsometry (μ.trim hm) Y y', ⟨y', rfl⟩⟩, fun a' ↦ ?_⟩
  rcases a'.1.2 with ⟨ha_Y, hha_Y⟩
  change lpSubmoduleLinearIsometry (μ.trim hm) Y ha_Y = a'.1.1 at hha_Y
  have ha_step := hy_in ⟨ιSub a'.1, ⟨a'.1, a'.2, rfl⟩⟩
  have hιSub_val : (ιSub a'.1).1 = lpSubmoduleLinearIsometry μ Y (ιY ha_Y) := by
    change ιX a'.1.1 = _; rw [← hha_Y, hcomm ha_Y]
  rw [← hy_eq, hιSub_val] at ha_step
  have hcond_fix : condExpL1CLM X hm μ (lpSubmoduleLinearIsometry μ Y (ιY ha_Y)) =
      lpSubmoduleLinearIsometry μ Y (ιY ha_Y) := by
    rw [← hcomm ha_Y]
    exact condExpL1CLM_lpMeas ⟨ιX (lpSubmoduleLinearIsometry (μ.trim hm) Y ha_Y), (eX.symm _).2⟩
  calc ‖lpSubmoduleLinearIsometry (μ.trim hm) Y y' - a'.1.1‖
      = ‖ιX (lpSubmoduleLinearIsometry (μ.trim hm) Y y' - a'.1.1)‖ := (ιX.norm_map _).symm
    _ = ‖condExpL1CLM X hm μ
          (lpSubmoduleLinearIsometry μ Y y - lpSubmoduleLinearIsometry μ Y (ιY ha_Y))‖ := by
          rw [map_sub, hcomm y', ← hha_Y, hcomm ha_Y, hιY_y',
            lpSubmoduleLinearIsometry_condExpL1CLM_comm, map_sub, hcond_fix]
    _ ≤ ‖lpSubmoduleLinearIsometry μ Y y - lpSubmoduleLinearIsometry μ Y (ιY ha_Y)‖ :=
          norm_condExpL1CLM_le hm μ _
    _ ≤ ‖ιX g' - lpSubmoduleLinearIsometry μ Y (ιY ha_Y)‖ := ha_step
    _ = ‖g' - a'.1.1‖ := by rw [← ιX.norm_map, map_sub, ← hha_Y, hcomm ha_Y]

end ConditionalExpectationSubspace

end Papers.arxiv_2311_15818
