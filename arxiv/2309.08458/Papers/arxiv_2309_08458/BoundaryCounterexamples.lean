module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengda Zeng, Stanislaw Migorski, Domingo
   A. Tarzia, Lang Zou, Van Thien Nguyen, "A class of elliptic mixed boundary value problems
   with $(p,q)$-Laplacian: existence, comparison and optimal control", arXiv:2309.08458,
   https://arxiv.org/abs/2309.08458, DOI: https://doi.org/10.1007/s00033-022-01789-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08458.Defs

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sharpness Counterexamples for Sublinear/Critical Reaction Exponents and Touching Boundary Arcs

Counterexamples on the planar open unit disk `Ω = B(0, 1) ⊂ ℝ²` (`N = 2`, `p = 3`, `q = 2`,
`b = 1`) establishing the necessity of two missing hypotheses in `arXiv:2309.08458v1` (*A class
of elliptic mixed boundary value problems with $(p,q)$-Laplacian: existence, comparison and optimal
control*):

1. **Local surface-measure positivity on bounded Lipschitz domains**:
   `euclideanSurfaceMeasure_inter_pos_of_isOpen` and `euclideanSurfaceMeasure_pos_of_isOpen` prove
   that every open set meeting the boundary `frontier Ω` of a bounded Lipschitz domain carries
   strictly positive `(N - 1)`-dimensional Euclidean surface measure.
2. **Lower bound `1 < θ` for the reaction term** (`main.tex`, lines 183 and 642):
   on `unitBall2D` with pure Dirichlet boundary `Γ₁ = ∂B(0, 1)` (`Γ₂ = Γ₃ = ∅`), `p = 3`,
   `p* = ∞`, and the strictly positive smooth profile `parabolicProfileV` representing
   `u₁(x) = 1 - ‖x‖²`:
   * at sublinear `θ = 3/4 < p*`, both reaction pairings at `u₁` and `u₂ = 2 • u₁` are genuinely
     integrable on `B(0, 1)` with strictly positive bases, yet the monotonicity pairing
     `⟨B u₂ - B u₁, u₂ - u₁⟩` is strictly negative
     (`exists_sublinear_theta_reaction_not_monotone_unitBall2D`);
   * at critical `θ = 1 < p*`, the reaction operator `reactionOpThetaOne : V → V*` is well-defined
     with integrable pairings, yet along positive and negative sequences `± (n + 1)⁻¹ • u₁ → 0`
     (both a.e. nonvanishing on `B(0, 1)`) the pairings against `u₁` remain constant at
     `± ∫_{B(0, 1)} (1 - ‖x‖²) ≠ 0`, refuting demicontinuity and continuity at `0`
     (`exists_theta_eq_one_reaction_not_continuous_unitBall2D`).
3. **Closure separation `Disjoint (closure Γ₁) (closure Γ₃)` for Problem 1** (`main.tex`,
   lines 180–182, 449, and 600):
   partitioning `∂B(0, 1)` into three measurable pairwise disjoint arcs `touchingArcΓ₁`,
   `touchingArcΓ₂`, `touchingArcΓ₃`—each of strictly positive 1-dimensional surface measure—with
   `(0, 1) ∈ closure Γ₁ ∩ closure Γ₃`, Morrey boundary continuity for `p = 3 > 2 = N` forces
   `dirichletSetK ... 3 touchingArcΓ₁ touchingArcΓ₃ b = ∅` for every `b ≠ 0`
   (`dirichletSetK_eq_empty_touching_arcs_unitBall2D`), so Problem 1 admits no weak solution
   (`not_exists_isWeakSolutionProblem1_touching_arcs_unitBall2D`), even under `H(0)` with
   `g = 0, r = 0, b = 1`.

## Main declarations

* `euclideanSurfaceMeasure_inter_pos_of_isOpen`, `euclideanSurfaceMeasure_pos_of_isOpen`.
* `unitBall2D`, `isBoundedLipschitzDomain_unitBall2D`, `isConnected_unitBall2D`,
  `isMixedBoundaryPartition_unitBall2D_pureDirichlet`, `parabolicProfileV`,
  `parabolicProfileV_value_ae`, `parabolicProfileV_value_pos_ae`, `parabolicProfileV_ne_zero`,
  `exists_sublinear_theta_reaction_not_monotone_unitBall2D`, `reactionOpThetaOne`,
  `reactionOpThetaOne_apply`, `not_isDemicontinuousOp_reactionOpThetaOne`,
  `not_continuous_reactionOpThetaOne`, `exists_theta_eq_one_reaction_not_continuous_unitBall2D`.
* `touchingArcΓ₁`, `touchingArcΓ₂`, `touchingArcΓ₃`,
  `euclideanSurfaceMeasure_touchingArcΓ₁_pos`, `euclideanSurfaceMeasure_touchingArcΓ₂_pos`,
  `euclideanSurfaceMeasure_touchingArcΓ₃_pos`, `isMixedBoundaryPartition_touching_arcs_unitBall2D`,
  `not_disjoint_closure_touchingArcs_unitBall2D`,
  `dirichletSetK_eq_empty_touching_arcs_unitBall2D_of_ne_zero`,
  `dirichletSetK_eq_empty_touching_arcs_unitBall2D`,
  `not_exists_isWeakSolutionProblem1_touching_arcs_unitBall2D`,
  `isComparisonSignCondition_touching_arcs_zero_data`.

## Source correspondence

* `main.tex`, lines 183 and 642:
  `exists_sublinear_theta_reaction_not_monotone_unitBall2D`,
  `exists_theta_eq_one_reaction_not_continuous_unitBall2D`.
* `main.tex`, lines 180–182, 449, and 600:
  `isMixedBoundaryPartition_touching_arcs_unitBall2D`,
  `not_disjoint_closure_touchingArcs_unitBall2D`,
  `dirichletSetK_eq_empty_touching_arcs_unitBall2D`,
  `not_exists_isWeakSolutionProblem1_touching_arcs_unitBall2D`.

## Formalization notes

Provides the compiling PDE counterexamples on `B(0, 1) ⊂ ℝ²` for Section 1 and Section 3 statement
discrepancies 3 and 4 of `arXiv:2309.08458v1` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_08458

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal

/-! ### 1. Local Surface-Measure Positivity on Bounded Lipschitz Domains -/

section LocalSurfaceMeasurePositivity

/-- Every open set meeting the boundary `frontier Ω` of a bounded Lipschitz domain `Ω ⊆ ℝ^N`
(`0 < N`) intersects `frontier Ω` in a set of strictly positive `(N - 1)`-dimensional Euclidean
surface measure. -/
theorem euclideanSurfaceMeasure_inter_pos_of_isOpen {N : ℕ} (hd : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hne : (frontier Ω ∩ U).Nonempty) :
    0 < euclideanSurfaceMeasure Ω (frontier Ω ∩ U) := by
  obtain ⟨L, hLD, -⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e₀ := euclideanSplitEquiv hd
  obtain ⟨p, hp_fr, hp_U⟩ := hne
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) := e₀ '' Ω
  let U' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) := e₀ '' U
  have hp'_fr : e₀ p ∈ frontier Ω' := by
    change e₀.toHomeomorph p ∈ frontier (e₀.toHomeomorph '' Ω)
    rw [← e₀.toHomeomorph.image_frontier]
    exact mem_image_of_mem _ hp_fr
  have hU'_open : IsOpen U' := e₀.toHomeomorph.isOpenMap U hU
  have hp'_U' : e₀ p ∈ U' := mem_image_of_mem e₀ hp_U
  obtain ⟨e, φ, a, b, hex, hc⟩ :=
    (Set.isLipschitzDomainAtWith_iff ..).1 (((Set.isLipschitzDomainWith_iff ..).1 hLD).2 _ hp'_fr)
  let W : Set (EuclideanSpace ℝ (Fin (N - 1))) :=
    normalGraphEmbedding φ ⁻¹' (normalCylinder a b ∩ e '' U')
  have hW_open : IsOpen W :=
    ((isOpen_normalCylinder a b).inter (e.toHomeomorph.isOpenMap U' hU'_open)).preimage
      hc.lipschitzWith.normalGraphEmbedding.continuous
  have hgraph0 : normalGraphEmbedding φ (0 : EuclideanSpace ℝ (Fin (N - 1))) = 0 := by
    apply WithLp.ofLp_injective 2
    ext1
    · change (normalGraphEmbedding φ 0).fst = 0
      rw [normalGraphEmbedding_fst, hc.apply_zero]
    · change (normalGraphEmbedding φ 0).snd = 0
      exact normalGraphEmbedding_snd φ 0
  have h0W : (0 : EuclideanSpace ℝ (Fin (N - 1))) ∈ W := by
    refine ⟨?_, ?_⟩
    · simp [hc.apply_zero, hc.toIsLipschitzChart.height_pos, hc.toIsLipschitzChart.radius_pos]
    · rw [hgraph0, ← hex]
      exact mem_image_of_mem e hp'_U'
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨0, h0W⟩
  let S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
    (fun y ↦ e.symm (normalGraphEmbedding φ y)) '' W
  have hS_sub : S ⊆ e₀ '' (frontier Ω ∩ U) := by
    rintro _ ⟨y, hyW, rfl⟩
    have hmem_patch :
        e.symm (normalGraphEmbedding φ y) ∈ frontier Ω' ∩ e ⁻¹' normalCylinder a b := by
      rw [← hc.image_boundaryParametrization]
      exact ⟨y, hyW.1, rfl⟩
    have hmem_fr' : e.symm (normalGraphEmbedding φ y) ∈ e₀ '' frontier Ω := by
      have hfr := hmem_patch.1
      change e.symm (normalGraphEmbedding φ y) ∈ frontier (e₀.toHomeomorph '' Ω) at hfr
      rwa [← e₀.toHomeomorph.image_frontier] at hfr
    have hmem_U' : e.symm (normalGraphEmbedding φ y) ∈ e₀ '' U := by
      rcases hyW.2 with ⟨z, hz, hzeq⟩
      rw [← hzeq, e.symm_apply_apply]
      exact hz
    rw [image_inter e₀.injective]
    exact ⟨hmem_fr', hmem_U'⟩
  rw [pos_iff_ne_zero]
  intro h0
  rw [euclideanSurfaceMeasure_apply Ω (isClosed_frontier.measurableSet.inter hU.measurableSet),
    inter_assoc, inter_comm U (frontier Ω), ← inter_assoc, inter_self] at h0
  have himg0 : μHE[finrank ℝ (EuclideanSpace ℝ (Fin (N - 1)))] (e₀ '' (frontier Ω ∩ U)) = 0 := by
    rw [finrank_euclideanSpace_fin, e₀.isometry.euclideanHausdorffMeasure_image, h0]
  have hS0 : μHE[finrank ℝ (EuclideanSpace ℝ (Fin (N - 1)))] S = 0 :=
    measure_mono_null hS_sub himg0
  rw [hc.euclideanHausdorffMeasure_image_boundaryParametrization_eq_zero_iff] at hS0
  exact hW_pos.ne' hS0

/-- Every open set meeting the boundary `frontier Ω` of a bounded Lipschitz domain `Ω ⊆ ℝ^N`
(`0 < N`) has strictly positive `(N - 1)`-dimensional Euclidean surface measure. -/
theorem euclideanSurfaceMeasure_pos_of_isOpen {N : ℕ} (hd : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hne : (frontier Ω ∩ U).Nonempty) :
    0 < euclideanSurfaceMeasure Ω U :=
  (euclideanSurfaceMeasure_inter_pos_of_isOpen hd hΩ hU hne).trans_le
    (measure_mono inter_subset_right)

end LocalSurfaceMeasurePositivity

/-! ### 2. Planar Unit Disk Setup and Erratum 3 (`θ ≤ 1` Reaction Counterexamples) -/

section PlanarUnitDiskAndErratum3

local instance instFactOneLeOfRealThree : Fact (1 ≤ ENNReal.ofReal 3) :=
  fact_one_le_ofReal (by norm_num)

/-- Open planar unit disk `B(0, 1) ⊂ ℝ²` packaged as an `Opens`. -/
def unitBall2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Definitional underlying set of `unitBall2D`. -/
theorem unitBall2D_coe :
    (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl

/-- `unitBall2D` is a bounded Lipschitz domain in `ℝ²`. -/
theorem isBoundedLipschitzDomain_unitBall2D :
    IsBoundedLipschitzDomain (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBoundedLipschitzDomain_ball_fin_two

/-- The planar open unit disk `unitBall2D` is connected. -/
theorem isConnected_unitBall2D : IsConnected (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩

/-- Pure Dirichlet partition `(∂B(0, 1), ∅, ∅)` of `unitBall2D` satisfies
`IsMixedBoundaryPartition`. -/
theorem isMixedBoundaryPartition_unitBall2D_pureDirichlet :
    IsMixedBoundaryPartition (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))
      (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) ∅ ∅ := by
  rw [isMixedBoundaryPartition_iff]
  refine ⟨Subset.rfl, empty_subset _, empty_subset _, isClosed_frontier.measurableSet,
    MeasurableSet.empty, MeasurableSet.empty, disjoint_empty _, disjoint_empty _,
    disjoint_empty _, by simp, ?_⟩
  exact euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    isBoundedLipschitzDomain_unitBall2D ⟨0, Metric.mem_ball_self one_pos⟩

private lemma exists_parabolicProfile_w1p :
    ∃ u : W1p volume unitBall2D (ENNReal.ofReal 3),
      u ∈ mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2)
          isBoundedLipschitzDomain_unitBall2D (3 : ℝ)
          (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        W1p.value u =ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ 1 - ‖x‖ ^ 2 := by
  obtain ⟨χ, hχ_cd, -, hχ_one, hχ_cpt, -⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_contDiff_cutoff
      isOpen_univ (subset_univ _)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.sub (contDiff_norm_sq ℝ)
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    TestFunction.mk (fun x ↦ f x * χ x) (hf_cd.mul hχ_cd) hχ_cpt.mul_left (subset_univ _)
  let u : W1p volume unitBall2D (ENNReal.ofReal 3) :=
    W1p.restrictL (le_top : unitBall2D ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal 3) φ)
  have hval : W1p.value u =ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))] f := by
    filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (p := ENNReal.ofReal 3) le_top φ,
      ae_restrict_mem unitBall2D.isOpen.measurableSet] with x hx hxb
    rw [unitBall2D_coe] at hxb
    have hχx : χ x = 1 := interior_subset (hχ_one (ball_subset_closedBall hxb))
    exact hx.trans (by simp [φ, f, hχx])
  have htr : MeasureTheory.frontierTraceEuclidLp (Ω := unitBall2D) (by decide : 0 < 2)
      isBoundedLipschitzDomain_unitBall2D ENNReal.ofReal_ne_top u =ᵐ[
        euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))] f :=
    MeasureTheory.frontierTraceEuclidLp_ae_eq_of_continuousOn (Ω := unitBall2D)
      (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D ENNReal.ofReal_ne_top
      hf_cd.continuous.continuousOn hval
  have huV : u ∈ mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2)
      isBoundedLipschitzDomain_unitBall2D (3 : ℝ)
      (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [mem_mixedSpaceV_iff]
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have hae_fr : ∀ᵐ x ∂(euclideanSurfaceMeasure
        (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))),
        x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) :=
      ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [MeasureTheory.partialBoundaryTraceLp_ae_eq (Ω := unitBall2D)
        (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D ENNReal.ofReal_ne_top
        (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) u,
      ae_restrict_of_ae htr, hae_fr] with x hx1 hx2 hxfr
    rw [unitBall2D_coe, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
      mem_sphere_zero_iff_norm] at hxfr
    rw [hx1, hx2]
    change 1 - ‖x‖ ^ 2 = 0
    rw [hxfr]
    norm_num
  exact ⟨u, huV, hval⟩

/-- Smooth strictly positive parabolic profile `u₁(x) = 1 - ‖x‖²` in the pure-Dirichlet space
`W^{1,3}_0(B(0, 1)) = mixedSpaceV ... (frontier B(0, 1))`. -/
def parabolicProfileV :
    mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D (3 : ℝ)
      (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨exists_parabolicProfile_w1p.choose, exists_parabolicProfile_w1p.choose_spec.1⟩

/-- Almost-everywhere pointwise formula `W1p.value parabolicProfileV x = 1 - ‖x‖²` on `B(0, 1)`. -/
theorem parabolicProfileV_value_ae :
    W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3)) =ᵐ[
      volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ 1 - ‖x‖ ^ 2 :=
  exists_parabolicProfile_w1p.choose_spec.2

/-- `parabolicProfileV` is strictly positive almost everywhere on `B(0, 1)` (never hits `0`). -/
theorem parabolicProfileV_value_pos_ae :
    ∀ᵐ x ∂volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
      0 < W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3)) x := by
  filter_upwards [parabolicProfileV_value_ae, ae_restrict_mem unitBall2D.isOpen.measurableSet]
    with x hx hxb
  rw [unitBall2D_coe, mem_ball_zero_iff] at hxb
  rw [hx]
  have hsq : ‖x‖ ^ 2 < 1 := by
    have h := sq_lt_sq' (by linarith [norm_nonneg x]) hxb
    simpa using h
  linarith

private lemma integrableOn_parabolic_rpow {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖x‖ ^ 2) ^ s)
      (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖x‖ ^ 2) ^ s)
      (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ContinuousOn.rpow_const (continuous_const.sub (continuous_norm.pow 2)).continuousOn ?_
    intro _ _
    exact Or.inr hs
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖x‖ ^ 2) ^ s)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hcont.aestronglyMeasurable unitBall2D.isOpen.measurableSet
  have := isFiniteMeasure_volumeRestrict isBoundedLipschitzDomain_unitBall2D
  refine (integrable_const (1 : ℝ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem unitBall2D.isOpen.measurableSet] with x hx
  rw [unitBall2D_coe, mem_ball_zero_iff] at hx
  have hpos : 0 ≤ 1 - ‖x‖ ^ 2 := by
    have hsq : ‖x‖ ^ 2 < 1 := by
      have h := sq_lt_sq' (by linarith [norm_nonneg x]) hx
      simpa using h
    linarith
  have hle1 : 1 - ‖x‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖x‖]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos s)]
  exact Real.rpow_le_one hpos hle1 hs

private lemma integral_parabolic_rpow_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) ^ s := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitBall2D_coe]
    exact Metric.ball_subset_ball (by norm_num)
  have hint := integrableOn_parabolic_rpow hs
  have hnn : ∀ᵐ x ∂volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ (1 - ‖x‖ ^ 2) ^ s := by
    filter_upwards [ae_restrict_mem unitBall2D.isOpen.measurableSet] with x hx
    rw [unitBall2D_coe, mem_ball_zero_iff] at hx
    have hsq : ‖x‖ ^ 2 < 1 := by
      have h := sq_lt_sq' (by linarith [norm_nonneg x]) hx
      simpa using h
    exact Real.rpow_nonneg (by linarith) s
  have hstep1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), (1 - ‖x‖ ^ 2) ^ s ≤
      ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) ^ s :=
    setIntegral_mono_set hint hnn (Eventually.of_forall hsub)
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ((3 / 4 : ℝ) ^ s))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hstep2 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), ((3 / 4 : ℝ) ^ s) ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), (1 - ‖x‖ ^ 2) ^ s := by
    refine setIntegral_mono_on hconst_int (hint.mono_set hsub) isOpen_ball.measurableSet ?_
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have hsq : ‖x‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg x]) hx
    exact Real.rpow_le_rpow (by norm_num) (by linarith) hs
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hc_pos : 0 < ((3 / 4 : ℝ) ^ s) := Real.rpow_pos_of_pos (by norm_num) s
  have hval : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), ((3 / 4 : ℝ) ^ s) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) * (3 / 4 : ℝ) ^ s := by
    rw [setIntegral_const, smul_eq_mul]
  exact (mul_pos hvol_pos hc_pos).trans_le (hval ▸ hstep2.trans hstep1)

/-- `parabolicProfileV` is a nonzero element of `mixedSpaceV`. -/
theorem parabolicProfileV_ne_zero : parabolicProfileV ≠ 0 := by
  intro h0
  have hval0 : W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3)) = 0 := by
    rw [h0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hcongr : ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
      (1 - ‖x‖ ^ 2) ^ (1 : ℝ) = 0 := by
    have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖x‖ ^ 2) ^ (1 : ℝ)) =ᵐ[
        volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [parabolicProfileV_value_ae,
        Lp.coeFn_zero ℝ (ENNReal.ofReal 3)
          (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2
      rw [Real.rpow_one, ← hx1, hval0, hx2, Pi.zero_apply]
    rw [integral_congr_ae hae, integral_zero]
  exact (integral_parabolic_rpow_pos zero_le_one).ne' hcongr

/-- **Erratum 3a (`main.tex:183, 642`)**: for any `β > 0`, the sublinear exponent `θ = 3/4 < p* = ∞`
on the 2D unit disk (`p = 3`, `q = 2`) admits strictly positive profiles `u₁, u₂ ∈ V` whose reaction
pairings are genuinely integrable on `B(0, 1)` yet fail monotonicity
`⟨B u₂ - B u₁, u₂ - u₁⟩ < 0`. -/
theorem exists_sublinear_theta_reaction_not_monotone_unitBall2D {β : ℝ} (hβ : 0 < β) :
    ∃ θ : ℝ, 0 < θ ∧ ENNReal.ofReal θ < sobolevCriticalExp 2 3 ∧
      ∃ u₁ u₂ : mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitBall2D (3 : ℝ)
        (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))),
        (∀ᵐ x ∂volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
          0 < W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x ∧
            0 < W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x) ∧
        Integrable (fun x ↦
            β * (|W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x| ^ (θ - 2) *
              W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x) *
            (W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x -
              W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x))
          (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        Integrable (fun x ↦
            β * (|W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x| ^ (θ - 2) *
              W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x) *
            (W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x -
              W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x))
          (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
            β * (|W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x| ^ (θ - 2) *
              W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x) *
            (W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x -
              W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x)) -
          (∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
            β * (|W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x| ^ (θ - 2) *
              W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x) *
            (W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x -
              W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x)) < 0 := by
  let θ : ℝ := 3 / 4
  let u₁ := parabolicProfileV
  let u₂ := (2 : ℝ) • parabolicProfileV
  have hθ_crit : ENNReal.ofReal θ < sobolevCriticalExp 2 3 := by
    rw [sobolevCriticalExp_of_ge (by norm_num : (2 : ℝ) ≤ 3)]
    exact ENNReal.ofReal_lt_top
  have hu₂_val : W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) =ᵐ[
      volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ 2 * (1 - ‖x‖ ^ 2) := by
    have hsmul : W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) =
        (2 : ℝ) • W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) := by
      dsimp only [u₂, u₁]
      rw [Submodule.coe_smul_of_tower, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    rw [hsmul]
    filter_upwards [Lp.coeFn_smul (2 : ℝ)
        (W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3))),
      parabolicProfileV_value_ae] with x hxs hxv
    rw [hxs, Pi.smul_apply, smul_eq_mul, hxv]
  have hpos_both : ∀ᵐ x ∂volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
      0 < W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x ∧
        0 < W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x := by
    filter_upwards [parabolicProfileV_value_ae, hu₂_val,
      ae_restrict_mem unitBall2D.isOpen.measurableSet] with x hx1 hx2 hxb
    rw [unitBall2D_coe, mem_ball_zero_iff] at hxb
    have h1 : 0 < 1 - ‖x‖ ^ 2 := by
      have hsq : ‖x‖ ^ 2 < 1 := by simpa using sq_lt_sq' (by linarith [norm_nonneg x]) hxb
      linarith
    rw [hx1, hx2]
    exact ⟨h1, by linarith⟩
  have hae₁ : (fun x ↦ β * (|W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x| ^
        (θ - 2) * W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x) *
      (W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x -
        W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x)) =ᵐ[
      volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ β * (1 - ‖x‖ ^ 2) ^ θ := by
    filter_upwards [parabolicProfileV_value_ae, hu₂_val,
      ae_restrict_mem unitBall2D.isOpen.measurableSet] with x hx1 hx2 hxb
    rw [unitBall2D_coe, mem_ball_zero_iff] at hxb
    have hp : 0 < 1 - ‖x‖ ^ 2 := by
      have hsq : ‖x‖ ^ 2 < 1 := by simpa using sq_lt_sq' (by linarith [norm_nonneg x]) hxb
      linarith
    rw [hx1, hx2, abs_of_pos hp]
    have hdiff : 2 * (1 - ‖x‖ ^ 2) - (1 - ‖x‖ ^ 2) = 1 - ‖x‖ ^ 2 := by ring
    rw [hdiff, mul_assoc]
    congr 1
    calc (1 - ‖x‖ ^ 2) ^ (θ - 2) * (1 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2)
        = (1 - ‖x‖ ^ 2) ^ (θ - 2) * (1 - ‖x‖ ^ 2) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; ring
      _ = (1 - ‖x‖ ^ 2) ^ (θ - 2 + 2) := (Real.rpow_add hp (θ - 2) 2).symm
      _ = (1 - ‖x‖ ^ 2) ^ θ := by ring_nf
  have hae₂ : (fun x ↦ β * (|W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x| ^
        (θ - 2) * W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x) *
      (W1p.value (u₂ : W1p volume unitBall2D (ENNReal.ofReal 3)) x -
        W1p.value (u₁ : W1p volume unitBall2D (ENNReal.ofReal 3)) x)) =ᵐ[
      volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ (β * (2 : ℝ) ^ (θ - 1)) * (1 - ‖x‖ ^ 2) ^ θ := by
    filter_upwards [parabolicProfileV_value_ae, hu₂_val,
      ae_restrict_mem unitBall2D.isOpen.measurableSet] with x hx1 hx2 hxb
    rw [unitBall2D_coe, mem_ball_zero_iff] at hxb
    have hp : 0 < 1 - ‖x‖ ^ 2 := by
      have hsq : ‖x‖ ^ 2 < 1 := by simpa using sq_lt_sq' (by linarith [norm_nonneg x]) hxb
      linarith
    rw [hx1, hx2, abs_of_pos (by linarith : 0 < 2 * (1 - ‖x‖ ^ 2))]
    have hdiff : 2 * (1 - ‖x‖ ^ 2) - (1 - ‖x‖ ^ 2) = 1 - ‖x‖ ^ 2 := by ring
    rw [hdiff, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp.le]
    have h2pow : (2 : ℝ) ^ (θ - 2) * 2 = (2 : ℝ) ^ (θ - 1) := by
      calc (2 : ℝ) ^ (θ - 2) * 2 = (2 : ℝ) ^ (θ - 2) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (θ - 2 + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) (θ - 2) 1).symm
        _ = (2 : ℝ) ^ (θ - 1) := by ring_nf
    have hppow : (1 - ‖x‖ ^ 2) ^ (θ - 2) * (1 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2) =
        (1 - ‖x‖ ^ 2) ^ θ := by
      calc (1 - ‖x‖ ^ 2) ^ (θ - 2) * (1 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2)
          = (1 - ‖x‖ ^ 2) ^ (θ - 2) * (1 - ‖x‖ ^ 2) ^ (2 : ℝ) := by
              rw [Real.rpow_two]; ring
        _ = (1 - ‖x‖ ^ 2) ^ (θ - 2 + 2) := (Real.rpow_add hp (θ - 2) 2).symm
        _ = (1 - ‖x‖ ^ 2) ^ θ := by ring_nf
    calc β * ((2 : ℝ) ^ (θ - 2) * (1 - ‖x‖ ^ 2) ^ (θ - 2) * (2 * (1 - ‖x‖ ^ 2))) *
            (1 - ‖x‖ ^ 2)
        = (β * ((2 : ℝ) ^ (θ - 2) * 2)) *
            ((1 - ‖x‖ ^ 2) ^ (θ - 2) * (1 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2)) := by ring
      _ = (β * (2 : ℝ) ^ (θ - 1)) * (1 - ‖x‖ ^ 2) ^ θ := by rw [h2pow, hppow]
  have hint_base : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖x‖ ^ 2) ^ θ)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    integrableOn_parabolic_rpow (by positivity)
  have hint₁ := (hint_base.const_mul β).congr hae₁.symm
  have hint₂ := (hint_base.const_mul (β * (2 : ℝ) ^ (θ - 1))).congr hae₂.symm
  refine ⟨θ, by positivity, hθ_crit, u₁, u₂, hpos_both, hint₁, hint₂, ?_⟩
  rw [integral_congr_ae hae₂, integral_congr_ae hae₁, integral_const_mul, integral_const_mul]
  have hpow_lt : (2 : ℝ) ^ (θ - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [θ])
  have hint_pos : 0 < ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
      (1 - ‖x‖ ^ 2) ^ θ := integral_parabolic_rpow_pos (by positivity)
  have hfac_neg : β * (2 : ℝ) ^ (θ - 1) - β < 0 := by nlinarith
  have hrewrite :
      (β * (2 : ℝ) ^ (θ - 1)) *
          (∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) ^ θ) -
        β * (∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) ^ θ) =
      (β * (2 : ℝ) ^ (θ - 1) - β) *
        (∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) ^ θ) := by ring
  rw [hrewrite]
  exact mul_neg_of_neg_of_pos hfac_neg hint_pos

private lemma abs_signedPower_thetaOne_le_one (t : ℝ) : |(|t| ^ ((1 : ℝ) - 2) * t)| ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · have hpos : 0 < |t| := abs_pos.mpr ht
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      show (1 : ℝ) - 2 = -(1 : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_one,
      inv_mul_cancel₀ hpos.ne']

private lemma signedPower_thetaOne_of_pos {t : ℝ} (ht : 0 < t) :
    |t| ^ ((1 : ℝ) - 2) * t = 1 := by
  rw [abs_of_pos ht, show (1 : ℝ) - 2 = -(1 : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_one,
    inv_mul_cancel₀ ht.ne']

private lemma signedPower_thetaOne_of_neg {t : ℝ} (ht : t < 0) :
    |t| ^ ((1 : ℝ) - 2) * t = -1 := by
  have hpos : 0 < -t := neg_pos.mpr ht
  rw [abs_of_neg ht, show (1 : ℝ) - 2 = -(1 : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_one,
    inv_neg, neg_mul, inv_mul_cancel₀ ht.ne]

private lemma integrable_reaction_thetaOne_lp
    (u v : Lp ℝ (ENNReal.ofReal 3)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    Integrable (fun x ↦ (|u x| ^ ((1 : ℝ) - 2) * u x) * v x)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have := isFiniteMeasure_volumeRestrict isBoundedLipschitzDomain_unitBall2D
  have hv_int : Integrable (fun x ↦ ‖v x‖)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((Lp.memLp v).integrable (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3)).norm
  have hmeas_sign : Measurable fun t : ℝ ↦ |t| ^ ((1 : ℝ) - 2) * t :=
    (continuous_abs.measurable.pow_const _).mul measurable_id
  have haesm : AEStronglyMeasurable (fun x ↦ (|u x| ^ ((1 : ℝ) - 2) * u x) * v x)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hmeas_sign.comp_aemeasurable
      (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)
  refine hv_int.mono' haesm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_signedPower_thetaOne_le_one _) (abs_nonneg _)).trans_eq
    (one_mul _)

private def reactionFunctionalThetaOneLp
    (u : Lp ℝ (ENNReal.ofReal 3)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    StrongDual ℝ (Lp ℝ (ENNReal.ofReal 3)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
        (|u x| ^ ((1 : ℝ) - 2) * u x) * v x
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (integrable_reaction_thetaOne_lp u v₁)
          (integrable_reaction_thetaOne_lp u v₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add v₁ v₂] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c v] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ ((2 : ℝ) / 3)).toReal)
    fun v ↦ by
      have := isFiniteMeasure_volumeRestrict isBoundedLipschitzDomain_unitBall2D
      have hv_int : Integrable (fun x ↦ ‖v x‖)
          (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
        ((Lp.memLp v).integrable (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3)).norm
      have hbound1 : ‖∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
            (|u x| ^ ((1 : ℝ) - 2) * u x) * v x‖ ≤
          ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), ‖v x‖ :=
        (norm_integral_le_integral_norm _).trans <|
          integral_mono (integrable_reaction_thetaOne_lp u v).norm hv_int fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_right (abs_signedPower_thetaOne_le_one _)
              (abs_nonneg _)).trans_eq (one_mul _)
      have hle_eLp : eLpNorm v 1
            (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          eLpNorm v (ENNReal.ofReal 3)
            (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) *
            (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) Set.univ) ^
              (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal 3).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
          (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3) zero_lt_one
      have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal 3).toReal = (2 : ℝ) / 3 := by
        rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hvol_eq : volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) Set.univ =
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [Measure.restrict_apply_univ, unitBall2D_coe]
      rw [hexp, hvol_eq] at hle_eLp
      have hvol_fin :
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ ((2 : ℝ) / 3) ≠ (∞ : ℝ≥0∞) :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top _).ne hvol_fin) hle_eLp
      rw [ENNReal.toReal_mul, ← Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v),
        ← ofReal_integral_norm_eq_lintegral_eNorm
          ((Lp.memLp v).integrable (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3)),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at hreal
      change ‖∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
          (|u x| ^ ((1 : ℝ) - 2) * u x) * v x‖ ≤ _
      exact hbound1.trans (hreal.trans_eq (mul_comm _ _))

private def pullbackStrongDual {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Y →L[ℝ] Z) (φ : StrongDual ℝ Z) : StrongDual ℝ Y :=
  φ.comp T

private lemma reactionFunctionalThetaOneLp_apply
    (u v : Lp ℝ (ENNReal.ofReal 3)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    reactionFunctionalThetaOneLp u v =
      ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
        (|u x| ^ ((1 : ℝ) - 2) * u x) * v x := by rfl

private lemma pullbackStrongDual_apply {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Y →L[ℝ] Z) (φ : StrongDual ℝ Z) (y : Y) :
    pullbackStrongDual T φ y = φ (T y) := by rfl

/-- Critical-exponent (`θ = 1 < p* = ∞`) reaction operator `B_1 : V → V*` on `unitBall2D`,
given by `⟨B_1 u, v⟩ = ∫_{B(0, 1)} |u|^{-1} u v dx`. -/
def reactionOpThetaOne
    (u : mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
      (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    StrongDual ℝ (mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2)
      isBoundedLipschitzDomain_unitBall2D (3 : ℝ)
      (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :=
  let T := valueOnVL (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
    (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))
  pullbackStrongDual T (reactionFunctionalThetaOneLp (T u))

/-- Integral evaluation formula for `reactionOpThetaOne`. -/
theorem reactionOpThetaOne_apply
    (u v : mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
      (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    reactionOpThetaOne u v = ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
      (|W1p.value (u : W1p volume unitBall2D (ENNReal.ofReal 3)) x| ^ ((1 : ℝ) - 2) *
        W1p.value (u : W1p volume unitBall2D (ENNReal.ofReal 3)) x) *
      W1p.value (v : W1p volume unitBall2D (ENNReal.ofReal 3)) x := by
  let T := valueOnVL (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
    (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))
  change pullbackStrongDual T (reactionFunctionalThetaOneLp (T u)) v = _
  rw [pullbackStrongDual_apply, reactionFunctionalThetaOneLp_apply]
  have hu : T u = W1p.value (u : W1p volume unitBall2D (ENNReal.ofReal 3)) :=
    valueOnVL_apply (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
      (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) u
  have hv : T v = W1p.value (v : W1p volume unitBall2D (ENNReal.ofReal 3)) :=
    valueOnVL_apply (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
      (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) v
  exact congrArg₂
    (fun (f g : Lp ℝ (ENNReal.ofReal 3)
        (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) ↦
      ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
        (|f x| ^ ((1 : ℝ) - 2) * f x) * g x) hu hv

private lemma value_smul_parabolic (c : ℝ) :
    W1p.value (((c • parabolicProfileV) :
        mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
          (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :
        W1p volume unitBall2D (ENNReal.ofReal 3)) =
      c • W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3)) := by
  let T := valueOnVL (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
    (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))
  have h1 : T (c • parabolicProfileV) =
      W1p.value (((c • parabolicProfileV) : _) : W1p volume unitBall2D (ENNReal.ofReal 3)) :=
    valueOnVL_apply (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
      (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) (c • parabolicProfileV)
  have h2 : T parabolicProfileV =
      W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3)) :=
    valueOnVL_apply (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
      (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) parabolicProfileV
  rw [← h1, ← h2]
  exact map_smul T c parabolicProfileV

private lemma reactionOpThetaOne_zero_apply
    (v : mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
      (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    reactionOpThetaOne 0 v = 0 := by
  rw [reactionOpThetaOne_apply]
  have hval0 : W1p.value ((0 : mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitBall2D (3 : ℝ)
        (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) :
      W1p volume unitBall2D (ENNReal.ofReal 3)) = 0 := by
    let T := valueOnVL (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D
      (3 : ℝ) (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))
    have h0 := valueOnVL_apply (Ω := unitBall2D) (by decide : 0 < 2)
      isBoundedLipschitzDomain_unitBall2D (3 : ℝ)
      (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) 0
    exact h0.symm.trans (map_zero T)
  rw [hval0]
  have hae : (fun x ↦ (|(0 : Lp ℝ (ENNReal.ofReal 3)
        (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) x| ^ ((1 : ℝ) - 2) *
        (0 : Lp ℝ (ENNReal.ofReal 3)
          (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) x) *
      W1p.value (v : W1p volume unitBall2D (ENNReal.ofReal 3)) x) =ᵐ[
      volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal 3)
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))] with x hx
    rw [hx, Pi.zero_apply]
    simp
  rw [integral_congr_ae hae, integral_zero]

private lemma reactionOpThetaOne_pos_smul_parabolic {c : ℝ} (hc : 0 < c) :
    reactionOpThetaOne (c • parabolicProfileV) parabolicProfileV =
      ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) := by
  rw [reactionOpThetaOne_apply, value_smul_parabolic c]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c
      (W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3))),
    parabolicProfileV_value_ae, parabolicProfileV_value_pos_ae] with x hxs hxv hpos
  rw [hxs, Pi.smul_apply, smul_eq_mul, signedPower_thetaOne_of_pos (mul_pos hc hpos), one_mul, hxv]

private lemma reactionOpThetaOne_neg_smul_parabolic {c : ℝ} (hc : 0 < c) :
    reactionOpThetaOne ((-c) • parabolicProfileV) parabolicProfileV =
      -(∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2)) := by
  rw [reactionOpThetaOne_apply, value_smul_parabolic (-c), ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (-c)
      (W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3))),
    parabolicProfileV_value_ae, parabolicProfileV_value_pos_ae] with x hxs hxv hpos
  rw [hxs, Pi.smul_apply, smul_eq_mul,
    signedPower_thetaOne_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hpos), neg_one_mul, hxv]

private lemma tendsto_smul_zero_nat {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ a n • x) atTop (𝓝 0) := by
  simpa only [zero_smul] using ha.smul_const x

/-- `reactionOpThetaOne` fails demicontinuity at `0`. -/
theorem not_isDemicontinuousOp_reactionOpThetaOne : ¬ IsDemicontinuousOp reactionOpThetaOne := by
  intro hdemi
  have huPos_lim :=
    tendsto_smul_zero_nat parabolicProfileV (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim := isDemicontinuousOp_iff.mp hdemi _ 0 huPos_lim parabolicProfileV
  have hfun : (fun n : ℕ ↦ reactionOpThetaOne (((1 : ℝ) / ((n : ℝ) + 1)) • parabolicProfileV)
        parabolicProfileV) =
      fun _ ↦ ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) :=
    funext fun n ↦ reactionOpThetaOne_pos_smul_parabolic (by positivity)
  have hlim' : Tendsto
      (fun _ : ℕ ↦ ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2))
      atTop (𝓝 0) := by
    convert hlim using 1
    · exact hfun.symm
    · exact congrArg nhds (reactionOpThetaOne_zero_apply parabolicProfileV).symm
  have hI_eq : ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim'
  have hI_pos : 0 < ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2) := by
    simpa [Real.rpow_one] using integral_parabolic_rpow_pos zero_le_one
  exact hI_pos.ne' hI_eq

/-- `reactionOpThetaOne` is not norm-to-norm continuous. -/
theorem not_continuous_reactionOpThetaOne : ¬ Continuous reactionOpThetaOne :=
  fun hcont ↦ not_isDemicontinuousOp_reactionOpThetaOne (isDemicontinuousOp_of_continuous hcont)

/-- **Erratum 3b (`main.tex:183, 642`)**: at `θ = 1 < p* = ∞` on `unitBall2D`, two sequences
`uPos, uNeg : ℕ → V` converging strongly to `0`—respectively a.e. strictly positive and a.e.
strictly negative on `B(0, 1)`—have constant strictly separated pairings `±c` (`c > 0`) against
`parabolicProfileV`, whereas `reactionOpThetaOne 0 parabolicProfileV = 0`; in particular
`reactionOpThetaOne` is neither demicontinuous nor continuous at `0`. -/
theorem exists_theta_eq_one_reaction_not_continuous_unitBall2D :
    ENNReal.ofReal (1 : ℝ) < sobolevCriticalExp 2 3 ∧
      ¬ IsDemicontinuousOp reactionOpThetaOne ∧
      ¬ Continuous reactionOpThetaOne ∧
      ∃ (uPos uNeg : ℕ → mixedSpaceV (Ω := unitBall2D) (by decide : 0 < 2)
          isBoundedLipschitzDomain_unitBall2D (3 : ℝ)
          (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) (c : ℝ),
        0 < c ∧
        Tendsto uPos atTop (𝓝 0) ∧
        Tendsto uNeg atTop (𝓝 0) ∧
        (∀ n : ℕ, ∀ᵐ x ∂volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
          0 < W1p.value (uPos n : W1p volume unitBall2D (ENNReal.ofReal 3)) x ∧
            W1p.value (uNeg n : W1p volume unitBall2D (ENNReal.ofReal 3)) x < 0) ∧
        reactionOpThetaOne 0 parabolicProfileV = 0 ∧
        (∀ n : ℕ, reactionOpThetaOne (uPos n) parabolicProfileV = c) ∧
        (∀ n : ℕ, reactionOpThetaOne (uNeg n) parabolicProfileV = -c) := by
  let c : ℝ := ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))), (1 - ‖x‖ ^ 2)
  have hc_pos : 0 < c := by
    simpa [c, Real.rpow_one] using integral_parabolic_rpow_pos zero_le_one
  have huPos_lim :=
    tendsto_smul_zero_nat parabolicProfileV (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have haNeg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have huNeg_lim := tendsto_smul_zero_nat parabolicProfileV haNeg
  refine ⟨by rw [sobolevCriticalExp_of_ge (by norm_num : (2 : ℝ) ≤ 3)]; exact ENNReal.ofReal_lt_top,
    not_isDemicontinuousOp_reactionOpThetaOne, not_continuous_reactionOpThetaOne,
    fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • parabolicProfileV,
    fun n ↦ (-(1 / ((n : ℝ) + 1))) • parabolicProfileV,
    c, hc_pos, huPos_lim, huNeg_lim, fun n ↦ ?_,
    reactionOpThetaOne_zero_apply parabolicProfileV,
    fun n ↦ reactionOpThetaOne_pos_smul_parabolic (by positivity),
    fun n ↦ reactionOpThetaOne_neg_smul_parabolic (by positivity)⟩
  have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hpos_val := value_smul_parabolic (1 / ((n : ℝ) + 1))
  have hneg_val := value_smul_parabolic (-(1 / ((n : ℝ) + 1)))
  dsimp only
  rw [hpos_val, hneg_val]
  filter_upwards [Lp.coeFn_smul (1 / ((n : ℝ) + 1))
      (W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3))),
    Lp.coeFn_smul (-(1 / ((n : ℝ) + 1)))
      (W1p.value (parabolicProfileV : W1p volume unitBall2D (ENNReal.ofReal 3))),
    parabolicProfileV_value_pos_ae] with x hx1 hx2 hpx
  rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨mul_pos hn_pos hpx, mul_neg_of_neg_of_pos (neg_neg_of_pos hn_pos) hpx⟩

end PlanarUnitDiskAndErratum3

/-! ### 3. Erratum 4 (`closure Γ₁ ∩ closure Γ₃ ≠ ∅` Forces `K = ∅` and Nonexistence) -/

section TouchingArcsAndErratum4

local instance instFactOneLeOfRealThreeTouching : Fact (1 ≤ ENNReal.ofReal 3) :=
  fact_one_le_ofReal (by norm_num)

/-- Open right semicircle `Γ₁ = {x ∈ ∂B(0, 1) | 0 < x 0}` on the planar unit disk. -/
def touchingArcΓ₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) | 0 < x 0}

/-- Lower-left quarter-circle `Γ₂ = {x ∈ ∂B(0, 1) | x 0 ≤ 0 ∧ x 1 < 0}` on `∂B(0, 1)`. -/
def touchingArcΓ₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) | x 0 ≤ 0 ∧ x 1 < 0}

/-- Upper-left quarter-circle `Γ₃ = {x ∈ ∂B(0, 1) | x 0 ≤ 0 ∧ 0 ≤ x 1}` on `∂B(0, 1)`. -/
def touchingArcΓ₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) | x 0 ≤ 0 ∧ 0 ≤ x 1}

private def mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma mkVec2_apply_zero (a b : ℝ) : mkVec2 a b 0 = a := by rfl

private lemma mkVec2_apply_one (a b : ℝ) : mkVec2 a b 1 = b := by rfl

private lemma norm_sq_mkVec2 (a b : ℝ) : ‖mkVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [mkVec2, Real.norm_eq_abs]

private lemma mkVec2_mem_frontier_unitBall2D {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    mkVec2 a b ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [unitBall2D_coe, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
    mem_sphere_zero_iff_norm]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_mkVec2, h, one_pow]

/-- The open right semicircle `touchingArcΓ₁` has strictly positive 1D surface measure. -/
theorem euclideanSurfaceMeasure_touchingArcΓ₁_pos :
    0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) touchingArcΓ₁ := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hne : (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}).Nonempty :=
    ⟨mkVec2 1 0, mkVec2_mem_frontier_unitBall2D (by norm_num), by simp [mkVec2_apply_zero]⟩
  exact euclideanSurfaceMeasure_inter_pos_of_isOpen (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitBall2D hopen hne

/-- The lower-left quarter-circle `touchingArcΓ₂` has strictly positive 1D surface measure. -/
theorem euclideanSurfaceMeasure_touchingArcΓ₂_pos :
    0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) touchingArcΓ₂ := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0 ∧ x 1 < 0}
  have hopen : IsOpen U :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hsq : (-1 / Real.sqrt 2) ^ 2 + (-1 / Real.sqrt 2) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hneg : -1 / Real.sqrt 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr two_pos)
  have hne : (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U).Nonempty :=
    ⟨mkVec2 (-1 / Real.sqrt 2) (-1 / Real.sqrt 2), mkVec2_mem_frontier_unitBall2D hsq, hneg, hneg⟩
  have hsub : frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U ⊆ touchingArcΓ₂ :=
    fun _ hx ↦ ⟨hx.1, hx.2.1.le, hx.2.2⟩
  exact (euclideanSurfaceMeasure_inter_pos_of_isOpen (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitBall2D hopen hne).trans_le (measure_mono hsub)

/-- The upper-left quarter-circle `touchingArcΓ₃` has strictly positive 1D surface measure. -/
theorem euclideanSurfaceMeasure_touchingArcΓ₃_pos :
    0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) touchingArcΓ₃ := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0 ∧ 0 < x 1}
  have hopen : IsOpen U :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  have hsq : (-1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hneg : -1 / Real.sqrt 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr two_pos)
  have hpos : 0 < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr two_pos)
  have hne : (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U).Nonempty :=
    ⟨mkVec2 (-1 / Real.sqrt 2) (1 / Real.sqrt 2), mkVec2_mem_frontier_unitBall2D hsq, hneg, hpos⟩
  have hsub : frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U ⊆ touchingArcΓ₃ :=
    fun _ hx ↦ ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  exact (euclideanSurfaceMeasure_inter_pos_of_isOpen (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitBall2D hopen hne).trans_le (measure_mono hsub)

/-- `(touchingArcΓ₁, touchingArcΓ₂, touchingArcΓ₃)` is a valid `IsMixedBoundaryPartition` of
`unitBall2D`. -/
theorem isMixedBoundaryPartition_touching_arcs_unitBall2D :
    IsMixedBoundaryPartition (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))
      touchingArcΓ₁ touchingArcΓ₂ touchingArcΓ₃ := by
  rw [isMixedBoundaryPartition_iff]
  have hm₁ : MeasurableSet touchingArcΓ₁ :=
    isClosed_frontier.measurableSet.inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
  have hm₂ : MeasurableSet touchingArcΓ₂ :=
    isClosed_frontier.measurableSet.inter <|
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet.inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet
  have hm₃ : MeasurableSet touchingArcΓ₃ :=
    isClosed_frontier.measurableSet.inter <|
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet.inter
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).measurableSet
  refine ⟨fun _ h ↦ h.1, fun _ h ↦ h.1, fun _ h ↦ h.1, hm₁, hm₂, hm₃,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2.1 h1.2,
    Set.disjoint_left.mpr fun _ h1 h3 ↦ not_lt_of_ge h3.2.1 h1.2,
    Set.disjoint_left.mpr fun _ h2 h3 ↦ not_lt_of_ge h3.2.2 h2.2.2,
    Set.ext fun x ↦ ?_, euclideanSurfaceMeasure_touchingArcΓ₁_pos⟩
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro hx
    rcases lt_or_ge (0 : ℝ) (x 0) with hx0 | hx0
    · exact Or.inl (Or.inl ⟨hx, hx0⟩)
    · rcases lt_or_ge (x 1) (0 : ℝ) with hx1 | hx1
      · exact Or.inl (Or.inr ⟨hx, hx0, hx1⟩)
      · exact Or.inr ⟨hx, hx0, hx1⟩

private lemma exists_arc_points_near_northPole {r : ℝ} (hr : 0 < r) :
    ∃ p₁ p₃ : EuclideanSpace ℝ (Fin 2),
      p₁ ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p₁ ∈ Metric.ball (mkVec2 0 1) r ∧ 0 < p₁ 0 ∧
      p₃ ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p₃ ∈ Metric.ball (mkVec2 0 1) r ∧ p₃ 0 < 0 ∧ 0 < p₃ 1 := by
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ_le_r : δ ≤ r / 2 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  have hcos_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], hδ_lt_pi2⟩
  have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
  have hdist_sq : ∀ s : ℝ, s ^ 2 = Real.sin δ ^ 2 →
      dist (mkVec2 s (Real.cos δ)) (mkVec2 0 1) < r := fun s hs ↦ by
    have hsub : mkVec2 s (Real.cos δ) - mkVec2 0 1 = mkVec2 s (Real.cos δ - 1) := by
      ext i
      fin_cases i <;> simp [mkVec2]
    rw [dist_eq_norm, hsub, ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sq_mkVec2, hs]
    have htrig := Real.sin_sq_add_cos_sq δ
    have hcos_le1 : Real.cos δ ≤ 1 := Real.cos_le_one δ
    have h1mcos : 1 - Real.cos δ ≤ Real.sin δ ^ 2 := by nlinarith
    have hsin_sq_le : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith
    have hquad : Real.sin δ ^ 2 + (Real.cos δ - 1) ^ 2 = 2 * (1 - Real.cos δ) := by nlinarith
    nlinarith
  refine ⟨mkVec2 (Real.sin δ) (Real.cos δ), mkVec2 (-Real.sin δ) (Real.cos δ),
    mkVec2_mem_frontier_unitBall2D (Real.sin_sq_add_cos_sq δ),
    mem_ball.mpr (hdist_sq (Real.sin δ) rfl), hsin_pos,
    mkVec2_mem_frontier_unitBall2D (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq δ),
    mem_ball.mpr (hdist_sq (-Real.sin δ) (neg_sq _)), neg_neg_of_pos hsin_pos, hcos_pos⟩

/-- The closures of `touchingArcΓ₁` and `touchingArcΓ₃` intersect at the north pole `(0, 1)`. -/
theorem not_disjoint_closure_touchingArcs_unitBall2D :
    ¬ Disjoint (closure touchingArcΓ₁) (closure touchingArcΓ₃) := by
  intro hdisj
  have hmem₃ : mkVec2 0 1 ∈ closure touchingArcΓ₃ :=
    subset_closure ⟨mkVec2_mem_frontier_unitBall2D (by norm_num),
      by simp [mkVec2_apply_zero, mkVec2_apply_one]⟩
  have hmem₁ : mkVec2 0 1 ∈ closure touchingArcΓ₁ := by
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨p₁, -, hp₁_fr, hp₁_ball, hp₁_pos, -⟩ := exists_arc_points_near_northPole hr
    exact ⟨p₁, ⟨hp₁_fr, hp₁_pos⟩, by simpa [dist_comm] using mem_ball.mp hp₁_ball⟩
  exact Set.disjoint_left.mp hdisj hmem₁ hmem₃

private lemma eq_const_at_northPole_of_ae_eq {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℝ}
    (hf : ContinuousOn f (closure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hae : f =ᵐ[(euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ]
      fun _ ↦ c)
    (hlocal : ∀ r : ℝ, 0 < r → ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ U ⊆ Metric.ball (mkVec2 0 1) r ∧
      frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U ⊆ Γ ∧
      (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U).Nonempty) :
    f (mkVec2 0 1) = c := by
  by_contra hne
  have hz_cl : mkVec2 0 1 ∈ closure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) :=
    frontier_subset_closure (mkVec2_mem_frontier_unitBall2D (by norm_num))
  have hε : 0 < |f (mkVec2 0 1) - c| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨r, hr_pos, hr_cont⟩ := Metric.continuousOn_iff.mp hf (mkVec2 0 1) hz_cl _ hε
  obtain ⟨U, hU_open, hU_ball, hU_Γ, hU_ne⟩ := hlocal r hr_pos
  have hpos := euclideanSurfaceMeasure_inter_pos_of_isOpen (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitBall2D hU_open hU_ne
  have hsub_ne : frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U ⊆ {x | f x ≠ c} := by
    intro x hx hfx
    have hdist := hr_cont x (frontier_subset_closure hx.1) (mem_ball.mp (hU_ball hx.2))
    rw [Real.dist_eq, hfx, abs_sub_comm] at hdist
    linarith
  have hmeas_inter : MeasurableSet (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U) :=
    isClosed_frontier.measurableSet.inter hU_open.measurableSet
  have hle : euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))
        (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U) ≤
      ((euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ)
        {x | f x ≠ c} := by
    calc euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))
            (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U)
        = ((euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ)
            (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U) := by
            rw [Measure.restrict_apply hmeas_inter, inter_eq_left.mpr hU_Γ]
      _ ≤ ((euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ)
            {x | f x ≠ c} := measure_mono hsub_ne
  have hzero : ((euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ)
      {x | f x ≠ c} = 0 := ae_iff.mp hae
  exact hpos.ne' (le_antisymm (hle.trans_eq hzero) zero_le)

/-- For every nonzero Dirichlet value `b ≠ 0`, the constraint set `dirichletSetK` on `unitBall2D`
for the touching boundary arcs `touchingArcΓ₁, touchingArcΓ₃` with `p = 3 > 2` is empty. -/
theorem dirichletSetK_eq_empty_touching_arcs_unitBall2D_of_ne_zero {b : ℝ} (hb : b ≠ 0) :
    dirichletSetK (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D 3
      touchingArcΓ₁ touchingArcΓ₃ b = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun u huK ↦ ?_
  have hdp : ((2 : ℕ) : ℝ) < (ENNReal.ofReal (3 : ℝ)).toReal := by
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  obtain ⟨f, hf_cont, -, hf_tr⟩ :=
    MeasureTheory.exists_continuousOn_frontierTraceEuclidLp_ae_eq (Ω := unitBall2D)
      (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D ENNReal.ofReal_ne_top hdp
      (u : W1p volume unitBall2D (ENNReal.ofReal 3))
  have hae₁ : f =ᵐ[(euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict
      touchingArcΓ₁] fun _ ↦ (0 : ℝ) := by
    have hu₁ : MeasureTheory.partialBoundaryTraceLp (Ω := unitBall2D) (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitBall2D ENNReal.ofReal_ne_top touchingArcΓ₁
        (u : W1p volume unitBall2D (ENNReal.ofReal 3)) = 0 :=
      (mem_mixedSpaceV_iff (Ω := unitBall2D) (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitBall2D 3 touchingArcΓ₁ u.1).mp u.2
    have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hu₁
    filter_upwards [ae_restrict_of_ae hf_tr,
      MeasureTheory.partialBoundaryTraceLp_ae_eq (Ω := unitBall2D) (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitBall2D ENNReal.ofReal_ne_top touchingArcΓ₁ u.1,
      hzero] with x hx1 hx2 hx3
    rw [← hx1, ← hx2, hx3, Pi.zero_apply]
  have hae₃ : f =ᵐ[(euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict
      touchingArcΓ₃] fun _ ↦ b := by
    have hu₃ := (mem_dirichletSetK_iff (Ω := unitBall2D) (by decide : 0 < 2)
      isBoundedLipschitzDomain_unitBall2D 3 touchingArcΓ₁ touchingArcΓ₃ b u).mp huK
    rw [traceOnVL_apply] at hu₃
    filter_upwards [ae_restrict_of_ae hf_tr,
      MeasureTheory.partialBoundaryTraceLp_ae_eq (Ω := unitBall2D) (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitBall2D ENNReal.ofReal_ne_top touchingArcΓ₃ u.1,
      hu₃] with x hx1 hx2 hx3
    rw [← hx1, ← hx2, hx3]
  have hf0 : f (mkVec2 0 1) = 0 :=
    eq_const_at_northPole_of_ae_eq hf_cont hae₁ fun r hr ↦ by
      obtain ⟨p₁, -, hp₁_fr, hp₁_ball, hp₁_pos, -⟩ := exists_arc_points_near_northPole hr
      refine ⟨Metric.ball (mkVec2 0 1) r ∩ {x | 0 < x 0},
        isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)),
        inter_subset_left, fun _ hx ↦ ⟨hx.1, hx.2.2⟩, ⟨p₁, hp₁_fr, hp₁_ball, hp₁_pos⟩⟩
  have hfb : f (mkVec2 0 1) = b :=
    eq_const_at_northPole_of_ae_eq hf_cont hae₃ fun r hr ↦ by
      obtain ⟨-, p₃, -, -, -, hp₃_fr, hp₃_ball, hp₃_neg, hp₃_pos⟩ :=
        exists_arc_points_near_northPole hr
      refine ⟨Metric.ball (mkVec2 0 1) r ∩ {x | x 0 < 0 ∧ 0 < x 1},
        isOpen_ball.inter ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
          (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))),
        inter_subset_left, fun _ hx ↦ ⟨hx.1, hx.2.2.1.le, hx.2.2.2.le⟩,
        ⟨p₃, hp₃_fr, hp₃_ball, hp₃_neg, hp₃_pos⟩⟩
  exact hb (hfb.symm.trans hf0)

/-- **Erratum 4 (`main.tex:180–182, 449, 600`)**: for `b = 1` on `unitBall2D` (`p = 3`), the
inhomogeneous Dirichlet constraint set `K` for the touching arcs `touchingArcΓ₁, touchingArcΓ₃`
is empty. -/
theorem dirichletSetK_eq_empty_touching_arcs_unitBall2D :
    dirichletSetK (Ω := unitBall2D) (by decide : 0 < 2) isBoundedLipschitzDomain_unitBall2D 3
      touchingArcΓ₁ touchingArcΓ₃ 1 = ∅ :=
  dirichletSetK_eq_empty_touching_arcs_unitBall2D_of_ne_zero one_ne_zero

/-- **Erratum 4 nonexistence (`main.tex:600`)**: Problem 1 on `unitBall2D` (`p = 3`, `q = 2`,
`b = 1`) with the touching boundary partition `(touchingArcΓ₁, touchingArcΓ₂, touchingArcΓ₃)`
admits no weak solution for any parameters `μ_param, β, θ` and any data `g, r`. -/
theorem not_exists_isWeakSolutionProblem1_touching_arcs_unitBall2D
    (μ_param β θ : ℝ) (g r : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ ∃ u : W1p volume unitBall2D (ENNReal.ofReal 3),
      IsWeakSolutionProblem1 (Ω := unitBall2D) (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitBall2D touchingArcΓ₁ touchingArcΓ₂ touchingArcΓ₃
        3 2 μ_param β θ 1 g r u := by
  rintro ⟨u, hu⟩
  have hd2 : 0 < 2 := by decide
  rcases isWeakSolutionProblem1_iff.mp hu with ⟨hu₁, hu₃, -⟩
  have huV : u ∈ mixedSpaceV (Ω := unitBall2D) hd2
      isBoundedLipschitzDomain_unitBall2D (3 : ℝ) touchingArcΓ₁ :=
    (mem_mixedSpaceV_iff (Ω := unitBall2D) hd2
      isBoundedLipschitzDomain_unitBall2D (3 : ℝ) touchingArcΓ₁ u).mpr hu₁
  have huK : (⟨u, huV⟩ : mixedSpaceV (Ω := unitBall2D) hd2
        isBoundedLipschitzDomain_unitBall2D (3 : ℝ) touchingArcΓ₁) ∈
      dirichletSetK (Ω := unitBall2D) hd2
        isBoundedLipschitzDomain_unitBall2D (3 : ℝ) touchingArcΓ₁ touchingArcΓ₃ 1 :=
    (mem_dirichletSetK_iff (Ω := unitBall2D) hd2
      isBoundedLipschitzDomain_unitBall2D (3 : ℝ) touchingArcΓ₁ touchingArcΓ₃ 1 ⟨u, huV⟩).mpr <| by
      rw [traceOnVL_apply]
      exact hu₃
  exact Set.eq_empty_iff_forall_notMem.mp dirichletSetK_eq_empty_touching_arcs_unitBall2D
    ⟨u, huV⟩ huK

local instance instFactOneLeOfRealConjThree :
    Fact (1 ≤ ENNReal.ofReal (Real.conjExponent 3)) :=
  fact_one_le_ofReal (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 3)).symm.lt.le

/-- Zero distributed and Neumann data `(g = 0, r = 0)` with `b = 1` satisfy the comparison sign
hypothesis `H(0)` (`IsComparisonSignCondition`) on `unitBall2D` with `touchingArcΓ₂`. -/
theorem isComparisonSignCondition_touching_arcs_zero_data :
    IsComparisonSignCondition (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) touchingArcΓ₂
      (0 : Lp ℝ (ENNReal.ofReal (Real.conjExponent 3))
        (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (0 : Lp ℝ (ENNReal.ofReal (Real.conjExponent 3))
        ((euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict
          touchingArcΓ₂)) 1 := by
  rw [isComparisonSignCondition_iff]
  refine ⟨?_, ?_, one_pos⟩
  · filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal (Real.conjExponent 3))
      (volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))] with x hx
    exact hx.le
  · filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal (Real.conjExponent 3))
      ((euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        touchingArcΓ₂)] with x hx
    exact hx.ge

end TouchingArcsAndErratum4

end Papers.arxiv_2309_08458

end
