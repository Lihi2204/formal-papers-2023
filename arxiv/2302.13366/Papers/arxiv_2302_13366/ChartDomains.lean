module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Bakiev, A. A. Kon'kov, "On the
   existence of solutions of the Dirichlet problem for $p$-Laplacian on Riemannian manifolds",
   arXiv:2302.13366 (v1), https://arxiv.org/abs/2302.13366. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13366.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Analysis.Sobolev.Poincare.Slab
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Coordinate Chart Half-Balls, Exhaustions, and Poincaré Building Blocks

This module provides coordinate chart half-balls `IsChartHalfBall`, connected finite unions of
chart half-balls `IsChartHalfBallUnion`, exhaustions of connected second-countable Riemannian
manifolds with boundary by `IsChartHalfBallUnion` domains, and shared Poincaré–Wirtinger building
blocks (Jensen/Hölder estimates, mean-shift estimates, overlap gluing, coordinate chart pullback
for affine isometries, and the boundary Poincaré–Friedrichs reduction) used both for the genuine
Lipschitz-domain Poincaré inequalities in `Papers.«arxiv-2302.13366».Poincare` and for the
manifold exhaustion in `Papers.«arxiv-2302.13366».Necessity` and
`Papers.«arxiv-2302.13366».Sufficiency`.

## Main declarations

* `Papers.«arxiv-2302.13366».IsChartHalfBall`: coordinate chart half-ball `V ⊆ M` centered at
  `c ∈ M` of radius `r > 0` with uniform metric and volume density bounds on the `2 * r` ball.
* `Papers.«arxiv-2302.13366».IsChartHalfBallUnion`: inductive connected finite union of coordinate
  chart half-balls.
* `Papers.«arxiv-2302.13366».exists_isChartHalfBall_subset`: every open neighborhood `U` of
  `c ∈ M` contains the closure of a coordinate chart half-ball centered at `c`.
* `Papers.«arxiv-2302.13366».exists_exhaustion_isChartHalfBallUnion`: exhaustion of a connected
  second-countable manifold `M` by increasing `IsChartHalfBallUnion` domains `Ω_i` with
  `closure (Ω i) ⊆ Ω (i + 1)` and `⋃ i, Ω i = univ`.
* `Papers.«arxiv-2302.13366».exists_poincare_mean_le_of_isChartHalfBall`,
  `Papers.«arxiv-2302.13366».exists_poincare_mean_le_union_of_nonempty_inter`,
  `Papers.«arxiv-2302.13366».exists_poincare_subset_mean_of_mean`: reusable local, gluing, and
  subset-mean Poincaré inequalities.
* `Papers.«arxiv-2302.13366».exists_poincare_mean_le_of_isChartHalfBallUnion`,
  `Papers.«arxiv-2302.13366».exists_poincare_subset_mean_le_of_isChartHalfBallUnion`: Poincaré
  inequalities on the exhaustion domains `IsChartHalfBallUnion`.

## Source correspondence

* `main.tex`, Section 2:
  * Exhaustion by pre-compact open domains `Ω_i ⊂ Ω_{i+1}` (lines 927–928):
    `exists_exhaustion_isChartHalfBallUnion`.
-/

public section

noncomputable section

open Bornology Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2302_13366

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instIsManifoldOneChartDomains : IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

private abbrev ModelE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev SplitF (n : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-! ### 1. Coordinate Chart Half-Balls and Connected Finite Unions -/

/-- `IsChartHalfBall c r V` asserts that `V` is a coordinate chart half-ball of radius `r > 0`
centered at `c ∈ M` whose closed ball lies inside `(extChartAt (𝓡∂ (n + 1)) c).target` with
uniform metric and volume density bounds on the `2 * r` chart ball. -/
def IsChartHalfBall (c : M) (r : ℝ) (V : Set M) : Prop :=
  0 < r ∧
    V = (extChartAt (𝓡∂ (n + 1)) c).source ∩
      (extChartAt (𝓡∂ (n + 1)) c) ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) c c) r ∧
    closedBall (extChartAt (𝓡∂ (n + 1)) c c) r ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target ∧
    ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target ∧
    ∃ C₁ > 0, ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)),
      (∀ f : M → ℝ,
        ‖fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) c).symm) y‖ ≤
          C₁ * ‖mgradient (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) c).symm y)‖) ∧
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c / 2 <
        TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
          ((extChartAt (𝓡∂ (n + 1)) c).symm y) ∧
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
        ((extChartAt (𝓡∂ (n + 1)) c).symm y) <
        2 * TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c

theorem isChartHalfBall_def (c : M) (r : ℝ) (V : Set M) :
    IsChartHalfBall (n := n) c r V ↔
      0 < r ∧
        V = (extChartAt (𝓡∂ (n + 1)) c).source ∩
          (extChartAt (𝓡∂ (n + 1)) c) ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) c c) r ∧
        closedBall (extChartAt (𝓡∂ (n + 1)) c c) r ∩ range (𝓡∂ (n + 1)) ⊆
          (extChartAt (𝓡∂ (n + 1)) c).target ∧
        ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
          (extChartAt (𝓡∂ (n + 1)) c).target ∧
        ∃ C₁ > 0, ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)),
          (∀ f : M → ℝ,
            ‖fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) c).symm) y‖ ≤
              C₁ * ‖mgradient (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) c).symm y)‖) ∧
          TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c / 2 <
            TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
              ((extChartAt (𝓡∂ (n + 1)) c).symm y) ∧
          TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
            ((extChartAt (𝓡∂ (n + 1)) c).symm y) <
            2 * TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c := by
  rw [IsChartHalfBall]

@[simp, grind =]
theorem isChartHalfBall_iff {c : M} {r : ℝ} {V : Set M} :
    IsChartHalfBall (n := n) c r V ↔
      0 < r ∧
        V = (extChartAt (𝓡∂ (n + 1)) c).source ∩
          (extChartAt (𝓡∂ (n + 1)) c) ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) c c) r ∧
        closedBall (extChartAt (𝓡∂ (n + 1)) c c) r ∩ range (𝓡∂ (n + 1)) ⊆
          (extChartAt (𝓡∂ (n + 1)) c).target ∧
        ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
          (extChartAt (𝓡∂ (n + 1)) c).target ∧
        ∃ C₁ > 0, ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)),
          (∀ f : M → ℝ,
            ‖fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) c).symm) y‖ ≤
              C₁ * ‖mgradient (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) c).symm y)‖) ∧
          TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c / 2 <
            TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
              ((extChartAt (𝓡∂ (n + 1)) c).symm y) ∧
          TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
            ((extChartAt (𝓡∂ (n + 1)) c).symm y) <
            2 * TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c := by
  rw [IsChartHalfBall]

/-- `IsChartHalfBallUnion G` asserts that `G ⊆ M` is constructed inductively as a connected finite
union of coordinate chart half-balls. These pre-compact open domains are used to build manifold
exhaustions in the proof of Theorem 2.1. -/
inductive IsChartHalfBallUnion : Set M → Prop
  | of_chartHalfBall {c : M} {r : ℝ} {V : Set M}
      (h : IsChartHalfBall (n := n) c r V) : IsChartHalfBallUnion V
  | union {G₁ G₂ : Set M}
      (hG₁ : IsChartHalfBallUnion G₁)
      (hG₂ : IsChartHalfBallUnion G₂)
      (hinter : (G₁ ∩ G₂).Nonempty) : IsChartHalfBallUnion (G₁ ∪ G₂)

theorem IsChartHalfBall.isOpen {c : M} {r : ℝ} {V : Set M}
    (h : IsChartHalfBall (n := n) c r V) : IsOpen V := by
  rw [h.2.1]
  exact isOpen_extChartAt_preimage' c isOpen_ball

theorem IsChartHalfBall.center_mem {c : M} {r : ℝ} {V : Set M}
    (h : IsChartHalfBall (n := n) c r V) : c ∈ V := by
  rw [h.2.1]
  exact ⟨mem_extChartAt_source c, mem_ball_self h.1⟩

theorem IsChartHalfBall.nonempty {c : M} {r : ℝ} {V : Set M}
    (h : IsChartHalfBall (n := n) c r V) : V.Nonempty :=
  ⟨c, h.center_mem⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma closure_chartHalfBall_subset_image_closedBall [T2Space M]
    (c : M) (r : ℝ) {V : Set M}
    (hV : V = (extChartAt (𝓡∂ (n + 1)) c).source ∩
      (extChartAt (𝓡∂ (n + 1)) c) ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) c c) r)
    (hcl : closedBall (extChartAt (𝓡∂ (n + 1)) c c) r ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target) :
    IsCompact ((extChartAt (𝓡∂ (n + 1)) c).symm ''
      (closedBall (extChartAt (𝓡∂ (n + 1)) c c) r ∩ range (𝓡∂ (n + 1)))) ∧
    closure V ⊆ (extChartAt (𝓡∂ (n + 1)) c).symm ''
      (closedBall (extChartAt (𝓡∂ (n + 1)) c c) r ∩ range (𝓡∂ (n + 1))) := by
  set φ := extChartAt (𝓡∂ (n + 1)) c
  set S := closedBall (φ c) r ∩ range (𝓡∂ (n + 1))
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (φ c) r).inter_right (𝓡∂ (n + 1)).isClosed_range
  have hK_comp : IsCompact (φ.symm '' S) :=
    hS_comp.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hcl)
  refine ⟨hK_comp, closure_minimal ?_ hK_comp.isClosed⟩
  rw [hV]
  rintro x ⟨hxsrc, hxb⟩
  refine ⟨φ x, ⟨ball_subset_closedBall hxb,
    extChartAt_target_subset_range c (φ.map_source hxsrc)⟩, φ.left_inv hxsrc⟩

theorem IsChartHalfBall.isCompact_closure [T2Space M] {c : M} {r : ℝ} {V : Set M}
    (h : IsChartHalfBall (n := n) c r V) : IsCompact (closure V) := by
  obtain ⟨hK, hsub⟩ := closure_chartHalfBall_subset_image_closedBall c r h.2.1 h.2.2.1
  exact hK.of_isClosed_subset isClosed_closure hsub

theorem IsChartHalfBallUnion.isOpen {G : Set M}
    (hG : IsChartHalfBallUnion (n := n) G) : IsOpen G := by
  induction hG with
  | of_chartHalfBall h => exact h.isOpen
  | union _ _ _ ih₁ ih₂ => exact ih₁.union ih₂

theorem IsChartHalfBallUnion.nonempty {G : Set M}
    (hG : IsChartHalfBallUnion (n := n) G) : G.Nonempty := by
  induction hG with
  | of_chartHalfBall h => exact h.nonempty
  | union _ _ _ ih₁ _ => exact ih₁.mono subset_union_left

theorem IsChartHalfBallUnion.isCompact_closure [T2Space M] {G : Set M}
    (hG : IsChartHalfBallUnion (n := n) G) : IsCompact (closure G) := by
  induction hG with
  | of_chartHalfBall h => exact h.isCompact_closure
  | union _ _ _ ih₁ ih₂ =>
    rw [closure_union]
    exact ih₁.union ih₂

variable [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
  (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instIsContinuousRiemannianBundleChartDomains :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)

/-- Every open neighborhood `U` of `c ∈ M` contains the closure of a coordinate chart half-ball
`V` centered at `c`. -/
theorem exists_isChartHalfBall_subset [T2Space M] (c : M) {U : Set M}
    (hU : IsOpen U) (hc : c ∈ U) :
    ∃ r > 0, ∃ V : Set M, IsChartHalfBall (n := n) c r V ∧ c ∈ V ∧ closure V ⊆ U := by
  obtain ⟨C₁, hC₁, r₀, hr₀, hball₀, hbounds₀⟩ :=
    exists_chart_halfBall_bounds (I := 𝓡∂ (n + 1)) (M := M) c
  set φ := extChartAt (𝓡∂ (n + 1)) c
  have hsymm : Tendsto φ.symm (𝓝[range (𝓡∂ (n + 1))] (φ c)) (𝓝 c) := by
    have hcont : ContinuousWithinAt φ.symm φ.target (φ c) :=
      continuousOn_extChartAt_symm c (φ c) (mem_extChartAt_target c)
    have hnhds : 𝓝[range (𝓡∂ (n + 1))] (φ c) ≤ 𝓝[φ.target] (φ c) :=
      nhdsWithin_le_iff.mpr (extChartAt_target_mem_nhdsWithin c)
    simpa [φ.left_inv (mem_extChartAt_source c)] using hcont.tendsto.mono_left hnhds
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hsymm.eventually (hU.mem_nhds hc))
  let r : ℝ := min r₀ (r₁ / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hr₁)
  have hr_le₀ : r ≤ r₀ := min_le_left _ _
  have hr_lt₁ : r < r₁ := (min_le_right r₀ (r₁ / 2)).trans_lt (half_lt_self hr₁)
  let V : Set M := φ.source ∩ φ ⁻¹' ball (φ c) r
  have h2r_sub : ball (φ c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
      ball (φ c) (2 * r₀) ∩ range (𝓡∂ (n + 1)) :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hcl_sub : closedBall (φ c) r ∩ range (𝓡∂ (n + 1)) ⊆
      ball (φ c) (2 * r) ∩ range (𝓡∂ (n + 1)) :=
    inter_subset_inter_left _ (closedBall_subset_ball (by linarith))
  have hchart : IsChartHalfBall (n := n) c r V := by
    refine ⟨hr, rfl, (hcl_sub.trans h2r_sub).trans hball₀, h2r_sub.trans hball₀,
      C₁, hC₁, fun y hy ↦ ?_⟩
    have hb := hbounds₀ y (h2r_sub hy)
    exact ⟨hb.1, hb.2.1, hb.2.2⟩
  refine ⟨r, hr, V, hchart, hchart.center_mem, ?_⟩
  obtain ⟨_, hclV⟩ := closure_chartHalfBall_subset_image_closedBall c r rfl hchart.2.2.1
  refine hclV.trans ?_
  rintro _ ⟨y, ⟨hyb, hyr⟩, rfl⟩
  exact hball₁ ⟨(closedBall_subset_ball hr_lt₁) hyb, hyr⟩

/-- On a connected manifold `M`, any basepoint `x₀ : M` and compact set `K ⊆ M` are contained in a
connected finite union of coordinate chart half-balls `G ⊆ M`. -/
theorem exists_isChartHalfBallUnion_superset_of_isCompact
    [T2Space M] [ConnectedSpace M] (x₀ : M) {K : Set M} (hK : IsCompact K) :
    ∃ G : Set M, IsChartHalfBallUnion (n := n) G ∧ x₀ ∈ G ∧ K ⊆ G := by
  classical
  let S : Set M :=
    {y : M | ∃ G : Set M, IsChartHalfBallUnion (n := n) G ∧ x₀ ∈ G ∧ y ∈ G}
  obtain ⟨r₀, _, V₀, hV₀, hx₀V₀, _⟩ :=
    exists_isChartHalfBall_subset (n := n) x₀ isOpen_univ (mem_univ x₀)
  have hG₀ : IsChartHalfBallUnion (n := n) V₀ := .of_chartHalfBall hV₀
  have hx₀S : x₀ ∈ S := ⟨V₀, hG₀, hx₀V₀, hx₀V₀⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨G, hG, hx₀G, hyG⟩
    exact ⟨G, fun z hzG ↦ ⟨G, hG, hx₀G, hzG⟩, hG.isOpen, hyG⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hyS
    obtain ⟨ry, _, Vy, hVy, hyVy, _⟩ :=
      exists_isChartHalfBall_subset (n := n) y isOpen_univ (mem_univ y)
    refine ⟨Vy, fun z hzVy hzS ↦ hyS ?_, hVy.isOpen, hyVy⟩
    rcases hzS with ⟨G, hG, hx₀G, hzG⟩
    exact ⟨G ∪ Vy, .union hG (.of_chartHalfBall hVy) ⟨z, hzG, hzVy⟩,
      Or.inl hx₀G, Or.inr hyVy⟩
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x₀, hx₀S⟩
  have hall (y : M) : ∃ G : Set M, IsChartHalfBallUnion (n := n) G ∧ x₀ ∈ G ∧ y ∈ G := by
    have hy : y ∈ S := hS_univ ▸ mem_univ y
    exact hy
  choose Gy hGy hx₀Gy hyGy using hall
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Gy (fun y ↦ (hGy y).isOpen)
     (fun y _ ↦ mem_iUnion.mpr ⟨y, hyGy y⟩)
  have hfin : ∀ s : Finset M,
      IsChartHalfBallUnion (n := n) (V₀ ∪ ⋃ y ∈ s, Gy y) ∧
        x₀ ∈ V₀ ∪ ⋃ y ∈ s, Gy y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using ⟨hG₀, hx₀V₀⟩
    | @insert a s _ ih =>
      have heq : V₀ ∪ (⋃ y ∈ insert a s, Gy y) = (V₀ ∪ ⋃ y ∈ s, Gy y) ∪ Gy a := by
        ext z
        simp only [mem_union, mem_iUnion, Finset.mem_insert]
        constructor
        · rintro (hz | ⟨y, rfl | hys, hzy⟩)
          · exact Or.inl (Or.inl hz)
          · exact Or.inr hzy
          · exact Or.inl (Or.inr ⟨y, hys, hzy⟩)
        · rintro ((hz | ⟨y, hys, hzy⟩) | hza)
          · exact Or.inl hz
          · exact Or.inr ⟨y, Or.inr hys, hzy⟩
          · exact Or.inr ⟨a, Or.inl rfl, hza⟩
      rw [heq]
      exact ⟨.union ih.1 (hGy a) ⟨x₀, ih.2, hx₀Gy a⟩, Or.inl ih.2⟩
  refine ⟨V₀ ∪ ⋃ y ∈ t, Gy y, (hfin t).1, (hfin t).2, ht.trans subset_union_right⟩

/-- Exhaustion of a connected second-countable Riemannian manifold `M` by an increasing sequence of
connected finite unions of chart half-balls `Ω i` with `closure (Ω i) ⊆ Ω (i + 1)` and
`⋃ i, Ω i = univ`. -/
theorem exists_exhaustion_isChartHalfBallUnion
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] (x₀ : M) :
    ∃ Ω : ℕ → Set M,
      (∀ i, IsChartHalfBallUnion (n := n) (Ω i)) ∧
      x₀ ∈ Ω 0 ∧
      (∀ i, closure (Ω i) ⊆ Ω (i + 1)) ∧
      (∀ i, Ω i ⊆ Ω (i + 1)) ∧
      (⋃ i, Ω i) = univ := by
  classical
  have hloc (x : M) : ∃ r > 0, ∃ V : Set M,
      IsChartHalfBall (n := n) x r V ∧ x ∈ V ∧ closure V ⊆ univ :=
    exists_isChartHalfBall_subset (n := n) x isOpen_univ (mem_univ x)
  choose rHr hrHr V hV hxV _ using hloc
  obtain ⟨s, hs_count, hs_cov⟩ := IsLindelof.elim_countable_subcover isLindelof_univ
    V (fun x ↦ (hV x).isOpen) (fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  obtain ⟨pts, hpts_surj⟩ :=
    Set.Countable.exists_surjective (insert_nonempty x₀ s) (hs_count.insert x₀)
  obtain ⟨G₀, hG₀, hx₀G₀, hsub₀⟩ :=
    exists_isChartHalfBallUnion_superset_of_isCompact (n := n) x₀
      (hV (pts 0).1).isCompact_closure
  have hstep (i : ℕ) (G : Set M) :
      ∃ G' : Set M, IsChartHalfBallUnion (n := n) G' ∧ x₀ ∈ G' ∧
        (IsChartHalfBallUnion (n := n) G →
          closure G ∪ closure (V (pts (i + 1)).1) ⊆ G') := by
    by_cases hG : IsChartHalfBallUnion (n := n) G
    · obtain ⟨G', hG', hx₀G', hsub'⟩ :=
        exists_isChartHalfBallUnion_superset_of_isCompact (n := n) x₀
          (hG.isCompact_closure.union (hV (pts (i + 1)).1).isCompact_closure)
      exact ⟨G', hG', hx₀G', fun _ ↦ hsub'⟩
    · exact ⟨G₀, hG₀, hx₀G₀, fun h ↦ (hG h).elim⟩
  choose nextG hnextG _ hnext_sub using hstep
  let Ω : ℕ → Set M := fun i ↦ Nat.recOn i G₀ nextG
  have hΩ_dom : ∀ i, IsChartHalfBallUnion (n := n) (Ω i) := by
    intro i
    induction i with
    | zero => exact hG₀
    | succ i _ => exact hnextG i (Ω i)
  have hΩ_cl (i : ℕ) : closure (Ω i) ⊆ Ω (i + 1) :=
    subset_union_left.trans (hnext_sub i (Ω i) (hΩ_dom i))
  have hΩ_mono (i : ℕ) : Ω i ⊆ Ω (i + 1) :=
    subset_closure.trans (hΩ_cl i)
  have hpts_sub (i : ℕ) : V (pts i).1 ⊆ Ω i := by
    cases i with
    | zero => exact subset_closure.trans hsub₀
    | succ i =>
      exact subset_closure.trans (subset_union_right.trans (hnext_sub i (Ω i) (hΩ_dom i)))
  refine ⟨Ω, hΩ_dom, hx₀G₀, hΩ_cl, hΩ_mono, eq_univ_of_forall fun x ↦ ?_⟩
  rcases mem_iUnion₂.mp (hs_cov (mem_univ x)) with ⟨y, hys, hxy⟩
  obtain ⟨k, hk⟩ := hpts_surj ⟨y, mem_insert_of_mem x₀ hys⟩
  have hpt : (pts k).1 = y := congrArg Subtype.val hk
  exact mem_iUnion.mpr ⟨k, hpts_sub k (hpt.symm ▸ hxy)⟩

variable [MeasurableSpace M] [BorelSpace M]

theorem IsChartHalfBallUnion.measure_ne_zero [LindelofSpace M] {G : Set M}
    (hG : IsChartHalfBallUnion (n := n) G) :
    TauCeti.riemannianVolume (𝓡∂ (n + 1)) M G ≠ 0 :=
  Measure.IsOpenPosMeasure.open_pos G hG.isOpen hG.nonempty

theorem IsChartHalfBallUnion.measure_lt_top [T2Space M] [LindelofSpace M] {G : Set M}
    (hG : IsChartHalfBallUnion (n := n) G) :
    TauCeti.riemannianVolume (𝓡∂ (n + 1)) M G < ⊤ :=
  (measure_mono subset_closure).trans_lt hG.isCompact_closure.measure_lt_top

/-! ### 2. Shared Integral, Mean-Shift, Subset-Mean, and Overlap-Gluing Estimates -/

/-- Jensen / Hölder inequality on a finite-measure subset `S`:
`|∫_S f dV|^p ≤ (dV.real S)^{p - 1} ∫_S |f|^p dV` for `1 ≤ p` and `f ∈ L^p(S, dV)`. -/
theorem rpow_abs_setIntegral_le_measureReal_rpow_mul [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {S : Set M} (hS_fin : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M S < ⊤)
    {f : M → ℝ}
    (hf_lp : MemLp f (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict S)) :
    |∫ x in S, f x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)| ^ p ≤
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real S) ^ (p - 1) *
        ∫ x in S, |f x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : IsFiniteMeasure (dV.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
  have hf_int : IntegrableOn f S dV :=
    hf_lp.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hf_abs : IntegrableOn (fun x ↦ |f x|) S dV := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hf_int.norm
  have hfp_int : IntegrableOn (fun x ↦ |f x| ^ p) S dV := by
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hf_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have h1 : |∫ x in S, f x ∂dV| ≤ ∫ x in S, |f x| ∂dV := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have h2 : ENNReal.ofReal (|∫ x in S, f x ∂dV| ^ p) ≤
      ENNReal.ofReal (((dV.real S) ^ (p - 1)) * ∫ x in S, |f x| ^ p ∂dV) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    calc (ENNReal.ofReal |∫ x in S, f x ∂dV|) ^ p
        ≤ (ENNReal.ofReal (∫ x in S, |f x| ∂dV)) ^ p :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hp0.le
      _ = (∫⁻ x in S, ENNReal.ofReal |f x| ∂dV) ^ p := by
          rw [ofReal_integral_eq_lintegral_ofReal hf_abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      _ ≤ ((dV.restrict S) univ) ^ (p - 1) *
            ∫⁻ x in S, (ENNReal.ofReal |f x|) ^ p ∂dV :=
          TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := dV.restrict S) hp
      _ = ENNReal.ofReal (((dV.real S) ^ (p - 1)) * ∫ x in S, |f x| ^ p ∂dV) := by
          have hmu : (dV.restrict S) univ = ENNReal.ofReal (dV.real S) := by
            rw [Measure.restrict_apply_univ, measureReal_def, ENNReal.ofReal_toReal hS_fin.ne]
          have hpow : (ENNReal.ofReal (dV.real S)) ^ (p - 1) =
              ENNReal.ofReal ((dV.real S) ^ (p - 1)) :=
            ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (sub_nonneg.mpr hp)
          have hlint : ∫⁻ x in S, (ENNReal.ofReal |f x|) ^ p ∂dV =
              ENNReal.ofReal (∫ x in S, |f x| ^ p ∂dV) := by
            rw [ofReal_integral_eq_lintegral_ofReal hfp_int
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
            refine lintegral_congr fun x ↦ ?_
            exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le
          rw [hmu, hpow, hlint,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg (p - 1))]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg measureReal_nonneg (p - 1))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))).mp h2

/-- Comparing the `L^p(G)` deviation from the mean `α = (1 / dV.real G) * ∫_G u dV` against any
constant `a : ℝ`: `∫_G |u - α|^p dV ≤ 2^{p + 1} ∫_G |u - a|^p dV`. -/
theorem setIntegral_abs_sub_mean_rpow_le_mul_sub_const [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G : Set M}
    (hG_pos : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M G ≠ 0)
    (hG_fin : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M G < ⊤)
    {u : M → ℝ}
    (hu_lp : MemLp u (ENNReal.ofReal p)
      ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict G))
    (a : ℝ) :
    let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G) *
      ∫ x in G, u x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
    ∫ x in G, |u x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
      (2 : ℝ) ^ (p + 1) *
        ∫ x in G, |u x - a| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  intro α
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : IsFiniteMeasure (dV.restrict G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hG_fin⟩
  have hG_rpos : 0 < dV.real G := ENNReal.toReal_pos hG_pos hG_fin.ne
  have hu_int : IntegrableOn u G dV :=
    hu_lp.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hua_lp : MemLp (fun x ↦ u x - a) (ENNReal.ofReal p) (dV.restrict G) :=
    hu_lp.sub (memLp_const a)
  have hua_int : IntegrableOn (fun x ↦ |u x - a| ^ p) G dV := by
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hua_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have huα_lp : MemLp (fun x ↦ u x - α) (ENNReal.ofReal p) (dV.restrict G) :=
    hu_lp.sub (memLp_const α)
  have huα_int : IntegrableOn (fun x ↦ |u x - α| ^ p) G dV := by
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      huα_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have hdiff_eq : dV.real G * (α - a) = ∫ x in G, (u x - a) ∂dV := by
    rw [integral_sub hu_int (integrableOn_const hG_fin.ne), setIntegral_const, smul_eq_mul]
    dsimp only [α]
    field_simp [hG_rpos.ne']
  have hmean_bound : dV.real G * |α - a| ^ p ≤ ∫ x in G, |u x - a| ^ p ∂dV := by
    have hmul : (dV.real G) ^ (p - 1) * (dV.real G * |α - a| ^ p) ≤
        (dV.real G) ^ (p - 1) * ∫ x in G, |u x - a| ^ p ∂dV := by
      have hpow_id : (dV.real G) ^ (p - 1) * (dV.real G * |α - a| ^ p) =
          |∫ x in G, (u x - a) ∂dV| ^ p := by
        calc (dV.real G) ^ (p - 1) * (dV.real G * |α - a| ^ p)
            = ((dV.real G) ^ (p - 1) * (dV.real G) ^ (1 : ℝ)) * |α - a| ^ p := by
              rw [Real.rpow_one, mul_assoc]
          _ = (dV.real G) ^ p * |α - a| ^ p := by
              rw [← Real.rpow_add hG_rpos, sub_add_cancel]
          _ = |dV.real G * (α - a)| ^ p := by
              rw [abs_mul, abs_of_pos hG_rpos, Real.mul_rpow hG_rpos.le (abs_nonneg _)]
          _ = |∫ x in G, (u x - a) ∂dV| ^ p := by rw [hdiff_eq]
      rw [hpow_id]
      exact rpow_abs_setIntegral_le_measureReal_rpow_mul hp hG_fin hua_lp
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hG_rpos (p - 1))
  have hpt (x : M) :
      |u x - α| ^ p ≤ (2 : ℝ) ^ p * (|u x - a| ^ p + |α - a| ^ p) := by
    have hid : u x - α = (u x - a) + -(α - a) := by ring
    have htri : |u x - α| ≤ |u x - a| + |α - a| := by
      rw [hid]
      simpa only [abs_neg] using abs_add_le (u x - a) (-(α - a))
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
      (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le)
  calc ∫ x in G, |u x - α| ^ p ∂dV
      ≤ ∫ x in G, (2 : ℝ) ^ p * (|u x - a| ^ p + |α - a| ^ p) ∂dV :=
        integral_mono huα_int ((hua_int.add (integrableOn_const hG_fin.ne)).const_mul ((2 : ℝ) ^ p))
          hpt
    _ = (2 : ℝ) ^ p * ((∫ x in G, |u x - a| ^ p ∂dV) + dV.real G * |α - a| ^ p) := by
        rw [integral_const_mul, integral_add hua_int (integrableOn_const hG_fin.ne),
          setIntegral_const, smul_eq_mul]
    _ ≤ (2 : ℝ) ^ p * ((∫ x in G, |u x - a| ^ p ∂dV) + ∫ x in G, |u x - a| ^ p ∂dV) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hmean_bound) (by positivity)
    _ = (2 : ℝ) ^ (p + 1) * ∫ x in G, |u x - a| ^ p ∂dV := by
        rw [Real.rpow_add_one two_ne_zero p]
        ring

/-- Abstract derivation of the subset-mean Poincaré inequality from the mean-value Poincaré
inequality on a finite-volume domain `G` and positive-measure subset `S ⊆ G`. -/
theorem exists_poincare_subset_mean_of_mean [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G S : Set M}
    (hG_pos : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M G ≠ 0)
    (hG_fin : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M G < ⊤)
    (hS_sub : S ⊆ G)
    (hS_pos : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M S ≠ 0)
    {C₀ : ℝ}
    (hmean : ∀ (u : M → ℝ) (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G u gu →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G) *
          ∫ x in G, u x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ x in G, |u x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C₀ * ∫ x in G, ‖gu x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∃ C > 0, ∀ (u : M → ℝ) (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G u gu →
        ∫ x in G, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ((∫ x in G, ‖gu x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) +
            |∫ x in S, u x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)| ^ p) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hS_fin : dV S < ⊤ := (measure_mono hS_sub).trans_lt hG_fin
  have hG_rpos : 0 < dV.real G := ENNReal.toReal_pos hG_pos hG_fin.ne
  have hS_rpos : 0 < dV.real S := ENNReal.toReal_pos hS_pos hS_fin.ne
  let A : ℝ := dV.real G / (dV.real S) ^ p
  let B : ℝ := (dV.real S) ^ (p - 1)
  have hA : 0 < A := div_pos hG_rpos (Real.rpow_pos_of_pos hS_rpos p)
  have hB : 0 < B := Real.rpow_pos_of_pos hS_rpos (p - 1)
  let C : ℝ := (2 : ℝ) ^ p * max (C₀ * (1 + A * (2 : ℝ) ^ p * B)) (A * (2 : ℝ) ^ p)
  have hC : 0 < C := by
    refine mul_pos (by positivity) (lt_of_lt_of_le (by positivity : 0 < A * (2 : ℝ) ^ p) ?_)
    exact le_max_right _ _
  refine ⟨C, hC, fun u gu hu ↦ ?_⟩
  have : IsFiniteMeasure (dV.restrict G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hG_fin⟩
  let α : ℝ := (1 / dV.real G) * ∫ x in G, u x ∂dV
  have hpoinc : ∫ x in G, |u x - α| ^ p ∂dV ≤ C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV :=
    hmean u gu hu
  have hu_intG : IntegrableOn u G dV :=
    hu.memLp_u.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hu_intS : IntegrableOn u S dV := hu_intG.mono_set hS_sub
  have huα_lpG : MemLp (fun x ↦ u x - α) (ENNReal.ofReal p) (dV.restrict G) :=
    hu.memLp_u.sub (memLp_const α)
  have huα_lpS : MemLp (fun x ↦ u x - α) (ENNReal.ofReal p) (dV.restrict S) :=
    huα_lpG.mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have huα_intG : IntegrableOn (fun x ↦ |u x - α| ^ p) G dV := by
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      huα_lpG.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have hα_S : dV.real S * α = (∫ x in S, u x ∂dV) - ∫ x in S, (u x - α) ∂dV := by
    rw [integral_sub hu_intS (integrableOn_const hS_fin.ne), setIntegral_const, smul_eq_mul]
    ring
  have hα_pow : (dV.real S) ^ p * |α| ^ p ≤
      (2 : ℝ) ^ p * (|∫ x in S, u x ∂dV| ^ p + B * (C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV)) := by
    have htri : |dV.real S * α| ≤ |∫ x in S, u x ∂dV| + |∫ x in S, (u x - α) ∂dV| := by
      rw [hα_S]
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∫ x in S, u x ∂dV) (-(∫ x in S, (u x - α) ∂dV))
    have h1 : (dV.real S) ^ p * |α| ^ p ≤
        (2 : ℝ) ^ p * (|∫ x in S, u x ∂dV| ^ p + |∫ x in S, (u x - α) ∂dV| ^ p) := by
      have hlhs : (dV.real S) ^ p * |α| ^ p = |dV.real S * α| ^ p := by
        rw [abs_mul (dV.real S) α, abs_of_pos hS_rpos, Real.mul_rpow hS_rpos.le (abs_nonneg α)]
      rw [hlhs]
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
        (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le)
    have h2 : |∫ x in S, (u x - α) ∂dV| ^ p ≤ B * (C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV) := by
      calc |∫ x in S, (u x - α) ∂dV| ^ p
          ≤ B * ∫ x in S, |u x - α| ^ p ∂dV :=
            rpow_abs_setIntegral_le_measureReal_rpow_mul hp hS_fin huα_lpS
        _ ≤ B * ∫ x in G, |u x - α| ^ p ∂dV :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set huα_intG
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
                (Eventually.of_forall hS_sub))
              hB.le
        _ ≤ B * (C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV) :=
            mul_le_mul_of_nonneg_left hpoinc hB.le
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity))
  have hα_G : dV.real G * |α| ^ p ≤
      A * (2 : ℝ) ^ p * (|∫ x in S, u x ∂dV| ^ p + B * (C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV)) := by
    have hpos_Sp : 0 < (dV.real S) ^ p := Real.rpow_pos_of_pos hS_rpos p
    have h1 : dV.real G * ((dV.real S) ^ p * |α| ^ p) ≤
        dV.real G * ((2 : ℝ) ^ p *
          (|∫ x in S, u x ∂dV| ^ p + B * (C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV))) :=
      mul_le_mul_of_nonneg_left hα_pow hG_rpos.le
    have h2 := div_le_div_of_nonneg_right h1 hpos_Sp.le
    have hl : dV.real G * ((dV.real S) ^ p * |α| ^ p) / (dV.real S) ^ p =
        dV.real G * |α| ^ p := by
      rw [mul_left_comm, mul_div_cancel_left₀ _ hpos_Sp.ne']
    have hr : dV.real G * ((2 : ℝ) ^ p *
          (|∫ x in S, u x ∂dV| ^ p + B * (C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV))) / (dV.real S) ^ p =
        A * (2 : ℝ) ^ p *
          (|∫ x in S, u x ∂dV| ^ p + B * (C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV)) := by
      dsimp only [A]; ring
    rwa [hl, hr] at h2
  have hpt (x : M) : |u x| ^ p ≤ (2 : ℝ) ^ p * (|u x - α| ^ p + |α| ^ p) := by
    have hid : u x = (u x - α) + α := by ring
    have htri : |u x| ≤ |u x - α| + |α| := by
      nth_rw 1 [hid]; exact abs_add_le (u x - α) α
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
      (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le)
  have hint_u : IntegrableOn (fun x ↦ |u x| ^ p) G dV := hu.integrableOn_rpow hp0
  have hG_norm_nn : 0 ≤ ∫ x in G, ‖gu x‖ ^ p ∂dV :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hS_abs_nn : 0 ≤ |∫ x in S, u x ∂dV| ^ p := Real.rpow_nonneg (abs_nonneg _) p
  calc ∫ x in G, |u x| ^ p ∂dV
      ≤ ∫ x in G, (2 : ℝ) ^ p * (|u x - α| ^ p + |α| ^ p) ∂dV :=
        integral_mono hint_u
          ((huα_intG.add (integrableOn_const hG_fin.ne)).const_mul ((2 : ℝ) ^ p)) hpt
    _ = (2 : ℝ) ^ p * ((∫ x in G, |u x - α| ^ p ∂dV) + dV.real G * |α| ^ p) := by
        rw [integral_const_mul, integral_add huα_intG (integrableOn_const hG_fin.ne),
          setIntegral_const, smul_eq_mul]
    _ ≤ (2 : ℝ) ^ p * ((C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV) +
          A * (2 : ℝ) ^ p * (|∫ x in S, u x ∂dV| ^ p + B * (C₀ * ∫ x in G, ‖gu x‖ ^ p ∂dV))) :=
        mul_le_mul_of_nonneg_left (add_le_add hpoinc hα_G) (by positivity)
    _ = (2 : ℝ) ^ p * ((C₀ * (1 + A * (2 : ℝ) ^ p * B)) * (∫ x in G, ‖gu x‖ ^ p ∂dV) +
          (A * (2 : ℝ) ^ p) * |∫ x in S, u x ∂dV| ^ p) := by ring
    _ ≤ C * ((∫ x in G, ‖gu x‖ ^ p ∂dV) + |∫ x in S, u x ∂dV| ^ p) := by
        dsimp only [C]
        rw [mul_assoc ((2 : ℝ) ^ p), mul_add (max _ _)]
        exact mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hG_norm_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_abs_nn))
          (Real.rpow_nonneg zero_le_two p)

/-- Two-set overlap gluing for the mean-value Poincaré inequality: if `G₁` and `G₂` are open,
pre-compact subsets of `M` with nonempty intersection that each satisfy a mean-value Poincaré
inequality, then `G₁ ∪ G₂` also satisfies a mean-value Poincaré inequality. -/
theorem exists_poincare_mean_le_union_of_nonempty_inter [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G₁ G₂ : Set M}
    (hG₁_open : IsOpen G₁) (hG₂_open : IsOpen G₂)
    (hG₁_comp : IsCompact (closure G₁)) (hG₂_comp : IsCompact (closure G₂))
    (hinter : (G₁ ∩ G₂).Nonempty)
    (hpoinc₁ : ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G₁ φ gφ →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G₁) *
          ∫ x in G₁, φ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ x in G₁, |φ x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G₁, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hpoinc₂ : ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G₂ φ gφ →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G₂) *
          ∫ x in G₂, φ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ x in G₂, |φ x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G₂, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p (G₁ ∪ G₂) φ gφ →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real (G₁ ∪ G₂)) *
          ∫ x in G₁ ∪ G₂, φ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ x in G₁ ∪ G₂, |φ x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G₁ ∪ G₂, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hpoinc₁ with ⟨C₁, _, hmean₁⟩
  rcases hpoinc₂ with ⟨C₂, _, hmean₂⟩
  let S₁₂ : Set M := G₁ ∩ G₂
  have hS₁₂_open : IsOpen S₁₂ := hG₁_open.inter hG₂_open
  have hG₁_ne : G₁.Nonempty := hinter.mono inter_subset_left
  have hG₂_ne : G₂.Nonempty := hinter.mono inter_subset_right
  have hG₁_pos : dV G₁ ≠ 0 := Measure.IsOpenPosMeasure.open_pos G₁ hG₁_open hG₁_ne
  have hG₂_pos : dV G₂ ≠ 0 := Measure.IsOpenPosMeasure.open_pos G₂ hG₂_open hG₂_ne
  have hG₁_fin : dV G₁ < ⊤ := (measure_mono subset_closure).trans_lt hG₁_comp.measure_lt_top
  have hG₂_fin : dV G₂ < ⊤ := (measure_mono subset_closure).trans_lt hG₂_comp.measure_lt_top
  have hS₁₂_pos : dV S₁₂ ≠ 0 := Measure.IsOpenPosMeasure.open_pos S₁₂ hS₁₂_open hinter
  have hS₁₂_fin : dV S₁₂ < ⊤ := (measure_mono inter_subset_left).trans_lt hG₁_fin
  have hS₁₂_rpos : 0 < dV.real S₁₂ := ENNReal.toReal_pos hS₁₂_pos hS₁₂_fin.ne
  have hG₁₂_comp : IsCompact (closure (G₁ ∪ G₂)) := by
    rw [closure_union]; exact hG₁_comp.union hG₂_comp
  have hG₁₂_pos : dV (G₁ ∪ G₂) ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos (G₁ ∪ G₂) (hG₁_open.union hG₂_open)
      (hG₁_ne.mono subset_union_left)
  have hG₁₂_fin : dV (G₁ ∪ G₂) < ⊤ :=
    (measure_mono subset_closure).trans_lt hG₁₂_comp.measure_lt_top
  obtain ⟨K₁, hK₁, hsub₁⟩ := exists_poincare_subset_mean_of_mean hp
    hG₁_pos hG₁_fin inter_subset_left hS₁₂_pos hmean₁
  obtain ⟨K₂, hK₂, hsub₂⟩ := exists_poincare_subset_mean_of_mean hp
    hG₂_pos hG₂_fin inter_subset_right hS₁₂_pos hmean₂
  let C : ℝ := (2 : ℝ) ^ (p + 1) * (K₁ + K₂)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun u gu hu ↦ ?_⟩
  intro α
  let β : ℝ := (1 / dV.real S₁₂) * ∫ x in S₁₂, u x ∂dV
  have hβ_w1p : HasWeakMGradientOn (n := n) p (G₁ ∪ G₂) (fun _ ↦ β) 0 := by
    simpa [mgradient_const] using
      HasWeakMGradientOn.of_contMDiff_of_isCompact_closure (n := n) (M := M) hp0
        hG₁₂_comp (contMDiff_const (c := β))
  have huβ_w1p : HasWeakMGradientOn p (G₁ ∪ G₂) (fun x ↦ u x - β) gu := by
    have hsub : HasWeakMGradientOn p (G₁ ∪ G₂) (fun x ↦ u x - β) (gu - 0) :=
      hu.sub hp0 hβ_w1p
    rwa [sub_zero] at hsub
  have hu_int_S₁₂ : IntegrableOn u S₁₂ dV := by
    have : IsFiniteMeasure (dV.restrict (G₁ ∪ G₂)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hG₁₂_fin⟩
    have hu_int : IntegrableOn u (G₁ ∪ G₂) dV :=
      hu.memLp_u.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
    exact hu_int.mono_set (inter_subset_left.trans subset_union_left)
  have hint_zero : ∫ x in S₁₂, (u x - β) ∂dV = 0 := by
    rw [integral_sub hu_int_S₁₂ (integrableOn_const hS₁₂_fin.ne), setIntegral_const, smul_eq_mul]
    dsimp only [β]; field_simp [hS₁₂_rpos.ne']; ring
  have hb₁ : ∫ x in G₁, |u x - β| ^ p ∂dV ≤ K₁ * ∫ x in G₁ ∪ G₂, ‖gu x‖ ^ p ∂dV := by
    have h1 := hsub₁ (fun x ↦ u x - β) gu (huβ_w1p.mono subset_union_left)
    rw [hint_zero, abs_zero, Real.zero_rpow hp0.ne', add_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hu.integrableOn_norm_rpow hp0)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Eventually.of_forall subset_union_left)) hK₁.le)
  have hb₂ : ∫ x in G₂, |u x - β| ^ p ∂dV ≤ K₂ * ∫ x in G₁ ∪ G₂, ‖gu x‖ ^ p ∂dV := by
    have h2 := hsub₂ (fun x ↦ u x - β) gu (huβ_w1p.mono subset_union_right)
    rw [hint_zero, abs_zero, Real.zero_rpow hp0.ne', add_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hu.integrableOn_norm_rpow hp0)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Eventually.of_forall subset_union_right)) hK₂.le)
  have hint_uβ : IntegrableOn (fun x ↦ |u x - β| ^ p) (G₁ ∪ G₂) dV :=
    huβ_w1p.integrableOn_rpow hp0
  have hunion_le : ∫ x in G₁ ∪ G₂, |u x - β| ^ p ∂dV ≤
      (∫ x in G₁, |u x - β| ^ p ∂dV) + ∫ x in G₂, |u x - β| ^ p ∂dV := by
    have hnn : ∀ x, 0 ≤ |u x - β| ^ p := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have h1 : ENNReal.ofReal (∫ x in G₁ ∪ G₂, |u x - β| ^ p ∂dV) ≤
        ENNReal.ofReal ((∫ x in G₁, |u x - β| ^ p ∂dV) + ∫ x in G₂, |u x - β| ^ p ∂dV) := by
      rw [ENNReal.ofReal_add (integral_nonneg hnn) (integral_nonneg hnn),
        ofReal_integral_eq_lintegral_ofReal hint_uβ (Eventually.of_forall hnn),
        ofReal_integral_eq_lintegral_ofReal (hint_uβ.mono_set subset_union_left)
          (Eventually.of_forall hnn),
        ofReal_integral_eq_lintegral_ofReal (hint_uβ.mono_set subset_union_right)
          (Eventually.of_forall hnn)]
      exact lintegral_union_le _ G₁ G₂
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (integral_nonneg hnn) (integral_nonneg hnn))).mp h1
  calc ∫ x in G₁ ∪ G₂, |u x - α| ^ p ∂dV
      ≤ (2 : ℝ) ^ (p + 1) * ∫ x in G₁ ∪ G₂, |u x - β| ^ p ∂dV :=
        setIntegral_abs_sub_mean_rpow_le_mul_sub_const hp
          hG₁₂_pos hG₁₂_fin hu.memLp_u β
    _ ≤ (2 : ℝ) ^ (p + 1) *
          ((∫ x in G₁, |u x - β| ^ p ∂dV) + ∫ x in G₂, |u x - β| ^ p ∂dV) :=
        mul_le_mul_of_nonneg_left hunion_le (by positivity)
    _ ≤ (2 : ℝ) ^ (p + 1) *
          (K₁ * (∫ x in G₁ ∪ G₂, ‖gu x‖ ^ p ∂dV) + K₂ * ∫ x in G₁ ∪ G₂, ‖gu x‖ ^ p ∂dV) :=
        mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) (by positivity)
    _ = C * ∫ x in G₁ ∪ G₂, ‖gu x‖ ^ p ∂dV := by dsimp only [C]; ring

/-! ### 3. Coordinate Pullback for Affine Isometries and Smooth Approximations -/

/-- Coordinate pullback of a lower integral inequality from an open subset `Ω ⊆ SplitF n` under an
arbitrary affine isometry `e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` inside a
chart half-ball `IsChartHalfBall c r V` to its Riemannian preimage
`W = (extChartAt c).source ∩ (e ∘ extChartAt c) ⁻¹' Ω`. -/
theorem exists_chartHalfBall_pullback_factor_affine [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {c : M} {r : ℝ} {V : Set M}
    (hV : IsChartHalfBall (n := n) c r V)
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
    {Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))} (hΩ_open : IsOpen Ω)
    (hΩ_sub : e.symm '' Ω ⊆
      ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1))) :
    ∃ K > 0, ∀ (C_dom : ℝ) (_ : 0 < C_dom) (f : M → ℝ) (a : ℝ),
      (∫⁻ z in Ω, ‖f ((extChartAt (𝓡∂ (n + 1)) c).symm (e.symm z)) - a‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal C_dom *
          ∫⁻ z in Ω,
            ‖fderiv ℝ (fun z ↦ f ((extChartAt (𝓡∂ (n + 1)) c).symm (e.symm z))) z‖ₑ ^ p
              ∂volume) →
      ∫⁻ x in (extChartAt (𝓡∂ (n + 1)) c).source ∩
          (e ∘ extChartAt (𝓡∂ (n + 1)) c) ⁻¹' Ω,
        ‖f x - a‖ₑ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
      ENNReal.ofReal (K * C_dom) *
        ∫⁻ x in (extChartAt (𝓡∂ (n + 1)) c).source ∩
            (e ∘ extChartAt (𝓡∂ (n + 1)) c) ⁻¹' Ω,
          ‖mgradient (𝓡∂ (n + 1)) f x‖ₑ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases isChartHalfBall_iff.mp hV with ⟨_, _, _, hball_sub, C₁, hC₁, hbounds⟩
  set Φ := extChartAt (𝓡∂ (n + 1)) c
  set L : ModelE n ≃ₗᵢ[ℝ] SplitF n := e.linearIsometryEquiv
  set b₀ : SplitF n := e 0
  have hLsymm (w : SplitF n) : L.toContinuousLinearEquiv.symm w = L.symm w := rfl
  have he_eq (y : ModelE n) : e y = L y + b₀ := by
    have h1 := e.map_vadd (0 : ModelE n) y
    simpa [L, b₀, vadd_eq_add] using h1
  have he_symm_eq (z : SplitF n) : e.symm z = L.symm (z - b₀) := by
    apply e.injective
    rw [e.apply_symm_apply, he_eq, L.apply_symm_apply, sub_add_cancel]
  let Ω_lin : Set (SplitF n) := (fun w ↦ w + b₀) ⁻¹' Ω
  have hΩ_lin_open : IsOpen Ω_lin := hΩ_open.preimage (continuous_id.add continuous_const)
  have hΩ_lin_img : L.toContinuousLinearEquiv.symm '' Ω_lin = e.symm '' Ω := by
    ext y
    simp only [mem_image, Ω_lin, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w + b₀, hw, by rw [he_symm_eq, add_sub_cancel_right, hLsymm]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z - b₀, by simpa only [sub_add_cancel] using hz, by rw [hLsymm, ← he_symm_eq]⟩
  have hΩ_lin_target : L.toContinuousLinearEquiv.symm '' Ω_lin ⊆ Φ.target :=
    hΩ_lin_img.symm ▸ hΩ_sub.trans hball_sub
  let W : Set M := Φ.source ∩ (e ∘ Φ) ⁻¹' Ω
  have hW_eq : W = Φ.source ∩ (L.toContinuousLinearEquiv ∘ Φ) ⁻¹' Ω_lin := by
    ext x
    simp only [W, Ω_lin, mem_inter_iff, mem_preimage, Function.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, he_eq]
  have hshift (F : SplitF n → ℝ≥0∞) :
      ∫⁻ z in Ω, F (z - b₀) ∂volume = ∫⁻ w in Ω_lin, F w ∂volume := by
    have hmp : MeasurePreserving (fun w : SplitF n ↦ w + b₀) volume volume :=
      measurePreserving_add_right volume b₀
    have hemb : MeasurableEmbedding (fun w : SplitF n ↦ w + b₀) :=
      measurableEmbedding_addRight b₀
    have h1 := hmp.setLIntegral_comp_preimage_emb hemb (fun z ↦ F (z - b₀)) Ω
    simpa only [Ω_lin, add_sub_cancel_right] using h1.symm
  obtain ⟨κ, hκpos, hhaar⟩ :=
    exists_haar_factor_setLIntegral_riemannianVolume (I := 𝓡∂ (n + 1)) (M := M)
      L.toContinuousLinearEquiv
  have hhaar_aff (ψ : M → ℝ≥0∞) :
      ∫⁻ x in W, ψ x ∂dV =
        (κ : ℝ≥0∞)⁻¹ * ∫⁻ z in Ω,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (Φ.symm (e.symm z))) *
            ψ (Φ.symm (e.symm z)) ∂volume := by
    rw [hW_eq, hhaar c hΩ_lin_open hΩ_lin_target ψ]
    congr 1
    have hEq := hshift (fun w ↦
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (Φ.symm (L.symm w))) *
        ψ (Φ.symm (L.symm w)))
    have hlhs : ∫⁻ z in Ω_lin,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
          (Φ.symm (L.toContinuousLinearEquiv.symm z))) *
          ψ (Φ.symm (L.toContinuousLinearEquiv.symm z)) ∂volume =
        ∫⁻ w in Ω_lin,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (Φ.symm (L.symm w))) *
            ψ (Φ.symm (L.symm w)) ∂volume := by
      simp_rw [hLsymm]
    rw [hlhs, ← hEq]
    simp_rw [he_symm_eq]
  set ρc := TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c
  have hρc : 0 < ρc :=
    TauCeti.chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  let K₁ : ℝ := (κ : ℝ) * (ρc / 2)⁻¹
  let K₂ : ℝ := (κ : ℝ)⁻¹ * (2 * ρc)
  have hK₁_pos : 0 < K₁ := mul_pos hκpos (inv_pos.mpr (half_pos hρc))
  have hK₂_pos : 0 < K₂ := mul_pos (inv_pos.mpr hκpos) (by linarith)
  have hdom_le (ψ : M → ℝ≥0∞) :
      ∫⁻ z in Ω, ψ (Φ.symm (e.symm z)) ∂volume ≤
        ENNReal.ofReal K₁ * ∫⁻ x in W, ψ x ∂dV := by
    have h1 : ∫⁻ z in Ω, ψ (Φ.symm (e.symm z)) ∂volume ≤
        ENNReal.ofReal (ρc / 2)⁻¹ * ∫⁻ z in Ω,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (Φ.symm (e.symm z))) *
            ψ (Φ.symm (e.symm z)) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hΩ_open.measurableSet fun z hz ↦ ?_
      rw [← mul_assoc]
      refine le_mul_of_one_le_left bot_le ?_
      have hy2r := hΩ_sub ⟨z, hz, rfl⟩
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((ρc / 2)⁻¹ * (ρc / 2)) := by
              rw [inv_mul_cancel₀ (half_pos hρc).ne', ENNReal.ofReal_one]
        _ = ENNReal.ofReal (ρc / 2)⁻¹ * ENNReal.ofReal (ρc / 2) :=
              ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (ρc / 2)⁻¹ *
              ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
                (Φ.symm (e.symm z))) :=
              mul_le_mul_of_nonneg_left
                (ENNReal.ofReal_le_ofReal (hbounds _ hy2r).2.1.le) bot_le
    have h3 : ∫⁻ z in Ω,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (Φ.symm (e.symm z))) *
          ψ (Φ.symm (e.symm z)) ∂volume =
        (κ : ℝ≥0∞) * ∫⁻ x in W, ψ x ∂dV := by
      rw [hhaar_aff ψ, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hκpos.ne')
        ENNReal.coe_ne_top, one_mul]
    have hK₁_eq : ENNReal.ofReal (ρc / 2)⁻¹ * (κ : ℝ≥0∞) = ENNReal.ofReal K₁ := by
      dsimp only [K₁]
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg κ), ENNReal.ofReal_coe_nnreal, mul_comm]
    calc ∫⁻ z in Ω, ψ (Φ.symm (e.symm z)) ∂volume
        ≤ ENNReal.ofReal (ρc / 2)⁻¹ * ((κ : ℝ≥0∞) * ∫⁻ x in W, ψ x ∂dV) := h3 ▸ h1
      _ = ENNReal.ofReal K₁ * ∫⁻ x in W, ψ x ∂dV := by rw [← mul_assoc, hK₁_eq]
  have hle_dom (ψ : M → ℝ≥0∞) :
      ∫⁻ x in W, ψ x ∂dV ≤
        ENNReal.ofReal K₂ * ∫⁻ z in Ω, ψ (Φ.symm (e.symm z)) ∂volume := by
    rw [hhaar_aff ψ]
    have h1 : ∫⁻ z in Ω,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (Φ.symm (e.symm z))) *
          ψ (Φ.symm (e.symm z)) ∂volume ≤
        ENNReal.ofReal (2 * ρc) * ∫⁻ z in Ω, ψ (Φ.symm (e.symm z)) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hΩ_open.measurableSet fun z hz ↦ ?_
      have hy2r := hΩ_sub ⟨z, hz, rfl⟩
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hbounds _ hy2r).2.2.le) bot_le
    have hK₂_eq : (κ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * ρc) = ENNReal.ofReal K₂ := by
      dsimp only [K₂]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (NNReal.coe_nonneg κ)),
        ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr hκpos), ENNReal.ofReal_coe_nnreal]
    calc (κ : ℝ≥0∞)⁻¹ * ∫⁻ z in Ω,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (Φ.symm (e.symm z))) *
            ψ (Φ.symm (e.symm z)) ∂volume
        ≤ (κ : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * ρc) *
            ∫⁻ z in Ω, ψ (Φ.symm (e.symm z)) ∂volume) :=
          mul_le_mul_of_nonneg_left h1 bot_le
      _ = ENNReal.ofReal K₂ * ∫⁻ z in Ω, ψ (Φ.symm (e.symm z)) ∂volume := by
          rw [← mul_assoc, hK₂_eq]
  refine ⟨K₂ * (C₁ ^ p * K₁), by positivity, fun C_dom hC_dom f a hdom_est ↦ ?_⟩
  let v : SplitF n → ℝ := fun z ↦ f (Φ.symm (e.symm z))
  have hfd : ∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (C₁ ^ p * K₁) * ∫⁻ x in W, ‖mgradient (𝓡∂ (n + 1)) f x‖ₑ ^ p ∂dV := by
    calc ∫⁻ z in Ω, ‖fderiv ℝ v z‖ₑ ^ p ∂volume
        ≤ ∫⁻ z in Ω, ENNReal.ofReal (C₁ ^ p) *
            ‖mgradient (𝓡∂ (n + 1)) f (Φ.symm (e.symm z))‖ₑ ^ p ∂volume := by
          refine setLIntegral_mono' hΩ_open.measurableSet fun z hz ↦ ?_
          have hy2r := hΩ_sub ⟨z, hz, rfl⟩
          have hv_eq : v = fun z ↦ ((f ∘ Φ.symm) ∘ L.symm.toContinuousLinearEquiv) (z - b₀) := by
            ext z'; simp only [v, Function.comp_apply, he_symm_eq]; rfl
          have hcomp_fd : fderiv ℝ v z =
              (fderiv ℝ (f ∘ Φ.symm) (e.symm z)).comp L.symm.toContinuousLinearMap := by
            rw [hv_eq]
            have h1 := fderiv_comp_sub (𝕜 := ℝ)
              (f := (f ∘ Φ.symm) ∘ L.symm.toContinuousLinearEquiv) (x := z) b₀
            have h2 := L.symm.toContinuousLinearEquiv.comp_right_fderiv
              (f := f ∘ Φ.symm) (x := z - b₀)
            rw [h1, h2, he_symm_eq]
            rfl
          have hle : ‖fderiv ℝ v z‖ ≤
              C₁ * ‖mgradient (𝓡∂ (n + 1)) f (Φ.symm (e.symm z))‖ := by
            rw [hcomp_fd]
            calc ‖(fderiv ℝ (f ∘ Φ.symm) (e.symm z)).comp L.symm.toContinuousLinearMap‖
                ≤ ‖fderiv ℝ (f ∘ Φ.symm) (e.symm z)‖ *
                    ‖(L.symm.toContinuousLinearMap : SplitF n →L[ℝ] ModelE n)‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖fderiv ℝ (f ∘ Φ.symm) (e.symm z)‖ * 1 :=
                  mul_le_mul_of_nonneg_left
                    L.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
              _ = ‖fderiv ℝ (f ∘ Φ.symm) (e.symm z)‖ := mul_one _
              _ ≤ C₁ * ‖mgradient (𝓡∂ (n + 1)) f (Φ.symm (e.symm z))‖ :=
                  (hbounds _ hy2r).1 f
          rw [← ENNReal.ofReal_rpow_of_pos hC₁, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          refine ENNReal.rpow_le_rpow ?_ hp0.le
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC₁.le]
          exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (C₁ ^ p) *
            ∫⁻ z in Ω, ‖mgradient (𝓡∂ (n + 1)) f (Φ.symm (e.symm z))‖ₑ ^ p ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C₁ ^ p) *
            (ENNReal.ofReal K₁ * ∫⁻ x in W, ‖mgradient (𝓡∂ (n + 1)) f x‖ₑ ^ p ∂dV) :=
          mul_le_mul_of_nonneg_left
            (hdom_le (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) f x‖ₑ ^ p)) bot_le
      _ = ENNReal.ofReal (C₁ ^ p * K₁) *
            ∫⁻ x in W, ‖mgradient (𝓡∂ (n + 1)) f x‖ₑ ^ p ∂dV := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hconst_eq :
      ENNReal.ofReal K₂ * ENNReal.ofReal C_dom * ENNReal.ofReal (C₁ ^ p * K₁) =
        ENNReal.ofReal (K₂ * (C₁ ^ p * K₁) * C_dom) := by
    rw [← ENNReal.ofReal_mul hK₂_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hK₂_pos.le hC_dom.le)]
    congr 1; ring
  calc ∫⁻ x in W, ‖f x - a‖ₑ ^ p ∂dV
      ≤ ENNReal.ofReal K₂ * ∫⁻ z in Ω, ‖v z - a‖ₑ ^ p ∂volume :=
        hle_dom (fun x ↦ ‖f x - a‖ₑ ^ p)
    _ ≤ ENNReal.ofReal K₂ *
          (ENNReal.ofReal C_dom *
            (ENNReal.ofReal (C₁ ^ p * K₁) *
              ∫⁻ x in W, ‖mgradient (𝓡∂ (n + 1)) f x‖ₑ ^ p ∂dV)) :=
        mul_le_mul_of_nonneg_left
          (hdom_est.trans (mul_le_mul_of_nonneg_left hfd bot_le)) bot_le
    _ = ENNReal.ofReal (K₂ * (C₁ ^ p * K₁) * C_dom) *
          ∫⁻ x in W, ‖mgradient (𝓡∂ (n + 1)) f x‖ₑ ^ p ∂dV := by
        rw [← mul_assoc, ← mul_assoc, hconst_eq]

/-- Bound on `∫_S |u - a|^p dV` from a smooth approximating pair `(φ, ∇φ)` satisfying a lower
integral Poincaré bound `∫⁻_S ‖φ - a‖ₑ^p dV ≤ ENNReal.ofReal C₀ * ∫⁻_G ‖∇φ‖ₑ^p dV` on `S ⊆ G`. -/
theorem setIntegral_abs_sub_rpow_le_of_smooth_approx [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G S : Set M} (hG_comp : IsCompact (closure G)) (hS_sub : S ⊆ G)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {u : M → ℝ} {gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : HasWeakMGradientOn p G u gu)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ) (a : ℝ)
    (hint_u : IntegrableOn (fun x ↦ |φ x - u x| ^ p) G
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hint_g : IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x - gu x‖ ^ p) G
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hpoinc_lint : ∫⁻ x in S, ‖φ x - a‖ₑ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
      ENNReal.ofReal C₀ * ∫⁻ x in G, ‖mgradient (𝓡∂ (n + 1)) φ x‖ₑ ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∫ x in S, |u x - a| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
      (2 : ℝ) ^ p * ((∫ x in G, |φ x - u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) +
        C₀ * ((2 : ℝ) ^ p *
          ((∫ x in G, ‖mgradient (𝓡∂ (n + 1)) φ x - gu x‖ ^ p
              ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) +
            ∫ x in G, ‖gu x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)))) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hφ_w1p : HasWeakMGradientOn p G φ (mgradient (𝓡∂ (n + 1)) φ) :=
    HasWeakMGradientOn.of_contMDiff_of_isCompact_closure hp0 hG_comp hφ
  have ha_w1p : HasWeakMGradientOn (n := n) p G (fun _ ↦ a) 0 := by
    simpa [mgradient_const] using
      HasWeakMGradientOn.of_contMDiff_of_isCompact_closure (n := n) (M := M) hp0
        hG_comp (contMDiff_const (c := a))
  have hint_φa : IntegrableOn (fun x ↦ |φ x - a| ^ p) S dV :=
    ((hφ_w1p.sub hp0 ha_w1p).integrableOn_rpow hp0).mono_set hS_sub
  have hint_ua : IntegrableOn (fun x ↦ |u x - a| ^ p) S dV :=
    ((hu.sub hp0 ha_w1p).integrableOn_rpow hp0).mono_set hS_sub
  have hint_errS : IntegrableOn (fun x ↦ |φ x - u x| ^ p) S dV := hint_u.mono_set hS_sub
  have hint_grad : IntegrableOn (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p) G dV :=
    hφ_w1p.integrableOn_norm_rpow hp0
  have hint_gu : IntegrableOn (fun x ↦ ‖gu x‖ ^ p) G dV := hu.integrableOn_norm_rpow hp0
  have hpoinc : ∫ x in S, |φ x - a| ^ p ∂dV ≤
      C₀ * ∫ x in G, ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ∂dV := by
    have hof : ENNReal.ofReal (∫ x in S, |φ x - a| ^ p ∂dV) ≤
        ENNReal.ofReal (C₀ * ∫ x in G, ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ∂dV) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_φa
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p), ENNReal.ofReal_mul hC₀,
        ofReal_integral_eq_lintegral_ofReal hint_grad
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      have heq_l : (fun x ↦ ENNReal.ofReal (|φ x - a| ^ p)) = fun x ↦ ‖φ x - a‖ₑ ^ p := by
        ext x; rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.eNorm_eq_ofReal_abs]
      have heq_r : (fun x ↦ ENNReal.ofReal (‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p)) =
          fun x ↦ ‖mgradient (𝓡∂ (n + 1)) φ x‖ₑ ^ p := by
        ext x; rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
      rw [heq_l, heq_r]; exact hpoinc_lint
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC₀ (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))).mp hof
  have hsplit_u : ∫ x in S, |u x - a| ^ p ∂dV ≤
      (2 : ℝ) ^ p * ((∫ x in G, |φ x - u x| ^ p ∂dV) + ∫ x in S, |φ x - a| ^ p ∂dV) := by
    have hpt (x : M) : |u x - a| ^ p ≤ (2 : ℝ) ^ p * (|φ x - u x| ^ p + |φ x - a| ^ p) := by
      have hid : u x - a = -(φ x - u x) + (φ x - a) := by ring
      have htri : |u x - a| ≤ |φ x - u x| + |φ x - a| := by
        rw [hid]; simpa only [abs_neg] using abs_add_le (-(φ x - u x)) (φ x - a)
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
        (add_rpow_le_two_rpow_mul_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le)
    calc ∫ x in S, |u x - a| ^ p ∂dV
        ≤ ∫ x in S, (2 : ℝ) ^ p * (|φ x - u x| ^ p + |φ x - a| ^ p) ∂dV :=
          integral_mono hint_ua ((hint_errS.add hint_φa).const_mul ((2 : ℝ) ^ p)) hpt
      _ = (2 : ℝ) ^ p * ((∫ x in S, |φ x - u x| ^ p ∂dV) + ∫ x in S, |φ x - a| ^ p ∂dV) := by
          rw [integral_const_mul, integral_add hint_errS hint_φa]
      _ ≤ (2 : ℝ) ^ p * ((∫ x in G, |φ x - u x| ^ p ∂dV) + ∫ x in S, |φ x - a| ^ p ∂dV) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (setIntegral_mono_set hint_u
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
              (Eventually.of_forall hS_sub)) le_rfl) (by positivity)
  have hsplit_g : ∫ x in G, ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ∂dV ≤
      (2 : ℝ) ^ p * ((∫ x in G, ‖mgradient (𝓡∂ (n + 1)) φ x - gu x‖ ^ p ∂dV) +
        ∫ x in G, ‖gu x‖ ^ p ∂dV) := by
    have hpt (x : M) : ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ≤
        (2 : ℝ) ^ p * (‖mgradient (𝓡∂ (n + 1)) φ x - gu x‖ ^ p + ‖gu x‖ ^ p) := by
      have hid : mgradient (𝓡∂ (n + 1)) φ x =
          (mgradient (𝓡∂ (n + 1)) φ x - gu x) + gu x := by abel
      have htri : ‖mgradient (𝓡∂ (n + 1)) φ x‖ ≤
          ‖mgradient (𝓡∂ (n + 1)) φ x - gu x‖ + ‖gu x‖ := by
        nth_rw 1 [hid]; exact norm_add_le _ _
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
        (add_rpow_le_two_rpow_mul_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le)
    calc ∫ x in G, ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ p ∂dV
        ≤ ∫ x in G, (2 : ℝ) ^ p *
            (‖mgradient (𝓡∂ (n + 1)) φ x - gu x‖ ^ p + ‖gu x‖ ^ p) ∂dV :=
          integral_mono hint_grad ((hint_g.add hint_gu).const_mul ((2 : ℝ) ^ p)) hpt
      _ = (2 : ℝ) ^ p * ((∫ x in G, ‖mgradient (𝓡∂ (n + 1)) φ x - gu x‖ ^ p ∂dV) +
            ∫ x in G, ‖gu x‖ ^ p ∂dV) := by
          rw [integral_const_mul, integral_add hint_g hint_gu]
  exact hsplit_u.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hpoinc.trans (mul_le_mul_of_nonneg_left hsplit_g hC₀))) (by positivity))

/-- Mean-value Poincaré inequality on a single coordinate chart half-ball `V`. -/
theorem exists_poincare_mean_le_of_isChartHalfBall [T2Space M] [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {c : M} {r : ℝ} {V : Set M}
    (hV : IsChartHalfBall (n := n) c r V) :
    ∃ C > 0, ∀ (u : M → ℝ) (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p V u gu →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real V) *
          ∫ x in V, u x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ x in V, |u x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in V, ‖gu x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  rcases isChartHalfBall_iff.mp hV with ⟨hr, hV_eq, _, hball_sub, _⟩
  set φ := extChartAt (𝓡∂ (n + 1)) c
  set L := halfSpaceSplitEquiv n
  set e : ModelE n ≃ᵃⁱ[ℝ] SplitF n := L.toAffineIsometryEquiv
  set y₀ := φ c
  let H_open : Set (ModelE n) := {y | 0 < y 0}
  have hH_open : IsOpen H_open :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hH_conv : Convex ℝ H_open := fun x hx y hy a b ha hb hab ↦ by
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simpa [H_open, show b = 1 by linarith] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos hx) (mul_nonneg hb (le_of_lt hy))
  let U_c : Set (ModelE n) := ball y₀ r ∩ H_open
  have hU_open : IsOpen U_c := isOpen_ball.inter hH_open
  have hU_conv : Convex ℝ U_c := (convex_ball y₀ r).inter hH_conv
  have hU_sub_range : U_c ⊆ ball y₀ (2 * r) ∩ range (𝓡∂ (n + 1)) := fun y ⟨hyb, hy0⟩ ↦
    ⟨ball_subset_ball (by linarith) hyb,
      by rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show 0 < y 0 from hy0)⟩
  have hU_sub_target : U_c ⊆ φ.target := hU_sub_range.trans hball_sub
  have hU_ne : U_c.Nonempty := by
    let y₁ : ModelE n := y₀ + (r / 2) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    refine ⟨y₁, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have hsingle : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      rw [show y₁ - y₀ = (r / 2) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) by simp [y₁],
        norm_smul, Real.norm_of_nonneg (by positivity), hsingle, mul_one]; linarith
    · change 0 < y₁ 0
      have hy0_nn : 0 ≤ y₀ 0 := by
        have hm : y₀ ∈ range (𝓡∂ (n + 1)) :=
          extChartAt_target_subset_range c (mem_extChartAt_target c)
        rwa [range_modelWithCornersEuclideanHalfSpace] at hm
      have hy10 : y₁ 0 = y₀ 0 + r / 2 := by simp [y₁]
      linarith
  let Ω_c : Set (SplitF n) := e '' U_c
  have hΩ_open : IsOpen Ω_c := e.toHomeomorph.isOpenMap U_c hU_open
  have hΩ_conv : Convex ℝ Ω_c := hU_conv.linear_image L.toLinearMap
  have hΩ_bdd : IsBounded Ω_c := (isBounded_ball (x := L y₀) (r := r)).subset <| by
    rintro _ ⟨y, ⟨hyb, _⟩, rfl⟩; simpa [e, L.dist_map] using hyb
  have hΩ_pos : (volume : Measure (SplitF n)) Ω_c ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos Ω_c hΩ_open (hU_ne.image e)
  have hΩ_symm : e.symm '' Ω_c = U_c := by
    ext y; simp only [Ω_c, mem_image]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun hy ↦ ⟨e y, ⟨y, hy, rfl⟩, e.symm_apply_apply y⟩⟩
  let V_c0 : Set M := φ.source ∩ (e ∘ φ) ⁻¹' Ω_c
  have hV_open : IsOpen V := hV.isOpen
  have hV0_eq : V_c0 = φ.source ∩ φ ⁻¹' U_c := by
    ext x; simp only [V_c0, mem_inter_iff, mem_preimage, Function.comp_apply, Ω_c, mem_image]
    exact ⟨fun ⟨hx, y, hy, hLy⟩ ↦ ⟨hx, (e.injective hLy) ▸ hy⟩,
      fun ⟨hx, hxU⟩ ↦ ⟨hx, φ x, hxU, rfl⟩⟩
  have hV0_open : IsOpen V_c0 := hV0_eq ▸ isOpen_extChartAt_preimage' c hU_open
  have hV0_sub_V : V_c0 ⊆ V :=
    hV_eq ▸ hV0_eq ▸ inter_subset_inter_right _ (preimage_mono inter_subset_left)
  have hdiff_null : dV (V \ V_c0) = 0 := by
    have hS_ne : TauCeti.euclideanHalfSpaceBoundary n ≠ ⊤ := fun htop ↦ by
      have h0 := TauCeti.mem_euclideanHalfSpaceBoundary.mp
        (htop.symm ▸ Submodule.mem_top :
          EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ TauCeti.euclideanHalfSpaceBoundary n)
      simp at h0
    refine riemannianVolume_eq_zero_of_image_subset_submodule (I := 𝓡∂ (n + 1)) c
      (sdiff_subset.trans (hV_eq ▸ inter_subset_left))
      (hV_open.measurableSet.diff hV0_open.measurableSet) hS_ne ?_
    rintro _ ⟨x, ⟨hxV, hxn0⟩, rfl⟩
    rw [hV_eq] at hxV; rcases hxV with ⟨hxsrc, hxb⟩
    rw [SetLike.mem_coe, TauCeti.mem_euclideanHalfSpaceBoundary]
    have hge : 0 ≤ (φ x) 0 := by
      have hm : φ x ∈ range (𝓡∂ (n + 1)) := extChartAt_target_subset_range c (φ.map_source hxsrc)
      rwa [range_modelWithCornersEuclideanHalfSpace] at hm
    have hnotgt : ¬ 0 < (φ x) 0 := fun hgt ↦ hxn0 (hV0_eq.symm ▸ ⟨hxsrc, hxb, hgt⟩)
    linarith
  have hdV_res_eq : dV.restrict V = dV.restrict V_c0 := by
    refine le_antisymm ?_ (Measure.restrict_mono hV0_sub_V le_rfl)
    have hcov : V ⊆ V_c0 ∪ (V \ V_c0) := fun x hx ↦ (em (x ∈ V_c0)).imp_right (⟨hx, ·⟩)
    calc dV.restrict V ≤ dV.restrict (V_c0 ∪ (V \ V_c0)) := Measure.restrict_mono hcov le_rfl
      _ ≤ dV.restrict V_c0 + dV.restrict (V \ V_c0) := Measure.restrict_union_le _ _
      _ = dV.restrict V_c0 := by rw [Measure.restrict_eq_zero.mpr hdiff_null, add_zero]
  obtain ⟨K_pull, hK_pull, hpull⟩ :=
    exists_chartHalfBall_pullback_factor_affine hp hV e hΩ_open (hΩ_symm.symm ▸ hU_sub_range)
  let c_pw : ℝ := ((volume : Measure (SplitF n)).real (ball (0 : SplitF n) 1) *
    diam Ω_c ^ (finrank ℝ (SplitF n) + 1) / (volume : Measure (SplitF n)).real Ω_c) ^ p + 1
  have hc_pw_pos : 0 < c_pw :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by positivity) p) zero_lt_one
  let C_chart : ℝ := K_pull * c_pw
  have hC_chart_pos : 0 < C_chart := mul_pos hK_pull hc_pw_pos
  let C : ℝ := (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ p * C_chart * (2 : ℝ) ^ p
  have hC_pos : 0 < C := by positivity
  have hV_dom : IsChartHalfBallUnion (n := n) V := .of_chartHalfBall hV
  refine ⟨C, hC_pos, fun u gu hu ↦ ?_⟩
  intro α
  rcases hasWeakMGradientOn_iff.mp hu with ⟨hu_lp, _, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩
  have hbound_k (k : ℕ) : ∫ x in V, |u x - α| ^ p ∂dV ≤
      (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ p * ((∫ x in V, |uSeq k x - u x| ^ p ∂dV) +
        C_chart * ((2 : ℝ) ^ p *
          ((∫ x in V, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - gu x‖ ^ p ∂dV) +
            ∫ x in V, ‖gu x‖ ^ p ∂dV)))) := by
    let vSeq : SplitF n → ℝ := fun z ↦ uSeq k (φ.symm (e.symm z))
    have hvSeq_c1 : ContDiffOn ℝ 1 vSeq Ω_c :=
      ((((huSeq k).of_le (by decide)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm c)).contDiffOn.mono hU_sub_target).comp
        L.symm.toContinuousLinearMap.contDiff.contDiffOn
        (fun z hz ↦ hΩ_symm ▸ mem_image_of_mem _ hz)
    let a_k : ℝ := ⨍ z in Ω_c, vSeq z ∂volume
    have hPW_lint : ∫⁻ x in V, ‖uSeq k x - a_k‖ₑ ^ p ∂dV ≤
        ENNReal.ofReal C_chart * ∫⁻ x in V, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x‖ₑ ^ p ∂dV := by
      rw [hdV_res_eq]
      refine hpull c_pw hc_pw_pos (uSeq k) a_k ?_
      have hPW := TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex hΩ_conv
        hΩ_bdd hvSeq_c1 subset_rfl hΩ_pos hp
      refine hPW.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
      dsimp only [c_pw]; linarith
    exact (setIntegral_abs_sub_mean_rpow_le_mul_sub_const hp
      hV_dom.measure_ne_zero hV_dom.measure_lt_top hu_lp a_k).trans
      (mul_le_mul_of_nonneg_left
        (setIntegral_abs_sub_rpow_le_of_smooth_approx hp hV.isCompact_closure subset_rfl
          hC_chart_pos.le hu (huSeq k) a_k (hint_u k) (hint_g k) hPW_lint) (by positivity))
  have hlim : Tendsto
      (fun k ↦ (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ p * ((∫ x in V, |uSeq k x - u x| ^ p ∂dV) +
        C_chart * ((2 : ℝ) ^ p *
          ((∫ x in V, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - gu x‖ ^ p ∂dV) +
            ∫ x in V, ‖gu x‖ ^ p ∂dV)))))
      atTop (𝓝 (C * ∫ x in V, ‖gu x‖ ^ p ∂dV)) := by
    have h1 := ((hconv_g.add (tendsto_const_nhds (x := ∫ x in V, ‖gu x‖ ^ p ∂dV))).const_mul
      ((2 : ℝ) ^ p)).const_mul C_chart
    have h2 := ((hconv_u.add h1).const_mul ((2 : ℝ) ^ p)).const_mul ((2 : ℝ) ^ (p + 1))
    have hgoal : (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ p *
        (0 + C_chart * ((2 : ℝ) ^ p * (0 + ∫ x in V, ‖gu x‖ ^ p ∂dV)))) =
        C * ∫ x in V, ‖gu x‖ ^ p ∂dV := by dsimp only [C]; ring
    rwa [hgoal] at h2
  exact ge_of_tendsto' hlim hbound_k

/-- Fubini decomposition of the lower integral over a product cylinder
`Q = {z | z.fst ∈ Ioo a b ∧ z.snd ∈ ball y₀' r}` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`. -/
theorem setLIntegral_splitCylinder_eq
    (a b r : ℝ) (y₀' : EuclideanSpace ℝ (Fin n))
    (F : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
    (hF : ContinuousOn F
      {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) | z.fst ∈ Ioo a b ∧ z.snd ∈ ball y₀' r}) :
    ∫⁻ z in {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) |
        z.fst ∈ Ioo a b ∧ z.snd ∈ ball y₀' r}, F z ∂volume =
      ∫⁻ z' in ball y₀' r, ∫⁻ t in Ioo a b, F (WithLp.toLp 2 (t, z')) ∂volume ∂volume := by
  let Q : Set (SplitF n) := {z : SplitF n | z.fst ∈ Ioo a b ∧ z.snd ∈ ball y₀' r}
  let P : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Ioo a b ×ˢ ball y₀' r
  let g := MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin n))
  have hmp : MeasurePreserving g (volume.prod volume) (volume : Measure (SplitF n)) :=
    WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin n))
  have hpre : g ⁻¹' Q = P := rfl
  have hcontP : ContinuousOn (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦ F (WithLp.toLp 2 w)) P :=
    hF.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousOn
      (fun _ hw ↦ hw)
  rw [← hmp.setLIntegral_comp_preimage_emb g.measurableEmbedding F Q, hpre]
  exact setLIntegral_prod_symm (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦ F (WithLp.toLp 2 w))
    (hcontP.aemeasurable (measurableSet_Ioo.prod isOpen_ball.measurableSet))

/-- Mean-value Poincaré inequality on any connected finite union of coordinate chart half-balls. -/
theorem exists_poincare_mean_le_of_isChartHalfBallUnion [T2Space M] [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G : Set M} (hG : IsChartHalfBallUnion (n := n) G) :
    ∃ C > 0, ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G φ gφ →
        let α := (1 / (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).real G) *
          ∫ x in G, φ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)
        ∫ x in G, |φ x - α| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ∫ x in G, ‖gφ x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  induction hG with
  | of_chartHalfBall hV => exact exists_poincare_mean_le_of_isChartHalfBall hp hV
  | union hG₁ hG₂ hinter ih₁ ih₂ =>
    exact exists_poincare_mean_le_union_of_nonempty_inter hp
      hG₁.isOpen hG₂.isOpen hG₁.isCompact_closure hG₂.isCompact_closure hinter ih₁ ih₂

/-- Subset-mean Poincaré inequality on any connected finite union of coordinate chart half-balls. -/
theorem exists_poincare_subset_mean_le_of_isChartHalfBallUnion [T2Space M] [LindelofSpace M]
    {p : ℝ} (hp : 1 ≤ p) {G S : Set M} (hG : IsChartHalfBallUnion (n := n) G)
    (hS_sub : S ⊆ G) (hS_pos : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M S ≠ 0) :
    ∃ C > 0, ∀ (u : M → ℝ) (gu : (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      HasWeakMGradientOn p G u gu →
        ∫ x in G, |u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
          C * ((∫ x in G, ‖gu x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) +
            |∫ x in S, u x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)| ^ p) := by
  obtain ⟨_, _, hmean⟩ := exists_poincare_mean_le_of_isChartHalfBallUnion hp hG
  exact exists_poincare_subset_mean_of_mean hp hG.measure_ne_zero
    hG.measure_lt_top hS_sub hS_pos hmean

end Papers.arxiv_2302_13366
