module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Ruikun Zhou, Haocheng
   Chang, Jun Liu, "Harmonic Control Lyapunov Barrier Functions for Constrained Optimal Control
   with Reach-Avoid Specifications", arXiv:2310.02869 (v2), https://arxiv.org/abs/2310.02869.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Topology.Order.Interval

/-!
# Control Lyapunov Barrier Functions and Harmonic Preliminaries

Section 2 of Amartya Mukherjee, Ruikun Zhou, Haocheng Chang, and Jun Liu,
*Harmonic Control Lyapunov Barrier Functions for Constrained Optimal Control with Reach-Avoid
Specifications* (`arXiv:2310.02869v2`).

## Main declarations

* `Papers.arxiv_2310_02869.safeRegion`, `Papers.arxiv_2310_02869.safeInterior`:
  reach-avoid safe domain $\mathcal{S}_{\mathrm{safe}} =
  \mathcal{S} \setminus (\overline{\mathcal{S}_{\mathrm{goal}}} \cup \mathcal{S}_{\mathrm{unsafe}})$
  and its open interior $\mathrm{int}(\mathcal{S}) \setminus
  (\overline{\mathcal{S}_{\mathrm{goal}}} \cup \mathcal{S}_{\mathrm{unsafe}})$.
* `Papers.arxiv_2310_02869.IsReachAvoidPartition`: compact admissible state domain
  $\mathcal{S}$, open goal subset $\mathcal{S}_{\mathrm{goal}}$, and compact unsafe subset
  $\mathcal{S}_{\mathrm{unsafe}}$.
* `Papers.arxiv_2310_02869.IsCLBFWith`, `Papers.arxiv_2310_02869.IsCLBF`: Control Lyapunov
  Barrier Function predicate (`def:clbf`) with parameters $c, \lambda > 0$.
* `Papers.arxiv_2310_02869.differentiableAt_of_isCLBFWith`: positivity of $\lambda V(s)$ on
  $\mathcal{S}_{\mathrm{safe}}$ forces differentiability of $V$ along $\mathcal{S}_{\mathrm{safe}}$.
* `Papers.arxiv_2310_02869.harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero`,
  `Papers.arxiv_2310_02869.meanValue_ball_of_harmonicOnNhd`,
  `Papers.arxiv_2310_02869.strongMax_of_harmonicOnNhd`,
  `Papers.arxiv_2310_02869.strongMin_of_harmonicOnNhd`,
  `Papers.arxiv_2310_02869.weakMax_of_harmonicOnNhd`,
  `Papers.arxiv_2310_02869.weakMin_of_harmonicOnNhd`,
  `Papers.arxiv_2310_02869.sSup_closure_eq_sSup_frontier_of_harmonicOnNhd`: harmonic function
  properties on bounded open sets (`thm:mean_value`, `thm:strong_max`, `thm:weak_max`).
* `Papers.arxiv_2310_02869.reachAvoid_not_enter_unsafe_before_goal`,
  `Papers.arxiv_2310_02869.reachAvoid_exp_decay_on_safeRegion`,
  `Papers.arxiv_2310_02869.reachAvoid_exp_decay_globalForwardODESol`: forward invariance against
  $\mathcal{S}_{\mathrm{unsafe}}$ and exponential decay of $V$ along closed-loop ODE trajectories.

## Source correspondence

- `root.tex` Section 2, line 126: `IsReachAvoidPartition`, `safeRegion`.
- `root.tex` `def:clbf` (lines 130-140): `IsCLBFWith`, `IsCLBF`.
- `root.tex` Definition 2 (lines 144-146): `harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero`.
- `root.tex` `thm:mean_value` (lines 150-156): `meanValue_ball_of_harmonicOnNhd`.
- `root.tex` `thm:strong_max` (lines 160-163): `strongMax_of_harmonicOnNhd`,
  `strongMin_of_harmonicOnNhd`.
- `root.tex` `thm:weak_max` (lines 165-171): `weakMax_of_harmonicOnNhd`,
  `sSup_closure_eq_sSup_frontier_of_harmonicOnNhd`.
-/

public section

namespace Papers.arxiv_2310_02869

open InnerProductSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Gradient

section ReachAvoidPartition

variable {E : Type*}

/-- Safe region of a reach-avoid specification:
$\mathcal{S}_{\mathrm{safe}} = \mathcal{S} \setminus
(\overline{\mathcal{S}_{\mathrm{goal}}} \cup \mathcal{S}_{\mathrm{unsafe}})$. -/
@[expose] def safeRegion [TopologicalSpace E] (S SGoal SUnsafe : Set E) : Set E :=
  S \ (closure SGoal ∪ SUnsafe)

/-- Open interior part of the safe region:
$\mathrm{int}(\mathcal{S}) \setminus
(\overline{\mathcal{S}_{\mathrm{goal}}} \cup \mathcal{S}_{\mathrm{unsafe}})$. -/
@[expose] def safeInterior [TopologicalSpace E] (S SGoal SUnsafe : Set E) : Set E :=
  interior S \ (closure SGoal ∪ SUnsafe)

/-- Defining equality for `safeRegion`. -/
lemma safeRegion_def [TopologicalSpace E] (S SGoal SUnsafe : Set E) :
    safeRegion S SGoal SUnsafe = S \ (closure SGoal ∪ SUnsafe) := rfl

/-- Defining equality for `safeInterior`. -/
lemma safeInterior_def [TopologicalSpace E] (S SGoal SUnsafe : Set E) :
    safeInterior S SGoal SUnsafe = interior S \ (closure SGoal ∪ SUnsafe) := rfl

@[grind =]
lemma mem_safeRegion [TopologicalSpace E] {S SGoal SUnsafe : Set E} {x : E} :
    x ∈ safeRegion S SGoal SUnsafe ↔ x ∈ S ∧ x ∉ closure SGoal ∧ x ∉ SUnsafe := by
  simp [safeRegion_def, not_or]

@[grind =]
lemma mem_safeInterior [TopologicalSpace E] {S SGoal SUnsafe : Set E} {x : E} :
    x ∈ safeInterior S SGoal SUnsafe ↔ x ∈ interior S ∧ x ∉ closure SGoal ∧ x ∉ SUnsafe := by
  simp [safeInterior_def, not_or]

lemma safeInterior_subset_safeRegion [TopologicalSpace E] (S SGoal SUnsafe : Set E) :
    safeInterior S SGoal SUnsafe ⊆ safeRegion S SGoal SUnsafe :=
  fun _ hx ↦ ⟨interior_subset hx.1, hx.2⟩

lemma safeRegion_subset_state [TopologicalSpace E] (S SGoal SUnsafe : Set E) :
    safeRegion S SGoal SUnsafe ⊆ S :=
  fun _ hx ↦ hx.1

lemma safeRegion_subset_sdiff_goal [TopologicalSpace E] (S SGoal SUnsafe : Set E) :
    safeRegion S SGoal SUnsafe ⊆ S \ SGoal :=
  fun _ hx ↦ ⟨hx.1, fun h ↦ hx.2 (Or.inl (subset_closure h))⟩

lemma safeRegion_subset_sdiff_unsafe [TopologicalSpace E] (S SGoal SUnsafe : Set E) :
    safeRegion S SGoal SUnsafe ⊆ S \ SUnsafe :=
  fun _ hx ↦ ⟨hx.1, fun h ↦ hx.2 (Or.inr h)⟩

/-- Admissible state-space partition for a reach-avoid control problem:
compact state space `S`, open goal subset `SGoal ⊆ S`, and compact unsafe subset `SUnsafe ⊆ S`. -/
structure IsReachAvoidPartition [TopologicalSpace E] (S SGoal SUnsafe : Set E) : Prop where
  /-- Admissible state space `S` is compact. -/
  isCompact_state : IsCompact S
  /-- Goal region is contained in `S`. -/
  goal_subset : SGoal ⊆ S
  /-- Goal region is open. -/
  isOpen_goal : IsOpen SGoal
  /-- Unsafe region is contained in `S`. -/
  unsafe_subset : SUnsafe ⊆ S
  /-- Unsafe region is compact. -/
  isCompact_unsafe : IsCompact SUnsafe

lemma IsReachAvoidPartition.isClosed_state [TopologicalSpace E] [T2Space E]
    {S SGoal SUnsafe : Set E} (h : IsReachAvoidPartition S SGoal SUnsafe) : IsClosed S :=
  h.isCompact_state.isClosed

lemma IsReachAvoidPartition.isClosed_unsafe [TopologicalSpace E] [T2Space E]
    {S SGoal SUnsafe : Set E} (h : IsReachAvoidPartition S SGoal SUnsafe) : IsClosed SUnsafe :=
  h.isCompact_unsafe.isClosed

lemma IsReachAvoidPartition.closure_goal_subset [TopologicalSpace E] [T2Space E]
    {S SGoal SUnsafe : Set E} (h : IsReachAvoidPartition S SGoal SUnsafe) :
    closure SGoal ⊆ S :=
  closure_minimal h.goal_subset h.isClosed_state

lemma IsReachAvoidPartition.frontier_state_subset [TopologicalSpace E] [T2Space E]
    {S SGoal SUnsafe : Set E} (h : IsReachAvoidPartition S SGoal SUnsafe) :
    frontier S ⊆ S :=
  h.isClosed_state.frontier_subset

lemma IsReachAvoidPartition.isOpen_safeInterior [TopologicalSpace E] [T2Space E]
    {S SGoal SUnsafe : Set E} (h : IsReachAvoidPartition S SGoal SUnsafe) :
    IsOpen (safeInterior S SGoal SUnsafe) :=
  isOpen_interior.sdiff (isClosed_closure.union h.isClosed_unsafe)

lemma IsReachAvoidPartition.interior_safeRegion_eq [TopologicalSpace E] [T2Space E]
    {S SGoal SUnsafe : Set E} (h : IsReachAvoidPartition S SGoal SUnsafe) :
    interior (safeRegion S SGoal SUnsafe) = safeInterior S SGoal SUnsafe := by
  have hcl : IsClosed (closure SGoal ∪ SUnsafe) := isClosed_closure.union h.isClosed_unsafe
  rw [safeRegion_def, safeInterior_def, sdiff_eq, sdiff_eq, interior_inter,
    hcl.isOpen_compl.interior_eq]

lemma IsReachAvoidPartition.isBounded_safeInterior {E : Type*} [PseudoMetricSpace E]
    {S SGoal SUnsafe : Set E} (h : IsReachAvoidPartition S SGoal SUnsafe) :
    Bornology.IsBounded (safeInterior S SGoal SUnsafe) :=
  h.isCompact_state.isBounded.subset
    ((safeInterior_subset_safeRegion S SGoal SUnsafe).trans
      (safeRegion_subset_state S SGoal SUnsafe))

lemma IsReachAvoidPartition.safeRegion_eq_safeInterior [TopologicalSpace E]
    {S SGoal SUnsafe : Set E} (hfr : frontier S ⊆ SUnsafe) :
    safeRegion S SGoal SUnsafe = safeInterior S SGoal SUnsafe := by
  ext x
  simp only [mem_safeRegion, mem_safeInterior]
  refine ⟨fun hx ↦ ⟨?_, hx.2.1, hx.2.2⟩, fun hx ↦ ⟨interior_subset hx.1, hx.2⟩⟩
  by_contra hxint
  exact hx.2.2 (hfr ⟨subset_closure hx.1, hxint⟩)

/-- Every frontier point of `safeInterior S SGoal SUnsafe` belongs to
`closure SGoal ∪ (frontier S ∪ SUnsafe)`. -/
lemma IsReachAvoidPartition.frontier_safeInterior_subset [TopologicalSpace E] [T2Space E]
    {S SGoal SUnsafe : Set E} (h : IsReachAvoidPartition S SGoal SUnsafe) :
    frontier (safeInterior S SGoal SUnsafe) ⊆ closure SGoal ∪ (frontier S ∪ SUnsafe) := by
  intro x hx
  have hxS : x ∈ S := closure_minimal
    ((safeInterior_subset_safeRegion S SGoal SUnsafe).trans
      (safeRegion_subset_state S SGoal SUnsafe))
    h.isClosed_state hx.1
  by_cases hxint : x ∈ interior S
  · by_contra hxnot
    simp only [mem_union, not_or] at hxnot
    have hmem : x ∈ safeInterior S SGoal SUnsafe :=
      mem_safeInterior.mpr ⟨hxint, hxnot.1, hxnot.2.2⟩
    rw [← h.isOpen_safeInterior.interior_eq] at hmem
    exact hx.2 hmem
  · exact Or.inr (Or.inl ⟨subset_closure hxS, hxint⟩)

end ReachAvoidPartition

section CLBFDefinition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Control Lyapunov Barrier Function (`def:clbf`) with explicit positive parameters
`c > 0` and `lam > 0`, for dynamics `ẋ = f(x, u)` with admissible control set `U : Set F`. -/
structure IsCLBFWith (S SGoal SUnsafe : Set E) (f : E → F → E) (U : Set F)
    (V : E → ℝ) (c lam : ℝ) : Prop where
  /-- Barrier level `c` is positive. -/
  c_pos : 0 < c
  /-- Exponential decay rate `lam` is positive. -/
  lam_pos : 0 < lam
  /-- `V` vanishes on the goal set `SGoal`. -/
  eq_zero_goal : ∀ s ∈ SGoal, V s = 0
  /-- `V` is strictly positive outside `SGoal`. -/
  pos_sdiff_goal : ∀ s ∈ S \ SGoal, 0 < V s
  /-- `V` is at least `c` on the unsafe set `SUnsafe`. -/
  ge_unsafe : ∀ s ∈ SUnsafe, c ≤ V s
  /-- `V` is strictly less than `c` outside `SUnsafe`. -/
  lt_sdiff_unsafe : ∀ s ∈ S \ SUnsafe, V s < c
  /-- An admissible feedback controller decreases `V` exponentially along `safeRegion`. -/
  exists_controller : ∃ π : E → F, (∀ s ∈ safeRegion S SGoal SUnsafe, π s ∈ U) ∧
    ∀ s ∈ safeRegion S SGoal SUnsafe, ⟪gradient V s, f s (π s)⟫_ℝ + lam * V s ≤ 0

/-- Control Lyapunov Barrier Function (`def:clbf`) for some constants `c, lam > 0`. -/
@[expose] def IsCLBF (S SGoal SUnsafe : Set E) (f : E → F → E) (U : Set F) (V : E → ℝ) : Prop :=
  ∃ c lam, IsCLBFWith S SGoal SUnsafe f U V c lam

lemma isCLBF_def (S SGoal SUnsafe : Set E) (f : E → F → E) (U : Set F) (V : E → ℝ) :
    IsCLBF S SGoal SUnsafe f U V ↔ ∃ c lam, IsCLBFWith S SGoal SUnsafe f U V c lam :=
  Iff.rfl

lemma IsCLBFWith.to_isCLBF {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F}
    {V : E → ℝ} {c lam : ℝ} (h : IsCLBFWith S SGoal SUnsafe f U V c lam) :
    IsCLBF S SGoal SUnsafe f U V :=
  ⟨c, lam, h⟩

lemma IsCLBFWith.pos_safeRegion {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F}
    {V : E → ℝ} {c lam : ℝ} (h : IsCLBFWith S SGoal SUnsafe f U V c lam) {s : E}
    (hs : s ∈ safeRegion S SGoal SUnsafe) : 0 < V s :=
  h.pos_sdiff_goal s (safeRegion_subset_sdiff_goal S SGoal SUnsafe hs)

lemma IsCLBFWith.lt_safeRegion {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F}
    {V : E → ℝ} {c lam : ℝ} (h : IsCLBFWith S SGoal SUnsafe f U V c lam) {s : E}
    (hs : s ∈ safeRegion S SGoal SUnsafe) : V s < c :=
  h.lt_sdiff_unsafe s (safeRegion_subset_sdiff_unsafe S SGoal SUnsafe hs)

lemma IsCLBFWith.disjoint_goal_unsafe {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F}
    {V : E → ℝ} {c lam : ℝ} (h : IsCLBFWith S SGoal SUnsafe f U V c lam) :
    Disjoint SGoal SUnsafe := by
  refine Set.disjoint_left.mpr fun s hsG hsU ↦ ?_
  have h0 : V s = 0 := h.eq_zero_goal s hsG
  have hc : c ≤ V s := h.ge_unsafe s hsU
  linarith [h.c_pos]

/-- Because `lam > 0` and `V > 0` on `safeRegion`, condition (5) of `def:clbf` automatically forces
`V` to be differentiable at every point of `safeRegion` (avoiding Mathlib's totalized
`gradient V s = 0`). -/
lemma differentiableAt_of_isCLBFWith {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F}
    {V : E → ℝ} {c lam : ℝ} (h : IsCLBFWith S SGoal SUnsafe f U V c lam) {s : E}
    (hs : s ∈ safeRegion S SGoal SUnsafe) : DifferentiableAt ℝ V s := by
  by_contra hnd
  obtain ⟨π, -, hdec⟩ := h.exists_controller
  have hgrad : gradient V s = 0 := gradient_eq_zero_of_not_differentiableAt hnd
  have hle := hdec s hs
  rw [hgrad, inner_zero_left, zero_add] at hle
  have hpos : 0 < lam * V s := mul_pos h.lam_pos (h.pos_safeRegion hs)
  linarith

end CLBFDefinition

section HarmonicPreliminaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On an open set `Ω`, Mathlib's `HarmonicOnNhd u Ω` agrees with Definition 2: `u` is `C²` on `Ω`
and satisfies Laplace's equation `Δ u x = 0` for every `x ∈ Ω`. -/
theorem harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) :
    HarmonicOnNhd u Ω ↔ ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, Laplacian.laplacian u x = 0 := by
  refine ⟨fun hu ↦ ⟨fun x hx ↦ (hu x hx).1.contDiffWithinAt, fun x hx ↦ ?_⟩, fun ⟨hcd, hlap⟩ ↦ ?_⟩
  · simpa using (hu x hx).2.self_of_nhds
  · intro x hx
    refine ⟨hcd.contDiffAt (hΩ.mem_nhds hx), ?_⟩
    filter_upwards [hΩ.mem_nhds hx] with y hy
    simpa using hlap y hy

/-- **Mean Value Theorem for harmonic functions (`thm:mean_value`)**:
if `u` is harmonic on an open set `Ω` and `closedBall x r ⊆ Ω` (`0 < r`), then `u x` equals the
volume-normalized integral of `u` over `ball x r`. -/
theorem meanValue_ball_of_harmonicOnNhd [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} {Ω : Set E} (hu : HarmonicOnNhd u Ω) {x : E} {r : ℝ}
    (hr : 0 < r) (hball : closedBall x r ⊆ Ω) :
    u x = (∫ y in ball x r, u y ∂volume) / volume.real (ball x r) := by
  have havg : ⨍ y in ball x r, u y ∂volume = u x :=
    (hu.mono hball).setAverage_ball_eq hr
  rw [← havg, setAverage_eq, smul_eq_mul, inv_mul_eq_div]

/-- **Strong Maximum Principle (`thm:strong_max`)**: if `u` is harmonic on a preconnected open
set `Ω` and attains its maximum on `Ω` at some `x₀ ∈ Ω`, then `u` is constant on `Ω`. -/
theorem strongMax_of_harmonicOnNhd {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hmax : IsMaxOn u Ω x₀) : EqOn u (Function.const E (u x₀)) Ω :=
  TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen hΩ hx₀ hconn hu hmax

/-- **Strong Minimum Principle**: if `u` is harmonic on a preconnected open set `Ω` and attains its
minimum on `Ω` at some `x₀ ∈ Ω`, then `u` is constant on `Ω`. -/
theorem strongMin_of_harmonicOnNhd {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hmin : IsMinOn u Ω x₀) : EqOn u (Function.const E (u x₀)) Ω :=
  TauCeti.eqOn_const_of_harmonicOnNhd_of_isMinOn_of_isOpen hΩ hx₀ hconn hu hmin

section BoundedWeakMax

variable [Nontrivial E]

omit [FiniteDimensional ℝ E] in
private lemma nonempty_frontier_of_isBounded_isOpen {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, hΩ.frontier_eq] at hempty
  have hclosed : IsClosed Ω := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hxΩ
    have hmem : x ∈ closure Ω \ Ω := ⟨hx, hxΩ⟩
    rw [hempty] at hmem
    exact hmem
  have huniv : Ω = Set.univ := IsClopen.eq_univ ⟨hclosed, hΩ⟩ hne
  rw [huniv] at hb
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E)
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖v‖)
  have hmem : ((n : ℝ) • v) ∈ closedBall (0 : E) R := hR trivial
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_natCast] at hmem
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hcontra : R < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hvpos).mp hn
  linarith

/-- **Weak Maximum Principle on an arbitrary bounded open set (`thm:weak_max`)**:
if `u` is continuous on `closure Ω` and harmonic on `Ω`, and `u ≤ m` on `frontier Ω`, then
`u ≤ m` on all of `closure Ω`. Unlike `TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier`, this does
not require `interior (closure Ω) = Ω` or measure-space hypotheses. -/
theorem le_of_harmonicOnNhd_le_frontier {u : E → ℝ} {Ω : Set E} {m : ℝ}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier Ω → u x ≤ m) : ∀ ⦃x⦄, x ∈ closure Ω → u x ≤ m := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  set ε : ℝ := (u x - m) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  set K : Set E := closure Ω ∩ u ⁻¹' Set.Ici (m + ε)
  have hKclosed : IsClosed K := hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hK : IsCompact K := hb.isCompact_closure.of_isClosed_subset hKclosed inter_subset_left
  have hKU : K ⊆ Ω := fun y ⟨hyc, hym⟩ ↦ by
    by_contra hyΩ
    have hyfr : y ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hyc, hyΩ⟩
    have hmle := hbdry hyfr
    have hym' : m + ε ≤ u y := hym
    linarith
  have hKbound : ∀ ⦃y⦄, y ∈ K → u y ≤ m + ε :=
    TauCeti.le_of_laplacian_nonneg_le_frontier hK (hcont.mono inter_subset_left)
      (fun y hy ↦ (hu y (hKU (interior_subset hy))).1)
      (fun y hy ↦ by
        have hlap : Laplacian.laplacian u y = 0 := by
          simpa using (hu y (hKU (interior_subset hy))).2.self_of_nhds
        linarith)
      (fun y hy ↦ by
        have hyK : y ∈ K := hKclosed.frontier_subset hy
        by_contra hgt
        rw [not_le] at hgt
        have hyU : y ∈ Ω := hKU hyK
        have hKnhds : K ∈ 𝓝 y := by
          filter_upwards [hΩ.mem_nhds hyU,
            ((hu y hyU).1.continuousAt).eventually (lt_mem_nhds hgt)] with z hzU hz
          exact ⟨subset_closure hzU, hz.le⟩
        exact hy.2 (mem_interior_iff_mem_nhds.mpr hKnhds))
  have hxK : x ∈ K := ⟨hx, by change m + ε ≤ u x; simp only [ε]; linarith⟩
  have hle := hKbound hxK
  simp only [ε] at hle
  linarith

/-- **Weak Minimum Principle on an arbitrary bounded open set**:
if `u` is continuous on `closure Ω` and harmonic on `Ω`, and `m ≤ u` on `frontier Ω`, then
`m ≤ u` on all of `closure Ω`. -/
theorem ge_of_harmonicOnNhd_ge_frontier {u : E → ℝ} {Ω : Set E} {m : ℝ}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier Ω → m ≤ u x) : ∀ ⦃x⦄, x ∈ closure Ω → m ≤ u x := by
  intro x hx
  have hle := le_of_harmonicOnNhd_le_frontier (u := -u) (m := -m) hΩ hb hcont.neg hu.neg
    (fun y hy ↦ by simp only [Pi.neg_apply, neg_le_neg_iff]; exact hbdry hy) hx
  simp only [Pi.neg_apply, neg_le_neg_iff] at hle
  exact hle

/-- **Attained Weak Maximum Principle (`thm:weak_max`)**:
if `u` is continuous on `closure Ω` and harmonic on a bounded nonempty open set `Ω`, then
`u` attains its maximum on `closure Ω` at a point of `frontier Ω`. -/
theorem weakMax_of_harmonicOnNhd {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω) :
    ∃ y ∈ frontier Ω, IsMaxOn u (closure Ω) y := by
  have hfrne : (frontier Ω).Nonempty := nonempty_frontier_of_isBounded_isOpen hΩ hb hne
  have hfrcp : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hyfr, hymax⟩ := hfrcp.exists_isMaxOn hfrne (hcont.mono frontier_subset_closure)
  refine ⟨y, hyfr, fun x hx ↦ ?_⟩
  exact le_of_harmonicOnNhd_le_frontier hΩ hb hcont hu
    (fun z hz ↦ hymax hz) hx

/-- **Attained Weak Minimum Principle**:
if `u` is continuous on `closure Ω` and harmonic on a bounded nonempty open set `Ω`, then
`u` attains its minimum on `closure Ω` at a point of `frontier Ω`. -/
theorem weakMin_of_harmonicOnNhd {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω) :
    ∃ y ∈ frontier Ω, IsMinOn u (closure Ω) y := by
  have hfrne : (frontier Ω).Nonempty := nonempty_frontier_of_isBounded_isOpen hΩ hb hne
  have hfrcp : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hyfr, hymin⟩ := hfrcp.exists_isMinOn hfrne (hcont.mono frontier_subset_closure)
  refine ⟨y, hyfr, fun x hx ↦ ?_⟩
  exact ge_of_harmonicOnNhd_ge_frontier hΩ hb hcont hu
    (fun z hz ↦ hymin hz) hx

/-- **Supremum equality for `thm:weak_max`**:
$\max_{\overline{\Omega}} u = \max_{\partial\Omega} u$ for any function `u` continuous on
`closure Ω` and harmonic on a bounded nonempty open set `Ω`. -/
theorem sSup_closure_eq_sSup_frontier_of_harmonicOnNhd {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω) :
    sSup (u '' closure Ω) = sSup (u '' frontier Ω) := by
  have hfrne : (frontier Ω).Nonempty := nonempty_frontier_of_isBounded_isOpen hΩ hb hne
  have hcbdd : BddAbove (u '' closure Ω) :=
    (hb.isCompact_closure.image_of_continuousOn hcont).bddAbove
  obtain ⟨y, hyfr, hymax⟩ := weakMax_of_harmonicOnNhd hΩ hb hne hcont hu
  refine le_antisymm ?_ (csSup_le_csSup hcbdd (hfrne.image u) (image_mono frontier_subset_closure))
  exact csSup_le (hne.closure.image u) fun _ ⟨x, hx, hxu⟩ ↦
    hxu ▸ (hymax hx).trans (le_csSup (hcbdd.mono (image_mono frontier_subset_closure))
      (mem_image_of_mem u hyfr))

/-- **Infimum equality for harmonic functions**:
$\inf_{\overline{\Omega}} u = \inf_{\partial\Omega} u$ on any bounded nonempty open set `Ω`. -/
theorem sInf_closure_eq_sInf_frontier_of_harmonicOnNhd {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω) :
    sInf (u '' closure Ω) = sInf (u '' frontier Ω) := by
  have hfrne : (frontier Ω).Nonempty := nonempty_frontier_of_isBounded_isOpen hΩ hb hne
  have hcbdd : BddBelow (u '' closure Ω) :=
    (hb.isCompact_closure.image_of_continuousOn hcont).bddBelow
  obtain ⟨y, hyfr, hymin⟩ := weakMin_of_harmonicOnNhd hΩ hb hne hcont hu
  refine le_antisymm (csInf_le_csInf hcbdd (hfrne.image u) (image_mono frontier_subset_closure)) ?_
  exact le_csInf (hne.closure.image u) fun _ ⟨x, hx, hxu⟩ ↦
    hxu ▸ (csInf_le (hcbdd.mono (image_mono frontier_subset_closure))
      (mem_image_of_mem u hyfr)).trans (hymin hx)

/-- **Dirichlet uniqueness on an arbitrary bounded open set**:
two functions continuous on `closure Ω` and harmonic on `Ω` that agree on `frontier Ω` agree on
all of `closure Ω`. -/
theorem eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier {u v : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hucont : ContinuousOn u (closure Ω)) (hvcont : ContinuousOn v (closure Ω))
    (hu : HarmonicOnNhd u Ω) (hv : HarmonicOnNhd v Ω)
    (hbdry : EqOn u v (frontier Ω)) : EqOn u v (closure Ω) := by
  intro x hx
  have hsub1 : ∀ ⦃y⦄, y ∈ closure Ω → (u - v) y ≤ 0 :=
    le_of_harmonicOnNhd_le_frontier hΩ hb (hucont.sub hvcont) (hu.sub hv)
      (fun y hy ↦ by simp only [Pi.sub_apply, hbdry hy, sub_self, le_refl])
  have hsub2 : ∀ ⦃y⦄, y ∈ closure Ω → 0 ≤ (u - v) y :=
    ge_of_harmonicOnNhd_ge_frontier hΩ hb (hucont.sub hvcont) (hu.sub hv)
      (fun y hy ↦ by simp only [Pi.sub_apply, hbdry hy, sub_self, le_refl])
  have h1 := hsub1 hx
  have h2 := hsub2 hx
  simp only [Pi.sub_apply] at h1 h2
  linarith

end BoundedWeakMax

end HarmonicPreliminaries

section TrajectoryGuarantees

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Reach-avoid safety invariance**: if `V` is continuous on `S`, satisfies the CLBF barrier
bounds `V s < c` on `S \ SUnsafe` and `c ≤ V s` on `SUnsafe`, and a continuous trajectory `x`
starting in `safeRegion S SGoal SUnsafe` stays in `S` on `[0, T]` while following a controller `π`
satisfying `⟪∇ V s, f s (π s)⟫ ≤ 0` along `safeRegion`, then `x` cannot enter `SUnsafe` at any time
`t ∈ [0, T]` without first entering `closure SGoal`. -/
theorem reachAvoid_not_enter_unsafe_before_goal
    {S SGoal SUnsafe : Set E} {f : E → F → E} {V : E → ℝ} {c : ℝ}
    {π : E → F} {x : ℝ → E} {T : ℝ}
    (hUclosed : IsClosed SUnsafe)
    (hVcont : ContinuousOn V S)
    (hlt : ∀ s ∈ S \ SUnsafe, V s < c)
    (hge : ∀ s ∈ SUnsafe, c ≤ V s)
    (hdec : ∀ s ∈ safeRegion S SGoal SUnsafe,
      DifferentiableAt ℝ V s ∧ ⟪gradient V s, f s (π s)⟫_ℝ ≤ 0)
    (hx0 : x 0 ∈ safeRegion S SGoal SUnsafe)
    (hxS : ∀ t ∈ Icc 0 T, x t ∈ S)
    (hxcont : ContinuousOn x (Icc 0 T))
    (hode : ∀ t ∈ Ico 0 T, x t ∈ safeRegion S SGoal SUnsafe →
      HasDerivWithinAt x (f (x t) (π (x t))) (Ici t) t)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (hnoGoal : ∀ t ∈ Icc 0 t₁, x t ∉ closure SGoal) :
    x t₁ ∈ safeRegion S SGoal SUnsafe ∧ V (x t₁) ≤ V (x 0) := by
  have hx0U : x 0 ∈ SUnsafeᶜ := (mem_safeRegion.mp hx0).2.2
  have hnotU : ∀ t ∈ Icc 0 t₁, x t ∉ SUnsafe := by
    by_contra hex
    push Not at hex
    obtain ⟨t₂, ht₂, ht₂U⟩ := hex
    obtain ⟨tstar, htstar, htstar_pos, htstar_mem, -, hbefore⟩ :=
      IsOpen.exists_first_exit hUclosed.isOpen_compl
        (hxcont.mono (Icc_subset_Icc_right ht₁.2)) hx0U ⟨t₂, ht₂, by simpa using ht₂U⟩
    have hVcontI : ContinuousOn (V ∘ x) (Icc 0 tstar) :=
      hVcont.comp (hxcont.mono (Icc_subset_Icc_right (htstar.2.trans ht₁.2)))
        (fun s hs ↦ hxS s ⟨hs.1, hs.2.trans (htstar.2.trans ht₁.2)⟩)
    have hVd : ∀ s ∈ Ico 0 tstar,
        HasDerivWithinAt (V ∘ x) ⟪gradient V (x s), f (x s) (π (x s))⟫_ℝ (Ici s) s := by
      intro s hs
      have hsS : x s ∈ S := hxS s ⟨hs.1, hs.2.le.trans (htstar.2.trans ht₁.2)⟩
      have hsSafe : x s ∈ safeRegion S SGoal SUnsafe := by
        refine mem_safeRegion.mpr ⟨hsS, hnoGoal s ⟨hs.1, hs.2.le.trans htstar.2⟩, ?_⟩
        simpa using hbefore s hs
      have hderiv := (hdec (x s) hsSafe).1.hasGradientAt.hasFDerivAt
      have hxderiv := hode s ⟨hs.1, hs.2.trans_le (htstar.2.trans ht₁.2)⟩ hsSafe
      simpa [Function.comp_def, toDual_apply_apply] using hderiv.comp_hasDerivWithinAt s hxderiv
    have hle0 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hVcontI hVd
      (fun s hs ↦ by
        have hsSafe : x s ∈ safeRegion S SGoal SUnsafe := by
          refine mem_safeRegion.mpr
            ⟨hxS s ⟨hs.1, hs.2.le.trans (htstar.2.trans ht₁.2)⟩,
             hnoGoal s ⟨hs.1, hs.2.le.trans htstar.2⟩, ?_⟩
          simpa using hbefore s hs
        simpa using (hdec (x s) hsSafe).2)
      ⟨htstar_pos.le, le_rfl⟩
    simp only [Function.comp_def, zero_mul, neg_zero, Real.exp_zero, mul_one] at hle0
    have hc1 : V (x 0) < c := hlt (x 0) (safeRegion_subset_sdiff_unsafe S SGoal SUnsafe hx0)
    have hc2 : c ≤ V (x tstar) := hge (x tstar) (by simpa using htstar_mem)
    linarith
  have ht₁Safe : x t₁ ∈ safeRegion S SGoal SUnsafe :=
    mem_safeRegion.mpr ⟨hxS t₁ ht₁, hnoGoal t₁ ⟨ht₁.1, le_rfl⟩, hnotU t₁ ⟨ht₁.1, le_rfl⟩⟩
  have hVcontI : ContinuousOn (V ∘ x) (Icc 0 t₁) :=
    hVcont.comp (hxcont.mono (Icc_subset_Icc_right ht₁.2))
      (fun s hs ↦ hxS s ⟨hs.1, hs.2.trans ht₁.2⟩)
  have hVd : ∀ s ∈ Ico 0 t₁,
      HasDerivWithinAt (V ∘ x) ⟪gradient V (x s), f (x s) (π (x s))⟫_ℝ (Ici s) s := by
    intro s hs
    have hsSafe : x s ∈ safeRegion S SGoal SUnsafe :=
      mem_safeRegion.mpr ⟨hxS s ⟨hs.1, hs.2.le.trans ht₁.2⟩,
        hnoGoal s ⟨hs.1, hs.2.le⟩, hnotU s ⟨hs.1, hs.2.le⟩⟩
    have hderiv := (hdec (x s) hsSafe).1.hasGradientAt.hasFDerivAt
    have hxderiv := hode s ⟨hs.1, hs.2.trans_le ht₁.2⟩ hsSafe
    simpa [Function.comp_def, toDual_apply_apply] using hderiv.comp_hasDerivWithinAt s hxderiv
  have hle0 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hVcontI hVd
    (fun s hs ↦ by
      have hsSafe : x s ∈ safeRegion S SGoal SUnsafe :=
        mem_safeRegion.mpr ⟨hxS s ⟨hs.1, hs.2.le.trans ht₁.2⟩,
          hnoGoal s ⟨hs.1, hs.2.le⟩, hnotU s ⟨hs.1, hs.2.le⟩⟩
      simpa using (hdec (x s) hsSafe).2)
    ⟨ht₁.1, le_rfl⟩
  simp only [Function.comp_def, zero_mul, neg_zero, Real.exp_zero, mul_one] at hle0
  exact ⟨ht₁Safe, hle0⟩

/-- **Exponential Lyapunov decay for CLBF trajectories**: along any interval `[0, T]` on which a
trajectory of `ẋ = f(x, π(x))` remains inside `safeRegion S SGoal SUnsafe` under a CLBF with
constant `lam`, we have `V (x t) ≤ V (x 0) * Real.exp (-lam * t)`. -/
theorem reachAvoid_exp_decay_on_safeRegion
    {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F} {V : E → ℝ} {c lam : ℝ}
    (hV : IsCLBFWith S SGoal SUnsafe f U V c lam)
    (hVcont : ContinuousOn V (safeRegion S SGoal SUnsafe))
    {π : E → F}
    (hπ : ∀ s ∈ safeRegion S SGoal SUnsafe, ⟪gradient V s, f s (π s)⟫_ℝ + lam * V s ≤ 0)
    {x : ℝ → E} {T : ℝ}
    (hxSafe : ∀ t ∈ Icc 0 T, x t ∈ safeRegion S SGoal SUnsafe)
    (hxcont : ContinuousOn x (Icc 0 T))
    (hode : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (f (x t) (π (x t))) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    V (x t) ≤ V (x 0) * Real.exp (-(lam * t)) := by
  have hVcontI : ContinuousOn (V ∘ x) (Icc 0 T) := hVcont.comp hxcont hxSafe
  have hVd : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (V ∘ x) ⟪gradient V (x s), f (x s) (π (x s))⟫_ℝ (Ici s) s := by
    intro s hs
    have hsSafe := hxSafe s (Ico_subset_Icc_self hs)
    have hdiff := differentiableAt_of_isCLBFWith hV hsSafe
    simpa [Function.comp_def, toDual_apply_apply] using
      hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt s (hode s hs)
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := lam) hVcontI hVd
    (fun s hs ↦ by
      dsimp only [Function.comp_def]
      linarith [hπ (x s) (hxSafe s (Ico_subset_Icc_self hs))]) ht
  simpa only [Function.comp_def, sub_zero] using hle

/-- Global forward ODE specialization of `reachAvoid_exp_decay_on_safeRegion` using
`ODE.IsGlobalForwardODESol` from `PaperLib.Analysis.ODE.CompactExit`. -/
theorem reachAvoid_exp_decay_globalForwardODESol
    {S SGoal SUnsafe : Set E} {f : E → F → E} {U : Set F} {V : E → ℝ} {c lam : ℝ}
    (hV : IsCLBFWith S SGoal SUnsafe f U V c lam)
    (hVcont : ContinuousOn V (safeRegion S SGoal SUnsafe))
    {π : E → F}
    (hπ : ∀ s ∈ safeRegion S SGoal SUnsafe, ⟪gradient V s, f s (π s)⟫_ℝ + lam * V s ≤ 0)
    {x₀ : E} {x : ℝ → E}
    (hsol : ODE.IsGlobalForwardODESol (fun s ↦ f s (π s)) (safeRegion S SGoal SUnsafe) x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    V (x t) ≤ V x₀ * Real.exp (-(lam * t)) := by
  have hloc := hsol.restrict_Icc ht
  have h := reachAvoid_exp_decay_on_safeRegion hV hVcont hπ
    (fun s hs ↦ hloc.mem_domain hs) hloc.continuousOn (fun s hs ↦ hloc.hasDerivWithinAt_Ici hs)
    ⟨ht, le_rfl⟩
  rwa [hsol.apply_zero] at h

end TrajectoryGuarantees

end Papers.arxiv_2310_02869

end
