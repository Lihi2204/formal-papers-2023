module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Semiconcavity for the minimum time problem in presence of time delay effects",
   arXiv:2304.13569 (v2), https://arxiv.org/abs/2304.13569, DOI:
   https://doi.org/10.3934/mcrf.2024061. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13569.Trajectory

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hitting Time, Reachable Set, Minimum Time, and Dynamic Programming

Hitting-time attainment, reachable sets, minimum-time value functional, and the dynamic
programming principle for the delayed control system
$$
\begin{cases}
  y'(t) = f(y(t - \tau), u(t)), & t \ge 0, \\
  y(s) = x(s), & s \in [-\tau, 0].
\end{cases}
$$

## Main declarations

- **Hitting time, reachable set, minimum time, and dynamic programming**:
  `Papers.arxiv_2304_13569.hittingTime`, `Papers.arxiv_2304_13569.hittingTime_def`,
  `Papers.arxiv_2304_13569.hittingTime_le_ofReal`,
  `Papers.arxiv_2304_13569.hittingTime_lt_top_iff`,
  `Papers.arxiv_2304_13569.hittingTime_eq_zero_of_evalAtZero_mem`,
  `Papers.arxiv_2304_13569.trajectory_hittingTime_mem`,
  `Papers.arxiv_2304_13569.trajectory_notMem_of_lt_hittingTime`,
  `Papers.arxiv_2304_13569.trajectory_hittingTime_mem_frontier`,
  `Papers.arxiv_2304_13569.reachableSet`, `Papers.arxiv_2304_13569.reachableSet_def`,
  `Papers.arxiv_2304_13569.mem_reachableSet_iff`,
  `Papers.arxiv_2304_13569.nonempty_target_of_mem_reachableSet`,
  `Papers.arxiv_2304_13569.lipReachableSet`, `Papers.arxiv_2304_13569.lipReachableSet_def`,
  `Papers.arxiv_2304_13569.mem_lipReachableSet_iff`,
  `Papers.arxiv_2304_13569.lipReachableSet_mono`,
  `Papers.arxiv_2304_13569.mem_reachableSet_of_evalAtZero_mem`,
  `Papers.arxiv_2304_13569.minTime`, `Papers.arxiv_2304_13569.minTime_def`,
  `Papers.arxiv_2304_13569.minTime_nonneg`,
  `Papers.arxiv_2304_13569.minTime_eq_zero_of_evalAtZero_mem`,
  `Papers.arxiv_2304_13569.minTime_le_hittingTime_toReal`,
  `Papers.arxiv_2304_13569.minTime_le_of_mem`,
  `Papers.arxiv_2304_13569.exists_hittingTime_lt_minTime_add`,
  `Papers.arxiv_2304_13569.div_infDist_le_minTime`,
  `Papers.arxiv_2304_13569.minTime_le_add_minTime_trajectorySegment_of_mem`,
  `Papers.arxiv_2304_13569.minTime_le_add_minTime_trajectorySegment_of_le_hittingTime`,
  `Papers.arxiv_2304_13569.minTime_le_add_minTime_trajectorySegment`,
  `Papers.arxiv_2304_13569.minTime_eq_add_minTime_trajectorySegment_of_optimal`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.13569v2`):

- Section 2.1: target hitting time $\theta(x, u)$, reachable sets
  $\mathcal{R}$ and $\mathcal{R}_{\bar{M}}$, and the minimum-time value functional $T(x)$.
- Section 3, Proposition 3.1: dynamic programming principle
  $T(x) \le t + T(y_t(\cdot; x, u))$ and equality along time-optimal controls.

## Formalization Notes

In `arXiv:2304.13569v2` (`main.tex:175-197`), Proposition 3.1 is stated for
$t \in [0, \theta(x, u)]$ and its proof uses an $\varepsilon$-optimal control for
$y_{\tilde{t}}(\cdot; x, \tilde{u})$ rather than assuming an optimal control exists. However,
`main.tex:191` still defines the concatenated control as $u(t)$ for $t > \tilde{t}$ without the
time shift $u(s - \tilde{t})$, and subsequent applications in Sections 3–4 (`\label{lip2}`, and
`main.tex:1097`) invoke
Proposition 3.1 along perturbed trajectories without establishing $\theta < +\infty$ for the
perturbed initial history in advance. Here `Papers.arxiv_2304_13569.concatControl` shifts time
on $[t_0, \infty)$, and `Papers.arxiv_2304_13569.minTime_le_add_minTime_trajectorySegment_of_mem`
establishes the general concatenation inequality directly from finite-time reachability of the
shifted segment $y_t(\cdot; x, u) \in \mathcal{R}$.
-/

@[expose] public section

namespace Papers.arxiv_2304_13569

/-! ### Hitting Time, Reachable Set, Minimum Time, and Dynamic Programming -/

section HittingAndMinTimeDefs

variable {E : Type*} [NormedAddCommGroup E] {F : Type*}

/-- First hitting time $\theta(x, u) \in [0, \infty]$ at which `trajectory τ f x u` enters the
target set `K : Set E`. -/
noncomputable def hittingTime [NormedSpace ℝ E] (τ : ℝ) (f : E → F → E) (K : Set E)
    (x : C(Set.Icc (-τ) 0, E)) (u : ℝ → F) : ENNReal :=
  sInf {t : ENNReal | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧ trajectory τ f x u r ∈ K}

theorem hittingTime_def [NormedSpace ℝ E] (τ : ℝ) (f : E → F → E) (K : Set E)
    (x : C(Set.Icc (-τ) 0, E)) (u : ℝ → F) :
    hittingTime τ f K x u =
      sInf {t : ENNReal | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧ trajectory τ f x u r ∈ K} := rfl

/-- If `trajectory τ f x u r ∈ K` at time `r ≥ 0`, then
`hittingTime τ f K x u ≤ ENNReal.ofReal r`. -/
theorem hittingTime_le_ofReal [NormedSpace ℝ E] {τ r : ℝ} {f : E → F → E} {K : Set E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} (hr : 0 ≤ r)
    (hmem : trajectory τ f x u r ∈ K) :
    hittingTime τ f K x u ≤ ENNReal.ofReal r := sInf_le ⟨r, hr, rfl, hmem⟩

@[simp, grind =]
theorem hittingTime_lt_top_iff [NormedSpace ℝ E] {τ : ℝ} {f : E → F → E} {K : Set E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} :
    hittingTime τ f K x u < ⊤ ↔ ∃ r : ℝ, 0 ≤ r ∧ trajectory τ f x u r ∈ K := by
  rw [hittingTime_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨r, hr, rfl, hmem⟩, _⟩ ↦ ⟨r, hr, hmem⟩,
    fun ⟨r, hr, hmem⟩ ↦ ⟨ENNReal.ofReal r, ⟨r, hr, rfl, hmem⟩, ENNReal.ofReal_lt_top⟩⟩

/-- Before `(hittingTime τ f K x u).toReal`, the trajectory remains strictly outside `K`. -/
theorem trajectory_notMem_of_lt_hittingTime [NormedSpace ℝ E] {τ r : ℝ} {f : E → F → E} {K : Set E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hr0 : 0 ≤ r) (hr : r < (hittingTime τ f K x u).toReal) : trajectory τ f x u r ∉ K :=
  fun hmem ↦ (ENNReal.toReal_le_of_le_ofReal hr0 (hittingTime_le_ofReal hr0 hmem)).not_gt hr

section MeasurableControl

variable [MeasurableSpace F]

/-- The reachable set $\mathcal{R}$ of initial histories `x` from which the target `K` is reached in
finite time under some admissible control `u`. -/
def reachableSet [NormedSpace ℝ E] (τ : ℝ) (f : E → F → E) (U : Set F) (K : Set E) :
    Set C(Set.Icc (-τ) 0, E) := {x | ∃ u, IsAdmissibleControl U u ∧ hittingTime τ f K x u < ⊤}

theorem reachableSet_def [NormedSpace ℝ E] (τ : ℝ) (f : E → F → E) (U : Set F) (K : Set E) :
    reachableSet τ f U K = {x | ∃ u, IsAdmissibleControl U u ∧ hittingTime τ f K x u < ⊤} := rfl

@[simp, grind =]
theorem mem_reachableSet_iff [NormedSpace ℝ E] {τ : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    {x : C(Set.Icc (-τ) 0, E)} :
    x ∈ reachableSet τ f U K ↔ ∃ u, IsAdmissibleControl U u ∧ hittingTime τ f K x u < ⊤ := Iff.rfl

/-- If the reachable set contains at least one history `x`, then the target `K` is nonempty. -/
theorem nonempty_target_of_mem_reachableSet [NormedSpace ℝ E] {τ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)} (hx : x ∈ reachableSet τ f U K) : K.Nonempty := by
  obtain ⟨u, _, hfin⟩ := hx; obtain ⟨r, _, hmem⟩ := hittingTime_lt_top_iff.mp hfin
  exact ⟨trajectory τ f x u r, hmem⟩

/-- The $\bar{M}$-Lipschitz reachable set $\mathcal{R}_{\bar{M}} = \mathcal{R} \cap
\mathrm{Lip}_{\bar{M}}([-\tau, 0]; E)$. -/
def lipReachableSet [NormedSpace ℝ E] (τ : ℝ) (f : E → F → E) (U : Set F) (K : Set E)
    (M_bar : ℝ) : Set C(Set.Icc (-τ) 0, E) := reachableSet τ f U K ∩ lipHistorySet τ E M_bar

theorem lipReachableSet_def [NormedSpace ℝ E] (τ : ℝ) (f : E → F → E) (U : Set F) (K : Set E)
    (M_bar : ℝ) :
    lipReachableSet τ f U K M_bar = reachableSet τ f U K ∩ lipHistorySet τ E M_bar := rfl

@[simp, grind =]
theorem mem_lipReachableSet_iff [NormedSpace ℝ E] {τ M_bar : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)} :
    x ∈ lipReachableSet τ f U K M_bar ↔
      x ∈ reachableSet τ f U K ∧ x ∈ lipHistorySet τ E M_bar := Iff.rfl

/-- Monotonicity of `lipReachableSet τ f U K M_bar` in the history Lipschitz constant `M_bar`. -/
theorem lipReachableSet_mono [NormedSpace ℝ E] {τ M₁ M₂ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hM : M₁ ≤ M₂) :
    lipReachableSet τ f U K M₁ ⊆ lipReachableSet τ f U K M₂ :=
  Set.inter_subset_inter_right _ (lipHistorySet_mono hM)

/-- The minimum-time value functional $T(x) = \inf_u \theta(x, u)$ over all admissible controls `u`,
converted to `ℝ`. -/
noncomputable def minTime [NormedSpace ℝ E] (τ : ℝ) (f : E → F → E) (U : Set F) (K : Set E)
    (x : C(Set.Icc (-τ) 0, E)) : ℝ :=
  (⨅ (u : ℝ → F) (_ : IsAdmissibleControl U u), hittingTime τ f K x u).toReal

theorem minTime_def [NormedSpace ℝ E] (τ : ℝ) (f : E → F → E) (U : Set F) (K : Set E)
    (x : C(Set.Icc (-τ) 0, E)) :
    minTime τ f U K x =
      (⨅ (u : ℝ → F) (_ : IsAdmissibleControl U u), hittingTime τ f K x u).toReal := rfl

/-- Nonnegativity of `minTime τ f U K x`. -/
theorem minTime_nonneg [NormedSpace ℝ E] {τ : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    (x : C(Set.Icc (-τ) 0, E)) : 0 ≤ minTime τ f U K x := ENNReal.toReal_nonneg

private lemma iInf_hittingTime_lt_top [NormedSpace ℝ E] {τ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)} (hx : x ∈ reachableSet τ f U K) :
    (⨅ (u : ℝ → F) (_ : IsAdmissibleControl U u), hittingTime τ f K x u) < ⊤ := by
  obtain ⟨u, hu, hfin⟩ := hx; exact (iInf₂_le u hu).trans_lt hfin

/-- The minimum time is bounded above by the hitting time of any admissible control with finite
hitting time. -/
theorem minTime_le_hittingTime_toReal [NormedSpace ℝ E] {τ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hu : IsAdmissibleControl U u) (hfin : hittingTime τ f K x u < ⊤) :
    minTime τ f U K x ≤ (hittingTime τ f K x u).toReal :=
  ENNReal.toReal_mono hfin.ne (iInf₂_le u hu)

/-- If `trajectory τ f x u r ∈ K` for an admissible control `u` at `r ≥ 0`, then
`minTime τ f U K x ≤ r`. -/
theorem minTime_le_of_mem [NormedSpace ℝ E] {τ r : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hu : IsAdmissibleControl U u) (hr : 0 ≤ r) (hmem : trajectory τ f x u r ∈ K) :
    minTime τ f U K x ≤ r := by
  have hle := hittingTime_le_ofReal hr hmem
  exact (minTime_le_hittingTime_toReal hu (hle.trans_lt ENNReal.ofReal_lt_top)).trans
    (ENNReal.toReal_le_of_le_ofReal hr hle)

/-- Characterization of `minTime` via `ε`-optimal admissible controls on `reachableSet τ f U K`. -/
theorem exists_hittingTime_lt_minTime_add [NormedSpace ℝ E] {τ ε : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)} (hx : x ∈ reachableSet τ f U K) (hε : 0 < ε) :
    ∃ u, IsAdmissibleControl U u ∧ hittingTime τ f K x u < ⊤ ∧
      (hittingTime τ f K x u).toReal < minTime τ f U K x + ε := by
  let I := ⨅ (u : ℝ → F) (_ : IsAdmissibleControl U u), hittingTime τ f K x u
  have hI_lt : I < ⊤ := iInf_hittingTime_lt_top hx
  obtain ⟨u, hu_lt⟩ :=
    iInf_lt_iff.mp (ENNReal.lt_add_right hI_lt.ne (ENNReal.ofReal_pos.mpr hε).ne')
  obtain ⟨hu, hhit_lt⟩ := iInf_lt_iff.mp hu_lt
  have hI_eq : ⨅ (u : ℝ → F) (_ : IsAdmissibleControl U u), hittingTime τ f K x u =
      ENNReal.ofReal (minTime τ f U K x) := (ENNReal.ofReal_toReal hI_lt.ne).symm
  rw [hI_eq, ← ENNReal.ofReal_add (minTime_nonneg x) hε.le] at hhit_lt
  exact ⟨u, hu, hhit_lt.trans ENNReal.ofReal_lt_top, ENNReal.toReal_lt_of_lt_ofReal hhit_lt⟩

end MeasurableControl

end HittingAndMinTimeDefs

section AttainmentAndDPP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- When `evalAtZero x ∈ K`, any admissible control hits `K` at time `0`. -/
theorem hittingTime_eq_zero_of_evalAtZero_mem {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hx0 : evalAtZero x ∈ K) : hittingTime τ f K x u = 0 :=
  nonpos_iff_eq_zero.mp (by
    simpa using hittingTime_le_ofReal le_rfl (by rwa [trajectory_zero hτ hf hu]))

/-- Any initial history `x` with `evalAtZero x ∈ K` belongs to `reachableSet τ f U K` whenever
`U` is nonempty. -/
theorem mem_reachableSet_of_evalAtZero_mem {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hU : U.Nonempty)
    (hx0 : evalAtZero x ∈ K) : x ∈ reachableSet τ f U K := by
  obtain ⟨u₀, hu₀⟩ := hU; refine ⟨fun _ ↦ u₀, isAdmissibleControl_const hu₀, ?_⟩
  rw [hittingTime_eq_zero_of_evalAtZero_mem hτ hf (isAdmissibleControl_const hu₀) hx0]
  exact ENNReal.zero_lt_top

/-- When `evalAtZero x ∈ K` and `U` is nonempty, `minTime τ f U K x = 0`. -/
theorem minTime_eq_zero_of_evalAtZero_mem {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hU : U.Nonempty)
    (hx0 : evalAtZero x ∈ K) : minTime τ f U K x = 0 := by
  obtain ⟨u₀, hu₀⟩ := hU
  have h0 := hittingTime_eq_zero_of_evalAtZero_mem hτ hf (isAdmissibleControl_const hu₀) hx0
  refine le_antisymm ?_ (minTime_nonneg x)
  simpa [h0] using minTime_le_hittingTime_toReal (isAdmissibleControl_const hu₀)
    (h0.trans_lt ENNReal.zero_lt_top)

/-- For a closed target `K`, any finite hitting time is attained: the trajectory lies in `K` at
`(hittingTime τ f K x u).toReal`. -/
theorem trajectory_hittingTime_mem {τ M L : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hKc : IsClosed K) (hfin : hittingTime τ f K x u < ⊤) :
    trajectory τ f x u (hittingTime τ f K x u).toReal ∈ K := by
  let θ := (hittingTime τ f K x u).toReal
  have hθ_nonneg : 0 ≤ θ := ENNReal.toReal_nonneg
  have hθ_ofReal : ENNReal.ofReal θ = hittingTime τ f K x u := ENNReal.ofReal_toReal hfin.ne
  have hex : ∀ n : ℕ, ∃ r : ℝ, θ ≤ r ∧ r ≤ θ + 1 / ((n : ℝ) + 1) ∧
      trajectory τ f x u r ∈ K := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ⟨r, hr0, rfl, hmem⟩, ht_lt⟩ := sInf_lt_iff.mp
      (ENNReal.lt_add_right hfin.ne (ENNReal.ofReal_pos.mpr hpos).ne')
    have hle_r : θ ≤ r :=
      (ENNReal.ofReal_le_ofReal_iff hr0).mp (hθ_ofReal.trans_le (hittingTime_le_ofReal hr0 hmem))
    change ENNReal.ofReal r < hittingTime τ f K x u + ENNReal.ofReal (1 / ((n : ℝ) + 1)) at ht_lt
    rw [← hθ_ofReal, ← ENNReal.ofReal_add hθ_nonneg hpos.le] at ht_lt
    exact ⟨r, hle_r, ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp ht_lt).le, hmem⟩
  choose rSeq hr_ge hr_le hr_mem using hex
  have hupper : Filter.Tendsto (fun n : ℕ ↦ θ + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds θ) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr_nhds : Filter.Tendsto rSeq Filter.atTop (nhdsWithin θ (Set.Ici (-τ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rSeq
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hr_ge hr_le)
      (Filter.Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (by linarith [hr_ge n]))
  have hy_cont := (continuousOn_trajectory hτ hf hu (x := x)).continuousWithinAt
    (Set.mem_Ici.mpr (by linarith : -τ ≤ θ))
  exact hKc.mem_of_tendsto (hy_cont.tendsto.comp hr_nhds) (Filter.Eventually.of_forall hr_mem)

/-- If `K` is closed and `evalAtZero x ∉ interior K`, then at a finite hitting time the trajectory
hits `frontier K`. -/
theorem trajectory_hittingTime_mem_frontier {τ M L : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hKc : IsClosed K) (hfin : hittingTime τ f K x u < ⊤) (hx0 : evalAtZero x ∉ interior K) :
    trajectory τ f x u (hittingTime τ f K x u).toReal ∈ frontier K := by
  let θ := (hittingTime τ f K x u).toReal
  refine ⟨subset_closure (trajectory_hittingTime_mem hτ hf hu hKc hfin), fun hin ↦ ?_⟩
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ θ) with hθ0 | hθ_pos
  · rw [← hθ0, trajectory_zero hτ hf hu] at hin; exact hx0 hin
  · have hy_cont := (continuousOn_trajectory hτ hf hu (x := x)).continuousWithinAt
      (Set.mem_Ici.mpr (by linarith : -τ ≤ θ))
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hy_cont (isOpen_interior.mem_nhds hin))
    let r : ℝ := max 0 (θ - δ / 2)
    have hr_lt : r < θ := max_lt hθ_pos (by linarith)
    have hr_dist : r ∈ Metric.ball θ δ ∩ Set.Ici (-τ) := by
      refine ⟨Metric.mem_ball.mpr ?_, Set.mem_Ici.mpr (by linarith [le_max_left 0 (θ - δ / 2)])⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
      linarith [le_max_right 0 (θ - δ / 2)]
    exact trajectory_notMem_of_lt_hittingTime (le_max_left 0 _) hr_lt
      (interior_subset (hball hr_dist))

/-- Speed-limit lower bound `Metric.infDist (evalAtZero x) K / M ≤ minTime τ f U K x` on the
minimum time for any `x ∈ reachableSet τ f U K`. -/
theorem div_infDist_le_minTime {τ M L : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    {x : C(Set.Icc (-τ) 0, E)}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hx : x ∈ reachableSet τ f U K) :
    Metric.infDist (evalAtZero x) K / M ≤ minTime τ f U K x := by
  have hle_iInf : ENNReal.ofReal (Metric.infDist (evalAtZero x) K / M) ≤
      ⨅ (u : ℝ → F) (_ : IsAdmissibleControl U u), hittingTime τ f K x u := by
    refine le_iInf₂ fun u hu ↦ le_sInf ?_
    rintro _ ⟨r, hr0, rfl, hmem⟩
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hf.M_pos).mpr ?_)
    rw [mul_comm]
    calc Metric.infDist (evalAtZero x) K
        ≤ dist (evalAtZero x) (trajectory τ f x u r) := Metric.infDist_le_dist_of_mem hmem
      _ = dist (trajectory τ f x u r) (evalAtZero x) := dist_comm _ _
      _ = ‖trajectory τ f x u r - evalAtZero x‖ := dist_eq_norm _ _
      _ ≤ M * r := norm_trajectory_sub_evalAtZero_le hτ hr0 hf hu
  rw [minTime_def, ← ENNReal.toReal_ofReal (div_nonneg Metric.infDist_nonneg hf.M_pos.le)]
  exact ENNReal.toReal_mono (iInf_hittingTime_lt_top hx).ne hle_iInf

/-- General concatenation dynamic programming inequality: if for an admissible control `u` and
`t ≥ 0` the history segment `trajectorySegment τ f x u t` belongs to `reachableSet τ f U K`, then
`x` also belongs to `reachableSet τ f U K` and
`minTime τ f U K x ≤ t + minTime τ f U K (trajectorySegment τ f x u t)`. -/
theorem minTime_le_add_minTime_trajectorySegment_of_mem {τ M L t : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hf : IsBoundedLipschitzDynamics f U M L) (hKc : IsClosed K)
    (hu : IsAdmissibleControl U u)
    (hseg : trajectorySegment τ f x u t ∈ reachableSet τ f U K) :
    x ∈ reachableSet τ f U K ∧
      minTime τ f U K x ≤ t + minTime τ f U K (trajectorySegment τ f x u t) := by
  have hstep : ∀ ε > 0, ∃ w, IsAdmissibleControl U w ∧ hittingTime τ f K x w < ⊤ ∧
      minTime τ f U K x ≤ t + minTime τ f U K (trajectorySegment τ f x u t) + ε := fun ε hε ↦ by
    obtain ⟨v, hv, hfin_v, hv_lt⟩ := exists_hittingTime_lt_minTime_add hseg hε
    let r := (hittingTime τ f K (trajectorySegment τ f x u t) v).toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hw : IsAdmissibleControl U (concatControl t u v) := hu.concatControl t hv
    have hmem_w : trajectory τ f x (concatControl t u v) (t + r) ∈ K := by
      rw [trajectory_concatControl_after hτ ht hf hu hv (by linarith : -τ ≤ r)]
      exact trajectory_hittingTime_mem hτ hf hv hKc hfin_v
    refine ⟨concatControl t u v, hw,
      (hittingTime_le_ofReal (add_nonneg ht hr0) hmem_w).trans_lt ENNReal.ofReal_lt_top, ?_⟩
    linarith [minTime_le_of_mem hw (add_nonneg ht hr0) hmem_w]
  obtain ⟨w₁, hw₁, hfin₁, _⟩ := hstep 1 one_pos
  exact ⟨⟨w₁, hw₁, hfin₁⟩, le_of_forall_pos_le_add fun ε hε ↦ (hstep ε hε).choose_spec.2.2⟩

/-- Dynamic programming inequality up to the hitting time: for any admissible control `u` with
`hittingTime τ f K x u < ⊤` and any `t ∈ [0, (hittingTime τ f K x u).toReal]`, the segment
`trajectorySegment τ f x u t` lies in `reachableSet τ f U K` and
`minTime τ f U K x ≤ t + minTime τ f U K (trajectorySegment τ f x u t)`. -/
theorem minTime_le_add_minTime_trajectorySegment_of_le_hittingTime {τ M L t : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hKc : IsClosed K)
    (hu : IsAdmissibleControl U u) (hfin : hittingTime τ f K x u < ⊤)
    (ht : t ∈ Set.Icc 0 (hittingTime τ f K x u).toReal) :
    trajectorySegment τ f x u t ∈ reachableSet τ f U K ∧
      minTime τ f U K x ≤ t + minTime τ f U K (trajectorySegment τ f x u t) := by
  let θ := (hittingTime τ f K x u).toReal
  have hsub : 0 ≤ θ - t := sub_nonneg.mpr ht.2
  have hmem : trajectory τ f (trajectorySegment τ f x u t) (fun r ↦ u (t + r)) (θ - t) ∈ K := by
    rw [trajectory_shift hτ ht.1 hf hu (by linarith : -τ ≤ θ - t), add_sub_cancel]
    exact trajectory_hittingTime_mem hτ hf hu hKc hfin
  have hseg : trajectorySegment τ f x u t ∈ reachableSet τ f U K :=
    ⟨fun r ↦ u (t + r), hu.shift ht.1,
      (hittingTime_le_ofReal hsub hmem).trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hseg, (minTime_le_add_minTime_trajectorySegment_of_mem hτ ht.1 hf hKc hu hseg).2⟩

/-- Dynamic programming principle for the delayed minimum-time problem: for any admissible control
`u` with `hittingTime τ f K x u < ⊤` and every `t ∈ [0, minTime τ f U K x]`,
`trajectorySegment τ f x u t ∈ reachableSet τ f U K` and
`minTime τ f U K x ≤ t + minTime τ f U K (trajectorySegment τ f x u t)`. -/
theorem minTime_le_add_minTime_trajectorySegment {τ M L t : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hKc : IsClosed K)
    (hu : IsAdmissibleControl U u) (hfin : hittingTime τ f K x u < ⊤)
    (ht : t ∈ Set.Icc 0 (minTime τ f U K x)) :
    trajectorySegment τ f x u t ∈ reachableSet τ f U K ∧
      minTime τ f U K x ≤ t + minTime τ f U K (trajectorySegment τ f x u t) :=
  minTime_le_add_minTime_trajectorySegment_of_le_hittingTime hτ hf hKc hu hfin
    ⟨ht.1, ht.2.trans (minTime_le_hittingTime_toReal hu hfin)⟩

/-- Optimality principle along a time-optimal trajectory: if an admissible control `u` attains
`(hittingTime τ f K x u).toReal = minTime τ f U K x`, then
`minTime τ f U K x = t + minTime τ f U K (trajectorySegment τ f x u t)` for every
`t ∈ [0, minTime τ f U K x]`. -/
theorem minTime_eq_add_minTime_trajectorySegment_of_optimal {τ M L t : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hKc : IsClosed K)
    (hu : IsAdmissibleControl U u) (hfin : hittingTime τ f K x u < ⊤)
    (hopt : (hittingTime τ f K x u).toReal = minTime τ f U K x)
    (ht : t ∈ Set.Icc 0 (minTime τ f U K x)) :
    minTime τ f U K x = t + minTime τ f U K (trajectorySegment τ f x u t) := by
  refine le_antisymm (minTime_le_add_minTime_trajectorySegment hτ hf hKc hu hfin ht).2 ?_
  let θ := (hittingTime τ f K x u).toReal
  have hsub : 0 ≤ θ - t := by dsimp [θ]; linarith [ht.2, hopt]
  have hmem : trajectory τ f (trajectorySegment τ f x u t) (fun r ↦ u (t + r)) (θ - t) ∈ K := by
    rw [trajectory_shift hτ ht.1 hf hu (by linarith : -τ ≤ θ - t), add_sub_cancel]
    exact trajectory_hittingTime_mem hτ hf hu hKc hfin
  have hle := minTime_le_of_mem (hu.shift ht.1) hsub hmem
  dsimp [θ] at hle; linarith

end AttainmentAndDPP

end Papers.arxiv_2304_13569
