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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2304_13569.Lipschitz
public import Papers.arxiv_2304_13569.TargetGeometry

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Semiconcavity of the Minimum-Time Value Functional

Uniform-norm semiconcavity of the delayed minimum-time value functional $T(x)$ on the exterior
Lipschitz reachable set $\{x \in \mathcal{R}_M : x(0) \notin \mathcal{K}\}$, auxiliary
boundary-step quadratic estimates near $\partial\mathcal{K}$, interior-sphere and closed-ball
corollaries (including directly under $(H_3)$), target-set companion semiconcavity, and a concrete
two-dimensional nonlinear state-dependent delayed instantiation for
$$
\begin{cases}
  y'(t) = f(y(t - \tau), u(t)), & t \ge 0, \\
  y(s) = x(s), & s \in [-\tau, 0].
\end{cases}
$$

## Main declarations

- **Boundary-step quadratic minimum-time estimate**:
  - `Papers.arxiv_2304_13569.exists_boundary_step_minTime_le`,
    `Papers.arxiv_2304_13569.exists_boundary_step_minTime_le_of_interiorSphere`.
- **Semiconcavity of the minimum-time functional**:
  - `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_of_interiorSphere`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_of_locallyLipschitz_fderiv`,
 `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_of_interiorSphere_of_locallyLipschitz_fderiv`
    and `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_closedBall`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_closedBall_of_locallyLipschitz_fderiv`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_on_target`.
- **Two-dimensional nonlinear state-dependent instantiation and witnesses**:
  - `Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime_dampedControlDynamics`,
    `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_dampedControlDynamics`,
    `Papers.arxiv_2304_13569.exists_nonconst_mem_semiconcavity_domain_dampedControlDynamics`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.13569v2`):

- Section 3, Theorem 3.3: concrete two-dimensional nonlinear state-dependent
  openness and local Lipschitz continuity witness on $\mathcal{R}_3$ under $\tau < 1 / 3$
  (`Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime_dampedControlDynamics`).
- Section 4, Lemma 4.2 (`\label{auxlem}`,
  `\label{theta*}`–`\label{16}`): boundary-step quadratic estimate
  $T(x + 2h) - 2 T(x + h) \le k \lVert h \rVert_\infty^2$ for $x \in \mathcal{R}_M$ with
  $x(0) \in \partial\mathcal{K}$ and $x + h \in \mathcal{R}_M$ with
  $(x + h)(0) \notin \mathcal{K}$, together with $x + 2h \in \mathcal{R}_{3M}$
  (`Papers.arxiv_2304_13569.exists_boundary_step_minTime_le`,
  `Papers.arxiv_2304_13569.exists_boundary_step_minTime_le_of_interiorSphere`).
- Section 4, Theorem 4.1 (`\label{semiconcavitythm}`, `main.tex:579`,
  `\label{la_richiamo}`–`\label{dk1}`): semiconcavity of $T$ on
  $\mathcal{R}_M \setminus \mathcal{R}_M^{\mathcal{K}} = \{x \in \mathcal{R}_M : x(0) \notin
  \mathcal{K}\}$ under $\tau < \mu / (6ML)$
  (`Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime`,
  `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_of_interiorSphere`,
  `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_of_locallyLipschitz_fderiv`,
 `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_of_interiorSphere_of_locallyLipschitz_fderiv`
  and `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_closedBall`,
  `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_closedBall_of_locallyLipschitz_fderiv`,
  `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_on_target`).
- Concrete two-dimensional nonlinear state-dependent instantiation and positive-delay witness:
  `Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime_dampedControlDynamics`,
  `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_dampedControlDynamics`, and
  `Papers.arxiv_2304_13569.exists_nonconst_mem_semiconcavity_domain_dampedControlDynamics`.

## Formalization Notes

In `arXiv:2304.13569v2` (`main.tex:579`), Theorem 4.1 defines
$\mathcal{R}_M^{\mathcal{K}} = \{x \in \mathcal{R}_M : x(0) \in \mathcal{K}\}$, so
$\mathcal{R}_M \setminus \mathcal{R}_M^{\mathcal{K}} = \{x \in \mathcal{R}_M : x(0) \notin
\mathcal{K}\}$ matches `Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime` directly (with
companion semiconcavity on $\mathcal{R}_M^{\mathcal{K}}$ in
`Papers.arxiv_2304_13569.isSemiconcaveOnSet_minTime_on_target`). In Section 4 of
`arXiv:2304.13569v2`:

1. In the proof of Lemma 4.2, `main.tex:595` cites Proposition 3.2 with $\bar{M} = M$, while
`main.tex:830` applies that collar bound to
   $\bar{x} = \bar{y}_{2\theta^*} \in \mathcal{R}_{3M}$; invoking collar controllability directly
   at $\bar{M} = 3M$ under $\tau < \mu / (6ML) = \mu / (2 \max(M, 3M) L)$ supplies uniform collar
   constants $(C, \delta)$ on $\mathrm{Lip}_{3M}([-\tau, 0]; E)$ and yields
   $x + 2h \in \mathcal{R}_{3M}$ directly without assuming $x + 2h \in \mathcal{R}$ separately.
2. As established in `Papers/arxiv_2304_13569/TargetGeometry.lean`, `arXiv:2304.13569v2`
   (`main.tex:141`) states $(H_3)$ via uniform local Lipschitz continuity of the spatial derivative
   (`Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState`), which implies two-sided local
   $C^{1,1}$ midpoint regularity in state (`Papers.arxiv_2304_13569.IsUniformlyC11InState`) on
   proper spaces
   (`Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState.isUniformlyC11InState`),
   while `\label{dk}` relies on uniform collar midpoint semiconcavity of $d_{\mathcal{K}}$
   (`Papers.arxiv_2304_13569.HasCollarSemiconcaveDist`); both the general
   `IsUniformlyC11InState` results and the proper-space `HasLocallyLipschitzFDerivInState`
   corollaries carry through via $\varepsilon$-optimal controls without assuming existence of exact
   time-optimal controls (`main.tex:846`).
-/

@[expose] public section

namespace Papers.arxiv_2304_13569

/-! ### Auxiliary Boundary-Step Estimate -/

section BoundaryCollarHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma infDist_two_smul_sub_le {K : Set E} {r c B : ℝ} {y z₀ : E}
    (hr : 0 < r) (hc : 0 < c)
    (hdk : ∀ z₁ ∈ targetCollar K r \ interior K, ∀ z₂ ∈ targetCollar K r \ interior K,
      (1 / 2 : ℝ) • (z₁ + z₂) ∉ interior K →
        Metric.infDist z₁ K + Metric.infDist z₂ K -
          2 * Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K ≤ c * ‖z₁ - z₂‖ ^ 2)
    (hz₀_K : z₀ ∈ K) (hz₀_not_int : z₀ ∉ interior K)
    (hy_K : y ∈ K) (hy_not_int : y ∉ interior K)
    (hy_dist : ‖y - z₀‖ ≤ B) (h2B_lt : 2 * B < r) :
    Metric.infDist ((2 : ℝ) • y - z₀) K ≤ 4 * c * B ^ 2 := by
  let z₁ : E := (2 : ℝ) • y - z₀
  by_cases hz₁_int : z₁ ∈ interior K
  · rw [Metric.infDist_zero_of_mem (interior_subset hz₁_int)]
    positivity
  · have hz_diff : ‖z₁ - z₀‖ ≤ 2 * B := by
      have heq : z₁ - z₀ = (2 : ℝ) • (y - z₀) := by dsimp [z₁]; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg two_pos.le]
      exact mul_le_mul_of_nonneg_left hy_dist two_pos.le
    have hz₁_col : z₁ ∈ targetCollar K r \ interior K := by
      refine ⟨mem_targetCollar_iff.mpr ?_, hz₁_int⟩
      exact (Metric.infDist_le_dist_of_mem hz₀_K).trans_lt
        ((dist_eq_norm z₁ z₀).trans_lt (hz_diff.trans_lt h2B_lt))
    have hz₀_col : z₀ ∈ targetCollar K r \ interior K :=
      ⟨subset_targetCollar hr hz₀_K, hz₀_not_int⟩
    have hmid : (1 / 2 : ℝ) • (z₁ + z₀) = y := by dsimp [z₁]; module
    have hdk_ineq := hdk z₁ hz₁_col z₀ hz₀_col (hmid.symm ▸ hy_not_int)
    rw [hmid, Metric.infDist_zero_of_mem hz₀_K, Metric.infDist_zero_of_mem hy_K] at hdk_ineq
    have hsq : c * ‖z₁ - z₀‖ ^ 2 ≤ 4 * c * B ^ 2 := by
      calc c * ‖z₁ - z₀‖ ^ 2 ≤ c * (2 * B) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_diff 2) hc.le
        _ = 4 * c * B ^ 2 := by ring
    linarith

end BoundaryCollarHelper

section BoundaryTrajectoryHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

private lemma norm_trajectory_dilated_sub_le {τ M L θ : ℝ} {f : E → F → E} {U : Set F}
    {x h : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hx_lip : x ∈ lipHistorySet τ E M) {s : ℝ} (hs : s ∈ Set.Icc 0 θ) :
    ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) -
        trajectory τ f (x + h) u (s - τ)‖ ≤
      3 * M * θ + 3 * ‖h‖ := by
  have hM_pos : 0 < M := hf.M_pos
  have hu_bar : IsAdmissibleControl U (fun t ↦ u (t / 2)) := by
    simpa [div_eq_inv_mul] using hu.comp_mul_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)
  have hs0 : 0 ≤ s := hs.1
  have hsθ : s ≤ θ := hs.2
  have hMθ_nonneg : 0 ≤ M * θ := mul_nonneg hM_pos.le (hs0.trans hsθ)
  rcases le_or_gt (2 * s - τ) 0 with h2s_le | h2s_gt
  · have hm1 : 2 * s - τ ∈ Set.Icc (-τ) 0 := ⟨by linarith, h2s_le⟩
    have hm2 : s - τ ∈ Set.Icc (-τ) 0 := ⟨by linarith, by linarith⟩
    rw [trajectory_of_mem_Icc hτ hf hu_bar hm1, trajectory_of_mem_Icc hτ hf hu hm2]
    have hsplit : (x + (2 : ℝ) • h) ⟨2 * s - τ, hm1⟩ - (x + h) ⟨s - τ, hm2⟩ =
        (x ⟨2 * s - τ, hm1⟩ - x ⟨s - τ, hm2⟩) +
          ((2 : ℝ) • h ⟨2 * s - τ, hm1⟩ - h ⟨s - τ, hm2⟩) := by
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]
      abel
    have hx_part : ‖x ⟨2 * s - τ, hm1⟩ - x ⟨s - τ, hm2⟩‖ ≤ M * θ := by
      have hlip := hx_lip ⟨2 * s - τ, hm1⟩ ⟨s - τ, hm2⟩
      have habs : |(2 * s - τ) - (s - τ)| = s := by
        rw [show (2 * s - τ) - (s - τ) = s by ring, abs_of_nonneg hs0]
      rw [habs] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hsθ hM_pos.le)
    have hh_part : ‖(2 : ℝ) • h ⟨2 * s - τ, hm1⟩ - h ⟨s - τ, hm2⟩‖ ≤ 3 * ‖h‖ := by
      have h1 := ContinuousMap.norm_coe_le_norm h ⟨2 * s - τ, hm1⟩
      have h2 := ContinuousMap.norm_coe_le_norm h ⟨s - τ, hm2⟩
      calc ‖(2 : ℝ) • h ⟨2 * s - τ, hm1⟩ - h ⟨s - τ, hm2⟩‖
          ≤ ‖(2 : ℝ) • h ⟨2 * s - τ, hm1⟩‖ + ‖h ⟨s - τ, hm2⟩‖ := norm_sub_le _ _
        _ = 2 * ‖h ⟨2 * s - τ, hm1⟩‖ + ‖h ⟨s - τ, hm2⟩‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg two_pos.le]
        _ ≤ 2 * ‖h‖ + ‖h‖ := add_le_add (mul_le_mul_of_nonneg_left h1 two_pos.le) h2
        _ = 3 * ‖h‖ := by ring
    rw [hsplit]
    have hsum := (norm_add_le _ _).trans (add_le_add hx_part hh_part)
    linarith
  · have hy_bar_x :
        ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) - evalAtZero x‖ ≤
          M * (2 * s - τ) + 2 * ‖h‖ := by
      have h1 := norm_trajectory_sub_evalAtZero_le (x := x + (2 : ℝ) • h) hτ h2s_gt.le hf hu_bar
      have h2 : ‖evalAtZero (x + (2 : ℝ) • h) - evalAtZero x‖ ≤ 2 * ‖h‖ := by
        rw [evalAtZero_add, add_sub_cancel_left, evalAtZero_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg two_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_evalAtZero_le h) two_pos.le
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
    rcases le_or_gt (s - τ) 0 with hs_le | hs_gt
    · have hm2 : s - τ ∈ Set.Icc (-τ) 0 := ⟨by linarith, hs_le⟩
      have hm0 : (0 : ℝ) ∈ Set.Icc (-τ) 0 := Set.right_mem_Icc.mpr (neg_nonpos.mpr hτ)
      have hy_tilde_x : ‖trajectory τ f (x + h) u (s - τ) - evalAtZero x‖ ≤
          M * (τ - s) + ‖h‖ := by
        rw [trajectory_of_mem_Icc hτ hf hu hm2, evalAtZero_of_nonneg hτ]
        have hsplit : (x + h) ⟨s - τ, hm2⟩ - x ⟨0, hm0⟩ =
            (x ⟨s - τ, hm2⟩ - x ⟨0, hm0⟩) + h ⟨s - τ, hm2⟩ := by
          simp only [ContinuousMap.add_apply]; abel
        have hx_part : ‖x ⟨s - τ, hm2⟩ - x ⟨0, hm0⟩‖ ≤ M * (τ - s) := by
          have hlip := hx_lip ⟨s - τ, hm2⟩ ⟨0, hm0⟩
          have habs : |(s - τ) - 0| = τ - s := by
            rw [sub_zero, abs_of_nonpos hs_le, neg_sub]
          rwa [habs] at hlip
        rw [hsplit]
        exact (norm_add_le _ _).trans
          (add_le_add hx_part (ContinuousMap.norm_coe_le_norm h ⟨s - τ, hm2⟩))
      have htri :
          ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) -
              trajectory τ f (x + h) u (s - τ)‖ ≤
            (M * (2 * s - τ) + 2 * ‖h‖) + (M * (τ - s) + ‖h‖) := by
        calc _ ≤ ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) -
                    evalAtZero x‖ +
                  ‖evalAtZero x - trajectory τ f (x + h) u (s - τ)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) -
                  evalAtZero x‖ +
                ‖trajectory τ f (x + h) u (s - τ) - evalAtZero x‖ := by
              rw [norm_sub_rev (evalAtZero x)]
          _ ≤ _ := add_le_add hy_bar_x hy_tilde_x
      have hMs : M * s ≤ M * θ := mul_le_mul_of_nonneg_left hsθ hM_pos.le
      linarith
    · have hy_tilde_x : ‖trajectory τ f (x + h) u (s - τ) - evalAtZero x‖ ≤
          M * (s - τ) + ‖h‖ := by
        have h1 := norm_trajectory_sub_evalAtZero_le (x := x + h) hτ hs_gt.le hf hu
        have h2 : ‖evalAtZero (x + h) - evalAtZero x‖ ≤ ‖h‖ := by
          rw [evalAtZero_add, add_sub_cancel_left]; exact norm_evalAtZero_le h
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
      have htri :
          ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) -
              trajectory τ f (x + h) u (s - τ)‖ ≤
            (M * (2 * s - τ) + 2 * ‖h‖) + (M * (s - τ) + ‖h‖) := by
        calc _ ≤ ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) -
                    evalAtZero x‖ +
                  ‖evalAtZero x - trajectory τ f (x + h) u (s - τ)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) -
                  evalAtZero x‖ +
                ‖trajectory τ f (x + h) u (s - τ) - evalAtZero x‖ := by
              rw [norm_sub_rev (evalAtZero x)]
          _ ≤ _ := add_le_add hy_bar_x hy_tilde_x
      have h1 : M * (2 * s - τ) ≤ 2 * (M * θ) := by
        calc M * (2 * s - τ) ≤ M * (2 * θ) :=
              mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
          _ = 2 * (M * θ) := by ring
      have h2 : M * (s - τ) ≤ M * θ :=
        mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
      linarith

private lemma norm_dilated_endpoint_second_diff_le {τ M L C θ : ℝ} {f : E → F → E} {U : Set F}
    {x h : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hC : 0 < C) (hθ0 : 0 ≤ θ) (hθ_lt : θ < 2 * C * ‖h‖)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hx_lip : x ∈ lipHistorySet τ E M) :
    ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ) + evalAtZero x -
        (2 : ℝ) • trajectory τ f (x + h) u θ‖ ≤
      12 * L * C * (2 * M * C + 1) * ‖h‖ ^ 2 := by
  have hM_pos : 0 < M := hf.M_pos
  have hL_pos : 0 < L := hf.L_pos
  have hu_bar : IsAdmissibleControl U (fun t ↦ u (t / 2)) := by
    simpa [div_eq_inv_mul] using hu.comp_mul_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)
  have hint_tilde : IntervalIntegrable
      (fun s ↦ f (trajectory τ f (x + h) u (s - τ)) (u s)) MeasureTheory.volume 0 θ :=
    (isDelayedTrajectory_trajectory hτ hf hu (x := x + h)).intervalIntegrable hθ0
  have hint_bar : IntervalIntegrable
      (fun s ↦ f (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ)) (u s))
      MeasureTheory.volume 0 θ := by
    let g_shift : ℝ → E :=
      fun q ↦ trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * q + τ)
    have hg_cont : ContinuousOn g_shift (Set.Ici (-τ)) :=
      (continuousOn_trajectory hτ hf hu_bar).comp
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        fun q hq ↦ Set.mem_Ici.mpr (by have hq0 : -τ ≤ q := hq; linarith)
    have hint_g := intervalIntegrable_caratheodory hθ0 hf hu hg_cont
    have hfun : (fun s ↦ f (g_shift (s - τ)) (u s)) =
        fun s ↦ f (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ)) (u s) := by
      ext s; dsimp [g_shift]; congr 2; ring
    rwa [hfun] at hint_g
  have hcomb_eq :
      trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ) + evalAtZero x -
        (2 : ℝ) • trajectory τ f (x + h) u θ =
      (2 : ℝ) • ∫ s in (0 : ℝ)..θ,
        (f (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ)) (u s) -
          f (trajectory τ f (x + h) u (s - τ)) (u s)) := by
    have hbar_int := trajectory_comp_div_eq_evalAtZero_add_smul_integral
      (x := x + (2 : ℝ) • h) hτ two_pos hθ0 hf hu
    have hy_tilde := isDelayedTrajectory_trajectory hτ hf hu (x := x + h)
    have htilde_int : trajectory τ f (x + h) u θ =
        evalAtZero (x + h) + ∫ s in (0 : ℝ)..θ,
          f (trajectory τ f (x + h) u (s - τ)) (u s) := by
      rw [hy_tilde.eq_integral hθ0, hy_tilde.eval_zero hτ]
    rw [hbar_int, htilde_int, intervalIntegral.integral_sub hint_bar hint_tilde, smul_sub,
      smul_add, evalAtZero_add, evalAtZero_smul, evalAtZero_add, smul_add]
    module
  have hbnd : ∀ s ∈ Set.uIoc 0 θ,
      ‖f (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ)) (u s) -
          f (trajectory τ f (x + h) u (s - τ)) (u s)‖ ≤
        3 * L * (2 * M * C + 1) * ‖h‖ := fun s hs ↦ by
    rw [Set.uIoc_of_le hθ0] at hs
    have hpt := norm_trajectory_dilated_sub_le (h := h) hτ hf hu hx_lip ⟨hs.1.le, hs.2⟩
    have h3Mθ : 3 * M * θ ≤ 6 * M * C * ‖h‖ := by
      calc 3 * M * θ ≤ 3 * M * (2 * C * ‖h‖) :=
            mul_le_mul_of_nonneg_left hθ_lt.le (by positivity)
        _ = 6 * M * C * ‖h‖ := by ring
    calc ‖f (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ)) (u s) -
            f (trajectory τ f (x + h) u (s - τ)) (u s)‖
        ≤ L * ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ) -
              trajectory τ f (x + h) u (s - τ)‖ :=
          hf.norm_sub_le _ _ (hu.mem_of_nonneg hs.1.le)
      _ ≤ L * (3 * M * θ + 3 * ‖h‖) := mul_le_mul_of_nonneg_left hpt hL_pos.le
      _ ≤ L * (6 * M * C * ‖h‖ + 3 * ‖h‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
      _ = 3 * L * (2 * M * C + 1) * ‖h‖ := by ring
  rw [hcomb_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg two_pos.le]
  have hint_le :
      ‖∫ s in (0 : ℝ)..θ,
          (f (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ)) (u s) -
            f (trajectory τ f (x + h) u (s - τ)) (u s))‖ ≤
        (3 * L * (2 * M * C + 1) * ‖h‖) * θ := by
    simpa [sub_zero, abs_of_nonneg hθ0] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) hbnd
  calc 2 * ‖∫ s in (0 : ℝ)..θ,
          (f (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * s - τ)) (u s) -
            f (trajectory τ f (x + h) u (s - τ)) (u s))‖
      ≤ 2 * ((3 * L * (2 * M * C + 1) * ‖h‖) * θ) :=
        mul_le_mul_of_nonneg_left hint_le two_pos.le
    _ ≤ 2 * ((3 * L * (2 * M * C + 1) * ‖h‖) * (2 * C * ‖h‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hθ_lt.le (by positivity)) two_pos.le
    _ = 12 * L * C * (2 * M * C + 1) * ‖h‖ ^ 2 := by ring

private lemma dilated_endpoint_mem_targetCollar {τ M L C δ θ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} {x h : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hθ0 : 0 ≤ θ) (hθ_lt : θ < 2 * C * ‖h‖)
    (hf : IsBoundedLipschitzDynamics f U M L)
    (hu_bar : IsAdmissibleControl U (fun t ↦ u (t / 2)))
    (hx0_mem : evalAtZero x ∈ K) (h2B_lt_δ : 2 * ((1 + 2 * M * C) * ‖h‖) < δ) :
    trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ) ∈ targetCollar K δ := by
  have hM_pos : 0 < M := hf.M_pos
  rw [mem_targetCollar_iff]
  have h1 := norm_trajectory_sub_evalAtZero_le (x := x + (2 : ℝ) • h) hτ
    (by positivity : 0 ≤ 2 * θ) hf hu_bar
  have h2 : ‖evalAtZero (x + (2 : ℝ) • h) - evalAtZero x‖ ≤ 2 * ‖h‖ := by
    rw [evalAtZero_add, add_sub_cancel_left, evalAtZero_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg two_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_evalAtZero_le h) two_pos.le
  have hM2θ : M * (2 * θ) ≤ 4 * M * C * ‖h‖ := by
    calc M * (2 * θ) = 2 * M * θ := by ring
      _ ≤ 2 * M * (2 * C * ‖h‖) := mul_le_mul_of_nonneg_left hθ_lt.le (by positivity)
      _ = 4 * M * C * ‖h‖ := by ring
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ))
    (evalAtZero (x + (2 : ℝ) • h)) (evalAtZero x)
  have hlt_δ :
      ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ) - evalAtZero x‖ < δ :=
    (by linarith : _ ≤ 2 * ((1 + 2 * M * C) * ‖h‖)).trans_lt h2B_lt_δ
  exact (Metric.infDist_le_dist_of_mem hx0_mem).trans_lt ((dist_eq_norm _ _).trans_lt hlt_δ)

end BoundaryTrajectoryHelpers

section BoundaryStepLemma

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Auxiliary boundary-step quadratic minimum-time estimate: under bounded Lipschitz dynamics `f`,
nonempty compact target `K`, Petrov condition `HasPetrovCondition f U K μ σ`, uniform collar
distance semiconcavity `HasCollarSemiconcaveDist K`, and delay bound `τ < μ / (6 * M * L)`, there
exist `ρ > 0` and `k > 0` such that whenever `x ∈ lipReachableSet τ f U K M` satisfies
`evalAtZero x ∈ frontier K` and `h : C(Set.Icc (-τ) 0, E)` satisfies `‖h‖ ≤ ρ`,
`evalAtZero (x + h) ∉ K`, and `x + h ∈ lipReachableSet τ f U K M`, the doubled step
`x + (2 : ℝ) • h` belongs to `lipReachableSet τ f U K (3 * M)` and satisfies
`minTime τ f U K (x + (2 : ℝ) • h) - 2 * minTime τ f U K (x + h) ≤ k * ‖h‖ ^ 2`. -/
theorem exists_boundary_step_minTime_le {τ M L μ σ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hKdist : HasCollarSemiconcaveDist K) (hdelay : τ < μ / (6 * M * L)) :
    ∃ ρ > 0, ∃ k > 0,
      ∀ x ∈ lipReachableSet τ f U K M,
        evalAtZero x ∈ frontier K →
        ∀ h : C(Set.Icc (-τ) 0, E),
          ‖h‖ ≤ ρ →
          evalAtZero (x + h) ∉ K →
          x + h ∈ lipReachableSet τ f U K M →
          x + (2 : ℝ) • h ∈ lipReachableSet τ f U K (3 * M) ∧
            minTime τ f U K (x + (2 : ℝ) • h) - 2 * minTime τ f U K (x + h) ≤ k * ‖h‖ ^ 2 := by
  have hM_pos : 0 < M := hf.M_pos
  have hL_pos : 0 < L := hf.L_pos
  have hKc : IsClosed K := hKcomp.isClosed
  have hdelay_3M : τ < μ / (2 * max M (3 * M) * L) := by
    rwa [max_eq_right (by linarith : M ≤ 3 * M), show 2 * (3 * M) * L = 6 * M * L by ring]
  obtain ⟨δ, hδ_pos, C, hC_pos, hcol⟩ :=
    exists_collar_minTime_bound hτ hf hKne hKcomp hP hdelay_3M
  obtain ⟨r, hr_pos, c, hc_pos, hdk⟩ := hasCollarSemiconcaveDist_iff.mp hKdist
  have hmδr_pos : 0 < min δ r := lt_min hδ_pos hr_pos
  have hfac_pos : 0 < 1 + 2 * M * C := by positivity
  let ρ : ℝ := min δ r / (4 * (1 + 2 * M * C))
  have hρ_pos : 0 < ρ := div_pos hmδr_pos (by positivity)
  have hρ_prod_lt : 2 * (1 + 2 * M * C) * ρ < min δ r := by
    have h4ne : 4 * (1 + 2 * M * C) ≠ 0 := by positivity
    have heq : 2 * (1 + 2 * M * C) * ρ = min δ r / 2 := by
      dsimp [ρ]; field_simp [h4ne]; ring
    linarith
  let k_bar : ℝ := 12 * L * C * (2 * M * C + 1) + 4 * c * (1 + 2 * M * C) ^ 2
  have hk_bar_pos : 0 < k_bar := by dsimp [k_bar]; positivity
  refine ⟨ρ, hρ_pos, C * k_bar, mul_pos hC_pos hk_bar_pos,
    fun x hx hx0_fr h hh_le hxh0_notMem hxh ↦ ?_⟩
  obtain ⟨⟨u₀, hu₀, _⟩, hx_lip⟩ := mem_lipReachableSet_iff.mp hx
  have hU : U.Nonempty := ⟨u₀ 0, hu₀.mem_of_nonneg le_rfl⟩
  obtain ⟨hxh_reach, hxh_lip⟩ := mem_lipReachableSet_iff.mp hxh
  have hx0_mem : evalAtZero x ∈ K := hKc.closure_eq ▸ hx0_fr.1
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr fun hh0 ↦
    hxh0_notMem (by rw [hh0, add_zero]; exact hx0_mem)
  have hx2h_lip : x + (2 : ℝ) • h ∈ lipHistorySet τ E (3 * M) := by
    have heq : x + (2 : ℝ) • h = (2 : ℝ) • (x + h) - x := by module
    have hsub := mem_lipHistorySet_sub (mem_lipHistorySet_smul 2 hxh_lip) hx_lip
    rwa [← heq, abs_of_nonneg two_pos.le, show 2 * M + M = 3 * M by ring] at hsub
  have h2ρ_lt_δ : 2 * ρ < δ := by
    have hle : 2 * ρ ≤ 2 * (1 + 2 * M * C) * ρ := by
      calc 2 * ρ = 2 * 1 * ρ := by ring
        _ ≤ 2 * (1 + 2 * M * C) * ρ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (by linarith [mul_pos hM_pos hC_pos] : (1 : ℝ) ≤ 1 + 2 * M * C) two_pos.le)
            hρ_pos.le
    exact (hle.trans_lt hρ_prod_lt).trans_le (min_le_left δ r)
  have hx2h_col : evalAtZero (x + (2 : ℝ) • h) ∈ targetCollar K δ := by
    rw [mem_targetCollar_iff]
    have hdist : dist (evalAtZero (x + (2 : ℝ) • h)) (evalAtZero x) ≤ 2 * ρ := by
      rw [dist_eq_norm, evalAtZero_add, add_sub_cancel_left, evalAtZero_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg two_pos.le]
      exact mul_le_mul_of_nonneg_left ((norm_evalAtZero_le h).trans hh_le) two_pos.le
    exact ((Metric.infDist_le_dist_of_mem hx0_mem).trans hdist).trans_lt h2ρ_lt_δ
  refine ⟨(hcol hU _ hx2h_lip hx2h_col).1, ?_⟩
  have hT_xh_le : minTime τ f U K (x + h) ≤ C * ‖h‖ := by
    have hdist_xh : Metric.infDist (evalAtZero (x + h)) K ≤ ‖h‖ := by
      calc Metric.infDist (evalAtZero (x + h)) K
          ≤ dist (evalAtZero (x + h)) (evalAtZero x) := Metric.infDist_le_dist_of_mem hx0_mem
        _ = ‖evalAtZero h‖ := by rw [dist_eq_norm, evalAtZero_add, add_sub_cancel_left]
        _ ≤ ‖h‖ := norm_evalAtZero_le h
    have hxh_col : evalAtZero (x + h) ∈ targetCollar K δ :=
      mem_targetCollar_iff.mpr (hdist_xh.trans_lt (by linarith))
    exact ((hcol hU _ (lipHistorySet_mono (by linarith : M ≤ 3 * M) hxh_lip) hxh_col).2).trans
      (mul_le_mul_of_nonneg_left hdist_xh hC_pos.le)
  suffices hmain : minTime τ f U K (x + (2 : ℝ) • h) ≤
      2 * minTime τ f U K (x + h) + C * k_bar * ‖h‖ ^ 2 by linarith
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let ε : ℝ := min (η / 2) (C * ‖h‖ / 2)
  have hCh_pos : 0 < C * ‖h‖ := mul_pos hC_pos hh_pos
  have hε_pos : 0 < ε := lt_min (half_pos hη) (half_pos hCh_pos)
  have h2ε_le_η : 2 * ε ≤ η := by linarith [min_le_left (η / 2) (C * ‖h‖ / 2)]
  have hε_lt_Ch : ε < C * ‖h‖ :=
    (min_le_right (η / 2) (C * ‖h‖ / 2)).trans_lt (half_lt_self hCh_pos)
  obtain ⟨u, hu, hfin, hθ_lt⟩ := exists_hittingTime_lt_minTime_add hxh_reach hε_pos
  let θ : ℝ := (hittingTime τ f K (x + h) u).toReal
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
  have hθ_lt_2Ch : θ < 2 * C * ‖h‖ := by linarith
  have hu_bar : IsAdmissibleControl U (fun t ↦ u (t / 2)) := by
    simpa [div_eq_inv_mul] using hu.comp_mul_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)
  have hy_tilde_fr : trajectory τ f (x + h) u θ ∈ frontier K :=
    trajectory_hittingTime_mem_frontier hτ hf hu hKc hfin fun hin ↦
      hxh0_notMem (interior_subset hin)
  have hcomb := norm_dilated_endpoint_second_diff_le (h := h) hτ hC_pos hθ0 hθ_lt_2Ch hf hu hx_lip
  have hy_tilde_dist : ‖trajectory τ f (x + h) u θ - evalAtZero x‖ ≤ (1 + 2 * M * C) * ‖h‖ := by
    have h1 := norm_trajectory_sub_evalAtZero_le (x := x + h) hτ hθ0 hf hu
    have h2 : ‖evalAtZero (x + h) - evalAtZero x‖ ≤ ‖h‖ := by
      rw [evalAtZero_add, add_sub_cancel_left]; exact norm_evalAtZero_le h
    have hMθ : M * θ ≤ 2 * M * C * ‖h‖ := by
      calc M * θ ≤ M * (2 * C * ‖h‖) := mul_le_mul_of_nonneg_left hθ_lt_2Ch.le hM_pos.le
        _ = 2 * M * C * ‖h‖ := by ring
    have htri := norm_sub_le_norm_sub_add_norm_sub (trajectory τ f (x + h) u θ)
      (evalAtZero (x + h)) (evalAtZero x)
    linarith
  have h2B_lt_mδr : 2 * ((1 + 2 * M * C) * ‖h‖) < min δ r := by
    have hle : 2 * ((1 + 2 * M * C) * ‖h‖) ≤ 2 * (1 + 2 * M * C) * ρ := by
      calc 2 * ((1 + 2 * M * C) * ‖h‖) = 2 * (1 + 2 * M * C) * ‖h‖ := by ring
        _ ≤ 2 * (1 + 2 * M * C) * ρ := mul_le_mul_of_nonneg_left hh_le (by positivity)
    exact hle.trans_lt hρ_prod_lt
  have hz₁_dist : Metric.infDist ((2 : ℝ) • trajectory τ f (x + h) u θ - evalAtZero x) K ≤
      4 * c * (1 + 2 * M * C) ^ 2 * ‖h‖ ^ 2 := by
    have hraw := infDist_two_smul_sub_le hr_pos hc_pos hdk hx0_mem hx0_fr.2
      (hKc.closure_eq ▸ hy_tilde_fr.1) hy_tilde_fr.2 hy_tilde_dist
      (h2B_lt_mδr.trans_le (min_le_right δ r))
    exact hraw.trans_eq (by ring)
  have hy_bar_dist :
      Metric.infDist (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ)) K ≤
        k_bar * ‖h‖ ^ 2 := by
    have htri := Metric.infDist_le_infDist_add_dist
      (x := trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ))
      (y := (2 : ℝ) • trajectory τ f (x + h) u θ - evalAtZero x) (s := K)
    have hdiff_eq : dist (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ))
        ((2 : ℝ) • trajectory τ f (x + h) u θ - evalAtZero x) =
        ‖trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ) + evalAtZero x -
          (2 : ℝ) • trajectory τ f (x + h) u θ‖ := by
      rw [dist_eq_norm]; congr 1; abel
    rw [hdiff_eq] at htri
    dsimp [k_bar]
    linarith
  have hy_bar_col :
      trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ) ∈ targetCollar K δ :=
    dilated_endpoint_mem_targetCollar hτ hθ0 hθ_lt_2Ch hf hu_bar hx0_mem
      (h2B_lt_mδr.trans_le (min_le_left δ r))
  let seg_bar := trajectorySegment τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ)
  have hseg_lip : seg_bar ∈ lipHistorySet τ E (3 * M) :=
    trajectorySegment_mem_lipHistorySet hτ (by positivity) hf hu_bar
      (by linarith : M ≤ 3 * M) hx2h_lip
  have hseg_eval : evalAtZero seg_bar =
      trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ) :=
    evalAtZero_trajectorySegment hτ (by positivity) hf hu_bar
  obtain ⟨hseg_reach, hseg_T⟩ := hcol hU seg_bar hseg_lip (hseg_eval.symm ▸ hy_bar_col)
  rw [hseg_eval] at hseg_T
  have hdpp := (minTime_le_add_minTime_trajectorySegment_of_mem hτ (by positivity : 0 ≤ 2 * θ)
    hf hKc hu_bar (mem_lipReachableSet_iff.mp hseg_reach).1).2
  have hCk :
      C * Metric.infDist (trajectory τ f (x + (2 : ℝ) • h) (fun t ↦ u (t / 2)) (2 * θ)) K ≤
        C * k_bar * ‖h‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hy_bar_dist hC_pos.le).trans_eq (by ring)
  linarith

/-- Interior-sphere specialization of the boundary-step quadratic minimum-time estimate: for any
nonempty compact target `K` satisfying `HasInteriorSphereCondition K R`, the boundary-step
quadratic bound holds under `τ < μ / (6 * M * L)`. -/
theorem exists_boundary_step_minTime_le_of_interiorSphere {τ M L μ σ R : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hsph : HasInteriorSphereCondition K R) (hdelay : τ < μ / (6 * M * L)) :
    ∃ ρ > 0, ∃ k > 0,
      ∀ x ∈ lipReachableSet τ f U K M,
        evalAtZero x ∈ frontier K →
        ∀ h : C(Set.Icc (-τ) 0, E),
          ‖h‖ ≤ ρ →
          evalAtZero (x + h) ∉ K →
          x + h ∈ lipReachableSet τ f U K M →
          x + (2 : ℝ) • h ∈ lipReachableSet τ f U K (3 * M) ∧
            minTime τ f U K (x + (2 : ℝ) • h) - 2 * minTime τ f U K (x + h) ≤ k * ‖h‖ ^ 2 :=
  exists_boundary_step_minTime_le hτ hf hKne hKcomp hP
    (hasCollarSemiconcaveDist_of_interiorSphere hKne hKcomp hsph) hdelay

end BoundaryStepLemma

/-! ### Semiconcavity of the Minimum-Time Functional -/

section MidpointFrontierHelpers

private lemma notMem_interior_of_forall_lt_notMem {E : Type*} [TopologicalSpace E]
    {τ θ t : ℝ} {K : Set E} {y : ℝ → E}
    (hτ : 0 ≤ τ) (hy_cont : ContinuousOn y (Set.Ici (-τ)))
    (hout : ∀ r ∈ Set.Ico 0 θ, y r ∉ K) (ht : t ∈ Set.Ioc 0 θ) :
    y t ∉ interior K := by
  intro hin
  have ht_pos : 0 < t := ht.1
  have hcw := hy_cont.continuousWithinAt (Set.mem_Ici.mpr (by linarith : -τ ≤ t))
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hcw (isOpen_interior.mem_nhds hin))
  let r : ℝ := max 0 (t - δ / 2)
  have hr_lt : r < t := max_lt ht_pos (by linarith)
  have hr_mem : r ∈ Metric.ball t δ ∩ Set.Ici (-τ) := by
    refine ⟨Metric.mem_ball.mpr ?_, Set.mem_Ici.mpr (by linarith [le_max_left 0 (t - δ / 2)])⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
    linarith [le_max_right 0 (t - δ / 2)]
  exact hout r ⟨le_max_left 0 _, hr_lt.trans_le ht.2⟩ (interior_subset (hball hr_mem))

private lemma exists_midpoint_hitting_frontier_time {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ θ : ℝ} {K : Set E} {y₁ y₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hθ : 0 < θ) (hKc : IsClosed K)
    (hy₁_cont : ContinuousOn y₁ (Set.Ici (-τ))) (hy₂_cont : ContinuousOn y₂ (Set.Ici (-τ)))
    (h0_out : (1 / 2 : ℝ) • (y₁ 0 + y₂ 0) ∉ K)
    (hθ_in : (1 / 2 : ℝ) • (y₁ θ + y₂ θ) ∈ K) :
    ∃ t_star ∈ Set.Ioc 0 θ,
      (1 / 2 : ℝ) • (y₁ t_star + y₂ t_star) ∈ K ∧
        (1 / 2 : ℝ) • (y₁ t_star + y₂ t_star) ∉ interior K := by
  let g_ext : ℝ → E := fun s ↦ (1 / 2 : ℝ) • (y₁ (max 0 s) + y₂ (max 0 s))
  have hg_cont : Continuous g_ext := by
    have hc₁ : Continuous fun s : ℝ ↦ y₁ (max 0 s) :=
      hy₁_cont.comp_continuous (continuous_const.max continuous_id)
        fun s ↦ Set.mem_Ici.mpr (by linarith [le_max_left (0 : ℝ) s])
    have hc₂ : Continuous fun s : ℝ ↦ y₂ (max 0 s) :=
      hy₂_cont.comp_continuous (continuous_const.max continuous_id)
        fun s ↦ Set.mem_Ici.mpr (by linarith [le_max_left (0 : ℝ) s])
    exact (hc₁.add hc₂).const_smul (1 / 2 : ℝ)
  let A : Set ℝ := Set.Icc 0 θ ∩ g_ext ⁻¹' K
  have hA_closed : IsClosed A := isClosed_Icc.inter (hKc.preimage hg_cont)
  have hθA : θ ∈ A := ⟨⟨hθ.le, le_rfl⟩,
    Set.mem_preimage.mpr (by dsimp [g_ext]; rwa [max_eq_right hθ.le])⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t_star : ℝ := sInf A
  have ht_mem : t_star ∈ A := hA_closed.csInf_mem ⟨θ, hθA⟩ hA_bdd
  have hg_eq : g_ext t_star = (1 / 2 : ℝ) • (y₁ t_star + y₂ t_star) := by
    dsimp [g_ext]; rw [max_eq_right ht_mem.1.1]
  have ht_K : (1 / 2 : ℝ) • (y₁ t_star + y₂ t_star) ∈ K := hg_eq ▸ ht_mem.2
  have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1.1 fun h0 ↦
    h0_out (h0 ▸ ht_K)
  refine ⟨t_star, ⟨ht_pos, ht_mem.1.2⟩, ht_K, fun hin ↦ ?_⟩
  rw [← hg_eq] at hin
  obtain ⟨δ_g, hδ_g, hball_g⟩ :=
    Metric.mem_nhds_iff.mp (hg_cont.continuousAt (isOpen_interior.mem_nhds hin))
  let r : ℝ := max 0 (t_star - δ_g / 2)
  have hr_lt : r < t_star := max_lt ht_pos (by linarith)
  have hr_ball : r ∈ Metric.ball t_star δ_g := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
    linarith [le_max_right 0 (t_star - δ_g / 2)]
  have hr_in : g_ext r ∈ K := interior_subset (Set.mem_preimage.mp (hball_g hr_ball))
  exact (csInf_le hA_bdd ⟨⟨le_max_left 0 _, hr_lt.le.trans ht_mem.1.2⟩, hr_in⟩).not_gt hr_lt

end MidpointFrontierHelpers

section SemiconcavityCaseHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

private lemma minTime_second_diff_early_hit {τ M L T₀ R_Q k₂ ρ_aux k₄ ρ_lip k₆ ε : ℝ}
    {f : E → F → E} {U : Set F} {K : Set E}
    {x h' : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hT₀ : 0 < T₀) (hf : IsBoundedLipschitzDynamics f U M L) (hKc : IsClosed K)
    (hu : IsAdmissibleControl U u) (hk₂ : 0 < k₂)
    (hmid : ∀ z₁ ∈ Metric.closedBall (0 : E) R_Q, ∀ z₂ ∈ Metric.closedBall (0 : E) R_Q,
      ∀ v ∈ U, ‖f z₁ v + f z₂ v - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) v‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2)
    (haux : ∀ w ∈ lipReachableSet τ f U K M, evalAtZero w ∈ frontier K →
      ∀ p : C(Set.Icc (-τ) 0, E), ‖p‖ ≤ ρ_aux → evalAtZero (w + p) ∉ K →
        w + p ∈ lipReachableSet τ f U K M →
        w + (2 : ℝ) • p ∈ lipReachableSet τ f U K (3 * M) ∧
          minTime τ f U K (w + (2 : ℝ) • p) - 2 * minTime τ f U K (w + p) ≤ k₄ * ‖p‖ ^ 2)
    (hk₄ : 0 < k₄) (hk₆ : 0 < k₆)
    (hlip : ∀ w₁ ∈ lipHistorySet τ E (3 * M), ∀ w₂ ∈ lipReachableSet τ f U K (3 * M),
      minTime τ f U K w₂ ≤ 2 * T₀ + k₄ * ρ_aux ^ 2 → ‖w₁ - w₂‖ < ρ_lip →
        w₁ ∈ lipReachableSet τ f U K (3 * M) ∧
          minTime τ f U K w₁ ≤ minTime τ f U K w₂ + k₆ * ‖w₁ - w₂‖)
    (hx_lip : x ∈ lipHistorySet τ E M) (hxm'_lip : x - h' ∈ lipHistorySet τ E M)
    (hxp'_lip : x + h' ∈ lipHistorySet τ E M) (hxm'0_notMem : evalAtZero (x - h') ∉ K)
    (hy_minus : ∀ s ∈ Set.Icc (-τ) T₀,
      trajectory τ f (x - h') u s ∈ Metric.closedBall 0 R_Q)
    (hy_plus : ∀ s ∈ Set.Icc (-τ) T₀,
      trajectory τ f (x + h') u s ∈ Metric.closedBall 0 R_Q)
    (hfin_x : hittingTime τ f K x u < ⊤)
    (hθ_lt : (hittingTime τ f K x u).toReal < minTime τ f U K x + ε)
    (hθ_le : (hittingTime τ f K x u).toReal ≤ T₀)
    (hk₁h_le : (1 + L * τ) * Real.exp (L * T₀) * ‖h'‖ ≤ ρ_aux)
    (hk₃h2_lt : 4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) *
      Real.exp (L * T₀) * ‖h'‖ ^ 2 < ρ_lip)
    (hhit_lt : hittingTime τ f K (x - h') u < ENNReal.ofReal (hittingTime τ f K x u).toReal) :
    minTime τ f U K (x + h') + minTime τ f U K (x - h') - 2 * minTime τ f U K x ≤
      (k₄ * ((1 + L * τ) * Real.exp (L * T₀)) ^ 2 +
        k₆ * (4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) *
          Real.exp (L * T₀))) * ‖h'‖ ^ 2 + 2 * ε := by
  have hL_pos : 0 < L := hf.L_pos
  let θ : ℝ := (hittingTime τ f K x u).toReal
  have hfin_1 : hittingTime τ f K (x - h') u < ⊤ := hhit_lt.trans ENNReal.ofReal_lt_top
  let t_star : ℝ := (hittingTime τ f K (x - h') u).toReal
  have ht0 : 0 ≤ t_star := ENNReal.toReal_nonneg
  have ht_lt : t_star < θ := ENNReal.toReal_lt_of_lt_ofReal hhit_lt
  have ht_Icc : t_star ∈ Set.Icc 0 T₀ := ⟨ht0, ht_lt.le.trans hθ_le⟩
  let x₁ := trajectorySegment τ f (x - h') u t_star
  let x₂ := trajectorySegment τ f (x + h') u t_star
  let x_bar := trajectorySegment τ f x u t_star
  have hT_xm' : minTime τ f U K (x - h') ≤ t_star := minTime_le_hittingTime_toReal hu hfin_1
  have hmem_shift : trajectory τ f x_bar (fun r ↦ u (t_star + r)) (θ - t_star) ∈ K := by
    rw [trajectory_shift hτ ht0 hf hu (by linarith : -τ ≤ θ - t_star), add_sub_cancel]
    exact trajectory_hittingTime_mem hτ hf hu hKc hfin_x
  have hT_xbar_le_diff : minTime τ f U K x_bar ≤ θ - t_star :=
    minTime_le_of_mem (hu.shift ht0) (sub_nonneg.mpr ht_lt.le) hmem_shift
  have hT_xbar_le_T₀ : minTime τ f U K x_bar ≤ T₀ := by
    have : θ ≤ T₀ := hθ_le
    linarith
  have ht_add_T_xbar_lt : t_star + minTime τ f U K x_bar < minTime τ f U K x + ε := by
    have : θ < minTime τ f U K x + ε := hθ_lt
    linarith
  have hx₁_reach : x₁ ∈ lipReachableSet τ f U K M :=
    ⟨(minTime_le_add_minTime_trajectorySegment_of_le_hittingTime hτ hf hKc hu hfin_1
        ⟨ht0, le_rfl⟩).1,
      trajectorySegment_mem_lipHistorySet hτ ht0 hf hu le_rfl hxm'_lip⟩
  have hx_bar_reach : x_bar ∈ lipReachableSet τ f U K M :=
    ⟨(minTime_le_add_minTime_trajectorySegment_of_le_hittingTime hτ hf hKc hu hfin_x
        ⟨ht0, ht_lt.le⟩).1,
      trajectorySegment_mem_lipHistorySet hτ ht0 hf hu le_rfl hx_lip⟩
  have hx₁_fr : evalAtZero x₁ ∈ frontier K := by
    rw [evalAtZero_trajectorySegment hτ ht0 hf hu]
    exact trajectory_hittingTime_mem_frontier hτ hf hu hKc hfin_1 fun hin ↦
      hxm'0_notMem (interior_subset hin)
  have hx_bar_notMem : evalAtZero (x₁ + (x_bar - x₁)) ∉ K := by
    rw [add_sub_cancel, evalAtZero_trajectorySegment hτ ht0 hf hu]
    exact trajectory_notMem_of_lt_hittingTime ht0 ht_lt
  have hdiff_xbar_x₁ : ‖x_bar - x₁‖ ≤ (1 + L * τ) * Real.exp (L * T₀) * ‖h'‖ := by
    have hgron := norm_trajectorySegment_sub_le hτ ht0 hf hu x (x - h')
    rw [sub_sub_cancel] at hgron
    have hexp : Real.exp (L * t_star) ≤ Real.exp (L * T₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_Icc.2 hL_pos.le)
    exact hgron.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg h'))
  obtain ⟨h2xbar_reach3, haux_ineq⟩ := haux x₁ hx₁_reach hx₁_fr (x_bar - x₁)
    (hdiff_xbar_x₁.trans hk₁h_le) hx_bar_notMem (by rwa [add_sub_cancel])
  have h2xbar_eq : x₁ + (2 : ℝ) • (x_bar - x₁) = (2 : ℝ) • x_bar - x₁ := by module
  rw [h2xbar_eq] at h2xbar_reach3
  rw [h2xbar_eq, add_sub_cancel] at haux_ineq
  have haux_sq_ρ : k₄ * ‖x_bar - x₁‖ ^ 2 ≤ k₄ * ρ_aux ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hdiff_xbar_x₁.trans hk₁h_le) 2) hk₄.le
  have h2xbar_T_cbar : minTime τ f U K ((2 : ℝ) • x_bar - x₁) ≤ 2 * T₀ + k₄ * ρ_aux ^ 2 := by
    linarith
  have hx₂_lip3 : x₂ ∈ lipHistorySet τ E (3 * M) :=
    lipHistorySet_mono (by have := hf.M_pos; linarith : M ≤ 3 * M)
      (trajectorySegment_mem_lipHistorySet hτ ht0 hf hu le_rfl hxp'_lip)
  have hx₂_sec : ‖x₂ - ((2 : ℝ) • x_bar - x₁)‖ ≤
      4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) *
        Real.exp (L * T₀) * ‖h'‖ ^ 2 := by
    have heq : x₂ - ((2 : ℝ) • x_bar - x₁) = x₁ + x₂ - 2 • x_bar := by
      rw [two_smul, two_smul]; abel
    rw [heq]
    exact norm_trajectorySegment_second_diff_le hτ hT₀.le hf hu hk₂.le hmid
      hy_minus hy_plus ht_Icc
  obtain ⟨hx₂_reach3, hlip_ineq⟩ := hlip x₂ hx₂_lip3 ((2 : ℝ) • x_bar - x₁) h2xbar_reach3
    h2xbar_T_cbar (hx₂_sec.trans_lt hk₃h2_lt)
  have hT_xp' : minTime τ f U K (x + h') ≤ t_star + minTime τ f U K x₂ :=
    (minTime_le_add_minTime_trajectorySegment_of_mem hτ ht0 hf hKc hu
      (mem_lipReachableSet_iff.mp hx₂_reach3).1).2
  have haux_sq : k₄ * ‖x_bar - x₁‖ ^ 2 ≤
      k₄ * ((1 + L * τ) * Real.exp (L * T₀)) ^ 2 * ‖h'‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hdiff_xbar_x₁ 2) hk₄.le).trans_eq (by ring)
  have hlip_sq : k₆ * ‖x₂ - ((2 : ℝ) • x_bar - x₁)‖ ≤
      k₆ * (4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) *
        Real.exp (L * T₀)) * ‖h'‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hx₂_sec hk₆.le).trans_eq (by ring)
  linarith

private lemma minTime_second_diff_collar_at_time {τ M L δ_col C_col r_dist c_dist k₁ k₃ θ t ε : ℝ}
    {f : E → F → E} {U : Set F} {K : Set E}
    {x h : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hKc : IsClosed K)
    (hU : U.Nonempty) (hu : IsAdmissibleControl U u)
    (hC_col : 0 < C_col) (hc_dist : 0 < c_dist)
    (hcol : U.Nonempty → ∀ w ∈ lipHistorySet τ E (3 * M), evalAtZero w ∈ targetCollar K δ_col →
      w ∈ lipReachableSet τ f U K (3 * M) ∧
        minTime τ f U K w ≤ C_col * Metric.infDist (evalAtZero w) K)
    (hdk : ∀ z₁ ∈ targetCollar K r_dist \ interior K,
      ∀ z₂ ∈ targetCollar K r_dist \ interior K,
        (1 / 2 : ℝ) • (z₁ + z₂) ∉ interior K →
          Metric.infDist z₁ K + Metric.infDist z₂ K -
            2 * Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K ≤ c_dist * ‖z₁ - z₂‖ ^ 2)
    (hxm_lip : x - h ∈ lipHistorySet τ E M) (hxp_lip : x + h ∈ lipHistorySet τ E M)
    (hθ_lt : θ < minTime τ f U K x + ε)
    (hout₁ : ∀ r ∈ Set.Ico 0 θ, trajectory τ f (x - h) u r ∉ K)
    (hout₂ : ∀ r ∈ Set.Ico 0 θ, trajectory τ f (x + h) u r ∉ K)
    (ht : t ∈ Set.Ioc 0 θ)
    (hy₁₂_diff : ‖trajectory τ f (x - h) u t - trajectory τ f (x + h) u t‖ ≤ 2 * k₁ * ‖h‖)
    (hmid_not_int :
      (1 / 2 : ℝ) • (trajectory τ f (x - h) u t + trajectory τ f (x + h) u t) ∉ interior K)
    (hmid_dist :
      2 * Metric.infDist
        ((1 / 2 : ℝ) • (trajectory τ f (x - h) u t + trajectory τ f (x + h) u t)) K ≤
          k₃ * ‖h‖ ^ 2)
    (hy₁_col_lt : Metric.infDist (trajectory τ f (x - h) u t) K < min δ_col r_dist)
    (hy₂_col_lt : Metric.infDist (trajectory τ f (x + h) u t) K < min δ_col r_dist) :
    minTime τ f U K (x + h) + minTime τ f U K (x - h) - 2 * minTime τ f U K x ≤
      C_col * (4 * c_dist * k₁ ^ 2 + k₃) * ‖h‖ ^ 2 + 2 * ε := by
  have ht0 : 0 ≤ t := ht.1.le
  have hy₁_not_int : trajectory τ f (x - h) u t ∉ interior K :=
    notMem_interior_of_forall_lt_notMem hτ (continuousOn_trajectory hτ hf hu) hout₁ ht
  have hy₂_not_int : trajectory τ f (x + h) u t ∉ interior K :=
    notMem_interior_of_forall_lt_notMem hτ (continuousOn_trajectory hτ hf hu) hout₂ ht
  have hdk_t := hdk (trajectory τ f (x - h) u t)
    ⟨mem_targetCollar_iff.mpr (hy₁_col_lt.trans_le (min_le_right _ _)), hy₁_not_int⟩
    (trajectory τ f (x + h) u t)
    ⟨mem_targetCollar_iff.mpr (hy₂_col_lt.trans_le (min_le_right _ _)), hy₂_not_int⟩
    hmid_not_int
  have hsq : c_dist * ‖trajectory τ f (x - h) u t - trajectory τ f (x + h) u t‖ ^ 2 ≤
      4 * c_dist * k₁ ^ 2 * ‖h‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy₁₂_diff 2) hc_dist.le).trans_eq
      (by ring)
  have hsum_dist :
      Metric.infDist (trajectory τ f (x - h) u t) K +
        Metric.infDist (trajectory τ f (x + h) u t) K ≤
          (4 * c_dist * k₁ ^ 2 + k₃) * ‖h‖ ^ 2 := by
    linarith
  let seg₁ := trajectorySegment τ f (x - h) u t
  let seg₂ := trajectorySegment τ f (x + h) u t
  have hM3 : M ≤ 3 * M := by have := hf.M_pos; linarith
  have hseg₁_eval : evalAtZero seg₁ = trajectory τ f (x - h) u t :=
    evalAtZero_trajectorySegment hτ ht0 hf hu
  have hseg₂_eval : evalAtZero seg₂ = trajectory τ f (x + h) u t :=
    evalAtZero_trajectorySegment hτ ht0 hf hu
  obtain ⟨hseg₁_reach, hseg₁_T⟩ := hcol hU seg₁
    (lipHistorySet_mono hM3 (trajectorySegment_mem_lipHistorySet hτ ht0 hf hu le_rfl hxm_lip))
    (mem_targetCollar_iff.mpr (hseg₁_eval ▸ hy₁_col_lt.trans_le (min_le_left _ _)))
  obtain ⟨hseg₂_reach, hseg₂_T⟩ := hcol hU seg₂
    (lipHistorySet_mono hM3 (trajectorySegment_mem_lipHistorySet hτ ht0 hf hu le_rfl hxp_lip))
    (mem_targetCollar_iff.mpr (hseg₂_eval ▸ hy₂_col_lt.trans_le (min_le_left _ _)))
  rw [hseg₁_eval] at hseg₁_T
  rw [hseg₂_eval] at hseg₂_T
  have hdpp₁ := (minTime_le_add_minTime_trajectorySegment_of_mem hτ ht0 hf hKc hu
    (mem_lipReachableSet_iff.mp hseg₁_reach).1).2
  have hdpp₂ := (minTime_le_add_minTime_trajectorySegment_of_mem hτ ht0 hf hKc hu
    (mem_lipReachableSet_iff.mp hseg₂_reach).1).2
  have hC_sum :
      C_col * (Metric.infDist (trajectory τ f (x - h) u t) K +
        Metric.infDist (trajectory τ f (x + h) u t) K) ≤
          C_col * (4 * c_dist * k₁ ^ 2 + k₃) * ‖h‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum_dist hC_col.le).trans_eq (by ring)
  linarith [ht.2]

private lemma trajectory_mem_closedBall_of_norm_le {τ M L B_Q T₀ s : ℝ} {f : E → F → E}
    {U : Set F} {w : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hT₀ : 0 < T₀) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (hw_norm : ‖w‖ ≤ B_Q) (hs : s ∈ Set.Icc (-τ) T₀) :
    trajectory τ f w u s ∈ Metric.closedBall 0 (B_Q + M * T₀) := by
  have hM_pos : 0 < M := hf.M_pos
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases le_or_gt s 0 with hs0 | hs_pos
  · have hm : s ∈ Set.Icc (-τ) 0 := ⟨hs.1, hs0⟩
    rw [trajectory_of_mem_Icc hτ hf hu hm]
    have h1 : ‖w ⟨s, hm⟩‖ ≤ B_Q := (ContinuousMap.norm_coe_le_norm w ⟨s, hm⟩).trans hw_norm
    have hMT : 0 ≤ M * T₀ := by positivity
    linarith
  · have h1 := norm_trajectory_sub_evalAtZero_le (x := w) hτ hs_pos.le hf hu
    have h2 : ‖evalAtZero w‖ ≤ B_Q := (norm_evalAtZero_le w).trans hw_norm
    have hMs : M * s ≤ M * T₀ := mul_le_mul_of_nonneg_left hs.2 hM_pos.le
    calc ‖trajectory τ f w u s‖
        = ‖(trajectory τ f w u s - evalAtZero w) + evalAtZero w‖ := by rw [sub_add_cancel]
      _ ≤ ‖trajectory τ f w u s - evalAtZero w‖ + ‖evalAtZero w‖ := norm_add_le _ _
      _ ≤ B_Q + M * T₀ := by linarith

private lemma minTime_second_diff_no_early_hit
    {τ M L T₀ R_Q k₂ δ_col C_col r_dist c_dist ε : ℝ}
    {f : E → F → E} {U : Set F} {K : Set E}
    {x h : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hT₀ : 0 < T₀) (hf : IsBoundedLipschitzDynamics f U M L) (hKc : IsClosed K)
    (hU : U.Nonempty) (hu : IsAdmissibleControl U u) (hk₂ : 0 < k₂)
    (hmid : ∀ z₁ ∈ Metric.closedBall (0 : E) R_Q, ∀ z₂ ∈ Metric.closedBall (0 : E) R_Q,
      ∀ v ∈ U, ‖f z₁ v + f z₂ v - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) v‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2)
    (hC_col : 0 < C_col) (hc_dist : 0 < c_dist)
    (hcol : U.Nonempty → ∀ w ∈ lipHistorySet τ E (3 * M), evalAtZero w ∈ targetCollar K δ_col →
      w ∈ lipReachableSet τ f U K (3 * M) ∧
        minTime τ f U K w ≤ C_col * Metric.infDist (evalAtZero w) K)
    (hdk : ∀ z₁ ∈ targetCollar K r_dist \ interior K,
      ∀ z₂ ∈ targetCollar K r_dist \ interior K,
        (1 / 2 : ℝ) • (z₁ + z₂) ∉ interior K →
          Metric.infDist z₁ K + Metric.infDist z₂ K -
            2 * Metric.infDist ((1 / 2 : ℝ) • (z₁ + z₂)) K ≤ c_dist * ‖z₁ - z₂‖ ^ 2)
    (hx0_notMem : evalAtZero x ∉ K)
    (hxm_lip : x - h ∈ lipHistorySet τ E M) (hxp_lip : x + h ∈ lipHistorySet τ E M)
    (hy_minus : ∀ s ∈ Set.Icc (-τ) T₀,
      trajectory τ f (x - h) u s ∈ Metric.closedBall 0 R_Q)
    (hy_plus : ∀ s ∈ Set.Icc (-τ) T₀,
      trajectory τ f (x + h) u s ∈ Metric.closedBall 0 R_Q)
    (hfin_x : hittingTime τ f K x u < ⊤)
    (hθ_lt : (hittingTime τ f K x u).toReal < minTime τ f U K x + ε)
    (hθ_le : (hittingTime τ f K x u).toReal ≤ T₀)
    (hk₁h_lt_mδr : (1 + L * τ) * Real.exp (L * T₀) * ‖h‖ < min δ_col r_dist)
    (hhit_m_ge : ENNReal.ofReal (hittingTime τ f K x u).toReal ≤ hittingTime τ f K (x - h) u)
    (hhit_p_ge : ENNReal.ofReal (hittingTime τ f K x u).toReal ≤ hittingTime τ f K (x + h) u) :
    minTime τ f U K (x + h) + minTime τ f U K (x - h) - 2 * minTime τ f U K x ≤
      C_col * (4 * c_dist * ((1 + L * τ) * Real.exp (L * T₀)) ^ 2 +
        4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) *
          Real.exp (L * T₀)) * ‖h‖ ^ 2 + 2 * ε := by
  have hL_pos : 0 < L := hf.L_pos
  let θ : ℝ := (hittingTime τ f K x u).toReal
  let k₁ : ℝ := (1 + L * τ) * Real.exp (L * T₀)
  let k₃ : ℝ := 4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) * Real.exp (L * T₀)
  have hy_mem : trajectory τ f x u θ ∈ K := trajectory_hittingTime_mem hτ hf hu hKc hfin_x
  have hθ_pos : 0 < θ := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦
    hx0_notMem (by rwa [← h0, trajectory_zero hτ hf hu] at hy_mem)
  have hout₁ : ∀ r ∈ Set.Ico 0 θ, trajectory τ f (x - h) u r ∉ K := fun r hr hmem ↦
    (hhit_m_ge.trans (hittingTime_le_ofReal hr.1 hmem)).not_gt
      ((ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr hr.2)
  have hout₂ : ∀ r ∈ Set.Ico 0 θ, trajectory τ f (x + h) u r ∉ K := fun r hr hmem ↦
    (hhit_p_ge.trans (hittingTime_le_ofReal hr.1 hmem)).not_gt
      ((ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr hr.2)
  have hy_sub : ∀ w : C(Set.Icc (-τ) 0, E), ‖w - x‖ = ‖h‖ →
      ∀ t ∈ Set.Icc 0 θ, ‖trajectory τ f w u t - trajectory τ f x u t‖ ≤ k₁ * ‖h‖ :=
    fun w hw_norm t ht ↦ by
      have hgron := norm_trajectory_sub_le hτ ht.1 hf hu w x
      rw [hw_norm] at hgron
      have hexp : Real.exp (L * t) ≤ Real.exp (L * T₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hθ_le) hL_pos.le)
      exact hgron.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg h))
  have hy₁_sub := hy_sub (x - h) (by rw [sub_sub_cancel_left, norm_neg])
  have hy₂_sub := hy_sub (x + h) (by rw [add_sub_cancel_left])
  have hy₁₂_diff_on : ∀ t ∈ Set.Icc 0 θ,
      ‖trajectory τ f (x - h) u t - trajectory τ f (x + h) u t‖ ≤ 2 * k₁ * ‖h‖ := fun t ht ↦ by
    calc ‖trajectory τ f (x - h) u t - trajectory τ f (x + h) u t‖
        ≤ ‖trajectory τ f (x - h) u t - trajectory τ f x u t‖ +
            ‖trajectory τ f x u t - trajectory τ f (x + h) u t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖trajectory τ f (x - h) u t - trajectory τ f x u t‖ +
            ‖trajectory τ f (x + h) u t - trajectory τ f x u t‖ := by
          rw [norm_sub_rev (trajectory τ f x u t)]
      _ ≤ k₁ * ‖h‖ + k₁ * ‖h‖ := add_le_add (hy₁_sub t ht) (hy₂_sub t ht)
      _ = 2 * k₁ * ‖h‖ := by ring
  by_cases hgθ :
      (1 / 2 : ℝ) • (trajectory τ f (x - h) u θ + trajectory τ f (x + h) u θ) ∈ K
  · have h0_out :
        (1 / 2 : ℝ) • (trajectory τ f (x - h) u 0 + trajectory τ f (x + h) u 0) ∉ K := by
      have heq0 : (1 / 2 : ℝ) • (trajectory τ f (x - h) u 0 + trajectory τ f (x + h) u 0) =
          evalAtZero x := by
        rw [trajectory_zero hτ hf hu, trajectory_zero hτ hf hu, evalAtZero_sub, evalAtZero_add]
        module
      rwa [heq0]
    obtain ⟨t_star, ht_star, hg_K, hg_not_int⟩ := exists_midpoint_hitting_frontier_time hτ hθ_pos
      hKc (continuousOn_trajectory hτ hf hu) (continuousOn_trajectory hτ hf hu) h0_out hgθ
    have hdiff_t := hy₁₂_diff_on t_star ⟨ht_star.1.le, ht_star.2⟩
    have hy₁_lt : Metric.infDist (trajectory τ f (x - h) u t_star) K < min δ_col r_dist := by
      have heq : trajectory τ f (x - h) u t_star -
          (1 / 2 : ℝ) • (trajectory τ f (x - h) u t_star + trajectory τ f (x + h) u t_star) =
          (1 / 2 : ℝ) • (trajectory τ f (x - h) u t_star - trajectory τ f (x + h) u t_star) := by
        module
      calc Metric.infDist (trajectory τ f (x - h) u t_star) K
          ≤ dist (trajectory τ f (x - h) u t_star)
              ((1 / 2 : ℝ) •
                (trajectory τ f (x - h) u t_star + trajectory τ f (x + h) u t_star)) :=
            Metric.infDist_le_dist_of_mem hg_K
        _ = (1 / 2 : ℝ) *
              ‖trajectory τ f (x - h) u t_star - trajectory τ f (x + h) u t_star‖ := by
            rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        _ ≤ k₁ * ‖h‖ := by linarith
        _ < min δ_col r_dist := hk₁h_lt_mδr
    have hy₂_lt : Metric.infDist (trajectory τ f (x + h) u t_star) K < min δ_col r_dist := by
      have heq : trajectory τ f (x + h) u t_star -
          (1 / 2 : ℝ) • (trajectory τ f (x - h) u t_star + trajectory τ f (x + h) u t_star) =
          (-1 / 2 : ℝ) • (trajectory τ f (x - h) u t_star - trajectory τ f (x + h) u t_star) := by
        module
      calc Metric.infDist (trajectory τ f (x + h) u t_star) K
          ≤ dist (trajectory τ f (x + h) u t_star)
              ((1 / 2 : ℝ) •
                (trajectory τ f (x - h) u t_star + trajectory τ f (x + h) u t_star)) :=
            Metric.infDist_le_dist_of_mem hg_K
        _ = (1 / 2 : ℝ) *
              ‖trajectory τ f (x - h) u t_star - trajectory τ f (x + h) u t_star‖ := by
            rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
              abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; ring
        _ ≤ k₁ * ‖h‖ := by linarith
        _ < min δ_col r_dist := hk₁h_lt_mδr
    exact minTime_second_diff_collar_at_time (k₃ := k₃) hτ hf hKc hU hu hC_col hc_dist
      hcol hdk hxm_lip hxp_lip hθ_lt hout₁ hout₂ ht_star hdiff_t hg_not_int
      (by rw [Metric.infDist_zero_of_mem hg_K, mul_zero]; positivity) hy₁_lt hy₂_lt
  · have hmid_dist :
        2 * Metric.infDist
          ((1 / 2 : ℝ) • (trajectory τ f (x - h) u θ + trajectory τ f (x + h) u θ)) K ≤
            k₃ * ‖h‖ ^ 2 := by
      have heq :
          (1 / 2 : ℝ) • (trajectory τ f (x - h) u θ + trajectory τ f (x + h) u θ) -
            trajectory τ f x u θ =
          (1 / 2 : ℝ) • (trajectory τ f (x - h) u θ + trajectory τ f (x + h) u θ -
            2 • trajectory τ f x u θ) := by rw [two_smul]; module
      have hsec := norm_trajectory_second_diff_le hτ hT₀.le hf hu hk₂.le hmid
        hy_minus hy_plus ⟨hθ_pos.le, hθ_le⟩
      calc 2 * Metric.infDist
              ((1 / 2 : ℝ) • (trajectory τ f (x - h) u θ + trajectory τ f (x + h) u θ)) K
          ≤ 2 * dist ((1 / 2 : ℝ) • (trajectory τ f (x - h) u θ + trajectory τ f (x + h) u θ))
              (trajectory τ f x u θ) :=
            mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy_mem) two_pos.le
        _ = ‖trajectory τ f (x - h) u θ + trajectory τ f (x + h) u θ -
              2 • trajectory τ f x u θ‖ := by
            rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            ring
        _ ≤ k₃ * ‖h‖ ^ 2 := hsec
    have hy₁_lt : Metric.infDist (trajectory τ f (x - h) u θ) K < min δ_col r_dist :=
      ((Metric.infDist_le_dist_of_mem hy_mem).trans
        ((dist_eq_norm _ _).trans_le (hy₁_sub θ ⟨hθ_pos.le, le_rfl⟩))).trans_lt hk₁h_lt_mδr
    have hy₂_lt : Metric.infDist (trajectory τ f (x + h) u θ) K < min δ_col r_dist :=
      ((Metric.infDist_le_dist_of_mem hy_mem).trans
        ((dist_eq_norm _ _).trans_le (hy₂_sub θ ⟨hθ_pos.le, le_rfl⟩))).trans_lt hk₁h_lt_mδr
    exact minTime_second_diff_collar_at_time hτ hf hKc hU hu hC_col hc_dist hcol hdk
      hxm_lip hxp_lip hθ_lt hout₁ hout₂ ⟨hθ_pos, le_rfl⟩
      (hy₁₂_diff_on θ ⟨hθ_pos.le, le_rfl⟩) (fun hin ↦ hgθ (interior_subset hin))
      hmid_dist hy₁_lt hy₂_lt

end SemiconcavityCaseHelpers

section SemiconcavityTheorem

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Semiconcavity of the minimum-time value functional: under bounded Lipschitz dynamics `f`,
local uniform $C^{1,1}$ state regularity `IsUniformlyC11InState f U`, nonempty compact target `K`,
Petrov condition `HasPetrovCondition f U K μ σ`, uniform collar distance semiconcavity
`HasCollarSemiconcaveDist K`, and delay bound `τ < μ / (6 * M * L)`, `minTime τ f U K` is
semiconcave on `{x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}`. -/
theorem isSemiconcaveOnSet_minTime {τ M L μ σ : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hf_c11 : IsUniformlyC11InState f U) (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hP : HasPetrovCondition f U K μ σ) (hKdist : HasCollarSemiconcaveDist K)
    (hdelay : τ < μ / (6 * M * L)) :
    IsSemiconcaveOnSet
      {x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}
      (minTime τ f U K) := by
  have hM_pos : 0 < M := hf.M_pos
  have hL_pos : 0 < L := hf.L_pos
  have hKc : IsClosed K := hKcomp.isClosed
  let S : Set C(Set.Icc (-τ) 0, E) := {x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}
  have hdelay_M : τ < μ / (2 * max M M * L) := by
    rw [max_self]
    exact hdelay.trans (div_lt_div_of_pos_left hP.mu_pos (by positivity)
      (by have : 0 < M * L := mul_pos hM_pos hL_pos; linarith))
  have hcont_S : ContinuousOn (minTime τ f U K) S :=
    (continuousOn_minTime hτ hM_pos hf hKne hKcomp hP hdelay_M).mono fun _ hx ↦ hx.1
  rw [isSemiconcaveOnSet_iff]
  refine ⟨hcont_S, fun Q _ hQcomp hQsub ↦ ?_⟩
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · exact ⟨1, one_pos, fun _ _ hx _ _ ↦ hx.elim⟩
  obtain ⟨x₀, hx₀Q⟩ := hQne
  obtain ⟨⟨⟨u₀, hu₀, _⟩, _⟩, _⟩ := hQsub (subset_closure hx₀Q)
  have hU : U.Nonempty := ⟨u₀ 0, hu₀.mem_of_nonneg le_rfl⟩
  obtain ⟨B₀, hB₀⟩ := hQcomp.isBounded.subset_closedBall 0
  let B_Q : ℝ := max B₀ 1
  have hQ_norm : ∀ w ∈ Q, ‖w‖ ≤ B_Q := fun w hw ↦ by
    have hcb := hB₀ (subset_closure hw)
    rw [Metric.mem_closedBall, dist_zero_right] at hcb
    exact hcb.trans (le_max_left B₀ 1)
  obtain ⟨T_b, hT_b⟩ :=
    (hQcomp.image_of_continuousOn (hcont_S.mono hQsub)).isBounded.subset_closedBall 0
  let T_max : ℝ := max T_b 1
  have hTmax_pos : 0 < T_max := lt_of_lt_of_le one_pos (le_max_right T_b 1)
  have hQ_Tmax : ∀ w ∈ Q, minTime τ f U K w ≤ T_max := fun w hw ↦ by
    have hcb := hT_b ⟨w, subset_closure hw, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hcb
    exact (le_abs_self _).trans (hcb.trans (le_max_left T_b 1))
  let T₀ : ℝ := T_max + 1
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
  let R_Q : ℝ := B_Q + M * T₀
  have hRQ_pos : 0 < R_Q := by
    have : 0 < B_Q := lt_of_lt_of_le one_pos (le_max_right B₀ 1)
    dsimp [R_Q]; positivity
  have htraj_ball : ∀ w ∈ Q, ∀ u, IsAdmissibleControl U u →
      ∀ s ∈ Set.Icc (-τ) T₀, trajectory τ f w u s ∈ Metric.closedBall 0 R_Q :=
    fun w hw _ hu _ hs ↦ trajectory_mem_closedBall_of_norm_le hτ hT₀_pos hf hu (hQ_norm w hw) hs
  obtain ⟨k₂, hk₂_pos, hk₂⟩ := hf_c11.exists_bound hRQ_pos
  let k₁ : ℝ := (1 + L * τ) * Real.exp (L * T₀)
  have hk₁_pos : 0 < k₁ := by dsimp [k₁]; positivity
  let k₃ : ℝ := 4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) * Real.exp (L * T₀)
  have hk₃_pos : 0 < k₃ := by dsimp [k₃]; positivity
  have hdelay_3M : τ < μ / (2 * max M (3 * M) * L) := by
    rwa [max_eq_right (by linarith : M ≤ 3 * M), show 2 * (3 * M) * L = 6 * M * L by ring]
  obtain ⟨δ_col, hδ_col, C_col, hC_col, hcol⟩ :=
    exists_collar_minTime_bound hτ hf hKne hKcomp hP hdelay_3M
  obtain ⟨r_dist, hr_dist, c_dist, hc_dist, hdk⟩ := hasCollarSemiconcaveDist_iff.mp hKdist
  obtain ⟨ρ_aux, hρ_aux, k₄, hk₄_pos, haux⟩ :=
    exists_boundary_step_minTime_le hτ hf hKne hKcomp hP hKdist hdelay
  obtain ⟨ρ_lip, hρ_lip, k₆, hk₆_pos, hlip⟩ :=
    exists_mem_lipReachableSet_and_minTime_le hτ hf hKne hKcomp hP hdelay_3M
      (by positivity : 0 ≤ 2 * T₀ + k₄ * ρ_aux ^ 2)
  have hmδr_pos : 0 < min δ_col r_dist := lt_min hδ_col hr_dist
  let η₀ : ℝ := min (min 1 (ρ_aux / k₁)) (min (min δ_col r_dist / k₁) (ρ_lip / k₃))
  have hη₀_pos : 0 < η₀ :=
    lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  let c_small : ℝ := max (k₄ * k₁ ^ 2 + k₆ * k₃) (C_col * (4 * c_dist * k₁ ^ 2 + k₃))
  have hc_small_pos : 0 < c_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let c_tot : ℝ := max (2 * T_max / η₀ ^ 2) c_small
  refine ⟨c_tot, lt_of_lt_of_le hc_small_pos (le_max_right _ _), fun x h hxQ hxpQ hxmQ ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg h) with hh_zero | hh_pos
  · rw [norm_eq_zero.mp hh_zero.symm, add_zero, sub_zero, norm_zero]; linarith
  rcases le_or_gt η₀ ‖h‖ with hh_ge | hh_lt
  · have hlarge : 2 * T_max ≤ (2 * T_max / η₀ ^ 2) * ‖h‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hη₀_pos 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη₀_pos.le hh_ge 2) (by positivity)
    have hmax : (2 * T_max / η₀ ^ 2) * ‖h‖ ^ 2 ≤ c_tot * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖h‖)
    linarith [hQ_Tmax (x + h) hxpQ, hQ_Tmax (x - h) hxmQ, minTime_nonneg (τ := τ) (f := f)
      (U := U) (K := K) x]
  have hh_lt1 : ‖h‖ < 1 := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hk₁h_le_ρaux : k₁ * ‖h‖ ≤ ρ_aux := by
    have hlt := (lt_div_iff₀ hk₁_pos).mp
      (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have hk₁h_lt_mδr : k₁ * ‖h‖ < min δ_col r_dist := by
    have hlt := (lt_div_iff₀ hk₁_pos).mp
      (hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hk₃h2_lt_ρlip : k₃ * ‖h‖ ^ 2 < ρ_lip := by
    have hlt := (lt_div_iff₀ hk₃_pos).mp
      (hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hsq_le : ‖h‖ ^ 2 ≤ ‖h‖ := by
      calc ‖h‖ ^ 2 = ‖h‖ * ‖h‖ := sq ‖h‖
        _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hh_lt1.le hh_pos.le
        _ = ‖h‖ := one_mul ‖h‖
    exact (mul_le_mul_of_nonneg_left hsq_le hk₃_pos.le).trans_lt (by linarith)
  obtain ⟨⟨hx_reach, hx_lip⟩, hx0_notMem⟩ := hQsub (subset_closure hxQ)
  obtain ⟨⟨_, hxm_lip⟩, hxm0_notMem⟩ := hQsub (subset_closure hxmQ)
  obtain ⟨⟨_, hxp_lip⟩, hxp0_notMem⟩ := hQsub (subset_closure hxpQ)
  suffices hsmall : minTime τ f U K (x + h) + minTime τ f U K (x - h) -
      2 * minTime τ f U K x ≤ c_small * ‖h‖ ^ 2 from
    hsmall.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖h‖))
  refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
  let ε : ℝ := min (ε' / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hε') one_pos
  have h2ε_le : 2 * ε ≤ ε' := by linarith [min_le_left (ε' / 2) 1]
  obtain ⟨u, hu, hfin_x, hθ_lt⟩ := exists_hittingTime_lt_minTime_add hx_reach hε_pos
  let θ : ℝ := (hittingTime τ f K x u).toReal
  have hθ_le_T₀ : θ ≤ T₀ := by
    have : ε ≤ 1 := min_le_right _ _
    dsimp [T₀]; linarith [hQ_Tmax x hxQ]
  rcases lt_or_ge (hittingTime τ f K (x - h) u) (ENNReal.ofReal θ) with hhit_m | hhit_m_ge
  · have hres := minTime_second_diff_early_hit hτ hT₀_pos hf hKc hu hk₂_pos hk₂ haux
      hk₄_pos hk₆_pos hlip hx_lip hxm_lip hxp_lip hxm0_notMem
      (htraj_ball (x - h) hxmQ u hu) (htraj_ball (x + h) hxpQ u hu)
      hfin_x hθ_lt hθ_le_T₀ hk₁h_le_ρaux hk₃h2_lt_ρlip hhit_m
    have hc_le : (k₄ * k₁ ^ 2 + k₆ * k₃) * ‖h‖ ^ 2 ≤ c_small * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖h‖)
    dsimp [k₁, k₃] at hc_le; linarith
  rcases lt_or_ge (hittingTime τ f K (x + h) u) (ENNReal.ofReal θ) with hhit_p | hhit_p_ge
  · have hsub_neg : x - (-h) = x + h := sub_neg_eq_add x h
    have hadd_neg : x + (-h) = x - h := (sub_eq_add_neg x h).symm
    have hres := minTime_second_diff_early_hit (h' := -h) hτ hT₀_pos hf hKc hu hk₂_pos hk₂ haux
      hk₄_pos hk₆_pos hlip hx_lip (hsub_neg.symm ▸ hxp_lip) (hadd_neg.symm ▸ hxm_lip)
      (hsub_neg.symm ▸ hxp0_notMem)
      (hsub_neg.symm ▸ htraj_ball (x + h) hxpQ u hu)
      (hadd_neg.symm ▸ htraj_ball (x - h) hxmQ u hu)
      hfin_x hθ_lt hθ_le_T₀ (by simpa [norm_neg] using hk₁h_le_ρaux)
      (by simpa [norm_neg] using hk₃h2_lt_ρlip) (hsub_neg.symm ▸ hhit_p)
    rw [hsub_neg, hadd_neg, norm_neg] at hres
    have hc_le : (k₄ * k₁ ^ 2 + k₆ * k₃) * ‖h‖ ^ 2 ≤ c_small * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖h‖)
    dsimp [k₁, k₃] at hc_le; linarith
  have hres := minTime_second_diff_no_early_hit hτ hT₀_pos hf hKc hU hu hk₂_pos hk₂
    hC_col hc_dist hcol hdk hx0_notMem hxm_lip hxp_lip
    (htraj_ball (x - h) hxmQ u hu) (htraj_ball (x + h) hxpQ u hu)
    hfin_x hθ_lt hθ_le_T₀ hk₁h_lt_mδr hhit_m_ge hhit_p_ge
  have hc_right : C_col * (4 * c_dist * k₁ ^ 2 + k₃) * ‖h‖ ^ 2 ≤ c_small * ‖h‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖h‖)
  dsimp [k₁, k₃] at hc_right; linarith

/-- Interior-sphere corollary for semiconcavity of `minTime`: for any nonempty compact target `K`
satisfying `HasInteriorSphereCondition K R`, `minTime τ f U K` is semiconcave on
`{x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}` under `τ < μ / (6 * M * L)`. -/
theorem isSemiconcaveOnSet_minTime_of_interiorSphere {τ M L μ σ R : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hf_c11 : IsUniformlyC11InState f U) (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hP : HasPetrovCondition f U K μ σ) (hsph : HasInteriorSphereCondition K R)
    (hdelay : τ < μ / (6 * M * L)) :
    IsSemiconcaveOnSet
      {x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}
      (minTime τ f U K) :=
  isSemiconcaveOnSet_minTime hτ hf hf_c11 hKne hKcomp hP
    (hasCollarSemiconcaveDist_of_interiorSphere hKne hKcomp hsph) hdelay

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Semiconcavity of `minTime` under hypothesis $(H_3)$ (`HasLocallyLipschitzFDerivInState f U`)
in a proper real inner product space: for any nonempty compact target `K` satisfying
`HasCollarSemiconcaveDist K`, `minTime τ f U K` is semiconcave on
`{x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}` under `τ < μ / (6 * M * L)`. -/
theorem isSemiconcaveOnSet_minTime_of_locallyLipschitz_fderiv [ProperSpace E]
    {τ M L μ σ : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hf_h3 : HasLocallyLipschitzFDerivInState f U) (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hP : HasPetrovCondition f U K μ σ) (hKdist : HasCollarSemiconcaveDist K)
    (hdelay : τ < μ / (6 * M * L)) :
    IsSemiconcaveOnSet
      {x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}
      (minTime τ f U K) :=
  isSemiconcaveOnSet_minTime hτ hf hf_h3.isUniformlyC11InState hKne hKcomp hP hKdist hdelay

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Interior-sphere corollary for semiconcavity of `minTime` under hypothesis $(H_3)$
(`HasLocallyLipschitzFDerivInState f U`) in a proper real inner product space: for any nonempty
compact target `K` satisfying `HasInteriorSphereCondition K R`, `minTime τ f U K` is semiconcave
on `{x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}` under `τ < μ / (6 * M * L)`. -/
theorem isSemiconcaveOnSet_minTime_of_interiorSphere_of_locallyLipschitz_fderiv [ProperSpace E]
    {τ M L μ σ R : ℝ} {f : E → F → E} {U : Set F} {K : Set E} (hτ : 0 ≤ τ)
    (hf : IsBoundedLipschitzDynamics f U M L)
    (hf_h3 : HasLocallyLipschitzFDerivInState f U) (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hP : HasPetrovCondition f U K μ σ) (hsph : HasInteriorSphereCondition K R)
    (hdelay : τ < μ / (6 * M * L)) :
    IsSemiconcaveOnSet
      {x ∈ lipReachableSet τ f U K M | evalAtZero x ∉ K}
      (minTime τ f U K) :=
  isSemiconcaveOnSet_minTime_of_interiorSphere hτ hf hf_h3.isUniformlyC11InState hKne hKcomp hP
    hsph hdelay

end SemiconcavityTheorem

section TargetSemiconcavity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- On `{x ∈ lipReachableSet τ f U K M | evalAtZero x ∈ K}`, `minTime τ f U K` vanishes identically
and is therefore semiconcave whenever `0 ≤ τ` and `IsBoundedLipschitzDynamics f U M L` hold. -/
theorem isSemiconcaveOnSet_minTime_on_target {τ M L : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) :
    IsSemiconcaveOnSet
      {x ∈ lipReachableSet τ f U K M | evalAtZero x ∈ K}
      (minTime τ f U K) := by
  let S_in : Set C(Set.Icc (-τ) 0, E) := {x ∈ lipReachableSet τ f U K M | evalAtZero x ∈ K}
  have hzero : ∀ x ∈ S_in, minTime τ f U K x = 0 := fun x hx ↦ by
    obtain ⟨⟨⟨u, hu, _⟩, _⟩, hx0⟩ := hx
    exact minTime_eq_zero_of_evalAtZero_mem hτ hf ⟨u 0, hu.mem_of_nonneg le_rfl⟩ hx0
  rw [isSemiconcaveOnSet_iff]
  refine ⟨continuousOn_const.congr fun x hx ↦ hzero x hx, fun Q _ _ hQsub ↦ ?_⟩
  refine ⟨1, one_pos, fun x h hxQ hxpQ hxmQ ↦ ?_⟩
  rw [hzero (x + h) (hQsub (subset_closure hxpQ)),
    hzero (x - h) (hQsub (subset_closure hxmQ)),
    hzero x (hQsub (subset_closure hxQ))]
  have hpos : 0 ≤ 1 * ‖h‖ ^ 2 := by positivity
  linarith

end TargetSemiconcavity

section ClosedBallSemiconcavity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Closed-ball target corollary in a proper real inner product space: for any closed ball
`Metric.closedBall z₀ R` of positive radius `R > 0`, `minTime τ f U (Metric.closedBall z₀ R)` is
semiconcave on
`{x ∈ lipReachableSet τ f U (Metric.closedBall z₀ R) M | evalAtZero x ∉ Metric.closedBall z₀ R}`
whenever `0 ≤ τ`, `IsBoundedLipschitzDynamics f U M L`, `IsUniformlyC11InState f U`,
`HasPetrovCondition f U (Metric.closedBall z₀ R) μ σ`, and `τ < μ / (6 * M * L)` hold. -/
theorem isSemiconcaveOnSet_minTime_closedBall {τ M L μ σ R : ℝ} {z₀ : E} {f : E → F → E}
    {U : Set F} (hτ : 0 ≤ τ) (hR : 0 < R) (hf : IsBoundedLipschitzDynamics f U M L)
    (hf_c11 : IsUniformlyC11InState f U)
    (hP : HasPetrovCondition f U (Metric.closedBall z₀ R) μ σ)
    (hdelay : τ < μ / (6 * M * L)) :
    IsSemiconcaveOnSet
      {x ∈ lipReachableSet τ f U (Metric.closedBall z₀ R) M |
        evalAtZero x ∉ Metric.closedBall z₀ R}
      (minTime τ f U (Metric.closedBall z₀ R)) :=
  isSemiconcaveOnSet_minTime hτ hf hf_c11 (Metric.nonempty_closedBall.mpr hR.le)
    (isCompact_closedBall z₀ R) hP (hasCollarSemiconcaveDist_closedBall z₀ hR) hdelay

/-- Closed-ball target corollary under hypothesis $(H_3)$ (`HasLocallyLipschitzFDerivInState f U`)
in a proper real inner product space: for any closed ball `Metric.closedBall z₀ R` of positive
radius `R > 0`, `minTime τ f U (Metric.closedBall z₀ R)` is semiconcave on
`{x ∈ lipReachableSet τ f U (Metric.closedBall z₀ R) M | evalAtZero x ∉ Metric.closedBall z₀ R}`
whenever `0 ≤ τ`, `IsBoundedLipschitzDynamics f U M L`, `HasLocallyLipschitzFDerivInState f U`,
`HasPetrovCondition f U (Metric.closedBall z₀ R) μ σ`, and `τ < μ / (6 * M * L)` hold. -/
theorem isSemiconcaveOnSet_minTime_closedBall_of_locallyLipschitz_fderiv {τ M L μ σ R : ℝ}
    {z₀ : E} {f : E → F → E} {U : Set F} (hτ : 0 ≤ τ) (hR : 0 < R)
    (hf : IsBoundedLipschitzDynamics f U M L) (hf_h3 : HasLocallyLipschitzFDerivInState f U)
    (hP : HasPetrovCondition f U (Metric.closedBall z₀ R) μ σ)
    (hdelay : τ < μ / (6 * M * L)) :
    IsSemiconcaveOnSet
      {x ∈ lipReachableSet τ f U (Metric.closedBall z₀ R) M |
        evalAtZero x ∉ Metric.closedBall z₀ R}
      (minTime τ f U (Metric.closedBall z₀ R)) :=
  isSemiconcaveOnSet_minTime_closedBall hτ hR hf hf_h3.isUniformlyC11InState hP hdelay

end ClosedBallSemiconcavity

/-! ### Two-Dimensional Nonlinear State-Dependent Instantiation -/

section DampedControlInstantiation

/-- For any delay `0 ≤ τ < 1 / 3`, the `3`-Lipschitz reachable set of the two-dimensional
nonlinear state-dependent system `dampedControlDynamics` with control ball `Metric.closedBall 0 2`
and target ball `Metric.closedBall 0 1` is open in `lipHistorySet τ (EuclideanSpace ℝ (Fin 2)) 3`,
and `minTime` is locally Lipschitz continuous on it. -/
theorem isOpen_and_locallyLipschitzOn_minTime_dampedControlDynamics {τ : ℝ} (hτ : 0 ≤ τ)
    (hdelay : τ < 1 / 3) :
    IsOpen
        ((Subtype.val :
          lipHistorySet τ (EuclideanSpace ℝ (Fin 2)) 3 →
            C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin 2))) ⁻¹'
          lipReachableSet τ dampedControlDynamics (Metric.closedBall 0 2)
            (Metric.closedBall 0 1) 3) ∧
      LocallyLipschitzOn
        (lipReachableSet τ dampedControlDynamics (Metric.closedBall 0 2)
          (Metric.closedBall 0 1) 3)
        (minTime τ dampedControlDynamics (Metric.closedBall 0 2) (Metric.closedBall 0 1)) :=
  isOpen_and_locallyLipschitzOn_minTime hτ (by norm_num)
    isBoundedLipschitzDynamics_dampedControlDynamics
    (Metric.nonempty_closedBall.mpr zero_le_one)
    (isCompact_closedBall 0 1)
    hasPetrovCondition_dampedControlDynamics
    (by rw [max_self]; linarith)

/-- For any delay `0 ≤ τ < 1 / 9`, the minimum-time functional of the two-dimensional nonlinear
state-dependent system `dampedControlDynamics` with control ball `Metric.closedBall 0 2` and target
ball `Metric.closedBall 0 1` is semiconcave on its exterior `3`-Lipschitz reachable domain. -/
theorem isSemiconcaveOnSet_minTime_dampedControlDynamics {τ : ℝ} (hτ : 0 ≤ τ)
    (hdelay : τ < 1 / 9) :
    IsSemiconcaveOnSet
      {x ∈ lipReachableSet τ dampedControlDynamics
        (Metric.closedBall 0 2) (Metric.closedBall 0 1) 3 |
        evalAtZero x ∉ Metric.closedBall 0 1}
      (minTime τ dampedControlDynamics (Metric.closedBall 0 2) (Metric.closedBall 0 1)) :=
  isSemiconcaveOnSet_minTime_closedBall_of_locallyLipschitz_fderiv hτ one_pos
    isBoundedLipschitzDynamics_dampedControlDynamics
    hasLocallyLipschitzFDerivInState_dampedControlDynamics
    hasPetrovCondition_dampedControlDynamics
    (by linarith)

/-- At positive delay `τ = 1 / 18` (`0 < 1 / 18 < 1 / 9`), the semiconcavity domain of
`dampedControlDynamics` contains a genuinely non-constant initial history `x₀` with strictly
positive minimum hitting time. -/
theorem exists_nonconst_mem_semiconcavity_domain_dampedControlDynamics :
    ∃ x₀ : C(Set.Icc (-(1 / 18 : ℝ)) 0, EuclideanSpace ℝ (Fin 2)),
      (∀ z, x₀ ≠ constHistory (1 / 18) z) ∧
      x₀ ∈ {x ∈ lipReachableSet (1 / 18) dampedControlDynamics
        (Metric.closedBall 0 2) (Metric.closedBall 0 1) 3 |
        evalAtZero x ∉ Metric.closedBall 0 1} ∧
      0 < minTime (1 / 18) dampedControlDynamics
        (Metric.closedBall 0 2) (Metric.closedBall 0 1) x₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let x₀ : C(Set.Icc (-(1 / 18 : ℝ)) 0, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun s ↦ ((3 / 2 : ℝ) + s.1) • e₀,
      (continuous_const.add continuous_subtype_val).smul continuous_const⟩
  have hτ : (0 : ℝ) ≤ 1 / 18 := by norm_num
  have hf := isBoundedLipschitzDynamics_dampedControlDynamics
  have hnonconst : ∀ z, x₀ ≠ constHistory (1 / 18) z := by
    intro z hz
    let s₁ : Set.Icc (-(1 / 18 : ℝ)) 0 := ⟨-(1 / 18 : ℝ), by norm_num⟩
    let s₂ : Set.Icc (-(1 / 18 : ℝ)) 0 := ⟨0, by norm_num⟩
    have h1 : (x₀ s₁) 0 = z 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (DFunLike.congr_fun hz s₁)
    have h2 : (x₀ s₂) 0 = z 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (DFunLike.congr_fun hz s₂)
    have hs₁_val : (x₀ s₁) 0 = 26 / 18 := by
      change (((3 / 2 : ℝ) + (-(1 / 18 : ℝ))) • e₀) 0 = 26 / 18
      simp [e₀]; norm_num
    have hs₂_val : (x₀ s₂) 0 = 3 / 2 := by
      change (((3 / 2 : ℝ) + (0 : ℝ)) • e₀) 0 = 3 / 2
      simp [e₀]
    linarith
  have hx₀_zero : evalAtZero x₀ = (3 / 2 : ℝ) • e₀ := by
    rw [evalAtZero_of_nonneg hτ]
    change ((3 / 2 : ℝ) + (0 : ℝ)) • e₀ = (3 / 2 : ℝ) • e₀
    rw [add_zero]
  have hout : evalAtZero x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [hx₀_zero, Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm, Real.norm_eq_abs]
    norm_num
  have hlip : x₀ ∈ lipHistorySet (1 / 18) (EuclideanSpace ℝ (Fin 2)) 3 := by
    rw [mem_lipHistorySet_iff]
    intro s t
    have hdiff : x₀ s - x₀ t = (s.1 - t.1) • e₀ := by
      change ((3 / 2 : ℝ) + s.1) • e₀ - ((3 / 2 : ℝ) + t.1) • e₀ = (s.1 - t.1) • e₀
      module
    rw [hdiff, norm_smul, he₀_norm, Real.norm_eq_abs, mul_one]
    linarith [abs_nonneg (s.1 - t.1)]
  let u₀ : EuclideanSpace ℝ (Fin 2) := (-2 : ℝ) • e₀
  have hu₀ : u₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm, Real.norm_eq_abs]
    norm_num
  have hu : IsAdmissibleControl (Metric.closedBall 0 2) (fun _ ↦ u₀) :=
    isAdmissibleControl_const hu₀
  have hy_half_mem :
      trajectory (1 / 18) dampedControlDynamics x₀ (fun _ ↦ u₀) (1 / 2) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    have hy := isDelayedTrajectory_trajectory hτ hf hu (x := x₀)
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hy_eq :
        trajectory (1 / 18) dampedControlDynamics x₀ (fun _ ↦ u₀) (1 / 2) -
          (evalAtZero x₀ + (1 / 2 : ℝ) • u₀) =
        ∫ s in (0 : ℝ)..(1 / 2),
          (dampedControlDynamics
            (trajectory (1 / 18) dampedControlDynamics x₀ (fun _ ↦ u₀) (s - 1 / 18)) u₀ - u₀) := by
      have hconst : ∫ _ in (0 : ℝ)..(1 / 2), u₀ = (1 / 2 : ℝ) • u₀ := by simp
      rw [intervalIntegral.integral_sub (hy.intervalIntegrable hhalf) intervalIntegrable_const,
        hconst, hy.eq_integral hhalf, hy.eval_zero hτ]
      abel
    have hdamp_le : ∀ z : EuclideanSpace ℝ (Fin 2),
        ‖dampedControlDynamics z u₀ - u₀‖ ≤ 1 / 8 := fun z ↦ by
      have hden : 0 < 4 * (1 + ‖z‖ ^ 2) := by positivity
      rw [dampedControlDynamics_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hden), one_div_mul_eq_div, div_le_iff₀ hden]
      nlinarith [sq_nonneg (1 - ‖z‖)]
    have hint_le :
        ‖trajectory (1 / 18) dampedControlDynamics x₀ (fun _ ↦ u₀) (1 / 2) -
            (evalAtZero x₀ + (1 / 2 : ℝ) • u₀)‖ ≤ 1 / 16 := by
      rw [hy_eq]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hdamp_le _).trans ?_
      norm_num
    have hbase_norm : ‖evalAtZero x₀ + (1 / 2 : ℝ) • u₀‖ = 1 / 2 := by
      have hbase : evalAtZero x₀ + (1 / 2 : ℝ) • u₀ = (1 / 2 : ℝ) • e₀ := by
        rw [hx₀_zero]; dsimp [u₀]; module
      rw [hbase, norm_smul, he₀_norm, Real.norm_eq_abs]
      norm_num
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖trajectory (1 / 18) dampedControlDynamics x₀ (fun _ ↦ u₀) (1 / 2)‖
        = ‖(trajectory (1 / 18) dampedControlDynamics x₀ (fun _ ↦ u₀) (1 / 2) -
              (evalAtZero x₀ + (1 / 2 : ℝ) • u₀)) +
            (evalAtZero x₀ + (1 / 2 : ℝ) • u₀)‖ := by rw [sub_add_cancel]
      _ ≤ ‖trajectory (1 / 18) dampedControlDynamics x₀ (fun _ ↦ u₀) (1 / 2) -
              (evalAtZero x₀ + (1 / 2 : ℝ) • u₀)‖ +
            ‖evalAtZero x₀ + (1 / 2 : ℝ) • u₀‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have hreach : x₀ ∈
      reachableSet (1 / 18) dampedControlDynamics (Metric.closedBall 0 2) (Metric.closedBall 0 1) :=
    ⟨fun _ ↦ u₀, hu,
      (hittingTime_le_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2) hy_half_mem).trans_lt
        ENNReal.ofReal_lt_top⟩
  have hmin_pos : 0 < minTime (1 / 18) dampedControlDynamics
      (Metric.closedBall 0 2) (Metric.closedBall 0 1) x₀ := by
    have hd_pos := infDist_pos_of_notMem Metric.isClosed_closedBall
      (Metric.nonempty_closedBall.mpr zero_le_one) hout
    have hspeed := div_infDist_le_minTime hτ hf hreach
    linarith [div_pos hd_pos (by norm_num : (0 : ℝ) < 3)]
  exact ⟨x₀, hnonconst, ⟨⟨hreach, hlip⟩, hout⟩, hmin_pos⟩

end DampedControlInstantiation

end Papers.arxiv_2304_13569
