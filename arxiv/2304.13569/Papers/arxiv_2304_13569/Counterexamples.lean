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
public import Papers.arxiv_2304_13569.TargetGeometry
public import Papers.arxiv_2304_13569.DynamicProgramming

import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Exact Minimum-Time Formulas, Counterexamples, and Domain Sharpness

Closed-form minimum-time evaluations and concrete one-dimensional counterexamples clarifying the
collar-semiconcavity, state-regularity, and exterior-domain hypotheses in Section 4 of
`arXiv:2304.13569v2`.

## Main declarations

- **Exact minimum time under unit-ball control-only dynamics, counterexamples, and non-vacuity**:
  - `Papers.arxiv_2304_13569.mem_reachableSet_snd_unitBall`,
    `Papers.arxiv_2304_13569.minTime_snd_unitBall_eq_infDist`.
  - `Papers.arxiv_2304_13569.not_auxlem_accumulatingTarget`,
    `Papers.arxiv_2304_13569.counterexample_auxlem_accumulatingTarget`,
    `Papers.arxiv_2304_13569.not_boundary_step_accumulatingTarget`,
    `Papers.arxiv_2304_13569.counterexample_boundary_step_exact_accumulatingTarget`,
    `Papers.arxiv_2304_13569.nonvacuity_boundary_step_accumulatingTarget`.
- **Exact minimum time for `kinkDynamics` and one-sided scalar $(H_3)$ sharpness witness**:
  - `Papers.arxiv_2304_13569.constHistory_mem_lipReachableSet_kinkDynamics`,
    `Papers.arxiv_2304_13569.minTime_kinkDynamics_constHistory`.
  - `Papers.arxiv_2304_13569.not_isSemiconcaveOnSet_minTime_kinkDynamics`,
    `Papers.arxiv_2304_13569.counterexample_semiconcavity_scalar_H3`.
- **Sharpness of excluding target-evaluating histories**:
  - `Papers.arxiv_2304_13569.not_isSemiconcaveOnSet_minTime_full_lipReachableSet`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.13569v2`):

- Section 2.1: exact evaluation of reachable sets and the minimum-time
  functional $T(x)$ (`Papers.arxiv_2304_13569.mem_reachableSet_snd_unitBall`,
  `Papers.arxiv_2304_13569.minTime_snd_unitBall_eq_infDist`,
  `Papers.arxiv_2304_13569.constHistory_mem_lipReachableSet_kinkDynamics`,
  `Papers.arxiv_2304_13569.minTime_kinkDynamics_constHistory`).
- Section 4, Lemma 4.2 (`\label{auxlem}`, `main.tex:582-585`):
  boundary-step counterexamples under exterior distance semiconcavity and $(H_1)$–$(H_4)$,
  including under the exact six local hypotheses $x(0) \in \partial\mathcal{K}$,
  $\lVert h \rVert_\infty \le \rho$, $(x + h)(0) \notin \mathcal{K}$, $x, x + h \in \mathcal{R}_M$,
  and $x + 2h \in \mathcal{R}$, together with a non-vacuity witness with $h \neq 0$
  (`Papers.arxiv_2304_13569.not_auxlem_accumulatingTarget`,
  `Papers.arxiv_2304_13569.counterexample_auxlem_accumulatingTarget`,
  `Papers.arxiv_2304_13569.not_boundary_step_accumulatingTarget`,
  `Papers.arxiv_2304_13569.counterexample_boundary_step_exact_accumulatingTarget`,
  `Papers.arxiv_2304_13569.nonvacuity_boundary_step_accumulatingTarget`).
- Section 4, Theorem 4.1 (`\label{semiconcavitythm}`, `(H_3)` at `main.tex:141`):
  sharpness witness showing why $(H_3)$
  (`Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState`) cannot be weakened to one-sided
  scalar state semiconcavity
  (`Papers.arxiv_2304_13569.not_isSemiconcaveOnSet_minTime_kinkDynamics`,
  `Papers.arxiv_2304_13569.counterexample_semiconcavity_scalar_H3`) and failure of
  semiconcavity on the unpunctured Lipschitz reachable set $\mathcal{R}_M$
  (`Papers.arxiv_2304_13569.not_isSemiconcaveOnSet_minTime_full_lipReachableSet`).

## Formalization Notes

In `arXiv:2304.13569v2`, Section 4 states Theorem 4.1 and Lemma 4.2
(`\label{auxlem}`, `main.tex:582-585`) under exterior subset semiconcavity of $d_{\mathcal{K}}$ on
$\mathbb{R}^n \setminus \mathring{\mathcal{K}}$ (`\eqref{neccond}`), inferring the uniform collar
midpoint inequality `\label{dk}` from `\eqref{neccond}` and compactness of $\mathcal{K}$. Here:

1. `Papers.arxiv_2304_13569.counterexample_boundary_step_exact_accumulatingTarget` and
   `Papers.arxiv_2304_13569.counterexample_auxlem_accumulatingTarget` verify all standing
   hypotheses of `arXiv:2304.13569v2`—namely $0 < \tau < \mu / (6ML)$ ($\tau = 1 / 12$, $M = 1$,
   $L = 1$, $\mu = 1$, $\sigma = 1$), $(H_1)$
   (`Papers.arxiv_2304_13569.IsBoundedLipschitzDynamics`), $(H_2)$ (nonempty compact $U$ and
   $\mathcal{K}$ = `Papers.arxiv_2304_13569.accumulatingTarget`), $(H_3)$
   (`Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState`, together with
   `Papers.arxiv_2304_13569.IsUniformlyC11InState`), $(H_4)$
   (`Papers.arxiv_2304_13569.HasPetrovCondition`), and `\eqref{neccond}`
   (`Papers.arxiv_2304_13569.IsSemiconcaveOnSet` for $d_{\mathcal{K}}$ on
   $(\mathring{\mathcal{K}})^c$)—while refuting Lemma 4.2 (`\label{auxlem}`, `main.tex:582-585`)
   near $0 \in \partial\mathcal{K}$, and
   `Papers.arxiv_2304_13569.nonvacuity_boundary_step_accumulatingTarget` confirms non-vacuity of
   all standing hypotheses together with all six local conditions and $h \neq 0$ for every
   $\rho > 0$.
2. `Papers.arxiv_2304_13569.counterexample_semiconcavity_scalar_H3` provides a sharpness result
   showing why `arXiv:2304.13569v2`'s revision of $(H_3)$ (`main.tex:141`) to
   `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState` ($C^{1,1}_{\mathrm{loc}}$ in state)
   cannot be weakened back to one-sided scalar semiconcavity
   (`Papers.arxiv_2304_13569.IsUniformlyScalarSemiconcaveInState`), since
   `Papers.arxiv_2304_13569.kinkDynamics` toward $[1, 3] \subset \mathbb{R}^1$ at $\tau = 2 / 5$
   satisfies $(H_1)$, $(H_2)$, $(H_4)$, the interior sphere condition,
   `\eqref{neccond}`, and one-sided scalar state semiconcavity while $T$ fails to be semiconcave on
   $\{x \in \mathcal{R}_M : x(0) \notin \mathcal{K}\}$.
3. `Papers.arxiv_2304_13569.not_isSemiconcaveOnSet_minTime_full_lipReachableSet` confirms domain
   sharpness of restricting Theorem 4.1 to
   $\mathcal{R}_M \setminus \mathcal{R}_M^{\mathcal{K}} = \{x \in \mathcal{R}_M : x(0) \notin
   \mathcal{K}\}$, showing that even for smooth control-only dynamics and a closed-ball target, $T$
   is never semiconcave on the full set $\mathcal{R}_M$ for any $\tau \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2304_13569

/-! ### Private Helpers on One-Dimensional Coordinates and Constant-History Segments -/

section Helpers

private lemma euclidean1_eq_smul_single (z : EuclideanSpace ℝ (Fin 1)) :
    z = (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; rw [Fin.eq_zero i]; simp

private lemma smul_single_one_apply (a : ℝ) :
    (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = a := by simp

private lemma euclidean1_norm_single_one :
    ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0

private lemma euclidean1_norm_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  conv_lhs => rw [euclidean1_eq_smul_single z]
  rw [norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs, mul_one]

private lemma euclidean1_dist_eq_abs (z w : EuclideanSpace ℝ (Fin 1)) :
    dist z w = |z 0 - w 0| := by
  rw [dist_eq_norm, euclidean1_norm_eq_abs]; rfl

private lemma convex_and_isCompact_closure_constHistory_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ a b : ℝ} (v : E) :
    Convex ℝ ((fun c : ℝ ↦ constHistory τ (c • v)) '' Set.Icc a b) ∧
      IsCompact (closure ((fun c : ℝ ↦ constHistory τ (c • v)) '' Set.Icc a b)) ∧
      closure ((fun c : ℝ ↦ constHistory τ (c • v)) '' Set.Icc a b) =
        (fun c : ℝ ↦ constHistory τ (c • v)) '' Set.Icc a b := by
  let L : ℝ →ₗ[ℝ] C(Set.Icc (-τ) 0, E) := LinearMap.toSpanSingleton ℝ _ (constHistory τ v)
  have hfun : (fun c : ℝ ↦ constHistory τ (c • v)) = ⇑L := by
    ext c : 1
    exact constHistory_smul τ c v
  have hcont : Continuous (fun c : ℝ ↦ constHistory τ (c • v)) := by
    rw [hfun]
    exact continuous_id.smul continuous_const
  have hcomp : IsCompact ((fun c : ℝ ↦ constHistory τ (c • v)) '' Set.Icc a b) :=
    isCompact_Icc.image hcont
  have hclos : closure ((fun c : ℝ ↦ constHistory τ (c • v)) '' Set.Icc a b) =
      (fun c : ℝ ↦ constHistory τ (c • v)) '' Set.Icc a b := hcomp.isClosed.closure_eq
  refine ⟨?_, hclos.symm ▸ hcomp, hclos⟩
  rw [hfun]
  exact (convex_Icc a b).linear_image L

private lemma isBoundedLipschitzDynamics_snd_unitBall_space {E : Type*} [NormedAddCommGroup E] :
    IsBoundedLipschitzDynamics (fun (_ u : E) ↦ u) (Metric.closedBall 0 1) 1 1 := by
  rw [isBoundedLipschitzDynamics_iff]
  refine ⟨one_pos, one_pos, continuous_snd.continuousOn, fun _ u hu ↦ ?_, fun _ _ _ _ ↦ ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hu
  · simp only [sub_self, norm_zero]; positivity

end Helpers

/-! ### Exact Minimum Time for Unit-Ball Control-Only Dynamics and Boundary-Step Counterexample -/

section UnitBallDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma exists_const_control_hit_snd_unitBall {τ : ℝ} (hτ : 0 ≤ τ) {K : Set E}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (x : C(Set.Icc (-τ) 0, E))
    (hd_pos : 0 < Metric.infDist (evalAtZero x) K) :
    ∃ u₀ : E, IsAdmissibleControl (Metric.closedBall (0 : E) 1) (fun _ ↦ u₀) ∧
      trajectory τ (fun (_ u : E) ↦ u) x (fun _ ↦ u₀) (Metric.infDist (evalAtZero x) K) ∈ K := by
  have hf := isBoundedLipschitzDynamics_snd_unitBall_space (E := E)
  let z₀ : E := evalAtZero x
  let d : ℝ := Metric.infDist z₀ K
  obtain ⟨π, hπK, hπdist⟩ := hKcomp.exists_infDist_eq_dist hKne z₀
  let u₀ : E := d⁻¹ • (π - z₀)
  have hu₀_mem : u₀ ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), norm_sub_rev,
      ← dist_eq_norm, ← hπdist]
    exact (inv_mul_cancel₀ hd_pos.ne').le
  have hu₀_adm : IsAdmissibleControl (Metric.closedBall (0 : E) 1) (fun _ ↦ u₀) :=
    isAdmissibleControl_const hu₀_mem
  have hy := isDelayedTrajectory_trajectory hτ hf hu₀_adm (x := x)
  have hyd : trajectory τ (fun (_ u : E) ↦ u) x (fun _ ↦ u₀) d = π := by
    rw [hy.eq_integral hd_pos.le, hy.eval_zero hτ, intervalIntegral.integral_const, sub_zero]
    dsimp [u₀, z₀]
    rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
  exact ⟨u₀, hu₀_adm, hyd ▸ hπK⟩

/-- For any separable real Banach space `E` with open-measurable Borel structure, any nonempty
compact target `K : Set E`, any delay `τ ≥ 0`, and any initial history `x : C(Set.Icc (-τ) 0, E)`,
`x` belongs to the reachable set of the unit-ball control-only dynamics `(z, u) ↦ u`. -/
theorem mem_reachableSet_snd_unitBall {τ : ℝ} (hτ : 0 ≤ τ) {K : Set E}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (x : C(Set.Icc (-τ) 0, E)) :
    x ∈ reachableSet τ (fun (_ u : E) ↦ u) (Metric.closedBall 0 1) K := by
  have hf := isBoundedLipschitzDynamics_snd_unitBall_space (E := E)
  rcases eq_or_lt_of_le (Metric.infDist_nonneg : 0 ≤ Metric.infDist (evalAtZero x) K) with
    hd0 | hd_pos
  · exact mem_reachableSet_of_evalAtZero_mem hτ hf
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      ((hKcomp.isClosed.mem_iff_infDist_zero hKne).mpr hd0.symm)
  · obtain ⟨u₀, hu₀_adm, hyd_mem⟩ := exists_const_control_hit_snd_unitBall hτ hKne hKcomp x hd_pos
    exact mem_reachableSet_iff.mpr ⟨fun _ ↦ u₀, hu₀_adm,
      (hittingTime_le_ofReal hd_pos.le hyd_mem).trans_lt ENNReal.ofReal_lt_top⟩

/-- For any separable real Banach space `E` with open-measurable Borel structure, any nonempty
compact target `K : Set E`, any delay `τ ≥ 0`, and any initial history `x : C(Set.Icc (-τ) 0, E)`,
the minimum time of the unit-ball control-only dynamics `(z, u) ↦ u` to `K` equals the Euclidean /
norm infimal distance `Metric.infDist (evalAtZero x) K`. -/
theorem minTime_snd_unitBall_eq_infDist {τ : ℝ} (hτ : 0 ≤ τ) {K : Set E}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (x : C(Set.Icc (-τ) 0, E)) :
    minTime τ (fun (_ u : E) ↦ u) (Metric.closedBall 0 1) K x =
      Metric.infDist (evalAtZero x) K := by
  have hf := isBoundedLipschitzDynamics_snd_unitBall_space (E := E)
  have hx_reach := mem_reachableSet_snd_unitBall hτ hKne hKcomp x
  apply le_antisymm
  · rcases eq_or_lt_of_le (Metric.infDist_nonneg : 0 ≤ Metric.infDist (evalAtZero x) K) with
      hd0 | hd_pos
    · rw [minTime_eq_zero_of_evalAtZero_mem hτ hf ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        ((hKcomp.isClosed.mem_iff_infDist_zero hKne).mpr hd0.symm)]
      exact Metric.infDist_nonneg
    · obtain ⟨_, hu₀_adm, hyd_mem⟩ := exists_const_control_hit_snd_unitBall hτ hKne hKcomp x hd_pos
      exact minTime_le_of_mem hu₀_adm hd_pos.le hyd_mem
  · simpa [div_one] using div_infDist_le_minTime hτ hf hx_reach

end UnitBallDynamics

section AuxlemCounterexample

private lemma exists_constHistory_boundary_step_violation {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (k : ℝ) :
    ∃ x ∈ lipReachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget 1,
      evalAtZero x ∈ frontier accumulatingTarget ∧
      ∃ h ∈ lipHistorySet τ (EuclideanSpace ℝ (Fin 1)) 1,
        ‖h‖ < δ ∧
        evalAtZero (x + h) ∉ accumulatingTarget ∧
        evalAtZero (x + (2 : ℝ) • h) ∉ accumulatingTarget ∧
        x + h ∈ lipReachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget 1 ∧
        x + (2 : ℝ) • h ∈ reachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1)
          accumulatingTarget ∧
        k * ‖h‖ ^ 2 <
          minTime τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget
              (x + (2 : ℝ) • h) -
            2 * minTime τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget (x + h) := by
  let Kmax : ℝ := max k 1
  have hKmax_pos : 0 < Kmax := lt_of_lt_of_le one_pos (le_max_right k 1)
  let ε : ℝ := min δ (1 / (4 * Kmax))
  have hε_pos : 0 < ε := lt_min hδ (by positivity)
  obtain ⟨n, hn_lt⟩ := exists_pow_lt_of_lt_one hε_pos (by norm_num : (1 / 4 : ℝ) < 1)
  let m : ℕ := n + 2
  have hm2 : 2 ≤ m := by omega
  let p : ℝ := (1 / 4 : ℝ) ^ m
  have hp_pos : 0 < p := by positivity
  have hp_lt_ε : p < ε :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : n ≤ m)).trans_lt hn_lt
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let a : ℝ := (15 / 16 : ℝ) * p
  have ha_pos : 0 < a := by positivity
  let x : C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin 1)) := 0
  let h : C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin 1)) := constHistory τ (a • e₀)
  have hx_mem : x ∈ lipReachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1)
      accumulatingTarget 1 := by
    rw [mem_lipReachableSet_iff]
    refine ⟨mem_reachableSet_snd_unitBall hτ accumulatingTarget_nonempty
      isCompact_accumulatingTarget x, ?_⟩
    have h0_lip := constHistory_mem_lipHistorySet (τ := τ) zero_le_one
      (0 : EuclideanSpace ℝ (Fin 1))
    rwa [constHistory_zero] at h0_lip
  have hx_front : evalAtZero x ∈ frontier accumulatingTarget := by
    dsimp [x]
    rw [evalAtZero_zero]
    exact zero_mem_frontier_accumulatingTarget
  have hh_lip : h ∈ lipHistorySet τ (EuclideanSpace ℝ (Fin 1)) 1 :=
    constHistory_mem_lipHistorySet zero_le_one (a • e₀)
  have hh_norm : ‖h‖ = a := by
    dsimp [h]
    rw [norm_constHistory hτ, norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs,
      abs_of_pos ha_pos, mul_one]
  have hh_lt_δ : ‖h‖ < δ := by
    rw [hh_norm]
    have ha_lt_p : a < p := by dsimp [a]; linarith
    exact ha_lt_p.trans (hp_lt_ε.trans_le (min_le_left _ _))
  have hxh_eval : evalAtZero (x + h) = a • e₀ := by
    dsimp [x, h]
    rw [zero_add, evalAtZero_constHistory hτ]
  have hx2h_eval : evalAtZero (x + (2 : ℝ) • h) = (2 * a) • e₀ := by
    dsimp [x, h]
    rw [zero_add, ← constHistory_smul, evalAtZero_constHistory hτ, smul_smul]
  have hxh_notMem : evalAtZero (x + h) ∉ accumulatingTarget := by
    rw [hxh_eval]
    exact notMem_accumulatingTarget_gap_point hm2
  have hx2h_notMem : evalAtZero (x + (2 : ℝ) • h) ∉ accumulatingTarget := by
    rw [hx2h_eval]
    exact notMem_of_infDist_pos (by
      rw [infDist_accumulatingTarget_two_mul_gap_point hm2]
      positivity)
  have hxh_lipReach : x + h ∈ lipReachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1)
      accumulatingTarget 1 := by
    rw [mem_lipReachableSet_iff]
    refine ⟨mem_reachableSet_snd_unitBall hτ accumulatingTarget_nonempty
      isCompact_accumulatingTarget (x + h), ?_⟩
    dsimp [x]
    rwa [zero_add]
  have hx2h_reach : x + (2 : ℝ) • h ∈ reachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1)
      accumulatingTarget :=
    mem_reachableSet_snd_unitBall hτ accumulatingTarget_nonempty isCompact_accumulatingTarget
      (x + (2 : ℝ) • h)
  refine ⟨x, hx_mem, hx_front, h, hh_lip, hh_lt_δ, hxh_notMem, hx2h_notMem, hxh_lipReach,
    hx2h_reach, ?_⟩
  rw [minTime_snd_unitBall_eq_infDist hτ accumulatingTarget_nonempty isCompact_accumulatingTarget,
    minTime_snd_unitBall_eq_infDist hτ accumulatingTarget_nonempty isCompact_accumulatingTarget,
    hx2h_eval, hxh_eval, infDist_accumulatingTarget_two_mul_gap_point hm2,
    infDist_accumulatingTarget_gap_point hm2, hh_norm]
  have hp_lt_K : p < 1 / (4 * Kmax) := hp_lt_ε.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hp_lt_K
  have hk_le : k * a ^ 2 ≤ Kmax * p ^ 2 := by
    calc k * a ^ 2 ≤ Kmax * a ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left k 1) (sq_nonneg a)
      _ = (225 / 256 : ℝ) * (Kmax * p ^ 2) := by dsimp [a]; ring
      _ ≤ Kmax * p ^ 2 := by nlinarith [sq_nonneg p]
  have hK_lt : Kmax * p ^ 2 < (1 / 4 : ℝ) * p := by nlinarith
  change k * a ^ 2 < (3 / 8 : ℝ) * p - 2 * ((1 / 16 : ℝ) * p)
  linarith

/-- For every delay `τ ≥ 0`, the boundary-step quadratic upper bound
`T(x + 2 • h) - 2 * T(x + h) ≤ k₁ * ‖h‖ ^ 2` fails on `accumulatingTarget` under unit-ball
control-only dynamics: for no `δ > 0` and `k₁ : ℝ` does the inequality hold across all `1`-Lipschitz
reachable histories `x` with `evalAtZero x ∈ frontier accumulatingTarget` and `1`-Lipschitz
perturbations `h` of norm `< δ` keeping `x + h` and `x + 2 • h` outside `accumulatingTarget`. -/
theorem not_auxlem_accumulatingTarget {τ : ℝ} (hτ : 0 ≤ τ) :
    ¬ ∃ δ > 0, ∃ k₁ : ℝ,
      ∀ x ∈ lipReachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget 1,
        evalAtZero x ∈ frontier accumulatingTarget →
        ∀ h ∈ lipHistorySet τ (EuclideanSpace ℝ (Fin 1)) 1,
          ‖h‖ < δ →
          evalAtZero (x + h) ∉ accumulatingTarget →
          evalAtZero (x + (2 : ℝ) • h) ∉ accumulatingTarget →
          minTime τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget
              (x + (2 : ℝ) • h) -
            2 * minTime τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget (x + h) ≤
            k₁ * ‖h‖ ^ 2 := by
  rintro ⟨δ, hδ, k₁, hbound⟩
  obtain ⟨x, hx_mem, hx_front, h, hh_lip, hh_lt_δ, hxh_notMem, hx2h_notMem, _, _, hlt⟩ :=
    exists_constHistory_boundary_step_violation hτ hδ k₁
  exact (hbound x hx_mem hx_front h hh_lip hh_lt_δ hxh_notMem hx2h_notMem).not_gt hlt

private lemma unitBall_accumulatingTarget_bundle {P : Prop} (hP : P) :
    ((0 : ℝ) < 1 / 12 ∧ (1 / 12 : ℝ) < 1 / (6 * 1 * 1)) ∧
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty ∧
        IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∧
      (accumulatingTarget.Nonempty ∧ IsCompact accumulatingTarget) ∧
      IsBoundedLipschitzDynamics (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) 1 1 ∧
      IsUniformlyC11InState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) ∧
      HasLocallyLipschitzFDerivInState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) ∧
      HasPetrovCondition (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) accumulatingTarget 1 1 ∧
      IsSemiconcaveOnSet (interior accumulatingTarget)ᶜ
        (fun z ↦ Metric.infDist z accumulatingTarget) ∧
      P :=
  ⟨⟨by norm_num, by norm_num⟩,
    ⟨Metric.nonempty_closedBall.mpr zero_le_one, isCompact_closedBall _ 1⟩,
    ⟨accumulatingTarget_nonempty, isCompact_accumulatingTarget⟩,
    isBoundedLipschitzDynamics_snd_unitBall,
    isUniformlyC11InState_snd_unitBall,
    hasLocallyLipschitzFDerivInState_snd_unitBall,
    hasPetrovCondition_snd_accumulatingTarget,
    isSemiconcaveOnSet_infDist_accumulatingTarget,
    hP⟩

/-- Bundled counterexample at delay `τ = 1 / 12` with constants `M = 1`, `L = 1`, `μ = 1`, `σ = 1`:
unit-ball control-only dynamics toward `accumulatingTarget` in `EuclideanSpace ℝ (Fin 1)` satisfies
`0 < τ < μ / (6 * M * L)`, control-set and target nonemptiness and compactness,
`IsBoundedLipschitzDynamics`, `IsUniformlyC11InState`, `HasLocallyLipschitzFDerivInState`,
`HasPetrovCondition`, and exterior subset semiconcavity of `Metric.infDist · accumulatingTarget` on
`(interior accumulatingTarget)ᶜ`, while the boundary-step quadratic estimate
`T(x + 2 • h) - 2 * T(x + h) ≤ k₁ * ‖h‖ ^ 2` fails. -/
theorem counterexample_auxlem_accumulatingTarget :
    ((0 : ℝ) < 1 / 12 ∧ (1 / 12 : ℝ) < 1 / (6 * 1 * 1)) ∧
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty ∧
        IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∧
      (accumulatingTarget.Nonempty ∧ IsCompact accumulatingTarget) ∧
      IsBoundedLipschitzDynamics (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) 1 1 ∧
      IsUniformlyC11InState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) ∧
      HasLocallyLipschitzFDerivInState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) ∧
      HasPetrovCondition (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) accumulatingTarget 1 1 ∧
      IsSemiconcaveOnSet (interior accumulatingTarget)ᶜ
        (fun z ↦ Metric.infDist z accumulatingTarget) ∧
      ¬ ∃ δ > 0, ∃ k₁ > 0,
        ∀ x ∈ lipReachableSet (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1)
            accumulatingTarget 1,
          evalAtZero x ∈ frontier accumulatingTarget →
          ∀ h ∈ lipHistorySet (1 / 12) (EuclideanSpace ℝ (Fin 1)) 1,
            ‖h‖ < δ →
            evalAtZero (x + h) ∉ accumulatingTarget →
            evalAtZero (x + (2 : ℝ) • h) ∉ accumulatingTarget →
            minTime (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget
                (x + (2 : ℝ) • h) -
              2 * minTime (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget
                (x + h) ≤
              k₁ * ‖h‖ ^ 2 :=
  unitBall_accumulatingTarget_bundle fun ⟨δ, hδ, k₁, _, hk₁⟩ ↦
    not_auxlem_accumulatingTarget (by norm_num : (0 : ℝ) ≤ 1 / 12) ⟨δ, hδ, k₁, hk₁⟩

/-- For every delay `τ ≥ 0`, the boundary-step quadratic upper bound
`T(x + 2 • h) - 2 * T(x + h) ≤ k * ‖h‖ ^ 2` fails on `accumulatingTarget` under unit-ball
control-only dynamics: for no `ρ > 0` and `k > 0` does the inequality hold across all histories
`x ∈ lipReachableSet ... 1` and `h : C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin 1))` satisfying
`evalAtZero x ∈ frontier accumulatingTarget`, `‖h‖ ≤ ρ`, `evalAtZero (x + h) ∉ accumulatingTarget`,
`x + h ∈ lipReachableSet ... 1`, and `x + 2 • h ∈ reachableSet ...`. -/
theorem not_boundary_step_accumulatingTarget {τ : ℝ} (hτ : 0 ≤ τ) :
    ¬ ∃ ρ > 0, ∃ k > 0,
      ∀ x ∈ lipReachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget 1,
        evalAtZero x ∈ frontier accumulatingTarget →
        ∀ h : C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin 1)),
          ‖h‖ ≤ ρ →
          evalAtZero (x + h) ∉ accumulatingTarget →
          x + h ∈ lipReachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget 1 →
          x + (2 : ℝ) • h ∈ reachableSet τ (fun _ u ↦ u) (Metric.closedBall 0 1)
            accumulatingTarget →
          minTime τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget
              (x + (2 : ℝ) • h) -
            2 * minTime τ (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget (x + h) ≤
            k * ‖h‖ ^ 2 := by
  rintro ⟨ρ, hρ, k, _, hbound⟩
  obtain ⟨x, hx_mem, hx_front, h, _, hh_lt_ρ, hxh_notMem, _, hxh_lipReach, hx2h_reach, hlt⟩ :=
    exists_constHistory_boundary_step_violation hτ hρ k
  exact (hbound x hx_mem hx_front h hh_lt_ρ.le hxh_notMem hxh_lipReach hx2h_reach).not_gt hlt

/-- Bundled counterexample at delay `τ = 1 / 12` with constants `M = 1`, `L = 1`, `μ = 1`, `σ = 1`:
unit-ball control-only dynamics toward `accumulatingTarget` in `EuclideanSpace ℝ (Fin 1)` satisfies
`0 < τ < μ / (6 * M * L)`, control-set and target nonemptiness and compactness,
`IsBoundedLipschitzDynamics`, `IsUniformlyC11InState`, `HasLocallyLipschitzFDerivInState`,
`HasPetrovCondition`, and exterior subset semiconcavity of `Metric.infDist · accumulatingTarget` on
`(interior accumulatingTarget)ᶜ`, while refuting the boundary-step quadratic estimate
`T(x + 2 • h) - 2 * T(x + h) ≤ k * ‖h‖ ^ 2` under the six local conditions
`x ∈ lipReachableSet ... 1`, `evalAtZero x ∈ frontier accumulatingTarget`, `‖h‖ ≤ ρ`,
`evalAtZero (x + h) ∉ accumulatingTarget`, `x + h ∈ lipReachableSet ... 1`, and
`x + 2 • h ∈ reachableSet ...`. -/
theorem counterexample_boundary_step_exact_accumulatingTarget :
    ((0 : ℝ) < 1 / 12 ∧ (1 / 12 : ℝ) < 1 / (6 * 1 * 1)) ∧
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty ∧
        IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∧
      (accumulatingTarget.Nonempty ∧ IsCompact accumulatingTarget) ∧
      IsBoundedLipschitzDynamics (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) 1 1 ∧
      IsUniformlyC11InState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) ∧
      HasLocallyLipschitzFDerivInState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) ∧
      HasPetrovCondition (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) accumulatingTarget 1 1 ∧
      IsSemiconcaveOnSet (interior accumulatingTarget)ᶜ
        (fun z ↦ Metric.infDist z accumulatingTarget) ∧
      ¬ ∃ ρ > 0, ∃ k > 0,
        ∀ x ∈ lipReachableSet (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1)
            accumulatingTarget 1,
          evalAtZero x ∈ frontier accumulatingTarget →
          ∀ h : C(Set.Icc (-(1 / 12 : ℝ)) 0, EuclideanSpace ℝ (Fin 1)),
            ‖h‖ ≤ ρ →
            evalAtZero (x + h) ∉ accumulatingTarget →
            x + h ∈ lipReachableSet (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1)
              accumulatingTarget 1 →
            x + (2 : ℝ) • h ∈ reachableSet (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1)
              accumulatingTarget →
            minTime (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget
                (x + (2 : ℝ) • h) -
              2 * minTime (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1) accumulatingTarget
                (x + h) ≤
              k * ‖h‖ ^ 2 :=
  unitBall_accumulatingTarget_bundle
    (not_boundary_step_accumulatingTarget (by norm_num : (0 : ℝ) ≤ 1 / 12))

/-- Non-vacuity witness at delay `τ = 1 / 12` with constants `M = 1`, `L = 1`, `μ = 1`, `σ = 1`:
for every `ρ > 0`, unit-ball control-only dynamics toward `accumulatingTarget` satisfies all
standing hypotheses (`0 < τ < μ / (6 * M * L)`, nonempty compact control and target sets,
`IsBoundedLipschitzDynamics`, `IsUniformlyC11InState`, `HasLocallyLipschitzFDerivInState`,
`HasPetrovCondition`, and exterior subset semiconcavity of `Metric.infDist · accumulatingTarget` on
`(interior accumulatingTarget)ᶜ`) simultaneously with a pair `(x, h)` where `h ≠ 0` and all six
local conditions hold (`x ∈ lipReachableSet ... 1`, `evalAtZero x ∈ frontier accumulatingTarget`,
`‖h‖ ≤ ρ`, `evalAtZero (x + h) ∉ accumulatingTarget`, `x + h ∈ lipReachableSet ... 1`, and
`x + 2 • h ∈ reachableSet ...`). -/
theorem nonvacuity_boundary_step_accumulatingTarget {ρ : ℝ} (hρ : 0 < ρ) :
    ((0 : ℝ) < 1 / 12 ∧ (1 / 12 : ℝ) < 1 / (6 * 1 * 1)) ∧
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty ∧
        IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∧
      (accumulatingTarget.Nonempty ∧ IsCompact accumulatingTarget) ∧
      IsBoundedLipschitzDynamics (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) 1 1 ∧
      IsUniformlyC11InState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) ∧
      HasLocallyLipschitzFDerivInState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) ∧
      HasPetrovCondition (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
        (Metric.closedBall 0 1) accumulatingTarget 1 1 ∧
      IsSemiconcaveOnSet (interior accumulatingTarget)ᶜ
        (fun z ↦ Metric.infDist z accumulatingTarget) ∧
      ∃ x ∈ lipReachableSet (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1)
          accumulatingTarget 1,
        evalAtZero x ∈ frontier accumulatingTarget ∧
        ∃ h : C(Set.Icc (-(1 / 12 : ℝ)) 0, EuclideanSpace ℝ (Fin 1)),
          h ≠ 0 ∧
          ‖h‖ ≤ ρ ∧
          evalAtZero (x + h) ∉ accumulatingTarget ∧
          x + h ∈ lipReachableSet (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1)
            accumulatingTarget 1 ∧
          x + (2 : ℝ) • h ∈ reachableSet (1 / 12) (fun _ u ↦ u) (Metric.closedBall 0 1)
            accumulatingTarget := by
  obtain ⟨x, hx_mem, hx_front, h, _, hh_lt_ρ, hxh_notMem, _, hxh_lipReach, hx2h_reach, _⟩ :=
    exists_constHistory_boundary_step_violation (by norm_num : (0 : ℝ) ≤ 1 / 12) hρ 1
  have hh_ne : h ≠ 0 := by
    intro hh0
    rw [hh0, add_zero] at hxh_notMem
    exact hxh_notMem (isCompact_accumulatingTarget.isClosed.frontier_subset hx_front)
  exact unitBall_accumulatingTarget_bundle
    ⟨x, hx_mem, hx_front, h, hh_ne, hh_lt_ρ.le, hxh_notMem, hxh_lipReach, hx2h_reach⟩

end AuxlemCounterexample

/-! ### Exact Minimum Time for `kinkDynamics` and Scalar-$(H_3)$ Counterexample -/

section KinkDynamicsCounterexample

private lemma kinkDynamics_max_control_trajectory {c : ℝ}
    (hc : c ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)) :
    0 < (1 - c) / (3 + kinkDrift c) ∧
      (1 - c) / (3 + kinkDrift c) < 2 / 5 ∧
      IsAdmissibleControl (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3)
        (fun _ ↦ (3 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1) ∧
      trajectory (2 / 5) kinkDynamics
        (constHistory (2 / 5) (c • EuclideanSpace.single 0 1))
        (fun _ ↦ (3 : ℝ) • EuclideanSpace.single 0 1)
        ((1 - c) / (3 + kinkDrift c)) ∈
        Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v : ℝ := 3 + kinkDrift c
  have hkink : |kinkDrift c| ≤ 1 / 20 := abs_kinkDrift_le c
  have hv_lo : 59 / 20 ≤ v := by dsimp [v]; linarith [(abs_le.mp hkink).1]
  have hv_pos : 0 < v := by linarith
  let tStar : ℝ := (1 - c) / v
  have htStar_pos : 0 < tStar := div_pos (by linarith [hc.2]) hv_pos
  have htStar_lt : tStar < 2 / 5 := (div_lt_iff₀ hv_pos).mpr (by linarith [hc.1])
  let uMax : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (3 : ℝ) • e₀
  have huMax_mem : (3 : ℝ) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, euclidean1_norm_single_one,
      Real.norm_eq_abs]
    norm_num
  have huMax_adm : IsAdmissibleControl (Metric.closedBall 0 3) uMax :=
    isAdmissibleControl_const huMax_mem
  have hτ : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have hf := isBoundedLipschitzDynamics_kinkDynamics
  let x₀ := constHistory (2 / 5) (c • e₀)
  have hy := isDelayedTrajectory_trajectory hτ hf huMax_adm (x := x₀)
  have hcongr : Set.EqOn
      (fun s ↦ kinkDynamics (trajectory (2 / 5) kinkDynamics x₀ uMax (s - 2 / 5)) (uMax s))
      (fun _ ↦ v • e₀) (Set.uIcc 0 tStar) := fun s hs ↦ by
    rw [Set.uIcc_of_le htStar_pos.le] at hs
    have hs_mem : s - 2 / 5 ∈ Set.Icc (-(2 / 5 : ℝ)) 0 :=
      ⟨by linarith [hs.1], by linarith [hs.2, htStar_lt]⟩
    dsimp [uMax, v]
    rw [trajectory_of_mem_Icc hτ hf huMax_adm hs_mem, constHistory_apply, kinkDynamics_def,
      smul_single_one_apply]
    module
  have hy_eq : trajectory (2 / 5) kinkDynamics x₀ uMax tStar = (1 : ℝ) • e₀ := by
    rw [hy.eq_integral htStar_pos.le, hy.eval_zero hτ, evalAtZero_constHistory hτ,
      intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_smul, div_mul_cancel₀ (1 - c) hv_pos.ne']
    module
  refine ⟨htStar_pos, htStar_lt, huMax_adm, ?_⟩
  rw [hy_eq, Metric.mem_closedBall, dist_eq_norm,
    show (1 : ℝ) • e₀ - (2 : ℝ) • e₀ = (-1 : ℝ) • e₀ by module,
    norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs]
  norm_num

/-- Every constant history `constHistory (2 / 5) (c • single 0 1)` with `c ∈ [-1 / 10, 1 / 10]`
belongs to the `4`-Lipschitz reachable set of `kinkDynamics` on `Metric.closedBall 0 3` toward the
target `Metric.closedBall ((2 : ℝ) • single 0 1) 1`. -/
theorem constHistory_mem_lipReachableSet_kinkDynamics {c : ℝ}
    (hc : c ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)) :
    constHistory (2 / 5) (c • EuclideanSpace.single 0 1) ∈
      lipReachableSet (2 / 5) kinkDynamics (Metric.closedBall 0 3)
        (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1) 4 := by
  obtain ⟨htStar_pos, _, huMax_adm, hy_mem⟩ := kinkDynamics_max_control_trajectory hc
  refine mem_lipReachableSet_iff.mpr ⟨?_, constHistory_mem_lipHistorySet (by norm_num) _⟩
  exact mem_reachableSet_iff.mpr ⟨_, huMax_adm,
    (hittingTime_le_ofReal htStar_pos.le hy_mem).trans_lt ENNReal.ofReal_lt_top⟩

/-- Exact minimum-time formula for `kinkDynamics` starting from any constant history
`constHistory (2 / 5) (c • single 0 1)` with `c ∈ [-1 / 10, 1 / 10]`: because the optimal hitting
time is strictly smaller than the delay `2 / 5`, the delayed state stays frozen at `c • single 0 1`
and `minTime = (1 - c) / (3 + kinkDrift c)`. -/
theorem minTime_kinkDynamics_constHistory {c : ℝ}
    (hc : c ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)) :
    minTime (2 / 5) kinkDynamics (Metric.closedBall 0 3)
      (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1)
      (constHistory (2 / 5) (c • EuclideanSpace.single 0 1)) =
      (1 - c) / (3 + kinkDrift c) := by
  obtain ⟨htStar_pos, htStar_lt, huMax_adm, hy_mem⟩ := kinkDynamics_max_control_trajectory hc
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let K₁ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall ((2 : ℝ) • e₀) 1
  let U₁ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 3
  let x₀ := constHistory (2 / 5) (c • e₀)
  let v : ℝ := 3 + kinkDrift c
  have hv_pos : 0 < v := by linarith [(abs_le.mp (abs_kinkDrift_le c)).1]
  let tStar : ℝ := (1 - c) / v
  apply le_antisymm
  · exact minTime_le_of_mem huMax_adm htStar_pos.le hy_mem
  · have hx₀_reach : x₀ ∈ reachableSet (2 / 5) kinkDynamics U₁ K₁ :=
      (mem_lipReachableSet_iff.mp (constHistory_mem_lipReachableSet_kinkDynamics hc)).1
    have hτ : (0 : ℝ) ≤ 2 / 5 := by norm_num
    have hf := isBoundedLipschitzDynamics_kinkDynamics
    have hhit_ge : ∀ u, IsAdmissibleControl U₁ u → hittingTime (2 / 5) kinkDynamics K₁ x₀ u < ⊤ →
        tStar ≤ (hittingTime (2 / 5) kinkDynamics K₁ x₀ u).toReal := by
      intro u hu hfin
      let θ : ℝ := (hittingTime (2 / 5) kinkDynamics K₁ x₀ u).toReal
      have hθ_nonneg : 0 ≤ θ := ENNReal.toReal_nonneg
      rcases le_or_gt (2 / 5 : ℝ) θ with hθ_ge | hθ_lt
      · exact htStar_lt.le.trans hθ_ge
      · have hyθ_mem : trajectory (2 / 5) kinkDynamics x₀ u θ ∈ K₁ :=
          trajectory_hittingTime_mem hτ hf hu Metric.isClosed_closedBall hfin
        have hyθ_coord : 1 ≤ trajectory (2 / 5) kinkDynamics x₀ u θ 0 := by
          rw [Metric.mem_closedBall, euclidean1_dist_eq_abs, smul_single_one_apply] at hyθ_mem
          linarith [(abs_le.mp hyθ_mem).1]
        let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
        have hint : IntervalIntegrable
            (fun s ↦ kinkDynamics (trajectory (2 / 5) kinkDynamics x₀ u (s - 2 / 5)) (u s))
            MeasureTheory.volume 0 θ :=
          intervalIntegrable_caratheodory hθ_nonneg hf hu (continuousOn_trajectory hτ hf hu)
        have hint_proj : IntervalIntegrable
            (fun s ↦ proj₀ (kinkDynamics (trajectory (2 / 5) kinkDynamics x₀ u (s - 2 / 5)) (u s)))
            MeasureTheory.volume 0 θ :=
          intervalIntegrable_iff.mpr (proj₀.integrable_comp hint.def')
        have hdiff_eq : trajectory (2 / 5) kinkDynamics x₀ u θ 0 - c =
            ∫ s in (0 : ℝ)..θ,
              proj₀ (kinkDynamics (trajectory (2 / 5) kinkDynamics x₀ u (s - 2 / 5)) (u s)) := by
          rw [proj₀.intervalIntegral_comp_comm hint,
            ← trajectory_sub_trajectory_eq_integral hτ le_rfl hθ_nonneg hf hu,
            trajectory_zero hτ hf hu, evalAtZero_constHistory hτ]
          simp [proj₀, e₀]
        have hpt_le : ∀ s ∈ Set.Icc 0 θ,
            proj₀ (kinkDynamics (trajectory (2 / 5) kinkDynamics x₀ u (s - 2 / 5)) (u s)) ≤ v := by
          intro s hs
          have hs_mem : s - 2 / 5 ∈ Set.Icc (-(2 / 5 : ℝ)) 0 :=
            ⟨by linarith [hs.1], by linarith [hs.2, hθ_lt]⟩
          have hu_mem : u s ∈ U₁ := hu.mem_of_nonneg hs.1
          have hu_coord : u s 0 ≤ 3 := by
            rw [Metric.mem_closedBall, dist_zero_right, euclidean1_norm_eq_abs] at hu_mem
            exact (le_abs_self _).trans hu_mem
          change (kinkDynamics (trajectory (2 / 5) kinkDynamics x₀ u (s - 2 / 5)) (u s)) 0 ≤ v
          rw [trajectory_of_mem_Icc hτ hf hu hs_mem, constHistory_apply, kinkDynamics_apply_zero,
            smul_single_one_apply]
          dsimp [v]
          linarith
        have hint_le := intervalIntegral.integral_mono_on hθ_nonneg hint_proj
          (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt_le
        rw [ ← hdiff_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
        exact (div_le_iff₀ hv_pos).mpr (by linarith)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u, hu, hfin, hlt⟩ := exists_hittingTime_lt_minTime_add hx₀_reach hε
    exact (hhit_ge u hu hfin).trans hlt.le

/-- The minimum-time functional of `kinkDynamics` on `Metric.closedBall 0 3` toward
`Metric.closedBall ((2 : ℝ) • single 0 1) 1` at delay `2 / 5` is not semiconcave on the exterior
`4`-Lipschitz reachable set `{x ∈ lipReachableSet ... 4 | evalAtZero x ∉ K₁}`. -/
theorem not_isSemiconcaveOnSet_minTime_kinkDynamics :
    ¬ IsSemiconcaveOnSet
      {x ∈ lipReachableSet (2 / 5) kinkDynamics (Metric.closedBall 0 3)
          (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1) 4 |
        evalAtZero x ∉ Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1}
      (minTime (2 / 5) kinkDynamics (Metric.closedBall 0 3)
        (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1)) := by
  intro hsemi
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let K₁ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall ((2 : ℝ) • e₀) 1
  let U₁ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 3
  let φ : ℝ → C(Set.Icc (-(2 / 5 : ℝ)) 0, EuclideanSpace ℝ (Fin 1)) :=
    fun c ↦ constHistory (2 / 5) (c • e₀)
  let Q : Set C(Set.Icc (-(2 / 5 : ℝ)) 0, EuclideanSpace ℝ (Fin 1)) :=
    φ '' Set.Icc (-1 / 10 : ℝ) (1 / 10)
  obtain ⟨hQ_conv, hQ_comp, hQ_clos⟩ :=
    convex_and_isCompact_closure_constHistory_Icc (τ := 2 / 5) (a := -1 / 10) (b := 1 / 10) e₀
  have hτ : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have hQ_sub : closure Q ⊆
      {x ∈ lipReachableSet (2 / 5) kinkDynamics U₁ K₁ 4 | evalAtZero x ∉ K₁} := by
    rw [hQ_clos]
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨constHistory_mem_lipReachableSet_kinkDynamics hc, fun hmem ↦ ?_⟩
    rw [evalAtZero_constHistory hτ, Metric.mem_closedBall, euclidean1_dist_eq_abs,
      smul_single_one_apply, smul_single_one_apply] at hmem
    linarith [(abs_le.mp hmem).1, hc.2]
  obtain ⟨c_Q, hc_Q_pos, hbound⟩ := hsemi.exists_bound hQ_conv hQ_comp hQ_sub
  let ε : ℝ := min (1 / 10) (1 / (100 * c_Q))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le10 : ε ≤ 1 / 10 := min_le_left _ _
  have h0_Q : φ 0 ∈ Q := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hpos_Q : φ 0 + φ ε ∈ Q := by
    have heq : φ 0 + φ ε = φ ε := by dsimp [φ]; rw [zero_smul, constHistory_zero, zero_add]
    rw [heq]
    exact ⟨ε, ⟨by linarith, hε_le10⟩, rfl⟩
  have hneg_Q : φ 0 - φ ε ∈ Q := by
    have heq : φ 0 - φ ε = φ (-ε) := by
      dsimp [φ]; rw [zero_smul, constHistory_zero, zero_sub, ← constHistory_neg, neg_smul]
    rw [heq]
    exact ⟨-ε, ⟨by linarith, by linarith⟩, rfl⟩
  have hineq := hbound (φ 0) (φ ε) h0_Q hpos_Q hneg_Q
  have hpos_eq : φ 0 + φ ε = φ ε := by dsimp [φ]; rw [zero_smul, constHistory_zero, zero_add]
  have hneg_eq : φ 0 - φ ε = φ (-ε) := by
    dsimp [φ]; rw [zero_smul, constHistory_zero, zero_sub, ← constHistory_neg, neg_smul]
  have hnorm_ε : ‖φ ε‖ = ε := by
    dsimp [φ]
    rw [norm_constHistory hτ, norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs,
      abs_of_pos hε_pos, mul_one]
  rw [hpos_eq, hneg_eq, hnorm_ε,
    minTime_kinkDynamics_constHistory ⟨by linarith, hε_le10⟩,
    minTime_kinkDynamics_constHistory ⟨by linarith, by linarith⟩,
    minTime_kinkDynamics_constHistory ⟨by norm_num, by norm_num⟩,
    kinkDrift_neg, kinkDrift_zero] at hineq
  have hkink_ε : kinkDrift ε = (1 / 20 : ℝ) * (ε ^ 2 - 2 * ε) := by
    rw [kinkDrift_of_abs_le (by rw [abs_of_pos hε_pos]; linarith), abs_of_pos hε_pos]
  have hkink_upper : kinkDrift ε ≤ -(1 / 20 : ℝ) * ε := by
    rw [hkink_ε]; nlinarith
  have hv_pos : 0 < 3 + kinkDrift ε := by linarith [(abs_le.mp (abs_kinkDrift_le ε)).1]
  have hv_le3 : 3 + kinkDrift ε ≤ 3 := by linarith
  have hlhs_eq : (1 - ε) / (3 + kinkDrift ε) + (1 - -ε) / (3 + kinkDrift ε) -
      2 * ((1 - 0) / (3 + 0)) = (-2 * kinkDrift ε) / (3 * (3 + kinkDrift ε)) := by
    field_simp [hv_pos.ne']
    ring
  rw [hlhs_eq] at hineq
  have hden_pos : 0 < 3 * (3 + kinkDrift ε) := by positivity
  have hlhs_ge : ε / 90 ≤ (-2 * kinkDrift ε) / (3 * (3 + kinkDrift ε)) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hε_c : ε ≤ 1 / (100 * c_Q) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hε_c
  nlinarith

/-- Bundled counterexample at delay `τ = 2 / 5` with constants `M = 4`, `L = 1 / 10`, `μ = 2`,
`σ = 1`: `kinkDynamics` on `Metric.closedBall 0 3` toward the closed ball
`Metric.closedBall ((2 : ℝ) • single 0 1) 1` satisfies `0 < τ < μ / (6 * M * L)`, control-set and
target nonemptiness and compactness, `HasInteriorSphereCondition`, `HasCollarSemiconcaveDist`,
exterior distance semiconcavity on `(interior K₁)ᶜ`, `IsBoundedLipschitzDynamics`, one-sided
scalar state semiconcavity (`IsUniformlyScalarSemiconcaveInState`), and `HasPetrovCondition`,
yet `minTime` fails to be semiconcave on `{x ∈ lipReachableSet ... 4 | evalAtZero x ∉ K₁}`. -/
theorem counterexample_semiconcavity_scalar_H3 :
    ((0 : ℝ) < 2 / 5 ∧ (2 / 5 : ℝ) < 2 / (6 * 4 * (1 / 10))) ∧
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3).Nonempty ∧
        IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3)) ∧
      ((Metric.closedBall ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1).Nonempty ∧
        IsCompact (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1)) ∧
      (HasInteriorSphereCondition
          (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1) 1 ∧
        HasCollarSemiconcaveDist
          (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1) ∧
        IsSemiconcaveOnSet
          (interior (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1))ᶜ
          (fun z ↦ Metric.infDist z
            (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1))) ∧
      IsBoundedLipschitzDynamics kinkDynamics (Metric.closedBall 0 3) 4 (1 / 10) ∧
      IsUniformlyScalarSemiconcaveInState (fun z u ↦ (kinkDynamics z u) 0)
        (Metric.closedBall 0 3) ∧
      HasPetrovCondition kinkDynamics (Metric.closedBall 0 3)
        (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1) 2 1 ∧
      ¬ IsSemiconcaveOnSet
        {x ∈ lipReachableSet (2 / 5) kinkDynamics (Metric.closedBall 0 3)
            (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1) 4 |
          evalAtZero x ∉ Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1}
        (minTime (2 / 5) kinkDynamics (Metric.closedBall 0 3)
          (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1)) := by
  let K₁ : Set (EuclideanSpace ℝ (Fin 1)) :=
    Metric.closedBall ((2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1
  have hKne : K₁.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hKcomp : IsCompact K₁ := isCompact_closedBall _ 1
  have hcol : HasCollarSemiconcaveDist K₁ := hasCollarSemiconcaveDist_closedBall _ one_pos
  exact ⟨⟨by norm_num, by norm_num⟩,
    ⟨Metric.nonempty_closedBall.mpr (by norm_num), isCompact_closedBall _ 3⟩,
    ⟨hKne, hKcomp⟩,
    ⟨hasInteriorSphereCondition_closedBall _ one_pos, hcol,
      hcol.isSemiconcaveOnSet_compl_interior hKne hKcomp⟩,
    isBoundedLipschitzDynamics_kinkDynamics,
    isUniformlyScalarSemiconcaveInState_kinkDynamics,
    hasPetrovCondition_kinkDynamics,
    not_isSemiconcaveOnSet_minTime_kinkDynamics⟩

end KinkDynamicsCounterexample

/-! ### Sharpness of Excluding Target-Evaluating Histories on `lipReachableSet` -/

section FullDomainSharpness

/-- For every delay `τ ≥ 0`, even under smooth control-only dynamics `(z, u) ↦ u` on
`Metric.closedBall 0 1` and the smooth ball target
`Metric.closedBall ((1 : ℝ) • single 0 1) 1` in `EuclideanSpace ℝ (Fin 1)`, the minimum-time
functional is not semiconcave on the full `1`-Lipschitz reachable set `lipReachableSet ... 1`
because `minTime` vanishes on the target and increases linearly immediately outside its boundary. -/
theorem not_isSemiconcaveOnSet_minTime_full_lipReachableSet {τ : ℝ} (hτ : 0 ≤ τ) :
    ¬ IsSemiconcaveOnSet
      (lipReachableSet τ (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u) (Metric.closedBall 0 1)
        (Metric.closedBall ((1 : ℝ) • EuclideanSpace.single 0 1) 1) 1)
      (minTime τ (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u) (Metric.closedBall 0 1)
        (Metric.closedBall ((1 : ℝ) • EuclideanSpace.single 0 1) 1)) := by
  intro hsemi
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let K_ball : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall ((1 : ℝ) • e₀) 1
  have hKne : K_ball.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hKcomp : IsCompact K_ball := isCompact_closedBall _ 1
  let φ : ℝ → C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin 1)) := fun c ↦ constHistory τ (c • e₀)
  let Q : Set C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin 1)) := φ '' Set.Icc (-1 / 2 : ℝ) (1 / 2)
  obtain ⟨hQ_conv, hQ_comp, hQ_clos⟩ :=
    convex_and_isCompact_closure_constHistory_Icc (τ := τ) (a := -1 / 2) (b := 1 / 2) e₀
  have hQ_sub : closure Q ⊆
      lipReachableSet τ (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u) (Metric.closedBall 0 1)
        K_ball 1 := by
    rw [hQ_clos]
    rintro _ ⟨c, _, rfl⟩
    exact mem_lipReachableSet_iff.mpr
      ⟨mem_reachableSet_snd_unitBall hτ hKne hKcomp _,
        constHistory_mem_lipHistorySet zero_le_one _⟩
  obtain ⟨c_Q, hc_Q_pos, hbound⟩ := hsemi.exists_bound hQ_conv hQ_comp hQ_sub
  let ε : ℝ := min (1 / 2) (1 / (2 * c_Q))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have h0_Q : φ 0 ∈ Q := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hpos_eq : φ 0 + φ ε = φ ε := by dsimp [φ]; rw [zero_smul, constHistory_zero, zero_add]
  have hneg_eq : φ 0 - φ ε = φ (-ε) := by
    dsimp [φ]; rw [zero_smul, constHistory_zero, zero_sub, ← constHistory_neg, neg_smul]
  have hpos_Q : φ 0 + φ ε ∈ Q := by rw [hpos_eq]; exact ⟨ε, ⟨by linarith, hε_le⟩, rfl⟩
  have hneg_Q : φ 0 - φ ε ∈ Q := by rw [hneg_eq]; exact ⟨-ε, ⟨by linarith, by linarith⟩, rfl⟩
  have hineq := hbound (φ 0) (φ ε) h0_Q hpos_Q hneg_Q
  have h0_mem_K : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K_ball := by
    rw [Metric.mem_closedBall, dist_zero_left, norm_smul, euclidean1_norm_single_one,
      Real.norm_eq_abs]
    norm_num
  have hε_mem_K : ε • e₀ ∈ K_ball := by
    rw [Metric.mem_closedBall, euclidean1_dist_eq_abs, smul_single_one_apply, smul_single_one_apply,
      abs_le]
    exact ⟨by linarith, by linarith⟩
  have hneg_dist : Metric.infDist ((-ε) • e₀) K_ball = ε := by
    apply le_antisymm
    · calc Metric.infDist ((-ε) • e₀) K_ball
          ≤ dist ((-ε) • e₀) 0 := Metric.infDist_le_dist_of_mem h0_mem_K
        _ = ε := by
            rw [dist_zero_right, norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs,
              abs_neg, abs_of_pos hε_pos, mul_one]
    · refine (Metric.le_infDist hKne).mpr fun w hw ↦ ?_
      have hw0 : 0 ≤ w 0 := by
        rw [Metric.mem_closedBall, euclidean1_dist_eq_abs, smul_single_one_apply] at hw
        linarith [(abs_le.mp hw).1]
      rw [euclidean1_dist_eq_abs, smul_single_one_apply, abs_sub_comm]
      exact (by linarith : ε ≤ w 0 - -ε).trans (le_abs_self _)
  have hnorm_ε : ‖φ ε‖ = ε := by
    dsimp [φ]
    rw [norm_constHistory hτ, norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs,
      abs_of_pos hε_pos, mul_one]
  rw [hpos_eq, hneg_eq, hnorm_ε,
    minTime_snd_unitBall_eq_infDist hτ hKne hKcomp (φ ε),
    minTime_snd_unitBall_eq_infDist hτ hKne hKcomp (φ (-ε)),
    minTime_snd_unitBall_eq_infDist hτ hKne hKcomp (φ 0),
    evalAtZero_constHistory hτ, evalAtZero_constHistory hτ, evalAtZero_constHistory hτ,
    zero_smul, Metric.infDist_zero_of_mem hε_mem_K, Metric.infDist_zero_of_mem h0_mem_K,
    hneg_dist] at hineq
  have hε_c : ε ≤ 1 / (2 * c_Q) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hε_c
  nlinarith

end FullDomainSharpness

end Papers.arxiv_2304_13569
