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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2304_13569.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall

/-!
# Delayed Trajectories, Semigroup Properties, and Grönwall Estimates

Global existence, uniqueness, semigroup and control-concatenation structure, and first- and
second-difference Grönwall sensitivity estimates for the delayed control system
$$
\begin{cases}
  y'(t) = f(y(t - \tau), u(t)), & t \ge 0, \\
  y(s) = x(s), & s \in [-\tau, 0].
\end{cases}
$$

## Main declarations

- **Carathéodory integrability, uniqueness, and global existence**:
  `Papers.arxiv_2304_13569.intervalIntegrable_caratheodory`,
  `Papers.arxiv_2304_13569.norm_integral_caratheodory_le`,
  `Papers.arxiv_2304_13569.eqOn_of_isDelayedTrajectory`,
  `Papers.arxiv_2304_13569.exists_isDelayedTrajectory`.
- **Canonical trajectory and history segment**:
  `Papers.arxiv_2304_13569.trajectory`, `Papers.arxiv_2304_13569.trajectory_def`,
  `Papers.arxiv_2304_13569.isDelayedTrajectory_trajectory`,
  `Papers.arxiv_2304_13569.trajectory_eq_of_isDelayedTrajectory`,
  `Papers.arxiv_2304_13569.continuousOn_trajectory`,
  `Papers.arxiv_2304_13569.trajectory_zero`,
  `Papers.arxiv_2304_13569.trajectory_of_mem_Icc`,
  `Papers.arxiv_2304_13569.trajectory_sub_trajectory_eq_integral`,
  `Papers.arxiv_2304_13569.norm_trajectory_sub_trajectory_time_le`,
  `Papers.arxiv_2304_13569.norm_trajectory_sub_evalAtZero_le`,
  `Papers.arxiv_2304_13569.hasDerivWithinAt_trajectory_const`,
  `Papers.arxiv_2304_13569.trajectorySegment`,
  `Papers.arxiv_2304_13569.trajectorySegment_def`,
  `Papers.arxiv_2304_13569.trajectorySegment_apply`,
  `Papers.arxiv_2304_13569.trajectorySegment_zero`,
  `Papers.arxiv_2304_13569.evalAtZero_trajectorySegment`,
  `Papers.arxiv_2304_13569.norm_trajectory_sub_of_mem_lipHistorySet`,
  `Papers.arxiv_2304_13569.trajectorySegment_mem_lipHistorySet`.
- **Control concatenation, semigroup shift, and time-rescaling**:
  `Papers.arxiv_2304_13569.concatControl`, `Papers.arxiv_2304_13569.concatControl_def`,
  `Papers.arxiv_2304_13569.IsAdmissibleControl.concatControl`,
  `Papers.arxiv_2304_13569.trajectory_shift`,
  `Papers.arxiv_2304_13569.trajectorySegment_add`,
  `Papers.arxiv_2304_13569.trajectory_eq_of_control_eqOn`,
  `Papers.arxiv_2304_13569.trajectorySegment_eq_of_control_eqOn`,
  `Papers.arxiv_2304_13569.trajectory_concatControl_before`,
  `Papers.arxiv_2304_13569.trajectorySegment_concatControl`,
  `Papers.arxiv_2304_13569.trajectory_concatControl_after`,
  `Papers.arxiv_2304_13569.trajectory_comp_div_eq_evalAtZero_add_smul_integral`.
- **Grönwall sensitivity bounds**:
  `Papers.arxiv_2304_13569.norm_trajectory_sub_le`,
  `Papers.arxiv_2304_13569.norm_trajectorySegment_sub_le`,
  `Papers.arxiv_2304_13569.norm_trajectory_second_diff_le`,
  `Papers.arxiv_2304_13569.norm_trajectorySegment_second_diff_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.13569v2`):

- Section 2.1: global existence and uniqueness of Carathéodory trajectories
  $y(\cdot; x, u)$ and history segments $y_t(\cdot; x, u)$.
- Section 3 and Section 4: invariance of
  $\mathrm{Lip}_{\bar{M}}([-\tau, 0]; E)$ under trajectory segments and Grönwall first- and
  second-difference trajectory estimates.

## Formalization Notes

In the proof of Proposition 3.1 (`\label{din}`, `main.tex:191`) in `arXiv:2304.13569v2`, controls
are concatenated via $\bar{u}(t) = u(t)$ for $t > \tilde{t}$, omitting the time shift
$u(t - \tilde{t})$. Here `Papers.arxiv_2304_13569.concatControl` explicitly shifts time to
$v(s - t_0)$ on $[t_0, \infty)$ so the concatenated control satisfies the semigroup flow law on
the post-switching interval.
-/

@[expose] public section

namespace Papers.arxiv_2304_13569

/-! ### Carathéodory Integrability, Uniqueness, and Global Existence -/

private lemma integral_sub_delay_le {φ : ℝ → ℝ} {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 ≤ r)
    (hcont : ContinuousOn φ (Set.Ici (-τ))) (hnonneg : ∀ s ≥ -τ, 0 ≤ φ s) :
    ∫ s in (0 : ℝ)..r, φ (s - τ) ≤ (∫ s in (-τ)..0, φ s) + ∫ s in (0 : ℝ)..r, φ s := by
  have hcomp : ∫ s in (0 : ℝ)..r, φ (s - τ) = ∫ u in (-τ)..(r - τ), φ u := by
    simp [zero_sub]
  rw [hcomp]
  have hint_sub : ∀ a b : ℝ, -τ ≤ a → a ≤ b → IntervalIntegrable φ MeasureTheory.volume a b :=
    fun a b ha hab ↦ (hcont.mono fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs; exact Set.mem_Ici.mpr (ha.trans hs.1)).intervalIntegrable
  rcases le_or_gt (r - τ) 0 with hle | hgt
  · have hnonneg_ae : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (-τ) 0)]
        φ := by
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun u hu ↦ hnonneg u hu.1.le
    have h1 := intervalIntegral.integral_mono_interval (a := -τ) (b := r - τ)
      (c := -τ) (d := 0) le_rfl (by linarith) hle hnonneg_ae (hint_sub (-τ) 0 le_rfl (by linarith))
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..r, φ s :=
      intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hr fun s hs ↦
        hnonneg s (by linarith [hs.1])
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub (-τ) 0 le_rfl (by linarith))
      (hint_sub 0 (r - τ) (by linarith) hgt.le)]
    have hnonneg_ae : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 r)]
        φ := by
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun u hu ↦ hnonneg u (by linarith [hu.1])
    have hmono := intervalIntegral.integral_mono_interval (a := 0) (b := r - τ)
      (c := 0) (d := r) le_rfl hgt.le (by linarith) hnonneg_ae (hint_sub 0 r (by linarith) hr)
    linarith

private lemma norm_integral_caratheodory_uIoc_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace F] {τ M L a b : ℝ} {f : E → F → E} {U : Set F}
    {u : ℝ → F} (y : ℝ → E) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : ∀ s ≥ 0, u s ∈ U) :
    ‖∫ s in a..b, f (y (s - τ)) (u s)‖ ≤ M * |b - a| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  have hs0 : 0 ≤ s := by
    rcases le_total a b with hab | hba
    · rw [Set.uIoc_of_le hab] at hs; exact ha.trans hs.1.le
    · rw [Set.uIoc_of_ge hba] at hs; exact hb.trans hs.1.le
  exact hf.norm_le _ (hu s hs0)

section CaratheodoryIntegrability

variable {E F : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
  [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

private lemma aestronglyMeasurable_caratheodory {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {u : ℝ → F} {y : ℝ → E} (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (hy : ContinuousOn y (Set.Ici (-τ))) :
    MeasureTheory.AEStronglyMeasurable (fun s ↦ f (y (s - τ)) (u s))
      (MeasureTheory.volume.restrict (Set.Ici 0)) := by
  borelize E
  let I := Set.Ici (0 : ℝ)
  let Φ : I → I → E := fun i r ↦ f (y (i.1 - τ)) (u r.1)
  have h_cont : ∀ r : I, Continuous fun i : I ↦ Φ i r := fun r ↦ by
    have hy_cont : Continuous fun i : I ↦ y (i.1 - τ) :=
      hy.comp_continuous (continuous_subtype_val.sub continuous_const) fun i ↦
        Set.mem_Ici.mpr (by have hi : 0 ≤ i.1 := i.2; linarith)
    exact hf.continuousOn.comp_continuous (hy_cont.prodMk continuous_const)
      fun _ ↦ ⟨trivial, hu.mem_of_nonneg r.2⟩
  have h_meas : ∀ i : I, MeasureTheory.StronglyMeasurable (Φ i) := fun i ↦ by
    have hg_cont : Continuous fun v : U ↦ f (y (i.1 - τ)) v.1 :=
      hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun v ↦ ⟨trivial, v.2⟩
    have huI_meas : Measurable (fun r : I ↦ (⟨u r.1, hu.mem_of_nonneg r.2⟩ : U)) :=
      (hu.measurable.comp measurable_subtype_coe).subtype_mk
    exact (hg_cont.measurable.comp huI_meas).stronglyMeasurable
  have h_diag : MeasureTheory.StronglyMeasurable fun r : I ↦ f (y (r.1 - τ)) (u r.1) :=
    (MeasureTheory.stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      h_cont h_meas).comp_measurable (measurable_id.prodMk measurable_id)
  let g : ℝ → E := fun s ↦ f (y (s - τ)) (u s)
  have hind : MeasureTheory.StronglyMeasurable ((Set.Ici (0 : ℝ)).indicator g) := by
    refine stronglyMeasurable_of_restrict_of_restrict_compl (s := Set.Ici (0 : ℝ))
      measurableSet_Ici ?_ ?_
    · convert h_diag using 1; ext r; exact Set.indicator_of_mem r.2 g
    · convert MeasureTheory.stronglyMeasurable_const (b := (0 : E)) using 1
      ext r; exact Set.indicator_of_notMem r.2 g
  exact (aestronglyMeasurable_indicator_iff measurableSet_Ici).mp hind.aestronglyMeasurable

private lemma intervalIntegrable_caratheodory_ab {τ M L a b : ℝ} {f : E → F → E} {U : Set F}
    {u : ℝ → F} {y : ℝ → E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hy : ContinuousOn y (Set.Ici (-τ))) :
    IntervalIntegrable (fun s ↦ f (y (s - τ)) (u s)) MeasureTheory.volume a b := by
  have hsub : Set.uIoc a b ⊆ Set.Ici 0 := fun s hs ↦ by
    rcases le_total a b with hab | hba
    · rw [Set.uIoc_of_le hab] at hs; exact Set.mem_Ici.mpr (ha.trans hs.1.le)
    · rw [Set.uIoc_of_ge hba] at hs; exact Set.mem_Ici.mpr (hb.trans hs.1.le)
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
    ((aestronglyMeasurable_caratheodory hf hu hy).mono_set hsub) ?_
  rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  exact Filter.Eventually.of_forall fun s hs ↦ hf.norm_le _ (hu.mem_of_nonneg (hsub hs))

/-- Under bounded Lipschitz dynamics and an admissible control `u`, the delayed Carathéodory
integrand `s ↦ f (y (s - τ)) (u s)` is interval-integrable on `0..t` for every continuous curve `y`
on `[-τ, ∞)` and every `t ≥ 0`. -/
theorem intervalIntegrable_caratheodory {τ M L t : ℝ} {f : E → F → E} {U : Set F}
    {u : ℝ → F} {y : ℝ → E} (ht : 0 ≤ t)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hy : ContinuousOn y (Set.Ici (-τ))) :
    IntervalIntegrable (fun s ↦ f (y (s - τ)) (u s)) MeasureTheory.volume 0 t :=
  intervalIntegrable_caratheodory_ab le_rfl ht hf hu hy

end CaratheodoryIntegrability

/-- Uniform linear growth bound `‖∫ s in 0..t, f (y (s - τ)) (u s)‖ ≤ M * t` on the Carathéodory
integral for `t ≥ 0`. -/
theorem norm_integral_caratheodory_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {τ M L t : ℝ} {f : E → F → E} {U : Set F} {u : ℝ → F} (y : ℝ → E)
    (ht : 0 ≤ t) (hf : IsBoundedLipschitzDynamics f U M L) (hu : ∀ s ≥ 0, u s ∈ U) :
    ‖∫ s in (0 : ℝ)..t, f (y (s - τ)) (u s)‖ ≤ M * t := by
  simpa [sub_zero, abs_of_nonneg ht] using
    norm_integral_caratheodory_uIoc_le y le_rfl ht hf hu

section Uniqueness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]

private lemma norm_sub_of_isDelayedTrajectory_le {τ M L t₀ : ℝ} {f : E → F → E} {U : Set F}
    {x₁ x₂ : C(Set.Icc (-τ) 0, E)} {u₁ u₂ : ℝ → F} {y₁ y₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu₁ : ∀ s ≥ 0, u₁ s ∈ U) (heq : ∀ s ∈ Set.Ico 0 t₀, u₁ s = u₂ s)
    (hy₁ : IsDelayedTrajectory τ f x₁ u₁ y₁) (hy₂ : IsDelayedTrajectory τ f x₂ u₂ y₂) :
    ∀ t ∈ Set.Icc 0 t₀, ‖y₁ t - y₂ t‖ ≤ (1 + L * τ) * Real.exp (L * t) * ‖x₁ - x₂‖ := by
  let φ : ℝ → ℝ := fun s ↦ ‖y₁ s - y₂ s‖
  have hφ_cont : ContinuousOn φ (Set.Ici (-τ)) := (hy₁.continuousOn.sub hy₂.continuousOn).norm
  have hφ_hist : ∀ s ∈ Set.Icc (-τ) 0, φ s ≤ ‖x₁ - x₂‖ := fun s hs ↦ by
    dsimp [φ]; rw [hy₁.eq_history_of_mem hs, hy₂.eq_history_of_mem hs]
    exact ContinuousMap.norm_coe_le_norm (x₁ - x₂) ⟨s, hs⟩
  have hgr : ∀ r ∈ Set.Icc 0 t₀, φ r ≤ (1 + L * τ) * ‖x₁ - x₂‖ + L * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hae : (fun s ↦ f (y₂ (s - τ)) (u₂ s)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 r)]
        fun s ↦ f (y₂ (s - τ)) (u₁ s) := by
      rw [Set.uIoc_of_le hr.1, Filter.EventuallyEq,
        ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun s hs ↦
        congrArg (f (y₂ (s - τ))) (heq s ⟨hs.1.le, hs.2.trans_le hr.2⟩).symm
    have hint₂_u₁ : IntervalIntegrable (fun s ↦ f (y₂ (s - τ)) (u₁ s))
        MeasureTheory.volume 0 r := (hy₂.intervalIntegrable hr.1).congr_ae hae
    have hy_diff : y₁ r - y₂ r = (y₁ 0 - y₂ 0) +
        ∫ s in (0 : ℝ)..r, (f (y₁ (s - τ)) (u₁ s) - f (y₂ (s - τ)) (u₁ s)) := by
      rw [hy₁.eq_integral hr.1, hy₂.eq_integral hr.1,
        intervalIntegral.integral_congr_ae_restrict hae,
        intervalIntegral.integral_sub (hy₁.intervalIntegrable hr.1) hint₂_u₁, add_sub_add_comm]
    have hint_rhs : IntervalIntegrable (fun s ↦ L * φ (s - τ)) MeasureTheory.volume 0 r :=
      (continuousOn_const.mul (hφ_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
        rw [Set.uIcc_of_le hr.1] at hs
        have hs1 : 0 ≤ s := hs.1
        change -τ ≤ s - τ
        linarith)).intervalIntegrable
    have hint_le : ‖∫ s in (0 : ℝ)..r, (f (y₁ (s - τ)) (u₁ s) - f (y₂ (s - τ)) (u₁ s))‖ ≤
        L * ∫ s in (0 : ℝ)..r, φ (s - τ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        (intervalIntegral.integral_mono_on hr.1 ((hy₁.intervalIntegrable hr.1).sub hint₂_u₁).norm
          hint_rhs fun s hs ↦ hf.norm_sub_le _ _ (hu₁ s hs.1))
    have hdelay := integral_sub_delay_le hτ hr.1 hφ_cont fun _ _ ↦ norm_nonneg _
    have hist_le : ∫ s in (-τ)..0, φ s ≤ τ * ‖x₁ - x₂‖ := by
      have hle := intervalIntegral.integral_mono_on (neg_nonpos.mpr hτ)
        (hφ_cont.mono fun s hs ↦ by
          rw [Set.uIcc_of_le (neg_nonpos.mpr hτ)] at hs
          exact Set.mem_Ici.mpr hs.1).intervalIntegrable
        (intervalIntegrable_const (μ := MeasureTheory.volume)) hφ_hist
      simpa [sub_neg_eq_add, zero_add] using hle
    have h0_le : ‖y₁ 0 - y₂ 0‖ ≤ ‖x₁ - x₂‖ :=
      hφ_hist 0 (Set.right_mem_Icc.mpr (neg_nonpos.mpr hτ))
    have hnorm : φ r ≤ ‖y₁ 0 - y₂ 0‖ +
        ‖∫ s in (0 : ℝ)..r, (f (y₁ (s - τ)) (u₁ s) - f (y₂ (s - τ)) (u₁ s))‖ := by
      dsimp [φ]; rw [hy_diff]; exact norm_add_le _ _
    nlinarith [hf.L_pos]
  intro t ht
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral
    (hφ_cont.mono fun s hs ↦ Set.mem_Ici.mpr (by linarith [hs.1])) hf.L_pos.le hgr t ht
  simpa [sub_zero, mul_assoc, mul_comm (‖x₁ - x₂‖)] using hle

/-- Global uniqueness on `[-τ, ∞)` of Carathéodory delayed trajectories under bounded Lipschitz
dynamics. -/
theorem eqOn_of_isDelayedTrajectory {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} {y₁ y₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : ∀ s ≥ 0, u s ∈ U)
    (hy₁ : IsDelayedTrajectory τ f x u y₁) (hy₂ : IsDelayedTrajectory τ f x u y₂) :
    Set.EqOn y₁ y₂ (Set.Ici (-τ)) := fun t ht ↦ by
  rcases le_or_gt t 0 with ht0 | ht_pos
  · rw [hy₁.eq_history_of_mem ⟨ht, ht0⟩, hy₂.eq_history_of_mem ⟨ht, ht0⟩]
  · have hle := norm_sub_of_isDelayedTrajectory_le hτ hf hu (fun _ _ ↦ rfl) hy₁ hy₂
      t ⟨ht_pos.le, le_rfl⟩
    rw [sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end Uniqueness

section Existence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

private lemma exists_step_extension (τ : ℝ) {M L a : ℝ} {f : E → F → E} {U : Set F} {u : ℝ → F}
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (ha : 0 ≤ a) {yPrev : ℝ → E} (hyPrev : Continuous yPrev) :
    ∃ yNext : ℝ → E, Continuous yNext ∧ (∀ s ≤ a, yNext s = yPrev s) ∧
      ∀ t ∈ Set.Icc a (a + 1 / (4 * L)),
        yNext t = yPrev a + ∫ s in a..t, f (yNext (s - τ)) (u s) := by
  let δ : ℝ := 1 / (4 * L)
  have hL_pos : 0 < L := hf.L_pos
  have hδ_pos : 0 < δ := by positivity
  have hab : a ≤ a + δ := by linarith
  let aPt : Set.Icc a (a + δ) := ⟨a, Set.left_mem_Icc.mpr hab⟩
  let paste : C(Set.Icc a (a + δ), E) → ℝ → E := fun w s ↦
    yPrev (min s a) + (w (Set.projIcc a (a + δ) hab s) - w aPt)
  have hp_cont : ∀ w, Continuous (paste w) := fun w ↦
    (hyPrev.comp (continuous_id.min continuous_const)).add
      ((w.continuous.comp continuous_projIcc).sub continuous_const)
  have hp_le : ∀ w {s : ℝ}, s ≤ a → paste w s = yPrev s := fun w s hs ↦ by
    dsimp [paste, aPt]; rw [min_eq_left hs, Set.projIcc_of_le_left hab hs, sub_self, add_zero]
  have hp_diff : ∀ w₁ w₂ s, ‖paste w₁ s - paste w₂ s‖ ≤ 2 * ‖w₁ - w₂‖ := fun w₁ w₂ s ↦ by
    have heq : paste w₁ s - paste w₂ s =
        (w₁ (Set.projIcc a (a + δ) hab s) - w₂ (Set.projIcc a (a + δ) hab s)) -
          (w₁ aPt - w₂ aPt) := by dsimp [paste]; abel
    rw [heq]
    have h1 := ContinuousMap.norm_coe_le_norm (w₁ - w₂) (Set.projIcc a (a + δ) hab s)
    have h2 := ContinuousMap.norm_coe_le_norm (w₁ - w₂) aPt
    calc ‖(w₁ (Set.projIcc a (a + δ) hab s) - w₂ (Set.projIcc a (a + δ) hab s)) -
            (w₁ aPt - w₂ aPt)‖
        ≤ ‖w₁ (Set.projIcc a (a + δ) hab s) - w₂ (Set.projIcc a (a + δ) hab s)‖ +
            ‖w₁ aPt - w₂ aPt‖ := norm_sub_le _ _
      _ ≤ ‖w₁ - w₂‖ + ‖w₁ - w₂‖ := add_le_add h1 h2
      _ = 2 * ‖w₁ - w₂‖ := (two_mul _).symm
  have hint : ∀ w {b c : ℝ}, 0 ≤ b → 0 ≤ c →
      IntervalIntegrable (fun s ↦ f (paste w (s - τ)) (u s)) MeasureTheory.volume b c :=
    fun w b c hb hc ↦ intervalIntegrable_caratheodory_ab hb hc hf hu (hp_cont w).continuousOn
  let Φ : C(Set.Icc a (a + δ), E) → C(Set.Icc a (a + δ), E) := fun w ↦
    ⟨fun t ↦ yPrev a + ∫ s in a..t.1, f (paste w (s - τ)) (u s), by
      refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun t₁ t₂ ↦ ?_).continuous
      rw [Real.coe_toNNReal M hf.M_pos.le, dist_eq_norm, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (hint w ha (ha.trans t₂.2.1))
          (hint w (ha.trans t₂.2.1) (ha.trans t₁.2.1)), add_sub_cancel_left]
      simpa [Subtype.dist_eq, Real.dist_eq] using norm_integral_caratheodory_uIoc_le (paste w)
        (ha.trans t₂.2.1) (ha.trans t₁.2.1) hf fun _ hs ↦ hu.mem_of_nonneg hs⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    change ‖(yPrev a + ∫ s in a..t.1, f (paste w₁ (s - τ)) (u s)) -
        (yPrev a + ∫ s in a..t.1, f (paste w₂ (s - τ)) (u s))‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖
    rw [add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint w₁ ha (ha.trans t.2.1)) (hint w₂ ha (ha.trans t.2.1))]
    have hbnd : ∀ s ∈ Set.uIoc a t.1,
        ‖f (paste w₁ (s - τ)) (u s) - f (paste w₂ (s - τ)) (u s)‖ ≤ 2 * L * ‖w₁ - w₂‖ :=
      fun s hs ↦ by
        rw [Set.uIoc_of_le t.2.1] at hs
        calc ‖f (paste w₁ (s - τ)) (u s) - f (paste w₂ (s - τ)) (u s)‖
            ≤ L * ‖paste w₁ (s - τ) - paste w₂ (s - τ)‖ :=
              hf.norm_sub_le _ _ (hu.mem_of_nonneg (ha.trans hs.1.le))
          _ ≤ L * (2 * ‖w₁ - w₂‖) :=
              mul_le_mul_of_nonneg_left (hp_diff w₁ w₂ (s - τ)) hf.L_pos.le
          _ = 2 * L * ‖w₁ - w₂‖ := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)] at hle
    have hLδ : 2 * L * δ = 1 / 2 := by
      dsimp [δ]
      rw [one_div, mul_inv, mul_comm (4 : ℝ)⁻¹ L⁻¹, ← mul_assoc, mul_assoc 2 L L⁻¹,
        mul_inv_cancel₀ hf.L_pos.ne', mul_one]; norm_num
    have h2Lw_nonneg : 0 ≤ 2 * L * ‖w₁ - w₂‖ := by positivity
    calc ‖∫ s in a..t.1, (f (paste w₁ (s - τ)) (u s) - f (paste w₂ (s - τ)) (u s))‖
        ≤ 2 * L * ‖w₁ - w₂‖ * (t.1 - a) := hle
      _ ≤ 2 * L * ‖w₁ - w₂‖ * δ := mul_le_mul_of_nonneg_left (by linarith [t.2.2]) h2Lw_nonneg
      _ = (2 * L * δ) * ‖w₁ - w₂‖ := by ring
      _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by rw [hLδ]
  have : Nonempty C(Set.Icc a (a + δ), E) := ⟨ContinuousMap.const _ (yPrev a)⟩
  let w := hcontract.fixedPoint Φ
  have hfp : Φ w = w := hcontract.fixedPoint_isFixedPt
  have hwa : w aPt = yPrev a := by
    simpa [Φ, aPt] using (DFunLike.congr_fun hfp aPt).symm
  refine ⟨paste w, hp_cont w, fun s hs ↦ hp_le w hs, fun t ht ↦ ?_⟩
  have hmem : paste w t = w ⟨t, ht⟩ := by
    dsimp [paste]; rw [min_eq_right ht.1, Set.projIcc_of_mem hab ht, hwa, add_sub_cancel]
  rw [hmem]
  exact (DFunLike.congr_fun hfp ⟨t, ht⟩).symm

/-- Global existence of a Carathéodory delayed trajectory for any `τ ≥ 0`, initial history
`x : C(Set.Icc (-τ) 0, E)`, bounded Lipschitz dynamics `f`, and admissible control `u`. -/
theorem exists_isDelayedTrajectory {τ M L : ℝ} {f : E → F → E} {U : Set F}
    (x : C(Set.Icc (-τ) 0, E)) {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    ∃ y, IsDelayedTrajectory τ f x u y := by
  let δ : ℝ := 1 / (4 * L)
  have hL_pos : 0 < L := hf.L_pos
  have hδ_pos : 0 < δ := by positivity
  have hτ0 : -τ ≤ 0 := neg_nonpos.mpr hτ
  let stepPair : ℕ → { g : ℝ → E // Continuous g } := fun k ↦
    Nat.rec ⟨fun s ↦ x (Set.projIcc (-τ) 0 hτ0 s), x.continuous.comp continuous_projIcc⟩
      (fun n prev ↦
        let hex := exists_step_extension τ hf hu (a := (n : ℝ) * δ) (by positivity) prev.2
        ⟨hex.choose, hex.choose_spec.1⟩) k
  let ySeq : ℕ → ℝ → E := fun k ↦ (stepPair k).1
  have hySeq_cont : ∀ k, Continuous (ySeq k) := fun k ↦ (stepPair k).2
  have hySeq_le : ∀ k : ℕ, ∀ {s : ℝ}, s ≤ (k : ℝ) * δ → ySeq (k + 1) s = ySeq k s :=
    fun k s hs ↦ (exists_step_extension τ hf hu (a := (k : ℝ) * δ) (by positivity)
      (stepPair k).2).choose_spec.2.1 s hs
  have hySeq_int : ∀ k : ℕ, ∀ {t : ℝ}, t ∈ Set.Icc ((k : ℝ) * δ) ((k : ℝ) * δ + δ) →
      ySeq (k + 1) t = ySeq k ((k : ℝ) * δ) +
        ∫ s in ((k : ℝ) * δ)..t, f (ySeq (k + 1) (s - τ)) (u s) := fun k t ht ↦
    (exists_step_extension τ hf hu (a := (k : ℝ) * δ) (by positivity)
      (stepPair k).2).choose_spec.2.2 t ht
  have hySeq_mono : ∀ {k m : ℕ}, k ≤ m → ∀ {s : ℝ}, s ≤ (k : ℝ) * δ → ySeq m s = ySeq k s := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; rfl
    | @step m hkm ih =>
      intro s hs
      rw [hySeq_le m (hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) hδ_pos.le)), ih hs]
  let stepIdx : ℝ → ℕ := fun t ↦ ⌊max 0 t / δ⌋₊ + 1
  have hstep_gt : ∀ t : ℝ, t < (stepIdx t : ℝ) * δ := fun t ↦
    (le_max_right 0 t).trans_lt ((div_lt_iff₀ hδ_pos).mp (by
      dsimp [stepIdx]; exact_mod_cast Nat.lt_floor_add_one (max 0 t / δ)))
  let y : ℝ → E := fun t ↦ ySeq (stepIdx t) t
  have hy_eq : ∀ (K : ℕ) {s : ℝ}, s ≤ (K : ℝ) * δ → y s = ySeq K s := fun K s hs ↦
    (hySeq_mono (le_max_right K (stepIdx s)) (hstep_gt s).le).symm.trans
      (hySeq_mono (le_max_left K (stepIdx s)) hs)
  have hy_cont : Continuous y := by
    rw [continuous_iff_continuousAt]; intro t₀
    let K := stepIdx (t₀ + δ)
    have ht₀_lt : t₀ < (K : ℝ) * δ := by linarith [hstep_gt (t₀ + δ)]
    exact ((hySeq_cont K).continuousAt (x := t₀)).congr
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht₀_lt) fun s hs ↦ (hy_eq K hs.le).symm)
  have hint_y : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun s ↦ f (y (s - τ)) (u s)) MeasureTheory.volume a b :=
    fun ha hb ↦ intervalIntegrable_caratheodory_ab ha hb hf hu hy_cont.continuousOn
  have hgrid : ∀ K : ℕ, ∀ t ∈ Set.Icc 0 ((K : ℝ) * δ),
      y t = y 0 + ∫ s in (0 : ℝ)..t, f (y (s - τ)) (u s) := by
    intro K
    induction K with
    | zero =>
      intro t ht; rw [Nat.cast_zero, zero_mul] at ht
      rcases le_antisymm ht.2 ht.1 with rfl; simp
    | succ K ih =>
      intro t ht
      rcases le_or_gt t ((K : ℝ) * δ) with hle | hgt
      · exact ih t ⟨ht.1, hle⟩
      · have hcast : ((K + 1 : ℕ) : ℝ) * δ = (K : ℝ) * δ + δ := by push_cast; ring
        have ht_mem : t ∈ Set.Icc ((K : ℝ) * δ) ((K : ℝ) * δ + δ) := ⟨hgt.le, ht.2.trans_eq hcast⟩
        have hcongr : Set.EqOn (fun s ↦ f (ySeq (K + 1) (s - τ)) (u s))
            (fun s ↦ f (y (s - τ)) (u s)) (Set.uIcc ((K : ℝ) * δ) t) := fun s hs ↦ by
          rw [Set.uIcc_of_le hgt.le] at hs; dsimp
          rw [hy_eq (K + 1) (by linarith [hs.2, ht.2] : s - τ ≤ ((K + 1 : ℕ) : ℝ) * δ)]
        rw [hy_eq (K + 1) ht.2, hySeq_int K ht_mem, ← hy_eq K le_rfl,
          ih ((K : ℝ) * δ) ⟨by positivity, le_rfl⟩, intervalIntegral.integral_congr hcongr,
          add_assoc, intervalIntegral.integral_add_adjacent_intervals
            (hint_y le_rfl (by positivity)) (hint_y (by positivity) ht.1)]
  refine ⟨y, hy_cont.continuousOn, fun s ↦ ?_, fun t ht ↦ ⟨hint_y le_rfl ht, ?_⟩⟩
  · rw [hy_eq 0 (by simpa using s.2.2)]
    simp [ySeq, stepPair, Set.projIcc_of_mem hτ0 s.2]
  · exact hgrid (stepIdx t) t ⟨ht, (hstep_gt t).le⟩

end Existence

/-! ### Canonical Trajectory and History Segment -/

section CanonicalTrajectoryDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical Carathéodory trajectory of the delayed control system
$y'(t) = f(y(t - \tau), u(t))$ ($t \ge 0$) with initial history `x : C(Set.Icc (-τ) 0, E)` and
control `u : ℝ → F`, taking the trajectory value on `[-τ, ∞)` when a delayed trajectory exists and
`0` otherwise. -/
noncomputable def trajectory (τ : ℝ) (f : E → F → E) (x : C(Set.Icc (-τ) 0, E)) (u : ℝ → F) :
    ℝ → E :=
  @dite _ (∃ y, IsDelayedTrajectory τ f x u y) (Classical.propDecidable _)
    (fun h ↦ fun t ↦ if -τ ≤ t then h.choose t else 0) (fun _ ↦ 0)

theorem trajectory_def (τ : ℝ) (f : E → F → E) (x : C(Set.Icc (-τ) 0, E)) (u : ℝ → F) :
    trajectory τ f x u =
      @dite _ (∃ y, IsDelayedTrajectory τ f x u y) (Classical.propDecidable _)
        (fun h ↦ fun t ↦ if -τ ≤ t then h.choose t else 0) (fun _ ↦ 0) := rfl

private lemma isDelayedTrajectory_trajectory_of_exists {τ : ℝ} {f : E → F → E}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} (hτ : 0 ≤ τ)
    (hex : ∃ y, IsDelayedTrajectory τ f x u y) :
    IsDelayedTrajectory τ f x u (trajectory τ f x u) := by
  have hy := hex.choose_spec
  have heq : Set.EqOn (trajectory τ f x u) hex.choose (Set.Ici (-τ)) := fun t ht ↦ by
    rw [trajectory_def, dite_eq_left hex]; exact ite_eq_left ht
  refine ⟨hy.continuousOn.congr heq, fun s ↦ (heq s.2.1).trans (hy.eq_history s), fun t ht ↦ ?_⟩
  have hcongr : Set.EqOn (fun s ↦ f (trajectory τ f x u (s - τ)) (u s))
      (fun s ↦ f (hex.choose (s - τ)) (u s)) (Set.uIcc 0 t) := fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs; dsimp; rw [heq (Set.mem_Ici.mpr (by linarith [hs.1]))]
  refine ⟨(hy.intervalIntegrable ht).congr (hcongr.mono Set.uIoc_subset_uIcc).symm, ?_⟩
  rw [heq (Set.mem_Ici.mpr (by linarith)), heq (Set.mem_Ici.mpr (neg_nonpos.mpr hτ)),
    hy.eq_integral ht, intervalIntegral.integral_congr hcongr]

/-- Under bounded Lipschitz dynamics, any curve satisfying `IsDelayedTrajectory` agrees on
`[-τ, ∞)` with the canonical `trajectory`. -/
theorem trajectory_eq_of_isDelayedTrajectory [TopologicalSpace F] {τ M L t : ℝ} {f : E → F → E}
    {U : Set F} {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F} {y : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : ∀ s ≥ 0, u s ∈ U)
    (hy : IsDelayedTrajectory τ f x u y) (ht : -τ ≤ t) :
    trajectory τ f x u t = y t :=
  eqOn_of_isDelayedTrajectory hτ hf hu (isDelayedTrajectory_trajectory_of_exists hτ ⟨y, hy⟩) hy ht

/-- The history segment $y_t \in C([-\tau, 0]; E)$ defined by $y_t(s) = y(t + s)$ for $t \ge 0$
when `trajectory τ f x u` is continuous on `[-τ, ∞)`, defaulting to `x` otherwise. -/
noncomputable def trajectorySegment (τ : ℝ) (f : E → F → E) (x : C(Set.Icc (-τ) 0, E))
    (u : ℝ → F) (t : ℝ) : C(Set.Icc (-τ) 0, E) :=
  @dite _ (0 ≤ t ∧ ContinuousOn (trajectory τ f x u) (Set.Ici (-τ))) (Classical.propDecidable _)
    (fun ht ↦ ⟨fun s ↦ trajectory τ f x u (t + s.1),
      ht.2.comp_continuous (continuous_const.add continuous_subtype_val)
        fun s ↦ Set.mem_Ici.mpr ((zero_add (-τ)).symm.trans_le (add_le_add ht.1 s.2.1))⟩)
    (fun _ ↦ x)

theorem trajectorySegment_def (τ : ℝ) (f : E → F → E) (x : C(Set.Icc (-τ) 0, E))
    (u : ℝ → F) (t : ℝ) :
    trajectorySegment τ f x u t =
      @dite _ (0 ≤ t ∧ ContinuousOn (trajectory τ f x u) (Set.Ici (-τ))) (Classical.propDecidable _)
        (fun ht ↦ ⟨fun s ↦ trajectory τ f x u (t + s.1),
          ht.2.comp_continuous (continuous_const.add continuous_subtype_val)
            fun s ↦ Set.mem_Ici.mpr ((zero_add (-τ)).symm.trans_le (add_le_add ht.1 s.2.1))⟩)
        (fun _ ↦ x) := rfl

end CanonicalTrajectoryDef

section CanonicalTrajectoryAPI

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Under bounded Lipschitz dynamics and an admissible control, `trajectory τ f x u` is a valid
Carathéodory delayed trajectory. -/
theorem isDelayedTrajectory_trajectory {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    IsDelayedTrajectory τ f x u (trajectory τ f x u) :=
  isDelayedTrajectory_trajectory_of_exists hτ (exists_isDelayedTrajectory x hτ hf hu)

/-- Continuity of `trajectory τ f x u` on `[-τ, ∞)`. -/
theorem continuousOn_trajectory {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    ContinuousOn (trajectory τ f x u) (Set.Ici (-τ)) :=
  (isDelayedTrajectory_trajectory hτ hf hu).continuousOn

/-- At `t = 0`, `trajectory τ f x u 0` evaluates to `evalAtZero x`. -/
theorem trajectory_zero {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    trajectory τ f x u 0 = evalAtZero x :=
  (isDelayedTrajectory_trajectory hτ hf hu).eval_zero hτ

/-- On `[-τ, 0]`, `trajectory τ f x u` reproduces the initial history `x`. -/
theorem trajectory_of_mem_Icc {τ M L s : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hs : s ∈ Set.Icc (-τ) 0) :
    trajectory τ f x u s = x ⟨s, hs⟩ :=
  (isDelayedTrajectory_trajectory hτ hf hu).eq_history_of_mem hs

/-- Integral increment identity `y(t₂) - y(t₁) = ∫ s in t₁..t₂, f (y (s - τ)) (u s)` for
`t₁, t₂ ≥ 0`. -/
theorem trajectory_sub_trajectory_eq_integral {τ M L t₁ t₂ : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    trajectory τ f x u t₂ - trajectory τ f x u t₁ =
      ∫ s in t₁..t₂, f (trajectory τ f x u (s - τ)) (u s) := by
  have hy := isDelayedTrajectory_trajectory hτ hf hu (x := x)
  have hint₁ := hy.intervalIntegrable ht₁
  rw [hy.eq_integral ht₂, hy.eq_integral ht₁, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁
      (hint₁.symm.trans (hy.intervalIntegrable ht₂)), add_sub_cancel_left]

/-- Uniform `M`-Lipschitz continuity in time of `trajectory τ f x u` on `[0, ∞)`. -/
theorem norm_trajectory_sub_trajectory_time_le {τ M L t₁ t₂ : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    ‖trajectory τ f x u t₂ - trajectory τ f x u t₁‖ ≤ M * |t₂ - t₁| := by
  rw [trajectory_sub_trajectory_eq_integral hτ ht₁ ht₂ hf hu]
  exact norm_integral_caratheodory_uIoc_le _ ht₁ ht₂ hf fun _ hs ↦ hu.mem_of_nonneg hs

/-- Linear displacement bound `‖trajectory τ f x u t - evalAtZero x‖ ≤ M * t` for `t ≥ 0`. -/
theorem norm_trajectory_sub_evalAtZero_le {τ M L t : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    ‖trajectory τ f x u t - evalAtZero x‖ ≤ M * t := by
  rw [← trajectory_zero hτ hf hu]
  simpa [sub_zero, abs_of_nonneg ht] using
    norm_trajectory_sub_trajectory_time_le hτ le_rfl ht hf hu

/-- Pointwise evaluation of `trajectorySegment τ f x u t` at `s ∈ [-τ, 0]`. -/
theorem trajectorySegment_apply {τ M L t : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (s : Set.Icc (-τ) 0) :
    trajectorySegment τ f x u t s = trajectory τ f x u (t + s.1) := by
  have hcond : 0 ≤ t ∧ ContinuousOn (trajectory τ f x u) (Set.Ici (-τ)) :=
    ⟨ht, continuousOn_trajectory hτ hf hu⟩
  rw [trajectorySegment_def, dite_eq_left hcond]; rfl

/-- At `t = 0`, the history segment `trajectorySegment τ f x u 0` recovers the initial history
`x`. -/
theorem trajectorySegment_zero {τ M L : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    trajectorySegment τ f x u 0 = x := by
  ext s
  rw [trajectorySegment_apply hτ le_rfl hf hu s, zero_add, trajectory_of_mem_Icc hτ hf hu s.2]

/-- Evaluating `trajectorySegment τ f x u t` at `0` recovers `trajectory τ f x u t`. -/
theorem evalAtZero_trajectorySegment {τ M L t : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    evalAtZero (trajectorySegment τ f x u t) = trajectory τ f x u t := by
  rw [evalAtZero_of_nonneg hτ, trajectorySegment_apply hτ ht hf hu, add_zero]

/-- If `x ∈ lipHistorySet τ E M_bar` and `M ≤ M_bar`, then `trajectory τ f x u` is `M_bar`-Lipschitz
across the entire half-line `[-τ, ∞)`. -/
theorem norm_trajectory_sub_of_mem_lipHistorySet {τ M L M_bar a b : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ha : -τ ≤ a) (hb : -τ ≤ b)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hM : M ≤ M_bar) (hx : x ∈ lipHistorySet τ E M_bar) :
    ‖trajectory τ f x u a - trajectory τ f x u b‖ ≤ M_bar * |a - b| := by
  have hord : ∀ u₁ u₂ : ℝ, -τ ≤ u₁ → u₁ ≤ u₂ →
      ‖trajectory τ f x u u₂ - trajectory τ f x u u₁‖ ≤ M_bar * (u₂ - u₁) := fun u₁ u₂ hu₁ hu₁₂ ↦ by
    rcases le_or_gt u₂ 0 with hu₂0 | hu₂_pos
    · rw [trajectory_of_mem_Icc hτ hf hu ⟨hu₁.trans hu₁₂, hu₂0⟩,
        trajectory_of_mem_Icc hτ hf hu ⟨hu₁, hu₁₂.trans hu₂0⟩]
      simpa [abs_of_nonneg (sub_nonneg.mpr hu₁₂)] using
        hx ⟨u₂, hu₁.trans hu₁₂, hu₂0⟩ ⟨u₁, hu₁, hu₁₂.trans hu₂0⟩
    · rcases le_or_gt 0 u₁ with hu₁0 | hu₁_neg
      · exact (norm_trajectory_sub_trajectory_time_le hτ hu₁0 hu₂_pos.le hf hu).trans
          ((mul_le_mul_of_nonneg_right hM (abs_nonneg _)).trans_eq
            (by rw [abs_of_nonneg (sub_nonneg.mpr hu₁₂)]))
      · have h0_mem : (0 : ℝ) ∈ Set.Icc (-τ) 0 := Set.right_mem_Icc.mpr (neg_nonpos.mpr hτ)
        have h1 : ‖trajectory τ f x u u₂ - trajectory τ f x u 0‖ ≤ M_bar * u₂ :=
          (norm_trajectory_sub_trajectory_time_le hτ le_rfl hu₂_pos.le hf hu).trans
            ((mul_le_mul_of_nonneg_right hM (abs_nonneg _)).trans_eq
              (by rw [sub_zero, abs_of_nonneg hu₂_pos.le]))
        have h2 : ‖trajectory τ f x u 0 - trajectory τ f x u u₁‖ ≤ M_bar * (-u₁) := by
          rw [trajectory_of_mem_Icc hτ hf hu h0_mem,
            trajectory_of_mem_Icc hτ hf hu ⟨hu₁, hu₁_neg.le⟩]
          simpa [abs_of_nonneg (neg_nonneg.mpr hu₁_neg.le)] using
            hx ⟨0, h0_mem⟩ ⟨u₁, hu₁, hu₁_neg.le⟩
        calc ‖trajectory τ f x u u₂ - trajectory τ f x u u₁‖
            ≤ ‖trajectory τ f x u u₂ - trajectory τ f x u 0‖ +
                ‖trajectory τ f x u 0 - trajectory τ f x u u₁‖ :=
              norm_sub_le_norm_sub_add_norm_sub ..
          _ ≤ M_bar * u₂ + M_bar * (-u₁) := add_le_add h1 h2
          _ = M_bar * (u₂ - u₁) := by ring
  rcases le_total a b with hab | hba
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hord a b ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; exact hord b a hb hba

/-- Invariance of `lipHistorySet τ E M_bar` under `trajectorySegment` whenever `M ≤ M_bar`. -/
theorem trajectorySegment_mem_lipHistorySet {τ M L M_bar t : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u)
    (hM : M ≤ M_bar) (hx : x ∈ lipHistorySet τ E M_bar) :
    trajectorySegment τ f x u t ∈ lipHistorySet τ E M_bar := fun s₁ s₂ ↦ by
  rw [trajectorySegment_apply hτ ht hf hu s₁, trajectorySegment_apply hτ ht hf hu s₂]
  have ha : -τ ≤ t + s₁.1 := by have hs1 : -τ ≤ s₁.1 := s₁.2.1; linarith
  have hb : -τ ≤ t + s₂.1 := by have hs2 : -τ ≤ s₂.1 := s₂.2.1; linarith
  simpa [add_sub_add_left_eq_sub] using
    norm_trajectory_sub_of_mem_lipHistorySet hτ ha hb hf hu hM hx

end CanonicalTrajectoryAPI

section ConstantControlDeriv

/-- For a constant control taking value `u₀ ∈ U`, `trajectory τ f x (fun _ ↦ u₀)` has right-hand
(within `Set.Ici 0`) derivative `f (trajectory τ f x (fun _ ↦ u₀) (t - τ)) u₀` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_trajectory_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [TopologicalSpace F]
    {τ M L t : ℝ} {f : E → F → E} {U : Set F} {x : C(Set.Icc (-τ) 0, E)} {u₀ : F}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hf : IsBoundedLipschitzDynamics f U M L) (hu₀ : u₀ ∈ U) :
    HasDerivWithinAt (trajectory τ f x (fun _ ↦ u₀))
      (f (trajectory τ f x (fun _ ↦ u₀) (t - τ)) u₀) (Set.Ici 0) t := by
  let mF : MeasurableSpace F := ⊤
  have hmF : @OpensMeasurableSpace F _ mF := @OpensMeasurableSpace.mk F _ mF fun _ _ ↦ trivial
  have hu_adm : @IsAdmissibleControl F mF U (fun _ ↦ u₀) :=
    @isAdmissibleControl_const F mF U u₀ hu₀
  have hy : IsDelayedTrajectory τ f x (fun _ ↦ u₀) (trajectory τ f x (fun _ ↦ u₀)) :=
    @isDelayedTrajectory_trajectory E F _ _ _ _ _ mF hmF τ M L f U x (fun _ ↦ u₀) hτ hf hu_adm
  let y := trajectory τ f x (fun _ ↦ u₀)
  let g : ℝ → E := fun s ↦ f (y (max 0 s - τ)) u₀
  have hg_cont : Continuous g :=
    hf.continuousOn.comp_continuous
      ((hy.continuousOn.comp_continuous ((continuous_const.max continuous_id).sub continuous_const)
        fun s ↦ Set.mem_Ici.mpr (by
          have hm : (0 : ℝ) ≤ max 0 s := le_max_left 0 s
          change -τ ≤ max 0 s - τ
          linarith)).prodMk continuous_const)
      fun _ ↦ ⟨trivial, hu₀⟩
  have hderiv : HasDerivWithinAt (fun r ↦ y 0 + ∫ s in (0 : ℝ)..r, g s) (g t) (Set.Ici 0) t := by
    have hd := (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (y 0)
    simpa using hd.hasDerivWithinAt
  have heq : Set.EqOn y (fun r ↦ y 0 + ∫ s in (0 : ℝ)..r, g s) (Set.Ici 0) := fun r hr ↦ by
    change trajectory τ f x (fun _ ↦ u₀) r = y 0 + ∫ s in (0 : ℝ)..r, g s
    rw [hy.eq_integral hr]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hr] at hs; dsimp [g, y]; rw [max_eq_right hs.1]
  have hgt : g t = f (y (t - τ)) u₀ := by dsimp [g]; rw [max_eq_right ht]
  exact hgt ▸ hderiv.congr heq (heq ht)

end ConstantControlDeriv

/-! ### Semigroup Shift, Control Concatenation, and Time-Rescaling -/

section ConcatControl

/-- Concatenation of two controls `u v : ℝ → F` at switching time `t₀ : ℝ`, following `u` on
`(-∞, t₀)` and the shifted control `s ↦ v (s - t₀)` on `[t₀, ∞)`. -/
noncomputable def concatControl {F : Type*} (t₀ : ℝ) (u v : ℝ → F) : ℝ → F :=
  fun s ↦ if s < t₀ then u s else v (s - t₀)

theorem concatControl_def {F : Type*} (t₀ : ℝ) (u v : ℝ → F) :
    concatControl t₀ u v = fun s ↦ if s < t₀ then u s else v (s - t₀) := rfl

@[simp, grind =]
theorem concatControl_of_lt {F : Type*} {t₀ s : ℝ} (h : s < t₀) (u v : ℝ → F) :
    concatControl t₀ u v s = u s := by
  dsimp [concatControl]; split_ifs; rfl

@[simp, grind =]
theorem concatControl_of_ge {F : Type*} {t₀ s : ℝ} (h : t₀ ≤ s) (u v : ℝ → F) :
    concatControl t₀ u v s = v (s - t₀) := by
  dsimp [concatControl]; split_ifs with hlt
  · exact (hlt.not_ge h).elim
  · rfl

@[grind =]
theorem concatControl_add_of_nonneg {F : Type*} {t₀ r : ℝ} (hr : 0 ≤ r) (u v : ℝ → F) :
    concatControl t₀ u v (t₀ + r) = v r := by
  rw [concatControl_of_ge (le_add_of_nonneg_right hr), add_sub_cancel_left]

/-- Concatenating two admissible controls at a switching time `t₀ : ℝ` yields an admissible
control. -/
theorem IsAdmissibleControl.concatControl {F : Type*} [MeasurableSpace F] {U : Set F}
    {u v : ℝ → F} (t₀ : ℝ) (hu : IsAdmissibleControl U u) (hv : IsAdmissibleControl U v) :
    IsAdmissibleControl U (Papers.arxiv_2304_13569.concatControl t₀ u v) := by
  refine ⟨Measurable.ite measurableSet_Iio hu.measurable
    (hv.measurable.comp (measurable_id.sub_const t₀)), fun s hs ↦ ?_⟩
  by_cases hlt : s < t₀
  · rw [concatControl_of_lt hlt]; exact hu.mem_of_nonneg hs
  · rw [concatControl_of_ge (not_lt.mp hlt)]
    exact hv.mem_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))

end ConcatControl

section Semigroup

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Semigroup flow identity: starting at `trajectorySegment τ f x u t₀` under the time-shifted
control `r ↦ u (t₀ + r)` reproduces `s ↦ trajectory τ f x u (t₀ + s)` for all `s ≥ -τ`. -/
theorem trajectory_shift {τ M L t₀ s : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht₀ : 0 ≤ t₀)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) (hs : -τ ≤ s) :
    trajectory τ f (trajectorySegment τ f x u t₀) (fun r ↦ u (t₀ + r)) s =
      trajectory τ f x u (t₀ + s) := by
  let y := trajectory τ f x u
  have hy := isDelayedTrajectory_trajectory hτ hf hu (x := x)
  let yShift : ℝ → E := fun r ↦ y (t₀ + r)
  have hyShift_cont : ContinuousOn yShift (Set.Ici (-τ)) :=
    hy.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun r hr ↦ Set.mem_Ici.mpr (by have hr0 : -τ ≤ r := hr; linarith)
  have hyShift : IsDelayedTrajectory τ f (trajectorySegment τ f x u t₀)
      (fun r ↦ u (t₀ + r)) yShift := by
    refine ⟨hyShift_cont, fun r ↦ (trajectorySegment_apply hτ ht₀ hf hu r).symm, fun t ht ↦
      ⟨intervalIntegrable_caratheodory ht hf (hu.shift ht₀) hyShift_cont, ?_⟩⟩
    have hcomp : ∫ r in (0 : ℝ)..t, f (yShift (r - τ)) (u (t₀ + r)) =
        ∫ q in t₀..(t₀ + t), f (y (q - τ)) (u q) := by
      let h : ℝ → E := fun q ↦ f (y (q - τ)) (u q)
      have hfun : (fun r ↦ f (yShift (r - τ)) (u (t₀ + r))) = fun r ↦ h (t₀ + r) := by
        ext r; dsimp [h, yShift]; rw [add_sub_assoc]
      rw [hfun, intervalIntegral.integral_comp_add_left h t₀, add_zero]
    rw [hcomp]; dsimp [yShift]
    rw [add_zero]
    change trajectory τ f x u (t₀ + t) =
      trajectory τ f x u t₀ + ∫ q in t₀..(t₀ + t), f (y (q - τ)) (u q)
    rw [hy.eq_integral (add_nonneg ht₀ ht), hy.eq_integral ht₀, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (hy.intervalIntegrable ht₀)
        ((hy.intervalIntegrable ht₀).symm.trans (hy.intervalIntegrable (add_nonneg ht₀ ht)))]
  exact trajectory_eq_of_isDelayedTrajectory hτ hf (fun _ hr ↦ (hu.shift ht₀).mem_of_nonneg hr)
    hyShift hs

/-- Semigroup composition law for history segments:
`trajectorySegment` at `t₂` from `trajectorySegment` at `t₁` under shifted control equals
`trajectorySegment` at `t₁ + t₂`. -/
theorem trajectorySegment_add {τ M L t₁ t₂ : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    trajectorySegment τ f (trajectorySegment τ f x u t₁) (fun r ↦ u (t₁ + r)) t₂ =
      trajectorySegment τ f x u (t₁ + t₂) := by
  ext s
  rw [trajectorySegment_apply hτ ht₂ hf (hu.shift ht₁) s,
    trajectorySegment_apply hτ (add_nonneg ht₁ ht₂) hf hu s,
    trajectory_shift hτ ht₁ hf hu (by have hs1 : -τ ≤ s.1 := s.2.1; linarith), add_assoc]

/-- Causality of `trajectory`: if two admissible controls agree on `[0, t₀)`, then their
trajectories agree on `[-τ, t₀]`. -/
theorem trajectory_eq_of_control_eqOn {τ M L t₀ : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u₁ u₂ : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu₁ : IsAdmissibleControl U u₁) (hu₂ : IsAdmissibleControl U u₂)
    (heq : ∀ s ∈ Set.Ico 0 t₀, u₁ s = u₂ s) :
    ∀ t ∈ Set.Icc (-τ) t₀, trajectory τ f x u₁ t = trajectory τ f x u₂ t := fun t ht ↦ by
  rcases le_or_gt t 0 with ht0 | ht_pos
  · rw [trajectory_of_mem_Icc hτ hf hu₁ ⟨ht.1, ht0⟩, trajectory_of_mem_Icc hτ hf hu₂ ⟨ht.1, ht0⟩]
  · have hle := norm_sub_of_isDelayedTrajectory_le hτ hf (fun _ hs ↦ hu₁.mem_of_nonneg hs) heq
      (isDelayedTrajectory_trajectory hτ hf hu₁ (x := x))
      (isDelayedTrajectory_trajectory hτ hf hu₂ (x := x)) t ⟨ht_pos.le, ht.2⟩
    rw [sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Causality of `trajectorySegment`: if two admissible controls agree on `[0, t₀)`, then their
history segments at `t₀` coincide. -/
theorem trajectorySegment_eq_of_control_eqOn {τ M L t₀ : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u₁ u₂ : ℝ → F}
    (hτ : 0 ≤ τ) (ht₀ : 0 ≤ t₀) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu₁ : IsAdmissibleControl U u₁) (hu₂ : IsAdmissibleControl U u₂)
    (heq : ∀ s ∈ Set.Ico 0 t₀, u₁ s = u₂ s) :
    trajectorySegment τ f x u₁ t₀ = trajectorySegment τ f x u₂ t₀ := by
  ext s
  rw [trajectorySegment_apply hτ ht₀ hf hu₁ s, trajectorySegment_apply hτ ht₀ hf hu₂ s]
  exact trajectory_eq_of_control_eqOn hτ hf hu₁ hu₂ heq (t₀ + s.1)
    ⟨by have hs1 : -τ ≤ s.1 := s.2.1; linarith, by have hs2 : s.1 ≤ 0 := s.2.2; linarith⟩

/-- Up to the switching time `t₀`, `concatControl t₀ u v` produces the same trajectory as `u`. -/
theorem trajectory_concatControl_before {τ M L t₀ t : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u v : ℝ → F}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (hv : IsAdmissibleControl U v)
    (ht : t ∈ Set.Icc (-τ) t₀) :
    trajectory τ f x (concatControl t₀ u v) t = trajectory τ f x u t :=
  trajectory_eq_of_control_eqOn hτ hf (hu.concatControl t₀ hv) hu
    (fun _ hs ↦ concatControl_of_lt hs.2 u v) t ht

/-- At the switching time `t₀`, `concatControl t₀ u v` produces the same history segment as `u`. -/
theorem trajectorySegment_concatControl {τ M L t₀ : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u v : ℝ → F}
    (hτ : 0 ≤ τ) (ht₀ : 0 ≤ t₀) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (hv : IsAdmissibleControl U v) :
    trajectorySegment τ f x (concatControl t₀ u v) t₀ = trajectorySegment τ f x u t₀ :=
  trajectorySegment_eq_of_control_eqOn hτ ht₀ hf (hu.concatControl t₀ hv) hu
    fun _ hs ↦ concatControl_of_lt hs.2 u v

/-- After the switching time `t₀`, `trajectory τ f x (concatControl t₀ u v) (t₀ + s)` evolves from
`trajectorySegment τ f x u t₀` under control `v`. -/
theorem trajectory_concatControl_after {τ M L t₀ s : ℝ} {f : E → F → E} {U : Set F}
    {x : C(Set.Icc (-τ) 0, E)} {u v : ℝ → F}
    (hτ : 0 ≤ τ) (ht₀ : 0 ≤ t₀) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (hv : IsAdmissibleControl U v) (hs : -τ ≤ s) :
    trajectory τ f x (concatControl t₀ u v) (t₀ + s) =
      trajectory τ f (trajectorySegment τ f x u t₀) v s := by
  have hw := hu.concatControl t₀ hv
  rw [← trajectory_shift hτ ht₀ hf hw hs, trajectorySegment_concatControl hτ ht₀ hf hu hv]
  exact trajectory_eq_of_control_eqOn hτ hf (hw.shift ht₀) hv
    (fun r hr ↦ concatControl_add_of_nonneg hr.1 u v) s ⟨hs, le_max_right 0 s⟩

/-- Time-rescaling integral representation under a dilated control `r ↦ u (r / a)` (`a > 0`). -/
theorem trajectory_comp_div_eq_evalAtZero_add_smul_integral {τ M L a t : ℝ} {f : E → F → E}
    {U : Set F} {x : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ha : 0 < a) (ht : 0 ≤ t)
    (hf : IsBoundedLipschitzDynamics f U M L) (hu : IsAdmissibleControl U u) :
    trajectory τ f x (fun r ↦ u (r / a)) (a * t) =
      evalAtZero x +
        a • ∫ s in (0 : ℝ)..t,
          f (trajectory τ f x (fun r ↦ u (r / a)) (a * s - τ)) (u s) := by
  have hu_div : IsAdmissibleControl U (fun r ↦ u (r / a)) := by
    simpa [div_eq_inv_mul] using hu.comp_mul_nonneg (inv_nonneg.mpr ha.le)
  have hy := isDelayedTrajectory_trajectory hτ hf hu_div (x := x)
  rw [hy.eq_integral (mul_nonneg ha.le ht), hy.eval_zero hτ]; congr 1
  let g : ℝ → E := fun r ↦ f (trajectory τ f x (fun r ↦ u (r / a)) (r - τ)) (u (r / a))
  have hcomp := intervalIntegral.integral_comp_mul_left g ha.ne' (a := 0) (b := t)
  have hfun : (fun s ↦ g (a * s)) =
      fun s ↦ f (trajectory τ f x (fun r ↦ u (r / a)) (a * s - τ)) (u s) := by
    ext s; dsimp [g]; rw [mul_div_cancel_left₀ s ha.ne']
  have hcomp' : a • ∫ s in (0 : ℝ)..t,
      f (trajectory τ f x (fun r ↦ u (r / a)) (a * s - τ)) (u s) =
      ∫ r in (0 : ℝ)..(a * t), g r := by
    rw [← hfun, hcomp, mul_zero, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  exact hcomp'.symm

end Semigroup

/-! ### Grönwall First- and Second-Difference Trajectory Bounds -/

section GronwallBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Grönwall first-difference sensitivity bound with respect to initial histories:
`‖trajectory τ f x₁ u t - trajectory τ f x₂ u t‖ ≤ (1 + L * τ) * exp (L * t) * ‖x₁ - x₂‖`. -/
theorem norm_trajectory_sub_le {τ M L t : ℝ} {f : E → F → E} {U : Set F} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (x₁ x₂ : C(Set.Icc (-τ) 0, E)) :
    ‖trajectory τ f x₁ u t - trajectory τ f x₂ u t‖ ≤
      (1 + L * τ) * Real.exp (L * t) * ‖x₁ - x₂‖ :=
  norm_sub_of_isDelayedTrajectory_le hτ hf (fun _ hs ↦ hu.mem_of_nonneg hs) (fun _ _ ↦ rfl)
    (isDelayedTrajectory_trajectory hτ hf hu) (isDelayedTrajectory_trajectory hτ hf hu)
    t ⟨ht, le_rfl⟩

/-- Uniform norm sensitivity bound on history segments `trajectorySegment`:
`‖trajectorySegment τ f x₁ u t - trajectorySegment τ f x₂ u t‖ ≤
(1 + L * τ) * exp (L * t) * ‖x₁ - x₂‖`. -/
theorem norm_trajectorySegment_sub_le {τ M L t : ℝ} {f : E → F → E} {U : Set F} {u : ℝ → F}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (x₁ x₂ : C(Set.Icc (-τ) 0, E)) :
    ‖trajectorySegment τ f x₁ u t - trajectorySegment τ f x₂ u t‖ ≤
      (1 + L * τ) * Real.exp (L * t) * ‖x₁ - x₂‖ := by
  have hL_pos : 0 < L := hf.L_pos
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  change ‖trajectorySegment τ f x₁ u t s - trajectorySegment τ f x₂ u t s‖ ≤ _
  rw [trajectorySegment_apply hτ ht hf hu s, trajectorySegment_apply hτ ht hf hu s]
  rcases lt_or_ge (t + s.1) 0 with hneg | hnonneg
  · have hs1 : -τ ≤ s.1 := s.2.1
    have hmem : t + s.1 ∈ Set.Icc (-τ) 0 := ⟨by linarith, hneg.le⟩
    rw [trajectory_of_mem_Icc hτ hf hu hmem, trajectory_of_mem_Icc hτ hf hu hmem]
    have hLτ : 0 ≤ L * τ := mul_nonneg hL_pos.le hτ
    have hexp : 1 ≤ Real.exp (L * t) := Real.one_le_exp (mul_nonneg hL_pos.le ht)
    have h1 : 1 ≤ (1 + L * τ) * Real.exp (L * t) := by nlinarith
    exact (ContinuousMap.norm_coe_le_norm (x₁ - x₂) ⟨t + s.1, hmem⟩).trans
      (by simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (x₁ - x₂)))
  · have hsub := norm_trajectory_sub_le hτ hnonneg hf hu x₁ x₂
    have hexp_le : Real.exp (L * (t + s.1)) ≤ Real.exp (L * t) := by
      gcongr; linarith [s.2.2]
    have hpref : 0 ≤ (1 + L * τ) := by positivity
    calc ‖trajectory τ f x₁ u (t + s.1) - trajectory τ f x₂ u (t + s.1)‖
        ≤ (1 + L * τ) * Real.exp (L * (t + s.1)) * ‖x₁ - x₂‖ := hsub
      _ ≤ (1 + L * τ) * Real.exp (L * t) * ‖x₁ - x₂‖ := by
          gcongr

/-- Grönwall second-difference bound for delayed trajectories under local uniform $C^{1,1}$
midpoint regularity of `f` in the state variable. -/
theorem norm_trajectory_second_diff_le {τ M L T₀ k₂ R t : ℝ} {f : E → F → E} {U : Set F}
    {x h : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hT₀ : 0 ≤ T₀) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (hk₂ : 0 ≤ k₂)
    (hmid : ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R, ∀ v ∈ U,
      ‖f z₁ v + f z₂ v - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) v‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2)
    (hy_minus : ∀ s ∈ Set.Icc (-τ) T₀, trajectory τ f (x - h) u s ∈ Metric.closedBall 0 R)
    (hy_plus : ∀ s ∈ Set.Icc (-τ) T₀, trajectory τ f (x + h) u s ∈ Metric.closedBall 0 R)
    (ht : t ∈ Set.Icc 0 T₀) :
    ‖trajectory τ f (x - h) u t + trajectory τ f (x + h) u t - 2 • trajectory τ f x u t‖ ≤
      4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) * Real.exp (L * T₀) *
        ‖h‖ ^ 2 := by
  let y₁ := trajectory τ f (x - h) u
  let y₂ := trajectory τ f (x + h) u
  let y := trajectory τ f x u
  have hy₁ := isDelayedTrajectory_trajectory hτ hf hu (x := x - h)
  have hy₂ := isDelayedTrajectory_trajectory hτ hf hu (x := x + h)
  have hy := isDelayedTrajectory_trajectory hτ hf hu (x := x)
  let w : ℝ → ℝ := fun s ↦ ‖y₁ s + y₂ s - 2 • y s‖
  let q : ℝ → ℝ := fun s ↦ k₂ * ‖y₁ s - y₂ s‖ ^ 2
  have hw_cont : ContinuousOn w (Set.Ici (-τ)) :=
    ((hy₁.continuousOn.add hy₂.continuousOn).sub (hy.continuousOn.const_smul (2 : ℕ))).norm
  have hq_cont : ContinuousOn q (Set.Ici (-τ)) :=
    continuousOn_const.mul (((hy₁.continuousOn.sub hy₂.continuousOn).norm).pow 2)
  have hw_hist : ∀ s ∈ Set.Icc (-τ) 0, w s = 0 := fun s hs ↦ by
    dsimp [w, y₁, y₂, y]
    rw [trajectory_of_mem_Icc hτ hf hu hs, trajectory_of_mem_Icc hτ hf hu hs,
      trajectory_of_mem_Icc hτ hf hu hs]
    have hzero : (x - h) ⟨s, hs⟩ + (x + h) ⟨s, hs⟩ - 2 • x ⟨s, hs⟩ = 0 := by simp [two_smul]
    rw [hzero, norm_zero]
  have hq_hist : ∀ s ∈ Set.Icc (-τ) 0, q s ≤ 4 * k₂ * ‖h‖ ^ 2 := fun s hs ↦ by
    dsimp [q, y₁, y₂]
    rw [trajectory_of_mem_Icc hτ hf hu hs, trajectory_of_mem_Icc hτ hf hu hs]
    have hdiff : (x - h) ⟨s, hs⟩ - (x + h) ⟨s, hs⟩ = (-2 : ℝ) • h ⟨s, hs⟩ := by
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply]; module
    have hle : ‖(-2 : ℝ) • h ⟨s, hs⟩‖ ≤ 2 * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), neg_neg]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h ⟨s, hs⟩) two_pos.le
    rw [hdiff]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) hk₂).trans_eq
      (by ring)
  have hL_pos : 0 < L := hf.L_pos
  have hq_pos : ∀ s ∈ Set.Icc 0 T₀,
      q s ≤ 4 * k₂ * (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * ‖h‖ ^ 2 := fun s hs ↦ by
    have hxh_norm : ‖(x - h) - (x + h)‖ = 2 * ‖h‖ := by
      have hxh : (x - h) - (x + h) = (-2 : ℝ) • h := by module
      rw [hxh, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), neg_neg]
    have hsub : ‖y₁ s - y₂ s‖ ≤ 2 * (1 + L * τ) * Real.exp (L * T₀) * ‖h‖ := by
      calc ‖y₁ s - y₂ s‖
          ≤ (1 + L * τ) * Real.exp (L * s) * (2 * ‖h‖) := by
            rw [← hxh_norm]; exact norm_trajectory_sub_le hτ hs.1 hf hu (x - h) (x + h)
        _ = 2 * (1 + L * τ) * Real.exp (L * s) * ‖h‖ := by ring
        _ ≤ 2 * (1 + L * τ) * Real.exp (L * T₀) * ‖h‖ := by
            have h1 : 0 ≤ 2 * (1 + L * τ) := by positivity
            gcongr; exact hs.2
    dsimp [q]
    calc k₂ * ‖y₁ s - y₂ s‖ ^ 2
        ≤ k₂ * (2 * (1 + L * τ) * Real.exp (L * T₀) * ‖h‖) ^ 2 := by gcongr
      _ = 4 * k₂ * (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * ‖h‖ ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
          have htwo : (2 : ℕ) * (L * T₀) = 2 * L * T₀ := by ring
          rw [htwo]; ring
  let C₀ : ℝ := 4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) * ‖h‖ ^ 2
  have hgr : ∀ r ∈ Set.Icc 0 T₀, w r ≤ C₀ + L * ∫ s in (0 : ℝ)..r, w s := fun r hr ↦ by
    have hint₁ := hy₁.intervalIntegrable hr.1
    have hint₂ := hy₂.intervalIntegrable hr.1
    have hint := hy.intervalIntegrable hr.1
    have hint_2 : IntervalIntegrable (fun s ↦ 2 • f (y (s - τ)) (u s)) MeasureTheory.volume 0 r :=
      by simpa [two_smul] using hint.add hint
    have hw_eq : y₁ r + y₂ r - 2 • y r =
        ∫ s in (0 : ℝ)..r, (f (y₁ (s - τ)) (u s) + f (y₂ (s - τ)) (u s) -
          2 • f (y (s - τ)) (u s)) := by
      have h0_zero : y₁ 0 + y₂ 0 - 2 • y 0 = 0 := by
        dsimp [y₁, y₂, y]
        rw [hy₁.eval_zero hτ, hy₂.eval_zero hτ, hy.eval_zero hτ, evalAtZero_sub, evalAtZero_add,
          two_smul]; abel
      have h_int_2 : ∫ s in (0 : ℝ)..r, 2 • f (y (s - τ)) (u s) =
          2 • ∫ s in (0 : ℝ)..r, f (y (s - τ)) (u s) := by
        simp only [two_smul]
        exact intervalIntegral.integral_add hint hint
      rw [intervalIntegral.integral_sub (hint₁.add hint₂) hint_2,
        intervalIntegral.integral_add hint₁ hint₂, h_int_2]
      dsimp [y₁, y₂, y]
      rw [hy₁.eq_integral hr.1, hy₂.eq_integral hr.1, hy.eq_integral hr.1, smul_add]
      calc (trajectory τ f (x - h) u 0 + ∫ s in (0 : ℝ)..r, f (y₁ (s - τ)) (u s)) +
              (trajectory τ f (x + h) u 0 + ∫ s in (0 : ℝ)..r, f (y₂ (s - τ)) (u s)) -
              (2 • trajectory τ f x u 0 + 2 • ∫ s in (0 : ℝ)..r, f (y (s - τ)) (u s))
          = (y₁ 0 + y₂ 0 - 2 • y 0) +
              ((∫ s in (0 : ℝ)..r, f (y₁ (s - τ)) (u s)) +
                (∫ s in (0 : ℝ)..r, f (y₂ (s - τ)) (u s)) -
                2 • ∫ s in (0 : ℝ)..r, f (y (s - τ)) (u s)) := by dsimp [y₁, y₂, y]; abel
        _ = _ := by rw [h0_zero, zero_add]
    have hint_q : IntervalIntegrable (fun s ↦ q (s - τ)) MeasureTheory.volume 0 r :=
      (hq_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
        rw [Set.uIcc_of_le hr.1] at hs; have hs1 : 0 ≤ s := hs.1
        change -τ ≤ s - τ; linarith).intervalIntegrable
    have hint_w : IntervalIntegrable (fun s ↦ L * w (s - τ)) MeasureTheory.volume 0 r :=
      (continuousOn_const.mul (hw_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
        rw [Set.uIcc_of_le hr.1] at hs; have hs1 : 0 ≤ s := hs.1
        change -τ ≤ s - τ; linarith)).intervalIntegrable
    have hpt : ∀ s ∈ Set.Icc 0 r,
        ‖f (y₁ (s - τ)) (u s) + f (y₂ (s - τ)) (u s) - 2 • f (y (s - τ)) (u s)‖ ≤
          q (s - τ) + L * w (s - τ) := fun s hs ↦ by
      let m := (1 / 2 : ℝ) • (y₁ (s - τ) + y₂ (s - τ))
      have hs_mem : s - τ ∈ Set.Icc (-τ) T₀ := ⟨by linarith [hs.1], by linarith [hs.2, hr.2]⟩
      have hu_mem : u s ∈ U := hu.mem_of_nonneg hs.1
      have hsplit : f (y₁ (s - τ)) (u s) + f (y₂ (s - τ)) (u s) - 2 • f (y (s - τ)) (u s) =
          (f (y₁ (s - τ)) (u s) + f (y₂ (s - τ)) (u s) - 2 • f m (u s)) +
            (2 : ℝ) • (f m (u s) - f (y (s - τ)) (u s)) := by simp only [two_smul, smul_sub]; abel
      have hm_diff : m - y (s - τ) = (1 / 2 : ℝ) • (y₁ (s - τ) + y₂ (s - τ) - 2 • y (s - τ)) := by
        dsimp [m]; rw [two_smul]; module
      have h2_bound : ‖(2 : ℝ) • (f m (u s) - f (y (s - τ)) (u s))‖ ≤ L * w (s - τ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg two_pos.le]
        exact (mul_le_mul_of_nonneg_left (hf.norm_sub_le _ _ hu_mem) two_pos.le).trans_eq (by
          rw [hm_diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          dsimp [w]; ring)
      rw [hsplit]
      exact (norm_add_le _ _).trans
        (add_le_add (hmid _ (hy_minus _ hs_mem) _ (hy_plus _ hs_mem) _ hu_mem) h2_bound)
    have h1 : w r ≤ (∫ s in (0 : ℝ)..r, q (s - τ)) + L * ∫ s in (0 : ℝ)..r, w (s - τ) := by
      dsimp [w]
      rw [hw_eq, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hint_q hint_w]
      exact (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        (intervalIntegral.integral_mono_on hr.1 ((hint₁.add hint₂).sub hint_2).norm
          (hint_q.add hint_w) hpt)
    have hdelay_w := integral_sub_delay_le hτ hr.1 hw_cont fun _ _ ↦ norm_nonneg _
    have hist_w : ∫ s in (-τ)..0, w s = 0 := by
      have hcongr : ∫ s in (-τ)..0, w s = ∫ _ in (-τ)..0, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le (neg_nonpos.mpr hτ)] at hs; exact hw_hist s hs
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hist_w, zero_add] at hdelay_w
    have hdelay_q := integral_sub_delay_le hτ hr.1 hq_cont fun _ _ ↦ by dsimp [q]; positivity
    have hist_q : ∫ s in (-τ)..0, q s ≤ 4 * k₂ * τ * ‖h‖ ^ 2 := by
      have hle := intervalIntegral.integral_mono_on (neg_nonpos.mpr hτ)
        (hq_cont.mono fun s hs ↦ by
          rw [Set.uIcc_of_le (neg_nonpos.mpr hτ)] at hs
          exact Set.mem_Ici.mpr hs.1).intervalIntegrable
        (intervalIntegrable_const (μ := MeasureTheory.volume)) hq_hist
      simp only [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul] at hle
      exact hle.trans_eq (by ring)
    have hpos_q : ∫ s in (0 : ℝ)..r, q s ≤
        4 * k₂ * (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀ * ‖h‖ ^ 2 := by
      have hle := intervalIntegral.integral_mono_on hr.1
        (hq_cont.mono fun s hs ↦ by
          rw [Set.uIcc_of_le hr.1] at hs
          exact Set.mem_Ici.mpr (by linarith [hs.1])).intervalIntegrable
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        fun s hs ↦ hq_pos s ⟨hs.1, hs.2.trans hr.2⟩
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_right hr.2 (by positivity)).trans_eq (by ring))
    have hq_tot : ∫ s in (0 : ℝ)..r, q (s - τ) ≤ C₀ := by dsimp [C₀]; linarith
    linarith [mul_le_mul_of_nonneg_left hdelay_w hf.L_pos.le]
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral
    (hw_cont.mono fun s hs ↦ Set.mem_Ici.mpr (by linarith [hs.1])) hf.L_pos.le hgr t ht
  rw [sub_zero] at hle
  have hexp_le : Real.exp (L * t) ≤ Real.exp (L * T₀) := by gcongr; exact ht.2
  calc w t ≤ C₀ * Real.exp (L * t) := hle
    _ ≤ C₀ * Real.exp (L * T₀) := mul_le_mul_of_nonneg_left hexp_le hC₀_nonneg
    _ = 4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) *
          Real.exp (L * T₀) * ‖h‖ ^ 2 := by dsimp [C₀]; ring

/-- Uniform-norm second-difference bound on history segments `trajectorySegment` under local
uniform $C^{1,1}$ midpoint regularity of `f` in state. -/
theorem norm_trajectorySegment_second_diff_le {τ M L T₀ k₂ R t : ℝ} {f : E → F → E} {U : Set F}
    {x h : C(Set.Icc (-τ) 0, E)} {u : ℝ → F}
    (hτ : 0 ≤ τ) (hT₀ : 0 ≤ T₀) (hf : IsBoundedLipschitzDynamics f U M L)
    (hu : IsAdmissibleControl U u) (hk₂ : 0 ≤ k₂)
    (hmid : ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R, ∀ v ∈ U,
      ‖f z₁ v + f z₂ v - 2 • f ((1 / 2 : ℝ) • (z₁ + z₂)) v‖ ≤ k₂ * ‖z₁ - z₂‖ ^ 2)
    (hy_minus : ∀ s ∈ Set.Icc (-τ) T₀, trajectory τ f (x - h) u s ∈ Metric.closedBall 0 R)
    (hy_plus : ∀ s ∈ Set.Icc (-τ) T₀, trajectory τ f (x + h) u s ∈ Metric.closedBall 0 R)
    (ht : t ∈ Set.Icc 0 T₀) :
    ‖trajectorySegment τ f (x - h) u t + trajectorySegment τ f (x + h) u t -
        2 • trajectorySegment τ f x u t‖ ≤
      4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) * Real.exp (L * T₀) *
        ‖h‖ ^ 2 := by
  have hL_pos : 0 < L := hf.L_pos
  have hC₀_nonneg : 0 ≤ 4 * k₂ * (τ + (1 + L * τ) ^ 2 * Real.exp (2 * L * T₀) * T₀) *
      Real.exp (L * T₀) := by positivity
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  change ‖trajectorySegment τ f (x - h) u t s + trajectorySegment τ f (x + h) u t s -
      2 • trajectorySegment τ f x u t s‖ ≤ _
  rw [trajectorySegment_apply hτ ht.1 hf hu s, trajectorySegment_apply hτ ht.1 hf hu s,
    trajectorySegment_apply hτ ht.1 hf hu s]
  rcases lt_or_ge (t + s.1) 0 with hneg | hnonneg
  · have hs1 : -τ ≤ s.1 := s.2.1
    have ht1 : 0 ≤ t := ht.1
    have hmem : t + s.1 ∈ Set.Icc (-τ) 0 := ⟨by linarith, hneg.le⟩
    rw [trajectory_of_mem_Icc hτ hf hu hmem, trajectory_of_mem_Icc hτ hf hu hmem,
      trajectory_of_mem_Icc hτ hf hu hmem]
    have hzero : (x - h) ⟨t + s.1, hmem⟩ + (x + h) ⟨t + s.1, hmem⟩ -
        2 • x ⟨t + s.1, hmem⟩ = 0 := by simp [two_smul]
    rw [hzero, norm_zero]
    positivity
  · exact norm_trajectory_second_diff_le hτ hT₀ hf hu hk₂ hmid hy_minus hy_plus
      ⟨hnonneg, by linarith [s.2.2, ht.2]⟩

end GronwallBounds

end Papers.arxiv_2304_13569
