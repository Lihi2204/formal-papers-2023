module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09239.ProcessContours

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuity of Hitting-Time Distributions and Existence of Directional Thresholds

This module formalizes the hitting-time distribution functions, running directional maxima,
tail-integral expectation identity, threshold continuity, and well-definedness of the directional
quantile and return-period thresholds from Section 5 (`\label{sec:existence}`) of Åsmund Hausken
Sande, *Convex Environmental Contours for Non-Stationary Processes* (`arXiv:2305.09239`):

- Half-space hitting-time cumulative distribution function
  $F_b^u(t) = \mathbb{P}(\tau_{\Pi^+(u, b)} \le t)$ (`halfSpaceHittingCDF`) and expected hitting
  time $\mathcal{T}_u(b) = \mathbb{E}[\tau_{\Pi^+(u, b)}]$ (`halfSpaceMeanHittingTime`).
- Extended-real running directional maximum
  $\phi_t^u = \sup_{s \in [0, t]} \langle V_s, u \rangle$ (`runningMaxProj`), running Euclidean
  norm maximum $\phi_t^\infty = \sup_{s \in [0, t]} \|V_s\|$ (`runningMaxNorm`), and the atomless
  running-maximum condition
  $\mathbb{P}(\phi_t^u = b) = 0$ (`HasContinuousRunningMax`, `\label{axiom:contmax}`), together
  with a discrete-time sufficient criterion (`hasContinuousRunningMax_piecewiseConstProcess`).
- Lemma `\label{lem:phieq}`: Cavalieri tail-probability expectation formula
  $\mathcal{T}_u(b) = \int_0^\infty (1 - F_b^u(t))\,dt$ (`halfSpaceMeanHittingTime_eq_lintegral`)
  and equivalence $F_b^u(t) = \mathbb{P}(\phi_t^u \ge b) = \mathbb{P}(\phi_t^u > b)$ under
  `HasContinuousRunningMax` and right-continuity (`halfSpaceHittingCDF_eq_prob_runningMaxProj_ge`,
  `halfSpaceHittingCDF_eq_prob_runningMaxProj_gt`).
- Theorem `\label{thm:Fbtcont}` and its converse remark: antitonicity, continuity in $b$, and
  asymptotic limits $\lim_{b \to \infty} F_b^u(t) = 0$ and $\lim_{b \to -\infty} F_b^u(t) = 1$
  (`continuous_halfSpaceHittingCDF`, `tendsto_halfSpaceHittingCDF_atTop`,
  `tendsto_halfSpaceHittingCDF_atBot`, `hasContinuousRunningMax_of_continuous_tendsto`), implying
  attainability of the directional quantile threshold $C_Q(u)$ (`quantileThreshold_attained`).
- Continuity and boundary limits of $\mathcal{T}_u(b)$ on $(-\infty, b_u^*)$
  (`continuousOn_toReal_halfSpaceMeanHittingTime`, `tendsto_halfSpaceMeanHittingTime_atBot`,
  `tendsto_halfSpaceMeanHittingTime_nhdsLT`), implying attainability of the directional
  return-period threshold $C_T(u)$ for every $t_r \in (0, \infty)$
  (`returnPeriodThreshold_attained`).

## Main declarations

- `halfSpaceHittingCDF`, `halfSpaceMeanHittingTime`: hitting-time CDF $F_b^u(t)$ and expected
  hitting time $\mathcal{T}_u(b)$ for the upper half-space $\Pi^+(u, b)$.
- `runningMaxProj`, `runningMaxNorm`, `HasContinuousRunningMax`: running directional maximum
  $\phi_t^u$, running norm maximum $\phi_t^\infty$, and the continuous running-maximum condition.
- `halfSpaceMeanHittingTime_eq_lintegral`, `halfSpaceHittingCDF_eq_prob_runningMaxProj_ge`:
  tail-probability expectation identity and CDF-maximum equivalence (`\label{lem:phieq}`).
- `continuous_halfSpaceHittingCDF`, `tendsto_halfSpaceHittingCDF_atTop`,
  `tendsto_halfSpaceHittingCDF_atBot`, `quantileThreshold_attained`: continuity and limits of
  $F_b^u(t)$ (`\label{thm:Fbtcont}`) and attainability of $C_Q(u)$.
- `continuousOn_toReal_halfSpaceMeanHittingTime`, `tendsto_halfSpaceMeanHittingTime_atBot`,
  `tendsto_halfSpaceMeanHittingTime_nhdsLT`, `returnPeriodThreshold_attained`: continuity and
  limits of $\mathcal{T}_u(b)$ and attainability of $C_T(u)$.

## Source correspondence

Source paper: `main.tex` (`arXiv:2305.09239`).

- `\label{sec:existence}` (definitions): `halfSpaceHittingCDF`, `halfSpaceMeanHittingTime`,
  `runningMaxProj`, `runningMaxNorm`, `HasContinuousRunningMax`,
  `hasContinuousRunningMax_piecewiseConstProcess`.
- `\label{lem:phieq}`: `halfSpaceMeanHittingTime_eq_lintegral`,
  `halfSpaceHittingCDF_eq_prob_runningMaxProj_ge`,
  `halfSpaceHittingCDF_eq_prob_runningMaxProj_gt`,
  `halfSpaceHittingCDF_piecewiseConstProcess_eq_prob_runningMaxProj_ge`.
- `\label{thm:Fbtcont}` and Remark (lines 639–642): `halfSpaceHittingCDF_anti_threshold`,
  `continuous_halfSpaceHittingCDF`, `tendsto_halfSpaceHittingCDF_atTop`,
  `tendsto_halfSpaceHittingCDF_atBot`, `hasContinuousRunningMax_of_continuous_tendsto`,
  `quantileThreshold_attained`.
- Section 5 Proposition (lines 647–686): `halfSpaceMeanHittingTime_mono`,
  `continuousOn_toReal_halfSpaceMeanHittingTime`, `tendsto_halfSpaceMeanHittingTime_atBot`,
  `tendsto_halfSpaceMeanHittingTime_nhdsLT`, `returnPeriodThreshold_attained`.

## Formalization notes

- Path right-continuity at $t > 0$ — satisfied automatically by càdlàg paths and discrete
  piecewise-constant processes, as noted in Section 3 of `arXiv:2305.09239` — ensures that
  $\tau_{\Pi^+(u, b)} = t$ implies $\phi_t^u \ge b$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_09239

/-! ### 1. Half-space hitting CDF, expected hitting time, and running maxima -/

section RunningMaxDefs

variable {Ω : Type*} {d : ℕ}

/-- Extended-real running directional maximum
$\phi_t^u(\omega) = \sup_{s \in [0, t]} \langle V_s(\omega), u \rangle$ over $[0, t]$. -/
noncomputable def runningMaxProj (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EReal :=
  sSup ((fun s : ℝ≥0 ↦ ((⟪V s ω, u⟫_ℝ : ℝ) : EReal)) '' Set.Icc 0 t)

/-- Definitional unfolding of `runningMaxProj`. -/
theorem runningMaxProj_def (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    runningMaxProj V u t ω =
      sSup ((fun s : ℝ≥0 ↦ ((⟪V s ω, u⟫_ℝ : ℝ) : EReal)) '' Set.Icc 0 t) := (rfl)

/-- Extended-real running Euclidean norm maximum
$\phi_t^\infty(\omega) = \sup_{s \in [0, t]} \|V_s(\omega)\|$ over $[0, t]$. -/
noncomputable def runningMaxNorm (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) : EReal :=
  sSup ((fun s : ℝ≥0 ↦ ((‖V s ω‖ : ℝ) : EReal)) '' Set.Icc 0 t)

/-- Definitional unfolding of `runningMaxNorm`. -/
theorem runningMaxNorm_def (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) :
    runningMaxNorm V t ω =
      sSup ((fun s : ℝ≥0 ↦ ((‖V s ω‖ : ℝ) : EReal)) '' Set.Icc 0 t) := (rfl)

end RunningMaxDefs

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Cumulative distribution function $F_b^u(t) = \mathbb{P}(\tau_{\Pi^+(u, b)} \le t)$ of the
first hitting time of the upper half-space $\Pi^+(u, b)$ at time horizon $t \ge 0$. -/
noncomputable def halfSpaceHittingCDF (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (t : ℝ≥0) : ℝ :=
  P.real {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)}

/-- Definitional unfolding of `halfSpaceHittingCDF`. -/
theorem halfSpaceHittingCDF_def (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (t : ℝ≥0) :
    halfSpaceHittingCDF P V u b t =
      P.real {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)} := (rfl)

/-- Expected first hitting time $\mathcal{T}_u(b) = \mathbb{E}[\tau_{\Pi^+(u, b)}]$ of the upper
half-space $\Pi^+(u, b)$, valued in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def halfSpaceMeanHittingTime (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, firstHittingTime V (upperHalfSpace u b) ω ∂P

/-- Definitional unfolding of `halfSpaceMeanHittingTime`. -/
theorem halfSpaceMeanHittingTime_def (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    halfSpaceMeanHittingTime P V u b =
      ∫⁻ ω, firstHittingTime V (upperHalfSpace u b) ω ∂P := (rfl)

/-- Atomless running directional maximum condition (`\label{axiom:contmax}`): for every unit
direction $u \in S^{d-1}$, time horizon $t > 0$, and extended threshold
$b \in \mathbb{R} \cup \{\pm\infty\}$, $\mathbb{P}(\phi_t^u = b) = 0$. -/
def HasContinuousRunningMax (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop :=
  ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ∀ (t : ℝ≥0), 0 < t → ∀ (b : EReal), P {ω | runningMaxProj V u t ω = b} = 0

/-- Definitional unfolding of `HasContinuousRunningMax`. -/
theorem hasContinuousRunningMax_def (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    HasContinuousRunningMax V P ↔
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ (t : ℝ≥0), 0 < t → ∀ (b : EReal), P {ω | runningMaxProj V u t ω = b} = 0 :=
  Iff.rfl

/-- `halfSpaceHittingCDF` is always nonnegative. -/
theorem halfSpaceHittingCDF_nonneg (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (t : ℝ≥0) :
    0 ≤ halfSpaceHittingCDF P V u b t :=
  measureReal_nonneg

/-- On a probability space, `halfSpaceHittingCDF` is bounded above by `1`. -/
theorem halfSpaceHittingCDF_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (t : ℝ≥0) :
    halfSpaceHittingCDF P V u b t ≤ 1 := by
  rw [halfSpaceHittingCDF_def, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P))

/-- `halfSpaceHittingCDF` is antitone in the threshold $b$: raising $b$ delays hitting
$\Pi^+(u, b)$. -/
theorem halfSpaceHittingCDF_anti_threshold (P : Measure Ω) [IsFiniteMeasure P]
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    Antitone (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) := by
  intro b₁ b₂ hb
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  exact (firstHittingTime_anti (upperHalfSpace_anti u hb) ω).trans hω

/-- `halfSpaceHittingCDF` is monotone in the time horizon $t$. -/
theorem halfSpaceHittingCDF_mono_time (P : Measure Ω) [IsFiniteMeasure P]
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Monotone (fun t : ℝ≥0 ↦ halfSpaceHittingCDF P V u b t) := by
  intro t₁ t₂ ht
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  exact hω.trans (ENNReal.coe_le_coe.mpr ht)

/-- `halfSpaceMeanHittingTime` is monotone in the threshold $b$. -/
theorem halfSpaceMeanHittingTime_mono (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    Monotone (halfSpaceMeanHittingTime P V u) := by
  intro b₁ b₂ hb
  exact lintegral_mono fun ω ↦ firstHittingTime_anti (upperHalfSpace_anti u hb) ω

/-- Complement probability identity $1 - F_b^u(t) = \mathbb{P}(\tau_{\Pi^+(u, b)} > t)$ on a
probability space when the hitting event is measurable. -/
theorem one_sub_halfSpaceHittingCDF (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {b : ℝ} {t : ℝ≥0}
    (hmeas : MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)}) :
    1 - halfSpaceHittingCDF P V u b t =
      P.real {ω | (t : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω} := by
  have hcompl :
      {ω | (t : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω} =
        {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [halfSpaceHittingCDF_def, hcompl, probReal_compl_eq_one_sub hmeas]

end Definitions

/-! ### 2. Running-maximum properties and discrete-time sufficiency -/

section RunningMax

variable {Ω : Type*} {d : ℕ}

/-- `runningMaxProj V u t ω ≤ b` holds if and only if $\langle V_s(\omega), u \rangle \le b$ for
all $s \in [0, t]$. -/
theorem runningMaxProj_le_coe_iff {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {ω : Ω} {b : ℝ} :
    runningMaxProj V u t ω ≤ (b : EReal) ↔
      ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ⟪V s ω, u⟫_ℝ ≤ b := by
  rw [runningMaxProj_def, sSup_le_iff]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    EReal.coe_le_coe_iff]

/-- `b < runningMaxProj V u t ω` holds if and only if $b < \langle V_s(\omega), u \rangle$ for
some $s \in [0, t]$. -/
theorem coe_lt_runningMaxProj_iff {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {ω : Ω} {b : ℝ} :
    (b : EReal) < runningMaxProj V u t ω ↔
      ∃ s ∈ Set.Icc (0 : ℝ≥0) t, b < ⟪V s ω, u⟫_ℝ := by
  rw [← not_le, runningMaxProj_le_coe_iff]
  push Not
  rfl

/-- Lower bound on `runningMaxProj` from any sample $s \in [0, t]$. -/
theorem coe_le_runningMaxProj_of_mem {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t s : ℝ≥0} (hs : s ∈ Set.Icc 0 t) (ω : Ω) :
    ((⟪V s ω, u⟫_ℝ : ℝ) : EReal) ≤ runningMaxProj V u t ω :=
  le_sSup ⟨s, hs, rfl⟩

/-- Because $0 \in [0, t]$, `runningMaxProj V u t ω` never takes the value $\bot$. -/
theorem runningMaxProj_ne_bot (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    runningMaxProj V u t ω ≠ ⊥ := by
  have hle := coe_le_runningMaxProj_of_mem (V := V) (u := u) (left_mem_Icc.mpr t.2) ω
  intro hbot
  rw [hbot] at hle
  exact not_le.mpr (EReal.bot_lt_coe _) hle

private lemma runningMaxProj_eq_coe_of_ne_top {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {ω : Ω}
    (htop : runningMaxProj V u t ω ≠ ⊤) :
    ∃ y : ℝ, runningMaxProj V u t ω = (y : EReal) := by
  cases hval : runningMaxProj V u t ω using EReal.rec with
  | bot => exact absurd hval (runningMaxProj_ne_bot V u t ω)
  | top => exact absurd hval htop
  | coe y => exact ⟨y, rfl⟩

/-- If `(b : EReal) < runningMaxProj V u t ω`, then $\tau_{\Pi^+(u, b)}(\omega) \le t$. -/
theorem firstHittingTime_le_of_coe_lt_runningMaxProj
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {ω : Ω} {b : ℝ}
    (hlt : (b : EReal) < runningMaxProj V u t ω) :
    firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞) := by
  obtain ⟨s, hs, hbs⟩ := coe_lt_runningMaxProj_iff.mp hlt
  have hmem : V s ω ∈ upperHalfSpace u b := by
    rw [mem_upperHalfSpace, real_inner_comm]
    exact hbs.le
  exact (firstHittingTime_le_of_mem hmem).trans (ENNReal.coe_le_coe.mpr hs.2)

/-- If $\tau_{\Pi^+(u, b)}(\omega) < t$, then `(b : EReal) ≤ runningMaxProj V u t ω`. -/
theorem coe_le_runningMaxProj_of_firstHittingTime_lt
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {ω : Ω} {b : ℝ}
    (hlt : firstHittingTime V (upperHalfSpace u b) ω < (t : ℝ≥0∞)) :
    (b : EReal) ≤ runningMaxProj V u t ω := by
  obtain ⟨s, hs, hsF⟩ := firstHittingTime_lt_iff.mp hlt
  rw [mem_upperHalfSpace, real_inner_comm] at hsF
  exact (EReal.coe_le_coe_iff.mpr hsF).trans
    (coe_le_runningMaxProj_of_mem (Ico_subset_Icc_self hs) ω)

/-- Under right-continuity of $s \mapsto V_s(\omega)$ at $t$, $\tau_{\Pi^+(u, b)}(\omega) \le t$
implies `(b : EReal) ≤ runningMaxProj V u t ω`. -/
theorem coe_le_runningMaxProj_of_firstHittingTime_le
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {ω : Ω} {b : ℝ}
    (hcont : ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hle : firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)) :
    (b : EReal) ≤ runningMaxProj V u t ω := by
  rcases hle.eq_or_lt with heq | hlt
  · have hlim : b ≤ ⟪V t ω, u⟫_ℝ := by
      have hcont_inner : ContinuousWithinAt (fun s : ℝ≥0 ↦ ⟪V s ω, u⟫_ℝ) (Set.Ici t) t :=
        hcont.inner continuousWithinAt_const
      let δ : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
      have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by
        change (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity
      have hseq : ∀ n : ℕ, ∃ r ∈ Set.Ici t, r ≤ t + δ n ∧ b ≤ ⟪V r ω, u⟫_ℝ := by
        intro n
        have hlt_n : firstHittingTime V (upperHalfSpace u b) ω < ((t + δ n : ℝ≥0) : ℝ≥0∞) := by
          rw [heq]
          exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right t (hδ_pos n))
        obtain ⟨r, ⟨_, hr_lt⟩, hrF⟩ := firstHittingTime_lt_iff.mp hlt_n
        rw [mem_upperHalfSpace, real_inner_comm] at hrF
        have htr : t ≤ r := by
          by_contra hlt_tr
          push Not at hlt_tr
          have hle_r : firstHittingTime V (upperHalfSpace u b) ω ≤ (r : ℝ≥0∞) :=
            firstHittingTime_le_of_mem
              (mem_upperHalfSpace.mpr (by rw [real_inner_comm]; exact hrF))
          rw [heq] at hle_r
          exact not_lt.mpr (ENNReal.coe_le_coe.mp hle_r) hlt_tr
        exact ⟨r, htr, hr_lt.le, hrF⟩
      choose r hr_ici hr_le hrb using hseq
      have hr_tendsto : Tendsto r atTop (𝓝[Set.Ici t] t) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hr_ici⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hr_ici hr_le
        refine NNReal.tendsto_coe.mp ?_
        have hcoe : (fun n : ℕ ↦ ((t + δ n : ℝ≥0) : ℝ)) =
            fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1) := funext fun _ ↦ rfl
        rw [hcoe]
        simpa using
          (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact isClosed_Ici.mem_of_tendsto (hcont_inner.tendsto.comp hr_tendsto)
        (Eventually.of_forall hrb)
    exact (EReal.coe_le_coe_iff.mpr hlim).trans
      (coe_le_runningMaxProj_of_mem (right_mem_Icc.mpr t.2) ω)
  · exact coe_le_runningMaxProj_of_firstHittingTime_lt hlt

/-- Every discrete-time piecewise-constant process `piecewiseConstProcess W dt` with `0 < dt` is
right-continuous at every time `t : ℝ≥0`. -/
theorem continuousWithinAt_piecewiseConstProcess_Ici
    {dt : ℝ≥0} (hdt : 0 < dt)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    ContinuousWithinAt (fun s : ℝ≥0 ↦ piecewiseConstProcess W dt s ω) (Set.Ici t) t := by
  let k : ℕ := ⌊(t : ℝ) / (dt : ℝ)⌋₊
  let T : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * dt
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have ht_lt : t < T := by
    have hfl : (t : ℝ) / (dt : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have hmul : (t : ℝ) < ((k + 1 : ℕ) : ℝ) * (dt : ℝ) := (div_lt_iff₀ hdt_pos).mp hfl
    exact_mod_cast hmul
  have hnhds : Set.Iio T ∈ 𝓝[Set.Ici t] t := nhdsWithin_le_nhds (Iio_mem_nhds ht_lt)
  refine ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b := W k ω)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hnhds] with s hs_ge hs_lt
    have hfl_ge : k ≤ ⌊(s : ℝ) / (dt : ℝ)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hs_ge) hdt_pos.le)
    have hfl_lt : ⌊(s : ℝ) / (dt : ℝ)⌋₊ < k + 1 := by
      have hdiv : (s : ℝ) / (dt : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hdt_pos]
        exact_mod_cast hs_lt
      exact (Nat.floor_lt (div_nonneg s.2 hdt_pos.le)).mpr hdiv
    have hfl_eq : ⌊(s : ℝ) / (dt : ℝ)⌋₊ = k := Nat.le_antisymm (Nat.lt_succ_iff.mp hfl_lt) hfl_ge
    simp [piecewiseConstProcess_apply, hfl_eq, k]
  · have hfl_self : ⌊(t : ℝ) / (dt : ℝ)⌋₊ = k := rfl
    simp [piecewiseConstProcess_apply, hfl_self]

/-- Discrete-time sufficient condition for `HasContinuousRunningMax` (Section 5, line 529): if
`dt > 0` and every single-step projection $\langle W_k, u \rangle$ along $u \in S^{d-1}$ is
atomless, then `piecewiseConstProcess W dt` satisfies `HasContinuousRunningMax`. -/
theorem hasContinuousRunningMax_piecewiseConstProcess [MeasurableSpace Ω] (P : Measure Ω)
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hatom : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (k : ℕ) (c : ℝ), P {ω | ⟪W k ω, u⟫_ℝ = c} = 0) :
    HasContinuousRunningMax (piecewiseConstProcess W dt) P := by
  intro u hu t _ b
  cases b using EReal.rec with
  | bot =>
    have hempty : {ω | runningMaxProj (piecewiseConstProcess W dt) u t ω = ⊥} = ∅ := by
      ext ω
      simp [runningMaxProj_ne_bot]
    rw [hempty, measure_empty]
  | top =>
    let N : ℕ := ⌊(t : ℝ) / (dt : ℝ)⌋₊
    have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
    have hempty : {ω | runningMaxProj (piecewiseConstProcess W dt) u t ω = ⊤} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      let M : ℝ := (Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one)
        (fun k ↦ ⟪W k ω, u⟫_ℝ)
      have hle_M : runningMaxProj (piecewiseConstProcess W dt) u t ω ≤ (M : EReal) := by
        rw [runningMaxProj_le_coe_iff]
        intro s hs
        have hfl_le : ⌊(s : ℝ) / (dt : ℝ)⌋₊ ≤ N :=
          Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hs.2) hdt_pos.le)
        rw [piecewiseConstProcess_apply]
        exact Finset.le_sup' (fun k ↦ ⟪W k ω, u⟫_ℝ)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hfl_le))
      intro htop
      rw [htop] at hle_M
      exact not_le.mpr (EReal.coe_lt_top M) hle_M
    rw [hempty, measure_empty]
  | coe c =>
    let N : ℕ := ⌊(t : ℝ) / (dt : ℝ)⌋₊
    have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
    have hsub : {ω | runningMaxProj (piecewiseConstProcess W dt) u t ω = (c : EReal)} ⊆
        ⋃ k ∈ Finset.range (N + 1), {ω | ⟪W k ω, u⟫_ℝ = c} := by
      intro ω hω
      have hle : runningMaxProj (piecewiseConstProcess W dt) u t ω ≤ (c : EReal) := hω.le
      rw [runningMaxProj_le_coe_iff] at hle
      by_contra hnot
      simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists] at hnot
      let M : ℝ := (Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one)
        (fun k ↦ ⟪W k ω, u⟫_ℝ)
      have hM_lt : M < c := by
        rw [Finset.sup'_lt_iff]
        intro k hk
        have hk_le : ⟪W k ω, u⟫_ℝ ≤ c := by
          let sk : ℝ≥0 := (k : ℝ≥0) * dt
          by_cases hsk : sk ≤ t
          · have hsk_le := hle sk ⟨sk.2, hsk⟩
            dsimp only [sk] at hsk_le
            rwa [piecewiseConstProcess_nat_mul hdt] at hsk_le
          · push Not at hsk
            have hlt_div : (t : ℝ) / (dt : ℝ) < (k : ℝ) := by
              rw [div_lt_iff₀ hdt_pos]
              exact_mod_cast hsk
            have hfl_lt : N < k := (Nat.floor_lt (div_nonneg t.2 hdt_pos.le)).mpr hlt_div
            have hk_lt := Finset.mem_range.mp hk
            omega
        exact lt_of_le_of_ne hk_le (hnot k (Finset.mem_range.mp hk))
      have hmax_le : runningMaxProj (piecewiseConstProcess W dt) u t ω ≤ (M : EReal) := by
        rw [runningMaxProj_le_coe_iff]
        intro s hs
        have hfl_le : ⌊(s : ℝ) / (dt : ℝ)⌋₊ ≤ N :=
          Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hs.2) hdt_pos.le)
        rw [piecewiseConstProcess_apply]
        exact Finset.le_sup' (fun k ↦ ⟪W k ω, u⟫_ℝ)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hfl_le))
      rw [hω] at hmax_le
      exact not_le.mpr (EReal.coe_lt_coe_iff.mpr hM_lt) hmax_le
    refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ?_)
    refine (measure_biUnion_finset_le _ _).trans_eq ?_
    simp [hatom u hu]

end RunningMax

/-! ### 3. Lemma `\label{lem:phieq}`: Tail expectation and CDF-maximum equivalence -/

section LemmaPhiEq

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma lintegral_Ioi_indicator_toNNReal_lt (x : ℝ≥0∞) :
    (∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
      {t' : ℝ | (t'.toNNReal : ℝ≥0∞) < x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) = x := by
  cases x with
  | top =>
    have hcongr : ∀ t : ℝ,
        {t' : ℝ | (t'.toNNReal : ℝ≥0∞) < ⊤}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t = 1 := by
      intro t
      simp [ENNReal.coe_lt_top]
    simp_rw [hcongr]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi, one_mul]
  | coe r =>
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        {t' : ℝ | (t'.toNNReal : ℝ≥0∞) < (r : ℝ≥0∞)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t =
          (Set.Iio (r : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hiff : t ∈ {t' : ℝ | (t'.toNNReal : ℝ≥0∞) < (r : ℝ≥0∞)} ↔ t ∈ Set.Iio (r : ℝ) := by
        simp only [mem_ofPred_eq, ENNReal.coe_lt_coe, mem_Iio]
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht_pos.le]
      by_cases hmem : t ∈ Set.Iio (r : ℝ)
      · rw [indicator_of_mem (hiff.mpr hmem), indicator_of_mem hmem]
      · rw [indicator_of_notMem (mt hiff.mp hmem), indicator_of_notMem hmem]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.Iio_inter_Ioi, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero, one_mul, ENNReal.ofReal_coe_nnreal]

/-- Tail probability expectation formula (`\label{lem:phieq}` part 1): for any measurable hitting
time $\tau_{\Pi^+(u, b)}$ on a probability space,
$\mathcal{T}_u(b) = \int_0^\infty (1 - F_b^u(t))\,dt$. -/
theorem halfSpaceMeanHittingTime_eq_lintegral (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (hmeas : Measurable (firstHittingTime V (upperHalfSpace u b))) :
    halfSpaceMeanHittingTime P V u b =
      ∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 - halfSpaceHittingCDF P V u b t.toNNReal) := by
  let τ : Ω → ℝ≥0∞ := firstHittingTime V (upperHalfSpace u b)
  let S : Set (Ω × ℝ) := {p : Ω × ℝ | (p.2.toNNReal : ℝ≥0∞) < τ p.1}
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable (fun p : Ω × ℝ ↦ (p.2.toNNReal : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp measurable_snd
    have hm2 : Measurable (fun p : Ω × ℝ ↦ τ p.1) := hmeas.comp measurable_fst
    exact measurableSet_lt hm1 hm2
  let μR : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  have _ : SigmaFinite μR := inferInstance
  have hswap := lintegral_lintegral_swap (μ := P) (ν := μR)
    (f := fun ω t ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t))
    (measurable_const.indicator hS_meas).aemeasurable
  have hlhs : (∫⁻ ω, (∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t)) ∂P) =
      halfSpaceMeanHittingTime P V u b := by
    rw [halfSpaceMeanHittingTime_def]
    refine lintegral_congr fun ω ↦ ?_
    have hind : ∀ t : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t) =
        {t' : ℝ | (t'.toNNReal : ℝ≥0∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
      intro t
      by_cases ht : (t.toNNReal : ℝ≥0∞) < τ ω
      · rw [indicator_of_mem ht, indicator_of_mem ht]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht]
    simp_rw [hind]
    exact lintegral_Ioi_indicator_toNNReal_lt (τ ω)
  have hrhs : (∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
        ∫⁻ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t) ∂P) =
      ∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 - halfSpaceHittingCDF P V u b t.toNNReal) := by
    refine lintegral_congr fun t ↦ ?_
    have hind : ∀ ω : Ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t) =
        {ω' : Ω | (t.toNNReal : ℝ≥0∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases hω : (t.toNNReal : ℝ≥0∞) < τ ω
      · rw [indicator_of_mem hω, indicator_of_mem hω]
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    have hmeas_gt : MeasurableSet {ω' : Ω | (t.toNNReal : ℝ≥0∞) < τ ω'} :=
      measurableSet_lt measurable_const hmeas
    have hmeas_le : MeasurableSet {ω' : Ω | τ ω' ≤ (t.toNNReal : ℝ≥0∞)} :=
      measurableSet_le hmeas measurable_const
    simp_rw [hind, lintegral_indicator hmeas_gt, setLIntegral_one]
    rw [one_sub_halfSpaceHittingCDF P hmeas_le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- CDF-maximum equivalence (`\label{lem:phieq}` part 2): under `HasContinuousRunningMax` and
right-continuity of $V$ at $t > 0$,
$F_b^u(t) = \mathbb{P}(\phi_t^u \ge b) = \mathbb{P}(\phi_t^u > b)$. -/
theorem halfSpaceHittingCDF_eq_prob_runningMaxProj_ge (P : Measure Ω)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t) (b : ℝ) :
    halfSpaceHittingCDF P V u b t = P.real {ω | (b : EReal) ≤ runningMaxProj V u t ω} := by
  have hsub1 : {ω | (b : EReal) < runningMaxProj V u t ω} ⊆
      {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)} :=
    fun _ hω ↦ firstHittingTime_le_of_coe_lt_runningMaxProj hω
  have hsub2 : {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)} ⊆
      {ω | (b : EReal) ≤ runningMaxProj V u t ω} :=
    fun ω hω ↦ coe_le_runningMaxProj_of_firstHittingTime_le (hright ω) hω
  have hdiff : {ω | (b : EReal) ≤ runningMaxProj V u t ω} \
      {ω | (b : EReal) < runningMaxProj V u t ω} =
      {ω | runningMaxProj V u t ω = (b : EReal)} := by
    ext ω
    refine ⟨fun ⟨hle, hnot⟩ ↦ (le_antisymm hle (not_lt.mp hnot)).symm, fun heq ↦ ?_⟩
    change runningMaxProj V u t ω = (b : EReal) at heq
    exact ⟨heq.symm.le, by simp [heq]⟩
  have hnull : P ({ω | (b : EReal) ≤ runningMaxProj V u t ω} \
      {ω | (b : EReal) < runningMaxProj V u t ω}) = 0 := by
    rw [hdiff]
    exact hcontMax u hu t ht (b : EReal)
  have hmeas_eq : P {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)} =
      P {ω | (b : EReal) ≤ runningMaxProj V u t ω} := by
    refine le_antisymm (measure_mono hsub2) ?_
    have hunion : {ω | (b : EReal) ≤ runningMaxProj V u t ω} ⊆
        {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)} ∪
          ({ω | (b : EReal) ≤ runningMaxProj V u t ω} \
            {ω | (b : EReal) < runningMaxProj V u t ω}) := by
      intro ω hω
      by_cases hlt : (b : EReal) < runningMaxProj V u t ω
      · exact Or.inl (hsub1 hlt)
      · exact Or.inr ⟨hω, hlt⟩
    calc P {ω | (b : EReal) ≤ runningMaxProj V u t ω}
        ≤ P ({ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)} ∪
            ({ω | (b : EReal) ≤ runningMaxProj V u t ω} \
              {ω | (b : EReal) < runningMaxProj V u t ω})) := measure_mono hunion
      _ ≤ P {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)} +
            P ({ω | (b : EReal) ≤ runningMaxProj V u t ω} \
              {ω | (b : EReal) < runningMaxProj V u t ω}) := measure_union_le _ _
      _ = P {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)} := by
          rw [hnull, add_zero]
  rw [halfSpaceHittingCDF_def, measureReal_def, measureReal_def, hmeas_eq]

/-- Strict-inequality companion to `halfSpaceHittingCDF_eq_prob_runningMaxProj_ge`:
$F_b^u(t) = \mathbb{P}(\phi_t^u > b)$ under `HasContinuousRunningMax`. -/
theorem halfSpaceHittingCDF_eq_prob_runningMaxProj_gt (P : Measure Ω)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t) (b : ℝ) :
    halfSpaceHittingCDF P V u b t = P.real {ω | (b : EReal) < runningMaxProj V u t ω} := by
  rw [halfSpaceHittingCDF_eq_prob_runningMaxProj_ge P hcontMax hu ht hright b]
  have hdiff : {ω | (b : EReal) ≤ runningMaxProj V u t ω} \
      {ω | (b : EReal) < runningMaxProj V u t ω} =
      {ω | runningMaxProj V u t ω = (b : EReal)} := by
    ext ω
    refine ⟨fun ⟨hle, hnot⟩ ↦ (le_antisymm hle (not_lt.mp hnot)).symm, fun heq ↦ ?_⟩
    change runningMaxProj V u t ω = (b : EReal) at heq
    exact ⟨heq.symm.le, by simp [heq]⟩
  have hnull : P ({ω | (b : EReal) ≤ runningMaxProj V u t ω} \
      {ω | (b : EReal) < runningMaxProj V u t ω}) = 0 := by
    rw [hdiff]
    exact hcontMax u hu t ht (b : EReal)
  have hmeas_eq : P {ω | (b : EReal) ≤ runningMaxProj V u t ω} =
      P {ω | (b : EReal) < runningMaxProj V u t ω} := by
    refine le_antisymm ?_ (measure_mono fun _ (h : (b : EReal) < _) ↦ h.le)
    calc P {ω | (b : EReal) ≤ runningMaxProj V u t ω}
        ≤ P ({ω | (b : EReal) < runningMaxProj V u t ω} ∪
            ({ω | (b : EReal) ≤ runningMaxProj V u t ω} \
              {ω | (b : EReal) < runningMaxProj V u t ω})) := by
          refine measure_mono fun ω hω ↦ ?_
          by_cases hlt : (b : EReal) < runningMaxProj V u t ω
          · exact Or.inl hlt
          · exact Or.inr ⟨hω, hlt⟩
      _ ≤ P {ω | (b : EReal) < runningMaxProj V u t ω} +
            P ({ω | (b : EReal) ≤ runningMaxProj V u t ω} \
              {ω | (b : EReal) < runningMaxProj V u t ω}) := measure_union_le _ _
      _ = P {ω | (b : EReal) < runningMaxProj V u t ω} := by rw [hnull, add_zero]
  rw [measureReal_def, measureReal_def, hmeas_eq]

/-- Specialization of `halfSpaceHittingCDF_eq_prob_runningMaxProj_ge` to discrete-time
piecewise-constant processes `piecewiseConstProcess W dt` (`0 < dt`). -/
theorem halfSpaceHittingCDF_piecewiseConstProcess_eq_prob_runningMaxProj_ge
    (P : Measure Ω)
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hcontMax : HasContinuousRunningMax (piecewiseConstProcess W dt) P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t) (b : ℝ) :
    halfSpaceHittingCDF P (piecewiseConstProcess W dt) u b t =
      P.real {ω | (b : EReal) ≤ runningMaxProj (piecewiseConstProcess W dt) u t ω} :=
  halfSpaceHittingCDF_eq_prob_runningMaxProj_ge P hcontMax hu ht
    (fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici hdt W t ω) b

end LemmaPhiEq

/-! ### 4. Theorem `\label{thm:Fbtcont}`, Remark, and attainability of $C_Q$ -/

section TheoremFbtCont

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma nullMeasurableSet_runningMaxProj_ge (P : Measure Ω)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)})
    (b : ℝ) :
    NullMeasurableSet {ω | (b : EReal) ≤ runningMaxProj V u t ω} P := by
  let A := {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)}
  let B := {ω | (b : EReal) ≤ runningMaxProj V u t ω}
  have hsub : A ⊆ B := fun ω hω ↦ coe_le_runningMaxProj_of_firstHittingTime_le (hright ω) hω
  have hdiff : B \ A ⊆ {ω | runningMaxProj V u t ω = (b : EReal)} := by
    intro ω ⟨hωB, hωA⟩
    have hnot_lt : ¬ ((b : EReal) < runningMaxProj V u t ω) :=
      fun hlt ↦ hωA (firstHittingTime_le_of_coe_lt_runningMaxProj hlt)
    exact (le_antisymm hωB (not_lt.mp hnot_lt)).symm
  have hnull : B =ᵐ[P] A := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff (hcontMax u hu t ht (b : EReal)),
      by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
  exact (hmeas b).nullMeasurableSet.congr hnull.symm

private lemma tendsto_tail_iInf {b_seq : ℕ → ℝ} {b : ℝ} (hlim : Tendsto b_seq atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ ⨅ k : {k : ℕ // n ≤ k}, b_seq k.1) atTop (𝓝 b) := by
  have hbddL : ∀ n : ℕ, BddBelow (range fun k : {k : ℕ // n ≤ k} ↦ b_seq k.1) := by
    intro n
    obtain ⟨M, hM⟩ := hlim.bddBelow_range
    exact ⟨M, by rintro _ ⟨⟨k, _⟩, rfl⟩; exact hM ⟨k, rfl⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle_b : (⨅ k : {k : ℕ // n ≤ k}, b_seq k.1) ≤ b + ε / 2 := by
    refine (ciInf_le (hbddL n) ⟨n, le_rfl⟩).trans ?_
    have hdist := Real.dist_eq (b_seq n) b ▸ hN n hn
    linarith [abs_lt.mp hdist]
  have hb_le : b - ε / 2 ≤ ⨅ k : {k : ℕ // n ≤ k}, b_seq k.1 := by
    refine le_ciInf fun ⟨k, hk⟩ ↦ ?_
    have hdist := Real.dist_eq (b_seq k) b ▸ hN k (hn.trans hk)
    linarith [abs_lt.mp hdist]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_tail_iSup {b_seq : ℕ → ℝ} {b : ℝ} (hlim : Tendsto b_seq atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ ⨆ k : {k : ℕ // n ≤ k}, b_seq k.1) atTop (𝓝 b) := by
  have hbddR : ∀ n : ℕ, BddAbove (range fun k : {k : ℕ // n ≤ k} ↦ b_seq k.1) := by
    intro n
    obtain ⟨M, hM⟩ := hlim.bddAbove_range
    exact ⟨M, by rintro _ ⟨⟨k, _⟩, rfl⟩; exact hM ⟨k, rfl⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hb_le : b - ε / 2 ≤ ⨆ k : {k : ℕ // n ≤ k}, b_seq k.1 := by
    refine le_trans ?_ (le_ciSup (hbddR n) ⟨n, le_rfl⟩)
    have hdist := Real.dist_eq (b_seq n) b ▸ hN n hn
    linarith [abs_lt.mp hdist]
  have hle_b : (⨆ k : {k : ℕ // n ≤ k}, b_seq k.1) ≤ b + ε / 2 := by
    refine ciSup_le fun ⟨k, hk⟩ ↦ ?_
    have hdist := Real.dist_eq (b_seq k) b ▸ hN k (hn.trans hk)
    linarith [abs_lt.mp hdist]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Continuity of $b \mapsto F_b^u(t)$ (`\label{thm:Fbtcont}`): under `HasContinuousRunningMax`,
right-continuity at $t > 0$, and measurability of half-space hitting events, $b \mapsto F_b^u(t)$
is continuous on $\mathbb{R}$. -/
theorem continuous_halfSpaceHittingCDF (P : Measure Ω) [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)}) :
    Continuous (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) := by
  rw [continuous_iff_seqContinuous]
  intro b_seq b hlim
  let l : ℕ → ℝ := fun n ↦ min b (⨅ k : {k : ℕ // n ≤ k}, b_seq k.1)
  let r : ℕ → ℝ := fun n ↦ max b (⨆ k : {k : ℕ // n ≤ k}, b_seq k.1) + 1 / ((n : ℝ) + 1)
  have hbddL : ∀ n : ℕ, BddBelow (range fun k : {k : ℕ // n ≤ k} ↦ b_seq k.1) := by
    intro n
    obtain ⟨M, hM⟩ := hlim.bddBelow_range
    exact ⟨M, by rintro _ ⟨⟨k, _⟩, rfl⟩; exact hM ⟨k, rfl⟩⟩
  have hbddR : ∀ n : ℕ, BddAbove (range fun k : {k : ℕ // n ≤ k} ↦ b_seq k.1) := by
    intro n
    obtain ⟨M, hM⟩ := hlim.bddAbove_range
    exact ⟨M, by rintro _ ⟨⟨k, _⟩, rfl⟩; exact hM ⟨k, rfl⟩⟩
  have hl_le : ∀ n : ℕ, l n ≤ b_seq n :=
    fun n ↦ (min_le_right _ _).trans (ciInf_le (hbddL n) ⟨n, le_rfl⟩)
  have hr_ge : ∀ n : ℕ, b_seq n ≤ r n :=
    fun n ↦ (le_ciSup (hbddR n) ⟨n, le_rfl⟩).trans
      ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))
  have hb_lt_r : ∀ n : ℕ, b < r n :=
    fun n ↦ lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ (by positivity))
  have hl_mono : Monotone l := by
    intro m n hmn
    exact min_le_min le_rfl (le_ciInf fun ⟨k, hk⟩ ↦ ciInf_le (hbddL m) ⟨k, hmn.trans hk⟩)
  have hr_anti : Antitone r := fun m n hmn ↦ add_le_add
    (max_le_max le_rfl (ciSup_le fun ⟨k, hk⟩ ↦ le_ciSup (hbddR m) ⟨k, hmn.trans hk⟩))
    (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hl_tendsto : Tendsto l atTop (𝓝 b) := by
    simpa [l] using (tendsto_const_nhds (x := b)).min (tendsto_tail_iInf hlim)
  have hr_tendsto : Tendsto r atTop (𝓝 b) := by
    have h1 : Tendsto (fun n : ℕ ↦ max b (⨆ k : {k : ℕ // n ≤ k}, b_seq k.1)) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).max (tendsto_tail_iSup hlim)
    simpa [r] using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hleft_cdf : Tendsto (fun n ↦ halfSpaceHittingCDF P V u (l n) t) atTop
      (𝓝 (halfSpaceHittingCDF P V u b t)) := by
    simp_rw [halfSpaceHittingCDF_eq_prob_runningMaxProj_ge P hcontMax hu ht hright,
      measureReal_def]
    refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
    have hinter : (⋂ n : ℕ, {ω | (l n : EReal) ≤ runningMaxProj V u t ω}) =
        {ω | (b : EReal) ≤ runningMaxProj V u t ω} := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun h n ↦ (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans h⟩
      by_cases htop : runningMaxProj V u t ω = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨y, hy⟩ := runningMaxProj_eq_coe_of_ne_top htop
        rw [hy, EReal.coe_le_coe_iff]
        refine le_of_tendsto' hl_tendsto fun n ↦ ?_
        have hn := h n
        rwa [hy, EReal.coe_le_coe_iff] at hn
    rw [← hinter]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ nullMeasurableSet_runningMaxProj_ge P hcontMax hu ht hright hmeas (l n))
      (fun m n hmn ω hω ↦ (EReal.coe_le_coe_iff.mpr (hl_mono hmn)).trans hω)
      ⟨0, measure_ne_top P _⟩
  have hright_cdf : Tendsto (fun n ↦ halfSpaceHittingCDF P V u (r n) t) atTop
      (𝓝 (halfSpaceHittingCDF P V u b t)) := by
    rw [halfSpaceHittingCDF_eq_prob_runningMaxProj_gt P hcontMax hu ht hright b]
    simp_rw [halfSpaceHittingCDF_eq_prob_runningMaxProj_ge P hcontMax hu ht hright,
      measureReal_def]
    refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
    have hunion : (⋃ n : ℕ, {ω | (r n : EReal) ≤ runningMaxProj V u t ω}) =
        {ω | (b : EReal) < runningMaxProj V u t ω} := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (hb_lt_r n)) hn,
        fun hlt ↦ ?_⟩
      by_cases htop : runningMaxProj V u t ω = ⊤
      · exact ⟨0, by rw [htop]; exact le_top⟩
      · obtain ⟨y, hy⟩ := runningMaxProj_eq_coe_of_ne_top htop
        rw [hy, EReal.coe_lt_coe_iff] at hlt
        obtain ⟨n, hn⟩ := (hr_tendsto.eventually (gt_mem_nhds hlt)).exists
        exact ⟨n, by rw [hy, EReal.coe_le_coe_iff]; exact hn.le⟩
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop
      (fun m n hmn ω hω ↦ (EReal.coe_le_coe_iff.mpr (hr_anti hmn)).trans hω)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hright_cdf hleft_cdf
    (fun n ↦ halfSpaceHittingCDF_anti_threshold P V u t (hr_ge n))
    (fun n ↦ halfSpaceHittingCDF_anti_threshold P V u t (hl_le n))

/-- Upper threshold limit $\lim_{b \to \infty} F_b^u(t) = 0$ (`\label{thm:Fbtcont}`). -/
theorem tendsto_halfSpaceHittingCDF_atTop (P : Measure Ω) [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)}) :
    Tendsto (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) atTop (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ ↦ halfSpaceHittingCDF P V u (n : ℝ) t) atTop (𝓝 0) := by
    simp_rw [halfSpaceHittingCDF_eq_prob_runningMaxProj_ge P hcontMax hu ht hright,
      measureReal_def]
    have hzero : (0 : ℝ) = (P {ω | runningMaxProj V u t ω = ⊤}).toReal := by
      rw [hcontMax u hu t ht ⊤, ENNReal.toReal_zero]
    rw [hzero]
    refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
    have hinter : (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ runningMaxProj V u t ω}) =
        {ω | runningMaxProj V u t ω = ⊤} := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun h _ ↦ by rw [h]; exact le_top⟩
      by_contra htop
      obtain ⟨y, hy⟩ := runningMaxProj_eq_coe_of_ne_top htop
      obtain ⟨n, hn⟩ := exists_nat_gt y
      have hle := h n
      rw [hy, EReal.coe_le_coe_iff] at hle
      linarith
    rw [← hinter]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ nullMeasurableSet_runningMaxProj_ge P hcontMax hu ht hright hmeas (n : ℝ))
      (fun m n hmn ω hω ↦ (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hmn)).trans hω)
      ⟨0, measure_ne_top P _⟩
  rw [Metric.tendsto_atTop] at hseq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hseq ε hε
  refine ⟨(N : ℝ), fun b hb ↦ ?_⟩
  have h0 : 0 ≤ halfSpaceHittingCDF P V u b t := halfSpaceHittingCDF_nonneg P V u b t
  have hle := halfSpaceHittingCDF_anti_threshold P V u t hb
  have hN_lt : halfSpaceHittingCDF P V u (N : ℝ) t < ε := by
    have hdist := Real.dist_eq (halfSpaceHittingCDF P V u (N : ℝ) t) 0 ▸ hN N le_rfl
    simpa [sub_zero, abs_of_nonneg (halfSpaceHittingCDF_nonneg P V u (N : ℝ) t)] using hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact hle.trans_lt hN_lt

/-- Lower threshold limit $\lim_{b \to -\infty} F_b^u(t) = 1$ (`\label{thm:Fbtcont}`). -/
theorem tendsto_halfSpaceHittingCDF_atBot (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t) :
    Tendsto (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) atBot (𝓝 1) := by
  have hseq : Tendsto (fun n : ℕ ↦ halfSpaceHittingCDF P V u (-(n : ℝ)) t) atTop (𝓝 1) := by
    simp_rw [halfSpaceHittingCDF_eq_prob_runningMaxProj_gt P hcontMax hu ht hright,
      measureReal_def]
    have hone : (1 : ℝ) = (P Set.univ).toReal := by rw [measure_univ, ENNReal.toReal_one]
    rw [hone]
    refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
    have hunion :
        (⋃ n : ℕ, {ω | ((-(n : ℝ) : ℝ) : EReal) < runningMaxProj V u t ω}) = Set.univ := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      by_cases htop : runningMaxProj V u t ω = ⊤
      · exact ⟨0, by rw [htop]; exact EReal.coe_lt_top _⟩
      · obtain ⟨y, hy⟩ := runningMaxProj_eq_coe_of_ne_top htop
        obtain ⟨n, hn⟩ := exists_nat_gt (-y)
        refine ⟨n, ?_⟩
        rw [hy, EReal.coe_lt_coe_iff]
        linarith
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ω hω ↦
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hmn))) hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε
  filter_upwards [eventually_le_atBot (-(N : ℝ))] with b hb
  have hle1 : halfSpaceHittingCDF P V u b t ≤ 1 := halfSpaceHittingCDF_le_one P V u b t
  have hge := halfSpaceHittingCDF_anti_threshold P V u t hb
  have hN_gt : 1 - ε < halfSpaceHittingCDF P V u (-(N : ℝ)) t := by
    have hdist := Real.dist_eq (halfSpaceHittingCDF P V u (-(N : ℝ)) t) 1 ▸ hN N le_rfl
    linarith [(abs_lt.mp hdist).1]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-- Converse remark to Theorem `\label{thm:Fbtcont}` (lines 639–642): continuity of
$b \mapsto F_b^u(t)$ and $\lim_{b \to \infty} F_b^u(t) = 0$ for every unit direction
$u \in S^{d-1}$ and horizon $t > 0$ imply `HasContinuousRunningMax V P`. -/
theorem hasContinuousRunningMax_of_continuous_tendsto (P : Measure Ω) [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → ∀ b : ℝ,
        MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)})
    (hcont : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → Continuous (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t))
    (htop : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → Tendsto (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) atTop (𝓝 0)) :
    HasContinuousRunningMax V P := by
  intro u hu t ht b
  cases b using EReal.rec with
  | bot =>
    have hempty : {ω | runningMaxProj V u t ω = ⊥} = ∅ := by
      ext ω; simp [runningMaxProj_ne_bot]
    rw [hempty, measure_empty]
  | top =>
    have hle_cdf : ∀ n : ℕ,
        P.real {ω | runningMaxProj V u t ω = ⊤} ≤ halfSpaceHittingCDF P V u (n : ℝ) t :=
      fun n ↦ measureReal_mono (fun ω hω ↦ firstHittingTime_le_of_coe_lt_runningMaxProj
        (by rw [mem_ofPred_eq.mp hω]; exact EReal.coe_lt_top _)) (measure_ne_top P _)
    have hseq : Tendsto (fun n : ℕ ↦ halfSpaceHittingCDF P V u (n : ℝ) t) atTop (𝓝 0) :=
      (htop u hu t ht).comp tendsto_natCast_atTop_atTop
    have hreal_zero : P.real {ω | runningMaxProj V u t ω = ⊤} = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hseq hle_cdf) measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at hreal_zero
  | coe c =>
    have hsub : ∀ n : ℕ, {ω | runningMaxProj V u t ω = (c : EReal)} ⊆
        {ω | firstHittingTime V (upperHalfSpace u (c - 1 / ((n : ℝ) + 1))) ω ≤ (t : ℝ≥0∞)} \
          {ω | firstHittingTime V (upperHalfSpace u (c + 1 / ((n : ℝ) + 1))) ω ≤
            (t : ℝ≥0∞)} := by
      intro n ω hω
      have hval : runningMaxProj V u t ω = (c : EReal) := hω
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨firstHittingTime_le_of_coe_lt_runningMaxProj
        (by rw [hval, EReal.coe_lt_coe_iff]; linarith), fun hle ↦ ?_⟩
      have hle' := coe_le_runningMaxProj_of_firstHittingTime_le (hright t ht ω) hle
      rw [hval, EReal.coe_le_coe_iff] at hle'
      linarith
    have hdiff_meas : ∀ n : ℕ, P.real {ω | runningMaxProj V u t ω = (c : EReal)} ≤
        halfSpaceHittingCDF P V u (c - 1 / ((n : ℝ) + 1)) t -
          halfSpaceHittingCDF P V u (c + 1 / ((n : ℝ) + 1)) t := by
      intro n
      have hle_ac : c - 1 / ((n : ℝ) + 1) ≤ c + 1 / ((n : ℝ) + 1) := by
        have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hsub_hit :
          {ω | firstHittingTime V (upperHalfSpace u (c + 1 / ((n : ℝ) + 1))) ω ≤ (t : ℝ≥0∞)} ⊆
            {ω | firstHittingTime V (upperHalfSpace u (c - 1 / ((n : ℝ) + 1))) ω ≤
              (t : ℝ≥0∞)} :=
        fun ω hω ↦ (firstHittingTime_anti (upperHalfSpace_anti u hle_ac) ω).trans hω
      have hsdiff := measureReal_sdiff (μ := P) hsub_hit
        (hmeas u hu t ht (c + 1 / ((n : ℝ) + 1))) (measure_ne_top P _)
      exact (measureReal_mono (hsub n) (measure_ne_top P _)).trans_eq hsdiff
    have hlimL : Tendsto (fun n : ℕ ↦ c - 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hlimR : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiff_tendsto : Tendsto (fun n : ℕ ↦
        halfSpaceHittingCDF P V u (c - 1 / ((n : ℝ) + 1)) t -
          halfSpaceHittingCDF P V u (c + 1 / ((n : ℝ) + 1)) t) atTop (𝓝 0) := by
      simpa using ((hcont u hu t ht).continuousAt.tendsto.comp hlimL).sub
        ((hcont u hu t ht).continuousAt.tendsto.comp hlimR)
    have hreal_zero : P.real {ω | runningMaxProj V u t ω = (c : EReal)} = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hdiff_tendsto hdiff_meas)
        measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at hreal_zero

/-- Equivalence between `HasContinuousRunningMax` (`\label{axiom:contmax}`) and the continuity
and upper-limit conclusions of Theorem `\label{thm:Fbtcont}` (Remark, lines 639–642). -/
theorem hasContinuousRunningMax_iff_continuous_tendsto (P : Measure Ω) [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → ∀ b : ℝ,
        MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)}) :
    HasContinuousRunningMax V P ↔
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ (t : ℝ≥0), 0 < t →
          Continuous (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) ∧
            Tendsto (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) atTop (𝓝 0) :=
  ⟨fun hcontMax u hu t ht ↦
    ⟨continuous_halfSpaceHittingCDF P hcontMax hu ht (hright t ht) (hmeas u hu t ht),
      tendsto_halfSpaceHittingCDF_atTop P hcontMax hu ht (hright t ht) (hmeas u hu t ht)⟩,
   fun h ↦ hasContinuousRunningMax_of_continuous_tendsto P hright hmeas
    (fun u hu t ht ↦ (h u hu t ht).1) (fun u hu t ht ↦ (h u hu t ht).2)⟩

private lemma quantileThreshold_set_closed_nonempty_bddBelow (P : Measure Ω)
    [IsProbabilityMeasure P] {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    let S : Set ℝ :=
      {b : ℝ | P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω} = q_s}
    IsClosed S ∧ S.Nonempty ∧ BddBelow S := by
  intro S
  let surv : ℝ → ℝ :=
    fun b ↦ P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω}
  have hsurv_eq : surv = fun b ↦ 1 - halfSpaceHittingCDF P V u b t_s :=
    funext fun b ↦ (one_sub_halfSpaceHittingCDF P (hmeas b)).symm
  have hsurv_cont : Continuous surv := by
    rw [hsurv_eq]
    exact continuous_const.sub (continuous_halfSpaceHittingCDF P hcontMax hu ht_s hright hmeas)
  have hsurv_mono : Monotone surv := fun b₁ b₂ hb ↦ by
    rw [hsurv_eq]
    exact sub_le_sub_left (halfSpaceHittingCDF_anti_threshold P V u t_s hb) 1
  have hsurv_atBot : Tendsto surv atBot (𝓝 0) := by
    rw [hsurv_eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_halfSpaceHittingCDF_atBot P hcontMax hu ht_s hright)
  have hsurv_atTop : Tendsto surv atTop (𝓝 1) := by
    rw [hsurv_eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_halfSpaceHittingCDF_atTop P hcontMax hu ht_s hright hmeas)
  obtain ⟨a, ha⟩ := (hsurv_atBot.eventually (gt_mem_nhds hq.1)).exists
  obtain ⟨c, hc⟩ := (hsurv_atTop.eventually (lt_mem_nhds hq.2)).exists
  have hac : a ≤ c := by
    by_contra hlt; push Not at hlt
    linarith [hsurv_mono hlt.le]
  refine ⟨isClosed_singleton.preimage hsurv_cont, ?_, ⟨a, fun b hb ↦ ?_⟩⟩
  · obtain ⟨b₀, _, hb₀⟩ := intermediate_value_Icc hac hsurv_cont.continuousOn ⟨ha.le, hc.le⟩
    exact ⟨b₀, hb₀⟩
  · by_contra hba; push Not at hba
    change surv b = q_s at hb
    linarith [hsurv_mono hba.le]

/-- Attainability of the directional quantile threshold $C_Q(u)$: for $q_s \in (0, 1)$ and
$t_s > 0$, under `HasContinuousRunningMax`, right-continuity at $t_s$, and measurability,
$\mathbb{P}(\tau_{\Pi^+(u, C_Q(u))} > t_s) = q_s$. -/
theorem quantileThreshold_attained (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    P.real {ω | (t_s : ℝ≥0∞) <
      firstHittingTime V (upperHalfSpace u (quantileThreshold P V t_s q_s u)) ω} = q_s := by
  obtain ⟨hclosed, hne, hbdd⟩ :=
    quantileThreshold_set_closed_nonempty_bddBelow P hcontMax hu ht_s hright hmeas hq
  rw [quantileThreshold_def]
  exact hclosed.csInf_mem hne hbdd

/-- Equivalent CDF evaluation $F_{C_Q(u)}^u(t_s) = 1 - q_s$ at the attained quantile threshold. -/
theorem halfSpaceHittingCDF_quantileThreshold (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    halfSpaceHittingCDF P V u (quantileThreshold P V t_s q_s u) t_s = 1 - q_s := by
  have hatt := quantileThreshold_attained P hcontMax hu ht_s hright hmeas hq
  have hone := one_sub_halfSpaceHittingCDF P (hmeas (quantileThreshold P V t_s q_s u))
  linarith

/-- Strict survival-probability bound below $C_Q(u)$: if $b < C_Q(u)$, then
$\mathbb{P}(\tau_{\Pi^+(u, b)} > t_s) < q_s$. -/
theorem survivalProb_halfSpace_lt_of_lt_quantileThreshold (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) {b : ℝ}
    (hb : b < quantileThreshold P V t_s q_s u) :
    P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω} < q_s := by
  obtain ⟨_, _, hbdd⟩ :=
    quantileThreshold_set_closed_nonempty_bddBelow P hcontMax hu ht_s hright hmeas hq
  have hnot : b ∉ {b' : ℝ |
      P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b') ω} = q_s} :=
    fun hmem ↦ not_le.mpr hb (quantileThreshold_def P V t_s q_s u ▸ csInf_le hbdd hmem)
  have hle : P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω} ≤ q_s := by
    rw [← quantileThreshold_attained P hcontMax hu ht_s hright hmeas hq]
    exact measureReal_mono (fun ω hω ↦
      lt_of_lt_of_le hω (firstHittingTime_anti (upperHalfSpace_anti u hb.le) ω))
      (measure_ne_top P _)
  exact lt_of_le_of_ne hle hnot

/-- Equivalence between $C_Q(u) \le b$ and $\mathbb{P}(\tau_{\Pi^+(u, b)} > t_s) \ge q_s$. -/
theorem quantileThreshold_le_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) (b : ℝ) :
    quantileThreshold P V t_s q_s u ≤ b ↔
      q_s ≤ P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω} := by
  refine ⟨fun hb ↦ ?_, fun hq_le ↦ ?_⟩
  · rw [← quantileThreshold_attained P hcontMax hu ht_s hright hmeas hq]
    exact measureReal_mono (fun ω hω ↦
      lt_of_lt_of_le hω (firstHittingTime_anti (upperHalfSpace_anti u hb) ω))
      (measure_ne_top P _)
  · by_contra hlt; push Not at hlt
    exact not_le.mpr
      (survivalProb_halfSpace_lt_of_lt_quantileThreshold P hcontMax hu ht_s hright hmeas hq hlt)
      hq_le

end TheoremFbtCont

/-! ### 5. Section 5 Proposition (lines 647–686): continuity, limits, and attainability of $C_T$
-/

section ReturnPeriodContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma measurable_tailSurv_ennreal (P : Measure Ω) [IsFiniteMeasure P]
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Measurable (fun t : ℝ ↦ ENNReal.ofReal (1 - halfSpaceHittingCDF P V u b t.toNNReal)) := by
  have hanti : Antitone (fun t : ℝ ↦ 1 - halfSpaceHittingCDF P V u b t.toNNReal) :=
    fun _ _ ht ↦ sub_le_sub_left
      (halfSpaceHittingCDF_mono_time P V u b (Real.toNNReal_mono ht)) 1
  exact hanti.measurable.ennreal_ofReal

private lemma ae_Ioi_tailSurv_tendsto (P : Measure Ω) [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b_seq : ℕ → ℝ} {b : ℝ} (hb : Tendsto b_seq atTop (𝓝 b)) :
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (1 - halfSpaceHittingCDF P V u (b_seq n) t.toNNReal))
        atTop (𝓝 (ENNReal.ofReal (1 - halfSpaceHittingCDF P V u b t.toNNReal))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hcont := continuous_halfSpaceHittingCDF P hcontMax hu ht_pos (hright t.toNNReal ht_pos)
    (fun b' ↦ (hmeas b') measurableSet_Iic)
  exact (ENNReal.continuous_ofReal.comp (continuous_const.sub hcont)).continuousAt.tendsto.comp hb

/-- Continuity of $\mathcal{T}_u$ on $(-\infty, b_u^*)$ in $\mathbb{R}_{\ge 0}^\infty$
(Section 5 Proposition, lines 647–686). -/
theorem continuousOn_halfSpaceMeanHittingTime (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b_star : EReal}
    (hfin : ∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) :
    ContinuousOn (halfSpaceMeanHittingTime P V u) {b : ℝ | (b : EReal) < b_star} := by
  intro b hb
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro b_seq hb_lim
  obtain ⟨b_hi, hb_gt, hb_hi_lt⟩ : ∃ b_hi : ℝ, b < b_hi ∧ (b_hi : EReal) < b_star := by
    cases b_star using EReal.rec with
    | bot => exact absurd (mem_ofPred_eq.mp hb) (not_lt.mpr bot_le)
    | top => exact ⟨b + 1, lt_add_one b, EReal.coe_lt_top _⟩
    | coe b₀ =>
      rw [mem_ofPred_eq, EReal.coe_lt_coe_iff] at hb
      exact ⟨(b + b₀) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨N, hN⟩ := (hb_lim.eventually (gt_mem_nhds hb_gt)).exists_forall_of_atTop
  have hshift : Tendsto (fun n ↦ halfSpaceMeanHittingTime P V u (b_seq (n + N))) atTop
      (𝓝 (halfSpaceMeanHittingTime P V u b)) := by
    simp_rw [halfSpaceMeanHittingTime_eq_lintegral P V u _ (hmeas _)]
    refine tendsto_lintegral_of_dominated_convergence
      (fun t : ℝ ↦ ENNReal.ofReal (1 - halfSpaceHittingCDF P V u b_hi t.toNNReal))
      (fun n ↦ measurable_tailSurv_ennreal P V u (b_seq (n + N)))
      (fun n ↦ Eventually.of_forall fun t ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left
        (halfSpaceHittingCDF_anti_threshold P V u t.toNNReal (hN _ (Nat.le_add_left N n)).le) 1))
      (by rw [← halfSpaceMeanHittingTime_eq_lintegral P V u b_hi (hmeas b_hi)]
          exact (hfin b_hi hb_hi_lt).ne)
      (ae_Ioi_tailSurv_tendsto P hcontMax hu hright hmeas (hb_lim.comp (tendsto_add_atTop_nat N)))
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- Continuity of the real-valued expected hitting time
$b \mapsto \mathcal{T}_u(b).\mathrm{toReal}$ on $(-\infty, b_u^*)$
(Section 5 Proposition, lines 647–686). -/
theorem continuousOn_toReal_halfSpaceMeanHittingTime (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b_star : EReal}
    (hfin : ∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) :
    ContinuousOn (fun b : ℝ ↦ (halfSpaceMeanHittingTime P V u b).toReal)
      {b : ℝ | (b : EReal) < b_star} := by
  have hcont := continuousOn_halfSpaceMeanHittingTime P hcontMax hu hright hmeas hfin
  have hopen : IsOpen {b : ℝ | (b : EReal) < b_star} :=
    isOpen_Iio.preimage (EReal.continuous_coe_iff.mpr continuous_id)
  intro b hb
  exact ((ENNReal.continuousAt_toReal (hfin b hb).ne).comp
    ((hcont b hb).continuousAt (hopen.mem_nhds hb))).continuousWithinAt

/-- Lower limit $\lim_{b \to -\infty} \mathcal{T}_u(b).\mathrm{toReal} = 0$
(Section 5 Proposition, lines 647–686). -/
theorem tendsto_halfSpaceMeanHittingTime_atBot (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b_star : EReal} (hb_star : ⊥ < b_star)
    (hfin : ∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) :
    Tendsto (fun b : ℝ ↦ (halfSpaceMeanHittingTime P V u b).toReal) atBot (𝓝 0) := by
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, (b' : EReal) < b_star := by
    cases b_star using EReal.rec with
    | bot => exact absurd hb_star (lt_irrefl _)
    | top => exact ⟨0, EReal.coe_lt_top 0⟩
    | coe b₀ => exact ⟨b₀ - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hseq :
      Tendsto (fun n : ℕ ↦ halfSpaceMeanHittingTime P V u (b' - (n : ℝ))) atTop (𝓝 0) := by
    have hzero_int : (∫⁻ _ : ℝ in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞)) = 0 := lintegral_zero
    simp_rw [halfSpaceMeanHittingTime_eq_lintegral P V u _ (hmeas _)]
    rw [← hzero_int]
    refine tendsto_lintegral_of_dominated_convergence
      (fun t : ℝ ↦ ENNReal.ofReal (1 - halfSpaceHittingCDF P V u b' t.toNNReal))
      (fun n ↦ measurable_tailSurv_ennreal P V u (b' - (n : ℝ)))
      (fun n ↦ Eventually.of_forall fun t ↦ ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (halfSpaceHittingCDF_anti_threshold P V u t.toNNReal (by simp)) 1))
      (by
        rw [← halfSpaceMeanHittingTime_eq_lintegral P V u b' (hmeas b')]
        exact (hfin b' hb').ne)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hbot := tendsto_halfSpaceHittingCDF_atBot P hcontMax hu ht_pos (hright t.toNNReal ht_pos)
    have hsub : Tendsto (fun n : ℕ ↦ b' - (n : ℝ)) atTop atBot := by
      rw [Filter.tendsto_atBot]
      intro M
      obtain ⟨N, hN⟩ := exists_nat_gt (b' - M)
      rw [Filter.eventually_atTop]
      exact ⟨N, fun n hn ↦ by have := Nat.cast_le (α := ℝ).mpr hn; linarith⟩
    have hcf : Continuous (fun x : ℝ ↦ ENNReal.ofReal (1 - x)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
    have hc : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (1 - halfSpaceHittingCDF P V u (b' - (n : ℝ)) t.toNNReal))
        atTop (𝓝 (ENNReal.ofReal (1 - 1))) :=
      hcf.continuousAt.tendsto.comp (hbot.comp hsub)
    simpa using hc
  have hseq_real :
      Tendsto (fun n : ℕ ↦ (halfSpaceMeanHittingTime P V u (b' - (n : ℝ))).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hseq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_real ε hε
  filter_upwards [eventually_le_atBot (b' - (N : ℝ))] with b hb
  have hfin_N : halfSpaceMeanHittingTime P V u (b' - (N : ℝ)) < ⊤ :=
    hfin _ (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by simp)) hb')
  have htoReal_le := ENNReal.toReal_mono hfin_N.ne (halfSpaceMeanHittingTime_mono P V u hb)
  have hN_lt : (halfSpaceMeanHittingTime P V u (b' - (N : ℝ))).toReal < ε := by
    have hdist :=
      Real.dist_eq (halfSpaceMeanHittingTime P V u (b' - (N : ℝ))).toReal 0 ▸ hN N le_rfl
    simpa [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact htoReal_le.trans_lt hN_lt

/-- Finite-blowup left limit $\lim_{b \to (b_0)^-} \mathcal{T}_u(b) = \infty$ in
$\mathbb{R}_{\ge 0}^\infty$ when $\mathcal{T}_u(b_0) = \infty$
(Section 5 Proposition, lines 647–686). -/
theorem tendsto_halfSpaceMeanHittingTime_nhdsLT (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b₀ : ℝ} (hb₀ : halfSpaceMeanHittingTime P V u b₀ = ⊤) :
    Tendsto (halfSpaceMeanHittingTime P V u) (𝓝[<] b₀) (𝓝 ⊤) := by
  let c : ℕ → ℝ := fun n ↦ b₀ - 1 / ((n : ℝ) + 1)
  have hc_mono : Monotone c := fun m n hmn ↦
    sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by gcongr)) b₀
  have hc_lt : ∀ n : ℕ, c n < b₀ := fun n ↦ sub_lt_self b₀ (by positivity)
  have hc_tendsto : Tendsto c atTop (𝓝 b₀) := by
    simpa [c] using (tendsto_const_nhds (x := b₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hmct : Tendsto (fun n : ℕ ↦ halfSpaceMeanHittingTime P V u (c n)) atTop (𝓝 ⊤) := by
    rw [← hb₀]
    simp_rw [halfSpaceMeanHittingTime_eq_lintegral P V u _ (hmeas _)]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (measurable_tailSurv_ennreal P V u (c n)).aemeasurable)
      (Eventually.of_forall fun t m n hmn ↦ ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (halfSpaceHittingCDF_anti_threshold P V u t.toNNReal (hc_mono hmn)) 1))
      (ae_Ioi_tailSurv_tendsto P hcontMax hu hright hmeas hc_tendsto)
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro x
  obtain ⟨N, hN⟩ := (hmct.eventually (lt_mem_nhds (ENNReal.coe_lt_top (r := x)))).exists
  filter_upwards [Ico_mem_nhdsLT (hc_lt N)] with b ⟨hcb, _⟩
  exact hN.trans_le (halfSpaceMeanHittingTime_mono P V u hcb)

/-- Infinite-threshold limit $\lim_{b \to \infty} \mathcal{T}_u(b) = \infty$ in
$\mathbb{R}_{\ge 0}^\infty$ (Section 5 Proposition, lines 647–686). -/
theorem tendsto_halfSpaceMeanHittingTime_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b))) :
    Tendsto (halfSpaceMeanHittingTime P V u) atTop (𝓝 ⊤) := by
  have hmct : Tendsto (fun n : ℕ ↦ halfSpaceMeanHittingTime P V u (n : ℝ)) atTop (𝓝 ⊤) := by
    have htop_int : (∫⁻ _ : ℝ in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞)) = ⊤ := by
      rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioi]
    simp_rw [halfSpaceMeanHittingTime_eq_lintegral P V u _ (hmeas _)]
    rw [← htop_int]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (measurable_tailSurv_ennreal P V u (n : ℝ)).aemeasurable)
      (Eventually.of_forall fun t m n hmn ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left
        (halfSpaceHittingCDF_anti_threshold P V u t.toNNReal (Nat.cast_le.mpr hmn)) 1))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hseq : Tendsto (fun n : ℕ ↦ halfSpaceHittingCDF P V u (n : ℝ) t.toNNReal) atTop (𝓝 0) :=
      (tendsto_halfSpaceHittingCDF_atTop P hcontMax hu ht_pos
        (hright t.toNNReal ht_pos) (fun b' ↦ (hmeas b') measurableSet_Iic)).comp
        tendsto_natCast_atTop_atTop
    have hcf : Continuous (fun x : ℝ ↦ ENNReal.ofReal (1 - x)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
    have hc : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (1 - halfSpaceHittingCDF P V u (n : ℝ) t.toNNReal))
        atTop (𝓝 (ENNReal.ofReal (1 - 0))) :=
      hcf.continuousAt.tendsto.comp hseq
    simpa using hc
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro x
  obtain ⟨N, hN⟩ := (hmct.eventually (lt_mem_nhds (ENNReal.coe_lt_top (r := x)))).exists
  filter_upwards [eventually_ge_atTop (N : ℝ)] with b hb
  exact hN.trans_le (halfSpaceMeanHittingTime_mono P V u hb)

private lemma returnPeriodThreshold_set_props (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b_star : EReal} (hb_star : ⊥ < b_star)
    (hfin : ∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤)
    (htop : ∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤)
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤) :
    let T : Set ℝ := {b : ℝ | halfSpaceMeanHittingTime P V u b = t_r}
    IsClosed T ∧ T.Nonempty ∧ BddBelow T := by
  intro T
  let f : ℝ → ℝ := fun b ↦ (halfSpaceMeanHittingTime P V u b).toReal
  have hr_pos : 0 < t_r.toReal := ENNReal.toReal_pos ht_pos.ne' ht_fin.ne
  have hr_ofReal : ENNReal.ofReal t_r.toReal = t_r := ENNReal.ofReal_toReal ht_fin.ne
  have hf_atBot : Tendsto f atBot (𝓝 0) :=
    tendsto_halfSpaceMeanHittingTime_atBot P hcontMax hu hright hmeas hb_star hfin
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, (a₀ : EReal) < b_star := by
    cases b_star using EReal.rec with
    | bot => exact absurd hb_star (lt_irrefl _)
    | top => exact ⟨0, EReal.coe_lt_top 0⟩
    | coe b₀ => exact ⟨b₀ - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨a, ha_lim, ha_le⟩ :=
    ((hf_atBot.eventually (gt_mem_nhds hr_pos)).and (eventually_le_atBot a₀)).exists
  have ha_star : (a : EReal) < b_star := (EReal.coe_le_coe_iff.mpr ha_le).trans_lt ha₀
  have ha_lt_t : halfSpaceMeanHittingTime P V u a < t_r := by
    rw [← ENNReal.ofReal_toReal (hfin a ha_star).ne, ← hr_ofReal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr ha_lim
  obtain ⟨c, hc_star, ht_lt_c⟩ :
      ∃ c : ℝ, (c : EReal) < b_star ∧ t_r < halfSpaceMeanHittingTime P V u c := by
    cases b_star using EReal.rec with
    | bot => exact absurd hb_star (lt_irrefl _)
    | top =>
      obtain ⟨c, hc⟩ := ((tendsto_halfSpaceMeanHittingTime_atTop
        P hcontMax hu hright hmeas).eventually (lt_mem_nhds ht_fin)).exists
      exact ⟨c, EReal.coe_lt_top c, hc⟩
    | coe b₀ =>
      have hlt :=
        tendsto_halfSpaceMeanHittingTime_nhdsLT P hcontMax hu hright hmeas (htop b₀ le_rfl)
      obtain ⟨c, hc_gt, hc_lt⟩ :=
        ((hlt.eventually (lt_mem_nhds ht_fin)).and self_mem_nhdsWithin).exists
      exact ⟨c, EReal.coe_lt_coe_iff.mpr hc_lt, hc_gt⟩
  have hc_real_gt : t_r.toReal < f c :=
    (ENNReal.toReal_lt_toReal ht_fin.ne (hfin c hc_star).ne).mpr ht_lt_c
  have hac : a ≤ c := by
    by_contra hlt; push Not at hlt
    exact not_lt.mpr (halfSpaceMeanHittingTime_mono P V u hlt.le) (ha_lt_t.trans ht_lt_c)
  have hf_cont := continuousOn_toReal_halfSpaceMeanHittingTime P hcontMax hu hright hmeas hfin
  have hIic_sub : Set.Iic c ⊆ {b : ℝ | (b : EReal) < b_star} :=
    fun b hb ↦ (EReal.coe_le_coe_iff.mpr hb).trans_lt hc_star
  have hT_eq : T = Set.Iic c ∩ f ⁻¹' {t_r.toReal} := by
    ext b
    simp only [T, mem_ofPred_eq, mem_inter_iff, mem_Iic, mem_preimage, mem_singleton_iff]
    refine ⟨fun hb ↦ ⟨?_, by simp [f, hb]⟩, fun ⟨hbc, hfb⟩ ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      have hle := halfSpaceMeanHittingTime_mono P V u hlt.le
      rw [hb] at hle
      exact not_le.mpr ht_lt_c hle
    · rw [← ENNReal.ofReal_toReal (hfin b (hIic_sub hbc)).ne, ← hr_ofReal]
      exact congrArg ENNReal.ofReal hfb
  refine ⟨?_, ?_, ⟨a, fun b hb ↦ ?_⟩⟩
  · rw [hT_eq]
    exact (hf_cont.mono hIic_sub).preimage_isClosed_of_isClosed isClosed_Iic isClosed_singleton
  · obtain ⟨b₀, hb₀_icc, hb₀_eq⟩ := intermediate_value_Icc hac
      (hf_cont.mono fun _ hb ↦ hIic_sub hb.2) ⟨ha_lim.le, hc_real_gt.le⟩
    exact ⟨b₀, by rw [hT_eq]; exact ⟨hb₀_icc.2, hb₀_eq⟩⟩
  · by_contra hba; push Not at hba
    have hle := halfSpaceMeanHittingTime_mono P V u hba.le
    change halfSpaceMeanHittingTime P V u b = t_r at hb
    rw [hb] at hle
    exact not_le.mpr ha_lt_t hle

/-- Attainability of the directional return-period threshold $C_T(u)$: for $t_r \in (0, \infty)$,
under the hypotheses of the Section 5 Proposition (lines 647–686),
$\mathcal{T}_u(C_T(u)) = t_r$. -/
theorem returnPeriodThreshold_attained (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b_star : EReal} (hb_star : ⊥ < b_star)
    (hfin : ∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤)
    (htop : ∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤)
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤) :
    halfSpaceMeanHittingTime P V u (returnPeriodThreshold P V t_r u) = t_r := by
  obtain ⟨hclosed, hne, hbdd⟩ :=
    returnPeriodThreshold_set_props P hcontMax hu hright hmeas hb_star hfin htop ht_pos ht_fin
  rw [returnPeriodThreshold_def]
  exact hclosed.csInf_mem hne hbdd

/-- Strict mean-hitting-time bound below $C_T(u)$: if $b < C_T(u)$, then
$\mathcal{T}_u(b) < t_r$. -/
theorem halfSpaceMeanHittingTime_lt_of_lt_returnPeriodThreshold (P : Measure Ω)
    [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b_star : EReal} (hb_star : ⊥ < b_star)
    (hfin : ∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤)
    (htop : ∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤)
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤) {b : ℝ}
    (hb : b < returnPeriodThreshold P V t_r u) :
    halfSpaceMeanHittingTime P V u b < t_r := by
  obtain ⟨_, _, hbdd⟩ :=
    returnPeriodThreshold_set_props P hcontMax hu hright hmeas hb_star hfin htop ht_pos ht_fin
  have hnot : b ∉ {b' : ℝ | halfSpaceMeanHittingTime P V u b' = t_r} :=
    fun hmem ↦ not_le.mpr hb (returnPeriodThreshold_def P V t_r u ▸ csInf_le hbdd hmem)
  have hle : halfSpaceMeanHittingTime P V u b ≤ t_r := by
    rw [← returnPeriodThreshold_attained P hcontMax hu hright hmeas hb_star hfin htop
      ht_pos ht_fin]
    exact halfSpaceMeanHittingTime_mono P V u hb.le
  exact lt_of_le_of_ne hle hnot

/-- Equivalence between $C_T(u) \le b$ and $t_r \le \mathcal{T}_u(b)$. -/
theorem returnPeriodThreshold_le_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    {b_star : EReal} (hb_star : ⊥ < b_star)
    (hfin : ∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤)
    (htop : ∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤)
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤) (b : ℝ) :
    returnPeriodThreshold P V t_r u ≤ b ↔ t_r ≤ halfSpaceMeanHittingTime P V u b := by
  refine ⟨fun hb ↦ ?_, fun ht_le ↦ ?_⟩
  · rw [← returnPeriodThreshold_attained P hcontMax hu hright hmeas hb_star hfin htop
      ht_pos ht_fin]
    exact halfSpaceMeanHittingTime_mono P V u hb
  · by_contra hlt; push Not at hlt
    exact not_le.mpr
      (halfSpaceMeanHittingTime_lt_of_lt_returnPeriodThreshold
        P hcontMax hu hright hmeas hb_star hfin htop ht_pos ht_fin hlt)
      ht_le

end ReturnPeriodContinuity

end Papers.arxiv_2305_09239

end

