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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2305_09239.ConvexGeometry

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Process Hitting Times, Contour Optimization Reductions, and I.I.D. Geometric Bounds

This module formalizes the stochastic-process hitting times, environmental contour validity and
properness criteria, supporting half-space optimization reductions, i.i.d. piecewise-constant
geometric return-period bounds, and deterministic structural response bounds from Sections 1–4 of
Åsmund Hausken Sande, *Convex Environmental Contours for Non-Stationary Processes*
(`arXiv:2305.09239`):

- First hitting time $\tau_{\mathcal{F}} = \inf \{ t \ge 0 : V_t \in \mathcal{F} \}$ in
  `ℝ≥0∞ = WithTop ℝ≥0` (`firstHittingTime`), together with antitonicity in $\mathcal{F}$ and
  elementary upper and lower bounds (`firstHittingTime_anti`, `firstHittingTime_le_of_mem`,
  `notMem_of_lt_firstHittingTime`, `firstHittingTime_univ`, `firstHittingTime_empty`).
- Exceedence probability $P_e(\mathcal{B}, \mathcal{E})$ (`exceedenceProb`), return period
  $T_r(\mathcal{B})$ (`returnPeriod`), survival probability $Q_s(\mathcal{B})$ (`survivalProb`),
  directional thresholds $C_e(u)$, $C_Q(u)$, and $C_T(u)$ (`exceedenceThreshold`,
  `quantileThreshold`, `returnPeriodThreshold`), and valid and proper contour predicates in the
  exceedence, return-period, and quantile senses (`IsValidExceedenceContour`,
  `IsProperExceedenceContour`, `IsValidReturnPeriodContour`, `IsProperReturnPeriodContour`,
  `IsValidQuantileContour`, `IsProperQuantileContour`).
- Maximal half-space reduction theorems (`survivalProb_eq_iInf_sphere`,
  `returnPeriod_eq_iInf_sphere`, `exceedenceProb_eq_iSup_sphere`) reducing optimization over the
  entire failure class $\mathcal{E}(\mathcal{B})$ to supporting half-spaces
  $\Pi^+(u, B(\mathcal{B}, u))$ over $u \in S^{d-1}$ when $\mathcal{B}$ is compact, convex, and
  has nonempty interior, paired with the empty-interior counterexamples
  `returnPeriod_horizSegment2D_eq_zero`, `survivalProb_horizSegment2D_eq_zero`, and
  `exceedenceProb_horizSegment2D_eq_one`.
- The i.i.d. piecewise-constant environmental process $V_t = W_{\lfloor t / \Delta t \rfloor}$
  (`piecewiseConstProcess`), exact geometric survival probabilities
  `measureReal_nat_mul_lt_firstHittingTime_piecewiseConstProcess`, closed-form geometric
  series expectations (`lintegral_firstHittingTime_piecewiseConstProcess`,
  `lintegral_hittingAfter_piecewiseConstProcess_dt`,
  `returnPeriod_piecewiseConstProcess_ge_of_exceedenceProb_le`), and discrete-time contour
  equivalences relating exceedence contours to quantile contours
  (`isValidExceedenceContour_iff_isValidQuantileContour_piecewiseConstProcess`), 0-indexed
  return-period contours
  (`isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess`), and
  period-endpoint return-period validity
  (`isValidExceedenceContour_iff_le_iInf_hittingAfter_dt`).
- Deterministic response capacity $y_{\mathrm{cap}} = \sup_{b \in \partial \mathcal{B}} y(b)$
  (`detResponseCap`), failure region $\{ v \mid y_{\mathrm{cap}} < y(v) \}$
  (`detResponseFailureSet`), failure-class membership (`detResponseFailureSet_mem_failureClass`),
  and the resulting return-period bounds (`detResponse_returnPeriod_le`,
  `detResponse_returnPeriod_le_of_exists_frontier_max`).

## Main declarations

- `firstHittingTime`: first hitting time $\tau_{\mathcal{F}}$ of a failure set $\mathcal{F}$ by a
  process $V : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}^d$.
- `exceedenceProb`, `returnPeriod`, `survivalProb`: worst-case exceedence probability, expected
  return period, and survival probability over $\mathcal{E}(\mathcal{B})$.
- `exceedenceThreshold`, `quantileThreshold`, `returnPeriodThreshold`: directional thresholds
  $C_e(u)$, $C_Q(u)$, and $C_T(u)$.
- `IsValidExceedenceContour`, `IsProperExceedenceContour`, `IsValidReturnPeriodContour`,
  `IsProperReturnPeriodContour`, `IsValidQuantileContour`, `IsProperQuantileContour`: validity and
  properness predicates for environmental contours.
- `survivalProb_eq_iInf_sphere`, `returnPeriod_eq_iInf_sphere`, `exceedenceProb_eq_iSup_sphere`,
  `hittingAfter_dt_iInf_eq_iInf_sphere`:
  reduction of failure-class extrema to supporting upper half-spaces over $S^{d-1}$.
- `returnPeriod_horizSegment2D_eq_zero`, `survivalProb_horizSegment2D_eq_zero`,
  `exceedenceProb_horizSegment2D_eq_one`: empty-interior counterexamples showing
  $T_r(\mathcal{B}) = 0$, $Q_s(\mathcal{B}) = 0$, and $P_e(\mathcal{B}, \mathcal{E}) = 1$ when
  $\mathrm{int}(\mathcal{B}) = \emptyset$.
- `piecewiseConstProcess`, `measureReal_nat_mul_lt_firstHittingTime_piecewiseConstProcess`,
  `lintegral_firstHittingTime_piecewiseConstProcess`,
  `lintegral_hittingAfter_piecewiseConstProcess_dt`,
  `isValidExceedenceContour_iff_isValidQuantileContour_piecewiseConstProcess`,
  `isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess`,
  `isValidExceedenceContour_iff_le_iInf_hittingAfter_dt`: i.i.d.
  piecewise-constant process, exact geometric survival/expectation formulas, and exceedence vs.
  quantile / return-period contour equivalences.
- `detResponseCap`, `detResponseFailureSet`, `detResponseFailureSet_mem_failureClass`,
  `detResponse_returnPeriod_le`, `detResponse_returnPeriod_le_of_exists_frontier_max`: deterministic
  structural response capacity and return-period bounds.

## Source correspondence

Source paper: `main.tex` (`arXiv:2305.09239`).

- `\label{eq:exprob}`, `\label{eq:restriction0}`, `\label{def:Cu}`: `exceedenceProb`,
  `exceedenceThreshold`, `IsValidExceedenceContour`, `IsProperExceedenceContour`.
- `\label{eq:exprobhalf}`: `exceedenceProb_eq_iSup_sphere`,
  `IsProperExceedenceContour.isValid`.
- `\label{sec:classiccontour}` (first hitting time and i.i.d. geometric bound): `firstHittingTime`,
  `firstHittingTime_def`, `firstHittingTime_anti`, `firstHittingTime_le_of_mem`,
  `notMem_of_lt_firstHittingTime`, `firstHittingTime_univ`, `firstHittingTime_empty`,
  `piecewiseConstProcess`, `measureReal_nat_mul_lt_firstHittingTime_piecewiseConstProcess`,
  `lintegral_firstHittingTime_piecewiseConstProcess`,
  `lintegral_hittingAfter_piecewiseConstProcess_dt`,
  `returnPeriod_piecewiseConstProcess_ge_of_exceedenceProb_le`.
- `\label{eq:returnperiod}`, `\label{eq:restriction1}`, `\label{eq:restriction2}`, `\label{def:CQ}`,
  `\label{def:CT}`: `returnPeriod`, `survivalProb`, `quantileThreshold`, `returnPeriodThreshold`,
  `IsValidReturnPeriodContour`, `IsProperReturnPeriodContour`, `IsValidQuantileContour`,
  `IsProperQuantileContour`.
- `\label{sec:dyncontour}` (i.i.d. equivalences, `main.tex:334, 372, 380`):
  `isValidExceedenceContour_iff_isValidQuantileContour_piecewiseConstProcess`,
  `isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess`,
  `isValidExceedenceContour_iff_le_iInf_hittingAfter_dt`.
- `\label{prop:maxhalfspace}`: `survivalProb_eq_iInf_sphere`, `returnPeriod_eq_iInf_sphere`,
  `hittingAfter_dt_iInf_eq_iInf_sphere`,
  `IsProperReturnPeriodContour.isValid`, `IsProperQuantileContour.isValid`,
  `returnPeriod_horizSegment2D_eq_zero`, `survivalProb_horizSegment2D_eq_zero`.
- `\label{sec:detresponse}`: `detResponseCap`, `detResponseFailureSet`,
  `le_detResponseCap_of_exists_frontier_max`, `detResponseFailureSet_mem_failureClass`,
  `detResponse_returnPeriod_le`, `detResponse_returnPeriod_le_of_exists_frontier_max`.

## Formalization notes

- Statement discrepancy in `\label{prop:maxhalfspace}` and `\label{eq:exprobhalf}`: reducing the
  infimum of $\mathbb{E}[\tau_{\mathcal{F}}]$ or $\mathbb{P}(\tau_{\mathcal{F}} > t_s)$ (or the
  supremum of $\mathbb{P}(X \in \mathcal{F})$) over $\mathcal{F} \in \mathcal{E}(\mathcal{B})$ to
  supporting half-spaces $\Pi^+(u, B(\mathcal{B}, u))$ over $u \in S^{d-1}$ requires
  $\mathrm{int}(\mathcal{B}) \neq \emptyset$ (and $d \ge 1$ so $S^{d-1} \neq \emptyset$). When
  $\mathrm{int}(\mathcal{B}) = \emptyset$ for a closed set $\mathcal{B}$ (such as
  `horizSegment2D` in $\mathbb{R}^2$), $\mathbb{R}^d \in \mathcal{E}(\mathcal{B})$, forcing
  $T_r(\mathcal{B}) = 0$ (`returnPeriod_horizSegment2D_eq_zero`), $Q_s(\mathcal{B}) = 0$
  (`survivalProb_horizSegment2D_eq_zero`), and $P_e(\mathcal{B}, \mathcal{E}) = 1$
  (`exceedenceProb_horizSegment2D_eq_one`).
- Time-indexing discrepancy for the i.i.d. piecewise-constant process (`main.tex:334, 372, 894`):
  evaluating $V_t = W_{\lfloor t / \Delta t \rfloor}$ starting at $t = 0$ gives
  $\mathbb{E}[\tau_{\mathcal{F}}] = \Delta t (1 - p) / p$
  (`lintegral_firstHittingTime_piecewiseConstProcess`), so 0-indexed return-period contour validity
  (`IsValidReturnPeriodContour`) matches exceedence-contour validity at target
  $\Delta t (1 - p_e) / p_e$
  (`isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess`) rather than
  $\Delta t / p_e$, whereas recording failure from period endpoints $t \ge \Delta t$ onward
  (`MeasureTheory.hittingAfter V F dt`) gives $\mathbb{E}[\tau_{\mathcal{F}}] = \Delta t / p$
  (`lintegral_hittingAfter_piecewiseConstProcess_dt`) and contour equivalence at $\Delta t / p_e$
  (`isValidExceedenceContour_iff_le_iInf_hittingAfter_dt`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_09239

/-! ### 1. First hitting time of a failure set -/

section FirstHittingTime

variable {Ω : Type*} {d : ℕ}

/-- The first hitting time $\tau_{\mathcal{F}}(\omega) = \inf \{ t \ge 0 : V_t(\omega) \in
\mathcal{F} \}$ of a set $\mathcal{F} \subseteq \mathbb{R}^d$ by a process
$V : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}^d$, taking values in
$\mathbb{R}_{\ge 0}^\infty = \mathrm{WithTop}\,\mathbb{R}_{\ge 0}$. -/
noncomputable def firstHittingTime (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) : Ω → ℝ≥0∞ :=
  MeasureTheory.hittingAfter V F 0

/-- Definitional unfolding of `firstHittingTime`. -/
theorem firstHittingTime_def (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    firstHittingTime V F = MeasureTheory.hittingAfter V F 0 := (rfl)

/-- Pointwise evaluation of `firstHittingTime`. -/
@[simp, grind =]
theorem firstHittingTime_apply (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) :
    firstHittingTime V F ω = MeasureTheory.hittingAfter V F 0 ω := (rfl)

/-- Larger failure sets are hit no later than smaller failure sets: if
$\mathcal{F}_1 \subseteq \mathcal{F}_2$, then
$\tau_{\mathcal{F}_2}(\omega) \le \tau_{\mathcal{F}_1}(\omega)$. -/
theorem firstHittingTime_anti {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))} (hF : F₁ ⊆ F₂) (ω : Ω) :
    firstHittingTime V F₂ ω ≤ firstHittingTime V F₁ ω :=
  MeasureTheory.hittingAfter_anti V 0 hF ω

/-- If $V_s(\omega) \in \mathcal{F}$ at time $s \ge 0$, then
$\tau_{\mathcal{F}}(\omega) \le s$. -/
theorem firstHittingTime_le_of_mem {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {F : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ≥0} {ω : Ω} (hs : V s ω ∈ F) :
    firstHittingTime V F ω ≤ (s : ℝ≥0∞) :=
  MeasureTheory.hittingAfter_le_of_mem bot_le hs

/-- If $s < \tau_{\mathcal{F}}(\omega)$, then $V_s(\omega) \notin \mathcal{F}$. -/
theorem notMem_of_lt_firstHittingTime {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {F : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ≥0} {ω : Ω}
    (hs : (s : ℝ≥0∞) < firstHittingTime V F ω) :
    V s ω ∉ F :=
  MeasureTheory.notMem_of_lt_hittingAfter hs bot_le

/-- The first hitting time of the whole space $\mathbb{R}^d$ is identically $0$. -/
@[simp, grind =]
theorem firstHittingTime_univ (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    firstHittingTime V Set.univ = fun _ ↦ 0 :=
  MeasureTheory.hittingAfter_univ 0

/-- The first hitting time of the empty set $\emptyset$ is identically $\top$. -/
@[simp, grind =]
theorem firstHittingTime_empty (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    firstHittingTime V ∅ = fun _ ↦ ⊤ :=
  MeasureTheory.hittingAfter_empty 0

/-- Strict inequality $\tau_{\mathcal{F}}(\omega) < t$ holds if and only if $V_s(\omega) \in
\mathcal{F}$ for some $s \in [0, t)$. -/
theorem firstHittingTime_lt_iff {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {F : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ≥0} {ω : Ω} :
    firstHittingTime V F ω < (t : ℝ≥0∞) ↔ ∃ s ∈ Set.Ico (0 : ℝ≥0) t, V s ω ∈ F :=
  MeasureTheory.hittingAfter_lt_iff

/-- The first hitting time equals $\top$ if and only if the trajectory never enters
$\mathcal{F}$. -/
theorem firstHittingTime_eq_top_iff {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {F : Set (EuclideanSpace ℝ (Fin d))} {ω : Ω} :
    firstHittingTime V F ω = ⊤ ↔ ∀ s : ℝ≥0, V s ω ∉ F := by
  change MeasureTheory.hittingAfter V F 0 ω = (⊤ : WithTop ℝ≥0) ↔ _
  rw [MeasureTheory.hittingAfter_eq_top_iff]
  exact ⟨fun h s ↦ h s bot_le, fun h s _ ↦ h s⟩

end FirstHittingTime

/-! ### 2. Exceedence probability, return period, survival probability, and contours -/

section ContourCriteria

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The worst-case exceedence probability
$P_e(\mathcal{B}, \mathcal{E}) = \sup_{\mathcal{F} \in \mathcal{E}(\mathcal{B})}
\mathbb{P}(X \in \mathcal{F})$ of a region $\mathcal{B} \subseteq \mathbb{R}^d$. -/
noncomputable def exceedenceProb (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨆ F ∈ failureClass B, P.real {ω | X ω ∈ F}

/-- Definitional unfolding of `exceedenceProb`. -/
theorem exceedenceProb_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    exceedenceProb P X B = ⨆ F ∈ failureClass B, P.real {ω | X ω ∈ F} := (rfl)

/-- The worst-case return period
$T_r(\mathcal{B}) = \inf_{\mathcal{F} \in \mathcal{E}(\mathcal{B})}
\mathbb{E}[\tau_{\mathcal{F}}]$ of a region $\mathcal{B} \subseteq \mathbb{R}^d$, valued in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def returnPeriod (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ F ∈ failureClass B, ∫⁻ ω, firstHittingTime V F ω ∂P

/-- Definitional unfolding of `returnPeriod`. -/
theorem returnPeriod_def (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    returnPeriod P V B = ⨅ F ∈ failureClass B, ∫⁻ ω, firstHittingTime V F ω ∂P := (rfl)

/-- The worst-case survival probability
$Q_s(\mathcal{B}) = \inf_{\mathcal{F} \in \mathcal{E}(\mathcal{B})}
\mathbb{P}(\tau_{\mathcal{F}} > t_s)$ of a region $\mathcal{B} \subseteq \mathbb{R}^d$ at
survival horizon $t_s \ge 0$. -/
noncomputable def survivalProb (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_s : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf ((fun F ↦ P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V F ω}) '' failureClass B)

/-- Definitional unfolding of `survivalProb`. -/
theorem survivalProb_def (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_s : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin d))) :
    survivalProb P V t_s B =
      sInf ((fun F ↦ P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V F ω}) '' failureClass B) :=
  (rfl)

/-- The directional exceedence threshold
$C_e(u) = \inf \{ c \in \mathbb{R} : \mathbb{P}(\langle u, X \rangle > c) = p_e \}$. -/
noncomputable def exceedenceThreshold (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (p_e : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {c : ℝ | P.real {ω | c < ⟪u, X ω⟫_ℝ} = p_e}

/-- Definitional unfolding of `exceedenceThreshold`. -/
theorem exceedenceThreshold_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (p_e : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    exceedenceThreshold P X p_e u = sInf {c : ℝ | P.real {ω | c < ⟪u, X ω⟫_ℝ} = p_e} := (rfl)

/-- The directional quantile threshold
$C_Q(u) = \inf \{ b \in \mathbb{R} : \mathbb{P}(\tau_{\Pi^+(u, b)} > t_s) = q_s \}$. -/
noncomputable def quantileThreshold (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_s : ℝ≥0) (q_s : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {b : ℝ | P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω} = q_s}

/-- Definitional unfolding of `quantileThreshold`. -/
theorem quantileThreshold_def (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_s : ℝ≥0) (q_s : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    quantileThreshold P V t_s q_s u =
      sInf {b : ℝ |
        P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω} = q_s} := (rfl)

/-- The directional return-period threshold
$C_T(u) = \inf \{ b \in \mathbb{R} : \mathbb{E}[\tau_{\Pi^+(u, b)}] = t_r \}$. -/
noncomputable def returnPeriodThreshold (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_r : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {b : ℝ | (∫⁻ ω, firstHittingTime V (upperHalfSpace u b) ω ∂P) = t_r}

/-- Definitional unfolding of `returnPeriodThreshold`. -/
theorem returnPeriodThreshold_def (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_r : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin d)) :
    returnPeriodThreshold P V t_r u =
      sInf {b : ℝ | (∫⁻ ω, firstHittingTime V (upperHalfSpace u b) ω ∂P) = t_r} := (rfl)

/-- A contour $\partial \mathcal{B}$ is valid in the exceedence probability sense at level $p_e$ if
$\mathcal{B}$ is compact and convex and $P_e(\mathcal{B}, \mathcal{E}) \le p_e$. -/
def IsValidExceedenceContour (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (p_e : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact B ∧ Convex ℝ B ∧ exceedenceProb P X B ≤ p_e

/-- Definitional unfolding of `IsValidExceedenceContour`. -/
theorem isValidExceedenceContour_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (p_e : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsValidExceedenceContour P X p_e B ↔
      IsCompact B ∧ Convex ℝ B ∧ exceedenceProb P X B ≤ p_e := Iff.rfl

/-- A contour $\partial \mathcal{B}$ is proper in the exceedence probability sense at level $p_e$
if $\mathcal{B}$ is compact and convex and
$\mathbb{P}(X \in \Pi^+(u, B(\mathcal{B}, u))) = p_e$ for all $u \in S^{d-1}$. -/
def IsProperExceedenceContour (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (p_e : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact B ∧ Convex ℝ B ∧
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      P.real {ω | X ω ∈ upperHalfSpace u (dirSupport B u)} = p_e

/-- Definitional unfolding of `IsProperExceedenceContour`. -/
theorem isProperExceedenceContour_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (p_e : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsProperExceedenceContour P X p_e B ↔
      IsCompact B ∧ Convex ℝ B ∧
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          P.real {ω | X ω ∈ upperHalfSpace u (dirSupport B u)} = p_e := Iff.rfl

/-- A contour $\partial \mathcal{B}$ is valid in the return period sense at target $t_r$ if
$\mathcal{B}$ is compact and convex and $T_r(\mathcal{B}) \ge t_r$. -/
def IsValidReturnPeriodContour (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_r : ℝ≥0∞) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact B ∧ Convex ℝ B ∧ t_r ≤ returnPeriod P V B

/-- Definitional unfolding of `IsValidReturnPeriodContour`. -/
theorem isValidReturnPeriodContour_def (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_r : ℝ≥0∞) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsValidReturnPeriodContour P V t_r B ↔
      IsCompact B ∧ Convex ℝ B ∧ t_r ≤ returnPeriod P V B := Iff.rfl

/-- A contour $\partial \mathcal{B}$ is proper in the return period sense at target $t_r$ if
$\mathcal{B}$ is compact and convex and
$\mathbb{E}[\tau_{\Pi^+(u, B(\mathcal{B}, u))}] = t_r$ for all $u \in S^{d-1}$. -/
def IsProperReturnPeriodContour (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_r : ℝ≥0∞) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact B ∧ Convex ℝ B ∧
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫⁻ ω, firstHittingTime V (upperHalfSpace u (dirSupport B u)) ω ∂P) = t_r

/-- Definitional unfolding of `IsProperReturnPeriodContour`. -/
theorem isProperReturnPeriodContour_def (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_r : ℝ≥0∞) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsProperReturnPeriodContour P V t_r B ↔
      IsCompact B ∧ Convex ℝ B ∧
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫⁻ ω, firstHittingTime V (upperHalfSpace u (dirSupport B u)) ω ∂P) = t_r := Iff.rfl

/-- A contour $\partial \mathcal{B}$ is valid in the quantile sense at survival horizon $t_s$ and
level $q_s$ if $\mathcal{B}$ is compact and convex and $Q_s(\mathcal{B}) \ge q_s$. -/
def IsValidQuantileContour (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_s : ℝ≥0) (q_s : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact B ∧ Convex ℝ B ∧ q_s ≤ survivalProb P V t_s B

/-- Definitional unfolding of `IsValidQuantileContour`. -/
theorem isValidQuantileContour_def (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_s : ℝ≥0) (q_s : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsValidQuantileContour P V t_s q_s B ↔
      IsCompact B ∧ Convex ℝ B ∧ q_s ≤ survivalProb P V t_s B := Iff.rfl

/-- A contour $\partial \mathcal{B}$ is proper in the quantile sense at survival horizon $t_s$ and
level $q_s$ if $\mathcal{B}$ is compact and convex and
$\mathbb{P}(\tau_{\Pi^+(u, B(\mathcal{B}, u))} > t_s) = q_s$ for all $u \in S^{d-1}$. -/
def IsProperQuantileContour (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_s : ℝ≥0) (q_s : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact B ∧ Convex ℝ B ∧
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u (dirSupport B u)) ω} = q_s

/-- Definitional unfolding of `IsProperQuantileContour`. -/
theorem isProperQuantileContour_def (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t_s : ℝ≥0) (q_s : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsProperQuantileContour P V t_s q_s B ↔
      IsCompact B ∧ Convex ℝ B ∧
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          P.real {ω |
            (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u (dirSupport B u)) ω} = q_s :=
  Iff.rfl

end ContourCriteria

/-! ### 3. Maximal half-space reduction and empty-interior counterexamples -/

section MaximalHalfSpace

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma sphere_nonempty [NeZero d] :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]

private lemma bddBelow_image_measureReal {α : Type*} (S : Set α) (P : Measure Ω)
    (E : α → Set Ω) :
    BddBelow ((fun a ↦ P.real (E a)) '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, _, rfl⟩
  exact measureReal_nonneg

private lemma measureReal_le_one (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := s))

private lemma bddAbove_iSup_mem_measureReal {α : Type*} (S : Set α) (P : Measure Ω)
    [IsProbabilityMeasure P] (E : α → Set Ω) :
    BddAbove (range fun a ↦ ⨆ (_ : a ∈ S), P.real (E a)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  by_cases ha : a ∈ S
  · simp only [ha, ciSup_pos]
    exact measureReal_le_one P (E a)
  · simp [ha]

private lemma exists_sphere_subset_upperHalfSpace_dirSupport
    {B F : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_int : (interior B).Nonempty) (hF_mem : F ∈ failureClass B) (hF_ne : F.Nonempty) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      F ⊆ upperHalfSpace u (dirSupport B u) := by
  have hB_ne : B.Nonempty := hB_int.mono interior_subset
  rw [mem_failureClass] at hF_mem
  obtain ⟨u, hu, c, hBc, hFc⟩ := exists_separating_sphere_of_inter_subset_frontier
    hB_conv hF_mem.1 hB_int hF_ne ((inter_comm B F).subset.trans hF_mem.2)
  have hdir_le : dirSupport B u ≤ c := (dirSupport_le_iff hB_ne hB_cpt.isBounded).mpr hBc
  exact ⟨u, hu, hFc.trans (upperHalfSpace_anti u hdir_le)⟩

/-- Maximal half-space reduction for survival probability (`\label{prop:maxhalfspace}`): when
$\mathcal{B} \subseteq \mathbb{R}^d$ ($d \ge 1$) is compact, convex, and has nonempty interior,
the infimum of $\mathbb{P}(\tau_{\mathcal{F}} > t_s)$ over all $\mathcal{F} \in
\mathcal{E}(\mathcal{B})$ equals the infimum over supporting upper half-spaces
$\Pi^+(u, B(\mathcal{B}, u))$ for $u \in S^{d-1}$. -/
theorem survivalProb_eq_iInf_sphere [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t_s : ℝ≥0)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_int : (interior B).Nonempty) :
    survivalProb P V t_s B =
      sInf ((fun u ↦
        P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u (dirSupport B u)) ω}) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let g : Set (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun F ↦ P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V F ω}
  have hB_ne : B.Nonempty := hB_int.mono interior_subset
  have hS_ne : S.Nonempty := sphere_nonempty
  have hbdd_F : BddBelow (g '' failureClass B) :=
    bddBelow_image_measureReal (failureClass B) P _
  have hbdd_S : BddBelow ((fun u ↦ g (upperHalfSpace u (dirSupport B u))) '' S) :=
    bddBelow_image_measureReal S P _
  apply le_antisymm
  · refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hmem : upperHalfSpace u (dirSupport B u) ∈ failureClass B :=
      upperHalfSpace_dirSupport_mem_failureClass hB_cpt.isClosed hB_ne hB_cpt.isBounded hu
    exact csInf_le hbdd_F ⟨upperHalfSpace u (dirSupport B u), hmem, rfl⟩
  · refine le_csInf ((nonempty_failureClass B).image _) ?_
    rintro _ ⟨F, hF, rfl⟩
    rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · obtain ⟨u₀, hu₀⟩ := hS_ne
      have hg_empty : g ∅ = 1 := by
        have hset : {ω : Ω | (t_s : ℝ≥0∞) < firstHittingTime V ∅ ω} = Set.univ := by
          ext ω
          simp only [firstHittingTime_empty, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact ENNReal.coe_lt_top
        change P.real {ω : Ω | (t_s : ℝ≥0∞) < firstHittingTime V ∅ ω} = 1
        rw [hset, probReal_univ]
      change sInf ((fun u ↦ g (upperHalfSpace u (dirSupport B u))) '' S) ≤ g ∅
      rw [hg_empty]
      exact (csInf_le hbdd_S ⟨u₀, hu₀, rfl⟩).trans (measureReal_le_one P _)
    · obtain ⟨u, hu, hF_sub⟩ :=
        exists_sphere_subset_upperHalfSpace_dirSupport hB_cpt hB_conv hB_int hF hF_ne
      have hg_le : g (upperHalfSpace u (dirSupport B u)) ≤ g F := by
        refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
        exact lt_of_lt_of_le hω (firstHittingTime_anti hF_sub ω)
      exact (csInf_le hbdd_S ⟨u, hu, rfl⟩).trans hg_le

/-- Maximal half-space reduction for return period (`\label{prop:maxhalfspace}`): when
$\mathcal{B} \subseteq \mathbb{R}^d$ is compact, convex, and has nonempty interior,
the infimum of $\mathbb{E}[\tau_{\mathcal{F}}]$ over all $\mathcal{F} \in
\mathcal{E}(\mathcal{B})$ equals the infimum over supporting upper half-spaces
$\Pi^+(u, B(\mathcal{B}, u))$ for $u \in S^{d-1}$. -/
theorem returnPeriod_eq_iInf_sphere (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_int : (interior B).Nonempty) :
    returnPeriod P V B =
      ⨅ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ ω, firstHittingTime V (upperHalfSpace u (dirSupport B u)) ω ∂P := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have hB_ne : B.Nonempty := hB_int.mono interior_subset
  apply le_antisymm
  · refine le_iInf₂ fun u hu ↦ ?_
    have hmem : upperHalfSpace u (dirSupport B u) ∈ failureClass B :=
      upperHalfSpace_dirSupport_mem_failureClass hB_cpt.isClosed hB_ne hB_cpt.isBounded hu
    exact iInf₂_le (upperHalfSpace u (dirSupport B u)) hmem
  · refine le_iInf₂ fun F hF ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · rw [firstHittingTime_empty, lintegral_const, measure_univ, mul_one]
      exact le_top
    · obtain ⟨u, hu, hF_sub⟩ :=
        exists_sphere_subset_upperHalfSpace_dirSupport hB_cpt hB_conv hB_int hF hF_ne
      refine (iInf₂_le u hu).trans (lintegral_mono fun ω ↦ ?_)
      exact firstHittingTime_anti hF_sub ω

/-- Maximal half-space reduction for exceedence probability (`\label{eq:exprobhalf}`): when
$\mathcal{B} \subseteq \mathbb{R}^d$ ($d \ge 1$) is compact, convex, and has nonempty interior,
the supremum of $\mathbb{P}(X \in \mathcal{F})$ over all $\mathcal{F} \in
\mathcal{E}(\mathcal{B})$ equals the supremum over supporting upper half-spaces
$\Pi^+(u, B(\mathcal{B}, u))$ for $u \in S^{d-1}$. -/
theorem exceedenceProb_eq_iSup_sphere [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_int : (interior B).Nonempty) :
    exceedenceProb P X B =
      ⨆ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        P.real {ω | X ω ∈ upperHalfSpace u (dirSupport B u)} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let g : Set (EuclideanSpace ℝ (Fin d)) → ℝ := fun F ↦ P.real {ω | X ω ∈ F}
  have hB_ne : B.Nonempty := hB_int.mono interior_subset
  have hS_ne : S.Nonempty := sphere_nonempty
  have hbdd_F : BddAbove (range fun F ↦ ⨆ (_ : F ∈ failureClass B), g F) :=
    bddAbove_iSup_mem_measureReal (failureClass B) P _
  have hbdd_S : BddAbove (range fun u ↦ ⨆ (_ : u ∈ S), g (upperHalfSpace u (dirSupport B u))) :=
    bddAbove_iSup_mem_measureReal S P _
  apply le_antisymm
  · refine ciSup_le fun F ↦ ?_
    by_cases hF : F ∈ failureClass B
    · simp only [hF, ciSup_pos]
      rcases F.eq_empty_or_nonempty with rfl | hF_ne
      · obtain ⟨u₀, hu₀⟩ := hS_ne
        have hpos₀ : g (upperHalfSpace u₀ (dirSupport B u₀)) =
            ⨆ (_ : u₀ ∈ S), g (upperHalfSpace u₀ (dirSupport B u₀)) :=
          (ciSup_pos (f := fun _ : u₀ ∈ S ↦ g (upperHalfSpace u₀ (dirSupport B u₀))) hu₀).symm
        calc g ∅ = 0 := by simp [g]
          _ ≤ g (upperHalfSpace u₀ (dirSupport B u₀)) := measureReal_nonneg
          _ = ⨆ (_ : u₀ ∈ S), g (upperHalfSpace u₀ (dirSupport B u₀)) := hpos₀
          _ ≤ ⨆ u ∈ S, g (upperHalfSpace u (dirSupport B u)) := le_ciSup hbdd_S u₀
      · obtain ⟨u, hu, hF_sub⟩ :=
          exists_sphere_subset_upperHalfSpace_dirSupport hB_cpt hB_conv hB_int hF hF_ne
        have hg_le : g F ≤ g (upperHalfSpace u (dirSupport B u)) :=
          measureReal_mono (fun ω hω ↦ hF_sub hω) (measure_ne_top P _)
        have hpos_u : g (upperHalfSpace u (dirSupport B u)) =
            ⨆ (_ : u ∈ S), g (upperHalfSpace u (dirSupport B u)) :=
          (ciSup_pos (f := fun _ : u ∈ S ↦ g (upperHalfSpace u (dirSupport B u))) hu).symm
        calc g F ≤ g (upperHalfSpace u (dirSupport B u)) := hg_le
          _ = ⨆ (_ : u ∈ S), g (upperHalfSpace u (dirSupport B u)) := hpos_u
          _ ≤ ⨆ u' ∈ S, g (upperHalfSpace u' (dirSupport B u')) := le_ciSup hbdd_S u
    · simp only [hF, not_false_eq_true, ciSup_neg]
      obtain ⟨u₀, hu₀⟩ := hS_ne
      have hpos₀ : g (upperHalfSpace u₀ (dirSupport B u₀)) =
          ⨆ (_ : u₀ ∈ S), g (upperHalfSpace u₀ (dirSupport B u₀)) :=
        (ciSup_pos (f := fun _ : u₀ ∈ S ↦ g (upperHalfSpace u₀ (dirSupport B u₀))) hu₀).symm
      calc sSup (∅ : Set ℝ) = 0 := Real.sSup_empty
        _ ≤ g (upperHalfSpace u₀ (dirSupport B u₀)) := measureReal_nonneg
        _ = ⨆ (_ : u₀ ∈ S), g (upperHalfSpace u₀ (dirSupport B u₀)) := hpos₀
        _ ≤ ⨆ u ∈ S, g (upperHalfSpace u (dirSupport B u)) := le_ciSup hbdd_S u₀
  · refine ciSup_le fun u ↦ ?_
    by_cases hu : u ∈ S
    · rw [ciSup_pos hu]
      have hmem : upperHalfSpace u (dirSupport B u) ∈ failureClass B :=
        upperHalfSpace_dirSupport_mem_failureClass hB_cpt.isClosed hB_ne hB_cpt.isBounded hu
      have hpos_mem : g (upperHalfSpace u (dirSupport B u)) =
          ⨆ (_ : upperHalfSpace u (dirSupport B u) ∈ failureClass B),
            g (upperHalfSpace u (dirSupport B u)) :=
        (ciSup_pos (f := fun _ : upperHalfSpace u (dirSupport B u) ∈ failureClass B ↦
          g (upperHalfSpace u (dirSupport B u))) hmem).symm
      calc g (upperHalfSpace u (dirSupport B u))
          = ⨆ (_ : upperHalfSpace u (dirSupport B u) ∈ failureClass B),
              g (upperHalfSpace u (dirSupport B u)) := hpos_mem
        _ ≤ exceedenceProb P X B := le_ciSup hbdd_F (upperHalfSpace u (dirSupport B u))
    · rw [ciSup_neg hu]
      have hpos_empty : g ∅ =
          ⨆ (_ : (∅ : Set (EuclideanSpace ℝ (Fin d))) ∈ failureClass B), g ∅ :=
        (ciSup_pos (f := fun _ : (∅ : Set (EuclideanSpace ℝ (Fin d))) ∈ failureClass B ↦ g ∅)
          (empty_mem_failureClass B)).symm
      calc sSup (∅ : Set ℝ) = 0 := Real.sSup_empty
        _ ≤ g ∅ := measureReal_nonneg
        _ = ⨆ (_ : (∅ : Set (EuclideanSpace ℝ (Fin d))) ∈ failureClass B), g ∅ := hpos_empty
        _ ≤ exceedenceProb P X B := le_ciSup hbdd_F ∅

/-- Every proper exceedence contour with nonempty interior is valid in the exceedence sense. -/
theorem IsProperExceedenceContour.isValid [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {p_e : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hprop : IsProperExceedenceContour P X p_e B) (hB_int : (interior B).Nonempty) :
    IsValidExceedenceContour P X p_e B := by
  obtain ⟨hB_cpt, hB_conv, h_eq⟩ := hprop
  refine ⟨hB_cpt, hB_conv, ?_⟩
  rw [exceedenceProb_eq_iSup_sphere P X hB_cpt hB_conv hB_int]
  refine ciSup_le fun u ↦ ?_
  by_cases hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  · rw [ciSup_pos hu, h_eq u hu]
  · rw [ciSup_neg hu]
    obtain ⟨u₀, hu₀⟩ := sphere_nonempty (d := d)
    calc sSup (∅ : Set ℝ) = 0 := Real.sSup_empty
      _ ≤ P.real {ω | X ω ∈ upperHalfSpace u₀ (dirSupport B u₀)} := measureReal_nonneg
      _ = p_e := h_eq u₀ hu₀

/-- Every proper return-period contour with nonempty interior is valid in the return-period
sense. -/
theorem IsProperReturnPeriodContour.isValid {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {t_r : ℝ≥0∞} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hprop : IsProperReturnPeriodContour P V t_r B) (hB_int : (interior B).Nonempty) :
    IsValidReturnPeriodContour P V t_r B := by
  obtain ⟨hB_cpt, hB_conv, h_eq⟩ := hprop
  refine ⟨hB_cpt, hB_conv, ?_⟩
  rw [returnPeriod_eq_iInf_sphere P V hB_cpt hB_conv hB_int]
  exact le_iInf₂ fun u hu ↦ (h_eq u hu).ge

/-- Every proper quantile contour with nonempty interior is valid in the quantile sense. -/
theorem IsProperQuantileContour.isValid [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {t_s : ℝ≥0} {q_s : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))}
    (hprop : IsProperQuantileContour P V t_s q_s B) (hB_int : (interior B).Nonempty) :
    IsValidQuantileContour P V t_s q_s B := by
  obtain ⟨hB_cpt, hB_conv, h_eq⟩ := hprop
  refine ⟨hB_cpt, hB_conv, ?_⟩
  rw [survivalProb_eq_iInf_sphere P V t_s hB_cpt hB_conv hB_int]
  refine le_csInf (sphere_nonempty.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (h_eq u hu).ge

/-- Empty-interior counterexample for return period: because `horizSegment2D` is compact and
convex with empty interior, `Set.univ ∈ failureClass horizSegment2D`, forcing
$T_r(\mathrm{horizSegment2D}) = 0$ for every process $V$. -/
theorem returnPeriod_horizSegment2D_eq_zero (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) :
    returnPeriod P V horizSegment2D = 0 := by
  rw [← nonpos_iff_eq_zero]
  calc returnPeriod P V horizSegment2D
      ≤ ∫⁻ ω, firstHittingTime V Set.univ ω ∂P :=
        iInf₂_le Set.univ univ_mem_failureClass_horizSegment2D
    _ = 0 := by rw [firstHittingTime_univ, lintegral_zero]

/-- Empty-interior counterexample for survival probability: because `Set.univ ∈ failureClass
horizSegment2D`, $Q_s(\mathrm{horizSegment2D}) = 0$ for every process $V$ and horizon $t_s$. -/
theorem survivalProb_horizSegment2D_eq_zero (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t_s : ℝ≥0) :
    survivalProb P V t_s horizSegment2D = 0 := by
  have hbdd : BddBelow ((fun F ↦ P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V F ω}) ''
      failureClass horizSegment2D) :=
    bddBelow_image_measureReal (failureClass horizSegment2D) P _
  apply le_antisymm
  · calc survivalProb P V t_s horizSegment2D
        ≤ P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime V Set.univ ω} :=
          csInf_le hbdd ⟨Set.univ, univ_mem_failureClass_horizSegment2D, rfl⟩
      _ = 0 := by rw [firstHittingTime_univ]; simp
  · refine le_csInf ((nonempty_failureClass horizSegment2D).image _) ?_
    rintro _ ⟨F, _, rfl⟩
    exact measureReal_nonneg

/-- Empty-interior counterexample for exceedence probability: because `Set.univ ∈ failureClass
horizSegment2D`, $P_e(\mathrm{horizSegment2D}, \mathcal{E}) = 1$ for every probability measure
$P$ and random vector $X$. -/
theorem exceedenceProb_horizSegment2D_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin 2)) :
    exceedenceProb P X horizSegment2D = 1 := by
  have hbdd : BddAbove (range fun F ↦ ⨆ (_ : F ∈ failureClass horizSegment2D),
      P.real {ω | X ω ∈ F}) :=
    bddAbove_iSup_mem_measureReal (failureClass horizSegment2D) P _
  apply le_antisymm
  · refine ciSup_le fun F ↦ ?_
    by_cases hF : F ∈ failureClass horizSegment2D
    · simp only [hF, ciSup_pos]
      exact measureReal_le_one P _
    · simp [hF]
  · have hpos : P.real {ω | X ω ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} =
        ⨆ (_ : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∈ failureClass horizSegment2D),
          P.real {ω | X ω ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} :=
      (ciSup_pos (f := fun _ : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∈
        failureClass horizSegment2D ↦
        P.real {ω | X ω ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))})
        univ_mem_failureClass_horizSegment2D).symm
    calc (1 : ℝ) = P.real {ω | X ω ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} := by simp
      _ = ⨆ (_ : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∈ failureClass horizSegment2D),
            P.real {ω | X ω ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} := hpos
      _ ≤ exceedenceProb P X horizSegment2D := le_ciSup hbdd Set.univ

end MaximalHalfSpace

/-! ### 4. I.I.D. piecewise-constant process and geometric return-period bounds -/

section PiecewiseConstProcess

variable {Ω : Type*} {d : ℕ}

/-- The piecewise-constant process $V_t(\omega) = W_{\lfloor t / \Delta t \rfloor}(\omega)$
built from a discrete-time sequence $W : \mathbb{N} \to \Omega \to \mathbb{R}^d$ and period
length $\Delta t \in \mathbb{R}_{\ge 0}$. -/
noncomputable def piecewiseConstProcess (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (dt : ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  W ⌊(t : ℝ) / (dt : ℝ)⌋₊ ω

/-- Definitional unfolding of `piecewiseConstProcess`. -/
theorem piecewiseConstProcess_def (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (dt : ℝ≥0) :
    piecewiseConstProcess W dt = fun (t : ℝ≥0) ω ↦ W ⌊(t : ℝ) / (dt : ℝ)⌋₊ ω := (rfl)

/-- Pointwise evaluation of `piecewiseConstProcess`. -/
@[simp, grind =]
theorem piecewiseConstProcess_apply (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (dt : ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    piecewiseConstProcess W dt t ω = W ⌊(t : ℝ) / (dt : ℝ)⌋₊ ω := (rfl)

/-- For $\Delta t > 0$, sampling `piecewiseConstProcess W dt` at time $k \Delta t$ recovers
$W_k(\omega)$. -/
@[grind =]
theorem piecewiseConstProcess_nat_mul {dt : ℝ≥0} (hdt : 0 < dt)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    piecewiseConstProcess W dt ((k : ℝ≥0) * dt) ω = W k ω := by
  have hdt_ne : (dt : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hdt.ne'
  simp [piecewiseConstProcess_apply, mul_div_cancel_right₀ _ hdt_ne]

private lemma floor_div_lt_of_lt_nat_mul {dt t : ℝ≥0} (hdt : 0 < dt) {k : ℕ}
    (ht : t < (k : ℝ≥0) * dt) :
    ⌊(t : ℝ) / (dt : ℝ)⌋₊ < k := by
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have hdiv_lt : (t : ℝ) / (dt : ℝ) < (k : ℝ) := by
    rw [div_lt_iff₀ hdt_pos]
    exact_mod_cast ht
  exact (Nat.floor_lt (div_nonneg t.2 hdt_pos.le)).mpr hdiv_lt

/-- For $\Delta t > 0$ and any $n \in \mathbb{N}$, the first hitting time of $\mathcal{F}$ by
`piecewiseConstProcess W dt` strictly exceeds $n \Delta t$ if and only if $W_k(\omega) \notin
\mathcal{F}$ for all $k \le n$. -/
theorem nat_mul_lt_firstHittingTime_piecewiseConstProcess_iff {dt : ℝ≥0} (hdt : 0 < dt)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (F : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (ω : Ω) :
    ((n : ℝ≥0) * dt : ℝ≥0∞) < firstHittingTime (piecewiseConstProcess W dt) F ω ↔
      ∀ k ≤ n, W k ω ∉ F := by
  constructor
  · intro hlt k hkn
    have hle : ((k : ℝ≥0) * dt : ℝ≥0∞) ≤ ((n : ℝ≥0) * dt : ℝ≥0∞) := by
      exact_mod_cast mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) dt.2
    have hmem := notMem_of_lt_firstHittingTime (hle.trans_lt hlt)
    rwa [piecewiseConstProcess_nat_mul hdt] at hmem
  · intro hnot
    let T : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) * dt
    have hge_succ : (T : ℝ≥0∞) ≤ firstHittingTime (piecewiseConstProcess W dt) F ω := by
      rw [← not_lt, firstHittingTime_lt_iff]
      rintro ⟨t, ⟨_, hlt⟩, htF⟩
      have hfloor : ⌊(t : ℝ) / (dt : ℝ)⌋₊ ≤ n :=
        Nat.lt_succ_iff.mp (floor_div_lt_of_lt_nat_mul hdt hlt)
      exact hnot _ hfloor htF
    have hlt_succ : ((n : ℝ≥0) * dt : ℝ≥0∞) < (T : ℝ≥0∞) := by
      exact_mod_cast mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hdt
    exact hlt_succ.trans_le hge_succ

private lemma firstHittingTime_piecewiseConstProcess_eq_tsum {dt : ℝ≥0} (hdt : 0 < dt)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (F : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) :
    firstHittingTime (piecewiseConstProcess W dt) F ω =
      ∑' n : ℕ, ({ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
        firstHittingTime (piecewiseConstProcess W dt) F ω'}.indicator
          (fun _ ↦ (dt : ℝ≥0∞))) ω := by
  classical
  by_cases hex : ∃ k : ℕ, W k ω ∈ F
  · obtain ⟨k, hk_def⟩ : ∃ k, k = Nat.find hex := ⟨Nat.find hex, rfl⟩
    have hk_mem : W k ω ∈ F := hk_def ▸ Nat.find_spec hex
    have hk_min : ∀ j < k, W j ω ∉ F := fun j hj ↦ Nat.find_min hex (hk_def ▸ hj)
    let T : ℝ≥0 := (k : ℝ≥0) * dt
    have hT_coe : (T : ℝ≥0∞) = ((k : ℝ≥0) * dt : ℝ≥0∞) := ENNReal.coe_mul _ _
    have htau_eq : firstHittingTime (piecewiseConstProcess W dt) F ω = (T : ℝ≥0∞) := by
      apply le_antisymm
      · have hmem : piecewiseConstProcess W dt T ω ∈ F := by
          dsimp only [T]
          rwa [piecewiseConstProcess_nat_mul hdt]
        exact firstHittingTime_le_of_mem hmem
      · rw [← not_lt, firstHittingTime_lt_iff]
        rintro ⟨t, ⟨_, hlt_t⟩, htF⟩
        exact hk_min _ (floor_div_lt_of_lt_nat_mul hdt hlt_t) htF
    rw [htau_eq]
    have hsum : (∑' n : ℕ, ({ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
        firstHittingTime (piecewiseConstProcess W dt) F ω'}.indicator
          (fun _ ↦ (dt : ℝ≥0∞))) ω) =
        ∑ n ∈ Finset.range k, ({ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W dt) F ω'}.indicator
            (fun _ ↦ (dt : ℝ≥0∞))) ω := by
      refine tsum_eq_sum
        (f := fun n : ℕ ↦ ({ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W dt) F ω'}.indicator
            (fun _ ↦ (dt : ℝ≥0∞))) ω)
        fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      have hnot_lt : ω ∉ {ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W dt) F ω'} := by
        rw [mem_ofPred_eq, htau_eq, hT_coe, not_lt]
        exact_mod_cast mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) dt.2
      exact Set.indicator_of_notMem hnot_lt _
    rw [hsum]
    have hrange : ∀ n ∈ Finset.range k,
        ({ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W dt) F ω'}.indicator
            (fun _ ↦ (dt : ℝ≥0∞))) ω = (dt : ℝ≥0∞) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hlt_n : ω ∈ {ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W dt) F ω'} := by
        rw [mem_ofPred_eq, htau_eq, hT_coe]
        exact_mod_cast mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hn) hdt
      exact Set.indicator_of_mem hlt_n _
    rw [Finset.sum_congr rfl hrange, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hT_coe]
    push_cast
    rfl
  · push Not at hex
    have htau_top : firstHittingTime (piecewiseConstProcess W dt) F ω = ⊤ :=
      firstHittingTime_eq_top_iff.mpr fun t ↦ hex _
    rw [htau_top]
    have hterm : ∀ n : ℕ, ({ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
        firstHittingTime (piecewiseConstProcess W dt) F ω'}.indicator
          (fun _ ↦ (dt : ℝ≥0∞))) ω = (dt : ℝ≥0∞) := by
      intro n
      have hlt_n : ω ∈ {ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W dt) F ω'} := by
        rw [mem_ofPred_eq, htau_top]
        exact ENNReal.coe_lt_top
      exact Set.indicator_of_mem hlt_n _
    simp_rw [hterm]
    symm
    by_contra hne_top
    let C : ℝ≥0 := (∑' _n : ℕ, (dt : ℝ≥0∞)).toNNReal + 1
    have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
    obtain ⟨M, hM⟩ := exists_nat_gt ((C : ℝ) / (dt : ℝ))
    have hle : (C : ℝ) ≤ (M : ℝ) * (dt : ℝ) := ((div_lt_iff₀ hdt_pos).mp hM).le
    have hle' : C ≤ (M : ℝ≥0) * dt := by exact_mod_cast hle
    have hC_le : (C : ℝ≥0∞) ≤ ∑' _n : ℕ, (dt : ℝ≥0∞) := by
      calc (C : ℝ≥0∞) ≤ ((M : ℝ≥0) * dt : ℝ≥0) := ENNReal.coe_le_coe.mpr hle'
        _ = ∑ _n ∈ Finset.range M, (dt : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.coe_mul,
            ENNReal.coe_natCast]
        _ ≤ ∑' _n : ℕ, (dt : ℝ≥0∞) := sum_le_tsum (Finset.range M)
    have hlt_C : (∑' _n : ℕ, (dt : ℝ≥0∞)) < (C : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hne_top]
      exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
    exact not_le.mpr hlt_C hC_le

private lemma nat_mul_lt_firstHittingTime_piecewiseConstProcess_eq_iInter
    {dt : ℝ≥0} (hdt : 0 < dt)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (F : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) :
    {ω | ((n : ℝ≥0) * dt : ℝ≥0∞) < firstHittingTime (piecewiseConstProcess W dt) F ω} =
      ⋂ i ∈ Finset.range (n + 1), W i ⁻¹' Fᶜ := by
  ext ω
  simp only [mem_ofPred_eq, nat_mul_lt_firstHittingTime_piecewiseConstProcess_iff hdt,
    mem_iInter, Finset.mem_range, Nat.lt_succ_iff, mem_preimage, mem_compl_iff]

private lemma measure_nat_mul_lt_firstHittingTime_piecewiseConstProcess
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    (n : ℕ) :
    P {ω | ((n : ℝ≥0) * dt : ℝ≥0∞) < firstHittingTime (piecewiseConstProcess W dt) F ω} =
      (ENNReal.ofReal (1 - P.real {ω | W 0 ω ∈ F})) ^ (n + 1) := by
  rw [nat_mul_lt_firstHittingTime_piecewiseConstProcess_eq_iInter hdt]
  have hindep := hW_indep.meas_biInter (S := Finset.range (n + 1)) (s := fun i ↦ W i ⁻¹' Fᶜ)
    (fun i _ ↦ ⟨Fᶜ, hF.compl, rfl⟩)
  rw [hindep]
  have hcompl : ∀ i : ℕ, P (W i ⁻¹' Fᶜ) = ENNReal.ofReal (1 - P.real {ω | W 0 ω ∈ F}) := by
    intro i
    rw [(hW_ident i).measure_mem_eq hF.compl, Set.preimage_compl,
      prob_compl_eq_one_sub ((hW_meas 0) hF)]
    have hle1 : P.real {ω | W 0 ω ∈ F} ≤ 1 := measureReal_le_one P _
    rw [ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rfl
  rw [Finset.prod_congr rfl fun i _ ↦ hcompl i, Finset.prod_const, Finset.card_range]

/-- Geometric survival probability for an i.i.d. piecewise-constant process
(`\label{sec:classiccontour}`): if $\Delta t > 0$ and $\{W_k\}_{k \ge 0}$ is i.i.d. with
single-period exceedence probability $p = \mathbb{P}(W_0 \in \mathcal{F})$, then for every
$n \in \mathbb{N}$, $\mathbb{P}(\tau_{\mathcal{F}} > n \Delta t) = (1 - p)^{n + 1}$. -/
theorem measureReal_nat_mul_lt_firstHittingTime_piecewiseConstProcess
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    (n : ℕ) :
    P.real {ω | ((n : ℝ≥0) * dt : ℝ≥0∞) < firstHittingTime (piecewiseConstProcess W dt) F ω} =
      (1 - P.real {ω | W 0 ω ∈ F}) ^ (n + 1) := by
  rw [measureReal_def,
    measure_nat_mul_lt_firstHittingTime_piecewiseConstProcess P hdt hF hW_meas hW_indep hW_ident n,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr (measureReal_le_one P _))]

/-- Expected hitting time of an i.i.d. piecewise-constant process starting at $t = 0$: when
$\Delta t > 0$ and $p = \mathbb{P}(W_0 \in \mathcal{F}) > 0$,
$\mathbb{E}[\tau_{\mathcal{F}}] = \Delta t (1 - p) / p$. -/
theorem lintegral_firstHittingTime_piecewiseConstProcess
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    (hp : 0 < P.real {ω | W 0 ω ∈ F}) :
    (∫⁻ ω, firstHittingTime (piecewiseConstProcess W dt) F ω ∂P) =
      ENNReal.ofReal ((dt : ℝ) * (1 - P.real {ω | W 0 ω ∈ F}) / P.real {ω | W 0 ω ∈ F}) := by
  let p : ℝ := P.real {ω | W 0 ω ∈ F}
  have hp_pos : 0 < p := hp
  have hp_le : p ≤ 1 := measureReal_le_one P _
  have hmeas_evt : ∀ n : ℕ, MeasurableSet
      {ω | ((n : ℝ≥0) * dt : ℝ≥0∞) < firstHittingTime (piecewiseConstProcess W dt) F ω} := by
    intro n
    rw [nat_mul_lt_firstHittingTime_piecewiseConstProcess_eq_iInter hdt]
    exact MeasurableSet.biInter (Finset.range (n + 1)).countable_toSet
      fun i _ ↦ (hW_meas i) hF.compl
  have h_eq : (fun ω ↦ firstHittingTime (piecewiseConstProcess W dt) F ω) = fun ω ↦
      ∑' n : ℕ, ({ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
        firstHittingTime (piecewiseConstProcess W dt) F ω'}.indicator
          (fun _ ↦ (dt : ℝ≥0∞))) ω :=
    funext (firstHittingTime_piecewiseConstProcess_eq_tsum hdt W F)
  rw [h_eq, lintegral_tsum fun n ↦ (measurable_const.indicator (hmeas_evt n)).aemeasurable]
  simp_rw [lintegral_indicator_const (hmeas_evt _) (dt : ℝ≥0∞),
    measure_nat_mul_lt_firstHittingTime_piecewiseConstProcess P hdt hF hW_meas hW_indep hW_ident]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
  change (dt : ℝ≥0∞) * (ENNReal.ofReal (1 - p) * (1 - ENNReal.ofReal (1 - p))⁻¹) =
    ENNReal.ofReal ((dt : ℝ) * (1 - p) / p)
  have hsub : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hp_le), sub_sub_cancel]
  rw [hsub, ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp_le),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg dt), div_eq_mul_inv, mul_assoc]

/-- When $p = \mathbb{P}(W_0 \in \mathcal{F}) = 0$ and $\Delta t > 0$, the expected hitting time
of the i.i.d. piecewise-constant process is $\top$. -/
theorem lintegral_firstHittingTime_piecewiseConstProcess_of_prob_zero
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    (hp : P.real {ω | W 0 ω ∈ F} = 0) :
    (∫⁻ ω, firstHittingTime (piecewiseConstProcess W dt) F ω ∂P) = ⊤ := by
  have hmeas_evt : ∀ n : ℕ, MeasurableSet
      {ω | ((n : ℝ≥0) * dt : ℝ≥0∞) < firstHittingTime (piecewiseConstProcess W dt) F ω} := by
    intro n
    rw [nat_mul_lt_firstHittingTime_piecewiseConstProcess_eq_iInter hdt]
    exact MeasurableSet.biInter (Finset.range (n + 1)).countable_toSet
      fun i _ ↦ (hW_meas i) hF.compl
  have h_eq : (fun ω ↦ firstHittingTime (piecewiseConstProcess W dt) F ω) = fun ω ↦
      ∑' n : ℕ, ({ω' | ((n : ℝ≥0) * dt : ℝ≥0∞) <
        firstHittingTime (piecewiseConstProcess W dt) F ω'}.indicator
          (fun _ ↦ (dt : ℝ≥0∞))) ω :=
    funext (firstHittingTime_piecewiseConstProcess_eq_tsum hdt W F)
  rw [h_eq, lintegral_tsum fun n ↦ (measurable_const.indicator (hmeas_evt n)).aemeasurable]
  simp_rw [lintegral_indicator_const (hmeas_evt _) (dt : ℝ≥0∞),
    measure_nat_mul_lt_firstHittingTime_piecewiseConstProcess P hdt hF hW_meas hW_indep hW_ident,
    hp, sub_zero, ENNReal.ofReal_one]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, tsub_self, ENNReal.inv_zero,
    one_mul, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hdt.ne')]

private lemma hittingAfter_piecewiseConstProcess_dt_eq {dt : ℝ≥0} (hdt : 0 < dt)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (F : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) :
    MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω =
      (dt : ℝ≥0∞) + firstHittingTime (piecewiseConstProcess (fun k ↦ W (k + 1)) dt) F ω := by
  let V' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := piecewiseConstProcess (fun k ↦ W (k + 1)) dt
  have hshift : ∀ s : ℝ≥0, piecewiseConstProcess W dt (dt + s) ω = V' s ω := by
    intro s
    have hdt_ne : (dt : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hdt.ne'
    have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
    have hdiv : ((dt + s : ℝ≥0) : ℝ) / (dt : ℝ) = (s : ℝ) / (dt : ℝ) + 1 := by
      rw [NNReal.coe_add, add_div, div_self hdt_ne, add_comm]
    have hfl : ⌊(s : ℝ) / (dt : ℝ) + 1⌋₊ = ⌊(s : ℝ) / (dt : ℝ)⌋₊ + 1 :=
      Nat.floor_add_one (div_nonneg s.2 hdt_pos.le)
    change piecewiseConstProcess W dt (dt + s) ω = V' s ω
    dsimp only [V']
    rw [piecewiseConstProcess_apply, piecewiseConstProcess_apply, hdiv, hfl]
  have hlt_iff : ∀ t : ℝ≥0,
      MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω < (t : WithTop ℝ≥0) ↔
        ((dt : ℝ≥0) : WithTop ℝ≥0) + MeasureTheory.hittingAfter V' F 0 ω <
          (t : WithTop ℝ≥0) := by
    intro t
    by_cases htdt : dt < t
    · obtain ⟨s, _, rfl⟩ : ∃ s : ℝ≥0, 0 < s ∧ t = dt + s :=
        ⟨t - dt, tsub_pos_of_lt htdt, (add_tsub_cancel_of_le htdt.le).symm⟩
      nth_rw 2 [WithTop.coe_add]
      rw [WithTop.add_lt_add_iff_left WithTop.coe_ne_top,
        MeasureTheory.hittingAfter_lt_iff, MeasureTheory.hittingAfter_lt_iff]
      refine ⟨fun ⟨j, ⟨hdj, hj_lt⟩, hjF⟩ ↦ ⟨j - dt, ⟨bot_le, ?_⟩, ?_⟩,
        fun ⟨r, ⟨_, hr_lt⟩, hrF⟩ ↦ ⟨dt + r, ⟨le_self_add, by gcongr⟩, ?_⟩⟩
      · exact (tsub_lt_iff_left hdj).mpr hj_lt
      · rwa [← hshift (j - dt), add_tsub_cancel_of_le hdj]
      · rwa [hshift r]
    · push Not at htdt
      have h1 : ¬ MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω <
          (t : WithTop ℝ≥0) :=
        not_lt.mpr ((WithTop.coe_le_coe.mpr htdt).trans (MeasureTheory.le_hittingAfter ω))
      have h2 : ¬ ((dt : ℝ≥0) : WithTop ℝ≥0) + MeasureTheory.hittingAfter V' F 0 ω <
          (t : WithTop ℝ≥0) := by
        refine not_lt.mpr ?_
        calc (t : WithTop ℝ≥0) ≤ (dt : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr htdt
          _ ≤ (dt : WithTop ℝ≥0) + MeasureTheory.hittingAfter V' F 0 ω := le_self_add
      exact iff_of_false h1 h2
  have hle_of_gt : ∀ a b : WithTop ℝ≥0,
      (∀ t : ℝ≥0, a < (t : WithTop ℝ≥0) → b < (t : WithTop ℝ≥0)) → b ≤ a := by
    intro a b hab
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm1, hm2⟩ := exists_between hlt
    lift m to ℝ≥0 using (hm2.trans_le le_top).ne with t
    exact not_lt.mpr hm2.le (hab t hm1)
  change MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω =
    ((dt : ℝ≥0) : WithTop ℝ≥0) + MeasureTheory.hittingAfter V' F 0 ω
  refine le_antisymm ?_ ?_
  · exact hle_of_gt _ _ fun t ht ↦ (hlt_iff t).mpr ht
  · exact hle_of_gt _ _ fun t ht ↦ (hlt_iff t).mp ht

/-- Expected period-endpoint hitting time of an i.i.d. piecewise-constant process
(`\label{sec:classiccontour}`): when failure is evaluated from the end of the first interval
$t = \Delta t$ onward (`MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt`),
$\mathbb{E}[\tau_{\mathcal{F}}] = \Delta t / p$ for $p = \mathbb{P}(W_0 \in \mathcal{F}) > 0$. -/
theorem lintegral_hittingAfter_piecewiseConstProcess_dt
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    (hp : 0 < P.real {ω | W 0 ω ∈ F}) :
    (∫⁻ ω, MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω ∂P) =
      ENNReal.ofReal ((dt : ℝ) / P.real {ω | W 0 ω ∈ F}) := by
  let p : ℝ := P.real {ω | W 0 ω ∈ F}
  have hp_pos : 0 < p := hp
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp_le : p ≤ 1 := measureReal_le_one P _
  have hW_shift_indep : ProbabilityTheory.iIndepFun (fun k ↦ W (k + 1)) P :=
    hW_indep.precomp (add_left_injective 1)
  have hW_shift_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W (k + 1)) (W 1) P P :=
    fun k ↦ (hW_ident (k + 1)).trans (hW_ident 1).symm
  have hp1 : P.real {ω | W 1 ω ∈ F} = p := by
    simp only [p, measureReal_def]
    congr 1
    exact (hW_ident 1).measure_mem_eq hF
  have h_eq : (fun ω ↦ (MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω : ℝ≥0∞)) =
      fun ω ↦ (dt : ℝ≥0∞) +
        firstHittingTime (piecewiseConstProcess (fun k ↦ W (k + 1)) dt) F ω :=
    funext (hittingAfter_piecewiseConstProcess_dt_eq hdt W F)
  rw [h_eq, lintegral_add_left measurable_const,
    lintegral_firstHittingTime_piecewiseConstProcess P hdt hF
      (fun k ↦ hW_meas (k + 1)) hW_shift_indep hW_shift_ident (by rwa [hp1]),
    hp1, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal ↑dt + ENNReal.ofReal (↑dt * (1 - p) / p) = ENNReal.ofReal (↑dt / p)
  rw [← ENNReal.ofReal_add (NNReal.coe_nonneg dt)
    (div_nonneg (mul_nonneg (NNReal.coe_nonneg dt) (sub_nonneg.mpr hp_le)) hp_pos.le)]
  congr 1
  field_simp [hp_ne]
  ring

/-- When $p = \mathbb{P}(W_0 \in \mathcal{F}) = 0$ and $\Delta t > 0$, the expected period-endpoint
hitting time of the i.i.d. piecewise-constant process is $\top$. -/
theorem lintegral_hittingAfter_piecewiseConstProcess_dt_of_prob_zero
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    (hp : P.real {ω | W 0 ω ∈ F} = 0) :
    (∫⁻ ω, MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω ∂P) = ⊤ := by
  have hW_shift_indep : ProbabilityTheory.iIndepFun (fun k ↦ W (k + 1)) P :=
    hW_indep.precomp (add_left_injective 1)
  have hW_shift_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W (k + 1)) (W 1) P P :=
    fun k ↦ (hW_ident (k + 1)).trans (hW_ident 1).symm
  have hp1 : P.real {ω | W 1 ω ∈ F} = 0 := by
    rw [measureReal_def, show {ω | W 1 ω ∈ F} = W 1 ⁻¹' F from rfl,
      (hW_ident 1).measure_mem_eq hF, show W 0 ⁻¹' F = {ω | W 0 ω ∈ F} from rfl,
      ← measureReal_def]
    exact hp
  have h_eq : (fun ω ↦ (MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω : ℝ≥0∞)) =
      fun ω ↦ (dt : ℝ≥0∞) +
        firstHittingTime (piecewiseConstProcess (fun k ↦ W (k + 1)) dt) F ω :=
    funext (hittingAfter_piecewiseConstProcess_dt_eq hdt W F)
  rw [h_eq, lintegral_add_left measurable_const,
    lintegral_firstHittingTime_piecewiseConstProcess_of_prob_zero P hdt hF
      (fun k ↦ hW_meas (k + 1)) hW_shift_indep hW_shift_ident hp1,
    add_top]

/-- Return-period lower bound $\mathbb{E}[\tau_{\mathcal{F}}] \ge \Delta t / p_e$ for an i.i.d.
piecewise-constant process whenever $p_e > 0$ and $\mathbb{P}(W_0 \in \mathcal{F}) \le p_e$. -/
theorem returnPeriod_piecewiseConstProcess_ge_of_exceedenceProb_le
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    {p_e : ℝ} (hp_pos : 0 < p_e) (hp_le : P.real {ω | W 0 ω ∈ F} ≤ p_e) :
    ENNReal.ofReal ((dt : ℝ) / p_e) ≤
      ∫⁻ ω, MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω ∂P := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := {ω | W 0 ω ∈ F})) with hp0 | hp_l
  · rw [lintegral_hittingAfter_piecewiseConstProcess_dt_of_prob_zero
      P hdt hF hW_meas hW_indep hW_ident hp0.symm]
    exact le_top
  · rw [lintegral_hittingAfter_piecewiseConstProcess_dt P hdt hF hW_meas hW_indep hW_ident hp_l]
    exact ENNReal.ofReal_le_ofReal
      ((div_le_div_iff₀ hp_pos hp_l).mpr (mul_le_mul_of_nonneg_left hp_le dt.2))

/-- Period-endpoint failure-class infimum reduction (`\label{prop:maxhalfspace}`): when
$\mathcal{B} \subseteq \mathbb{R}^d$ is compact, convex, and has nonempty interior,
the infimum of $\mathbb{E}[\tau_{\mathcal{F}}^{(\Delta t)}]$ over $\mathcal{E}(\mathcal{B})$
reduces to supporting upper half-spaces $\Pi^+(u, B(\mathcal{B}, u))$ over $u \in S^{d-1}$. -/
theorem hittingAfter_dt_iInf_eq_iInf_sphere [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (dt : ℝ≥0)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_int : (interior B).Nonempty) :
    (⨅ F ∈ failureClass B, ∫⁻ ω, MeasureTheory.hittingAfter V F dt ω ∂P) =
      ⨅ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ ω, MeasureTheory.hittingAfter V (upperHalfSpace u (dirSupport B u)) dt ω ∂P := by
  have hB_ne : B.Nonempty := hB_int.mono interior_subset
  apply le_antisymm
  · refine le_iInf₂ fun u hu ↦ ?_
    have hmem : upperHalfSpace u (dirSupport B u) ∈ failureClass B :=
      upperHalfSpace_dirSupport_mem_failureClass hB_cpt.isClosed hB_ne hB_cpt.isBounded hu
    exact iInf₂_le (upperHalfSpace u (dirSupport B u)) hmem
  · refine le_iInf₂ fun F hF ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · rw [MeasureTheory.hittingAfter_empty]
      change _ ≤ ∫⁻ _ : Ω, (⊤ : ℝ≥0∞) ∂P
      rw [lintegral_const, measure_univ, mul_one]
      exact le_top
    · obtain ⟨u, hu, hF_sub⟩ :=
        exists_sphere_subset_upperHalfSpace_dirSupport hB_cpt hB_conv hB_int hF hF_ne
      refine (iInf₂_le u hu).trans (lintegral_mono fun ω ↦ ?_)
      exact MeasureTheory.hittingAfter_anti V dt hF_sub ω

private lemma probReal_upperHalfSpace_le_exceedenceProb [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_cpt : IsCompact B) (hB_int : (interior B).Nonempty)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    P.real {ω | X ω ∈ upperHalfSpace u (dirSupport B u)} ≤ exceedenceProb P X B := by
  have hmem : upperHalfSpace u (dirSupport B u) ∈ failureClass B :=
    upperHalfSpace_dirSupport_mem_failureClass hB_cpt.isClosed
      (hB_int.mono interior_subset) hB_cpt.isBounded hu
  have hbdd : BddAbove (range fun F ↦ ⨆ (_ : F ∈ failureClass B), P.real {ω | X ω ∈ F}) :=
    bddAbove_iSup_mem_measureReal (failureClass B) P _
  have hpos : P.real {ω | X ω ∈ upperHalfSpace u (dirSupport B u)} =
      ⨆ (_ : upperHalfSpace u (dirSupport B u) ∈ failureClass B),
        P.real {ω | X ω ∈ upperHalfSpace u (dirSupport B u)} :=
    (ciSup_pos (f := fun _ : upperHalfSpace u (dirSupport B u) ∈ failureClass B ↦
      P.real {ω | X ω ∈ upperHalfSpace u (dirSupport B u)}) hmem).symm
  exact hpos ▸ le_ciSup hbdd _

/-- Equivalence between classical exceedence-contour validity at level $p_e \le 1$ and
quantile-contour validity at horizon $n \Delta t$ with survival probability $(1 - p_e)^{n + 1}$ for
an i.i.d. piecewise-constant process (`\label{sec:dyncontour}`). -/
theorem isValidExceedenceContour_iff_isValidQuantileContour_piecewiseConstProcess
    [NeZero d] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_int : (interior B).Nonempty)
    {p_e : ℝ} (hp_le : p_e ≤ 1) (n : ℕ) :
    IsValidExceedenceContour P (W 0) p_e B ↔
      IsValidQuantileContour P (piecewiseConstProcess W dt)
        ((n : ℝ≥0) * dt) ((1 - p_e) ^ (n + 1)) B := by
  have hp_nonneg : 0 ≤ 1 - p_e := sub_nonneg.mpr hp_le
  constructor
  · rintro ⟨hB_cpt, hB_conv, hPe⟩
    refine ⟨hB_cpt, hB_conv, ?_⟩
    rw [survivalProb_eq_iInf_sphere P (piecewiseConstProcess W dt) _ hB_cpt hB_conv hB_int]
    refine le_csInf (sphere_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hFu : MeasurableSet (upperHalfSpace u (dirSupport B u)) :=
      (isClosed_upperHalfSpace u (dirSupport B u)).measurableSet
    dsimp only
    rw [ENNReal.coe_mul, measureReal_nat_mul_lt_firstHittingTime_piecewiseConstProcess
      P hdt hFu hW_meas hW_indep hW_ident n]
    have hPu := (probReal_upperHalfSpace_le_exceedenceProb hB_cpt hB_int hu).trans hPe
    exact pow_le_pow_left₀ hp_nonneg (sub_le_sub_left hPu 1) (n + 1)
  · rintro ⟨hB_cpt, hB_conv, hQs⟩
    refine ⟨hB_cpt, hB_conv, ?_⟩
    rw [exceedenceProb_eq_iSup_sphere P (W 0) hB_cpt hB_conv hB_int]
    refine ciSup_le fun u ↦ ?_
    by_cases hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    · rw [ciSup_pos hu]
      have hFu : MeasurableSet (upperHalfSpace u (dirSupport B u)) :=
        (isClosed_upperHalfSpace u (dirSupport B u)).measurableSet
      have hbdd : BddBelow ((fun u' ↦
          P.real {ω | ((n : ℝ≥0) * dt : ℝ≥0∞) <
            firstHittingTime (piecewiseConstProcess W dt)
              (upperHalfSpace u' (dirSupport B u')) ω}) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        bddBelow_image_measureReal (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) P _
      rw [survivalProb_eq_iInf_sphere P (piecewiseConstProcess W dt) _ hB_cpt hB_conv hB_int,
        ENNReal.coe_mul] at hQs
      have hle_u : (1 - p_e) ^ (n + 1) ≤
          (1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) ^ (n + 1) := by
        rw [← measureReal_nat_mul_lt_firstHittingTime_piecewiseConstProcess
          P hdt hFu hW_meas hW_indep hW_ident n]
        exact hQs.trans (csInf_le hbdd ⟨u, hu, rfl⟩)
      have h1 : 1 - p_e ≤ 1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} := by
        by_contra hnot
        push Not at hnot
        have hnn : 0 ≤ 1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} :=
          sub_nonneg.mpr (measureReal_le_one P _)
        have hlt_pow :
            (1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) ^ (n + 1) <
              (1 - p_e) ^ (n + 1) :=
          pow_lt_pow_left₀ hnot hnn (Nat.succ_ne_zero n)
        exact not_le.mpr hlt_pow hle_u
      linarith
    · rw [ciSup_neg hu, Real.sSup_empty]
      obtain ⟨u₀, hu₀⟩ := sphere_nonempty (d := d)
      have hpow_le : (1 - p_e) ^ (n + 1) ≤ 1 := by
        rw [survivalProb_eq_iInf_sphere P (piecewiseConstProcess W dt) _ hB_cpt hB_conv hB_int,
          ENNReal.coe_mul] at hQs
        have hbdd : BddBelow ((fun u' ↦
            P.real {ω | ((n : ℝ≥0) * dt : ℝ≥0∞) <
              firstHittingTime (piecewiseConstProcess W dt)
                (upperHalfSpace u' (dirSupport B u')) ω}) ''
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          bddBelow_image_measureReal (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) P _
        exact (hQs.trans (csInf_le hbdd ⟨u₀, hu₀, rfl⟩)).trans (measureReal_le_one P _)
      by_contra hneg
      push Not at hneg
      have hgt1 : 1 < 1 - p_e := by linarith
      have hpow_gt : (1 : ℝ) ^ (n + 1) < (1 - p_e) ^ (n + 1) :=
        pow_lt_pow_left₀ hgt1 zero_le_one (Nat.succ_ne_zero n)
      rw [one_pow] at hpow_gt
      linarith

/-- Equivalence between classical exceedence-contour validity at level $p_e > 0$ and
0-indexed return-period contour validity at target $\Delta t (1 - p_e) / p_e$ for an i.i.d.
piecewise-constant process (`\label{sec:classiccontour}`, `\label{sec:dyncontour}`, repairing
$t_r = \Delta t / p_e$ under 0-indexed `firstHittingTime`). -/
theorem isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess
    [NeZero d] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_int : (interior B).Nonempty)
    {p_e : ℝ} (hp_pos : 0 < p_e) :
    IsValidExceedenceContour P (W 0) p_e B ↔
      IsValidReturnPeriodContour P (piecewiseConstProcess W dt)
        (ENNReal.ofReal ((dt : ℝ) * (1 - p_e) / p_e)) B := by
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  constructor
  · rintro ⟨hB_cpt, hB_conv, hPe⟩
    refine ⟨hB_cpt, hB_conv, ?_⟩
    rw [returnPeriod_eq_iInf_sphere P (piecewiseConstProcess W dt) hB_cpt hB_conv hB_int]
    refine le_iInf₂ fun u hu ↦ ?_
    have hFu : MeasurableSet (upperHalfSpace u (dirSupport B u)) :=
      (isClosed_upperHalfSpace u (dirSupport B u)).measurableSet
    have hPu := (probReal_upperHalfSpace_le_exceedenceProb hB_cpt hB_int hu).trans hPe
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := P)
        (s := {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)})) with hp0 | hp_l
    · rw [lintegral_firstHittingTime_piecewiseConstProcess_of_prob_zero
        P hdt hFu hW_meas hW_indep hW_ident hp0.symm]
      exact le_top
    · rw [lintegral_firstHittingTime_piecewiseConstProcess
        P hdt hFu hW_meas hW_indep hW_ident hp_l]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv : p_e⁻¹ ≤ (P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)})⁻¹ :=
        inv_anti₀ hp_l hPu
      have h1 : (1 - p_e) / p_e ≤
          (1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) /
            P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} := by
        rw [sub_div, div_self hp_pos.ne', sub_div,
          div_self hp_l.ne', one_div, one_div]
        exact sub_le_sub_right hinv 1
      calc (dt : ℝ) * (1 - p_e) / p_e
          = (dt : ℝ) * ((1 - p_e) / p_e) := by ring
        _ ≤ (dt : ℝ) * ((1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) /
            P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) :=
          mul_le_mul_of_nonneg_left h1 hdt_pos.le
        _ = (dt : ℝ) * (1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) /
            P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} := by ring
  · rintro ⟨hB_cpt, hB_conv, hTr⟩
    refine ⟨hB_cpt, hB_conv, ?_⟩
    rw [exceedenceProb_eq_iSup_sphere P (W 0) hB_cpt hB_conv hB_int]
    refine ciSup_le fun u ↦ ?_
    by_cases hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    · rw [ciSup_pos hu]
      by_contra hlt
      push Not at hlt
      have hp_l : 0 < P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} := hp_pos.trans hlt
      have hFu : MeasurableSet (upperHalfSpace u (dirSupport B u)) :=
        (isClosed_upperHalfSpace u (dirSupport B u)).measurableSet
      rw [returnPeriod_eq_iInf_sphere P (piecewiseConstProcess W dt) hB_cpt hB_conv hB_int] at hTr
      have hle := (hTr.trans (iInf₂_le u hu)).trans_eq
        (lintegral_firstHittingTime_piecewiseConstProcess
          P hdt hFu hW_meas hW_indep hW_ident hp_l)
      have hr : 0 ≤ (dt : ℝ) * (1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) /
          P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} :=
        div_nonneg (mul_nonneg hdt_pos.le (sub_nonneg.mpr (measureReal_le_one P _))) hp_l.le
      have hreal : (dt : ℝ) * (1 - p_e) / p_e ≤
          (dt : ℝ) * (1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) /
            P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} :=
        (ENNReal.ofReal_le_ofReal_iff hr).mp hle
      have hdiv : (1 - p_e) / p_e ≤
          (1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) /
            P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} := by
        nlinarith [show (dt : ℝ) * (1 - p_e) / p_e = (dt : ℝ) * ((1 - p_e) / p_e) by ring,
          show (dt : ℝ) * (1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) /
            P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} =
            (dt : ℝ) * ((1 - P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) /
              P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)}) by ring]
      rw [sub_div, div_self hp_pos.ne', sub_div, div_self hp_l.ne', one_div, one_div] at hdiv
      have hinv : p_e⁻¹ ≤ (P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)})⁻¹ := by
        linarith
      exact not_lt.mpr ((inv_le_inv₀ hp_pos hp_l).mp hinv) hlt
    · rw [ciSup_neg hu, Real.sSup_empty]; exact hp_pos.le

/-- Equivalence between classical exceedence-contour validity at level $p_e > 0$ and
period-endpoint return-period validity at target $\Delta t / p_e$ (`\label{sec:dyncontour}`,
`main.tex:334, 372`). -/
theorem isValidExceedenceContour_iff_le_iInf_hittingAfter_dt
    [NeZero d] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (W k) (W 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_int : (interior B).Nonempty)
    {p_e : ℝ} (hp_pos : 0 < p_e) :
    IsValidExceedenceContour P (W 0) p_e B ↔
      IsCompact B ∧ Convex ℝ B ∧
        ENNReal.ofReal ((dt : ℝ) / p_e) ≤
          ⨅ F ∈ failureClass B,
            ∫⁻ ω, MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt ω ∂P := by
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  constructor
  · rintro ⟨hB_cpt, hB_conv, hPe⟩
    refine ⟨hB_cpt, hB_conv, ?_⟩
    rw [hittingAfter_dt_iInf_eq_iInf_sphere P (piecewiseConstProcess W dt) dt hB_cpt hB_conv
      hB_int]
    refine le_iInf₂ fun u hu ↦ ?_
    have hFu : MeasurableSet (upperHalfSpace u (dirSupport B u)) :=
      (isClosed_upperHalfSpace u (dirSupport B u)).measurableSet
    have hPu := (probReal_upperHalfSpace_le_exceedenceProb hB_cpt hB_int hu).trans hPe
    exact returnPeriod_piecewiseConstProcess_ge_of_exceedenceProb_le P hdt hFu hW_meas hW_indep
      hW_ident hp_pos hPu
  · rintro ⟨hB_cpt, hB_conv, hTr⟩
    refine ⟨hB_cpt, hB_conv, ?_⟩
    rw [exceedenceProb_eq_iSup_sphere P (W 0) hB_cpt hB_conv hB_int]
    refine ciSup_le fun u ↦ ?_
    by_cases hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    · rw [ciSup_pos hu]
      by_contra hlt
      push Not at hlt
      have hp_l : 0 < P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} := hp_pos.trans hlt
      have hFu : MeasurableSet (upperHalfSpace u (dirSupport B u)) :=
        (isClosed_upperHalfSpace u (dirSupport B u)).measurableSet
      rw [hittingAfter_dt_iInf_eq_iInf_sphere P (piecewiseConstProcess W dt) dt hB_cpt hB_conv
        hB_int] at hTr
      have hle := (hTr.trans (iInf₂_le u hu)).trans_eq
        (lintegral_hittingAfter_piecewiseConstProcess_dt
          P hdt hFu hW_meas hW_indep hW_ident hp_l)
      have hreal : (dt : ℝ) / p_e ≤
          (dt : ℝ) / P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)} :=
        (ENNReal.ofReal_le_ofReal_iff (div_nonneg hdt_pos.le hp_l.le)).mp hle
      have hinv : p_e⁻¹ ≤ (P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)})⁻¹ := by
        have h1 : (dt : ℝ) * p_e⁻¹ ≤
            (dt : ℝ) * (P.real {ω | W 0 ω ∈ upperHalfSpace u (dirSupport B u)})⁻¹ := by
          simpa [div_eq_mul_inv] using hreal
        exact (mul_le_mul_iff_right₀ hdt_pos).mp h1
      exact not_lt.mpr ((inv_le_inv₀ hp_pos hp_l).mp hinv) hlt
    · rw [ciSup_neg hu, Real.sSup_empty]; exact hp_pos.le

end PiecewiseConstProcess

/-! ### 5. Deterministic response capacity and return-period bound -/

section DeterministicResponse

variable {d : ℕ}

/-- The deterministic response capacity
$y_{\mathrm{cap}} = \sup_{b \in \partial \mathcal{B}} y(b)$ obtained by maximizing a
deterministic response function $y : \mathbb{R}^d \to \mathbb{R}$ over the contour
$\partial \mathcal{B}$ (`\label{sec:detresponse}`). -/
noncomputable def detResponseCap (y : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (y '' frontier B)

/-- Definitional unfolding of `detResponseCap`. -/
theorem detResponseCap_def (y : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    detResponseCap y B = sSup (y '' frontier B) := (rfl)

/-- The deterministic response failure set
$\mathcal{F} = \{ v \in \mathbb{R}^d : y_{\mathrm{cap}} - y(v) < 0 \} = \{ v \in \mathbb{R}^d :
y_{\mathrm{cap}} < y(v) \}$ (`\label{sec:detresponse}`). -/
def detResponseFailureSet (y : EuclideanSpace ℝ (Fin d) → ℝ) (y_cap : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | y_cap < y v}

/-- Definitional unfolding of `detResponseFailureSet`. -/
theorem detResponseFailureSet_def (y : EuclideanSpace ℝ (Fin d) → ℝ) (y_cap : ℝ) :
    detResponseFailureSet y y_cap = {v | y_cap < y v} := (rfl)

/-- Membership criterion for `detResponseFailureSet`. -/
@[simp, grind =]
theorem mem_detResponseFailureSet {y : EuclideanSpace ℝ (Fin d) → ℝ} {y_cap : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ detResponseFailureSet y y_cap ↔ y_cap < y v := Iff.rfl

/-- If $\mathcal{B}$ is closed and $y$ attains its maximum over $\mathcal{B}$ on the boundary
$\partial \mathcal{B}$, then $y(v) \le y_{\mathrm{cap}}$ for every $v \in \mathcal{B}$. -/
theorem le_detResponseCap_of_exists_frontier_max {y : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsClosed B)
    (hmax : ∃ b₀ ∈ frontier B, ∀ v ∈ B, y v ≤ y b₀) :
    ∀ v ∈ B, y v ≤ detResponseCap y B := by
  obtain ⟨b₀, hb₀_fr, hb₀_max⟩ := hmax
  have hbdd : BddAbove (y '' frontier B) := by
    refine ⟨y b₀, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hb₀_max b (hB.frontier_subset hb)
  intro v hv
  exact (hb₀_max v hv).trans (le_csSup hbdd ⟨b₀, hb₀_fr, rfl⟩)

/-- Failure-class membership for deterministic response (`\label{sec:detresponse}`): if the
superlevel set $\mathcal{F} = \{ v \in \mathbb{R}^d : y_{\mathrm{cap}} < y(v) \}$ is convex and
$y(v) \le y_{\mathrm{cap}}$ for every $v \in \mathcal{B}$, then
$\mathcal{F} \in \mathcal{E}(\mathcal{B})$. -/
theorem detResponseFailureSet_mem_failureClass {y : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ (detResponseFailureSet y (detResponseCap y B)))
    (hmax : ∀ v ∈ B, y v ≤ detResponseCap y B) :
    detResponseFailureSet y (detResponseCap y B) ∈ failureClass B := by
  rw [mem_failureClass]
  refine ⟨hconv, fun v ⟨hvF, hvB⟩ ↦ ?_⟩
  exact absurd (hmax v hvB) (not_le.mpr hvF)

/-- Return-period guarantee for deterministic response (`\label{sec:detresponse}`): if
$\partial \mathcal{B}$ is a valid contour in the return period sense ($T_r(\mathcal{B}) \ge t_r$),
$\mathcal{F} = \{ v \in \mathbb{R}^d : y_{\mathrm{cap}} < y(v) \}$ is convex, and
$y(v) \le y_{\mathrm{cap}}$ on $\mathcal{B}$, then
$\mathbb{E}[\tau_{\mathcal{F}}] \ge t_r$. -/
theorem detResponse_returnPeriod_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} {t_r : ℝ≥0∞}
    (hconv : Convex ℝ (detResponseFailureSet y (detResponseCap y B)))
    (hmax : ∀ v ∈ B, y v ≤ detResponseCap y B)
    (hTr : t_r ≤ returnPeriod P V B) :
    t_r ≤ ∫⁻ ω, firstHittingTime V (detResponseFailureSet y (detResponseCap y B)) ω ∂P :=
  hTr.trans (iInf₂_le _ (detResponseFailureSet_mem_failureClass hconv hmax))

/-- Corollary of `detResponse_returnPeriod_le` when $\mathcal{B}$ is closed and $y$ attains its
maximum over $\mathcal{B}$ on $\partial \mathcal{B}$. -/
theorem detResponse_returnPeriod_le_of_exists_frontier_max {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} {t_r : ℝ≥0∞}
    (hB : IsClosed B)
    (hmax : ∃ b₀ ∈ frontier B, ∀ v ∈ B, y v ≤ y b₀)
    (hconv : Convex ℝ (detResponseFailureSet y (detResponseCap y B)))
    (hTr : t_r ≤ returnPeriod P V B) :
    t_r ≤ ∫⁻ ω, firstHittingTime V (detResponseFailureSet y (detResponseCap y B)) ω ∂P :=
  detResponse_returnPeriod_le hconv (le_detResponseCap_of_exists_frontier_max hB hmax) hTr

end DeterministicResponse

end Papers.arxiv_2305_09239
