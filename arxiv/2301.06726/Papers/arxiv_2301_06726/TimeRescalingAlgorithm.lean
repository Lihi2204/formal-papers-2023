module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.PointProcess.TimeRescaling.Theorem
public import Papers.arxiv_2301_06726.TimeRescalingCompensator

/-!
# Algorithm 1 Time-Rescaling Recursion and Kernel Identification

This module formalizes Algorithm 1 of Sakuraba, Kurebayashi, Hisakado, and Mori
(`arXiv:2301.06726v2`, `20230501.v2.2.tex`, Section 4) and identifies its jump times and counting
measure with `ProbabilityTheory.invRescaleTime` and `ProbabilityTheory.invRescaleMeasure` from
`PaperLib.Probability.PointProcess.TimeRescaling.Theorem`, using standard Lean axioms.

## Main declarations

- **Algorithm 1 state recursion and compensator telescoping**:
  `HawkesNBD.algStateAux`, `HawkesNBD.algJumpTime`, `HawkesNBD.algExcessState`,
  `HawkesNBD.algCountingMeasure`, `HawkesNBD.algJumpTime_zero`,
  `HawkesNBD.algJumpTime_zero_eq_div_nbdArrivalRate`, `HawkesNBD.algJumpTime_succ`,
  `HawkesNBD.algExcessState_zero`, `HawkesNBD.algExcessState_succ`,
  `HawkesNBD.measurable_algJumpTime`, `HawkesNBD.measurable_algExcessState`,
  `HawkesNBD.measurable_algCountingMeasure`, `HawkesNBD.algExcessState_nonneg`,
  `HawkesNBD.algJumpTime_step_target_eq_zero`, `HawkesNBD.strictMono_algJumpTime_of_pos`,
  `HawkesNBD.algExcessState_eq_markedExcessPath`,
  `HawkesNBD.integral_markedArrivalRatePath_algJumpTime_zero`,
  `HawkesNBD.integral_markedArrivalRatePath_algJumpTime_succ`,
  `HawkesNBD.markedCompensator_algJumpTime_eq_sum`.
- **Fixed-mark kernel and inverse-rescaling identification**:
  `HawkesNBD.hawkesFixedMarkKernel`, `HawkesNBD.measurable_hawkesFixedMarkKernel`,
  `HawkesNBD.hawkesFixedMarkKernel_pos`, `HawkesNBD.integrableOn_hawkesFixedMarkKernel`,
  `HawkesNBD.tendsto_integral_hawkesFixedMarkKernel_atTop`,
  `HawkesNBD.hawkesFixedMarkKernel_linear_growth`, `HawkesNBD.algJumpTime_eq_invRescaleTime`,
  `HawkesNBD.algCountingMeasure_eq_invRescaleMeasure`.

## Source correspondence

- `20230501.v2.2.tex` (`\label{sec:Numerical}`, lines 791--835):
  - Algorithm 1 recursion: `algStateAux`, `algJumpTime`, `algExcessState`,
    `algCountingMeasure`, `algJumpTime_step_target_eq_zero`,
    `integral_markedArrivalRatePath_algJumpTime_zero`,
    `integral_markedArrivalRatePath_algJumpTime_succ`, `markedCompensator_algJumpTime_eq_sum`.
  - Inverse-rescaling identification: `hawkesFixedMarkKernel`, `algJumpTime_eq_invRescaleTime`,
    `algCountingMeasure_eq_invRescaleMeasure`.

## Formalization Notes

- Algorithm 1, Step 3 (`20230501.v2.2.tex`, line 800) writes $t_1 \leftarrow \Lambda' / \nu_0$
  without the arrival-rate factor $\ln(\omega + 1)/\omega$ from `\eqref{eq:intensity}` (line 425)
  and `\eqref{eq:solve}` (lines 785--786). Formalized with the exact step $t_1 = \omega \Lambda' /
  (\nu_0 \ln(\omega + 1))$ in `algJumpTime_zero` and `algJumpTime_zero_eq_div_nbdArrivalRate`; see
  `Papers/arxiv-2301.06726/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2301_06726.HawkesNBD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal

/-! ### Algorithm 1 recursion and inverse-rescaling identification -/

section TimeRescalingAlgorithm

/-- Recursive auxiliary step `(t_i, ẑ_i)` for Algorithm 1. -/
def algStateAux {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) : ℕ → ℝ × (Fin K → ℝ)
  | 0 => (ω * (p.1 0 : ℝ) / (ν₀ * Real.log (ω + 1)), hawkesJumpVec nVec τVec (p.2 0))
  | i + 1 =>
      let prev := algStateAux ν₀ ω nVec τVec p i
      let Δ := hawkesInterarrivalStep ν₀ τVec prev.2 ω (p.1 (i + 1) : ℝ)
      (prev.1 + Δ, fun k ↦ prev.2 k * Real.exp (-Δ / τVec k) +
        hawkesJumpVec nVec τVec (p.2 (i + 1)) k)

/-- Definitional unfolding of `algStateAux` at `0`. -/
theorem algStateAux_zero {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) :
    algStateAux ν₀ ω nVec τVec p 0 =
      (ω * (p.1 0 : ℝ) / (ν₀ * Real.log (ω + 1)), hawkesJumpVec nVec τVec (p.2 0)) := rfl

/-- Definitional unfolding of `algStateAux` at `i + 1`. -/
theorem algStateAux_succ {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) :
    algStateAux ν₀ ω nVec τVec p (i + 1) =
      let prev := algStateAux ν₀ ω nVec τVec p i
      let Δ := hawkesInterarrivalStep ν₀ τVec prev.2 ω (p.1 (i + 1) : ℝ)
      (prev.1 + Δ, fun k ↦ prev.2 k * Real.exp (-Δ / τVec k) +
        hawkesJumpVec nVec τVec (p.2 (i + 1)) k) := rfl

/-- Recursive event-time sequence `t_i` generated by Algorithm 1 from unit-exponential waiting
times `p.1 : ℕ → ℝ≥0` and mark sequence `p.2 : ℕ → ℕ`. At `i = 0` (paper `t_1`),
`algJumpTime ν₀ ω nVec τVec p 0 = ω * p.1 0 / (ν₀ * log (ω + 1)) = p.1 0 / nbdArrivalRate ω ν₀`,
matching `\eqref{eq:solve}` at `z = 0` (repairing Step 3 at `20230501.v2.2.tex`, line 800; see
`Papers/arxiv-2301.06726/README.md`). -/
def algJumpTime {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) : ℝ :=
  (algStateAux ν₀ ω nVec τVec p i).1

/-- Definitional unfolding of `HawkesNBD.algJumpTime`. -/
theorem algJumpTime_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) :
    algJumpTime ν₀ ω nVec τVec p i = (algStateAux ν₀ ω nVec τVec p i).1 := rfl

/-- Recursive post-jump excess intensity state `\hat{z}_{k, i}` generated by Algorithm 1. -/
def algExcessState {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) : Fin K → ℝ :=
  (algStateAux ν₀ ω nVec τVec p i).2

/-- Definitional unfolding of `HawkesNBD.algExcessState`. -/
theorem algExcessState_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) :
    algExcessState ν₀ ω nVec τVec p i = (algStateAux ν₀ ω nVec τVec p i).2 := rfl

/-- Unmarked counting measure `∑' i, δ_{t_i}` of the jump times produced by Algorithm 1. -/
def algCountingMeasure {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) : Measure ℝ :=
  Measure.sum fun i : ℕ ↦ Measure.dirac (algJumpTime ν₀ ω nVec τVec p i)

/-- Definitional unfolding of `HawkesNBD.algCountingMeasure`. -/
theorem algCountingMeasure_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) :
    algCountingMeasure ν₀ ω nVec τVec p =
      Measure.sum fun i : ℕ ↦ Measure.dirac (algJumpTime ν₀ ω nVec τVec p i) := rfl

@[simp, grind =]
theorem algJumpTime_zero {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) :
    algJumpTime ν₀ ω nVec τVec p 0 = ω * (p.1 0 : ℝ) / (ν₀ * Real.log (ω + 1)) := by
  rw [algJumpTime_def, algStateAux_zero]

/-- Repaired Algorithm 1 Step 3 identity `t_0 = Λ'_0 / nbdArrivalRate ω ν₀` for `0 < ω` (repairing
`t_1 ← Λ' / ν₀` at `20230501.v2.2.tex`, line 800; see `Papers/arxiv-2301.06726/README.md`). -/
theorem algJumpTime_zero_eq_div_nbdArrivalRate {K : ℕ} (ν₀ : ℝ) {ω : ℝ} (hω : 0 < ω)
    (nVec τVec : Fin K → ℝ) (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) :
    algJumpTime ν₀ ω nVec τVec p 0 = (p.1 0 : ℝ) / nbdArrivalRate ω ν₀ := by
  rw [algJumpTime_zero, nbdArrivalRate_def]
  have hlog : Real.log (ω + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  by_cases hν : ν₀ = 0 <;> [simp [hν]; field_simp [hω.ne', hlog, hν]]

/-- Recursive Step 6.3 equation for `algJumpTime`. -/
theorem algJumpTime_succ {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) :
    algJumpTime ν₀ ω nVec τVec p (i + 1) =
      algJumpTime ν₀ ω nVec τVec p i +
        hawkesInterarrivalStep ν₀ τVec (algExcessState ν₀ ω nVec τVec p i) ω (p.1 (i + 1) : ℝ) := by
  rw [algJumpTime_def, algStateAux_succ, algJumpTime_def, algExcessState_def]

@[simp, grind =]
theorem algExcessState_zero {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) :
    algExcessState ν₀ ω nVec τVec p 0 = hawkesJumpVec nVec τVec (p.2 0) := by
  rw [algExcessState_def, algStateAux_zero]

/-- Recursive Step 6.5 equation for `algExcessState`. -/
theorem algExcessState_succ {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) (k : Fin K) :
    algExcessState ν₀ ω nVec τVec p (i + 1) k =
      algExcessState ν₀ ω nVec τVec p i k *
        Real.exp (-(algJumpTime ν₀ ω nVec τVec p (i + 1) - algJumpTime ν₀ ω nVec τVec p i) /
          τVec k) +
        hawkesJumpVec nVec τVec (p.2 (i + 1)) k := by
  rw [algExcessState_def, algStateAux_succ]; dsimp only
  rw [algJumpTime_succ, add_sub_cancel_left, ← algExcessState_def]

private lemma measurable_algStateAux {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (i : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℕ) ↦ algStateAux ν₀ ω nVec τVec p i) := by
  induction i with
  | zero =>
    simp_rw [algStateAux_zero]
    exact ((((measurable_coe_nnreal_real.comp
      ((measurable_pi_apply 0).comp measurable_fst)).const_mul ω).div_const _).prodMk
      (measurable_pi_iff.mpr fun k ↦ by
        simp_rw [hawkesJumpVec_apply]
        exact ((measurable_from_top.comp
          ((measurable_pi_apply 0).comp measurable_snd)).const_mul _).div_const _))
  | succ i ih =>
    simp_rw [algStateAux_succ, hawkesJumpVec_apply]
    have hΔ : Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℕ) ↦
        hawkesInterarrivalStep ν₀ τVec (algStateAux ν₀ ω nVec τVec p i).2 ω (p.1 (i + 1) : ℝ)) :=
      (measurable_hawkesInterarrivalStep ν₀ τVec ω).comp ((measurable_snd.comp ih).prodMk
        (measurable_coe_nnreal_real.comp ((measurable_pi_apply (i + 1)).comp measurable_fst)))
    exact ((measurable_fst.comp ih).add hΔ).prodMk (measurable_pi_iff.mpr fun k ↦
      (((measurable_pi_apply k).comp (measurable_snd.comp ih)).mul
        (((hΔ.neg).div_const _).exp)).add (((measurable_from_top.comp
        ((measurable_pi_apply (i + 1)).comp measurable_snd)).const_mul _).div_const _))

/-- Joint measurability of `algJumpTime`. -/
@[fun_prop]
theorem measurable_algJumpTime {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (i : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℕ) ↦ algJumpTime ν₀ ω nVec τVec p i) := by
  simp_rw [algJumpTime_def]
  exact measurable_fst.comp (measurable_algStateAux ν₀ ω nVec τVec i)

/-- Joint measurability of `algExcessState`. -/
@[fun_prop]
theorem measurable_algExcessState {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (i : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℕ) ↦ algExcessState ν₀ ω nVec τVec p i) := by
  simp_rw [algExcessState_def]
  exact measurable_snd.comp (measurable_algStateAux ν₀ ω nVec τVec i)

/-- Measurability of `algCountingMeasure`. -/
@[fun_prop]
theorem measurable_algCountingMeasure {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) :
    Measurable (algCountingMeasure ν₀ ω nVec τVec) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [algCountingMeasure_def, Measure.sum_apply _ hs]
  exact Measurable.tsum fun i ↦
    (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp (measurable_algJumpTime ν₀ ω nVec τVec i))

/-- Nonnegativity of `algExcessState` for nonnegative weights and memory lengths. -/
theorem algExcessState_nonneg {K : ℕ} (ν₀ ω : ℝ) {nVec τVec : Fin K → ℝ}
    (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (p : (ℕ → ℝ≥0) × (ℕ → ℕ))
    (i : ℕ) (k : Fin K) :
    0 ≤ algExcessState ν₀ ω nVec τVec p i k := by
  induction i with
  | zero => rw [algExcessState_zero]; exact hawkesJumpVec_nonneg hn hτ (p.2 0) k
  | succ i ih =>
    rw [algExcessState_succ]
    exact add_nonneg (mul_nonneg ih (Real.exp_pos _).le)
      (hawkesJumpVec_nonneg hn hτ (p.2 (i + 1)) k)

private lemma algExcessState_eq_sum_range {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) (k : Fin K) :
    algExcessState ν₀ ω nVec τVec p i k =
      ∑ j ∈ Finset.range (i + 1),
        (nVec k / τVec k) *
          Real.exp (-(algJumpTime ν₀ ω nVec τVec p i - algJumpTime ν₀ ω nVec τVec p j) / τVec k) *
          (p.2 j : ℝ) := by
  induction i with
  | zero => simp [algExcessState_zero, hawkesJumpVec_apply]; ring
  | succ i ih =>
    rw [algExcessState_succ, ih, Finset.sum_mul, Finset.sum_range_succ (n := i + 1),
      sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, hawkesJumpVec_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_right_comm _ (p.2 j : ℝ), mul_assoc (nVec k / τVec k), ← Real.exp_add,
        show -(algJumpTime ν₀ ω nVec τVec p i - algJumpTime ν₀ ω nVec τVec p j) / τVec k +
          -(algJumpTime ν₀ ω nVec τVec p (i + 1) - algJumpTime ν₀ ω nVec τVec p i) / τVec k =
          -(algJumpTime ν₀ ω nVec τVec p (i + 1) - algJumpTime ν₀ ω nVec τVec p j) / τVec k
          by ring]
    · ring

/-- Every Algorithm 1 step `t_{i+1} - t_i` satisfies `\eqref{eq:solve}` (`hawkesInterarrivalTarget
= 0`), and at `i = 0` solves `\eqref{eq:solve}` at `z = 0`. -/
theorem algJumpTime_step_target_eq_zero {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) :
    hawkesInterarrivalTarget ν₀ τVec 0 ω (p.1 0 : ℝ) (algJumpTime ν₀ ω nVec τVec p 0) = 0 ∧
      ∀ i : ℕ, hawkesInterarrivalTarget ν₀ τVec (algExcessState ν₀ ω nVec τVec p i) ω
        (p.1 (i + 1) : ℝ)
        (algJumpTime ν₀ ω nVec τVec p (i + 1) - algJumpTime ν₀ ω nVec τVec p i) = 0 := by
  have hlog : 0 < Real.log (ω + 1) := Real.log_pos (by linarith)
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hawkesInterarrivalTarget_zero_state, algJumpTime_zero]
    field_simp [hν₀.ne', hlog.ne']; ring
  · rw [algJumpTime_succ, add_sub_cancel_left]
    exact (hawkesInterarrivalStep_spec hν₀ hω hτ
      (algExcessState_nonneg ν₀ ω hn (fun k ↦ (hτ k).le) p i) (p.1 (i + 1)).coe_nonneg).2.1

/-- Strict positivity and strict monotonicity of `algJumpTime` whenever `∀ i, 0 < p.1 i`. -/
theorem strictMono_algJumpTime_of_pos {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k)
    {p : (ℕ → ℝ≥0) × (ℕ → ℕ)} (hp : ∀ i, 0 < p.1 i) :
    0 < algJumpTime ν₀ ω nVec τVec p 0 ∧ StrictMono (algJumpTime ν₀ ω nVec τVec p) := by
  have hlog : 0 < Real.log (ω + 1) := Real.log_pos (by linarith)
  have h0 : 0 < algJumpTime ν₀ ω nVec τVec p 0 := by
    rw [algJumpTime_zero]
    exact div_pos (mul_pos hω (NNReal.coe_pos.mpr (hp 0))) (mul_pos hν₀ hlog)
  refine ⟨h0, strictMono_nat_of_lt_succ fun i ↦ ?_⟩
  rw [algJumpTime_succ]
  have hpos := (hawkesInterarrivalStep_spec hν₀ hω hτ
    (algExcessState_nonneg ν₀ ω hn (fun k ↦ (hτ k).le) p i)
    (p.1 (i + 1)).coe_nonneg).2.2.2.1.mpr (NNReal.coe_pos.mpr (hp (i + 1)))
  linarith

/-- Whenever `algJumpTime` is strictly increasing, `algExcessState` agrees with
`markedExcessPath` evaluated at each jump time `t_i`. -/
theorem algExcessState_eq_markedExcessPath {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    {p : (ℕ → ℝ≥0) × (ℕ → ℕ)} (ht_mono : StrictMono (algJumpTime ν₀ ω nVec τVec p))
    (i : ℕ) (k : Fin K) :
    algExcessState ν₀ ω nVec τVec p i k =
      markedExcessPath nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2
        (algJumpTime ν₀ ω nVec τVec p i) k := by
  rw [markedExcessPath_eq_sum_range nVec τVec ht_mono p.2 le_rfl
    (ht_mono (Nat.lt_succ_self i)) k, algExcessState_eq_sum_range]

/-- Exact time-rescaling integral identity `\int_{(0, t_0]} \hat{\nu}(u)\,du = \Lambda'_0` for
Algorithm 1. -/
theorem integral_markedArrivalRatePath_algJumpTime_zero {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) {p : (ℕ → ℝ≥0) × (ℕ → ℕ)} (hp : ∀ i, 0 < p.1 i) :
    ∫ u in Ioc 0 (algJumpTime ν₀ ω nVec τVec p 0),
      markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2 u =
        (p.1 0 : ℝ) := by
  obtain ⟨h0, hmono⟩ := strictMono_algJumpTime_of_pos hν₀ hω hn hτ hp
  have hlog : Real.log (ω + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [integral_Ioc_markedArrivalRatePath_before_first ν₀ ω nVec τVec hmono.monotone p.2
    h0.le le_rfl, algJumpTime_zero]
  field_simp [hν₀.ne', hω.ne', hlog]

/-- Exact time-rescaling integral identity `\int_{(t_i, t_{i+1}]} \hat{\nu}(u)\,du = \Lambda'_{i+1}`
for Algorithm 1. -/
theorem integral_markedArrivalRatePath_algJumpTime_succ {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) {p : (ℕ → ℝ≥0) × (ℕ → ℕ)} (hp : ∀ i, 0 < p.1 i) (i : ℕ) :
    ∫ u in Ioc (algJumpTime ν₀ ω nVec τVec p i) (algJumpTime ν₀ ω nVec τVec p (i + 1)),
      markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2 u =
        (p.1 (i + 1) : ℝ) := by
  obtain ⟨_, hmono⟩ := strictMono_algJumpTime_of_pos hν₀ hω hn hτ hp
  have hlog : Real.log (ω + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hle : algJumpTime ν₀ ω nVec τVec p i ≤ algJumpTime ν₀ ω nVec τVec p (i + 1) :=
    (hmono (Nat.lt_succ_self i)).le
  rw [integral_Ioc_markedArrivalRatePath_interjump ν₀ ω nVec (fun k ↦ (hτ k).ne') hmono p.2
    hle le_rfl]
  have hstate : ∀ k : Fin K, markedExcessPath nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2
      (algJumpTime ν₀ ω nVec τVec p i) k = algExcessState ν₀ ω nVec τVec p i k :=
    fun k ↦ (algExcessState_eq_markedExcessPath ν₀ ω nVec τVec hmono i k).symm
  simp_rw [hstate]
  have hroot := (algJumpTime_step_target_eq_zero hν₀ hω hn hτ p).2 i
  rw [hawkesInterarrivalTarget_def] at hroot
  have hsum_eq : ν₀ * (algJumpTime ν₀ ω nVec τVec p (i + 1) - algJumpTime ν₀ ω nVec τVec p i) +
      ∑ k : Fin K, algExcessState ν₀ ω nVec τVec p i k * τVec k *
        (1 - Real.exp (-(algJumpTime ν₀ ω nVec τVec p (i + 1) -
          algJumpTime ν₀ ω nVec τVec p i) / τVec k)) =
      ω * (p.1 (i + 1) : ℝ) / Real.log (ω + 1) := by linarith
  rw [hsum_eq]
  field_simp [hω.ne', hlog]

/-- Cumulative compensator telescoping `\Lambda(t_i) = \sum_{j=0}^i \Lambda'_j` along Algorithm 1
trajectories. -/
theorem markedCompensator_algJumpTime_eq_sum {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k)
    {p : (ℕ → ℝ≥0) × (ℕ → ℕ)} (hp : ∀ i, 0 < p.1 i) (i : ℕ) :
    markedCompensator ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2
        (algJumpTime ν₀ ω nVec τVec p i) =
      ∑ j ∈ Finset.range (i + 1), (p.1 j : ℝ) := by
  obtain ⟨h0, hmono⟩ := strictMono_algJumpTime_of_pos hν₀ hω hn hτ hp
  induction i with
  | zero =>
    rw [Finset.sum_range_one, markedCompensator_def]
    exact integral_markedArrivalRatePath_algJumpTime_zero hν₀ hω hn hτ hp
  | succ i ih =>
    have hti0 : 0 ≤ algJumpTime ν₀ ω nVec τVec p i :=
      h0.le.trans (hmono.monotone (Nat.zero_le i))
    have hle : algJumpTime ν₀ ω nVec τVec p i ≤ algJumpTime ν₀ ω nVec τVec p (i + 1) :=
      (hmono (Nat.lt_succ_self i)).le
    have hint_all := integrableOn_markedArrivalRatePath_Ioc_of_le ν₀ ω nVec τVec hmono p.2
      (le_rfl : algJumpTime ν₀ ω nVec τVec p (i + 1) ≤ algJumpTime ν₀ ω nVec τVec p (i + 1))
    rw [Finset.sum_range_succ, ← ih, markedCompensator_def, markedCompensator_def,
      ← Ioc_union_Ioc_eq_Ioc hti0 hle,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_all.mono_set (Ioc_subset_Ioc_right hle))
        (hint_all.mono_set (Ioc_subset_Ioc_left hti0)),
      integral_markedArrivalRatePath_algJumpTime_succ hν₀ hω hn hτ hp i]

/-- History-determined arrival-rate kernel `Λ_n^{(m)}(u, v)` conditioned on a fixed mark sequence
`mSeq : ℕ → ℕ`, matching the interface of `ProbabilityTheory.invRescaleTime`. -/
def hawkesFixedMarkKernel {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (mSeq : ℕ → ℕ)
    (n : ℕ) (u : ℝ) (v : Fin n → ℝ≥0∞) : ℝ :=
  nbdArrivalRate ω (ν₀ + ∑ k : Fin K,
    ∑ j : Fin n, if (v j).toReal ≤ u then
      (nVec k / τVec k) * Real.exp (-(u - (v j).toReal) / τVec k) * (mSeq j.1 : ℝ)
    else 0)

/-- Definitional unfolding of `HawkesNBD.hawkesFixedMarkKernel`. -/
theorem hawkesFixedMarkKernel_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (mSeq : ℕ → ℕ)
    (n : ℕ) (u : ℝ) (v : Fin n → ℝ≥0∞) :
    hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n u v =
      nbdArrivalRate ω (ν₀ + ∑ k : Fin K,
        ∑ j : Fin n, if (v j).toReal ≤ u then
          (nVec k / τVec k) * Real.exp (-(u - (v j).toReal) / τVec k) * (mSeq j.1 : ℝ)
        else 0) := rfl

/-- Joint measurability of `hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n` on `ℝ × (Fin n → ℝ≥0∞)`. -/
@[fun_prop]
theorem measurable_hawkesFixedMarkKernel {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (mSeq : ℕ → ℕ) (n : ℕ) :
    Measurable (fun q : ℝ × (Fin n → ℝ≥0∞) ↦
      hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n q.1 q.2) := by
  simp_rw [hawkesFixedMarkKernel_def, nbdArrivalRate_def]
  refine (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_)).const_mul _
  have hvj : Measurable (fun q : ℝ × (Fin n → ℝ≥0∞) ↦ (q.2 j).toReal) :=
    ((measurable_pi_apply j).comp measurable_snd).ennreal_toReal
  exact ((((((measurable_fst.sub hvj).neg.div_const (τVec k)).exp).const_mul
    (nVec k / τVec k)).mul_const (mSeq j.1 : ℝ)).ite
    (measurableSet_le hvj measurable_fst) measurable_const)

/-- Strict positivity of `hawkesFixedMarkKernel` for `0 < ν₀`, `0 < ω`, `0 ≤ nVec k`, and
`0 < τVec k`. -/
theorem hawkesFixedMarkKernel_pos {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k)
    (mSeq : ℕ → ℕ) (n : ℕ) (u : ℝ) (v : Fin n → ℝ≥0∞) :
    0 < hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n u v := by
  rw [hawkesFixedMarkKernel_def]
  refine nbdArrivalRate_pos hω (add_pos_of_pos_of_nonneg hν₀
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_))
  split_ifs
  · exact mul_nonneg (mul_nonneg (div_nonneg (hn k) (hτ k).le) (Real.exp_pos _).le)
      (Nat.cast_nonneg _)
  · exact le_rfl

/-- Local integrability of `hawkesFixedMarkKernel` on `(0, T]` for `0 ≤ T`. -/
theorem integrableOn_hawkesFixedMarkKernel {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ)
    (mSeq : ℕ → ℕ) (n : ℕ) (v : Fin n → ℝ≥0∞) {T : ℝ} (_ : 0 ≤ T) :
    IntegrableOn (fun u ↦ hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n u v) (Ioc 0 T) := by
  have hsum : IntegrableOn (fun u : ℝ ↦ ∑ k : Fin K, ∑ j : Fin n,
      if (v j).toReal ≤ u then
        (nVec k / τVec k) * Real.exp (-(u - (v j).toReal) / τVec k) * (mSeq j.1 : ℝ)
      else 0) (Ioc 0 T) :=
    integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((((by fun_prop : Continuous fun u : ℝ ↦ (nVec k / τVec k) *
          Real.exp (-(u - (v j).toReal) / τVec k) *
            (mSeq j.1 : ℝ)).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).indicator (measurableSet_Ici (a := (v j).toReal))).congr_fun
      (fun u _ ↦ by by_cases h : (v j).toReal ≤ u <;> simp [h]) measurableSet_Ioc
  exact (((integrableOn_const (C := ν₀) measure_Ioc_lt_top.ne).add hsum).const_mul
    (Real.log (ω + 1) / ω)).congr (ae_of_all _ fun u ↦ by
      dsimp only; rw [hawkesFixedMarkKernel_def, nbdArrivalRate_def]; rfl)

/-- Divergence `∫ u in Ioc a t, hawkesFixedMarkKernel ... → +∞` as `t → +∞` for `0 ≤ a`. -/
theorem tendsto_integral_hawkesFixedMarkKernel_atTop {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) (mSeq : ℕ → ℕ) (n : ℕ) (v : Fin n → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun t ↦ ∫ u in Ioc a t, hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n u v)
      atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ nbdArrivalRate ω ν₀ * (t - a)) atTop atTop :=
    ((tendsto_id.atTop_add (tendsto_const_nhds (x := -a))).const_mul_atTop
      (nbdArrivalRate_pos hω hν₀)).congr fun t ↦ by dsimp; ring
  refine tendsto_atTop_mono' atTop
    (Filter.Eventually.mono (eventually_ge_atTop a) fun t ht ↦ ?_) hlin
  have hloc := (integrableOn_hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n v
    (ha.trans ht)).mono_set (Ioc_subset_Ioc_left ha)
  have hge : ∫ _ in Ioc a t, nbdArrivalRate ω ν₀ ≤
      ∫ u in Ioc a t, hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n u v := by
    refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hloc measurableSet_Ioc
      fun u _ ↦ ?_
    rw [hawkesFixedMarkKernel_def, nbdArrivalRate_def, nbdArrivalRate_def]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_))
      (div_nonneg (Real.log_nonneg (by linarith)) hω.le)
    split_ifs
    · exact mul_nonneg (mul_nonneg (div_nonneg (hn k) (hτ k).le) (Real.exp_pos _).le)
        (Nat.cast_nonneg _)
    · exact le_rfl
  simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr ht),
    mul_comm] using hge

/-- Linear-in-`n` growth bound for `hawkesFixedMarkKernel` under linearly bounded partial mark sums.
-/
theorem hawkesFixedMarkKernel_linear_growth {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k)
    {mSeq : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ n : ℕ, ∑ r ∈ Finset.range n, (mSeq r : ℝ) ≤ C * n) :
    ∀ T ≥ 0, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n u v, u ∈ Ioc 0 T →
      hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n u v ≤ A + B * n := by
  let cK : ℝ := ∑ k : Fin K, nVec k / τVec k
  have hcK : 0 ≤ cK := Finset.sum_nonneg fun k _ ↦ div_nonneg (hn k) (hτ k).le
  refine fun _ _ ↦ ⟨nbdArrivalRate ω ν₀, nbdArrivalRate ω (cK * C),
    nbdArrivalRate_nonneg hω hν₀.le, nbdArrivalRate_nonneg hω (mul_nonneg hcK hC),
    fun n u v _ ↦ ?_⟩
  rw [hawkesFixedMarkKernel_def, nbdArrivalRate_def, nbdArrivalRate_def, nbdArrivalRate_def]
  have hsum_le : ∑ k : Fin K, ∑ j : Fin n, (if (v j).toReal ≤ u then
        (nVec k / τVec k) * Real.exp (-(u - (v j).toReal) / τVec k) * (mSeq j.1 : ℝ) else 0) ≤
      cK * C * n := by
    calc ∑ k : Fin K, ∑ j : Fin n, (if (v j).toReal ≤ u then
            (nVec k / τVec k) * Real.exp (-(u - (v j).toReal) / τVec k) * (mSeq j.1 : ℝ) else 0)
        ≤ ∑ k : Fin K, ∑ j : Fin n, (nVec k / τVec k) * (mSeq j.1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ by
            split_ifs with hle
            · have hexp : Real.exp (-(u - (v j).toReal) / τVec k) ≤ 1 := Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (hτ k).le)
              calc (nVec k / τVec k) * Real.exp (-(u - (v j).toReal) / τVec k) * (mSeq j.1 : ℝ)
                  ≤ (nVec k / τVec k) * 1 * (mSeq j.1 : ℝ) := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp (div_nonneg (hn k) (hτ k).le))
                    (Nat.cast_nonneg _)
                _ = (nVec k / τVec k) * (mSeq j.1 : ℝ) := by ring
            · exact mul_nonneg (div_nonneg (hn k) (hτ k).le) (Nat.cast_nonneg _)
      _ = cK * ∑ r ∈ Finset.range n, (mSeq r : ℝ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ nVec k / τVec k * (mSeq i : ℝ)) n]
      _ ≤ cK * (C * n) := mul_le_mul_of_nonneg_left (hm_bd n) hcK
      _ = cK * C * n := by ring
  calc Real.log (ω + 1) / ω * (ν₀ + ∑ k : Fin K, ∑ j : Fin n, _)
      ≤ Real.log (ω + 1) / ω * (ν₀ + cK * C * n) := mul_le_mul_of_nonneg_left
        (add_le_add_right hsum_le ν₀) (div_nonneg (Real.log_nonneg (by linarith)) hω.le)
    _ = Real.log (ω + 1) / ω * ν₀ + Real.log (ω + 1) / ω * (cK * C) * n := by ring

/-- Exact deterministic identification of Algorithm 1's jump times `algJumpTime` with
`ProbabilityTheory.invRescaleTime` of `hawkesFixedMarkKernel`. -/
theorem algJumpTime_eq_invRescaleTime {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) (i : ℕ) :
    algJumpTime ν₀ ω nVec τVec p i =
      (invRescaleTime (hawkesFixedMarkKernel ν₀ ω nVec τVec p.2) p.1 i).toReal := by
  let Λ := hawkesFixedMarkKernel ν₀ ω nVec τVec p.2
  have hΛ_pos := fun n u v (_ : 0 ≤ u) ↦ hawkesFixedMarkKernel_pos hν₀ hω hn hτ p.2 n u v
  have hΛ_loc := fun n v T (hT : 0 ≤ T) ↦
    integrableOn_hawkesFixedMarkKernel ν₀ ω nVec τVec p.2 n v hT
  have hΛ_div := fun n v a (ha : 0 ≤ a) ↦
    tendsto_integral_hawkesFixedMarkKernel_atTop hν₀ hω hn hτ p.2 n v ha
  have hlog : 0 < Real.log (ω + 1) := Real.log_pos (by linarith)
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      have hi0 := integral_invRescaleTime_zero hΛ_pos hΛ_loc hΛ_div p.1
      rw [show (fun u ↦ Λ 0 u Fin.elim0) = fun _ ↦ (Real.log (ω + 1) / ω) * ν₀ from funext fun u ↦
          by simp [Λ, hawkesFixedMarkKernel_def, nbdArrivalRate_def],
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero,
        max_eq_left ENNReal.toReal_nonneg] at hi0
      rw [algJumpTime_zero, ← hi0]
      field_simp [hν₀.ne', hω.ne', hlog.ne']
    | succ m =>
      have ihm : algJumpTime ν₀ ω nVec τVec p m = (invRescaleTime Λ p.1 m).toReal :=
        ih m (Nat.lt_succ_self m)
      let a := (invRescaleTime Λ p.1 m).toReal
      let b := (invRescaleTime Λ p.1 (m + 1)).toReal
      have hfin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div p.1
      have hmono := monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div p.1
      have hab : a ≤ b := ENNReal.toReal_mono (hfin (m + 1)) (hmono (Nat.le_succ m))
      have his := integral_invRescaleTime_succ hΛ_pos hΛ_loc hΛ_div p.1 m
      have hcongr : ∫ u in Ioc a b, Λ (m + 1) u (fun j : Fin (m + 1) ↦ invRescaleTime Λ p.1 j.1) =
          ∫ u in Ioc a b, (Real.log (ω + 1) / ω) * (ν₀ +
            ∑ k : Fin K, algExcessState ν₀ ω nVec τVec p m k *
              Real.exp (-(u - a) / τVec k)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        dsimp only [Λ]; rw [hawkesFixedMarkKernel_def, nbdArrivalRate_def]; congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hj_le (j : Fin (m + 1)) : (invRescaleTime Λ p.1 j.1).toReal ≤ u :=
          (ENNReal.toReal_mono (hfin m) (hmono (Nat.le_of_lt_succ j.isLt))).trans hu.1.le
        have hsum_j : (∑ j : Fin (m + 1), if (invRescaleTime Λ p.1 j.1).toReal ≤ u then
              (nVec k / τVec k) *
                Real.exp (-(u - (invRescaleTime Λ p.1 j.1).toReal) / τVec k) *
                (p.2 j.1 : ℝ) else 0) =
            ∑ j ∈ Finset.range (m + 1),
              (nVec k / τVec k) *
                Real.exp (-(u - algJumpTime ν₀ ω nVec τVec p j) / τVec k) * (p.2 j : ℝ) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [ite_eq_left (hj_le j), ih j.1 (Nat.lt_of_lt_of_le j.isLt (le_rfl))]
        rw [hsum_j, algExcessState_eq_sum_range, Finset.sum_mul,
          show a = algJumpTime ν₀ ω nVec τVec p m from ihm.symm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : Real.exp (-(algJumpTime ν₀ ω nVec τVec p m - algJumpTime ν₀ ω nVec τVec p j) /
              τVec k) * Real.exp (-(u - algJumpTime ν₀ ω nVec τVec p m) / τVec k) =
            Real.exp (-(u - algJumpTime ν₀ ω nVec τVec p j) / τVec k) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hexp]; ring
      rw [hcongr] at his
      have hint_exp (k : Fin K) : IntegrableOn (fun u : ℝ ↦
          algExcessState ν₀ ω nVec τVec p m k * Real.exp (-(u - a) / τVec k)) (Ioc a b) :=
        ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [integral_const_mul,
        integral_add (integrableOn_const measure_Ioc_lt_top.ne)
          (integrable_finsetSum Finset.univ fun k _ ↦ hint_exp k),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
        mul_comm (b - a) ν₀, integral_finsetSum Finset.univ fun k _ ↦ hint_exp k] at his
      have hsum_int : ∑ k : Fin K, ∫ u in Ioc a b,
          algExcessState ν₀ ω nVec τVec p m k * Real.exp (-(u - a) / τVec k) =
          ∑ k : Fin K, algExcessState ν₀ ω nVec τVec p m k * τVec k *
            (1 - Real.exp (-(b - a) / τVec k)) := Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul, integral_Ioc_exp_relaxation (hτ k).ne' hab, mul_assoc]
      rw [hsum_int] at his
      have hroot : hawkesInterarrivalTarget ν₀ τVec (algExcessState ν₀ ω nVec τVec p m) ω
          (p.1 (m + 1) : ℝ) (b - a) = 0 := by
        rw [hawkesInterarrivalTarget_def]
        have heq := congrArg (· * (ω / Real.log (ω + 1))) his
        rw [mul_right_comm (Real.log (ω + 1) / ω),
          show (Real.log (ω + 1) / ω) * (ω / Real.log (ω + 1)) = 1 by
            field_simp [hω.ne', hlog.ne'], one_mul] at heq
        linarith [show ω * (p.1 (m + 1) : ℝ) / Real.log (ω + 1) =
          (p.1 (m + 1) : ℝ) * (ω / Real.log (ω + 1)) by ring]
      have hb_sub := ((hawkesInterarrivalStep_spec hν₀ hω hτ
        (algExcessState_nonneg ν₀ ω hn (fun k ↦ (hτ k).le) p m)
        (p.1 (m + 1)).coe_nonneg).2.2.2.2 (b - a) (sub_nonneg.mpr hab)).mp hroot
      rw [algJumpTime_succ, ihm, ← hb_sub]; dsimp only [a, b]; ring

/-- Identification of `algCountingMeasure` with `ProbabilityTheory.invRescaleMeasure` of
`hawkesFixedMarkKernel`. -/
theorem algCountingMeasure_eq_invRescaleMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k)
    (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) :
    algCountingMeasure ν₀ ω nVec τVec p =
      invRescaleMeasure (hawkesFixedMarkKernel ν₀ ω nVec τVec p.2) p.1 := by
  let Λ := hawkesFixedMarkKernel ν₀ ω nVec τVec p.2
  have hfin := invRescaleTime_ne_top
    (fun n u v _ ↦ hawkesFixedMarkKernel_pos hν₀ hω hn hτ p.2 n u v)
    (fun n v T hT ↦ integrableOn_hawkesFixedMarkKernel ν₀ ω nVec τVec p.2 n v hT)
    (fun n v a ha ↦ tendsto_integral_hawkesFixedMarkKernel_atTop hν₀ hω hn hτ p.2 n v ha) p.1
  rw [algCountingMeasure_def, invRescaleMeasure_def, measureOfJumpTimes_def]
  refine congrArg Measure.sum (funext fun i ↦ ?_)
  rw [ite_eq_left (hfin i), algJumpTime_eq_invRescaleTime hν₀ hω hn hτ p i]

end TimeRescalingAlgorithm

end

end Papers.arxiv_2301_06726.HawkesNBD
