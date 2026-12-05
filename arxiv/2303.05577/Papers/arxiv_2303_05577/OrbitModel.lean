module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Pourghorban, Dipankar Maity, "Target
   Defense against Periodically Arriving Intruders", arXiv:2303.05577v1,
   https://arxiv.org/abs/2303.05577v1. Original paper copyright (c) 2023 Arman Pourghorban and
   Dipankar Maity, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_05577.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbit Decomposition, Uniform Arrival Measure, and Lemma `lem:tauAvg`

Formalization of the discrete orbit decomposition, uniform arrival angle measure on `(-π, π]`,
inward step model, and expected engagement-time upper bound `τ_avg` (Lemma `lem:tauAvg`) in
Section V (`sec:Lowebound`) of Pourghorban and Maity (`arXiv:2303.05577`).

## Main declarations

* `numOrbits`, `orbitRadius`, `orbitRadius_mem_tsr`: radial orbits `o_1, ..., o_k` with
  `k = ⌈ρ_T / (T ν)⌉` (`main.tex`, lines 691, 699).
* `orbitCapturableProb`, `orbitCapturableProbExact`, `pOmega`: orbit capture probabilities and
  union capture probability `p_Ω = 1 - ∏_{i=1}^k (1 - q_i)` (`main.tex`, line 697).
* `uniformAngleMeasure`, `uniformAngleMeasure_real_angularDist_le`,
  `uniformAngleMeasure_real_capturableSet`, `orbitCapturableProb_lt_uniformAngleMeasure`: exact
  uniform arrival probability `min (θ_max / π) 1` vs `θ_max / (2π)` (`main.tex`, lines 693, 705).
* `ellSteps`, `stepCaptureProb`, `stepCaptureProbExact`, `stepCaptureProb_at_pi_ne_one`: inward
  step count `ℓ = ⌈(2 r_T + 2γ ρ_A - ρ_T / ν) / T⌉` and step capture probabilities (`main.tex`,
  lines 705, 877).
* `tauAvg`, `tauAvg_eq_tauStar_add_sum_survival`, `tauAvg_anti_prob`,
  `integral_tauEng_le_tauAvg_of_tail_le`, `integral_tauEng_le_tauAvg_of_markov`: Lemma `lem:tauAvg`
  proving `𝔼[τ_{eng, i}] ≤ τ_avg` (`main.tex`, lines 868–885).

## Source correspondence

* `main.tex`, Section V (`sec:Lowebound`, lines 681–706 and Lemma
  `lem:tauAvg`, lines 868–885).

## Formalization notes

* Section V (`main.tex`, lines 693, 705) divides one-sided maximum angular separation `θ_max` by
  `2π` instead of `π` for symmetric sectors `|θ_A - θ_D| ≤ θ_max` under `U(-π, π)`
  (`orbitCapturableProb_lt_uniformAngleMeasure`, `stepCaptureProb_at_pi_ne_one`).
* Section V (`main.tex`, line 877) writes `ℓ = ⌈(2 r_T + 2γ ρ_A - ρ_T / ν) / T⌉` without noting
  `ℓ = 0` when `2 r_T + 2γ ρ_A ≤ ρ_T / ν` (`ellSteps_eq_zero_iff`). See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_05577

open EuclideanGeometry Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

public section

private lemma prob_univ_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  rw [measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Number of discrete radial orbits `k = ⌈ρ_T / (T ν)⌉` (`main.tex`, line 699). -/
noncomputable def numOrbits (p : GameParams) : ℕ := Nat.ceil (p.rhoT / (p.T * p.nu))

theorem numOrbits_def (p : GameParams) : numOrbits p = Nat.ceil (p.rhoT / (p.T * p.nu)) := by rfl

theorem numOrbits_pos (p : GameParams) : 0 < numOrbits p := by
  rw [numOrbits_def, Nat.ceil_pos]; exact div_pos p.rhoT_pos (mul_pos p.T_pos p.nu_pos)

/-- Radial position `r_T + ρ_T - i T ν` of orbit `o_{i+1}` (0-indexed; `main.tex`, line 691). -/
def orbitRadius (p : GameParams) (i : ℕ) : ℝ := p.tsrOuterRadius - (i : ℝ) * (p.T * p.nu)

theorem orbitRadius_def (p : GameParams) (i : ℕ) :
    orbitRadius p i = p.tsrOuterRadius - (i : ℝ) * (p.T * p.nu) := by rfl

@[simp] theorem orbitRadius_zero (p : GameParams) : orbitRadius p 0 = p.tsrOuterRadius := by
  simp [orbitRadius_def]

theorem orbitRadius_mem_tsr {p : GameParams} {i : ℕ} (hi : i < numOrbits p) :
    p.rT < orbitRadius p i ∧ orbitRadius p i ≤ p.tsrOuterRadius := by
  rw [numOrbits_def, Nat.lt_ceil] at hi
  have hmul := (lt_div_iff₀ (mul_pos p.T_pos p.nu_pos)).mp hi
  have hnn : 0 ≤ (i : ℝ) * (p.T * p.nu) :=
    mul_nonneg (Nat.cast_nonneg i) (mul_nonneg p.T_pos.le p.nu_pos.le)
  rw [orbitRadius_def, p.tsrOuterRadius_def]; exact ⟨by linarith, by linarith⟩

/-- Paper's orbit capture probability formula `θ_max(r_cap, r_{A,i}) / (2π)` (`main.tex`, lines
691, 693). -/
noncomputable def orbitCapturableProb (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ) (i : ℕ) : ℝ :=
  thetaMaxOpt p.captureRadius (orbitRadius p i) / (2 * Real.pi)

theorem orbitCapturableProb_def (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ) (i : ℕ) :
    orbitCapturableProb p thetaMaxOpt i =
      thetaMaxOpt p.captureRadius (orbitRadius p i) / (2 * Real.pi) := by rfl

/-- Corrected geometric orbit capture probability `min (θ_max(r_cap, r_{A,i}) / π) 1`. -/
noncomputable def orbitCapturableProbExact (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ) (i : ℕ) :
    ℝ := min (thetaMaxOpt p.captureRadius (orbitRadius p i) / Real.pi) 1

theorem orbitCapturableProbExact_def (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ) (i : ℕ) :
    orbitCapturableProbExact p thetaMaxOpt i =
      min (thetaMaxOpt p.captureRadius (orbitRadius p i) / Real.pi) 1 := by rfl

/-- Probability `p_Ω = 1 - ∏_{i=0}^{k-1} (1 - q_i)` of capturing at least one available orbit
intruder (`main.tex`, line 697). -/
noncomputable def pOmega (p : GameParams) (q : ℕ → ℝ) : ℝ :=
  1 - ∏ i ∈ Finset.range (numOrbits p), (1 - q i)

theorem pOmega_def (p : GameParams) (q : ℕ → ℝ) :
    pOmega p q = 1 - ∏ i ∈ Finset.range (numOrbits p), (1 - q i) := by rfl

lemma one_sub_pOmega (p : GameParams) (q : ℕ → ℝ) :
    1 - pOmega p q = ∏ i ∈ Finset.range (numOrbits p), (1 - q i) := by rw [pOmega_def]; ring

lemma pOmega_mem_Icc {p : GameParams} {q : ℕ → ℝ}
    (hq : ∀ i ∈ Finset.range (numOrbits p), q i ∈ Set.Icc (0 : ℝ) 1) :
    pOmega p q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pOmega_def]
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (hq i hi).2)
      (fun i hi ↦ sub_le_self 1 (hq i hi).1)),
    sub_le_self 1 (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hq i hi).2)⟩

lemma pOmega_mono {p : GameParams} {q₁ q₂ : ℕ → ℝ}
    (hq₂ : ∀ i ∈ Finset.range (numOrbits p), q₂ i ≤ 1)
    (hle : ∀ i ∈ Finset.range (numOrbits p), q₁ i ≤ q₂ i) :
    pOmega p q₁ ≤ pOmega p q₂ := by
  rw [pOmega_def, pOmega_def]
  exact sub_le_sub_left (Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (hq₂ i hi))
    (fun i hi ↦ sub_le_sub_left (hle i hi) 1)) 1

/-- Uniform probability measure on arrival angles `(-π, π]`. -/
noncomputable def uniformAngleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)

theorem uniformAngleMeasure_def :
    uniformAngleMeasure =
      ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi) := by rfl

instance instIsProbabilityMeasureUniformAngleMeasure :
    IsProbabilityMeasure uniformAngleMeasure := by
  constructor
  rw [uniformAngleMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

private lemma angularDist_le_pi' (θ₁ θ₂ : ℝ) : angularDist θ₁ θ₂ ≤ Real.pi := by
  rw [angularDist_def, abs_le]
  have hmem := Real.arctan2_mem_Ioc (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
  exact ⟨hmem.1.le, hmem.2⟩

private lemma angularDist_periodic_left (θD : ℝ) :
    Function.Periodic (fun θ ↦ angularDist θ θD) (2 * Real.pi) := fun θ ↦ by
  simp only [angularDist_def, show θ + 2 * Real.pi - θD = (θ - θD) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma angularDist_zero_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    angularDist θ 0 = |θ| := by rw [angularDist_def, sub_zero, Real.arctan2_sin_cos hθ]

private lemma measurable_angularDist_left (θD : ℝ) :
    Measurable fun θ : ℝ ↦ angularDist θ θD := by
  have hfn : (fun θ : ℝ ↦ angularDist θ θD) =
      fun θ ↦ |Complex.arg (((Real.cos (θ - θD) : ℝ) : ℂ) +
        ((Real.sin (θ - θD) : ℝ) : ℂ) * Complex.I)| := by
    ext θ; rw [angularDist_def, Real.arctan2_def]
  rw [hfn]
  refine continuous_abs.measurable.comp (Complex.measurable_arg.comp ?_)
  exact ((Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp (continuous_id.sub continuous_const))).add
      ((Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_id.sub continuous_const))).mul
          continuous_const)).measurable

/-- Exact `uniformAngleMeasure` probability that a uniformly arriving intruder at `θ_A ~ U(-π, π)`
satisfies `angularDist θ_A θ_D ≤ α` for `0 ≤ α ≤ π`: equals `α / π`, twice `α / (2π)`. -/
theorem uniformAngleMeasure_real_angularDist_le {α : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (θD : ℝ) : uniformAngleMeasure.real {θA | angularDist θA θD ≤ α} = α / Real.pi := by
  let s : Set ℝ := {θA | angularDist θA θD ≤ α}
  let s0 : Set ℝ := {θA | angularDist θA 0 ≤ α}
  have hs_meas : MeasurableSet s := (measurable_angularDist_left θD) measurableSet_Iic
  have hs0_meas : MeasurableSet s0 := (measurable_angularDist_left 0) measurableSet_Iic
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hone : (fun _ : ℝ ↦ (1 : ℝ)) = (1 : ℝ → ℝ) := rfl
  have hreal_eq : uniformAngleMeasure.real s =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, s.indicator (fun _ ↦ (1 : ℝ)) θ := by
    rw [uniformAngleMeasure_def, measureReal_def, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      intervalIntegral.integral_of_le hpi, hone, MeasureTheory.integral_indicator_one hs_meas,
      measureReal_def]
  have hind_shift : ∀ θ : ℝ,
      s.indicator (fun _ ↦ (1 : ℝ)) θ = s0.indicator (fun _ ↦ (1 : ℝ)) (θ - θD) := fun θ ↦ by
    have hmem : θ ∈ s ↔ θ - θD ∈ s0 := by
      simp only [s, s0, Set.mem_ofPred_eq, angularDist_def, sub_zero]
    simp only [Set.indicator, hmem]
  have hper : Function.Periodic (s0.indicator (fun _ ↦ (1 : ℝ))) (2 * Real.pi) := fun θ ↦ by
    have hmem : θ + 2 * Real.pi ∈ s0 ↔ θ ∈ s0 := by
      simp only [s0, Set.mem_ofPred_eq, angularDist_periodic_left 0 θ]
    simp only [Set.indicator, hmem]
  have hint_shift : (∫ θ in (-Real.pi)..Real.pi, s.indicator (fun _ ↦ (1 : ℝ)) θ) =
      ∫ θ in (-Real.pi)..Real.pi, s0.indicator (fun _ ↦ (1 : ℝ)) θ := by
    simp_rw [hind_shift]
    rw [intervalIntegral.integral_comp_sub_right (s0.indicator (fun _ ↦ (1 : ℝ))) θD]
    have h1 := hper.intervalIntegral_add_eq (-Real.pi - θD) (-Real.pi)
    rwa [show -Real.pi - θD + 2 * Real.pi = Real.pi - θD by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  have hint0 : (∫ θ in (-Real.pi)..Real.pi, s0.indicator (fun _ ↦ (1 : ℝ)) θ) =
      volume.real (s0 ∩ Set.Ioc (-Real.pi) Real.pi) := by
    rw [intervalIntegral.integral_of_le hpi, hone, MeasureTheory.integral_indicator_one hs0_meas,
      measureReal_def, Measure.restrict_apply hs0_meas, measureReal_def]
  have hinter_vol : volume.real (s0 ∩ Set.Ioc (-Real.pi) Real.pi) = 2 * α := by
    rcases eq_or_lt_of_le hαpi with rfl | hαlt
    · have hinter : s0 ∩ Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) Real.pi := by
        ext θ; simp only [s0, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
        intro _; exact angularDist_le_pi' θ 0
      rw [hinter, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    · have hinter : s0 ∩ Set.Ioc (-Real.pi) Real.pi = Set.Icc (-α) α := by
        ext θ; simp only [s0, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc]
        refine ⟨fun ⟨hd, h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨?_, by linarith, by linarith⟩⟩
        · rw [angularDist_zero_of_mem_Ioc ⟨h1, h2⟩, abs_le] at hd; exact hd
        · rw [angularDist_zero_of_mem_Ioc ⟨by linarith, by linarith⟩, abs_le]; exact ⟨h1, h2⟩
      rw [hinter, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hreal_eq, hint_shift, hint0, hinter_vol]; field_simp [Real.pi_pos.ne']

/-- Exact `uniformAngleMeasure` probability of `capturableSet` at `(r_D, θ_D, r_A)`. -/
theorem uniformAngleMeasure_real_capturableSet {p : GameParams} {thetaMaxOpt : ℝ → ℝ → ℝ}
    {rD θD rA : ℝ} (hnn : 0 ≤ thetaMaxOpt rD rA) :
    uniformAngleMeasure.real {θA | (rA, θA) ∈ p.capturableSet thetaMaxOpt rD θD} =
      min (thetaMaxOpt rD rA / Real.pi) 1 := by
  simp only [GameParams.mem_capturableSet_iff]
  rcases le_total (thetaMaxOpt rD rA) Real.pi with hle | hge
  · rw [uniformAngleMeasure_real_angularDist_le hnn hle θD,
      min_eq_left ((div_le_one Real.pi_pos).mpr hle)]
  · have huniv : {θA : ℝ | angularDist θA θD ≤ thetaMaxOpt rD rA} = Set.univ := by
      ext θA; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (angularDist_le_pi' θA θD).trans hge
    rw [huniv, prob_univ_real, min_eq_right ((one_le_div Real.pi_pos).mpr hge)]

/-- Factor-of-2 discrepancy witness: `θ_max / (2π) < θ_max / π` for `0 < θ_max ≤ π`. -/
theorem orbitCapturableProb_lt_uniformAngleMeasure {p : GameParams} {thetaMaxOpt : ℝ → ℝ → ℝ}
    {i : ℕ} {θD : ℝ} (hpos : 0 < thetaMaxOpt p.captureRadius (orbitRadius p i))
    (hle : thetaMaxOpt p.captureRadius (orbitRadius p i) ≤ Real.pi) :
    orbitCapturableProb p thetaMaxOpt i <
      uniformAngleMeasure.real
        {θA | (orbitRadius p i, θA) ∈ p.capturableSet thetaMaxOpt p.captureRadius θD} := by
  rw [orbitCapturableProb_def, uniformAngleMeasure_real_capturableSet hpos.le,
    min_eq_left ((div_le_one Real.pi_pos).mpr hle)]
  have hdiv : 0 < thetaMaxOpt p.captureRadius (orbitRadius p i) / Real.pi :=
    div_pos hpos Real.pi_pos
  linarith [show thetaMaxOpt p.captureRadius (orbitRadius p i) / (2 * Real.pi) =
      (thetaMaxOpt p.captureRadius (orbitRadius p i) / Real.pi) / 2 by ring]

/-- Number of inward steps `ℓ = ⌈(2 r_T + 2γ ρ_A - ρ_T / ν) / T⌉` (`main.tex`, line 877). -/
noncomputable def ellSteps (p : GameParams) : ℕ :=
  Nat.ceil ((2 * p.rT + 2 * p.gamma * p.rhoA - p.rhoT / p.nu) / p.T)

theorem ellSteps_def (p : GameParams) :
    ellSteps p = Nat.ceil ((2 * p.rT + 2 * p.gamma * p.rhoA - p.rhoT / p.nu) / p.T) := by rfl

theorem ellSteps_eq_zero_iff (p : GameParams) :
    ellSteps p = 0 ↔ 2 * p.rT + 2 * p.gamma * p.rhoA ≤ p.rhoT / p.nu := by
  rw [ellSteps_def, Nat.ceil_eq_zero, div_le_iff₀ p.T_pos, zero_mul]
  constructor <;> intro h <;> linarith

theorem ellSteps_pos_iff (p : GameParams) :
    0 < ellSteps p ↔ p.rhoT / p.nu < 2 * p.rT + 2 * p.gamma * p.rhoA := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ellSteps_eq_zero_iff, not_le]

theorem captureRadius_sub_ellSteps_le (p : GameParams) :
    p.captureRadius - (ellSteps p : ℝ) * p.T ≤ p.rhoT / p.nu - p.rT := by
  have hmul := (div_le_iff₀ p.T_pos).mp (by rw [ellSteps_def]; exact Nat.le_ceil _ :
    (2 * p.rT + 2 * p.gamma * p.rhoA - p.rhoT / p.nu) / p.T ≤ (ellSteps p : ℝ))
  rw [p.captureRadius_def]; linarith

/-- Paper's inward step capture probability `θ_max^*(r_cap - j T) / (2π)` (`main.tex`, line 705). -/
noncomputable def stepCaptureProb (thetaMaxStar : ℝ → ℝ) (p : GameParams) (j : ℕ) : ℝ :=
  thetaMaxStar (p.captureRadius - (j : ℝ) * p.T) / (2 * Real.pi)

theorem stepCaptureProb_def (thetaMaxStar : ℝ → ℝ) (p : GameParams) (j : ℕ) :
    stepCaptureProb thetaMaxStar p j =
      thetaMaxStar (p.captureRadius - (j : ℝ) * p.T) / (2 * Real.pi) := by rfl

/-- Corrected geometric inward step capture probability `min (θ_max^*(r_cap - j T) / π) 1`. -/
noncomputable def stepCaptureProbExact (thetaMaxStar : ℝ → ℝ) (p : GameParams) (j : ℕ) : ℝ :=
  min (thetaMaxStar (p.captureRadius - (j : ℝ) * p.T) / Real.pi) 1

theorem stepCaptureProbExact_def (thetaMaxStar : ℝ → ℝ) (p : GameParams) (j : ℕ) :
    stepCaptureProbExact thetaMaxStar p j =
      min (thetaMaxStar (p.captureRadius - (j : ℝ) * p.T) / Real.pi) 1 := by rfl

/-- At `θ_max^* = π`, `stepCaptureProb` evaluates to `1/2 ≠ 1` while `stepCaptureProbExact = 1`. -/
theorem stepCaptureProb_at_pi_ne_one {thetaMaxStar : ℝ → ℝ} {p : GameParams} {j : ℕ}
    (hpi : thetaMaxStar (p.captureRadius - (j : ℝ) * p.T) = Real.pi) :
    stepCaptureProb thetaMaxStar p j = 1 / 2 ∧
      stepCaptureProb thetaMaxStar p j ≠ 1 ∧ stepCaptureProbExact thetaMaxStar p j = 1 := by
  rw [stepCaptureProb_def, stepCaptureProbExact_def, hpi, div_self Real.pi_pos.ne',
    show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_pos.ne']]
  norm_num

/-- Expected engagement time upper bound `τ_avg` from Lemma `lem:tauAvg` (`main.tex`, line 874). -/
noncomputable def tauAvg (p : GameParams) (pOmegaVal : ℝ) (pStep : ℕ → ℝ) (tauStar : ℝ) : ℝ :=
  pOmegaVal * tauStar + (1 - pOmegaVal) * ∑ j ∈ Finset.Icc 1 (ellSteps p),
    (∏ i ∈ Finset.Ico 1 j, (1 - pStep i)) * pStep j * (tauStar + (j : ℝ) * p.T)

theorem tauAvg_def (p : GameParams) (pOmegaVal : ℝ) (pStep : ℕ → ℝ) (tauStar : ℝ) :
    tauAvg p pOmegaVal pStep tauStar = pOmegaVal * tauStar + (1 - pOmegaVal) *
      ∑ j ∈ Finset.Icc 1 (ellSteps p),
        (∏ i ∈ Finset.Ico 1 j, (1 - pStep i)) * pStep j * (tauStar + (j : ℝ) * p.T) := by rfl

private def survivalCoeff (pOmegaVal : ℝ) (pStep : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => (1 - pOmegaVal) * ∏ i ∈ Finset.Icc 1 m, (1 - pStep i)

private lemma survivalCoeff_succ_eq (pOmegaVal : ℝ) (pStep : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    survivalCoeff pOmegaVal pStep j =
      (1 - pOmegaVal) * ∏ i ∈ Finset.Ico 1 j, (1 - pStep i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
  simp only [survivalCoeff, show Finset.Ico 1 m.succ = Finset.Icc 1 m by ext; simp]

private lemma survivalCoeff_diff (pOmegaVal : ℝ) (pStep : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    survivalCoeff pOmegaVal pStep j - survivalCoeff pOmegaVal pStep (j + 1) =
      (1 - pOmegaVal) * (∏ i ∈ Finset.Ico 1 j, (1 - pStep i)) * pStep j := by
  rw [survivalCoeff_succ_eq pOmegaVal pStep hj,
    survivalCoeff_succ_eq pOmegaVal pStep (by omega : 1 ≤ j + 1), Finset.prod_Ico_succ_top hj]
  ring

private lemma sum_Icc_sub_succ (S : ℕ → ℝ) (ℓ : ℕ) :
    ∑ j ∈ Finset.Icc 1 ℓ, (S j - S (j + 1)) = S 1 - S (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]; ring

private lemma sum_Icc_mul_sub_succ (S : ℕ → ℝ) (ℓ : ℕ) :
    ∑ j ∈ Finset.Icc 1 ℓ, (j : ℝ) * (S j - S (j + 1)) =
      (∑ j ∈ Finset.Icc 1 ℓ, S j) - (ℓ : ℝ) * S (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    push_cast; ring

/-- **Survival identity for `tauAvg`**: whenever capture at the final stage `ℓ` is certain
(`ℓ = 0 → p_Ω = 1` and `1 ≤ ℓ → p_ℓ = 1`), `tauAvg` equals `τ^* + T ∑_{j=1}^ℓ S_j`. -/
theorem tauAvg_eq_tauStar_add_sum_survival {p : GameParams} {pOmegaVal : ℝ} {pStep : ℕ → ℝ}
    {tauStar : ℝ} (h0 : ellSteps p = 0 → pOmegaVal = 1)
    (h1 : 1 ≤ ellSteps p → pStep (ellSteps p) = 1) :
    tauAvg p pOmegaVal pStep tauStar =
      tauStar + p.T * ∑ j ∈ Finset.Icc 1 (ellSteps p),
        (1 - pOmegaVal) * ∏ i ∈ Finset.Ico 1 j, (1 - pStep i) := by
  let S := survivalCoeff pOmegaVal pStep
  have hS_last : S (ellSteps p + 1) = 0 := by
    by_cases hl : ellSteps p = 0
    · simp [S, survivalCoeff, hl, h0 hl]
    · have hpos : 1 ≤ ellSteps p := Nat.one_le_iff_ne_zero.mpr hl
      change survivalCoeff pOmegaVal pStep (ellSteps p + 1) = 0
      rw [survivalCoeff_succ_eq pOmegaVal pStep (by omega : 1 ≤ ellSteps p + 1),
        Finset.prod_Ico_succ_top hpos, h1 hpos, sub_self, mul_zero, mul_zero]
  have hS_sum :
      (1 - pOmegaVal) * ∑ j ∈ Finset.Icc 1 (ellSteps p),
          (∏ i ∈ Finset.Ico 1 j, (1 - pStep i)) * pStep j * (tauStar + (j : ℝ) * p.T) =
        ∑ j ∈ Finset.Icc 1 (ellSteps p), (S j - S (j + 1)) * (tauStar + (j : ℝ) * p.T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← show (S j - S (j + 1)) * (tauStar + (j : ℝ) * p.T) =
        (1 - pOmegaVal) * ((∏ i ∈ Finset.Ico 1 j, (1 - pStep i)) * pStep j *
          (tauStar + (j : ℝ) * p.T)) by
      rw [survivalCoeff_diff pOmegaVal pStep (Finset.mem_Icc.mp hj).1]; ring]
  have hsplit :
      ∑ j ∈ Finset.Icc 1 (ellSteps p), (S j - S (j + 1)) * (tauStar + (j : ℝ) * p.T) =
        (∑ j ∈ Finset.Icc 1 (ellSteps p), (S j - S (j + 1))) * tauStar +
          p.T * ∑ j ∈ Finset.Icc 1 (ellSteps p), (j : ℝ) * (S j - S (j + 1)) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hS_cong : ∑ j ∈ Finset.Icc 1 (ellSteps p), S j =
      ∑ j ∈ Finset.Icc 1 (ellSteps p), (1 - pOmegaVal) * ∏ i ∈ Finset.Ico 1 j, (1 - pStep i) :=
    Finset.sum_congr rfl fun j hj ↦ survivalCoeff_succ_eq pOmegaVal pStep (Finset.mem_Icc.mp hj).1
  rw [tauAvg_def, hS_sum, hsplit, sum_Icc_sub_succ S (ellSteps p),
    sum_Icc_mul_sub_succ S (ellSteps p), hS_last,
    show S 1 = 1 - pOmegaVal by simp [S, survivalCoeff], hS_cong]
  ring

theorem tauAvg_anti_prob {p : GameParams} {pOmega₁ pOmega₂ : ℝ} {pStep₁ pStep₂ : ℕ → ℝ}
    {tauStar : ℝ} (hpO_le : pOmega₁ ≤ pOmega₂) (hpO2 : pOmega₂ ≤ 1)
    (hp1_le : ∀ j ∈ Finset.Ico 1 (ellSteps p), pStep₁ j ≤ pStep₂ j)
    (hp2_ub : ∀ j ∈ Finset.Ico 1 (ellSteps p), pStep₂ j ≤ 1)
    (h0_1 : ellSteps p = 0 → pOmega₁ = 1) (h0_2 : ellSteps p = 0 → pOmega₂ = 1)
    (h1_1 : 1 ≤ ellSteps p → pStep₁ (ellSteps p) = 1)
    (h1_2 : 1 ≤ ellSteps p → pStep₂ (ellSteps p) = 1) :
    tauAvg p pOmega₂ pStep₂ tauStar ≤ tauAvg p pOmega₁ pStep₁ tauStar := by
  rw [tauAvg_eq_tauStar_add_sum_survival h0_2 h1_2, tauAvg_eq_tauStar_add_sum_survival h0_1 h1_1]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
    p.T_pos.le) _
  have hj_le : j ≤ ellSteps p := (Finset.mem_Icc.mp hj).2
  have hmem : ∀ i ∈ Finset.Ico 1 j, i ∈ Finset.Ico 1 (ellSteps p) := fun i hi ↦
    Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.trans_le hj_le⟩
  exact mul_le_mul (sub_le_sub_left hpO_le 1)
    (Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (hp2_ub i (hmem i hi)))
      (fun i hi ↦ sub_le_sub_left (hp1_le i (hmem i hi)) 1))
    (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hp2_ub i (hmem i hi)))
    (sub_nonneg.mpr (hpO_le.trans hpO2))

private lemma nat_cast_eq_sum_Icc_indicator {k ℓ : ℕ} (hk : k ≤ ℓ) :
    (k : ℝ) = ∑ j ∈ Finset.Icc 1 ℓ, if j ≤ k then (1 : ℝ) else 0 := by
  have hfilter : Finset.filter (· ≤ k) (Finset.Icc 1 ℓ) = Finset.Icc 1 k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp

/-- **Lemma `lem:tauAvg` (tail-dominance form)**: on any probability space `(Ω, μ)`, if the
stopping stage `K ≤ ℓ` a.e. satisfies `τ_eng ≤ τ^* + K T` a.e. and tail survival bounds
`μ.real {ω | j ≤ K ω} ≤ (1 - p_Ω) ∏_{i=1}^{j-1} (1 - p_i)`, then `∫ ω, τ_eng ω ∂μ ≤ tauAvg`. -/
theorem integral_tauEng_le_tauAvg_of_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : GameParams} {pOmegaVal : ℝ} {pStep : ℕ → ℝ} {tauStar : ℝ}
    {K : Ω → ℕ} {tauEng : Ω → ℝ} (hK_meas : Measurable K)
    (hK_le : ∀ᵐ ω ∂μ, K ω ≤ ellSteps p) (htau_int : Integrable tauEng μ)
    (htau_le : ∀ᵐ ω ∂μ, tauEng ω ≤ tauStar + (K ω : ℝ) * p.T)
    (h0 : ellSteps p = 0 → pOmegaVal = 1) (h1 : 1 ≤ ellSteps p → pStep (ellSteps p) = 1)
    (htail : ∀ j ∈ Finset.Icc 1 (ellSteps p),
      μ.real {ω | j ≤ K ω} ≤ (1 - pOmegaVal) * ∏ i ∈ Finset.Ico 1 j, (1 - pStep i)) :
    ∫ ω, tauEng ω ∂μ ≤ tauAvg p pOmegaVal pStep tauStar := by
  have hf_le_ae : ∀ᵐ ω ∂μ, (K ω : ℝ) =
      ∑ j ∈ Finset.Icc 1 (ellSteps p), ({ω' | j ≤ K ω'}).indicator (1 : Ω → ℝ) ω := by
    filter_upwards [hK_le] with ω hω
    rw [nat_cast_eq_sum_Icc_indicator hω]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ≤ K ω <;> simp [Set.indicator, hj]
  have hK_int : Integrable (fun ω ↦ (K ω : ℝ)) μ :=
    Integrable.of_mem_Icc 0 (ellSteps p : ℝ)
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hK_meas).aemeasurable
      (hK_le.mono fun _ hω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hω⟩)
  have hf_int : Integrable (fun ω ↦ tauStar + (K ω : ℝ) * p.T) μ :=
    (integrable_const tauStar).add (hK_int.mul_const p.T)
  have hind_int : ∀ j ∈ Finset.Icc 1 (ellSteps p),
      Integrable (({ω' | j ≤ K ω'}).indicator (1 : Ω → ℝ)) μ := fun _ _ ↦
    (integrable_const (1 : ℝ)).indicator (hK_meas measurableSet_Ici)
  have hK_int_eq : ∫ ω, (K ω : ℝ) ∂μ = ∑ j ∈ Finset.Icc 1 (ellSteps p), μ.real {ω | j ≤ K ω} := by
    rw [MeasureTheory.integral_congr_ae hf_le_ae, MeasureTheory.integral_finsetSum _ hind_int]
    exact Finset.sum_congr rfl fun _ _ ↦
      MeasureTheory.integral_indicator_one (hK_meas measurableSet_Ici)
  have hf_int_eq : ∫ ω, (tauStar + (K ω : ℝ) * p.T) ∂μ =
      tauStar + p.T * ∑ j ∈ Finset.Icc 1 (ellSteps p), μ.real {ω | j ≤ K ω} := by
    rw [MeasureTheory.integral_add (integrable_const tauStar) (hK_int.mul_const p.T),
      MeasureTheory.integral_const, prob_univ_real, one_smul,
      MeasureTheory.integral_mul_const, hK_int_eq]; ring
  rw [tauAvg_eq_tauStar_add_sum_survival h0 h1]
  refine (MeasureTheory.integral_mono_ae htau_int hf_int htau_le).trans ?_
  rw [hf_int_eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum htail) p.T_pos.le) _

private lemma meas_biInter_compl_of_iIndepSet {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : ι → Set Ω} (h : iIndepSet s μ) (R : Finset ι) :
    μ (⋂ i ∈ R, (s i)ᶜ) = ∏ i ∈ R, μ (s i)ᶜ :=
  h.iIndep_comap_mem.meas_biInter fun _ _ ↦ MeasurableSet.compl ⟨{True}, trivial, by ext ω; simp⟩

/-- Independent orbit capture events guarantee union probability `≥ p_Ω` and simultaneous-miss
probability `≤ 1 - p_Ω`. -/
theorem pOmega_le_measureReal_iUnion_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : GameParams} {q : ℕ → ℝ} {orbitCap : ℕ → Set Ω}
    (hindep : iIndepSet orbitCap μ)
    (hm : ∀ i ∈ Finset.range (numOrbits p), MeasurableSet (orbitCap i))
    (hq_ub : ∀ i ∈ Finset.range (numOrbits p), q i ≤ μ.real (orbitCap i)) :
    pOmega p q ≤ μ.real (⋃ i ∈ Finset.range (numOrbits p), orbitCap i) ∧
      μ.real (⋂ i ∈ Finset.range (numOrbits p), (orbitCap i)ᶜ) ≤ 1 - pOmega p q := by
  let R := Finset.range (numOrbits p)
  have hcompl_meas : MeasurableSet (⋂ i ∈ R, (orbitCap i)ᶜ) :=
    Finset.measurableSet_biInter R fun i hi ↦ (hm i hi).compl
  have hcompl_prob : μ.real (⋂ i ∈ R, (orbitCap i)ᶜ) = ∏ i ∈ R, (1 - μ.real (orbitCap i)) := by
    rw [measureReal_def, meas_biInter_compl_of_iIndepSet hindep R, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [← measureReal_def, measureReal_compl (hm i hi), prob_univ_real]
  have hsecond : μ.real (⋂ i ∈ R, (orbitCap i)ᶜ) ≤ 1 - pOmega p q := by
    rw [hcompl_prob, one_sub_pOmega]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr measureReal_le_one)
      (fun i hi ↦ sub_le_sub_left (hq_ub i hi) 1)
  have hfirst : pOmega p q ≤ μ.real (⋃ i ∈ R, orbitCap i) := by
    rw [show (⋃ i ∈ R, orbitCap i) = (⋂ i ∈ R, (orbitCap i)ᶜ)ᶜ by ext ω; simp,
      measureReal_compl hcompl_meas, prob_univ_real]; linarith
  exact ⟨hfirst, hsecond⟩

/-- **Lemma `lem:tauAvg` (Markov orbit/step transition form)**: combines independent orbit events
(`iIndepSet`) with step-by-step survival transition bounds to prove `∫ ω, τ_eng ω ∂μ ≤ tauAvg`. -/
theorem integral_tauEng_le_tauAvg_of_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : GameParams} {q pStep : ℕ → ℝ} {tauStar : ℝ}
    {orbitCap stepCap : ℕ → Set Ω} {K : Ω → ℕ} {tauEng : Ω → ℝ}
    (hK_meas : Measurable K) (hK_le : ∀ᵐ ω ∂μ, K ω ≤ ellSteps p)
    (htau_int : Integrable tauEng μ)
    (htau_le : ∀ᵐ ω ∂μ, tauEng ω ≤ tauStar + (K ω : ℝ) * p.T)
    (hindep : iIndepSet orbitCap μ)
    (hm_orb : ∀ i ∈ Finset.range (numOrbits p), MeasurableSet (orbitCap i))
    (hq_ub : ∀ i ∈ Finset.range (numOrbits p), q i ≤ μ.real (orbitCap i))
    (hK_orb : {ω | 1 ≤ K ω} ⊆ ⋂ i ∈ Finset.range (numOrbits p), (orbitCap i)ᶜ)
    (hK_step : ∀ j ∈ Finset.Ico 1 (ellSteps p),
      {ω | j + 1 ≤ K ω} ⊆ {ω | j ≤ K ω} ∩ (stepCap j)ᶜ)
    (hstep_surv : ∀ j ∈ Finset.Ico 1 (ellSteps p),
      μ.real ({ω | j ≤ K ω} ∩ (stepCap j)ᶜ) ≤ (1 - pStep j) * μ.real {ω | j ≤ K ω})
    (hpStep_ub : ∀ j ∈ Finset.Ico 1 (ellSteps p), pStep j ≤ 1)
    (h0 : ellSteps p = 0 → pOmega p q = 1)
    (h1 : 1 ≤ ellSteps p → pStep (ellSteps p) = 1) :
    ∫ ω, tauEng ω ∂μ ≤ tauAvg p (pOmega p q) pStep tauStar := by
  have h1_surv : μ.real {ω | 1 ≤ K ω} ≤ 1 - pOmega p q :=
    (measureReal_mono hK_orb (measure_ne_top μ _)).trans
      (pOmega_le_measureReal_iUnion_of_iIndepSet hindep hm_orb hq_ub).2
  have htail_nat : ∀ k : ℕ, 1 ≤ k → k ≤ ellSteps p →
      μ.real {ω | k ≤ K ω} ≤ (1 - pOmega p q) * ∏ i ∈ Finset.Ico 1 k, (1 - pStep i) := by
    intro k hk1 hkℓ
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with h_eq | h_gt
      · have hk0 : k = 0 := by omega
        subst hk0; simpa using h1_surv
      · have hk1' : 1 ≤ k := by omega
        have hk_ico : k ∈ Finset.Ico 1 (ellSteps p) := Finset.mem_Ico.mpr ⟨hk1', by omega⟩
        have hmono : μ.real {ω | k + 1 ≤ K ω} ≤ μ.real ({ω | k ≤ K ω} ∩ (stepCap k)ᶜ) :=
          measureReal_mono (hK_step k hk_ico) (measure_ne_top μ _)
        have hmul := (hmono.trans (hstep_surv k hk_ico)).trans
          (mul_le_mul_of_nonneg_left (ih hk1' (by omega)) (sub_nonneg.mpr (hpStep_ub k hk_ico)))
        rw [Finset.prod_Ico_succ_top hk1']
        linarith [show (1 - pStep k) * ((1 - pOmega p q) * ∏ i ∈ Finset.Ico 1 k, (1 - pStep i)) =
          (1 - pOmega p q) * ((∏ i ∈ Finset.Ico 1 k, (1 - pStep i)) * (1 - pStep k)) by ring]
  exact integral_tauEng_le_tauAvg_of_tail_le hK_meas hK_le htau_int htau_le h0 h1
    fun j hj ↦ htail_nat j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

end

end Papers.arxiv_2303_05577
