module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Aaron D. Ames, "Intermittent
   Safety Filters for Event-Triggered Safety Maneuvers with Application to Satellite Orbit
   Transfers", arXiv:2304.08684 (v1), https://arxiv.org/abs/2304.08684. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08684.SafetyManeuvers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Planar Safety Maneuver Witnesses

Concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity and premature second-impulse witnesses for the
event-triggered impulsive safety maneuver framework (Section 4, Proposition 2) of:
Pio Ong and Aaron D. Ames, *"Intermittent Safety Filters for Event-Triggered Safety Maneuvers with
Application to Satellite Orbit Transfers"*, `arXiv:2304.08684v1` (2023).

## Main declarations

* **Planar witness system and parameters**:
  `Papers.arxiv_2304_08684.witnessManeuverFlow`,
  `Papers.arxiv_2304_08684.witnessManeuverFlow_def`,
  `Papers.arxiv_2304_08684.witnessManeuverFlow_apply`,
  `Papers.arxiv_2304_08684.witnessManeuverBarrier`,
  `Papers.arxiv_2304_08684.witnessManeuverBarrier_def`,
  `Papers.arxiv_2304_08684.witnessManeuverBarrier_apply`,
  `Papers.arxiv_2304_08684.witnessManeuverTauP`,
  `Papers.arxiv_2304_08684.witnessManeuverTauP_def`,
  `Papers.arxiv_2304_08684.witnessManeuverTauP_apply`.
* **Planar safety and non-Zeno witnesses**:
  `Papers.arxiv_2304_08684.witnessManeuver_safety_and_nonZeno`,
  `Papers.arxiv_2304_08684.witnessPrematureManeuver_safety_and_nonZeno`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2304_08684

/-- Constant inward-radial/tangential planar flow `F(x) = (-1, 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def witnessManeuverFlow :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![-1, 0]

/-- Definitional unfolding of `witnessManeuverFlow`. -/
theorem witnessManeuverFlow_def :
    witnessManeuverFlow = fun _ ↦ WithLp.toLp 2 ![-1, 0] := rfl

/-- Pointwise evaluation of `witnessManeuverFlow`. -/
@[simp, grind =]
theorem witnessManeuverFlow_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessManeuverFlow x = WithLp.toLp 2 ![-1, 0] := rfl

/-- Planar halfspace barrier `h(x) = 1 + x 0` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def witnessManeuverBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + x 0

/-- Definitional unfolding of `witnessManeuverBarrier`. -/
theorem witnessManeuverBarrier_def :
    witnessManeuverBarrier = fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + x 0 := rfl

/-- Pointwise evaluation of `witnessManeuverBarrier`. -/
@[simp, grind =]
theorem witnessManeuverBarrier_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessManeuverBarrier x = 1 + x 0 := rfl

/-- Linear predicted inter-event time function `τp(r) = 1 + r` (`τp'(r) = 1 > 0`). -/
@[expose] def witnessManeuverTauP (r : ℝ) : ℝ := 1 + r

/-- Definitional unfolding of `witnessManeuverTauP`. -/
theorem witnessManeuverTauP_def :
    witnessManeuverTauP = fun r : ℝ ↦ 1 + r := rfl

/-- Pointwise evaluation of `witnessManeuverTauP`. -/
@[simp, grind =]
theorem witnessManeuverTauP_apply (r : ℝ) :
    witnessManeuverTauP r = 1 + r := rfl

private lemma norm_toLp_unit_x {v : ℝ} (hv : v ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![v, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![v, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simpa using hv
  nlinarith [norm_nonneg (WithLp.toLp 2 ![v, 0] : EuclideanSpace ℝ (Fin 2))]

private lemma hasDerivAt_planarConstFlow (x₀ v t₀ s : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ (WithLp.toLp 2 ![x₀ + v * (τ - t₀), 0] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![v, 0]) s := by
  have hs : HasDerivAt (fun τ : ℝ ↦ x₀ + v * (τ - t₀)) v s := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ v * (τ - t₀)) (v * 1) s :=
      ((hasDerivAt_id s).sub_const t₀).const_mul v
    simpa using hlin.const_add x₀
  have hcomp : HasDerivAt
      (fun τ : ℝ ↦ (x₀ + v * (τ - t₀)) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))
      (v • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) s :=
    hs.smul_const _
  have hfun :
      (fun τ : ℝ ↦ (x₀ + v * (τ - t₀)) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) =
        fun τ : ℝ ↦ (WithLp.toLp 2 ![x₀ + v * (τ - t₀), 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext τ j
    fin_cases j <;> simp
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  ext j
  fin_cases j <;> simp

private lemma witnessManeuver_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessManeuverBarrier
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  simpa [witnessManeuverBarrier_def] using h2.const_add (1 : ℝ)

private lemma witnessManeuver_lieDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.lieDeriv witnessManeuverFlow witnessManeuverBarrier x = -1 := by
  rw [Dynamics.lieDeriv_def, (witnessManeuver_hasFDerivAt x).fderiv]
  simp [witnessManeuverFlow_apply]

private lemma witnessManeuver_opNorm_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ witnessManeuverBarrier x‖ = 1 := by
  rw [(witnessManeuver_hasFDerivAt x).fderiv]
  refine ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one (fun δ ↦ ?_) (fun N _ hN ↦ ?_)
  · simpa using (PiLp.norm_apply_le (p := 2) δ 0).trans_eq (by ring)
  · have hspec := hN (WithLp.toLp 2 ![-1, 0])
    rw [norm_toLp_unit_x (by norm_num : (-1 : ℝ) ^ 2 = 1), mul_one] at hspec
    simpa using hspec

private lemma witnessManeuver_greedyTrigger (x : EuclideanSpace ℝ (Fin 2)) :
    greedyTriggerFn witnessManeuverFlow witnessManeuverBarrier 0 (fun r ↦ r) x =
      x 0 := by
  rw [greedyTriggerFn_apply, witnessManeuver_lieDeriv, witnessManeuver_opNorm_fderiv]
  simp only [mul_zero, sub_zero, witnessManeuverBarrier_apply]
  ring

private lemma witnessManeuver_maneuverTrigger (x : EuclideanSpace ℝ (Fin 2)) :
    maneuverTriggerFn witnessManeuverFlow witnessManeuverBarrier witnessManeuverTauP x = 0 := by
  rw [maneuverTriggerFn_apply, predictedInterEventRate_apply, witnessManeuver_lieDeriv]
  have hderiv : deriv witnessManeuverTauP (witnessManeuverBarrier x) = 1 := by
    have hd : HasDerivAt witnessManeuverTauP 1 (witnessManeuverBarrier x) := by
      simpa [witnessManeuverTauP_def] using
        (hasDerivAt_id (witnessManeuverBarrier x)).const_add (1 : ℝ)
    exact hd.deriv
  rw [hderiv]
  ring

/-- Concrete non-vacuity witness for Proposition 2 (`impulsiveSafetyManeuver_safety_and_nonZeno`
and `impulsiveSafetyManeuver_singleStep_miet`) on `EuclideanSpace ℝ (Fin 2)` with `N = ⊤`:
periodic greedy and second-impulse triggers with uniform step `t (i + 1) - t i = 1`, yielding
divergent jump times `t i → ∞` and global safety
`x i s ∈ Dynamics.safeSet witnessManeuverBarrier`. -/
theorem witnessManeuver_safety_and_nonZeno :
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ u
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![1, 0]
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let t : ℕ → ℝ := fun n ↦ (n : ℝ)
    let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i s ↦ WithLp.toLp 2 ![1 - (s - t i), 0]
    IsSafeguardingController witnessManeuverFlow G K witnessManeuverBarrier 0 (fun r ↦ r) 1 ∧
      IsSafetyManeuverTrajectory witnessManeuverFlow G K witnessManeuverBarrier 0
        (fun r ↦ r) witnessManeuverTauP d ⊤ t x ∧
      (∀ i : ℕ, 1 ≤ t (i + 1) - t i) ∧
      Tendsto t atTop atTop ∧
      (∀ i : ℕ, ∀ s ∈ Icc (t i) (t (i + 1)),
        x i s ∈ Dynamics.safeSet witnessManeuverBarrier) := by
  intro G K d t x
  have hsafeCtrl :
      IsSafeguardingController witnessManeuverFlow G K witnessManeuverBarrier 0 (fun r ↦ r) 1 := by
    rw [isSafeguardingController_iff]
    refine ⟨fun z _ ↦ ?_, fun z _ ↦ ?_⟩
    · simp [G, K, witnessManeuverBarrier_apply]
    · rw [witnessManeuver_greedyTrigger]
      simp [G, K]
  have hx_deriv : ∀ i s, HasDerivAt (x i) (witnessManeuverFlow (x i s) + d s) s := by
    intro i s
    have hd := hasDerivAt_planarConstFlow 1 (-1) (t i) s
    have hfun : (fun τ : ℝ ↦ (WithLp.toLp 2 ![1 + (-1 : ℝ) * (τ - t i), 0] :
        EuclideanSpace ℝ (Fin 2))) = x i := by
      ext τ j
      fin_cases j <;> simp [x]
      ring
    rw [hfun] at hd
    simpa [witnessManeuverFlow_apply, d] using hd
  have hstep_eq : ∀ i : ℕ, t (i + 1) = t i + 1 := fun i ↦ by
    simp [t]
  have htrig_greedy : ∀ i : ℕ,
      IsEventTrigger (greedyTriggerFn witnessManeuverFlow
        witnessManeuverBarrier 0 (fun r ↦ r)) (x i) (t i) (t (i + 1)) := by
    intro i
    refine ⟨⟨by linarith [hstep_eq i], ?_⟩, fun s ⟨his, hsle⟩ ↦ ?_⟩
    · rw [witnessManeuver_greedyTrigger]
      have hx0 : x i (t (i + 1)) 0 = 1 - (t (i + 1) - t i) := by simp [x]
      rw [hx0]
      linarith [hstep_eq i]
    · rw [witnessManeuver_greedyTrigger] at hsle
      have hx0 : x i s 0 = 1 - (s - t i) := by simp [x]
      rw [hx0] at hsle
      linarith [hstep_eq i]
  have htraj : IsSafetyManeuverTrajectory witnessManeuverFlow G K witnessManeuverBarrier 0
      (fun r ↦ r) witnessManeuverTauP d ⊤ t x := by
    rw [isSafetyManeuverTrajectory_iff]
    refine ⟨⟨fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩,
      fun k _ ↦ htrig_greedy (2 * k), fun k _ ↦ ?_, fun n hn ↦ by simp at hn⟩
    · refine ⟨by linarith [hstep_eq i],
        Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s ↦
          (hx_deriv i s).continuousAt),
        fun s _ ↦ hx_deriv i s, ?_⟩
      simp [x, G, K]
    · have hsafe : IsEventTrigger (greedyTriggerFn witnessManeuverFlow
          witnessManeuverBarrier 0 (fun r ↦ r)) (x (2 * k + 1))
          (t (2 * k + 1)) (t (2 * k + 2)) :=
        htrig_greedy (2 * k + 1)
      let tTau : ℝ :=
        t (2 * k + 1) + witnessManeuverTauP (witnessManeuverBarrier
          (x (2 * k + 1) (t (2 * k + 1))))
      have htau : IsEventTrigger (maneuverTriggerFn witnessManeuverFlow
          witnessManeuverBarrier witnessManeuverTauP) (x (2 * k + 1)) tTau tTau := by
        refine ⟨⟨le_rfl, by rw [witnessManeuver_maneuverTrigger]⟩,
          fun s ⟨hs, _⟩ ↦ hs⟩
      have hτ_val : witnessManeuverTauP (witnessManeuverBarrier (x (2 * k + 1)
          (t (2 * k + 1)))) = 3 := by
        simp [witnessManeuverTauP_apply, witnessManeuverBarrier_apply, x]
        norm_num
      have hτp_nn : 0 ≤ witnessManeuverTauP (witnessManeuverBarrier
          (x (2 * k + 1) (t (2 * k + 1)))) := by
        linarith
      have hmin_eq : min (t (2 * k + 2)) tTau = t (2 * k + 2) := by
        apply min_eq_left
        have hstepk := hstep_eq (2 * k + 1)
        have ht_tau : tTau = t (2 * k + 1) + 3 := congr_arg (t (2 * k + 1) + ·) hτ_val
        linarith
      have hsec := IsSecondImpulseTrigger.of_eq_min hτp_nn hsafe htau
      rwa [hmin_eq] at hsec
  have hα : Dynamics.IsExtendedClassK (fun r : ℝ ↦ r) := ⟨rfl, strictMono_id⟩
  have hhDiff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      DifferentiableAt ℝ witnessManeuverBarrier z :=
    fun z _ ↦ (witnessManeuver_hasFDerivAt z).differentiableAt
  have hF_bdd : ∀ z ∈ Dynamics.safeSet witnessManeuverBarrier, ‖witnessManeuverFlow z‖ ≤ 1 := by
    intro z _
    rw [witnessManeuverFlow_apply, norm_toLp_unit_x (by norm_num : (-1 : ℝ) ^ 2 = 1)]
  have hΞ_lip : LipschitzOnWith 1
      (greedyTriggerFn witnessManeuverFlow witnessManeuverBarrier 0 (fun r ↦ r))
      (Dynamics.safeSet witnessManeuverBarrier) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun z₁ _ z₂ _ ↦ ?_
    rw [witnessManeuver_greedyTrigger, witnessManeuver_greedyTrigger, NNReal.coe_one, one_mul,
      Real.norm_eq_abs]
    simpa [EuclideanSpace.proj] using PiLp.norm_apply_le (p := 2) (z₁ - z₂) 0
  have hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet witnessManeuverBarrier := by
    rw [Dynamics.mem_safeSet_iff, witnessManeuverBarrier_apply]
    simp [x]
  have hx0_buf : 1 ≤ greedyTriggerFn witnessManeuverFlow witnessManeuverBarrier 0
      (fun r ↦ r) (x 0 (t 0)) := by
    rw [witnessManeuver_greedyTrigger]
    simp [x]
  obtain ⟨⟨_, _, _, _, htop⟩, hsafe, _⟩ :=
    impulsiveSafetyManeuver_safety_and_nonZeno (V := Set.univ) isOpen_univ
      (subset_univ _) hhDiff hα zero_lt_one hsafeCtrl hF_bdd hΞ_lip (fun _ ↦ by simp [d])
      htraj hx0_safe hx0_buf
  have hstep1 : ∀ i : ℕ, 1 ≤ t (i + 1) - t i := fun i ↦ by
    linarith [hstep_eq i]
  exact ⟨hsafeCtrl, htraj, hstep1, (htop rfl).1,
    fun i s hs ↦ hsafe i (WithTop.coe_lt_top i) s hs⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for Proposition 2 where the second-impulse maneuver
trigger `t_τ` genuinely fires prematurely before `t_safe` on every odd step:
with `F(x) = (1, 0)`, parabola barrier `h(x) = 1 - (x 0)^2`, `α(r) = (24 / 7) * r`, `τp(r) = r`,
and reset `K(x) = (-1 / 2, 0)`, even steps wait until `Ξ = 0` (`Δt = 5 / 4`), while odd steps
fire prematurely at `Ξ_τ = 0` (`Δt = 1 < 5 / 4`) with `Ξ = 11 / 7 > 0`. -/
theorem witnessPrematureManeuver_safety_and_nonZeno :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![1, 0]
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ u
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![-1 / 2, 0]
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 - (z 0) ^ 2
    let α : ℝ → ℝ := fun r ↦ (24 / 7 : ℝ) * r
    let τp : ℝ → ℝ := fun r ↦ r
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let t : ℕ → ℝ := fun n ↦ (9 / 4 : ℝ) * ((n / 2 : ℕ) : ℝ) + if n % 2 = 0 then 0 else 5 / 4
    let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i s ↦ WithLp.toLp 2 ![-1 / 2 + (s - t i), 0]
    IsSafeguardingController F G K h 0 α 1 ∧
      IsSafetyManeuverTrajectory F G K h 0 α τp d ⊤ t x ∧
      (∀ k : ℕ, 0 < greedyTriggerFn F h 0 α (x (2 * k + 1) (t (2 * k + 2)))) ∧
      (∀ k : ℕ, maneuverTriggerFn F h τp (x (2 * k + 1) (t (2 * k + 2))) = 0) ∧
      Tendsto t atTop atTop ∧
      (∀ i : ℕ, ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ Dynamics.safeSet h) := by
  intro F G K h α τp d t x
  have hhFDeriv : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt h
        ((-2 * z 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
    intro z
    have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hsq := hp.pow 2
    have hsub := (hasFDerivAt_const (1 : ℝ) z).sub hsq
    refine hsub.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [sub_apply, zero_apply, smul_apply, EuclideanSpace.coe_proj, nsmul_eq_mul,
      smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hlie : ∀ z : EuclideanSpace ℝ (Fin 2), Dynamics.lieDeriv F h z = -2 * z 0 := by
    intro z
    rw [Dynamics.lieDeriv_def, (hhFDeriv z).fderiv]
    simp [F]
  have hΞ : ∀ z : EuclideanSpace ℝ (Fin 2),
      greedyTriggerFn F h 0 α z = (2 / 7 : ℝ) * (3 - 4 * z 0) * (4 + 3 * z 0) := by
    intro z
    rw [greedyTriggerFn_apply, hlie z, mul_zero, sub_zero]
    dsimp only [α, h]
    ring
  have hΞτ : ∀ z : EuclideanSpace ℝ (Fin 2),
      maneuverTriggerFn F h τp z = (1 - 2 * z 0) / 2 := by
    intro z
    rw [maneuverTriggerFn_apply, predictedInterEventRate_apply, hlie z]
    have hderiv : deriv τp (h z) = 1 := (hasDerivAt_id (h z)).deriv
    rw [hderiv]
    ring
  have hsafeCtrl : IsSafeguardingController F G K h 0 α 1 := by
    rw [isSafeguardingController_iff]
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · dsimp [G, K, h]; norm_num
    · rw [hΞ]; dsimp [G, K]; norm_num
  have hstep_even : ∀ k : ℕ, t (2 * k + 1) - t (2 * k) = 5 / 4 := by
    intro k
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k) / 2 = k := by omega
    have h3 : (2 * k + 1) % 2 = 1 := by omega
    have h4 : (2 * k) % 2 = 0 := by omega
    dsimp only [t]
    rw [h1, h2, h3, h4]
    norm_num
  have hstep_odd : ∀ k : ℕ, t (2 * k + 2) - t (2 * k + 1) = 1 := by
    intro k
    have h1 : (2 * k + 2) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : (2 * k + 2) % 2 = 0 := by omega
    have h4 : (2 * k + 1) % 2 = 1 := by omega
    dsimp only [t]
    rw [h1, h2, h3, h4]
    push_cast
    norm_num
    ring
  have hstep_pos : ∀ i : ℕ, t i ≤ t (i + 1) := by
    intro i
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by ring
      rw [h2k]
      linarith [hstep_even k]
    · linarith [hstep_odd k]
  have hx_deriv : ∀ i s, HasDerivAt (x i) (F (x i s) + d s) s := by
    intro i s
    have hd := hasDerivAt_planarConstFlow (-1 / 2) 1 (t i) s
    have hfun : (fun τ : ℝ ↦ (WithLp.toLp 2 ![-1 / 2 + (1 : ℝ) * (τ - t i), 0] :
        EuclideanSpace ℝ (Fin 2))) = x i := by
      ext τ j
      fin_cases j <;> simp [x]
    rw [hfun] at hd
    simpa [F, d] using hd
  have hsafe_trig : ∀ i : ℕ,
      IsEventTrigger (greedyTriggerFn F h 0 α) (x i) (t i) (t i + 5 / 4) := by
    intro i
    refine ⟨⟨by linarith, ?_⟩, fun s ⟨hs_ge, hs_le⟩ ↦ ?_⟩
    · rw [hΞ]
      have hx0 : x i (t i + 5 / 4) 0 = 3 / 4 := by simp [x]; ring
      rw [hx0]
      norm_num
    · rw [hΞ] at hs_le
      have hx0 : x i s 0 = -1 / 2 + (s - t i) := by simp [x]
      rw [hx0] at hs_le
      have hpos2 : 0 < 4 + 3 * (-1 / 2 + (s - t i)) := by linarith
      by_contra hlt
      have hpos1 : 0 < 3 - 4 * (-1 / 2 + (s - t i)) := by linarith
      have hprod : 0 < (2 / 7 : ℝ) * (3 - 4 * (-1 / 2 + (s - t i))) *
          (4 + 3 * (-1 / 2 + (s - t i))) := by positivity
      linarith
  have htraj : IsSafetyManeuverTrajectory F G K h 0 α τp d ⊤ t x := by
    rw [isSafetyManeuverTrajectory_iff]
    refine ⟨⟨fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩, fun k _ ↦ ?_, fun k _ ↦ ?_,
      fun n hn ↦ by simp at hn⟩
    · refine ⟨hstep_pos i,
        Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s ↦
          (hx_deriv i s).continuousAt),
        fun s _ ↦ hx_deriv i s, ?_⟩
      simp [x, G, K]
    · have heq : t (2 * k + 1) = t (2 * k) + 5 / 4 := by linarith [hstep_even k]
      rw [heq]
      exact hsafe_trig (2 * k)
    · have hτp_val : τp (h (x (2 * k + 1) (t (2 * k + 1)))) = 3 / 4 := by
        simp [τp, h, x]; norm_num
      have htau : IsEventTrigger (maneuverTriggerFn F h τp) (x (2 * k + 1))
          (t (2 * k + 1) + τp (h (x (2 * k + 1) (t (2 * k + 1))))) (t (2 * k + 2)) := by
        rw [hτp_val]
        refine ⟨⟨by linarith [hstep_odd k], ?_⟩, fun s ⟨_, hs_le⟩ ↦ ?_⟩
        · rw [hΞτ]
          have hx0 : x (2 * k + 1) (t (2 * k + 2)) 0 = 1 / 2 := by
            simp [x]; linarith [hstep_odd k]
          rw [hx0]; norm_num
        · rw [hΞτ] at hs_le
          have hx0 : x (2 * k + 1) s 0 = -1 / 2 + (s - t (2 * k + 1)) := by simp [x]
          rw [hx0] at hs_le
          linarith [hstep_odd k]
      have hmin_eq : min (t (2 * k + 1) + 5 / 4) (t (2 * k + 2)) = t (2 * k + 2) :=
        min_eq_right (by linarith [hstep_odd k])
      have hsec := IsSecondImpulseTrigger.of_eq_min (by linarith [hτp_val])
        (hsafe_trig (2 * k + 1)) htau
      rwa [hmin_eq] at hsec
  have hα : Dynamics.IsExtendedClassK α := Dynamics.IsExtendedClassK.linear (by norm_num)
  have hF_norm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    norm_toLp_unit_x (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ 1 := fun z _ ↦ by
    rw [show F z = WithLp.toLp 2 ![1, 0] from rfl, hF_norm]
  have hΞ_lip : LipschitzOnWith 9 (greedyTriggerFn F h 0 α) (Dynamics.safeSet h) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hz1_bdd : |z₁ 0| ≤ 1 := by
      have h1 : (z₁ 0) ^ 2 ≤ 1 := by linarith [(Dynamics.mem_safeSet_iff h z₁).mp hz₁]
      nlinarith [sq_abs (z₁ 0), abs_nonneg (z₁ 0)]
    have hz2_bdd : |z₂ 0| ≤ 1 := by
      have h2 : (z₂ 0) ^ 2 ≤ 1 := by linarith [(Dynamics.mem_safeSet_iff h z₂).mp hz₂]
      nlinarith [sq_abs (z₂ 0), abs_nonneg (z₂ 0)]
    rw [hΞ, hΞ, NNReal.coe_ofNat, Real.norm_eq_abs]
    have hfactor :
        (2 / 7 : ℝ) * (3 - 4 * z₁ 0) * (4 + 3 * z₁ 0) -
            (2 / 7 : ℝ) * (3 - 4 * z₂ 0) * (4 + 3 * z₂ 0) =
          -(2 + (24 / 7 : ℝ) * (z₁ 0 + z₂ 0)) * (z₁ 0 - z₂ 0) := by ring
    rw [hfactor, abs_mul, abs_neg]
    have hcoeff : |2 + (24 / 7 : ℝ) * (z₁ 0 + z₂ 0)| ≤ 9 := by
      have hsum : |z₁ 0 + z₂ 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      have htri : |2 + (24 / 7 : ℝ) * (z₁ 0 + z₂ 0)| ≤ 2 + (24 / 7 : ℝ) * |z₁ 0 + z₂ 0| := by
        simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24 / 7)] using
          abs_add_le (2 : ℝ) ((24 / 7 : ℝ) * (z₁ 0 + z₂ 0))
      linarith
    have hcoord : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
      simpa [EuclideanSpace.proj] using PiLp.norm_apply_le (p := 2) (z₁ - z₂) 0
    exact mul_le_mul hcoeff hcoord (abs_nonneg _) (by norm_num)
  have hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h := by
    rw [Dynamics.mem_safeSet_iff]; simp [h, x]; norm_num
  have hx0_buf : 1 ≤ greedyTriggerFn F h 0 α (x 0 (t 0)) := by
    rw [hΞ]; simp [x]; norm_num
  obtain ⟨⟨_, _, _, _, htop⟩, hsafe, _⟩ :=
    impulsiveSafetyManeuver_safety_and_nonZeno (V := Set.univ) isOpen_univ (subset_univ _)
      (fun z _ ↦ (hhFDeriv z).differentiableAt) hα zero_lt_one hsafeCtrl hF_bdd hΞ_lip
      (fun _ ↦ by simp [d]) htraj hx0_safe hx0_buf
  refine ⟨hsafeCtrl, htraj, fun k ↦ ?_, fun k ↦ ?_, (htop rfl).1,
    fun i s hs ↦ hsafe i (WithTop.coe_lt_top i) s hs⟩
  · rw [hΞ]
    have hx0 : x (2 * k + 1) (t (2 * k + 2)) 0 = 1 / 2 := by simp [x]; linarith [hstep_odd k]
    rw [hx0]; norm_num
  · rw [hΞτ]
    have hx0 : x (2 * k + 1) (t (2 * k + 2)) 0 = 1 / 2 := by simp [x]; linarith [hstep_odd k]
    rw [hx0]; norm_num

end Papers.arxiv_2304_08684
