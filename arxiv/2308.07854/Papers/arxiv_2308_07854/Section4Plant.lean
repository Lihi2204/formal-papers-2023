module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina Breschi, Simone Formentin,
   Alberto Leva, "Model predictive control with dynamic move blocking", arXiv:2308.07854 (v1),
   https://arxiv.org/abs/2308.07854. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2308_07854.Counterexamples
import Mathlib.Analysis.Complex.Basic

/-!
# Joint Non-Vacuity Witness and Section 4 Numerical Plant (`arXiv:2308.07854v1`)

Provides:
1. `nonvacuity_witness_theorems`: joint intended-domain inhabitation witness on the controllable
   1D LTI benchmark verifying all joint hypotheses and main conclusions of Theorem 1
   (`thm_reduced_horizon_suboptimality`, `thm_reduced_horizon_relative_bound`), global asymptotic
   stability (`thm_asymptotic_stability`, `thm_isDiscreteSetAsympStableOn`), Lemma 5
   (`lemma_blocking_horizon_upper_bound`), and the repaired Theorem 2
   (`thm_dmb_suboptimality_unconditional`, `thm_dmb_suboptimality_of_value_nonincreasing`)
   simultaneously, with strictly positive blocked prefix cost `δ(x) > 0` and
   `0 < (V_∞(x_{N_B})).toReal ≤ (V_∞(x)).toReal`.
2. Section 4 2D LTI numerical plant (`sections/04-App-example.tex:4-22`) on
   `EuclideanSpace ℝ (Fin 2)` with box input constraint `[-1, 1]`, state-space matrices
   `(section4A, section4B)`, output map `section4Output`, positive-definite quadratic cost
   (`section4Q`, `section4Cost`), initial condition `x(0) = (1, -1)ᵀ`, horizons `N = 6`,
   `N_B = 3`, and instantiations of Lemma 1 and Lemma 2.

## Main declarations

- `Papers.arxiv_2308_07854.nonvacuity_witness_theorems`
- `Papers.arxiv_2308_07854.Section4Input`
- `Papers.arxiv_2308_07854.section4A`, `section4B`, `section4Step`, `section4Output`
- `Papers.arxiv_2308_07854.section4OpenLoopState_eq_controlTrajectory`
- `Papers.arxiv_2308_07854.section4Q`, `posDef_section4Q`, `section4Cost`
- `Papers.arxiv_2308_07854.section4Cost_nonneg`, `section4Cost_coercive`,
  `section4_origin_equilibrium`
- `Papers.arxiv_2308_07854.section4InitState`, `section4Horizon`, `section4BlockingHorizon`
- `Papers.arxiv_2308_07854.section4_sInf_blocked_eq_dmbOptValue`,
  `section4_optValue_le_dmbOptValue`
-/

@[expose] public section

namespace Papers.arxiv_2308_07854

open scoped ENNReal
open Filter Topology
open PaperLib

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness**: on the controllable 1D LTI system
`x(t + 1) = (1 / 2) x(t) + u(t)` with strictly positive-definite, proper cost `ℓ(x, u) = x² + u²`,
compact target `A = {0}`, `N = 4`, `N_B = 2` (so `N_B ≥ 2` and `N - N_B = 2`), `γ = 1 / 3`,
`u_tilde ≡ 0` (globally optimal from `x_prev = 0`), and `x = 1`, ALL joint hypotheses AND the
main conclusions of `thm_reduced_horizon_suboptimality`, `thm_reduced_horizon_relative_bound`,
`thm_asymptotic_stability`, `thm_isDiscreteSetAsympStableOn`,
`lemma_blocking_horizon_upper_bound`, `thm_dmb_suboptimality_unconditional`, and
`thm_dmb_suboptimality_of_value_nonincreasing` hold simultaneously, with
`0 < blockedCost f ℓ N N_B u_tilde x` and `0 < (infOptValue f ℓ xNB).toReal ≤
  (infOptValue f ℓ x).toReal`. -/
theorem nonvacuity_witness_theorems :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (N N_B : ℕ) (u_tilde : ℕ → ℝ)
      (μ : ℕ → ℝ → ℝ) (γ x : ℝ) (A : Set ℝ),
      let xNB := predictedState f N N_B u_tilde x
      IsCompact A ∧ A.Nonempty ∧
      (∀ y u, 0 ≤ ℓ y u) ∧
      (∀ y ∈ A, ∃ u, ℓ y u = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y u, ε ≤ Metric.infDist y A → δ ≤ ℓ y u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ y u, R ≤ Metric.infDist y A → M ≤ ℓ y u) ∧
      2 ≤ N_B ∧ N_B + 2 ≤ N ∧ 0 < γ ∧
      γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2) ∧
      (N_B : ℝ) < (N : ℝ) - 2 * Real.log (γ + 1) / (Real.log (γ + 1) - Real.log γ) ∧
      (∀ k, 2 ≤ k → k ≤ N - N_B → IsRHFeedback f ℓ k (μ k)) ∧
      GruneValueBound f ℓ (N - N_B) μ γ ∧
      (∀ η > 0, ∃ r > 0, ∀ y, Metric.infDist y A < r → optValue f ℓ (N - N_B) y < η) ∧
      (∃ x_prev : ℝ, IsMinOn (finiteCost f ℓ N x_prev) Set.univ u_tilde) ∧
      infOptValue f ℓ xNB ≤ infOptValue f ℓ x ∧
      0 < blockedCost f ℓ N N_B u_tilde x ∧
      0 < (infOptValue f ℓ xNB).toReal ∧
      (infOptValue f ℓ xNB).toReal ≤ (infOptValue f ℓ x).toReal ∧
      closedLoopInfCost f ℓ (μ (N - N_B)) xNB ≠ ⊤ ∧
      infOptValue f ℓ xNB ≠ ⊤ ∧
      (closedLoopInfCost f ℓ (μ (N - N_B)) xNB).toReal ≤
        upsilonBound γ (N - N_B) * (infOptValue f ℓ xNB).toReal ∧
      ((closedLoopInfCost f ℓ (μ (N - N_B)) xNB).toReal - (infOptValue f ℓ xNB).toReal) /
          (infOptValue f ℓ xNB).toReal ≤
        γ ^ (N - N_B) / ((γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B)) ∧
      (∀ y : ℝ,
        Tendsto (fun k ↦ Metric.infDist (closedLoopState f (μ (N - N_B)) y k) A)
          atTop (nhds 0)) ∧
      (∀ ε > 0, ∃ r > 0, ∀ y : ℝ, Metric.infDist y A < r →
        ∀ k : ℕ, Metric.infDist (closedLoopState f (μ (N - N_B)) y k) A < ε) ∧
      Dynamics.IsDiscreteSetAsympStableOn (fun y ↦ f y (μ (N - N_B) y)) Set.univ A ∧
      (γ ^ (N - N_B) < (γ + 1) ^ (N - N_B - 2) ↔
        (N_B : ℝ) < (N : ℝ) - 2 * Real.log (γ + 1) / (Real.log (γ + 1) - Real.log γ)) ∧
      dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x ≠ ⊤ ∧
      infOptValue f ℓ x ≠ ⊤ ∧
      (dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x).toReal ≤
        blockedCost f ℓ N N_B u_tilde x +
          upsilonBound γ (N - N_B) * (infOptValue f ℓ xNB).toReal ∧
      ((dmbInfCost f ℓ N N_B u_tilde (μ (N - N_B)) x).toReal - (infOptValue f ℓ x).toReal) /
          (infOptValue f ℓ x).toReal ≤
        γ ^ (N - N_B) / ((γ + 1) ^ (N - N_B - 2) - γ ^ (N - N_B)) +
          blockedCost f ℓ N N_B u_tilde x / (infOptValue f ℓ x).toReal := by
  let f := lti1DStep (1 / 2)
  let ℓ := lti1DCost 1
  let μ : ℕ → ℝ → ℝ := fun k y ↦ if k = 2 then (-(1 / 4 : ℝ)) * y else 0
  let u_tilde : ℕ → ℝ := fun _ ↦ 0
  have hℓ : ∀ y u, 0 ≤ ℓ y u := lti1DCost_nonneg (by norm_num)
  obtain ⟨hV1, hV2, hRH_all, _, hG⟩ := halfLTI_setup
  obtain ⟨hvan, hpd, hprop⟩ := lti1DCost_pd_proper (r := 1) (by norm_num)
  have hRH : ∀ k, 2 ≤ k → k ≤ 2 → IsRHFeedback f ℓ k (μ k) := fun k hk1 hk2 ↦
    hRH_all k (by omega) hk2
  have hthresh : (1 / 3 : ℝ) ^ (4 - 2) < (1 / 3 + 1) ^ (4 - 2 - 2) := by norm_num
  have hlem5 := lemma_blocking_horizon_upper_bound (N := 4) (N_B := 2) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 3)
  have hNB_log :
      ((2 : ℕ) : ℝ) < (4 : ℕ) -
        2 * Real.log (1 / 3 + 1) / (Real.log (1 / 3 + 1) - Real.log (1 / 3)) :=
    hlem5.mp hthresh
  have hcont : ∀ η > 0, ∃ r > 0, ∀ y,
      Metric.infDist y ({0} : Set ℝ) < r → optValue f ℓ 2 y < η := by
    intro η hη
    refine ⟨Real.sqrt (8 * η / 9), Real.sqrt_pos.mpr (by positivity), fun y hy ↦ ?_⟩
    rw [Metric.infDist_singleton, Real.dist_eq, sub_zero] at hy
    rw [hV2]
    have hsq : y ^ 2 < 8 * η / 9 := by
      have h := mul_lt_mul'' hy hy (abs_nonneg y) (abs_nonneg y)
      rw [abs_mul_abs_self, Real.mul_self_sqrt (by positivity)] at h
      linarith [sq y]
    linarith
  have hopt_prev : IsMinOn (finiteCost f ℓ 4 0) Set.univ u_tilde := by
    intro v _
    have hzero : finiteCost f ℓ 4 0 u_tilde = 0 := by
      rw [finiteCost_succ, finiteCost_succ, finiteCost_succ, finiteCost_succ, finiteCost_zero]
      dsimp only [f, ℓ, u_tilde]
      simp only [lti1DStep_def, lti1DCost_def]
      norm_num
    simpa [Set.mem_ofPred_eq, hzero] using finiteCost_nonneg (f := f) hℓ 4 0 v
  have hblk_pos : 0 < blockedCost f ℓ 4 2 u_tilde 1 := by
    rw [blockedCost_two]
    dsimp only [f, ℓ, u_tilde]
    simp only [lti1DStep_def, lti1DCost_def]
    norm_num
  have hpred : predictedState f 4 2 u_tilde 1 = 1 / 4 := by
    rw [predictedState_two]
    dsimp only [f, u_tilde]
    simp only [lti1DStep_def]
    norm_num
  have hVmono : infOptValue f ℓ (predictedState f 4 2 u_tilde 1) ≤ infOptValue f ℓ 1 := by
    rw [hpred]
    refine le_iInf fun u ↦ ?_
    refine le_trans (infOptValue_le_infCost f ℓ (1 / 4) (fun k ↦ (1 / 4) * u k)) ?_
    rw [infCost_def, infCost_def]
    refine tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
    have hst : openLoopState f (1 / 4) (fun j ↦ (1 / 4) * u j) k =
        (1 / 4) * openLoopState f 1 u k := by
      induction k with
      | zero => simp [openLoopState_zero]
      | succ k ih =>
        rw [openLoopState_succ, openLoopState_succ, ih]
        dsimp only [f]
        simp only [lti1DStep_def]
        ring
    rw [hst]
    dsimp only [ℓ]
    simp only [lti1DCost_def]
    nlinarith [sq_nonneg (openLoopState f 1 u k), sq_nonneg (u k)]
  have hV_fin : infOptValue f ℓ 1 ≠ ⊤ := by
    have hle : infOptValue f ℓ 1 ≤ ENNReal.ofReal (4 / 3) := by
      have hcl0 := lti1D_closedLoopInfCost_linear (a := 1 / 2) (c := 0) (r := 1)
        (by norm_num) (by norm_num) 1
      refine le_trans (infOptValue_le_closedLoopInfCost f ℓ (fun y ↦ (0 : ℝ) * y) 1) ?_
      rw [hcl0]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hVpos : 0 < (infOptValue f ℓ 1).toReal := by
    have hge : ENNReal.ofReal 1 ≤ infOptValue f ℓ 1 := by
      have h := ofReal_optValue_le_infOptValue (f := f) hℓ 1 1
      rw [hV1] at h
      exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) h
    have htr := ENNReal.toReal_mono hV_fin hge
    rw [ENNReal.toReal_ofReal (by norm_num)] at htr
    linarith
  have hVpred_pos : 0 < (infOptValue f ℓ (predictedState f 4 2 u_tilde 1)).toReal := by
    have hfin : infOptValue f ℓ (predictedState f 4 2 u_tilde 1) ≠ ⊤ :=
      ne_top_of_le_ne_top hV_fin hVmono
    rw [hpred] at hfin ⊢
    have hge : ENNReal.ofReal (1 / 16) ≤ infOptValue f ℓ (1 / 4) := by
      have h := ofReal_optValue_le_infOptValue (f := f) hℓ 1 (1 / 4)
      rw [hV1] at h
      exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) h
    have htr := ENNReal.toReal_mono hfin hge
    rw [ENNReal.toReal_ofReal (by norm_num)] at htr
    linarith
  have hVpred_le :
      (infOptValue f ℓ (predictedState f 4 2 u_tilde 1)).toReal ≤ (infOptValue f ℓ 1).toReal :=
    ENNReal.toReal_mono hV_fin hVmono
  obtain ⟨hcl_fin, hinf_pred_fin, hthm1_sub⟩ :=
    thm_reduced_horizon_suboptimality (u_tilde := u_tilde) hℓ (by omega)
      (by norm_num : (0 : ℝ) < 1 / 3) hthresh hRH hG 1
  have hthm1_rel :=
    thm_reduced_horizon_relative_bound (u_tilde := u_tilde) hℓ (by omega)
      (by norm_num : (0 : ℝ) < 1 / 3) hthresh hRH hG 1 hVpred_pos
  obtain ⟨hattr, hstab⟩ :=
    thm_asymptotic_stability hℓ (by omega) (by norm_num : (0 : ℝ) < 1 / 3) hthresh hRH hG hpd hcont
  have hset_stab :=
    thm_isDiscreteSetAsympStableOn hℓ (by omega) (by norm_num : (0 : ℝ) < 1 / 3)
      hthresh hRH hG hpd hcont
  obtain ⟨hdmb_fin, _, _, hthm2_uncond⟩ :=
    thm_dmb_suboptimality_unconditional (u_tilde := u_tilde) hℓ (by omega)
      (by norm_num : (0 : ℝ) < 1 / 3) hNB_log hRH hG 1
  have hthm2_rel :=
    thm_dmb_suboptimality_of_value_nonincreasing (u_tilde := u_tilde) hℓ (by omega)
      (by norm_num : (0 : ℝ) < 1 / 3) hNB_log hRH hG 1 hVmono hVpos
  refine ⟨f, ℓ, 4, 2, u_tilde, μ, 1 / 3, 1, {0},
    isCompact_singleton, Set.singleton_nonempty 0,
    hℓ, hvan, hpd, hprop,
    by omega, by omega, by norm_num, hthresh, hNB_log, hRH, hG,
    hcont, ⟨0, hopt_prev⟩, hVmono, hblk_pos, hVpred_pos, hVpred_le,
    hcl_fin, hinf_pred_fin, hthm1_sub, hthm1_rel,
    hattr, hstab, hset_stab, hlem5,
    hdmb_fin, hV_fin, hthm2_uncond, hthm2_rel⟩

end NonVacuityWitness

section Section4NumericalPlant

/-- Input constraint set `U = [-1, 1]` of the Section 4 numerical example
(`sections/04-App-example.tex:19`). -/
abbrev Section4Input : Type := Set.Icc (-1 : ℝ) 1

/-- State transition matrix `A = [[0.9, 0], [0.6, 0.4]]` of the Section 4 2D LTI plant
(`sections/04-App-example.tex:6-12`). -/
def section4A : Matrix (Fin 2) (Fin 2) ℝ := !![0.9, 0; 0.6, 0.4]

/-- Definitional identity for `section4A`. -/
theorem section4A_def : section4A = !![0.9, 0; 0.6, 0.4] := rfl

/-- Input matrix `B = [[0.1], [0]]` of the Section 4 2D LTI plant
(`sections/04-App-example.tex:6-12`). -/
def section4B : Matrix (Fin 2) (Fin 1) ℝ := !![0.1; 0]

/-- Definitional identity for `section4B`. -/
theorem section4B_def : section4B = !![0.1; 0] := rfl

/-- 2D LTI discrete-time plant of Section 4 (`sections/04-App-example.tex:6-12`):
`x₁(t + 1) = 0.9 x₁(t) + 0.1 u(t)`, `x₂(t + 1) = 0.6 x₁(t) + 0.4 x₂(t)`. -/
noncomputable def section4Step (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0.9 * x 0 + 0.1 * (u : ℝ), 0.6 * x 0 + 0.4 * x 1]

/-- Definitional identity for `section4Step`. -/
theorem section4Step_def (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    section4Step x u =
      WithLp.toLp 2 ![0.9 * x 0 + 0.1 * (u : ℝ), 0.6 * x 0 + 0.4 * x 1] := rfl

/-- First state component update of `section4Step`. -/
@[simp]
theorem section4Step_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    section4Step x u 0 = 0.9 * x 0 + 0.1 * (u : ℝ) := rfl

/-- Second state component update of `section4Step`. -/
@[simp]
theorem section4Step_apply_one (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    section4Step x u 1 = 0.6 * x 0 + 0.4 * x 1 := rfl

/-- Output map `y(t) = x₂(t)` of the Section 4 2D LTI plant
(`sections/04-App-example.tex:10`). -/
def section4Output (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1

/-- Definitional identity for `section4Output`. -/
theorem section4Output_def (x : EuclideanSpace ℝ (Fin 2)) :
    section4Output x = x 1 := rfl

/-- Pointwise evaluation of `section4Output`. -/
@[simp]
theorem section4Output_apply (x : EuclideanSpace ℝ (Fin 2)) :
    section4Output x = x 1 := rfl

/-- One-step state-space matrix form of `section4Step`: `A *ᵥ x + B *ᵥ u`. -/
theorem section4Step_eq_mulVec (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    (section4Step x u : Fin 2 → ℝ) =
      Matrix.mulVec section4A (x : Fin 2 → ℝ) +
        Matrix.mulVec section4B (fun _ ↦ (u : ℝ)) := by
  ext i
  fin_cases i <;>
    simp [section4Step, section4A, section4B, dotProduct, Fin.sum_univ_two]

/-- The open-loop state trajectory of `section4Step` coincides with the canonical state-space
trajectory `Matrix.controlTrajectory section4A section4B`. -/
theorem section4OpenLoopState_eq_controlTrajectory
    (x₀ : EuclideanSpace ℝ (Fin 2)) (u : ℕ → Section4Input) (k : ℕ) :
    (openLoopState (X := EuclideanSpace ℝ (Fin 2)) section4Step x₀ u k : Fin 2 → ℝ) =
      Matrix.controlTrajectory section4A section4B (x₀ : Fin 2 → ℝ)
        (fun t _ ↦ (u t : ℝ)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext i
    rw [openLoopState_succ, Matrix.controlTrajectory_succ, ← ih]
    fin_cases i <;>
      simp [section4A, section4B, dotProduct, Fin.sum_univ_two]

/-- State weighting matrix `Q = diag(10, 100)` of Section 4
(`sections/04-App-example.tex:17`). -/
def section4Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 100]

/-- Definitional identity for `section4Q`. -/
theorem section4Q_def : section4Q = Matrix.diagonal ![10, 100] := rfl

/-- Positive definiteness of `section4Q = diag(10, 100)`. -/
theorem posDef_section4Q : section4Q.PosDef := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Quadratic stage cost of Section 4 (`sections/04-App-example.tex:15-17`):
`ℓ(x, u) = 10 x₁² + 100 x₂² + u²` (`Q = diag(10, 100)`, `R = 1`). -/
def section4Cost (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) : ℝ :=
  10 * (x 0) ^ 2 + 100 * (x 1) ^ 2 + ((u : ℝ)) ^ 2

/-- Definitional identity for `section4Cost`. -/
theorem section4Cost_def (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    section4Cost x u = 10 * (x 0) ^ 2 + 100 * (x 1) ^ 2 + ((u : ℝ)) ^ 2 := rfl

/-- Simplification lemma for `section4Cost`. -/
@[simp]
theorem section4Cost_eq (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    section4Cost x u = 10 * (x 0) ^ 2 + 100 * (x 1) ^ 2 + ((u : ℝ)) ^ 2 := rfl

/-- Quadratic-form identity `section4Cost x u = xᵀ Q x + uᵀ R u` (`R = 1`). -/
theorem section4Cost_eq_quadForm (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    section4Cost x u =
      dotProduct (x : Fin 2 → ℝ) (Matrix.mulVec section4Q (x : Fin 2 → ℝ)) +
        (u : ℝ) * 1 * (u : ℝ) := by
  simp [section4Cost, section4Q, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  ring

/-- Nonnegativity of `section4Cost`. -/
theorem section4Cost_nonneg (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    0 ≤ section4Cost x u := by
  unfold section4Cost
  positivity

/-- Coercivity / positive-definiteness of `section4Cost` with respect to `{0}`:
`10 * ‖x‖² ≤ section4Cost x u` for every state `x ∈ ℝ²` and input `u ∈ [-1, 1]`. -/
theorem section4Cost_coercive (x : EuclideanSpace ℝ (Fin 2)) (u : Section4Input) :
    10 * ‖x‖ ^ 2 ≤ section4Cost x u := by
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, section4Cost]
  nlinarith [sq_nonneg (x 1), sq_nonneg (u : ℝ)]

/-- The origin `0 ∈ ℝ²` with zero input is an equilibrium of `section4Step` with zero stage
cost. -/
theorem section4_origin_equilibrium :
    section4Step 0 ⟨0, by norm_num⟩ = 0 ∧ section4Cost 0 ⟨0, by norm_num⟩ = 0 := by
  constructor
  · ext i
    fin_cases i <;> simp [section4Step]
  · simp [section4Cost]

/-- Initial state `x(0) = (1, -1)ᵀ` of the Section 4 simulation
(`sections/04-App-example.tex:19`). -/
noncomputable def section4InitState : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

/-- Definitional identity for `section4InitState`. -/
theorem section4InitState_def : section4InitState = WithLp.toLp 2 ![1, -1] := rfl

/-- Prediction horizon `N = 6` of the Section 4 simulation
(`sections/04-App-example.tex:19`). -/
def section4Horizon : ℕ := 6

/-- Blocking horizon `N_B = 3` of the Section 4 simulation
(`sections/04-App-example.tex:21`). -/
def section4BlockingHorizon : ℕ := 3

/-- Instantiation of **Lemma 1** (`sInf_blocked_eq_dmbOptValue`) to the Section 4 2D LTI plant
with `N = 6` and `N_B = 3`. -/
theorem section4_sInf_blocked_eq_dmbOptValue
    (u_tilde : ℕ → Section4Input) (x : EuclideanSpace ℝ (Fin 2)) :
    sInf (finiteCost section4Step section4Cost section4Horizon x ''
        { u | IsBlockedControl section4Horizon section4BlockingHorizon u_tilde u }) =
      dmbOptValue section4Step section4Cost section4Horizon section4BlockingHorizon u_tilde x :=
  sInf_blocked_eq_dmbOptValue section4Cost_nonneg
    (by decide : section4BlockingHorizon ≤ section4Horizon) u_tilde x

/-- Instantiation of **Lemma 2** (`optValue_le_dmbOptValue`) to the Section 4 2D LTI plant
with `N = 6` and `N_B = 3`. -/
theorem section4_optValue_le_dmbOptValue
    (u_tilde : ℕ → Section4Input) (x : EuclideanSpace ℝ (Fin 2)) :
    optValue section4Step section4Cost section4Horizon x ≤
      dmbOptValue section4Step section4Cost section4Horizon section4BlockingHorizon u_tilde x :=
  optValue_le_dmbOptValue section4Cost_nonneg
    (by decide : section4BlockingHorizon ≤ section4Horizon) u_tilde x

end Section4NumericalPlant

end Papers.arxiv_2308_07854
