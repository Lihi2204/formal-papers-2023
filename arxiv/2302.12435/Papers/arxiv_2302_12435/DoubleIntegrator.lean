module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masako Kishida, "Greedy Synthesis of Event- and Self-Triggered Controls with Control
Lyapunov-Barrier Function", arXiv:2302.12435 (v1), https://arxiv.org/abs/2302.12435. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2302.12435/README.md. -/

public import Papers.arxiv_2302_12435.SelfTriggered

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Numerical Example: Double Integrator Benchmark, Greedy QP, and ARE Identity

Formalization of the double integrator benchmark system, CLF/CBF verification, explicit optimal
greedy controller, constructive Lipschitz/velocity bounds for event- and self-triggered control,
and benchmark trajectory evaluations matching Section 5 and Figures 1–5 (joint closed-loop MIET and
self-triggered witnesses are proved in `Papers.«arxiv-2302.12435».DoubleIntegratorWitnesses`):

1. **Double integrator plant, CLF, and CBF**: `Papers.«arxiv-2302.12435».diDrift`,
   `Papers.«arxiv-2302.12435».diInput`, `Papers.«arxiv-2302.12435».diDomain`,
   `Papers.«arxiv-2302.12435».diPlant`, `Papers.«arxiv-2302.12435».diLyap` ($V(x) = x_1^2 +
   x_1 x_2 + x_2^2$), `Papers.«arxiv-2302.12435».diBarrier` ($h(x) = (x_1 - 0.5)^2 + (x_2 + 0.5)^2 -
   0.3^2$), CLF verification `Papers.«arxiv-2302.12435».isCLFOn_diLyap`, CBF verification
   `Papers.«arxiv-2302.12435».isCBFOn_diBarrier`, and singular boundary witness
   `Papers.«arxiv-2302.12435».not_isCBFOn_diBarrier_at_bad_point`.
2. **Closed-form unique greedy QP controller and event-trigger bounds**:
   `Papers.«arxiv-2302.12435».diGreedyU`, `Papers.«arxiv-2302.12435».diGreedyControl`,
   `Papers.«arxiv-2302.12435».diGreedySlack₁`, global primal optimality and control uniqueness
   across `Papers.«arxiv-2302.12435».diDomain`
   (`Papers.«arxiv-2302.12435».isQPPrimalOpt_diGreedyQP`,
   `Papers.«arxiv-2302.12435».control_eq_diGreedyControl`), uniform control bound
   `Papers.«arxiv-2302.12435».abs_diGreedyU_le_on_diDomain`, and constructive bounds
   `Papers.«arxiv-2302.12435».diEventTriggerLipschitzBounds`.
3. **Initial-state evaluations, LQR/ARE identity, and state-feedback comparison**: algebraic
   Riccati equation and LQR gain verification
   `Papers.«arxiv-2302.12435».doubleIntegrator_are_identity`,
   exact values at `x₀ = (1, 1)` and `x₀ = (2, 1)`
   (`Papers.«arxiv-2302.12435».doubleIntegrator_init_one_one`,
   `Papers.«arxiv-2302.12435».doubleIntegrator_init_two_one`), and unguarded state-feedback /
   unsafe-set verification `Papers.«arxiv-2302.12435».doubleIntegrator_stateFeedback_and_unsafe`.

## Main declarations

- `Papers.«arxiv-2302.12435».vec2`, `Papers.«arxiv-2302.12435».hasDerivAt_vec2`,
  `Papers.«arxiv-2302.12435».diDrift`, `Papers.«arxiv-2302.12435».diInput`,
  `Papers.«arxiv-2302.12435».diDomain`, `Papers.«arxiv-2302.12435».diPlant`,
  `Papers.«arxiv-2302.12435».diLyap`, `Papers.«arxiv-2302.12435».diBarrier`,
  `Papers.«arxiv-2302.12435».isCLFOn_diLyap`, `Papers.«arxiv-2302.12435».isCBFOn_diBarrier`,
  `Papers.«arxiv-2302.12435».not_isCBFOn_diBarrier_at_bad_point`.
- `Papers.«arxiv-2302.12435».diGreedyU`, `Papers.«arxiv-2302.12435».diGreedyControl`,
  `Papers.«arxiv-2302.12435».diGreedySlack₁`,
  `Papers.«arxiv-2302.12435».isQPPrimalOpt_diGreedyQP`,
  `Papers.«arxiv-2302.12435».control_eq_diGreedyControl`,
  `Papers.«arxiv-2302.12435».abs_diGreedyU_le_on_diDomain`,
  `Papers.«arxiv-2302.12435».diEventTriggerLipschitzBounds`.
- `Papers.«arxiv-2302.12435».diStateFeedback`,
  `Papers.«arxiv-2302.12435».doubleIntegrator_are_identity`,
  `Papers.«arxiv-2302.12435».doubleIntegrator_init_one_one`,
  `Papers.«arxiv-2302.12435».doubleIntegrator_init_two_one`,
  `Papers.«arxiv-2302.12435».doubleIntegrator_stateFeedback_and_unsafe`.

## Source correspondence

- Source preprint: `arXiv:2302.12435v1` (`arxiv.tex`,
  `\label{sec:ex}`, `figures/fig1.pdf`–`figures/fig5.pdf`).
- `\label{eq:example}`: `Papers.«arxiv-2302.12435».diDrift`, `Papers.«arxiv-2302.12435».diInput`,
  `Papers.«arxiv-2302.12435».diPlant`, `Papers.«arxiv-2302.12435».diLyap`,
  `Papers.«arxiv-2302.12435».diBarrier`.
- Section 5 parameters (`ε_clf = ε_cbf = 0.1`, `τ_bd = 0.5`, `Δ = 0.2`, `τ_min = 0`, `τ_max = 4`,
  `Q = diag(1, 0, 0)`, `c = [0, -1, 0]ᵀ`, `K = [-0.5, -1]`, ARE `P = [[1, 0.5], [0.5, 1]]`):
  `Papers.«arxiv-2302.12435».isQPPrimalOpt_diGreedyQP`,
  `Papers.«arxiv-2302.12435».diStateFeedback`,
  `Papers.«arxiv-2302.12435».doubleIntegrator_are_identity`,
  `Papers.«arxiv-2302.12435».doubleIntegrator_init_one_one`,
  `Papers.«arxiv-2302.12435».doubleIntegrator_init_two_one`,
  `Papers.«arxiv-2302.12435».doubleIntegrator_stateFeedback_and_unsafe`.
-/

@[expose] public section

namespace Papers.arxiv_2302_12435

open Filter Metric Set
open scoped BigOperators Matrix NNReal

/-! ## 1. Double Integrator Dynamics, CLF, and CBF -/

section DoubleIntegratorPlant

/-- Helper constructor for points in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₁, x₂]

@[simp, grind =]
theorem vec2_apply_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := rfl

@[simp, grind =]
theorem vec2_apply_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := rfl

private noncomputable def coordCLM (i₀ : Fin 2) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := fun r ↦ if i₀ = 0 then vec2 r 0 else vec2 0 r
  map_add' := fun a b ↦ by fin_cases i₀ <;> ext i <;> fin_cases i <;> simp
  map_smul' := fun c a ↦ by fin_cases i₀ <;> ext i <;> fin_cases i <;> simp
  cont := Metric.continuous_iff.mpr fun r ε hε ↦ ⟨ε, hε, fun r' hr' ↦ by
    fin_cases i₀ <;> rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] <;>
      simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using hr'⟩

/-- Coordinatewise `HasDerivAt` lifting into `EuclideanSpace ℝ (Fin 2)` via `vec2`. -/
theorem hasDerivAt_vec2 {x₁ x₂ : ℝ → ℝ} {v₁ v₂ t : ℝ}
    (h1 : HasDerivAt x₁ v₁ t) (h2 : HasDerivAt x₂ v₂ t) :
    HasDerivAt (fun s ↦ vec2 (x₁ s) (x₂ s)) (vec2 v₁ v₂) t := by
  have hsum : (fun s ↦ vec2 (x₁ s) (x₂ s)) = fun s ↦ coordCLM 0 (x₁ s) + coordCLM 1 (x₂ s) := by
    ext s i
    fin_cases i <;> simp [coordCLM]
  have hval : vec2 v₁ v₂ = coordCLM 0 v₁ + coordCLM 1 v₂ := by
    ext i
    fin_cases i <;> simp [coordCLM]
  rw [hsum, hval]
  exact ((coordCLM 0).hasFDerivAt.comp_hasDerivAt t h1).add
    ((coordCLM 1).hasFDerivAt.comp_hasDerivAt t h2)

/-- Double integrator drift vector field $f(x) = [x_2,\, 0]^\top$. -/
def diDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (x 1) 0

theorem diDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    diDrift x = vec2 (x 1) 0 := rfl

@[simp, grind =]
theorem diDrift_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : diDrift x 0 = x 1 := rfl

@[simp, grind =]
theorem diDrift_apply_one (x : EuclideanSpace ℝ (Fin 2)) : diDrift x 1 = 0 := rfl

/-- Double integrator control input vector field $g(x) = [0,\, 1]^\top$. -/
def diInput (_ : Fin 1) (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 0 1

theorem diInput_def (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    diInput j x = vec2 0 1 := rfl

@[simp, grind =]
theorem diInput_apply_zero (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) : diInput j x 0 = 0 := rfl

@[simp, grind =]
theorem diInput_apply_one (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) : diInput j x 1 = 1 := rfl

/-- Regular bounded operating domain $\mathcal{D} \subset \mathbb{R}^2$ for the double integrator:
points inside `Metric.closedBall 0 5` avoiding the singular CBF segment where `|2 x₂ + 1| < 1/10`
and `x₁ > -1/2`. -/
def diDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 |
    (1 / 10 : ℝ) ≤ |2 * x 1 + 1| ∨ x 0 ≤ -(1 / 2 : ℝ)}

theorem diDomain_def :
    diDomain = {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 |
      (1 / 10 : ℝ) ≤ |2 * x 1 + 1| ∨ x 0 ≤ -(1 / 2 : ℝ)} := rfl

@[simp, grind =]
theorem mem_diDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ diDomain ↔
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 ∧
        ((1 / 10 : ℝ) ≤ |2 * x 1 + 1| ∨ x 0 ≤ -(1 / 2 : ℝ)) := Iff.rfl

private lemma diDomain_coord_abs {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ diDomain) :
    |z 0| ≤ 5 ∧ |z 1| ≤ 5 := by
  have hz_ball : ‖z‖ ≤ 5 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using (mem_diDomain_iff.mp hz).1
  exact ⟨(PiLp.norm_apply_le z 0).trans hz_ball, (PiLp.norm_apply_le z 1).trans hz_ball⟩

/-- Control-affine plant instance `Papers.«arxiv-2302.12435».ControlAffinePlant 2 1` for the
double integrator on `Papers.«arxiv-2302.12435».diDomain`. -/
noncomputable def diPlant : ControlAffinePlant 2 1 where
  f := diDrift
  g := diInput
  domain := diDomain
  bounded_domain := Metric.isBounded_closedBall.subset fun _ hx ↦ hx.1
  lipschitz_f := ⟨1, LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [diDrift_apply_zero, diDrift_apply_one, sub_self, Real.dist_eq, sq_abs, zero_pow
      (by norm_num : 2 ≠ 0), add_zero, NNReal.coe_one, one_mul]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0 - z 0)])⟩
  lipschitz_g := fun _ ↦ ⟨0, LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ by
    simp [diInput_def]⟩

/-- Quadratic Control Lyapunov Function $V(x) = x_1^2 + x_1 x_2 + x_2^2$ for the double
integrator. -/
def diLyap (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 0) * (x 1) + (x 1) ^ 2

theorem diLyap_def (x : EuclideanSpace ℝ (Fin 2)) :
    diLyap x = (x 0) ^ 2 + (x 0) * (x 1) + (x 1) ^ 2 := rfl

@[simp, grind =]
theorem diLyap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    diLyap x = (x 0) ^ 2 + (x 0) * (x 1) + (x 1) ^ 2 := rfl

/-- Control Barrier Function $h(x) = (x_1 - 0.5)^2 + (x_2 + 0.5)^2 - 0.3^2$ for the double
integrator. -/
noncomputable def diBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - 1 / 2) ^ 2 + (x 1 + 1 / 2) ^ 2 - (3 / 10) ^ 2

theorem diBarrier_def (x : EuclideanSpace ℝ (Fin 2)) :
    diBarrier x = (x 0 - 1 / 2) ^ 2 + (x 1 + 1 / 2) ^ 2 - (3 / 10) ^ 2 := rfl

@[simp, grind =]
theorem diBarrier_apply (x : EuclideanSpace ℝ (Fin 2)) :
    diBarrier x = (x 0 - 1 / 2) ^ 2 + (x 1 + 1 / 2) ^ 2 - (3 / 10) ^ 2 := rfl

/-- Exact Fréchet derivative of `Papers.«arxiv-2302.12435».diLyap` at any `x ∈ ℝ²`. -/
theorem hasFDerivAt_diLyap (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt diLyap
      ((2 * x 0 + x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (x 0 + 2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  convert ((hp0.mul hp0).add (hp0.mul hp1)).add (hp1.mul hp1) using 1
  · ext y; simp [diLyap_apply, sq]
  · ext v; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

/-- Exact Fréchet derivative of `Papers.«arxiv-2302.12435».diBarrier` at any `x ∈ ℝ²`. -/
theorem hasFDerivAt_diBarrier (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt diBarrier
      ((2 * (x 0 - 1 / 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * (x 1 + 1 / 2)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - 1 / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const (1 / 2 : ℝ)
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + 1 / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add_const (1 / 2 : ℝ)
  convert ((hp0.mul hp0).add (hp1.mul hp1)).sub_const ((3 / 10 : ℝ) ^ 2) using 1
  · ext y; simp [diBarrier_apply, sq]
  · ext v; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

@[grind =]
theorem lieDeriv_diLyap (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv diDrift diLyap x = 2 * (x 0) * (x 1) + (x 1) ^ 2 := by
  rw [lieDeriv_apply, (hasFDerivAt_diLyap x).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, diDrift_apply_zero, diDrift_apply_one,
    smul_eq_mul]; ring

@[simp, grind =]
theorem lieDerivVec_diLyap (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivVec diInput diLyap x = fun _ ↦ x 0 + 2 * (x 1) := by
  ext j; rw [lieDerivVec_apply, (hasFDerivAt_diLyap x).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, diInput_apply_zero, diInput_apply_one,
    smul_eq_mul]; ring

@[grind =]
theorem lieDeriv_diBarrier (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv diDrift diBarrier x = 2 * (x 0 - 1 / 2) * (x 1) := by
  rw [lieDeriv_apply, (hasFDerivAt_diBarrier x).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, diDrift_apply_zero, diDrift_apply_one,
    smul_eq_mul]; ring

@[simp, grind =]
theorem lieDerivVec_diBarrier (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivVec diInput diBarrier x = fun _ ↦ 2 * (x 1) + 1 := by
  ext j; rw [lieDerivVec_apply, (hasFDerivAt_diBarrier x).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, diInput_apply_zero, diInput_apply_one,
    smul_eq_mul]; ring

/-- Global CLF verification on `Set.univ` (and hence on `Papers.«arxiv-2302.12435».diDomain`) for
`Papers.«arxiv-2302.12435».diLyap` with identity comparison function `id`. -/
theorem isCLFOn_diLyap : IsCLFOn diDrift diInput Set.univ Set.univ diLyap id := by
  rw [isCLFOn_univ_iff]
  refine ⟨⟨Set.mem_univ 0, by simp [diLyap_apply], fun z _ ↦ ?_⟩,
    fun z _ ↦ (hasFDerivAt_diLyap z).differentiableAt, ODE.isClassK_id, fun z _ hg0 ↦ ?_⟩
  · have hsq : diLyap z = (z 0 + z 1 / 2) ^ 2 + 3 / 4 * (z 1) ^ 2 := by rw [diLyap_apply]; ring
    refine ⟨by rw [hsq]; positivity, fun hz ↦ ?_⟩
    rw [hsq] at hz
    have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0 + z 1 / 2)]
    have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0 + z 1 / 2)]
    ext i; fin_cases i <;> assumption
  · rw [lieDerivVec_diLyap z] at hg0
    have h0 : z 0 + 2 * z 1 = 0 := congr_fun hg0 0
    rw [lieDeriv_diLyap z, id_eq, diLyap_apply]
    have hfac : -(2 * z 0 * z 1 + (z 1) ^ 2) - ((z 0) ^ 2 + z 0 * z 1 + (z 1) ^ 2) =
        -(z 0 + z 1) * (z 0 + 2 * z 1) := by ring
    have hmul : -(z 0 + z 1) * (z 0 + 2 * z 1) = 0 := by rw [h0, mul_zero]
    linarith [hfac, hmul]

/-- CBF verification on `Papers.«arxiv-2302.12435».diDomain` for
`Papers.«arxiv-2302.12435».diBarrier` with identity extended class $\mathcal{K}_\infty$ function
`id`. -/
theorem isCBFOn_diBarrier : IsCBFOn diDrift diInput diDomain Set.univ diBarrier id := by
  rw [isCBFOn_univ_iff]
  refine ⟨fun z _ ↦ (hasFDerivAt_diBarrier z).differentiableAt, ODE.isClassKInf_id,
    fun z hz hg0 ↦ ?_⟩
  rw [lieDerivVec_diBarrier z] at hg0
  have hb0 : 2 * z 1 + 1 = 0 := congr_fun hg0 0
  have hz1 : z 1 = -(1 / 2 : ℝ) := by linarith
  have hnot : ¬ (1 / 10 : ℝ) ≤ |2 * z 1 + 1| := by rw [hb0, abs_zero]; norm_num
  have hz0 : z 0 ≤ -(1 / 2 : ℝ) := Or.resolve_left (mem_diDomain_iff.mp hz).2 hnot
  rw [lieDeriv_diBarrier z, id_eq, diBarrier_apply, hz1]
  nlinarith

/-- Negative boundary witness showing `Papers.«arxiv-2302.12435».diBarrier` fails the CBF
inequality at `(4/5, -1/2)` (which lies on the boundary `h(x) = 0` of the safe superlevel set). -/
theorem not_isCBFOn_diBarrier_at_bad_point :
    let xBad : EuclideanSpace ℝ (Fin 2) := vec2 (4 / 5) (-(1 / 2 : ℝ))
    diBarrier xBad = 0 ∧ lieDerivVec diInput diBarrier xBad = 0 ∧
      lieDeriv diDrift diBarrier xBad < -diBarrier xBad := by
  intro xBad
  have hval : diBarrier xBad = 0 := by simp [xBad, diBarrier_apply]; norm_num
  have hvec : lieDerivVec diInput diBarrier xBad = 0 := by
    rw [lieDerivVec_diBarrier]; ext j; simp [xBad]
  have hdrift : lieDeriv diDrift diBarrier xBad = -(3 / 10 : ℝ) := by
    rw [lieDeriv_diBarrier]; simp [xBad]; norm_num
  exact ⟨hval, hvec, by linarith⟩

end DoubleIntegratorPlant

/-! ## 2. Closed-Form Unique Greedy QP Controller and Event-Trigger Bounds -/

section DoubleIntegratorGreedyQP

/-- Closed-form scalar optimal control input $u^*(x)$ for the double integrator `CLF-CBF-R-QP`
with $Q = \mathrm{diag}(1, 0, 0)$, $c = [0, -1, 0]^\top$, and
$\varepsilon_{\mathrm{cbf}} = 1/10$. -/
noncomputable def diGreedyU (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a : ℝ := x 0 + 2 * x 1
  let b : ℝ := 2 * x 1 + 1
  let r : ℝ := (1 / 10 : ℝ) - bCbf diDrift diBarrier id x
  if r ≤ -a * b then -a else r / b

theorem diGreedyU_def (x : EuclideanSpace ℝ (Fin 2)) :
    diGreedyU x =
      let a : ℝ := x 0 + 2 * x 1
      let b : ℝ := 2 * x 1 + 1
      let r : ℝ := (1 / 10 : ℝ) - bCbf diDrift diBarrier id x
      if r ≤ -a * b then -a else r / b := rfl

/-- Closed-form vector optimal control law $u^*(x) \in \mathbb{R}^1$ for the double integrator. -/
noncomputable def diGreedyControl (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  fun _ ↦ diGreedyU x

theorem diGreedyControl_def (x : EuclideanSpace ℝ (Fin 2)) :
    diGreedyControl x = fun _ ↦ diGreedyU x := rfl

/-- Optimal first slack variable $\rho_1^*(x) = b_{\mathrm{clf}}(x) - L_g V(x) u^*(x)$. -/
noncomputable def diGreedySlack₁ (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bClf diDrift diLyap id x - (x 0 + 2 * x 1) * diGreedyU x

theorem diGreedySlack₁_def (x : EuclideanSpace ℝ (Fin 2)) :
    diGreedySlack₁ x = bClf diDrift diLyap id x - (x 0 + 2 * x 1) * diGreedyU x := rfl

@[simp, grind =]
theorem diGreedySlack₁_apply (x : EuclideanSpace ℝ (Fin 2)) :
    diGreedySlack₁ x = bClf diDrift diLyap id x - (x 0 + 2 * x 1) * diGreedyU x := rfl

private lemma diDomain_active_denom_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diDomain) :
    let a : ℝ := x 0 + 2 * x 1
    let b : ℝ := 2 * x 1 + 1
    let r : ℝ := (1 / 10 : ℝ) - bCbf diDrift diBarrier id x
    ¬ r ≤ -a * b → (1 / 10 : ℝ) ≤ |b| := by
  intro a b r hnot
  push Not at hnot
  by_contra hlt
  push Not at hlt
  obtain ⟨hx0_abs, hx1_abs⟩ := diDomain_coord_abs hx
  have hx0_le : x 0 ≤ -(1 / 2 : ℝ) := Or.resolve_left (mem_diDomain_iff.mp hx).2 (not_le.mpr hlt)
  have hb_bounds : -(1 / 10 : ℝ) < b ∧ b < 1 / 10 := abs_lt.mp hlt
  have hx1_lt : x 1 < -(9 / 20 : ℝ) := by dsimp only [b] at hb_bounds; linarith
  have hid : r + a * b = (11 / 25 : ℝ) - (x 0 + x 1 - 1 / 2) ^ 2 + (a - 1 / 2) * b := by
    dsimp only [a, b, r]
    rw [bCbf_apply, lieDeriv_diBarrier, id_eq, diBarrier_apply]
    ring
  have hsum_lt : x 0 + x 1 - 1 / 2 < -(29 / 20 : ℝ) := by linarith
  have hsq_gt : (841 / 400 : ℝ) < (x 0 + x 1 - 1 / 2) ^ 2 := by nlinarith
  obtain ⟨h0l, h0u⟩ := abs_le.mp hx0_abs
  obtain ⟨h1l, h1u⟩ := abs_le.mp hx1_abs
  have ha_abs : |a - 1 / 2| ≤ 31 / 2 := abs_le.mpr ⟨by dsimp only [a]; linarith,
    by dsimp only [a]; linarith⟩
  have hab_le : |(a - 1 / 2) * b| ≤ 31 / 20 := by
    rw [abs_mul]
    exact (mul_le_mul ha_abs hlt.le (abs_nonneg b) (by norm_num)).trans (by norm_num)
  linarith [(le_abs_self _).trans hab_le]

/-- Global primal optimality of `[diGreedyControl x, diGreedySlack₁ x, 1 / 10]` for the double
integrator `CLF-CBF-R-QP` at every state `x ∈ Papers.«arxiv-2302.12435».diDomain`. -/
theorem isQPPrimalOpt_diGreedyQP {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diDomain) :
    Optimization.IsQPPrimalOpt
      (greedyBlockQ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (greedyBlockC (m := 1) 1 0)
      (greedyQPMat diInput diLyap diBarrier x)
      (greedyQPRhs diDrift diLyap diBarrier id id (1 / 10) x)
      (Sum.elim (diGreedyControl x) ![diGreedySlack₁ x, 1 / 10]) := by
  let a : ℝ := x 0 + 2 * x 1
  let b : ℝ := 2 * x 1 + 1
  let r : ℝ := (1 / 10 : ℝ) - bCbf diDrift diBarrier id x
  have hfeas_iff : ∀ u : ℝ,
      (1 / 10 : ℝ) ≤ b * u + bCbf diDrift diBarrier id x ↔ r ≤ b * u := fun u ↦ by
    dsimp only [r]; constructor <;> intro h <;> linarith
  have hopt_u : ∀ u : ℝ, r ≤ b * u →
      (1 / 2 : ℝ) * (diGreedyU x) ^ 2 + a * diGreedyU x ≤ (1 / 2 : ℝ) * u ^ 2 + a * u := by
    intro u hu
    rw [diGreedyU_def]; dsimp only
    split_ifs with hle
    · nlinarith [sq_nonneg (u + a)]
    · have hb_abs : (1 / 10 : ℝ) ≤ |b| := diDomain_active_denom_ge hx hle
      have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb0, abs_zero] at hb_abs; norm_num at hb_abs
      have hpos : 0 < r + a * b := by dsimp only [a, b, r] at hle ⊢; linarith
      have hdiv_nonneg : 0 ≤ (r + a * b) / b ^ 2 * (b * u - r) :=
        mul_nonneg (div_nonneg hpos.le (sq_nonneg b)) (by linarith)
      have hsq : 0 ≤ (1 / 2 : ℝ) * (u - r / b) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have hid : (1 / 2 : ℝ) * u ^ 2 + a * u - ((1 / 2 : ℝ) * (r / b) ^ 2 + a * (r / b)) =
          (1 / 2 : ℝ) * (u - r / b) ^ 2 + (r + a * b) / b ^ 2 * (b * u - r) := by
        field_simp; ring
      linarith
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [isQPFeasible_greedyQP_iff]
    simp only [Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, lieDerivVec_diLyap, lieDerivVec_diBarrier, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, diGreedyControl_def,
      diGreedySlack₁]
    refine ⟨le_of_eq (by ring), ?_, le_rfl⟩
    have hbu : r ≤ b * diGreedyU x := by
      rw [diGreedyU_def]; dsimp only
      split_ifs with hle
      · dsimp only [a, b, r] at hle ⊢; linarith
      · have hb_abs : (1 / 10 : ℝ) ≤ |b| := diDomain_active_denom_ge hx hle
        have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb0, abs_zero] at hb_abs; norm_num at hb_abs
        rw [mul_div_cancel₀ _ hb_ne]
    have h1 := (hfeas_iff (diGreedyU x)).mpr hbu
    dsimp only [b] at h1
    linarith
  · obtain ⟨h1, h2, h3⟩ :=
      (isQPFeasible_greedyQP_iff diDrift diInput diLyap diBarrier id id (1 / 10) x v).mp hv
    rw [lieDerivVec_diLyap] at h1; rw [lieDerivVec_diBarrier] at h2
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton] at h1 h2
    let u : ℝ := (v ∘ Sum.inl) 0
    have hquad := hopt_u u ((hfeas_iff u).mp (by dsimp only [b, u]; linarith))
    rw [qpObj_greedyBlock_eq, qpObj_greedyBlock_eq]
    simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Sum.elim_comp_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, diGreedyControl_def, diGreedySlack₁, one_mul, zero_mul, sub_zero]
    change (1 / 2 : ℝ) * (diGreedyU x * diGreedyU x) -
        (bClf diDrift diLyap id x - a * diGreedyU x) ≤
      (1 / 2 : ℝ) * (u * u) - v (Sum.inr 0)
    linarith

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun z hz ↦ ?_⟩
  have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by ext i; fin_cases i; exact h0)
  simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton, star_trivial]
  exact mul_self_pos.mpr hz0

/-- Uniqueness of the optimal control input `diGreedyControl x` across all primal minimizers of the
double integrator `CLF-CBF-R-QP` at `x ∈ Papers.«arxiv-2302.12435».diDomain`. -/
theorem control_eq_diGreedyControl {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diDomain)
    {v : Fin 1 ⊕ Fin 2 → ℝ}
    (hv : Optimization.IsQPPrimalOpt
      (greedyBlockQ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (greedyBlockC (m := 1) 1 0)
      (greedyQPMat diInput diLyap diBarrier x)
      (greedyQPRhs diDrift diLyap diBarrier id id (1 / 10) x) v) :
    v ∘ Sum.inl = diGreedyControl x := by
  have heq := control_eq_of_isQPPrimalOpt_greedyQP
    posDef_one_fin1 zero_le_one le_rfl hv (isQPPrimalOpt_diGreedyQP hx)
  simpa only [Sum.elim_comp_inl] using heq

/-- Uniform bound `|diGreedyU x| ≤ 1200` across the entire operating domain
`Papers.«arxiv-2302.12435».diDomain`. -/
theorem abs_diGreedyU_le_on_diDomain {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diDomain) :
    |diGreedyU x| ≤ 1200 := by
  obtain ⟨hx0_abs, hx1_abs⟩ := diDomain_coord_abs hx
  obtain ⟨h0l, h0u⟩ := abs_le.mp hx0_abs
  obtain ⟨h1l, h1u⟩ := abs_le.mp hx1_abs
  rw [diGreedyU_def]; dsimp only
  split_ifs with hle
  · rw [abs_neg, abs_le]; constructor <;> linarith
  · have hb_abs : (1 / 10 : ℝ) ≤ |2 * x 1 + 1| := diDomain_active_denom_ge hx hle
    have hr_abs : |(1 / 10 : ℝ) - bCbf diDrift diBarrier id x| ≤ 120 := by
      rw [bCbf_apply, lieDeriv_diBarrier, id_eq, diBarrier_apply]
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1 - 1)]
    rw [abs_div]
    exact (div_le_div₀ (by norm_num) hr_abs (by norm_num) hb_abs).trans (by norm_num)

/-- Constructive `Papers.«arxiv-2302.12435».EventTriggerLipschitzBounds` instance on
`Papers.«arxiv-2302.12435».diDomain` for any sequence of greedy controls
`uSeq k = diGreedyControl (xSeq k)` generated at states
`xSeq k ∈ Papers.«arxiv-2302.12435».diDomain`. -/
noncomputable def diEventTriggerLipschitzBounds (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
    (hxSeq : ∀ k : ℕ, xSeq k ∈ diDomain) :
    EventTriggerLipschitzBounds diDrift diInput diLyap diBarrier id diDomain
      (fun k ↦ diGreedyControl (xSeq k)) where
  velBound := 1205
  velBound_pos := by norm_num
  vel_le := fun k z hz ↦ by
    have hz1_abs : |z 1| ≤ 5 := (diDomain_coord_abs hz).2
    have hu_abs : |diGreedyU (xSeq k)| ≤ 1200 := abs_diGreedyU_le_on_diDomain (hxSeq k)
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [ODE.controlAffineField_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diDrift_apply_zero,
      diDrift_apply_one, diInput_apply_zero, diInput_apply_one, diGreedyControl_def, mul_zero,
      add_zero, zero_add, mul_one, Real.norm_eq_abs, sq_abs]
    have hz1_sq : (z 1) ^ 2 ≤ 5 ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z 1)]) hz1_abs
    have hu_sq : (diGreedyU (xSeq k)) ^ 2 ≤ 1200 ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (diGreedyU (xSeq k))]) hu_abs
    exact (Real.sqrt_le_sqrt (by linarith : (z 1) ^ 2 + (diGreedyU (xSeq k)) ^ 2 ≤ 1205 ^ 2)).trans
      (Real.sqrt_sq (by norm_num)).le
  lipClf := 3630
  lipClf_pos := by norm_num
  lipschitz_clfMargin := fun k ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
    obtain ⟨_, hy1⟩ := diDomain_coord_abs hy
    obtain ⟨hz0, hz1⟩ := diDomain_coord_abs hz
    have hu : |diGreedyU (xSeq k)| ≤ 1200 := abs_diGreedyU_le_on_diDomain (hxSeq k)
    have hd0 : |y 0 - z 0| ≤ dist y z := by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le y z 0
    have hd1 : |y 1 - z 1| ≤ dist y z := by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le y z 1
    rw [Real.dist_eq]
    simp only [clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap, diGreedyControl_def,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      NNReal.coe_ofNat]
    let uk := diGreedyU (xSeq k)
    have hfac : -(2 * y 0 * y 1 + (y 1) ^ 2) - (y 0 + 2 * y 1) * uk -
        (-(2 * z 0 * z 1 + (z 1) ^ 2) - (z 0 + 2 * z 1) * uk) =
        (-2 * y 1 - uk) * (y 0 - z 0) + (-2 * z 0 - (y 1 + z 1) - 2 * uk) * (y 1 - z 1) := by
      ring
    rw [hfac]
    have hc1 : |-2 * y 1 - uk| ≤ 1210 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hy1).2, (abs_le.mp hu).2],
       by linarith [(abs_le.mp hy1).1, (abs_le.mp hu).1]⟩
    have hc2 : |-2 * z 0 - (y 1 + z 1) - 2 * uk| ≤ 2420 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hz0).2, (abs_le.mp hy1).2, (abs_le.mp hz1).2, (abs_le.mp hu).2],
       by linarith [(abs_le.mp hz0).1, (abs_le.mp hy1).1, (abs_le.mp hz1).1, (abs_le.mp hu).1]⟩
    calc
      |(-2 * y 1 - uk) * (y 0 - z 0) + (-2 * z 0 - (y 1 + z 1) - 2 * uk) * (y 1 - z 1)|
          ≤ |(-2 * y 1 - uk) * (y 0 - z 0)| +
              |(-2 * z 0 - (y 1 + z 1) - 2 * uk) * (y 1 - z 1)| := abs_add_le _ _
      _ = |-2 * y 1 - uk| * |y 0 - z 0| +
              |-2 * z 0 - (y 1 + z 1) - 2 * uk| * |y 1 - z 1| := by rw [abs_mul, abs_mul]
      _ ≤ 1210 * dist y z + 2420 * dist y z := by gcongr
      _ = 3630 * dist y z := by ring
  lipCbf := 2441
  lipCbf_pos := by norm_num
  lipschitz_cbfMargin := fun k ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
    obtain ⟨hy0, hy1⟩ := diDomain_coord_abs hy
    obtain ⟨hz0, hz1⟩ := diDomain_coord_abs hz
    have hu : |diGreedyU (xSeq k)| ≤ 1200 := abs_diGreedyU_le_on_diDomain (hxSeq k)
    have hd0 : |y 0 - z 0| ≤ dist y z := by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le y z 0
    have hd1 : |y 1 - z 1| ≤ dist y z := by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le y z 1
    rw [Real.dist_eq]
    simp only [cbfMargin_apply, bCbf_apply, lieDeriv_diBarrier, lieDerivVec_diBarrier,
      diGreedyControl_def, diBarrier_apply, id_eq, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, NNReal.coe_ofNat]
    let uk := diGreedyU (xSeq k)
    have hfac : ((2 * y 1 + 1) * uk + (2 * (y 0 - 1 / 2) * y 1 +
          ((y 0 - 1 / 2) ^ 2 + (y 1 + 1 / 2) ^ 2 - (3 / 10) ^ 2))) -
        ((2 * z 1 + 1) * uk + (2 * (z 0 - 1 / 2) * z 1 +
          ((z 0 - 1 / 2) ^ 2 + (z 1 + 1 / 2) ^ 2 - (3 / 10) ^ 2))) =
        (2 * y 1 + y 0 + z 0 - 1) * (y 0 - z 0) +
          (2 * uk + 2 * z 0 + y 1 + z 1) * (y 1 - z 1) := by ring
    rw [hfac]
    have hc1 : |2 * y 1 + y 0 + z 0 - 1| ≤ 21 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hy0).1, (abs_le.mp hz0).1, (abs_le.mp hy1).1],
       by linarith [(abs_le.mp hy0).2, (abs_le.mp hz0).2, (abs_le.mp hy1).2]⟩
    have hc2 : |2 * uk + 2 * z 0 + y 1 + z 1| ≤ 2420 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hz0).1, (abs_le.mp hy1).1, (abs_le.mp hz1).1, (abs_le.mp hu).1],
       by linarith [(abs_le.mp hz0).2, (abs_le.mp hy1).2, (abs_le.mp hz1).2, (abs_le.mp hu).2]⟩
    calc
      |(2 * y 1 + y 0 + z 0 - 1) * (y 0 - z 0) + (2 * uk + 2 * z 0 + y 1 + z 1) * (y 1 - z 1)|
          ≤ |(2 * y 1 + y 0 + z 0 - 1) * (y 0 - z 0)| +
              |(2 * uk + 2 * z 0 + y 1 + z 1) * (y 1 - z 1)| := abs_add_le _ _
      _ = |2 * y 1 + y 0 + z 0 - 1| * |y 0 - z 0| +
              |2 * uk + 2 * z 0 + y 1 + z 1| * |y 1 - z 1| := by rw [abs_mul, abs_mul]
      _ ≤ 21 * dist y z + 2420 * dist y z := by gcongr
      _ = 2441 * dist y z := by ring

end DoubleIntegratorGreedyQP

/-! ## 3. Initial-State Evaluations, LQR/ARE Identity, and State-Feedback Comparison -/

section DoubleIntegratorBenchmarks

/-- Baseline unconstrained linear state-feedback controller `u_SF(x) = K x = -0.5 x₁ - x₂`. -/
noncomputable def diStateFeedback (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  fun _ ↦ -(1 / 2 : ℝ) * x 0 - x 1

theorem diStateFeedback_def (x : EuclideanSpace ℝ (Fin 2)) :
    diStateFeedback x = fun _ ↦ -(1 / 2 : ℝ) * x 0 - x 1 := rfl

@[simp, grind =]
theorem diStateFeedback_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    diStateFeedback x j = -(1 / 2 : ℝ) * x 0 - x 1 := rfl

/-- Verification of the Section 5 continuous-time algebraic Riccati equation
`Aᵀ P + P A - P B R⁻¹ Bᵀ P + Q_lqr = 0` (`R = 1`), LQR feedback gain `K = -Bᵀ P = [-0.5, -1]`,
and quadratic Lyapunov form `xᵀ P x = diLyap x` (Section 5). -/
theorem doubleIntegrator_are_identity :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let Q_lqr : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, -(1 / 2); -(1 / 2), 0]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    let K : Matrix (Fin 1) (Fin 2) ℝ := !![-(1 / 2), -1]
    Aᵀ * P + P * A - P * B * (Bᵀ * P) + Q_lqr = 0 ∧
    -Bᵀ * P = K ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), (fun i ↦ x i) ⬝ᵥ (P *ᵥ fun i ↦ x i) = diLyap x) := by
  intro A B Q_lqr P K
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Q_lqr, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
      norm_num
  · ext i j
    fin_cases i
    fin_cases j <;> simp [B, P, K, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [P, diLyap_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

/-- Exact benchmark evaluations at initial state `x₀ = (1, 1)`: safe-set membership, `V(1, 1) = 3`,
`h(1, 1) = 2.41`, `u*(1, 1) = -331 / 300`, `p₀(1, 1) = 0.31`, `q₀(1, 1) = 0.1`, and
`u_SF(1, 1) = -1.5`. -/
theorem doubleIntegrator_init_one_one :
    let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 1
    x₀ ∈ safeSet diBarrier diDomain ∧
    diLyap x₀ = 3 ∧
    diBarrier x₀ = 241 / 100 ∧
    diGreedyU x₀ = -(331 / 300) ∧
    clfMargin diDrift diInput diLyap (diGreedyControl x₀) x₀ = 31 / 100 ∧
    cbfMargin diDrift diInput diBarrier id (diGreedyControl x₀) x₀ = 1 / 10 ∧
    diStateFeedback x₀ 0 = -(3 / 2) := by
  intro x₀
  have hu : diGreedyU x₀ = -(331 / 300) := by
    rw [diGreedyU_def, bCbf_apply, lieDeriv_diBarrier, id_eq, diBarrier_apply]
    simp only [x₀, vec2_apply_zero, vec2_apply_one]; split_ifs <;> norm_num
  refine ⟨⟨⟨?_, Or.inl (by simp [x₀]; norm_num)⟩, by simp [x₀, diBarrier_apply]; norm_num⟩,
    by simp [x₀, diLyap_apply]; norm_num, by simp [x₀, diBarrier_apply]; norm_num, hu, ?_, ?_,
    by simp [x₀]; norm_num⟩
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.sqrt_le_sqrt (by simp [x₀]; norm_num : _ ≤ (5 : ℝ) ^ 2)).trans
      (Real.sqrt_sq (by norm_num)).le
  · rw [clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap, diGreedyControl_def, hu]
    simp [x₀, dotProduct]; norm_num
  · rw [cbfMargin_apply, bCbf_apply, lieDeriv_diBarrier, lieDerivVec_diBarrier, id_eq,
      diBarrier_apply, diGreedyControl_def, hu]
    simp [x₀, dotProduct]; norm_num

/-- Exact benchmark evaluations at initial state `x₀ = (2, 1)`: safe-set membership, `V(2, 1) = 7`,
`h(2, 1) = 4.41`, `u*(2, 1) = -731 / 300`, `p₀(2, 1) = 356 / 75`, `q₀(2, 1) = 0.1`,
`u_SF(2, 1) = -2`, `p_SF(2, 1) = 3` (so `V̇_SF(2, 1) = -3`), and `q_SF(2, 1) = 1.41`. -/
theorem doubleIntegrator_init_two_one :
    let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 2 1
    x₀ ∈ safeSet diBarrier diDomain ∧
    diLyap x₀ = 7 ∧
    diBarrier x₀ = 441 / 100 ∧
    diGreedyU x₀ = -(731 / 300) ∧
    clfMargin diDrift diInput diLyap (diGreedyControl x₀) x₀ = 356 / 75 ∧
    cbfMargin diDrift diInput diBarrier id (diGreedyControl x₀) x₀ = 1 / 10 ∧
    diStateFeedback x₀ 0 = -2 ∧
    clfMargin diDrift diInput diLyap (diStateFeedback x₀) x₀ = 3 ∧
    cbfMargin diDrift diInput diBarrier id (diStateFeedback x₀) x₀ = 141 / 100 := by
  intro x₀
  have hu : diGreedyU x₀ = -(731 / 300) := by
    rw [diGreedyU_def, bCbf_apply, lieDeriv_diBarrier, id_eq, diBarrier_apply]
    simp only [x₀, vec2_apply_zero, vec2_apply_one]; split_ifs <;> norm_num
  refine ⟨⟨⟨?_, Or.inl (by simp [x₀]; norm_num)⟩, by simp [x₀, diBarrier_apply]; norm_num⟩,
    by simp [x₀, diLyap_apply]; norm_num, by simp [x₀, diBarrier_apply]; norm_num, hu, ?_, ?_,
    by simp [x₀]; norm_num, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.sqrt_le_sqrt (by simp [x₀]; norm_num : _ ≤ (5 : ℝ) ^ 2)).trans
      (Real.sqrt_sq (by norm_num)).le
  · rw [clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap, diGreedyControl_def, hu]
    simp [x₀, dotProduct]; norm_num
  · rw [cbfMargin_apply, bCbf_apply, lieDeriv_diBarrier, lieDerivVec_diBarrier, id_eq,
      diBarrier_apply, diGreedyControl_def, hu]
    simp [x₀, dotProduct]; norm_num
  · rw [clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap]
    simp [x₀, dotProduct]; norm_num
  · rw [cbfMargin_apply, bCbf_apply, lieDeriv_diBarrier, lieDerivVec_diBarrier, id_eq,
      diBarrier_apply]
    simp [x₀, dotProduct]; norm_num

private noncomputable def diStateFeedbackTraj (A B t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.exp (-t / 2) * (A * Real.cos (t / 2) + B * Real.sin (t / 2)))
    (Real.exp (-t / 2) * (((B - A) / 2) * Real.cos (t / 2) - ((A + B) / 2) * Real.sin (t / 2)))

private lemma hasDerivAt_diStateFeedbackTraj (A B t : ℝ) :
    HasDerivAt (diStateFeedbackTraj A B)
      (ODE.controlAffineField diDrift diInput
        (diStateFeedback (diStateFeedbackTraj A B t)) (diStateFeedbackTraj A B t)) t := by
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id' t).div_const 2
  have hexp :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (Real.exp (-t / 2) * (-(1 / 2 : ℝ))) t := by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t := by
      convert (hasDerivAt_id' t).neg.div_const 2 using 1; ring
    exact hneg.exp
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t := hhalf.cos
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := hhalf.sin
  have h1 :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2) * (A * Real.cos (s / 2) + B * Real.sin (s / 2)))
        (Real.exp (-t / 2) * (((B - A) / 2) * Real.cos (t / 2) -
          ((A + B) / 2) * Real.sin (t / 2))) t := by
    convert hexp.mul ((hcos.const_mul A).add (hsin.const_mul B)) using 1
    simp only [Pi.add_apply]; ring
  have h2 : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-s / 2) *
        (((B - A) / 2) * Real.cos (s / 2) - ((A + B) / 2) * Real.sin (s / 2)))
      (-(1 / 2 : ℝ) * (Real.exp (-t / 2) * (A * Real.cos (t / 2) + B * Real.sin (t / 2))) -
        Real.exp (-t / 2) * (((B - A) / 2) * Real.cos (t / 2) -
          ((A + B) / 2) * Real.sin (t / 2))) t := by
    convert hexp.mul ((hcos.const_mul ((B - A) / 2)).sub (hsin.const_mul ((A + B) / 2))) using 1
    simp only [Pi.sub_apply]; ring
  have hfn : diStateFeedbackTraj A B = fun s ↦
      vec2 (Real.exp (-s / 2) * (A * Real.cos (s / 2) + B * Real.sin (s / 2)))
        (Real.exp (-s / 2) * (((B - A) / 2) * Real.cos (s / 2) -
          ((A + B) / 2) * Real.sin (s / 2))) := rfl
  rw [hfn]
  convert hasDerivAt_vec2 h1 h2 using 1
  ext i; fin_cases i <;> simp

private lemma le_exp_neg_half (n : ℕ) (u : ℝ) {a t : ℝ} (htu : t ≤ u)
    (h1u : 0 ≤ 1 - u / (2 * n)) (hpow : a ≤ (1 - u / (2 * n)) ^ n) (hn : n ≠ 0) :
    a ≤ Real.exp (-t / 2) := by
  have h1 : 1 - u / (2 * n) ≤ Real.exp (-t / (2 * n)) := by
    have h := Real.add_one_le_exp (-t / (2 * n))
    have hdiv : -u / (2 * (n : ℝ)) ≤ -t / (2 * (n : ℝ)) := by gcongr
    rw [sub_eq_add_neg, ← neg_div]; linarith
  calc
    a ≤ (1 - u / (2 * n)) ^ n := hpow
    _ ≤ (Real.exp (-t / (2 * n))) ^ n := pow_le_pow_left₀ h1u h1 n
    _ = Real.exp ((n : ℝ) * (-t / (2 * (n : ℝ)))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-t / 2) := by congr 1; field_simp

private lemma exp_neg_half_le (n : ℕ) (l : ℝ) {b t : ℝ} (hb0 : 0 < b) (hl0 : 0 ≤ l) (hlt : l ≤ t)
    (hpow : b⁻¹ ≤ (1 + l / (2 * n)) ^ n) (hn : n ≠ 0) :
    Real.exp (-t / 2) ≤ b := by
  have h1 : 1 + l / (2 * n) ≤ Real.exp (t / (2 * n)) := by
    have h := Real.add_one_le_exp (t / (2 * n))
    have hdiv : l / (2 * (n : ℝ)) ≤ t / (2 * (n : ℝ)) := by gcongr
    linarith
  have hexp : b⁻¹ ≤ Real.exp (t / 2) := by
    calc
      b⁻¹ ≤ (1 + l / (2 * n)) ^ n := hpow
      _ ≤ (Real.exp (t / (2 * n))) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) * (t / (2 * (n : ℝ)))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (t / 2) := by congr 1; field_simp
  have hinv := inv_anti₀ (by positivity) hexp
  rwa [inv_inv, ← Real.exp_neg, ← neg_div] at hinv

/-- Closed-loop verification of the unconstrained `SF` controller (`u_SF = -0.5 x₁ - x₂`):
starting from either `(1, 1)` or `(2, 1)` in the safe set, the exact closed-loop `SF` trajectory
enters the unsafe region `h(x) < 0` (at `t = π` from `(1, 1)` and at `t = π + 1/3` from
`(2, 1)`). -/
theorem doubleIntegrator_stateFeedback_and_unsafe :
    (∃ x₁ : ℝ → EuclideanSpace ℝ (Fin 2),
      x₁ 0 = vec2 1 1 ∧
      (∀ t : ℝ, HasDerivAt x₁ (ODE.controlAffineField diDrift diInput
        (diStateFeedback (x₁ t)) (x₁ t)) t) ∧
      diBarrier (x₁ Real.pi) < 0) ∧
    (∃ x₂ : ℝ → EuclideanSpace ℝ (Fin 2),
      x₂ 0 = vec2 2 1 ∧
      (∀ t : ℝ, HasDerivAt x₂ (ODE.controlAffineField diDrift diInput
        (diStateFeedback (x₂ t)) (x₂ t)) t) ∧
      diBarrier (x₂ (Real.pi + 1 / 3)) < 0) := by
  refine ⟨⟨diStateFeedbackTraj 1 3, ?_, hasDerivAt_diStateFeedbackTraj 1 3, ?_⟩,
    ⟨diStateFeedbackTraj 2 4, ?_, hasDerivAt_diStateFeedbackTraj 2 4, ?_⟩⟩
  · ext i; fin_cases i <;> simp [diStateFeedbackTraj]; norm_num
  · have hexp_pos : (1 / 6 : ℝ) ≤ Real.exp (-Real.pi / 2) :=
      le_exp_neg_half 16 3.15 Real.pi_lt_d2.le (by norm_num) (by norm_num) (by decide)
    have hexp_hi : Real.exp (-Real.pi / 2) ≤ 1 / 4 :=
      exp_neg_half_le 16 3 (by norm_num) (by norm_num) Real.pi_gt_three.le (by norm_num) (by decide)
    let r : ℝ := Real.exp (-Real.pi / 2)
    have hr_sq : (r - 5 / 26) ^ 2 ≤ (3 / 52) ^ 2 :=
      sq_le_sq' (by dsimp only [r]; linarith) (by dsimp only [r]; linarith)
    rw [diBarrier_apply]
    simp only [diStateFeedbackTraj, vec2_apply_zero, vec2_apply_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_zero, mul_one, zero_add]
    change (r * 3 - 1 / 2) ^ 2 + (r * (0 - (1 + 3) / 2) + 1 / 2) ^ 2 - (3 / 10 : ℝ) ^ 2 < 0
    have hid : (r * 3 - 1 / 2) ^ 2 + (r * (0 - (1 + 3) / 2) + 1 / 2) ^ 2 - (3 / 10 : ℝ) ^ 2 =
        13 * (r - 5 / 26) ^ 2 - 23 / 325 := by ring
    rw [hid]; linarith
  · ext i; fin_cases i <;> simp [diStateFeedbackTraj]; norm_num
  · have harg : (Real.pi + 1 / 3) / 2 = Real.pi / 2 + 1 / 6 := by ring
    have hcos_eq : Real.cos ((Real.pi + 1 / 3) / 2) = -Real.sin (1 / 6) := by
      rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hsin_eq : Real.sin ((Real.pi + 1 / 3) / 2) = Real.cos (1 / 6) := by
      rw [harg, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hsin_hi : Real.sin (1 / 6) ≤ 1 / 6 := Real.sin_le (by norm_num)
    have hsin_lo : (215 / 1296 : ℝ) ≤ Real.sin (1 / 6) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 6); linarith
    have hcos_lo : (71 / 72 : ℝ) ≤ Real.cos (1 / 6) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := (1 / 6 : ℝ)); linarith
    have hcos_hi : Real.cos (1 / 6) ≤ 1 := Real.cos_le_one (1 / 6)
    have hexp_lo : (1 / 6 : ℝ) ≤ Real.exp (-(Real.pi + 1 / 3) / 2) :=
      le_exp_neg_half 32 (3.15 + 1 / 3) (by linarith [Real.pi_lt_d2])
        (by norm_num) (by norm_num) (by decide)
    have hexp_hi : Real.exp (-(Real.pi + 1 / 3) / 2) ≤ 1 / 5 :=
      exp_neg_half_le 32 (3.1415 + 1 / 3) (by norm_num) (by norm_num)
        (by linarith [Real.pi_gt_d4]) (by norm_num) (by decide)
    let r : ℝ := Real.exp (-(Real.pi + 1 / 3) / 2)
    let A₁ : ℝ := 2 * Real.cos ((Real.pi + 1 / 3) / 2) + 4 * Real.sin ((Real.pi + 1 / 3) / 2)
    let A₂ : ℝ := (4 - 2) / 2 * Real.cos ((Real.pi + 1 / 3) / 2) -
      (2 + 4) / 2 * Real.sin ((Real.pi + 1 / 3) / 2)
    have hA₁_lo : (65 / 18 : ℝ) ≤ A₁ := by dsimp only [A₁]; rw [hcos_eq, hsin_eq]; linarith
    have hA₁_hi : A₁ ≤ 2377 / 648 := by dsimp only [A₁]; rw [hcos_eq, hsin_eq]; linarith
    have hA₂_lo : -(19 / 6 : ℝ) ≤ A₂ := by dsimp only [A₂]; rw [hcos_eq, hsin_eq]; linarith
    have hA₂_hi : A₂ ≤ -(4049 / 1296 : ℝ) := by dsimp only [A₂]; rw [hcos_eq, hsin_eq]; linarith
    have hx1_lo : (1 / 2 : ℝ) ≤ r * A₁ :=
      (by norm_num : (1 / 2 : ℝ) ≤ (1 / 6) * (65 / 18)).trans
        (mul_le_mul hexp_lo hA₁_lo (by norm_num) (by linarith))
    have hx1_hi : r * A₁ ≤ 2377 / 3240 :=
      (mul_le_mul hexp_hi hA₁_hi (by linarith) (by norm_num)).trans (by norm_num)
    have hx2_lo : -(19 / 30 : ℝ) ≤ r * A₂ := by
      have h := mul_le_mul hexp_hi (by linarith : -A₂ ≤ 19 / 6) (by linarith) (by norm_num)
      rw [mul_neg] at h; linarith
    have hx2_hi : r * A₂ ≤ -(1 / 2 : ℝ) := by
      have h := mul_le_mul hexp_lo (by linarith : (4049 / 1296 : ℝ) ≤ -A₂)
        (by norm_num) (by linarith)
      rw [mul_neg] at h; linarith
    rw [diBarrier_apply]
    simp only [diStateFeedbackTraj, vec2_apply_zero, vec2_apply_one]
    change (r * A₁ - 1 / 2) ^ 2 + (r * A₂ + 1 / 2) ^ 2 - (3 / 10 : ℝ) ^ 2 < 0
    have hsq1 : (r * A₁ - 1 / 2) ^ 2 ≤ (757 / 3240 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hsq2 : (r * A₂ + 1 / 2) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith

end DoubleIntegratorBenchmarks

end Papers.arxiv_2302_12435
