module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R Sowinski, Jonathan
   Carroll-Nellenback, Robert N Markwick, Jordi Piñero, Marcelo Gleiser, Artemy Kolchinsky,
   Gourab Ghoshal, Adam Frank, "Semantic Information in a model of Resource Gathering Agents",
   arXiv:2304.03286 (v1), https://arxiv.org/abs/2304.03286, DOI:
   https://doi.org/10.1103/PRXLife.1.023003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Ballistic Resource-Gathering Agent Model and Equilibrium Resource Density

This module formalizes the physical parameters, equilibrium resource density and spacing,
critical velocity regime (`eq:vstar`), agent/environment state space and discrete-time step
dynamics (Section II.A and Figure 1), and the continuous density relaxation ODE and $M/M/\infty$
Poisson stationary fluctuation analysis (Appendix A) of
*Semantic Information in a model of Resource Gathering Agents* (`arXiv:2304.03286v1`).

## Main declarations

* `Papers.arxiv_2304_03286.ForagerParams`: physical parameter structure $(r, R, v, \mu, S,
  \epsilon, \gamma, \Gamma, L)$ with positivity and radius ordering $0 < r \le R$.
* `Papers.arxiv_2304_03286.eqResourceDensity`, `Papers.arxiv_2304_03286.eqResourceSpacing`,
  `Papers.arxiv_2304_03286.eqResourceSpacing_sq`: equilibrium resource density
  $n_{\mathrm{eq}} = \Gamma / (\epsilon \gamma)$ and mean spacing
  $\ell_{Re} = \sqrt{\epsilon \gamma / \Gamma}$.
* `Papers.arxiv_2304_03286.lowerCriticalVelocity`,
  `Papers.arxiv_2304_03286.upperCriticalVelocity`,
  `Papers.arxiv_2304_03286.lowerCriticalVelocity_eq_ratio_mul_upperCriticalVelocity`,
  `Papers.arxiv_2304_03286.harvestRatio_fullTank_eq_div_lowerCriticalVelocity`,
  `Papers.arxiv_2304_03286.harvestRatio_singleResource_eq_div_upperCriticalVelocity`: critical
  velocities $v_\star = \frac{\mu \ell_{Re}^2}{2 r S} = \frac{\epsilon}{S} v^\star$ and their
  foraging cross-section interpretations.
* `Papers.arxiv_2304_03286.AgentState`, `Papers.arxiv_2304_03286.ForagerEnv`,
  `Papers.arxiv_2304_03286.agentStep`, `Papers.arxiv_2304_03286.envDegradeProb`,
  `Papers.arxiv_2304_03286.envSpawnProb`: agent state $(s, \tau, \hat{\mathbf{n}}, \mathbf{x})$
  on $[0, L]^2 \subset \mathbb{R}^2$, distance-ordered environment configuration, and five-branch
  step update.
* `Papers.arxiv_2304_03286.resourceDensitySol`,
  `Papers.arxiv_2304_03286.hasDerivAt_resourceDensitySol`,
  `Papers.arxiv_2304_03286.tendsto_resourceDensitySol_atTop`: exact relaxation solution
  $n(t) = n_0 e^{-\gamma t} + n_{\mathrm{eq}}(1 - e^{-\gamma t})$ to
  $\frac{dn}{dt} = \frac{\Gamma}{\epsilon} - \gamma n$.
* `Papers.arxiv_2304_03286.mmInf_detailed_balance`,
  `Papers.arxiv_2304_03286.eqResourceCount_eq`, `Papers.arxiv_2304_03286.densityFluctuation`,
  `Papers.arxiv_2304_03286.tendsto_relDensityFluctuation_atTop`: $M/M/\infty$ Poisson balance
  equation and relative density fluctuation decay $\delta n / n_{\mathrm{eq}} \to 0$ as
  $A \to \infty$.

## Source correspondence

* `main_arxiv.tex`:
  - Table I and Section II.A: `ForagerParams`, `eqResourceDensity`,
    `eqResourceSpacing`, `AgentState`, `ForagerEnv`, `agentStep`, `envDegradeProb`, `envSpawnProb`.
  - Equation (1): `lowerCriticalVelocity`, `upperCriticalVelocity`,
    `lowerCriticalVelocity_eq_ratio_mul_upperCriticalVelocity`,
    `harvestRatio_fullTank_eq_div_lowerCriticalVelocity`,
    `harvestRatio_singleResource_eq_div_upperCriticalVelocity`.
  - Appendix A (`\label{sec:erd}`, Equations (9)--(11)): `resourceDensitySol`,
    `hasDerivAt_resourceDensitySol`, `tendsto_resourceDensitySol_atTop`, `mmInf_detailed_balance`,
    `eqResourceCount_eq`, `densityFluctuation`, `tendsto_relDensityFluctuation_atTop`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for a fuel-rate prose factor note in
Section III).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2304_03286

/-- Physical parameters of the ballistic foraging agent and replenishing environment
(Table I and Section II.A). -/
@[ext]
structure ForagerParams where
  /-- Collection radius `r`. -/
  r : ℝ
  /-- Sensor detection radius `R`. -/
  R : ℝ
  /-- Constant agent speed `v`. -/
  v : ℝ
  /-- Metabolic fuel consumption rate `μ`. -/
  μ : ℝ
  /-- Maximum stored fuel supply `S`. -/
  S : ℝ
  /-- Energy content `ε` of a single resource unit. -/
  ε : ℝ
  /-- Resource decay rate `γ`. -/
  γ : ℝ
  /-- Environmental energy influx per unit area `Γ`. -/
  Γ : ℝ
  /-- Side length `L` of the square arena `[0, L]²`. -/
  L : ℝ
  /-- Strict positivity of collection radius `r`. -/
  hr_pos : 0 < r
  /-- Collection radius does not exceed detection radius (`r ≤ R`). -/
  hr_le_R : r ≤ R
  /-- Strict positivity of speed `v`. -/
  hv_pos : 0 < v
  /-- Strict positivity of metabolic rate `μ`. -/
  hμ_pos : 0 < μ
  /-- Strict positivity of maximum stored fuel `S`. -/
  hS_pos : 0 < S
  /-- Strict positivity of resource energy `ε`. -/
  hε_pos : 0 < ε
  /-- Strict positivity of decay rate `γ`. -/
  hγ_pos : 0 < γ
  /-- Strict positivity of energy influx `Γ`. -/
  hΓ_pos : 0 < Γ
  /-- Strict positivity of arena side length `L`. -/
  hL_pos : 0 < L

/-- Canonical non-degenerate parameter witness in the intermediate exploration regime
`v⋆ < v < v^⋆`. -/
def canonicalForagerParams : ForagerParams where
  r := 1
  R := 2
  v := 1 / 4
  μ := 1
  S := 4
  ε := 1
  γ := 1
  Γ := 1
  L := 100
  hr_pos := by norm_num
  hr_le_R := by norm_num
  hv_pos := by norm_num
  hμ_pos := by norm_num
  hS_pos := by norm_num
  hε_pos := by norm_num
  hγ_pos := by norm_num
  hΓ_pos := by norm_num
  hL_pos := by norm_num

@[simp] theorem canonicalForagerParams_r : canonicalForagerParams.r = 1 := by
  unfold canonicalForagerParams; rfl
@[simp] theorem canonicalForagerParams_R : canonicalForagerParams.R = 2 := by
  unfold canonicalForagerParams; rfl
@[simp] theorem canonicalForagerParams_v : canonicalForagerParams.v = 1 / 4 := by
  unfold canonicalForagerParams; rfl
@[simp] theorem canonicalForagerParams_μ : canonicalForagerParams.μ = 1 := by
  unfold canonicalForagerParams; rfl
@[simp] theorem canonicalForagerParams_S : canonicalForagerParams.S = 4 := by
  unfold canonicalForagerParams; rfl
@[simp] theorem canonicalForagerParams_ε : canonicalForagerParams.ε = 1 := by
  unfold canonicalForagerParams; rfl
@[simp] theorem canonicalForagerParams_γ : canonicalForagerParams.γ = 1 := by
  unfold canonicalForagerParams; rfl
@[simp] theorem canonicalForagerParams_Γ : canonicalForagerParams.Γ = 1 := by
  unfold canonicalForagerParams; rfl
@[simp] theorem canonicalForagerParams_L : canonicalForagerParams.L = 100 := by
  unfold canonicalForagerParams; rfl

/-- Equilibrium average resource density `n_eq = Γ / (ε * γ)`. -/
def eqResourceDensity (p : ForagerParams) : ℝ :=
  p.Γ / (p.ε * p.γ)

/-- Equilibrium mean inter-resource spacing `ℓ_Re = √(ε * γ / Γ)`. -/
def eqResourceSpacing (p : ForagerParams) : ℝ :=
  Real.sqrt ((p.ε * p.γ) / p.Γ)

/-- Positivity of `eqResourceDensity`. -/
theorem eqResourceDensity_pos (p : ForagerParams) : 0 < eqResourceDensity p := by
  unfold eqResourceDensity
  have hε := p.hε_pos
  have hγ := p.hγ_pos
  have hΓ := p.hΓ_pos
  positivity

/-- Positivity of `eqResourceSpacing`. -/
theorem eqResourceSpacing_pos (p : ForagerParams) : 0 < eqResourceSpacing p := by
  unfold eqResourceSpacing
  have hε := p.hε_pos
  have hγ := p.hγ_pos
  have hΓ := p.hΓ_pos
  exact Real.sqrt_pos.mpr (by positivity)

/-- Square of the equilibrium spacing equals `ε * γ / Γ`. -/
theorem eqResourceSpacing_sq (p : ForagerParams) :
    (eqResourceSpacing p) ^ 2 = (p.ε * p.γ) / p.Γ := by
  unfold eqResourceSpacing
  have hε := p.hε_pos
  have hγ := p.hγ_pos
  have hΓ := p.hΓ_pos
  exact Real.sq_sqrt (by positivity)

/-- Product of equilibrium density and squared spacing equals `1`. -/
theorem eqResourceDensity_mul_spacing_sq (p : ForagerParams) :
    eqResourceDensity p * (eqResourceSpacing p) ^ 2 = 1 := by
  rw [eqResourceSpacing_sq, eqResourceDensity]
  have hε : p.ε ≠ 0 := ne_of_gt p.hε_pos
  have hγ : p.γ ≠ 0 := ne_of_gt p.hγ_pos
  have hΓ : p.Γ ≠ 0 := ne_of_gt p.hΓ_pos
  field_simp

/-- Lower critical velocity `v⋆ = μ * ℓ_Re² / (2 * r * S)` (Equation (1)). -/
def lowerCriticalVelocity (p : ForagerParams) : ℝ :=
  p.μ * (eqResourceSpacing p) ^ 2 / (2 * p.r * p.S)

/-- Definitional unfolding of `lowerCriticalVelocity`. -/
theorem lowerCriticalVelocity_def (p : ForagerParams) :
    lowerCriticalVelocity p = p.μ * (eqResourceSpacing p) ^ 2 / (2 * p.r * p.S) := by
  unfold lowerCriticalVelocity
  rfl

/-- Upper critical velocity `v^⋆ = μ * ℓ_Re² / (2 * r * ε)` (Equation (1)). -/
def upperCriticalVelocity (p : ForagerParams) : ℝ :=
  p.μ * (eqResourceSpacing p) ^ 2 / (2 * p.r * p.ε)

/-- Definitional unfolding of `upperCriticalVelocity`. -/
theorem upperCriticalVelocity_def (p : ForagerParams) :
    upperCriticalVelocity p = p.μ * (eqResourceSpacing p) ^ 2 / (2 * p.r * p.ε) := by
  unfold upperCriticalVelocity
  rfl

/-- Positivity of `lowerCriticalVelocity`. -/
theorem lowerCriticalVelocity_pos (p : ForagerParams) : 0 < lowerCriticalVelocity p := by
  unfold lowerCriticalVelocity
  have hμ := p.hμ_pos
  have hr := p.hr_pos
  have hS := p.hS_pos
  have hℓ := eqResourceSpacing_pos p
  positivity

/-- Positivity of `upperCriticalVelocity`. -/
theorem upperCriticalVelocity_pos (p : ForagerParams) : 0 < upperCriticalVelocity p := by
  unfold upperCriticalVelocity
  have hμ := p.hμ_pos
  have hr := p.hr_pos
  have hε := p.hε_pos
  have hℓ := eqResourceSpacing_pos p
  positivity

/-- Equation (1): `v⋆ = (ε / S) * v^⋆`. -/
theorem lowerCriticalVelocity_eq_ratio_mul_upperCriticalVelocity (p : ForagerParams) :
    lowerCriticalVelocity p = (p.ε / p.S) * upperCriticalVelocity p := by
  unfold lowerCriticalVelocity upperCriticalVelocity
  have hS : p.S ≠ 0 := ne_of_gt p.hS_pos
  have hε : p.ε ≠ 0 := ne_of_gt p.hε_pos
  have hr : p.r ≠ 0 := ne_of_gt p.hr_pos
  field_simp

/-- Expected resource harvest on a full fuel tank `S` equals `v / v⋆`. -/
theorem harvestRatio_fullTank_eq_div_lowerCriticalVelocity (p : ForagerParams) :
    eqResourceDensity p * (2 * p.r * p.v * (p.S / p.μ)) =
      p.v / lowerCriticalVelocity p := by
  unfold lowerCriticalVelocity eqResourceDensity
  rw [eqResourceSpacing_sq]
  have hμ : p.μ ≠ 0 := ne_of_gt p.hμ_pos
  have hr : p.r ≠ 0 := ne_of_gt p.hr_pos
  have hS : p.S ≠ 0 := ne_of_gt p.hS_pos
  have hε : p.ε ≠ 0 := ne_of_gt p.hε_pos
  have hγ : p.γ ≠ 0 := ne_of_gt p.hγ_pos
  have hΓ : p.Γ ≠ 0 := ne_of_gt p.hΓ_pos
  field_simp

/-- Expected resource harvest fueled by a single resource `ε` equals `v / v^⋆`. -/
theorem harvestRatio_singleResource_eq_div_upperCriticalVelocity (p : ForagerParams) :
    eqResourceDensity p * (2 * p.r * p.v * (p.ε / p.μ)) =
      p.v / upperCriticalVelocity p := by
  unfold upperCriticalVelocity eqResourceDensity
  rw [eqResourceSpacing_sq]
  have hμ : p.μ ≠ 0 := ne_of_gt p.hμ_pos
  have hr : p.r ≠ 0 := ne_of_gt p.hr_pos
  have hε : p.ε ≠ 0 := ne_of_gt p.hε_pos
  have hγ : p.γ ≠ 0 := ne_of_gt p.hγ_pos
  have hΓ : p.Γ ≠ 0 := ne_of_gt p.hΓ_pos
  field_simp

/-- State `a = (s, τ, n̂, x)` of the foraging agent in `ℝ²` (Section II.A). -/
@[ext]
structure AgentState where
  /-- Current stored fuel supply `s ∈ [0, S]`. -/
  fuel : ℝ
  /-- Boolean target-lock flag `τ ∈ {false, true}`. -/
  hasTarget : Bool
  /-- Unit heading vector `n̂ ∈ ℝ²`. -/
  heading : EuclideanSpace ℝ (Fin 2)
  /-- Spatial position `x ∈ ℝ²`. -/
  pos : EuclideanSpace ℝ (Fin 2)

/-- Predicate asserting that the agent is alive (`0 < s`). -/
def AgentState.IsAlive (a : AgentState) : Prop :=
  0 < a.fuel

/-- Predicate asserting that the agent's heading is a unit vector (`‖n̂‖ = 1`). -/
def AgentState.IsUnitHeading (a : AgentState) : Prop :=
  ‖a.heading‖ = 1

/-- Environment state `e = {y₁, …, y_N}` represented as a finite list of resource positions
in `ℝ²` (Section II.A). -/
@[ext]
structure ForagerEnv where
  /-- Positions of active resource units in the plane. -/
  resources : List (EuclideanSpace ℝ (Fin 2))

/-- Agent-centric relative displacement `y' = y - x` (Section II.B). -/
def relDisplacement (a : AgentState) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  y - a.pos

/-- Predicate asserting that the environment resource list is ordered by nondecreasing distance
from the agent (`|y_i - x| ≤ |y_j - x|` for `i ≤ j`, Section II.B). -/
def ForagerEnv.OrderedByDist (e : ForagerEnv) (a : AgentState) : Prop :=
  e.resources.Pairwise (fun y₁ y₂ ↦ ‖relDisplacement a y₁‖ ≤ ‖relDisplacement a y₂‖)

/-- Single-step noiseless agent update over time increment `Δt` corresponding to the five-branch
decision flowchart of Figure 1. -/
def agentStep (p : ForagerParams) (Δt : ℝ) (a : AgentState) (e : ForagerEnv) : AgentState :=
  if a.fuel ≤ 0 then
    { a with fuel := 0, hasTarget := false }
  else
    match e.resources with
    | [] =>
      { a with
        fuel := max 0 (a.fuel - p.μ * Δt)
        hasTarget := false
        pos := a.pos + (p.v * Δt) • a.heading }
    | y₁ :: _ =>
      if ‖y₁ - a.pos‖ ≤ p.r then
        { a with
          fuel := min p.S (a.fuel + p.ε)
          hasTarget := false }
      else if a.hasTarget then
        { a with
          fuel := max 0 (a.fuel - p.μ * Δt)
          hasTarget := true
          pos := a.pos + (p.v * Δt) • a.heading }
      else if ‖y₁ - a.pos‖ ≤ p.R then
        let n' := (‖y₁ - a.pos‖)⁻¹ • (y₁ - a.pos)
        { fuel := max 0 (a.fuel - p.μ * Δt)
          hasTarget := true
          heading := n'
          pos := a.pos + (p.v * Δt) • n' }
      else
        { a with
          fuel := max 0 (a.fuel - p.μ * Δt)
          hasTarget := false
          pos := a.pos + (p.v * Δt) • a.heading }

/-- Single-resource degradation probability `γ * Δt` in a time step `Δt` (Figure 1). -/
def envDegradeProb (p : ForagerParams) (Δt : ℝ) : ℝ :=
  p.γ * Δt

/-- Resource spawning probability `(Γ * L² / ε) * Δt` in a time step `Δt` (Figure 1). -/
def envSpawnProb (p : ForagerParams) (Δt : ℝ) : ℝ :=
  (p.Γ * p.L ^ 2 / p.ε) * Δt

/-- Dead agents remain absorbed at `fuel = 0` and `pos = a.pos` under `agentStep`. -/
theorem agentStep_of_dead (p : ForagerParams) (Δt : ℝ) (a : AgentState) (e : ForagerEnv)
    (hdead : a.fuel ≤ 0) :
    agentStep p Δt a e = { a with fuel := 0, hasTarget := false } := by
  simp [agentStep, hdead]

/-- Exact solution to the homogeneous resource density relaxation ODE
`dn/dt = Γ / ε - γ * n` with initial value `n(0) = n₀` (Appendix A, Equation (10)). -/
def resourceDensitySol (n₀ Γ ε γ t : ℝ) : ℝ :=
  n₀ * Real.exp (-γ * t) + (Γ / (ε * γ)) * (1 - Real.exp (-γ * t))

/-- Initial condition `resourceDensitySol n₀ Γ ε γ 0 = n₀`. -/
@[simp]
theorem resourceDensitySol_zero (n₀ Γ ε γ : ℝ) :
    resourceDensitySol n₀ Γ ε γ 0 = n₀ := by
  simp [resourceDensitySol]

/-- `resourceDensitySol` solves `dn/dt = Γ / ε - γ * n(t)` for every `t ∈ ℝ`
(Appendix A, Equation (10)). -/
theorem hasDerivAt_resourceDensitySol (n₀ Γ ε γ t : ℝ) (hγ : γ ≠ 0) :
    HasDerivAt (resourceDensitySol n₀ Γ ε γ) (Γ / ε - γ * resourceDensitySol n₀ Γ ε γ t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ)).exp
  have h1 : HasDerivAt (fun s : ℝ ↦ n₀ * Real.exp (-γ * s))
      (n₀ * (-γ * Real.exp (-γ * t))) t := hd.const_mul n₀
  have h2 : HasDerivAt (fun s : ℝ ↦ (Γ / (ε * γ)) * (1 - Real.exp (-γ * s)))
      ((Γ / (ε * γ)) * -(-γ * Real.exp (-γ * t))) t :=
    (hd.const_sub 1).const_mul (Γ / (ε * γ))
  have hsum : HasDerivAt (resourceDensitySol n₀ Γ ε γ)
      (n₀ * (-γ * Real.exp (-γ * t)) + (Γ / (ε * γ)) * -(-γ * Real.exp (-γ * t))) t := h1.add h2
  convert hsum using 1
  unfold resourceDensitySol
  field_simp
  ring

/-- As `t → ∞` with `γ > 0`, `resourceDensitySol` converges to `n_eq = Γ / (ε * γ)`. -/
theorem tendsto_resourceDensitySol_atTop (n₀ Γ ε γ : ℝ) (hγ : 0 < γ) :
    Tendsto (resourceDensitySol n₀ Γ ε γ) atTop (𝓝 (Γ / (ε * γ))) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦ n₀ * Real.exp (-γ * t) + (Γ / (ε * γ)) * (1 - Real.exp (-γ * t)))
      atTop (𝓝 (n₀ * 0 + (Γ / (ε * γ)) * (1 - 0))) :=
    (tendsto_const_nhds.mul hexp).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp))
  unfold resourceDensitySol
  simpa using hlim

/-- Stationary Poisson mass function `p(N) = r^N * exp(-r) / N!` for `r = Γ * A / (ε * γ)`
(Appendix A, Equation (11)). -/
def stationaryPoissonPMF (r : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-r) * r ^ N / (N.factorial : ℝ)

/-- Detailed balance of the `M/M/∞` birth-death chain with birth rate `Γ * A / ε` and
per-capita death rate `γ` (Appendix A, Equation (11)):
`(Γ * A / ε) * p(N) = γ * (N + 1) * p(N + 1)`. -/
theorem mmInf_detailed_balance (Γ A ε γ : ℝ) (hε : ε ≠ 0) (hγ : γ ≠ 0) (N : ℕ) :
    (Γ * A / ε) * stationaryPoissonPMF (Γ * A / (ε * γ)) N =
      γ * ((N + 1 : ℕ) : ℝ) * stationaryPoissonPMF (Γ * A / (ε * γ)) (N + 1) := by
  unfold stationaryPoissonPMF
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Expected resource count `⟨N⟩ = r` under the Poisson law `Po(r)` (Appendix A). -/
theorem eqResourceCount_eq (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r) = (r : ℝ) := by
  have hp_sum : Summable (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) :=
    (ProbabilityTheory.hasSum_one_poissonMeasure r).summable
  have hf_shift : (fun k : ℕ ↦
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
        ((k + 1 : ℕ) : ℝ)) =
      fun k : ℕ ↦ (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
    ext k
    simp only [smul_eq_mul, pow_succ, Nat.factorial_succ]
    push_cast
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hf_sum : Summable (fun n : ℕ ↦
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • (n : ℝ)) := by
    rw [← summable_nat_add_iff 1, hf_shift]
    exact hp_sum.mul_left (r : ℝ)
  rw [integral_poissonMeasure, hf_sum.tsum_eq_zero_add, hf_shift, tsum_mul_left,
    (ProbabilityTheory.hasSum_one_poissonMeasure r).tsum_eq]
  simp

/-- Number density fluctuation `δn = ℓ_Re⁻¹ * A^(-1/2)` for area `A > 0`
(Appendix A). -/
def densityFluctuation (p : ForagerParams) (A : ℝ) : ℝ :=
  (eqResourceSpacing p)⁻¹ * A ^ (-(1 / 2 : ℝ))

/-- Relative density fluctuation `δn / n_eq = ℓ_Re * A^(-1/2)`. -/
theorem relDensityFluctuation_eq (p : ForagerParams) {A : ℝ} (hA : 0 < A) :
    densityFluctuation p A / eqResourceDensity p =
      eqResourceSpacing p * A ^ (-(1 / 2 : ℝ)) := by
  unfold densityFluctuation eqResourceDensity
  have hℓ_sq := eqResourceSpacing_sq p
  have hℓ_pos := eqResourceSpacing_pos p
  have hℓ_ne : eqResourceSpacing p ≠ 0 := ne_of_gt hℓ_pos
  have hε : p.ε ≠ 0 := ne_of_gt p.hε_pos
  have hγ : p.γ ≠ 0 := ne_of_gt p.hγ_pos
  have hΓ : p.Γ ≠ 0 := ne_of_gt p.hΓ_pos
  have hinv : (eqResourceSpacing p)⁻¹ = eqResourceSpacing p * (p.Γ / (p.ε * p.γ)) := by
    have hsq : eqResourceSpacing p * eqResourceSpacing p = (p.ε * p.γ) / p.Γ := by
      simpa [sq] using hℓ_sq
    calc
      (eqResourceSpacing p)⁻¹
          = (eqResourceSpacing p)⁻¹ * (eqResourceSpacing p * eqResourceSpacing p) *
              (p.Γ / (p.ε * p.γ)) := by
            rw [hsq]
            field_simp
      _ = eqResourceSpacing p * (p.Γ / (p.ε * p.γ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hℓ_ne, one_mul]
  rw [hinv]
  field_simp

/-- As the patch area `A → ∞`, the relative density fluctuation `δn / n_eq → 0`
(Appendix A). -/
theorem tendsto_relDensityFluctuation_atTop (p : ForagerParams) :
    Tendsto (fun A : ℝ ↦ densityFluctuation p A / eqResourceDensity p) atTop (𝓝 0) := by
  have hpow : Tendsto (fun A : ℝ ↦ A ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hmul : Tendsto (fun A : ℝ ↦ eqResourceSpacing p * A ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hpow
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  exact (relDensityFluctuation_eq p hA).symm

end Papers.arxiv_2304_03286
