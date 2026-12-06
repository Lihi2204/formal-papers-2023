module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R Sowinski, Jonathan
   Carroll-Nellenback, Robert N Markwick, Jordi Piñero, Marcelo Gleiser, Artemy Kolchinsky,
   Gourab Ghoshal, Adam Frank, "Semantic Information in a model of Resource Gathering Agents",
   arXiv:2304.03286 (v2), https://arxiv.org/abs/2304.03286, DOI:
   https://doi.org/10.1103/PRXLife.1.023003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ballistic Resource-Gathering Agent Model and Equilibrium Resource Density

This module formalizes the physical parameters, equilibrium resource density and spacing,
critical velocity regime (Equation (1)), agent/environment state space on $[0, L]^2 \subset
\mathbb{R}^2$ and discrete-time step dynamics with reflective boundary conditions (Section II.A,
Figure 1, Appendix B), and the continuous density relaxation ODE and $M/M/\infty$ Poisson
stationary fluctuation analysis (Appendix A, Equations (12)--(16)) of
*Semantic Information in a model of Resource Gathering Agents* (`arXiv:2304.03286v2`).

## Main declarations

* `Papers.arxiv_2304_03286.ForagerParams`: physical parameter structure $(r, R, v, \mu, S,
  \epsilon, \gamma, \Gamma, L)$ with positivity and radius ordering $0 < r \le R$.
* `Papers.arxiv_2304_03286.eqResourceDensity`, `Papers.arxiv_2304_03286.eqResourceSpacing`,
  `Papers.arxiv_2304_03286.eqResourceSpacing_sq`: equilibrium resource density
  $n_{\mathrm{eq}} = \Gamma / (\epsilon \gamma)$ and mean spacing
  $\ell_{Re} = \sqrt{\epsilon \gamma / \Gamma}$ (Equation (15)).
* `Papers.arxiv_2304_03286.lowerCriticalVelocity`,
  `Papers.arxiv_2304_03286.upperCriticalVelocity`,
  `Papers.arxiv_2304_03286.lowerCriticalVelocity_eq_ratio_mul_upperCriticalVelocity`,
  `Papers.arxiv_2304_03286.harvestRatio_fullTank_eq_div_lowerCriticalVelocity`,
  `Papers.arxiv_2304_03286.harvestRatio_singleResource_eq_div_upperCriticalVelocity`: critical
  velocities $v_\star = \frac{\mu \ell_{Re}^2}{2 r S} = \frac{\epsilon}{S} v^\star$ and their
  foraging cross-section interpretations (Equation (1)).
* `Papers.arxiv_2304_03286.arenaBox`, `Papers.arxiv_2304_03286.AgentState`,
  `Papers.arxiv_2304_03286.AgentState.InArena`, `Papers.arxiv_2304_03286.AgentState.IsValid`,
  `Papers.arxiv_2304_03286.ForagerEnv`, `Papers.arxiv_2304_03286.ForagerEnv.InArena`,
  `Papers.arxiv_2304_03286.reflectCoord`, `Papers.arxiv_2304_03286.reflectBoundary`,
  `Papers.arxiv_2304_03286.agentStep`, `Papers.arxiv_2304_03286.agentStep_inArena`,
  `Papers.arxiv_2304_03286.envDegradeProb`, `Papers.arxiv_2304_03286.envSpawnProb`: agent state
  $(s, \tau, \hat{\mathbf{n}}, \mathbf{x})$ and environment configuration constrained to
  $[0, L]^2 \subset \mathbb{R}^2$, five-branch step update with reflective boundary conditions,
  and arena-invariance theorem.
* `Papers.arxiv_2304_03286.resourceDensitySol`,
  `Papers.arxiv_2304_03286.hasDerivAt_resourceDensitySol`,
  `Papers.arxiv_2304_03286.tendsto_resourceDensitySol_atTop`: exact relaxation solution
  $n(t) = n_0 e^{-\gamma t} + n_{\mathrm{eq}}(1 - e^{-\gamma t})$ to
  $\frac{dn}{dt} = \frac{\Gamma}{\epsilon} - \gamma n$ (Equation (14)).
* `Papers.arxiv_2304_03286.mmInf_detailed_balance`,
  `Papers.arxiv_2304_03286.eqResourceCount_eq`,
  `Papers.arxiv_2304_03286.eqResourceCount_variance`,
  `Papers.arxiv_2304_03286.densityFluctuation`,
  `Papers.arxiv_2304_03286.densityFluctuation_eq`,
  `Papers.arxiv_2304_03286.tendsto_relDensityFluctuation_atTop`: $M/M/\infty$ Poisson balance
  equation (Equation (16)), Poisson mean and variance $\mathrm{Var}(N) = n_{\mathrm{eq}} A$,
  and relative density fluctuation decay $\delta n / n_{\mathrm{eq}} \to 0$ as $A \to \infty$.

## Source correspondence

* `main.tex`:
  - Table I, Section II.A, and Appendix B: `ForagerParams`, `eqResourceDensity`,
    `eqResourceSpacing`, `arenaBox`, `AgentState`, `ForagerEnv`, `reflectCoord`,
    `reflectBoundary`, `agentStep`, `agentStep_inArena`, `envDegradeProb`, `envSpawnProb`.
  - Equation (1): `lowerCriticalVelocity`, `upperCriticalVelocity`,
    `lowerCriticalVelocity_eq_ratio_mul_upperCriticalVelocity`,
    `harvestRatio_fullTank_eq_div_lowerCriticalVelocity`,
    `harvestRatio_singleResource_eq_div_upperCriticalVelocity`.
  - Appendix A (Equations (12)--(16)): `resourceDensitySol`,
    `hasDerivAt_resourceDensitySol`, `tendsto_resourceDensitySol_atTop`, `mmInf_detailed_balance`,
    `eqResourceCount_eq`, `eqResourceCount_variance`, `densityFluctuation`,
    `densityFluctuation_eq`, `relDensityFluctuation_eq`, `tendsto_relDensityFluctuation_atTop`.

## Formalization Notes

See `README.md#formalization-notes` for the Appendix B right-boundary reflection formula
(`2L - x` vs. `L - x`) and the Section III blind-forager fuel-rate note.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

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

/-- Square arena `[0, L]² ⊂ ℝ²` of side length `L` (Section II.A). -/
def arenaBox (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc 0 L}

/-- State `a = (s, τ, n̂, x)` of the foraging agent in `[0, L]² ⊂ ℝ²` (Section II.A). -/
@[ext]
structure AgentState where
  /-- Current stored fuel supply `s ∈ [0, S]`. -/
  fuel : ℝ
  /-- Boolean target-lock flag `τ ∈ {false, true}`. -/
  hasTarget : Bool
  /-- Unit heading vector `n̂ ∈ ℝ²`. -/
  heading : EuclideanSpace ℝ (Fin 2)
  /-- Spatial position `x ∈ [0, L]² ⊂ ℝ²`. -/
  pos : EuclideanSpace ℝ (Fin 2)

/-- Predicate asserting that the agent is alive (`0 < s`). -/
def AgentState.IsAlive (a : AgentState) : Prop :=
  0 < a.fuel

/-- Predicate asserting that the agent's heading is a unit vector (`‖n̂‖ = 1`). -/
def AgentState.IsUnitHeading (a : AgentState) : Prop :=
  ‖a.heading‖ = 1

/-- Predicate asserting that the agent's position lies in the arena `[0, L]²`
(Section II.A). -/
def AgentState.InArena (p : ForagerParams) (a : AgentState) : Prop :=
  a.pos ∈ arenaBox p.L

/-- Physical validity of an agent state (`s ∈ [0, S]`, `‖n̂‖ = 1`, `x ∈ [0, L]²`). -/
def AgentState.IsValid (p : ForagerParams) (a : AgentState) : Prop :=
  a.fuel ∈ Set.Icc 0 p.S ∧ a.IsUnitHeading ∧ a.InArena p

/-- Environment state `e = {y₁, …, y_N}` represented as a finite list of resource positions
in `[0, L]² ⊂ ℝ²` (Section II.A). -/
@[ext]
structure ForagerEnv where
  /-- Positions of active resource units in the arena `[0, L]²`. -/
  resources : List (EuclideanSpace ℝ (Fin 2))

/-- Predicate asserting that every active resource in the environment lies in the arena
`[0, L]²` (Section II.A). -/
def ForagerEnv.InArena (p : ForagerParams) (e : ForagerEnv) : Prop :=
  ∀ y ∈ e.resources, y ∈ arenaBox p.L

/-- Agent-centric relative displacement `y' = y - x` (Section II.B). -/
def relDisplacement (a : AgentState) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  y - a.pos

/-- Predicate asserting that the environment resource list is ordered by nondecreasing distance
from the agent (`|y_i - x| ≤ |y_j - x|` for `i ≤ j`, Section II.B). -/
def ForagerEnv.OrderedByDist (e : ForagerEnv) (a : AgentState) : Prop :=
  e.resources.Pairwise (fun y₁ y₂ ↦ ‖relDisplacement a y₁‖ ≤ ‖relDisplacement a y₂‖)

/-- Single-axis reflective boundary condition on `[0, L]` (Appendix B): if a coordinate `x` falls
below `0`, reflect to `-x` and negate the heading component `n`; if `x > L`, reflect across `L`
to `2 * L - x` and negate `n` (correcting the literal `L - x` typo in Appendix B). -/
def reflectCoord (L x n : ℝ) : ℝ × ℝ :=
  if x < 0 then (-x, -n)
  else if L < x then (2 * L - x, -n)
  else (x, n)

/-- Right-boundary evaluation of `reflectCoord`: for `0 ≤ L < x`, `reflectCoord` reflects across
`L` to `(2 * L - x, -n)`. -/
theorem reflectCoord_of_gt {L x n : ℝ} (hL : 0 ≤ L) (hx : L < x) :
    reflectCoord L x n = (2 * L - x, -n) := by
  unfold reflectCoord
  split_ifs
  · linarith
  · rfl

/-- Coordinate-wise reflective boundary condition on `[0, L]²` applied to tentative position `x'`
and heading `n` (Appendix B). -/
def reflectBoundary (L : ℝ) (x' n : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 (fun i : Fin 2 ↦ (reflectCoord L (x' i) (n i)).1),
   WithLp.toLp 2 (fun i : Fin 2 ↦ (reflectCoord L (x' i) (n i)).2))

private lemma reflectCoord_mem_Icc {L x n : ℝ} (hx : x ∈ Set.Icc (-L) (2 * L)) :
    (reflectCoord L x n).1 ∈ Set.Icc 0 L := by
  unfold reflectCoord
  split_ifs with h1 h2
  · constructor <;> linarith [hx.1]
  · constructor <;> linarith [hx.2]
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

private lemma reflectCoord_snd_abs {L x n : ℝ} :
    |(reflectCoord L x n).2| = |n| := by
  unfold reflectCoord
  split_ifs <;> simp

/-- `reflectBoundary` leaves points already inside `[0, L]²` and their headings unchanged. -/
theorem reflectBoundary_of_mem {L : ℝ} {x' n : EuclideanSpace ℝ (Fin 2)}
    (hx' : x' ∈ arenaBox L) :
    reflectBoundary L x' n = (x', n) := by
  ext i
  · have hi := hx' i
    simp [reflectBoundary, reflectCoord, not_lt.mpr hi.1, not_lt.mpr hi.2]
  · have hi := hx' i
    simp [reflectBoundary, reflectCoord, not_lt.mpr hi.1, not_lt.mpr hi.2]

/-- Reflecting coordinates preserves the Euclidean norm of the heading vector. -/
theorem reflectBoundary_norm (L : ℝ) (x' n : EuclideanSpace ℝ (Fin 2)) :
    ‖(reflectBoundary L x' n).2‖ = ‖n‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [reflectBoundary, reflectCoord_snd_abs]

/-- Any point within one arena width of `[0, L]²` is mapped back into `[0, L]²` by
`reflectBoundary`. -/
theorem reflectBoundary_mem_arenaBox {L : ℝ} {x' n : EuclideanSpace ℝ (Fin 2)}
    (hx' : ∀ i : Fin 2, x' i ∈ Set.Icc (-L) (2 * L)) :
    (reflectBoundary L x' n).1 ∈ arenaBox L := by
  intro i
  exact reflectCoord_mem_Icc (hx' i)

/-- Single-step noiseless agent update over time increment `Δt` corresponding to the five-branch
decision flowchart of Figure 1 together with the reflective `[0, L]²` boundary conditions of
Appendix B. -/
def agentStep (p : ForagerParams) (Δt : ℝ) (a : AgentState) (e : ForagerEnv) : AgentState :=
  if a.fuel ≤ 0 then
    { a with fuel := 0, hasTarget := false }
  else
    match e.resources with
    | [] =>
      let bc := reflectBoundary p.L (a.pos + (p.v * Δt) • a.heading) a.heading
      { fuel := max 0 (a.fuel - p.μ * Δt)
        hasTarget := false
        heading := bc.2
        pos := bc.1 }
    | y₁ :: _ =>
      if ‖y₁ - a.pos‖ ≤ p.r then
        { a with
          fuel := min p.S (a.fuel + p.ε)
          hasTarget := false }
      else if a.hasTarget then
        let bc := reflectBoundary p.L (a.pos + (p.v * Δt) • a.heading) a.heading
        { fuel := max 0 (a.fuel - p.μ * Δt)
          hasTarget := true
          heading := bc.2
          pos := bc.1 }
      else if ‖y₁ - a.pos‖ ≤ p.R then
        let n' := (‖y₁ - a.pos‖)⁻¹ • (y₁ - a.pos)
        let bc := reflectBoundary p.L (a.pos + (p.v * Δt) • n') n'
        { fuel := max 0 (a.fuel - p.μ * Δt)
          hasTarget := true
          heading := bc.2
          pos := bc.1 }
      else
        let bc := reflectBoundary p.L (a.pos + (p.v * Δt) • a.heading) a.heading
        { fuel := max 0 (a.fuel - p.μ * Δt)
          hasTarget := false
          heading := bc.2
          pos := bc.1 }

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

/-- `agentStep` preserves the unit-heading invariant `‖n̂‖ = 1`. -/
theorem agentStep_isUnitHeading (p : ForagerParams) (Δt : ℝ) (a : AgentState) (e : ForagerEnv)
    (hunit : a.IsUnitHeading) :
    (agentStep p Δt a e).IsUnitHeading := by
  unfold AgentState.IsUnitHeading at *
  by_cases hdead : a.fuel ≤ 0
  · simp only [agentStep, hdead, ↓reduceIte]
    exact hunit
  · simp only [agentStep, hdead, ↓reduceIte]
    cases e.resources with
    | nil =>
      simpa [reflectBoundary_norm] using hunit
    | cons y₁ ys =>
      dsimp only
      split_ifs with hr htarget hR
      · exact hunit
      · simpa [reflectBoundary_norm] using hunit
      · have hdist_pos : 0 < ‖y₁ - a.pos‖ := p.hr_pos.trans (lt_of_not_ge hr)
        have hnorm : ‖(‖y₁ - a.pos‖)⁻¹ • (y₁ - a.pos)‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ hdist_pos.ne']
        simpa [reflectBoundary_norm] using hnorm
      · simpa [reflectBoundary_norm] using hunit

private lemma step_coords_mem_Icc {L d : ℝ} {x n : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ arenaBox L) (hn : ‖n‖ = 1) (hd0 : 0 ≤ d) (hdL : d ≤ L) :
    ∀ i : Fin 2, (x + d • n) i ∈ Set.Icc (-L) (2 * L) := by
  intro i
  have hxi := hx i
  have hni : |n i| ≤ 1 := by
    have h := PiLp.norm_apply_le n i
    rw [hn, Real.norm_eq_abs] at h
    exact h
  have hbound : |d * n i| ≤ L := by
    rw [abs_mul, abs_of_nonneg hd0]
    nlinarith [abs_nonneg (n i)]
  have hle := abs_le.mp hbound
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> linarith [hxi.1, hxi.2, hle.1, hle.2]

/-- `agentStep` preserves the `[0, L]²` arena invariant whenever the step displacement
`v * Δt` lies in `[0, L]`. -/
theorem agentStep_inArena (p : ForagerParams) {Δt : ℝ} (hΔt : 0 ≤ Δt) (hstep : p.v * Δt ≤ p.L)
    (a : AgentState) (e : ForagerEnv) (hin : a.InArena p) (hunit : a.IsUnitHeading) :
    (agentStep p Δt a e).InArena p := by
  unfold AgentState.InArena AgentState.IsUnitHeading at *
  have hd0 : 0 ≤ p.v * Δt := mul_nonneg p.hv_pos.le hΔt
  by_cases hdead : a.fuel ≤ 0
  · simp only [agentStep, hdead, ↓reduceIte]
    exact hin
  · simp only [agentStep, hdead, ↓reduceIte]
    cases e.resources with
    | nil =>
      exact reflectBoundary_mem_arenaBox (step_coords_mem_Icc hin hunit hd0 hstep)
    | cons y₁ ys =>
      dsimp only
      split_ifs with hr htarget hR
      · exact hin
      · exact reflectBoundary_mem_arenaBox (step_coords_mem_Icc hin hunit hd0 hstep)
      · have hdist_pos : 0 < ‖y₁ - a.pos‖ := p.hr_pos.trans (lt_of_not_ge hr)
        have hnorm : ‖(‖y₁ - a.pos‖)⁻¹ • (y₁ - a.pos)‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ hdist_pos.ne']
        exact reflectBoundary_mem_arenaBox (step_coords_mem_Icc hin hnorm hd0 hstep)
      · exact reflectBoundary_mem_arenaBox (step_coords_mem_Icc hin hunit hd0 hstep)

/-- `agentStep` preserves full state validity (`fuel ∈ [0, S]`, unit heading, `pos ∈ [0, L]²`). -/
theorem agentStep_isValid (p : ForagerParams) {Δt : ℝ} (hΔt : 0 ≤ Δt) (hstep : p.v * Δt ≤ p.L)
    (a : AgentState) (e : ForagerEnv) (hval : a.IsValid p) :
    (agentStep p Δt a e).IsValid p := by
  refine ⟨?_, agentStep_isUnitHeading p Δt a e hval.2.1,
    agentStep_inArena p hΔt hstep a e hval.2.2 hval.2.1⟩
  have hμΔt : 0 ≤ p.μ * Δt := mul_nonneg p.hμ_pos.le hΔt
  by_cases hdead : a.fuel ≤ 0
  · simp only [agentStep, hdead, ↓reduceIte]
    exact ⟨le_rfl, p.hS_pos.le⟩
  · simp only [agentStep, hdead, ↓reduceIte]
    cases e.resources with
    | nil =>
      exact ⟨le_max_left _ _, max_le p.hS_pos.le (by linarith [hval.1.2])⟩
    | cons y₁ ys =>
      dsimp only
      split_ifs
      · exact ⟨le_min p.hS_pos.le (by linarith [hval.1.1, p.hε_pos]), min_le_left _ _⟩
      · exact ⟨le_max_left _ _, max_le p.hS_pos.le (by linarith [hval.1.2])⟩
      · exact ⟨le_max_left _ _, max_le p.hS_pos.le (by linarith [hval.1.2])⟩
      · exact ⟨le_max_left _ _, max_le p.hS_pos.le (by linarith [hval.1.2])⟩

/-- Exact solution to the homogeneous resource density relaxation ODE
`dn/dt = Γ / ε - γ * n` with initial value `n(0) = n₀` (Appendix A, Equation (14)). -/
def resourceDensitySol (n₀ Γ ε γ t : ℝ) : ℝ :=
  n₀ * Real.exp (-γ * t) + (Γ / (ε * γ)) * (1 - Real.exp (-γ * t))

/-- Initial condition `resourceDensitySol n₀ Γ ε γ 0 = n₀`. -/
@[simp]
theorem resourceDensitySol_zero (n₀ Γ ε γ : ℝ) :
    resourceDensitySol n₀ Γ ε γ 0 = n₀ := by
  simp [resourceDensitySol]

/-- `resourceDensitySol` solves `dn/dt = Γ / ε - γ * n(t)` for every `t ∈ ℝ`
(Appendix A, Equation (14)). -/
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
(Appendix A, Equation (16)). -/
def stationaryPoissonPMF (r : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-r) * r ^ N / (N.factorial : ℝ)

/-- Detailed balance of the `M/M/∞` birth-death chain with birth rate `Γ * A / ε` and
per-capita death rate `γ` (Appendix A, Equation (16)):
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

private lemma poisson_pmf_mul_nat_shift (r : ℝ≥0) :
    (fun k : ℕ ↦
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ((k + 1 : ℕ) : ℝ)) =
      fun k : ℕ ↦ (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
  ext k
  simp only [pow_succ, Nat.factorial_succ]
  push_cast
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma poisson_pmf_mul_falling_shift (r : ℝ≥0) :
    (fun k : ℕ ↦
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) =
      fun k : ℕ ↦ (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
  ext k
  have hpow : (r : ℝ) ^ (k + 2) = (r : ℝ) ^ k * (r : ℝ) * (r : ℝ) := by ring
  have hfac_eq : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hpow, hfac_eq]
  push_cast
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

private lemma poisson_pmf_mul_nat_summable (r : ℝ≥0) :
    Summable (fun n : ℕ ↦
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ)) := by
  have hp_sum := (ProbabilityTheory.hasSum_one_poissonMeasure r).summable
  rw [← summable_nat_add_iff 1, poisson_pmf_mul_nat_shift r]
  exact hp_sum.mul_left (r : ℝ)

private lemma poisson_pmf_mul_falling_summable (r : ℝ≥0) :
    Summable (fun n : ℕ ↦
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hp_sum := (ProbabilityTheory.hasSum_one_poissonMeasure r).summable
  rw [← summable_nat_add_iff 2, poisson_pmf_mul_falling_shift r]
  exact hp_sum.mul_left ((r : ℝ) ^ 2)

/-- Expected resource count `⟨N⟩ = r` under the Poisson law `Po(r)` (Appendix A). -/
theorem eqResourceCount_eq (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r) = (r : ℝ) := by
  have hf_sum := poisson_pmf_mul_nat_summable r
  have hf_smul : (fun n : ℕ ↦
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • (n : ℝ)) =
      fun n : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ) := by
    ext n; simp [smul_eq_mul]
  rw [integral_poissonMeasure, hf_smul, hf_sum.tsum_eq_zero_add,
    poisson_pmf_mul_nat_shift r, tsum_mul_left,
    (ProbabilityTheory.hasSum_one_poissonMeasure r).tsum_eq]
  simp

/-- The resource count `n ↦ (n : ℝ)` lies in `L²(Po(r))` for every `r : ℝ≥0`. -/
theorem eqResourceCount_memLp_two (r : ℝ≥0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure r) := by
  refine (memLp_two_iff_integrable_sq
    (Measurable.of_discrete.aestronglyMeasurable)).mpr ?_
  rw [integrable_poissonMeasure_iff]
  have h_eq : (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * ‖(n : ℝ) ^ 2‖) =
      fun n : ℕ ↦
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1)) +
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ) := by
    ext n
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    ring
  rw [h_eq]
  exact (poisson_pmf_mul_falling_summable r).add (poisson_pmf_mul_nat_summable r)

/-- Second moment `⟨N²⟩ = r² + r` under the Poisson law `Po(r)` (Appendix A). -/
theorem eqResourceCount_sq_eq (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂(poissonMeasure r) = (r : ℝ) ^ 2 + (r : ℝ) := by
  have h1 := poisson_pmf_mul_falling_summable r
  have h2 := poisson_pmf_mul_nat_summable r
  have h_split : (fun n : ℕ ↦
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • (n : ℝ) ^ 2) =
      fun n : ℕ ↦
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1)) +
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ) := by
    ext n
    simp only [smul_eq_mul]
    ring
  have h_fall_tsum :
      ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
        ((n : ℝ) * ((n : ℝ) - 1)) = (r : ℝ) ^ 2 := by
    have h1_succ : Summable (fun k : ℕ ↦
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1))) :=
      (summable_nat_add_iff 1).mpr h1
    rw [h1.tsum_eq_zero_add, h1_succ.tsum_eq_zero_add]
    have hshift : (fun k : ℕ ↦
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) *
          (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1))) =
        fun k : ℕ ↦ (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
      simpa [Nat.add_assoc] using poisson_pmf_mul_falling_shift r
    rw [hshift, tsum_mul_left, (ProbabilityTheory.hasSum_one_poissonMeasure r).tsum_eq]
    simp
  have h_nat_tsum :
      ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ) = (r : ℝ) := by
    rw [h2.tsum_eq_zero_add, poisson_pmf_mul_nat_shift r, tsum_mul_left,
      (ProbabilityTheory.hasSum_one_poissonMeasure r).tsum_eq]
    simp
  rw [integral_poissonMeasure, h_split, h1.tsum_add h2, h_fall_tsum, h_nat_tsum]

/-- Variance `Var(N) = r` of the stationary `M/M/∞` Poisson resource count `Po(r)`
(Appendix A: `δN² = n_eq * A`). -/
theorem eqResourceCount_variance (r : ℝ≥0) :
    Var[fun n : ℕ ↦ (n : ℝ); poissonMeasure r] = (r : ℝ) := by
  rw [variance_eq_sub (eqResourceCount_memLp_two r)]
  have hsq : (poissonMeasure r)[(fun n : ℕ ↦ (n : ℝ)) ^ 2] = (r : ℝ) ^ 2 + (r : ℝ) := by
    simpa [Pi.pow_apply] using eqResourceCount_sq_eq r
  rw [hsq, eqResourceCount_eq r]
  ring

/-- Number density fluctuation `δn = √(Var(N)) / A` derived from the stationary `M/M/∞`
Poisson count law `N ~ Po(n_eq * A)` on a patch of area `A` (Appendix A). -/
def densityFluctuation (p : ForagerParams) (A : ℝ) : ℝ :=
  Real.sqrt Var[fun n : ℕ ↦ (n : ℝ);
    poissonMeasure (Real.toNNReal (eqResourceDensity p * A))] / A

/-- From the stationary `M/M/∞` Poisson variance `Var(N) = n_eq * A`, the number density
fluctuation satisfies `δn = ℓ_Re⁻¹ * A^(-1/2)` for `A > 0` (Appendix A). -/
theorem densityFluctuation_eq (p : ForagerParams) {A : ℝ} (hA : 0 < A) :
    densityFluctuation p A = (eqResourceSpacing p)⁻¹ * A ^ (-(1 / 2 : ℝ)) := by
  unfold densityFluctuation
  have hne : eqResourceDensity p * A ≥ 0 := mul_nonneg (eqResourceDensity_pos p).le hA.le
  rw [eqResourceCount_variance, Real.coe_toNNReal _ hne]
  have hℓ_pos := eqResourceSpacing_pos p
  have hdens : eqResourceDensity p = (eqResourceSpacing p)⁻¹ ^ 2 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (eqResourceDensity_mul_spacing_sq p)
  have hsqrt : Real.sqrt (eqResourceDensity p * A) = (eqResourceSpacing p)⁻¹ * Real.sqrt A := by
    rw [hdens, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hℓ_pos.le)]
  rw [hsqrt, mul_div_assoc, Real.sqrt_eq_rpow]
  have hpow : A ^ (1 / 2 : ℝ) / A = A ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one A, ← Real.rpow_add hA]
    norm_num
  rw [hpow]

/-- Relative density fluctuation `δn / n_eq = ℓ_Re * A^(-1/2)` derived from the stationary
`M/M/∞` Poisson variance (Appendix A). -/
theorem relDensityFluctuation_eq (p : ForagerParams) {A : ℝ} (hA : 0 < A) :
    densityFluctuation p A / eqResourceDensity p =
      eqResourceSpacing p * A ^ (-(1 / 2 : ℝ)) := by
  rw [densityFluctuation_eq p hA]
  have hℓ_ne : eqResourceSpacing p ≠ 0 := ne_of_gt (eqResourceSpacing_pos p)
  have hprod : eqResourceDensity p * (eqResourceSpacing p) ^ 2 = 1 :=
    eqResourceDensity_mul_spacing_sq p
  calc
    (eqResourceSpacing p)⁻¹ * A ^ (-(1 / 2 : ℝ)) / eqResourceDensity p
        = (eqResourceSpacing p)⁻¹ * (eqResourceDensity p)⁻¹ * A ^ (-(1 / 2 : ℝ)) := by ring
    _ = (eqResourceSpacing p)⁻¹ * (eqResourceSpacing p) ^ 2 * A ^ (-(1 / 2 : ℝ)) := by
        have hinv : (eqResourceDensity p)⁻¹ = (eqResourceSpacing p) ^ 2 := by
          rw [inv_eq_iff_eq_inv]
          exact eq_inv_of_mul_eq_one_left hprod
        rw [hinv]
    _ = eqResourceSpacing p * A ^ (-(1 / 2 : ℝ)) := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hℓ_ne, one_mul]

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
