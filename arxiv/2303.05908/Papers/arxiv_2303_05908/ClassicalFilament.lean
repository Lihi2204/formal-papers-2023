module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.CrossProduct
public import PaperLib.Analysis.VortexFilament.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Classical Vortex Filament Dynamics and Circular Ring Solution

This module formalizes the physical constants, characteristic scales, modified local induction
equation, circular vortex ring solution, dimensional filament kinematics, and internal core flow
from Section 2 of S. V. Talalov, *"The turbulence development at its initial stage: a scenario
based on the idea of vortices decay"*, `arXiv:2303.05908v3`, proved under standard Lean axioms.

## Main declarations

- **Dimensional constants and scales**:
  `Papers.arxiv_2303_05908.VortexFluidConstants`,
  `Papers.arxiv_2303_05908.IsPhysicalConstants`,
  `Papers.arxiv_2303_05908.refMass`, `Papers.arxiv_2303_05908.couplingRatio`,
  `Papers.arxiv_2303_05908.timeScale`, `Papers.arxiv_2303_05908.energyScale`,
  `Papers.arxiv_2303_05908.refMass_mul_couplingRatio`,
  `Papers.arxiv_2303_05908.domainScaleSet`.
- **Modified local induction equation and circular ring solution**:
  `Papers.arxiv_2303_05908.modifiedLIERHS`, `Papers.arxiv_2303_05908.ModifiedLIEAt`,
  `Papers.arxiv_2303_05908.IsModifiedLIESolution`,
  `Papers.arxiv_2303_05908.circularVortexRing`,
  `Papers.arxiv_2303_05908.isModifiedLIESolution_circularVortexRing`.
- **Kinematics, dimensional ring, and core internal flow**:
  `Papers.arxiv_2303_05908.eZ`,
  `Papers.arxiv_2303_05908.circularVortexRing_unit_speed`,
  `Papers.arxiv_2303_05908.isArclengthParametrized_circularVortexRing`,
  `Papers.arxiv_2303_05908.circularVortexRing_unit_curvature`,
  `Papers.arxiv_2303_05908.circularVortexRing_binormal`,
  `Papers.arxiv_2303_05908.circularVortexRing_periodic`,
  `Papers.arxiv_2303_05908.dimCircularFilament`,
  `Papers.arxiv_2303_05908.vortexRingVelocity`,
  `Papers.arxiv_2303_05908.hasDerivAt_dimCircularFilament_t`,
  `Papers.arxiv_2303_05908.norm_toLp_vortexRingVelocity`,
  `Papers.arxiv_2303_05908.coreFlow`.

## Source correspondence

- `arXiv:2303.05908v3` (`Talalov_2023_revised2.tex`, Section 2):
  - Dimensional parameters $\varrho_0, v_0, R_0, \mu_0, \beta_1, \beta_2$ and derived scales
    $\tilde\mu_0 = \varrho_0 R_0^3$, $\alpha_{\mathrm{ph}} = \mu_0 / \tilde\mu_0$,
    $t_0 = R_0 / v_0$, $\mathcal{E}_0 = \mu_0 v_0^2$ (`Talalov_2023_revised2.tex:76-86`):
    `Papers.arxiv_2303_05908.VortexFluidConstants`,
    `Papers.arxiv_2303_05908.IsPhysicalConstants`,
    `Papers.arxiv_2303_05908.refMass`, `Papers.arxiv_2303_05908.couplingRatio`,
    `Papers.arxiv_2303_05908.timeScale`, `Papers.arxiv_2303_05908.energyScale`,
    `Papers.arxiv_2303_05908.domainScaleSet`.
  - Eq. (1) (`Talalov_2023_revised2.tex:98-104`): `Papers.arxiv_2303_05908.ModifiedLIEAt`,
    `Papers.arxiv_2303_05908.IsModifiedLIESolution`.
  - Eq. (2) (`Talalov_2023_revised2.tex:112-115`): `Papers.arxiv_2303_05908.circularVortexRing`,
    `Papers.arxiv_2303_05908.isModifiedLIESolution_circularVortexRing`.
  - Internal core flow display (`Talalov_2023_revised2.tex:120-125`):
    `Papers.arxiv_2303_05908.dimCircularFilament`,
    `Papers.arxiv_2303_05908.vortexRingVelocity`,
    `Papers.arxiv_2303_05908.hasDerivAt_dimCircularFilament_t`,
    `Papers.arxiv_2303_05908.norm_toLp_vortexRingVelocity`,
    `Papers.arxiv_2303_05908.coreFlow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05908

open scoped Matrix

/-! ### Dimensional Constants, Physicality, and Characteristic Scales -/

section DimensionalConstants

/-- Dimensional and dimensionless parameters of the fluid and vortex filament model:
fluid density `ρ₀`, sound speed `v₀`, natural length scale `R₀`, central charge `μ₀` of the
extended Galilei group $\widetilde{\mathcal{G}}_3$, and local induction parameters `β₁`, `β₂`. -/
@[ext] structure VortexFluidConstants where
  /-- Fluid mass density $\varrho_0$. -/
  ρ₀ : ℝ
  /-- Speed of sound $v_0$ in the fluid. -/
  v₀ : ℝ
  /-- Natural length scale $R_0$. -/
  R₀ : ℝ
  /-- Central charge mass parameter $\mu_0$ for $\widetilde{\mathcal{G}}_3$. -/
  μ₀ : ℝ
  /-- Binormal induction coefficient $\beta_1$. -/
  β₁ : ℝ
  /-- Core-flow induction coefficient $\beta_2$. -/
  β₂ : ℝ

/-- Positivity predicate ensuring that all physical constants and induction parameters in
`VortexFluidConstants` are strictly positive. -/
def IsPhysicalConstants (c : VortexFluidConstants) : Prop :=
  0 < c.ρ₀ ∧ 0 < c.v₀ ∧ 0 < c.R₀ ∧ 0 < c.μ₀ ∧ 0 < c.β₁ ∧ 0 < c.β₂

/-- Unfolding equivalence for `IsPhysicalConstants`. -/
lemma isPhysicalConstants_def (c : VortexFluidConstants) :
    IsPhysicalConstants c ↔
      0 < c.ρ₀ ∧ 0 < c.v₀ ∧ 0 < c.R₀ ∧ 0 < c.μ₀ ∧ 0 < c.β₁ ∧ 0 < c.β₂ := by rfl

lemma isPhysicalConstants_iff {c : VortexFluidConstants} :
    IsPhysicalConstants c ↔
      0 < c.ρ₀ ∧ 0 < c.v₀ ∧ 0 < c.R₀ ∧ 0 < c.μ₀ ∧ 0 < c.β₁ ∧ 0 < c.β₂ := by rfl

namespace IsPhysicalConstants

variable {c : VortexFluidConstants}

/-- Fluid density $\varrho_0 > 0$. -/
lemma rho_pos (hc : IsPhysicalConstants c) : 0 < c.ρ₀ := by exact hc.1

/-- Sound speed $v_0 > 0$. -/
lemma v0_pos (hc : IsPhysicalConstants c) : 0 < c.v₀ := by exact hc.2.1

/-- Natural length scale $R_0 > 0$. -/
lemma R0_pos (hc : IsPhysicalConstants c) : 0 < c.R₀ := by exact hc.2.2.1

/-- Central charge $\mu_0 > 0$. -/
lemma mu0_pos (hc : IsPhysicalConstants c) : 0 < c.μ₀ := by exact hc.2.2.2.1

/-- Binormal induction parameter $\beta_1 > 0$. -/
lemma beta1_pos (hc : IsPhysicalConstants c) : 0 < c.β₁ := by exact hc.2.2.2.2.1

/-- Core-flow induction parameter $\beta_2 > 0$. -/
lemma beta2_pos (hc : IsPhysicalConstants c) : 0 < c.β₂ := by exact hc.2.2.2.2.2

end IsPhysicalConstants

/-- Natural mass scale $\tilde{\mu}_0 = \varrho_0 R_0^3$. -/
def refMass (c : VortexFluidConstants) : ℝ := c.ρ₀ * c.R₀ ^ 3

/-- Unfolding lemma for `refMass`. -/
lemma refMass_def (c : VortexFluidConstants) : refMass c = c.ρ₀ * c.R₀ ^ 3 := by rfl

/-- Dimensionless coupling ratio $\alpha_{\mathrm{ph}} = \mu_0 / \tilde{\mu}_0$. -/
noncomputable def couplingRatio (c : VortexFluidConstants) : ℝ := c.μ₀ / refMass c

/-- Unfolding lemma for `couplingRatio`. -/
lemma couplingRatio_def (c : VortexFluidConstants) :
    couplingRatio c = c.μ₀ / refMass c := by rfl

/-- Characteristic time scale $t_0 = R_0 / v_0$. -/
noncomputable def timeScale (c : VortexFluidConstants) : ℝ := c.R₀ / c.v₀

/-- Unfolding lemma for `timeScale`. -/
lemma timeScale_def (c : VortexFluidConstants) : timeScale c = c.R₀ / c.v₀ := by rfl

/-- Characteristic energy scale $\mathcal{E}_0 = \mu_0 v_0^2$. -/
def energyScale (c : VortexFluidConstants) : ℝ := c.μ₀ * c.v₀ ^ 2

/-- Unfolding lemma for `energyScale`. -/
lemma energyScale_def (c : VortexFluidConstants) : energyScale c = c.μ₀ * c.v₀ ^ 2 := by rfl

/-- Positivity of the reference mass $\tilde{\mu}_0 > 0$. -/
lemma refMass_pos {c : VortexFluidConstants} (hc : IsPhysicalConstants c) : 0 < refMass c := by
  rw [refMass_def]
  exact mul_pos hc.rho_pos (pow_pos hc.R0_pos 3)

/-- Positivity of the dimensionless ratio $\alpha_{\mathrm{ph}} > 0$. -/
lemma couplingRatio_pos {c : VortexFluidConstants} (hc : IsPhysicalConstants c) :
    0 < couplingRatio c := by
  rw [couplingRatio_def]
  exact div_pos hc.mu0_pos (refMass_pos hc)

/-- Positivity of the characteristic time scale $t_0 > 0$. -/
lemma timeScale_pos {c : VortexFluidConstants} (hc : IsPhysicalConstants c) :
    0 < timeScale c := by
  rw [timeScale_def]
  exact div_pos hc.R0_pos hc.v0_pos

/-- Positivity of the characteristic energy scale $\mathcal{E}_0 > 0$. -/
lemma energyScale_pos {c : VortexFluidConstants} (hc : IsPhysicalConstants c) :
    0 < energyScale c := by
  rw [energyScale_def]
  exact mul_pos hc.mu0_pos (sq_pos_of_pos hc.v0_pos)

/-- Identity $\tilde{\mu}_0 \alpha_{\mathrm{ph}} = \mu_0$. -/
lemma refMass_mul_couplingRatio {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c) :
    refMass c * couplingRatio c = c.μ₀ := by
  rw [couplingRatio_def, mul_div_cancel₀ _ (refMass_pos hc).ne']

/-- Identity $\alpha_{\mathrm{ph}} \tilde{\mu}_0 = \mu_0$. -/
lemma couplingRatio_mul_refMass {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c) :
    couplingRatio c * refMass c = c.μ₀ := by
  rw [mul_comm, refMass_mul_couplingRatio hc]

/-- Identity $\mathcal{E}_0 t_0^2 = \mu_0 R_0^2$. -/
lemma energyScale_mul_timeScale_sq {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c) :
    energyScale c * timeScale c ^ 2 = c.μ₀ * c.R₀ ^ 2 := by
  rw [energyScale_def, timeScale_def]
  have hv : c.v₀ ≠ 0 := hc.v0_pos.ne'
  field_simp

/-- Set of pairwise Euclidean distances
$\{R : R = |\boldsymbol{r}_1 - \boldsymbol{r}_2|,\, \boldsymbol{r}_1, \boldsymbol{r}_2 \in V\}$
realized in a spatial evolution domain $V \subseteq \mathbb{R}^3$. -/
def domainScaleSet (V : Set (Fin 3 → ℝ)) : Set ℝ :=
  { R : ℝ | ∃ r₁ ∈ V, ∃ r₂ ∈ V, R = ‖WithLp.toLp 2 (r₁ - r₂)‖ }

/-- Unfolding lemma for `domainScaleSet`. -/
lemma domainScaleSet_def (V : Set (Fin 3 → ℝ)) :
    domainScaleSet V =
      { R : ℝ | ∃ r₁ ∈ V, ∃ r₂ ∈ V, R = ‖WithLp.toLp 2 (r₁ - r₂)‖ } := by rfl

lemma mem_domainScaleSet_iff {V : Set (Fin 3 → ℝ)} {R : ℝ} :
    R ∈ domainScaleSet V ↔ ∃ r₁ ∈ V, ∃ r₂ ∈ V, R = ‖WithLp.toLp 2 (r₁ - r₂)‖ := by rfl

/-- Every scale $R \in \mathrm{domainScaleSet}(V)$ is non-negative. -/
lemma nonneg_of_mem_domainScaleSet {V : Set (Fin 3 → ℝ)} {R : ℝ}
    (hR : R ∈ domainScaleSet V) : 0 ≤ R := by
  rcases mem_domainScaleSet_iff.mp hR with ⟨_, _, _, _, rfl⟩
  exact norm_nonneg _

/-- Any pair of distinct points $\boldsymbol{r}_1 \neq \boldsymbol{r}_2$ in $V$ yields a
strictly positive length scale
$R_0 = |\boldsymbol{r}_1 - \boldsymbol{r}_2| \in \mathrm{domainScaleSet}(V)$. -/
lemma pos_mem_domainScaleSet_of_ne {V : Set (Fin 3 → ℝ)} {r₁ r₂ : Fin 3 → ℝ}
    (hr₁ : r₁ ∈ V) (hr₂ : r₂ ∈ V) (hne : r₁ ≠ r₂) :
    ‖WithLp.toLp 2 (r₁ - r₂)‖ ∈ domainScaleSet V ∧ 0 < ‖WithLp.toLp 2 (r₁ - r₂)‖ := by
  refine ⟨mem_domainScaleSet_iff.mpr ⟨r₁, hr₁, r₂, hr₂, rfl⟩, ?_⟩
  rw [norm_pos_iff]
  intro hzero
  exact hne (sub_eq_zero.mp (congrArg WithLp.ofLp hzero))

end DimensionalConstants

/-! ### Modified Local Induction Equation and Circular Vortex Ring Solution -/

section ModifiedLIE

private lemma hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y ↦ ![f y, g y, h y]) ![f', g', h'] x := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i <;> simp [hf, hg, hh]

/-- Standard unit basis vector $\boldsymbol{e}_z = (0, 0, 1)$ in $\mathbb{R}^3$. -/
def eZ : Fin 3 → ℝ := ![0, 0, 1]

/-- Unfolding lemma for `eZ`. -/
lemma eZ_def : eZ = ![0, 0, 1] := by rfl

@[simp] lemma eZ_zero : eZ 0 = 0 := by rfl
@[simp] lemma eZ_one : eZ 1 = 0 := by rfl
@[simp] lemma eZ_two : eZ 2 = 1 := by rfl

@[simp] lemma eZ_dotProduct_eZ : eZ ⬝ᵥ eZ = 1 := by
  rw [eZ_def]
  simp [dotProduct, Fin.sum_univ_three]

@[simp] lemma norm_toLp_eZ : ‖WithLp.toLp 2 eZ‖ = 1 := by
  rw [VortexFilament.norm_toLp_real, eZ_dotProduct_eZ, Real.sqrt_one]

/-- Right-hand side of the modified local induction equation:
$\beta_1 (\boldsymbol{r}_\xi \times \boldsymbol{r}_{\xi\xi}) +
\beta_2 (2 \boldsymbol{r}_{\xi\xi\xi} + 3 |\boldsymbol{r}_{\xi\xi}|^2 \boldsymbol{r}_\xi)$. -/
def modifiedLIERHS (β₁ β₂ : ℝ) (r_ξ r_ξξ r_ξξξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  β₁ • (r_ξ ⨯₃ r_ξξ) + β₂ • ((2 : ℝ) • r_ξξξ + (3 * (r_ξξ ⬝ᵥ r_ξξ)) • r_ξ)

/-- Unfolding lemma for `modifiedLIERHS`. -/
lemma modifiedLIERHS_def (β₁ β₂ : ℝ) (r_ξ r_ξξ r_ξξξ : Fin 3 → ℝ) :
    modifiedLIERHS β₁ β₂ r_ξ r_ξξ r_ξξξ =
      β₁ • (r_ξ ⨯₃ r_ξξ) + β₂ • ((2 : ℝ) • r_ξξξ + (3 * (r_ξξ ⬝ᵥ r_ξξ)) • r_ξ) := by rfl

/-- Expression for `modifiedLIERHS` writing $|\boldsymbol{r}_{\xi\xi}|^2$ via the Euclidean
$L^2$ norm `‖WithLp.toLp 2 r_ξξ‖ ^ 2`. -/
lemma modifiedLIERHS_eq_norm_sq (β₁ β₂ : ℝ) (r_ξ r_ξξ r_ξξξ : Fin 3 → ℝ) :
    modifiedLIERHS β₁ β₂ r_ξ r_ξξ r_ξξξ =
      β₁ • (r_ξ ⨯₃ r_ξξ) +
        β₂ • ((2 : ℝ) • r_ξξξ + (3 * ‖WithLp.toLp 2 r_ξξ‖ ^ 2) • r_ξ) := by
  rw [modifiedLIERHS_def, VortexFilament.norm_sq_toLp_real]

/-- Pointwise modified local induction equation at $(\tau, \xi) \in \mathbb{R}^2$:
$\partial_\tau \boldsymbol{r} =
\beta_1 (\partial_\xi \boldsymbol{r} \times \partial_\xi^2 \boldsymbol{r}) +
\beta_2 (2 \partial_\xi^3 \boldsymbol{r} +
3 |\partial_\xi^2 \boldsymbol{r}|^2 \partial_\xi \boldsymbol{r})$,
witnessed via `HasDerivAt` and the 3D cross product `⨯₃`. -/
def ModifiedLIEAt (β₁ β₂ : ℝ) (r : ℝ → ℝ → Fin 3 → ℝ) (τ ξ : ℝ) : Prop :=
  ∃ r_τ r_ξ r_ξξ r_ξξξ : Fin 3 → ℝ,
    HasDerivAt (fun s ↦ r s ξ) r_τ τ ∧
    HasDerivAt (r τ) r_ξ ξ ∧
    HasDerivAt (deriv (r τ)) r_ξξ ξ ∧
    HasDerivAt (deriv (deriv (r τ))) r_ξξξ ξ ∧
    r_τ = modifiedLIERHS β₁ β₂ r_ξ r_ξξ r_ξξξ

/-- Unfolding equivalence for `ModifiedLIEAt`. -/
lemma modifiedLIEAt_def (β₁ β₂ : ℝ) (r : ℝ → ℝ → Fin 3 → ℝ) (τ ξ : ℝ) :
    ModifiedLIEAt β₁ β₂ r τ ξ ↔
      ∃ r_τ r_ξ r_ξξ r_ξξξ : Fin 3 → ℝ,
        HasDerivAt (fun s ↦ r s ξ) r_τ τ ∧
        HasDerivAt (r τ) r_ξ ξ ∧
        HasDerivAt (deriv (r τ)) r_ξξ ξ ∧
        HasDerivAt (deriv (deriv (r τ))) r_ξξξ ξ ∧
        r_τ = modifiedLIERHS β₁ β₂ r_ξ r_ξξ r_ξξξ := by rfl

lemma modifiedLIEAt_iff {β₁ β₂ : ℝ} {r : ℝ → ℝ → Fin 3 → ℝ} {τ ξ : ℝ} :
    ModifiedLIEAt β₁ β₂ r τ ξ ↔
      ∃ r_τ r_ξ r_ξξ r_ξξξ : Fin 3 → ℝ,
        HasDerivAt (fun s ↦ r s ξ) r_τ τ ∧
        HasDerivAt (r τ) r_ξ ξ ∧
        HasDerivAt (deriv (r τ)) r_ξξ ξ ∧
        HasDerivAt (deriv (deriv (r τ))) r_ξξξ ξ ∧
        r_τ = modifiedLIERHS β₁ β₂ r_ξ r_ξξ r_ξξξ := by rfl

/-- Global modified local induction equation solution predicate on $\mathbb{R}^2$:
`ModifiedLIEAt β₁ β₂ r τ ξ` holds at every $(\tau, \xi) \in \mathbb{R}^2$. -/
def IsModifiedLIESolution (β₁ β₂ : ℝ) (r : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ τ ξ : ℝ, ModifiedLIEAt β₁ β₂ r τ ξ

/-- Unfolding equivalence for `IsModifiedLIESolution`. -/
lemma isModifiedLIESolution_def (β₁ β₂ : ℝ) (r : ℝ → ℝ → Fin 3 → ℝ) :
    IsModifiedLIESolution β₁ β₂ r ↔ ∀ τ ξ : ℝ, ModifiedLIEAt β₁ β₂ r τ ξ := by rfl

lemma isModifiedLIESolution_iff {β₁ β₂ : ℝ} {r : ℝ → ℝ → Fin 3 → ℝ} :
    IsModifiedLIESolution β₁ β₂ r ↔ ∀ τ ξ : ℝ, ModifiedLIEAt β₁ β₂ r τ ξ := by rfl

/-- Scale-invariant circular vortex ring solution of the modified local induction equation:
$\boldsymbol{r}(\tau, \xi) = (q_x / R + \cos(\xi + \phi_0 + \beta_2 \tau),\,
q_y / R + \sin(\xi + \phi_0 + \beta_2 \tau),\, q_z / R + \beta_1 \tau)$. -/
noncomputable def circularVortexRing (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) : Fin 3 → ℝ :=
  ![q 0 / R + Real.cos (ξ + φ₀ + β₂ * τ),
    q 1 / R + Real.sin (ξ + φ₀ + β₂ * τ),
    q 2 / R + β₁ * τ]

/-- Unfolding lemma for `circularVortexRing`. -/
lemma circularVortexRing_def (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    circularVortexRing q R φ₀ β₁ β₂ τ ξ =
      ![q 0 / R + Real.cos (ξ + φ₀ + β₂ * τ),
        q 1 / R + Real.sin (ξ + φ₀ + β₂ * τ),
        q 2 / R + β₁ * τ] := by rfl

private lemma hasDerivAt_theta_xi (φ₀ β₂ τ ξ : ℝ) :
    HasDerivAt (fun x ↦ x + φ₀ + β₂ * τ) 1 ξ := by
  simpa using ((hasDerivAt_id ξ).add_const φ₀).add_const (β₂ * τ)

/-- First spatial derivative $\partial_\xi \boldsymbol{r}(\tau, \xi)$ of `circularVortexRing`. -/
lemma hasDerivAt_circularVortexRing_xi (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    HasDerivAt (circularVortexRing q R φ₀ β₁ β₂ τ)
      ![-Real.sin (ξ + φ₀ + β₂ * τ), Real.cos (ξ + φ₀ + β₂ * τ), 0] ξ := by
  have hθ := hasDerivAt_theta_xi φ₀ β₂ τ ξ
  have h0 : HasDerivAt (fun x ↦ q 0 / R + Real.cos (x + φ₀ + β₂ * τ))
      (-Real.sin (ξ + φ₀ + β₂ * τ)) ξ := by
    simpa using hθ.cos.const_add (q 0 / R)
  have h1 : HasDerivAt (fun x ↦ q 1 / R + Real.sin (x + φ₀ + β₂ * τ))
      (Real.cos (ξ + φ₀ + β₂ * τ)) ξ := by
    simpa using hθ.sin.const_add (q 1 / R)
  have h2 : HasDerivAt (fun _ : ℝ ↦ q 2 / R + β₁ * τ) 0 ξ := hasDerivAt_const ξ _
  exact hasDerivAt_vec3 h0 h1 h2

/-- Explicit formula for `deriv (circularVortexRing q R φ₀ β₁ β₂ τ) ξ`. -/
lemma deriv_circularVortexRing_xi (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    deriv (circularVortexRing q R φ₀ β₁ β₂ τ) ξ =
      ![-Real.sin (ξ + φ₀ + β₂ * τ), Real.cos (ξ + φ₀ + β₂ * τ), 0] :=
  (hasDerivAt_circularVortexRing_xi q R φ₀ β₁ β₂ τ ξ).deriv

/-- Second spatial derivative $\partial_\xi^2 \boldsymbol{r}(\tau, \xi)$ of `circularVortexRing`. -/
lemma hasDerivAt_deriv_circularVortexRing_xi (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    HasDerivAt (deriv (circularVortexRing q R φ₀ β₁ β₂ τ))
      ![-Real.cos (ξ + φ₀ + β₂ * τ), -Real.sin (ξ + φ₀ + β₂ * τ), 0] ξ := by
  have heq : deriv (circularVortexRing q R φ₀ β₁ β₂ τ) =
      fun x ↦ ![-Real.sin (x + φ₀ + β₂ * τ), Real.cos (x + φ₀ + β₂ * τ), 0] :=
    funext (deriv_circularVortexRing_xi q R φ₀ β₁ β₂ τ)
  rw [heq]
  have hθ := hasDerivAt_theta_xi φ₀ β₂ τ ξ
  have h0 : HasDerivAt (fun x ↦ -Real.sin (x + φ₀ + β₂ * τ))
      (-Real.cos (ξ + φ₀ + β₂ * τ)) ξ := by
    simpa using hθ.sin.fun_neg
  have h1 : HasDerivAt (fun x ↦ Real.cos (x + φ₀ + β₂ * τ))
      (-Real.sin (ξ + φ₀ + β₂ * τ)) ξ := by
    simpa using hθ.cos
  exact hasDerivAt_vec3 h0 h1 (hasDerivAt_const ξ 0)

/-- Explicit formula for `deriv (deriv (circularVortexRing q R φ₀ β₁ β₂ τ)) ξ`. -/
lemma deriv_deriv_circularVortexRing_xi (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    deriv (deriv (circularVortexRing q R φ₀ β₁ β₂ τ)) ξ =
      ![-Real.cos (ξ + φ₀ + β₂ * τ), -Real.sin (ξ + φ₀ + β₂ * τ), 0] :=
  (hasDerivAt_deriv_circularVortexRing_xi q R φ₀ β₁ β₂ τ ξ).deriv

/-- Third spatial derivative $\partial_\xi^3 \boldsymbol{r}(\tau, \xi)$ of `circularVortexRing`. -/
lemma hasDerivAt_deriv_deriv_circularVortexRing_xi (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    HasDerivAt (deriv (deriv (circularVortexRing q R φ₀ β₁ β₂ τ)))
      ![Real.sin (ξ + φ₀ + β₂ * τ), -Real.cos (ξ + φ₀ + β₂ * τ), 0] ξ := by
  have heq : deriv (deriv (circularVortexRing q R φ₀ β₁ β₂ τ)) =
      fun x ↦ ![-Real.cos (x + φ₀ + β₂ * τ), -Real.sin (x + φ₀ + β₂ * τ), 0] :=
    funext (deriv_deriv_circularVortexRing_xi q R φ₀ β₁ β₂ τ)
  rw [heq]
  have hθ := hasDerivAt_theta_xi φ₀ β₂ τ ξ
  have h0 : HasDerivAt (fun x ↦ -Real.cos (x + φ₀ + β₂ * τ))
      (Real.sin (ξ + φ₀ + β₂ * τ)) ξ := by
    simpa using hθ.cos.fun_neg
  have h1 : HasDerivAt (fun x ↦ -Real.sin (x + φ₀ + β₂ * τ))
      (-Real.cos (ξ + φ₀ + β₂ * τ)) ξ := by
    simpa using hθ.sin.fun_neg
  exact hasDerivAt_vec3 h0 h1 (hasDerivAt_const ξ 0)

/-- Temporal derivative $\partial_\tau \boldsymbol{r}(\tau, \xi)$ of `circularVortexRing`. -/
lemma hasDerivAt_circularVortexRing_tau (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    HasDerivAt (fun s ↦ circularVortexRing q R φ₀ β₁ β₂ s ξ)
      ![-β₂ * Real.sin (ξ + φ₀ + β₂ * τ), β₂ * Real.cos (ξ + φ₀ + β₂ * τ), β₁] τ := by
  have hθ : HasDerivAt (fun s ↦ ξ + φ₀ + β₂ * s) β₂ τ := by
    simpa using ((hasDerivAt_id τ).const_mul β₂).const_add (ξ + φ₀)
  have h0 : HasDerivAt (fun s ↦ q 0 / R + Real.cos (ξ + φ₀ + β₂ * s))
      (-β₂ * Real.sin (ξ + φ₀ + β₂ * τ)) τ := by
    convert hθ.cos.const_add (q 0 / R) using 1
    ring
  have h1 : HasDerivAt (fun s ↦ q 1 / R + Real.sin (ξ + φ₀ + β₂ * s))
      (β₂ * Real.cos (ξ + φ₀ + β₂ * τ)) τ := by
    convert hθ.sin.const_add (q 1 / R) using 1
    ring
  have h2 : HasDerivAt (fun s ↦ q 2 / R + β₁ * s) β₁ τ := by
    simpa using ((hasDerivAt_id τ).const_mul β₁).const_add (q 2 / R)
  exact hasDerivAt_vec3 h0 h1 h2

/-- Unit speed $|\partial_\xi \boldsymbol{r}(\tau, \xi)|^2 = 1$ of `circularVortexRing`. -/
theorem circularVortexRing_unit_speed (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    deriv (circularVortexRing q R φ₀ β₁ β₂ τ) ξ ⬝ᵥ
      deriv (circularVortexRing q R φ₀ β₁ β₂ τ) ξ = 1 := by
  rw [deriv_circularVortexRing_xi]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    neg_mul, mul_neg, neg_neg, mul_zero, add_zero]
  rw [← sq, ← sq, Real.sin_sq_add_cos_sq]

/-- `circularVortexRing` is arclength-parametrized in $\xi$ at every dimensionless time $\tau$. -/
theorem isArclengthParametrized_circularVortexRing (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ : ℝ) :
    VortexFilament.IsArclengthParametrized (circularVortexRing q R φ₀ β₁ β₂ τ) :=
  circularVortexRing_unit_speed q R φ₀ β₁ β₂ τ

/-- Unit Euclidean $L^2$ norm $|\partial_\xi \boldsymbol{r}(\tau, \xi)| = 1$. -/
lemma norm_toLp_deriv_circularVortexRing (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    ‖WithLp.toLp 2 (deriv (circularVortexRing q R φ₀ β₁ β₂ τ) ξ)‖ = 1 :=
  (isArclengthParametrized_circularVortexRing q R φ₀ β₁ β₂ τ).norm_toLp_deriv ξ

/-- Unit curvature $|\partial_\xi^2 \boldsymbol{r}(\tau, \xi)|^2 = 1$ of `circularVortexRing`. -/
theorem circularVortexRing_unit_curvature (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    deriv (deriv (circularVortexRing q R φ₀ β₁ β₂ τ)) ξ ⬝ᵥ
      deriv (deriv (circularVortexRing q R φ₀ β₁ β₂ τ)) ξ = 1 := by
  rw [deriv_deriv_circularVortexRing_xi]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    neg_mul, mul_neg, neg_neg, mul_zero, add_zero]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]

/-- Unit Euclidean $L^2$ norm $|\partial_\xi^2 \boldsymbol{r}(\tau, \xi)| = 1$. -/
lemma norm_toLp_secondDeriv_circularVortexRing (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    ‖WithLp.toLp 2 (deriv (deriv (circularVortexRing q R φ₀ β₁ β₂ τ)) ξ)‖ = 1 := by
  rw [VortexFilament.norm_toLp_real, circularVortexRing_unit_curvature, Real.sqrt_one]

/-- Binormal vector
$\partial_\xi \boldsymbol{r} \times \partial_\xi^2 \boldsymbol{r} = \boldsymbol{e}_z$
for `circularVortexRing`. -/
theorem circularVortexRing_binormal (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    deriv (circularVortexRing q R φ₀ β₁ β₂ τ) ξ ⨯₃
      deriv (deriv (circularVortexRing q R φ₀ β₁ β₂ τ)) ξ = eZ := by
  rw [deriv_circularVortexRing_xi, deriv_deriv_circularVortexRing_xi]
  ext i
  fin_cases i
  · simp [cross_apply]
  · simp [cross_apply]
  · simp only [Fin.reduceFinMk, Fin.isValue, eZ_two]
    change (-Real.sin (ξ + φ₀ + β₂ * τ)) * (-Real.sin (ξ + φ₀ + β₂ * τ)) -
        Real.cos (ξ + φ₀ + β₂ * τ) * (-Real.cos (ξ + φ₀ + β₂ * τ)) = 1
    rw [neg_mul_neg, mul_neg, sub_neg_eq_add, ← sq, ← sq, Real.sin_sq_add_cos_sq]

/-- $2\pi$-periodicity in $\xi$ of the circular vortex ring solution `circularVortexRing`. -/
theorem circularVortexRing_periodic (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ τ ξ : ℝ) :
    circularVortexRing q R φ₀ β₁ β₂ τ (ξ + 2 * Real.pi) =
      circularVortexRing q R φ₀ β₁ β₂ τ ξ := by
  rw [circularVortexRing_def, circularVortexRing_def]
  ext i
  fin_cases i
  · change q 0 / R + Real.cos (ξ + 2 * Real.pi + φ₀ + β₂ * τ) =
      q 0 / R + Real.cos (ξ + φ₀ + β₂ * τ)
    rw [show ξ + 2 * Real.pi + φ₀ + β₂ * τ = (ξ + φ₀ + β₂ * τ) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · change q 1 / R + Real.sin (ξ + 2 * Real.pi + φ₀ + β₂ * τ) =
      q 1 / R + Real.sin (ξ + φ₀ + β₂ * τ)
    rw [show ξ + 2 * Real.pi + φ₀ + β₂ * τ = (ξ + φ₀ + β₂ * τ) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  · rfl

/-- `circularVortexRing` is a global solution of the modified local induction equation
`IsModifiedLIESolution` on $\mathbb{R}^2$. -/
theorem isModifiedLIESolution_circularVortexRing (q : Fin 3 → ℝ) (R φ₀ β₁ β₂ : ℝ) :
    IsModifiedLIESolution β₁ β₂ (circularVortexRing q R φ₀ β₁ β₂) := by
  intro τ ξ
  refine ⟨_, _, _, _,
    hasDerivAt_circularVortexRing_tau q R φ₀ β₁ β₂ τ ξ,
    hasDerivAt_circularVortexRing_xi q R φ₀ β₁ β₂ τ ξ,
    hasDerivAt_deriv_circularVortexRing_xi q R φ₀ β₁ β₂ τ ξ,
    hasDerivAt_deriv_deriv_circularVortexRing_xi q R φ₀ β₁ β₂ τ ξ, ?_⟩
  rw [modifiedLIERHS_def]
  have hcurv :
      (![-Real.cos (ξ + φ₀ + β₂ * τ), -Real.sin (ξ + φ₀ + β₂ * τ), 0] : Fin 3 → ℝ) ⬝ᵥ
        ![-Real.cos (ξ + φ₀ + β₂ * τ), -Real.sin (ξ + φ₀ + β₂ * τ), 0] = 1 := by
    simpa [deriv_deriv_circularVortexRing_xi] using
      circularVortexRing_unit_curvature q R φ₀ β₁ β₂ τ ξ
  have hbin :
      (![-Real.sin (ξ + φ₀ + β₂ * τ), Real.cos (ξ + φ₀ + β₂ * τ), 0] : Fin 3 → ℝ) ⨯₃
        ![-Real.cos (ξ + φ₀ + β₂ * τ), -Real.sin (ξ + φ₀ + β₂ * τ), 0] = eZ := by
    simpa [deriv_circularVortexRing_xi, deriv_deriv_circularVortexRing_xi] using
      circularVortexRing_binormal q R φ₀ β₁ β₂ τ ξ
  rw [hcurv, hbin, eZ_def]
  ext i
  fin_cases i <;> dsimp <;> ring

end ModifiedLIE

/-! ### Dimensional Circular Filament, Translational Velocity, and Core Flow -/

section KinematicsAndCoreFlow

/-- Dimensional circular vortex filament
$\boldsymbol{r}_{\mathrm{dim}}(t, s) = R\,\boldsymbol{r}(t / t_0, s / R)$
parametrized by physical time $t$ and arclength $s$. -/
noncomputable def dimCircularFilament (c : VortexFluidConstants) (q : Fin 3 → ℝ)
    (R φ₀ t s : ℝ) : Fin 3 → ℝ :=
  R • circularVortexRing q R φ₀ c.β₁ c.β₂ (t / timeScale c) (s / R)

/-- Unfolding lemma for `dimCircularFilament`. -/
lemma dimCircularFilament_def (c : VortexFluidConstants) (q : Fin 3 → ℝ)
    (R φ₀ t s : ℝ) :
    dimCircularFilament c q R φ₀ t s =
      R • circularVortexRing q R φ₀ c.β₁ c.β₂ (t / timeScale c) (s / R) := by rfl

/-- Componentwise expression for `dimCircularFilament` when $R \neq 0$:
$(q_x + R\cos(s/R + \phi_0 + \beta_2 t / t_0),\, q_y + R\sin(s/R + \phi_0 + \beta_2 t / t_0),\,
q_z + R \beta_1 t / t_0)$. -/
lemma dimCircularFilament_eq (c : VortexFluidConstants) (q : Fin 3 → ℝ)
    {R : ℝ} (hR : R ≠ 0) (φ₀ t s : ℝ) :
    dimCircularFilament c q R φ₀ t s =
      ![q 0 + R * Real.cos (s / R + φ₀ + c.β₂ * (t / timeScale c)),
        q 1 + R * Real.sin (s / R + φ₀ + c.β₂ * (t / timeScale c)),
        q 2 + R * c.β₁ * (t / timeScale c)] := by
  rw [dimCircularFilament_def, circularVortexRing_def]
  ext i
  fin_cases i <;> simp [mul_add, mul_div_cancel₀ _ hR, mul_assoc]

/-- Translational velocity vector $\boldsymbol{u}_v = (\beta_1 R / t_0)\,\boldsymbol{e}_z$
of the circular vortex ring along the $z$-axis. -/
noncomputable def vortexRingVelocity (c : VortexFluidConstants) (R : ℝ) : Fin 3 → ℝ :=
  (c.β₁ * R / timeScale c) • eZ

/-- Unfolding lemma for `vortexRingVelocity`. -/
lemma vortexRingVelocity_def (c : VortexFluidConstants) (R : ℝ) :
    vortexRingVelocity c R = (c.β₁ * R / timeScale c) • eZ := by rfl

/-- Componentwise expression `![0, 0, c.β₁ * R / timeScale c]` for `vortexRingVelocity`. -/
lemma vortexRingVelocity_eq (c : VortexFluidConstants) (R : ℝ) :
    vortexRingVelocity c R = ![0, 0, c.β₁ * R / timeScale c] := by
  rw [vortexRingVelocity_def]
  ext i
  fin_cases i <;> simp

/-- Physical time derivative $\partial_t \boldsymbol{r}_{\mathrm{dim}}(t, s)$ of
`dimCircularFilament`, combining core-rotation velocity and translational velocity
`vortexRingVelocity`. -/
theorem hasDerivAt_dimCircularFilament_t (c : VortexFluidConstants) (q : Fin 3 → ℝ)
    (R φ₀ t s : ℝ) :
    HasDerivAt (fun u ↦ dimCircularFilament c q R φ₀ u s)
      ![-(c.β₂ * R / timeScale c) * Real.sin (s / R + φ₀ + c.β₂ * (t / timeScale c)),
        (c.β₂ * R / timeScale c) * Real.cos (s / R + φ₀ + c.β₂ * (t / timeScale c)),
        c.β₁ * R / timeScale c] t := by
  have hθ : HasDerivAt (fun u ↦ s / R + φ₀ + c.β₂ * (u / timeScale c))
      (c.β₂ / timeScale c) t := by
    have h1 : HasDerivAt (fun u ↦ c.β₂ * (u / timeScale c)) (c.β₂ * (1 / timeScale c)) t :=
      ((hasDerivAt_id' t).div_const (timeScale c)).const_mul c.β₂
    convert h1.const_add (s / R + φ₀) using 1
    ring
  have h0 : HasDerivAt
      (fun u ↦ R * (q 0 / R + Real.cos (s / R + φ₀ + c.β₂ * (u / timeScale c))))
      (-(c.β₂ * R / timeScale c) * Real.sin (s / R + φ₀ + c.β₂ * (t / timeScale c))) t := by
    convert (hθ.cos.const_add (q 0 / R)).const_mul R using 1
    ring
  have h1 : HasDerivAt
      (fun u ↦ R * (q 1 / R + Real.sin (s / R + φ₀ + c.β₂ * (u / timeScale c))))
      ((c.β₂ * R / timeScale c) * Real.cos (s / R + φ₀ + c.β₂ * (t / timeScale c))) t := by
    convert (hθ.sin.const_add (q 1 / R)).const_mul R using 1
    ring
  have h2 : HasDerivAt (fun u ↦ R * (q 2 / R + c.β₁ * (u / timeScale c)))
      (c.β₁ * R / timeScale c) t := by
    have h1' : HasDerivAt (fun u ↦ c.β₁ * (u / timeScale c)) (c.β₁ * (1 / timeScale c)) t :=
      ((hasDerivAt_id' t).div_const (timeScale c)).const_mul c.β₁
    convert (h1'.const_add (q 2 / R)).const_mul R using 1
    ring
  have hfun : (fun u ↦ dimCircularFilament c q R φ₀ u s) =
      fun u ↦
        ![R * (q 0 / R + Real.cos (s / R + φ₀ + c.β₂ * (u / timeScale c))),
          R * (q 1 / R + Real.sin (s / R + φ₀ + c.β₂ * (u / timeScale c))),
          R * (q 2 / R + c.β₁ * (u / timeScale c))] := by
    ext u i
    rw [dimCircularFilament_def, circularVortexRing_def]
    fin_cases i <;> simp
  rw [hfun]
  exact hasDerivAt_vec3 h0 h1 h2

/-- Decomposition of the time derivative of `dimCircularFilament` into azimuthal core rotation
plus translational velocity `vortexRingVelocity`. -/
lemma deriv_dimCircularFilament_t_eq (c : VortexFluidConstants) (q : Fin 3 → ℝ)
    (R φ₀ t s : ℝ) :
    deriv (fun u ↦ dimCircularFilament c q R φ₀ u s) t =
      ![-(c.β₂ * R / timeScale c) * Real.sin (s / R + φ₀ + c.β₂ * (t / timeScale c)),
        (c.β₂ * R / timeScale c) * Real.cos (s / R + φ₀ + c.β₂ * (t / timeScale c)),
        0] + vortexRingVelocity c R := by
  rw [(hasDerivAt_dimCircularFilament_t c q R φ₀ t s).deriv, vortexRingVelocity_eq]
  ext i
  fin_cases i <;> simp

/-- Speed $|\boldsymbol{u}_v| = \beta_1 R / t_0$ of the circular vortex ring. -/
theorem norm_toLp_vortexRingVelocity {c : VortexFluidConstants} (hc : IsPhysicalConstants c)
    {R : ℝ} (hR : 0 < R) :
    ‖WithLp.toLp 2 (vortexRingVelocity c R)‖ = c.β₁ * R / timeScale c := by
  rw [vortexRingVelocity_def, WithLp.toLp_smul, norm_smul, norm_toLp_eZ, mul_one,
    Real.norm_of_nonneg]
  exact div_nonneg (mul_nonneg hc.beta1_pos.le hR.le) (timeScale_pos hc).le

/-- Internal core fluid flow $\Phi = \beta_2 \pi \varrho_0 \mathsf{a}^2 v_0 (R / R_0)$
for core radius $\mathsf{a}$ and ring radius $R$. -/
noncomputable def coreFlow (c : VortexFluidConstants) (a R : ℝ) : ℝ :=
  c.β₂ * Real.pi * c.ρ₀ * a ^ 2 * c.v₀ * (R / c.R₀)

/-- Unfolding lemma for `coreFlow`. -/
lemma coreFlow_def (c : VortexFluidConstants) (a R : ℝ) :
    coreFlow c a R = c.β₂ * Real.pi * c.ρ₀ * a ^ 2 * c.v₀ * (R / c.R₀) := by rfl

/-- Positivity of the core internal flow $\Phi > 0$ for nonzero core radius $\mathsf{a} \neq 0$
and positive ring radius $R > 0$. -/
lemma coreFlow_pos {c : VortexFluidConstants} (hc : IsPhysicalConstants c)
    {a R : ℝ} (ha : a ≠ 0) (hR : 0 < R) :
    0 < coreFlow c a R := by
  rw [coreFlow_def]
  exact mul_pos
    (mul_pos (mul_pos (mul_pos (mul_pos hc.beta2_pos Real.pi_pos) hc.rho_pos)
      (sq_pos_of_ne_zero ha)) hc.v0_pos)
    (div_pos hR hc.R0_pos)

/-- Equivalent form $\Phi = \pi \mathsf{a}^2 \varrho_0 R (\beta_2 / t_0)$ of `coreFlow`
in terms of the rotation frequency $\beta_2 / t_0$. -/
lemma coreFlow_eq_area_mul_freq {c : VortexFluidConstants} (hc : IsPhysicalConstants c)
    (a R : ℝ) :
    coreFlow c a R = Real.pi * a ^ 2 * c.ρ₀ * R * (c.β₂ / timeScale c) := by
  rw [coreFlow_def, timeScale_def]
  have hv : c.v₀ ≠ 0 := hc.v0_pos.ne'
  have hR0 : c.R₀ ≠ 0 := hc.R0_pos.ne'
  field_simp

end KinematicsAndCoreFlow

end Papers.arxiv_2303_05908

end
