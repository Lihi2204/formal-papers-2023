module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Nöldner, Martin Burger, Harald
   Garcke, "Sharp interface analysis of a diffuse interface model for cell blebbing with linker
   dynamics", arXiv:2302.04612, https://arxiv.org/abs/2302.04612. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04612.MomentumLimit
public import Papers.arxiv_2302_04612.PhaseFieldEvolutionLimit
public import Papers.arxiv_2302_04612.PointwiseStressJumps
public import Papers.arxiv_2302_04612.SharpLimit
public import Papers.arxiv_2302_04612.SpeciesLimit

/-!
# Complete Sharp-Interface PDE System and Full-System Asymptotic Limit

Formalization and full synthesis of the sharp-interface limit PDE system
(`equ:modelling:sharp interface system`, L1195–1343 and L9209–9214) of Nöldner–Burger–Garcke
(`arXiv:2302.04612v1`) in $\mathbb{R}^3$, proved under standard Lean axioms.

## Main declarations

- **Complete sharp-interface PDE system**: `IsSharpInterfaceSolution`,
  `isSharpInterfaceSolution_iff`, `sharpInterfaceLimit_fullSystem`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`):
- Full sharp-interface PDE system (Section 2.2, L1195–1343; Section 4, L9209–9214):
  `IsSharpInterfaceSolution`, `isSharpInterfaceSolution_iff`, `sharpInterfaceLimit_fullSystem`.

## Formalization notes

- **L7835, L7861, L8518–8635, L9148–9180**: Using exact equipartition $\frac{1}{2}(q')^2 + W(q) =
  (q')^2$, all sharp coupling jump functionals carry uniform sharp prefactor $Z^2$, and the species
  curvature dilution factor in `IsSharpSpeciesEvolution` equals $1$ rather than $2/3$.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff ENNReal Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "N0" => 𝓝[>] (0 : ℝ)

/-! ### Complete sharp-interface PDE system and full-system asymptotic limit -/

section FullSharpInterfaceSystem

/-- Complete sharp-interface free-boundary PDE system (`equ:modelling:sharp interface system`,
L1195–1343) at time `t` on $\Omega$ with membrane $\Gamma = \{d_M(t) = 0\}$ and cortex
$\Sigma = \{d_C(t) = 0\}$, incorporating the sharp surface tension constants $C_{\beta} =
\frac{1}{2}\beta Z$, $C_{\gamma} = \gamma Z$, and the sharp coupling prefactor $Z^2$. -/
def IsSharpInterfaceSolution (Ω : Set E3) (ρ η βM γM βC γC Da Di k : ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) (r₀ : E3 → ℝ) (dM dC : ℝ → E3 → ℝ)
    (v₀ vM_plus vM_minus vC_plus vC_minus : ℝ → E3 → E3)
    (p₀ pM_plus pM_minus pC_plus pC_minus ρa₀ ρi₀ : ℝ → E3 → ℝ) (t : ℝ) : Prop :=
  let G := levelSet (dM t) 0
  let S := levelSet (dC t) 0
  let Z := PhaseField.surfaceTensionConst
  let cZ : E3 → E3 → ℝ → E3 → ℝ := fun x y r ν ↦ Z ^ 2 * c x y r ν
  IsSharpBulkNavierStokes Ω G S ρ η v₀ p₀ t ∧
    (∀ x ∈ frontier Ω, v₀ t x = 0) ∧
    HasNoVelocityJump G (dM t) (v₀ t) ∧
    HasNoVelocityJump S (dC t) (v₀ t) ∧
    (∀ y ∈ G,
      Tendsto (fun s : ℝ ↦ matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dM t) y s))
          (gradient (dM t) y) -
        matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dM t) y (-s)))
          (gradient (dM t) y))
        N0 (𝓝 (sharpStressJump η (dM t) (vM_plus t) (vM_minus t) (pM_plus t) (pM_minus t) y)) ∧
      -sharpStressJump η (dM t) (vM_plus t) (vM_minus t) (pM_plus t) (pM_minus t) y =
        sharpMembrJumpRHS (βM * Z / 2) (γM * Z) S cZ (dM t) (dC t) (ρa₀ t) y) ∧
    (∀ x ∈ S,
      Tendsto (fun s : ℝ ↦ matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dC t) x s))
          (gradient (dC t) x) -
        matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dC t) x (-s)))
          (gradient (dC t) x))
        N0 (𝓝 (sharpStressJump η (dC t) (vC_plus t) (vC_minus t) (pC_plus t) (pC_minus t) x)) ∧
      -sharpStressJump η (dC t) (vC_plus t) (vC_minus t) (pC_plus t) (pC_minus t) x =
        sharpCortexJumpRHS (βC * Z / 2) (γC * Z) G cZ (dC t) (ρa₀ t) x) ∧
    IsNormalVelocityEvolution G dM v₀ t ∧
    IsNormalVelocityEvolution S dC v₀ t ∧
    IsSharpSpeciesEvolution S Da dC v₀ ρa₀
      (fun x ↦ linkerReaction k r₀ (ρa₀ t) (ρi₀ t) x) t ∧
    IsSharpSpeciesEvolution S Di dC v₀ ρi₀
      (fun x ↦ -linkerReaction k r₀ (ρa₀ t) (ρi₀ t) x) t

@[simp, grind =]
theorem isSharpInterfaceSolution_iff (Ω : Set E3) (ρ η βM γM βC γC Da Di k : ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) (r₀ : E3 → ℝ) (dM dC : ℝ → E3 → ℝ)
    (v₀ vM_plus vM_minus vC_plus vC_minus : ℝ → E3 → E3)
    (p₀ pM_plus pM_minus pC_plus pC_minus ρa₀ ρi₀ : ℝ → E3 → ℝ) (t : ℝ) :
    IsSharpInterfaceSolution Ω ρ η βM γM βC γC Da Di k c r₀ dM dC
        v₀ vM_plus vM_minus vC_plus vC_minus p₀ pM_plus pM_minus pC_plus pC_minus ρa₀ ρi₀ t ↔
      IsSharpBulkNavierStokes Ω (levelSet (dM t) 0) (levelSet (dC t) 0) ρ η v₀ p₀ t ∧
        (∀ x ∈ frontier Ω, v₀ t x = 0) ∧
        HasNoVelocityJump (levelSet (dM t) 0) (dM t) (v₀ t) ∧
        HasNoVelocityJump (levelSet (dC t) 0) (dC t) (v₀ t) ∧
        (∀ y ∈ levelSet (dM t) 0,
          Tendsto (fun s : ℝ ↦ matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dM t) y s))
              (gradient (dM t) y) -
            matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dM t) y (-s)))
              (gradient (dM t) y))
            N0 (𝓝 (sharpStressJump η (dM t) (vM_plus t) (vM_minus t) (pM_plus t)
              (pM_minus t) y)) ∧
          -sharpStressJump η (dM t) (vM_plus t) (vM_minus t) (pM_plus t) (pM_minus t) y =
            sharpMembrJumpRHS (βM * PhaseField.surfaceTensionConst / 2)
              (γM * PhaseField.surfaceTensionConst) (levelSet (dC t) 0)
              (fun x y r ν ↦ PhaseField.surfaceTensionConst ^ 2 * c x y r ν)
              (dM t) (dC t) (ρa₀ t) y) ∧
        (∀ x ∈ levelSet (dC t) 0,
          Tendsto (fun s : ℝ ↦ matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dC t) x s))
              (gradient (dC t) x) -
            matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dC t) x (-s)))
              (gradient (dC t) x))
            N0 (𝓝 (sharpStressJump η (dC t) (vC_plus t) (vC_minus t) (pC_plus t)
              (pC_minus t) x)) ∧
          -sharpStressJump η (dC t) (vC_plus t) (vC_minus t) (pC_plus t) (pC_minus t) x =
            sharpCortexJumpRHS (βC * PhaseField.surfaceTensionConst / 2)
              (γC * PhaseField.surfaceTensionConst) (levelSet (dM t) 0)
              (fun x y r ν ↦ PhaseField.surfaceTensionConst ^ 2 * c x y r ν)
              (dC t) (ρa₀ t) x) ∧
        IsNormalVelocityEvolution (levelSet (dM t) 0) dM v₀ t ∧
        IsNormalVelocityEvolution (levelSet (dC t) 0) dC v₀ t ∧
        IsSharpSpeciesEvolution (levelSet (dC t) 0) Da dC v₀ ρa₀
          (fun x ↦ linkerReaction k r₀ (ρa₀ t) (ρi₀ t) x) t ∧
        IsSharpSpeciesEvolution (levelSet (dC t) 0) Di dC v₀ ρi₀
          (fun x ↦ -linkerReaction k r₀ (ρa₀ t) (ρi₀ t) x) t := Iff.rfl

/-- **Main sharp-interface limit theorem (`Section 4`, L9209–9214)**: combining the outer
Navier–Stokes limit (`isSharpBulkNavierStokes_of_outerLimit`), boundary no-slip limit, inner
velocity matching (`hasNoVelocityJump_of_inner_matching`), pointwise membrane and cortex normal
stress-jump balances (`membr_variational_stress_jump_balance`,
`cortex_variational_stress_jump_balance`), phase-field Hamilton–Jacobi limits
(`membr_and_cortex_hamiltonJacobi_limit`), and linker reaction–diffusion limits
(`sharp_species_evolution_limit` + `reaction_inner_isBigO`) shows that the leading-order limits
satisfy `IsSharpInterfaceSolution`. -/
theorem sharpInterfaceLimit_fullSystem
    {Ω : Set E3} {ρ η βM γM βC γC Da Di k t δM δM₀ δC δC₀ αM αC z_ev : ℝ}
    (hδM : 0 < δM) (hδM₀ : δM < δM₀) (hδC : 0 < δC) (hδC₀ : δC < δC₀)
    (hαM : 0 < αM) (hαC : 0 < αC)
    {c : E3 → E3 → ℝ → E3 → ℝ} (hc : ContDiff ℝ 2 (fun p : E3 × E3 × ℝ × E3 ↦
      c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {r_func : ℝ × E3 → ℝ}
    {dM dC : ℝ → E3 → ℝ}
    (hdM_cont : Continuous (dM t)) (hdM_C4 : ContDiffOn ℝ 4 (dM t) (openTube (dM t) δM₀))
    (hdM_eik : IsEikonalOn (dM t) (openTube (dM t) δM₀))
    (hdM_comp : IsCompact (levelSet (dM t) 0))
    (hdC_cont : Continuous (dC t)) (hdC_C4 : ContDiffOn ℝ 4 (dC t) (openTube (dC t) δC₀))
    (hdC_eik : IsEikonalOn (dC t) (openTube (dC t) δC₀))
    (hdC_comp : IsCompact (levelSet (dC t) 0))
    (hdM_t : ∀ w ∈ openTube (dM t) δM, DifferentiableAt ℝ (fun s ↦ dM s w) t)
    (hdC_t : ∀ w ∈ openTube (dC t) δC, DifferentiableAt ℝ (fun s ↦ dC s w) t)
    (hVM_diff : ∀ y ∈ levelSet (dM t) 0, DifferentiableAt ℝ (normalVelocity dM t) y)
    (hVC_diff : ∀ x ∈ levelSet (dC t) 0, DifferentiableAt ℝ (normalVelocity dC t) x)
    {mM mC : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ → E3 → E3} {p φ ψ ρa ρi : ℝ → ℝ → E3 → ℝ}
    {v₀ vM_plus vM_minus vC_plus vC_minus : ℝ → E3 → E3}
    {p₀ pM_plus pM_minus pC_plus pC_minus ρa₀ ρi₀ : ℝ → E3 → ℝ}
    {l2GradM l2GradC : ℝ → E3 → ℝ}
    -- Outer bulk Navier-Stokes and boundary no-slip
    (hmom : ∀ᶠ ε in N0,
      IsPhaseFieldMomentumBalance Ω ρ η βM γM βC γC ε c (v ε) (p ε) (φ ε) (ψ ε) (ρa ε) t)
    (hinc : ∀ᶠ ε in N0, IsIncompressibleOn Ω (v ε t))
    (hacc : ∀ x ∈ Ω \ (levelSet (dM t) 0 ∪ levelSet (dC t) 0),
      Tendsto (fun ε : ℝ ↦ convectiveAccel (v ε) t x) N0 (𝓝 (convectiveAccel v₀ t x)))
    (hstress : ∀ x ∈ Ω \ (levelSet (dM t) 0 ∪ levelSet (dC t) 0),
      Tendsto (fun ε : ℝ ↦ matrixDiv (cauchyStress η (v ε t) (p ε t)) x) N0
        (𝓝 (matrixDiv (cauchyStress η (v₀ t) (p₀ t)) x)))
    (hdiv : ∀ x ∈ Ω \ (levelSet (dM t) 0 ∪ levelSet (dC t) 0),
      Tendsto (fun ε : ℝ ↦ euclideanDiv (v ε t) x) N0 (𝓝 (euclideanDiv (v₀ t) x)))
    (hpure : ∀ x ∈ Ω \ (levelSet (dM t) 0 ∪ levelSet (dC t) 0), ∀ᶠ ε in N0,
      ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
        ContinuousOn (φ ε t) U ∧ (∀ y ∈ U, φ ε t y = 1 ∨ φ ε t y = -1) ∧
        ContinuousOn (ψ ε t) U ∧ (∀ y ∈ U, ψ ε t y = 1 ∨ ψ ε t y = -1))
    (hv_bdry : ∀ x ∈ frontier Ω, (∀ᶠ ε in N0, v ε t x = 0) ∧
      Tendsto (fun ε : ℝ ↦ v ε t x) N0 (𝓝 (v₀ t x)))
    -- Inner velocity continuity and normal-ray Cauchy traction traces
    {vM_in vC_in : E3 → ℝ → E3}
    (hvM_ray_p : ∀ y ∈ levelSet (dM t) 0,
      Tendsto (fun s : ℝ ↦ v₀ t (normalRay (dM t) y s)) N0 (𝓝 (vM_plus t y)))
    (hvM_ray_m : ∀ y ∈ levelSet (dM t) 0,
      Tendsto (fun s : ℝ ↦ v₀ t (normalRay (dM t) y s)) (𝓝[<] 0) (𝓝 (vM_minus t y)))
    (hvM_const : ∀ y ∈ levelSet (dM t) 0, ∀ z₁ z₂ : ℝ, vM_in y z₁ = vM_in y z₂)
    (hvM_top : ∀ y ∈ levelSet (dM t) 0, Tendsto (vM_in y) atTop (𝓝 (vM_plus t y)))
    (hvM_bot : ∀ y ∈ levelSet (dM t) 0, Tendsto (vM_in y) atBot (𝓝 (vM_minus t y)))
    (hvM_trace : ∀ y ∈ levelSet (dM t) 0, v₀ t y = vM_plus t y)
    (hvC_ray_p : ∀ x ∈ levelSet (dC t) 0,
      Tendsto (fun s : ℝ ↦ v₀ t (normalRay (dC t) x s)) N0 (𝓝 (vC_plus t x)))
    (hvC_ray_m : ∀ x ∈ levelSet (dC t) 0,
      Tendsto (fun s : ℝ ↦ v₀ t (normalRay (dC t) x s)) (𝓝[<] 0) (𝓝 (vC_minus t x)))
    (hvC_const : ∀ x ∈ levelSet (dC t) 0, ∀ z₁ z₂ : ℝ, vC_in x z₁ = vC_in x z₂)
    (hvC_top : ∀ x ∈ levelSet (dC t) 0, Tendsto (vC_in x) atTop (𝓝 (vC_plus t x)))
    (hvC_bot : ∀ x ∈ levelSet (dC t) 0, Tendsto (vC_in x) atBot (𝓝 (vC_minus t x)))
    (hvC_trace : ∀ x ∈ levelSet (dC t) 0, v₀ t x = vC_plus t x)
    (hTM_p : ∀ y ∈ levelSet (dM t) 0, Tendsto
      (fun s : ℝ ↦ matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dM t) y s))
        (gradient (dM t) y))
      N0 (𝓝 (matVecMul (cauchyStress η (vM_plus t) (pM_plus t) y) (gradient (dM t) y))))
    (hTM_m : ∀ y ∈ levelSet (dM t) 0, Tendsto
      (fun s : ℝ ↦ matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dM t) y (-s)))
        (gradient (dM t) y))
      N0 (𝓝 (matVecMul (cauchyStress η (vM_minus t) (pM_minus t) y) (gradient (dM t) y))))
    (hTC_p : ∀ x ∈ levelSet (dC t) 0, Tendsto
      (fun s : ℝ ↦ matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dC t) x s))
        (gradient (dC t) x))
      N0 (𝓝 (matVecMul (cauchyStress η (vC_plus t) (pC_plus t) x) (gradient (dC t) x))))
    (hTC_m : ∀ x ∈ levelSet (dC t) 0, Tendsto
      (fun s : ℝ ↦ matVecMul (cauchyStress η (v₀ t) (p₀ t) (normalRay (dC t) x (-s)))
        (gradient (dC t) x))
      N0 (𝓝 (matVecMul (cauchyStress η (vC_minus t) (pC_minus t) x) (gradient (dC t) x))))
    (hvMp_C1 : ContDiffOn ℝ 1 (vM_plus t) (openTube (dM t) δM))
    (hvMm_C1 : ContDiffOn ℝ 1 (vM_minus t) (openTube (dM t) δM))
    (hpMp_c : ContinuousOn (pM_plus t) (openTube (dM t) δM))
    (hpMm_c : ContinuousOn (pM_minus t) (openTube (dM t) δM))
    (hvCp_C1 : ContDiffOn ℝ 1 (vC_plus t) (openTube (dC t) δC))
    (hvCm_C1 : ContDiffOn ℝ 1 (vC_minus t) (openTube (dC t) δC))
    (hpCp_c : ContinuousOn (pC_plus t) (openTube (dC t) δC))
    (hpCm_c : ContinuousOn (pC_minus t) (openTube (dC t) δC))
    -- Membrane and cortex stress-jump inner matching hypotheses
    {p_gC p_M p_gM p_C p_auxM p_auxC p_remWM p_remGM p_remWC p_remGC : ℝ → ℝ}
    (hp_gC_meas : Measurable p_gC) (hp_gC_int : Integrable p_gC)
    (hp_M_meas : Measurable p_M) (hp_M_int : Integrable p_M)
    (hp_gM_meas : Measurable p_gM) (hp_gM_int : Integrable p_gM)
    (hp_C_meas : Measurable p_C) (hp_C_int : Integrable p_C)
    (hp_auxM_meas : Measurable p_auxM) (hp_auxM_int : Integrable p_auxM)
    (hp_auxC_meas : Measurable p_auxC) (hp_auxC_int : Integrable p_auxC)
    (hp_remWM_meas : Measurable p_remWM) (hp_remWM_int : Integrable p_remWM)
    (hp_remGM_meas : Measurable p_remGM) (hp_remGM_int : Integrable p_remGM)
    (hp_remWC_meas : Measurable p_remWC) (hp_remWC_int : Integrable p_remWC)
    (hp_remGC_meas : Measurable p_remGC) (hp_remGC_int : Integrable p_remGC)
    {τM dτM τC dτC : E3 × ℝ → E3} {p_τM p_τC : ℝ → ℝ}
    (hdτM_cont : ContinuousOn dτM (openTube (dM t) δM₀ ×ˢ univ))
    (hτM_deriv : ∀ y ∈ levelSet (dM t) 0, ∀ z : ℝ, HasDerivAt (fun s ↦ τM (y, s)) (dτM (y, z)) z)
    (hp_τM_meas : Measurable p_τM) (hp_τM_int : Integrable p_τM)
    (hdτM_le : ∀ y ∈ levelSet (dM t) 0, ∀ z : ℝ, ‖dτM (y, z)‖ ≤ p_τM z)
    (hτM_top : ∀ y ∈ levelSet (dM t) 0, Tendsto (fun z ↦ τM (y, z)) atTop
      (𝓝 (matVecMul (cauchyStress η (vM_plus t) (pM_plus t) y) (gradient (dM t) y))))
    (hτM_bot : ∀ y ∈ levelSet (dM t) 0, Tendsto (fun z ↦ τM (y, z)) atBot
      (𝓝 (matVecMul (cauchyStress η (vM_minus t) (pM_minus t) y) (gradient (dM t) y))))
    (hdτC_cont : ContinuousOn dτC (openTube (dC t) δC₀ ×ˢ univ))
    (hτC_deriv : ∀ x ∈ levelSet (dC t) 0, ∀ z : ℝ, HasDerivAt (fun s ↦ τC (x, s)) (dτC (x, z)) z)
    (hp_τC_meas : Measurable p_τC) (hp_τC_int : Integrable p_τC)
    (hdτC_le : ∀ x ∈ levelSet (dC t) 0, ∀ z : ℝ, ‖dτC (x, z)‖ ≤ p_τC z)
    (hτC_top : ∀ x ∈ levelSet (dC t) 0, Tendsto (fun z ↦ τC (x, z)) atTop
      (𝓝 (matVecMul (cauchyStress η (vC_plus t) (pC_plus t) x) (gradient (dC t) x))))
    (hτC_bot : ∀ x ∈ levelSet (dC t) 0, Tendsto (fun z ↦ τC (x, z)) atBot
      (𝓝 (matVecMul (cauchyStress η (vC_minus t) (pC_minus t) x) (gradient (dC t) x))))
    {rem_gC rem_curvM rem_gradM rem_WM rem_GM rem_gM rem_curvC rem_gradC rem_WC rem_GC :
      ℝ → E3 → ℝ}
    {q_auxM q_auxC : E3 × ℝ → ℝ}
    (hqM_cont : ContinuousOn (fun p : E3 × ℝ ↦
      -(linearizedAllenCahnOp (fun s ↦ q_auxM (p.1, s)) p.2) * optimalProfileDeriv p.2)
      (openTube (dM t) δM₀ ×ˢ univ))
    (hqM_le : ∀ y ∈ levelSet (dM t) 0, ∀ z : ℝ,
      |-(linearizedAllenCahnOp (fun s ↦ q_auxM (y, s)) z) * optimalProfileDeriv z| ≤ p_auxM z)
    (hqM_int_zero : ∀ y ∈ levelSet (dM t) 0,
      (∀ z : ℝ, DifferentiableAt ℝ (fun s ↦ q_auxM (y, s)) z) ∧
        (∀ z : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ q_auxM (y, s))) z) ∧
        Integrable (fun z ↦ deriv (deriv (fun s ↦ q_auxM (y, s))) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_auxM (y, s)) z * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_auxM (y, s)) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ q_auxM (y, z) * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ q_auxM (y, z) * optimalProfileDeriv3 z) ∧
        Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * q_auxM (y, z) *
          optimalProfileDeriv z))
    (hqC_cont : ContinuousOn (fun p : E3 × ℝ ↦
      -(linearizedAllenCahnOp (fun s ↦ q_auxC (p.1, s)) p.2) * optimalProfileDeriv p.2)
      (openTube (dC t) δC₀ ×ˢ univ))
    (hqC_le : ∀ x ∈ levelSet (dC t) 0, ∀ z : ℝ,
      |-(linearizedAllenCahnOp (fun s ↦ q_auxC (x, s)) z) * optimalProfileDeriv z| ≤ p_auxC z)
    (hqC_int_zero : ∀ x ∈ levelSet (dC t) 0,
      (∀ z : ℝ, DifferentiableAt ℝ (fun s ↦ q_auxC (x, s)) z) ∧
        (∀ z : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ q_auxC (x, s))) z) ∧
        Integrable (fun z ↦ deriv (deriv (fun s ↦ q_auxC (x, s))) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_auxC (x, s)) z * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_auxC (x, s)) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ q_auxC (x, z) * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ q_auxC (x, z) * optimalProfileDeriv3 z) ∧
        Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * q_auxC (x, z) *
          optimalProfileDeriv z))
    (hgC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      glEnergyDensity ε (ψ ε t) x = ε⁻¹ * optimalProfileDeriv (dC t x / ε) ^ 2 + rem_gC ε x)
    (hrem_gC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gC ε) (openTube (dC t) δC))
    (hrem_gC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      |rem_gC ε x| ≤ C₁ * |p_gC (dC t x / ε)| + C₂ * ε)
    (hgC_decompC : ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      glEnergyDensity ε (ψ ε t) x = ε⁻¹ * optimalProfileDeriv (dC t x / ε) ^ 2 + rem_gC ε x)
    (hrem_gC_bddC : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      |rem_gC ε x| ≤ C₁ * |p_C (dC t x / ε)| + C₂ * ε)
    (hgM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube (dM t) δM,
      glEnergyDensity ε (φ ε t) y = ε⁻¹ * optimalProfileDeriv (dM t y / ε) ^ 2 + rem_gM ε y)
    (hrem_gM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gM ε) (openTube (dM t) δM))
    (hrem_gM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube (dM t) δM,
      |rem_gM ε y| ≤ C₁ * |p_gM (dM t y / ε)| + C₂ * ε)
    (hρa_cont : ∀ᶠ ε in N0, ContinuousOn (ρa ε t) (openTube (dC t) δC))
    (hρa_C1 : ∀ᶠ ε in N0, ContDiffOn ℝ 1 (ρa ε t) (openTube (dC t) δC))
    (hρa_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC, |ρa ε t x| ≤ R_ρ)
    (hρa_lim : ∀ x₀ ∈ levelSet (dC t) 0,
      Tendsto (fun q : ℝ × E3 ↦ ρa q.1 t q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (ρa₀ t x₀)))
    (hρa₀_C1 : ContDiffOn ℝ 1 (ρa₀ t) (openTube (dC t) δC₀))
    (horth : ∀ x ∈ levelSet (dC t) 0, ⟪gradient (ρa₀ t) x, gradient (dC t) x⟫ = 0)
    (hρa_tgrad_bdd : ∃ R_gρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      ‖matVecMul (pfTangentProj (ψ ε t) x) (gradient (ρa ε t) x)‖ ≤ R_gρ)
    (hρa_tgrad_lim : ∀ x₀ ∈ levelSet (dC t) 0, Tendsto (fun q : ℝ × E3 ↦
      matVecMul (pfTangentProj (ψ q.1 t) q.2) (gradient (ρa q.1 t) q.2))
      (N0 ×ˢ 𝓝 x₀) (𝓝 (tangentialGrad (dC t) (ρa₀ t) x₀)))
    (hψ_reg : ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      ContDiffAt ℝ 2 (ψ ε t) x ∧ gradient (ψ ε t) x ≠ 0 ∧ DifferentiableAt ℝ (ρa ε t) x)
    (hψ_grad_cont : ∀ᶠ ε in N0, ContinuousOn (gradient (ψ ε t)) (openTube (dC t) δC))
    (hJν_cont : ∀ᶠ ε in N0,
      ContinuousOn (ambientJacobianMat (pfUnitNormal (ψ ε t))) (openTube (dC t) δC))
    (hJν_bdd : ∃ R_J ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      ‖ambientJacobianMat (pfUnitNormal (ψ ε t)) x‖ ≤ R_J)
    (hJν_lim : ∀ x₀ ∈ levelSet (dC t) 0, Tendsto (fun q : ℝ × E3 ↦
      ambientJacobianMat (pfUnitNormal (ψ q.1 t)) q.2) (N0 ×ˢ 𝓝 x₀)
      (𝓝 (euclideanHessian (dC t) x₀)))
    (hrem_ρ : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      |ε * ‖gradient (ψ ε t) x‖ * ⟪gradient (ρa ε t) x, gradient (ψ ε t) x⟫| ≤
        C₁ * |p_C (dC t x / ε)| + C₂ * ε)
    (hrem_Jν : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      ‖(ε * ‖gradient (ψ ε t) x‖) •
        matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε t)) x) (gradient (ψ ε t) x)‖ ≤
        C₁ * |p_C (dC t x / ε)| + C₂ * ε)
    (hνC_cont : ∀ ε > 0, ContinuousOn (pfUnitNormal (ψ ε t)) (openTube (dC t) δC))
    (hνC_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube (dC t) δC, ‖pfUnitNormal (ψ ε t) x‖ ≤ Mν)
    (hνC_lim : ∀ x₀ ∈ levelSet (dC t) 0,
      Tendsto (fun q : ℝ × E3 ↦ pfUnitNormal (ψ q.1 t) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (gradient (dC t) x₀)))
    (hνM_cont : ∀ ε > 0, ContinuousOn (pfUnitNormal (φ ε t)) (openTube (dM t) δM))
    (hνM_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ y ∈ openTube (dM t) δM, ‖pfUnitNormal (φ ε t) y‖ ≤ Mν)
    (hνM_lim : ∀ y₀ ∈ levelSet (dM t) 0,
      Tendsto (fun r : ℝ × E3 ↦ pfUnitNormal (φ r.1 t) r.2) (N0 ×ˢ 𝓝 y₀) (𝓝 (gradient (dM t) y₀)))
    (hcurvM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube (dM t) δM,
      pfMeanCurv ε (φ ε t) y = ε⁻¹ * optimalProfileDeriv (dM t y / ε) ^ 2 * extMeanCurv (dM t) y +
        rem_curvM ε y)
    (hrem_curvM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvM ε) (openTube (dM t) δM))
    (hrem_curvM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube (dM t) δM,
      |rem_curvM ε y| ≤ C₁ * |p_M (dM t y / ε)| + C₂ * ε)
    (hgradM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube (dM t) δM,
      ε * ‖gradient (φ ε t) y‖ ^ 2 = ε⁻¹ * optimalProfileDeriv (dM t y / ε) ^ 2 + rem_gradM ε y)
    (hrem_gradM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gradM ε) (openTube (dM t) δM))
    (hrem_gradM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube (dM t) δM,
      |rem_gradM ε y| ≤ C₁ * |p_M (dM t y / ε)| + C₂ * ε)
    (hcurvC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      pfMeanCurv ε (ψ ε t) x = ε⁻¹ * optimalProfileDeriv (dC t x / ε) ^ 2 * extMeanCurv (dC t) x +
        rem_curvC ε x)
    (hrem_curvC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvC ε) (openTube (dC t) δC))
    (hrem_curvC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      |rem_curvC ε x| ≤ C₁ * |p_C (dC t x / ε)| + C₂ * ε)
    (hgradC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      ε * ‖gradient (ψ ε t) x‖ ^ 2 = ε⁻¹ * optimalProfileDeriv (dC t x / ε) ^ 2 + rem_gradC ε x)
    (hrem_gradC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gradC ε) (openTube (dC t) δC))
    (hrem_gradC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      |rem_gradC ε x| ≤ C₁ * |p_C (dC t x / ε)| + C₂ * ε)
    {CWM₁ CWM₂ CGM₁ CGM₂ CWC₁ CWC₂ CGC₁ CGC₂ : ℝ}
    (hremWM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_WM ε) (openTube (dM t) δM))
    (hremWM_le : ∀ᶠ ε in N0, ∀ y ∈ openTube (dM t) δM,
      |rem_WM ε y| ≤ CWM₁ * |p_remWM (dM t y / ε)| + CWM₂ * ε)
    (hremGM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_GM ε) (openTube (dM t) δM))
    (hremGM_le : ∀ᶠ ε in N0, ∀ y ∈ openTube (dM t) δM,
      |rem_GM ε y| ≤ CGM₁ * |p_remGM (dM t y / ε)| + CGM₂ * ε)
    (hremWC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_WC ε) (openTube (dC t) δC))
    (hremWC_le : ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      |rem_WC ε x| ≤ CWC₁ * |p_remWC (dC t x / ε)| + CWC₂ * ε)
    (hremGC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_GC ε) (openTube (dC t) δC))
    (hremGC_le : ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
      |rem_GC ε x| ≤ CGC₁ * |p_remGC (dC t x / ε)| + CGC₂ * ε)
    (hWM_decomp : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube (dM t) δM) →
      ∀ᶠ ε in N0, ∀ x ∈ openTube (dM t) δM,
        l2GradWillmore βM ε (φ ε t) x * ⟪gradient (φ ε t) x, ξ x⟫ =
          βM * ε⁻¹ *
            ((-optimalProfileDeriv (dM t x / ε) ^ 2 *
                surfaceLaplacian (dM t) (extMeanCurv (dM t)) x +
              2 * extMeanCurv (dM t) x *
                deriv (fun s : ℝ ↦
                  -(extMeanCurv (dM t) (closestPointMap (dM t) x) ^ 2 -
                    4 * extGaussCurv (dM t) (closestPointMap (dM t) x)) * PhaseField.wangProfile s)
                  (dM t x / ε) * optimalProfileDeriv (dM t x / ε) +
              (optimalProfileDeriv (dM t x / ε) ^ 2 *
                  (extMeanCurv (dM t) x * (extMeanCurv (dM t) x ^ 2 - 2 * extGaussCurv (dM t) x)) +
                2 * (dM t x / ε) * optimalProfileDeriv2 (dM t x / ε) *
                  optimalProfileDeriv (dM t x / ε) *
                  (extMeanCurv (dM t) (closestPointMap (dM t) x) *
                    (extMeanCurv (dM t) (closestPointMap (dM t) x) ^ 2 -
                      2 * extGaussCurv (dM t) (closestPointMap (dM t) x)))) +
              (-2 * optimalProfileDeriv (dM t x / ε) ^ 2 *
                  (extMeanCurv (dM t) x ^ 3 - 3 * extMeanCurv (dM t) x * extGaussCurv (dM t) x) -
                4 * (dM t x / ε) * optimalProfileDeriv2 (dM t x / ε) *
                  optimalProfileDeriv (dM t x / ε) *
                  (extMeanCurv (dM t) (closestPointMap (dM t) x) ^ 3 -
                    3 * extMeanCurv (dM t) (closestPointMap (dM t) x) *
                      extGaussCurv (dM t) (closestPointMap (dM t) x))) -
              linearizedAllenCahnOp (fun s ↦ q_auxM (closestPointMap (dM t) x, s)) (dM t x / ε) *
                optimalProfileDeriv (dM t x / ε)) * ⟪pfUnitNormal (φ ε t) x, ξ x⟫) +
            rem_WM ε x)
    (hGLM_decomp : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube (dM t) δM) →
      ∀ᶠ ε in N0, ∀ x ∈ openTube (dM t) δM,
        l2GradGL γM ε (φ ε t) x * ⟪gradient (φ ε t) x, ξ x⟫ =
          ε⁻¹ * optimalProfileDeriv (dM t x / ε) ^ 2 *
              (γM * extMeanCurv (dM t) x * ⟪pfUnitNormal (φ ε t) x, ξ x⟫) +
            rem_GM ε x)
    (hmatchM : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube (dM t) δM) →
      ∀ᶠ ε in N0,
        ε⁻¹ * ∫ x in openTube (dM t) δM, ⟪-dτM (closestPointMap (dM t) x, dM t x / ε), ξ x⟫ =
          (∫ x in openTube (dM t) δM,
              l2GradWillmore βM ε (φ ε t) x * ⟪gradient (φ ε t) x, ξ x⟫) +
            (∫ x in openTube (dM t) δM, l2GradGL γM ε (φ ε t) x * ⟪gradient (φ ε t) x, ξ x⟫) +
            membrCouplingPairingA (openTube (dM t) δM) (openTube (dC t) δC) ε c
              (φ ε t) (ψ ε t) (ρa ε t) ξ +
            membrCouplingPairingB (openTube (dM t) δM) (openTube (dC t) δC) ε c
              (φ ε t) (ψ ε t) (ρa ε t) ξ)
    (hWC_decomp : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube (dC t) δC) →
      ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
        l2GradWillmore βC ε (ψ ε t) x * ⟪gradient (ψ ε t) x, ξ x⟫ =
          βC * ε⁻¹ *
            ((-optimalProfileDeriv (dC t x / ε) ^ 2 *
                surfaceLaplacian (dC t) (extMeanCurv (dC t)) x +
              2 * extMeanCurv (dC t) x *
                deriv (fun s : ℝ ↦
                  -(extMeanCurv (dC t) (closestPointMap (dC t) x) ^ 2 -
                    4 * extGaussCurv (dC t) (closestPointMap (dC t) x)) * PhaseField.wangProfile s)
                  (dC t x / ε) * optimalProfileDeriv (dC t x / ε) +
              (optimalProfileDeriv (dC t x / ε) ^ 2 *
                  (extMeanCurv (dC t) x * (extMeanCurv (dC t) x ^ 2 - 2 * extGaussCurv (dC t) x)) +
                2 * (dC t x / ε) * optimalProfileDeriv2 (dC t x / ε) *
                  optimalProfileDeriv (dC t x / ε) *
                  (extMeanCurv (dC t) (closestPointMap (dC t) x) *
                    (extMeanCurv (dC t) (closestPointMap (dC t) x) ^ 2 -
                      2 * extGaussCurv (dC t) (closestPointMap (dC t) x)))) +
              (-2 * optimalProfileDeriv (dC t x / ε) ^ 2 *
                  (extMeanCurv (dC t) x ^ 3 - 3 * extMeanCurv (dC t) x * extGaussCurv (dC t) x) -
                4 * (dC t x / ε) * optimalProfileDeriv2 (dC t x / ε) *
                  optimalProfileDeriv (dC t x / ε) *
                  (extMeanCurv (dC t) (closestPointMap (dC t) x) ^ 3 -
                    3 * extMeanCurv (dC t) (closestPointMap (dC t) x) *
                      extGaussCurv (dC t) (closestPointMap (dC t) x))) -
              linearizedAllenCahnOp (fun s ↦ q_auxC (closestPointMap (dC t) x, s)) (dC t x / ε) *
                optimalProfileDeriv (dC t x / ε)) * ⟪pfUnitNormal (ψ ε t) x, ξ x⟫) +
            rem_WC ε x)
    (hGLC_decomp : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube (dC t) δC) →
      ∀ᶠ ε in N0, ∀ x ∈ openTube (dC t) δC,
        l2GradGL γC ε (ψ ε t) x * ⟪gradient (ψ ε t) x, ξ x⟫ =
          ε⁻¹ * optimalProfileDeriv (dC t x / ε) ^ 2 *
              (γC * extMeanCurv (dC t) x * ⟪pfUnitNormal (ψ ε t) x, ξ x⟫) +
            rem_GC ε x)
    (hmatchC : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube (dC t) δC) →
      ∀ᶠ ε in N0,
        ε⁻¹ * ∫ x in openTube (dC t) δC, ⟪-dτC (closestPointMap (dC t) x, dC t x / ε), ξ x⟫ =
          (∫ x in openTube (dC t) δC,
              l2GradWillmore βC ε (ψ ε t) x * ⟪gradient (ψ ε t) x, ξ x⟫) +
            (∫ x in openTube (dC t) δC, l2GradGL γC ε (ψ ε t) x * ⟪gradient (ψ ε t) x, ξ x⟫) +
            cortexCouplingPairingC (openTube (dC t) δC) (openTube (dM t) δM) ε c
              (φ ε t) (ψ ε t) (ρa ε t) ξ +
            cortexCouplingPairingD (openTube (dC t) δC) (openTube (dM t) δM) ε c
              (φ ε t) (ψ ε t) (ρa ε t) ξ +
            cortexCouplingPairingE (openTube (dC t) δC) (openTube (dM t) δM) ε c
              (φ ε t) (ψ ε t) (ρa ε t) ξ +
            activeLinkerPairingG (openTube (dC t) δC) (openTube (dM t) δM) ε c
              (φ ε t) (ψ ε t) (ρa ε t) ξ +
            activeLinkerPairingH (openTube (dC t) δC) (openTube (dM t) δM) ε c
              (φ ε t) (ψ ε t) (ρa ε t) ξ)
    -- Phase-field evolution Hamilton-Jacobi hypotheses
    {remM_ev remC_ev : ℝ → ℝ → E3 → ℝ}
    (hevolM : ∀ᶠ ε in N0,
      IsPhaseFieldEvolution (openTube (dM t) δM) (mM ε) (v ε) (φ ε) (l2GradM ε) t)
    (hevolC : ∀ᶠ ε in N0,
      IsPhaseFieldEvolution (openTube (dC t) δC) (mC ε) (v ε) (ψ ε) (l2GradC ε) t)
    (hdecM_ev : ∀ y ∈ levelSet (dM t) 0, ∀ᶠ ε in N0, ∀ᶠ s in 𝓝 t,
      φ ε s (normalRay (dM t) y (ε * z_ev)) =
        optimalProfile (dM s (normalRay (dM t) y (ε * z_ev)) / ε) +
          remM_ev ε s (normalRay (dM t) y (ε * z_ev)))
    (hdecC_ev : ∀ x ∈ levelSet (dC t) 0, ∀ᶠ ε in N0, ∀ᶠ s in 𝓝 t,
      ψ ε s (normalRay (dC t) x (ε * z_ev)) =
        optimalProfile (dC s (normalRay (dC t) x (ε * z_ev)) / ε) +
          remC_ev ε s (normalRay (dC t) x (ε * z_ev)))
    (hremM_diff : ∀ y ∈ levelSet (dM t) 0, ∀ᶠ ε in N0,
      DifferentiableAt ℝ (fun s ↦ remM_ev ε s (normalRay (dM t) y (ε * z_ev))) t)
    (hremC_diff : ∀ x ∈ levelSet (dC t) 0, ∀ᶠ ε in N0,
      DifferentiableAt ℝ (fun s ↦ remC_ev ε s (normalRay (dC t) x (ε * z_ev))) t)
    (hremM_dt : ∀ y ∈ levelSet (dM t) 0,
      (fun ε : ℝ ↦ deriv (fun s ↦ remM_ev ε s (normalRay (dM t) y (ε * z_ev))) t)
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hremC_dt : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ deriv (fun s ↦ remC_ev ε s (normalRay (dC t) x (ε * z_ev))) t)
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hgradM_ev : ∀ y ∈ levelSet (dM t) 0,
      (fun ε : ℝ ↦ gradient (φ ε t) (normalRay (dM t) y (ε * z_ev)) -
        (ε⁻¹ * optimalProfileDeriv z_ev) • gradient (dM t) (normalRay (dM t) y (ε * z_ev)))
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hgradC_ev : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ gradient (ψ ε t) (normalRay (dC t) x (ε * z_ev)) -
        (ε⁻¹ * optimalProfileDeriv z_ev) • gradient (dC t) (normalRay (dC t) x (ε * z_ev)))
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hv₀M_diff : ∀ y ∈ levelSet (dM t) 0, DifferentiableAt ℝ (v₀ t) y)
    (hv₀C_diff : ∀ x ∈ levelSet (dC t) 0, DifferentiableAt ℝ (v₀ t) x)
    (hvM_ev : ∀ y ∈ levelSet (dM t) 0,
      (fun ε : ℝ ↦ v ε t (normalRay (dM t) y (ε * z_ev)) - v₀ t (normalRay (dM t) y (ε * z_ev)))
      =O[N0] (fun ε : ℝ ↦ ε))
    (hvC_ev : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ v ε t (normalRay (dC t) x (ε * z_ev)) - v₀ t (normalRay (dC t) x (ε * z_ev)))
      =O[N0] (fun ε : ℝ ↦ ε))
    (hdivM_ev : ∀ y ∈ levelSet (dM t) 0, (fun ε : ℝ ↦ euclideanDiv
        (fun u ↦ mM ε (φ ε t u) • gradient (l2GradM ε) u) (normalRay (dM t) y (ε * z_ev)))
      =O[N0] (fun ε : ℝ ↦ ε ^ (-1 + αM)))
    (hdivC_ev : ∀ x ∈ levelSet (dC t) 0, (fun ε : ℝ ↦ euclideanDiv
        (fun u ↦ mC ε (ψ ε t u) • gradient (l2GradC ε) u) (normalRay (dC t) x (ε * z_ev)))
      =O[N0] (fun ε : ℝ ↦ ε ^ (-1 + αC)))
    -- Species subsystem PDE hypotheses
    {φ₀_sp : E3 → ℝ}
    (hspec_a : ∀ᶠ ε in N0, IsSpeciesEvolution (openTube (dC t) δC) ε Da (v ε) (ψ ε) (ρa ε)
      (fun x ↦ linkerReaction k (fun y ↦ r_func (φ ε t y, pfUnitNormal (ψ ε t) y))
        (ρa ε t) (ρi ε t) x) t)
    (hspec_i : ∀ᶠ ε in N0, IsSpeciesEvolution (openTube (dC t) δC) ε Di (v ε) (ψ ε) (ρi ε)
      (fun x ↦ -linkerReaction k (fun y ↦ r_func (φ ε t y, pfUnitNormal (ψ ε t) y))
        (ρa ε t) (ρi ε t) x) t)
    (hψ_val_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ ψ ε t (normalRay (dC t) x (ε * z_ev)) - optimalProfile z_ev)
      =O[N0] (fun ε : ℝ ↦ ε ^ 2))
    (hψ_grad_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ gradient (ψ ε t) (normalRay (dC t) x (ε * z_ev)) -
        (ε⁻¹ * optimalProfileDeriv z_ev) • gradient (dC t) (normalRay (dC t) x (ε * z_ev)))
      =O[N0] (fun ε : ℝ ↦ ε))
    (hψ_chem_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ glChemPot ε (ψ ε t) (normalRay (dC t) x (ε * z_ev)) -
        optimalProfileDeriv z_ev * extMeanCurv (dC t) x)
      =O[N0] (fun ε : ℝ ↦ ε))
    (hρa_dt_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ deriv (fun s ↦ ρa ε s (normalRay (dC t) x (ε * z_ev))) t -
        deriv (fun s ↦ ρa₀ s x) t) =O[N0] (fun ε : ℝ ↦ ε))
    (hρi_dt_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ deriv (fun s ↦ ρi ε s (normalRay (dC t) x (ε * z_ev))) t -
        deriv (fun s ↦ ρi₀ s x) t) =O[N0] (fun ε : ℝ ↦ ε))
    (hρa_ray_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ ρa ε t (normalRay (dC t) x (ε * z_ev)) - ρa₀ t x) =O[N0] (fun ε : ℝ ↦ ε))
    (hρi_ray_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ ρi ε t (normalRay (dC t) x (ε * z_ev)) - ρi₀ t x) =O[N0] (fun ε : ℝ ↦ ε))
    (hφ_ray_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ φ ε t (normalRay (dC t) x (ε * z_ev)) - φ₀_sp x) =O[N0] (fun ε : ℝ ↦ ε))
    (hv_ray_sp : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ v ε t (normalRay (dC t) x (ε * z_ev)) - v₀ t x) =O[N0] (fun ε : ℝ ↦ ε))
    (hdiff_a_div : ∀ x ∈ levelSet (dC t) 0, (fun ε : ℝ ↦ euclideanDiv
          (fun y ↦ (glEnergyDensity ε (ψ ε t) y * Da) • gradient (ρa ε t) y)
          (normalRay (dC t) x (ε * z_ev)) -
        ε⁻¹ * optimalProfileDeriv z_ev ^ 2 *
          tangentialDiv (dC t) (fun y ↦ Da • gradient (ρa₀ t) y) x)
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hconv_a_div : ∀ x ∈ levelSet (dC t) 0, (fun ε : ℝ ↦ euclideanDiv
          (fun y ↦ (glEnergyDensity ε (ψ ε t) y * ρa ε t y) •
            matVecMul (pfTangentProj (ψ ε t) y) (v ε t y))
          (normalRay (dC t) x (ε * z_ev)) -
        ε⁻¹ * optimalProfileDeriv z_ev ^ 2 *
          tangentialDiv (dC t)
            (fun y ↦ ρa₀ t y • matVecMul (tangentProjMatrix (dC t) y) (v₀ t y)) x)
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hdiff_i_div : ∀ x ∈ levelSet (dC t) 0, (fun ε : ℝ ↦ euclideanDiv
          (fun y ↦ (glEnergyDensity ε (ψ ε t) y * Di) • gradient (ρi ε t) y)
          (normalRay (dC t) x (ε * z_ev)) -
        ε⁻¹ * optimalProfileDeriv z_ev ^ 2 *
          tangentialDiv (dC t) (fun y ↦ Di • gradient (ρi₀ t) y) x)
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hconv_i_div : ∀ x ∈ levelSet (dC t) 0, (fun ε : ℝ ↦ euclideanDiv
          (fun y ↦ (glEnergyDensity ε (ψ ε t) y * ρi ε t y) •
            matVecMul (pfTangentProj (ψ ε t) y) (v ε t y))
          (normalRay (dC t) x (ε * z_ev)) -
        ε⁻¹ * optimalProfileDeriv z_ev ^ 2 *
          tangentialDiv (dC t)
            (fun y ↦ ρi₀ t y • matVecMul (tangentProjMatrix (dC t) y) (v₀ t y)) x)
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hgrad_dC_diff : ∀ x ∈ levelSet (dC t) 0, DifferentiableAt ℝ (gradient (dC t)) x)
    (hr_diff : ∀ x ∈ levelSet (dC t) 0,
      DifferentiableAt ℝ r_func (φ₀_sp x, gradient (dC t) x)) :
    IsSharpInterfaceSolution Ω ρ η βM γM βC γC Da Di k c
      (fun x ↦ r_func (φ₀_sp x, gradient (dC t) x)) dM dC
      v₀ vM_plus vM_minus vC_plus vC_minus p₀ pM_plus pM_minus pC_plus pC_minus ρa₀ ρi₀ t := by
  have hsubM := (openTube_subset_closedTube (dM t) δM).trans (closedTube_subset_openTube_of_lt hδM₀)
  have hsubC := (openTube_subset_closedTube (dC t) δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  have hdM_C2 : ContDiffOn ℝ 2 (dM t) (openTube (dM t) δM₀) := hdM_C4.of_le (by norm_num)
  have hdC_C2 : ContDiffOn ℝ 2 (dC t) (openTube (dC t) δC₀) := hdC_C4.of_le (by norm_num)
  have hdM_C2δ := hdM_C2.mono hsubM
  have hdC_C2δ := hdC_C2.mono hsubC
  have hdM_eikδ := hdM_eik.mono hsubM
  have hdC_eikδ := hdC_eik.mono hsubC
  have hbulk := isSharpBulkNavierStokes_of_outerLimit ρ η βM γM βC γC c hmom hinc hacc hstress
    hdiv hpure
  have hbdry : ∀ x ∈ frontier Ω, v₀ t x = 0 := fun x hx ↦
    tendsto_nhds_unique ((hv_bdry x hx).2.congr' (hv_bdry x hx).1) tendsto_const_nhds
  have hnoM := (hasNoVelocityJump_of_inner_matching hvM_ray_p hvM_ray_m hvM_const hvM_top hvM_bot
    hvM_trace).2
  have hnoC := (hasNoVelocityJump_of_inner_matching hvC_ray_p hvC_ray_m hvC_const hvC_top hvC_bot
    hvC_trace).2
  have hM_bal := membr_variational_stress_jump_balance hδM hδM₀ hδC hdM_cont hdM_C4 hdM_eik
    hdM_comp hdC_cont hdC_C2δ hdC_eikδ hdC_comp hp_gC_meas hp_gC_int hp_M_meas hp_M_int
    hp_auxM_meas hp_auxM_int hp_remWM_meas hp_remWM_int hp_remGM_meas hp_remGM_int
    (hc.of_le (by norm_num)) hvMp_C1 hvMm_C1 hpMp_c hpMm_c hdτM_cont hτM_deriv hp_τM_meas
    hp_τM_int hdτM_le hτM_top hτM_bot hqM_cont hqM_le hqM_int_zero hgC_decomp hrem_gC_cont
    hrem_gC_bdd hρa_cont hρa_bdd hρa_lim (eventually_of_mem self_mem_nhdsWithin hνC_cont)
    hνC_lim hνM_cont hνM_bdd hνM_lim hcurvM_decomp
    hrem_curvM_cont hrem_curvM_bdd hgradM_decomp hrem_gradM_cont hrem_gradM_bdd hremWM_cont
    hremWM_le hremGM_cont hremGM_le hWM_decomp hGLM_decomp hmatchM
  have hC_bal := cortex_variational_stress_jump_balance hδM hδC hδC₀ hdM_cont hdM_C2δ hdM_eikδ
    hdM_comp hdC_cont hdC_C4 hdC_eik hdC_comp hp_gM_meas hp_gM_int hp_C_meas hp_C_int
    hp_auxC_meas hp_auxC_int hp_remWC_meas hp_remWC_int hp_remGC_meas hp_remGC_int hc
    hvCp_C1 hvCm_C1 hpCp_c hpCm_c hdτC_cont hτC_deriv hp_τC_meas hp_τC_int hdτC_le hτC_top
    hτC_bot hqC_cont hqC_le hqC_int_zero hgM_decomp hrem_gM_cont hrem_gM_bdd hgC_decompC
    hrem_gC_cont hrem_gC_bddC hψ_reg hψ_grad_cont hρa_cont hρa_C1 hρa_bdd hρa_lim hρa₀_C1 horth
    hρa_tgrad_bdd hρa_tgrad_lim hJν_cont hJν_bdd hJν_lim hrem_ρ hrem_Jν hνC_cont hνC_bdd hνC_lim
    hcurvC_decomp hrem_curvC_cont hrem_curvC_bdd hgradC_decomp hrem_gradC_cont hrem_gradC_bdd
    hremWC_cont hremWC_le hremGC_cont hremGC_le hWC_decomp hGLC_decomp hmatchC
  have ⟨hHJ_M, hHJ_C⟩ := membr_and_cortex_hamiltonJacobi_limit hδM hδC hαM hαC Subset.rfl
    Subset.rfl hdM_cont hdC_cont hdM_C2δ hdC_C2δ hdM_eikδ hdC_eikδ z_ev hdM_t hdC_t
    hVM_diff hVC_diff hevolM hevolC hdecM_ev hdecC_ev hremM_diff hremC_diff hremM_dt hremC_dt
    hgradM_ev hgradC_ev hv₀M_diff hv₀C_diff hvM_ev hvC_ev hdivM_ev hdivC_ev
  let Rfull : ℝ × ℝ × ℝ × E3 → ℝ := fun p ↦ k * p.2.1 - p.1 * r_func (p.2.2.1, p.2.2.2)
  have hR_diff : ∀ x ∈ levelSet (dC t) 0, DifferentiableAt ℝ Rfull
      (ρa₀ t x, ρi₀ t x, φ₀_sp x, gradient (dC t) x) := fun x hx ↦ by
    have hcomp : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ × E3 ↦ r_func (p.2.2.1, p.2.2.2))
        (ρa₀ t x, ρi₀ t x, φ₀_sp x, gradient (dC t) x) :=
      (hr_diff x hx).comp (ρa₀ t x, ρi₀ t x, φ₀_sp x, gradient (dC t) x)
        ((differentiableAt_snd.comp _ differentiableAt_snd).fst.prodMk
          (differentiableAt_snd.comp _ differentiableAt_snd).snd)
    exact ((differentiableAt_const k).mul differentiableAt_snd.fst).sub
      (differentiableAt_fst.mul hcomp)
  have hR_lim : ∀ x ∈ levelSet (dC t) 0,
      (fun ε : ℝ ↦ linkerReaction k (fun y ↦ r_func (φ ε t y, pfUnitNormal (ψ ε t) y))
          (ρa ε t) (ρi ε t) (normalRay (dC t) x (ε * z_ev)) -
        linkerReaction k (fun y ↦ r_func (φ₀_sp y, gradient (dC t) y))
          (ρa₀ t) (ρi₀ t) x) =O[N0] (fun ε : ℝ ↦ ε) := fun x hx ↦ by
    simpa only [Rfull, linkerReaction_def] using
      reaction_inner_isBigO hδC hdC_cont hdC_eikδ hx z_ev (hρa_ray_sp x hx) (hρi_ray_sp x hx)
        (hφ_ray_sp x hx) (hψ_grad_sp x hx) (hgrad_dC_diff x hx) (hR_diff x hx)
  have hsp_a := sharp_species_evolution_limit hδC Subset.rfl hdC_cont hdC_C2δ hdC_eikδ z_ev
    hspec_a hψ_val_sp hψ_grad_sp hψ_chem_sp hρa_dt_sp hρa_ray_sp hv_ray_sp hdiff_a_div hconv_a_div
    hR_lim hgrad_dC_diff
  have hsp_i := sharp_species_evolution_limit
    (R₀ := fun x ↦ -linkerReaction k (fun y ↦ r_func (φ₀_sp y, gradient (dC t) y)) (ρa₀ t)
      (ρi₀ t) x) hδC Subset.rfl hdC_cont hdC_C2δ hdC_eikδ z_ev hspec_i hψ_val_sp hψ_grad_sp
    hψ_chem_sp hρi_dt_sp hρi_ray_sp hv_ray_sp hdiff_i_div hconv_i_div
    (fun x hx ↦ (hR_lim x hx).neg_left.congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      EventuallyEq.rfl) hgrad_dC_diff
  exact ⟨hbulk, hbdry, hnoM, hnoC,
    fun y hy ↦ ⟨tendsto_cauchyStress_normalRay_sub_eq_sharpStressJump (hTM_p y hy) (hTM_m y hy),
      hM_bal y hy⟩,
    fun x hx ↦ ⟨tendsto_cauchyStress_normalRay_sub_eq_sharpStressJump (hTC_p x hx) (hTC_m x hx),
      hC_bal x hx⟩,
    hHJ_M, hHJ_C, hsp_a, hsp_i⟩

end FullSharpInterfaceSystem

end Papers.arxiv_2302_04612
