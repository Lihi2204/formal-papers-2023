module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga,
   Josep Sardanyés, Daniel Pérez-Palau, "Dispersal-enhanced resilience in two-patch
   metapopulations: origin's instability type matters", arXiv:2308.01364 (v2),
   https://arxiv.org/abs/2308.01364, DOI: https://doi.org/10.1007/s12064-023-00411-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Defs
public import PaperLib.Analysis.ODE.PlanarEquilibrium
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Core Definitions for Two-Patch Logistic Metapopulation Dynamics (`arXiv:2308.01364v2`)

This module defines the autonomous planar ODE models, phase-space regions, nullclines,
linearization matrices, equilibrium quartic polynomials, normal-form coordinates, and ellipse /
optimal-dispersal quantities studied in Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga, Josep Sardanyés,
and Daniel Pérez-Palau, *Optimal dispersal and diffusion-enhanced robustness in two-patch
metapopulations: origin's saddle-source nature matters* (`arXiv:2308.01364v2`). All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_01364.dimensionalField`: the dimensional five-parameter two-patch logistic
  metapopulation vector field.
- `Papers.arxiv_2308_01364.metapopField`: the dimensionless three-parameter two-patch logistic
  metapopulation vector field on `ℝ × ℝ`.
- `Papers.arxiv_2308_01364.equilibriumSet`, `coexistenceSet`: the full set of equilibria and the
  open first-quadrant coexistence equilibria.
- `Papers.arxiv_2308_01364.isolatedPatch2`, `eqQuartic`, `eqQuarticEval`, `limitQuadratic`:
  the isolated second-patch parabola, the equilibrium quartic in `x₁`, and its `D → ∞` quadratic
  limit.
- `Papers.arxiv_2308_01364.originJacobian`, `originEigPlus`, `originEigMinus`,
  `originUnstableEigvec`: Jacobian matrix, eigenvalues, and unstable eigenvector at the origin.
- `Papers.arxiv_2308_01364.vertNullcline`, `horizNullcline`, `nullclineRegion`,
  `posNullclineRegion`: vertical and horizontal nullclines and the positively invariant regions
  they enclose.
- `Papers.arxiv_2308_01364.normalFormEquiv`, `normalFormField`, `symmNormalFormField`,
  `unstableQuadCoeffA`, `unstableQuadCoeffB`: adapted difference/sum coordinates `(y₁, y₂)` for
  `r = 1` and second-order unstable-manifold parameterization coefficients.
- `Papers.arxiv_2308_01364.eqSemiAxisSqA`, `eqSemiAxisSqB`, `onEquilibriumEllipse`,
  `ellipseDispersal`, `optimalTotalPop`, `optimalPoint`, `optimalDispersal`, `critCarryingCap`,
  `dimensionalOptimalTotalPop`, `dimensionalOptimalDispersal`: equilibrium ellipse, maximal total
  population `Ω*`, optimal dispersal rate `D*`, critical carrying-capacity curve `k*(r)`, and
  dimensional pullbacks.
- `Papers.arxiv_2308_01364.coexistenceEq`, `totalPop`: unique coexistence equilibrium `P₃(D)` in
  `(0, ∞)²` and total metapopulation `Ω(D) = x₁(D) + x₂(D)`.
- `Papers.arxiv_2308_01364.IsCompleteSol`, `IsPeriodicSol`, `IsHeteroclinicConnection`,
  `SameOrbit`: complete trajectories, nonconstant periodic solutions, heteroclinic connections,
  and orbit equivalence up to time translation.

## Source correspondence

- `eq:sistema_2D_previ` (`def_arXive.tex:135-137`): `dimensionalField`
- `eq:sistema_2D` (`def_arXive.tex:146-151`): `metapopField`
- `eq:ailla`, `eq:quartic` (`def_arXive.tex:176-183`): `isolatedPatch2`, `eqQuartic`,
  `eqQuarticEval`
- `rmk:lc` (`def_arXive.tex:207-219`): `limitQuadratic`, `limitCoexistenceCoord`,
  `limitTotalPop`
- `lem:ori`, `rmk:vepini` (`def_arXive.tex:238-259`, `349-360`): `originJacobian`,
  `originEigPlus`, `originEigMinus`, `originUnstableEigvec`
- `lem:RI`, `rmk:pir` (`def_arXive.tex:281-346`): `vertNullcline`, `horizNullcline`,
  `nullclineRegion`, `posNullclineRegion`
- `ssec:rhc`, `eq:nf_wk`, `eq:nf` (`def_arXive.tex:483-645`): `normalFormEquiv`,
  `normalFormField`, `symmNormalFormField`, `admissibleCone`, `unstableQuadCoeffA`,
  `unstableQuadCoeffB`
- `sec:odr`, `eq:eli`, `eq:D2BE`, `eq:OTP`, `eq:ODR`, `cor:btp`, `sec:con`
  (`def_arXive.tex:725-1043`): `totalPop`, `eqSemiAxisSqA`, `eqSemiAxisSqB`,
  `onEquilibriumEllipse`, `ellipseDispersal`, `optimalTotalPop`, `optimalPoint`,
  `optimalDispersal`, `critCarryingCap`, `dimensionalOptimalTotalPop`,
  `dimensionalOptimalDispersal`
-/

public section

open Filter Set Topology
open scoped Polynomial

namespace Papers.arxiv_2308_01364

/-! ### 1. Dimensional and Dimensionless Metapopulation Vector Fields -/

/-- Dimensional two-patch logistic metapopulation vector field with patch intrinsic growth rates
`r₁, r₂`, carrying capacities `k₁, k₂`, and symmetric linear dispersal rate `Dbar`. -/
noncomputable def dimensionalField (r₁ r₂ k₁ k₂ Dbar : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r₁ * p.1 * (1 - p.1 / k₁) + Dbar * (p.2 - p.1),
   r₂ * p.2 * (1 - p.2 / k₂) + Dbar * (p.1 - p.2))

theorem dimensionalField_def (r₁ r₂ k₁ k₂ Dbar : ℝ) :
    dimensionalField r₁ r₂ k₁ k₂ Dbar = fun p ↦
      (r₁ * p.1 * (1 - p.1 / k₁) + Dbar * (p.2 - p.1),
       r₂ * p.2 * (1 - p.2 / k₂) + Dbar * (p.1 - p.2)) := by rfl

@[simp] theorem dimensionalField_fst (r₁ r₂ k₁ k₂ Dbar : ℝ) (p : ℝ × ℝ) :
    (dimensionalField r₁ r₂ k₁ k₂ Dbar p).1 =
      r₁ * p.1 * (1 - p.1 / k₁) + Dbar * (p.2 - p.1) := by rfl

@[simp] theorem dimensionalField_snd (r₁ r₂ k₁ k₂ Dbar : ℝ) (p : ℝ × ℝ) :
    (dimensionalField r₁ r₂ k₁ k₂ Dbar p).2 =
      r₂ * p.2 * (1 - p.2 / k₂) + Dbar * (p.1 - p.2) := by rfl

/-- Dimensionless two-patch logistic metapopulation vector field on `ℝ × ℝ`, obtained by scaling
population by `k₁` and time by `1 / r₁`, with `r = r₂ / r₁`, `k = k₂ / k₁`, and `D = Dbar / r₁`. -/
noncomputable def metapopField (r k D : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) + D * (p.2 - p.1), r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2))

theorem metapopField_def (r k D : ℝ) :
    metapopField r k D = fun p ↦
      (p.1 * (1 - p.1) + D * (p.2 - p.1), r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2)) := by rfl

@[simp] theorem metapopField_fst (r k D : ℝ) (p : ℝ × ℝ) :
    (metapopField r k D p).1 = p.1 * (1 - p.1) + D * (p.2 - p.1) := by rfl

@[simp] theorem metapopField_snd (r k D : ℝ) (p : ℝ × ℝ) :
    (metapopField r k D p).2 = r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2) := by rfl

@[simp] theorem metapopField_zero (r k D : ℝ) : metapopField r k D (0, 0) = (0, 0) := by
  simp [metapopField]

/-- Exact dimensionless rescaling identity connecting the five-parameter dimensional ODE
`dimensionalField` to `metapopField` under `X = k₁ • x` and `t_dim = t / r₁`. -/
theorem dimensionalField_rescaling {r₁ k₁ : ℝ} (hr₁ : r₁ ≠ 0) (hk₁ : k₁ ≠ 0)
    (r₂ k₂ Dbar : ℝ) (p : ℝ × ℝ) :
    dimensionalField r₁ r₂ k₁ k₂ Dbar (k₁ * p.1, k₁ * p.2) =
      (k₁ * r₁ * (metapopField (r₂ / r₁) (k₂ / k₁) (Dbar / r₁) p).1,
       k₁ * r₁ * (metapopField (r₂ / r₁) (k₂ / k₁) (Dbar / r₁) p).2) := by
  ext <;> simp only [dimensionalField_fst, dimensionalField_snd, metapopField_fst,
    metapopField_snd]
  · field_simp [hr₁, hk₁]
  · by_cases hk₂ : k₂ = 0
    · subst hk₂; simp; field_simp [hr₁]
    · field_simp [hr₁, hk₁, hk₂]

/-- Trajectory-level equivalence between solutions of the dimensional system and solutions of the
dimensionless system `metapopField`. -/
theorem hasDerivAt_dimensional_iff_metapop {r₁ k₁ : ℝ} (hr₁ : r₁ ≠ 0) (hk₁ : k₁ ≠ 0)
    (r₂ k₂ Dbar : ℝ) (x : ℝ → ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ (k₁ * (x (r₁ * τ)).1, k₁ * (x (r₁ * τ)).2))
      (dimensionalField r₁ r₂ k₁ k₂ Dbar (k₁ * (x (r₁ * t)).1, k₁ * (x (r₁ * t)).2)) t ↔
    HasDerivAt x (metapopField (r₂ / r₁) (k₂ / k₁) (Dbar / r₁) (x (r₁ * t))) (r₁ * t) := by
  rw [dimensionalField_rescaling hr₁ hk₁]
  have hfun : (fun τ ↦ (k₁ * (x (r₁ * τ)).1, k₁ * (x (r₁ * τ)).2)) =
      fun τ ↦ k₁ • x (r₁ * τ) := by ext τ <;> rfl
  rw [hfun]
  constructor
  · intro h
    have h1 : HasDerivAt (fun τ ↦ x (r₁ * τ))
        (r₁ • metapopField (r₂ / r₁) (k₂ / k₁) (Dbar / r₁) (x (r₁ * t))) t := by
      convert h.const_smul k₁⁻¹ using 1
      · ext τ <;> simp [hk₁]
      · ext <;> simp <;> field_simp [hk₁]
    have hinner : HasDerivAt (fun u ↦ r₁⁻¹ * u) r₁⁻¹ (r₁ * t) := by
      simpa using (hasDerivAt_id (r₁ * t)).const_mul r₁⁻¹
    have houter : HasDerivAt (fun τ ↦ x (r₁ * τ))
        (r₁ • metapopField (r₂ / r₁) (k₂ / k₁) (Dbar / r₁) (x (r₁ * t)))
        (r₁⁻¹ * (r₁ * t)) := by
      rwa [inv_mul_cancel_left₀ hr₁]
    convert HasDerivAt.scomp (r₁ * t) houter hinner using 1
    · ext u <;> simp [mul_inv_cancel_left₀ hr₁]
    · ext <;> simp <;> field_simp [hr₁]
  · intro hx
    have hinner : HasDerivAt (fun τ ↦ r₁ * τ) r₁ t := by
      simpa using (hasDerivAt_id t).const_mul r₁
    convert (HasDerivAt.scomp t hx hinner).const_smul k₁ using 1
    · rfl
    · ext <;> simp <;> ring

/-- The dimensionless metapopulation vector field is smooth (`C^∞`) on `ℝ × ℝ`. -/
theorem contDiff_metapopField (r k D : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (metapopField r k D) := by
  rw [metapopField_def]
  fun_prop

/-- The dimensionless metapopulation vector field is locally Lipschitz on every set. -/
theorem locallyLipschitzOn_metapopField (r k D : ℝ) (Ω : Set (ℝ × ℝ)) :
    LocallyLipschitzOn Ω (metapopField r k D) :=
  ((contDiff_metapopField r k D).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).locallyLipschitz.locallyLipschitzOn

/-! ### 2. Phase-Space Quadrants, Equilibria, and Trajectories -/

/-- The open first quadrant `(0, ∞) × (0, ∞)` representing coexistence states with both patches
strictly populated. -/
def openQuadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

theorem openQuadrant_def : openQuadrant = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by rfl

@[simp, grind =] theorem mem_openQuadrant_iff {p : ℝ × ℝ} :
    p ∈ openQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := by rfl

/-- The closed first quadrant `[0, ∞) × [0, ∞)` representing non-negative patch populations. -/
def closedQuadrant : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0

theorem closedQuadrant_def : closedQuadrant = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by rfl

@[simp, grind =] theorem mem_closedQuadrant_iff {p : ℝ × ℝ} :
    p ∈ closedQuadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by rfl

/-- The closed third quadrant `(-∞, 0] × (-∞, 0]`. -/
def closedThirdQuadrant : Set (ℝ × ℝ) := Iic 0 ×ˢ Iic 0

theorem closedThirdQuadrant_def : closedThirdQuadrant = Iic (0 : ℝ) ×ˢ Iic (0 : ℝ) := by rfl

@[simp, grind =] theorem mem_closedThirdQuadrant_iff {p : ℝ × ℝ} :
    p ∈ closedThirdQuadrant ↔ p.1 ≤ 0 ∧ p.2 ≤ 0 := by rfl

/-- The full extinction equilibrium `P₀ = (0, 0)`. -/
def originEq : ℝ × ℝ := (0, 0)

theorem originEq_def : originEq = ((0 : ℝ), (0 : ℝ)) := by rfl

@[simp] theorem originEq_fst : originEq.1 = 0 := by rfl
@[simp] theorem originEq_snd : originEq.2 = 0 := by rfl

/-- The set of all equilibrium points of `metapopField r k D` in `ℝ × ℝ`. -/
def equilibriumSet (r k D : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | metapopField r k D p = (0, 0)}

theorem equilibriumSet_def (r k D : ℝ) :
    equilibriumSet r k D = {p : ℝ × ℝ | metapopField r k D p = (0, 0)} := by rfl

@[simp, grind =] theorem mem_equilibriumSet_iff {r k D : ℝ} {p : ℝ × ℝ} :
    p ∈ equilibriumSet r k D ↔ metapopField r k D p = (0, 0) := by rfl

@[simp] theorem metapopField_originEq (r k D : ℝ) :
    metapopField r k D originEq = (0, 0) := by
  simp [metapopField, originEq]

/-- The origin `(0, 0)` is an equilibrium of `metapopField r k D` for all parameters. -/
theorem originEq_mem_equilibriumSet (r k D : ℝ) :
    originEq ∈ equilibriumSet r k D := by
  simp

/-- The set of coexistence equilibria of `metapopField r k D` in the open first quadrant. -/
def coexistenceSet (r k D : ℝ) : Set (ℝ × ℝ) :=
  equilibriumSet r k D ∩ openQuadrant

theorem coexistenceSet_def (r k D : ℝ) :
    coexistenceSet r k D = equilibriumSet r k D ∩ openQuadrant := by rfl

@[simp, grind =] theorem mem_coexistenceSet_iff {r k D : ℝ} {p : ℝ × ℝ} :
    p ∈ coexistenceSet r k D ↔
      metapopField r k D p = (0, 0) ∧ 0 < p.1 ∧ 0 < p.2 := by
  simp [coexistenceSet]

/-- A complete two-sided trajectory `γ : ℝ → ℝ × ℝ` of an autonomous planar vector field `V`. -/
def IsCompleteSol (V : (ℝ × ℝ) → (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (V (γ t)) t

theorem isCompleteSol_def (V : (ℝ × ℝ) → (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) :
    IsCompleteSol V γ = ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := by rfl

@[simp, grind =] theorem isCompleteSol_iff {V : (ℝ × ℝ) → (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} :
    IsCompleteSol V γ ↔ ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := by rfl

/-- A nonconstant periodic trajectory `γ : ℝ → ℝ × ℝ` of period `T > 0` for `V`. -/
def IsPeriodicSol (V : (ℝ × ℝ) → (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsCompleteSol V γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂

theorem isPeriodicSol_def (V : (ℝ × ℝ) → (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) :
    IsPeriodicSol V γ =
      (IsCompleteSol V γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) := by rfl

@[simp, grind =] theorem isPeriodicSol_iff {V : (ℝ × ℝ) → (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} :
    IsPeriodicSol V γ ↔
      IsCompleteSol V γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂ := by rfl

/-- A heteroclinic connection `γ : ℝ → ℝ × ℝ` from `p` (`α`-limit as `t → -∞`) to `q` (`ω`-limit
as `t → +∞`) with `p ≠ q`. -/
def IsHeteroclinicConnection (V : (ℝ × ℝ) → (ℝ × ℝ)) (p q : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  p ≠ q ∧ IsCompleteSol V γ ∧ Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q)

theorem isHeteroclinicConnection_def (V : (ℝ × ℝ) → (ℝ × ℝ)) (p q : ℝ × ℝ)
    (γ : ℝ → ℝ × ℝ) :
    IsHeteroclinicConnection V p q γ =
      (p ≠ q ∧ IsCompleteSol V γ ∧ Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q)) := by rfl

@[simp, grind =] theorem isHeteroclinicConnection_iff {V : (ℝ × ℝ) → (ℝ × ℝ)}
    {p q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} :
    IsHeteroclinicConnection V p q γ ↔
      p ≠ q ∧ IsCompleteSol V γ ∧ Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) := by rfl

/-- Two complete trajectories represent the same geometric orbit if one is a time shift of the
other. -/
def SameOrbit (γ₁ γ₂ : ℝ → ℝ × ℝ) : Prop :=
  ∃ τ : ℝ, ∀ t : ℝ, γ₁ t = γ₂ (t + τ)

theorem sameOrbit_def (γ₁ γ₂ : ℝ → ℝ × ℝ) :
    SameOrbit γ₁ γ₂ = ∃ τ : ℝ, ∀ t : ℝ, γ₁ t = γ₂ (t + τ) := by rfl

@[simp, grind =] theorem sameOrbit_iff {γ₁ γ₂ : ℝ → ℝ × ℝ} :
    SameOrbit γ₁ γ₂ ↔ ∃ τ : ℝ, ∀ t : ℝ, γ₁ t = γ₂ (t + τ) := by rfl

/-! ### 3. Isolation Parabola, Equilibrium Quartic, and `D → ∞` Limit -/

/-- Isolation of the second coordinate `x₂` from the first equilibrium equation for `D ≠ 0`:
`x₂ = x₁² / D + ((D - 1) / D) x₁`. -/
noncomputable def isolatedPatch2 (D x₁ : ℝ) : ℝ :=
  x₁ ^ 2 / D + (D - 1) / D * x₁

theorem isolatedPatch2_def (D : ℝ) :
    isolatedPatch2 D = fun x₁ ↦ x₁ ^ 2 / D + (D - 1) / D * x₁ := by rfl

@[simp] theorem isolatedPatch2_apply (D x₁ : ℝ) :
    isolatedPatch2 D x₁ = x₁ ^ 2 / D + (D - 1) / D * x₁ := by rfl

/-- The quartic polynomial in `x₁` satisfied by equilibrium first coordinates for `D ≠ 0`, with
`α = r / k`:
`-(α / D²) X⁴ - (2 α (D - 1) / D²) X³ + (r / D - α (D - 1)² / D² - 1) X² + (1 + r - r / D) X`. -/
noncomputable def eqQuartic (r k D : ℝ) : ℝ[X] :=
  Polynomial.C (-(r / k) / D ^ 2) * Polynomial.X ^ 4 +
    Polynomial.C (-(2 * (r / k) * (D - 1)) / D ^ 2) * Polynomial.X ^ 3 +
    Polynomial.C (r / D - (r / k) * (D - 1) ^ 2 / D ^ 2 - 1) * Polynomial.X ^ 2 +
    Polynomial.C (1 + r - r / D) * Polynomial.X

theorem eqQuartic_def (r k D : ℝ) :
    eqQuartic r k D =
      Polynomial.C (-(r / k) / D ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (-(2 * (r / k) * (D - 1)) / D ^ 2) * Polynomial.X ^ 3 +
        Polynomial.C (r / D - (r / k) * (D - 1) ^ 2 / D ^ 2 - 1) * Polynomial.X ^ 2 +
        Polynomial.C (1 + r - r / D) * Polynomial.X := by rfl

/-- Evaluation function of the equilibrium quartic in `x₁`. -/
noncomputable def eqQuarticEval (r k D x₁ : ℝ) : ℝ :=
  -(r / k) / D ^ 2 * x₁ ^ 4 - 2 * (r / k) * (D - 1) / D ^ 2 * x₁ ^ 3 +
    (r / D - (r / k) * (D - 1) ^ 2 / D ^ 2 - 1) * x₁ ^ 2 + (1 + r - r / D) * x₁

theorem eqQuarticEval_def (r k D : ℝ) :
    eqQuarticEval r k D = fun x₁ ↦
      -(r / k) / D ^ 2 * x₁ ^ 4 - 2 * (r / k) * (D - 1) / D ^ 2 * x₁ ^ 3 +
        (r / D - (r / k) * (D - 1) ^ 2 / D ^ 2 - 1) * x₁ ^ 2 + (1 + r - r / D) * x₁ := by rfl

@[simp] theorem eval_eqQuartic (r k D x₁ : ℝ) :
    (eqQuartic r k D).eval x₁ = eqQuarticEval r k D x₁ := by
  simp only [eqQuartic, eqQuarticEval, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- The cubic quotient polynomial `p(X)` in the factorization `eqQuartic r k D = X * p(X)`. -/
noncomputable def eqCubicFactor (r k D : ℝ) : ℝ[X] :=
  Polynomial.C (-(r / k) / D ^ 2) * Polynomial.X ^ 3 +
    Polynomial.C (-(2 * (r / k) * (D - 1)) / D ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (r / D - (r / k) * (D - 1) ^ 2 / D ^ 2 - 1) * Polynomial.X +
    Polynomial.C (1 + r - r / D)

theorem eqCubicFactor_def (r k D : ℝ) :
    eqCubicFactor r k D =
      Polynomial.C (-(r / k) / D ^ 2) * Polynomial.X ^ 3 +
        Polynomial.C (-(2 * (r / k) * (D - 1)) / D ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (r / D - (r / k) * (D - 1) ^ 2 / D ^ 2 - 1) * Polynomial.X +
        Polynomial.C (1 + r - r / D) := by rfl

/-- Factoring out `X` expresses `eqQuartic r k D` as `X * eqCubicFactor r k D`. -/
theorem eqQuartic_eq_X_mul_eqCubicFactor (r k D : ℝ) :
    eqQuartic r k D = Polynomial.X * eqCubicFactor r k D := by
  simp only [eqQuartic, eqCubicFactor]
  ring

/-- The limiting quadratic polynomial `-(r / k + 1) X² + (1 + r) X` as `D → ∞`. -/
noncomputable def limitQuadratic (r k : ℝ) : ℝ[X] :=
  Polynomial.C (-(r / k + 1)) * Polynomial.X ^ 2 + Polynomial.C (1 + r) * Polynomial.X

theorem limitQuadratic_def (r k : ℝ) :
    limitQuadratic r k =
      Polynomial.C (-(r / k + 1)) * Polynomial.X ^ 2 + Polynomial.C (1 + r) * Polynomial.X := by rfl

/-- Evaluation function of the `D → ∞` limiting quadratic polynomial. -/
noncomputable def limitQuadraticEval (r k x₁ : ℝ) : ℝ :=
  -(r / k + 1) * x₁ ^ 2 + (1 + r) * x₁

theorem limitQuadraticEval_def (r k : ℝ) :
    limitQuadraticEval r k = fun x₁ ↦ -(r / k + 1) * x₁ ^ 2 + (1 + r) * x₁ := by rfl

@[simp] theorem eval_limitQuadratic (r k x₁ : ℝ) :
    (limitQuadratic r k).eval x₁ = limitQuadraticEval r k x₁ := by
  simp [limitQuadratic, limitQuadraticEval]

/-- Limiting per-patch population `(k + k r) / (r + k)` under perfect mixing `D → ∞`. -/
noncomputable def limitCoexistenceCoord (r k : ℝ) : ℝ :=
  (k + k * r) / (r + k)

theorem limitCoexistenceCoord_def (r k : ℝ) :
    limitCoexistenceCoord r k = (k + k * r) / (r + k) := by rfl

/-- Limiting total metapopulation `2 (k + k r) / (r + k)` under perfect mixing `D → ∞`. -/
noncomputable def limitTotalPop (r k : ℝ) : ℝ :=
  2 * ((k + k * r) / (r + k))

theorem limitTotalPop_def (r k : ℝ) :
    limitTotalPop r k = 2 * ((k + k * r) / (r + k)) := by rfl

/-! ### 4. Origin Linearization, Eigenvalues, and Unstable Eigenvector -/

/-- Jacobian matrix of `metapopField r k D` at the origin `(0, 0)`:
`[[1 - D, D], [D, r - D]]`. -/
def originJacobian (r D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - D, D], ![D, r - D]]

theorem originJacobian_def (r D : ℝ) :
    originJacobian r D = Matrix.of ![![1 - D, D], ![D, r - D]] := by rfl

@[simp] theorem originJacobian_zero_zero (r D : ℝ) : originJacobian r D 0 0 = 1 - D := by rfl
@[simp] theorem originJacobian_zero_one (r D : ℝ) : originJacobian r D 0 1 = D := by rfl
@[simp] theorem originJacobian_one_zero (r D : ℝ) : originJacobian r D 1 0 = D := by rfl
@[simp] theorem originJacobian_one_one (r D : ℝ) : originJacobian r D 1 1 = r - D := by rfl

/-- Fréchet derivative of `metapopField r k D` at any point `p : ℝ × ℝ`. -/
theorem hasFDerivAt_metapopField (r k D : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (metapopField r k D)
      (ODE.prodMatrixCLM
        (Matrix.of ![![1 - 2 * p.1 - D, D], ![D, r - 2 * (r / k) * p.2 - D]])) p := by
  have hfst := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ) (x := p)
  have hsnd := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ) (x := p)
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (1 - q.1) + D * (q.2 - q.1))
      ((1 - 2 * p.1 - D) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        D • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hquad := hfst.mul ((hasFDerivAt_const (1 : ℝ) p).sub hfst)
    have hdiff := (hsnd.sub hfst).const_mul D
    refine (hquad.add hdiff).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
    ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ r * q.2 * (1 - q.2 / k) + D * (q.1 - q.2))
      (D • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (r - 2 * (r / k) * p.2 - D) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hquad := (hsnd.const_mul r).mul
      ((hasFDerivAt_const (1 : ℝ) p).sub (hsnd.mul_const k⁻¹))
    have hdiff := (hfst.sub hsnd).const_mul D
    have hfun : (fun q : ℝ × ℝ ↦ r * q.2 * (1 - q.2 / k) + D * (q.1 - q.2)) =
        (fun q : ℝ × ℝ ↦ (r * q.2) * (1 - q.2 * k⁻¹) + D * (q.1 - q.2)) := by
      ext q; simp [div_eq_mul_inv]
    rw [hfun]
    refine (hquad.add hdiff).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp [div_eq_mul_inv]
    ring
  rw [metapopField_def, ODE.prodMatrixCLM_def]
  simpa using h1.prodMk h2

/-- Fréchet derivative of `metapopField r k D` at the origin `(0, 0)` equals
`ODE.prodMatrixCLM (originJacobian r D)`. -/
theorem hasFDerivAt_metapopField_origin (r k D : ℝ) :
    HasFDerivAt (metapopField r k D) (ODE.prodMatrixCLM (originJacobian r D)) (0, 0) := by
  convert hasFDerivAt_metapopField r k D (0, 0) using 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [originJacobian]

/-- Larger eigenvalue `λ_+ = (1 - 2 D + r + √(4 D² + (1 - r)²)) / 2` of `J(0, 0)`. -/
noncomputable def originEigPlus (r D : ℝ) : ℝ :=
  (1 - 2 * D + r + Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2)) / 2

theorem originEigPlus_def (r D : ℝ) :
    originEigPlus r D = (1 - 2 * D + r + Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2)) / 2 := by rfl

/-- Smaller eigenvalue `λ_- = (1 - 2 D + r - √(4 D² + (1 - r)²)) / 2` of `J(0, 0)`. -/
noncomputable def originEigMinus (r D : ℝ) : ℝ :=
  (1 - 2 * D + r - Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2)) / 2

theorem originEigMinus_def (r D : ℝ) :
    originEigMinus r D = (1 - 2 * D + r - Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2)) / 2 := by rfl

/-- Unstable eigenvector `v_+ = ((1 - r + √((1 - r)² + 4 D²)) / (2 D), 1)` associated with `λ_+`
for `D > 0`. -/
noncomputable def originUnstableEigvec (r D : ℝ) : ℝ × ℝ :=
  ((1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) / (2 * D), 1)

theorem originUnstableEigvec_def (r D : ℝ) :
    originUnstableEigvec r D =
      ((1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) / (2 * D), 1) := by rfl

@[simp] theorem originUnstableEigvec_fst (r D : ℝ) :
    (originUnstableEigvec r D).1 = (1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) / (2 * D) := by
  rfl

@[simp] theorem originUnstableEigvec_snd (r D : ℝ) :
    (originUnstableEigvec r D).2 = 1 := by rfl

/-! ### 5. Nullclines and Positively Invariant Regions -/

/-- Vertical nullcline parabola `x₂ = g_v(x₁) = (x₁² - (1 - D) x₁) / D` where `ẋ₁ = 0`. -/
noncomputable def vertNullcline (D x₁ : ℝ) : ℝ :=
  (x₁ ^ 2 - (1 - D) * x₁) / D

theorem vertNullcline_def (D : ℝ) :
    vertNullcline D = fun x₁ ↦ (x₁ ^ 2 - (1 - D) * x₁) / D := by rfl

@[simp] theorem vertNullcline_apply (D x₁ : ℝ) :
    vertNullcline D x₁ = (x₁ ^ 2 - (1 - D) * x₁) / D := by rfl

/-- Horizontal nullcline parabola `x₁ = g_h(x₂) = ((r / k) x₂² - (r - D) x₂) / D` where
`ẋ₂ = 0`. -/
noncomputable def horizNullcline (r k D x₂ : ℝ) : ℝ :=
  (r / k * x₂ ^ 2 - (r - D) * x₂) / D

theorem horizNullcline_def (r k D : ℝ) :
    horizNullcline r k D = fun x₂ ↦ (r / k * x₂ ^ 2 - (r - D) * x₂) / D := by rfl

@[simp] theorem horizNullcline_apply (r k D x₂ : ℝ) :
    horizNullcline r k D x₂ = (r / k * x₂ ^ 2 - (r - D) * x₂) / D := by rfl

/-- Region in `ℝ × ℝ` enclosed between the vertical and horizontal nullclines:
`{(x₁, x₂) | g_v(x₁) ≤ x₂ ∧ g_h(x₂) ≤ x₁}`. -/
def nullclineRegion (r k D : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | vertNullcline D p.1 ≤ p.2 ∧ horizNullcline r k D p.2 ≤ p.1}

theorem nullclineRegion_def (r k D : ℝ) :
    nullclineRegion r k D =
      {p : ℝ × ℝ | vertNullcline D p.1 ≤ p.2 ∧ horizNullcline r k D p.2 ≤ p.1} := by rfl

@[simp, grind =] theorem mem_nullclineRegion_iff {r k D : ℝ} {p : ℝ × ℝ} :
    p ∈ nullclineRegion r k D ↔
      vertNullcline D p.1 ≤ p.2 ∧ horizNullcline r k D p.2 ≤ p.1 := by rfl

/-- Intersection `ℐ⁺ = nullclineRegion r k D ∩ closedQuadrant` of the nullcline-enclosed region
with the closed first quadrant. -/
def posNullclineRegion (r k D : ℝ) : Set (ℝ × ℝ) :=
  nullclineRegion r k D ∩ closedQuadrant

theorem posNullclineRegion_def (r k D : ℝ) :
    posNullclineRegion r k D = nullclineRegion r k D ∩ closedQuadrant := by rfl

@[simp, grind =] theorem mem_posNullclineRegion_iff {r k D : ℝ} {p : ℝ × ℝ} :
    p ∈ posNullclineRegion r k D ↔
      (vertNullcline D p.1 ≤ p.2 ∧ horizNullcline r k D p.2 ≤ p.1) ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 := by rfl

/-! ### 6. Normal-Form Coordinates `(y₁, y₂)` for `r = 1` and Unstable-Manifold Jet -/

/-- Continuous linear equivalence `(x₁, x₂) ↦ (x₁ - x₂, x₁ + x₂)` mapping subpopulation states to
difference and total-population coordinates `(y₁, y₂)`. -/
noncomputable def normalFormEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun p ↦ (p.1 - p.2, p.1 + p.2)
      invFun := fun y ↦ ((y.1 + y.2) / 2, (y.2 - y.1) / 2)
      map_add' := fun p q ↦ by ext <;> dsimp <;> ring
      map_smul' := fun c p ↦ by ext <;> dsimp <;> ring
      left_inv := fun p ↦ by ext <;> dsimp <;> ring
      right_inv := fun y ↦ by ext <;> dsimp <;> ring }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem normalFormEquiv_apply (p : ℝ × ℝ) :
    normalFormEquiv p = (p.1 - p.2, p.1 + p.2) := by rfl

@[simp] theorem normalFormEquiv_symm_apply (y : ℝ × ℝ) :
    normalFormEquiv.symm y = ((y.1 + y.2) / 2, (y.2 - y.1) / 2) := by rfl

/-- Vector field in `(y₁, y₂)` coordinates for `r = 1` and general carrying capacity `k`. -/
noncomputable def normalFormField (k D : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - 2 * D) * y.1 + (1 / (4 * k) - 1 / 4) * (y.1 ^ 2 + y.2 ^ 2) -
      (1 / 2 + 1 / (2 * k)) * y.1 * y.2,
   y.2 - (1 / (4 * k) + 1 / 4) * (y.1 ^ 2 + y.2 ^ 2) -
      (1 / 2 - 1 / (2 * k)) * y.1 * y.2)

theorem normalFormField_def (k D : ℝ) :
    normalFormField k D = fun y ↦
      ((1 - 2 * D) * y.1 + (1 / (4 * k) - 1 / 4) * (y.1 ^ 2 + y.2 ^ 2) -
          (1 / 2 + 1 / (2 * k)) * y.1 * y.2,
       y.2 - (1 / (4 * k) + 1 / 4) * (y.1 ^ 2 + y.2 ^ 2) -
          (1 / 2 - 1 / (2 * k)) * y.1 * y.2) := by rfl

@[simp] theorem normalFormField_fst (k D : ℝ) (y : ℝ × ℝ) :
    (normalFormField k D y).1 =
      (1 - 2 * D) * y.1 + (1 / (4 * k) - 1 / 4) * (y.1 ^ 2 + y.2 ^ 2) -
        (1 / 2 + 1 / (2 * k)) * y.1 * y.2 := by rfl

@[simp] theorem normalFormField_snd (k D : ℝ) (y : ℝ × ℝ) :
    (normalFormField k D y).2 =
      y.2 - (1 / (4 * k) + 1 / 4) * (y.1 ^ 2 + y.2 ^ 2) -
        (1 / 2 - 1 / (2 * k)) * y.1 * y.2 := by rfl

/-- Symmetric vector field in `(y₁, y₂)` coordinates for `r = 1` and `k = 1`:
`ẏ₁ = (1 - 2 D) y₁ - y₁ y₂`, `ẏ₂ = y₂ - (y₁² + y₂²) / 2`. -/
noncomputable def symmNormalFormField (D : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - 2 * D) * y.1 - y.1 * y.2, y.2 - (y.1 ^ 2 + y.2 ^ 2) / 2)

theorem symmNormalFormField_def (D : ℝ) :
    symmNormalFormField D = fun y ↦
      ((1 - 2 * D) * y.1 - y.1 * y.2, y.2 - (y.1 ^ 2 + y.2 ^ 2) / 2) := by rfl

@[simp] theorem symmNormalFormField_fst (D : ℝ) (y : ℝ × ℝ) :
    (symmNormalFormField D y).1 = (1 - 2 * D) * y.1 - y.1 * y.2 := by rfl

@[simp] theorem symmNormalFormField_snd (D : ℝ) (y : ℝ × ℝ) :
    (symmNormalFormField D y).2 = y.2 - (y.1 ^ 2 + y.2 ^ 2) / 2 := by rfl

/-- Ecologically admissible cone `{(y₁, y₂) | 0 < y₂ ∧ -y₂ ≤ y₁ ∧ y₁ ≤ y₂}` in `(y₁, y₂)`
coordinates (corresponding to non-negative patch populations with positive total population). -/
def admissibleCone : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | 0 < y.2 ∧ -y.2 ≤ y.1 ∧ y.1 ≤ y.2}

theorem admissibleCone_def :
    admissibleCone = {y : ℝ × ℝ | 0 < y.2 ∧ -y.2 ≤ y.1 ∧ y.1 ≤ y.2} := by rfl

@[simp, grind =] theorem mem_admissibleCone_iff {y : ℝ × ℝ} :
    y ∈ admissibleCone ↔ 0 < y.2 ∧ -y.2 ≤ y.1 ∧ y.1 ≤ y.2 := by rfl

/-- Jacobian matrix of `symmNormalFormField D` at `(y₁, y₂)`:
`[[1 - 2 D - y₂, -y₁], [-y₁, 1 - y₂]]`. -/
def symmNormalFormJacobian (D : ℝ) (y : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - 2 * D - y.2, -y.1], ![-y.1, 1 - y.2]]

theorem symmNormalFormJacobian_def (D : ℝ) (y : ℝ × ℝ) :
    symmNormalFormJacobian D y = Matrix.of ![![1 - 2 * D - y.2, -y.1], ![-y.1, 1 - y.2]] := by
  rfl

/-- Second-order horizontal bending coefficient `a = (1 - k) / (4 k (1 + 2 D))` of the origin's
unstable manifold in `(y₁, y₂)` coordinates for `r = 1`. -/
noncomputable def unstableQuadCoeffA (k D : ℝ) : ℝ :=
  (1 - k) / (4 * k * (1 + 2 * D))

theorem unstableQuadCoeffA_def (k D : ℝ) :
    unstableQuadCoeffA k D = (1 - k) / (4 * k * (1 + 2 * D)) := by rfl

/-- Second-order vertical coefficient `b = -(1 + k) / (4 k)` of the origin's unstable manifold in
`(y₁, y₂)` coordinates for `r = 1`. -/
noncomputable def unstableQuadCoeffB (k : ℝ) : ℝ :=
  -(1 + k) / (4 * k)

theorem unstableQuadCoeffB_def (k : ℝ) :
    unstableQuadCoeffB k = -(1 + k) / (4 * k) := by rfl

/-! ### 7. Equilibrium Ellipse, Coexistence Curve, and Optimal Dispersal -/

/-- Squared horizontal semi-axis `a = (1 + r k) / 4` of the equilibrium ellipse. -/
noncomputable def eqSemiAxisSqA (r k : ℝ) : ℝ :=
  (1 + r * k) / 4

theorem eqSemiAxisSqA_def (r k : ℝ) : eqSemiAxisSqA r k = (1 + r * k) / 4 := by rfl

/-- Squared vertical semi-axis `b = (k² + k / r) / 4` of the equilibrium ellipse. -/
noncomputable def eqSemiAxisSqB (r k : ℝ) : ℝ :=
  (k ^ 2 + k / r) / 4

theorem eqSemiAxisSqB_def (r k : ℝ) : eqSemiAxisSqB r k = (k ^ 2 + k / r) / 4 := by rfl

/-- Membership predicate for the equilibrium ellipse centered at `(1/2, k/2)` with semi-axes
`√a` and `√b`. -/
def onEquilibriumEllipse (r k : ℝ) (p : ℝ × ℝ) : Prop :=
  (p.1 - 1 / 2) ^ 2 / eqSemiAxisSqA r k + (p.2 - k / 2) ^ 2 / eqSemiAxisSqB r k = 1

theorem onEquilibriumEllipse_def (r k : ℝ) (p : ℝ × ℝ) :
    onEquilibriumEllipse r k p =
      ((p.1 - 1 / 2) ^ 2 / eqSemiAxisSqA r k + (p.2 - k / 2) ^ 2 / eqSemiAxisSqB r k = 1) := by
  rfl

@[simp, grind =] theorem onEquilibriumEllipse_iff {r k : ℝ} {p : ℝ × ℝ} :
    onEquilibriumEllipse r k p ↔
      (p.1 - 1 / 2) ^ 2 / eqSemiAxisSqA r k + (p.2 - k / 2) ^ 2 / eqSemiAxisSqB r k = 1 := by rfl

/-- Dispersal parameter `D = (x₁² - x₁) / (x₂ - x₁)` recovering the equilibrium equation at an
off-diagonal point `(x₁, x₂)` of the equilibrium ellipse. -/
noncomputable def ellipseDispersal (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 - p.1) / (p.2 - p.1)

theorem ellipseDispersal_def :
    ellipseDispersal = fun p : ℝ × ℝ ↦ (p.1 ^ 2 - p.1) / (p.2 - p.1) := by rfl

@[simp] theorem ellipseDispersal_apply (p : ℝ × ℝ) :
    ellipseDispersal p = (p.1 ^ 2 - p.1) / (p.2 - p.1) := by rfl

/-- Sharp upper bound `Ω* = (√(1 + ((r² + 1) / r) k + k²) + (1 + k)) / 2` on total metapopulation
across all dispersal rates. -/
noncomputable def optimalTotalPop (r k : ℝ) : ℝ :=
  (Real.sqrt (1 + (r ^ 2 + 1) / r * k + k ^ 2) + (1 + k)) / 2

theorem optimalTotalPop_def (r k : ℝ) :
    optimalTotalPop r k = (Real.sqrt (1 + (r ^ 2 + 1) / r * k + k ^ 2) + (1 + k)) / 2 := by rfl

/-- Point `(a / √(a + b) + 1/2, b / √(a + b) + k/2)` maximizing `x₁ + x₂` on the equilibrium
ellipse. -/
noncomputable def optimalPoint (r k : ℝ) : ℝ × ℝ :=
  (eqSemiAxisSqA r k / Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) + 1 / 2,
   eqSemiAxisSqB r k / Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) + k / 2)

theorem optimalPoint_def (r k : ℝ) :
    optimalPoint r k =
      (eqSemiAxisSqA r k / Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) + 1 / 2,
       eqSemiAxisSqB r k / Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) + k / 2) := by rfl

@[simp] theorem optimalPoint_fst (r k : ℝ) :
    (optimalPoint r k).1 =
      eqSemiAxisSqA r k / Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) + 1 / 2 := by rfl

@[simp] theorem optimalPoint_snd (r k : ℝ) :
    (optimalPoint r k).2 =
      eqSemiAxisSqB r k / Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) + k / 2 := by rfl

/-- Dispersal formula `D* = (x₁² - x₁) / (x₂ - x₁)` evaluated at `optimalPoint r k`. -/
noncomputable def optimalDispersal (r k : ℝ) : ℝ :=
  ellipseDispersal (optimalPoint r k)

theorem optimalDispersal_def (r k : ℝ) :
    optimalDispersal r k = ellipseDispersal (optimalPoint r k) := by rfl

/-- Critical carrying-capacity threshold `k*(r) = r (3 + r) / (1 + 3 r)` separating finite positive
optimal dispersal from asymptotic perfect-mixing optimality. -/
noncomputable def critCarryingCap (r : ℝ) : ℝ :=
  r * (3 + r) / (1 + 3 * r)

theorem critCarryingCap_def (r : ℝ) :
    critCarryingCap r = r * (3 + r) / (1 + 3 * r) := by rfl

@[simp] theorem critCarryingCap_apply (r : ℝ) :
    critCarryingCap r = r * (3 + r) / (1 + 3 * r) := by rfl

/-- Dimensional upper bound `Ω̄*` on total population for patches with growth rates `r₁, r₂` and
carrying capacities `k₁, k₂`. -/
noncomputable def dimensionalOptimalTotalPop (r₁ r₂ k₁ k₂ : ℝ) : ℝ :=
  (Real.sqrt ((k₁ + k₂) ^ 2 + (r₁ - r₂) ^ 2 / (r₁ * r₂) * k₁ * k₂) + k₁ + k₂) / 2

theorem dimensionalOptimalTotalPop_def (r₁ r₂ k₁ k₂ : ℝ) :
    dimensionalOptimalTotalPop r₁ r₂ k₁ k₂ =
      (Real.sqrt ((k₁ + k₂) ^ 2 + (r₁ - r₂) ^ 2 / (r₁ * r₂) * k₁ * k₂) + k₁ + k₂) / 2 := by rfl

/-- Dimensional optimal dispersal rate `D̄* = r₁ D*` pulled back from dimensionless units
`D = D̄ / r₁`. -/
noncomputable def dimensionalOptimalDispersal (r₁ r₂ k₁ k₂ : ℝ) : ℝ :=
  r₁ * optimalDispersal (r₂ / r₁) (k₂ / k₁)

theorem dimensionalOptimalDispersal_def (r₁ r₂ k₁ k₂ : ℝ) :
    dimensionalOptimalDispersal r₁ r₂ k₁ k₂ = r₁ * optimalDispersal (r₂ / r₁) (k₂ / k₁) := by rfl

/-! ### 8. Coexistence Equilibrium `P₃(D)` and Total Population `Ω(D)` -/

/-- Existence of a coexistence equilibrium in `(0, ∞)²` for positive `r, k` and `D ≥ 0`. -/
private lemma exists_coexistence_aux {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    ∃ p : ℝ × ℝ, p ∈ coexistenceSet r k D := by
  rcases hD.eq_or_lt with rfl | hDpos
  · refine ⟨(1, k), ?_⟩
    simp [coexistenceSet, equilibriumSet, metapopField, openQuadrant, hk, hk.ne']
  · let α : ℝ := r / k
    have hα : 0 < α := div_pos hr hk
    let x2f : ℝ → ℝ := fun x₁ ↦ (r - D + Real.sqrt ((D - r) ^ 2 + 4 * α * D * x₁)) / (2 * α)
    let F : ℝ → ℝ := fun x₁ ↦ x₁ * (1 - x₁) + D * (x2f x₁ - x₁)
    have hx2_pos : ∀ {x₁ : ℝ}, 0 < x₁ → 0 < x2f x₁ := by
      intro x₁ hx₁
      have hsq : (D - r) ^ 2 < (D - r) ^ 2 + 4 * α * D * x₁ := by
        linarith [mul_pos (mul_pos hα hDpos) hx₁]
      have hlt : |D - r| < Real.sqrt ((D - r) ^ 2 + 4 * α * D * x₁) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      have hle : D - r ≤ |D - r| := le_abs_self (D - r)
      have hnum : 0 < r - D + Real.sqrt ((D - r) ^ 2 + 4 * α * D * x₁) := by linarith
      exact div_pos hnum (by positivity)
    have hx2_eq : ∀ {x₁ : ℝ}, 0 ≤ x₁ →
        r * x2f x₁ * (1 - x2f x₁ / k) + D * (x₁ - x2f x₁) = 0 := by
      intro x₁ hx₁
      have hdisc : 0 ≤ (D - r) ^ 2 + 4 * α * D * x₁ := by positivity
      have hsq := Real.sq_sqrt hdisc
      have hquad : α * (x2f x₁) ^ 2 + (D - r) * x2f x₁ - D * x₁ = 0 := by
        dsimp only [x2f]
        calc α * ((r - D + Real.sqrt ((D - r) ^ 2 + 4 * α * D * x₁)) / (2 * α)) ^ 2 +
              (D - r) * ((r - D + Real.sqrt ((D - r) ^ 2 + 4 * α * D * x₁)) / (2 * α)) - D * x₁
          _ = ((r - D) ^ 2 + 2 * (r - D) * Real.sqrt ((D - r) ^ 2 + 4 * α * D * x₁) +
                Real.sqrt ((D - r) ^ 2 + 4 * α * D * x₁) ^ 2 +
                2 * (D - r) * (r - D + Real.sqrt ((D - r) ^ 2 + 4 * α * D * x₁)) -
                4 * α * D * x₁) / (4 * α) := by
              field_simp [hα.ne']
              ring
          _ = 0 := by
              rw [hsq]
              ring
      have hrel : r * x2f x₁ * (1 - x2f x₁ / k) + D * (x₁ - x2f x₁) =
          -(α * (x2f x₁) ^ 2 + (D - r) * x2f x₁ - D * x₁) := by
        dsimp only [α]; field_simp [hk.ne']; ring
      rw [hrel, hquad, neg_zero]
    let M : ℝ := max 1 k + 1
    have hM_pos : 1 < M := by dsimp [M]; linarith [le_max_left (1 : ℝ) k]
    have hM_gt_k : k < M := by dsimp [M]; linarith [le_max_right (1 : ℝ) k]
    have hFM : F M < 0 := by
      have hx2M_lt : x2f M < M := by
        have hM_quad : D * M < α * M ^ 2 + (D - r) * M := by
          have : α * M ^ 2 + (D - r) * M - D * M = r / k * M * (M - k) := by
            dsimp [α]; field_simp [hk.ne']; ring
          linarith [mul_pos (mul_pos hα (by linarith : 0 < M)) (sub_pos.mpr hM_gt_k)]
        have hx2_quad : α * (x2f M) ^ 2 + (D - r) * x2f M = D * M := by
          have h0 := hx2_eq (by linarith : 0 ≤ M)
          have hrel : r * x2f M * (1 - x2f M / k) + D * (M - x2f M) =
              -(α * (x2f M) ^ 2 + (D - r) * x2f M - D * M) := by
            dsimp [α]; field_simp [hk.ne']; ring
          linarith
        by_contra hge
        push Not at hge
        have hdiff : 0 ≤ (x2f M - M) * (α * (x2f M + M) + (D - r)) := by
          have hαM : r < α * M := by
            dsimp [α]; rw [div_mul_eq_mul_div, lt_div_iff₀ hk]; nlinarith
          have hαx : r < α * x2f M := lt_of_lt_of_le hαM (mul_le_mul_of_nonneg_left hge hα.le)
          exact mul_nonneg (sub_nonneg.mpr hge) (by linarith)
        have hexp : (x2f M - M) * (α * (x2f M + M) + (D - r)) =
            (α * (x2f M) ^ 2 + (D - r) * x2f M) - (α * M ^ 2 + (D - r) * M) := by ring
        linarith
      dsimp only [F]
      have h1 : M * (1 - M) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have h2 : D * (x2f M - M) < 0 := mul_neg_of_pos_of_neg hDpos (sub_neg.mpr hx2M_lt)
      linarith
    have hF_pos : ∃ ε : ℝ, 0 < ε ∧ ε < M ∧ 0 < F ε := by
      by_cases hrD : D < r
      · have hx20 : x2f 0 = (r - D) / α := by
          dsimp only [x2f]
          have hsqrt : Real.sqrt ((D - r) ^ 2 + 4 * α * D * 0) = r - D := by
            rw [mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.mpr hrD), neg_sub]
          rw [hsqrt]; ring
        have hF0 : 0 < F 0 := by
          dsimp only [F]; rw [hx20]; simp only [zero_mul, sub_zero, zero_add]
          exact mul_pos hDpos (div_pos (sub_pos.mpr hrD) hα)
        have hcont : Continuous F := by dsimp only [F, x2f]; fun_prop
        have hev := (hcont.tendsto 0).eventually (Ioi_mem_nhds hF0)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        let ε := min (δ / 2) (1 / 2)
        have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
        refine ⟨ε, hε0, by dsimp [ε]; linarith [min_le_right (δ / 2) (1 / 2)], hball (y := ε) ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      · push Not at hrD
        have hx2_rat : ∀ ε > 0,
            x2f ε = 2 * D * ε / (D - r + Real.sqrt ((D - r) ^ 2 + 4 * α * D * ε)) := by
          intro ε hε
          have hden : 0 < D - r + Real.sqrt ((D - r) ^ 2 + 4 * α * D * ε) := by
            have h1 : 0 < Real.sqrt ((D - r) ^ 2 + 4 * α * D * ε) :=
              Real.sqrt_pos.mpr (by positivity)
            linarith
          dsimp only [x2f]
          rw [div_eq_div_iff (by positivity) hden.ne']
          have hsq := Real.sq_sqrt (by positivity : 0 ≤ (D - r) ^ 2 + 4 * α * D * ε)
          nlinarith [hsq]
        let g : ℝ → ℝ := fun ε ↦
          (1 - ε - D) * (D - r + Real.sqrt ((D - r) ^ 2 + 4 * α * D * ε)) + 2 * D ^ 2
        have hg0 : 0 < g 0 := by
          dsimp only [g]
          have hsqrt : Real.sqrt ((D - r) ^ 2 + 4 * α * D * 0) = D - r := by
            rw [mul_zero, add_zero, Real.sqrt_sq (sub_nonneg.mpr hrD)]
          rw [hsqrt]
          have : (1 - 0 - D) * (D - r + (D - r)) + 2 * D ^ 2 = 2 * (D - r + D * r) := by ring
          rw [this]; nlinarith [mul_pos hDpos hr]
        have hg_cont : Continuous g := by dsimp only [g]; fun_prop
        have hev := (hg_cont.tendsto 0).eventually (Ioi_mem_nhds hg0)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        let ε := min (δ / 2) (1 / 2)
        have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
        have hgε : 0 < g ε := by
          apply hball
          rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        refine ⟨ε, hε0, by dsimp [ε]; linarith [min_le_right (δ / 2) (1 / 2)], ?_⟩
        have hden : 0 < D - r + Real.sqrt ((D - r) ^ 2 + 4 * α * D * ε) := by
          have : 0 < Real.sqrt ((D - r) ^ 2 + 4 * α * D * ε) :=
            Real.sqrt_pos.mpr (by positivity)
          linarith
        have hFε : F ε = ε * g ε / (D - r + Real.sqrt ((D - r) ^ 2 + 4 * α * D * ε)) := by
          dsimp only [F, g]
          rw [hx2_rat ε hε0]
          field_simp [hden.ne']
          ring
        rw [hFε]
        exact div_pos (mul_pos hε0 hgε) hden
    obtain ⟨ε, hε0, hεM, hFε⟩ := hF_pos
    have hF_cont : ContinuousOn F (uIcc ε M) := by
      rw [uIcc_of_le hεM.le]; dsimp only [F, x2f]; fun_prop
    have h0_mem : (0 : ℝ) ∈ uIcc (F ε) (F M) :=
      mem_uIcc.mpr (Or.inr ⟨hFM.le, hFε.le⟩)
    obtain ⟨x₁, hx₁_mem, hx₁_root⟩ := intermediate_value_uIcc hF_cont h0_mem
    rw [uIcc_of_le hεM.le] at hx₁_mem
    have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hε0 hx₁_mem.1
    refine ⟨(x₁, x2f x₁), ?_⟩
    rw [mem_coexistenceSet_iff]
    refine ⟨Prod.ext hx₁_root (hx2_eq hx₁_pos.le), hx₁_pos, hx2_pos hx₁_pos⟩

/-- Uniqueness of the coexistence equilibrium in `(0, ∞)²` for `r > 0, k > 0, D ≥ 0` via the
Goh–Volterra identity. -/
private lemma unique_coexistence_aux {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D)
    {p q : ℝ × ℝ} (hp : p ∈ coexistenceSet r k D) (hq : q ∈ coexistenceSet r k D) :
    p = q := by
  obtain ⟨hp_eq, hp1, hp2⟩ := mem_coexistenceSet_iff.mp hp
  obtain ⟨hq_eq, hq1, hq2⟩ := mem_coexistenceSet_iff.mp hq
  have hp10 := congr_arg Prod.fst hp_eq
  have hp20 := congr_arg Prod.snd hp_eq
  have hq10 := congr_arg Prod.fst hq_eq
  have hq20 := congr_arg Prod.snd hq_eq
  simp only [metapopField_fst, metapopField_snd] at hp10 hp20 hq10 hq20
  have hid : p.1 * (q.1 - p.1) *
        ((q.1 * (1 - q.1) + D * (q.2 - q.1)) / q.1 -
          (p.1 * (1 - p.1) + D * (p.2 - p.1)) / p.1) +
      p.2 * (q.2 - p.2) *
        ((r * q.2 * (1 - q.2 / k) + D * (q.1 - q.2)) / q.2 -
          (r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2)) / p.2) =
      -p.1 * (q.1 - p.1) ^ 2 - r / k * p.2 * (q.2 - p.2) ^ 2 -
        D * (q.2 * p.1 - q.1 * p.2) ^ 2 / (q.1 * q.2) := by
    field_simp [hp1.ne', hp2.ne', hq1.ne', hq2.ne', hk.ne']
    ring
  rw [hp10, hp20, hq10, hq20] at hid
  simp only [zero_div, sub_self, mul_zero, add_zero] at hid
  have hterm1 : 0 ≤ p.1 * (q.1 - p.1) ^ 2 := by positivity
  have hterm2 : 0 ≤ r / k * p.2 * (q.2 - p.2) ^ 2 := by positivity
  have hterm3 : 0 ≤ D * (q.2 * p.1 - q.1 * p.2) ^ 2 / (q.1 * q.2) := by positivity
  have hsq1 : p.1 * (q.1 - p.1) ^ 2 = 0 := by linarith
  have hsq2 : r / k * p.2 * (q.2 - p.2) ^ 2 = 0 := by linarith
  have h1 : q.1 = p.1 := by
    have h0 := (mul_eq_zero.mp hsq1).resolve_left hp1.ne'
    linarith [sq_eq_zero_iff.mp h0]
  have h2 : q.2 = p.2 := by
    have hrk : r / k * p.2 ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp hsq2).resolve_left hrk
    linarith [sq_eq_zero_iff.mp h0]
  exact Prod.ext h1.symm h2.symm

/-- Existence and uniqueness of the coexistence equilibrium `P₃(D)` in the open first quadrant
`(0, ∞)²` for all `r > 0`, `k > 0`, and `D ≥ 0`. -/
theorem existsUnique_coexistenceEq {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    ∃! p : ℝ × ℝ, p ∈ coexistenceSet r k D := by
  obtain ⟨p, hp⟩ := exists_coexistence_aux hr hk hD
  exact ⟨p, hp, fun q hq ↦ unique_coexistence_aux hr hk hD hq hp⟩

/-- The unique coexistence equilibrium `P₃(D)` in `(0, ∞)²` for `r > 0`, `k > 0`, and `D ≥ 0`
(defaulting to `(0, 0)` outside that parameter domain). -/
noncomputable def coexistenceEq (r k D : ℝ) : ℝ × ℝ := by
  classical
  exact if h : 0 < r ∧ 0 < k ∧ 0 ≤ D then
    (exists_coexistence_aux h.1 h.2.1 h.2.2).choose
  else (0, 0)

/-- For `r, k > 0` and `D ≥ 0`, `coexistenceEq r k D` lies in `coexistenceSet r k D`. -/
theorem coexistenceEq_mem {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    coexistenceEq r k D ∈ coexistenceSet r k D := by
  classical
  have h : 0 < r ∧ 0 < k ∧ 0 ≤ D := ⟨hr, hk, hD⟩
  simp only [coexistenceEq, h]
  exact (exists_coexistence_aux hr hk hD).choose_spec

/-- Uniqueness characterization of `coexistenceEq r k D` in `coexistenceSet r k D`. -/
theorem coexistenceEq_eq_iff {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) {p : ℝ × ℝ} :
    p = coexistenceEq r k D ↔ p ∈ coexistenceSet r k D :=
  ⟨fun h ↦ h ▸ coexistenceEq_mem hr hk hD,
   fun hp ↦ unique_coexistence_aux hr hk hD hp (coexistenceEq_mem hr hk hD)⟩

@[simp] theorem metapopField_coexistenceEq {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    metapopField r k D (coexistenceEq r k D) = (0, 0) :=
  (mem_coexistenceSet_iff.mp (coexistenceEq_mem hr hk hD)).1

/-- The first patch coordinate of `coexistenceEq r k D` is strictly positive. -/
theorem coexistenceEq_fst_pos {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    0 < (coexistenceEq r k D).1 :=
  (mem_coexistenceSet_iff.mp (coexistenceEq_mem hr hk hD)).2.1

/-- The second patch coordinate of `coexistenceEq r k D` is strictly positive. -/
theorem coexistenceEq_snd_pos {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    0 < (coexistenceEq r k D).2 :=
  (mem_coexistenceSet_iff.mp (coexistenceEq_mem hr hk hD)).2.2

@[simp] theorem coexistenceEq_zero_disp {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    coexistenceEq r k 0 = (1, k) := by
  symm
  rw [coexistenceEq_eq_iff hr hk le_rfl, mem_coexistenceSet_iff]
  simp [metapopField, hk, hk.ne']

/-- Total equilibrium metapopulation `Ω(D) = ‖P₃(D)‖₁ = x̄₁(D) + x̄₂(D)` for `r > 0`, `k > 0`,
`D ≥ 0`. -/
noncomputable def totalPop (r k D : ℝ) : ℝ :=
  (coexistenceEq r k D).1 + (coexistenceEq r k D).2

theorem totalPop_def (r k D : ℝ) :
    totalPop r k D = (coexistenceEq r k D).1 + (coexistenceEq r k D).2 := by rfl

@[simp] theorem totalPop_apply (r k D : ℝ) :
    totalPop r k D = (coexistenceEq r k D).1 + (coexistenceEq r k D).2 := by rfl

/-- At zero dispersal (`D = 0`), the total coexistence population equals `1 + k`. -/
theorem totalPop_zero_disp {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    totalPop r k 0 = 1 + k := by
  simp [hr, hk]

end Papers.arxiv_2308_01364
