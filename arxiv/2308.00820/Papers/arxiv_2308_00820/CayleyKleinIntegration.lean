module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Blanco, F. Jiménez Alburquerque, J. de
   Lucas, C. Sardón, "Geometry preserving numerical methods for physical systems with
   finite-dimensional Lie algebras", arXiv:2308.00820, https://arxiv.org/abs/2308.00820, DOI:
   https://doi.org/10.1007/s00332-023-10000-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.CayleyKlein
public import PaperLib.NumericalAnalysis.TimeIntegration.LieGroupIntegrators
public import PaperLib.NumericalAnalysis.TimeIntegration.MagnusOrderFour
public import PaperLib.NumericalAnalysis.TimeIntegration.RKMK
public import PaperLib.NumericalAnalysis.TimeIntegration.RKMKOrderFour

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.Normed

/-!
# Cayley--Klein Lie Systems on Curved Spaces and Geometric Integration (§5)

This module formalizes Section 5 of Blanco, Jiménez Alburquerque, de Lucas, and Sardón
(`arXiv:2308.00820v2`), covering:

1. **Cayley--Klein Lie algebras, Lie groups, homogeneous spaces, and 9 geometries (§5)**:
   the two-parameter Lie algebra $\mathfrak{so}_{\kappa_1,\kappa_2}(3)$ with generators
   $P_1, P_2, J_{12}$, one-parameter exponential subgroups in $\mathrm{SO}_{\kappa_1,\kappa_2}(3)$,
   $\kappa$-trigonometric identities and derivatives, the isotropy subgroup
   $\mathrm{SO}_{\kappa_2}(2)$ of the origin $O = (1, 0, 0)$, the ambient quadric
   $\Sigma_{\boldsymbol{\kappa}} = \{v \in \mathbb{R}^3 \mid I_{\boldsymbol{\kappa}}(v) = 1\}$,
   geodesic parallel and geodesic polar charts, and the classification of all 9 Cayley--Klein
   curvature-signature regimes ($\mathbf{S}^2, \mathbf{H}^2, \mathbf{E}^2, \mathbf{AdS}^{1+1},
   \mathbf{dS}^{1+1}, \mathbf{M}^{1+1}, \mathbf{NH}_+^{1+1}, \mathbf{NH}_-^{1+1},
   \mathbf{G}^{1+1}$).
2. **Lie systems on curved spaces and the 7-step reduction (§5.1)**:
   exact conservation of $I(x_0, x_1, x_2) = x_0^2 + \kappa_1 x_1^2 + \kappa_1 \kappa_2 x_2^2$
   along solutions of the non-autonomous Lie system, opposite-structure-constant generators
   $M_{P_1}, M_{P_2}, M_{J_{12}}$, explicit one-parameter flows
   $\Phi_{P_1}, \Phi_{P_2}, \Phi_{J_{12}}$, second-kind exponential factorization and local
   coordinate inversion, reduction to the automorphic matrix ODE $Y'(t) = A(t) Y(t)$, and exact
   discrete invariant preservation along Magnus 2, Magnus 4, and classical RKMK4 rollouts.
3. **Particular benchmark example on $[3, 4]$ (§5.2)**:
   complete verification for $(\kappa_1, \kappa_2) = (4/5, -1/2)$, $b_1(t) = t^2$,
   $b_2(t) = \sin t$, $b_{12}(t) = \log(t + 1)$, and $x_0 = (1, 1, 1)$: initial level
   $I(x_0) = 7/5$, $C^\infty$ regularity of $A(t)$ on $[3, 4]$, exact discrete preservation of
   $I(x_k) = 7/5$ at every step of Magnus 2, Magnus 4, and RKMK4, and global $O(h^4)$
   convergence on $[3, 4]$ for Magnus 4 and RKMK4.

All theorems are proved from standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_00820

open Filter Matrix Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

/-! ### 1. Cayley--Klein Lie Algebras, Groups, Homogeneous Spaces, and 9 Regimes (§5) -/

section CayleyKleinSpaces

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Elementary `3 × 3` matrix unit `e_{ij}` with `1` at `(i, j)` and `0` elsewhere. -/
def ckBasisUnit (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.single i j 1

/-- Explicit matrix-unit expansion of the canonical Cayley--Klein generators `P₁, P₂, J₁₂`. -/
theorem ckGenerators_eq_single (κ₁ κ₂ : ℝ) :
    Geometry.ckP1 κ₁ = (-κ₁) • ckBasisUnit 0 1 + ckBasisUnit 1 0 ∧
    Geometry.ckP2 κ₁ κ₂ = (-κ₁ * κ₂) • ckBasisUnit 0 2 + ckBasisUnit 2 0 ∧
    Geometry.ckJ12 κ₂ = (-κ₂) • ckBasisUnit 1 2 + ckBasisUnit 2 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ckBasisUnit, Matrix.single]

/-- Structure constants, `I_{κ₁,κ₂}`-skewness, and linear independence of `{P₁, P₂, J₁₂}` in
`so_{κ₁,κ₂}(3)`. -/
theorem ckLieAlgebra_structure (κ₁ κ₂ : ℝ) :
    ⁅Geometry.ckJ12 κ₂, Geometry.ckP1 κ₁⁆ = Geometry.ckP2 κ₁ κ₂ ∧
    ⁅Geometry.ckJ12 κ₂, Geometry.ckP2 κ₁ κ₂⁆ = (-κ₂) • Geometry.ckP1 κ₁ ∧
    ⁅Geometry.ckP1 κ₁, Geometry.ckP2 κ₁ κ₂⁆ = κ₁ • Geometry.ckJ12 κ₂ ∧
    Geometry.ckP1 κ₁ ∈ Geometry.ckLieSubalgebra κ₁ κ₂ ∧
    Geometry.ckP2 κ₁ κ₂ ∈ Geometry.ckLieSubalgebra κ₁ κ₂ ∧
    Geometry.ckJ12 κ₂ ∈ Geometry.ckLieSubalgebra κ₁ κ₂ ∧
    LinearIndependent ℝ ![Geometry.ckP1 κ₁, Geometry.ckP2 κ₁ κ₂, Geometry.ckJ12 κ₂] :=
  ⟨Geometry.bracket_ckJ12_ckP1 κ₁ κ₂,
   Geometry.bracket_ckJ12_ckP2 κ₁ κ₂,
   Geometry.bracket_ckP1_ckP2 κ₁ κ₂,
   Geometry.isCKSkewMatrix_ckP1 κ₁ κ₂,
   Geometry.isCKSkewMatrix_ckP2 κ₁ κ₂,
   Geometry.isCKSkewMatrix_ckJ12 κ₁ κ₂,
   Geometry.linearIndependent_ckGenerators κ₁ κ₂⟩

/-- One-parameter matrix exponentials of `P₁, P₂, J₁₂` and membership in `SO_{κ₁,κ₂}(3)`. -/
theorem ckOneParam_exponentials (κ₁ κ₂ lam₁ lam₂ lam₃ : ℝ) :
    NormedSpace.exp (lam₁ • Geometry.ckP1 κ₁) = Geometry.ckExpP1Matrix κ₁ lam₁ ∧
    NormedSpace.exp (lam₂ • Geometry.ckP2 κ₁ κ₂) = Geometry.ckExpP2Matrix κ₁ κ₂ lam₂ ∧
    NormedSpace.exp (lam₃ • Geometry.ckJ12 κ₂) = Geometry.ckExpJ12Matrix κ₂ lam₃ ∧
    Geometry.ckExpP1 κ₁ lam₁ ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂ ∧
    Geometry.ckExpP2 κ₁ κ₂ lam₂ ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂ ∧
    Geometry.ckExpJ12 κ₂ lam₃ ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂ :=
  ⟨Geometry.exp_smul_ckP1 κ₁ lam₁,
   Geometry.exp_smul_ckP2 κ₁ κ₂ lam₂,
   Geometry.exp_smul_ckJ12 κ₂ lam₃,
   Geometry.ckExpP1_mem_ckOrthogonalSubgroup κ₁ κ₂ lam₁,
   Geometry.ckExpP2_mem_ckOrthogonalSubgroup κ₁ κ₂ lam₂,
   Geometry.ckExpJ12_mem_ckOrthogonalSubgroup κ₁ κ₂ lam₃⟩

/-- Parabolic (`κ = 0`) specialization and differential identities for `C_κ, S_κ, T_κ, V_κ`. -/
theorem ckTrig_identities_and_derivs (κ t : ℝ) :
    (Geometry.ckCos 0 t = 1 ∧ Geometry.ckSin 0 t = t ∧
      Geometry.ckTan 0 t = t ∧ Geometry.ckVersin 0 t = t ^ 2 / 2) ∧
    (Geometry.ckCos κ t ^ 2 + κ * Geometry.ckSin κ t ^ 2 = 1 ∧
      Geometry.ckCos κ (2 * t) = Geometry.ckCos κ t ^ 2 - κ * Geometry.ckSin κ t ^ 2 ∧
      Geometry.ckSin κ (2 * t) = 2 * Geometry.ckSin κ t * Geometry.ckCos κ t) ∧
    (HasDerivAt (Geometry.ckCos κ) (-κ * Geometry.ckSin κ t) t ∧
      HasDerivAt (Geometry.ckSin κ) (Geometry.ckCos κ t) t ∧
      HasDerivAt (Geometry.ckVersin κ) (Geometry.ckSin κ t) t) :=
  ⟨⟨Geometry.ckCos_zero t, Geometry.ckSin_zero t, Geometry.ckTan_zero t, Geometry.ckVersin_zero t⟩,
   ⟨Geometry.ckCos_sq_add_mul_ckSin_sq κ t, Geometry.ckCos_two_mul κ t, Geometry.ckSin_two_mul κ t⟩,
   ⟨Geometry.hasDerivAt_ckCos κ t, Geometry.hasDerivAt_ckSin κ t, Geometry.hasDerivAt_ckVersin κ t⟩⟩

/-- Basepoint origin `O = (1, 0, 0)` of the homogeneous space `S^2_{[κ₁], κ₂}`. -/
def ckOrigin : Fin 3 → ℝ := ![1, 0, 0]

/-- Isotropy subgroup `H₀ = SO_{κ₂}(2) ≤ SO_{κ₁,κ₂}(3)` stabilizing the origin `O = (1, 0, 0)`. -/
def ckIsotropySubgroup (κ₁ κ₂ : ℝ) : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℝ) where
  carrier := { g | g ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂ ∧
    (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ckOrigin = ckOrigin }
  one_mem' := ⟨(Geometry.ckOrthogonalSubgroup κ₁ κ₂).one_mem, by simp [ckOrigin]⟩
  mul_mem' {a b} ha hb :=
    ⟨(Geometry.ckOrthogonalSubgroup κ₁ κ₂).mul_mem ha.1 hb.1, by
      rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hb.2, ha.2]⟩
  inv_mem' {g} hg :=
    ⟨(Geometry.ckOrthogonalSubgroup κ₁ κ₂).inv_mem hg.1, by
      calc
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ckOrigin
            = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ckOrigin) := by rw [hg.2]
        _ = (((g⁻¹ * g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
              Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ckOrigin := by
            rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec]
        _ = ckOrigin := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]⟩

/-- Membership characterization for `ckIsotropySubgroup κ₁ κ₂`. -/
@[simp] theorem mem_ckIsotropySubgroup_iff {κ₁ κ₂ : ℝ}
    {g : Matrix.GeneralLinearGroup (Fin 3) ℝ} :
    g ∈ ckIsotropySubgroup κ₁ κ₂ ↔
      g ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂ ∧
        (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ckOrigin = ckOrigin :=
  Iff.rfl

/-- Every rotation exponential `exp(φ J₁₂)` lies in the isotropy subgroup `H₀ = SO_{κ₂}(2)`. -/
theorem ckExpJ12_mem_ckIsotropySubgroup (κ₁ κ₂ φ : ℝ) :
    Geometry.ckExpJ12 κ₂ φ ∈ ckIsotropySubgroup κ₁ κ₂ :=
  ⟨Geometry.ckExpJ12_mem_ckOrthogonalSubgroup κ₁ κ₂ φ,
   Geometry.ckExpJ12Matrix_mulVec_origin κ₂ φ⟩

/-- Ambient Cayley--Klein quadric `Σ_{κ₁,κ₂} = {v ∈ ℝ³ | x₀² + κ₁ x₁² + κ₁ κ₂ x₂² = 1}`. -/
def ckAmbientQuadric (κ₁ κ₂ : ℝ) : Set (Fin 3 → ℝ) :=
  { v | Geometry.ckForm κ₁ κ₂ v = 1 }

/-- The orbit map `g ↦ g *ᵥ O` is constant on left cosets of `H₀ = ckIsotropySubgroup κ₁ κ₂` and
maps `SO_{κ₁,κ₂}(3)` into the ambient quadric `Σ_{κ₁,κ₂}`. -/
theorem ckHomogeneousOrbit_wellDefined (κ₁ κ₂ : ℝ)
    {g : Matrix.GeneralLinearGroup (Fin 3) ℝ} (hg : g ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂) :
    (∀ h ∈ ckIsotropySubgroup κ₁ κ₂,
      ((g * h : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ckOrigin =
        (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ckOrigin) ∧
    ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ckOrigin) ∈ ckAmbientQuadric κ₁ κ₂ := by
  refine ⟨fun h hh ↦ ?_, ?_⟩
  · rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hh.2]
  · change Geometry.ckForm κ₁ κ₂ ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ckOrigin) = 1
    rw [(Geometry.mem_ckOrthogonalSubgroup_iff.mp hg).ckForm_mulVec, Geometry.ckForm_def]
    simp [ckOrigin]

/-- When `κ₁ = 0`, the ambient quadric `Σ_{0,κ₂}` splits into the two parallel planes `x₀ = ±1`. -/
theorem mem_ckAmbientQuadric_zero_iff (κ₂ : ℝ) (v : Fin 3 → ℝ) :
    v ∈ ckAmbientQuadric 0 κ₂ ↔ v 0 = 1 ∨ v 0 = -1 := by
  change Geometry.ckForm 0 κ₂ v = 1 ↔ v 0 = 1 ∨ v 0 = -1
  rw [Geometry.ckForm_def]
  simp [sq_eq_one_iff]

/-- Geodesic parallel `(x, y)` and geodesic polar `(r, φ)` charts on `Σ_{κ₁,κ₂}` (`\eqref{cn}`). -/
theorem ckGeodesicCharts_summary (κ₁ κ₂ x y r φ : ℝ) :
    Geometry.ckGeodesicParallel κ₁ κ₂ x y ∈ ckAmbientQuadric κ₁ κ₂ ∧
    Geometry.ckGeodesicPolar κ₁ κ₂ r φ ∈ ckAmbientQuadric κ₁ κ₂ ∧
    (Geometry.ckGeodesicParallel κ₁ κ₂ x y = Geometry.ckGeodesicPolar κ₁ κ₂ r φ →
      Geometry.ckCos κ₁ r ≠ 0 → Geometry.ckCos (κ₁ * κ₂) y ≠ 0 →
      Geometry.ckTan κ₁ x = Geometry.ckTan κ₁ r * Geometry.ckCos κ₂ φ) :=
  ⟨Geometry.ckForm_ckGeodesicParallel κ₁ κ₂ x y,
   Geometry.ckForm_ckGeodesicPolar κ₁ κ₂ r φ,
   fun h hr hy ↦ Geometry.ckTan_eq_ckTan_mul_ckCos_of_geodesic_eq h hr hy⟩

/-- The 9 two-dimensional Cayley--Klein geometries classified by `(sgn κ₁, sgn κ₂)`. -/
inductive CKGeometryRegime : Type
  | spherical
  | hyperbolic
  | euclidean
  | antiDeSitter
  | deSitter
  | minkowski
  | newtonHookeOsc
  | newtonHookeExp
  | galilean
  deriving DecidableEq, Repr

/-- Classification of `(κ₁, κ₂) : ℝ × ℝ` into one of the 9 Cayley--Klein geometry regimes. -/
noncomputable def classifyCKRegime (κ₁ κ₂ : ℝ) : CKGeometryRegime :=
  if 0 < κ₂ then
    if 0 < κ₁ then .spherical else if κ₁ < 0 then .hyperbolic else .euclidean
  else if κ₂ < 0 then
    if 0 < κ₁ then .antiDeSitter else if κ₁ < 0 then .deSitter else .minkowski
  else
    if 0 < κ₁ then .newtonHookeOsc else if κ₁ < 0 then .newtonHookeExp else .galilean

/-- Characterization of the 9 Cayley--Klein geometry regimes by curvature/signature signs. -/
theorem classifyCKRegime_spec (κ₁ κ₂ : ℝ) :
    (classifyCKRegime κ₁ κ₂ = .spherical ↔ 0 < κ₁ ∧ 0 < κ₂) ∧
    (classifyCKRegime κ₁ κ₂ = .hyperbolic ↔ κ₁ < 0 ∧ 0 < κ₂) ∧
    (classifyCKRegime κ₁ κ₂ = .euclidean ↔ κ₁ = 0 ∧ 0 < κ₂) ∧
    (classifyCKRegime κ₁ κ₂ = .antiDeSitter ↔ 0 < κ₁ ∧ κ₂ < 0) ∧
    (classifyCKRegime κ₁ κ₂ = .deSitter ↔ κ₁ < 0 ∧ κ₂ < 0) ∧
    (classifyCKRegime κ₁ κ₂ = .minkowski ↔ κ₁ = 0 ∧ κ₂ < 0) ∧
    (classifyCKRegime κ₁ κ₂ = .newtonHookeOsc ↔ 0 < κ₁ ∧ κ₂ = 0) ∧
    (classifyCKRegime κ₁ κ₂ = .newtonHookeExp ↔ κ₁ < 0 ∧ κ₂ = 0) ∧
    (classifyCKRegime κ₁ κ₂ = .galilean ↔ κ₁ = 0 ∧ κ₂ = 0) := by
  unfold classifyCKRegime
  rcases lt_trichotomy κ₁ 0 with h₁ | h₁ | h₁ <;>
    rcases lt_trichotomy κ₂ 0 with h₂ | h₂ | h₂ <;>
    simp_all [lt_asymm, ne_of_lt, ne_of_gt]

/-- Standard normalized representatives `(κ₁, κ₂) ∈ {-1, 0, 1}²` for all 9 Cayley--Klein spaces. -/
theorem classifyCKRegime_models :
    classifyCKRegime 1 1 = .spherical ∧
    classifyCKRegime (-1) 1 = .hyperbolic ∧
    classifyCKRegime 0 1 = .euclidean ∧
    classifyCKRegime 1 (-1) = .antiDeSitter ∧
    classifyCKRegime (-1) (-1) = .deSitter ∧
    classifyCKRegime 0 (-1) = .minkowski ∧
    classifyCKRegime 1 0 = .newtonHookeOsc ∧
    classifyCKRegime (-1) 0 = .newtonHookeExp ∧
    classifyCKRegime 0 0 = .galilean := by
  simp only [classifyCKRegime]
  norm_num

end CayleyKleinSpaces

/-! ### 2. Lie System on Curved Spaces and 7-Step Reduction (§5.1) -/

section LieSystemReduction

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Coefficient matrix `A(t)` of the non-autonomous Cayley--Klein Lie system `\eqref{sistema}`:
`x₀' = b₁(t) κ₁ x₁ + b₂(t) κ₁ κ₂ x₂`, `x₁' = -b₁(t) x₀ + b₁₂(t) κ₂ x₂`,
`x₂' = -b₂(t) x₀ - b₁₂(t) x₁`. -/
def ckSystemMatrix (κ₁ κ₂ : ℝ) (b₁ b₂ b₁₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => b₁ t * κ₁
    | 0, 2 => b₂ t * (κ₁ * κ₂)
    | 1, 0 => -b₁ t
    | 1, 2 => b₁₂ t * κ₂
    | 2, 0 => -b₂ t
    | 2, 1 => -b₁₂ t
    | _, _ => 0

/-- Componentwise expansion of `ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t *ᵥ x` matching
`\eqref{sistema}`. -/
@[simp] theorem ckSystemMatrix_mulVec (κ₁ κ₂ : ℝ) (b₁ b₂ b₁₂ : ℝ → ℝ) (t : ℝ)
    (x : Fin 3 → ℝ) :
    ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t *ᵥ x =
      ![b₁ t * κ₁ * x 1 + b₂ t * (κ₁ * κ₂) * x 2,
        -b₁ t * x 0 + b₁₂ t * κ₂ * x 2,
        -b₂ t * x 0 - b₁₂ t * x 1] := by
  ext i
  fin_cases i <;>
    simp [ckSystemMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- Exact time-derivative vanishing of `I(x₀, x₁, x₂) = ckForm κ₁ κ₂ x` along any solution of
`\eqref{sistema}`. -/
theorem hasDerivAt_ckForm_of_ckLieSystem {κ₁ κ₂ : ℝ} {b₁ b₂ b₁₂ : ℝ → ℝ}
    {x : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t *ᵥ x t) t) :
    HasDerivAt (fun u ↦ Geometry.ckForm κ₁ κ₂ (x u)) 0 t := by
  have hx0 : HasDerivAt (fun u ↦ x u 0) ((ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t *ᵥ x t) 0) t :=
    (hasDerivAt_pi.mp hx) 0
  have hx1 : HasDerivAt (fun u ↦ x u 1) ((ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t *ᵥ x t) 1) t :=
    (hasDerivAt_pi.mp hx) 1
  have hx2 : HasDerivAt (fun u ↦ x u 2) ((ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t *ᵥ x t) 2) t :=
    (hasDerivAt_pi.mp hx) 2
  have hd0 := hx0.pow 2
  have hd1 := (hx1.pow 2).const_mul κ₁
  have hd2 := (hx2.pow 2).const_mul (κ₁ * κ₂)
  have hsum := (hd0.fun_add hd1).fun_add hd2
  have heq : (fun u ↦ Geometry.ckForm κ₁ κ₂ (x u)) =
      fun u ↦ x u 0 ^ 2 + κ₁ * x u 1 ^ 2 + κ₁ * κ₂ * x u 2 ^ 2 := by
    ext u; exact Geometry.ckForm_def κ₁ κ₂ (x u)
  rw [heq]
  convert hsum using 1
  simp [ckSystemMatrix_mulVec]
  ring

/-- Global conservation of `ckForm κ₁ κ₂ (x t)` along every differentiable solution of
`\eqref{sistema}` on `ℝ`. -/
theorem ckForm_const_of_ckLieSystem {κ₁ κ₂ : ℝ} {b₁ b₂ b₁₂ : ℝ → ℝ}
    {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t *ᵥ x t) t) (t₀ t : ℝ) :
    Geometry.ckForm κ₁ κ₂ (x t) = Geometry.ckForm κ₁ κ₂ (x t₀) :=
  isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun u _ ↦ (hasDerivAt_ckForm_of_ckLieSystem (hx u)).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ (hasDerivAt_ckForm_of_ckLieSystem (hx u)).deriv)
    (Set.mem_univ t) (Set.mem_univ t₀)

/-- Step 2 generator `M_{P₁} = -P₁` with opposite structure constants. -/
def ckGenMP1 (κ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := -Geometry.ckP1 κ₁

/-- Step 2 generator `M_{P₂} = -P₂` with opposite structure constants. -/
def ckGenMP2 (κ₁ κ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := -Geometry.ckP2 κ₁ κ₂

/-- Step 2 generator `M_{J₁₂} = -J₁₂` with opposite structure constants. -/
def ckGenMJ12 (κ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := -Geometry.ckJ12 κ₂

/-- Step 2: `{M_{P₁}, M_{P₂}, M_{J₁₂}}` spans `so_{κ₁,κ₂}(3)` with opposite commutation
relations `[M_{P₁}, M_{P₂}] = -κ₁ M_{J₁₂}`, `[M_{J₁₂}, M_{P₁}] = -M_{P₂}`, and
`[M_{J₁₂}, M_{P₂}] = κ₂ M_{P₁}`, and decomposes `A(t) = b₁(t) M_{P₁} + b₂(t) M_{P₂} +
b₁₂(t) M_{J₁₂} ∈ so_{κ₁,κ₂}(3)`. -/
theorem ckStep2_generators_and_decomposition (κ₁ κ₂ : ℝ) (b₁ b₂ b₁₂ : ℝ → ℝ) (t : ℝ) :
    ⁅ckGenMP1 κ₁, ckGenMP2 κ₁ κ₂⁆ = (-κ₁) • ckGenMJ12 κ₂ ∧
    ⁅ckGenMJ12 κ₂, ckGenMP1 κ₁⁆ = -ckGenMP2 κ₁ κ₂ ∧
    ⁅ckGenMJ12 κ₂, ckGenMP2 κ₁ κ₂⁆ = κ₂ • ckGenMP1 κ₁ ∧
    ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t =
      b₁ t • ckGenMP1 κ₁ + b₂ t • ckGenMP2 κ₁ κ₂ + b₁₂ t • ckGenMJ12 κ₂ ∧
    ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t ∈ Geometry.ckLieSubalgebra κ₁ κ₂ := by
  have hdecomp : ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t =
      b₁ t • ckGenMP1 κ₁ + b₂ t • ckGenMP2 κ₁ κ₂ + b₁₂ t • ckGenMJ12 κ₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ckSystemMatrix, ckGenMP1, ckGenMP2, ckGenMJ12]
  refine ⟨Geometry.bracket_neg_ckP1_neg_ckP2 κ₁ κ₂,
    Geometry.bracket_neg_ckJ12_neg_ckP1 κ₁ κ₂,
    Geometry.bracket_neg_ckJ12_neg_ckP2 κ₁ κ₂, hdecomp, ?_⟩
  rw [hdecomp]
  exact (Geometry.ckLieSubalgebra κ₁ κ₂).add_mem
    ((Geometry.ckLieSubalgebra κ₁ κ₂).add_mem
      ((Geometry.ckLieSubalgebra κ₁ κ₂).smul_mem _
        ((Geometry.ckLieSubalgebra κ₁ κ₂).neg_mem (Geometry.isCKSkewMatrix_ckP1 κ₁ κ₂)))
      ((Geometry.ckLieSubalgebra κ₁ κ₂).smul_mem _
        ((Geometry.ckLieSubalgebra κ₁ κ₂).neg_mem (Geometry.isCKSkewMatrix_ckP2 κ₁ κ₂))))
    ((Geometry.ckLieSubalgebra κ₁ κ₂).smul_mem _
      ((Geometry.ckLieSubalgebra κ₁ κ₂).neg_mem (Geometry.isCKSkewMatrix_ckJ12 κ₁ κ₂)))

/-- Step 3 flow `Φ_{P₁}(t, x)` associated with the vector field `P₁` (`\eqref{eq:1291}`). -/
noncomputable def ckFlowP1 (κ₁ t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Geometry.ckExpP1Matrix κ₁ (-t) *ᵥ x

/-- Step 3 flow `Φ_{P₂}(t, x)` associated with the vector field `P₂` (`\eqref{eq:1299}`). -/
noncomputable def ckFlowP2 (κ₁ κ₂ t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Geometry.ckExpP2Matrix κ₁ κ₂ (-t) *ᵥ x

/-- Step 3 flow `Φ_{J₁₂}(t, x)` associated with the vector field `J₁₂` (`\eqref{eq:1304}`). -/
noncomputable def ckFlowJ12 (κ₂ t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Geometry.ckExpJ12Matrix κ₂ (-t) *ᵥ x

/-- Explicit coordinate formulas for the three generator flows `\eqref{eq:1291}`–`\eqref{eq:1309}`
and preservation of the invariant `ckForm κ₁ κ₂` (`\eqref{eq:1400}`). -/
theorem ckStep3_flows_and_invariance (κ₁ κ₂ t : ℝ) (x : Fin 3 → ℝ) :
    ckFlowP1 κ₁ t x =
      ![x 0 * Geometry.ckCos κ₁ t + κ₁ * x 1 * Geometry.ckSin κ₁ t,
        x 1 * Geometry.ckCos κ₁ t - x 0 * Geometry.ckSin κ₁ t, x 2] ∧
    ckFlowP2 κ₁ κ₂ t x =
      ![x 0 * Geometry.ckCos (κ₁ * κ₂) t + κ₁ * κ₂ * x 2 * Geometry.ckSin (κ₁ * κ₂) t,
        x 1, x 2 * Geometry.ckCos (κ₁ * κ₂) t - x 0 * Geometry.ckSin (κ₁ * κ₂) t] ∧
    ckFlowJ12 κ₂ t x =
      ![x 0, x 1 * Geometry.ckCos κ₂ t + κ₂ * x 2 * Geometry.ckSin κ₂ t,
        x 2 * Geometry.ckCos κ₂ t - x 1 * Geometry.ckSin κ₂ t] ∧
    Geometry.ckForm κ₁ κ₂ (ckFlowP1 κ₁ t x) = Geometry.ckForm κ₁ κ₂ x ∧
    Geometry.ckForm κ₁ κ₂ (ckFlowP2 κ₁ κ₂ t x) = Geometry.ckForm κ₁ κ₂ x ∧
    Geometry.ckForm κ₁ κ₂ (ckFlowJ12 κ₂ t x) = Geometry.ckForm κ₁ κ₂ x := by
  refine ⟨?_, ?_, ?_,
    (Geometry.isCKOrthogonalMatrix_ckExpP1Matrix κ₁ κ₂ (-t)).ckForm_mulVec x,
    (Geometry.isCKOrthogonalMatrix_ckExpP2Matrix κ₁ κ₂ (-t)).ckForm_mulVec x,
    (Geometry.isCKOrthogonalMatrix_ckExpJ12Matrix κ₁ κ₂ (-t)).ckForm_mulVec x⟩
  · ext i; fin_cases i <;>
      simp [ckFlowP1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i; fin_cases i <;>
      simp [ckFlowP2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i; fin_cases i <;>
      simp [ckFlowJ12, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Each Step 3 flow integrates its generator ODE (`d/dt Φ_α(t, x) = M_α *ᵥ Φ_α(t, x)`). -/
theorem ckStep3_flows_hasDerivAt (κ₁ κ₂ t : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun u ↦ ckFlowP1 κ₁ u x) (ckGenMP1 κ₁ *ᵥ ckFlowP1 κ₁ t x) t ∧
    HasDerivAt (fun u ↦ ckFlowP2 κ₁ κ₂ u x) (ckGenMP2 κ₁ κ₂ *ᵥ ckFlowP2 κ₁ κ₂ t x) t ∧
    HasDerivAt (fun u ↦ ckFlowJ12 κ₂ u x) (ckGenMJ12 κ₂ *ᵥ ckFlowJ12 κ₂ t x) t := by
  have hp1 : (fun u ↦ ckFlowP1 κ₁ u x) = fun u ↦
      ![x 0 * Geometry.ckCos κ₁ u + κ₁ * x 1 * Geometry.ckSin κ₁ u,
        x 1 * Geometry.ckCos κ₁ u - x 0 * Geometry.ckSin κ₁ u, x 2] :=
    funext fun u ↦ (ckStep3_flows_and_invariance κ₁ κ₂ u x).1
  have hp2 : (fun u ↦ ckFlowP2 κ₁ κ₂ u x) = fun u ↦
      ![x 0 * Geometry.ckCos (κ₁ * κ₂) u + κ₁ * κ₂ * x 2 * Geometry.ckSin (κ₁ * κ₂) u,
        x 1, x 2 * Geometry.ckCos (κ₁ * κ₂) u - x 0 * Geometry.ckSin (κ₁ * κ₂) u] :=
    funext fun u ↦ (ckStep3_flows_and_invariance κ₁ κ₂ u x).2.1
  have hj12 : (fun u ↦ ckFlowJ12 κ₂ u x) = fun u ↦
      ![x 0, x 1 * Geometry.ckCos κ₂ u + κ₂ * x 2 * Geometry.ckSin κ₂ u,
        x 2 * Geometry.ckCos κ₂ u - x 1 * Geometry.ckSin κ₂ u] :=
    funext fun u ↦ (ckStep3_flows_and_invariance κ₁ κ₂ u x).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hp1, (ckStep3_flows_and_invariance κ₁ κ₂ t x).1]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    match i with
    | 0 =>
      have h := ((Geometry.hasDerivAt_ckCos κ₁ t).mul_const (x 0)).fun_add
        (((Geometry.hasDerivAt_ckSin κ₁ t).const_mul κ₁).mul_const (x 1))
      convert h using 1
      · ext u; simp; ring
      · simp [ckGenMP1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    | 1 =>
      have h := ((Geometry.hasDerivAt_ckCos κ₁ t).mul_const (x 1)).fun_sub
        ((Geometry.hasDerivAt_ckSin κ₁ t).mul_const (x 0))
      convert h using 1
      · ext u; simp; ring
      · simp [ckGenMP1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    | 2 =>
      refine (hasDerivAt_const t (x 2)).congr_deriv ?_
      simp [ckGenMP1, Matrix.mulVec, dotProduct]
  · rw [hp2, (ckStep3_flows_and_invariance κ₁ κ₂ t x).2.1]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    match i with
    | 0 =>
      have h := ((Geometry.hasDerivAt_ckCos (κ₁ * κ₂) t).mul_const (x 0)).fun_add
        (((Geometry.hasDerivAt_ckSin (κ₁ * κ₂) t).const_mul (κ₁ * κ₂)).mul_const (x 2))
      convert h using 1
      · ext u; simp; ring
      · simp [ckGenMP2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    | 1 =>
      refine (hasDerivAt_const t (x 1)).congr_deriv ?_
      simp [ckGenMP2, Matrix.mulVec, dotProduct]
    | 2 =>
      have h := ((Geometry.hasDerivAt_ckCos (κ₁ * κ₂) t).mul_const (x 2)).fun_sub
        ((Geometry.hasDerivAt_ckSin (κ₁ * κ₂) t).mul_const (x 0))
      convert h using 1
      · ext u; simp; ring
      · simp [ckGenMP2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · rw [hj12, (ckStep3_flows_and_invariance κ₁ κ₂ t x).2.2.1]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    match i with
    | 0 =>
      refine (hasDerivAt_const t (x 0)).congr_deriv ?_
      simp [ckGenMJ12, Matrix.mulVec, dotProduct]
    | 1 =>
      have h := ((Geometry.hasDerivAt_ckCos κ₂ t).mul_const (x 1)).fun_add
        (((Geometry.hasDerivAt_ckSin κ₂ t).const_mul κ₂).mul_const (x 2))
      convert h using 1
      · ext u; simp; ring
      · simp [ckGenMJ12, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    | 2 =>
      have h := ((Geometry.hasDerivAt_ckCos κ₂ t).mul_const (x 2)).fun_sub
        ((Geometry.hasDerivAt_ckSin κ₂ t).mul_const (x 1))
      convert h using 1
      · ext u; simp; ring
      · simp [ckGenMJ12, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Step 4 canonical coordinates of the second kind
`exp(lam₁ M_{P₁}) * exp(lam₂ M_{P₂}) * exp(lam₃ M_{J₁₂})` (`\eqref{eq:1356}`). -/
noncomputable def ckSecondKindProd (κ₁ κ₂ lam₁ lam₂ lam₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (lam₁ • ckGenMP1 κ₁) *
    NormedSpace.exp (lam₂ • ckGenMP2 κ₁ κ₂) *
    NormedSpace.exp (lam₃ • ckGenMJ12 κ₂)

/-- Factorization of `ckSecondKindProd` into explicit Cayley--Klein exponential matrices and exact
entries `(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)` (`\eqref{eq:1356}`). -/
theorem ckSecondKindProd_entries (κ₁ κ₂ lam₁ lam₂ lam₃ : ℝ) :
    ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ =
      Geometry.ckExpP1Matrix κ₁ (-lam₁) *
        Geometry.ckExpP2Matrix κ₁ κ₂ (-lam₂) *
        Geometry.ckExpJ12Matrix κ₂ (-lam₃) ∧
    ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ 0 0 =
      Geometry.ckCos κ₁ (-lam₁) * Geometry.ckCos (κ₁ * κ₂) (-lam₂) ∧
    ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ 1 0 =
      Geometry.ckSin κ₁ (-lam₁) * Geometry.ckCos (κ₁ * κ₂) (-lam₂) ∧
    ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ 2 0 =
      Geometry.ckSin (κ₁ * κ₂) (-lam₂) ∧
    ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ 2 1 =
      Geometry.ckCos (κ₁ * κ₂) (-lam₂) * Geometry.ckSin κ₂ (-lam₃) ∧
    ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ 2 2 =
      Geometry.ckCos (κ₁ * κ₂) (-lam₂) * Geometry.ckCos κ₂ (-lam₃) := by
  have hprod : ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ =
      Geometry.ckExpP1Matrix κ₁ (-lam₁) *
        Geometry.ckExpP2Matrix κ₁ κ₂ (-lam₂) *
        Geometry.ckExpJ12Matrix κ₂ (-lam₃) := by
    simp only [ckSecondKindProd, ckGenMP1, ckGenMP2, ckGenMJ12, smul_neg, ← neg_smul,
      Geometry.exp_smul_ckP1, Geometry.exp_smul_ckP2, Geometry.exp_smul_ckJ12]
  refine ⟨hprod, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hprod]
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Principal inverse `κ`-tangent `T_κ⁻¹(u)` (`\eqref{eq:1365}`, `\eqref{eq:1381}`). -/
noncomputable def ckAtan (κ u : ℝ) : ℝ :=
  if 0 < κ then Real.arctan (u * Real.sqrt κ) / Real.sqrt κ
  else if κ = 0 then u
  else Real.log ((1 + u * Real.sqrt (-κ)) / (1 - u * Real.sqrt (-κ))) / (2 * Real.sqrt (-κ))

/-- Principal inverse `κ`-sine `S_κ⁻¹(s)` (`\eqref{eq:1373}`). -/
noncomputable def ckAsin (κ s : ℝ) : ℝ :=
  if 0 < κ then Real.arcsin (s * Real.sqrt κ) / Real.sqrt κ
  else if κ = 0 then s
  else Real.log (s * Real.sqrt (-κ) + Real.sqrt (-s ^ 2 * κ + 1)) / Real.sqrt (-κ)

/-- Left inversion `ckAtan κ (ckTan κ t) = t` on the principal chart (`|t| √κ < π / 2` for `κ > 0`,
and all `t : ℝ` for `κ ≤ 0`). -/
theorem ckAtan_ckTan {κ t : ℝ} (ht : 0 < κ → |t| * Real.sqrt κ < Real.pi / 2) :
    ckAtan κ (Geometry.ckTan κ t) = t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have hrpos : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
    have hrne : Real.sqrt (-κ) ≠ 0 := hrpos.ne'
    simp only [ckAtan, hκ.not_gt, hκ.ne, ↓reduceIte, Geometry.ckTan_of_neg hκ,
      div_mul_cancel₀ _ hrne]
    set z := Real.sqrt (-κ) * t
    have hcosh : 0 < Real.cosh z := Real.cosh_pos z
    have hnum : 1 + Real.tanh z = Real.exp z / Real.cosh z := by
      rw [Real.tanh_eq_sinh_div_cosh, one_add_div hcosh.ne', Real.cosh_add_sinh]
    have hden : 1 - Real.tanh z = Real.exp (-z) / Real.cosh z := by
      rw [Real.tanh_eq_sinh_div_cosh, one_sub_div hcosh.ne', Real.cosh_sub_sinh]
    rw [hnum, hden, div_div_div_cancel_right₀ hcosh.ne', ← Real.exp_sub, sub_neg_eq_add,
      Real.log_exp]
    dsimp [z]
    field_simp [hrne]
    ring
  · simp [ckAtan]
  · have hrpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have hrne : Real.sqrt κ ≠ 0 := hrpos.ne'
    have habs : |t * Real.sqrt κ| < Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hrpos.le]
      exact ht hκ
    have hbd := abs_lt.mp habs
    simp only [ckAtan, hκ, ↓reduceIte, Geometry.ckTan_of_pos hκ, div_mul_cancel₀ _ hrne]
    rw [Real.arctan_tan (by linarith) (by linarith)]
    exact mul_div_cancel_left₀ t hrne

/-- Left inversion `ckAsin κ (ckSin κ t) = t` on the principal chart (`|t| √κ ≤ π / 2` for `κ > 0`,
and all `t : ℝ` for `κ ≤ 0`). -/
theorem ckAsin_ckSin {κ t : ℝ} (ht : 0 < κ → |t| * Real.sqrt κ ≤ Real.pi / 2) :
    ckAsin κ (Geometry.ckSin κ t) = t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have hrpos : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
    have hrne : Real.sqrt (-κ) ≠ 0 := hrpos.ne'
    have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt (neg_pos.mpr hκ).le
    simp only [ckAsin, hκ.not_gt, hκ.ne, ↓reduceIte, Geometry.ckSin_of_neg hκ,
      div_mul_cancel₀ _ hrne]
    set z := Real.sqrt (-κ) * t
    have hrad : -(Real.sinh z / Real.sqrt (-κ)) ^ 2 * κ + 1 = Real.cosh z ^ 2 := by
      rw [div_pow, hsq]
      have hch := Real.cosh_sq_sub_sinh_sq z
      field_simp [hκ.ne]
      linarith
    rw [hrad, Real.sqrt_sq (Real.cosh_pos z).le, Real.sinh_add_cosh, Real.log_exp]
    dsimp [z]
    exact mul_div_cancel_left₀ t hrne
  · simp [ckAsin]
  · have hrpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have hrne : Real.sqrt κ ≠ 0 := hrpos.ne'
    have habs : |t * Real.sqrt κ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hrpos.le]
      exact ht hκ
    have hbd := abs_le.mp habs
    simp only [ckAsin, hκ, ↓reduceIte, Geometry.ckSin_of_pos hκ, div_mul_cancel₀ _ hrne]
    rw [Real.arcsin_sin (by linarith) (by linarith)]
    exact mul_div_cancel_left₀ t hrne

/-- Explicit second-kind coordinate extraction `(lam₁, lam₂, lam₃)` from a group matrix `g`
(using the bottom-left entry `g 2 0`, corresponding to 1-indexed `g_{31}`). -/
noncomputable def ckSecondKindCoords (κ₁ κ₂ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) : ℝ × ℝ × ℝ :=
  (-ckAtan κ₁ (g 1 0 / g 0 0),
   -ckAsin (κ₁ * κ₂) (g 2 0),
   -ckAtan κ₂ (g 2 1 / g 2 2))

/-- Step 4 chart inversion and action decomposition (`\eqref{eq:1394}`):
on the principal second-kind neighborhood, `ckSecondKindCoords` inverts `ckSecondKindProd`, and
`ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ *ᵥ x = Φ_{P₁}(lam₁, Φ_{P₂}(lam₂, Φ_{J₁₂}(lam₃, x)))`. -/
theorem ckStep4_coords_and_action (κ₁ κ₂ lam₁ lam₂ lam₃ : ℝ) (x : Fin 3 → ℝ)
    (h1 : 0 < κ₁ → |lam₁| * Real.sqrt κ₁ < Real.pi / 2)
    (h2 : 0 < κ₁ * κ₂ → |lam₂| * Real.sqrt (κ₁ * κ₂) ≤ Real.pi / 2)
    (h3 : 0 < κ₂ → |lam₃| * Real.sqrt κ₂ < Real.pi / 2)
    (hc12 : Geometry.ckCos (κ₁ * κ₂) lam₂ ≠ 0) :
    ckSecondKindCoords κ₁ κ₂ (ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃) = (lam₁, lam₂, lam₃) ∧
    ckSecondKindProd κ₁ κ₂ lam₁ lam₂ lam₃ *ᵥ x =
      ckFlowP1 κ₁ lam₁ (ckFlowP2 κ₁ κ₂ lam₂ (ckFlowJ12 κ₂ lam₃ x)) := by
  obtain ⟨hprod, h00, h10, h20, h21, h22⟩ := ckSecondKindProd_entries κ₁ κ₂ lam₁ lam₂ lam₃
  have hc12_neg : Geometry.ckCos (κ₁ * κ₂) (-lam₂) ≠ 0 := by simpa using hc12
  refine ⟨?_, ?_⟩
  · have ha1 : ckAtan κ₁ (Geometry.ckSin κ₁ (-lam₁) / Geometry.ckCos κ₁ (-lam₁)) = -lam₁ := by
      rw [← Geometry.ckTan_def]
      exact ckAtan_ckTan (by simpa using h1)
    have ha2 : ckAsin (κ₁ * κ₂) (Geometry.ckSin (κ₁ * κ₂) (-lam₂)) = -lam₂ :=
      ckAsin_ckSin (by simpa using h2)
    have ha3 : ckAtan κ₂ (Geometry.ckSin κ₂ (-lam₃) / Geometry.ckCos κ₂ (-lam₃)) = -lam₃ := by
      rw [← Geometry.ckTan_def]
      exact ckAtan_ckTan (by simpa using h3)
    simp only [ckSecondKindCoords, h00, h10, h20, h21, h22,
      mul_div_mul_right _ _ hc12_neg, mul_div_mul_left _ _ hc12_neg, ha1, ha2, ha3, neg_neg]
  · rw [hprod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl

/-- Steps 5–7 (continuous reduction): if `Y'(t) = A(t) Y(t)` solves the automorphic matrix ODE
`\eqref{sistema_grupo}`, then `x(t) = Y(t) *ᵥ x₀` solves the Lie system `\eqref{sistema}`
on `ℝ³`. -/
theorem isCKLieSystemSol_of_automorphic {κ₁ κ₂ : ℝ} {b₁ b₂ b₁₂ : ℝ → ℝ}
    {Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hY : HasDerivAt Y (ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t * Y t) t) (x₀ : Fin 3 → ℝ) :
    HasDerivAt (fun u ↦ Y u *ᵥ x₀)
      (ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t *ᵥ (Y t *ᵥ x₀)) t := by
  let mulVecCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ x₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M x₀ }
  have hd : HasDerivAt (fun u ↦ Y u *ᵥ x₀)
      ((ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ t * Y t) *ᵥ x₀) t :=
    mulVecCLM.hasFDerivAt.comp_hasDerivAt t hY
  simpa [Matrix.mulVec_mulVec] using hd

private lemma exp_smul_mul_right_eq (X : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) :
    NormedSpace.exp (s • X) * X = X * NormedSpace.exp (s • X) :=
  (hasDerivAt_exp_smul_const X s).unique (hasDerivAt_exp_smul_const' X s)

/-- Exponential map sends every `I_{κ₁,κ₂}`-skew matrix `X ∈ so_{κ₁,κ₂}(3)` into the Cayley--Klein
orthogonal group `SO_{κ₁,κ₂}(3)`. -/
theorem expUnit_mem_ckOrthogonalSubgroup {κ₁ κ₂ : ℝ} {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ Geometry.ckLieSubalgebra κ₁ κ₂) :
    TauCeti.expUnit X ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂ := by
  rw [Geometry.mem_ckLieSubalgebra_iff, Geometry.isCKSkewMatrix_iff] at hX
  rw [Geometry.mem_ckOrthogonalSubgroup_iff, Geometry.isCKOrthogonalMatrix_iff,
    TauCeti.expUnit_coe]
  let transposeCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  let Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    (NormedSpace.exp (s • X))ᵀ * Geometry.ckMetricMatrix κ₁ κ₂ * NormedSpace.exp (s • X)
  have hΦ : ∀ s : ℝ, HasDerivAt Φ 0 s := by
    intro s
    have hE := hasDerivAt_exp_smul_const X s
    have hET : HasDerivAt (fun u ↦ (NormedSpace.exp (u • X))ᵀ)
        (NormedSpace.exp (s • X) * X)ᵀ s :=
      transposeCLM.hasFDerivAt.comp_hasDerivAt s hE
    have hmul := (hET.mul_const (Geometry.ckMetricMatrix κ₁ κ₂)).fun_mul hE
    have hcommT : Xᵀ * (NormedSpace.exp (s • X))ᵀ = (NormedSpace.exp (s • X))ᵀ * Xᵀ := by
      have ht := congr_arg Matrix.transpose (exp_smul_mul_right_eq X s)
      simpa only [Matrix.transpose_mul] using ht
    have hzero : (NormedSpace.exp (s • X) * X)ᵀ * Geometry.ckMetricMatrix κ₁ κ₂ *
        NormedSpace.exp (s • X) +
        (NormedSpace.exp (s • X))ᵀ * Geometry.ckMetricMatrix κ₁ κ₂ *
        (NormedSpace.exp (s • X) * X) = 0 := by
      calc
        (NormedSpace.exp (s • X) * X)ᵀ * Geometry.ckMetricMatrix κ₁ κ₂ *
            NormedSpace.exp (s • X) +
            (NormedSpace.exp (s • X))ᵀ * Geometry.ckMetricMatrix κ₁ κ₂ *
            (NormedSpace.exp (s • X) * X)
            = (Xᵀ * (NormedSpace.exp (s • X))ᵀ) * Geometry.ckMetricMatrix κ₁ κ₂ *
                NormedSpace.exp (s • X) +
                (NormedSpace.exp (s • X))ᵀ * Geometry.ckMetricMatrix κ₁ κ₂ *
                (X * NormedSpace.exp (s • X)) := by
              rw [Matrix.transpose_mul, exp_smul_mul_right_eq]
        _ = ((NormedSpace.exp (s • X))ᵀ * Xᵀ) * Geometry.ckMetricMatrix κ₁ κ₂ *
                NormedSpace.exp (s • X) +
                (NormedSpace.exp (s • X))ᵀ * Geometry.ckMetricMatrix κ₁ κ₂ *
                (X * NormedSpace.exp (s • X)) := by rw [hcommT]
        _ = (NormedSpace.exp (s • X))ᵀ *
              (Xᵀ * Geometry.ckMetricMatrix κ₁ κ₂ + Geometry.ckMetricMatrix κ₁ κ₂ * X) *
              NormedSpace.exp (s • X) := by noncomm_ring
        _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]
    exact hmul.congr_deriv hzero
  have hconst : Φ 1 = Φ 0 :=
    isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun u _ ↦ (hΦ u).differentiableAt.differentiableWithinAt) (fun u _ ↦ (hΦ u).deriv)
      (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ))
  have h0 : Φ 0 = Geometry.ckMetricMatrix κ₁ κ₂ := by
    dsimp only [Φ]
    rw [zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, one_mul, mul_one]
  calc
    (NormedSpace.exp X)ᵀ * Geometry.ckMetricMatrix κ₁ κ₂ * NormedSpace.exp X
        = Φ 1 := by dsimp only [Φ]; rw [one_smul]
    _ = Φ 0 := hconst
    _ = Geometry.ckMetricMatrix κ₁ κ₂ := h0

/-- Generic invariant-preservation theorem for any right-incremental Lie-group action rollout
whose increments `Ω (t₀ + m * h) h` lie in `so_{κ₁,κ₂}(3)`. -/
theorem ckLieGroupRollout_invariant {κ₁ κ₂ : ℝ} {Ω : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {t₀ h : ℝ} (hΩ : ∀ m : ℕ, Ω (t₀ + m * h) h ∈ Geometry.ckLieSubalgebra κ₁ κ₂)
    (x₀ : Fin 3 → ℝ) (k : ℕ) :
    NumericalAnalysis.lieGroupExpRollout Ω t₀ h 1 k ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂ ∧
    Geometry.ckForm κ₁ κ₂
        (NumericalAnalysis.lieGroupActionRollout Ω t₀ h (· • ·) x₀ k) =
      Geometry.ckForm κ₁ κ₂ x₀ := by
  have hmem : ∀ n : ℕ,
      NumericalAnalysis.lieGroupExpRollout Ω t₀ h 1 n ∈ Geometry.ckOrthogonalSubgroup κ₁ κ₂ := by
    intro n
    induction n with
    | zero => exact (Geometry.ckOrthogonalSubgroup κ₁ κ₂).one_mem
    | succ m ih =>
      rw [NumericalAnalysis.lieGroupExpRollout_succ]
      exact (Geometry.ckOrthogonalSubgroup κ₁ κ₂).mul_mem
        (expUnit_mem_ckOrthogonalSubgroup (hΩ m)) ih
  refine ⟨hmem k, ?_⟩
  rw [NumericalAnalysis.lieGroupActionRollout_eq_smul Ω t₀ h x₀ k]
  exact (Geometry.mem_ckOrthogonalSubgroup_iff.mp (hmem k)).ckForm_mulVec x₀

/-- Steps 5–7 (discrete geometric preservation): for any coefficient functions `b₁, b₂, b₁₂` and
any step size `h`, every iterate `x_k` (`k : ℕ`) produced by **Magnus 2**, **Magnus 4** (when `A`
is `C²`), or **classical RKMK4** (`j = 3`) preserves the exact Cayley--Klein quadratic invariant
`I(x_k) = I(x₀)`. -/
theorem ckGeometricIntegrators_preserve_ckForm (κ₁ κ₂ : ℝ) (b₁ b₂ b₁₂ : ℝ → ℝ)
    {A' A'' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA' : ∀ s : ℝ, HasDerivAt (ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂) (A' s) s)
    (hA'' : ∀ s : ℝ, HasDerivAt A' (A'' s) s)
    (t₀ h : ℝ) (x₀ : Fin 3 → ℝ) (k : ℕ) :
    let A := ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂
    Geometry.ckForm κ₁ κ₂
        (NumericalAnalysis.lieGroupActionRollout (NumericalAnalysis.magnus2Gen A) t₀ h
          (· • ·) x₀ k) =
      Geometry.ckForm κ₁ κ₂ x₀ ∧
    Geometry.ckForm κ₁ κ₂
        (NumericalAnalysis.lieGroupActionRollout (NumericalAnalysis.magnus4Gen A A' A'') t₀ h
          (· • ·) x₀ k) =
      Geometry.ckForm κ₁ κ₂ x₀ ∧
    Geometry.ckForm κ₁ κ₂
        (NumericalAnalysis.lieGroupActionRollout
          (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 A) t₀ h (· • ·) x₀ k) =
      Geometry.ckForm κ₁ κ₂ x₀ := by
  intro A
  have hA : ∀ s : ℝ, A s ∈ Geometry.ckLieSubalgebra κ₁ κ₂ :=
    fun s ↦ (ckStep2_generators_and_decomposition κ₁ κ₂ b₁ b₂ b₁₂ s).2.2.2.2
  have hclosed : IsClosed (Geometry.ckLieSubalgebra κ₁ κ₂ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    have hcont : Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        Mᵀ * Geometry.ckMetricMatrix κ₁ κ₂ + Geometry.ckMetricMatrix κ₁ κ₂ * M :=
      (Continuous.matrix_mul continuous_id.matrix_transpose continuous_const).add
        (Continuous.matrix_mul continuous_const continuous_id)
    exact (isClosed_singleton (x := (0 : Matrix (Fin 3) (Fin 3) ℝ))).preimage hcont
  refine ⟨?_, ?_, ?_⟩
  · exact (ckLieGroupRollout_invariant
      (fun m ↦ NumericalAnalysis.magnus2Gen_mem (Geometry.ckLieSubalgebra κ₁ κ₂) (hA _))
      x₀ k).2
  · exact (ckLieGroupRollout_invariant
      (fun m ↦ NumericalAnalysis.magnus4Gen_mem_of_isClosed (Geometry.ckLieSubalgebra κ₁ κ₂)
        hclosed hA hA' (t₀ + m * h) h (hA'' _))
      x₀ k).2
  · exact (ckLieGroupRollout_invariant
      (fun m ↦ NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc_mem
        (Geometry.ckLieSubalgebra κ₁ κ₂) 3 hA (t₀ + m * h) h)
      x₀ k).2

end LieSystemReduction

/-! ### 3. Particular Benchmark Example `(κ₁, κ₂) = (4/5, -1/2)` on `[3, 4]` (§5.2) -/

section ParticularExample

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Curvature parameter `κ₁ = 0.8 = 4 / 5` of Section 5.2. -/
noncomputable def exampleKappa1 : ℝ := 4 / 5

/-- Signature parameter `κ₂ = -0.5 = -1 / 2` of Section 5.2. -/
noncomputable def exampleKappa2 : ℝ := -1 / 2

/-- Time-dependent coefficient `b₁(t) = t²` of Section 5.2. -/
def exampleB1 (t : ℝ) : ℝ := t ^ 2

/-- Time-dependent coefficient `b₂(t) = sin t` of Section 5.2. -/
noncomputable def exampleB2 (t : ℝ) : ℝ := Real.sin t

/-- Time-dependent coefficient `b₁₂(t) = log(t + 1)` of Section 5.2. -/
noncomputable def exampleB12 (t : ℝ) : ℝ := Real.log (t + 1)

/-- Initial condition `x₀ = (1, 1, 1)` of Section 5.2. -/
def exampleX0 : Fin 3 → ℝ := ![1, 1, 1]

/-- Automorphic Lie-algebra matrix `A(t)` for the benchmark problem of Section 5.2. -/
noncomputable def exampleA (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ckSystemMatrix exampleKappa1 exampleKappa2 exampleB1 exampleB2 exampleB12 t

/-- First derivative `A'(t)` of `exampleA` on `(-1, ∞)`. -/
noncomputable def exampleA' (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ckSystemMatrix exampleKappa1 exampleKappa2
    (fun s ↦ 2 * s) Real.cos (fun s ↦ (s + 1)⁻¹) t

/-- Second derivative `A''(t)` of `exampleA` on `(-1, ∞)`. -/
noncomputable def exampleA'' (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ckSystemMatrix exampleKappa1 exampleKappa2
    (fun _ ↦ 2) (fun s ↦ -Real.sin s) (fun s ↦ -((s + 1)⁻¹ ^ 2)) t

/-- Third derivative `A'''(t)` of `exampleA` on `(-1, ∞)`. -/
noncomputable def exampleA''' (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ckSystemMatrix exampleKappa1 exampleKappa2
    (fun _ ↦ 0) (fun s ↦ -Real.cos s) (fun s ↦ 2 * (s + 1)⁻¹ ^ 3) t

/-- Fourth derivative `A''''(t)` of `exampleA` on `(-1, ∞)`. -/
noncomputable def exampleA'''' (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ckSystemMatrix exampleKappa1 exampleKappa2
    (fun _ ↦ 0) Real.sin (fun s ↦ -6 * (s + 1)⁻¹ ^ 4) t

private noncomputable def exampleA5 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ckSystemMatrix exampleKappa1 exampleKappa2
    (fun _ ↦ 0) Real.cos (fun s ↦ 24 * (s + 1)⁻¹ ^ 5) t

/-- Initial invariant value `I(1, 1, 1) = 1.4 = 7 / 5` and anti-de Sitter classification
`AdS^{1+1}` for `(κ₁, κ₂) = (4 / 5, -1 / 2)`. -/
theorem example_initial_invariant_and_regime :
    Geometry.ckForm exampleKappa1 exampleKappa2 exampleX0 = 7 / 5 ∧
    classifyCKRegime exampleKappa1 exampleKappa2 = .antiDeSitter := by
  refine ⟨?_, ?_⟩
  · rw [Geometry.ckForm_def]
    simp only [exampleKappa1, exampleKappa2, exampleX0, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · simp only [classifyCKRegime, exampleKappa1, exampleKappa2]
    norm_num

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `exampleA` on the integration interval `[3, 4]`. -/
theorem contDiffOn_exampleA_Icc : ContDiffOn ℝ ⊤ exampleA (Icc (3 : ℝ) 4) := by
  have h1 : ContDiffOn ℝ ⊤ exampleB1 (Icc (3 : ℝ) 4) := contDiffOn_id.pow 2
  have h2 : ContDiffOn ℝ ⊤ exampleB2 (Icc (3 : ℝ) 4) := contDiffOn_id.sin
  have h12 : ContDiffOn ℝ ⊤ exampleB12 (Icc (3 : ℝ) 4) :=
    (contDiffOn_id.add contDiffOn_const).log fun t ht ↦ by
      have ht3 : (3 : ℝ) ≤ t := ht.1
      dsimp only [id_eq]
      linarith
  have heq : exampleA = fun t ↦
      exampleB1 t • ckGenMP1 exampleKappa1 +
        exampleB2 t • ckGenMP2 exampleKappa1 exampleKappa2 +
        exampleB12 t • ckGenMJ12 exampleKappa2 :=
    funext fun t ↦ (ckStep2_generators_and_decomposition exampleKappa1 exampleKappa2
      exampleB1 exampleB2 exampleB12 t).2.2.2.1
  rw [heq]
  exact ((h1.smul_const (ckGenMP1 exampleKappa1)).add
    (h2.smul_const (ckGenMP2 exampleKappa1 exampleKappa2))).add
    (h12.smul_const (ckGenMJ12 exampleKappa2))

private lemma hasDerivAt_ckSystemMatrix_of_coeffs {κ₁ κ₂ : ℝ}
    {b₁ b₂ b₁₂ b₁' b₂' b₁₂' : ℝ → ℝ} {t : ℝ}
    (hb₁ : HasDerivAt b₁ (b₁' t) t) (hb₂ : HasDerivAt b₂ (b₂' t) t)
    (hb₁₂ : HasDerivAt b₁₂ (b₁₂' t) t) :
    HasDerivAt (ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂)
      (ckSystemMatrix κ₁ κ₂ b₁' b₂' b₁₂' t) t := by
  have heq : ckSystemMatrix κ₁ κ₂ b₁ b₂ b₁₂ = fun s ↦
      b₁ s • ckGenMP1 κ₁ + b₂ s • ckGenMP2 κ₁ κ₂ + b₁₂ s • ckGenMJ12 κ₂ :=
    funext fun s ↦ (ckStep2_generators_and_decomposition κ₁ κ₂ b₁ b₂ b₁₂ s).2.2.2.1
  rw [heq, (ckStep2_generators_and_decomposition κ₁ κ₂ b₁' b₂' b₁₂' t).2.2.2.1]
  exact ((hb₁.smul_const (ckGenMP1 κ₁)).fun_add
    (hb₂.smul_const (ckGenMP2 κ₁ κ₂))).fun_add
    (hb₁₂.smul_const (ckGenMJ12 κ₂))

/-- Exact first through fourth derivatives of `exampleA` for all `t ∈ Ioi (-1 : ℝ)` (in
particular on `[3, 4]`). -/
theorem hasDerivAt_exampleA_chain {t : ℝ} (ht : -1 < t) :
    HasDerivAt exampleA (exampleA' t) t ∧
    HasDerivAt exampleA' (exampleA'' t) t ∧
    HasDerivAt exampleA'' (exampleA''' t) t ∧
    HasDerivAt exampleA''' (exampleA'''' t) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  have hinv : HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-((t + 1)⁻¹ ^ 2)) t := by
    convert hlin.inv ht1 using 1
    field_simp [ht1]
  have hinv2 : HasDerivAt (fun s : ℝ ↦ -((s + 1)⁻¹ ^ 2)) (2 * (t + 1)⁻¹ ^ 3) t := by
    convert (hinv.pow 2).neg using 1
    ring
  have hinv3 : HasDerivAt (fun s : ℝ ↦ 2 * (s + 1)⁻¹ ^ 3) (-6 * (t + 1)⁻¹ ^ 4) t := by
    convert ((hinv.pow 3).const_mul (2 : ℝ)) using 1
    ring
  have hb1 : HasDerivAt exampleB1 (2 * t) t := by
    have hpow := hasDerivAt_pow 2 t
    norm_num at hpow
    exact hpow
  have hb12 : HasDerivAt exampleB12 (t + 1)⁻¹ t := by
    convert hlin.log ht1 using 1
    · ext y; simp [exampleB12]
    · ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_ckSystemMatrix_of_coeffs hb1 (Real.hasDerivAt_sin t) hb12
  · refine hasDerivAt_ckSystemMatrix_of_coeffs ?_ (Real.hasDerivAt_cos t) hinv
    · simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  · refine hasDerivAt_ckSystemMatrix_of_coeffs (hasDerivAt_const t (2 : ℝ)) ?_ hinv2
    · convert (Real.hasDerivAt_sin t).neg using 1
  · refine hasDerivAt_ckSystemMatrix_of_coeffs (hasDerivAt_const t (0 : ℝ)) ?_ hinv3
    · convert (Real.hasDerivAt_cos t).neg using 1; ring

private lemma hasDerivAt_exampleA'''' {t : ℝ} (ht : -1 < t) :
    HasDerivAt exampleA'''' (exampleA5 t) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  have hinv : HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-((t + 1)⁻¹ ^ 2)) t := by
    convert hlin.inv ht1 using 1
    field_simp [ht1]
  have hinv4 : HasDerivAt (fun s : ℝ ↦ -6 * (s + 1)⁻¹ ^ 4) (24 * (t + 1)⁻¹ ^ 5) t := by
    convert ((hinv.pow 4).const_mul (-6 : ℝ)) using 1
    ring
  exact hasDerivAt_ckSystemMatrix_of_coeffs (hasDerivAt_const t (0 : ℝ))
    (Real.hasDerivAt_sin t) hinv4

/-- Exact discrete invariant preservation `I(x_k) = 7 / 5` (`1.4`) at every step `k : ℕ` (and in
particular for step size `h = 0.1` across `k = 0, …, 10` on `[3, 4]`) for **Magnus 2**,
**Magnus 4**, and **classical RKMK4**. -/
theorem example_discrete_invariant_preservation (h : ℝ) (k : ℕ) :
    Geometry.ckForm exampleKappa1 exampleKappa2
        (NumericalAnalysis.lieGroupActionRollout (NumericalAnalysis.magnus2Gen exampleA) 3 h
          (· • ·) exampleX0 k) = 7 / 5 ∧
    Geometry.ckForm exampleKappa1 exampleKappa2
        (NumericalAnalysis.lieGroupActionRollout
          (NumericalAnalysis.magnus4Gen exampleA exampleA' exampleA'') 3 h
          (· • ·) exampleX0 k) = 7 / 5 ∧
    Geometry.ckForm exampleKappa1 exampleKappa2
        (NumericalAnalysis.lieGroupActionRollout
          (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 exampleA) 3 h
          (· • ·) exampleX0 k) = 7 / 5 := by
  have hA : ∀ s : ℝ, exampleA s ∈ Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2 :=
    fun s ↦ (ckStep2_generators_and_decomposition exampleKappa1 exampleKappa2
      exampleB1 exampleB2 exampleB12 s).2.2.2.2
  have hA' : ∀ s : ℝ, exampleA' s ∈ Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2 :=
    fun s ↦ (ckStep2_generators_and_decomposition exampleKappa1 exampleKappa2
      (fun u ↦ 2 * u) Real.cos (fun u ↦ (u + 1)⁻¹) s).2.2.2.2
  have hA'' : ∀ s : ℝ, exampleA'' s ∈ Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2 :=
    fun s ↦ (ckStep2_generators_and_decomposition exampleKappa1 exampleKappa2
      (fun _ ↦ 2) (fun u ↦ -Real.sin u) (fun u ↦ -((u + 1)⁻¹ ^ 2)) s).2.2.2.2
  have h0 := example_initial_invariant_and_regime.1
  have hm2 : ∀ m : ℕ, NumericalAnalysis.magnus2Gen exampleA (3 + m * h) h ∈
      Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2 :=
    fun m ↦ NumericalAnalysis.magnus2Gen_mem _ (hA _)
  have hm4 : ∀ m : ℕ, NumericalAnalysis.magnus4Gen exampleA exampleA' exampleA'' (3 + m * h) h ∈
      Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2 := by
    intro m
    set t₂ := (3 + m * h) + h / 2
    rw [NumericalAnalysis.magnus4Gen_def]
    exact (Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2).sub_mem
      ((Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2).add_mem
        ((Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2).smul_mem _ (hA t₂))
        ((Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2).smul_mem _ (hA'' t₂)))
      ((Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2).smul_mem _
        ((Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2).lie_mem (hA t₂) (hA' t₂)))
  have hrk : ∀ m : ℕ, NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 exampleA
      (3 + m * h) h ∈ Geometry.ckLieSubalgebra exampleKappa1 exampleKappa2 :=
    fun m ↦ NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc_mem _ 3 hA (3 + m * h) h
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0]; exact (ckLieGroupRollout_invariant hm2 exampleX0 k).2
  · rw [← h0]; exact (ckLieGroupRollout_invariant hm4 exampleX0 k).2
  · rw [← h0]; exact (ckLieGroupRollout_invariant hrk exampleX0 k).2

private lemma lieGroupActionRollout_coe_mulVec
    (Ω : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t₀ h : ℝ) (x₀ : Fin 3 → ℝ) (k : ℕ) :
    NumericalAnalysis.lieGroupActionRollout Ω t₀ h (· • ·) x₀ k =
      ((NumericalAnalysis.lieGroupExpRollout Ω t₀ h 1 k :
        Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x₀ :=
  NumericalAnalysis.lieGroupActionRollout_eq_smul Ω t₀ h x₀ k

private lemma magnus4Rollout_eq_expRollout_coe (h : ℝ) (k : ℕ) :
    ((NumericalAnalysis.lieGroupExpRollout
        (NumericalAnalysis.magnus4Gen exampleA exampleA' exampleA'') 3 h 1 k :
        Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      NumericalAnalysis.magnus4Rollout (fun u ↦ exampleA (3 + u))
        (fun u ↦ exampleA' (3 + u)) (fun u ↦ exampleA'' (3 + u)) 0 h 1 k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [NumericalAnalysis.lieGroupExpRollout_succ, Matrix.GeneralLinearGroup.coe_mul,
      TauCeti.expUnit_coe, ih, NumericalAnalysis.magnus4Rollout_succ,
      NumericalAnalysis.magnus4Step_apply]
    congr 2
    simp only [NumericalAnalysis.magnus4Gen_def]
    have ht : 3 + (m : ℝ) * h + h / 2 = 3 + (0 + (m : ℝ) * h + h / 2) := by ring
    rw [ht]

private lemma rkmkStagesF_shift (t h : ℝ) (i : Fin 4) :
    NumericalAnalysis.classicalRK4Tableau.rkmkStagesF 3 exampleA (3 + t) h i =
      NumericalAnalysis.classicalRK4Tableau.rkmkStagesF 3 (fun u ↦ exampleA (3 + u)) t h i := by
  obtain ⟨idx, hi⟩ := i
  induction idx using Nat.strongRecOn generalizing t h with
  | ind n ih =>
    rw [ButcherTableau.rkmkStagesF_apply, ButcherTableau.rkmkStagesF_apply]
    have hsum : ∑ l : Fin 4, (if l.1 < n then
          NumericalAnalysis.classicalRK4Tableau.matrix ⟨n, hi⟩ l •
            NumericalAnalysis.classicalRK4Tableau.rkmkStagesF 3 exampleA (3 + t) h l
        else 0) =
        ∑ l : Fin 4, (if l.1 < n then
          NumericalAnalysis.classicalRK4Tableau.matrix ⟨n, hi⟩ l •
            NumericalAnalysis.classicalRK4Tableau.rkmkStagesF 3
              (fun u ↦ exampleA (3 + u)) t h l
        else 0) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hlt
      · rw [ih l.1 hlt t h l.2]
      · rfl
    have ht : 3 + t + h * NumericalAnalysis.classicalRK4Tableau.nodes ⟨n, hi⟩ =
        3 + (t + h * NumericalAnalysis.classicalRK4Tableau.nodes ⟨n, hi⟩) := by ring
    rw [hsum, ht]

private lemma rkmkRollout_eq_expRollout_coe (h : ℝ) (k : ℕ) :
    ((NumericalAnalysis.lieGroupExpRollout
        (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 exampleA) 3 h 1 k :
        Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      NumericalAnalysis.classicalRK4Tableau.rkmkExplicitRollout 3
        (fun u ↦ exampleA (3 + u)) 0 h 1 k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [NumericalAnalysis.lieGroupExpRollout_succ, Matrix.GeneralLinearGroup.coe_mul,
      TauCeti.expUnit_coe, ih, ButcherTableau.rkmkExplicitRollout_succ,
      ButcherTableau.rkmkExplicitStep_apply]
    congr 2
    simp only [ButcherTableau.rkmkExplicitInc_def]
    congr 2
    ext i
    have ht : 3 + (m : ℝ) * h = 3 + (0 + (m : ℝ) * h) := by ring
    rw [ht, rkmkStagesF_shift]

/-- **Global $O(h^4)$ Convergence on $[3, 4]$ (§5.2)**: for the benchmark problem on $[3, 4]$
(`k * h ≤ 1`), both **Magnus 4** and **classical RKMK4** (`j = 3`) converge to the exact solution
`x_exact(3 + k h) = dysonSeries (fun u ↦ exampleA (3 + u)) (k h) *ᵥ x₀` at rate $O(h^4)$. -/
theorem example_global_order_four_convergence :
    ∃ (C : ℝ) (h₀ : ℝ), 0 < C ∧ 0 < h₀ ∧
      ∀ {h : ℝ}, h ∈ Ioc 0 h₀ → ∀ {k : ℕ}, (k : ℝ) * h ≤ 1 →
        ‖NumericalAnalysis.lieGroupActionRollout
              (NumericalAnalysis.magnus4Gen exampleA exampleA' exampleA'') 3 h
              (· • ·) exampleX0 k -
            LieGroup.dysonSeries (fun u ↦ exampleA (3 + u)) ((k : ℝ) * h) *ᵥ exampleX0‖ ≤
          C * h ^ 4 ∧
        ‖NumericalAnalysis.lieGroupActionRollout
              (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 exampleA) 3 h
              (· • ·) exampleX0 k -
            LieGroup.dysonSeries (fun u ↦ exampleA (3 + u)) ((k : ℝ) * h) *ᵥ exampleX0‖ ≤
          C * h ^ 4 := by
  let A0 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦ exampleA (3 + u)
  let A1 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦ exampleA' (3 + u)
  let A2 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦ exampleA'' (3 + u)
  let A3 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦ exampleA''' (3 + u)
  let A4 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦ exampleA'''' (3 + u)
  have hshift : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ 3 + s) 1 u :=
    fun u ↦ by simpa using (hasDerivAt_id u).const_add (3 : ℝ)
  have hd0 : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A0 (A1 u) (Icc (0 : ℝ) 1) u := by
    intro u hu
    obtain ⟨h, _, _, _⟩ := hasDerivAt_exampleA_chain (t := 3 + u) (by linarith [hu.1])
    exact ((h.scomp u (hshift u)).congr_deriv (one_smul _ _)).hasDerivWithinAt
  have hd1 : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A1 (A2 u) (Icc (0 : ℝ) 1) u := by
    intro u hu
    obtain ⟨_, h, _, _⟩ := hasDerivAt_exampleA_chain (t := 3 + u) (by linarith [hu.1])
    exact ((h.scomp u (hshift u)).congr_deriv (one_smul _ _)).hasDerivWithinAt
  have hd2 : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A2 (A3 u) (Icc (0 : ℝ) 1) u := by
    intro u hu
    obtain ⟨_, _, h, _⟩ := hasDerivAt_exampleA_chain (t := 3 + u) (by linarith [hu.1])
    exact ((h.scomp u (hshift u)).congr_deriv (one_smul _ _)).hasDerivWithinAt
  have hd3 : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A3 (A4 u) (Icc (0 : ℝ) 1) u := by
    intro u hu
    obtain ⟨_, _, _, h⟩ := hasDerivAt_exampleA_chain (t := 3 + u) (by linarith [hu.1])
    exact ((h.scomp u (hshift u)).congr_deriv (one_smul _ _)).hasDerivWithinAt
  have hc0 : ContinuousOn A0 (Icc (0 : ℝ) 1) :=
    fun u hu ↦ (hd0 u hu).continuousWithinAt
  have hc1 : ContinuousOn A1 (Icc (0 : ℝ) 1) :=
    fun u hu ↦ (hd1 u hu).continuousWithinAt
  have hc2 : ContinuousOn A2 (Icc (0 : ℝ) 1) :=
    fun u hu ↦ (hd2 u hu).continuousWithinAt
  have hc3 : ContinuousOn A3 (Icc (0 : ℝ) 1) :=
    fun u hu ↦ (hd3 u hu).continuousWithinAt
  have hc4 : ContinuousOn A4 (Icc (0 : ℝ) 1) := by
    intro u hu
    have h4 := hasDerivAt_exampleA'''' (t := 3 + u) (by linarith [hu.1])
    exact (h4.scomp u (hshift u)).continuousAt.continuousWithinAt
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  obtain ⟨B3, hB3⟩ := isCompact_Icc.exists_bound_of_continuousOn hc3
  obtain ⟨B4, hB4⟩ := isCompact_Icc.exists_bound_of_continuousOn hc4
  let M0 := max B0 0
  let M1 := max B1 0
  let M2 := max B2 0
  let M3 := max B3 0
  let M4 := max B4 0
  have hM0 : ∀ u ∈ Icc (0 : ℝ) 1, ‖A0 u‖ ≤ M0 := fun u hu ↦ (hB0 u hu).trans (le_max_left _ _)
  have hM1 : ∀ u ∈ Icc (0 : ℝ) 1, ‖A1 u‖ ≤ M1 := fun u hu ↦ (hB1 u hu).trans (le_max_left _ _)
  have hM2 : ∀ u ∈ Icc (0 : ℝ) 1, ‖A2 u‖ ≤ M2 := fun u hu ↦ (hB2 u hu).trans (le_max_left _ _)
  have hM3 : ∀ u ∈ Icc (0 : ℝ) 1, ‖A3 u‖ ≤ M3 := fun u hu ↦ (hB3 u hu).trans (le_max_left _ _)
  have hM4 : ∀ u ∈ Icc (0 : ℝ) 1, ‖A4 u‖ ≤ M4 := fun u hu ↦ (hB4 u hu).trans (le_max_left _ _)
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hM1_nn : 0 ≤ M1 := le_max_right _ _
  have hM2_nn : 0 ≤ M2 := le_max_right _ _
  have hM3_nn : 0 ≤ M3 := le_max_right _ _
  have hM4_nn : 0 ≤ M4 := le_max_right _ _
  let K_tail := M4 / 1920 + M0 * M3 / 24 + M1 * M2 / 8 + 7 / 90 * M0 ^ 2 * M2 +
    5 / 24 * M0 * M1 ^ 2 + 7 / 60 * M0 ^ 3 * M1 + 35 / 4 * M0 ^ 5
  let C_rk := Real.exp 1 *
    (ButcherTableau.rkmkOrderFourIncConst 1 1 M0 M1 M2 M3 M4 + K_tail)
  let E_max := Real.exp (1 * max (M0 + 1) (2 * M0))
  let C_tot := (‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * E_max * C_rk * 1 + 1) * (‖exampleX0‖ + 1)
  let D1 := 1 + 2 * M0 + M2 / 24 + M0 * M1 / 6
  let D2 := 6 * M0 + 1
  let h₀ := min (1 / (2 * D1)) (1 / (4 * D2))
  have hD1_pos : 0 < D1 := by dsimp [D1]; positivity
  have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
  have hK_nn : 0 ≤ K_tail := by dsimp [K_tail]; positivity
  have hinc_nn : 0 ≤ ButcherTableau.rkmkOrderFourIncConst 1 1 M0 M1 M2 M3 M4 :=
    ButcherTableau.rkmkOrderFourIncConst_nonneg
      zero_le_one zero_le_one hM0_nn hM1_nn hM2_nn hM3_nn hM4_nn
  have hCrk_nn : 0 ≤ C_rk := by dsimp [C_rk]; positivity
  have hC_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  have hh₀_pos : 0 < h₀ := lt_min (by positivity) (by positivity)
  refine ⟨C_tot, h₀, hC_pos, hh₀_pos, fun {h} hh {k} hk ↦ ?_⟩
  have hb_mag : h * D1 < 1 := by
    have hle : h ≤ 1 / (2 * D1) := hh.2.trans (min_le_left _ _)
    calc
      h * D1 ≤ (1 / (2 * D1)) * D1 := mul_le_mul_of_nonneg_right hle hD1_pos.le
      _ = 1 / 2 := by field_simp [hD1_pos.ne']
      _ < 1 := by norm_num
  have hb_rk : h * (6 * M0) < 1 / 2 := by
    have hle : h ≤ 1 / (4 * D2) := hh.2.trans (min_le_right _ _)
    calc
      h * (6 * M0) ≤ h * D2 := mul_le_mul_of_nonneg_left (by dsimp [D2]; linarith) hh.1.le
      _ ≤ (1 / (4 * D2)) * D2 := mul_le_mul_of_nonneg_right hle hD2_pos.le
      _ = 1 / 4 := by field_simp [hD2_pos.ne']
      _ < 1 / 2 := by norm_num
  have hmag_mat := NumericalAnalysis.norm_magnus4Rollout_sub_dysonSeries_le
    hh.1.le hc0 hd0 hd1 hd2 hd3 hM0 hM1 hM2 hM3 hM4 hb_mag hk
  have hrk_mat := NumericalAnalysis.norm_rkmkExplicitRollout_classicalRK4_sub_dysonSeries_le
    hh.1.le hc0 hd0 hd1 hd2 hd3 hM0 hM1 hM2 hM3 hM4 hb_rk hk
  have hexp_mag : Real.exp (1 * (M0 + 1)) ≤ E_max :=
    Real.exp_le_exp.mpr (by linarith [le_max_left (M0 + 1) (2 * M0)])
  have hexp_rk : Real.exp (1 * (2 * M0)) ≤ E_max :=
    Real.exp_le_exp.mpr (by linarith [le_max_right (M0 + 1) (2 * M0)])
  have hCrk_ge : Real.exp 1 * K_tail ≤ C_rk := by
    dsimp [C_rk]; nlinarith [Real.exp_pos 1]
  refine ⟨?_, ?_⟩
  · rw [lieGroupActionRollout_coe_mulVec, magnus4Rollout_eq_expRollout_coe, ← Matrix.sub_mulVec]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    have hC1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * Real.exp (1 * (M0 + 1)) *
        (Real.exp 1 * K_tail) * 1 ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * E_max * C_rk * 1 + 1 := by
      have hs1 := mul_le_mul_of_nonneg_left hexp_mag (norm_nonneg (1 : Matrix (Fin 3) (Fin 3) ℝ))
      have hs2 := mul_le_mul hs1 hCrk_ge (by positivity) (by positivity)
      linarith
    have hC2 : (‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * Real.exp (1 * (M0 + 1)) *
        (Real.exp 1 * K_tail) * 1) * ‖exampleX0‖ ≤ C_tot := by
      dsimp [C_tot]
      exact mul_le_mul hC1 (by linarith) (norm_nonneg _) (by positivity)
    calc
      ‖NumericalAnalysis.magnus4Rollout A0 A1 A2 0 h 1 k -
          LieGroup.dysonSeries A0 ((k : ℝ) * h)‖ * ‖exampleX0‖
          ≤ (‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * Real.exp (1 * (M0 + 1)) *
              (Real.exp 1 * K_tail) * 1 * h ^ 4) * ‖exampleX0‖ :=
            mul_le_mul_of_nonneg_right hmag_mat (norm_nonneg _)
      _ = ((‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * Real.exp (1 * (M0 + 1)) *
            (Real.exp 1 * K_tail) * 1) * ‖exampleX0‖) * h ^ 4 := by ring
      _ ≤ C_tot * h ^ 4 := mul_le_mul_of_nonneg_right hC2 (by positivity)
  · rw [lieGroupActionRollout_coe_mulVec, rkmkRollout_eq_expRollout_coe, ← Matrix.sub_mulVec]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    have hC1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * Real.exp (1 * (2 * M0)) * C_rk * 1 ≤
        ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * E_max * C_rk * 1 + 1 := by
      have hs1 := mul_le_mul_of_nonneg_left hexp_rk (norm_nonneg (1 : Matrix (Fin 3) (Fin 3) ℝ))
      have hs2 := mul_le_mul_of_nonneg_right hs1 hCrk_nn
      linarith
    have hC2 : (‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * Real.exp (1 * (2 * M0)) * C_rk * 1) *
        ‖exampleX0‖ ≤ C_tot := by
      dsimp [C_tot]
      exact mul_le_mul hC1 (by linarith) (norm_nonneg _) (by positivity)
    calc
      ‖NumericalAnalysis.classicalRK4Tableau.rkmkExplicitRollout 3 A0 0 h 1 k -
          LieGroup.dysonSeries A0 ((k : ℝ) * h)‖ * ‖exampleX0‖
          ≤ (‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * Real.exp (1 * (2 * M0)) *
              C_rk * 1 * h ^ 4) * ‖exampleX0‖ :=
            mul_le_mul_of_nonneg_right hrk_mat (norm_nonneg _)
      _ = ((‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ * Real.exp (1 * (2 * M0)) *
            C_rk * 1) * ‖exampleX0‖) * h ^ 4 := by ring
      _ ≤ C_tot * h ^ 4 := mul_le_mul_of_nonneg_right hC2 (by positivity)

end ParticularExample

end Papers.arxiv_2308_00820
