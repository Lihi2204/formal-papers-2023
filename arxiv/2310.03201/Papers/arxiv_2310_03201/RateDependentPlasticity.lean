module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.SpaceTimeCalculus
public import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Rate-Dependent Dynamic Single-Crystal Plasticity: Primal System and Pre-Dual Lagrangian

This module formalizes the foundational structures, primal dynamic single-crystal plasticity
initial-boundary value problem, shifted power-law potential, pointwise Lagrangian, and pre-dual
action functional from Section 4 of Amit Acharya, *A Hidden Convexity in Continuum Mechanics, with
application to classical, continuous-time, rate-(in)dependent plasticity* (`arXiv:2310.03201v3`),
under standard Lean axioms. Dual-to-primal stationarity and variational recovery continue in
`Papers.arxiv_2310_03201.RateDependentPlasticityDtP` and
`Papers.arxiv_2310_03201.RateDependentPlasticityRecovery`.

## Main declarations

- `Papers.arxiv_2310_03201.RateDependentConstitutiveLaw`,
  `Papers.arxiv_2310_03201.RateDependentPrimalPoint`,
  `Papers.arxiv_2310_03201.RateDependentPrimalField`,
  `Papers.arxiv_2310_03201.RateDependentSideConditions`,
  `Papers.arxiv_2310_03201.RateDependentWeights`,
  `Papers.arxiv_2310_03201.RateDependentDualField`,
  `Papers.arxiv_2310_03201.RateDependentDualJet`: constitutive laws, primal points/fields,
  side conditions, weights, dual multiplier fields, and dual space-time jets.
- `Papers.arxiv_2310_03201.IsRateDependentPrimalSolution`: dynamic single-crystal plasticity
  interior equations, traction/displacement boundary conditions, and initial conditions.
- `Papers.arxiv_2310_03201.rateDependentPotential`,
  `Papers.arxiv_2310_03201.rateDependentJetPairing`,
  `Papers.arxiv_2310_03201.rateDependentLagrangian`,
  `Papers.arxiv_2310_03201.rateDependentPreDual`: shifted power-law potential $H$, linear jet
  pairing, pointwise Lagrangian $\mathcal{L}_H$, and pre-dual action functional $\widehat{S}[U, D]$.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 4 (,
  lines 275–336).

## Source notes

None in this module; see `Papers/arxiv_2310_03201/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2310_03201.RateDependentPlasticityDtP` for the Sec. 4 line-346 hardening-gradient
product-rule discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Constitutive, primal, side-condition, weight, and dual structures -/

section Structures

/-- Constitutive response functions and slip geometry for rate-dependent dynamic single-crystal
plasticity with `M` slip systems. -/
@[ext] structure RateDependentConstitutiveLaw (M : ℕ) where
  /-- Reference mass density $\rho_0(x)$. -/
  rho0 : EuclideanSpace ℝ (Fin 3) → ℝ
  /-- First Piola–Kirchhoff stress response $\mathcal{N}(F, P)$. -/
  stressN : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Slip-system rate response $r^\alpha(F, P, g)$. -/
  slipRate :
    Fin M → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin M) → ℝ
  /-- Elastically unstretched slip direction vector $m^\alpha$. -/
  slipDir : Fin M → EuclideanSpace ℝ (Fin 3)
  /-- Elastically unstretched slip-plane normal vector $n^\alpha$. -/
  slipNormal : Fin M → EuclideanSpace ℝ (Fin 3)
  /-- Hardening matrix response $h_{\alpha\beta}(g)$. -/
  hardening : Fin M → Fin M → EuclideanSpace ℝ (Fin M) → ℝ

/-- Zero constitutive law. -/
scoped instance (M : ℕ) : Zero (RateDependentConstitutiveLaw M) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
/-- Fieldwise addition of constitutive laws. -/
scoped instance (M : ℕ) : Add (RateDependentConstitutiveLaw M) :=
  ⟨fun a b ↦ ⟨a.rho0 + b.rho0, a.stressN + b.stressN, a.slipRate + b.slipRate,
    a.slipDir + b.slipDir, a.slipNormal + b.slipNormal, a.hardening + b.hardening⟩⟩
/-- Fieldwise subtraction of constitutive laws. -/
scoped instance (M : ℕ) : Sub (RateDependentConstitutiveLaw M) :=
  ⟨fun a b ↦ ⟨a.rho0 - b.rho0, a.stressN - b.stressN, a.slipRate - b.slipRate,
    a.slipDir - b.slipDir, a.slipNormal - b.slipNormal, a.hardening - b.hardening⟩⟩
/-- Fieldwise negation of a constitutive law. -/
scoped instance (M : ℕ) : Neg (RateDependentConstitutiveLaw M) :=
  ⟨fun a ↦ ⟨-a.rho0, -a.stressN, -a.slipRate, -a.slipDir, -a.slipNormal, -a.hardening⟩⟩
/-- Fieldwise scalar multiplication of a constitutive law. -/
scoped instance (M : ℕ) : SMul ℝ (RateDependentConstitutiveLaw M) :=
  ⟨fun c a ↦ ⟨c • a.rho0, c • a.stressN, c • a.slipRate, c • a.slipDir, c • a.slipNormal,
    c • a.hardening⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateDependentConstitutiveLaw M) :=
  ⟨0, ⟨fun _ ↦ 1, 0, 0, 0, 0, 0⟩,
    fun h ↦ zero_ne_one (congrFun (congrArg RateDependentConstitutiveLaw.rho0 h) 0)⟩

/-- Pointwise value $U = (y, v, F, P, g)$ of the primal array at a space-time point. -/
@[ext] structure RateDependentPrimalPoint (M : ℕ) where
  /-- Position vector $y \in \mathbb{R}^3$. -/
  y : EuclideanSpace ℝ (Fin 3)
  /-- Velocity vector $v \in \mathbb{R}^3$. -/
  v : EuclideanSpace ℝ (Fin 3)
  /-- Deformation gradient $F \in \mathbb{R}^{3 \times 3}$. -/
  F : Matrix (Fin 3) (Fin 3) ℝ
  /-- Plastic distortion tensor $P \in \mathbb{R}^{3 \times 3}$. -/
  P : Matrix (Fin 3) (Fin 3) ℝ
  /-- Slip-system strengths $g \in \mathbb{R}^M$. -/
  g : EuclideanSpace ℝ (Fin M)

/-- Zero pointwise primal value. -/
scoped instance (M : ℕ) : Zero (RateDependentPrimalPoint M) := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition of pointwise primal values. -/
scoped instance (M : ℕ) : Add (RateDependentPrimalPoint M) :=
  ⟨fun a b ↦ ⟨a.y + b.y, a.v + b.v, a.F + b.F, a.P + b.P, a.g + b.g⟩⟩
/-- Componentwise subtraction of pointwise primal values. -/
scoped instance (M : ℕ) : Sub (RateDependentPrimalPoint M) :=
  ⟨fun a b ↦ ⟨a.y - b.y, a.v - b.v, a.F - b.F, a.P - b.P, a.g - b.g⟩⟩
/-- Componentwise negation of a pointwise primal value. -/
scoped instance (M : ℕ) : Neg (RateDependentPrimalPoint M) :=
  ⟨fun a ↦ ⟨-a.y, -a.v, -a.F, -a.P, -a.g⟩⟩
/-- Componentwise scalar multiplication of a pointwise primal value. -/
scoped instance (M : ℕ) : SMul ℝ (RateDependentPrimalPoint M) :=
  ⟨fun c a ↦ ⟨c • a.y, c • a.v, c • a.F, c • a.P, c • a.g⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateDependentPrimalPoint M) := by
  refine ⟨0, ⟨EuclideanSpace.single 0 1, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single 0 (1 : ℝ)) 0 :=
    congrArg (fun p : RateDependentPrimalPoint M ↦ p.y 0) h
  simp at h0

/-- Space-time primal field $U(x, t) = (y(x, t), v(x, t), F(x, t), P(x, t), g(x, t))$. -/
@[ext] structure RateDependentPrimalField (M : ℕ) where
  /-- Space-time deformation mapping $y(x, t)$. -/
  y : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Space-time velocity field $v(x, t)$. -/
  v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Space-time deformation gradient field $F(x, t)$. -/
  F : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Space-time plastic distortion field $P(x, t)$. -/
  P : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Space-time slip-system strength field $g(x, t)$. -/
  g : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)

/-- Zero space-time primal field. -/
scoped instance (M : ℕ) : Zero (RateDependentPrimalField M) := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- Pointwise addition of space-time primal fields. -/
scoped instance (M : ℕ) : Add (RateDependentPrimalField M) :=
  ⟨fun a b ↦ ⟨a.y + b.y, a.v + b.v, a.F + b.F, a.P + b.P, a.g + b.g⟩⟩
/-- Pointwise subtraction of space-time primal fields. -/
scoped instance (M : ℕ) : Sub (RateDependentPrimalField M) :=
  ⟨fun a b ↦ ⟨a.y - b.y, a.v - b.v, a.F - b.F, a.P - b.P, a.g - b.g⟩⟩
/-- Pointwise negation of a space-time primal field. -/
scoped instance (M : ℕ) : Neg (RateDependentPrimalField M) :=
  ⟨fun a ↦ ⟨-a.y, -a.v, -a.F, -a.P, -a.g⟩⟩
/-- Pointwise scalar multiplication of a space-time primal field. -/
scoped instance (M : ℕ) : SMul ℝ (RateDependentPrimalField M) :=
  ⟨fun c a ↦ ⟨c • a.y, c • a.v, c • a.F, c • a.P, c • a.g⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateDependentPrimalField M) := by
  refine ⟨0, ⟨fun _ _ ↦ EuclideanSpace.single 0 1, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single 0 (1 : ℝ)) 0 :=
    congrArg (fun U : RateDependentPrimalField M ↦ U.y 0 0 0) h
  simp at h0

/-- Pointwise evaluation of a `RateDependentPrimalField` at `(x, t)`. -/
def RateDependentPrimalField.atPoint {M : ℕ} (U : RateDependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : RateDependentPrimalPoint M :=
  ⟨U.y x t, U.v x t, U.F x t, U.P x t, U.g x t⟩

theorem RateDependentPrimalField.atPoint_def {M : ℕ} (U : RateDependentPrimalField M) :
    U.atPoint = fun x t ↦ ⟨U.y x t, U.v x t, U.F x t, U.P x t, U.g x t⟩ := by rfl

@[simp, grind =] theorem RateDependentPrimalField.atPoint_apply {M : ℕ}
    (U : RateDependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    U.atPoint x t = ⟨U.y x t, U.v x t, U.F x t, U.P x t, U.g x t⟩ := by rfl

/-- Prescribed traction, boundary displacement, and initial fields. -/
@[ext] structure RateDependentSideConditions (M : ℕ) where
  /-- Prescribed boundary traction $\bar{t}(x, t)$. -/
  tractionBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Prescribed boundary position $y^{(b)}(x, t)$. -/
  yBdry : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Prescribed initial position $y^{(0)}(x)$. -/
  y0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- Prescribed initial velocity $v^{(0)}(x)$. -/
  v0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- Prescribed initial plastic distortion $P^{(0)}(x)$. -/
  P0 : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ
  /-- Prescribed initial slip-system strengths $g^{(0)}(x)$. -/
  g0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin M)

/-- Zero initial and boundary side conditions. -/
scoped instance (M : ℕ) : Zero (RateDependentSideConditions M) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
/-- Pointwise addition of side conditions. -/
scoped instance (M : ℕ) : Add (RateDependentSideConditions M) :=
  ⟨fun a b ↦ ⟨a.tractionBar + b.tractionBar, a.yBdry + b.yBdry, a.y0 + b.y0, a.v0 + b.v0,
    a.P0 + b.P0, a.g0 + b.g0⟩⟩
/-- Pointwise subtraction of side conditions. -/
scoped instance (M : ℕ) : Sub (RateDependentSideConditions M) :=
  ⟨fun a b ↦ ⟨a.tractionBar - b.tractionBar, a.yBdry - b.yBdry, a.y0 - b.y0, a.v0 - b.v0,
    a.P0 - b.P0, a.g0 - b.g0⟩⟩
/-- Pointwise negation of side conditions. -/
scoped instance (M : ℕ) : Neg (RateDependentSideConditions M) :=
  ⟨fun a ↦ ⟨-a.tractionBar, -a.yBdry, -a.y0, -a.v0, -a.P0, -a.g0⟩⟩
/-- Pointwise scalar multiplication of side conditions. -/
scoped instance (M : ℕ) : SMul ℝ (RateDependentSideConditions M) :=
  ⟨fun c a ↦ ⟨c • a.tractionBar, c • a.yBdry, c • a.y0, c • a.v0, c • a.P0, c • a.g0⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateDependentSideConditions M) := by
  refine ⟨0, ⟨0, 0, fun _ ↦ EuclideanSpace.single 0 1, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single 0 (1 : ℝ)) 0 :=
    congrArg (fun s : RateDependentSideConditions M ↦ s.y0 0 0) h
  simp at h0

/-- Quadratic and power-law weights and exponent in the auxiliary potential $H$. -/
@[ext] structure RateDependentWeights where
  /-- Quadratic weight $a_y$ on position. -/
  ay : ℝ
  /-- Quadratic weight $a_v$ on velocity. -/
  av : ℝ
  /-- Quadratic weight $a_F$ on deformation gradient. -/
  aF : ℝ
  /-- Quadratic weight $a_P$ on plastic distortion. -/
  aP : ℝ
  /-- Quadratic weight $a_g$ on slip-system strengths. -/
  ag : ℝ
  /-- Power-law weight $b_F$ on deformation gradient. -/
  bF : ℝ
  /-- Power-law weight $b_P$ on plastic distortion. -/
  bP : ℝ
  /-- Power-law weight $b_g$ on slip-system strengths. -/
  bg : ℝ
  /-- Power-law exponent $p$. -/
  p : ℝ

/-- Zero weights for the auxiliary potential. -/
scoped instance : Zero RateDependentWeights := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition of auxiliary potential weights. -/
scoped instance : Add RateDependentWeights :=
  ⟨fun a b ↦ ⟨a.ay + b.ay, a.av + b.av, a.aF + b.aF, a.aP + b.aP, a.ag + b.ag,
    a.bF + b.bF, a.bP + b.bP, a.bg + b.bg, a.p + b.p⟩⟩
/-- Componentwise subtraction of auxiliary potential weights. -/
scoped instance : Sub RateDependentWeights :=
  ⟨fun a b ↦ ⟨a.ay - b.ay, a.av - b.av, a.aF - b.aF, a.aP - b.aP, a.ag - b.ag,
    a.bF - b.bF, a.bP - b.bP, a.bg - b.bg, a.p - b.p⟩⟩
/-- Componentwise negation of auxiliary potential weights. -/
scoped instance : Neg RateDependentWeights :=
  ⟨fun a ↦ ⟨-a.ay, -a.av, -a.aF, -a.aP, -a.ag, -a.bF, -a.bP, -a.bg, -a.p⟩⟩
/-- Componentwise scalar multiplication of auxiliary potential weights. -/
scoped instance : SMul ℝ RateDependentWeights :=
  ⟨fun c a ↦ ⟨c * a.ay, c * a.av, c * a.aF, c * a.aP, c * a.ag,
    c * a.bF, c * a.bP, c * a.bg, c * a.p⟩⟩
scoped instance : Nontrivial RateDependentWeights :=
  ⟨0, ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun h ↦ zero_ne_one (congrArg RateDependentWeights.ay h)⟩

/-- Space-time dual Lagrange multiplier fields $D = (\xi, \gamma, \Phi, \Pi, \Gamma)$. -/
@[ext] structure RateDependentDualField (M : ℕ) where
  /-- Multiplier $\xi(x, t)$ conjugate to kinematic velocity compatibility $\dot{y} - v = 0$. -/
  xi : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Multiplier $\gamma(x, t)$ conjugate to balance of linear momentum. -/
  gamma : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Multiplier $\Phi(x, t)$ conjugate to deformation gradient compatibility $\nabla y - F = 0$. -/
  Phi : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Multiplier $\Pi(x, t)$ conjugate to plastic distortion evolution. -/
  Pi : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Multiplier $\Gamma(x, t)$ conjugate to slip-system strength hardening evolution. -/
  CapGamma : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)

/-- Zero space-time dual multiplier field. -/
scoped instance (M : ℕ) : Zero (RateDependentDualField M) := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- Pointwise addition of space-time dual multiplier fields. -/
scoped instance (M : ℕ) : Add (RateDependentDualField M) :=
  ⟨fun a b ↦ ⟨a.xi + b.xi, a.gamma + b.gamma, a.Phi + b.Phi, a.Pi + b.Pi,
    a.CapGamma + b.CapGamma⟩⟩
/-- Pointwise subtraction of space-time dual multiplier fields. -/
scoped instance (M : ℕ) : Sub (RateDependentDualField M) :=
  ⟨fun a b ↦ ⟨a.xi - b.xi, a.gamma - b.gamma, a.Phi - b.Phi, a.Pi - b.Pi,
    a.CapGamma - b.CapGamma⟩⟩
/-- Pointwise negation of a space-time dual multiplier field. -/
scoped instance (M : ℕ) : Neg (RateDependentDualField M) :=
  ⟨fun a ↦ ⟨-a.xi, -a.gamma, -a.Phi, -a.Pi, -a.CapGamma⟩⟩
/-- Pointwise scalar multiplication of a space-time dual multiplier field. -/
scoped instance (M : ℕ) : SMul ℝ (RateDependentDualField M) :=
  ⟨fun c a ↦ ⟨c • a.xi, c • a.gamma, c • a.Phi, c • a.Pi, c • a.CapGamma⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateDependentDualField M) := by
  refine ⟨0, ⟨fun _ _ ↦ EuclideanSpace.single 0 1, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single 0 (1 : ℝ)) 0 :=
    congrArg (fun D : RateDependentDualField M ↦ D.xi 0 0 0) h
  simp at h0

@[simp] theorem RateDependentDualField.add_xi {M : ℕ} (a b : RateDependentDualField M) :
    (a + b).xi = a.xi + b.xi := rfl
@[simp] theorem RateDependentDualField.add_gamma {M : ℕ} (a b : RateDependentDualField M) :
    (a + b).gamma = a.gamma + b.gamma := rfl
@[simp] theorem RateDependentDualField.add_Phi {M : ℕ} (a b : RateDependentDualField M) :
    (a + b).Phi = a.Phi + b.Phi := rfl
@[simp] theorem RateDependentDualField.add_Pi {M : ℕ} (a b : RateDependentDualField M) :
    (a + b).Pi = a.Pi + b.Pi := rfl
@[simp] theorem RateDependentDualField.add_CapGamma {M : ℕ} (a b : RateDependentDualField M) :
    (a + b).CapGamma = a.CapGamma + b.CapGamma := rfl
@[simp] theorem RateDependentDualField.smul_xi {M : ℕ} (c : ℝ) (a : RateDependentDualField M) :
    (c • a).xi = c • a.xi := rfl
@[simp] theorem RateDependentDualField.smul_gamma {M : ℕ} (c : ℝ) (a : RateDependentDualField M) :
    (c • a).gamma = c • a.gamma := rfl
@[simp] theorem RateDependentDualField.smul_Phi {M : ℕ} (c : ℝ) (a : RateDependentDualField M) :
    (c • a).Phi = c • a.Phi := rfl
@[simp] theorem RateDependentDualField.smul_Pi {M : ℕ} (c : ℝ) (a : RateDependentDualField M) :
    (c • a).Pi = c • a.Pi := rfl
@[simp] theorem RateDependentDualField.smul_CapGamma {M : ℕ} (c : ℝ)
    (a : RateDependentDualField M) : (c • a).CapGamma = c • a.CapGamma := rfl

/-- Pointwise dual jet
$\mathcal{D} = (\partial_t \gamma, \nabla \gamma, \partial_t \Pi, \Pi, \partial_t \Gamma,
\Gamma, \partial_t \xi, \xi, \mathrm{div}\,\Phi, \Phi)$. -/
@[ext] structure RateDependentDualJet (M : ℕ) where
  /-- Temporal derivative $\partial_t \gamma$. -/
  dtGamma : EuclideanSpace ℝ (Fin 3)
  /-- Spatial gradient $(\nabla \gamma)_{ij} = \partial_j \gamma_i$. -/
  gradGamma : Matrix (Fin 3) (Fin 3) ℝ
  /-- Temporal derivative $\partial_t \Pi$. -/
  dtPi : Matrix (Fin 3) (Fin 3) ℝ
  /-- Multiplier value $\Pi$. -/
  Pi : Matrix (Fin 3) (Fin 3) ℝ
  /-- Temporal derivative $\partial_t \Gamma$. -/
  dtCapGamma : EuclideanSpace ℝ (Fin M)
  /-- Multiplier value $\Gamma$. -/
  CapGamma : EuclideanSpace ℝ (Fin M)
  /-- Temporal derivative $\partial_t \xi$. -/
  dtXi : EuclideanSpace ℝ (Fin 3)
  /-- Multiplier value $\xi$. -/
  xi : EuclideanSpace ℝ (Fin 3)
  /-- Row-wise spatial divergence $(\mathrm{div}\,\Phi)_i = \sum_j \partial_j \Phi_{ij}$. -/
  divPhi : EuclideanSpace ℝ (Fin 3)
  /-- Multiplier value $\Phi$. -/
  Phi : Matrix (Fin 3) (Fin 3) ℝ

/-- Zero pointwise dual jet. -/
scoped instance (M : ℕ) : Zero (RateDependentDualJet M) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- Fieldwise addition of pointwise dual jets. -/
scoped instance (M : ℕ) : Add (RateDependentDualJet M) :=
  ⟨fun a b ↦ ⟨a.dtGamma + b.dtGamma, a.gradGamma + b.gradGamma, a.dtPi + b.dtPi, a.Pi + b.Pi,
    a.dtCapGamma + b.dtCapGamma, a.CapGamma + b.CapGamma, a.dtXi + b.dtXi, a.xi + b.xi,
    a.divPhi + b.divPhi, a.Phi + b.Phi⟩⟩
/-- Fieldwise subtraction of pointwise dual jets. -/
scoped instance (M : ℕ) : Sub (RateDependentDualJet M) :=
  ⟨fun a b ↦ ⟨a.dtGamma - b.dtGamma, a.gradGamma - b.gradGamma, a.dtPi - b.dtPi, a.Pi - b.Pi,
    a.dtCapGamma - b.dtCapGamma, a.CapGamma - b.CapGamma, a.dtXi - b.dtXi, a.xi - b.xi,
    a.divPhi - b.divPhi, a.Phi - b.Phi⟩⟩
/-- Fieldwise negation of a pointwise dual jet. -/
scoped instance (M : ℕ) : Neg (RateDependentDualJet M) :=
  ⟨fun a ↦ ⟨-a.dtGamma, -a.gradGamma, -a.dtPi, -a.Pi, -a.dtCapGamma, -a.CapGamma, -a.dtXi,
    -a.xi, -a.divPhi, -a.Phi⟩⟩
/-- Fieldwise scalar multiplication of a pointwise dual jet. -/
scoped instance (M : ℕ) : SMul ℝ (RateDependentDualJet M) :=
  ⟨fun c a ↦ ⟨c • a.dtGamma, c • a.gradGamma, c • a.dtPi, c • a.Pi, c • a.dtCapGamma,
    c • a.CapGamma, c • a.dtXi, c • a.xi, c • a.divPhi, c • a.Phi⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateDependentDualJet M) := by
  refine ⟨0, ⟨EuclideanSpace.single 0 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single 0 (1 : ℝ)) 0 :=
    congrArg (fun d : RateDependentDualJet M ↦ d.dtGamma 0) h
  simp at h0

@[simp] theorem RateDependentDualJet.add_dtGamma {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).dtGamma = a.dtGamma + b.dtGamma := rfl
@[simp] theorem RateDependentDualJet.add_gradGamma {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).gradGamma = a.gradGamma + b.gradGamma := rfl
@[simp] theorem RateDependentDualJet.add_dtPi {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).dtPi = a.dtPi + b.dtPi := rfl
@[simp] theorem RateDependentDualJet.add_Pi {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).Pi = a.Pi + b.Pi := rfl
@[simp] theorem RateDependentDualJet.add_dtCapGamma {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).dtCapGamma = a.dtCapGamma + b.dtCapGamma := rfl
@[simp] theorem RateDependentDualJet.add_CapGamma {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).CapGamma = a.CapGamma + b.CapGamma := rfl
@[simp] theorem RateDependentDualJet.add_dtXi {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).dtXi = a.dtXi + b.dtXi := rfl
@[simp] theorem RateDependentDualJet.add_xi {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).xi = a.xi + b.xi := rfl
@[simp] theorem RateDependentDualJet.add_divPhi {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).divPhi = a.divPhi + b.divPhi := rfl
@[simp] theorem RateDependentDualJet.add_Phi {M : ℕ} (a b : RateDependentDualJet M) :
    (a + b).Phi = a.Phi + b.Phi := rfl
@[simp] theorem RateDependentDualJet.smul_dtGamma {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).dtGamma = c • a.dtGamma := rfl
@[simp] theorem RateDependentDualJet.smul_gradGamma {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).gradGamma = c • a.gradGamma := rfl
@[simp] theorem RateDependentDualJet.smul_dtPi {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).dtPi = c • a.dtPi := rfl
@[simp] theorem RateDependentDualJet.smul_Pi {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).Pi = c • a.Pi := rfl
@[simp] theorem RateDependentDualJet.smul_dtCapGamma {M : ℕ} (c : ℝ)
    (a : RateDependentDualJet M) : (c • a).dtCapGamma = c • a.dtCapGamma := rfl
@[simp] theorem RateDependentDualJet.smul_CapGamma {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).CapGamma = c • a.CapGamma := rfl
@[simp] theorem RateDependentDualJet.smul_dtXi {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).dtXi = c • a.dtXi := rfl
@[simp] theorem RateDependentDualJet.smul_xi {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).xi = c • a.xi := rfl
@[simp] theorem RateDependentDualJet.smul_divPhi {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).divPhi = c • a.divPhi := rfl
@[simp] theorem RateDependentDualJet.smul_Phi {M : ℕ} (c : ℝ) (a : RateDependentDualJet M) :
    (c • a).Phi = c • a.Phi := rfl

/-- Evaluation of the space-time dual jet $\mathcal{D}(x, t)$ generated by a dual field `D`. -/
def rateDependentDualJetAt {M : ℕ} (D : RateDependentDualField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : RateDependentDualJet M where
  dtGamma := WithLp.toLp 2 fun i ↦ timePartial (fun z s ↦ D.gamma z s i) x t
  gradGamma := Matrix.of fun i j ↦ spatialPartial j (fun z ↦ D.gamma z t i) x
  dtPi := Matrix.of fun i j ↦ timePartial (fun z s ↦ D.Pi z s i j) x t
  Pi := D.Pi x t
  dtCapGamma := WithLp.toLp 2 fun α ↦ timePartial (fun z s ↦ D.CapGamma z s α) x t
  CapGamma := D.CapGamma x t
  dtXi := WithLp.toLp 2 fun i ↦ timePartial (fun z s ↦ D.xi z s i) x t
  xi := D.xi x t
  divPhi := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, spatialPartial j (fun z ↦ D.Phi z t i j) x
  Phi := D.Phi x t

theorem rateDependentDualJetAt_def {M : ℕ} (D : RateDependentDualField M) :
    rateDependentDualJetAt D = fun x t ↦
      { dtGamma := WithLp.toLp 2 fun i ↦ timePartial (fun z s ↦ D.gamma z s i) x t
        gradGamma := Matrix.of fun i j ↦ spatialPartial j (fun z ↦ D.gamma z t i) x
        dtPi := Matrix.of fun i j ↦ timePartial (fun z s ↦ D.Pi z s i j) x t
        Pi := D.Pi x t
        dtCapGamma := WithLp.toLp 2 fun α ↦ timePartial (fun z s ↦ D.CapGamma z s α) x t
        CapGamma := D.CapGamma x t
        dtXi := WithLp.toLp 2 fun i ↦ timePartial (fun z s ↦ D.xi z s i) x t
        xi := D.xi x t
        divPhi := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, spatialPartial j (fun z ↦ D.Phi z t i j) x
        Phi := D.Phi x t } := by rfl

@[simp, grind =] theorem rateDependentDualJetAt_apply {M : ℕ} (D : RateDependentDualField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateDependentDualJetAt D x t =
      { dtGamma := WithLp.toLp 2 fun i ↦ timePartial (fun z s ↦ D.gamma z s i) x t
        gradGamma := Matrix.of fun i j ↦ spatialPartial j (fun z ↦ D.gamma z t i) x
        dtPi := Matrix.of fun i j ↦ timePartial (fun z s ↦ D.Pi z s i j) x t
        Pi := D.Pi x t
        dtCapGamma := WithLp.toLp 2 fun α ↦ timePartial (fun z s ↦ D.CapGamma z s α) x t
        CapGamma := D.CapGamma x t
        dtXi := WithLp.toLp 2 fun i ↦ timePartial (fun z s ↦ D.xi z s i) x t
        xi := D.xi x t
        divPhi := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, spatialPartial j (fun z ↦ D.Phi z t i j) x
        Phi := D.Phi x t } := by rfl

/-- Evaluation of `rateDependentDualJetAt` at the zero dual field vanishes. -/
theorem rateDependentDualJetAt_zero {M : ℕ} (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateDependentDualJetAt (0 : RateDependentDualField M) x t = 0 := by
  ext i j
  · change timePartial (fun _ _ ↦ (0 : ℝ)) x t = (0 : EuclideanSpace ℝ (Fin 3)) i
    rw [timePartial_zero]; simp
  · change spatialPartial j (fun _ ↦ (0 : ℝ)) x = (0 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [spatialPartial_zero]; simp
  · change timePartial (fun _ _ ↦ (0 : ℝ)) x t = (0 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [timePartial_zero]; simp
  · rfl
  · change timePartial (fun _ _ ↦ (0 : ℝ)) x t = (0 : EuclideanSpace ℝ (Fin M)) i
    rw [timePartial_zero]; simp
  · rfl
  · change timePartial (fun _ _ ↦ (0 : ℝ)) x t = (0 : EuclideanSpace ℝ (Fin 3)) i
    rw [timePartial_zero]; simp
  · rfl
  · change (∑ k : Fin 3, spatialPartial k (fun _ ↦ (0 : ℝ)) x) = (0 : EuclideanSpace ℝ (Fin 3)) i
    simp_rw [spatialPartial_zero]; simp
  · rfl

/-- $C^1$ regularity of a dual field `D`. -/
def RateDependentDualC1 {M : ℕ} (D : RateDependentDualField M) : Prop :=
  ContDiff ℝ 1 (uncurry D.xi) ∧ ContDiff ℝ 1 (uncurry D.gamma) ∧
    ContDiff ℝ 1 (uncurry D.Phi) ∧ ContDiff ℝ 1 (uncurry D.Pi) ∧
    ContDiff ℝ 1 (uncurry D.CapGamma)

@[grind =] theorem rateDependentDualC1_iff {M : ℕ} (D : RateDependentDualField M) :
    RateDependentDualC1 D ↔
      ContDiff ℝ 1 (uncurry D.xi) ∧ ContDiff ℝ 1 (uncurry D.gamma) ∧
        ContDiff ℝ 1 (uncurry D.Phi) ∧ ContDiff ℝ 1 (uncurry D.Pi) ∧
        ContDiff ℝ 1 (uncurry D.CapGamma) := by rfl

private lemma contDiff_matEntry (i j : Fin 3) :
    ContDiff ℝ (1 : ℕ∞ω) (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext Q; rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hr.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).contDiff

/-- Linearity of `rateDependentDualJetAt` along affine perturbations $D + \varepsilon \delta D$
when both `D` and `δD` satisfy `RateDependentDualC1`. -/
theorem rateDependentDualJetAt_add_smul {M : ℕ} {D δD : RateDependentDualField M}
    (hD : RateDependentDualC1 D) (hδD : RateDependentDualC1 δD)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateDependentDualJetAt (D + ε • δD) x t =
      rateDependentDualJetAt D x t + ε • rateDependentDualJetAt δD x t := by
  obtain ⟨hDxi, hDg, hDPhi, hDPi, hDGam⟩ := hD
  obtain ⟨hδxi, hδg, hδPhi, hδPi, hδGam⟩ := hδD
  have hsp : ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (j : Fin 3),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      spatialPartial j (fun z ↦ f z + ε * g z) x =
        spatialPartial j f x + ε * spatialPartial j g x := fun {f g} j hf hg ↦ by
    simp only [spatialPartial_apply]
    have hd : fderiv ℝ (fun z ↦ f z + ε * g z) x = fderiv ℝ f x + ε • fderiv ℝ g x :=
      (hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul ε)).fderiv
    rw [hd]; simp [smul_eq_mul]
  have htp : ∀ {f g : ℝ → ℝ}, DifferentiableAt ℝ f t → DifferentiableAt ℝ g t →
      deriv (fun s ↦ f s + ε * g s) t = deriv f t + ε * deriv g t := fun {f g} hf hg ↦
    (hf.hasDerivAt.add (hg.hasDerivAt.const_mul ε)).deriv
  ext i j
  · change timePartial (fun z s ↦ D.gamma z s i + ε * δD.gamma z s i) x t =
      timePartial (fun z s ↦ D.gamma z s i) x t + ε * timePartial (fun z s ↦ δD.gamma z s i) x t
    simp only [timePartial_apply]
    exact htp (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_timeSlice hDg x)).contDiffAt.differentiableAt one_ne_zero)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_timeSlice hδg x)).contDiffAt.differentiableAt one_ne_zero)
  · change spatialPartial j (fun z ↦ D.gamma z t i + ε * δD.gamma z t i) x =
      spatialPartial j (fun z ↦ D.gamma z t i) x + ε * spatialPartial j (fun z ↦ δD.gamma z t i) x
    exact hsp j (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_spaceSlice hDg t)).contDiffAt.differentiableAt one_ne_zero)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_spaceSlice hδg t)).contDiffAt.differentiableAt one_ne_zero)
  · change timePartial (fun z s ↦ D.Pi z s i j + ε * δD.Pi z s i j) x t =
      timePartial (fun z s ↦ D.Pi z s i j) x t + ε * timePartial (fun z s ↦ δD.Pi z s i j) x t
    simp only [timePartial_apply]
    exact htp (((contDiff_matEntry i j).comp
        (contDiff_timeSlice hDPi x)).contDiffAt.differentiableAt one_ne_zero)
      (((contDiff_matEntry i j).comp
        (contDiff_timeSlice hδPi x)).contDiffAt.differentiableAt one_ne_zero)
  · rfl
  · change timePartial (fun z s ↦ (D.CapGamma z s).ofLp i + ε * (δD.CapGamma z s).ofLp i) x t =
      timePartial (fun z s ↦ (D.CapGamma z s).ofLp i) x t +
        ε * timePartial (fun z s ↦ (δD.CapGamma z s).ofLp i) x t
    simp only [timePartial_apply]
    exact htp (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff.comp
        (contDiff_timeSlice hDGam x)).contDiffAt.differentiableAt one_ne_zero)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff.comp
        (contDiff_timeSlice hδGam x)).contDiffAt.differentiableAt one_ne_zero)
  · rfl
  · change timePartial (fun z s ↦ D.xi z s i + ε * δD.xi z s i) x t =
      timePartial (fun z s ↦ D.xi z s i) x t + ε * timePartial (fun z s ↦ δD.xi z s i) x t
    simp only [timePartial_apply]
    exact htp (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_timeSlice hDxi x)).contDiffAt.differentiableAt one_ne_zero)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_timeSlice hδxi x)).contDiffAt.differentiableAt one_ne_zero)
  · rfl
  · change ∑ k : Fin 3, spatialPartial k (fun z ↦ D.Phi z t i k + ε * δD.Phi z t i k) x =
      (∑ k : Fin 3, spatialPartial k (fun z ↦ D.Phi z t i k) x) +
        ε * ∑ k : Fin 3, spatialPartial k (fun z ↦ δD.Phi z t i k) x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ hsp k
      (((contDiff_matEntry i k).comp
        (contDiff_spaceSlice hDPhi t)).contDiffAt.differentiableAt one_ne_zero)
      (((contDiff_matEntry i k).comp
        (contDiff_spaceSlice hδPhi t)).contDiffAt.differentiableAt one_ne_zero)
  · rfl

end Structures

/-! ### 2. Primal dynamic rate-dependent single-crystal plasticity system -/

section PrimalSystem

/-- Interior momentum balance residual
$\rho_0 \dot{v}_i - \sum_j \partial_j \mathcal{N}_{ij}(F, P)$. -/
def rdMomentumResidual {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) : ℝ :=
  law.rho0 x * timePartial (fun z s ↦ U.v z s i) x t -
    ∑ j : Fin 3, spatialPartial j (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x

theorem rdMomentumResidual_def {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalField M) : rdMomentumResidual law U = fun x t i ↦
      law.rho0 x * timePartial (fun z s ↦ U.v z s i) x t -
        ∑ j : Fin 3, spatialPartial j (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x := by rfl

@[simp, grind =] theorem rdMomentumResidual_apply {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    rdMomentumResidual law U x t i = law.rho0 x * timePartial (fun z s ↦ U.v z s i) x t -
      ∑ j : Fin 3, spatialPartial j (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x := by rfl

/-- Interior plastic distortion flow residual
$\dot{P}_{ij} - \sum_\alpha r^\alpha(F, P, g) m^\alpha_i \sum_k n^\alpha_k P_{kj}$. -/
def rdPlasticFlowResidual {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) : ℝ :=
  timePartial (fun z s ↦ U.P z s i j) x t -
    ∑ α : Fin M, law.slipRate α (U.F x t) (U.P x t) (U.g x t) * law.slipDir α i *
      ∑ k : Fin 3, law.slipNormal α k * U.P x t k j

theorem rdPlasticFlowResidual_def {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalField M) : rdPlasticFlowResidual law U = fun x t i j ↦
      timePartial (fun z s ↦ U.P z s i j) x t -
        ∑ α : Fin M, law.slipRate α (U.F x t) (U.P x t) (U.g x t) * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P x t k j := by rfl

@[simp, grind =] theorem rdPlasticFlowResidual_apply {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (U : RateDependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) :
    rdPlasticFlowResidual law U x t i j = timePartial (fun z s ↦ U.P z s i j) x t -
      ∑ α : Fin M, law.slipRate α (U.F x t) (U.P x t) (U.g x t) * law.slipDir α i *
        ∑ k : Fin 3, law.slipNormal α k * U.P x t k j := by rfl

/-- Interior slip-system hardening residual
$\dot{g}_\alpha - \sum_\beta h_{\alpha\beta}(g) r^\beta(F, P, g)$. -/
def rdHardeningResidual {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) : ℝ :=
  timePartial (fun z s ↦ U.g z s α) x t -
    ∑ β : Fin M, law.hardening α β (U.g x t) * law.slipRate β (U.F x t) (U.P x t) (U.g x t)

theorem rdHardeningResidual_def {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalField M) : rdHardeningResidual law U = fun x t α ↦
      timePartial (fun z s ↦ U.g z s α) x t -
        ∑ β : Fin M, law.hardening α β (U.g x t) *
          law.slipRate β (U.F x t) (U.P x t) (U.g x t) := by rfl

@[simp, grind =] theorem rdHardeningResidual_apply {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) :
    rdHardeningResidual law U x t α = timePartial (fun z s ↦ U.g z s α) x t -
      ∑ β : Fin M, law.hardening α β (U.g x t) *
        law.slipRate β (U.F x t) (U.P x t) (U.g x t) := by rfl

/-- Interior kinematic velocity compatibility residual $\dot{y}_i - v_i$. -/
def rdVelocityResidual {M : ℕ} (U : RateDependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) : ℝ :=
  timePartial (fun z s ↦ U.y z s i) x t - U.v x t i

theorem rdVelocityResidual_def {M : ℕ} (U : RateDependentPrimalField M) :
    rdVelocityResidual U = fun x t i ↦ timePartial (fun z s ↦ U.y z s i) x t - U.v x t i := by
  rfl

@[simp, grind =] theorem rdVelocityResidual_apply {M : ℕ} (U : RateDependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    rdVelocityResidual U x t i = timePartial (fun z s ↦ U.y z s i) x t - U.v x t i := by rfl

/-- Interior deformation-gradient compatibility residual $\partial_j y_i - F_{ij}$. -/
def rdDeformationGradResidual {M : ℕ} (U : RateDependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) : ℝ :=
  spatialPartial j (fun z ↦ U.y z t i) x - U.F x t i j

theorem rdDeformationGradResidual_def {M : ℕ} (U : RateDependentPrimalField M) :
    rdDeformationGradResidual U =
      fun x t i j ↦ spatialPartial j (fun z ↦ U.y z t i) x - U.F x t i j := by rfl

@[simp, grind =] theorem rdDeformationGradResidual_apply {M : ℕ} (U : RateDependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) :
    rdDeformationGradResidual U x t i j =
      spatialPartial j (fun z ↦ U.y z t i) x - U.F x t i j := by rfl

/-- Traction boundary residual $\sum_j \mathcal{N}_{ij}(F, P) n_j - \bar{t}_i$. -/
def rdTractionBdryResidual {M : ℕ} (DΩ : GaussGreenBundle 3)
    (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) : ℝ :=
  (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) - bc.tractionBar x t i

theorem rdTractionBdryResidual_def {M : ℕ} (DΩ : GaussGreenBundle 3)
    (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) : rdTractionBdryResidual DΩ law bc U = fun x t i ↦
      (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) -
        bc.tractionBar x t i := by rfl

@[simp, grind =] theorem rdTractionBdryResidual_apply {M : ℕ} (DΩ : GaussGreenBundle 3)
    (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    rdTractionBdryResidual DΩ law bc U x t i =
      (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) -
        bc.tractionBar x t i := by rfl

/-- Strong primal solution predicate for rate-dependent dynamic single-crystal plasticity on
$\Omega \times (0, T)$, bundling the five interior equations, traction and displacement boundary
conditions, four initial conditions, and pointwise interior differentiability of the primal
fields and Piola–Kirchhoff stress components on $\Omega \times (0, T)$. -/
def IsRateDependentPrimalSolution {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, rdMomentumResidual law U x t i = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, rdPlasticFlowResidual law U x t i j = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, rdHardeningResidual law U x t α = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, rdVelocityResidual U x t i = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, rdDeformationGradResidual U x t i j = 0) ∧
    (∀ x ∈ bdryTraction, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3,
      rdTractionBdryResidual DΩ law bc U x t i = 0) ∧
    (∀ x ∈ bdryDisp, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, U.y x t i = bc.yBdry x t i) ∧
    (∀ x ∈ Ω, ∀ i : Fin 3, U.y x 0 i = bc.y0 x i) ∧
    (∀ x ∈ Ω, ∀ i : Fin 3, U.v x 0 i = bc.v0 x i) ∧
    (∀ x ∈ Ω, ∀ i j : Fin 3, U.P x 0 i j = bc.P0 x i j) ∧
    (∀ x ∈ Ω, ∀ α : Fin M, U.g x 0 α = bc.g0 x α) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U.y z t) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.y x s) t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.v x s) t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ U.P x s i j) t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.g x s) t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x)

theorem isRateDependentPrimalSolution_def {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M) :
    IsRateDependentPrimalSolution Ω bdryTraction bdryDisp DΩ T law bc = fun U ↦
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, rdMomentumResidual law U x t i = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, rdPlasticFlowResidual law U x t i j = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, rdHardeningResidual law U x t α = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, rdVelocityResidual U x t i = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, rdDeformationGradResidual U x t i j = 0) ∧
        (∀ x ∈ bdryTraction, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3,
          rdTractionBdryResidual DΩ law bc U x t i = 0) ∧
        (∀ x ∈ bdryDisp, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, U.y x t i = bc.yBdry x t i) ∧
        (∀ x ∈ Ω, ∀ i : Fin 3, U.y x 0 i = bc.y0 x i) ∧
        (∀ x ∈ Ω, ∀ i : Fin 3, U.v x 0 i = bc.v0 x i) ∧
        (∀ x ∈ Ω, ∀ i j : Fin 3, U.P x 0 i j = bc.P0 x i j) ∧
        (∀ x ∈ Ω, ∀ α : Fin M, U.g x 0 α = bc.g0 x α) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U.y z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.y x s) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.v x s) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ U.P x s i j) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.g x s) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
          DifferentiableAt ℝ (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x) := by rfl

@[grind =] theorem isRateDependentPrimalSolution_iff {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) : IsRateDependentPrimalSolution Ω bdryTraction bdryDisp
      DΩ T law bc U ↔
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, rdMomentumResidual law U x t i = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, rdPlasticFlowResidual law U x t i j = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, rdHardeningResidual law U x t α = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, rdVelocityResidual U x t i = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, rdDeformationGradResidual U x t i j = 0) ∧
        (∀ x ∈ bdryTraction, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3,
          rdTractionBdryResidual DΩ law bc U x t i = 0) ∧
        (∀ x ∈ bdryDisp, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, U.y x t i = bc.yBdry x t i) ∧
        (∀ x ∈ Ω, ∀ i : Fin 3, U.y x 0 i = bc.y0 x i) ∧
        (∀ x ∈ Ω, ∀ i : Fin 3, U.v x 0 i = bc.v0 x i) ∧
        (∀ x ∈ Ω, ∀ i j : Fin 3, U.P x 0 i j = bc.P0 x i j) ∧
        (∀ x ∈ Ω, ∀ α : Fin M, U.g x 0 α = bc.g0 x α) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U.y z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.y x s) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.v x s) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ U.P x s i j) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.g x s) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
          DifferentiableAt ℝ (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x) := by rfl

end PrimalSystem

/-! ### 3. Shifted power-law potential, Lagrangian, and pre-dual functional -/

section LagrangianAndPreDual

/-- Shifted quadratic plus power-law auxiliary potential $H(y, v, F, P, g, x, t)$. -/
def rateDependentPotential {M : ℕ} (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * W.ay * ‖U.y - UBar.y x t‖ ^ 2 +
    (1 / 2 : ℝ) * W.av * ‖U.v - UBar.v x t‖ ^ 2 +
    shiftedPowerPotential W.aF W.bF W.p (UBar.F x t) U.F +
    shiftedPowerPotential W.aP W.bP W.p (UBar.P x t) U.P +
    shiftedPowerPotential W.ag W.bg W.p (UBar.g x t) U.g

theorem rateDependentPotential_def {M : ℕ} (W : RateDependentWeights)
    (UBar : RateDependentPrimalField M) : rateDependentPotential W UBar = fun U x t ↦
      (1 / 2 : ℝ) * W.ay * ‖U.y - UBar.y x t‖ ^ 2 +
        (1 / 2 : ℝ) * W.av * ‖U.v - UBar.v x t‖ ^ 2 +
        shiftedPowerPotential W.aF W.bF W.p (UBar.F x t) U.F +
        shiftedPowerPotential W.aP W.bP W.p (UBar.P x t) U.P +
        shiftedPowerPotential W.ag W.bg W.p (UBar.g x t) U.g := by rfl

@[simp, grind =] theorem rateDependentPotential_apply {M : ℕ} (W : RateDependentWeights)
    (UBar : RateDependentPrimalField M) (U : RateDependentPrimalPoint M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : rateDependentPotential W UBar U x t =
      (1 / 2 : ℝ) * W.ay * ‖U.y - UBar.y x t‖ ^ 2 +
        (1 / 2 : ℝ) * W.av * ‖U.v - UBar.v x t‖ ^ 2 +
        shiftedPowerPotential W.aF W.bF W.p (UBar.F x t) U.F +
        shiftedPowerPotential W.aP W.bP W.p (UBar.P x t) U.P +
        shiftedPowerPotential W.ag W.bg W.p (UBar.g x t) U.g := by rfl

/-- Linear jet-pairing part $\mathcal{L}_H(U, \mathcal{D}, x, t) - H(U, x, t)$. -/
def rateDependentJetPairing {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (U : RateDependentPrimalPoint M) (δ𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ i : Fin 3, -law.rho0 x * U.v i * δ𝒟.dtGamma i) +
    (∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * δ𝒟.gradGamma i j) -
    (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * δ𝒟.dtPi i j) -
    (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
      ∑ α : Fin M, law.slipRate α U.F U.P U.g * law.slipDir α i *
        ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
    ((∑ α : Fin M, U.g α * δ𝒟.dtCapGamma α) +
      (∑ α : Fin M, ∑ β : Fin M,
        δ𝒟.CapGamma α * law.hardening α β U.g * law.slipRate β U.F U.P U.g) +
      (∑ i : Fin 3, U.y i * δ𝒟.dtXi i) + (∑ i : Fin 3, δ𝒟.xi i * U.v i) +
      (∑ i : Fin 3, U.y i * δ𝒟.divPhi i) + (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * U.F i j))

theorem rateDependentJetPairing_def {M : ℕ} (law : RateDependentConstitutiveLaw M) :
    rateDependentJetPairing law = fun U δ𝒟 x ↦
      (∑ i : Fin 3, -law.rho0 x * U.v i * δ𝒟.dtGamma i) +
        (∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * δ𝒟.gradGamma i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * δ𝒟.dtPi i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
          ∑ α : Fin M, law.slipRate α U.F U.P U.g * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
        ((∑ α : Fin M, U.g α * δ𝒟.dtCapGamma α) +
          (∑ α : Fin M, ∑ β : Fin M,
            δ𝒟.CapGamma α * law.hardening α β U.g * law.slipRate β U.F U.P U.g) +
          (∑ i : Fin 3, U.y i * δ𝒟.dtXi i) + (∑ i : Fin 3, δ𝒟.xi i * U.v i) +
          (∑ i : Fin 3, U.y i * δ𝒟.divPhi i) +
          (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * U.F i j)) := by rfl

@[simp, grind =] theorem rateDependentJetPairing_apply {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (U : RateDependentPrimalPoint M)
    (δ𝒟 : RateDependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) :
    rateDependentJetPairing law U δ𝒟 x =
      (∑ i : Fin 3, -law.rho0 x * U.v i * δ𝒟.dtGamma i) +
        (∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * δ𝒟.gradGamma i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * δ𝒟.dtPi i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
          ∑ α : Fin M, law.slipRate α U.F U.P U.g * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
        ((∑ α : Fin M, U.g α * δ𝒟.dtCapGamma α) +
          (∑ α : Fin M, ∑ β : Fin M,
            δ𝒟.CapGamma α * law.hardening α β U.g * law.slipRate β U.F U.P U.g) +
          (∑ i : Fin 3, U.y i * δ𝒟.dtXi i) + (∑ i : Fin 3, δ𝒟.xi i * U.v i) +
          (∑ i : Fin 3, U.y i * δ𝒟.divPhi i) +
          (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * U.F i j)) := by rfl

/-- Pointwise pre-dual Lagrangian density $\mathcal{L}_H(U, \mathcal{D}, x, t)$. -/
def rateDependentLagrangian {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  rateDependentJetPairing law U 𝒟 x + rateDependentPotential W UBar U x t

theorem rateDependentLagrangian_def {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M) :
    rateDependentLagrangian law W UBar = fun U 𝒟 x t ↦
      rateDependentJetPairing law U 𝒟 x + rateDependentPotential W UBar U x t := by rfl

@[simp, grind =] theorem rateDependentLagrangian_apply {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (W : RateDependentWeights)
    (UBar : RateDependentPrimalField M) (U : RateDependentPrimalPoint M)
    (𝒟 : RateDependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateDependentLagrangian law W UBar U 𝒟 x t =
      rateDependentJetPairing law U 𝒟 x + rateDependentPotential W UBar U x t := by rfl

/-- Affine expansion of the pointwise Lagrangian in the dual jet
$\mathcal{L}_H(U, \mathcal{D} + \varepsilon \delta\mathcal{D}, x, t)$. -/
theorem rateDependentLagrangian_add_smul_jet {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (W : RateDependentWeights)
    (UBar : RateDependentPrimalField M) (U : RateDependentPrimalPoint M)
    (𝒟 δ𝒟 : RateDependentDualJet M) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateDependentLagrangian law W UBar U (𝒟 + ε • δ𝒟) x t =
      rateDependentLagrangian law W UBar U 𝒟 x t +
        ε * rateDependentJetPairing law U δ𝒟 x := by
  simp only [rateDependentLagrangian_apply, rateDependentJetPairing_apply]
  have h1 : ∀ i : Fin 3, (𝒟 + ε • δ𝒟).dtGamma i = 𝒟.dtGamma i + ε * δ𝒟.dtGamma i :=
    fun _ ↦ rfl
  have h2 : ∀ i j : Fin 3, (𝒟 + ε • δ𝒟).gradGamma i j = 𝒟.gradGamma i j + ε * δ𝒟.gradGamma i j :=
    fun _ _ ↦ rfl
  have h3 : ∀ i j : Fin 3, (𝒟 + ε • δ𝒟).dtPi i j = 𝒟.dtPi i j + ε * δ𝒟.dtPi i j :=
    fun _ _ ↦ rfl
  have h4 : ∀ i j : Fin 3, (𝒟 + ε • δ𝒟).Pi i j = 𝒟.Pi i j + ε * δ𝒟.Pi i j := fun _ _ ↦ rfl
  have h5 : ∀ α : Fin M, (𝒟 + ε • δ𝒟).dtCapGamma α = 𝒟.dtCapGamma α + ε * δ𝒟.dtCapGamma α :=
    fun _ ↦ rfl
  have h6 : ∀ α : Fin M, (𝒟 + ε • δ𝒟).CapGamma α = 𝒟.CapGamma α + ε * δ𝒟.CapGamma α :=
    fun _ ↦ rfl
  have h7 : ∀ i : Fin 3, (𝒟 + ε • δ𝒟).dtXi i = 𝒟.dtXi i + ε * δ𝒟.dtXi i := fun _ ↦ rfl
  have h8 : ∀ i : Fin 3, (𝒟 + ε • δ𝒟).xi i = 𝒟.xi i + ε * δ𝒟.xi i := fun _ ↦ rfl
  have h9 : ∀ i : Fin 3, (𝒟 + ε • δ𝒟).divPhi i = 𝒟.divPhi i + ε * δ𝒟.divPhi i := fun _ ↦ rfl
  have h10 : ∀ i j : Fin 3, (𝒟 + ε • δ𝒟).Phi i j = 𝒟.Phi i j + ε * δ𝒟.Phi i j := fun _ _ ↦ rfl
  simp_rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, mul_add, add_mul, Finset.sum_add_distrib]
  have hp1 : (∑ i : Fin 3, -law.rho0 x * U.v i * (ε * δ𝒟.dtGamma i)) =
      ε * ∑ i : Fin 3, -law.rho0 x * U.v i * δ𝒟.dtGamma i := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp2 : (∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * (ε * δ𝒟.gradGamma i j)) =
      ε * ∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * δ𝒟.gradGamma i j := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  have hp3 : (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * (ε * δ𝒟.dtPi i j)) =
      ε * ∑ i : Fin 3, ∑ j : Fin 3, U.P i j * δ𝒟.dtPi i j := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  have hp4 : (∑ i : Fin 3, ∑ j : Fin 3, ε * δ𝒟.Pi i j *
        ∑ α : Fin M, law.slipRate α U.F U.P U.g * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k j) =
      ε * ∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
        ∑ α : Fin M, law.slipRate α U.F U.P U.g * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P k j := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp5 : (∑ α : Fin M, U.g α * (ε * δ𝒟.dtCapGamma α)) =
      ε * ∑ α : Fin M, U.g α * δ𝒟.dtCapGamma α := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp6 : (∑ α : Fin M, ∑ β : Fin M,
        ε * δ𝒟.CapGamma α * law.hardening α β U.g * law.slipRate β U.F U.P U.g) =
      ε * ∑ α : Fin M, ∑ β : Fin M,
        δ𝒟.CapGamma α * law.hardening α β U.g * law.slipRate β U.F U.P U.g := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  have hp7 : (∑ i : Fin 3, U.y i * (ε * δ𝒟.dtXi i)) = ε * ∑ i : Fin 3, U.y i * δ𝒟.dtXi i := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp8 : (∑ i : Fin 3, ε * δ𝒟.xi i * U.v i) = ε * ∑ i : Fin 3, δ𝒟.xi i * U.v i := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp9 : (∑ i : Fin 3, U.y i * (ε * δ𝒟.divPhi i)) = ε * ∑ i : Fin 3, U.y i * δ𝒟.divPhi i := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp10 : (∑ i : Fin 3, ∑ j : Fin 3, ε * δ𝒟.Phi i j * U.F i j) =
      ε * ∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * U.F i j := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10]; ring

/-- Pre-dual action functional $\widehat{S}[U, D]$ integrating $\mathcal{L}_H$ over
$\Omega \times [0, T]$ together with all initial and boundary contributions. -/
def rateDependentPreDual {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (W : RateDependentWeights) (UBar U : RateDependentPrimalField M)
    (D : RateDependentDualField M) : ℝ :=
  (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      rateDependentLagrangian law W UBar (U.atPoint x t) (rateDependentDualJetAt D x t) x t) -
    (∫ x in Ω, (∑ i : Fin 3, law.rho0 x * bc.v0 x i * D.gamma x 0 i) +
      ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * D.Pi x 0 i j) -
    (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, bc.tractionBar x t i * D.gamma x t i) ∂DΩ.boundaryMeasure) -
    (∫ x in Ω, (∑ α : Fin M, bc.g0 x α * D.CapGamma x 0 α) +
      ∑ i : Fin 3, bc.y0 x i * D.xi x 0 i) +
    (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * D.Phi x t i j * DΩ.outwardNormal x j)
        ∂DΩ.boundaryMeasure)

theorem rateDependentPreDual_def {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M) :
    rateDependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar = fun U D ↦
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          rateDependentLagrangian law W UBar (U.atPoint x t) (rateDependentDualJetAt D x t) x t) -
        (∫ x in Ω, (∑ i : Fin 3, law.rho0 x * bc.v0 x i * D.gamma x 0 i) +
          ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * D.Pi x 0 i j) -
        (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, bc.tractionBar x t i * D.gamma x t i) ∂DΩ.boundaryMeasure) -
        (∫ x in Ω, (∑ α : Fin M, bc.g0 x α * D.CapGamma x 0 α) +
          ∑ i : Fin 3, bc.y0 x i * D.xi x 0 i) +
        (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * D.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) := by rfl

@[simp, grind =] theorem rateDependentPreDual_apply {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (W : RateDependentWeights) (UBar U : RateDependentPrimalField M)
    (D : RateDependentDualField M) :
    rateDependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar U D =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          rateDependentLagrangian law W UBar (U.atPoint x t) (rateDependentDualJetAt D x t) x t) -
        (∫ x in Ω, (∑ i : Fin 3, law.rho0 x * bc.v0 x i * D.gamma x 0 i) +
          ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * D.Pi x 0 i j) -
        (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, bc.tractionBar x t i * D.gamma x t i) ∂DΩ.boundaryMeasure) -
        (∫ x in Ω, (∑ α : Fin M, bc.g0 x α * D.CapGamma x 0 α) +
          ∑ i : Fin 3, bc.y0 x i * D.xi x 0 i) +
        (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * D.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) := by rfl

end LagrangianAndPreDual

end Papers.arxiv_2310_03201
