module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Dorodnitsyn, R. V. Kozlov, S. V.
   Meleshko, "Symmetries and first integrals for variational ODEs with delay", arXiv:2303.09102
   (v1), https://arxiv.org/abs/2303.09102v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.OdeSymmetry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Variational Delay Ordinary Differential Equations: Jets, Prolongations, and First Integrals

Core jet-space and trajectory definitions for second-order delay ordinary differential equations
(DODEs) with two constant delays, prolonged Lie point symmetry generators, delay action
functionals, Elsgolts and horizontal variational derivatives, locally extremal equations,
differential and difference first integrals, and Noether conserved densities and fluxes.

## Main declarations

- `PtJet1`, `PtJet2`, `PtJet3`, `LagJet`, `DiffIntJet`, `DiffceIntJet`, `DODEJet`:
  canonical Euclidean product jet spaces at shifted points `(t⁺, t, t⁻)`.
- `shiftPlus`, `shiftMinus`, `curveJet1`, `curveJet2`, `curveLagJet`, `curveDiffIntJet`,
  `curveDiffceIntJet`, `curveDODEJet`: trajectory shifts and jet lifts.
- `explicitDODE`, `IsTwoDelayExplicitRHS`, `IsDODESolutionOn`, `IsStandardTwoDelaySolOn`,
  `SatisfiesTwoDelayIVP`: two-delay second-order DODE formulations and initial value problem.
- `xiCoeff`, `etaCoeff`, `mkPointSymmetry`, `IsProjectableSymmetry`, `mkProjectableSymmetry`,
  `zeta1`, `zeta2`, `prolongLag`, `prolongDODE`, `lagInvarianceExpr`: Lie point symmetry
  prolongation on `Manifold.PointVectorField 1`.
- `derivTPlus`, `derivTMid`, `derivTMinus`, `totalDerivBar`, `totalDerivLag`, `shiftDiffLag`,
  `shiftDiff2`: split and total differentiation operators and finite-shift difference operators.
- `delayActionFunctional`, `elsgoltsDeriv`, `horizVarDeriv`, `locallyExtremalExpr`:
  delay functionals and variational derivatives.
- `IsDifferentialFirstIntegralOn`, `IsDifferenceFirstIntegralOn`, `noetherDensityC`,
  `noetherFluxP`: conserved quantities and Noether operators.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`):
- , , , , ,
  , ,
- , , ,
  ,
- , ,
- , , ,
  , , ,

- ,
- ,

## Formalization Notes

None in the foundational definitions; statement discrepancies in later examples and appendices are
documented in `README.md#formalization-notes`.
-/

public section

open scoped ContDiff Interval

namespace Papers.arxiv_2303_09102

/-! ### 1. Multi-point jet spaces and projections -/

/-- Single-point first-order jet `(t, u, u̇) ∈ ℝ³`. -/
abbrev PtJet1 : Type := ℝ × ℝ × ℝ

/-- Single-point second-order jet `(t, u, u̇, ü) ∈ ℝ⁴`. -/
abbrev PtJet2 : Type := ℝ × ℝ × ℝ × ℝ

/-- Single-point third-order jet `(t, u, u̇, ü, u⃛) ∈ ℝ⁵`. -/
abbrev PtJet3 : Type := ℝ × ℝ × ℝ × ℝ × ℝ

/-- Two-point first-order jet `((t, u, u̇), (t⁻, u⁻, u̇⁻))` carrying delay Lagrangians. -/
abbrev LagJet : Type := PtJet1 × PtJet1

/-- Three-point first-order jet `((t⁺, u⁺, u̇⁺), (t, u, u̇), (t⁻, u⁻, u̇⁻))` carrying differential
first integrals. -/
abbrev DiffIntJet : Type := PtJet1 × PtJet1 × PtJet1

/-- Two-point second-order jet `((t, u, u̇, ü), (t⁻, u⁻, u̇⁻, ü⁻))` carrying difference first
integrals. -/
abbrev DiffceIntJet : Type := PtJet2 × PtJet2

/-- Three-point second-order jet `((t⁺, u⁺, u̇⁺, ü⁺), (t, u, u̇, ü), (t⁻, u⁻, u̇⁻, ü⁻))` carrying
second-order DODEs with two delays. -/
abbrev DODEJet : Type := PtJet2 × PtJet2 × PtJet2

/-- Forgetful projection `PtJet2 → PtJet1` dropping the acceleration slot. -/
def ptJet2To1 (q : PtJet2) : PtJet1 := (q.1, q.2.1, q.2.2.1)

lemma ptJet2To1_def (q : PtJet2) : ptJet2To1 q = (q.1, q.2.1, q.2.2.1) := by rfl

@[simp] lemma ptJet2To1_mk (t u v a : ℝ) : ptJet2To1 (t, u, v, a) = (t, u, v) := by rfl

/-- Projection from `DODEJet` to `DiffIntJet`. -/
def dodeToDiffInt (z : DODEJet) : DiffIntJet :=
  (ptJet2To1 z.1, ptJet2To1 z.2.1, ptJet2To1 z.2.2)

lemma dodeToDiffInt_def (z : DODEJet) :
    dodeToDiffInt z = (ptJet2To1 z.1, ptJet2To1 z.2.1, ptJet2To1 z.2.2) := by rfl

@[simp] lemma dodeToDiffInt_mk (qp q qm : PtJet2) :
    dodeToDiffInt (qp, q, qm) = (ptJet2To1 qp, ptJet2To1 q, ptJet2To1 qm) := by rfl

/-- Projection from `DODEJet` to the unshifted Lagrangian jet `(q, q⁻)`. -/
def dodeToLag (z : DODEJet) : LagJet := (ptJet2To1 z.2.1, ptJet2To1 z.2.2)

lemma dodeToLag_def (z : DODEJet) : dodeToLag z = (ptJet2To1 z.2.1, ptJet2To1 z.2.2) := by rfl

@[simp] lemma dodeToLag_mk (qp q qm : PtJet2) :
    dodeToLag (qp, q, qm) = (ptJet2To1 q, ptJet2To1 qm) := by rfl

/-- Projection from `DODEJet` to the right-shifted Lagrangian jet `(q⁺, q)`. -/
def dodeToLagPlus (z : DODEJet) : LagJet := (ptJet2To1 z.1, ptJet2To1 z.2.1)

lemma dodeToLagPlus_def (z : DODEJet) :
    dodeToLagPlus z = (ptJet2To1 z.1, ptJet2To1 z.2.1) := by rfl

@[simp] lemma dodeToLagPlus_mk (qp q qm : PtJet2) :
    dodeToLagPlus (qp, q, qm) = (ptJet2To1 qp, ptJet2To1 q) := by rfl

/-! ### 2. Shift operators, trajectory jet lifts, and two-delay DODEs -/

/-- Right shift operator `S₊(f)(t) = f(t + τ)` on functions of `ℝ`. -/
def shiftPlus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t + τ)

/-- Left shift operator `S₋(f)(t) = f(t - τ)` on functions of `ℝ`. -/
def shiftMinus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - τ)

lemma shiftPlus_def (τ : ℝ) (f : ℝ → ℝ) : shiftPlus τ f = fun t ↦ f (t + τ) := by rfl
lemma shiftMinus_def (τ : ℝ) (f : ℝ → ℝ) : shiftMinus τ f = fun t ↦ f (t - τ) := by rfl

@[simp] lemma shiftPlus_apply (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : shiftPlus τ f t = f (t + τ) := by rfl
@[simp] lemma shiftMinus_apply (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : shiftMinus τ f t = f (t - τ) := by rfl

@[simp] lemma shiftPlus_comp_shiftMinus (τ : ℝ) (f : ℝ → ℝ) :
    shiftPlus τ (shiftMinus τ f) = f := by ext t; simp

@[simp] lemma shiftMinus_comp_shiftPlus (τ : ℝ) (f : ℝ → ℝ) :
    shiftMinus τ (shiftPlus τ f) = f := by ext t; simp

lemma shiftPlus_shiftMinus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftPlus τ (shiftMinus τ f) t = f t := by simp

lemma shiftMinus_shiftPlus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftMinus τ (shiftPlus τ f) t = f t := by simp

/-- First-order single-point jet `(t, u(t), u'(t))` of a scalar curve `u : ℝ → ℝ`. -/
noncomputable def curveJet1 (u : ℝ → ℝ) (t : ℝ) : PtJet1 := (t, u t, deriv u t)

/-- Second-order single-point jet `(t, u(t), u'(t), u''(t))` of a scalar curve `u : ℝ → ℝ`. -/
noncomputable def curveJet2 (u : ℝ → ℝ) (t : ℝ) : PtJet2 :=
  (t, u t, deriv u t, deriv (deriv u) t)

lemma curveJet1_def (u : ℝ → ℝ) (t : ℝ) : curveJet1 u t = (t, u t, deriv u t) := by rfl

lemma curveJet2_def (u : ℝ → ℝ) (t : ℝ) :
    curveJet2 u t = (t, u t, deriv u t, deriv (deriv u) t) := by rfl

@[simp] lemma ptJet2To1_curveJet2 (u : ℝ → ℝ) (t : ℝ) :
    ptJet2To1 (curveJet2 u t) = curveJet1 u t := by rfl

/-- Two-point first-order jet `((t, u(t), u'(t)), (t - τ, u(t - τ), u'(t - τ)))` of `u`. -/
noncomputable def curveLagJet (u : ℝ → ℝ) (τ t : ℝ) : LagJet :=
  (curveJet1 u t, curveJet1 u (t - τ))

/-- Three-point first-order jet of `u` at `(t + τ, t, t - τ)`. -/
noncomputable def curveDiffIntJet (u : ℝ → ℝ) (τ t : ℝ) : DiffIntJet :=
  (curveJet1 u (t + τ), curveJet1 u t, curveJet1 u (t - τ))

/-- Two-point second-order jet of `u` at `(t, t - τ)`. -/
noncomputable def curveDiffceIntJet (u : ℝ → ℝ) (τ t : ℝ) : DiffceIntJet :=
  (curveJet2 u t, curveJet2 u (t - τ))

/-- Three-point second-order jet of `u` at `(t + τ, t, t - τ)`. -/
noncomputable def curveDODEJet (u : ℝ → ℝ) (τ t : ℝ) : DODEJet :=
  (curveJet2 u (t + τ), curveJet2 u t, curveJet2 u (t - τ))

lemma curveLagJet_def (u : ℝ → ℝ) (τ t : ℝ) :
    curveLagJet u τ t = (curveJet1 u t, curveJet1 u (t - τ)) := by rfl

lemma curveDiffIntJet_def (u : ℝ → ℝ) (τ t : ℝ) :
    curveDiffIntJet u τ t = (curveJet1 u (t + τ), curveJet1 u t, curveJet1 u (t - τ)) := by rfl

lemma curveDiffceIntJet_def (u : ℝ → ℝ) (τ t : ℝ) :
    curveDiffceIntJet u τ t = (curveJet2 u t, curveJet2 u (t - τ)) := by rfl

lemma curveDODEJet_def (u : ℝ → ℝ) (τ t : ℝ) :
    curveDODEJet u τ t = (curveJet2 u (t + τ), curveJet2 u t, curveJet2 u (t - τ)) := by rfl

@[simp] lemma dodeToDiffInt_curveDODEJet (u : ℝ → ℝ) (τ t : ℝ) :
    dodeToDiffInt (curveDODEJet u τ t) = curveDiffIntJet u τ t := by rfl

@[simp] lemma dodeToLag_curveDODEJet (u : ℝ → ℝ) (τ t : ℝ) :
    dodeToLag (curveDODEJet u τ t) = curveLagJet u τ t := by rfl

@[simp] lemma dodeToLagPlus_curveDODEJet (u : ℝ → ℝ) (τ t : ℝ) :
    dodeToLagPlus (curveDODEJet u τ t) = curveLagJet u τ (t + τ) := by
  simp [curveDODEJet_def, curveLagJet_def]

@[simp] lemma curveDiffceIntJet_shift (u : ℝ → ℝ) (τ t : ℝ) :
    curveDiffceIntJet u τ (t + τ) = (curveJet2 u (t + τ), curveJet2 u t) := by
  simp [curveDiffceIntJet_def]

/-- Explicit solved-form two-delay second-order DODE residual `ü⁺ - F(q⁺₁, q, q⁻)`. -/
def explicitDODE (F : PtJet1 × PtJet2 × PtJet2 → ℝ) (z : DODEJet) : ℝ :=
  z.1.2.2.2 - F (ptJet2To1 z.1, z.2.1, z.2.2)

lemma explicitDODE_def (F : PtJet1 × PtJet2 × PtJet2 → ℝ) (z : DODEJet) :
    explicitDODE F z = z.1.2.2.2 - F (ptJet2To1 z.1, z.2.1, z.2.2) := by rfl

@[simp] lemma explicitDODE_mk (F : PtJet1 × PtJet2 × PtJet2 → ℝ) (qp q qm : PtJet2) :
    explicitDODE F (qp, q, qm) = qp.2.2.2 - F (ptJet2To1 qp, q, qm) := by rfl

/-- Two-delay nondegeneracy condition `(∂F/∂u⁻)² + (∂F/∂u̇⁻)² + (∂F/∂ü⁻)² ≢ 0`. -/
def IsTwoDelayExplicitRHS (F : PtJet1 × PtJet2 × PtJet2 → ℝ) : Prop :=
  ∃ w : PtJet1 × PtJet2 × PtJet2,
    let qm := w.2.2
    (deriv (fun y ↦ F (w.1, w.2.1, (qm.1, y, qm.2.2.1, qm.2.2.2))) qm.2.1) ^ 2 +
      (deriv (fun v ↦ F (w.1, w.2.1, (qm.1, qm.2.1, v, qm.2.2.2))) qm.2.2.1) ^ 2 +
      (deriv (fun a ↦ F (w.1, w.2.1, (qm.1, qm.2.1, qm.2.2.1, a))) qm.2.2.2) ^ 2 ≠ 0

lemma isTwoDelayExplicitRHS_def (F : PtJet1 × PtJet2 × PtJet2 → ℝ) :
    IsTwoDelayExplicitRHS F = ∃ w : PtJet1 × PtJet2 × PtJet2,
      let qm := w.2.2
      (deriv (fun y ↦ F (w.1, w.2.1, (qm.1, y, qm.2.2.1, qm.2.2.2))) qm.2.1) ^ 2 +
        (deriv (fun v ↦ F (w.1, w.2.1, (qm.1, qm.2.1, v, qm.2.2.2))) qm.2.2.1) ^ 2 +
        (deriv (fun a ↦ F (w.1, w.2.1, (qm.1, qm.2.1, qm.2.2.1, a))) qm.2.2.2) ^ 2 ≠ 0 := by
  rfl

/-- Predicate that a curve `u : ℝ → ℝ` satisfies the three-point second-order DODE `Δ = 0` with
constant delay `τ` at every `t ∈ S`. -/
def IsDODESolutionOn (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ S, Δ (curveDODEJet u τ t) = 0

lemma isDODESolutionOn_def (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ) (u : ℝ → ℝ) :
    IsDODESolutionOn Δ τ S u = ∀ t ∈ S, Δ (curveDODEJet u τ t) = 0 := by rfl

@[simp] lemma isDODESolutionOn_iff (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ) (u : ℝ → ℝ) :
    IsDODESolutionOn Δ τ S u ↔ ∀ t ∈ S, Δ (curveDODEJet u τ t) = 0 := by rfl

/-- Standard retarded presentation `ü(t) = F((t, u(t), u'(t)), q(t - τ), q(t - 2τ))` on `S`. -/
def IsStandardTwoDelaySolOn (F : PtJet1 × PtJet2 × PtJet2 → ℝ) (τ : ℝ) (S : Set ℝ)
    (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ S, deriv (deriv u) t =
    F (curveJet1 u t, curveJet2 u (t - τ), curveJet2 u (t - 2 * τ))

lemma isStandardTwoDelaySolOn_def (F : PtJet1 × PtJet2 × PtJet2 → ℝ) (τ : ℝ) (S : Set ℝ)
    (u : ℝ → ℝ) :
    IsStandardTwoDelaySolOn F τ S u = ∀ t ∈ S, deriv (deriv u) t =
      F (curveJet1 u t, curveJet2 u (t - τ), curveJet2 u (t - 2 * τ)) := by rfl

@[simp] lemma isStandardTwoDelaySolOn_iff (F : PtJet1 × PtJet2 × PtJet2 → ℝ) (τ : ℝ) (S : Set ℝ)
    (u : ℝ → ℝ) :
    IsStandardTwoDelaySolOn F τ S u ↔ ∀ t ∈ S, deriv (deriv u) t =
      F (curveJet1 u t, curveJet2 u (t - τ), curveJet2 u (t - 2 * τ)) := by rfl

/-- Equivalence of the symmetric `(t + τ, t, t - τ)` DODE form on `S` and the standard retarded
`(t, t - τ, t - 2τ)` DODE form on `(· + τ) '' S`. -/
theorem isDODESolutionOn_explicit_iff_standard (F : PtJet1 × PtJet2 × PtJet2 → ℝ) (τ : ℝ)
    (S : Set ℝ) (u : ℝ → ℝ) :
    IsDODESolutionOn (explicitDODE F) τ S u ↔
      IsStandardTwoDelaySolOn F τ ((fun s ↦ s + τ) '' S) u := by
  simp only [isDODESolutionOn_iff, isStandardTwoDelaySolOn_iff, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
  have h1 : t + τ - τ = t := by ring
  have h2 : t + τ - 2 * τ = t - τ := by ring
  simp only [explicitDODE_def, curveDODEJet_def, curveJet2_def, ptJet2To1_mk, h1, h2, sub_eq_zero]
  exact Iff.rfl

/-- Initial history condition on `[t₀ - 2τ, t₀]` prescribing `u`, `u'`, and `u''` from `φ`. -/
def SatisfiesTwoDelayIVP (φ : ℝ → ℝ) (t₀ τ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (t₀ - 2 * τ) t₀,
    u t = φ t ∧ deriv u t = deriv φ t ∧ deriv (deriv u) t = deriv (deriv φ) t

lemma satisfiesTwoDelayIVP_def (φ : ℝ → ℝ) (t₀ τ : ℝ) (u : ℝ → ℝ) :
    SatisfiesTwoDelayIVP φ t₀ τ u = ∀ t ∈ Set.Icc (t₀ - 2 * τ) t₀,
      u t = φ t ∧ deriv u t = deriv φ t ∧ deriv (deriv u) t = deriv (deriv φ) t := by rfl

@[simp] lemma satisfiesTwoDelayIVP_iff (φ : ℝ → ℝ) (t₀ τ : ℝ) (u : ℝ → ℝ) :
    SatisfiesTwoDelayIVP φ t₀ τ u ↔ ∀ t ∈ Set.Icc (t₀ - 2 * τ) t₀,
      u t = φ t ∧ deriv u t = deriv φ t ∧ deriv (deriv u) t = deriv (deriv φ) t := by rfl

/-! ### 3. Partial derivatives of delay Lagrangians and split total derivatives -/

/-- Partial derivative `∂L/∂t` of a delay Lagrangian `L(q, q⁻)` with respect to `t`. -/
noncomputable def lagPartialT (L : LagJet → ℝ) (p : LagJet) : ℝ :=
  deriv (fun s ↦ L ((s, p.1.2.1, p.1.2.2), p.2)) p.1.1

/-- Partial derivative `∂L/∂u` of a delay Lagrangian `L(q, q⁻)` with respect to `u`. -/
noncomputable def lagPartialU (L : LagJet → ℝ) (p : LagJet) : ℝ :=
  deriv (fun y ↦ L ((p.1.1, y, p.1.2.2), p.2)) p.1.2.1

/-- Partial derivative `∂L/∂u̇` of a delay Lagrangian `L(q, q⁻)` with respect to `u̇`. -/
noncomputable def lagPartialV (L : LagJet → ℝ) (p : LagJet) : ℝ :=
  deriv (fun w ↦ L ((p.1.1, p.1.2.1, w), p.2)) p.1.2.2

/-- Partial derivative `∂L/∂t⁻` of a delay Lagrangian `L(q, q⁻)` with respect to `t⁻`. -/
noncomputable def lagPartialTm (L : LagJet → ℝ) (p : LagJet) : ℝ :=
  deriv (fun s ↦ L (p.1, (s, p.2.2.1, p.2.2.2))) p.2.1

/-- Partial derivative `∂L/∂u⁻` of a delay Lagrangian `L(q, q⁻)` with respect to `u⁻`. -/
noncomputable def lagPartialUm (L : LagJet → ℝ) (p : LagJet) : ℝ :=
  deriv (fun y ↦ L (p.1, (p.2.1, y, p.2.2.2))) p.2.2.1

/-- Partial derivative `∂L/∂u̇⁻` of a delay Lagrangian `L(q, q⁻)` with respect to `u̇⁻`. -/
noncomputable def lagPartialVm (L : LagJet → ℝ) (p : LagJet) : ℝ :=
  deriv (fun w ↦ L (p.1, (p.2.1, p.2.2.1, w))) p.2.2.2

section LagPartialDefs
variable (L : LagJet → ℝ) (p : LagJet)
lemma lagPartialT_def :
    lagPartialT L p = deriv (fun s ↦ L ((s, p.1.2.1, p.1.2.2), p.2)) p.1.1 := by rfl
lemma lagPartialU_def :
    lagPartialU L p = deriv (fun y ↦ L ((p.1.1, y, p.1.2.2), p.2)) p.1.2.1 := by rfl
lemma lagPartialV_def :
    lagPartialV L p = deriv (fun w ↦ L ((p.1.1, p.1.2.1, w), p.2)) p.1.2.2 := by rfl
lemma lagPartialTm_def :
    lagPartialTm L p = deriv (fun s ↦ L (p.1, (s, p.2.2.1, p.2.2.2))) p.2.1 := by rfl
lemma lagPartialUm_def :
    lagPartialUm L p = deriv (fun y ↦ L (p.1, (p.2.1, y, p.2.2.2))) p.2.2.1 := by rfl
lemma lagPartialVm_def :
    lagPartialVm L p = deriv (fun w ↦ L (p.1, (p.2.1, p.2.2.1, w))) p.2.2.2 := by rfl
end LagPartialDefs

section LagPartialFDeriv
variable {L : LagJet → ℝ} {p : LagJet}

lemma lagPartialT_eq_fderiv (hL : DifferentiableAt ℝ L p) :
    lagPartialT L p = fderiv ℝ L p ((1, 0, 0), (0, 0, 0)) := by
  rcases p with ⟨⟨t, u, v⟩, qm⟩
  have hm : HasDerivAt (fun s : ℝ ↦ (((s, u, v) : PtJet1), qm)) ((1, 0, 0), (0, 0, 0)) t :=
    HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (u, v)))
      (hasDerivAt_const t qm)
  exact (hL.hasFDerivAt.comp_hasDerivAt t hm).deriv

lemma lagPartialU_eq_fderiv (hL : DifferentiableAt ℝ L p) :
    lagPartialU L p = fderiv ℝ L p ((0, 1, 0), (0, 0, 0)) := by
  rcases p with ⟨⟨t, u, v⟩, qm⟩
  have hm : HasDerivAt (fun y : ℝ ↦ (((t, y, v) : PtJet1), qm)) ((0, 1, 0), (0, 0, 0)) u :=
    HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_const u t)
      (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u v))) (hasDerivAt_const u qm)
  exact (hL.hasFDerivAt.comp_hasDerivAt u hm).deriv

lemma lagPartialV_eq_fderiv (hL : DifferentiableAt ℝ L p) :
    lagPartialV L p = fderiv ℝ L p ((0, 0, 1), (0, 0, 0)) := by
  rcases p with ⟨⟨t, u, v⟩, qm⟩
  have hm : HasDerivAt (fun w : ℝ ↦ (((t, u, w) : PtJet1), qm)) ((0, 0, 1), (0, 0, 0)) v :=
    HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_const v t)
      (HasDerivAt.prodMk (hasDerivAt_const v u) (hasDerivAt_id v))) (hasDerivAt_const v qm)
  exact (hL.hasFDerivAt.comp_hasDerivAt v hm).deriv

lemma lagPartialTm_eq_fderiv (hL : DifferentiableAt ℝ L p) :
    lagPartialTm L p = fderiv ℝ L p ((0, 0, 0), (1, 0, 0)) := by
  rcases p with ⟨q, ⟨tm, um, vm⟩⟩
  have hm : HasDerivAt (fun s : ℝ ↦ (q, ((s, um, vm) : PtJet1))) ((0, 0, 0), (1, 0, 0)) tm :=
    HasDerivAt.prodMk (hasDerivAt_const tm q)
      (HasDerivAt.prodMk (hasDerivAt_id tm) (hasDerivAt_const tm (um, vm)))
  exact (hL.hasFDerivAt.comp_hasDerivAt tm hm).deriv

lemma lagPartialUm_eq_fderiv (hL : DifferentiableAt ℝ L p) :
    lagPartialUm L p = fderiv ℝ L p ((0, 0, 0), (0, 1, 0)) := by
  rcases p with ⟨q, ⟨tm, um, vm⟩⟩
  have hm : HasDerivAt (fun y : ℝ ↦ (q, ((tm, y, vm) : PtJet1))) ((0, 0, 0), (0, 1, 0)) um :=
    HasDerivAt.prodMk (hasDerivAt_const um q)
      (HasDerivAt.prodMk (hasDerivAt_const um tm)
        (HasDerivAt.prodMk (hasDerivAt_id um) (hasDerivAt_const um vm)))
  exact (hL.hasFDerivAt.comp_hasDerivAt um hm).deriv

lemma lagPartialVm_eq_fderiv (hL : DifferentiableAt ℝ L p) :
    lagPartialVm L p = fderiv ℝ L p ((0, 0, 0), (0, 0, 1)) := by
  rcases p with ⟨q, ⟨tm, um, vm⟩⟩
  have hm : HasDerivAt (fun w : ℝ ↦ (q, ((tm, um, w) : PtJet1))) ((0, 0, 0), (0, 0, 1)) vm :=
    HasDerivAt.prodMk (hasDerivAt_const vm q)
      (HasDerivAt.prodMk (hasDerivAt_const vm tm)
        (HasDerivAt.prodMk (hasDerivAt_const vm um) (hasDerivAt_id vm)))
  exact (hL.hasFDerivAt.comp_hasDerivAt vm hm).deriv

/-- Coordinate expansion of the Fréchet derivative of a differentiable delay Lagrangian `L`. -/
theorem fderiv_lagJet_eq (hL : DifferentiableAt ℝ L p) (dq dqm : PtJet1) :
    fderiv ℝ L p (dq, dqm) =
      dq.1 * lagPartialT L p + dq.2.1 * lagPartialU L p + dq.2.2 * lagPartialV L p +
        dqm.1 * lagPartialTm L p + dqm.2.1 * lagPartialUm L p + dqm.2.2 * lagPartialVm L p := by
  have hd : (dq, dqm) =
      dq.1 • (((1, 0, 0) : PtJet1), ((0, 0, 0) : PtJet1)) +
      dq.2.1 • (((0, 1, 0) : PtJet1), ((0, 0, 0) : PtJet1)) +
      dq.2.2 • (((0, 0, 1) : PtJet1), ((0, 0, 0) : PtJet1)) +
      dqm.1 • (((0, 0, 0) : PtJet1), ((1, 0, 0) : PtJet1)) +
      dqm.2.1 • (((0, 0, 0) : PtJet1), ((0, 1, 0) : PtJet1)) +
      dqm.2.2 • (((0, 0, 0) : PtJet1), ((0, 0, 1) : PtJet1)) := by
    rcases dq with ⟨_, _, _⟩
    rcases dqm with ⟨_, _, _⟩
    simp
  conv_lhs => rw [hd]
  simp only [map_add, map_smul, smul_eq_mul, lagPartialT_eq_fderiv hL, lagPartialU_eq_fderiv hL,
    lagPartialV_eq_fderiv hL, lagPartialTm_eq_fderiv hL, lagPartialUm_eq_fderiv hL,
    lagPartialVm_eq_fderiv hL]
end LagPartialFDeriv

/-- Genuine first-order single-delay nondegeneracy `(∂L/∂u)² + (∂L/∂u̇)² ≢ 0` and
`(∂L/∂u⁻)² + (∂L/∂u̇⁻)² ≢ 0`. -/
def IsNonDegenerateDelayLagrangian (L : LagJet → ℝ) : Prop :=
  (∃ p : LagJet, (lagPartialU L p) ^ 2 + (lagPartialV L p) ^ 2 ≠ 0) ∧
    (∃ p : LagJet, (lagPartialUm L p) ^ 2 + (lagPartialVm L p) ^ 2 ≠ 0)

lemma isNonDegenerateDelayLagrangian_def (L : LagJet → ℝ) :
    IsNonDegenerateDelayLagrangian L =
      ((∃ p : LagJet, (lagPartialU L p) ^ 2 + (lagPartialV L p) ^ 2 ≠ 0) ∧
        (∃ p : LagJet, (lagPartialUm L p) ^ 2 + (lagPartialVm L p) ^ 2 ≠ 0)) := by rfl

/-- Total-derivative tangent vector `(1, u̇, ü) ∈ PtJet1` determined by `q = (t, u, u̇, ü)`. -/
def dtTangent1 (q : PtJet2) : PtJet1 := (1, q.2.2.1, q.2.2.2)

lemma dtTangent1_def (q : PtJet2) : dtTangent1 q = (1, q.2.2.1, q.2.2.2) := by rfl

@[simp] lemma dtTangent1_mk (t u v a : ℝ) : dtTangent1 (t, u, v, a) = (1, v, a) := by rfl

/-- Single-point total derivative `D_t A(t, u, u̇) = ∂_t A + u̇ ∂_u A` on base functions. -/
noncomputable def totalDerivPt1 (A : ℝ × ℝ → ℝ) (t u v : ℝ) : ℝ :=
  fderiv ℝ A (t, u) (1, v)

lemma totalDerivPt1_def (A : ℝ × ℝ → ℝ) (t u v : ℝ) :
    totalDerivPt1 A t u v = fderiv ℝ A (t, u) (1, v) := by rfl

@[simp] lemma totalDerivPt1_const (c t u v : ℝ) : totalDerivPt1 (fun _ ↦ c) t u v = 0 := by
  simp [totalDerivPt1_def]

/-- Total derivative `D̄(M)` of a two-point first-order jet function `M : LagJet → ℝ` evaluated at
`(q, q⁻) : DiffceIntJet`. -/
noncomputable def totalDerivLag (M : LagJet → ℝ) (w : DiffceIntJet) : ℝ :=
  fderiv ℝ M (ptJet2To1 w.1, ptJet2To1 w.2) (dtTangent1 w.1, dtTangent1 w.2)

lemma totalDerivLag_def (M : LagJet → ℝ) (w : DiffceIntJet) :
    totalDerivLag M w =
      fderiv ℝ M (ptJet2To1 w.1, ptJet2To1 w.2) (dtTangent1 w.1, dtTangent1 w.2) := by rfl

/-- Pointwise differentiation operator `D_{t⁺}` on `DiffIntJet` functions. -/
noncomputable def derivTPlus (I : DiffIntJet → ℝ) (z : DODEJet) : ℝ :=
  fderiv ℝ I (dodeToDiffInt z) (dtTangent1 z.1, 0, 0)

/-- Pointwise differentiation operator `D_t` on `DiffIntJet` functions. -/
noncomputable def derivTMid (I : DiffIntJet → ℝ) (z : DODEJet) : ℝ :=
  fderiv ℝ I (dodeToDiffInt z) (0, dtTangent1 z.2.1, 0)

/-- Pointwise differentiation operator `D_{t⁻}` on `DiffIntJet` functions. -/
noncomputable def derivTMinus (I : DiffIntJet → ℝ) (z : DODEJet) : ℝ :=
  fderiv ℝ I (dodeToDiffInt z) (0, 0, dtTangent1 z.2.2)

/-- Combined total derivative `D̄ = D_{t⁻} + D_t + D_{t⁺}` on `DiffIntJet` functions. -/
noncomputable def totalDerivBar (I : DiffIntJet → ℝ) (z : DODEJet) : ℝ :=
  fderiv ℝ I (dodeToDiffInt z) (dtTangent1 z.1, dtTangent1 z.2.1, dtTangent1 z.2.2)

lemma derivTPlus_def (I : DiffIntJet → ℝ) (z : DODEJet) :
    derivTPlus I z = fderiv ℝ I (dodeToDiffInt z) (dtTangent1 z.1, 0, 0) := by rfl

lemma derivTMid_def (I : DiffIntJet → ℝ) (z : DODEJet) :
    derivTMid I z = fderiv ℝ I (dodeToDiffInt z) (0, dtTangent1 z.2.1, 0) := by rfl

lemma derivTMinus_def (I : DiffIntJet → ℝ) (z : DODEJet) :
    derivTMinus I z = fderiv ℝ I (dodeToDiffInt z) (0, 0, dtTangent1 z.2.2) := by rfl

lemma totalDerivBar_def (I : DiffIntJet → ℝ) (z : DODEJet) :
    totalDerivBar I z =
      fderiv ℝ I (dodeToDiffInt z) (dtTangent1 z.1, dtTangent1 z.2.1, dtTangent1 z.2.2) := by rfl

@[simp] lemma totalDerivBar_const (c : ℝ) (z : DODEJet) :
    totalDerivBar (fun _ ↦ c) z = 0 := by simp [totalDerivBar_def]

@[simp] lemma totalDerivBar_zero (z : DODEJet) :
    totalDerivBar (0 : DiffIntJet → ℝ) z = 0 := by simp [totalDerivBar_def]

/-- Split decomposition `D̄(I) = D_{t⁻}(I) + D_t(I) + D_{t⁺}(I)` of the total derivative. -/
theorem totalDerivBar_eq_add_splits (I : DiffIntJet → ℝ) (z : DODEJet) :
    totalDerivBar I z = derivTMinus I z + derivTMid I z + derivTPlus I z := by
  have hd : (dtTangent1 z.1, dtTangent1 z.2.1, dtTangent1 z.2.2) =
      ((0 : PtJet1), (0 : PtJet1), dtTangent1 z.2.2) +
      ((0 : PtJet1), dtTangent1 z.2.1, (0 : PtJet1)) +
      (dtTangent1 z.1, (0 : PtJet1), (0 : PtJet1)) := by simp
  rw [totalDerivBar_def, derivTMinus_def, derivTMid_def, derivTPlus_def]
  conv_lhs => rw [hd]
  rw [map_add, map_add]

theorem totalDerivBar_sub {I₁ I₂ : DiffIntJet → ℝ} {z : DODEJet}
    (h₁ : DifferentiableAt ℝ I₁ (dodeToDiffInt z))
    (h₂ : DifferentiableAt ℝ I₂ (dodeToDiffInt z)) :
    totalDerivBar (fun r ↦ I₁ r - I₂ r) z = totalDerivBar I₁ z - totalDerivBar I₂ z := by
  rw [totalDerivBar_def, totalDerivBar_def, totalDerivBar_def, fderiv_fun_sub h₁ h₂, sub_apply]

theorem totalDerivBar_add {I₁ I₂ : DiffIntJet → ℝ} {z : DODEJet}
    (h₁ : DifferentiableAt ℝ I₁ (dodeToDiffInt z))
    (h₂ : DifferentiableAt ℝ I₂ (dodeToDiffInt z)) :
    totalDerivBar (fun r ↦ I₁ r + I₂ r) z = totalDerivBar I₁ z + totalDerivBar I₂ z := by
  rw [totalDerivBar_def, totalDerivBar_def, totalDerivBar_def, fderiv_fun_add h₁ h₂, add_apply]

/-- Derivative of `curveJet1 u` along a twice-differentiable curve `u : ℝ → ℝ`. -/
theorem hasDerivAt_curveJet1 {u : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hu' : DifferentiableAt ℝ (deriv u) t) :
    HasDerivAt (curveJet1 u) (dtTangent1 (curveJet2 u t)) t := by
  rw [show curveJet1 u = fun s ↦ (s, u s, deriv u s) by rfl,
    show dtTangent1 (curveJet2 u t) = (1, deriv u t, deriv (deriv u) t) by rfl]
  exact HasDerivAt.prodMk (hasDerivAt_id t) (HasDerivAt.prodMk hu.hasDerivAt hu'.hasDerivAt)

/-- Chain rule identifying `D̄(I)` with the ordinary time derivative along any `C²` trajectory with
constant delay `τ`. -/
theorem hasDerivAt_curveDiffIntJet_comp {I : DiffIntJet → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (hu_p : DifferentiableAt ℝ u (t + τ)) (hu'_p : DifferentiableAt ℝ (deriv u) (t + τ))
    (hu_0 : DifferentiableAt ℝ u t) (hu'_0 : DifferentiableAt ℝ (deriv u) t)
    (hu_m : DifferentiableAt ℝ u (t - τ)) (hu'_m : DifferentiableAt ℝ (deriv u) (t - τ))
    (hI : DifferentiableAt ℝ I (curveDiffIntJet u τ t)) :
    HasDerivAt (fun s ↦ I (curveDiffIntJet u τ s)) (totalDerivBar I (curveDODEJet u τ t)) t := by
  have hp : HasDerivAt (fun s ↦ curveJet1 u (s + τ)) (dtTangent1 (curveJet2 u (t + τ))) t := by
    have hshift : HasDerivAt (fun s : ℝ ↦ s + τ) 1 t := (hasDerivAt_id' t).add_const τ
    simpa [Function.comp_def] using (hasDerivAt_curveJet1 hu_p hu'_p).scomp t hshift
  have h0 : HasDerivAt (curveJet1 u) (dtTangent1 (curveJet2 u t)) t :=
    hasDerivAt_curveJet1 hu_0 hu'_0
  have hm : HasDerivAt (fun s ↦ curveJet1 u (s - τ)) (dtTangent1 (curveJet2 u (t - τ))) t := by
    have hshift : HasDerivAt (fun s : ℝ ↦ s - τ) 1 t := (hasDerivAt_id' t).sub_const τ
    simpa [Function.comp_def] using (hasDerivAt_curveJet1 hu_m hu'_m).scomp t hshift
  have hjet : HasDerivAt (curveDiffIntJet u τ)
      (dtTangent1 (curveJet2 u (t + τ)), dtTangent1 (curveJet2 u t),
        dtTangent1 (curveJet2 u (t - τ))) t :=
    HasDerivAt.prodMk hp (HasDerivAt.prodMk h0 hm)
  have hres := hI.hasFDerivAt.comp_hasDerivAt t hjet
  rw [totalDerivBar_def, dodeToDiffInt_curveDODEJet, curveDODEJet_def]
  exact hres

/-- Forward-shift difference `(S₊ - 1) P` of a `LagJet` quantity evaluated on `DiffIntJet`. -/
def shiftDiffLag (P : LagJet → ℝ) (r : DiffIntJet) : ℝ := P (r.1, r.2.1) - P (r.2.1, r.2.2)

lemma shiftDiffLag_def (P : LagJet → ℝ) (r : DiffIntJet) :
    shiftDiffLag P r = P (r.1, r.2.1) - P (r.2.1, r.2.2) := by rfl

@[simp] lemma shiftDiffLag_mk (P : LagJet → ℝ) (qp q qm : PtJet1) :
    shiftDiffLag P (qp, q, qm) = P (qp, q) - P (q, qm) := by rfl

@[simp] lemma shiftDiffLag_curve (P : LagJet → ℝ) (u : ℝ → ℝ) (τ t : ℝ) :
    shiftDiffLag P (curveDiffIntJet u τ t) =
      P (curveLagJet u τ (t + τ)) - P (curveLagJet u τ t) := by
  simp [shiftDiffLag_def, curveDiffIntJet_def, curveLagJet_def]

/-- Forward-shift difference `(S₊ - 1) J` of a `DiffceIntJet` quantity evaluated on `DODEJet`. -/
def shiftDiff2 (J : DiffceIntJet → ℝ) (z : DODEJet) : ℝ := J (z.1, z.2.1) - J (z.2.1, z.2.2)

lemma shiftDiff2_def (J : DiffceIntJet → ℝ) (z : DODEJet) :
    shiftDiff2 J z = J (z.1, z.2.1) - J (z.2.1, z.2.2) := by rfl

@[simp] lemma shiftDiff2_mk (J : DiffceIntJet → ℝ) (qp q qm : PtJet2) :
    shiftDiff2 J (qp, q, qm) = J (qp, q) - J (q, qm) := by rfl

@[simp] lemma shiftDiff2_curve (J : DiffceIntJet → ℝ) (u : ℝ → ℝ) (τ t : ℝ) :
    shiftDiff2 J (curveDODEJet u τ t) =
      J (curveDiffceIntJet u τ (t + τ)) - J (curveDiffceIntJet u τ t) := by
  simp [shiftDiff2_def, curveDODEJet_def, curveDiffceIntJet_def]

/-! ### 4. Lie point symmetry generators and multi-point prolongations -/

/-- Scalar `ξ(t, u)` component of a planar point vector field `X : Manifold.PointVectorField 1`. -/
def xiCoeff (X : Manifold.PointVectorField 1) (t u : ℝ) : ℝ := X.xi t (fun _ ↦ u)

/-- Scalar `η(t, u)` component of a planar point vector field `X : Manifold.PointVectorField 1`. -/
def etaCoeff (X : Manifold.PointVectorField 1) (t u : ℝ) : ℝ := X.eta t (fun _ ↦ u) 0

/-- Constructor building `Manifold.PointVectorField 1` from scalar components `ξ(t, u)` and
`η(t, u)`. -/
def mkPointSymmetry (ξ η : ℝ → ℝ → ℝ) : Manifold.PointVectorField 1 where
  xi t x := ξ t (x 0)
  eta t x _ := η t (x 0)

lemma xiCoeff_def (X : Manifold.PointVectorField 1) (t u : ℝ) :
    xiCoeff X t u = X.xi t (fun _ ↦ u) := by rfl

lemma etaCoeff_def (X : Manifold.PointVectorField 1) (t u : ℝ) :
    etaCoeff X t u = X.eta t (fun _ ↦ u) 0 := by rfl

lemma mkPointSymmetry_def (ξ η : ℝ → ℝ → ℝ) :
    mkPointSymmetry ξ η = ⟨fun t x ↦ ξ t (x 0), fun t x _ ↦ η t (x 0)⟩ := by rfl

@[simp] lemma xiCoeff_mkPointSymmetry (ξ η : ℝ → ℝ → ℝ) (t u : ℝ) :
    xiCoeff (mkPointSymmetry ξ η) t u = ξ t u := by rfl

@[simp] lemma etaCoeff_mkPointSymmetry (ξ η : ℝ → ℝ → ℝ) (t u : ℝ) :
    etaCoeff (mkPointSymmetry ξ η) t u = η t u := by rfl

@[simp] lemma mkPointSymmetry_xiCoeff_etaCoeff (X : Manifold.PointVectorField 1) :
    mkPointSymmetry (xiCoeff X) (etaCoeff X) = X := by
  ext t x i
  · have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun j ↦ congrArg x (Subsingleton.elim _ _)
    simp [mkPointSymmetry_def, xiCoeff_def, hx]
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun j ↦ congrArg x (Subsingleton.elim _ _)
    simp [mkPointSymmetry_def, etaCoeff_def, hx]

/-- Projectable point symmetry predicate (`ξ` depends only on `t`, independent of `u`). -/
def IsProjectableSymmetry (X : Manifold.PointVectorField 1) : Prop :=
  ∀ t u₁ u₂ : ℝ, xiCoeff X t u₁ = xiCoeff X t u₂

lemma isProjectableSymmetry_def (X : Manifold.PointVectorField 1) :
    IsProjectableSymmetry X = ∀ t u₁ u₂ : ℝ, xiCoeff X t u₁ = xiCoeff X t u₂ := by rfl

@[simp] lemma isProjectableSymmetry_iff (X : Manifold.PointVectorField 1) :
    IsProjectableSymmetry X ↔ ∀ t u₁ u₂ : ℝ, xiCoeff X t u₁ = xiCoeff X t u₂ := by rfl

/-- Constructor for projectable point symmetries `ξ(t) ∂_t + η(t, u) ∂_u`. -/
def mkProjectableSymmetry (ξ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) : Manifold.PointVectorField 1 :=
  mkPointSymmetry (fun t _ ↦ ξ t) η

lemma mkProjectableSymmetry_def (ξ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) :
    mkProjectableSymmetry ξ η = mkPointSymmetry (fun t _ ↦ ξ t) η := by rfl

@[simp] lemma xiCoeff_mkProjectableSymmetry (ξ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t u : ℝ) :
    xiCoeff (mkProjectableSymmetry ξ η) t u = ξ t := by rfl

@[simp] lemma etaCoeff_mkProjectableSymmetry (ξ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t u : ℝ) :
    etaCoeff (mkProjectableSymmetry ξ η) t u = η t u := by rfl

lemma isProjectableSymmetry_mkProjectableSymmetry (ξ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) :
    IsProjectableSymmetry (mkProjectableSymmetry ξ η) := fun _ _ _ ↦ rfl

/-- First prolongation coefficient `ζ₁(t, u, u̇) = D_t(η) - u̇ D_t(ξ)` on
`Manifold.PointVectorField 1`. -/
noncomputable def zeta1 (X : Manifold.PointVectorField 1) (t u v : ℝ) : ℝ :=
  X.prolong1Coeff t (fun _ ↦ u) (fun _ ↦ v) 0

/-- Second prolongation coefficient `ζ₂(t, u, u̇, ü) = D_t(ζ₁) - ü D_t(ξ)` on
`Manifold.PointVectorField 1`. -/
noncomputable def zeta2 (X : Manifold.PointVectorField 1) (t u v a : ℝ) : ℝ :=
  X.prolong2Coeff t (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ a) 0

lemma zeta1_def (X : Manifold.PointVectorField 1) (t u v : ℝ) :
    zeta1 X t u v = X.prolong1Coeff t (fun _ ↦ u) (fun _ ↦ v) 0 := by rfl

lemma zeta2_def (X : Manifold.PointVectorField 1) (t u v a : ℝ) :
    zeta2 X t u v a = X.prolong2Coeff t (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ a) 0 := by rfl

private lemma fin1_eq_const (x : Fin 1 → ℝ) : x = fun _ ↦ x 0 :=
  funext fun i ↦ congrArg x (Subsingleton.elim i 0)

/-- Equivalence between `totalDerivPt1` on `ℝ × ℝ` and `Manifold.totalDeriv1` on
`ℝ × (Fin 1 → ℝ)`. -/
theorem totalDeriv1_fin1_eq_totalDerivPt1 (f : ℝ → ℝ → ℝ) (t u v : ℝ) :
    Manifold.totalDeriv1 (fun p : ℝ × (Fin 1 → ℝ) ↦ f p.1 (p.2 0)) t (fun _ ↦ u) (fun _ ↦ v) =
      totalDerivPt1 (fun s : ℝ × ℝ ↦ f s.1 s.2) t u v := by
  let e : (ℝ × (Fin 1 → ℝ)) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.refl ℝ ℝ |>.prodCongr (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have hcomp : (fun p : ℝ × (Fin 1 → ℝ) ↦ f p.1 (p.2 0)) =
      (fun s : ℝ × ℝ ↦ f s.1 s.2) ∘ e := rfl
  rw [Manifold.totalDeriv1_def, totalDerivPt1_def, hcomp,
    e.comp_right_fderiv (x := (t, fun _ ↦ u))]
  rfl

/-- Scalar formula `ζ₁(t, u, u̇) = D_t(η) - u̇ D_t(ξ)` matching standard prolongation. -/
theorem zeta1_eq_totalDerivPt1 (X : Manifold.PointVectorField 1) (t u v : ℝ) :
    zeta1 X t u v = totalDerivPt1 (fun s ↦ etaCoeff X s.1 s.2) t u v -
      v * totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) t u v := by
  have h1 : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.eta p.1 p.2 0) =
      fun p ↦ etaCoeff X p.1 (p.2 0) :=
    funext fun p ↦ by simp [etaCoeff_def, ← fin1_eq_const p.2]
  have h2 : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.xi p.1 p.2) =
      fun p ↦ xiCoeff X p.1 (p.2 0) :=
    funext fun p ↦ by simp [xiCoeff_def, ← fin1_eq_const p.2]
  rw [zeta1_def, Manifold.PointVectorField.prolong1Coeff_def, h1, h2,
    totalDeriv1_fin1_eq_totalDerivPt1, totalDeriv1_fin1_eq_totalDerivPt1]

/-- Single-point first-prolongation tangent vector `(ξ, η, ζ₁) ∈ PtJet1`. -/
noncomputable def chi1 (X : Manifold.PointVectorField 1) (q : PtJet1) : PtJet1 :=
  (xiCoeff X q.1 q.2.1, etaCoeff X q.1 q.2.1, zeta1 X q.1 q.2.1 q.2.2)

/-- Single-point second-prolongation tangent vector `(ξ, η, ζ₁, ζ₂) ∈ PtJet2`. -/
noncomputable def chi2 (X : Manifold.PointVectorField 1) (q : PtJet2) : PtJet2 :=
  (xiCoeff X q.1 q.2.1, etaCoeff X q.1 q.2.1, zeta1 X q.1 q.2.1 q.2.2.1,
    zeta2 X q.1 q.2.1 q.2.2.1 q.2.2.2)

lemma chi1_def (X : Manifold.PointVectorField 1) (q : PtJet1) :
    chi1 X q = (xiCoeff X q.1 q.2.1, etaCoeff X q.1 q.2.1, zeta1 X q.1 q.2.1 q.2.2) := by rfl

lemma chi2_def (X : Manifold.PointVectorField 1) (q : PtJet2) :
    chi2 X q = (xiCoeff X q.1 q.2.1, etaCoeff X q.1 q.2.1, zeta1 X q.1 q.2.1 q.2.2.1,
      zeta2 X q.1 q.2.1 q.2.2.1 q.2.2.2) := by rfl

@[simp] lemma ptJet2To1_chi2 (X : Manifold.PointVectorField 1) (q : PtJet2) :
    ptJet2To1 (chi2 X q) = chi1 X (ptJet2To1 q) := by rfl

/-- Prolonged generator action `X(L)` on a delay Lagrangian `L : LagJet → ℝ`. -/
noncomputable def prolongLag (X : Manifold.PointVectorField 1) (L : LagJet → ℝ) (p : LagJet) : ℝ :=
  fderiv ℝ L p (chi1 X p.1, chi1 X p.2)

lemma prolongLag_def (X : Manifold.PointVectorField 1) (L : LagJet → ℝ) (p : LagJet) :
    prolongLag X L p = fderiv ℝ L p (chi1 X p.1, chi1 X p.2) := by rfl

/-- Coordinate expansion of `prolongLag X L` matching the six-term delayed prolongation formula. -/
theorem prolongLag_eq_coord (X : Manifold.PointVectorField 1) {L : LagJet → ℝ} {p : LagJet}
    (hL : DifferentiableAt ℝ L p) :
    prolongLag X L p =
      xiCoeff X p.1.1 p.1.2.1 * lagPartialT L p +
      xiCoeff X p.2.1 p.2.2.1 * lagPartialTm L p +
      etaCoeff X p.1.1 p.1.2.1 * lagPartialU L p +
      etaCoeff X p.2.1 p.2.2.1 * lagPartialUm L p +
      zeta1 X p.1.1 p.1.2.1 p.1.2.2 * lagPartialV L p +
      zeta1 X p.2.1 p.2.2.1 p.2.2.2 * lagPartialVm L p := by
  rw [prolongLag_def, fderiv_lagJet_eq hL, chi1_def, chi1_def]
  ring

/-- Prolonged generator action `X(Δ)` on a three-point second-order DODE expression
`Δ : DODEJet → ℝ` (with all twelve components at `t`, `t⁻`, and `t⁺`). -/
noncomputable def prolongDODE (X : Manifold.PointVectorField 1) (Δ : DODEJet → ℝ)
    (z : DODEJet) : ℝ :=
  fderiv ℝ Δ z (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2)

lemma prolongDODE_def (X : Manifold.PointVectorField 1) (Δ : DODEJet → ℝ) (z : DODEJet) :
    prolongDODE X Δ z = fderiv ℝ Δ z (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2) := by rfl

/-- Infinitesimal Lagrangian invariance LHS `X(L) + L D_t(ξ)` on `LagJet`. -/
noncomputable def lagInvarianceExpr (X : Manifold.PointVectorField 1) (L : LagJet → ℝ)
    (p : LagJet) : ℝ :=
  prolongLag X L p +
    L p * totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) p.1.1 p.1.2.1 p.1.2.2

lemma lagInvarianceExpr_def (X : Manifold.PointVectorField 1) (L : LagJet → ℝ) (p : LagJet) :
    lagInvarianceExpr X L p = prolongLag X L p +
      L p * totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) p.1.1 p.1.2.1 p.1.2.2 := by rfl

/-! ### 5. Delay functionals, variational derivatives, and locally extremal equations -/

/-- Delay action functional `∫ t in t₁..t₂, L(q(t), q(t - τ))` on `[t₁, t₂]`. -/
noncomputable def delayActionFunctional (L : LagJet → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, L (curveLagJet u τ t)

lemma delayActionFunctional_def (L : LagJet → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t₁ t₂ : ℝ) :
    delayActionFunctional L τ u t₁ t₂ = ∫ t in t₁..t₂, L (curveLagJet u τ t) := by rfl

/-- The Elsgolts (vertical) variational derivative
`δL/δu_{(E)} = ∂L/∂u + ∂L⁺/∂u - D̄(∂L/∂u̇ + ∂L⁺/∂u̇)` on `DODEJet`. -/
noncomputable def elsgoltsDeriv (L : LagJet → ℝ) (z : DODEJet) : ℝ :=
  lagPartialU L (dodeToLag z) + lagPartialUm L (dodeToLagPlus z) -
    totalDerivBar (fun r ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) z

lemma elsgoltsDeriv_def (L : LagJet → ℝ) (z : DODEJet) :
    elsgoltsDeriv L z =
      lagPartialU L (dodeToLag z) + lagPartialUm L (dodeToLagPlus z) -
        totalDerivBar (fun r ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) z := by
  rfl

/-- The horizontally variational derivative
`δL/δt = ∂L/∂t + ∂L⁺/∂t + D̄(u̇ ∂L/∂u̇ + u̇ ∂L⁺/∂u̇ - L)` on `DODEJet`. -/
noncomputable def horizVarDeriv (L : LagJet → ℝ) (z : DODEJet) : ℝ :=
  lagPartialT L (dodeToLag z) + lagPartialTm L (dodeToLagPlus z) +
    totalDerivBar
      (fun r ↦ r.2.1.2.2 * (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) -
        L (r.2.1, r.2.2)) z

lemma horizVarDeriv_def (L : LagJet → ℝ) (z : DODEJet) :
    horizVarDeriv L z =
      lagPartialT L (dodeToLag z) + lagPartialTm L (dodeToLagPlus z) +
        totalDerivBar
          (fun r ↦ r.2.1.2.2 * (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) -
            L (r.2.1, r.2.2)) z := by rfl

/-- The locally extremal DODE operator `ξ δL/δt + η δL/δu_{(E)}` associated with `X` and `L`. -/
noncomputable def locallyExtremalExpr (X : Manifold.PointVectorField 1) (L : LagJet → ℝ)
    (z : DODEJet) : ℝ :=
  xiCoeff X z.2.1.1 z.2.1.2.1 * horizVarDeriv L z +
    etaCoeff X z.2.1.1 z.2.1.2.1 * elsgoltsDeriv L z

lemma locallyExtremalExpr_def (X : Manifold.PointVectorField 1) (L : LagJet → ℝ) (z : DODEJet) :
    locallyExtremalExpr X L z =
      xiCoeff X z.2.1.1 z.2.1.2.1 * horizVarDeriv L z +
        etaCoeff X z.2.1.1 z.2.1.2.1 * elsgoltsDeriv L z := by rfl

/-- Global extremal system predicate `δL/δt = 0 ∧ δL/δu_{(E)} = 0` on `S`. -/
def IsGlobalExtremalSolOn (L : LagJet → ℝ) (τ : ℝ) (S : Set ℝ) (u : ℝ → ℝ) : Prop :=
  IsDODESolutionOn (horizVarDeriv L) τ S u ∧ IsDODESolutionOn (elsgoltsDeriv L) τ S u

lemma isGlobalExtremalSolOn_def (L : LagJet → ℝ) (τ : ℝ) (S : Set ℝ) (u : ℝ → ℝ) :
    IsGlobalExtremalSolOn L τ S u =
      (IsDODESolutionOn (horizVarDeriv L) τ S u ∧ IsDODESolutionOn (elsgoltsDeriv L) τ S u) := by
  rfl

@[simp] lemma isGlobalExtremalSolOn_iff (L : LagJet → ℝ) (τ : ℝ) (S : Set ℝ) (u : ℝ → ℝ) :
    IsGlobalExtremalSolOn L τ S u ↔
      IsDODESolutionOn (horizVarDeriv L) τ S u ∧ IsDODESolutionOn (elsgoltsDeriv L) τ S u := by
  rfl

/-- Linearly connected symmetry generators `Y = λ(t, u) X` with nowhere-vanishing proportionality
factor `λ(t, u) ≠ 0` on `Ω ⊆ ℝ × ℝ`. -/
def AreLinearlyConnectedOn (Ω : Set (ℝ × ℝ)) (X Y : Manifold.PointVectorField 1) : Prop :=
  ∃ μ : ℝ → ℝ → ℝ, (∀ p ∈ Ω, μ p.1 p.2 ≠ 0) ∧
    ∀ p ∈ Ω, xiCoeff Y p.1 p.2 = μ p.1 p.2 * xiCoeff X p.1 p.2 ∧
      etaCoeff Y p.1 p.2 = μ p.1 p.2 * etaCoeff X p.1 p.2

lemma areLinearlyConnectedOn_def (Ω : Set (ℝ × ℝ)) (X Y : Manifold.PointVectorField 1) :
    AreLinearlyConnectedOn Ω X Y = ∃ μ : ℝ → ℝ → ℝ, (∀ p ∈ Ω, μ p.1 p.2 ≠ 0) ∧
      ∀ p ∈ Ω, xiCoeff Y p.1 p.2 = μ p.1 p.2 * xiCoeff X p.1 p.2 ∧
        etaCoeff Y p.1 p.2 = μ p.1 p.2 * etaCoeff X p.1 p.2 := by rfl

/-! ### 6. Differential and difference first integrals and Noether `(C, P)` quantities -/

/-- Differential first integral of a DODE `Δ = 0` on `S`: `I` remains constant along every `C²`
solution of `Δ = 0` on `S`. -/
def IsDifferentialFirstIntegralOn (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ)
    (I : DiffIntJet → ℝ) : Prop :=
  ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u →
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ S → t₂ ∈ S →
      I (curveDiffIntJet u τ t₁) = I (curveDiffIntJet u τ t₂)

lemma isDifferentialFirstIntegralOn_def (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ)
    (I : DiffIntJet → ℝ) :
    IsDifferentialFirstIntegralOn Δ τ S I =
      ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ S → t₂ ∈ S →
          I (curveDiffIntJet u τ t₁) = I (curveDiffIntJet u τ t₂) := by rfl

/-- Infinitesimal differential conservation `D̄(I) = 0` on `C²` solutions of `Δ = 0` on `S`. -/
def SatisfiesDiffFirstIntegralEqOn (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ)
    (I : DiffIntJet → ℝ) : Prop :=
  ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u →
    ∀ t ∈ S, totalDerivBar I (curveDODEJet u τ t) = 0

lemma satisfiesDiffFirstIntegralEqOn_def (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ)
    (I : DiffIntJet → ℝ) :
    SatisfiesDiffFirstIntegralEqOn Δ τ S I =
      ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u →
        ∀ t ∈ S, totalDerivBar I (curveDODEJet u τ t) = 0 := by rfl

/-- On an open preconnected time interval `S`, `D̄(I) = 0` along `C²` solutions implies that `I` is
constant along every `C²` solution (`IsDifferentialFirstIntegralOn`). -/
theorem isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero {Δ : DODEJet → ℝ} {τ : ℝ}
    {S : Set ℝ} (hS_open : IsOpen S) (hS_conn : IsPreconnected S) {I : DiffIntJet → ℝ}
    (hI_diff : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → ∀ t ∈ S,
      DifferentiableAt ℝ I (curveDiffIntJet u τ t))
    (hD : SatisfiesDiffFirstIntegralEqOn Δ τ S I) :
    IsDifferentialFirstIntegralOn Δ τ S I := by
  intro u hu hsol t₁ t₂ ht₁ ht₂
  have h0 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h1 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hd : ∀ t ∈ S, HasDerivAt (fun s ↦ I (curveDiffIntJet u τ s)) 0 t := by
    intro t ht
    rw [← hD hu hsol t ht]
    exact hasDerivAt_curveDiffIntJet_comp (h0 (t + τ)) (h1 (t + τ)) (h0 t) (h1 t)
      (h0 (t - τ)) (h1 (t - τ)) (hI_diff hu t ht)
  exact hS_open.is_const_of_deriv_eq_zero hS_conn
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- Difference first integral of a DODE `Δ = 0` on `S`: `(S₊ - 1) J = 0` holds along every `C²`
solution of `Δ = 0` on `S`. -/
def IsDifferenceFirstIntegralOn (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ)
    (J : DiffceIntJet → ℝ) : Prop :=
  ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u →
    ∀ t ∈ S, shiftDiff2 J (curveDODEJet u τ t) = 0

lemma isDifferenceFirstIntegralOn_def (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ)
    (J : DiffceIntJet → ℝ) :
    IsDifferenceFirstIntegralOn Δ τ S J =
      ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u →
        ∀ t ∈ S, shiftDiff2 J (curveDODEJet u τ t) = 0 := by rfl

@[simp] lemma isDifferenceFirstIntegralOn_iff (Δ : DODEJet → ℝ) (τ : ℝ) (S : Set ℝ)
    (J : DiffceIntJet → ℝ) :
    IsDifferenceFirstIntegralOn Δ τ S J ↔
      ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u →
        ∀ t ∈ S, J (curveDiffceIntJet u τ (t + τ)) = J (curveDiffceIntJet u τ t) := by
  simp only [IsDifferenceFirstIntegralOn, shiftDiff2_curve, sub_eq_zero]

/-- Differential conserved density
`C = ξ L + (η - u̇ ξ)(∂L/∂u̇ + ∂L⁺/∂u̇)` in Noether's identity. -/
noncomputable def noetherDensityC (X : Manifold.PointVectorField 1) (L : LagJet → ℝ)
    (r : DiffIntJet) : ℝ :=
  xiCoeff X r.2.1.1 r.2.1.2.1 * L (r.2.1, r.2.2) +
    (etaCoeff X r.2.1.1 r.2.1.2.1 - r.2.1.2.2 * xiCoeff X r.2.1.1 r.2.1.2.1) *
      (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1))

lemma noetherDensityC_def (X : Manifold.PointVectorField 1) (L : LagJet → ℝ) (r : DiffIntJet) :
    noetherDensityC X L r =
      xiCoeff X r.2.1.1 r.2.1.2.1 * L (r.2.1, r.2.2) +
        (etaCoeff X r.2.1.1 r.2.1.2.1 - r.2.1.2.2 * xiCoeff X r.2.1.1 r.2.1.2.1) *
          (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) := by rfl

/-- Difference flux `P = ξ⁻ ∂L/∂t⁻ + η⁻ ∂L/∂u⁻ + ζ₁⁻ ∂L/∂u̇⁻` in Noether's identity. -/
noncomputable def noetherFluxP (X : Manifold.PointVectorField 1) (L : LagJet → ℝ)
    (p : LagJet) : ℝ :=
  xiCoeff X p.2.1 p.2.2.1 * lagPartialTm L p +
    etaCoeff X p.2.1 p.2.2.1 * lagPartialUm L p +
    zeta1 X p.2.1 p.2.2.1 p.2.2.2 * lagPartialVm L p

lemma noetherFluxP_def (X : Manifold.PointVectorField 1) (L : LagJet → ℝ) (p : LagJet) :
    noetherFluxP X L p =
      xiCoeff X p.2.1 p.2.2.1 * lagPartialTm L p +
        etaCoeff X p.2.1 p.2.2.1 * lagPartialUm L p +
        zeta1 X p.2.1 p.2.2.1 p.2.2.2 * lagPartialVm L p := by rfl

end Papers.arxiv_2303_09102
