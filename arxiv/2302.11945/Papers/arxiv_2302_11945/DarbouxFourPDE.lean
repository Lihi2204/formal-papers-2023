module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2302_11945.DarbouxFour
public import Papers.arxiv_2302_11945.DarbouxFourHyperbolic
public import Papers.arxiv_2302_11945.DiffOps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_11945.DarbouxFourPDEAlgebra

/-!
# Smooth Differential-Operator Realization and Casimir Identity for $D_{\mathrm{IV}}$

Smooth 2D differential-operator realization of the 2D Darboux space $D_{\mathrm{IV}}$ system,
algebraic commutator verification of the repaired integral $\hat{X}_2^{\mathrm{fix}}$ and its
hyperbolic companion $\hat{X}_2^{\cosh}$, exact third commutator, operator identity, and Casimir
$K_4$, plus counterexamples to the literal Section 3.4 PDE claims (`arXiv:2302.11945v2`,
lines 680–692).

## Main declarations

- `DarbouxFour.darbouxFourDomain`, `DarbouxFour.isOpen_darbouxFourDomain`,
  `DarbouxFour.ham4`, `DarbouxFour.pdeX₁`, `DarbouxFour.pdeX₂Fix`, `DarbouxFour.pdeX₂Paper`,
  `DarbouxFour.pdeX₂Plus`, `DarbouxFour.pdeX₂Cosh`, `DarbouxFour.pdeX₂Cosh_def`,
  `DarbouxFour.pdeFCosh`, `DarbouxFour.pdeCasimir`: smooth 2D differential operators on
  `SmoothSection (darbouxFourDomain α β)`.
- `DarbouxFour.ham4_comm_pdeX₁`, `DarbouxFour.ham4_comm_pdeX₂Fix`,
  `DarbouxFour.ham4_comm_pdeX₂Plus`, `DarbouxFour.ham4_comm_pdeX₂Cosh`,
  `DarbouxFour.comm_pdeX₁_pdeX₂Fix`, `DarbouxFour.comm_pdeX₁_pdeFCosh`,
  `DarbouxFour.comm_pdeX₂Plus_neg_pdeX₂Fix`, `DarbouxFour.comm_pdeX₂Cosh_pdeFCosh`,
  `DarbouxFour.pdeCasimir_eq`, `DarbouxFour.pde_operator_identity`,
  `DarbouxFour.pde_cosh_operator_identity`: exact operator commutators and Casimir/operator
  identities in `Module.End ℝ (SmoothSection (darbouxFourDomain α β))`.
- `DarbouxFour.erratum_pdeX₂Paper_not_commute`, `DarbouxFour.erratum_eq44_PDE`,
  `DarbouxFour.erratum_line689_operator_identity_PDE`,
  `DarbouxFour.erratum_line691_casimir_PDE`: concrete counterexamples on `SmoothSection`
  disproving the literal Section 3.4 operator, commutators, operator identity, and Casimir.

## Source correspondence

* Section 3.4 (lines 680–692) of Marquette–Zhang–Zhang, `arXiv:2302.11945v2`.

## Formalization Notes

* Line 683: the potential term in $\hat{X}_2$ is printed as `+ 4 c₄ exp(-v) / (β - 2 α cos u)`
  instead of `- α c₄ exp(-v) / (β - 2 α cos u)` (`erratum_pdeX₂Paper_not_commute`).
* Line 687 (`\eqref{eq:44}`): for $\hat{X}_1 = \partial_v$ and $\hat{X}_2^{\mathrm{fix}}$ with
  $e^{-v}$ dependence, `[X₁, X₂] = -X₂` (`comm_pdeX₁_pdeX₂Fix`) and `[X₂, [X₁, X₂]] = 0`; for
  $(\hat{X}_1, \hat{X}_2^{+}, -\hat{X}_2^{\mathrm{fix}})$, the linear term is `(1/2 + 2 c₄) X₁`
  rather than `(1/2 - 2 α c₄) X₁` (`comm_pdeX₂Plus_neg_pdeX₂Fix`, `erratum_eq44_PDE`).
* Lines 689 & 691: the literal operator identity and Casimir $K_4$ fail on `SmoothSection`
  (`erratum_line689_operator_identity_PDE`, `erratum_line691_casimir_PDE`); the exact identities
  are `pde_operator_identity` and `pdeCasimir_eq`.
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxFour

section PDERealization

open scoped ContDiff
open SmoothSection PDEAlgebra

local instance instSMulCommClassSmoothSection (U : Set (ℝ × ℝ)) :
    SMulCommClass ℝ ℝ (SmoothSection U) :=
  Submodule.Quotient.smulCommClass (vanishingIdeal U) ℝ

/-- Open domain `U = {(u, v) | β - 2 α cos u ≠ 0}` for the 2D $D_{\mathrm{IV}}$ system. -/
@[expose] def darbouxFourDomain (α β : ℝ) : Set (ℝ × ℝ) :=
  {p | β - 2 * α * Real.cos p.1 ≠ 0}

/-- The domain `darbouxFourDomain α β` is open in `ℝ × ℝ`. -/
theorem isOpen_darbouxFourDomain (α β : ℝ) : IsOpen (darbouxFourDomain α β) :=
  isOpen_ne.preimage (continuous_const.sub (continuous_const.mul
    (Real.continuous_cos.comp continuous_fst)))

/-- Smooth section `D(u) = (β - 2 α cos u)⁻¹` on `darbouxFourDomain α β`. -/
@[expose] noncomputable def darbouxFourDenom (α β : ℝ) :
    SmoothSection (darbouxFourDomain α β) :=
  liftX (darbouxFourDomain α β) (fun u ↦ (β - 2 * α * Real.cos u)⁻¹) fun _ hp ↦
    (contDiffAt_const.sub (contDiffAt_const.mul Real.contDiff_cos.contDiffAt)).inv hp

/-- Smooth section `φ₄(u) = sin² u / (β - 2 α cos u)` on `darbouxFourDomain α β`. -/
@[expose] noncomputable def darbouxFourPhi4 (α β : ℝ) :
    SmoothSection (darbouxFourDomain α β) :=
  liftX (darbouxFourDomain α β) (fun u ↦ Real.sin u ^ 2 / (β - 2 * α * Real.cos u)) fun p hp ↦ by
    have hs : ContDiffAt ℝ ∞ (fun u ↦ Real.sin u ^ 2) p.1 :=
      Real.contDiff_sin.contDiffAt.pow 2
    have hd : ContDiffAt ℝ ∞ (fun u ↦ (β - 2 * α * Real.cos u)⁻¹) p.1 :=
      (contDiffAt_const.sub (contDiffAt_const.mul Real.contDiff_cos.contDiffAt)).inv hp
    simpa [div_eq_mul_inv] using hs.mul hd

/-- Smooth section `(u, v) ↦ sin u` on `darbouxFourDomain α β`. -/
@[expose] noncomputable def darbouxFourSin (α β : ℝ) : SmoothSection (darbouxFourDomain α β) :=
  liftX (darbouxFourDomain α β) Real.sin (fun _ _ ↦ Real.contDiff_sin.contDiffAt)

/-- Smooth section `(u, v) ↦ cos u` on `darbouxFourDomain α β`. -/
@[expose] noncomputable def darbouxFourCos (α β : ℝ) : SmoothSection (darbouxFourDomain α β) :=
  liftX (darbouxFourDomain α β) Real.cos (fun _ _ ↦ Real.contDiff_cos.contDiffAt)

/-- Smooth section `(u, v) ↦ exp (-v)` on `darbouxFourDomain α β`. -/
@[expose] noncomputable def darbouxFourExpNegV (α β : ℝ) :
    SmoothSection (darbouxFourDomain α β) :=
  liftY (darbouxFourDomain α β) (fun v ↦ Real.exp (-v))
    (fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt)

/-- Smooth section `(u, v) ↦ exp v` on `darbouxFourDomain α β`. -/
@[expose] noncomputable def darbouxFourExpPosV (α β : ℝ) :
    SmoothSection (darbouxFourDomain α β) :=
  liftY (darbouxFourDomain α β) Real.exp (fun _ _ ↦ Real.contDiff_exp.contDiffAt)

/-- Schrödinger operator $\hat{\mathcal{H}}_4 = \varphi_4(u)(\partial_u^2 + \partial_v^2) +
\frac{c_4}{\beta - 2 \alpha \cos u}$ on `SmoothSection (darbouxFourDomain α β)`. -/
@[expose] noncomputable def ham4 (α β c₄ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
  mulOp (darbouxFourPhi4 α β) * laplacian _ (isOpen_darbouxFourDomain α β) +
    c₄ • mulOp (darbouxFourDenom α β)

/-- First-order symmetry $\hat{X}_1 = \partial_v$ on `SmoothSection (darbouxFourDomain α β)`. -/
@[expose] noncomputable def pdeX₁ (α β : ℝ) :
    Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
  partialY _ (isOpen_darbouxFourDomain α β)

/-- Repaired second-order integral $\hat{X}_2^{\mathrm{fix}}$ with the true potential term
`-\alpha c_4 e^{-v} / (\beta - 2 \alpha \cos u)`. -/
@[expose] noncomputable def pdeX₂Fix (α β c₄ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
  let hU := isOpen_darbouxFourDomain α β
  let dx := partialX _ hU
  let dy := partialY _ hU
  let lap := laplacian _ hU
  (1 / 2 : ℝ) • (mulOp (darbouxFourExpNegV α β) *
      (mulOp (darbouxFourCos α β) * ((2 : ℝ) • dy ^ 2 - dy) -
        mulOp (darbouxFourSin α β) * ((2 : ℝ) • (dx * dy) - dx) -
        (2 * α) • (mulOp (darbouxFourPhi4 α β) * lap))) -
    (α * c₄) • mulOp (darbouxFourExpNegV α β * darbouxFourDenom α β)

/-- Literal second-order operator from lines 683–685 of `arXiv:2302.11945v2`, with
`+ 4 c₄ e^{-v} / (\beta - 2 \alpha \cos u)`. -/
@[expose] noncomputable def pdeX₂Paper (α β c₄ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
  pdeX₂Fix α β c₄ + ((α + 4) * c₄) • mulOp (darbouxFourExpNegV α β * darbouxFourDenom α β)

/-- Positive-exponential counterpart $\hat{X}_2^{+}$ obtained under $v \mapsto -v$. -/
@[expose] noncomputable def pdeX₂Plus (α β c₄ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
  let hU := isOpen_darbouxFourDomain α β
  let dx := partialX _ hU
  let dy := partialY _ hU
  let lap := laplacian _ hU
  (1 / 2 : ℝ) • (mulOp (darbouxFourExpPosV α β) *
      (mulOp (darbouxFourCos α β) * ((2 : ℝ) • dy ^ 2 + dy) +
        mulOp (darbouxFourSin α β) * ((2 : ℝ) • (dx * dy) + dx) -
        (2 * α) • (mulOp (darbouxFourPhi4 α β) * lap))) -
    (α * c₄) • mulOp (darbouxFourExpPosV α β * darbouxFourDenom α β)

/-- Hyperbolic combination $\hat{X}_2^{\cosh} = \hat{X}_2^{\mathrm{fix}} + \hat{X}_2^{+}$. -/
@[expose] noncomputable def pdeX₂Cosh (α β c₄ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
  pdeX₂Fix α β c₄ + pdeX₂Plus α β c₄

/-- Hyperbolic commutator $\hat{F}^{\cosh} = [\hat{X}_1, \hat{X}_2^{\cosh}]$. -/
@[expose] noncomputable def pdeFCosh (α β c₄ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
  comm (pdeX₁ α β) (pdeX₂Cosh α β c₄)

theorem ham4_def (α β c₄ : ℝ) :
    ham4 α β c₄ =
      mulOp (darbouxFourPhi4 α β) * laplacian _ (isOpen_darbouxFourDomain α β) +
        c₄ • mulOp (darbouxFourDenom α β) :=
  rfl

theorem pdeX₁_def (α β : ℝ) :
    pdeX₁ α β = partialY _ (isOpen_darbouxFourDomain α β) :=
  rfl

theorem pdeX₂Cosh_def (α β c₄ : ℝ) :
    pdeX₂Cosh α β c₄ = pdeX₂Fix α β c₄ + pdeX₂Plus α β c₄ :=
  rfl

theorem pdeFCosh_def (α β c₄ : ℝ) :
    pdeFCosh α β c₄ = comm (pdeX₁ α β) (pdeX₂Cosh α β c₄) :=
  rfl

private lemma partialY_phi4 (α β : ℝ) :
    partialY _ (isOpen_darbouxFourDomain α β) (darbouxFourPhi4 α β) = 0 := by
  rw [darbouxFourPhi4]
  exact partialY_liftX _ _

private lemma partialY_denom (α β : ℝ) :
    partialY _ (isOpen_darbouxFourDomain α β) (darbouxFourDenom α β) = 0 := by
  rw [darbouxFourDenom]
  exact partialY_liftX _ _

private lemma partialY_sin (α β : ℝ) :
    partialY _ (isOpen_darbouxFourDomain α β) (darbouxFourSin α β) = 0 := by
  rw [darbouxFourSin]
  exact partialY_liftX _ _

private lemma partialY_cos (α β : ℝ) :
    partialY _ (isOpen_darbouxFourDomain α β) (darbouxFourCos α β) = 0 := by
  rw [darbouxFourCos]
  exact partialY_liftX _ _

private lemma partialX_expNegV (α β : ℝ) :
    partialX _ (isOpen_darbouxFourDomain α β) (darbouxFourExpNegV α β) = 0 := by
  rw [darbouxFourExpNegV]
  exact partialX_liftY _ _

private lemma partialX_expPosV (α β : ℝ) :
    partialX _ (isOpen_darbouxFourDomain α β) (darbouxFourExpPosV α β) = 0 := by
  rw [darbouxFourExpPosV]
  exact partialX_liftY _ _

private lemma partialX_sin (α β : ℝ) :
    partialX _ (isOpen_darbouxFourDomain α β) (darbouxFourSin α β) = darbouxFourCos α β := by
  rw [darbouxFourSin, darbouxFourCos]
  exact partialX_liftX_of_hasDerivAt _ _ _ fun p _ ↦ Real.hasDerivAt_sin p.1

private lemma partialX_cos (α β : ℝ) :
    partialX _ (isOpen_darbouxFourDomain α β) (darbouxFourCos α β) = -darbouxFourSin α β := by
  rw [darbouxFourCos]
  refine (partialX_liftX_of_hasDerivAt _ _
    (fun _ _ ↦ Real.contDiff_sin.neg.contDiffAt) fun p _ ↦ Real.hasDerivAt_cos p.1).trans ?_
  rfl

private lemma partialY_expNegV (α β : ℝ) :
    partialY _ (isOpen_darbouxFourDomain α β) (darbouxFourExpNegV α β) =
      -darbouxFourExpNegV α β := by
  rw [darbouxFourExpNegV]
  refine (partialY_liftY_of_hasDerivAt _ _
    (fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).neg.contDiffAt) fun p _ ↦ ?_).trans ?_
  · have h := (Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_id p.2).neg
    simpa [Function.comp_def] using h
  · rfl

private lemma partialY_expPosV (α β : ℝ) :
    partialY _ (isOpen_darbouxFourDomain α β) (darbouxFourExpPosV α β) =
      darbouxFourExpPosV α β := by
  rw [darbouxFourExpPosV]
  exact partialY_liftY_of_hasDerivAt _ _ _ fun p _ ↦ Real.hasDerivAt_exp p.2

private lemma laplacian_sin (α β : ℝ) :
    laplacian _ (isOpen_darbouxFourDomain α β) (darbouxFourSin α β) = -darbouxFourSin α β := by
  rw [laplacian_def, LinearMap.add_apply, pow_two, pow_two, mul_apply_eq_comp, mul_apply_eq_comp,
    partialX_sin, partialX_cos, partialY_sin, map_zero, add_zero]

private lemma laplacian_cos (α β : ℝ) :
    laplacian _ (isOpen_darbouxFourDomain α β) (darbouxFourCos α β) = -darbouxFourCos α β := by
  rw [laplacian_def, LinearMap.add_apply, pow_two, pow_two, mul_apply_eq_comp, mul_apply_eq_comp,
    partialX_cos, map_neg, partialX_sin, partialY_cos, map_zero, add_zero]

private lemma laplacian_expNegV (α β : ℝ) :
    laplacian _ (isOpen_darbouxFourDomain α β) (darbouxFourExpNegV α β) =
      darbouxFourExpNegV α β := by
  rw [laplacian_def, LinearMap.add_apply, pow_two, pow_two, mul_apply_eq_comp, mul_apply_eq_comp,
    partialX_expNegV, map_zero, zero_add, partialY_expNegV, map_neg, partialY_expNegV, neg_neg]

private lemma laplacian_expPosV (α β : ℝ) :
    laplacian _ (isOpen_darbouxFourDomain α β) (darbouxFourExpPosV α β) =
      darbouxFourExpPosV α β := by
  rw [laplacian_def, LinearMap.add_apply, pow_two, pow_two, mul_apply_eq_comp, mul_apply_eq_comp,
    partialX_expPosV, map_zero, zero_add, partialY_expPosV, partialY_expPosV]

private lemma partialX_denom (α β : ℝ) :
    partialX _ (isOpen_darbouxFourDomain α β) (darbouxFourDenom α β) =
      (-2 * α) • (darbouxFourSin α β * darbouxFourDenom α β ^ 2) := by
  have hs : ∀ p ∈ darbouxFourDomain α β,
      ContDiffAt ℝ ∞
        (fun u ↦ (-2 * α) * (Real.sin u * (β - 2 * α * Real.cos u)⁻¹ ^ 2)) p.1 := fun p hp ↦
    contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.mul
      (((contDiffAt_const.sub (contDiffAt_const.mul Real.contDiff_cos.contDiffAt)).inv hp).pow 2))
  rw [darbouxFourDenom]
  refine (partialX_liftX_of_hasDerivAt _ _ hs fun p hp ↦ ?_).trans ?_
  · have hsub : HasDerivAt (fun u ↦ β - 2 * α * Real.cos u) (2 * α * Real.sin p.1) p.1 := by
      have hc := ((Real.hasDerivAt_cos p.1).const_mul (2 * α)).const_sub β
      simpa [sub_neg_eq_add] using hc
    refine (hsub.inv hp).congr_deriv ?_
    rw [sq]
    field_simp [hp]
  · dsimp only [darbouxFourSin, darbouxFourDenom]
    rw [sq, liftX_mul, liftX_mul, liftX_smul]
    exact liftX_eq_of_eqOn fun p _ ↦ by ring

private lemma darbouxFourPhi4_eq_sin_sq_mul_denom (α β : ℝ) :
    darbouxFourPhi4 α β = darbouxFourSin α β ^ 2 * darbouxFourDenom α β := by
  rw [sq]
  refine mk_eq_of_eqOn fun p _ ↦ ?_
  change Real.sin p.1 ^ 2 / (β - 2 * α * Real.cos p.1) =
    (Real.sin p.1 * Real.sin p.1) * (β - 2 * α * Real.cos p.1)⁻¹
  ring

private lemma partialX_phi4 (α β : ℝ) :
    partialX _ (isOpen_darbouxFourDomain α β) (darbouxFourPhi4 α β) =
      (2 : ℝ) • (darbouxFourSin α β * darbouxFourCos α β * darbouxFourDenom α β) -
        (2 * α) • (darbouxFourPhi4 α β * darbouxFourSin α β * darbouxFourDenom α β) := by
  rw [darbouxFourPhi4_eq_sin_sq_mul_denom α β, partialX_mul, sq, partialX_mul, partialX_sin,
    partialX_denom]
  simp only [mul_smul_comm]
  have h1 : darbouxFourCos α β * darbouxFourSin α β * darbouxFourDenom α β +
      darbouxFourSin α β * darbouxFourCos α β * darbouxFourDenom α β =
      (2 : ℝ) • (darbouxFourSin α β * darbouxFourCos α β * darbouxFourDenom α β) := by
    rw [two_smul]; ring
  have h2 : (-2 * α) • (darbouxFourSin α β * darbouxFourSin α β *
      (darbouxFourSin α β * darbouxFourDenom α β ^ 2)) =
      -((2 * α) • (darbouxFourSin α β * darbouxFourSin α β * darbouxFourDenom α β *
        darbouxFourSin α β * darbouxFourDenom α β)) := by
    rw [show (-2 * α : ℝ) = -(2 * α) by ring, neg_smul]
    congr 2
    ring
  rw [add_mul, h1, h2]
  rfl

private lemma sin_mul_partialX_phi4 (α β : ℝ) :
    darbouxFourSin α β * partialX _ (isOpen_darbouxFourDomain α β) (darbouxFourPhi4 α β) =
      (2 : ℝ) • (darbouxFourPhi4 α β * darbouxFourCos α β) -
        (2 * α) • (darbouxFourPhi4 α β ^ 2) := by
  rw [partialX_phi4, mul_sub, mul_smul_comm, mul_smul_comm, darbouxFourPhi4_eq_sin_sq_mul_denom]
  congr 1 <;> congr 1 <;> ring

private lemma sin_mul_partialX_denom (α β : ℝ) :
    darbouxFourSin α β * partialX _ (isOpen_darbouxFourDomain α β) (darbouxFourDenom α β) =
      (-2 * α) • (darbouxFourPhi4 α β * darbouxFourDenom α β) := by
  rw [partialX_denom, mul_smul_comm, darbouxFourPhi4_eq_sin_sq_mul_denom]
  congr 1
  ring

private lemma comm_mulOp_eq_zero (α β : ℝ)
    (f g : SmoothSection (darbouxFourDomain α β)) :
    comm (mulOp f) (mulOp g) = 0 :=
  (comm_eq_zero_iff_commute _ _).mpr (commute_mulOp f g)

private lemma comm_phi4_dy (α β : ℝ) :
    comm (mulOp (darbouxFourPhi4 α β)) (partialY _ (isOpen_darbouxFourDomain α β)) = 0 := by
  rw [comm_mulOp_partialY, partialY_phi4, mulOp_zero, neg_zero]

private lemma comm_denom_dy (α β : ℝ) :
    comm (mulOp (darbouxFourDenom α β)) (partialY _ (isOpen_darbouxFourDomain α β)) = 0 := by
  rw [comm_mulOp_partialY, partialY_denom, mulOp_zero, neg_zero]

private lemma comm_sin_dy (α β : ℝ) :
    comm (mulOp (darbouxFourSin α β)) (partialY _ (isOpen_darbouxFourDomain α β)) = 0 := by
  rw [comm_mulOp_partialY, partialY_sin, mulOp_zero, neg_zero]

private lemma comm_cos_dy (α β : ℝ) :
    comm (mulOp (darbouxFourCos α β)) (partialY _ (isOpen_darbouxFourDomain α β)) = 0 := by
  rw [comm_mulOp_partialY, partialY_cos, mulOp_zero, neg_zero]

private lemma sin_Sphi_comm (α β : ℝ) :
    let mphiC : Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
      mulOp (darbouxFourPhi4 α β * darbouxFourCos α β)
    let mphi2 : Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
      mulOp (darbouxFourPhi4 α β ^ 2)
    mulOp (darbouxFourSin α β) *
        comm (partialX (darbouxFourDomain α β) (isOpen_darbouxFourDomain α β))
          (mulOp (darbouxFourPhi4 α β)) =
      (2 : ℝ) • mphiC - (2 * α) • mphi2 := by
  rw [comm_partialX_mulOp, ← mulOp_mul, sin_mul_partialX_phi4, mulOp_sub, mulOp_smul,
    mulOp_smul]

private lemma sin_SD_comm (α β : ℝ) :
    let mphiD : Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
      mulOp (darbouxFourPhi4 α β * darbouxFourDenom α β)
    mulOp (darbouxFourSin α β) *
        comm (partialX (darbouxFourDomain α β) (isOpen_darbouxFourDomain α β))
          (mulOp (darbouxFourDenom α β)) =
      (-2 * α) • mphiD := by
  rw [comm_partialX_mulOp, ← mulOp_mul, sin_mul_partialX_denom, mulOp_smul]

private lemma ham4_comm_exp_pdeX₂ (α β c₄ σ : ℝ)
    (mE : SmoothSection (darbouxFourDomain α β)) (hσ : σ ^ 2 = 1)
    (hdxE : comm (partialX _ (isOpen_darbouxFourDomain α β)) (mulOp mE) = 0)
    (hdyE : comm (partialY _ (isOpen_darbouxFourDomain α β)) (mulOp mE) = σ • mulOp mE) :
    let hU := isOpen_darbouxFourDomain α β
    let dx := partialX _ hU
    let dy := partialY _ hU
    let lap := laplacian _ hU
    let X₂ := (1 / 2 : ℝ) • (mulOp mE *
        (mulOp (darbouxFourCos α β) * ((2 : ℝ) • dy ^ 2 + σ • dy) +
          σ • (mulOp (darbouxFourSin α β) * ((2 : ℝ) • (dx * dy) + σ • dx)) -
          (2 * α) • (mulOp (darbouxFourPhi4 α β) * lap))) -
      (α * c₄) • mulOp (mE * darbouxFourDenom α β)
    comm (ham4 α β c₄) X₂ = 0 := by
  have hU := isOpen_darbouxFourDomain α β
  have h := abs_ham4_comm_pdeX₂
    (dx := partialX _ hU) (dy := partialY _ hU)
    (mphi := mulOp (darbouxFourPhi4 α β)) (mD := mulOp (darbouxFourDenom α β))
    (mS := mulOp (darbouxFourSin α β)) (mC := mulOp (darbouxFourCos α β)) (mE := mulOp mE)
    (mphiS := mulOp (darbouxFourPhi4 α β * darbouxFourSin α β))
    (mphiC := mulOp (darbouxFourPhi4 α β * darbouxFourCos α β))
    (mphi2 := mulOp (darbouxFourPhi4 α β ^ 2))
    (mphiD := mulOp (darbouxFourPhi4 α β * darbouxFourDenom α β))
    α c₄ σ hσ (commute_partialX_partialY _ hU).eq
    (comm_phi4_dy α β) (comm_denom_dy α β) (comm_sin_dy α β) (comm_cos_dy α β)
    (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _)
    (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _)
    (by rw [comm_partialX_mulOp, partialX_sin])
    (by rw [comm_partialX_mulOp, partialX_cos, mulOp_neg])
    hdxE hdyE (mulOp_mul _ _).symm (mulOp_mul _ _).symm
    (by rw [sq, mulOp_mul]) (mulOp_mul _ _).symm (sin_Sphi_comm α β) (sin_SD_comm α β)
  simpa only [ham4_def, laplacian_def, mulOp_mul] using h

private lemma comm_dy_exp_pdeX₂ (α β c₄ σ : ℝ)
    (mE : SmoothSection (darbouxFourDomain α β))
    (hdyE : comm (partialY _ (isOpen_darbouxFourDomain α β)) (mulOp mE) = σ • mulOp mE) :
    let hU := isOpen_darbouxFourDomain α β
    let dx := partialX _ hU
    let dy := partialY _ hU
    let lap := laplacian _ hU
    let X₂ := (1 / 2 : ℝ) • (mulOp mE *
        (mulOp (darbouxFourCos α β) * ((2 : ℝ) • dy ^ 2 + σ • dy) +
          σ • (mulOp (darbouxFourSin α β) * ((2 : ℝ) • (dx * dy) + σ • dx)) -
          (2 * α) • (mulOp (darbouxFourPhi4 α β) * lap))) -
      (α * c₄) • mulOp (mE * darbouxFourDenom α β)
    comm dy X₂ = σ • X₂ := by
  have hU := isOpen_darbouxFourDomain α β
  have h := abs_comm_dy_pdeX₂
    (dx := partialX _ hU) (dy := partialY _ hU)
    (mphi := mulOp (darbouxFourPhi4 α β)) (mD := mulOp (darbouxFourDenom α β))
    (mS := mulOp (darbouxFourSin α β)) (mC := mulOp (darbouxFourCos α β)) (mE := mulOp mE)
    α c₄ σ (commute_partialX_partialY _ hU).eq
    (comm_phi4_dy α β) (comm_denom_dy α β) (comm_sin_dy α β) (comm_cos_dy α β) hdyE
  simpa only [laplacian_def, mulOp_mul] using h

/-- Exact symmetry `[H₄, X₁] = 0` on `SmoothSection (darbouxFourDomain α β)`. -/
theorem ham4_comm_pdeX₁ (α β c₄ : ℝ) : comm (ham4 α β c₄) (pdeX₁ α β) = 0 := by
  have hU := isOpen_darbouxFourDomain α β
  rw [ham4_def, pdeX₁_def, laplacian_def]
  exact abs_ham4_comm_dy c₄ (commute_partialX_partialY _ hU).eq
    (comm_phi4_dy α β) (comm_denom_dy α β)

/-- Exact symmetry `[H₄, X₂^fix] = 0` on `SmoothSection (darbouxFourDomain α β)`. -/
theorem ham4_comm_pdeX₂Fix (α β c₄ : ℝ) :
    comm (ham4 α β c₄) (pdeX₂Fix α β c₄) = 0 := by
  have h := ham4_comm_exp_pdeX₂ α β c₄ (-1) (darbouxFourExpNegV α β) (by norm_num)
    (by rw [comm_partialX_mulOp, partialX_expNegV, mulOp_zero])
    (by rw [comm_partialY_mulOp, partialY_expNegV, mulOp_neg, neg_one_smul])
  simpa only [pdeX₂Fix, neg_one_smul, ← sub_eq_add_neg] using h

/-- Exact symmetry `[H₄, X₂^+] = 0` on `SmoothSection (darbouxFourDomain α β)`. -/
theorem ham4_comm_pdeX₂Plus (α β c₄ : ℝ) :
    comm (ham4 α β c₄) (pdeX₂Plus α β c₄) = 0 := by
  have h := ham4_comm_exp_pdeX₂ α β c₄ 1 (darbouxFourExpPosV α β) (by norm_num)
    (by rw [comm_partialX_mulOp, partialX_expPosV, mulOp_zero])
    (by rw [comm_partialY_mulOp, partialY_expPosV, one_smul])
  simpa only [pdeX₂Plus, one_smul] using h

/-- Exact symmetry `[H₄, X₂^{cosh}] = 0` on `SmoothSection (darbouxFourDomain α β)`. -/
theorem ham4_comm_pdeX₂Cosh (α β c₄ : ℝ) :
    comm (ham4 α β c₄) (pdeX₂Cosh α β c₄) = 0 := by
  rw [pdeX₂Cosh_def, comm_add_right, ham4_comm_pdeX₂Fix, ham4_comm_pdeX₂Plus, add_zero]

/-- Commutation relation `[X₁, X₂^fix] = -X₂^fix` (not `[X₁, F] = -X₂`). -/
theorem comm_pdeX₁_pdeX₂Fix (α β c₄ : ℝ) :
    comm (pdeX₁ α β) (pdeX₂Fix α β c₄) = -pdeX₂Fix α β c₄ := by
  have h := comm_dy_exp_pdeX₂ α β c₄ (-1) (darbouxFourExpNegV α β)
    (by rw [comm_partialY_mulOp, partialY_expNegV, mulOp_neg, neg_one_smul])
  rw [pdeX₁_def]
  simpa only [pdeX₂Fix, neg_one_smul, ← sub_eq_add_neg] using h

/-- Commutation relation `[X₁, X₂^+] = X₂^+`. -/
theorem comm_pdeX₁_pdeX₂Plus (α β c₄ : ℝ) :
    comm (pdeX₁ α β) (pdeX₂Plus α β c₄) = pdeX₂Plus α β c₄ := by
  have h := comm_dy_exp_pdeX₂ α β c₄ 1 (darbouxFourExpPosV α β)
    (by rw [comm_partialY_mulOp, partialY_expPosV, one_smul])
  rw [pdeX₁_def]
  simpa only [pdeX₂Plus, one_smul] using h

/-- Hyperbolic relation `[X₁, F^{cosh}] = +X₂^{cosh}` (the `+X₂` hyperbolic sign, not `-X₂`). -/
theorem comm_pdeX₁_pdeFCosh (α β c₄ : ℝ) :
    comm (pdeX₁ α β) (pdeFCosh α β c₄) = pdeX₂Cosh α β c₄ := by
  rw [pdeFCosh_def, pdeX₂Cosh_def, comm_add_right, comm_pdeX₁_pdeX₂Fix, comm_pdeX₁_pdeX₂Plus,
    comm_add_right, comm_neg_right, comm_pdeX₁_pdeX₂Fix, comm_pdeX₁_pdeX₂Plus, neg_neg]

/-- Counterexample showing that the literal Section 3.4 operator `pdeX₂Paper` (with
`+ 4 c₄ e^{-v} / (β - 2 α cos u)`) fails to commute with `ham4` at `(α = 0, β = 1, c₄ = 1)`. -/
theorem erratum_pdeX₂Paper_not_commute :
    comm (ham4 0 1 1) (pdeX₂Paper 0 1 1) ≠ 0 := by
  have hU := isOpen_darbouxFourDomain 0 1
  have hden : darbouxFourDenom 0 1 = 1 := by
    refine mk_eq_of_eqOn fun p _ ↦ ?_
    change (1 - 2 * 0 * Real.cos p.1)⁻¹ = 1
    norm_num
  have hcomm_eq : comm (ham4 0 1 1) (pdeX₂Paper 0 1 1) =
      (4 : ℝ) • comm (ham4 0 1 1) (mulOp (darbouxFourExpNegV 0 1)) := by
    rw [pdeX₂Paper, comm_add_right, ham4_comm_pdeX₂Fix, zero_add, comm_smul_right, hden, mul_one]
    norm_num
  have hE := abs_ham4_comm_mE
    (dx := partialX _ hU) (dy := partialY _ hU)
    (mphi := mulOp (darbouxFourPhi4 0 1)) (mD := mulOp (darbouxFourDenom 0 1))
    (mE := mulOp (darbouxFourExpNegV 0 1)) 1 (-1) (by norm_num)
    (comm_mulOp_eq_zero 0 1 _ _)
    (comm_mulOp_eq_zero 0 1 _ _)
    (by rw [comm_partialX_mulOp, partialX_expNegV, mulOp_zero])
    (by rw [comm_partialY_mulOp, partialY_expNegV, mulOp_neg, neg_one_smul])
  have h1 : comm (ham4 0 1 1) (pdeX₂Paper 0 1 1) (1 : SmoothSection (darbouxFourDomain 0 1)) =
      (4 : ℝ) • (darbouxFourPhi4 0 1 * darbouxFourExpNegV 0 1) := by
    have hdy1 : partialY _ hU (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
      rw [← map_one (algebraMap ℝ (SmoothSection (darbouxFourDomain 0 1)))]
      exact partialY_const hU 1
    rw [hcomm_eq, LinearMap.smul_apply, ham4_def, laplacian_def, hE, LinearMap.smul_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hdy1, smul_zero, zero_add, one_apply_eq_self, LinearMap.map_smul,
      LinearMap.map_smul, mulOp_apply, mulOp_apply, mul_one, mul_comm (darbouxFourExpNegV 0 1),
      smul_smul, smul_smul, show (4 : ℝ) * (-1) * (-1) = 4 by norm_num]
  intro hzero
  rw [hzero, LinearMap.zero_apply] at h1
  have hp : (Real.pi / 2, (0 : ℝ)) ∈ darbouxFourDomain 0 1 := by
    change 1 - 2 * 0 * Real.cos (Real.pi / 2) ≠ 0
    norm_num
  have hmk := (mk_eq_mk_iff _ _).mp h1.symm (Real.pi / 2, 0) hp
  change (4 : ℝ) * (Real.sin (Real.pi / 2) ^ 2 / (1 - 2 * 0 * Real.cos (Real.pi / 2)) *
    Real.exp (-0)) = 0 at hmk
  norm_num [Real.sin_pi_div_two] at hmk

private lemma expPosV_mul_expNegV (α β : ℝ) :
    darbouxFourExpPosV α β * darbouxFourExpNegV α β = 1 := by
  refine mk_eq_of_eqOn fun p _ ↦ ?_
  change Real.exp p.2 * Real.exp (-p.2) = 1
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma expNegV_mul_expPosV (α β : ℝ) :
    darbouxFourExpNegV α β * darbouxFourExpPosV α β = 1 := by
  rw [mul_comm, expPosV_mul_expNegV]

private lemma pde_X₂_products (α β c₄ : ℝ) :
    pdeX₂Plus α β c₄ * pdeX₂Fix α β c₄ =
      (1 / 4 : ℝ) • ((pdeX₁ α β ^ 2 - pdeX₁ α β - β • ham4 α β c₄ + c₄ • 1) *
        ((2 : ℝ) • pdeX₁ α β - 1) ^ 2) + α ^ 2 • ham4 α β c₄ ^ 2 ∧
    pdeX₂Fix α β c₄ * pdeX₂Plus α β c₄ =
      (1 / 4 : ℝ) • ((pdeX₁ α β ^ 2 + pdeX₁ α β - β • ham4 α β c₄ + c₄ • 1) *
        ((2 : ℝ) • pdeX₁ α β + 1) ^ 2) + α ^ 2 • ham4 α β c₄ ^ 2 := by
  have hU := isOpen_darbouxFourDomain α β
  have hSC : mulOp (darbouxFourSin α β) ^ 2 + mulOp (darbouxFourCos α β) ^ 2 = 1 := by
    rw [sq, sq, ← mulOp_mul, ← mulOp_mul, ← mulOp_add, ← mulOp_one]
    congr 1; refine mk_eq_of_eqOn fun p _ ↦ ?_
    change Real.sin p.1 * Real.sin p.1 + Real.cos p.1 * Real.cos p.1 = 1
    simpa [sq] using Real.sin_sq_add_cos_sq p.1
  have hphi : mulOp (darbouxFourPhi4 α β) =
      mulOp (darbouxFourSin α β) ^ 2 * mulOp (darbouxFourDenom α β) := by
    rw [darbouxFourPhi4_eq_sin_sq_mul_denom, mulOp_mul, sq, mulOp_mul, sq]
  have hden : (β • (1 : Module.End ℝ (SmoothSection (darbouxFourDomain α β))) -
      (2 * α) • mulOp (darbouxFourCos α β)) * mulOp (darbouxFourDenom α β) = 1 := by
    rw [← mulOp_one, ← mulOp_smul, ← mulOp_smul, ← mulOp_sub, ← mulOp_mul]
    congr 1; refine mk_eq_of_eqOn fun p hp ↦ ?_
    change (β * 1 - (2 * α) * Real.cos p.1) * (β - 2 * α * Real.cos p.1)⁻¹ = 1
    rw [mul_one]; exact mul_inv_cancel₀ hp
  have hSphi : mulOp (darbouxFourSin α β) *
      comm (partialX _ hU) (mulOp (darbouxFourPhi4 α β)) =
      (2 : ℝ) • (mulOp (darbouxFourPhi4 α β) * mulOp (darbouxFourCos α β)) -
        (2 * α) • mulOp (darbouxFourPhi4 α β) ^ 2 := by
    rw [sin_Sphi_comm, mulOp_mul, sq, mulOp_mul, ← sq (mulOp (darbouxFourPhi4 α β))]
  have hSD : mulOp (darbouxFourSin α β) *
      comm (partialX _ hU) (mulOp (darbouxFourDenom α β)) =
      (-2 * α) • (mulOp (darbouxFourPhi4 α β) * mulOp (darbouxFourDenom α β)) := by
    rw [sin_SD_comm, mulOp_mul]
  have h := @abs_pdeX₂_products (Module.End ℝ (SmoothSection (darbouxFourDomain α β))) _ _
    (partialX _ hU) (partialY _ hU) (mulOp (darbouxFourPhi4 α β))
    (mulOp (darbouxFourDenom α β)) (mulOp (darbouxFourSin α β))
    (mulOp (darbouxFourCos α β)) (mulOp (darbouxFourExpPosV α β))
    (mulOp (darbouxFourExpNegV α β)) α β c₄ (commute_partialX_partialY _ hU).eq
    (comm_phi4_dy α β) (comm_denom_dy α β) (comm_sin_dy α β) (comm_cos_dy α β)
    (commute_mulOp (darbouxFourSin α β) (darbouxFourCos α β)).eq
    (commute_mulOp (darbouxFourSin α β) (darbouxFourDenom α β)).eq
    (commute_mulOp (darbouxFourCos α β) (darbouxFourDenom α β)).eq
    (commute_mulOp (darbouxFourSin α β) (darbouxFourPhi4 α β)).eq
    (commute_mulOp (darbouxFourCos α β) (darbouxFourPhi4 α β)).eq
    (by rw [comm_partialX_mulOp, partialX_sin])
    (by rw [comm_partialX_mulOp, partialX_cos, mulOp_neg])
    (by rw [← mulOp_mul, expPosV_mul_expNegV, mulOp_one])
    (by rw [← mulOp_mul, expNegV_mul_expPosV, mulOp_one])
    (by rw [comm_partialX_mulOp, partialX_expPosV, mulOp_zero])
    (by rw [comm_partialX_mulOp, partialX_expNegV, mulOp_zero])
    (by rw [comm_partialY_mulOp, partialY_expPosV])
    (by rw [comm_partialY_mulOp, partialY_expNegV, mulOp_neg])
    (commute_mulOp (darbouxFourExpPosV α β) (darbouxFourCos α β)).eq
    (commute_mulOp (darbouxFourExpPosV α β) (darbouxFourSin α β)).eq
    (commute_mulOp (darbouxFourExpPosV α β) (darbouxFourDenom α β)).eq
    (commute_mulOp (darbouxFourExpPosV α β) (darbouxFourPhi4 α β)).eq
    (commute_mulOp (darbouxFourExpNegV α β) (darbouxFourCos α β)).eq
    (commute_mulOp (darbouxFourExpNegV α β) (darbouxFourSin α β)).eq
    (commute_mulOp (darbouxFourExpNegV α β) (darbouxFourDenom α β)).eq
    (commute_mulOp (darbouxFourExpNegV α β) (darbouxFourPhi4 α β)).eq
    hSC hphi hden hSphi hSD
  have hH : mulOp (darbouxFourPhi4 α β) * (partialX _ hU ^ 2 + partialY _ hU ^ 2) +
      c₄ • mulOp (darbouxFourDenom α β) = ham4 α β c₄ := by
    rw [ham4_def, laplacian_def]
  have hX₂m : (1 / 2 : ℝ) • (mulOp (darbouxFourExpNegV α β) *
        (mulOp (darbouxFourCos α β) * ((2 : ℝ) • partialY _ hU ^ 2 - partialY _ hU) -
          mulOp (darbouxFourSin α β) * ((2 : ℝ) • (partialX _ hU * partialY _ hU) -
            partialX _ hU) -
          (2 * α) • (mulOp (darbouxFourPhi4 α β) * (partialX _ hU ^ 2 + partialY _ hU ^ 2)))) -
      (α * c₄) • (mulOp (darbouxFourExpNegV α β) * mulOp (darbouxFourDenom α β)) =
      pdeX₂Fix α β c₄ := by
    rw [pdeX₂Fix, laplacian_def, mulOp_mul]
  have hX₂p : (1 / 2 : ℝ) • (mulOp (darbouxFourExpPosV α β) *
        (mulOp (darbouxFourCos α β) * ((2 : ℝ) • partialY _ hU ^ 2 + partialY _ hU) +
          mulOp (darbouxFourSin α β) * ((2 : ℝ) • (partialX _ hU * partialY _ hU) +
            partialX _ hU) -
          (2 * α) • (mulOp (darbouxFourPhi4 α β) * (partialX _ hU ^ 2 + partialY _ hU ^ 2)))) -
      (α * c₄) • (mulOp (darbouxFourExpPosV α β) * mulOp (darbouxFourDenom α β)) =
      pdeX₂Plus α β c₄ := by
    rw [pdeX₂Plus, laplacian_def, mulOp_mul]
  dsimp only at h
  refine ⟨?_, ?_⟩
  · rw [pdeX₁_def, ← hH]
    conv_lhs =>
      lhs; rw [← hX₂p]
    conv_lhs =>
      rhs; rw [← hX₂m]
    exact h.1
  · rw [pdeX₁_def, ← hH]
    conv_lhs =>
      lhs; rw [← hX₂m]
    conv_lhs =>
      rhs; rw [← hX₂p]
    exact h.2

/-- Exact third hyperbolic commutator `[X₂^+, -X₂^fix] = 4 X₁³ - 2 β H₄ X₁ + (1/2 + 2 c₄) X₁`
on `SmoothSection (darbouxFourDomain α β)`. -/
theorem comm_pdeX₂Plus_neg_pdeX₂Fix (α β c₄ : ℝ) :
    comm (pdeX₂Plus α β c₄) (-pdeX₂Fix α β c₄) =
      (4 : ℝ) • pdeX₁ α β ^ 3 - (2 * β) • (ham4 α β c₄ * pdeX₁ α β) +
        (1 / 2 + 2 * c₄) • pdeX₁ α β :=
  (abs_hyperbolic_comm_and_casimir α β c₄ (pde_X₂_products α β c₄).1
    (pde_X₂_products α β c₄).2).1

/-- Hyperbolic third commutator `[X₂^{cosh}, F^{cosh}]` (twice `[X₂^+, -X₂^fix]`). -/
theorem comm_pdeX₂Cosh_pdeFCosh (α β c₄ : ℝ) :
    comm (pdeX₂Cosh α β c₄) (pdeFCosh α β c₄) =
      (8 : ℝ) • pdeX₁ α β ^ 3 - (4 * β) • (ham4 α β c₄ * pdeX₁ α β) +
        (1 + 4 * c₄) • pdeX₁ α β := by
  have hF : pdeFCosh α β c₄ = pdeX₂Plus α β c₄ - pdeX₂Fix α β c₄ := by
    rw [pdeFCosh_def, pdeX₂Cosh_def, comm_add_right, comm_pdeX₁_pdeX₂Fix, comm_pdeX₁_pdeX₂Plus]
    abel
  have h1 : comm (pdeX₂Cosh α β c₄) (pdeFCosh α β c₄) =
      (2 : ℝ) • comm (pdeX₂Plus α β c₄) (-pdeX₂Fix α β c₄) := by
    rw [pdeX₂Cosh_def, hF, comm_add_left, comm_sub_right, comm_sub_right, comm_self, comm_self,
      sub_zero, zero_sub, comm_antisymm (pdeX₂Fix α β c₄) (pdeX₂Plus α β c₄),
      ← comm_neg_right, ← two_smul ℝ]
  rw [h1, comm_pdeX₂Plus_neg_pdeX₂Fix, smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
    show (2 : ℝ) * 4 = 8 by norm_num, show (2 : ℝ) * (2 * β) = 4 * β by ring,
    show (2 : ℝ) * (1 / 2 + 2 * c₄) = 1 + 4 * c₄ by ring]

/-- Hyperbolic $D_{\mathrm{IV}}$ PDE Casimir operator matching
`DarbouxFourHyperbolicAlgebra.casimir` at `X₂ = pdeX₂Plus`, `F = -pdeX₂Fix`, and
`q = -2 β H₄ + 1/2 + 2 c₄`. -/
@[expose] noncomputable def pdeCasimir (α β c₄ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxFourDomain α β)) :=
  (1 / 2 : ℝ) • anticomm (pdeX₂Plus α β c₄) (-pdeX₂Fix α β c₄) + pdeX₁ α β ^ 4 +
    (5 / 4 + c₄) • pdeX₁ α β ^ 2 - β • (ham4 α β c₄ * pdeX₁ α β ^ 2)

/-- Definitional equality for `pdeCasimir`. -/
theorem pdeCasimir_def (α β c₄ : ℝ) :
    pdeCasimir α β c₄ =
      (1 / 2 : ℝ) • anticomm (pdeX₂Plus α β c₄) (-pdeX₂Fix α β c₄) + pdeX₁ α β ^ 4 +
        (5 / 4 + c₄) • pdeX₁ α β ^ 2 - β • (ham4 α β c₄ * pdeX₁ α β ^ 2) :=
  rfl

/-- Exact Casimir evaluation `K₄ = -α² H₄² + (β/4) H₄ - (c₄/4) 1` on `SmoothSection`. -/
theorem pdeCasimir_eq (α β c₄ : ℝ) :
    pdeCasimir α β c₄ =
      -α ^ 2 • ham4 α β c₄ ^ 2 + (β / 4) • ham4 α β c₄ - (c₄ / 4) • 1 :=
  (abs_hyperbolic_comm_and_casimir α β c₄ (pde_X₂_products α β c₄).1
    (pde_X₂_products α β c₄).2).2

/-- Exact operator identity on `SmoothSection (darbouxFourDomain α β)` replacing line 689 of
`arXiv:2302.11945v2`. -/
theorem pde_operator_identity (α β c₄ : ℝ) :
    (1 / 2 : ℝ) • anticomm (pdeX₂Plus α β c₄) (-pdeX₂Fix α β c₄) + pdeX₁ α β ^ 4 +
        (5 / 4 + c₄) • pdeX₁ α β ^ 2 - β • (ham4 α β c₄ * pdeX₁ α β ^ 2) +
        α ^ 2 • ham4 α β c₄ ^ 2 - (β / 4) • ham4 α β c₄ + (c₄ / 4) • 1 = 0 := by
  have h := pdeCasimir_eq α β c₄
  rw [pdeCasimir_def] at h
  rw [h]; module

/-- Equivalent hyperbolic $\cosh$-form of `pde_operator_identity` via `pdeX₂Cosh² - pdeFCosh²`. -/
theorem pde_cosh_operator_identity (α β c₄ : ℝ) :
    -(1 / 4 : ℝ) • (pdeX₂Cosh α β c₄ ^ 2 - pdeFCosh α β c₄ ^ 2) + pdeX₁ α β ^ 4 +
        (5 / 4 + c₄) • pdeX₁ α β ^ 2 - β • (ham4 α β c₄ * pdeX₁ α β ^ 2) +
        α ^ 2 • ham4 α β c₄ ^ 2 - (β / 4) • ham4 α β c₄ + (c₄ / 4) • 1 = 0 := by
  have hF : pdeFCosh α β c₄ = pdeX₂Plus α β c₄ - pdeX₂Fix α β c₄ := by
    rw [pdeFCosh_def, pdeX₂Cosh_def, comm_add_right, comm_pdeX₁_pdeX₂Fix, comm_pdeX₁_pdeX₂Plus]
    abel
  have hdiff : -(1 / 4 : ℝ) • (pdeX₂Cosh α β c₄ ^ 2 - pdeFCosh α β c₄ ^ 2) =
      (1 / 2 : ℝ) • anticomm (pdeX₂Plus α β c₄) (-pdeX₂Fix α β c₄) := by
    have h2 : pdeX₂Cosh α β c₄ ^ 2 - pdeFCosh α β c₄ ^ 2 =
        (-2 : ℝ) • anticomm (pdeX₂Plus α β c₄) (-pdeX₂Fix α β c₄) := by
      rw [pdeX₂Cosh_def, hF, sq, sq, anticomm_def, mul_neg, neg_mul, neg_smul, two_smul]
      noncomm_ring
    rw [h2, neg_smul, smul_smul, ← neg_smul, show -(1 / 4 * (-2 : ℝ)) = 1 / 2 by norm_num]
  rw [hdiff]; exact pde_operator_identity α β c₄

/-- `pdeCasimir` commutes with `pdeX₁`, `pdeX₂Plus`, and `pdeX₂Fix` on `SmoothSection`. -/
theorem pdeCasimir_comm_generators (α β c₄ : ℝ) :
    comm (pdeCasimir α β c₄) (pdeX₁ α β) = 0 ∧
      comm (pdeCasimir α β c₄) (pdeX₂Plus α β c₄) = 0 ∧
      comm (pdeCasimir α β c₄) (pdeX₂Fix α β c₄) = 0 := by
  have hc : ∀ X : Module.End ℝ (SmoothSection (darbouxFourDomain α β)),
      comm (ham4 α β c₄) X = 0 → comm (pdeCasimir α β c₄) X = 0 := fun X hX ↦ by
    rw [pdeCasimir_eq]
    simp only [comm_sub_left, comm_add_left, comm_smul_left, comm_one_left,
      sq, comm_mul_left, hX, mul_zero, zero_mul, add_zero, smul_zero, sub_zero]
  exact ⟨hc _ (ham4_comm_pdeX₁ α β c₄), hc _ (ham4_comm_pdeX₂Plus α β c₄),
    hc _ (ham4_comm_pdeX₂Fix α β c₄)⟩

private lemma pt00_mem_d4 : ((0 : ℝ), (0 : ℝ)) ∈ darbouxFourDomain 0 1 := by
  change 1 - 2 * 0 * Real.cos 0 ≠ 0; norm_num

private lemma eval_d4_smul_one_ne_zero (c : ℝ) (hc : c ≠ 0) :
    c • (1 : SmoothSection (darbouxFourDomain 0 1)) ≠ 0 := fun h ↦ by
  rw [← map_one (algebraMap ℝ (SmoothSection (darbouxFourDomain 0 1))), mk_const, mk_smul,
    zero_eq_mk] at h
  exact hc (by simpa using (mk_eq_mk_iff _ _).mp h (0, 0) pt00_mem_d4)

private lemma partialX_one_d4 :
    partialX (darbouxFourDomain 0 1) (isOpen_darbouxFourDomain 0 1) 1 = 0 := by
  rw [← map_one (algebraMap ℝ (SmoothSection (darbouxFourDomain 0 1))), partialX_const]

private lemma partialY_one_d4 :
    partialY (darbouxFourDomain 0 1) (isOpen_darbouxFourDomain 0 1) 1 = 0 := by
  rw [← map_one (algebraMap ℝ (SmoothSection (darbouxFourDomain 0 1))), partialY_const]

private lemma ham4_0_1_1_one :
    ham4 0 1 1 (1 : SmoothSection (darbouxFourDomain 0 1)) = 1 := by
  have hden : darbouxFourDenom 0 1 = 1 := by
    refine mk_eq_of_eqOn fun p _ ↦ ?_
    change (1 - 2 * 0 * Real.cos p.1)⁻¹ = 1; norm_num
  rw [ham4_def, LinearMap.add_apply, mul_apply_eq_comp, laplacian_def, LinearMap.add_apply,
    sq, sq, mul_apply_eq_comp, mul_apply_eq_comp, partialX_one_d4, partialY_one_d4,
    map_zero, map_zero, add_zero, mulOp_apply, mul_zero, zero_add, LinearMap.smul_apply, one_smul,
    mulOp_apply, mul_one, hden]

private lemma pdeX₁_0_1_coordY :
    pdeX₁ 0 1 (coordY (darbouxFourDomain 0 1)) = 1 := by
  rw [pdeX₁_def, partialY_coordY]

private lemma pdeX₂Fix_0_1_1_one :
    pdeX₂Fix 0 1 1 (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
  rw [pdeX₂Fix]
  simp only [mul_zero, zero_mul, zero_smul, sub_zero, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, sq, partialX_one_d4, partialY_one_d4, map_zero, smul_zero, sub_self]

private lemma pdeX₂Plus_0_1_1_one :
    pdeX₂Plus 0 1 1 (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
  rw [pdeX₂Plus]
  simp only [mul_zero, zero_mul, zero_smul, sub_zero, LinearMap.add_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, sq, partialX_one_d4, partialY_one_d4, map_zero, smul_zero, add_zero]

private lemma pdeX₂Fix_0_1_1_coordY :
    pdeX₂Fix 0 1 1 (coordY (darbouxFourDomain 0 1)) =
      -(1 / 2 : ℝ) • (darbouxFourExpNegV 0 1 * darbouxFourCos 0 1) := by
  have hU := isOpen_darbouxFourDomain 0 1
  rw [pdeX₂Fix]
  have h1 : partialY (darbouxFourDomain 0 1) hU (coordY (darbouxFourDomain 0 1)) = 1 :=
    partialY_coordY hU
  have h2 : (partialY (darbouxFourDomain 0 1) hU ^ 2) (coordY (darbouxFourDomain 0 1)) = 0 := by
    rw [sq, mul_apply_eq_comp, h1, partialY_one_d4]
  have h3 : partialX (darbouxFourDomain 0 1) hU (coordY (darbouxFourDomain 0 1)) = 0 :=
    partialX_coordY hU
  have h4 : (partialX (darbouxFourDomain 0 1) hU * partialY (darbouxFourDomain 0 1) hU)
      (coordY (darbouxFourDomain 0 1)) = 0 := by
    rw [mul_apply_eq_comp, h1, partialX_one_d4]
  simp only [mul_zero, zero_smul, sub_zero, LinearMap.smul_apply, mul_apply_eq_comp,
    LinearMap.sub_apply, h1, h2, smul_zero, zero_sub, h4, h3, sub_self, mul_zero,
    mulOp_apply, mul_neg, mul_one, smul_neg, neg_smul]

private lemma pdeX₂Plus_0_1_1_coordY :
    pdeX₂Plus 0 1 1 (coordY (darbouxFourDomain 0 1)) =
      (1 / 2 : ℝ) • (darbouxFourExpPosV 0 1 * darbouxFourCos 0 1) := by
  have hU := isOpen_darbouxFourDomain 0 1
  rw [pdeX₂Plus]
  have h1 : partialY (darbouxFourDomain 0 1) hU (coordY (darbouxFourDomain 0 1)) = 1 :=
    partialY_coordY hU
  have h2 : (partialY (darbouxFourDomain 0 1) hU ^ 2) (coordY (darbouxFourDomain 0 1)) = 0 := by
    rw [sq, mul_apply_eq_comp, h1, partialY_one_d4]
  have h3 : partialX (darbouxFourDomain 0 1) hU (coordY (darbouxFourDomain 0 1)) = 0 :=
    partialX_coordY hU
  have h4 : (partialX (darbouxFourDomain 0 1) hU * partialY (darbouxFourDomain 0 1) hU)
      (coordY (darbouxFourDomain 0 1)) = 0 := by
    rw [mul_apply_eq_comp, h1, partialX_one_d4]
  simp only [mul_zero, zero_smul, sub_zero, LinearMap.smul_apply, mul_apply_eq_comp,
    LinearMap.add_apply, h1, h2, smul_zero, zero_add, h4, h3, add_zero, mulOp_apply, mul_one]

/-- Counterexample on `SmoothSection (darbouxFourDomain 0 1)` disproving literal `\eqref{eq:44}`
(`arXiv:2302.11945v2`, line 687) for both `pdeX₂Fix` and `(pdeX₁, pdeX₂Plus, -pdeX₂Fix)`. -/
theorem erratum_eq44_PDE :
    comm (pdeX₁ 0 1) (comm (pdeX₁ 0 1) (pdeX₂Fix 0 1 1)) ≠ -pdeX₂Fix 0 1 1 ∧
      (comm (pdeX₂Fix 0 1 1) (comm (pdeX₁ 0 1) (pdeX₂Fix 0 1 1)) = 0 ∧
        (4 : ℝ) • pdeX₁ 0 1 ^ 3 - (2 * 1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1) +
          (1 / 2 - 2 * 0 * 1 : ℝ) • pdeX₁ 0 1 ≠ 0) ∧
      comm (pdeX₂Plus 0 1 1) (-pdeX₂Fix 0 1 1) ≠
        (4 : ℝ) • pdeX₁ 0 1 ^ 3 - (2 * 1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1) +
          (1 / 2 - 2 * 0 * 1 : ℝ) • pdeX₁ 0 1 := by
  have hX2_ne : pdeX₂Fix 0 1 1 (coordY (darbouxFourDomain 0 1)) ≠ 0 := by
    intro h
    rw [pdeX₂Fix_0_1_1_coordY, darbouxFourExpNegV, darbouxFourCos, liftY_def, liftX_def,
      mk_mul, mk_smul, zero_eq_mk] at h
    have hmk := (mk_eq_mk_iff _ _).mp h (0, 0) pt00_mem_d4
    norm_num [Real.exp_zero, Real.cos_zero] at hmk
  have hX1_3 : (pdeX₁ 0 1 ^ 3) (coordY (darbouxFourDomain 0 1)) = 0 := by
    rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp, pdeX₁_0_1_coordY, pdeX₁_def,
      partialY_one_d4, map_zero]
  have hrhs_ne : ((4 : ℝ) • pdeX₁ 0 1 ^ 3 - (2 * 1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1) +
      (1 / 2 - 2 * 0 * 1 : ℝ) • pdeX₁ 0 1) ≠ 0 := by
    intro h
    have h1 := congrArg (· (coordY (darbouxFourDomain 0 1))) h
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      hX1_3, smul_zero, zero_sub, pdeX₁_0_1_coordY, ham4_0_1_1_one, LinearMap.zero_apply] at h1
    have h1' : (-(3 / 2 : ℝ)) • (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
      calc (-(3 / 2 : ℝ)) • (1 : SmoothSection (darbouxFourDomain 0 1))
          = -((2 * 1 : ℝ) • 1) + (1 / 2 - 2 * 0 * 1 : ℝ) • 1 := by module
        _ = 0 := h1
    exact eval_d4_smul_one_ne_zero (-(3 / 2)) (by norm_num) h1'
  refine ⟨?_, ⟨?_, hrhs_ne⟩, ?_⟩
  · intro heq
    rw [comm_pdeX₁_pdeX₂Fix, comm_neg_right, comm_pdeX₁_pdeX₂Fix, neg_neg] at heq
    have h2 : (2 : ℝ) • pdeX₂Fix 0 1 1 (coordY (darbouxFourDomain 0 1)) = 0 := by
      have h0 : (2 : ℝ) • pdeX₂Fix 0 1 1 = 0 := by
        calc (2 : ℝ) • pdeX₂Fix 0 1 1 = pdeX₂Fix 0 1 1 - -pdeX₂Fix 0 1 1 := by
              rw [sub_neg_eq_add, two_smul]
          _ = 0 := sub_eq_zero.mpr heq
      rw [← LinearMap.smul_apply, h0, LinearMap.zero_apply]
    exact hX2_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  · rw [comm_pdeX₁_pdeX₂Fix, comm_neg_right, comm_self, neg_zero]
  · intro heq
    rw [comm_pdeX₂Plus_neg_pdeX₂Fix] at heq
    have hsub : (2 : ℝ) • pdeX₁ 0 1 = 0 := by
      have h0 := sub_eq_zero.mpr heq
      calc (2 : ℝ) • pdeX₁ 0 1 =
            ((4 : ℝ) • pdeX₁ 0 1 ^ 3 - (2 * 1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1) +
              (1 / 2 + 2 * 1 : ℝ) • pdeX₁ 0 1) -
            ((4 : ℝ) • pdeX₁ 0 1 ^ 3 - (2 * 1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1) +
              (1 / 2 - 2 * 0 * 1 : ℝ) • pdeX₁ 0 1) := by module
        _ = 0 := h0
    have h1 := congrArg (· (coordY (darbouxFourDomain 0 1))) hsub
    rw [LinearMap.smul_apply, pdeX₁_0_1_coordY, LinearMap.zero_apply] at h1
    exact eval_d4_smul_one_ne_zero 2 (by norm_num) h1

/-- Counterexample on `SmoothSection (darbouxFourDomain 0 1)` disproving literal line 689 of
`arXiv:2302.11945v2` (`-1/2 {X₂, F} + H₄² + β H₄ X₁² + X₁⁴ + β H₄ + (5 + 4 c₄) X₁² + 4 c₄ = 0`)
for both `(pdeX₂Plus, -pdeX₂Fix)` and `(pdeX₂Fix, comm pdeX₁ pdeX₂Fix)`. -/
theorem erratum_line689_operator_identity_PDE :
    -(1 / 2 : ℝ) • anticomm (pdeX₂Plus 0 1 1) (-pdeX₂Fix 0 1 1) + ham4 0 1 1 ^ 2 +
        (1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1 ^ 2) + pdeX₁ 0 1 ^ 4 + (1 : ℝ) • ham4 0 1 1 +
        (5 + 4 * 1 : ℝ) • pdeX₁ 0 1 ^ 2 + (4 * 1 : ℝ) • 1 ≠ 0 ∧
      -(1 / 2 : ℝ) • anticomm (pdeX₂Fix 0 1 1) (comm (pdeX₁ 0 1) (pdeX₂Fix 0 1 1)) +
        ham4 0 1 1 ^ 2 + (1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1 ^ 2) + pdeX₁ 0 1 ^ 4 +
        (1 : ℝ) • ham4 0 1 1 + (5 + 4 * 1 : ℝ) • pdeX₁ 0 1 ^ 2 + (4 * 1 : ℝ) • 1 ≠ 0 := by
  have hX1_one : pdeX₁ 0 1 (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
    rw [pdeX₁_def, partialY_one_d4]
  have hH2 : (ham4 0 1 1 ^ 2) (1 : SmoothSection (darbouxFourDomain 0 1)) = 1 := by
    rw [sq, mul_apply_eq_comp, ham4_0_1_1_one, ham4_0_1_1_one]
  have hX1_2 : (pdeX₁ 0 1 ^ 2) (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
    rw [sq, mul_apply_eq_comp, hX1_one, map_zero]
  have hX1_4 : (pdeX₁ 0 1 ^ 4) (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
    rw [pow_succ, mul_apply_eq_comp, hX1_one, map_zero]
  have hanti1 : (-(1 / 2 : ℝ) • anticomm (pdeX₂Plus 0 1 1) (-pdeX₂Fix 0 1 1))
      (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
    rw [LinearMap.smul_apply, anticomm_def, mul_neg, neg_mul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.neg_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      pdeX₂Fix_0_1_1_one, pdeX₂Plus_0_1_1_one, map_zero, map_zero, neg_zero, add_zero, smul_zero]
  have hanti2 : (-(1 / 2 : ℝ) • anticomm (pdeX₂Fix 0 1 1) (comm (pdeX₁ 0 1) (pdeX₂Fix 0 1 1)))
      (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
    rw [comm_pdeX₁_pdeX₂Fix, LinearMap.smul_apply, anticomm_def, mul_neg, neg_mul,
      LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
      pdeX₂Fix_0_1_1_one, map_zero, neg_zero, add_zero, smul_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (· (1 : SmoothSection (darbouxFourDomain 0 1))) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, hanti1, hH2,
      hX1_2, hX1_4, map_zero, smul_zero, zero_add, add_zero, ham4_0_1_1_one, one_apply_eq_self,
      LinearMap.zero_apply] at h1
    have h6 : (6 : ℝ) • (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
      calc (6 : ℝ) • (1 : SmoothSection (darbouxFourDomain 0 1))
          = 1 + (1 : ℝ) • 1 + (4 * 1 : ℝ) • 1 := by module
        _ = 0 := h1
    exact eval_d4_smul_one_ne_zero 6 (by norm_num) h6
  · have h1 := congrArg (· (1 : SmoothSection (darbouxFourDomain 0 1))) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, hanti2, hH2,
      hX1_2, hX1_4, map_zero, smul_zero, zero_add, add_zero, ham4_0_1_1_one, one_apply_eq_self,
      LinearMap.zero_apply] at h1
    have h6 : (6 : ℝ) • (1 : SmoothSection (darbouxFourDomain 0 1)) = 0 := by
      calc (6 : ℝ) • (1 : SmoothSection (darbouxFourDomain 0 1))
          = 1 + (1 : ℝ) • 1 + (4 * 1 : ℝ) • 1 := by module
        _ = 0 := h1
    exact eval_d4_smul_one_ne_zero 6 (by norm_num) h6

private lemma hyp_casimir_reduce {E : Type*} [Ring E] [Algebra ℝ E] (A X₁ H : E)
    (hid : (1 / 2 : ℝ) • A + X₁ ^ 4 + (5 / 4 + 1 : ℝ) • X₁ ^ 2 -
      (1 : ℝ) • (H * X₁ ^ 2) + (0 : ℝ) ^ 2 • H ^ 2 - (1 / 4 : ℝ) • H +
      (1 / 4 : ℝ) • (1 : E) = 0) :
    -(1 / 2 : ℝ) • A + (1 : ℝ) • (H * X₁ ^ 2) + X₁ ^ 4 + (5 + 4 * 1 : ℝ) • X₁ ^ 2 =
      (2 : ℝ) • X₁ ^ 4 + (45 / 4 : ℝ) • X₁ ^ 2 - (1 / 4 : ℝ) • H + (1 / 4 : ℝ) • 1 := by
  rw [zero_pow (by norm_num), zero_smul, add_zero] at hid
  calc -(1 / 2 : ℝ) • A + (1 : ℝ) • (H * X₁ ^ 2) + X₁ ^ 4 + (5 + 4 * 1 : ℝ) • X₁ ^ 2
      = -((1 / 2 : ℝ) • A + X₁ ^ 4 + (5 / 4 + 1 : ℝ) • X₁ ^ 2 -
          (1 : ℝ) • (H * X₁ ^ 2) - (1 / 4 : ℝ) • H + (1 / 4 : ℝ) • 1) +
          ((2 : ℝ) • X₁ ^ 4 + (45 / 4 : ℝ) • X₁ ^ 2 - (1 / 4 : ℝ) • H + (1 / 4 : ℝ) • 1) := by
        module
    _ = (2 : ℝ) • X₁ ^ 4 + (45 / 4 : ℝ) • X₁ ^ 2 - (1 / 4 : ℝ) • H + (1 / 4 : ℝ) • 1 := by
        rw [hid, neg_zero, zero_add]

private lemma hyp_comm_reduce {E : Type*} [Ring E] [Algebra ℝ E] (X₁ X₂p H : E)
    (hH : comm H X₂p = 0) :
    comm ((2 : ℝ) • X₁ ^ 4 + (45 / 4 : ℝ) • X₁ ^ 2 - (1 / 4 : ℝ) • H + (1 / 4 : ℝ) • 1) X₂p =
      (2 : ℝ) • comm (X₁ ^ 4) X₂p + (45 / 4 : ℝ) • comm (X₁ ^ 2) X₂p := by
  rw [comm_add_left, comm_sub_left, comm_add_left, comm_smul_left, comm_smul_left,
    comm_smul_left, comm_smul_left, comm_one_left, smul_zero, hH, smul_zero, sub_zero, add_zero]

private lemma fix_comm_reduce {E : Type*} [Ring E] [Algebra ℝ E] (X₁ X₂ H : E)
    (h12 : comm X₁ X₂ = -X₂) (hH : comm H X₁ = 0) :
    comm X₁ (-(1 / 2 : ℝ) • anticomm X₂ (comm X₁ X₂) + (1 : ℝ) • (H * X₁ ^ 2) +
        X₁ ^ 4 + (5 + 4 * 1 : ℝ) • X₁ ^ 2) =
      -(2 : ℝ) • X₂ ^ 2 := by
  have hanti : -(1 / 2 : ℝ) • anticomm X₂ (comm X₁ X₂) = X₂ ^ 2 := by
    rw [h12, anticomm_def, mul_neg, neg_mul, ← sq]; module
  have h12sq : comm X₁ (X₁ ^ 2) = 0 := (comm_eq_zero_iff_commute _ _).mpr (Commute.self_pow _ 2)
  have h14 : comm X₁ (X₁ ^ 4) = 0 := (comm_eq_zero_iff_commute _ _).mpr (Commute.self_pow _ 4)
  have hH2 : comm X₁ (H * X₁ ^ 2) = 0 := by
    rw [comm_mul_right, comm_antisymm X₁ H, hH, neg_zero, zero_mul, zero_add, h12sq, mul_zero]
  have hX2_sq : comm X₁ (X₂ ^ 2) = -(2 : ℝ) • X₂ ^ 2 := by
    rw [sq, comm_mul_right, h12, neg_mul, mul_neg, ← sq]; module
  rw [hanti, comm_add_right, comm_add_right, comm_add_right, comm_smul_right, comm_smul_right,
    hH2, h14, h12sq, hX2_sq, smul_zero, smul_zero, add_zero, add_zero, add_zero]

private lemma comm_apply_of_apply_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A B : Module.End ℝ M) (x : M) (hx : A x = 0) : comm A B x = A (B x) := by
  rw [comm_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx, map_zero, sub_zero]

private lemma erratum_line691_casimir_PDE_hyp :
    (let K_hyp := -(1 / 2 : ℝ) • anticomm (pdeX₂Plus 0 1 1) (-pdeX₂Fix 0 1 1) +
        (1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1 ^ 2) + pdeX₁ 0 1 ^ 4 +
        (5 + 4 * 1 : ℝ) • pdeX₁ 0 1 ^ 2;
      comm K_hyp (pdeX₂Plus 0 1 1) ≠ 0) := by
  intro K_hyp hzero
  dsimp only [K_hyp] at hzero
  have hX1_2_y : (pdeX₁ 0 1 ^ 2) (coordY (darbouxFourDomain 0 1)) = 0 := by
    rw [sq, mul_apply_eq_comp, pdeX₁_0_1_coordY, pdeX₁_def, partialY_one_d4]
  have hX1_4_y : (pdeX₁ 0 1 ^ 4) (coordY (darbouxFourDomain 0 1)) = 0 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, mul_apply_eq_comp, hX1_2_y, map_zero]
  have hK := hyp_casimir_reduce (anticomm (pdeX₂Plus 0 1 1) (-pdeX₂Fix 0 1 1))
    (pdeX₁ 0 1) (ham4 0 1 1) (pde_operator_identity 0 1 1)
  have hK_comm := hyp_comm_reduce (pdeX₁ 0 1) (pdeX₂Plus 0 1 1) (ham4 0 1 1)
    (ham4_comm_pdeX₂Plus 0 1 1)
  have hc4 := comm_apply_of_apply_eq_zero (pdeX₁ 0 1 ^ 4) (pdeX₂Plus 0 1 1)
    (coordY (darbouxFourDomain 0 1)) hX1_4_y
  have hc2 := comm_apply_of_apply_eq_zero (pdeX₁ 0 1 ^ 2) (pdeX₂Plus 0 1 1)
    (coordY (darbouxFourDomain 0 1)) hX1_2_y
  have hev : (2 : ℝ) • (pdeX₁ 0 1 ^ 4) (pdeX₂Plus 0 1 1 (coordY (darbouxFourDomain 0 1))) +
      (45 / 4 : ℝ) • (pdeX₁ 0 1 ^ 2) (pdeX₂Plus 0 1 1 (coordY (darbouxFourDomain 0 1))) = 0 := by
    have h0 := congrArg (· (coordY (darbouxFourDomain 0 1))) hzero
    rw [hK, hK_comm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hc4, hc2,
      LinearMap.zero_apply] at h0
    exact h0
  have hX1_Xp : pdeX₁ 0 1 (pdeX₂Plus 0 1 1 (coordY (darbouxFourDomain 0 1))) =
      pdeX₂Plus 0 1 1 (coordY (darbouxFourDomain 0 1)) := by
    have hcomm := congrArg (· (coordY (darbouxFourDomain 0 1))) (comm_pdeX₁_pdeX₂Plus 0 1 1)
    rw [comm_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      pdeX₁_0_1_coordY, pdeX₂Plus_0_1_1_one, sub_zero] at hcomm
    exact hcomm
  have hpow_Xp : ∀ n : ℕ, (pdeX₁ 0 1 ^ n) (pdeX₂Plus 0 1 1 (coordY (darbouxFourDomain 0 1))) =
      pdeX₂Plus 0 1 1 (coordY (darbouxFourDomain 0 1)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hX1_Xp]
  rw [hpow_Xp 4, hpow_Xp 2, ← add_smul, smul_eq_zero] at hev
  rcases hev with hzero_c | hXp_zero
  · norm_num at hzero_c
  · rw [pdeX₂Plus_0_1_1_coordY, darbouxFourExpPosV, darbouxFourCos, liftY_def, liftX_def,
      mk_mul, mk_smul, zero_eq_mk] at hXp_zero
    have hmk := (mk_eq_mk_iff _ _).mp hXp_zero (0, 0) pt00_mem_d4
    norm_num [Real.exp_zero, Real.cos_zero] at hmk

private lemma erratum_line691_casimir_PDE_fix :
    (let K_fix := -(1 / 2 : ℝ) • anticomm (pdeX₂Fix 0 1 1) (comm (pdeX₁ 0 1) (pdeX₂Fix 0 1 1)) +
        (1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1 ^ 2) + pdeX₁ 0 1 ^ 4 +
        (5 + 4 * 1 : ℝ) • pdeX₁ 0 1 ^ 2;
      comm (pdeX₁ 0 1) K_fix ≠ 0) := by
  intro K_fix hzero
  dsimp only [K_fix] at hzero
  have hK_comm := fix_comm_reduce (pdeX₁ 0 1) (pdeX₂Fix 0 1 1) (ham4 0 1 1)
    (comm_pdeX₁_pdeX₂Fix 0 1 1) (ham4_comm_pdeX₁ 0 1 1)
  have hev := congrArg (· (coordY (darbouxFourDomain 0 1))) hzero
  rw [hK_comm, LinearMap.smul_apply, sq, mul_apply_eq_comp, pdeX₂Fix_0_1_1_coordY,
    map_smul, smul_smul, LinearMap.zero_apply] at hev
  have hU := isOpen_darbouxFourDomain 0 1
  have hdx_ec : partialX (darbouxFourDomain 0 1) hU
      (darbouxFourExpNegV 0 1 * darbouxFourCos 0 1) =
      -(darbouxFourExpNegV 0 1 * darbouxFourSin 0 1) := by
    rw [partialX_mul, partialX_expNegV, zero_mul, zero_add, partialX_cos, mul_neg]
  have hdy_ec : partialY (darbouxFourDomain 0 1) hU
      (darbouxFourExpNegV 0 1 * darbouxFourCos 0 1) =
      -(darbouxFourExpNegV 0 1 * darbouxFourCos 0 1) := by
    rw [partialY_mul, partialY_expNegV, partialY_cos, mul_zero, add_zero, neg_mul]
  have hdy2_ec : (partialY (darbouxFourDomain 0 1) hU ^ 2)
      (darbouxFourExpNegV 0 1 * darbouxFourCos 0 1) =
      darbouxFourExpNegV 0 1 * darbouxFourCos 0 1 := by
    rw [sq, mul_apply_eq_comp, hdy_ec, map_neg, hdy_ec, neg_neg]
  have hdxdy_ec : (partialX (darbouxFourDomain 0 1) hU * partialY (darbouxFourDomain 0 1) hU)
      (darbouxFourExpNegV 0 1 * darbouxFourCos 0 1) =
      darbouxFourExpNegV 0 1 * darbouxFourSin 0 1 := by
    rw [mul_apply_eq_comp, hdy_ec, map_neg, hdx_ec, neg_neg]
  have hX2_ec : pdeX₂Fix 0 1 1 (darbouxFourExpNegV 0 1 * darbouxFourCos 0 1) =
      (3 / 2 : ℝ) • (darbouxFourExpNegV 0 1 * (darbouxFourCos 0 1 *
        (darbouxFourExpNegV 0 1 * darbouxFourCos 0 1) -
        darbouxFourSin 0 1 * (darbouxFourExpNegV 0 1 * darbouxFourSin 0 1))) := by
    rw [pdeX₂Fix]
    simp only [mul_zero, zero_smul, sub_zero, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.sub_apply, hdy2_ec, hdy_ec, hdxdy_ec, hdx_ec, sub_neg_eq_add, mulOp_apply,
      zero_mul]
    have h3 : ∀ x : SmoothSection (darbouxFourDomain 0 1), (2 : ℝ) • x + x = (3 : ℝ) • x :=
      fun x ↦ by module
    rw [h3, h3, mul_smul_comm, mul_smul_comm, ← smul_sub, mul_smul_comm, smul_smul]
    congr 1; norm_num
  rw [hX2_ec] at hev
  simp only [darbouxFourExpNegV, darbouxFourCos, darbouxFourSin, liftY_def, liftX_def,
    mk_mul, mk_sub, mk_smul, zero_eq_mk] at hev
  have hmk := (mk_eq_mk_iff _ _).mp hev (0, 0) pt00_mem_d4
  norm_num [Real.exp_zero, Real.cos_zero, Real.sin_zero] at hmk

/-- Counterexample on `SmoothSection (darbouxFourDomain 0 1)` showing literal line 691 of
`arXiv:2302.11945v2` fails centrality for both `(pdeX₂Plus, -pdeX₂Fix)` (fails `[K₄, X₂^+] = 0`)
and `(pdeX₂Fix, comm pdeX₁ pdeX₂Fix)` (fails `[X₁, K₄] = 0`). -/
theorem erratum_line691_casimir_PDE :
    (let K_hyp := -(1 / 2 : ℝ) • anticomm (pdeX₂Plus 0 1 1) (-pdeX₂Fix 0 1 1) +
        (1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1 ^ 2) + pdeX₁ 0 1 ^ 4 +
        (5 + 4 * 1 : ℝ) • pdeX₁ 0 1 ^ 2;
      comm K_hyp (pdeX₂Plus 0 1 1) ≠ 0) ∧
    (let K_fix := -(1 / 2 : ℝ) • anticomm (pdeX₂Fix 0 1 1) (comm (pdeX₁ 0 1) (pdeX₂Fix 0 1 1)) +
        (1 : ℝ) • (ham4 0 1 1 * pdeX₁ 0 1 ^ 2) + pdeX₁ 0 1 ^ 4 +
        (5 + 4 * 1 : ℝ) • pdeX₁ 0 1 ^ 2;
      comm (pdeX₁ 0 1) K_fix ≠ 0) :=
  ⟨erratum_line691_casimir_PDE_hyp, erratum_line691_casimir_PDE_fix⟩

end PDERealization

end Papers.arxiv_2302_11945.DarbouxFour
