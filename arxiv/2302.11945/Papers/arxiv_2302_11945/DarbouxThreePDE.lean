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
public import Papers.arxiv_2302_11945.DiffOps
public import Papers.arxiv_2302_11945.Whittaker

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Smooth Differential-Operator Realization and Separation of Variables for $D_{\mathrm{III}}$

Smooth 2D differential-operator realization of the 2D Darboux space $D_{\mathrm{III}}$ system
on `SmoothSection (darbouxThreeDomain α β)`, exact algebraic commutator and Casimir verification
in `Module.End ℝ (SmoothSection (darbouxThreeDomain α β))`, separation of variables, Whittaker
ODE solutions, and Section 3.3 errata counterexamples (`arXiv:2302.11945v2`, Section 3.3, lines
576–605).

## Main declarations

- `DarbouxThree.darbouxThreeDomain`, `DarbouxThree.isOpen_darbouxThreeDomain`,
  `DarbouxThree.ham3`, `DarbouxThree.paperHam301`, `DarbouxThree.pdeX₁`, `DarbouxThree.pdeX₂`,
  `DarbouxThree.pdeF`, `DarbouxThree.pdeCasimir`: smooth 2D differential operators on
  `SmoothSection (darbouxThreeDomain α β)`.
- `DarbouxThree.ham3_comm_pdeX₁`, `DarbouxThree.ham3_comm_pdeX₂`, `DarbouxThree.ham3_comm_pdeF`,
  `DarbouxThree.comm_pdeX₁_pdeF`, `DarbouxThree.comm_pdeX₂_pdeF`, `DarbouxThree.pde_casimir_eq`:
  exact symmetry-algebra commutators and Casimir identity.
- `DarbouxThree.darbouxThree_separation_pde`, `DarbouxThree.darbouxThree_whittaker_ode`,
  `DarbouxThree.darbouxThree_whittaker_pde_solution`: separation of variables and Whittaker
  function solutions.
- `DarbouxThree.erratum_paperHam3_not_commute_X₁`,
  `DarbouxThree.erratum_line592_pde_casimir_const`,
  `DarbouxThree.erratum_line597_pde_and_line599_ode`: explicit Section 3.3 errata witnesses.

## Source correspondence

* Section 3.3 (lines 576–605) of Marquette–Zhang–Zhang, `arXiv:2302.11945v2`.

## Formalization Notes

* Line 584: the Hamiltonian potential is printed as `+ c₃ cos(u) φ₃(u)` instead of
  `+ c₃ / (β exp(v) - 2 α)`, breaking `[H₃, X₁] = 0` (`erratum_paperHam3_not_commute_X₁`).
* Line 592: the Casimir constant term is printed as `- c₃² / 16` instead of `- c₃² / 4`
  (`erratum_line592_pde_casimir_const`).
* Lines 597 & 599: line 597 prints `exp(-v) / (β exp(-v) - 2 α) * (∂_u² + ∂_v² + c₃) Ψ = E Ψ`
  and line 599 prints `U'' - (κ² + c₃) U = 0` and
  `V'' + [κ² - (β exp(2v) - 2 α exp(v)) E] V = 0`, both disagreeing with the true separated
  Schrödinger system (`erratum_line597_pde_and_line599_ode`).
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxThree

local instance instSMulCommClassSmoothSection (U : Set (ℝ × ℝ)) :
    SMulCommClass ℝ ℝ (SmoothSection U) :=
  Submodule.Quotient.smulCommClass (vanishingIdeal U) ℝ

section PDERealization

open scoped ContDiff
open SmoothSection

/-- Open domain `U = {(u, v) | β * exp v - 2 * α ≠ 0}` for the 2D $D_{\mathrm{III}}$ system. -/
@[expose] def darbouxThreeDomain (α β : ℝ) : Set (ℝ × ℝ) :=
  {p | β * Real.exp p.2 - 2 * α ≠ 0}

/-- Membership characterization for `darbouxThreeDomain`. -/
@[simp]
theorem mem_darbouxThreeDomain {α β : ℝ} {p : ℝ × ℝ} :
    p ∈ darbouxThreeDomain α β ↔ β * Real.exp p.2 - 2 * α ≠ 0 :=
  Iff.rfl

/-- The domain `darbouxThreeDomain α β` is open in `ℝ × ℝ`. -/
theorem isOpen_darbouxThreeDomain (α β : ℝ) : IsOpen (darbouxThreeDomain α β) :=
  isOpen_ne.preimage ((continuous_const.mul (Real.continuous_exp.comp continuous_snd)).sub
    continuous_const)

private lemma contDiffAt_denom {α β : ℝ} {p : ℝ × ℝ} (hp : p ∈ darbouxThreeDomain α β) :
    ContDiffAt ℝ ∞ (fun v ↦ (β * Real.exp v - 2 * α)⁻¹) p.2 :=
  ((contDiffAt_const.mul Real.contDiff_exp.contDiffAt).sub contDiffAt_const).inv hp

/-- Smooth section `D(v) = (β * exp v - 2 * α)⁻¹` on `darbouxThreeDomain α β`. -/
noncomputable def darbouxThreeDenom (α β : ℝ) : SmoothSection (darbouxThreeDomain α β) :=
  liftY (darbouxThreeDomain α β) (fun v ↦ (β * Real.exp v - 2 * α)⁻¹) fun _ hp ↦
    ((contDiffAt_const.mul Real.contDiff_exp.contDiffAt).sub contDiffAt_const).inv hp

/-- Unfolding lemma for `darbouxThreeDenom`. -/
theorem darbouxThreeDenom_def (α β : ℝ) :
    darbouxThreeDenom α β =
      liftY (darbouxThreeDomain α β) (fun v ↦ (β * Real.exp v - 2 * α)⁻¹) fun _ hp ↦
        ((contDiffAt_const.mul Real.contDiff_exp.contDiffAt).sub contDiffAt_const).inv hp := by
  rfl

/-- Smooth section `φ₃(v) = exp(-v) / (β * exp v - 2 * α)` on `darbouxThreeDomain α β`. -/
noncomputable def darbouxThreePhi3 (α β : ℝ) : SmoothSection (darbouxThreeDomain α β) :=
  liftY (darbouxThreeDomain α β) (fun v ↦ Real.exp (-v) / (β * Real.exp v - 2 * α))
    fun _ hp ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt.div
      ((contDiffAt_const.mul Real.contDiff_exp.contDiffAt).sub contDiffAt_const) hp

/-- Unfolding lemma for `darbouxThreePhi3`. -/
theorem darbouxThreePhi3_def (α β : ℝ) :
    darbouxThreePhi3 α β =
      liftY (darbouxThreeDomain α β) (fun v ↦ Real.exp (-v) / (β * Real.exp v - 2 * α))
        fun _ hp ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt.div
          ((contDiffAt_const.mul Real.contDiff_exp.contDiffAt).sub contDiffAt_const) hp := by
  rfl

/-- Smooth section `(u, v) ↦ sin u` on `darbouxThreeDomain α β`. -/
noncomputable def darbouxThreeSin (α β : ℝ) : SmoothSection (darbouxThreeDomain α β) :=
  liftX (darbouxThreeDomain α β) Real.sin (fun _ _ ↦ Real.contDiff_sin.contDiffAt)

/-- Unfolding lemma for `darbouxThreeSin`. -/
theorem darbouxThreeSin_def (α β : ℝ) :
    darbouxThreeSin α β =
      liftX (darbouxThreeDomain α β) Real.sin (fun _ _ ↦ Real.contDiff_sin.contDiffAt) := by rfl

/-- Smooth section `(u, v) ↦ cos u` on `darbouxThreeDomain α β`. -/
noncomputable def darbouxThreeCos (α β : ℝ) : SmoothSection (darbouxThreeDomain α β) :=
  liftX (darbouxThreeDomain α β) Real.cos (fun _ _ ↦ Real.contDiff_cos.contDiffAt)

/-- Unfolding lemma for `darbouxThreeCos`. -/
theorem darbouxThreeCos_def (α β : ℝ) :
    darbouxThreeCos α β =
      liftX (darbouxThreeDomain α β) Real.cos (fun _ _ ↦ Real.contDiff_cos.contDiffAt) := by rfl

/-- Smooth section `(u, v) ↦ exp(-v)` on `darbouxThreeDomain α β`. -/
noncomputable def darbouxThreeExpNegV (α β : ℝ) : SmoothSection (darbouxThreeDomain α β) :=
  liftY (darbouxThreeDomain α β) (fun v ↦ Real.exp (-v))
    (fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt)

/-- Unfolding lemma for `darbouxThreeExpNegV`. -/
theorem darbouxThreeExpNegV_def (α β : ℝ) :
    darbouxThreeExpNegV α β =
      liftY (darbouxThreeDomain α β) (fun v ↦ Real.exp (-v))
        (fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt) := by rfl

/-- Smooth section `(u, v) ↦ exp v` on `darbouxThreeDomain α β`. -/
noncomputable def darbouxThreeExpPosV (α β : ℝ) : SmoothSection (darbouxThreeDomain α β) :=
  liftY (darbouxThreeDomain α β) Real.exp (fun _ _ ↦ Real.contDiff_exp.contDiffAt)

/-- Unfolding lemma for `darbouxThreeExpPosV`. -/
theorem darbouxThreeExpPosV_def (α β : ℝ) :
    darbouxThreeExpPosV α β =
      liftY (darbouxThreeDomain α β) Real.exp (fun _ _ ↦ Real.contDiff_exp.contDiffAt) := by rfl

/-- Schrödinger operator $\hat{\mathcal{H}}_3 = \varphi_3(v)(\partial_u^2 + \partial_v^2) +
\frac{c_3}{\beta \exp(v) - 2 \alpha}$ on `SmoothSection (darbouxThreeDomain α β)`. -/
noncomputable def ham3 (α β c₃ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxThreeDomain α β)) :=
  mulOp (darbouxThreePhi3 α β) * laplacian _ (isOpen_darbouxThreeDomain α β) +
    c₃ • mulOp (darbouxThreeDenom α β)

/-- Unfolding lemma for `ham3`. -/
theorem ham3_def (α β c₃ : ℝ) :
    ham3 α β c₃ =
      mulOp (darbouxThreePhi3 α β) * laplacian _ (isOpen_darbouxThreeDomain α β) +
        c₃ • mulOp (darbouxThreeDenom α β) := by rfl

/-- Literal line 584 Hamiltonian at `(α = 0, β = 1)` with potential `+ c₃ cos(u) φ₃(u)`. -/
noncomputable def paperHam301 (c₃ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxThreeDomain 0 1)) :=
  mulOp (darbouxThreePhi3 0 1) * laplacian _ (isOpen_darbouxThreeDomain 0 1) +
    c₃ • mulOp (darbouxThreeCos 0 1 *
      liftX (darbouxThreeDomain 0 1) (fun u ↦ Real.exp (-u) / Real.exp u) fun _ _ ↦
        (Real.contDiff_exp.comp contDiff_neg).contDiffAt.div
          Real.contDiff_exp.contDiffAt (Real.exp_ne_zero _))

/-- Unfolding lemma for `paperHam301`. -/
theorem paperHam301_def (c₃ : ℝ) :
    paperHam301 c₃ =
      mulOp (darbouxThreePhi3 0 1) * laplacian _ (isOpen_darbouxThreeDomain 0 1) +
        c₃ • mulOp (darbouxThreeCos 0 1 *
          liftX (darbouxThreeDomain 0 1) (fun u ↦ Real.exp (-u) / Real.exp u) fun _ _ ↦
            (Real.contDiff_exp.comp contDiff_neg).contDiffAt.div
              Real.contDiff_exp.contDiffAt (Real.exp_ne_zero _)) := by rfl

/-- First-order symmetry $\hat{X}_1 = \partial_u$ on `SmoothSection (darbouxThreeDomain α β)`. -/
noncomputable def pdeX₁ (α β : ℝ) :
    Module.End ℝ (SmoothSection (darbouxThreeDomain α β)) :=
  partialX _ (isOpen_darbouxThreeDomain α β)

/-- Unfolding lemma for `pdeX₁`. -/
theorem pdeX₁_def (α β : ℝ) :
    pdeX₁ α β = partialX _ (isOpen_darbouxThreeDomain α β) := by rfl

/-- Second-order integral $\hat{X}_2$ on `SmoothSection (darbouxThreeDomain α β)`
(`arXiv:2302.11945v2`, lines 585–587). -/
noncomputable def pdeX₂ (α β c₃ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxThreeDomain α β)) :=
  let hU := isOpen_darbouxThreeDomain α β
  (1 / 2 : ℝ) • (mulOp (darbouxThreeExpNegV α β) *
      (mulOp (darbouxThreeCos α β) * ((2 : ℝ) • partialX _ hU ^ 2 + partialY _ hU) +
        mulOp (darbouxThreeSin α β) * ((2 : ℝ) • (partialX _ hU * partialY _ hU) - partialX _ hU) +
        (2 * α) • (mulOp (darbouxThreeCos α β * darbouxThreeDenom α β) * laplacian _ hU))) +
    (β * c₃ / 2) • mulOp (darbouxThreeExpPosV α β * darbouxThreeCos α β * darbouxThreeDenom α β)

/-- Unfolding lemma for `pdeX₂`. -/
theorem pdeX₂_def (α β c₃ : ℝ) :
    let hU := isOpen_darbouxThreeDomain α β
    pdeX₂ α β c₃ =
      (1 / 2 : ℝ) • (mulOp (darbouxThreeExpNegV α β) *
          (mulOp (darbouxThreeCos α β) * ((2 : ℝ) • partialX _ hU ^ 2 + partialY _ hU) +
            mulOp (darbouxThreeSin α β) *
              ((2 : ℝ) • (partialX _ hU * partialY _ hU) - partialX _ hU) +
            (2 * α) • (mulOp (darbouxThreeCos α β * darbouxThreeDenom α β) * laplacian _ hU))) +
        (β * c₃ / 2) •
          mulOp (darbouxThreeExpPosV α β * darbouxThreeCos α β * darbouxThreeDenom α β) := by rfl

/-- Commutator integral $\hat{F} = [\hat{X}_1, \hat{X}_2]$ on
`SmoothSection (darbouxThreeDomain α β)`. -/
noncomputable def pdeF (α β c₃ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxThreeDomain α β)) :=
  comm (pdeX₁ α β) (pdeX₂ α β c₃)

/-- Unfolding lemma for `pdeF`. -/
theorem pdeF_def (α β c₃ : ℝ) :
    pdeF α β c₃ = comm (pdeX₁ α β) (pdeX₂ α β c₃) := by rfl

/-- Casimir operator $K_3 = \hat{F}^2 + \hat{X}_2^2 - \beta \hat{\mathcal{H}}_3 \hat{X}_1^2$
on `SmoothSection (darbouxThreeDomain α β)`. -/
noncomputable def pdeCasimir (α β c₃ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxThreeDomain α β)) :=
  pdeF α β c₃ ^ 2 + pdeX₂ α β c₃ ^ 2 - β • (ham3 α β c₃ * pdeX₁ α β ^ 2)

/-- Unfolding lemma for `pdeCasimir`. -/
theorem pdeCasimir_def (α β c₃ : ℝ) :
    pdeCasimir α β c₃ =
      pdeF α β c₃ ^ 2 + pdeX₂ α β c₃ ^ 2 - β • (ham3 α β c₃ * pdeX₁ α β ^ 2) := by rfl

private lemma comm_mulOp_eq_zero (α β : ℝ) (f g : SmoothSection (darbouxThreeDomain α β)) :
    comm (mulOp f) (mulOp g) = 0 :=
  (comm_eq_zero_iff_commute _ _).mpr (commute_mulOp f g)

private lemma partialX_sin (α β : ℝ) :
    partialX _ (isOpen_darbouxThreeDomain α β) (darbouxThreeSin α β) = darbouxThreeCos α β := by
  rw [darbouxThreeSin_def, darbouxThreeCos_def]
  exact partialX_liftX_of_hasDerivAt _ _ _ fun p _ ↦ Real.hasDerivAt_sin p.1

private lemma partialX_cos (α β : ℝ) :
    partialX _ (isOpen_darbouxThreeDomain α β) (darbouxThreeCos α β) = -darbouxThreeSin α β := by
  rw [darbouxThreeCos_def, ← neg_one_smul ℝ (darbouxThreeSin α β), darbouxThreeSin_def,
    liftX_smul]
  refine partialX_liftX_of_hasDerivAt _ _ _ fun p _ ↦ ?_
  simpa using Real.hasDerivAt_cos p.1

private lemma partialY_expNegV (α β : ℝ) :
    partialY _ (isOpen_darbouxThreeDomain α β) (darbouxThreeExpNegV α β) =
      -darbouxThreeExpNegV α β := by
  rw [← neg_one_smul ℝ (darbouxThreeExpNegV α β), darbouxThreeExpNegV_def, liftY_smul]
  refine partialY_liftY_of_hasDerivAt _ _ _ fun p _ ↦ ?_
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_id p.2).neg

private lemma partialY_denom (α β : ℝ) :
    partialY _ (isOpen_darbouxThreeDomain α β) (darbouxThreeDenom α β) =
      -darbouxThreeDenom α β - (2 * α) • darbouxThreeDenom α β ^ 2 := by
  have hd : ∀ p ∈ darbouxThreeDomain α β,
      ContDiffAt ℝ ∞ (fun v ↦ (-1 : ℝ) * (β * Real.exp v - 2 * α)⁻¹ -
        (2 * α) * ((β * Real.exp v - 2 * α)⁻¹ * (β * Real.exp v - 2 * α)⁻¹)) p.2 :=
    fun _ hp ↦ (contDiffAt_const.mul (contDiffAt_denom hp)).sub
      (contDiffAt_const.mul ((contDiffAt_denom hp).mul (contDiffAt_denom hp)))
  rw [darbouxThreeDenom_def]
  refine (partialY_liftY_of_hasDerivAt _ _ hd fun p hp ↦ ?_).trans ?_
  · have hsub : HasDerivAt (fun v ↦ β * Real.exp v - 2 * α) (β * Real.exp p.2) p.2 := by
      simpa using ((Real.hasDerivAt_exp p.2).const_mul β).sub_const (2 * α)
    refine (hsub.inv hp).congr_deriv ?_; field_simp [hp]; ring
  · rw [sq, ← neg_one_smul ℝ (liftY (darbouxThreeDomain α β) _ fun _ hp ↦ contDiffAt_denom hp),
      liftY_smul, liftY_mul, liftY_smul, liftY_sub]

private lemma darbouxThreePhi3_eq (α β : ℝ) :
    darbouxThreePhi3 α β = darbouxThreeExpNegV α β * darbouxThreeDenom α β := by
  rw [darbouxThreePhi3_def, darbouxThreeExpNegV_def, darbouxThreeDenom_def, liftY_mul]
  exact liftY_eq_of_eqOn fun p _ ↦ div_eq_mul_inv _ _

private lemma darbouxThreeExpNegV_mul_expPosV (α β : ℝ) :
    darbouxThreeExpNegV α β * darbouxThreeExpPosV α β = 1 := by
  rw [darbouxThreeExpNegV_def, darbouxThreeExpPosV_def, liftY_mul, liftY_def, one_eq_mk]
  refine mk_eq_of_eqOn fun p _ ↦ ?_; simp [← Real.exp_add]

private lemma darbouxThreeSin_sq_add_cos_sq (α β : ℝ) :
    darbouxThreeSin α β ^ 2 + darbouxThreeCos α β ^ 2 = 1 := by
  rw [sq, sq, darbouxThreeSin_def, darbouxThreeCos_def, liftX_mul, liftX_mul, liftX_add, liftX_def,
    one_eq_mk]
  refine mk_eq_of_eqOn fun p _ ↦ ?_; simpa [sq] using Real.sin_sq_add_cos_sq p.1

private lemma darbouxThree_beta_expPosV_denom (α β : ℝ) :
    β • (darbouxThreeExpPosV α β * darbouxThreeDenom α β) =
      1 + (2 * α) • darbouxThreeDenom α β := by
  rw [darbouxThreeExpPosV_def, darbouxThreeDenom_def, liftY_mul, liftY_smul, liftY_smul, liftY_def,
    liftY_def, one_eq_mk, mk_add]
  refine mk_eq_of_eqOn fun p hp ↦ ?_
  change β * (Real.exp p.2 * (β * Real.exp p.2 - 2 * α)⁻¹) =
    1 + 2 * α * (β * Real.exp p.2 - 2 * α)⁻¹
  rw [mem_darbouxThreeDomain] at hp; field_simp [hp]; ring

section AbstractAlgebra

variable {R : Type*} [Ring R]

private lemma comm_of_commute {a b : R} (h : a * b = b * a) : comm a b = 0 :=
  (comm_eq_zero_iff_commute a b).mpr h

private lemma comm_sq_eq_zero {a b : R} (h : comm a b = 0) : comm (a ^ 2) b = 0 := by
  rw [sq, comm_mul_left, h, mul_zero, zero_mul, add_zero]

private lemma comm_right_sq_eq_zero {a b : R} (h : comm a b = 0) : comm a (b ^ 2) = 0 := by
  rw [comm_antisymm, comm_sq_eq_zero (by rw [comm_antisymm, h, neg_zero]), neg_zero]

private lemma mul_eq_sub_of_comm {a b c : R} (h : comm a b = c) : a * b = b * a + c := by
  rw [comm_def] at h; rw [← h, add_sub_cancel]

private lemma comm_jacobi (a b c : R) :
    comm a (comm b c) = comm (comm a b) c + comm b (comm a c) := by
  rw [comm_def, comm_def, comm_def, comm_def, comm_def, comm_def]; noncomm_ring

variable [Algebra ℝ R]

private lemma two_smul_eq (x : R) : (2 : ℝ) • x = 2 * x := by rw [two_smul, two_mul]

private lemma four_smul_eq (x : R) : (4 : ℝ) • x = 4 * x := by
  rw [show (4 : ℝ) = 2 + 2 by norm_num, add_smul, two_smul, show (4 : R) = 2 + 2 by norm_num]
  noncomm_ring

private lemma comm_trig_dx {a mS mC dx : R}
    (haS : comm a mS = 0) (haC : comm a mC = 0) (hadx : comm a dx = 0) :
    a * ((2 : ℝ) • (mS * dx) + mC) = ((2 : ℝ) • (mS * dx) + mC) * a := by
  refine ((comm_eq_zero_iff_commute _ _).mp ?_).eq
  rw [comm_add_right, comm_smul_right, comm_mul_right, haS, haC, hadx, mul_zero, zero_mul]
  simp [add_zero, smul_zero]

private lemma abs_ham3_comm_dx {dx dy mphi mD : R} (c₃ : ℝ)
    (hxy : dx * dy = dy * dx) (hdx_phi : comm dx mphi = 0) (hdx_D : comm dx mD = 0) :
    comm (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD) dx = 0 := by
  have hdx_lap : comm dx (dx ^ 2 + dy ^ 2) = 0 := by
    rw [comm_add_right, comm_right_sq_eq_zero (comm_self dx),
      comm_right_sq_eq_zero (comm_of_commute hxy), add_zero]
  rw [comm_add_left, comm_mul_left, comm_smul_left, comm_antisymm mphi dx, hdx_phi, neg_zero,
    zero_mul, comm_antisymm (dx ^ 2 + dy ^ 2) dx, hdx_lap, neg_zero, mul_zero, add_zero,
    comm_antisymm mD dx, hdx_D, neg_zero, smul_zero, add_zero]

private lemma abs_ham3_comm_X₂_eq {dx dy mphi mD mS mC mEN mEP : R} (α β c₃ : ℝ)
    (hEN_C : comm mEN mC = 0) (hEP_C : comm mEP mC = 0)
    (hphi_eq : mphi = mEN * mD) (hb_EP_D : β • (mEP * mD) = (1 : R) + (2 * α) • mD) :
    (1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx) +
        (2 * α) • (mC * mD * (dx ^ 2 + dy ^ 2)))) + (β * c₃ / 2) • (mEP * mC * mD) =
      (1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx))) +
        mC * (α • (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD) + (c₃ / 2 : ℝ) • (1 : R)) := by
  have hmCmphi : mC * mphi = mEN * mC * mD := by
    rw [hphi_eq, ← mul_assoc, ((comm_eq_zero_iff_commute _ _).mp hEN_C).symm.eq]
  have hmCEPD : β • (mEP * mC * mD) = mC + (2 * α) • (mC * mD) := by
    rw [((comm_eq_zero_iff_commute _ _).mp hEP_C).eq, mul_assoc, ← mul_smul_comm, hb_EP_D,
      mul_add, mul_one, mul_smul_comm]
  have hrhs :
      mC * (α • (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD) + (c₃ / 2 : ℝ) • (1 : R)) =
        α • (mC * (mphi * (dx ^ 2 + dy ^ 2))) + ((c₃ / 2 : ℝ) • mC + (c₃ * α) • (mC * mD)) := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, mul_add, mul_smul_comm, smul_add,
      smul_smul, show α * c₃ = c₃ * α by ring]
    abel
  rw [hrhs, mul_add mEN _ ((2 * α) • _), smul_add (1 / 2 : ℝ), mul_smul_comm (2 * α) mEN,
    smul_smul (1 / 2 : ℝ) (2 * α), show (1 / 2 : ℝ) * (2 * α) = α by ring,
    show mEN * (mC * mD * (dx ^ 2 + dy ^ 2)) = mC * (mphi * (dx ^ 2 + dy ^ 2)) by
      rw [← mul_assoc mEN (mC * mD), ← mul_assoc mEN mC mD, ← hmCmphi, mul_assoc],
    show (β * c₃ / 2 : ℝ) • (mEP * mC * mD) = (c₃ / 2 : ℝ) • (β • (mEP * mC * mD)) by
      rw [smul_smul]; ring_nf,
    hmCEPD, smul_add, smul_smul, show (c₃ / 2 : ℝ) * (2 * α) = c₃ * α by ring]
  abel

private lemma abs_ham3_comm_X₂ {dx dy mphi mD mS mC mEN mEP : R} (α β c₃ : ℝ)
    (hxy : dx * dy = dy * dx) (hdx_phi : comm dx mphi = 0) (hdx_D : comm dx mD = 0)
    (hdx_EN : comm dx mEN = 0) (hdy_S : comm dy mS = 0) (hdy_C : comm dy mC = 0)
    (hphi_S : comm mphi mS = 0) (hphi_C : comm mphi mC = 0) (hphi_EN : comm mphi mEN = 0)
    (hD_S : comm mD mS = 0) (hD_C : comm mD mC = 0) (hD_EN : comm mD mEN = 0)
    (hEN_S : comm mEN mS = 0) (hEN_C : comm mEN mC = 0) (hEP_C : comm mEP mC = 0)
    (hdx_S : comm dx mS = mC) (hdx_C : comm dx mC = -mS) (hdy_EN : comm dy mEN = -mEN)
    (hphi_eq : mphi = mEN * mD) (hb_EP_D : β • (mEP * mD) = (1 : R) + (2 * α) • mD)
    (hdy_D : comm dy mD = -mD - (2 * α) • mD ^ 2) :
    comm (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD)
      ((1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx) +
          (2 * α) • (mC * mD * (dx ^ 2 + dy ^ 2)))) + (β * c₃ / 2) • (mEP * mC * mD)) = 0 := by
  rw [abs_ham3_comm_X₂_eq α β c₃ hEN_C hEP_C hphi_eq hb_EP_D, comm_add_right]
  have hdxS := mul_eq_sub_of_comm hdx_S
  have hdxC := mul_eq_sub_of_comm hdx_C
  have hdyS : dy * mS = mS * dy := ((comm_eq_zero_iff_commute _ _).mp hdy_S).eq
  have hdyC : dy * mC = mC * dy := ((comm_eq_zero_iff_commute _ _).mp hdy_C).eq
  have hmphi_S : mphi * mS = mS * mphi := ((comm_eq_zero_iff_commute _ _).mp hphi_S).eq
  have hmphi_dx : mphi * dx = dx * mphi := ((comm_eq_zero_iff_commute _ _).mp hdx_phi).symm.eq
  have hmD_S : mD * mS = mS * mD := ((comm_eq_zero_iff_commute _ _).mp hD_S).eq
  have hmD_dx : mD * dx = dx * mD := ((comm_eq_zero_iff_commute _ _).mp hdx_D).symm.eq
  have hdy_dx : dy * dx = dx * dy := hxy.symm
  have hdy_dx_r : ∀ z : R, dy * (dx * z) = dx * (dy * z) := fun z ↦ by
    rw [← mul_assoc, hdy_dx, mul_assoc]
  have hdx_mS_r : ∀ z : R, dx * (mS * z) = mS * (dx * z) + mC * z := fun z ↦ by
    rw [← mul_assoc, hdxS, add_mul, mul_assoc]
  have hdx_mC_r : ∀ z : R, dx * (mC * z) = mC * (dx * z) - mS * z := fun z ↦ by
    rw [← mul_assoc, hdxC, add_mul, neg_mul, mul_assoc, ← sub_eq_add_neg]
  have hdy_mS_r : ∀ z : R, dy * (mS * z) = mS * (dy * z) := fun z ↦ by
    rw [← mul_assoc, hdyS, mul_assoc]
  have hdy_mC_r : ∀ z : R, dy * (mC * z) = mC * (dy * z) := fun z ↦ by
    rw [← mul_assoc, hdyC, mul_assoc]
  have hlap_dx : comm (dx ^ 2 + dy ^ 2) dx = 0 := by
    rw [comm_antisymm, comm_add_right, comm_right_sq_eq_zero (comm_self dx),
      comm_right_sq_eq_zero (comm_of_commute hxy), add_zero, neg_zero]
  have hlapC : comm (dx ^ 2 + dy ^ 2) mC = -((2 : ℝ) • (mS * dx)) - mC := by
    rw [comm_add_left, sq, comm_mul_left, hdx_C, comm_sq_eq_zero hdy_C, add_zero, mul_neg, neg_mul,
      hdxS, two_smul_eq]; noncomm_ring
  have hlapS : comm (dx ^ 2 + dy ^ 2) mS = (2 : ℝ) • (mC * dx) - mS := by
    rw [comm_add_left, sq, comm_mul_left, hdx_S, comm_sq_eq_zero hdy_S, add_zero, hdxC,
      two_smul_eq]; noncomm_ring
  have hcomm_mphi_dy : comm mphi dy = (2 : ℝ) • mphi + (2 * α) • (mphi * mD) := by
    rw [comm_antisymm, hphi_eq, comm_mul_right, hdy_EN, hdy_D, neg_mul, mul_sub, mul_neg,
      mul_smul_comm, ← hphi_eq, sq, ← mul_assoc mEN mD mD, ← hphi_eq, two_smul]; abel
  have hK_in : mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx) =
      (mC * dx + mS * dy) * dx + dx * (mC * dx + mS * dy) := by
    simp only [two_smul, sq, add_mul, mul_add, mul_sub, mul_assoc, hdx_mC_r, hdx_mS_r, hdy_dx]
    noncomm_ring
  have hcancel : ((2 : ℝ) • dy - (1 : R)) *
        (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx)) =
      ((2 : ℝ) • (mS * dy ^ 2) + (2 : ℝ) • (mC * (dx * dy)) - mC * dx - mS * dy) * dx +
        dx * ((2 : ℝ) • (mS * dy ^ 2) + (2 : ℝ) • (mC * (dx * dy)) - mC * dx - mS * dy) := by
    simp only [two_smul, sq, sub_mul, one_mul, add_mul, mul_add, mul_sub, mul_assoc, hdy_mC_r,
      hdy_mS_r, hdx_mC_r, hdx_mS_r, hdy_dx, hdy_dx_r]; noncomm_ring
  have hcomm_ml_L₁ : comm (mphi * (dx ^ 2 + dy ^ 2)) (mC * dx + mS * dy) =
      mphi * ((2 : ℝ) • (mS * dy ^ 2) + (2 : ℝ) • (mC * (dx * dy)) - mC * dx - mS * dy) +
        (2 * α) • (mphi * mD * mS * (dx ^ 2 + dy ^ 2)) := by
    have hlap_dy : comm (dx ^ 2 + dy ^ 2) dy = 0 := by
      rw [comm_antisymm, comm_add_right, comm_right_sq_eq_zero (comm_of_commute hxy.symm),
        comm_right_sq_eq_zero (comm_self dy), add_zero, neg_zero]
    have hmphi_dx' : comm mphi dx = 0 := by rw [comm_antisymm, hdx_phi, neg_zero]
    have hm_Sm : mS * mphi = mphi * mS := hmphi_S.symm
    have hm_SmD : mS * (mphi * mD) = mphi * mD * mS := by
      rw [← mul_assoc, hm_Sm, mul_assoc, ← hmD_S, ← mul_assoc]
    rw [comm_mul_left, comm_add_right, comm_mul_right, comm_mul_right, hlap_dx, hlap_dy, mul_zero,
      mul_zero, add_zero, add_zero, hlapC, hlapS, comm_add_right, comm_mul_right, comm_mul_right,
      hphi_C, hphi_S, zero_mul, zero_mul, zero_add, zero_add, hmphi_dx', hcomm_mphi_dy, mul_zero,
      zero_add]
    simp only [two_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    rw [hm_SmD, hm_Sm]; noncomm_ring
  have hcomm_ml_dx : comm (mphi * (dx ^ 2 + dy ^ 2)) dx = 0 := by
    rw [comm_mul_left, hlap_dx, mul_zero, zero_add, comm_antisymm mphi dx, hdx_phi, neg_zero,
      zero_mul]
  have hmEN_trig := comm_trig_dx hEN_S hEN_C (by rw [comm_antisymm, hdx_EN, neg_zero])
  have hmphi_trig := comm_trig_dx hphi_S hphi_C (by rw [comm_antisymm, hdx_phi, neg_zero])
  have hcomm_ml_K₀ : comm (mphi * (dx ^ 2 + dy ^ 2))
        ((1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx)))) =
      α • (mphi * ((2 : ℝ) • (mS * dx) + mC) * (mphi * (dx ^ 2 + dy ^ 2))) := by
    have hdy_mEN := mul_eq_sub_of_comm hdy_EN
    have hlap_EN : comm (dx ^ 2 + dy ^ 2) mEN = -(mEN * ((2 : ℝ) • dy - (1 : R))) := by
      rw [comm_add_left, comm_sq_eq_zero hdx_EN, zero_add, sq, comm_mul_left, hdy_EN, mul_neg,
        neg_mul, hdy_mEN, two_smul_eq]; noncomm_ring
    have hm_pe : mphi * mEN = mEN * mphi := ((comm_eq_zero_iff_commute _ _).mp hphi_EN).eq
    have hlap_dx' : (dx ^ 2 + dy ^ 2) * dx = dx * (dx ^ 2 + dy ^ 2) :=
      ((comm_eq_zero_iff_commute _ _).mp hlap_dx).eq
    have h1 : mphi * mD * mS * (dx ^ 2 + dy ^ 2) * dx =
        mphi * (mS * dx) * mD * (dx ^ 2 + dy ^ 2) := by
      rw [mul_assoc _ _ dx, hlap_dx', ← mul_assoc (mphi * mD * mS) dx _, mul_assoc mphi mD mS,
        hmD_S, ← mul_assoc mphi mS mD, mul_assoc (mphi * mS) mD dx, hmD_dx,
        ← mul_assoc (mphi * mS) dx mD, mul_assoc mphi mS dx]
    have h2 : dx * (mphi * mD * mS * (dx ^ 2 + dy ^ 2)) =
        mphi * (dx * mS) * mD * (dx ^ 2 + dy ^ 2) := by
      rw [← mul_assoc dx (mphi * mD * mS), ← mul_assoc dx (mphi * mD) mS, ← mul_assoc dx mphi mD,
        ← hmphi_dx, mul_assoc mphi dx mD, ← hmD_dx, ← mul_assoc mphi mD dx,
        mul_assoc (mphi * mD) dx mS, mul_assoc mphi mD (dx * mS), ← mul_assoc mD dx mS, hmD_dx,
        mul_assoc dx mD mS, hmD_S, ← mul_assoc dx mS mD, ← mul_assoc mphi (dx * mS) mD]
    have hml_Kin : comm (mphi * (dx ^ 2 + dy ^ 2))
          (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx)) =
        mphi * ((2 : ℝ) • (mS * dy ^ 2) + (2 : ℝ) • (mC * (dx * dy)) - mC * dx - mS * dy) * dx +
          dx * (mphi * ((2 : ℝ) • (mS * dy ^ 2) + (2 : ℝ) • (mC * (dx * dy)) - mC * dx - mS * dy)) +
          (2 * α) • (mphi * ((2 : ℝ) • (mS * dx) + mC) * mD * (dx ^ 2 + dy ^ 2)) := by
      have hsmul :
          (2 * α) • (mphi * mD * mS * (dx ^ 2 + dy ^ 2) * dx) +
              (2 * α) • (dx * (mphi * mD * mS * (dx ^ 2 + dy ^ 2))) =
            (2 * α) • (mphi * ((2 : ℝ) • (mS * dx) + mC) * mD * (dx ^ 2 + dy ^ 2)) := by
        rw [← smul_add, h1, h2, ← add_mul, ← add_mul, ← mul_add, hdxS, two_smul, ← add_assoc]
      rw [hK_in, comm_add_right, comm_mul_right, comm_mul_right, hcomm_ml_dx, mul_zero, zero_mul,
        add_zero, zero_add, hcomm_ml_L₁, add_mul _ ((2 * α) • _) dx, mul_add dx, smul_mul_assoc,
        mul_smul_comm]
      calc _ = mphi * ((2 : ℝ) • (mS * dy ^ 2) + (2 : ℝ) • (mC * (dx * dy)) - mC * dx -
              mS * dy) * dx +
            dx * (mphi * ((2 : ℝ) • (mS * dy ^ 2) + (2 : ℝ) • (mC * (dx * dy)) - mC * dx -
              mS * dy)) +
            ((2 * α) • (mphi * mD * mS * (dx ^ 2 + dy ^ 2) * dx) +
              (2 * α) • (dx * (mphi * mD * mS * (dx ^ 2 + dy ^ 2)))) := by abel
        _ = _ := by rw [hsmul]
    have hdxmphi_r : ∀ z : R, dx * (mphi * z) = mphi * (dx * z) := fun z ↦ by
      rw [← mul_assoc, ← hmphi_dx, mul_assoc]
    rw [comm_smul_right, comm_mul_right, comm_mul_left, hphi_EN, zero_mul, add_zero, hlap_EN,
      mul_neg, ← mul_assoc mphi mEN, hm_pe, mul_assoc mEN mphi, neg_mul,
      mul_assoc mEN (mphi * ((2 : ℝ) • dy - (1 : R))), mul_assoc mphi ((2 : ℝ) • dy - (1 : R)),
      hml_Kin, hcancel, mul_assoc mphi _ dx, hdxmphi_r, ← mul_add mphi, mul_add mEN,
      neg_add_cancel_left, mul_smul_comm,
      ← mul_assoc mEN (mphi * ((2 : ℝ) • (mS * dx) + mC) * mD),
      ← mul_assoc mEN (mphi * ((2 : ℝ) • (mS * dx) + mC)), ← mul_assoc mEN mphi,
      show mEN * mphi * ((2 : ℝ) • (mS * dx) + mC) * mD =
        mphi * ((2 : ℝ) • (mS * dx) + mC) * mphi by
        rw [← hm_pe, mul_assoc mphi mEN _, mul_assoc mphi _ mD, hmEN_trig, mul_assoc _ mEN mD,
          ← hphi_eq, mul_assoc],
      smul_smul, show (1 / 2 : ℝ) * (2 * α) = α by ring, mul_assoc]
  have hcomm_D_K₀ : comm mD
        ((1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx)))) =
      (1 / 2 : ℝ) • (mphi * ((2 : ℝ) • (mS * dx) + mC) * ((1 : R) + (2 * α) • mD)) := by
    have hD_dx : comm mD dx = 0 := by rw [comm_antisymm, hdx_D, neg_zero]
    have hD_dy : comm mD dy = mD + (2 * α) • mD ^ 2 := by rw [comm_antisymm, hdy_D]; abel
    have hmD_fac : mD + (2 * α) • mD ^ 2 = mD * ((1 : R) + (2 * α) • mD) := by
      rw [sq, mul_add, mul_one, mul_smul_comm]
    rw [comm_smul_right, comm_mul_right, hD_EN, zero_mul, zero_add, comm_add_right,
      comm_mul_right, comm_mul_right, hD_C, hD_S, zero_mul, zero_mul, zero_add, zero_add,
      comm_add_right, comm_smul_right, comm_right_sq_eq_zero hD_dx, smul_zero, zero_add,
      comm_sub_right, comm_smul_right, comm_mul_right, hD_dx, zero_mul, zero_add, sub_zero,
      hD_dy, show mS * ((2 : ℝ) • (dx * (mD + (2 * α) • mD ^ 2))) =
        ((2 : ℝ) • (mS * dx)) * (mD + (2 * α) • mD ^ 2) by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc],
      ← add_mul, add_comm mC, hmD_fac,
      ← mul_assoc, hmEN_trig, mul_assoc _ mEN, ← mul_assoc mEN mD, ← hphi_eq, ← mul_assoc _ mphi,
      ← hmphi_trig]
  have hcomm_H_K₀ : comm (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD)
        ((1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx)))) =
      mphi * ((2 : ℝ) • (mS * dx) + mC) * (α • (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD) +
        (c₃ / 2 : ℝ) • (1 : R)) := by
    rw [comm_add_left, comm_smul_left, hcomm_ml_K₀, hcomm_D_K₀, smul_smul,
      show c₃ * (1 / 2 : ℝ) = c₃ / 2 by ring]
    simp only [mul_add, mul_smul_comm, smul_add, smul_smul, mul_one]
    rw [show (c₃ / 2 : ℝ) * (2 * α) = α * c₃ by ring]; abel
  have hHS : comm (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD)
      (α • (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD) + (c₃ / 2 : ℝ) • (1 : R)) = 0 := by
    rw [comm_add_right, comm_smul_right, comm_self, smul_zero, comm_smul_right, comm_one_right,
      smul_zero, add_zero]
  have hHC : comm (mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD) mC =
      -(mphi * ((2 : ℝ) • (mS * dx) + mC)) := by
    rw [comm_add_left, comm_mul_left, hphi_C, zero_mul, add_zero, comm_smul_left, hD_C, smul_zero,
      add_zero, hlapC, show -((2 : ℝ) • (mS * dx)) - mC = -((2 : ℝ) • (mS * dx) + mC) by abel,
      mul_neg]
  rw [hcomm_H_K₀, comm_mul_right, hHS, mul_zero, add_zero, hHC, neg_mul, add_neg_cancel]

private lemma abs_K₀_F₀ {dx dy mS mC mEN : R}
    (hxy : dx * dy = dy * dx) (hdx_EN : comm dx mEN = 0)
    (hdy_S : comm dy mS = 0) (hdy_C : comm dy mC = 0)
    (hEN_S : comm mEN mS = 0) (hEN_C : comm mEN mC = 0) (hS_C : comm mS mC = 0)
    (hdx_S : comm dx mS = mC) (hdx_C : comm dx mC = -mS) (hdy_EN : comm dy mEN = -mEN)
    (hSC_sq : mS ^ 2 + mC ^ 2 = 1) :
    let K₀ := (1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) +
        mS * ((2 : ℝ) • (dx * dy) - dx)))
    let F₀ := (1 / 2 : ℝ) • (mEN * (-mS * ((2 : ℝ) • dx ^ 2 + dy) +
        mC * ((2 : ℝ) • (dx * dy) - dx)))
    comm K₀ F₀ = -((mEN ^ 2 * (dx ^ 2 + dy ^ 2)) * dx) ∧
      F₀ ^ 2 + K₀ ^ 2 = (mEN ^ 2 * (dx ^ 2 + dy ^ 2)) * (dx ^ 2 - (1 / 4 : ℝ) • (1 : R)) := by
  intro K₀ F₀
  let L₁ := mC * dx + mS * dy; let L₂ := -mS * dx + mC * dy
  let L₁' := L₁ - mS; let L₂' := L₂ - mC
  let P := (2 : ℝ) • (L₁ * dx) + L₂; let Q := (2 : ℝ) • (L₂ * dx) - L₁
  let P' := (2 : ℝ) • (dx * L₁') - L₂'; let Q' := (2 : ℝ) • (dx * L₂') + L₁'
  have hdxS := mul_eq_sub_of_comm hdx_S; have hdxC := mul_eq_sub_of_comm hdx_C
  have hdyS : dy * mS = mS * dy := ((comm_eq_zero_iff_commute _ _).mp hdy_S).eq
  have hdyC : dy * mC = mC * dy := ((comm_eq_zero_iff_commute _ _).mp hdy_C).eq
  have hmSC : mS * mC = mC * mS := ((comm_eq_zero_iff_commute _ _).mp hS_C).eq
  have hdy_dx : dy * dx = dx * dy := hxy.symm
  have hdx_mS_r : ∀ z : R, dx * (mS * z) = mS * (dx * z) + mC * z := fun z ↦ by
    rw [← mul_assoc, hdxS, add_mul, mul_assoc]
  have hdx_mC_r : ∀ z : R, dx * (mC * z) = mC * (dx * z) - mS * z := fun z ↦ by
    rw [← mul_assoc, hdxC, add_mul, neg_mul, mul_assoc, ← sub_eq_add_neg]
  have hdy_mS_r : ∀ z : R, dy * (mS * z) = mS * (dy * z) := fun z ↦ by
    rw [← mul_assoc, hdyS, mul_assoc]
  have hdy_mC_r : ∀ z : R, dy * (mC * z) = mC * (dy * z) := fun z ↦ by
    rw [← mul_assoc, hdyC, mul_assoc]
  have hmSC_r : ∀ z : R, mS * (mC * z) = mC * (mS * z) := fun z ↦ by
    rw [← mul_assoc, hmSC, mul_assoc]
  have hK₀ : K₀ = (1 / 2 : ℝ) • (mEN * P) := by
    dsimp only [K₀, P, L₁, L₂]; simp only [two_smul, sq, add_mul, mul_assoc, hdy_dx]; noncomm_ring
  have hF₀ : F₀ = (1 / 2 : ℝ) • (mEN * Q) := by
    dsimp only [F₀, Q, L₁, L₂]; simp only [two_smul, sq, add_mul, mul_assoc, hdy_dx]; noncomm_ring
  have hdy_mEN := mul_eq_sub_of_comm hdy_EN
  have hmENS : mS * mEN = mEN * mS := ((comm_eq_zero_iff_commute _ _).mp hEN_S).symm.eq
  have hmENC : mC * mEN = mEN * mC := ((comm_eq_zero_iff_commute _ _).mp hEN_C).symm.eq
  have hdxmEN : dx * mEN = mEN * dx := ((comm_eq_zero_iff_commute _ _).mp hdx_EN).eq
  have hL₁_EN : L₁ * mEN = mEN * L₁' := by
    dsimp only [L₁, L₁']; rw [add_mul, mul_assoc mC, mul_assoc mS, hdxmEN, hdy_mEN,
      ← mul_assoc mC, hmENC, mul_add mS, mul_neg, ← mul_assoc mS mEN, hmENS]; noncomm_ring
  have hL₂_EN : L₂ * mEN = mEN * L₂' := by
    dsimp only [L₂, L₂']; rw [add_mul, mul_assoc (-mS), mul_assoc mC, hdxmEN, hdy_mEN,
      ← mul_assoc (-mS), neg_mul, hmENS, mul_add mC, mul_neg, ← mul_assoc mC mEN, hmENC]
    noncomm_ring
  have hPmEN : P * mEN = mEN * P' := by
    dsimp only [P, P']
    rw [two_smul, add_mul, add_mul, mul_assoc L₁ dx mEN, hdxmEN, ← mul_assoc L₁ mEN dx,
      hL₁_EN, hL₂_EN, mul_assoc mEN L₁' dx, ← mul_add mEN, ← mul_add mEN]
    congr 1; dsimp only [L₁', L₂', L₁, L₂]
    simp only [two_smul, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_assoc, hdx_mC_r,
      hdx_mS_r, hdxS, hdy_dx]; noncomm_ring
  have hQmEN : Q * mEN = mEN * Q' := by
    dsimp only [Q, Q']
    rw [two_smul, sub_mul, add_mul, mul_assoc L₂ dx mEN, hdxmEN, ← mul_assoc L₂ mEN dx,
      hL₂_EN, hL₁_EN, mul_assoc mEN L₂' dx, ← mul_add mEN, ← mul_sub mEN]
    congr 1; dsimp only [L₁', L₂', L₁, L₂]
    simp only [two_smul, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, mul_assoc, hdx_mC_r,
      hdx_mS_r, hdxC, hdy_dx]; noncomm_ring
  have hL_sum : L₁' * L₁ + L₂' * L₂ = dx ^ 2 + dy ^ 2 := by
    have hsq : (mS ^ 2 + mC ^ 2) * dx ^ 2 + (mS ^ 2 + mC ^ 2) * dy ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [hSC_sq, one_mul, one_mul]
    rw [← hsq]; dsimp only [L₁', L₂', L₁, L₂]
    simp only [sq, sub_mul, mul_sub, mul_add, add_mul, neg_mul, mul_neg, mul_assoc,
      hdx_mC_r, hdx_mS_r, hdy_mC_r, hdy_mS_r, hdy_dx, hmSC_r]; noncomm_ring
  have hL_eq : L₁' * L₂ = L₂' * L₁ := by
    dsimp only [L₁', L₂', L₁, L₂]
    simp only [sub_mul, mul_sub, mul_add, add_mul, neg_mul, mul_neg, mul_assoc,
      hdx_mC_r, hdx_mS_r, hdy_mC_r, hdy_mS_r, hdy_dx, hmSC_r]; noncomm_ring
  have hlap_dx : (dx ^ 2 + dy ^ 2) * dx = dx * (dx ^ 2 + dy ^ 2) := by
    rw [add_mul, mul_add, sq dy, mul_assoc dy dy dx, hdy_dx, ← mul_assoc dy dx dy, hdy_dx,
      mul_assoc dx dy dy, ← sq dy]; noncomm_ring
  have hPQ_comm : P' * Q - Q' * P = -((4 : ℝ) • ((dx ^ 2 + dy ^ 2) * dx)) := by
    dsimp only [P', Q', P, Q]; simp only [two_smul_eq, four_smul_eq]
    have hcalc : (2 * (dx * L₁') - L₂') * (2 * (L₂ * dx) - L₁) -
        (2 * (dx * L₂') + L₁') * (2 * (L₁ * dx) + L₂) =
        4 * dx * (L₁' * L₂ - L₂' * L₁) * dx - 2 * dx * (L₁' * L₁ + L₂' * L₂) -
          2 * (L₂' * L₂ + L₁' * L₁) * dx + (L₂' * L₁ - L₁' * L₂) := by noncomm_ring
    rw [hcalc, hL_eq, sub_self, hL_sum, add_comm (L₂' * L₂) (L₁' * L₁), hL_sum,
      mul_assoc 2 dx (dx ^ 2 + dy ^ 2), ← hlap_dx]; noncomm_ring
  have hPQ_sq : Q' * Q + P' * P = (4 : ℝ) • ((dx ^ 2 + dy ^ 2) * dx ^ 2) - (dx ^ 2 + dy ^ 2) := by
    dsimp only [P', Q', P, Q]; simp only [two_smul_eq, four_smul_eq]
    have hcalc : (2 * (dx * L₂') + L₁') * (2 * (L₂ * dx) - L₁) +
        (2 * (dx * L₁') - L₂') * (2 * (L₁ * dx) + L₂) =
        4 * dx * (L₂' * L₂ + L₁' * L₁) * dx + 2 * dx * (L₁' * L₂ - L₂' * L₁) +
          2 * (L₁' * L₂ - L₂' * L₁) * dx - (L₂' * L₂ + L₁' * L₁) := by noncomm_ring
    rw [hcalc, add_comm (L₂' * L₂) (L₁' * L₁), hL_sum, hL_eq, sub_self,
      mul_assoc 4 dx (dx ^ 2 + dy ^ 2), ← hlap_dx, mul_assoc 4 ((dx ^ 2 + dy ^ 2) * dx) dx,
      mul_assoc (dx ^ 2 + dy ^ 2) dx dx, ← sq dx]; noncomm_ring
  have hhalf : ∀ X Y X' Y' : R, X * mEN = mEN * X' →
      ((1 / 2 : ℝ) • (mEN * X)) * ((1 / 2 : ℝ) • (mEN * Y)) =
        (1 / 4 : ℝ) • (mEN ^ 2 * (X' * Y)) := fun X Y X' Y' hX ↦ by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by ring,
      ← mul_assoc (mEN * X) mEN Y, mul_assoc mEN X mEN, hX, ← mul_assoc mEN mEN X', ← sq, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [comm_def, hK₀, hF₀, hhalf P Q P' Q' hPmEN, hhalf Q P Q' P' hQmEN, ← smul_sub, ← mul_sub,
      hPQ_comm, mul_neg, mul_smul_comm, smul_neg, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by ring,
      one_smul, mul_assoc]
  · rw [sq, sq, hF₀, hK₀, hhalf Q Q Q' Q' hQmEN, hhalf P P P' P' hPmEN, ← smul_add, ← mul_add,
      hPQ_sq, mul_sub, mul_smul_comm, smul_sub, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by ring,
      one_smul, ← mul_assoc (mEN ^ 2) (dx ^ 2 + dy ^ 2) (dx ^ 2), mul_sub, mul_smul_comm, mul_one]

private lemma abs_X₂_F_and_casimir {dx dy mphi mD mS mC mEN mEP : R} (α β c₃ : ℝ)
    (hxy : dx * dy = dy * dx) (hdx_phi : comm dx mphi = 0) (hdx_D : comm dx mD = 0)
    (hdx_EN : comm dx mEN = 0) (hdy_S : comm dy mS = 0) (hdy_C : comm dy mC = 0)
    (hphi_S : comm mphi mS = 0) (hphi_C : comm mphi mC = 0) (hphi_EN : comm mphi mEN = 0)
    (hD_S : comm mD mS = 0) (hD_C : comm mD mC = 0) (hD_EN : comm mD mEN = 0)
    (hEN_S : comm mEN mS = 0) (hEN_C : comm mEN mC = 0)
    (hS_C : comm mS mC = 0) (hEP_C : comm mEP mC = 0)
    (hdx_S : comm dx mS = mC) (hdx_C : comm dx mC = -mS) (hdy_EN : comm dy mEN = -mEN)
    (hphi_eq : mphi = mEN * mD) (hEN_EP : mEN * mEP = 1)
    (hb_EP_D : β • (mEP * mD) = (1 : R) + (2 * α) • mD)
    (hdy_D : comm dy mD = -mD - (2 * α) • mD ^ 2) (hSC_sq : mS ^ 2 + mC ^ 2 = 1) :
    let H := mphi * (dx ^ 2 + dy ^ 2) + c₃ • mD
    let X₂ := (1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) +
        mS * ((2 : ℝ) • (dx * dy) - dx) + (2 * α) • (mC * mD * (dx ^ 2 + dy ^ 2)))) +
      (β * c₃ / 2) • (mEP * mC * mD)
    let F := comm dx X₂
    comm dx F = -X₂ ∧ comm X₂ F = -β • (H * dx) ∧
      F ^ 2 + X₂ ^ 2 - β • (H * dx ^ 2) =
        α ^ 2 • H ^ 2 + (c₃ * α - β / 4) • H + (c₃ ^ 2 / 4) • (1 : R) := by
  intro H X₂ F
  let S := α • H + (c₃ / 2 : ℝ) • (1 : R)
  let K₀ := (1 / 2 : ℝ) • (mEN * (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx)))
  let F₀ := (1 / 2 : ℝ) • (mEN * (-mS * ((2 : ℝ) • dx ^ 2 + dy) + mC * ((2 : ℝ) • (dx * dy) - dx)))
  have hX₂_eq : X₂ = K₀ + mC * S :=
    abs_ham3_comm_X₂_eq α β c₃ hEN_C hEP_C hphi_eq hb_EP_D
  have hHX₂ : comm H X₂ = 0 :=
    abs_ham3_comm_X₂ α β c₃ hxy hdx_phi hdx_D hdx_EN hdy_S hdy_C hphi_S hphi_C hphi_EN hD_S hD_C
      hD_EN hEN_S hEN_C hEP_C hdx_S hdx_C hdy_EN hphi_eq hb_EP_D hdy_D
  have hdx_H : comm dx H = 0 := by
    rw [comm_antisymm, abs_ham3_comm_dx c₃ hxy hdx_phi hdx_D, neg_zero]
  have hdx_S' : comm dx S = 0 := by
    dsimp only [S]; rw [comm_add_right, comm_smul_right, hdx_H, smul_zero, comm_smul_right,
      comm_one_right, smul_zero, add_zero]
  have hdx_A1 : comm dx ((2 : ℝ) • dx ^ 2 + dy) = 0 := by
    rw [comm_add_right, comm_smul_right, comm_right_sq_eq_zero (comm_self dx), smul_zero, zero_add,
      comm_of_commute hxy]
  have hdx_A2 : comm dx ((2 : ℝ) • (dx * dy) - dx) = 0 := by
    simp only [comm_sub_right, comm_smul_right, comm_mul_right, comm_self, comm_of_commute hxy,
      zero_mul, mul_zero, add_zero, smul_zero, sub_zero]
  have hdx_K₀ : comm dx K₀ = F₀ := by
    dsimp only [K₀, F₀]
    rw [comm_smul_right, comm_mul_right, hdx_EN, zero_mul, zero_add, comm_add_right,
      comm_mul_right, comm_mul_right, hdx_A1, hdx_A2, mul_zero, mul_zero, add_zero, add_zero,
      hdx_C, hdx_S, neg_mul]
  have hF_eq : F = F₀ - mS * S := by
    dsimp only [F]; rw [hX₂_eq, comm_add_right, hdx_K₀, comm_mul_right, hdx_S', mul_zero,
      add_zero, hdx_C, neg_mul, ← sub_eq_add_neg]
  have hdx_F : comm dx F = -X₂ := by
    rw [hF_eq, comm_sub_right, hX₂_eq]
    have hdx_F₀ : comm dx F₀ = -K₀ := by
      dsimp only [F₀, K₀]
      have hna : ∀ u v : R, -u + -v = -(u + v) := fun u v ↦ by abel
      rw [comm_smul_right, comm_mul_right, hdx_EN, zero_mul, zero_add, comm_add_right,
        comm_mul_right, comm_mul_right, hdx_A1, hdx_A2, mul_zero, mul_zero, add_zero, add_zero,
        comm_neg_right, hdx_S, hdx_C, neg_mul, neg_mul, hna, mul_neg, smul_neg]
    rw [hdx_F₀, comm_mul_right, hdx_S', mul_zero, add_zero, hdx_S]; abel
  refine ⟨hdx_F, ?_⟩
  have hHF : comm H F = 0 := by
    dsimp only [F]; rw [comm_jacobi, comm_antisymm H dx, hdx_H, neg_zero, comm_zero_left, hHX₂,
      comm_zero_right, add_zero]
  have hSF : comm S F = 0 := by
    dsimp only [S]; rw [comm_add_left, comm_smul_left, hHF, smul_zero, comm_smul_left,
      comm_one_left, smul_zero, add_zero]
  have hSX₂ : comm S X₂ = 0 := by
    dsimp only [S]; rw [comm_add_left, comm_smul_left, hHX₂, smul_zero, comm_smul_left,
      comm_one_left, smul_zero, add_zero]
  have hSK₀ : comm K₀ S = comm S mC * S := by
    have h1 : comm S K₀ + comm S (mC * S) = 0 := by rw [← comm_add_right, ← hX₂_eq, hSX₂]
    rw [comm_mul_right, comm_self, mul_zero, add_zero] at h1
    rw [comm_antisymm, eq_neg_of_add_eq_zero_left h1, neg_neg]
  have hSF₀ : comm S F₀ = comm S mS * S := by
    have h1 : comm S F₀ - comm S (mS * S) = 0 := by rw [← comm_sub_right, ← hF_eq, hSF]
    rw [comm_mul_right, comm_self, mul_zero, add_zero] at h1
    exact sub_eq_zero.mp h1
  have hmEN_lap : mEN ^ 2 * (dx ^ 2 + dy ^ 2) + (2 : ℝ) • (mEN * S) = β • H := by
    have hbD : β • mD = mEN + (2 * α) • mphi := by
      have h1 := congrArg (mEN * ·) hb_EP_D
      rw [mul_smul_comm, ← mul_assoc mEN mEP mD, hEN_EP, one_mul, mul_add, mul_one,
        mul_smul_comm, ← hphi_eq] at h1; exact h1
    have hbmphi : β • mphi = mEN ^ 2 + (2 * α) • (mEN * mphi) := by
      have h1 := congrArg (mEN * ·) hbD
      rw [mul_smul_comm, ← hphi_eq, mul_add, ← sq, mul_smul_comm] at h1; exact h1
    have hrhs : β • H = mEN ^ 2 * (dx ^ 2 + dy ^ 2) + (2 * α) • (mEN * mphi * (dx ^ 2 + dy ^ 2)) +
        (c₃ • mEN + ((2 * α) * c₃) • mphi) := by
      dsimp only [H]
      rw [smul_add, smul_comm β c₃ mD, ← smul_mul_assoc, hbmphi, add_mul, smul_mul_assoc, hbD,
        smul_add, smul_smul, show c₃ * (2 * α) = (2 * α) * c₃ by ring]
    rw [hrhs]; dsimp only [S, H]
    rw [mul_add mEN, mul_smul_comm α mEN, mul_smul_comm (c₃ / 2) mEN, mul_one,
      mul_add mEN, mul_smul_comm c₃ mEN mD, ← mul_assoc mEN mphi, ← hphi_eq]
    simp only [smul_add, smul_smul]
    rw [show (2 : ℝ) * (c₃ / 2) = c₃ by ring, show (2 : ℝ) * (α * c₃) = (2 * α) * c₃ by ring]
    abel
  have hdxS := mul_eq_sub_of_comm hdx_S; have hdxC := mul_eq_sub_of_comm hdx_C
  have hA1S : comm ((2 : ℝ) • dx ^ 2 + dy) mS = (4 : ℝ) • (mC * dx) - (2 : ℝ) • mS := by
    rw [comm_add_left, comm_smul_left, sq, comm_mul_left, hdx_S, hdxC, hdy_S, add_zero]
    simp only [two_smul_eq, four_smul_eq]; noncomm_ring
  have hA1C : comm ((2 : ℝ) • dx ^ 2 + dy) mC = -((4 : ℝ) • (mS * dx)) - (2 : ℝ) • mC := by
    rw [comm_add_left, comm_smul_left, sq, comm_mul_left, hdx_C, mul_neg, neg_mul, hdxS, hdy_C,
      add_zero]
    simp only [two_smul_eq, four_smul_eq]; noncomm_ring
  have hA2S : comm ((2 : ℝ) • (dx * dy) - dx) mS = (2 : ℝ) • (mC * dy) - mC := by
    rw [comm_sub_left, comm_smul_left, comm_mul_left, hdx_S, hdy_S, mul_zero, zero_add]
  have hA2C : comm ((2 : ℝ) • (dx * dy) - dx) mC = -((2 : ℝ) • (mS * dy)) + mS := by
    rw [comm_sub_left, comm_smul_left, comm_mul_left, hdx_C, hdy_C, mul_zero, zero_add, neg_mul,
      smul_neg, sub_neg_eq_add]
  have hmSC' : mS * mC = mC * mS := ((comm_eq_zero_iff_commute _ _).mp hS_C).eq
  have hmCS_sq : mC ^ 2 + mS ^ 2 = 1 := by rw [add_comm, hSC_sq]
  obtain ⟨hK₀F₀_comm, hK₀F₀_sq⟩ :=
    abs_K₀_F₀ hxy hdx_EN hdy_S hdy_C hEN_S hEN_C hS_C hdx_S hdx_C hdy_EN hSC_sq
  have hCmEN : comm mC mEN = 0 := by rw [comm_antisymm, hEN_C, neg_zero]
  have hCmS : comm mC mS = 0 := by rw [comm_antisymm, hS_C, neg_zero]
  have hlin_comm : comm mC F₀ - comm K₀ mS = -((2 : ℝ) • (mEN * dx)) := by
    have hCA1 : comm mC ((2 : ℝ) • dx ^ 2 + dy) = (4 : ℝ) • (mS * dx) + (2 : ℝ) • mC := by
      rw [comm_antisymm, hA1C]; abel
    have hCA2 : comm mC ((2 : ℝ) • (dx * dy) - dx) = (2 : ℝ) • (mS * dy) - mS := by
      rw [comm_antisymm, hA2C]; abel
    have hmCF₀ : comm mC F₀ =
        (1 / 2 : ℝ) • (mEN * (-mS * ((4 : ℝ) • (mS * dx) + (2 : ℝ) • mC) +
          mC * ((2 : ℝ) • (mS * dy) - mS))) := by
      dsimp only [F₀]
      simp only [comm_smul_right, comm_mul_right, comm_add_right, comm_neg_right, hCmEN, hCmS,
        comm_self, hCA1, hCA2, zero_mul, zero_add, neg_mul]
    have hK₀mS : comm K₀ mS =
        (1 / 2 : ℝ) • (mEN * (mC * ((4 : ℝ) • (mC * dx) - (2 : ℝ) • mS) +
          mS * ((2 : ℝ) • (mC * dy) - mC))) := by
      dsimp only [K₀]
      simp only [comm_smul_left, comm_mul_left, comm_add_left, hEN_S, hCmS, comm_self, hA1S, hA2S,
        zero_mul, add_zero]
    rw [hmCF₀, hK₀mS, ← smul_sub, ← mul_sub]
    have hinner : -mS * ((4 : ℝ) • (mS * dx) + (2 : ℝ) • mC) + mC * ((2 : ℝ) • (mS * dy) - mS) -
        (mC * ((4 : ℝ) • (mC * dx) - (2 : ℝ) • mS) + mS * ((2 : ℝ) • (mC * dy) - mC)) =
        -((4 : ℝ) • dx) := by
      have hsq' : (4 : ℝ) • ((mS ^ 2 + mC ^ 2) * dx) = (4 : ℝ) • dx := by rw [hSC_sq, one_mul]
      rw [← hsq']
      have h1 : mS * (mC * dy) = mC * (mS * dy) := by rw [← mul_assoc, hmSC', mul_assoc]
      simp only [sq, neg_mul, mul_add, mul_sub, add_mul, smul_add, mul_smul_comm, mul_assoc, h1,
        hmSC']
      simp only [two_smul_eq, four_smul_eq]; noncomm_ring
    rw [hinner, mul_neg, mul_smul_comm, smul_neg, smul_smul, show (1 / 2 : ℝ) * 4 = 2 by ring]
  have hanti_sum : (K₀ * mC + mC * K₀) - (F₀ * mS + mS * F₀) =
      (2 : ℝ) • (mEN * (dx ^ 2 - (1 / 4 : ℝ) • (1 : R))) := by
    have hK₀mC : comm K₀ mC = (1 / 2 : ℝ) • (mEN * (mC * (-((4 : ℝ) • (mS * dx)) - (2 : ℝ) • mC) +
          mS * (-((2 : ℝ) • (mS * dy)) + mS))) := by
      dsimp only [K₀]
      simp only [comm_smul_left, comm_mul_left, comm_add_left, hEN_C, hS_C, comm_self, hA1C, hA2C,
        zero_mul, add_zero]
    have hF₀mS : comm F₀ mS = (1 / 2 : ℝ) • (mEN * (-mS * ((4 : ℝ) • (mC * dx) - (2 : ℝ) • mS) +
          mC * ((2 : ℝ) • (mC * dy) - mC))) := by
      dsimp only [F₀]
      simp only [comm_smul_left, comm_mul_left, comm_add_left, comm_neg_left, hEN_S, hCmS,
        comm_self, hA1S, hA2S, neg_zero, zero_mul, add_zero]
    have hcomm_diff : comm K₀ mC - comm F₀ mS = -(mEN * dy) - (1 / 2 : ℝ) • mEN := by
      rw [hK₀mC, hF₀mS, ← smul_sub, ← mul_sub]
      have hinner : mC * (-((4 : ℝ) • (mS * dx)) - (2 : ℝ) • mC) +
            mS * (-((2 : ℝ) • (mS * dy)) + mS) -
            (-mS * ((4 : ℝ) • (mC * dx) - (2 : ℝ) • mS) + mC * ((2 : ℝ) • (mC * dy) - mC)) =
          -((2 : ℝ) • dy) - (1 : R) := by
        have hsq1 : (2 : ℝ) • ((mS ^ 2 + mC ^ 2) * dy) = (2 : ℝ) • dy := by rw [hSC_sq, one_mul]
        rw [← hsq1, ← hmCS_sq]
        have h1 : mS * (mC * dx) = mC * (mS * dx) := by rw [← mul_assoc, hmSC', mul_assoc]
        simp only [sq, neg_mul, mul_neg, mul_add, mul_sub, add_mul, smul_add, mul_smul_comm,
          mul_assoc, h1]
        simp only [two_smul_eq, four_smul_eq]; noncomm_ring
      rw [hinner, mul_sub, mul_neg, mul_one, mul_smul_comm, smul_sub, smul_neg, smul_smul,
        show (1 / 2 : ℝ) * 2 = 1 by ring, one_smul]
    have hquad : (2 : ℝ) • (mC * K₀) - (2 : ℝ) • (mS * F₀) =
        (2 : ℝ) • (mEN * dx ^ 2) + mEN * dy := by
      dsimp only [K₀, F₀]
      rw [mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, one_smul, one_smul, ← mul_assoc mC mEN,
        ← mul_assoc mS mEN, ((comm_eq_zero_iff_commute _ _).mp hEN_C).symm.eq,
        ((comm_eq_zero_iff_commute _ _).mp hEN_S).symm.eq,
        mul_assoc mEN mC, mul_assoc mEN mS, ← mul_sub]
      have hinner : mC * (mC * ((2 : ℝ) • dx ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) - dx)) -
          mS * (-mS * ((2 : ℝ) • dx ^ 2 + dy) + mC * ((2 : ℝ) • (dx * dy) - dx)) =
          (2 : ℝ) • dx ^ 2 + dy := by
        have hsq' : (mC ^ 2 + mS ^ 2) * ((2 : ℝ) • dx ^ 2 + dy) = (2 : ℝ) • dx ^ 2 + dy := by
          rw [hmCS_sq, one_mul]
        conv_rhs => rw [← hsq']
        have h1 : mS * (mC * (dx * dy)) = mC * (mS * (dx * dy)) := by
          rw [← mul_assoc, hmSC', mul_assoc]
        have h2 : mS * (mC * dx) = mC * (mS * dx) := by rw [← mul_assoc, hmSC', mul_assoc]
        simp only [sq, neg_mul, mul_neg, mul_add, mul_sub, add_mul, smul_add, mul_smul_comm,
          mul_assoc, h1, h2]
        simp only [two_smul_eq]; noncomm_ring
      rw [hinner, mul_add, mul_smul_comm]
    rw [show (K₀ * mC + mC * K₀) - (F₀ * mS + mS * F₀) =
        ((2 : ℝ) • (mC * K₀) - (2 : ℝ) • (mS * F₀)) + (comm K₀ mC - comm F₀ mS) by
        rw [comm_def, comm_def, two_smul, two_smul]; abel,
      hquad, hcomm_diff, mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul,
      show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by ring]; abel
  have hdxS_comm : dx * S = S * dx := ((comm_eq_zero_iff_commute _ _).mp hdx_S').eq
  have hdx2S_comm :
      (dx ^ 2 - (1 / 4 : ℝ) • (1 : R)) * S = S * (dx ^ 2 - (1 / 4 : ℝ) • (1 : R)) := by
    rw [sub_mul, mul_sub, sq, mul_assoc, hdxS_comm, ← mul_assoc, hdxS_comm, mul_assoc,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨?_, ?_⟩
  · have hX₂F_exp : comm X₂ F = comm K₀ F₀ + (comm mC F₀ - comm K₀ mS) * S := by
      have hmCS_comm : comm (mC * S) (mS * S) = mC * (comm S mS * S) - mS * (comm S mC * S) := by
        have hs1 := mul_eq_sub_of_comm (rfl : comm S mS = comm S mS)
        have hs2 := mul_eq_sub_of_comm (rfl : comm S mC = comm S mC)
        calc comm (mC * S) (mS * S)
            = mC * (S * mS) * S - mS * (S * mC) * S := by rw [comm_def]; noncomm_ring
          _ = mC * (mS * S + comm S mS) * S - mS * (mC * S + comm S mC) * S := by rw [hs1, hs2]
          _ = mC * (comm S mS * S) - mS * (comm S mC * S) := by
              rw [mul_add mC (mS * S), mul_add mS (mC * S), add_mul (mC * (mS * S)),
                add_mul (mS * (mC * S))]
              have h2 : mC * (mS * S) * S = mS * (mC * S) * S := by
                rw [← mul_assoc mC mS S, ← hmSC', mul_assoc mS mC S]
              rw [h2, mul_assoc mC (comm S mS) S, mul_assoc mS (comm S mC) S]; abel
      rw [hX₂_eq, hF_eq, comm_add_left, comm_sub_right, comm_sub_right, comm_mul_left, hSF₀,
        comm_mul_right, hSK₀, hmCS_comm, sub_mul]; abel
    have hna : ∀ u v : R, -u + -v = -(u + v) := fun u v ↦ by abel
    rw [hX₂F_exp, hK₀F₀_comm, hlin_comm, neg_mul, smul_mul_assoc, mul_assoc mEN dx S, hdxS_comm,
      ← mul_assoc mEN S dx, ← smul_mul_assoc, hna, ← add_mul, hmEN_lap, smul_mul_assoc,
      ← neg_smul]
  · have hFX₂_sq : F ^ 2 + X₂ ^ 2 =
        (F₀ ^ 2 + K₀ ^ 2) + ((K₀ * mC + mC * K₀) - (F₀ * mS + mS * F₀)) * S + S ^ 2 := by
      have hSF₀' : S * F₀ = F₀ * S + comm S mS * S := by rw [← hSF₀, comm_def]; abel
      have hSK₀' : S * K₀ = K₀ * S - comm S mC * S := by rw [← hSK₀, comm_def]; abel
      have hs1 : S * mS = mS * S + comm S mS := by rw [comm_def]; abel
      have hs2 : S * mC = mC * S + comm S mC := by rw [comm_def]; abel
      have hss : mS ^ 2 * (S * S) + mC ^ 2 * (S * S) = S ^ 2 := by
        rw [← add_mul, hSC_sq, one_mul, ← sq]
      rw [hF_eq, hX₂_eq, sq F₀, sq K₀, sq (F₀ - mS * S), sq (K₀ + mC * S),
        sub_mul, mul_sub F₀, mul_sub (mS * S), add_mul, mul_add K₀, mul_add (mC * S),
        mul_assoc mS S F₀, hSF₀', mul_assoc mC S K₀, hSK₀',
        mul_assoc mS S (mS * S), ← mul_assoc S mS S, hs1, add_mul,
        mul_assoc mC S (mC * S), ← mul_assoc S mC S, hs2, add_mul,
        mul_add mS (mS * S * S), mul_add mC (mC * S * S),
        mul_assoc mS S S, ← mul_assoc mS mS (S * S), ← sq mS,
        mul_assoc mC S S, ← mul_assoc mC mC (S * S), ← sq mC]
      calc _ = F₀ * F₀ + K₀ * K₀ + ((K₀ * mC + mC * K₀) - (F₀ * mS + mS * F₀)) * S +
            (mS ^ 2 * (S * S) + mC ^ 2 * (S * S)) := by noncomm_ring
        _ = _ := by rw [hss]
    rw [hFX₂_sq, hK₀F₀_sq, hanti_sum, smul_mul_assoc, mul_assoc mEN _ S, hdx2S_comm,
      ← mul_assoc mEN S _, ← smul_mul_assoc, ← add_mul, hmEN_lap, smul_mul_assoc, mul_sub,
      mul_smul_comm, mul_one, smul_sub, smul_smul]
    have hS_sq : S ^ 2 = α ^ 2 • H ^ 2 + (c₃ * α) • H + (c₃ ^ 2 / 4 : ℝ) • (1 : R) := by
      rw [sq S]
      simp only [S, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul,
        mul_one]
      rw [← sq H, show α * α = α ^ 2 by ring, ← add_assoc, add_assoc (α ^ 2 • H ^ 2),
        ← add_smul, show α * (c₃ / 2) + (c₃ / 2) * α = c₃ * α by ring,
        show (c₃ / 2 : ℝ) * (c₃ / 2) = c₃ ^ 2 / 4 by ring]
    have hrearr :
        β • (H * dx ^ 2) - (β * (1 / 4 : ℝ)) • H +
            (α ^ 2 • H ^ 2 + (c₃ * α) • H + (c₃ ^ 2 / 4 : ℝ) • (1 : R)) - β • (H * dx ^ 2) =
          α ^ 2 • H ^ 2 + ((c₃ * α) • H - (β * (1 / 4 : ℝ)) • H) +
            (c₃ ^ 2 / 4 : ℝ) • (1 : R) := by
      abel
    rw [hS_sq, hrearr, ← sub_smul, show c₃ * α - β * (1 / 4 : ℝ) = c₃ * α - β / 4 by ring]

end AbstractAlgebra

private lemma ham3_pde_dx_relations (α β : ℝ) :
    let hU := isOpen_darbouxThreeDomain α β
    comm (partialX _ hU) (mulOp (darbouxThreePhi3 α β)) = 0 ∧
      comm (partialX _ hU) (mulOp (darbouxThreeDenom α β)) = 0 ∧
      comm (partialX _ hU) (mulOp (darbouxThreeExpNegV α β)) = 0 ∧
      comm (partialY _ hU) (mulOp (darbouxThreeSin α β)) = 0 ∧
      comm (partialY _ hU) (mulOp (darbouxThreeCos α β)) = 0 ∧
      comm (partialX _ hU) (mulOp (darbouxThreeSin α β)) = mulOp (darbouxThreeCos α β) ∧
      comm (partialX _ hU) (mulOp (darbouxThreeCos α β)) = -mulOp (darbouxThreeSin α β) ∧
      comm (partialY _ hU) (mulOp (darbouxThreeExpNegV α β)) =
        -mulOp (darbouxThreeExpNegV α β) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [comm_partialX_mulOp, darbouxThreePhi3_def, partialX_liftY, mulOp_zero]
  · rw [comm_partialX_mulOp, darbouxThreeDenom_def, partialX_liftY, mulOp_zero]
  · rw [comm_partialX_mulOp, darbouxThreeExpNegV_def, partialX_liftY, mulOp_zero]
  · rw [comm_partialY_mulOp, darbouxThreeSin_def, partialY_liftX, mulOp_zero]
  · rw [comm_partialY_mulOp, darbouxThreeCos_def, partialY_liftX, mulOp_zero]
  · rw [comm_partialX_mulOp, partialX_sin]
  · rw [comm_partialX_mulOp, partialX_cos, mulOp_neg]
  · rw [comm_partialY_mulOp, partialY_expNegV, mulOp_neg]

private lemma ham3_pde_alg_relations (α β : ℝ) :
    let hU := isOpen_darbouxThreeDomain α β
    mulOp (darbouxThreePhi3 α β) = mulOp (darbouxThreeExpNegV α β) * mulOp (darbouxThreeDenom α β) ∧
      mulOp (darbouxThreeExpNegV α β) * mulOp (darbouxThreeExpPosV α β) = 1 ∧
      β • (mulOp (darbouxThreeExpPosV α β) * mulOp (darbouxThreeDenom α β)) =
        (1 : Module.End ℝ (SmoothSection (darbouxThreeDomain α β))) +
          (2 * α) • mulOp (darbouxThreeDenom α β) ∧
      comm (partialY _ hU) (mulOp (darbouxThreeDenom α β)) =
        -mulOp (darbouxThreeDenom α β) - (2 * α) • mulOp (darbouxThreeDenom α β) ^ 2 ∧
      mulOp (darbouxThreeSin α β) ^ 2 + mulOp (darbouxThreeCos α β) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [darbouxThreePhi3_eq, mulOp_mul]
  · rw [← mulOp_mul, darbouxThreeExpNegV_mul_expPosV, mulOp_one]
  · rw [← mulOp_mul, ← mulOp_smul, darbouxThree_beta_expPosV_denom, mulOp_add, mulOp_one,
      mulOp_smul]
  · rw [comm_partialY_mulOp, partialY_denom, mulOp_sub, mulOp_neg, mulOp_smul, sq, mulOp_mul, ← sq]
  · rw [sq, sq, ← mulOp_mul, ← mulOp_mul, ← mulOp_add, ← sq, ← sq, darbouxThreeSin_sq_add_cos_sq,
      mulOp_one]

private lemma ham3_eq_mulOp (α β c₃ : ℝ) :
    let hU := isOpen_darbouxThreeDomain α β
    ham3 α β c₃ =
      mulOp (darbouxThreePhi3 α β) * (partialX _ hU ^ 2 + partialY _ hU ^ 2) +
        c₃ • mulOp (darbouxThreeDenom α β) := by
  rw [ham3_def, laplacian_def]

private lemma pdeX₂_eq_mulOp (α β c₃ : ℝ) :
    let hU := isOpen_darbouxThreeDomain α β
    pdeX₂ α β c₃ =
      (1 / 2 : ℝ) • (mulOp (darbouxThreeExpNegV α β) *
          (mulOp (darbouxThreeCos α β) * ((2 : ℝ) • partialX _ hU ^ 2 + partialY _ hU) +
            mulOp (darbouxThreeSin α β) *
              ((2 : ℝ) • (partialX _ hU * partialY _ hU) - partialX _ hU) +
            (2 * α) • (mulOp (darbouxThreeCos α β) * mulOp (darbouxThreeDenom α β) *
              (partialX _ hU ^ 2 + partialY _ hU ^ 2)))) +
        (β * c₃ / 2) •
          (mulOp (darbouxThreeExpPosV α β) * mulOp (darbouxThreeCos α β) *
            mulOp (darbouxThreeDenom α β)) := by
  rw [pdeX₂_def, laplacian_def, mulOp_mul, mulOp_mul, mulOp_mul]

/-- Exact symmetry `[H₃, X₁] = 0` on `SmoothSection (darbouxThreeDomain α β)`. -/
theorem ham3_comm_pdeX₁ (α β c₃ : ℝ) : comm (ham3 α β c₃) (pdeX₁ α β) = 0 := by
  let hU := isOpen_darbouxThreeDomain α β
  obtain ⟨hdx_phi, hdx_D, _⟩ := ham3_pde_dx_relations α β
  rw [ham3_eq_mulOp, pdeX₁_def]
  exact abs_ham3_comm_dx c₃ (commute_partialX_partialY _ hU).eq hdx_phi hdx_D

/-- Exact symmetry `[H₃, X₂] = 0` on `SmoothSection (darbouxThreeDomain α β)`. -/
theorem ham3_comm_pdeX₂ (α β c₃ : ℝ) : comm (ham3 α β c₃) (pdeX₂ α β c₃) = 0 := by
  let hU := isOpen_darbouxThreeDomain α β
  obtain ⟨hdx_phi, hdx_D, hdx_EN, hdy_S, hdy_C, hdx_S, hdx_C, hdy_EN⟩ := ham3_pde_dx_relations α β
  obtain ⟨hphi_eq, _, hb_EP_D, hdy_D, _⟩ := ham3_pde_alg_relations α β
  rw [ham3_eq_mulOp, pdeX₂_eq_mulOp]
  exact abs_ham3_comm_X₂ α β c₃ (commute_partialX_partialY _ hU).eq hdx_phi hdx_D hdx_EN
    hdy_S hdy_C (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _)
    (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _)
    (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _)
    (comm_mulOp_eq_zero α β _ _) hdx_S hdx_C hdy_EN hphi_eq hb_EP_D hdy_D

/-- Exact symmetry `[H₃, F] = 0` on `SmoothSection (darbouxThreeDomain α β)`. -/
theorem ham3_comm_pdeF (α β c₃ : ℝ) : comm (ham3 α β c₃) (pdeF α β c₃) = 0 := by
  rw [pdeF_def, comm_jacobi, ham3_comm_pdeX₁, comm_zero_left, ham3_comm_pdeX₂, comm_zero_right,
    add_zero]

private lemma pde_X₂_F_casimir_aux (α β c₃ : ℝ) :
    comm (pdeX₁ α β) (pdeF α β c₃) = -pdeX₂ α β c₃ ∧
      comm (pdeX₂ α β c₃) (pdeF α β c₃) = -β • (ham3 α β c₃ * pdeX₁ α β) ∧
      pdeCasimir α β c₃ =
        α ^ 2 • ham3 α β c₃ ^ 2 + (c₃ * α - β / 4) • ham3 α β c₃ + (c₃ ^ 2 / 4) • 1 := by
  let hU := isOpen_darbouxThreeDomain α β
  obtain ⟨hdx_phi, hdx_D, hdx_EN, hdy_S, hdy_C, hdx_S, hdx_C, hdy_EN⟩ := ham3_pde_dx_relations α β
  obtain ⟨hphi_eq, hEN_EP, hb_EP_D, hdy_D, hSC_sq⟩ := ham3_pde_alg_relations α β
  obtain ⟨hdxF, hX₂F, hCas⟩ := abs_X₂_F_and_casimir α β c₃ (commute_partialX_partialY _ hU).eq
    hdx_phi hdx_D hdx_EN hdy_S hdy_C (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _)
    (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _)
    (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _)
    (comm_mulOp_eq_zero α β _ _) (comm_mulOp_eq_zero α β _ _) hdx_S hdx_C hdy_EN hphi_eq hEN_EP
    hb_EP_D hdy_D hSC_sq
  rw [pdeCasimir_def, pdeF_def, pdeX₁_def, ham3_eq_mulOp, pdeX₂_eq_mulOp]
  exact ⟨hdxF, hX₂F, hCas⟩

/-- Commutation relation `[X₁, F] = -X₂` on `SmoothSection (darbouxThreeDomain α β)`. -/
theorem comm_pdeX₁_pdeF (α β c₃ : ℝ) : comm (pdeX₁ α β) (pdeF α β c₃) = -pdeX₂ α β c₃ :=
  (pde_X₂_F_casimir_aux α β c₃).1

/-- Commutation relation `[X₂, F] = -β H₃ X₁` on `SmoothSection (darbouxThreeDomain α β)`. -/
theorem comm_pdeX₂_pdeF (α β c₃ : ℝ) :
    comm (pdeX₂ α β c₃) (pdeF α β c₃) = -β • (ham3 α β c₃ * pdeX₁ α β) :=
  (pde_X₂_F_casimir_aux α β c₃).2.1

/-- Exact Casimir functional relation
`F² + X₂² - β H₃ X₁² = α² H₃² + (c₃ α - β / 4) H₃ + (c₃² / 4) 1` on
`SmoothSection (darbouxThreeDomain α β)`. -/
theorem pde_casimir_eq (α β c₃ : ℝ) :
    pdeCasimir α β c₃ =
      α ^ 2 • ham3 α β c₃ ^ 2 + (c₃ * α - β / 4) • ham3 α β c₃ + (c₃ ^ 2 / 4) • 1 :=
  (pde_X₂_F_casimir_aux α β c₃).2.2

end PDERealization

section SeparationAndWhittaker

open scoped Topology
open Complex Filter

/-- Separation of variables for the 2D $D_{\mathrm{III}}$ Schrödinger equation (lines 597–602):
if $\Psi(u, v) = U(u) V(v)$ with $U''(u) = \kappa U(u)$ and
$V''(v) = (\beta E e^{2v} - (2\alpha E + c_3) e^v - \kappa) V(v)$, then
$\frac{e^{-v}}{\beta e^v - 2\alpha} (\partial_u^2 + \partial_v^2) \Psi +
\frac{c_3}{\beta e^v - 2\alpha} \Psi = E \Psi$. -/
theorem darbouxThree_separation_pde {α β c₃ E κ : ℂ} {U V : ℂ → ℂ} {u v : ℂ}
    (hden : β * Complex.exp v - 2 * α ≠ 0)
    (hU : deriv (deriv U) u = κ * U u)
    (hV : deriv (deriv V) v =
      (β * E * Complex.exp (2 * v) - (2 * α * E + c₃) * Complex.exp v - κ) * V v) :
    Complex.exp (-v) / (β * Complex.exp v - 2 * α) *
        (deriv (deriv (fun x ↦ U x * V v)) u + deriv (deriv (fun y ↦ U u * V y)) v) +
      c₃ / (β * Complex.exp v - 2 * α) * (U u * V v) = E * (U u * V v) := by
  have hdU : deriv (deriv (fun x ↦ U x * V v)) u = deriv (deriv U) u * V v := by
    rw [show deriv (fun x ↦ U x * V v) = fun x ↦ deriv U x * V v from
      funext fun _ ↦ deriv_mul_const_field (V v), deriv_mul_const_field]
  have hdV : deriv (deriv (fun y ↦ U u * V y)) v = U u * deriv (deriv V) v := by
    rw [show deriv (fun y ↦ U u * V y) = fun y ↦ U u * deriv V y from
      funext fun _ ↦ deriv_const_mul_field (U u), deriv_const_mul_field]
  rw [hdU, hdV, hU, hV]
  have h1 : Complex.exp (-v) * Complex.exp (2 * v) = Complex.exp v := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-v) * Complex.exp v = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc Complex.exp (-v) / (β * Complex.exp v - 2 * α) *
          (κ * U u * V v +
            U u * ((β * E * Complex.exp (2 * v) - (2 * α * E + c₃) * Complex.exp v - κ) * V v)) +
        c₃ / (β * Complex.exp v - 2 * α) * (U u * V v)
      = U u * V v * ((β * E * (Complex.exp (-v) * Complex.exp (2 * v)) -
          (2 * α * E + c₃) * (Complex.exp (-v) * Complex.exp v) + c₃) /
          (β * Complex.exp v - 2 * α)) := by ring
    _ = U u * V v * (E * (β * Complex.exp v - 2 * α) / (β * Complex.exp v - 2 * α)) := by
        rw [h1, h2]; congr 1; ring
    _ = E * (U u * V v) := by rw [mul_div_cancel_right₀ _ hden]; ring

private lemma differentiableAt_whittakerM_and_deriv (κ : ℂ) {μ : ℂ}
    (hμ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (whittakerM κ μ) z ∧ DifferentiableAt ℂ (deriv (whittakerM κ μ)) z := by
  refine ⟨(whittakerM_deriv_eq κ hμ hz).differentiableAt, ?_⟩
  have hμ1 : ∀ n : ℕ, (2 * μ + 1) + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hμ (n + 1)
  have hev : deriv (whittakerM κ μ) =ᶠ[𝓝 z] fun w ↦
      (-1 / 2 + (μ + 1 / 2) / w) * (exp (-w / 2) * w ^ (μ + 1 / 2)) *
          kummerM (μ - κ + 1 / 2) (2 * μ + 1) w +
        exp (-w / 2) * w ^ (μ + 1 / 2) * ((μ - κ + 1 / 2) / (2 * μ + 1) *
          kummerM (μ - κ + 1 / 2 + 1) (2 * μ + 1 + 1) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    rw [(whittakerM_deriv_eq κ hμ hw).deriv, deriv_kummerM _ hμ w]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hc : DifferentiableAt ℂ (fun w : ℂ ↦ -1 / 2 + (μ + 1 / 2) / w) z :=
    (differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id
      (slitPlane_ne_zero hz))
  have he : DifferentiableAt ℂ (fun w : ℂ ↦ exp (-w / 2)) z :=
    (differentiableAt_id.neg.div_const (2 : ℂ)).cexp
  have hp : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (μ + 1 / 2)) z :=
    ((hasDerivAt_id z).cpow_const hz).differentiableAt
  exact ((hc.mul (he.mul hp)).mul
    ((analyticOnNhd_kummerM _ hμ z (Set.mem_univ z)).differentiableAt)).add
    ((he.mul hp).mul
      (((analyticOnNhd_kummerM _ hμ1 z (Set.mem_univ z)).differentiableAt).const_mul _))

private lemma differentiableAt_whittakerW_and_deriv (κ : ℂ) {μ : ℂ}
    (hμ₁ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0) (hμ₂ : ∀ n : ℕ, 2 * (-μ) + 1 + n ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (whittakerW κ μ) z ∧ DifferentiableAt ℂ (deriv (whittakerW κ μ)) z := by
  let c₁ : ℂ := Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)
  let c₂ : ℂ := Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)
  have hev0 : ∀ᶠ w in 𝓝 z, whittakerW κ μ w = c₁ * whittakerM κ μ w + c₂ * whittakerM κ (-μ) w :=
    Eventually.of_forall fun w ↦ whittakerW_def κ μ w
  have hev1 : deriv (whittakerW κ μ) =ᶠ[𝓝 z] fun w ↦
      c₁ * deriv (whittakerM κ μ) w + c₂ * deriv (whittakerM κ (-μ)) w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have d1 := ((differentiableAt_whittakerM_and_deriv κ hμ₁ hw).1.hasDerivAt.const_mul c₁)
    have d2 := ((differentiableAt_whittakerM_and_deriv κ hμ₂ hw).1.hasDerivAt.const_mul c₂)
    exact ((d1.add d2).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (whittakerW_def κ μ q).symm)).deriv
  have dM1 := differentiableAt_whittakerM_and_deriv κ hμ₁ hz
  have dM2 := differentiableAt_whittakerM_and_deriv κ hμ₂ hz
  exact ⟨((dM1.1.const_mul c₁).add (dM2.1.const_mul c₂)).congr_of_eventuallyEq hev0,
    ((dM1.2.const_mul c₁).add (dM2.2.const_mul c₂)).congr_of_eventuallyEq hev1⟩

/-- Whittaker solution to the separated $D_{\mathrm{III}}$ radial ODE on the real axis
(Section 3.3, lines 599–602): for `C : ℝ` with `0 < C`, `(C : ℂ)^2 = 4 β E`,
`κ_W * C = 2 α E + c₃`, `μ^2 = -κ`, and non-integer index condition `2 μ ∉ ℤ`, any linear
combination `V(t) = exp(-t / 2) * (b₁ W_{κ_W, μ}(C e^t) + b₂ W_{κ_W, -μ}(C e^t))` solves
`V''(v) = (β E exp(2v) - (2 α E + c₃) exp(v) - κ) V(v)` at `(v : ℝ)`. -/
theorem darbouxThree_whittaker_ode {α β c₃ E κ κ_W μ b₁ b₂ : ℂ} {C : ℝ} (hC : 0 < C)
    (hC2 : (C : ℂ) ^ 2 = 4 * β * E) (hκW : κ_W * (C : ℂ) = 2 * α * E + c₃)
    (hμ : μ ^ 2 = -κ) (hμInt : ∀ k : ℤ, 2 * μ ≠ k) (v : ℝ) :
    let V : ℂ → ℂ := fun t ↦ exp (-t / 2) *
      (b₁ * whittakerW κ_W μ ((C : ℂ) * exp t) + b₂ * whittakerW κ_W (-μ) ((C : ℂ) * exp t))
    deriv (deriv V) (v : ℂ) =
      (β * E * exp (2 * (v : ℂ)) - (2 * α * E + c₃) * exp (v : ℂ) - κ) * V (v : ℂ) := by
  intro V
  have hμ₁ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0 := two_mul_add_one_add_nat_ne_zero hμInt
  have hμ₂ : ∀ n : ℕ, 2 * (-μ) + 1 + n ≠ 0 :=
    two_mul_add_one_add_nat_ne_zero (two_mul_neg_ne_int hμInt)
  let w : ℂ → ℂ := fun z ↦ b₁ * whittakerW κ_W μ z + b₂ * whittakerW κ_W (-μ) z
  have hμ₂' : ∀ n : ℕ, 2 * (-(-μ)) + 1 + n ≠ 0 := by simpa using hμ₁
  have hw1 : ∀ z ∈ slitPlane, DifferentiableAt ℂ w z := fun z hz ↦
    ((differentiableAt_whittakerW_and_deriv κ_W hμ₁ hμ₂ hz).1.const_mul b₁).add
      ((differentiableAt_whittakerW_and_deriv κ_W hμ₂ hμ₂' hz).1.const_mul b₂)
  have hdw_ev : ∀ z ∈ slitPlane, deriv w =ᶠ[𝓝 z] fun q ↦
      b₁ * deriv (whittakerW κ_W μ) q + b₂ * deriv (whittakerW κ_W (-μ)) q := fun z hz ↦ by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with q hq
    exact (((differentiableAt_whittakerW_and_deriv κ_W hμ₁ hμ₂ hq).1.hasDerivAt.const_mul b₁).add
      ((differentiableAt_whittakerW_and_deriv κ_W hμ₂ hμ₂' hq).1.hasDerivAt.const_mul b₂)).deriv
  have hw2 : ∀ z ∈ slitPlane, DifferentiableAt ℂ (deriv w) z := fun z hz ↦
    (((differentiableAt_whittakerW_and_deriv κ_W hμ₁ hμ₂ hz).2.const_mul b₁).add
      ((differentiableAt_whittakerW_and_deriv κ_W hμ₂ hμ₂' hz).2.const_mul
        b₂)).congr_of_eventuallyEq (hdw_ev z hz)
  have hode : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv w) z + (-z ^ 2 / 4 + κ_W * z + (1 / 4 - μ ^ 2)) * w z = 0 := by
    intro z hz
    have hd1 := (differentiableAt_whittakerW_and_deriv κ_W hμ₁ hμ₂ hz).2.hasDerivAt.const_mul b₁
    have hd2 := (differentiableAt_whittakerW_and_deriv κ_W hμ₂ hμ₂' hz).2.hasDerivAt.const_mul b₂
    have hdw2 : deriv (deriv w) z =
        b₁ * deriv (deriv (whittakerW κ_W μ)) z + b₂ * deriv (deriv (whittakerW κ_W (-μ))) z :=
      ((hd1.add hd2).congr_of_eventuallyEq (hdw_ev z hz)).deriv
    have hw_ode1 := whittakerW_ode κ_W μ hμInt hz
    have hw_ode2 := whittakerW_ode κ_W (-μ) (two_mul_neg_ne_int hμInt) hz
    rw [show (-μ) ^ 2 = μ ^ 2 by ring] at hw_ode2
    dsimp only [w]; rw [hdw2]; linear_combination b₁ * hw_ode1 + b₂ * hw_ode2
  have hv_slit : (C : ℂ) * exp (v : ℂ) ∈ slitPlane := by
    have hexp : (C : ℂ) * exp (v : ℂ) = ((C * Real.exp v : ℝ) : ℂ) := by
      rw [← ofReal_exp, ← ofReal_mul]
    rw [hexp, mem_slitPlane_iff]
    exact Or.inl (by rw [ofReal_re]; exact mul_pos hC (Real.exp_pos v))
  have hres := whittaker_exp_ode hw1 hw2 hode hv_slit
  change deriv (deriv V) (v : ℂ) =
    ((C : ℂ) ^ 2 / 4 * exp (2 * (v : ℂ)) - κ_W * (C : ℂ) * exp (v : ℂ) + μ ^ 2) *
      V (v : ℂ) at hres
  rw [hres, hC2, hκW, hμ]; ring_nf

/-- Full separated Whittaker eigenfunction solution to the $D_{\mathrm{III}}$ Schrödinger PDE
for `(u : ℂ)` and `(v : ℝ)` with `β * exp v - 2 * α ≠ 0`. -/
theorem darbouxThree_whittaker_pde_solution {α β c₃ E κ κ_W μ r b₁ b₂ b₃ b₄ : ℂ}
    {C : ℝ} (hC : 0 < C)
    (hC2 : (C : ℂ) ^ 2 = 4 * β * E) (hκW : κ_W * (C : ℂ) = 2 * α * E + c₃)
    (hμ : μ ^ 2 = -κ) (hr : r ^ 2 = κ) (hμInt : ∀ k : ℤ, 2 * μ ≠ k)
    {u : ℂ} {v : ℝ} (hden : β * exp (v : ℂ) - 2 * α ≠ 0) :
    let U : ℂ → ℂ := fun x ↦ b₃ * exp (r * x) + b₄ * exp (-r * x)
    let V : ℂ → ℂ := fun t ↦ exp (-t / 2) *
      (b₁ * whittakerW κ_W μ ((C : ℂ) * exp t) + b₂ * whittakerW κ_W (-μ) ((C : ℂ) * exp t))
    exp (-(v : ℂ)) / (β * exp (v : ℂ) - 2 * α) *
        (deriv (deriv (fun x ↦ U x * V (v : ℂ))) u +
          deriv (deriv (fun y ↦ U u * V y)) (v : ℂ)) +
      c₃ / (β * exp (v : ℂ) - 2 * α) * (U u * V (v : ℂ)) = E * (U u * V (v : ℂ)) := by
  intro U V
  have hU_deriv1 : deriv U = fun x ↦ b₃ * r * exp (r * x) - b₄ * r * exp (-r * x) := by
    ext x
    have h1 : HasDerivAt (fun s ↦ b₃ * exp (r * s)) (b₃ * r * exp (r * x)) x :=
      ((((hasDerivAt_id' x).const_mul r).cexp).const_mul b₃).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ b₄ * exp (-r * s)) (-b₄ * r * exp (-r * x)) x :=
      ((((hasDerivAt_id' x).const_mul (-r)).cexp).const_mul b₄).congr_deriv (by ring)
    exact ((h1.add h2).congr_deriv (by ring)).deriv
  have hU : deriv (deriv U) u = κ * U u := by
    rw [hU_deriv1]
    have h1 : HasDerivAt (fun s ↦ b₃ * r * exp (r * s)) (b₃ * r ^ 2 * exp (r * u)) u :=
      ((((hasDerivAt_id' u).const_mul r).cexp).const_mul (b₃ * r)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ b₄ * r * exp (-r * s)) (-b₄ * r ^ 2 * exp (-r * u)) u :=
      ((((hasDerivAt_id' u).const_mul (-r)).cexp).const_mul (b₄ * r)).congr_deriv (by ring)
    have hsub := (h1.sub h2).congr_deriv (by ring :
      b₃ * r ^ 2 * exp (r * u) - -b₄ * r ^ 2 * exp (-r * u) =
        b₃ * r ^ 2 * exp (r * u) + b₄ * r ^ 2 * exp (-r * u))
    rw [show (fun x ↦ b₃ * r * exp (r * x) - b₄ * r * exp (-r * x)) =
      (fun s ↦ b₃ * r * exp (r * s)) - (fun s ↦ b₄ * r * exp (-r * s)) from rfl, hsub.deriv]
    dsimp only [U]; linear_combination (b₃ * exp (r * u) + b₄ * exp (-r * u)) * hr
  exact darbouxThree_separation_pde hden hU (darbouxThree_whittaker_ode hC hC2 hκW hμ hμInt v)

end SeparationAndWhittaker

section Errata

open SmoothSection Complex
open scoped ContDiff

/-- Erratum (line 584): the literal potential `+ c₃ cos(u) φ₃(u)` in `paperHam301` fails to
commute with `pdeX₁ = ∂_u` at `(α = 0, β = 1, c₃ = 1)`. -/
theorem erratum_paperHam3_not_commute_X₁ : comm (paperHam301 1) (pdeX₁ 0 1) ≠ 0 := by
  have hU := isOpen_darbouxThreeDomain 0 1
  let g : SmoothSection (darbouxThreeDomain 0 1) :=
    darbouxThreeCos 0 1 *
      liftX (darbouxThreeDomain 0 1) (fun u ↦ Real.exp (-u) / Real.exp u) fun _ _ ↦
        (Real.contDiff_exp.comp contDiff_neg).contDiffAt.div
          Real.contDiff_exp.contDiffAt (Real.exp_ne_zero _)
  have hcomm_eq : comm (paperHam301 1) (pdeX₁ 0 1) = -mulOp (partialX _ hU g) := by
    have hlap : comm (mulOp (darbouxThreePhi3 0 1) * laplacian _ hU) (partialX _ hU) = 0 := by
      have h1 : comm (partialX _ hU) (mulOp (darbouxThreePhi3 0 1)) = 0 := by
        rw [comm_partialX_mulOp, darbouxThreePhi3_def, partialX_liftY, mulOp_zero]
      have h2 : comm (laplacian _ hU) (partialX _ hU) = 0 :=
        (comm_eq_zero_iff_commute _ _).mpr (commute_partialX_laplacian hU).symm
      rw [comm_mul_left, comm_antisymm (mulOp (darbouxThreePhi3 0 1)), h1, neg_zero, zero_mul, h2,
        mul_zero, add_zero]
    rw [paperHam301_def, pdeX₁_def, comm_add_left, hlap, zero_add, one_smul, comm_mulOp_partialX]
  have hdx_g : partialX _ hU g =
      liftX (darbouxThreeDomain 0 1)
        (fun u ↦ (-Real.sin u - 2 * Real.cos u) * Real.exp (-2 * u)) fun _ _ ↦
          ((Real.contDiff_sin.neg.sub (contDiff_const.mul Real.contDiff_cos)).mul
            (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt := by
    have hg_eq : g =
        liftX (darbouxThreeDomain 0 1) (fun u ↦ Real.cos u * Real.exp (-2 * u)) fun _ _ ↦
          (Real.contDiff_cos.mul
            (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt := by
      dsimp only [g]; rw [darbouxThreeCos_def, liftX_mul]
      refine liftX_eq_of_eqOn fun p _ ↦ ?_
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; ring_nf
    rw [hg_eq]
    refine partialX_liftX_of_hasDerivAt _ _ _ fun p _ ↦ ?_
    have h2 : HasDerivAt (fun u ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * p.1)) p.1 := by
      simpa [mul_comm] using ((hasDerivAt_id p.1).const_mul (-2 : ℝ)).exp
    refine ((Real.hasDerivAt_cos p.1).mul h2).congr_deriv ?_; ring
  intro hzero
  have h1 : comm (paperHam301 1) (pdeX₁ 0 1) (1 : SmoothSection (darbouxThreeDomain 0 1)) = 0 := by
    rw [hzero, LinearMap.zero_apply]
  rw [hcomm_eq, LinearMap.neg_apply, mulOp_apply, mul_one, hdx_g, zero_eq_mk, liftX_def,
    mk_neg] at h1
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ darbouxThreeDomain 0 1 := by rw [mem_darbouxThreeDomain]; norm_num
  have hmk := (mk_eq_mk_iff _ _).mp h1 (0, 0) hp
  norm_num [Real.sin_zero, Real.cos_zero, Real.exp_zero] at hmk

/-- Erratum (line 592): the literal constant term `- c₃² / 16` disagrees with the true `- c₃² / 4`
on the nonempty open domain `darbouxThreeDomain 0 1 = Set.univ` at `(α = 0, β = 1, c₃ = 1)`. -/
theorem erratum_line592_pde_casimir_const :
    pdeCasimir 0 1 1 - (0 : ℝ) ^ 2 • ham3 0 1 1 ^ 2 +
      ((1 : ℝ) / 4 - 1 * 0) • ham3 0 1 1 - ((1 : ℝ) ^ 2 / 16) • 1 ≠ 0 := by
  intro hzero
  rw [pde_casimir_eq 0 1 1] at hzero
  have h1 := congrArg (· (1 : SmoothSection (darbouxThreeDomain 0 1))) hzero
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, one_apply_eq_self, zero_pow two_ne_zero, zero_smul, zero_add,
    mul_zero, zero_sub, sub_zero, one_pow] at h1
  have h2 : (-(1 / 4 : ℝ)) • ham3 0 1 1 (1 : SmoothSection (darbouxThreeDomain 0 1)) +
      (1 / 4 : ℝ) • ham3 0 1 1 1 = 0 := by
    rw [← add_smul, neg_add_cancel, zero_smul]
  have h3 : (1 / 4 : ℝ) • (1 : SmoothSection (darbouxThreeDomain 0 1)) -
      (1 / 16 : ℝ) • (1 : SmoothSection (darbouxThreeDomain 0 1)) =
      (3 / 16 : ℝ) • (1 : SmoothSection (darbouxThreeDomain 0 1)) := by
    rw [← sub_smul]; norm_num
  rw [add_assoc ((-(1 / 4 : ℝ)) • ham3 0 1 1 1),
    add_comm ((1 / 4 : ℝ) • (1 : SmoothSection (darbouxThreeDomain 0 1))),
    ← add_assoc ((-(1 / 4 : ℝ)) • ham3 0 1 1 1), h2, zero_add, h3, one_eq_mk, mk_smul,
    zero_eq_mk] at h1
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ darbouxThreeDomain 0 1 := by rw [mem_darbouxThreeDomain]; norm_num
  have hmk := (mk_eq_mk_iff _ _).mp h1 (0, 0) hp
  norm_num at hmk

/-- Erratum (lines 597 & 599):
1. At `(α = 0, β = 1, c₃ = 1, E = 1)` and `(u = 0, v = 1)`, `Ψ = 1` solves the literal line 597
   PDE, whereas the true $D_{\mathrm{III}}$ Schrödinger PDE fails.
2. At `(α = 0, β = 1, c₃ = 1, E = 0, κ = 0)`, `U(u) = exp u` and `V(v) = 1` solve both
   literal line 599 ODEs everywhere, whereas the true Schrödinger PDE fails at `(0, 0)`. -/
theorem erratum_line597_pde_and_line599_ode :
    (let α : ℝ := 0; let β : ℝ := 1; let c₃ : ℝ := 1; let E : ℝ := 1
     let u : ℝ := 0; let v : ℝ := 1; let U : ℝ → ℝ := fun _ ↦ 1; let V : ℝ → ℝ := fun _ ↦ 1
     Real.exp (-v) / (β * Real.exp (-v) - 2 * α) *
         (deriv (deriv (fun x ↦ U x * V v)) u + deriv (deriv (fun y ↦ U u * V y)) v +
           c₃ * (U u * V v)) = E * (U u * V v) ∧
       Real.exp (-v) / (β * Real.exp v - 2 * α) *
           (deriv (deriv (fun x ↦ U x * V v)) u + deriv (deriv (fun y ↦ U u * V y)) v) +
         c₃ / (β * Real.exp v - 2 * α) * (U u * V v) ≠ E * (U u * V v)) ∧
    (let α : ℝ := 0; let β : ℝ := 1; let c₃ : ℝ := 1; let E : ℝ := 0; let κ : ℝ := 0
     let U : ℝ → ℝ := Real.exp; let V : ℝ → ℝ := fun _ ↦ 1
     (∀ x : ℝ, deriv (deriv U) x - (κ ^ 2 + c₃) * U x = 0) ∧
       (∀ y : ℝ, deriv (deriv V) y + (κ ^ 2 - (β * Real.exp (2 * y) - 2 * α * Real.exp y) * E) *
         V y = 0) ∧
       Real.exp (-0) / (β * Real.exp 0 - 2 * α) *
           (deriv (deriv (fun x ↦ U x * V 0)) 0 + deriv (deriv (fun y ↦ U 0 * V y)) 0) +
         c₃ / (β * Real.exp 0 - 2 * α) * (U 0 * V 0) ≠ E * (U 0 * V 0)) := by
  have hexp : deriv Real.exp = Real.exp := funext fun t ↦ (Real.hasDerivAt_exp t).deriv
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp only; simp only [mul_one, one_mul, deriv_const', add_zero, zero_add]
    rw [mul_zero, sub_zero, div_self (Real.exp_ne_zero (-1))]
  · dsimp only; simp only [mul_one, one_mul, deriv_const', add_zero, zero_add, sub_zero, mul_zero]
    rw [one_div, ← Real.exp_neg]; exact ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  · intro x; rw [hexp, hexp]; ring
  · intro y; dsimp only; simp [deriv_const']
  · dsimp only
    rw [show (fun x ↦ Real.exp x * (1 : ℝ)) = Real.exp from funext fun x ↦ mul_one _, hexp]
    norm_num [Real.exp_zero, deriv_const']

/-- Erratum (lines 601–602): the printed Whittaker index `κ_paper = 2 α / √(β E)` and
argument `z_paper(v) = 4 √(-β E) exp(v)` fail the true separated $D_{\mathrm{III}}$ radial ODE
at `(α = 0, β = -1, c₃ = 2, E = 1, κ = -1 / 16, μ = 1 / 4)` (`C_paper = 4`, `κ_paper = 0`). -/
theorem erratum_line601_whittaker_arg :
    ∃ v : ℝ,
      let α : ℂ := 0; let β : ℂ := -1; let c₃ : ℂ := 2; let E : ℂ := 1; let κ : ℂ := -1 / 16
      let μ : ℂ := 1 / 4
      let V_paper : ℂ → ℂ := fun t ↦ exp (-t / 2) * whittakerW 0 μ (4 * exp t)
      deriv (deriv V_paper) (v : ℂ) ≠
        (β * E * exp (2 * (v : ℂ)) - (2 * α * E + c₃) * exp (v : ℂ) - κ) *
          V_paper (v : ℂ) := by
  obtain ⟨t, ht_pos, hWt⟩ := whittakerW_zero_quarter_nonvanishing
  let v : ℝ := Real.log (t / 4)
  let μ : ℂ := 1 / 4
  have hμInt : ∀ k : ℤ, 2 * μ ≠ k := fun k h ↦ by
    have h' : ((1 / 2 : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
      calc ((1 / 2 : ℝ) : ℂ) = 2 * μ := by dsimp only [μ]; push_cast; ring
        _ = (k : ℂ) := h
        _ = ((k : ℝ) : ℂ) := by norm_cast
    have hk : (1 : ℝ) / 2 = (k : ℝ) := Complex.ofReal_inj.mp h'
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  have hμ₁ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0 := two_mul_add_one_add_nat_ne_zero hμInt
  have hμ₂ : ∀ n : ℕ, 2 * (-μ) + 1 + n ≠ 0 :=
    two_mul_add_one_add_nat_ne_zero (two_mul_neg_ne_int hμInt)
  have hw1 : ∀ z ∈ slitPlane, DifferentiableAt ℂ (whittakerW 0 μ) z := fun z hz ↦
    (differentiableAt_whittakerW_and_deriv 0 hμ₁ hμ₂ hz).1
  have hw2 : ∀ z ∈ slitPlane, DifferentiableAt ℂ (deriv (whittakerW 0 μ)) z := fun z hz ↦
    (differentiableAt_whittakerW_and_deriv 0 hμ₁ hμ₂ hz).2
  have hode_w : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv (whittakerW 0 μ)) z + (-z ^ 2 / 4 + 0 * z + (1 / 4 - μ ^ 2)) *
        whittakerW 0 μ z = 0 := fun z hz ↦
    whittakerW_ode 0 μ hμInt hz
  have h4exp : (4 : ℂ) * exp (v : ℂ) = (t : ℂ) := by
    have hreal : (4 : ℝ) * Real.exp v = t := by
      dsimp only [v]
      rw [Real.exp_log (div_pos ht_pos (by norm_num))]
      ring
    calc (4 : ℂ) * exp (v : ℂ) = (((4 * Real.exp v : ℝ) : ℂ)) := by
          rw [ofReal_mul, ofReal_exp]; norm_num
      _ = (t : ℂ) := by rw [hreal]
  have hv_slit : (4 : ℂ) * exp (v : ℂ) ∈ slitPlane := by
    rw [h4exp]
    exact Complex.ofReal_mem_slitPlane.mpr ht_pos
  have hres := whittaker_exp_ode hw1 hw2 hode_w hv_slit
  refine ⟨v, fun heq ↦ ?_⟩
  dsimp only [μ] at heq hres
  have hsub : ((4 : ℂ) ^ 2 / 4 * exp (2 * (v : ℂ)) - 0 * 4 * exp (v : ℂ) + (1 / 4 : ℂ) ^ 2 -
      ((-1 : ℂ) * 1 * exp (2 * (v : ℂ)) - (2 * 0 * 1 + 2) * exp (v : ℂ) - (-1 / 16 : ℂ))) *
      (exp (-(v : ℂ) / 2) * whittakerW 0 (1 / 4 : ℂ) ((4 : ℂ) * exp (v : ℂ))) = 0 := by
    rw [hres] at heq
    linear_combination heq
  have hexp2 : exp (2 * (v : ℂ)) = ((Real.exp (2 * v) : ℝ) : ℂ) := by
    rw [show 2 * (v : ℂ) = ((2 * v : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_exp]
  have hcoef : (4 : ℂ) ^ 2 / 4 * exp (2 * (v : ℂ)) - 0 * 4 * exp (v : ℂ) + (1 / 4 : ℂ) ^ 2 -
      ((-1 : ℂ) * 1 * exp (2 * (v : ℂ)) - (2 * 0 * 1 + 2) * exp (v : ℂ) - (-1 / 16 : ℂ)) =
      (((5 * Real.exp (2 * v) + 2 * Real.exp v : ℝ) : ℂ)) := by
    rw [hexp2, ← Complex.ofReal_exp]; push_cast; ring
  rw [hcoef, h4exp] at hsub
  have hpos_r : (0 : ℝ) < 5 * Real.exp (2 * v) + 2 * Real.exp v := by positivity
  have hpos_c : (((5 * Real.exp (2 * v) + 2 * Real.exp v : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos_r.ne'
  have hV_ne : exp (-(v : ℂ) / 2) * whittakerW 0 (1 / 4 : ℂ) (t : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) hWt
  exact hV_ne ((mul_eq_zero.mp hsub).resolve_left hpos_c)

end Errata

end Papers.arxiv_2302_11945.DarbouxThree
