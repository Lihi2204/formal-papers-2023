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

public import Papers.arxiv_2302_11945.DarbouxOne
public import Papers.arxiv_2302_11945.DiffOps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Differential-Operator Realization of the 2D Darboux Space $D_{\mathrm{I}}$

Formalizes the 2D differential-operator realization of the Darboux space $D_{\mathrm{I}}$ from
Section 3.1 (lines 246–261) of `arXiv:2302.11945v2`:

* `darbouxOneDomain`, `darbouxOnePhi1`, `ham1`, `pdeX₁`, `pdeX₂`, `pdeF`: smooth differential
  operators on `SmoothSection (darbouxOneDomain α β)`.
* `ham1_comm_pdeX₁`, `pdeF_eq`, `comm_pdeX₁_pdeF`, `ham1_comm_pdeX₂`, `ham1_comm_pdeF`,
  `comm_pdeX₂_pdeF`, `pde_functional_relation`: repaired commutator and functional identities.
* `erratum_eqa_X₁_F`, `erratum_eqa_X₂_F`, `erratum_eqc1_PDE`: counterexamples to the misprinted
  signs in `\eqref{eq:a}` and `\eqref{eq:c1}` in the differential-operator realization.
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxOne

open scoped ContDiff

section PDERealization

open SmoothSection

local instance instSMulCommClassSmoothSection (U : Set (ℝ × ℝ)) :
    SMulCommClass ℝ ℝ (SmoothSection U) :=
  Submodule.Quotient.smulCommClass (vanishingIdeal U) ℝ

/-- Open domain `{(x, y) : ℝ × ℝ | α * x + β ≠ 0}` for the 2D $D_{\mathrm{I}}$ system. -/
@[expose] def darbouxOneDomain (α β : ℝ) : Set (ℝ × ℝ) := {p | α * p.1 + β ≠ 0}

/-- The domain `darbouxOneDomain α β` is open in `ℝ × ℝ`. -/
theorem isOpen_darbouxOneDomain (α β : ℝ) : IsOpen (darbouxOneDomain α β) :=
  isOpen_ne.preimage ((continuous_const.mul continuous_fst).add continuous_const)

lemma phi1_contDiff (α β : ℝ) :
    ∀ p ∈ darbouxOneDomain α β, ContDiffAt ℝ ∞ (fun x ↦ (α * x + β)⁻¹) p.1 := fun _ hp ↦
  ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).inv hp

/-- Potential factor `φ₁(x) = (α x + β)⁻¹` on `darbouxOneDomain α β`. -/
noncomputable def darbouxOnePhi1 (α β : ℝ) : SmoothSection (darbouxOneDomain α β) :=
  liftX (darbouxOneDomain α β) (fun x ↦ (α * x + β)⁻¹) (phi1_contDiff α β)

/-- Definition unfolding lemma for `darbouxOnePhi1`. -/
theorem darbouxOnePhi1_def (α β : ℝ) :
    darbouxOnePhi1 α β =
      liftX (darbouxOneDomain α β) (fun x ↦ (α * x + β)⁻¹) (phi1_contDiff α β) := by
  rfl

/-- Linear coordinate section `α x + β` on `darbouxOneDomain α β`. -/
noncomputable def darbouxOneLinear (α β : ℝ) : SmoothSection (darbouxOneDomain α β) :=
  α • coordX (darbouxOneDomain α β) + algebraMap ℝ _ β

/-- Definition unfolding lemma for `darbouxOneLinear`. -/
theorem darbouxOneLinear_def (α β : ℝ) :
    darbouxOneLinear α β = α • coordX (darbouxOneDomain α β) + algebraMap ℝ _ β := by rfl

private lemma linear_mul_phi1 (α β : ℝ) : darbouxOneLinear α β * darbouxOnePhi1 α β = 1 := by
  rw [darbouxOneLinear_def, darbouxOnePhi1_def, coordX_def, liftX_def, liftX_def,
    mk_smul, mk_const, mk_add, mk_mul, one_eq_mk]
  exact mk_eq_of_eqOn fun _ hp ↦ by
    change (α * id _ + β) * (α * _ + β)⁻¹ = 1
    exact mul_inv_cancel₀ hp

private lemma partialY_phi1 (α β : ℝ) :
    partialY (darbouxOneDomain α β) (isOpen_darbouxOneDomain α β) (darbouxOnePhi1 α β) = 0 := by
  rw [darbouxOnePhi1_def]
  exact partialY_liftX _ _

private lemma partialX_phi1 (α β : ℝ) :
    partialX (darbouxOneDomain α β) (isOpen_darbouxOneDomain α β) (darbouxOnePhi1 α β) =
      -(α • darbouxOnePhi1 α β ^ 2) := by
  have hs : ∀ p ∈ darbouxOneDomain α β,
      ContDiffAt ℝ ∞ (fun x ↦ -(α * (α * x + β)⁻¹ ^ 2)) p.1 := fun p hp ↦
    (contDiffAt_const.mul ((phi1_contDiff α β p hp).pow 2)).neg
  rw [darbouxOnePhi1_def]
  refine (partialX_liftX_of_hasDerivAt _ _ hs fun p hp ↦ ?_).trans ?_
  · have hlin : HasDerivAt (fun x ↦ α * x + β) α p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul α).add_const β
    refine (hlin.inv hp).congr_deriv ?_; rw [sq]; field_simp [hp]
  · simp only [liftX_def, pow_two, mk_mul, mk_smul, mk_neg]
    exact mk_eq_of_eqOn fun _ _ ↦ by dsimp [Pi.mul_def]

/-- 2D Darboux Hamiltonian `H₁ = φ₁(x)(∂_x² + ∂_y² + c₁)` on `SmoothSection`. -/
noncomputable def ham1 (α β c₁ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxOneDomain α β)) :=
  mulOp (darbouxOnePhi1 α β) * (laplacian _ (isOpen_darbouxOneDomain α β) + c₁ • 1)

/-- Definition unfolding lemma for `ham1`. -/
theorem ham1_def (α β c₁ : ℝ) : ham1 α β c₁ =
    mulOp (darbouxOnePhi1 α β) * (laplacian _ (isOpen_darbouxOneDomain α β) + c₁ • 1) := by rfl

/-- First-order symmetry $\hat{X}_1 = \partial_y$. -/
noncomputable def pdeX₁ (α β : ℝ) :
    Module.End ℝ (SmoothSection (darbouxOneDomain α β)) :=
  partialY _ (isOpen_darbouxOneDomain α β)

/-- Definition unfolding lemma for `pdeX₁`. -/
theorem pdeX₁_def (α β : ℝ) : pdeX₁ α β = partialY _ (isOpen_darbouxOneDomain α β) := by rfl

/-- Second-order symmetry $\hat{X}_2$ on `SmoothSection (darbouxOneDomain α β)`. -/
noncomputable def pdeX₂ (α β c₁ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxOneDomain α β)) :=
  let U := darbouxOneDomain α β; let hU := isOpen_darbouxOneDomain α β
  mulOp (coordY U) * partialX U hU * partialY U hU - mulOp (coordX U) * partialY U hU ^ 2 +
    (1 / 2 : ℝ) • partialX U hU - (α / 4) • (mulOp (coordY U ^ 2) * ham1 α β c₁)

/-- Definition unfolding lemma for `pdeX₂`. -/
theorem pdeX₂_def (α β c₁ : ℝ) :
    pdeX₂ α β c₁ = let U := darbouxOneDomain α β; let hU := isOpen_darbouxOneDomain α β
      mulOp (coordY U) * partialX U hU * partialY U hU - mulOp (coordX U) * partialY U hU ^ 2 +
        (1 / 2 : ℝ) • partialX U hU - (α / 4) • (mulOp (coordY U ^ 2) * ham1 α β c₁) := by rfl

/-- Commutator integral $\hat{F} = [\hat{X}_1, \hat{X}_2]$. -/
noncomputable def pdeF (α β c₁ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxOneDomain α β)) :=
  comm (pdeX₁ α β) (pdeX₂ α β c₁)

/-- Definition unfolding lemma for `pdeF`. -/
theorem pdeF_def (α β c₁ : ℝ) : pdeF α β c₁ = comm (pdeX₁ α β) (pdeX₂ α β c₁) := by rfl

section AbstractAlgebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

private lemma comm_sq_one {d m : R} (h : comm d m = 1) : comm (d ^ 2) m = (2 : ℝ) • d := by
  rw [sq, comm_mul_left, h, mul_one, one_mul, two_smul]

omit [Algebra ℝ R] in
private lemma comm_sq_zero_l {d m : R} (h : comm d m = 0) : comm (d ^ 2) m = 0 := by
  rw [sq, comm_mul_left, h, mul_zero, zero_mul, add_zero]

omit [Algebra ℝ R] in
private lemma comm_sq_zero_r {d m : R} (h : comm d m = 0) : comm d (m ^ 2) = 0 := by
  rw [sq, comm_mul_right, h, zero_mul, mul_zero, add_zero]

private lemma abs_darbouxOne_relations (α β c₁ : ℝ) {dx dy mx my mphi : R}
    (hxy : dx * dy = dy * dx) (hdx_x : comm dx mx = 1) (hdx_y : comm dx my = 0)
    (hdy_x : comm dy mx = 0) (hdy_y : comm dy my = 1) (hm_xy : comm mx my = 0)
    (hphi_x : comm mphi mx = 0) (hphi_y : comm mphi my = 0) (hphi_dy : comm mphi dy = 0)
    (hphi_dx : comm mphi dx = α • mphi ^ 2) (hlin : (α • mx + β • (1 : R)) * mphi = 1) :
    let L := dx ^ 2 + dy ^ 2 + c₁ • 1; let H := mphi * L
    let X₂ := my * dx * dy - mx * dy ^ 2 + (1 / 2 : ℝ) • dx - (α / 4) • (my ^ 2 * H)
    let F := comm dy X₂
    comm H dy = 0 ∧ F = dx * dy - (α / 2) • (my * H) ∧ comm dy F = -(α / 2) • H ∧
      comm H X₂ = 0 ∧ comm X₂ F = (2 : ℝ) • dy ^ 3 + c₁ • dy - β • (H * dy) ∧
      F ^ 2 + dy ^ 4 + c₁ • dy ^ 2 - β • (H * dy ^ 2) + α • (H * X₂) = 0 := by
  intro L H X₂ F
  have hdyx : comm dy dx = 0 := (comm_eq_zero_iff_commute _ _).mpr hxy.symm
  have hdxmy : dx * my = my * dx := (comm_eq_zero_iff_commute _ _).mp hdx_y
  have hdmy : dy * my = my * dy + 1 := by rw [← hdy_y, comm_def]; abel
  have hLx : comm L dx = 0 := by
    simp only [L, comm_add_left, comm_smul_left, comm_one_left, smul_zero, add_zero,
      comm_sq_zero_l (comm_self (a := dx)), comm_sq_zero_l hdyx]
  have hLy : comm L dy = 0 := by
    simp only [L, comm_add_left, comm_smul_left, comm_one_left, smul_zero, add_zero,
      comm_sq_zero_l ((comm_eq_zero_iff_commute _ _).mpr hxy), comm_sq_zero_l (comm_self (a := dy))]
  have hL_mx : comm L mx = (2 : ℝ) • dx := by
    simp only [L, comm_add_left, comm_smul_left, comm_one_left, smul_zero, add_zero,
      comm_sq_one hdx_x, comm_sq_zero_l hdy_x]
  have hL_my : comm L my = (2 : ℝ) • dy := by
    simp only [L, comm_add_left, comm_smul_left, comm_one_left, smul_zero, zero_add, add_zero,
      comm_sq_zero_l hdx_y, comm_sq_one hdy_y]
  have hH_dy : comm H dy = 0 := by rw [comm_mul_left, hLy, hphi_dy, mul_zero, zero_mul, add_zero]
  have hdy_H : comm dy H = 0 := by rw [comm_antisymm, hH_dy, neg_zero]
  have hHy_eq : H * dy = dy * H := (comm_eq_zero_iff_commute _ _).mp hH_dy
  have hHy2_eq : H * dy ^ 2 = dy ^ 2 * H := by
    rw [sq, ← mul_assoc, hHy_eq, mul_assoc, hHy_eq, ← mul_assoc]
  have hHx : comm H dx = α • (mphi * H) := by
    rw [comm_mul_left, hLx, mul_zero, zero_add, hphi_dx, smul_mul_assoc, sq, mul_assoc]
  have hH_y : comm H my = (2 : ℝ) • (mphi * dy) := by
    rw [comm_mul_left, hL_my, hphi_y, zero_mul, add_zero, mul_smul_comm]
  have hF : F = dx * dy - (α / 2) • (my * H) := by
    have h1 : comm dy (my * dx * dy) = dx * dy := by
      rw [comm_mul_right, comm_self, mul_zero, add_zero, comm_mul_right, hdyx, mul_zero, add_zero,
        hdy_y, one_mul]
    have h2 : comm dy (mx * dy ^ 2) = 0 := by
      rw [comm_mul_right, hdy_x, comm_sq_zero_r (comm_self (a := dy)), mul_zero, zero_mul, add_zero]
    have h3 : comm dy (my ^ 2 * H) = (2 : ℝ) • (my * H) := by
      rw [comm_mul_right, sq, comm_mul_right, hdy_y, mul_one, one_mul, ← two_smul ℝ my, hdy_H,
        mul_zero, add_zero, smul_mul_assoc]
    simp only [F, X₂, comm_sub_right, comm_add_right, comm_smul_right, h1, h2, hdyx, h3, sub_zero,
      smul_zero, add_zero, smul_smul, show (α / 4) * 2 = α / 2 by ring]
  have hdyF : comm dy F = -(α / 2) • H := by
    have h1 : comm dy (dx * dy) = 0 := by
      rw [comm_mul_right, hdyx, comm_self, mul_zero, zero_mul, add_zero]
    have h2 : comm dy (my * H) = H := by
      rw [comm_mul_right, hdy_y, hdy_H, one_mul, mul_zero, add_zero]
    rw [hF, comm_sub_right, comm_smul_right, h1, h2, zero_sub, neg_smul]
  have hHX₂ : comm H X₂ = 0 := by
    have hL_A : comm L (my * dx * dy - mx * dy ^ 2 + (1 / 2 : ℝ) • dx) = 0 := by
      rw [comm_add_right, comm_sub_right, comm_smul_right, hLx, smul_zero, add_zero,
        comm_mul_right, hLy, mul_zero, add_zero, comm_mul_right, hL_my, hLx, mul_zero, add_zero,
        comm_mul_right, hL_mx, comm_sq_zero_r hLy, mul_zero, add_zero, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, mul_assoc, ← mul_assoc dy dx dy, ← hxy, mul_assoc, ← sq,
        sub_self]
    have hphi_A : comm mphi (my * dx * dy - mx * dy ^ 2 + (1 / 2 : ℝ) • dx) =
        α • (my * mphi ^ 2 * dy + (1 / 2 : ℝ) • mphi ^ 2) := by
      rw [comm_add_right, comm_sub_right, comm_smul_right, hphi_dx, comm_mul_right, hphi_dy,
        mul_zero, add_zero, comm_mul_right, hphi_y, hphi_dx, zero_mul, zero_add, comm_mul_right,
        hphi_x, comm_sq_zero_r hphi_dy, mul_zero, zero_mul, add_zero, sub_zero, mul_smul_comm,
        smul_mul_assoc, show (1 / 2 : ℝ) • α • mphi ^ 2 = α • (1 / 2 : ℝ) • mphi ^ 2 by
          rw [smul_smul, smul_smul, mul_comm], ← smul_add]
    have hHA : comm H (my * dx * dy - mx * dy ^ 2 + (1 / 2 : ℝ) • dx) =
        α • (my * mphi * dy * H + (1 / 2 : ℝ) • (mphi * H)) := by
      have hdyL : dy * L = L * dy := ((comm_eq_zero_iff_commute _ _).mp hLy).symm
      have hm2 : my * mphi ^ 2 * dy * L = my * mphi * dy * H := by
        calc my * mphi ^ 2 * dy * L = my * (mphi * (mphi * (dy * L))) := by
              rw [sq]; simp only [mul_assoc]
          _ = my * (mphi * ((mphi * L) * dy)) := by rw [hdyL, ← mul_assoc mphi L dy]
          _ = my * mphi * dy * H := by
              change my * (mphi * (H * dy)) = _; rw [hHy_eq]; simp only [mul_assoc]
      rw [show H = mphi * L from rfl, comm_mul_left, hL_A, mul_zero, zero_add, hphi_A,
        smul_mul_assoc, add_mul, smul_mul_assoc, show mphi ^ 2 * L = mphi * H by rw [sq, mul_assoc],
        hm2]
    have hHy2 : comm H (my ^ 2) = (4 : ℝ) • (my * mphi * dy) + (2 : ℝ) • mphi := by
      have hpm : mphi * my = my * mphi := (comm_eq_zero_iff_commute _ _).mp hphi_y
      rw [sq, comm_mul_right, hH_y, smul_mul_assoc, mul_smul_comm, mul_assoc mphi dy my, hdmy,
        mul_add, mul_one, ← mul_assoc mphi my dy, hpm, smul_add, ← mul_assoc my mphi dy]
      module
    simp only [X₂, comm_sub_right, comm_smul_right, comm_mul_right, comm_self, mul_zero, add_zero,
      hHA, hHy2, add_mul, smul_mul_assoc, smul_add, smul_smul,
      show (α / 4) * 4 = α by ring, show (α / 4) * 2 = α * (1 / 2) by ring]; abel
  have hX₂H : comm X₂ H = 0 := by rw [comm_antisymm, hHX₂, neg_zero]
  have hHx2_eq : H * X₂ = X₂ * H := (comm_eq_zero_iff_commute _ _).mp hHX₂
  have hH_dxdy : comm H (dx * dy) = α • (mphi * dy * H) := by
    rw [comm_mul_right, hH_dy, mul_zero, add_zero, hHx, smul_mul_assoc, mul_assoc mphi H dy,
      hHy_eq, ← mul_assoc mphi dy H]
  have hdx2 : dx ^ 2 = α • (mx * H) + β • H - dy ^ 2 - c₁ • 1 := by
    have hL : α • (mx * H) + β • H = dx ^ 2 + dy ^ 2 + c₁ • 1 := by
      calc α • (mx * H) + β • H = (α • mx + β • (1 : R)) * (mphi * L) := by
            simp only [add_mul, smul_mul_assoc, one_mul]; rfl
        _ = dx ^ 2 + dy ^ 2 + c₁ • 1 := by rw [← mul_assoc, hlin, one_mul]
    rw [hL]; abel
  have hX₂F : comm X₂ F = (2 : ℝ) • dy ^ 3 + c₁ • dy - β • (H * dy) := by
    have hX₂_my : comm X₂ my = my * dx - (2 : ℝ) • (mx * dy) - (α / 2) • (my ^ 2 * mphi * dy) := by
      have hmxy : comm (my * dx) my = 0 := by
        rw [comm_mul_left, hdx_y, comm_self, mul_zero, zero_mul, add_zero]
      have h1 : comm (my * dx * dy) my = my * dx := by
        rw [comm_mul_left, hdy_y, mul_one, hmxy, zero_mul, add_zero]
      have h2 : comm (mx * dy ^ 2) my = (2 : ℝ) • (mx * dy) := by
        rw [comm_mul_left, comm_sq_one hdy_y, hm_xy, zero_mul, add_zero, mul_smul_comm]
      have h3 : comm (my ^ 2 * H) my = (2 : ℝ) • (my ^ 2 * mphi * dy) := by
        rw [comm_mul_left, hH_y, comm_sq_zero_l (comm_self (a := my)), zero_mul, add_zero,
          mul_smul_comm, ← mul_assoc]
      simp only [X₂, comm_sub_left, comm_add_left, comm_smul_left, h1, h2, hdx_y, smul_zero,
        add_zero, h3, smul_smul, show (α / 4) * 2 = α / 2 by ring]
    have hX₂_d : comm X₂ (dx * dy) = dy ^ 3 - dx ^ 2 * dy + (α / 2) • (my * dx * H) -
        (α ^ 2 / 4) • (my ^ 2 * mphi * dy * H) := by
      have hdy_d : comm dy (dx * dy) = 0 := by
        rw [comm_mul_right, hdyx, comm_self, mul_zero, zero_mul, add_zero]
      have hdx_d : comm dx (dx * dy) = 0 := by
        rw [comm_mul_right, comm_self, (comm_eq_zero_iff_commute _ _).mpr hxy, mul_zero, zero_mul,
          add_zero]
      have h1 : comm (my * dx * dy) (dx * dy) = -(dx ^ 2 * dy) := by
        have hy_d : comm my (dx * dy) = -dx := by
          rw [comm_mul_right, comm_antisymm my dx, hdx_y, neg_zero, zero_mul, zero_add,
            comm_antisymm my dy, hdy_y, mul_neg, mul_one]
        rw [comm_mul_left, hdy_d, mul_zero, comm_mul_left, hdx_d, hy_d, mul_zero,
          zero_add, zero_add, neg_mul, neg_mul, ← sq]
      have h2 : comm (mx * dy ^ 2) (dx * dy) = -(dy ^ 3) := by
        have hx_d : comm mx (dx * dy) = -dy := by
          rw [comm_mul_right, comm_antisymm mx dx, hdx_x, comm_antisymm mx dy, hdy_x, neg_zero,
            mul_zero, add_zero, neg_mul, one_mul]
        rw [comm_mul_left, comm_sq_zero_l hdy_d, hx_d, mul_zero, zero_add, neg_mul, ← pow_succ']
      have h3 : comm (my ^ 2 * H) (dx * dy) =
          α • (my ^ 2 * mphi * dy * H) - (2 : ℝ) • (my * dx * H) := by
        have hy2_d : comm (my ^ 2) (dx * dy) = -((2 : ℝ) • (my * dx)) := by
          have hdy_y2 : comm (my ^ 2) dy = -((2 : ℝ) • my) := by
            rw [comm_antisymm, sq, comm_mul_right, hdy_y, mul_one, one_mul, two_smul]
          have hdx_y2 : comm (my ^ 2) dx = 0 := by
            rw [comm_antisymm, sq, comm_mul_right, hdx_y, zero_mul, mul_zero, add_zero, neg_zero]
          rw [comm_mul_right, hdx_y2, hdy_y2, zero_mul, zero_add, mul_neg, mul_smul_comm, hdxmy]
        rw [comm_mul_left, hH_dxdy, hy2_d, mul_smul_comm, neg_mul, ← sub_eq_add_neg,
          smul_mul_assoc]; simp only [mul_assoc]
      simp only [X₂, comm_sub_left, comm_add_left, comm_smul_left, h1, h2, h3, hdx_d, smul_zero,
        add_zero, sub_neg_eq_add, smul_sub, smul_smul,
        show (α / 4) * α = α ^ 2 / 4 by ring, show (α / 4) * 2 = α / 2 by ring]; abel
    have hmain : comm X₂ F = dy ^ 3 - dx ^ 2 * dy + α • (mx * dy * H) := by
      rw [hF, comm_sub_right, comm_smul_right, hX₂_d, comm_mul_right, hX₂H, mul_zero, add_zero,
        hX₂_my, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_sub, smul_sub, smul_smul,
        smul_smul, show (α / 2) * 2 = α by ring, show (α / 2) * (α / 2) = α ^ 2 / 4 by ring,
        mul_assoc mx dy H]; abel
    rw [hmain, hdx2, sub_mul, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul, mul_assoc mx H dy, hHy_eq, ← mul_assoc mx dy H, ← pow_succ dy 2]
    module
  have hrel : F ^ 2 + dy ^ 4 + c₁ • dy ^ 2 - β • (H * dy ^ 2) + α • (H * X₂) = 0 := by
    have hdxdy_y : dx * dy * my = my * dx * dy + dx := by
      rw [mul_assoc dx dy my, hdmy, mul_add, mul_one, ← mul_assoc, hdxmy, mul_assoc]
    have hF2 : F ^ 2 = dx ^ 2 * dy ^ 2 - α • (my * dx * dy * H) - (α / 2) • (dx * H) +
        (α ^ 2 / 4) • (my ^ 2 * H ^ 2) := by
      have h1 : (dx * dy) * (dx * dy) = dx ^ 2 * dy ^ 2 := by
        rw [mul_assoc dx dy (dx * dy), ← mul_assoc dy dx dy, ← hxy, mul_assoc, ← sq, ← mul_assoc,
          ← sq]
      have h2 : (dx * dy) * (my * H) = my * dx * dy * H + dx * H := by
        rw [← mul_assoc (dx * dy), hdxdy_y, add_mul]
      have h3 : (my * H) * (dx * dy) = my * dx * dy * H + α • (my * (mphi * dy * H)) := by
        have hHd : H * (dx * dy) = dx * dy * H + α • (mphi * dy * H) := by
          rw [← hH_dxdy, comm_def]; abel
        rw [mul_assoc my, hHd, mul_add, mul_smul_comm]; simp only [mul_assoc]
      have h4 : (my * H) * (my * H) = my ^ 2 * H ^ 2 + (2 : ℝ) • (my * (mphi * dy * H)) := by
        have hHy : H * my = my * H + (2 : ℝ) • (mphi * dy) := by rw [← hH_y, comm_def]; abel
        rw [mul_assoc my, ← mul_assoc H, hHy, add_mul, smul_mul_assoc, mul_add, mul_smul_comm,
          ← mul_assoc my (my * H) H, ← mul_assoc my my H, ← sq, mul_assoc (my ^ 2) H H, ← sq H]
      rw [hF, sq, mul_sub, sub_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, h1, h2, h3, h4]
      simp only [smul_add, smul_smul, show (α / 2) * (α / 2) = α ^ 2 / 4 by ring,
        show (α / 2) * α = α ^ 2 / 2 by ring,
        show (α / 2) * ((α / 2) * 2) = α ^ 2 / 2 by ring]
      have hmid : (α / 2 : ℝ) • (my * dx * dy * H) + (α / 2 : ℝ) • (my * dx * dy * H) =
          α • (my * dx * dy * H) := by
        rw [← two_smul ℝ ((α / 2) • _), smul_smul, show (2 : ℝ) * (α / 2) = α by ring]
      rw [← hmid]; abel
    have hX2H : α • (H * X₂) = α • (my * dx * dy * H) - α • (mx * dy ^ 2 * H) +
        (α / 2) • (dx * H) - (α ^ 2 / 4) • (my ^ 2 * H ^ 2) := by
      rw [hHx2_eq]; simp only [X₂, sub_mul, add_mul, smul_mul_assoc, mul_assoc (my ^ 2) H H, ← sq H,
        smul_sub, smul_add, smul_smul, show α * (1 / 2) = α / 2 by ring,
        show α * (α / 4) = α ^ 2 / 4 by ring]
    rw [hF2, hX2H, hdx2, sub_mul, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul, mul_assoc mx H (dy ^ 2), hHy2_eq, ← mul_assoc mx (dy ^ 2) H,
      ← pow_add, show 2 + 2 = 4 by rfl]; abel
  exact ⟨hH_dy, hF, hdyF, hHX₂, hX₂F, hrel⟩

end AbstractAlgebra

private lemma pde_alg (α β c₁ : ℝ) :
    let U := darbouxOneDomain α β; let hU := isOpen_darbouxOneDomain α β
    comm (ham1 α β c₁) (pdeX₁ α β) = 0 ∧
      pdeF α β c₁ = partialX U hU * partialY U hU - (α / 2) • (mulOp (coordY U) * ham1 α β c₁) ∧
      comm (pdeX₁ α β) (pdeF α β c₁) = -(α / 2) • ham1 α β c₁ ∧
      comm (ham1 α β c₁) (pdeX₂ α β c₁) = 0 ∧
      comm (pdeX₂ α β c₁) (pdeF α β c₁) =
        (2 : ℝ) • pdeX₁ α β ^ 3 + c₁ • pdeX₁ α β - β • (ham1 α β c₁ * pdeX₁ α β) ∧
      pdeF α β c₁ ^ 2 + pdeX₁ α β ^ 4 + c₁ • pdeX₁ α β ^ 2 -
        β • (ham1 α β c₁ * pdeX₁ α β ^ 2) + α • (ham1 α β c₁ * pdeX₂ α β c₁) = 0 := by
  set U := darbouxOneDomain α β
  have hU : IsOpen U := isOpen_darbouxOneDomain α β
  set dx := partialX U hU
  set dy := partialY U hU
  set mx := mulOp (coordX U)
  set my := mulOp (coordY U)
  set mphi := mulOp (darbouxOnePhi1 α β)
  have hlin : (α • mx + β • (1 : Module.End ℝ (SmoothSection U))) * mphi = 1 := by
    change (α • mulOp (coordX U) + β • 1) * mulOp (darbouxOnePhi1 α β) = 1
    rw [← mulOp_const, ← mulOp_smul, ← mulOp_add, ← darbouxOneLinear_def, ← mulOp_mul,
      linear_mul_phi1, mulOp_one]
  have hH : ham1 α β c₁ = mphi * (dx ^ 2 + dy ^ 2 + c₁ • 1) := by
    rw [ham1_def, laplacian_def]
  have hX₂ : pdeX₂ α β c₁ = my * dx * dy - mx * dy ^ 2 + (1 / 2 : ℝ) • dx -
      (α / 4) • (my ^ 2 * (mphi * (dx ^ 2 + dy ^ 2 + c₁ • 1))) := by
    rw [pdeX₂_def, ← hH]
    dsimp only
    rw [sq (coordY U), mulOp_mul, ← sq my]
  have hpy : comm mphi dy = 0 := by
    rw [comm_mulOp_partialY, partialY_phi1, mulOp_zero, neg_zero]
  have hpx : comm mphi dx = α • mphi ^ 2 := by
    rw [comm_mulOp_partialX, partialX_phi1, mulOp_neg, neg_neg, mulOp_smul, sq, mulOp_mul, ← sq]
  have hrel := abs_darbouxOne_relations (R := Module.End ℝ (SmoothSection U)) α β c₁
    (dx := dx) (dy := dy) (mx := mx) (my := my) (mphi := mphi)
    (commute_partialX_partialY U hU).eq
    (by rw [comm_partialX_mulOp, partialX_coordX, mulOp_one])
    (by rw [comm_partialX_mulOp, partialX_coordY, mulOp_zero])
    (by rw [comm_partialY_mulOp, partialY_coordX, mulOp_zero])
    (by rw [comm_partialY_mulOp, partialY_coordY, mulOp_one])
    ((comm_eq_zero_iff_commute _ _).mpr (commute_mulOp _ _))
    ((comm_eq_zero_iff_commute _ _).mpr (commute_mulOp _ _))
    ((comm_eq_zero_iff_commute _ _).mpr (commute_mulOp _ _)) hpy hpx hlin
  dsimp only at hrel ⊢
  rw [pdeF_def, pdeX₁_def, hX₂, hH]
  exact hrel

/-- Exact symmetry `[H₁, X₁] = 0` on `SmoothSection (darbouxOneDomain α β)`. -/
theorem ham1_comm_pdeX₁ (α β c₁ : ℝ) : comm (ham1 α β c₁) (pdeX₁ α β) = 0 := (pde_alg α β c₁).1

/-- Explicit simplified formula `pdeF = ∂_x ∂_y - (α / 2) • (M_y * ham1)`. -/
theorem pdeF_eq (α β c₁ : ℝ) :
    pdeF α β c₁ = partialX (darbouxOneDomain α β) (isOpen_darbouxOneDomain α β) *
        partialY (darbouxOneDomain α β) (isOpen_darbouxOneDomain α β) -
      (α / 2) • (mulOp (coordY (darbouxOneDomain α β)) * ham1 α β c₁) := (pde_alg α β c₁).2.1

/-- Repaired commutator `[X₁, F] = -(α / 2) • ham1` (opposite sign to `\eqref{eq:a}`). -/
theorem comm_pdeX₁_pdeF (α β c₁ : ℝ) :
    comm (pdeX₁ α β) (pdeF α β c₁) = -(α / 2) • ham1 α β c₁ := (pde_alg α β c₁).2.2.1

/-- Exact symmetry `[H₁, X₂] = 0` on `SmoothSection (darbouxOneDomain α β)`. -/
theorem ham1_comm_pdeX₂ (α β c₁ : ℝ) : comm (ham1 α β c₁) (pdeX₂ α β c₁) = 0 :=
  (pde_alg α β c₁).2.2.2.1

/-- Exact symmetry `[H₁, F] = 0` on `SmoothSection (darbouxOneDomain α β)`. -/
theorem ham1_comm_pdeF (α β c₁ : ℝ) : comm (ham1 α β c₁) (pdeF α β c₁) = 0 := by
  have hjac : ∀ a b c : Module.End ℝ (SmoothSection (darbouxOneDomain α β)),
      comm a (comm b c) = comm (comm a b) c + comm b (comm a c) := fun a b c ↦ by
    simp only [comm_def]; noncomm_ring
  rw [pdeF_def, hjac, ham1_comm_pdeX₁, ham1_comm_pdeX₂, comm_zero_left, comm_zero_right, add_zero]

/-- Repaired cubic relation `[X₂, F] = 2 X₁³ + c₁ X₁ - β H₁ X₁`. -/
theorem comm_pdeX₂_pdeF (α β c₁ : ℝ) :
    comm (pdeX₂ α β c₁) (pdeF α β c₁) =
      (2 : ℝ) • pdeX₁ α β ^ 3 + c₁ • pdeX₁ α β - β • (ham1 α β c₁ * pdeX₁ α β) :=
  (pde_alg α β c₁).2.2.2.2.1

/-- Repaired functional relation `F² + X₁⁴ + c₁ X₁² - β H₁ X₁² + α H₁ X₂ = 0`. -/
theorem pde_functional_relation (α β c₁ : ℝ) :
    pdeF α β c₁ ^ 2 + pdeX₁ α β ^ 4 + c₁ • pdeX₁ α β ^ 2 -
        β • (ham1 α β c₁ * pdeX₁ α β ^ 2) + α • (ham1 α β c₁ * pdeX₂ α β c₁) = 0 :=
  (pde_alg α β c₁).2.2.2.2.2

/-- Literal right-hand side of `\eqref{eq:c1}` (with `- α H₁ X₂`). -/
noncomputable def paperEqC1PDE (α β c₁ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxOneDomain α β)) :=
  pdeF α β c₁ ^ 2 + pdeX₁ α β ^ 4 + c₁ • pdeX₁ α β ^ 2 -
    β • (ham1 α β c₁ * pdeX₁ α β ^ 2) - α • (ham1 α β c₁ * pdeX₂ α β c₁)

/-- Definition unfolding lemma for `paperEqC1PDE`. -/
theorem paperEqC1PDE_def (α β c₁ : ℝ) :
    paperEqC1PDE α β c₁ =
      pdeF α β c₁ ^ 2 + pdeX₁ α β ^ 4 + c₁ • pdeX₁ α β ^ 2 -
        β • (ham1 α β c₁ * pdeX₁ α β ^ 2) - α • (ham1 α β c₁ * pdeX₂ α β c₁) := by rfl

/-- Literal Casimir expression `K₁` from line 260 of `arXiv:2302.11945v2`. -/
noncomputable def paperK₁ (α β c₁ : ℝ) :
    Module.End ℝ (SmoothSection (darbouxOneDomain α β)) :=
  pdeF α β c₁ ^ 2 - α • (ham1 α β c₁ * pdeX₂ α β c₁) -
    (c₁ • (1 : Module.End ℝ (SmoothSection (darbouxOneDomain α β))) - β • ham1 α β c₁) *
      pdeX₁ α β ^ 2 - pdeX₁ α β ^ 4

/-- Definition unfolding lemma for `paperK₁`. -/
theorem paperK₁_def (α β c₁ : ℝ) :
    paperK₁ α β c₁ =
      pdeF α β c₁ ^ 2 - α • (ham1 α β c₁ * pdeX₂ α β c₁) -
        (c₁ • (1 : Module.End ℝ (SmoothSection (darbouxOneDomain α β))) - β • ham1 α β c₁) *
          pdeX₁ α β ^ 2 - pdeX₁ α β ^ 4 := by rfl

private lemma pt10_mem : ((1 : ℝ), (0 : ℝ)) ∈ darbouxOneDomain 1 0 := by
  change (1 : ℝ) * 1 + 0 ≠ 0; norm_num

private lemma phi1_mul_coordX : darbouxOnePhi1 1 0 * coordX (darbouxOneDomain 1 0) = 1 := by
  have hlin : darbouxOneLinear 1 0 = coordX (darbouxOneDomain 1 0) := by
    rw [darbouxOneLinear_def, one_smul, map_zero, add_zero]
  rw [← hlin, mul_comm, linear_mul_phi1]

private lemma ham1_zero_apply (ψ : SmoothSection (darbouxOneDomain 1 0)) :
    ham1 1 0 0 ψ =
      darbouxOnePhi1 1 0 * laplacian (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0) ψ := by
  rw [ham1_def, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    zero_smul ℝ ψ, add_zero, mulOp_apply]

private lemma partialX_coordX_pow (U : Set (ℝ × ℝ)) (hU : IsOpen U) (n : ℕ) :
    partialX U hU (coordX U ^ (n + 1)) = ((n : ℝ) + 1) • coordX U ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', partialX_mul, ih, partialX_coordX hU, one_mul, mul_smul_comm, ← pow_succ',
      Nat.cast_add, Nat.cast_one]
    module

private lemma partialY_coordX_pow (U : Set (ℝ × ℝ)) (hU : IsOpen U) (n : ℕ) :
    partialY U hU (coordX U ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap ℝ _), partialY_const]
  | succ n ih => rw [pow_succ', partialY_mul, ih, partialY_coordX hU, zero_mul, mul_zero, add_zero]

private lemma partialX_coordY_pow (U : Set (ℝ × ℝ)) (hU : IsOpen U) (n : ℕ) :
    partialX U hU (coordY U ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap ℝ _), partialX_const]
  | succ n ih => rw [pow_succ', partialX_mul, ih, partialX_coordY hU, zero_mul, mul_zero, add_zero]

private lemma partialY_coordY_pow (U : Set (ℝ × ℝ)) (hU : IsOpen U) (n : ℕ) :
    partialY U hU (coordY U ^ (n + 1)) = ((n : ℝ) + 1) • coordY U ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', partialY_mul, ih, partialY_coordY hU, one_mul, mul_smul_comm, ← pow_succ',
      Nat.cast_add, Nat.cast_one]
    module

private lemma ham1_coordX_pow {n : ℕ} :
    ham1 1 0 0 (coordX (darbouxOneDomain 1 0) ^ (n + 3)) =
      (((n : ℝ) + 3) * ((n : ℝ) + 2)) • coordX (darbouxOneDomain 1 0) ^ n := by
  rw [ham1_zero_apply, laplacian_def, LinearMap.add_apply,
    pow_two (partialX (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)),
    pow_two (partialY (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)),
    mul_apply_eq_comp, mul_apply_eq_comp,
    partialX_coordX_pow _ (isOpen_darbouxOneDomain 1 0) (n + 2), map_smul,
    partialX_coordX_pow _ (isOpen_darbouxOneDomain 1 0) (n + 1), smul_smul,
    partialY_coordX_pow _ (isOpen_darbouxOneDomain 1 0) (n + 3), map_zero,
    add_zero, mul_smul_comm, pow_succ', ← mul_assoc, phi1_mul_coordX, one_mul]
  exact congrArg (· • _) (by push_cast; ring)

private lemma laplacian_y2x (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    laplacian U hU (coordY U ^ 2 * coordX U) = (2 : ℝ) • coordX U := by
  have hx1 : partialX U hU (coordY U ^ 2 * coordX U) = coordY U ^ 2 := by
    rw [partialX_mul, partialX_coordY_pow U hU 2, partialX_coordX hU, zero_mul, mul_one, zero_add]
  have hy1 : partialY U hU (coordY U ^ 2 * coordX U) = (2 : ℝ) • (coordY U * coordX U) := by
    rw [partialY_mul, partialY_coordY_pow U hU 1, partialY_coordX hU, mul_zero, add_zero, pow_one,
      smul_mul_assoc, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]
  rw [laplacian_def, LinearMap.add_apply, pow_two (partialX U hU), pow_two (partialY U hU),
    mul_apply_eq_comp, mul_apply_eq_comp, hx1, partialX_coordY_pow U hU 2, zero_add, hy1, map_smul,
    partialY_mul, partialY_coordY hU, partialY_coordX hU, one_mul, mul_zero, add_zero]

private lemma eval_smul_one_ne_zero (c : ℝ) (hc : c ≠ 0) :
    c • (1 : SmoothSection (darbouxOneDomain 1 0)) ≠ 0 := fun h ↦ by
  rw [← map_one (algebraMap ℝ (SmoothSection (darbouxOneDomain 1 0))), mk_const, mk_smul,
    zero_eq_mk] at h
  exact hc (by simpa using (mk_eq_mk_iff _ _).mp h (1, 0) pt10_mem)

/-- Counterexample showing literal `\eqref{eq:a}` (`[X₁, F] = +(α/2) H₁`) fails in the PDE. -/
theorem erratum_eqa_X₁_F :
    comm (pdeX₁ 1 0) (pdeF 1 0 0) ≠ (1 / 2 : ℝ) • ham1 1 0 0 := fun heq ↦ by
  rw [comm_pdeX₁_pdeF] at heq
  have h1 := congrArg (fun T : Module.End ℝ (SmoothSection (darbouxOneDomain 1 0)) ↦
    T (coordX (darbouxOneDomain 1 0) ^ 3)) heq
  simp only [LinearMap.smul_apply, ham1_coordX_pow (n := 0), pow_zero, smul_smul] at h1
  have h6 : (-6 : ℝ) • (1 : SmoothSection (darbouxOneDomain 1 0)) = 0 := by
    have hsub := sub_eq_zero.mpr h1; rw [← sub_smul] at hsub
    exact (congrArg (· • _) (by norm_num)).trans hsub
  exact eval_smul_one_ne_zero (-6) (by norm_num) h6

/-- Counterexample showing literal `\eqref{eq:a}` (`[X₂, F] = -2 X₁³ + ...`) fails. -/
theorem erratum_eqa_X₂_F :
    comm (pdeX₂ 1 0 0) (pdeF 1 0 0) ≠
      (-2 : ℝ) • pdeX₁ 1 0 ^ 3 + (0 : ℝ) • (ham1 1 0 0 * pdeX₁ 1 0) - (0 : ℝ) • pdeX₁ 1 0 := by
  intro heq; rw [comm_pdeX₂_pdeF] at heq; simp only [zero_smul, sub_zero, add_zero] at heq
  have h1 := congrArg (fun T : Module.End ℝ (SmoothSection (darbouxOneDomain 1 0)) ↦
    T (coordY (darbouxOneDomain 1 0) ^ 3)) heq
  have hy3 : (pdeX₁ 1 0 ^ 3) (coordY (darbouxOneDomain 1 0) ^ 3) = (6 : ℝ) • 1 := by
    have h3 : partialY (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)
        (coordY (darbouxOneDomain 1 0) ^ 3) = (3 : ℝ) • coordY (darbouxOneDomain 1 0) ^ 2 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, partialY_coordY_pow, Nat.cast_ofNat,
        show (2 : ℝ) + 1 = 3 by norm_num]
    have h2 : partialY (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)
        (coordY (darbouxOneDomain 1 0) ^ 2) = (2 : ℝ) • coordY (darbouxOneDomain 1 0) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, partialY_coordY_pow, Nat.cast_one, pow_one,
        show (1 : ℝ) + 1 = 2 by norm_num]
    rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp, pdeX₁_def, h3, map_smul, h2,
      map_smul, map_smul, partialY_coordY, smul_smul]
    exact congrArg (· • _) (by norm_num)
  simp only [LinearMap.smul_apply, hy3, smul_smul] at h1
  have h24 : (24 : ℝ) • (1 : SmoothSection (darbouxOneDomain 1 0)) = 0 := by
    have hsub := sub_eq_zero.mpr h1; rw [← sub_smul] at hsub
    exact (congrArg (· • _) (by norm_num)).trans hsub
  exact eval_smul_one_ne_zero 24 (by norm_num) h24

/-- Counterexample showing literal `\eqref{eq:c1}` (`paperEqC1PDE 1 0 0`) is nonzero on
`coordX (darbouxOneDomain 1 0) ^ 4`. -/
theorem erratum_eqc1_PDE : paperEqC1PDE 1 0 0 ≠ 0 := by
  intro heq
  have hrel := pde_functional_relation 1 0 0
  have hpaper : paperEqC1PDE 1 0 0 = -(2 : ℝ) • (ham1 1 0 0 * pdeX₂ 1 0 0) := by
    rw [paperEqC1PDE_def]
    have hsub : pdeF 1 0 0 ^ 2 + pdeX₁ 1 0 ^ 4 + (0 : ℝ) • pdeX₁ 1 0 ^ 2 -
        (0 : ℝ) • (ham1 1 0 0 * pdeX₁ 1 0 ^ 2) = -(1 : ℝ) • (ham1 1 0 0 * pdeX₂ 1 0 0) := by
      have h0 := eq_neg_of_add_eq_zero_left hrel
      simpa using h0
    rw [hsub]; module
  rw [hpaper] at heq
  have h1 := congrArg (fun T : Module.End ℝ (SmoothSection (darbouxOneDomain 1 0)) ↦
    T (coordX (darbouxOneDomain 1 0) ^ 4)) heq
  have hX2 : pdeX₂ 1 0 0 (coordX (darbouxOneDomain 1 0) ^ 4) =
      (2 : ℝ) • coordX (darbouxOneDomain 1 0) ^ 3 -
        (3 : ℝ) • (coordY (darbouxOneDomain 1 0) ^ 2 * coordX (darbouxOneDomain 1 0)) := by
    let U := darbouxOneDomain 1 0; let hU := isOpen_darbouxOneDomain 1 0
    have hdy4 : partialY U hU (coordX U ^ 4) = 0 := partialY_coordX_pow U hU 4
    have hdx4 : partialX U hU (coordX U ^ 4) = (4 : ℝ) • coordX U ^ 3 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, partialX_coordX_pow, Nat.cast_ofNat,
        show (3 : ℝ) + 1 = 4 by norm_num]
    have hH4 : ham1 1 0 0 (coordX U ^ 4) = (12 : ℝ) • coordX U := by
      have h := ham1_coordX_pow (n := 1)
      rw [show (1 : ℕ) + 3 = 4 by rfl, Nat.cast_one, pow_one,
        show ((1 : ℝ) + 3) * ((1 : ℝ) + 2) = 12 by norm_num] at h
      exact h
    have hA : (mulOp (coordY U) * partialX U hU * partialY U hU) (coordX U ^ 4) = 0 := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hdy4, map_zero, mulOp_apply, mul_zero]
    have hB : (mulOp (coordX U) * partialY U hU ^ 2) (coordX U ^ 4) = 0 := by
      rw [sq, mul_apply_eq_comp, mul_apply_eq_comp, hdy4, map_zero, mulOp_apply, mul_zero]
    rw [pdeX₂_def]; dsimp only
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, hA, hB, sub_zero, zero_add,
      LinearMap.smul_apply, LinearMap.smul_apply, hdx4, mul_apply_eq_comp, hH4, mulOp_apply,
      mul_smul_comm, smul_smul, smul_smul]
    congr 1
    · exact congrArg (· • _) (by norm_num)
    · exact congrArg (· • _) (by norm_num)
  have hH : ham1 1 0 0 (pdeX₂ 1 0 0 (coordX (darbouxOneDomain 1 0) ^ 4)) =
      (6 : ℝ) • (1 : SmoothSection (darbouxOneDomain 1 0)) := by
    rw [hX2, map_sub, map_smul, map_smul,
      show (3 : ℕ) = 0 + 3 by rfl, ham1_coordX_pow, pow_zero, Nat.cast_zero,
      ham1_zero_apply, laplacian_y2x, mul_smul_comm, phi1_mul_coordX, smul_smul, smul_smul]
    module
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, hH, smul_smul, LinearMap.zero_apply] at h1
  have h12 : (-12 : ℝ) • (1 : SmoothSection (darbouxOneDomain 1 0)) = 0 :=
    (congrArg (· • _) (by norm_num)).trans h1
  exact eval_smul_one_ne_zero (-12) (by norm_num) h12

private lemma ham1_yx4 :
    ham1 1 0 0 (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4) =
      (12 : ℝ) • (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0)) := by
  have hx1 : partialX (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)
      (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4) =
      (4 : ℝ) • (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 3) := by
    rw [partialX_mul, partialX_coordY, zero_mul, zero_add, show (4 : ℕ) = 3 + 1 by rfl,
      partialX_coordX_pow _ (isOpen_darbouxOneDomain 1 0) 3, mul_smul_comm]
    congr 1; norm_num
  have hx2 : partialX (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)
      (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 3) =
      (3 : ℝ) • (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 2) := by
    rw [partialX_mul, partialX_coordY, zero_mul, zero_add, show (3 : ℕ) = 2 + 1 by rfl,
      partialX_coordX_pow _ (isOpen_darbouxOneDomain 1 0) 2, mul_smul_comm]
    congr 1; norm_num
  have hyx4 : partialY (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)
      (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4) =
      coordX (darbouxOneDomain 1 0) ^ 4 := by
    rw [partialY_mul, partialY_coordY, one_mul,
      partialY_coordX_pow _ (isOpen_darbouxOneDomain 1 0) 4, mul_zero, add_zero]
  have hy2 : partialY (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)
      (partialY (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)
        (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4)) = 0 := by
    rw [hyx4, partialY_coordX_pow _ (isOpen_darbouxOneDomain 1 0) 4]
  have hprod : darbouxOnePhi1 1 0 * (coordY (darbouxOneDomain 1 0) *
      coordX (darbouxOneDomain 1 0) ^ 2) =
      coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) := by
    rw [sq, ← mul_assoc (coordY _), mul_left_comm (darbouxOnePhi1 1 0),
      phi1_mul_coordX, mul_one]
  rw [ham1_zero_apply, laplacian_def, LinearMap.add_apply,
    pow_two (partialX (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)),
    pow_two (partialY (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0)),
    mul_apply_eq_comp, mul_apply_eq_comp, hx1, LinearMap.map_smul, hx2, hy2, add_zero,
    smul_smul, mul_smul_comm, hprod]
  exact congrArg (· • _) (by norm_num)

/-- Counterexample showing literal Casimir `paperK₁ 1 0 0` from line 260 of `arXiv:2302.11945v2`
fails to commute with `pdeX₁ 1 0` on `coordY _ * coordX _ ^ 4`. -/
theorem erratum_paperK₁_not_commute : comm (pdeX₁ 1 0) (paperK₁ 1 0 0) ≠ 0 := by
  have hK1 : paperK₁ 1 0 0 =
      -(2 : ℝ) • (ham1 1 0 0 * pdeX₂ 1 0 0) - (2 : ℝ) • pdeX₁ 1 0 ^ 4 := by
    have hrel := pde_functional_relation 1 0 0
    simp only [zero_smul, add_zero, sub_zero, one_smul] at hrel
    have hF2 : pdeF 1 0 0 ^ 2 = -(ham1 1 0 0 * pdeX₂ 1 0 0) - pdeX₁ 1 0 ^ 4 :=
      eq_of_sub_eq_zero (by rw [← hrel]; abel)
    rw [paperK₁_def, hF2]
    simp only [zero_smul, sub_zero, zero_mul, one_smul, two_smul, neg_smul]; abel
  have hcomm_eq : comm (pdeX₁ 1 0) (paperK₁ 1 0 0) =
      -(2 : ℝ) • (ham1 1 0 0 * pdeF 1 0 0) := by
    have h14 : comm (pdeX₁ 1 0) (pdeX₁ 1 0 ^ 4) = 0 :=
      (comm_eq_zero_iff_commute _ _).mpr (Commute.self_pow _ 4)
    have hHX2 : comm (pdeX₁ 1 0) (ham1 1 0 0 * pdeX₂ 1 0 0) =
        ham1 1 0 0 * pdeF 1 0 0 := by
      rw [comm_mul_right, comm_antisymm (pdeX₁ 1 0) (ham1 1 0 0), ham1_comm_pdeX₁, neg_zero,
        zero_mul, zero_add, ← pdeF_def]
    rw [hK1, comm_sub_right, comm_smul_right, comm_smul_right, hHX2, h14, smul_zero, sub_zero]
  intro hzero
  have hev := congrArg (· (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4))
    hzero
  rw [hcomm_eq, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.zero_apply] at hev
  have hyx4 : pdeX₁ 1 0 (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4) =
      coordX (darbouxOneDomain 1 0) ^ 4 := by
    rw [pdeX₁_def, partialY_mul, partialY_coordY, one_mul,
      partialY_coordX_pow _ (isOpen_darbouxOneDomain 1 0) 4, mul_zero, add_zero]
  have hdxdy : (partialX (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0) *
        partialY (darbouxOneDomain 1 0) (isOpen_darbouxOneDomain 1 0))
      (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4) =
      (4 : ℝ) • coordX (darbouxOneDomain 1 0) ^ 3 := by
    rw [mul_apply_eq_comp, ← pdeX₁_def, hyx4, show (4 : ℕ) = 3 + 1 by rfl,
      partialX_coordX_pow _ (isOpen_darbouxOneDomain 1 0) 3]
    congr 1; norm_num
  have hF_yx4 : pdeF 1 0 0
      (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4) =
      (4 : ℝ) • coordX (darbouxOneDomain 1 0) ^ 3 -
        (6 : ℝ) • (coordY (darbouxOneDomain 1 0) ^ 2 * coordX (darbouxOneDomain 1 0)) := by
    rw [pdeF_eq, LinearMap.sub_apply, hdxdy, LinearMap.smul_apply, mul_apply_eq_comp, ham1_yx4,
      mulOp_apply, mul_smul_comm, ← mul_assoc, ← sq, smul_smul]
    congr 1; exact congrArg (· • _) (by norm_num)
  have hHF_yx4 : ham1 1 0 0 (pdeF 1 0 0
      (coordY (darbouxOneDomain 1 0) * coordX (darbouxOneDomain 1 0) ^ 4)) =
      (12 : ℝ) • (1 : SmoothSection (darbouxOneDomain 1 0)) := by
    have h3 : ham1 1 0 0 (coordX (darbouxOneDomain 1 0) ^ 3) =
        (6 : ℝ) • (1 : SmoothSection (darbouxOneDomain 1 0)) := by
      rw [show (3 : ℕ) = 0 + 3 by rfl, ham1_coordX_pow, pow_zero, Nat.cast_zero]
      exact congrArg (· • _) (by norm_num)
    have h2 : ham1 1 0 0 (coordY (darbouxOneDomain 1 0) ^ 2 * coordX (darbouxOneDomain 1 0)) =
        (2 : ℝ) • (1 : SmoothSection (darbouxOneDomain 1 0)) := by
      rw [ham1_zero_apply, laplacian_y2x, mul_smul_comm, phi1_mul_coordX]
    rw [hF_yx4, LinearMap.map_sub, LinearMap.map_smul, LinearMap.map_smul, h3, h2,
      smul_smul, smul_smul, ← sub_smul]
    exact congrArg (· • _) (by norm_num)
  rw [hHF_yx4, smul_smul] at hev
  exact eval_smul_one_ne_zero (-24) (by norm_num)
    ((congrArg (· • _) (by norm_num)).trans hev)

end PDERealization
end Papers.arxiv_2302_11945.DarbouxOne
