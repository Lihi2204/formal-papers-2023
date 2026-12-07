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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2302_11945.Commutator

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Associative Verification for $D_{\mathrm{IV}}$ Differential Operators

Purely algebraic associative-ring lemmas supporting
`Papers.arxiv_2302_11945.DarbouxFourPDE`: verifies `[H₄, X₂^±] = 0`, `[dy, X₂^±] = ± X₂^±`,
the normal-form factorizations of `X₂^+ * X₂^-` and `X₂^- * X₂^+`, the third commutator
`[X₂^+, -X₂^-]`, and the $D_{\mathrm{IV}}$ Casimir identity in any `[Ring R] [Algebra ℝ R]`.
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxFour.PDEAlgebra

section AbstractAlgebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Abstract algebra commutation `[mphi * (dx^2 + dy^2) + c₄ • mD, dy] = 0`. -/
theorem abs_ham4_comm_dy {dx dy mphi mD : R} (c₄ : ℝ)
    (hxy : dx * dy = dy * dx) (hphi_dy : comm mphi dy = 0) (hD_dy : comm mD dy = 0) :
    let lap := dx ^ 2 + dy ^ 2
    comm (mphi * lap + c₄ • mD) dy = 0 := by
  intro lap
  have hdxdy : comm dx dy = 0 := (comm_eq_zero_iff_commute _ _).mpr hxy
  have hlap_dy : comm lap dy = 0 := by
    rw [show lap = dx ^ 2 + dy ^ 2 from rfl, comm_add_left, sq, sq, comm_mul_left, hdxdy,
      comm_mul_left, comm_self]
    simp only [mul_zero, zero_mul, add_zero]
  rw [comm_add_left, comm_mul_left, comm_smul_left, hlap_dy, hphi_dy, hD_dy]
  simp only [mul_zero, zero_mul, add_zero, smul_zero]

/-- Abstract algebra commutation `[mphi * (dx^2 + dy^2) + c₄ • mD, dx]`. -/
theorem abs_ham4_comm_dx {dx dy mphi mD mdphi mdD : R} (c₄ : ℝ)
    (hxy : dx * dy = dy * dx) (hphi_dx : comm mphi dx = -mdphi) (hD_dx : comm mD dx = -mdD) :
    let lap := dx ^ 2 + dy ^ 2
    comm (mphi * lap + c₄ • mD) dx = -mdphi * lap - c₄ • mdD := by
  intro lap
  have hdyx : comm dy dx = 0 := (comm_eq_zero_iff_commute _ _).mpr hxy.symm
  have hlap_dx : comm lap dx = 0 := by
    rw [show lap = dx ^ 2 + dy ^ 2 from rfl, comm_add_left, sq, sq, comm_mul_left, comm_self,
      comm_mul_left, hdyx]
    simp only [mul_zero, zero_mul, add_zero]
  rw [comm_add_left, comm_mul_left, comm_smul_left, hlap_dx, mul_zero, zero_add, hphi_dx, hD_dx,
    smul_neg, ← sub_eq_add_neg]

/-- Abstract algebra commutation `[mphi * (dx^2 + dy^2) + c₄ • mD, mE]`. -/
theorem abs_ham4_comm_mE {dx dy mphi mD mE : R} (c₄ σ : ℝ) (hσ : σ ^ 2 = 1)
    (hphiE : comm mphi mE = 0) (hDE : comm mD mE = 0)
    (hdxE : comm dx mE = 0) (hdyE : comm dy mE = σ • mE) :
    let lap := dx ^ 2 + dy ^ 2
    let H := mphi * lap + c₄ • mD
    comm H mE = σ • (mE * mphi * ((2 : ℝ) • dy + σ • (1 : R))) := by
  intro lap H
  have hσ2 : σ * σ = 1 := by simpa [sq] using hσ
  have hm_pe : mphi * mE = mE * mphi := (comm_eq_zero_iff_commute _ _).mp hphiE
  have hdx2E : comm (dx ^ 2) mE = 0 := by
    rw [sq, comm_mul_left, hdxE, mul_zero, zero_mul, add_zero]
  have hdy2E : comm (dy ^ 2) mE = (2 * σ) • (mE * dy) + mE := by
    have hdy_smE : comm dy (σ • mE) = mE := by
      rw [comm_smul_right, hdyE, smul_smul, hσ2, one_smul]
    have h1 : dy * (σ • mE) = σ • mE * dy + mE := by
      rw [comm_def] at hdy_smE
      rw [eq_add_of_sub_eq hdy_smE, add_comm]
    rw [sq, comm_mul_left, hdyE, h1, smul_mul_assoc, two_mul, add_smul]
    abel
  have hlapE : comm lap mE = σ • (mE * ((2 : ℝ) • dy + σ • (1 : R))) := by
    rw [show lap = dx ^ 2 + dy ^ 2 from rfl, comm_add_left, hdx2E, hdy2E, zero_add, mul_add,
      mul_smul_comm, mul_smul_comm, mul_one, smul_add, smul_smul, smul_smul, hσ2, one_smul,
      mul_comm σ 2]
  rw [show H = mphi * lap + c₄ • mD from rfl, comm_add_left, comm_mul_left, comm_smul_left,
    hphiE, hDE, zero_mul, add_zero, smul_zero, add_zero, hlapE, mul_smul_comm, ← mul_assoc mphi mE,
    hm_pe, mul_assoc]

/-- Abstract algebra verification of `[H₄, X₂] = 0` for both `σ = ±1` branches. -/
theorem abs_ham4_comm_pdeX₂ {dx dy mphi mD mS mC mE mphiS mphiC mphi2 mphiD : R}
    (α c₄ σ : ℝ) (hσ : σ ^ 2 = 1) (hxy : dx * dy = dy * dx)
    (hphi_dy : comm mphi dy = 0) (hD_dy : comm mD dy = 0)
    (hS_dy : comm mS dy = 0) (hC_dy : comm mC dy = 0)
    (hphi_C : comm mphi mC = 0) (hphi_S : comm mphi mS = 0) (hphi_E : comm mphi mE = 0)
    (hD_C : comm mD mC = 0) (hD_S : comm mD mS = 0) (hD_E : comm mD mE = 0)
    (hdx_S : comm dx mS = mC) (hdx_C : comm dx mC = -mS) (hdx_E : comm dx mE = 0)
    (hdy_E : comm dy mE = σ • mE)
    (hphi_dx_S : mphi * mS = mphiS) (hphi_dx_C : mphi * mC = mphiC)
    (hphi_sq : mphi * mphi = mphi2) (hphi_D : mphi * mD = mphiD)
    (hSphi_comm : mS * comm dx mphi = (2 : ℝ) • mphiC - (2 * α) • mphi2)
    (hSD_comm : mS * comm dx mD = (-2 * α) • mphiD) :
    let lap := dx ^ 2 + dy ^ 2
    let H := mphi * lap + c₄ • mD
    let X₂ := (1 / 2 : ℝ) • (mE *
        (mC * ((2 : ℝ) • dy ^ 2 + σ • dy) +
          σ • (mS * ((2 : ℝ) • (dx * dy) + σ • dx)) - (2 * α) • (mphi * lap))) -
      (α * c₄) • (mE * mD)
    comm H X₂ = 0 := by
  intro lap H X₂
  have hσ2 : σ * σ = 1 := by simpa [sq] using hσ
  have hcomm_y : Commute H ((2 : ℝ) • dy + σ • (1 : R)) :=
    (((comm_eq_zero_iff_commute _ _).mp
      (abs_ham4_comm_dy c₄ hxy hphi_dy hD_dy)).smul_right 2).add_right
      ((Commute.one_right H).smul_right σ)
  have hcomm_y0 : comm H ((2 : ℝ) • dy + σ • (1 : R)) = 0 :=
    (comm_eq_zero_iff_commute _ _).mpr hcomm_y
  have hHE : comm H mE = σ • (mE * mphi * ((2 : ℝ) • dy + σ • (1 : R))) :=
    abs_ham4_comm_mE c₄ σ hσ hphi_E hD_E hdx_E hdy_E
  have h12 : ((2 : ℝ) • dy + σ • (1 : R)) * (mC * dy + σ • (mS * dx)) =
      mC * ((2 : ℝ) • dy ^ 2 + σ • dy) + σ • (mS * ((2 : ℝ) • (dx * dy) + σ • dx)) := by
    have hc : ((2 : ℝ) • dy + σ • (1 : R)) * mC = mC * ((2 : ℝ) • dy + σ • (1 : R)) := by
      refine (comm_eq_zero_iff_commute _ _).mp ?_
      rw [comm_add_left, comm_smul_left, comm_smul_left, comm_one_left,
        comm_antisymm dy mC, hC_dy, neg_zero, smul_zero, smul_zero, add_zero]
    have hs : ((2 : ℝ) • dy + σ • (1 : R)) * mS = mS * ((2 : ℝ) • dy + σ • (1 : R)) := by
      refine (comm_eq_zero_iff_commute _ _).mp ?_
      rw [comm_add_left, comm_smul_left, comm_smul_left, comm_one_left,
        comm_antisymm dy mS, hS_dy, neg_zero, smul_zero, smul_zero, add_zero]
    have hy1 : ((2 : ℝ) • dy + σ • (1 : R)) * dy = (2 : ℝ) • dy ^ 2 + σ • dy := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← sq]
    have hx1 : ((2 : ℝ) • dy + σ • (1 : R)) * dx = (2 : ℝ) • (dx * dy) + σ • dx := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← hxy]
    calc ((2 : ℝ) • dy + σ • (1 : R)) * (mC * dy + σ • (mS * dx))
        = (((2 : ℝ) • dy + σ • (1 : R)) * mC) * dy +
            σ • ((((2 : ℝ) • dy + σ • (1 : R)) * mS) * dx) := by
          rw [mul_add, mul_smul_comm, mul_assoc, mul_assoc]
      _ = (mC * ((2 : ℝ) • dy + σ • (1 : R))) * dy +
            σ • ((mS * ((2 : ℝ) • dy + σ • (1 : R))) * dx) := by rw [hc, hs]
      _ = mC * ((2 : ℝ) • dy ^ 2 + σ • dy) +
            σ • (mS * ((2 : ℝ) • (dx * dy) + σ • dx)) := by
          rw [mul_assoc mC, mul_assoc mS, hy1, hx1]
  have hX₂_fac : X₂ =
      (1 / 2 : ℝ) • (mE * (mC * dy + σ • (mS * dx)) * ((2 : ℝ) • dy + σ • (1 : R))) -
        α • (mE * H) := by
    have hy1 : dy * ((2 : ℝ) • dy + σ • (1 : R)) = (2 : ℝ) • dy ^ 2 + σ • dy := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← sq]
    have hx1 : dx * ((2 : ℝ) • dy + σ • (1 : R)) = (2 : ℝ) • (dx * dy) + σ • dx := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    have hE_prod : mE * (mC * dy + σ • (mS * dx)) * ((2 : ℝ) • dy + σ • (1 : R)) =
        mE * (mC * ((2 : ℝ) • dy ^ 2 + σ • dy) + σ • (mS * ((2 : ℝ) • (dx * dy) + σ • dx))) := by
      rw [mul_assoc mE, add_mul, mul_assoc mC, smul_mul_assoc, mul_assoc mS, hy1, hx1]
    have hEH : α • (mE * H) =
        (1 / 2 : ℝ) • (mE * ((2 * α) • (mphi * lap))) + (α * c₄) • (mE * mD) := by
      rw [show H = mphi * lap + c₄ • mD from rfl, mul_add, smul_add, mul_smul_comm,
        mul_smul_comm (2 * α) mE, smul_smul, smul_smul,
        show (1 / 2 : ℝ) * (2 * α) = α by ring]
    dsimp only [X₂]
    rw [hE_prod, hEH, mul_sub, mul_smul_comm (2 * α) mE, smul_sub]
    abel
  have hHC : comm H mC = -((2 : ℝ) • (mphiS * dx) + mphiC) := by
    have hdx2C : comm (dx ^ 2) mC = -((2 : ℝ) • (mS * dx)) - mC := by
      have h1 : dx * mS = mS * dx + mC := by rw [← hdx_S, comm_def]; abel
      rw [sq, comm_mul_left, hdx_C, mul_neg, neg_mul, h1, two_smul]
      abel
    have hdy2C : comm (dy ^ 2) mC = 0 := by
      rw [sq, comm_mul_left, comm_antisymm dy mC, hC_dy, neg_zero, mul_zero, zero_mul, add_zero]
    rw [show H = mphi * lap + c₄ • mD from rfl, comm_add_left, comm_mul_left, comm_smul_left,
      hphi_C, hD_C, zero_mul, add_zero, smul_zero, add_zero,
      show lap = dx ^ 2 + dy ^ 2 from rfl, comm_add_left, hdx2C, hdy2C, add_zero, mul_sub,
      mul_neg, mul_smul_comm, ← mul_assoc, hphi_dx_S, hphi_dx_C]
    abel
  have hHS : comm H mS = (2 : ℝ) • (mphiC * dx) - mphiS := by
    have hdx2S : comm (dx ^ 2) mS = (2 : ℝ) • (mC * dx) - mS := by
      have h1 : dx * mC = mC * dx - mS := by rw [sub_eq_add_neg, ← hdx_C, comm_def]; abel
      rw [sq, comm_mul_left, hdx_S, h1, two_smul]
      abel
    have hdy2S : comm (dy ^ 2) mS = 0 := by
      rw [sq, comm_mul_left, comm_antisymm dy mS, hS_dy, neg_zero, mul_zero, zero_mul, add_zero]
    rw [show H = mphi * lap + c₄ • mD from rfl, comm_add_left, comm_mul_left, comm_smul_left,
      hphi_S, hD_S, zero_mul, add_zero, smul_zero, add_zero,
      show lap = dx ^ 2 + dy ^ 2 from rfl, comm_add_left, hdx2S, hdy2S, add_zero, mul_sub,
      mul_smul_comm, ← mul_assoc, hphi_dx_C, hphi_dx_S]
  have hH_CS : comm H (mC * dy + σ • (mS * dx)) =
      -((2 : ℝ) • (mphiS * (dx * dy))) - mphiC * dy + (2 * σ) • (mphiC * dx ^ 2) -
        σ • (mphiS * dx) - σ • (((2 : ℝ) • mphiC - (2 * α) • mphi2) * lap) -
        (σ * c₄) • ((-2 * α) • mphiD) := by
    have hcy : comm H (mC * dy) = -((2 : ℝ) • (mphiS * (dx * dy))) - mphiC * dy := by
      rw [comm_mul_right, abs_ham4_comm_dy c₄ hxy hphi_dy hD_dy, mul_zero, add_zero, hHC, neg_mul,
        add_mul, smul_mul_assoc, mul_assoc]
      abel
    have hHdx : comm H dx = -comm dx mphi * lap - c₄ • comm dx mD :=
      abs_ham4_comm_dx c₄ hxy (comm_antisymm _ _) (comm_antisymm _ _)
    have hsx : comm H (mS * dx) =
        (2 : ℝ) • (mphiC * dx ^ 2) - mphiS * dx -
          ((2 : ℝ) • mphiC - (2 * α) • mphi2) * lap - c₄ • ((-2 * α) • mphiD) := by
      rw [comm_mul_right, hHS, hHdx, sub_mul, smul_mul_assoc, mul_assoc mphiC dx dx, ← sq,
        mul_sub, neg_mul (comm dx mphi) lap, mul_neg, mul_smul_comm, ← mul_assoc mS, hSD_comm,
        hSphi_comm]
      abel
    rw [comm_add_right, comm_smul_right, hcy, hsx]
    simp only [smul_sub, smul_smul, mul_comm σ 2, mul_assoc]
    abel
  have hcore : (1 / 2 : ℝ) • comm H (mE * (mC * dy + σ • (mS * dx))) -
      (α * σ) • (mE * mphi * H) = 0 := by
    rw [comm_mul_right, hHE, smul_mul_assoc, mul_assoc, mul_assoc, h12, hH_CS]
    have hLHS1 :
        σ • (mE * (mphi * (mC * ((2 : ℝ) • dy ^ 2 + σ • dy) +
            σ • (mS * ((2 : ℝ) • (dx * dy) + σ • dx))))) =
          (2 * σ) • (mE * mphiC * dy ^ 2) + mE * mphiC * dy +
            (2 : ℝ) • (mE * mphiS * (dx * dy)) + σ • (mE * mphiS * dx) := by
      simp only [mul_add, mul_smul_comm, ← mul_assoc mphi, hphi_dx_C, hphi_dx_S, smul_add,
        smul_smul, ← mul_assoc]
      rw [hσ2, one_smul, mul_comm σ 2, one_mul, one_mul]
      abel
    have hLHS2 :
        mE * (-((2 : ℝ) • (mphiS * (dx * dy))) - mphiC * dy + (2 * σ) • (mphiC * dx ^ 2) -
            σ • (mphiS * dx) - σ • (((2 : ℝ) • mphiC - (2 * α) • mphi2) * lap) -
            (σ * c₄) • ((-2 * α) • mphiD)) =
          -((2 : ℝ) • (mE * mphiS * (dx * dy))) - mE * mphiC * dy +
            (2 * σ) • (mE * mphiC * dx ^ 2) - σ • (mE * mphiS * dx) -
            (2 * σ) • (mE * mphiC * dx ^ 2) - (2 * σ) • (mE * mphiC * dy ^ 2) +
            (2 * α * σ) • (mE * mphi2 * lap) + (2 * α * σ * c₄) • (mE * mphiD) := by
      have hterm1 : mE * (σ • (((2 : ℝ) • mphiC - (2 * α) • mphi2) * lap)) =
          (2 * σ) • (mE * mphiC * dx ^ 2) + (2 * σ) • (mE * mphiC * dy ^ 2) -
            (2 * α * σ) • (mE * mphi2 * lap) := by
        have hlap_mC : mE * (mphiC * lap) = mE * mphiC * dx ^ 2 + mE * mphiC * dy ^ 2 := by
          rw [show lap = dx ^ 2 + dy ^ 2 from rfl, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_sub, mul_smul_comm,
          mul_smul_comm, smul_sub, smul_smul, smul_smul, mul_comm σ 2, mul_comm σ (2 * α),
          hlap_mC, ← mul_assoc mE mphi2 lap, smul_add]
      have hterm2 : mE * ((σ * c₄) • ((-2 * α) • mphiD)) =
          -((2 * α * σ * c₄) • (mE * mphiD)) := by
        rw [mul_smul_comm, mul_smul_comm, smul_smul,
          show (σ * c₄) * (-2 * α) = -(2 * α * σ * c₄) by ring, neg_smul]
      rw [mul_sub, mul_sub, mul_sub, mul_add, mul_sub, mul_neg, mul_smul_comm, mul_smul_comm,
        mul_smul_comm, hterm1, hterm2, ← mul_assoc mE mphiS (dx * dy), ← mul_assoc mE mphiC dy,
        ← mul_assoc mE mphiC (dx ^ 2), ← mul_assoc mE mphiS dx]
      abel
    have hRHS : (2 * α * σ) • (mE * mphi * H) =
        (2 * α * σ) • (mE * mphi2 * lap) + (2 * α * σ * c₄) • (mE * mphiD) := by
      rw [show H = mphi * lap + c₄ • mD from rfl, mul_add, mul_smul_comm, smul_add, smul_smul,
        mul_assoc mE mphi mD, hphi_D, ← mul_assoc (mE * mphi) mphi lap, mul_assoc mE mphi mphi,
        hphi_sq]
    have hT : σ • (mE * (mphi * (mC * ((2 : ℝ) • dy ^ 2 + σ • dy) +
            σ • (mS * ((2 : ℝ) • (dx * dy) + σ • dx))))) +
          mE * (-((2 : ℝ) • (mphiS * (dx * dy))) - mphiC * dy + (2 * σ) • (mphiC * dx ^ 2) -
            σ • (mphiS * dx) - σ • (((2 : ℝ) • mphiC - (2 * α) • mphi2) * lap) -
            (σ * c₄) • ((-2 * α) • mphiD)) = (2 * α * σ) • (mE * mphi * H) := by
      rw [hLHS1, hLHS2, hRHS]; abel
    rw [hT, smul_smul, show (1 / 2 : ℝ) * (2 * α * σ) = α * σ by ring, sub_self]
  rw [hX₂_fac, comm_sub_right, comm_smul_right, comm_smul_right, comm_mul_right, hcomm_y0,
    mul_zero, add_zero, comm_mul_right H mE H, comm_self, mul_zero, add_zero, hHE,
    smul_mul_assoc σ, smul_smul,
    show mE * mphi * ((2 : ℝ) • dy + σ • (1 : R)) * H =
      (mE * mphi * H) * ((2 : ℝ) • dy + σ • (1 : R)) by
      rw [mul_assoc, mul_assoc, ← hcomm_y.eq, ← mul_assoc, ← mul_assoc],
    ← smul_mul_assoc (1 / 2 : ℝ) _ ((2 : ℝ) • dy + σ • (1 : R)),
    ← smul_mul_assoc (α * σ) (mE * mphi * H) ((2 : ℝ) • dy + σ • (1 : R)),
    ← sub_mul, hcore, zero_mul]

/-- Abstract algebra verification of `[dy, X₂] = σ • X₂`. -/
theorem abs_comm_dy_pdeX₂ {dx dy mphi mD mS mC mE : R} (α c₄ σ : ℝ)
    (hxy : dx * dy = dy * dx) (hphi_dy : comm mphi dy = 0) (hD_dy : comm mD dy = 0)
    (hS_dy : comm mS dy = 0) (hC_dy : comm mC dy = 0)
    (hdyE : comm dy mE = σ • mE) :
    let lap := dx ^ 2 + dy ^ 2
    let X₂ := (1 / 2 : ℝ) • (mE *
        (mC * ((2 : ℝ) • dy ^ 2 + σ • dy) +
          σ • (mS * ((2 : ℝ) • (dx * dy) + σ • dx)) - (2 * α) • (mphi * lap))) -
      (α * c₄) • (mE * mD)
    comm dy X₂ = σ • X₂ := by
  intro lap X₂
  have hdyx : comm dy dx = 0 := (comm_eq_zero_iff_commute _ _).mpr hxy.symm
  have hdy_lap : comm dy lap = 0 := by
    rw [show lap = dx ^ 2 + dy ^ 2 from rfl, comm_add_right, sq, sq, comm_mul_right, hdyx,
      comm_mul_right, comm_self]
    simp only [mul_zero, zero_mul, add_zero]
  have hdyC : comm dy mC = 0 := by rw [comm_antisymm, hC_dy, neg_zero]
  have hdyS : comm dy mS = 0 := by rw [comm_antisymm, hS_dy, neg_zero]
  have hdyP : comm dy mphi = 0 := by rw [comm_antisymm, hphi_dy, neg_zero]
  have hdyD : comm dy mD = 0 := by rw [comm_antisymm, hD_dy, neg_zero]
  have hdy2 : comm dy (dy ^ 2) = 0 := by
    rw [sq, comm_mul_right, comm_self, mul_zero, zero_mul, add_zero]
  have hW : comm dy (mC * ((2 : ℝ) • dy ^ 2 + σ • dy) +
      σ • (mS * ((2 : ℝ) • (dx * dy) + σ • dx)) - (2 * α) • (mphi * lap)) = 0 := by
    simp only [comm_sub_right, comm_add_right, comm_mul_right, comm_smul_right, hdyC, hdyS, hdyP,
      hdy_lap, hdy2, comm_self, hdyx, add_zero, zero_mul, mul_zero, smul_zero, sub_zero]
  dsimp only [X₂]
  rw [comm_sub_right, comm_smul_right, comm_smul_right, comm_mul_right, hW, mul_zero, add_zero,
    hdyE, comm_mul_right, hdyD, mul_zero, add_zero, hdyE, smul_mul_assoc, smul_mul_assoc,
    smul_comm (1 / 2 : ℝ) σ, smul_comm (α * c₄) σ, smul_sub]

/-- Abstract algebra normal-form products `X₂^+ * X₂^-` and `X₂^- * X₂^+`. -/
theorem abs_pdeX₂_products {dx dy mphi mD mS mC mEp mEm : R}
    (α β c₄ : ℝ) (hxy : dx * dy = dy * dx)
    (hphi_dy : comm mphi dy = 0) (hD_dy : comm mD dy = 0)
    (hS_dy : comm mS dy = 0) (hC_dy : comm mC dy = 0)
    (hmSC : mS * mC = mC * mS) (hmSD : mS * mD = mD * mS) (hmCD : mC * mD = mD * mC)
    (hmSphi : mS * mphi = mphi * mS) (hmCphi : mC * mphi = mphi * mC)
    (hdx_S : comm dx mS = mC) (hdx_C : comm dx mC = -mS)
    (hEpEm : mEp * mEm = 1) (hEmEp : mEm * mEp = 1)
    (hdx_Ep : comm dx mEp = 0) (hdx_Em : comm dx mEm = 0)
    (hdy_Ep : comm dy mEp = mEp) (hdy_Em : comm dy mEm = -mEm)
    (hEpC : mEp * mC = mC * mEp) (hEpS : mEp * mS = mS * mEp)
    (hEpD : mEp * mD = mD * mEp) (hEpPhi : mEp * mphi = mphi * mEp)
    (hEmC : mEm * mC = mC * mEm) (hEmS : mEm * mS = mS * mEm)
    (hEmD : mEm * mD = mD * mEm) (hEmPhi : mEm * mphi = mphi * mEm)
    (hSC_sq : mS ^ 2 + mC ^ 2 = 1) (hphi_eq : mphi = mS ^ 2 * mD)
    (hdenom_eq : (β • (1 : R) - (2 * α) • mC) * mD = 1)
    (hSphi_comm : mS * comm dx mphi = (2 : ℝ) • (mphi * mC) - (2 * α) • mphi ^ 2)
    (hSD_comm : mS * comm dx mD = (-2 * α) • (mphi * mD)) :
    let lap := dx ^ 2 + dy ^ 2
    let H := mphi * lap + c₄ • mD
    let X₂m := (1 / 2 : ℝ) • (mEm *
        (mC * ((2 : ℝ) • dy ^ 2 - dy) - mS * ((2 : ℝ) • (dx * dy) - dx) -
          (2 * α) • (mphi * lap))) -
      (α * c₄) • (mEm * mD)
    let X₂p := (1 / 2 : ℝ) • (mEp *
        (mC * ((2 : ℝ) • dy ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) + dx) -
          (2 * α) • (mphi * lap))) -
      (α * c₄) • (mEp * mD)
    X₂p * X₂m =
      (1 / 4 : ℝ) • ((dy ^ 2 - dy - β • H + c₄ • (1 : R)) * ((2 : ℝ) • dy - 1) ^ 2) +
        α ^ 2 • H ^ 2 ∧
      X₂m * X₂p =
      (1 / 4 : ℝ) • ((dy ^ 2 + dy - β • H + c₄ • (1 : R)) * ((2 : ℝ) • dy + 1) ^ 2) +
        α ^ 2 • H ^ 2 := by
  intro lap H X₂m X₂p
  let Kp : R := mC * dy + mS * dx
  let Km : R := mC * dy - mS * dx
  let ym : R := (2 : ℝ) • dy - 1
  let yp : R := (2 : ℝ) • dy + 1
  have hdyC : dy * mC = mC * dy :=
    sub_eq_zero.mp (by rw [← comm_def, comm_antisymm, hC_dy, neg_zero])
  have hdyS : dy * mS = mS * dy :=
    sub_eq_zero.mp (by rw [← comm_def, comm_antisymm, hS_dy, neg_zero])
  have hdyPhi : dy * mphi = mphi * dy :=
    sub_eq_zero.mp (by rw [← comm_def, comm_antisymm, hphi_dy, neg_zero])
  have hdyD : dy * mD = mD * dy :=
    sub_eq_zero.mp (by rw [← comm_def, comm_antisymm, hD_dy, neg_zero])
  have hdyH : dy * H = H * dy :=
    sub_eq_zero.mp (by
      rw [← comm_def, comm_antisymm, abs_ham4_comm_dy c₄ hxy hphi_dy hD_dy, neg_zero])
  have hdxEp : dx * mEp = mEp * dx := by rw [comm_def] at hdx_Ep; exact sub_eq_zero.mp hdx_Ep
  have hdxEm : dx * mEm = mEm * dx := by rw [comm_def] at hdx_Em; exact sub_eq_zero.mp hdx_Em
  have hdyEp : dy * mEp = mEp * (dy + 1) := by
    rw [comm_def] at hdy_Ep; rw [mul_add, mul_one, eq_add_of_sub_eq hdy_Ep, add_comm]
  have hdyEm : dy * mEm = mEm * (dy - 1) := by
    rw [comm_def] at hdy_Em
    rw [mul_sub, mul_one, sub_eq_add_neg, ← hdy_Em]; abel
  have hyp_Em : yp * mEm = mEm * ym := by
    dsimp only [yp, ym]
    rw [add_mul, one_mul, smul_mul_assoc, hdyEm, mul_sub, mul_sub, mul_one, mul_smul_comm]
    module
  have hym_Ep : ym * mEp = mEp * yp := by
    dsimp only [ym, yp]
    rw [sub_mul, one_mul, smul_mul_assoc, hdyEp, mul_add, mul_add, mul_one, mul_smul_comm]
    module
  have hKp_Em : Kp * mEm = mEm * (Kp - mC) := by
    dsimp only [Kp]
    rw [add_mul, mul_assoc mC, hdyEm, ← mul_assoc mC, ← hEmC,
      mul_assoc mS, hdxEm, ← mul_assoc mS, ← hEmS]
    simp only [mul_sub, mul_add, mul_one, mul_assoc]; abel
  have hKm_Ep : Km * mEp = mEp * (Km + mC) := by
    dsimp only [Km]
    rw [sub_mul, mul_assoc mC, hdyEp, ← mul_assoc mC, ← hEpC,
      mul_assoc mS, hdxEp, ← mul_assoc mS, ← hEpS]
    simp only [mul_sub, mul_add, mul_one, mul_assoc]; abel
  have hHEm : H * mEm = mEm * (H - mphi * ym) := by
    have hc := abs_ham4_comm_mE (dx := dx) (dy := dy) (mphi := mphi) (mD := mD) (mE := mEm)
      c₄ (-1) (by norm_num) (by rw [comm_def, hEmPhi, sub_self])
      (by rw [comm_def, hEmD, sub_self]) hdx_Em (by rw [hdy_Em, neg_one_smul])
    dsimp only at hc
    rw [comm_def, neg_one_smul, neg_one_smul, ← sub_eq_add_neg] at hc
    change H * mEm - mEm * H = -(mEm * mphi * ym) at hc
    calc H * mEm = (H * mEm - mEm * H) + mEm * H := by abel
      _ = -(mEm * mphi * ym) + mEm * H := by rw [hc]
      _ = mEm * (H - mphi * ym) := by rw [neg_add_eq_sub, mul_assoc mEm mphi ym, ← mul_sub mEm]
  have hHEp : H * mEp = mEp * (H + mphi * yp) := by
    have hc := abs_ham4_comm_mE (dx := dx) (dy := dy) (mphi := mphi) (mD := mD) (mE := mEp)
      c₄ 1 (by norm_num) (by rw [comm_def, hEpPhi, sub_self])
      (by rw [comm_def, hEpD, sub_self]) hdx_Ep (by rw [hdy_Ep, one_smul])
    dsimp only at hc
    rw [comm_def, one_smul, one_smul] at hc
    change H * mEp - mEp * H = mEp * mphi * yp at hc
    calc H * mEp = (H * mEp - mEp * H) + mEp * H := by abel
      _ = mEp * mphi * yp + mEp * H := by rw [hc]
      _ = mEp * (H + mphi * yp) := by rw [add_comm, mul_assoc mEp mphi yp, ← mul_add mEp]
  have hKp_yp : Kp * yp = mC * ((2 : ℝ) • dy ^ 2 + dy) + mS * ((2 : ℝ) • (dx * dy) + dx) := by
    dsimp only [Kp, yp]
    simp only [add_mul, mul_add, mul_smul_comm, mul_one, mul_assoc, sq]; module
  have hKm_ym : Km * ym = mC * ((2 : ℝ) • dy ^ 2 - dy) - mS * ((2 : ℝ) • (dx * dy) - dx) := by
    dsimp only [Km, ym]
    simp only [sub_mul, mul_sub, mul_smul_comm, mul_one, mul_assoc, sq]; module
  let Qp : R := (1 / 2 : ℝ) • (Kp * yp) - α • H
  let Qm : R := (1 / 2 : ℝ) • (Km * ym) - α • H
  have hX₂p_fac : X₂p = mEp * Qp := by
    dsimp only [X₂p, Qp, H]
    rw [hKp_yp]
    simp only [mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub, smul_smul]
    module
  have hX₂m_fac : X₂m = mEm * Qm := by
    dsimp only [X₂m, Qm, H]
    rw [hKm_ym]
    simp only [mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub, smul_smul]
    module
  let Rp : R := (1 / 2 : ℝ) • ((Kp - mC + (2 * α) • mphi) * ym) - α • H
  let Rm : R := (1 / 2 : ℝ) • ((Km + mC - (2 * α) • mphi) * yp) - α • H
  have hX₂pm_fac : X₂p * X₂m = Rp * Qm := by
    rw [hX₂p_fac, hX₂m_fac, mul_assoc mEp Qp (mEm * Qm), ← mul_assoc Qp mEm Qm]
    have hQpm : Qp * mEm = mEm * Rp := by
      calc Qp * mEm
          = (1 / 2 : ℝ) • (Kp * (yp * mEm)) - α • (H * mEm) := by
            dsimp only [Qp]; rw [sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
        _ = (1 / 2 : ℝ) • (mEm * ((Kp - mC) * ym)) - α • (mEm * (H - mphi * ym)) := by
            rw [hyp_Em, ← mul_assoc Kp, hKp_Em, mul_assoc mEm, hHEm]
        _ = mEm * ((1 / 2 : ℝ) • ((Kp - mC) * ym) + α • (mphi * ym) - α • H) := by
            rw [← mul_smul_comm (1 / 2 : ℝ) mEm, mul_sub mEm H, smul_sub α,
              ← mul_smul_comm α mEm, ← mul_smul_comm α mEm, ← mul_sub mEm, ← mul_sub mEm]
            congr 1; abel
        _ = mEm * Rp := by
            dsimp only [Rp]
            rw [add_mul, smul_mul_assoc, smul_add (1 / 2 : ℝ), smul_smul,
              show (1 / 2 : ℝ) * (2 * α) = α by ring]
    rw [hQpm, ← mul_assoc mEp (mEm * Rp) Qm, ← mul_assoc mEp mEm Rp, hEpEm, one_mul]
  have hX₂mp_fac : X₂m * X₂p = Rm * Qp := by
    rw [hX₂p_fac, hX₂m_fac, mul_assoc mEm Qm (mEp * Qp), ← mul_assoc Qm mEp Qp]
    have hQmp : Qm * mEp = mEp * Rm := by
      calc Qm * mEp
          = (1 / 2 : ℝ) • (Km * (ym * mEp)) - α • (H * mEp) := by
            dsimp only [Qm]; rw [sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
        _ = (1 / 2 : ℝ) • (mEp * ((Km + mC) * yp)) - α • (mEp * (H + mphi * yp)) := by
            rw [hym_Ep, ← mul_assoc Km, hKm_Ep, mul_assoc mEp, hHEp]
        _ = mEp * ((1 / 2 : ℝ) • ((Km + mC) * yp) - α • (mphi * yp) - α • H) := by
            rw [← mul_smul_comm (1 / 2 : ℝ) mEp, mul_add mEp H, smul_add α,
              ← mul_smul_comm α mEp, ← mul_smul_comm α mEp, ← mul_add mEp, ← mul_sub mEp]
            congr 1; abel
        _ = mEp * Rm := by
            dsimp only [Rm]
            rw [sub_mul, smul_mul_assoc, smul_sub (1 / 2 : ℝ), smul_smul,
              show (1 / 2 : ℝ) * (2 * α) = α by ring]
    rw [hQmp, ← mul_assoc mEm (mEp * Rm) Qp, ← mul_assoc mEm mEp Rm, hEmEp, one_mul]
  have hmS2_lap : mS ^ 2 * lap = (β • (1 : R) - (2 * α) • mC) * H - c₄ • (1 : R) := by
    have hmS2_C : mC * mS ^ 2 = mS ^ 2 * mC := by
      rw [sq, ← mul_assoc, ← hmSC, mul_assoc, ← hmSC, ← mul_assoc]
    have h1 : (β • (1 : R) - (2 * α) • mC) * mphi = mS ^ 2 := by
      calc (β • (1 : R) - (2 * α) • mC) * mphi
          = ((β • (1 : R) - (2 * α) • mC) * mS ^ 2) * mD := by rw [hphi_eq, ← mul_assoc]
        _ = (mS ^ 2 * (β • (1 : R) - (2 * α) • mC)) * mD := by
            rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
              smul_mul_assoc, mul_smul_comm, hmS2_C]
        _ = mS ^ 2 := by rw [mul_assoc, hdenom_eq, mul_one]
    have h2 : (β • (1 : R) - (2 * α) • mC) * H = mS ^ 2 * lap + c₄ • (1 : R) := by
      rw [show H = mphi * lap + c₄ • mD from rfl, mul_add, ← mul_assoc, h1, mul_smul_comm,
        hdenom_eq]
    rw [h2]; abel
  have hdxC : dx * mC = mC * dx - mS := by rw [sub_eq_add_neg, ← hdx_C, comm_def]; abel
  have hdxS : dx * mS = mS * dx + mC := by rw [← hdx_S, comm_def]; abel
  have hKpKm_pre : Kp * Km =
      dy ^ 2 - (β • H - (2 * α) • (mC * H) - c₄ • (1 : R)) - mS ^ 2 * dy - mS * mC * dx := by
    have hC2 : mC ^ 2 * dy ^ 2 = (1 - mS ^ 2) * dy ^ 2 := by
      rw [(eq_sub_of_add_eq' hSC_sq).symm]
    have h1 : Kp * Km = mC ^ 2 * dy ^ 2 - mS ^ 2 * dx ^ 2 - mS ^ 2 * dy - mS * mC * dx := by
      dsimp only [Kp, Km]
      calc (mC * dy + mS * dx) * (mC * dy - mS * dx)
          = mC * (dy * mC) * dy - mC * (dy * mS) * dx + mS * (dx * mC) * dy -
              mS * (dx * mS) * dx := by noncomm_ring
        _ = mC * (mC * dy) * dy - mC * (mS * dy) * dx + mS * (mC * dx - mS) * dy -
              mS * (mS * dx + mC) * dx := by rw [hdyC, hdyS, hdxC, hdxS]
        _ = mC ^ 2 * dy ^ 2 - mS ^ 2 * dx ^ 2 - mS ^ 2 * dy - mS * mC * dx := by
            simp only [sub_mul, add_mul, mul_sub, mul_add, mul_assoc]
            rw [hxy.symm, ← mul_assoc mS mC (dx * dy), hmSC, mul_assoc mC mS (dx * dy)]
            simp only [sq, mul_assoc]; noncomm_ring
    rw [h1, hC2, sub_mul, one_mul]
    have h2 : dy ^ 2 - mS ^ 2 * dy ^ 2 - mS ^ 2 * dx ^ 2 = dy ^ 2 - mS ^ 2 * lap := by
      rw [show lap = dx ^ 2 + dy ^ 2 from rfl, mul_add]; abel
    rw [h2, hmS2_lap, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hKmKp_pre : Km * Kp =
      dy ^ 2 - (β • H - (2 * α) • (mC * H) - c₄ • (1 : R)) + mS ^ 2 * dy - mS * mC * dx := by
    have hC2 : mC ^ 2 * dy ^ 2 = (1 - mS ^ 2) * dy ^ 2 := by
      rw [(eq_sub_of_add_eq' hSC_sq).symm]
    have h1 : Km * Kp = mC ^ 2 * dy ^ 2 - mS ^ 2 * dx ^ 2 + mS ^ 2 * dy - mS * mC * dx := by
      dsimp only [Kp, Km]
      calc (mC * dy - mS * dx) * (mC * dy + mS * dx)
          = mC * (dy * mC) * dy + mC * (dy * mS) * dx - mS * (dx * mC) * dy -
              mS * (dx * mS) * dx := by noncomm_ring
        _ = mC * (mC * dy) * dy + mC * (mS * dy) * dx - mS * (mC * dx - mS) * dy -
              mS * (mS * dx + mC) * dx := by rw [hdyC, hdyS, hdxC, hdxS]
        _ = mC ^ 2 * dy ^ 2 - mS ^ 2 * dx ^ 2 + mS ^ 2 * dy - mS * mC * dx := by
            simp only [sub_mul, add_mul, mul_sub, mul_add, mul_assoc]
            rw [hxy.symm, ← mul_assoc mS mC (dx * dy), hmSC, mul_assoc mC mS (dx * dy)]
            simp only [sq, mul_assoc]; noncomm_ring
    rw [h1, hC2, sub_mul, one_mul]
    have h2 : dy ^ 2 - mS ^ 2 * dy ^ 2 - mS ^ 2 * dx ^ 2 = dy ^ 2 - mS ^ 2 * lap := by
      rw [show lap = dx ^ 2 + dy ^ 2 from rfl, mul_add]; abel
    rw [h2, hmS2_lap, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hCKm : mC * Km = mC ^ 2 * dy - mS * mC * dx := by
    dsimp only [Km]; rw [mul_sub, ← mul_assoc, ← sq, ← mul_assoc, hmSC.symm]
  have hCKp : mC * Kp = mC ^ 2 * dy + mS * mC * dx := by
    dsimp only [Kp]; rw [mul_add, ← mul_assoc, ← sq, ← mul_assoc, hmSC.symm]
  have hKpm_red : (Kp - mC) * Km = dy ^ 2 - dy - β • H + (2 * α) • (mC * H) + c₄ • (1 : R) := by
    rw [sub_mul, hKpKm_pre, hCKm]
    have hSCdy : (mS ^ 2 + mC ^ 2) * dy = dy := by rw [hSC_sq, one_mul]
    rw [show dy ^ 2 - (β • H - (2 * α) • (mC * H) - c₄ • (1 : R)) - mS ^ 2 * dy - mS * mC * dx -
        (mC ^ 2 * dy - mS * mC * dx) =
        dy ^ 2 - (mS ^ 2 + mC ^ 2) * dy - β • H + (2 * α) • (mC * H) + c₄ • (1 : R) by
      rw [add_mul]; abel, hSCdy]
  have hKmp_red : (Km + mC) * Kp = dy ^ 2 + dy - β • H + (2 * α) • (mC * H) + c₄ • (1 : R) := by
    rw [add_mul, hKmKp_pre, hCKp]
    have hSCdy : (mS ^ 2 + mC ^ 2) * dy = dy := by rw [hSC_sq, one_mul]
    rw [show dy ^ 2 - (β • H - (2 * α) • (mC * H) - c₄ • (1 : R)) + mS ^ 2 * dy - mS * mC * dx +
        (mC ^ 2 * dy + mS * mC * dx) =
        dy ^ 2 + (mS ^ 2 + mC ^ 2) * dy - β • H + (2 * α) • (mC * H) + c₄ • (1 : R) by
      rw [add_mul]; abel, hSCdy]
  have hcomm_y : ∀ z : R, dy * z = z * dy → ym * z = z * ym ∧ yp * z = z * yp := fun z hz ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [ym, yp, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, hz]
  have hym_H : ym * H = H * ym := (hcomm_y H hdyH).1
  have hyp_H : yp * H = H * yp := (hcomm_y H hdyH).2
  have hym_Km : ym * Km = Km * ym := (hcomm_y Km (by
    dsimp only [Km]
    rw [mul_sub, sub_mul, ← mul_assoc, hdyC, mul_assoc, ← mul_assoc dy mS dx, hdyS,
      mul_assoc mS dy dx, hxy.symm, ← mul_assoc mS dx dy])).1
  have hyp_Kp : yp * Kp = Kp * yp := (hcomm_y Kp (by
    dsimp only [Kp]
    rw [mul_add, add_mul, ← mul_assoc, hdyC, mul_assoc, ← mul_assoc dy mS dx, hdyS,
      mul_assoc mS dy dx, hxy.symm, ← mul_assoc mS dx dy])).2
  have hHC : comm H mC = -((2 : ℝ) • (mphi * mS * dx) + mphi * mC) := by
    have hdx2C : comm (dx ^ 2) mC = -((2 : ℝ) • (mS * dx)) - mC := by
      rw [sq, comm_mul_left, hdx_C, mul_neg, neg_mul, hdxS, two_smul]; abel
    have hdy2C : comm (dy ^ 2) mC = 0 := by
      rw [sq, comm_mul_left, comm_antisymm dy mC, hC_dy, neg_zero, mul_zero, zero_mul, add_zero]
    rw [show H = mphi * lap + c₄ • mD from rfl, comm_add_left, comm_mul_left, comm_smul_left,
      show comm mphi mC = 0 by rw [comm_def, hmCphi.symm, sub_self],
      show comm mD mC = 0 by rw [comm_def, hmCD.symm, sub_self], zero_mul, add_zero, smul_zero,
      add_zero, show lap = dx ^ 2 + dy ^ 2 from rfl, comm_add_left, hdx2C, hdy2C, add_zero,
      mul_sub, mul_neg, mul_smul_comm, ← mul_assoc]
    abel
  have hHS : comm H mS = (2 : ℝ) • (mphi * mC * dx) - mphi * mS := by
    have hdx2S : comm (dx ^ 2) mS = (2 : ℝ) • (mC * dx) - mS := by
      rw [sq, comm_mul_left, hdx_S, hdxC, two_smul]; abel
    have hdy2S : comm (dy ^ 2) mS = 0 := by
      rw [sq, comm_mul_left, comm_antisymm dy mS, hS_dy, neg_zero, mul_zero, zero_mul, add_zero]
    rw [show H = mphi * lap + c₄ • mD from rfl, comm_add_left, comm_mul_left, comm_smul_left,
      show comm mphi mS = 0 by rw [comm_def, hmSphi.symm, sub_self],
      show comm mD mS = 0 by rw [comm_def, hmSD.symm, sub_self], zero_mul, add_zero, smul_zero,
      add_zero, show lap = dx ^ 2 + dy ^ 2 from rfl, comm_add_left, hdx2S, hdy2S, add_zero,
      mul_sub, mul_smul_comm, ← mul_assoc]
  have hH_Cy : comm H (mC * dy) = -((2 : ℝ) • (mphi * mS * (dx * dy))) - mphi * mC * dy := by
    rw [comm_mul_right, abs_ham4_comm_dy c₄ hxy hphi_dy hD_dy, mul_zero, add_zero, hHC, neg_mul,
      add_mul, smul_mul_assoc, mul_assoc]
    abel
  have hH_Sx : comm H (mS * dx) =
      -((2 : ℝ) • (mphi * mC * dy ^ 2)) - mphi * mS * dx + (2 * α) • (mphi * H) := by
    have hHdx : comm H dx = -comm dx mphi * lap - c₄ • comm dx mD :=
      abs_ham4_comm_dx c₄ hxy (comm_antisymm _ _) (comm_antisymm _ _)
    rw [comm_mul_right, hHS, hHdx, sub_mul, smul_mul_assoc, mul_assoc (mphi * mC) dx dx, ← sq,
      mul_sub, neg_mul (comm dx mphi) lap, mul_neg, mul_smul_comm, ← mul_assoc mS, hSphi_comm,
      hSD_comm]
    have hlapC : ((2 : ℝ) • (mphi * mC) - (2 * α) • mphi ^ 2) * lap =
        (2 : ℝ) • (mphi * mC * dx ^ 2) + (2 : ℝ) • (mphi * mC * dy ^ 2) -
          (2 * α) • (mphi * (mphi * lap)) := by
      simp only [show lap = dx ^ 2 + dy ^ 2 from rfl, sub_mul, mul_add, smul_mul_assoc, sq mphi,
        mul_assoc]
      module
    have hH_eq : (2 * α) • (mphi * H) =
        (2 * α) • (mphi * (mphi * lap)) - c₄ • ((-2 * α) • (mphi * mD)) := by
      rw [show H = mphi * lap + c₄ • mD from rfl, mul_add, mul_smul_comm, smul_add, smul_smul,
        smul_smul]
      module
    rw [hlapC, hH_eq]
    abel
  have hHKm : H * Km = Km * H + mphi * (Km * ym) - (2 * α) • (mphi * H) := by
    have hc : comm H Km = mphi * (Km * ym) - (2 * α) • (mphi * H) := by
      dsimp only [Km]
      rw [comm_sub_right, hH_Cy, hH_Sx, hKm_ym]
      simp only [mul_sub, mul_smul_comm, mul_assoc]
      abel
    rw [comm_def] at hc
    rw [eq_add_of_sub_eq hc]; abel
  have hHKp : H * Kp = Kp * H - mphi * (Kp * yp) + (2 * α) • (mphi * H) := by
    have hc : comm H Kp = -(mphi * (Kp * yp)) + (2 * α) • (mphi * H) := by
      dsimp only [Kp]
      rw [comm_add_right, hH_Cy, hH_Sx, hKp_yp]
      simp only [mul_add, mul_smul_comm, mul_assoc]
      abel
    rw [comm_def] at hc
    rw [eq_add_of_sub_eq hc]; abel
  have hC_ym : Kp - mC + Km = mC * ym := by
    dsimp only [Kp, Km, ym]; rw [mul_sub, mul_one, mul_smul_comm, two_smul]; abel
  have hC_yp : Km + mC + Kp = mC * yp := by
    dsimp only [Kp, Km, yp]; rw [mul_add, mul_one, mul_smul_comm, two_smul]; abel
  refine ⟨?_, ?_⟩
  · rw [hX₂pm_fac]
    have hq1 : ((Kp - mC + (2 * α) • mphi) * ym) * (Km * ym) =
        ((Kp - mC) * Km + (2 * α) • (mphi * Km)) * ym ^ 2 := by
      rw [mul_assoc, ← mul_assoc ym Km ym, hym_Km, mul_assoc Km ym ym, ← sq, ← mul_assoc,
        add_mul, smul_mul_assoc]
    have hq2_inner : (Kp - mC + (2 * α) • mphi) * H + H * Km =
        mC * H * ym + mphi * (Km * ym) := by
      rw [hHKm, add_mul, smul_mul_assoc,
        show (Kp - mC) * H + (2 * α) • (mphi * H) +
            (Km * H + mphi * (Km * ym) - (2 * α) • (mphi * H)) =
          ((Kp - mC) + Km) * H + mphi * (Km * ym) by rw [add_mul]; abel,
        hC_ym, mul_assoc mC ym H, hym_H, mul_assoc mC H ym]
    have hq2 : ((Kp - mC + (2 * α) • mphi) * ym) * H + H * (Km * ym) =
        mC * H * ym ^ 2 + mphi * Km * ym ^ 2 := by
      rw [mul_assoc _ ym H, hym_H, ← mul_assoc _ H ym, ← mul_assoc H Km ym, ← add_mul, hq2_inner,
        add_mul, mul_assoc (mC * H) ym ym, mul_assoc mphi (Km * ym) ym, mul_assoc Km ym ym, ← sq,
        ← mul_assoc mphi Km (ym ^ 2)]
    have hsum : ((Kp - mC) * Km + (2 * α) • (mphi * Km)) * ym ^ 2 =
        (dy ^ 2 - dy - β • H + c₄ • (1 : R)) * ym ^ 2 +
          (2 * α) • (mC * H * ym ^ 2) + (2 * α) • (mphi * Km * ym ^ 2) := by
      rw [hKpm_red]
      simp only [sub_mul, add_mul, smul_mul_assoc]
      module
    calc Rp * Qm
        = (1 / 4 : ℝ) • (((Kp - mC + (2 * α) • mphi) * ym) * (Km * ym)) -
            (α / 2 : ℝ) • (((Kp - mC + (2 * α) • mphi) * ym) * H + H * (Km * ym)) +
            α ^ 2 • H ^ 2 := by
          dsimp only [Rp, Qm]
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, sq]
          module
      _ = (1 / 4 : ℝ) • ((dy ^ 2 - dy - β • H + c₄ • (1 : R)) * ym ^ 2) + α ^ 2 • H ^ 2 := by
          rw [hq1, hq2, hsum]
          module
  · rw [hX₂mp_fac]
    have hq1 : ((Km + mC - (2 * α) • mphi) * yp) * (Kp * yp) =
        ((Km + mC) * Kp - (2 * α) • (mphi * Kp)) * yp ^ 2 := by
      rw [mul_assoc, ← mul_assoc yp Kp yp, hyp_Kp, mul_assoc Kp yp yp, ← sq, ← mul_assoc,
        sub_mul, smul_mul_assoc]
    have hq2_inner : (Km + mC - (2 * α) • mphi) * H + H * Kp =
        mC * H * yp - mphi * (Kp * yp) := by
      rw [hHKp, sub_mul, smul_mul_assoc]
      have h1 : (Km + mC) * H - (2 * α) • (mphi * H) +
            (Kp * H - mphi * (Kp * yp) + (2 * α) • (mphi * H)) =
          (Km + mC + Kp) * H - mphi * (Kp * yp) := by
        rw [add_mul (Km + mC) Kp H, add_mul Km mC H]; abel
      rw [h1, hC_yp, mul_assoc mC yp H, hyp_H, ← mul_assoc mC H yp]
    have hq2 : ((Km + mC - (2 * α) • mphi) * yp) * H + H * (Kp * yp) =
        mC * H * yp ^ 2 - mphi * Kp * yp ^ 2 := by
      rw [mul_assoc _ yp H, hyp_H, ← mul_assoc _ H yp, ← mul_assoc H Kp yp, ← add_mul, hq2_inner,
        sub_mul, mul_assoc (mC * H) yp yp, mul_assoc mphi (Kp * yp) yp, mul_assoc Kp yp yp, ← sq,
        ← mul_assoc mphi Kp (yp ^ 2)]
    have hsum : ((Km + mC) * Kp - (2 * α) • (mphi * Kp)) * yp ^ 2 =
        (dy ^ 2 + dy - β • H + c₄ • (1 : R)) * yp ^ 2 +
          (2 * α) • (mC * H * yp ^ 2) - (2 * α) • (mphi * Kp * yp ^ 2) := by
      rw [hKmp_red]
      simp only [sub_mul, add_mul, smul_mul_assoc]
      module
    calc Rm * Qp
        = (1 / 4 : ℝ) • (((Km + mC - (2 * α) • mphi) * yp) * (Kp * yp)) -
            (α / 2 : ℝ) • (((Km + mC - (2 * α) • mphi) * yp) * H + H * (Kp * yp)) +
            α ^ 2 • H ^ 2 := by
          dsimp only [Rm, Qp]
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, sq]
          module
      _ = (1 / 4 : ℝ) • ((dy ^ 2 + dy - β • H + c₄ • (1 : R)) * yp ^ 2) + α ^ 2 • H ^ 2 := by
          rw [hq1, hq2, hsum]
          module

/-- Abstract algebra derivation of `[X₂^+, -X₂^-]` and the hyperbolic Casimir. -/
theorem abs_hyperbolic_comm_and_casimir {dy H X₂p X₂m : R} (α β c₄ : ℝ)
    (hpm : X₂p * X₂m =
      (1 / 4 : ℝ) • ((dy ^ 2 - dy - β • H + c₄ • (1 : R)) * ((2 : ℝ) • dy - 1) ^ 2) +
        α ^ 2 • H ^ 2)
    (hmp : X₂m * X₂p =
      (1 / 4 : ℝ) • ((dy ^ 2 + dy - β • H + c₄ • (1 : R)) * ((2 : ℝ) • dy + 1) ^ 2) +
        α ^ 2 • H ^ 2) :
    comm X₂p (-X₂m) =
        (4 : ℝ) • dy ^ 3 - (2 * β) • (H * dy) + (1 / 2 + 2 * c₄) • dy ∧
      (1 / 2 : ℝ) • anticomm X₂p (-X₂m) + dy ^ 4 + (5 / 4 + c₄) • dy ^ 2 - β • (H * dy ^ 2) =
        -α ^ 2 • H ^ 2 + (β / 4) • H - (c₄ / 4) • (1 : R) := by
  have hsqM : ((2 : ℝ) • dy - (1 : R)) ^ 2 = (4 : ℝ) • dy ^ 2 - (4 : ℝ) • dy + (1 : R) := by
    simp only [sq, sub_mul, mul_sub, one_mul, mul_one, mul_smul_comm, smul_mul_assoc]
    module
  have hsqP : ((2 : ℝ) • dy + (1 : R)) ^ 2 = (4 : ℝ) • dy ^ 2 + (4 : ℝ) • dy + (1 : R) := by
    simp only [sq, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc]
    module
  have hsq4 : (dy ^ 2) ^ 2 = dy ^ 4 := by rw [← pow_mul]
  have hpow3a : dy ^ 2 * dy = dy ^ 3 := by rw [← pow_succ]
  have hpow3b : dy * dy ^ 2 = dy ^ 3 := by rw [← pow_succ']
  have hM_exp : (dy ^ 2 - dy - β • H + c₄ • (1 : R)) * ((2 : ℝ) • dy - 1) ^ 2 =
      (4 : ℝ) • dy ^ 4 - (8 : ℝ) • dy ^ 3 + (5 + 4 * c₄) • dy ^ 2 - (1 + 4 * c₄) • dy -
        (4 * β) • (H * dy ^ 2) + (4 * β) • (H * dy) - β • H + c₄ • (1 : R) := by
    rw [hsqM]
    simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      ← sq]
    rw [hsq4, hpow3a, hpow3b]
    module
  have hP_exp : (dy ^ 2 + dy - β • H + c₄ • (1 : R)) * ((2 : ℝ) • dy + 1) ^ 2 =
      (4 : ℝ) • dy ^ 4 + (8 : ℝ) • dy ^ 3 + (5 + 4 * c₄) • dy ^ 2 + (1 + 4 * c₄) • dy -
        (4 * β) • (H * dy ^ 2) - (4 * β) • (H * dy) - β • H + c₄ • (1 : R) := by
    rw [hsqP]
    simp only [sub_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq]
    rw [hsq4, hpow3a, hpow3b]
    module
  refine ⟨?_, ?_⟩
  · rw [comm_neg_right, comm_def, hpm, hmp, hM_exp, hP_exp]
    module
  · rw [anticomm_def, mul_neg, neg_mul, hpm, hmp, hM_exp, hP_exp]
    module

end AbstractAlgebra

end Papers.arxiv_2302_11945.DarbouxFour.PDEAlgebra
