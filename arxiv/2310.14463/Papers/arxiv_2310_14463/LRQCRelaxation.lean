module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rasoul Narimani,
   Daniel K. Molzahn, Katherine R. Davis, and Mariesa L. Crow, "Tightening QC
   Relaxations of AC Optimal Power Flow through Improved Linear Convex Envelopes",
   arXiv:2310.14463, https://arxiv.org/abs/2310.14463. Original paper copyright (c)
   2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.TrigEnvelope.CircularArcPolytope
public import PaperLib.Optimization.Convex.TrigEnvelope.CurvatureTrigEnvelope
public import Papers.arxiv_2310_14463.RotatedQCRelaxation

import PaperLib.Optimization.Conic.PolarLift
import Mathlib.Tactic.FinCases

/-!
# Linear Rotated QC (LRQC) Relaxation (`arXiv:2310.14463`, Sections V–VII)

This module formalizes the repaired Linear Rotated Quadratic-Convex (LRQC) relaxation `(11)` /
`(14)` from Narimani et al., Sections V–VII, combining bus-specific rotations (`RotatedOPF`),
the `4 * (nSeg + 2)`-vertex outer circular-arc polytope box lift (`CircularArcPolytope`,
`boxLiftVertex`), and curvature-aware polyhedral trigonometric envelopes (`CurvatureTrigEnvelope`):

- `LRQCPoint` equipped with real vector space structure (`AddCommGroup`, `Module ℝ`).
- `IsLRQCFeasible`, repairing `(14e)`–`(14f)` (receiving-bus angle $\psi_m$ and
  $2\delta_{lm} + \psi_l + \psi_m$ rotation), `(14h)` (lifted $w_{ll}, w_{mm}$ in
  $\tilde{\ell}'_{lm}$), and `(11)`/`(14i)` ($4(N_{\mathrm{seg}} + 2)$ vertices including arc
  endpoints and omitting the unsatisfiable angle-combination equation).
- Unconditional-angle soundness (`liftACToLRQC`, `liftACToLRQC_isLRQCFeasible`,
  `lrqc_objective_le_ac_objective`) for **any** bus rotation angles `ψ : Bus → ℝ` whenever
  `thetaMin e < thetaMax e`, `thetaMax e - thetaMin e ≤ π`, and
  `(thetaMax e - thetaMin e) / nSeg < π`.
- Current nonnegativity (`lrqc_ell_nonneg`), full convexity of both the feasible set and objective
  (`convex_isLRQCFeasible`, `lrqcObjective_convexOn`), and non-vacuity witness
  `exampleTwoBusLRQC_feasible` with distinct bus rotation angles.

Strict tightening and zero-gap separation results over traditional QC appear in
`Papers/arxiv_2310_14463/LRQCTightening.lean`.

## Main declarations

- `LRQCPoint`, `lrqcThetaDiff`, `lrqcArg`, `lrqcObjective`.
- `IsLRQCLineFlowEquations`, `IsLRQCTrilinearLinking`, `IsLRQCCurrentBounds`,
  `IsLRQCPowerFlowBalance`, `IsLRQCFeasible`.
- `liftACToLRQC`, `liftACToLRQC_isLRQCFeasible`, `lrqc_objective_le_ac_objective`,
  `lrqc_ell_nonneg`, `convex_isLRQCFeasible`, `lrqcObjective_convexOn`,
  `exampleTwoBusLRQC_feasible`.

## Source correspondence

- `main2.tex`, Sections V–VII (`\label{Higher_dimansional_space}`, eqs. `(11)`–`(14)`, and Appendix
  `\label{apx:enclosing_points}`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2310_14463/Errata.lean` for compiling
counterexamples to the literal source formulations of `(11)`, `(12)`, `(13)`, `(14e)`–`(14i)`
(including `N_{seg}`/`\eta^{(k)}_{lm,3}`/`V_l V_m \widecheck{C}'_{lm} \widecheck{S}'_{lm}`
notation typos at `main2.tex:862, 871–872`), `(16)`–`(28)` (including `\underline{\mathcal{R}}`/
`\overline{\mathcal{R}}` swaps in `(23b)`/`(24b)`/`(27b)`/`(28b)`, conditional piecewise
syntax, and missing inflection secant fallback), and Algorithm 2 in `arXiv:2310.14463`.
-/

@[expose] public section

namespace Papers.arxiv_2310_14463

open PaperLib

/-! ### LRQC relaxation carrier and real vector space structure -/

section LRQCCarrier

/-- Decision vector for the Linear Rotated QC (LRQC) relaxation `(14)` with `nSeg` circular-arc
segments (`4 * (nSeg + 2)` box-lifted extreme points per branch). -/
@[ext]
structure LRQCPoint (Bus Gen Line : Type*) (nSeg : ℕ) where
  /-- Rotated active power generation $\tilde{P}_k^g$. -/
  pg : Gen → ℝ
  /-- Rotated reactive power generation $\tilde{Q}_k^g$. -/
  qg : Gen → ℝ
  /-- Bus voltage magnitude $V_i$. -/
  v : Bus → ℝ
  /-- Bus voltage phase angle $\theta_i$. -/
  θ : Bus → ℝ
  /-- Lifted squared voltage magnitude $w_{ii}$. -/
  w : Bus → ℝ
  /-- Rotated sending active power flow $\tilde{P}_{lm}$. -/
  pSend : Line → ℝ
  /-- Rotated sending reactive power flow $\tilde{Q}_{lm}$. -/
  qSend : Line → ℝ
  /-- Rotated receiving active power flow $\tilde{P}_{ml}$. -/
  pRecv : Line → ℝ
  /-- Rotated receiving reactive power flow $\tilde{Q}_{ml}$. -/
  qRecv : Line → ℝ
  /-- Lifted rotated cosine product $\tilde{c}'_{lm}$. -/
  cTilde : Line → ℝ
  /-- Lifted rotated sine product $\tilde{s}'_{lm}$. -/
  sTilde : Line → ℝ
  /-- Lifted cosine envelope term $\tilde{C}'_{lm}$. -/
  cLift : Line → ℝ
  /-- Lifted sine envelope term $\tilde{S}'_{lm}$. -/
  sLift : Line → ℝ
  /-- Lifted rotated squared sending current magnitude $\tilde{\ell}'_{lm}$. -/
  ell : Line → ℝ
  /-- Convex-hull weights $\lambda_{lm,k}$ over the $4(N_{\mathrm{seg}} + 2)$ box-lifted
  extreme points. -/
  lam : Line → (Fin 2 × Fin 2 × Fin (nSeg + 2)) → ℝ

variable {Bus Gen Line : Type*} {nSeg : ℕ}

instance : Zero (LRQCPoint Bus Gen Line nSeg) where
  zero :=
    { pg := 0, qg := 0, v := 0, θ := 0, w := 0,
      pSend := 0, qSend := 0, pRecv := 0, qRecv := 0,
      cTilde := 0, sTilde := 0, cLift := 0, sLift := 0, ell := 0, lam := 0 }

instance : Add (LRQCPoint Bus Gen Line nSeg) where
  add p q :=
    { pg := p.pg + q.pg, qg := p.qg + q.qg, v := p.v + q.v, θ := p.θ + q.θ, w := p.w + q.w,
      pSend := p.pSend + q.pSend, qSend := p.qSend + q.qSend,
      pRecv := p.pRecv + q.pRecv, qRecv := p.qRecv + q.qRecv,
      cTilde := p.cTilde + q.cTilde, sTilde := p.sTilde + q.sTilde,
      cLift := p.cLift + q.cLift, sLift := p.sLift + q.sLift,
      ell := p.ell + q.ell, lam := p.lam + q.lam }

instance : Neg (LRQCPoint Bus Gen Line nSeg) where
  neg p :=
    { pg := -p.pg, qg := -p.qg, v := -p.v, θ := -p.θ, w := -p.w,
      pSend := -p.pSend, qSend := -p.qSend, pRecv := -p.pRecv, qRecv := -p.qRecv,
      cTilde := -p.cTilde, sTilde := -p.sTilde,
      cLift := -p.cLift, sLift := -p.sLift, ell := -p.ell, lam := -p.lam }

instance : Sub (LRQCPoint Bus Gen Line nSeg) where
  sub p q :=
    { pg := p.pg - q.pg, qg := p.qg - q.qg, v := p.v - q.v, θ := p.θ - q.θ, w := p.w - q.w,
      pSend := p.pSend - q.pSend, qSend := p.qSend - q.qSend,
      pRecv := p.pRecv - q.pRecv, qRecv := p.qRecv - q.qRecv,
      cTilde := p.cTilde - q.cTilde, sTilde := p.sTilde - q.sTilde,
      cLift := p.cLift - q.cLift, sLift := p.sLift - q.sLift,
      ell := p.ell - q.ell, lam := p.lam - q.lam }

instance : SMul ℕ (LRQCPoint Bus Gen Line nSeg) where
  smul n p :=
    { pg := n • p.pg, qg := n • p.qg, v := n • p.v, θ := n • p.θ, w := n • p.w,
      pSend := n • p.pSend, qSend := n • p.qSend,
      pRecv := n • p.pRecv, qRecv := n • p.qRecv,
      cTilde := n • p.cTilde, sTilde := n • p.sTilde,
      cLift := n • p.cLift, sLift := n • p.sLift,
      ell := n • p.ell, lam := n • p.lam }

instance : SMul ℤ (LRQCPoint Bus Gen Line nSeg) where
  smul n p :=
    { pg := n • p.pg, qg := n • p.qg, v := n • p.v, θ := n • p.θ, w := n • p.w,
      pSend := n • p.pSend, qSend := n • p.qSend,
      pRecv := n • p.pRecv, qRecv := n • p.qRecv,
      cTilde := n • p.cTilde, sTilde := n • p.sTilde,
      cLift := n • p.cLift, sLift := n • p.sLift,
      ell := n • p.ell, lam := n • p.lam }

instance : SMul ℝ (LRQCPoint Bus Gen Line nSeg) where
  smul a p :=
    { pg := a • p.pg, qg := a • p.qg, v := a • p.v, θ := a • p.θ, w := a • p.w,
      pSend := a • p.pSend, qSend := a • p.qSend,
      pRecv := a • p.pRecv, qRecv := a • p.qRecv,
      cTilde := a • p.cTilde, sTilde := a • p.sTilde,
      cLift := a • p.cLift, sLift := a • p.sLift,
      ell := a • p.ell, lam := a • p.lam }

instance : AddCommGroup (LRQCPoint Bus Gen Line nSeg) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance : Module ℝ (LRQCPoint Bus Gen Line nSeg) where
  one_smul a := by ext <;> exact one_smul ℝ _
  mul_smul r s a := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r s a := by ext <;> exact add_smul r s _
  zero_smul a := by ext <;> exact zero_smul ℝ _

@[simp] lemma lrqcPoint_add_pg (p q : LRQCPoint Bus Gen Line nSeg) (k : Gen) :
    (p + q).pg k = p.pg k + q.pg k := rfl
@[simp] lemma lrqcPoint_add_qg (p q : LRQCPoint Bus Gen Line nSeg) (k : Gen) :
    (p + q).qg k = p.qg k + q.qg k := rfl
@[simp] lemma lrqcPoint_add_v (p q : LRQCPoint Bus Gen Line nSeg) (i : Bus) :
    (p + q).v i = p.v i + q.v i := rfl
@[simp] lemma lrqcPoint_add_θ (p q : LRQCPoint Bus Gen Line nSeg) (i : Bus) :
    (p + q).θ i = p.θ i + q.θ i := rfl
@[simp] lemma lrqcPoint_add_w (p q : LRQCPoint Bus Gen Line nSeg) (i : Bus) :
    (p + q).w i = p.w i + q.w i := rfl
@[simp] lemma lrqcPoint_add_pSend (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).pSend e = p.pSend e + q.pSend e := rfl
@[simp] lemma lrqcPoint_add_qSend (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).qSend e = p.qSend e + q.qSend e := rfl
@[simp] lemma lrqcPoint_add_pRecv (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).pRecv e = p.pRecv e + q.pRecv e := rfl
@[simp] lemma lrqcPoint_add_qRecv (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).qRecv e = p.qRecv e + q.qRecv e := rfl
@[simp] lemma lrqcPoint_add_cTilde (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).cTilde e = p.cTilde e + q.cTilde e := rfl
@[simp] lemma lrqcPoint_add_sTilde (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).sTilde e = p.sTilde e + q.sTilde e := rfl
@[simp] lemma lrqcPoint_add_cLift (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).cLift e = p.cLift e + q.cLift e := rfl
@[simp] lemma lrqcPoint_add_sLift (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).sLift e = p.sLift e + q.sLift e := rfl
@[simp] lemma lrqcPoint_add_ell (p q : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (p + q).ell e = p.ell e + q.ell e := rfl
@[simp] lemma lrqcPoint_add_lam (p q : LRQCPoint Bus Gen Line nSeg) (e : Line)
    (k : Fin 2 × Fin 2 × Fin (nSeg + 2)) : (p + q).lam e k = p.lam e k + q.lam e k := rfl

@[simp] lemma lrqcPoint_smul_pg (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (k : Gen) :
    (a • p).pg k = a * p.pg k := rfl
@[simp] lemma lrqcPoint_smul_qg (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (k : Gen) :
    (a • p).qg k = a * p.qg k := rfl
@[simp] lemma lrqcPoint_smul_v (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (i : Bus) :
    (a • p).v i = a * p.v i := rfl
@[simp] lemma lrqcPoint_smul_θ (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (i : Bus) :
    (a • p).θ i = a * p.θ i := rfl
@[simp] lemma lrqcPoint_smul_w (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (i : Bus) :
    (a • p).w i = a * p.w i := rfl
@[simp] lemma lrqcPoint_smul_pSend (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).pSend e = a * p.pSend e := rfl
@[simp] lemma lrqcPoint_smul_qSend (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).qSend e = a * p.qSend e := rfl
@[simp] lemma lrqcPoint_smul_pRecv (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).pRecv e = a * p.pRecv e := rfl
@[simp] lemma lrqcPoint_smul_qRecv (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).qRecv e = a * p.qRecv e := rfl
@[simp] lemma lrqcPoint_smul_cTilde (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).cTilde e = a * p.cTilde e := rfl
@[simp] lemma lrqcPoint_smul_sTilde (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).sTilde e = a * p.sTilde e := rfl
@[simp] lemma lrqcPoint_smul_cLift (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).cLift e = a * p.cLift e := rfl
@[simp] lemma lrqcPoint_smul_sLift (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).sLift e = a * p.sLift e := rfl
@[simp] lemma lrqcPoint_smul_ell (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    (a • p).ell e = a * p.ell e := rfl
@[simp] lemma lrqcPoint_smul_lam (a : ℝ) (p : LRQCPoint Bus Gen Line nSeg) (e : Line)
    (k : Fin 2 × Fin 2 × Fin (nSeg + 2)) : (a • p).lam e k = a * p.lam e k := rfl

end LRQCCarrier

/-! ### LRQC objective and feasibility system `(14)` -/

section LRQCFeasibilityDefs

variable {Bus Gen Line : Type*} {nSeg : ℕ}

/-- Branch phase angle difference $\theta_{lm} = \theta_l - \theta_m$ for an `LRQCPoint`. -/
def lrqcThetaDiff (net : PowerNetwork Bus Gen Line) (pt : LRQCPoint Bus Gen Line nSeg)
    (e : Line) : ℝ :=
  pt.θ (net.fromBus e) - pt.θ (net.toBus e)

/-- Definitional equality for `lrqcThetaDiff`. -/
lemma lrqcThetaDiff_def (net : PowerNetwork Bus Gen Line) (pt : LRQCPoint Bus Gen Line nSeg)
    (e : Line) :
    lrqcThetaDiff net pt e = pt.θ (net.fromBus e) - pt.θ (net.toBus e) := rfl

/-- Evaluation formula for `lrqcThetaDiff`. -/
@[simp, grind =] lemma lrqcThetaDiff_apply (net : PowerNetwork Bus Gen Line)
    (pt : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    lrqcThetaDiff net pt e = pt.θ (net.fromBus e) - pt.θ (net.toBus e) := rfl

/-- Shifted trigonometric argument $\theta_{lm} - \delta_{lm} - \psi_l$ for an `LRQCPoint`. -/
def lrqcArg (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (pt : LRQCPoint Bus Gen Line nSeg)
    (e : Line) : ℝ :=
  lrqcThetaDiff net pt e - net.delta e - ψ (net.fromBus e)

/-- Definitional equality for `lrqcArg`. -/
lemma lrqcArg_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    lrqcArg net ψ pt e = lrqcThetaDiff net pt e - net.delta e - ψ (net.fromBus e) := rfl

/-- Evaluation formula for `lrqcArg`. -/
@[simp, grind =] lemma lrqcArg_apply (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) (e : Line) :
    lrqcArg net ψ pt e = lrqcThetaDiff net pt e - net.delta e - ψ (net.fromBus e) := rfl

/-- Quadratic generation cost objective `(14a)` (via `(10a)`) evaluated on unrotated generator
powers. -/
noncomputable def lrqcObjective [Fintype Gen] (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) : ℝ :=
  ∑ k : Gen,
    (net.c2 k * (unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)) ^ 2 +
      net.c1 k * unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) + net.c0 k)

/-- Definitional equality for `lrqcObjective`. -/
lemma lrqcObjective_def [Fintype Gen] (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) :
    lrqcObjective net ψ pt =
      ∑ k : Gen,
        (net.c2 k * (unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)) ^ 2 +
          net.c1 k * unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) + net.c0 k) := rfl

/-- Repaired LRQC linearized branch power flow equations (`(14c)`–`(14f)`). -/
def IsLRQCLineFlowEquations (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    let α := 2 * net.delta e + ψ l + ψ m
    pt.pSend e = (net.yMag e * Real.cos (net.delta e + ψ l) -
        (net.bcLine e / 2) * Real.sin (ψ l)) * pt.w l - net.yMag e * pt.cTilde e ∧
    pt.qSend e = -(net.yMag e * Real.sin (net.delta e + ψ l) +
        (net.bcLine e / 2) * Real.cos (ψ l)) * pt.w l - net.yMag e * pt.sTilde e ∧
    pt.pRecv e = (net.yMag e * Real.cos (net.delta e + ψ m) -
        (net.bcLine e / 2) * Real.sin (ψ m)) * pt.w m -
      net.yMag e * (Real.cos α * pt.cTilde e - Real.sin α * pt.sTilde e) ∧
    pt.qRecv e = -(net.yMag e * Real.sin (net.delta e + ψ m) +
        (net.bcLine e / 2) * Real.cos (ψ m)) * pt.w m +
      net.yMag e * (Real.sin α * pt.cTilde e + Real.cos α * pt.sTilde e)

/-- Definitional equality for `IsLRQCLineFlowEquations`. -/
lemma isLRQCLineFlowEquations_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCLineFlowEquations net ψ pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let α := 2 * net.delta e + ψ l + ψ m
        pt.pSend e = (net.yMag e * Real.cos (net.delta e + ψ l) -
            (net.bcLine e / 2) * Real.sin (ψ l)) * pt.w l - net.yMag e * pt.cTilde e ∧
        pt.qSend e = -(net.yMag e * Real.sin (net.delta e + ψ l) +
            (net.bcLine e / 2) * Real.cos (ψ l)) * pt.w l - net.yMag e * pt.sTilde e ∧
        pt.pRecv e = (net.yMag e * Real.cos (net.delta e + ψ m) -
            (net.bcLine e / 2) * Real.sin (ψ m)) * pt.w m -
          net.yMag e * (Real.cos α * pt.cTilde e - Real.sin α * pt.sTilde e) ∧
        pt.qRecv e = -(net.yMag e * Real.sin (net.delta e + ψ m) +
            (net.bcLine e / 2) * Real.cos (ψ m)) * pt.w m +
          net.yMag e * (Real.sin α * pt.cTilde e + Real.cos α * pt.sTilde e)) := rfl

/-- Logical equivalence unfolding `IsLRQCLineFlowEquations`. -/
@[simp, grind =] lemma isLRQCLineFlowEquations_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCLineFlowEquations net ψ pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let α := 2 * net.delta e + ψ l + ψ m
        pt.pSend e = (net.yMag e * Real.cos (net.delta e + ψ l) -
            (net.bcLine e / 2) * Real.sin (ψ l)) * pt.w l - net.yMag e * pt.cTilde e ∧
        pt.qSend e = -(net.yMag e * Real.sin (net.delta e + ψ l) +
            (net.bcLine e / 2) * Real.cos (ψ l)) * pt.w l - net.yMag e * pt.sTilde e ∧
        pt.pRecv e = (net.yMag e * Real.cos (net.delta e + ψ m) -
            (net.bcLine e / 2) * Real.sin (ψ m)) * pt.w m -
          net.yMag e * (Real.cos α * pt.cTilde e - Real.sin α * pt.sTilde e) ∧
        pt.qRecv e = -(net.yMag e * Real.sin (net.delta e + ψ m) +
            (net.bcLine e / 2) * Real.cos (ψ m)) * pt.w m +
          net.yMag e * (Real.sin α * pt.cTilde e + Real.cos α * pt.sTilde e) :=
  Iff.rfl

/-- Repaired LRQC curvature-aware polyhedral trigonometric envelopes and `4 * (nSeg + 2)`-vertex
outer circular-arc box-lift linking (`(11)` / `(14i)`). -/
def IsLRQCTrilinearLinking (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg nTan : ℕ) (pt : LRQCPoint Bus Gen Line nSeg) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := rqcThetaLo net ψ e
    let θHi := rqcThetaHi net ψ e
    let arg := lrqcArg net ψ pt e
    Optimization.InPolyCosEnvelope θLo θHi nTan arg (pt.cLift e) ∧
    Optimization.InPolySinEnvelope θLo θHi nTan arg (pt.sLift e) ∧
    (∀ k, 0 ≤ pt.lam e k) ∧ (∑ k, pt.lam e k = 1) ∧
    (∑ k, pt.lam e k • Optimization.boxLiftVertex (net.vmin l) (net.vmax l)
      (net.vmin m) (net.vmax m) (Optimization.arcPolytopeVertices θLo θHi nSeg) k =
      (pt.v l, pt.v m, pt.cLift e, pt.sLift e, pt.cTilde e, pt.sTilde e))

/-- Definitional equality for `IsLRQCTrilinearLinking`. -/
lemma isLRQCTrilinearLinking_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg nTan : ℕ) (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCTrilinearLinking net ψ nSeg nTan pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let θLo := rqcThetaLo net ψ e
        let θHi := rqcThetaHi net ψ e
        let arg := lrqcArg net ψ pt e
        Optimization.InPolyCosEnvelope θLo θHi nTan arg (pt.cLift e) ∧
        Optimization.InPolySinEnvelope θLo θHi nTan arg (pt.sLift e) ∧
        (∀ k, 0 ≤ pt.lam e k) ∧ (∑ k, pt.lam e k = 1) ∧
        (∑ k, pt.lam e k • Optimization.boxLiftVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (Optimization.arcPolytopeVertices θLo θHi nSeg) k =
          (pt.v l, pt.v m, pt.cLift e, pt.sLift e, pt.cTilde e, pt.sTilde e))) := rfl

/-- Logical equivalence unfolding `IsLRQCTrilinearLinking`. -/
@[simp, grind =] lemma isLRQCTrilinearLinking_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg nTan : ℕ) (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCTrilinearLinking net ψ nSeg nTan pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let θLo := rqcThetaLo net ψ e
        let θHi := rqcThetaHi net ψ e
        let arg := lrqcArg net ψ pt e
        Optimization.InPolyCosEnvelope θLo θHi nTan arg (pt.cLift e) ∧
        Optimization.InPolySinEnvelope θLo θHi nTan arg (pt.sLift e) ∧
        (∀ k, 0 ≤ pt.lam e k) ∧ (∑ k, pt.lam e k = 1) ∧
        (∑ k, pt.lam e k • Optimization.boxLiftVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (Optimization.arcPolytopeVertices θLo θHi nSeg) k =
          (pt.v l, pt.v m, pt.cLift e, pt.sLift e, pt.cTilde e, pt.sTilde e)) :=
  Iff.rfl

/-- Repaired LRQC sending-end squared current magnitude constraint (`(14g)`–`(14h)` using lifted
diagonal variables $w_{ll}, w_{mm}$). -/
def IsLRQCCurrentBounds (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ pt.w l * pt.ell e ∧
    pt.ell e =
      (net.bcLine e ^ 2 / 4 + net.yMag e ^ 2 -
        net.yMag e * net.bcLine e * Real.cos (net.delta e + ψ l) * Real.sin (ψ l) +
        net.yMag e * net.bcLine e * Real.sin (net.delta e + ψ l) * Real.cos (ψ l)) * pt.w l +
      net.yMag e ^ 2 * pt.w m +
      (-2 * net.yMag e ^ 2 * Real.cos (net.delta e + ψ l) +
        net.yMag e * net.bcLine e * Real.sin (ψ l)) * pt.cTilde e +
      (2 * net.yMag e ^ 2 * Real.sin (net.delta e + ψ l) +
        net.yMag e * net.bcLine e * Real.cos (ψ l)) * pt.sTilde e

/-- Definitional equality for `IsLRQCCurrentBounds`. -/
lemma isLRQCCurrentBounds_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCCurrentBounds net ψ pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ pt.w l * pt.ell e ∧
        pt.ell e =
          (net.bcLine e ^ 2 / 4 + net.yMag e ^ 2 -
            net.yMag e * net.bcLine e * Real.cos (net.delta e + ψ l) * Real.sin (ψ l) +
            net.yMag e * net.bcLine e * Real.sin (net.delta e + ψ l) * Real.cos (ψ l)) *
            pt.w l +
          net.yMag e ^ 2 * pt.w m +
          (-2 * net.yMag e ^ 2 * Real.cos (net.delta e + ψ l) +
            net.yMag e * net.bcLine e * Real.sin (ψ l)) * pt.cTilde e +
          (2 * net.yMag e ^ 2 * Real.sin (net.delta e + ψ l) +
            net.yMag e * net.bcLine e * Real.cos (ψ l)) * pt.sTilde e) := rfl

/-- Logical equivalence unfolding `IsLRQCCurrentBounds`. -/
@[simp, grind =] lemma isLRQCCurrentBounds_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCCurrentBounds net ψ pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ pt.w l * pt.ell e ∧
        pt.ell e =
          (net.bcLine e ^ 2 / 4 + net.yMag e ^ 2 -
            net.yMag e * net.bcLine e * Real.cos (net.delta e + ψ l) * Real.sin (ψ l) +
            net.yMag e * net.bcLine e * Real.sin (net.delta e + ψ l) * Real.cos (ψ l)) *
            pt.w l +
          net.yMag e ^ 2 * pt.w m +
          (-2 * net.yMag e ^ 2 * Real.cos (net.delta e + ψ l) +
            net.yMag e * net.bcLine e * Real.sin (ψ l)) * pt.cTilde e +
          (2 * net.yMag e ^ 2 * Real.sin (net.delta e + ψ l) +
            net.yMag e * net.bcLine e * Real.cos (ψ l)) * pt.sTilde e :=
  Iff.rfl

section LRQCFiniteFeasibility

variable [DecidableEq Bus] [Fintype Gen] [Fintype Line]

/-- Nodal active and reactive power balance (`(14b)`, via `(10b)`–`(10c)`) in LRQC. -/
def IsLRQCPowerFlowBalance (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) : Prop :=
  ∀ i : Bus,
    busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
      (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * pt.w i +
        busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
    busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
      -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * pt.w i +
        busSendSum net pt.qSend i + busRecvSum net pt.qRecv i

/-- Definitional equality for `IsLRQCPowerFlowBalance`. -/
lemma isLRQCPowerFlowBalance_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCPowerFlowBalance net ψ pt =
      (∀ i : Bus,
        busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
          (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * pt.w i +
            busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
          -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * pt.w i +
            busSendSum net pt.qSend i + busRecvSum net pt.qRecv i) := rfl

/-- Logical equivalence unfolding `IsLRQCPowerFlowBalance`. -/
@[simp, grind =] lemma isLRQCPowerFlowBalance_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCPowerFlowBalance net ψ pt ↔
      ∀ i : Bus,
        busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
          (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * pt.w i +
            busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
          -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * pt.w i +
            busSendSum net pt.qSend i + busRecvSum net pt.qRecv i :=
  Iff.rfl

/-- Full repaired Linear Rotated QC (LRQC) relaxation feasibility predicate `(14)`. -/
def IsLRQCFeasible (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg nTan : ℕ) (pt : LRQCPoint Bus Gen Line nSeg) : Prop :=
  IsLRQCPowerFlowBalance net ψ pt ∧
  (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
    Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
  (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
  (∀ k : Gen,
    net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
    unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
    net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
    unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
  (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
  (∀ e : Line, net.thetaMin e ≤ lrqcThetaDiff net pt e ∧ lrqcThetaDiff net pt e ≤ net.thetaMax e) ∧
  IsLRQCLineFlowEquations net ψ pt ∧
  (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
    pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
  IsLRQCTrilinearLinking net ψ nSeg nTan pt ∧
  IsLRQCCurrentBounds net ψ pt

/-- Definitional equality for `IsLRQCFeasible`. -/
lemma isLRQCFeasible_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg nTan : ℕ) (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCFeasible net ψ nSeg nTan pt =
      (IsLRQCPowerFlowBalance net ψ pt ∧
      (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
        Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen,
        net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
        net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ lrqcThetaDiff net pt e ∧
        lrqcThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsLRQCLineFlowEquations net ψ pt ∧
      (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
        pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
      IsLRQCTrilinearLinking net ψ nSeg nTan pt ∧
      IsLRQCCurrentBounds net ψ pt) := rfl

/-- Logical equivalence unfolding `IsLRQCFeasible`. -/
@[simp, grind =] lemma isLRQCFeasible_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg nTan : ℕ) (pt : LRQCPoint Bus Gen Line nSeg) :
    IsLRQCFeasible net ψ nSeg nTan pt ↔
      IsLRQCPowerFlowBalance net ψ pt ∧
      (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
        Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen,
        net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
        net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ lrqcThetaDiff net pt e ∧
        lrqcThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsLRQCLineFlowEquations net ψ pt ∧
      (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
        pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
      IsLRQCTrilinearLinking net ψ nSeg nTan pt ∧
      IsLRQCCurrentBounds net ψ pt :=
  Iff.rfl

end LRQCFiniteFeasibility

end LRQCFeasibilityDefs

/-! ### Unconditional-angle LRQC soundness, current nonnegativity, and convexity -/

section LRQCSoundnessAndConvexity

variable {Bus Gen Line : Type*}

/-- Canonical lifting of a polar AC OPF operating point `pt` to an `LRQCPoint` with `nSeg`
circular-arc segments and arbitrary bus rotation angles `ψ : Bus → ℝ`. -/
noncomputable def liftACToLRQC (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (nSeg : ℕ)
    (pt : ACOperatingPoint Bus Gen Line) : LRQCPoint Bus Gen Line nSeg where
  pg := fun k ↦ rotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)
  qg := fun k ↦ rotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k)
  v := pt.v
  θ := pt.θ
  w := fun i ↦ (pt.v i) ^ 2
  pSend := fun e ↦ rotP (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e)
  qSend := fun e ↦ rotQ (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e)
  pRecv := fun e ↦ rotP (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e)
  qRecv := fun e ↦ rotQ (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e)
  cTilde := fun e ↦
    pt.v (net.fromBus e) * pt.v (net.toBus e) *
      Real.cos (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e))
  sTilde := fun e ↦
    pt.v (net.fromBus e) * pt.v (net.toBus e) *
      Real.sin (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e))
  cLift := fun e ↦ Real.cos (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e))
  sLift := fun e ↦ Real.sin (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e))
  ell := fun e ↦
    let l := net.fromBus e
    let m := net.toBus e
    let arg := acThetaDiff net pt e - net.delta e - ψ l
    let cT := pt.v l * pt.v m * Real.cos arg
    let sT := pt.v l * pt.v m * Real.sin arg
    (net.bcLine e ^ 2 / 4 + net.yMag e ^ 2 -
      net.yMag e * net.bcLine e * Real.cos (net.delta e + ψ l) * Real.sin (ψ l) +
      net.yMag e * net.bcLine e * Real.sin (net.delta e + ψ l) * Real.cos (ψ l)) * (pt.v l) ^ 2 +
    net.yMag e ^ 2 * (pt.v m) ^ 2 +
    (-2 * net.yMag e ^ 2 * Real.cos (net.delta e + ψ l) +
      net.yMag e * net.bcLine e * Real.sin (ψ l)) * cT +
    (2 * net.yMag e ^ 2 * Real.sin (net.delta e + ψ l) +
      net.yMag e * net.bcLine e * Real.cos (ψ l)) * sT
  lam := fun e ↦ by
    classical
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := rqcThetaLo net ψ e
    let θHi := rqcThetaHi net ψ e
    let arg := acThetaDiff net pt e - net.delta e - ψ l
    let cond : Prop :=
      net.vmin l ≤ net.vmax l ∧ net.vmin m ≤ net.vmax m ∧
      pt.v l ∈ Set.Icc (net.vmin l) (net.vmax l) ∧
      pt.v m ∈ Set.Icc (net.vmin m) (net.vmax m) ∧
      (Real.cos arg, Real.sin arg) ∈
        convexHull ℝ (Set.range (Optimization.arcPolytopeVertices θLo θHi nSeg))
    exact if h : cond then
      Classical.choose (Optimization.boxLiftVertex_rep h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    else 0

@[simp, grind =] lemma liftACToLRQC_pg (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (nSeg : ℕ)
    (pt : ACOperatingPoint Bus Gen Line) (k : Gen) :
    (liftACToLRQC net ψ nSeg pt).pg k = rotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) := rfl
@[simp, grind =] lemma liftACToLRQC_qg (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (nSeg : ℕ)
    (pt : ACOperatingPoint Bus Gen Line) (k : Gen) :
    (liftACToLRQC net ψ nSeg pt).qg k = rotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) := rfl
@[simp, grind =] lemma liftACToLRQC_v (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (nSeg : ℕ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToLRQC net ψ nSeg pt).v i = pt.v i := rfl
@[simp, grind =] lemma liftACToLRQC_θ (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (nSeg : ℕ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToLRQC net ψ nSeg pt).θ i = pt.θ i := rfl
@[simp, grind =] lemma liftACToLRQC_w (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (nSeg : ℕ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToLRQC net ψ nSeg pt).w i = (pt.v i) ^ 2 := rfl
@[simp, grind =] lemma liftACToLRQC_pSend (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).pSend e =
      rotP (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e) := rfl
@[simp, grind =] lemma liftACToLRQC_qSend (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).qSend e =
      rotQ (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e) := rfl
@[simp, grind =] lemma liftACToLRQC_pRecv (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).pRecv e =
      rotP (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e) := rfl
@[simp, grind =] lemma liftACToLRQC_qRecv (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).qRecv e =
      rotQ (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e) := rfl
@[simp, grind =] lemma liftACToLRQC_cTilde (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).cTilde e =
      pt.v (net.fromBus e) * pt.v (net.toBus e) *
        Real.cos (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e)) := rfl
@[simp, grind =] lemma liftACToLRQC_sTilde (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).sTilde e =
      pt.v (net.fromBus e) * pt.v (net.toBus e) *
        Real.sin (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e)) := rfl
@[simp, grind =] lemma liftACToLRQC_cLift (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).cLift e =
      Real.cos (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e)) := rfl
@[simp, grind =] lemma liftACToLRQC_sLift (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).sLift e =
      Real.sin (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e)) := rfl
@[simp, grind =] lemma liftACToLRQC_ell (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToLRQC net ψ nSeg pt).ell e =
      let l := net.fromBus e
      let m := net.toBus e
      let arg := acThetaDiff net pt e - net.delta e - ψ l
      let cT := pt.v l * pt.v m * Real.cos arg
      let sT := pt.v l * pt.v m * Real.sin arg
      (net.bcLine e ^ 2 / 4 + net.yMag e ^ 2 -
        net.yMag e * net.bcLine e * Real.cos (net.delta e + ψ l) * Real.sin (ψ l) +
        net.yMag e * net.bcLine e * Real.sin (net.delta e + ψ l) * Real.cos (ψ l)) *
        (pt.v l) ^ 2 +
      net.yMag e ^ 2 * (pt.v m) ^ 2 +
      (-2 * net.yMag e ^ 2 * Real.cos (net.delta e + ψ l) +
        net.yMag e * net.bcLine e * Real.sin (ψ l)) * cT +
      (2 * net.yMag e ^ 2 * Real.sin (net.delta e + ψ l) +
        net.yMag e * net.bcLine e * Real.cos (ψ l)) * sT := rfl

/-- **Soundness of the LRQC relaxation `(14)`**: for **arbitrary** bus rotation angles
`ψ : Bus → ℝ`, whenever `net.IsWellFormed`, `0 < nSeg`, `0 < nTan`, `thetaMin e < thetaMax e`,
`thetaMax e - thetaMin e ≤ π`, and `(thetaMax e - thetaMin e) / nSeg < π`, every AC OPF feasible
point lifts via `liftACToLRQC` to an LRQC-feasible point with identical objective value. -/
theorem liftACToLRQC_isLRQCFeasible [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ) {nSeg nTan : ℕ}
    (hseg : 0 < nSeg) (htan : 0 < nTan)
    (hθ : ∀ e : Line, net.thetaMin e < net.thetaMax e ∧ net.thetaMax e - net.thetaMin e ≤ Real.pi)
    (hstep : ∀ e : Line, (net.thetaMax e - net.thetaMin e) / nSeg < Real.pi)
    {pt : ACOperatingPoint Bus Gen Line} (hfeas : IsACOPFFeasible net pt) :
    IsLRQCFeasible net ψ nSeg nTan (liftACToLRQC net ψ nSeg pt) := by
  have hrot := (isRotatedACOPFFeasible_rotateACPoint_iff hwf ψ pt).2 hfeas
  rcases hrot with ⟨hbal, href, hgen, hv, hδθ, hflow, hthm⟩
  refine ⟨?_, ?_, href, hgen, hv, hδθ, ?_, hthm, ?_, ?_⟩
  · intro i
    simpa only [busGenSum_def, busSendSum_def, busRecvSum_def, liftACToLRQC_pg, liftACToLRQC_qg,
      liftACToLRQC_w, liftACToLRQC_pSend, liftACToLRQC_qSend, liftACToLRQC_pRecv,
      liftACToLRQC_qRecv, rotateACPoint_pg, rotateACPoint_qg, rotateACPoint_v,
      rotateACPoint_pSend, rotateACPoint_qSend, rotateACPoint_pRecv, rotateACPoint_qRecv] using
      hbal i
  · intro i
    have hvi := hv i
    have hlo : (net.vmin i) ^ 2 ≤ (pt.v i) ^ 2 := pow_le_pow_left₀ (hwf.1 i).1 hvi.1 2
    have hhi : (pt.v i) ^ 2 ≤ (net.vmax i) ^ 2 :=
      pow_le_pow_left₀ ((hwf.1 i).1.trans hvi.1) hvi.2 2
    exact ⟨hlo, hhi, Optimization.isQuadEnvelope_self hvi⟩
  · intro e
    obtain ⟨hpS, hqS, hpR, hqR⟩ := hflow e
    set l := net.fromBus e
    set m := net.toBus e
    set arg := acThetaDiff net pt e - net.delta e - ψ l
    set α := 2 * net.delta e + ψ l + ψ m
    have hθ_eq : acThetaDiff net (rotateACPoint net ψ pt) e = acThetaDiff net pt e := rfl
    have hsum_arg : α + arg = acThetaDiff net pt e + net.delta e + ψ m := by
      dsimp only [α, arg]; ring
    have hcos_rot :
        Real.cos α * (liftACToLRQC net ψ nSeg pt).cTilde e -
          Real.sin α * (liftACToLRQC net ψ nSeg pt).sTilde e =
        pt.v m * pt.v l * Real.cos (acThetaDiff net pt e + net.delta e + ψ m) := by
      simp only [liftACToLRQC_cTilde, liftACToLRQC_sTilde]
      dsimp only [l, m]
      have hca := Real.cos_add α arg
      rw [hsum_arg] at hca
      calc Real.cos α * (pt.v l * pt.v m * Real.cos arg) -
              Real.sin α * (pt.v l * pt.v m * Real.sin arg)
          = pt.v m * pt.v l * (Real.cos α * Real.cos arg - Real.sin α * Real.sin arg) := by ring
        _ = pt.v m * pt.v l * Real.cos (acThetaDiff net pt e + net.delta e + ψ m) := by rw [← hca]
    have hsin_rot :
        Real.sin α * (liftACToLRQC net ψ nSeg pt).cTilde e +
          Real.cos α * (liftACToLRQC net ψ nSeg pt).sTilde e =
        pt.v m * pt.v l * Real.sin (acThetaDiff net pt e + net.delta e + ψ m) := by
      simp only [liftACToLRQC_cTilde, liftACToLRQC_sTilde]
      dsimp only [l, m]
      have hsa := Real.sin_add α arg
      rw [hsum_arg] at hsa
      calc Real.sin α * (pt.v l * pt.v m * Real.cos arg) +
              Real.cos α * (pt.v l * pt.v m * Real.sin arg)
          = pt.v m * pt.v l * (Real.sin α * Real.cos arg + Real.cos α * Real.sin arg) := by ring
        _ = pt.v m * pt.v l * Real.sin (acThetaDiff net pt e + net.delta e + ψ m) := by rw [← hsa]
    dsimp only [l, m, α] at hcos_rot hsin_rot hpS hqS hpR hqR
    simp only [rotateACPoint_pSend, rotateACPoint_qSend, rotateACPoint_pRecv, rotateACPoint_qRecv,
      rotateACPoint_v, hθ_eq] at hpS hqS hpR hqR
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [liftACToLRQC_pSend, liftACToLRQC_w, liftACToLRQC_cTilde]
      linear_combination hpS
    · simp only [liftACToLRQC_qSend, liftACToLRQC_w, liftACToLRQC_sTilde]
      linear_combination hqS
    · simp only [liftACToLRQC_pRecv, liftACToLRQC_w]
      rw [hcos_rot]
      linear_combination hpR
    · simp only [liftACToLRQC_qRecv, liftACToLRQC_w]
      rw [hsin_rot]
      linear_combination hqR
  · intro e
    set l := net.fromBus e
    set m := net.toBus e
    set θLo := rqcThetaLo net ψ e
    set θHi := rqcThetaHi net ψ e
    set arg := acThetaDiff net pt e - net.delta e - ψ l
    have hθlt : θLo < θHi := by
      simp only [θLo, θHi, rqcThetaLo_apply, rqcThetaHi_apply]; linarith [(hθ e).1]
    have hθpi : θHi - θLo ≤ Real.pi := by
      simp only [θLo, θHi, rqcThetaLo_apply, rqcThetaHi_apply]; linarith [(hθ e).2]
    have hθstep : (θHi - θLo) / nSeg < Real.pi := by
      simpa only [θLo, θHi, rqcThetaLo_apply, rqcThetaHi_apply,
        show net.thetaMax e - net.delta e - ψ (net.fromBus e) -
          (net.thetaMin e - net.delta e - ψ (net.fromBus e)) = net.thetaMax e - net.thetaMin e
          by ring] using hstep e
    have hδθ_e : net.thetaMin e ≤ acThetaDiff net pt e ∧ acThetaDiff net pt e ≤ net.thetaMax e := by
      simpa only [acThetaDiff_apply, rotateACPoint_θ] using hδθ e
    have harg_mem : arg ∈ Set.Icc θLo θHi := by
      simp only [arg, θLo, θHi, rqcThetaLo_apply, rqcThetaHi_apply, Set.mem_Icc]
      dsimp only [l]
      exact ⟨by linarith [hδθ_e.1], by linarith [hδθ_e.2]⟩
    have hpoly_cos := Optimization.cos_mem_inPolyCosEnvelope hθlt hθpi htan harg_mem
    have hpoly_sin := Optimization.sin_mem_inPolySinEnvelope hθlt hθpi htan harg_mem
    have harc := Optimization.arcPoint_mem_convexHull_arcPolytopeVertices
      hθlt.le hseg hθstep harg_mem
    have hcond :
        net.vmin l ≤ net.vmax l ∧ net.vmin m ≤ net.vmax m ∧
        pt.v l ∈ Set.Icc (net.vmin l) (net.vmax l) ∧
        pt.v m ∈ Set.Icc (net.vmin m) (net.vmax m) ∧
        (Real.cos arg, Real.sin arg) ∈
          convexHull ℝ (Set.range (Optimization.arcPolytopeVertices θLo θHi nSeg)) :=
      ⟨(hwf.1 l).2, (hwf.1 m).2, hv l, hv m, harc⟩
    have hspec := @Classical.choose_spec _ _
      (Optimization.boxLiftVertex_rep hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2)
    have hlam_eq : (liftACToLRQC net ψ nSeg pt).lam e =
        Classical.choose (Optimization.boxLiftVertex_rep hcond.1 hcond.2.1 hcond.2.2.1
          hcond.2.2.2.1 hcond.2.2.2.2) := by
      classical
      dsimp only [liftACToLRQC]
      exact dite_eq_left hcond
    have harg_eq : lrqcArg net ψ (liftACToLRQC net ψ nSeg pt) e = arg := rfl
    rw [harg_eq]
    refine ⟨hpoly_cos, hpoly_sin, ?_, ?_, ?_⟩
    · intro k; rw [hlam_eq]; exact hspec.1 k
    · rw [hlam_eq]; exact hspec.2.1
    · rw [hlam_eq]; exact hspec.2.2
  · intro e
    have hcur := rotated_ac_current_sq_eq hwf hflow e
    dsimp only at hcur
    have hθ_eq : acThetaDiff net (rotateACPoint net ψ pt) e = acThetaDiff net pt e := rfl
    simp only [rotateACPoint_pSend, rotateACPoint_qSend, rotateACPoint_v, hθ_eq] at hcur
    exact ⟨by simpa only [liftACToLRQC_pSend, liftACToLRQC_qSend, liftACToLRQC_w,
          liftACToLRQC_cTilde, liftACToLRQC_sTilde, liftACToLRQC_ell] using hcur.le,
      by simp only [liftACToLRQC_ell, liftACToLRQC_w, liftACToLRQC_cTilde, liftACToLRQC_sTilde]⟩

/-- The LRQC objective at `liftACToLRQC net ψ nSeg pt` equals `acObjective net pt` identically. -/
theorem lrqcObjective_liftACToLRQC [Fintype Gen] (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (nSeg : ℕ) (pt : ACOperatingPoint Bus Gen Line) :
    lrqcObjective net ψ (liftACToLRQC net ψ nSeg pt) = acObjective net pt := by
  simp only [lrqcObjective_def, acObjective_def, liftACToLRQC_pg, liftACToLRQC_qg, unrotP_rot]

/-- **LRQC lower-bound theorem**: under well-formed network parameters, `0 < nSeg`, `0 < nTan`,
`thetaMin e < thetaMax e`, `thetaMax e - thetaMin e ≤ π`, and
`(thetaMax e - thetaMin e) / nSeg < π`, every AC OPF feasible point yields an LRQC-feasible point
(for **any** rotation angles `ψ`) with objective at most `acObjective net pt`. -/
theorem lrqc_objective_le_ac_objective [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ) {nSeg nTan : ℕ}
    (hseg : 0 < nSeg) (htan : 0 < nTan)
    (hθ : ∀ e : Line, net.thetaMin e < net.thetaMax e ∧ net.thetaMax e - net.thetaMin e ≤ Real.pi)
    (hstep : ∀ e : Line, (net.thetaMax e - net.thetaMin e) / nSeg < Real.pi)
    {pt : ACOperatingPoint Bus Gen Line} (hfeas : IsACOPFFeasible net pt) :
    ∃ q : LRQCPoint Bus Gen Line nSeg,
      IsLRQCFeasible net ψ nSeg nTan q ∧ lrqcObjective net ψ q ≤ acObjective net pt :=
  ⟨liftACToLRQC net ψ nSeg pt,
    liftACToLRQC_isLRQCFeasible hwf ψ hseg htan hθ hstep hfeas,
    (lrqcObjective_liftACToLRQC net ψ nSeg pt).le⟩

/-- **Nonnegativity of lifted LRQC current magnitude squared**: at every LRQC-feasible point of a
well-formed power network, `0 ≤ pt.ell e` holds for every branch `e` (including at `pt.w l = 0`).
-/
theorem lrqc_ell_nonneg [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) {ψ : Bus → ℝ} {nSeg nTan : ℕ}
    {pt : LRQCPoint Bus Gen Line nSeg} (hfeas : IsLRQCFeasible net ψ nSeg nTan pt) (e : Line) :
    0 ≤ pt.ell e := by
  let l := net.fromBus e
  let m := net.toBus e
  have hwl : Optimization.IsQuadEnvelope (net.vmin l) (net.vmax l) (pt.v l) (pt.w l) :=
    (hfeas.2.1 l).2.2
  have hwm : Optimization.IsQuadEnvelope (net.vmin m) (net.vmax m) (pt.v m) (pt.w m) :=
    (hfeas.2.1 m).2.2
  have hcur := hfeas.2.2.2.2.2.2.2.2.2 e
  rcases hwl.nonneg.lt_or_eq with hpos | hzero
  · nlinarith [hcur.1, sq_nonneg (pt.pSend e), sq_nonneg (pt.qSend e)]
  · have hwl0 : pt.w l = 0 := hzero.symm
    have hvl0 : pt.v l = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (hwl0 ▸ hwl.sq_le) (sq_nonneg _))
    have htril := hfeas.2.2.2.2.2.2.2.2.1 e
    have hlam0 : ∀ k, 0 ≤ pt.lam e k := htril.2.2.1
    have hlam_sum :
        ∑ k, pt.lam e k • Optimization.boxLiftVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m)
          (Optimization.arcPolytopeVertices (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) nSeg) k =
          (pt.v l, pt.v m, pt.cLift e, pt.sLift e, pt.cTilde e, pt.sTilde e) :=
      htril.2.2.2.2
    have hsum_fst :
        ∑ k, pt.lam e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 = 0 := by
      have h1 := congrArg Prod.fst hlam_sum
      simpa [Prod.fst_sum, smul_eq_mul, Optimization.boxLiftVertex_def, hvl0] using h1
    have hterm0 : ∀ k : Fin 2 × Fin 2 × Fin (nSeg + 2),
        pt.lam e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hlam0 k)
        ((hwf.1 l).1.trans (Optimization.boxEndpoint_mem_Icc (hwf.1 l).2 k.1).1)).mp hsum_fst
      exact fun k ↦ hall k (Finset.mem_univ k)
    have hc0 : pt.cTilde e = 0 := by
      have h5 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1) hlam_sum
      have hsum5 : pt.cTilde e = ∑ k, pt.lam e k *
          (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            (Optimization.arcPolytopeVertices (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
              nSeg k.2.2).1) := by
        simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, Optimization.boxLiftVertex_def] using
          h5.symm
      rw [hsum5]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      calc
        pt.lam e k * (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            (Optimization.arcPolytopeVertices (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
              nSeg k.2.2).1)
          = (pt.lam e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1) *
              (Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
                (Optimization.arcPolytopeVertices (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
                  nSeg k.2.2).1) := by ring
        _ = 0 := by rw [hterm0 k, zero_mul]
    have hs0 : pt.sTilde e = 0 := by
      have h6 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.2) hlam_sum
      have hsum6 : pt.sTilde e = ∑ k, pt.lam e k *
          (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            (Optimization.arcPolytopeVertices (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
              nSeg k.2.2).2) := by
        simpa [Prod.snd_sum, smul_eq_mul, Optimization.boxLiftVertex_def] using h6.symm
      rw [hsum6]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      calc
        pt.lam e k * (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            (Optimization.arcPolytopeVertices (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
              nSeg k.2.2).2)
          = (pt.lam e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1) *
              (Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
                (Optimization.arcPolytopeVertices (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
                  nSeg k.2.2).2) := by ring
        _ = 0 := by rw [hterm0 k, zero_mul]
    rw [hcur.2, hwl0, hc0, hs0]
    nlinarith [sq_nonneg (net.yMag e), hwm.nonneg]

/-- **Convexity of the repaired LRQC feasible region `(14)`**: for any well-formed power network,
bus rotation angles `ψ`, segment count `nSeg`, and tangent count `nTan`, the set
`{pt | IsLRQCFeasible net ψ nSeg nTan pt}` is convex in `LRQCPoint Bus Gen Line nSeg`. -/
theorem convex_isLRQCFeasible [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ) (nSeg nTan : ℕ) :
    Convex ℝ {pt : LRQCPoint Bus Gen Line nSeg | IsLRQCFeasible net ψ nSeg nTan pt} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, isLRQCFeasible_iff] at hp hq ⊢
  have hlin_le_l : ∀ x₁ x₂ c : ℝ, c ≤ x₁ → c ≤ x₂ → c ≤ a * x₁ + b * x₂ := fun x₁ x₂ c h1 h2 ↦ by
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ ≤ a * x₁ + b * x₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlin_le_r : ∀ x₁ x₂ c : ℝ, x₁ ≤ c → x₂ ≤ c → a * x₁ + b * x₂ ≤ c := fun x₁ x₂ c h1 h2 ↦ by
    calc a * x₁ + b * x₂ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hP1 := (hp.1 i).1
    have hP2 := (hq.1 i).1
    have hQ1 := (hp.1 i).2
    have hQ2 := (hq.1 i).2
    have hgsP : busGenSum net (a • p + b • q).pg i =
        a * busGenSum net p.pg i + b * busGenSum net q.pg i := by
      simp only [busGenSum_def, lrqcPoint_add_pg, lrqcPoint_smul_pg, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hgsQ : busGenSum net (a • p + b • q).qg i =
        a * busGenSum net p.qg i + b * busGenSum net q.qg i := by
      simp only [busGenSum_def, lrqcPoint_add_qg, lrqcPoint_smul_qg, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hsP : busSendSum net (a • p + b • q).pSend i =
        a * busSendSum net p.pSend i + b * busSendSum net q.pSend i := by
      simp only [busSendSum_def, lrqcPoint_add_pSend, lrqcPoint_smul_pSend, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hsQ : busSendSum net (a • p + b • q).qSend i =
        a * busSendSum net p.qSend i + b * busSendSum net q.qSend i := by
      simp only [busSendSum_def, lrqcPoint_add_qSend, lrqcPoint_smul_qSend, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hrP : busRecvSum net (a • p + b • q).pRecv i =
        a * busRecvSum net p.pRecv i + b * busRecvSum net q.pRecv i := by
      simp only [busRecvSum_def, lrqcPoint_add_pRecv, lrqcPoint_smul_pRecv, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hrQ : busRecvSum net (a • p + b • q).qRecv i =
        a * busRecvSum net p.qRecv i + b * busRecvSum net q.qRecv i := by
      simp only [busRecvSum_def, lrqcPoint_add_qRecv, lrqcPoint_smul_qRecv, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    constructor
    · rw [hgsP, hsP, hrP, lrqcPoint_add_w, lrqcPoint_smul_w, lrqcPoint_smul_w]
      linear_combination a * hP1 + b * hP2 + rotP (ψ i) (net.pd i) (net.qd i) * hab
    · rw [hgsQ, hsQ, hrQ, lrqcPoint_add_w, lrqcPoint_smul_w, lrqcPoint_smul_w]
      linear_combination a * hQ1 + b * hQ2 + rotQ (ψ i) (net.pd i) (net.qd i) * hab
  · intro i
    have hq_env := Optimization.convex_isQuadEnvelope (net.vmin i) (net.vmax i)
      (x := (p.v i, p.w i)) ⟨(hp.2.2.2.2.1 i).1, (hp.2.2.2.2.1 i).2, (hp.2.1 i).2.2⟩
      (y := (q.v i, q.w i)) ⟨(hq.2.2.2.2.1 i).1, (hq.2.2.2.2.1 i).2, (hq.2.1 i).2.2⟩ ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hq_env
    exact ⟨hlin_le_l _ _ _ (hp.2.1 i).1 (hq.2.1 i).1,
      hlin_le_r _ _ _ (hp.2.1 i).2.1 (hq.2.1 i).2.1, hq_env.2.2⟩
  · intro r hr
    rw [lrqcPoint_add_θ, lrqcPoint_smul_θ, lrqcPoint_smul_θ, hp.2.2.1 r hr, hq.2.2.1 r hr]
    ring
  · intro k
    have huP : unrotP (ψ (net.genBus k)) ((a • p + b • q).pg k) ((a • p + b • q).qg k) =
        a * unrotP (ψ (net.genBus k)) (p.pg k) (p.qg k) +
        b * unrotP (ψ (net.genBus k)) (q.pg k) (q.qg k) := by
      simp only [unrotP_apply, lrqcPoint_add_pg, lrqcPoint_smul_pg,
        lrqcPoint_add_qg, lrqcPoint_smul_qg]
      ring
    have huQ : unrotQ (ψ (net.genBus k)) ((a • p + b • q).pg k) ((a • p + b • q).qg k) =
        a * unrotQ (ψ (net.genBus k)) (p.pg k) (p.qg k) +
        b * unrotQ (ψ (net.genBus k)) (q.pg k) (q.qg k) := by
      simp only [unrotQ_apply, lrqcPoint_add_pg, lrqcPoint_smul_pg,
        lrqcPoint_add_qg, lrqcPoint_smul_qg]
      ring
    rw [huP, huQ]
    exact ⟨hlin_le_l _ _ _ (hp.2.2.2.1 k).1 (hq.2.2.2.1 k).1,
      hlin_le_r _ _ _ (hp.2.2.2.1 k).2.1 (hq.2.2.2.1 k).2.1,
      hlin_le_l _ _ _ (hp.2.2.2.1 k).2.2.1 (hq.2.2.2.1 k).2.2.1,
      hlin_le_r _ _ _ (hp.2.2.2.1 k).2.2.2 (hq.2.2.2.1 k).2.2.2⟩
  · intro i
    exact ⟨hlin_le_l _ _ _ (hp.2.2.2.2.1 i).1 (hq.2.2.2.2.1 i).1,
      hlin_le_r _ _ _ (hp.2.2.2.2.1 i).2 (hq.2.2.2.2.1 i).2⟩
  · intro e
    have hdiff : lrqcThetaDiff net (a • p + b • q) e =
        a * lrqcThetaDiff net p e + b * lrqcThetaDiff net q e := by
      simp only [lrqcThetaDiff_apply, lrqcPoint_add_θ, lrqcPoint_smul_θ]; ring
    rw [hdiff]
    exact ⟨hlin_le_l _ _ _ (hp.2.2.2.2.2.1 e).1 (hq.2.2.2.2.2.1 e).1,
      hlin_le_r _ _ _ (hp.2.2.2.2.2.1 e).2 (hq.2.2.2.2.2.1 e).2⟩
  · intro e
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp.2.2.2.2.2.2.1 e
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq.2.2.2.2.2.2.1 e
    simp only [lrqcPoint_add_pSend, lrqcPoint_smul_pSend, lrqcPoint_add_qSend, lrqcPoint_smul_qSend,
      lrqcPoint_add_pRecv, lrqcPoint_smul_pRecv, lrqcPoint_add_qRecv, lrqcPoint_smul_qRecv,
      lrqcPoint_add_w, lrqcPoint_smul_w, lrqcPoint_add_cTilde, lrqcPoint_smul_cTilde,
      lrqcPoint_add_sTilde, lrqcPoint_smul_sTilde]
    exact ⟨by linear_combination a * hp1 + b * hq1,
      by linear_combination a * hp2 + b * hq2,
      by linear_combination a * hp3 + b * hq3,
      by linear_combination a * hp4 + b * hq4⟩
  · intro e
    have hsMax : 0 ≤ net.sMax e := (hwf.2.2 e).2.2.2.1
    have hS := ProperCone.convex_quadraticDisk_fixedRadius hsMax
      (x := (p.pSend e, p.qSend e)) (hp.2.2.2.2.2.2.2.1 e).1
      (y := (q.pSend e, q.qSend e)) (hq.2.2.2.2.2.2.2.1 e).1 ha hb hab
    have hR := ProperCone.convex_quadraticDisk_fixedRadius hsMax
      (x := (p.pRecv e, p.qRecv e)) (hp.2.2.2.2.2.2.2.1 e).2
      (y := (q.pRecv e, q.qRecv e)) (hq.2.2.2.2.2.2.2.1 e).2 ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, lrqcPoint_add_pSend, lrqcPoint_smul_pSend, lrqcPoint_add_qSend,
      lrqcPoint_smul_qSend, lrqcPoint_add_pRecv, lrqcPoint_smul_pRecv, lrqcPoint_add_qRecv,
      lrqcPoint_smul_qRecv] using And.intro hS hR
  · intro e
    have harg : lrqcArg net ψ (a • p + b • q) e =
        a * lrqcArg net ψ p e + b * lrqcArg net ψ q e := by
      simp only [lrqcArg_apply, lrqcThetaDiff_apply, lrqcPoint_add_θ, lrqcPoint_smul_θ]
      calc a * p.θ (net.fromBus e) + b * q.θ (net.fromBus e) -
            (a * p.θ (net.toBus e) + b * q.θ (net.toBus e)) -
            net.delta e - ψ (net.fromBus e)
          = a * p.θ (net.fromBus e) + b * q.θ (net.fromBus e) -
              (a * p.θ (net.toBus e) + b * q.θ (net.toBus e)) -
              (a + b) * (net.delta e + ψ (net.fromBus e)) := by rw [hab, one_mul]; ring
        _ = a * (p.θ (net.fromBus e) - p.θ (net.toBus e) - net.delta e - ψ (net.fromBus e)) +
            b * (q.θ (net.fromBus e) - q.θ (net.toBus e) - net.delta e - ψ (net.fromBus e)) := by
            ring
    have hp_bds : rqcThetaLo net ψ e ≤ lrqcArg net ψ p e ∧
        lrqcArg net ψ p e ≤ rqcThetaHi net ψ e := by
      simp only [rqcThetaLo_apply, rqcThetaHi_apply, lrqcArg_apply]
      exact ⟨by linarith [(hp.2.2.2.2.2.1 e).1], by linarith [(hp.2.2.2.2.2.1 e).2]⟩
    have hq_bds : rqcThetaLo net ψ e ≤ lrqcArg net ψ q e ∧
        lrqcArg net ψ q e ≤ rqcThetaHi net ψ e := by
      simp only [rqcThetaLo_apply, rqcThetaHi_apply, lrqcArg_apply]
      exact ⟨by linarith [(hq.2.2.2.2.2.1 e).1], by linarith [(hq.2.2.2.2.2.1 e).2]⟩
    have hpc := Optimization.convex_inPolyCosEnvelope (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
      nTan (x := (lrqcArg net ψ p e, p.cLift e))
      ⟨hp_bds.1, hp_bds.2, (hp.2.2.2.2.2.2.2.2.1 e).1⟩
      (y := (lrqcArg net ψ q e, q.cLift e))
      ⟨hq_bds.1, hq_bds.2, (hq.2.2.2.2.2.2.2.2.1 e).1⟩ ha hb hab
    have hps := Optimization.convex_inPolySinEnvelope (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
      nTan (x := (lrqcArg net ψ p e, p.sLift e))
      ⟨hp_bds.1, hp_bds.2, (hp.2.2.2.2.2.2.2.2.1 e).2.1⟩
      (y := (lrqcArg net ψ q e, q.sLift e))
      ⟨hq_bds.1, hq_bds.2, (hq.2.2.2.2.2.2.2.2.1 e).2.1⟩ ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hpc hps
    obtain ⟨_, _, hpl0, hpl1, hpl_v⟩ := hp.2.2.2.2.2.2.2.2.1 e
    obtain ⟨_, _, hql0, hql1, hql_v⟩ := hq.2.2.2.2.2.2.2.2.1 e
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [harg]; exact hpc.2.2
    · rw [harg]; exact hps.2.2
    · intro k; exact add_nonneg (mul_nonneg ha (hpl0 k)) (mul_nonneg hb (hql0 k))
    · simp only [lrqcPoint_add_lam, lrqcPoint_smul_lam, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpl1, hql1, mul_one, hab]
    · simp only [lrqcPoint_add_lam, lrqcPoint_smul_lam, add_smul, Finset.sum_add_distrib, mul_smul,
        ← Finset.smul_sum, hpl_v, hql_v]
      simp [smul_eq_mul]
  · intro e
    let l := net.fromBus e
    have hpe := (hp.2.2.2.2.2.2.2.2.2 e)
    have hqe := (hq.2.2.2.2.2.2.2.2.2 e)
    have hp_nonneg : 0 ≤ p.w l ∧ 0 ≤ p.ell e :=
      ⟨(hp.2.1 l).2.2.nonneg, lrqc_ell_nonneg hwf ((isLRQCFeasible_iff net ψ nSeg nTan p).2 hp) e⟩
    have hq_nonneg : 0 ≤ q.w l ∧ 0 ≤ q.ell e :=
      ⟨(hq.2.1 l).2.2.nonneg, lrqc_ell_nonneg hwf ((isLRQCFeasible_iff net ψ nSeg nTan q).2 hq) e⟩
    have hrot := ProperCone.convex_rotatedQuadraticCone
      (x := (p.pSend e, p.qSend e, p.w l, p.ell e)) ⟨hp_nonneg.1, hp_nonneg.2, hpe.1⟩
      (y := (q.pSend e, q.qSend e, q.w l, q.ell e)) ⟨hq_nonneg.1, hq_nonneg.2, hqe.1⟩
      ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hrot
    refine ⟨?_, ?_⟩
    · simpa only [lrqcPoint_add_pSend, lrqcPoint_smul_pSend, lrqcPoint_add_qSend,
        lrqcPoint_smul_qSend, lrqcPoint_add_w, lrqcPoint_smul_w, lrqcPoint_add_ell,
        lrqcPoint_smul_ell] using hrot.2.2
    · simp only [lrqcPoint_add_ell, lrqcPoint_smul_ell, lrqcPoint_add_w, lrqcPoint_smul_w,
        lrqcPoint_add_cTilde, lrqcPoint_smul_cTilde, lrqcPoint_add_sTilde, lrqcPoint_smul_sTilde]
      linear_combination a * hpe.2 + b * hqe.2

/-- **Convexity of the LRQC quadratic objective `(14a)`**: under `net.IsWellFormed`,
`lrqcObjective net ψ` is convex on `Set.univ`. -/
theorem lrqcObjective_convexOn [Fintype Gen] {net : PowerNetwork Bus Gen Line}
    (hwf : net.IsWellFormed) (ψ : Bus → ℝ) (nSeg : ℕ) :
    ConvexOn ℝ Set.univ (lrqcObjective (nSeg := nSeg) net ψ) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [lrqcObjective_def, lrqcPoint_add_pg, lrqcPoint_smul_pg, lrqcPoint_add_qg,
    lrqcPoint_smul_qg, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hc2 : 0 ≤ net.c2 k := (hwf.2.1 k).1
  set u1 := unrotP (ψ (net.genBus k)) (p.pg k) (p.qg k)
  set u2 := unrotP (ψ (net.genBus k)) (q.pg k) (q.qg k)
  have hu_comb : unrotP (ψ (net.genBus k)) (a * p.pg k + b * q.pg k) (a * p.qg k + b * q.qg k) =
      a * u1 + b * u2 := by
    simp only [u1, u2, unrotP_apply]; ring
  rw [hu_comb]
  have hsq : (a * u1 + b * u2) ^ 2 ≤ a * u1 ^ 2 + b * u2 ^ 2 := by
    have hid : a * u1 ^ 2 + b * u2 ^ 2 - (a * u1 + b * u2) ^ 2 = a * b * (u1 - u2) ^ 2 := by
      calc a * u1 ^ 2 + b * u2 ^ 2 - (a * u1 + b * u2) ^ 2
          = (a + b) * (a * u1 ^ 2 + b * u2 ^ 2) - (a * u1 + b * u2) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (u1 - u2) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u1 - u2))]
  have hmul := mul_le_mul_of_nonneg_left hsq hc2
  have hlin : a * (net.c1 k * u1 + net.c0 k) + b * (net.c1 k * u2 + net.c0 k) =
      net.c1 k * (a * u1 + b * u2) + net.c0 k := by
    calc a * (net.c1 k * u1 + net.c0 k) + b * (net.c1 k * u2 + net.c0 k)
        = net.c1 k * (a * u1 + b * u2) + (a + b) * net.c0 k := by ring
      _ = net.c1 k * (a * u1 + b * u2) + net.c0 k := by rw [hab, one_mul]
  linarith [hmul, hlin]

end LRQCSoundnessAndConvexity

/-! ### Concrete LRQC non-vacuity witness -/

section LRQCWitnesses

/-- Lifting `exampleTwoBusACPoint` with distinct bus rotation angles `\psi_0 = \pi / 2`,
`\psi_1 = \pi / 6` and benchmark parameters `nSeg = 5`, `nTan = 5` yields an LRQC-feasible
solution for `exampleTwoBusInductiveNetwork` with exact objective preservation and nonnegative
rotated current magnitude squared. -/
theorem exampleTwoBusLRQC_feasible :
    let ψ : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.pi / 2 else Real.pi / 6
    let q := liftACToLRQC exampleTwoBusInductiveNetwork ψ 5 exampleTwoBusACPoint
    IsLRQCFeasible exampleTwoBusInductiveNetwork ψ 5 5 q ∧
    lrqcObjective exampleTwoBusInductiveNetwork ψ q =
      acObjective exampleTwoBusInductiveNetwork exampleTwoBusACPoint ∧
    0 ≤ q.ell 0 := by
  intro ψ q
  have hθ : ∀ e : Fin 1, exampleTwoBusInductiveNetwork.thetaMin e <
      exampleTwoBusInductiveNetwork.thetaMax e ∧
      exampleTwoBusInductiveNetwork.thetaMax e -
        exampleTwoBusInductiveNetwork.thetaMin e ≤ Real.pi := by
    intro e
    rw [show exampleTwoBusInductiveNetwork.thetaMin e = -(Real.pi / 4) from rfl,
      show exampleTwoBusInductiveNetwork.thetaMax e = Real.pi / 4 from rfl]
    constructor <;> linarith [Real.pi_pos]
  have hstep : ∀ e : Fin 1,
      (exampleTwoBusInductiveNetwork.thetaMax e -
        exampleTwoBusInductiveNetwork.thetaMin e) / ((5 : ℕ) : ℝ) < Real.pi := by
    intro e
    rw [show exampleTwoBusInductiveNetwork.thetaMin e = -(Real.pi / 4) from rfl,
      show exampleTwoBusInductiveNetwork.thetaMax e = Real.pi / 4 from rfl]
    linarith [Real.pi_pos]
  have hfeas := liftACToLRQC_isLRQCFeasible exampleTwoBusInductiveNetwork_isWellFormed ψ
    (by decide : 0 < (5 : ℕ)) (by decide : 0 < (5 : ℕ)) hθ hstep
    exampleTwoBusACPoint_isACOPFFeasible
  exact ⟨hfeas, lrqcObjective_liftACToLRQC exampleTwoBusInductiveNetwork ψ 5 exampleTwoBusACPoint,
    lrqc_ell_nonneg exampleTwoBusInductiveNetwork_isWellFormed hfeas 0⟩

end LRQCWitnesses

end Papers.arxiv_2310_14463
