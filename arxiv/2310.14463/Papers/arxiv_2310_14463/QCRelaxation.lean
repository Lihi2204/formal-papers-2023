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

public import PaperLib.Optimization.Convex.TrigEnvelope.QCTrigEnvelope
public import PaperLib.Optimization.Convex.TrigEnvelope.QuadraticMcCormick
public import Papers.arxiv_2310_14463.NetworkAndACOPF

import PaperLib.Optimization.Conic.PolarLift
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Traditional Quadratic-Convex (QC) Relaxation (`arXiv:2310.14463`, Section III)

This module formalizes the traditional Quadratic-Convex (QC) relaxation of AC Optimal Power Flow
from Narimani et al., Section III (`(5)`):

- `QCRelaxationPoint` equipped with real vector space structure (`AddCommGroup`, `Module ℝ`).
- `IsQCFeasible`, combining quadratic voltage envelopes (`(5d)`), linearized branch flows
  (`(5e)`–`(5h)`), apparent power thermal limits (`(5i)`), quadratic-convex cosine and sine
  envelopes (`(3)`–`(4)`), 8-corner extreme-point trilinear convex hulls (`(5j)`–`(5k)`), marginal
  linking constraints (`(5n)`), and rotated second-order cone current-magnitude bounds
  (`(5l)`–`(5m)`).
- Soundness (`liftACToQC`, `qc_objective_le_ac_objective`), nonnegativity of lifted current
  variables (`qc_ell_nonneg`), convexity of the full feasible region and quadratic cost objective
  (`convex_isQCFeasible`, `qcObjective_convexOn`), and concrete non-vacuity and strict-slack
  witnesses on 2-bus and cyclic 3-bus grids.

## Main declarations

- `QCRelaxationPoint`, `qcThetaDiff`, `qcObjective`.
- `IsQCPowerFlowBalance`, `IsQCLineFlowEquations`, `IsQCTrilinearLinking`, `IsQCCurrentBounds`,
  `IsQCFeasible`.
- `liftACToQC`, `qc_objective_le_ac_objective`, `qc_ell_nonneg`, `convex_isQCFeasible`,
  `qcObjective_convexOn`.
- `exampleTwoBusQC_feasible`, `exampleThreeBusQC_feasible`,
  `exampleThreeBusQC_strict_slack_witness`.

## Source correspondence

- `main2.tex`, Section III (`\label{Overview of QC Relaxation}`,
  eqs. `(2)`–`(5)`).

## Formalization Notes

In `main2.tex:303`, `(5a)` sums generation costs over $i \in \mathcal{N}$ rather than
$k \in \mathcal{G}$; `qcObjective` repairs this to sum over `Gen` (matching `(1a)` and `(10a)`).
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_14463

open PaperLib

/-! ### QC relaxation carrier and real vector space structure -/

section Carrier

/-- Lifted decision vector for the traditional QC relaxation `(5)` of AC OPF, storing generator
active/reactive powers, bus voltages, phase angles, squared-voltage lifts $w_{ii}$, branch flows,
bilinear/trilinear lifts $c_{lm}, s_{lm}$, trigonometric lifts $\widecheck{C}_{lm}$,
$\widecheck{S}_{lm}$, current-magnitude lifts $\ell_{lm}$, and 8-corner convex-hull weights
$\mu_{lm,k}, \gamma_{lm,k}$. -/
@[ext]
structure QCRelaxationPoint (Bus Gen Line : Type*) where
  /-- Active power generation $P_k^g$. -/
  pg : Gen → ℝ
  /-- Reactive power generation $Q_k^g$. -/
  qg : Gen → ℝ
  /-- Bus voltage magnitude $V_i$. -/
  v : Bus → ℝ
  /-- Bus voltage phase angle $\theta_i$. -/
  θ : Bus → ℝ
  /-- Lifted squared voltage magnitude $w_{ii}$. -/
  w : Bus → ℝ
  /-- Sending active power flow $P_{lm}$. -/
  pSend : Line → ℝ
  /-- Sending reactive power flow $Q_{lm}$. -/
  qSend : Line → ℝ
  /-- Receiving active power flow $P_{ml}$. -/
  pRecv : Line → ℝ
  /-- Receiving reactive power flow $Q_{ml}$. -/
  qRecv : Line → ℝ
  /-- Lifted cosine product term $c_{lm}$ representing $V_l V_m \cos\theta_{lm}$. -/
  c : Line → ℝ
  /-- Lifted sine product term $s_{lm}$ representing $V_l V_m \sin\theta_{lm}$. -/
  s : Line → ℝ
  /-- Lifted cosine envelope term $\widecheck{C}_{lm}$. -/
  cLift : Line → ℝ
  /-- Lifted sine envelope term $\widecheck{S}_{lm}$. -/
  sLift : Line → ℝ
  /-- Lifted squared sending current magnitude $\ell_{lm}$. -/
  ell : Line → ℝ
  /-- Extreme-point convex combination weights $\mu_{lm,k}$ for $c_{lm}$. -/
  mu : Line → (Fin 2 × Fin 2 × Fin 2) → ℝ
  /-- Extreme-point convex combination weights $\gamma_{lm,k}$ for $s_{lm}$. -/
  gamma : Line → (Fin 2 × Fin 2 × Fin 2) → ℝ

variable {Bus Gen Line : Type*}

instance : Zero (QCRelaxationPoint Bus Gen Line) where
  zero :=
    { pg := 0, qg := 0, v := 0, θ := 0, w := 0,
      pSend := 0, qSend := 0, pRecv := 0, qRecv := 0,
      c := 0, s := 0, cLift := 0, sLift := 0, ell := 0,
      mu := 0, gamma := 0 }

instance : Add (QCRelaxationPoint Bus Gen Line) where
  add p q :=
    { pg := p.pg + q.pg, qg := p.qg + q.qg, v := p.v + q.v, θ := p.θ + q.θ, w := p.w + q.w,
      pSend := p.pSend + q.pSend, qSend := p.qSend + q.qSend,
      pRecv := p.pRecv + q.pRecv, qRecv := p.qRecv + q.qRecv,
      c := p.c + q.c, s := p.s + q.s, cLift := p.cLift + q.cLift, sLift := p.sLift + q.sLift,
      ell := p.ell + q.ell, mu := p.mu + q.mu, gamma := p.gamma + q.gamma }

instance : Neg (QCRelaxationPoint Bus Gen Line) where
  neg p :=
    { pg := -p.pg, qg := -p.qg, v := -p.v, θ := -p.θ, w := -p.w,
      pSend := -p.pSend, qSend := -p.qSend, pRecv := -p.pRecv, qRecv := -p.qRecv,
      c := -p.c, s := -p.s, cLift := -p.cLift, sLift := -p.sLift, ell := -p.ell,
      mu := -p.mu, gamma := -p.gamma }

instance : Sub (QCRelaxationPoint Bus Gen Line) where
  sub p q :=
    { pg := p.pg - q.pg, qg := p.qg - q.qg, v := p.v - q.v, θ := p.θ - q.θ, w := p.w - q.w,
      pSend := p.pSend - q.pSend, qSend := p.qSend - q.qSend,
      pRecv := p.pRecv - q.pRecv, qRecv := p.qRecv - q.qRecv,
      c := p.c - q.c, s := p.s - q.s, cLift := p.cLift - q.cLift, sLift := p.sLift - q.sLift,
      ell := p.ell - q.ell, mu := p.mu - q.mu, gamma := p.gamma - q.gamma }

instance : SMul ℕ (QCRelaxationPoint Bus Gen Line) where
  smul n p :=
    { pg := n • p.pg, qg := n • p.qg, v := n • p.v, θ := n • p.θ, w := n • p.w,
      pSend := n • p.pSend, qSend := n • p.qSend,
      pRecv := n • p.pRecv, qRecv := n • p.qRecv,
      c := n • p.c, s := n • p.s, cLift := n • p.cLift, sLift := n • p.sLift,
      ell := n • p.ell, mu := n • p.mu, gamma := n • p.gamma }

instance : SMul ℤ (QCRelaxationPoint Bus Gen Line) where
  smul n p :=
    { pg := n • p.pg, qg := n • p.qg, v := n • p.v, θ := n • p.θ, w := n • p.w,
      pSend := n • p.pSend, qSend := n • p.qSend,
      pRecv := n • p.pRecv, qRecv := n • p.qRecv,
      c := n • p.c, s := n • p.s, cLift := n • p.cLift, sLift := n • p.sLift,
      ell := n • p.ell, mu := n • p.mu, gamma := n • p.gamma }

instance : SMul ℝ (QCRelaxationPoint Bus Gen Line) where
  smul a p :=
    { pg := a • p.pg, qg := a • p.qg, v := a • p.v, θ := a • p.θ, w := a • p.w,
      pSend := a • p.pSend, qSend := a • p.qSend,
      pRecv := a • p.pRecv, qRecv := a • p.qRecv,
      c := a • p.c, s := a • p.s, cLift := a • p.cLift, sLift := a • p.sLift,
      ell := a • p.ell, mu := a • p.mu, gamma := a • p.gamma }

instance : AddCommGroup (QCRelaxationPoint Bus Gen Line) where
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

instance : Module ℝ (QCRelaxationPoint Bus Gen Line) where
  one_smul a := by ext <;> exact one_smul ℝ _
  mul_smul r s a := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r s a := by ext <;> exact add_smul r s _
  zero_smul a := by ext <;> exact zero_smul ℝ _

@[simp] lemma qcPoint_add_pg (p q : QCRelaxationPoint Bus Gen Line) (k : Gen) :
    (p + q).pg k = p.pg k + q.pg k := rfl
@[simp] lemma qcPoint_add_qg (p q : QCRelaxationPoint Bus Gen Line) (k : Gen) :
    (p + q).qg k = p.qg k + q.qg k := rfl
@[simp] lemma qcPoint_add_v (p q : QCRelaxationPoint Bus Gen Line) (i : Bus) :
    (p + q).v i = p.v i + q.v i := rfl
@[simp] lemma qcPoint_add_θ (p q : QCRelaxationPoint Bus Gen Line) (i : Bus) :
    (p + q).θ i = p.θ i + q.θ i := rfl
@[simp] lemma qcPoint_add_w (p q : QCRelaxationPoint Bus Gen Line) (i : Bus) :
    (p + q).w i = p.w i + q.w i := rfl
@[simp] lemma qcPoint_add_pSend (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).pSend e = p.pSend e + q.pSend e := rfl
@[simp] lemma qcPoint_add_qSend (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).qSend e = p.qSend e + q.qSend e := rfl
@[simp] lemma qcPoint_add_pRecv (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).pRecv e = p.pRecv e + q.pRecv e := rfl
@[simp] lemma qcPoint_add_qRecv (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).qRecv e = p.qRecv e + q.qRecv e := rfl
@[simp] lemma qcPoint_add_c (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).c e = p.c e + q.c e := rfl
@[simp] lemma qcPoint_add_s (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).s e = p.s e + q.s e := rfl
@[simp] lemma qcPoint_add_cLift (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).cLift e = p.cLift e + q.cLift e := rfl
@[simp] lemma qcPoint_add_sLift (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).sLift e = p.sLift e + q.sLift e := rfl
@[simp] lemma qcPoint_add_ell (p q : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (p + q).ell e = p.ell e + q.ell e := rfl
@[simp] lemma qcPoint_add_mu (p q : QCRelaxationPoint Bus Gen Line) (e : Line)
    (k : Fin 2 × Fin 2 × Fin 2) : (p + q).mu e k = p.mu e k + q.mu e k := rfl
@[simp] lemma qcPoint_add_gamma (p q : QCRelaxationPoint Bus Gen Line) (e : Line)
    (k : Fin 2 × Fin 2 × Fin 2) : (p + q).gamma e k = p.gamma e k + q.gamma e k := rfl

@[simp] lemma qcPoint_smul_pg (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (k : Gen) :
    (a • p).pg k = a * p.pg k := rfl
@[simp] lemma qcPoint_smul_qg (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (k : Gen) :
    (a • p).qg k = a * p.qg k := rfl
@[simp] lemma qcPoint_smul_v (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (i : Bus) :
    (a • p).v i = a * p.v i := rfl
@[simp] lemma qcPoint_smul_θ (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (i : Bus) :
    (a • p).θ i = a * p.θ i := rfl
@[simp] lemma qcPoint_smul_w (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (i : Bus) :
    (a • p).w i = a * p.w i := rfl
@[simp] lemma qcPoint_smul_pSend (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).pSend e = a * p.pSend e := rfl
@[simp] lemma qcPoint_smul_qSend (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).qSend e = a * p.qSend e := rfl
@[simp] lemma qcPoint_smul_pRecv (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).pRecv e = a * p.pRecv e := rfl
@[simp] lemma qcPoint_smul_qRecv (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).qRecv e = a * p.qRecv e := rfl
@[simp] lemma qcPoint_smul_c (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).c e = a * p.c e := rfl
@[simp] lemma qcPoint_smul_s (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).s e = a * p.s e := rfl
@[simp] lemma qcPoint_smul_cLift (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).cLift e = a * p.cLift e := rfl
@[simp] lemma qcPoint_smul_sLift (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).sLift e = a * p.sLift e := rfl
@[simp] lemma qcPoint_smul_ell (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line) :
    (a • p).ell e = a * p.ell e := rfl
@[simp] lemma qcPoint_smul_mu (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line)
    (k : Fin 2 × Fin 2 × Fin 2) : (a • p).mu e k = a * p.mu e k := rfl
@[simp] lemma qcPoint_smul_gamma (a : ℝ) (p : QCRelaxationPoint Bus Gen Line) (e : Line)
    (k : Fin 2 × Fin 2 × Fin 2) : (a • p).gamma e k = a * p.gamma e k := rfl

end Carrier

/-! ### QC relaxation objective and feasibility system `(5)` -/

section FeasibilityDefs

variable {Bus Gen Line : Type*}

/-- Branch phase angle difference $\theta_{lm} = \theta_l - \theta_m$ for a `QCRelaxationPoint`. -/
def qcThetaDiff (net : PowerNetwork Bus Gen Line) (pt : QCRelaxationPoint Bus Gen Line)
    (e : Line) : ℝ :=
  pt.θ (net.fromBus e) - pt.θ (net.toBus e)

/-- Definitional equality for `qcThetaDiff`. -/
lemma qcThetaDiff_def (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) (e : Line) :
    qcThetaDiff net pt e = pt.θ (net.fromBus e) - pt.θ (net.toBus e) := rfl

/-- Evaluation formula for `qcThetaDiff`. -/
@[simp, grind =] lemma qcThetaDiff_apply (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) (e : Line) :
    qcThetaDiff net pt e = pt.θ (net.fromBus e) - pt.θ (net.toBus e) := rfl

/-- Quadratic generation cost objective `(5a)` for a `QCRelaxationPoint`. -/
def qcObjective [Fintype Gen] (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) : ℝ :=
  ∑ k : Gen, (net.c2 k * (pt.pg k) ^ 2 + net.c1 k * pt.pg k + net.c0 k)

/-- Definitional equality for `qcObjective`. -/
lemma qcObjective_def [Fintype Gen] (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    qcObjective net pt =
      ∑ k : Gen, (net.c2 k * (pt.pg k) ^ 2 + net.c1 k * pt.pg k + net.c0 k) := rfl

/-- Linearized QC branch power flow equations (`(5e)`–`(5h)`) replacing $V_l^2, V_m^2$ by
$w_{ll}, w_{mm}$ and trigonometric products by $c_{lm}, s_{lm}$. -/
def IsQCLineFlowEquations (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    pt.pSend e = net.gLine e * pt.w l - net.gLine e * pt.c e - net.bLine e * pt.s e ∧
    pt.qSend e = -(net.bLine e + net.bcLine e / 2) * pt.w l +
      net.bLine e * pt.c e - net.gLine e * pt.s e ∧
    pt.pRecv e = net.gLine e * pt.w m - net.gLine e * pt.c e + net.bLine e * pt.s e ∧
    pt.qRecv e = -(net.bLine e + net.bcLine e / 2) * pt.w m +
      net.bLine e * pt.c e + net.gLine e * pt.s e

/-- Definitional equality for `IsQCLineFlowEquations`. -/
lemma isQCLineFlowEquations_def (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCLineFlowEquations net pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        pt.pSend e = net.gLine e * pt.w l - net.gLine e * pt.c e - net.bLine e * pt.s e ∧
        pt.qSend e = -(net.bLine e + net.bcLine e / 2) * pt.w l +
          net.bLine e * pt.c e - net.gLine e * pt.s e ∧
        pt.pRecv e = net.gLine e * pt.w m - net.gLine e * pt.c e + net.bLine e * pt.s e ∧
        pt.qRecv e = -(net.bLine e + net.bcLine e / 2) * pt.w m +
          net.bLine e * pt.c e + net.gLine e * pt.s e) := rfl

/-- Logical equivalence unfolding `IsQCLineFlowEquations`. -/
@[simp, grind =] lemma isQCLineFlowEquations_iff (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCLineFlowEquations net pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        pt.pSend e = net.gLine e * pt.w l - net.gLine e * pt.c e - net.bLine e * pt.s e ∧
        pt.qSend e = -(net.bLine e + net.bcLine e / 2) * pt.w l +
          net.bLine e * pt.c e - net.gLine e * pt.s e ∧
        pt.pRecv e = net.gLine e * pt.w m - net.gLine e * pt.c e + net.bLine e * pt.s e ∧
        pt.qRecv e = -(net.bLine e + net.bcLine e / 2) * pt.w m +
          net.bLine e * pt.c e + net.gLine e * pt.s e :=
  Iff.rfl

/-- QC trigonometric envelope, 8-corner extreme-point trilinear convex-hull, and marginal linking
constraints (`(5j)`–`(5k)`, `(5n)`). -/
def IsQCTrilinearLinking (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := net.thetaMin e
    let θHi := net.thetaMax e
    let δθ := qcThetaDiff net pt e
    Optimization.InQCCosEnvelope θLo θHi δθ (pt.cLift e) ∧
    Optimization.InQCSinEnvelope θLo θHi δθ (pt.sLift e) ∧
    (∀ k, 0 ≤ pt.mu e k) ∧ (∑ k, pt.mu e k = 1) ∧
    (∑ k, pt.mu e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
      (net.vmin m) (net.vmax m) (Optimization.qcCosMin θLo θHi)
      (Optimization.qcCosMax θLo θHi) k = (pt.v l, pt.v m, pt.cLift e, pt.c e)) ∧
    (∀ k, 0 ≤ pt.gamma e k) ∧ (∑ k, pt.gamma e k = 1) ∧
    (∑ k, pt.gamma e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
      (net.vmin m) (net.vmax m) (Optimization.qcSinMin θLo θHi)
      (Optimization.qcSinMax θLo θHi) k = (pt.v l, pt.v m, pt.sLift e, pt.s e)) ∧
    (∑ p : Fin 2 × Fin 2,
      ((∑ r : Fin 2, pt.mu e (p.1, p.2, r)) - (∑ r : Fin 2, pt.gamma e (p.1, p.2, r))) *
        (Optimization.boxEndpoint (net.vmin l) (net.vmax l) p.1 *
          Optimization.boxEndpoint (net.vmin m) (net.vmax m) p.2) = 0)

/-- Definitional equality for `IsQCTrilinearLinking`. -/
lemma isQCTrilinearLinking_def (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCTrilinearLinking net pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let θLo := net.thetaMin e
        let θHi := net.thetaMax e
        let δθ := qcThetaDiff net pt e
        Optimization.InQCCosEnvelope θLo θHi δθ (pt.cLift e) ∧
        Optimization.InQCSinEnvelope θLo θHi δθ (pt.sLift e) ∧
        (∀ k, 0 ≤ pt.mu e k) ∧ (∑ k, pt.mu e k = 1) ∧
        (∑ k, pt.mu e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (Optimization.qcCosMin θLo θHi)
          (Optimization.qcCosMax θLo θHi) k = (pt.v l, pt.v m, pt.cLift e, pt.c e)) ∧
        (∀ k, 0 ≤ pt.gamma e k) ∧ (∑ k, pt.gamma e k = 1) ∧
        (∑ k, pt.gamma e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (Optimization.qcSinMin θLo θHi)
          (Optimization.qcSinMax θLo θHi) k = (pt.v l, pt.v m, pt.sLift e, pt.s e)) ∧
        (∑ p : Fin 2 × Fin 2,
          ((∑ r : Fin 2, pt.mu e (p.1, p.2, r)) - (∑ r : Fin 2, pt.gamma e (p.1, p.2, r))) *
            (Optimization.boxEndpoint (net.vmin l) (net.vmax l) p.1 *
              Optimization.boxEndpoint (net.vmin m) (net.vmax m) p.2) = 0)) := rfl

/-- Logical equivalence unfolding `IsQCTrilinearLinking`. -/
@[simp, grind =] lemma isQCTrilinearLinking_iff (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCTrilinearLinking net pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let θLo := net.thetaMin e
        let θHi := net.thetaMax e
        let δθ := qcThetaDiff net pt e
        Optimization.InQCCosEnvelope θLo θHi δθ (pt.cLift e) ∧
        Optimization.InQCSinEnvelope θLo θHi δθ (pt.sLift e) ∧
        (∀ k, 0 ≤ pt.mu e k) ∧ (∑ k, pt.mu e k = 1) ∧
        (∑ k, pt.mu e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (Optimization.qcCosMin θLo θHi)
          (Optimization.qcCosMax θLo θHi) k = (pt.v l, pt.v m, pt.cLift e, pt.c e)) ∧
        (∀ k, 0 ≤ pt.gamma e k) ∧ (∑ k, pt.gamma e k = 1) ∧
        (∑ k, pt.gamma e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (Optimization.qcSinMin θLo θHi)
          (Optimization.qcSinMax θLo θHi) k = (pt.v l, pt.v m, pt.sLift e, pt.s e)) ∧
        (∑ p : Fin 2 × Fin 2,
          ((∑ r : Fin 2, pt.mu e (p.1, p.2, r)) - (∑ r : Fin 2, pt.gamma e (p.1, p.2, r))) *
            (Optimization.boxEndpoint (net.vmin l) (net.vmax l) p.1 *
              Optimization.boxEndpoint (net.vmin m) (net.vmax m) p.2) = 0) :=
  Iff.rfl

/-- Sending-end squared current magnitude constraints `(5l)`–`(5m)` for `QCRelaxationPoint`. -/
def IsQCCurrentBounds (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ pt.w l * pt.ell e ∧
    pt.ell e = (net.yMag e ^ 2 - net.bcLine e ^ 2 / 4) * pt.w l +
      net.yMag e ^ 2 * pt.w m - 2 * net.yMag e ^ 2 * pt.c e - net.bcLine e * pt.qSend e

/-- Definitional equality for `IsQCCurrentBounds`. -/
lemma isQCCurrentBounds_def (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCCurrentBounds net pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ pt.w l * pt.ell e ∧
        pt.ell e = (net.yMag e ^ 2 - net.bcLine e ^ 2 / 4) * pt.w l +
          net.yMag e ^ 2 * pt.w m - 2 * net.yMag e ^ 2 * pt.c e -
          net.bcLine e * pt.qSend e) := rfl

/-- Logical equivalence unfolding `IsQCCurrentBounds`. -/
@[simp, grind =] lemma isQCCurrentBounds_iff (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCCurrentBounds net pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ pt.w l * pt.ell e ∧
        pt.ell e = (net.yMag e ^ 2 - net.bcLine e ^ 2 / 4) * pt.w l +
          net.yMag e ^ 2 * pt.w m - 2 * net.yMag e ^ 2 * pt.c e -
          net.bcLine e * pt.qSend e :=
  Iff.rfl

section FiniteFeasibility

variable [DecidableEq Bus] [Fintype Gen] [Fintype Line]

/-- Nodal active and reactive power balance equations (`(5b)`–`(5c)`) in the QC relaxation. -/
def IsQCPowerFlowBalance (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) : Prop :=
  ∀ i : Bus,
    busGenSum net pt.pg i - net.pd i =
      net.gSh i * pt.w i + busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
    busGenSum net pt.qg i - net.qd i =
      -net.bSh i * pt.w i + busSendSum net pt.qSend i + busRecvSum net pt.qRecv i

/-- Definitional equality for `IsQCPowerFlowBalance`. -/
lemma isQCPowerFlowBalance_def (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCPowerFlowBalance net pt =
      (∀ i : Bus,
        busGenSum net pt.pg i - net.pd i =
          net.gSh i * pt.w i + busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - net.qd i =
          -net.bSh i * pt.w i + busSendSum net pt.qSend i +
            busRecvSum net pt.qRecv i) := rfl

/-- Logical equivalence unfolding `IsQCPowerFlowBalance`. -/
@[simp, grind =] lemma isQCPowerFlowBalance_iff (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCPowerFlowBalance net pt ↔
      ∀ i : Bus,
        busGenSum net pt.pg i - net.pd i =
          net.gSh i * pt.w i + busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - net.qd i =
          -net.bSh i * pt.w i + busSendSum net pt.qSend i +
            busRecvSum net pt.qRecv i :=
  Iff.rfl

/-- Full traditional QC relaxation feasibility predicate `(5b)`–`(5o)`. -/
def IsQCFeasible (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) : Prop :=
  IsQCPowerFlowBalance net pt ∧
  (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
    Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
  (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
  (∀ k : Gen, net.pgMin k ≤ pt.pg k ∧ pt.pg k ≤ net.pgMax k ∧
    net.qgMin k ≤ pt.qg k ∧ pt.qg k ≤ net.qgMax k) ∧
  (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
  (∀ e : Line, net.thetaMin e ≤ qcThetaDiff net pt e ∧ qcThetaDiff net pt e ≤ net.thetaMax e) ∧
  IsQCLineFlowEquations net pt ∧
  (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
    pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
  IsQCTrilinearLinking net pt ∧
  IsQCCurrentBounds net pt

/-- Definitional equality for `IsQCFeasible`. -/
lemma isQCFeasible_def (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCFeasible net pt =
      (IsQCPowerFlowBalance net pt ∧
      (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
        Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen, net.pgMin k ≤ pt.pg k ∧ pt.pg k ≤ net.pgMax k ∧
        net.qgMin k ≤ pt.qg k ∧ pt.qg k ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ qcThetaDiff net pt e ∧
        qcThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsQCLineFlowEquations net pt ∧
      (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
        pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
      IsQCTrilinearLinking net pt ∧
      IsQCCurrentBounds net pt) := rfl

/-- Logical equivalence unfolding `IsQCFeasible`. -/
@[simp, grind =] lemma isQCFeasible_iff (net : PowerNetwork Bus Gen Line)
    (pt : QCRelaxationPoint Bus Gen Line) :
    IsQCFeasible net pt ↔
      IsQCPowerFlowBalance net pt ∧
      (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
        Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen, net.pgMin k ≤ pt.pg k ∧ pt.pg k ≤ net.pgMax k ∧
        net.qgMin k ≤ pt.qg k ∧ pt.qg k ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ qcThetaDiff net pt e ∧
        qcThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsQCLineFlowEquations net pt ∧
      (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
        pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
      IsQCTrilinearLinking net pt ∧
      IsQCCurrentBounds net pt :=
  Iff.rfl

end FiniteFeasibility

end FeasibilityDefs

/-! ### Lifting AC OPF solutions, current nonnegativity, and full QC convexity -/

section SoundnessAndConvexity

variable {Bus Gen Line : Type*}

private lemma intervalWeight_nonneg {a b x : ℝ} (hx : x ∈ Set.Icc a b) (i : Fin 2) :
    0 ≤ (if a < b then (if i = 0 then (b - x) / (b - a) else (x - a) / (b - a))
      else (if i = 0 then 1 else 0)) := by
  by_cases hlt : a < b
  · fin_cases i
    · simpa [hlt] using div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hlt).le
    · simpa [hlt] using div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
  · fin_cases i <;> simp [hlt]

private lemma intervalWeight_sum (a b x : ℝ) :
    ∑ i : Fin 2,
      (if a < b then (if i = 0 then (b - x) / (b - a) else (x - a) / (b - a))
        else (if i = 0 then 1 else 0)) = 1 := by
  rw [Fin.sum_univ_two]
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte, Fin.isValue]
    have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp
    ring
  · simp [hlt]

private lemma intervalWeight_mul_sum {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    ∑ i : Fin 2,
      (if a < b then (if i = 0 then (b - x) / (b - a) else (x - a) / (b - a))
        else (if i = 0 then 1 else 0)) * Optimization.boxEndpoint a b i = x := by
  rw [Fin.sum_univ_two, Optimization.boxEndpoint_zero, Optimization.boxEndpoint_one]
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte, Fin.isValue]
    have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp
    ring
  · obtain rfl : a = b := le_antisymm hab (not_lt.mp hlt)
    have hx_eq : x = a := le_antisymm hx.2 hx.1
    simp [hx_eq]

private lemma cos_mem_inQCCosEnvelope_of_le {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxle : xLo ≤ xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Optimization.InQCCosEnvelope xLo xHi x (Real.cos x) := by
  rcases hxle.eq_or_lt with rfl | hxlt
  · obtain rfl : x = xLo := le_antisymm hx.2 hx.1
    rw [Optimization.inQCCosEnvelope_iff]
    refine ⟨by simp, ?_⟩
    rw [max_self]
    by_cases hx0 : x = 0
    · simp [hx0]
    · rw [Real.cos_abs, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hx0)]
      linarith
  · exact Optimization.cos_mem_inQCCosEnvelope hxLo hxlt hxHi hx

private lemma sin_mem_inQCSinEnvelope_of_le {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxle : xLo ≤ xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Optimization.InQCSinEnvelope xLo xHi x (Real.sin x) := by
  rcases hxle.eq_or_lt with rfl | hxlt
  · obtain rfl : x = xLo := le_antisymm hx.2 hx.1
    rw [Optimization.inQCSinEnvelope_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    obtain rfl : x = 0 := le_antisymm h1 h2
    simp
  · exact Optimization.sin_mem_inQCSinEnvelope hxLo hxlt hxHi hx

private lemma qcCosMin_le_cos_of_le {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxle : xLo ≤ xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Optimization.qcCosMin xLo xHi ≤ Real.cos x := by
  rcases hxle.eq_or_lt with rfl | hxlt
  · obtain rfl : x = xLo := le_antisymm hx.2 hx.1
    rw [Optimization.qcCosMin_def, min_self]
  · exact Optimization.qcCosMin_le_cos hxLo hxlt hxHi hx

private lemma cos_le_qcCosMax_of_le {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxle : xLo ≤ xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Real.cos x ≤ Optimization.qcCosMax xLo xHi := by
  rcases hxle.eq_or_lt with rfl | hxlt
  · obtain rfl : x = xLo := le_antisymm hx.2 hx.1
    rw [Optimization.qcCosMax_def]
    split_ifs with h0 hpos
    · obtain rfl : x = 0 := le_antisymm h0.1 h0.2
      simp
    · rw [max_self, Real.cos_abs, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')]
      linarith
    · have hx0 : x ≠ 0 := fun h ↦ h0 ⟨h.le, h.ge⟩
      rw [max_self, Real.cos_abs, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hx0)]
      linarith
  · exact Optimization.cos_le_qcCosMax hxLo hxlt hxHi hx

private lemma qcSinMin_le_sin_of_le {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxle : xLo ≤ xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Optimization.qcSinMin xLo xHi ≤ Real.sin x := by
  rcases hxle.eq_or_lt with rfl | hxlt
  · obtain rfl : x = xLo := le_antisymm hx.2 hx.1
    rw [Optimization.qcSinMin_def]
    split_ifs with h0
    · obtain rfl : x = 0 := le_antisymm h0.1 h0.2
      simp
    · exact le_rfl
  · exact Optimization.qcSinMin_le_sin hxLo hxlt hxHi hx

private lemma sin_le_qcSinMax_of_le {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxle : xLo ≤ xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Real.sin x ≤ Optimization.qcSinMax xLo xHi := by
  rcases hxle.eq_or_lt with rfl | hxlt
  · obtain rfl : x = xLo := le_antisymm hx.2 hx.1
    rw [Optimization.qcSinMax_def]
    split_ifs with h0
    · obtain rfl : x = 0 := le_antisymm h0.1 h0.2
      simp
    · exact le_rfl
  · exact Optimization.sin_le_qcSinMax hxLo hxlt hxHi hx

/-- Canonical lifting of a polar AC OPF point `pt` to a `QCRelaxationPoint` on `net`, setting
`w_i = V_i^2`, `c_{lm} = V_l V_m \cos\theta_{lm}`, `s_{lm} = V_l V_m \sin\theta_{lm}`,
`\widecheck{C}_{lm} = \cos\theta_{lm}`, `\widecheck{S}_{lm} = \sin\theta_{lm}`, exact sending
current magnitude `\ell_{lm}`, and factorized 8-corner extreme-point weights sharing `(w_l, w_m)`.
-/
noncomputable def liftACToQC (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) : QCRelaxationPoint Bus Gen Line where
  pg := pt.pg
  qg := pt.qg
  v := pt.v
  θ := pt.θ
  w := fun i ↦ (pt.v i) ^ 2
  pSend := pt.pSend
  qSend := pt.qSend
  pRecv := pt.pRecv
  qRecv := pt.qRecv
  c := fun e ↦ pt.v (net.fromBus e) * pt.v (net.toBus e) * Real.cos (acThetaDiff net pt e)
  s := fun e ↦ pt.v (net.fromBus e) * pt.v (net.toBus e) * Real.sin (acThetaDiff net pt e)
  cLift := fun e ↦ Real.cos (acThetaDiff net pt e)
  sLift := fun e ↦ Real.sin (acThetaDiff net pt e)
  ell := fun e ↦
    let l := net.fromBus e
    let m := net.toBus e
    let c := pt.v l * pt.v m * Real.cos (acThetaDiff net pt e)
    (net.yMag e ^ 2 - net.bcLine e ^ 2 / 4) * (pt.v l) ^ 2 + net.yMag e ^ 2 * (pt.v m) ^ 2 -
      2 * net.yMag e ^ 2 * c - net.bcLine e * pt.qSend e
  mu := fun e k ↦
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := net.thetaMin e
    let θHi := net.thetaMax e
    let wL : Fin 2 → ℝ := fun i ↦
      if net.vmin l < net.vmax l then
        (if i = 0 then (net.vmax l - pt.v l) / (net.vmax l - net.vmin l)
          else (pt.v l - net.vmin l) / (net.vmax l - net.vmin l))
      else (if i = 0 then 1 else 0)
    let wM : Fin 2 → ℝ := fun j ↦
      if net.vmin m < net.vmax m then
        (if j = 0 then (net.vmax m - pt.v m) / (net.vmax m - net.vmin m)
          else (pt.v m - net.vmin m) / (net.vmax m - net.vmin m))
      else (if j = 0 then 1 else 0)
    let cLo := Optimization.qcCosMin θLo θHi
    let cHi := Optimization.qcCosMax θLo θHi
    let αC : Fin 2 → ℝ := fun r ↦
      if cLo < cHi then
        (if r = 0 then (cHi - Real.cos (acThetaDiff net pt e)) / (cHi - cLo)
          else (Real.cos (acThetaDiff net pt e) - cLo) / (cHi - cLo))
      else (if r = 0 then 1 else 0)
    wL k.1 * wM k.2.1 * αC k.2.2
  gamma := fun e k ↦
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := net.thetaMin e
    let θHi := net.thetaMax e
    let wL : Fin 2 → ℝ := fun i ↦
      if net.vmin l < net.vmax l then
        (if i = 0 then (net.vmax l - pt.v l) / (net.vmax l - net.vmin l)
          else (pt.v l - net.vmin l) / (net.vmax l - net.vmin l))
      else (if i = 0 then 1 else 0)
    let wM : Fin 2 → ℝ := fun j ↦
      if net.vmin m < net.vmax m then
        (if j = 0 then (net.vmax m - pt.v m) / (net.vmax m - net.vmin m)
          else (pt.v m - net.vmin m) / (net.vmax m - net.vmin m))
      else (if j = 0 then 1 else 0)
    let sLo := Optimization.qcSinMin θLo θHi
    let sHi := Optimization.qcSinMax θLo θHi
    let αS : Fin 2 → ℝ := fun r ↦
      if sLo < sHi then
        (if r = 0 then (sHi - Real.sin (acThetaDiff net pt e)) / (sHi - sLo)
          else (Real.sin (acThetaDiff net pt e) - sLo) / (sHi - sLo))
      else (if r = 0 then 1 else 0)
    wL k.1 * wM k.2.1 * αS k.2.2

@[simp, grind =] lemma liftACToQC_pg (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (k : Gen) :
    (liftACToQC net pt).pg k = pt.pg k := rfl
@[simp, grind =] lemma liftACToQC_qg (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (k : Gen) :
    (liftACToQC net pt).qg k = pt.qg k := rfl
@[simp, grind =] lemma liftACToQC_v (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToQC net pt).v i = pt.v i := rfl
@[simp, grind =] lemma liftACToQC_θ (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToQC net pt).θ i = pt.θ i := rfl
@[simp, grind =] lemma liftACToQC_w (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToQC net pt).w i = (pt.v i) ^ 2 := rfl
@[simp, grind =] lemma liftACToQC_pSend (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).pSend e = pt.pSend e := rfl
@[simp, grind =] lemma liftACToQC_qSend (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).qSend e = pt.qSend e := rfl
@[simp, grind =] lemma liftACToQC_pRecv (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).pRecv e = pt.pRecv e := rfl
@[simp, grind =] lemma liftACToQC_qRecv (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).qRecv e = pt.qRecv e := rfl
@[simp, grind =] lemma liftACToQC_c (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).c e =
      pt.v (net.fromBus e) * pt.v (net.toBus e) * Real.cos (acThetaDiff net pt e) := rfl
@[simp, grind =] lemma liftACToQC_s (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).s e =
      pt.v (net.fromBus e) * pt.v (net.toBus e) * Real.sin (acThetaDiff net pt e) := rfl
@[simp, grind =] lemma liftACToQC_cLift (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).cLift e = Real.cos (acThetaDiff net pt e) := rfl
@[simp, grind =] lemma liftACToQC_sLift (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).sLift e = Real.sin (acThetaDiff net pt e) := rfl
@[simp, grind =] lemma liftACToQC_ell (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToQC net pt).ell e =
      (net.yMag e ^ 2 - net.bcLine e ^ 2 / 4) * (pt.v (net.fromBus e)) ^ 2 +
        net.yMag e ^ 2 * (pt.v (net.toBus e)) ^ 2 -
        2 * net.yMag e ^ 2 *
          (pt.v (net.fromBus e) * pt.v (net.toBus e) * Real.cos (acThetaDiff net pt e)) -
        net.bcLine e * pt.qSend e := rfl

private lemma liftACToQC_trilinear_e {Bus Gen Line : Type*}
    {net : PowerNetwork Bus Gen Line} {pt : ACOperatingPoint Bus Gen Line}
    (hwf : net.IsWellFormed)
    (hθ : ∀ e : Line, -(Real.pi / 2) ≤ net.thetaMin e ∧ net.thetaMax e ≤ Real.pi / 2)
    (hv : ∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i)
    (hδθ : ∀ e : Line, net.thetaMin e ≤ acThetaDiff net pt e ∧
      acThetaDiff net pt e ≤ net.thetaMax e) (e : Line) :
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := net.thetaMin e
    let θHi := net.thetaMax e
    let q := liftACToQC net pt
    Optimization.InQCCosEnvelope θLo θHi (qcThetaDiff net q e) (q.cLift e) ∧
    Optimization.InQCSinEnvelope θLo θHi (qcThetaDiff net q e) (q.sLift e) ∧
    (∀ k, 0 ≤ q.mu e k) ∧ (∑ k, q.mu e k = 1) ∧
    (∑ k, q.mu e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
      (net.vmin m) (net.vmax m) (Optimization.qcCosMin θLo θHi)
      (Optimization.qcCosMax θLo θHi) k = (q.v l, q.v m, q.cLift e, q.c e)) ∧
    (∀ k, 0 ≤ q.gamma e k) ∧ (∑ k, q.gamma e k = 1) ∧
    (∑ k, q.gamma e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
      (net.vmin m) (net.vmax m) (Optimization.qcSinMin θLo θHi)
      (Optimization.qcSinMax θLo θHi) k = (q.v l, q.v m, q.sLift e, q.s e)) ∧
    (∑ p : Fin 2 × Fin 2,
      ((∑ r : Fin 2, q.mu e (p.1, p.2, r)) - (∑ r : Fin 2, q.gamma e (p.1, p.2, r))) *
        (Optimization.boxEndpoint (net.vmin l) (net.vmax l) p.1 *
          Optimization.boxEndpoint (net.vmin m) (net.vmax m) p.2) = 0) := by
  dsimp only
  set l := net.fromBus e
  set m := net.toBus e
  set θLo := net.thetaMin e
  set θHi := net.thetaMax e
  set x := acThetaDiff net pt e
  have hvl_bds := (hwf.1 l).2
  have hvm_bds := (hwf.1 m).2
  have hθ_bds := (hwf.2.2 e).2.2.2.2
  have hθpi := hθ e
  have hcos_mem := cos_mem_inQCCosEnvelope_of_le hθpi.1 hθ_bds hθpi.2 (hδθ e)
  have hsin_mem := sin_mem_inQCSinEnvelope_of_le hθpi.1 hθ_bds hθpi.2 (hδθ e)
  have hc_mem : Real.cos x ∈ Set.Icc (Optimization.qcCosMin θLo θHi)
      (Optimization.qcCosMax θLo θHi) :=
    ⟨qcCosMin_le_cos_of_le hθpi.1 hθ_bds hθpi.2 (hδθ e),
      cos_le_qcCosMax_of_le hθpi.1 hθ_bds hθpi.2 (hδθ e)⟩
  have hs_mem : Real.sin x ∈ Set.Icc (Optimization.qcSinMin θLo θHi)
      (Optimization.qcSinMax θLo θHi) :=
    ⟨qcSinMin_le_sin_of_le hθpi.1 hθ_bds hθpi.2 (hδθ e),
      sin_le_qcSinMax_of_le hθpi.1 hθ_bds hθpi.2 (hδθ e)⟩
  have hc_le : Optimization.qcCosMin θLo θHi ≤ Optimization.qcCosMax θLo θHi :=
    hc_mem.1.trans hc_mem.2
  have hs_le : Optimization.qcSinMin θLo θHi ≤ Optimization.qcSinMax θLo θHi :=
    hs_mem.1.trans hs_mem.2
  let wL : Fin 2 → ℝ := fun i ↦
    if net.vmin l < net.vmax l then
      (if i = 0 then (net.vmax l - pt.v l) / (net.vmax l - net.vmin l)
        else (pt.v l - net.vmin l) / (net.vmax l - net.vmin l))
    else (if i = 0 then 1 else 0)
  let wM : Fin 2 → ℝ := fun j ↦
    if net.vmin m < net.vmax m then
      (if j = 0 then (net.vmax m - pt.v m) / (net.vmax m - net.vmin m)
        else (pt.v m - net.vmin m) / (net.vmax m - net.vmin m))
    else (if j = 0 then 1 else 0)
  let αC : Fin 2 → ℝ := fun r ↦
    if Optimization.qcCosMin θLo θHi < Optimization.qcCosMax θLo θHi then
      (if r = 0 then (Optimization.qcCosMax θLo θHi - Real.cos x) /
          (Optimization.qcCosMax θLo θHi - Optimization.qcCosMin θLo θHi)
        else (Real.cos x - Optimization.qcCosMin θLo θHi) /
          (Optimization.qcCosMax θLo θHi - Optimization.qcCosMin θLo θHi))
    else (if r = 0 then 1 else 0)
  let αS : Fin 2 → ℝ := fun r ↦
    if Optimization.qcSinMin θLo θHi < Optimization.qcSinMax θLo θHi then
      (if r = 0 then (Optimization.qcSinMax θLo θHi - Real.sin x) /
          (Optimization.qcSinMax θLo θHi - Optimization.qcSinMin θLo θHi)
        else (Real.sin x - Optimization.qcSinMin θLo θHi) /
          (Optimization.qcSinMax θLo θHi - Optimization.qcSinMin θLo θHi))
    else (if r = 0 then 1 else 0)
  have hwL0 : ∀ i, 0 ≤ wL i := fun i ↦ intervalWeight_nonneg (hv l) i
  have hwM0 : ∀ j, 0 ≤ wM j := fun j ↦ intervalWeight_nonneg (hv m) j
  have hαC0 : ∀ r, 0 ≤ αC r := fun r ↦ intervalWeight_nonneg hc_mem r
  have hαS0 : ∀ r, 0 ≤ αS r := fun r ↦ intervalWeight_nonneg hs_mem r
  have hwL1 : ∑ i, wL i = 1 := intervalWeight_sum _ _ _
  have hwM1 : ∑ j, wM j = 1 := intervalWeight_sum _ _ _
  have hαC1 : ∑ r, αC r = 1 := intervalWeight_sum _ _ _
  have hαS1 : ∑ r, αS r = 1 := intervalWeight_sum _ _ _
  have hwLx : ∑ i, wL i * Optimization.boxEndpoint (net.vmin l) (net.vmax l) i = pt.v l :=
    intervalWeight_mul_sum hvl_bds (hv l)
  have hwMx : ∑ j, wM j * Optimization.boxEndpoint (net.vmin m) (net.vmax m) j = pt.v m :=
    intervalWeight_mul_sum hvm_bds (hv m)
  have hαCx : ∑ r, αC r * Optimization.boxEndpoint (Optimization.qcCosMin θLo θHi)
      (Optimization.qcCosMax θLo θHi) r = Real.cos x :=
    intervalWeight_mul_sum hc_le hc_mem
  have hαSx : ∑ r, αS r * Optimization.boxEndpoint (Optimization.qcSinMin θLo θHi)
      (Optimization.qcSinMax θLo θHi) r = Real.sin x :=
    intervalWeight_mul_sum hs_le hs_mem
  have hmu_eq : ∀ i j r, (liftACToQC net pt).mu e (i, j, r) = wL i * wM j * αC r :=
    fun _ _ _ ↦ rfl
  have hgamma_eq : ∀ i j r, (liftACToQC net pt).gamma e (i, j, r) = wL i * wM j * αS r :=
    fun _ _ _ ↦ rfl
  have hsum_one : ∀ {f g h : Fin 2 → ℝ},
      (∑ i, f i = 1) → (∑ j, g j = 1) → (∑ r, h r = 1) →
      ∑ k : Fin 2 × Fin 2 × Fin 2, f k.1 * g k.2.1 * h k.2.2 = 1 := by
    intro f g h hf hg hh
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hh, mul_one, ← Finset.mul_sum, hg, mul_one,
      hf]
  have hθ_eq : qcThetaDiff net (liftACToQC net pt) e = x := rfl
  refine ⟨by rwa [hθ_eq], by rwa [hθ_eq],
    fun k ↦ mul_nonneg (mul_nonneg (hwL0 k.1) (hwM0 k.2.1)) (hαC0 k.2.2),
    hsum_one hwL1 hwM1 hαC1,
    Optimization.trilinearBoxVertex_factorized_sum hwL1 hwM1 hαC1 hwLx hwMx hαCx,
    fun k ↦ mul_nonneg (mul_nonneg (hwL0 k.1) (hwM0 k.2.1)) (hαS0 k.2.2),
    hsum_one hwL1 hwM1 hαS1,
    Optimization.trilinearBoxVertex_factorized_sum hwL1 hwM1 hαS1 hwLx hwMx hαSx,
    Optimization.trilinearBox_marginal_linking_eq_zero (net.vmin l) (net.vmax l)
      (net.vmin m) (net.vmax m) hmu_eq hgamma_eq hαC1 hαS1⟩

/-- **Soundness of the traditional QC relaxation `(5)`**: under well-formed network parameters
and angle limits `[thetaMin e, thetaMax e] ⊆ [-π/2, π/2]`, every AC OPF feasible point lifts via
`liftACToQC` to a QC-feasible point with identical objective value. -/
theorem liftACToQC_isQCFeasible [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    (hθ : ∀ e : Line, -(Real.pi / 2) ≤ net.thetaMin e ∧ net.thetaMax e ≤ Real.pi / 2)
    {pt : ACOperatingPoint Bus Gen Line} (hfeas : IsACOPFFeasible net pt) :
    IsQCFeasible net (liftACToQC net pt) := by
  rcases hfeas with ⟨hbal, href, hgen, hv, hδθ, hflow, hthm⟩
  refine ⟨?_, ?_, href, hgen, hv, hδθ, ?_, hthm, ?_, ?_⟩
  · intro i
    simpa [liftACToQC] using hbal i
  · intro i
    have hvi := hv i
    have hlo : (net.vmin i) ^ 2 ≤ (pt.v i) ^ 2 :=
      pow_le_pow_left₀ (hwf.1 i).1 hvi.1 2
    have hhi : (pt.v i) ^ 2 ≤ (net.vmax i) ^ 2 :=
      pow_le_pow_left₀ ((hwf.1 i).1.trans hvi.1) hvi.2 2
    exact ⟨hlo, hhi, Optimization.isQuadEnvelope_self hvi⟩
  · intro e
    obtain ⟨hpS, hqS, hpR, hqR⟩ := hflow e
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [liftACToQC_pSend, liftACToQC_w, liftACToQC_c, liftACToQC_s]
      linarith [hpS]
    · simp only [liftACToQC_qSend, liftACToQC_w, liftACToQC_c, liftACToQC_s]
      linarith [hqS]
    · simp only [liftACToQC_pRecv, liftACToQC_w, liftACToQC_c, liftACToQC_s]
      linarith [hpR]
    · simp only [liftACToQC_qRecv, liftACToQC_w, liftACToQC_c, liftACToQC_s]
      linarith [hqR]
  · exact liftACToQC_trilinear_e hwf hθ hv hδθ
  · intro e
    exact ⟨by simpa only [liftACToQC_pSend, liftACToQC_qSend, liftACToQC_w, liftACToQC_ell]
        using (ac_current_sq_eq hwf hflow e).le,
      by simp only [liftACToQC_ell, liftACToQC_w, liftACToQC_c, liftACToQC_qSend]⟩

/-- The QC objective at `liftACToQC net pt` equals the AC OPF objective at `pt` identically. -/
theorem qcObjective_liftACToQC [Fintype Gen] (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) :
    qcObjective net (liftACToQC net pt) = acObjective net pt := rfl

/-- **QC lower-bound theorem**: every AC OPF feasible point `pt` (under well-formed parameters and
angle limits in `[-π/2, π/2]`) yields a QC-feasible point with objective at most
`acObjective net pt`. -/
theorem qc_objective_le_ac_objective [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    (hθ : ∀ e : Line, -(Real.pi / 2) ≤ net.thetaMin e ∧ net.thetaMax e ≤ Real.pi / 2)
    {pt : ACOperatingPoint Bus Gen Line} (hfeas : IsACOPFFeasible net pt) :
    ∃ q : QCRelaxationPoint Bus Gen Line,
      IsQCFeasible net q ∧ qcObjective net q ≤ acObjective net pt :=
  ⟨liftACToQC net pt, liftACToQC_isQCFeasible hwf hθ hfeas,
    (qcObjective_liftACToQC net pt).le⟩

/-- **Nonnegativity of lifted current magnitude squared**: at every QC-feasible point of a
well-formed power network, `0 ≤ pt.ell e` holds for every branch `e` (including at the degenerate
boundary `pt.w l = 0`, where `pt.v l = 0` forces `pt.qSend e = 0` and `pt.c e = 0`). -/
theorem qc_ell_nonneg [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    {pt : QCRelaxationPoint Bus Gen Line} (hfeas : IsQCFeasible net pt) (e : Line) :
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
    have hcur1 : pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ pt.w l * pt.ell e := hcur.1
    have hpq0 : pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ 0 := by
      simpa [hwl0] using hcur1
    have hq0 : pt.qSend e = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (pt.pSend e)]) (sq_nonneg _))
    have hvl0 : pt.v l = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (hwl0 ▸ hwl.sq_le) (sq_nonneg _))
    have htril := hfeas.2.2.2.2.2.2.2.2.1 e
    have hmu0 : ∀ k, 0 ≤ pt.mu e k := htril.2.2.1
    have hmu_sum :
        ∑ k, pt.mu e k • Optimization.trilinearBoxVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (Optimization.qcCosMin (net.thetaMin e) (net.thetaMax e))
          (Optimization.qcCosMax (net.thetaMin e) (net.thetaMax e)) k =
          (pt.v l, pt.v m, pt.cLift e, pt.c e) := htril.2.2.2.2.1
    have hsum_fst :
        ∑ k, pt.mu e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 = 0 := by
      have h1 := congrArg Prod.fst hmu_sum
      simpa [Prod.fst_sum, smul_eq_mul, Optimization.trilinearBoxVertex_def, hvl0] using h1
    have hterm0 : ∀ k : Fin 2 × Fin 2 × Fin 2,
        pt.mu e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hmu0 k)
        ((hwf.1 l).1.trans (Optimization.boxEndpoint_mem_Icc (hwf.1 l).2 k.1).1)).mp hsum_fst
      exact fun k ↦ hall k (Finset.mem_univ k)
    have hc0 : pt.c e = 0 := by
      have h4 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2) hmu_sum
      have hsum4 : pt.c e = ∑ k, pt.mu e k *
          (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            Optimization.boxEndpoint (Optimization.qcCosMin (net.thetaMin e) (net.thetaMax e))
              (Optimization.qcCosMax (net.thetaMin e) (net.thetaMax e)) k.2.2) := by
        simpa [Prod.snd_sum, smul_eq_mul, Optimization.trilinearBoxVertex_def] using h4.symm
      rw [hsum4]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      calc
        pt.mu e k * (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            Optimization.boxEndpoint (Optimization.qcCosMin (net.thetaMin e) (net.thetaMax e))
              (Optimization.qcCosMax (net.thetaMin e) (net.thetaMax e)) k.2.2)
          = (pt.mu e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1) *
              (Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
                Optimization.boxEndpoint (Optimization.qcCosMin (net.thetaMin e) (net.thetaMax e))
                  (Optimization.qcCosMax (net.thetaMin e) (net.thetaMax e)) k.2.2) := by ring
        _ = 0 := by rw [hterm0 k, zero_mul]
    rw [hcur.2, hwl0, hq0, hc0]
    nlinarith [sq_nonneg (net.yMag e), hwm.nonneg]

/-- **Convexity of the traditional QC feasible region `(5)`**: for any well-formed power network,
the set of `QCRelaxationPoint`s satisfying `IsQCFeasible net` is convex in the real vector space
`QCRelaxationPoint Bus Gen Line`. -/
theorem convex_isQCFeasible [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) :
    Convex ℝ {pt : QCRelaxationPoint Bus Gen Line | IsQCFeasible net pt} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, isQCFeasible_iff] at hp hq ⊢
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
      simp only [busGenSum_def, qcPoint_add_pg, qcPoint_smul_pg, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hgsQ : busGenSum net (a • p + b • q).qg i =
        a * busGenSum net p.qg i + b * busGenSum net q.qg i := by
      simp only [busGenSum_def, qcPoint_add_qg, qcPoint_smul_qg, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hsP : busSendSum net (a • p + b • q).pSend i =
        a * busSendSum net p.pSend i + b * busSendSum net q.pSend i := by
      simp only [busSendSum_def, qcPoint_add_pSend, qcPoint_smul_pSend, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hsQ : busSendSum net (a • p + b • q).qSend i =
        a * busSendSum net p.qSend i + b * busSendSum net q.qSend i := by
      simp only [busSendSum_def, qcPoint_add_qSend, qcPoint_smul_qSend, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hrP : busRecvSum net (a • p + b • q).pRecv i =
        a * busRecvSum net p.pRecv i + b * busRecvSum net q.pRecv i := by
      simp only [busRecvSum_def, qcPoint_add_pRecv, qcPoint_smul_pRecv, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hrQ : busRecvSum net (a • p + b • q).qRecv i =
        a * busRecvSum net p.qRecv i + b * busRecvSum net q.qRecv i := by
      simp only [busRecvSum_def, qcPoint_add_qRecv, qcPoint_smul_qRecv, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    constructor
    · rw [hgsP, hsP, hrP, qcPoint_add_w, qcPoint_smul_w, qcPoint_smul_w]
      linear_combination a * hP1 + b * hP2 + net.pd i * hab
    · rw [hgsQ, hsQ, hrQ, qcPoint_add_w, qcPoint_smul_w, qcPoint_smul_w]
      linear_combination a * hQ1 + b * hQ2 + net.qd i * hab
  · intro i
    have hq_env := Optimization.convex_isQuadEnvelope (net.vmin i) (net.vmax i)
      (x := (p.v i, p.w i)) ⟨(hp.2.2.2.2.1 i).1, (hp.2.2.2.2.1 i).2, (hp.2.1 i).2.2⟩
      (y := (q.v i, q.w i)) ⟨(hq.2.2.2.2.1 i).1, (hq.2.2.2.2.1 i).2, (hq.2.1 i).2.2⟩ ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hq_env
    exact ⟨hlin_le_l _ _ _ (hp.2.1 i).1 (hq.2.1 i).1,
      hlin_le_r _ _ _ (hp.2.1 i).2.1 (hq.2.1 i).2.1, hq_env.2.2⟩
  · intro r hr
    rw [qcPoint_add_θ, qcPoint_smul_θ, qcPoint_smul_θ, hp.2.2.1 r hr, hq.2.2.1 r hr]
    ring
  · intro k
    exact ⟨hlin_le_l _ _ _ (hp.2.2.2.1 k).1 (hq.2.2.2.1 k).1,
      hlin_le_r _ _ _ (hp.2.2.2.1 k).2.1 (hq.2.2.2.1 k).2.1,
      hlin_le_l _ _ _ (hp.2.2.2.1 k).2.2.1 (hq.2.2.2.1 k).2.2.1,
      hlin_le_r _ _ _ (hp.2.2.2.1 k).2.2.2 (hq.2.2.2.1 k).2.2.2⟩
  · intro i
    exact ⟨hlin_le_l _ _ _ (hp.2.2.2.2.1 i).1 (hq.2.2.2.2.1 i).1,
      hlin_le_r _ _ _ (hp.2.2.2.2.1 i).2 (hq.2.2.2.2.1 i).2⟩
  · intro e
    have hdiff : qcThetaDiff net (a • p + b • q) e =
        a * qcThetaDiff net p e + b * qcThetaDiff net q e := by
      simp only [qcThetaDiff_apply, qcPoint_add_θ, qcPoint_smul_θ]; ring
    rw [hdiff]
    exact ⟨hlin_le_l _ _ _ (hp.2.2.2.2.2.1 e).1 (hq.2.2.2.2.2.1 e).1,
      hlin_le_r _ _ _ (hp.2.2.2.2.2.1 e).2 (hq.2.2.2.2.2.1 e).2⟩
  · intro e
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp.2.2.2.2.2.2.1 e
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq.2.2.2.2.2.2.1 e
    simp only [qcPoint_add_pSend, qcPoint_smul_pSend, qcPoint_add_qSend, qcPoint_smul_qSend,
      qcPoint_add_pRecv, qcPoint_smul_pRecv, qcPoint_add_qRecv, qcPoint_smul_qRecv,
      qcPoint_add_w, qcPoint_smul_w, qcPoint_add_c, qcPoint_smul_c, qcPoint_add_s, qcPoint_smul_s]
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
      smul_eq_mul, qcPoint_add_pSend, qcPoint_smul_pSend, qcPoint_add_qSend, qcPoint_smul_qSend,
      qcPoint_add_pRecv, qcPoint_smul_pRecv, qcPoint_add_qRecv, qcPoint_smul_qRecv] using
      And.intro hS hR
  · intro e
    have hdiff : qcThetaDiff net (a • p + b • q) e =
        a * qcThetaDiff net p e + b * qcThetaDiff net q e := by
      simp only [qcThetaDiff_apply, qcPoint_add_θ, qcPoint_smul_θ]; ring
    have hpc := Optimization.convex_inQCCosEnvelope (net.thetaMin e) (net.thetaMax e)
      (x := (qcThetaDiff net p e, p.cLift e))
      ⟨(hp.2.2.2.2.2.1 e).1, (hp.2.2.2.2.2.1 e).2, (hp.2.2.2.2.2.2.2.2.1 e).1⟩
      (y := (qcThetaDiff net q e, q.cLift e))
      ⟨(hq.2.2.2.2.2.1 e).1, (hq.2.2.2.2.2.1 e).2, (hq.2.2.2.2.2.2.2.2.1 e).1⟩ ha hb hab
    have hps := Optimization.convex_inQCSinEnvelope (net.thetaMin e) (net.thetaMax e)
      (x := (qcThetaDiff net p e, p.sLift e))
      ⟨(hp.2.2.2.2.2.1 e).1, (hp.2.2.2.2.2.1 e).2, (hp.2.2.2.2.2.2.2.2.1 e).2.1⟩
      (y := (qcThetaDiff net q e, q.sLift e))
      ⟨(hq.2.2.2.2.2.1 e).1, (hq.2.2.2.2.2.1 e).2, (hq.2.2.2.2.2.2.2.2.1 e).2.1⟩ ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hpc hps
    obtain ⟨_, _, hpm0, hpm1, hpm_v, hpg0, hpg1, hpg_v, hplink⟩ := hp.2.2.2.2.2.2.2.2.1 e
    obtain ⟨_, _, hqm0, hqm1, hqm_v, hqg0, hqg1, hqg_v, hqlink⟩ := hq.2.2.2.2.2.2.2.2.1 e
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdiff]; exact hpc.2.2
    · rw [hdiff]; exact hps.2.2
    · intro k; exact add_nonneg (mul_nonneg ha (hpm0 k)) (mul_nonneg hb (hqm0 k))
    · simp only [qcPoint_add_mu, qcPoint_smul_mu, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpm1, hqm1, mul_one, hab]
    · simp only [qcPoint_add_mu, qcPoint_smul_mu, add_smul, Finset.sum_add_distrib, mul_smul,
        ← Finset.smul_sum, hpm_v, hqm_v]
      simp [smul_eq_mul]
    · intro k; exact add_nonneg (mul_nonneg ha (hpg0 k)) (mul_nonneg hb (hqg0 k))
    · simp only [qcPoint_add_gamma, qcPoint_smul_gamma, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpg1, hqg1, mul_one, hab]
    · simp only [qcPoint_add_gamma, qcPoint_smul_gamma, add_smul, Finset.sum_add_distrib, mul_smul,
        ← Finset.smul_sum, hpg_v, hqg_v]
      simp [smul_eq_mul]
    · set l := net.fromBus e
      set m := net.toBus e
      have hmul_sum :
          ∑ p_1 : Fin 2 × Fin 2,
            ((∑ r : Fin 2, (a • p + b • q).mu e (p_1.1, p_1.2, r)) -
              (∑ r : Fin 2, (a • p + b • q).gamma e (p_1.1, p_1.2, r))) *
            (Optimization.boxEndpoint (net.vmin l) (net.vmax l) p_1.1 *
              Optimization.boxEndpoint (net.vmin m) (net.vmax m) p_1.2) =
          a * ∑ p_1 : Fin 2 × Fin 2,
            ((∑ r : Fin 2, p.mu e (p_1.1, p_1.2, r)) -
              (∑ r : Fin 2, p.gamma e (p_1.1, p_1.2, r))) *
            (Optimization.boxEndpoint (net.vmin l) (net.vmax l) p_1.1 *
              Optimization.boxEndpoint (net.vmin m) (net.vmax m) p_1.2) +
          b * ∑ p_1 : Fin 2 × Fin 2,
            ((∑ r : Fin 2, q.mu e (p_1.1, p_1.2, r)) -
              (∑ r : Fin 2, q.gamma e (p_1.1, p_1.2, r))) *
            (Optimization.boxEndpoint (net.vmin l) (net.vmax l) p_1.1 *
              Optimization.boxEndpoint (net.vmin m) (net.vmax m) p_1.2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        simp only [qcPoint_add_mu, qcPoint_smul_mu, qcPoint_add_gamma, qcPoint_smul_gamma,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hmul_sum, hplink, hqlink, mul_zero, mul_zero, add_zero]
  · intro e
    let l := net.fromBus e
    let m := net.toBus e
    have hpe := (hp.2.2.2.2.2.2.2.2.2 e)
    have hqe := (hq.2.2.2.2.2.2.2.2.2 e)
    have hp_nonneg : 0 ≤ p.w l ∧ 0 ≤ p.ell e :=
      ⟨(hp.2.1 l).2.2.nonneg, qc_ell_nonneg hwf ((isQCFeasible_iff net p).2 hp) e⟩
    have hq_nonneg : 0 ≤ q.w l ∧ 0 ≤ q.ell e :=
      ⟨(hq.2.1 l).2.2.nonneg, qc_ell_nonneg hwf ((isQCFeasible_iff net q).2 hq) e⟩
    have hrot := ProperCone.convex_rotatedQuadraticCone
      (x := (p.pSend e, p.qSend e, p.w l, p.ell e)) ⟨hp_nonneg.1, hp_nonneg.2, hpe.1⟩
      (y := (q.pSend e, q.qSend e, q.w l, q.ell e)) ⟨hq_nonneg.1, hq_nonneg.2, hqe.1⟩
      ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hrot
    refine ⟨?_, ?_⟩
    · simpa only [qcPoint_add_pSend, qcPoint_smul_pSend, qcPoint_add_qSend, qcPoint_smul_qSend,
        qcPoint_add_w, qcPoint_smul_w, qcPoint_add_ell, qcPoint_smul_ell] using hrot.2.2
    · simp only [qcPoint_add_ell, qcPoint_smul_ell, qcPoint_add_w, qcPoint_smul_w,
        qcPoint_add_c, qcPoint_smul_c, qcPoint_add_qSend, qcPoint_smul_qSend]
      linear_combination a * hpe.2 + b * hqe.2

/-- **Convexity of the QC quadratic objective `(5a)`**: under `net.IsWellFormed` (`0 ≤ net.c2 k`),
`qcObjective net` is convex on `Set.univ`. -/
theorem qcObjective_convexOn [Fintype Gen] {net : PowerNetwork Bus Gen Line}
    (hwf : net.IsWellFormed) :
    ConvexOn ℝ Set.univ (qcObjective net) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [qcObjective_def, qcPoint_add_pg, qcPoint_smul_pg, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hc2 : 0 ≤ net.c2 k := (hwf.2.1 k).1
  have hsq : (a * p.pg k + b * q.pg k) ^ 2 ≤ a * p.pg k ^ 2 + b * q.pg k ^ 2 := by
    have hid : a * p.pg k ^ 2 + b * q.pg k ^ 2 - (a * p.pg k + b * q.pg k) ^ 2 =
        a * b * (p.pg k - q.pg k) ^ 2 := by
      calc
        a * p.pg k ^ 2 + b * q.pg k ^ 2 - (a * p.pg k + b * q.pg k) ^ 2
            = (a + b) * (a * p.pg k ^ 2 + b * q.pg k ^ 2) - (a * p.pg k + b * q.pg k) ^ 2 := by
          rw [hab, one_mul]
        _ = a * b * (p.pg k - q.pg k) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.pg k - q.pg k))]
  have hmul := mul_le_mul_of_nonneg_left hsq hc2
  have hlin : a * (net.c1 k * p.pg k + net.c0 k) + b * (net.c1 k * q.pg k + net.c0 k) =
      net.c1 k * (a * p.pg k + b * q.pg k) + net.c0 k := by
    calc a * (net.c1 k * p.pg k + net.c0 k) + b * (net.c1 k * q.pg k + net.c0 k)
        = net.c1 k * (a * p.pg k + b * q.pg k) + (a + b) * net.c0 k := by ring
      _ = net.c1 k * (a * p.pg k + b * q.pg k) + net.c0 k := by rw [hab, one_mul]
  linarith [hmul, hlin]

end SoundnessAndConvexity

/-! ### Non-vacuity and strict-slack witnesses for the QC relaxation -/

section Witnesses

/-- Lifting `exampleTwoBusACPoint` yields a QC-feasible solution for `exampleTwoBusInductiveNetwork`
with exact objective preservation. -/
theorem exampleTwoBusQC_feasible :
    IsQCFeasible exampleTwoBusInductiveNetwork
      (liftACToQC exampleTwoBusInductiveNetwork exampleTwoBusACPoint) ∧
    qcObjective exampleTwoBusInductiveNetwork
      (liftACToQC exampleTwoBusInductiveNetwork exampleTwoBusACPoint) =
      acObjective exampleTwoBusInductiveNetwork exampleTwoBusACPoint := by
  refine ⟨liftACToQC_isQCFeasible exampleTwoBusInductiveNetwork_isWellFormed (fun e ↦ ?_)
    exampleTwoBusACPoint_isACOPFFeasible, rfl⟩
  rw [show exampleTwoBusInductiveNetwork.thetaMin e = -(Real.pi / 4) from rfl,
    show exampleTwoBusInductiveNetwork.thetaMax e = Real.pi / 4 from rfl]
  constructor <;> linarith [Real.pi_pos]

/-- Lifting `exampleThreeBusACPoint` yields a QC-feasible solution for the cyclic 3-bus mesh
`exampleThreeBusNetwork`. -/
theorem exampleThreeBusQC_feasible :
    IsQCFeasible exampleThreeBusNetwork
      (liftACToQC exampleThreeBusNetwork exampleThreeBusACPoint) := by
  refine liftACToQC_isQCFeasible exampleThreeBusNetwork_wellFormed_and_feasible.1 (fun _ ↦ ?_)
    exampleThreeBusNetwork_wellFormed_and_feasible.2
  rw [show exampleThreeBusNetwork.thetaMin _ = -(Real.pi / 4) from rfl,
    show exampleThreeBusNetwork.thetaMax _ = Real.pi / 4 from rfl]
  constructor <;> linarith [Real.pi_pos]

/-- Strict QC relaxation slack witness on `exampleThreeBusNetwork`: a QC-feasible point with
`V_i = 1`, `w_{ii} = 1`, `\theta_i = 0`, `s_{lm} = 0`, yet `cLift = 9/10 < 1 = \cos 0`,
`c = 9/10 < V_l V_m \cos 0`, and strict current SOC slack `P_{lm}^2 + Q_{lm}^2 < w_{ll} \ell_{lm}`.
-/
theorem exampleThreeBusQC_strict_slack_witness :
    ∃ pt : QCRelaxationPoint (Fin 3) (Fin 3) (Fin 3),
      IsQCFeasible exampleThreeBusNetwork pt ∧
      pt.cLift 0 < Real.cos (qcThetaDiff exampleThreeBusNetwork pt 0) ∧
      pt.c 0 < pt.v (exampleThreeBusNetwork.fromBus 0) *
        pt.v (exampleThreeBusNetwork.toBus 0) *
        Real.cos (qcThetaDiff exampleThreeBusNetwork pt 0) ∧
      pt.pSend 0 ^ 2 + pt.qSend 0 ^ 2 < pt.w (exampleThreeBusNetwork.fromBus 0) * pt.ell 0 := by
  set θLo : ℝ := -(Real.pi / 4)
  set θHi : ℝ := Real.pi / 4
  set cMin : ℝ := Optimization.qcCosMin θLo θHi
  set cMax : ℝ := Optimization.qcCosMax θLo θHi
  have hθLo : -(Real.pi / 2) ≤ θLo := by dsimp [θLo]; linarith [Real.pi_pos]
  have hθlt : θLo < θHi := by dsimp [θLo, θHi]; linarith [Real.pi_pos]
  have hθHi : θHi ≤ Real.pi / 2 := by dsimp [θHi]; linarith [Real.pi_pos]
  have hcMin_eq : cMin = Real.sqrt 2 / 2 := by
    simp only [cMin, Optimization.qcCosMin_def, θLo, θHi, Real.cos_neg, Real.cos_pi_div_four,
      min_self]
  have hcMax_eq : cMax = 1 := by
    simp only [cMax, Optimization.qcCosMax_def, θLo, θHi]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩)]
  have hrt2_lo : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt2_hi : Real.sqrt 2 < 1.5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_mem : (9 / 10 : ℝ) ∈ Set.Icc cMin cMax :=
    ⟨by rw [hcMin_eq]; linarith, by rw [hcMax_eq]; norm_num⟩
  have hqc_cos : Optimization.InQCCosEnvelope θLo θHi 0 (9 / 10) := by
    dsimp only [θLo, θHi]
    rw [Optimization.inQCCosEnvelope_iff, Real.cos_neg, sub_self, zero_div, zero_mul,
      zero_add, Real.cos_pi_div_four]
    exact ⟨by linarith, by norm_num⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc θLo θHi :=
    ⟨by dsimp [θLo]; linarith [Real.pi_pos], by dsimp [θHi]; linarith [Real.pi_pos]⟩
  have hqc_sin : Optimization.InQCSinEnvelope θLo θHi 0 0 := by
    simpa only [Real.sin_zero] using
      Optimization.sin_mem_inQCSinEnvelope hθLo hθlt hθHi h0_mem
  have hs_mem : (0 : ℝ) ∈ Set.Icc (Optimization.qcSinMin θLo θHi)
      (Optimization.qcSinMax θLo θHi) := by
    rw [Set.mem_Icc, ← Real.sin_zero]
    exact ⟨Optimization.qcSinMin_le_sin hθLo hθlt hθHi h0_mem,
      Optimization.sin_le_qcSinMax hθLo hθlt hθHi h0_mem⟩
  let w : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let αC : Fin 2 → ℝ := fun r ↦
    if r = 0 then (cMax - 9 / 10) / (cMax - cMin) else (9 / 10 - cMin) / (cMax - cMin)
  let αS : Fin 2 → ℝ := fun r ↦
    if r = 0 then Optimization.qcSinMax θLo θHi /
        (Optimization.qcSinMax θLo θHi - Optimization.qcSinMin θLo θHi)
      else -Optimization.qcSinMin θLo θHi /
        (Optimization.qcSinMax θLo θHi - Optimization.qcSinMin θLo θHi)
  have hw0 : ∀ i, 0 ≤ w i := fun _ ↦ by norm_num
  have hw1 : ∑ i, w i = 1 := by simp [w]
  have hwx : ∑ i, w i * Optimization.boxEndpoint (9 / 10) (11 / 10) i = 1 := by
    simp [w, Fin.sum_univ_two]; norm_num
  have hc_lt : cMin < cMax := by rw [hcMin_eq, hcMax_eq]; linarith
  have hc_ne : cMax - cMin ≠ 0 := (sub_pos.mpr hc_lt).ne'
  have hαC0 : ∀ r, 0 ≤ αC r := fun r ↦ by
    fin_cases r <;> dsimp [αC]
    · exact div_nonneg (sub_nonneg.mpr hc_mem.2) (sub_pos.mpr hc_lt).le
    · exact div_nonneg (sub_nonneg.mpr hc_mem.1) (sub_pos.mpr hc_lt).le
  have hαC1 : ∑ r, αC r = 1 := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [αC, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp
    ring
  have hαCx : ∑ r, αC r * Optimization.boxEndpoint cMin cMax r = 9 / 10 := by
    rw [Fin.sum_univ_two, Optimization.boxEndpoint_zero, Optimization.boxEndpoint_one]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [αC, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp
    ring
  have hs_lt : Optimization.qcSinMin θLo θHi < Optimization.qcSinMax θLo θHi := by
    have hcond : θLo ≤ 0 ∧ 0 ≤ θHi := ⟨by dsimp [θLo]; linarith [Real.pi_pos],
      by dsimp [θHi]; linarith [Real.pi_pos]⟩
    rw [Optimization.qcSinMin_def, Optimization.qcSinMax_def,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
    have hxm : max |θLo| |θHi| = Real.pi / 4 := by
      simp [θLo, θHi, abs_of_pos (div_pos Real.pi_pos four_pos)]
    rw [hxm]
    have hcos_pos : 0 < Real.cos (Real.pi / 4 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_pos : 0 < Real.sin (Real.pi / 4 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    by_contra hle
    dsimp only [θLo, θHi] at hle
    nlinarith [Real.pi_pos]
  have hs_ne : Optimization.qcSinMax θLo θHi - Optimization.qcSinMin θLo θHi ≠ 0 :=
    (sub_pos.mpr hs_lt).ne'
  have hαS0 : ∀ r, 0 ≤ αS r := fun r ↦ by
    fin_cases r <;> dsimp [αS]
    · exact div_nonneg hs_mem.2 (sub_pos.mpr hs_lt).le
    · exact div_nonneg (neg_nonneg.mpr hs_mem.1) (sub_pos.mpr hs_lt).le
  have hαS1 : ∑ r, αS r = 1 := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [αS, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp
    ring
  have hαSx : ∑ r, αS r * Optimization.boxEndpoint (Optimization.qcSinMin θLo θHi)
      (Optimization.qcSinMax θLo θHi) r = 0 := by
    rw [Fin.sum_univ_two, Optimization.boxEndpoint_zero, Optimization.boxEndpoint_one]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [αS, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp
    ring
  have hg_eq : Real.cos (-(Real.pi / 4)) = Real.sqrt 2 / 2 := by
    rw [Real.cos_neg, Real.cos_pi_div_four]
  have hb_eq : Real.sin (-(Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [Real.sin_neg, Real.sin_pi_div_four]
  let pt : QCRelaxationPoint (Fin 3) (Fin 3) (Fin 3) :=
    { pg := fun _ ↦ Real.sqrt 2 / 10
      qg := fun _ ↦ Real.sqrt 2 / 10
      v := fun _ ↦ 1
      θ := fun _ ↦ 0
      w := fun _ ↦ 1
      pSend := fun _ ↦ Real.sqrt 2 / 20
      qSend := fun _ ↦ Real.sqrt 2 / 20
      pRecv := fun _ ↦ Real.sqrt 2 / 20
      qRecv := fun _ ↦ Real.sqrt 2 / 20
      c := fun _ ↦ 9 / 10
      s := fun _ ↦ 0
      cLift := fun _ ↦ 9 / 10
      sLift := fun _ ↦ 0
      ell := fun _ ↦ 1 / 5
      mu := fun _ k ↦ w k.1 * w k.2.1 * αC k.2.2
      gamma := fun _ k ↦ w k.1 * w k.2.1 * αS k.2.2 }
  have hpd : ∀ i, exampleThreeBusNetwork.pd i = 0 := fun _ ↦ rfl
  have hqd : ∀ i, exampleThreeBusNetwork.qd i = 0 := fun _ ↦ rfl
  have hgSh : ∀ i, exampleThreeBusNetwork.gSh i = 0 := fun _ ↦ rfl
  have hbSh : ∀ i, exampleThreeBusNetwork.bSh i = 0 := fun _ ↦ rfl
  have hgb : exampleThreeBusNetwork.genBus = id := rfl
  have hfb : exampleThreeBusNetwork.fromBus = id := rfl
  have htb : exampleThreeBusNetwork.toBus = fun e ↦ e + 1 := rfl
  have hvmin : ∀ i, exampleThreeBusNetwork.vmin i = 9 / 10 := fun _ ↦ rfl
  have hvmax : ∀ i, exampleThreeBusNetwork.vmax i = 11 / 10 := fun _ ↦ rfl
  have hpgMin : ∀ k, exampleThreeBusNetwork.pgMin k = -1 := fun _ ↦ rfl
  have hpgMax : ∀ k, exampleThreeBusNetwork.pgMax k = 1 := fun _ ↦ rfl
  have hqgMin : ∀ k, exampleThreeBusNetwork.qgMin k = -1 := fun _ ↦ rfl
  have hqgMax : ∀ k, exampleThreeBusNetwork.qgMax k = 1 := fun _ ↦ rfl
  have htMin : ∀ e, exampleThreeBusNetwork.thetaMin e = -(Real.pi / 4) := fun _ ↦ rfl
  have htMax : ∀ e, exampleThreeBusNetwork.thetaMax e = Real.pi / 4 := fun _ ↦ rfl
  have hgLine : ∀ e, exampleThreeBusNetwork.gLine e = Real.cos (-(Real.pi / 4)) := fun _ ↦ rfl
  have hbLine : ∀ e, exampleThreeBusNetwork.bLine e = Real.sin (-(Real.pi / 4)) := fun _ ↦ rfl
  have hbcLine : ∀ e, exampleThreeBusNetwork.bcLine e = 0 := fun _ ↦ rfl
  have hyMag : ∀ e, exampleThreeBusNetwork.yMag e = 1 := fun _ ↦ rfl
  have hsMax : ∀ e, exampleThreeBusNetwork.sMax e = 1 := fun _ ↦ rfl
  refine ⟨pt, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hcard1 : (Finset.univ.filter (fun k : Fin 3 ↦ k = i)).card = 1 := by
        fin_cases i <;> decide
      have hcard2 : (Finset.univ.filter (fun k : Fin 3 ↦ k + 1 = i)).card = 1 := by
        fin_cases i <;> decide
      simp only [busGenSum_def, busSendSum_def, busRecvSum_def, hpd, hqd, hgSh, hbSh, hgb, hfb,
        htb, pt, id_eq, Finset.sum_const, nsmul_eq_mul, hcard1, hcard2, Nat.cast_one, one_mul,
        sub_zero, zero_mul, neg_zero, zero_add]
      exact ⟨by ring, by ring⟩
    · intro i
      rw [hvmin i, hvmax i]
      refine ⟨by norm_num [pt], by norm_num [pt], ?_⟩
      simpa [pt] using
        Optimization.isQuadEnvelope_self (xLo := 9 / 10) (xHi := 11 / 10) (x := 1) (by norm_num)
    · intro r _
      rfl
    · intro k
      rw [hpgMin k, hpgMax k, hqgMin k, hqgMax k]
      dsimp [pt]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro i
      rw [hvmin i, hvmax i]
      norm_num [pt]
    · intro e
      rw [htMin e, htMax e]
      simp only [qcThetaDiff_apply, pt, sub_self]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · intro e
      rw [hfb, htb, hgLine e, hbLine e, hbcLine e, hg_eq, hb_eq]
      dsimp [pt]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · intro e
      rw [hsMax e]
      dsimp [pt]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      constructor <;> nlinarith [hsq2]
    · intro e
      have hsum_one : ∀ {h : Fin 2 → ℝ}, (∑ r, h r = 1) →
          ∑ k : Fin 2 × Fin 2 × Fin 2, w k.1 * w k.2.1 * h k.2.2 = 1 := by
        intro h hh
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hh, mul_one, ← Finset.mul_sum, hw1,
          mul_one]
        exact hw1
      have hmu_eq : ∀ i j r, pt.mu e (i, j, r) = w i * w j * αC r := fun _ _ _ ↦ rfl
      have hgamma_eq : ∀ i j r, pt.gamma e (i, j, r) = w i * w j * αS r := fun _ _ _ ↦ rfl
      refine ⟨by
          rw [htMin e, htMax e]
          dsimp only [pt, qcThetaDiff_apply]
          rw [sub_self]
          exact hqc_cos,
        by
          rw [htMin e, htMax e]
          dsimp only [pt, qcThetaDiff_apply]
          rw [sub_self]
          exact hqc_sin,
        fun k ↦ mul_nonneg (mul_nonneg (hw0 k.1) (hw0 k.2.1)) (hαC0 k.2.2),
        hsum_one hαC1, ?_,
        fun k ↦ mul_nonneg (mul_nonneg (hw0 k.1) (hw0 k.2.1)) (hαS0 k.2.2),
        hsum_one hαS1, ?_,
        Optimization.trilinearBox_marginal_linking_eq_zero _ _ _ _ hmu_eq hgamma_eq hαC1 hαS1⟩
      · rw [hvmin _, hvmax _, hvmin _, hvmax _, htMin e, htMax e]
        simpa [pt, one_mul] using
          Optimization.trilinearBoxVertex_factorized_sum hw1 hw1 hαC1 hwx hwx hαCx
      · rw [hvmin _, hvmax _, hvmin _, hvmax _, htMin e, htMax e]
        simpa [pt, one_mul] using
          Optimization.trilinearBoxVertex_factorized_sum hw1 hw1 hαS1 hwx hwx hαSx
    · intro e
      rw [hfb, htb, hyMag e, hbcLine e]
      dsimp [pt]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      exact ⟨by nlinarith [hsq2], by ring⟩
  · simp [pt, qcThetaDiff_apply]; norm_num
  · simp [pt, qcThetaDiff_apply]; norm_num
  · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    dsimp [pt]
    nlinarith [hsq2]

end Witnesses

end Papers.arxiv_2310_14463
