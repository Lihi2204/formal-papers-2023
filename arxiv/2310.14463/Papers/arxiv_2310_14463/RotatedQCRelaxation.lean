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
public import Papers.arxiv_2310_14463.RotatedOPF

import PaperLib.Optimization.Conic.PolarLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Multi-Angle Rotated QC (RQC) Relaxation (`arXiv:2310.14463`, Section IV.B)

This module formalizes the repaired multi-angle Rotated Quadratic-Convex (RQC) relaxation `(10)`
from Narimani et al., Section IV.B:

- `RotatedQCPoint` equipped with real vector space structure (`AddCommGroup`, `Module ℝ`).
- `IsRQCFeasible`, incorporating rotated nodal power balance (`(10b)`–`(10c)`), repaired
  receiving-end branch rotation angle $\psi_m$ and $(2\delta_{lm} + \psi_l + \psi_m)$ rotation
  of $(\tilde{c}_{lm}, \tilde{s}_{lm})$ (`(10l)`–`(10m)`), 16-corner box-lift convex-hull linking
  (`(10p)`, subsuming `(10q)` / `(5n)`), and lifted diagonal variables $w_{ll}, w_{mm}$ in
  $\tilde{\ell}_{lm}$ (`(10n)`–`(10o)`).
- Soundness (`liftACToRQC`, `liftACToRQC_isRQCFeasible`, `rqc_objective_le_ac_objective`), current
  nonnegativity (`rqc_ell_nonneg`), full convexity (`convex_isRQCFeasible`,
  `rqcObjective_convexOn`), and concrete non-vacuity on `exampleTwoBusInductiveNetwork` with
  distinct bus rotation angles.

## Main declarations

- `RotatedQCPoint`, `rqcThetaDiff`, `rqcThetaLo`, `rqcThetaHi`, `rqcArg`, `rqcBoxCorners`,
  `rqcObjective`.
- `IsRQCLineFlowEquations`, `IsRQCTrilinearLinking`, `IsRQCCurrentBounds`, `IsRQCPowerFlowBalance`,
  `IsRQCFeasible`.
- `liftACToRQC`, `liftACToRQC_isRQCFeasible`, `rqc_objective_le_ac_objective`, `rqc_ell_nonneg`,
  `convex_isRQCFeasible`, `rqcObjective_convexOn`, `exampleTwoBusRQC_feasible`.

## Source correspondence

- `main2.tex`, Section IV.B (`\label{Rotated_QC}`, eq. `(10)`).

## Formalization Notes

Discrepancies in `(10)` (`arXiv:2310.14463`) are repaired here and refuted on well-formed
networks in `Papers/arxiv_2310_14463/Errata.lean`: receiving-end flows `(10l)`–`(10m)` use
$\psi_m$ and rotate $(\tilde{c}_{lm}, \tilde{s}_{lm})$ by $2\delta_{lm} + \psi_l + \psi_m$,
nodal/generator indices in `(10a)`–`(10c)` and `(10f)`–`(10g)` match each term's bus, and
`(10o)` uses lifted diagonal variables $w_{ll}, w_{mm}$ instead of $V_l^2, V_m^2$ to preserve
convexity.
-/

@[expose] public section

namespace Papers.arxiv_2310_14463

open PaperLib

/-! ### RQC relaxation carrier and real vector space structure -/

section RQCCarrier

/-- Decision vector for the multi-angle Rotated QC (RQC) relaxation `(10)`, storing rotated
generator powers, bus voltage magnitudes and angles, lifted squared voltages $w_{ii}$, rotated
branch power flows, rotated bilinear/trilinear lifts $\tilde{c}_{lm}, \tilde{s}_{lm}$,
envelope variables $\tilde{C}_{lm}, \tilde{S}_{lm}$, current-magnitude lifts $\tilde{\ell}_{lm}$,
and 16-corner box-lift convex-hull weights $\lambda_{lm,k}$. -/
@[ext]
structure RotatedQCPoint (Bus Gen Line : Type*) where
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
  /-- Lifted rotated cosine product $\tilde{c}_{lm}$ representing
  $V_l V_m \cos(\theta_{lm} - \delta_{lm} - \psi_l)$. -/
  cTilde : Line → ℝ
  /-- Lifted rotated sine product $\tilde{s}_{lm}$ representing
  $V_l V_m \sin(\theta_{lm} - \delta_{lm} - \psi_l)$. -/
  sTilde : Line → ℝ
  /-- Lifted cosine envelope term $\tilde{C}_{lm}$. -/
  cLift : Line → ℝ
  /-- Lifted sine envelope term $\tilde{S}_{lm}$. -/
  sLift : Line → ℝ
  /-- Lifted rotated squared sending current magnitude $\tilde{\ell}_{lm}$. -/
  ell : Line → ℝ
  /-- Extreme-point convex-hull weights $\lambda_{lm,k}$ over the 16 box-lift corners. -/
  lam : Line → (Fin 2 × Fin 2 × (Fin 2 × Fin 2)) → ℝ

variable {Bus Gen Line : Type*}

instance : Zero (RotatedQCPoint Bus Gen Line) where
  zero :=
    { pg := 0, qg := 0, v := 0, θ := 0, w := 0,
      pSend := 0, qSend := 0, pRecv := 0, qRecv := 0,
      cTilde := 0, sTilde := 0, cLift := 0, sLift := 0, ell := 0, lam := 0 }

instance : Add (RotatedQCPoint Bus Gen Line) where
  add p q :=
    { pg := p.pg + q.pg, qg := p.qg + q.qg, v := p.v + q.v, θ := p.θ + q.θ, w := p.w + q.w,
      pSend := p.pSend + q.pSend, qSend := p.qSend + q.qSend,
      pRecv := p.pRecv + q.pRecv, qRecv := p.qRecv + q.qRecv,
      cTilde := p.cTilde + q.cTilde, sTilde := p.sTilde + q.sTilde,
      cLift := p.cLift + q.cLift, sLift := p.sLift + q.sLift,
      ell := p.ell + q.ell, lam := p.lam + q.lam }

instance : Neg (RotatedQCPoint Bus Gen Line) where
  neg p :=
    { pg := -p.pg, qg := -p.qg, v := -p.v, θ := -p.θ, w := -p.w,
      pSend := -p.pSend, qSend := -p.qSend, pRecv := -p.pRecv, qRecv := -p.qRecv,
      cTilde := -p.cTilde, sTilde := -p.sTilde,
      cLift := -p.cLift, sLift := -p.sLift, ell := -p.ell, lam := -p.lam }

instance : Sub (RotatedQCPoint Bus Gen Line) where
  sub p q :=
    { pg := p.pg - q.pg, qg := p.qg - q.qg, v := p.v - q.v, θ := p.θ - q.θ, w := p.w - q.w,
      pSend := p.pSend - q.pSend, qSend := p.qSend - q.qSend,
      pRecv := p.pRecv - q.pRecv, qRecv := p.qRecv - q.qRecv,
      cTilde := p.cTilde - q.cTilde, sTilde := p.sTilde - q.sTilde,
      cLift := p.cLift - q.cLift, sLift := p.sLift - q.sLift,
      ell := p.ell - q.ell, lam := p.lam - q.lam }

instance : SMul ℕ (RotatedQCPoint Bus Gen Line) where
  smul n p :=
    { pg := n • p.pg, qg := n • p.qg, v := n • p.v, θ := n • p.θ, w := n • p.w,
      pSend := n • p.pSend, qSend := n • p.qSend,
      pRecv := n • p.pRecv, qRecv := n • p.qRecv,
      cTilde := n • p.cTilde, sTilde := n • p.sTilde,
      cLift := n • p.cLift, sLift := n • p.sLift,
      ell := n • p.ell, lam := n • p.lam }

instance : SMul ℤ (RotatedQCPoint Bus Gen Line) where
  smul n p :=
    { pg := n • p.pg, qg := n • p.qg, v := n • p.v, θ := n • p.θ, w := n • p.w,
      pSend := n • p.pSend, qSend := n • p.qSend,
      pRecv := n • p.pRecv, qRecv := n • p.qRecv,
      cTilde := n • p.cTilde, sTilde := n • p.sTilde,
      cLift := n • p.cLift, sLift := n • p.sLift,
      ell := n • p.ell, lam := n • p.lam }

instance : SMul ℝ (RotatedQCPoint Bus Gen Line) where
  smul a p :=
    { pg := a • p.pg, qg := a • p.qg, v := a • p.v, θ := a • p.θ, w := a • p.w,
      pSend := a • p.pSend, qSend := a • p.qSend,
      pRecv := a • p.pRecv, qRecv := a • p.qRecv,
      cTilde := a • p.cTilde, sTilde := a • p.sTilde,
      cLift := a • p.cLift, sLift := a • p.sLift,
      ell := a • p.ell, lam := a • p.lam }

instance : AddCommGroup (RotatedQCPoint Bus Gen Line) where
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

instance : Module ℝ (RotatedQCPoint Bus Gen Line) where
  one_smul a := by ext <;> exact one_smul ℝ _
  mul_smul r s a := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r s a := by ext <;> exact add_smul r s _
  zero_smul a := by ext <;> exact zero_smul ℝ _

@[simp] lemma rqcPoint_add_pg (p q : RotatedQCPoint Bus Gen Line) (k : Gen) :
    (p + q).pg k = p.pg k + q.pg k := rfl
@[simp] lemma rqcPoint_add_qg (p q : RotatedQCPoint Bus Gen Line) (k : Gen) :
    (p + q).qg k = p.qg k + q.qg k := rfl
@[simp] lemma rqcPoint_add_v (p q : RotatedQCPoint Bus Gen Line) (i : Bus) :
    (p + q).v i = p.v i + q.v i := rfl
@[simp] lemma rqcPoint_add_θ (p q : RotatedQCPoint Bus Gen Line) (i : Bus) :
    (p + q).θ i = p.θ i + q.θ i := rfl
@[simp] lemma rqcPoint_add_w (p q : RotatedQCPoint Bus Gen Line) (i : Bus) :
    (p + q).w i = p.w i + q.w i := rfl
@[simp] lemma rqcPoint_add_pSend (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).pSend e = p.pSend e + q.pSend e := rfl
@[simp] lemma rqcPoint_add_qSend (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).qSend e = p.qSend e + q.qSend e := rfl
@[simp] lemma rqcPoint_add_pRecv (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).pRecv e = p.pRecv e + q.pRecv e := rfl
@[simp] lemma rqcPoint_add_qRecv (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).qRecv e = p.qRecv e + q.qRecv e := rfl
@[simp] lemma rqcPoint_add_cTilde (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).cTilde e = p.cTilde e + q.cTilde e := rfl
@[simp] lemma rqcPoint_add_sTilde (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).sTilde e = p.sTilde e + q.sTilde e := rfl
@[simp] lemma rqcPoint_add_cLift (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).cLift e = p.cLift e + q.cLift e := rfl
@[simp] lemma rqcPoint_add_sLift (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).sLift e = p.sLift e + q.sLift e := rfl
@[simp] lemma rqcPoint_add_ell (p q : RotatedQCPoint Bus Gen Line) (e : Line) :
    (p + q).ell e = p.ell e + q.ell e := rfl
@[simp] lemma rqcPoint_add_lam (p q : RotatedQCPoint Bus Gen Line) (e : Line)
    (k : Fin 2 × Fin 2 × (Fin 2 × Fin 2)) : (p + q).lam e k = p.lam e k + q.lam e k := rfl

@[simp] lemma rqcPoint_smul_pg (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (k : Gen) :
    (a • p).pg k = a * p.pg k := rfl
@[simp] lemma rqcPoint_smul_qg (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (k : Gen) :
    (a • p).qg k = a * p.qg k := rfl
@[simp] lemma rqcPoint_smul_v (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (i : Bus) :
    (a • p).v i = a * p.v i := rfl
@[simp] lemma rqcPoint_smul_θ (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (i : Bus) :
    (a • p).θ i = a * p.θ i := rfl
@[simp] lemma rqcPoint_smul_w (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (i : Bus) :
    (a • p).w i = a * p.w i := rfl
@[simp] lemma rqcPoint_smul_pSend (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).pSend e = a * p.pSend e := rfl
@[simp] lemma rqcPoint_smul_qSend (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).qSend e = a * p.qSend e := rfl
@[simp] lemma rqcPoint_smul_pRecv (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).pRecv e = a * p.pRecv e := rfl
@[simp] lemma rqcPoint_smul_qRecv (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).qRecv e = a * p.qRecv e := rfl
@[simp] lemma rqcPoint_smul_cTilde (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).cTilde e = a * p.cTilde e := rfl
@[simp] lemma rqcPoint_smul_sTilde (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).sTilde e = a * p.sTilde e := rfl
@[simp] lemma rqcPoint_smul_cLift (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).cLift e = a * p.cLift e := rfl
@[simp] lemma rqcPoint_smul_sLift (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).sLift e = a * p.sLift e := rfl
@[simp] lemma rqcPoint_smul_ell (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line) :
    (a • p).ell e = a * p.ell e := rfl
@[simp] lemma rqcPoint_smul_lam (a : ℝ) (p : RotatedQCPoint Bus Gen Line) (e : Line)
    (k : Fin 2 × Fin 2 × (Fin 2 × Fin 2)) : (a • p).lam e k = a * p.lam e k := rfl

end RQCCarrier

/-! ### RQC objective and feasibility system `(10)` -/

section RQCFeasibilityDefs

variable {Bus Gen Line : Type*}

/-- Branch phase angle difference $\theta_{lm} = \theta_l - \theta_m$ for a `RotatedQCPoint`. -/
def rqcThetaDiff (net : PowerNetwork Bus Gen Line) (pt : RotatedQCPoint Bus Gen Line)
    (e : Line) : ℝ :=
  pt.θ (net.fromBus e) - pt.θ (net.toBus e)

/-- Definitional equality for `rqcThetaDiff`. -/
lemma rqcThetaDiff_def (net : PowerNetwork Bus Gen Line) (pt : RotatedQCPoint Bus Gen Line)
    (e : Line) :
    rqcThetaDiff net pt e = pt.θ (net.fromBus e) - pt.θ (net.toBus e) := rfl

/-- Evaluation formula for `rqcThetaDiff`. -/
@[simp, grind =] lemma rqcThetaDiff_apply (net : PowerNetwork Bus Gen Line)
    (pt : RotatedQCPoint Bus Gen Line) (e : Line) :
    rqcThetaDiff net pt e = pt.θ (net.fromBus e) - pt.θ (net.toBus e) := rfl

/-- Shifted lower angle bound $\underline{\theta}_{lm} - \delta_{lm} - \psi_l$ on branch `e`.
-/
def rqcThetaLo (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) : ℝ :=
  net.thetaMin e - net.delta e - ψ (net.fromBus e)

/-- Definitional equality for `rqcThetaLo`. -/
lemma rqcThetaLo_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) :
    rqcThetaLo net ψ e = net.thetaMin e - net.delta e - ψ (net.fromBus e) := rfl

/-- Evaluation formula for `rqcThetaLo`. -/
@[simp, grind =] lemma rqcThetaLo_apply (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) :
    rqcThetaLo net ψ e = net.thetaMin e - net.delta e - ψ (net.fromBus e) := rfl

/-- Shifted upper angle bound $\overline{\theta}_{lm} - \delta_{lm} - \psi_l$ on branch `e`.
-/
def rqcThetaHi (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) : ℝ :=
  net.thetaMax e - net.delta e - ψ (net.fromBus e)

/-- Definitional equality for `rqcThetaHi`. -/
lemma rqcThetaHi_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) :
    rqcThetaHi net ψ e = net.thetaMax e - net.delta e - ψ (net.fromBus e) := rfl

/-- Evaluation formula for `rqcThetaHi`. -/
@[simp, grind =] lemma rqcThetaHi_apply (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) :
    rqcThetaHi net ψ e = net.thetaMax e - net.delta e - ψ (net.fromBus e) := rfl

/-- Shifted trigonometric argument $\theta_{lm} - \delta_{lm} - \psi_l$ for `RotatedQCPoint`.
-/
def rqcArg (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (pt : RotatedQCPoint Bus Gen Line)
    (e : Line) : ℝ :=
  rqcThetaDiff net pt e - net.delta e - ψ (net.fromBus e)

/-- Definitional equality for `rqcArg`. -/
lemma rqcArg_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) (e : Line) :
    rqcArg net ψ pt e = rqcThetaDiff net pt e - net.delta e - ψ (net.fromBus e) := rfl

/-- Evaluation formula for `rqcArg`. -/
@[simp, grind =] lemma rqcArg_apply (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) (e : Line) :
    rqcArg net ψ pt e = rqcThetaDiff net pt e - net.delta e - ψ (net.fromBus e) := rfl

/-- Four extreme box corners of `[qcCosMin θLo θHi, qcCosMax θLo θHi] ×
[qcSinMin θLo θHi, qcSinMax θLo θHi]` for the 16-corner RQC trilinear convex hull. -/
noncomputable def rqcBoxCorners (θLo θHi : ℝ) (q : Fin 2 × Fin 2) : ℝ × ℝ :=
  (Optimization.boxEndpoint (Optimization.qcCosMin θLo θHi) (Optimization.qcCosMax θLo θHi) q.1,
   Optimization.boxEndpoint (Optimization.qcSinMin θLo θHi) (Optimization.qcSinMax θLo θHi) q.2)

/-- Definitional equality for `rqcBoxCorners`. -/
lemma rqcBoxCorners_def (θLo θHi : ℝ) (q : Fin 2 × Fin 2) :
    rqcBoxCorners θLo θHi q =
      (Optimization.boxEndpoint (Optimization.qcCosMin θLo θHi)
          (Optimization.qcCosMax θLo θHi) q.1,
       Optimization.boxEndpoint (Optimization.qcSinMin θLo θHi)
          (Optimization.qcSinMax θLo θHi) q.2) := rfl

/-- Evaluation formula for `rqcBoxCorners`. -/
@[simp, grind =] lemma rqcBoxCorners_apply (θLo θHi : ℝ) (i j : Fin 2) :
    rqcBoxCorners θLo θHi (i, j) =
      (Optimization.boxEndpoint (Optimization.qcCosMin θLo θHi)
          (Optimization.qcCosMax θLo θHi) i,
       Optimization.boxEndpoint (Optimization.qcSinMin θLo θHi)
          (Optimization.qcSinMax θLo θHi) j) := rfl

/-- Quadratic generation cost objective `(10a)` evaluated on unrotated generator powers. -/
noncomputable def rqcObjective [Fintype Gen] (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) : ℝ :=
  ∑ k : Gen,
    (net.c2 k * (unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)) ^ 2 +
      net.c1 k * unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) + net.c0 k)

/-- Definitional equality for `rqcObjective`. -/
lemma rqcObjective_def [Fintype Gen] (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    rqcObjective net ψ pt =
      ∑ k : Gen,
        (net.c2 k * (unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k)) ^ 2 +
          net.c1 k * unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) + net.c0 k) := rfl

/-- Repaired RQC linearized branch power flow equations (`(10j)`–`(10m)`), using receiving-bus
angle $\psi_m$ and rotating $(\tilde{c}_{lm}, \tilde{s}_{lm})$ by
$\alpha = 2\delta_{lm} + \psi_l + \psi_m$ at the receiving terminal. -/
def IsRQCLineFlowEquations (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) : Prop :=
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

/-- Definitional equality for `IsRQCLineFlowEquations`. -/
lemma isRQCLineFlowEquations_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCLineFlowEquations net ψ pt =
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

/-- Logical equivalence unfolding `IsRQCLineFlowEquations`. -/
@[simp, grind =] lemma isRQCLineFlowEquations_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCLineFlowEquations net ψ pt ↔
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

/-- RQC trigonometric envelope and 16-corner extreme-point box-lift linking (`(10p)`, subsuming
`(10q)` / `(5n)`). -/
def IsRQCTrilinearLinking (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := rqcThetaLo net ψ e
    let θHi := rqcThetaHi net ψ e
    let arg := rqcArg net ψ pt e
    Optimization.InQCCosEnvelope θLo θHi arg (pt.cLift e) ∧
    Optimization.InQCSinEnvelope θLo θHi arg (pt.sLift e) ∧
    (∀ k, 0 ≤ pt.lam e k) ∧ (∑ k, pt.lam e k = 1) ∧
    (∑ k, pt.lam e k • Optimization.boxLiftVertex (net.vmin l) (net.vmax l)
      (net.vmin m) (net.vmax m) (rqcBoxCorners θLo θHi) k =
      (pt.v l, pt.v m, pt.cLift e, pt.sLift e, pt.cTilde e, pt.sTilde e))

/-- Definitional equality for `IsRQCTrilinearLinking`. -/
lemma isRQCTrilinearLinking_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCTrilinearLinking net ψ pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let θLo := rqcThetaLo net ψ e
        let θHi := rqcThetaHi net ψ e
        let arg := rqcArg net ψ pt e
        Optimization.InQCCosEnvelope θLo θHi arg (pt.cLift e) ∧
        Optimization.InQCSinEnvelope θLo θHi arg (pt.sLift e) ∧
        (∀ k, 0 ≤ pt.lam e k) ∧ (∑ k, pt.lam e k = 1) ∧
        (∑ k, pt.lam e k • Optimization.boxLiftVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (rqcBoxCorners θLo θHi) k =
          (pt.v l, pt.v m, pt.cLift e, pt.sLift e, pt.cTilde e, pt.sTilde e))) := rfl

/-- Logical equivalence unfolding `IsRQCTrilinearLinking`. -/
@[simp, grind =] lemma isRQCTrilinearLinking_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCTrilinearLinking net ψ pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let θLo := rqcThetaLo net ψ e
        let θHi := rqcThetaHi net ψ e
        let arg := rqcArg net ψ pt e
        Optimization.InQCCosEnvelope θLo θHi arg (pt.cLift e) ∧
        Optimization.InQCSinEnvelope θLo θHi arg (pt.sLift e) ∧
        (∀ k, 0 ≤ pt.lam e k) ∧ (∑ k, pt.lam e k = 1) ∧
        (∑ k, pt.lam e k • Optimization.boxLiftVertex (net.vmin l) (net.vmax l)
          (net.vmin m) (net.vmax m) (rqcBoxCorners θLo θHi) k =
          (pt.v l, pt.v m, pt.cLift e, pt.sLift e, pt.cTilde e, pt.sTilde e)) :=
  Iff.rfl

/-- Repaired RQC sending-end squared current magnitude constraint (`(10n)`–`(10o)` using lifted
variables $w_{ll}, w_{mm}$ in place of $V_l^2, V_m^2$ to preserve convexity). -/
def IsRQCCurrentBounds (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) : Prop :=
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

/-- Definitional equality for `IsRQCCurrentBounds`. -/
lemma isRQCCurrentBounds_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCCurrentBounds net ψ pt =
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

/-- Logical equivalence unfolding `IsRQCCurrentBounds`. -/
@[simp, grind =] lemma isRQCCurrentBounds_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCCurrentBounds net ψ pt ↔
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

section RQCFiniteFeasibility

variable [DecidableEq Bus] [Fintype Gen] [Fintype Line]

/-- Nodal active and reactive power balance (`(10b)`–`(10c)`) in the RQC relaxation. -/
def IsRQCPowerFlowBalance (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) : Prop :=
  ∀ i : Bus,
    busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
      (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * pt.w i +
        busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
    busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
      -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * pt.w i +
        busSendSum net pt.qSend i + busRecvSum net pt.qRecv i

/-- Definitional equality for `IsRQCPowerFlowBalance`. -/
lemma isRQCPowerFlowBalance_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCPowerFlowBalance net ψ pt =
      (∀ i : Bus,
        busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
          (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * pt.w i +
            busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
          -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * pt.w i +
            busSendSum net pt.qSend i + busRecvSum net pt.qRecv i) := rfl

/-- Logical equivalence unfolding `IsRQCPowerFlowBalance`. -/
@[simp, grind =] lemma isRQCPowerFlowBalance_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCPowerFlowBalance net ψ pt ↔
      ∀ i : Bus,
        busGenSum net pt.pg i - rotP (ψ i) (net.pd i) (net.qd i) =
          (net.gSh i * Real.cos (ψ i) - net.bSh i * Real.sin (ψ i)) * pt.w i +
            busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - rotQ (ψ i) (net.pd i) (net.qd i) =
          -(net.gSh i * Real.sin (ψ i) + net.bSh i * Real.cos (ψ i)) * pt.w i +
            busSendSum net pt.qSend i + busRecvSum net pt.qRecv i :=
  Iff.rfl

/-- Full repaired multi-angle RQC relaxation feasibility predicate `(10b)`–`(10p)`. -/
def IsRQCFeasible (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) : Prop :=
  IsRQCPowerFlowBalance net ψ pt ∧
  (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
    Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
  (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
  (∀ k : Gen,
    net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
    unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
    net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
    unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
  (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
  (∀ e : Line, net.thetaMin e ≤ rqcThetaDiff net pt e ∧ rqcThetaDiff net pt e ≤ net.thetaMax e) ∧
  IsRQCLineFlowEquations net ψ pt ∧
  (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
    pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
  IsRQCTrilinearLinking net ψ pt ∧
  IsRQCCurrentBounds net ψ pt

/-- Definitional equality for `IsRQCFeasible`. -/
lemma isRQCFeasible_def (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCFeasible net ψ pt =
      (IsRQCPowerFlowBalance net ψ pt ∧
      (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
        Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen,
        net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
        net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ rqcThetaDiff net pt e ∧
        rqcThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsRQCLineFlowEquations net ψ pt ∧
      (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
        pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
      IsRQCTrilinearLinking net ψ pt ∧
      IsRQCCurrentBounds net ψ pt) := rfl

/-- Logical equivalence unfolding `IsRQCFeasible`. -/
@[simp, grind =] lemma isRQCFeasible_iff (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : RotatedQCPoint Bus Gen Line) :
    IsRQCFeasible net ψ pt ↔
      IsRQCPowerFlowBalance net ψ pt ∧
      (∀ i : Bus, (net.vmin i) ^ 2 ≤ pt.w i ∧ pt.w i ≤ (net.vmax i) ^ 2 ∧
        Optimization.IsQuadEnvelope (net.vmin i) (net.vmax i) (pt.v i) (pt.w i)) ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen,
        net.pgMin k ≤ unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.pgMax k ∧
        net.qgMin k ≤ unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ∧
        unrotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ rqcThetaDiff net pt e ∧
        rqcThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsRQCLineFlowEquations net ψ pt ∧
      (∀ e : Line, pt.pSend e ^ 2 + pt.qSend e ^ 2 ≤ net.sMax e ^ 2 ∧
        pt.pRecv e ^ 2 + pt.qRecv e ^ 2 ≤ net.sMax e ^ 2) ∧
      IsRQCTrilinearLinking net ψ pt ∧
      IsRQCCurrentBounds net ψ pt :=
  Iff.rfl

end RQCFiniteFeasibility

end RQCFeasibilityDefs

/-! ### Lifting AC OPF solutions, current nonnegativity, and full RQC convexity -/

section RQCSoundnessAndConvexity

variable {Bus Gen Line : Type*}

private noncomputable def rqcIntervalWeight (a b x : ℝ) (i : Fin 2) : ℝ :=
  if a < b then (if i = 0 then (b - x) / (b - a) else (x - a) / (b - a))
  else (if i = 0 then 1 else 0)

private lemma rqcIntervalWeight_nonneg {a b x : ℝ} (hx : x ∈ Set.Icc a b) (i : Fin 2) :
    0 ≤ rqcIntervalWeight a b x i := by
  dsimp only [rqcIntervalWeight]
  by_cases hlt : a < b
  · fin_cases i
    · simpa [hlt] using div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hlt).le
    · simpa [hlt] using div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
  · fin_cases i <;> simp [hlt]

private lemma rqcIntervalWeight_sum (a b x : ℝ) : ∑ i : Fin 2, rqcIntervalWeight a b x i = 1 := by
  rw [Fin.sum_univ_two]
  dsimp only [rqcIntervalWeight]
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte, Fin.isValue]
    have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp
    ring
  · simp [hlt]

private lemma rqcIntervalWeight_mul_sum {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    ∑ i : Fin 2, rqcIntervalWeight a b x i * Optimization.boxEndpoint a b i = x := by
  rw [Fin.sum_univ_two, Optimization.boxEndpoint_zero, Optimization.boxEndpoint_one]
  dsimp only [rqcIntervalWeight]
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

private lemma rqc_cos_mem_inQCCosEnvelope {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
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

private lemma rqc_sin_mem_inQCSinEnvelope {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxle : xLo ≤ xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Optimization.InQCSinEnvelope xLo xHi x (Real.sin x) := by
  rcases hxle.eq_or_lt with rfl | hxlt
  · obtain rfl : x = xLo := le_antisymm hx.2 hx.1
    rw [Optimization.inQCSinEnvelope_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    obtain rfl : x = 0 := le_antisymm h1 h2
    simp
  · exact Optimization.sin_mem_inQCSinEnvelope hxLo hxlt hxHi hx

private lemma rqc_qcCosMin_le_cos {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
    (hxle : xLo ≤ xHi) (hxHi : xHi ≤ Real.pi / 2) (hx : x ∈ Set.Icc xLo xHi) :
    Optimization.qcCosMin xLo xHi ≤ Real.cos x := by
  rcases hxle.eq_or_lt with rfl | hxlt
  · obtain rfl : x = xLo := le_antisymm hx.2 hx.1
    rw [Optimization.qcCosMin_def, min_self]
  · exact Optimization.qcCosMin_le_cos hxLo hxlt hxHi hx

private lemma rqc_cos_le_qcCosMax {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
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

private lemma rqc_qcSinMin_le_sin {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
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

private lemma rqc_sin_le_qcSinMax {xLo xHi x : ℝ} (hxLo : -(Real.pi / 2) ≤ xLo)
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

/-- Canonical lifting of a polar AC OPF operating point `pt` to a `RotatedQCPoint` under bus
rotation angles `ψ : Bus → ℝ`, applying `rotateACPoint net ψ pt`, lifting `w_i = V_i^2` and
rotated bilinear/trilinear variables, and populating factorized 16-corner box weights. -/
noncomputable def liftACToRQC (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) : RotatedQCPoint Bus Gen Line where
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
  lam := fun e k ↦
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := rqcThetaLo net ψ e
    let θHi := rqcThetaHi net ψ e
    let arg := acThetaDiff net pt e - net.delta e - ψ l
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
        (if r = 0 then (cHi - Real.cos arg) / (cHi - cLo) else (Real.cos arg - cLo) / (cHi - cLo))
      else (if r = 0 then 1 else 0)
    let sLo := Optimization.qcSinMin θLo θHi
    let sHi := Optimization.qcSinMax θLo θHi
    let αS : Fin 2 → ℝ := fun r ↦
      if sLo < sHi then
        (if r = 0 then (sHi - Real.sin arg) / (sHi - sLo) else (Real.sin arg - sLo) / (sHi - sLo))
      else (if r = 0 then 1 else 0)
    wL k.1 * wM k.2.1 * (αC k.2.2.1 * αS k.2.2.2)

@[simp, grind =] lemma liftACToRQC_pg (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (k : Gen) :
    (liftACToRQC net ψ pt).pg k = rotP (ψ (net.genBus k)) (pt.pg k) (pt.qg k) := rfl
@[simp, grind =] lemma liftACToRQC_qg (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (k : Gen) :
    (liftACToRQC net ψ pt).qg k = rotQ (ψ (net.genBus k)) (pt.pg k) (pt.qg k) := rfl
@[simp, grind =] lemma liftACToRQC_v (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToRQC net ψ pt).v i = pt.v i := rfl
@[simp, grind =] lemma liftACToRQC_θ (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToRQC net ψ pt).θ i = pt.θ i := rfl
@[simp, grind =] lemma liftACToRQC_w (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (i : Bus) :
    (liftACToRQC net ψ pt).w i = (pt.v i) ^ 2 := rfl
@[simp, grind =] lemma liftACToRQC_pSend (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).pSend e = rotP (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e) := rfl
@[simp, grind =] lemma liftACToRQC_qSend (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).qSend e = rotQ (ψ (net.fromBus e)) (pt.pSend e) (pt.qSend e) := rfl
@[simp, grind =] lemma liftACToRQC_pRecv (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).pRecv e = rotP (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e) := rfl
@[simp, grind =] lemma liftACToRQC_qRecv (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).qRecv e = rotQ (ψ (net.toBus e)) (pt.pRecv e) (pt.qRecv e) := rfl
@[simp, grind =] lemma liftACToRQC_cTilde (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).cTilde e =
      pt.v (net.fromBus e) * pt.v (net.toBus e) *
        Real.cos (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e)) := rfl
@[simp, grind =] lemma liftACToRQC_sTilde (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).sTilde e =
      pt.v (net.fromBus e) * pt.v (net.toBus e) *
        Real.sin (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e)) := rfl
@[simp, grind =] lemma liftACToRQC_cLift (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).cLift e =
      Real.cos (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e)) := rfl
@[simp, grind =] lemma liftACToRQC_sLift (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).sLift e =
      Real.sin (acThetaDiff net pt e - net.delta e - ψ (net.fromBus e)) := rfl
@[simp, grind =] lemma liftACToRQC_ell (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    (liftACToRQC net ψ pt).ell e =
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

private lemma liftACToRQC_trilinear_e {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    (ψ : Bus → ℝ) (hθ : ∀ e : Line, -(Real.pi / 2) ≤ rqcThetaLo net ψ e ∧
      rqcThetaHi net ψ e ≤ Real.pi / 2)
    {pt : ACOperatingPoint Bus Gen Line}
    (hv : ∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i)
    (hδθ : ∀ e : Line, net.thetaMin e ≤ acThetaDiff net pt e ∧
      acThetaDiff net pt e ≤ net.thetaMax e) (e : Line) :
    let l := net.fromBus e
    let m := net.toBus e
    let θLo := rqcThetaLo net ψ e
    let θHi := rqcThetaHi net ψ e
    let q := liftACToRQC net ψ pt
    Optimization.InQCCosEnvelope θLo θHi (rqcArg net ψ q e) (q.cLift e) ∧
    Optimization.InQCSinEnvelope θLo θHi (rqcArg net ψ q e) (q.sLift e) ∧
    (∀ k, 0 ≤ q.lam e k) ∧ (∑ k, q.lam e k = 1) ∧
    (∑ k, q.lam e k • Optimization.boxLiftVertex (net.vmin l) (net.vmax l)
      (net.vmin m) (net.vmax m) (rqcBoxCorners θLo θHi) k =
      (q.v l, q.v m, q.cLift e, q.sLift e, q.cTilde e, q.sTilde e)) := by
  dsimp only
  set l := net.fromBus e
  set m := net.toBus e
  set θLo := rqcThetaLo net ψ e
  set θHi := rqcThetaHi net ψ e
  set x := acThetaDiff net pt e - net.delta e - ψ l
  have hvl_bds := (hwf.1 l).2
  have hvm_bds := (hwf.1 m).2
  have hθ_bds : θLo ≤ θHi := by
    simp only [θLo, θHi, rqcThetaLo_apply, rqcThetaHi_apply]
    linarith [(hwf.2.2 e).2.2.2.2]
  have hx_mem : x ∈ Set.Icc θLo θHi := by
    simp only [x, θLo, θHi, rqcThetaLo_apply, rqcThetaHi_apply, Set.mem_Icc]
    exact ⟨by linarith [(hδθ e).1], by linarith [(hδθ e).2]⟩
  have hθpi := hθ e
  have hcos_mem := rqc_cos_mem_inQCCosEnvelope hθpi.1 hθ_bds hθpi.2 hx_mem
  have hsin_mem := rqc_sin_mem_inQCSinEnvelope hθpi.1 hθ_bds hθpi.2 hx_mem
  have hc_mem : Real.cos x ∈ Set.Icc (Optimization.qcCosMin θLo θHi)
      (Optimization.qcCosMax θLo θHi) :=
    ⟨rqc_qcCosMin_le_cos hθpi.1 hθ_bds hθpi.2 hx_mem,
      rqc_cos_le_qcCosMax hθpi.1 hθ_bds hθpi.2 hx_mem⟩
  have hs_mem : Real.sin x ∈ Set.Icc (Optimization.qcSinMin θLo θHi)
      (Optimization.qcSinMax θLo θHi) :=
    ⟨rqc_qcSinMin_le_sin hθpi.1 hθ_bds hθpi.2 hx_mem,
      rqc_sin_le_qcSinMax hθpi.1 hθ_bds hθpi.2 hx_mem⟩
  have hc_le : Optimization.qcCosMin θLo θHi ≤ Optimization.qcCosMax θLo θHi :=
    hc_mem.1.trans hc_mem.2
  have hs_le : Optimization.qcSinMin θLo θHi ≤ Optimization.qcSinMax θLo θHi :=
    hs_mem.1.trans hs_mem.2
  let wL := rqcIntervalWeight (net.vmin l) (net.vmax l) (pt.v l)
  let wM := rqcIntervalWeight (net.vmin m) (net.vmax m) (pt.v m)
  let αC := rqcIntervalWeight (Optimization.qcCosMin θLo θHi)
    (Optimization.qcCosMax θLo θHi) (Real.cos x)
  let αS := rqcIntervalWeight (Optimization.qcSinMin θLo θHi)
    (Optimization.qcSinMax θLo θHi) (Real.sin x)
  let α : Fin 2 × Fin 2 → ℝ := fun p ↦ αC p.1 * αS p.2
  have hwL0 : ∀ i, 0 ≤ wL i := fun i ↦ rqcIntervalWeight_nonneg (hv l) i
  have hwM0 : ∀ j, 0 ≤ wM j := fun j ↦ rqcIntervalWeight_nonneg (hv m) j
  have hαC0 : ∀ r, 0 ≤ αC r := fun r ↦ rqcIntervalWeight_nonneg hc_mem r
  have hαS0 : ∀ r, 0 ≤ αS r := fun r ↦ rqcIntervalWeight_nonneg hs_mem r
  have hwL1 : ∑ i, wL i = 1 := rqcIntervalWeight_sum _ _ _
  have hwM1 : ∑ j, wM j = 1 := rqcIntervalWeight_sum _ _ _
  have hαC1 : ∑ r, αC r = 1 := rqcIntervalWeight_sum _ _ _
  have hαS1 : ∑ r, αS r = 1 := rqcIntervalWeight_sum _ _ _
  have hwLx : ∑ i, wL i * Optimization.boxEndpoint (net.vmin l) (net.vmax l) i = pt.v l :=
    rqcIntervalWeight_mul_sum hvl_bds (hv l)
  have hwMx : ∑ j, wM j * Optimization.boxEndpoint (net.vmin m) (net.vmax m) j = pt.v m :=
    rqcIntervalWeight_mul_sum hvm_bds (hv m)
  have hαCx : ∑ r, αC r * Optimization.boxEndpoint (Optimization.qcCosMin θLo θHi)
      (Optimization.qcCosMax θLo θHi) r = Real.cos x :=
    rqcIntervalWeight_mul_sum hc_le hc_mem
  have hαSx : ∑ r, αS r * Optimization.boxEndpoint (Optimization.qcSinMin θLo θHi)
      (Optimization.qcSinMax θLo θHi) r = Real.sin x :=
    rqcIntervalWeight_mul_sum hs_le hs_mem
  have hα1 : ∑ p : Fin 2 × Fin 2, α p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [α, ← Finset.mul_sum, hαS1, mul_one, hαC1]
  have hα_cs : ∑ p : Fin 2 × Fin 2, α p • rqcBoxCorners θLo θHi p = (Real.cos x, Real.sin x) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, rqcBoxCorners_def, α,
        Fintype.sum_prod_type]
      simp_rw [show ∀ a b : Fin 2, αC a * αS b *
          Optimization.boxEndpoint (Optimization.qcCosMin θLo θHi)
            (Optimization.qcCosMax θLo θHi) a =
          (αC a * Optimization.boxEndpoint (Optimization.qcCosMin θLo θHi)
            (Optimization.qcCosMax θLo θHi) a) * αS b by intros; ring,
        ← Finset.mul_sum, hαS1, mul_one, hαCx]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, rqcBoxCorners_def, α,
        Fintype.sum_prod_type]
      simp_rw [show ∀ a b : Fin 2, αC a * αS b *
          Optimization.boxEndpoint (Optimization.qcSinMin θLo θHi)
            (Optimization.qcSinMax θLo θHi) b =
          αC a * (αS b * Optimization.boxEndpoint (Optimization.qcSinMin θLo θHi)
            (Optimization.qcSinMax θLo θHi) b) by intros; ring,
        ← Finset.mul_sum, hαSx, ← Finset.sum_mul, hαC1, one_mul]
  have hlam_eq : ∀ k : Fin 2 × Fin 2 × (Fin 2 × Fin 2),
      (liftACToRQC net ψ pt).lam e k = wL k.1 * wM k.2.1 * α k.2.2 := fun _ ↦ rfl
  have hsum_one : ∑ k : Fin 2 × Fin 2 × (Fin 2 × Fin 2),
      wL k.1 * wM k.2.1 * α k.2.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have h_inner : ∀ i : Fin 2,
        ∑ jz : Fin 2 × (Fin 2 × Fin 2), wL i * wM jz.1 * α jz.2 = wL i := by
      intro i
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hα1, mul_one, ← Finset.mul_sum, hwM1, mul_one]
    simp_rw [h_inner, hwL1]
  have harg_eq : rqcArg net ψ (liftACToRQC net ψ pt) e = x := rfl
  refine ⟨by rwa [harg_eq], by rwa [harg_eq],
    fun k ↦ mul_nonneg (mul_nonneg (hwL0 k.1) (hwM0 k.2.1))
      (mul_nonneg (hαC0 k.2.2.1) (hαS0 k.2.2.2)),
    by simpa only [hlam_eq] using hsum_one,
    Optimization.boxLiftVertex_factorized_sum hwL1 hwM1 hα1 hwLx hwMx hα_cs⟩

/-- **Soundness of the multi-angle RQC relaxation `(10)`**: under well-formed network parameters
and shifted angle bounds `[rqcThetaLo, rqcThetaHi] ⊆ [-π/2, π/2]`, every AC OPF feasible point
lifts via `liftACToRQC` to an RQC-feasible point with identical objective value. -/
theorem liftACToRQC_isRQCFeasible [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ)
    (hθ : ∀ e : Line, -(Real.pi / 2) ≤ rqcThetaLo net ψ e ∧ rqcThetaHi net ψ e ≤ Real.pi / 2)
    {pt : ACOperatingPoint Bus Gen Line} (hfeas : IsACOPFFeasible net pt) :
    IsRQCFeasible net ψ (liftACToRQC net ψ pt) := by
  have hrot := (isRotatedACOPFFeasible_rotateACPoint_iff hwf ψ pt).2 hfeas
  rcases hrot with ⟨hbal, href, hgen, hv, hδθ, hflow, hthm⟩
  refine ⟨?_, ?_, href, hgen, hv, hδθ, ?_, hthm, ?_, ?_⟩
  · intro i
    simpa only [busGenSum_def, busSendSum_def, busRecvSum_def, liftACToRQC_pg, liftACToRQC_qg,
      liftACToRQC_w, liftACToRQC_pSend, liftACToRQC_qSend, liftACToRQC_pRecv, liftACToRQC_qRecv,
      rotateACPoint_pg, rotateACPoint_qg, rotateACPoint_v, rotateACPoint_pSend,
      rotateACPoint_qSend, rotateACPoint_pRecv, rotateACPoint_qRecv] using hbal i
  · intro i
    have hvi := hv i
    have hlo : (net.vmin i) ^ 2 ≤ (pt.v i) ^ 2 :=
      pow_le_pow_left₀ (hwf.1 i).1 hvi.1 2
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
        Real.cos α * (liftACToRQC net ψ pt).cTilde e -
          Real.sin α * (liftACToRQC net ψ pt).sTilde e =
        pt.v m * pt.v l * Real.cos (acThetaDiff net pt e + net.delta e + ψ m) := by
      simp only [liftACToRQC_cTilde, liftACToRQC_sTilde]
      dsimp only [l, m]
      have hca := Real.cos_add α arg
      rw [hsum_arg] at hca
      calc Real.cos α * (pt.v l * pt.v m * Real.cos arg) -
              Real.sin α * (pt.v l * pt.v m * Real.sin arg)
          = pt.v m * pt.v l * (Real.cos α * Real.cos arg - Real.sin α * Real.sin arg) := by ring
        _ = pt.v m * pt.v l * Real.cos (acThetaDiff net pt e + net.delta e + ψ m) := by rw [← hca]
    have hsin_rot :
        Real.sin α * (liftACToRQC net ψ pt).cTilde e +
          Real.cos α * (liftACToRQC net ψ pt).sTilde e =
        pt.v m * pt.v l * Real.sin (acThetaDiff net pt e + net.delta e + ψ m) := by
      simp only [liftACToRQC_cTilde, liftACToRQC_sTilde]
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
    · simp only [liftACToRQC_pSend, liftACToRQC_w, liftACToRQC_cTilde]
      linear_combination hpS
    · simp only [liftACToRQC_qSend, liftACToRQC_w, liftACToRQC_sTilde]
      linear_combination hqS
    · simp only [liftACToRQC_pRecv, liftACToRQC_w]
      rw [hcos_rot]
      linear_combination hpR
    · simp only [liftACToRQC_qRecv, liftACToRQC_w]
      rw [hsin_rot]
      linear_combination hqR
  · exact liftACToRQC_trilinear_e hwf ψ hθ hv hδθ
  · intro e
    have hcur := rotated_ac_current_sq_eq hwf hflow e
    dsimp only at hcur
    have hθ_eq : acThetaDiff net (rotateACPoint net ψ pt) e = acThetaDiff net pt e := rfl
    simp only [rotateACPoint_pSend, rotateACPoint_qSend, rotateACPoint_v, hθ_eq] at hcur
    exact ⟨by simpa only [liftACToRQC_pSend, liftACToRQC_qSend, liftACToRQC_w, liftACToRQC_cTilde,
          liftACToRQC_sTilde, liftACToRQC_ell] using hcur.le,
      by simp only [liftACToRQC_ell, liftACToRQC_w, liftACToRQC_cTilde, liftACToRQC_sTilde]⟩

/-- The RQC objective at `liftACToRQC net ψ pt` equals the AC OPF objective at `pt` identically.
-/
theorem rqcObjective_liftACToRQC [Fintype Gen] (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ)
    (pt : ACOperatingPoint Bus Gen Line) :
    rqcObjective net ψ (liftACToRQC net ψ pt) = acObjective net pt := by
  simp only [rqcObjective_def, acObjective_def, liftACToRQC_pg, liftACToRQC_qg, unrotP_rot]

/-- **RQC lower-bound theorem**: every AC OPF feasible point `pt` (under well-formed parameters
and shifted angle bounds in `[-π/2, π/2]`) yields an RQC-feasible point with objective at most
`acObjective net pt`. -/
theorem rqc_objective_le_ac_objective [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ)
    (hθ : ∀ e : Line, -(Real.pi / 2) ≤ rqcThetaLo net ψ e ∧ rqcThetaHi net ψ e ≤ Real.pi / 2)
    {pt : ACOperatingPoint Bus Gen Line} (hfeas : IsACOPFFeasible net pt) :
    ∃ q : RotatedQCPoint Bus Gen Line,
      IsRQCFeasible net ψ q ∧ rqcObjective net ψ q ≤ acObjective net pt :=
  ⟨liftACToRQC net ψ pt, liftACToRQC_isRQCFeasible hwf ψ hθ hfeas,
    (rqcObjective_liftACToRQC net ψ pt).le⟩

/-- **Nonnegativity of lifted rotated current magnitude squared**: at every RQC-feasible point of
a well-formed power network, `0 ≤ pt.ell e` holds for every branch `e` (including at the boundary
`pt.w l = 0`, where `pt.v l = 0` forces `pt.cTilde e = 0` and `pt.sTilde e = 0`). -/
theorem rqc_ell_nonneg [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) {ψ : Bus → ℝ}
    {pt : RotatedQCPoint Bus Gen Line} (hfeas : IsRQCFeasible net ψ pt) (e : Line) :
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
          (net.vmin m) (net.vmax m) (rqcBoxCorners (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)) k =
          (pt.v l, pt.v m, pt.cLift e, pt.sLift e, pt.cTilde e, pt.sTilde e) :=
      htril.2.2.2.2
    have hsum_fst :
        ∑ k, pt.lam e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 = 0 := by
      have h1 := congrArg Prod.fst hlam_sum
      simpa [Prod.fst_sum, smul_eq_mul, Optimization.boxLiftVertex_def, hvl0] using h1
    have hterm0 : ∀ k : Fin 2 × Fin 2 × (Fin 2 × Fin 2),
        pt.lam e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hlam0 k)
        ((hwf.1 l).1.trans (Optimization.boxEndpoint_mem_Icc (hwf.1 l).2 k.1).1)).mp hsum_fst
      exact fun k ↦ hall k (Finset.mem_univ k)
    have hc0 : pt.cTilde e = 0 := by
      have h5 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1) hlam_sum
      have hsum5 : pt.cTilde e = ∑ k, pt.lam e k *
          (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            (rqcBoxCorners (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) k.2.2).1) := by
        simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, Optimization.boxLiftVertex_def] using
          h5.symm
      rw [hsum5]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      calc
        pt.lam e k * (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            (rqcBoxCorners (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) k.2.2).1)
          = (pt.lam e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1) *
              (Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
                (rqcBoxCorners (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) k.2.2).1) := by ring
        _ = 0 := by rw [hterm0 k, zero_mul]
    have hs0 : pt.sTilde e = 0 := by
      have h6 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.2) hlam_sum
      have hsum6 : pt.sTilde e = ∑ k, pt.lam e k *
          (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            (rqcBoxCorners (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) k.2.2).2) := by
        simpa [Prod.snd_sum, smul_eq_mul, Optimization.boxLiftVertex_def] using h6.symm
      rw [hsum6]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      calc
        pt.lam e k * (Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1 *
            Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
            (rqcBoxCorners (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) k.2.2).2)
          = (pt.lam e k * Optimization.boxEndpoint (net.vmin l) (net.vmax l) k.1) *
              (Optimization.boxEndpoint (net.vmin m) (net.vmax m) k.2.1 *
                (rqcBoxCorners (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) k.2.2).2) := by ring
        _ = 0 := by rw [hterm0 k, zero_mul]
    rw [hcur.2, hwl0, hc0, hs0]
    nlinarith [sq_nonneg (net.yMag e), hwm.nonneg]

/-- **Convexity of the repaired RQC feasible region `(10)`**: for any well-formed power network
and bus rotation angles `ψ`, the set `{pt | IsRQCFeasible net ψ pt}` is convex in
`RotatedQCPoint Bus Gen Line`. -/
theorem convex_isRQCFeasible [DecidableEq Bus] [Fintype Gen] [Fintype Line]
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ) :
    Convex ℝ {pt : RotatedQCPoint Bus Gen Line | IsRQCFeasible net ψ pt} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, isRQCFeasible_iff] at hp hq ⊢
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
      simp only [busGenSum_def, rqcPoint_add_pg, rqcPoint_smul_pg, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hgsQ : busGenSum net (a • p + b • q).qg i =
        a * busGenSum net p.qg i + b * busGenSum net q.qg i := by
      simp only [busGenSum_def, rqcPoint_add_qg, rqcPoint_smul_qg, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hsP : busSendSum net (a • p + b • q).pSend i =
        a * busSendSum net p.pSend i + b * busSendSum net q.pSend i := by
      simp only [busSendSum_def, rqcPoint_add_pSend, rqcPoint_smul_pSend, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hsQ : busSendSum net (a • p + b • q).qSend i =
        a * busSendSum net p.qSend i + b * busSendSum net q.qSend i := by
      simp only [busSendSum_def, rqcPoint_add_qSend, rqcPoint_smul_qSend, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hrP : busRecvSum net (a • p + b • q).pRecv i =
        a * busRecvSum net p.pRecv i + b * busRecvSum net q.pRecv i := by
      simp only [busRecvSum_def, rqcPoint_add_pRecv, rqcPoint_smul_pRecv, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hrQ : busRecvSum net (a • p + b • q).qRecv i =
        a * busRecvSum net p.qRecv i + b * busRecvSum net q.qRecv i := by
      simp only [busRecvSum_def, rqcPoint_add_qRecv, rqcPoint_smul_qRecv, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    constructor
    · rw [hgsP, hsP, hrP, rqcPoint_add_w, rqcPoint_smul_w, rqcPoint_smul_w]
      linear_combination a * hP1 + b * hP2 + rotP (ψ i) (net.pd i) (net.qd i) * hab
    · rw [hgsQ, hsQ, hrQ, rqcPoint_add_w, rqcPoint_smul_w, rqcPoint_smul_w]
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
    rw [rqcPoint_add_θ, rqcPoint_smul_θ, rqcPoint_smul_θ, hp.2.2.1 r hr, hq.2.2.1 r hr]
    ring
  · intro k
    have huP : unrotP (ψ (net.genBus k)) ((a • p + b • q).pg k) ((a • p + b • q).qg k) =
        a * unrotP (ψ (net.genBus k)) (p.pg k) (p.qg k) +
        b * unrotP (ψ (net.genBus k)) (q.pg k) (q.qg k) := by
      simp only [unrotP_apply, rqcPoint_add_pg, rqcPoint_smul_pg, rqcPoint_add_qg, rqcPoint_smul_qg]
      ring
    have huQ : unrotQ (ψ (net.genBus k)) ((a • p + b • q).pg k) ((a • p + b • q).qg k) =
        a * unrotQ (ψ (net.genBus k)) (p.pg k) (p.qg k) +
        b * unrotQ (ψ (net.genBus k)) (q.pg k) (q.qg k) := by
      simp only [unrotQ_apply, rqcPoint_add_pg, rqcPoint_smul_pg, rqcPoint_add_qg, rqcPoint_smul_qg]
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
    have hdiff : rqcThetaDiff net (a • p + b • q) e =
        a * rqcThetaDiff net p e + b * rqcThetaDiff net q e := by
      simp only [rqcThetaDiff_apply, rqcPoint_add_θ, rqcPoint_smul_θ]; ring
    rw [hdiff]
    exact ⟨hlin_le_l _ _ _ (hp.2.2.2.2.2.1 e).1 (hq.2.2.2.2.2.1 e).1,
      hlin_le_r _ _ _ (hp.2.2.2.2.2.1 e).2 (hq.2.2.2.2.2.1 e).2⟩
  · intro e
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp.2.2.2.2.2.2.1 e
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq.2.2.2.2.2.2.1 e
    simp only [rqcPoint_add_pSend, rqcPoint_smul_pSend, rqcPoint_add_qSend, rqcPoint_smul_qSend,
      rqcPoint_add_pRecv, rqcPoint_smul_pRecv, rqcPoint_add_qRecv, rqcPoint_smul_qRecv,
      rqcPoint_add_w, rqcPoint_smul_w, rqcPoint_add_cTilde, rqcPoint_smul_cTilde,
      rqcPoint_add_sTilde, rqcPoint_smul_sTilde]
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
      smul_eq_mul, rqcPoint_add_pSend, rqcPoint_smul_pSend, rqcPoint_add_qSend, rqcPoint_smul_qSend,
      rqcPoint_add_pRecv, rqcPoint_smul_pRecv, rqcPoint_add_qRecv, rqcPoint_smul_qRecv] using
      And.intro hS hR
  · intro e
    have harg : rqcArg net ψ (a • p + b • q) e =
        a * rqcArg net ψ p e + b * rqcArg net ψ q e := by
      simp only [rqcArg_apply, rqcThetaDiff_apply, rqcPoint_add_θ, rqcPoint_smul_θ]
      calc a * p.θ (net.fromBus e) + b * q.θ (net.fromBus e) -
            (a * p.θ (net.toBus e) + b * q.θ (net.toBus e)) -
            net.delta e - ψ (net.fromBus e)
          = a * p.θ (net.fromBus e) + b * q.θ (net.fromBus e) -
              (a * p.θ (net.toBus e) + b * q.θ (net.toBus e)) -
              (a + b) * (net.delta e + ψ (net.fromBus e)) := by rw [hab, one_mul]; ring
        _ = a * (p.θ (net.fromBus e) - p.θ (net.toBus e) - net.delta e - ψ (net.fromBus e)) +
            b * (q.θ (net.fromBus e) - q.θ (net.toBus e) - net.delta e - ψ (net.fromBus e)) := by
            ring
    have hp_bds : rqcThetaLo net ψ e ≤ rqcArg net ψ p e ∧
        rqcArg net ψ p e ≤ rqcThetaHi net ψ e := by
      simp only [rqcThetaLo_apply, rqcThetaHi_apply, rqcArg_apply]
      exact ⟨by linarith [(hp.2.2.2.2.2.1 e).1], by linarith [(hp.2.2.2.2.2.1 e).2]⟩
    have hq_bds : rqcThetaLo net ψ e ≤ rqcArg net ψ q e ∧
        rqcArg net ψ q e ≤ rqcThetaHi net ψ e := by
      simp only [rqcThetaLo_apply, rqcThetaHi_apply, rqcArg_apply]
      exact ⟨by linarith [(hq.2.2.2.2.2.1 e).1], by linarith [(hq.2.2.2.2.2.1 e).2]⟩
    have hpc := Optimization.convex_inQCCosEnvelope (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
      (x := (rqcArg net ψ p e, p.cLift e)) ⟨hp_bds.1, hp_bds.2, (hp.2.2.2.2.2.2.2.2.1 e).1⟩
      (y := (rqcArg net ψ q e, q.cLift e)) ⟨hq_bds.1, hq_bds.2, (hq.2.2.2.2.2.2.2.2.1 e).1⟩
      ha hb hab
    have hps := Optimization.convex_inQCSinEnvelope (rqcThetaLo net ψ e) (rqcThetaHi net ψ e)
      (x := (rqcArg net ψ p e, p.sLift e)) ⟨hp_bds.1, hp_bds.2, (hp.2.2.2.2.2.2.2.2.1 e).2.1⟩
      (y := (rqcArg net ψ q e, q.sLift e)) ⟨hq_bds.1, hq_bds.2, (hq.2.2.2.2.2.2.2.2.1 e).2.1⟩
      ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hpc hps
    obtain ⟨_, _, hpl0, hpl1, hpl_v⟩ := hp.2.2.2.2.2.2.2.2.1 e
    obtain ⟨_, _, hql0, hql1, hql_v⟩ := hq.2.2.2.2.2.2.2.2.1 e
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [harg]; exact hpc.2.2
    · rw [harg]; exact hps.2.2
    · intro k; exact add_nonneg (mul_nonneg ha (hpl0 k)) (mul_nonneg hb (hql0 k))
    · simp only [rqcPoint_add_lam, rqcPoint_smul_lam, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpl1, hql1, mul_one, hab]
    · simp only [rqcPoint_add_lam, rqcPoint_smul_lam, add_smul, Finset.sum_add_distrib, mul_smul,
        ← Finset.smul_sum, hpl_v, hql_v]
      simp [smul_eq_mul]
  · intro e
    let l := net.fromBus e
    have hpe := (hp.2.2.2.2.2.2.2.2.2 e)
    have hqe := (hq.2.2.2.2.2.2.2.2.2 e)
    have hp_nonneg : 0 ≤ p.w l ∧ 0 ≤ p.ell e :=
      ⟨(hp.2.1 l).2.2.nonneg, rqc_ell_nonneg hwf ((isRQCFeasible_iff net ψ p).2 hp) e⟩
    have hq_nonneg : 0 ≤ q.w l ∧ 0 ≤ q.ell e :=
      ⟨(hq.2.1 l).2.2.nonneg, rqc_ell_nonneg hwf ((isRQCFeasible_iff net ψ q).2 hq) e⟩
    have hrot := ProperCone.convex_rotatedQuadraticCone
      (x := (p.pSend e, p.qSend e, p.w l, p.ell e)) ⟨hp_nonneg.1, hp_nonneg.2, hpe.1⟩
      (y := (q.pSend e, q.qSend e, q.w l, q.ell e)) ⟨hq_nonneg.1, hq_nonneg.2, hqe.1⟩
      ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hrot
    refine ⟨?_, ?_⟩
    · simpa only [rqcPoint_add_pSend, rqcPoint_smul_pSend, rqcPoint_add_qSend, rqcPoint_smul_qSend,
        rqcPoint_add_w, rqcPoint_smul_w, rqcPoint_add_ell, rqcPoint_smul_ell] using hrot.2.2
    · simp only [rqcPoint_add_ell, rqcPoint_smul_ell, rqcPoint_add_w, rqcPoint_smul_w,
        rqcPoint_add_cTilde, rqcPoint_smul_cTilde, rqcPoint_add_sTilde, rqcPoint_smul_sTilde]
      linear_combination a * hpe.2 + b * hqe.2

/-- **Convexity of the RQC quadratic objective `(10a)`**: under `net.IsWellFormed`
(`0 ≤ net.c2 k`), `rqcObjective net ψ` is convex on `Set.univ`. -/
theorem rqcObjective_convexOn [Fintype Gen] {net : PowerNetwork Bus Gen Line}
    (hwf : net.IsWellFormed) (ψ : Bus → ℝ) :
    ConvexOn ℝ Set.univ (rqcObjective net ψ) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [rqcObjective_def, rqcPoint_add_pg, rqcPoint_smul_pg, rqcPoint_add_qg,
    rqcPoint_smul_qg, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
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

end RQCSoundnessAndConvexity

/-! ### Concrete RQC non-vacuity witness -/

section RQCWitnesses

/-- Lifting `exampleTwoBusACPoint` with distinct bus rotation angles `\psi_0 = \pi / 2`,
`\psi_1 = \pi / 6` yields an RQC-feasible solution for `exampleTwoBusInductiveNetwork` with exact
objective preservation and nonnegative rotated current magnitude squared. -/
theorem exampleTwoBusRQC_feasible :
    let ψ : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.pi / 2 else Real.pi / 6
    let q := liftACToRQC exampleTwoBusInductiveNetwork ψ exampleTwoBusACPoint
    IsRQCFeasible exampleTwoBusInductiveNetwork ψ q ∧
    rqcObjective exampleTwoBusInductiveNetwork ψ q =
      acObjective exampleTwoBusInductiveNetwork exampleTwoBusACPoint ∧
    0 ≤ q.ell 0 := by
  intro ψ q
  have hθ : ∀ e : Fin 1, -(Real.pi / 2) ≤ rqcThetaLo exampleTwoBusInductiveNetwork ψ e ∧
      rqcThetaHi exampleTwoBusInductiveNetwork ψ e ≤ Real.pi / 2 := by
    intro e
    simp only [rqcThetaLo_apply, rqcThetaHi_apply]
    rw [show exampleTwoBusInductiveNetwork.thetaMin e = -(Real.pi / 4) from rfl,
      show exampleTwoBusInductiveNetwork.thetaMax e = Real.pi / 4 from rfl,
      show exampleTwoBusInductiveNetwork.delta e = -(Real.pi / 3) from rfl,
      show exampleTwoBusInductiveNetwork.fromBus e = 0 from rfl]
    dsimp [ψ]
    constructor <;> linarith [Real.pi_pos]
  have hfeas := liftACToRQC_isRQCFeasible exampleTwoBusInductiveNetwork_isWellFormed ψ hθ
    exampleTwoBusACPoint_isACOPFFeasible
  exact ⟨hfeas, rqcObjective_liftACToRQC exampleTwoBusInductiveNetwork ψ exampleTwoBusACPoint,
    rqc_ell_nonneg exampleTwoBusInductiveNetwork_isWellFormed hfeas 0⟩

end RQCWitnesses

end Papers.arxiv_2310_14463
