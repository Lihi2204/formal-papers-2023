module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Jiacheng Jiang, Imran
   Shafique Ansari, Gaofeng Pan, Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial
   Multi-User Covert Communications", arXiv:2310.13932 (v1), https://arxiv.org/abs/2310.13932v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Papers.arxiv_2310_13932.MultiAntennaDetection
public import Papers.arxiv_2310_13932.SingleAntennaDetection
public import Papers.arxiv_2310_13932.SystemModel

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive Convex Approximation Subproblems, $\mathcal{S}$-Procedure LMIs, and Convexity

Epigraph reformulations $\mathcal{P}_{1.1}$ and $\mathcal{P}_{1.3}$, exact Yakubovich
$\mathcal{S}$-procedure block LMI equivalence for disk uncertainty, first-order Taylor surrogate
bounds, and convex subproblems $\mathcal{P}_{1.2}$ and $\mathcal{P}_{1.4}$ with soundness,
anchor re-feasibility, convex-combination closure, and Table I positive-power witnesses.

## Main declarations

- Epigraph & Pinsker feasibility: `FeasiblePinskerP1`, `FeasibleP1_1`, `FeasibleP1_3`,
  `feasibleExactDepP1_singleAntenna_iff_threshold`, `feasiblePinskerP1_multiAntenna_iff_threshold`,
  `feasibleExactDepP1_multiAntenna_of_feasiblePinskerP1`, `feasibleP1_1_iff`, `feasibleP1_3_iff`,
  `feasibleExactDepP1_singleAntenna_of_feasibleP1_1`, `feasiblePinskerP1_of_feasibleP1_3`,
  `feasibleExactDepP1_multiAntenna_of_feasibleP1_3`.
- $\mathcal{S}$-procedure LMIs: `wardenDiskSProcedureMatrix`, `wardenDiskSProcedureLinearMatrix`,
  `isSymm_wardenDiskSProcedureMatrix`, `isSymm_wardenDiskSProcedureLinearMatrix`,
  `sProcedureLmi_implies_disk_bound`, `disk_bound_iff_sProcedureLmi`,
  `wardenDiskSProcedureLinearMatrix_le_wardenDiskSProcedureMatrix`,
  `sProcedureLinearLmi_implies_disk_bound`.
- Taylor surrogates: `rateTaylorLower`, `rateTaylorLower_le`, `rateTaylorLower_self`,
  `rateTaylorLower_le_slotCovertRate`, `logPowerTaylorUpper`, `log_le_logPowerTaylorUpper`,
  `logPowerTaylorUpper_self`, `invSlackTaylorLower`, `invSlackTaylorLower_le_inv`,
  `invSlackTaylorLower_self`, `distSqTaylorLower`, `distSqTaylorLower_le_norm_sq`,
  `distSqTaylorLower_self`.
- SCA subproblems & witnesses: `ScaSlackVars`, `ScaAnchor`, `ScaAnchor.Positive`,
  `ScaSlackVars.Positive`, `FeasibleP1_2`, `FeasibleP1_4`, `feasibleP1_1_of_feasibleP1_2`,
  `feasibleP1_3_of_feasibleP1_4`, `reanchor_feasibleP1_2`, `reanchor_feasibleP1_4`,
  `exists_slack_feasibleP1_2_at_plan`, `exists_slack_feasibleP1_4_at_plan`,
  `UavControlPlan.convexComb`, `ScaSlackVars.convexComb`, `feasibleP1_2_convex_comb`,
  `feasibleP1_4_convex_comb`, `gammaMax2_le_gammaMax1`,
  `exists_strictPosPower_feasibleP1_2_table1Scenario1`,
  `exists_strictPosPower_feasibleP1_4_table1Scenario1`,
  `exists_strictPosPower_feasibleP1_2_table1Scenario2`,
  `exists_strictPosPower_feasibleP1_4_table1Scenario2`.

## Source correspondence

Anchored to `arXiv:2310.13932v1`:
- Section III-B (, Eqs. (25a)–(42b)): Eqs. (25a)–(25d)
  (–), Eqs. (26)–(28) (–),
  Eqs. (33)–(36) (–), Eqs. (38)–(41)
  (–), Eqs. (42a)–(42b).
- Section IV (, Eqs. (55)–(60d)):
  Eq. (56), Eqs. (59a)–(59d) (–),
  Eqs. (60a)–(60d).
- Section V, Table I: positive-power witnesses for Scenarios 1 and 2.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2310_13932

/-! ### 1. Epigraph Formulations and Bridges from DEP / Pinsker KL Constraints -/

section ProblemFormulations

/-- Feasibility of a control plan under the Pinsker KL-divergence covertness constraint across all
wardens, time slots, and circular uncertainty disks. -/
def FeasiblePinskerP1 (p : AerialCovertParams) (plan : UavControlPlan p) : Prop :=
  TrajectoryAndPowerValid p plan ∧
  ∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
    qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) →
      (InformationTheory.klDiv
        (multiAntennaObsMeasure p.I p.K p.sigmaSq (p.PJ * (hJW p qW (plan.qJ n)) ^ 2))
        (multiAntennaObsMeasure p.I p.K p.sigmaSq
          (p.PJ * (hJW p qW (plan.qJ n)) ^ 2 +
            plan.PS n * (hSW p qW (plan.qS n)) ^ 2))).toReal ≤
        2 * p.eps ^ 2

/-- Definitional unfolding of `FeasiblePinskerP1`. -/
lemma feasiblePinskerP1_def (p : AerialCovertParams) (plan : UavControlPlan p) :
    FeasiblePinskerP1 p plan ↔
      TrajectoryAndPowerValid p plan ∧
      ∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
        qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) →
          (InformationTheory.klDiv
            (multiAntennaObsMeasure p.I p.K p.sigmaSq (p.PJ * (hJW p qW (plan.qJ n)) ^ 2))
            (multiAntennaObsMeasure p.I p.K p.sigmaSq
              (p.PJ * (hJW p qW (plan.qJ n)) ^ 2 +
                plan.PS n * (hSW p qW (plan.qS n)) ^ 2))).toReal ≤
            2 * p.eps ^ 2 := Iff.rfl

/-- Exact equivalence between single-antenna worst-case DEP feasibility and worst-case SINR
threshold feasibility with threshold `gammaMax1 p.I p.eps`. -/
theorem feasibleExactDepP1_singleAntenna_iff_threshold {p : AerialCovertParams}
    (hp : p.Admissible) (heps0 : 0 < p.eps) (heps1 : p.eps < 1) (plan : UavControlPlan p) :
    FeasibleExactDepP1 p
      (fun pl qW n ↦ singleAntennaDep p.I
        (singleAntennaNoiseVar0 p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)
        (singleAntennaNoiseVar1 (pl.PS n) ((hSW p qW (pl.qS n)) ^ 2)
          p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)) plan ↔
    FeasibleThresholdP1 p (singleAntennaWardenSinr p) (gammaMax1 p.I p.eps) plan := by
  rw [feasibleExactDepP1_def, feasibleThresholdP1_def]
  refine and_congr_right fun hValid ↦ forall₃_congr fun m n qW ↦ imp_congr_right fun _ ↦ ?_
  have hnoise : 0 < p.PJ * (hJW p qW (plan.qJ n)) ^ 2 + p.sigmaSq := by
    linarith [mul_nonneg hp.pj_nonneg (sq_nonneg (hJW p qW (plan.qJ n))), hp.sigmaSq_pos]
  rw [singleAntennaDep_noiseVar_ge_iff hp.one_le_i heps0 heps1 hnoise
    (mul_nonneg (hValid.1 n).1 (sq_nonneg _)), singleAntennaWardenSinr_def]

/-- Exact equivalence between multi-antenna Pinsker KL feasibility and worst-case SINR threshold
feasibility with threshold `gammaMax2 p.I p.eps`. -/
theorem feasiblePinskerP1_multiAntenna_iff_threshold {p : AerialCovertParams}
    (hp : p.Admissible) (heps0 : 0 < p.eps) (plan : UavControlPlan p) :
    FeasiblePinskerP1 p plan ↔
      FeasibleThresholdP1 p (multiAntennaWardenSinr p) (gammaMax2 p.I p.eps) plan := by
  rw [feasiblePinskerP1_def, feasibleThresholdP1_def]
  refine and_congr_right fun hValid ↦ forall₃_congr fun m n qW ↦ imp_congr_right fun _ ↦ ?_
  have hv0 : 0 ≤ p.PJ * (hJW p qW (plan.qJ n)) ^ 2 := mul_nonneg hp.pj_nonneg (sq_nonneg _)
  have hsig : 0 ≤ plan.PS n * (hSW p qW (plan.qS n)) ^ 2 :=
    mul_nonneg (hValid.1 n).1 (sq_nonneg _)
  rw [toReal_klDiv_multiAntennaObsMeasure_le_iff hp.one_le_i hp.one_le_k hp.sigmaSq_pos
    hv0 (add_nonneg hv0 hsig) (le_add_of_nonneg_right hsig) heps0, multiAntennaWardenSinr_eq,
    show (p.K : ℝ) * (p.PJ * (hJW p qW (plan.qJ n)) ^ 2 +
        plan.PS n * (hSW p qW (plan.qS n)) ^ 2 - p.PJ * (hJW p qW (plan.qJ n)) ^ 2) /
      (p.sigmaSq + (p.K : ℝ) * (p.PJ * (hJW p qW (plan.qJ n)) ^ 2)) =
      (p.K : ℝ) * plan.PS n * (hSW p qW (plan.qS n)) ^ 2 /
      (p.sigmaSq + (p.K : ℝ) * p.PJ * (hJW p qW (plan.qJ n)) ^ 2) by ring]

/-- Pinsker KL feasibility implies exact multi-antenna worst-case DEP feasibility. -/
theorem feasibleExactDepP1_multiAntenna_of_feasiblePinskerP1 {p : AerialCovertParams}
    (hp : p.Admissible) {plan : UavControlPlan p} (hPinsker : FeasiblePinskerP1 p plan) :
    FeasibleExactDepP1 p
      (fun pl qW n ↦ multiAntennaDep p.I p.K p.sigmaSq
        (p.PJ * (hJW p qW (pl.qJ n)) ^ 2)
        (p.PJ * (hJW p qW (pl.qJ n)) ^ 2 + pl.PS n * (hSW p qW (pl.qS n)) ^ 2)) plan := by
  rw [feasiblePinskerP1_def] at hPinsker
  rw [feasibleExactDepP1_def]
  refine ⟨hPinsker.1, fun m n qW hqW ↦ ?_⟩
  have hv0 : 0 ≤ p.PJ * (hJW p qW (plan.qJ n)) ^ 2 := mul_nonneg hp.pj_nonneg (sq_nonneg _)
  exact multiAntennaDep_ge_one_sub_eps_of_klDiv_le p.I hp.one_le_k hp.sigmaSq_pos hv0
    (add_nonneg hv0 (mul_nonneg (hPinsker.1.1 n).1 (sq_nonneg _))) hp.eps_nonneg
    (hPinsker.2 m n qW hqW)

/-- Epigraph formulation of the single-antenna worst-case SINR covert rate maximization problem. -/
def FeasibleP1_1 (p : AerialCovertParams) (gammaMax : ℝ) (plan : UavControlPlan p) (eta : ℝ) :
    Prop :=
  FeasibleThresholdP1 p (singleAntennaWardenSinr p) gammaMax plan ∧
    ∀ k : Fin p.NU, eta ≤ avgCovertRate p plan k

/-- Definitional unfolding of `FeasibleP1_1`. -/
lemma feasibleP1_1_def (p : AerialCovertParams) (gammaMax : ℝ) (plan : UavControlPlan p) (eta : ℝ) :
    FeasibleP1_1 p gammaMax plan eta ↔
      FeasibleThresholdP1 p (singleAntennaWardenSinr p) gammaMax plan ∧
        ∀ k : Fin p.NU, eta ≤ avgCovertRate p plan k := Iff.rfl

/-- Epigraph equivalence for `FeasibleP1_1` in terms of `minAvgCovertRate`. -/
theorem feasibleP1_1_iff {p : AerialCovertParams} (hp : p.Admissible)
    (gammaMax : ℝ) (plan : UavControlPlan p) (eta : ℝ) :
    FeasibleP1_1 p gammaMax plan eta ↔
      FeasibleThresholdP1 p (singleAntennaWardenSinr p) gammaMax plan ∧
        eta ≤ minAvgCovertRate p hp.nu_pos plan := by
  rw [feasibleP1_1_def, le_minAvgCovertRate_iff]

/-- Epigraph formulation of the multi-antenna worst-case SINR covert rate maximization problem. -/
def FeasibleP1_3 (p : AerialCovertParams) (gammaMax : ℝ) (plan : UavControlPlan p) (eta : ℝ) :
    Prop :=
  FeasibleThresholdP1 p (multiAntennaWardenSinr p) gammaMax plan ∧
    ∀ k : Fin p.NU, eta ≤ avgCovertRate p plan k

/-- Definitional unfolding of `FeasibleP1_3`. -/
lemma feasibleP1_3_def (p : AerialCovertParams) (gammaMax : ℝ) (plan : UavControlPlan p) (eta : ℝ) :
    FeasibleP1_3 p gammaMax plan eta ↔
      FeasibleThresholdP1 p (multiAntennaWardenSinr p) gammaMax plan ∧
        ∀ k : Fin p.NU, eta ≤ avgCovertRate p plan k := Iff.rfl

/-- Epigraph equivalence for `FeasibleP1_3` in terms of `minAvgCovertRate`. -/
theorem feasibleP1_3_iff {p : AerialCovertParams} (hp : p.Admissible)
    (gammaMax : ℝ) (plan : UavControlPlan p) (eta : ℝ) :
    FeasibleP1_3 p gammaMax plan eta ↔
      FeasibleThresholdP1 p (multiAntennaWardenSinr p) gammaMax plan ∧
        eta ≤ minAvgCovertRate p hp.nu_pos plan := by
  rw [feasibleP1_3_def, le_minAvgCovertRate_iff]

/-- Feasibility of `FeasibleP1_1` at `gammaMax1 p.I p.eps` implies exact single-antenna DEP
feasibility. -/
theorem feasibleExactDepP1_singleAntenna_of_feasibleP1_1 {p : AerialCovertParams}
    (hp : p.Admissible) (heps0 : 0 < p.eps) (heps1 : p.eps < 1)
    {plan : UavControlPlan p} {eta : ℝ} (h : FeasibleP1_1 p (gammaMax1 p.I p.eps) plan eta) :
    FeasibleExactDepP1 p
      (fun pl qW n ↦ singleAntennaDep p.I
        (singleAntennaNoiseVar0 p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)
        (singleAntennaNoiseVar1 (pl.PS n) ((hSW p qW (pl.qS n)) ^ 2)
          p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)) plan :=
  (feasibleExactDepP1_singleAntenna_iff_threshold hp heps0 heps1 plan).mpr h.1

/-- Feasibility of `FeasibleP1_3` at `gammaMax2 p.I p.eps` implies Pinsker KL feasibility. -/
theorem feasiblePinskerP1_of_feasibleP1_3 {p : AerialCovertParams}
    (hp : p.Admissible) (heps0 : 0 < p.eps) {plan : UavControlPlan p} {eta : ℝ}
    (h : FeasibleP1_3 p (gammaMax2 p.I p.eps) plan eta) : FeasiblePinskerP1 p plan :=
  (feasiblePinskerP1_multiAntenna_iff_threshold hp heps0 plan).mpr h.1

/-- Feasibility of `FeasibleP1_3` at `gammaMax2 p.I p.eps` implies exact multi-antenna DEP
feasibility. -/
theorem feasibleExactDepP1_multiAntenna_of_feasibleP1_3 {p : AerialCovertParams}
    (hp : p.Admissible) (heps0 : 0 < p.eps) {plan : UavControlPlan p} {eta : ℝ}
    (h : FeasibleP1_3 p (gammaMax2 p.I p.eps) plan eta) :
    FeasibleExactDepP1 p
      (fun pl qW n ↦ multiAntennaDep p.I p.K p.sigmaSq
        (p.PJ * (hJW p qW (pl.qJ n)) ^ 2)
        (p.PJ * (hJW p qW (pl.qJ n)) ^ 2 + pl.PS n * (hSW p qW (pl.qS n)) ^ 2)) plan :=
  feasibleExactDepP1_multiAntenna_of_feasiblePinskerP1 hp
    (feasiblePinskerP1_of_feasibleP1_3 hp heps0 h)

end ProblemFormulations

/-! ### 2. Yakubovich $\mathcal{S}$-Procedure LMI Equivalence for Disk Uncertainty -/

section DiskSProcedure

/-- Symmetric `(Fin 2 ⊕ Unit) × (Fin 2 ⊕ Unit)` block matrix representing the Yakubovich
$\mathcal{S}$-procedure certificate for `v ≤ ‖qS - qW‖ ^ 2 + HS ^ 2` over the disk
`‖qW - qHat‖ ^ 2 ≤ r ^ 2`. -/
noncomputable def wardenDiskSProcedureMatrix (qS qHat : EuclideanSpace ℝ (Fin 2))
    (HS r v theta : ℝ) : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix ((1 + theta) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun i ↦ -(qS i - qHat i)) (‖qS - qHat‖ ^ 2 + HS ^ 2 - v - theta * r ^ 2)

/-- Definitional unfolding of `wardenDiskSProcedureMatrix`. -/
lemma wardenDiskSProcedureMatrix_def (qS qHat : EuclideanSpace ℝ (Fin 2)) (HS r v theta : ℝ) :
    wardenDiskSProcedureMatrix qS qHat HS r v theta =
      Matrix.homogQuadMatrix ((1 + theta) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun i ↦ -(qS i - qHat i)) (‖qS - qHat‖ ^ 2 + HS ^ 2 - v - theta * r ^ 2) := rfl

/-- Linearized `(Fin 2 ⊕ Unit) × (Fin 2 ⊕ Unit)` block matrix obtained by replacing
`‖qS - qHat‖ ^ 2` in `wardenDiskSProcedureMatrix` with an affine lower bound `cm`. -/
noncomputable def wardenDiskSProcedureLinearMatrix (qS qHat : EuclideanSpace ℝ (Fin 2))
    (HS r v theta cm : ℝ) : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix ((1 + theta) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun i ↦ -(qS i - qHat i)) (cm + HS ^ 2 - v - theta * r ^ 2)

/-- Definitional unfolding of `wardenDiskSProcedureLinearMatrix`. -/
lemma wardenDiskSProcedureLinearMatrix_def (qS qHat : EuclideanSpace ℝ (Fin 2))
    (HS r v theta cm : ℝ) :
    wardenDiskSProcedureLinearMatrix qS qHat HS r v theta cm =
      Matrix.homogQuadMatrix ((1 + theta) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun i ↦ -(qS i - qHat i)) (cm + HS ^ 2 - v - theta * r ^ 2) := rfl

/-- Evaluating `wardenDiskSProcedureLinearMatrix` at `cm = ‖qS - qHat‖ ^ 2` recovers
`wardenDiskSProcedureMatrix`. -/
@[simp] lemma wardenDiskSProcedureLinearMatrix_norm_sq (qS qHat : EuclideanSpace ℝ (Fin 2))
    (HS r v theta : ℝ) :
    wardenDiskSProcedureLinearMatrix qS qHat HS r v theta (‖qS - qHat‖ ^ 2) =
      wardenDiskSProcedureMatrix qS qHat HS r v theta := rfl

/-- `wardenDiskSProcedureMatrix` is always symmetric. -/
theorem isSymm_wardenDiskSProcedureMatrix (qS qHat : EuclideanSpace ℝ (Fin 2))
    (HS r v theta : ℝ) : (wardenDiskSProcedureMatrix qS qHat HS r v theta).IsSymm :=
  (Matrix.isSymm_one.smul (1 + theta)).homogQuadMatrix _ _

/-- `wardenDiskSProcedureLinearMatrix` is always symmetric. -/
theorem isSymm_wardenDiskSProcedureLinearMatrix (qS qHat : EuclideanSpace ℝ (Fin 2))
    (HS r v theta cm : ℝ) : (wardenDiskSProcedureLinearMatrix qS qHat HS r v theta cm).IsSymm :=
  (Matrix.isSymm_one.smul (1 + theta)).homogQuadMatrix _ _

private lemma matrix_posSemidef_iff_isSymm_and_forall_dotProduct_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} : M.PosSemidef ↔ M.IsSymm ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ M *ᵥ x := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  simp only [star_trivial]

private lemma disk_norm_sq_eq (qHat : EuclideanSpace ℝ (Fin 2)) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x = ‖(qHat + WithLp.toLp 2 x) - qHat‖ ^ 2 := by
  have h0 : (qHat + WithLp.toLp 2 x) 0 = qHat 0 + x 0 := rfl
  have h1 : (qHat + WithLp.toLp 2 x) 1 = qHat 1 + x 1 := rfl
  rw [norm_sq_euclideanTwo_sub, h0, h1]
  simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]; ring

private lemma disk_quad_identity (qS qHat : EuclideanSpace ℝ (Fin 2)) (x : Fin 2 → ℝ) :
    -(x ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) +
        2 * ((fun i ↦ qS i - qHat i) ⬝ᵥ x) - ‖qS - qHat‖ ^ 2 =
      -(‖qS - (qHat + WithLp.toLp 2 x)‖ ^ 2) := by
  have h0 : (qHat + WithLp.toLp 2 x) 0 = qHat 0 + x 0 := rfl
  have h1 : (qHat + WithLp.toLp 2 x) 1 = qHat 1 + x 1 := rfl
  rw [norm_sq_euclideanTwo_sub, norm_sq_euclideanTwo_sub, h0, h1]
  simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]; ring

private lemma inhomogQuad_ball_eq (r : ℝ) (x : Fin 2 → ℝ) :
    Matrix.inhomogQuad (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-r ^ 2) x =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - r ^ 2 := by
  have hnorm := disk_norm_sq_eq 0 x
  rw [zero_add, sub_zero] at hnorm
  rw [Matrix.inhomogQuad_apply, hnorm]; simp only [zero_dotProduct, mul_zero, add_zero]; ring

private lemma inhomogQuad_dist_eq (qS qHat : EuclideanSpace ℝ (Fin 2)) (HS v : ℝ) (x : Fin 2 → ℝ) :
    Matrix.inhomogQuad (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun i ↦ qS i - qHat i)
      (v - ‖qS - qHat‖ ^ 2 - HS ^ 2) x =
      v - (‖qS - (qHat + WithLp.toLp 2 x)‖ ^ 2 + HS ^ 2) := by
  have hid := disk_quad_identity qS qHat x
  rw [Matrix.inhomogQuad_apply]; simp only [Matrix.neg_mulVec, dotProduct_neg]; linarith

/-- Soundness of the $\mathcal{S}$-procedure block LMI for all radii `r`: if `0 ≤ theta` and
`0 ≤ wardenDiskSProcedureMatrix qS qHat HS r v theta`, then `v ≤ ‖qS - qW‖ ^ 2 + HS ^ 2` holds at
every point `qW` in the uncertainty disk. -/
theorem sProcedureLmi_implies_disk_bound {qS qHat : EuclideanSpace ℝ (Fin 2)}
    {HS r v theta : ℝ} (htheta : 0 ≤ theta)
    (hLMI : 0 ≤ wardenDiskSProcedureMatrix qS qHat HS r v theta) :
    ∀ qW ∈ wardenUncertaintyDisk qHat r, v ≤ ‖qS - qW‖ ^ 2 + HS ^ 2 := by
  rw [Matrix.le_iff, sub_zero, matrix_posSemidef_iff_isSymm_and_forall_dotProduct_nonneg] at hLMI
  intro qW hqW; rw [mem_wardenUncertaintyDisk_iff] at hqW
  let x : Fin 2 → ℝ := (qW - qHat).ofLp
  have hqW_eq : qHat + WithLp.toLp 2 x = qW := by ext i; simp [x]
  have hval := hLMI.2 (x ⊕ᵥ fun _ : Unit ↦ 1)
  rw [wardenDiskSProcedureMatrix_def, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec,
    Matrix.inhomogQuad_apply] at hval
  have hid := disk_quad_identity qS qHat x
  have hnorm := disk_norm_sq_eq qHat x
  rw [hqW_eq] at hid hnorm
  have hlin : (fun i ↦ -(qS i - qHat i)) ⬝ᵥ x = -((fun i ↦ qS i - qHat i) ⬝ᵥ x) := by
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hlin, hnorm] at hval
  linarith [mul_nonpos_of_nonneg_of_nonpos htheta (sub_nonpos.mpr hqW)]

/-- Exact Yakubovich $\mathcal{S}$-lemma LMI equivalence on a strictly positive-radius uncertainty
disk (`0 < r`): the uniform distance lower bound `v ≤ ‖qS - qW‖ ^ 2 + HS ^ 2` holds on
`wardenUncertaintyDisk qHat r` if and only if there exists `theta ≥ 0` making
`wardenDiskSProcedureMatrix qS qHat HS r v theta` positive semidefinite. -/
theorem disk_bound_iff_sProcedureLmi {qS qHat : EuclideanSpace ℝ (Fin 2)}
    {HS r v : ℝ} (hr : 0 < r) :
    (∀ qW ∈ wardenUncertaintyDisk qHat r, v ≤ ‖qS - qW‖ ^ 2 + HS ^ 2) ↔
      ∃ theta : ℝ, 0 ≤ theta ∧ 0 ≤ wardenDiskSProcedureMatrix qS qHat HS r v theta := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let a : Fin 2 → ℝ := fun i ↦ qS i - qHat i
  let α : ℝ := v - ‖qS - qHat‖ ^ 2 - HS ^ 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := 0
  let β : ℝ := -r ^ 2
  have hSlater : ∃ x₀ : Fin 2 → ℝ, Matrix.inhomogQuad B b β x₀ < 0 :=
    ⟨0, by rw [Matrix.inhomogQuad_zero]; dsimp only [β]; linarith [sq_pos_of_pos hr]⟩
  have hdom : (∀ qW ∈ wardenUncertaintyDisk qHat r, v ≤ ‖qS - qW‖ ^ 2 + HS ^ 2) ↔
      ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad B b β x ≤ 0 → Matrix.inhomogQuad A a α x ≤ 0 := by
    constructor
    · intro h x hx; rw [inhomogQuad_ball_eq, sub_nonpos] at hx
      rw [inhomogQuad_dist_eq, sub_nonpos]
      exact h _ ((mem_wardenUncertaintyDisk_iff qHat _ r).mpr
        (by rw [add_sub_cancel_left]; exact hx))
    · intro h qW hqW; rw [mem_wardenUncertaintyDisk_iff] at hqW
      let x : Fin 2 → ℝ := (qW - qHat).ofLp
      have hqW_eq : qHat + WithLp.toLp 2 x = qW := by ext i; simp [x]
      have hAx := h x (by rw [inhomogQuad_ball_eq, sub_nonpos]; simpa [x] using hqW)
      rw [inhomogQuad_dist_eq, hqW_eq, sub_nonpos] at hAx; exact hAx
  rw [hdom, Matrix.sLemma_inhomog_lmi_iff Matrix.isSymm_one.neg Matrix.isSymm_one hSlater]
  refine exists_congr fun theta ↦ and_congr_right fun _ ↦ ?_
  have hneg : -(Matrix.homogQuadMatrix A a α - theta • Matrix.homogQuadMatrix B b β) =
      wardenDiskSProcedureMatrix qS qHat HS r v theta := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [wardenDiskSProcedureMatrix_def, A, a, α, B, b, β] <;> ring
  rw [Matrix.le_iff, zero_sub, hneg, Matrix.le_iff, sub_zero]

/-- Loewner monotonicity of `wardenDiskSProcedureLinearMatrix` with respect to the center-distance
lower bound `cm ≤ ‖qS - qHat‖ ^ 2`. -/
theorem wardenDiskSProcedureLinearMatrix_le_wardenDiskSProcedureMatrix
    (qS qHat : EuclideanSpace ℝ (Fin 2)) (HS r v theta : ℝ) {cm : ℝ}
    (hcm : cm ≤ ‖qS - qHat‖ ^ 2) :
    wardenDiskSProcedureLinearMatrix qS qHat HS r v theta cm ≤
      wardenDiskSProcedureMatrix qS qHat HS r v theta := by
  rw [Matrix.le_iff, matrix_posSemidef_iff_isSymm_and_forall_dotProduct_nonneg]
  refine ⟨(isSymm_wardenDiskSProcedureMatrix qS qHat HS r v theta).sub
    (isSymm_wardenDiskSProcedureLinearMatrix qS qHat HS r v theta cm), fun z ↦ ?_⟩
  have hdiff : wardenDiskSProcedureMatrix qS qHat HS r v theta -
      wardenDiskSProcedureLinearMatrix qS qHat HS r v theta cm =
      Matrix.homogQuadMatrix 0 0 (‖qS - qHat‖ ^ 2 - cm) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [wardenDiskSProcedureMatrix_def, wardenDiskSProcedureLinearMatrix_def]
  have hz : z = (z ∘ Sum.inl) ⊕ᵥ fun _ : Unit ↦ z (Sum.inr ()) := by ext (i | ⟨⟩) <;> rfl
  rw [hdiff, hz, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  simp only [Matrix.zero_mulVec, dotProduct_zero, zero_dotProduct, mul_zero, add_zero, zero_add]
  exact mul_nonneg (sub_nonneg.mpr hcm) (sq_nonneg _)

/-- Linearized LMI certificate implies the disk distance lower bound whenever `cm ≤ ‖qS - qHat‖ ^ 2`
and `0 ≤ theta`. -/
theorem sProcedureLinearLmi_implies_disk_bound {qS qHat : EuclideanSpace ℝ (Fin 2)}
    {HS r v theta cm : ℝ} (htheta : 0 ≤ theta) (hcm : cm ≤ ‖qS - qHat‖ ^ 2)
    (hLMI : 0 ≤ wardenDiskSProcedureLinearMatrix qS qHat HS r v theta cm) :
    ∀ qW ∈ wardenUncertaintyDisk qHat r, v ≤ ‖qS - qW‖ ^ 2 + HS ^ 2 :=
  sProcedureLmi_implies_disk_bound htheta
    (le_trans hLMI (wardenDiskSProcedureLinearMatrix_le_wardenDiskSProcedureMatrix qS qHat HS r v
      theta hcm))

end DiskSProcedure

/-! ### 3. First-Order Taylor Approximations and SCA Surrogate Functions -/

section TaylorSurrogates

/-- First-order concave Taylor lower bound $R_k^{\mathrm{L},1}(n)$ on the user covert rate
$\log_2(1 + \gamma_0 P_S(n) / d_k(n))$ around $d_k^l(n)$. -/
noncomputable def rateTaylorLower (gamma0 PS d dl : ℝ) : ℝ :=
  Real.logb 2 (gamma0 * PS + d) - Real.logb 2 dl - (d - dl) / (dl * Real.log 2)

/-- Definitional unfolding of `rateTaylorLower`. -/
lemma rateTaylorLower_def (gamma0 PS d dl : ℝ) :
    rateTaylorLower gamma0 PS d dl =
      Real.logb 2 (gamma0 * PS + d) - Real.logb 2 dl - (d - dl) / (dl * Real.log 2) := rfl

/-- Global lower-bound property of `rateTaylorLower` for `0 ≤ gamma0 * PS`, `0 < d`, and
`0 < dl`. -/
theorem rateTaylorLower_le {gamma0 PS d dl : ℝ} (hnum : 0 ≤ gamma0 * PS)
    (hd : 0 < d) (hdl : 0 < dl) :
    rateTaylorLower gamma0 PS d dl ≤ Real.logb 2 (1 + gamma0 * PS / d) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : 0 < gamma0 * PS + d := by linarith
  have h1 : 1 + gamma0 * PS / d = (gamma0 * PS + d) / d := by field_simp [hd.ne']; ring
  have hlog_div : Real.logb 2 (1 + gamma0 * PS / d) =
      Real.logb 2 (gamma0 * PS + d) - Real.logb 2 d := by
    rw [h1, Real.logb_div hsum.ne' hd.ne']
  have hconc := Real.log_le_sub_one_of_pos (div_pos hd hdl)
  rw [Real.log_div hd.ne' hdl.ne'] at hconc
  have hdiv_le : (Real.log d - Real.log dl) / Real.log 2 ≤ (d - dl) / (dl * Real.log 2) := by
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    have heq : d / dl - 1 = (d - dl) / dl := by field_simp [hdl.ne']
    linarith
  rw [sub_div] at hdiv_le; rw [hlog_div, rateTaylorLower_def]; simp only [← Real.log_div_log]
  linarith

/-- Exactness of `rateTaylorLower` at the expansion anchor `dl = d`. -/
theorem rateTaylorLower_self {gamma0 PS d : ℝ} (hd : 0 < d) (hnum : 0 < gamma0 * PS + d) :
    rateTaylorLower gamma0 PS d d = Real.logb 2 (1 + gamma0 * PS / d) := by
  have h1 : 1 + gamma0 * PS / d = (gamma0 * PS + d) / d := by field_simp [hd.ne']; ring
  rw [rateTaylorLower_def, h1, Real.logb_div hnum.ne' hd.ne']; simp

/-- Bounding `slotCovertRate` from below by `rateTaylorLower` whenever
`‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 ≤ d`. -/
theorem rateTaylorLower_le_slotCovertRate {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} (hPS : ∀ n, 0 ≤ plan.PS n) {k : Fin p.NU} {n : Fin p.Nt}
    {d dl : ℝ} (hd : ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 ≤ d) (hdl : 0 < dl) :
    rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n) d dl ≤ slotCovertRate p plan k n := by
  have hdist_pos : 0 < ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 := by
    linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg ‖plan.qS n - p.qU k‖]
  have hd_pos : 0 < d := lt_of_lt_of_le hdist_pos hd
  have hnum_nonneg : 0 ≤ (p.rho0 / p.sigmaSq) * plan.PS n :=
    mul_nonneg (div_nonneg hp.rho0_pos.le hp.sigmaSq_pos.le) (hPS n)
  have hsnr_le : (p.rho0 / p.sigmaSq) * plan.PS n / d ≤ userSnr p plan k n := by
    rw [userSnr_def, hSU_sq hp, losChannelPower_def,
      show plan.PS n / p.sigmaSq * (p.rho0 / (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2)) =
        (p.rho0 / p.sigmaSq) * plan.PS n / (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) by ring]
    exact div_le_div_of_nonneg_left hnum_nonneg hdist_pos hd
  have h1_pos : 0 < 1 + (p.rho0 / p.sigmaSq) * plan.PS n / d := by
    linarith [div_nonneg hnum_nonneg hd_pos.le]
  calc rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n) d dl
      ≤ Real.logb 2 (1 + (p.rho0 / p.sigmaSq) * plan.PS n / d) :=
          rateTaylorLower_le hnum_nonneg hd_pos hdl
    _ ≤ Real.logb 2 (1 + userSnr p plan k n) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h1_pos (by linarith)
    _ = slotCovertRate p plan k n := (slotCovertRate_def p plan k n).symm

/-- First-order linear Taylor upper bound $A(n)$ on $\ln(\rho_0 P_S(n))$ around $P_S^l(n)$. -/
noncomputable def logPowerTaylorUpper (rho0 PS PSl : ℝ) : ℝ :=
  Real.log (rho0 * PSl) + (PS - PSl) / PSl

/-- Definitional unfolding of `logPowerTaylorUpper`. -/
lemma logPowerTaylorUpper_def (rho0 PS PSl : ℝ) :
    logPowerTaylorUpper rho0 PS PSl = Real.log (rho0 * PSl) + (PS - PSl) / PSl := rfl

/-- Global upper-bound property of `logPowerTaylorUpper` for `0 < rho0`, `0 < PS`, and
`0 < PSl`. -/
theorem log_le_logPowerTaylorUpper {rho0 PS PSl : ℝ} (hrho : 0 < rho0) (hPS : 0 < PS)
    (hPSl : 0 < PSl) : Real.log (rho0 * PS) ≤ logPowerTaylorUpper rho0 PS PSl := by
  have h1 : 0 < rho0 * PS := mul_pos hrho hPS
  have h2 : 0 < rho0 * PSl := mul_pos hrho hPSl
  have hconc := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at hconc
  have hfrac : (rho0 * PS) / (rho0 * PSl) - 1 = (PS - PSl) / PSl := by
    field_simp [hrho.ne', hPSl.ne']
  rw [logPowerTaylorUpper_def]; linarith

/-- Exactness of `logPowerTaylorUpper` at the expansion anchor `PSl = PS`. -/
theorem logPowerTaylorUpper_self (rho0 PS : ℝ) :
    logPowerTaylorUpper rho0 PS PS = Real.log (rho0 * PS) := by simp [logPowerTaylorUpper_def]

/-- First-order linear Taylor lower bound $B_m(n)$ on $1 / c_m(n)$ around $c_m^l(n)$. -/
noncomputable def invSlackTaylorLower (c cl : ℝ) : ℝ := 1 / cl - (c - cl) / cl ^ 2

/-- Definitional unfolding of `invSlackTaylorLower`. -/
lemma invSlackTaylorLower_def (c cl : ℝ) :
    invSlackTaylorLower c cl = 1 / cl - (c - cl) / cl ^ 2 := rfl

/-- Global lower-bound property of `invSlackTaylorLower` for `0 < c` and `0 < cl`. -/
theorem invSlackTaylorLower_le_inv {c cl : ℝ} (hc : 0 < c) (hcl : 0 < cl) :
    invSlackTaylorLower c cl ≤ 1 / c := by
  rw [invSlackTaylorLower_def, sub_le_iff_le_add]
  have hdiff : 1 / c - (1 / cl - (c - cl) / cl ^ 2) = (c - cl) ^ 2 / (c * cl ^ 2) := by
    field_simp [hc.ne', hcl.ne']; ring
  linarith [show 0 ≤ (c - cl) ^ 2 / (c * cl ^ 2) by positivity]

/-- Exactness of `invSlackTaylorLower` at the expansion anchor `cl = c`. -/
theorem invSlackTaylorLower_self (c : ℝ) : invSlackTaylorLower c c = 1 / c := by
  simp [invSlackTaylorLower_def]

/-- First-order linear Taylor lower bound $C_m(n)$ on $\|q_S(n) - \hat{q}_{W_m}\|^2$ around
$q_S^l(n)$. -/
noncomputable def distSqTaylorLower (qS qSl qHat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖qSl - qHat‖ ^ 2 + 2 * inner ℝ (qSl - qHat) (qS - qSl)

/-- Definitional unfolding of `distSqTaylorLower`. -/
lemma distSqTaylorLower_def (qS qSl qHat : EuclideanSpace ℝ (Fin 2)) :
    distSqTaylorLower qS qSl qHat =
      ‖qSl - qHat‖ ^ 2 + 2 * inner ℝ (qSl - qHat) (qS - qSl) := rfl

/-- Global lower-bound property of `distSqTaylorLower` for all planar points `qS, qSl, qHat`. -/
theorem distSqTaylorLower_le_norm_sq (qS qSl qHat : EuclideanSpace ℝ (Fin 2)) :
    distSqTaylorLower qS qSl qHat ≤ ‖qS - qHat‖ ^ 2 := by
  have hsplit : qS - qHat = (qSl - qHat) + (qS - qSl) :=
    (sub_add_sub_cancel qS qSl qHat).symm.trans (add_comm _ _)
  have hnorm : ‖qS - qHat‖ ^ 2 =
      ‖qSl - qHat‖ ^ 2 + 2 * inner ℝ (qSl - qHat) (qS - qSl) + ‖qS - qSl‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  rw [distSqTaylorLower_def]; linarith [sq_nonneg ‖qS - qSl‖]

/-- Exactness of `distSqTaylorLower` at the expansion anchor `qSl = qS`. -/
theorem distSqTaylorLower_self (qS qHat : EuclideanSpace ℝ (Fin 2)) :
    distSqTaylorLower qS qS qHat = ‖qS - qHat‖ ^ 2 := by simp [distSqTaylorLower_def]

end TaylorSurrogates

/-! ### 4. Convex Subproblems $\mathcal{P}_{1.2}$ and $\mathcal{P}_{1.4}$, Convexity & Witnesses -/

section ConvexSubproblems

/-- Pure-data slack variables `(b, c, v, theta, d, eta)` for the convexified SCA subproblems. -/
@[ext]
structure ScaSlackVars (p : AerialCovertParams) where
  /-- Auxiliary upper-bound slack variables for warden interference-plus-noise power. -/
  b : Fin p.NW → Fin p.Nt → ℝ
  /-- Auxiliary upper-bound slack variables for squared jammer-to-warden distance. -/
  c : Fin p.NW → Fin p.Nt → ℝ
  /-- Auxiliary lower-bound slack variables for squared source-to-warden distance. -/
  v : Fin p.NW → Fin p.Nt → ℝ
  /-- Nonnegative $\mathcal{S}$-procedure multipliers across wardens and time slots. -/
  theta : Fin p.NW → Fin p.Nt → ℝ
  /-- Auxiliary upper-bound slack variables for squared source-to-user distance. -/
  d : Fin p.NU → Fin p.Nt → ℝ
  /-- Epigraph lower-bound variable for the minimum average user covert rate. -/
  eta : ℝ

/-- Pure-data expansion point `(PSl, qSl, cl, dl)` for successive convex approximation. -/
@[ext]
structure ScaAnchor (p : AerialCovertParams) where
  /-- Anchor source transmit power schedule. -/
  PSl : Fin p.Nt → ℝ
  /-- Anchor source UAV trajectory waypoints. -/
  qSl : Fin p.Nt → EuclideanSpace ℝ (Fin 2)
  /-- Anchor jammer-to-warden squared-distance slack variables. -/
  cl : Fin p.NW → Fin p.Nt → ℝ
  /-- Anchor source-to-user squared-distance slack variables. -/
  dl : Fin p.NU → Fin p.Nt → ℝ

/-- Strict positivity predicate for the scalar components of an SCA anchor point. -/
def ScaAnchor.Positive (p : AerialCovertParams) (anc : ScaAnchor p) : Prop :=
  (∀ n, 0 < anc.PSl n) ∧ (∀ m n, 0 < anc.cl m n) ∧ (∀ k n, 0 < anc.dl k n)

/-- Definitional unfolding of `ScaAnchor.Positive`. -/
lemma scaAnchor_positive_def (p : AerialCovertParams) (anc : ScaAnchor p) :
    anc.Positive p ↔ (∀ n, 0 < anc.PSl n) ∧ (∀ m n, 0 < anc.cl m n) ∧
      (∀ k n, 0 < anc.dl k n) := Iff.rfl

/-- Strict positivity predicate for the slack variables `(b, c, v, d)`. -/
def ScaSlackVars.Positive (p : AerialCovertParams) (sl : ScaSlackVars p) : Prop :=
  (∀ m n, 0 < sl.b m n) ∧ (∀ m n, 0 < sl.c m n) ∧
    (∀ m n, 0 < sl.v m n) ∧ (∀ k n, 0 < sl.d k n)

/-- Definitional unfolding of `ScaSlackVars.Positive`. -/
lemma scaSlackVars_positive_def (p : AerialCovertParams) (sl : ScaSlackVars p) :
    sl.Positive p ↔ (∀ m n, 0 < sl.b m n) ∧ (∀ m n, 0 < sl.c m n) ∧
      (∀ m n, 0 < sl.v m n) ∧ (∀ k n, 0 < sl.d k n) := Iff.rfl

/-- Convexified SCA subproblem $\mathcal{P}_{1.2}$ feasibility for single-antenna wardens around
anchor `anc` with SINR threshold `gammaMax1`. -/
def FeasibleP1_2 (p : AerialCovertParams) (gammaMax1 : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) : Prop :=
  TrajectoryAndPowerValid p plan ∧ sl.Positive p ∧
  (∀ k n, ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 ≤ sl.d k n) ∧
  (∀ k, sl.eta ≤ (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt,
    rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n) (sl.d k n) (anc.dl k n)) ∧
  (∀ m n, logPowerTaylorUpper p.rho0 (plan.PS n) (anc.PSl n) ≤
    Real.log (gammaMax1 * sl.b m n) + Real.log (sl.v m n)) ∧
  (∀ m n, sl.b m n ≤ p.rho0 * p.PJ * invSlackTaylorLower (sl.c m n) (anc.cl m n) + p.sigmaSq) ∧
  (∀ m n, (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 ≤ sl.c m n) ∧
  (∀ m n, 0 ≤ sl.theta m n) ∧
  (∀ m n, 0 ≤ wardenDiskSProcedureLinearMatrix (plan.qS n) (p.qWHat m) p.HS (p.rW m)
    (sl.v m n) (sl.theta m n) (distSqTaylorLower (plan.qS n) (anc.qSl n) (p.qWHat m)))

/-- Definitional unfolding of `FeasibleP1_2`. -/
lemma feasibleP1_2_def (p : AerialCovertParams) (gammaMax1 : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    FeasibleP1_2 p gammaMax1 anc plan sl ↔
      TrajectoryAndPowerValid p plan ∧ sl.Positive p ∧
      (∀ k n, ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 ≤ sl.d k n) ∧
      (∀ k, sl.eta ≤ (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt,
        rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n) (sl.d k n) (anc.dl k n)) ∧
      (∀ m n, logPowerTaylorUpper p.rho0 (plan.PS n) (anc.PSl n) ≤
        Real.log (gammaMax1 * sl.b m n) + Real.log (sl.v m n)) ∧
      (∀ m n, sl.b m n ≤ p.rho0 * p.PJ *
        invSlackTaylorLower (sl.c m n) (anc.cl m n) + p.sigmaSq) ∧
      (∀ m n, (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 ≤ sl.c m n) ∧
      (∀ m n, 0 ≤ sl.theta m n) ∧
      (∀ m n, 0 ≤ wardenDiskSProcedureLinearMatrix (plan.qS n) (p.qWHat m) p.HS (p.rW m)
        (sl.v m n) (sl.theta m n)
        (distSqTaylorLower (plan.qS n) (anc.qSl n) (p.qWHat m))) := Iff.rfl

/-- Convexified SCA subproblem $\mathcal{P}_{1.4}$ feasibility for $K$-antenna wardens around
anchor `anc` with SINR threshold `gammaMax2`. -/
def FeasibleP1_4 (p : AerialCovertParams) (gammaMax2 : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) : Prop :=
  TrajectoryAndPowerValid p plan ∧ sl.Positive p ∧
  (∀ k n, ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 ≤ sl.d k n) ∧
  (∀ k, sl.eta ≤ (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt,
    rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n) (sl.d k n) (anc.dl k n)) ∧
  (∀ m n, Real.log (p.K : ℝ) + logPowerTaylorUpper p.rho0 (plan.PS n) (anc.PSl n) ≤
    Real.log (gammaMax2 * sl.b m n) + Real.log (sl.v m n)) ∧
  (∀ m n, sl.b m n ≤
    (p.K : ℝ) * p.rho0 * p.PJ * invSlackTaylorLower (sl.c m n) (anc.cl m n) + p.sigmaSq) ∧
  (∀ m n, (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 ≤ sl.c m n) ∧
  (∀ m n, 0 ≤ sl.theta m n) ∧
  (∀ m n, 0 ≤ wardenDiskSProcedureLinearMatrix (plan.qS n) (p.qWHat m) p.HS (p.rW m)
    (sl.v m n) (sl.theta m n) (distSqTaylorLower (plan.qS n) (anc.qSl n) (p.qWHat m)))

/-- Definitional unfolding of `FeasibleP1_4`. -/
lemma feasibleP1_4_def (p : AerialCovertParams) (gammaMax2 : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    FeasibleP1_4 p gammaMax2 anc plan sl ↔
      TrajectoryAndPowerValid p plan ∧ sl.Positive p ∧
      (∀ k n, ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 ≤ sl.d k n) ∧
      (∀ k, sl.eta ≤ (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt,
        rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n) (sl.d k n) (anc.dl k n)) ∧
      (∀ m n, Real.log (p.K : ℝ) + logPowerTaylorUpper p.rho0 (plan.PS n) (anc.PSl n) ≤
        Real.log (gammaMax2 * sl.b m n) + Real.log (sl.v m n)) ∧
      (∀ m n, sl.b m n ≤ (p.K : ℝ) * p.rho0 * p.PJ *
        invSlackTaylorLower (sl.c m n) (anc.cl m n) + p.sigmaSq) ∧
      (∀ m n, (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 ≤ sl.c m n) ∧
      (∀ m n, 0 ≤ sl.theta m n) ∧
      (∀ m n, 0 ≤ wardenDiskSProcedureLinearMatrix (plan.qS n) (p.qWHat m) p.HS (p.rW m)
        (sl.v m n) (sl.theta m n)
        (distSqTaylorLower (plan.qS n) (anc.qSl n) (p.qWHat m))) := Iff.rfl

private def FeasibleScaCore (p : AerialCovertParams) (gammaMax Kfac : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) : Prop :=
  TrajectoryAndPowerValid p plan ∧ sl.Positive p ∧
  (∀ k n, ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 ≤ sl.d k n) ∧
  (∀ k, sl.eta ≤ (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt,
    rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n) (sl.d k n) (anc.dl k n)) ∧
  (∀ m n, Real.log Kfac + logPowerTaylorUpper p.rho0 (plan.PS n) (anc.PSl n) ≤
    Real.log (gammaMax * sl.b m n) + Real.log (sl.v m n)) ∧
  (∀ m n, sl.b m n ≤
    Kfac * p.rho0 * p.PJ * invSlackTaylorLower (sl.c m n) (anc.cl m n) + p.sigmaSq) ∧
  (∀ m n, (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 ≤ sl.c m n) ∧
  (∀ m n, 0 ≤ sl.theta m n) ∧
  (∀ m n, 0 ≤ wardenDiskSProcedureLinearMatrix (plan.qS n) (p.qWHat m) p.HS (p.rW m)
    (sl.v m n) (sl.theta m n) (distSqTaylorLower (plan.qS n) (anc.qSl n) (p.qWHat m)))

private lemma feasibleP1_2_iff_core (p : AerialCovertParams) (gammaMax : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    FeasibleP1_2 p gammaMax anc plan sl ↔ FeasibleScaCore p gammaMax 1 anc plan sl := by
  simp [FeasibleP1_2, FeasibleScaCore]

private lemma feasibleP1_4_iff_core (p : AerialCovertParams) (gammaMax : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    FeasibleP1_4 p gammaMax anc plan sl ↔ FeasibleScaCore p gammaMax (p.K : ℝ) anc plan sl :=
  Iff.rfl

private lemma eta_le_avgCovertRate_of_core {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax Kfac : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleScaCore p gammaMax Kfac anc plan sl) :
    ∀ k : Fin p.NU, sl.eta ≤ avgCovertRate p plan k := fun k ↦ by
  rw [avgCovertRate_def]
  exact (h.2.2.2.1 k).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
    rateTaylorLower_le_slotCovertRate hp (fun m ↦ (h.1.1 m).1) (h.2.2.1 k n) (hAnc.2.2 k n))
    (by positivity))

private lemma sinr_bound_of_core {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax Kfac : ℝ} (hGamma : 0 < gammaMax) (hKfac : 0 < Kfac)
    {anc : ScaAnchor p} (hAnc : anc.Positive p) {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleScaCore p gammaMax Kfac anc plan sl)
    (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2))
    (hqW : qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m)) :
    (Kfac * plan.PS n * (hSW p qW (plan.qS n)) ^ 2) /
      (p.sigmaSq + Kfac * p.PJ * (hJW p qW (plan.qJ n)) ^ 2) ≤ gammaMax := by
  rcases h with ⟨hValid, hsl, _, _, hlog, hb, hc, htheta, hLMI⟩
  rcases (hValid.1 n).1.eq_or_lt with hPS0 | hPS_pos
  · rw [← hPS0, mul_zero, zero_mul, zero_div]; exact hGamma.le
  · have hb_pos := hsl.1 m n
    have hc_pos := hsl.2.1 m n
    have hv_pos := hsl.2.2.1 m n
    have hlog_le : Real.log (Kfac * (p.rho0 * plan.PS n)) ≤
        Real.log (gammaMax * sl.b m n * sl.v m n) := by
      have h1 := log_le_logPowerTaylorUpper hp.rho0_pos hPS_pos (hAnc.1 n)
      have h2 := hlog m n
      rw [← Real.log_mul (mul_pos hGamma hb_pos).ne' hv_pos.ne'] at h2
      rw [Real.log_mul hKfac.ne' (mul_pos hp.rho0_pos hPS_pos).ne']; linarith
    have hprod_le : Kfac * (p.rho0 * plan.PS n) ≤ gammaMax * sl.b m n * sl.v m n :=
      (Real.log_le_log_iff (mul_pos hKfac (mul_pos hp.rho0_pos hPS_pos))
        (mul_pos (mul_pos hGamma hb_pos) hv_pos)).mp hlog_le
    have hSW_le : (hSW p qW (plan.qS n)) ^ 2 ≤ p.rho0 / sl.v m n := by
      rw [hSW_sq hp, losChannelPower_def]
      exact div_le_div_of_nonneg_left hp.rho0_pos.le hv_pos
        (sProcedureLinearLmi_implies_disk_bound (htheta m n)
          (distSqTaylorLower_le_norm_sq _ _ _) (hLMI m n) qW hqW)
    have hJW_ge : p.rho0 / sl.c m n ≤ (hJW p qW (plan.qJ n)) ^ 2 := by
      have hden_pos : 0 < (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 := by
        linarith [sq_pos_of_pos hp.hj_pos, sq_nonneg (‖plan.qJ n - p.qWHat m‖ + p.rW m)]
      exact (div_le_div_of_nonneg_left hp.rho0_pos.le hden_pos (hc m n)).trans
        (losChannelPower_ge_of_mem_disk hp hqW)
    have hnum_le : Kfac * plan.PS n * (hSW p qW (plan.qS n)) ^ 2 ≤ gammaMax * sl.b m n := by
      calc Kfac * plan.PS n * (hSW p qW (plan.qS n)) ^ 2
          ≤ Kfac * plan.PS n * (p.rho0 / sl.v m n) :=
            mul_le_mul_of_nonneg_left hSW_le (mul_nonneg hKfac.le hPS_pos.le)
        _ = (Kfac * (p.rho0 * plan.PS n)) / sl.v m n := by ring
        _ ≤ (gammaMax * sl.b m n * sl.v m n) / sl.v m n :=
            div_le_div_of_nonneg_right hprod_le hv_pos.le
        _ = gammaMax * sl.b m n := mul_div_cancel_right₀ _ hv_pos.ne'
    have hden_ge : sl.b m n ≤ p.sigmaSq + Kfac * p.PJ * (hJW p qW (plan.qJ n)) ^ 2 := by
      have hinv := invSlackTaylorLower_le_inv hc_pos (hAnc.2.1 m n)
      have hKPJ : 0 ≤ Kfac * p.rho0 * p.PJ :=
        mul_nonneg (mul_nonneg hKfac.le hp.rho0_pos.le) hp.pj_nonneg
      calc sl.b m n ≤ Kfac * p.rho0 * p.PJ * invSlackTaylorLower (sl.c m n) (anc.cl m n) +
            p.sigmaSq := hb m n
        _ ≤ Kfac * p.rho0 * p.PJ * (1 / sl.c m n) + p.sigmaSq := by
            linarith [mul_le_mul_of_nonneg_left hinv hKPJ]
        _ = p.sigmaSq + Kfac * p.PJ * (p.rho0 / sl.c m n) := by ring
        _ ≤ p.sigmaSq + Kfac * p.PJ * (hJW p qW (plan.qJ n)) ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left hJW_ge (mul_nonneg hKfac.le hp.pj_nonneg)]
    calc (Kfac * plan.PS n * (hSW p qW (plan.qS n)) ^ 2) /
            (p.sigmaSq + Kfac * p.PJ * (hJW p qW (plan.qJ n)) ^ 2)
        ≤ (gammaMax * sl.b m n) / sl.b m n :=
          div_le_div₀ (mul_nonneg hGamma.le hb_pos.le) hnum_le hb_pos hden_ge
      _ = gammaMax := mul_div_cancel_right₀ _ hb_pos.ne'

/-- **Soundness of $\mathcal{P}_{1.2}$**: every feasible solution of $\mathcal{P}_{1.2}$ yields a
feasible solution `(plan, sl.eta)` of $\mathcal{P}_{1.1}$. -/
theorem feasibleP1_1_of_feasibleP1_2 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleP1_2 p gammaMax anc plan sl) : FeasibleP1_1 p gammaMax plan sl.eta := by
  have hc := (feasibleP1_2_iff_core p gammaMax anc plan sl).mp h
  refine ⟨⟨hc.1, fun m n qW hqW ↦ ?_⟩, eta_le_avgCovertRate_of_core hp hAnc hc⟩
  rw [singleAntennaWardenSinr_def]
  simpa only [one_mul, add_comm] using sinr_bound_of_core hp hGamma zero_lt_one hAnc hc m n qW hqW

/-- **Soundness of $\mathcal{P}_{1.4}$**: every feasible solution of $\mathcal{P}_{1.4}$ yields a
feasible solution `(plan, sl.eta)` of $\mathcal{P}_{1.3}$. -/
theorem feasibleP1_3_of_feasibleP1_4 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleP1_4 p gammaMax anc plan sl) : FeasibleP1_3 p gammaMax plan sl.eta := by
  have hc := (feasibleP1_4_iff_core p gammaMax anc plan sl).mp h
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := Nat.cast_pos.mpr (by have := hp.one_le_k; omega)
  refine ⟨⟨hc.1, fun m n qW hqW ↦ ?_⟩, eta_le_avgCovertRate_of_core hp hAnc hc⟩
  rw [multiAntennaWardenSinr_eq]
  exact sinr_bound_of_core hp hGamma hK_pos hAnc hc m n qW hqW

private lemma reanchor_core {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax Kfac : ℝ} (hKfac : 0 ≤ Kfac) {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleScaCore p gammaMax Kfac anc plan sl) (hPS : ∀ n, 0 < plan.PS n) :
    let anc' : ScaAnchor p := { PSl := plan.PS, qSl := plan.qS, cl := sl.c, dl := sl.d }
    anc'.Positive p ∧ FeasibleScaCore p gammaMax Kfac anc' plan sl := by
  rcases h with ⟨hValid, hsl, hd, heta, hlog, hb, hc, htheta, hLMI⟩
  intro anc'
  refine ⟨⟨hPS, hsl.2.1, hsl.2.2.2⟩, hValid, hsl, hd, fun k ↦ (heta k).trans ?_, ?_, ?_, hc,
    htheta, fun m n ↦ ?_⟩
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    have hnum_nonneg : 0 ≤ (p.rho0 / p.sigmaSq) * plan.PS n :=
      mul_nonneg (div_nonneg hp.rho0_pos.le hp.sigmaSq_pos.le) (hValid.1 n).1
    dsimp only [anc']; rw [rateTaylorLower_self (hsl.2.2.2 k n) (by linarith [hsl.2.2.2 k n])]
    exact rateTaylorLower_le hnum_nonneg (hsl.2.2.2 k n) (hAnc.2.2 k n)
  · intro m n; dsimp only [anc']; rw [logPowerTaylorUpper_self]
    linarith [log_le_logPowerTaylorUpper hp.rho0_pos (hPS n) (hAnc.1 n), hlog m n]
  · intro m n; dsimp only [anc']; rw [invSlackTaylorLower_self]
    have hinv := invSlackTaylorLower_le_inv (hsl.2.1 m n) (hAnc.2.1 m n)
    have hKPJ : 0 ≤ Kfac * p.rho0 * p.PJ :=
      mul_nonneg (mul_nonneg hKfac hp.rho0_pos.le) hp.pj_nonneg
    exact (hb m n).trans (by linarith [mul_le_mul_of_nonneg_left hinv hKPJ])
  · dsimp only [anc']; rw [distSqTaylorLower_self, wardenDiskSProcedureLinearMatrix_norm_sq]
    exact le_trans (hLMI m n)
      (wardenDiskSProcedureLinearMatrix_le_wardenDiskSProcedureMatrix _ _ _ _ _ _
        (distSqTaylorLower_le_norm_sq _ _ _))

/-- **Anchor re-feasibility for $\mathcal{P}_{1.2}$**: if `(plan, sl)` is feasible at anchor `anc`
with `∀ n, 0 < plan.PS n`, re-anchoring at `(plan, sl)` preserves anchor positivity and
feasibility. -/
theorem reanchor_feasibleP1_2 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleP1_2 p gammaMax anc plan sl) (hPS : ∀ n, 0 < plan.PS n) :
    let anc' : ScaAnchor p := { PSl := plan.PS, qSl := plan.qS, cl := sl.c, dl := sl.d }
    anc'.Positive p ∧ FeasibleP1_2 p gammaMax anc' plan sl := by
  have hr := reanchor_core hp zero_le_one hAnc
    ((feasibleP1_2_iff_core p gammaMax anc plan sl).mp h) hPS
  exact ⟨hr.1, (feasibleP1_2_iff_core _ _ _ _ _).mpr hr.2⟩

/-- **Anchor re-feasibility for $\mathcal{P}_{1.4}$**: if `(plan, sl)` is feasible at anchor `anc`
with `∀ n, 0 < plan.PS n`, re-anchoring at `(plan, sl)` preserves anchor positivity and
feasibility. -/
theorem reanchor_feasibleP1_4 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleP1_4 p gammaMax anc plan sl) (hPS : ∀ n, 0 < plan.PS n) :
    let anc' : ScaAnchor p := { PSl := plan.PS, qSl := plan.qS, cl := sl.c, dl := sl.d }
    anc'.Positive p ∧ FeasibleP1_4 p gammaMax anc' plan sl :=
  reanchor_core hp (Nat.cast_nonneg _) hAnc h hPS

private lemma exists_sProcedure_theta_at_plan {p : AerialCovertParams} (hp : p.Admissible)
    (hrW : ∀ m, 0 < p.rW m) (plan : UavControlPlan p) (m : Fin p.NW) (n : Fin p.Nt) :
    ∃ theta : ℝ, 0 ≤ theta ∧
      0 ≤ wardenDiskSProcedureMatrix (plan.qS n) (p.qWHat m) p.HS (p.rW m)
        ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2) theta := by
  refine (disk_bound_iff_sProcedureLmi (hrW m)).mp fun qW hqW ↦ ?_
  have hsub := sub_radius_le_norm (qS := plan.qS n) (hp.rW_nonneg m) hqW
  linarith [pow_le_pow_left₀ (le_max_left _ _) hsub 2]

private lemma lift_rate_self {p : AerialCovertParams} (hp : p.Admissible)
    (plan : UavControlPlan p) (hPS : ∀ n, 0 ≤ plan.PS n) (k : Fin p.NU) :
    minAvgCovertRate p hp.nu_pos plan ≤
      (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt,
        rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n)
          (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) := by
  refine (minAvgCovertRate_le p hp.nu_pos plan k).trans ?_
  rw [avgCovertRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
  have hd_pos : 0 < ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 := by
    linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg ‖plan.qS n - p.qU k‖]
  have hnum_pos : 0 < (p.rho0 / p.sigmaSq) * plan.PS n +
      (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) := by
    linarith [mul_nonneg (div_nonneg hp.rho0_pos.le hp.sigmaSq_pos.le) (hPS n)]
  rw [rateTaylorLower_self hd_pos hnum_pos, slotCovertRate_def, userSnr_def,
    hSU_sq hp, losChannelPower_def,
    show (p.rho0 / p.sigmaSq) * plan.PS n / (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) =
      plan.PS n / p.sigmaSq * (p.rho0 / (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2)) by ring]

private lemma exists_slack_sca_core {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax Kfac : ℝ} (hGamma : 0 < gammaMax) (hKfac : 0 < Kfac)
    (hrW : ∀ m, 0 < p.rW m) {plan : UavControlPlan p}
    (hValid : TrajectoryAndPowerValid p plan) (hPS : ∀ n, 0 < plan.PS n)
    (hSinr : ∀ (m : Fin p.NW) (n : Fin p.Nt),
      (Kfac * plan.PS n *
          (p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2))) /
        (p.sigmaSq + Kfac * p.PJ *
          (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2))) ≤ gammaMax) :
    ∃ (anc : ScaAnchor p) (sl : ScaSlackVars p),
      anc.Positive p ∧ sl.eta = minAvgCovertRate p hp.nu_pos plan ∧
      FeasibleScaCore p gammaMax Kfac anc plan sl := by
  classical
  let c0 : Fin p.NW → Fin p.Nt → ℝ := fun m n ↦ (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2
  let b0 : Fin p.NW → Fin p.Nt → ℝ := fun m n ↦ Kfac * p.rho0 * p.PJ / c0 m n + p.sigmaSq
  let v0 : Fin p.NW → Fin p.Nt → ℝ :=
    fun m n ↦ (max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2
  let d0 : Fin p.NU → Fin p.Nt → ℝ := fun k n ↦ ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2
  let th0 : Fin p.NW → Fin p.Nt → ℝ :=
    fun m n ↦ (exists_sProcedure_theta_at_plan hp hrW plan m n).choose
  have hc0_pos : ∀ m n, 0 < c0 m n := fun m n ↦ by
    dsimp only [c0]
    linarith [sq_pos_of_pos hp.hj_pos, sq_nonneg (‖plan.qJ n - p.qWHat m‖ + p.rW m)]
  have hb0_pos : ∀ m n, 0 < b0 m n := fun m n ↦ by
    dsimp only [b0]; linarith [div_nonneg (mul_nonneg (mul_nonneg hKfac.le hp.rho0_pos.le)
      hp.pj_nonneg) (hc0_pos m n).le, hp.sigmaSq_pos]
  have hv0_pos : ∀ m n, 0 < v0 m n := fun m n ↦ by
    dsimp only [v0]
    linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg (max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m))]
  have hd0_pos : ∀ k n, 0 < d0 k n := fun k n ↦ by
    dsimp only [d0]; linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg ‖plan.qS n - p.qU k‖]
  let anc : ScaAnchor p := { PSl := plan.PS, qSl := plan.qS, cl := c0, dl := d0 }
  let sl : ScaSlackVars p :=
    { b := b0, c := c0, v := v0, theta := th0, d := d0, eta := minAvgCovertRate p hp.nu_pos plan }
  refine ⟨anc, sl, ⟨hPS, hc0_pos, hd0_pos⟩, rfl, hValid, ⟨hb0_pos, hc0_pos, hv0_pos, hd0_pos⟩,
    fun k n ↦ le_rfl, lift_rate_self hp plan (fun n ↦ (hPS n).le), ?_, ?_, fun m n ↦ le_rfl,
    fun m n ↦ (exists_sProcedure_theta_at_plan hp hrW plan m n).choose_spec.1, fun m n ↦ ?_⟩
  · intro m n; dsimp only [anc, sl]
    rw [logPowerTaylorUpper_self, ← Real.log_mul hKfac.ne' (mul_pos hp.rho0_pos (hPS n)).ne',
      ← Real.log_mul (mul_pos hGamma (hb0_pos m n)).ne' (hv0_pos m n).ne']
    refine Real.log_le_log (mul_pos hKfac (mul_pos hp.rho0_pos (hPS n))) ?_
    have hsinr := hSinr m n
    have hb_eq : p.sigmaSq + Kfac * p.PJ * (p.rho0 / c0 m n) = b0 m n := by dsimp only [b0]; ring
    change (Kfac * plan.PS n * (p.rho0 / v0 m n)) /
      (p.sigmaSq + Kfac * p.PJ * (p.rho0 / c0 m n)) ≤ gammaMax at hsinr
    rw [hb_eq] at hsinr
    have h1 := (div_le_iff₀ (hb0_pos m n)).mp hsinr
    have h2 : Kfac * plan.PS n * (p.rho0 / v0 m n) * v0 m n =
        Kfac * (p.rho0 * plan.PS n) := by field_simp [(hv0_pos m n).ne']
    calc Kfac * (p.rho0 * plan.PS n) = Kfac * plan.PS n * (p.rho0 / v0 m n) * v0 m n := h2.symm
      _ ≤ gammaMax * b0 m n * v0 m n := mul_le_mul_of_nonneg_right h1 (hv0_pos m n).le
  · intro m n; dsimp only [anc, sl, b0]; rw [invSlackTaylorLower_self]; ring_nf; exact le_rfl
  · dsimp only [anc, sl, v0, th0]
    rw [distSqTaylorLower_self, wardenDiskSProcedureLinearMatrix_norm_sq]
    exact (exists_sProcedure_theta_at_plan hp hrW plan m n).choose_spec.2

/-- **Lifting single-antenna decoupled worst-case plans to $\mathcal{P}_{1.2}$**: any valid
strictly positive-power plan satisfying the decoupled worst-case single-antenna SINR inequality
lifts to a self-anchored feasible tuple `(anc, sl)` for `FeasibleP1_2` with
`sl.eta = minAvgCovertRate p hp.nu_pos plan`. -/
theorem exists_slack_feasibleP1_2_at_plan {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) (hrW : ∀ m, 0 < p.rW m)
    {plan : UavControlPlan p} (hValid : TrajectoryAndPowerValid p plan)
    (hPS : ∀ n, 0 < plan.PS n)
    (hSinr : ∀ (m : Fin p.NW) (n : Fin p.Nt),
      (plan.PS n * (p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2))) /
        (p.PJ * (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) + p.sigmaSq) ≤
        gammaMax) :
    ∃ (anc : ScaAnchor p) (sl : ScaSlackVars p),
      anc.Positive p ∧ sl.eta = minAvgCovertRate p hp.nu_pos plan ∧
      FeasibleP1_2 p gammaMax anc plan sl := by
  obtain ⟨anc, sl, hAnc, heta, hc⟩ := exists_slack_sca_core hp hGamma zero_lt_one hrW
    hValid hPS (fun m n ↦ by simpa only [one_mul, add_comm] using hSinr m n)
  exact ⟨anc, sl, hAnc, heta, (feasibleP1_2_iff_core p gammaMax anc plan sl).mpr hc⟩

/-- **Lifting multi-antenna decoupled worst-case plans to $\mathcal{P}_{1.4}$**: any valid
strictly positive-power plan satisfying the decoupled worst-case multi-antenna SINR inequality
lifts to a self-anchored feasible tuple `(anc, sl)` for `FeasibleP1_4` with
`sl.eta = minAvgCovertRate p hp.nu_pos plan`. -/
theorem exists_slack_feasibleP1_4_at_plan {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) (hrW : ∀ m, 0 < p.rW m)
    {plan : UavControlPlan p} (hValid : TrajectoryAndPowerValid p plan)
    (hPS : ∀ n, 0 < plan.PS n)
    (hSinr : ∀ (m : Fin p.NW) (n : Fin p.Nt),
      ((p.K : ℝ) * plan.PS n *
          (p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2))) /
        (p.sigmaSq + (p.K : ℝ) * p.PJ *
          (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2))) ≤
        gammaMax) :
    ∃ (anc : ScaAnchor p) (sl : ScaSlackVars p),
      anc.Positive p ∧ sl.eta = minAvgCovertRate p hp.nu_pos plan ∧
      FeasibleP1_4 p gammaMax anc plan sl := by
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := Nat.cast_pos.mpr (by have := hp.one_le_k; omega)
  exact exists_slack_sca_core hp hGamma hK_pos hrW hValid hPS hSinr

/-- Convex combination of two UAV control plans with weights `α` and `β`. -/
noncomputable def UavControlPlan.convexComb {p : AerialCovertParams} (α β : ℝ)
    (plan₁ plan₂ : UavControlPlan p) : UavControlPlan p where
  PS := fun n ↦ α * plan₁.PS n + β * plan₂.PS n
  qS := fun n ↦ α • plan₁.qS n + β • plan₂.qS n
  qJ := fun n ↦ α • plan₁.qJ n + β • plan₂.qJ n

@[simp, grind =] lemma UavControlPlan.convexComb_ps {p : AerialCovertParams} (α β : ℝ)
    (plan₁ plan₂ : UavControlPlan p) (n : Fin p.Nt) :
    (UavControlPlan.convexComb α β plan₁ plan₂).PS n = α * plan₁.PS n + β * plan₂.PS n := rfl
@[simp, grind =] lemma UavControlPlan.convexComb_qS {p : AerialCovertParams} (α β : ℝ)
    (plan₁ plan₂ : UavControlPlan p) (n : Fin p.Nt) :
    (UavControlPlan.convexComb α β plan₁ plan₂).qS n = α • plan₁.qS n + β • plan₂.qS n := rfl
@[simp, grind =] lemma UavControlPlan.convexComb_qJ {p : AerialCovertParams} (α β : ℝ)
    (plan₁ plan₂ : UavControlPlan p) (n : Fin p.Nt) :
    (UavControlPlan.convexComb α β plan₁ plan₂).qJ n = α • plan₁.qJ n + β • plan₂.qJ n := rfl

/-- Convex combination of two SCA slack-variable tuples with weights `α` and `β`. -/
def ScaSlackVars.convexComb {p : AerialCovertParams} (α β : ℝ)
    (sl₁ sl₂ : ScaSlackVars p) : ScaSlackVars p where
  b := fun m n ↦ α * sl₁.b m n + β * sl₂.b m n
  c := fun m n ↦ α * sl₁.c m n + β * sl₂.c m n
  v := fun m n ↦ α * sl₁.v m n + β * sl₂.v m n
  theta := fun m n ↦ α * sl₁.theta m n + β * sl₂.theta m n
  d := fun k n ↦ α * sl₁.d k n + β * sl₂.d k n
  eta := α * sl₁.eta + β * sl₂.eta

@[simp, grind =] lemma ScaSlackVars.convexComb_b {p : AerialCovertParams} (α β : ℝ)
    (sl₁ sl₂ : ScaSlackVars p) (m : Fin p.NW) (n : Fin p.Nt) :
    (ScaSlackVars.convexComb α β sl₁ sl₂).b m n = α * sl₁.b m n + β * sl₂.b m n := rfl
@[simp, grind =] lemma ScaSlackVars.convexComb_c {p : AerialCovertParams} (α β : ℝ)
    (sl₁ sl₂ : ScaSlackVars p) (m : Fin p.NW) (n : Fin p.Nt) :
    (ScaSlackVars.convexComb α β sl₁ sl₂).c m n = α * sl₁.c m n + β * sl₂.c m n := rfl
@[simp, grind =] lemma ScaSlackVars.convexComb_v {p : AerialCovertParams} (α β : ℝ)
    (sl₁ sl₂ : ScaSlackVars p) (m : Fin p.NW) (n : Fin p.Nt) :
    (ScaSlackVars.convexComb α β sl₁ sl₂).v m n = α * sl₁.v m n + β * sl₂.v m n := rfl
@[simp, grind =] lemma ScaSlackVars.convexComb_theta {p : AerialCovertParams} (α β : ℝ)
    (sl₁ sl₂ : ScaSlackVars p) (m : Fin p.NW) (n : Fin p.Nt) :
    (ScaSlackVars.convexComb α β sl₁ sl₂).theta m n = α * sl₁.theta m n + β * sl₂.theta m n := rfl
@[simp, grind =] lemma ScaSlackVars.convexComb_d {p : AerialCovertParams} (α β : ℝ)
    (sl₁ sl₂ : ScaSlackVars p) (k : Fin p.NU) (n : Fin p.Nt) :
    (ScaSlackVars.convexComb α β sl₁ sl₂).d k n = α * sl₁.d k n + β * sl₂.d k n := rfl
@[simp, grind =] lemma ScaSlackVars.convexComb_eta {p : AerialCovertParams} (α β : ℝ)
    (sl₁ sl₂ : ScaSlackVars p) :
    (ScaSlackVars.convexComb α β sl₁ sl₂).eta = α * sl₁.eta + β * sl₂.eta := rfl

private lemma pos_convex_comb {x y α β : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) : 0 < α * x + β * y := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hβ1 : β = 1 := by linarith
    rw [hβ1]; linarith
  · linarith [mul_pos hα_pos hx, mul_nonneg hβ hy.le]

private lemma log_concave_comb {x y α β : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α * Real.log x + β * Real.log y ≤ Real.log (α * x + β * y) := by
  simpa only [smul_eq_mul] using
    strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy) hα hβ hαβ

private lemma endpoint_convex_comb (q : EuclideanSpace ℝ (Fin 2)) {α β : ℝ} (hαβ : α + β = 1) :
    α • q + β • q = q := by rw [← add_smul, hαβ, one_smul]

private lemma sub_convex_comb (u₁ u₂ c : EuclideanSpace ℝ (Fin 2)) {α β : ℝ} (hαβ : α + β = 1) :
    (α • u₁ + β • u₂) - c = α • (u₁ - c) + β • (u₂ - c) := by
  calc (α • u₁ + β • u₂) - c = (α • u₁ + β • u₂) - (α • c + β • c) := by
          rw [endpoint_convex_comb c hαβ]
    _ = α • (u₁ - c) + β • (u₂ - c) := by rw [smul_sub, smul_sub]; abel

private lemma step_norm_convex_comb {B : ℝ} (u₁ u₀ v₁ v₀ : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u₁ - u₀‖ ≤ B) (hv : ‖v₁ - v₀‖ ≤ B)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    ‖(α • u₁ + β • v₁) - (α • u₀ + β • v₀)‖ ≤ B := by
  rw [show (α • u₁ + β • v₁) - (α • u₀ + β • v₀) = α • (u₁ - u₀) + β • (v₁ - v₀) by
    rw [smul_sub, smul_sub]; abel]
  calc ‖α • (u₁ - u₀) + β • (v₁ - v₀)‖ ≤ ‖α • (u₁ - u₀)‖ + ‖β • (v₁ - v₀)‖ := norm_add_le _ _
    _ = α * ‖u₁ - u₀‖ + β * ‖v₁ - v₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
    _ ≤ α * B + β * B := add_le_add (mul_le_mul_of_nonneg_left hu hα)
        (mul_le_mul_of_nonneg_left hv hβ)
    _ = B := by rw [← add_mul, hαβ, one_mul]

private lemma trajectoryAndPowerValid_convex_comb {p : AerialCovertParams}
    {plan₁ plan₂ : UavControlPlan p}
    (h₁ : TrajectoryAndPowerValid p plan₁) (h₂ : TrajectoryAndPowerValid p plan₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    TrajectoryAndPowerValid p (UavControlPlan.convexComb α β plan₁ plan₂) := by
  refine ⟨fun n ↦ ⟨add_nonneg (mul_nonneg hα (h₁.1 n).1) (mul_nonneg hβ (h₂.1 n).1), ?_⟩,
    fun hNt ↦ ⟨by simp [endpoint_convex_comb p.qSI hαβ, (h₁.2.1 hNt).1, (h₂.2.1 hNt).1],
      by simp [endpoint_convex_comb p.qSF hαβ, (h₁.2.1 hNt).2, (h₂.2.1 hNt).2]⟩,
    fun hNt ↦ ⟨by simp [endpoint_convex_comb p.qJI hαβ, (h₁.2.2.1 hNt).1, (h₂.2.2.1 hNt).1],
      by simp [endpoint_convex_comb p.qJF hαβ, (h₁.2.2.1 hNt).2, (h₂.2.2.1 hNt).2]⟩,
    fun n hn ↦ step_norm_convex_comb _ _ _ _ (h₁.2.2.2.1 n hn) (h₂.2.2.2.1 n hn) hα hβ hαβ,
    fun n hn ↦ step_norm_convex_comb _ _ _ _ (h₁.2.2.2.2 n hn) (h₂.2.2.2.2 n hn) hα hβ hαβ⟩
  calc α * plan₁.PS n + β * plan₂.PS n
      ≤ α * p.Pmax + β * p.Pmax := add_le_add
        (mul_le_mul_of_nonneg_left (h₁.1 n).2 hα) (mul_le_mul_of_nonneg_left (h₂.1 n).2 hβ)
    _ = p.Pmax := by rw [← add_mul, hαβ, one_mul]

private lemma sq_convex_comb {x y α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    (α * x + β * y) ^ 2 ≤ α * x ^ 2 + β * y ^ 2 := by
  have hid : α * x ^ 2 + β * y ^ 2 - (α * x + β * y) ^ 2 =
      (α + β) * (α * x ^ 2 + β * y ^ 2) - (α * x + β * y) ^ 2 := by rw [hαβ, one_mul]
  have hsq : (α + β) * (α * x ^ 2 + β * y ^ 2) - (α * x + β * y) ^ 2 =
      α * β * (x - y) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (x - y))]

private lemma norm_sub_add_rad_sq_convex_comb (u₁ u₂ c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (C : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    (‖(α • u₁ + β • u₂) - c‖ + r) ^ 2 + C ≤
      α * ((‖u₁ - c‖ + r) ^ 2 + C) + β * ((‖u₂ - c‖ + r) ^ 2 + C) := by
  have hnorm : ‖(α • u₁ + β • u₂) - c‖ + r ≤ α * (‖u₁ - c‖ + r) + β * (‖u₂ - c‖ + r) := by
    rw [sub_convex_comb u₁ u₂ c hαβ]
    have hr' : r = α * r + β * r := by rw [← add_mul, hαβ, one_mul]
    calc ‖α • (u₁ - c) + β • (u₂ - c)‖ + r
        ≤ ‖α • (u₁ - c)‖ + ‖β • (u₂ - c)‖ + (α * r + β * r) := by
            linarith [norm_add_le (α • (u₁ - c)) (β • (u₂ - c))]
      _ = α * (‖u₁ - c‖ + r) + β * (‖u₂ - c‖ + r) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]; ring
  have hsq1 := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) hr) hnorm 2
  have hsq2 := sq_convex_comb (x := ‖u₁ - c‖ + r) (y := ‖u₂ - c‖ + r) hα hβ hαβ
  have hC : C = α * C + β * C := by rw [← add_mul, hαβ, one_mul]
  linarith

private lemma rateTaylorLower_concave_comb {gamma0 dl PS₁ PS₂ d₁ d₂ α β : ℝ}
    (hgamma : 0 ≤ gamma0) (hdl : 0 < dl) (hPS₁ : 0 ≤ PS₁) (hPS₂ : 0 ≤ PS₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α * rateTaylorLower gamma0 PS₁ d₁ dl + β * rateTaylorLower gamma0 PS₂ d₂ dl ≤
      rateTaylorLower gamma0 (α * PS₁ + β * PS₂) (α * d₁ + β * d₂) dl := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := log_concave_comb (x := gamma0 * PS₁ + d₁) (y := gamma0 * PS₂ + d₂)
    (by linarith [mul_nonneg hgamma hPS₁]) (by linarith [mul_nonneg hgamma hPS₂]) hα hβ hαβ
  rw [show α * (gamma0 * PS₁ + d₁) + β * (gamma0 * PS₂ + d₂) =
    gamma0 * (α * PS₁ + β * PS₂) + (α * d₁ + β * d₂) by ring] at hlog
  have hlogb : α * Real.logb 2 (gamma0 * PS₁ + d₁) + β * Real.logb 2 (gamma0 * PS₂ + d₂) ≤
      Real.logb 2 (gamma0 * (α * PS₁ + β * PS₂) + (α * d₁ + β * d₂)) := by
    simp only [← Real.log_div_log]
    have hdiv := div_le_div_of_nonneg_right hlog hlog2.le
    linarith [show (α * Real.log (gamma0 * PS₁ + d₁) + β * Real.log (gamma0 * PS₂ + d₂)) /
        Real.log 2 = α * (Real.log (gamma0 * PS₁ + d₁) / Real.log 2) +
        β * (Real.log (gamma0 * PS₂ + d₂) / Real.log 2) by ring]
  have hdl_ne : dl * Real.log 2 ≠ 0 := mul_ne_zero hdl.ne' hlog2.ne'
  have hlin : α * (-Real.logb 2 dl - (d₁ - dl) / (dl * Real.log 2)) +
      β * (-Real.logb 2 dl - (d₂ - dl) / (dl * Real.log 2)) =
      -Real.logb 2 dl - ((α * d₁ + β * d₂) - dl) / (dl * Real.log 2) := by
    have hc : (α + β) * Real.logb 2 dl = Real.logb 2 dl := by rw [hαβ, one_mul]
    have hl : (α * d₁ + β * d₂) - (α + β) * dl = (α * d₁ + β * d₂) - dl := by rw [hαβ, one_mul]
    calc α * (-Real.logb 2 dl - (d₁ - dl) / (dl * Real.log 2)) +
          β * (-Real.logb 2 dl - (d₂ - dl) / (dl * Real.log 2))
        = -((α + β) * Real.logb 2 dl) -
            ((α * d₁ + β * d₂) - (α + β) * dl) / (dl * Real.log 2) := by field_simp [hdl_ne]; ring
      _ = _ := by rw [hc, hl]
  rw [rateTaylorLower_def, rateTaylorLower_def, rateTaylorLower_def]; linarith

private lemma distSqTaylorLower_affine_comb (qS₁ qS₂ qSl qHat : EuclideanSpace ℝ (Fin 2))
    {α β : ℝ} (hαβ : α + β = 1) :
    distSqTaylorLower (α • qS₁ + β • qS₂) qSl qHat =
      α * distSqTaylorLower qS₁ qSl qHat + β * distSqTaylorLower qS₂ qSl qHat := by
  rw [distSqTaylorLower_def, distSqTaylorLower_def, distSqTaylorLower_def]
  have hconst : (α + β) * ‖qSl - qHat‖ ^ 2 = ‖qSl - qHat‖ ^ 2 := by rw [hαβ, one_mul]
  rw [sub_convex_comb qS₁ qS₂ qSl hαβ, inner_add_right, inner_smul_right, inner_smul_right]
  calc ‖qSl - qHat‖ ^ 2 + 2 * (α * inner ℝ (qSl - qHat) (qS₁ - qSl) +
          β * inner ℝ (qSl - qHat) (qS₂ - qSl))
      = (α + β) * ‖qSl - qHat‖ ^ 2 + 2 * (α * inner ℝ (qSl - qHat) (qS₁ - qSl) +
          β * inner ℝ (qSl - qHat) (qS₂ - qSl)) := by rw [hconst]
    _ = _ := by ring

private lemma logPowerTaylorUpper_affine_comb (rho0 PS₁ PS₂ PSl α β : ℝ) (hαβ : α + β = 1) :
    logPowerTaylorUpper rho0 (α * PS₁ + β * PS₂) PSl =
      α * logPowerTaylorUpper rho0 PS₁ PSl + β * logPowerTaylorUpper rho0 PS₂ PSl := by
  rw [logPowerTaylorUpper_def, logPowerTaylorUpper_def, logPowerTaylorUpper_def]
  have hc : (α + β) * Real.log (rho0 * PSl) = Real.log (rho0 * PSl) := by rw [hαβ, one_mul]
  have hl : (α * PS₁ + β * PS₂) - (α + β) * PSl = (α * PS₁ + β * PS₂) - PSl := by rw [hαβ, one_mul]
  calc Real.log (rho0 * PSl) + ((α * PS₁ + β * PS₂) - PSl) / PSl
      = (α + β) * Real.log (rho0 * PSl) + ((α * PS₁ + β * PS₂) - (α + β) * PSl) / PSl := by
          rw [hc, hl]
    _ = _ := by ring

private lemma invSlackTaylorLower_affine_comb (c₁ c₂ cl α β : ℝ) (hαβ : α + β = 1) :
    invSlackTaylorLower (α * c₁ + β * c₂) cl =
      α * invSlackTaylorLower c₁ cl + β * invSlackTaylorLower c₂ cl := by
  rw [invSlackTaylorLower_def, invSlackTaylorLower_def, invSlackTaylorLower_def]
  have hc : (α + β) * (1 / cl) = 1 / cl := by rw [hαβ, one_mul]
  have hl : (α * c₁ + β * c₂) - (α + β) * cl = (α * c₁ + β * c₂) - cl := by rw [hαβ, one_mul]
  calc 1 / cl - ((α * c₁ + β * c₂) - cl) / cl ^ 2
      = (α + β) * (1 / cl) - ((α * c₁ + β * c₂) - (α + β) * cl) / cl ^ 2 := by rw [hc, hl]
    _ = _ := by ring

private lemma sProcedureLinearMatrix_convex_comb
    (qS₁ qS₂ qSl qHat : EuclideanSpace ℝ (Fin 2)) (HS r v₁ v₂ th₁ th₂ : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (h₁ : 0 ≤ wardenDiskSProcedureLinearMatrix qS₁ qHat HS r v₁ th₁
      (distSqTaylorLower qS₁ qSl qHat))
    (h₂ : 0 ≤ wardenDiskSProcedureLinearMatrix qS₂ qHat HS r v₂ th₂
      (distSqTaylorLower qS₂ qSl qHat)) :
    0 ≤ wardenDiskSProcedureLinearMatrix (α • qS₁ + β • qS₂) qHat HS r
      (α * v₁ + β * v₂) (α * th₁ + β * th₂)
      (distSqTaylorLower (α • qS₁ + β • qS₂) qSl qHat) := by
  have hmat : wardenDiskSProcedureLinearMatrix (α • qS₁ + β • qS₂) qHat HS r
        (α * v₁ + β * v₂) (α * th₁ + β * th₂)
        (distSqTaylorLower (α • qS₁ + β • qS₂) qSl qHat) =
      α • wardenDiskSProcedureLinearMatrix qS₁ qHat HS r v₁ th₁
          (distSqTaylorLower qS₁ qSl qHat) +
        β • wardenDiskSProcedureLinearMatrix qS₂ qHat HS r v₂ th₂
          (distSqTaylorLower qS₂ qSl qHat) := by
    have hcm := distSqTaylorLower_affine_comb qS₁ qS₂ qSl qHat hαβ
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [wardenDiskSProcedureLinearMatrix_def, Matrix.homogQuadMatrix_inl_inl,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · simp [hij]; linarith
      · simp [hij]
    · simp only [wardenDiskSProcedureLinearMatrix_def, Matrix.homogQuadMatrix_inl_inr,
        Matrix.add_apply, Matrix.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hqi : qHat i = α * qHat i + β * qHat i := by rw [← add_mul, hαβ, one_mul]
      linarith
    · simp only [wardenDiskSProcedureLinearMatrix_def, Matrix.homogQuadMatrix_inr_inl,
        Matrix.add_apply, Matrix.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hqj : qHat j = α * qHat j + β * qHat j := by rw [← add_mul, hαβ, one_mul]
      linarith
    · simp only [wardenDiskSProcedureLinearMatrix_def, Matrix.homogQuadMatrix_inr_inr,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hcm]
      have hHS : HS ^ 2 = α * HS ^ 2 + β * HS ^ 2 := by rw [← add_mul, hαβ, one_mul]
      linarith
  rw [hmat, Matrix.le_iff, sub_zero]; rw [Matrix.le_iff, sub_zero] at h₁ h₂
  exact (h₁.smul hα).add (h₂.smul hβ)

private lemma feasible_sca_convex_comb {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax Kfac : ℝ} (hGamma : 0 < gammaMax) (hKfac : 0 < Kfac)
    {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan₁ plan₂ : UavControlPlan p} {sl₁ sl₂ : ScaSlackVars p}
    (h₁ : FeasibleScaCore p gammaMax Kfac anc plan₁ sl₁)
    (h₂ : FeasibleScaCore p gammaMax Kfac anc plan₂ sl₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    FeasibleScaCore p gammaMax Kfac anc (UavControlPlan.convexComb α β plan₁ plan₂)
      (ScaSlackVars.convexComb α β sl₁ sl₂) := by
  have _ := hKfac
  rcases h₁ with ⟨hV₁, hsl₁, hd₁, heta₁, hlog₁, hb₁, hc₁, hth₁, hLMI₁⟩
  rcases h₂ with ⟨hV₂, hsl₂, hd₂, heta₂, hlog₂, hb₂, hc₂, hth₂, hLMI₂⟩
  have hd_le : ∀ k n, ‖(α • plan₁.qS n + β • plan₂.qS n) - p.qU k‖ ^ 2 + p.HS ^ 2 ≤
      α * sl₁.d k n + β * sl₂.d k n := fun k n ↦ by
    have h0 := norm_sub_add_rad_sq_convex_comb (plan₁.qS n) (plan₂.qS n) (p.qU k)
      (r := 0) le_rfl (p.HS ^ 2) hα hβ hαβ
    simp only [add_zero] at h0
    exact h0.trans (add_le_add (mul_le_mul_of_nonneg_left (hd₁ k n) hα)
      (mul_le_mul_of_nonneg_left (hd₂ k n) hβ))
  refine ⟨trajectoryAndPowerValid_convex_comb hV₁ hV₂ hα hβ hαβ,
    ⟨fun m n ↦ pos_convex_comb (hsl₁.1 m n) (hsl₂.1 m n) hα hβ hαβ,
     fun m n ↦ pos_convex_comb (hsl₁.2.1 m n) (hsl₂.2.1 m n) hα hβ hαβ,
     fun m n ↦ pos_convex_comb (hsl₁.2.2.1 m n) (hsl₂.2.2.1 m n) hα hβ hαβ,
     fun k n ↦ pos_convex_comb (hsl₁.2.2.2 k n) (hsl₂.2.2.2 k n) hα hβ hαβ⟩,
    hd_le, fun k ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_,
    fun m n ↦ (norm_sub_add_rad_sq_convex_comb (plan₁.qJ n) (plan₂.qJ n) (p.qWHat m)
      (hp.rW_nonneg m) (p.HJ ^ 2) hα hβ hαβ).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hc₁ m n) hα)
        (mul_le_mul_of_nonneg_left (hc₂ m n) hβ)),
    fun m n ↦ add_nonneg (mul_nonneg hα (hth₁ m n)) (mul_nonneg hβ (hth₂ m n)),
    fun m n ↦ sProcedureLinearMatrix_convex_comb (plan₁.qS n) (plan₂.qS n) (anc.qSl n)
      (p.qWHat m) p.HS (p.rW m) (sl₁.v m n) (sl₂.v m n) (sl₁.theta m n) (sl₂.theta m n)
      hα hβ hαβ (hLMI₁ m n) (hLMI₂ m n)⟩
  · simp only [UavControlPlan.convexComb_ps, ScaSlackVars.convexComb_d, ScaSlackVars.convexComb_eta]
    have hsum :
        α * ∑ n : Fin p.Nt,
            rateTaylorLower (p.rho0 / p.sigmaSq) (plan₁.PS n) (sl₁.d k n) (anc.dl k n) +
          β * ∑ n : Fin p.Nt,
            rateTaylorLower (p.rho0 / p.sigmaSq) (plan₂.PS n) (sl₂.d k n) (anc.dl k n) ≤
        ∑ n : Fin p.Nt, rateTaylorLower (p.rho0 / p.sigmaSq) (α * plan₁.PS n + β * plan₂.PS n)
          (α * sl₁.d k n + β * sl₂.d k n) (anc.dl k n) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ rateTaylorLower_concave_comb
        (div_nonneg hp.rho0_pos.le hp.sigmaSq_pos.le) (hAnc.2.2 k n)
        (hV₁.1 n).1 (hV₂.1 n).1 (hsl₁.2.2.2 k n) (hsl₂.2.2.2 k n) hα hβ hαβ
    have hnt : 0 ≤ (1 / (p.Nt : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (heta₁ k) hα, mul_le_mul_of_nonneg_left (heta₂ k) hβ]
  · simp only [UavControlPlan.convexComb_ps, ScaSlackVars.convexComb_b, ScaSlackVars.convexComb_v]
    rw [logPowerTaylorUpper_affine_comb _ _ _ _ _ _ hαβ]
    have hb := log_concave_comb (mul_pos hGamma (hsl₁.1 m n)) (mul_pos hGamma (hsl₂.1 m n))
      hα hβ hαβ
    have hv := log_concave_comb (hsl₁.2.2.1 m n) (hsl₂.2.2.1 m n) hα hβ hαβ
    rw [show α * (gammaMax * sl₁.b m n) + β * (gammaMax * sl₂.b m n) =
      gammaMax * (α * sl₁.b m n + β * sl₂.b m n) by ring] at hb
    have hK_const : Real.log Kfac = α * Real.log Kfac + β * Real.log Kfac := by
      rw [← add_mul, hαβ, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hlog₁ m n) hα, mul_le_mul_of_nonneg_left (hlog₂ m n) hβ]
  · simp only [ScaSlackVars.convexComb_b, ScaSlackVars.convexComb_c]
    rw [invSlackTaylorLower_affine_comb _ _ _ _ _ hαβ]
    have hsig : p.sigmaSq = α * p.sigmaSq + β * p.sigmaSq := by rw [← add_mul, hαβ, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hb₁ m n) hα, mul_le_mul_of_nonneg_left (hb₂ m n) hβ]

/-- **Convexity of $\mathcal{P}_{1.2}$**: the feasible set of `FeasibleP1_2 p gammaMax anc` is
closed under convex combinations. -/
theorem feasibleP1_2_convex_comb {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan₁ plan₂ : UavControlPlan p} {sl₁ sl₂ : ScaSlackVars p}
    (h₁ : FeasibleP1_2 p gammaMax anc plan₁ sl₁) (h₂ : FeasibleP1_2 p gammaMax anc plan₂ sl₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    FeasibleP1_2 p gammaMax anc (UavControlPlan.convexComb α β plan₁ plan₂)
      (ScaSlackVars.convexComb α β sl₁ sl₂) :=
  (feasibleP1_2_iff_core _ _ _ _ _).mpr (feasible_sca_convex_comb hp hGamma zero_lt_one hAnc
    ((feasibleP1_2_iff_core _ _ _ _ _).mp h₁) ((feasibleP1_2_iff_core _ _ _ _ _).mp h₂) hα hβ hαβ)

/-- **Convexity of $\mathcal{P}_{1.4}$**: the feasible set of `FeasibleP1_4 p gammaMax anc` is
closed under convex combinations. -/
theorem feasibleP1_4_convex_comb {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan₁ plan₂ : UavControlPlan p} {sl₁ sl₂ : ScaSlackVars p}
    (h₁ : FeasibleP1_4 p gammaMax anc plan₁ sl₁) (h₂ : FeasibleP1_4 p gammaMax anc plan₂ sl₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    FeasibleP1_4 p gammaMax anc (UavControlPlan.convexComb α β plan₁ plan₂)
      (ScaSlackVars.convexComb α β sl₁ sl₂) := by
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := Nat.cast_pos.mpr (by have := hp.one_le_k; omega)
  exact feasible_sca_convex_comb hp hGamma hK_pos hAnc h₁ h₂ hα hβ hαβ

/-- The multi-antenna Pinsker SINR threshold `gammaMax2 I eps` never exceeds `gammaMax1 I eps`. -/
theorem gammaMax2_le_gammaMax1 {I : ℕ} (hI : 1 ≤ I) {eps : ℝ} (heps0 : 0 < eps)
    (heps1 : eps < 1) : gammaMax2 I eps ≤ gammaMax1 I eps := by
  let γ : ℝ := gammaMax2 I eps
  have hγ : 0 < γ := gammaMax2_pos hI heps0
  have h1γ : 0 < 1 + γ := by linarith
  have hdep_eq : multiAntennaDep I 1 1 0 γ = singleAntennaDepOfSinr I γ := by
    rw [multiAntennaDep_eq hI le_rfl zero_lt_one le_rfl hγ, singleAntennaDepOfSinr_def,
      ite_eq_left hγ, show multiAntennaThreshold I 1 1 0 γ = (I : ℝ) * Real.log (1 + γ) by
        rw [multiAntennaThreshold_def]; simp,
      show 2 * trueKappa 1 1 0 γ γ = γ by rw [trueKappa_def]; field_simp [h1γ.ne']; simp,
      show 2 * trueKappa 1 1 0 γ 0 = γ / (1 + γ) by rw [trueKappa_def]; field_simp [h1γ.ne']; simp,
      show ((I : ℝ) * Real.log (1 + γ)) / (γ / (1 + γ)) =
        (I : ℝ) * (1 + γ) * Real.log (1 + γ) / γ by field_simp [hγ.ne', h1γ.ne']]
    ring
  have hkl : (InformationTheory.klDiv (multiAntennaObsMeasure I 1 1 0)
      (multiAntennaObsMeasure I 1 1 γ)).toReal ≤ 2 * eps ^ 2 := by
    rw [toReal_klDiv_multiAntennaObsMeasure I le_rfl zero_lt_one le_rfl hγ.le hγ.le]
    simpa using (klDivOfSinr_gammaMax2 hI heps0).le
  exact (singleAntennaDepOfSinr_ge_iff_le_gammaMax1 hI heps0 heps1 hγ.le).mp
    (hdep_eq ▸ multiAntennaDep_ge_one_sub_eps_of_klDiv_le I le_rfl zero_lt_one le_rfl hγ.le
      heps0.le hkl)

private lemma one_div_hundred_le_gammaMax2_table1 : (1 : ℝ) / 100 ≤ gammaMax2 30 0.05 := by
  refine (klDivOfSinr_le_iff_le_gammaMax2 (by omega : 1 ≤ 30)
    (by norm_num : (0 : ℝ) < 0.05) (by norm_num : (0 : ℝ) ≤ 1 / 100)).mp ?_
  rw [klDivOfSinr_def]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 100)
  norm_num at hlog ⊢; linarith

private lemma norm_le_of_sq_le_sq {x : EuclideanSpace ℝ (Fin 2)} {B : ℝ} (hB : 0 ≤ B)
    (hsq : ‖x‖ ^ 2 ≤ B ^ 2) : ‖x‖ ≤ B := by nlinarith [norm_nonneg x]

private lemma minAvgCovertRate_pos_of_strictPosPower {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} (hPS : ∀ n, 0 < plan.PS n) :
    0 < minAvgCovertRate p hp.nu_pos plan := by
  rw [minAvgCovertRate_def, Finset.lt_inf'_iff ⟨⟨0, hp.nu_pos⟩, Finset.mem_univ _⟩]
  intro k _; rw [avgCovertRate_def]
  refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hp.nt_pos))
    (Finset.sum_pos' (fun n _ ↦ slotCovertRate_nonneg hp (hPS n).le k)
      ⟨⟨0, hp.nt_pos⟩, Finset.mem_univ _, ?_⟩)
  rw [slotCovertRate_def, userSnr_def]; refine Real.logb_pos (by norm_num : (1 : ℝ) < 2) ?_
  linarith [mul_pos (div_pos (hPS ⟨0, hp.nt_pos⟩) hp.sigmaSq_pos)
    (sq_pos_of_pos (hSU_pos hp k (plan.qS ⟨0, hp.nt_pos⟩)))]

private lemma sinr_le_one_div_hundred {Kfac PS num den sigmaSq : ℝ} (hK : 0 < Kfac)
    (hPS : PS = 1 / 1000000) (hnum : num ≤ 1 / 10000000)
    (hden : (1 : ℝ) / 5000000000 ≤ den) (hsig : 0 ≤ sigmaSq) :
    (Kfac * PS * num) / (sigmaSq + Kfac * 0.1 * den) ≤ 1 / 100 := by
  have hnum_le : Kfac * PS * num ≤ Kfac * (1 / 10000000000000) := by
    rw [hPS]
    calc Kfac * ((1 : ℝ) / 1000000) * num
        ≤ Kfac * ((1 : ℝ) / 1000000) * (1 / 10000000) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = Kfac * (1 / 10000000000000) := by ring
  have hden_ge : Kfac * ((1 : ℝ) / 50000000000) ≤ sigmaSq + Kfac * 0.1 * den := by
    linarith [mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ Kfac * 0.1)]
  calc (Kfac * PS * num) / (sigmaSq + Kfac * 0.1 * den)
      ≤ (Kfac * (1 / 10000000000000)) / (Kfac * ((1 : ℝ) / 50000000000)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 1 / 200 := by field_simp [hK.ne']; norm_num
    _ ≤ 1 / 100 := by norm_num

private lemma table1_qJF_sub_norm_le (y : ℝ) :
    ‖euclideanTwo_vec2 700 y - euclideanTwo_vec2 (-100) y‖ ≤ 800 := by
  refine norm_le_of_sq_le_sq (by norm_num) ?_
  rw [norm_sq_euclideanTwo_sub]
  simp only [euclideanTwo_vec2_apply_zero, euclideanTwo_vec2_apply_one]; norm_num

private lemma exists_strictPosPower_table1_common {p : AerialCovertParams} (hp : p.Admissible)
    (hK : 1 ≤ p.K) (hI : p.I = 30) (hNt : p.Nt = 50) (hT0 : p.T0 = 100)
    (hHS : p.HS = 100) (hHJ : p.HJ = 70) (hrho0 : p.rho0 = 1e-3) (hPmax : p.Pmax = 0.2)
    (hPJ : p.PJ = 0.1) (hVS : p.VSmax = 20) (hVJ : p.VJmax = 10) (heps : p.eps = 0.05)
    (hrW_pos : ∀ m, 0 < p.rW m) (hrW_le : ∀ m, p.rW m ≤ 30)
    (hqSI : p.qSI = euclideanTwo_vec2 (-100) 100) (hqSF : p.qSF = euclideanTwo_vec2 700 100)
    (hqJI_norm : ‖p.qJI‖ ≤ 200) (hqJF_sub_norm : ‖p.qJF - p.qJI‖ ≤ 800)
    (hqWHat_norm : ∀ m, ‖p.qWHat m‖ ≤ 600) :
    (∃ (anc : ScaAnchor p) (plan : UavControlPlan p) (sl : ScaSlackVars p),
      anc.Positive p ∧ (∀ n, 0 < plan.PS n) ∧ 0 < sl.eta ∧
      FeasibleP1_2 p (gammaMax1 p.I p.eps) anc plan sl) ∧
    (∃ (anc : ScaAnchor p) (plan : UavControlPlan p) (sl : ScaSlackVars p),
      anc.Positive p ∧ (∀ n, 0 < plan.PS n) ∧ 0 < sl.eta ∧
      FeasibleP1_4 p (gammaMax2 p.I p.eps) anc plan sl) := by
  let P0 : ℝ := 1 / 1000000
  let plan : UavControlPlan p := straightLinePlan p (fun _ ↦ P0)
  have hP0_pos : ∀ n : Fin p.Nt, 0 < plan.PS n := fun _ ↦ by
    rw [straightLinePlan_ps]; dsimp only [P0]; norm_num
  have hNt_cast : (p.Nt : ℝ) = 50 := by exact_mod_cast hNt
  have hdt : deltaT p = 100 / 50 := by rw [deltaT_def, hT0, hNt]; norm_num
  have hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p := by
    rw [hqSF, hqSI, hNt_cast, hVS, hdt]; exact (table1_qJF_sub_norm_le 100).trans (by norm_num)
  have hValid : TrajectoryAndPowerValid p plan :=
    trajectoryAndPowerValid_straightLinePlan hp
      (fun _ ↦ ⟨by dsimp only [P0]; norm_num, by rw [hPmax]; dsimp only [P0]; norm_num⟩)
      hDistS (by rw [hNt_cast, hVJ, hdt]; linarith)
  have hGamma2 : (1 : ℝ) / 100 ≤ gammaMax2 p.I p.eps := by
    rw [hI, heps]; exact one_div_hundred_le_gammaMax2_table1
  have hGamma1 : (1 : ℝ) / 100 ≤ gammaMax1 p.I p.eps := by
    rw [hI, heps]; exact one_div_hundred_le_gammaMax2_table1.trans
      (gammaMax2_le_gammaMax1 (by omega : 1 ≤ 30) (by norm_num) (by norm_num))
  have hBounds : ∀ (m : Fin p.NW) (n : Fin p.Nt),
      p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2) ≤ 1 / 10000000 ∧
      (1 : ℝ) / 5000000000 ≤ p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2) := by
    intro m n; constructor
    · rw [hrho0, hHS]
      have hden : (10000 : ℝ) ≤ (max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + 100 ^ 2 := by
        nlinarith [sq_nonneg (max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m))]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden).trans (by norm_num)
    · have ht_nonneg : 0 ≤ (n : ℝ) / ((p.Nt : ℝ) - 1) := by rw [hNt_cast]; positivity
      have ht_le_one : (n : ℝ) / ((p.Nt : ℝ) - 1) ≤ 1 := by
        have hlt : (n : ℝ) + 1 ≤ 50 := by exact_mod_cast (hNt ▸ n.isLt : (n : ℕ) + 1 ≤ 50)
        rw [hNt_cast]; exact div_le_one_of_le₀ (by linarith) (by norm_num)
      have hqJ_norm : ‖plan.qJ n‖ ≤ 1000 := by
        rw [straightLinePlan_qJ]
        have hsmul : ‖((n : ℝ) / ((p.Nt : ℝ) - 1)) • (p.qJF - p.qJI)‖ ≤ 1 * 800 := by
          rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
          exact mul_le_mul ht_le_one hqJF_sub_norm (norm_nonneg _) zero_le_one
        linarith [norm_add_le p.qJI (((n : ℝ) / ((p.Nt : ℝ) - 1)) • (p.qJF - p.qJI))]
      have hdist_le : ‖plan.qJ n - p.qWHat m‖ + p.rW m ≤ 2000 := by
        linarith [norm_sub_le (plan.qJ n) (p.qWHat m), hqWHat_norm m, hrW_le m]
      have hden_le : (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 ≤ 5000000 := by
        rw [hHJ]
        linarith [pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (hp.rW_nonneg m)) hdist_le 2]
      have hden_pos : 0 < (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 := by
        rw [hHJ]; linarith [sq_nonneg (‖plan.qJ n - p.qWHat m‖ + p.rW m)]
      rw [hrho0]; exact le_trans (by norm_num : (1 : ℝ) / 5000000000 ≤ (1e-3 : ℝ) / 5000000)
        (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le)
  have heta_pos := minAvgCovertRate_pos_of_strictPosPower hp hP0_pos
  have hSinr1 : ∀ (m : Fin p.NW) (n : Fin p.Nt),
      (plan.PS n * (p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2))) /
        (p.PJ * (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) + p.sigmaSq) ≤
        gammaMax1 p.I p.eps := fun m n ↦ by
    have h1 := sinr_le_one_div_hundred (Kfac := 1) (PS := plan.PS n) (sigmaSq := p.sigmaSq)
      zero_lt_one (straightLinePlan_ps p _ n) (hBounds m n).1 (hBounds m n).2 hp.sigmaSq_pos.le
    rw [hPJ, show (plan.PS n * (p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 +
        p.HS ^ 2))) / ((0.1 : ℝ) * (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 +
        p.HJ ^ 2)) + p.sigmaSq) = (1 * plan.PS n * (p.rho0 / ((max 0 (‖plan.qS n -
        p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2))) / (p.sigmaSq + 1 * 0.1 * (p.rho0 /
        ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2))) by ring]
    exact h1.trans hGamma1
  have hSinr2 : ∀ (m : Fin p.NW) (n : Fin p.Nt),
      ((p.K : ℝ) * plan.PS n *
          (p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2))) /
        (p.sigmaSq + (p.K : ℝ) * p.PJ *
          (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2))) ≤
        gammaMax2 p.I p.eps := fun m n ↦ by
    have h2 := sinr_le_one_div_hundred (Kfac := (p.K : ℝ)) (PS := plan.PS n)
      (sigmaSq := p.sigmaSq) (Nat.cast_pos.mpr hK) (straightLinePlan_ps p _ n)
      (hBounds m n).1 (hBounds m n).2 hp.sigmaSq_pos.le
    rw [hPJ]; exact h2.trans hGamma2
  obtain ⟨anc₁, sl₁, hAnc₁, heta₁, hFeas₁⟩ := exists_slack_feasibleP1_2_at_plan hp
    (lt_of_lt_of_le (by norm_num) hGamma1) hrW_pos hValid hP0_pos hSinr1
  obtain ⟨anc₂, sl₂, hAnc₂, heta₂, hFeas₂⟩ := exists_slack_feasibleP1_4_at_plan hp
    (lt_of_lt_of_le (by norm_num) hGamma2) hrW_pos hValid hP0_pos hSinr2
  exact ⟨⟨anc₁, plan, sl₁, hAnc₁, hP0_pos, heta₁ ▸ heta_pos, hFeas₁⟩,
    ⟨anc₂, plan, sl₂, hAnc₂, hP0_pos, heta₂ ▸ heta_pos, hFeas₂⟩⟩
private lemma table1_rW_pos (m : Fin 3) : 0 < (![15, 30, 15] : Fin 3 → ℝ) m := by
  fin_cases m <;> norm_num
private lemma table1_rW_le (m : Fin 3) : (![15, 30, 15] : Fin 3 → ℝ) m ≤ 30 := by
  fin_cases m <;> norm_num
private lemma table1_qJI_norm_le {y : ℝ} (hy : y ^ 2 ≤ 2500) :
    ‖euclideanTwo_vec2 (-100) y‖ ≤ 200 := by
  refine norm_le_of_sq_le_sq (by norm_num) ?_
  rw [norm_sq_euclideanTwo]; simp only [euclideanTwo_vec2_apply_zero, euclideanTwo_vec2_apply_one]
  linarith
private lemma table1_vec3_norm_le {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h₀ : x₀ ^ 2 + y₀ ^ 2 ≤ 360000) (h₁ : x₁ ^ 2 + y₁ ^ 2 ≤ 360000)
    (h₂ : x₂ ^ 2 + y₂ ^ 2 ≤ 360000) (m : Fin 3) :
    ‖(![euclideanTwo_vec2 x₀ y₀, euclideanTwo_vec2 x₁ y₁, euclideanTwo_vec2 x₂ y₂] :
      Fin 3 → EuclideanSpace ℝ (Fin 2)) m‖ ≤ 600 := by
  refine norm_le_of_sq_le_sq (by norm_num) ?_; rw [norm_sq_euclideanTwo]
  fin_cases m <;> simp [euclideanTwo_vec2_apply_zero, euclideanTwo_vec2_apply_one] <;> linarith

/-- Strictly positive-power witness for `FeasibleP1_2` on Table I Scenario 1 (`1 ≤ K`). -/
theorem exists_strictPosPower_feasibleP1_2_table1Scenario1 {K : ℕ} (hK : 1 ≤ K) :
    let p := table1Scenario1Params K (euclideanTwo_vec2 (-100) 50) (euclideanTwo_vec2 700 50)
    ∃ (anc : ScaAnchor p) (plan : UavControlPlan p) (sl : ScaSlackVars p),
      anc.Positive p ∧ (∀ n, 0 < plan.PS n) ∧ 0 < sl.eta ∧
      FeasibleP1_2 p (gammaMax1 p.I p.eps) anc plan sl :=
  (exists_strictPosPower_table1_common (table1Scenario1Params_admissible hK _ _) hK
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl table1_rW_pos table1_rW_le rfl rfl
    (table1_qJI_norm_le (by norm_num)) (table1_qJF_sub_norm_le 50)
    (table1_vec3_norm_le (by norm_num) (by norm_num) (by norm_num))).1

/-- Strictly positive-power witness for `FeasibleP1_4` on Table I Scenario 1 (`1 ≤ K`). -/
theorem exists_strictPosPower_feasibleP1_4_table1Scenario1 {K : ℕ} (hK : 1 ≤ K) :
    let p := table1Scenario1Params K (euclideanTwo_vec2 (-100) 50) (euclideanTwo_vec2 700 50)
    ∃ (anc : ScaAnchor p) (plan : UavControlPlan p) (sl : ScaSlackVars p),
      anc.Positive p ∧ (∀ n, 0 < plan.PS n) ∧ 0 < sl.eta ∧
      FeasibleP1_4 p (gammaMax2 p.I p.eps) anc plan sl :=
  (exists_strictPosPower_table1_common (table1Scenario1Params_admissible hK _ _) hK
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl table1_rW_pos table1_rW_le rfl rfl
    (table1_qJI_norm_le (by norm_num)) (table1_qJF_sub_norm_le 50)
    (table1_vec3_norm_le (by norm_num) (by norm_num) (by norm_num))).2

/-- Strictly positive-power witness for `FeasibleP1_2` on Table I Scenario 2 (`1 ≤ K`). -/
theorem exists_strictPosPower_feasibleP1_2_table1Scenario2 {K : ℕ} (hK : 1 ≤ K) :
    let p := table1Scenario2Params K (euclideanTwo_vec2 (-100) (-50)) (euclideanTwo_vec2 700 (-50))
    ∃ (anc : ScaAnchor p) (plan : UavControlPlan p) (sl : ScaSlackVars p),
      anc.Positive p ∧ (∀ n, 0 < plan.PS n) ∧ 0 < sl.eta ∧
      FeasibleP1_2 p (gammaMax1 p.I p.eps) anc plan sl :=
  (exists_strictPosPower_table1_common (table1Scenario2Params_admissible hK _ _) hK
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl table1_rW_pos table1_rW_le rfl rfl
    (table1_qJI_norm_le (by norm_num)) (table1_qJF_sub_norm_le (-50))
    (table1_vec3_norm_le (by norm_num) (by norm_num) (by norm_num))).1

/-- Strictly positive-power witness for `FeasibleP1_4` on Table I Scenario 2 (`1 ≤ K`). -/
theorem exists_strictPosPower_feasibleP1_4_table1Scenario2 {K : ℕ} (hK : 1 ≤ K) :
    let p := table1Scenario2Params K (euclideanTwo_vec2 (-100) (-50)) (euclideanTwo_vec2 700 (-50))
    ∃ (anc : ScaAnchor p) (plan : UavControlPlan p) (sl : ScaSlackVars p),
      anc.Positive p ∧ (∀ n, 0 < plan.PS n) ∧ 0 < sl.eta ∧
      FeasibleP1_4 p (gammaMax2 p.I p.eps) anc plan sl :=
  (exists_strictPosPower_table1_common (table1Scenario2Params_admissible hK _ _) hK
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl table1_rW_pos table1_rW_le rfl rfl
    (table1_qJI_norm_le (by norm_num)) (table1_qJF_sub_norm_le (-50))
    (table1_vec3_norm_le (by norm_num) (by norm_num) (by norm_num))).2

end ConvexSubproblems

end Papers.arxiv_2310_13932
