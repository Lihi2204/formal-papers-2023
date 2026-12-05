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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_13932.SystemModel
public import Papers.arxiv_2310_13932.SingleAntennaDetection
public import Papers.arxiv_2310_13932.MultiAntennaDetection
public import Papers.arxiv_2310_13932.ScaSubproblems

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IPM Computational Complexity, Benchmark Schemes, and Comparative Statics

Interior-point method (IPM) complexity of the successive convex approximation (SCA) subproblems,
benchmark trajectory/hovering schemes and their objective dominance against the jointly optimized
design, single- vs. multi-antenna covert SINR threshold ordering, decoupled slot transmit power
caps, and comparative statics in $\varepsilon$, $I$, $P_J$, $r_m$, and $K$ for `arXiv:2310.13932v1`.
All results are proved under standard Lean axioms without additional axioms or placeholders.

## Main definitions & results

* **Section III-C (lines 654–664 — IPM complexity)**: `nonSdpConstraintCount`, `sdpConeCount`,
  `nonSdpConstraintCount_decomposition`, `ipmIterationCost`, `algorithm1Complexity`, strict
  monotonicity in $N_U$, $N_W$, $N_t$, antitone growth in $\hat{\varepsilon}$, and polynomial bound
  `algorithm1Complexity_le_poly`.
* **Section V (lines 881–908 — Benchmarks 1–3)**: `FeasibleBenchmark1`, `FeasibleBenchmark2`,
  `FeasibleBenchmark3Fixed`, `FeasibleBenchmark3FreeHover`, inclusions in `FeasibleThresholdP1`,
  straight-line and Table I non-emptiness, uniform rate bounds, and
  `sSup_benchmark_le_sSup_proposed`.
* **Section V (lines 962–1096 — Thresholds, slot power caps & comparative statics)**:
  `multiAntennaDep_one_eq_singleAntennaDep`, `singleAntennaSlotPowerCap`,
  `multiAntennaSlotPowerCap`, `maxSingleAntennaSlotPower`, `maxMultiAntennaSlotPower`,
  `TrajectoryValid`, `singleAntennaMaxPowerPlan`, `multiAntennaMaxPowerPlan`, monotonicity /
  antitonicity theorems in $\gamma_{\max}$, $\varepsilon$, $I$, $P_J$, $r_m$, and $K$, and
  `sSup_feasiblePinskerP1_le_sSup_exactDep_singleAntenna`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2310_13932

/-! ### 1. SDP Constraint Count and IPM Computational Complexity -/

/-- Number of non-SDP scalar constraints $A_t = N_U + 4 N_t N_W + N_t N_U + 3 N_t + 6$. -/
def nonSdpConstraintCount (NU NW Nt : ℕ) : ℕ := NU + 4 * Nt * NW + Nt * NU + 3 * Nt + 6
theorem nonSdpConstraintCount_def (NU NW Nt : ℕ) :
    nonSdpConstraintCount NU NW Nt = NU + 4 * Nt * NW + Nt * NU + 3 * Nt + 6 := rfl
/-- Positivity of `nonSdpConstraintCount` for all problem dimensions. -/
theorem nonSdpConstraintCount_pos (NU NW Nt : ℕ) : 0 < nonSdpConstraintCount NU NW Nt := by
  rw [nonSdpConstraintCount_def]; omega
/-- Number of $3 \times 3$ positive-semidefinite cone constraints in each SCA subproblem. -/
def sdpConeCount (NW Nt : ℕ) : ℕ := Nt * NW
theorem sdpConeCount_def (NW Nt : ℕ) : sdpConeCount NW Nt = Nt * NW := rfl
/-- Decomposition of $A_t$ for $N_t \ge 1$ into user-rate, per-slot per-warden, user-distance,
peak-power, consecutive-slot velocity, and endpoint coordinate constraints. -/
theorem nonSdpConstraintCount_decomposition (NU NW : ℕ) {Nt : ℕ} (hNt : 1 ≤ Nt) :
    nonSdpConstraintCount NU NW Nt =
      NU + 4 * (Nt * NW) + Nt * NU + Nt + (Nt - 1) + (Nt - 1) + 8 := by
  rw [nonSdpConstraintCount_def, show 4 * Nt * NW = 4 * (Nt * NW) by ring]; omega

/-- Per-iteration IPM complexity bound for solving an $\hat{\varepsilon}$-optimal SDP subproblem. -/
def ipmIterationCost (NU NW Nt : ℕ) (epsHat : ℝ) : ℝ :=
  Real.sqrt (3 * (Nt : ℝ) * (NW : ℝ) + (nonSdpConstraintCount NU NW Nt : ℝ)) *
    (27 * (Nt : ℝ) * (NW : ℝ) +
      9 * (nonSdpConstraintCount NU NW Nt : ℝ) * (Nt : ℝ) * (NW : ℝ) +
      (nonSdpConstraintCount NU NW Nt : ℝ) ^ 2) * Real.log (1 / epsHat)
theorem ipmIterationCost_def (NU NW Nt : ℕ) (epsHat : ℝ) :
    ipmIterationCost NU NW Nt epsHat =
      Real.sqrt (3 * (Nt : ℝ) * (NW : ℝ) + (nonSdpConstraintCount NU NW Nt : ℝ)) *
        (27 * (Nt : ℝ) * (NW : ℝ) +
          9 * (nonSdpConstraintCount NU NW Nt : ℝ) * (Nt : ℝ) * (NW : ℝ) +
          (nonSdpConstraintCount NU NW Nt : ℝ) ^ 2) * Real.log (1 / epsHat) := rfl
/-- Total computational complexity bound across $N_{\mathrm{num}}$ outer SCA iterations. -/
def algorithm1Complexity (Nnum NU NW Nt : ℕ) (epsHat : ℝ) : ℝ :=
  (Nnum : ℝ) * ipmIterationCost NU NW Nt epsHat
theorem algorithm1Complexity_def (Nnum NU NW Nt : ℕ) (epsHat : ℝ) :
    algorithm1Complexity Nnum NU NW Nt epsHat = (Nnum : ℝ) * ipmIterationCost NU NW Nt epsHat := rfl

private lemma log_one_div_pos {epsHat : ℝ} (heps0 : 0 < epsHat) (heps1 : epsHat < 1) :
    0 < Real.log (1 / epsHat) := Real.log_pos ((one_lt_div heps0).mpr heps1)

/-- Strict positivity of `ipmIterationCost` for $\hat{\varepsilon} \in (0, 1)$. -/
theorem ipmIterationCost_pos (NU NW Nt : ℕ) {epsHat : ℝ} (heps0 : 0 < epsHat)
    (heps1 : epsHat < 1) : 0 < ipmIterationCost NU NW Nt epsHat := by
  rw [ipmIterationCost_def]
  have hA : (0 : ℝ) < (nonSdpConstraintCount NU NW Nt : ℝ) :=
    Nat.cast_pos.mpr (nonSdpConstraintCount_pos NU NW Nt)
  have hlog := log_one_div_pos heps0 heps1; positivity
/-- Strict positivity of `algorithm1Complexity` for $N_{\mathrm{num}} \ge 1$ and
$\hat{\varepsilon} \in (0, 1)$. -/
theorem algorithm1Complexity_pos {Nnum : ℕ} (hNnum : 1 ≤ Nnum) (NU NW Nt : ℕ)
    {epsHat : ℝ} (heps0 : 0 < epsHat) (heps1 : epsHat < 1) :
    0 < algorithm1Complexity Nnum NU NW Nt epsHat := by
  rw [algorithm1Complexity_def]
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (ipmIterationCost_pos NU NW Nt heps0 heps1)

private lemma ipmIterationCost_lt_of_le_of_lt {NU₁ NW₁ Nt₁ NU₂ NW₂ Nt₂ : ℕ}
    {epsHat : ℝ} (heps0 : 0 < epsHat) (heps1 : epsHat < 1)
    (hprod : (Nt₁ : ℝ) * (NW₁ : ℝ) ≤ (Nt₂ : ℝ) * (NW₂ : ℝ))
    (hA : nonSdpConstraintCount NU₁ NW₁ Nt₁ < nonSdpConstraintCount NU₂ NW₂ Nt₂) :
    ipmIterationCost NU₁ NW₁ Nt₁ epsHat < ipmIterationCost NU₂ NW₂ Nt₂ epsHat := by
  rw [ipmIterationCost_def, ipmIterationCost_def]
  have hassoc : ∀ x y z : ℝ, Real.sqrt (3 * x * y + z) * (27 * x * y + 9 * z * x * y + z ^ 2) =
      Real.sqrt (3 * (x * y) + z) * (27 * (x * y) + 9 * z * (x * y) + z ^ 2) := fun _ _ _ ↦ by
    ring_nf
  rw [hassoc, hassoc]
  set p₁ : ℝ := (Nt₁ : ℝ) * (NW₁ : ℝ); set p₂ : ℝ := (Nt₂ : ℝ) * (NW₂ : ℝ)
  set A₁ : ℝ := (nonSdpConstraintCount NU₁ NW₁ Nt₁ : ℝ)
  set A₂ : ℝ := (nonSdpConstraintCount NU₂ NW₂ Nt₂ : ℝ)
  have hp₁ : 0 ≤ p₁ := by positivity
  have hA₁ : 0 < A₁ := Nat.cast_pos.mpr (nonSdpConstraintCount_pos NU₁ NW₁ Nt₁)
  have hAlt : A₁ < A₂ := Nat.cast_lt.mpr hA
  have hrad₁ : 0 < 3 * p₁ + A₁ := by linarith
  have hpoly₁ : 0 < 27 * p₁ + 9 * A₁ * p₁ + A₁ ^ 2 := by positivity
  exact mul_lt_mul_of_pos_right (mul_lt_mul'' (Real.sqrt_lt_sqrt hrad₁.le (by linarith))
    (by nlinarith) (Real.sqrt_pos.mpr hrad₁).le hpoly₁.le) (log_one_div_pos heps0 heps1)

/-- Strict monotonicity of `ipmIterationCost` in the number of legitimate users $N_U$. -/
theorem ipmIterationCost_strictMono_NU (NW Nt : ℕ) {epsHat : ℝ} (heps0 : 0 < epsHat)
    (heps1 : epsHat < 1) {NU₁ NU₂ : ℕ} (hNU : NU₁ < NU₂) :
    ipmIterationCost NU₁ NW Nt epsHat < ipmIterationCost NU₂ NW Nt epsHat := by
  refine ipmIterationCost_lt_of_le_of_lt heps0 heps1 le_rfl ?_
  rw [nonSdpConstraintCount_def, nonSdpConstraintCount_def]
  have hmul : Nt * NU₁ ≤ Nt * NU₂ := Nat.mul_le_mul_left Nt hNU.le; omega
/-- Strict monotonicity of `ipmIterationCost` in the number of wardens $N_W$ when $N_t \ge 1$. -/
theorem ipmIterationCost_strictMono_NW (NU : ℕ) {Nt : ℕ} (hNt : 1 ≤ Nt) {epsHat : ℝ}
    (heps0 : 0 < epsHat) (heps1 : epsHat < 1) {NW₁ NW₂ : ℕ} (hNW : NW₁ < NW₂) :
    ipmIterationCost NU NW₁ Nt epsHat < ipmIterationCost NU NW₂ Nt epsHat := by
  refine ipmIterationCost_lt_of_le_of_lt heps0 heps1
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNW.le) (Nat.cast_nonneg Nt)) ?_
  rw [nonSdpConstraintCount_def, nonSdpConstraintCount_def]
  have hmul : 4 * Nt * NW₁ < 4 * Nt * NW₂ := by
    rw [show 4 * Nt * NW₁ = (4 * Nt) * NW₁ by ring, show 4 * Nt * NW₂ = (4 * Nt) * NW₂ by ring]
    exact Nat.mul_lt_mul_of_pos_left hNW (by omega)
  omega
/-- Strict monotonicity of `ipmIterationCost` in the number of flight time slots $N_t$. -/
theorem ipmIterationCost_strictMono_Nt (NU NW : ℕ) {epsHat : ℝ} (heps0 : 0 < epsHat)
    (heps1 : epsHat < 1) {Nt₁ Nt₂ : ℕ} (hNt : Nt₁ < Nt₂) :
    ipmIterationCost NU NW Nt₁ epsHat < ipmIterationCost NU NW Nt₂ epsHat := by
  refine ipmIterationCost_lt_of_le_of_lt heps0 heps1
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNt.le) (Nat.cast_nonneg NW)) ?_
  rw [nonSdpConstraintCount_def, nonSdpConstraintCount_def]
  have h1 : 4 * Nt₁ * NW ≤ 4 * Nt₂ * NW := by
    rw [show 4 * Nt₁ * NW = (4 * NW) * Nt₁ by ring, show 4 * Nt₂ * NW = (4 * NW) * Nt₂ by ring]
    exact Nat.mul_le_mul_left (4 * NW) hNt.le
  have h2 : Nt₁ * NU ≤ Nt₂ * NU := Nat.mul_le_mul_right NU hNt.le; omega
/-- Strict antitone growth of `ipmIterationCost` as tolerance $\hat{\varepsilon} > 0$ decreases. -/
theorem ipmIterationCost_strictAnti_epsHat (NU NW Nt : ℕ) {eps₁ eps₂ : ℝ}
    (heps₁ : 0 < eps₁) (hlt : eps₁ < eps₂) :
    ipmIterationCost NU NW Nt eps₂ < ipmIterationCost NU NW Nt eps₁ := by
  rw [ipmIterationCost_def, ipmIterationCost_def]
  have hA : (0 : ℝ) < (nonSdpConstraintCount NU NW Nt : ℝ) :=
    Nat.cast_pos.mpr (nonSdpConstraintCount_pos NU NW Nt)
  have hpre : 0 < Real.sqrt (3 * (Nt : ℝ) * (NW : ℝ) + (nonSdpConstraintCount NU NW Nt : ℝ)) *
      (27 * (Nt : ℝ) * (NW : ℝ) +
        9 * (nonSdpConstraintCount NU NW Nt : ℝ) * (Nt : ℝ) * (NW : ℝ) +
        (nonSdpConstraintCount NU NW Nt : ℝ) ^ 2) := by positivity
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (one_div_pos.mpr (heps₁.trans hlt)) (one_div_lt_one_div_of_lt heps₁ hlt))
    hpre

/-- Polynomial upper bound
$\mathcal{O}(N_{\mathrm{num}}(N_t(N_W+N_U))^{5/2}\ln(1/\hat{\varepsilon}))$ on
`algorithm1Complexity` for $N_U \ge 1$, $N_W \ge 1$, $N_t \ge 2$, and
$\hat{\varepsilon} \in (0, 1)$. -/
theorem algorithm1Complexity_le_poly (Nnum : ℕ) {NU NW Nt : ℕ}
    (hNU : 1 ≤ NU) (hNW : 1 ≤ NW) (hNt : 2 ≤ Nt)
    {epsHat : ℝ} (heps0 : 0 < epsHat) (heps1 : epsHat < 1) :
    algorithm1Complexity Nnum NU NW Nt epsHat ≤
      868 * (Nnum : ℝ) * ((Nt : ℝ) * ((NW : ℝ) + (NU : ℝ))) ^ (5 / 2 : ℝ) *
        Real.log (1 / epsHat) := by
  rw [algorithm1Complexity_def, ipmIterationCost_def]
  have hu : (1 : ℝ) ≤ (NU : ℝ) := Nat.one_le_cast.mpr hNU
  have hw : (1 : ℝ) ≤ (NW : ℝ) := Nat.one_le_cast.mpr hNW
  have ht : (2 : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast hNt
  set u : ℝ := (NU : ℝ); set w : ℝ := (NW : ℝ); set t : ℝ := (Nt : ℝ)
  set X : ℝ := t * (w + u); set A : ℝ := (nonSdpConstraintCount NU NW Nt : ℝ)
  have hX4 : 4 ≤ X := by dsimp only [X]; nlinarith
  have hXpos : 0 < X := by linarith
  have htw : t * w ≤ X := by dsimp only [X]; nlinarith
  have hA_eq : A = u + 4 * t * w + t * u + 3 * t + 6 := by
    dsimp only [A, u, w, t]; rw [nonSdpConstraintCount_def]; push_cast; ring
  have hA_le : A ≤ 10 * X := by
    rw [hA_eq]; have huX : u ≤ X := by dsimp only [X]; nlinarith
    have htuX : t * u ≤ X := by dsimp only [X]; nlinarith
    have h3tX : 3 * t ≤ 2 * X := by dsimp only [X]; nlinarith
    nlinarith
  have hsqrt_le : Real.sqrt (3 * t * w + A) ≤ 4 * X ^ (1 / 2 : ℝ) := by
    calc Real.sqrt (3 * t * w + A) ≤ Real.sqrt (16 * X) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (4 ^ 2 * X) := by norm_num
      _ = 4 * Real.sqrt X := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      _ = 4 * X ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hpoly_le : 27 * t * w + 9 * A * t * w + A ^ 2 ≤ 217 * X ^ 2 := by
    have hX_sq : X ≤ X ^ 2 := by nlinarith
    have hA_sq : A ^ 2 ≤ (10 * X) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le 2
    have hAtw : A * (t * w) ≤ (10 * X) * X := mul_le_mul hA_le htw (by positivity) (by positivity)
    nlinarith
  have hcore :
      Real.sqrt (3 * t * w + A) * (27 * t * w + 9 * A * t * w + A ^ 2) ≤ 868 * X ^ (5 / 2 : ℝ) := by
    have hrpow : X ^ (1 / 2 : ℝ) * X ^ 2 = X ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast X 2, ← Real.rpow_add hXpos]; norm_num
    calc Real.sqrt (3 * t * w + A) * (27 * t * w + 9 * A * t * w + A ^ 2)
        ≤ (4 * X ^ (1 / 2 : ℝ)) * (217 * X ^ 2) :=
          mul_le_mul hsqrt_le hpoly_le (by positivity) (by positivity)
      _ = 868 * (X ^ (1 / 2 : ℝ) * X ^ 2) := by ring
      _ = 868 * X ^ (5 / 2 : ℝ) := by rw [hrpow]
  have hlog : 0 ≤ Real.log (1 / epsHat) := (log_one_div_pos heps0 heps1).le
  calc (Nnum : ℝ) * (Real.sqrt (3 * t * w + A) * (27 * t * w + 9 * A * t * w + A ^ 2) *
          Real.log (1 / epsHat))
      = (Nnum : ℝ) * (Real.sqrt (3 * t * w + A) * (27 * t * w + 9 * A * t * w + A ^ 2)) *
          Real.log (1 / epsHat) := by ring
    _ ≤ (Nnum : ℝ) * (868 * X ^ (5 / 2 : ℝ)) * Real.log (1 / epsHat) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg _)) hlog
    _ = 868 * (Nnum : ℝ) * X ^ (5 / 2 : ℝ) * Real.log (1 / epsHat) := by ring

/-! ### 2. Benchmark Schemes and Optimality Dominance -/

/-- Benchmark 1 feasible set: source UAV $S$ follows a fixed trajectory `qSFixed`. -/
def FeasibleBenchmark1 (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ) (gammaMax : ℝ)
    (qSFixed : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) (plan : UavControlPlan p) : Prop :=
  FeasibleThresholdP1 p sinr gammaMax plan ∧ plan.qS = qSFixed
theorem feasibleBenchmark1_def (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ) (gammaMax : ℝ)
    (qSFixed : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) (plan : UavControlPlan p) :
    FeasibleBenchmark1 p sinr gammaMax qSFixed plan ↔
      FeasibleThresholdP1 p sinr gammaMax plan ∧ plan.qS = qSFixed := Iff.rfl

/-- Benchmark 2 feasible set: jammer UAV $J$ follows a fixed trajectory `qJFixed`. -/
def FeasibleBenchmark2 (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ) (gammaMax : ℝ)
    (qJFixed : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) (plan : UavControlPlan p) : Prop :=
  FeasibleThresholdP1 p sinr gammaMax plan ∧ plan.qJ = qJFixed
theorem feasibleBenchmark2_def (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ) (gammaMax : ℝ)
    (qJFixed : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) (plan : UavControlPlan p) :
    FeasibleBenchmark2 p sinr gammaMax qJFixed plan ↔
      FeasibleThresholdP1 p sinr gammaMax plan ∧ plan.qJ = qJFixed := Iff.rfl

/-- Endpoint-constrained Benchmark 3 feasible set: jammer UAV $J$ hovers at a constant position
while satisfying the standing endpoint constraints of `FeasibleThresholdP1`. -/
def FeasibleBenchmark3Fixed (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (gammaMax : ℝ) (plan : UavControlPlan p) : Prop :=
  FeasibleThresholdP1 p sinr gammaMax plan ∧
    ∃ qHover : EuclideanSpace ℝ (Fin 2), ∀ n, plan.qJ n = qHover
theorem feasibleBenchmark3Fixed_def (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (gammaMax : ℝ) (plan : UavControlPlan p) :
    FeasibleBenchmark3Fixed p sinr gammaMax plan ↔
      FeasibleThresholdP1 p sinr gammaMax plan ∧
        ∃ qHover : EuclideanSpace ℝ (Fin 2), ∀ n, plan.qJ n = qHover := Iff.rfl

/-- Free-hovering Benchmark 3 feasible set: jammer UAV $J$ hovers at any fixed horizontal
position without take-off/landing endpoint constraints. -/
def FeasibleBenchmark3FreeHover (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (gammaMax : ℝ) (plan : UavControlPlan p) : Prop :=
  (∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ p.Pmax) ∧
  (∀ hNt : 0 < p.Nt, plan.qS ⟨0, hNt⟩ = p.qSI ∧
    plan.qS ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qSF) ∧
  (∀ (n : ℕ) (hn : n + 1 < p.Nt),
    ‖plan.qS ⟨n + 1, hn⟩ - plan.qS ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VSmax * deltaT p) ∧
  (∃ qHover : EuclideanSpace ℝ (Fin 2), ∀ n, plan.qJ n = qHover) ∧
  (∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
    qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) → sinr plan qW n ≤ gammaMax)
theorem feasibleBenchmark3FreeHover_def (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (gammaMax : ℝ) (plan : UavControlPlan p) :
    FeasibleBenchmark3FreeHover p sinr gammaMax plan ↔
      (∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ p.Pmax) ∧
      (∀ hNt : 0 < p.Nt, plan.qS ⟨0, hNt⟩ = p.qSI ∧
        plan.qS ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qSF) ∧
      (∀ (n : ℕ) (hn : n + 1 < p.Nt),
        ‖plan.qS ⟨n + 1, hn⟩ - plan.qS ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VSmax * deltaT p) ∧
      (∃ qHover : EuclideanSpace ℝ (Fin 2), ∀ n, plan.qJ n = qHover) ∧
      (∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
        qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) → sinr plan qW n ≤ gammaMax) := Iff.rfl

/-- When the jammer take-off and landing coordinates equal `qHover`, any
`FeasibleBenchmark3FreeHover` plan satisfies `FeasibleThresholdP1`. -/
theorem feasibleBenchmark3FreeHover_imp_feasibleThresholdP1_of_eq_endpoints
    {p : AerialCovertParams} (hp : p.Admissible)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    {gammaMax : ℝ} {qHover : EuclideanSpace ℝ (Fin 2)} {plan : UavControlPlan p}
    (hFree : FeasibleBenchmark3FreeHover p sinr gammaMax plan)
    (hHover : ∀ n, plan.qJ n = qHover) (hEnd : p.qJI = qHover ∧ p.qJF = qHover) :
    FeasibleThresholdP1 p sinr gammaMax plan := by
  rw [feasibleBenchmark3FreeHover_def] at hFree
  rw [feasibleThresholdP1_def, trajectoryAndPowerValid_def]
  rcases hFree with ⟨hPS, hSEnd, hSVel, _, hCov⟩
  refine ⟨⟨hPS, hSEnd, fun hNt ↦ ⟨(hHover _).trans hEnd.1.symm, (hHover _).trans hEnd.2.symm⟩,
    hSVel, fun n hn ↦ ?_⟩, hCov⟩
  rw [hHover, hHover, sub_self, norm_zero]; exact mul_nonneg hp.vjmax_nonneg (deltaT_pos hp).le

/-- Feasible set inclusion of Benchmark 1 inside `FeasibleThresholdP1`. -/
theorem feasibleBenchmark1_subset (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (gammaMax : ℝ) (qSFixed : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    {plan | FeasibleBenchmark1 p sinr gammaMax qSFixed plan} ⊆
      {plan | FeasibleThresholdP1 p sinr gammaMax plan} := fun _ h ↦ h.1
/-- Feasible set inclusion of Benchmark 2 inside `FeasibleThresholdP1`. -/
theorem feasibleBenchmark2_subset (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (gammaMax : ℝ) (qJFixed : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    {plan | FeasibleBenchmark2 p sinr gammaMax qJFixed plan} ⊆
      {plan | FeasibleThresholdP1 p sinr gammaMax plan} := fun _ h ↦ h.1
/-- Feasible set inclusion of endpoint-constrained Benchmark 3 inside `FeasibleThresholdP1`. -/
theorem feasibleBenchmark3Fixed_subset (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ) (gammaMax : ℝ) :
    {plan | FeasibleBenchmark3Fixed p sinr gammaMax plan} ⊆
      {plan | FeasibleThresholdP1 p sinr gammaMax plan} := fun _ h ↦ h.1
/-- Feasible set inclusion of endpoint-constrained Benchmark 3 inside free-hovering Benchmark 3. -/
theorem feasibleBenchmark3Fixed_subset_freeHover (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ) (gammaMax : ℝ) :
    {plan | FeasibleBenchmark3Fixed p sinr gammaMax plan} ⊆
      {plan | FeasibleBenchmark3FreeHover p sinr gammaMax plan} := by
  intro plan h; change FeasibleBenchmark3Fixed p sinr gammaMax plan at h
  change FeasibleBenchmark3FreeHover p sinr gammaMax plan
  rw [feasibleBenchmark3Fixed_def, feasibleThresholdP1_def, trajectoryAndPowerValid_def] at h
  rw [feasibleBenchmark3FreeHover_def]
  exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.2.1, h.2, h.1.2⟩

/-- Non-emptiness of Benchmark 1 on the zero-power straight-line plan. -/
theorem feasibleBenchmark1_straightLinePlan_zeroPower {p : AerialCovertParams} (hp : p.Admissible)
    (hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p)
    (hDistJ : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    (hZero : ∀ qW n, sinr (straightLinePlan p (fun _ ↦ 0)) qW n ≤ 0)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    FeasibleBenchmark1 p sinr gammaMax (straightLinePlan p (fun _ ↦ 0)).qS
      (straightLinePlan p (fun _ ↦ 0)) :=
  ⟨feasibleThresholdP1_straightLinePlan_zeroPower hp hDistS hDistJ hZero hGamma, rfl⟩
/-- Non-emptiness of Benchmark 2 on the zero-power straight-line plan. -/
theorem feasibleBenchmark2_straightLinePlan_zeroPower {p : AerialCovertParams} (hp : p.Admissible)
    (hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p)
    (hDistJ : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    (hZero : ∀ qW n, sinr (straightLinePlan p (fun _ ↦ 0)) qW n ≤ 0)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    FeasibleBenchmark2 p sinr gammaMax (straightLinePlan p (fun _ ↦ 0)).qJ
      (straightLinePlan p (fun _ ↦ 0)) :=
  ⟨feasibleThresholdP1_straightLinePlan_zeroPower hp hDistS hDistJ hZero hGamma, rfl⟩
/-- Non-emptiness of endpoint-constrained Benchmark 3 when jammer endpoints coincide. -/
theorem feasibleBenchmark3Fixed_straightLinePlan_zeroPower {p : AerialCovertParams}
    (hp : p.Admissible)
    (hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p) (hJEq : p.qJI = p.qJF)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    (hZero : ∀ qW n, sinr (straightLinePlan p (fun _ ↦ 0)) qW n ≤ 0)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    FeasibleBenchmark3Fixed p sinr gammaMax (straightLinePlan p (fun _ ↦ 0)) := by
  have hDistJ : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p := by
    rw [hJEq, sub_self, norm_zero]
    have h2 : (2 : ℝ) ≤ (p.Nt : ℝ) := by exact_mod_cast hp.two_le_nt
    exact mul_nonneg (mul_nonneg (by linarith) hp.vjmax_nonneg) (deltaT_pos hp).le
  refine ⟨feasibleThresholdP1_straightLinePlan_zeroPower hp hDistS hDistJ hZero hGamma,
    p.qJI, fun n ↦ ?_⟩
  rw [straightLinePlan_qJ, hJEq, sub_self, smul_zero, add_zero]

/-- Physical upper bound on per-slot covert communication rate. -/
theorem slotCovertRate_le_maxRate {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} {n : Fin p.Nt} (hPS0 : 0 ≤ plan.PS n)
    (hPSmax : plan.PS n ≤ p.Pmax) (k : Fin p.NU) :
    slotCovertRate p plan k n ≤ Real.logb 2 (1 + (p.Pmax / p.sigmaSq) * (p.rho0 / p.HS ^ 2)) := by
  rw [slotCovertRate_def, userSnr_def, hSU_sq hp]
  have hch := losChannelPower_le_div_sq hp.rho0_pos.le hp.hs_pos.ne' (plan.qS n) (p.qU k)
  have hch0 := (losChannelPower_pos hp.rho0_pos hp.hs_pos.ne' (plan.qS n) (p.qU k)).le
  have hdiv : plan.PS n / p.sigmaSq ≤ p.Pmax / p.sigmaSq :=
    div_le_div_of_nonneg_right hPSmax hp.sigmaSq_pos.le
  have hsnr0 : 0 ≤ (plan.PS n / p.sigmaSq) * losChannelPower p.rho0 p.HS (plan.qS n) (p.qU k) :=
    mul_nonneg (div_nonneg hPS0 hp.sigmaSq_pos.le) hch0
  have hsnr : (plan.PS n / p.sigmaSq) * losChannelPower p.rho0 p.HS (plan.qS n) (p.qU k) ≤
      (p.Pmax / p.sigmaSq) * (p.rho0 / p.HS ^ 2) :=
    mul_le_mul hdiv hch hch0 (div_nonneg hp.pmax_pos.le hp.sigmaSq_pos.le)
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)

/-- Physical upper bound on user time-averaged covert communication rate. -/
theorem avgCovertRate_le_maxRate {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} (hPS : ∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ p.Pmax) (k : Fin p.NU) :
    avgCovertRate p plan k ≤ Real.logb 2 (1 + (p.Pmax / p.sigmaSq) * (p.rho0 / p.HS ^ 2)) := by
  rw [avgCovertRate_def]
  set M : ℝ := Real.logb 2 (1 + (p.Pmax / p.sigmaSq) * (p.rho0 / p.HS ^ 2))
  have hsum : ∑ n : Fin p.Nt, slotCovertRate p plan k n ≤ (p.Nt : ℝ) * M := by
    calc ∑ n : Fin p.Nt, slotCovertRate p plan k n ≤ ∑ _ : Fin p.Nt, M :=
          Finset.sum_le_sum fun n _ ↦ slotCovertRate_le_maxRate hp (hPS n).1 (hPS n).2 k
      _ = (p.Nt : ℝ) * M := by simp
  have hNt_pos : (0 : ℝ) < (p.Nt : ℝ) := Nat.cast_pos.mpr hp.nt_pos
  calc (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt, slotCovertRate p plan k n
      ≤ (1 / (p.Nt : ℝ)) * ((p.Nt : ℝ) * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M := by field_simp [hNt_pos.ne']

/-- Physical upper bound on the minimum user average covert communication rate. -/
theorem minAvgCovertRate_le_maxRate {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} (hPS : ∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ p.Pmax) :
    minAvgCovertRate p hp.nu_pos plan ≤
      Real.logb 2 (1 + (p.Pmax / p.sigmaSq) * (p.rho0 / p.HS ^ 2)) :=
  (minAvgCovertRate_le p hp.nu_pos plan ⟨0, hp.nu_pos⟩).trans
    (avgCovertRate_le_maxRate hp hPS ⟨0, hp.nu_pos⟩)

/-- Boundedness above of achievable minimum average covert rate on peak-power-bounded plans. -/
theorem bddAbove_image_minAvgCovertRate_of_power_bound {p : AerialCovertParams}
    (hp : p.Admissible) {S : Set (UavControlPlan p)}
    (hS : ∀ plan ∈ S, ∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ p.Pmax) :
    BddAbove (minAvgCovertRate p hp.nu_pos '' S) :=
  ⟨Real.logb 2 (1 + (p.Pmax / p.sigmaSq) * (p.rho0 / p.HS ^ 2)),
    by rintro r ⟨plan, hplan, rfl⟩; exact minAvgCovertRate_le_maxRate hp (hS plan hplan)⟩
/-- Boundedness above of achievable minimum average covert rate over `FeasibleThresholdP1`. -/
theorem bddAbove_feasibleThresholdP1 {p : AerialCovertParams} (hp : p.Admissible)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ) (gammaMax : ℝ) :
    BddAbove (minAvgCovertRate p hp.nu_pos '' {plan | FeasibleThresholdP1 p sinr gammaMax plan}) :=
  bddAbove_image_minAvgCovertRate_of_power_bound hp fun _ h ↦ h.1.1

private lemma sSup_minAvgCovertRate_le_of_subset {p : AerialCovertParams} (hp : p.Admissible)
    {S₁ S₂ : Set (UavControlPlan p)} (hNE : S₁.Nonempty) (hSub : S₁ ⊆ S₂)
    (hS₂ : ∀ plan ∈ S₂, ∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ p.Pmax) :
    sSup (minAvgCovertRate p hp.nu_pos '' S₁) ≤ sSup (minAvgCovertRate p hp.nu_pos '' S₂) :=
  csSup_le_csSup (bddAbove_image_minAvgCovertRate_of_power_bound hp hS₂)
    (hNE.image _) (Set.image_mono hSub)

/-- Any feasible plan achieves at most the supremum objective value of `FeasibleThresholdP1`. -/
theorem minAvgCovertRate_le_sSup_feasibleThresholdP1 {p : AerialCovertParams} (hp : p.Admissible)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    {gammaMax : ℝ} {plan : UavControlPlan p} (hPlan : FeasibleThresholdP1 p sinr gammaMax plan) :
    minAvgCovertRate p hp.nu_pos plan ≤
      sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleThresholdP1 p sinr gammaMax pl}) :=
  le_csSup (bddAbove_feasibleThresholdP1 hp sinr gammaMax) ⟨plan, hPlan, rfl⟩
/-- Objective dominance of the jointly optimized scheme over any nonempty sub-feasible benchmark. -/
theorem sSup_benchmark_le_sSup_proposed {p : AerialCovertParams} (hp : p.Admissible)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    {gammaMax : ℝ} {B : Set (UavControlPlan p)} (hB_ne : B.Nonempty)
    (hB_sub : B ⊆ {pl | FeasibleThresholdP1 p sinr gammaMax pl}) :
    sSup (minAvgCovertRate p hp.nu_pos '' B) ≤
      sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleThresholdP1 p sinr gammaMax pl}) :=
  sSup_minAvgCovertRate_le_of_subset hp hB_ne hB_sub fun _ h ↦ h.1.1
/-- Objective dominance of the proposed scheme over Benchmark 1 when Benchmark 1 is nonempty. -/
theorem sSup_benchmark1_le_sSup_proposed {p : AerialCovertParams} (hp : p.Admissible)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    {gammaMax : ℝ} {qSFixed : Fin p.Nt → EuclideanSpace ℝ (Fin 2)}
    (hNE : {pl | FeasibleBenchmark1 p sinr gammaMax qSFixed pl}.Nonempty) :
    sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleBenchmark1 p sinr gammaMax qSFixed pl}) ≤
      sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleThresholdP1 p sinr gammaMax pl}) :=
  sSup_benchmark_le_sSup_proposed hp hNE (feasibleBenchmark1_subset p sinr gammaMax qSFixed)
/-- Objective dominance of the proposed scheme over Benchmark 2 when Benchmark 2 is nonempty. -/
theorem sSup_benchmark2_le_sSup_proposed {p : AerialCovertParams} (hp : p.Admissible)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    {gammaMax : ℝ} {qJFixed : Fin p.Nt → EuclideanSpace ℝ (Fin 2)}
    (hNE : {pl | FeasibleBenchmark2 p sinr gammaMax qJFixed pl}.Nonempty) :
    sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleBenchmark2 p sinr gammaMax qJFixed pl}) ≤
      sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleThresholdP1 p sinr gammaMax pl}) :=
  sSup_benchmark_le_sSup_proposed hp hNE (feasibleBenchmark2_subset p sinr gammaMax qJFixed)
/-- Objective dominance of the proposed scheme over endpoint-constrained Benchmark 3. -/
theorem sSup_benchmark3Fixed_le_sSup_proposed {p : AerialCovertParams} (hp : p.Admissible)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ} {gammaMax : ℝ}
    (hNE : {pl | FeasibleBenchmark3Fixed p sinr gammaMax pl}.Nonempty) :
    sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleBenchmark3Fixed p sinr gammaMax pl}) ≤
      sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleThresholdP1 p sinr gammaMax pl}) :=
  sSup_benchmark_le_sSup_proposed hp hNE (feasibleBenchmark3Fixed_subset p sinr gammaMax)

/-- Concrete non-vacuity of Benchmarks 1, 2, and 3 on the Table I Scenario 1 parameters for
both single- and multi-antenna warden SINRs. -/
theorem exists_feasibleBenchmarks_table1Scenario1 {K : ℕ} (hK : 1 ≤ K)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    let p := table1Scenario1Params K (euclideanTwo_vec2 300 50) (euclideanTwo_vec2 300 50)
    (∃ qSFixed plan, FeasibleBenchmark1 p (singleAntennaWardenSinr p) gammaMax qSFixed plan) ∧
    (∃ qJFixed plan, FeasibleBenchmark2 p (singleAntennaWardenSinr p) gammaMax qJFixed plan) ∧
    (∃ plan, FeasibleBenchmark3Fixed p (singleAntennaWardenSinr p) gammaMax plan) ∧
    (∃ plan, FeasibleBenchmark3Fixed p (multiAntennaWardenSinr p) gammaMax plan) := by
  intro p
  have hp : p.Admissible := table1Scenario1Params_admissible hK _ _
  have hNt : p.Nt = 50 := rfl; have hT0 : p.T0 = 100 := rfl
  have hVS : p.VSmax = 20 := rfl; have hVJ : p.VJmax = 10 := rfl
  have hqSI : p.qSI = euclideanTwo_vec2 (-100) 100 := rfl
  have hqSF : p.qSF = euclideanTwo_vec2 700 100 := rfl
  have hdt : deltaT p = 100 / 50 := by rw [deltaT_def, hT0, hNt]; norm_num
  have hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p := by
    have hsq : ‖p.qSF - p.qSI‖ ^ 2 ≤ (((p.Nt : ℝ) - 1) * p.VSmax * deltaT p) ^ 2 := by
      rw [norm_sq_euclideanTwo_sub, hqSF, hqSI, hNt, hVS, hdt]; norm_num
    have hrhs : 0 ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p := by
      rw [hNt, hVS, hdt]; norm_num
    nlinarith [norm_nonneg (p.qSF - p.qSI)]
  have hDistJ : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p := by
    have h0 : p.qJI = p.qJF := rfl
    rw [h0, sub_self, norm_zero, hNt, hVJ, hdt]; norm_num
  have hZeroS : ∀ qW n, singleAntennaWardenSinr p (straightLinePlan p (fun _ ↦ 0)) qW n ≤ 0 :=
    fun qW n ↦ by simp [singleAntennaWardenSinr_def]
  have hZeroM : ∀ qW n, multiAntennaWardenSinr p (straightLinePlan p (fun _ ↦ 0)) qW n ≤ 0 :=
    fun qW n ↦ by simp [multiAntennaWardenSinr_def]
  exact ⟨⟨_, _, feasibleBenchmark1_straightLinePlan_zeroPower hp hDistS hDistJ hZeroS hGamma⟩,
    ⟨_, _, feasibleBenchmark2_straightLinePlan_zeroPower hp hDistS hDistJ hZeroS hGamma⟩,
    ⟨_, feasibleBenchmark3Fixed_straightLinePlan_zeroPower hp hDistS rfl hZeroS hGamma⟩,
    ⟨_, feasibleBenchmark3Fixed_straightLinePlan_zeroPower hp hDistS rfl hZeroM hGamma⟩⟩

/-! ### 3. Threshold Ordering and Decoupled Slot Power Caps -/

/-- Exact agreement between the $K = 1$ multi-antenna DEP and the single-antenna DEP with total
variances $\sigma^2 + v_0$ and $\sigma^2 + v_1$. -/
theorem multiAntennaDep_one_eq_singleAntennaDep {I : ℕ} (hI : 1 ≤ I)
    {sigmaSq v0 v1 : ℝ} (hσ : 0 < sigmaSq) (hv0 : 0 ≤ v0) (hv01 : v0 < v1) :
    multiAntennaDep I 1 sigmaSq v0 v1 = singleAntennaDep I (sigmaSq + v0) (sigmaSq + v1) := by
  have hv1 : 0 < v1 := hv0.trans_lt hv01
  have hw0 : 0 < sigmaSq + v0 := by linarith
  have hw1 : 0 < sigmaSq + v1 := by linarith
  have hsub : v1 - v0 ≠ 0 := (sub_pos.mpr hv01).ne'
  rw [multiAntennaDep_eq hI le_rfl hσ hv0 hv01, singleAntennaDep_eq hI hw0 hw1]
  have harg1 : multiAntennaThreshold I 1 sigmaSq v0 v1 / (2 * trueKappa 1 sigmaSq v0 v1 v1) =
      singleAntennaThreshold I (sigmaSq + v0) (sigmaSq + v1) / (sigmaSq + v1) := by
    rw [multiAntennaThreshold_def, trueKappa_def, singleAntennaThreshold_def]
    simp only [Nat.cast_one, one_mul]; field_simp [hw0.ne', hw1.ne', hsub]; ring
  have harg0 : multiAntennaThreshold I 1 sigmaSq v0 v1 / (2 * trueKappa 1 sigmaSq v0 v1 v0) =
      singleAntennaThreshold I (sigmaSq + v0) (sigmaSq + v1) / (sigmaSq + v0) := by
    rw [multiAntennaThreshold_def, trueKappa_def, singleAntennaThreshold_def]
    simp only [Nat.cast_one, one_mul]; field_simp [hw0.ne', hw1.ne', hsub]; ring
  rw [harg1, harg0]

/-- Worst-case transmit power ceiling imposed by single-antenna warden $m$. -/
def singleAntennaSlotPowerCap (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) : ℝ :=
  gammaMax * (p.PJ * (p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) + p.sigmaSq) *
    ((max 0 (‖qS - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2) / p.rho0
theorem singleAntennaSlotPowerCap_def (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    singleAntennaSlotPowerCap p gammaMax qS qJ m =
      gammaMax * (p.PJ * (p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) + p.sigmaSq) *
        ((max 0 (‖qS - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2) / p.rho0 := rfl

/-- Worst-case transmit power ceiling imposed by $K$-antenna warden $m$. -/
def multiAntennaSlotPowerCap (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) : ℝ :=
  gammaMax *
    (p.sigmaSq + (p.K : ℝ) * p.PJ * (p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2))) *
    ((max 0 (‖qS - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2) / ((p.K : ℝ) * p.rho0)
theorem multiAntennaSlotPowerCap_def (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    multiAntennaSlotPowerCap p gammaMax qS qJ m =
      gammaMax *
        (p.sigmaSq +
          (p.K : ℝ) * p.PJ * (p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2))) *
        ((max 0 (‖qS - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2) / ((p.K : ℝ) * p.rho0) := rfl

/-- Maximum admissible source transmit power in a slot under single-antenna covertness. -/
def maxSingleAntennaSlotPower (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.fold min p.Pmax (singleAntennaSlotPowerCap p gammaMax qS qJ) Finset.univ
theorem maxSingleAntennaSlotPower_def (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxSingleAntennaSlotPower p gammaMax qS qJ =
      Finset.fold min p.Pmax (singleAntennaSlotPowerCap p gammaMax qS qJ) Finset.univ := rfl

/-- Maximum admissible source transmit power in a slot under multi-antenna covertness. -/
def maxMultiAntennaSlotPower (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.fold min p.Pmax (multiAntennaSlotPowerCap p gammaMax qS qJ) Finset.univ
theorem maxMultiAntennaSlotPower_def (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxMultiAntennaSlotPower p gammaMax qS qJ =
      Finset.fold min p.Pmax (multiAntennaSlotPowerCap p gammaMax qS qJ) Finset.univ := rfl

private lemma fold_min_le_fold_min {ι : Type*} (s : Finset ι) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    {f₁ f₂ : ι → ℝ} (hf : ∀ x ∈ s, f₁ x ≤ f₂ x) :
    Finset.fold min b₁ f₁ s ≤ Finset.fold min b₂ f₂ s :=
  (Finset.le_fold_min _).mpr ⟨(Finset.fold_min_le _).mpr (Or.inl hb),
    fun x hx ↦ (Finset.fold_min_le _).mpr (Or.inr ⟨x, hx, hf x hx⟩)⟩

/-- Nonnegativity of `singleAntennaSlotPowerCap` for nonnegative `gammaMax`. -/
theorem singleAntennaSlotPowerCap_nonneg {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    0 ≤ singleAntennaSlotPowerCap p gammaMax qS qJ m := by
  rw [singleAntennaSlotPowerCap_def]
  have hrho := hp.rho0_pos.le; have hpj := hp.pj_nonneg; have hsig := hp.sigmaSq_pos.le
  positivity
/-- Nonnegativity of `multiAntennaSlotPowerCap` for nonnegative `gammaMax`. -/
theorem multiAntennaSlotPowerCap_nonneg {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    0 ≤ multiAntennaSlotPowerCap p gammaMax qS qJ m := by
  rw [multiAntennaSlotPowerCap_def]
  have hrho := hp.rho0_pos.le; have hpj := hp.pj_nonneg; have hsig := hp.sigmaSq_pos.le
  positivity
/-- Nonnegativity of `maxSingleAntennaSlotPower` for nonnegative `gammaMax`. -/
theorem maxSingleAntennaSlotPower_nonneg {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ maxSingleAntennaSlotPower p gammaMax qS qJ := by
  rw [maxSingleAntennaSlotPower_def, Finset.le_fold_min]
  exact ⟨hp.pmax_pos.le, fun m _ ↦ singleAntennaSlotPowerCap_nonneg hp hGamma qS qJ m⟩
/-- Peak-power upper bound `maxSingleAntennaSlotPower ≤ p.Pmax`. -/
theorem maxSingleAntennaSlotPower_le_pmax (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) : maxSingleAntennaSlotPower p gammaMax qS qJ ≤ p.Pmax := by
  rw [maxSingleAntennaSlotPower_def, Finset.fold_min_le]; exact Or.inl le_rfl
/-- Per-warden upper bound `maxSingleAntennaSlotPower ≤ singleAntennaSlotPowerCap`. -/
theorem maxSingleAntennaSlotPower_le_cap (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    maxSingleAntennaSlotPower p gammaMax qS qJ ≤ singleAntennaSlotPowerCap p gammaMax qS qJ m := by
  rw [maxSingleAntennaSlotPower_def, Finset.fold_min_le]
  exact Or.inr ⟨m, Finset.mem_univ m, le_rfl⟩
/-- Nonnegativity of `maxMultiAntennaSlotPower` for nonnegative `gammaMax`. -/
theorem maxMultiAntennaSlotPower_nonneg {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ maxMultiAntennaSlotPower p gammaMax qS qJ := by
  rw [maxMultiAntennaSlotPower_def, Finset.le_fold_min]
  exact ⟨hp.pmax_pos.le, fun m _ ↦ multiAntennaSlotPowerCap_nonneg hp hGamma qS qJ m⟩
/-- Peak-power upper bound `maxMultiAntennaSlotPower ≤ p.Pmax`. -/
theorem maxMultiAntennaSlotPower_le_pmax (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) : maxMultiAntennaSlotPower p gammaMax qS qJ ≤ p.Pmax := by
  rw [maxMultiAntennaSlotPower_def, Finset.fold_min_le]; exact Or.inl le_rfl
/-- Per-warden upper bound `maxMultiAntennaSlotPower ≤ multiAntennaSlotPowerCap`. -/
theorem maxMultiAntennaSlotPower_le_cap (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    maxMultiAntennaSlotPower p gammaMax qS qJ ≤ multiAntennaSlotPowerCap p gammaMax qS qJ m := by
  rw [maxMultiAntennaSlotPower_def, Finset.fold_min_le]
  exact Or.inr ⟨m, Finset.mem_univ m, le_rfl⟩

/-- Kinematic boundary-waypoint and slot-velocity constraints on `plan`. -/
def TrajectoryValid (p : AerialCovertParams) (plan : UavControlPlan p) : Prop :=
  (∀ hNt : 0 < p.Nt, plan.qS ⟨0, hNt⟩ = p.qSI ∧
    plan.qS ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qSF) ∧
  (∀ hNt : 0 < p.Nt, plan.qJ ⟨0, hNt⟩ = p.qJI ∧
    plan.qJ ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qJF) ∧
  (∀ (n : ℕ) (hn : n + 1 < p.Nt),
    ‖plan.qS ⟨n + 1, hn⟩ - plan.qS ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VSmax * deltaT p) ∧
  (∀ (n : ℕ) (hn : n + 1 < p.Nt),
    ‖plan.qJ ⟨n + 1, hn⟩ - plan.qJ ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VJmax * deltaT p)
theorem trajectoryValid_def (p : AerialCovertParams) (plan : UavControlPlan p) :
    TrajectoryValid p plan ↔
      (∀ hNt : 0 < p.Nt, plan.qS ⟨0, hNt⟩ = p.qSI ∧
        plan.qS ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qSF) ∧
      (∀ hNt : 0 < p.Nt, plan.qJ ⟨0, hNt⟩ = p.qJI ∧
        plan.qJ ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qJF) ∧
      (∀ (n : ℕ) (hn : n + 1 < p.Nt),
        ‖plan.qS ⟨n + 1, hn⟩ - plan.qS ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VSmax * deltaT p) ∧
      (∀ (n : ℕ) (hn : n + 1 < p.Nt),
        ‖plan.qJ ⟨n + 1, hn⟩ - plan.qJ ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VJmax * deltaT p) := Iff.rfl

private lemma sinr_le_of_cap_mul {ps c rho0 dS denom gammaMax : ℝ}
    (hc : 0 < c) (hrho : 0 < rho0) (hdS : 0 < dS) (hden : 0 < denom)
    (hcap : ps ≤ gammaMax * denom * dS / (c * rho0)) :
    (c * ps * (rho0 / dS)) / denom ≤ gammaMax := by
  have hcap' : ps * (c * rho0) ≤ gammaMax * denom * dS := (le_div_iff₀ (mul_pos hc hrho)).mp hcap
  rw [div_le_iff₀ hden]
  calc c * ps * (rho0 / dS) = (ps * (c * rho0)) / dS := by ring
    _ ≤ (gammaMax * denom * dS) / dS := div_le_div_of_nonneg_right hcap' hdS.le
    _ = gammaMax * denom := by field_simp [hdS.ne']

/-- Sufficient slot-power-cap criterion for single-antenna `FeasibleThresholdP1`. -/
theorem feasibleThresholdP1_singleAntenna_of_le_maxSlotPower {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} {plan : UavControlPlan p}
    (hTraj : TrajectoryValid p plan) (hPS0 : ∀ n, 0 ≤ plan.PS n)
    (hPSCap : ∀ n, plan.PS n ≤ maxSingleAntennaSlotPower p gammaMax (plan.qS n) (plan.qJ n)) :
    FeasibleThresholdP1 p (singleAntennaWardenSinr p) gammaMax plan := by
  rw [feasibleThresholdP1_def, trajectoryAndPowerValid_def]; rw [trajectoryValid_def] at hTraj
  refine ⟨⟨fun n ↦ ⟨hPS0 n, (hPSCap n).trans (maxSingleAntennaSlotPower_le_pmax _ _ _ _)⟩,
    hTraj⟩, fun m n qW hqW ↦ (singleAntennaWardenSinr_le_worstCase hp (hPS0 n) hqW).trans ?_⟩
  have hcap :=
    (hPSCap n).trans (maxSingleAntennaSlotPower_le_cap p gammaMax (plan.qS n) (plan.qJ n) m)
  rw [singleAntennaSlotPowerCap_def] at hcap
  have hdS : 0 < (max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2 := by
    linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg (max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m))]
  have hden : 0 < p.PJ * (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) +
      p.sigmaSq := by
    have hrho := hp.rho0_pos.le; have hpj := hp.pj_nonneg; have hsig := hp.sigmaSq_pos; positivity
  simpa using sinr_le_of_cap_mul zero_lt_one hp.rho0_pos hdS hden (by simpa using hcap)

/-- Sufficient slot-power-cap criterion for multi-antenna `FeasibleThresholdP1`. -/
theorem feasibleThresholdP1_multiAntenna_of_le_maxSlotPower {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} {plan : UavControlPlan p}
    (hTraj : TrajectoryValid p plan) (hPS0 : ∀ n, 0 ≤ plan.PS n)
    (hPSCap : ∀ n, plan.PS n ≤ maxMultiAntennaSlotPower p gammaMax (plan.qS n) (plan.qJ n)) :
    FeasibleThresholdP1 p (multiAntennaWardenSinr p) gammaMax plan := by
  rw [feasibleThresholdP1_def, trajectoryAndPowerValid_def]; rw [trajectoryValid_def] at hTraj
  refine ⟨⟨fun n ↦ ⟨hPS0 n, (hPSCap n).trans (maxMultiAntennaSlotPower_le_pmax _ _ _ _)⟩,
    hTraj⟩, fun m n qW hqW ↦ (multiAntennaWardenSinr_le_worstCase hp (hPS0 n) hqW).trans ?_⟩
  have hcap :=
    (hPSCap n).trans (maxMultiAntennaSlotPower_le_cap p gammaMax (plan.qS n) (plan.qJ n) m)
  rw [multiAntennaSlotPowerCap_def] at hcap
  have hK : (0 : ℝ) < (p.K : ℝ) := Nat.cast_pos.mpr (by have := hp.one_le_k; omega)
  have hdS : 0 < (max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2 := by
    linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg (max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m))]
  have hden : 0 < p.sigmaSq +
      (p.K : ℝ) * p.PJ * (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) := by
    have hrho := hp.rho0_pos.le; have hpj := hp.pj_nonneg; have hsig := hp.sigmaSq_pos; positivity
  exact sinr_le_of_cap_mul hK hp.rho0_pos hdS hden hcap

/-- Transfer of single-antenna slot power caps directly to exact DEP feasibility. -/
theorem feasibleExactDepP1_singleAntenna_of_le_maxSlotPower {p : AerialCovertParams}
    (hp : p.Admissible) (heps0 : 0 < p.eps) (heps1 : p.eps < 1)
    {plan : UavControlPlan p} (hTraj : TrajectoryValid p plan) (hPS0 : ∀ n, 0 ≤ plan.PS n)
    (hPSCap : ∀ n,
      plan.PS n ≤ maxSingleAntennaSlotPower p (gammaMax1 p.I p.eps) (plan.qS n) (plan.qJ n)) :
    FeasibleExactDepP1 p
      (fun pl qW n ↦ singleAntennaDep p.I
        (singleAntennaNoiseVar0 p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)
        (singleAntennaNoiseVar1 (pl.PS n) ((hSW p qW (pl.qS n)) ^ 2)
          p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)) plan := by
  refine feasibleExactDepP1_of_feasibleThresholdP1
    (feasibleThresholdP1_singleAntenna_of_le_maxSlotPower hp hTraj hPS0 hPSCap) ?_
  intro m n qW _ hsinr; rw [singleAntennaWardenSinr_def] at hsinr
  have hnoise : 0 < p.PJ * (hJW p qW (plan.qJ n)) ^ 2 + p.sigmaSq := by
    linarith [mul_nonneg hp.pj_nonneg (sq_nonneg (hJW p qW (plan.qJ n))), hp.sigmaSq_pos]
  exact (singleAntennaDep_noiseVar_ge_iff hp.one_le_i heps0 heps1 hnoise
    (mul_nonneg (hPS0 n) (sq_nonneg _))).mpr hsinr

/-- Transfer of multi-antenna slot power caps directly to exact DEP feasibility. -/
theorem feasibleExactDepP1_multiAntenna_of_le_maxSlotPower {p : AerialCovertParams}
    (hp : p.Admissible) (heps0 : 0 < p.eps)
    {plan : UavControlPlan p} (hTraj : TrajectoryValid p plan) (hPS0 : ∀ n, 0 ≤ plan.PS n)
    (hPSCap : ∀ n,
      plan.PS n ≤ maxMultiAntennaSlotPower p (gammaMax2 p.I p.eps) (plan.qS n) (plan.qJ n)) :
    FeasibleExactDepP1 p
      (fun pl qW n ↦ multiAntennaDep p.I p.K p.sigmaSq
        (p.PJ * (hJW p qW (pl.qJ n)) ^ 2)
        (p.PJ * (hJW p qW (pl.qJ n)) ^ 2 + pl.PS n * (hSW p qW (pl.qS n)) ^ 2)) plan := by
  refine feasibleExactDepP1_of_feasibleThresholdP1
    (feasibleThresholdP1_multiAntenna_of_le_maxSlotPower hp hTraj hPS0 hPSCap) ?_
  intro m n qW _ hsinr; rw [multiAntennaWardenSinr_eq, mul_assoc (p.K : ℝ) p.PJ] at hsinr
  set v0 : ℝ := p.PJ * (hJW p qW (plan.qJ n)) ^ 2
  set v1 : ℝ := p.PJ * (hJW p qW (plan.qJ n)) ^ 2 + plan.PS n * (hSW p qW (plan.qS n)) ^ 2
  have hv0 : 0 ≤ v0 := mul_nonneg hp.pj_nonneg (sq_nonneg _)
  have hv01 : v0 ≤ v1 := by
    dsimp only [v0, v1]; linarith [mul_nonneg (hPS0 n) (sq_nonneg (hSW p qW (plan.qS n)))]
  have hv1 : 0 ≤ v1 := hv0.trans hv01
  have hsinr' : (p.K : ℝ) * (v1 - v0) / (p.sigmaSq + (p.K : ℝ) * v0) ≤ gammaMax2 p.I p.eps := by
    have hsub : v1 - v0 = plan.PS n * (hSW p qW (plan.qS n)) ^ 2 := by dsimp only [v0, v1]; ring
    rw [hsub, ← mul_assoc]; exact hsinr
  exact multiAntennaDep_ge_one_sub_eps_of_klDiv_le p.I hp.one_le_k hp.sigmaSq_pos hv0 hv1
    heps0.le ((toReal_klDiv_multiAntennaObsMeasure_le_iff hp.one_le_i hp.one_le_k
      hp.sigmaSq_pos hv0 hv1 hv01 heps0).mpr hsinr')

/-- Control plan saturating `maxSingleAntennaSlotPower` along trajectories `qS` and `qJ`. -/
def singleAntennaMaxPowerPlan (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) : UavControlPlan p where
  PS := fun n ↦ maxSingleAntennaSlotPower p gammaMax (qS n) (qJ n); qS := qS; qJ := qJ
@[simp, grind =] lemma singleAntennaMaxPowerPlan_ps (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) (n : Fin p.Nt) :
    (singleAntennaMaxPowerPlan p gammaMax qS qJ).PS n =
      maxSingleAntennaSlotPower p gammaMax (qS n) (qJ n) := rfl
@[simp, grind =] lemma singleAntennaMaxPowerPlan_qS (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    (singleAntennaMaxPowerPlan p gammaMax qS qJ).qS = qS := rfl
@[simp, grind =] lemma singleAntennaMaxPowerPlan_qJ (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    (singleAntennaMaxPowerPlan p gammaMax qS qJ).qJ = qJ := rfl

/-- Control plan saturating `maxMultiAntennaSlotPower` along trajectories `qS` and `qJ`. -/
def multiAntennaMaxPowerPlan (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) : UavControlPlan p where
  PS := fun n ↦ maxMultiAntennaSlotPower p gammaMax (qS n) (qJ n); qS := qS; qJ := qJ
@[simp, grind =] lemma multiAntennaMaxPowerPlan_ps (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) (n : Fin p.Nt) :
    (multiAntennaMaxPowerPlan p gammaMax qS qJ).PS n =
      maxMultiAntennaSlotPower p gammaMax (qS n) (qJ n) := rfl
@[simp, grind =] lemma multiAntennaMaxPowerPlan_qS (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    (multiAntennaMaxPowerPlan p gammaMax qS qJ).qS = qS := rfl
@[simp, grind =] lemma multiAntennaMaxPowerPlan_qJ (p : AerialCovertParams) (gammaMax : ℝ)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    (multiAntennaMaxPowerPlan p gammaMax qS qJ).qJ = qJ := rfl

/-! ### 4. Comparative Statics in Tolerance, Observations, Jamming, Uncertainty, and Antennas -/

/-- Re-indexes a control plan from `p` onto a target configuration `q` with `p.Nt = q.Nt`. -/
def UavControlPlan.castNt (p q : AerialCovertParams) (hNt : p.Nt = q.Nt)
    (plan : UavControlPlan p) : UavControlPlan q where
  PS := fun n ↦ plan.PS (Fin.cast hNt.symm n)
  qS := fun n ↦ plan.qS (Fin.cast hNt.symm n)
  qJ := fun n ↦ plan.qJ (Fin.cast hNt.symm n)
theorem UavControlPlan.castNt_def (p q : AerialCovertParams) (hNt : p.Nt = q.Nt)
    (plan : UavControlPlan p) :
    UavControlPlan.castNt p q hNt plan =
      { PS := fun n ↦ plan.PS (Fin.cast hNt.symm n)
        qS := fun n ↦ plan.qS (Fin.cast hNt.symm n)
        qJ := fun n ↦ plan.qJ (Fin.cast hNt.symm n) } := rfl

/-- Parameter configuration obtained by replacing $(K, P_J, r_W)$. -/
abbrev withParams (p : AerialCovertParams) (K : ℕ) (PJ : ℝ) (rW : Fin p.NW → ℝ) :
    AerialCovertParams := { p with K := K, PJ := PJ, rW := rW }
theorem withParams_def (p : AerialCovertParams) (K : ℕ) (PJ : ℝ) (rW : Fin p.NW → ℝ) :
    withParams p K PJ rW = { p with K := K, PJ := PJ, rW := rW } := rfl
/-- Parameter configuration obtained by replacing jammer transmit power $P_J$. -/
abbrev withJammerPower (p : AerialCovertParams) (PJ : ℝ) : AerialCovertParams :=
  withParams p p.K PJ p.rW
theorem withJammerPower_def (p : AerialCovertParams) (PJ : ℝ) :
    withJammerPower p PJ = { p with PJ := PJ } := rfl
/-- Parameter configuration obtained by replacing warden location uncertainty radii $r_m$. -/
abbrev withUncertaintyRadii (p : AerialCovertParams) (rW : Fin p.NW → ℝ) : AerialCovertParams :=
  withParams p p.K p.PJ rW
theorem withUncertaintyRadii_def (p : AerialCovertParams) (rW : Fin p.NW → ℝ) :
    withUncertaintyRadii p rW = { p with rW := rW } := rfl
/-- Parameter configuration obtained by replacing warden antenna count $K$. -/
abbrev withWardenAntennas (p : AerialCovertParams) (K : ℕ) : AerialCovertParams :=
  withParams p K p.PJ p.rW
theorem withWardenAntennas_def (p : AerialCovertParams) (K : ℕ) :
    withWardenAntennas p K = { p with K := K } := rfl

private lemma admissible_withParams {p : AerialCovertParams} (hp : p.Admissible)
    {K : ℕ} (hK : 1 ≤ K) {PJ : ℝ} (hPJ : 0 ≤ PJ) {rW : Fin p.NW → ℝ} (hrW : ∀ m, 0 ≤ rW m) :
    (withParams p K PJ rW).Admissible := by
  rw [admissible_def] at hp ⊢
  rcases hp with ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, h10, h11, _, h13, h14, h15, h16, _⟩
  exact ⟨h1, h2, h3, hK, h5, h6, h7, h8, h9, h10, h11, hPJ, h13, h14, h15, h16, hrW⟩

private lemma minAvgCovertRate_withParams (p : AerialCovertParams) (hNU : 0 < p.NU)
    (K : ℕ) (PJ : ℝ) (rW : Fin p.NW → ℝ) (plan : UavControlPlan (withParams p K PJ rW)) :
    minAvgCovertRate (withParams p K PJ rW) hNU plan =
      minAvgCovertRate p hNU (UavControlPlan.castNt (withParams p K PJ rW) p rfl plan) := by
  rw [minAvgCovertRate_def, minAvgCovertRate_def]; congr 1

private lemma sSup_minAvgCovertRate_le_withParams {p : AerialCovertParams} (hp : p.Admissible)
    {K₁ K₂ : ℕ} {PJ₁ PJ₂ : ℝ} {rW₁ rW₂ : Fin p.NW → ℝ}
    (hp₂ : (withParams p K₂ PJ₂ rW₂).Admissible)
    (S₁ : Set (UavControlPlan (withParams p K₁ PJ₁ rW₁)))
    (S₂ : Set (UavControlPlan (withParams p K₂ PJ₂ rW₂))) (hNE : S₁.Nonempty)
    (hMap : ∀ plan ∈ S₁,
      UavControlPlan.castNt (withParams p K₁ PJ₁ rW₁) (withParams p K₂ PJ₂ rW₂) rfl plan ∈ S₂)
    (hS₂ : ∀ plan ∈ S₂, ∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ (withParams p K₂ PJ₂ rW₂).Pmax) :
    sSup (minAvgCovertRate (withParams p K₁ PJ₁ rW₁) hp.nu_pos '' S₁) ≤
      sSup (minAvgCovertRate (withParams p K₂ PJ₂ rW₂) hp.nu_pos '' S₂) := by
  refine csSup_le_csSup (bddAbove_image_minAvgCovertRate_of_power_bound hp₂ hS₂)
    (hNE.image _) ?_
  rintro _ ⟨plan, hplan, rfl⟩
  refine ⟨UavControlPlan.castNt (withParams p K₁ PJ₁ rW₁) (withParams p K₂ PJ₂ rW₂) rfl plan,
    hMap plan hplan, ?_⟩
  rw [minAvgCovertRate_withParams, minAvgCovertRate_withParams]; rfl

/-- Monotonicity of `slotCovertRate` in transmit power `PS`. -/
theorem slotCovertRate_mono_power {p : AerialCovertParams} (hp : p.Admissible)
    {plan₁ plan₂ : UavControlPlan p} {n : Fin p.Nt} (hPS0 : 0 ≤ plan₁.PS n)
    (hPS : plan₁.PS n ≤ plan₂.PS n) (hqS : plan₁.qS n = plan₂.qS n) (k : Fin p.NU) :
    slotCovertRate p plan₁ k n ≤ slotCovertRate p plan₂ k n := by
  rw [slotCovertRate_def, slotCovertRate_def, userSnr_def, userSnr_def, hqS]
  have hdiv : plan₁.PS n / p.sigmaSq ≤ plan₂.PS n / p.sigmaSq :=
    div_le_div_of_nonneg_right hPS hp.sigmaSq_pos.le
  have hsq : 0 ≤ (hSU p k (plan₂.qS n)) ^ 2 := sq_nonneg _
  have hsnr0 : 0 ≤ (plan₁.PS n / p.sigmaSq) * (hSU p k (plan₂.qS n)) ^ 2 :=
    mul_nonneg (div_nonneg hPS0 hp.sigmaSq_pos.le) hsq
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith)
    (by linarith [mul_le_mul_of_nonneg_right hdiv hsq])

/-- Monotonicity of `avgCovertRate` in transmit power schedule `PS`. -/
theorem avgCovertRate_mono_power {p : AerialCovertParams} (hp : p.Admissible)
    {plan₁ plan₂ : UavControlPlan p} (hPS0 : ∀ n, 0 ≤ plan₁.PS n)
    (hPS : ∀ n, plan₁.PS n ≤ plan₂.PS n) (hqS : plan₁.qS = plan₂.qS) (k : Fin p.NU) :
    avgCovertRate p plan₁ k ≤ avgCovertRate p plan₂ k := by
  rw [avgCovertRate_def, avgCovertRate_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun n _ ↦
      slotCovertRate_mono_power hp (hPS0 n) (hPS n) (congrFun hqS n) k) (by positivity)

/-- Monotonicity of `minAvgCovertRate` in transmit power schedule `PS`. -/
theorem minAvgCovertRate_mono_power {p : AerialCovertParams} (hp : p.Admissible)
    {plan₁ plan₂ : UavControlPlan p} (hPS0 : ∀ n, 0 ≤ plan₁.PS n)
    (hPS : ∀ n, plan₁.PS n ≤ plan₂.PS n) (hqS : plan₁.qS = plan₂.qS) :
    minAvgCovertRate p hp.nu_pos plan₁ ≤ minAvgCovertRate p hp.nu_pos plan₂ := by
  rw [le_minAvgCovertRate_iff]
  exact fun k ↦ (minAvgCovertRate_le p hp.nu_pos plan₁ k).trans
    (avgCovertRate_mono_power hp hPS0 hPS hqS k)

private lemma minAvgCovertRate_le_withParams {p : AerialCovertParams} (hp : p.Admissible)
    {K₁ K₂ : ℕ} {PJ₁ PJ₂ : ℝ} {rW₁ rW₂ : Fin p.NW → ℝ}
    (plan₁ : UavControlPlan (withParams p K₁ PJ₁ rW₁))
    (plan₂ : UavControlPlan (withParams p K₂ PJ₂ rW₂))
    (hPS0 : ∀ n, 0 ≤ plan₁.PS n) (hPS : ∀ n, plan₁.PS n ≤ plan₂.PS n)
    (hqS : ∀ n, plan₁.qS n = plan₂.qS n) :
    minAvgCovertRate (withParams p K₁ PJ₁ rW₁) hp.nu_pos plan₁ ≤
      minAvgCovertRate (withParams p K₂ PJ₂ rW₂) hp.nu_pos plan₂ := by
  rw [le_minAvgCovertRate_iff]; intro k
  refine (minAvgCovertRate_le (withParams p K₁ PJ₁ rW₁) hp.nu_pos plan₁ k).trans ?_
  rw [avgCovertRate_def, avgCovertRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
  rw [slotCovertRate_def, slotCovertRate_def, userSnr_def, userSnr_def, hSU_def, hSU_def]
  dsimp only [withParams]; rw [hqS n]
  have hdiv : plan₁.PS n / p.sigmaSq ≤ plan₂.PS n / p.sigmaSq :=
    div_le_div_of_nonneg_right (hPS n) hp.sigmaSq_pos.le
  have hsq : 0 ≤ (losLinkGain p.rho0 p.HS (plan₂.qS n) (p.qU k)) ^ 2 := sq_nonneg _
  have hsnr0 : 0 ≤ (plan₁.PS n / p.sigmaSq) *
      (losLinkGain p.rho0 p.HS (plan₂.qS n) (p.qU k)) ^ 2 :=
    mul_nonneg (div_nonneg (hPS0 n) hp.sigmaSq_pos.le) hsq
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith)
    (by linarith [mul_le_mul_of_nonneg_right hdiv hsq])

private lemma multiAntennaSlotPowerCap_withWardenAntennas_one (p : AerialCovertParams)
    (gammaMax : ℝ) (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    multiAntennaSlotPowerCap (withWardenAntennas p 1) gammaMax qS qJ m =
      singleAntennaSlotPowerCap p gammaMax qS qJ m := by
  rw [multiAntennaSlotPowerCap_def, singleAntennaSlotPowerCap_def]
  simp only [Nat.cast_one, one_mul, add_comm]

private lemma slotPowerCap_div_le {g₁ g₂ a₁ a₂ d₁ d₂ c : ℝ}
    (hg0 : 0 ≤ g₁) (hg : g₁ ≤ g₂) (ha0 : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hd0 : 0 ≤ d₁) (hd : d₁ ≤ d₂) (hc : 0 ≤ c) :
    g₁ * a₁ * d₁ / c ≤ g₂ * a₂ * d₂ / c :=
  div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul hg ha ha0 (hg0.trans hg)) hd hd0
      (mul_nonneg (hg0.trans hg) (ha0.trans ha))) hc

/-- `multiAntennaSlotPowerCap` is monotone nondecreasing in `gammaMax`. -/
theorem multiAntennaSlotPowerCap_mono_gammaMax {p : AerialCovertParams} (hp : p.Admissible)
    {gamma₁ gamma₂ : ℝ} (hGamma : gamma₁ ≤ gamma₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    multiAntennaSlotPowerCap p gamma₁ qS qJ m ≤ multiAntennaSlotPowerCap p gamma₂ qS qJ m := by
  rw [multiAntennaSlotPowerCap_def, multiAntennaSlotPowerCap_def]
  have hrho := hp.rho0_pos.le; have hpj := hp.pj_nonneg; have hsig := hp.sigmaSq_pos.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGamma (by positivity)) (by positivity))
    (by positivity)
/-- `singleAntennaSlotPowerCap` is monotone nondecreasing in `gammaMax`. -/
theorem singleAntennaSlotPowerCap_mono_gammaMax {p : AerialCovertParams} (hp : p.Admissible)
    {gamma₁ gamma₂ : ℝ} (hGamma : gamma₁ ≤ gamma₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    singleAntennaSlotPowerCap p gamma₁ qS qJ m ≤ singleAntennaSlotPowerCap p gamma₂ qS qJ m := by
  rw [← multiAntennaSlotPowerCap_withWardenAntennas_one,
    ← multiAntennaSlotPowerCap_withWardenAntennas_one]
  exact multiAntennaSlotPowerCap_mono_gammaMax
    (admissible_withParams hp le_rfl hp.pj_nonneg hp.rW_nonneg) hGamma qS qJ m
/-- `maxSingleAntennaSlotPower` is monotone nondecreasing in `gammaMax`. -/
theorem maxSingleAntennaSlotPower_mono_gammaMax {p : AerialCovertParams} (hp : p.Admissible)
    {gamma₁ gamma₂ : ℝ} (hGamma : gamma₁ ≤ gamma₂) (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxSingleAntennaSlotPower p gamma₁ qS qJ ≤ maxSingleAntennaSlotPower p gamma₂ qS qJ :=
  fold_min_le_fold_min Finset.univ le_rfl fun m _ ↦
    singleAntennaSlotPowerCap_mono_gammaMax hp hGamma qS qJ m
/-- `maxMultiAntennaSlotPower` is monotone nondecreasing in `gammaMax`. -/
theorem maxMultiAntennaSlotPower_mono_gammaMax {p : AerialCovertParams} (hp : p.Admissible)
    {gamma₁ gamma₂ : ℝ} (hGamma : gamma₁ ≤ gamma₂) (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxMultiAntennaSlotPower p gamma₁ qS qJ ≤ maxMultiAntennaSlotPower p gamma₂ qS qJ :=
  fold_min_le_fold_min Finset.univ le_rfl fun m _ ↦
    multiAntennaSlotPowerCap_mono_gammaMax hp hGamma qS qJ m
/-- `maxSingleAntennaSlotPower` is monotone nondecreasing in tolerance $\varepsilon \in (0, 1)$. -/
theorem maxSingleAntennaSlotPower_mono_eps {p : AerialCovertParams} (hp : p.Admissible)
    {eps₁ eps₂ : ℝ} (heps₁ : 0 < eps₁) (heps : eps₁ ≤ eps₂) (heps₂ : eps₂ < 1)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxSingleAntennaSlotPower p (gammaMax1 p.I eps₁) qS qJ ≤
      maxSingleAntennaSlotPower p (gammaMax1 p.I eps₂) qS qJ :=
  maxSingleAntennaSlotPower_mono_gammaMax hp
    ((strictMonoOn_gammaMax1_eps hp.one_le_i).monotoneOn
      ⟨heps₁, heps.trans_lt heps₂⟩ ⟨heps₁.trans_le heps, heps₂⟩ heps) qS qJ
/-- `maxMultiAntennaSlotPower` is monotone nondecreasing in tolerance $\varepsilon > 0$. -/
theorem maxMultiAntennaSlotPower_mono_eps {p : AerialCovertParams} (hp : p.Admissible)
    {eps₁ eps₂ : ℝ} (heps₁ : 0 < eps₁) (heps : eps₁ ≤ eps₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxMultiAntennaSlotPower p (gammaMax2 p.I eps₁) qS qJ ≤
      maxMultiAntennaSlotPower p (gammaMax2 p.I eps₂) qS qJ :=
  maxMultiAntennaSlotPower_mono_gammaMax hp
    ((strictMonoOn_gammaMax2_eps hp.one_le_i).monotoneOn heps₁ (heps₁.trans_le heps) heps) qS qJ
/-- `maxMultiAntennaSlotPower` is monotone nonincreasing in observation count $I \ge 1$. -/
theorem maxMultiAntennaSlotPower_antitone_I {p : AerialCovertParams} (hp : p.Admissible)
    {eps : ℝ} (heps : 0 < eps) {I₁ I₂ : ℕ} (hI₁ : 1 ≤ I₁) (hI : I₁ ≤ I₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxMultiAntennaSlotPower p (gammaMax2 I₂ eps) qS qJ ≤
      maxMultiAntennaSlotPower p (gammaMax2 I₁ eps) qS qJ := by
  rcases eq_or_lt_of_le hI with rfl | hlt
  · exact le_rfl
  · exact maxMultiAntennaSlotPower_mono_gammaMax hp
      (strictAnti_gammaMax2_I heps hI₁ hlt).le qS qJ

/-- Achievable minimum covert rate of `singleAntennaMaxPowerPlan` increases with `gammaMax`. -/
theorem minAvgCovertRate_singleAntennaMaxPowerPlan_mono_gammaMax {p : AerialCovertParams}
    (hp : p.Admissible) {gamma₁ gamma₂ : ℝ} (hGamma0 : 0 ≤ gamma₁) (hGamma : gamma₁ ≤ gamma₂)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    minAvgCovertRate p hp.nu_pos (singleAntennaMaxPowerPlan p gamma₁ qS qJ) ≤
      minAvgCovertRate p hp.nu_pos (singleAntennaMaxPowerPlan p gamma₂ qS qJ) :=
  minAvgCovertRate_mono_power hp
    (fun n ↦ maxSingleAntennaSlotPower_nonneg hp hGamma0 (qS n) (qJ n))
    (fun n ↦ maxSingleAntennaSlotPower_mono_gammaMax hp hGamma (qS n) (qJ n)) rfl
/-- Achievable minimum covert rate of `multiAntennaMaxPowerPlan` increases with `gammaMax`. -/
theorem minAvgCovertRate_multiAntennaMaxPowerPlan_mono_gammaMax {p : AerialCovertParams}
    (hp : p.Admissible) {gamma₁ gamma₂ : ℝ} (hGamma0 : 0 ≤ gamma₁) (hGamma : gamma₁ ≤ gamma₂)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    minAvgCovertRate p hp.nu_pos (multiAntennaMaxPowerPlan p gamma₁ qS qJ) ≤
      minAvgCovertRate p hp.nu_pos (multiAntennaMaxPowerPlan p gamma₂ qS qJ) :=
  minAvgCovertRate_mono_power hp
    (fun n ↦ maxMultiAntennaSlotPower_nonneg hp hGamma0 (qS n) (qJ n))
    (fun n ↦ maxMultiAntennaSlotPower_mono_gammaMax hp hGamma (qS n) (qJ n)) rfl
/-- Achievable minimum covert rate of `multiAntennaMaxPowerPlan` decreases with $I \ge 1$. -/
theorem minAvgCovertRate_multiAntennaMaxPowerPlan_antitone_I {p : AerialCovertParams}
    (hp : p.Admissible) {eps : ℝ} (heps : 0 < eps) {I₁ I₂ : ℕ} (hI₁ : 1 ≤ I₁) (hI : I₁ ≤ I₂)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    minAvgCovertRate p hp.nu_pos (multiAntennaMaxPowerPlan p (gammaMax2 I₂ eps) qS qJ) ≤
      minAvgCovertRate p hp.nu_pos (multiAntennaMaxPowerPlan p (gammaMax2 I₁ eps) qS qJ) :=
  minAvgCovertRate_mono_power hp
    (fun n ↦ maxMultiAntennaSlotPower_nonneg hp
      (gammaMax2_pos (hI₁.trans hI) heps).le (qS n) (qJ n))
    (fun n ↦ maxMultiAntennaSlotPower_antitone_I hp heps hI₁ hI (qS n) (qJ n)) rfl
/-- Global optimal value of `FeasibleThresholdP1` is monotone nondecreasing in `gammaMax`. -/
theorem sSup_feasibleThresholdP1_mono_gammaMax {p : AerialCovertParams} (hp : p.Admissible)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    {gamma₁ gamma₂ : ℝ} (hGamma : gamma₁ ≤ gamma₂)
    (hNE : {pl | FeasibleThresholdP1 p sinr gamma₁ pl}.Nonempty) :
    sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleThresholdP1 p sinr gamma₁ pl}) ≤
      sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasibleThresholdP1 p sinr gamma₂ pl}) :=
  sSup_minAvgCovertRate_le_of_subset hp hNE
    (fun _ h ↦ ⟨h.1, fun m n qW hqW ↦ (h.2 m n qW hqW).trans hGamma⟩) (fun _ h ↦ h.1.1)

/-- `multiAntennaSlotPowerCap` is monotone nondecreasing in jammer transmit power $P_J$. -/
theorem multiAntennaSlotPowerCap_mono_PJ {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {PJ₁ PJ₂ : ℝ} (hPJ : PJ₁ ≤ PJ₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    multiAntennaSlotPowerCap (withJammerPower p PJ₁) gammaMax qS qJ m ≤
      multiAntennaSlotPowerCap (withJammerPower p PJ₂) gammaMax qS qJ m := by
  rw [multiAntennaSlotPowerCap_def, multiAntennaSlotPowerCap_def]
  have hrho := hp.rho0_pos.le; have hsig := hp.sigmaSq_pos.le
  have hgJ : 0 ≤ p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2) := by positivity
  have hdS : 0 ≤ (max 0 (‖qS - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2 := by positivity
  have hK : (0 : ℝ) ≤ (p.K : ℝ) := Nat.cast_nonneg p.K
  have hmul : p.sigmaSq +
      (p.K : ℝ) * PJ₁ * (p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) ≤
      p.sigmaSq +
        (p.K : ℝ) * PJ₂ * (p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPJ hK) hgJ]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hGamma) hdS) (by positivity)
/-- `singleAntennaSlotPowerCap` is monotone nondecreasing in jammer transmit power $P_J$. -/
theorem singleAntennaSlotPowerCap_mono_PJ {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {PJ₁ PJ₂ : ℝ} (hPJ : PJ₁ ≤ PJ₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    singleAntennaSlotPowerCap (withJammerPower p PJ₁) gammaMax qS qJ m ≤
      singleAntennaSlotPowerCap (withJammerPower p PJ₂) gammaMax qS qJ m := by
  rw [← multiAntennaSlotPowerCap_withWardenAntennas_one,
    ← multiAntennaSlotPowerCap_withWardenAntennas_one]
  exact multiAntennaSlotPowerCap_mono_PJ
    (admissible_withParams hp le_rfl hp.pj_nonneg hp.rW_nonneg) hGamma hPJ qS qJ m
/-- `maxSingleAntennaSlotPower` is monotone nondecreasing in jammer transmit power $P_J$. -/
theorem maxSingleAntennaSlotPower_mono_PJ {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {PJ₁ PJ₂ : ℝ} (hPJ : PJ₁ ≤ PJ₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxSingleAntennaSlotPower (withJammerPower p PJ₁) gammaMax qS qJ ≤
      maxSingleAntennaSlotPower (withJammerPower p PJ₂) gammaMax qS qJ :=
  fold_min_le_fold_min Finset.univ le_rfl fun m _ ↦
    singleAntennaSlotPowerCap_mono_PJ hp hGamma hPJ qS qJ m
/-- `maxMultiAntennaSlotPower` is monotone nondecreasing in jammer transmit power $P_J$. -/
theorem maxMultiAntennaSlotPower_mono_PJ {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {PJ₁ PJ₂ : ℝ} (hPJ : PJ₁ ≤ PJ₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxMultiAntennaSlotPower (withJammerPower p PJ₁) gammaMax qS qJ ≤
      maxMultiAntennaSlotPower (withJammerPower p PJ₂) gammaMax qS qJ :=
  fold_min_le_fold_min Finset.univ le_rfl fun m _ ↦
    multiAntennaSlotPowerCap_mono_PJ hp hGamma hPJ qS qJ m
/-- Achievable minimum covert rate of `singleAntennaMaxPowerPlan` increases with $P_J$. -/
theorem minAvgCovertRate_singleAntennaMaxPowerPlan_mono_PJ {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma0 : 0 ≤ gammaMax)
    {PJ₁ PJ₂ : ℝ} (hPJ₁ : 0 ≤ PJ₁) (hPJ : PJ₁ ≤ PJ₂)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    minAvgCovertRate (withJammerPower p PJ₁) hp.nu_pos
        (singleAntennaMaxPowerPlan (withJammerPower p PJ₁) gammaMax qS qJ) ≤
      minAvgCovertRate (withJammerPower p PJ₂) hp.nu_pos
        (singleAntennaMaxPowerPlan (withJammerPower p PJ₂) gammaMax qS qJ) :=
  minAvgCovertRate_le_withParams hp _ _
    (fun n ↦ maxSingleAntennaSlotPower_nonneg
      (admissible_withParams hp hp.one_le_k hPJ₁ hp.rW_nonneg) hGamma0 (qS n) (qJ n))
    (fun n ↦ maxSingleAntennaSlotPower_mono_PJ hp hGamma0 hPJ (qS n) (qJ n)) (fun _ ↦ rfl)
/-- Achievable minimum covert rate of `multiAntennaMaxPowerPlan` increases with $P_J$. -/
theorem minAvgCovertRate_multiAntennaMaxPowerPlan_mono_PJ {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma0 : 0 ≤ gammaMax)
    {PJ₁ PJ₂ : ℝ} (hPJ₁ : 0 ≤ PJ₁) (hPJ : PJ₁ ≤ PJ₂)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    minAvgCovertRate (withJammerPower p PJ₁) hp.nu_pos
        (multiAntennaMaxPowerPlan (withJammerPower p PJ₁) gammaMax qS qJ) ≤
      minAvgCovertRate (withJammerPower p PJ₂) hp.nu_pos
        (multiAntennaMaxPowerPlan (withJammerPower p PJ₂) gammaMax qS qJ) :=
  minAvgCovertRate_le_withParams hp _ _
    (fun n ↦ maxMultiAntennaSlotPower_nonneg
      (admissible_withParams hp hp.one_le_k hPJ₁ hp.rW_nonneg) hGamma0 (qS n) (qJ n))
    (fun n ↦ maxMultiAntennaSlotPower_mono_PJ hp hGamma0 hPJ (qS n) (qJ n)) (fun _ ↦ rfl)

/-- Global optimal value of the single-antenna problem increases with jammer power $P_J$. -/
theorem sSup_singleAntenna_mono_PJ {p : AerialCovertParams} (hp : p.Admissible)
    {PJ₁ PJ₂ : ℝ} (hPJ₁ : 0 ≤ PJ₁) (hPJ : PJ₁ ≤ PJ₂) (gammaMax : ℝ)
    (hNE : {pl | FeasibleThresholdP1 (withJammerPower p PJ₁)
      (singleAntennaWardenSinr (withJammerPower p PJ₁)) gammaMax pl}.Nonempty) :
    sSup (minAvgCovertRate (withJammerPower p PJ₁) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withJammerPower p PJ₁)
          (singleAntennaWardenSinr (withJammerPower p PJ₁)) gammaMax pl}) ≤
      sSup (minAvgCovertRate (withJammerPower p PJ₂) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withJammerPower p PJ₂)
          (singleAntennaWardenSinr (withJammerPower p PJ₂)) gammaMax pl}) := by
  refine sSup_minAvgCovertRate_le_withParams hp
    (admissible_withParams hp hp.one_le_k (hPJ₁.trans hPJ) hp.rW_nonneg) _ _ hNE ?_
    (fun _ h ↦ h.1.1)
  rintro plan ⟨hValid, hCov⟩
  refine ⟨hValid, fun m n qW hqW ↦ le_trans ?_ (hCov m n qW hqW)⟩
  rw [singleAntennaWardenSinr_def, singleAntennaWardenSinr_def]
  have hnum : 0 ≤ plan.PS n * (hSW p qW (plan.qS n)) ^ 2 := mul_nonneg (hValid.1 n).1 (sq_nonneg _)
  have hden_pos : 0 < PJ₁ * (hJW p qW (plan.qJ n)) ^ 2 + p.sigmaSq := by
    linarith [mul_nonneg hPJ₁ (sq_nonneg (hJW p qW (plan.qJ n))), hp.sigmaSq_pos]
  have hden_le : PJ₁ * (hJW p qW (plan.qJ n)) ^ 2 + p.sigmaSq ≤
      PJ₂ * (hJW p qW (plan.qJ n)) ^ 2 + p.sigmaSq := by
    linarith [mul_le_mul_of_nonneg_right hPJ (sq_nonneg (hJW p qW (plan.qJ n)))]
  exact div_le_div_of_nonneg_left hnum hden_pos hden_le

private lemma sinr_K_PJ_le {sigmaSq K₁ K₂ PJ₁ PJ₂ ps gS gJ : ℝ}
    (hσ : 0 < sigmaSq) (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂) (hPJ₂ : 0 ≤ PJ₂) (hPJ : PJ₂ ≤ PJ₁)
    (hps : 0 ≤ ps) (hgS : 0 ≤ gS) (hgJ : 0 ≤ gJ) :
    K₁ * ps * gS / (sigmaSq + K₁ * PJ₁ * gJ) ≤ K₂ * ps * gS / (sigmaSq + K₂ * PJ₂ * gJ) := by
  have hden₁ : 0 < sigmaSq + K₁ * PJ₁ * gJ := by
    linarith [mul_nonneg (mul_nonneg hK₁ (hPJ₂.trans hPJ)) hgJ]
  have hden₂ : 0 < sigmaSq + K₂ * PJ₂ * gJ := by
    linarith [mul_nonneg (mul_nonneg (hK₁.trans hK) hPJ₂) hgJ]
  rw [div_le_div_iff₀ hden₁ hden₂]; set a : ℝ := ps * gS; have ha : 0 ≤ a := mul_nonneg hps hgS
  have h1 : K₁ * a * sigmaSq ≤ K₂ * a * sigmaSq :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK ha) hσ.le
  have h2 : K₁ * K₂ * a * PJ₂ * gJ ≤ K₁ * K₂ * a * PJ₁ * gJ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPJ (mul_nonneg (mul_nonneg hK₁ (hK₁.trans hK)) ha)) hgJ
  linarith [
    show K₁ * ps * gS * (sigmaSq + K₂ * PJ₂ * gJ) = K₁ * a * sigmaSq + K₁ * K₂ * a * PJ₂ * gJ by
      dsimp only [a]; ring,
    show K₂ * ps * gS * (sigmaSq + K₁ * PJ₁ * gJ) = K₂ * a * sigmaSq + K₁ * K₂ * a * PJ₁ * gJ by
      dsimp only [a]; ring]

/-- Global optimal value of the multi-antenna problem increases with jammer power $P_J$. -/
theorem sSup_multiAntenna_mono_PJ {p : AerialCovertParams} (hp : p.Admissible)
    {PJ₁ PJ₂ : ℝ} (hPJ₁ : 0 ≤ PJ₁) (hPJ : PJ₁ ≤ PJ₂) (gammaMax : ℝ)
    (hNE : {pl | FeasibleThresholdP1 (withJammerPower p PJ₁)
      (multiAntennaWardenSinr (withJammerPower p PJ₁)) gammaMax pl}.Nonempty) :
    sSup (minAvgCovertRate (withJammerPower p PJ₁) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withJammerPower p PJ₁)
          (multiAntennaWardenSinr (withJammerPower p PJ₁)) gammaMax pl}) ≤
      sSup (minAvgCovertRate (withJammerPower p PJ₂) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withJammerPower p PJ₂)
          (multiAntennaWardenSinr (withJammerPower p PJ₂)) gammaMax pl}) := by
  refine sSup_minAvgCovertRate_le_withParams hp
    (admissible_withParams hp hp.one_le_k (hPJ₁.trans hPJ) hp.rW_nonneg) _ _ hNE ?_
    (fun _ h ↦ h.1.1)
  rintro plan ⟨hValid, hCov⟩
  refine ⟨hValid, fun m n qW hqW ↦ le_trans ?_ (hCov m n qW hqW)⟩
  rw [multiAntennaWardenSinr_eq, multiAntennaWardenSinr_eq, hSW_def, hSW_def, hJW_def, hJW_def]
  simp only [UavControlPlan.castNt, Fin.cast_refl, id_eq]
  exact sinr_K_PJ_le hp.sigmaSq_pos (Nat.cast_nonneg _) le_rfl hPJ₁ hPJ
    (hValid.1 n).1 (sq_nonneg _) (sq_nonneg _)

/-- `multiAntennaSlotPowerCap` is monotone nonincreasing in warden uncertainty radii $r_m$. -/
theorem multiAntennaSlotPowerCap_antitone_rW {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {rW₁ rW₂ : Fin p.NW → ℝ}
    (hr₁ : ∀ m, 0 ≤ rW₁ m) (hr : ∀ m, rW₁ m ≤ rW₂ m)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    multiAntennaSlotPowerCap (withUncertaintyRadii p rW₂) gammaMax qS qJ m ≤
      multiAntennaSlotPowerCap (withUncertaintyRadii p rW₁) gammaMax qS qJ m := by
  rw [multiAntennaSlotPowerCap_def, multiAntennaSlotPowerCap_def]
  have hsqJ : (‖qJ - p.qWHat m‖ + rW₁ m) ^ 2 ≤ (‖qJ - p.qWHat m‖ + rW₂ m) ^ 2 :=
    pow_le_pow_left₀ (by linarith [norm_nonneg (qJ - p.qWHat m), hr₁ m]) (by linarith [hr m]) 2
  have hdenJ : 0 < (‖qJ - p.qWHat m‖ + rW₁ m) ^ 2 + p.HJ ^ 2 := by
    linarith [sq_pos_of_pos hp.hj_pos, sq_nonneg (‖qJ - p.qWHat m‖ + rW₁ m)]
  have hgJ : p.rho0 / ((‖qJ - p.qWHat m‖ + rW₂ m) ^ 2 + p.HJ ^ 2) ≤
      p.rho0 / ((‖qJ - p.qWHat m‖ + rW₁ m) ^ 2 + p.HJ ^ 2) :=
    div_le_div_of_nonneg_left hp.rho0_pos.le hdenJ (by linarith)
  have hdS : (max 0 (‖qS - p.qWHat m‖ - rW₂ m)) ^ 2 + p.HS ^ 2 ≤
      (max 0 (‖qS - p.qWHat m‖ - rW₁ m)) ^ 2 + p.HS ^ 2 := by
    have hsub : ‖qS - p.qWHat m‖ - rW₂ m ≤ ‖qS - p.qWHat m‖ - rW₁ m := by linarith [hr m]
    linarith [pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 hsub) 2]
  have h1 :
      p.sigmaSq + (p.K : ℝ) * p.PJ * (p.rho0 / ((‖qJ - p.qWHat m‖ + rW₂ m) ^ 2 + p.HJ ^ 2)) ≤
      p.sigmaSq + (p.K : ℝ) * p.PJ * (p.rho0 / ((‖qJ - p.qWHat m‖ + rW₁ m) ^ 2 + p.HJ ^ 2)) := by
    linarith [mul_le_mul_of_nonneg_left hgJ (mul_nonneg (Nat.cast_nonneg p.K) hp.pj_nonneg)]
  have h1_nonneg : 0 ≤ p.sigmaSq +
      (p.K : ℝ) * p.PJ * (p.rho0 / ((‖qJ - p.qWHat m‖ + rW₂ m) ^ 2 + p.HJ ^ 2)) := by
    have hrho := hp.rho0_pos.le; have hpj := hp.pj_nonneg; have hsig := hp.sigmaSq_pos.le
    positivity
  exact slotPowerCap_div_le hGamma le_rfl h1_nonneg h1
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) hdS (mul_nonneg (Nat.cast_nonneg p.K) hp.rho0_pos.le)
/-- `singleAntennaSlotPowerCap` is monotone nonincreasing in warden uncertainty radii $r_m$. -/
theorem singleAntennaSlotPowerCap_antitone_rW {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {rW₁ rW₂ : Fin p.NW → ℝ}
    (hr₁ : ∀ m, 0 ≤ rW₁ m) (hr : ∀ m, rW₁ m ≤ rW₂ m)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    singleAntennaSlotPowerCap (withUncertaintyRadii p rW₂) gammaMax qS qJ m ≤
      singleAntennaSlotPowerCap (withUncertaintyRadii p rW₁) gammaMax qS qJ m := by
  have heq : ∀ rW : Fin p.NW → ℝ,
      multiAntennaSlotPowerCap (withWardenAntennas (withUncertaintyRadii p rW) 1) gammaMax qS qJ m =
        singleAntennaSlotPowerCap (withUncertaintyRadii p rW) gammaMax qS qJ m := fun rW ↦ by
    rw [multiAntennaSlotPowerCap_def, singleAntennaSlotPowerCap_def]
    simp only [Nat.cast_one, one_mul, add_comm]
  rw [← heq rW₂, ← heq rW₁]
  exact multiAntennaSlotPowerCap_antitone_rW
    (admissible_withParams hp le_rfl hp.pj_nonneg hp.rW_nonneg) hGamma hr₁ hr qS qJ m
/-- `maxSingleAntennaSlotPower` is monotone nonincreasing in warden uncertainty radii $r_m$. -/
theorem maxSingleAntennaSlotPower_antitone_rW {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {rW₁ rW₂ : Fin p.NW → ℝ}
    (hr₁ : ∀ m, 0 ≤ rW₁ m) (hr : ∀ m, rW₁ m ≤ rW₂ m)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxSingleAntennaSlotPower (withUncertaintyRadii p rW₂) gammaMax qS qJ ≤
      maxSingleAntennaSlotPower (withUncertaintyRadii p rW₁) gammaMax qS qJ :=
  fold_min_le_fold_min Finset.univ le_rfl fun m _ ↦
    singleAntennaSlotPowerCap_antitone_rW hp hGamma hr₁ hr qS qJ m
/-- `maxMultiAntennaSlotPower` is monotone nonincreasing in warden uncertainty radii $r_m$. -/
theorem maxMultiAntennaSlotPower_antitone_rW {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {rW₁ rW₂ : Fin p.NW → ℝ}
    (hr₁ : ∀ m, 0 ≤ rW₁ m) (hr : ∀ m, rW₁ m ≤ rW₂ m)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxMultiAntennaSlotPower (withUncertaintyRadii p rW₂) gammaMax qS qJ ≤
      maxMultiAntennaSlotPower (withUncertaintyRadii p rW₁) gammaMax qS qJ :=
  fold_min_le_fold_min Finset.univ le_rfl fun m _ ↦
    multiAntennaSlotPowerCap_antitone_rW hp hGamma hr₁ hr qS qJ m
/-- Global optimal value of the single-antenna problem is monotone nonincreasing in warden
uncertainty radii $r_m$. -/
theorem sSup_singleAntenna_antitone_rW {p : AerialCovertParams} (hp : p.Admissible)
    {rW₁ rW₂ : Fin p.NW → ℝ} (hr₁ : ∀ m, 0 ≤ rW₁ m) (hr : ∀ m, rW₁ m ≤ rW₂ m) (gammaMax : ℝ)
    (hNE : {pl | FeasibleThresholdP1 (withUncertaintyRadii p rW₂)
      (singleAntennaWardenSinr (withUncertaintyRadii p rW₂)) gammaMax pl}.Nonempty) :
    sSup (minAvgCovertRate (withUncertaintyRadii p rW₂) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withUncertaintyRadii p rW₂)
          (singleAntennaWardenSinr (withUncertaintyRadii p rW₂)) gammaMax pl}) ≤
      sSup (minAvgCovertRate (withUncertaintyRadii p rW₁) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withUncertaintyRadii p rW₁)
          (singleAntennaWardenSinr (withUncertaintyRadii p rW₁)) gammaMax pl}) := by
  refine sSup_minAvgCovertRate_le_withParams hp
    (admissible_withParams hp hp.one_le_k hp.pj_nonneg hr₁) _ _ hNE ?_ (fun _ h ↦ h.1.1)
  rintro plan ⟨hValid, hCov⟩
  refine ⟨hValid, fun m n qW hqW ↦ hCov m n qW ?_⟩
  rw [mem_wardenUncertaintyDisk_iff] at hqW ⊢
  exact hqW.trans (pow_le_pow_left₀ (hr₁ m) (hr m) 2)
/-- Global optimal value of the multi-antenna problem is monotone nonincreasing in warden
uncertainty radii $r_m$. -/
theorem sSup_multiAntenna_antitone_rW {p : AerialCovertParams} (hp : p.Admissible)
    {rW₁ rW₂ : Fin p.NW → ℝ} (hr₁ : ∀ m, 0 ≤ rW₁ m) (hr : ∀ m, rW₁ m ≤ rW₂ m) (gammaMax : ℝ)
    (hNE : {pl | FeasibleThresholdP1 (withUncertaintyRadii p rW₂)
      (multiAntennaWardenSinr (withUncertaintyRadii p rW₂)) gammaMax pl}.Nonempty) :
    sSup (minAvgCovertRate (withUncertaintyRadii p rW₂) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withUncertaintyRadii p rW₂)
          (multiAntennaWardenSinr (withUncertaintyRadii p rW₂)) gammaMax pl}) ≤
      sSup (minAvgCovertRate (withUncertaintyRadii p rW₁) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withUncertaintyRadii p rW₁)
          (multiAntennaWardenSinr (withUncertaintyRadii p rW₁)) gammaMax pl}) := by
  refine sSup_minAvgCovertRate_le_withParams hp
    (admissible_withParams hp hp.one_le_k hp.pj_nonneg hr₁) _ _ hNE ?_ (fun _ h ↦ h.1.1)
  rintro plan ⟨hValid, hCov⟩
  refine ⟨hValid, fun m n qW hqW ↦ hCov m n qW ?_⟩
  rw [mem_wardenUncertaintyDisk_iff] at hqW ⊢
  exact hqW.trans (pow_le_pow_left₀ (hr₁ m) (hr m) 2)

/-- `multiAntennaSlotPowerCap` is monotone nonincreasing in warden antenna count $K \ge 1$. -/
theorem multiAntennaSlotPowerCap_antitone_K {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    multiAntennaSlotPowerCap (withWardenAntennas p K₂) gammaMax qS qJ m ≤
      multiAntennaSlotPowerCap (withWardenAntennas p K₁) gammaMax qS qJ m := by
  rw [multiAntennaSlotPowerCap_def, multiAntennaSlotPowerCap_def]
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_le : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hK
  rw [div_le_div_iff₀ (mul_pos hK₂_pos hp.rho0_pos) (mul_pos hK₁_pos hp.rho0_pos)]
  set gJ : ℝ := p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)
  set dS : ℝ := (max 0 (‖qS - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2
  have hgJ : 0 ≤ gJ := by dsimp only [gJ]; have hrho := hp.rho0_pos.le; positivity
  have hdS : 0 ≤ dS := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsig : 0 ≤ p.sigmaSq := hp.sigmaSq_pos.le; have hpj : 0 ≤ p.PJ := hp.pj_nonneg
  have hfac : 0 ≤ gammaMax * dS * p.rho0 := mul_nonneg (mul_nonneg hGamma hdS) hp.rho0_pos.le
  have hlin : (p.sigmaSq + (K₂ : ℝ) * p.PJ * gJ) * (K₁ : ℝ) ≤
      (p.sigmaSq + (K₁ : ℝ) * p.PJ * gJ) * (K₂ : ℝ) := by nlinarith
  calc gammaMax * (p.sigmaSq + (K₂ : ℝ) * p.PJ * gJ) * dS * ((K₁ : ℝ) * p.rho0)
      = (gammaMax * dS * p.rho0) * ((p.sigmaSq + (K₂ : ℝ) * p.PJ * gJ) * (K₁ : ℝ)) := by ring
    _ ≤ (gammaMax * dS * p.rho0) * ((p.sigmaSq + (K₁ : ℝ) * p.PJ * gJ) * (K₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left hlin hfac
    _ = gammaMax * (p.sigmaSq + (K₁ : ℝ) * p.PJ * gJ) * dS * ((K₂ : ℝ) * p.rho0) := by ring
/-- `multiAntennaSlotPowerCap` is strictly decreasing in warden antenna count $K \ge 1$ whenever
`gammaMax > 0`. -/
theorem multiAntennaSlotPowerCap_strictAnti_K {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ < K₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    multiAntennaSlotPowerCap (withWardenAntennas p K₂) gammaMax qS qJ m <
      multiAntennaSlotPowerCap (withWardenAntennas p K₁) gammaMax qS qJ m := by
  rw [multiAntennaSlotPowerCap_def, multiAntennaSlotPowerCap_def]
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_lt : (K₁ : ℝ) < (K₂ : ℝ) := Nat.cast_lt.mpr hK
  rw [div_lt_div_iff₀ (mul_pos hK₂_pos hp.rho0_pos) (mul_pos hK₁_pos hp.rho0_pos)]
  set gJ : ℝ := p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)
  set dS : ℝ := (max 0 (‖qS - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2
  have hdS_pos : 0 < dS := by
    dsimp only [dS]
    linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg (max 0 (‖qS - p.qWHat m‖ - p.rW m))]
  have hfac_pos : 0 < gammaMax * dS * p.rho0 := mul_pos (mul_pos hGamma hdS_pos) hp.rho0_pos
  have hlin : (p.sigmaSq + (K₂ : ℝ) * p.PJ * gJ) * (K₁ : ℝ) <
      (p.sigmaSq + (K₁ : ℝ) * p.PJ * gJ) * (K₂ : ℝ) := by
    have hsig_lt : p.sigmaSq * (K₁ : ℝ) < p.sigmaSq * (K₂ : ℝ) :=
      mul_lt_mul_of_pos_left hK_lt hp.sigmaSq_pos
    linarith [show (K₂ : ℝ) * p.PJ * gJ * (K₁ : ℝ) = (K₁ : ℝ) * p.PJ * gJ * (K₂ : ℝ) by ring]
  calc gammaMax * (p.sigmaSq + (K₂ : ℝ) * p.PJ * gJ) * dS * ((K₁ : ℝ) * p.rho0)
      = (gammaMax * dS * p.rho0) * ((p.sigmaSq + (K₂ : ℝ) * p.PJ * gJ) * (K₁ : ℝ)) := by ring
    _ < (gammaMax * dS * p.rho0) * ((p.sigmaSq + (K₁ : ℝ) * p.PJ * gJ) * (K₂ : ℝ)) :=
        mul_lt_mul_of_pos_left hlin hfac_pos
    _ = gammaMax * (p.sigmaSq + (K₁ : ℝ) * p.PJ * gJ) * dS * ((K₂ : ℝ) * p.rho0) := by ring
/-- `maxMultiAntennaSlotPower` is monotone nonincreasing in warden antenna count $K \ge 1$. -/
theorem maxMultiAntennaSlotPower_antitone_K {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxMultiAntennaSlotPower (withWardenAntennas p K₂) gammaMax qS qJ ≤
      maxMultiAntennaSlotPower (withWardenAntennas p K₁) gammaMax qS qJ :=
  fold_min_le_fold_min Finset.univ le_rfl fun m _ ↦
    multiAntennaSlotPowerCap_antitone_K hp hGamma hK₁ hK qS qJ m
/-- For any fixed SINR threshold `gammaMax ≥ 0` and $K \ge 1$, the multi-antenna per-warden power
cap never exceeds the single-antenna per-warden power cap. -/
theorem multiAntennaSlotPowerCap_le_singleAntennaSlotPowerCap {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) (m : Fin p.NW) :
    multiAntennaSlotPowerCap p gammaMax qS qJ m ≤ singleAntennaSlotPowerCap p gammaMax qS qJ m := by
  rw [← multiAntennaSlotPowerCap_withWardenAntennas_one]
  exact multiAntennaSlotPowerCap_antitone_K hp hGamma le_rfl hp.one_le_k qS qJ m
/-- For any fixed SINR threshold `gammaMax ≥ 0` and $K \ge 1$, `maxMultiAntennaSlotPower` never
exceeds `maxSingleAntennaSlotPower`. -/
theorem maxMultiAntennaSlotPower_le_maxSingleAntennaSlotPower {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax)
    (qS qJ : EuclideanSpace ℝ (Fin 2)) :
    maxMultiAntennaSlotPower p gammaMax qS qJ ≤ maxSingleAntennaSlotPower p gammaMax qS qJ :=
  fold_min_le_fold_min Finset.univ le_rfl fun m _ ↦
    multiAntennaSlotPowerCap_le_singleAntennaSlotPowerCap hp hGamma qS qJ m
/-- Achievable minimum covert rate of `multiAntennaMaxPowerPlan` decreases with $K \ge 1$. -/
theorem minAvgCovertRate_multiAntennaMaxPowerPlan_antitone_K {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma0 : 0 ≤ gammaMax)
    {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂)
    (qS qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)) :
    minAvgCovertRate (withWardenAntennas p K₂) hp.nu_pos
        (multiAntennaMaxPowerPlan (withWardenAntennas p K₂) gammaMax qS qJ) ≤
      minAvgCovertRate (withWardenAntennas p K₁) hp.nu_pos
        (multiAntennaMaxPowerPlan (withWardenAntennas p K₁) gammaMax qS qJ) :=
  minAvgCovertRate_le_withParams hp _ _
    (fun n ↦ maxMultiAntennaSlotPower_nonneg
      (admissible_withParams hp (hK₁.trans hK) hp.pj_nonneg hp.rW_nonneg) hGamma0 (qS n) (qJ n))
    (fun n ↦ maxMultiAntennaSlotPower_antitone_K hp hGamma0 hK₁ hK (qS n) (qJ n)) (fun _ ↦ rfl)
/-- Global optimal value of the multi-antenna problem decreases with warden antenna count $K$. -/
theorem sSup_multiAntenna_antitone_K {p : AerialCovertParams} (hp : p.Admissible)
    {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (gammaMax : ℝ)
    (hNE : {pl | FeasibleThresholdP1 (withWardenAntennas p K₂)
      (multiAntennaWardenSinr (withWardenAntennas p K₂)) gammaMax pl}.Nonempty) :
    sSup (minAvgCovertRate (withWardenAntennas p K₂) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withWardenAntennas p K₂)
          (multiAntennaWardenSinr (withWardenAntennas p K₂)) gammaMax pl}) ≤
      sSup (minAvgCovertRate (withWardenAntennas p K₁) hp.nu_pos ''
        {pl | FeasibleThresholdP1 (withWardenAntennas p K₁)
          (multiAntennaWardenSinr (withWardenAntennas p K₁)) gammaMax pl}) := by
  refine sSup_minAvgCovertRate_le_withParams hp
    (admissible_withParams hp hK₁ hp.pj_nonneg hp.rW_nonneg) _ _ hNE ?_ (fun _ h ↦ h.1.1)
  rintro plan ⟨hValid, hCov⟩
  refine ⟨hValid, fun m n qW hqW ↦ le_trans ?_ (hCov m n qW hqW)⟩
  rw [multiAntennaWardenSinr_eq, multiAntennaWardenSinr_eq, hSW_def, hSW_def, hJW_def, hJW_def]
  simp only [UavControlPlan.castNt, Fin.cast_refl, id_eq]
  exact sinr_K_PJ_le hp.sigmaSq_pos (Nat.cast_nonneg _) (Nat.cast_le.mpr hK) hp.pj_nonneg le_rfl
    (hValid.1 n).1 (sq_nonneg _) (sq_nonneg _)
/-- Global optimal value of the multi-antenna problem (with Pinsker threshold $\gamma_{\max,2}$)
never exceeds that of the single-antenna problem (with exact threshold $\gamma_{\max,1}$). -/
theorem sSup_multiAntenna_le_sSup_singleAntenna {p : AerialCovertParams} (hp : p.Admissible)
    (heps0 : 0 < p.eps) (heps1 : p.eps < 1)
    (hNE : {pl | FeasibleThresholdP1 p (multiAntennaWardenSinr p)
      (gammaMax2 p.I p.eps) pl}.Nonempty) :
    sSup (minAvgCovertRate p hp.nu_pos ''
        {pl | FeasibleThresholdP1 p (multiAntennaWardenSinr p) (gammaMax2 p.I p.eps) pl}) ≤
      sSup (minAvgCovertRate p hp.nu_pos ''
        {pl | FeasibleThresholdP1 p (singleAntennaWardenSinr p) (gammaMax1 p.I p.eps) pl}) := by
  refine sSup_minAvgCovertRate_le_of_subset hp hNE ?_ (fun _ h ↦ h.1.1)
  rintro plan ⟨hValid, hCov⟩
  refine ⟨hValid, fun m n qW hqW ↦ ?_⟩
  exact (singleAntennaWardenSinr_le_multiAntennaWardenSinr hp (hValid.1 n).1 qW).trans
    ((hCov m n qW hqW).trans (gammaMax2_le_gammaMax1 hp.one_le_i heps0 heps1))

/-- Global optimal value of the multi-antenna Pinsker problem `FeasiblePinskerP1` never exceeds
that of the single-antenna exact-DEP problem. -/
theorem sSup_feasiblePinskerP1_le_sSup_exactDep_singleAntenna {p : AerialCovertParams}
    (hp : p.Admissible) (heps0 : 0 < p.eps) (heps1 : p.eps < 1)
    (hNE : {pl | FeasiblePinskerP1 p pl}.Nonempty) :
    sSup (minAvgCovertRate p hp.nu_pos '' {pl | FeasiblePinskerP1 p pl}) ≤
      sSup (minAvgCovertRate p hp.nu_pos ''
        {pl | FeasibleExactDepP1 p
          (fun pl qW n ↦ singleAntennaDep p.I
            (singleAntennaNoiseVar0 p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)
            (singleAntennaNoiseVar1 (pl.PS n) ((hSW p qW (pl.qS n)) ^ 2)
              p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)) pl}) := by
  have hSetM : {pl | FeasiblePinskerP1 p pl} =
      {pl | FeasibleThresholdP1 p (multiAntennaWardenSinr p) (gammaMax2 p.I p.eps) pl} :=
    Set.ext fun pl ↦ feasiblePinskerP1_multiAntenna_iff_threshold hp heps0 pl
  have hSetS : {pl | FeasibleExactDepP1 p
      (fun pl qW n ↦ singleAntennaDep p.I
        (singleAntennaNoiseVar0 p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)
        (singleAntennaNoiseVar1 (pl.PS n) ((hSW p qW (pl.qS n)) ^ 2)
          p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)) pl} =
      {pl | FeasibleThresholdP1 p (singleAntennaWardenSinr p) (gammaMax1 p.I p.eps) pl} :=
    Set.ext fun pl ↦ feasibleExactDepP1_singleAntenna_iff_threshold hp heps0 heps1 pl
  rw [hSetM, hSetS]
  exact sSup_multiAntenna_le_sSup_singleAntenna hp heps0 heps1 (hSetM ▸ hNE)

end Papers.arxiv_2310_13932
