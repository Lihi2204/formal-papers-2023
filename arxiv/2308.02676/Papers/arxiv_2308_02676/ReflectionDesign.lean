module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodan Shao, Rui Zhang, "Target-Mounted
   Intelligent Reflecting Surface for Secure Wireless Sensing", arXiv:2308.02676 (v1),
   https://arxiv.org/abs/2308.02676. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2308_02676.ChannelAndSignal

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# IRS Reflection Design and Penalty Dual Decomposition

Formalizes Section IV (Short-Term IRS Reflection Design, Long-Term IRS Reflection Design, and
PDD-based Algorithm) of Xiaodan Shao and Rui Zhang, "Target-Mounted Intelligent Reflecting Surface
for Secure Wireless Sensing" (`arXiv:2308.02676v1`).

## Main declarations

- `IsUnitModulus`, `IsSubUnitModulus`, `IsGlobalMax`: unit-modulus constraint $|\theta_n| = 1$,
  relaxed unit-disk constraint $|\theta_n| \le 1$, and global optimality predicate.
- `FeasibleP1`–`FeasibleP5`, `objP1`–`objP5`: feasible sets and objective functions for
  $(\mathcal{P}_1)$–$(\mathcal{P}_5)$ (`(38)`–`(43)`), with strict $P_{U,\min} > 0$ guards.
- `feasibleP5_isCompact`, `exists_globalMax_P5`, `exists_globalMax_P1`–`exists_globalMax_P4`:
  existence of global maximizers whenever feasible sets are nonempty via compactness of the unit
  torus and continuity of the quadratic objective.
- `longTerm_energy_le_shortTerm_energy` and `longTerm_energy_eq_shortTerm_energy_of_full_overlap`:
  upper bound `(42)` (`\eqref{eq}`) showing that long-term IRS reflection energy at LRS never
  exceeds short-term IRS reflection energy, with equality when $t_o = t_L = t_U \ge 0$, plus a
  non-degenerate joint witness `nondegenerate_shortTerm_vs_longTerm_witness`.
- `P1_equiv_P5`–`P4_equiv_P5`: unified reformulation of $(\mathcal{P}_1)$–$(\mathcal{P}_4)$ as
  instances of $(\mathcal{P}_5)$.
- `FeasibleP6`, `P5_equiv_P6`, `FeasibleP9`, `convex_feasibleP9`, `convexOn_pddSurrogateObj`:
  variable-splitting equivalence $(\mathcal{P}_5) \leftrightarrow (\mathcal{P}_6)$ (`(44)`),
  relaxed convex feasible set of $(\mathcal{P}_8)$/$(\mathcal{P}_9)$ (`(46)`/`(48)`), and joint
  convexity of subproblem $(\mathcal{P}_9)$ for $\rho > 0$.
- `taylor_lower_bound_sq` and `pddInnerObj_le_pddSurrogateObj`: first-order Taylor lower bound
  `(47)` (`\eqref{taylor1}`) and majorization-minimization inequality for $(\mathcal{P}_9)$.
- `unitModulusProj` and `pddVarthetaUpdate_optimal`: closed-form unit-modulus projection `(50)`
  (`\eqref{vn}`) solving subproblem $(\mathcal{P}_{10})$ (`(49)`).

## Source correspondence

- Short-term problems $(\mathcal{P}_1)$–$(\mathcal{P}_3)$: `(38a)`–`(40c)`
  (Section IV.A, `ISAC_Mag_1.tex:397-443`).
- Long-term problem $(\mathcal{P}_4)$ and energy inequality `(42)`: `(41a)`–`(42)`
  (Section IV.B, `ISAC_Mag_1.tex:445-476`).
- Unified problem $(\mathcal{P}_5)$ and PDD subproblems $(\mathcal{P}_6)$–$(\mathcal{P}_{10})$:
  `(43a)`–`(51)` (Section IV.B–IV.C, `ISAC_Mag_1.tex:478-582`).
-/

public section

namespace Papers.arxiv_2308_02676

open Matrix Complex Real
open scoped Kronecker Matrix

/-! ### Optimization Problems (P1)-(P5) -/

/-- Unit-modulus constraint $|\theta_n| = 1$ on all IRS reflecting elements. -/
@[expose] def IsUnitModulus {ι : Type*} (theta : Matrix ι (Fin 1 × Fin 1) ℂ) : Prop :=
  ∀ n, ‖theta n (0, 0)‖ = 1

/-- Relaxed unit-disk constraint $|\theta_n| \le 1$ on all IRS reflecting elements for
PDD subproblems $(\mathcal{P}_7)$–$(\mathcal{P}_9)$. -/
@[expose] def IsSubUnitModulus {ι : Type*} (theta : Matrix ι (Fin 1 × Fin 1) ℂ) : Prop :=
  ∀ n, ‖theta n (0, 0)‖ ≤ 1

lemma isUnitModulus_implies_isSubUnitModulus {ι : Type*}
    {theta : Matrix ι (Fin 1 × Fin 1) ℂ} (ht : IsUnitModulus theta) :
    IsSubUnitModulus theta :=
  fun n ↦ (ht n).le

/-- Global maximization optimality predicate over a feasible set. -/
@[expose] def IsGlobalMax {ι : Type*} (Feas : Matrix ι (Fin 1 × Fin 1) ℂ → Prop)
    (obj : Matrix ι (Fin 1 × Fin 1) ℂ → ℝ)
    (thetaOpt : Matrix ι (Fin 1 × Fin 1) ℂ) : Prop :=
  Feas thetaOpt ∧ ∀ theta, Feas theta → obj theta ≤ obj thetaOpt

/-- Feasible set of short-term Case 1 problem $(\mathcal{P}_1)$ (`(38b)`–`(38c)`),
requiring positive minimum URS transmit power $0 < P_{U,\min}$. -/
def FeasibleP1 {Nx Ny : ℕ} (Q_LS Q_US P_U_min gamma : ℝ)
    (v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) : Prop :=
  0 < P_U_min ∧ IsUnitModulus theta ∧
    (Q_LS * Q_US / P_U_min) * ‖(vᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma

lemma feasibleP1_def {Nx Ny : ℕ} (Q_LS Q_US P_U_min gamma : ℝ)
    (v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    FeasibleP1 Q_LS Q_US P_U_min gamma v theta ↔
      0 < P_U_min ∧ IsUnitModulus theta ∧
        (Q_LS * Q_US / P_U_min) * ‖(vᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma := by
  delta FeasibleP1; exact Iff.rfl

/-- Objective function of short-term Case 1 problem $(\mathcal{P}_1)$ (`(38a)`). -/
noncomputable def objP1 {Nx Ny : ℕ} (Q_LS : ℝ)
    (u theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) : ℝ :=
  Q_LS ^ 2 * ‖(uᴴ * theta) (0, 0) (0, 0)‖ ^ 2

lemma objP1_def {Nx Ny : ℕ} (Q_LS : ℝ)
    (u theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    objP1 Q_LS u theta = Q_LS ^ 2 * ‖(uᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  delta objP1; rfl

/-- Feasible set of short-term Case 2 problem $(\mathcal{P}_2)$ (`(39b)`–`(39c)`),
requiring positive minimum URS transmit power $0 < P_{U,\min}$. -/
def FeasibleP2 {Nx Ny : ℕ} (Q_US P_U_min gamma : ℝ)
    (g theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) : Prop :=
  0 < P_U_min ∧ IsUnitModulus theta ∧
    (Q_US ^ 2 / P_U_min) * ‖(gᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma

lemma feasibleP2_def {Nx Ny : ℕ} (Q_US P_U_min gamma : ℝ)
    (g theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    FeasibleP2 Q_US P_U_min gamma g theta ↔
      0 < P_U_min ∧ IsUnitModulus theta ∧
        (Q_US ^ 2 / P_U_min) * ‖(gᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma := by
  delta FeasibleP2; exact Iff.rfl

/-- Objective function of short-term Case 2 problem $(\mathcal{P}_2)$ (`(39a)`). -/
noncomputable def objP2 {Nx Ny : ℕ} (Q_LS Q_US : ℝ)
    (r theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) : ℝ :=
  Q_LS * Q_US * ‖(rᴴ * theta) (0, 0) (0, 0)‖ ^ 2

lemma objP2_def {Nx Ny : ℕ} (Q_LS Q_US : ℝ)
    (r theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    objP2 Q_LS Q_US r theta = Q_LS * Q_US * ‖(rᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  delta objP2; rfl

/-- Feasible set of short-term Case 3 problem $(\mathcal{P}_3)$ (`(40b)`–`(40c)`),
requiring positive minimum URS transmit power $0 < P_{U,\min}$. -/
def FeasibleP3 {Nx Ny : ℕ} (Q_LS Q_US P_U_min gamma : ℝ)
    (g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) : Prop :=
  0 < P_U_min ∧ IsUnitModulus theta ∧
    (Q_US ^ 2 / P_U_min) * ‖(gᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
      (Q_LS * Q_US / P_U_min) * ‖(vᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma

lemma feasibleP3_def {Nx Ny : ℕ} (Q_LS Q_US P_U_min gamma : ℝ)
    (g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    FeasibleP3 Q_LS Q_US P_U_min gamma g v theta ↔
      0 < P_U_min ∧ IsUnitModulus theta ∧
        (Q_US ^ 2 / P_U_min) * ‖(gᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
          (Q_LS * Q_US / P_U_min) * ‖(vᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma := by
  delta FeasibleP3; exact Iff.rfl

/-- Objective function of short-term Case 3 problem $(\mathcal{P}_3)$ (`(40a)`). -/
noncomputable def objP3 {Nx Ny : ℕ} (Q_LS Q_US : ℝ)
    (u r theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) : ℝ :=
  Q_LS ^ 2 * ‖(uᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
    Q_LS * Q_US * ‖(rᴴ * theta) (0, 0) (0, 0)‖ ^ 2

lemma objP3_def {Nx Ny : ℕ} (Q_LS Q_US : ℝ)
    (u r theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    objP3 Q_LS Q_US u r theta =
      Q_LS ^ 2 * ‖(uᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
        Q_LS * Q_US * ‖(rᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  delta objP3; rfl

/-- Feasible set of long-term problem $(\mathcal{P}_4)$ (`(41b)`–`(41c)`),
requiring positive minimum URS transmit power $0 < P_{U,\min}$. -/
def FeasibleP4 {Nx Ny : ℕ} (Q_LS Q_US P_U_min gamma : ℝ)
    (g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) : Prop :=
  0 < P_U_min ∧ IsUnitModulus theta ∧
    (Q_US ^ 2 / P_U_min) * ‖(gᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
      (Q_LS * Q_US / P_U_min) * ‖(vᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma

lemma feasibleP4_def {Nx Ny : ℕ} (Q_LS Q_US P_U_min gamma : ℝ)
    (g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    FeasibleP4 Q_LS Q_US P_U_min gamma g v theta ↔
      0 < P_U_min ∧ IsUnitModulus theta ∧
        (Q_US ^ 2 / P_U_min) * ‖(gᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
          (Q_LS * Q_US / P_U_min) * ‖(vᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma := by
  delta FeasibleP4; exact Iff.rfl

/-- Objective function of long-term problem $(\mathcal{P}_4)$ (`(41a)`). -/
noncomputable def objP4 {Nx Ny : ℕ} (tL tU Q_LS Q_US : ℝ)
    (u r theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) : ℝ :=
  tL * Q_LS ^ 2 * ‖(uᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
    tU * Q_LS * Q_US * ‖(rᴴ * theta) (0, 0) (0, 0)‖ ^ 2

lemma objP4_def {Nx Ny : ℕ} (tL tU Q_LS Q_US : ℝ)
    (u r theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    objP4 tL tU Q_LS Q_US u r theta =
      tL * Q_LS ^ 2 * ‖(uᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
        tU * Q_LS * Q_US * ‖(rᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  delta objP4; rfl

/-- Feasible set of unified problem $(\mathcal{P}_5)$ (`(43b)`–`(43c)`). -/
def FeasibleP5 {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ theta : Matrix ι (Fin 1 × Fin 1) ℂ) : Prop :=
  IsUnitModulus theta ∧
    ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma

lemma feasibleP5_def {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ theta : Matrix ι (Fin 1 × Fin 1) ℂ) :
    FeasibleP5 gamma h₁ h₂ theta ↔
      IsUnitModulus theta ∧
        ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma := by
  delta FeasibleP5; exact Iff.rfl

/-- Objective function of unified problem $(\mathcal{P}_5)$ (`(43a)`). -/
noncomputable def objP5 {ι : Type*} [Fintype ι]
    (q₁ q₂ theta : Matrix ι (Fin 1 × Fin 1) ℂ) : ℝ :=
  ‖(q₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(q₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2

lemma objP5_def {ι : Type*} [Fintype ι]
    (q₁ q₂ theta : Matrix ι (Fin 1 × Fin 1) ℂ) :
    objP5 q₁ q₂ theta =
      ‖(q₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(q₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  delta objP5; rfl

/-! ### Short-Term vs. Long-Term Energy Comparison -/

/-- Any feasible reflection vector for $(\mathcal{P}_4)$ is feasible for $(\mathcal{P}_1)$. -/
lemma feasibleP4_implies_feasibleP1 {Nx Ny : ℕ} {Q_LS Q_US P_U_min gamma : ℝ}
    {g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ}
    (h : FeasibleP4 Q_LS Q_US P_U_min gamma g v theta) :
    FeasibleP1 Q_LS Q_US P_U_min gamma v theta := by
  rcases h with ⟨hPU, hmod, hle⟩
  refine ⟨hPU, hmod, ?_⟩
  have hnonneg : 0 ≤ (Q_US ^ 2 / P_U_min) * ‖(gᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
    positivity
  linarith

/-- Any feasible reflection vector for $(\mathcal{P}_4)$ is feasible for $(\mathcal{P}_2)$
when $Q_{LS}, Q_{US} \ge 0$. -/
lemma feasibleP4_implies_feasibleP2 {Nx Ny : ℕ} {Q_LS Q_US P_U_min gamma : ℝ}
    (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US)
    {g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ}
    (h : FeasibleP4 Q_LS Q_US P_U_min gamma g v theta) :
    FeasibleP2 Q_US P_U_min gamma g theta := by
  rcases h with ⟨hPU, hmod, hle⟩
  refine ⟨hPU, hmod, ?_⟩
  have hnonneg : 0 ≤ (Q_LS * Q_US / P_U_min) * ‖(vᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
    positivity
  linarith

/-- Long-term problem $(\mathcal{P}_4)$ and short-term Case 3 problem $(\mathcal{P}_3)$ share
the exact same feasible set. -/
lemma feasibleP4_iff_feasibleP3 {Nx Ny : ℕ} (Q_LS Q_US P_U_min gamma : ℝ)
    (g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    FeasibleP4 Q_LS Q_US P_U_min gamma g v theta ↔
      FeasibleP3 Q_LS Q_US P_U_min gamma g v theta :=
  Iff.rfl

/-- Maximum LRS received signal energy with long-term IRS reflection is upper-bounded by that
with short-term IRS reflection (`(42)`, `\eqref{eq}`, Section IV.B). -/
theorem longTerm_energy_le_shortTerm_energy {Nx Ny : ℕ}
    {tL tU t_o Q_LS Q_US P_U_min gamma : ℝ}
    (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US)
    (hto : 0 ≤ t_o) (htoL : t_o ≤ tL) (htoU : t_o ≤ tU)
    {u r g v theta0 theta1 theta2 theta3 : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ}
    (h0 : FeasibleP4 Q_LS Q_US P_U_min gamma g v theta0)
    (h1 : IsGlobalMax (FeasibleP1 Q_LS Q_US P_U_min gamma v) (objP1 Q_LS u) theta1)
    (h2 : IsGlobalMax (FeasibleP2 Q_US P_U_min gamma g) (objP2 Q_LS Q_US r) theta2)
    (h3 : IsGlobalMax (FeasibleP3 Q_LS Q_US P_U_min gamma g v) (objP3 Q_LS Q_US u r) theta3) :
    objP4 tL tU Q_LS Q_US u r theta0 ≤
      (tL - t_o) * objP1 Q_LS u theta1 +
        (tU - t_o) * objP2 Q_LS Q_US r theta2 +
        t_o * objP3 Q_LS Q_US u r theta3 := by
  have hb1 : objP1 Q_LS u theta0 ≤ objP1 Q_LS u theta1 :=
    h1.2 theta0 (feasibleP4_implies_feasibleP1 h0)
  have hb2 : objP2 Q_LS Q_US r theta0 ≤ objP2 Q_LS Q_US r theta2 :=
    h2.2 theta0 (feasibleP4_implies_feasibleP2 hQL hQU h0)
  have hb3 : objP3 Q_LS Q_US u r theta0 ≤ objP3 Q_LS Q_US u r theta3 :=
    h3.2 theta0 ((feasibleP4_iff_feasibleP3 Q_LS Q_US P_U_min gamma g v theta0).mp h0)
  have hsplit : objP4 tL tU Q_LS Q_US u r theta0 =
      (tL - t_o) * objP1 Q_LS u theta0 +
        (tU - t_o) * objP2 Q_LS Q_US r theta0 +
        t_o * objP3 Q_LS Q_US u r theta0 := by
    simp only [objP4, objP1, objP2, objP3]
    ring
  rw [hsplit]
  have hm1 : (tL - t_o) * objP1 Q_LS u theta0 ≤ (tL - t_o) * objP1 Q_LS u theta1 :=
    mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr htoL)
  have hm2 : (tU - t_o) * objP2 Q_LS Q_US r theta0 ≤ (tU - t_o) * objP2 Q_LS Q_US r theta2 :=
    mul_le_mul_of_nonneg_left hb2 (sub_nonneg.mpr htoU)
  have hm3 : t_o * objP3 Q_LS Q_US u r theta0 ≤ t_o * objP3 Q_LS Q_US u r theta3 :=
    mul_le_mul_of_nonneg_left hb3 hto
  linarith

/-- Equality holds in `(42)` (`\eqref{eq}`) when the LRS and URS pulses have equal duration
and are completely overlapped ($t_o = t_L = t_U \ge 0$). -/
theorem longTerm_energy_eq_shortTerm_energy_of_full_overlap {Nx Ny : ℕ}
    {tL tU t_o Q_LS Q_US P_U_min gamma : ℝ}
    (hto : 0 ≤ t_o) (htoL : t_o = tL) (htoU : t_o = tU)
    {u r g v theta0 theta1 theta2 theta3 : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ}
    (h0 : IsGlobalMax (FeasibleP4 Q_LS Q_US P_U_min gamma g v) (objP4 tL tU Q_LS Q_US u r) theta0)
    (h3 : IsGlobalMax (FeasibleP3 Q_LS Q_US P_U_min gamma g v) (objP3 Q_LS Q_US u r) theta3) :
    objP4 tL tU Q_LS Q_US u r theta0 =
      (tL - t_o) * objP1 Q_LS u theta1 +
        (tU - t_o) * objP2 Q_LS Q_US r theta2 +
        t_o * objP3 Q_LS Q_US u r theta3 := by
  rw [← htoL, ← htoU] at h0 ⊢
  have hscale : ∀ theta, objP4 t_o t_o Q_LS Q_US u r theta = t_o * objP3 Q_LS Q_US u r theta := by
    intro theta
    simp only [objP4, objP3]
    ring
  have hle1 : objP4 t_o t_o Q_LS Q_US u r theta3 ≤ objP4 t_o t_o Q_LS Q_US u r theta0 :=
    h0.2 theta3 ((feasibleP4_iff_feasibleP3 Q_LS Q_US P_U_min gamma g v theta3).mpr h3.1)
  have hle2 : objP4 t_o t_o Q_LS Q_US u r theta0 ≤ objP4 t_o t_o Q_LS Q_US u r theta3 := by
    rw [hscale theta0, hscale theta3]
    exact mul_le_mul_of_nonneg_left
      (h3.2 theta0 ((feasibleP4_iff_feasibleP3 Q_LS Q_US P_U_min gamma g v theta0).mp h0.1)) hto
  have heq : objP4 t_o t_o Q_LS Q_US u r theta0 = objP4 t_o t_o Q_LS Q_US u r theta3 :=
    le_antisymm hle2 hle1
  rw [heq, hscale theta3]
  ring

/-! ### Unified Reformulation as Problem (P5) and Attainability via Compactness -/

private lemma norm_smul_conjTranspose_mul_sq {ι : Type*} [Fintype ι] (c : ℝ)
    (x theta : Matrix ι (Fin 1 × Fin 1) ℂ) :
    ‖(((c : ℂ) • x)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 =
      c ^ 2 * ‖(xᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  have h : (((c : ℂ) • x)ᴴ * theta) (0, 0) (0, 0) =
      (c : ℂ) * (xᴴ * theta) (0, 0) (0, 0) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_apply, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul]
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Problem $(\mathcal{P}_1)$ is an instance of $(\mathcal{P}_5)$ (`(43a)`–`(43c)`). -/
theorem P1_equiv_P5 {Nx Ny : ℕ} {Q_LS Q_US P_U_min gamma : ℝ}
    (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US) (hPU : 0 < P_U_min)
    (u v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    objP1 Q_LS u theta =
        objP5 ((Real.sqrt (Q_LS ^ 2) : ℂ) • u) 0 theta ∧
      (FeasibleP1 Q_LS Q_US P_U_min gamma v theta ↔
        FeasibleP5 gamma ((Real.sqrt (Q_LS * Q_US / P_U_min) : ℂ) • v) 0 theta) := by
  have h1 : 0 ≤ Q_LS ^ 2 := sq_nonneg Q_LS
  have h2 : 0 ≤ Q_LS * Q_US / P_U_min := by positivity
  simp only [objP1, objP5, FeasibleP1, FeasibleP5, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  rw [norm_smul_conjTranspose_mul_sq, norm_smul_conjTranspose_mul_sq, Real.sq_sqrt h1,
    Real.sq_sqrt h2]
  exact ⟨rfl, ⟨fun h ↦ h.2, fun h ↦ ⟨hPU, h⟩⟩⟩

/-- Problem $(\mathcal{P}_2)$ is an instance of $(\mathcal{P}_5)$ (`(43a)`–`(43c)`). -/
theorem P2_equiv_P5 {Nx Ny : ℕ} {Q_LS Q_US P_U_min gamma : ℝ}
    (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US) (hPU : 0 < P_U_min)
    (r g theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    objP2 Q_LS Q_US r theta =
        objP5 ((Real.sqrt (Q_LS * Q_US) : ℂ) • r) 0 theta ∧
      (FeasibleP2 Q_US P_U_min gamma g theta ↔
        FeasibleP5 gamma ((Real.sqrt (Q_US ^ 2 / P_U_min) : ℂ) • g) 0 theta) := by
  have h1 : 0 ≤ Q_LS * Q_US := mul_nonneg hQL hQU
  have h2 : 0 ≤ Q_US ^ 2 / P_U_min := by positivity
  simp only [objP2, objP5, FeasibleP2, FeasibleP5, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  rw [norm_smul_conjTranspose_mul_sq, norm_smul_conjTranspose_mul_sq, Real.sq_sqrt h1,
    Real.sq_sqrt h2]
  exact ⟨rfl, ⟨fun h ↦ h.2, fun h ↦ ⟨hPU, h⟩⟩⟩

/-- Problem $(\mathcal{P}_3)$ is an instance of $(\mathcal{P}_5)$ (`(43a)`–`(43c)`). -/
theorem P3_equiv_P5 {Nx Ny : ℕ} {Q_LS Q_US P_U_min gamma : ℝ}
    (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US) (hPU : 0 < P_U_min)
    (u r g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    objP3 Q_LS Q_US u r theta =
        objP5 ((Real.sqrt (Q_LS ^ 2) : ℂ) • u) ((Real.sqrt (Q_LS * Q_US) : ℂ) • r) theta ∧
      (FeasibleP3 Q_LS Q_US P_U_min gamma g v theta ↔
        FeasibleP5 gamma ((Real.sqrt (Q_US ^ 2 / P_U_min) : ℂ) • g)
          ((Real.sqrt (Q_LS * Q_US / P_U_min) : ℂ) • v) theta) := by
  have h1 : 0 ≤ Q_LS ^ 2 := sq_nonneg Q_LS
  have h2 : 0 ≤ Q_LS * Q_US := mul_nonneg hQL hQU
  have h3 : 0 ≤ Q_US ^ 2 / P_U_min := by positivity
  have h4 : 0 ≤ Q_LS * Q_US / P_U_min := by positivity
  simp only [objP3, objP5, FeasibleP3, FeasibleP5]
  rw [norm_smul_conjTranspose_mul_sq, norm_smul_conjTranspose_mul_sq,
    norm_smul_conjTranspose_mul_sq, norm_smul_conjTranspose_mul_sq,
    Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3, Real.sq_sqrt h4]
  exact ⟨rfl, ⟨fun h ↦ h.2, fun h ↦ ⟨hPU, h⟩⟩⟩

/-- Problem $(\mathcal{P}_4)$ is an instance of $(\mathcal{P}_5)$ (`(43a)`–`(43c)`). -/
theorem P4_equiv_P5 {Nx Ny : ℕ} {tL tU Q_LS Q_US P_U_min gamma : ℝ}
    (htL : 0 ≤ tL) (htU : 0 ≤ tU) (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US) (hPU : 0 < P_U_min)
    (u r g v theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) :
    objP4 tL tU Q_LS Q_US u r theta =
        objP5 ((Real.sqrt (tL * Q_LS ^ 2) : ℂ) • u)
          ((Real.sqrt (tU * Q_LS * Q_US) : ℂ) • r) theta ∧
      (FeasibleP4 Q_LS Q_US P_U_min gamma g v theta ↔
        FeasibleP5 gamma ((Real.sqrt (Q_US ^ 2 / P_U_min) : ℂ) • g)
          ((Real.sqrt (Q_LS * Q_US / P_U_min) : ℂ) • v) theta) := by
  have h1 : 0 ≤ tL * Q_LS ^ 2 := by positivity
  have h2 : 0 ≤ tU * Q_LS * Q_US := by positivity
  have h3 : 0 ≤ Q_US ^ 2 / P_U_min := by positivity
  have h4 : 0 ≤ Q_LS * Q_US / P_U_min := by positivity
  simp only [objP4, objP5, FeasibleP4, FeasibleP5]
  rw [norm_smul_conjTranspose_mul_sq, norm_smul_conjTranspose_mul_sq,
    norm_smul_conjTranspose_mul_sq, norm_smul_conjTranspose_mul_sq,
    Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3, Real.sq_sqrt h4]
  exact ⟨rfl, ⟨fun h ↦ h.2, fun h ↦ ⟨hPU, h⟩⟩⟩

private lemma isCompact_unitModulus {ι : Type*} :
    IsCompact {theta : Matrix ι (Fin 1 × Fin 1) ℂ | IsUnitModulus theta} := by
  have hm : IsCompact ((Metric.sphere (0 : ℂ) 1).matrix :
      Set (Matrix ι (Fin 1 × Fin 1) ℂ)) := (isCompact_sphere 0 1).matrix
  have hsub : {theta : Matrix ι (Fin 1 × Fin 1) ℂ | IsUnitModulus theta} =
      (Metric.sphere (0 : ℂ) 1).matrix := by
    ext theta
    simp only [Set.mem_ofPred_eq, Set.mem_matrix, Metric.mem_sphere, dist_zero_right, IsUnitModulus]
    constructor
    · intro h i j
      rcases j with ⟨j₁, j₂⟩
      fin_cases j₁; fin_cases j₂
      exact h i
    · intro h i
      exact h i (0, 0)
  rw [hsub]
  exact hm

private lemma continuous_inner_sq {ι : Type*} [Fintype ι] (h : Matrix ι (Fin 1 × Fin 1) ℂ) :
    Continuous (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦ ‖(hᴴ * theta) (0, 0) (0, 0)‖ ^ 2) :=
  (((continuous_const.matrix_mul continuous_id).matrix_elem (0, 0) (0, 0)).norm).pow 2

/-- Continuity of the unified objective `objP5`. -/
lemma continuous_objP5 {ι : Type*} [Fintype ι] (q₁ q₂ : Matrix ι (Fin 1 × Fin 1) ℂ) :
    Continuous (objP5 q₁ q₂) :=
  (continuous_inner_sq q₁).add (continuous_inner_sq q₂)

/-- Compactness of the unified feasible set `{theta | FeasibleP5 gamma h₁ h₂ theta}`. -/
theorem feasibleP5_isCompact {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ : Matrix ι (Fin 1 × Fin 1) ℂ) :
    IsCompact {theta : Matrix ι (Fin 1 × Fin 1) ℂ | FeasibleP5 gamma h₁ h₂ theta} := by
  have hsub : {theta : Matrix ι (Fin 1 × Fin 1) ℂ | FeasibleP5 gamma h₁ h₂ theta} =
      {theta | IsUnitModulus theta} ∩
        {theta | ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
          ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma} := by
    ext theta
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, FeasibleP5]
  rw [hsub]
  refine isCompact_unitModulus.inter_right ?_
  exact isClosed_le ((continuous_inner_sq h₁).add (continuous_inner_sq h₂)) continuous_const

/-- Existence of a global maximizer for $(\mathcal{P}_5)$ whenever its feasible set is
nonempty. -/
theorem exists_globalMax_P5 {ι : Type*} [Fintype ι] (gamma : ℝ)
    (q₁ q₂ h₁ h₂ : Matrix ι (Fin 1 × Fin 1) ℂ)
    (hne : ∃ theta, FeasibleP5 gamma h₁ h₂ theta) :
    ∃ thetaOpt, IsGlobalMax (FeasibleP5 gamma h₁ h₂) (objP5 q₁ q₂) thetaOpt := by
  obtain ⟨theta₀, h0⟩ := hne
  obtain ⟨thetaOpt, hmem, hmax⟩ := (feasibleP5_isCompact gamma h₁ h₂).exists_isMaxOn ⟨theta₀, h0⟩
    (continuous_objP5 q₁ q₂).continuousOn
  exact ⟨thetaOpt, hmem, fun theta ht ↦ hmax ht⟩

/-- Existence of a global maximizer for $(\mathcal{P}_1)$ whenever its feasible set is
nonempty. -/
theorem exists_globalMax_P1 {Nx Ny : ℕ} {Q_LS Q_US P_U_min gamma : ℝ}
    (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US) (hPU : 0 < P_U_min)
    (u v : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ)
    (hne : ∃ theta, FeasibleP1 Q_LS Q_US P_U_min gamma v theta) :
    ∃ thetaOpt, IsGlobalMax (FeasibleP1 Q_LS Q_US P_U_min gamma v) (objP1 Q_LS u) thetaOpt := by
  obtain ⟨theta₀, h0⟩ := hne
  have heq := fun theta ↦ P1_equiv_P5 (gamma := gamma) hQL hQU hPU u v theta
  obtain ⟨thetaOpt, hmem, hmax⟩ := exists_globalMax_P5 gamma ((Real.sqrt (Q_LS ^ 2) : ℂ) • u) 0
    ((Real.sqrt (Q_LS * Q_US / P_U_min) : ℂ) • v) 0 ⟨theta₀, (heq theta₀).2.mp h0⟩
  exact ⟨thetaOpt, (heq thetaOpt).2.mpr hmem, fun theta ht ↦ by
    rw [(heq theta).1, (heq thetaOpt).1]
    exact hmax theta ((heq theta).2.mp ht)⟩

/-- Existence of a global maximizer for $(\mathcal{P}_2)$ whenever its feasible set is
nonempty. -/
theorem exists_globalMax_P2 {Nx Ny : ℕ} {Q_LS Q_US P_U_min gamma : ℝ}
    (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US) (hPU : 0 < P_U_min)
    (r g : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ)
    (hne : ∃ theta, FeasibleP2 Q_US P_U_min gamma g theta) :
    ∃ thetaOpt, IsGlobalMax (FeasibleP2 Q_US P_U_min gamma g) (objP2 Q_LS Q_US r) thetaOpt := by
  obtain ⟨theta₀, h0⟩ := hne
  have heq := fun theta ↦ P2_equiv_P5 (gamma := gamma) hQL hQU hPU r g theta
  obtain ⟨thetaOpt, hmem, hmax⟩ := exists_globalMax_P5 gamma ((Real.sqrt (Q_LS * Q_US) : ℂ) • r) 0
    ((Real.sqrt (Q_US ^ 2 / P_U_min) : ℂ) • g) 0 ⟨theta₀, (heq theta₀).2.mp h0⟩
  exact ⟨thetaOpt, (heq thetaOpt).2.mpr hmem, fun theta ht ↦ by
    rw [(heq theta).1, (heq thetaOpt).1]
    exact hmax theta ((heq theta).2.mp ht)⟩

/-- Existence of a global maximizer for $(\mathcal{P}_3)$ whenever its feasible set is
nonempty. -/
theorem exists_globalMax_P3 {Nx Ny : ℕ} {Q_LS Q_US P_U_min gamma : ℝ}
    (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US) (hPU : 0 < P_U_min)
    (u r g v : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ)
    (hne : ∃ theta, FeasibleP3 Q_LS Q_US P_U_min gamma g v theta) :
    ∃ thetaOpt, IsGlobalMax (FeasibleP3 Q_LS Q_US P_U_min gamma g v) (objP3 Q_LS Q_US u r)
      thetaOpt := by
  obtain ⟨theta₀, h0⟩ := hne
  have heq := fun theta ↦ P3_equiv_P5 (gamma := gamma) hQL hQU hPU u r g v theta
  obtain ⟨thetaOpt, hmem, hmax⟩ := exists_globalMax_P5 gamma ((Real.sqrt (Q_LS ^ 2) : ℂ) • u)
    ((Real.sqrt (Q_LS * Q_US) : ℂ) • r) ((Real.sqrt (Q_US ^ 2 / P_U_min) : ℂ) • g)
    ((Real.sqrt (Q_LS * Q_US / P_U_min) : ℂ) • v) ⟨theta₀, (heq theta₀).2.mp h0⟩
  exact ⟨thetaOpt, (heq thetaOpt).2.mpr hmem, fun theta ht ↦ by
    rw [(heq theta).1, (heq thetaOpt).1]
    exact hmax theta ((heq theta).2.mp ht)⟩

/-- Existence of a global maximizer for $(\mathcal{P}_4)$ whenever its feasible set is
nonempty. -/
theorem exists_globalMax_P4 {Nx Ny : ℕ} {tL tU Q_LS Q_US P_U_min gamma : ℝ}
    (htL : 0 ≤ tL) (htU : 0 ≤ tU) (hQL : 0 ≤ Q_LS) (hQU : 0 ≤ Q_US) (hPU : 0 < P_U_min)
    (u r g v : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ)
    (hne : ∃ theta, FeasibleP4 Q_LS Q_US P_U_min gamma g v theta) :
    ∃ thetaOpt, IsGlobalMax (FeasibleP4 Q_LS Q_US P_U_min gamma g v) (objP4 tL tU Q_LS Q_US u r)
      thetaOpt := by
  obtain ⟨theta₀, h0⟩ := hne
  have heq := fun theta ↦ P4_equiv_P5 (gamma := gamma) htL htU hQL hQU hPU u r g v theta
  obtain ⟨thetaOpt, hmem, hmax⟩ := exists_globalMax_P5 gamma
    ((Real.sqrt (tL * Q_LS ^ 2) : ℂ) • u) ((Real.sqrt (tU * Q_LS * Q_US) : ℂ) • r)
    ((Real.sqrt (Q_US ^ 2 / P_U_min) : ℂ) • g) ((Real.sqrt (Q_LS * Q_US / P_U_min) : ℂ) • v)
    ⟨theta₀, (heq theta₀).2.mp h0⟩
  exact ⟨thetaOpt, (heq thetaOpt).2.mpr hmem, fun theta ht ↦ by
    rw [(heq theta).1, (heq thetaOpt).1]
    exact hmax theta ((heq theta).2.mp ht)⟩

/-- Non-degenerate joint inhabitation witness ($N_x = N_y = 2$, $0 < P_{U,\min}, Q_{LS}, Q_{US}$,
$0 < t_o < t_L, t_U$) satisfying all hypotheses of `longTerm_energy_le_shortTerm_energy` with
guaranteed global maximizers for $(\mathcal{P}_1)$–$(\mathcal{P}_4)$. -/
theorem nondegenerate_shortTerm_vs_longTerm_witness :
    let Nx := 2
    let Ny := 2
    let d := (0.1 : ℝ)
    let lam := (0.2 : ℝ)
    let phiL := (Real.pi / 4 : ℝ)
    let etaL := (0 : ℝ)
    let phiU := (Real.pi / 3 : ℝ)
    let etaU := (Real.pi / 6 : ℝ)
    let Q_LS := (2 : ℝ)
    let Q_US := (3 : ℝ)
    let P_U_min := (1 : ℝ)
    let tL := (3 : ℝ)
    let tU := (4 : ℝ)
    let t_o := (1 : ℝ)
    let u := vecU Nx Ny d lam phiL etaL
    let r := vecR Nx Ny d lam phiL etaL phiU etaU
    let g := vecG Nx Ny d lam phiU etaU
    let v := vecV Nx Ny d lam phiL etaL phiU etaU
    let thetaInit : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ := fun _ _ ↦ 1
    let gamma := (Q_US ^ 2 / P_U_min) * ‖(gᴴ * thetaInit) (0, 0) (0, 0)‖ ^ 2 +
      (Q_LS * Q_US / P_U_min) * ‖(vᴴ * thetaInit) (0, 0) (0, 0)‖ ^ 2
    ∃ theta0 theta1 theta2 theta3,
      IsGlobalMax (FeasibleP4 Q_LS Q_US P_U_min gamma g v) (objP4 tL tU Q_LS Q_US u r) theta0 ∧
      IsGlobalMax (FeasibleP1 Q_LS Q_US P_U_min gamma v) (objP1 Q_LS u) theta1 ∧
      IsGlobalMax (FeasibleP2 Q_US P_U_min gamma g) (objP2 Q_LS Q_US r) theta2 ∧
      IsGlobalMax (FeasibleP3 Q_LS Q_US P_U_min gamma g v) (objP3 Q_LS Q_US u r) theta3 ∧
      objP4 tL tU Q_LS Q_US u r theta0 ≤
        (tL - t_o) * objP1 Q_LS u theta1 +
          (tU - t_o) * objP2 Q_LS Q_US r theta2 +
          t_o * objP3 Q_LS Q_US u r theta3 := by
  intro Nx Ny d lam phiL etaL phiU etaU Q_LS Q_US P_U_min tL tU t_o u r g v thetaInit gamma
  have hInitMod : IsUnitModulus thetaInit := fun _ ↦ norm_one
  have hPU : 0 < P_U_min := by norm_num [P_U_min]
  have hQL : 0 ≤ Q_LS := by norm_num [Q_LS]
  have hQU : 0 ≤ Q_US := by norm_num [Q_US]
  have h4 : FeasibleP4 Q_LS Q_US P_U_min gamma g v thetaInit := ⟨hPU, hInitMod, le_rfl⟩
  have h1 : FeasibleP1 Q_LS Q_US P_U_min gamma v thetaInit := feasibleP4_implies_feasibleP1 h4
  have h2 : FeasibleP2 Q_US P_U_min gamma g thetaInit := feasibleP4_implies_feasibleP2 hQL hQU h4
  have h3 : FeasibleP3 Q_LS Q_US P_U_min gamma g v thetaInit := h4
  obtain ⟨theta0, h0max⟩ := exists_globalMax_P4 (tL := tL) (tU := tU) (by norm_num [tL])
    (by norm_num [tU]) hQL hQU hPU u r g v ⟨thetaInit, h4⟩
  obtain ⟨theta1, h1max⟩ := exists_globalMax_P1 hQL hQU hPU u v ⟨thetaInit, h1⟩
  obtain ⟨theta2, h2max⟩ := exists_globalMax_P2 hQL hQU hPU r g ⟨thetaInit, h2⟩
  obtain ⟨theta3, h3max⟩ := exists_globalMax_P3 hQL hQU hPU u r g v ⟨thetaInit, h3⟩
  refine ⟨theta0, theta1, theta2, theta3, h0max, h1max, h2max, h3max, ?_⟩
  exact longTerm_energy_le_shortTerm_energy hQL hQU (by norm_num [t_o]) (by norm_num [t_o, tL])
    (by norm_num [t_o, tU]) h0max.1 h1max h2max h3max

/-! ### PDD Variable Splitting (P6), Relaxed Convex Subproblem (P8)/(P9), and Projection (P10) -/

/-- Feasible set of the variable-splitting problem $(\mathcal{P}_6)$ (`(44b)`–`(44d)`). -/
def FeasibleP6 {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ theta vartheta : Matrix ι (Fin 1 × Fin 1) ℂ) : Prop :=
  ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma ∧
    theta = vartheta ∧ IsUnitModulus vartheta

lemma feasibleP6_def {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ theta vartheta : Matrix ι (Fin 1 × Fin 1) ℂ) :
    FeasibleP6 gamma h₁ h₂ theta vartheta ↔
      ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma ∧
        theta = vartheta ∧ IsUnitModulus vartheta := by
  delta FeasibleP6; exact Iff.rfl

/-- Exact variable-splitting equivalence $(\mathcal{P}_5) \leftrightarrow (\mathcal{P}_6)$
(`(44a)`–`(44d)`). -/
theorem P5_equiv_P6 {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ theta : Matrix ι (Fin 1 × Fin 1) ℂ) :
    FeasibleP5 gamma h₁ h₂ theta ↔
      ∃ vartheta, FeasibleP6 gamma h₁ h₂ theta vartheta := by
  constructor
  · intro ⟨hmod, hle⟩
    exact ⟨theta, hle, rfl, hmod⟩
  · rintro ⟨vartheta, hle, rfl, hmod⟩
    exact ⟨hmod, hle⟩

/-- Feasible set of the relaxed inner PDD subproblems $(\mathcal{P}_8)$ and $(\mathcal{P}_9)$
(`(46b)`–`(46c)` and `(48b)`–`(48c)`). -/
def FeasibleP9 {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ theta : Matrix ι (Fin 1 × Fin 1) ℂ) : Prop :=
  IsSubUnitModulus theta ∧
    ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma

lemma feasibleP9_def {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ theta : Matrix ι (Fin 1 × Fin 1) ℂ) :
    FeasibleP9 gamma h₁ h₂ theta ↔
      IsSubUnitModulus theta ∧
        ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma := by
  delta FeasibleP9; exact Iff.rfl

private lemma convexOn_norm_sq_univ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by gcongr
  have hdiff : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have h1 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
    linarith
  simpa only [smul_eq_mul] using hsq.trans hdiff

private lemma convexOn_inner_col_sq {ι : Type*} [Fintype ι]
    (h : Matrix ι (Fin 1 × Fin 1) ℂ) :
    ConvexOn ℝ Set.univ (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
      ‖(hᴴ * theta) (0, 0) (0, 0)‖ ^ 2) := by
  let L : Matrix ι (Fin 1 × Fin 1) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun theta ↦ (hᴴ * theta) (0, 0) (0, 0)
      map_add' := fun x y ↦ by simp [Matrix.mul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        change (hᴴ * ((c : ℂ) • x)) (0, 0) (0, 0) = (c : ℂ) * (hᴴ * x) (0, 0) (0, 0)
        simp [Matrix.mul_smul] }
  simpa [Function.comp_def, L] using (convexOn_norm_sq_univ (E := ℂ)).comp_linearMap L

/-- Convexity of the feasible set of $(\mathcal{P}_8)$ and $(\mathcal{P}_9)$ (`(48b)`–`(48c)`). -/
theorem convex_feasibleP9 {ι : Type*} [Fintype ι] (gamma : ℝ)
    (h₁ h₂ : Matrix ι (Fin 1 × Fin 1) ℂ) :
    Convex ℝ {theta : Matrix ι (Fin 1 × Fin 1) ℂ | FeasibleP9 gamma h₁ h₂ theta} := by
  have hsub : {theta : Matrix ι (Fin 1 × Fin 1) ℂ | FeasibleP9 gamma h₁ h₂ theta} =
      {theta | IsSubUnitModulus theta} ∩
        {theta | ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
          ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ gamma} := by
    ext theta
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, FeasibleP9]
  rw [hsub]
  refine Convex.inter ?_ ?_
  · have hdisk : {theta : Matrix ι (Fin 1 × Fin 1) ℂ | IsSubUnitModulus theta} =
        ⋂ n : ι, {theta : Matrix ι (Fin 1 × Fin 1) ℂ | ‖theta n (0, 0)‖ ≤ 1} := by
      ext theta; simp [IsSubUnitModulus]
    rw [hdisk]
    refine convex_iInter fun n ↦ ?_
    let L : Matrix ι (Fin 1 × Fin 1) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun theta ↦ theta n (0, 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle : Convex ℝ {z : ℂ | ‖z‖ ≤ 1} := by
      simpa using (convexOn_univ_norm (E := ℂ)).convex_le 1
    exact hle.linear_preimage L
  · have hquad : ConvexOn ℝ Set.univ (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
        ‖(h₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(h₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2) :=
      (convexOn_inner_col_sq h₁).add (convexOn_inner_col_sq h₂)
    simpa using hquad.convex_le gamma

/-- First-order Taylor lower bound
$\underline{q}_i(\boldsymbol{\theta}, \tilde{\boldsymbol{\theta}})$
for the convex quadratic function $|\mathbf{q}_i^H \boldsymbol{\theta}|^2$
(`(47)`, `\eqref{taylor1}`). -/
noncomputable def taylorQuadMinorant {ι : Type*} [Fintype ι]
    (q theta thetaTilde : Matrix ι (Fin 1 × Fin 1) ℂ) : ℝ :=
  2 * ((star ((qᴴ * thetaTilde) (0, 0) (0, 0)) * (qᴴ * theta) (0, 0) (0, 0)).re) -
    ‖(qᴴ * thetaTilde) (0, 0) (0, 0)‖ ^ 2

lemma taylorQuadMinorant_def {ι : Type*} [Fintype ι]
    (q theta thetaTilde : Matrix ι (Fin 1 × Fin 1) ℂ) :
    taylorQuadMinorant q theta thetaTilde =
      2 * ((star ((qᴴ * thetaTilde) (0, 0) (0, 0)) * (qᴴ * theta) (0, 0) (0, 0)).re) -
        ‖(qᴴ * thetaTilde) (0, 0) (0, 0)‖ ^ 2 := by
  delta taylorQuadMinorant; rfl

/-- Global lower-bound inequality $|\mathbf{q}_i^H \boldsymbol{\theta}|^2 \ge
\underline{q}_i(\boldsymbol{\theta}, \tilde{\boldsymbol{\theta}})$
(`(47)`, `\eqref{taylor1}`). -/
theorem taylor_lower_bound_sq {ι : Type*} [Fintype ι]
    (q theta thetaTilde : Matrix ι (Fin 1 × Fin 1) ℂ) :
    taylorQuadMinorant q theta thetaTilde ≤ ‖(qᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  set a : ℂ := (qᴴ * theta) (0, 0) (0, 0)
  set b : ℂ := (qᴴ * thetaTilde) (0, 0) (0, 0)
  have hsq : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have hre : @inner ℝ ℂ _ a b = (star b * a).re := by
    rw [Complex.inner, ← Complex.conj_re]
    simp only [map_mul, starRingEnd_self_apply, Complex.star_def, mul_comm]
  simp only [taylorQuadMinorant]
  linarith

/-- Tightness of the Taylor minorant at $\boldsymbol{\theta} = \tilde{\boldsymbol{\theta}}$. -/
lemma taylorQuadMinorant_self {ι : Type*} [Fintype ι]
    (q thetaTilde : Matrix ι (Fin 1 × Fin 1) ℂ) :
    taylorQuadMinorant q thetaTilde thetaTilde = ‖(qᴴ * thetaTilde) (0, 0) (0, 0)‖ ^ 2 := by
  set b : ℂ := (qᴴ * thetaTilde) (0, 0) (0, 0)
  have hmul : (star b * b).re = ‖b‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp only [taylorQuadMinorant]
  linarith

/-- Squared Euclidean norm $\|\mathbf{x}\|_2^2$ of a column vector. -/
noncomputable def colNormSq {ι : Type*} [Fintype ι]
    (x : Matrix ι (Fin 1 × Fin 1) ℂ) : ℝ :=
  ∑ n, ‖x n (0, 0)‖ ^ 2

lemma colNormSq_def {ι : Type*} [Fintype ι] (x : Matrix ι (Fin 1 × Fin 1) ℂ) :
    colNormSq x = ∑ n, ‖x n (0, 0)‖ ^ 2 := by
  delta colNormSq; rfl

/-- Objective of PDD inner subproblem $(\mathcal{P}_8)$ (`(46a)`), intended for penalty
parameter $\rho > 0$. -/
noncomputable def pddInnerObj {ι : Type*} [Fintype ι]
    (q₁ q₂ theta vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) : ℝ :=
  -(‖(q₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(q₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2) +
    (1 / (2 * rho)) * colNormSq (theta - vartheta + (rho : ℂ) • lamVec)

lemma pddInnerObj_def {ι : Type*} [Fintype ι]
    (q₁ q₂ theta vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) :
    pddInnerObj q₁ q₂ theta vartheta lamVec rho =
      -(‖(q₁ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 + ‖(q₂ᴴ * theta) (0, 0) (0, 0)‖ ^ 2) +
        (1 / (2 * rho)) * colNormSq (theta - vartheta + (rho : ℂ) • lamVec) := by
  delta pddInnerObj; rfl

/-- Convexified surrogate objective of PDD inner subproblem $(\mathcal{P}_9)$ (`(48a)`),
intended for penalty parameter $\rho > 0$. -/
noncomputable def pddSurrogateObj {ι : Type*} [Fintype ι]
    (q₁ q₂ theta thetaTilde vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) : ℝ :=
  -(taylorQuadMinorant q₁ theta thetaTilde + taylorQuadMinorant q₂ theta thetaTilde) +
    (1 / (2 * rho)) * colNormSq (theta - vartheta + (rho : ℂ) • lamVec)

lemma pddSurrogateObj_def {ι : Type*} [Fintype ι]
    (q₁ q₂ theta thetaTilde vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) :
    pddSurrogateObj q₁ q₂ theta thetaTilde vartheta lamVec rho =
      -(taylorQuadMinorant q₁ theta thetaTilde + taylorQuadMinorant q₂ theta thetaTilde) +
        (1 / (2 * rho)) * colNormSq (theta - vartheta + (rho : ℂ) • lamVec) := by
  delta pddSurrogateObj; rfl

/-- Majorization property: for $\rho > 0$, the convexified objective of $(\mathcal{P}_9)$
globally upper-bounds the non-convex objective of $(\mathcal{P}_8)$, with equality at
$\tilde{\boldsymbol{\theta}}$. -/
theorem pddInnerObj_le_pddSurrogateObj {ι : Type*} [Fintype ι]
    (q₁ q₂ theta thetaTilde vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) {rho : ℝ}
    (_hrho : 0 < rho) :
    pddInnerObj q₁ q₂ theta vartheta lamVec rho ≤
      pddSurrogateObj q₁ q₂ theta thetaTilde vartheta lamVec rho := by
  simp only [pddInnerObj, pddSurrogateObj]
  linarith [taylor_lower_bound_sq q₁ theta thetaTilde, taylor_lower_bound_sq q₂ theta thetaTilde]

/-- Exact tangency of the surrogate objective of $(\mathcal{P}_9)$ at
$\boldsymbol{\theta} = \tilde{\boldsymbol{\theta}}$ for $\rho > 0$. -/
lemma pddSurrogateObj_self {ι : Type*} [Fintype ι]
    (q₁ q₂ thetaTilde vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) {rho : ℝ}
    (_hrho : 0 < rho) :
    pddSurrogateObj q₁ q₂ thetaTilde thetaTilde vartheta lamVec rho =
      pddInnerObj q₁ q₂ thetaTilde vartheta lamVec rho := by
  simp only [pddInnerObj, pddSurrogateObj, taylorQuadMinorant_self]

/-- Convexity of the PDD inner surrogate objective `pddSurrogateObj` on `Set.univ` for
$\rho > 0$ (`ISAC_Mag_1.tex:550`). -/
theorem convexOn_pddSurrogateObj {ι : Type*} [Fintype ι]
    (q₁ q₂ thetaTilde vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) {rho : ℝ}
    (hrho : 0 < rho) :
    ConvexOn ℝ Set.univ (fun theta ↦
      pddSurrogateObj q₁ q₂ theta thetaTilde vartheta lamVec rho) := by
  have hnegMinorant : ∀ q : Matrix ι (Fin 1 × Fin 1) ℂ,
      ConvexOn ℝ Set.univ (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
        -taylorQuadMinorant q theta thetaTilde) := by
    intro q
    let L : Matrix ι (Fin 1 × Fin 1) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun theta ↦
          -(2 * ((star ((qᴴ * thetaTilde) (0, 0) (0, 0)) * (qᴴ * theta) (0, 0) (0, 0)).re))
        map_add' := fun x y ↦ by
          simp only [Matrix.mul_add, Matrix.add_apply, mul_add, Complex.add_re]
          ring
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hsmul : c • x = (c : ℂ) • x := by
            ext i j
            simp [Complex.real_smul]
          have hmul : (qᴴ * (c • x)) (0, 0) (0, 0) =
              (c : ℂ) * (qᴴ * x) (0, 0) (0, 0) := by
            rw [hsmul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          have hre : (star ((qᴴ * thetaTilde) (0, 0) (0, 0)) *
              (qᴴ * (c • x)) (0, 0) (0, 0)).re =
              c * (star ((qᴴ * thetaTilde) (0, 0) (0, 0)) * (qᴴ * x) (0, 0) (0, 0)).re := by
            rw [hmul, ← mul_assoc, mul_comm (star _) (c : ℂ), mul_assoc, Complex.re_ofReal_mul]
          rw [hre]
          ring }
    have hfun : (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
        -taylorQuadMinorant q theta thetaTilde) =
        (fun theta ↦ L theta) + fun _ ↦ ‖(qᴴ * thetaTilde) (0, 0) (0, 0)‖ ^ 2 := by
      ext theta
      simp only [taylorQuadMinorant, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, L]
      ring
    rw [hfun]
    exact (L.convexOn convex_univ).add_const _
  have hpen : ConvexOn ℝ Set.univ (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
      (1 / (2 * rho)) * colNormSq (theta - vartheta + (rho : ℂ) • lamVec)) := by
    have hsum : ConvexOn ℝ Set.univ (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
        colNormSq (theta - vartheta + (rho : ℂ) • lamVec)) := by
      have hterm : ∀ n : ι, ConvexOn ℝ Set.univ (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
          ‖(theta - vartheta + (rho : ℂ) • lamVec) n (0, 0)‖ ^ 2) := by
        intro n
        let Ln : Matrix ι (Fin 1 × Fin 1) ℂ →ₗ[ℝ] ℂ :=
          { toFun := fun theta ↦ theta n (0, 0)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hcomp : ConvexOn ℝ Set.univ (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
            ‖Ln theta‖ ^ 2) := by
          simpa [Function.comp_def] using (convexOn_norm_sq_univ (E := ℂ)).comp_linearMap Ln
        have htr := hcomp.translate_left ((-vartheta + (rho : ℂ) • lamVec) :
          Matrix ι (Fin 1 × Fin 1) ℂ)
        have heq : (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
            ‖(theta - vartheta + (rho : ℂ) • lamVec) n (0, 0)‖ ^ 2) =
            (fun theta ↦ ‖Ln theta‖ ^ 2) ∘ fun z ↦ z + (-vartheta + (rho : ℂ) • lamVec) := by
          ext theta
          have hln : Ln (theta + (-vartheta + (rho : ℂ) • lamVec)) =
              (theta - vartheta + (rho : ℂ) • lamVec) n (0, 0) := by
            change (theta + (-vartheta + (rho : ℂ) • lamVec)) n (0, 0) =
              (theta - vartheta + (rho : ℂ) • lamVec) n (0, 0)
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul]
            ring
          simp only [Function.comp_apply, hln]
        rw [heq]
        simpa [Set.preimage_univ] using htr
      have hfin : ∀ s : Finset ι, ConvexOn ℝ Set.univ
          (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
            ∑ n ∈ s, ‖(theta - vartheta + (rho : ℂ) • lamVec) n (0, 0)‖ ^ 2) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [convexOn_const, convex_univ]
        | @insert a s ha ih =>
          have hfn : (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
              ∑ n ∈ insert a s, ‖(theta - vartheta + (rho : ℂ) • lamVec) n (0, 0)‖ ^ 2) =
              (fun theta ↦ ‖(theta - vartheta + (rho : ℂ) • lamVec) a (0, 0)‖ ^ 2) +
              (fun theta ↦ ∑ n ∈ s, ‖(theta - vartheta + (rho : ℂ) • lamVec) n (0, 0)‖ ^ 2) := by
            ext theta
            simp [Finset.sum_insert ha]
          rw [hfn]
          exact (hterm a).add ih
      simpa [colNormSq] using hfin Finset.univ
    exact hsum.smul (by positivity)
  have hobj : (fun theta : Matrix ι (Fin 1 × Fin 1) ℂ ↦
      pddSurrogateObj q₁ q₂ theta thetaTilde vartheta lamVec rho) =
      ((fun theta ↦ -taylorQuadMinorant q₁ theta thetaTilde) +
        (fun theta ↦ -taylorQuadMinorant q₂ theta thetaTilde)) +
      (fun theta ↦ (1 / (2 * rho)) * colNormSq (theta - vartheta + (rho : ℂ) • lamVec)) := by
    ext theta
    simp only [pddSurrogateObj, Pi.add_apply]
    ring
  rw [hobj]
  exact ((hnegMinorant q₁).add (hnegMinorant q₂)).add hpen

/-- Unit-modulus phase projection $z \mapsto z / |z|$ (with $0 \mapsto 1$) for subproblem
$(\mathcal{P}_{10})$ (`(50)`, `\eqref{vn}`). -/
noncomputable def unitModulusProj (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

lemma unitModulusProj_def (z : ℂ) :
    unitModulusProj z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by
  delta unitModulusProj; rfl

/-- The unit-modulus projection always lies on the unit circle. -/
lemma norm_unitModulusProj (z : ℂ) : ‖unitModulusProj z‖ = 1 := by
  unfold unitModulusProj
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Scalar optimality of unit-modulus projection: for every $w \in \mathbb{C}$ with $|w| = 1$,
$|z - \mathrm{proj}_{|\cdot|=1}(z)|^2 \le |z - w|^2$. -/
lemma unit_modulus_proj_sq_le (z w : ℂ) (hw : ‖w‖ = 1) :
    ‖z - unitModulusProj z‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_unitModulusProj z, hw]
  suffices h : @inner ℝ ℂ _ z w ≤ @inner ℝ ℂ _ z (unitModulusProj z) by linarith
  by_cases hz : z = 0
  · subst hz
    simp
  · have hproj : @inner ℝ ℂ _ z (unitModulusProj z) = ‖z‖ := by
      simp only [unitModulusProj, hz, ↓reduceIte, div_eq_inv_mul, ← Complex.ofReal_inv,
        ← Complex.real_smul, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]
    rw [hproj]
    calc
      @inner ℝ ℂ _ z w ≤ ‖z‖ * ‖w‖ := real_inner_le_norm z w
      _ = ‖z‖ := by rw [hw, mul_one]

/-- PDD auxiliary variable update $\boldsymbol{\vartheta}^*$ solving $(\mathcal{P}_{10})$
(`(50)`, `\eqref{vn}`, Algorithm 1 line 12). -/
noncomputable def pddVarthetaUpdate {ι : Type*}
    (theta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) :
    Matrix ι (Fin 1 × Fin 1) ℂ :=
  fun n _ ↦ unitModulusProj (theta n (0, 0) + (rho : ℂ) * lamVec n (0, 0))

lemma pddVarthetaUpdate_def {ι : Type*}
    (theta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) :
    pddVarthetaUpdate theta lamVec rho =
      fun n _ ↦ unitModulusProj (theta n (0, 0) + (rho : ℂ) * lamVec n (0, 0)) := by
  delta pddVarthetaUpdate; rfl

/-- PDD dual variable update $\boldsymbol{\lambda} := \boldsymbol{\lambda} +
\frac{1}{\rho}(\boldsymbol{\theta} - \boldsymbol{\vartheta})$ (`(51)`, Algorithm 1 line 16),
intended for $\rho > 0$. -/
noncomputable def pddLambdaUpdate {ι : Type*}
    (theta vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) :
    Matrix ι (Fin 1 × Fin 1) ℂ :=
  lamVec + ((1 / rho : ℝ) : ℂ) • (theta - vartheta)

lemma pddLambdaUpdate_def {ι : Type*}
    (theta vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) :
    pddLambdaUpdate theta vartheta lamVec rho =
      lamVec + ((1 / rho : ℝ) : ℂ) • (theta - vartheta) := by
  delta pddLambdaUpdate; rfl

/-- Complementarity of the PDD dual update: for $\rho > 0$,
$\rho(\boldsymbol{\lambda}^+ - \boldsymbol{\lambda}) = \boldsymbol{\theta} -
\boldsymbol{\vartheta}$ (`(51)`). -/
lemma pddLambdaUpdate_sub_smul {ι : Type*}
    (theta vartheta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) {rho : ℝ} (hrho : 0 < rho) :
    (rho : ℂ) • (pddLambdaUpdate theta vartheta lamVec rho - lamVec) = theta - vartheta := by
  ext n j
  simp only [pddLambdaUpdate, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
  push_cast
  have hrhoC : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrho.ne'
  rw [one_div, ← mul_assoc, mul_inv_cancel₀ hrhoC, one_mul]

/-- The PDD auxiliary variable update satisfies the unit-modulus constraint $|\vartheta_n| = 1$. -/
lemma isUnitModulus_pddVarthetaUpdate {ι : Type*}
    (theta lamVec : Matrix ι (Fin 1 × Fin 1) ℂ) (rho : ℝ) :
    IsUnitModulus (pddVarthetaUpdate theta lamVec rho) := by
  intro n
  exact norm_unitModulusProj _

/-- Global optimality of `pddVarthetaUpdate` for subproblem $(\mathcal{P}_{10})$
(`(49a)`–`(50)`). -/
theorem pddVarthetaUpdate_optimal {ι : Type*} [Fintype ι]
    (theta lamVec vartheta : Matrix ι (Fin 1 × Fin 1) ℂ) {rho : ℝ} (_hrho : 0 < rho)
    (hv : IsUnitModulus vartheta) :
    colNormSq (theta - pddVarthetaUpdate theta lamVec rho + (rho : ℂ) • lamVec) ≤
      colNormSq (theta - vartheta + (rho : ℂ) • lamVec) := by
  simp only [colNormSq]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have h1 : (theta - pddVarthetaUpdate theta lamVec rho + (rho : ℂ) • lamVec) n (0, 0) =
      (theta n (0, 0) + (rho : ℂ) * lamVec n (0, 0)) -
        unitModulusProj (theta n (0, 0) + (rho : ℂ) * lamVec n (0, 0)) := by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, pddVarthetaUpdate,
      smul_eq_mul]
    ring
  have h2 : (theta - vartheta + (rho : ℂ) • lamVec) n (0, 0) =
      (theta n (0, 0) + (rho : ℂ) * lamVec n (0, 0)) - vartheta n (0, 0) := by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2]
  exact unit_modulus_proj_sq_le _ _ (hv n)

end Papers.arxiv_2308_02676

end
