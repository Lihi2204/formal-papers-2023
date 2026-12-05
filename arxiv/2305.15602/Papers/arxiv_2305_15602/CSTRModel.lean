module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Song Bo, Bernard T. Agyeman, Xunyuan Yin,
and Jinfeng Liu, "Control invariant set enhanced safe reinforcement learning: improved sampling
efficiency, guaranteed stability and robustness", arXiv:2305.15602 (v1),
https://arxiv.org/abs/2305.15602. Original paper copyright (c) 2023 Song Bo, Bernard T. Agyeman,
Xunyuan Yin, and Jinfeng Liu, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_15602.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# CSTR Process Model, Reward Functions, Safe Box, and Steady-State Characterization

Formalization of Sections 5 and 6 (`Main_v4.tex`) of Song Bo, Bernard T. Agyeman, Xunyuan Yin,
and Jinfeng Liu, *"Control invariant set enhanced safe reinforcement learning: improved sampling
efficiency, guaranteed stability and robustness"* (`arXiv:2305.15602v1`) under standard Lean
axioms, covering the continuously stirred tank reactor (CSTR) benchmark:

1. **Physical parameters and nonlinear ODE** (`\label{tbl:parameters}`, `\label{eqn:cstr_model}`):
   Table 1 constants (`cstrQ`–`cstrTfNom`), Arrhenius rate `cstrRateCoeff` (positivity, strict
   monotonicity `strictMonoOn_cstrRateCoeff` on `(0, ∞)`, `C^∞` smoothness), vector field
   `cstrRHS`, `IsCSTRODESol`, and `contDiffOn_cstrRHS`.
2. **Operating, input, and disturbance boxes** (`\label{cstrcon1}`, `\label{cstrcon2}`):
   `cstrStateBox`, `cstrInputBox`, `cstrDisturbanceBox`, `Matrix.matrixPolyhedron` forms via
   `cstrBoxMatrix`, convexity, and closedness.
3. **Reward functions** (`\label{eqn:reward}`–`\label{eqn:reward_zone_stoc}`):
   `cstrEconomicStage`, `cstrZonePenalty`, `cstrDiscreteReward`, `cstrEcoReward`,
   `cstrEcoZoneReward`, and stage bounds.
4. **Discrete-time Euler step and safe box**: `cstrEulerStep`, `cstrEulerStep_affine_disturbance`,
   and `cstrSafeBox = [0.42, 0.58] × [349, 351]` inside `cstrStateBox`.
5. **Steady-state characterization** (`\label{eqn:ss_opt}`): `IsCSTRSteadyState`,
   `cstrSteadyInput`, `isCSTRSteadyState_iff`, `exists_cstrSteadyState_of_temp`,
   `isCSTRSteadyState_iff_cstrEulerStep_eq`, `cstrSteadyStateOptFeasible`,
   `cstrSteadyStateOptValue`, and `strictMonoOn_cstrSteadyStateEcon`.

## Main declarations

- Parameters: `Papers.«arxiv-2305.15602».cstrQ`–`cstrTfNom`.
- ODE & smoothness: `Papers.«arxiv-2305.15602».cstrRateCoeff`, `strictMonoOn_cstrRateCoeff`,
  `cstrRHS`, `IsCSTRODESol`, `contDiffOn_cstrRHS`.
- Constraint boxes: `Papers.«arxiv-2305.15602».cstrStateBox`, `cstrInputBox`,
  `cstrDisturbanceBox`, `cstrBoxMatrix`, `mem_matrixPolyhedron_cstrBoxMatrix_iff`.
- Rewards: `Papers.«arxiv-2305.15602».cstrEconomicStage`, `cstrZonePenalty`,
  `cstrDiscreteReward`, `cstrEcoReward`, `cstrEcoZoneReward`.
- Euler & steady state: `Papers.«arxiv-2305.15602».cstrEulerStep`, `cstrSafeBox`,
  `IsCSTRSteadyState`, `cstrSteadyInput`, `cstrSteadyStateOptFeasible`,
  `cstrSteadyStateOptValue`, `cstrSteadyStateEcon`, `strictMonoOn_cstrSteadyStateEcon`.
-/

public section

namespace Papers.arxiv_2305_15602

/-! ### 1. Table 1 CSTR Parameters (`\label{tbl:parameters}`) -/

section Parameters

/-- Inlet and outlet volumetric flow rate $q = 100\;\mathrm{L}/\mathrm{min}$. -/
def cstrQ : ℝ := 100
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrQ`. -/
theorem cstrQ_def : cstrQ = 100 := by rfl
/-- Reactor mixture volume $V = 100\;\mathrm{L}$. -/
def cstrV : ℝ := 100
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrV`. -/
theorem cstrV_def : cstrV = 100 := by rfl
/-- Arrhenius pre-exponential factor $k_0 = 7.2 \times 10^{10}\;\mathrm{min}^{-1}$. -/
def cstrK0 : ℝ := (7.2e10 : ℝ)
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrK0`. -/
theorem cstrK0_def : cstrK0 = (7.2e10 : ℝ) := by rfl
/-- Activation-energy temperature ratio $E/R = 8750\;\mathrm{K}$. -/
def cstrEOverR : ℝ := 8750
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrEOverR`. -/
theorem cstrEOverR_def : cstrEOverR = 8750 := by rfl
/-- Negative reaction enthalpy $-\Delta H = 5.0 \times 10^4\;\mathrm{J}/\mathrm{mol}$. -/
def cstrNegDeltaH : ℝ := (5.0e4 : ℝ)
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrNegDeltaH`. -/
theorem cstrNegDeltaH_def : cstrNegDeltaH = (5.0e4 : ℝ) := by rfl
/-- Mixture density $\rho = 1000\;\mathrm{g}/\mathrm{L}$. -/
def cstrRho : ℝ := 1000
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrRho`. -/
theorem cstrRho_def : cstrRho = 1000 := by rfl
/-- Specific heat capacity $c_p = 0.239\;\mathrm{J}/(\mathrm{g}\cdot\mathrm{K})$. -/
def cstrCp : ℝ := 0.239
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrCp`. -/
theorem cstrCp_def : cstrCp = 0.239 := by rfl
/-- Heat-transfer coefficient $UA = 5.0 \times 10^4\;\mathrm{J}/(\mathrm{min}\cdot\mathrm{K})$. -/
def cstrUA : ℝ := (5.0e4 : ℝ)
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrUA`. -/
theorem cstrUA_def : cstrUA = (5.0e4 : ℝ) := by rfl
/-- Nominal inlet reactant concentration $c_{Af} = 1\;\mathrm{mol}/\mathrm{L}$. -/
def cstrCafNom : ℝ := 1
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrCafNom`. -/
theorem cstrCafNom_def : cstrCafNom = 1 := by rfl
/-- Nominal inlet temperature $T_f = 350\;\mathrm{K}$. -/
def cstrTfNom : ℝ := 350
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrTfNom`. -/
theorem cstrTfNom_def : cstrTfNom = 350 := by rfl

end Parameters

/-! ### 2. CSTR Nonlinear ODE (`\label{eqn:cstr_model}`) and Smoothness -/

section ODEModel

/-- Arrhenius reaction rate coefficient $k(T) = k_0 \exp(-(E/R)/T)$. -/
noncomputable def cstrRateCoeff (T : ℝ) : ℝ :=
  cstrK0 * Real.exp (-cstrEOverR / T)
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrRateCoeff`. -/
theorem cstrRateCoeff_def (T : ℝ) :
    cstrRateCoeff T = cstrK0 * Real.exp (-cstrEOverR / T) := by rfl

/-- Positivity of the Arrhenius reaction rate coefficient `cstrRateCoeff` for all `T : ℝ`. -/
theorem cstrRateCoeff_pos (T : ℝ) : 0 < cstrRateCoeff T := by
  rw [cstrRateCoeff_def, cstrK0_def]
  exact mul_pos (by norm_num) (Real.exp_pos _)

/-- The Arrhenius reaction rate coefficient `cstrRateCoeff` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_cstrRateCoeff : StrictMonoOn cstrRateCoeff (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [Set.mem_Ioi] at hT₁ hT₂
  rw [cstrRateCoeff_def, cstrRateCoeff_def, cstrK0_def, cstrEOverR_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left (by norm_num) hT₁ hlt

/-- Continuous-time CSTR right-hand side vector field with coolant temperature `Tc` and additive
inlet disturbance `w = (w₀, w₁)` on `(c_{Af}, T_f)` at state `x = (c_A, T)`. -/
noncomputable def cstrRHS (Tc : ℝ) (w : Fin 2 → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      (cstrQ / cstrV) * ((cstrCafNom + w 0) - x 0) - cstrRateCoeff (x 1) * x 0
    else
      (cstrQ / cstrV) * ((cstrTfNom + w 1) - x 1) +
        (cstrNegDeltaH / (cstrRho * cstrCp)) * cstrRateCoeff (x 1) * x 0 +
        (cstrUA / (cstrV * cstrRho * cstrCp)) * (Tc - x 1)
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrRHS`. -/
theorem cstrRHS_def (Tc : ℝ) (w x : Fin 2 → ℝ) :
    cstrRHS Tc w x = fun i ↦
      if i = 0 then (cstrQ / cstrV) * ((cstrCafNom + w 0) - x 0) - cstrRateCoeff (x 1) * x 0
      else (cstrQ / cstrV) * ((cstrTfNom + w 1) - x 1) +
        (cstrNegDeltaH / (cstrRho * cstrCp)) * cstrRateCoeff (x 1) * x 0 +
        (cstrUA / (cstrV * cstrRho * cstrCp)) * (Tc - x 1) := by rfl

/-- Concentration component (`i = 0`) of `Papers.«arxiv-2305.15602».cstrRHS`. -/
@[simp, grind =] theorem cstrRHS_zero (Tc : ℝ) (w x : Fin 2 → ℝ) :
    cstrRHS Tc w x 0 =
      (cstrQ / cstrV) * ((cstrCafNom + w 0) - x 0) - cstrRateCoeff (x 1) * x 0 := by rfl

/-- Temperature component (`i = 1`) of `Papers.«arxiv-2305.15602».cstrRHS`. -/
@[simp, grind =] theorem cstrRHS_one (Tc : ℝ) (w x : Fin 2 → ℝ) :
    cstrRHS Tc w x 1 =
      (cstrQ / cstrV) * ((cstrTfNom + w 1) - x 1) +
        (cstrNegDeltaH / (cstrRho * cstrCp)) * cstrRateCoeff (x 1) * x 0 +
        (cstrUA / (cstrV * cstrRho * cstrCp)) * (Tc - x 1) := by rfl

/-- Simplified numerical form of the concentration component `cstrRHS Tc w x 0`. -/
theorem cstrRHS_zero_eq (Tc : ℝ) (w x : Fin 2 → ℝ) :
    cstrRHS Tc w x 0 = 1 + w 0 - (1 + cstrRateCoeff (x 1)) * x 0 := by
  rw [cstrRHS_zero, cstrQ_def, cstrV_def, cstrCafNom_def]
  ring

/-- Simplified numerical form of the temperature component `cstrRHS Tc w x 1`. -/
theorem cstrRHS_one_eq (Tc : ℝ) (w x : Fin 2 → ℝ) :
    cstrRHS Tc w x 1 =
      (350 + w 1 - x 1) + (50000 / 239) * cstrRateCoeff (x 1) * x 0 +
        (500 / 239) * (Tc - x 1) := by
  rw [cstrRHS_one, cstrQ_def, cstrV_def, cstrTfNom_def, cstrNegDeltaH_def, cstrRho_def,
    cstrCp_def, cstrUA_def]
  norm_num

/-- Predicate expressing that `x : ℝ → Fin 2 → ℝ` solves the CSTR ODE on interval/set `I` under
coolant schedule `Tc` and disturbance schedule `w`. -/
def IsCSTRODESol (Tc : ℝ → ℝ) (w : ℝ → Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt (fun s ↦ x s 0) (cstrRHS (Tc t) (w t) (x t) 0) t ∧
    HasDerivAt (fun s ↦ x s 1) (cstrRHS (Tc t) (w t) (x t) 1) t
/-- Definitional equality for `Papers.«arxiv-2305.15602».IsCSTRODESol`. -/
theorem isCSTRODESol_def (Tc : ℝ → ℝ) (w : ℝ → Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ) (I : Set ℝ) :
    IsCSTRODESol Tc w x I =
      (∀ t ∈ I, HasDerivAt (fun s ↦ x s 0) (cstrRHS (Tc t) (w t) (x t) 0) t ∧
        HasDerivAt (fun s ↦ x s 1) (cstrRHS (Tc t) (w t) (x t) 1) t) := by rfl
/-- Characterization of `Papers.«arxiv-2305.15602».IsCSTRODESol`. -/
@[simp, grind =] theorem isCSTRODESol_iff {Tc : ℝ → ℝ} {w : ℝ → Fin 2 → ℝ} {x : ℝ → Fin 2 → ℝ}
    {I : Set ℝ} :
    IsCSTRODESol Tc w x I ↔
      ∀ t ∈ I, HasDerivAt (fun s ↦ x s 0) (cstrRHS (Tc t) (w t) (x t) 0) t ∧
        HasDerivAt (fun s ↦ x s 1) (cstrRHS (Tc t) (w t) (x t) 1) t := Iff.rfl

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `cstrRateCoeff` on `{T : ℝ | T ≠ 0}`. -/
theorem contDiffOn_cstrRateCoeff : ContDiffOn ℝ ⊤ cstrRateCoeff {T : ℝ | T ≠ 0} := by
  have hfun : cstrRateCoeff = fun T : ℝ ↦ cstrK0 * Real.exp (-cstrEOverR / T) := by
    ext T; exact cstrRateCoeff_def T
  rw [hfun]
  exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_const.div contDiffOn_id fun _ hT ↦ hT))

/-- For fixed coolant temperature `Tc` and disturbance `w`, `cstrRHS Tc w` is `C^∞`
(`ContDiffOn ℝ ⊤`) away from `x 1 = 0`. -/
theorem contDiffOn_cstrRHS (Tc : ℝ) (w : Fin 2 → ℝ) :
    ContDiffOn ℝ ⊤ (cstrRHS Tc w) {x : Fin 2 → ℝ | x 1 ≠ 0} := by
  rw [contDiffOn_pi, Fin.forall_fin_two]
  have hx0 : ContDiffOn ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0) {x : Fin 2 → ℝ | x 1 ≠ 0} :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffOn
  have hx1 : ContDiffOn ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 1) {x : Fin 2 → ℝ | x 1 ≠ 0} :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
  have hrate : ContDiffOn ℝ ⊤ (fun x : Fin 2 → ℝ ↦ cstrRateCoeff (x 1))
      {x : Fin 2 → ℝ | x 1 ≠ 0} := contDiffOn_cstrRateCoeff.comp hx1 fun _ hx ↦ hx
  refine ⟨?_, ?_⟩
  · have h0 : (fun x : Fin 2 → ℝ ↦ cstrRHS Tc w x 0) =
        fun x ↦ (cstrQ / cstrV) * ((cstrCafNom + w 0) - x 0) - cstrRateCoeff (x 1) * x 0 := by
      ext x; simp
    rw [h0]
    exact (contDiffOn_const.mul (contDiffOn_const.sub hx0)).sub (hrate.mul hx0)
  · have h1 : (fun x : Fin 2 → ℝ ↦ cstrRHS Tc w x 1) =
        fun x ↦ (cstrQ / cstrV) * ((cstrTfNom + w 1) - x 1) +
          (cstrNegDeltaH / (cstrRho * cstrCp)) * cstrRateCoeff (x 1) * x 0 +
          (cstrUA / (cstrV * cstrRho * cstrCp)) * (Tc - x 1) := by
      ext x; simp
    rw [h1]
    exact ((contDiffOn_const.mul (contDiffOn_const.sub hx1)).add
      ((contDiffOn_const.mul hrate).mul hx0)).add (contDiffOn_const.mul (contDiffOn_const.sub hx1))

end ODEModel

/-! ### 3. Physical Constraints and Polytopic Box Representations -/

section Constraints

/-- Physical state constraint box $X = [0, 1] \times [345, 355]$. -/
def cstrStateBox : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 345 ≤ x 1 ∧ x 1 ≤ 355}
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrStateBox`. -/
theorem cstrStateBox_def :
    cstrStateBox = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 345 ≤ x 1 ∧ x 1 ≤ 355} := by rfl
/-- Membership characterization for `Papers.«arxiv-2305.15602».cstrStateBox`. -/
@[simp, grind =] theorem mem_cstrStateBox_iff {x : Fin 2 → ℝ} :
    x ∈ cstrStateBox ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 345 ≤ x 1 ∧ x 1 ≤ 355 := Iff.rfl

/-- Physical coolant input constraint box $U = [285, 315]$. -/
def cstrInputBox : Set (Fin 1 → ℝ) := {u | 285 ≤ u 0 ∧ u 0 ≤ 315}
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrInputBox`. -/
theorem cstrInputBox_def : cstrInputBox = {u : Fin 1 → ℝ | 285 ≤ u 0 ∧ u 0 ≤ 315} := by rfl
/-- Membership characterization for `Papers.«arxiv-2305.15602».cstrInputBox`. -/
@[simp, grind =] theorem mem_cstrInputBox_iff {u : Fin 1 → ℝ} :
    u ∈ cstrInputBox ↔ 285 ≤ u 0 ∧ u 0 ≤ 315 := Iff.rfl

/-- Bounded additive inlet disturbance box $W = [-0.1, 0.1] \times [-2.0, 2.0]$. -/
def cstrDisturbanceBox : Set (Fin 2 → ℝ) := {w | |w 0| ≤ 0.1 ∧ |w 1| ≤ 2.0}
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrDisturbanceBox`. -/
theorem cstrDisturbanceBox_def :
    cstrDisturbanceBox = {w : Fin 2 → ℝ | |w 0| ≤ 0.1 ∧ |w 1| ≤ 2.0} := by rfl
/-- Membership characterization for `Papers.«arxiv-2305.15602».cstrDisturbanceBox`. -/
@[simp, grind =] theorem mem_cstrDisturbanceBox_iff {w : Fin 2 → ℝ} :
    w ∈ cstrDisturbanceBox ↔ |w 0| ≤ 0.1 ∧ |w 1| ≤ 2.0 := Iff.rfl

/-- Zero disturbance belongs to `Papers.«arxiv-2305.15602».cstrDisturbanceBox`. -/
theorem zero_mem_cstrDisturbanceBox : (0 : Fin 2 → ℝ) ∈ cstrDisturbanceBox := by
  simp only [mem_cstrDisturbanceBox_iff, Pi.zero_apply, abs_zero]
  norm_num

/-- Standard $4 \times 2$ axis-aligned box matrix encoding `-x 0 ≤ ·`, `x 0 ≤ ·`, `-x 1 ≤ ·`,
`x 1 ≤ ·`. -/
def cstrBoxMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 0 then 1
    else if i = 2 ∧ j = 1 then -1 else if i = 3 ∧ j = 1 then 1 else 0
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrBoxMatrix`. -/
theorem cstrBoxMatrix_def :
    cstrBoxMatrix = Matrix.of fun i j : Fin _ ↦
      if i = 0 ∧ j = 0 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1
      else if i = 2 ∧ j = 1 then -1 else if i = 3 ∧ j = 1 then 1 else 0 := by rfl

/-- Coordinatewise characterization of membership in `Matrix.matrixPolyhedron cstrBoxMatrix b`. -/
theorem mem_matrixPolyhedron_cstrBoxMatrix_iff (b : Fin 4 → ℝ) (x : Fin 2 → ℝ) :
    x ∈ Matrix.matrixPolyhedron cstrBoxMatrix b ↔
      -x 0 ≤ b 0 ∧ x 0 ≤ b 1 ∧ -x 1 ≤ b 2 ∧ x 1 ≤ b 3 := by
  rw [Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
  simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.mulVec, dotProduct, cstrBoxMatrix_def, Matrix.of_apply, Fin.sum_univ_two]
  norm_num

/-- Right-hand side vector for the half-space presentation of `cstrStateBox`. -/
def cstrStateBoxRHS : Fin 4 → ℝ :=
  fun i ↦ if i = 0 then 0 else if i = 1 then 1 else if i = 2 then -345 else 355
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrStateBoxRHS`. -/
theorem cstrStateBoxRHS_def :
    cstrStateBoxRHS = fun i : Fin 4 ↦
      if i = 0 then 0 else if i = 1 then 1 else if i = 2 then -345 else 355 := by rfl

/-- `cstrStateBox` equals `Matrix.matrixPolyhedron cstrBoxMatrix cstrStateBoxRHS`. -/
theorem cstrStateBox_eq_matrixPolyhedron :
    cstrStateBox = Matrix.matrixPolyhedron cstrBoxMatrix cstrStateBoxRHS := by
  ext x
  rw [mem_cstrStateBox_iff, mem_matrixPolyhedron_cstrBoxMatrix_iff]
  simp only [cstrStateBoxRHS_def]
  norm_num

/-- Right-hand side vector for the half-space presentation of `cstrDisturbanceBox`. -/
def cstrDisturbanceBoxRHS : Fin 4 → ℝ :=
  fun i ↦ if i = 0 then 0.1 else if i = 1 then 0.1 else if i = 2 then 2.0 else 2.0
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrDisturbanceBoxRHS`. -/
theorem cstrDisturbanceBoxRHS_def :
    cstrDisturbanceBoxRHS = fun i : Fin 4 ↦
      if i = 0 then 0.1 else if i = 1 then 0.1 else if i = 2 then 2.0 else 2.0 := by rfl

/-- `cstrDisturbanceBox` equals `Matrix.matrixPolyhedron cstrBoxMatrix cstrDisturbanceBoxRHS`. -/
theorem cstrDisturbanceBox_eq_matrixPolyhedron :
    cstrDisturbanceBox = Matrix.matrixPolyhedron cstrBoxMatrix cstrDisturbanceBoxRHS := by
  ext w
  rw [mem_cstrDisturbanceBox_iff, mem_matrixPolyhedron_cstrBoxMatrix_iff, abs_le, abs_le]
  simp only [cstrDisturbanceBoxRHS_def]
  norm_num
  constructor
  · rintro ⟨h0, h1⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · rintro ⟨h0, h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Convexity of the physical operating box `Papers.«arxiv-2305.15602».cstrStateBox`. -/
theorem convex_cstrStateBox : Convex ℝ cstrStateBox := by
  rw [cstrStateBox_eq_matrixPolyhedron]
  exact Matrix.convex_matrixPolyhedron cstrBoxMatrix cstrStateBoxRHS

/-- Topological closedness of `Papers.«arxiv-2305.15602».cstrStateBox`. -/
theorem isClosed_cstrStateBox : IsClosed cstrStateBox := by
  rw [cstrStateBox_eq_matrixPolyhedron]
  exact Matrix.isClosed_matrixPolyhedron cstrBoxMatrix cstrStateBoxRHS

/-- Convexity of the disturbance box `Papers.«arxiv-2305.15602».cstrDisturbanceBox`. -/
theorem convex_cstrDisturbanceBox : Convex ℝ cstrDisturbanceBox := by
  rw [cstrDisturbanceBox_eq_matrixPolyhedron]
  exact Matrix.convex_matrixPolyhedron cstrBoxMatrix cstrDisturbanceBoxRHS

/-- Topological closedness of `Papers.«arxiv-2305.15602».cstrDisturbanceBox`. -/
theorem isClosed_cstrDisturbanceBox : IsClosed cstrDisturbanceBox := by
  rw [cstrDisturbanceBox_eq_matrixPolyhedron]
  exact Matrix.isClosed_matrixPolyhedron cstrBoxMatrix cstrDisturbanceBoxRHS

end Constraints

/-! ### 4. CSTR Reward Functions (`\label{eqn:reward}`–`\label{eqn:reward_zone_stoc}`) -/

section Rewards

/-- Economic stage objective $l_e(x) = 100 (1 - c_A) V$. -/
def cstrEconomicStage (x : Fin 2 → ℝ) : ℝ := 100 * (1 - x 0) * cstrV
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrEconomicStage`. -/
theorem cstrEconomicStage_def (x : Fin 2 → ℝ) :
    cstrEconomicStage x = 100 * (1 - x 0) * cstrV := by rfl

/-- Closed-form numerical expression `cstrEconomicStage x = 10000 * (1 - x 0)`. -/
theorem cstrEconomicStage_eq (x : Fin 2 → ℝ) : cstrEconomicStage x = 10000 * (1 - x 0) := by
  rw [cstrEconomicStage_def, cstrV_def]; ring

/-- Quadratic zone-tracking penalty $l_z(x)$ outside the target band $[348, 352]$. -/
noncomputable def cstrZonePenalty (x : Fin 2 → ℝ) : ℝ :=
  if x 1 < 348 then -300 * (348 - x 1) ^ 2
  else if x 1 ≤ 352 then 0 else -300 * (x 1 - 352) ^ 2
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrZonePenalty`. -/
theorem cstrZonePenalty_def (x : Fin 2 → ℝ) :
    cstrZonePenalty x =
      if x 1 < 348 then -300 * (348 - x 1) ^ 2
      else if x 1 ≤ 352 then 0 else -300 * (x 1 - 352) ^ 2 := by rfl

/-- Nonpositivity of `Papers.«arxiv-2305.15602».cstrZonePenalty` everywhere on `Fin 2 → ℝ`. -/
theorem cstrZonePenalty_nonpos (x : Fin 2 → ℝ) : cstrZonePenalty x ≤ 0 := by
  rw [cstrZonePenalty_def]
  split_ifs
  · nlinarith [sq_nonneg (348 - x 1)]
  · exact le_rfl
  · nlinarith [sq_nonneg (x 1 - 352)]

/-- `Papers.«arxiv-2305.15602».cstrZonePenalty` vanishes iff $348 \le x_1 \le 352$. -/
theorem cstrZonePenalty_eq_zero_iff (x : Fin 2 → ℝ) :
    cstrZonePenalty x = 0 ↔ 348 ≤ x 1 ∧ x 1 ≤ 352 := by
  rw [cstrZonePenalty_def]
  split_ifs with hlt hle
  · refine ⟨fun h ↦ ?_, fun ⟨hge, _⟩ ↦ by linarith⟩
    have hsq : (348 - x 1) ^ 2 = 0 := by linarith
    have hsub : 348 - x 1 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · exact ⟨fun _ ↦ ⟨not_lt.mp hlt, hle⟩, fun _ ↦ rfl⟩
  · refine ⟨fun h ↦ ?_, fun ⟨_, hle'⟩ ↦ False.elim (hle hle')⟩
    have hsq : (x 1 - 352) ^ 2 = 0 := by linarith
    have hsub : x 1 - 352 = 0 := sq_eq_zero_iff.mp hsq
    linarith

/-- On `cstrStateBox`, the economic stage reward satisfies $0 \le l_e(x) \le 10000$. -/
theorem cstrEconomicStage_bounds_of_mem {x : Fin 2 → ℝ} (hx : x ∈ cstrStateBox) :
    0 ≤ cstrEconomicStage x ∧ cstrEconomicStage x ≤ 10000 := by
  rw [mem_cstrStateBox_iff] at hx; rw [cstrEconomicStage_eq]
  constructor <;> nlinarith [hx.1, hx.2.1]

/-- On `cstrStateBox`, `cstrEconomicStage x` strictly exceeds `-1000`. -/
theorem cstrEconomicStage_gt_penalty_of_mem {x : Fin 2 → ℝ} (hx : x ∈ cstrStateBox) :
    -1000 < cstrEconomicStage x := by
  linarith [(cstrEconomicStage_bounds_of_mem hx).1]

/-- Discrete safety indicator reward (`10000` when `xNext ∈ R`, `-1000` otherwise). -/
noncomputable def cstrDiscreteReward (R : Set (Fin 2 → ℝ)) (xNext : Fin 2 → ℝ) : ℝ :=
  by classical exact if xNext ∈ R then 10000 else -1000
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrDiscreteReward`. -/
theorem cstrDiscreteReward_def (R : Set (Fin 2 → ℝ)) (xNext : Fin 2 → ℝ) :
    cstrDiscreteReward R xNext = by classical exact if xNext ∈ R then 10000 else -1000 := by rfl
/-- Evaluation of `cstrDiscreteReward` on safe next states `xNext ∈ R`. -/
@[simp] theorem cstrDiscreteReward_of_mem {R : Set (Fin 2 → ℝ)} {xNext : Fin 2 → ℝ}
    (hx : xNext ∈ R) : cstrDiscreteReward R xNext = 10000 := by
  classical simp [cstrDiscreteReward_def, hx]
/-- Evaluation of `cstrDiscreteReward` on unsafe next states `xNext ∉ R`. -/
@[simp] theorem cstrDiscreteReward_of_notMem {R : Set (Fin 2 → ℝ)} {xNext : Fin 2 → ℝ}
    (hx : xNext ∉ R) : cstrDiscreteReward R xNext = -1000 := by
  classical simp [cstrDiscreteReward_def, hx]

/-- Economic safety reward (`cstrEconomicStage x` when `xNext ∈ R`, `-1000` otherwise). -/
noncomputable def cstrEcoReward (R : Set (Fin 2 → ℝ)) (x xNext : Fin 2 → ℝ) : ℝ :=
  by classical exact if xNext ∈ R then cstrEconomicStage x else -1000
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrEcoReward`. -/
theorem cstrEcoReward_def (R : Set (Fin 2 → ℝ)) (x xNext : Fin 2 → ℝ) :
    cstrEcoReward R x xNext =
      by classical exact if xNext ∈ R then cstrEconomicStage x else -1000 := by rfl
/-- Evaluation of `cstrEcoReward` on safe next states `xNext ∈ R`. -/
@[simp] theorem cstrEcoReward_of_mem {R : Set (Fin 2 → ℝ)} {x xNext : Fin 2 → ℝ}
    (hx : xNext ∈ R) : cstrEcoReward R x xNext = cstrEconomicStage x := by
  classical simp [cstrEcoReward_def, hx]
/-- Evaluation of `cstrEcoReward` on unsafe next states `xNext ∉ R`. -/
@[simp] theorem cstrEcoReward_of_notMem {R : Set (Fin 2 → ℝ)} {x xNext : Fin 2 → ℝ}
    (hx : xNext ∉ R) : cstrEcoReward R x xNext = -1000 := by
  classical simp [cstrEcoReward_def, hx]

/-- Combined economic and zone-tracking safety reward (`cstrEconomicStage x + cstrZonePenalty x`
when `xNext ∈ R`, `-1000` otherwise). -/
noncomputable def cstrEcoZoneReward (R : Set (Fin 2 → ℝ)) (x xNext : Fin 2 → ℝ) : ℝ :=
  by classical exact if xNext ∈ R then cstrEconomicStage x + cstrZonePenalty x else -1000
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrEcoZoneReward`. -/
theorem cstrEcoZoneReward_def (R : Set (Fin 2 → ℝ)) (x xNext : Fin 2 → ℝ) :
    cstrEcoZoneReward R x xNext =
      by classical exact if xNext ∈ R then cstrEconomicStage x + cstrZonePenalty x else -1000 := by
  rfl
/-- Evaluation of `cstrEcoZoneReward` on safe next states `xNext ∈ R`. -/
@[simp] theorem cstrEcoZoneReward_of_mem {R : Set (Fin 2 → ℝ)} {x xNext : Fin 2 → ℝ}
    (hx : xNext ∈ R) : cstrEcoZoneReward R x xNext = cstrEconomicStage x + cstrZonePenalty x := by
  classical simp [cstrEcoZoneReward_def, hx]
/-- Evaluation of `cstrEcoZoneReward` on unsafe next states `xNext ∉ R`. -/
@[simp] theorem cstrEcoZoneReward_of_notMem {R : Set (Fin 2 → ℝ)} {x xNext : Fin 2 → ℝ}
    (hx : xNext ∉ R) : cstrEcoZoneReward R x xNext = -1000 := by
  classical simp [cstrEcoZoneReward_def, hx]

/-- Inside $348 \le x_1 \le 352$, `cstrEcoZoneReward` coincides with `cstrEcoReward`. -/
theorem cstrEcoZoneReward_eq_cstrEcoReward_of_mem_zone (R : Set (Fin 2 → ℝ))
    {x : Fin 2 → ℝ} (hx : 348 ≤ x 1 ∧ x 1 ≤ 352) (xNext : Fin 2 → ℝ) :
    cstrEcoZoneReward R x xNext = cstrEcoReward R x xNext := by
  classical
  have hz : cstrZonePenalty x = 0 := (cstrZonePenalty_eq_zero_iff x).mpr hx
  simp only [cstrEcoZoneReward_def, cstrEcoReward_def, hz, add_zero]

end Rewards

/-! ### 5. Discrete-Time Euler Step and Polytopic Safe Box -/

section EulerSafeBox

/-- Forward-Euler discrete-time CSTR transition map
$x_{k+1} = x_k + \Delta t \cdot f_{\mathrm{CSTR}}(u_{k,0}, w_k, x_k)$. -/
noncomputable def cstrEulerStep (dt : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  x + dt • cstrRHS (u 0) w x
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrEulerStep`. -/
theorem cstrEulerStep_def (dt : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : Fin 2 → ℝ) :
    cstrEulerStep dt x u w = x + dt • cstrRHS (u 0) w x := by rfl
/-- Evaluation lemma for `Papers.«arxiv-2305.15602».cstrEulerStep`. -/
@[simp, grind =] theorem cstrEulerStep_apply (dt : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ)
    (w : Fin 2 → ℝ) (i : Fin 2) :
    cstrEulerStep dt x u w i = x i + dt * cstrRHS (u 0) w x i := by rfl

/-- Affine dependence of `cstrRHS` on the inlet disturbance `w` (using $q / V = 1$). -/
theorem cstrRHS_affine_disturbance (Tc : ℝ) (w x : Fin 2 → ℝ) :
    cstrRHS Tc w x = cstrRHS Tc 0 x + w := by
  ext i; revert i; rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [Pi.add_apply, cstrRHS_zero_eq, cstrRHS_zero_eq, Pi.zero_apply]; ring
  · rw [Pi.add_apply, cstrRHS_one_eq, cstrRHS_one_eq, Pi.zero_apply]; ring

/-- Affine dependence of `cstrEulerStep` on `w`:
`cstrEulerStep dt x u w = cstrEulerStep dt x u 0 + dt • w`. -/
theorem cstrEulerStep_affine_disturbance (dt : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ)
    (w : Fin 2 → ℝ) : cstrEulerStep dt x u w = cstrEulerStep dt x u 0 + dt • w := by
  rw [cstrEulerStep_def, cstrEulerStep_def, cstrRHS_affine_disturbance, smul_add]; abel

/-- Polytopic safe box `cstrSafeBox = [0.42, 0.58] × [349, 351]`. -/
def cstrSafeBox : Set (Fin 2 → ℝ) := {x | 0.42 ≤ x 0 ∧ x 0 ≤ 0.58 ∧ 349 ≤ x 1 ∧ x 1 ≤ 351}
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrSafeBox`. -/
theorem cstrSafeBox_def :
    cstrSafeBox = {x : Fin 2 → ℝ | 0.42 ≤ x 0 ∧ x 0 ≤ 0.58 ∧ 349 ≤ x 1 ∧ x 1 ≤ 351} := by rfl
/-- Membership characterization for `Papers.«arxiv-2305.15602».cstrSafeBox`. -/
@[simp, grind =] theorem mem_cstrSafeBox_iff {x : Fin 2 → ℝ} :
    x ∈ cstrSafeBox ↔ 0.42 ≤ x 0 ∧ x 0 ≤ 0.58 ∧ 349 ≤ x 1 ∧ x 1 ≤ 351 := Iff.rfl

/-- Right-hand side vector for the half-space presentation of `cstrSafeBox`. -/
def cstrSafeBoxRHS : Fin 4 → ℝ :=
  fun i ↦ if i = 0 then -0.42 else if i = 1 then 0.58 else if i = 2 then -349 else 351
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrSafeBoxRHS`. -/
theorem cstrSafeBoxRHS_def :
    cstrSafeBoxRHS = fun i : Fin 4 ↦
      if i = 0 then -0.42 else if i = 1 then 0.58 else if i = 2 then -349 else 351 := by rfl

/-- `cstrSafeBox` equals `Matrix.matrixPolyhedron cstrBoxMatrix cstrSafeBoxRHS`. -/
theorem cstrSafeBox_eq_matrixPolyhedron :
    cstrSafeBox = Matrix.matrixPolyhedron cstrBoxMatrix cstrSafeBoxRHS := by
  ext x; rw [mem_cstrSafeBox_iff, mem_matrixPolyhedron_cstrBoxMatrix_iff]
  simp only [cstrSafeBoxRHS_def]; norm_num

/-- Convexity of the safe box `Papers.«arxiv-2305.15602».cstrSafeBox`. -/
theorem convex_cstrSafeBox : Convex ℝ cstrSafeBox := by
  rw [cstrSafeBox_eq_matrixPolyhedron]
  exact Matrix.convex_matrixPolyhedron cstrBoxMatrix cstrSafeBoxRHS

/-- Topological closedness of the safe box `Papers.«arxiv-2305.15602».cstrSafeBox`. -/
theorem isClosed_cstrSafeBox : IsClosed cstrSafeBox := by
  rw [cstrSafeBox_eq_matrixPolyhedron]
  exact Matrix.isClosed_matrixPolyhedron cstrBoxMatrix cstrSafeBoxRHS

/-- `cstrSafeBox` lies inside the physical state box `cstrStateBox`. -/
theorem cstrSafeBox_subset_cstrStateBox : cstrSafeBox ⊆ cstrStateBox := by
  intro x hx; rw [mem_cstrSafeBox_iff] at hx; rw [mem_cstrStateBox_iff]
  refine ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩

/-- Inside `cstrSafeBox`, `cstrEcoZoneReward` strictly exceeds `-1000` whenever `xNext ∈ R`. -/
theorem cstrEcoZoneReward_gt_penalty_of_mem_safeBox {R : Set (Fin 2 → ℝ)} {x xNext : Fin 2 → ℝ}
    (hx : x ∈ cstrSafeBox) (hxNext : xNext ∈ R) : -1000 < cstrEcoZoneReward R x xNext := by
  have hx_state : x ∈ cstrStateBox := cstrSafeBox_subset_cstrStateBox hx
  have hx_zone : 348 ≤ x 1 ∧ x 1 ≤ 352 := by
    rw [mem_cstrSafeBox_iff] at hx; exact ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  rw [cstrEcoZoneReward_eq_cstrEcoReward_of_mem_zone R hx_zone xNext, cstrEcoReward_of_mem hxNext]
  exact cstrEconomicStage_gt_penalty_of_mem hx_state

end EulerSafeBox

/-! ### 6. Steady-State Characterization and Optimization (`\label{eqn:ss_opt}`) -/

section SteadyState

/-- Nominal steady-state predicate `cstrRHS Tc 0 x = 0` for state `x` and coolant input `Tc`. -/
def IsCSTRSteadyState (x : Fin 2 → ℝ) (Tc : ℝ) : Prop := cstrRHS Tc 0 x = 0
/-- Definitional equality for `Papers.«arxiv-2305.15602».IsCSTRSteadyState`. -/
theorem isCSTRSteadyState_def (x : Fin 2 → ℝ) (Tc : ℝ) :
    IsCSTRSteadyState x Tc = (cstrRHS Tc 0 x = 0) := by rfl

/-- Closed-form coolant temperature `Tc` balancing the nominal CSTR energy equation at `T`. -/
noncomputable def cstrSteadyInput (T : ℝ) : ℝ :=
  T + (239 / 500) * (T - 350) - 100 * (cstrRateCoeff T / (1 + cstrRateCoeff T))
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrSteadyInput`. -/
theorem cstrSteadyInput_def (T : ℝ) :
    cstrSteadyInput T =
      T + (239 / 500) * (T - 350) - 100 * (cstrRateCoeff T / (1 + cstrRateCoeff T)) := by rfl

/-- Exact closed-form steady-state characterization: `(x, Tc)` is a nominal steady state iff
`x 0 = 1 / (1 + cstrRateCoeff (x 1))` and `Tc = cstrSteadyInput (x 1)`. -/
theorem isCSTRSteadyState_iff (x : Fin 2 → ℝ) (Tc : ℝ) :
    IsCSTRSteadyState x Tc ↔
      x 0 = 1 / (1 + cstrRateCoeff (x 1)) ∧
        Tc = x 1 + (239 / 500) * (x 1 - 350) -
          100 * (cstrRateCoeff (x 1) / (1 + cstrRateCoeff (x 1))) := by
  have hk_pos : 0 < 1 + cstrRateCoeff (x 1) := by linarith [cstrRateCoeff_pos (x 1)]
  have hk_ne : 1 + cstrRateCoeff (x 1) ≠ 0 := hk_pos.ne'
  rw [isCSTRSteadyState_def, funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, cstrRHS_zero_eq, cstrRHS_one_eq, add_zero]
  constructor
  · rintro ⟨h0, h1⟩
    have hx0 : x 0 = 1 / (1 + cstrRateCoeff (x 1)) := by field_simp [hk_ne]; linarith
    refine ⟨hx0, ?_⟩
    rw [hx0] at h1; field_simp [hk_ne] at h1 ⊢; linarith
  · rintro ⟨hx0, hTc⟩
    rw [hx0, hTc]
    exact ⟨by field_simp [hk_ne]; norm_num, by field_simp [hk_ne]; ring⟩

/-- Every nominal steady state has reactant concentration strictly inside `(0, 1)`. -/
theorem cstrSteadyState_conc_mem_Ioo {x : Fin 2 → ℝ} {Tc : ℝ}
    (hss : IsCSTRSteadyState x Tc) : x 0 ∈ Set.Ioo 0 1 := by
  have hx0 := ((isCSTRSteadyState_iff x Tc).mp hss).1
  have hk := cstrRateCoeff_pos (x 1)
  rw [Set.mem_Ioo, hx0]
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Every temperature `T ∈ [345, 355]` admits a nominal steady state `(x, Tc)` with `x 1 = T` and
`x ∈ cstrStateBox`. -/
theorem exists_cstrSteadyState_of_temp {T : ℝ} (hT : T ∈ Set.Icc 345 355) :
    ∃ (x : Fin 2 → ℝ) (Tc : ℝ), x 1 = T ∧ x ∈ cstrStateBox ∧ IsCSTRSteadyState x Tc := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / (1 + cstrRateCoeff T) else T
  let Tc : ℝ := cstrSteadyInput T
  have hx1_eq : x 1 = T := rfl
  have hss : IsCSTRSteadyState x Tc := by
    rw [isCSTRSteadyState_iff, hx1_eq]; exact ⟨rfl, cstrSteadyInput_def T⟩
  have hconc := cstrSteadyState_conc_mem_Ioo hss
  refine ⟨x, Tc, hx1_eq, ?_, hss⟩
  rw [mem_cstrStateBox_iff, hx1_eq]
  exact ⟨hconc.1.le, hconc.2.le, hT.1, hT.2⟩

/-- At steady state, `fun _ ↦ x` is a global CSTR ODE solution for `fun _ ↦ Tc` and `w = 0`. -/
theorem isCSTRODESol_const_of_isCSTRSteadyState {x : Fin 2 → ℝ} {Tc : ℝ}
    (hss : IsCSTRSteadyState x Tc) :
    IsCSTRODESol (fun _ ↦ Tc) (fun _ ↦ 0) (fun _ ↦ x) Set.univ := by
  intro t _
  rw [isCSTRSteadyState_def] at hss
  rw [congr_fun hss 0, congr_fun hss 1]
  exact ⟨hasDerivAt_const t (x 0), hasDerivAt_const t (x 1)⟩

/-- For `dt ≠ 0`, `IsCSTRSteadyState x (u 0)` iff `cstrEulerStep dt x u 0 = x`. -/
theorem isCSTRSteadyState_iff_cstrEulerStep_eq {dt : ℝ} (hdt : dt ≠ 0) (x : Fin 2 → ℝ)
    (u : Fin 1 → ℝ) : IsCSTRSteadyState x (u 0) ↔ cstrEulerStep dt x u 0 = x := by
  rw [isCSTRSteadyState_def, cstrEulerStep_def]
  constructor
  · intro h; rw [h, smul_zero, add_zero]
  · intro h
    have hsm : dt • cstrRHS (u 0) 0 x = 0 := by
      have := congrArg (fun v ↦ v - x) h; simpa using this
    exact (smul_eq_zero.mp hsm).resolve_left hdt

/-- Feasible pairs `(x_s, u_s)` for the steady-state economic optimization problem. -/
def cstrSteadyStateOptFeasible {c : ℕ} (A : Matrix (Fin c) (Fin 2) ℝ) (b : Fin c → ℝ)
    (dt : ℝ) : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  {p | p.1 - cstrEulerStep dt p.1 p.2 0 = 0 ∧ p.1 ∈ Matrix.matrixPolyhedron A b}
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrSteadyStateOptFeasible`. -/
theorem cstrSteadyStateOptFeasible_def {c : ℕ} (A : Matrix (Fin c) (Fin 2) ℝ) (b : Fin c → ℝ)
    (dt : ℝ) :
    cstrSteadyStateOptFeasible A b dt =
      {p | p.1 - cstrEulerStep dt p.1 p.2 0 = 0 ∧ p.1 ∈ Matrix.matrixPolyhedron A b} := by rfl

/-- Optimal steady-state economic value $\sup l_e(x_s)$ over `cstrSteadyStateOptFeasible A b dt`.
-/
noncomputable def cstrSteadyStateOptValue {c : ℕ} (A : Matrix (Fin c) (Fin 2) ℝ) (b : Fin c → ℝ)
    (dt : ℝ) : ℝ :=
  sSup (cstrEconomicStage '' (Prod.fst '' cstrSteadyStateOptFeasible A b dt))
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrSteadyStateOptValue`. -/
theorem cstrSteadyStateOptValue_def {c : ℕ} (A : Matrix (Fin c) (Fin 2) ℝ) (b : Fin c → ℝ)
    (dt : ℝ) :
    cstrSteadyStateOptValue A b dt =
      sSup (cstrEconomicStage '' (Prod.fst '' cstrSteadyStateOptFeasible A b dt)) := by rfl

/-- For `dt ≠ 0`, `(x, u) ∈ cstrSteadyStateOptFeasible A b dt` iff `IsCSTRSteadyState x (u 0)` and
`x ∈ Matrix.matrixPolyhedron A b`. -/
theorem mem_cstrSteadyStateOptFeasible_iff {c : ℕ} (A : Matrix (Fin c) (Fin 2) ℝ) (b : Fin c → ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (x, u) ∈ cstrSteadyStateOptFeasible A b dt ↔
      IsCSTRSteadyState x (u 0) ∧ x ∈ Matrix.matrixPolyhedron A b := by
  rw [cstrSteadyStateOptFeasible_def]
  change (x - cstrEulerStep dt x u 0 = 0 ∧ x ∈ Matrix.matrixPolyhedron A b) ↔ _
  rw [sub_eq_zero, eq_comm, isCSTRSteadyState_iff_cstrEulerStep_eq hdt]

/-- Whenever `Matrix.matrixPolyhedron A b ⊆ cstrStateBox` and `cstrSteadyStateOptFeasible A b dt`
is nonempty, `cstrSteadyStateOptValue A b dt ∈ [0, 10000]`. -/
theorem cstrSteadyStateOptValue_bounds_of_subset_stateBox {c : ℕ}
    {A : Matrix (Fin c) (Fin 2) ℝ} {b : Fin c → ℝ} {dt : ℝ}
    (hne : (cstrSteadyStateOptFeasible A b dt).Nonempty)
    (hsub : Matrix.matrixPolyhedron A b ⊆ cstrStateBox) :
    0 ≤ cstrSteadyStateOptValue A b dt ∧ cstrSteadyStateOptValue A b dt ≤ 10000 := by
  have himg_ne :
      (cstrEconomicStage '' (Prod.fst '' cstrSteadyStateOptFeasible A b dt)).Nonempty :=
    (hne.image Prod.fst).image cstrEconomicStage
  have hmem_state : ∀ p ∈ cstrSteadyStateOptFeasible A b dt, p.1 ∈ cstrStateBox := fun p hp ↦ by
    rw [cstrSteadyStateOptFeasible_def] at hp; exact hsub hp.2
  have hbdd :
      BddAbove (cstrEconomicStage '' (Prod.fst '' cstrSteadyStateOptFeasible A b dt)) := by
    refine ⟨10000, ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact (cstrEconomicStage_bounds_of_mem (hmem_state p hp)).2
  rw [cstrSteadyStateOptValue_def]
  constructor
  · obtain ⟨p, hp⟩ := hne
    exact (cstrEconomicStage_bounds_of_mem (hmem_state p hp)).1.trans
      (le_csSup hbdd ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩)
  · refine csSup_le himg_ne ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact (cstrEconomicStage_bounds_of_mem (hmem_state p hp)).2

/-- Economic stage objective evaluated at the unique steady state for reactor temperature `T`. -/
noncomputable def cstrSteadyStateEcon (T : ℝ) : ℝ :=
  cstrEconomicStage (fun i ↦ if i = 0 then 1 / (1 + cstrRateCoeff T) else T)
/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrSteadyStateEcon`. -/
theorem cstrSteadyStateEcon_def (T : ℝ) :
    cstrSteadyStateEcon T =
      cstrEconomicStage (fun i ↦ if i = 0 then 1 / (1 + cstrRateCoeff T) else T) := by rfl

/-- Higher steady-state temperature in `(0, ∞)` strictly lowers steady-state reactant
concentration `1 / (1 + cstrRateCoeff T)` and strictly increases `cstrSteadyStateEcon`,
explaining why Eq. (32) pushes the steady-state temperature toward the upper boundary. -/
theorem strictMonoOn_cstrSteadyStateEcon : StrictMonoOn cstrSteadyStateEcon (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have hk_lt : cstrRateCoeff T₁ < cstrRateCoeff T₂ := strictMonoOn_cstrRateCoeff hT₁ hT₂ hlt
  have hk1_pos : 0 < 1 + cstrRateCoeff T₁ := by linarith [cstrRateCoeff_pos T₁]
  have hconc_lt : 1 / (1 + cstrRateCoeff T₂) < 1 / (1 + cstrRateCoeff T₁) :=
    div_lt_div_of_pos_left one_pos hk1_pos (by linarith)
  rw [cstrSteadyStateEcon_def, cstrSteadyStateEcon_def, cstrEconomicStage_eq, cstrEconomicStage_eq]
  simp only [↓reduceIte]
  linarith

end SteadyState

end Papers.arxiv_2305_15602
