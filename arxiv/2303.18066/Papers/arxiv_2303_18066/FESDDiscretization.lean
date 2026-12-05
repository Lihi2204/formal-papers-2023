module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Nurkanović, Jonathan Frey, Anton
   Pozharskiy, Moritz Diehl, "Finite Elements with Switch Detection for Direct Optimal Control
   of Nonsmooth Systems with Set-Valued Step Functions", arXiv:2303.18066,
   https://arxiv.org/abs/2303.18066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RadauCollocation
public import Papers.arxiv_2303_18066.FilippovStepDCS

/-!
# Finite Elements with Switch Detection (FESD) for Set-Valued Step DCS

This module formalizes Section III of Armin Nurkanović, Jonathan Frey, Anton Pozharskiy, and
Moritz Diehl, *"Finite Elements with Switch Detection for Direct Optimal Control of Nonsmooth
Systems with Set-Valued Step Functions"* (`arXiv:2303.18066v2`), under standard Lean axioms:

1. **Standard Runge–Kutta discretization of the DCS (`\label{eq:dcs_irk_single_step_reformulation}`,
   `\label{eq:dcs_irk_step_reformulation}`)**: differential-representation stage states
   `rkStageState`, connection to `ButcherTableau.IsStageSolution`, `ButcherTableau.stageOut`, and
   `ButcherTableau.IsStifflyAccurate.stageOut_eq_last_stage`, single-element RK DCS residuals
   `IsSingleElementRKDCS` (and equivalence `isSingleElementRKDCS_iff_dae` with `IsStepDAEAlg`), and
   multi-element standard RK discretization `stdRKStateOut` and `IsStdRKDCS`.
2. **Discrete multiplier continuity and initial boundary multipliers
   (`\label{eq:continuity_of_lambda_step_representation}`,
   `\label{rem:lambda00_step_reformulation}`)**: inter-element continuity
   `HasDiscreteMultiplierContinuity` (`\lambda^{\mathrm{p}}_{n,n_s} = \lambda^{\mathrm{p}}_{n+1,0}`
   and `\lambda^{\mathrm{n}}_{n,n_s} = \lambda^{\mathrm{n}}_{n+1,0}`), boundary/stage indexing
   `bndMultiplier`, and pre-computed initial multipliers `initLambdaPos` and `initLambdaNeg`
   satisfying `isStepKKT_initLambda_of_mem_vecStepFun` (Remark 3).
3. **Cross complementarity, Lemma 4, and exact switch detection
   (`\label{eq:cross_cc_true_step_reformulation}`,
   `\label{lem:cross_cc_statemnt_step_representation}`)**: `SatisfiesCrossComplementarity`, all
   four implications of Lemma 4 (`crossComp_lambdaNeg_eq_zero_of_alpha_pos`,
   `crossComp_alpha_eq_zero_of_lambdaNeg_pos`, `crossComp_lambdaPos_eq_zero_of_alpha_lt_one`,
   `crossComp_alpha_eq_one_of_lambdaPos_pos`) valid for all `n_s \ge 1`, and exact switch
   detection `exact_switch_detection_of_active_set_change` forcing
   `\lambda^{\mathrm{p}}_{n,n_s,j} = 0`, `\lambda^{\mathrm{n}}_{n,n_s,j} = 0`, and
   `c_j(x_{n+1}) = 0` at active-set changes.
4. **Step equilibration, compact FESD discretization, and direct OCP MPCC
   (`\label{eq:step_eq_step_reformulation}`, `\label{eq:fesd_compact_step_representation}`,
   `\label{eq:ocp_discrete_time}`)**: bilinear switch indicator `switchIndicator`, non-negativity,
   strict positivity without switches, vanishing across switches, uniform-grid recovery
   `step_equilibration_uniform_grid`, compact FESD equations `fesdStateOut` and `IsFESDStep`, and
   the discrete-time optimal control MPCC `IsFESDOCPFeasible`, `fesdOCPObjective`, and
   `IsFESDOCPOptimal`.

## Main declarations

- Standard RK DCS discretization: `rkStageState`, `rkStageState_eq_pi`,
  `isStageSolution_rkStageState`, `rkStageState_last_eq_xNext_of_isStifflyAccurate`,
  `stageOut_rkStageState_eq_xNext`, `IsSingleElementRKDCS`, `isSingleElementRKDCS_iff_dae`,
  `stdRKStateOut`, `IsStdRKDCS`.
- Multiplier continuity & Remark 3: `HasDiscreteMultiplierContinuity`, `bndMultiplier`,
  `initLambdaPos`, `initLambdaNeg`, `initLambdaPos_sub_initLambdaNeg`,
  `isStepKKT_initLambda_of_mem_vecStepFun`.
- Cross complementarity, Lemma 4 & switch detection: `SatisfiesCrossComplementarity`,
  `crossComp_lambdaNeg_eq_zero_of_alpha_pos`, `crossComp_alpha_eq_zero_of_lambdaNeg_pos`,
  `crossComp_lambdaPos_eq_zero_of_alpha_lt_one`, `crossComp_alpha_eq_one_of_lambdaPos_pos`,
  `exact_switch_detection_of_active_set_change`, `exact_switch_detection_of_collocation`.
- Step equilibration, FESD & OCP MPCC: `elementPosActivity`, `elementNegActivity`,
  `switchIndicator`, `switchIndicator_nonneg`, `switchIndicator_pos_of_no_switch`,
  `switchIndicator_eq_zero_of_switch`, `SatisfiesStepEquilibration`,
  `step_equilibration_uniform_grid`, `fesdStateOut`, `IsFESDStep`, `IsFESDOCPFeasible`,
  `fesdOCPObjective`, `IsFESDOCPOptimal`.

## Source correspondence

- `cdc2023_fesd_step.tex` (`arXiv:2303.18066v2`):
  - Section III.A, `\label{eq:dcs_irk_single_step_reformulation}` (Eq. 14): `rkStageState`,
    `rkStageState_eq_pi`, `isStageSolution_rkStageState`,
    `rkStageState_last_eq_xNext_of_isStifflyAccurate`, `stageOut_rkStageState_eq_xNext`,
    `IsSingleElementRKDCS`, `isSingleElementRKDCS_iff_dae`.
  - Section III.A, `\label{eq:dcs_irk_step_reformulation}` (Eq. 15): `stdRKStateOut`, `IsStdRKDCS`.
  - Section III.B, `\label{eq:fesd_standard_comp_step_reformulation}` through
    `\label{rem:lambda00_step_reformulation}` (Eqs. 16–17, Remark 3):
    `HasDiscreteMultiplierContinuity`, `bndMultiplier`, `initLambdaPos`,
    `initLambdaNeg`, `initLambdaPos_nonneg`, `initLambdaNeg_nonneg`,
    `initLambdaPos_sub_initLambdaNeg`, `isStepKKT_initLambda_of_mem_vecStepFun`.
  - Section III.B, `\label{eq:cross_cc_true_step_reformulation}` (Eq. 18) & Lemma 4
    (`\label{lem:cross_cc_statemnt_step_representation}`): `SatisfiesCrossComplementarity`,
    `crossComp_lambdaNeg_eq_zero_of_alpha_pos`, `crossComp_alpha_eq_zero_of_lambdaNeg_pos`,
    `crossComp_lambdaPos_eq_zero_of_alpha_lt_one`, `crossComp_alpha_eq_one_of_lambdaPos_pos`,
    `exact_switch_detection_of_active_set_change`, `exact_switch_detection_of_collocation`.
  - Section III.C, `\label{eq:step_eq_step_reformulation}` (Eq. 19): `elementPosActivity`,
    `elementNegActivity`, `switchIndicator`, `switchIndicator_nonneg`,
    `switchIndicator_pos_of_no_switch`, `switchIndicator_eq_zero_of_switch`,
    `SatisfiesStepEquilibration`, `step_equilibration_uniform_grid`.
  - Section III.D, `\label{eq:fesd_compact_step_representation}` &
    `\label{eq:fesd_compact_algebraic_step_representation}` (Eqs. 20–21): `fesdStateOut`,
    `IsFESDStep`.
  - Section III.E, `\label{eq:ocp_discrete_time}` (Eq. 22): `IsFESDOCPFeasible`,
    `fesdOCPObjective`, `IsFESDOCPOptimal`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2303_18066

/-! ### Section 1: Standard Runge–Kutta Discretization of the DCS -/

section StandardRKDCS

/-- Runge–Kutta stage state `x_n + h_n \sum_{j=1}^{n_s} a_{m,j} v_{n,j}` in the differential
representation (`\label{eq:dcs_irk_single_step_reformulation}`, Eq. 14). -/
def rkStageState {n_x n_s : ℕ} (T : ButcherTableau n_s) (x₀ : Fin n_x → ℝ) (h : ℝ)
    (v : Fin n_s → Fin n_x → ℝ) (m : Fin n_s) : Fin n_x → ℝ :=
  fun k ↦ x₀ k + h * ∑ j : Fin n_s, T.matrix m j * v j k

/-- Definitional expansion of `rkStageState`. -/
lemma rkStageState_def {n_x n_s : ℕ} (T : ButcherTableau n_s) (x₀ : Fin n_x → ℝ) (h : ℝ)
    (v : Fin n_s → Fin n_x → ℝ) (m : Fin n_s) :
    rkStageState T x₀ h v m = fun k ↦ x₀ k + h * ∑ j : Fin n_s, T.matrix m j * v j k :=
  rfl

/-- Componentwise evaluation of `rkStageState`. -/
@[simp, grind =]
lemma rkStageState_apply {n_x n_s : ℕ} (T : ButcherTableau n_s) (x₀ : Fin n_x → ℝ) (h : ℝ)
    (v : Fin n_s → Fin n_x → ℝ) (m : Fin n_s) (k : Fin n_x) :
    rkStageState T x₀ h v m k = x₀ k + h * ∑ j : Fin n_s, T.matrix m j * v j k :=
  rfl

/-- Vector-space form `rkStageState T x₀ h v m = x₀ + h • \sum_j a_{m,j} • v_j`. -/
theorem rkStageState_eq_pi {n_x n_s : ℕ} (T : ButcherTableau n_s) (x₀ : Fin n_x → ℝ) (h : ℝ)
    (v : Fin n_s → Fin n_x → ℝ) (m : Fin n_s) :
    rkStageState T x₀ h v m = x₀ + h • ∑ j : Fin n_s, T.matrix m j • v j := by
  ext k
  simp [rkStageState, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- If the stage derivatives satisfy `v m = g (rkStageState T x₀ h v m)` for a vector field `g`,
then `rkStageState T x₀ h v` is a Runge–Kutta stage solution (`ButcherTableau.IsStageSolution`). -/
theorem isStageSolution_rkStageState {n_x n_s : ℕ} (T : ButcherTableau n_s)
    {g : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {x₀ : Fin n_x → ℝ} {h : ℝ}
    {v : Fin n_s → Fin n_x → ℝ} (hv : ∀ m : Fin n_s, v m = g (rkStageState T x₀ h v m)) :
    T.IsStageSolution g h x₀ (rkStageState T x₀ h v) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  intro m
  rw [rkStageState_eq_pi]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hv j]

/-- Under `v m = g (rkStageState T x₀ h v m)`, the differential-representation state readout
coincides with `ButcherTableau.stageOut g h x₀ (rkStageState T x₀ h v)`. -/
theorem stageOut_rkStageState_eq_xNext {n_x n_s : ℕ} (T : ButcherTableau n_s)
    {g : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {x₀ xNext : Fin n_x → ℝ} {h : ℝ}
    {v : Fin n_s → Fin n_x → ℝ} (hv : ∀ m : Fin n_s, v m = g (rkStageState T x₀ h v m))
    (hxNext : ∀ k : Fin n_x, xNext k = x₀ k + h * ∑ m : Fin n_s, T.weights m * v m k) :
    T.stageOut g h x₀ (rkStageState T x₀ h v) = xNext := by
  ext k
  rw [ButcherTableau.stageOut_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, hxNext k]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, ← hv m]

/-- For a stiffly accurate `(M + 1)`-stage Butcher tableau (`T.IsStifflyAccurate`), the final
stage state `rkStageState T x₀ h v (Fin.last M)` coincides identically with `xNext`. -/
theorem rkStageState_last_eq_xNext_of_isStifflyAccurate {n_x M : ℕ}
    {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate)
    {x₀ xNext : Fin n_x → ℝ} {h : ℝ} {v : Fin (M + 1) → Fin n_x → ℝ}
    (hxNext : ∀ k : Fin n_x, xNext k = x₀ k + h * ∑ m : Fin (M + 1), T.weights m * v m k) :
    rkStageState T x₀ h v (Fin.last M) = xNext := by
  ext k
  rw [rkStageState_apply, hxNext k]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]

/-- Single-element Runge–Kutta DCS equations
`0 = G_{\mathrm{irk}}(x_n^{\mathrm{next}}, Z_n, h_n, q)`
(`\label{eq:dcs_irk_single_step_reformulation}`, Eq. 14). -/
def IsSingleElementRKDCS {U : Type*} {n_x n_f n_c n_s : ℕ}
    (T : ButcherTableau n_s) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (x₀ xNext : Fin n_x → ℝ) (h : ℝ) (q : U)
    (v : Fin n_s → Fin n_x → ℝ) (θ : Fin n_s → Fin n_f → ℝ)
    (α lamP lamN : Fin n_s → Fin n_c → ℝ) : Prop :=
  (∀ (m : Fin n_s) (k : Fin n_x),
    v m k = ∑ i : Fin n_f, f i (rkStageState T x₀ h v m) q k * θ m i) ∧
    (∀ m : Fin n_s,
      IsStepDCSAlg S c (rkStageState T x₀ h v m) (θ m) (α m) (lamP m) (lamN m)) ∧
    (∀ k : Fin n_x, xNext k = x₀ k + h * ∑ m : Fin n_s, T.weights m * v m k)

/-- Definitional expansion of `IsSingleElementRKDCS`. -/
theorem isSingleElementRKDCS_def {U : Type*} {n_x n_f n_c n_s : ℕ}
    (T : ButcherTableau n_s) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (x₀ xNext : Fin n_x → ℝ) (h : ℝ) (q : U)
    (v : Fin n_s → Fin n_x → ℝ) (θ : Fin n_s → Fin n_f → ℝ)
    (α lamP lamN : Fin n_s → Fin n_c → ℝ) :
    IsSingleElementRKDCS T S f c x₀ xNext h q v θ α lamP lamN ↔
      (∀ (m : Fin n_s) (k : Fin n_x),
        v m k = ∑ i : Fin n_f, f i (rkStageState T x₀ h v m) q k * θ m i) ∧
        (∀ m : Fin n_s,
          IsStepDCSAlg S c (rkStageState T x₀ h v m) (θ m) (α m) (lamP m) (lamN m)) ∧
        (∀ k : Fin n_x, xNext k = x₀ k + h * ∑ m : Fin n_s, T.weights m * v m k) :=
  Iff.rfl

/-- Equivalence of `IsSingleElementRKDCS` with the nonsmooth DAE residual formulation
`IsStepDAEAlg` using the Fischer–Burmeister C-function. -/
theorem isSingleElementRKDCS_iff_dae {U : Type*} {n_x n_f n_c n_s : ℕ}
    (T : ButcherTableau n_s) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (x₀ xNext : Fin n_x → ℝ) (h : ℝ) (q : U)
    (v : Fin n_s → Fin n_x → ℝ) (θ : Fin n_s → Fin n_f → ℝ)
    (α lamP lamN : Fin n_s → Fin n_c → ℝ) :
    IsSingleElementRKDCS T S f c x₀ xNext h q v θ α lamP lamN ↔
      (∀ (m : Fin n_s) (k : Fin n_x),
        v m k = ∑ i : Fin n_f, f i (rkStageState T x₀ h v m) q k * θ m i) ∧
        (∀ m : Fin n_s,
          IsStepDAEAlg S c (rkStageState T x₀ h v m) (θ m) (α m) (lamP m) (lamN m)) ∧
        (∀ k : Fin n_x, xNext k = x₀ k + h * ∑ m : Fin n_s, T.weights m * v m k) := by
  simp only [isSingleElementRKDCS_def, isStepDAEAlg_iff_isStepDCSAlg]

/-- On a single finite element with a stiffly accurate `(M + 1)`-stage tableau,
`IsSingleElementRKDCS` forces the final stage state to equal `xNext`. -/
theorem IsSingleElementRKDCS.rkStageState_last_eq_xNext {U : Type*} {n_x n_f n_c M : ℕ}
    {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate)
    {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    {f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ)}
    {c : (Fin n_x → ℝ) → (Fin n_c → ℝ)}
    {x₀ xNext : Fin n_x → ℝ} {h : ℝ} {q : U}
    {v : Fin (M + 1) → Fin n_x → ℝ} {θ : Fin (M + 1) → Fin n_f → ℝ}
    {α lamP lamN : Fin (M + 1) → Fin n_c → ℝ}
    (hrk : IsSingleElementRKDCS T S f c x₀ xNext h q v θ α lamP lamN) :
    rkStageState T x₀ h v (Fin.last M) = xNext :=
  rkStageState_last_eq_xNext_of_isStifflyAccurate hSA hrk.2.2

/-- On a single finite element with a stiffly accurate `(M + 1)`-stage tableau, the algebraic DCS
conditions hold directly at the endpoint state `xNext` with the final-stage variables. -/
theorem IsSingleElementRKDCS.isStepDCSAlg_xNext_of_isStifflyAccurate {U : Type*}
    {n_x n_f n_c M : ℕ} {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate)
    {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    {f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ)}
    {c : (Fin n_x → ℝ) → (Fin n_c → ℝ)}
    {x₀ xNext : Fin n_x → ℝ} {h : ℝ} {q : U}
    {v : Fin (M + 1) → Fin n_x → ℝ} {θ : Fin (M + 1) → Fin n_f → ℝ}
    {α lamP lamN : Fin (M + 1) → Fin n_c → ℝ}
    (hrk : IsSingleElementRKDCS T S f c x₀ xNext h q v θ α lamP lamN) :
    IsStepDCSAlg S c xNext (θ (Fin.last M)) (α (Fin.last M))
      (lamP (Fin.last M)) (lamN (Fin.last M)) := by
  rw [← hrk.rkStageState_last_eq_xNext hSA]
  exact hrk.2.1 (Fin.last M)

/-- Standard multi-element RK state transition map
`F_{\mathrm{std}}(\mathbf{Z}) = x_{N_{\mathrm{FE}}}`
(`\label{eq:dcs_irk_step_reformulation}`, Eq. 15a). -/
def stdRKStateOut {N_FE n_x : ℕ} (x : Fin (N_FE + 1) → Fin n_x → ℝ) : Fin n_x → ℝ :=
  x (Fin.last N_FE)

/-- Definitional expansion of `stdRKStateOut`. -/
lemma stdRKStateOut_def {N_FE n_x : ℕ} (x : Fin (N_FE + 1) → Fin n_x → ℝ) :
    stdRKStateOut x = x (Fin.last N_FE) :=
  rfl

/-- Evaluation formula for `stdRKStateOut`. -/
@[simp, grind =]
lemma stdRKStateOut_apply {N_FE n_x : ℕ} (x : Fin (N_FE + 1) → Fin n_x → ℝ) :
    stdRKStateOut x = x (Fin.last N_FE) :=
  rfl

/-- Multi-element standard RK discretization `0 = G_{\mathrm{std}}(\mathbf{Z}, \mathbf{h}, s_0, q)`
across `N_FE` finite elements (`\label{eq:dcs_irk_step_reformulation}`, Eq. 15b). -/
def IsStdRKDCS {U : Type*} {N_FE n_x n_f n_c n_s : ℕ}
    (T : ButcherTableau n_s) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (s₀ : Fin n_x → ℝ) (q : U) (h : Fin N_FE → ℝ)
    (x : Fin (N_FE + 1) → Fin n_x → ℝ)
    (v : Fin N_FE → Fin n_s → Fin n_x → ℝ)
    (θ : Fin N_FE → Fin n_s → Fin n_f → ℝ)
    (α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ) : Prop :=
  x 0 = s₀ ∧
    ∀ n : Fin N_FE,
      IsSingleElementRKDCS T S f c (x n.castSucc) (x n.succ) (h n) q
        (v n) (θ n) (α n) (lamP n) (lamN n)

/-- Definitional expansion of `IsStdRKDCS`. -/
theorem isStdRKDCS_def {U : Type*} {N_FE n_x n_f n_c n_s : ℕ}
    (T : ButcherTableau n_s) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (s₀ : Fin n_x → ℝ) (q : U) (h : Fin N_FE → ℝ)
    (x : Fin (N_FE + 1) → Fin n_x → ℝ)
    (v : Fin N_FE → Fin n_s → Fin n_x → ℝ)
    (θ : Fin N_FE → Fin n_s → Fin n_f → ℝ)
    (α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ) :
    IsStdRKDCS T S f c s₀ q h x v θ α lamP lamN ↔
      x 0 = s₀ ∧
        ∀ n : Fin N_FE,
          IsSingleElementRKDCS T S f c (x n.castSucc) (x n.succ) (h n) q
            (v n) (θ n) (α n) (lamP n) (lamN n) :=
  Iff.rfl

/-- Every stage of a standard RK DCS solution satisfies `IsStepKKT` at its stage state. -/
theorem IsStdRKDCS.isStepKKT_stage {U : Type*} {N_FE n_x n_f n_c n_s : ℕ}
    {T : ButcherTableau n_s} {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    {f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ)}
    {c : (Fin n_x → ℝ) → (Fin n_c → ℝ)}
    {s₀ : Fin n_x → ℝ} {q : U} {h : Fin N_FE → ℝ}
    {x : Fin (N_FE + 1) → Fin n_x → ℝ}
    {v : Fin N_FE → Fin n_s → Fin n_x → ℝ}
    {θ : Fin N_FE → Fin n_s → Fin n_f → ℝ}
    {α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hstd : IsStdRKDCS T S f c s₀ q h x v θ α lamP lamN)
    (n : Fin N_FE) (m : Fin n_s) :
    IsStepKKT (c (rkStageState T (x n.castSucc) (h n) (v n) m))
      (α n m) (lamP n m) (lamN n m) :=
  ((hstd.2 n).2.1 m).2

/-- For a stiffly accurate `(M + 1)`-stage tableau, every element endpoint `x n.succ` satisfies
`IsStepKKT` with the final-stage variables of element `n`. -/
theorem IsStdRKDCS.isStepKKT_succ_of_isStifflyAccurate {U : Type*} {N_FE n_x n_f n_c M : ℕ}
    {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate)
    {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    {f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ)}
    {c : (Fin n_x → ℝ) → (Fin n_c → ℝ)}
    {s₀ : Fin n_x → ℝ} {q : U} {h : Fin N_FE → ℝ}
    {x : Fin (N_FE + 1) → Fin n_x → ℝ}
    {v : Fin N_FE → Fin (M + 1) → Fin n_x → ℝ}
    {θ : Fin N_FE → Fin (M + 1) → Fin n_f → ℝ}
    {α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ}
    (hstd : IsStdRKDCS T S f c s₀ q h x v θ α lamP lamN) (n : Fin N_FE) :
    IsStepKKT (c (x n.succ)) (α n (Fin.last M)) (lamP n (Fin.last M)) (lamN n (Fin.last M)) :=
  ((hstd.2 n).isStepDCSAlg_xNext_of_isStifflyAccurate hSA).2

end StandardRKDCS

/-! ### Section 2: Discrete Multiplier Continuity and Initial Multipliers -/

section MultiplierContinuity

/-- Discrete inter-element continuity (`\label{eq:continuity_of_lambda_step_representation}`,
Eq. 17): `\lambda^{\mathrm{p}}_{n,n_s} = \lambda^{\mathrm{p}}_{n+1,0}` and
`\lambda^{\mathrm{n}}_{n,n_s} = \lambda^{\mathrm{n}}_{n+1,0}` across every interior boundary
`n + 1 < N_FE`. -/
def HasDiscreteMultiplierContinuity {N_FE n_c M : ℕ}
    (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ)
    (lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ) : Prop :=
  ∀ (n : ℕ) (hn : n + 1 < N_FE),
    lamP0 ⟨n + 1, hn⟩ = lamP ⟨n, Nat.lt_of_succ_lt hn⟩ (Fin.last M) ∧
      lamN0 ⟨n + 1, hn⟩ = lamN ⟨n, Nat.lt_of_succ_lt hn⟩ (Fin.last M)

/-- Definitional expansion of `HasDiscreteMultiplierContinuity`. -/
theorem hasDiscreteMultiplierContinuity_def {N_FE n_c M : ℕ}
    (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ)
    (lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ) :
    HasDiscreteMultiplierContinuity lamP0 lamN0 lamP lamN ↔
      ∀ (n : ℕ) (hn : n + 1 < N_FE),
        lamP0 ⟨n + 1, hn⟩ = lamP ⟨n, Nat.lt_of_succ_lt hn⟩ (Fin.last M) ∧
          lamN0 ⟨n + 1, hn⟩ = lamN ⟨n, Nat.lt_of_succ_lt hn⟩ (Fin.last M) :=
  Iff.rfl

/-- Indexed multiplier value `\lambda_{n, m'}` on finite element `n` for `m' \in \{0, \dots, n_s\}`,
where `none` represents the left boundary `m' = 0` and `some r` represents stage `r + 1`. -/
def bndMultiplier {N_FE n_c n_s : ℕ}
    (lam0 : Fin N_FE → Fin n_c → ℝ) (lam : Fin N_FE → Fin n_s → Fin n_c → ℝ)
    (n : Fin N_FE) (m' : Option (Fin n_s)) : Fin n_c → ℝ :=
  match m' with
  | none => lam0 n
  | some r => lam n r

/-- Evaluation of `bndMultiplier` at the left boundary `m' = none` (`m' = 0`). -/
@[simp, grind =]
lemma bndMultiplier_none {N_FE n_c n_s : ℕ}
    (lam0 : Fin N_FE → Fin n_c → ℝ) (lam : Fin N_FE → Fin n_s → Fin n_c → ℝ)
    (n : Fin N_FE) :
    bndMultiplier lam0 lam n none = lam0 n :=
  rfl

/-- Evaluation of `bndMultiplier` at an internal stage `m' = some r`. -/
@[simp, grind =]
lemma bndMultiplier_some {N_FE n_c n_s : ℕ}
    (lam0 : Fin N_FE → Fin n_c → ℝ) (lam : Fin N_FE → Fin n_s → Fin n_c → ℝ)
    (n : Fin N_FE) (r : Fin n_s) :
    bndMultiplier lam0 lam n (some r) = lam n r :=
  rfl

/-- Pre-computed initial upper-bound multiplier `\lambda^{\mathrm{p}}_{0,0} = \max(c(x_0), 0)`
(Remark 3, `\label{rem:lambda00_step_reformulation}`). -/
def initLambdaPos {n_c : ℕ} (y : Fin n_c → ℝ) : Fin n_c → ℝ :=
  fun j ↦ max (y j) 0

/-- Definitional expansion of `initLambdaPos`. -/
lemma initLambdaPos_def {n_c : ℕ} (y : Fin n_c → ℝ) :
    initLambdaPos y = fun j ↦ max (y j) 0 :=
  rfl

/-- Componentwise evaluation of `initLambdaPos`. -/
@[simp, grind =]
lemma initLambdaPos_apply {n_c : ℕ} (y : Fin n_c → ℝ) (j : Fin n_c) :
    initLambdaPos y j = max (y j) 0 :=
  rfl

/-- Pre-computed initial lower-bound multiplier `\lambda^{\mathrm{n}}_{0,0} = -\min(c(x_0), 0)`
(Remark 3, `\label{rem:lambda00_step_reformulation}`). -/
def initLambdaNeg {n_c : ℕ} (y : Fin n_c → ℝ) : Fin n_c → ℝ :=
  fun j ↦ -min (y j) 0

/-- Definitional expansion of `initLambdaNeg`. -/
lemma initLambdaNeg_def {n_c : ℕ} (y : Fin n_c → ℝ) :
    initLambdaNeg y = fun j ↦ -min (y j) 0 :=
  rfl

/-- Componentwise evaluation of `initLambdaNeg`. -/
@[simp, grind =]
lemma initLambdaNeg_apply {n_c : ℕ} (y : Fin n_c → ℝ) (j : Fin n_c) :
    initLambdaNeg y j = -min (y j) 0 :=
  rfl

/-- Non-negativity of `initLambdaPos y`. -/
theorem initLambdaPos_nonneg {n_c : ℕ} (y : Fin n_c → ℝ) (j : Fin n_c) :
    0 ≤ initLambdaPos y j :=
  le_max_right (y j) 0

/-- Non-negativity of `initLambdaNeg y`. -/
theorem initLambdaNeg_nonneg {n_c : ℕ} (y : Fin n_c → ℝ) (j : Fin n_c) :
    0 ≤ initLambdaNeg y j :=
  neg_nonneg.mpr (min_le_right (y j) 0)

/-- Lagrangian identity `y = \lambda^{\mathrm{p}}_{0,0} - \lambda^{\mathrm{n}}_{0,0}` for
`initLambdaPos` and `initLambdaNeg` (Remark 3, `\label{rem:lambda00_step_reformulation}`). -/
theorem initLambdaPos_sub_initLambdaNeg {n_c : ℕ} (y : Fin n_c → ℝ) (j : Fin n_c) :
    initLambdaPos y j - initLambdaNeg y j = y j := by
  simp only [initLambdaPos_apply, initLambdaNeg_apply, sub_neg_eq_add]
  linarith [max_add_min (y j) 0]

/-- Orthogonality `initLambdaPos y j * initLambdaNeg y j = 0`. -/
theorem initLambdaPos_mul_initLambdaNeg {n_c : ℕ} (y : Fin n_c → ℝ) (j : Fin n_c) :
    initLambdaPos y j * initLambdaNeg y j = 0 := by
  rcases le_total (y j) 0 with hy | hy
  · simp [initLambdaPos_apply, max_eq_right hy]
  · simp [initLambdaNeg_apply, min_eq_right hy]

/-- Remark 3 (`\label{rem:lambda00_step_reformulation}`): for any `\alpha_0 \in \Gamma(c(x_0))`,
the pre-computed multipliers `initLambdaPos (c x_0)` and `initLambdaNeg (c x_0)` satisfy the
parametric LP KKT conditions `IsStepKKT (c x_0) \alpha_0` at `x_0`. -/
theorem isStepKKT_initLambda_of_mem_vecStepFun {E : Type*} {n_c : ℕ}
    {c : E → (Fin n_c → ℝ)} {x₀ : E} {α₀ : Fin n_c → ℝ}
    (hα₀ : α₀ ∈ vecStepFun (c x₀)) :
    IsStepKKT (c x₀) α₀ (initLambdaPos (c x₀)) (initLambdaNeg (c x₀)) := by
  obtain ⟨lamP, lamN, hKKT⟩ := mem_vecStepFun_iff_exists_isStepKKT.mp hα₀
  obtain ⟨hP, hN⟩ := isStepKKT_multipliers_eq hKKT
  have hP_eq : lamP = initLambdaPos (c x₀) := funext fun j ↦ hP j
  have hN_eq : lamN = initLambdaNeg (c x₀) := funext fun j ↦ hN j
  rwa [← hP_eq, ← hN_eq]

end MultiplierContinuity

/-! ### Section 3: Cross Complementarity, Lemma 4, and Exact Switch Detection -/

section CrossComplementarity

/-- Cross complementarity conditions (`\label{eq:cross_cc_true_step_reformulation}`, Eq. 18):
for every finite element `n`, stage `m \in \{1, \dots, n_s\}`, boundary/stage index
`m' \in \{0, \dots, n_s\}` with `m' \neq m`, and switching coordinate `j`,
`\lambda^{\mathrm{n}}_{n,m',j} \alpha_{n,m,j} = 0` and
`\lambda^{\mathrm{p}}_{n,m',j} (1 - \alpha_{n,m,j}) = 0`. -/
def SatisfiesCrossComplementarity {N_FE n_c n_s : ℕ}
    (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ)
    (α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ) : Prop :=
  ∀ (n : Fin N_FE) (m : Fin n_s) (m' : Option (Fin n_s)),
    m' ≠ some m →
    ∀ j : Fin n_c,
      bndMultiplier lamN0 lamN n m' j * α n m j = 0 ∧
        bndMultiplier lamP0 lamP n m' j * (1 - α n m j) = 0

/-- Definitional expansion of `SatisfiesCrossComplementarity`. -/
theorem satisfiesCrossComplementarity_def {N_FE n_c n_s : ℕ}
    (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ)
    (α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ) :
    SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN ↔
      ∀ (n : Fin N_FE) (m : Fin n_s) (m' : Option (Fin n_s)),
        m' ≠ some m →
        ∀ j : Fin n_c,
          bndMultiplier lamN0 lamN n m' j * α n m j = 0 ∧
            bndMultiplier lamP0 lamP n m' j * (1 - α n m j) = 0 :=
  Iff.rfl

/-- Combining cross complementarity (`m' \neq some m`) with standard stage complementarity
(`m' = some m`) yields `\lambda^{\mathrm{n}}_{n,m',j} \alpha_{n,m,j} = 0` for all `m, m'`. -/
theorem bndMultiplier_lamN_mul_alpha_eq_zero {N_FE n_c n_s : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {n : Fin N_FE} {j : Fin n_c}
    (hstdN : ∀ m : Fin n_s, lamN n m j * α n m j = 0)
    (m : Fin n_s) (m' : Option (Fin n_s)) :
    bndMultiplier lamN0 lamN n m' j * α n m j = 0 := by
  by_cases hne : m' = some m
  · subst hne
    exact hstdN m
  · exact (hcross n m m' hne j).1

/-- Combining cross complementarity (`m' \neq some m`) with standard stage complementarity
(`m' = some m`) yields `\lambda^{\mathrm{p}}_{n,m',j} (1 - \alpha_{n,m,j}) = 0` for all `m, m'`. -/
theorem bndMultiplier_lamP_mul_one_sub_alpha_eq_zero {N_FE n_c n_s : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {n : Fin N_FE} {j : Fin n_c}
    (hstdP : ∀ m : Fin n_s, lamP n m j * (1 - α n m j) = 0)
    (m : Fin n_s) (m' : Option (Fin n_s)) :
    bndMultiplier lamP0 lamP n m' j * (1 - α n m j) = 0 := by
  by_cases hne : m' = some m
  · subst hne
    exact hstdP m
  · exact (hcross n m m' hne j).2

/-- **Lemma 4, part 1 (`\label{lem:cross_cc_statemnt_step_representation}`)**:
if `\alpha_{n,m,j} > 0` at some stage `m \in \{1, \dots, n_s\}` of finite element `n`,
then `\lambda^{\mathrm{n}}_{n,m',j} = 0` for all `m' \in \{0, \dots, n_s\}`. -/
theorem crossComp_lambdaNeg_eq_zero_of_alpha_pos {N_FE n_c n_s : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {n : Fin N_FE} {j : Fin n_c}
    (hstdN : ∀ m : Fin n_s, lamN n m j * α n m j = 0)
    {m : Fin n_s} (hα : 0 < α n m j) (m' : Option (Fin n_s)) :
    bndMultiplier lamN0 lamN n m' j = 0 :=
  (mul_eq_zero.mp (bndMultiplier_lamN_mul_alpha_eq_zero hcross hstdN m m')).resolve_right hα.ne'

/-- **Lemma 4, part 2 (`\label{lem:cross_cc_statemnt_step_representation}`)**: if
`\lambda^{\mathrm{n}}_{n,m',j} > 0` for some `m' \in \{0, \dots, n_s\}`, then `\alpha_{n,m,j} = 0`
for all stages `m \in \{1, \dots, n_s\}`. -/
theorem crossComp_alpha_eq_zero_of_lambdaNeg_pos {N_FE n_c n_s : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {n : Fin N_FE} {j : Fin n_c}
    (hstdN : ∀ m : Fin n_s, lamN n m j * α n m j = 0)
    {m' : Option (Fin n_s)} (hlamN : 0 < bndMultiplier lamN0 lamN n m' j) (m : Fin n_s) :
    α n m j = 0 :=
  (mul_eq_zero.mp (bndMultiplier_lamN_mul_alpha_eq_zero hcross hstdN m m')).resolve_left hlamN.ne'

/-- **Lemma 4, part 3 (`\label{lem:cross_cc_statemnt_step_representation}`)**:
if `\alpha_{n,m,j} < 1` at some stage `m \in \{1, \dots, n_s\}` of finite element `n`,
then `\lambda^{\mathrm{p}}_{n,m',j} = 0` for all `m' \in \{0, \dots, n_s\}`. -/
theorem crossComp_lambdaPos_eq_zero_of_alpha_lt_one {N_FE n_c n_s : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {n : Fin N_FE} {j : Fin n_c}
    (hstdP : ∀ m : Fin n_s, lamP n m j * (1 - α n m j) = 0)
    {m : Fin n_s} (hα : α n m j < 1) (m' : Option (Fin n_s)) :
    bndMultiplier lamP0 lamP n m' j = 0 :=
  (mul_eq_zero.mp (bndMultiplier_lamP_mul_one_sub_alpha_eq_zero hcross hstdP m m')).resolve_right
    (sub_pos.mpr hα).ne'

/-- **Lemma 4, part 4 (`\label{lem:cross_cc_statemnt_step_representation}`)**: if
`\lambda^{\mathrm{p}}_{n,m',j} > 0` for some `m' \in \{0, \dots, n_s\}`, then `\alpha_{n,m,j} = 1`
for all stages `m \in \{1, \dots, n_s\}`. -/
theorem crossComp_alpha_eq_one_of_lambdaPos_pos {N_FE n_c n_s : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {n : Fin N_FE} {j : Fin n_c}
    (hstdP : ∀ m : Fin n_s, lamP n m j * (1 - α n m j) = 0)
    {m' : Option (Fin n_s)} (hlamP : 0 < bndMultiplier lamP0 lamP n m' j) (m : Fin n_s) :
    α n m j = 1 := by
  have hsub :=
    (mul_eq_zero.mp (bndMultiplier_lamP_mul_one_sub_alpha_eq_zero hcross hstdP m m')).resolve_left
      hlamP.ne'
  linarith

/-- Remark 3 active-set propagation on the first finite element: when `\lambda^{\mathrm{p}}_{0,0} =
\max(c(x_0), 0)` has `c_j(x_0) > 0`, cross complementarity forces `\alpha_{0, m, j} = 1` across
all stages `m` of element `0`. -/
theorem alpha_zero_eq_one_of_c_zero_pos {K n_c n_s : ℕ}
    {lamP0 lamN0 : Fin (K + 1) → Fin n_c → ℝ}
    {α lamP lamN : Fin (K + 1) → Fin n_s → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {y₀ : Fin n_c → ℝ} (hinitP : lamP0 0 = initLambdaPos y₀)
    {j : Fin n_c} (hstdP : ∀ m : Fin n_s, lamP 0 m j * (1 - α 0 m j) = 0)
    (hy : 0 < y₀ j) (m : Fin n_s) :
    α 0 m j = 1 := by
  have hpos : 0 < bndMultiplier lamP0 lamP 0 none j := by
    rw [bndMultiplier_none, hinitP, initLambdaPos_apply]
    exact lt_max_of_lt_left hy
  exact crossComp_alpha_eq_one_of_lambdaPos_pos hcross hstdP hpos m

/-- Remark 3 active-set propagation on the first finite element: when `\lambda^{\mathrm{n}}_{0,0} =
-\min(c(x_0), 0)` has `c_j(x_0) < 0`, cross complementarity forces `\alpha_{0, m, j} = 0` across
all stages `m` of element `0`. -/
theorem alpha_zero_eq_zero_of_c_zero_neg {K n_c n_s : ℕ}
    {lamP0 lamN0 : Fin (K + 1) → Fin n_c → ℝ}
    {α lamP lamN : Fin (K + 1) → Fin n_s → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {y₀ : Fin n_c → ℝ} (hinitN : lamN0 0 = initLambdaNeg y₀)
    {j : Fin n_c} (hstdN : ∀ m : Fin n_s, lamN 0 m j * α 0 m j = 0)
    (hy : y₀ j < 0) (m : Fin n_s) :
    α 0 m j = 0 := by
  have hpos : 0 < bndMultiplier lamN0 lamN 0 none j := by
    rw [bndMultiplier_none, hinitN, initLambdaNeg_apply]
    have hmin : min (y₀ j) 0 < 0 := min_lt_of_left_lt hy
    linarith
  exact crossComp_alpha_eq_zero_of_lambdaNeg_pos hcross hstdN hpos m

/-- **Exact Switch Detection** (Section III.B): for a stiffly accurate `(M + 1)`-stage RK scheme
satisfying `IsStdRKDCS`, `HasDiscreteMultiplierContinuity`, and `SatisfiesCrossComplementarity`,
any active-set change in switching coordinate `j` between finite elements `n` and `n + 1` forces
`\lambda^{\mathrm{p}}_{n, n_s, j} = 0`, `\lambda^{\mathrm{n}}_{n, n_s, j} = 0`, and
`c_j(x_{n+1}) = 0`. -/
theorem exact_switch_detection_of_active_set_change {U : Type*} {N_FE n_x n_f n_c M : ℕ}
    {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate)
    {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    {f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ)}
    {c : (Fin n_x → ℝ) → (Fin n_c → ℝ)}
    {s₀ : Fin n_x → ℝ} {q : U} {h : Fin N_FE → ℝ}
    {x : Fin (N_FE + 1) → Fin n_x → ℝ}
    {v : Fin N_FE → Fin (M + 1) → Fin n_x → ℝ}
    {θ : Fin N_FE → Fin (M + 1) → Fin n_f → ℝ}
    {α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    (hstd : IsStdRKDCS T S f c s₀ q h x v θ α lamP lamN)
    (hcont : HasDiscreteMultiplierContinuity lamP0 lamN0 lamP lamN)
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {n : ℕ} (hn : n + 1 < N_FE) {j : Fin n_c}
    (hswitch :
      ((∃ m₁ : Fin (M + 1), 0 < α ⟨n, Nat.lt_of_succ_lt hn⟩ m₁ j) ∧
        (∃ m₂ : Fin (M + 1), α ⟨n + 1, hn⟩ m₂ j < 1)) ∨
      ((∃ m₁ : Fin (M + 1), α ⟨n, Nat.lt_of_succ_lt hn⟩ m₁ j < 1) ∧
        (∃ m₂ : Fin (M + 1), 0 < α ⟨n + 1, hn⟩ m₂ j))) :
    lamP ⟨n, Nat.lt_of_succ_lt hn⟩ (Fin.last M) j = 0 ∧
      lamN ⟨n, Nat.lt_of_succ_lt hn⟩ (Fin.last M) j = 0 ∧
      c (x ⟨n + 1, Nat.lt_succ_of_lt hn⟩) j = 0 := by
  let n₀ : Fin N_FE := ⟨n, Nat.lt_of_succ_lt hn⟩
  let n₁ : Fin N_FE := ⟨n + 1, hn⟩
  have hstdN : ∀ k : Fin N_FE, ∀ m : Fin (M + 1), lamN k m j * α k m j = 0 := fun k m ↦
    (Complementarity.isNCPSolution_iff.mp (hstd.isStepKKT_stage k m).2.1).2.2 j
  have hstdP : ∀ k : Fin N_FE, ∀ m : Fin (M + 1), lamP k m j * (1 - α k m j) = 0 := fun k m ↦
    (Complementarity.isNCPSolution_iff.mp (hstd.isStepKKT_stage k m).2.2).2.2 j
  obtain ⟨hcontP, hcontN⟩ := hcont n hn
  have hP0 : lamP n₀ (Fin.last M) j = 0 := by
    rcases hswitch with ⟨_, ⟨m₂, hα₂⟩⟩ | ⟨⟨m₁, hα₁⟩, _⟩
    · have h0 := crossComp_lambdaPos_eq_zero_of_alpha_lt_one hcross (hstdP n₁) hα₂ none
      rw [bndMultiplier_none, hcontP] at h0
      exact h0
    · exact crossComp_lambdaPos_eq_zero_of_alpha_lt_one hcross (hstdP n₀) hα₁ (some (Fin.last M))
  have hN0 : lamN n₀ (Fin.last M) j = 0 := by
    rcases hswitch with ⟨⟨m₁, hα₁⟩, _⟩ | ⟨_, ⟨m₂, hα₂⟩⟩
    · exact crossComp_lambdaNeg_eq_zero_of_alpha_pos hcross (hstdN n₀) hα₁ (some (Fin.last M))
    · have h0 := crossComp_lambdaNeg_eq_zero_of_alpha_pos hcross (hstdN n₁) hα₂ none
      rw [bndMultiplier_none, hcontN] at h0
      exact h0
  have hlag := (hstd.isStepKKT_succ_of_isStifflyAccurate hSA n₀).1 j
  refine ⟨hP0, hN0, ?_⟩
  change c (x n₀.succ) j = 0
  linarith

/-- Exact switch detection specialized to any `(M + 1)`-stage collocation tableau
`ButcherTableau.collocation \xi` with right-endpoint node `c_{n_s} = 1`
(`ButcherTableau.HasRightEndpointNode`). -/
theorem exact_switch_detection_of_collocation {U : Type*} {N_FE n_x n_f n_c M : ℕ}
    {ξ : Fin (M + 1) → ℝ} (hR : (ButcherTableau.collocation ξ).HasRightEndpointNode)
    {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    {f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ)}
    {c : (Fin n_x → ℝ) → (Fin n_c → ℝ)}
    {s₀ : Fin n_x → ℝ} {q : U} {h : Fin N_FE → ℝ}
    {x : Fin (N_FE + 1) → Fin n_x → ℝ}
    {v : Fin N_FE → Fin (M + 1) → Fin n_x → ℝ}
    {θ : Fin N_FE → Fin (M + 1) → Fin n_f → ℝ}
    {α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    (hstd : IsStdRKDCS (ButcherTableau.collocation ξ) S f c s₀ q h x v θ α lamP lamN)
    (hcont : HasDiscreteMultiplierContinuity lamP0 lamN0 lamP lamN)
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {n : ℕ} (hn : n + 1 < N_FE) {j : Fin n_c}
    (hswitch :
      ((∃ m₁ : Fin (M + 1), 0 < α ⟨n, Nat.lt_of_succ_lt hn⟩ m₁ j) ∧
        (∃ m₂ : Fin (M + 1), α ⟨n + 1, hn⟩ m₂ j < 1)) ∨
      ((∃ m₁ : Fin (M + 1), α ⟨n, Nat.lt_of_succ_lt hn⟩ m₁ j < 1) ∧
        (∃ m₂ : Fin (M + 1), 0 < α ⟨n + 1, hn⟩ m₂ j))) :
    lamP ⟨n, Nat.lt_of_succ_lt hn⟩ (Fin.last M) j = 0 ∧
      lamN ⟨n, Nat.lt_of_succ_lt hn⟩ (Fin.last M) j = 0 ∧
      c (x ⟨n + 1, Nat.lt_succ_of_lt hn⟩) j = 0 :=
  exact_switch_detection_of_active_set_change hR.isStifflyAccurate_collocation
    hstd hcont hcross hn hswitch

end CrossComplementarity

/-! ### Section 4: Step Equilibration, Compact FESD Discretization, and OCP MPCC -/

section StepEquilibrationAndOCP

/-- Aggregate positive-mode activity `\sum_{m=1}^{n_s} \alpha_{n,m,j} +
\sum_{m'=0}^{n_s} \lambda^{\mathrm{p}}_{n,m',j}` on finite element `n` in coordinate `j`. -/
def elementPosActivity {N_FE n_c n_s : ℕ}
    (lamP0 : Fin N_FE → Fin n_c → ℝ) (α lamP : Fin N_FE → Fin n_s → Fin n_c → ℝ)
    (n : Fin N_FE) (j : Fin n_c) : ℝ :=
  (∑ m : Fin n_s, α n m j) + (lamP0 n j + ∑ m : Fin n_s, lamP n m j)

/-- Aggregate negative-mode activity `\sum_{m=1}^{n_s} (1 - \alpha_{n,m,j}) +
\sum_{m'=0}^{n_s} \lambda^{\mathrm{n}}_{n,m',j}` on finite element `n` in coordinate `j`. -/
def elementNegActivity {N_FE n_c n_s : ℕ}
    (lamN0 : Fin N_FE → Fin n_c → ℝ) (α lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ)
    (n : Fin N_FE) (j : Fin n_c) : ℝ :=
  (∑ m : Fin n_s, (1 - α n m j)) + (lamN0 n j + ∑ m : Fin n_s, lamN n m j)

/-- Step-equilibration switch indicator `\eta_n(\mathbf{A}, \mathbf{\Lambda}^{\mathrm{p}},
\mathbf{\Lambda}^{\mathrm{n}})` (`\label{eq:step_eq_step_reformulation}`, Eq. 19) across the
boundary between consecutive finite elements `nPrev` and `nCurr`. -/
def switchIndicator {N_FE n_c n_s : ℕ}
    (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ)
    (α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ)
    (nPrev nCurr : Fin N_FE) : ℝ :=
  ∏ j : Fin n_c,
    (elementPosActivity lamP0 α lamP nPrev j * elementPosActivity lamP0 α lamP nCurr j +
      elementNegActivity lamN0 α lamN nPrev j * elementNegActivity lamN0 α lamN nCurr j)

/-- Definitional expansion of `switchIndicator`. -/
theorem switchIndicator_def {N_FE n_c n_s : ℕ}
    (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ)
    (α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ)
    (nPrev nCurr : Fin N_FE) :
    switchIndicator lamP0 lamN0 α lamP lamN nPrev nCurr =
      ∏ j : Fin n_c,
        (elementPosActivity lamP0 α lamP nPrev j * elementPosActivity lamP0 α lamP nCurr j +
          elementNegActivity lamN0 α lamN nPrev j * elementNegActivity lamN0 α lamN nCurr j) :=
  rfl

private lemma elementPosActivity_nonneg {N_FE n_c n_s : ℕ}
    {lamP0 : Fin N_FE → Fin n_c → ℝ} {α lamP : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hα0 : ∀ n m j, 0 ≤ α n m j) (hP0 : ∀ n j, 0 ≤ lamP0 n j) (hP : ∀ n m j, 0 ≤ lamP n m j)
    (n : Fin N_FE) (j : Fin n_c) :
    0 ≤ elementPosActivity lamP0 α lamP n j := by
  unfold elementPosActivity
  have h1 : 0 ≤ ∑ m : Fin n_s, α n m j := Finset.sum_nonneg fun m _ ↦ hα0 n m j
  have h2 : 0 ≤ ∑ m : Fin n_s, lamP n m j := Finset.sum_nonneg fun m _ ↦ hP n m j
  linarith [hP0 n j]

private lemma elementNegActivity_nonneg {N_FE n_c n_s : ℕ}
    {lamN0 : Fin N_FE → Fin n_c → ℝ} {α lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hα1 : ∀ n m j, α n m j ≤ 1) (hN0 : ∀ n j, 0 ≤ lamN0 n j) (hN : ∀ n m j, 0 ≤ lamN n m j)
    (n : Fin N_FE) (j : Fin n_c) :
    0 ≤ elementNegActivity lamN0 α lamN n j := by
  unfold elementNegActivity
  have h1 : 0 ≤ ∑ m : Fin n_s, (1 - α n m j) :=
    Finset.sum_nonneg fun m _ ↦ sub_nonneg.mpr (hα1 n m j)
  have h2 : 0 ≤ ∑ m : Fin n_s, lamN n m j := Finset.sum_nonneg fun m _ ↦ hN n m j
  linarith [hN0 n j]

/-- Non-negativity `0 \le \eta_n` of the switch indicator under box bounds `0 \le \alpha \le 1`
and multiplier non-negativity `\lambda^{\mathrm{p}}, \lambda^{\mathrm{n}} \ge 0`. -/
theorem switchIndicator_nonneg {N_FE n_c n_s : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ}
    (hα : ∀ n m j, 0 ≤ α n m j ∧ α n m j ≤ 1)
    (hP0 : ∀ n j, 0 ≤ lamP0 n j) (hN0 : ∀ n j, 0 ≤ lamN0 n j)
    (hP : ∀ n m j, 0 ≤ lamP n m j) (hN : ∀ n m j, 0 ≤ lamN n m j)
    (nPrev nCurr : Fin N_FE) :
    0 ≤ switchIndicator lamP0 lamN0 α lamP lamN nPrev nCurr := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have hp1 := elementPosActivity_nonneg (fun n m j ↦ (hα n m j).1) hP0 hP nPrev j
  have hp2 := elementPosActivity_nonneg (fun n m j ↦ (hα n m j).1) hP0 hP nCurr j
  have hn1 := elementNegActivity_nonneg (fun n m j ↦ (hα n m j).2) hN0 hN nPrev j
  have hn2 := elementNegActivity_nonneg (fun n m j ↦ (hα n m j).2) hN0 hN nCurr j
  exact add_nonneg (mul_nonneg hp1 hp2) (mul_nonneg hn1 hn2)

/-- Strict positivity `0 < \eta_n` of the switch indicator when `n_s = M + 1 \ge 1` and no
active-set change occurs in any switching coordinate between `nPrev` and `nCurr`. -/
theorem switchIndicator_pos_of_no_switch {N_FE n_c M : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ}
    (hα : ∀ n m j, 0 ≤ α n m j ∧ α n m j ≤ 1)
    (hP0 : ∀ n j, 0 ≤ lamP0 n j) (hN0 : ∀ n j, 0 ≤ lamN0 n j)
    (hP : ∀ n m j, 0 ≤ lamP n m j) (hN : ∀ n m j, 0 ≤ lamN n m j)
    {nPrev nCurr : Fin N_FE}
    (hnoSwitch : ∀ j : Fin n_c,
      ¬ ((∃ m₁ : Fin (M + 1), 0 < α nPrev m₁ j) ∧ (∃ m₂ : Fin (M + 1), α nCurr m₂ j < 1)) ∧
      ¬ ((∃ m₁ : Fin (M + 1), α nPrev m₁ j < 1) ∧ (∃ m₂ : Fin (M + 1), 0 < α nCurr m₂ j))) :
    0 < switchIndicator lamP0 lamN0 α lamP lamN nPrev nCurr := by
  refine Finset.prod_pos fun j _ ↦ ?_
  have hp1 := elementPosActivity_nonneg (fun n m j ↦ (hα n m j).1) hP0 hP nPrev j
  have hp2 := elementPosActivity_nonneg (fun n m j ↦ (hα n m j).1) hP0 hP nCurr j
  have hn1 := elementNegActivity_nonneg (fun n m j ↦ (hα n m j).2) hN0 hN nPrev j
  have hn2 := elementNegActivity_nonneg (fun n m j ↦ (hα n m j).2) hN0 hN nCurr j
  obtain ⟨hns1, hns2⟩ := hnoSwitch j
  rcases lt_or_eq_of_le (hα nPrev 0 j).1 with hαPrev_pos | hαPrev_zero
  · have hαCurr_ge : ∀ m₂ : Fin (M + 1), 1 ≤ α nCurr m₂ j := fun m₂ ↦ by
      by_contra hlt
      exact hns1 ⟨⟨0, hαPrev_pos⟩, ⟨m₂, not_le.mp hlt⟩⟩
    have hsumPrev : 0 < ∑ m : Fin (M + 1), α nPrev m j :=
      Finset.sum_pos' (fun m _ ↦ (hα nPrev m j).1) ⟨0, Finset.mem_univ _, hαPrev_pos⟩
    have hsumCurr : 0 < ∑ m : Fin (M + 1), α nCurr m j :=
      Finset.sum_pos' (fun m _ ↦ (hα nCurr m j).1)
        ⟨0, Finset.mem_univ _, lt_of_lt_of_le zero_lt_one (hαCurr_ge 0)⟩
    have huPrev : 0 < elementPosActivity lamP0 α lamP nPrev j := by
      unfold elementPosActivity
      linarith [hP0 nPrev j, Finset.sum_nonneg (s := Finset.univ)
        (fun (m : Fin (M + 1)) _ ↦ hP nPrev m j)]
    have huCurr : 0 < elementPosActivity lamP0 α lamP nCurr j := by
      unfold elementPosActivity
      linarith [hP0 nCurr j, Finset.sum_nonneg (s := Finset.univ)
        (fun (m : Fin (M + 1)) _ ↦ hP nCurr m j)]
    linarith [mul_pos huPrev huCurr, mul_nonneg hn1 hn2]
  · have hαPrev_lt : α nPrev 0 j < 1 := by linarith
    have hαCurr_le : ∀ m₂ : Fin (M + 1), α nCurr m₂ j ≤ 0 := fun m₂ ↦ by
      by_contra hgt
      exact hns2 ⟨⟨0, hαPrev_lt⟩, ⟨m₂, not_le.mp hgt⟩⟩
    have hsumPrev : 0 < ∑ m : Fin (M + 1), (1 - α nPrev m j) :=
      Finset.sum_pos' (fun m _ ↦ sub_nonneg.mpr (hα nPrev m j).2)
        ⟨0, Finset.mem_univ _, sub_pos.mpr hαPrev_lt⟩
    have hsumCurr : 0 < ∑ m : Fin (M + 1), (1 - α nCurr m j) :=
      Finset.sum_pos' (fun m _ ↦ sub_nonneg.mpr (hα nCurr m j).2)
        ⟨0, Finset.mem_univ _, by linarith [hαCurr_le 0]⟩
    have hwPrev : 0 < elementNegActivity lamN0 α lamN nPrev j := by
      unfold elementNegActivity
      linarith [hN0 nPrev j, Finset.sum_nonneg (s := Finset.univ)
        (fun (m : Fin (M + 1)) _ ↦ hN nPrev m j)]
    have hwCurr : 0 < elementNegActivity lamN0 α lamN nCurr j := by
      unfold elementNegActivity
      linarith [hN0 nCurr j, Finset.sum_nonneg (s := Finset.univ)
        (fun (m : Fin (M + 1)) _ ↦ hN nCurr m j)]
    linarith [mul_nonneg hp1 hp2, mul_pos hwPrev hwCurr]

/-- Vanishing `\eta_n = 0` of the switch indicator when a switching coordinate `j` undergoes an
active-set switch between opposite-sign multiplier regimes across boundary `(nPrev, nCurr)`. -/
theorem switchIndicator_eq_zero_of_switch {N_FE n_c M : ℕ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ}
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    (hstdP : ∀ (n : Fin N_FE) (m : Fin (M + 1)) (j : Fin n_c), lamP n m j * (1 - α n m j) = 0)
    (hstdN : ∀ (n : Fin N_FE) (m : Fin (M + 1)) (j : Fin n_c), lamN n m j * α n m j = 0)
    {nPrev nCurr : Fin N_FE} {j : Fin n_c}
    (hswitch :
      ((∃ m' : Option (Fin (M + 1)), 0 < bndMultiplier lamP0 lamP nPrev m' j) ∧
        (∃ m' : Option (Fin (M + 1)), 0 < bndMultiplier lamN0 lamN nCurr m' j)) ∨
      ((∃ m' : Option (Fin (M + 1)), 0 < bndMultiplier lamN0 lamN nPrev m' j) ∧
        (∃ m' : Option (Fin (M + 1)), 0 < bndMultiplier lamP0 lamP nCurr m' j))) :
    switchIndicator lamP0 lamN0 α lamP lamN nPrev nCurr = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have hzero_of_PN : ∀ (k₁ k₂ : Fin N_FE),
      (∃ m' : Option (Fin (M + 1)), 0 < bndMultiplier lamP0 lamP k₁ m' j) →
      (∃ m' : Option (Fin (M + 1)), 0 < bndMultiplier lamN0 lamN k₂ m' j) →
      elementNegActivity lamN0 α lamN k₁ j = 0 ∧ elementPosActivity lamP0 α lamP k₂ j = 0 := by
    rintro k₁ k₂ ⟨m₁, hP1⟩ ⟨m₂, hN2⟩
    have hα₁ : ∀ m : Fin (M + 1), α k₁ m j = 1 :=
      crossComp_alpha_eq_one_of_lambdaPos_pos hcross (fun m ↦ hstdP k₁ m j) hP1
    have hα₂ : ∀ m : Fin (M + 1), α k₂ m j = 0 :=
      crossComp_alpha_eq_zero_of_lambdaNeg_pos hcross (fun m ↦ hstdN k₂ m j) hN2
    have hN₁ : ∀ m' : Option (Fin (M + 1)), bndMultiplier lamN0 lamN k₁ m' j = 0 :=
      crossComp_lambdaNeg_eq_zero_of_alpha_pos hcross (fun m ↦ hstdN k₁ m j)
        (by rw [hα₁ 0]; exact zero_lt_one)
    have hP₂ : ∀ m' : Option (Fin (M + 1)), bndMultiplier lamP0 lamP k₂ m' j = 0 :=
      crossComp_lambdaPos_eq_zero_of_alpha_lt_one hcross (fun m ↦ hstdP k₂ m j)
        (by rw [hα₂ 0]; exact zero_lt_one)
    refine ⟨?_, ?_⟩
    · unfold elementNegActivity
      have hs1 : ∑ m : Fin (M + 1), (1 - α k₁ m j) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [hα₁ m, sub_self]
      have hs2 : ∑ m : Fin (M + 1), lamN k₁ m j = 0 :=
        Finset.sum_eq_zero fun m _ ↦ hN₁ (some m)
      have hN0 : lamN0 k₁ j = 0 := hN₁ none
      rw [hs1, hs2, hN0]
      ring
    · unfold elementPosActivity
      have hs1 : ∑ m : Fin (M + 1), α k₂ m j = 0 :=
        Finset.sum_eq_zero fun m _ ↦ hα₂ m
      have hs2 : ∑ m : Fin (M + 1), lamP k₂ m j = 0 :=
        Finset.sum_eq_zero fun m _ ↦ hP₂ (some m)
      have hP0 : lamP0 k₂ j = 0 := hP₂ none
      rw [hs1, hs2, hP0]
      ring
  rcases hswitch with ⟨hP_prev, hN_curr⟩ | ⟨hN_prev, hP_curr⟩
  · obtain ⟨hw_prev, hu_curr⟩ := hzero_of_PN nPrev nCurr hP_prev hN_curr
    rw [hw_prev, hu_curr]
    ring
  · obtain ⟨hw_curr, hu_prev⟩ := hzero_of_PN nCurr nPrev hP_curr hN_prev
    rw [hw_curr, hu_prev]
    ring

/-- Vanishing `\eta_n = 0` of the switch indicator when a switching function `c_j` changes strict
sign at RK stage states between consecutive finite elements `nPrev` and `nCurr`. -/
theorem switchIndicator_eq_zero_of_c_sign_change {U : Type*} {N_FE n_x n_f n_c M : ℕ}
    {T : ButcherTableau (M + 1)} {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    {f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ)}
    {c : (Fin n_x → ℝ) → (Fin n_c → ℝ)}
    {s₀ : Fin n_x → ℝ} {q : U} {h : Fin N_FE → ℝ}
    {x : Fin (N_FE + 1) → Fin n_x → ℝ}
    {v : Fin N_FE → Fin (M + 1) → Fin n_x → ℝ}
    {θ : Fin N_FE → Fin (M + 1) → Fin n_f → ℝ}
    {α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ}
    {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    (hstd : IsStdRKDCS T S f c s₀ q h x v θ α lamP lamN)
    (hcross : SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN)
    {nPrev nCurr : Fin N_FE} {j : Fin n_c}
    (hsign :
      ((∃ m₁ : Fin (M + 1), 0 < c (rkStageState T (x nPrev.castSucc) (h nPrev) (v nPrev) m₁) j) ∧
        (∃ m₂ : Fin (M + 1), c (rkStageState T (x nCurr.castSucc) (h nCurr) (v nCurr) m₂) j < 0)) ∨
      ((∃ m₁ : Fin (M + 1), c (rkStageState T (x nPrev.castSucc) (h nPrev) (v nPrev) m₁) j < 0) ∧
        (∃ m₂ : Fin (M + 1), 0 < c (rkStageState T (x nCurr.castSucc) (h nCurr) (v nCurr) m₂) j))) :
    switchIndicator lamP0 lamN0 α lamP lamN nPrev nCurr = 0 := by
  have hstdP : ∀ (n : Fin N_FE) (m : Fin (M + 1)) (k : Fin n_c), lamP n m k * (1 - α n m k) = 0 :=
    fun n m k ↦ (Complementarity.isNCPSolution_iff.mp (hstd.isStepKKT_stage n m).2.2).2.2 k
  have hstdN : ∀ (n : Fin N_FE) (m : Fin (M + 1)) (k : Fin n_c), lamN n m k * α n m k = 0 :=
    fun n m k ↦ (Complementarity.isNCPSolution_iff.mp (hstd.isStepKKT_stage n m).2.1).2.2 k
  have hP_of_pos : ∀ (n : Fin N_FE) (m : Fin (M + 1)),
      0 < c (rkStageState T (x n.castSucc) (h n) (v n) m) j →
      0 < bndMultiplier lamP0 lamP n (some m) j := by
    intro n m hc_pos
    rw [bndMultiplier_some, (isStepKKT_multipliers_eq (hstd.isStepKKT_stage n m)).1 j]
    exact lt_max_of_lt_left hc_pos
  have hN_of_neg : ∀ (n : Fin N_FE) (m : Fin (M + 1)),
      c (rkStageState T (x n.castSucc) (h n) (v n) m) j < 0 →
      0 < bndMultiplier lamN0 lamN n (some m) j := by
    intro n m hc_neg
    rw [bndMultiplier_some, (isStepKKT_multipliers_eq (hstd.isStepKKT_stage n m)).2 j]
    have hmin : min (c (rkStageState T (x n.castSucc) (h n) (v n) m) j) 0 < 0 :=
      min_lt_of_left_lt hc_neg
    linarith
  refine switchIndicator_eq_zero_of_switch (j := j) hcross hstdP hstdN ?_
  rcases hsign with ⟨⟨m₁, h1⟩, ⟨m₂, h2⟩⟩ | ⟨⟨m₁, h1⟩, ⟨m₂, h2⟩⟩
  · exact Or.inl ⟨⟨some m₁, hP_of_pos nPrev m₁ h1⟩, ⟨some m₂, hN_of_neg nCurr m₂ h2⟩⟩
  · exact Or.inr ⟨⟨some m₁, hN_of_neg nPrev m₁ h1⟩, ⟨some m₂, hP_of_pos nCurr m₂ h2⟩⟩

/-- Step equilibration equations `0 = G_{\mathrm{eq}}(\mathbf{h}, \mathbf{A},
\mathbf{\Lambda}^{\mathrm{p}}, \mathbf{\Lambda}^{\mathrm{n}})`
(`\label{eq:step_eq_step_reformulation}`, Eq. 19): `(h_n - h_{n-1}) \eta_n = 0` for every interior
boundary `n = 1, \dots, N_{\mathrm{FE}} - 1`. -/
def SatisfiesStepEquilibration {N_FE n_c n_s : ℕ}
    (h : Fin N_FE → ℝ) (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ)
    (α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ) : Prop :=
  ∀ (n : ℕ) (hn : n + 1 < N_FE),
    (h ⟨n + 1, hn⟩ - h ⟨n, Nat.lt_of_succ_lt hn⟩) *
      switchIndicator lamP0 lamN0 α lamP lamN
        ⟨n, Nat.lt_of_succ_lt hn⟩ ⟨n + 1, hn⟩ = 0

/-- Definitional expansion of `SatisfiesStepEquilibration`. -/
theorem satisfiesStepEquilibration_def {N_FE n_c n_s : ℕ}
    (h : Fin N_FE → ℝ) (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ)
    (α lamP lamN : Fin N_FE → Fin n_s → Fin n_c → ℝ) :
    SatisfiesStepEquilibration h lamP0 lamN0 α lamP lamN ↔
      ∀ (n : ℕ) (hn : n + 1 < N_FE),
        (h ⟨n + 1, hn⟩ - h ⟨n, Nat.lt_of_succ_lt hn⟩) *
          switchIndicator lamP0 lamN0 α lamP lamN
            ⟨n, Nat.lt_of_succ_lt hn⟩ ⟨n + 1, hn⟩ = 0 :=
  Iff.rfl

/-- Local uniform-grid step equilibration: if `(h_{n+1} - h_n) \eta_{n+1} = 0` and no active-set
change occurs across the boundary between elements `n` and `n + 1`, then `h_{n+1} = h_n`. -/
theorem step_equilibration_uniform_grid {N_FE n_c M : ℕ}
    {h : Fin N_FE → ℝ} {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ}
    (hα : ∀ n m j, 0 ≤ α n m j ∧ α n m j ≤ 1)
    (hP0 : ∀ n j, 0 ≤ lamP0 n j) (hN0 : ∀ n j, 0 ≤ lamN0 n j)
    (hP : ∀ n m j, 0 ≤ lamP n m j) (hN : ∀ n m j, 0 ≤ lamN n m j)
    (heq : SatisfiesStepEquilibration h lamP0 lamN0 α lamP lamN)
    {n : ℕ} (hn : n + 1 < N_FE)
    (hnoSwitch : ∀ j : Fin n_c,
      ¬ ((∃ m₁ : Fin (M + 1), 0 < α ⟨n, Nat.lt_of_succ_lt hn⟩ m₁ j) ∧
        (∃ m₂ : Fin (M + 1), α ⟨n + 1, hn⟩ m₂ j < 1)) ∧
      ¬ ((∃ m₁ : Fin (M + 1), α ⟨n, Nat.lt_of_succ_lt hn⟩ m₁ j < 1) ∧
        (∃ m₂ : Fin (M + 1), 0 < α ⟨n + 1, hn⟩ m₂ j))) :
    h ⟨n + 1, hn⟩ = h ⟨n, Nat.lt_of_succ_lt hn⟩ := by
  have hη_pos : 0 < switchIndicator lamP0 lamN0 α lamP lamN
      ⟨n, Nat.lt_of_succ_lt hn⟩ ⟨n + 1, hn⟩ :=
    switchIndicator_pos_of_no_switch hα hP0 hN0 hP hN hnoSwitch
  have hdiff : h ⟨n + 1, hn⟩ - h ⟨n, Nat.lt_of_succ_lt hn⟩ = 0 :=
    (mul_eq_zero.mp (heq n hn)).resolve_right hη_pos.ne'
  linarith

/-- Global piecewise-uniform grid property: if no active-set change occurs across any interior
boundary of `[0, T]` and `\sum_{n=0}^{N_{\mathrm{FE}}-1} h_n = T`, then every finite element has
equal step size `N_{\mathrm{FE}} \cdot h_n = T`. -/
theorem step_equilibration_uniform_of_no_switches {N_FE n_c M : ℕ}
    {h : Fin N_FE → ℝ} {T_hor : ℝ} {lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ}
    {α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ}
    (hα : ∀ n m j, 0 ≤ α n m j ∧ α n m j ≤ 1)
    (hP0 : ∀ n j, 0 ≤ lamP0 n j) (hN0 : ∀ n j, 0 ≤ lamN0 n j)
    (hP : ∀ n m j, 0 ≤ lamP n m j) (hN : ∀ n m j, 0 ≤ lamN n m j)
    (heq : SatisfiesStepEquilibration h lamP0 lamN0 α lamP lamN)
    (hsum : (∑ n : Fin N_FE, h n) = T_hor)
    (hnoSwitch : ∀ (n : ℕ) (hn : n + 1 < N_FE) (j : Fin n_c),
      ¬ ((∃ m₁ : Fin (M + 1), 0 < α ⟨n, Nat.lt_of_succ_lt hn⟩ m₁ j) ∧
        (∃ m₂ : Fin (M + 1), α ⟨n + 1, hn⟩ m₂ j < 1)) ∧
      ¬ ((∃ m₁ : Fin (M + 1), α ⟨n, Nat.lt_of_succ_lt hn⟩ m₁ j < 1) ∧
        (∃ m₂ : Fin (M + 1), 0 < α ⟨n + 1, hn⟩ m₂ j))) :
    ∀ n : Fin N_FE, (N_FE : ℝ) * h n = T_hor := by
  have hall_eq : ∀ (k : ℕ) (hk : k < N_FE) (h0 : 0 < N_FE), h ⟨k, hk⟩ = h ⟨0, h0⟩ := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro hm h0
      have hm_lt : m < N_FE := Nat.lt_of_succ_lt hm
      rw [step_equilibration_uniform_grid hα hP0 hN0 hP hN heq hm (hnoSwitch m hm), ih hm_lt h0]
  intro n
  have h0 : 0 < N_FE := Nat.zero_lt_of_lt n.isLt
  have hconst : ∑ m : Fin N_FE, h m = ∑ _m : Fin N_FE, h ⟨0, h0⟩ :=
    Finset.sum_congr rfl fun m _ ↦ hall_eq m.val m.isLt h0
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hconst
  rw [hall_eq n.val n.isLt h0, ← hconst, hsum]

/-- FESD discrete-time state transition map `F_{\mathrm{FESD}}(\mathbf{Z}) = x_{N_{\mathrm{FE}}}`
(`\label{eq:fesd_compact_state_transition_step_representation}`, Eq. 20a). -/
def fesdStateOut {N_FE n_x : ℕ} (x : Fin (N_FE + 1) → Fin n_x → ℝ) : Fin n_x → ℝ :=
  stdRKStateOut x

/-- Definitional expansion of `fesdStateOut`. -/
lemma fesdStateOut_def {N_FE n_x : ℕ} (x : Fin (N_FE + 1) → Fin n_x → ℝ) :
    fesdStateOut x = x (Fin.last N_FE) :=
  rfl

/-- Compact FESD algebraic and differential equations `0 = G_{\mathrm{FESD}}(\mathbf{Z},
\mathbf{h}, s_0, q, T)` (`\label{eq:fesd_compact_step_representation}`,
`\label{eq:fesd_compact_algebraic_step_representation}`, Eqs. 20b–21), including the Remark 3
pre-computed initial boundary multipliers `\lambda^{\mathrm{p}}_{0,0} = \max(c(s_0), 0)`,
`\lambda^{\mathrm{n}}_{0,0} = -\min(c(s_0), 0)` and step-size non-negativity `0 ≤ h_n`. -/
def IsFESDStep {U : Type*} {N_FE n_x n_f n_c M : ℕ}
    (T : ButcherTableau (M + 1)) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (s₀ : Fin n_x → ℝ) (q : U) (T_hor : ℝ) (h : Fin N_FE → ℝ)
    (x : Fin (N_FE + 1) → Fin n_x → ℝ)
    (v : Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
    (θ : Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
    (α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
    (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ) : Prop :=
  IsStdRKDCS T S f c s₀ q h x v θ α lamP lamN ∧
    HasDiscreteMultiplierContinuity lamP0 lamN0 lamP lamN ∧
    (∀ h0 : 0 < N_FE,
      lamP0 ⟨0, h0⟩ = initLambdaPos (c s₀) ∧ lamN0 ⟨0, h0⟩ = initLambdaNeg (c s₀)) ∧
    SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN ∧
    SatisfiesStepEquilibration h lamP0 lamN0 α lamP lamN ∧
    (∀ n : Fin N_FE, 0 ≤ h n) ∧
    (∑ n : Fin N_FE, h n) = T_hor

/-- Definitional expansion of `IsFESDStep`. -/
theorem isFESDStep_def {U : Type*} {N_FE n_x n_f n_c M : ℕ}
    (T : ButcherTableau (M + 1)) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (s₀ : Fin n_x → ℝ) (q : U) (T_hor : ℝ) (h : Fin N_FE → ℝ)
    (x : Fin (N_FE + 1) → Fin n_x → ℝ)
    (v : Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
    (θ : Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
    (α lamP lamN : Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
    (lamP0 lamN0 : Fin N_FE → Fin n_c → ℝ) :
    IsFESDStep T S f c s₀ q T_hor h x v θ α lamP lamN lamP0 lamN0 ↔
      IsStdRKDCS T S f c s₀ q h x v θ α lamP lamN ∧
        HasDiscreteMultiplierContinuity lamP0 lamN0 lamP lamN ∧
        (∀ h0 : 0 < N_FE,
          lamP0 ⟨0, h0⟩ = initLambdaPos (c s₀) ∧ lamN0 ⟨0, h0⟩ = initLambdaNeg (c s₀)) ∧
        SatisfiesCrossComplementarity lamP0 lamN0 α lamP lamN ∧
        SatisfiesStepEquilibration h lamP0 lamN0 α lamP lamN ∧
        (∀ n : Fin N_FE, 0 ≤ h n) ∧
        (∑ n : Fin N_FE, h n) = T_hor :=
  Iff.rfl

/-- Feasibility of the FESD-discretized optimal control MPCC (`\label{eq:ocp_discrete_time}`,
Eqs. 22b–22f) over `N_ctrl` control intervals of duration `T_ctrl`, each subdivided into
`N_FE` finite elements. -/
def IsFESDOCPFeasible {U : Type*} {N_ctrl N_FE n_x n_f n_c M n_p n_t : ℕ}
    (T : ButcherTableau (M + 1)) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (gp : (Fin n_x → ℝ) → U → (Fin n_p → ℝ))
    (gt : (Fin n_x → ℝ) → (Fin n_t → ℝ))
    (xBar₀ : Fin n_x → ℝ) (T_ctrl : ℝ)
    (s : Fin (N_ctrl + 1) → Fin n_x → ℝ)
    (q : Fin N_ctrl → U)
    (h : Fin N_ctrl → Fin N_FE → ℝ)
    (x : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
    (v : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
    (θ : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
    (α lamP lamN : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
    (lamP0 lamN0 : Fin N_ctrl → Fin N_FE → Fin n_c → ℝ) : Prop :=
  s 0 = xBar₀ ∧
    (∀ k : Fin N_ctrl, s k.succ = fesdStateOut (x k)) ∧
    (∀ k : Fin N_ctrl,
      IsFESDStep T S f c (s k.castSucc) (q k) T_ctrl (h k)
        (x k) (v k) (θ k) (α k) (lamP k) (lamN k) (lamP0 k) (lamN0 k)) ∧
    (∀ (k : Fin N_ctrl) (p : Fin n_p), gp (s k.castSucc) (q k) p ≤ 0) ∧
    (∀ r : Fin n_t, gt (s (Fin.last N_ctrl)) r ≤ 0)

/-- Definitional expansion of `IsFESDOCPFeasible`. -/
theorem isFESDOCPFeasible_def {U : Type*} {N_ctrl N_FE n_x n_f n_c M n_p n_t : ℕ}
    (T : ButcherTableau (M + 1)) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (gp : (Fin n_x → ℝ) → U → (Fin n_p → ℝ))
    (gt : (Fin n_x → ℝ) → (Fin n_t → ℝ))
    (xBar₀ : Fin n_x → ℝ) (T_ctrl : ℝ)
    (s : Fin (N_ctrl + 1) → Fin n_x → ℝ)
    (q : Fin N_ctrl → U)
    (h : Fin N_ctrl → Fin N_FE → ℝ)
    (x : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
    (v : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
    (θ : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
    (α lamP lamN : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
    (lamP0 lamN0 : Fin N_ctrl → Fin N_FE → Fin n_c → ℝ) :
    IsFESDOCPFeasible T S f c gp gt xBar₀ T_ctrl s q h x v θ α lamP lamN lamP0 lamN0 ↔
      s 0 = xBar₀ ∧
        (∀ k : Fin N_ctrl, s k.succ = fesdStateOut (x k)) ∧
        (∀ k : Fin N_ctrl,
          IsFESDStep T S f c (s k.castSucc) (q k) T_ctrl (h k)
            (x k) (v k) (θ k) (α k) (lamP k) (lamN k) (lamP0 k) (lamN0 k)) ∧
        (∀ (k : Fin N_ctrl) (p : Fin n_p), gp (s k.castSucc) (q k) p ≤ 0) ∧
        (∀ r : Fin n_t, gt (s (Fin.last N_ctrl)) r ≤ 0) :=
  Iff.rfl

/-- Discrete-time objective `\sum_{k=0}^{N_{\mathrm{ctrl}}-1} \hat{L}(s_k, \mathbf{x}_k, q_k) +
R(s_{N_{\mathrm{ctrl}}})` of the FESD optimal control MPCC (`\label{eq:ocp_discrete_time}`,
Eq. 22a). -/
def fesdOCPObjective {U : Type*} {N_ctrl N_FE n_x : ℕ}
    (Lhat : (Fin n_x → ℝ) → (Fin (N_FE + 1) → Fin n_x → ℝ) → U → ℝ)
    (R : (Fin n_x → ℝ) → ℝ)
    (s : Fin (N_ctrl + 1) → Fin n_x → ℝ)
    (x : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
    (q : Fin N_ctrl → U) : ℝ :=
  (∑ k : Fin N_ctrl, Lhat (s k.castSucc) (x k) (q k)) + R (s (Fin.last N_ctrl))

/-- Definitional expansion of `fesdOCPObjective`. -/
lemma fesdOCPObjective_def {U : Type*} {N_ctrl N_FE n_x : ℕ}
    (Lhat : (Fin n_x → ℝ) → (Fin (N_FE + 1) → Fin n_x → ℝ) → U → ℝ)
    (R : (Fin n_x → ℝ) → ℝ)
    (s : Fin (N_ctrl + 1) → Fin n_x → ℝ)
    (x : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
    (q : Fin N_ctrl → U) :
    fesdOCPObjective Lhat R s x q =
      (∑ k : Fin N_ctrl, Lhat (s k.castSucc) (x k) (q k)) + R (s (Fin.last N_ctrl)) :=
  rfl

/-- Evaluation formula for `fesdOCPObjective`. -/
@[simp, grind =]
lemma fesdOCPObjective_apply {U : Type*} {N_ctrl N_FE n_x : ℕ}
    (Lhat : (Fin n_x → ℝ) → (Fin (N_FE + 1) → Fin n_x → ℝ) → U → ℝ)
    (R : (Fin n_x → ℝ) → ℝ)
    (s : Fin (N_ctrl + 1) → Fin n_x → ℝ)
    (x : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
    (q : Fin N_ctrl → U) :
    fesdOCPObjective Lhat R s x q =
      (∑ k : Fin N_ctrl, Lhat (s k.castSucc) (x k) (q k)) + R (s (Fin.last N_ctrl)) :=
  rfl

/-- Global optimality predicate for the FESD-discretized optimal control MPCC
(`\label{eq:ocp_discrete_time}`, Eq. 22). -/
def IsFESDOCPOptimal {U : Type*} {N_ctrl N_FE n_x n_f n_c M n_p n_t : ℕ}
    (T : ButcherTableau (M + 1)) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (gp : (Fin n_x → ℝ) → U → (Fin n_p → ℝ))
    (gt : (Fin n_x → ℝ) → (Fin n_t → ℝ))
    (Lhat : (Fin n_x → ℝ) → (Fin (N_FE + 1) → Fin n_x → ℝ) → U → ℝ)
    (R : (Fin n_x → ℝ) → ℝ)
    (xBar₀ : Fin n_x → ℝ) (T_ctrl : ℝ)
    (s : Fin (N_ctrl + 1) → Fin n_x → ℝ)
    (q : Fin N_ctrl → U)
    (h : Fin N_ctrl → Fin N_FE → ℝ)
    (x : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
    (v : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
    (θ : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
    (α lamP lamN : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
    (lamP0 lamN0 : Fin N_ctrl → Fin N_FE → Fin n_c → ℝ) : Prop :=
  IsFESDOCPFeasible T S f c gp gt xBar₀ T_ctrl s q h x v θ α lamP lamN lamP0 lamN0 ∧
    ∀ (s' : Fin (N_ctrl + 1) → Fin n_x → ℝ)
      (q' : Fin N_ctrl → U)
      (h' : Fin N_ctrl → Fin N_FE → ℝ)
      (x' : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
      (v' : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
      (θ' : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
      (α' lamP' lamN' : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
      (lamP0' lamN0' : Fin N_ctrl → Fin N_FE → Fin n_c → ℝ),
      IsFESDOCPFeasible T S f c gp gt xBar₀ T_ctrl s' q' h' x' v' θ' α' lamP' lamN'
        lamP0' lamN0' →
      fesdOCPObjective Lhat R s x q ≤ fesdOCPObjective Lhat R s' x' q'

/-- Definitional expansion of `IsFESDOCPOptimal`. -/
theorem isFESDOCPOptimal_def {U : Type*} {N_ctrl N_FE n_x n_f n_c M n_p n_t : ℕ}
    (T : ButcherTableau (M + 1)) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (gp : (Fin n_x → ℝ) → U → (Fin n_p → ℝ))
    (gt : (Fin n_x → ℝ) → (Fin n_t → ℝ))
    (Lhat : (Fin n_x → ℝ) → (Fin (N_FE + 1) → Fin n_x → ℝ) → U → ℝ)
    (R : (Fin n_x → ℝ) → ℝ)
    (xBar₀ : Fin n_x → ℝ) (T_ctrl : ℝ)
    (s : Fin (N_ctrl + 1) → Fin n_x → ℝ)
    (q : Fin N_ctrl → U)
    (h : Fin N_ctrl → Fin N_FE → ℝ)
    (x : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
    (v : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
    (θ : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
    (α lamP lamN : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
    (lamP0 lamN0 : Fin N_ctrl → Fin N_FE → Fin n_c → ℝ) :
    IsFESDOCPOptimal T S f c gp gt Lhat R xBar₀ T_ctrl s q h x v θ α lamP lamN lamP0 lamN0 ↔
      IsFESDOCPFeasible T S f c gp gt xBar₀ T_ctrl s q h x v θ α lamP lamN lamP0 lamN0 ∧
        ∀ (s' : Fin (N_ctrl + 1) → Fin n_x → ℝ)
          (q' : Fin N_ctrl → U)
          (h' : Fin N_ctrl → Fin N_FE → ℝ)
          (x' : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
          (v' : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
          (θ' : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
          (α' lamP' lamN' : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
          (lamP0' lamN0' : Fin N_ctrl → Fin N_FE → Fin n_c → ℝ),
          IsFESDOCPFeasible T S f c gp gt xBar₀ T_ctrl s' q' h' x' v' θ' α' lamP' lamN'
            lamP0' lamN0' →
          fesdOCPObjective Lhat R s x q ≤ fesdOCPObjective Lhat R s' x' q' :=
  Iff.rfl

/-- Non-vacuity witness for `IsFESDOCPFeasible`: for any `(M + 1)`-stage Butcher tableau `T`,
sign matrix `S`, vector fields `f`, switching map `c`, initial state `xBar₀`, and control `q₀`
satisfying the path and terminal constraints `gp xBar₀ q₀ ≤ 0` and `gt xBar₀ ≤ 0` at `T_ctrl = 0`,
all constraints of the FESD optimal control MPCC (`\label{eq:ocp_discrete_time}`) are jointly
satisfiable. -/
theorem IsFESDOCPFeasible.nonempty_at_zero_horizon {U : Type*} (N_ctrl N_FE : ℕ)
    {n_x n_f n_c M n_p n_t : ℕ}
    (T : ButcherTableau (M + 1)) (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (f : Fin n_f → (Fin n_x → ℝ) → U → (Fin n_x → ℝ))
    (c : (Fin n_x → ℝ) → (Fin n_c → ℝ))
    (gp : (Fin n_x → ℝ) → U → (Fin n_p → ℝ))
    (gt : (Fin n_x → ℝ) → (Fin n_t → ℝ))
    (xBar₀ : Fin n_x → ℝ) (q₀ : U)
    (hgp : ∀ p : Fin n_p, gp xBar₀ q₀ p ≤ 0)
    (hgt : ∀ r : Fin n_t, gt xBar₀ r ≤ 0) :
    ∃ (s : Fin (N_ctrl + 1) → Fin n_x → ℝ)
      (q : Fin N_ctrl → U)
      (h : Fin N_ctrl → Fin N_FE → ℝ)
      (x : Fin N_ctrl → Fin (N_FE + 1) → Fin n_x → ℝ)
      (v : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_x → ℝ)
      (θ : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_f → ℝ)
      (α lamP lamN : Fin N_ctrl → Fin N_FE → Fin (M + 1) → Fin n_c → ℝ)
      (lamP0 lamN0 : Fin N_ctrl → Fin N_FE → Fin n_c → ℝ),
      IsFESDOCPFeasible T S f c gp gt xBar₀ 0 s q h x v θ α lamP lamN lamP0 lamN0 := by
  obtain ⟨α₀, hα₀⟩ := vecStepFun_nonempty (c xBar₀)
  let lamP₀ : Fin n_c → ℝ := initLambdaPos (c xBar₀)
  let lamN₀ : Fin n_c → ℝ := initLambdaNeg (c xBar₀)
  have hKKT₀ : IsStepKKT (c xBar₀) α₀ lamP₀ lamN₀ :=
    isStepKKT_initLambda_of_mem_vecStepFun hα₀
  let θ₀ : Fin n_f → ℝ := stepMultiplier S α₀
  let v₀ : Fin n_x → ℝ := fun k ↦ ∑ i : Fin n_f, f i xBar₀ q₀ k * θ₀ i
  have hstage : ∀ m : Fin (M + 1), rkStageState T xBar₀ 0 (fun _ ↦ v₀) m = xBar₀ := fun m ↦ by
    ext i
    simp [rkStageState]
  refine ⟨fun _ ↦ xBar₀, fun _ ↦ q₀, fun _ _ ↦ 0, fun _ _ ↦ xBar₀,
    fun _ _ _ ↦ v₀, fun _ _ _ ↦ θ₀, fun _ _ _ ↦ α₀, fun _ _ _ ↦ lamP₀, fun _ _ _ ↦ lamN₀,
    fun _ _ ↦ lamP₀, fun _ _ ↦ lamN₀, ?_⟩
  refine ⟨rfl, fun _ ↦ rfl, fun _ ↦ ?_, fun _ p ↦ hgp p, fun r ↦ hgt r⟩
  refine ⟨⟨rfl, fun _ ↦ ?_⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, ?_,
    fun _ _ ↦ by simp, fun _ ↦ le_rfl, by simp⟩
  · refine ⟨fun m i ↦ by rw [hstage m], fun m ↦ ?_, fun i ↦ by simp⟩
    rw [hstage m]
    exact ⟨fun _ ↦ rfl, hKKT₀⟩
  · intro _ _ m' _ j
    have hcompN := (Complementarity.isNCPSolution_iff.mp hKKT₀.2.1).2.2 j
    have hcompP := (Complementarity.isNCPSolution_iff.mp hKKT₀.2.2).2.2 j
    cases m' <;> simp [bndMultiplier, hcompN, hcompP]

end StepEquilibrationAndOCP

end Papers.arxiv_2303_18066
