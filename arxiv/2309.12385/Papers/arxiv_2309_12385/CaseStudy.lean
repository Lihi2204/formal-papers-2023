module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.HivStability
public import Papers.arxiv_2309_12385.ZikvStability
public import Papers.arxiv_2309_12385.CoinfectionModel
public import Papers.arxiv_2309_12385.OptimalControlPMP

/-!
# Section 5 Case Study: Colombia and Brazil Parameters and Joint Witnesses

Concrete parameter regimes, initial conditions, and optimal control weights from Section 5
(`Template3.tex:947-1123`, Tables `\label{values-parameters1}`–`\label{values-parameters4}`),
together with joint non-vacuity and stability instantiations on the Colombia and Brazil domain
data:

* **Initial-state invariance**: at the lower-bound mortality rate `μ_min`, both
  `colombiaInitState` and `brazilInitState` belong to `coinfOmega` (whereas at `μ_max`, `N(0)`
  exceeds `Λ / μ_max`), and their submodel projections lie in `hivOmega` (with `I_h(0) > 0`) and
  `zikvOmega`.
* **Subcritical and supercritical threshold regimes**: verification of `hivRh`, `zikvRzStar`,
  `zikvRz`, and `coinfR0` inequalities across the Section 5 parameter corners, yielding joint
  `coinf_dfe_las_of_R0_lt_one`, `hiv_dfe_gas_of_Rh_lt_one`, `zikv_dfe_gas_of_RzStar_lt_one`,
  `hiv_endemic_gas_of_one_lt_Rh`, `zikv_endemic_las_of_RzStar_gt_one`, and
  `not_isLyapunovStable_hivDFE_of_one_lt_Rh` witnesses on Colombia and Brazil data.
* **Normalized sensitivity-index ranking**: general and Colombia/Brazil magnitude rankings
  establishing `|Γ_μ^{R_h}| > 1 = Γ_{β_h}^{R_h} = Γ_Λ^{R_h} > |Γ_{σ₁}^{R_h}|` and
  `|Γ_{μ_m}^{R_z}| > |Γ_p^{R_z}|` for every other ZIKV parameter `p`.
* **Joint optimal control & Pontryagin witnesses**: full instantiation of
  `exists_optimalControl_pontryagin` on the Section 5 endemic Colombia and Brazil initial states
  and Table `\label{values-parameters4}` cost weights (`T = 300`, `η_max = 1`).
* **Printed Section 5 discrepancies**: `colombia_printed_threshold_discrepancies`,
  `brazil_printed_threshold_discrepancies`, and
  `colombia_brazil_printed_threshold_discrepancies` prove exact rational bounds across the full
  Table 1–2 parameter boxes refuting the printed threshold ranges (`0.4719`, `3.2308`, `3.2338`,
  `3.2326`) and `Figures/Index.pdf` sensitivities (`0.04`, `-8e-7`, `-0.91`), together with zero
  terminal control under `p(300) = 0` (`Figures/Controlscol.pdf`, `Controlsbr.pdf`).

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* Section `\label{sec:case-of-study}` (`Template3.tex:934-1240`):
  Tables `\label{values-parameters1}` (`947-967`), `\label{values-parameters2}` (`971-987`),
  `\label{values-parameters3}` (`990-1007`), `\label{values-parameters4}` (`1113-1123`);
  Sections 5.1 (`1017-1043`), 5.2 (`1045-1105`), and 5.3 (`1110-1239`).
* Printed Table 2/4 formatting slips (`Template3.tex:978, 982, 1117-1118`): `[4-83e-13, 2.42e-12]`
  denotes `4.83e-13`, `[3.50e-5, 384e-5]` denotes `3.84e-5`, and Table 4 prints 7 parameter columns
  (`c_1, c_1, c_3, c_4, d_1, d_2, d_3`) duplicating `c_1` in place of `c_2` and omitting `c_5`
  (we set `c₁ = … = c₅ = caseStateWeight = 0.5` matching `\label{Lagrangian}`).
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix MeasureTheory Metric Set Topology

/-! ### 1. Exact Section 5 Rational Parameters, Initial States, and Cost Weights -/

/-- Shared lower ZIKV recovery rate `δ_z^min = 1.11e-2` (Table `\label{values-parameters1}`). -/
noncomputable def caseDeltaZMin : ℝ := 111 / 10000
/-- Shared upper ZIKV recovery rate `δ_z^max = 7.14e-2` (Table `\label{values-parameters1}`). -/
noncomputable def caseDeltaZMax : ℝ := 714 / 10000
/-- Shared lower HIV progression rate `σ₁^min = 2.1e-4` (Table `\label{values-parameters1}`). -/
noncomputable def caseSigma1Min : ℝ := 21 / 100000
/-- Shared upper HIV progression rate `σ₁^max = 5.46e-4` (Table `\label{values-parameters1}`). -/
noncomputable def caseSigma1Max : ℝ := 546 / 1000000
/-- Shared AIDS-induced mortality rate `μ_h = 5.46e-5` (Table `\label{values-parameters1}`). -/
noncomputable def caseMuH : ℝ := 546 / 10000000
/-- Shared lower mosquito mortality rate `μ_m^min = 5e-2` (Table `\label{values-parameters1}`). -/
noncomputable def caseMuMMin : ℝ := 5 / 100
/-- Shared upper mosquito mortality rate `μ_m^max = 1.2e-1` (Table `\label{values-parameters1}`). -/
noncomputable def caseMuMMax : ℝ := 12 / 100
/-- Shared lower ZIKV mortality rate `μ_z^min = 3.42e-5` (Table `\label{values-parameters1}`). -/
noncomputable def caseMuZMin : ℝ := 342 / 10000000
/-- Shared upper ZIKV mortality rate `μ_z^max = 5.46e-5` (Table `\label{values-parameters1}`). -/
noncomputable def caseMuZMax : ℝ := 546 / 10000000
/-- Shared co-infection AIDS/ZIKV mortality rate `μ_{hz} = 0`. -/
def caseMuHz : ℝ := 0
/-- Shared co-infected progression rate `σ₂ = 4.55e-5` (Table `\label{values-parameters1}`). -/
noncomputable def caseSigma2 : ℝ := 455 / 10000000
/-- Shared lower co-infection transition probability `ω₁^min = 1e-3`
(Table `\label{values-parameters1}`). -/
noncomputable def caseOmega1Min : ℝ := 1 / 1000
/-- Shared upper co-infection transition probability `ω₁^max = 1e-2`
(Table `\label{values-parameters1}`). -/
noncomputable def caseOmega1Max : ℝ := 1 / 100
/-- Shared lower ZIKV-to-coinfection transition probability `ω₂^min = 1e-3`
(Table `\label{values-parameters1}`). -/
noncomputable def caseOmega2Min : ℝ := 1 / 1000
/-- Shared upper ZIKV-to-coinfection transition probability `ω₂^max = 1e-2`
(Table `\label{values-parameters1}`). -/
noncomputable def caseOmega2Max : ℝ := 1 / 100
/-- Shared co-infection recovery scaling factor `ε = 1e-10` (Table `\label{values-parameters1}`). -/
noncomputable def caseEpsilon : ℝ := 1 / 10 ^ 10

/-- Colombia mosquito-to-human transmission lower bound `6.25e-10`
(Table `\label{values-parameters2}`). -/
noncomputable def colBetaMMin : ℝ := 625 / 10 ^ 12
/-- Colombia mosquito-to-human transmission upper bound `1.25e-9`
(Table `\label{values-parameters2}`). -/
noncomputable def colBetaMMax : ℝ := 125 / 10 ^ 11
/-- Colombia sexual ZIKV transmission lower bound `2.08e-12`
(Table `\label{values-parameters2}`). -/
noncomputable def colBetaZMin : ℝ := 208 / 10 ^ 14
/-- Colombia sexual ZIKV transmission upper bound `1.04e-11`
(Table `\label{values-parameters2}`). -/
noncomputable def colBetaZMax : ℝ := 104 / 10 ^ 13
/-- Colombia sexual HIV transmission lower bound `6.25e-12`
(Table `\label{values-parameters2}`). -/
noncomputable def colBetaHMin : ℝ := 625 / 10 ^ 14
/-- Colombia sexual HIV transmission upper bound `1.46e-11`
(Table `\label{values-parameters2}`). -/
noncomputable def colBetaHMax : ℝ := 146 / 10 ^ 13
/-- Colombia human-to-mosquito transmission lower bound `2.08e-10`
(Table `\label{values-parameters2}`). -/
noncomputable def colAlphaMMin : ℝ := 208 / 10 ^ 12
/-- Colombia human-to-mosquito transmission upper bound `4.17e-10`
(Table `\label{values-parameters2}`). -/
noncomputable def colAlphaMMax : ℝ := 417 / 10 ^ 12
/-- Colombia human recruitment rate `Λ = 1.73e+3` (Table `\label{values-parameters2}`). -/
def colLambda : ℝ := 1730
/-- Colombia natural human mortality lower bound `3.59e-5`
(Table `\label{values-parameters2}`). -/
noncomputable def colMuMin : ℝ := 359 / 10 ^ 7
/-- Colombia natural human mortality upper bound `3.74e-5`
(Table `\label{values-parameters2}`). -/
noncomputable def colMuMax : ℝ := 374 / 10 ^ 7
/-- Colombia mosquito recruitment rate `Λ_m = 1.03e+7` (Table `\label{values-parameters2}`). -/
def colLambdaM : ℝ := 10300000

/-- Brazil mosquito-to-human transmission lower bound `2.42e-10`
(Table `\label{values-parameters2}`). -/
noncomputable def braBetaMMin : ℝ := 242 / 10 ^ 12
/-- Brazil mosquito-to-human transmission upper bound `2.9e-10`
(Table `\label{values-parameters2}`). -/
noncomputable def braBetaMMax : ℝ := 29 / 10 ^ 11
/-- Brazil sexual ZIKV transmission lower bound `4.83e-13` (printed `[4-83e-13, 2.42e-12]` in
`Template3.tex:978`). -/
noncomputable def braBetaZMin : ℝ := 483 / 10 ^ 15
/-- Brazil sexual ZIKV transmission upper bound `2.42e-12`
(Table `\label{values-parameters2}`). -/
noncomputable def braBetaZMax : ℝ := 242 / 10 ^ 14
/-- Brazil sexual HIV transmission lower bound `1.45e-12`
(Table `\label{values-parameters2}`). -/
noncomputable def braBetaHMin : ℝ := 145 / 10 ^ 14
/-- Brazil sexual HIV transmission upper bound `3.38e-12`
(Table `\label{values-parameters2}`). -/
noncomputable def braBetaHMax : ℝ := 338 / 10 ^ 14
/-- Brazil human-to-mosquito transmission lower bound `4.83e-11`
(Table `\label{values-parameters2}`). -/
noncomputable def braAlphaMMin : ℝ := 483 / 10 ^ 13
/-- Brazil human-to-mosquito transmission upper bound `9.66e-11`
(Table `\label{values-parameters2}`). -/
noncomputable def braAlphaMMax : ℝ := 966 / 10 ^ 13
/-- Brazil human recruitment rate `Λ = 7.44e+3` (Table `\label{values-parameters2}`). -/
def braLambda : ℝ := 7440
/-- Brazil natural human mortality lower bound `3.50e-5`
(Table `\label{values-parameters2}`). -/
noncomputable def braMuMin : ℝ := 350 / 10 ^ 7
/-- Brazil natural human mortality upper bound `3.84e-5` (printed `[3.50e-5, 384e-5]` in
`Template3.tex:982`). -/
noncomputable def braMuMax : ℝ := 384 / 10 ^ 7
/-- Brazil mosquito recruitment rate `Λ_m = 4.43e+7` (Table `\label{values-parameters2}`). -/
def braLambdaM : ℝ := 44300000

/-- Colombia 2015–2016 initial condition vector `(S, I_z, I_h, I_{hz}, A, R, S_m, I_m)` from
Table `\label{values-parameters3}` (`Template3.tex:996-1003`). -/
noncomputable def colombiaInitState : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![28800000, 9600000, 4320000, 48 / 10, 2832000, 2448000, 33600000, 14400000]

/-- Colombia HIV submodel projection `(S(0), I_h(0), A(0))` of `colombiaInitState`. -/
noncomputable def colombiaHivInitState : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![28800000, 4320000, 2832000]

/-- Colombia ZIKV submodel projection `(S(0), I_z(0), R(0), S_m(0), I_m(0))` of
`colombiaInitState`. -/
noncomputable def colombiaZikvInitState : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![28800000, 9600000, 2448000, 33600000, 14400000]

/-- Brazil 2015–2016 initial condition vector `(S, I_z, I_h, I_{hz}, A, R, S_m, I_m)` from
Table `\label{values-parameters3}` (`Template3.tex:996-1003`). -/
noncomputable def brazilInitState : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![124200000, 41400000, 18630000, 207 / 10, 12213000, 10557000, 144900000, 62100000]

/-- Brazil HIV submodel projection `(S(0), I_h(0), A(0))` of `brazilInitState`. -/
noncomputable def brazilHivInitState : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![124200000, 18630000, 12213000]

/-- Brazil ZIKV submodel projection `(S(0), I_z(0), R(0), S_m(0), I_m(0))` of `brazilInitState`. -/
noncomputable def brazilZikvInitState : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![124200000, 41400000, 10557000, 144900000, 62100000]

/-- Section 5 state running-cost weight `c_i = 0.5` (`Template3.tex:1118`). -/
noncomputable def caseStateWeight : ℝ := 1 / 2
/-- Section 5 personal-protection control weight `d₁ = 10^5` (`Template3.tex:1118`). -/
def caseCtrlWeight1 : ℝ := 10 ^ 5
/-- Section 5 ART control weight `d₂ = 10^7` (`Template3.tex:1118`). -/
def caseCtrlWeight2 : ℝ := 10 ^ 7
/-- Section 5 condom-use control weight `d₃ = 7 × 10^6` (`Template3.tex:1118`). -/
def caseCtrlWeight3 : ℝ := 7 * 10 ^ 6
/-- Section 5 control horizon `T = 300` days (`Template3.tex:1098`). -/
def caseTimeHorizon : ℝ := 300
/-- Section 5 maximum control bound `η_i^max = 1` (`Template3.tex:851, 1196`). -/
def caseCtrlMax : ℝ := 1

theorem colombiaInitState_def :
    colombiaInitState =
      WithLp.toLp 2 ![28800000, 9600000, 4320000, 48 / 10, 2832000, 2448000, 33600000, 14400000] :=
  by rfl

theorem colombiaHivInitState_def :
    colombiaHivInitState = WithLp.toLp 2 ![28800000, 4320000, 2832000] := by rfl

theorem colombiaZikvInitState_def :
    colombiaZikvInitState = WithLp.toLp 2 ![28800000, 9600000, 2448000, 33600000, 14400000] := by
  rfl

theorem brazilInitState_def :
    brazilInitState = WithLp.toLp 2
      ![124200000, 41400000, 18630000, 207 / 10, 12213000, 10557000, 144900000, 62100000] := by
  rfl

theorem brazilHivInitState_def :
    brazilHivInitState = WithLp.toLp 2 ![124200000, 18630000, 12213000] := by rfl

theorem brazilZikvInitState_def :
    brazilZikvInitState =
      WithLp.toLp 2 ![124200000, 41400000, 10557000, 144900000, 62100000] := by rfl

/-! ### 2. Initial-Condition Biological Region Membership -/

/-- Under the lower natural mortality bound `colMuMin`, `colombiaInitState` lies in `coinfOmega`
(and its HIV/ZIKV projections lie in `hivOmega` and `zikvOmega` with `0 < colombiaHivInitState 1`);
whereas under `colMuMax`, `N(0) = 48,000,004.8 > colLambda / colMuMax`, so `colombiaInitState` lies
outside `coinfOmega`. -/
theorem colombiaInitState_omega_membership :
    colombiaInitState ∈ coinfOmega colLambda colMuMin colLambdaM caseMuMMax ∧
      colombiaInitState ∉ coinfOmega colLambda colMuMax colLambdaM caseMuMMin ∧
      colombiaHivInitState ∈ hivOmega colLambda colMuMin ∧
      0 < colombiaHivInitState 1 ∧
      colombiaZikvInitState ∈ zikvOmega colLambda colMuMin colLambdaM caseMuMMax := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_coinfOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [colombiaInitState_def], ?_, ?_⟩ <;>
      simp [colombiaInitState_def, colLambda, colMuMin, colLambdaM, caseMuMMax] <;> norm_num
  · rw [mem_coinfOmega_iff]
    rintro ⟨_, hhum, -⟩
    simp [colombiaInitState_def, colLambda, colMuMax] at hhum
    norm_num at hhum
  · rw [mem_hivOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [colombiaHivInitState_def], ?_⟩
    simp [colombiaHivInitState_def, colLambda, colMuMin]; norm_num
  · simp [colombiaHivInitState_def]
  · rw [mem_zikvOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [colombiaZikvInitState_def], ?_, ?_⟩ <;>
      simp [colombiaZikvInitState_def, colLambda, colMuMin, colLambdaM, caseMuMMax] <;> norm_num

/-- Under `braMuMin`, `brazilInitState` lies in `coinfOmega` (and its HIV/ZIKV projections lie in
`hivOmega` and `zikvOmega` with `0 < brazilHivInitState 1`), whereas under `braMuMax`,
`N(0) = 207,000,020.7 > braLambda / braMuMax`. -/
theorem brazilInitState_omega_membership :
    brazilInitState ∈ coinfOmega braLambda braMuMin braLambdaM caseMuMMax ∧
      brazilInitState ∉ coinfOmega braLambda braMuMax braLambdaM caseMuMMin ∧
      brazilHivInitState ∈ hivOmega braLambda braMuMin ∧
      0 < brazilHivInitState 1 ∧
      brazilZikvInitState ∈ zikvOmega braLambda braMuMin braLambdaM caseMuMMax := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_coinfOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [brazilInitState_def], ?_, ?_⟩ <;>
      simp [brazilInitState_def, braLambda, braMuMin, braLambdaM, caseMuMMax] <;> norm_num
  · rw [mem_coinfOmega_iff]
    rintro ⟨_, hhum, -⟩
    simp [brazilInitState_def, braLambda, braMuMax] at hhum
    norm_num at hhum
  · rw [mem_hivOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [brazilHivInitState_def], ?_⟩
    simp [brazilHivInitState_def, braLambda, braMuMin]; norm_num
  · simp [brazilHivInitState_def]
  · rw [mem_zikvOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [brazilZikvInitState_def], ?_, ?_⟩ <;>
      simp [brazilZikvInitState_def, braLambda, braMuMin, braLambdaM, caseMuMMax] <;> norm_num

/-! ### 3. Threshold Inequalities and Joint Subcritical/Supercritical Stability Witnesses -/

private lemma zikvRz_lt_of_bound {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m B : ℝ}
    (h1 : zikvRz1 Λ β_z μ μ_z δ_z ≤ B)
    (hr₂ : 0 ≤ (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m)
    (hsq : (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m <
      (B - zikvRz1 Λ β_z μ μ_z δ_z) ^ 2) :
    zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < B := by
  rw [zikvRz_def, zikvRz2_def]
  have hB : 0 < B - zikvRz1 Λ β_z μ μ_z δ_z := by
    have hpos_sq : 0 < (B - zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 := lt_of_le_of_lt hr₂ hsq
    have hne : B - zikvRz1 Λ β_z μ μ_z δ_z ≠ 0 := by
      intro h0
      rw [h0] at hpos_sq
      norm_num at hpos_sq
    exact lt_of_le_of_ne (sub_nonneg.mpr h1) hne.symm
  have hsqrt : Real.sqrt
      ((zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) <
      B - zikvRz1 Λ β_z μ μ_z δ_z :=
    (Real.sqrt_lt' hB).mpr hsq
  linarith

private lemma lt_zikvRz_of_bound {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m A : ℝ}
    (h1 : 0 ≤ A - zikvRz1 Λ β_z μ μ_z δ_z)
    (hsq : (A - zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 <
      (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) :
    A < zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  rw [zikvRz_def, zikvRz2_def]
  have hsqrt := (Real.lt_sqrt h1).mpr hsq
  linarith

/-- Joint subcritical threshold and stability verification for Colombia (`μ = colMuMin`):
`colombiaInitState` lies in `coinfOmega`, `coinfR0 < 1` (`hivRh ∈ (1/2, 52/100)`,
`zikvRz < 3/10`, `zikvRzStar < 1/10`), global ODE solutions starting at `colombiaInitState` remain
in `coinfOmega`, `coinfDFE` is LAS for the co-infection system, `hivDFE` is GAS in `hivOmega`, and
`zikvDFE` is GAS in `zikvOmega`. In addition, the extreme upper-mortality corner (`μ = colMuMax`)
satisfies `coinfR0 < 1/2` and co-infection DFE LAS. -/
theorem colombia_subcritical_joint_stability :
    colombiaInitState ∈ coinfOmega colLambda colMuMin colLambdaM caseMuMMax ∧
      hivRh colLambda colBetaHMin caseSigma1Max colMuMin < 52 / 100 ∧
      zikvRzStar colLambda colBetaMMin colBetaZMin colMuMin caseMuZMax caseDeltaZMax
        colLambdaM colAlphaMMin caseMuMMax < 1 / 10 ∧
      zikvRz colLambda colBetaMMin colBetaZMin colMuMin caseMuZMax caseDeltaZMax
        colLambdaM colAlphaMMin caseMuMMax < 3 / 10 ∧
      coinfR0 colLambda colBetaMMin colBetaZMin colBetaHMin caseSigma1Max colMuMin
        caseMuZMax caseDeltaZMax colLambdaM colAlphaMMin caseMuMMax < 1 ∧
      ODE.IsLocallyAsymptoticallyStable
        (coinfField colLambda colBetaMMin colBetaZMin colBetaHMin caseSigma1Max caseSigma2
          colMuMin caseMuZMax caseMuH caseMuHz caseDeltaZMax caseOmega1Min caseOmega2Min
          caseEpsilon colLambdaM colAlphaMMin caseMuMMax)
        (coinfDFE colLambda colMuMin colLambdaM caseMuMMax) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (hivField colLambda colBetaHMin caseSigma1Max colMuMin caseMuH)
        (hivOmega colLambda colMuMin) (hivDFE colLambda colMuMin) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (zikvField colLambda colBetaMMin colBetaZMin colMuMin caseMuZMax caseDeltaZMax
          colLambdaM colAlphaMMin caseMuMMax)
        (zikvOmega colLambda colMuMin colLambdaM caseMuMMax)
        (zikvDFE colLambda colMuMin colLambdaM caseMuMMax) ∧
      coinfR0 colLambda colBetaMMin colBetaZMin colBetaHMin caseSigma1Max colMuMax
        caseMuZMax caseDeltaZMax colLambdaM colAlphaMMin caseMuMMax < 1 / 2 ∧
      ODE.IsLocallyAsymptoticallyStable
        (coinfField colLambda colBetaMMin colBetaZMin colBetaHMin caseSigma1Max caseSigma2
          colMuMax caseMuZMax caseMuH caseMuHz caseDeltaZMax caseOmega1Min caseOmega2Min
          caseEpsilon colLambdaM colAlphaMMin caseMuMMax)
        (coinfDFE colLambda colMuMax colLambdaM caseMuMMax) := by
  have hmem := colombiaInitState_omega_membership.1
  have hRh : hivRh colLambda colBetaHMin caseSigma1Max colMuMin < 52 / 100 := by
    rw [hivRh_def]; norm_num [colLambda, colBetaHMin, caseSigma1Max, colMuMin]
  have hRzs : zikvRzStar colLambda colBetaMMin colBetaZMin colMuMin caseMuZMax caseDeltaZMax
      colLambdaM colAlphaMMin caseMuMMax < 1 / 10 := by
    rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]
    norm_num [colLambda, colBetaMMin, colBetaZMin, colMuMin, caseMuZMax, caseDeltaZMax,
      colLambdaM, colAlphaMMin, caseMuMMax]
  have hRz : zikvRz colLambda colBetaMMin colBetaZMin colMuMin caseMuZMax caseDeltaZMax
      colLambdaM colAlphaMMin caseMuMMax < 3 / 10 := by
    refine zikvRz_lt_of_bound ?_ ?_ ?_
    · rw [zikvRz1_def]
      norm_num [colLambda, colBetaZMin, colMuMin, caseMuZMax, caseDeltaZMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMin, colBetaZMin, colMuMin, caseMuZMax, caseDeltaZMax,
        colLambdaM, colAlphaMMin, caseMuMMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMin, colBetaZMin, colMuMin, caseMuZMax, caseDeltaZMax,
        colLambdaM, colAlphaMMin, caseMuMMax]
  have hR0 : coinfR0 colLambda colBetaMMin colBetaZMin colBetaHMin caseSigma1Max colMuMin
      caseMuZMax caseDeltaZMax colLambdaM colAlphaMMin caseMuMMax < 1 := by
    rw [coinfR0_def, max_lt_iff]; exact ⟨by linarith, by linarith⟩
  have hcoinf := (coinf_dfe_las_of_R0_lt_one
    (Λ := colLambda) (β_m := colBetaMMin) (β_z := colBetaZMin) (β_h := colBetaHMin)
    (σ₁ := caseSigma1Max) (σ₂ := caseSigma2) (μ := colMuMin) (μ_z := caseMuZMax)
    (μ_h := caseMuH) (μ_hz := caseMuHz) (δ_z := caseDeltaZMax) (ω₁ := caseOmega1Min)
    (ω₂ := caseOmega2Min) (ε := caseEpsilon) (Λ_m := colLambdaM) (α_m := colAlphaMMin)
    (μ_m := caseMuMMax)
    (by norm_num [colLambda]) (by norm_num [colBetaMMin]) (by norm_num [colMuMin])
    (by norm_num [caseMuZMax]) (by norm_num [caseMuH]) (by norm_num [caseMuHz])
    (by norm_num [caseDeltaZMax]) (by norm_num [caseEpsilon]) (by norm_num [caseSigma1Max])
    (by norm_num [caseSigma2]) (by norm_num [colLambdaM]) (by norm_num [colAlphaMMin])
    (by norm_num [caseMuMMax]) hR0).2
  have hhiv := hiv_dfe_gas_of_Rh_lt_one (Λ := colLambda) (β_h := colBetaHMin)
    (σ₁ := caseSigma1Max) (μ := colMuMin) (μ_h := caseMuH)
    (by norm_num [colLambda]) (by norm_num [colBetaHMin]) (by norm_num [caseSigma1Max])
    (by norm_num [colMuMin]) (by norm_num [caseMuH]) (by linarith)
  have hzikv := zikv_dfe_gas_of_RzStar_lt_one (Λ := colLambda) (β_m := colBetaMMin)
    (β_z := colBetaZMin) (μ := colMuMin) (μ_z := caseMuZMax) (δ_z := caseDeltaZMax)
    (Λ_m := colLambdaM) (α_m := colAlphaMMin) (μ_m := caseMuMMax)
    (by norm_num [colLambda]) (by norm_num [colBetaMMin]) (by norm_num [colBetaZMin])
    (by norm_num [colMuMin]) (by norm_num [caseMuZMax]) (by norm_num [caseDeltaZMax])
    (by norm_num [colLambdaM]) (by norm_num [colAlphaMMin]) (by norm_num [caseMuMMax])
    (by linarith)
  have hRh_ext : hivRh colLambda colBetaHMin caseSigma1Max colMuMax < 1 / 2 := by
    rw [hivRh_def]; norm_num [colLambda, colBetaHMin, caseSigma1Max, colMuMax]
  have hRz_ext : zikvRz colLambda colBetaMMin colBetaZMin colMuMax caseMuZMax caseDeltaZMax
      colLambdaM colAlphaMMin caseMuMMax < 1 / 2 := by
    refine zikvRz_lt_of_bound ?_ ?_ ?_
    · rw [zikvRz1_def]
      norm_num [colLambda, colBetaZMin, colMuMax, caseMuZMax, caseDeltaZMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMin, colBetaZMin, colMuMax, caseMuZMax, caseDeltaZMax,
        colLambdaM, colAlphaMMin, caseMuMMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMin, colBetaZMin, colMuMax, caseMuZMax, caseDeltaZMax,
        colLambdaM, colAlphaMMin, caseMuMMax]
  have hR0_ext : coinfR0 colLambda colBetaMMin colBetaZMin colBetaHMin caseSigma1Max colMuMax
      caseMuZMax caseDeltaZMax colLambdaM colAlphaMMin caseMuMMax < 1 / 2 := by
    rw [coinfR0_def, max_lt_iff]; exact ⟨hRh_ext, hRz_ext⟩
  have hcoinf_ext := (coinf_dfe_las_of_R0_lt_one
    (Λ := colLambda) (β_m := colBetaMMin) (β_z := colBetaZMin) (β_h := colBetaHMin)
    (σ₁ := caseSigma1Max) (σ₂ := caseSigma2) (μ := colMuMax) (μ_z := caseMuZMax)
    (μ_h := caseMuH) (μ_hz := caseMuHz) (δ_z := caseDeltaZMax) (ω₁ := caseOmega1Min)
    (ω₂ := caseOmega2Min) (ε := caseEpsilon) (Λ_m := colLambdaM) (α_m := colAlphaMMin)
    (μ_m := caseMuMMax)
    (by norm_num [colLambda]) (by norm_num [colBetaMMin]) (by norm_num [colMuMax])
    (by norm_num [caseMuZMax]) (by norm_num [caseMuH]) (by norm_num [caseMuHz])
    (by norm_num [caseDeltaZMax]) (by norm_num [caseEpsilon]) (by norm_num [caseSigma1Max])
    (by norm_num [caseSigma2]) (by norm_num [colLambdaM]) (by norm_num [colAlphaMMin])
    (by norm_num [caseMuMMax]) (by linarith)).2
  exact ⟨hmem, hRh, hRzs, hRz, hR0, hcoinf, hhiv, hzikv, hR0_ext, hcoinf_ext⟩

/-- Joint supercritical threshold, instability, and endemic stability verification for Colombia
(`μ = colMuMin`): `colombiaInitState ∈ coinfOmega`, `colombiaHivInitState` lies in the positive-
infectious invariant stratum `{x ∈ hivOmega | 0 < x 1}`, `2.8 < hivRh < 2.9`, `9 < zikvRzStar`,
`3 < zikvRz < 3.1`, `3 < coinfR0`, `hivDFE` is unstable, `hivEndemic` is GAS on
`{x ∈ hivOmega | 0 < x 1}`, and `zikvEndemic` lies in `zikvOmega` and is LAS. -/
theorem colombia_supercritical_joint_stability :
    colombiaInitState ∈ coinfOmega colLambda colMuMin colLambdaM caseMuMMin ∧
      colombiaHivInitState ∈ {x ∈ hivOmega colLambda colMuMin | 0 < x 1} ∧
      28 / 10 < hivRh colLambda colBetaHMax caseSigma1Min colMuMin ∧
      hivRh colLambda colBetaHMax caseSigma1Min colMuMin < 29 / 10 ∧
      9 < zikvRzStar colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
        colLambdaM colAlphaMMax caseMuMMin ∧
      3 < zikvRz colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
        colLambdaM colAlphaMMax caseMuMMin ∧
      zikvRz colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
        colLambdaM colAlphaMMax caseMuMMin < 31 / 10 ∧
      3 < coinfR0 colLambda colBetaMMax colBetaZMax colBetaHMax caseSigma1Min colMuMin
        caseMuZMin caseDeltaZMin colLambdaM colAlphaMMax caseMuMMin ∧
      ¬ ODE.IsLyapunovStable
        (hivField colLambda colBetaHMax caseSigma1Min colMuMin caseMuH)
        (hivDFE colLambda colMuMin) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (hivField colLambda colBetaHMax caseSigma1Min colMuMin caseMuH)
        {x ∈ hivOmega colLambda colMuMin | 0 < x 1}
        (hivEndemic colLambda colBetaHMax caseSigma1Min colMuMin caseMuH) ∧
      ODE.IsLocallyAsymptoticallyStable
        (zikvField colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
          colLambdaM colAlphaMMax caseMuMMin)
        (zikvEndemic colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
          colLambdaM colAlphaMMax caseMuMMin) := by
  have hinit : colombiaInitState ∈ coinfOmega colLambda colMuMin colLambdaM caseMuMMin := by
    have h0 := colombiaInitState_omega_membership.1
    rw [mem_coinfOmega_iff] at h0 ⊢
    refine ⟨h0.1, h0.2.1, h0.2.2.trans ?_⟩
    norm_num [colLambdaM, caseMuMMax, caseMuMMin]
  have hhiv_mem : colombiaHivInitState ∈ {x ∈ hivOmega colLambda colMuMin | 0 < x 1} :=
    ⟨colombiaInitState_omega_membership.2.2.1, colombiaInitState_omega_membership.2.2.2.1⟩
  have hRh_lo : 28 / 10 < hivRh colLambda colBetaHMax caseSigma1Min colMuMin := by
    rw [hivRh_def]; norm_num [colLambda, colBetaHMax, caseSigma1Min, colMuMin]
  have hRh_hi : hivRh colLambda colBetaHMax caseSigma1Min colMuMin < 29 / 10 := by
    rw [hivRh_def]; norm_num [colLambda, colBetaHMax, caseSigma1Min, colMuMin]
  have hRzs : 9 < zikvRzStar colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
      colLambdaM colAlphaMMax caseMuMMin := by
    rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]
    norm_num [colLambda, colBetaMMax, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin,
      colLambdaM, colAlphaMMax, caseMuMMin]
  have hRz_lo : 3 < zikvRz colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
      colLambdaM colAlphaMMax caseMuMMin := by
    refine lt_zikvRz_of_bound ?_ ?_
    · rw [zikvRz1_def]; norm_num [colLambda, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMax, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin,
        colLambdaM, colAlphaMMax, caseMuMMin]
  have hRz_hi : zikvRz colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
      colLambdaM colAlphaMMax caseMuMMin < 31 / 10 := by
    refine zikvRz_lt_of_bound ?_ ?_ ?_
    · rw [zikvRz1_def]; norm_num [colLambda, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMax, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin,
        colLambdaM, colAlphaMMax, caseMuMMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMax, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin,
        colLambdaM, colAlphaMMax, caseMuMMin]
  have hR0 : 3 < coinfR0 colLambda colBetaMMax colBetaZMax colBetaHMax caseSigma1Min colMuMin
      caseMuZMin caseDeltaZMin colLambdaM colAlphaMMax caseMuMMin := by
    rw [coinfR0_def]; exact lt_sup_iff.mpr (Or.inr hRz_lo)
  have h_hiv_inst := not_isLyapunovStable_hivDFE_of_one_lt_Rh
    (Λ := colLambda) (β_h := colBetaHMax) (σ₁ := caseSigma1Min) (μ := colMuMin) (μ_h := caseMuH)
    (by norm_num [caseSigma1Min]) (by norm_num [colMuMin]) (by linarith)
  have h_hiv_gas := hiv_endemic_gas_of_one_lt_Rh
    (Λ := colLambda) (β_h := colBetaHMax) (σ₁ := caseSigma1Min) (μ := colMuMin) (μ_h := caseMuH)
    (by norm_num [colBetaHMax]) (by norm_num [caseSigma1Min]) (by norm_num [colMuMin])
    (by norm_num [caseMuH]) (by linarith)
  have h_zikv_las : ODE.IsLocallyAsymptoticallyStable
      (zikvField colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
        colLambdaM colAlphaMMax caseMuMMin)
      (zikvEndemic colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
        colLambdaM colAlphaMMax caseMuMMin) :=
    zikv_endemic_las_of_RzStar_gt_one
      (by norm_num [colLambda]) (by norm_num [colBetaMMax]) (by norm_num [colBetaZMax])
      (by norm_num [colMuMin]) (by norm_num [caseMuZMin]) (by norm_num [caseDeltaZMin])
      (by norm_num [colLambdaM]) (by norm_num [colAlphaMMax]) (by norm_num [caseMuMMin])
      (by linarith)
  exact ⟨hinit, hhiv_mem, hRh_lo, hRh_hi, hRzs, hRz_lo, hRz_hi, hR0,
    h_hiv_inst, h_hiv_gas, h_zikv_las⟩

/-- Joint subcritical threshold and stability verification for Brazil (`μ = braMuMin` and extreme
upper-mortality `μ = braMuMax`). -/
theorem brazil_subcritical_joint_stability :
    brazilInitState ∈ coinfOmega braLambda braMuMin braLambdaM caseMuMMax ∧
      hivRh braLambda braBetaHMin caseSigma1Max braMuMin < 54 / 100 ∧
      zikvRzStar braLambda braBetaMMin braBetaZMin braMuMin caseMuZMax caseDeltaZMax
        braLambdaM braAlphaMMin caseMuMMax < 11 / 100 ∧
      zikvRz braLambda braBetaMMin braBetaZMin braMuMin caseMuZMax caseDeltaZMax
        braLambdaM braAlphaMMin caseMuMMax < 33 / 100 ∧
      coinfR0 braLambda braBetaMMin braBetaZMin braBetaHMin caseSigma1Max braMuMin
        caseMuZMax caseDeltaZMax braLambdaM braAlphaMMin caseMuMMax < 1 ∧
      ODE.IsLocallyAsymptoticallyStable
        (coinfField braLambda braBetaMMin braBetaZMin braBetaHMin caseSigma1Max caseSigma2
          braMuMin caseMuZMax caseMuH caseMuHz caseDeltaZMax caseOmega1Min caseOmega2Min
          caseEpsilon braLambdaM braAlphaMMin caseMuMMax)
        (coinfDFE braLambda braMuMin braLambdaM caseMuMMax) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (hivField braLambda braBetaHMin caseSigma1Max braMuMin caseMuH)
        (hivOmega braLambda braMuMin) (hivDFE braLambda braMuMin) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (zikvField braLambda braBetaMMin braBetaZMin braMuMin caseMuZMax caseDeltaZMax
          braLambdaM braAlphaMMin caseMuMMax)
        (zikvOmega braLambda braMuMin braLambdaM caseMuMMax)
        (zikvDFE braLambda braMuMin braLambdaM caseMuMMax) ∧
      coinfR0 braLambda braBetaMMin braBetaZMin braBetaHMin caseSigma1Max braMuMax
        caseMuZMax caseDeltaZMax braLambdaM braAlphaMMin caseMuMMax < 1 / 2 ∧
      ODE.IsLocallyAsymptoticallyStable
        (coinfField braLambda braBetaMMin braBetaZMin braBetaHMin caseSigma1Max caseSigma2
          braMuMax caseMuZMax caseMuH caseMuHz caseDeltaZMax caseOmega1Min caseOmega2Min
          caseEpsilon braLambdaM braAlphaMMin caseMuMMax)
        (coinfDFE braLambda braMuMax braLambdaM caseMuMMax) := by
  have hmem := brazilInitState_omega_membership.1
  have hRh : hivRh braLambda braBetaHMin caseSigma1Max braMuMin < 54 / 100 := by
    rw [hivRh_def]; norm_num [braLambda, braBetaHMin, caseSigma1Max, braMuMin]
  have hRzs : zikvRzStar braLambda braBetaMMin braBetaZMin braMuMin caseMuZMax caseDeltaZMax
      braLambdaM braAlphaMMin caseMuMMax < 11 / 100 := by
    rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]
    norm_num [braLambda, braBetaMMin, braBetaZMin, braMuMin, caseMuZMax, caseDeltaZMax,
      braLambdaM, braAlphaMMin, caseMuMMax]
  have hRz : zikvRz braLambda braBetaMMin braBetaZMin braMuMin caseMuZMax caseDeltaZMax
      braLambdaM braAlphaMMin caseMuMMax < 33 / 100 := by
    refine zikvRz_lt_of_bound ?_ ?_ ?_
    · rw [zikvRz1_def]; norm_num [braLambda, braBetaZMin, braMuMin, caseMuZMax, caseDeltaZMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMin, braBetaZMin, braMuMin, caseMuZMax,
        caseDeltaZMax, braLambdaM, braAlphaMMin, caseMuMMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMin, braBetaZMin, braMuMin, caseMuZMax,
        caseDeltaZMax, braLambdaM, braAlphaMMin, caseMuMMax]
  have hR0 : coinfR0 braLambda braBetaMMin braBetaZMin braBetaHMin caseSigma1Max braMuMin
      caseMuZMax caseDeltaZMax braLambdaM braAlphaMMin caseMuMMax < 1 := by
    rw [coinfR0_def, max_lt_iff]; exact ⟨by linarith, by linarith⟩
  have hcoinf := (coinf_dfe_las_of_R0_lt_one
    (Λ := braLambda) (β_m := braBetaMMin) (β_z := braBetaZMin) (β_h := braBetaHMin)
    (σ₁ := caseSigma1Max) (σ₂ := caseSigma2) (μ := braMuMin) (μ_z := caseMuZMax)
    (μ_h := caseMuH) (μ_hz := caseMuHz) (δ_z := caseDeltaZMax) (ω₁ := caseOmega1Min)
    (ω₂ := caseOmega2Min) (ε := caseEpsilon) (Λ_m := braLambdaM) (α_m := braAlphaMMin)
    (μ_m := caseMuMMax)
    (by norm_num [braLambda]) (by norm_num [braBetaMMin]) (by norm_num [braMuMin])
    (by norm_num [caseMuZMax]) (by norm_num [caseMuH]) (by norm_num [caseMuHz])
    (by norm_num [caseDeltaZMax]) (by norm_num [caseEpsilon]) (by norm_num [caseSigma1Max])
    (by norm_num [caseSigma2]) (by norm_num [braLambdaM]) (by norm_num [braAlphaMMin])
    (by norm_num [caseMuMMax]) hR0).2
  have hhiv := hiv_dfe_gas_of_Rh_lt_one (Λ := braLambda) (β_h := braBetaHMin)
    (σ₁ := caseSigma1Max) (μ := braMuMin) (μ_h := caseMuH)
    (by norm_num [braLambda]) (by norm_num [braBetaHMin]) (by norm_num [caseSigma1Max])
    (by norm_num [braMuMin]) (by norm_num [caseMuH]) (by linarith)
  have hzikv := zikv_dfe_gas_of_RzStar_lt_one (Λ := braLambda) (β_m := braBetaMMin)
    (β_z := braBetaZMin) (μ := braMuMin) (μ_z := caseMuZMax) (δ_z := caseDeltaZMax)
    (Λ_m := braLambdaM) (α_m := braAlphaMMin) (μ_m := caseMuMMax)
    (by norm_num [braLambda]) (by norm_num [braBetaMMin]) (by norm_num [braBetaZMin])
    (by norm_num [braMuMin]) (by norm_num [caseMuZMax]) (by norm_num [caseDeltaZMax])
    (by norm_num [braLambdaM]) (by norm_num [braAlphaMMin]) (by norm_num [caseMuMMax])
    (by linarith)
  have hRh_ext : hivRh braLambda braBetaHMin caseSigma1Max braMuMax < 1 / 2 := by
    rw [hivRh_def]; norm_num [braLambda, braBetaHMin, caseSigma1Max, braMuMax]
  have hRz_ext : zikvRz braLambda braBetaMMin braBetaZMin braMuMax caseMuZMax caseDeltaZMax
      braLambdaM braAlphaMMin caseMuMMax < 1 / 2 := by
    refine zikvRz_lt_of_bound ?_ ?_ ?_
    · rw [zikvRz1_def]; norm_num [braLambda, braBetaZMin, braMuMax, caseMuZMax, caseDeltaZMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMin, braBetaZMin, braMuMax, caseMuZMax, caseDeltaZMax,
        braLambdaM, braAlphaMMin, caseMuMMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMin, braBetaZMin, braMuMax, caseMuZMax, caseDeltaZMax,
        braLambdaM, braAlphaMMin, caseMuMMax]
  have hR0_ext : coinfR0 braLambda braBetaMMin braBetaZMin braBetaHMin caseSigma1Max braMuMax
      caseMuZMax caseDeltaZMax braLambdaM braAlphaMMin caseMuMMax < 1 / 2 := by
    rw [coinfR0_def, max_lt_iff]; exact ⟨hRh_ext, hRz_ext⟩
  have hcoinf_ext := (coinf_dfe_las_of_R0_lt_one
    (Λ := braLambda) (β_m := braBetaMMin) (β_z := braBetaZMin) (β_h := braBetaHMin)
    (σ₁ := caseSigma1Max) (σ₂ := caseSigma2) (μ := braMuMax) (μ_z := caseMuZMax)
    (μ_h := caseMuH) (μ_hz := caseMuHz) (δ_z := caseDeltaZMax) (ω₁ := caseOmega1Min)
    (ω₂ := caseOmega2Min) (ε := caseEpsilon) (Λ_m := braLambdaM) (α_m := braAlphaMMin)
    (μ_m := caseMuMMax)
    (by norm_num [braLambda]) (by norm_num [braBetaMMin]) (by norm_num [braMuMax])
    (by norm_num [caseMuZMax]) (by norm_num [caseMuH]) (by norm_num [caseMuHz])
    (by norm_num [caseDeltaZMax]) (by norm_num [caseEpsilon]) (by norm_num [caseSigma1Max])
    (by norm_num [caseSigma2]) (by norm_num [braLambdaM]) (by norm_num [braAlphaMMin])
    (by norm_num [caseMuMMax]) (by linarith)).2
  exact ⟨hmem, hRh, hRzs, hRz, hR0, hcoinf, hhiv, hzikv, hR0_ext, hcoinf_ext⟩

/-- Joint supercritical threshold, instability, and endemic stability verification for Brazil
(`μ = braMuMin`). -/
theorem brazil_supercritical_joint_stability :
    brazilInitState ∈ coinfOmega braLambda braMuMin braLambdaM caseMuMMin ∧
      brazilHivInitState ∈ {x ∈ hivOmega braLambda braMuMin | 0 < x 1} ∧
      29 / 10 < hivRh braLambda braBetaHMax caseSigma1Min braMuMin ∧
      hivRh braLambda braBetaHMax caseSigma1Min braMuMin < 3 ∧
      9 < zikvRzStar braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
        braLambdaM braAlphaMMax caseMuMMin ∧
      3 < zikvRz braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
        braLambdaM braAlphaMMax caseMuMMin ∧
      zikvRz braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
        braLambdaM braAlphaMMax caseMuMMin < 31 / 10 ∧
      3 < coinfR0 braLambda braBetaMMax braBetaZMax braBetaHMax caseSigma1Min braMuMin
        caseMuZMin caseDeltaZMin braLambdaM braAlphaMMax caseMuMMin ∧
      ¬ ODE.IsLyapunovStable
        (hivField braLambda braBetaHMax caseSigma1Min braMuMin caseMuH)
        (hivDFE braLambda braMuMin) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (hivField braLambda braBetaHMax caseSigma1Min braMuMin caseMuH)
        {x ∈ hivOmega braLambda braMuMin | 0 < x 1}
        (hivEndemic braLambda braBetaHMax caseSigma1Min braMuMin caseMuH) ∧
      ODE.IsLocallyAsymptoticallyStable
        (zikvField braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
          braLambdaM braAlphaMMax caseMuMMin)
        (zikvEndemic braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
          braLambdaM braAlphaMMax caseMuMMin) := by
  have hinit : brazilInitState ∈ coinfOmega braLambda braMuMin braLambdaM caseMuMMin := by
    have h0 := brazilInitState_omega_membership.1
    rw [mem_coinfOmega_iff] at h0 ⊢
    refine ⟨h0.1, h0.2.1, h0.2.2.trans ?_⟩
    norm_num [braLambdaM, caseMuMMax, caseMuMMin]
  have hhiv_mem : brazilHivInitState ∈ {x ∈ hivOmega braLambda braMuMin | 0 < x 1} :=
    ⟨brazilInitState_omega_membership.2.2.1, brazilInitState_omega_membership.2.2.2.1⟩
  have hRh_lo : 29 / 10 < hivRh braLambda braBetaHMax caseSigma1Min braMuMin := by
    rw [hivRh_def]; norm_num [braLambda, braBetaHMax, caseSigma1Min, braMuMin]
  have hRh_hi : hivRh braLambda braBetaHMax caseSigma1Min braMuMin < 3 := by
    rw [hivRh_def]; norm_num [braLambda, braBetaHMax, caseSigma1Min, braMuMin]
  have hRzs : 9 < zikvRzStar braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
      braLambdaM braAlphaMMax caseMuMMin := by
    rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]
    norm_num [braLambda, braBetaMMax, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin,
      braLambdaM, braAlphaMMax, caseMuMMin]
  have hRz_lo : 3 < zikvRz braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
      braLambdaM braAlphaMMax caseMuMMin := by
    refine lt_zikvRz_of_bound ?_ ?_
    · rw [zikvRz1_def]; norm_num [braLambda, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMax, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin,
        braLambdaM, braAlphaMMax, caseMuMMin]
  have hRz_hi : zikvRz braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
      braLambdaM braAlphaMMax caseMuMMin < 31 / 10 := by
    refine zikvRz_lt_of_bound ?_ ?_ ?_
    · rw [zikvRz1_def]; norm_num [braLambda, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMax, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin,
        braLambdaM, braAlphaMMax, caseMuMMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMax, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin,
        braLambdaM, braAlphaMMax, caseMuMMin]
  have hR0 : 3 < coinfR0 braLambda braBetaMMax braBetaZMax braBetaHMax caseSigma1Min braMuMin
      caseMuZMin caseDeltaZMin braLambdaM braAlphaMMax caseMuMMin := by
    rw [coinfR0_def]; exact lt_sup_iff.mpr (Or.inr hRz_lo)
  have h_hiv_inst := not_isLyapunovStable_hivDFE_of_one_lt_Rh
    (Λ := braLambda) (β_h := braBetaHMax) (σ₁ := caseSigma1Min) (μ := braMuMin) (μ_h := caseMuH)
    (by norm_num [caseSigma1Min]) (by norm_num [braMuMin]) (by linarith)
  have h_hiv_gas := hiv_endemic_gas_of_one_lt_Rh
    (Λ := braLambda) (β_h := braBetaHMax) (σ₁ := caseSigma1Min) (μ := braMuMin) (μ_h := caseMuH)
    (by norm_num [braBetaHMax]) (by norm_num [caseSigma1Min]) (by norm_num [braMuMin])
    (by norm_num [caseMuH]) (by linarith)
  have h_zikv_las : ODE.IsLocallyAsymptoticallyStable
      (zikvField braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
        braLambdaM braAlphaMMax caseMuMMin)
      (zikvEndemic braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
        braLambdaM braAlphaMMax caseMuMMin) :=
    zikv_endemic_las_of_RzStar_gt_one
      (by norm_num [braLambda]) (by norm_num [braBetaMMax]) (by norm_num [braBetaZMax])
      (by norm_num [braMuMin]) (by norm_num [caseMuZMin]) (by norm_num [caseDeltaZMin])
      (by norm_num [braLambdaM]) (by norm_num [braAlphaMMax]) (by norm_num [caseMuMMin])
      (by linarith)
  exact ⟨hinit, hhiv_mem, hRh_lo, hRh_hi, hRzs, hRz_lo, hRz_hi, hR0,
    h_hiv_inst, h_hiv_gas, h_zikv_las⟩

/-! ### 4. Sensitivity-Index Signs and Magnitude Rankings (Section 5.1) -/

/-- General Section 5.1 sensitivity-index ranking for `hivRh`: for any positive parameters
`Λ, β_h, σ₁, μ > 0`, `μ` has the largest-magnitude index (`|Γ_μ| > 1`), followed by `β_h` and `Λ`
(`Γ_{β_h} = Γ_Λ = 1`), and then `σ₁` (`|Γ_{σ₁}| < 1`). -/
theorem sensitivityIndex_hivRh_ranking {Λ β_h σ₁ μ : ℝ}
    (hΛ : 0 < Λ) (hβ : 0 < β_h) (hσ₁ : 0 < σ₁) (hμ : 0 < μ) :
    0 < sensitivityIndex (fun b ↦ hivRh Λ b σ₁ μ) β_h ∧
      0 < sensitivityIndex (fun l ↦ hivRh l β_h σ₁ μ) Λ ∧
      sensitivityIndex (fun m ↦ hivRh Λ β_h σ₁ m) μ < 0 ∧
      sensitivityIndex (fun s ↦ hivRh Λ β_h s μ) σ₁ < 0 ∧
      |sensitivityIndex (fun s ↦ hivRh Λ β_h s μ) σ₁| <
        |sensitivityIndex (fun b ↦ hivRh Λ b σ₁ μ) β_h| ∧
      |sensitivityIndex (fun b ↦ hivRh Λ b σ₁ μ) β_h| =
        |sensitivityIndex (fun l ↦ hivRh l β_h σ₁ μ) Λ| ∧
      |sensitivityIndex (fun b ↦ hivRh Λ b σ₁ μ) β_h| <
        |sensitivityIndex (fun m ↦ hivRh Λ β_h σ₁ m) μ| := by
  have hσμ : σ₁ + μ ≠ 0 := by linarith
  rw [sensitivityIndex_hivRh_beta_h hΛ.ne' hβ.ne' hσμ hμ.ne',
    sensitivityIndex_hivRh_Lambda hΛ.ne' hβ.ne' hσμ hμ.ne',
    sensitivityIndex_hivRh_mu hΛ.ne' hβ.ne' hσμ hμ.ne',
    sensitivityIndex_hivRh_sigma1 hΛ.ne' hβ.ne' hσμ hμ.ne']
  have hσμ_pos : 0 < σ₁ + μ := by linarith
  have hmu_lt : -(σ₁ + 2 * μ) / (σ₁ + μ) < -1 := by
    rw [div_lt_iff₀ hσμ_pos]; linarith
  have hs1_neg : -σ₁ / (σ₁ + μ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hσ₁) hσμ_pos
  have hs1_gt : -1 < -σ₁ / (σ₁ + μ) := by
    rw [lt_div_iff₀ hσμ_pos]; linarith
  have hs1_abs : |-σ₁ / (σ₁ + μ)| < 1 := by
    rw [abs_of_neg hs1_neg]; linarith
  have hmu_abs : 1 < |-(σ₁ + 2 * μ) / (σ₁ + μ)| := by
    rw [abs_of_neg (by linarith)]; linarith
  refine ⟨one_pos, one_pos, by linarith, hs1_neg, ?_, rfl, ?_⟩
  · simpa using hs1_abs
  · simpa using hmu_abs

/-- General Section 5.1 sensitivity-index ranking for `zikvRz`: under positive parameters satisfying
`99 * R_{z_1}^2 < R̄_{z_2}` and `4 * μ < μ_z + δ_z + μ`, `μ_m` strictly attains the
largest-magnitude normalized sensitivity index (`|Γ_{μ_m}| > 9/10`), strictly exceeding `|Γ_μ|`,
`Γ_Λ`, `Γ_{β_m} = Γ_{α_m} = Γ_{Λ_m}`, `|Γ_{δ_z}|`, `Γ_{β_z}`, and `|Γ_{μ_z}|`. -/
theorem sensitivityIndex_zikvRz_ranking_of_mosquito_dominated
    {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 < β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ)
    (hμ_z : 0 < μ_z) (hδ_z : 0 < δ_z) (hΛ_m : 0 < Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hdom : 99 * (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 < zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m)
    (hmuk : 4 * μ < μ_z + δ_z + μ) :
    let gL := sensitivityIndex (fun l ↦ zikvRz l β_m β_z μ μ_z δ_z Λ_m α_m μ_m) Λ
    let gBz := sensitivityIndex (fun b ↦ zikvRz Λ β_m b μ μ_z δ_z Λ_m α_m μ_m) β_z
    let gBm := sensitivityIndex (fun b ↦ zikvRz Λ b β_z μ μ_z δ_z Λ_m α_m μ_m) β_m
    let gAm := sensitivityIndex (fun a ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m a μ_m) α_m
    let gLm := sensitivityIndex (fun lm ↦ zikvRz Λ β_m β_z μ μ_z δ_z lm α_m μ_m) Λ_m
    let gMu := sensitivityIndex (fun m ↦ zikvRz Λ β_m β_z m μ_z δ_z Λ_m α_m μ_m) μ
    let gMz := sensitivityIndex (fun mz ↦ zikvRz Λ β_m β_z μ mz δ_z Λ_m α_m μ_m) μ_z
    let gDz := sensitivityIndex (fun dz ↦ zikvRz Λ β_m β_z μ μ_z dz Λ_m α_m μ_m) δ_z
    let gMm := sensitivityIndex (fun mm ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m mm) μ_m
    gBm = gAm ∧ gBm = gLm ∧
      |gMm| > 9 / 10 ∧
      |gMm| > |gMu| ∧ |gMu| > |gL| ∧ |gL| > |gBm| ∧
      |gL| > |gDz| ∧ |gL| > |gMz| ∧ |gBm| > |gBz| := by
  intro gL gBz gBm gAm gLm gMu gMz gDz gMm
  set r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  set r₂b := zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m
  set r₂ := zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  set rz := zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  set κ := μ_z + δ_z + μ
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; rw [zikvRz1_def]; positivity
  have hr₂b_pos : 0 < r₂b := by dsimp [r₂b]; rw [zikvRz2Bar_def]; positivity
  have hr2 : 0 < r₁ ^ 2 + r₂b := by positivity
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hrz_eq : rz = r₁ + r₂ := zikvRz_def ..
  have hr₂_sq : r₂ ^ 2 = r₁ ^ 2 + r₂b := by
    dsimp [r₂]; rw [zikvRz2_def]; exact Real.sq_sqrt hr2.le
  have hrz_pos : 0 < rz := by linarith
  have h10r₁ : 10 * r₁ < r₂ := by
    have hsq : (10 * r₁) ^ 2 < r₁ ^ 2 + r₂b := by nlinarith only [hdom]
    have hlt := (Real.lt_sqrt (by positivity)).mpr hsq
    simpa only [r₂, zikvRz2_def] using hlt
  have hr₂_sub : r₂b = (r₂ - r₁) * rz := by
    rw [hrz_eq]; linarith only [hr₂_sq]
  have hgL : gL = rz / (2 * r₂) :=
    sensitivityIndex_zikvRz_Lambda hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2
  have hgBz : gBz = r₁ / r₂ :=
    sensitivityIndex_zikvRz_beta_z hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2
  have hgBm : gBm = r₂b / (2 * r₂ * rz) :=
    sensitivityIndex_zikvRz_beta_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2
  have hgAm : gAm = r₂b / (2 * r₂ * rz) :=
    sensitivityIndex_zikvRz_alpha_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2
  have hgLm : gLm = r₂b / (2 * r₂ * rz) :=
    sensitivityIndex_zikvRz_Lambda_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2
  have hgMu : gMu = -((μ_z + δ_z + 2 * μ) / κ) * (rz / (2 * r₂)) :=
    sensitivityIndex_zikvRz_mu hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2
  have hgMz : gMz = -(μ_z / κ) * (rz / (2 * r₂)) :=
    sensitivityIndex_zikvRz_mu_z hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2
  have hgDz : gDz = -(δ_z / κ) * (rz / (2 * r₂)) :=
    sensitivityIndex_zikvRz_delta_z hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2
  have hgMm : gMm = -r₂b / (r₂ * rz) :=
    sensitivityIndex_zikvRz_mu_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2
  have hgMm_eq : gMm = -((r₂ - r₁) / r₂) := by
    rw [hgMm, hr₂_sub]; field_simp [hr₂_pos.ne', hrz_pos.ne']
  have hgBm_eq : gBm = (r₂ - r₁) / (2 * r₂) := by
    rw [hgBm, hr₂_sub]; field_simp [hr₂_pos.ne', hrz_pos.ne']
  have hMm_abs : |gMm| = (r₂ - r₁) / r₂ := by
    rw [hgMm_eq, abs_neg, abs_of_pos (div_pos (by linarith) hr₂_pos)]
  have hMm_gt : 9 / 10 < |gMm| := by
    rw [hMm_abs, lt_div_iff₀ hr₂_pos]; linarith
  have hgL_pos : 0 < gL := by rw [hgL]; positivity
  have hL_abs : |gL| = rz / (2 * r₂) := by rw [abs_of_pos hgL_pos, hgL]
  have hgMu_neg : gMu < 0 := by
    rw [hgMu]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by linarith) hκ_pos))
      (div_pos hrz_pos (by linarith))
  have hMu_abs : |gMu| = ((κ + μ) / κ) * (rz / (2 * r₂)) := by
    rw [abs_of_neg hgMu_neg, hgMu]
    have : μ_z + δ_z + 2 * μ = κ + μ := by dsimp [κ]; ring
    rw [this]; ring
  have hfac_pos : 0 < rz / (2 * r₂) := div_pos hrz_pos (by linarith)
  have hMu_lt : |gMu| < 9 / 10 := by
    rw [hMu_abs]
    have hfac1 : (κ + μ) / κ < 5 / 4 := by rw [div_lt_iff₀ hκ_pos]; linarith
    have hfac2 : rz / (2 * r₂) < 11 / 20 := by
      rw [div_lt_iff₀ (by linarith), hrz_eq]; linarith
    calc ((κ + μ) / κ) * (rz / (2 * r₂))
        < (5 / 4) * (11 / 20) := mul_lt_mul hfac1 hfac2.le hfac_pos (by norm_num)
      _ < 9 / 10 := by norm_num
  have hMu_gt_L : |gL| < |gMu| := by
    rw [hL_abs, hMu_abs]
    have h1 : 1 < (κ + μ) / κ := (one_lt_div hκ_pos).mpr (by linarith)
    simpa only [one_mul] using mul_lt_mul_of_pos_right h1 hfac_pos
  have hgBm_pos : 0 < gBm := by rw [hgBm_eq]; exact div_pos (by linarith) (by linarith)
  have hBm_abs : |gBm| = (r₂ - r₁) / (2 * r₂) := by rw [abs_of_pos hgBm_pos, hgBm_eq]
  have hL_gt_Bm : |gBm| < |gL| := by
    rw [hBm_abs, hL_abs, hrz_eq]
    exact (div_lt_div_iff_of_pos_right (by linarith : 0 < 2 * r₂)).mpr (by linarith)
  have hgDz_neg : gDz < 0 := by
    rw [hgDz]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hδ_z hκ_pos)) hfac_pos
  have hL_gt_Dz : |gDz| < |gL| := by
    rw [abs_of_neg hgDz_neg, hL_abs, hgDz]
    have hlt : δ_z / κ < 1 := (div_lt_one hκ_pos).mpr (by dsimp [κ]; linarith)
    simpa only [neg_mul, neg_neg, one_mul] using mul_lt_mul_of_pos_right hlt hfac_pos
  have hgMz_neg : gMz < 0 := by
    rw [hgMz]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hμ_z hκ_pos)) hfac_pos
  have hL_gt_Mz : |gMz| < |gL| := by
    rw [abs_of_neg hgMz_neg, hL_abs, hgMz]
    have hlt : μ_z / κ < 1 := (div_lt_one hκ_pos).mpr (by dsimp [κ]; linarith)
    simpa only [neg_mul, neg_neg, one_mul] using mul_lt_mul_of_pos_right hlt hfac_pos
  have hgBz_pos : 0 < gBz := by rw [hgBz]; positivity
  have hBm_gt_Bz : |gBz| < |gBm| := by
    rw [abs_of_pos hgBz_pos, hgBz, hBm_abs]
    rw [div_lt_div_iff₀ hr₂_pos (by linarith : 0 < 2 * r₂)]
    have hdiff : (r₂ - r₁) * r₂ - r₁ * (2 * r₂) = (r₂ - 3 * r₁) * r₂ := by ring
    have hpos : 0 < (r₂ - 3 * r₁) * r₂ := mul_pos (by linarith) hr₂_pos
    linarith
  exact ⟨hgBm.trans hgAm.symm, hgBm.trans hgLm.symm, hMm_gt, hMu_lt.trans hMm_gt,
    hMu_gt_L, hL_gt_Bm, hL_gt_Dz, hL_gt_Mz, hBm_gt_Bz⟩

/-- Instantiation of both Section 5.1 sensitivity-index rankings (`hivRh` and `zikvRz`) on the
Colombia and Brazil Section 5 baseline parameters. -/
theorem colombia_brazil_sensitivity_ranking :
    (|sensitivityIndex (fun m ↦ hivRh colLambda colBetaHMin caseSigma1Max m) colMuMin| >
        |sensitivityIndex (fun b ↦ hivRh colLambda b caseSigma1Max colMuMin) colBetaHMin| ∧
      |sensitivityIndex (fun m ↦ zikvRz colLambda colBetaMMin colBetaZMin colMuMin caseMuZMax
          caseDeltaZMax colLambdaM colAlphaMMin m) caseMuMMax| >
        |sensitivityIndex (fun m ↦ zikvRz colLambda colBetaMMin colBetaZMin m caseMuZMax
          caseDeltaZMax colLambdaM colAlphaMMin caseMuMMax) colMuMin|) ∧
    (|sensitivityIndex (fun m ↦ hivRh braLambda braBetaHMin caseSigma1Max m) braMuMin| >
        |sensitivityIndex (fun b ↦ hivRh braLambda b caseSigma1Max braMuMin) braBetaHMin| ∧
      |sensitivityIndex (fun m ↦ zikvRz braLambda braBetaMMin braBetaZMin braMuMin caseMuZMax
          caseDeltaZMax braLambdaM braAlphaMMin m) caseMuMMax| >
        |sensitivityIndex (fun m ↦ zikvRz braLambda braBetaMMin braBetaZMin m caseMuZMax
          caseDeltaZMax braLambdaM braAlphaMMin caseMuMMax) braMuMin|) := by
  have hColHiv := sensitivityIndex_hivRh_ranking (Λ := colLambda) (β_h := colBetaHMin)
    (σ₁ := caseSigma1Max) (μ := colMuMin)
    (by norm_num [colLambda]) (by norm_num [colBetaHMin])
    (by norm_num [caseSigma1Max]) (by norm_num [colMuMin])
  have hColZikv := sensitivityIndex_zikvRz_ranking_of_mosquito_dominated
    (Λ := colLambda) (β_m := colBetaMMin) (β_z := colBetaZMin) (μ := colMuMin)
    (μ_z := caseMuZMax) (δ_z := caseDeltaZMax) (Λ_m := colLambdaM) (α_m := colAlphaMMin)
    (μ_m := caseMuMMax)
    (by norm_num [colLambda]) (by norm_num [colBetaMMin]) (by norm_num [colBetaZMin])
    (by norm_num [colMuMin]) (by norm_num [caseMuZMax]) (by norm_num [caseDeltaZMax])
    (by norm_num [colLambdaM]) (by norm_num [colAlphaMMin]) (by norm_num [caseMuMMax])
    (by rw [zikvRz1_def, zikvRz2Bar_def]
        norm_num [colLambda, colBetaMMin, colBetaZMin, colMuMin, caseMuZMax, caseDeltaZMax,
          colLambdaM, colAlphaMMin, caseMuMMax])
    (by norm_num [colMuMin, caseMuZMax, caseDeltaZMax])
  have hBraHiv := sensitivityIndex_hivRh_ranking (Λ := braLambda) (β_h := braBetaHMin)
    (σ₁ := caseSigma1Max) (μ := braMuMin)
    (by norm_num [braLambda]) (by norm_num [braBetaHMin])
    (by norm_num [caseSigma1Max]) (by norm_num [braMuMin])
  have hBraZikv := sensitivityIndex_zikvRz_ranking_of_mosquito_dominated
    (Λ := braLambda) (β_m := braBetaMMin) (β_z := braBetaZMin) (μ := braMuMin)
    (μ_z := caseMuZMax) (δ_z := caseDeltaZMax) (Λ_m := braLambdaM) (α_m := braAlphaMMin)
    (μ_m := caseMuMMax)
    (by norm_num [braLambda]) (by norm_num [braBetaMMin]) (by norm_num [braBetaZMin])
    (by norm_num [braMuMin]) (by norm_num [caseMuZMax]) (by norm_num [caseDeltaZMax])
    (by norm_num [braLambdaM]) (by norm_num [braAlphaMMin]) (by norm_num [caseMuMMax])
    (by rw [zikvRz1_def, zikvRz2Bar_def]
        norm_num [braLambda, braBetaMMin, braBetaZMin, braMuMin, caseMuZMax, caseDeltaZMax,
          braLambdaM, braAlphaMMin, caseMuMMax])
    (by norm_num [braMuMin, caseMuZMax, caseDeltaZMax])
  exact ⟨⟨hColHiv.2.2.2.2.2.2, hColZikv.2.2.2.1⟩, ⟨hBraHiv.2.2.2.2.2.2, hBraZikv.2.2.2.1⟩⟩

/-! ### 5. Joint Optimal Control & Pontryagin Witnesses for Colombia and Brazil (Section 5.3) -/

/-- Joint optimal control existence and Pontryagin Maximum Principle instantiation on the
Section 5 Colombia initial state `colombiaInitState`, supercritical parameter regime, and
Table `\label{values-parameters4}` cost weights (`T = 300`, `η_max = 1`). -/
theorem colombia_optimalControl_pontryagin_witness :
    ∃ (η_star : ℝ → Fin 3 → ℝ) (X_star p : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl caseTimeHorizon caseCtrlMax caseCtrlMax caseCtrlMax η_star ∧
      IsOCPSolution colLambda colBetaMMax colBetaZMax colBetaHMax caseSigma1Min caseSigma2
        colMuMin caseMuZMin caseMuH caseMuHz caseDeltaZMin caseOmega1Max caseOmega2Max
        caseEpsilon colLambdaM colAlphaMMax caseMuMMin
        caseTimeHorizon colombiaInitState η_star X_star ∧
      (∀ (η : ℝ → Fin 3 → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsAdmissibleControl caseTimeHorizon caseCtrlMax caseCtrlMax caseCtrlMax η →
        IsOCPSolution colLambda colBetaMMax colBetaZMax colBetaHMax caseSigma1Min caseSigma2
          colMuMin caseMuZMin caseMuH caseMuHz caseDeltaZMin caseOmega1Max caseOmega2Max
          caseEpsilon colLambdaM colAlphaMMax caseMuMMin
          caseTimeHorizon colombiaInitState η X →
        ocpCost caseStateWeight caseStateWeight caseStateWeight caseStateWeight caseStateWeight
          caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3 caseTimeHorizon X_star η_star ≤
          ocpCost caseStateWeight caseStateWeight caseStateWeight caseStateWeight caseStateWeight
            caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3 caseTimeHorizon X η) ∧
      AbsolutelyContinuousOnInterval p 0 caseTimeHorizon ∧
      p caseTimeHorizon = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 caseTimeHorizon),
        HasDerivAt p
          (ocpAdjointRHS colBetaMMax colBetaZMax colBetaHMax caseSigma1Min caseSigma2
            colMuMin caseMuZMin caseMuH caseMuHz caseDeltaZMin caseOmega1Max caseOmega2Max
            caseEpsilon colAlphaMMax caseMuMMin
            caseStateWeight caseStateWeight caseStateWeight caseStateWeight caseStateWeight
            (X_star t) (p t) (η_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 caseTimeHorizon),
        η_star t = ocpControlFormula colBetaMMax colBetaZMax colBetaHMax caseSigma1Min caseSigma2
          caseOmega1Max caseOmega2Max colAlphaMMax
          caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3
          caseCtrlMax caseCtrlMax caseCtrlMax (X_star t) (p t) ∧
        IsMinOn
          (ocpHamiltonian colLambda colBetaMMax colBetaZMax colBetaHMax caseSigma1Min caseSigma2
            colMuMin caseMuZMin caseMuH caseMuHz caseDeltaZMin caseOmega1Max caseOmega2Max
            caseEpsilon colLambdaM colAlphaMMax caseMuMMin
            caseStateWeight caseStateWeight caseStateWeight caseStateWeight caseStateWeight
            caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3 (X_star t) (p t))
          (ocpControlSet caseCtrlMax caseCtrlMax caseCtrlMax) (η_star t)) := by
  have hX₀ : colombiaInitState ∈ coinfOmega colLambda colMuMin colLambdaM caseMuMMin :=
    colombia_supercritical_joint_stability.1
  obtain ⟨η_star, X_star, p, hη, hX, hopt, hp_ac, hp_T, -, hp_deriv, hp_min⟩ :=
    exists_optimalControl_pontryagin
      (Λ := colLambda) (β_m := colBetaMMax) (β_z := colBetaZMax) (β_h := colBetaHMax)
      (σ₁ := caseSigma1Min) (σ₂ := caseSigma2) (μ := colMuMin) (μ_z := caseMuZMin)
      (μ_h := caseMuH) (μ_hz := caseMuHz) (δ_z := caseDeltaZMin) (ω₁ := caseOmega1Max)
      (ω₂ := caseOmega2Max) (ε := caseEpsilon) (Λ_m := colLambdaM) (α_m := colAlphaMMax)
      (μ_m := caseMuMMin)
      (c₁ := caseStateWeight) (c₂ := caseStateWeight) (c₃ := caseStateWeight)
      (c₄ := caseStateWeight) (c₅ := caseStateWeight)
      (d₁ := caseCtrlWeight1) (d₂ := caseCtrlWeight2) (d₃ := caseCtrlWeight3)
      (T := caseTimeHorizon)
      (η₁_max := caseCtrlMax) (η₂_max := caseCtrlMax) (η₃_max := caseCtrlMax)
      (by norm_num [caseTimeHorizon])
      (by norm_num [colLambda]) (by norm_num [colBetaMMax]) (by norm_num [colBetaZMax])
      (by norm_num [colBetaHMax]) (by norm_num [caseSigma1Min]) (by norm_num [caseSigma2])
      (by norm_num [colMuMin]) (by norm_num [caseMuZMin]) (by norm_num [caseMuH])
      (by norm_num [caseMuHz]) (by norm_num [caseDeltaZMin]) (by norm_num [caseOmega1Max])
      (by norm_num [caseOmega2Max]) (by norm_num [caseEpsilon]) (by norm_num [colLambdaM])
      (by norm_num [colAlphaMMax]) (by norm_num [caseMuMMin])
      (by norm_num [caseStateWeight]) (by norm_num [caseStateWeight])
      (by norm_num [caseStateWeight]) (by norm_num [caseStateWeight])
      (by norm_num [caseStateWeight]) (by norm_num [caseCtrlWeight1])
      (by norm_num [caseCtrlWeight2]) (by norm_num [caseCtrlWeight3])
      ⟨by norm_num [caseCtrlMax], by norm_num [caseCtrlMax]⟩
      ⟨by norm_num [caseCtrlMax], by norm_num [caseCtrlMax]⟩
      ⟨by norm_num [caseCtrlMax], by norm_num [caseCtrlMax]⟩ hX₀
  exact ⟨η_star, X_star, p, hη, hX, hopt, hp_ac, hp_T, hp_deriv, hp_min⟩

/-- Joint optimal control existence and Pontryagin Maximum Principle instantiation on the
Section 5 Brazil initial state `brazilInitState`, supercritical parameter regime, and
Table `\label{values-parameters4}` cost weights (`T = 300`, `η_max = 1`). -/
theorem brazil_optimalControl_pontryagin_witness :
    ∃ (η_star : ℝ → Fin 3 → ℝ) (X_star p : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl caseTimeHorizon caseCtrlMax caseCtrlMax caseCtrlMax η_star ∧
      IsOCPSolution braLambda braBetaMMax braBetaZMax braBetaHMax caseSigma1Min caseSigma2
        braMuMin caseMuZMin caseMuH caseMuHz caseDeltaZMin caseOmega1Max caseOmega2Max
        caseEpsilon braLambdaM braAlphaMMax caseMuMMin
        caseTimeHorizon brazilInitState η_star X_star ∧
      (∀ (η : ℝ → Fin 3 → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsAdmissibleControl caseTimeHorizon caseCtrlMax caseCtrlMax caseCtrlMax η →
        IsOCPSolution braLambda braBetaMMax braBetaZMax braBetaHMax caseSigma1Min caseSigma2
          braMuMin caseMuZMin caseMuH caseMuHz caseDeltaZMin caseOmega1Max caseOmega2Max
          caseEpsilon braLambdaM braAlphaMMax caseMuMMin
          caseTimeHorizon brazilInitState η X →
        ocpCost caseStateWeight caseStateWeight caseStateWeight caseStateWeight caseStateWeight
          caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3 caseTimeHorizon X_star η_star ≤
          ocpCost caseStateWeight caseStateWeight caseStateWeight caseStateWeight caseStateWeight
            caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3 caseTimeHorizon X η) ∧
      AbsolutelyContinuousOnInterval p 0 caseTimeHorizon ∧
      p caseTimeHorizon = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 caseTimeHorizon),
        HasDerivAt p
          (ocpAdjointRHS braBetaMMax braBetaZMax braBetaHMax caseSigma1Min caseSigma2
            braMuMin caseMuZMin caseMuH caseMuHz caseDeltaZMin caseOmega1Max caseOmega2Max
            caseEpsilon braAlphaMMax caseMuMMin
            caseStateWeight caseStateWeight caseStateWeight caseStateWeight caseStateWeight
            (X_star t) (p t) (η_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 caseTimeHorizon),
        η_star t = ocpControlFormula braBetaMMax braBetaZMax braBetaHMax caseSigma1Min caseSigma2
          caseOmega1Max caseOmega2Max braAlphaMMax
          caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3
          caseCtrlMax caseCtrlMax caseCtrlMax (X_star t) (p t) ∧
        IsMinOn
          (ocpHamiltonian braLambda braBetaMMax braBetaZMax braBetaHMax caseSigma1Min caseSigma2
            braMuMin caseMuZMin caseMuH caseMuHz caseDeltaZMin caseOmega1Max caseOmega2Max
            caseEpsilon braLambdaM braAlphaMMax caseMuMMin
            caseStateWeight caseStateWeight caseStateWeight caseStateWeight caseStateWeight
            caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3 (X_star t) (p t))
          (ocpControlSet caseCtrlMax caseCtrlMax caseCtrlMax) (η_star t)) := by
  have hX₀ : brazilInitState ∈ coinfOmega braLambda braMuMin braLambdaM caseMuMMin :=
    brazil_supercritical_joint_stability.1
  obtain ⟨η_star, X_star, p, hη, hX, hopt, hp_ac, hp_T, -, hp_deriv, hp_min⟩ :=
    exists_optimalControl_pontryagin
      (Λ := braLambda) (β_m := braBetaMMax) (β_z := braBetaZMax) (β_h := braBetaHMax)
      (σ₁ := caseSigma1Min) (σ₂ := caseSigma2) (μ := braMuMin) (μ_z := caseMuZMin)
      (μ_h := caseMuH) (μ_hz := caseMuHz) (δ_z := caseDeltaZMin) (ω₁ := caseOmega1Max)
      (ω₂ := caseOmega2Max) (ε := caseEpsilon) (Λ_m := braLambdaM) (α_m := braAlphaMMax)
      (μ_m := caseMuMMin)
      (c₁ := caseStateWeight) (c₂ := caseStateWeight) (c₃ := caseStateWeight)
      (c₄ := caseStateWeight) (c₅ := caseStateWeight)
      (d₁ := caseCtrlWeight1) (d₂ := caseCtrlWeight2) (d₃ := caseCtrlWeight3)
      (T := caseTimeHorizon)
      (η₁_max := caseCtrlMax) (η₂_max := caseCtrlMax) (η₃_max := caseCtrlMax)
      (by norm_num [caseTimeHorizon])
      (by norm_num [braLambda]) (by norm_num [braBetaMMax]) (by norm_num [braBetaZMax])
      (by norm_num [braBetaHMax]) (by norm_num [caseSigma1Min]) (by norm_num [caseSigma2])
      (by norm_num [braMuMin]) (by norm_num [caseMuZMin]) (by norm_num [caseMuH])
      (by norm_num [caseMuHz]) (by norm_num [caseDeltaZMin]) (by norm_num [caseOmega1Max])
      (by norm_num [caseOmega2Max]) (by norm_num [caseEpsilon]) (by norm_num [braLambdaM])
      (by norm_num [braAlphaMMax]) (by norm_num [caseMuMMin])
      (by norm_num [caseStateWeight]) (by norm_num [caseStateWeight])
      (by norm_num [caseStateWeight]) (by norm_num [caseStateWeight])
      (by norm_num [caseStateWeight]) (by norm_num [caseCtrlWeight1])
      (by norm_num [caseCtrlWeight2]) (by norm_num [caseCtrlWeight3])
      ⟨by norm_num [caseCtrlMax], by norm_num [caseCtrlMax]⟩
      ⟨by norm_num [caseCtrlMax], by norm_num [caseCtrlMax]⟩
      ⟨by norm_num [caseCtrlMax], by norm_num [caseCtrlMax]⟩ hX₀
  exact ⟨η_star, X_star, p, hη, hX, hopt, hp_ac, hp_T, hp_deriv, hp_min⟩

/-! ### 6. Table 1–2 Box Bounds & Printed Section 5 Discrepancies -/

private lemma hivRh_box_bounds (Λ β_h_lo β_h β_h_hi σ₁_lo σ₁ σ₁_hi μ_lo μ μ_hi : ℝ)
    (hΛ : 0 ≤ Λ) (hβ_lo : 0 ≤ β_h_lo) (hβ : β_h ∈ Icc β_h_lo β_h_hi)
    (hσ_lo : 0 ≤ σ₁_lo) (hσ : σ₁ ∈ Icc σ₁_lo σ₁_hi)
    (hμ_lo : 0 < μ_lo) (hμ : μ ∈ Icc μ_lo μ_hi) :
    hivRh Λ β_h_lo σ₁_hi μ_hi ≤ hivRh Λ β_h σ₁ μ ∧
      hivRh Λ β_h σ₁ μ ≤ hivRh Λ β_h_hi σ₁_lo μ_lo := by
  have hβ_nn : 0 ≤ β_h := hβ_lo.trans hβ.1
  have hβ_hi : 0 ≤ β_h_hi := hβ_nn.trans hβ.2
  have hσ_nn : 0 ≤ σ₁ := hσ_lo.trans hσ.1
  have hσ_hi : 0 ≤ σ₁_hi := hσ_nn.trans hσ.2
  have hμ_pos : 0 < μ := hμ_lo.trans_le hμ.1
  have hμ_hi : 0 < μ_hi := hμ_pos.trans_le hμ.2
  rw [hivRh_def, hivRh_def, hivRh_def]
  exact ⟨by gcongr <;> first | exact hβ.1 | exact hσ.2 | exact hμ.2,
    by gcongr <;> first | exact hβ.2 | exact hσ.1 | exact hμ.1⟩

private lemma zikvRz_box_bounds
    (Λ Λ_m β_m_lo β_m β_m_hi β_z_lo β_z β_z_hi μ_lo μ μ_hi
      μ_z_lo μ_z μ_z_hi δ_z_lo δ_z δ_z_hi α_m_lo α_m α_m_hi μ_m_lo μ_m μ_m_hi : ℝ)
    (hΛ : 0 ≤ Λ) (hΛ_m : 0 ≤ Λ_m)
    (hβm_lo : 0 ≤ β_m_lo) (hβm : β_m ∈ Icc β_m_lo β_m_hi)
    (hβz_lo : 0 ≤ β_z_lo) (hβz : β_z ∈ Icc β_z_lo β_z_hi)
    (hμ_lo : 0 < μ_lo) (hμ : μ ∈ Icc μ_lo μ_hi)
    (hμz_lo : 0 ≤ μ_z_lo) (hμz : μ_z ∈ Icc μ_z_lo μ_z_hi)
    (hδz_lo : 0 < δ_z_lo) (hδz : δ_z ∈ Icc δ_z_lo δ_z_hi)
    (hαm_lo : 0 ≤ α_m_lo) (hαm : α_m ∈ Icc α_m_lo α_m_hi)
    (hμm_lo : 0 < μ_m_lo) (hμm : μ_m ∈ Icc μ_m_lo μ_m_hi) :
    zikvRz Λ β_m_lo β_z_lo μ_hi μ_z_hi δ_z_hi Λ_m α_m_lo μ_m_hi ≤
        zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ≤
        zikvRz Λ β_m_hi β_z_hi μ_lo μ_z_lo δ_z_lo Λ_m α_m_hi μ_m_lo := by
  have hβm_nn : 0 ≤ β_m := hβm_lo.trans hβm.1
  have hβm_hi : 0 ≤ β_m_hi := hβm_nn.trans hβm.2
  have hβz_nn : 0 ≤ β_z := hβz_lo.trans hβz.1
  have hβz_hi : 0 ≤ β_z_hi := hβz_nn.trans hβz.2
  have hμ_pos : 0 < μ := hμ_lo.trans_le hμ.1
  have hμ_hi : 0 < μ_hi := hμ_pos.trans_le hμ.2
  have hμz_nn : 0 ≤ μ_z := hμz_lo.trans hμz.1
  have hμz_hi : 0 ≤ μ_z_hi := hμz_nn.trans hμz.2
  have hδz_pos : 0 < δ_z := hδz_lo.trans_le hδz.1
  have hδz_hi : 0 < δ_z_hi := hδz_pos.trans_le hδz.2
  have hαm_nn : 0 ≤ α_m := hαm_lo.trans hαm.1
  have hαm_hi : 0 ≤ α_m_hi := hαm_nn.trans hαm.2
  have hμm_pos : 0 < μ_m := hμm_lo.trans_le hμm.1
  have hμm_hi : 0 < μ_m_hi := hμm_pos.trans_le hμm.2
  have hr1_lo : zikvRz1 Λ β_z_lo μ_hi μ_z_hi δ_z_hi ≤ zikvRz1 Λ β_z μ μ_z δ_z := by
    rw [zikvRz1_def, zikvRz1_def]
    gcongr <;> first | exact hβz.1 | exact hμ.2 | exact hμz.2 | exact hδz.2
  have hr1_hi : zikvRz1 Λ β_z μ μ_z δ_z ≤ zikvRz1 Λ β_z_hi μ_lo μ_z_lo δ_z_lo := by
    rw [zikvRz1_def, zikvRz1_def]
    gcongr <;> first | exact hβz.2 | exact hμ.1 | exact hμz.1 | exact hδz.1
  have hr2b_lo : zikvRz2Bar Λ β_m_lo μ_hi μ_z_hi δ_z_hi Λ_m α_m_lo μ_m_hi ≤
      zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2Bar_def, zikvRz2Bar_def]
    gcongr <;>
      first | exact hβm.1 | exact hαm.1 | exact hμ.2 | exact hμm.2 |
        exact hμz.2 | exact hδz.2
  have hr2b_hi : zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m ≤
      zikvRz2Bar Λ β_m_hi μ_lo μ_z_lo δ_z_lo Λ_m α_m_hi μ_m_lo := by
    rw [zikvRz2Bar_def, zikvRz2Bar_def]
    gcongr <;>
      first | exact hβm.2 | exact hαm.2 | exact hμ.1 | exact hμm.1 |
        exact hμz.1 | exact hδz.1
  have hr1_lo_nn : 0 ≤ zikvRz1 Λ β_z_lo μ_hi μ_z_hi δ_z_hi := by
    rw [zikvRz1_def]; positivity
  have hr1_nn : 0 ≤ zikvRz1 Λ β_z μ μ_z δ_z := by rw [zikvRz1_def]; positivity
  have hr2_lo : zikvRz2 Λ β_m_lo β_z_lo μ_hi μ_z_hi δ_z_hi Λ_m α_m_lo μ_m_hi ≤
      zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def, zikvRz2_def]
    exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hr1_lo_nn hr1_lo 2) hr2b_lo)
  have hr2_hi : zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ≤
      zikvRz2 Λ β_m_hi β_z_hi μ_lo μ_z_lo δ_z_lo Λ_m α_m_hi μ_m_lo := by
    rw [zikvRz2_def, zikvRz2_def]
    exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hr1_nn hr1_hi 2) hr2b_hi)
  rw [zikvRz_def, zikvRz_def, zikvRz_def]
  exact ⟨add_le_add hr1_lo hr2_lo, add_le_add hr1_hi hr2_hi⟩

private lemma zikvRz_sensitivity_bounds
    (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m B L : ℝ)
    (hΛ : 0 < Λ) (hβ_m : 0 < β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ)
    (hμ_z : 0 < μ_z) (hδ_z : 0 < δ_z) (hΛ_m : 0 < Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hB : 0 < B)
    (hratio : β_z ^ 2 * Λ * μ_m ^ 2 /
        (4 * μ * (μ_z + δ_z + μ) * β_m * α_m * Λ_m) < B ^ 2)
    (hmuz : L < μ_z / (2 * (μ_z + δ_z + μ))) :
    |sensitivityIndex (fun b ↦ zikvRz Λ β_m b μ μ_z δ_z Λ_m α_m μ_m) β_z| < B ∧
      sensitivityIndex (fun mz ↦ zikvRz Λ β_m β_z μ mz δ_z Λ_m α_m μ_m) μ_z < -L ∧
      sensitivityIndex (fun mm ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m mm) μ_m < -(1 - B) := by
  set r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  set r₂b := zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m
  set r₂ := zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  set rz := zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  set κ := μ_z + δ_z + μ
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; rw [zikvRz1_def]; positivity
  have hr₂b_pos : 0 < r₂b := by dsimp [r₂b]; rw [zikvRz2Bar_def]; positivity
  have hr2 : 0 < r₁ ^ 2 + r₂b := by positivity
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; rw [zikvRz2_def]; exact Real.sqrt_pos.mpr hr2
  have hrz_eq : rz = r₁ + r₂ := zikvRz_def ..
  have hr₂_sq : r₂ ^ 2 = r₁ ^ 2 + r₂b := by
    dsimp [r₂]; rw [zikvRz2_def]; exact Real.sq_sqrt hr2.le
  have hrz_pos : 0 < rz := by linarith
  have hgBz : sensitivityIndex (fun b ↦ zikvRz Λ β_m b μ μ_z δ_z Λ_m α_m μ_m) β_z = r₁ / r₂ :=
    sensitivityIndex_zikvRz_beta_z hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2
  have hgMz : sensitivityIndex (fun mz ↦ zikvRz Λ β_m β_z μ mz δ_z Λ_m α_m μ_m) μ_z =
      -(μ_z / κ) * (rz / (2 * r₂)) :=
    sensitivityIndex_zikvRz_mu_z hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hr2
  have hgMm : sensitivityIndex (fun mm ↦ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m mm) μ_m =
      -r₂b / (r₂ * rz) :=
    sensitivityIndex_zikvRz_mu_m hΛ.le hβ_z.le hμ hμ_z.le hδ_z.le hμ_m hr2
  have hratio_eq : r₁ ^ 2 / r₂b =
      β_z ^ 2 * Λ * μ_m ^ 2 / (4 * μ * κ * β_m * α_m * Λ_m) := by
    dsimp [r₁, r₂b, κ]
    rw [zikvRz1_def, zikvRz2Bar_def]
    field_simp [hμ.ne', hκ_pos.ne', hμ_m.ne', hβ_m.ne', hα_m.ne', hΛ_m.ne', hΛ.ne']
    ring
  have hr₁_sq_lt : r₁ ^ 2 < B ^ 2 * r₂b := by
    rw [← div_lt_iff₀ hr₂b_pos, hratio_eq]; exact hratio
  have hsq_lt : r₁ ^ 2 < (B * r₂) ^ 2 := by nlinarith
  have hr₁_lt : r₁ < B * r₂ := lt_of_pow_lt_pow_left₀ 2 (mul_pos hB hr₂_pos).le hsq_lt
  have hr_div_lt : r₁ / r₂ < B := (div_lt_iff₀ hr₂_pos).mpr hr₁_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [hgBz, abs_of_pos (div_pos hr₁_pos hr₂_pos)]; exact hr_div_lt
  · rw [hgMz]
    have hgt_half : 1 / 2 < rz / (2 * r₂) := by
      rw [div_lt_div_iff₀ zero_lt_two (by positivity : 0 < 2 * r₂), hrz_eq]; linarith
    have hneg_lt : -(μ_z / κ) * (rz / (2 * r₂)) < -(μ_z / κ) * (1 / 2) :=
      mul_lt_mul_of_neg_left hgt_half (neg_lt_zero.mpr (div_pos hμ_z hκ_pos))
    have heq_half : -(μ_z / κ) * (1 / 2) = -(μ_z / (2 * κ)) := by
      field_simp [hκ_pos.ne']
    linarith
  · rw [hgMm]
    have hr₂_sub : r₂b = (r₂ - r₁) * rz := by rw [hrz_eq]; linarith only [hr₂_sq]
    have hrewrite : -r₂b / (r₂ * rz) = -(1 - r₁ / r₂) := by
      rw [hr₂_sub]; field_simp [hr₂_pos.ne', hrz_pos.ne']
    rw [hrewrite]; linarith

/-- Universal Table 1–2 parameter-box bounds for Colombia (`Template3.tex:953-984`): across the
entire Cartesian product of Table 1 and Table 2 intervals, `hivRh ∈ (0.495, 2.862)`,
`zikvRz ∈ (0.245, 3.067)`, `|Γ_{β_z}^{R_z}| < 0.036`, `Γ_{μ_z}^{R_z} < -2e-4`, and
`Γ_{μ_m}^{R_z} < -0.964` — refuting the printed values `0.4719`, `3.2308`, `0.2306`, `3.2338`
(`Template3.tex:1048, 1050, 1066, 1082`, `Figures/R0Col.pdf`) and `Figures/Index.pdf` bars
(`0.04`, `-8e-7`, `-0.91`). -/
theorem colombia_printed_threshold_discrepancies
    {δ_z σ₁ μ_m μ_z β_m β_z β_h α_m μ : ℝ}
    (hδz : δ_z ∈ Icc caseDeltaZMin caseDeltaZMax)
    (hσ₁ : σ₁ ∈ Icc caseSigma1Min caseSigma1Max)
    (hμm : μ_m ∈ Icc caseMuMMin caseMuMMax)
    (hμz : μ_z ∈ Icc caseMuZMin caseMuZMax)
    (hβm : β_m ∈ Icc colBetaMMin colBetaMMax)
    (hβz : β_z ∈ Icc colBetaZMin colBetaZMax)
    (hβh : β_h ∈ Icc colBetaHMin colBetaHMax)
    (hαm : α_m ∈ Icc colAlphaMMin colAlphaMMax)
    (hμ : μ ∈ Icc colMuMin colMuMax) :
    (4719 : ℝ) / 10000 < hivRh colLambda β_h σ₁ μ ∧
      hivRh colLambda β_h σ₁ μ < 32308 / 10000 ∧
      hivRh colLambda β_h σ₁ μ < 2862 / 1000 ∧
      (2306 : ℝ) / 10000 < zikvRz colLambda β_m β_z μ μ_z δ_z colLambdaM α_m μ_m ∧
      zikvRz colLambda β_m β_z μ μ_z δ_z colLambdaM α_m μ_m < 32338 / 10000 ∧
      zikvRz colLambda β_m β_z μ μ_z δ_z colLambdaM α_m μ_m < 3067 / 1000 ∧
      |sensitivityIndex (fun b ↦ zikvRz colLambda β_m b μ μ_z δ_z colLambdaM α_m μ_m) β_z| <
        4 / 100 ∧
      sensitivityIndex (fun mz ↦ zikvRz colLambda β_m β_z μ mz δ_z colLambdaM α_m μ_m) μ_z <
        -8 / 10 ^ 7 ∧
      sensitivityIndex (fun mm ↦ zikvRz colLambda β_m β_z μ μ_z δ_z colLambdaM α_m mm) μ_m <
        -91 / 100 := by
  obtain ⟨hRh_lo, hRh_hi⟩ := hivRh_box_bounds colLambda colBetaHMin β_h colBetaHMax
    caseSigma1Min σ₁ caseSigma1Max colMuMin μ colMuMax (by norm_num [colLambda])
    (by norm_num [colBetaHMin]) hβh (by norm_num [caseSigma1Min]) hσ₁
    (by norm_num [colMuMin]) hμ
  have hRh_min : (4719 : ℝ) / 10000 < hivRh colLambda colBetaHMin caseSigma1Max colMuMax := by
    rw [hivRh_def]; norm_num [colLambda, colBetaHMin, caseSigma1Max, colMuMax]
  have hRh_max : hivRh colLambda colBetaHMax caseSigma1Min colMuMin < 2862 / 1000 := by
    rw [hivRh_def]; norm_num [colLambda, colBetaHMax, caseSigma1Min, colMuMin]
  obtain ⟨hRz_lo, hRz_hi⟩ := zikvRz_box_bounds colLambda colLambdaM
    colBetaMMin β_m colBetaMMax colBetaZMin β_z colBetaZMax colMuMin μ colMuMax
    caseMuZMin μ_z caseMuZMax caseDeltaZMin δ_z caseDeltaZMax
    colAlphaMMin α_m colAlphaMMax caseMuMMin μ_m caseMuMMax
    (by norm_num [colLambda]) (by norm_num [colLambdaM])
    (by norm_num [colBetaMMin]) hβm (by norm_num [colBetaZMin]) hβz
    (by norm_num [colMuMin]) hμ (by norm_num [caseMuZMin]) hμz (by norm_num [caseDeltaZMin]) hδz
    (by norm_num [colAlphaMMin]) hαm (by norm_num [caseMuMMin]) hμm
  have hRz_min : (2306 : ℝ) / 10000 <
      zikvRz colLambda colBetaMMin colBetaZMin colMuMax caseMuZMax caseDeltaZMax
        colLambdaM colAlphaMMin caseMuMMax := by
    refine lt_zikvRz_of_bound ?_ ?_
    · rw [zikvRz1_def]
      norm_num [colLambda, colBetaZMin, colMuMax, caseMuZMax, caseDeltaZMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMin, colBetaZMin, colMuMax, caseMuZMax, caseDeltaZMax,
        colLambdaM, colAlphaMMin, caseMuMMax]
  have hRz_max : zikvRz colLambda colBetaMMax colBetaZMax colMuMin caseMuZMin caseDeltaZMin
      colLambdaM colAlphaMMax caseMuMMin < 3067 / 1000 := by
    refine zikvRz_lt_of_bound ?_ ?_ ?_
    · rw [zikvRz1_def]
      norm_num [colLambda, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMax, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin,
        colLambdaM, colAlphaMMax, caseMuMMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [colLambda, colBetaMMax, colBetaZMax, colMuMin, caseMuZMin, caseDeltaZMin,
        colLambdaM, colAlphaMMax, caseMuMMin]
  have hβm_pos : 0 < β_m := lt_of_lt_of_le (by norm_num [colBetaMMin]) hβm.1
  have hβz_pos : 0 < β_z := lt_of_lt_of_le (by norm_num [colBetaZMin]) hβz.1
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num [colMuMin]) hμ.1
  have hμz_pos : 0 < μ_z := lt_of_lt_of_le (by norm_num [caseMuZMin]) hμz.1
  have hδz_pos : 0 < δ_z := lt_of_lt_of_le (by norm_num [caseDeltaZMin]) hδz.1
  have hαm_pos : 0 < α_m := lt_of_lt_of_le (by norm_num [colAlphaMMin]) hαm.1
  have hμm_pos : 0 < μ_m := lt_of_lt_of_le (by norm_num [caseMuMMin]) hμm.1
  have hL : (0 : ℝ) < colLambda := by norm_num [colLambda]
  have hLm : (0 : ℝ) < colLambdaM := by norm_num [colLambdaM]
  have hβz_max_pos : (0 : ℝ) < colBetaZMax := by norm_num [colBetaZMax]
  have hμm_max_pos : (0 : ℝ) < caseMuMMax := by norm_num [caseMuMMax]
  have hμ_min_pos : (0 : ℝ) < colMuMin := by norm_num [colMuMin]
  have hμz_min_pos : (0 : ℝ) < caseMuZMin := by norm_num [caseMuZMin]
  have hδz_min_pos : (0 : ℝ) < caseDeltaZMin := by norm_num [caseDeltaZMin]
  have hβm_min_pos : (0 : ℝ) < colBetaMMin := by norm_num [colBetaMMin]
  have hαm_min_pos : (0 : ℝ) < colAlphaMMin := by norm_num [colAlphaMMin]
  have hratio_le : β_z ^ 2 * colLambda * μ_m ^ 2 /
      (4 * μ * (μ_z + δ_z + μ) * β_m * α_m * colLambdaM) ≤
      colBetaZMax ^ 2 * colLambda * caseMuMMax ^ 2 /
        (4 * colMuMin * (caseMuZMin + caseDeltaZMin + colMuMin) *
          colBetaMMin * colAlphaMMin * colLambdaM) := by
    gcongr <;>
      first | exact hβz.2 | exact hμm.2 | exact hμ.1 | exact hμz.1 | exact hδz.1 |
        exact hβm.1 | exact hαm.1
  have hratio_lt : colBetaZMax ^ 2 * colLambda * caseMuMMax ^ 2 /
      (4 * colMuMin * (caseMuZMin + caseDeltaZMin + colMuMin) *
        colBetaMMin * colAlphaMMin * colLambdaM) < ((36 : ℝ) / 1000) ^ 2 := by
    norm_num [colBetaZMax, colLambda, caseMuMMax, colMuMin, caseMuZMin, caseDeltaZMin,
      colBetaMMin, colAlphaMMin, colLambdaM]
  have hμz_max_pos : (0 : ℝ) < caseMuZMax := by norm_num [caseMuZMax]
  have hδz_max_pos : (0 : ℝ) < caseDeltaZMax := by norm_num [caseDeltaZMax]
  have hμ_max_pos : (0 : ℝ) < colMuMax := by norm_num [colMuMax]
  have hκ_le_max : μ_z + δ_z + μ ≤ caseMuZMax + caseDeltaZMax + colMuMax :=
    add_le_add (add_le_add hμz.2 hδz.2) hμ.2
  have hmuz_ge : caseMuZMin / (2 * (caseMuZMax + caseDeltaZMax + colMuMax)) ≤
      μ_z / (2 * (μ_z + δ_z + μ)) := by
    gcongr; exact hμz.1
  have hmuz_gt : (2 : ℝ) / 10000 <
      caseMuZMin / (2 * (caseMuZMax + caseDeltaZMax + colMuMax)) := by
    norm_num [caseMuZMin, caseMuZMax, caseDeltaZMax, colMuMax]
  obtain ⟨hgbz, hgmuz, hgmm⟩ := zikvRz_sensitivity_bounds
    colLambda β_m β_z μ μ_z δ_z colLambdaM α_m μ_m ((36 : ℝ) / 1000) ((2 : ℝ) / 10000)
    hL hβm_pos hβz_pos hμ_pos hμz_pos hδz_pos hLm hαm_pos hμm_pos (by norm_num)
    (hratio_le.trans_lt hratio_lt) (hmuz_gt.trans_le hmuz_ge)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- Universal Table 1–2 parameter-box bounds for Brazil (`Template3.tex:953-984`): across the
entire Cartesian product of Table 1 and Table 2 intervals, `hivRh ∈ (0.480, 2.933)`,
`zikvRz ∈ (0.312, 3.097)`, `|Γ_{β_z}^{R_z}| < 0.036`, `Γ_{μ_z}^{R_z} < -2e-4`, and
`Γ_{μ_m}^{R_z} < -0.964` — refuting the printed values `0.4719`, `3.2308`, `0.2977`, `3.2326`
(`Template3.tex:1048, 1050, 1066, 1082`, `Figures/R0Bra.pdf`) and `Figures/Index.pdf` bars. -/
theorem brazil_printed_threshold_discrepancies
    {δ_z σ₁ μ_m μ_z β_m β_z β_h α_m μ : ℝ}
    (hδz : δ_z ∈ Icc caseDeltaZMin caseDeltaZMax)
    (hσ₁ : σ₁ ∈ Icc caseSigma1Min caseSigma1Max)
    (hμm : μ_m ∈ Icc caseMuMMin caseMuMMax)
    (hμz : μ_z ∈ Icc caseMuZMin caseMuZMax)
    (hβm : β_m ∈ Icc braBetaMMin braBetaMMax)
    (hβz : β_z ∈ Icc braBetaZMin braBetaZMax)
    (hβh : β_h ∈ Icc braBetaHMin braBetaHMax)
    (hαm : α_m ∈ Icc braAlphaMMin braAlphaMMax)
    (hμ : μ ∈ Icc braMuMin braMuMax) :
    (4719 : ℝ) / 10000 < hivRh braLambda β_h σ₁ μ ∧
      hivRh braLambda β_h σ₁ μ < 32308 / 10000 ∧
      hivRh braLambda β_h σ₁ μ < 2933 / 1000 ∧
      (2977 : ℝ) / 10000 < zikvRz braLambda β_m β_z μ μ_z δ_z braLambdaM α_m μ_m ∧
      zikvRz braLambda β_m β_z μ μ_z δ_z braLambdaM α_m μ_m < 32326 / 10000 ∧
      zikvRz braLambda β_m β_z μ μ_z δ_z braLambdaM α_m μ_m < 3097 / 1000 ∧
      |sensitivityIndex (fun b ↦ zikvRz braLambda β_m b μ μ_z δ_z braLambdaM α_m μ_m) β_z| <
        4 / 100 ∧
      sensitivityIndex (fun mz ↦ zikvRz braLambda β_m β_z μ mz δ_z braLambdaM α_m μ_m) μ_z <
        -8 / 10 ^ 7 ∧
      sensitivityIndex (fun mm ↦ zikvRz braLambda β_m β_z μ μ_z δ_z braLambdaM α_m mm) μ_m <
        -91 / 100 := by
  obtain ⟨hRh_lo, hRh_hi⟩ := hivRh_box_bounds braLambda braBetaHMin β_h braBetaHMax
    caseSigma1Min σ₁ caseSigma1Max braMuMin μ braMuMax (by norm_num [braLambda])
    (by norm_num [braBetaHMin]) hβh (by norm_num [caseSigma1Min]) hσ₁
    (by norm_num [braMuMin]) hμ
  have hRh_min : (4719 : ℝ) / 10000 < hivRh braLambda braBetaHMin caseSigma1Max braMuMax := by
    rw [hivRh_def]; norm_num [braLambda, braBetaHMin, caseSigma1Max, braMuMax]
  have hRh_max : hivRh braLambda braBetaHMax caseSigma1Min braMuMin < 2933 / 1000 := by
    rw [hivRh_def]; norm_num [braLambda, braBetaHMax, caseSigma1Min, braMuMin]
  obtain ⟨hRz_lo, hRz_hi⟩ := zikvRz_box_bounds braLambda braLambdaM
    braBetaMMin β_m braBetaMMax braBetaZMin β_z braBetaZMax braMuMin μ braMuMax
    caseMuZMin μ_z caseMuZMax caseDeltaZMin δ_z caseDeltaZMax
    braAlphaMMin α_m braAlphaMMax caseMuMMin μ_m caseMuMMax
    (by norm_num [braLambda]) (by norm_num [braLambdaM])
    (by norm_num [braBetaMMin]) hβm (by norm_num [braBetaZMin]) hβz
    (by norm_num [braMuMin]) hμ (by norm_num [caseMuZMin]) hμz (by norm_num [caseDeltaZMin]) hδz
    (by norm_num [braAlphaMMin]) hαm (by norm_num [caseMuMMin]) hμm
  have hRz_min : (2977 : ℝ) / 10000 <
      zikvRz braLambda braBetaMMin braBetaZMin braMuMax caseMuZMax caseDeltaZMax
        braLambdaM braAlphaMMin caseMuMMax := by
    refine lt_zikvRz_of_bound ?_ ?_
    · rw [zikvRz1_def]
      norm_num [braLambda, braBetaZMin, braMuMax, caseMuZMax, caseDeltaZMax]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMin, braBetaZMin, braMuMax, caseMuZMax, caseDeltaZMax,
        braLambdaM, braAlphaMMin, caseMuMMax]
  have hRz_max : zikvRz braLambda braBetaMMax braBetaZMax braMuMin caseMuZMin caseDeltaZMin
      braLambdaM braAlphaMMax caseMuMMin < 3097 / 1000 := by
    refine zikvRz_lt_of_bound ?_ ?_ ?_
    · rw [zikvRz1_def]
      norm_num [braLambda, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMax, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin,
        braLambdaM, braAlphaMMax, caseMuMMin]
    · rw [zikvRz1_def, zikvRz2Bar_def]
      norm_num [braLambda, braBetaMMax, braBetaZMax, braMuMin, caseMuZMin, caseDeltaZMin,
        braLambdaM, braAlphaMMax, caseMuMMin]
  have hβm_pos : 0 < β_m := lt_of_lt_of_le (by norm_num [braBetaMMin]) hβm.1
  have hβz_pos : 0 < β_z := lt_of_lt_of_le (by norm_num [braBetaZMin]) hβz.1
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num [braMuMin]) hμ.1
  have hμz_pos : 0 < μ_z := lt_of_lt_of_le (by norm_num [caseMuZMin]) hμz.1
  have hδz_pos : 0 < δ_z := lt_of_lt_of_le (by norm_num [caseDeltaZMin]) hδz.1
  have hαm_pos : 0 < α_m := lt_of_lt_of_le (by norm_num [braAlphaMMin]) hαm.1
  have hμm_pos : 0 < μ_m := lt_of_lt_of_le (by norm_num [caseMuMMin]) hμm.1
  have hL : (0 : ℝ) < braLambda := by norm_num [braLambda]
  have hLm : (0 : ℝ) < braLambdaM := by norm_num [braLambdaM]
  have hβz_max_pos : (0 : ℝ) < braBetaZMax := by norm_num [braBetaZMax]
  have hμm_max_pos : (0 : ℝ) < caseMuMMax := by norm_num [caseMuMMax]
  have hμ_min_pos : (0 : ℝ) < braMuMin := by norm_num [braMuMin]
  have hμz_min_pos : (0 : ℝ) < caseMuZMin := by norm_num [caseMuZMin]
  have hδz_min_pos : (0 : ℝ) < caseDeltaZMin := by norm_num [caseDeltaZMin]
  have hβm_min_pos : (0 : ℝ) < braBetaMMin := by norm_num [braBetaMMin]
  have hαm_min_pos : (0 : ℝ) < braAlphaMMin := by norm_num [braAlphaMMin]
  have hratio_le : β_z ^ 2 * braLambda * μ_m ^ 2 /
      (4 * μ * (μ_z + δ_z + μ) * β_m * α_m * braLambdaM) ≤
      braBetaZMax ^ 2 * braLambda * caseMuMMax ^ 2 /
        (4 * braMuMin * (caseMuZMin + caseDeltaZMin + braMuMin) *
          braBetaMMin * braAlphaMMin * braLambdaM) := by
    gcongr <;>
      first | exact hβz.2 | exact hμm.2 | exact hμ.1 | exact hμz.1 | exact hδz.1 |
        exact hβm.1 | exact hαm.1
  have hratio_lt : braBetaZMax ^ 2 * braLambda * caseMuMMax ^ 2 /
      (4 * braMuMin * (caseMuZMin + caseDeltaZMin + braMuMin) *
        braBetaMMin * braAlphaMMin * braLambdaM) < ((36 : ℝ) / 1000) ^ 2 := by
    norm_num [braBetaZMax, braLambda, caseMuMMax, braMuMin, caseMuZMin, caseDeltaZMin,
      braBetaMMin, braAlphaMMin, braLambdaM]
  have hμz_max_pos : (0 : ℝ) < caseMuZMax := by norm_num [caseMuZMax]
  have hδz_max_pos : (0 : ℝ) < caseDeltaZMax := by norm_num [caseDeltaZMax]
  have hμ_max_pos : (0 : ℝ) < braMuMax := by norm_num [braMuMax]
  have hκ_le_max : μ_z + δ_z + μ ≤ caseMuZMax + caseDeltaZMax + braMuMax :=
    add_le_add (add_le_add hμz.2 hδz.2) hμ.2
  have hmuz_ge : caseMuZMin / (2 * (caseMuZMax + caseDeltaZMax + braMuMax)) ≤
      μ_z / (2 * (μ_z + δ_z + μ)) := by
    gcongr; exact hμz.1
  have hmuz_gt : (2 : ℝ) / 10000 <
      caseMuZMin / (2 * (caseMuZMax + caseDeltaZMax + braMuMax)) := by
    norm_num [caseMuZMin, caseMuZMax, caseDeltaZMax, braMuMax]
  obtain ⟨hgbz, hgmuz, hgmm⟩ := zikvRz_sensitivity_bounds
    braLambda β_m β_z μ μ_z δ_z braLambdaM α_m μ_m ((36 : ℝ) / 1000) ((2 : ℝ) / 10000)
    hL hβm_pos hβz_pos hμ_pos hμz_pos hδz_pos hLm hαm_pos hμm_pos (by norm_num)
    (hratio_le.trans_lt hratio_lt) (hmuz_gt.trans_le hmuz_ge)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- Tight baseline sensitivity refutations (`|Γ_{β_z}^{R_z}| < 1/100`, `Γ_{μ_z}^{R_z} < -3/10000`,
`Γ_{μ_m}^{R_z} < -99/100` vs `Figures/Index.pdf`) and exact zero terminal optimal control
`ocpControlFormula ... (X 300) (p 300) = 0` under transversality `p 300 = 0` (vs
`Figures/Controlscol.pdf`, `Controlsbr.pdf`) for Colombia and Brazil. -/
theorem colombia_brazil_printed_threshold_discrepancies :
    (|sensitivityIndex (fun b ↦ zikvRz colLambda colBetaMMin b colMuMin caseMuZMax
        caseDeltaZMax colLambdaM colAlphaMMin caseMuMMax) colBetaZMin| < 1 / 100 ∧
      sensitivityIndex (fun mz ↦ zikvRz colLambda colBetaMMin colBetaZMin colMuMin mz
        caseDeltaZMax colLambdaM colAlphaMMin caseMuMMax) caseMuZMax < -3 / 10000 ∧
      sensitivityIndex (fun mm ↦ zikvRz colLambda colBetaMMin colBetaZMin colMuMin caseMuZMax
        caseDeltaZMax colLambdaM colAlphaMMin mm) caseMuMMax < -99 / 100) ∧
    (|sensitivityIndex (fun b ↦ zikvRz braLambda braBetaMMin b braMuMin caseMuZMax
        caseDeltaZMax braLambdaM braAlphaMMin caseMuMMax) braBetaZMin| < 1 / 100 ∧
      sensitivityIndex (fun mz ↦ zikvRz braLambda braBetaMMin braBetaZMin braMuMin mz
        caseDeltaZMax braLambdaM braAlphaMMin caseMuMMax) caseMuZMax < -3 / 10000 ∧
      sensitivityIndex (fun mm ↦ zikvRz braLambda braBetaMMin braBetaZMin braMuMin caseMuZMax
        caseDeltaZMax braLambdaM braAlphaMMin mm) caseMuMMax < -99 / 100) ∧
    (∀ (X p : ℝ → EuclideanSpace ℝ (Fin 8)), p caseTimeHorizon = 0 →
      ocpControlFormula colBetaMMax colBetaZMax colBetaHMax caseSigma1Min caseSigma2
        caseOmega1Max caseOmega2Max colAlphaMMax
        caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3
        caseCtrlMax caseCtrlMax caseCtrlMax (X caseTimeHorizon) (p caseTimeHorizon) = 0 ∧
      ocpControlFormula braBetaMMax braBetaZMax braBetaHMax caseSigma1Min caseSigma2
        caseOmega1Max caseOmega2Max braAlphaMMax
        caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3
        caseCtrlMax caseCtrlMax caseCtrlMax (X caseTimeHorizon) (p caseTimeHorizon) = 0) := by
  obtain ⟨hc1, hc2, hc3⟩ := zikvRz_sensitivity_bounds
    colLambda colBetaMMin colBetaZMin colMuMin caseMuZMax caseDeltaZMax colLambdaM
    colAlphaMMin caseMuMMax ((1 : ℝ) / 100) ((3 : ℝ) / 10000)
    (by norm_num [colLambda]) (by norm_num [colBetaMMin]) (by norm_num [colBetaZMin])
    (by norm_num [colMuMin]) (by norm_num [caseMuZMax]) (by norm_num [caseDeltaZMax])
    (by norm_num [colLambdaM]) (by norm_num [colAlphaMMin]) (by norm_num [caseMuMMax])
    (by norm_num)
    (by norm_num [colBetaZMin, colLambda, caseMuMMax, colMuMin, caseMuZMax, caseDeltaZMax,
      colBetaMMin, colAlphaMMin, colLambdaM])
    (by norm_num [caseMuZMax, caseDeltaZMax, colMuMax, colMuMin])
  obtain ⟨hb1, hb2, hb3⟩ := zikvRz_sensitivity_bounds
    braLambda braBetaMMin braBetaZMin braMuMin caseMuZMax caseDeltaZMax braLambdaM
    braAlphaMMin caseMuMMax ((1 : ℝ) / 100) ((3 : ℝ) / 10000)
    (by norm_num [braLambda]) (by norm_num [braBetaMMin]) (by norm_num [braBetaZMin])
    (by norm_num [braMuMin]) (by norm_num [caseMuZMax]) (by norm_num [caseDeltaZMax])
    (by norm_num [braLambdaM]) (by norm_num [braAlphaMMin]) (by norm_num [caseMuMMax])
    (by norm_num)
    (by norm_num [braBetaZMin, braLambda, caseMuMMax, braMuMin, caseMuZMax, caseDeltaZMax,
      braBetaMMin, braAlphaMMin, braLambdaM])
    (by norm_num [caseMuZMax, caseDeltaZMax, braMuMax, braMuMin])
  refine ⟨⟨hc1, by linarith, by linarith⟩, ⟨hb1, by linarith, by linarith⟩, fun X p hp ↦ ⟨?_, ?_⟩⟩
  · exact ocp_pontryagin_terminal_control_zero
      colBetaMMax colBetaZMax colBetaHMax caseSigma1Min caseSigma2
      caseOmega1Max caseOmega2Max colAlphaMMax
      caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3
      (by norm_num [caseCtrlMax]) (by norm_num [caseCtrlMax]) (by norm_num [caseCtrlMax]) hp
  · exact ocp_pontryagin_terminal_control_zero
      braBetaMMax braBetaZMax braBetaHMax caseSigma1Min caseSigma2
      caseOmega1Max caseOmega2Max braAlphaMMax
      caseCtrlWeight1 caseCtrlWeight2 caseCtrlWeight3
      (by norm_num [caseCtrlMax]) (by norm_num [caseCtrlMax]) (by norm_num [caseCtrlMax]) hp

end Papers.arxiv_2309_12385
