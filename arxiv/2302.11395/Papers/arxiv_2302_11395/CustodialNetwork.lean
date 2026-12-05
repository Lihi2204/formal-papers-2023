module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikki Sonenberg, Victoria Volodina, Peter
   G. Challenor, Jim Q. Smith, "Using infinite server queues with partial information for
   occupancy prediction", arXiv:2302.11395 (v1), https://arxiv.org/abs/2302.11395v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11395.QueueModel
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Four-Phase Custodial Queueing Network

This module formalizes the four-phase open queueing network model of custodial occupancy
(Remand, Sentenced, Licence, and Recall) in Sonenberg et al.: stationary traffic flow-balance
equations, uniqueness of effective phase arrival rates, global inflow-outflow conservation,
single-recall specialization ($p_{43} = 0$), Little's Law steady-state phase occupancies
wired to stationary $M/G/\infty$ mean occupancies and marked Poisson random measures, and a
strictly positive non-vacuity witness.

## Main declarations

- `Papers.arxiv_2302_11395.CustodialNetworkParams`, `CustodialThroughput`,
  `custodialThroughput`: parameters and stationary traffic flow solution $(\Lambda_1, \Lambda_2,
  \Lambda_3, \Lambda_4)$ of the four-phase custodial network.
- `Papers.arxiv_2302_11395.custodialThroughput_nonneg`,
  `custodialThroughput_balance_phase2`, `custodialThroughput_balance_phase3`,
  `custodialThroughput_balance_phase4`, `custodialThroughput_unique`,
  `custodialThroughput_global_conservation`, `custodialThroughput_singleRecall`:
  nonnegativity, phase flow-balance equations, uniqueness of stationary throughput, global
  inflow-outflow conservation $D_1 + D_3 + D_4 = \lambda_1 + \lambda_2$, and single-recall
  reduction ($p_{43} = 0$).
- `Papers.arxiv_2302_11395.CustodialOccupancies`, `custodialSteadyStateOccupancies`:
  Little's Law steady-state expected phase occupancies $m_i = \Lambda_i \mu_i$.
- `Papers.arxiv_2302_11395.custodialPhase_eq_steadyState_meanOccupancy`,
  `custodialSteadyStateOccupancies_eq_meanOccupancy`,
  `custodialSteadyStateOccupancies_inCustody_nonneg`, `custodialNetworkParams_witness`:
  equivalence between Little's Law occupancies $m_i = \Lambda_i \mu_i$ and stationary
  $M/G/\infty$ mean occupancies / marked Poisson random measure expectations, nonnegativity of
  total in-custody occupancy $m_1 + m_2 + m_4$, and strictly positive parameter witness.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:prison}`, line 134),
  Appendix A (`\label{app:prisons}`, lines 480--489), and Figure 1 (`circles.jpeg`).

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11395

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

/-- Parameters of the four-phase custodial queueing network (Section 2 `\label{sec:prison}`,
Appendix A `\label{app:prisons}`, Figure 1 `circles.jpeg`): phases `1` (Remand), `2` (Sentenced),
`3` (Licence in the community), and `4` (Recall), with mean service times $\mu_i \ge 0$,
external arrival rates $\lambda_1, \lambda_2 \ge 0$, routing probabilities
$p_{12}, p_{34}, p_{43} \in [0, 1]$, and feedback stability condition $p_{34} p_{43} < 1$. -/
structure CustodialNetworkParams where
  /-- Mean length of stay $\mu_1$ in Phase 1 (Remand). -/
  μ₁ : ℝ
  /-- Mean length of stay $\mu_2$ in Phase 2 (Sentenced). -/
  μ₂ : ℝ
  /-- Mean length of stay $\mu_3$ in Phase 3 (Licence). -/
  μ₃ : ℝ
  /-- Mean length of stay $\mu_4$ in Phase 4 (Recall). -/
  μ₄ : ℝ
  /-- External arrival rate $\lambda_1$ into Phase 1 (Remand). -/
  lam₁ : ℝ
  /-- External arrival rate $\lambda_2$ into Phase 2 (Sentenced). -/
  lam₂ : ℝ
  /-- Routing probability $p_{12}$ from Remand to Sentenced. -/
  p₁₂ : ℝ
  /-- Routing probability $p_{34}$ from Licence to Recall. -/
  p₃₄ : ℝ
  /-- Routing probability $p_{43}$ from Recall back to Licence. -/
  p₄₃ : ℝ
  hμ₁ : 0 ≤ μ₁
  hμ₂ : 0 ≤ μ₂
  hμ₃ : 0 ≤ μ₃
  hμ₄ : 0 ≤ μ₄
  hlam₁ : 0 ≤ lam₁
  hlam₂ : 0 ≤ lam₂
  hp₁₂_nonneg : 0 ≤ p₁₂
  hp₁₂_le_one : p₁₂ ≤ 1
  hp₃₄_nonneg : 0 ≤ p₃₄
  hp₃₄_le_one : p₃₄ ≤ 1
  hp₄₃_nonneg : 0 ≤ p₄₃
  hp₄₃_le_one : p₄₃ ≤ 1
  hloop : p₃₄ * p₄₃ < 1

/-- Effective stationary arrival rates $(\Lambda_1, \Lambda_2, \Lambda_3, \Lambda_4)$ into the
four phases of the custodial queueing network. -/
structure CustodialThroughput where
  /-- Effective stationary arrival rate $\Lambda_1$ into Phase 1 (Remand). -/
  Λ₁ : ℝ
  /-- Effective stationary arrival rate $\Lambda_2$ into Phase 2 (Sentenced). -/
  Λ₂ : ℝ
  /-- Effective stationary arrival rate $\Lambda_3$ into Phase 3 (Licence). -/
  Λ₃ : ℝ
  /-- Effective stationary arrival rate $\Lambda_4$ into Phase 4 (Recall). -/
  Λ₄ : ℝ

/-- Solution of the traffic flow-balance equations for `CustodialNetworkParams`. -/
noncomputable def custodialThroughput (P : CustodialNetworkParams) : CustodialThroughput where
  Λ₁ := P.lam₁
  Λ₂ := P.lam₂ + P.p₁₂ * P.lam₁
  Λ₃ := (P.lam₂ + P.p₁₂ * P.lam₁) / (1 - P.p₃₄ * P.p₄₃)
  Λ₄ := P.p₃₄ * (P.lam₂ + P.p₁₂ * P.lam₁) / (1 - P.p₃₄ * P.p₄₃)

@[simp]
theorem custodialThroughput_Λ₁ (P : CustodialNetworkParams) :
    (custodialThroughput P).Λ₁ = P.lam₁ := rfl

@[simp]
theorem custodialThroughput_Λ₂ (P : CustodialNetworkParams) :
    (custodialThroughput P).Λ₂ = P.lam₂ + P.p₁₂ * P.lam₁ := rfl

@[simp]
theorem custodialThroughput_Λ₃ (P : CustodialNetworkParams) :
    (custodialThroughput P).Λ₃ = (P.lam₂ + P.p₁₂ * P.lam₁) / (1 - P.p₃₄ * P.p₄₃) := rfl

@[simp]
theorem custodialThroughput_Λ₄ (P : CustodialNetworkParams) :
    (custodialThroughput P).Λ₄ =
      P.p₃₄ * (P.lam₂ + P.p₁₂ * P.lam₁) / (1 - P.p₃₄ * P.p₄₃) := rfl

/-- Nonnegativity of all four effective phase throughputs. -/
theorem custodialThroughput_nonneg (P : CustodialNetworkParams) :
    0 ≤ (custodialThroughput P).Λ₁ ∧ 0 ≤ (custodialThroughput P).Λ₂ ∧
    0 ≤ (custodialThroughput P).Λ₃ ∧ 0 ≤ (custodialThroughput P).Λ₄ := by
  have h2 : 0 ≤ P.lam₂ + P.p₁₂ * P.lam₁ := add_nonneg P.hlam₂ (mul_nonneg P.hp₁₂_nonneg P.hlam₁)
  have hden : 0 < 1 - P.p₃₄ * P.p₄₃ := sub_pos.mpr P.hloop
  exact ⟨P.hlam₁, h2, div_nonneg h2 hden.le, div_nonneg (mul_nonneg P.hp₃₄_nonneg h2) hden.le⟩

/-- Flow-balance conservation at Phase 2 (Sentenced):
$\Lambda_2 = \lambda_2 + p_{12} \Lambda_1$. -/
theorem custodialThroughput_balance_phase2 (P : CustodialNetworkParams) :
    (custodialThroughput P).Λ₂ = P.lam₂ + P.p₁₂ * (custodialThroughput P).Λ₁ := rfl

/-- Flow-balance conservation at Phase 3 (Licence):
$\Lambda_3 = \Lambda_2 + p_{43} \Lambda_4$. -/
theorem custodialThroughput_balance_phase3 (P : CustodialNetworkParams) :
    (custodialThroughput P).Λ₃ =
      (custodialThroughput P).Λ₂ + P.p₄₃ * (custodialThroughput P).Λ₄ := by
  simp only [custodialThroughput_Λ₃, custodialThroughput_Λ₂, custodialThroughput_Λ₄]
  have hden : (1 - P.p₃₄ * P.p₄₃) ≠ 0 := (sub_pos.mpr P.hloop).ne'
  field_simp [hden]; ring

/-- Flow-balance conservation at Phase 4 (Recall):
$\Lambda_4 = p_{34} \Lambda_3$. -/
theorem custodialThroughput_balance_phase4 (P : CustodialNetworkParams) :
    (custodialThroughput P).Λ₄ = P.p₃₄ * (custodialThroughput P).Λ₃ := by
  simp only [custodialThroughput_Λ₄, custodialThroughput_Λ₃]; ring

/-- Uniqueness of the steady-state traffic equations: any vector $(\Lambda_1, \Lambda_2, \Lambda_3,
\Lambda_4)$ satisfying the four phase balance equations coincides with `custodialThroughput P`. -/
theorem custodialThroughput_unique (P : CustodialNetworkParams) (T : CustodialThroughput)
    (h1 : T.Λ₁ = P.lam₁) (h2 : T.Λ₂ = P.lam₂ + P.p₁₂ * T.Λ₁)
    (h3 : T.Λ₃ = T.Λ₂ + P.p₄₃ * T.Λ₄) (h4 : T.Λ₄ = P.p₃₄ * T.Λ₃) :
    T = custodialThroughput P := by
  have hden : (1 - P.p₃₄ * P.p₄₃) ≠ 0 := (sub_pos.mpr P.hloop).ne'
  have hΛ₂ : T.Λ₂ = P.lam₂ + P.p₁₂ * P.lam₁ := by rw [h2, h1]
  have hΛ₃ : T.Λ₃ = (P.lam₂ + P.p₁₂ * P.lam₁) / (1 - P.p₃₄ * P.p₄₃) :=
    (eq_div_iff hden).mpr (by linear_combination h3 + P.p₄₃ * h4 + hΛ₂)
  have hΛ₄ : T.Λ₄ = P.p₃₄ * (P.lam₂ + P.p₁₂ * P.lam₁) / (1 - P.p₃₄ * P.p₄₃) := by
    rw [h4, hΛ₃]; ring
  cases T
  simp only [custodialThroughput, CustodialThroughput.mk.injEq]
  exact ⟨h1, hΛ₂, hΛ₃, hΛ₄⟩

/-- Global external inflow-outflow conservation $D_1 + D_3 + D_4 = \lambda_1 + \lambda_2$ across
the open custodial network (Figure 1 `circles.jpeg`). -/
theorem custodialThroughput_global_conservation (P : CustodialNetworkParams) :
    (1 - P.p₁₂) * (custodialThroughput P).Λ₁ +
      (1 - P.p₃₄) * (custodialThroughput P).Λ₃ +
      (1 - P.p₄₃) * (custodialThroughput P).Λ₄ = P.lam₁ + P.lam₂ := by
  have hb1 : (custodialThroughput P).Λ₁ = P.lam₁ := rfl
  linarith [custodialThroughput_balance_phase2 P, custodialThroughput_balance_phase3 P,
    custodialThroughput_balance_phase4 P]

/-- Single-recall specialization (Appendix A `main.tex:488`, Figure 1 `circles.jpeg`): when
recalled prisoners cannot be recalled again ($p_{43} = 0$), the effective arrival rates into Licence
and Recall simplify to $\Lambda_3 = \Lambda_2$ and $\Lambda_4 = p_{34} \Lambda_2$. -/
theorem custodialThroughput_singleRecall (P : CustodialNetworkParams) (hp₄₃ : P.p₄₃ = 0) :
    (custodialThroughput P).Λ₃ = (custodialThroughput P).Λ₂ ∧
      (custodialThroughput P).Λ₄ = P.p₃₄ * (custodialThroughput P).Λ₂ := by
  simp only [custodialThroughput_Λ₃, custodialThroughput_Λ₂, custodialThroughput_Λ₄,
    hp₄₃, mul_zero, sub_zero, div_one, and_self]

/-- Little's Law steady-state expected occupancies $(m_1, m_2, m_3, m_4)$ across the four phases
of the custodial network, where $m_i = \Lambda_i \mu_i$. -/
structure CustodialOccupancies where
  /-- Steady-state expected occupancy $m_1 = \Lambda_1 \mu_1$ in Phase 1 (Remand). -/
  m₁ : ℝ
  /-- Steady-state expected occupancy $m_2 = \Lambda_2 \mu_2$ in Phase 2 (Sentenced). -/
  m₂ : ℝ
  /-- Steady-state expected occupancy $m_3 = \Lambda_3 \mu_3$ in Phase 3 (Licence). -/
  m₃ : ℝ
  /-- Steady-state expected occupancy $m_4 = \Lambda_4 \mu_4$ in Phase 4 (Recall). -/
  m₄ : ℝ

/-- Steady-state Little's Law phase occupancies $m_i = \Lambda_i \mu_i$ for
`CustodialNetworkParams`. -/
noncomputable def custodialSteadyStateOccupancies (P : CustodialNetworkParams) :
    CustodialOccupancies where
  m₁ := (custodialThroughput P).Λ₁ * P.μ₁
  m₂ := (custodialThroughput P).Λ₂ * P.μ₂
  m₃ := (custodialThroughput P).Λ₃ * P.μ₃
  m₄ := (custodialThroughput P).Λ₄ * P.μ₄

@[simp]
theorem custodialSteadyStateOccupancies_m₁ (P : CustodialNetworkParams) :
    (custodialSteadyStateOccupancies P).m₁ = (custodialThroughput P).Λ₁ * P.μ₁ := rfl

@[simp]
theorem custodialSteadyStateOccupancies_m₂ (P : CustodialNetworkParams) :
    (custodialSteadyStateOccupancies P).m₂ = (custodialThroughput P).Λ₂ * P.μ₂ := rfl

@[simp]
theorem custodialSteadyStateOccupancies_m₃ (P : CustodialNetworkParams) :
    (custodialSteadyStateOccupancies P).m₃ = (custodialThroughput P).Λ₃ * P.μ₃ := rfl

@[simp]
theorem custodialSteadyStateOccupancies_m₄ (P : CustodialNetworkParams) :
    (custodialSteadyStateOccupancies P).m₄ = (custodialThroughput P).Λ₄ * P.μ₄ := rfl

/-- Connection between Little's Law phase occupancies $m_i = \Lambda_i \mu_i$ and the stationary
$M/G/\infty$ mean occupancy `meanOccupancy (fun _ => Λᵢ) Gᵢ τ` when $\mu_i = \mathbb{E}[S_i]$. -/
theorem custodialPhase_eq_steadyState_meanOccupancy (Λ : ℝ≥0) (G : Measure ℝ≥0)
    [IsProbabilityMeasure G] (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G)
    (hmean : 0 < serviceMean G) (τ : ℝ) :
    meanOccupancy (fun _ => Λ) G τ = (Λ : ℝ) * serviceMean G :=
  meanOccupancy_const Λ G hint hmean τ

private theorem custodialPhase_eq_and_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} (Λ : ℝ≥0) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    (hN : IsPoissonRandomMeasure P N (arrivalServiceIntensity (fun _ => Λ) G)) (τ : ℝ) :
    (Λ : ℝ) * serviceMean G = meanOccupancy (fun _ => Λ) G τ ∧
      ∫ ω, (queueCount N τ ω : ℝ) ∂P = (Λ : ℝ) * serviceMean G := by
  have hm := (custodialPhase_eq_steadyState_meanOccupancy Λ G hint hmean τ).symm
  have hfin := arrivalServiceIntensity_busyRegion_lt_top_of_bounded
    (fun _ => Λ) measurable_const ⟨(Λ : ℝ), fun _ => le_rfl⟩ G hint τ
  exact ⟨hm, (integral_queueCount_eq_meanOccupancy measurable_const hN τ hfin).trans hm.symm⟩

/-- Steady-state phase occupancies wired to `meanOccupancy` and marked Poisson random measures
across all four phases of the custodial network (Figure 1 `circles.jpeg`, `main.tex:134, 482-488`):
for phase service-time distributions $G_1, G_2, G_3, G_4$ with $\mathbb{E}[S_i] = \mu_i > 0$ and
Poisson random measures $N_i$ with constant arrival rates $\Lambda_i$, both
`meanOccupancy (fun _ => Λᵢ) Gᵢ τ` and $\mathbb{E}[Q_i(\tau)]$ equal
`(custodialSteadyStateOccupancies P).mᵢ`. -/
theorem custodialSteadyStateOccupancies_eq_meanOccupancy (P : CustodialNetworkParams)
    (G₁ G₂ G₃ G₄ : Measure ℝ≥0)
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂]
    [IsProbabilityMeasure G₃] [IsProbabilityMeasure G₄]
    (hint₁ : Integrable (fun u : ℝ≥0 => (u : ℝ)) G₁)
    (hint₂ : Integrable (fun u : ℝ≥0 => (u : ℝ)) G₂)
    (hint₃ : Integrable (fun u : ℝ≥0 => (u : ℝ)) G₃)
    (hint₄ : Integrable (fun u : ℝ≥0 => (u : ℝ)) G₄)
    (hmean₁ : 0 < serviceMean G₁) (hmean₂ : 0 < serviceMean G₂)
    (hmean₃ : 0 < serviceMean G₃) (hmean₄ : 0 < serviceMean G₄)
    (hμ₁ : serviceMean G₁ = P.μ₁) (hμ₂ : serviceMean G₂ = P.μ₂)
    (hμ₃ : serviceMean G₃ = P.μ₃) (hμ₄ : serviceMean G₄ = P.μ₄)
    {Λ₁ Λ₂ Λ₃ Λ₄ : ℝ≥0}
    (hΛ₁ : (Λ₁ : ℝ) = (custodialThroughput P).Λ₁)
    (hΛ₂ : (Λ₂ : ℝ) = (custodialThroughput P).Λ₂)
    (hΛ₃ : (Λ₃ : ℝ) = (custodialThroughput P).Λ₃)
    (hΛ₄ : (Λ₄ : ℝ) = (custodialThroughput P).Λ₄)
    {Ω₁ Ω₂ Ω₃ Ω₄ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace Ω₄]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃} {P₄ : Measure Ω₄}
    {N₁ : Ω₁ → Measure (ℝ × ℝ≥0)} {N₂ : Ω₂ → Measure (ℝ × ℝ≥0)}
    {N₃ : Ω₃ → Measure (ℝ × ℝ≥0)} {N₄ : Ω₄ → Measure (ℝ × ℝ≥0)}
    (hN₁ : IsPoissonRandomMeasure P₁ N₁ (arrivalServiceIntensity (fun _ => Λ₁) G₁))
    (hN₂ : IsPoissonRandomMeasure P₂ N₂ (arrivalServiceIntensity (fun _ => Λ₂) G₂))
    (hN₃ : IsPoissonRandomMeasure P₃ N₃ (arrivalServiceIntensity (fun _ => Λ₃) G₃))
    (hN₄ : IsPoissonRandomMeasure P₄ N₄ (arrivalServiceIntensity (fun _ => Λ₄) G₄)) (τ : ℝ) :
    ((custodialSteadyStateOccupancies P).m₁ = meanOccupancy (fun _ => Λ₁) G₁ τ ∧
      (custodialSteadyStateOccupancies P).m₂ = meanOccupancy (fun _ => Λ₂) G₂ τ ∧
      (custodialSteadyStateOccupancies P).m₃ = meanOccupancy (fun _ => Λ₃) G₃ τ ∧
      (custodialSteadyStateOccupancies P).m₄ = meanOccupancy (fun _ => Λ₄) G₄ τ) ∧
    (∫ ω, (queueCount N₁ τ ω : ℝ) ∂P₁ = (custodialSteadyStateOccupancies P).m₁ ∧
      ∫ ω, (queueCount N₂ τ ω : ℝ) ∂P₂ = (custodialSteadyStateOccupancies P).m₂ ∧
      ∫ ω, (queueCount N₃ τ ω : ℝ) ∂P₃ = (custodialSteadyStateOccupancies P).m₃ ∧
      ∫ ω, (queueCount N₄ τ ω : ℝ) ∂P₄ = (custodialSteadyStateOccupancies P).m₄) := by
  obtain ⟨hm₁, hq₁⟩ := custodialPhase_eq_and_integral Λ₁ G₁ hint₁ hmean₁ hN₁ τ
  obtain ⟨hm₂, hq₂⟩ := custodialPhase_eq_and_integral Λ₂ G₂ hint₂ hmean₂ hN₂ τ
  obtain ⟨hm₃, hq₃⟩ := custodialPhase_eq_and_integral Λ₃ G₃ hint₃ hmean₃ hN₃ τ
  obtain ⟨hm₄, hq₄⟩ := custodialPhase_eq_and_integral Λ₄ G₄ hint₄ hmean₄ hN₄ τ
  simp only [custodialSteadyStateOccupancies_m₁, custodialSteadyStateOccupancies_m₂,
    custodialSteadyStateOccupancies_m₃, custodialSteadyStateOccupancies_m₄,
    ← hΛ₁, ← hΛ₂, ← hΛ₃, ← hΛ₄, ← hμ₁, ← hμ₂, ← hμ₃, ← hμ₄]
  exact ⟨⟨hm₁, hm₂, hm₃, hm₄⟩, ⟨hq₁, hq₂, hq₃, hq₄⟩⟩

/-- Total in-custody population $m_1 + m_2 + m_4$ (Remand + Sentenced + Recall, excluding Licence
phase 3 in the community; Section 2 line 134 and Appendix A line 484). -/
theorem custodialSteadyStateOccupancies_inCustody_nonneg (P : CustodialNetworkParams) :
    0 ≤ (custodialSteadyStateOccupancies P).m₁ +
      (custodialSteadyStateOccupancies P).m₂ +
      (custodialSteadyStateOccupancies P).m₄ := by
  obtain ⟨h1, h2, _, h4⟩ := custodialThroughput_nonneg P
  exact add_nonneg (add_nonneg (mul_nonneg h1 P.hμ₁) (mul_nonneg h2 P.hμ₂)) (mul_nonneg h4 P.hμ₄)

/-- Non-vacuity witness for the four-phase custodial queueing network (`CustodialNetworkParams`),
exhibiting strictly positive mean lengths of stay, external arrival rates, routing probabilities,
effective phase throughputs, and in-custody occupancy $m_1 + m_2 + m_4 > 0$. -/
theorem custodialNetworkParams_witness :
    ∃ P : CustodialNetworkParams,
      0 < P.μ₁ ∧ 0 < P.μ₂ ∧ 0 < P.μ₃ ∧ 0 < P.μ₄ ∧ 0 < P.lam₁ ∧ 0 < P.lam₂ ∧
      0 < P.p₁₂ ∧ 0 < P.p₃₄ ∧ 0 < P.p₄₃ ∧
      0 < (custodialThroughput P).Λ₁ ∧ 0 < (custodialThroughput P).Λ₂ ∧
      0 < (custodialThroughput P).Λ₃ ∧ 0 < (custodialThroughput P).Λ₄ ∧
      0 < (custodialSteadyStateOccupancies P).m₁ +
        (custodialSteadyStateOccupancies P).m₂ +
        (custodialSteadyStateOccupancies P).m₄ := by
  refine ⟨{
    μ₁ := 2, μ₂ := 12, μ₃ := 6, μ₄ := 3, lam₁ := 10, lam₂ := 20
    p₁₂ := 1 / 2, p₃₄ := 1 / 4, p₄₃ := 1 / 2
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hμ₄ := by norm_num
    hlam₁ := by norm_num, hlam₂ := by norm_num
    hp₁₂_nonneg := by norm_num, hp₁₂_le_one := by norm_num
    hp₃₄_nonneg := by norm_num, hp₃₄_le_one := by norm_num
    hp₄₃_nonneg := by norm_num, hp₄₃_le_one := by norm_num
    hloop := by norm_num }, ?_⟩
  simp only [custodialSteadyStateOccupancies, custodialThroughput]
  norm_num

end Papers.arxiv_2302_11395

end
