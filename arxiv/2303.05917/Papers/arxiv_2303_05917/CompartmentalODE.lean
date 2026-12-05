module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Holleran, Susan E. Martonosi,
   Michael Veatch, "International Vaccine Allocation: An Optimization Framework",
   arXiv:2303.05917 (v3), https://arxiv.org/abs/2303.05917v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compartmental SEIR-V Model, Demographic/Epidemic Rates, and Discrete-Time Dynamics

Formalizes Section 3.1, Figure 1, Tables 1–3, and Equations (1)–(4) of Holleran,
Martonosi, and Veatch (`arXiv:2303.05917v3`, `sn-article-ARXIV-2024_08_20_SIM.tex`).

## Main declarations

- `Papers.arxiv_2303_05917.Compartment`, `Papers.arxiv_2303_05917.transitionEdge`,
  `Papers.arxiv_2303_05917.compartmentGraph`: the 8-compartment `SEIR-V` state space
  (`S, S^V, E, E^V, I, I^V, D, R`), its acyclic directed transition relation, and its connected
  undirected transition graph.
- `Papers.arxiv_2303_05917.AreaRates`, `Papers.arxiv_2303_05917.EpidemicRates`,
  `Papers.arxiv_2303_05917.baselineDonorArea`,
  `Papers.arxiv_2303_05917.baselineNondonorArea`,
  `Papers.arxiv_2303_05917.baselineEpidemicRates`: area-specific demographic/testing rates
  (`N, ρ, ρ^V, ρ^I, γ^0, Δγ, γ = γ^0 + Δγ, χ`) and global progression, vaccination, and Gamma
  mutation rates (`α_0, Δα, I_max, r^I, p^D, p_V^D, p^e, p^r, μ, CV, L, T_D, T`).
- `Papers.arxiv_2303_05917.CompartmentCounts`,
  `Papers.arxiv_2303_05917.CompartmentCounts.equivFun`,
  `Papers.arxiv_2303_05917.behaviorInfectious`,
  `Papers.arxiv_2303_05917.noBehaviorInfectious`: compartment headcount vector (with canonical
  equivalence `CompartmentCounts ≃ (Compartment → ℝ)`) and equivalent infectious population
  `I^E(t)` with and without behavioral feedback, including quadratic peak ceiling `N * I_max / 4`
  and zero-locus characterization.
- `Papers.arxiv_2303_05917.administeredVaxPiecewise`,
  `Papers.arxiv_2303_05917.SeirVDiscreteTrajectory`: piecewise administered vaccinations
  `V^*(t)` (Equation (3)) and its equivalence with `min (W(t) - β(t) (W(t)/N) I^E(t)) V(t)`,
  together with the discrete-time `SEIR-V` difference system (Equation (4)), exact population
  conservation, monotonicity of `D` and `R`, and an active-infection non-vacuity witness.

## Source correspondence

- Figure 1: `Compartment`, `transitionEdge`, `transitionEdge_rank_lt`,
  `not_transitionEdge_D`, `not_transitionEdge_R`, `compartmentGraph`,
  `compartmentGraph_connected`.
- Tables 2–3: `AreaRates`, `AreaRates.γ`,
  `EpidemicRates`, `EpidemicRates.gammaShape`, `EpidemicRates.gammaRate`,
  `baselineDonorArea`, `baselineNondonorArea`, `baselineEpidemicRates`,
  `baselineDonorArea_γ_eq`, `baselineNondonorArea_γ_eq`,
  `baselineEpidemicRates_gammaShape`, `baselineEpidemicRates_gammaRate`.
- Equations (1)–(2): `CompartmentCounts`,
  `CompartmentCounts.equivFun`, `CompartmentCounts.sum_equivFun_eq_total`, `equivInfectious`,
  `noBehaviorInfectious`, `behaviorInfectious`, `behaviorInfectious_le_noBehaviorInfectious`,
  `behaviorInfectious_le_cap`, `behaviorInfectious_eq_cap_iff`, `behaviorInfectious_nonneg`,
  `behaviorInfectious_eq_zero_iff`.
- Equations (3)–(4): `administeredVaxPiecewise`,
  `administeredVaxPiecewise_eq_min`, `SeirVDiscreteTrajectory`,
  `SeirVDiscreteTrajectory.totalPopulation_eq`, `SeirVDiscreteTrajectory.monotone_D`,
  `SeirVDiscreteTrajectory.monotone_R`, `SeirVDiscreteTrajectory.W_depletion_zero`,
  `exists_seirVDiscreteTrajectory_active`.
-/

public section

namespace Papers.arxiv_2303_05917

/-! ### Compartmental state graph -/

/-- The eight epidemiological compartments of the single-area `SEIR-V` model:
unvaccinated susceptible (`S`), vaccinated susceptible (`SV`), unvaccinated exposed (`E`),
vaccinated exposed (`EV`), unvaccinated infectious (`I`), vaccinated infectious (`IV`),
deceased (`D`), and recovered (`R`). -/
inductive Compartment
  | S
  | SV
  | E
  | EV
  | I
  | IV
  | D
  | R
  deriving DecidableEq, Repr

/-- Canonical witness of nonemptiness of `Compartment`. -/
instance instNonemptyCompartment : Nonempty Compartment := ⟨.S⟩

/-- Finite enumeration of all eight `SEIR-V` compartments. -/
instance instFintypeCompartment : Fintype Compartment where
  elems := {.S, .SV, .E, .EV, .I, .IV, .D, .R}
  complete c := by cases c <;> simp

/-- Exact cardinality of the eight-compartment `SEIR-V` state space. -/
@[simp] theorem card_compartment : Fintype.card Compartment = 8 := rfl

/-- Topological stage rank of each compartment along the disease and vaccination progression
directed acyclic graph. -/
@[expose] def Compartment.rank : Compartment → ℕ
  | .S => 0
  | .SV => 1
  | .E => 1
  | .EV => 2
  | .I => 2
  | .IV => 3
  | .D => 4
  | .R => 4

/-- Directed transition relation among `SEIR-V` compartments:
infection (`S -> E`, `SV -> EV`), vaccination (`S -> SV`), progression to infectiousness
(`E -> I`, `EV -> IV`), and resolution (`I -> D`, `I -> R`, `IV -> D`, `IV -> R`). -/
def transitionEdge : Compartment → Compartment → Prop
  | .S, .E => True
  | .E, .I => True
  | .I, .D => True
  | .I, .R => True
  | .S, .SV => True
  | .SV, .EV => True
  | .EV, .IV => True
  | .IV, .D => True
  | .IV, .R => True
  | _, _ => False

lemma transitionEdge_def (u v : Compartment) :
    transitionEdge u v = match u, v with
      | .S, .E => True
      | .E, .I => True
      | .I, .D => True
      | .I, .R => True
      | .S, .SV => True
      | .SV, .EV => True
      | .EV, .IV => True
      | .IV, .D => True
      | .IV, .R => True
      | _, _ => False := by rfl

/-- Decidability of the directed `SEIR-V` compartmental transition relation. -/
instance instDecidableRelTransitionEdge : DecidableRel transitionEdge := fun u v ↦ by
  cases u <;> cases v <;> simp only [transitionEdge_def] <;> infer_instance

/-- Every directed transition strictly increases topological stage rank, proving acyclicity. -/
theorem transitionEdge_rank_lt {u v : Compartment} (h : transitionEdge u v) :
    u.rank < v.rank := by
  cases u <;> cases v <;> simp [transitionEdge_def, Compartment.rank] at h ⊢

/-- Deceased (`D`) is an absorbing sink with no outgoing compartmental transitions. -/
theorem not_transitionEdge_D (v : Compartment) : ¬ transitionEdge .D v := by
  cases v <;> simp [transitionEdge_def]

/-- Recovered (`R`) is an absorbing sink with no outgoing compartmental transitions. -/
theorem not_transitionEdge_R (v : Compartment) : ¬ transitionEdge .R v := by
  cases v <;> simp [transitionEdge_def]

/-- Undirected `SimpleGraph` underlying the `SEIR-V` compartmental transition diagram. -/
@[expose] def compartmentGraph : SimpleGraph Compartment where
  Adj u v := transitionEdge u v ∨ transitionEdge v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp [transitionEdge_def] at h⟩

/-- Every compartment in the 8-state `SEIR-V` transition diagram is reachable from `S`, so
`compartmentGraph` is connected. -/
theorem compartmentGraph_connected : compartmentGraph.Connected := by
  have hS : ∀ c : Compartment, compartmentGraph.Reachable .S c := by
    have hSE : compartmentGraph.Adj .S .E := Or.inl (by simp [transitionEdge_def])
    have hEI : compartmentGraph.Adj .E .I := Or.inl (by simp [transitionEdge_def])
    have hID : compartmentGraph.Adj .I .D := Or.inl (by simp [transitionEdge_def])
    have hIR : compartmentGraph.Adj .I .R := Or.inl (by simp [transitionEdge_def])
    have hSSV : compartmentGraph.Adj .S .SV := Or.inl (by simp [transitionEdge_def])
    have hSVEV : compartmentGraph.Adj .SV .EV := Or.inl (by simp [transitionEdge_def])
    have hEVIV : compartmentGraph.Adj .EV .IV := Or.inl (by simp [transitionEdge_def])
    intro c
    cases c
    · exact SimpleGraph.Reachable.refl Compartment.S
    · exact hSSV.reachable
    · exact hSE.reachable
    · exact hSSV.reachable.trans hSVEV.reachable
    · exact hSE.reachable.trans hEI.reachable
    · exact (hSSV.reachable.trans hSVEV.reachable).trans hEVIV.reachable
    · exact (hSE.reachable.trans hEI.reachable).trans hID.reachable
    · exact (hSE.reachable.trans hEI.reachable).trans hIR.reachable
  exact ⟨fun u v ↦ (hS u).symm.trans (hS v)⟩

/-! ### Area-level demographic/testing rates and global epidemic rates -/

/-- Area-dependent parameters of the `SEIR-V` model (Table 2, ):
initial population `N_a`, vaccine willingness proportion `ρ_a`, initial vaccinated proportion
`ρ_a^V`, initial daily new-case proportion `ρ_a^I`, baseline infectious exit rate `γ^0`, testing
addition `Δγ_a`, and area infection multiplier `χ_a`. -/
@[ext] structure AreaRates where
  /-- Initial population `N_a`. -/
  N : ℝ
  /-- Proportion `ρ_a` of the population willing to be vaccinated. -/
  ρ : ℝ
  /-- Initial proportion `ρ_a^V` of the population vaccinated. -/
  ρV : ℝ
  /-- Initial new cases per day `ρ_a^I` as a proportion of the population. -/
  ρI : ℝ
  /-- Baseline rate `γ^0` out of the infectious state without testing (per day). -/
  γ0 : ℝ
  /-- Testing contribution `Δγ_a` to the rate out of the infectious state (per day). -/
  Δγ : ℝ
  /-- Area infection multiplier `χ_a`. -/
  χ : ℝ

/-- Overall rate `γ_a = γ^0 + Δγ_a` out of the infectious state in area `a`. -/
def AreaRates.γ (p : AreaRates) : ℝ := p.γ0 + p.Δγ

@[simp] lemma AreaRates.γ_def (p : AreaRates) : p.γ = p.γ0 + p.Δγ := by rfl

/-- Global epidemiological, vaccination, behavioral, Gamma-mutation, and horizon parameters of the
`SEIR-V` model (Table 3, ). -/
@[ext] structure EpidemicRates where
  /-- Nominal infection rate `α_0` of the original strain (cases/day/person). -/
  α0 : ℝ
  /-- Change `Δα` in infection rate for the emerging variant (cases/day/person). -/
  Δα : ℝ
  /-- Upper limit `I_max` on proportion of population infectious due to behavioral changes. -/
  Imax : ℝ
  /-- Rate `r^I` out of the exposed state (proportion/day). -/
  rI : ℝ
  /-- Unvaccinated case mortality rate `p^D`. -/
  pD : ℝ
  /-- Vaccinated case mortality rate `p_V^D`. -/
  pVD : ℝ
  /-- Relative infectiousness `p^e` of a vaccinated infectious person. -/
  pe : ℝ
  /-- Relative susceptibility `p^r` of a vaccinated susceptible person. -/
  pr : ℝ
  /-- Mean infectious person-days `μ` (nondonor, unvaccinated) before the new variant appears. -/
  μ : ℝ
  /-- Coefficient of variation `CV` of infectious person-days before the new variant appears. -/
  cv : ℝ
  /-- Spatial lag `L` (days) for the variant to reach other areas. -/
  L : ℕ
  /-- Time `T_D` (days) for a variant to dominate (represent half of new cases in an area). -/
  TD : ℕ
  /-- Scenario length `T` (days). -/
  T : ℕ

/-- Gamma shape parameter `κ = 1 / CV^2` corresponding to `CV = 1 / √κ`. -/
noncomputable def EpidemicRates.gammaShape (q : EpidemicRates) : ℝ := 1 / q.cv ^ 2

lemma EpidemicRates.gammaShape_def (q : EpidemicRates) : q.gammaShape = 1 / q.cv ^ 2 := by rfl

/-- Gamma rate parameter `r = κ / μ = 1 / (μ * CV^2)` corresponding to mean `μ = κ / r`. -/
noncomputable def EpidemicRates.gammaRate (q : EpidemicRates) : ℝ := 1 / (q.μ * q.cv ^ 2)

lemma EpidemicRates.gammaRate_def (q : EpidemicRates) : q.gammaRate = 1 / (q.μ * q.cv ^ 2) := by rfl

/-- Baseline donor-area parameters (`N = 100000`, `Δγ = 0.035`, Table 2). -/
noncomputable def baselineDonorArea : AreaRates where
  N := 100000
  ρ := 0.78
  ρV := 0
  ρI := 0.00072
  γ0 := 1 / 3.9
  Δγ := 0.035
  χ := 1

lemma baselineDonorArea_def :
    baselineDonorArea = ⟨100000, 0.78, 0, 0.00072, 1 / 3.9, 0.035, 1⟩ := by rfl

/-- Baseline nondonor-area parameters (`N = 100000`, `Δγ = 0`, Table 2). -/
noncomputable def baselineNondonorArea : AreaRates where
  N := 100000
  ρ := 0.78
  ρV := 0
  ρI := 0.00072
  γ0 := 1 / 3.9
  Δγ := 0
  χ := 1

lemma baselineNondonorArea_def :
    baselineNondonorArea = ⟨100000, 0.78, 0, 0.00072, 1 / 3.9, 0, 1⟩ := by rfl

/-- Baseline global epidemic, behavioral, and Gamma-mutation parameters (Table 3). -/
noncomputable def baselineEpidemicRates : EpidemicRates where
  α0 := 0.6
  Δα := 0.6
  Imax := 0.03
  rI := 1 / 5
  pD := 0.014
  pVD := 0.0079
  pe := 0.6
  pr := 0.6
  μ := 45000
  cv := 1 / 3
  L := 15
  TD := 25
  T := 180

lemma baselineEpidemicRates_def :
    baselineEpidemicRates =
      ⟨0.6, 0.6, 0.03, 1 / 5, 0.014, 0.0079, 0.6, 0.6, 45000, 1 / 3, 15, 25, 180⟩ := by rfl

/-- Exact baseline donor infectious exit rate `γ_a = 1 / 3.9 + 0.035`. -/
theorem baselineDonorArea_γ_eq : baselineDonorArea.γ = 1 / 3.9 + 0.035 := by
  simp [baselineDonorArea_def]

/-- Exact baseline nondonor infectious exit rate `γ_a = 1 / 3.9`. -/
theorem baselineNondonorArea_γ_eq : baselineNondonorArea.γ = 1 / 3.9 := by
  simp [baselineNondonorArea_def]

/-- Baseline Gamma shape parameter `κ = 1 / (1 / 3)^2 = 9`. -/
theorem baselineEpidemicRates_gammaShape : baselineEpidemicRates.gammaShape = 9 := by
  norm_num [EpidemicRates.gammaShape_def, baselineEpidemicRates_def]

/-- Baseline Gamma rate parameter `r = 1 / (45000 * (1 / 3)^2) = 1 / 5000`. -/
theorem baselineEpidemicRates_gammaRate : baselineEpidemicRates.gammaRate = 1 / 5000 := by
  norm_num [EpidemicRates.gammaRate_def, baselineEpidemicRates_def]

/-! ### Compartment headcount vector and equivalent infectious population -/

/-- Compartment headcount vector `(S, S^V, E, E^V, I, I^V, D, R)` for a single geographic area. -/
@[ext] structure CompartmentCounts where
  /-- Unvaccinated susceptible count `S`. -/
  S : ℝ
  /-- Vaccinated susceptible count `S^V`. -/
  SV : ℝ
  /-- Unvaccinated exposed count `E`. -/
  E : ℝ
  /-- Vaccinated exposed count `E^V`. -/
  EV : ℝ
  /-- Unvaccinated infectious count `I`. -/
  I : ℝ
  /-- Vaccinated infectious count `I^V`. -/
  IV : ℝ
  /-- Cumulative deceased count `D`. -/
  D : ℝ
  /-- Cumulative recovered count `R`. -/
  R : ℝ

/-- Canonical bijection between `CompartmentCounts` and functions `Compartment → ℝ`. -/
@[expose] def CompartmentCounts.equivFun : CompartmentCounts ≃ (Compartment → ℝ) where
  toFun x c := match c with
    | .S => x.S | .SV => x.SV | .E => x.E | .EV => x.EV
    | .I => x.I | .IV => x.IV | .D => x.D | .R => x.R
  invFun f :=
    { S := f .S, SV := f .SV, E := f .E, EV := f .EV,
      I := f .I, IV := f .IV, D := f .D, R := f .R }
  left_inv x := by cases x; rfl
  right_inv f := by ext c; cases c <;> rfl

/-- Total population across all eight compartments `S + S^V + E + E^V + I + I^V + D + R`. -/
def CompartmentCounts.total (x : CompartmentCounts) : ℝ :=
  x.S + x.SV + x.E + x.EV + x.I + x.IV + x.D + x.R

lemma CompartmentCounts.total_def (x : CompartmentCounts) :
    x.total = x.S + x.SV + x.E + x.EV + x.I + x.IV + x.D + x.R := by rfl

/-- Summing `x.equivFun` over `Finset.univ : Finset Compartment` yields `x.total`. -/
@[simp] theorem CompartmentCounts.sum_equivFun_eq_total (x : CompartmentCounts) :
    (∑ c : Compartment, x.equivFun c) = x.total := by
  change ∑ c ∈ ({.S, .SV, .E, .EV, .I, .IV, .D, .R} : Finset Compartment), x.equivFun c = x.total
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  change x.S + (x.SV + (x.E + (x.EV + (x.I + (x.IV + (x.D + x.R)))))) = x.total
  rw [CompartmentCounts.total_def]
  ring

/-- Componentwise nonnegativity of a compartment headcount vector. -/
def CompartmentCounts.nonneg (x : CompartmentCounts) : Prop :=
  0 ≤ x.S ∧ 0 ≤ x.SV ∧ 0 ≤ x.E ∧ 0 ≤ x.EV ∧ 0 ≤ x.I ∧ 0 ≤ x.IV ∧ 0 ≤ x.D ∧ 0 ≤ x.R

lemma CompartmentCounts.nonneg_def (x : CompartmentCounts) :
    x.nonneg =
      (0 ≤ x.S ∧ 0 ≤ x.SV ∧ 0 ≤ x.E ∧ 0 ≤ x.EV ∧
        0 ≤ x.I ∧ 0 ≤ x.IV ∧ 0 ≤ x.D ∧ 0 ≤ x.R) := by rfl

@[simp] lemma CompartmentCounts.nonneg_iff (x : CompartmentCounts) :
    x.nonneg ↔
      0 ≤ x.S ∧ 0 ≤ x.SV ∧ 0 ≤ x.E ∧ 0 ≤ x.EV ∧
        0 ≤ x.I ∧ 0 ≤ x.IV ∧ 0 ≤ x.D ∧ 0 ≤ x.R := by rfl

/-- Componentwise nonnegativity holds iff `0 ≤ x.equivFun c` for every `c : Compartment`. -/
theorem CompartmentCounts.nonneg_iff_forall (x : CompartmentCounts) :
    x.nonneg ↔ ∀ c : Compartment, 0 ≤ x.equivFun c := by
  rw [CompartmentCounts.nonneg_iff]
  constructor
  · rintro ⟨hS, hSV, hE, hEV, hI, hIV, hD, hR⟩ c
    cases c <;> assumption
  · intro h
    exact ⟨h .S, h .SV, h .E, h .EV, h .I, h .IV, h .D, h .R⟩

/-- Equivalent unvaccinated-scale infectious population `I + p^e I^V`. -/
def equivInfectious (pe I IV : ℝ) : ℝ := I + pe * IV

lemma equivInfectious_def (pe I IV : ℝ) : equivInfectious pe I IV = I + pe * IV := by rfl

/-- Equivalent infectious population `I^E(t) = I + p^e I^V` without social-distancing behavior
dynamics (Equation (1), ). -/
def noBehaviorInfectious (pe I IV : ℝ) : ℝ := I + pe * IV

lemma noBehaviorInfectious_def (pe I IV : ℝ) :
    noBehaviorInfectious pe I IV = I + pe * IV := by rfl

/-- Behavior-modulated equivalent infectious population
`I^E(t) = (1 - (I + p^e I^V) / (N I_max)) * (I + p^e I^V)` (Equation (2), ). -/
noncomputable def behaviorInfectious (N Imax pe I IV : ℝ) : ℝ :=
  (1 - (I + pe * IV) / (N * Imax)) * (I + pe * IV)

lemma behaviorInfectious_def (N Imax pe I IV : ℝ) :
    behaviorInfectious N Imax pe I IV =
      (1 - (I + pe * IV) / (N * Imax)) * (I + pe * IV) := by rfl

/-- Behavior-modulated infectiousness is bounded above by the unmodulated value `I + p^e I^V`
whenever `0 < N`, `0 < I_max`, and `0 ≤ I + p^e I^V`. -/
theorem behaviorInfectious_le_noBehaviorInfectious {N Imax pe I IV : ℝ}
    (hN : 0 < N) (hImax : 0 < Imax) (hI : 0 ≤ I + pe * IV) :
    behaviorInfectious N Imax pe I IV ≤ noBehaviorInfectious pe I IV := by
  rw [behaviorInfectious_def, noBehaviorInfectious_def]
  have hdiv : 0 ≤ (I + pe * IV) / (N * Imax) := div_nonneg hI (mul_pos hN hImax).le
  nlinarith

/-- Quadratic behavioral cap: for `0 < N` and `0 < I_max`, `I^E(t) ≤ N * I_max / 4`. -/
theorem behaviorInfectious_le_cap {N Imax pe I IV : ℝ} (hN : 0 < N) (hImax : 0 < Imax) :
    behaviorInfectious N Imax pe I IV ≤ N * Imax / 4 := by
  rw [behaviorInfectious_def]
  set K := N * Imax
  have hK : 0 < K := mul_pos hN hImax
  set x := I + pe * IV
  have hsq : 0 ≤ (x - K / 2) ^ 2 / K := div_nonneg (sq_nonneg _) hK.le
  have hid : K / 4 - (1 - x / K) * x = (x - K / 2) ^ 2 / K := by
    field_simp
    ring
  linarith

/-- The behavioral ceiling `N * I_max / 4` is attained iff `I + p^e I^V = N * I_max / 2`. -/
theorem behaviorInfectious_eq_cap_iff {N Imax pe I IV : ℝ} (hN : 0 < N) (hImax : 0 < Imax) :
    behaviorInfectious N Imax pe I IV = N * Imax / 4 ↔ I + pe * IV = N * Imax / 2 := by
  rw [behaviorInfectious_def]
  set K := N * Imax
  have hK : 0 < K := mul_pos hN hImax
  set x := I + pe * IV
  have hid : K / 4 - (1 - x / K) * x = (x - K / 2) ^ 2 / K := by
    field_simp
    ring
  rw [← sub_eq_zero]
  constructor
  · intro h
    have h0 : (x - K / 2) ^ 2 / K = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | hK0
    · have hsub : x - K / 2 = 0 := sq_eq_zero_iff.mp h0
      linarith
    · exact False.elim (hK.ne' hK0)
  · intro hx
    have hsub : x - K / 2 = 0 := sub_eq_zero.mpr hx
    have h0 : K / 4 - (1 - x / K) * x = 0 := by rw [hid, hsub]; simp
    linarith

/-- Nonnegativity of `behaviorInfectious` whenever `0 ≤ I + p^e I^V ≤ N * I_max`. -/
theorem behaviorInfectious_nonneg {N Imax pe I IV : ℝ}
    (hN : 0 < N) (hImax : 0 < Imax) (h0 : 0 ≤ I + pe * IV) (hle : I + pe * IV ≤ N * Imax) :
    0 ≤ behaviorInfectious N Imax pe I IV := by
  rw [behaviorInfectious_def]
  have hK : 0 < N * Imax := mul_pos hN hImax
  have hfac : 0 ≤ 1 - (I + pe * IV) / (N * Imax) := sub_nonneg.mpr ((div_le_one hK).mpr hle)
  exact mul_nonneg hfac h0

/-- For `0 < N` and `0 < I_max`, `I^E(t) = 0` iff `I + p^e I^V = 0` or
`(I + p^e I^V) / N = I_max`. -/
theorem behaviorInfectious_eq_zero_iff {N Imax pe I IV : ℝ} (hN : 0 < N) (hImax : 0 < Imax) :
    behaviorInfectious N Imax pe I IV = 0 ↔ I + pe * IV = 0 ∨ I + pe * IV = N * Imax := by
  rw [behaviorInfectious_def, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    div_eq_one_iff_eq (mul_pos hN hImax).ne', or_comm]

/-! ### Piecewise administered vaccinations and discrete-time SEIR-V dynamics -/

/-- Piecewise administered vaccination rate `V^*(t)` (Equation (3), ), given
the last day `tStar` on which `W(t) > 0`: equals `V(t)` for `t < tStar`,
`W(t) - β(t) (W(t) / N) I^E(t)` at `t = tStar`, and `0` for `t > tStar`. -/
noncomputable def administeredVaxPiecewise (N : ℝ) (V W β IE : ℕ → ℝ) (tStar t : ℕ) : ℝ :=
  if t < tStar then V t
  else if t = tStar then W t - β t * (W t / N) * IE t
  else 0

lemma administeredVaxPiecewise_def (N : ℝ) (V W β IE : ℕ → ℝ) (tStar t : ℕ) :
    administeredVaxPiecewise N V W β IE tStar t =
      if t < tStar then V t
      else if t = tStar then W t - β t * (W t / N) * IE t
      else 0 := by rfl

/-- Equivalence between the piecewise definition of `V^*(t)` (Equation (3), )
and the minimum formula `min (W(t) - β(t) (W(t) / N) I^E(t)) V(t)` (Equation (11), )
when `W(t)` stays strictly above `V(t)` before `tStar`, is depleted at `tStar`, and vanishes for
`t > tStar` with nonnegative planned doses `V(t) ≥ 0`. -/
theorem administeredVaxPiecewise_eq_min {N : ℝ} {V W β IE : ℕ → ℝ} {tStar t : ℕ}
    (hlt : ∀ s < tStar, V s ≤ W s - β s * (W s / N) * IE s)
    (heq : W tStar - β tStar * (W tStar / N) * IE tStar ≤ V tStar)
    (hgt : ∀ s > tStar, W s = 0 ∧ 0 ≤ V s) :
    administeredVaxPiecewise N V W β IE tStar t =
      min (W t - β t * (W t / N) * IE t) (V t) := by
  rw [administeredVaxPiecewise_def]
  split_ifs with h1 h2
  · exact (min_eq_right (hlt t h1)).symm
  · subst h2
    exact (min_eq_left heq).symm
  · have h3 : t > tStar := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
    obtain ⟨hW0, hV0⟩ := hgt t h3
    simp [hW0, hV0]

/-- Single-area discrete-time trajectory solving the nine difference equations of the `SEIR-V`
model (Equation (4), ) over `t = 0, ..., T - 1` for area rates `p`, global rates
`q`, administered vaccinations `Vstar`, and time-varying infection rate `β`. -/
@[ext] structure SeirVDiscreteTrajectory (p : AreaRates) (q : EpidemicRates)
    (Vstar β : ℕ → ℝ) where
  /-- Eight-compartment headcount vector at day `t`. -/
  state : ℕ → CompartmentCounts
  /-- Willing unvaccinated susceptible headcount `W(t)` at day `t`. -/
  W : ℕ → ℝ
  /-- Effective infectious population `I^E(t)` at day `t`. -/
  IE : ℕ → ℝ
  /-- Behavioral equation (Equation (2), ) on `t < T`. -/
  IE_eq : ∀ t < q.T, IE t = behaviorInfectious p.N q.Imax q.pe (state t).I (state t).IV
  /-- Difference equation for `S(t + 1)`. -/
  step_S : ∀ t < q.T, (state (t + 1)).S =
    (state t).S - Vstar t - β t * ((state t).S / p.N) * IE t
  /-- Difference equation for `S^V(t + 1)`. -/
  step_SV : ∀ t < q.T, (state (t + 1)).SV =
    (state t).SV + Vstar t - q.pr * β t * ((state t).SV / p.N) * IE t
  /-- Difference equation for `E(t + 1)`. -/
  step_E : ∀ t < q.T, (state (t + 1)).E =
    (state t).E + β t * ((state t).S / p.N) * IE t - q.rI * (state t).E
  /-- Difference equation for `E^V(t + 1)`. -/
  step_EV : ∀ t < q.T, (state (t + 1)).EV =
    (state t).EV + q.pr * β t * ((state t).SV / p.N) * IE t - q.rI * (state t).EV
  /-- Difference equation for `I(t + 1)`. -/
  step_I : ∀ t < q.T, (state (t + 1)).I =
    (state t).I + q.rI * (state t).E - p.γ * (state t).I
  /-- Difference equation for `I^V(t + 1)`. -/
  step_IV : ∀ t < q.T, (state (t + 1)).IV =
    (state t).IV + q.rI * (state t).EV - p.γ * (state t).IV
  /-- Difference equation for `D(t + 1)`. -/
  step_D : ∀ t < q.T, (state (t + 1)).D =
    (state t).D + p.γ * q.pD * (state t).I + p.γ * q.pVD * (state t).IV
  /-- Difference equation for `R(t + 1)`. -/
  step_R : ∀ t < q.T, (state (t + 1)).R =
    (state t).R + p.γ * (1 - q.pD) * (state t).I + p.γ * (1 - q.pVD) * (state t).IV
  /-- Difference equation for `W(t + 1)`. -/
  step_W : ∀ t < q.T, W (t + 1) =
    W t - β t * (W t / p.N) * IE t - Vstar t

/-- Exact single-day population conservation along any discrete-time `SEIR-V` trajectory. -/
theorem SeirVDiscreteTrajectory.total_succ {p : AreaRates} {q : EpidemicRates} {Vstar β : ℕ → ℝ}
    (tr : SeirVDiscreteTrajectory p q Vstar β) {t : ℕ} (ht : t < q.T) :
    (tr.state (t + 1)).total = (tr.state t).total := by
  rw [CompartmentCounts.total_def, CompartmentCounts.total_def,
    tr.step_S t ht, tr.step_SV t ht, tr.step_E t ht, tr.step_EV t ht,
    tr.step_I t ht, tr.step_IV t ht, tr.step_D t ht, tr.step_R t ht]
  ring

/-- Exact horizon-wide population conservation: `(tr.state t).total = (tr.state 0).total` for all
`t ≤ q.T`. -/
theorem SeirVDiscreteTrajectory.totalPopulation_eq {p : AreaRates} {q : EpidemicRates}
    {Vstar β : ℕ → ℝ} (tr : SeirVDiscreteTrajectory p q Vstar β) :
    ∀ t ≤ q.T, (tr.state t).total = (tr.state 0).total := by
  intro t ht
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [tr.total_succ (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht)]

/-- Cumulative deaths `D(t)` are non-decreasing over `0 ≤ t₁ ≤ t₂ ≤ T` whenever `0 ≤ γ`,
`0 ≤ p^D`, `0 ≤ p_V^D`, and infectious counts are nonnegative. -/
theorem SeirVDiscreteTrajectory.monotone_D {p : AreaRates} {q : EpidemicRates} {Vstar β : ℕ → ℝ}
    (tr : SeirVDiscreteTrajectory p q Vstar β) (hγ : 0 ≤ p.γ) (hpD : 0 ≤ q.pD) (hpVD : 0 ≤ q.pVD)
    (hI : ∀ t < q.T, 0 ≤ (tr.state t).I ∧ 0 ≤ (tr.state t).IV)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ q.T) :
    (tr.state t₁).D ≤ (tr.state t₂).D := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hk : k < q.T := Nat.lt_of_succ_le ht₂
      have hprev : (tr.state t₁).D ≤ (tr.state k).D := ih (Nat.le_of_lt_succ hlt) hk.le
      have hstep : (tr.state k).D ≤ (tr.state (k + 1)).D := by
        rw [tr.step_D k hk]
        have h1 : 0 ≤ p.γ * q.pD * (tr.state k).I :=
          mul_nonneg (mul_nonneg hγ hpD) (hI k hk).1
        have h2 : 0 ≤ p.γ * q.pVD * (tr.state k).IV :=
          mul_nonneg (mul_nonneg hγ hpVD) (hI k hk).2
        linarith
      exact hprev.trans hstep

/-- Cumulative recoveries `R(t)` are non-decreasing over `0 ≤ t₁ ≤ t₂ ≤ T` whenever `0 ≤ γ`,
`p^D ≤ 1`, `p_V^D ≤ 1`, and infectious counts are nonnegative. -/
theorem SeirVDiscreteTrajectory.monotone_R {p : AreaRates} {q : EpidemicRates} {Vstar β : ℕ → ℝ}
    (tr : SeirVDiscreteTrajectory p q Vstar β) (hγ : 0 ≤ p.γ) (hpD : q.pD ≤ 1) (hpVD : q.pVD ≤ 1)
    (hI : ∀ t < q.T, 0 ≤ (tr.state t).I ∧ 0 ≤ (tr.state t).IV)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ q.T) :
    (tr.state t₁).R ≤ (tr.state t₂).R := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hk : k < q.T := Nat.lt_of_succ_le ht₂
      have hprev : (tr.state t₁).R ≤ (tr.state k).R := ih (Nat.le_of_lt_succ hlt) hk.le
      have hstep : (tr.state k).R ≤ (tr.state (k + 1)).R := by
        rw [tr.step_R k hk]
        have h1 : 0 ≤ p.γ * (1 - q.pD) * (tr.state k).I :=
          mul_nonneg (mul_nonneg hγ (sub_nonneg.mpr hpD)) (hI k hk).1
        have h2 : 0 ≤ p.γ * (1 - q.pVD) * (tr.state k).IV :=
          mul_nonneg (mul_nonneg hγ (sub_nonneg.mpr hpVD)) (hI k hk).2
        linarith
      exact hprev.trans hstep

/-- At the depletion day `tStar < T` in Equation (3), choosing
`V^*(tStar) = W(tStar) - β(tStar) (W(tStar) / N) I^E(tStar)` sets `W(tStar + 1) = 0`. -/
theorem SeirVDiscreteTrajectory.W_depletion_zero {p : AreaRates} {q : EpidemicRates}
    {Vstar β : ℕ → ℝ} (tr : SeirVDiscreteTrajectory p q Vstar β) {tStar : ℕ} (ht : tStar < q.T)
    (hV : Vstar tStar = tr.W tStar - β tStar * (tr.W tStar / p.N) * tr.IE tStar) :
    tr.W (tStar + 1) = 0 := by
  rw [tr.step_W tStar ht, hV]
  ring

/-- Intended-domain non-vacuity witness for `SeirVDiscreteTrajectory` on `baselineDonorArea` and
`baselineEpidemicRates` with active infections (`I(0) > 0`), active vaccination (`V^*(0) > 0`),
and strictly positive day-1 deaths and recoveries. -/
theorem exists_seirVDiscreteTrajectory_active :
    let q : EpidemicRates := { baselineEpidemicRates with T := 1 }
    let β : ℕ → ℝ := fun _ ↦ q.α0 * baselineDonorArea.χ
    let Vstar : ℕ → ℝ := fun _ ↦ 1500
    ∃ tr : SeirVDiscreteTrajectory baselineDonorArea q Vstar β,
      (tr.state 0).total = baselineDonorArea.N ∧
      (tr.state 0).nonneg ∧
      (tr.state 1).nonneg ∧
      0 < (tr.state 0).I ∧
      0 < tr.IE 0 ∧
      0 < (tr.state 1).D ∧
      0 < (tr.state 1).R ∧
      0 < tr.W 1 := by
  intro q β Vstar
  let x0 : CompartmentCounts :=
    { S := 99000, SV := 0, E := 500, EV := 0, I := 500, IV := 0, D := 0, R := 0 }
  let IE0 : ℝ := behaviorInfectious baselineDonorArea.N q.Imax q.pe x0.I x0.IV
  let inf0 : ℝ := β 0 * (x0.S / baselineDonorArea.N) * IE0
  let x1 : CompartmentCounts :=
    { S := x0.S - Vstar 0 - inf0
      SV := x0.SV + Vstar 0 - q.pr * β 0 * (x0.SV / baselineDonorArea.N) * IE0
      E := x0.E + inf0 - q.rI * x0.E
      EV := x0.EV + q.pr * β 0 * (x0.SV / baselineDonorArea.N) * IE0 - q.rI * x0.EV
      I := x0.I + q.rI * x0.E - baselineDonorArea.γ * x0.I
      IV := x0.IV + q.rI * x0.EV - baselineDonorArea.γ * x0.IV
      D := x0.D + baselineDonorArea.γ * q.pD * x0.I + baselineDonorArea.γ * q.pVD * x0.IV
      R := x0.R + baselineDonorArea.γ * (1 - q.pD) * x0.I +
        baselineDonorArea.γ * (1 - q.pVD) * x0.IV }
  let W0 : ℝ := 77000
  let W1 : ℝ := W0 - β 0 * (W0 / baselineDonorArea.N) * IE0 - Vstar 0
  let tr : SeirVDiscreteTrajectory baselineDonorArea q Vstar β :=
    { state := fun t ↦ if t = 0 then x0 else x1
      W := fun t ↦ if t = 0 then W0 else W1
      IE := fun _ ↦ IE0
      IE_eq := fun t ht ↦ by
        have ht0 : t = 0 := Nat.lt_one_iff.mp ht
        subst ht0; rfl
      step_S := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl
      step_SV := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl
      step_E := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl
      step_EV := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl
      step_I := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl
      step_IV := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl
      step_D := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl
      step_R := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl
      step_W := fun t ht ↦ by have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0; rfl }
  refine ⟨tr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [tr, x0, x1, IE0, inf0, W0, W1, q, β, Vstar,
    CompartmentCounts.total_def, CompartmentCounts.nonneg_iff,
    baselineDonorArea_def, baselineEpidemicRates_def, AreaRates.γ_def, behaviorInfectious_def]

end Papers.arxiv_2303_05917
