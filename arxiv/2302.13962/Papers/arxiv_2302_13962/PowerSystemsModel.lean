module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v2, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13962.Defs

/-!
# Power Systems Model: Day-Ahead, Ambiguity Set, and Intra-Day Formulation (Section 3)

This module formalizes the Section 3 (`powersystems_theory.tex`) power-system decision variables,
day-ahead scheduling problem (`Constr: fl1_define_Pfl`, `Constr: fl2_bounds_P_G`), renewable
capacity ambiguity set $\Omega(R)$ (`Eq: Def_Omega`) and its polytope representation, and the
intra-day adjustment constraints (11a)–(15g) (together with their continuous LP relaxation and
structured dispatch carrier `IntraDaySchedule`).

## Main declarations

- `Papers.arxiv_2302_13962.IsDayAheadFeasible`, `Papers.arxiv_2302_13962.dayAheadFeasibleSet`,
  `Papers.arxiv_2302_13962.dayAheadObj`: first-level day-ahead market clearing (9a), generator
  bounds (9b), and cost $G(x)$ (`powersystems_theory.tex:29-40`).
- `Papers.arxiv_2302_13962.IsPowerSystemAmbiguityMember`,
  `Papers.arxiv_2302_13962.powerSystemAmbiguitySet`,
  `Papers.arxiv_2302_13962.convex_powerSystemAmbiguitySet`,
  `Papers.arxiv_2302_13962.isBoxBounded_of_mem_powerSystemAmbiguitySet`,
  `Papers.arxiv_2302_13962.powerSystemAmbiguitySet_antitone_R`: second-level renewable capacity
  ambiguity set $\Omega$ (Eq. (10), `powersystems_theory.tex:44-47`) and its monotonicity wrt $R$.
- `Papers.arxiv_2302_13962.SatisfiesGenAndDGOutputConstraints`,
  `Papers.arxiv_2302_13962.SatisfiesOperationConstraints`,
  `Papers.arxiv_2302_13962.nodalNetOutflow`,
  `Papers.arxiv_2302_13962.SatisfiesDCPowerFlowConstraints`,
  `Papers.arxiv_2302_13962.SatisfiesBranchThermalConstraints`,
  `Papers.arxiv_2302_13962.storagePrevSoc`,
  `Papers.arxiv_2302_13962.SatisfiesStorageConstraints`,
  `Papers.arxiv_2302_13962.SatisfiesStorageLPRelaxConstraints`,
  `Papers.arxiv_2302_13962.IsIntraDayFeasible`,
  `Papers.arxiv_2302_13962.IsIntraDayLPFeasible`,
  `Papers.arxiv_2302_13962.IntraDaySchedule`,
  `Papers.arxiv_2302_13962.intraDayObj`: third-level intra-day adjustment constraints
  (11a)–(15g), their LP relaxation $0 \leq \mu_{ch}, \mu_{dch} \leq 1$, and cost $c^\top y$
  (`powersystems_theory.tex:49-110`).
- `Papers.arxiv_2302_13962.powerAmbiguityAΩ`, `Papers.arxiv_2302_13962.powerAmbiguityBΩ`,
  `Papers.arxiv_2302_13962.powerAmbiguitybΩ`,
  `Papers.arxiv_2302_13962.mem_powerSystemAmbiguitySet_iff_ambiguityPolytope`: explicit
  polytope representation of $\Omega(R)$ (`Eq: Def_Omega`).
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

/-! ### 1. Day-Ahead Scheduling, Ambiguity Set, and Intra-Day Adjustment Constraints -/

section PowerSystemModel

variable {B L N_G N_DG N_S T : Type*}

/-- First-level day-ahead scheduling feasibility (`Constr: fl1_define_Pfl`, Eq. (9a) and
`Constr: fl2_bounds_P_G`, Eq. (9b), `powersystems_theory.tex:30-37`). -/
def IsDayAheadFeasible [Fintype B] [Fintype N_G] [Fintype N_DG]
    (Pd : B → T → ℝ) (Pforecast : N_DG → T → ℝ) (PGmin PGmax : N_G → T → ℝ)
    (PG : N_G → T → ℝ) (Pfl : T → ℝ) : Prop :=
  (∀ t : T, Pfl t = (∑ b : B, Pd b t) - (∑ g : N_G, PG g t) - ∑ i : N_DG, Pforecast i t) ∧
    ∀ g : N_G, ∀ t : T, PGmin g t ≤ PG g t ∧ PG g t ≤ PGmax g t

lemma isDayAheadFeasible_iff [Fintype B] [Fintype N_G] [Fintype N_DG]
    {Pd : B → T → ℝ} {Pforecast : N_DG → T → ℝ} {PGmin PGmax : N_G → T → ℝ}
    {PG : N_G → T → ℝ} {Pfl : T → ℝ} :
    IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl ↔
      (∀ t : T, Pfl t = (∑ b : B, Pd b t) - (∑ g : N_G, PG g t) - ∑ i : N_DG, Pforecast i t) ∧
        ∀ g : N_G, ∀ t : T, PGmin g t ≤ PG g t ∧ PG g t ≤ PGmax g t := by rfl

/-- First-level feasible set $\mathcal{X} = \{(P_G, P_{fl}) : \text{(9a) and (9b)}\}$
(`powersystems_theory.tex:30`). -/
def dayAheadFeasibleSet [Fintype B] [Fintype N_G] [Fintype N_DG]
    (Pd : B → T → ℝ) (Pforecast : N_DG → T → ℝ) (PGmin PGmax : N_G → T → ℝ) :
    Set ((N_G → T → ℝ) × (T → ℝ)) :=
  {x | IsDayAheadFeasible Pd Pforecast PGmin PGmax x.1 x.2}

@[simp]
lemma mem_dayAheadFeasibleSet_iff [Fintype B] [Fintype N_G] [Fintype N_DG]
    {Pd : B → T → ℝ} {Pforecast : N_DG → T → ℝ} {PGmin PGmax : N_G → T → ℝ}
    {x : (N_G → T → ℝ) × (T → ℝ)} :
    x ∈ dayAheadFeasibleSet Pd Pforecast PGmin PGmax ↔
      IsDayAheadFeasible Pd Pforecast PGmin PGmax x.1 x.2 := by rfl

/-- First-level day-ahead objective function
$G(P_G, P_{fl}) = \sum_{g, t} (c_{G_g^t, 2} (P_{G_g}^t)^2 + c_{G_g^t, 1} P_{G_g}^t + c_{G_g^t, 0})
+ \sum_t p_{fl}^t P_{fl}^t$ (`powersystems_theory.tex:39`). -/
def dayAheadObj [Fintype N_G] [Fintype T]
    (cG2 cG1 cG0 : N_G → T → ℝ) (pfl : T → ℝ) (PG : N_G → T → ℝ) (Pfl : T → ℝ) : ℝ :=
  (∑ g : N_G, ∑ t : T, (cG2 g t * PG g t ^ 2 + cG1 g t * PG g t + cG0 g t)) +
    ∑ t : T, pfl t * Pfl t

lemma dayAheadObj_apply [Fintype N_G] [Fintype T]
    (cG2 cG1 cG0 : N_G → T → ℝ) (pfl : T → ℝ) (PG : N_G → T → ℝ) (Pfl : T → ℝ) :
    dayAheadObj cG2 cG1 cG0 pfl PG Pfl =
      (∑ g : N_G, ∑ t : T, (cG2 g t * PG g t ^ 2 + cG1 g t * PG g t + cG0 g t)) +
        ∑ t : T, pfl t * Pfl t := by rfl

/-- Membership predicate for the renewable generator capacity ambiguity set $\Omega$
(`Eq: Def_Omega`, Eq. (10), `powersystems_theory.tex:44-47`):
$0 \leq P_{DG_i, \max}^t \leq P_{i, t}^+$ for all $(i, t)$ and
$\sum_{i \in \mathcal{N}_{DG}} P_{DG_i, \max}^t \geq R \sum_{i \in \mathcal{N}_{DG}}
P_{DG_i, \text{forecast}}^t$ for all $t \in T$. -/
def IsPowerSystemAmbiguityMember [Fintype N_DG]
    (Pplus : N_DG → T → ℝ) (Pforecast : N_DG → T → ℝ) (R : ℝ) (PdgMax : N_DG → T → ℝ) : Prop :=
  (∀ i : N_DG, ∀ t : T, 0 ≤ PdgMax i t ∧ PdgMax i t ≤ Pplus i t) ∧
    ∀ t : T, R * (∑ i : N_DG, Pforecast i t) ≤ ∑ i : N_DG, PdgMax i t

lemma isPowerSystemAmbiguityMember_iff [Fintype N_DG]
    {Pplus : N_DG → T → ℝ} {Pforecast : N_DG → T → ℝ} {R : ℝ} {PdgMax : N_DG → T → ℝ} :
    IsPowerSystemAmbiguityMember Pplus Pforecast R PdgMax ↔
      (∀ i : N_DG, ∀ t : T, 0 ≤ PdgMax i t ∧ PdgMax i t ≤ Pplus i t) ∧
        ∀ t : T, R * (∑ i : N_DG, Pforecast i t) ≤ ∑ i : N_DG, PdgMax i t := by rfl

/-- The second-level renewable capacity ambiguity set $\Omega(R)$ (`Eq: Def_Omega`, Eq. (10),
`powersystems_theory.tex:44-47`). -/
def powerSystemAmbiguitySet [Fintype N_DG]
    (Pplus : N_DG → T → ℝ) (Pforecast : N_DG → T → ℝ) (R : ℝ) : Set (N_DG → T → ℝ) :=
  {PdgMax | IsPowerSystemAmbiguityMember Pplus Pforecast R PdgMax}

@[simp]
lemma mem_powerSystemAmbiguitySet_iff [Fintype N_DG]
    {Pplus : N_DG → T → ℝ} {Pforecast : N_DG → T → ℝ} {R : ℝ} {PdgMax : N_DG → T → ℝ} :
    PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      IsPowerSystemAmbiguityMember Pplus Pforecast R PdgMax := by rfl

/-- The renewable capacity ambiguity set $\Omega(R)$ is convex (`powersystems_theory.tex:44-47`). -/
theorem convex_powerSystemAmbiguitySet [Fintype N_DG]
    (Pplus : N_DG → T → ℝ) (Pforecast : N_DG → T → ℝ) (R : ℝ) :
    Convex ℝ (powerSystemAmbiguitySet Pplus Pforecast R) := by
  rintro h₁ ⟨hBox₁, hSum₁⟩ h₂ ⟨hBox₂, hSum₂⟩ a b ha hb hab
  refine ⟨fun i t ↦ ⟨add_nonneg (mul_nonneg ha (hBox₁ i t).1) (mul_nonneg hb (hBox₂ i t).1), ?_⟩,
    fun t ↦ ?_⟩
  · calc
      a * h₁ i t + b * h₂ i t ≤ a * Pplus i t + b * Pplus i t :=
        add_le_add (mul_le_mul_of_nonneg_left (hBox₁ i t).2 ha)
          (mul_le_mul_of_nonneg_left (hBox₂ i t).2 hb)
      _ = (a + b) * Pplus i t := by ring
      _ = Pplus i t := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      R * ∑ i : N_DG, Pforecast i t
        = a * (R * ∑ i : N_DG, Pforecast i t) + b * (R * ∑ i : N_DG, Pforecast i t) := by
          linear_combination R * (∑ i : N_DG, Pforecast i t) * hab.symm
      _ ≤ a * (∑ i : N_DG, h₁ i t) + b * (∑ i : N_DG, h₂ i t) :=
        add_le_add (mul_le_mul_of_nonneg_left (hSum₁ t) ha)
          (mul_le_mul_of_nonneg_left (hSum₂ t) hb)

/-- Every $P_{DG, \max} \in \Omega(R)$ is box-bounded between $0$ and $P^+$ at each time step $t$
(`powersystems_theory.tex:45,131`). -/
theorem isBoxBounded_of_mem_powerSystemAmbiguitySet [Fintype N_DG]
    {Pplus Pforecast PdgMax : N_DG → T → ℝ} {R : ℝ}
    (hmem : PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R) (t : T) :
    IsBoxBounded (fun _ : N_DG ↦ 0) (fun i : N_DG ↦ Pplus i t) (fun i : N_DG ↦ PdgMax i t) := by
  rw [isBoxBounded_iff]
  exact fun i ↦ hmem.1 i t

/-- Increasing the forecast-accuracy parameter $R$ shrinks the ambiguity set $\Omega(R)$ when total
forecast renewable generation is nonnegative (`powersystems_theory.tex:45`,
`computational_results.tex:46-88`). -/
theorem powerSystemAmbiguitySet_antitone_R [Fintype N_DG]
    (Pplus Pforecast : N_DG → T → ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (hForecast : ∀ t : T, 0 ≤ ∑ i : N_DG, Pforecast i t) :
    powerSystemAmbiguitySet Pplus Pforecast R₂ ⊆ powerSystemAmbiguitySet Pplus Pforecast R₁ :=
  fun _ ⟨hBox, hSum⟩ ↦ ⟨hBox, fun t ↦ le_trans (mul_le_mul_of_nonneg_right hR (hForecast t))
    (hSum t)⟩

/-- Constraint family 1: generator and distributed generator output and intra-day market-clearing
constraints (11a)–(11e) (`Constr: adjust_fossil_fuel_generators`..
`Constr: second_level_market_clearing`, `powersystems_theory.tex:55-63`). -/
def SatisfiesGenAndDGOutputConstraints [Fintype N_G] [Fintype N_DG] [Fintype N_S]
    (PG PGmin PGmax : N_G → T → ℝ) (Pfl : T → ℝ) (Pforecast PdgMin PdgMax : N_DG → T → ℝ)
    (PGreg PGplus PGminus : N_G → T → ℝ) (Pdg PdgPlus PdgMinus : N_DG → T → ℝ)
    (Psl : T → ℝ) (Pch Pdch : N_S → T → ℝ) : Prop :=
  (∀ g : N_G, ∀ t : T, PGreg g t = PG g t + PGplus g t + PGminus g t) ∧
    (∀ g : N_G, ∀ t : T, PGmin g t ≤ PGreg g t ∧ PGreg g t ≤ PGmax g t) ∧
    (∀ i : N_DG, ∀ t : T, Pdg i t = Pforecast i t + PdgPlus i t + PdgMinus i t) ∧
    (∀ i : N_DG, ∀ t : T, PdgMin i t ≤ Pdg i t ∧ Pdg i t ≤ PdgMax i t) ∧
    ∀ t : T, Psl t - Pfl t = -(∑ g : N_G, (PGplus g t + PGminus g t)) -
      (∑ i : N_DG, (PdgPlus i t + PdgMinus i t)) - ∑ s : N_S, (Pdch s t - Pch s t)

lemma satisfiesGenAndDGOutputConstraints_iff [Fintype N_G] [Fintype N_DG] [Fintype N_S]
    {PG PGmin PGmax : N_G → T → ℝ} {Pfl : T → ℝ} {Pforecast PdgMin PdgMax : N_DG → T → ℝ}
    {PGreg PGplus PGminus : N_G → T → ℝ} {Pdg PdgPlus PdgMinus : N_DG → T → ℝ}
    {Psl : T → ℝ} {Pch Pdch : N_S → T → ℝ} :
    SatisfiesGenAndDGOutputConstraints PG PGmin PGmax Pfl Pforecast PdgMin PdgMax
        PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch ↔
      (∀ g : N_G, ∀ t : T, PGreg g t = PG g t + PGplus g t + PGminus g t) ∧
        (∀ g : N_G, ∀ t : T, PGmin g t ≤ PGreg g t ∧ PGreg g t ≤ PGmax g t) ∧
        (∀ i : N_DG, ∀ t : T, Pdg i t = Pforecast i t + PdgPlus i t + PdgMinus i t) ∧
        (∀ i : N_DG, ∀ t : T, PdgMin i t ≤ Pdg i t ∧ Pdg i t ≤ PdgMax i t) ∧
        ∀ t : T, Psl t - Pfl t = -(∑ g : N_G, (PGplus g t + PGminus g t)) -
          (∑ i : N_DG, (PdgPlus i t + PdgMinus i t)) - ∑ s : N_S, (Pdch s t - Pch s t) := by rfl

/-- Constraint family 2: upward and downward generator regulation sign and capacity bounds
(12a)–(12d) (`Constr: pg1`..`Constr: pg4`, `powersystems_theory.tex:66-75`). -/
def SatisfiesOperationConstraints
    (PGplusMax PGminusMin : N_G → T → ℝ)
    (PGplus PGminus : N_G → T → ℝ) (PdgPlus PdgMinus : N_DG → T → ℝ) : Prop :=
  (∀ g : N_G, ∀ t : T, 0 ≤ PGplus g t ∧ PGplus g t ≤ PGplusMax g t) ∧
    (∀ g : N_G, ∀ t : T, PGminusMin g t ≤ PGminus g t ∧ PGminus g t ≤ 0) ∧
    (∀ i : N_DG, ∀ t : T, 0 ≤ PdgPlus i t) ∧
    ∀ i : N_DG, ∀ t : T, PdgMinus i t ≤ 0

lemma satisfiesOperationConstraints_iff
    {PGplusMax PGminusMin : N_G → T → ℝ}
    {PGplus PGminus : N_G → T → ℝ} {PdgPlus PdgMinus : N_DG → T → ℝ} :
    SatisfiesOperationConstraints PGplusMax PGminusMin PGplus PGminus PdgPlus PdgMinus ↔
      (∀ g : N_G, ∀ t : T, 0 ≤ PGplus g t ∧ PGplus g t ≤ PGplusMax g t) ∧
        (∀ g : N_G, ∀ t : T, PGminusMin g t ≤ PGminus g t ∧ PGminus g t ≤ 0) ∧
        (∀ i : N_DG, ∀ t : T, 0 ≤ PdgPlus i t) ∧
        ∀ i : N_DG, ∀ t : T, PdgMinus i t ≤ 0 := by rfl

/-- Net active branch flow $\sum_{l \in \delta(k)} p_{kl}^t$ leaving bus $k \in \mathcal{B}$ at time
$t \in T$ (`powersystems_theory.tex:79-80`). -/
def nodalNetOutflow [Fintype L] [DecidableEq B]
    (src dst : L → B) (pBranch : L → T → ℝ) (k : B) (t : T) : ℝ :=
  (∑ e : L, if src e = k then pBranch e t else 0) -
    ∑ e : L, if dst e = k then pBranch e t else 0

lemma nodalNetOutflow_apply [Fintype L] [DecidableEq B]
    (src dst : L → B) (pBranch : L → T → ℝ) (k : B) (t : T) :
    nodalNetOutflow src dst pBranch k t =
      (∑ e : L, if src e = k then pBranch e t else 0) -
        ∑ e : L, if dst e = k then pBranch e t else 0 := by rfl

/-- Constraint family 3: DC power flow nodal balance at non-root buses (13a), root bus (13b), and
branch phase-angle equation (13c) with positive line reactance $x_e > 0$
(`Constr: power_flow1`, `Constr: power_flow2`, `Constr:branch_power_balance`,
`powersystems_theory.tex:76-83`). -/
def SatisfiesDCPowerFlowConstraints [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L]
    [DecidableEq B]
    (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance : L → ℝ) (Pd : B → T → ℝ)
    (PGreg : N_G → T → ℝ) (Pdg : N_DG → T → ℝ) (Pch Pdch : N_S → T → ℝ)
    (Psl : T → ℝ) (pBranch : L → T → ℝ) (θ : B → T → ℝ) : Prop :=
  (∀ k : B, k ≠ rootBus → ∀ t : T,
    (∑ g : N_G, if genBus g = k then PGreg g t else 0) +
      (∑ i : N_DG, if dgBus i = k then Pdg i t else 0) +
      (∑ s : N_S, if storageBus s = k then Pdch s t - Pch s t else 0) -
      Pd k t = nodalNetOutflow src dst pBranch k t) ∧
  (∀ t : T,
    (∑ g : N_G, if genBus g = rootBus then PGreg g t else 0) +
      (∑ i : N_DG, if dgBus i = rootBus then Pdg i t else 0) +
      (∑ s : N_S, if storageBus s = rootBus then Pdch s t - Pch s t else 0) +
      Psl t - Pd rootBus t = nodalNetOutflow src dst pBranch rootBus t) ∧
  ∀ e : L, 0 < reactance e ∧
    ∀ t : T, pBranch e t = (1 / reactance e) * (θ (src e) t - θ (dst e) t)

lemma satisfiesDCPowerFlowConstraints_iff [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L]
    [DecidableEq B]
    {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
    {src dst : L → B} {reactance : L → ℝ} {Pd : B → T → ℝ}
    {PGreg : N_G → T → ℝ} {Pdg : N_DG → T → ℝ} {Pch Pdch : N_S → T → ℝ}
    {Psl : T → ℝ} {pBranch : L → T → ℝ} {θ : B → T → ℝ} :
    SatisfiesDCPowerFlowConstraints rootBus genBus dgBus storageBus src dst reactance Pd
        PGreg Pdg Pch Pdch Psl pBranch θ ↔
      (∀ k : B, k ≠ rootBus → ∀ t : T,
        (∑ g : N_G, if genBus g = k then PGreg g t else 0) +
          (∑ i : N_DG, if dgBus i = k then Pdg i t else 0) +
          (∑ s : N_S, if storageBus s = k then Pdch s t - Pch s t else 0) -
          Pd k t = nodalNetOutflow src dst pBranch k t) ∧
      (∀ t : T,
        (∑ g : N_G, if genBus g = rootBus then PGreg g t else 0) +
          (∑ i : N_DG, if dgBus i = rootBus then Pdg i t else 0) +
          (∑ s : N_S, if storageBus s = rootBus then Pdch s t - Pch s t else 0) +
          Psl t - Pd rootBus t = nodalNetOutflow src dst pBranch rootBus t) ∧
      ∀ e : L, 0 < reactance e ∧
        ∀ t : T, pBranch e t = (1 / reactance e) * (θ (src e) t - θ (dst e) t) := by rfl

/-- Constraint family 4: branch thermal capacity limits $-s_{e, \max} \leq p_e^t \leq s_{e, \max}$
(Eq. (14a), `powersystems_theory.tex:84-89`). -/
def SatisfiesBranchThermalConstraints (sMax : L → ℝ) (pBranch : L → T → ℝ) : Prop :=
  ∀ e : L, ∀ t : T, -sMax e ≤ pBranch e t ∧ pBranch e t ≤ sMax e

lemma satisfiesBranchThermalConstraints_iff {sMax : L → ℝ} {pBranch : L → T → ℝ} :
    SatisfiesBranchThermalConstraints sMax pBranch ↔
      ∀ e : L, ∀ t : T, -sMax e ≤ pBranch e t ∧ pBranch e t ≤ sMax e := by rfl

/-- Previous-period state of charge $\mathrm{soc}_s^{t-1}$ on the discrete time horizon `Fin nT`:
equal to the initial state of charge $\mathrm{soc}^{\mathrm{init}}_s$ at $t = 0$ and
$\mathrm{soc}_s^{t-1}$ for $t > 0$ (`powersystems_theory.tex:94`). -/
def storagePrevSoc {nT : ℕ} (socInit : N_S → ℝ) (soc : N_S → Fin nT → ℝ)
    (s : N_S) (t : Fin nT) : ℝ :=
  if 0 < t.val then soc s ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  else socInit s

lemma storagePrevSoc_def {nT : ℕ} (socInit : N_S → ℝ) (soc : N_S → Fin nT → ℝ)
    (s : N_S) (t : Fin nT) :
    storagePrevSoc socInit soc s t =
      if 0 < t.val then soc s ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      else socInit s := by rfl

@[simp]
lemma storagePrevSoc_zero {nT : ℕ} (socInit : N_S → ℝ) (soc : N_S → Fin nT → ℝ)
    (s : N_S) (h : 0 < nT) :
    storagePrevSoc socInit soc s ⟨0, h⟩ = socInit s := by
  simp [storagePrevSoc]

@[simp]
lemma storagePrevSoc_succ {nT : ℕ} (socInit : N_S → ℝ) (soc : N_S → Fin nT → ℝ)
    (s : N_S) (k : ℕ) (h : k + 1 < nT) :
    storagePrevSoc socInit soc s ⟨k + 1, h⟩ = soc s ⟨k, Nat.lt_of_succ_lt h⟩ := by
  simp [storagePrevSoc]

/-- Constraint family 5: battery storage state-of-charge dynamics and binary charging/discharging
switching constraints (15a)–(15g) on discrete horizon `Fin nT` with initial state of charge
$\mathrm{soc}^{\mathrm{init}}$ and positive storage capacity $E_s > 0$
(`Constr:soc1`..`Constr: mu_bound`, `powersystems_theory.tex:90-102`). -/
def SatisfiesStorageConstraints {nT : ℕ}
    (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (soc Pch Pdch μch μdch : N_S → Fin nT → ℝ) : Prop :=
  (∀ s : N_S, 0 < E s) ∧
    (∀ s : N_S, ∀ t : Fin nT, socMin s t ≤ soc s t ∧ soc s t ≤ socMax s t) ∧
    (∀ s : N_S, ∀ t : Fin nT,
      soc s t = storagePrevSoc socInit soc s t + ((Pch s t - Pdch s t) / E s) * ΔT) ∧
    (∀ s : N_S, ∀ t : Fin nT, 0 ≤ Pch s t ∧ 0 ≤ Pdch s t) ∧
    (∀ s : N_S, ∀ t : Fin nT, IsBinary (μch s t) ∧ IsBinary (μdch s t)) ∧
    (∀ s : N_S, ∀ t : Fin nT,
      μch s t * PchMin s t ≤ Pch s t ∧ Pch s t ≤ μch s t * PchMax s t) ∧
    (∀ s : N_S, ∀ t : Fin nT,
      μdch s t * PdchMin s t ≤ Pdch s t ∧ Pdch s t ≤ μdch s t * PdchMax s t) ∧
    ∀ s : N_S, ∀ t : Fin nT, μch s t + μdch s t ≤ 1

lemma satisfiesStorageConstraints_iff {nT : ℕ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {soc Pch Pdch μch μdch : N_S → Fin nT → ℝ} :
    SatisfiesStorageConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
        soc Pch Pdch μch μdch ↔
      (∀ s : N_S, 0 < E s) ∧
        (∀ s : N_S, ∀ t : Fin nT, socMin s t ≤ soc s t ∧ soc s t ≤ socMax s t) ∧
        (∀ s : N_S, ∀ t : Fin nT,
          soc s t = storagePrevSoc socInit soc s t + ((Pch s t - Pdch s t) / E s) * ΔT) ∧
        (∀ s : N_S, ∀ t : Fin nT, 0 ≤ Pch s t ∧ 0 ≤ Pdch s t) ∧
        (∀ s : N_S, ∀ t : Fin nT, IsBinary (μch s t) ∧ IsBinary (μdch s t)) ∧
        (∀ s : N_S, ∀ t : Fin nT,
          μch s t * PchMin s t ≤ Pch s t ∧ Pch s t ≤ μch s t * PchMax s t) ∧
        (∀ s : N_S, ∀ t : Fin nT,
          μdch s t * PdchMin s t ≤ Pdch s t ∧ Pdch s t ≤ μdch s t * PdchMax s t) ∧
        ∀ s : N_S, ∀ t : Fin nT, μch s t + μdch s t ≤ 1 := by rfl

/-- Continuous LP relaxation of the battery storage constraints (15a)–(15g), relaxing the binary
integrality (15d) to $0 \leq \mu_{ch, s}^t, \mu_{dch, s}^t \leq 1$
(`powersystems_theory.tex:90-102,249`). -/
def SatisfiesStorageLPRelaxConstraints {nT : ℕ}
    (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (soc Pch Pdch μch μdch : N_S → Fin nT → ℝ) : Prop :=
  (∀ s : N_S, 0 < E s) ∧
    (∀ s : N_S, ∀ t : Fin nT, socMin s t ≤ soc s t ∧ soc s t ≤ socMax s t) ∧
    (∀ s : N_S, ∀ t : Fin nT,
      soc s t = storagePrevSoc socInit soc s t + ((Pch s t - Pdch s t) / E s) * ΔT) ∧
    (∀ s : N_S, ∀ t : Fin nT, 0 ≤ Pch s t ∧ 0 ≤ Pdch s t) ∧
    (∀ s : N_S, ∀ t : Fin nT, (0 ≤ μch s t ∧ μch s t ≤ 1) ∧ (0 ≤ μdch s t ∧ μdch s t ≤ 1)) ∧
    (∀ s : N_S, ∀ t : Fin nT,
      μch s t * PchMin s t ≤ Pch s t ∧ Pch s t ≤ μch s t * PchMax s t) ∧
    (∀ s : N_S, ∀ t : Fin nT,
      μdch s t * PdchMin s t ≤ Pdch s t ∧ Pdch s t ≤ μdch s t * PdchMax s t) ∧
    ∀ s : N_S, ∀ t : Fin nT, μch s t + μdch s t ≤ 1

lemma satisfiesStorageLPRelaxConstraints_iff {nT : ℕ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {soc Pch Pdch μch μdch : N_S → Fin nT → ℝ} :
    SatisfiesStorageLPRelaxConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
        soc Pch Pdch μch μdch ↔
      (∀ s : N_S, 0 < E s) ∧
        (∀ s : N_S, ∀ t : Fin nT, socMin s t ≤ soc s t ∧ soc s t ≤ socMax s t) ∧
        (∀ s : N_S, ∀ t : Fin nT,
          soc s t = storagePrevSoc socInit soc s t + ((Pch s t - Pdch s t) / E s) * ΔT) ∧
        (∀ s : N_S, ∀ t : Fin nT, 0 ≤ Pch s t ∧ 0 ≤ Pdch s t) ∧
        (∀ s : N_S, ∀ t : Fin nT, (0 ≤ μch s t ∧ μch s t ≤ 1) ∧ (0 ≤ μdch s t ∧ μdch s t ≤ 1)) ∧
        (∀ s : N_S, ∀ t : Fin nT,
          μch s t * PchMin s t ≤ Pch s t ∧ Pch s t ≤ μch s t * PchMax s t) ∧
        (∀ s : N_S, ∀ t : Fin nT,
          μdch s t * PdchMin s t ≤ Pdch s t ∧ Pdch s t ≤ μdch s t * PdchMax s t) ∧
        ∀ s : N_S, ∀ t : Fin nT, μch s t + μdch s t ≤ 1 := by rfl

theorem SatisfiesStorageConstraints.to_lpRelax {nT : ℕ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {soc Pch Pdch μch μdch : N_S → Fin nT → ℝ}
    (h : SatisfiesStorageConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
      soc Pch Pdch μch μdch) :
    SatisfiesStorageLPRelaxConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
      soc Pch Pdch μch μdch := by
  rcases h with ⟨hE, hSoc, hDyn, hNonneg, hBin, hCh, hDch, hSum⟩
  exact ⟨hE, hSoc, hDyn, hNonneg, fun s t ↦
    ⟨⟨(hBin s t).1.nonneg, (hBin s t).1.le_one⟩, ⟨(hBin s t).2.nonneg, (hBin s t).2.le_one⟩⟩,
    hCh, hDch, hSum⟩

/-- Complete third-level intra-day adjustment feasibility predicate $\mathcal{Y}(x, h)$ on discrete
horizon `Fin nT` combining (11a)–(15g) (`powersystems_theory.tex:50-103`). -/
def IsIntraDayFeasible {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
    (PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ)
    (Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ)
    (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (PGreg PGplus PGminus : N_G → Fin nT → ℝ) (Pdg PdgPlus PdgMinus : N_DG → Fin nT → ℝ)
    (Psl : Fin nT → ℝ) (Pch Pdch soc μch μdch : N_S → Fin nT → ℝ)
    (pBranch : L → Fin nT → ℝ) (θ : B → Fin nT → ℝ) : Prop :=
  SatisfiesGenAndDGOutputConstraints PG PGmin PGmax Pfl Pforecast PdgMin PdgMax
      PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch ∧
    SatisfiesOperationConstraints PGplusMax PGminusMin PGplus PGminus PdgPlus PdgMinus ∧
    SatisfiesDCPowerFlowConstraints rootBus genBus dgBus storageBus src dst reactance Pd
      PGreg Pdg Pch Pdch Psl pBranch θ ∧
    SatisfiesBranchThermalConstraints sMax pBranch ∧
    SatisfiesStorageConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
      soc Pch Pdch μch μdch

lemma isIntraDayFeasible_iff {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
    {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
    {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
    {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {PGreg PGplus PGminus : N_G → Fin nT → ℝ} {Pdg PdgPlus PdgMinus : N_DG → Fin nT → ℝ}
    {Psl : Fin nT → ℝ} {Pch Pdch soc μch μdch : N_S → Fin nT → ℝ}
    {pBranch : L → Fin nT → ℝ} {θ : B → Fin nT → ℝ} :
    IsIntraDayFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
        PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
        socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
        PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch soc μch μdch pBranch θ ↔
      SatisfiesGenAndDGOutputConstraints PG PGmin PGmax Pfl Pforecast PdgMin PdgMax
          PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch ∧
        SatisfiesOperationConstraints PGplusMax PGminusMin PGplus PGminus PdgPlus PdgMinus ∧
        SatisfiesDCPowerFlowConstraints rootBus genBus dgBus storageBus src dst reactance Pd
          PGreg Pdg Pch Pdch Psl pBranch θ ∧
        SatisfiesBranchThermalConstraints sMax pBranch ∧
        SatisfiesStorageConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
          soc Pch Pdch μch μdch := by rfl

/-- Continuous LP relaxation of `IsIntraDayFeasible`, relaxing $\mu_{ch}, \mu_{dch} \in \{0, 1\}$
to $[0, 1]$ (`powersystems_theory.tex:249`). -/
def IsIntraDayLPFeasible {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
    (PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ)
    (Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ)
    (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (PGreg PGplus PGminus : N_G → Fin nT → ℝ) (Pdg PdgPlus PdgMinus : N_DG → Fin nT → ℝ)
    (Psl : Fin nT → ℝ) (Pch Pdch soc μch μdch : N_S → Fin nT → ℝ)
    (pBranch : L → Fin nT → ℝ) (θ : B → Fin nT → ℝ) : Prop :=
  SatisfiesGenAndDGOutputConstraints PG PGmin PGmax Pfl Pforecast PdgMin PdgMax
      PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch ∧
    SatisfiesOperationConstraints PGplusMax PGminusMin PGplus PGminus PdgPlus PdgMinus ∧
    SatisfiesDCPowerFlowConstraints rootBus genBus dgBus storageBus src dst reactance Pd
      PGreg Pdg Pch Pdch Psl pBranch θ ∧
    SatisfiesBranchThermalConstraints sMax pBranch ∧
    SatisfiesStorageLPRelaxConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
      soc Pch Pdch μch μdch

lemma isIntraDayLPFeasible_iff {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
    {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
    {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
    {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {PGreg PGplus PGminus : N_G → Fin nT → ℝ} {Pdg PdgPlus PdgMinus : N_DG → Fin nT → ℝ}
    {Psl : Fin nT → ℝ} {Pch Pdch soc μch μdch : N_S → Fin nT → ℝ}
    {pBranch : L → Fin nT → ℝ} {θ : B → Fin nT → ℝ} :
    IsIntraDayLPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
        PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
        socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
        PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch soc μch μdch pBranch θ ↔
      SatisfiesGenAndDGOutputConstraints PG PGmin PGmax Pfl Pforecast PdgMin PdgMax
          PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch ∧
        SatisfiesOperationConstraints PGplusMax PGminusMin PGplus PGminus PdgPlus PdgMinus ∧
        SatisfiesDCPowerFlowConstraints rootBus genBus dgBus storageBus src dst reactance Pd
          PGreg Pdg Pch Pdch Psl pBranch θ ∧
        SatisfiesBranchThermalConstraints sMax pBranch ∧
        SatisfiesStorageLPRelaxConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
          soc Pch Pdch μch μdch := by rfl

theorem IsIntraDayFeasible.to_isIntraDayLPFeasible {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
    {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
    {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
    {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {PGreg PGplus PGminus : N_G → Fin nT → ℝ} {Pdg PdgPlus PdgMinus : N_DG → Fin nT → ℝ}
    {Psl : Fin nT → ℝ} {Pch Pdch soc μch μdch : N_S → Fin nT → ℝ}
    {pBranch : L → Fin nT → ℝ} {θ : B → Fin nT → ℝ}
    (h : IsIntraDayFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
      PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
      socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
      PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch soc μch μdch pBranch θ) :
    IsIntraDayLPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
      PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
      socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
      PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch soc μch μdch pBranch θ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.to_lpRelax⟩

theorem isIntraDayFeasible_iff_lpFeasible_and_binary {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
    {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
    {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
    {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {PGreg PGplus PGminus : N_G → Fin nT → ℝ} {Pdg PdgPlus PdgMinus : N_DG → Fin nT → ℝ}
    {Psl : Fin nT → ℝ} {Pch Pdch soc μch μdch : N_S → Fin nT → ℝ}
    {pBranch : L → Fin nT → ℝ} {θ : B → Fin nT → ℝ} :
    IsIntraDayFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
        PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
        socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
        PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch soc μch μdch pBranch θ ↔
      IsIntraDayLPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
          PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
          socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
          PGreg PGplus PGminus Pdg PdgPlus PdgMinus Psl Pch Pdch soc μch μdch pBranch θ ∧
        ∀ s : N_S, ∀ t : Fin nT, IsBinary (μch s t) ∧ IsBinary (μdch s t) := by
  constructor
  · intro h
    exact ⟨h.to_isIntraDayLPFeasible, h.2.2.2.2.2.2.2.2.1⟩
  · rintro ⟨hLP, hBin⟩
    rcases hLP with ⟨hGen, hOp, hFlow, hTherm, hE, hSoc, hDyn, hNonneg, _, hCh, hDch, hSum⟩
    exact ⟨hGen, hOp, hFlow, hTherm, hE, hSoc, hDyn, hNonneg, hBin, hCh, hDch, hSum⟩

/-- Third-level intra-day adjustment objective function $c^\top y$ (`powersystems_theory.tex:107`):
$\sum_{t \in T} \left(\sum_{g \in \mathcal{N}_G} (r_g^{+, t} P_{G_g}^{+, t} +
r_g^{-, t} P_{G_g}^{-, t}) + p_{sl}^t (P_{sl}^t - P_{fl}^t) +
\sum_{i \in \mathcal{N}_{DG}} (f_i^+ P_{DG_i}^{t, +} + f_i^- P_{DG_i}^{t, -})\right)$. -/
def intraDayObj [Fintype N_G] [Fintype N_DG] [Fintype T]
    (rPlus rMinus : N_G → T → ℝ) (psl Pfl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (PGplus PGminus : N_G → T → ℝ) (Psl : T → ℝ) (PdgPlus PdgMinus : N_DG → T → ℝ) : ℝ :=
  ∑ t : T, ((∑ g : N_G, (rPlus g t * PGplus g t + rMinus g t * PGminus g t)) +
    psl t * (Psl t - Pfl t) + ∑ i : N_DG, (fPlus i * PdgPlus i t + fMinus i * PdgMinus i t))

lemma intraDayObj_apply [Fintype N_G] [Fintype N_DG] [Fintype T]
    (rPlus rMinus : N_G → T → ℝ) (psl Pfl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (PGplus PGminus : N_G → T → ℝ) (Psl : T → ℝ) (PdgPlus PdgMinus : N_DG → T → ℝ) :
    intraDayObj rPlus rMinus psl Pfl fPlus fMinus PGplus PGminus Psl PdgPlus PdgMinus =
      ∑ t : T, ((∑ g : N_G, (rPlus g t * PGplus g t + rMinus g t * PGminus g t)) +
        psl t * (Psl t - Pfl t) +
        ∑ i : N_DG, (fPlus i * PdgPlus i t + fMinus i * PdgMinus i t)) := by rfl

/-- Bundled third-level intra-day dispatch vector $y$ (`powersystems_theory.tex:49`) on discrete
time horizon `Fin nT`. -/
@[ext]
structure IntraDaySchedule (N_G N_DG N_S L B : Type*) (nT : ℕ) where
  /-- Adjusted conventional generator outputs $P_{G, \mathrm{reg}}$. -/
  PGreg : N_G → Fin nT → ℝ
  /-- Upward conventional generator adjustments $P_G^+$. -/
  PGplus : N_G → Fin nT → ℝ
  /-- Downward conventional generator adjustments $P_G^-$. -/
  PGminus : N_G → Fin nT → ℝ
  /-- Adjusted distributed generator outputs $P_{DG}$. -/
  Pdg : N_DG → Fin nT → ℝ
  /-- Upward distributed generator deviations $P_{DG}^+$. -/
  PdgPlus : N_DG → Fin nT → ℝ
  /-- Downward distributed generator deviations $P_{DG}^-$. -/
  PdgMinus : N_DG → Fin nT → ℝ
  /-- Intra-day market power trades $P_{sl}$. -/
  Psl : Fin nT → ℝ
  /-- Battery charging power $P_{ch}$. -/
  Pch : N_S → Fin nT → ℝ
  /-- Battery discharging power $P_{dch}$. -/
  Pdch : N_S → Fin nT → ℝ
  /-- Battery state of charge $\mathrm{soc}$. -/
  soc : N_S → Fin nT → ℝ
  /-- Binary charging indicators $\mu_{ch}$. -/
  μch : N_S → Fin nT → ℝ
  /-- Binary discharging indicators $\mu_{dch}$. -/
  μdch : N_S → Fin nT → ℝ
  /-- Branch active power flows $p_{kl}$. -/
  pBranch : L → Fin nT → ℝ
  /-- Nodal phase angles $\theta$. -/
  θ : B → Fin nT → ℝ

/-- Feasibility of a bundled `IntraDaySchedule` under the Section 3 MIP constraints
(11a)–(15g). -/
def IntraDaySchedule.Feasible {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
    (PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ)
    (Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ)
    (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (z : IntraDaySchedule N_G N_DG N_S L B nT) : Prop :=
  IsIntraDayFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
    PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
    socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
    z.PGreg z.PGplus z.PGminus z.Pdg z.PdgPlus z.PdgMinus z.Psl z.Pch z.Pdch z.soc
    z.μch z.μdch z.pBranch z.θ

/-- Feasibility of a bundled `IntraDaySchedule` under the continuous LP relaxation (replacing
(15d) with $0 \leq \mu_{ch}, \mu_{dch} \leq 1$). -/
def IntraDaySchedule.LPFeasible {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
    (PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ)
    (Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ)
    (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (z : IntraDaySchedule N_G N_DG N_S L B nT) : Prop :=
  IsIntraDayLPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
    PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
    socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
    z.PGreg z.PGplus z.PGminus z.Pdg z.PdgPlus z.PdgMinus z.Psl z.Pch z.Pdch z.soc
    z.μch z.μdch z.pBranch z.θ

/-- Intra-day cost $c^\top y$ of a bundled `IntraDaySchedule`. -/
def IntraDaySchedule.obj {nT : ℕ} [Fintype N_G] [Fintype N_DG]
    (rPlus rMinus : N_G → Fin nT → ℝ) (psl Pfl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ)
    (z : IntraDaySchedule N_G N_DG N_S L B nT) : ℝ :=
  intraDayObj rPlus rMinus psl Pfl fPlus fMinus z.PGplus z.PGminus z.Psl z.PdgPlus z.PdgMinus

@[simp]
lemma IntraDaySchedule.feasible_iff {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
    {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
    {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
    {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {z : IntraDaySchedule N_G N_DG N_S L B nT} :
    z.Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
        PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
        socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax ↔
      IsIntraDayFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
        PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
        socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
        z.PGreg z.PGplus z.PGminus z.Pdg z.PdgPlus z.PdgMinus z.Psl z.Pch z.Pdch z.soc
        z.μch z.μdch z.pBranch z.θ := by rfl

@[simp]
lemma IntraDaySchedule.lpFeasible_iff {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
    {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
    {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
    {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
    {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {z : IntraDaySchedule N_G N_DG N_S L B nT} :
    z.LPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
        PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
        socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax ↔
      IsIntraDayLPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
        PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
        socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
        z.PGreg z.PGplus z.PGminus z.Pdg z.PdgPlus z.PdgMinus z.Psl z.Pch z.Pdch z.soc
        z.μch z.μdch z.pBranch z.θ := by rfl

@[simp]
lemma IntraDaySchedule.obj_apply {nT : ℕ} [Fintype N_G] [Fintype N_DG]
    (rPlus rMinus : N_G → Fin nT → ℝ) (psl Pfl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ)
    (z : IntraDaySchedule N_G N_DG N_S L B nT) :
    z.obj rPlus rMinus psl Pfl fPlus fMinus =
      intraDayObj rPlus rMinus psl Pfl fPlus fMinus z.PGplus z.PGminus z.Psl z.PdgPlus z.PdgMinus :=
  by rfl

/-- Constraint matrix $A_\Omega \in \mathbb{R}^{(\mathcal{N}_{DG} \times T) \times
((\mathcal{N}_{DG} \times T) \oplus (\mathcal{N}_{DG} \times T) \oplus T)}$ encoding
`powerSystemAmbiguitySet` (`Eq: Def_Omega`, Eq. (10)) in the Section 2 standard polytope form
$A_\Omega^\top h + B_\Omega^\top \eta = b_\Omega, \eta \geq 0$ (`powersystems_theory.tex:44-47`). -/
@[expose] def powerAmbiguityAΩ [DecidableEq N_DG] [DecidableEq T] :
    Matrix (N_DG × T) ((N_DG × T) ⊕ (N_DG × T) ⊕ T) ℝ :=
  Matrix.of fun it row ↦
    match row with
    | Sum.inl it' => if it = it' then -1 else 0
    | Sum.inr (Sum.inl it') => if it = it' then 1 else 0
    | Sum.inr (Sum.inr t') => if it.2 = t' then -1 else 0

/-- Slack coefficient matrix $B_\Omega = I$ for `powerSystemAmbiguitySet` (`Eq: Def_Omega`). -/
@[expose] def powerAmbiguityBΩ [DecidableEq N_DG] [DecidableEq T] :
    Matrix ((N_DG × T) ⊕ (N_DG × T) ⊕ T) ((N_DG × T) ⊕ (N_DG × T) ⊕ T) ℝ :=
  1

/-- Right-hand side vector $b_\Omega$ encoding $P_{DG_i, \max}^t \geq 0$,
$P_{DG_i, \max}^t \leq P_i^+$, and
$\sum_i P_{DG_i, \max}^t \geq R \sum_i P_{DG_i, \text{forecast}}^t$ (`Eq: Def_Omega`). -/
@[expose] def powerAmbiguitybΩ [Fintype N_DG]
    (Pplus : N_DG → T → ℝ) (Pforecast : N_DG → T → ℝ) (R : ℝ) :
    ((N_DG × T) ⊕ (N_DG × T) ⊕ T) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl it) => Pplus it.1 it.2
  | Sum.inr (Sum.inr t) => -R * ∑ i : N_DG, Pforecast i t

/-- Exact equivalence between the power-system renewable capacity ambiguity set $\Omega(R)$
(`powerSystemAmbiguitySet`, Eq. (10)) and Section 2's polytope ambiguity set
`ambiguityPolytope` (`powersystems_theory.tex:44-47,192`). -/
theorem mem_powerSystemAmbiguitySet_iff_ambiguityPolytope
    [Fintype N_DG] [Fintype T] [DecidableEq N_DG] [DecidableEq T]
    (Pplus : N_DG → T → ℝ) (Pforecast : N_DG → T → ℝ) (R : ℝ)
    (PdgMax : N_DG → T → ℝ) :
    PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      (Function.uncurry PdgMax) ∈
        ambiguityPolytope (powerAmbiguityAΩ (N_DG := N_DG) (T := T))
          (powerAmbiguityBΩ (N_DG := N_DG) (T := T))
          (powerAmbiguitybΩ Pplus Pforecast R) := by
  rw [mem_powerSystemAmbiguitySet_iff, isPowerSystemAmbiguityMember_iff, mem_ambiguityPolytope_iff]
  constructor
  · rintro ⟨hBox, hSum⟩
    refine ⟨fun r ↦ match r with
      | Sum.inl it => PdgMax it.1 it.2
      | Sum.inr (Sum.inl it) => Pplus it.1 it.2 - PdgMax it.1 it.2
      | Sum.inr (Sum.inr t) => (∑ i : N_DG, PdgMax i t) - R * ∑ i : N_DG, Pforecast i t, ?_⟩
    rw [isAmbiguityWitness_iff]
    refine ⟨?_, ?_⟩
    · ext r
      rcases r with it | it | t
      · simp [powerAmbiguityAΩ, powerAmbiguityBΩ, powerAmbiguitybΩ, mulVec, dotProduct,
          Function.uncurry]
      · simp [powerAmbiguityAΩ, powerAmbiguityBΩ, powerAmbiguitybΩ, mulVec, dotProduct,
          Function.uncurry]
      · simp [powerAmbiguityAΩ, powerAmbiguityBΩ, powerAmbiguitybΩ, mulVec, dotProduct,
          Fintype.sum_prod_type]
        ring
    · rintro (it | it | t)
      · exact (hBox it.1 it.2).1
      · exact sub_nonneg.mpr (hBox it.1 it.2).2
      · exact sub_nonneg.mpr (hSum t)
  · rintro ⟨η, hWit⟩
    rw [isAmbiguityWitness_iff] at hWit
    refine ⟨fun i t ↦ ⟨?_, ?_⟩, fun t ↦ ?_⟩
    · have h0 := congrFun hWit.1 (Sum.inl (i, t))
      simp [powerAmbiguityAΩ, powerAmbiguityBΩ, powerAmbiguitybΩ, mulVec, dotProduct] at h0
      linarith [hWit.2 (Sum.inl (i, t))]
    · have h1 := congrFun hWit.1 (Sum.inr (Sum.inl (i, t)))
      simp [powerAmbiguityAΩ, powerAmbiguityBΩ, powerAmbiguitybΩ, mulVec, dotProduct] at h1
      linarith [hWit.2 (Sum.inr (Sum.inl (i, t)))]
    · have h2 := congrFun hWit.1 (Sum.inr (Sum.inr t))
      simp [powerAmbiguityAΩ, powerAmbiguityBΩ, powerAmbiguitybΩ, mulVec, dotProduct,
        Fintype.sum_prod_type] at h2
      linarith [hWit.2 (Sum.inr (Sum.inr t))]

end PowerSystemModel

end Papers.arxiv_2302_13962
