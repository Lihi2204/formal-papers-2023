module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vipul K. Sharma, S. Sivaranjani, "Safe
   Control Design through Risk-Tunable Control Barrier Functions", arXiv:2309.10251 (v1),
   https://arxiv.org/abs/2309.10251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10251.CalafioreCampi

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Solvability Analysis of `RCP^t_N` (Assumption III.7, Theorem III.8)

Formalization of Assumption III.7 and analysis of Theorem III.8 from Section III of *Safe
Control Design through Risk-Tunable Control
Barrier Functions* (`arXiv:2309.10251v1`) strictly under standard Lean axioms:

1. **Bounded-CBF assumptions**: `HasBoundedCbf` (matching the literal
   `∀ d ∈ D, ∃ u ∈ U` quantifier order of `Draft-Safe-RL-Scenario.tex:486–488`),
   `HasUniformBoundedCbf` (the disturbance-uniform form with explicit bounds `m, M`), and
   `HasBoundedCbf.hasUniformBoundedCbf_of_isForwardComplete`, proving that under standing
   Assumption II.1 (`IsForwardComplete`) and `D.Nonempty`, literal `HasBoundedCbf` implies
   `∃ m M, HasUniformBoundedCbf`.
2. **Refutation of literal Theorem III.8**:
   - `thm_solvability_standing_nonvacuous`: genuine `EuclideanSpace ℝ (Fin 2)` witness jointly
     inhabiting all standing Section II–III hypotheses (`IsForwardComplete`, `ContDiff ℝ ⊤`,
     `IsCompact`, `IsConvexControlDesign`, `StrictConvexOn`, `HasUniformBoundedCbf`,
     `HasBoundedCbf`, `IsProbabilityMeasure`, `sampleComplexityBoundRepaired ≤ N`) with a feasible
     unique scenario optimum.
   - `thm_solvability_disproof`: standard-Lean-axioms disproof showing that under all standing
     hypotheses together with `IsConvexControlDesign`, `StrictConvexOn`, and both
     `HasBoundedCbf` and `HasUniformBoundedCbf`, a fixed CBF decay rate `η ∈ (0, 1]` with
     `η < 1 - m / M` renders `RCP^t_N` infeasible (`scenarioFeasibleSet U L ω = ∅`) even when
     `N` satisfies both `sampleComplexityBoundLiteral` and `sampleComplexityBoundRepaired`.
   - `thm_solvability_nonuniqueness_disproof`: even when `η = 1` guarantees feasibility for all
     samples and all standing/local hypotheses hold (including probability measure `P` and `N`
     satisfying both sample-complexity bounds), convexity and boundedness alone do not yield
     uniqueness of `u_t^*` without strict convexity of `C`.
3. **Repaired solvability theorem**: `thm_solvability_repaired`,
   `thm_solvability_repaired_euclidean`, and `thm_solvability_repaired_of_hasBoundedCbf`,
   establishing universal feasibility, unique optimality, and the `≥ 1 - β` chance-constraint
   guarantee (`V(u_t^*) < ε`) under `HasUniformBoundedCbf` (or `IsForwardComplete` +
   `HasBoundedCbf`), `η ∈ [1 - m / M, 1]`, `StrictConvexOn ℝ U C`, and
   `sampleComplexityBoundRepaired ≤ N`.

## Source correspondence

Anchored to `Draft-Safe-RL-Scenario.tex`:
- Assumption III.7 (`Draft-Safe-RL-Scenario.tex:486–488`):
  `HasBoundedCbf`, `HasUniformBoundedCbf`,
  `HasBoundedCbf.hasUniformBoundedCbf_of_isForwardComplete`.
- Theorem III.8 (`Draft-Safe-RL-Scenario.tex:491–498`, Appendix
  `Draft-Safe-RL-Scenario.tex:1003`): `thm_solvability_standing_nonvacuous`,
  `thm_solvability_disproof`, `thm_solvability_nonuniqueness_disproof`,
  `thm_solvability_repaired`, `thm_solvability_repaired_euclidean`,
  `thm_solvability_repaired_of_hasBoundedCbf`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of the refutation of Theorem III.8
and its repaired counterpart.
-/

public section

namespace Papers.arxiv_2309_10251

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Bounded-CBF Assumptions -/

section BoundedCbfAssumptions

/-- Literal Assumption III.7 (`Draft-Safe-RL-Scenario.tex:486–488`): there exist `m, M ∈ ℝ` with
`0 ≤ m < M` such that for every disturbance `d ∈ D`, there exists an admissible control `u ∈ U`
keeping `hBar x` and `hBar (step x u d)` inside `[m, M]` for all `x ∈ X`. -/
def HasBoundedCbf {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t)
    (hBar : X_t → ℝ) : Prop :=
  ∃ m M : ℝ, 0 ≤ m ∧ m < M ∧
    ∀ d ∈ D, ∃ u ∈ U, ∀ x ∈ X, hBar x ∈ Icc m M ∧ hBar (step x u d) ∈ Icc m M

/-- Definitional unfolding of `HasBoundedCbf`. -/
theorem hasBoundedCbf_def {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t)
    (hBar : X_t → ℝ) :
    HasBoundedCbf step X U D hBar =
      (∃ m M : ℝ, 0 ≤ m ∧ m < M ∧
        ∀ d ∈ D, ∃ u ∈ U,
          ∀ x ∈ X, hBar x ∈ Icc m M ∧ hBar (step x u d) ∈ Icc m M) := by
  rfl

/-- Characterization of `HasBoundedCbf`. -/
@[simp, grind =]
theorem hasBoundedCbf_iff {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t)
    (hBar : X_t → ℝ) :
    HasBoundedCbf step X U D hBar ↔
      ∃ m M : ℝ, 0 ≤ m ∧ m < M ∧
        ∀ d ∈ D, ∃ u ∈ U,
          ∀ x ∈ X, hBar x ∈ Icc m M ∧ hBar (step x u d) ∈ Icc m M :=
  Iff.rfl

/-- Disturbance-uniform bounded-CBF predicate with explicit bounds `m, M`: `0 ≤ m < M`,
`hBar x ∈ [m, M]` for all `x ∈ X`, and for each `x ∈ X` there exists a single control `u ∈ U`
keeping `hBar (step x u d) ∈ [m, M]` simultaneously for all `d ∈ D`. -/
def HasUniformBoundedCbf {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t)
    (hBar : X_t → ℝ) (m M : ℝ) : Prop :=
  0 ≤ m ∧ m < M ∧
    (∀ x ∈ X, hBar x ∈ Icc m M) ∧
    ∀ x ∈ X, ∃ u ∈ U, ∀ d ∈ D, hBar (step x u d) ∈ Icc m M

/-- Definitional unfolding of `HasUniformBoundedCbf`. -/
theorem hasUniformBoundedCbf_def {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t)
    (hBar : X_t → ℝ) (m M : ℝ) :
    HasUniformBoundedCbf step X U D hBar m M =
      (0 ≤ m ∧ m < M ∧ (∀ x ∈ X, hBar x ∈ Icc m M) ∧
        ∀ x ∈ X, ∃ u ∈ U, ∀ d ∈ D, hBar (step x u d) ∈ Icc m M) := by
  rfl

/-- Characterization of `HasUniformBoundedCbf`. -/
@[simp, grind =]
theorem hasUniformBoundedCbf_iff {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t)
    (hBar : X_t → ℝ) (m M : ℝ) :
    HasUniformBoundedCbf step X U D hBar m M ↔
      0 ≤ m ∧ m < M ∧ (∀ x ∈ X, hBar x ∈ Icc m M) ∧
        ∀ x ∈ X, ∃ u ∈ U, ∀ d ∈ D, hBar (step x u d) ∈ Icc m M :=
  Iff.rfl

/-- Any uniform control witnessing `HasUniformBoundedCbf` across `X` implies `HasBoundedCbf`. -/
theorem HasUniformBoundedCbf.hasBoundedCbf_of_shared {X_t U_t D_t : Type*}
    {step : X_t → U_t → D_t → X_t} {X : Set X_t} {U : Set U_t} {D : Set D_t}
    {hBar : X_t → ℝ} {m M : ℝ}
    (h : 0 ≤ m ∧ m < M ∧ (∀ x ∈ X, hBar x ∈ Icc m M) ∧
      ∃ u ∈ U, ∀ x ∈ X, ∀ d ∈ D, hBar (step x u d) ∈ Icc m M) :
    HasBoundedCbf step X U D hBar ∧ HasUniformBoundedCbf step X U D hBar m M := by
  rcases h with ⟨hm, hmM, hX, u, huU, hstep⟩
  exact ⟨⟨m, M, hm, hmM,
      fun d hd ↦ ⟨u, huU, fun x hx ↦ ⟨hX x hx, hstep x hx d hd⟩⟩⟩,
    ⟨hm, hmM, hX, fun x hx ↦ ⟨u, huU, fun d hd ↦ hstep x hx d hd⟩⟩⟩

/-- Under standing Assumption II.1 (`IsForwardComplete`) and nonempty disturbance support `D`,
literal Assumption III.7 (`HasBoundedCbf`) provably implies `HasUniformBoundedCbf`: picking any
`d₀ ∈ D` yields a control `u₀ ∈ U` and `∀ x ∈ X, hBar x ∈ [m, M]`, and forward completeness
guarantees `step x u₀ d ∈ X` (hence `hBar (step x u₀ d) ∈ [m, M]`) for every `x ∈ X`,
`d ∈ D`. -/
theorem HasBoundedCbf.hasUniformBoundedCbf_of_isForwardComplete {X_t U_t D_t : Type*}
    {step : X_t → U_t → D_t → X_t} {X : Set X_t} {U : Set U_t} {D : Set D_t}
    {hBar : X_t → ℝ}
    (hfc : IsForwardComplete step X U D)
    (hbdd : HasBoundedCbf step X U D hBar)
    (hD : D.Nonempty) :
    ∃ m M : ℝ, HasUniformBoundedCbf step X U D hBar m M := by
  rcases hbdd with ⟨m, M, hm, hmM, h⟩
  rcases hD with ⟨d₀, hd₀⟩
  rcases h d₀ hd₀ with ⟨u₀, hu₀, hstep₀⟩
  have hX : ∀ x ∈ X, hBar x ∈ Icc m M := fun x hx ↦ (hstep₀ x hx).1
  refine ⟨m, M, hm, hmM, hX, fun x hx ↦ ⟨u₀, hu₀, fun d hd ↦ ?_⟩⟩
  exact hX (step x u₀ d) ((isForwardComplete_iff step X U D).mp hfc x hx u₀ hu₀ d hd)

end BoundedCbfAssumptions

/-! ### 2. Repaired Solvability Theorem -/

section RepairedSolvability

/-- Under `HasUniformBoundedCbf` with `η ∈ [1 - m / M, 1]`, at every `x ∈ X` there exists a
single control `u ∈ U` satisfying `uncertainCbfLoss step hBar η x u d ≤ 0` for all `d ∈ D`
(and hence feasible for `RCP^t_N` on any sample tuple in `D^N`). -/
theorem exists_robust_feasible_of_hasUniformBoundedCbf {X_t U_t D_t : Type*}
    {step : X_t → U_t → D_t → X_t} {X : Set X_t} {U : Set U_t} {D : Set D_t}
    {hBar : X_t → ℝ} {m M η : ℝ}
    (hbdd : HasUniformBoundedCbf step X U D hBar m M)
    (hη : η ∈ Icc (1 - m / M) 1) {x : X_t} (hx : x ∈ X) :
    ∃ u ∈ U, ∀ d ∈ D, uncertainCbfLoss step hBar η x u d ≤ 0 := by
  rcases (hasUniformBoundedCbf_iff step X U D hBar m M).mp hbdd with ⟨hm, hmM, hX, hUstep⟩
  have hMpos : 0 < M := lt_of_le_of_lt hm hmM
  obtain ⟨u, huU, hstep⟩ := hUstep x hx
  refine ⟨u, huU, fun d hd ↦ ?_⟩
  rw [uncertainCbfLoss_le_zero_iff]
  have h1η_nonneg : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
  have h1η_le : 1 - η ≤ m / M := by linarith [hη.1]
  have hx_le : hBar x ≤ M := (hX x hx).2
  have hnext_ge : m ≤ hBar (step x u d) := (hstep d hd).1
  calc
    (1 - η) * hBar x ≤ (1 - η) * M := mul_le_mul_of_nonneg_left hx_le h1η_nonneg
    _ ≤ (m / M) * M := mul_le_mul_of_nonneg_right h1η_le hMpos.le
    _ = m := div_mul_cancel₀ m hMpos.ne'
    _ ≤ hBar (step x u d) := hnext_ge

/-- Any `η ∈ [1 - m / M, 1]` with `0 ≤ m < M` automatically lies in `(0, 1]`. -/
theorem mem_Ioc_of_mem_Icc_one_sub_div {m M η : ℝ} (hm : 0 ≤ m) (hmM : m < M)
    (hη : η ∈ Icc (1 - m / M) 1) : η ∈ Ioc (0 : ℝ) 1 := by
  have hMpos : 0 < M := lt_of_le_of_lt hm hmM
  have hlt : m / M < 1 := (div_lt_one hMpos).mpr hmM
  exact ⟨by linarith [hη.1], hη.2⟩

/-- **Repaired Theorem III.8**: under `HasUniformBoundedCbf` with `0 ≤ m < M`, choosing
`η ∈ [1 - m / M, 1]` together with `IsCompact U`, `IsConvexControlDesign`, `ContinuousOn C U`,
`StrictConvexOn ℝ U C`, measurability of `L u ·`, and
`sampleComplexityBoundRepaired ε β (Module.finrank ℝ U_t) ≤ N`:
1. `η ∈ (0, 1]`;
2. for every sample tuple `ω : Fin N → D_t` in `D^N`, `RCP^t_N` has a **unique** optimal
   solution `uStar`;
3. with product probability at least `1 - β`, the unique scenario optimum satisfies
   `violationProb P D L uStar < ε`. -/
theorem thm_solvability_repaired {X_t U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t] [FiniteDimensional ℝ U_t]
    [MeasurableSpace D_t] {P : Measure D_t} [IsProbabilityMeasure P]
    {step : X_t → U_t → D_t → X_t} {X : Set X_t} {U : Set U_t} {D : Set D_t}
    {hBar : X_t → ℝ} {C : U_t → ℝ} {m M η ε β : ℝ} {x : X_t}
    (hx : x ∈ X) (hbdd : HasUniformBoundedCbf step X U D hBar m M)
    (hη : η ∈ Icc (1 - m / M) 1)
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U)
    (hDesign : IsConvexControlDesign U D C (uncertainCbfLoss step hBar η x))
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ uncertainCbfLoss step hBar η x u d))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β (Module.finrank ℝ U_t) ≤ (N : ℝ)) :
    let L := uncertainCbfLoss step hBar η x
    η ∈ Ioc (0 : ℝ) 1 ∧
      (∀ ω : Fin N → D_t, (∀ i : Fin N, ω i ∈ D) →
        ∃! uStar, IsScenarioOptimal U C L ω uStar) ∧
      1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
        {ω : Fin N → D_t |
          ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} := by
  intro L
  have hη_Ioc : η ∈ Ioc (0 : ℝ) 1 := mem_Ioc_of_mem_Icc_one_sub_div hbdd.1 hbdd.2.1 hη
  obtain ⟨u₀, hu₀U, hu₀_feas⟩ := exists_robust_feasible_of_hasUniformBoundedCbf hbdd hη hx
  have hfeas : ∀ ω : Fin N → D_t, (∀ i : Fin N, ω i ∈ D) →
      (scenarioFeasibleSet U L ω).Nonempty :=
    fun ω hω ↦ ⟨u₀, (mem_scenarioFeasibleSet_iff U L ω u₀).mpr
      ⟨hu₀U, fun i ↦ hu₀_feas (ω i) (hω i)⟩⟩
  have huniq : ∀ ω : Fin N → D_t, (∀ i : Fin N, ω i ∈ D) →
      ∃! uStar, IsScenarioOptimal U C L ω uStar := by
    intro ω hω
    have hD := (isConvexControlDesign_iff U D C L).mp hDesign
    have hcomp : IsCompact (scenarioFeasibleSet U L ω) :=
      isCompact_scenarioFeasibleSet hU_comp fun i ↦ (hD.2.2.2 (ω i) (hω i)).1
    have hconv : Convex ℝ (scenarioFeasibleSet U L ω) :=
      convex_scenarioFeasibleSet_of_design hDesign hω
    have hsubU : scenarioFeasibleSet U L ω ⊆ U := by
      rw [scenarioFeasibleSet_eq_sampledFeasSet]
      exact VariationalAnalysis.sampledFeasSet_subset
    simpa [isScenarioOptimal_def, isOptimalSolution_def]
      using VariationalAnalysis.existsUnique_isMinOn_strictConvexOn hcomp hconv (hfeas ω hω)
        (hC_cont.mono hsubU) (hC_strict.subset hsubU hconv)
  have hprob := thm_num_sample_repaired_of_feasible hD_meas hPDc hU_comp hDesign hC_cont hC_strict
    hL_meas hε hβ hN hfeas
  exact ⟨hη_Ioc, huniq, hprob⟩

/-- Specialization of `thm_solvability_repaired` to `EuclideanSpace ℝ (Fin d_u)` via
`finrank_euclideanSpace_fin`. -/
theorem thm_solvability_repaired_euclidean {n d_u N : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d_u) ℝ}
    {X D : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin d_u))}
    {hBar : EuclideanSpace ℝ (Fin n) → ℝ} {C : EuclideanSpace ℝ (Fin d_u) → ℝ}
    {m M η ε β : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ X) (hbdd : HasUniformBoundedCbf (controlAffineStep f g) X U D hBar m M)
    (hη : η ∈ Icc (1 - m / M) 1)
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U)
    (hDesign : IsConvexControlDesign U D C (uncertainCbfLoss (controlAffineStep f g) hBar η x))
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U,
      Measurable (fun d ↦ uncertainCbfLoss (controlAffineStep f g) hBar η x u d))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β d_u ≤ (N : ℝ)) :
    let L := uncertainCbfLoss (controlAffineStep f g) hBar η x
    η ∈ Ioc (0 : ℝ) 1 ∧
      (∀ ω : Fin N → EuclideanSpace ℝ (Fin n), (∀ i : Fin N, ω i ∈ D) →
        ∃! uStar, IsScenarioOptimal U C L ω uStar) ∧
      1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
        {ω : Fin N → EuclideanSpace ℝ (Fin n) |
          ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} :=
  thm_solvability_repaired hx hbdd hη hD_meas hPDc hU_comp hDesign hC_cont hC_strict hL_meas
    hε hβ (by simpa [finrank_euclideanSpace_fin] using hN)

/-- **Repaired Theorem III.8 directly from Assumption II.1 (`IsForwardComplete`) and literal
Assumption III.7 (`HasBoundedCbf`)**: forward completeness promotes `HasBoundedCbf` to explicit
bounds `0 ≤ m < M` with `HasUniformBoundedCbf`, and for every `η ∈ [1 - m / M, 1]` the
conclusions of `thm_solvability_repaired` hold. -/
theorem thm_solvability_repaired_of_hasBoundedCbf {X_t U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t] [FiniteDimensional ℝ U_t]
    [MeasurableSpace D_t] {P : Measure D_t} [IsProbabilityMeasure P]
    {step : X_t → U_t → D_t → X_t} {X : Set X_t} {U : Set U_t} {D : Set D_t}
    {hBar : X_t → ℝ} {C : U_t → ℝ} {ε β : ℝ} {x : X_t}
    (hx : x ∈ X) (hfc : IsForwardComplete step X U D)
    (hbdd : HasBoundedCbf step X U D hBar)
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U)
    (hDesign : IsConvexControlDesign U D C (uncertainCbfLoss step hBar 1 x))
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ uncertainCbfLoss step hBar 1 x u d))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β (Module.finrank ℝ U_t) ≤ (N : ℝ)) :
    ∃ m M : ℝ, 0 ≤ m ∧ m < M ∧ ∀ η ∈ Icc (1 - m / M) 1,
      let L := uncertainCbfLoss step hBar η x
      η ∈ Ioc (0 : ℝ) 1 ∧
        (∀ ω : Fin N → D_t, (∀ i : Fin N, ω i ∈ D) →
          ∃! uStar, IsScenarioOptimal U C L ω uStar) ∧
        1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
          {ω : Fin N → D_t |
            ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} := by
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hPDc
  obtain ⟨m, M, hbdd_u⟩ := hbdd.hasUniformBoundedCbf_of_isForwardComplete hfc hD_ne
  refine ⟨m, M, hbdd_u.1, hbdd_u.2.1, fun η hη ↦ ?_⟩
  have hshift : ∀ u d, uncertainCbfLoss step hBar η x u d =
      uncertainCbfLoss step hBar 1 x u d + (1 - η) * hBar x := fun u d ↦ by
    simp only [uncertainCbfLoss_eq_add_mul]
    ring
  have hDesign_η : IsConvexControlDesign U D C (uncertainCbfLoss step hBar η x) := by
    rcases (isConvexControlDesign_iff U D C _).mp hDesign with
      ⟨hU_conv, hU_cl, hC_conv, hL_1⟩
    refine (isConvexControlDesign_iff U D C _).mpr ⟨hU_conv, hU_cl, hC_conv, fun d hd ↦ ?_⟩
    have heq : (fun u ↦ uncertainCbfLoss step hBar η x u d) =
        fun u ↦ uncertainCbfLoss step hBar 1 x u d + (1 - η) * hBar x :=
      funext fun u ↦ hshift u d
    rw [heq]
    refine ⟨(hL_1 d hd).1.add continuousOn_const, ?_⟩
    exact (hL_1 d hd).2.add (convexOn_const ((1 - η) * hBar x) hU_conv)
  have hL_meas_η : ∀ u ∈ U, Measurable (fun d ↦ uncertainCbfLoss step hBar η x u d) := by
    intro u hu
    have heq : (fun d ↦ uncertainCbfLoss step hBar η x u d) =
        fun d ↦ uncertainCbfLoss step hBar 1 x u d + (1 - η) * hBar x :=
      funext fun d ↦ hshift u d
    rw [heq]
    exact (hL_meas u hu).add measurable_const
  exact thm_solvability_repaired hx hbdd_u hη hD_meas hPDc hU_comp hDesign_η hC_cont
    hC_strict hL_meas_η hε hβ hN

end RepairedSolvability

/-! ### 3. Non-Vacuity and Disproofs of Literal Theorem III.8 -/

section Disproofs

private lemma bound_literal_and_repaired_half_two_le_40 :
    sampleComplexityBoundLiteral (1 / 2) (1 / 2) 2 ≤ (40 : ℕ) ∧
      sampleComplexityBoundRepaired (1 / 2) (1 / 2) 2 ≤ (40 : ℕ) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  constructor
  · rw [sampleComplexityBoundLiteral_apply]
    have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hdiv]
    push_cast
    linarith
  · rw [sampleComplexityBoundRepaired_apply]
    have hdiv1 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    have hdiv2 : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
    rw [hdiv1, hdiv2, hlog4]
    push_cast
    linarith

private abbrev constDrift2D_e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable abbrev constDrift2D_d1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 0]
private abbrev constDrift2D_uh : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
private noncomputable abbrev constDrift2D_D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, constDrift2D_d1}
private abbrev constDrift2D_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ constDrift2D_e0
private abbrev constDrift2D_g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ 1
private abbrev constDrift2D_X (M : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (1 : ℝ) M}
private noncomputable abbrev constDrift2D_h : EuclideanSpace ℝ (Fin 2) → ℝ :=
  affineCbf constDrift2D_e0 0
private noncomputable def constDrift2D_P : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac constDrift2D_d1

private lemma constDrift2D_P_prob : IsProbabilityMeasure constDrift2D_P := by
  refine ⟨?_⟩
  simp only [constDrift2D_P, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  simpa using ENNReal.add_halves 1

private lemma constDrift2D_D_meas : MeasurableSet constDrift2D_D :=
  (measurableSet_singleton constDrift2D_d1).insert 0

private lemma constDrift2D_P_compl : constDrift2D_P constDrift2D_Dᶜ = 0 := by
  simp only [constDrift2D_P, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ constDrift2D_D_meas.compl]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ constDrift2D_Dᶜ := fun h ↦ h (by simp [constDrift2D_D])
  have h1 : constDrift2D_d1 ∉ constDrift2D_Dᶜ := fun h ↦ h (by simp [constDrift2D_D])
  simp [h0, h1]

private lemma constDrift2D_setup (M : ℝ) (hM : 5 / 2 ≤ M) :
    (∀ x, constDrift2D_h x = x 0) ∧
      (∀ x u d, controlAffineStep constDrift2D_f constDrift2D_g x u d 0 = 1 + u 0 + d 0) ∧
      IsForwardComplete (controlAffineStep constDrift2D_f constDrift2D_g)
        (constDrift2D_X M) (controlBox 0 constDrift2D_uh) constDrift2D_D ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ controlBox 0 constDrift2D_uh ∧
      constDrift2D_uh ∈ controlBox 0 constDrift2D_uh ∧
      HasBoundedCbf (controlAffineStep constDrift2D_f constDrift2D_g)
        (constDrift2D_X M) (controlBox 0 constDrift2D_uh) constDrift2D_D constDrift2D_h ∧
      HasUniformBoundedCbf (controlAffineStep constDrift2D_f constDrift2D_g)
        (constDrift2D_X M) (controlBox 0 constDrift2D_uh) constDrift2D_D
        constDrift2D_h 1 M := by
  have hhBar_val : ∀ x : EuclideanSpace ℝ (Fin 2), constDrift2D_h x = x 0 := fun x ↦ by
    simp [constDrift2D_h, affineCbf_apply, PiLp.inner_apply, Fin.sum_univ_two, constDrift2D_e0]
  have hstep_val : ∀ x u d,
      controlAffineStep constDrift2D_f constDrift2D_g x u d 0 = 1 + u 0 + d 0 := fun x u d ↦ by
    simp [controlAffineStep_apply, constDrift2D_f, constDrift2D_g, Matrix.one_mulVec,
      constDrift2D_e0]
  have hfc : IsForwardComplete (controlAffineStep constDrift2D_f constDrift2D_g)
      (constDrift2D_X M) (controlBox 0 constDrift2D_uh) constDrift2D_D := by
    rw [isForwardComplete_iff]
    intro x _ u hu d hd
    have hu0 := (mem_controlBox_iff _ _ _).mp hu 0
    have hu_bounds : 0 ≤ u 0 ∧ u 0 ≤ 1 := by simpa using hu0
    have hd_bounds : d 0 = 0 ∨ d 0 = 1 / 2 := by
      rcases hd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp)
    change controlAffineStep constDrift2D_f constDrift2D_g x u d 0 ∈ Icc (1 : ℝ) M
    rw [hstep_val]
    rcases hd_bounds with hd0 | hd0 <;> rw [hd0] <;>
      exact ⟨by linarith [hu_bounds.1], by linarith [hu_bounds.2, hM]⟩
  have huₗ_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ controlBox 0 constDrift2D_uh :=
    (mem_controlBox_iff _ _ _).mpr fun i ↦ by fin_cases i <;> simp
  have huₕ_mem : constDrift2D_uh ∈ controlBox 0 constDrift2D_uh :=
    (mem_controlBox_iff _ _ _).mpr fun i ↦ by fin_cases i <;> simp
  have hbdd_both : HasBoundedCbf (controlAffineStep constDrift2D_f constDrift2D_g)
        (constDrift2D_X M) (controlBox 0 constDrift2D_uh) constDrift2D_D constDrift2D_h ∧
      HasUniformBoundedCbf (controlAffineStep constDrift2D_f constDrift2D_g)
        (constDrift2D_X M) (controlBox 0 constDrift2D_uh) constDrift2D_D
        constDrift2D_h 1 M := by
    refine HasUniformBoundedCbf.hasBoundedCbf_of_shared ⟨by norm_num, by linarith,
      fun x hx ↦ by rw [hhBar_val]; exact hx, 0, huₗ_mem, fun x hx d hd ↦ ?_⟩
    rw [hhBar_val]
    exact (isForwardComplete_iff _ _ _ _).mp hfc x hx 0 huₗ_mem d hd
  exact ⟨hhBar_val, hstep_val, hfc, huₗ_mem, huₕ_mem, hbdd_both.1, hbdd_both.2⟩

/-- **Standing-hypothesis non-vacuity witness for Theorem III.8**: on a genuine
`EuclideanSpace ℝ (Fin 2)` control-affine system with nonzero actuator matrix `g = 1`, smooth
affine CBF `hBar(x) = x 0`, compact convex actuator box `U = [0, 1]^2`, strictly convex cost
`C(u) = ‖u‖^2`, forward-complete state set `X`, two-point disturbance support `D` with balanced
probability measure `P`, and `η = 3/4 ∈ [1 - 1/4, 1]`, all standing Section II–III hypotheses plus
`HasBoundedCbf` and `HasUniformBoundedCbf` hold jointly and yield a unique `ε`-level optimal
solution with probability `≥ 1 - β`. -/
theorem thm_solvability_standing_nonvacuous :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (X D : Set (EuclideanSpace ℝ (Fin 2)))
      (uₗ uₕ : EuclideanSpace ℝ (Fin 2))
      (hBar : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : EuclideanSpace ℝ (Fin 2) → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (m M η ε β : ℝ) (N : ℕ),
      ContDiff ℝ ⊤ hBar ∧
        IsForwardComplete (controlAffineStep f g) X (controlBox uₗ uₕ) D ∧
        x₀ ∈ domainSafeSet X hBar ∧
        IsCompact (controlBox uₗ uₕ) ∧ Convex ℝ (controlBox uₗ uₕ) ∧
        (controlBox uₗ uₕ).Nonempty ∧
        MeasurableSet D ∧ IsProbabilityMeasure P ∧ P Dᶜ = 0 ∧
        IsConvexControlDesign (controlBox uₗ uₕ) D C
          (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ∧
        StrictConvexOn ℝ (controlBox uₗ uₕ) C ∧
        HasBoundedCbf (controlAffineStep f g) X (controlBox uₗ uₕ) D hBar ∧
        HasUniformBoundedCbf (controlAffineStep f g) X (controlBox uₗ uₕ) D hBar m M ∧
        η ∈ Ioc (0 : ℝ) 1 ∧ ε ∈ Ioo (0 : ℝ) 1 ∧ β ∈ Ioo (0 : ℝ) 1 ∧
        sampleComplexityBoundLiteral ε β 2 ≤ (N : ℝ) ∧
        sampleComplexityBoundRepaired ε β 2 ≤ (N : ℝ) ∧
        (∀ ω : Fin N → EuclideanSpace ℝ (Fin 2), (∀ i, ω i ∈ D) →
          ∃! uStar, IsScenarioOptimal (controlBox uₗ uₕ) C
            (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ω uStar) ∧
        1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
          {ω : Fin N → EuclideanSpace ℝ (Fin 2) |
            ∃ u, IsScenarioOptimal (controlBox uₗ uₕ) C
              (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ω u ∧
              violationProb P D (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) u < ε} := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let C : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ‖u‖ ^ 2
  have : IsProbabilityMeasure constDrift2D_P := constDrift2D_P_prob
  obtain ⟨hhBar, hstep, hfc, huₗ_mem, -, hbdd, hbdd_u⟩ := constDrift2D_setup 4 (by norm_num)
  have hx₀_safe : x₀ ∈ domainSafeSet (constDrift2D_X 4) constDrift2D_h := by
    rw [mem_domainSafeSet_iff, hhBar]
    exact ⟨by change x₀ 0 ∈ Icc (1 : ℝ) 4; simp [x₀], by simp [x₀]⟩
  have hC_strict : StrictConvexOn ℝ (controlBox 0 constDrift2D_uh) C :=
    strictConvexOn_sq_norm (convex_controlBox 0 constDrift2D_uh)
  have hDesign : IsConvexControlDesign (controlBox 0 constDrift2D_uh) constDrift2D_D C
      (uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h (3 / 4) x₀) :=
    (proposition_1 constDrift2D_f constDrift2D_g constDrift2D_e0 0 (3 / 4) x₀
      (convex_controlBox 0 constDrift2D_uh) (isClosed_controlBox 0 constDrift2D_uh)
      hC_strict.convexOn (fun _ : Fin 40 ↦ (0 : EuclideanSpace ℝ (Fin 2)))).1
  have hL_meas : ∀ u ∈ controlBox 0 constDrift2D_uh,
      Measurable (fun d ↦ uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h (3 / 4) x₀ u d) := by
    intro u _
    have heq : (fun d ↦ uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
          constDrift2D_h (3 / 4) x₀ u d) =
        fun d ↦ -(1 + u 0 + d 0) + (1 - 3 / 4) * x₀ 0 := by
      ext d
      rw [uncertainCbfLoss_eq_add_mul, hhBar, hhBar, hstep]
    rw [heq]
    exact (((measurable_const.add
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable).neg).add
      measurable_const)
  have hbounds := bound_literal_and_repaired_half_two_le_40
  have hrep := thm_solvability_repaired_euclidean (P := constDrift2D_P) (f := constDrift2D_f)
    (g := constDrift2D_g) ((mem_domainSafeSet_iff _ _ x₀).mp hx₀_safe).1 hbdd_u
    ⟨by norm_num, by norm_num⟩ constDrift2D_D_meas constDrift2D_P_compl
    (isCompact_controlBox 0 constDrift2D_uh) hDesign
    (continuous_norm.pow 2).continuousOn hC_strict hL_meas
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hbounds.2
  exact ⟨constDrift2D_f, constDrift2D_g, constDrift2D_X 4, constDrift2D_D, 0, constDrift2D_uh,
    constDrift2D_h, C, constDrift2D_P, x₀, 1, 4, 3 / 4, 1 / 2, 1 / 2, 40,
    contDiff_affineCbf constDrift2D_e0 0, hfc, hx₀_safe,
    isCompact_controlBox 0 constDrift2D_uh, convex_controlBox 0 constDrift2D_uh,
    ⟨0, huₗ_mem⟩, constDrift2D_D_meas, constDrift2D_P_prob, constDrift2D_P_compl,
    hDesign, hC_strict, hbdd, hbdd_u, hrep.1,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hbounds.1, hbounds.2,
    hrep.2.1, hrep.2.2⟩

/-- **Disproof of literal Theorem III.8 (`Draft-Safe-RL-Scenario.tex:491–498`)**:
under all standing Section II–III hypotheses (smooth control-affine dynamics with `g = 1`,
`IsForwardComplete`, `ContDiff ℝ ⊤` affine CBF `hBar`, compact convex actuator box `U = [0, 1]^2`,
strictly convex cost `C(u) = ‖u‖^2`, `IsConvexControlDesign`, both `HasBoundedCbf` and
`HasUniformBoundedCbf` with `0 < m = 1 < M = 4`, probability measure `P` supported on `D`,
`η = 1/4 ∈ (0, 1]`, `ε = β = 1/2`, and `N = 40` exceeding both `sampleComplexityBoundLiteral` and
`sampleComplexityBoundRepaired`), the scenario problem `RCP^t_N` has an **empty feasible set**
(`scenarioFeasibleSet U L ω = ∅`) and therefore admits no optimal solution. -/
theorem thm_solvability_disproof :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (X D : Set (EuclideanSpace ℝ (Fin 2)))
      (uₗ uₕ : EuclideanSpace ℝ (Fin 2))
      (hBar : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : EuclideanSpace ℝ (Fin 2) → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (m M η ε β : ℝ) (N : ℕ)
      (ω : Fin N → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ hBar ∧
        IsForwardComplete (controlAffineStep f g) X (controlBox uₗ uₕ) D ∧
        x₀ ∈ domainSafeSet X hBar ∧
        IsCompact (controlBox uₗ uₕ) ∧ Convex ℝ (controlBox uₗ uₕ) ∧
        (controlBox uₗ uₕ).Nonempty ∧
        MeasurableSet D ∧ IsProbabilityMeasure P ∧ P Dᶜ = 0 ∧
        IsConvexControlDesign (controlBox uₗ uₕ) D C
          (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ∧
        StrictConvexOn ℝ (controlBox uₗ uₕ) C ∧
        HasBoundedCbf (controlAffineStep f g) X (controlBox uₗ uₕ) D hBar ∧
        HasUniformBoundedCbf (controlAffineStep f g) X (controlBox uₗ uₕ) D hBar m M ∧
        η ∈ Ioc (0 : ℝ) 1 ∧ ε ∈ Ioo (0 : ℝ) 1 ∧ β ∈ Ioo (0 : ℝ) 1 ∧
        sampleComplexityBoundLiteral ε β 2 ≤ (N : ℝ) ∧
        sampleComplexityBoundRepaired ε β 2 ≤ (N : ℝ) ∧
        (∀ i : Fin N, ω i ∈ D) ∧
        scenarioFeasibleSet (controlBox uₗ uₕ)
          (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ω = ∅ ∧
        ¬ ∃ uStar, IsScenarioOptimal (controlBox uₗ uₕ) C
          (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ω uStar := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let C : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ‖u‖ ^ 2
  let ω : Fin 40 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  obtain ⟨hhBar, hstep, hfc, huₗ_mem, -, hbdd, hbdd_u⟩ := constDrift2D_setup 4 (by norm_num)
  have hx₀_safe : x₀ ∈ domainSafeSet (constDrift2D_X 4) constDrift2D_h := by
    rw [mem_domainSafeSet_iff, hhBar]
    exact ⟨by change x₀ 0 ∈ Icc (1 : ℝ) 4; simp [x₀], by simp [x₀]⟩
  have hC_strict : StrictConvexOn ℝ (controlBox 0 constDrift2D_uh) C :=
    strictConvexOn_sq_norm (convex_controlBox 0 constDrift2D_uh)
  have hDesign : IsConvexControlDesign (controlBox 0 constDrift2D_uh) constDrift2D_D C
      (uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h (1 / 4) x₀) :=
    (proposition_1 constDrift2D_f constDrift2D_g constDrift2D_e0 0 (1 / 4) x₀
      (convex_controlBox 0 constDrift2D_uh) (isClosed_controlBox 0 constDrift2D_uh)
      hC_strict.convexOn ω).1
  have hemp : scenarioFeasibleSet (controlBox 0 constDrift2D_uh)
      (uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h (1 / 4) x₀) ω = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
    have hu_mem := (mem_scenarioFeasibleSet_iff _ _ _ _).mp hu
    have hu0 : u 0 ≤ 1 := by simpa using ((mem_controlBox_iff _ _ _).mp hu_mem.1 0).2
    have hle := hu_mem.2 0
    change uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
      constDrift2D_h (1 / 4) x₀ u 0 ≤ 0 at hle
    rw [uncertainCbfLoss_eq_add_mul, hhBar, hhBar, hstep] at hle
    simp only [x₀, PiLp.zero_apply, Matrix.cons_val_zero] at hle
    linarith
  have hno_opt : ¬ ∃ uStar, IsScenarioOptimal (controlBox 0 constDrift2D_uh) C
      (uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h (1 / 4) x₀) ω uStar := by
    rintro ⟨uStar, huStar⟩
    have hmem := ((isScenarioOptimal_iff _ _ _ _ _).mp huStar).1
    rw [hemp] at hmem
    exact hmem
  have hbounds := bound_literal_and_repaired_half_two_le_40
  exact ⟨constDrift2D_f, constDrift2D_g, constDrift2D_X 4, constDrift2D_D, 0, constDrift2D_uh,
    constDrift2D_h, C, constDrift2D_P, x₀, 1, 4, 1 / 4, 1 / 2, 1 / 2, 40, ω,
    contDiff_affineCbf constDrift2D_e0 0, hfc, hx₀_safe,
    isCompact_controlBox 0 constDrift2D_uh, convex_controlBox 0 constDrift2D_uh,
    ⟨0, huₗ_mem⟩, constDrift2D_D_meas, constDrift2D_P_prob, constDrift2D_P_compl,
    hDesign, hC_strict, hbdd, hbdd_u, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hbounds.1, hbounds.2,
    fun _ ↦ Or.inl rfl, hemp, hno_opt⟩

/-- **Non-uniqueness disproof for Theorem III.8 (`Draft-Safe-RL-Scenario.tex:491–498`)**:
even when all standing and local hypotheses hold (smooth control-affine dynamics with `g = 1`,
`IsForwardComplete`, compact convex box `U = [0, 1]^2`, probability measure `P` supported on `D`,
`η = 1 ∈ [1 - m / M, 1]`, `HasBoundedCbf` and `HasUniformBoundedCbf`, `ε = β = 1/2`, and `N = 40`
exceeding both sample-complexity bounds), a convex objective `C = 0` admits distinct optimal
solutions `u₁ ≠ u₂` for `RCP^t_N`. -/
theorem thm_solvability_nonuniqueness_disproof :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (X D : Set (EuclideanSpace ℝ (Fin 2)))
      (uₗ uₕ : EuclideanSpace ℝ (Fin 2))
      (hBar : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : EuclideanSpace ℝ (Fin 2) → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (m M η ε β : ℝ) (N : ℕ)
      (ω : Fin N → EuclideanSpace ℝ (Fin 2))
      (u₁ u₂ : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ hBar ∧
        IsForwardComplete (controlAffineStep f g) X (controlBox uₗ uₕ) D ∧
        x₀ ∈ domainSafeSet X hBar ∧
        IsCompact (controlBox uₗ uₕ) ∧ Convex ℝ (controlBox uₗ uₕ) ∧
        (controlBox uₗ uₕ).Nonempty ∧
        MeasurableSet D ∧ IsProbabilityMeasure P ∧ P Dᶜ = 0 ∧
        IsConvexControlDesign (controlBox uₗ uₕ) D C
          (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ∧
        HasBoundedCbf (controlAffineStep f g) X (controlBox uₗ uₕ) D hBar ∧
        HasUniformBoundedCbf (controlAffineStep f g) X (controlBox uₗ uₕ) D hBar m M ∧
        η ∈ Icc (1 - m / M) 1 ∧ ε ∈ Ioo (0 : ℝ) 1 ∧ β ∈ Ioo (0 : ℝ) 1 ∧
        sampleComplexityBoundLiteral ε β 2 ≤ (N : ℝ) ∧
        sampleComplexityBoundRepaired ε β 2 ≤ (N : ℝ) ∧
        (∀ i : Fin N, ω i ∈ D) ∧
        u₁ ≠ u₂ ∧
        IsScenarioOptimal (controlBox uₗ uₕ) C
          (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ω u₁ ∧
        IsScenarioOptimal (controlBox uₗ uₕ) C
          (uncertainCbfLoss (controlAffineStep f g) hBar η x₀) ω u₂ := by
  let C : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let ω : Fin 40 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  obtain ⟨hhBar, hstep, hfc, huₗ_mem, huₕ_mem, hbdd, hbdd_u⟩ :=
    constDrift2D_setup 3 (by norm_num)
  have hx₀_safe : constDrift2D_e0 ∈ domainSafeSet (constDrift2D_X 3) constDrift2D_h := by
    rw [mem_domainSafeSet_iff, hhBar]
    exact ⟨by change constDrift2D_e0 0 ∈ Icc (1 : ℝ) 3; norm_num, by simp⟩
  have hDesign : IsConvexControlDesign (controlBox 0 constDrift2D_uh) constDrift2D_D C
      (uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h 1 constDrift2D_e0) :=
    (proposition_1 constDrift2D_f constDrift2D_g constDrift2D_e0 0 1 constDrift2D_e0
      (convex_controlBox 0 constDrift2D_uh) (isClosed_controlBox 0 constDrift2D_uh)
      (convexOn_const 0 (convex_controlBox 0 constDrift2D_uh)) ω).1
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ constDrift2D_uh := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h0
  have hL_le : ∀ u ∈ controlBox 0 constDrift2D_uh,
      uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h 1 constDrift2D_e0 u 0 ≤ 0 := fun u hu ↦ by
    have hu0 : 0 ≤ u 0 := by simpa using ((mem_controlBox_iff _ _ _).mp hu 0).1
    rw [uncertainCbfLoss_eq_add_mul, hhBar, hstep]
    simp only [sub_self, zero_mul, add_zero, PiLp.zero_apply]
    linarith
  have hopt_l : IsScenarioOptimal (controlBox 0 constDrift2D_uh) C
      (uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h 1 constDrift2D_e0) ω 0 :=
    (isScenarioOptimal_iff _ _ _ _ _).mpr
      ⟨(mem_scenarioFeasibleSet_iff _ _ _ _).mpr ⟨huₗ_mem, fun _ ↦ hL_le 0 huₗ_mem⟩,
        fun _ _ ↦ le_rfl⟩
  have hopt_h : IsScenarioOptimal (controlBox 0 constDrift2D_uh) C
      (uncertainCbfLoss (controlAffineStep constDrift2D_f constDrift2D_g)
        constDrift2D_h 1 constDrift2D_e0) ω constDrift2D_uh :=
    (isScenarioOptimal_iff _ _ _ _ _).mpr
      ⟨(mem_scenarioFeasibleSet_iff _ _ _ _).mpr
        ⟨huₕ_mem, fun _ ↦ hL_le constDrift2D_uh huₕ_mem⟩,
        fun _ _ ↦ le_rfl⟩
  have hbounds := bound_literal_and_repaired_half_two_le_40
  exact ⟨constDrift2D_f, constDrift2D_g, constDrift2D_X 3, constDrift2D_D, 0, constDrift2D_uh,
    constDrift2D_h, C, constDrift2D_P, constDrift2D_e0, 1, 3, 1, 1 / 2, 1 / 2, 40, ω, 0,
    constDrift2D_uh, contDiff_affineCbf constDrift2D_e0 0, hfc, hx₀_safe,
    isCompact_controlBox 0 constDrift2D_uh, convex_controlBox 0 constDrift2D_uh,
    ⟨0, huₗ_mem⟩, constDrift2D_D_meas, constDrift2D_P_prob, constDrift2D_P_compl,
    hDesign, hbdd, hbdd_u, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, hbounds.1, hbounds.2,
    fun _ ↦ Or.inl rfl, hne, hopt_l, hopt_h⟩

end Disproofs

end Papers.arxiv_2309_10251
