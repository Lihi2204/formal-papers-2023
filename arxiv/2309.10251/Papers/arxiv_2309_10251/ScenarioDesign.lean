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

public import Papers.arxiv_2309_10251.ControlBarrier
public import PaperLib.Optimization.VariationalStability.ConvexSampling
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Convex Scenario Control Design and Affine CBF Program (`Section 3`)

Formalization of the scenario-approach formulation in Section 3 of *Safe Control Design through
Risk-Tunable Control Barrier Functions* (`arXiv:2309.10251v1`), built on
`Papers.arxiv_2309_10251.ControlBarrier` and `VariationalAnalysis.sampledFeasSet`:

1. **Convexity assumptions and non-convexity of `CCP^t(ε)` (`§3`)**: `IsConvexControlDesign` and
`remark_ccp_nonconvex` demonstrating on `EuclideanSpace ℝ (Fin 1)`
   that `CCP^t(ε)` can have a non-convex feasible set even under `IsConvexControlDesign`.
2. **Scenario design `RCP^t_N` and affine CBF convexity (`§3`)**: `scenarioFeasibleSet` (bridged to
   `VariationalAnalysis.sampledFeasSet`), `IsScenarioFeasible`, `IsScenarioOptimal`,
   `convex_scenarioFeasibleSet`, `isCompact_scenarioFeasibleSet`,
   `proposition_1_affine_loss`, and `proposition_1`.
3. **Sample-complexity bounds**: `sampleComplexityBoundLiteral`,
   `sampleComplexityBoundRepaired`, and `strictConvexOn_sq_norm` helper for downstream uniqueness.

## Source correspondence

Anchored to `Draft-Safe-RL-Scenario.tex`:
- Assumption III.1 (`\label{assum:convex}`, `Draft-Safe-RL-Scenario.tex:402–409`):
  `IsConvexControlDesign`.
- Remark III.2 (`Draft-Safe-RL-Scenario.tex:412–413`): `remark_ccp_nonconvex`.
- Definition III.3 (`\label{scn_des}`, `Draft-Safe-RL-Scenario.tex:424–440`):
  `scenarioFeasibleSet`, `IsScenarioFeasible`, `IsScenarioOptimal`,
  `convex_scenarioFeasibleSet`, `isCompact_scenarioFeasibleSet`.
- Proposition III.4 (`\label{proposition-1}`, `Draft-Safe-RL-Scenario.tex:443–446`, Appendix
  `Draft-Safe-RL-Scenario.tex:828–844`): `proposition_1_affine_loss`, `proposition_1`.
- Sample-complexity bounds (Theorem III.6,
  `Draft-Safe-RL-Scenario.tex:461–463`): `sampleComplexityBoundLiteral`,
  `sampleComplexityBoundRepaired`.

## Formalization Notes

- `Draft-Safe-RL-Scenario.tex:462` prints
  `\frac{2}{\epsilon}\ln\frac{1}{\beta} + 2m + \frac{2m}{\epsilon}\ln\frac{1}{\beta}` with
  `\ln(1/\beta)` in the third term instead of `\ln(2/\epsilon)` (`\cite{calafiore2006scenario}`).
-/

public section

namespace Papers.arxiv_2309_10251

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Convex Control Design Assumption and Non-Convexity of `CCP^t(ε)` -/

section ConvexControlDesign

/-- Assumption `\ref{assum:convex}` (`Draft-Safe-RL-Scenario.tex:402–409`): `U` is convex and
closed, the cost `C` is convex on `U`, and for each `d ∈ D`, `u ↦ L u d` is continuous and convex
on `U`. -/
def IsConvexControlDesign {U_t D_t : Type*}
    [TopologicalSpace U_t] [AddCommMonoid U_t] [Module ℝ U_t]
    (U : Set U_t) (D : Set D_t) (C : U_t → ℝ) (L : U_t → D_t → ℝ) : Prop :=
  Convex ℝ U ∧ IsClosed U ∧ ConvexOn ℝ U C ∧
    ∀ d ∈ D, ContinuousOn (fun u ↦ L u d) U ∧ ConvexOn ℝ U (fun u ↦ L u d)

/-- Definitional unfolding of `IsConvexControlDesign`. -/
theorem isConvexControlDesign_def {U_t D_t : Type*}
    [TopologicalSpace U_t] [AddCommMonoid U_t] [Module ℝ U_t]
    (U : Set U_t) (D : Set D_t) (C : U_t → ℝ) (L : U_t → D_t → ℝ) :
    IsConvexControlDesign U D C L =
      (Convex ℝ U ∧ IsClosed U ∧ ConvexOn ℝ U C ∧
        ∀ d ∈ D, ContinuousOn (fun u ↦ L u d) U ∧ ConvexOn ℝ U (fun u ↦ L u d)) := by
  rfl

/-- Characterization of `IsConvexControlDesign`. -/
@[simp, grind =]
theorem isConvexControlDesign_iff {U_t D_t : Type*}
    [TopologicalSpace U_t] [AddCommMonoid U_t] [Module ℝ U_t]
    (U : Set U_t) (D : Set D_t) (C : U_t → ℝ) (L : U_t → D_t → ℝ) :
    IsConvexControlDesign U D C L ↔
      Convex ℝ U ∧ IsClosed U ∧ ConvexOn ℝ U C ∧
        ∀ d ∈ D, ContinuousOn (fun u ↦ L u d) U ∧ ConvexOn ℝ U (fun u ↦ L u d) :=
  Iff.rfl

/-- Strict convexity of `u ↦ ‖u‖^2` on any convex subset of an `InnerProductSpace ℝ E`. -/
theorem strictConvexOn_sq_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) :
    StrictConvexOn ℝ U (fun u ↦ ‖u‖ ^ 2) := by
  refine ⟨hU, fun u₁ _ u₂ _ hne a b ha hb hab ↦ ?_⟩
  have hdiff_pos : 0 < a * b * ‖u₁ - u₂‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
  have hid : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2 = a * b * ‖u₁ - u₂‖ ^ 2 := by
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    have hsq1 : ‖a • u₁ + b • u₂‖ ^ 2 =
        a ^ 2 * ‖u₁‖ ^ 2 + 2 * a * b * inner ℝ u₁ u₂ + b ^ 2 * ‖u₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hsq2 : ‖u₁ - u₂‖ ^ 2 = ‖u₁‖ ^ 2 - 2 * inner ℝ u₁ u₂ + ‖u₂‖ ^ 2 := norm_sub_sq_real u₁ u₂
    rw [hsq1, hsq2, hb_eq]
    ring
  simp only [smul_eq_mul]
  linarith

private lemma dirac_pair_half_apply {α : Type*} [MeasurableSpace α]
    (a b : α) {s : Set α} (hs : MeasurableSet s) :
    (((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) s) =
      (1 / 2 : ℝ≥0∞) * s.indicator 1 a + (1 / 2 : ℝ≥0∞) * s.indicator 1 b := by
  simp [Measure.dirac_apply' _ hs]

/-- **Remark (`Draft-Safe-RL-Scenario.tex:412–413`)**: even when `IsConvexControlDesign` holds,
the chance-constrained feasible set `{u | IsCCPFeasible P D L ε U u}` need not be convex. -/
theorem remark_ccp_nonconvex :
    ∃ (U D : Set (EuclideanSpace ℝ (Fin 1))) (C : EuclideanSpace ℝ (Fin 1) → ℝ)
      (L : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 1))) (ε : ℝ),
      IsProbabilityMeasure P ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
        IsConvexControlDesign U D C L ∧
        ¬ Convex ℝ {u | IsCCPFeasible P D L ε U u} := by
  let uNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let uPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let d₀ : EuclideanSpace ℝ (Fin 1) := 0
  let d₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let U : Set (EuclideanSpace ℝ (Fin 1)) := controlBox uNeg uPos
  let D : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let C : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let L : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u d ↦ (1 - 2 * d 0) * u 0 + 1 / 2
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac d₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac d₁
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [dirac_pair_half_apply d₀ d₁ MeasurableSet.univ]
    simpa using ENNReal.add_halves 1
  have hDesign : IsConvexControlDesign U D C L := by
    refine ⟨convex_controlBox uNeg uPos, isClosed_controlBox uNeg uPos,
      convexOn_const 0 (convex_controlBox uNeg uPos), fun d _ ↦ ⟨?_, ?_⟩⟩
    · refine ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous).add
        continuous_const).continuousOn
    · refine ⟨convex_controlBox uNeg uPos, fun u₁ _ u₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        (1 - 2 * d 0) * (a * u₁ 0 + b * u₂ 0) + 1 / 2
          = a * ((1 - 2 * d 0) * u₁ 0) + b * ((1 - 2 * d 0) * u₂ 0) + (a + b) * (1 / 2) := by
              rw [hab]; ring
        _ = a * ((1 - 2 * d 0) * u₁ 0 + 1 / 2) + b * ((1 - 2 * d 0) * u₂ 0 + 1 / 2) := by ring
  have hL_meas : ∀ u, MeasurableSet {d ∈ D | L u d ≤ 0} := fun u ↦ by
    have hcont : Continuous (fun d : EuclideanSpace ℝ (Fin 1) ↦ L u d) :=
      ((continuous_const.sub (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous)).mul continuous_const).add
        continuous_const
    have heq : {d ∈ D | L u d ≤ 0} = (fun d ↦ L u d) ⁻¹' Iic 0 := by
      ext d; simp [D]
    rw [heq]
    exact (isClosed_Iic.preimage hcont).measurableSet
  have huNeg_feas : IsCCPFeasible P D L (3 / 5) U uNeg := by
    rw [isCCPFeasible_iff]
    refine ⟨(mem_controlBox_iff uNeg uPos uNeg).mpr
      (fun i ↦ by fin_cases i; norm_num [uNeg, uPos]), ?_⟩
    rw [satisfiedProb_def, Measure.real, dirac_pair_half_apply d₀ d₁ (hL_meas uNeg)]
    have hd₀ : d₀ ∈ {d ∈ D | L uNeg d ≤ 0} := by
      simp [D, L, d₀, uNeg]; norm_num
    have hd₁ : d₁ ∉ {d ∈ D | L uNeg d ≤ 0} := by
      simp [D, L, d₁, uNeg]; norm_num
    rw [Set.indicator_of_mem hd₀, Set.indicator_of_notMem hd₁, Pi.one_apply, mul_one, mul_zero,
      add_zero, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have huPos_feas : IsCCPFeasible P D L (3 / 5) U uPos := by
    rw [isCCPFeasible_iff]
    refine ⟨(mem_controlBox_iff uNeg uPos uPos).mpr
      (fun i ↦ by fin_cases i; norm_num [uNeg, uPos]), ?_⟩
    rw [satisfiedProb_def, Measure.real, dirac_pair_half_apply d₀ d₁ (hL_meas uPos)]
    have hd₀ : d₀ ∉ {d ∈ D | L uPos d ≤ 0} := by
      simp [D, L, d₀, uPos]; norm_num
    have hd₁ : d₁ ∈ {d ∈ D | L uPos d ≤ 0} := by
      simp [D, L, d₁, uPos]; norm_num
    rw [Set.indicator_of_notMem hd₀, Set.indicator_of_mem hd₁, Pi.one_apply, mul_zero, mul_one,
      zero_add, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  refine ⟨U, D, C, L, P, 3 / 5, hP, ⟨by norm_num, by norm_num⟩, hDesign, fun hconv ↦ ?_⟩
  have hmid := hconv huNeg_feas huPos_feas (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • uNeg + (1 / 2 : ℝ) • uPos = 0 := by
    ext i
    fin_cases i
    simp [uNeg, uPos]
  change IsCCPFeasible P D L (3 / 5) U ((1 / 2 : ℝ) • uNeg + (1 / 2 : ℝ) • uPos) at hmid
  rw [hzero, isCCPFeasible_iff, satisfiedProb_def, Measure.real,
    dirac_pair_half_apply d₀ d₁ (hL_meas 0)] at hmid
  have hd₀ : d₀ ∉ {d ∈ D | L 0 d ≤ 0} := by simp [D, L]
  have hd₁ : d₁ ∉ {d ∈ D | L 0 d ≤ 0} := by simp [D, L]
  rw [Set.indicator_of_notMem hd₀, Set.indicator_of_notMem hd₁] at hmid
  simp only [mul_zero, add_zero, ENNReal.toReal_zero] at hmid
  norm_num at hmid

end ConvexControlDesign

/-! ### 2. Scenario Design (`RCP^t_N`) and Proposition III.4 -/

section ScenarioProgram

/-- Feasible set of the finite-sample scenario program `RCP^t_N` (`\label{scn_des}`,
`Draft-Safe-RL-Scenario.tex:430–438`), defined on top of `VariationalAnalysis.sampledFeasSet`. -/
def scenarioFeasibleSet {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (L : U_t → D_t → ℝ) (samples : Fin N → D_t) : Set U_t :=
  VariationalAnalysis.sampledFeasSet U (Set.Iic (0 : ℝ)) (fun d u ↦ L u d) samples

/-- Definitional unfolding of `scenarioFeasibleSet`. -/
theorem scenarioFeasibleSet_def {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (L : U_t → D_t → ℝ) (samples : Fin N → D_t) :
    scenarioFeasibleSet U L samples = {u ∈ U | ∀ i : Fin N, L u (samples i) ≤ 0} := by
  rfl

/-- Bridge identification with `VariationalAnalysis.sampledFeasSet`. -/
theorem scenarioFeasibleSet_eq_sampledFeasSet {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (L : U_t → D_t → ℝ) (samples : Fin N → D_t) :
    scenarioFeasibleSet U L samples =
      VariationalAnalysis.sampledFeasSet U (Set.Iic (0 : ℝ)) (fun d u ↦ L u d) samples := by
  rfl

/-- Membership characterization of `scenarioFeasibleSet`. -/
@[simp, grind =]
theorem mem_scenarioFeasibleSet_iff {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (L : U_t → D_t → ℝ) (samples : Fin N → D_t) (u : U_t) :
    u ∈ scenarioFeasibleSet U L samples ↔ u ∈ U ∧ ∀ i : Fin N, L u (samples i) ≤ 0 :=
  Iff.rfl

/-- Feasibility predicate for `RCP^t_N`. -/
def IsScenarioFeasible {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (L : U_t → D_t → ℝ) (samples : Fin N → D_t) (u : U_t) : Prop :=
  u ∈ scenarioFeasibleSet U L samples

/-- Definitional unfolding of `IsScenarioFeasible`. -/
theorem isScenarioFeasible_def {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (L : U_t → D_t → ℝ) (samples : Fin N → D_t) (u : U_t) :
    IsScenarioFeasible U L samples u = (u ∈ U ∧ ∀ i : Fin N, L u (samples i) ≤ 0) := by
  rfl

/-- Characterization of `IsScenarioFeasible`. -/
@[simp, grind =]
theorem isScenarioFeasible_iff {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (L : U_t → D_t → ℝ) (samples : Fin N → D_t) (u : U_t) :
    IsScenarioFeasible U L samples u ↔ u ∈ U ∧ ∀ i : Fin N, L u (samples i) ≤ 0 :=
  Iff.rfl

/-- Optimality predicate for `RCP^t_N`. -/
def IsScenarioOptimal {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (C : U_t → ℝ) (L : U_t → D_t → ℝ) (samples : Fin N → D_t)
    (uStar : U_t) : Prop :=
  IsOptimalSolution C (scenarioFeasibleSet U L samples) uStar

/-- Definitional unfolding of `IsScenarioOptimal`. -/
theorem isScenarioOptimal_def {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (C : U_t → ℝ) (L : U_t → D_t → ℝ) (samples : Fin N → D_t)
    (uStar : U_t) :
    IsScenarioOptimal U C L samples uStar =
      IsOptimalSolution C (scenarioFeasibleSet U L samples) uStar := by
  rfl

/-- Characterization of `IsScenarioOptimal`. -/
@[simp, grind =]
theorem isScenarioOptimal_iff {U_t D_t : Type*} {N : ℕ}
    (U : Set U_t) (C : U_t → ℝ) (L : U_t → D_t → ℝ) (samples : Fin N → D_t)
    (uStar : U_t) :
    IsScenarioOptimal U C L samples uStar ↔
      uStar ∈ scenarioFeasibleSet U L samples ∧ IsMinOn C (scenarioFeasibleSet U L samples) uStar :=
  isOptimalSolution_iff C (scenarioFeasibleSet U L samples) uStar

/-- Convexity of `scenarioFeasibleSet` when `U` is convex and each sampled loss
`u ↦ L u (samples i)` is convex on `U`. -/
theorem convex_scenarioFeasibleSet {U_t D_t : Type*} {N : ℕ}
    [AddCommMonoid U_t] [Module ℝ U_t]
    {U : Set U_t} {L : U_t → D_t → ℝ} {samples : Fin N → D_t}
    (hU : Convex ℝ U) (hL : ∀ i : Fin N, ConvexOn ℝ U (fun u ↦ L u (samples i))) :
    Convex ℝ (scenarioFeasibleSet U L samples) := by
  rw [scenarioFeasibleSet_eq_sampledFeasSet]
  exact VariationalAnalysis.sampledFeasSet_convex_of_convex hU fun i ↦ (hL i).convex_le 0

/-- Convexity of `scenarioFeasibleSet` under `IsConvexControlDesign` when all samples lie in `D`. -/
theorem convex_scenarioFeasibleSet_of_design {U_t D_t : Type*} {N : ℕ}
    [TopologicalSpace U_t] [AddCommMonoid U_t] [Module ℝ U_t]
    {U : Set U_t} {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ} {samples : Fin N → D_t}
    (hDesign : IsConvexControlDesign U D C L) (hsamp : ∀ i : Fin N, samples i ∈ D) :
    Convex ℝ (scenarioFeasibleSet U L samples) :=
  convex_scenarioFeasibleSet hDesign.1 fun i ↦ (hDesign.2.2.2 (samples i) (hsamp i)).2

/-- Compactness of `scenarioFeasibleSet` when `U` is compact and each sampled loss is continuous
on `U`. -/
theorem isCompact_scenarioFeasibleSet {U_t D_t : Type*} {N : ℕ}
    [TopologicalSpace U_t] {U : Set U_t} {L : U_t → D_t → ℝ} {samples : Fin N → D_t}
    (hU : IsCompact U) (hL : ∀ i : Fin N, ContinuousOn (fun u ↦ L u (samples i)) U) :
    IsCompact (scenarioFeasibleSet U L samples) := by
  rw [scenarioFeasibleSet_eq_sampledFeasSet]
  exact VariationalAnalysis.sampledFeasSet_isCompact hU isClosed_Iic hL

/-- Exact affine combination identity for `uncertainCbfLoss` with `affineCbf p q`
(`Draft-Safe-RL-Scenario.tex:828–844`, Appendix proof of Proposition III.4). -/
theorem proposition_1_affine_loss {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (q η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    uncertainCbfLoss (controlAffineStep f g) (affineCbf p q) η x (a • u₁ + b • u₂) d =
      a * uncertainCbfLoss (controlAffineStep f g) (affineCbf p q) η x u₁ d +
        b * uncertainCbfLoss (controlAffineStep f g) (affineCbf p q) η x u₂ d := by
  rw [rem_cbf_uncertainty_e1_eq, rem_cbf_uncertainty_e1_eq, rem_cbf_uncertainty_e1_eq,
    controlAffineStep_convex_comb f g x u₁ u₂ d hab, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  calc
    -(a * inner ℝ p (controlAffineStep f g x u₁ d) +
          b * inner ℝ p (controlAffineStep f g x u₂ d) + q) +
        (1 - η) * (inner ℝ p x + q)
      = -(a * inner ℝ p (controlAffineStep f g x u₁ d) +
            b * inner ℝ p (controlAffineStep f g x u₂ d) + (a + b) * q) +
          (a + b) * ((1 - η) * (inner ℝ p x + q)) := by rw [hab, one_mul, one_mul]
    _ = a * (-(inner ℝ p (controlAffineStep f g x u₁ d) + q) + (1 - η) * (inner ℝ p x + q)) +
          b * (-(inner ℝ p (controlAffineStep f g x u₂ d) + q) + (1 - η) * (inner ℝ p x + q)) := by
        ring

/-- **Proposition `\ref{proposition-1}` (`Draft-Safe-RL-Scenario.tex:443–446`)**: for the affine
CBF `affineCbf p q` (`Example E1`) and any convex closed admissible set `U` (in particular
`controlBox uₗ uₕ`) with convex objective `C`, the scenario design problem `RCP^t_N` satisfies
`IsConvexControlDesign` and has a convex feasible set. -/
theorem proposition_1 {n m N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (q η : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U) (hU_closed : IsClosed U)
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {C : EuclideanSpace ℝ (Fin m) → ℝ} (hC : ConvexOn ℝ U C)
    (samples : Fin N → EuclideanSpace ℝ (Fin n)) :
    let L := uncertainCbfLoss (controlAffineStep f g) (affineCbf p q) η x
    IsConvexControlDesign U D C L ∧ Convex ℝ (scenarioFeasibleSet U L samples) := by
  intro L
  have hL_cont : ∀ d, Continuous (fun u ↦ L u d) := fun d ↦ by
    have heq : (fun u ↦ L u d) = fun u ↦
        -((innerSL ℝ p) (controlAffineStep f g x u d) + q) + (1 - η) * (inner ℝ p x + q) := by
      ext u
      exact rem_cbf_uncertainty_e1_eq f g p q η x u d
    rw [heq]
    exact (((innerSL ℝ p).continuous.comp
      (continuous_controlAffineStep_control f g x d)).add continuous_const).neg.add
      continuous_const
  have hL_conv : ∀ d, ConvexOn ℝ U (fun u ↦ L u d) := fun d ↦ by
    refine ⟨hU_conv, fun u₁ _ u₂ _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    exact (proposition_1_affine_loss f g p q η x u₁ u₂ d hab).le
  have hDesign : IsConvexControlDesign U D C L :=
    ⟨hU_conv, hU_closed, hC, fun d _ ↦ ⟨(hL_cont d).continuousOn, hL_conv d⟩⟩
  exact ⟨hDesign, convex_scenarioFeasibleSet hU_conv fun i ↦ hL_conv (samples i)⟩

end ScenarioProgram

/-! ### 3. Sample-Complexity Lower Bounds (`\ref{thm:num_sample}`) -/

section SampleComplexityBounds

/-- Literally printed sample-complexity lower bound in `\label{thm:num_sample}` and
`\label{thm:solvability}` (`Draft-Safe-RL-Scenario.tex:462, 495`), containing `\ln(1/\beta)` in the
third term instead of `\ln(2/\epsilon)`. -/
noncomputable def sampleComplexityBoundLiteral (ε β : ℝ) (m : ℕ) : ℝ :=
  2 / ε * Real.log (1 / β) + 2 * (m : ℝ) + 2 * (m : ℝ) / ε * Real.log (1 / β)

/-- Definitional unfolding of `sampleComplexityBoundLiteral`. -/
theorem sampleComplexityBoundLiteral_def (ε β : ℝ) (m : ℕ) :
    sampleComplexityBoundLiteral ε β m =
      2 / ε * Real.log (1 / β) + 2 * (m : ℝ) + 2 * (m : ℝ) / ε * Real.log (1 / β) := by
  rfl

/-- Pointwise evaluation of `sampleComplexityBoundLiteral`. -/
@[simp, grind =]
theorem sampleComplexityBoundLiteral_apply (ε β : ℝ) (m : ℕ) :
    sampleComplexityBoundLiteral ε β m =
      2 / ε * Real.log (1 / β) + 2 * (m : ℝ) + 2 * (m : ℝ) / ε * Real.log (1 / β) := by
  rfl

/-- Repaired Calafiore–Campi (2006) sample-complexity lower bound with `\ln(2/\epsilon)` in the
third term (`\cite[Theorem 1]{calafiore2006scenario}`). -/
noncomputable def sampleComplexityBoundRepaired (ε β : ℝ) (m : ℕ) : ℝ :=
  2 / ε * Real.log (1 / β) + 2 * (m : ℝ) + 2 * (m : ℝ) / ε * Real.log (2 / ε)

/-- Definitional unfolding of `sampleComplexityBoundRepaired`. -/
theorem sampleComplexityBoundRepaired_def (ε β : ℝ) (m : ℕ) :
    sampleComplexityBoundRepaired ε β m =
      2 / ε * Real.log (1 / β) + 2 * (m : ℝ) + 2 * (m : ℝ) / ε * Real.log (2 / ε) := by
  rfl

/-- Pointwise evaluation of `sampleComplexityBoundRepaired`. -/
@[simp, grind =]
theorem sampleComplexityBoundRepaired_apply (ε β : ℝ) (m : ℕ) :
    sampleComplexityBoundRepaired ε β m =
      2 / ε * Real.log (1 / β) + 2 * (m : ℝ) + 2 * (m : ℝ) / ε * Real.log (2 / ε) := by
  rfl

end SampleComplexityBounds

end Papers.arxiv_2309_10251
