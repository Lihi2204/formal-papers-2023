module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Terpin, Nicolas Lanzetti, Florian
   Dörfler, "Dynamic Programming in Probability Spaces via Optimal Transport", arXiv:2302.13550
   (v1), https://arxiv.org/abs/2302.13550, DOI: https://doi.org/10.1137/23M1560902. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2302_13550.TwoMarginal
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Constraint
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Worked Examples for Probability-Space Dynamic Programming

Formalizes the worked examples of Terpin, Lanzetti, and Dörfler
(*Dynamic Programming in Probability Spaces via Optimal Transport*):

- Multi-agent empirical measures on arbitrary measurable spaces, verified on the three-cell grid
  `GridState`, its input space `GridInput`, and `EuclideanSpace ℝ (Fin 2)`; non-deterministic and
  deterministic state-input distributions, pushforward dynamics, Wasserstein-1 / expected-effort
  stage and terminal costs, and a witness showing why `{0, 1}` inputs fail to reach `+1` from `-1`.
- Linear-integrator particle dynamics with quadratic input effort and terminal equality barrier on
  real inner-product spaces and `EuclideanSpace ℝ (Fin n)`: closed-form ground cost-to-go,
  optimal linear feedback, quadratic Wasserstein cost-to-go, existence of optimal lifted
  state-input plans, deterministic Monge simplification, and counterexample to the paper's
  `(N - k) / N^2` typo at `N = 2, k = 1`.
- Mass-splitting example on `ℝ`: exact step optimality of `u(x, y) = y`, unique optimal coupling
  splitting mass across `{-1, +1}`, and strict suboptimality of every deterministic policy.

## Main declarations

- Empirical measures: `Papers.arxiv_2302_13550.empiricalMeasure`,
  `Papers.arxiv_2302_13550.empiricalMeasure_def`,
  `Papers.arxiv_2302_13550.empiricalMeasure_eq_smul_sum`,
  `Papers.arxiv_2302_13550.instIsProbabilityMeasureEmpiricalMeasure`,
  `Papers.arxiv_2302_13550.empiricalMeasure_apply`,
  `Papers.arxiv_2302_13550.map_empiricalMeasure`,
  `Papers.arxiv_2302_13550.lintegral_empiricalMeasure`,
  `Papers.arxiv_2302_13550.map_empiricalMeasure_feedback`,
  `Papers.arxiv_2302_13550.probFeedbackStateTraj_empiricalMeasure`,
  `Papers.arxiv_2302_13550.multiAgent_trajectoryCost_eq_probTrajectoryCost`.
- Grid robots: `Papers.arxiv_2302_13550.GridState`, `Papers.arxiv_2302_13550.GridInput`,
  `Papers.arxiv_2302_13550.instPolishSpaceGridState`,
  `Papers.arxiv_2302_13550.instPolishSpaceGridInput`,
  `Papers.arxiv_2302_13550.gridDynamics`, `Papers.arxiv_2302_13550.gridRobotsInit`,
  `Papers.arxiv_2302_13550.gridRobotsPlanOne`, `Papers.arxiv_2302_13550.gridRobotsPlanTwo`,
  `Papers.arxiv_2302_13550.not_exists_graphPlan_gridRobotsPlanOne`,
  `Papers.arxiv_2302_13550.exists_graphPlan_gridRobotsPlanTwo`,
  `Papers.arxiv_2302_13550.map_gridDynamics_gridRobotsPlanOne`,
  `Papers.arxiv_2302_13550.map_gridDynamics_gridRobotsPlanTwo`,
  `Papers.arxiv_2302_13550.transportCost_gridRobotsTerminalCost`,
  `Papers.arxiv_2302_13550.transportCost_gridRobotsStageCost`,
  `Papers.arxiv_2302_13550.gridNegOne_mul_zeroOne_ne_posOne`,
  `Papers.arxiv_2302_13550.map_mul_zeroOne_apply_posOne_eq_zero`.
- Linear integrator: `Papers.arxiv_2302_13550.integratorDyn`,
  `Papers.arxiv_2302_13550.integratorStageCost`,
  `Papers.arxiv_2302_13550.integratorTerminalCost`,
  `Papers.arxiv_2302_13550.integratorFeedback`,
  `Papers.arxiv_2302_13550.transportCost_integratorStageCost`,
  `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo_integrator_castSucc`,
  `Papers.arxiv_2302_13550.twoMarginalDpaStepCost_integrator_feedback`,
  `Papers.arxiv_2302_13550.probCostToGo_integrator_castSucc`,
  `Papers.arxiv_2302_13550.probOptimalCost_integrator`,
  `Papers.arxiv_2302_13550.exists_optimal_plan_integrator`,
  `Papers.arxiv_2302_13550.probCostToGo_integrator_liftedMapPlan_eq`,
  `Papers.arxiv_2302_13550.probCostToGo_integrator_euclidean`,
  `Papers.arxiv_2302_13550.probOptimalCost_integrator_euclidean`,
  `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo_integrator_finTwo_one_ne`,
  `Papers.arxiv_2302_13550.probCostToGo_integrator_finTwo_one_ne`.
- Mass splitting: `Papers.arxiv_2302_13550.splitDyn`,
  `Papers.arxiv_2302_13550.splitStageCost`,
  `Papers.arxiv_2302_13550.splitTerminalCost`, `Papers.arxiv_2302_13550.splitInit`,
  `Papers.arxiv_2302_13550.splitTarget`,
  `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo_split_zero`,
  `Papers.arxiv_2302_13550.twoMarginalDpaStepCost_split_optimal`,
  `Papers.arxiv_2302_13550.probOptimalCost_split_eq_zero`,
  `Papers.arxiv_2302_13550.isCoupling_split_unique`,
  `Papers.arxiv_2302_13550.liftedPlan_split_eq_and_optimal`,
  `Papers.arxiv_2302_13550.one_le_probCostToGo_after_graphPlan_split`,
  `Papers.arxiv_2302_13550.not_exists_graphPlan_eq_liftedPlan_split`.

## Source correspondence

- `sections/1_Introduction.tex`: `\label{example:multi-agent}`.
- `sections/3A_Problem.tex`: `\label{example:robots}`, `\label{example:robots:cost}`.
- `sections/5_Examples.tex`:
  `\label{example:dynamics-integrator:effort-input}`, `\label{example:split-necessary}`.

## Formalization notes

Two minor repairable source slips in `arXiv:2302.13550v1` are verified by compiling
counterexamples and formalized in repaired form:

- `sections/3A_Problem.tex:72`: writes `{0, 1}` instead of
  `{-1, 0}` for the grid input set (contrary to `v_k = -1` on the same line, both tables, and the
  later multi-marginal example); refuted by `gridNegOne_mul_zeroOne_ne_posOne` and
  `map_mul_zeroOne_apply_posOne_eq_zero`, and formalized on `{-1, 0}` via `GridInput`.
- `sections/5_Examples.tex:10,25–29`: writes `(N - k) / N ^ 2`
  instead of `1 / (N - k)` for the integrator cost-to-go coefficient; repaired in
  `twoMarginalGroundCostToGo_integrator_castSucc` and `probCostToGo_integrator_castSucc`, and
  refuted at `N = 2, k = 1` by `twoMarginalGroundCostToGo_integrator_finTwo_one_ne` and
  `probCostToGo_integrator_finTwo_one_ne`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2302_13550

namespace Papers.arxiv_2302_13550

/-! ### Private measure and arithmetic helpers -/

section Helpers

private lemma twoDirac_isProbability {α : Type*} [MeasurableSpace α] {w₁ w₂ : ℝ≥0∞}
    (hw : w₁ + w₂ = 1) (x₁ x₂ : α) :
    IsProbabilityMeasure (w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂) :=
  ⟨by simp [hw]⟩

private lemma twoDirac_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (w₁ w₂ : ℝ≥0∞) (x₁ x₂ : α) {f : α → β} (hf : Measurable f) :
    (w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂).map f =
      w₁ • Measure.dirac (f x₁) + w₂ • Measure.dirac (f x₂) := by
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Measure.map_dirac' hf]

private lemma threeDirac_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (w₁ w₂ w₃ : ℝ≥0∞) (x₁ x₂ x₃ : α) {f : α → β} (hf : Measurable f) :
    (w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂ + w₃ • Measure.dirac x₃).map f =
      w₁ • Measure.dirac (f x₁) + w₂ • Measure.dirac (f x₂) + w₃ • Measure.dirac (f x₃) := by
  rw [Measure.map_add _ _ hf, twoDirac_map w₁ w₂ x₁ x₂ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]

private lemma twoDirac_lintegral {α : Type*} [MeasurableSpace α] (w₁ w₂ : ℝ≥0∞)
    (x₁ x₂ : α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂) = w₁ * f x₁ + w₂ * f x₂ := by
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, lintegral_dirac' _ hf, smul_eq_mul, smul_eq_mul]

private lemma twoDirac_apply {α : Type*} [MeasurableSpace α] (w₁ w₂ : ℝ≥0∞) (x₁ x₂ : α)
    {s : Set α} (hs : MeasurableSet s) :
    (w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂) s =
      w₁ * s.indicator 1 x₁ + w₂ * s.indicator 1 x₂ := by
  simp [Measure.dirac_apply' _ hs]

private lemma ennreal_one_fifth_add_three_tenths : (1 / 5 : ℝ≥0∞) + 3 / 10 = 1 / 2 := by
  rw [show (1 / 5 : ℝ≥0∞) = ((1 / 5 : ℝ≥0) : ℝ≥0∞) by simp,
    show (3 / 10 : ℝ≥0∞) = ((3 / 10 : ℝ≥0) : ℝ≥0∞) by simp,
    show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (by norm_num)

private lemma ennreal_one_fifth_add_one_half : (1 / 5 : ℝ≥0∞) + 1 / 2 = 7 / 10 := by
  rw [show (1 / 5 : ℝ≥0∞) = ((1 / 5 : ℝ≥0) : ℝ≥0∞) by simp,
    show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp,
    show (7 / 10 : ℝ≥0∞) = ((7 / 10 : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (by norm_num)

private lemma ennreal_ne_of_toReal_ne {a b : ℝ≥0∞} (h : a.toReal ≠ b.toReal) : a ≠ b :=
  fun hab ↦ h (congrArg ENNReal.toReal hab)

end Helpers

/-! ### Empirical measures and multi-agent grid robots -/

section EmpiricalMeasure

variable {α : Type*} [MeasurableSpace α] {M : ℕ} [NeZero M]

/-- The empirical probability measure `(M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (x i)` of a
nonempty finite fleet `x : Fin M → α`. -/
def empiricalMeasure (x : Fin M → α) : Measure α :=
  (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.empiricalMeasure`. -/
theorem empiricalMeasure_def (x : Fin M → α) :
    empiricalMeasure x = (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := rfl

/-- Explicit normalized Dirac-sum formula for `Papers.arxiv_2302_13550.empiricalMeasure`. -/
theorem empiricalMeasure_eq_smul_sum (x : Fin M → α) :
    empiricalMeasure x = (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (x i) := by
  rw [empiricalMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin, Finset.smul_sum]

/-- Every empirical measure of a nonempty finite fleet is a probability measure. -/
scoped instance instIsProbabilityMeasureEmpiricalMeasure (x : Fin M → α) :
    IsProbabilityMeasure (empiricalMeasure x) := by
  rw [empiricalMeasure_def]; infer_instance

/-- Evaluation of `Papers.arxiv_2302_13550.empiricalMeasure` on a measurable set. -/
theorem empiricalMeasure_apply (x : Fin M → α) {s : Set α} (hs : MeasurableSet s) :
    empiricalMeasure x s = (M : ℝ≥0∞)⁻¹ * ∑ i : Fin M, s.indicator (1 : α → ℝ≥0∞) (x i) := by
  rw [empiricalMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
    Fintype.card_fin]

/-- Pushing an empirical measure forward along a measurable map gives the empirical measure of
the image fleet. -/
@[simp]
theorem map_empiricalMeasure {β : Type*} [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    (x : Fin M → α) : (empiricalMeasure x).map f = empiricalMeasure (f ∘ x) := by
  rw [empiricalMeasure_def, empiricalMeasure_def,
    ← ProbabilityMeasure.toMeasure_map, TauCeti.Probability.map_empiricalMeasureOfFintype hf]

/-- Lebesgue integration against an empirical measure averages the integrand over the fleet. -/
theorem lintegral_empiricalMeasure (x : Fin M → α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(empiricalMeasure x) = (M : ℝ≥0∞)⁻¹ * ∑ i : Fin M, f (x i) := by
  rw [empiricalMeasure_def, TauCeti.Probability.lintegral_empiricalMeasureOfFintype hf,
    Fintype.card_fin]

/-- Multi-agent empirical fleet dynamics (`sections/1_Introduction.tex`): pushing an empirical
fleet measure `empiricalMeasure x` forward
along `z ↦ f (z, u z)` produces the empirical measure of `i ↦ f (x i, u (x i))`. -/
theorem map_empiricalMeasure_feedback {β : Type*} [MeasurableSpace β]
    {f : α × β → α} (hf : Measurable f) {u : α → β} (hu : Measurable u) (x : Fin M → α) :
    (empiricalMeasure x).map (fun z ↦ f (z, u z)) =
      empiricalMeasure (fun i ↦ f (x i, u (x i))) :=
  map_empiricalMeasure (hf.comp (measurable_id.prodMk hu)) x

/-- Multi-agent empirical state trajectory (`sections/1_Introduction.tex`): pushing an initial
empirical fleet `empiricalMeasure x₀` through
`probFeedbackStateTraj` under a measurable feedback policy `u` equals the empirical measure of the
agents' ground feedback trajectories `groundFeedbackTraj f (x₀ i) u k` at every stage `k`. -/
theorem probFeedbackStateTraj_empiricalMeasure {N : ℕ} {X : Fin (N + 1) → Type*}
    {U : Fin N → Type*} [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    (x₀ : Fin M → X 0) {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k))
    (k : Fin (N + 1)) :
    probFeedbackStateTraj f (empiricalMeasure x₀) u k =
      empiricalMeasure (fun i ↦ groundFeedbackTraj f (x₀ i) u k) := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have hm : Measurable (fun x ↦ f k (x, u k x)) := (hf k).comp (measurable_id.prodMk (hu k))
    rw [probFeedbackStateTraj_succ, ih, map_empiricalMeasure hm]
    rfl

/-- Multi-agent trajectory cost equivalence (`sections/1_Introduction.tex`,
`\eqref{equation:example:multi-agent}`,
`\eqref{equation:example:multi-agent:revised}`): for an initial empirical fleet
`empiricalMeasure x₀` and feedback policy `u`, the probability-space trajectory cost with fleet
coupling `c k` and agent-specific costs `g k`, `gN` equals the averaged agent ground costs plus the
fleet coupling transport cost along the empirical state trajectory. -/
theorem multiAgent_trajectoryCost_eq_probTrajectoryCost {N : ℕ} {X R : Fin (N + 1) → Type*}
    {U : Fin N → Type*} [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (R k)]
    [∀ k, MeasurableSpace (U k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    {c : ∀ k : Fin N, X k.castSucc × R k.castSucc → ℝ≥0∞} (hc : ∀ k, Measurable (c k))
    {g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    {gN : X (Fin.last N) → ℝ≥0∞} (hgN : Measurable gN)
    (x₀ : Fin M → X 0) {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k))
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) [IsProbabilityMeasure (ρ (Fin.last N))] :
    TauCeti.transportCost (fun q : X (Fin.last N) × R (Fin.last N) ↦ gN q.1)
        (probFeedbackStateTraj f (empiricalMeasure x₀) u (Fin.last N)) (ρ (Fin.last N)) +
      ∑ k : Fin N,
        TauCeti.transportCost
          (fun q : (X k.castSucc × U k) × R k.castSucc ↦ c k (q.1.1, q.2) + g k q.1)
          (TauCeti.graphPlan (u k) (probFeedbackStateTraj f (empiricalMeasure x₀) u k.castSucc))
          (ρ k.castSucc) =
      (M : ℝ≥0∞)⁻¹ * ∑ i : Fin M, gN (groundFeedbackTraj f (x₀ i) u (Fin.last N)) +
        ∑ k : Fin N,
          (TauCeti.transportCost (c k)
              (empiricalMeasure (fun i ↦ groundFeedbackTraj f (x₀ i) u k.castSucc))
              (ρ k.castSucc) +
            (M : ℝ≥0∞)⁻¹ *
              ∑ i : Fin M,
                g k (groundFeedbackTraj f (x₀ i) u k.castSucc,
                  u k (groundFeedbackTraj f (x₀ i) u k.castSucc))) := by
  rw [probTrajectoryCost_graphPlan_add hf hc hg (fun q ↦ gN q.1) (empiricalMeasure x₀) hu ρ]
  simp_rw [probFeedbackStateTraj_empiricalMeasure hf x₀ hu]
  rw [transportCost_fst_eq_lintegral _ (ρ (Fin.last N)) hgN.aemeasurable,
    lintegral_empiricalMeasure _ hgN]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hgk : Measurable (fun x ↦ g k (x, u k x)) := (hg k).comp (measurable_id.prodMk (hu k))
  rw [lintegral_empiricalMeasure _ hgk]

end EmpiricalMeasure

section GridRobots

/-- Three-cell grid state space `{-1, 0, 1} ⊆ ℝ`. -/
abbrev GridState : Type := ↥({(-1 : ℝ), 0, 1} : Set ℝ)

/-- Two-action grid input space `{-1, 0} ⊆ ℝ`. -/
abbrev GridInput : Type := ↥({(-1 : ℝ), 0} : Set ℝ)

private lemma isClosed_gridStateSet : IsClosed ({(-1 : ℝ), 0, 1} : Set ℝ) :=
  (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))).isClosed

private lemma isClosed_gridInputSet : IsClosed ({(-1 : ℝ), 0} : Set ℝ) :=
  (Set.Finite.insert _ (Set.finite_singleton _)).isClosed

/-- `GridState` is a Polish space as a closed subtype of `ℝ`. -/
scoped instance instPolishSpaceGridState : PolishSpace GridState :=
  isClosed_gridStateSet.isClosedEmbedding_subtypeVal.polishSpace

/-- `GridInput` is a Polish space as a closed subtype of `ℝ`. -/
scoped instance instPolishSpaceGridInput : PolishSpace GridInput :=
  isClosed_gridInputSet.isClosedEmbedding_subtypeVal.polishSpace

/-- Canonical state `-1` in `GridState`. -/
def gridNegOne : GridState := ⟨-1, by simp⟩
/-- Canonical state `0` in `GridState`. -/
def gridZero : GridState := ⟨0, by simp⟩
/-- Canonical state `1` in `GridState`. -/
def gridPosOne : GridState := ⟨1, by simp⟩
/-- Canonical input `-1` in `GridInput`. -/
def inputNegOne : GridInput := ⟨-1, by simp⟩
/-- Canonical input `0` in `GridInput`. -/
def inputZero : GridInput := ⟨0, by simp⟩

@[simp] theorem gridNegOne_coe : (gridNegOne : ℝ) = -1 := rfl
@[simp] theorem gridZero_coe : (gridZero : ℝ) = 0 := rfl
@[simp] theorem gridPosOne_coe : (gridPosOne : ℝ) = 1 := rfl
@[simp] theorem inputNegOne_coe : (inputNegOne : ℝ) = -1 := rfl
@[simp] theorem inputZero_coe : (inputZero : ℝ) = 0 := rfl

private lemma gridNegOne_ne_gridZero : gridNegOne ≠ gridZero :=
  fun h ↦ by have := congrArg Subtype.val h; norm_num at this

private lemma inputNegOne_ne_inputZero : inputNegOne ≠ inputZero :=
  fun h ↦ by have := congrArg Subtype.val h; norm_num at this

private lemma empiricalMeasure_finTwo_eq {α : Type*} [MeasurableSpace α] (x : Fin 2 → α) :
    empiricalMeasure x =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (x 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x 1) := by
  rw [empiricalMeasure_eq_smul_sum, Fin.sum_univ_two, smul_add, Nat.cast_ofNat, one_div]

/-- Non-vacuity witness: two-robot empirical state `![gridNegOne, gridZero]` on `GridState`,
together with its synthesized `IsProbabilityMeasure` and `BorelSpace` instances. -/
theorem empiricalMeasure_gridState_finTwo :
    IsProbabilityMeasure (empiricalMeasure ![gridNegOne, gridZero]) ∧
      empiricalMeasure ![gridNegOne, gridZero] =
        (1 / 2 : ℝ≥0∞) • Measure.dirac gridNegOne + (1 / 2 : ℝ≥0∞) • Measure.dirac gridZero :=
  ⟨inferInstance, empiricalMeasure_finTwo_eq _⟩

/-- Non-vacuity witness: two-robot empirical state in `EuclideanSpace ℝ (Fin 2)` as a Polish
Borel probability measure. -/
theorem empiricalMeasure_euclideanTwo_finTwo :
    let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    IsProbabilityMeasure (empiricalMeasure ![p₀, p₁]) ∧
      empiricalMeasure ![p₀, p₁] =
        (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ :=
  ⟨inferInstance, empiricalMeasure_finTwo_eq _⟩

/-- Grid robot multiplicative transition `f_k(x_k, v_k) = x_k * v_k` on `GridState × GridInput`. -/
def gridDynamics (p : GridState × GridInput) : GridState :=
  ⟨p.1.1 * p.2.1, by
    have hx := p.1.2; have hv := p.2.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hv
    rcases hx with hx | hx | hx <;> rcases hv with hv | hv <;> simp [hx, hv]⟩

/-- Definitional unfolding of `Papers.arxiv_2302_13550.gridDynamics`. -/
theorem gridDynamics_def (p : GridState × GridInput) :
    gridDynamics p = ⟨p.1.1 * p.2.1, by
      have hx := p.1.2; have hv := p.2.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hv
      rcases hx with hx | hx | hx <;> rcases hv with hv | hv <;> simp [hx, hv]⟩ := rfl

@[simp, grind =]
theorem gridDynamics_coe (p : GridState × GridInput) :
    (gridDynamics p : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := rfl

/-- `Papers.arxiv_2302_13550.gridDynamics` is continuous. -/
theorem continuous_gridDynamics : Continuous gridDynamics :=
  (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _

/-- `Papers.arxiv_2302_13550.gridDynamics` is Borel measurable. -/
@[fun_prop]
theorem measurable_gridDynamics : Measurable gridDynamics := continuous_gridDynamics.measurable

/-- Initial fleet state `μ_k = (1 / 2) δ_{-1} + (1 / 2) δ_0` on `GridState`. -/
def gridRobotsInit : Measure GridState :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac gridNegOne + (1 / 2 : ℝ≥0∞) • Measure.dirac gridZero

/-- Definitional unfolding of `Papers.arxiv_2302_13550.gridRobotsInit`. -/
theorem gridRobotsInit_def :
    gridRobotsInit =
      (1 / 2 : ℝ≥0∞) • Measure.dirac gridNegOne + (1 / 2 : ℝ≥0∞) • Measure.dirac gridZero := rfl

/-- `gridRobotsInit` is a probability measure on `GridState`. -/
scoped instance instIsProbabilityMeasureGridRobotsInit : IsProbabilityMeasure gridRobotsInit := by
  rw [gridRobotsInit_def]
  exact twoDirac_isProbability (by rw [one_div]; exact ENNReal.inv_two_add_inv_two) _ _

/-- Non-deterministic grid state-input distribution `λ_k^{(1)}`. -/
def gridRobotsPlanOne : Measure (GridState × GridInput) :=
  (1 / 5 : ℝ≥0∞) • Measure.dirac (gridNegOne, inputZero) +
    (3 / 10 : ℝ≥0∞) • Measure.dirac (gridNegOne, inputNegOne) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (gridZero, inputZero)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.gridRobotsPlanOne`. -/
theorem gridRobotsPlanOne_def :
    gridRobotsPlanOne =
      (1 / 5 : ℝ≥0∞) • Measure.dirac (gridNegOne, inputZero) +
        (3 / 10 : ℝ≥0∞) • Measure.dirac (gridNegOne, inputNegOne) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (gridZero, inputZero) := rfl

/-- `gridRobotsPlanOne` is a probability measure on `GridState × GridInput`. -/
scoped instance instIsProbabilityMeasureGridRobotsPlanOne :
    IsProbabilityMeasure gridRobotsPlanOne := by
  rw [gridRobotsPlanOne_def]
  exact ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [ennreal_one_fifth_add_three_tenths, one_div, ENNReal.inv_two_add_inv_two]⟩

/-- Deterministic grid state-input distribution `λ_k^{(2)}`. -/
def gridRobotsPlanTwo : Measure (GridState × GridInput) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (gridNegOne, inputNegOne) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (gridZero, inputZero)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.gridRobotsPlanTwo`. -/
theorem gridRobotsPlanTwo_def :
    gridRobotsPlanTwo =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (gridNegOne, inputNegOne) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (gridZero, inputZero) := rfl

/-- `gridRobotsPlanTwo` is a probability measure on `GridState × GridInput`. -/
scoped instance instIsProbabilityMeasureGridRobotsPlanTwo :
    IsProbabilityMeasure gridRobotsPlanTwo := by
  rw [gridRobotsPlanTwo_def]
  exact twoDirac_isProbability (by rw [one_div]; exact ENNReal.inv_two_add_inv_two) _ _

/-- The first marginal of `gridRobotsPlanOne` is `gridRobotsInit`. -/
theorem fst_gridRobotsPlanOne : gridRobotsPlanOne.fst = gridRobotsInit := by
  rw [Measure.fst, gridRobotsPlanOne_def, gridRobotsInit_def,
    threeDirac_map _ _ _ _ _ _ measurable_fst, ← add_smul, ennreal_one_fifth_add_three_tenths]

/-- The first marginal of `gridRobotsPlanTwo` is `gridRobotsInit`. -/
theorem fst_gridRobotsPlanTwo : gridRobotsPlanTwo.fst = gridRobotsInit := by
  rw [Measure.fst, gridRobotsPlanTwo_def, gridRobotsInit_def,
    twoDirac_map _ _ _ _ measurable_fst]

/-- `gridRobotsPlanOne` is non-deterministic: it is not induced by any feedback map
`u : GridState → GridInput`. -/
theorem not_exists_graphPlan_gridRobotsPlanOne :
    ¬ ∃ u : GridState → GridInput, TauCeti.graphPlan u gridRobotsInit = gridRobotsPlanOne := by
  rintro ⟨u, hu⟩
  have h1 : gridRobotsPlanOne {(gridNegOne, inputZero)} = 1 / 5 := by
    rw [gridRobotsPlanOne_def]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    have hne1 : (gridNegOne, inputZero) ≠ (gridNegOne, inputNegOne) :=
      fun h ↦ inputNegOne_ne_inputZero (congrArg Prod.snd h).symm
    have hne2 : (gridNegOne, inputZero) ≠ (gridZero, inputZero) :=
      fun h ↦ gridNegOne_ne_gridZero (congrArg Prod.fst h)
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa [eq_comm] using hne1),
      Set.indicator_of_notMem (by simpa [eq_comm] using hne2)]
    simp
  have hg1 : TauCeti.graphPlan u gridRobotsInit {(gridNegOne, inputZero)} =
      if u gridNegOne = inputZero then (1 / 2 : ℝ≥0∞) else 0 := by
    have hset : MeasurableSet {x : GridState | (x, u x) ∈ ({(gridNegOne, inputZero)} : Set _)} :=
      (measurable_id.prodMk (measurable_of_countable u)) (measurableSet_singleton _)
    rw [TauCeti.graphPlan_apply (measurable_of_countable u).aemeasurable
      (measurableSet_singleton _), gridRobotsInit_def, twoDirac_apply _ _ _ _ hset]
    by_cases h : u gridNegOne = inputZero <;> simp [h, gridNegOne_ne_gridZero.symm]
  rw [hu, h1] at hg1
  by_cases h : u gridNegOne = inputZero
  · rw [ite_eq_left h] at hg1; exact absurd (congrArg ENNReal.toReal hg1) (by norm_num)
  · rw [ite_eq_right h] at hg1; simp at hg1

/-- `gridRobotsPlanTwo` is deterministic, induced by the switching feedback law
`x ↦ if x = gridNegOne then inputNegOne else inputZero`. -/
theorem exists_graphPlan_gridRobotsPlanTwo :
    ∃ u : GridState → GridInput, TauCeti.graphPlan u gridRobotsInit = gridRobotsPlanTwo := by
  let u : GridState → GridInput := fun x ↦ if x = gridNegOne then inputNegOne else inputZero
  refine ⟨u, ?_⟩
  rw [gridRobotsInit_def, TauCeti.graphPlan_add, TauCeti.graphPlan_smul, TauCeti.graphPlan_smul,
    TauCeti.graphPlan_dirac, TauCeti.graphPlan_dirac]
  · simp [u, gridNegOne_ne_gridZero.symm, gridRobotsPlanTwo_def]
  all_goals exact (measurable_of_countable u).aemeasurable

/-- Pushforward of `gridRobotsPlanOne` under `gridDynamics` is `0.7 δ₀ + 0.3 δ₁`. -/
theorem map_gridDynamics_gridRobotsPlanOne :
    gridRobotsPlanOne.map gridDynamics =
      (7 / 10 : ℝ≥0∞) • Measure.dirac gridZero + (3 / 10 : ℝ≥0∞) • Measure.dirac gridPosOne := by
  have hd0 : gridDynamics (gridNegOne, inputZero) = gridZero := Subtype.ext (by simp)
  have hd1 : gridDynamics (gridNegOne, inputNegOne) = gridPosOne := Subtype.ext (by simp)
  have hd2 : gridDynamics (gridZero, inputZero) = gridZero := Subtype.ext (by simp)
  rw [gridRobotsPlanOne_def, threeDirac_map _ _ _ _ _ _ measurable_gridDynamics, hd0, hd1, hd2,
    add_right_comm, ← add_smul, ennreal_one_fifth_add_one_half]

/-- Pushforward of `gridRobotsPlanTwo` under `gridDynamics` is `0.5 δ₀ + 0.5 δ₁`. -/
theorem map_gridDynamics_gridRobotsPlanTwo :
    gridRobotsPlanTwo.map gridDynamics =
      (1 / 2 : ℝ≥0∞) • Measure.dirac gridZero + (1 / 2 : ℝ≥0∞) • Measure.dirac gridPosOne := by
  have hd1 : gridDynamics (gridNegOne, inputNegOne) = gridPosOne := Subtype.ext (by simp)
  have hd2 : gridDynamics (gridZero, inputZero) = gridZero := Subtype.ext (by simp)
  rw [gridRobotsPlanTwo_def, twoDirac_map _ _ _ _ measurable_gridDynamics, hd1, hd2, add_comm]

/-- Witness refuting the `{0, 1}` input typo: no `v ∈ {0, 1}` moves `gridNegOne` to `+1` under
multiplicative dynamics `x * v`. -/
theorem gridNegOne_mul_zeroOne_ne_posOne {v : ℝ} (hv : v ∈ ({(0 : ℝ), 1} : Set ℝ)) :
    (gridNegOne : ℝ) * v ≠ (gridPosOne : ℝ) := by
  rcases hv with rfl | rfl <;> norm_num

/-- Measure-level witness refuting the `{0, 1}` input typo: any convex combination over
`gridRobotsInit` using inputs in `{0, 1}` assigns zero mass to `{1}` after transition. -/
theorem map_mul_zeroOne_apply_posOne_eq_zero {v : ℝ} (hv : v ∈ ({(0 : ℝ), 1} : Set ℝ))
    (w : ℝ) :
    (((1 / 2 : ℝ≥0∞) • Measure.dirac (gridNegOne, v) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (gridZero, w)).map
        (fun p : GridState × ℝ ↦ (p.1 : ℝ) * p.2)) {(1 : ℝ)} = 0 := by
  have hm : Measurable (fun p : GridState × ℝ ↦ (p.1 : ℝ) * p.2) :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_snd |>.measurable
  rw [twoDirac_map _ _ _ _ hm, twoDirac_apply _ _ _ _ (measurableSet_singleton _)]
  have h1 : (gridNegOne : ℝ) * v ≠ 1 := gridNegOne_mul_zeroOne_ne_posOne hv
  rw [Set.indicator_of_notMem (by simpa using h1), Set.indicator_of_notMem (by simp)]
  simp

/-- Target fleet measure `ρ_N = (1 / 2) δ_{-1} + (1 / 2) δ_1` on `GridState`. -/
def gridRobotsRef : Measure GridState :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac gridNegOne + (1 / 2 : ℝ≥0∞) • Measure.dirac gridPosOne

/-- Definitional unfolding of `Papers.arxiv_2302_13550.gridRobotsRef`. -/
theorem gridRobotsRef_def :
    gridRobotsRef =
      (1 / 2 : ℝ≥0∞) • Measure.dirac gridNegOne + (1 / 2 : ℝ≥0∞) • Measure.dirac gridPosOne := rfl

/-- `gridRobotsRef` is a probability measure on `GridState`. -/
scoped instance instIsProbabilityMeasureGridRobotsRef : IsProbabilityMeasure gridRobotsRef := by
  rw [gridRobotsRef_def]
  exact twoDirac_isProbability (by rw [one_div]; exact ENNReal.inv_two_add_inv_two) _ _

/-- Terminal cost `V(x_N, y_N) = |x_N - y_N|` on `GridState`. -/
def gridRobotsTerminalCost (p : GridState × GridState) : ℝ≥0∞ := edist p.1 p.2

/-- Definitional unfolding of `Papers.arxiv_2302_13550.gridRobotsTerminalCost`. -/
theorem gridRobotsTerminalCost_def (p : GridState × GridState) :
    gridRobotsTerminalCost p = edist p.1 p.2 := rfl

/-- Stage cost `g_k((x_k, v_k), y_k) = α |v_k|` on `(GridState × GridInput) × GridState`. -/
def gridRobotsStageCost (α : ℝ≥0∞) (p : (GridState × GridInput) × GridState) : ℝ≥0∞ :=
  α * edist p.1.2 inputZero

/-- Definitional unfolding of `Papers.arxiv_2302_13550.gridRobotsStageCost`. -/
theorem gridRobotsStageCost_def (α : ℝ≥0∞) (p : (GridState × GridInput) × GridState) :
    gridRobotsStageCost α p = α * edist p.1.2 inputZero := rfl

/-- Terminal transport cost of `gridRobotsTerminalCost` equals the type-1 Wasserstein distance. -/
theorem transportCost_gridRobotsTerminalCost (μ ν : Measure GridState) :
    TauCeti.transportCost gridRobotsTerminalCost μ ν = TauCeti.wassersteinEDist 1 μ ν := by
  have hcost : gridRobotsTerminalCost = fun p : GridState × GridState ↦ edist p.1 p.2 :=
    funext gridRobotsTerminalCost_def
  rw [hcost]
  exact (TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist μ ν).symm

/-- Stage transport cost of `gridRobotsStageCost α` reduces to expected input effort
`α * ∫⁻ p, edist p.2 inputZero ∂lam`, independent of the reference `ρ`. -/
theorem transportCost_gridRobotsStageCost (α : ℝ≥0∞) (lam : Measure (GridState × GridInput))
    [IsProbabilityMeasure lam] (ρ : Measure GridState) [IsProbabilityMeasure ρ] :
    TauCeti.transportCost (gridRobotsStageCost α) lam ρ =
      α * ∫⁻ p, edist p.2 inputZero ∂lam := by
  let v : GridState × GridInput → ℝ≥0∞ := fun q ↦ α * edist q.2 inputZero
  have hm : Measurable (fun q : GridState × GridInput ↦ edist q.2 inputZero) :=
    continuous_edist.measurable.comp (measurable_snd.prodMk measurable_const)
  have hv : AEMeasurable v lam := (measurable_const.mul hm).aemeasurable
  change TauCeti.transportCost (fun q : (GridState × GridInput) × GridState ↦ v q.1) lam ρ =
    α * ∫⁻ p, edist p.2 inputZero ∂lam
  rw [transportCost_fst_eq_lintegral lam ρ hv]
  exact lintegral_const_mul α hm

end GridRobots

/-! ### Integrator particle dynamics and input effort -/

section Integrator

section Definitions

variable {E : Type*}

/-- Linear integrator dynamics `f_k(x_k, u_k) = x_k + u_k`. -/
def integratorDyn [Add E] (N : ℕ) (_ : Fin N) (p : E × E) : E := p.1 + p.2

/-- Quadratic control effort stage cost `g_k(x_k, u_k) = ‖u_k‖^2`. -/
def integratorStageCost [PseudoEMetricSpace E] [Zero E] (N : ℕ) (_ : Fin N) (p : E × E) : ℝ≥0∞ :=
  edist p.2 0 ^ (2 : ℝ)

/-- Terminal equality barrier `V(x_N, y_N) = 0` if `x_N = y_N` and `∞` otherwise. -/
def integratorTerminalCost (E : Type*) (p : E × E) : ℝ≥0∞ :=
  TauCeti.transportConstraintCost {q : E × E | q.1 = q.2} p

/-- Optimal linear feedback law `u_k(x_k, y_N) = (y_N - x_k) / (N - k)`. -/
def integratorFeedback [Sub E] [SMul ℝ E] (N : ℕ) (k : Fin N) (p : E × E) : E :=
  ((N - k.1 : ℝ)⁻¹) • (p.2 - p.1)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.integratorDyn`. -/
theorem integratorDyn_def [Add E] (N : ℕ) (k : Fin N) (p : E × E) :
    integratorDyn N k p = p.1 + p.2 := rfl

/-- Definitional unfolding of `Papers.arxiv_2302_13550.integratorStageCost`. -/
theorem integratorStageCost_def [PseudoEMetricSpace E] [Zero E] (N : ℕ) (k : Fin N) (p : E × E) :
    integratorStageCost N k p = edist p.2 0 ^ (2 : ℝ) := rfl

/-- Definitional unfolding of `Papers.arxiv_2302_13550.integratorTerminalCost`. -/
theorem integratorTerminalCost_def (p : E × E) :
    integratorTerminalCost E p = TauCeti.transportConstraintCost {q : E × E | q.1 = q.2} p := rfl

/-- Definitional unfolding of `Papers.arxiv_2302_13550.integratorFeedback`. -/
theorem integratorFeedback_def [Sub E] [SMul ℝ E] (N : ℕ) (k : Fin N) (p : E × E) :
    integratorFeedback N k p = ((N - k.1 : ℝ)⁻¹) • (p.2 - p.1) := rfl

end Definitions

section GroundIntegrator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma edist_sq_eq_ofReal_norm_sq (a b : E) :
    edist a b ^ (2 : ℝ) = ENNReal.ofReal (‖a - b‖ ^ 2) := by
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

private lemma inner_step_identity {m : ℕ} (hm : 2 ≤ m) (u d : E) :
    ‖u‖ ^ 2 + ((m - 1 : ℝ)⁻¹) * ‖u - d‖ ^ 2 =
      ((m : ℝ) / (m - 1 : ℝ)) * ‖u - ((m : ℝ)⁻¹) • d‖ ^ 2 + ((m : ℝ)⁻¹) * ‖d‖ ^ 2 := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  rw [norm_sub_sq_real u d, norm_sub_sq_real u (((m : ℝ)⁻¹) • d), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)), inner_smul_right]
  field_simp [hm0, hm1]
  ring

omit [InnerProductSpace ℝ E] in
private lemma ofReal_inv_nat_mul_norm_sq {m : ℕ} (hm : 0 < m) (a b : E) :
    ((m : ℝ≥0∞)⁻¹) * edist a b ^ (2 : ℝ) = ENNReal.ofReal (((m : ℝ)⁻¹) * ‖a - b‖ ^ 2) := by
  rw [edist_sq_eq_ofReal_norm_sq, ← ENNReal.ofReal_natCast m,
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hm),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg m))]

private lemma twoMarginalGroundCostToGo_integrator_aux (N : ℕ) :
    ∀ (k : Fin (N + 1)) (p : E × E),
      twoMarginalGroundCostToGo (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
        (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E) k p =
        if k.1 < N then ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ * edist p.1 p.2 ^ (2 : ℝ)
        else integratorTerminalCost E p := by
  refine Fin.reverseInduction (fun p ↦ by rw [twoMarginalGroundCostToGo_last]; simp) ?_
  intro k ih p
  rw [Fin.val_castSucc, ite_eq_left k.isLt, twoMarginalGroundCostToGo_castSucc]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.isLt) with hk_eq | hk_lt2
  · have hsucc : ¬ k.succ.1 < N := by rw [Fin.val_succ]; omega
    rw [show N - k.1 = 1 by omega, Nat.cast_one, inv_one, one_mul]
    refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
    · refine (iInf_le _ (p.2 - p.1)).trans_eq ?_
      rw [ih, ite_eq_right hsucc, integratorTerminalCost_def,
        TauCeti.transportConstraintCost_of_mem (by simp [integratorDyn_def] :
          (integratorDyn N k (p.1, p.2 - p.1), p.2) ∈ {q : E × E | q.1 = q.2}),
        add_zero, integratorStageCost_def]
      dsimp only
      rw [edist_sq_eq_ofReal_norm_sq, sub_zero, norm_sub_rev, ← edist_sq_eq_ofReal_norm_sq]
    · rw [ih, ite_eq_right hsucc]
      by_cases h : p.1 + u = p.2
      · obtain rfl : u = p.2 - p.1 := eq_sub_of_add_eq' h
        rw [integratorTerminalCost_def,
          TauCeti.transportConstraintCost_of_mem (by simp [integratorDyn_def] :
            (integratorDyn N k (p.1, p.2 - p.1), p.2) ∈ {q : E × E | q.1 = q.2}),
          add_zero, integratorStageCost_def]
        dsimp only
        rw [edist_sq_eq_ofReal_norm_sq (p.2 - p.1) 0, sub_zero, norm_sub_rev,
          ← edist_sq_eq_ofReal_norm_sq]
      · rw [integratorTerminalCost_def,
          TauCeti.transportConstraintCost_of_not_mem (by simpa [integratorDyn_def] using h :
            (integratorDyn N k (p.1, u), p.2) ∉ {q : E × E | q.1 = q.2}), add_top]
        exact le_top
  · set m : ℕ := N - k.1
    have hm2 : 2 ≤ m := by omega
    have hm_pos : 0 < m := by omega
    have hm1_pos : 0 < m - 1 := by omega
    have hsucc : k.succ.1 < N := hk_lt2
    have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hterm : ∀ u : E,
        integratorStageCost N k (p.1, u) +
          twoMarginalGroundCostToGo (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
            (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E) k.succ
            (integratorDyn N k (p.1, u), p.2) =
        ENNReal.ofReal
          (((m : ℝ) / (m - 1 : ℝ)) * ‖u - ((m : ℝ)⁻¹) • (p.2 - p.1)‖ ^ 2 +
            ((m : ℝ)⁻¹) * ‖p.2 - p.1‖ ^ 2) := fun u ↦ by
      rw [ih, ite_eq_left hsucc, show N - k.succ.1 = m - 1 by rw [Fin.val_succ]; dsimp [m]; omega,
        integratorStageCost_def, integratorDyn_def, edist_sq_eq_ofReal_norm_sq u 0, sub_zero,
        ofReal_inv_nat_mul_norm_sq hm1_pos (p.1 + u) p.2,
        ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), hcast_m1,
        show p.1 + u - p.2 = u - (p.2 - p.1) by abel, inner_step_identity hm2 u (p.2 - p.1)]
    refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
    · refine (iInf_le _ (((m : ℝ)⁻¹) • (p.2 - p.1))).trans_eq ?_
      rw [hterm, sub_self, norm_zero, sq, mul_zero, mul_zero, zero_add,
        ← ofReal_inv_nat_mul_norm_sq hm_pos p.2 p.1, edist_comm]
    · rw [hterm, edist_comm p.1 p.2, ofReal_inv_nat_mul_norm_sq hm_pos p.2 p.1]
      have hm_sub : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))

/-- Exact closed-form two-marginal ground cost-to-go for the linear integrator with quadratic
input effort at stage `k < N`: `j_k(x, y) = ‖y - x‖^2 / (N - k)`. -/
theorem twoMarginalGroundCostToGo_integrator_castSucc (N : ℕ) (k : Fin N) (p : E × E) :
    twoMarginalGroundCostToGo (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
      (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E) k.castSucc p =
      ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ * edist p.1 p.2 ^ (2 : ℝ) :=
  (twoMarginalGroundCostToGo_integrator_aux N k.castSucc p).trans (ite_eq_left k.isLt)

/-- Terminal ground cost-to-go for the linear integrator equals `integratorTerminalCost E`. -/
theorem twoMarginalGroundCostToGo_integrator_last (N : ℕ) (p : E × E) :
    twoMarginalGroundCostToGo (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
      (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E) (Fin.last N) p =
      integratorTerminalCost E p :=
  (twoMarginalGroundCostToGo_integrator_aux N (Fin.last N) p).trans (ite_eq_right (lt_irrefl _))

/-- The linear feedback `u_k(x, y) = (y - x) / (N - k)` attains exact (`ε = 0`) optimality in the
two-marginal Bellman step at every stage `k < N`. -/
theorem twoMarginalDpaStepCost_integrator_feedback (N : ℕ) (k : Fin N) (x y : E) :
    twoMarginalDpaStepCost (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
      (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E)
      k x (integratorFeedback N k (x, y)) y =
      twoMarginalGroundCostToGo (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
        (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E) k.castSucc (x, y) := by
  rw [twoMarginalDpaStepCost_apply, twoMarginalGroundCostToGo_integrator_castSucc]
  set m : ℕ := N - k.1
  have hm_pos : 0 < m := Nat.sub_pos_of_lt k.isLt
  rw [show integratorFeedback N k (x, y) = ((m : ℝ)⁻¹) • (y - x) by
    rw [integratorFeedback_def, Nat.cast_sub k.isLt.le]]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.isLt) with hk_eq | hk_lt2
  · have hm1 : m = 1 := by omega
    rw [hm1, show k.succ = Fin.last N from by ext; exact hk_eq,
      twoMarginalGroundCostToGo_integrator_last]
    simp only [Nat.cast_one, inv_one, one_smul, one_mul]
    rw [integratorTerminalCost_def,
      TauCeti.transportConstraintCost_of_mem (by simp [integratorDyn_def] :
        (integratorDyn N k (x, y - x), y) ∈ {q : E × E | q.1 = q.2}),
      add_zero, integratorStageCost_def]
    dsimp only
    rw [edist_sq_eq_ofReal_norm_sq, sub_zero, norm_sub_rev, ← edist_sq_eq_ofReal_norm_sq]
  · have hm2 : 2 ≤ m := by omega
    have hm1_pos : 0 < m - 1 := by omega
    let k' : Fin N := ⟨k.1 + 1, hk_lt2⟩
    rw [show k.succ = k'.castSucc from by ext; rfl, twoMarginalGroundCostToGo_integrator_castSucc,
      show N - k'.1 = m - 1 by dsimp [k', m]; omega, integratorStageCost_def, integratorDyn_def,
      edist_sq_eq_ofReal_norm_sq (((m : ℝ)⁻¹) • (y - x)) 0, sub_zero,
      ofReal_inv_nat_mul_norm_sq hm1_pos (x + ((m : ℝ)⁻¹) • (y - x)) y,
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_one, show x + ((m : ℝ)⁻¹) • (y - x) - y = ((m : ℝ)⁻¹) • (y - x) - (y - x) by abel,
      inner_step_identity hm2 (((m : ℝ)⁻¹) • (y - x)) (y - x), sub_self, norm_zero, sq,
      mul_zero, mul_zero, zero_add, ← ofReal_inv_nat_mul_norm_sq hm_pos y x, edist_comm]

end GroundIntegrator

section ProbIntegrator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [PolishSpace E]

omit [InnerProductSpace ℝ E] in
private lemma measurable_integratorDyn (N : ℕ) (j : Fin N) :
    Measurable (integratorDyn N j : E × E → E) := by
  have : (integratorDyn N j : E × E → E) = fun p ↦ p.1 + p.2 := funext (integratorDyn_def N j)
  rw [this]; exact measurable_fst.add measurable_snd

omit [InnerProductSpace ℝ E] in
private lemma measurable_integratorStageCost (N : ℕ) (j : Fin N) :
    Measurable (integratorStageCost N j : E × E → ℝ≥0∞) := by
  have : (integratorStageCost N j : E × E → ℝ≥0∞) = fun p ↦ edist p.2 0 ^ (2 : ℝ) :=
    funext (integratorStageCost_def N j)
  rw [this]; exact (measurable_edist.comp (measurable_snd.prodMk measurable_const)).pow_const _

omit [InnerProductSpace ℝ E] in
private lemma measurable_integratorTerminalCost :
    Measurable (integratorTerminalCost E) := by
  have : integratorTerminalCost E =
      TauCeti.transportConstraintCost {q : E × E | q.1 = q.2} :=
    funext integratorTerminalCost_def
  rw [this]
  exact TauCeti.measurable_transportConstraintCost
    (measurableSet_eq_fun measurable_fst measurable_snd)

private lemma measurable_integratorFeedback (N : ℕ) (k : Fin N) :
    Measurable (integratorFeedback N k : E × E → E) := by
  have : (integratorFeedback N k : E × E → E) =
      fun p ↦ ((N - k.1 : ℝ)⁻¹) • (p.2 - p.1) :=
    funext (integratorFeedback_def N k)
  rw [this]; exact (measurable_snd.sub measurable_fst).const_smul _

private lemma inv_nat_sub_ne {N : ℕ} (k : Fin N) :
    ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 ∧ ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ⟨ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _),
    ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt k.isLt).ne')⟩

omit [InnerProductSpace ℝ E] in
/-- Stage transport cost of `integratorStageCost N k` reduces to expected quadratic input effort
`∫⁻ p, edist p.2 0 ^ (2 : ℝ) ∂lam`, independent of the reference `ρk`. -/
theorem transportCost_integratorStageCost {R₀ : Type*} [MeasurableSpace R₀] (N : ℕ) (k : Fin N)
    (lam : Measure (E × E)) [IsProbabilityMeasure lam] (ρk : Measure R₀)
    [IsProbabilityMeasure ρk] :
    TauCeti.transportCost (fun q : (E × E) × R₀ ↦ integratorStageCost N k q.1) lam ρk =
      ∫⁻ p, edist p.2 0 ^ (2 : ℝ) ∂lam := by
  have hcost : (integratorStageCost N k : E × E → ℝ≥0∞) = fun p ↦ edist p.2 0 ^ (2 : ℝ) :=
    funext (integratorStageCost_def N k)
  rw [transportCost_fst_eq_lintegral lam ρk (measurable_integratorStageCost N k).aemeasurable,
    hcost]

/-- Probability-space cost-to-go at stage `k < N` for the linear integrator with quadratic input
effort equals `(N - k)⁻¹ * W₂(μ, ρ_N)^2`. -/
theorem probCostToGo_integrator_castSucc (N : ℕ) (k : Fin N) (μ ρN : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρN] :
    probCostToGo (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E) (U := fun _ ↦ E)
      (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1) (integratorTerminalCost E)
      k.castSucc μ (fun _ ↦ ρN) =
      ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ * TauCeti.wassersteinEDist 2 μ ρN ^ (2 : ℝ) := by
  rw [probCostToGo_eq_twoMarginalTransportCost_of_measurable (N := N) (X := fun _ ↦ E)
    (U := fun _ ↦ E) (R₀ := E) (measurable_integratorDyn N) (measurable_integratorStageCost N)
    measurable_integratorTerminalCost k.castSucc μ ρN]
  have hcost : twoMarginalGroundCostToGo (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
      (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E) k.castSucc =
      fun p : E × E ↦ ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ * edist p.1 p.2 ^ (2 : ℝ) :=
    funext (twoMarginalGroundCostToGo_integrator_castSucc N k)
  have hw := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist (p := 2)
    (by norm_num) (by norm_num) μ ρN
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hw
  rw [hcost, TauCeti.transportCost_const_mul (inv_nat_sub_ne k).1 (inv_nat_sub_ne k).2, ← hw]

omit [InnerProductSpace ℝ E] in
/-- Terminal probability-space cost-to-go equals `0` iff `μ = ρ_N`. -/
theorem probCostToGo_integrator_last_eq_zero_iff (N : ℕ) (μ ρN : Measure E) :
    probCostToGo (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E) (U := fun _ ↦ E)
      (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1) (integratorTerminalCost E)
      (Fin.last N) μ (fun _ ↦ ρN) = 0 ↔ μ = ρN := by
  have hV : integratorTerminalCost E = TauCeti.transportConstraintCost {q : E × E | q.1 = q.2} :=
    funext integratorTerminalCost_def
  have hdiag : MeasurableSet {q : E × E | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [probCostToGo_last, hV, TauCeti.transportCost_transportConstraintCost_eq_zero_iff hdiag]
  constructor
  · rintro ⟨π, hπ, hπC⟩
    rw [← hπ.fst_eq, ← hπ.snd_eq, Measure.fst, Measure.snd]
    exact Measure.map_congr (ae_iff.2 (by convert hπC using 2))
  · rintro rfl
    refine ⟨TauCeti.graphPlan id μ, TauCeti.isCoupling_graphPlan_id μ, ?_⟩
    have hcompl : ({q : E × E | q.1 = q.2}ᶜ) = {q : E × E | ¬ q.1 = q.2} := rfl
    rw [hcompl, ← ae_iff]
    exact (TauCeti.ae_snd_eq_graphPlan measurable_id.aemeasurable).mono fun _ hz ↦ hz.symm

omit [InnerProductSpace ℝ E] in
/-- Terminal probability-space cost-to-go equals `∞` iff `μ ≠ ρ_N`. -/
theorem probCostToGo_integrator_last_eq_top_iff (N : ℕ) (μ ρN : Measure E) :
    probCostToGo (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E) (U := fun _ ↦ E)
      (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1) (integratorTerminalCost E)
      (Fin.last N) μ (fun _ ↦ ρN) = ⊤ ↔ μ ≠ ρN := by
  have hz := probCostToGo_integrator_last_eq_zero_iff N μ ρN
  have hV : integratorTerminalCost E = TauCeti.transportConstraintCost {q : E × E | q.1 = q.2} :=
    funext integratorTerminalCost_def
  have hdiag : MeasurableSet {q : E × E | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [probCostToGo_last, hV] at hz ⊢
  rw [TauCeti.transportCost_transportConstraintCost_eq_top_iff hdiag,
    ← TauCeti.transportCost_transportConstraintCost_eq_zero_iff hdiag]
  exact not_congr hz

/-- Finite-horizon optimal cost for the linear integrator with `N ≥ 1` equals
`N⁻¹ * W₂(μ₀, ρ_N)^2`. -/
theorem probOptimalCost_integrator (N : ℕ) [NeZero N] (μ₀ ρN : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ρN] :
    probOptimalCost (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E) (U := fun _ ↦ E)
      (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1) (integratorTerminalCost E)
      μ₀ (fun _ ↦ ρN) =
      (N : ℝ≥0∞)⁻¹ * TauCeti.wassersteinEDist 2 μ₀ ρN ^ (2 : ℝ) := by
  let k0 : Fin N := ⟨0, NeZero.pos N⟩
  rw [probOptimalCost_eq_probCostToGo_zero]
  simpa [k0] using probCostToGo_integrator_castSucc N k0 μ₀ ρN

/-- Existence of an optimal two-marginal coupling `γ` for `W₂(μ, ρ_N)` and exact optimality of
the lifted state-input plan `liftedPlan (integratorFeedback N k) γ`. -/
theorem exists_optimal_plan_integrator (N : ℕ) (k : Fin N) (μ ρN : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρN] :
    ∃ γ : Measure (E × E),
      TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ μ ρN ∧
        TauCeti.transportCost (fun q : (E × E) × E ↦ integratorStageCost N k q.1)
            (liftedPlan (integratorFeedback N k) γ) ρN +
          probCostToGo (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E) (U := fun _ ↦ E)
            (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1) (integratorTerminalCost E)
            k.succ ((liftedPlan (integratorFeedback N k) γ).map (integratorDyn N k))
            (fun _ ↦ ρN) =
          probCostToGo (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E) (U := fun _ ↦ E)
            (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1) (integratorTerminalCost E)
            k.castSucc μ (fun _ ↦ ρN) := by
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow μ ρN 2
  refine ⟨γ, hγ, ?_⟩
  refine probCostToGo_twoMarginalLiftedPlan_eq (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E)
    (U := fun _ ↦ E) (ρTail := fun _ ↦ ρN) (measurable_integratorDyn N)
    (fun j ↦ (measurable_integratorStageCost N j).lowerSemiAnalytic)
    (measurable_integratorTerminalCost (E := E)).lowerSemiAnalytic
    hγ.toIsCoupling.fst_eq hγ.toIsCoupling.snd_eq
    (measurable_integratorFeedback N k).aemeasurable
    (Filter.Eventually.of_forall fun p ↦
      (twoMarginalDpaStepCost_integrator_feedback N k p.1 p.2).le) ?_
  have hcost : twoMarginalGroundCostToGo (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
      (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E) k.castSucc =
      fun p : E × E ↦ ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ * edist p.1 p.2 ^ (2 : ℝ) :=
    funext (twoMarginalGroundCostToGo_integrator_castSucc N k)
  rw [hcost, lintegral_const_mul _ (measurable_edist.pow_const _),
    TauCeti.transportCost_const_mul (inv_nat_sub_ne k).1 (inv_nat_sub_ne k).2, hγ.lintegral_eq]

/-- Deterministic Monge simplification: when a `W₂`-optimal transport map `T : E → E` pushes `μ`
to `ρ_N`, the lifted plan simplifies to `liftedMapPlan (integratorFeedback N k) T μ`. -/
theorem probCostToGo_integrator_liftedMapPlan_eq (N : ℕ) (k : Fin N) (μ ρN : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρN] {T : E → E} (hT : AEMeasurable T μ)
    (hT_marg : μ.map T = ρN)
    (hT_opt : ∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂μ ≤
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ρN) :
    TauCeti.transportCost (fun q : (E × E) × E ↦ integratorStageCost N k q.1)
          (liftedMapPlan (integratorFeedback N k) T μ) ρN +
        probCostToGo (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E) (U := fun _ ↦ E)
          (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1) (integratorTerminalCost E)
          k.succ ((liftedMapPlan (integratorFeedback N k) T μ).map (integratorDyn N k))
          (fun _ ↦ ρN) =
      probCostToGo (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E) (U := fun _ ↦ E)
        (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1) (integratorTerminalCost E)
        k.castSucc μ (fun _ ↦ ρN) := by
  refine probCostToGo_twoMarginalLiftedMapPlan_eq (N := N) (X := fun _ ↦ E) (R := fun _ ↦ E)
    (U := fun _ ↦ E) (ρTail := fun _ ↦ ρN) (measurable_integratorDyn N)
    (fun j ↦ (measurable_integratorStageCost N j).lowerSemiAnalytic)
    (measurable_integratorTerminalCost (E := E)).lowerSemiAnalytic
    hT hT_marg (measurable_integratorFeedback N k).aemeasurable
    (Filter.Eventually.of_forall fun x ↦
      (twoMarginalDpaStepCost_integrator_feedback N k x (T x)).le) ?_
  have hcost : twoMarginalGroundCostToGo (N := N) (X := fun _ ↦ E) (U := fun _ ↦ E) (R := E)
      (integratorDyn N) (integratorStageCost N) (integratorTerminalCost E) k.castSucc =
      fun p : E × E ↦ ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ * edist p.1 p.2 ^ (2 : ℝ) :=
    funext (twoMarginalGroundCostToGo_integrator_castSucc N k)
  rw [hcost, TauCeti.transportCost_const_mul (inv_nat_sub_ne k).1 (inv_nat_sub_ne k).2]
  dsimp only
  rw [lintegral_const_mul' _ _ (inv_nat_sub_ne k).2]
  exact mul_le_mul_right hT_opt _

/-- Specialization of `Papers.arxiv_2302_13550.probCostToGo_integrator_castSucc` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem probCostToGo_integrator_euclidean (n N : ℕ) (k : Fin N)
    (μ ρN : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρN] :
    probCostToGo (N := N) (X := fun _ ↦ EuclideanSpace ℝ (Fin n))
        (R := fun _ ↦ EuclideanSpace ℝ (Fin n)) (U := fun _ ↦ EuclideanSpace ℝ (Fin n))
        (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1)
        (integratorTerminalCost (EuclideanSpace ℝ (Fin n))) k.castSucc μ (fun _ ↦ ρN) =
      ((N - k.1 : ℕ) : ℝ≥0∞)⁻¹ * TauCeti.wassersteinEDist 2 μ ρN ^ (2 : ℝ) :=
  probCostToGo_integrator_castSucc N k μ ρN

/-- Specialization of `Papers.arxiv_2302_13550.probOptimalCost_integrator` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem probOptimalCost_integrator_euclidean (n N : ℕ) [NeZero N]
    (μ₀ ρN : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ρN] :
    probOptimalCost (N := N) (X := fun _ ↦ EuclideanSpace ℝ (Fin n))
        (R := fun _ ↦ EuclideanSpace ℝ (Fin n)) (U := fun _ ↦ EuclideanSpace ℝ (Fin n))
        (integratorDyn N) (fun j q ↦ integratorStageCost N j q.1)
        (integratorTerminalCost (EuclideanSpace ℝ (Fin n))) μ₀ (fun _ ↦ ρN) =
      (N : ℝ≥0∞)⁻¹ * TauCeti.wassersteinEDist 2 μ₀ ρN ^ (2 : ℝ) :=
  probOptimalCost_integrator N μ₀ ρN

/-- Ground-space counterexample at `N = 2, k = 1` refuting the literal `(N - k) / N^2` factor:
the true cost-to-go between `0` and `1` is `1`, whereas `(2 - 1) / 2^2 * 1 = 1 / 4`. -/
theorem twoMarginalGroundCostToGo_integrator_finTwo_one_ne :
    twoMarginalGroundCostToGo (N := 2) (X := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (R := ℝ)
        (integratorDyn 2) (integratorStageCost 2) (integratorTerminalCost ℝ)
        (1 : Fin 2).castSucc ((0 : ℝ), (1 : ℝ)) ≠
      (((2 - 1 : ℕ) : ℝ≥0∞) / (2 ^ 2 : ℝ≥0∞)) * edist (0 : ℝ) 1 ^ (2 : ℝ) := by
  rw [twoMarginalGroundCostToGo_integrator_castSucc]
  have hed : edist (0 : ℝ) 1 ^ (2 : ℝ) = 1 := by simp
  rw [hed, mul_one, mul_one]
  refine ennreal_ne_of_toReal_ne ?_
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  norm_num

/-- Probability-space counterexample at `N = 2, k = 1` on `EuclideanSpace ℝ (Fin 1)` refuting the
literal `(N - k) / N^2` factor: `J_1(δ₀, δ_{e₀}) = 1 ≠ 1 / 4`. -/
theorem probCostToGo_integrator_finTwo_one_ne :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    probCostToGo (N := 2) (X := fun _ ↦ EuclideanSpace ℝ (Fin 1))
        (R := fun _ ↦ EuclideanSpace ℝ (Fin 1)) (U := fun _ ↦ EuclideanSpace ℝ (Fin 1))
        (integratorDyn 2) (fun j q ↦ integratorStageCost 2 j q.1)
        (integratorTerminalCost (EuclideanSpace ℝ (Fin 1))) (1 : Fin 2).castSucc
        (Measure.dirac 0) (fun _ ↦ Measure.dirac e₀) ≠
      (((2 - 1 : ℕ) : ℝ≥0∞) / (2 ^ 2 : ℝ≥0∞)) *
        TauCeti.wassersteinEDist 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
          (Measure.dirac e₀) ^ (2 : ℝ) := by
  intro e₀
  rw [probCostToGo_integrator_castSucc]
  have hed : edist (0 : EuclideanSpace ℝ (Fin 1)) e₀ = 1 := by
    rw [edist_dist, dist_zero_left, PiLp.norm_single]
    norm_num
  have hw : TauCeti.wassersteinEDist 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
      (Measure.dirac e₀) ^ (2 : ℝ) = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num), hed]; simp
  rw [hw, mul_one, mul_one]
  refine ennreal_ne_of_toReal_ne ?_
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  norm_num

end ProbIntegrator

end Integrator

/-! ### Splitting mass on ℝ -/

section SplitMass

/-- Direct-control dynamics `f₀(x₀, u₀) = u₀` on `ℝ`. -/
def splitDyn (_ : Fin 1) (p : ℝ × ℝ) : ℝ := p.2
/-- Zero stage cost `g₀(x₀, u₀) = 0` on `ℝ × ℝ`. -/
def splitStageCost (_ : Fin 1) (_ : ℝ × ℝ) : ℝ≥0∞ := 0
/-- Quadratic terminal tracking cost `V(x₁, y₁) = |x₁ - y₁|^2` on `ℝ × ℝ`. -/
def splitTerminalCost (p : ℝ × ℝ) : ℝ≥0∞ := edist p.1 p.2 ^ (2 : ℝ)
/-- Initial Dirac state `δ₀` on `ℝ`. -/
def splitInit : Measure ℝ := Measure.dirac 0
/-- Target bimodal measure `(1 / 2) δ_{-1} + (1 / 2) δ₁` on `ℝ`. -/
def splitTarget : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.splitDyn`. -/
theorem splitDyn_def (k : Fin 1) (p : ℝ × ℝ) : splitDyn k p = p.2 := rfl
/-- Definitional unfolding of `Papers.arxiv_2302_13550.splitStageCost`. -/
theorem splitStageCost_def (k : Fin 1) (p : ℝ × ℝ) : splitStageCost k p = 0 := rfl
/-- Definitional unfolding of `Papers.arxiv_2302_13550.splitTerminalCost`. -/
theorem splitTerminalCost_def (p : ℝ × ℝ) : splitTerminalCost p = edist p.1 p.2 ^ (2 : ℝ) := rfl
/-- Definitional unfolding of `Papers.arxiv_2302_13550.splitInit`. -/
theorem splitInit_def : splitInit = Measure.dirac (0 : ℝ) := rfl
/-- Definitional unfolding of `Papers.arxiv_2302_13550.splitTarget`. -/
theorem splitTarget_def :
    splitTarget =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := rfl

/-- `splitInit` is a probability measure on `ℝ`. -/
scoped instance instIsProbabilityMeasureSplitInit : IsProbabilityMeasure splitInit := by
  rw [splitInit_def]; infer_instance

/-- `splitTarget` is a probability measure on `ℝ`. -/
scoped instance instIsProbabilityMeasureSplitTarget : IsProbabilityMeasure splitTarget := by
  rw [splitTarget_def]
  exact twoDirac_isProbability (by rw [one_div]; exact ENNReal.inv_two_add_inv_two) _ _

/-- Ground-space cost-to-go in the splitting example vanishes identically. -/
theorem twoMarginalGroundCostToGo_split_zero (p : ℝ × ℝ) :
    twoMarginalGroundCostToGo (N := 1) (X := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (R := ℝ)
      splitDyn splitStageCost splitTerminalCost 0 p = 0 := by
  refine le_antisymm ?_ zero_le
  change twoMarginalGroundCostToGo (N := 1) (X := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (R := ℝ)
    splitDyn splitStageCost splitTerminalCost (0 : Fin 1).castSucc p ≤ 0
  rw [twoMarginalGroundCostToGo_castSucc]
  refine (iInf_le _ p.2).trans_eq ?_
  rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, twoMarginalGroundCostToGo_last]
  simp [splitDyn_def, splitStageCost_def, splitTerminalCost_def]

/-- The feedback law `u(x, y) = y` attains `0` in the two-marginal Bellman step for every
`(x, y)`. -/
theorem twoMarginalDpaStepCost_split_optimal (x y : ℝ) :
    twoMarginalDpaStepCost (N := 1) (X := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (R := ℝ)
      splitDyn splitStageCost splitTerminalCost 0 x y y = 0 := by
  rw [twoMarginalDpaStepCost_apply, show (0 : Fin 1).succ = Fin.last 1 from rfl,
    twoMarginalGroundCostToGo_last]
  simp [splitDyn_def, splitStageCost_def, splitTerminalCost_def]

/-- Probability-space optimal cost in the splitting example is `0`. -/
theorem probOptimalCost_split_eq_zero :
    probOptimalCost (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
      splitDyn (fun j q ↦ splitStageCost j q.1) splitTerminalCost splitInit
      (fun _ ↦ splitTarget) = 0 := by
  have hf : ∀ j : Fin 1, Measurable (splitDyn j) := fun j ↦ by
    have : splitDyn j = Prod.snd := funext (splitDyn_def j)
    rw [this]; exact measurable_snd
  have hg : ∀ j : Fin 1, Measurable (splitStageCost j) := fun j ↦ by
    have : splitStageCost j = fun _ ↦ 0 := funext (splitStageCost_def j)
    rw [this]; exact measurable_const
  have hV : Measurable splitTerminalCost := by
    have : splitTerminalCost = fun p : ℝ × ℝ ↦ edist p.1 p.2 ^ (2 : ℝ) :=
      funext splitTerminalCost_def
    rw [this]; exact measurable_edist.pow_const _
  rw [probOptimalCost_eq_twoMarginalTransportCost_const (N := 1) (X := fun _ ↦ ℝ)
    (U := fun _ ↦ ℝ) (R₀ := ℝ) hf (fun j ↦ (hg j).lowerSemiAnalytic) hV.lowerSemiAnalytic
    splitInit splitTarget]
  have hcost : twoMarginalGroundCostToGo (N := 1) (X := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (R := ℝ)
      splitDyn splitStageCost splitTerminalCost 0 = fun _ ↦ 0 :=
    funext twoMarginalGroundCostToGo_split_zero
  rw [hcost]
  exact nonpos_iff_eq_zero.1 <|
    (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod splitInit splitTarget) _).trans_eq
      (by simp)

/-- The unique coupling of `splitInit` and `splitTarget` is `splitTarget.map (Prod.mk 0)`. -/
theorem isCoupling_split_unique {γ : Measure (ℝ × ℝ)}
    (hγ : TauCeti.IsCoupling γ splitInit splitTarget) :
    γ = splitTarget.map (Prod.mk (0 : ℝ)) := by
  rw [splitInit_def] at hγ; exact hγ.eq_map_prodMk

/-- The lifted state-input plan `liftedPlan (fun p ↦ p.2) (splitTarget.map (Prod.mk 0))` splits
mass equally between `(0, -1)` and `(0, 1)` and attains the optimal cost `0`. -/
theorem liftedPlan_split_eq_and_optimal :
    let γStar : Measure (ℝ × ℝ) := splitTarget.map (Prod.mk (0 : ℝ))
    let uStar : ℝ × ℝ → ℝ := fun p ↦ p.2
    liftedPlan uStar γStar =
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (-1 : ℝ)) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)) ∧
      TauCeti.transportCost (fun q : (ℝ × ℝ) × ℝ ↦ splitStageCost 0 q.1)
          (liftedPlan uStar γStar) splitTarget +
        probCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
          splitDyn (fun j q ↦ splitStageCost j q.1) splitTerminalCost (0 : Fin 1).succ
          ((liftedPlan uStar γStar).map (splitDyn 0)) (fun _ ↦ splitTarget) = 0 := by
  intro γStar uStar
  have hγ_eq : γStar =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (-1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)) := by
    dsimp only [γStar]
    rw [splitTarget_def, twoDirac_map _ _ _ _ measurable_prodMk_left]
  have hlifted : liftedPlan uStar γStar = γStar := by rw [liftedPlan_def]; exact Measure.map_id
  refine ⟨hlifted.trans hγ_eq, ?_⟩
  have hfst : (liftedPlan uStar γStar).map (splitDyn 0) = splitTarget := by
    have hm : Measurable (splitDyn 0) := by
      have : splitDyn 0 = Prod.snd := funext (splitDyn_def 0)
      rw [this]; exact measurable_snd
    rw [hlifted, hγ_eq, splitTarget_def, twoDirac_map _ _ _ _ hm, splitDyn_def, splitDyn_def]
  have hstage : TauCeti.transportCost (fun q : (ℝ × ℝ) × ℝ ↦ splitStageCost 0 q.1)
      (liftedPlan uStar γStar) splitTarget = 0 := by
    rw [show (fun q : (ℝ × ℝ) × ℝ ↦ splitStageCost 0 q.1) = fun _ ↦ 0 from
      funext fun q ↦ splitStageCost_def 0 q.1]
    exact nonpos_iff_eq_zero.1 <|
      (TauCeti.transportCost_le_lintegral
        (TauCeti.isCoupling_prod (liftedPlan uStar γStar) splitTarget) _).trans_eq (by simp)
  have hterm : probCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
      splitDyn (fun j q ↦ splitStageCost j q.1) splitTerminalCost (0 : Fin 1).succ
      ((liftedPlan uStar γStar).map (splitDyn 0)) (fun _ ↦ splitTarget) = 0 := by
    rw [hfst, show (0 : Fin 1).succ = Fin.last 1 from rfl, probCostToGo_last]
    refine nonpos_iff_eq_zero.1 <|
      (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_graphPlan_id splitTarget) _).trans_eq
        ?_
    rw [TauCeti.lintegral_graphPlan measurable_id.aemeasurable (by
      have : splitTerminalCost = fun p : ℝ × ℝ ↦ edist p.1 p.2 ^ (2 : ℝ) :=
        funext splitTerminalCost_def
      rw [this]; exact (measurable_edist.pow_const _).aemeasurable)]
    simp [splitTerminalCost_def]
  rw [hstage, hterm, add_zero]

/-- Every deterministic policy `u : ℝ → ℝ` from `splitInit = δ₀` induces terminal cost at least
`1 > 0` against `splitTarget`. -/
theorem one_le_probCostToGo_after_graphPlan_split (u : ℝ → ℝ) :
    (1 : ℝ≥0∞) ≤
      probCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
        splitDyn (fun j q ↦ splitStageCost j q.1) splitTerminalCost (0 : Fin 1).succ
        ((TauCeti.graphPlan u splitInit).map (splitDyn 0)) (fun _ ↦ splitTarget) := by
  have hu_ae : AEMeasurable u splitInit := by rw [splitInit_def]; exact aemeasurable_dirac
  have hdyn_meas : Measurable (splitDyn 0) := by
    have : splitDyn 0 = Prod.snd := funext (splitDyn_def 0)
    rw [this]; exact measurable_snd
  have hmap : (TauCeti.graphPlan u splitInit).map (splitDyn 0) = Measure.dirac (u 0) := by
    rw [TauCeti.map_graphPlan hu_ae hdyn_meas.aemeasurable, splitInit_def]
    have hae : (fun x : ℝ ↦ splitDyn 0 (x, u x)) =ᵐ[Measure.dirac 0] fun _ ↦ u 0 := by
      rw [Filter.EventuallyEq, ae_dirac_eq]; rfl
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hV_meas : Measurable splitTerminalCost := by
    have : splitTerminalCost = fun p : ℝ × ℝ ↦ edist p.1 p.2 ^ (2 : ℝ) :=
      funext splitTerminalCost_def
    rw [this]; exact measurable_edist.pow_const _
  rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, probCostToGo_last, hmap,
    TauCeti.transportCost_dirac_left hV_meas (u 0), splitTarget_def,
    twoDirac_lintegral (f := fun y ↦ splitTerminalCost (u 0, y)) _ _ _ _ (by fun_prop)]
  simp only [splitTerminalCost_def, edist_dist, Real.dist_eq, sub_neg_eq_add]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs,
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u 0)])

/-- No deterministic policy `u : ℝ → ℝ` induces the optimal mass-splitting plan. -/
theorem not_exists_graphPlan_eq_liftedPlan_split :
    ¬ ∃ u : ℝ → ℝ,
      TauCeti.graphPlan u splitInit =
        liftedPlan (fun p : ℝ × ℝ ↦ p.2) (splitTarget.map (Prod.mk (0 : ℝ))) := by
  rintro ⟨u, hu⟩
  have hev := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {((0 : ℝ), (1 : ℝ))}) hu
  have hl : TauCeti.graphPlan u splitInit {((0 : ℝ), (1 : ℝ))} =
      if u 0 = 1 then 1 else 0 := by
    have hu_ae : AEMeasurable u splitInit := by rw [splitInit_def]; exact aemeasurable_dirac
    rw [splitInit_def, TauCeti.graphPlan_dirac hu_ae,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : u 0 = 1 <;> simp [h]
  have hr : liftedPlan (fun p : ℝ × ℝ ↦ p.2) (splitTarget.map (Prod.mk (0 : ℝ)))
      {((0 : ℝ), (1 : ℝ))} = 1 / 2 := by
    rw [liftedPlan_split_eq_and_optimal.1, twoDirac_apply _ _ _ _ (measurableSet_singleton _)]
    have hne : ((0 : ℝ), (1 : ℝ)) ≠ ((0 : ℝ), (-1 : ℝ)) :=
      fun h ↦ by have := congrArg Prod.snd h; norm_num at this
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne.symm),
      Set.indicator_of_mem (Set.mem_singleton _)]
    simp
  rw [hl, hr] at hev
  by_cases h : u 0 = 1
  · rw [ite_eq_left h] at hev; exact absurd (congrArg ENNReal.toReal hev) (by norm_num)
  · rw [ite_eq_right h] at hev; exact absurd (congrArg ENNReal.toReal hev) (by norm_num)

end SplitMass

end Papers.arxiv_2302_13550
