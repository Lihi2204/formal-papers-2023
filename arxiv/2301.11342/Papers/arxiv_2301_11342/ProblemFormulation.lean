module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Stefan Leue, Tobias Sutter,
   "A Robust Optimisation Perspective on Counterexample-Guided Repair of Neural Networks",
   arXiv:2301.11342 (v2), https://arxiv.org/abs/2301.11342v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Tactic.Linarith

/-!
# Problem Formulation: Robust Optimisation, Verification, and Counterexample-Guided Repair

This module formalizes Section 3 of Boetius, Leue, and Sutter (`arXiv:2301.11342v2`), casting
neural network verification and repair as optimisation problems and defining counterexample-guided
repair (CGR).

## Main declarations

* `Papers.arxiv_2301_11342.RobustProblem`: general semi-infinite robust optimisation problem `P`
  and its finite-constraint scenario relaxation `SP`.
* `Papers.arxiv_2301_11342.reluScalar`, `Papers.arxiv_2301_11342.sigmoidScalar`,
  `Papers.arxiv_2301_11342.fcnnRealize`: scalar ReLU and sigmoid activations and fully-connected
  neural network (FCNN) realization built on `TauCeti.Neuromanifold.MLPSpec`.
* `Papers.arxiv_2301_11342.Property`, `Papers.arxiv_2301_11342.Specification`,
  `Papers.arxiv_2301_11342.ModelsProperty`, `Papers.arxiv_2301_11342.ModelsSpec`,
  `Papers.arxiv_2301_11342.IsCounterexample`, `Papers.arxiv_2301_11342.IsSatisfactionFunction`:
  formal specifications, counterexamples, and satisfaction functions.
* `Papers.arxiv_2301_11342.IsGlobalMinV`, `Papers.arxiv_2301_11342.verificationOptimalValue`,
  `Papers.arxiv_2301_11342.modelsProperty_iff_isGlobalMinV_nonneg`,
  `Papers.arxiv_2301_11342.modelsProperty_iff_verificationOptimalValue_nonneg`: the verification
  optimisation problem `V` and its equivalence with property satisfaction.
* `Papers.arxiv_2301_11342.CounterexampleSearcher`, `Papers.arxiv_2301_11342.IsVerifier`,
  `Papers.arxiv_2301_11342.IsFalsifier`, `Papers.arxiv_2301_11342.IsOptimalVerifier`,
  `Papers.arxiv_2301_11342.IsEarlyExitVerifier`: taxonomy of counterexample searchers.
* `Papers.arxiv_2301_11342.RepairProblem`, `Papers.arxiv_2301_11342.IsCgrTerminatingRun`,
  `Papers.arxiv_2301_11342.IsCgrInfiniteRun`,
  `Papers.arxiv_2301_11342.IsEarlyExitCgrInfiniteRun`: the repair problem `R`, counterexample
  removal subproblem `CR_N`, verification subproblem `V_N`, and Algorithm 1 execution predicates.

## Source correspondence

* Section 3.1, Equations (1)–(2): `RobustProblem`, `robustFeasibleSet`, `scenarioFeasibleSet`.
* Section 3.2, Equation (3): `reluScalar`, `sigmoidScalar`, `fcnnRealize`.
* Section 3.3, Definitions 3.1–3.4, Equation (4), Proposition 3.5, Definitions 3.6–3.8: `Property`,
  `Specification`, `ModelsProperty`, `ModelsSpec`, `IsCounterexample`, `IsSatisfactionFunction`,
  `IsGlobalMinV`, `verificationOptimalValue`, `IsLinearProperty`,
  `modelsProperty_iff_isGlobalMinV_nonneg`, `modelsProperty_iff_verificationOptimalValue_nonneg`,
  `CounterexampleSearcher`.
* Sections 3.4–3.5, Definition 3.9, Equations (5)–(8), Algorithm 1: `RepairProblem`,
  `repairFeasibleSet`, `crFeasibleSet`, `IsCgrTerminatingRun`, `IsCgrInfiniteRun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11342

/-! ### Section 3.1: Robust and Scenario Optimisation -/

/-- A general robust optimisation problem `P`: minimise `objective v` over `v ∈ varDomain`
subject to `constraint v d ≥ 0` for all `d ∈ uncertaintySet`. -/
@[ext]
structure RobustProblem (Θ X : Type*) where
  /-- Eligible domain `V` of the optimisation variable. -/
  varDomain : Set Θ
  /-- Uncertainty or input domain `D` indexing infinitely many constraints. -/
  uncertaintySet : Set X
  /-- Objective function `f : Θ → ℝ` to be minimised. -/
  objective : Θ → ℝ
  /-- Robust constraint function `g : Θ → X → ℝ`, required to be non-negative on `D`. -/
  constraint : Θ → X → ℝ

/-- The feasible set `{v ∈ varDomain | ∀ d ∈ uncertaintySet, 0 ≤ constraint v d}` of a robust
optimisation problem `P`. -/
def robustFeasibleSet {Θ X : Type*} (P : RobustProblem Θ X) : Set Θ :=
  {v | v ∈ P.varDomain ∧ ∀ d ∈ P.uncertaintySet, 0 ≤ P.constraint v d}

/-- Unfolding lemma for `robustFeasibleSet`. -/
theorem mem_robustFeasibleSet_iff {Θ X : Type*} {P : RobustProblem Θ X} {v : Θ} :
    v ∈ robustFeasibleSet P ↔ v ∈ P.varDomain ∧ ∀ d ∈ P.uncertaintySet, 0 ≤ P.constraint v d :=
  Iff.rfl

/-- A global minimiser of a robust optimisation problem `P`. -/
def IsRobustGlobalMin {Θ X : Type*} (P : RobustProblem Θ X) (v : Θ) : Prop :=
  v ∈ robustFeasibleSet P ∧ IsMinOn P.objective (robustFeasibleSet P) v

/-- Unfolding lemma for `IsRobustGlobalMin`. -/
theorem isRobustGlobalMin_iff {Θ X : Type*} {P : RobustProblem Θ X} {v : Θ} :
    IsRobustGlobalMin P v ↔ v ∈ robustFeasibleSet P ∧ IsMinOn P.objective (robustFeasibleSet P) v :=
  Iff.rfl

/-- A local minimiser of a robust optimisation problem `P`. -/
def IsRobustLocalMin {Θ X : Type*} [TopologicalSpace Θ] (P : RobustProblem Θ X) (v : Θ) : Prop :=
  v ∈ robustFeasibleSet P ∧ IsLocalMinOn P.objective (robustFeasibleSet P) v

/-- Unfolding lemma for `IsRobustLocalMin`. -/
theorem isRobustLocalMin_iff {Θ X : Type*} [TopologicalSpace Θ] {P : RobustProblem Θ X} {v : Θ} :
    IsRobustLocalMin P v ↔
      v ∈ robustFeasibleSet P ∧ IsLocalMinOn P.objective (robustFeasibleSet P) v :=
  Iff.rfl

/-- Every global minimiser of `P` is a local minimiser of `P`. -/
theorem IsRobustGlobalMin.isRobustLocalMin {Θ X : Type*} [TopologicalSpace Θ]
    {P : RobustProblem Θ X} {v : Θ} (h : IsRobustGlobalMin P v) : IsRobustLocalMin P v :=
  ⟨h.1, h.2.isLocalMinOn⟩

/-- The feasible set `{v ∈ varDomain | ∀ i : Fin N, 0 ≤ constraint v (d i)}` of the scenario
optimisation problem `SP` obtained by sampling `N` scenarios `d : Fin N → X`. -/
def scenarioFeasibleSet {Θ X : Type*} (P : RobustProblem Θ X) {N : ℕ} (d : Fin N → X) : Set Θ :=
  {v | v ∈ P.varDomain ∧ ∀ i : Fin N, 0 ≤ P.constraint v (d i)}

/-- Unfolding lemma for `scenarioFeasibleSet`. -/
theorem mem_scenarioFeasibleSet_iff {Θ X : Type*} {P : RobustProblem Θ X} {N : ℕ}
    {d : Fin N → X} {v : Θ} :
    v ∈ scenarioFeasibleSet P d ↔ v ∈ P.varDomain ∧ ∀ i : Fin N, 0 ≤ P.constraint v (d i) :=
  Iff.rfl

/-- A global minimiser of the scenario optimisation problem `SP` for scenarios `d`. -/
def IsScenarioGlobalMin {Θ X : Type*} (P : RobustProblem Θ X) {N : ℕ}
    (d : Fin N → X) (v : Θ) : Prop :=
  v ∈ scenarioFeasibleSet P d ∧ IsMinOn P.objective (scenarioFeasibleSet P d) v

/-- Unfolding lemma for `IsScenarioGlobalMin`. -/
theorem isScenarioGlobalMin_iff {Θ X : Type*} {P : RobustProblem Θ X} {N : ℕ}
    {d : Fin N → X} {v : Θ} :
    IsScenarioGlobalMin P d v ↔
      v ∈ scenarioFeasibleSet P d ∧ IsMinOn P.objective (scenarioFeasibleSet P d) v :=
  Iff.rfl

/-- A local minimiser of the scenario optimisation problem `SP` for scenarios `d`. -/
def IsScenarioLocalMin {Θ X : Type*} [TopologicalSpace Θ] (P : RobustProblem Θ X) {N : ℕ}
    (d : Fin N → X) (v : Θ) : Prop :=
  v ∈ scenarioFeasibleSet P d ∧ IsLocalMinOn P.objective (scenarioFeasibleSet P d) v

/-- Unfolding lemma for `IsScenarioLocalMin`. -/
theorem isScenarioLocalMin_iff {Θ X : Type*} [TopologicalSpace Θ] {P : RobustProblem Θ X} {N : ℕ}
    {d : Fin N → X} {v : Θ} :
    IsScenarioLocalMin P d v ↔
      v ∈ scenarioFeasibleSet P d ∧ IsLocalMinOn P.objective (scenarioFeasibleSet P d) v :=
  Iff.rfl

/-- Every global minimiser of `SP` is a local minimiser of `SP`. -/
theorem IsScenarioGlobalMin.isScenarioLocalMin {Θ X : Type*} [TopologicalSpace Θ]
    {P : RobustProblem Θ X} {N : ℕ} {d : Fin N → X} {v : Θ}
    (h : IsScenarioGlobalMin P d v) : IsScenarioLocalMin P d v :=
  ⟨h.1, h.2.isLocalMinOn⟩

/-- The scenario problem `SP` is a relaxation of `P` whenever all sampled scenarios lie in `D`. -/
theorem robustFeasibleSet_subset_scenarioFeasibleSet {Θ X : Type*} (P : RobustProblem Θ X)
    {N : ℕ} {d : Fin N → X} (hd : ∀ i : Fin N, d i ∈ P.uncertaintySet) :
    robustFeasibleSet P ⊆ scenarioFeasibleSet P d :=
  fun _ hv => ⟨hv.1, fun i => hv.2 (d i) (hd i)⟩

/-! ### Section 3.2: Neural Networks -/

/-- The scalar Rectified Linear Unit (ReLU) activation `z ↦ max 0 z`. -/
@[expose] def reluScalar (z : ℝ) : ℝ := max 0 z

/-- Unfolding lemma for `reluScalar`. -/
theorem reluScalar_def (z : ℝ) : reluScalar z = max 0 z := by rfl

/-- ReLU is always non-negative. -/
@[simp]
theorem reluScalar_nonneg (z : ℝ) : 0 ≤ reluScalar z := le_max_left 0 z

/-- ReLU equals its argument when `0 ≤ z`. -/
@[simp]
theorem reluScalar_of_nonneg {z : ℝ} (hz : 0 ≤ z) : reluScalar z = z := max_eq_right hz

/-- ReLU equals zero when `z ≤ 0`. -/
@[simp]
theorem reluScalar_of_nonpos {z : ℝ} (hz : z ≤ 0) : reluScalar z = 0 := max_eq_left hz

/-- ReLU is monotone on `ℝ`. -/
theorem monotone_reluScalar : Monotone reluScalar :=
  fun _ _ hab => max_le_max_left 0 hab

/-- ReLU is continuous on `ℝ`. -/
theorem continuous_reluScalar : Continuous reluScalar :=
  continuous_const.max continuous_id

/-- The scalar logistic sigmoid activation `z ↦ (1 + exp (-z))⁻¹`. -/
noncomputable def sigmoidScalar (z : ℝ) : ℝ := Real.sigmoid z

/-- Unfolding lemma for `sigmoidScalar`. -/
theorem sigmoidScalar_def (z : ℝ) : sigmoidScalar z = Real.sigmoid z := by rfl

/-- Sigmoid is strictly positive everywhere. -/
theorem sigmoidScalar_pos (z : ℝ) : 0 < sigmoidScalar z := Real.sigmoid_pos z

/-- Sigmoid is strictly less than one everywhere. -/
theorem sigmoidScalar_lt_one (z : ℝ) : sigmoidScalar z < 1 := Real.sigmoid_lt_one z

/-- Sigmoid is strictly monotone on `ℝ`. -/
theorem strictMono_sigmoidScalar : StrictMono sigmoidScalar := Real.sigmoid_strictMono

/-- Sigmoid is monotone on `ℝ`. -/
theorem monotone_sigmoidScalar : Monotone sigmoidScalar := Real.sigmoid_monotone

/-- Sigmoid is continuous on `ℝ`. -/
theorem continuous_sigmoidScalar : Continuous sigmoidScalar := _root_.continuous_sigmoid

/-- Realization of a fully-connected neural network `A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)`
with `L` hidden layers, input dimension `n`, and output dimension `m`. -/
@[expose] def fcnnRealize {L n m : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hn : A.width 0 = n) (hm : A.width (Fin.last (L + 1)) = m)
    (θ : A.Parameters) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j => A.realize θ (fun i => x (i.cast hn)) (j.cast hm.symm)

/-- When the input and output widths match definitionally, `fcnnRealize` coincides with
`TauCeti.Neuromanifold.MLPSpec.realize`. -/
@[simp]
theorem fcnnRealize_rfl {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) :
    fcnnRealize A rfl rfl θ x = A.realize θ x := by rfl

/-! ### Section 3.3: Neural Network Verification -/

/-- A formal input-output property `φ = (X_φ, Y_φ)` on networks `ℝ^n → ℝ^m`. -/
@[ext]
structure Property (n m : ℕ) where
  /-- Input set `X_φ ⊆ ℝ^n`. -/
  inputSet : Set (Fin n → ℝ)
  /-- Output set `Y_φ ⊆ ℝ^m`. -/
  outputSet : Set (Fin m → ℝ)

/-- A specification `Φ = {φ_1, ..., φ_S}` is a set of properties. -/
abbrev Specification (n m : ℕ) : Type := Set (Property n m)

/-- A network `net : ℝ^n → ℝ^m` models (satisfies) a property `φ = (X_φ, Y_φ)` (`net ⊨ φ`)
when `net x ∈ Y_φ` for all `x ∈ X_φ`. -/
def ModelsProperty {n m : ℕ} (net : (Fin n → ℝ) → (Fin m → ℝ)) (φ : Property n m) : Prop :=
  ∀ x ∈ φ.inputSet, net x ∈ φ.outputSet

/-- Unfolding lemma for `ModelsProperty`. -/
theorem modelsProperty_iff {n m : ℕ} {net : (Fin n → ℝ) → (Fin m → ℝ)} {φ : Property n m} :
    ModelsProperty net φ ↔ ∀ x ∈ φ.inputSet, net x ∈ φ.outputSet :=
  Iff.rfl

/-- A network `net : ℝ^n → ℝ^m` models (satisfies) a specification `Φ` (`net ⊨ Φ`) when it
models every property `φ ∈ Φ`. -/
def ModelsSpec {n m : ℕ} (net : (Fin n → ℝ) → (Fin m → ℝ)) (Φ : Specification n m) : Prop :=
  ∀ φ ∈ Φ, ModelsProperty net φ

/-- Unfolding lemma for `ModelsSpec`. -/
theorem modelsSpec_iff {n m : ℕ} {net : (Fin n → ℝ) → (Fin m → ℝ)} {Φ : Specification n m} :
    ModelsSpec net Φ ↔ ∀ φ ∈ Φ, ModelsProperty net φ :=
  Iff.rfl

/-- An input `x ∈ X_φ` for which `net x ∉ Y_φ` is a counterexample to `φ`. -/
def IsCounterexample {n m : ℕ} (net : (Fin n → ℝ) → (Fin m → ℝ))
    (φ : Property n m) (x : Fin n → ℝ) : Prop :=
  x ∈ φ.inputSet ∧ net x ∉ φ.outputSet

/-- Unfolding lemma for `IsCounterexample`. -/
theorem isCounterexample_iff {n m : ℕ} {net : (Fin n → ℝ) → (Fin m → ℝ)}
    {φ : Property n m} {x : Fin n → ℝ} :
    IsCounterexample net φ x ↔ x ∈ φ.inputSet ∧ net x ∉ φ.outputSet :=
  Iff.rfl

/-- A network fails to model `φ` if and only if there exists a counterexample. -/
theorem not_modelsProperty_iff_exists_counterexample {n m : ℕ}
    {net : (Fin n → ℝ) → (Fin m → ℝ)} {φ : Property n m} :
    ¬ ModelsProperty net φ ↔ ∃ x, IsCounterexample net φ x := by
  simp [ModelsProperty, IsCounterexample]

/-- A function `fSat : ℝ^m → ℝ` is a satisfaction function of `φ = (X_φ, Y_φ)` if
`y ∈ Y_φ ↔ 0 ≤ fSat y` for all `y ∈ ℝ^m`. -/
@[expose] def IsSatisfactionFunction {n m : ℕ} (φ : Property n m) (fSat : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ y : Fin m → ℝ, y ∈ φ.outputSet ↔ 0 ≤ fSat y

/-- Unfolding lemma for `IsSatisfactionFunction`. -/
theorem isSatisfactionFunction_iff {n m : ℕ} {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ} :
    IsSatisfactionFunction φ fSat ↔ ∀ y : Fin m → ℝ, y ∈ φ.outputSet ↔ 0 ≤ fSat y :=
  Iff.rfl

/-- Under a satisfaction function `fSat`, `x` is a counterexample iff `x ∈ X_φ` and
`fSat (net x) < 0`. -/
theorem isCounterexample_iff_fSat_lt_zero {n m : ℕ} {net : (Fin n → ℝ) → (Fin m → ℝ)}
    {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ} (hf : IsSatisfactionFunction φ fSat)
    {x : Fin n → ℝ} :
    IsCounterexample net φ x ↔ x ∈ φ.inputSet ∧ fSat (net x) < 0 := by
  simp [IsCounterexample, hf (net x)]

/-- Under a satisfaction function `fSat`, `ModelsProperty net φ` holds iff `0 ≤ fSat (net x)` for
all `x ∈ φ.inputSet`. -/
theorem modelsProperty_iff_forall_fSat_nonneg {n m : ℕ} {net : (Fin n → ℝ) → (Fin m → ℝ)}
    {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ} (hf : IsSatisfactionFunction φ fSat) :
    ModelsProperty net φ ↔ ∀ x ∈ φ.inputSet, 0 ≤ fSat (net x) :=
  forall₂_congr fun x _ => hf (net x)

/-- A real-valued function on a real vector space is affine if it is a linear functional plus a
scalar constant. -/
def IsAffineReal {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, f x = L x + c

/-- Unfolding lemma for `IsAffineReal`. -/
theorem isAffineReal_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} :
    IsAffineReal f ↔ ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, f x = L x + c :=
  Iff.rfl

/-- Every linear functional is affine. -/
theorem IsAffineReal.of_linear {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) :
    IsAffineReal L :=
  ⟨L, 0, fun x => (add_zero (L x)).symm⟩

/-- Every constant function is affine. -/
theorem IsAffineReal.const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) :
    IsAffineReal (fun _ : E => c) :=
  ⟨0, c, fun _ => (zero_add c).symm⟩

/-- A property `φ` with satisfaction function `fSat` is a linear property when `φ.inputSet` is a
convex polyhedron and `fSat` is affine. -/
@[expose] def IsLinearProperty {n m : ℕ} (φ : Property n m) (fSat : (Fin m → ℝ) → ℝ) : Prop :=
  IsSatisfactionFunction φ fSat ∧ TauCeti.IsConvexPolyhedron φ.inputSet ∧ IsAffineReal fSat

/-- Unfolding lemma for `IsLinearProperty`. -/
theorem isLinearProperty_iff {n m : ℕ} {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ} :
    IsLinearProperty φ fSat ↔
      IsSatisfactionFunction φ fSat ∧ TauCeti.IsConvexPolyhedron φ.inputSet ∧ IsAffineReal fSat :=
  Iff.rfl

/-- A specification `Φ` with satisfaction functions `fSat` is a linear specification when every
property in `Φ` is linear. -/
def IsLinearSpecification {n m : ℕ} (Φ : Specification n m)
    (fSat : Property n m → (Fin m → ℝ) → ℝ) : Prop :=
  ∀ φ ∈ Φ, IsLinearProperty φ (fSat φ)

/-- Unfolding lemma for `IsLinearSpecification`. -/
theorem isLinearSpecification_iff {n m : ℕ} {Φ : Specification n m}
    {fSat : Property n m → (Fin m → ℝ) → ℝ} :
    IsLinearSpecification Φ fSat ↔ ∀ φ ∈ Φ, IsLinearProperty φ (fSat φ) := by
  rfl

/-- A global minimiser `x*` of the verification problem `V` (`min_{x ∈ X_φ} fSat (net x)`). -/
def IsGlobalMinV {n m : ℕ} (net : (Fin n → ℝ) → (Fin m → ℝ))
    (φ : Property n m) (fSat : (Fin m → ℝ) → ℝ) (xStar : Fin n → ℝ) : Prop :=
  xStar ∈ φ.inputSet ∧ IsMinOn (fun x => fSat (net x)) φ.inputSet xStar

/-- Unfolding lemma for `IsGlobalMinV`. -/
theorem isGlobalMinV_iff {n m : ℕ} {net : (Fin n → ℝ) → (Fin m → ℝ)}
    {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ} {xStar : Fin n → ℝ} :
    IsGlobalMinV net φ fSat xStar ↔
      xStar ∈ φ.inputSet ∧ IsMinOn (fun x => fSat (net x)) φ.inputSet xStar :=
  Iff.rfl

/-- The optimal value `f_Sat^* = inf_{x ∈ X_φ} fSat (net x)` of the verification problem `V`. -/
noncomputable def verificationOptimalValue {n m : ℕ} (net : (Fin n → ℝ) → (Fin m → ℝ))
    (φ : Property n m) (fSat : (Fin m → ℝ) → ℝ) : ℝ :=
  sInf ((fun x => fSat (net x)) '' φ.inputSet)

/-- Unfolding lemma for `verificationOptimalValue`. -/
theorem verificationOptimalValue_def {n m : ℕ} (net : (Fin n → ℝ) → (Fin m → ℝ))
    (φ : Property n m) (fSat : (Fin m → ℝ) → ℝ) :
    verificationOptimalValue net φ fSat = sInf ((fun x => fSat (net x)) '' φ.inputSet) := by rfl

/-- Attained-minimum characterization of property satisfaction: when `x*` is a global minimiser of
the verification problem `V`, `net ⊨ φ` holds if and only if `fSat (net x*) ≥ 0`. -/
theorem modelsProperty_iff_isGlobalMinV_nonneg {n m : ℕ} {net : (Fin n → ℝ) → (Fin m → ℝ)}
    {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ} {xStar : Fin n → ℝ}
    (hf : IsSatisfactionFunction φ fSat) (hmin : IsGlobalMinV net φ fSat xStar) :
    ModelsProperty net φ ↔ 0 ≤ fSat (net xStar) := by
  rw [modelsProperty_iff_forall_fSat_nonneg hf]
  exact ⟨fun h => h xStar hmin.1, fun h x hx => h.trans (hmin.2 hx)⟩

/-- Infimum characterization of property satisfaction: when `X_φ` is non-empty and
`x ↦ fSat (net x)` is bounded below on `X_φ`, `net ⊨ φ` holds if and only if the optimal value
`f_Sat^*` of `V` is non-negative. -/
theorem modelsProperty_iff_verificationOptimalValue_nonneg {n m : ℕ}
    {net : (Fin n → ℝ) → (Fin m → ℝ)} {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ}
    (hf : IsSatisfactionFunction φ fSat) (hne : φ.inputSet.Nonempty)
    (hbdd : BddBelow ((fun x => fSat (net x)) '' φ.inputSet)) :
    ModelsProperty net φ ↔ 0 ≤ verificationOptimalValue net φ fSat := by
  rw [modelsProperty_iff_forall_fSat_nonneg hf, verificationOptimalValue_def]
  constructor
  · intro h
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · intro h x hx
    exact h.trans (csInf_le hbdd ⟨x, hx, rfl⟩)

/-- A counterexample searcher evaluates a candidate input in `X_φ` to bound the minimum of `V`
above, returning `some x` when a candidate input is produced or `none` if no violation is found. -/
@[ext]
structure CounterexampleSearcher (n m : ℕ) where
  /-- Search routine returning an optional candidate input in `ℝ^n`. -/
  search : ((Fin n → ℝ) → (Fin m → ℝ)) → Property n m → ((Fin m → ℝ) → ℝ) → Option (Fin n → ℝ)

/-- A counterexample searcher is sound if every returned point lies in `φ.inputSet`, so its
satisfaction value is a valid upper bound on `V` (and negative values yield genuine
counterexamples). -/
def IsSoundSearcher {n m : ℕ} (S : CounterexampleSearcher n m) : Prop :=
  ∀ net φ fSat x, S.search net φ fSat = some x → x ∈ φ.inputSet

/-- If a sound searcher returns `some x` with `fSat (net x) < 0`, then `x` is a genuine
counterexample. -/
theorem IsSoundSearcher.isCounterexample_of_lt_zero {n m : ℕ}
    {S : CounterexampleSearcher n m} (hS : IsSoundSearcher S)
    {net : (Fin n → ℝ) → (Fin m → ℝ)} {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ}
    (hf : IsSatisfactionFunction φ fSat) {x : Fin n → ℝ}
    (hres : S.search net φ fSat = some x) (hlt : fSat (net x) < 0) :
    IsCounterexample net φ x :=
  (isCounterexample_iff_fSat_lt_zero hf).2 ⟨hS net φ fSat x hres, hlt⟩

/-- Any candidate input returned by a sound searcher gives an upper bound on the optimal value
of the verification problem `V`. -/
theorem IsSoundSearcher.verificationOptimalValue_le {n m : ℕ}
    {S : CounterexampleSearcher n m} (hS : IsSoundSearcher S)
    {net : (Fin n → ℝ) → (Fin m → ℝ)} {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ}
    (hbdd : BddBelow ((fun x => fSat (net x)) '' φ.inputSet)) {x : Fin n → ℝ}
    (hres : S.search net φ fSat = some x) :
    verificationOptimalValue net φ fSat ≤ fSat (net x) :=
  csInf_le hbdd ⟨x, hS net φ fSat x hres, rfl⟩

/-- A counterexample searcher is complete if it finds a counterexample whenever one exists. -/
def IsCompleteSearcher {n m : ℕ} (S : CounterexampleSearcher n m) : Prop :=
  ∀ net φ fSat, IsSatisfactionFunction φ fSat → (∃ x, IsCounterexample net φ x) →
    ∃ x, S.search net φ fSat = some x ∧ IsCounterexample net φ x

/-- A verifier is a sound and complete counterexample searcher. -/
def IsVerifier {n m : ℕ} (S : CounterexampleSearcher n m) : Prop :=
  IsSoundSearcher S ∧ IsCompleteSearcher S

/-- If a verifier returns `none`, then `net ⊨ φ` holds. -/
theorem IsVerifier.modelsProperty_of_eq_none {n m : ℕ}
    {S : CounterexampleSearcher n m} (hV : IsVerifier S)
    {net : (Fin n → ℝ) → (Fin m → ℝ)} {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ}
    (hf : IsSatisfactionFunction φ fSat) (hnone : S.search net φ fSat = none) :
    ModelsProperty net φ := by
  by_contra hnot
  obtain ⟨x, hx, _⟩ := hV.2 net φ fSat hf (not_modelsProperty_iff_exists_counterexample.1 hnot)
  rw [hnone] at hx
  cases hx

/-- A falsifier is a sound but incomplete counterexample searcher. -/
def IsFalsifier {n m : ℕ} (S : CounterexampleSearcher n m) : Prop :=
  IsSoundSearcher S ∧ ¬ IsCompleteSearcher S

/-- An optimal verifier is a verifier that always returns a global minimiser of `V` whenever `V`
admits a global minimiser. -/
def IsOptimalVerifier {n m : ℕ} (S : CounterexampleSearcher n m) : Prop :=
  IsVerifier S ∧ ∀ net φ fSat, IsSatisfactionFunction φ fSat →
    (∃ xStar, IsGlobalMinV net φ fSat xStar) →
    ∃ x, S.search net φ fSat = some x ∧ IsGlobalMinV net φ fSat x

/-- An early-exit verifier is a verifier (which may return any counterexample without requiring
it to globally minimise `V`). -/
def IsEarlyExitVerifier {n m : ℕ} (S : CounterexampleSearcher n m) : Prop :=
  IsVerifier S

/-- Every optimal verifier is in particular an early-exit verifier. -/
theorem IsOptimalVerifier.isEarlyExitVerifier {n m : ℕ}
    {S : CounterexampleSearcher n m} (h : IsOptimalVerifier S) : IsEarlyExitVerifier S :=
  h.1

/-- Non-vacuity of optimal verifiers: for every input and output dimension, there exists a
counterexample searcher satisfying `IsOptimalVerifier`. -/
theorem exists_isOptimalVerifier (n m : ℕ) :
    ∃ S : CounterexampleSearcher n m, IsOptimalVerifier S := by
  classical
  refine ⟨⟨fun net φ fSat =>
    if hmin : ∃ xStar, IsGlobalMinV net φ fSat xStar then
      some hmin.choose
    else if hce : ∃ x, IsCounterexample net φ x then
      some hce.choose
    else
      none⟩, ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro net φ fSat x hres
    dsimp only at hres
    split_ifs at hres with hmin hce
    · injection hres with hx
      rw [← hx]
      exact hmin.choose_spec.1
    · injection hres with hx
      rw [← hx]
      exact hce.choose_spec.1
  · intro net φ fSat hf hce
    by_cases hmin : ∃ xStar, IsGlobalMinV net φ fSat xStar
    · refine ⟨hmin.choose, ?_, ?_⟩
      · simp [hmin]
      · have hnot : ¬ ModelsProperty net φ :=
          not_modelsProperty_iff_exists_counterexample.2 hce
        have hlt : fSat (net hmin.choose) < 0 := by
          have hnge : ¬ 0 ≤ fSat (net hmin.choose) :=
            fun hge => hnot ((modelsProperty_iff_isGlobalMinV_nonneg hf hmin.choose_spec).2 hge)
          exact lt_of_not_ge hnge
        exact (isCounterexample_iff_fSat_lt_zero hf).2 ⟨hmin.choose_spec.1, hlt⟩
    · refine ⟨hce.choose, ?_, hce.choose_spec⟩
      simp [hmin, hce]
  · intro net φ fSat _ hmin
    refine ⟨hmin.choose, ?_, hmin.choose_spec⟩
    simp [hmin]

/-- Non-vacuity of falsifiers: for every input and output dimension, there exists a sound but
incomplete counterexample searcher. -/
theorem exists_isFalsifier (n m : ℕ) :
    ∃ S : CounterexampleSearcher n m, IsFalsifier S := by
  refine ⟨⟨fun _ _ _ => none⟩, ?_, ?_⟩
  · intro _ _ _ _ h
    cases h
  · intro hcomp
    let φ : Property n m := ⟨Set.univ, ∅⟩
    let fSat : (Fin m → ℝ) → ℝ := fun _ => -1
    let net : (Fin n → ℝ) → (Fin m → ℝ) := fun _ _ => 0
    have hf : IsSatisfactionFunction φ fSat := by
      intro y
      simp only [φ, fSat, Set.mem_empty_iff_false, false_iff, not_le]
      linarith
    have hce : ∃ x, IsCounterexample net φ x :=
      ⟨fun _ => 0, by simp [IsCounterexample, φ]⟩
    obtain ⟨_, hx, _⟩ := hcomp net φ fSat hf hce
    cases hx

/-! ### Sections 3.4–3.5: Neural Network Repair and Counterexample-Guided Repair (Algorithm 1) -/

/-- A neural network repair problem `R`: minimise `objective θ` over `θ ∈ Θ` subject to
`fSat (net θ x) ≥ 0` for all `x ∈ property.inputSet`. -/
@[ext]
structure RepairProblem (Θ : Type*) (n m : ℕ) where
  /-- Parameterised neural network `net_θ : ℝ^n → ℝ^m`. -/
  net : Θ → (Fin n → ℝ) → (Fin m → ℝ)
  /-- Safety property `φ = (X_φ, Y_φ)` to be enforced. -/
  property : Property n m
  /-- Satisfaction function `fSat : ℝ^m → ℝ` for `φ`. -/
  fSat : (Fin m → ℝ) → ℝ
  /-- Performance measure `J : Θ → ℝ` to be minimised. -/
  objective : Θ → ℝ

/-- Viewing a repair problem `R` as a robust optimisation problem `P` with `V = univ` and
`D = X_φ`. -/
def RepairProblem.toRobustProblem {Θ : Type*} {n m : ℕ} (R : RepairProblem Θ n m) :
    RobustProblem Θ (Fin n → ℝ) where
  varDomain := Set.univ
  uncertaintySet := R.property.inputSet
  objective := R.objective
  constraint := fun θ x => R.fSat (R.net θ x)

/-- The feasible set `{θ | ∀ x ∈ X_φ, 0 ≤ fSat (net θ x)}` of a repair problem `R`. -/
def repairFeasibleSet {Θ : Type*} {n m : ℕ} (R : RepairProblem Θ n m) : Set Θ :=
  {θ | ∀ x ∈ R.property.inputSet, 0 ≤ R.fSat (R.net θ x)}

/-- Unfolding lemma for `repairFeasibleSet`. -/
theorem mem_repairFeasibleSet_iff {Θ : Type*} {n m : ℕ} {R : RepairProblem Θ n m} {θ : Θ} :
    θ ∈ repairFeasibleSet R ↔ ∀ x ∈ R.property.inputSet, 0 ≤ R.fSat (R.net θ x) :=
  Iff.rfl

/-- `repairFeasibleSet R` coincides with `robustFeasibleSet R.toRobustProblem`. -/
theorem repairFeasibleSet_eq_robustFeasibleSet {Θ : Type*} {n m : ℕ} (R : RepairProblem Θ n m) :
    repairFeasibleSet R = robustFeasibleSet R.toRobustProblem := by
  ext θ
  rw [mem_repairFeasibleSet_iff, mem_robustFeasibleSet_iff]
  change (∀ x ∈ R.property.inputSet, 0 ≤ R.fSat (R.net θ x)) ↔
    θ ∈ Set.univ ∧ ∀ x ∈ R.property.inputSet, 0 ≤ R.fSat (R.net θ x)
  simp

/-- Under a satisfaction function `fSat`, `θ` is feasible for `R` iff `R.net θ ⊨ R.property`. -/
theorem mem_repairFeasibleSet_iff_modelsProperty {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m} (hf : IsSatisfactionFunction R.property R.fSat) {θ : Θ} :
    θ ∈ repairFeasibleSet R ↔ ModelsProperty (R.net θ) R.property :=
  (modelsProperty_iff_forall_fSat_nonneg hf).symm

/-- Equivalent verification-value reformulation `R'`: when `V` attains a global minimum at
`xStar`, `θ` is feasible for `R` iff `0 ≤ R.fSat (R.net θ xStar)`. -/
theorem mem_repairFeasibleSet_iff_isGlobalMinV_nonneg {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : Θ} {xStar : Fin n → ℝ}
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hmin : IsGlobalMinV (R.net θ) R.property R.fSat xStar) :
    θ ∈ repairFeasibleSet R ↔ 0 ≤ R.fSat (R.net θ xStar) :=
  (mem_repairFeasibleSet_iff_modelsProperty hf).trans
    (modelsProperty_iff_isGlobalMinV_nonneg hf hmin)

/-- Infimum verification-value reformulation `R'`: when `X_φ` is non-empty and
`x ↦ R.fSat (R.net θ x)` is bounded below on `X_φ`, `θ` is feasible for `R` iff the optimal value
of the verification problem `V` is non-negative. -/
theorem mem_repairFeasibleSet_iff_verificationOptimalValue_nonneg {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : Θ}
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hne : R.property.inputSet.Nonempty)
    (hbdd : BddBelow ((fun x => R.fSat (R.net θ x)) '' R.property.inputSet)) :
    θ ∈ repairFeasibleSet R ↔ 0 ≤ verificationOptimalValue (R.net θ) R.property R.fSat :=
  (mem_repairFeasibleSet_iff_modelsProperty hf).trans
    (modelsProperty_iff_verificationOptimalValue_nonneg hf hne hbdd)

/-- A global minimiser `θ†` of the repair problem `R`. -/
def IsRepairGlobalMin {Θ : Type*} {n m : ℕ} (R : RepairProblem Θ n m) (θ : Θ) : Prop :=
  θ ∈ repairFeasibleSet R ∧ IsMinOn R.objective (repairFeasibleSet R) θ

/-- Unfolding lemma for `IsRepairGlobalMin`. -/
theorem isRepairGlobalMin_iff {Θ : Type*} {n m : ℕ} {R : RepairProblem Θ n m} {θ : Θ} :
    IsRepairGlobalMin R θ ↔ θ ∈ repairFeasibleSet R ∧ IsMinOn R.objective (repairFeasibleSet R) θ :=
  Iff.rfl

/-- A local minimiser `θ†` of the repair problem `R`. -/
def IsRepairLocalMin {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : Θ) : Prop :=
  θ ∈ repairFeasibleSet R ∧ IsLocalMinOn R.objective (repairFeasibleSet R) θ

/-- Unfolding lemma for `IsRepairLocalMin`. -/
theorem isRepairLocalMin_iff {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : Θ} :
    IsRepairLocalMin R θ ↔
      θ ∈ repairFeasibleSet R ∧ IsLocalMinOn R.objective (repairFeasibleSet R) θ :=
  Iff.rfl

/-- Every global minimiser of `R` is a local minimiser of `R`. -/
theorem IsRepairGlobalMin.isRepairLocalMin {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : Θ} (h : IsRepairGlobalMin R θ) : IsRepairLocalMin R θ :=
  ⟨h.1, h.2.isLocalMinOn⟩

/-- The feasible set `{θ | ∀ i : Fin N, 0 ≤ fSat (net θ (xs i))}` of the counterexample-removal
scenario subproblem `CR_N`. -/
def crFeasibleSet {Θ : Type*} {n m : ℕ} (R : RepairProblem Θ n m)
    {N : ℕ} (xs : Fin N → (Fin n → ℝ)) : Set Θ :=
  {θ | ∀ i : Fin N, 0 ≤ R.fSat (R.net θ (xs i))}

/-- Unfolding lemma for `crFeasibleSet`. -/
theorem mem_crFeasibleSet_iff {Θ : Type*} {n m : ℕ} {R : RepairProblem Θ n m}
    {N : ℕ} {xs : Fin N → (Fin n → ℝ)} {θ : Θ} :
    θ ∈ crFeasibleSet R xs ↔ ∀ i : Fin N, 0 ≤ R.fSat (R.net θ (xs i)) :=
  Iff.rfl

/-- `CR_0` has no constraints, so its feasible set is `Set.univ`. -/
@[simp]
theorem crFeasibleSet_zero {Θ : Type*} {n m : ℕ} (R : RepairProblem Θ n m)
    (xs : Fin 0 → (Fin n → ℝ)) :
    crFeasibleSet R xs = Set.univ := by
  ext θ
  rw [mem_crFeasibleSet_iff (R := R)]
  simp

/-- The repair feasible set is contained in `crFeasibleSet R xs` whenever every `xs i` lies in
`R.property.inputSet`. -/
theorem repairFeasibleSet_subset_crFeasibleSet {Θ : Type*} {n m : ℕ}
    (R : RepairProblem Θ n m) {N : ℕ} {xs : Fin N → (Fin n → ℝ)}
    (hxs : ∀ i : Fin N, xs i ∈ R.property.inputSet) :
    repairFeasibleSet R ⊆ crFeasibleSet R xs := by
  intro θ hθ
  rw [mem_crFeasibleSet_iff (R := R)]
  intro i
  exact mem_repairFeasibleSet_iff.1 hθ (xs i) (hxs i)

/-- A global minimiser of the counterexample-removal problem `CR_N`. -/
def IsGlobalMinCR {Θ : Type*} {n m : ℕ} (R : RepairProblem Θ n m)
    {N : ℕ} (xs : Fin N → (Fin n → ℝ)) (θ : Θ) : Prop :=
  θ ∈ crFeasibleSet R xs ∧ IsMinOn R.objective (crFeasibleSet R xs) θ

/-- Unfolding lemma for `IsGlobalMinCR`. -/
theorem isGlobalMinCR_iff {Θ : Type*} {n m : ℕ} {R : RepairProblem Θ n m}
    {N : ℕ} {xs : Fin N → (Fin n → ℝ)} {θ : Θ} :
    IsGlobalMinCR R xs θ ↔ θ ∈ crFeasibleSet R xs ∧ IsMinOn R.objective (crFeasibleSet R xs) θ :=
  Iff.rfl

/-- A local minimiser of the counterexample-removal problem `CR_N`. -/
def IsLocalMinCR {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ} (R : RepairProblem Θ n m)
    {N : ℕ} (xs : Fin N → (Fin n → ℝ)) (θ : Θ) : Prop :=
  θ ∈ crFeasibleSet R xs ∧ IsLocalMinOn R.objective (crFeasibleSet R xs) θ

/-- Unfolding lemma for `IsLocalMinCR`. -/
theorem isLocalMinCR_iff {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {N : ℕ} {xs : Fin N → (Fin n → ℝ)} {θ : Θ} :
    IsLocalMinCR R xs θ ↔
      θ ∈ crFeasibleSet R xs ∧ IsLocalMinOn R.objective (crFeasibleSet R xs) θ :=
  Iff.rfl

/-- Every global minimiser of `CR_N` is a local minimiser of `CR_N`. -/
theorem IsGlobalMinCR.isLocalMinCR {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {N : ℕ} {xs : Fin N → (Fin n → ℝ)} {θ : Θ}
    (h : IsGlobalMinCR R xs θ) : IsLocalMinCR R xs θ :=
  ⟨h.1, h.2.isLocalMinOn⟩

/-- A `K`-step prefix of Algorithm 1 (local-minimiser `CR_k` and global-minimiser `V_{k+1}`),
where `θ k` represents `θ^{(k)}` (`k ≥ 0`) and `x k` represents `x^{(k+1)}` (`k + 1 ≥ 1`). -/
@[expose] def IsCgrStepSequence {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : ℕ → Θ) (x : ℕ → (Fin n → ℝ)) (K : ℕ) : Prop :=
  ∀ k < K, IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
    IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k)

/-- Unfolding lemma for `IsCgrStepSequence`. -/
theorem isCgrStepSequence_iff {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {K : ℕ} :
    IsCgrStepSequence R θ x K ↔
      ∀ k < K, IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
        IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k) :=
  Iff.rfl

/-- A terminating execution of Algorithm 1 after `nBar ≥ 1` repair steps: the stopping condition
fails at steps `0, ..., nBar - 2` and holds at step `nBar - 1`, returning `θ (nBar - 1)`. -/
@[expose] def IsCgrTerminatingRun {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : ℕ → Θ) (x : ℕ → (Fin n → ℝ)) (nBar : ℕ) : Prop :=
  1 ≤ nBar ∧ IsCgrStepSequence R θ x nBar ∧
    (∀ k : ℕ, k + 1 < nBar → R.fSat (R.net (θ k) (x k)) < 0) ∧
    0 ≤ R.fSat (R.net (θ (nBar - 1)) (x (nBar - 1)))

/-- Unfolding lemma for `IsCgrTerminatingRun`. -/
theorem isCgrTerminatingRun_iff {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ} :
    IsCgrTerminatingRun R θ x nBar ↔
      1 ≤ nBar ∧ IsCgrStepSequence R θ x nBar ∧
        (∀ k : ℕ, k + 1 < nBar → R.fSat (R.net (θ k) (x k)) < 0) ∧
        0 ≤ R.fSat (R.net (θ (nBar - 1)) (x (nBar - 1))) :=
  Iff.rfl

/-- A non-terminating (infinite) execution of Algorithm 1: every repair step `k : ℕ` produces a
local minimiser of `CR_k` and a global minimiser of `V_{k+1}` with strictly negative value. -/
@[expose] def IsCgrInfiniteRun {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : ℕ → Θ) (x : ℕ → (Fin n → ℝ)) : Prop :=
  ∀ k : ℕ, IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
    IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k) ∧
    R.fSat (R.net (θ k) (x k)) < 0

/-- Unfolding lemma for `IsCgrInfiniteRun`. -/
theorem isCgrInfiniteRun_iff {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} :
    IsCgrInfiniteRun R θ x ↔
      ∀ k : ℕ, IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
        IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k) ∧
        R.fSat (R.net (θ k) (x k)) < 0 :=
  Iff.rfl

/-- Any `K`-step prefix of an infinite execution is a valid CGR step sequence. -/
theorem IsCgrInfiniteRun.isCgrStepSequence {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)}
    (h : IsCgrInfiniteRun R θ x) (K : ℕ) : IsCgrStepSequence R θ x K :=
  fun k _ => ⟨(h k).1, (h k).2.1⟩

/-- A `K`-step prefix of Algorithm 1 using global minimisers of `CR_k`. -/
@[expose] def IsCgrGlobalStepSequence {Θ : Type*} {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : ℕ → Θ) (x : ℕ → (Fin n → ℝ)) (K : ℕ) : Prop :=
  ∀ k < K, IsGlobalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
    IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k)

/-- Every global step sequence is a local step sequence. -/
theorem IsCgrGlobalStepSequence.isCgrStepSequence {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {K : ℕ}
    (h : IsCgrGlobalStepSequence R θ x K) : IsCgrStepSequence R θ x K :=
  fun k hk => ⟨(h k hk).1.isLocalMinCR, (h k hk).2⟩

/-- A terminating execution of Algorithm 1 using global minimisers of `CR_k`. -/
@[expose] def IsCgrGlobalTerminatingRun {Θ : Type*} {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : ℕ → Θ) (x : ℕ → (Fin n → ℝ)) (nBar : ℕ) : Prop :=
  1 ≤ nBar ∧ IsCgrGlobalStepSequence R θ x nBar ∧
    (∀ k : ℕ, k + 1 < nBar → R.fSat (R.net (θ k) (x k)) < 0) ∧
    0 ≤ R.fSat (R.net (θ (nBar - 1)) (x (nBar - 1)))

/-- Every global terminating run is a local terminating run. -/
theorem IsCgrGlobalTerminatingRun.isCgrTerminatingRun {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (h : IsCgrGlobalTerminatingRun R θ x nBar) : IsCgrTerminatingRun R θ x nBar :=
  ⟨h.1, h.2.1.isCgrStepSequence, h.2.2⟩

/-- A non-terminating execution of Algorithm 1 using global minimisers of `CR_k`. -/
@[expose] def IsCgrGlobalInfiniteRun {Θ : Type*} {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : ℕ → Θ) (x : ℕ → (Fin n → ℝ)) : Prop :=
  ∀ k : ℕ, IsGlobalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
    IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k) ∧
    R.fSat (R.net (θ k) (x k)) < 0

/-- Every global infinite run is a local infinite run. -/
theorem IsCgrGlobalInfiniteRun.isCgrInfiniteRun {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)}
    (h : IsCgrGlobalInfiniteRun R θ x) : IsCgrInfiniteRun R θ x :=
  fun k => ⟨(h k).1.isLocalMinCR, (h k).2⟩

/-- A non-terminating execution of counterexample-guided repair using an early-exit verifier:
each `x k` is any counterexample in `X_φ` with `fSat (net (θ k) (x k)) < 0`. -/
def IsEarlyExitCgrInfiniteRun {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : ℕ → Θ) (x : ℕ → (Fin n → ℝ)) : Prop :=
  ∀ k : ℕ, IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
    x k ∈ R.property.inputSet ∧
    R.fSat (R.net (θ k) (x k)) < 0

/-- Unfolding lemma for `IsEarlyExitCgrInfiniteRun`. -/
theorem isEarlyExitCgrInfiniteRun_iff {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} :
    IsEarlyExitCgrInfiniteRun R θ x ↔
      ∀ k : ℕ, IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
        x k ∈ R.property.inputSet ∧
        R.fSat (R.net (θ k) (x k)) < 0 :=
  Iff.rfl

/-- A non-terminating execution of counterexample-guided repair using global minimisers of `CR_k`
and an early-exit verifier: each `x k` is any counterexample in `X_φ` with
`fSat (net (θ k) (x k)) < 0`. -/
def IsEarlyExitCgrGlobalInfiniteRun {Θ : Type*} {n m : ℕ}
    (R : RepairProblem Θ n m) (θ : ℕ → Θ) (x : ℕ → (Fin n → ℝ)) : Prop :=
  ∀ k : ℕ, IsGlobalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
    x k ∈ R.property.inputSet ∧
    R.fSat (R.net (θ k) (x k)) < 0

/-- Unfolding lemma for `IsEarlyExitCgrGlobalInfiniteRun`. -/
theorem isEarlyExitCgrGlobalInfiniteRun_iff {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} :
    IsEarlyExitCgrGlobalInfiniteRun R θ x ↔
      ∀ k : ℕ, IsGlobalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
        x k ∈ R.property.inputSet ∧
        R.fSat (R.net (θ k) (x k)) < 0 :=
  Iff.rfl

/-- Every global early-exit infinite run is a local early-exit infinite run. -/
theorem IsEarlyExitCgrGlobalInfiniteRun.isEarlyExitCgrInfiniteRun
    {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)}
    (h : IsEarlyExitCgrGlobalInfiniteRun R θ x) : IsEarlyExitCgrInfiniteRun R θ x :=
  fun k => ⟨(h k).1.isLocalMinCR, (h k).2⟩

end Papers.arxiv_2301_11342
