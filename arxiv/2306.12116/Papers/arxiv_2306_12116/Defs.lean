module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqiang Lan, Qi Liu, "Mean square
   exponential stability of numerical methods for stochastic differential delay equations",
   arXiv:2306.12116v1, https://arxiv.org/abs/2306.12116. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_12116/README.md.
-/

public import PaperLib.Probability.StochasticCalculus.DelaySDE.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Definitions, Assumptions, and Numerical Schemes for `arXiv:2306.12116v1`

Core mathematical definitions from Sections 1, 2, 3, and 4 of Guangqiang Lan and Qi Liu,
*"Mean square exponential stability of numerical methods for stochastic differential delay
equations"* (`arXiv:2306.12116v1`):

* Bounded delay functions (`BoundedDelay`, `StrictlyPosBoundedDelay`) and bounded `ℱ 0`-measurable
  initial path data `C^b_{ℱ₀}([-τ, 0], ℝ^d)` (`BoundedInitialHistory`).
* Local Lipschitz (`Assumption21`), one-sided Lipschitz (`AssumptionDanbian` and
  `DiagonalOneSidedLipschitz`), componentwise Khasminskii-type condition (`Assumption22` /
  `ComponentwiseKhasminskiiMatrix`), matrix stability criteria (`ConditionChangshu`,
  `ConditionChangshu3`), linear growth (`LinearGrowthDrift`, `KhasminskiiLinearGrowth`), and the
  classical norm-level Khasminskii condition (`KhasminskiiStabilityCond`).
* Discrete $\theta$-Euler–Maruyama (`IsThetaEulerScheme`) and modified truncated Euler–Maruyama
  (`modifiedTruncatedFun`, `IsMTEMTruncationRate`, `mtemScheme`) schemes, together with mean
  square (`IsContinuousMSES`, `IsDiscreteMSES`) and almost sure (`IsDiscreteASES`) exponential
  stability predicates.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2306_12116

/-! ### 1. Delay Functions and Initial Path Data -/

section DelayAndInitialData

/-- A bounded measurable delay function `0 ≤ τf t ≤ τ` for all `t : ℝ≥0`. -/
def BoundedDelay (τ : ℝ≥0) (τf : ℝ≥0 → ℝ) : Prop :=
  Measurable τf ∧ ∀ t : ℝ≥0, 0 ≤ τf t ∧ τf t ≤ (τ : ℝ)

/-- Definitional `↔` characterization of `BoundedDelay`. -/
@[simp]
theorem boundedDelay_iff {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} :
    BoundedDelay τ τf ↔ Measurable τf ∧ ∀ t : ℝ≥0, 0 ≤ τf t ∧ τf t ≤ (τ : ℝ) := Iff.rfl

/-- Strict-positivity variant `0 < τf t ≤ τ` as stated in Section 1 of the paper. -/
def StrictlyPosBoundedDelay (τ : ℝ≥0) (τf : ℝ≥0 → ℝ) : Prop :=
  Measurable τf ∧ ∀ t : ℝ≥0, 0 < τf t ∧ τf t ≤ (τ : ℝ)

/-- Definitional `↔` characterization of `StrictlyPosBoundedDelay`. -/
@[simp]
theorem strictlyPosBoundedDelay_iff {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} :
    StrictlyPosBoundedDelay τ τf ↔
      Measurable τf ∧ ∀ t : ℝ≥0, 0 < τf t ∧ τf t ≤ (τ : ℝ) := Iff.rfl

/-- Every strictly positive bounded delay is a bounded delay. -/
theorem StrictlyPosBoundedDelay.boundedDelay {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (h : StrictlyPosBoundedDelay τ τf) : BoundedDelay τ τf :=
  ⟨h.1, fun t ↦ ⟨(h.2 t).1.le, (h.2 t).2⟩⟩

/-- Every `BoundedDelay` takes values in `Set.Icc (0 : ℝ) τ`. -/
theorem BoundedDelay.mem_Icc {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (h : BoundedDelay τ τf) (t : ℝ≥0) :
    τf t ∈ Set.Icc (0 : ℝ) (τ : ℝ) := h.2 t

/-- Bounded `ℱ 0`-measurable initial history `ξ ∈ C^b_{ℱ₀}([-τ, 0], ℝ^d)`. -/
def BoundedInitialHistory {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (τ : ℝ≥0)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))) : Prop :=
  StronglyMeasurable[ℱ 0] ξ ∧ ∃ M : ℝ, ∀ ω, ‖ξ ω‖ ≤ M

/-- Definitional `↔` characterization of `BoundedInitialHistory`. -/
@[simp]
theorem boundedInitialHistory_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))} :
    BoundedInitialHistory ℱ τ ξ ↔
      StronglyMeasurable[ℱ 0] ξ ∧ ∃ M : ℝ, ∀ ω, ‖ξ ω‖ ≤ M := Iff.rfl

/-- Bounded `ℱ 0`-measurable initial data has finite `L²(P)` norm on any finite measure space. -/
theorem BoundedInitialHistory.memLp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ) : MemLp ξ 2 P := by
  obtain ⟨M, hM⟩ := hξ.2
  exact MemLp.of_bound (hξ.1.mono (ℱ.le 0)).aestronglyMeasurable M (.of_forall hM)

end DelayAndInitialData

/-! ### 2. Structural Assumptions on Drift and Diffusion Coefficients -/

section Assumptions

/-- **Assumption 2.1**: local Lipschitz continuity of `(f, g)` on closed balls
of radius `R > 0`, using Euclidean norm for `f` and Hilbert–Schmidt norm for `g`. -/
def Assumption21 {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 < L ∧
    ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
      ‖f x y - f x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) ∧
        ∑ l : Fin m, ‖g x y l - g x' y' l‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2

/-- Definitional `↔` characterization of `Assumption21`. -/
@[simp]
theorem assumption21_iff {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)} :
    Assumption21 f g ↔
      ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 < L ∧
        ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
          ‖f x y - f x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) ∧
            ∑ l : Fin m, ‖g x y l - g x' y' l‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2 := Iff.rfl

/-- **Assumption `danbian`**: one-sided Lipschitz continuity of `f` in its first
argument uniformly in the delay argument. -/
def AssumptionDanbian {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ x y x', ⟪x - x', f x y - f x' y⟫_ℝ ≤ L * ‖x - x'‖ ^ 2

/-- Definitional `↔` characterization of `AssumptionDanbian`. -/
@[simp]
theorem assumptionDanbian_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    AssumptionDanbian f ↔
      ∃ L : ℝ, 0 < L ∧ ∀ x y x', ⟪x - x', f x y - f x' y⟫_ℝ ≤ L * ‖x - x'‖ ^ 2 := Iff.rfl

/-- Diagonal one-sided Lipschitz continuity of `x ↦ f x x`, required when `τ((k+1)Δ) < Δ` in
the implicit `θ`-EM step. -/
def DiagonalOneSidedLipschitz {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ x x', ⟪x - x', f x x - f x' x'⟫_ℝ ≤ L * ‖x - x'‖ ^ 2

/-- Definitional `↔` characterization of `DiagonalOneSidedLipschitz`. -/
@[simp]
theorem diagonalOneSidedLipschitz_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    DiagonalOneSidedLipschitz f ↔
      ∃ L : ℝ, 0 < L ∧ ∀ x x', ⟪x - x', f x x - f x' x'⟫_ℝ ≤ L * ‖x - x'‖ ^ 2 := Iff.rfl

/-- Componentwise Khasminskii-type growth relation for explicit matrices `(a, b)`
with nonnegative off-diagonal `a i j` (`i ≠ j`) and nonnegative `b i j`. -/
def ComponentwiseKhasminskiiMatrix {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (a b : Fin d → Fin d → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ a i j) ∧ (∀ i j, 0 ≤ b i j) ∧
    ∀ x y (i : Fin d),
      2 * x.ofLp i * (f x y).ofLp i + ∑ l : Fin m, ((g x y l).ofLp i) ^ 2 ≤
        ∑ j : Fin d, a i j * (x.ofLp j) ^ 2 + ∑ j : Fin d, b i j * (y.ofLp j) ^ 2

/-- Definitional `↔` characterization of `ComponentwiseKhasminskiiMatrix`. -/
@[simp]
theorem componentwiseKhasminskiiMatrix_iff {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ} :
    ComponentwiseKhasminskiiMatrix f g a b ↔
      (∀ i j, i ≠ j → 0 ≤ a i j) ∧ (∀ i j, 0 ≤ b i j) ∧
        ∀ x y (i : Fin d),
          2 * x.ofLp i * (f x y).ofLp i + ∑ l : Fin m, ((g x y l).ofLp i) ^ 2 ≤
            ∑ j : Fin d, a i j * (x.ofLp j) ^ 2 + ∑ j : Fin d, b i j * (y.ofLp j) ^ 2 :=
  Iff.rfl

/-- **Assumption 2.2**: existence of componentwise Khasminskii matrices `(a, b)`. -/
def Assumption22 {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∃ a b : Fin d → Fin d → ℝ, ComponentwiseKhasminskiiMatrix f g a b

/-- Definitional `↔` characterization of `Assumption22`. -/
@[simp]
theorem assumption22_iff {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)} :
    Assumption22 f g ↔ ∃ a b : Fin d → Fin d → ℝ, ComponentwiseKhasminskiiMatrix f g a b :=
  Iff.rfl

/-- Matrix stability condition: existence of positive weights `p_j > 0`
satisfying `∑ j, (a_{ij} + b_{ij}) p_j < 0` for all `i`. -/
def ConditionChangshu {d : ℕ} (a b : Fin d → Fin d → ℝ) (p : Fin d → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧ ∀ i, ∑ j : Fin d, (a i j + b i j) * p j < 0

/-- Definitional `↔` characterization of `ConditionChangshu`. -/
@[simp]
theorem conditionChangshu_iff {d : ℕ} {a b : Fin d → Fin d → ℝ} {p : Fin d → ℝ} :
    ConditionChangshu a b p ↔ (∀ j, 0 < p j) ∧ ∀ i, ∑ j : Fin d, (a i j + b i j) * p j < 0 :=
  Iff.rfl

/-- Strengthened matrix stability condition for the `θ`-EM method with
`0 < ε < min_i |a_{ii}| / (d * max_i |a_{ii}|)`. -/
def ConditionChangshu3 {d : ℕ} [NeZero d] (a b : Fin d → Fin d → ℝ) (ε : ℝ)
    (p : Fin d → ℝ) : Prop :=
  (∀ i, a i i ≠ 0) ∧
    0 < ε ∧
    ε < (Finset.univ.inf' Finset.univ_nonempty fun i ↦ |a i i|) /
      ((d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i i|) ∧
    (∀ j, 0 < p j) ∧
    ∀ i, ε * a i i * p i + ∑ j ∈ Finset.univ.erase i, a i j * p j +
      ∑ j : Fin d, b i j * p j < 0

/-- Definitional `↔` characterization of `ConditionChangshu3`. -/
@[simp]
theorem conditionChangshu3_iff {d : ℕ} [NeZero d] {a b : Fin d → Fin d → ℝ} {ε : ℝ}
    {p : Fin d → ℝ} :
    ConditionChangshu3 a b ε p ↔
      (∀ i, a i i ≠ 0) ∧
        0 < ε ∧
        ε < (Finset.univ.inf' Finset.univ_nonempty fun i ↦ |a i i|) /
          ((d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i i|) ∧
        (∀ j, 0 < p j) ∧
        ∀ i, ε * a i i * p i + ∑ j ∈ Finset.univ.erase i, a i j * p j +
          ∑ j : Fin d, b i j * p j < 0 :=
  Iff.rfl

/-- Linear growth condition for the drift `f`. -/
def LinearGrowthDrift {d : ℕ} (K : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  0 < K ∧ ∀ x y, ‖f x y‖ ≤ K * (‖x‖ + ‖y‖)

/-- Definitional `↔` characterization of `LinearGrowthDrift`. -/
@[simp]
theorem linearGrowthDrift_iff {d : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    LinearGrowthDrift K f ↔ 0 < K ∧ ∀ x y, ‖f x y‖ ≤ K * (‖x‖ + ‖y‖) := Iff.rfl

/-- Non-explosion linear growth inequality for `(f, g)`. -/
def KhasminskiiLinearGrowth {d m : ℕ} (K : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  0 < K ∧ ∀ x y, 2 * ⟪x, f x y⟫_ℝ + ∑ l : Fin m, ‖g x y l‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)

/-- Definitional `↔` characterization of `KhasminskiiLinearGrowth`. -/
@[simp]
theorem khasminskiiLinearGrowth_iff {d m : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)} :
    KhasminskiiLinearGrowth K f g ↔
      0 < K ∧ ∀ x y,
        2 * ⟪x, f x y⟫_ℝ + ∑ l : Fin m, ‖g x y l‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  Iff.rfl

/-- Classical norm-level Khasminskii condition: `2⟨x, f(x, y)⟩ + ‖g(x, y)‖² ≤
-C₁|x|² + C₂|y|²` with `C₁ > C₂ > 0`. -/
def KhasminskiiStabilityCond {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₂ ∧ C₂ < C₁ ∧
    ∀ x y, 2 * ⟪x, f x y⟫_ℝ + ∑ l : Fin m, ‖g x y l‖ ^ 2 ≤ -C₁ * ‖x‖ ^ 2 + C₂ * ‖y‖ ^ 2

/-- Definitional `↔` characterization of `KhasminskiiStabilityCond`. -/
@[simp]
theorem khasminskiiStabilityCond_iff {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)} :
    KhasminskiiStabilityCond f g ↔
      ∃ C₁ C₂ : ℝ, 0 < C₂ ∧ C₂ < C₁ ∧
        ∀ x y, 2 * ⟪x, f x y⟫_ℝ + ∑ l : Fin m, ‖g x y l‖ ^ 2 ≤ -C₁ * ‖x‖ ^ 2 + C₂ * ‖y‖ ^ 2 :=
  Iff.rfl

end Assumptions

/-! ### 3. `θ`-EM and MTEM Numerical Schemes -/

section Schemes

/-- Nonnegative grid time `k * Δ` for step index `k : ℕ`. -/
def gridTime (Δ : ℝ) (k : ℕ) : ℝ≥0 :=
  ((k : ℝ) * Δ).toNNReal

/-- Definitional unfolding of `gridTime`. -/
theorem gridTime_def (Δ : ℝ) : gridTime Δ = fun k : ℕ ↦ ((k : ℝ) * Δ).toNNReal := by rfl

/-- Pointwise evaluation of `gridTime`. -/
@[simp]
theorem gridTime_apply (Δ : ℝ) (k : ℕ) : gridTime Δ k = ((k : ℝ) * Δ).toNNReal := by rfl

/-- Real coercion of `gridTime Δ k` when `0 ≤ Δ`. -/
theorem coe_gridTime {Δ : ℝ} (hΔ : 0 ≤ Δ) (k : ℕ) :
    (gridTime Δ k : ℝ) = (k : ℝ) * Δ :=
  Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg k) hΔ)

/-- Monotonicity of `gridTime Δ` in `k` when `0 ≤ Δ`. -/
theorem gridTime_le_succ {Δ : ℝ} (hΔ : 0 ≤ Δ) (k : ℕ) :
    gridTime Δ k ≤ gridTime Δ (k + 1) := by
  rw [← NNReal.coe_le_coe, coe_gridTime hΔ, coe_gridTime hΔ]
  push_cast
  linarith

/-- Delayed grid index `k - ⌊τ(kΔ) / Δ⌋` for discrete numerical schemes. -/
def delayGridIdx (τf : ℝ≥0 → ℝ) (Δ : ℝ) (k : ℤ) : ℤ :=
  k - Int.floor (τf (gridTime Δ k.toNat) / Δ)

/-- Definitional unfolding of `delayGridIdx`. -/
theorem delayGridIdx_def (τf : ℝ≥0 → ℝ) (Δ : ℝ) :
    delayGridIdx τf Δ = fun k : ℤ ↦ k - Int.floor (τf (gridTime Δ k.toNat) / Δ) := by rfl

/-- Pointwise evaluation of `delayGridIdx`. -/
@[simp]
theorem delayGridIdx_apply (τf : ℝ≥0 → ℝ) (Δ : ℝ) (k : ℤ) :
    delayGridIdx τf Δ k = k - Int.floor (τf (gridTime Δ k.toNat) / Δ) := by rfl

/-- Bounds `-(mBar : ℤ) ≤ delayGridIdx τf Δ (k : ℤ) ≤ (k : ℤ)` when `0 ≤ τf t ≤ mBar * Δ`. -/
theorem delayGridIdx_bounds {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {Δ : ℝ} (hΔ : 0 < Δ) {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ) (k : ℕ) :
    -(mBar : ℤ) ≤ delayGridIdx τf Δ k ∧ delayGridIdx τf Δ k ≤ k := by
  rw [delayGridIdx_apply, Int.toNat_natCast]
  have ht := hτf.2 (gridTime Δ k)
  have hdiv_nonneg : 0 ≤ τf (gridTime Δ k) / Δ := div_nonneg ht.1 hΔ.le
  have hdiv_le : τf (gridTime Δ k) / Δ ≤ (mBar : ℝ) := by
    rw [div_le_iff₀ hΔ, ← hτ_eq]; exact ht.2
  have hfl_nonneg : (0 : ℤ) ≤ Int.floor (τf (gridTime Δ k) / Δ) :=
    Int.floor_nonneg.mpr hdiv_nonneg
  have hfl_le : Int.floor (τf (gridTime Δ k) / Δ) ≤ (mBar : ℤ) := by
    rw [← Int.lt_add_one_iff, ← Int.cast_lt (R := ℝ)]
    push_cast
    exact (Int.floor_le (τf (gridTime Δ k) / Δ)).trans_lt (by linarith)
  omega

/-- Relational specification of a `θ`-Euler–Maruyama process: initial history on
`-mBar ≤ k ≤ 0`, `ℱ (gridTime Δ k)`-measurability for `k ≥ 0`, and implicit one-step update. -/
def IsThetaEulerScheme {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin m → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (τf : ℝ≥0 → ℝ)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (θ Δ : ℝ) (mBar : ℕ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : ℕ, StronglyMeasurable[ℱ (gridTime Δ k)] (X (k : ℤ))) ∧
    (∀ k : ℤ, -(mBar : ℤ) ≤ k → k ≤ 0 →
      ∀ ω, X k ω = ξ ω (clampDelayTime τ ((k : ℝ) * Δ))) ∧
    (∀ (k : ℕ) (ω : Ω),
      X ((k : ℤ) + 1) ω =
        X (k : ℤ) ω +
          Δ • ((1 - θ) • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) +
            θ • f (X ((k : ℤ) + 1) ω) (X (delayGridIdx τf Δ ((k : ℤ) + 1)) ω)) +
          ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
            g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) l)

/-- Definitional `↔` characterization of `IsThetaEulerScheme`. -/
@[simp]
theorem isThetaEulerScheme_iff {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {θ Δ : ℝ} {mBar : ℕ} {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X ↔
      (∀ k : ℕ, StronglyMeasurable[ℱ (gridTime Δ k)] (X (k : ℤ))) ∧
        (∀ k : ℤ, -(mBar : ℤ) ≤ k → k ≤ 0 →
          ∀ ω, X k ω = ξ ω (clampDelayTime τ ((k : ℝ) * Δ))) ∧
        (∀ (k : ℕ) (ω : Ω),
          X ((k : ℤ) + 1) ω =
            X (k : ℤ) ω +
              Δ • ((1 - θ) • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) +
                θ • f (X ((k : ℤ) + 1) ω) (X (delayGridIdx τf Δ ((k : ℤ) + 1)) ω)) +
              ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
                g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) l) :=
  Iff.rfl

/-- Modified truncated coefficient `φ_Δ` (`main.tex:150-156`) for `f` and each column of `g`. -/
def modifiedTruncatedFun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hΔ : ℝ) (φ : E → E → F) (x y : E) : F :=
  if max ‖x‖ ‖y‖ ≤ hΔ then φ x y
  else (max ‖x‖ ‖y‖ / hΔ) • φ ((hΔ / max ‖x‖ ‖y‖) • x) ((hΔ / max ‖x‖ ‖y‖) • y)

/-- Definitional unfolding of `modifiedTruncatedFun`. -/
theorem modifiedTruncatedFun_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hΔ : ℝ) (φ : E → E → F) :
    modifiedTruncatedFun hΔ φ = fun x y ↦
      if max ‖x‖ ‖y‖ ≤ hΔ then φ x y
      else (max ‖x‖ ‖y‖ / hΔ) • φ ((hΔ / max ‖x‖ ‖y‖) • x) ((hΔ / max ‖x‖ ‖y‖) • y) := by rfl

/-- Evaluation of `modifiedTruncatedFun` inside the ball `max ‖x‖ ‖y‖ ≤ hΔ`. -/
@[simp]
theorem modifiedTruncatedFun_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {hΔ : ℝ} {φ : E → E → F} {x y : E}
    (h : max ‖x‖ ‖y‖ ≤ hΔ) :
    modifiedTruncatedFun hΔ φ x y = φ x y := by
  rw [modifiedTruncatedFun_def]; exact ite_eq_left h

/-- Evaluation of `modifiedTruncatedFun` outside the ball `hΔ < max ‖x‖ ‖y‖`. -/
@[simp]
theorem modifiedTruncatedFun_of_gt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {hΔ : ℝ} {φ : E → E → F} {x y : E}
    (h : hΔ < max ‖x‖ ‖y‖) :
    modifiedTruncatedFun hΔ φ x y =
      (max ‖x‖ ‖y‖ / hΔ) • φ ((hΔ / max ‖x‖ ‖y‖) • x) ((hΔ / max ‖x‖ ‖y‖) • y) := by
  rw [modifiedTruncatedFun_def]; exact ite_eq_right (not_le_of_gt h)

/-- Truncation rate predicate for `h : ℝ → ℝ` on `(0, Δ*]`: strictly positive, strictly
decreasing on `(0, Δ*]`, diverging to `∞` as `Δ → 0⁺`, with `L_{h(Δ)}^2 * Δ → 0`. -/
def IsMTEMTruncationRate (Δstar : ℝ) (L_loc : ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  0 < Δstar ∧
    (∀ Δ ∈ Set.Ioc 0 Δstar, 0 < h Δ) ∧
    StrictAntiOn h (Set.Ioc 0 Δstar) ∧
    Tendsto h (𝓝[>] 0) atTop ∧
    Tendsto (fun Δ ↦ (L_loc (h Δ)) ^ 2 * Δ) (𝓝[>] 0) (𝓝 0)

/-- Definitional `↔` characterization of `IsMTEMTruncationRate`. -/
@[simp]
theorem isMTEMTruncationRate_iff {Δstar : ℝ} {L_loc h : ℝ → ℝ} :
    IsMTEMTruncationRate Δstar L_loc h ↔
      0 < Δstar ∧
        (∀ Δ ∈ Set.Ioc 0 Δstar, 0 < h Δ) ∧
        StrictAntiOn h (Set.Ioc 0 Δstar) ∧
        Tendsto h (𝓝[>] 0) atTop ∧
        Tendsto (fun Δ ↦ (L_loc (h Δ)) ^ 2 * Δ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

private def mtemNat {d m : ℕ} {Ω : Type*} (B : Fin m → ℝ≥0 → Ω → ℝ)
    (τ : ℝ≥0) (τf : ℝ≥0 → ℝ)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (hΔ Δ : ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun ω ↦ ξ ω (clampDelayTime τ 0)
  | k + 1 => fun ω ↦
      let j := delayGridIdx τf Δ (k : ℤ)
      let xk := mtemNat B τ τf ξ f g hΔ Δ k ω
      let xj :=
        if j ≤ 0 then ξ ω (clampDelayTime τ ((j : ℝ) * Δ))
        else if _hjk : j.toNat < k + 1 then mtemNat B τ τf ξ f g hΔ Δ j.toNat ω
        else xk
      xk + Δ • modifiedTruncatedFun hΔ f xk xj +
        ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
          modifiedTruncatedFun hΔ (fun x y ↦ g x y l) xk xj
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · assumption

/-- Explicit modified truncated Euler–Maruyama (MTEM) scheme. -/
def mtemScheme {d m : ℕ} {Ω : Type*} (B : Fin m → ℝ≥0 → Ω → ℝ)
    (τ : ℝ≥0) (τf : ℝ≥0 → ℝ)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (hΔ Δ : ℝ) (k : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  if k ≤ 0 then ξ ω (clampDelayTime τ ((k : ℝ) * Δ))
  else mtemNat B τ τf ξ f g hΔ Δ k.toNat ω

/-- Values of `mtemScheme` for nonpositive grid indices `k ≤ 0`. -/
@[simp]
theorem mtemScheme_nonpos {d m : ℕ} {Ω : Type*} {B : Fin m → ℝ≥0 → Ω → ℝ}
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {hΔ Δ : ℝ} {k : ℤ} (hk : k ≤ 0) (ω : Ω) :
    mtemScheme B τ τf ξ f g hΔ Δ k ω = ξ ω (clampDelayTime τ ((k : ℝ) * Δ)) := by
  change (if k ≤ 0 then _ else _) = _
  exact ite_eq_left hk

/-- Recursive step identity for `mtemScheme` when `0 ≤ τf (gridTime Δ k)` and `0 < Δ`. -/
theorem mtemScheme_succ {d m : ℕ} {Ω : Type*} {B : Fin m → ℝ≥0 → Ω → ℝ}
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : ∀ t, 0 ≤ τf t)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {hΔ Δ : ℝ} (hΔ_pos : 0 < Δ) (k : ℕ) (ω : Ω) :
    mtemScheme B τ τf ξ f g hΔ Δ ((k : ℤ) + 1) ω =
      mtemScheme B τ τf ξ f g hΔ Δ (k : ℤ) ω +
        Δ • modifiedTruncatedFun hΔ f (mtemScheme B τ τf ξ f g hΔ Δ (k : ℤ) ω)
          (mtemScheme B τ τf ξ f g hΔ Δ (delayGridIdx τf Δ (k : ℤ)) ω) +
        ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
          modifiedTruncatedFun hΔ (fun x y ↦ g x y l)
            (mtemScheme B τ τf ξ f g hΔ Δ (k : ℤ) ω)
            (mtemScheme B τ τf ξ f g hΔ Δ (delayGridIdx τf Δ (k : ℤ)) ω) := by
  have hpos : ¬ ((k : ℤ) + 1 ≤ 0) := by omega
  have hnat_succ : ((k : ℤ) + 1).toNat = k + 1 := by omega
  have hxk : mtemScheme B τ τf ξ f g hΔ Δ (k : ℤ) ω = mtemNat B τ τf ξ f g hΔ Δ k ω := by
    cases k with
    | zero => simp [mtemScheme, mtemNat]
    | succ k' =>
      have hk_pos : ¬ (((k' + 1 : ℕ) : ℤ) ≤ 0) := by omega
      change (if ((k' + 1 : ℕ) : ℤ) ≤ 0 then _ else _) = _
      rw [ite_eq_right hk_pos]; rfl
  have hfl : (0 : ℤ) ≤ Int.floor (τf (gridTime Δ k) / Δ) :=
    Int.floor_nonneg.mpr (div_nonneg (hτf _) hΔ_pos.le)
  have hj_le : delayGridIdx τf Δ (k : ℤ) ≤ (k : ℤ) := by
    rw [delayGridIdx_apply, Int.toNat_natCast]; omega
  have hxj : mtemScheme B τ τf ξ f g hΔ Δ (delayGridIdx τf Δ (k : ℤ)) ω =
      if delayGridIdx τf Δ (k : ℤ) ≤ 0 then
        ξ ω (clampDelayTime τ ((delayGridIdx τf Δ (k : ℤ) : ℝ) * Δ))
      else mtemNat B τ τf ξ f g hΔ Δ (delayGridIdx τf Δ (k : ℤ)).toNat ω := by
    rfl
  change (if (k : ℤ) + 1 ≤ 0 then _ else mtemNat B τ τf ξ f g hΔ Δ ((k : ℤ) + 1).toNat ω) = _
  rw [ite_eq_right hpos, hnat_succ, mtemNat]
  dsimp only
  have hjk : ∀ h : ¬ delayGridIdx τf Δ (k : ℤ) ≤ 0,
      (delayGridIdx τf Δ (k : ℤ)).toNat < k + 1 := fun h ↦ by omega
  rw [← hxk, hxj]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (hjk h1) h2

end Schemes

/-! ### 4. Stability Predicates -/

section Stability

/-- Mean square exponential stability for a continuous-time process `X : ℝ≥0 → Ω → ℝ^d` with
decay rate `β > 0`. -/
def IsContinuousMSES {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < β ∧ (∀ t : ℝ≥0, Integrable (fun ω ↦ ‖X t ω‖ ^ 2) P) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ C * Real.exp (-β * (t : ℝ))

/-- Definitional `↔` characterization of `IsContinuousMSES`. -/
@[simp]
theorem isContinuousMSES_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsContinuousMSES P β X ↔
      0 < β ∧ (∀ t : ℝ≥0, Integrable (fun ω ↦ ‖X t ω‖ ^ 2) P) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ t : ℝ≥0, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ C * Real.exp (-β * (t : ℝ)) :=
  Iff.rfl

/-- Mean square exponential stability for a discrete-time scheme `X : ℤ → Ω → ℝ^d` with
stepsize `Δ > 0` and decay rate `β > 0`. -/
def IsDiscreteMSES {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Δ β : ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < β ∧ (∀ k : ℕ, Integrable (fun ω ↦ ‖X (k : ℤ) ω‖ ^ 2) P) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, ∫ ω, ‖X (k : ℤ) ω‖ ^ 2 ∂P ≤ C * Real.exp (-β * (k : ℝ) * Δ)

/-- Definitional `↔` characterization of `IsDiscreteMSES`. -/
@[simp]
theorem isDiscreteMSES_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ β : ℝ} {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsDiscreteMSES P Δ β X ↔
      0 < β ∧ (∀ k : ℕ, Integrable (fun ω ↦ ‖X (k : ℤ) ω‖ ^ 2) P) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ k : ℕ, ∫ ω, ‖X (k : ℤ) ω‖ ^ 2 ∂P ≤ C * Real.exp (-β * (k : ℝ) * Δ) :=
  Iff.rfl

/-- `EReal`-valued normalized logarithmic magnitude `(log |x|) / (n * Δ)` guarding `log 0 = ⊥`
against Mathlib's `Real.log 0 = 0` totalization. -/
def erealLogAbsDiv (x : ℝ) (n : ℕ) (Δ : ℝ) : EReal :=
  if x = 0 then ⊥ else ((Real.log |x| / ((n : ℝ) * Δ) : ℝ) : EReal)

/-- Definitional unfolding of `erealLogAbsDiv`. -/
theorem erealLogAbsDiv_def (x : ℝ) (n : ℕ) (Δ : ℝ) :
    erealLogAbsDiv x n Δ =
      if x = 0 then ⊥ else ((Real.log |x| / ((n : ℝ) * Δ) : ℝ) : EReal) := by rfl

/-- Evaluation of `erealLogAbsDiv` at `x = 0`. -/
@[simp]
theorem erealLogAbsDiv_zero (n : ℕ) (Δ : ℝ) : erealLogAbsDiv 0 n Δ = ⊥ := by
  rw [erealLogAbsDiv_def]; exact ite_eq_left rfl

/-- Evaluation of `erealLogAbsDiv` when `x ≠ 0`. -/
@[simp]
theorem erealLogAbsDiv_of_ne_zero {x : ℝ} (hx : x ≠ 0) (n : ℕ) (Δ : ℝ) :
    erealLogAbsDiv x n Δ = ((Real.log |x| / ((n : ℝ) * Δ) : ℝ) : EReal) := by
  rw [erealLogAbsDiv_def]; exact ite_eq_right hx

/-- Almost sure exponential stability for a discrete-time scheme `X : ℤ → Ω → ℝ^d` with stepsize
`Δ` and rate `β / 2`, combining pathwise exponential decay at every sub-critical rate `γ < β / 2`
with the coordinatewise `EReal` limsup bound `limsup_{n → ∞} log |X_n^i| / (nΔ) ≤ -β / 2`. -/
def IsDiscreteASES {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Δ β : ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < β ∧
    (∀ γ : ℝ, γ < β / 2 →
      ∀ᵐ ω ∂P, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖X (k : ℤ) ω‖ ≤ C * Real.exp (-γ * (k : ℝ) * Δ)) ∧
    (∀ i : Fin d, ∀ᵐ ω ∂P,
      Filter.limsup (fun k : ℕ ↦ erealLogAbsDiv ((X (k : ℤ) ω).ofLp i) k Δ) Filter.atTop ≤
        ((-β / 2 : ℝ) : EReal))

/-- Definitional `↔` characterization of `IsDiscreteASES`. -/
@[simp]
theorem isDiscreteASES_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ β : ℝ} {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsDiscreteASES P Δ β X ↔
      0 < β ∧
        (∀ γ : ℝ, γ < β / 2 →
          ∀ᵐ ω ∂P, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖X (k : ℤ) ω‖ ≤ C * Real.exp (-γ * (k : ℝ) * Δ)) ∧
        (∀ i : Fin d, ∀ᵐ ω ∂P,
          Filter.limsup (fun k : ℕ ↦ erealLogAbsDiv ((X (k : ℤ) ω).ofLp i) k Δ) Filter.atTop ≤
            ((-β / 2 : ℝ) : EReal)) :=
  Iff.rfl

end Stability

end Papers.arxiv_2306_12116

end
end
