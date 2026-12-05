module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangfeng Wang, Hongteng Xu, Moyi Yang,
   "Decentralized Entropic Optimal Transport for Distributed Distribution Comparison",
   arXiv:2301.12065, https://arxiv.org/abs/2301.12065. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Duality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Decentralized Entropic Optimal Transport

Core mathematical definitions and basic API for Wang, Xu, and Yang,
*"Decentralized Entropic Optimal Transport for Distributed Distribution Comparison"*
(`arXiv:2301.12065`), Section 3 (`main.tex:701-993`).

## Main definitions

* `Papers.arxiv_2301_12065.IsSimplex`, `IsPosSimplex`, `storageProtocol`, `IsCommProtocol`,
  `commRowSum`, `commColSum`, `protocolMismatch`: storage protocols `p ⊗ q`, communication
  protocols `E`, and their `ℓ¹` mismatch `σ`.
* `literalDualValue`, `mixtureMeasure`, `commDualObj`, `commLiteralDualObj`, `surrogateEOTCont`,
  `surrogateLiteralEOTCont`, `IsBoundedMeasurable`, `surrogateEOT`, `surrogateLiteralEOT`:
  continuous/measure-theoretic decentralized EOT dual objectives built on
  `TauCeti.entropicDualValue` (eqs. `eq:dual-eot`, `eq:f-varepsilon`, `eq:dual-eot2`).
* `SrcIdx`, `TgtIdx`, `localSampleObj`, `sampleDualObj`, `sampleDualObjNorm`, `localGradU`,
  `localGradV`, `sampleGradU`, `sampleGradV`, `optSampleDualObj`: sample-based decentralized EOT
  dual objective `F_ε(u, v; K, E)` and its block gradients (eqs. `eq:sample-eot`, `eq:grads_f`).
* `gipKernel`, `gipKernelMatrix`, `binaryFeature`, `approxAngle`, `approxKernel`,
  `approxKernelMatrix`, `euclideanGibbsG`: generalized inner product (GIP) kernels and the
  privacy-preserving random-hyperplane binary approximation of Algorithm 1 (`Algo-Kernel`,
  eqs. `eq:GIP`, `eq:Amat`, `eq:Kmat`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2301_12065

/-! ### Storage and communication protocols -/

/-- A vector `p : ι → ℝ` lies in the probability simplex `Δ^{|ι|-1}` (`main.tex:712`). -/
structure IsSimplex {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop where
  /-- Every coordinate is nonnegative. -/
  nonneg : ∀ i, 0 ≤ p i
  /-- Coordinates sum to `1`. -/
  sum_eq_one : ∑ i, p i = 1

/-- A vector `p : ι → ℝ` lies in the open probability simplex (every agent has positive weight). -/
structure IsPosSimplex {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop where
  /-- Every coordinate is strictly positive. -/
  pos : ∀ i, 0 < p i
  /-- Coordinates sum to `1`. -/
  sum_eq_one : ∑ i, p i = 1

/-- Every positive simplex vector is a simplex vector. -/
theorem IsPosSimplex.isSimplex {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsPosSimplex p) :
    IsSimplex p :=
  ⟨fun i ↦ (hp.pos i).le, hp.sum_eq_one⟩

/-- The product storage protocol `(p ⊗ q)_{ij} = p_i q_j` (`main.tex:720`). -/
def storageProtocol {I J : Type*} (p : I → ℝ) (q : J → ℝ) (i : I) (j : J) : ℝ :=
  p i * q j

/-- Evaluation of the product storage protocol. -/
theorem storageProtocol_apply {I J : Type*} (p : I → ℝ) (q : J → ℝ) (i : I) (j : J) :
    storageProtocol p q i j = p i * q j :=
  (rfl)

/-- A matrix `E : I → J → ℝ` is a valid communication protocol (`main.tex:747`):
entrywise nonnegative with total sum `1`. -/
structure IsCommProtocol {I J : Type*} [Fintype I] [Fintype J] (E : I → J → ℝ) : Prop where
  /-- Every entry is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ E i j
  /-- Total mass equals `1`. -/
  sum_eq_one : ∑ i, ∑ j, E i j = 1

/-- The `i`-th row marginal `∑ j, E i j` of a communication protocol `E`. -/
def commRowSum {I J : Type*} [Fintype J] (E : I → J → ℝ) (i : I) : ℝ :=
  ∑ j, E i j

/-- Evaluation of the row marginal of `E`. -/
theorem commRowSum_eq {I J : Type*} [Fintype J] (E : I → J → ℝ) (i : I) :
    commRowSum E i = ∑ j, E i j :=
  (rfl)

/-- The `j`-th column marginal `∑ i, E i j` of a communication protocol `E`. -/
def commColSum {I J : Type*} [Fintype I] (E : I → J → ℝ) (j : J) : ℝ :=
  ∑ i, E i j

/-- Evaluation of the column marginal of `E`. -/
theorem commColSum_eq {I J : Type*} [Fintype I] (E : I → J → ℝ) (j : J) :
    commColSum E j = ∑ i, E i j :=
  (rfl)

/-- The product storage protocol `p ⊗ q` of two simplex vectors is a communication protocol. -/
theorem IsSimplex.isCommProtocol_storage {I J : Type*} [Fintype I] [Fintype J]
    {p : I → ℝ} {q : J → ℝ} (hp : IsSimplex p) (hq : IsSimplex q) :
    IsCommProtocol (storageProtocol p q) := by
  refine ⟨fun i j ↦ mul_nonneg (hp.nonneg i) (hq.nonneg j), ?_⟩
  simp only [storageProtocol_apply, ← Finset.mul_sum, hq.sum_eq_one, mul_one, hp.sum_eq_one]

/-- Row sums of a communication protocol are nonnegative and sum to `1`. -/
theorem IsCommProtocol.isSimplex_rowSum {I J : Type*} [Fintype I] [Fintype J]
    {E : I → J → ℝ} (hE : IsCommProtocol E) : IsSimplex (commRowSum E) :=
  ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ hE.nonneg i j, hE.sum_eq_one⟩

/-- Column sums of a communication protocol are nonnegative and sum to `1`. -/
theorem IsCommProtocol.isSimplex_colSum {I J : Type*} [Fintype I] [Fintype J]
    {E : I → J → ℝ} (hE : IsCommProtocol E) : IsSimplex (commColSum E) := by
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ hE.nonneg i j, ?_⟩
  unfold commColSum
  rw [Finset.sum_comm]
  exact hE.sum_eq_one

/-- Row sum of `storageProtocol p q` equals `p i` when `q` is a simplex vector. -/
theorem commRowSum_storageProtocol {I J : Type*} [Fintype J] {p : I → ℝ} {q : J → ℝ}
    (hq : IsSimplex q) (i : I) : commRowSum (storageProtocol p q) i = p i := by
  simp only [commRowSum, storageProtocol_apply, ← Finset.mul_sum, hq.sum_eq_one, mul_one]

/-- Column sum of `storageProtocol p q` equals `q j` when `p` is a simplex vector. -/
theorem commColSum_storageProtocol {I J : Type*} [Fintype I] {p : I → ℝ} {q : J → ℝ}
    (hp : IsSimplex p) (j : J) : commColSum (storageProtocol p q) j = q j := by
  simp only [commColSum, storageProtocol_apply, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- The `ℓ¹` mismatch `∑_{i,j} |e_{ij} - p_i q_j|` between communication protocol `E` and
storage protocol `p ⊗ q` (`main.tex:763`). -/
def protocolMismatch {I J : Type*} [Fintype I] [Fintype J]
    (E : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) : ℝ :=
  ∑ i, ∑ j, |E i j - p i * q j|

/-- Formula for `protocolMismatch`. -/
theorem protocolMismatch_eq {I J : Type*} [Fintype I] [Fintype J]
    (E : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) :
    protocolMismatch E p q = ∑ i, ∑ j, |E i j - p i * q j| :=
  (rfl)

/-- The protocol mismatch is nonnegative. -/
theorem protocolMismatch_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (E : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) : 0 ≤ protocolMismatch E p q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The protocol mismatch vanishes when `E = p ⊗ q`. -/
@[simp]
theorem protocolMismatch_storage {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) : protocolMismatch (storageProtocol p q) p q = 0 := by
  simp [protocolMismatch, storageProtocol]

/-! ### Measure-theoretic decentralized EOT dual objectives -/

/-- A finite mixture measure `∑ i, p_i • μ_i` (`main.tex:716`). -/
def mixtureMeasure {I X : Type*} [Fintype I] [MeasurableSpace X]
    (p : I → ℝ) (μ : I → Measure X) : Measure X :=
  ∑ i, ENNReal.ofReal (p i) • μ i

/-- Formula for `mixtureMeasure`. -/
theorem mixtureMeasure_eq {I X : Type*} [Fintype I] [MeasurableSpace X]
    (p : I → ℝ) (μ : I → Measure X) :
    mixtureMeasure p μ = ∑ i, ENNReal.ofReal (p i) • μ i :=
  (rfl)

/-- Evaluating a finite sum of measures on a set equals the sum of the evaluations. -/
private theorem measure_finset_sum_apply {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (ν : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The mixture of probability measures with simplex weights is a probability measure. -/
theorem isProbabilityMeasure_mixtureMeasure {I X : Type*} [Fintype I] [MeasurableSpace X]
    {p : I → ℝ} (hp : IsSimplex p) (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (mixtureMeasure p μ) := by
  constructor
  rw [mixtureMeasure_eq, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp.nonneg i), hp.sum_eq_one, ENNReal.ofReal_one]

/-- The paper's literal Fenchel dual objective for EOT (`main.tex:728`, `eq:dual-eot`),
`∫ u dμ + ∫ v dν - ε ∫ exp((u(x) + v(y) - c(x,y))/ε) d(μ ⊗ ν)`,
which shifts `TauCeti.entropicDualValue` by `-ε` on probability measures. -/
def literalDualValue {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (μ : Measure X) (ν : Measure Y)
    (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  TauCeti.entropicDualValue c ε μ ν u v - (ε : ℝ)

/-- Shift relation between `literalDualValue` and `TauCeti.entropicDualValue`. -/
theorem literalDualValue_eq_sub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (μ : Measure X) (ν : Measure Y)
    (u : X → ℝ) (v : Y → ℝ) :
    literalDualValue c ε μ ν u v = TauCeti.entropicDualValue c ε μ ν u v - (ε : ℝ) :=
  (rfl)

/-- For probability measures and integrable Gibbs factor, `literalDualValue` equals
`∫ u dμ + ∫ v dν - ε ∫ exp((u + v - c) / ε) d(μ ⊗ ν)` (literally `eq:dual-eot`, `main.tex:728`). -/
theorem literalDualValue_eq_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {u : X → ℝ} {v : Y → ℝ}
    (hexp : Integrable (TauCeti.entropicGibbsFactor c ε u v) (μ.prod ν)) :
    literalDualValue c ε μ ν u v =
      (∫ x, u x ∂μ) + (∫ y, v y ∂ν) -
        (ε : ℝ) * ∫ z, TauCeti.entropicGibbsFactor c ε u v z ∂μ.prod ν := by
  rw [literalDualValue, TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def,
    integral_sub hexp (integrable_const (1 : ℝ)), integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Normalized (`TauCeti`) communication-weighted dual objective
`∑_{i,j} E_{ij} · entropicDualValue c ε (μ_i) (γ_j) u v` (`main.tex:756`). -/
def commDualObj {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  ∑ i, ∑ j, E i j * TauCeti.entropicDualValue c ε (μ i) (γ j) u v

/-- Formula for `commDualObj`. -/
theorem commDualObj_eq_sum {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) (u : X → ℝ) (v : Y → ℝ) :
    commDualObj c ε E μ γ u v =
      ∑ i, ∑ j, E i j * TauCeti.entropicDualValue c ε (μ i) (γ j) u v :=
  (rfl)

/-- Literal (`eq:dual-eot2`, `main.tex:756`) communication-weighted dual objective
`∑_{i,j} E_{ij} · literalDualValue c ε (μ_i) (γ_j) u v`. -/
def commLiteralDualObj {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  ∑ i, ∑ j, E i j * literalDualValue c ε (μ i) (γ j) u v

/-- Formula for `commLiteralDualObj`. -/
theorem commLiteralDualObj_eq_sum {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) (u : X → ℝ) (v : Y → ℝ) :
    commLiteralDualObj c ε E μ γ u v =
      ∑ i, ∑ j, E i j * literalDualValue c ε (μ i) (γ j) u v :=
  (rfl)

/-- On any communication protocol `E`, `commLiteralDualObj` equals `commDualObj - ε`. -/
theorem commLiteralDualObj_eq_commDualObj_sub {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y] {c : X × Y → ℝ≥0∞} {ε : ℝ≥0}
    {E : I → J → ℝ} (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y) (u : X → ℝ) (v : Y → ℝ) :
    commLiteralDualObj c ε E μ γ u v = commDualObj c ε E μ γ u v - (ε : ℝ) := by
  simp only [commLiteralDualObj, commDualObj, literalDualValue, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hE.sum_eq_one, one_mul]

/-- The surrogate EOT objective over continuous potentials `u ∈ C(X, ℝ), v ∈ C(Y, ℝ)`
in normalized (`TauCeti`) convention (`main.tex:756`). -/
def surrogateEOTCont {I J X Y : Type*} [Fintype I] [Fintype J]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) : ℝ :=
  sSup {r : ℝ | ∃ (u : C(X, ℝ)) (v : C(Y, ℝ)), commDualObj c ε E μ γ u v = r}

/-- Formula for `surrogateEOTCont`. -/
theorem surrogateEOTCont_eq_sSup {I J X Y : Type*} [Fintype I] [Fintype J]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) :
    surrogateEOTCont c ε E μ γ =
      sSup {r : ℝ | ∃ (u : C(X, ℝ)) (v : C(Y, ℝ)), commDualObj c ε E μ γ u v = r} :=
  (rfl)

/-- The paper's literal surrogate EOT objective `W̃_ε(μ, γ)` over continuous potentials
`u ∈ C(X, ℝ), v ∈ C(Y, ℝ)` (`eq:dual-eot2`, `main.tex:756`). -/
def surrogateLiteralEOTCont {I J X Y : Type*} [Fintype I] [Fintype J]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) : ℝ :=
  sSup {r : ℝ | ∃ (u : C(X, ℝ)) (v : C(Y, ℝ)), commLiteralDualObj c ε E μ γ u v = r}

/-- Formula for `surrogateLiteralEOTCont`. -/
theorem surrogateLiteralEOTCont_eq_sSup {I J X Y : Type*} [Fintype I] [Fintype J]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) :
    surrogateLiteralEOTCont c ε E μ γ =
      sSup {r : ℝ | ∃ (u : C(X, ℝ)) (v : C(Y, ℝ)), commLiteralDualObj c ε E μ γ u v = r} :=
  (rfl)

/-- Bounded measurable potentials predicate used for general measurable spaces. -/
structure IsBoundedMeasurable {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop where
  /-- The function is measurable. -/
  measurable : Measurable f
  /-- The function is uniformly bounded. -/
  exists_bound : ∃ B : ℝ, ∀ x, |f x| ≤ B

/-- Constant functions are bounded and measurable. -/
theorem isBoundedMeasurable_const {X : Type*} [MeasurableSpace X] (a : ℝ) :
    IsBoundedMeasurable (fun _ : X ↦ a) :=
  ⟨measurable_const, |a|, fun _ ↦ le_rfl⟩

/-- Any continuous function on a compact Borel space is bounded and measurable. -/
theorem IsBoundedMeasurable.of_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : C(X, ℝ)) : IsBoundedMeasurable f := by
  refine ⟨f.continuous.measurable, ?_⟩
  by_cases hX : Nonempty X
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      f.continuous.abs.continuousOn
    exact ⟨|f x₀|, fun x ↦ hx₀ (Set.mem_univ x)⟩
  · exact ⟨0, fun x ↦ (hX ⟨x⟩).elim⟩

/-- Bounded measurable functions are integrable against any finite measure. -/
theorem IsBoundedMeasurable.integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : IsBoundedMeasurable f) : Integrable f μ := by
  rcases hf with ⟨hm, B, hB⟩
  exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)

/-- The surrogate EOT objective over bounded measurable potentials (normalized convention). -/
def surrogateEOT {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) : ℝ :=
  sSup {r : ℝ | ∃ (u : X → ℝ) (v : Y → ℝ),
    IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧ commDualObj c ε E μ γ u v = r}

/-- Formula for `surrogateEOT`. -/
theorem surrogateEOT_eq_sSup {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) :
    surrogateEOT c ε E μ γ =
      sSup {r : ℝ | ∃ (u : X → ℝ) (v : Y → ℝ),
        IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧ commDualObj c ε E μ γ u v = r} :=
  (rfl)

/-- The paper's literal surrogate EOT objective over bounded measurable potentials. -/
def surrogateLiteralEOT {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) : ℝ :=
  sSup {r : ℝ | ∃ (u : X → ℝ) (v : Y → ℝ),
    IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧ commLiteralDualObj c ε E μ γ u v = r}

/-- Formula for `surrogateLiteralEOT`. -/
theorem surrogateLiteralEOT_eq_sSup {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) :
    surrogateLiteralEOT c ε E μ γ =
      sSup {r : ℝ | ∃ (u : X → ℝ) (v : Y → ℝ),
        IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧ commLiteralDualObj c ε E μ γ u v = r} :=
  (rfl)

/-- On any communication protocol `E`, when the continuous dual objective set is bounded above,
`surrogateLiteralEOTCont` shifts `surrogateEOTCont` by `-ε`. -/
theorem surrogateLiteralEOTCont_eq_sub {I J X Y : Type*} [Fintype I] [Fintype J]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {E : I → J → ℝ} (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    (hbdd : BddAbove {r : ℝ | ∃ (u : C(X, ℝ)) (v : C(Y, ℝ)), commDualObj c ε E μ γ u v = r}) :
    surrogateLiteralEOTCont c ε E μ γ = surrogateEOTCont c ε E μ γ - (ε : ℝ) := by
  let S : Set ℝ := {r : ℝ | ∃ (u : C(X, ℝ)) (v : C(Y, ℝ)), commDualObj c ε E μ γ u v = r}
  have hne : S.Nonempty := ⟨commDualObj c ε E μ γ 0 0, 0, 0, rfl⟩
  have hset : {r : ℝ | ∃ (u : C(X, ℝ)) (v : C(Y, ℝ)), commLiteralDualObj c ε E μ γ u v = r} =
      (fun x ↦ x - (ε : ℝ)) '' S := by
    ext r
    constructor
    · rintro ⟨u, v, rfl⟩
      exact ⟨commDualObj c ε E μ γ u v, ⟨u, v, rfl⟩,
        (commLiteralDualObj_eq_commDualObj_sub hE μ γ u v).symm⟩
    · rintro ⟨_, ⟨u, v, rfl⟩, rfl⟩
      exact ⟨u, v, commLiteralDualObj_eq_commDualObj_sub hE μ γ u v⟩
  rw [surrogateLiteralEOTCont, surrogateEOTCont, hset]
  have hbdd' : BddAbove ((fun x ↦ x - (ε : ℝ)) '' S) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M - ε, by rintro _ ⟨x, hx, rfl⟩; linarith [hM hx]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_csSup hbdd hx]
  · have : sSup S ≤ sSup ((fun x ↦ x - (ε : ℝ)) '' S) + (ε : ℝ) := by
      refine csSup_le hne fun x hx ↦ ?_
      have hmem : x - (ε : ℝ) ∈ (fun x ↦ x - (ε : ℝ)) '' S := ⟨x, hx, rfl⟩
      linarith [le_csSup hbdd' hmem]
    linarith

/-- On any communication protocol `E`, when the measurable dual objective set is bounded above,
`surrogateLiteralEOT` shifts `surrogateEOT` by `-ε`. -/
theorem surrogateLiteralEOT_eq_sub {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {E : I → J → ℝ} (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    (hbdd : BddAbove {r : ℝ | ∃ (u : X → ℝ) (v : Y → ℝ),
      IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧ commDualObj c ε E μ γ u v = r}) :
    surrogateLiteralEOT c ε E μ γ = surrogateEOT c ε E μ γ - (ε : ℝ) := by
  let S : Set ℝ := {r : ℝ | ∃ (u : X → ℝ) (v : Y → ℝ),
    IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧ commDualObj c ε E μ γ u v = r}
  have hne : S.Nonempty := ⟨commDualObj c ε E μ γ 0 0, 0, 0,
    isBoundedMeasurable_const 0, isBoundedMeasurable_const 0, rfl⟩
  have hset : {r : ℝ | ∃ (u : X → ℝ) (v : Y → ℝ),
      IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧ commLiteralDualObj c ε E μ γ u v = r} =
      (fun x ↦ x - (ε : ℝ)) '' S := by
    ext r
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      exact ⟨commDualObj c ε E μ γ u v, ⟨u, v, hu, hv, rfl⟩,
        (commLiteralDualObj_eq_commDualObj_sub hE μ γ u v).symm⟩
    · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, rfl⟩
      exact ⟨u, v, hu, hv, commLiteralDualObj_eq_commDualObj_sub hE μ γ u v⟩
  rw [surrogateLiteralEOT, surrogateEOT, hset]
  have hbdd' : BddAbove ((fun x ↦ x - (ε : ℝ)) '' S) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M - ε, by rintro _ ⟨x, hx, rfl⟩; linarith [hM hx]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_csSup hbdd hx]
  · have : sSup S ≤ sSup ((fun x ↦ x - (ε : ℝ)) '' S) + (ε : ℝ) := by
      refine csSup_le hne fun x hx ↦ ?_
      have hmem : x - (ε : ℝ) ∈ (fun x ↦ x - (ε : ℝ)) '' S := ⟨x, hx, rfl⟩
      linarith [le_csSup hbdd' hmem]
    linarith

/-! ### Sample-based decentralized EOT dual problem -/

/-- Source sample index `(i, n)` where `i : Fin I` is the source agent and `n : Fin (N i)` is
the local sample index (`main.tex:709`, `main.tex:778`). -/
abbrev SrcIdx {I : ℕ} (N : Fin I → ℕ) := (i : Fin I) × Fin (N i)

/-- Target sample index `(j, m)` where `j : Fin J` is the target agent and `m : Fin (M j)` is
the local sample index (`main.tex:709`, `main.tex:778`). -/
abbrev TgtIdx {J : ℕ} (M : Fin J → ℕ) := (j : Fin J) × Fin (M j)

/-- Local sample dual objective `f_ε^{(i,j)}(K_{ij}, u^{(i)}, v^{(j)})` (`main.tex:785`). -/
def localSampleObj {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (i : Fin I) (j : Fin J) : ℝ :=
  ∑ n : Fin (N i), ∑ m : Fin (M j),
    (u ⟨i, n⟩ + v ⟨j, m⟩ - ε * Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩)

/-- Formula for `localSampleObj`. -/
theorem localSampleObj_eq_sum {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (i : Fin I) (j : Fin J) :
    localSampleObj ε K u v i j =
      ∑ n : Fin (N i), ∑ m : Fin (M j),
        (u ⟨i, n⟩ + v ⟨j, m⟩ - ε * Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩) :=
  (rfl)

/-- Sample-based decentralized EOT dual objective `F_ε(u, v; K, E)` (`eq:sample-eot`,
`main.tex:780`). -/
def sampleDualObj {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) : ℝ :=
  ∑ i : Fin I, ∑ j : Fin J,
    (E i j / ((N i : ℝ) * (M j : ℝ))) * localSampleObj ε K u v i j

/-- Formula for `sampleDualObj`. -/
theorem sampleDualObj_eq_sum {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) :
    sampleDualObj ε K E u v =
      ∑ i : Fin I, ∑ j : Fin J,
        (E i j / ((N i : ℝ) * (M j : ℝ))) * localSampleObj ε K u v i j :=
  (rfl)

/-- Normalized (`+ε`) sample-based dual objective agreeing with `commDualObj` on empirical
measures. -/
def sampleDualObjNorm {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) : ℝ :=
  sampleDualObj ε K E u v + ε

/-- Formula for `sampleDualObjNorm`. -/
theorem sampleDualObjNorm_eq {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) :
    sampleDualObjNorm ε K E u v = sampleDualObj ε K E u v + ε :=
  (rfl)

/-- Local gradient of `f_ε^{(i,j)}` with respect to `u_n^{(i)}` (`eq:grads_f`, `main.tex:793`). -/
def localGradU {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (i : Fin I) (j : Fin J) (n : Fin (N i)) : ℝ :=
  ∑ m : Fin (M j), (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩)

/-- Formula for `localGradU`. -/
theorem localGradU_eq_sum {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (i : Fin I) (j : Fin J) (n : Fin (N i)) :
    localGradU ε K u v i j n =
      ∑ m : Fin (M j), (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩) :=
  (rfl)

/-- Local gradient of `f_ε^{(i,j)}` with respect to `v_m^{(j)}` (target counterpart of
`eq:grads_f`). -/
def localGradV {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (i : Fin I) (j : Fin J) (m : Fin (M j)) : ℝ :=
  ∑ n : Fin (N i), (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩)

/-- Formula for `localGradV`. -/
theorem localGradV_eq_sum {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (i : Fin I) (j : Fin J) (m : Fin (M j)) :
    localGradV ε K u v i j m =
      ∑ n : Fin (N i), (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩) :=
  (rfl)

/-- Full gradient `∇_{u} F_ε(u, v; K, E)` at source sample `a = ⟨i, n⟩` (`eq:grads_f`,
`main.tex:790`). -/
def sampleGradU {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (a : SrcIdx N) : ℝ :=
  ∑ j : Fin J, (E a.1 j / ((N a.1 : ℝ) * (M j : ℝ))) * localGradU ε K u v a.1 j a.2

/-- Formula for `sampleGradU`. -/
theorem sampleGradU_eq_sum {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (a : SrcIdx N) :
    sampleGradU ε K E u v a =
      ∑ j : Fin J, (E a.1 j / ((N a.1 : ℝ) * (M j : ℝ))) * localGradU ε K u v a.1 j a.2 :=
  (rfl)

/-- Full gradient `∇_{v} F_ε(u, v; K, E)` at target sample `b = ⟨j, m⟩`. -/
def sampleGradV {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (b : TgtIdx M) : ℝ :=
  ∑ i : Fin I, (E i b.1 / ((N i : ℝ) * (M b.1 : ℝ))) * localGradV ε K u v i b.1 b.2

/-- Formula for `sampleGradV`. -/
theorem sampleGradV_eq_sum {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) (b : TgtIdx M) :
    sampleGradV ε K E u v b =
      ∑ i : Fin I, (E i b.1 / ((N i : ℝ) * (M b.1 : ℝ))) * localGradV ε K u v i b.1 b.2 :=
  (rfl)

/-- The optimal dual objective value `φ(K) = sup_{u, v} F_ε(u, v; K, E)` (`main.tex:1263`). -/
def optSampleDualObj {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ), sampleDualObj ε K E u v = r}

/-- Formula for `optSampleDualObj`. -/
theorem optSampleDualObj_eq_sSup {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ) :
    optSampleDualObj ε K E =
      sSup {r : ℝ | ∃ (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ), sampleDualObj ε K E u v = r} :=
  (rfl)

/-! ### GIP kernel and privacy-preserving binary kernel approximation (Algorithm 1) -/

/-- Generalized inner product (GIP) kernel `κ(x, y) = g(φ(x, y), ‖x‖, ‖y‖)` (`eq:GIP`,
`main.tex:813`), where `φ(x, y) = InnerProductGeometry.angle x y`. -/
def gipKernel {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (x y : F) : ℝ :=
  g (InnerProductGeometry.angle x y) ‖x‖ ‖y‖

/-- Evaluation formula for `gipKernel`. -/
theorem gipKernel_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (x y : F) :
    gipKernel g x y = g (InnerProductGeometry.angle x y) ‖x‖ ‖y‖ :=
  (rfl)

/-- Matrix of GIP kernel evaluations `K_{nm} = κ(x_n, y_m)` (`main.tex:876`). -/
def gipKernelMatrix {ι κ F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (x : ι → F) (y : κ → F) : Matrix ι κ ℝ :=
  Matrix.of fun n m ↦ gipKernel g (x n) (y m)

@[simp]
theorem gipKernelMatrix_apply {ι κ F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (x : ι → F) (y : κ → F) (n : ι) (m : κ) :
    gipKernelMatrix g x y n m = gipKernel g (x n) (y m) :=
  (rfl)

/-- Binary hyperplane feature `A_{ℓ, x} = 𝕀(⟨ω_ℓ, x⟩ ≥ 0) ∈ {0, 1}` (`eq:Amat`, `main.tex:826`). -/
def binaryFeature {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (x : F) (ℓ : Fin P) : ℝ :=
  if 0 ≤ inner ℝ (ω ℓ) x then 1 else 0

/-- Evaluation of `binaryFeature`. -/
theorem binaryFeature_eq {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (x : F) (ℓ : Fin P) :
    binaryFeature ω x ℓ = if 0 ≤ inner ℝ (ω ℓ) x then 1 else 0 :=
  (rfl)

/-- Every binary feature lies in `[0, 1]`. -/
theorem binaryFeature_mem_Icc {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (x : F) (ℓ : Fin P) : binaryFeature ω x ℓ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryFeature_eq]
  split_ifs <;> simp

/-- Product of two binary features is the indicator of both inner products being nonnegative. -/
theorem binaryFeature_mul_eq {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (x y : F) (ℓ : Fin P) :
    binaryFeature ω x ℓ * binaryFeature ω y ℓ =
      if 0 ≤ inner ℝ (ω ℓ) x ∧ 0 ≤ inner ℝ (ω ℓ) y then 1 else 0 := by
  rw [binaryFeature_eq, binaryFeature_eq]
  split_ifs <;> simp_all

/-- Approximated angle `ψ̂(a_x, a_y) = π |1 - (2/P) ⟨a_x, a_y⟩|` (`eq:Kmat`, `main.tex:835`). -/
def approxAngle {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (x y : F) : ℝ :=
  Real.pi * |1 - (2 / (P : ℝ)) * ∑ ℓ : Fin P, binaryFeature ω x ℓ * binaryFeature ω y ℓ|

/-- Formula for `approxAngle`. -/
theorem approxAngle_eq {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (x y : F) :
    approxAngle ω x y =
      Real.pi * |1 - (2 / (P : ℝ)) * ∑ ℓ : Fin P, binaryFeature ω x ℓ * binaryFeature ω y ℓ| :=
  (rfl)

/-- The approximated angle is nonnegative. -/
theorem approxAngle_nonneg {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (x y : F) : 0 ≤ approxAngle ω x y :=
  mul_nonneg Real.pi_pos.le (abs_nonneg _)

/-- Approximated GIP kernel `κ̂(x, y) = g(ψ̂(a_x, a_y), ‖x‖, ‖y‖)` (`eq:Kmat`, `main.tex:835`). -/
def approxKernel {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (ω : Fin P → F) (x y : F) : ℝ :=
  g (approxAngle ω x y) ‖x‖ ‖y‖

/-- Evaluation formula for `approxKernel`. -/
theorem approxKernel_apply {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (ω : Fin P → F) (x y : F) :
    approxKernel g ω x y = g (approxAngle ω x y) ‖x‖ ‖y‖ :=
  (rfl)

/-- Matrix of approximated GIP kernel evaluations `K̂_{nm} = κ̂(x_n, y_m)` (`Algo-Kernel`,
`main.tex:857`). -/
def approxKernelMatrix {P : ℕ} {ι κ F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (ω : Fin P → F) (x : ι → F) (y : κ → F) : Matrix ι κ ℝ :=
  Matrix.of fun n m ↦ approxKernel g ω (x n) (y m)

@[simp]
theorem approxKernelMatrix_apply {P : ℕ} {ι κ F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (ω : Fin P → F) (x : ι → F) (y : κ → F) (n : ι) (m : κ) :
    approxKernelMatrix g ω x y n m = approxKernel g ω (x n) (y m) :=
  (rfl)

/-- The Euclidean squared-cost Gibbs GIP generator
`g(φ, r₁, r₂) = exp(-(r₁² + r₂² - 2 r₁ r₂ cos φ) / ε)` (`main.tex:810-816`). -/
def euclideanGibbsG (ε φ r₁ r₂ : ℝ) : ℝ :=
  Real.exp (-(r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos φ) / ε)

/-- Formula for `euclideanGibbsG`. -/
theorem euclideanGibbsG_eq (ε φ r₁ r₂ : ℝ) :
    euclideanGibbsG ε φ r₁ r₂ = Real.exp (-(r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos φ) / ε) :=
  (rfl)

/-- The Euclidean Gibbs GIP generator is strictly positive. -/
theorem euclideanGibbsG_pos (ε φ r₁ r₂ : ℝ) : 0 < euclideanGibbsG ε φ r₁ r₂ :=
  Real.exp_pos _

/-- For `ε > 0` and `r₁, r₂ ≥ 0`, the Euclidean Gibbs GIP generator is bounded above by `1`. -/
theorem euclideanGibbsG_le_one {ε r₁ r₂ : ℝ} (hε : 0 < ε) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (φ : ℝ) : euclideanGibbsG ε φ r₁ r₂ ≤ 1 := by
  rw [euclideanGibbsG_eq, Real.exp_le_one_iff]
  have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hsq : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos φ := by
    nlinarith [sq_nonneg (r₁ - r₂), mul_nonneg hr₁ hr₂]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) hε.le

/-- For `ε > 0` and `0 ≤ r₁, r₂`, the Euclidean Gibbs GIP generator is bounded below by
`exp(-(r₁ + r₂)² / ε)`. -/
theorem exp_neg_add_sq_le_euclideanGibbsG {ε r₁ r₂ : ℝ} (hε : 0 < ε) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (φ : ℝ) : Real.exp (-((r₁ + r₂) ^ 2) / ε) ≤ euclideanGibbsG ε φ r₁ r₂ := by
  rw [euclideanGibbsG_eq, Real.exp_le_exp]
  have hcos : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  have hle : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos φ ≤ (r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg hr₁ hr₂]
  exact div_le_div_of_nonneg_right (neg_le_neg hle) hε.le

/-- For `ε > 0` and `0 ≤ r₁, r₂ ≤ R`, `euclideanGibbsG ε · r₁ r₂` is `(2 * R² / ε)`-Lipschitz
in the angle argument `φ` (Assumption 1 for Euclidean squared cost, `main.tex:871`). -/
theorem euclideanGibbsG_lipschitz {ε r₁ r₂ R : ℝ} (hε : 0 < ε) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hR₁ : r₁ ≤ R) (hR₂ : r₂ ≤ R) (φ₁ φ₂ : ℝ) :
    |euclideanGibbsG ε φ₁ r₁ r₂ - euclideanGibbsG ε φ₂ r₁ r₂| ≤
      (2 * R ^ 2 / ε) * |φ₁ - φ₂| := by
  let f : ℝ → ℝ := fun φ ↦ euclideanGibbsG ε φ r₁ r₂
  have hderiv : ∀ φ, HasDerivAt f
      (euclideanGibbsG ε φ r₁ r₂ * (-(2 * r₁ * r₂ * Real.sin φ) / ε)) φ := by
    intro φ
    have h1 : HasDerivAt (fun x ↦ -(r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos x) / ε)
        (-(2 * r₁ * r₂ * Real.sin φ) / ε) φ := by
      have hc : HasDerivAt (fun x ↦ Real.cos x) (-Real.sin φ) φ := Real.hasDerivAt_cos φ
      have hlin : HasDerivAt (fun x ↦ -(r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos x))
          (-(0 - 2 * r₁ * r₂ * (-Real.sin φ))) φ :=
        ((hasDerivAt_const φ (r₁ ^ 2 + r₂ ^ 2)).sub (hc.const_mul (2 * r₁ * r₂))).neg
      convert hlin.div_const ε using 1
      ring
    exact h1.exp
  have hbound : ∀ φ, ‖euclideanGibbsG ε φ r₁ r₂ * (-(2 * r₁ * r₂ * Real.sin φ) / ε)‖ ≤
      2 * R ^ 2 / ε := by
    intro φ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (euclideanGibbsG_pos ε φ r₁ r₂), abs_div,
      abs_neg, abs_of_pos hε]
    have hg1 : euclideanGibbsG ε φ r₁ r₂ ≤ 1 := euclideanGibbsG_le_one hε hr₁ hr₂ φ
    have hsin : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
    have hR0 : 0 ≤ R := hr₁.trans hR₁
    have hmul : |2 * r₁ * r₂ * Real.sin φ| ≤ 2 * R ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r₁ * r₂)]
      calc 2 * r₁ * r₂ * |Real.sin φ| ≤ 2 * r₁ * r₂ * 1 := by gcongr
        _ = 2 * r₁ * r₂ := mul_one _
        _ ≤ 2 * R * R := by gcongr
        _ = 2 * R ^ 2 := by ring
    calc euclideanGibbsG ε φ r₁ r₂ * (|2 * r₁ * r₂ * Real.sin φ| / ε)
        ≤ 1 * (2 * R ^ 2 / ε) := by
          gcongr
      _ = 2 * R ^ 2 / ε := one_mul _
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := f) (f' := fun φ ↦ euclideanGibbsG ε φ r₁ r₂ *
      (-(2 * r₁ * r₂ * Real.sin φ) / ε))
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) (fun x _ ↦ hbound x) convex_univ
    (Set.mem_univ φ₂) (Set.mem_univ φ₁)
  simpa only [Real.norm_eq_abs] using hlip

/-- For squared Euclidean cost `c(x, y) = ‖x - y‖²`, the GIP kernel `euclideanGibbsG ε`
reproduces the exact Gibbs kernel `exp(-‖x - y‖² / ε)` (`main.tex:810`). -/
theorem gipKernel_euclideanGibbsG {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ε : ℝ) (x y : F) :
    gipKernel (euclideanGibbsG ε) x y = Real.exp (-‖x - y‖ ^ 2 / ε) := by
  unfold gipKernel euclideanGibbsG
  congr 1
  have hcos : ‖x‖ * ‖y‖ * Real.cos (InnerProductGeometry.angle x y) = inner ℝ x y := by
    rw [InnerProductGeometry.cos_angle]
    by_cases hx : ‖x‖ = 0
    · simp only [norm_eq_zero] at hx
      simp [hx]
    · by_cases hy : ‖y‖ = 0
      · simp only [norm_eq_zero] at hy
        simp [hy]
      · field_simp [hx, hy]
  have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖x‖ * ‖y‖ * Real.cos (InnerProductGeometry.angle x y) =
      ‖x - y‖ ^ 2 := by
    linarith [hcos, hnorm]
  rw [hsq]

end Papers.arxiv_2301_12065
