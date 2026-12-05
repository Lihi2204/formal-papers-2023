module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Topological Random Elements, Filtrations, and Graph Operators (`arXiv:2303.11789v12`)

This module formalizes the foundational probability-theoretic and operator-theoretic carriers from
Xiwei Zhang, Tao Li, Yan Chen, and Qianyuan Long, *Decentralized Online Learning for Random Inverse
Problems Over Graphs* (`arXiv:2303.11789v12`): strong operator topologies, topological and Banach-
valued random elements, expectations, generalized conditional expectations, shifted filtrations with
`F(-1) = ⊥`, adapted and martingale-difference sequences, mutual and conditional independence, and
weighted undirected graphs with Laplacian and Kronecker/block operators on Hilbert direct sums.

## Main declarations

- `Papers.arxiv_2303_11789.strongOpTopology`, `strongOpBorel`: strong operator topology
  `τ_S(mathscr L(Y, Z))` and its Borel `σ`-algebra on `Y →L[ℝ] Z`.
- `Papers.arxiv_2303_11789.IsAlmostSeparablyValued`, `IsRandomElement`, `IsNormRandomElement`,
  `IsSOTRandomElement`, `elemDist`, `IsSimpleApproxMeasurable`: random elements in topological and
  normed spaces, distributions, and simple-function approximability.
- `Papers.arxiv_2303_11789.bochnerExpect`, `IsGenCondExp`, `shiftFiltration`, `prevSigma`,
  `IsFilterSeq`, `IsAdaptiveSeq`, `IsMartingaleDiffSeq`, `AreMutuallyIndep`, `IsIIDRandomElemSeq`,
  `AreCondIndep`, `CondIndepTwo`, `CondIndepElemTwo`: Bochner expectations, generalized conditional
  expectations, shifted filtrations, martingale differences, i.i.d. sequences, and independence /
  conditional independence.
- `Papers.arxiv_2303_11789.IsWeightedAdjMatrix`, `supportGraph`, `degMatrix`, `lapMatrix`,
  `NodeSpace`, `onesTensor`, `IsStrictlyPositive`, `kroneckerId`, `diagOp`, `stackedOp`,
  `lapMatrix_kroneckerId_inner_self`: weighted graph Laplacians, strict positivity, and Kronecker /
  block-diagonal operators on Hilbert direct sums.

## Source correspondence

- Notation & Section 2 (`ZLCL-arXiv-2026-3-30.tex` L680–770): Hilbert direct sums, Kronecker
  products, weighted adjacency and Laplacian matrices, Laplacian quadratic form.
- Appendix B (`ZLCL-arXiv-2026-3-30.tex` L2047–2402): ,
  , , , ,
  , .
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789

/-! ### 1. Strong operator topology and topological random elements (Appendix B.1) -/

/-- Strong operator topology `τ_S(mathscr L(Y, Z))` on continuous linear maps `Y →L[ℝ] Z`, defined
as the coarsest topology making every point evaluation `T ↦ T y` continuous into `(Z, ‖·‖)`. -/
@[instance_reducible]
def strongOpTopology (Y Z : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] : TopologicalSpace (Y →L[ℝ] Z) :=
  ⨅ y : Y, TopologicalSpace.induced (fun T : Y →L[ℝ] Z ↦ T y) inferInstance

theorem strongOpTopology_def (Y Z : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] :
    strongOpTopology Y Z =
      ⨅ y : Y, TopologicalSpace.induced (fun T : Y →L[ℝ] Z ↦ T y) inferInstance := by
  rfl

/-- Borel `σ`-algebra `mathscr B(mathscr L(Y, Z); τ_S)` of the strong operator topology. -/
@[instance_reducible]
def strongOpBorel (Y Z : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] : MeasurableSpace (Y →L[ℝ] Z) :=
  @borel (Y →L[ℝ] Z) (strongOpTopology Y Z)

theorem strongOpBorel_def (Y Z : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] :
    strongOpBorel Y Z = @borel (Y →L[ℝ] Z) (strongOpTopology Y Z) := by
  rfl

/-- Point evaluation `T ↦ T y` is continuous with respect to `strongOpTopology Y Z`. -/
theorem continuous_eval_strongOp {Y Z : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (y : Y) :
    @Continuous (Y →L[ℝ] Z) Z (strongOpTopology Y Z) inferInstance (fun T ↦ T y) :=
  continuous_iInf_dom (@continuous_induced_dom (Y →L[ℝ] Z) Z (fun T : Y →L[ℝ] Z ↦ T y) _)

/-- Point evaluation `T ↦ T y` is Borel measurable from `strongOpBorel Y Z` to `Z`. -/
theorem measurable_eval_strongOp {Y Z : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (y : Y) :
    @Measurable (Y →L[ℝ] Z) Z (strongOpBorel Y Z) inferInstance (fun T ↦ T y) := by
  rw [BorelSpace.measurable_eq (α := Z), strongOpBorel_def]
  exact @Continuous.borel_measurable (Y →L[ℝ] Z) Z (strongOpTopology Y Z) inferInstance
    (fun T ↦ T y) (continuous_eval_strongOp y)

/-- The `σ`-algebra `σ(f; τ)` on `Ω` generated by a mapping `f : Ω → U` into a topological space
`(U, τ)` equipped with its Borel `σ`-algebra `mathscr B(U; τ)`. -/
@[instance_reducible]
def genSigma {Ω U : Type*} (τ : TopologicalSpace U) (f : Ω → U) : MeasurableSpace Ω :=
  MeasurableSpace.comap f (@borel U τ)

theorem genSigma_def {Ω U : Type*} (τ : TopologicalSpace U) (f : Ω → U) :
    genSigma τ f = MeasurableSpace.comap f (@borel U τ) := by
  rfl

/-- Almost-separably-valued mapping into a topological space `(U, τ)`:
there exist a `τ`-separable `τ`-closed subset `U₀ ⊆ U` and a measurable set `Ω₀ ⊆ Ω` with
`P Ω₀ = 1` such that `f(Ω₀) ⊆ U₀`. -/
def IsAlmostSeparablyValued {Ω U : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (τ : TopologicalSpace U) (f : Ω → U) : Prop :=
  ∃ U₀ : Set U, @TopologicalSpace.IsSeparable U τ U₀ ∧ @IsClosed U τ U₀ ∧
    ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧ MapsTo f Ω₀ U₀

@[simp, grind =]
theorem isAlmostSeparablyValued_iff {Ω U : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {τ : TopologicalSpace U} {f : Ω → U} :
    IsAlmostSeparablyValued P τ f ↔
      ∃ U₀ : Set U, @TopologicalSpace.IsSeparable U τ U₀ ∧ @IsClosed U τ U₀ ∧
        ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧ MapsTo f Ω₀ U₀ := by
  rfl

/-- Random element with values in a topological space `(U, τ)`:
`f : Ω → U` is `mΩ / mathscr B(U; τ)`-measurable and almost separably valued with respect to `τ`. -/
def IsRandomElement {Ω U : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (τ : TopologicalSpace U) (f : Ω → U) : Prop :=
  @Measurable Ω U mΩ (@borel U τ) f ∧ IsAlmostSeparablyValued P τ f

@[simp, grind =]
theorem isRandomElement_iff {Ω U : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {τ : TopologicalSpace U} {f : Ω → U} :
    IsRandomElement P τ f ↔ @Measurable Ω U mΩ (@borel U τ) f ∧ IsAlmostSeparablyValued P τ f := by
  rfl

/-- Random element with values in a normed space `(X, τ_N(X))`. -/
def IsNormRandomElement {Ω X : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup X]
    (P : Measure Ω) (f : Ω → X) : Prop :=
  IsRandomElement P (inferInstance : TopologicalSpace X) f

@[simp, grind =]
theorem isNormRandomElement_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup X]
    {P : Measure Ω} {f : Ω → X} :
    IsNormRandomElement P f ↔ IsRandomElement P (inferInstance : TopologicalSpace X) f := by
  rfl

/-- Operator-valued random element with values in `(mathscr L(Y, Z), τ_S(mathscr L(Y, Z)))`. -/
def IsSOTRandomElement {Ω Y Z : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : Measure Ω) (T : Ω → Y →L[ℝ] Z) : Prop :=
  IsRandomElement P (strongOpTopology Y Z) T

@[simp, grind =]
theorem isSOTRandomElement_iff {Ω Y Z : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : Measure Ω} {T : Ω → Y →L[ℝ] Z} :
    IsSOTRandomElement P T ↔ IsRandomElement P (strongOpTopology Y Z) T := by
  rfl

/-- Borel probability distribution `μ_f(B) = P(f⁻¹(B))` of a mapping `f : Ω → U` into `(U, τ)`. -/
noncomputable def elemDist {Ω U : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (τ : TopologicalSpace U) (f : Ω → U) : @Measure U (@borel U τ) :=
  @Measure.map Ω U mΩ (@borel U τ) f P

theorem elemDist_def {Ω U : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (τ : TopologicalSpace U) (f : Ω → U) :
    elemDist P τ f = @Measure.map Ω U mΩ (@borel U τ) f P := by
  rfl

/-- Strong measurability in the sense of Appendix B: existence of a sequence
of simple functions `f_n : Ω →ₛ X` converging `P`-almost everywhere to `f` in the norm topology. -/
def IsSimpleApproxMeasurable {Ω X : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace X]
    (P : Measure Ω) (f : Ω → X) : Prop :=
  ∃ fn : ℕ → SimpleFunc Ω X, ∀ᵐ ω ∂P, Tendsto (fun n ↦ fn n ω) atTop (𝓝 (f ω))

@[simp, grind =]
theorem isSimpleApproxMeasurable_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace X]
    {P : Measure Ω} {f : Ω → X} :
    IsSimpleApproxMeasurable P f ↔
      ∃ fn : ℕ → SimpleFunc Ω X, ∀ᵐ ω ∂P, Tendsto (fun n ↦ fn n ω) atTop (𝓝 (f ω)) := by
  rfl

/-! ### 2. Conditional expectation, filtrations, and conditional independence (Appendix B.2–B.3) -/

/-- Mathematical expectation `E[f] = ∫_Ω f dP` as the Bochner integral. -/
noncomputable def bochnerExpect {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (P : Measure Ω) (f : Ω → X) : X :=
  ∫ ω, f ω ∂P

@[simp, grind =]
theorem bochnerExpect_apply {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (P : Measure Ω) (f : Ω → X) :
    bochnerExpect P f = ∫ ω, f ω ∂P := by
  rfl

/-- Domain `mathscr G_φ := {F ∈ G : 1_F φ ∈ L¹(Ω; X)}` of sets in `G` on which `φ` is Bochner
integrable (`ZLCL-arXiv-2026-3-30.tex` L2306). -/
def condIntDomain {Ω X : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup X]
    (P : Measure Ω) (G : MeasurableSpace Ω) (φ : Ω → X) : Set (Set Ω) :=
  {F : Set Ω | MeasurableSet[G] F ∧ Integrable (F.indicator φ) P}

@[simp, grind =]
theorem mem_condIntDomain_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup X]
    {P : Measure Ω} {G : MeasurableSpace Ω} {φ : Ω → X} {F : Set Ω} :
    F ∈ condIntDomain P G φ ↔ MeasurableSet[G] F ∧ Integrable (F.indicator φ) P := by
  rfl

/-- Membership in `L⁰(Ω, G; X)`: `G ≤ mΩ` and `f` is `(P.trim hm)`-almost-everywhere strongly
measurable with respect to `G`. -/
def InL0Sub {Ω X : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace X]
    (P : Measure Ω) (G : MeasurableSpace Ω) (f : Ω → X) : Prop :=
  ∃ hm : G ≤ mΩ, AEStronglyMeasurable (m := G) f (P.trim hm)

@[simp, grind =]
theorem inL0Sub_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace X]
    {P : Measure Ω} {G : MeasurableSpace Ω} {f : Ω → X} :
    InL0Sub P G f ↔ ∃ hm : G ≤ mΩ, AEStronglyMeasurable (m := G) f (P.trim hm) := by
  rfl

/-- Generalized conditional expectation `g` of `f ∈ L⁰(Ω; X)` given `G ⊆ mΩ`
(`ZLCL-arXiv-2026-3-30.tex` L2301–2308). -/
def IsGenCondExp {Ω X : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Measure Ω) (G : MeasurableSpace Ω) (f g : Ω → X) : Prop :=
  AEStronglyMeasurable f P ∧ InL0Sub P G g ∧
    ∀ F ∈ condIntDomain P G f ∩ condIntDomain P G g, ∫ ω in F, g ω ∂P = ∫ ω in F, f ω ∂P

@[simp, grind =]
theorem isGenCondExp_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Measure Ω} {G : MeasurableSpace Ω}
    {f g : Ω → X} :
    IsGenCondExp P G f g ↔
      AEStronglyMeasurable f P ∧ InL0Sub P G g ∧
        ∀ F ∈ condIntDomain P G f ∩ condIntDomain P G g, ∫ ω in F, g ω ∂P = ∫ ω in F, f ω ∂P := by
  rfl

/-- Shifted filtration `k ↦ F(k - 1)` associated with `ℱ : Filtration ℕ mΩ`, taking the trivial
`σ`-algebra `F(-1) = ⊥` at `k = 0` and `ℱ n` at `k = n + 1`. -/
def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq
    | 0 => ⊥
    | n + 1 => ℱ n
  mono' := by
    intro i j hij
    cases i with
    | zero => exact bot_le
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' => exact ℱ.mono (Nat.succ_le_succ_iff.mp hij)
  le' := by
    intro i
    cases i with
    | zero => exact bot_le
    | succ i' => exact ℱ.le i'

/-- Shorthand `prevSigma ℱ k` for `F(k - 1)` (with `prevSigma ℱ 0 = ⊥` and
`prevSigma ℱ (k + 1) = ℱ k`), avoiding `ℕ` subtraction truncation at `0`. -/
@[instance_reducible]
def prevSigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k : ℕ) : MeasurableSpace Ω :=
  shiftFiltration ℱ k

theorem prevSigma_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    prevSigma ℱ k = shiftFiltration ℱ k := by
  rfl

@[simp, grind =]
theorem shiftFiltration_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) :
    shiftFiltration ℱ 0 = ⊥ := by
  rfl

@[simp, grind =]
theorem shiftFiltration_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    shiftFiltration ℱ (n + 1) = ℱ n := by
  rfl

@[simp, grind =]
theorem prevSigma_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) :
    prevSigma ℱ 0 = ⊥ := by
  rfl

@[simp, grind =]
theorem prevSigma_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    prevSigma ℱ (n + 1) = ℱ n := by
  rfl

theorem prevSigma_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    prevSigma ℱ k ≤ ℱ k := by
  cases k with
  | zero => exact bot_le
  | succ n => exact ℱ.mono (Nat.le_succ n)

theorem prevSigma_le_ambient {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    prevSigma ℱ k ≤ mΩ :=
  (shiftFiltration ℱ).le k

theorem prevSigma_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    {i j : ℕ} (hij : i ≤ j) : prevSigma ℱ i ≤ prevSigma ℱ j :=
  (shiftFiltration ℱ).mono hij

/-- Monotone family `{F_k, k ≥ 0}` of sub-`σ`-algebras of `mΩ` (`ZLCL-arXiv-2026-3-30.tex`
L2312). -/
def IsFilterSeq {Ω : Type*} (mΩ : MeasurableSpace Ω) (F : ℕ → MeasurableSpace Ω) : Prop :=
  (∀ k, F k ≤ mΩ) ∧ ∀ ⦃n m : ℕ⦄, n ≤ m → F n ≤ F m

@[simp, grind =]
theorem isFilterSeq_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : ℕ → MeasurableSpace Ω} :
    IsFilterSeq mΩ F ↔ (∀ k, F k ≤ mΩ) ∧ ∀ ⦃n m : ℕ⦄, n ≤ m → F n ≤ F m := by
  rfl

/-- Adaptive sequence `{f_k, F_k, k ≥ 0}` (`f_k ∈ L⁰(Ω, F_k; X)`, `ZLCL-arXiv-2026-3-30.tex`
L2314). -/
def IsAdaptiveSeq {Ω X : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace X]
    (P : Measure Ω) (F : ℕ → MeasurableSpace Ω) (f : ℕ → Ω → X) : Prop :=
  IsFilterSeq mΩ F ∧ ∀ k, InL0Sub P (F k) (f k)

@[simp, grind =]
theorem isAdaptiveSeq_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace X]
    {P : Measure Ω} {F : ℕ → MeasurableSpace Ω} {f : ℕ → Ω → X} :
    IsAdaptiveSeq P F f ↔ IsFilterSeq mΩ F ∧ ∀ k, InL0Sub P (F k) (f k) := by
  rfl

/-- Sequence of martingale differences `{f_k, ℱ_k, k ≥ 0}` with `E[f_k | ℱ_{k-1}] = 0` a.s.
(where `ℱ_{-1} = ⊥`, `ZLCL-arXiv-2026-3-30.tex` L2316–2321). -/
def IsMartingaleDiffSeq {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → X) : Prop :=
  IsAdaptiveSeq P ℱ f ∧ (∀ k, Integrable (f k) P) ∧ ∀ k, P[f k | prevSigma ℱ k] =ᵐ[P] 0

@[simp, grind =]
theorem isMartingaleDiffSeq_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → X} :
    IsMartingaleDiffSeq P ℱ f ↔
      IsAdaptiveSeq P ℱ f ∧ (∀ k, Integrable (f k) P) ∧ ∀ k, P[f k | prevSigma ℱ k] =ᵐ[P] 0 := by
  rfl

/-- Mutual independence of an indexed family of random elements `f_j : Ω → (X_j, τ_j)`
(, `ZLCL-arXiv-2026-3-30.tex` L2392–2396). -/
def AreMutuallyIndep {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {X : ι → Type*}
    (P : Measure Ω) (τ : ∀ j, TopologicalSpace (X j)) (f : ∀ j, Ω → X j) : Prop :=
  (∀ j, IsRandomElement P (τ j) (f j)) ∧
    ∀ (s : Finset ι) (B : ∀ j, Set (X j)),
      (∀ j ∈ s, @MeasurableSet (X j) (@borel (X j) (τ j)) (B j)) →
      P (⋂ j ∈ s, f j ⁻¹' B j) = ∏ j ∈ s, P (f j ⁻¹' B j)

@[simp, grind =]
theorem areMutuallyIndep_iff {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {X : ι → Type*}
    {P : Measure Ω} {τ : ∀ j, TopologicalSpace (X j)} {f : ∀ j, Ω → X j} :
    AreMutuallyIndep P τ f ↔
      (∀ j, IsRandomElement P (τ j) (f j)) ∧
        ∀ (s : Finset ι) (B : ∀ j, Set (X j)),
          (∀ j ∈ s, @MeasurableSet (X j) (@borel (X j) (τ j)) (B j)) →
          P (⋂ j ∈ s, f j ⁻¹' B j) = ∏ j ∈ s, P (f j ⁻¹' B j) := by
  rfl

/-- Independent and identically distributed (i.i.d.) sequence of random elements in `(U, τ)`
(`ZLCL-arXiv-2026-3-30.tex` L772, L1055, L1306). -/
def IsIIDRandomElemSeq {Ω U : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (τ : TopologicalSpace U) (f : ℕ → Ω → U) : Prop :=
  AreMutuallyIndep P (fun _ : ℕ ↦ τ) f ∧ ∀ k : ℕ, elemDist P τ (f k) = elemDist P τ (f 0)

@[simp, grind =]
theorem isIIDRandomElemSeq_iff {Ω U : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {τ : TopologicalSpace U} {f : ℕ → Ω → U} :
    IsIIDRandomElemSeq P τ f ↔
      AreMutuallyIndep P (fun _ : ℕ ↦ τ) f ∧ ∀ k : ℕ, elemDist P τ (f k) = elemDist P τ (f 0) := by
  rfl

/-- Conditional independence of a family of sub-`σ`-algebras `{F_i, i ∈ ι}` given `G ⊆ mΩ`
(, `ZLCL-arXiv-2026-3-30.tex` L2398–2402), stated directly via
conditional expectations of indicators without requiring `StandardBorelSpace Ω`. -/
def AreCondIndep {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (G : MeasurableSpace Ω) (F : ι → MeasurableSpace Ω) : Prop :=
  G ≤ mΩ ∧ (∀ i, F i ≤ mΩ) ∧
    ∀ (s : Finset ι) (A : ι → Set Ω), (∀ i ∈ s, MeasurableSet[F i] (A i)) →
      P[(⋂ i ∈ s, A i).indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[P]
        fun ω ↦ ∏ i ∈ s, P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω

@[simp, grind =]
theorem areCondIndep_iff {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {G : MeasurableSpace Ω} {F : ι → MeasurableSpace Ω} :
    AreCondIndep P G F ↔
      G ≤ mΩ ∧ (∀ i, F i ≤ mΩ) ∧
        ∀ (s : Finset ι) (A : ι → Set Ω), (∀ i ∈ s, MeasurableSet[F i] (A i)) →
          P[(⋂ i ∈ s, A i).indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[P]
            fun ω ↦ ∏ i ∈ s, P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω := by
  rfl

/-- Binary specialization of conditional independence `F₁ ⟂ F₂ | G`. -/
def CondIndepTwo {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (G F₁ F₂ : MeasurableSpace Ω) : Prop :=
  G ≤ mΩ ∧ F₁ ≤ mΩ ∧ F₂ ≤ mΩ ∧
    ∀ ⦃E F : Set Ω⦄, MeasurableSet[F₁] E → MeasurableSet[F₂] F →
      P[(E ∩ F).indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[P]
        fun ω ↦ P[E.indicator (fun _ ↦ (1 : ℝ)) | G] ω * P[F.indicator (fun _ ↦ (1 : ℝ)) | G] ω

@[simp, grind =]
theorem condIndepTwo_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {G F₁ F₂ : MeasurableSpace Ω} :
    CondIndepTwo P G F₁ F₂ ↔
      G ≤ mΩ ∧ F₁ ≤ mΩ ∧ F₂ ≤ mΩ ∧
        ∀ ⦃E F : Set Ω⦄, MeasurableSet[F₁] E → MeasurableSet[F₂] F →
          P[(E ∩ F).indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[P]
            fun ω ↦
              P[E.indicator (fun _ ↦ (1 : ℝ)) | G] ω *
                P[F.indicator (fun _ ↦ (1 : ℝ)) | G] ω := by
  rfl

/-- Conditional independence of two random elements `f₁ : Ω → (X₁, τ₁)` and `f₂ : Ω → (X₂, τ₂)`
given `G ⊆ mΩ`. -/
def CondIndepElemTwo {Ω X₁ X₂ : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (G : MeasurableSpace Ω) (τ₁ : TopologicalSpace X₁) (f₁ : Ω → X₁)
    (τ₂ : TopologicalSpace X₂) (f₂ : Ω → X₂) : Prop :=
  CondIndepTwo P G (genSigma τ₁ f₁) (genSigma τ₂ f₂)

@[simp, grind =]
theorem condIndepElemTwo_iff {Ω X₁ X₂ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {G : MeasurableSpace Ω} {τ₁ : TopologicalSpace X₁} {f₁ : Ω → X₁}
    {τ₂ : TopologicalSpace X₂} {f₂ : Ω → X₂} :
    CondIndepElemTwo P G τ₁ f₁ τ₂ f₂ ↔ CondIndepTwo P G (genSigma τ₁ f₁) (genSigma τ₂ f₂) := by
  rfl

/-! ### 3. Weighted graphs, Hilbert direct sums, and Kronecker/block operators (Section 1–2) -/

/-- Weighted undirected loopless adjacency matrix `A = [a_{ij}]` on a finite node set `V`
(`ZLCL-arXiv-2026-3-30.tex` L711–712): zero diagonal, symmetric, and nonnegative entries. -/
def IsWeightedAdjMatrix {V : Type*} (A : Matrix V V ℝ) : Prop :=
  (∀ i, A i i = 0) ∧ A.IsSymm ∧ ∀ i j, 0 ≤ A i j

@[simp, grind =]
theorem isWeightedAdjMatrix_iff {V : Type*} {A : Matrix V V ℝ} :
    IsWeightedAdjMatrix A ↔ (∀ i, A i i = 0) ∧ A.IsSymm ∧ ∀ i j, 0 ≤ A i j := by
  rfl

/-- Underlying undirected simple graph `mathscr G` of a weighted adjacency matrix `A`, with an
edge between `i` and `j` iff `0 < A i j` (`j ∈ mathcal N_i`, `ZLCL-arXiv-2026-3-30.tex` L712). -/
def supportGraph {V : Type*} (A : Matrix V V ℝ) (hA : IsWeightedAdjMatrix A) : SimpleGraph V where
  Adj i j := 0 < A i j
  symm := ⟨fun i j hij ↦ by rw [hA.2.1.apply i j]; exact hij⟩
  loopless := ⟨fun i hii ↦ by rw [hA.1 i] at hii; exact lt_irrefl 0 hii⟩

@[simp, grind =]
theorem supportGraph_adj {V : Type*} {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (i j : V) :
    (supportGraph A hA).Adj i j ↔ 0 < A i j := by
  rfl

/-- Weighted degree matrix `mathscr D_G = diag(∑_j a_{1j}, ..., ∑_j a_{Nj})`
(`ZLCL-arXiv-2026-3-30.tex` L714). -/
noncomputable def degMatrix {V : Type*} [Fintype V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  @Matrix.diagonal V ℝ (Classical.decEq V) _ (fun i ↦ ∑ j : V, A i j)

theorem degMatrix_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    degMatrix A = @Matrix.diagonal V ℝ (Classical.decEq V) _ (fun i ↦ ∑ j : V, A i j) := by
  rfl

/-- Weighted graph Laplacian matrix `mathscr L_G = mathscr D_G - mathscr A_G`
(`ZLCL-arXiv-2026-3-30.tex` L714). -/
noncomputable def lapMatrix {V : Type*} [Fintype V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  degMatrix A - A

theorem lapMatrix_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    lapMatrix A = degMatrix A - A := by
  rfl

@[simp]
theorem lapMatrix_apply_same {V : Type*} [Fintype V] (A : Matrix V V ℝ) (i : V) :
    lapMatrix A i i = (∑ j : V, A i j) - A i i := by
  simp [lapMatrix_def, degMatrix_def]

theorem lapMatrix_apply_of_ne {V : Type*} [Fintype V] (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    lapMatrix A i j = -A i j := by
  simp [lapMatrix_def, degMatrix_def, hij]

/-- Homogeneous `N`-node Hilbert direct sum `X^V := ⨁_{i ∈ V} X` modeled on `PiLp 2`. -/
abbrev NodeSpace (V X : Type*) : Type _ :=
  PiLp 2 (fun _ : V ↦ X)

/-- Consensus replica vector `1_V ⊗ f = (f, ..., f) ∈ X^V` (`ZLCL-arXiv-2026-3-30.tex` L695). -/
def onesTensor (V : Type*) {X : Type*} (f : X) : NodeSpace V X :=
  WithLp.toLp 2 (fun _ : V ↦ f)

@[simp, grind =]
theorem onesTensor_ofLp_apply (V : Type*) {X : Type*} (f : X) (i : V) :
    (onesTensor V f).ofLp i = f := by
  rfl

/-- Strictly positive self-adjoint operator `T > 0` on a real Hilbert space
(`ZLCL-arXiv-2026-3-30.tex` L705): `T` is self-adjoint and `⟪T x, x⟫_ℝ > 0` for all `x ≠ 0`. -/
def IsStrictlyPositive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) : Prop :=
  IsSelfAdjoint T ∧ ∀ x : E, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ

@[simp, grind =]
theorem isStrictlyPositive_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} :
    IsStrictlyPositive T ↔ IsSelfAdjoint T ∧ ∀ x : E, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ := by
  rfl

theorem IsStrictlyPositive.isPositive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsStrictlyPositive T) : T.IsPositive := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT.1, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  by_cases hx : x = 0
  · simp [hx]
  · exact (hT.2 x hx).le

/-- Kronecker operator `M ⊗ I_X ∈ mathscr L(X^V, X^W)` induced by a real matrix `M : Matrix W V ℝ`
and the identity operator on `X` (`ZLCL-arXiv-2026-3-30.tex` L696–704). -/
noncomputable def kroneckerId {V W X : Type*} [Fintype V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (M : Matrix W V ℝ) :
    NodeSpace V X →L[ℝ] NodeSpace W X :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : W ↦ X)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : W ↦
      ∑ j : V, M i j •
        (ContinuousLinearMap.proj j ∘L
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ X)).toContinuousLinearMap)

@[simp, grind =]
theorem kroneckerId_ofLp_apply {V W X : Type*} [Fintype V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (M : Matrix W V ℝ)
    (x : NodeSpace V X) (i : W) :
    (kroneckerId M x).ofLp i = ∑ j : V, M i j • x.ofLp j := by
  simp [kroneckerId]

/-- Block-diagonal operator `diag{H_i : i ∈ V} ∈ mathscr L(X^V, ⨁_{i ∈ V} Y_i)`
(`ZLCL-arXiv-2026-3-30.tex` L764). -/
noncomputable def diagOp {V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ∀ i : V, X →L[ℝ] Y i) : NodeSpace V X →L[ℝ] PiLp 2 Y :=
  (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : V ↦
      H i ∘L ContinuousLinearMap.proj i ∘L
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ X)).toContinuousLinearMap

@[simp, grind =]
theorem diagOp_ofLp_apply {V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ∀ i : V, X →L[ℝ] Y i) (x : NodeSpace V X) (i : V) :
    (diagOp H x).ofLp i = H i (x.ofLp i) := by
  simp [diagOp]

/-- Column-stacked forward operator `H = (H_1, ..., H_N) ∈ mathscr L(X, ⨁_{i ∈ V} Y_i)`
(`ZLCL-arXiv-2026-3-30.tex` L736). -/
noncomputable def stackedOp {V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ∀ i : V, X →L[ℝ] Y i) : X →L[ℝ] PiLp 2 Y :=
  (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi H

@[simp, grind =]
theorem stackedOp_ofLp_apply {V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ∀ i : V, X →L[ℝ] Y i) (x : X) (i : V) :
    (stackedOp H x).ofLp i = H i x := by
  simp [stackedOp]

@[simp]
theorem diagOp_onesTensor {V X : Type*} {Y : V → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (H : ∀ i : V, X →L[ℝ] Y i) (f₀ : X) :
    diagOp H (onesTensor V f₀) = stackedOp H f₀ := by
  ext i
  simp

theorem diagOp_adjoint_ofLp_apply {V X : Type*} [Fintype V] {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (H : ∀ i : V, X →L[ℝ] Y i) (y : PiLp 2 Y) (i : V) :
    ((diagOp H).adjoint y).ofLp i = (H i).adjoint (y.ofLp i) := by
  let z : NodeSpace V X := WithLp.toLp 2 fun j ↦ (H j).adjoint (y.ofLp j)
  suffices hz : (diagOp H).adjoint y = z by rw [hz]
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [z, ContinuousLinearMap.adjoint_inner_right]

theorem isSelfAdjoint_kroneckerId {V X : Type*} [Fintype V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {M : Matrix V V ℝ} (hM : M.IsSymm) :
    IsSelfAdjoint (kroneckerId (X := X) M) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, kroneckerId_ofLp_apply, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hM.apply i j]

/-- Quadratic-form identity for the graph Laplacian Kronecker operator
(`ZLCL-arXiv-2026-3-30.tex` L769 & L3516):
`⟪(L_G ⊗ I_X) f, f⟫_{X^V} = (1 / 2) ∑_{i, j} a_{ij} ‖f_i - f_j‖_X^2`. -/
theorem lapMatrix_kroneckerId_inner_self {V X : Type*} [Fintype V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (f : NodeSpace V X) :
    ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, A i j * ‖f.ofLp i - f.ofLp j‖ ^ 2 := by
  classical
  have hL : ∀ i : V, (kroneckerId (lapMatrix A) f).ofLp i =
      ∑ j : V, A i j • (f.ofLp i - f.ofLp j) := by
    intro i
    rw [kroneckerId_ofLp_apply]
    simp only [lapMatrix_def, degMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply, sub_smul,
      Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_smul, smul_sub]
  have h1 : ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ =
      ∑ i : V, ∑ j : V, A i j * ⟪f.ofLp i - f.ofLp j, f.ofLp i⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hL i, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left]
  have h2 : ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ =
      ∑ i : V, ∑ j : V, A i j * ⟪f.ofLp j - f.ofLp i, f.ofLp j⟫_ℝ := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.2.1.apply j i]
  have hsum : 2 * ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ =
      ∑ i : V, ∑ j : V, A i j * ‖f.ofLp i - f.ofLp j‖ ^ 2 := by
    calc
      2 * ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ
          = ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ + ⟪kroneckerId (lapMatrix A) f, f⟫_ℝ := by ring
      _ = ∑ i : V, ∑ j : V, A i j *
            (⟪f.ofLp i - f.ofLp j, f.ofLp i⟫_ℝ + ⟪f.ofLp j - f.ofLp i, f.ofLp j⟫_ℝ) := by
            nth_rw 1 [h1]
            rw [h2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : V, ∑ j : V, A i j * ‖f.ofLp i - f.ofLp j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            have hneg : f.ofLp j - f.ofLp i = -(f.ofLp i - f.ofLp j) := by abel
            rw [hneg, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
              real_inner_self_eq_norm_sq]
  linarith

theorem isPositive_kroneckerId_lapMatrix {V X : Type*} [Fintype V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) :
    (kroneckerId (X := X) (lapMatrix A)).IsPositive := by
  have hsa : IsSelfAdjoint (kroneckerId (X := X) (lapMatrix A)) := by
    refine isSelfAdjoint_kroneckerId ?_
    classical
    exact (Matrix.isSymm_diagonal _).sub hA.2.1
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, lapMatrix_kroneckerId_inner_self hA]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hA.2.2 i j) (sq_nonneg _)

@[simp]
theorem kroneckerId_lapMatrix_onesTensor {V X : Type*} [Fintype V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (A : Matrix V V ℝ) (f₀ : X) :
    kroneckerId (lapMatrix A) (onesTensor V f₀) = 0 := by
  classical
  ext i
  simp [lapMatrix_def, degMatrix_def, Matrix.diagonal_apply, sub_smul, Finset.sum_sub_distrib,
    ite_smul, Finset.sum_smul]

end Papers.arxiv_2303_11789
