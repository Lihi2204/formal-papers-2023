module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.AdmissibleActions
public import Mathlib.Probability.Kernel.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Mean-Field Control Models, Transition Kernels, and Structural Assumptions

This module formalizes the stage-wise costs, finite- and infinite-population transition kernels,
and minorization and Lipschitz regularity assumptions of Bayraktar and Kara (`arXiv:2309.11744`,
SICON 2024, DOI `10.1137/23m1603649`):

1. **Stage-wise costs**: `stageCost`, `finiteStageCost`, and empirical evaluation
   `stageCost_empiricalMeasure` (Eq. `cost_measure`).
2. **Transition kernels and measure flow**: `agentKernel`, `vectorNextState`, `vectorKernel`
   with conditional product formula `vectorKernel_apply_pi`, permutation-invariant
   `finiteKernelFromVec`, finite-population MDP kernel `finiteTransitionKernel`, and
   infinite-population measure flow `infMeasureFlow` and kernel `infTransitionKernel`.
3. **Structural assumptions**: `MinorizationAssumption` (Assumption 1) and
   `LipschitzRegularity` (Assumption 2).

## Main declarations

- `Papers.arxiv_2309_11744.stageCost`, `Papers.arxiv_2309_11744.stageCost_empiricalMeasure`,
  `Papers.arxiv_2309_11744.finiteStageCost`,
  `Papers.arxiv_2309_11744.finiteStageCost_empiricalMeasure`.
- `Papers.arxiv_2309_11744.agentKernel`, `Papers.arxiv_2309_11744.vectorNextState`,
  `Papers.arxiv_2309_11744.vectorKernel`, `Papers.arxiv_2309_11744.vectorKernel_apply_pi`,
  `Papers.arxiv_2309_11744.finiteKernelFromVec`,
  `Papers.arxiv_2309_11744.finiteKernelFromVec_eq_of_empirical_eq`,
  `Papers.arxiv_2309_11744.finiteTransitionKernel`,
  `Papers.arxiv_2309_11744.integral_finiteTransitionKernel_eq`.
- `Papers.arxiv_2309_11744.infMeasureFlowMeasure`,
  `Papers.arxiv_2309_11744.infMeasureFlowMeasure_apply`,
  `Papers.arxiv_2309_11744.infMeasureFlow`,
  `Papers.arxiv_2309_11744.infTransitionKernel`,
  `Papers.arxiv_2309_11744.integral_infTransitionKernel_eq`.
- `Papers.arxiv_2309_11744.MinorizationAssumption`,
  `Papers.arxiv_2309_11744.LipschitzRegularity`.

## Source correspondence

- Section 1: `agentKernel`.
- Section 2: `stageCost`, `finiteStageCost`,
  `stageCost_empiricalMeasure`, `vectorKernel`, `finiteKernelFromVec_eq_of_empirical_eq`,
  `finiteTransitionKernel`.
- Section 2.2: `MinorizationAssumption`, `vectorKernel_apply_pi`.
- Section 2.3: `LipschitzRegularity`.
- Section 3.1: `infMeasureFlowMeasure`, `infMeasureFlow`,
  `infTransitionKernel`.

## Formalization Notes

None for the model definitions, kernels, and assumptions in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private theorem isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

private theorem measurable_prod_const_probabilityMeasure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] :
    Measurable (fun μ : ProbabilityMeasure α ↦
      μ.prod (⟨ν, inferInstance⟩ : ProbabilityMeasure β)) :=
  (ProbabilityMeasure.measurable_fun_prod.comp (measurable_id.prodMk measurable_const)).subtype_mk

/-! ### 1. Stage-Wise Cost Functions -/

section StageCost

variable {U X : Type*} [MetricSpace U] [MetricSpace X] [MeasurableSpace U] [MeasurableSpace X]

/-- Measure-valued stage-wise cost $k(\mu, \Theta) = \int_{U \times X} c(x, u, \mu)\,
\Theta(du, dx)$. -/
def stageCost (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) : ℝ :=
  ∫ z : U × X, c z.2 z.1 μ ∂((Θ : ProbabilityMeasure (U × X)) : Measure (U × X))

/-- Definitional formula for `stageCost`. -/
theorem stageCost_def (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ) :
    stageCost c = fun μ (Θ : TauCeti.WassersteinSpace 1 (U × X)) ↦
      ∫ z : U × X, c z.2 z.1 μ ∂((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)) := by
  rfl

/-- Evaluation formula for `stageCost`. -/
@[simp, grind =]
theorem stageCost_apply (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) :
    stageCost c μ Θ =
      ∫ z : U × X, c z.2 z.1 μ ∂((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)) := by
  rfl

/-- Empirical evaluation of `stageCost` (Eq. `cost_measure`): integrating $c$ against an
$N$-agent joint empirical measure equals $\frac{1}{N} \sum_{i=1}^N c(x^i, u^i, \mu)$. -/
theorem stageCost_empiricalMeasure {N : ℕ} [NeZero N] [BorelSpace U] [BorelSpace X]
    [SecondCountableTopology X] (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (μ : TauCeti.WassersteinSpace 1 X) (u : Fin N → U) (x : Fin N → X) :
    stageCost c μ (empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i))) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, c (x i) (u i) μ := by
  have : BorelSpace (U × X) := inferInstance
  have : T1Space (U × X) := inferInstance
  have : MeasurableSingletonClass (U × X) := inferInstance
  have hNtop : ((N : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne N))
  rw [stageCost_apply, coe_empiricalMeasureToWassersteinSpace,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun z : U × X ↦ c z.2 z.1 μ)
        (((N : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (u i, x i)) := fun i _ ↦
    (integrable_dirac (eNorm_lt_top)).smul_measure hNtop
  rw [integral_finsetSum_measure hint]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  rw [← Finset.mul_sum]

/-- Stage-wise cost restricted to the finite-population empirical simplices
$\mathcal{P}_N(X)$ and $\mathcal{P}_N(U \times X)$. -/
def finiteStageCost (N : ℕ) [NeZero N] [BorelSpace U] [BorelSpace X] [SecondCountableTopology X]
    (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (μ : ↥(empiricalSimplex N 1 X)) (Θ : ↥(empiricalSimplex N 1 (U × X))) : ℝ :=
  stageCost c μ.1 Θ.1

/-- Definitional formula for `finiteStageCost`. -/
theorem finiteStageCost_def (N : ℕ) [NeZero N] [BorelSpace U] [BorelSpace X]
    [SecondCountableTopology X] (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ) :
    finiteStageCost N c = fun μ Θ ↦ stageCost c μ.1 Θ.1 := by
  rfl

/-- Evaluation formula for `finiteStageCost`. -/
@[simp, grind =]
theorem finiteStageCost_apply (N : ℕ) [NeZero N] [BorelSpace U] [BorelSpace X]
    [SecondCountableTopology X] (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (μ : ↥(empiricalSimplex N 1 X)) (Θ : ↥(empiricalSimplex N 1 (U × X))) :
    finiteStageCost N c μ Θ = stageCost c μ.1 Θ.1 := by
  rfl

/-- Empirical evaluation of `finiteStageCost`. -/
theorem finiteStageCost_empiricalMeasure {N : ℕ} [NeZero N] [BorelSpace U] [BorelSpace X]
    [SecondCountableTopology X] (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (μ : ↥(empiricalSimplex N 1 X)) (u : Fin N → U) (x : Fin N → X) :
    finiteStageCost N c μ
        ⟨empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)),
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, c (x i) (u i) μ.1 :=
  stageCost_empiricalMeasure c μ.1 u x

end StageCost

/-! ### 2. Agent, Vector, Finite-Population, and Infinite-Population Kernels -/

section Kernels

/-- Single-agent conditional transition kernel $\mathcal{T}^{w^0}(\cdot \mid x, u, \mu)$ given
common noise realization $w^0$, pushing forward the idiosyncratic noise law `Pw`. -/
def agentKernel {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace W]
    (Pw : Measure W) (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (x : X) (u : U) (μ : TauCeti.WassersteinSpace 1 X) (w₀ : W₀) : Measure X :=
  Pw.map (fun w ↦ f x u μ w w₀)

/-- Definitional formula for `agentKernel`. -/
theorem agentKernel_def {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace W]
    (Pw : Measure W) (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X) :
    agentKernel Pw f = fun x u μ w₀ ↦ Pw.map (fun w ↦ f x u μ w w₀) := by
  rfl

/-- Evaluation formula for `agentKernel`. -/
@[simp, grind =]
theorem agentKernel_apply {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace W] (Pw : Measure W) (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (x : X) (u : U) (μ : TauCeti.WassersteinSpace 1 X) (w₀ : W₀) :
    agentKernel Pw f x u μ w₀ = Pw.map (fun w ↦ f x u μ w w₀) := by
  rfl

/-- `agentKernel Pw f x u μ w₀` is a probability measure whenever `Pw` is a probability measure
and `w ↦ f x u μ w w₀` is measurable. -/
theorem isProbabilityMeasure_agentKernel {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {x : X} {u : U} {μ : TauCeti.WassersteinSpace 1 X} {w₀ : W₀}
    (hf : Measurable (fun w ↦ f x u μ w w₀)) :
    IsProbabilityMeasure (agentKernel Pw f x u μ w₀) :=
  isProbabilityMeasure_map hf

/-- Vector state update map $\mathbf{x}_{t+1} = (f(x^i, u^i, \mu_{\mathbf{x}}, w^i, w^0))_i$
for $N$ agents. -/
def vectorNextState {N : ℕ} [NeZero N] {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (x : Fin N → X) (u : Fin N → U) (w : Fin N → W) (w₀ : W₀) : Fin N → X :=
  fun i ↦ f (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x) (w i) w₀

/-- Definitional formula for `vectorNextState`. -/
theorem vectorNextState_def {N : ℕ} [NeZero N] {X U W W₀ : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X) :
    vectorNextState (N := N) f =
      fun x u w w₀ i ↦ f (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x) (w i) w₀ := by
  rfl

/-- Coordinatewise evaluation of `vectorNextState`. -/
@[simp, grind =]
theorem vectorNextState_apply {N : ℕ} [NeZero N] {X U W W₀ : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (x : Fin N → X) (u : Fin N → U) (w : Fin N → W) (w₀ : W₀) (i : Fin N) :
    vectorNextState f x u w w₀ i =
      f (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x) (w i) w₀ := by
  rfl

private theorem measurable_vectorNextState_uncurry {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace W₀]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)) :
    Measurable (fun q : ((Fin N → X) × (Fin N → U)) × ((Fin N → W) × W₀) ↦
      vectorNextState f q.1.1 q.1.2 q.2.1 q.2.2) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  refine Measurable.of_eval fun i ↦ ?_
  simp only [vectorNextState_apply]
  have hμ : Measurable (fun q : ((Fin N → X) × (Fin N → U)) × ((Fin N → W) × W₀) ↦
      empiricalMeasureToWassersteinSpace 1 q.1.1) :=
    (measurable_empiricalMeasureToWassersteinSpace 1).comp measurable_fst.fst
  exact hf.comp
    ((((measurable_pi_apply i).comp measurable_fst.fst).prodMk
      (((measurable_pi_apply i).comp measurable_fst.snd).prodMk hμ)).prodMk
      (((measurable_pi_apply i).comp measurable_snd.fst).prodMk measurable_snd.snd))

/-- Measurability of the noise-to-vector-next-state map at fixed `(x, u)`. -/
theorem measurable_vectorNextState_noise {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace W₀]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)) (x : Fin N → X) (u : Fin N → U) :
    Measurable (fun nw : (Fin N → W) × W₀ ↦ vectorNextState f x u nw.1 nw.2) :=
  (measurable_vectorNextState_uncurry hf).comp
    ((measurable_const (a := (x, u))).prodMk measurable_id)

private def empSubtypeMap (N : ℕ) [NeZero N] {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : (Fin N → X) → ↥(empiricalSimplex N 1 X) :=
  fun x' ↦ ⟨empiricalMeasureToWassersteinSpace 1 x',
    empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x'⟩

private theorem measurable_empSubtypeMap (N : ℕ) [NeZero N] {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (empSubtypeMap N (X := X)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  exact (measurable_empiricalMeasureToWassersteinSpace 1).subtype_mk

section FiniteVectorKernels

variable {N : ℕ} [NeZero N] {X U W W₀ : Type*}
  [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace W₀]
  (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

/-- Transition kernel $P(\mathbf{dx}_1 \mid \mathbf{x}, \mathbf{u})$ of the $N$-agent vector
state process driven by i.i.d. idiosyncratic noise `Pw` and common noise `P0`. -/
def vectorKernel : ProbabilityTheory.Kernel ((Fin N → X) × (Fin N → U)) (Fin N → X) where
  toFun p := ((Measure.pi fun _ : Fin N ↦ Pw).prod P0).map
    (fun nw : (Fin N → W) × W₀ ↦ vectorNextState f p.1 p.2 nw.1 nw.2)
  measurable' := TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
    (measurable_vectorNextState_uncurry hf)

/-- Definitional formula for `vectorKernel`. -/
theorem vectorKernel_def :
    (vectorKernel (N := N) Pw P0 f hf : ((Fin N → X) × (Fin N → U)) → Measure (Fin N → X)) =
      fun p ↦ ((Measure.pi fun _ : Fin N ↦ Pw).prod P0).map
        (fun nw : (Fin N → W) × W₀ ↦ vectorNextState f p.1 p.2 nw.1 nw.2) := by
  rfl

/-- Evaluation formula for `vectorKernel`. -/
@[simp, grind =]
theorem vectorKernel_apply (x : Fin N → X) (u : Fin N → U) :
    vectorKernel Pw P0 f hf (x, u) = ((Measure.pi fun _ : Fin N ↦ Pw).prod P0).map
      (fun nw : (Fin N → W) × W₀ ↦ vectorNextState f x u nw.1 nw.2) := by
  rfl

/-- `vectorKernel Pw P0 f hf` is a Markov kernel. -/
instance isMarkovKernel_vectorKernel : IsMarkovKernel (vectorKernel (N := N) Pw P0 f hf) where
  isProbabilityMeasure p := isProbabilityMeasure_map (measurable_vectorNextState_noise hf p.1 p.2)

/-- Conditional product representation of `vectorKernel` on measurable rectangles (Eq. (2.8)):
given $w^0$, agents' next states are conditionally independent with marginals `agentKernel`. -/
theorem vectorKernel_apply_pi (x : Fin N → X) (u : Fin N → U)
    {E : Fin N → Set X} (hE : ∀ i, MeasurableSet (E i)) :
    vectorKernel Pw P0 f hf (x, u) (Set.pi Set.univ E) =
      ∫⁻ w₀, ∏ i : Fin N,
        agentKernel Pw f (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x) w₀ (E i) ∂P0 := by
  have hg := measurable_vectorNextState_noise hf x u
  have hrect : MeasurableSet (Set.pi Set.univ E) := MeasurableSet.univ_pi hE
  rw [vectorKernel_apply, Measure.map_apply hg hrect, Measure.prod_apply_symm (hg hrect)]
  refine lintegral_congr fun w₀ ↦ ?_
  have hpre : (fun w : Fin N → W ↦ (w, w₀)) ⁻¹'
      ((fun nw : (Fin N → W) × W₀ ↦ vectorNextState f x u nw.1 nw.2) ⁻¹' Set.pi Set.univ E) =
      Set.pi Set.univ fun i ↦
        (fun w : W ↦ f (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x) w w₀) ⁻¹' E i := by
    ext w; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfi : Measurable (fun w : W ↦
      f (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x) w w₀) :=
    hf.comp ((measurable_const (a := (x i, u i, empiricalMeasureToWassersteinSpace 1 x))).prodMk
      (measurable_id.prodMk (measurable_const (a := w₀))))
  rw [agentKernel_apply, Measure.map_apply hfi (hE i)]

/-- Pushforward kernel sending `(x, u)` to the law of the next empirical state distribution in
`↥(empiricalSimplex N 1 X)`. -/
def finiteKernelFromVec :
    ProbabilityTheory.Kernel ((Fin N → X) × (Fin N → U)) ↥(empiricalSimplex N 1 X) where
  toFun p := (vectorKernel Pw P0 f hf p).map (empSubtypeMap N)
  measurable' := (Measure.measurable_map _ (measurable_empSubtypeMap N)).comp
    (vectorKernel Pw P0 f hf).measurable

/-- Definitional formula for `finiteKernelFromVec`. -/
theorem finiteKernelFromVec_def :
    (finiteKernelFromVec (N := N) Pw P0 f hf :
        ((Fin N → X) × (Fin N → U)) → Measure ↥(empiricalSimplex N 1 X)) =
      fun p ↦ (vectorKernel Pw P0 f hf p).map (fun x' : Fin N → X ↦
        ⟨empiricalMeasureToWassersteinSpace 1 x',
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x'⟩) := by
  rfl

/-- Evaluation formula for `finiteKernelFromVec`. -/
@[simp, grind =]
theorem finiteKernelFromVec_apply (x : Fin N → X) (u : Fin N → U) :
    finiteKernelFromVec Pw P0 f hf (x, u) =
      (vectorKernel Pw P0 f hf (x, u)).map (fun x' : Fin N → X ↦
        ⟨empiricalMeasureToWassersteinSpace 1 x',
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x'⟩) := by
  rfl

/-- `finiteKernelFromVec Pw P0 f hf` is a Markov kernel. -/
instance isMarkovKernel_finiteKernelFromVec :
    IsMarkovKernel (finiteKernelFromVec (N := N) Pw P0 f hf) where
  isProbabilityMeasure _ := isProbabilityMeasure_map (measurable_empSubtypeMap N)

/-- Exchangeability of `finiteKernelFromVec`: permuting all agents synchronously leaves the next
empirical state distribution law invariant. -/
theorem finiteKernelFromVec_eq_of_perm (x : Fin N → X) (u : Fin N → U) (σ : Equiv.Perm (Fin N)) :
    finiteKernelFromVec Pw P0 f hf (x ∘ σ, u ∘ σ) = finiteKernelFromVec Pw P0 f hf (x, u) := by
  let Φ : (Fin N → W) ≃ᵐ (Fin N → W) := MeasurableEquiv.piCongrLeft (fun _ ↦ W) σ
  have hprod : MeasurePreserving (Prod.map Φ id)
      ((Measure.pi fun _ : Fin N ↦ Pw).prod P0) ((Measure.pi fun _ : Fin N ↦ Pw).prod P0) :=
    (measurePreserving_piCongrLeft (fun _ ↦ Pw) σ).prod (MeasurePreserving.id P0)
  have hμx : empiricalMeasureToWassersteinSpace 1 (x ∘ σ) =
      empiricalMeasureToWassersteinSpace 1 x := by
    apply TauCeti.WassersteinSpace.ext
    rw [coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace,
      TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ x]
  have hg1 : Measurable (fun nw : (Fin N → W) × W₀ ↦
      vectorNextState f (x ∘ σ) (u ∘ σ) nw.1 nw.2) :=
    measurable_vectorNextState_noise hf (x ∘ σ) (u ∘ σ)
  have hg2 : Measurable (fun nw : (Fin N → W) × W₀ ↦ vectorNextState f x u nw.1 nw.2) :=
    measurable_vectorNextState_noise hf x u
  have heq : ∀ nw : (Fin N → W) × W₀,
      empSubtypeMap N (vectorNextState f x u (Φ nw.1) nw.2) =
        empSubtypeMap N (vectorNextState f (x ∘ σ) (u ∘ σ) nw.1 nw.2) := fun nw ↦ by
    apply Subtype.ext
    apply TauCeti.WassersteinSpace.ext
    dsimp only [empSubtypeMap]
    rw [coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace,
      ← TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ
        (vectorNextState f x u (Φ nw.1) nw.2)]
    congr 1; funext i
    simp only [Function.comp_apply, vectorNextState_apply, hμx, Φ,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [finiteKernelFromVec_apply, finiteKernelFromVec_apply, vectorKernel_apply,
    vectorKernel_apply]
  change Measure.map (empSubtypeMap N) _ = Measure.map (empSubtypeMap N) _
  rw [Measure.map_map (measurable_empSubtypeMap N) hg1,
    Measure.map_map (measurable_empSubtypeMap N) hg2]
  conv_rhs =>
    rw [← hprod.map_eq, Measure.map_map ((measurable_empSubtypeMap N).comp hg2) hprod.measurable]
  exact Measure.map_congr (Filter.Eventually.of_forall fun nw ↦ (heq nw).symm)

section PolishU

variable [MetricSpace U] [PolishSpace U] [BorelSpace U]

/-- Empirical invariance of `finiteKernelFromVec`: any two state-action tuples sharing the same
joint empirical measure induce the same empirical transition law. -/
theorem finiteKernelFromVec_eq_of_empirical_eq {x x' : Fin N → X} {u u' : Fin N → U}
    (h : empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)) =
      empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u' i, x' i))) :
    finiteKernelFromVec Pw P0 f hf (x, u) = finiteKernelFromVec Pw P0 f hf (x', u') := by
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  obtain ⟨σ, hσ⟩ := (empiricalMeasureToWassersteinSpace_eq_iff_exists_perm
    (fun i ↦ (u i, x i)) (fun i ↦ (u' i, x' i))).1 h
  have hx : x ∘ σ = x' := funext fun i ↦ congrArg Prod.snd (hσ i)
  have hu : u ∘ σ = u' := funext fun i ↦ congrArg Prod.fst (hσ i)
  rw [← hx, ← hu]
  exact (finiteKernelFromVec_eq_of_perm Pw P0 f hf x u σ).symm

/-- Transition kernel $\eta^N(\cdot \mid \mu, \Theta)$ of the finite-population measure-valued
MDP on $\mathcal{P}_N(X)$ (Eq. `trans_measure`). -/
def finiteTransitionKernel :
    ProbabilityTheory.Kernel
      (↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)))
      ↥(empiricalSimplex N 1 X) where
  toFun p := finiteKernelFromVec Pw P0 f hf
    (fun i ↦ (empiricalRep N p.2 i).2, fun i ↦ (empiricalRep N p.2 i).1)
  measurable' := by
    have : BorelSpace (U × X) := inferInstance
    have : PolishSpace (U × X) := inferInstance
    have hrep : Measurable (fun p : ↥(empiricalSimplex N 1 X) ×
        ↥(empiricalSimplex N 1 (U × X)) ↦ empiricalRep N p.2) :=
      (measurable_empiricalRep (Y := U × X) N).comp measurable_snd
    have hvec : Measurable (fun p : ↥(empiricalSimplex N 1 X) ×
        ↥(empiricalSimplex N 1 (U × X)) ↦
        (fun i ↦ (empiricalRep N p.2 i).2, fun i ↦ (empiricalRep N p.2 i).1)) :=
      (Measurable.of_eval fun i ↦ measurable_snd.comp ((measurable_pi_apply i).comp hrep)).prodMk
        (Measurable.of_eval fun i ↦ measurable_fst.comp ((measurable_pi_apply i).comp hrep))
    exact (finiteKernelFromVec Pw P0 f hf).measurable.comp hvec

/-- Definitional formula for `finiteTransitionKernel`. -/
theorem finiteTransitionKernel_def :
    (finiteTransitionKernel (N := N) Pw P0 f hf :
        (↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X))) →
          Measure ↥(empiricalSimplex N 1 X)) =
      fun p ↦ finiteKernelFromVec Pw P0 f hf
        (fun i ↦ (empiricalRep N p.2 i).2, fun i ↦ (empiricalRep N p.2 i).1) := by
  rfl

/-- `finiteTransitionKernel Pw P0 f hf` is a Markov kernel. -/
instance isMarkovKernel_finiteTransitionKernel :
    IsMarkovKernel (finiteTransitionKernel (N := N) Pw P0 f hf) where
  isProbabilityMeasure _ := (isMarkovKernel_finiteKernelFromVec Pw P0 f hf).isProbabilityMeasure _

/-- `finiteTransitionKernel` agrees with `finiteKernelFromVec` on any `(x, u)` realizing
$\Theta$. -/
theorem finiteTransitionKernel_apply_eq
    (μ : ↥(empiricalSimplex N 1 X)) (Θ : ↥(empiricalSimplex N 1 (U × X)))
    {x : Fin N → X} {u : Fin N → U}
    (hΘ : empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)) = Θ.1) :
    finiteTransitionKernel Pw P0 f hf (μ, Θ) = finiteKernelFromVec Pw P0 f hf (x, u) := by
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  refine finiteKernelFromVec_eq_of_empirical_eq Pw P0 f hf ?_
  calc empiricalMeasureToWassersteinSpace 1
        (fun i ↦ ((empiricalRep N Θ i).1, (empiricalRep N Θ i).2))
      = empiricalMeasureToWassersteinSpace 1 (empiricalRep N Θ) := rfl
    _ = Θ.1 := empiricalMeasureToWassersteinSpace_empiricalRep N Θ
    _ = empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)) := hΘ.symm

/-- Integration formula for `finiteTransitionKernel` via any realizing tuple `(x, u)` of
$\Theta$. -/
theorem integral_finiteTransitionKernel_eq
    (μ : ↥(empiricalSimplex N 1 X)) (Θ : ↥(empiricalSimplex N 1 (U × X)))
    {x : Fin N → X} {u : Fin N → U}
    (hΘ : empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)) = Θ.1)
    {φ : ↥(empiricalSimplex N 1 X) → ℝ} (hφ : Measurable φ) :
    ∫ μ₁, φ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ) =
      ∫ nw : (Fin N → W) × W₀,
        φ ⟨empiricalMeasureToWassersteinSpace 1 (vectorNextState f x u nw.1 nw.2),
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩
        ∂((Measure.pi fun _ : Fin N ↦ Pw).prod P0) := by
  have hg := measurable_vectorNextState_noise hf x u
  rw [finiteTransitionKernel_apply_eq Pw P0 f hf μ Θ hΘ, finiteKernelFromVec_apply,
    vectorKernel_apply]
  change ∫ μ₁, φ μ₁ ∂(Measure.map (empSubtypeMap N) _) = _
  rw [Measure.map_map (measurable_empSubtypeMap N) hg]
  exact integral_map ((measurable_empSubtypeMap N).comp hg).aemeasurable hφ.aestronglyMeasurable

end PolishU

end FiniteVectorKernels

section InfiniteFlow

private theorem measurable_infFlowMap {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace W₀]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (w₀ : W₀) :
    Measurable (fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ q.2 w₀) :=
  hf.comp ((measurable_fst.snd.prodMk
    (measurable_fst.fst.prodMk (measurable_const (a := μ)))).prodMk
    (measurable_snd.prodMk (measurable_const (a := w₀))))

section FlowMeasure

variable {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X]
  [MetricSpace U] [MeasurableSpace U] [MeasurableSpace W]
  (Pw : Measure W) (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)

/-- Measure-valued infinite-population flow $F(\mu, \Theta, w^0) \in \mathcal{M}(X)$ pushing
forward $\Theta \otimes P_w$ along $(u, x, w) \mapsto f(x, u, \mu, w, w^0)$. -/
def infMeasureFlowMeasure (μ : TauCeti.WassersteinSpace 1 X)
    (Θ : TauCeti.WassersteinSpace 1 (U × X)) (w₀ : W₀) : Measure X :=
  (((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)).prod Pw).map
    (fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ q.2 w₀)

/-- Definitional formula for `infMeasureFlowMeasure`. -/
theorem infMeasureFlowMeasure_def :
    infMeasureFlowMeasure Pw f = fun μ (Θ : TauCeti.WassersteinSpace 1 (U × X)) w₀ ↦
      (((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)).prod Pw).map
        (fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ q.2 w₀) := by
  rfl

variable [IsProbabilityMeasure Pw] [MeasurableSpace W₀]

/-- `infMeasureFlowMeasure Pw f μ Θ w₀` is a probability measure. -/
theorem isProbabilityMeasure_infMeasureFlowMeasure
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) (w₀ : W₀) :
    IsProbabilityMeasure (infMeasureFlowMeasure Pw f μ Θ w₀) :=
  isProbabilityMeasure_map (measurable_infFlowMap hf μ w₀)

/-- Disintegration formula for `infMeasureFlowMeasure` (Eq. `inf_pop_meas_flow`):
$F(\mu, \Theta, w^0)(B) = \int \mathcal{T}^{w^0}(B \mid x, u, \mu)\,\Theta(du, dx)$. -/
theorem infMeasureFlowMeasure_apply
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) (w₀ : W₀)
    {s : Set X} (hs : MeasurableSet s) :
    infMeasureFlowMeasure Pw f μ Θ w₀ s =
      ∫⁻ z : U × X, agentKernel Pw f z.2 z.1 μ w₀ s
        ∂((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)) := by
  have hg := measurable_infFlowMap hf μ w₀
  rw [infMeasureFlowMeasure, Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
  refine lintegral_congr fun z ↦ ?_
  have hfz : Measurable (fun w : W ↦ f z.2 z.1 μ w w₀) :=
    hf.comp ((measurable_const (a := (z.2, z.1, μ))).prodMk
      (measurable_id.prodMk (measurable_const (a := w₀))))
  rw [agentKernel_apply, Measure.map_apply hfz hs]
  rfl

end FlowMeasure

section CompactFlow

variable {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace W₀]

/-- Infinite-population measure flow $F(\mu, \Theta, w^0) \in \mathcal{P}_1(X)$ on compact
metric Borel space `X`. -/
def infMeasureFlow (Pw : Measure W) [IsProbabilityMeasure Pw]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X))
    (w₀ : W₀) : TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.mk
    ⟨infMeasureFlowMeasure Pw f μ Θ w₀, isProbabilityMeasure_infMeasureFlowMeasure Pw f hf μ Θ w₀⟩
    (hasFiniteMoment_of_compactSpace ENNReal.one_ne_top _)

/-- Definitional formula for `infMeasureFlow`. -/
theorem infMeasureFlow_def (Pw : Measure W) [IsProbabilityMeasure Pw]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) (w₀ : W₀) :
    ((infMeasureFlow Pw f hf μ Θ w₀ : ProbabilityMeasure X) : Measure X) =
      infMeasureFlowMeasure Pw f μ Θ w₀ := by
  exact congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- Underlying probability measure of `infMeasureFlow`. -/
@[simp, grind =]
theorem coe_infMeasureFlow (Pw : Measure W) [IsProbabilityMeasure Pw]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) (w₀ : W₀) :
    ((infMeasureFlow Pw f hf μ Θ w₀ : ProbabilityMeasure X) : Measure X) =
      (((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)).prod Pw).map
        (fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ q.2 w₀) := by
  exact infMeasureFlow_def Pw f hf μ Θ w₀

/-- `infMeasureFlow` is jointly measurable in `(μ, Θ, w₀)`. -/
@[fun_prop]
theorem measurable_infMeasureFlow (Pw : Measure W) [IsProbabilityMeasure Pw]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)) :
    Measurable (fun p : (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X)) × W₀ ↦
      infMeasureFlow Pw f hf p.1.1 p.1.2 p.2) := by
  let g : (TauCeti.WassersteinSpace 1 X × W₀) → ((U × X) × W) → X :=
    fun r q ↦ f q.1.2 q.1.1 r.1 q.2 r.2
  have hg : Measurable (Function.uncurry g) :=
    hf.comp ((measurable_snd.fst.snd.prodMk
      (measurable_snd.fst.fst.prodMk measurable_fst.fst)).prodMk
      (measurable_snd.snd.prodMk measurable_fst.snd))
  have hmap : Measurable (fun p : (TauCeti.WassersteinSpace 1 X ×
        TauCeti.WassersteinSpace 1 (U × X)) × W₀ ↦
      ((p.1.2 : ProbabilityMeasure (U × X)).prod (⟨Pw, inferInstance⟩ : ProbabilityMeasure W)).map
        (g (p.1.1, p.2))) :=
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_map_of_measurable_uncurry hg).comp
      (((measurable_prod_const_probabilityMeasure Pw).comp
        (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp measurable_fst.snd)).prodMk
        (measurable_fst.fst.prodMk measurable_snd))
  have hmk : (fun p : (TauCeti.WassersteinSpace 1 X ×
        TauCeti.WassersteinSpace 1 (U × X)) × W₀ ↦
      infMeasureFlow Pw f hf p.1.1 p.1.2 p.2) = fun p ↦
      TauCeti.WassersteinSpace.mk
        (((p.1.2 : ProbabilityMeasure (U × X)).prod
          (⟨Pw, inferInstance⟩ : ProbabilityMeasure W)).map (g (p.1.1, p.2)))
        (hasFiniteMoment_of_compactSpace ENNReal.one_ne_top _) := by
    funext p
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    simp only [coe_infMeasureFlow, TauCeti.WassersteinSpace.coe_mk,
      ProbabilityMeasure.toMeasure_map, g]
    rfl
  rw [hmk]
  exact TauCeti.WassersteinSpace.measurable_mk hmap _

/-- Measurability of `infMeasureFlow Pw f hf μ Θ` in the common noise realization `w₀`. -/
theorem measurable_infMeasureFlow_apply (Pw : Measure W) [IsProbabilityMeasure Pw]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) :
    Measurable (infMeasureFlow Pw f hf μ Θ) :=
  (measurable_infMeasureFlow Pw f hf).comp ((measurable_const (a := (μ, Θ))).prodMk measurable_id)

section InfKernel

variable (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

/-- Transition kernel $\eta^\infty(\cdot \mid \mu, \Theta)$ of the infinite-population
measure-valued MDP on $\mathcal{P}_1(X)$ (Section 3.1). -/
def infTransitionKernel :
    ProbabilityTheory.Kernel
      (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X))
      (TauCeti.WassersteinSpace 1 X) where
  toFun p := P0.map (infMeasureFlow Pw f hf p.1 p.2)
  measurable' :=
    TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry (measurable_infMeasureFlow Pw f hf)

/-- Definitional formula for `infTransitionKernel`. -/
theorem infTransitionKernel_def :
    (infTransitionKernel Pw P0 f hf :
        (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X)) →
          Measure (TauCeti.WassersteinSpace 1 X)) =
      fun p ↦ P0.map (infMeasureFlow Pw f hf p.1 p.2) := by
  rfl

/-- Evaluation formula for `infTransitionKernel`. -/
@[simp, grind =]
theorem infTransitionKernel_apply
    (p : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X)) :
    infTransitionKernel Pw P0 f hf p = P0.map (infMeasureFlow Pw f hf p.1 p.2) := by
  rfl

/-- `infTransitionKernel Pw P0 f hf` is a Markov kernel. -/
instance isMarkovKernel_infTransitionKernel :
    IsMarkovKernel (infTransitionKernel Pw P0 f hf) where
  isProbabilityMeasure p := isProbabilityMeasure_map (measurable_infMeasureFlow_apply Pw hf p.1 p.2)

/-- Integration formula for `infTransitionKernel` in terms of `infMeasureFlow` and `P0`. -/
theorem integral_infTransitionKernel_eq
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X))
    {φ : TauCeti.WassersteinSpace 1 X → ℝ} (hφ : Measurable φ) :
    ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) =
      ∫ w₀, φ (infMeasureFlow Pw f hf μ Θ w₀) ∂P0 := by
  rw [infTransitionKernel_apply]
  exact integral_map (measurable_infMeasureFlow_apply Pw hf μ Θ).aemeasurable
    hφ.aestronglyMeasurable

end InfKernel

end CompactFlow

end InfiniteFlow

end Kernels

/-! ### 3. Minorization and Lipschitz Regularity Assumptions -/

section Assumptions

/-- **Assumption 1 (`main_assmp`)**: minorization condition for the single-agent kernel. There
exist a nontrivial measure $\pi$ on $X$ with $\pi(X) > 0$ and a measurable common-noise event
$B \subseteq W_0$ with $P_0(B) > 0$ such that $\mathcal{T}^{w^0}(\cdot \mid x, u, \mu) \ge \pi$
for all $x, u, \mu$ and $w^0 \in B$. -/
structure MinorizationAssumption {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace W] [MeasurableSpace W₀]
    (Pw : Measure W) (P0 : Measure W₀)
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (π : Measure X) (B : Set W₀) : Prop where
  pi_pos : 0 < π Set.univ
  B_meas : MeasurableSet B
  P0_B_pos : 0 < P0 B
  minorizes : ∀ x u μ w₀, w₀ ∈ B → π ≤ agentKernel Pw f x u μ w₀

namespace MinorizationAssumption

variable {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace W] [MeasurableSpace W₀] {Pw : Measure W} {P0 : Measure W₀}
  {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X} {π : Measure X} {B : Set W₀}

/-- Under `MinorizationAssumption`, the state space `X` is nonempty. -/
theorem nonempty_state (hMin : MinorizationAssumption Pw P0 f π B) : Nonempty X := by
  by_contra h
  have hempty : (Set.univ : Set X) = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ h ⟨x⟩
  exact hMin.pi_pos.ne' (by rw [hempty, measure_empty])

/-- Under `MinorizationAssumption`, $\pi(X) \le 1$ whenever `Pw` is a probability measure and `U`
is nonempty. -/
theorem pi_univ_le_one [IsProbabilityMeasure Pw] [Nonempty U]
    (hMin : MinorizationAssumption Pw P0 f π B) : π Set.univ ≤ 1 := by
  obtain ⟨x₀⟩ := hMin.nonempty_state
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hB : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hMin.P0_B_pos.ne' (by rw [h, measure_empty])
  obtain ⟨w₀, hw₀⟩ := hB
  let μ₀ : TauCeti.WassersteinSpace 1 X :=
    TauCeti.WassersteinSpace.mk ⟨Measure.dirac x₀, inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac 1 x₀)
  refine (hMin.minorizes x₀ u₀ μ₀ w₀ hw₀ Set.univ).trans ?_
  rw [agentKernel_apply]
  by_cases hm : AEMeasurable (fun w ↦ f x₀ u₀ μ₀ w w₀) Pw
  · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero Pw),
      measure_univ]

/-- Under `MinorizationAssumption`, $\pi$ is a finite measure. -/
theorem isFiniteMeasure [IsProbabilityMeasure Pw] [Nonempty U]
    (hMin : MinorizationAssumption Pw P0 f π B) : IsFiniteMeasure π :=
  ⟨hMin.pi_univ_le_one.trans_lt ENNReal.one_lt_top⟩

/-- Under `MinorizationAssumption`, $\pi$ is `SFinite`. -/
theorem sFinite [IsProbabilityMeasure Pw] [Nonempty U]
    (hMin : MinorizationAssumption Pw P0 f π B) : SFinite π :=
  have : IsFiniteMeasure π := hMin.isFiniteMeasure
  inferInstance

end MinorizationAssumption

/-- **Assumption 2 (`lip_reg`)**: compactness of `X` and `U`, uniform Lipschitz continuity of
$f$ in $(x, u, \mu)$ with $2 K_f < 1$, and Lipschitz continuity of $c$ with constant $K_c$. -/
structure LipschitzRegularity {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ) (Kf Kc : ℝ) : Prop where
  Kf_nonneg : 0 ≤ Kf
  two_mul_Kf_lt_one : 2 * Kf < 1
  f_lipschitz : ∀ x x' u u' μ μ' w w₀,
    dist (f x u μ w w₀) (f x' u' μ' w w₀) ≤ Kf * (dist x x' + dist u u' + dist μ μ')
  Kc_nonneg : 0 ≤ Kc
  c_lipschitz : ∀ x x' u u' μ μ',
    |c x u μ - c x' u' μ'| ≤ Kc * (dist x x' + dist u u' + dist μ μ')

end Assumptions

end Papers.arxiv_2309_11744
