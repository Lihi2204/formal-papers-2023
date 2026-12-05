module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Aritra Mitra, George J.
   Pappas, "Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
   Markovian Sampling", arXiv:2305.08104 (v1), https://arxiv.org/abs/2305.08104v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Channel, Quantization, Probability, and Elementary Bounds for QFedTD

Foundational definitions and analytic/probabilistic lemmas for quantized federated temporal
difference learning over Bernoulli erasure channels (`arXiv:2305.08104v1`):

1. **Unbiased quantizers**: definition, projections, and identity quantizer witness.
2. **Bernoulli erasure channels and multi-agent product laws**: erasure indicators, per-agent
   Bernoulli erasure measures, multi-agent quantization and erasure product measures, and
   zero-mean / variance-bound integration lemmas across independent agents.
3. **Infinite product splitting**: prefix–tail and prefix–step splits of `ℕ`-indexed infinite
   product probability measures.
4. **Hilbert-space and elementary recurrence inequalities**: norm-sum inequalities, Young's
   inequality, exponential and Bernoulli power bounds, and affine contraction recurrences.

## Main declarations

- `Papers.arxiv_2305_08104.IsUnbiasedQuantizer`, `isUnbiasedQuantizer_def`,
  `isUnbiasedQuantizer_iff`, `IsUnbiasedQuantizer.zeta_nonneg`,
  `IsUnbiasedQuantizer.measurable_uncurry`, `IsUnbiasedQuantizer.measurable_apply`,
  `IsUnbiasedQuantizer.memLp`, `IsUnbiasedQuantizer.integrable`,
  `IsUnbiasedQuantizer.integrable_sq_sub`, `IsUnbiasedQuantizer.unbiased`,
  `IsUnbiasedQuantizer.variance_bound`, `idQuantizer_isUnbiasedQuantizer`.
- `Papers.arxiv_2305_08104.bernoulliBool`, `bernoulliBool_def`,
  `instIsProbabilityMeasureBernoulliBool`, `erasureIndicator`, `erasureIndicator_def`,
  `erasureIndicator_true`, `erasureIndicator_false`, `erasureIndicator_nonneg`,
  `erasureIndicator_le_one`, `erasureIndicator_sq`,
  `integral_erasureIndicator_bernoulliBool`, `integral_erasureIndicator_sq_bernoulliBool`.
- `Papers.arxiv_2305_08104.agentQuantMeasure`, `agentQuantMeasure_def`,
  `agentQuantMeasure_apply`, `instIsProbabilityMeasureAgentQuantMeasure`,
  `agentQuantMeasure_map_eval`, `agentErasureMeasure`, `agentErasureMeasure_def`,
  `agentErasureMeasure_apply`, `instIsProbabilityMeasureAgentErasureMeasure`,
  `agentErasureMeasure_map_eval`.
- `integral_erasureIndicator_mul_agentErasureMeasure`,
  `integrable_sum_erasure_quant_sub`, `integral_sum_erasure_quant_sub_eq_zero`,
  `integral_inner_sum_erasure_quant_sub_eq_zero`,
  `integrable_norm_sum_erasure_quant_sub_sq`, `integral_norm_sum_erasure_quant_sub_sq_le`.
- `infinitePi_map_prefix_tail`, `infinitePi_map_prefix_eval`, `infinitePi_map_prefix_eval_tail`,
  `infinitePi_map_eval_ne`.
- `norm_sum_sq_le_card_mul_sum_norm_sq`, `norm_finset_sum_sq_le_card_mul_sum_norm_sq`,
  `norm_add_sq_le_two_mul`, `norm_sub_sq_le_two_mul`, `norm_add_three_sq_le_three_mul`,
  `two_mul_le_div_add_mul`, `one_add_pow_le_two`, `sum_one_add_pow_le_two_mul`,
  `one_sub_pow_le_exp`, `one_sub_pow_ge_one_sub_mul`, `affine_recurrence_bound`.

## Source correspondence

- `ExtendedTechnicalReport.tex` (`arXiv:2305.08104v1`):
  - , : `IsUnbiasedQuantizer` and its API.
  - , : `bernoulliBool`, `erasureIndicator`,
    `agentQuantMeasure`, `agentErasureMeasure`, and multi-agent integration lemmas.
  - , , , ,
    , : Hilbert-space and elementary recurrence inequalities.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2305_08104

/-! ### 1. Unbiased Quantizer -/

section UnbiasedQuantizer

/-- An unbiased randomized quantizer `Q` on `ℝ^m` with noise space `(Ωq, μq)` and variance
parameter `ζ ≥ 0`: `Q` is jointly measurable, square-integrable at every `x`, unbiased
(`∫ ω, Q x ω ∂μq = x`), and satisfies the relative variance bound
`∫ ω, ‖Q x ω - x‖ ^ 2 ∂μq ≤ ζ * ‖x‖ ^ 2`. -/
def IsUnbiasedQuantizer {m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)) (ζ : ℝ) : Prop :=
  0 ≤ ζ ∧ Measurable (Function.uncurry Q) ∧ (∀ x, MemLp (Q x) 2 μq) ∧
    (∀ x, ∫ ω, Q x ω ∂μq = x) ∧ (∀ x, ∫ ω, ‖Q x ω - x‖ ^ 2 ∂μq ≤ ζ * ‖x‖ ^ 2)

/-- Definitional expansion of `IsUnbiasedQuantizer`. -/
theorem isUnbiasedQuantizer_def {m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)) (ζ : ℝ) :
    IsUnbiasedQuantizer μq Q ζ =
      (0 ≤ ζ ∧ Measurable (Function.uncurry Q) ∧ (∀ x, MemLp (Q x) 2 μq) ∧
        (∀ x, ∫ ω, Q x ω ∂μq = x) ∧ (∀ x, ∫ ω, ‖Q x ω - x‖ ^ 2 ∂μq ≤ ζ * ‖x‖ ^ 2)) := rfl

/-- Characterization of `IsUnbiasedQuantizer`. -/
@[simp, grind =]
theorem isUnbiasedQuantizer_iff {m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)) (ζ : ℝ) :
    IsUnbiasedQuantizer μq Q ζ ↔
      0 ≤ ζ ∧ Measurable (Function.uncurry Q) ∧ (∀ x, MemLp (Q x) 2 μq) ∧
        (∀ x, ∫ ω, Q x ω ∂μq = x) ∧ (∀ x, ∫ ω, ‖Q x ω - x‖ ^ 2 ∂μq ≤ ζ * ‖x‖ ^ 2) :=
  Iff.rfl

section Projections

variable {m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
  {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}

/-- Nonnegativity of the variance parameter `ζ` of an unbiased quantizer. -/
theorem IsUnbiasedQuantizer.zeta_nonneg (hQ : IsUnbiasedQuantizer μq Q ζ) : 0 ≤ ζ :=
  hQ.1

/-- Joint measurability of `Function.uncurry Q` for an unbiased quantizer. -/
theorem IsUnbiasedQuantizer.measurable_uncurry (hQ : IsUnbiasedQuantizer μq Q ζ) :
    Measurable (Function.uncurry Q) :=
  hQ.2.1

/-- Coordinatewise measurability of `Q x` for an unbiased quantizer. -/
theorem IsUnbiasedQuantizer.measurable_apply (hQ : IsUnbiasedQuantizer μq Q ζ)
    (x : EuclideanSpace ℝ (Fin m)) : Measurable (Q x) :=
  hQ.measurable_uncurry.comp measurable_prodMk_left

/-- Square-integrability (`L²`) of `Q x` for an unbiased quantizer. -/
theorem IsUnbiasedQuantizer.memLp (hQ : IsUnbiasedQuantizer μq Q ζ)
    (x : EuclideanSpace ℝ (Fin m)) : MemLp (Q x) 2 μq :=
  hQ.2.2.1 x

/-- Integrability of `Q x` under a finite measure for an unbiased quantizer. -/
theorem IsUnbiasedQuantizer.integrable [IsFiniteMeasure μq] (hQ : IsUnbiasedQuantizer μq Q ζ)
    (x : EuclideanSpace ℝ (Fin m)) : Integrable (Q x) μq :=
  (hQ.memLp x).integrable one_le_two

/-- Integrability of `‖Q x ω - x‖ ^ 2` under a finite measure for an unbiased quantizer. -/
theorem IsUnbiasedQuantizer.integrable_sq_sub [IsFiniteMeasure μq]
    (hQ : IsUnbiasedQuantizer μq Q ζ) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ω ↦ ‖Q x ω - x‖ ^ 2) μq :=
  ((hQ.memLp x).sub (memLp_const x)).norm.integrable_sq

/-- Unbiasedness (`∫ ω, Q x ω ∂μq = x`) of an unbiased quantizer. -/
theorem IsUnbiasedQuantizer.unbiased (hQ : IsUnbiasedQuantizer μq Q ζ)
    (x : EuclideanSpace ℝ (Fin m)) : ∫ ω, Q x ω ∂μq = x :=
  hQ.2.2.2.1 x

/-- Relative second-moment bound (`∫ ω, ‖Q x ω - x‖ ^ 2 ∂μq ≤ ζ * ‖x‖ ^ 2`) of an unbiased
quantizer. -/
theorem IsUnbiasedQuantizer.variance_bound (hQ : IsUnbiasedQuantizer μq Q ζ)
    (x : EuclideanSpace ℝ (Fin m)) : ∫ ω, ‖Q x ω - x‖ ^ 2 ∂μq ≤ ζ * ‖x‖ ^ 2 :=
  hQ.2.2.2.2 x

end Projections

/-- The deterministic identity map `fun x _ ↦ x` is an unbiased quantizer with variance
parameter `ζ = 0` over any probability measure `μq`. -/
theorem idQuantizer_isUnbiasedQuantizer {m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    (μq : Measure Ωq) [IsProbabilityMeasure μq] :
    IsUnbiasedQuantizer (m := m) μq (fun x _ ↦ x) 0 := by
  refine ⟨le_rfl, measurable_fst, fun x ↦ memLp_const x, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp
  · simp

end UnbiasedQuantizer

/-! ### 2. Bernoulli Erasure Channel & Multi-Agent Product Measures -/

section ChannelAndMeasures

/-- Bernoulli probability measure on `Bool` returning `true` with probability `p ∈ [0, 1]` and
`false` with probability `1 - p`. -/
noncomputable def bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩

/-- Definitional expansion of `bernoulliBool`. -/
theorem bernoulliBool_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBool p hp0 hp1 = ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩ := rfl

/-- `bernoulliBool p hp0 hp1` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBool p hp0 hp1) := by
  rw [bernoulliBool_def]
  infer_instance

/-- Real-valued probability of `{true}` under `bernoulliBool p hp0 hp1`. -/
theorem bernoulliBool_real_singleton_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBool p hp0 hp1).real {true} = p := by
  rw [bernoulliBool_def, bernoulliMeasure_real_apply_of_mem_of_notMem ⟨p, hp0, hp1⟩
    (measurableSet_singleton true) rfl (by simp)]

/-- Real-valued probability of `{false}` under `bernoulliBool p hp0 hp1`. -/
theorem bernoulliBool_real_singleton_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBool p hp0 hp1).real {false} = 1 - p := by
  rw [bernoulliBool_def, bernoulliMeasure_real_apply_of_notMem_of_mem ⟨p, hp0, hp1⟩
    (measurableSet_singleton false) (by simp) rfl]

/-- Real-valued `{0, 1}` erasure indicator associated with a channel state `b : Bool`. -/
def erasureIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Definitional expansion of `erasureIndicator`. -/
theorem erasureIndicator_def (b : Bool) :
    erasureIndicator b = if b then 1 else 0 := rfl

/-- Evaluation of `erasureIndicator` on `true`. -/
@[simp, grind =]
theorem erasureIndicator_true : erasureIndicator true = 1 := rfl

/-- Evaluation of `erasureIndicator` on `false`. -/
@[simp, grind =]
theorem erasureIndicator_false : erasureIndicator false = 0 := rfl

/-- Nonnegativity of `erasureIndicator`. -/
theorem erasureIndicator_nonneg (b : Bool) : 0 ≤ erasureIndicator b := by
  cases b <;> simp

/-- Upper bound `erasureIndicator b ≤ 1`. -/
theorem erasureIndicator_le_one (b : Bool) : erasureIndicator b ≤ 1 := by
  cases b <;> simp

/-- Idempotency of `erasureIndicator`: `(erasureIndicator b) ^ 2 = erasureIndicator b`. -/
@[simp, grind =]
theorem erasureIndicator_sq (b : Bool) : erasureIndicator b ^ 2 = erasureIndicator b := by
  cases b <;> simp

/-- Expectation of `erasureIndicator` under `bernoulliBool p hp0 hp1` equals `p`. -/
theorem integral_erasureIndicator_bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ b, erasureIndicator b ∂bernoulliBool p hp0 hp1 = p := by
  rw [bernoulliBool_def, ProbabilityTheory.integral_bernoulliMeasure]
  simp

/-- Second moment of `erasureIndicator` under `bernoulliBool p hp0 hp1` equals `p`. -/
theorem integral_erasureIndicator_sq_bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ b, erasureIndicator b ^ 2 ∂bernoulliBool p hp0 hp1 = p := by
  simp_rw [erasureIndicator_sq]
  exact integral_erasureIndicator_bernoulliBool p hp0 hp1

/-- Product quantization noise measure across `N` independent agents. -/
noncomputable def agentQuantMeasure (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq]
    (μq : Measure Ωq) : Measure (Fin N → Ωq) :=
  Measure.infinitePi fun _ ↦ μq

/-- Definitional expansion of `agentQuantMeasure`. -/
theorem agentQuantMeasure_def (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq) :
    agentQuantMeasure N μq = Measure.infinitePi fun _ ↦ μq := rfl

/-- Set evaluation of `agentQuantMeasure` in terms of `Measure.infinitePi`. -/
theorem agentQuantMeasure_apply (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq)
    (s : Set (Fin N → Ωq)) :
    agentQuantMeasure N μq s = (Measure.infinitePi fun _ : Fin N ↦ μq) s := rfl

/-- `agentQuantMeasure N μq` is a probability measure whenever `μq` is. -/
instance instIsProbabilityMeasureAgentQuantMeasure (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq]
    (μq : Measure Ωq) [IsProbabilityMeasure μq] :
    IsProbabilityMeasure (agentQuantMeasure N μq) := by
  rw [agentQuantMeasure_def]
  infer_instance

/-- Marginal law of coordinate `i` under `agentQuantMeasure N μq`. -/
theorem agentQuantMeasure_map_eval (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq)
    [IsProbabilityMeasure μq] (i : Fin N) :
    (agentQuantMeasure N μq).map (fun u ↦ u i) = μq := by
  rw [agentQuantMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : Fin N ↦ μq) i

/-- Measure of a measurable cylinder box under `agentQuantMeasure N μq`. -/
theorem agentQuantMeasure_pi (N : ℕ) {Ωq : Type*} [MeasurableSpace Ωq] (μq : Measure Ωq)
    [IsProbabilityMeasure μq] {s : Finset (Fin N)} {t : Fin N → Set Ωq}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    agentQuantMeasure N μq (Set.pi s t) = ∏ i ∈ s, μq (t i) := by
  rw [agentQuantMeasure_def]
  exact Measure.infinitePi_pi (fun _ : Fin N ↦ μq) ht

/-- Product Bernoulli erasure measure across `N` independent agents with reception probability
`p ∈ [0, 1]`. -/
noncomputable def agentErasureMeasure (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (Fin N → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliBool p hp0 hp1

/-- Definitional expansion of `agentErasureMeasure`. -/
theorem agentErasureMeasure_def (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    agentErasureMeasure N p hp0 hp1 = Measure.infinitePi fun _ ↦ bernoulliBool p hp0 hp1 := rfl

/-- Set evaluation of `agentErasureMeasure` in terms of `Measure.infinitePi`. -/
theorem agentErasureMeasure_apply (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Set (Fin N → Bool)) :
    agentErasureMeasure N p hp0 hp1 s =
      (Measure.infinitePi fun _ : Fin N ↦ bernoulliBool p hp0 hp1) s := rfl

/-- `agentErasureMeasure N p hp0 hp1` is a probability measure. -/
instance instIsProbabilityMeasureAgentErasureMeasure (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : IsProbabilityMeasure (agentErasureMeasure N p hp0 hp1) := by
  rw [agentErasureMeasure_def]
  infer_instance

/-- Marginal law of agent `i`'s erasure bit under `agentErasureMeasure`. -/
theorem agentErasureMeasure_map_eval (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin N) :
    (agentErasureMeasure N p hp0 hp1).map (fun b ↦ b i) = bernoulliBool p hp0 hp1 := by
  rw [agentErasureMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : Fin N ↦ bernoulliBool p hp0 hp1) i

/-- Measure of a measurable cylinder box under `agentErasureMeasure`. -/
theorem agentErasureMeasure_pi (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s : Finset (Fin N)} {t : Fin N → Set Bool} (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    agentErasureMeasure N p hp0 hp1 (Set.pi s t) = ∏ i ∈ s, bernoulliBool p hp0 hp1 (t i) := by
  rw [agentErasureMeasure_def]
  exact Measure.infinitePi_pi (fun _ : Fin N ↦ bernoulliBool p hp0 hp1) ht

/-- Marginal first moment of `erasureIndicator (b i)` under `agentErasureMeasure`. -/
theorem integral_erasureIndicator_agentErasureMeasure {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin N) :
    ∫ b : Fin N → Bool, erasureIndicator (b i) ∂agentErasureMeasure N p hp0 hp1 = p := by
  have hmap := integral_map (μ := agentErasureMeasure N p hp0 hp1)
    (φ := fun b : Fin N → Bool ↦ b i) (measurable_pi_apply i).aemeasurable
    (f := erasureIndicator) (measurable_of_countable _).aestronglyMeasurable
  rw [agentErasureMeasure_map_eval] at hmap
  rw [← hmap, integral_erasureIndicator_bernoulliBool]

/-- Marginal second moment of `erasureIndicator (b i)` under `agentErasureMeasure`. -/
theorem integral_erasureIndicator_sq_agentErasureMeasure {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (i : Fin N) :
    ∫ b : Fin N → Bool, erasureIndicator (b i) ^ 2 ∂agentErasureMeasure N p hp0 hp1 = p := by
  simp_rw [erasureIndicator_sq]
  exact integral_erasureIndicator_agentErasureMeasure p hp0 hp1 i

/-- Cross-moment of two agents' erasure indicators under `agentErasureMeasure`: equals `p` when
`i = j` and `p ^ 2` when `i ≠ j`. -/
theorem integral_erasureIndicator_mul_agentErasureMeasure {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (i j : Fin N) :
    ∫ b : Fin N → Bool, erasureIndicator (b i) * erasureIndicator (b j)
      ∂agentErasureMeasure N p hp0 hp1 = if i = j then p else p ^ 2 := by
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hsq :
        (fun b : Fin N → Bool ↦ erasureIndicator (b i) * erasureIndicator (b i)) =
          fun b : Fin N → Bool ↦ erasureIndicator (b i) ^ 2 := by
      ext b
      simp [sq]
    rw [hsq, integral_erasureIndicator_sq_agentErasureMeasure]
  · simp only [hij, ite_false]
    have hind : IndepFun (fun b : Fin N → Bool ↦ erasureIndicator (b i))
        (fun b : Fin N → Bool ↦ erasureIndicator (b j)) (agentErasureMeasure N p hp0 hp1) := by
      have hi : iIndepFun (fun k (b : Fin N → Bool) ↦ b k) (agentErasureMeasure N p hp0 hp1) := by
        rw [agentErasureMeasure_def]
        exact TauCeti.Probability.iIndepFun_eval_infinitePi _
      exact (hi.indepFun hij).comp (measurable_of_countable erasureIndicator)
        (measurable_of_countable erasureIndicator)
    have hmul := hind.integral_fun_mul_eq_mul_integral
      ((measurable_of_countable erasureIndicator).comp (measurable_pi_apply i)
        |>.aestronglyMeasurable)
      ((measurable_of_countable erasureIndicator).comp (measurable_pi_apply j)
        |>.aestronglyMeasurable)
    rw [hmul, integral_erasureIndicator_agentErasureMeasure p hp0 hp1 i,
      integral_erasureIndicator_agentErasureMeasure p hp0 hp1 j, sq]

/-- Centered cross-moment of two agents' erasure indicators under `agentErasureMeasure`: equals
`p * (1 - p)` when `i = j` and `0` when `i ≠ j`. -/
theorem integral_erasureIndicator_sub_mul_agentErasureMeasure {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (i j : Fin N) :
    ∫ b : Fin N → Bool, (erasureIndicator (b i) - p) * (erasureIndicator (b j) - p)
      ∂agentErasureMeasure N p hp0 hp1 = if i = j then p * (1 - p) else 0 := by
  have hint_single (k : Fin N) :
      Integrable (fun b : Fin N → Bool ↦ erasureIndicator (b k))
        (agentErasureMeasure N p hp0 hp1) := by
    refine Integrable.of_bound
      ((measurable_of_countable erasureIndicator).comp (measurable_pi_apply k)
        |>.aestronglyMeasurable) 1 (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (erasureIndicator_nonneg _)]
    exact erasureIndicator_le_one _
  have hint_mul :
      Integrable (fun b : Fin N → Bool ↦ erasureIndicator (b i) * erasureIndicator (b j))
        (agentErasureMeasure N p hp0 hp1) := by
    refine Integrable.of_bound
      (((measurable_of_countable erasureIndicator).comp (measurable_pi_apply i)).mul
        ((measurable_of_countable erasureIndicator).comp (measurable_pi_apply j))
        |>.aestronglyMeasurable) 1 (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (erasureIndicator_nonneg _) (erasureIndicator_nonneg _))]
    nlinarith [erasureIndicator_nonneg (b i), erasureIndicator_le_one (b i),
      erasureIndicator_nonneg (b j), erasureIndicator_le_one (b j)]
  have hint_sub1 :
      Integrable (fun b : Fin N → Bool ↦
        erasureIndicator (b i) * erasureIndicator (b j) - p * erasureIndicator (b i))
        (agentErasureMeasure N p hp0 hp1) :=
    hint_mul.sub ((hint_single i).const_mul p)
  have hint_sub2 :
      Integrable (fun b : Fin N → Bool ↦
        erasureIndicator (b i) * erasureIndicator (b j) -
          p * erasureIndicator (b i) - p * erasureIndicator (b j))
        (agentErasureMeasure N p hp0 hp1) :=
    hint_sub1.sub ((hint_single j).const_mul p)
  have hexp :
      (fun b : Fin N → Bool ↦ (erasureIndicator (b i) - p) * (erasureIndicator (b j) - p)) =
        fun b : Fin N → Bool ↦
          erasureIndicator (b i) * erasureIndicator (b j) -
            p * erasureIndicator (b i) - p * erasureIndicator (b j) + p ^ 2 := by
    ext b
    ring
  rw [hexp, integral_add hint_sub2 (integrable_const _),
    integral_sub hint_sub1 ((hint_single j).const_mul p),
    integral_sub hint_mul ((hint_single i).const_mul p),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_erasureIndicator_mul_agentErasureMeasure,
    integral_erasureIndicator_agentErasureMeasure,
    integral_erasureIndicator_agentErasureMeasure]
  by_cases hij : i = j <;> simp [hij] <;> ring

private lemma memLp_agent_quant_sub {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (g : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    MemLp (fun u : Fin N → Ωq ↦ Q (g i) (u i) - g i) 2 (agentQuantMeasure N μq) := by
  have hsub : MemLp (fun w : Ωq ↦ Q (g i) w - g i) 2 μq :=
    (hQ.memLp (g i)).sub (memLp_const (g i))
  have hmeas : Measurable (fun w : Ωq ↦ Q (g i) w - g i) :=
    (hQ.measurable_apply (g i)).sub measurable_const
  rw [← agentQuantMeasure_map_eval N μq i] at hsub
  exact (memLp_map_measure_iff hmeas.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hsub

private lemma integrable_agent_erasure_quant_sub {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    Integrable (fun u : Fin N → Ωq ↦ erasureIndicator (b i) • (Q (g i) (u i) - g i))
      (agentQuantMeasure N μq) :=
  ((memLp_agent_quant_sub hQ g i).integrable one_le_two).smul (erasureIndicator (b i))

private lemma integral_agent_erasure_quant_sub_eq_zero {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    ∫ u : Fin N → Ωq, erasureIndicator (b i) • (Q (g i) (u i) - g i)
      ∂agentQuantMeasure N μq = 0 := by
  have hmeas : AEStronglyMeasurable (fun w : Ωq ↦ Q (g i) w - g i) μq :=
    ((hQ.measurable_apply (g i)).sub measurable_const).aestronglyMeasurable
  have hmap := integral_map (μ := agentQuantMeasure N μq)
    (φ := fun u : Fin N → Ωq ↦ u i) (measurable_pi_apply i).aemeasurable
    (f := fun w : Ωq ↦ Q (g i) w - g i) (by rw [agentQuantMeasure_map_eval]; exact hmeas)
  rw [agentQuantMeasure_map_eval] at hmap
  rw [integral_smul, ← hmap, integral_sub (hQ.integrable (g i)) (integrable_const (g i)),
    hQ.unbiased (g i), integral_const, probReal_univ, one_smul, sub_self, smul_zero]

/-- Integrability of the erasure-weighted sum of quantization errors across agents under
`agentQuantMeasure N μq`. -/
theorem integrable_sum_erasure_quant_sub {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    Integrable (fun u : Fin N → Ωq ↦ ∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i))
      (agentQuantMeasure N μq) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_agent_erasure_quant_sub hQ b g i

/-- The expected erasure-weighted sum of quantization errors vanishes under
`agentQuantMeasure N μq`. -/
theorem integral_sum_erasure_quant_sub_eq_zero {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    ∫ u : Fin N → Ωq, ∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i)
      ∂agentQuantMeasure N μq = 0 := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_agent_erasure_quant_sub hQ b g i]
  refine Finset.sum_eq_zero fun i _ ↦ integral_agent_erasure_quant_sub_eq_zero hQ b g i

/-- The inner product of a fixed vector `v` with the erasure-weighted sum of quantization errors
has zero expectation under `agentQuantMeasure N μq`. -/
theorem integral_inner_sum_erasure_quant_sub_eq_zero {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    ∫ u : Fin N → Ωq, ⟪v, ∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i)⟫_ℝ
      ∂agentQuantMeasure N μq = 0 := by
  have hint := integrable_sum_erasure_quant_sub hQ b g
  calc ∫ u : Fin N → Ωq, ⟪v, ∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i)⟫_ℝ
        ∂agentQuantMeasure N μq
      = ∫ u : Fin N → Ωq,
          innerSL ℝ v (∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i))
          ∂agentQuantMeasure N μq := by
        simp only [innerSL_apply_apply]
    _ = innerSL ℝ v
          (∫ u : Fin N → Ωq, ∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i)
            ∂agentQuantMeasure N μq) := ((innerSL ℝ v).integral_comp_comm hint)
    _ = 0 := by rw [integral_sum_erasure_quant_sub_eq_zero hQ b g, map_zero]

private lemma memLp_agent_erasure_quant_sub {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    MemLp (fun u : Fin N → Ωq ↦ erasureIndicator (b i) • (Q (g i) (u i) - g i)) 2
      (agentQuantMeasure N μq) :=
  (memLp_agent_quant_sub hQ g i).const_smul (erasureIndicator (b i))

/-- Integrability of the squared norm of the erasure-weighted sum of quantization errors under
`agentQuantMeasure N μq`. -/
theorem integrable_norm_sum_erasure_quant_sub_sq {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    Integrable
      (fun u : Fin N → Ωq ↦ ‖∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i)‖ ^ 2)
      (agentQuantMeasure N μq) := by
  have hmem : MemLp
      (fun u : Fin N → Ωq ↦ ∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i))
      2 (agentQuantMeasure N μq) :=
    memLp_finsetSum Finset.univ fun i _ ↦ memLp_agent_erasure_quant_sub hQ b g i
  exact hmem.norm.integrable_sq

private lemma integrable_inner_agent_erasure_quant_sub {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) (i j : Fin N) :
    Integrable
      (fun u : Fin N → Ωq ↦
        ⟪erasureIndicator (b i) • (Q (g i) (u i) - g i),
          erasureIndicator (b j) • (Q (g j) (u j) - g j)⟫_ℝ)
      (agentQuantMeasure N μq) := by
  let Ti : (Fin N → Ωq) → EuclideanSpace ℝ (Fin m) := fun u ↦
    erasureIndicator (b i) • (Q (g i) (u i) - g i)
  let Tj : (Fin N → Ωq) → EuclideanSpace ℝ (Fin m) := fun u ↦
    erasureIndicator (b j) • (Q (g j) (u j) - g j)
  have hmem_coord (k : Fin N) (r : Fin m) :
      MemLp (fun u : Fin N → Ωq ↦
        (erasureIndicator (b k) • (Q (g k) (u k) - g k)) r) 2 (agentQuantMeasure N μq) := by
    have hL : MemLp (fun u : Fin N → Ωq ↦
        (EuclideanSpace.proj (𝕜 := ℝ) r) (erasureIndicator (b k) • (Q (g k) (u k) - g k)))
        2 (agentQuantMeasure N μq) :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' (memLp_agent_erasure_quant_sub hQ b g k)
    simpa only [EuclideanSpace.coe_proj] using hL
  have hsum : (fun u : Fin N → Ωq ↦ ⟪Ti u, Tj u⟫_ℝ) =
      fun u : Fin N → Ωq ↦ ∑ r : Fin m, Tj u r * Ti u r := by
    ext u
    simp [PiLp.inner_apply]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun r _ ↦ (hmem_coord j r).integrable_mul (hmem_coord i r)

private lemma integral_inner_agent_erasure_quant_sub_of_ne {N m : ℕ} {Ωq : Type*}
    [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) {i j : Fin N} (hij : i ≠ j) :
    ∫ u : Fin N → Ωq,
      ⟪erasureIndicator (b i) • (Q (g i) (u i) - g i),
        erasureIndicator (b j) • (Q (g j) (u j) - g j)⟫_ℝ
      ∂agentQuantMeasure N μq = 0 := by
  let Ti : (Fin N → Ωq) → EuclideanSpace ℝ (Fin m) := fun u ↦
    erasureIndicator (b i) • (Q (g i) (u i) - g i)
  let Tj : (Fin N → Ωq) → EuclideanSpace ℝ (Fin m) := fun u ↦
    erasureIndicator (b j) • (Q (g j) (u j) - g j)
  have hi : iIndepFun (fun k (u : Fin N → Ωq) ↦ u k) (agentQuantMeasure N μq) := by
    rw [agentQuantMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hmeas_coord (k : Fin N) (r : Fin m) :
      Measurable (fun w : Ωq ↦ (erasureIndicator (b k) • (Q (g k) w - g k)) r) := by
    have hvec : Measurable (fun w : Ωq ↦ erasureIndicator (b k) • (Q (g k) w - g k)) :=
      ((hQ.measurable_apply (g k)).sub measurable_const).const_smul (erasureIndicator (b k))
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) r).continuous.measurable
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using hproj.comp hvec
  have hint_coord (k : Fin N) (r : Fin m) :
      ∫ u : Fin N → Ωq, (erasureIndicator (b k) • (Q (g k) (u k) - g k)) r
        ∂agentQuantMeasure N μq = 0 := by
    calc ∫ u : Fin N → Ωq, (erasureIndicator (b k) • (Q (g k) (u k) - g k)) r
          ∂agentQuantMeasure N μq
        = ∫ u : Fin N → Ωq, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) r)
            (erasureIndicator (b k) • (Q (g k) (u k) - g k)) ∂agentQuantMeasure N μq := by
          simp only [EuclideanSpace.coe_proj]
      _ = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) r)
            (∫ u : Fin N → Ωq, erasureIndicator (b k) • (Q (g k) (u k) - g k)
              ∂agentQuantMeasure N μq) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) r).integral_comp_comm
            (integrable_agent_erasure_quant_sub hQ b g k)
      _ = 0 := by rw [integral_agent_erasure_quant_sub_eq_zero hQ b g k, map_zero]
  have hsum : (fun u : Fin N → Ωq ↦ ⟪Ti u, Tj u⟫_ℝ) =
      fun u : Fin N → Ωq ↦ ∑ r : Fin m, Tj u r * Ti u r := by
    ext u
    simp [PiLp.inner_apply]
  have hterm_int (r : Fin m) :
      Integrable (fun u : Fin N → Ωq ↦ Tj u r * Ti u r) (agentQuantMeasure N μq) := by
    have hmem (k : Fin N) : MemLp (fun u : Fin N → Ωq ↦
        (erasureIndicator (b k) • (Q (g k) (u k) - g k)) r) 2 (agentQuantMeasure N μq) := by
      have hL := (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp'
        (memLp_agent_erasure_quant_sub hQ b g k)
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using hL
    exact (hmem j).integrable_mul (hmem i)
  rw [hsum, integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hind : IndepFun (fun u : Fin N → Ωq ↦ Tj u r) (fun u : Fin N → Ωq ↦ Ti u r)
      (agentQuantMeasure N μq) :=
    (hi.indepFun hij.symm).comp (hmeas_coord j r) (hmeas_coord i r)
  have hmul := hind.integral_fun_mul_eq_mul_integral
    ((hmeas_coord j r).comp (measurable_pi_apply j)).aestronglyMeasurable
    ((hmeas_coord i r).comp (measurable_pi_apply i)).aestronglyMeasurable
  rw [hmul, hint_coord j r, hint_coord i r, mul_zero]

/-- Variance bound for the erasure-weighted sum of quantization errors across independent agents:
`∫ u, ‖∑ i, erasureIndicator (b i) • (Q (g i) (u i) - g i)‖ ^ 2 ∂agentQuantMeasure N μq ≤`
`ζ * ∑ i, erasureIndicator (b i) ^ 2 * ‖g i‖ ^ 2`. -/
theorem integral_norm_sum_erasure_quant_sub_sq_le {N m : ℕ} {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (b : Fin N → Bool)
    (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    ∫ u : Fin N → Ωq, ‖∑ i : Fin N, erasureIndicator (b i) • (Q (g i) (u i) - g i)‖ ^ 2
      ∂agentQuantMeasure N μq ≤ ζ * ∑ i : Fin N, erasureIndicator (b i) ^ 2 * ‖g i‖ ^ 2 := by
  let T : Fin N → (Fin N → Ωq) → EuclideanSpace ℝ (Fin m) := fun i u ↦
    erasureIndicator (b i) • (Q (g i) (u i) - g i)
  have hexp :
      (fun u : Fin N → Ωq ↦ ‖∑ i : Fin N, T i u‖ ^ 2) =
        fun u : Fin N → Ωq ↦ ∑ i : Fin N, ∑ j : Fin N, ⟪T i u, T j u⟫_ℝ := by
    ext u
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hsum_int :
      (∫ u : Fin N → Ωq, ‖∑ i : Fin N, T i u‖ ^ 2 ∂agentQuantMeasure N μq) =
        ∑ i : Fin N, ∫ u : Fin N → Ωq, ‖T i u‖ ^ 2 ∂agentQuantMeasure N μq := by
    rw [hexp, integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_inner_agent_erasure_quant_sub hQ b g i j]
      rw [Finset.sum_eq_single i]
      · simp_rw [real_inner_self_eq_norm_sq]
        rfl
      · intro j _ hji
        exact integral_inner_agent_erasure_quant_sub_of_ne hQ b g hji.symm
      · intro hi_not
        exact absurd (Finset.mem_univ i) hi_not
    · intro i _
      exact integrable_finsetSum Finset.univ fun j _ ↦
        integrable_inner_agent_erasure_quant_sub hQ b g i j
  have hterm (i : Fin N) :
      ∫ u : Fin N → Ωq, ‖T i u‖ ^ 2 ∂agentQuantMeasure N μq ≤
        ζ * (erasureIndicator (b i) ^ 2 * ‖g i‖ ^ 2) := by
    have hnorm : (fun u : Fin N → Ωq ↦ ‖T i u‖ ^ 2) =
        fun u : Fin N → Ωq ↦ erasureIndicator (b i) ^ 2 * ‖Q (g i) (u i) - g i‖ ^ 2 := by
      ext u
      simp [T, norm_smul, mul_pow, sq_abs]
    have hmeas : AEStronglyMeasurable (fun w : Ωq ↦ ‖Q (g i) w - g i‖ ^ 2) μq :=
      (((hQ.measurable_apply (g i)).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    have hmap := integral_map (μ := agentQuantMeasure N μq)
      (φ := fun u : Fin N → Ωq ↦ u i) (measurable_pi_apply i).aemeasurable
      (f := fun w : Ωq ↦ ‖Q (g i) w - g i‖ ^ 2) (by rw [agentQuantMeasure_map_eval]; exact hmeas)
    rw [agentQuantMeasure_map_eval] at hmap
    rw [hnorm, integral_const_mul, ← hmap]
    calc erasureIndicator (b i) ^ 2 * ∫ w : Ωq, ‖Q (g i) w - g i‖ ^ 2 ∂μq
        ≤ erasureIndicator (b i) ^ 2 * (ζ * ‖g i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hQ.variance_bound (g i)) (sq_nonneg _)
      _ = ζ * (erasureIndicator (b i) ^ 2 * ‖g i‖ ^ 2) := by ring
  calc ∫ u : Fin N → Ωq, ‖∑ i : Fin N, T i u‖ ^ 2 ∂agentQuantMeasure N μq
      = ∑ i : Fin N, ∫ u : Fin N → Ωq, ‖T i u‖ ^ 2 ∂agentQuantMeasure N μq := hsum_int
    _ ≤ ∑ i : Fin N, ζ * (erasureIndicator (b i) ^ 2 * ‖g i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ζ * ∑ i : Fin N, erasureIndicator (b i) ^ 2 * ‖g i‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm

end ChannelAndMeasures

/-! ### 3. Infinite Product Splitting Helpers -/

section InfiniteProductSplitting

/-- Splitting an `ℕ`-indexed infinite product measure at step `k` into its finite prefix `Fin k`
and its shifted infinite tail `fun n ↦ P (k + n)`. -/
theorem infinitePi_map_prefix_tail {β : Type*} [MeasurableSpace β] (P : ℕ → Measure β)
    [∀ t, IsProbabilityMeasure (P t)] (k : ℕ) :
    (Measure.infinitePi P).map (fun x ↦ ((fun i : Fin k ↦ x i.1), (fun n : ℕ ↦ x (k + n)))) =
      ((Measure.infinitePi P).map fun x (i : Fin k) ↦ x i.1).prod
        (Measure.infinitePi fun n ↦ P (k + n)) := by
  have hg : Function.Injective (fun n : ℕ ↦ k + n) := fun _ _ h ↦ Nat.add_left_cancel h
  have hdisj : Disjoint (Set.range (fun i : Fin k ↦ i.1)) (Set.range (fun n : ℕ ↦ k + n)) := by
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨n, hn⟩
    dsimp only at hn
    have hi : (i : ℕ) < k := i.isLt
    omega
  exact TauCeti.Probability.infinitePi_map_pair_comp P hg hdisj

/-- Splitting an `ℕ`-indexed infinite product measure into its finite prefix `Fin k` and the
single coordinate at step `k`. -/
theorem infinitePi_map_prefix_eval {β : Type*} [MeasurableSpace β] (P : ℕ → Measure β)
    [∀ t, IsProbabilityMeasure (P t)] (k : ℕ) :
    (Measure.infinitePi P).map (fun x ↦ ((fun i : Fin k ↦ x i.1), x k)) =
      ((Measure.infinitePi P).map fun x (i : Fin k) ↦ x i.1).prod (P k) := by
  let proj : (Fin k → β) × (ℕ → β) → (Fin k → β) × β := Prod.map id (fun y ↦ y 0)
  have hsplit : (fun x : ℕ → β ↦ ((fun i : Fin k ↦ x i.1), x k)) =
      proj ∘ (fun x : ℕ → β ↦ ((fun i : Fin k ↦ x i.1), fun n : ℕ ↦ x (k + n))) := by
    ext x <;> simp [proj]
  have hpair : Measurable (fun x : ℕ → β ↦ ((fun i : Fin k ↦ x i.1), fun n : ℕ ↦ x (k + n))) :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun n ↦ measurable_pi_apply (k + n))
  have hproj : Measurable proj := measurable_id.prodMap (measurable_pi_apply 0)
  rw [hsplit, ← Measure.map_map hproj hpair, infinitePi_map_prefix_tail P k,
    ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id,
    Measure.infinitePi_map_eval (fun n ↦ P (k + n)) 0, Nat.add_zero]

/-- Splitting an `ℕ`-indexed infinite product measure at step `k` into its finite prefix `Fin k`,
the single coordinate at `k`, and the post-`k` tail `fun n ↦ P (k + 1 + n)`. -/
theorem infinitePi_map_prefix_eval_tail {β : Type*} [MeasurableSpace β] (P : ℕ → Measure β)
    [∀ t, IsProbabilityMeasure (P t)] (k : ℕ) :
    (Measure.infinitePi P).map
        (fun x ↦ ((fun i : Fin k ↦ x i.1), (x k, fun n : ℕ ↦ x (k + 1 + n)))) =
      ((Measure.infinitePi P).map fun x (i : Fin k) ↦ x i.1).prod
        ((P k).prod (Measure.infinitePi fun n ↦ P (k + 1 + n))) := by
  let splitTail : (ℕ → β) → β × (ℕ → β) := fun y ↦ (y 0, fun n : ℕ ↦ y (n + 1))
  let mapTail : (Fin k → β) × (ℕ → β) → (Fin k → β) × (β × (ℕ → β)) := Prod.map id splitTail
  have hsplit :
      (fun x : ℕ → β ↦ ((fun i : Fin k ↦ x i.1), (x k, fun n : ℕ ↦ x (k + 1 + n)))) =
        mapTail ∘ (fun x : ℕ → β ↦ ((fun i : Fin k ↦ x i.1), fun n : ℕ ↦ x (k + n))) := by
    ext x
    · rfl
    · simp [mapTail, splitTail]
    · simp only [Function.comp_apply, Prod.map_apply, mapTail, splitTail]
      congr 1
      omega
  have hpair : Measurable (fun x : ℕ → β ↦ ((fun i : Fin k ↦ x i.1), fun n : ℕ ↦ x (k + n))) :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun n ↦ measurable_pi_apply (k + n))
  have hsplitTail : Measurable splitTail :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1))
  have hmapTail : Measurable mapTail := measurable_id.prodMap hsplitTail
  have htailLaw :
      (Measure.infinitePi fun n ↦ P (k + n)).map splitTail =
        (P k).prod (Measure.infinitePi fun n ↦ P (k + 1 + n)) := by
    have hdisj :
        Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range (fun n : ℕ ↦ n + 1)) := by
      rw [Set.disjoint_left]
      rintro x ⟨_, rfl⟩ ⟨n, hn⟩
      dsimp only at hn
      omega
    have hcomp := TauCeti.Probability.infinitePi_map_pair_comp (fun n ↦ P (k + n))
      (e := fun _ : Unit ↦ (0 : ℕ)) (g := fun n : ℕ ↦ n + 1)
      (fun _ _ h ↦ Nat.succ.inj h) hdisj
    have hdrop : splitTail = Prod.map (fun f : Unit → β ↦ f ()) id ∘
        (fun y : ℕ → β ↦ (fun _ : Unit ↦ y 0, fun n ↦ y (n + 1))) := rfl
    have hdrop_meas : Measurable (Prod.map (fun f : Unit → β ↦ f ()) (id : (ℕ → β) → ℕ → β)) :=
      (measurable_pi_apply ()).prodMap measurable_id
    have hy_meas : Measurable (fun y : ℕ → β ↦ (fun _ : Unit ↦ y 0, fun n ↦ y (n + 1))) :=
      (Measurable.of_eval fun _ ↦ measurable_pi_apply 0).prodMk
        (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1))
    have hev : Measurable (fun f : Unit → β ↦ f ()) := measurable_pi_apply ()
    have hfst :
        ((Measure.infinitePi fun n ↦ P (k + n)).map (fun y (_ : Unit) ↦ y 0)).map
          (fun f : Unit → β ↦ f ()) = P k := by
      rw [Measure.map_map hev (Measurable.of_eval fun _ ↦ measurable_pi_apply 0)]
      have h0 : ((fun f : Unit → β ↦ f ()) ∘ fun (y : ℕ → β) (_ : Unit) ↦ y 0) =
          fun y ↦ y 0 := rfl
      rw [h0, Measure.infinitePi_map_eval (fun n ↦ P (k + n)) 0, Nat.add_zero]
    rw [hdrop, ← Measure.map_map hdrop_meas hy_meas, hcomp,
      ← Measure.map_prod_map _ _ hev measurable_id, Measure.map_id, hfst]
    congr 2
    ext n
    simp [Nat.add_comm, Nat.add_left_comm]
  rw [hsplit, ← Measure.map_map hmapTail hpair, infinitePi_map_prefix_tail P k,
    ← Measure.map_prod_map _ _ measurable_id hsplitTail, Measure.map_id, htailLaw]

/-- Splitting an arbitrary product probability measure at a single index `k : ι` into the
coordinate `x k` and all remaining coordinates `fun j : {j : ι // j ≠ k} ↦ x j`. -/
theorem infinitePi_map_eval_ne {ι β : Type*} [MeasurableSpace β] (P : ι → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] (k : ι) :
    (Measure.infinitePi P).map (fun x ↦ (x k, fun j : {j : ι // j ≠ k} ↦ x j)) =
      (P k).prod (Measure.infinitePi fun j : {j : ι // j ≠ k} ↦ P j) := by
  have hdisj : Disjoint (Set.range (fun _ : Unit ↦ k)) (Set.range (Subtype.val :
      {j : ι // j ≠ k} → ι)) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, rfl⟩ ⟨j, hj⟩
    dsimp only at hj
    exact j.2 hj
  have hcomp := TauCeti.Probability.infinitePi_map_pair_comp P
    (e := fun _ : Unit ↦ k) (g := (Subtype.val : {j : ι // j ≠ k} → ι))
    Subtype.val_injective hdisj
  have hsplit : (fun x : ι → β ↦ (x k, fun j : {j : ι // j ≠ k} ↦ x j)) =
      Prod.map (fun f : Unit → β ↦ f ()) id ∘
        (fun x : ι → β ↦ (fun _ : Unit ↦ x k, fun j : {j : ι // j ≠ k} ↦ x j)) := rfl
  have hdrop_meas : Measurable
      (Prod.map (fun f : Unit → β ↦ f ()) (id : ({j : ι // j ≠ k} → β) → _)) :=
    (measurable_pi_apply ()).prodMap measurable_id
  have hx_meas :
      Measurable (fun x : ι → β ↦ (fun _ : Unit ↦ x k, fun j : {j : ι // j ≠ k} ↦ x j)) :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply k).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
  have hev : Measurable (fun f : Unit → β ↦ f ()) := measurable_pi_apply ()
  have hfst : ((Measure.infinitePi P).map (fun x (_ : Unit) ↦ x k)).map
      (fun f : Unit → β ↦ f ()) = P k := by
    rw [Measure.map_map hev (Measurable.of_eval fun _ ↦ measurable_pi_apply k)]
    have hk : ((fun f : Unit → β ↦ f ()) ∘ fun (x : ι → β) (_ : Unit) ↦ x k) =
        fun x ↦ x k := rfl
    rw [hk, Measure.infinitePi_map_eval P k]
  rw [hsplit, ← Measure.map_map hdrop_meas hx_meas, hcomp,
    ← Measure.map_prod_map _ _ hev measurable_id, Measure.map_id, hfst]

end InfiniteProductSplitting

/-! ### 4. Hilbert-Space & Elementary Bounds -/

section HilbertAndElementaryBounds

/-- Cauchy–Schwarz bound for the squared norm of a `Finset` sum in any normed group. -/
theorem norm_finset_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have hsq : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖f i‖))

/-- Cauchy–Schwarz bound for the squared norm of a `Fin N` sum:
`‖∑ i : Fin N, f i‖ ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖f i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : Fin N → E) :
    ‖∑ i : Fin N, f i‖ ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖f i‖ ^ 2 := by
  simpa using norm_finset_sum_sq_le_card_mul_sum_norm_sq Finset.univ f

/-- Two-term squared-norm triangle inequality: `‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)`. -/
theorem norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Difference squared-norm triangle inequality: `‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)`. -/
theorem norm_sub_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul a (-b)

/-- Three-term squared-norm triangle inequality:
`‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2)`. -/
theorem norm_add_three_sq_le_three_mul {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- Young's inequality with parameter `η > 0`: `2 * x * y ≤ x ^ 2 / η + η * y ^ 2`. -/
theorem two_mul_le_div_add_mul {η x y : ℝ} (hη : 0 < η) :
    2 * x * y ≤ x ^ 2 / η + η * y ^ 2 := by
  have hsq : 0 ≤ (x - η * y) ^ 2 := sq_nonneg _
  rw [← sub_nonneg]
  have hid : x ^ 2 / η + η * y ^ 2 - 2 * x * y = (x - η * y) ^ 2 / η := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg hsq hη.le

/-- Exponential upper bound `(1 + c) ^ τ ≤ 2` whenever `0 ≤ c` and `(τ : ℝ) * c ≤ 1 / 4`. -/
theorem one_add_pow_le_two {c : ℝ} {τ : ℕ} (hc : 0 ≤ c) (hτc : (τ : ℝ) * c ≤ 1 / 4) :
    (1 + c) ^ τ ≤ 2 := by
  have h1c : 0 ≤ 1 + c := add_nonneg zero_le_one hc
  have hexp1 : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  have hpow : (1 + c) ^ τ ≤ Real.exp ((τ : ℝ) * c) := by
    calc (1 + c) ^ τ ≤ Real.exp c ^ τ := pow_le_pow_left₀ h1c hexp1 τ
      _ = Real.exp ((τ : ℝ) * c) := (Real.exp_nat_mul c τ).symm
  have hquarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have hpow4 : Real.exp (1 / 4 : ℝ) ^ 4 < 2 ^ 4 := by
      have he : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [he]
      exact Real.exp_one_lt_three.trans (by norm_num)
    exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by norm_num : 4 ≠ 0)).mp
      hpow4.le
  exact hpow.trans ((Real.exp_le_exp.mpr hτc).trans hquarter)

/-- Geometric sum upper bound `∑ l ∈ Finset.range τ, (1 + c) ^ l ≤ 2 * (τ : ℝ)` whenever `0 ≤ c`
and `(τ : ℝ) * c ≤ 1 / 4`. -/
theorem sum_one_add_pow_le_two_mul {c : ℝ} {τ : ℕ} (hc : 0 ≤ c) (hτc : (τ : ℝ) * c ≤ 1 / 4) :
    ∑ l ∈ Finset.range τ, (1 + c) ^ l ≤ 2 * (τ : ℝ) := by
  have hterm : ∀ l ∈ Finset.range τ, (1 + c) ^ l ≤ 2 := fun l hl ↦ by
    have hlt : (l : ℝ) ≤ (τ : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hl).le
    exact one_add_pow_le_two hc ((mul_le_mul_of_nonneg_right hlt hc).trans hτc)
  calc ∑ l ∈ Finset.range τ, (1 + c) ^ l ≤ ∑ _l ∈ Finset.range τ, (2 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = 2 * (τ : ℝ) := by simp [mul_comm]

/-- Exponential decay bound `(1 - r) ^ T ≤ Real.exp (-r * T)` for all `r ≤ 1` and `T : ℕ`. -/
theorem one_sub_pow_le_exp {r : ℝ} (hr1 : r ≤ 1) (T : ℕ) :
    (1 - r) ^ T ≤ Real.exp (-r * T) := by
  have hnonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hle : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  calc (1 - r) ^ T ≤ Real.exp (-r) ^ T := pow_le_pow_left₀ hnonneg hle T
    _ = Real.exp ((T : ℝ) * (-r)) := (Real.exp_nat_mul (-r) T).symm
    _ = Real.exp (-r * T) := by ring_nf

/-- Bernoulli's inequality in decay form: `1 - (k : ℝ) * α ≤ (1 - α) ^ k` for all `α ≤ 1`
and `k : ℕ`. -/
theorem one_sub_pow_ge_one_sub_mul {α : ℝ} (hα1 : α ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * α ≤ (1 - α) ^ k := by
  have hbound : -2 ≤ -α := by linarith
  simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hbound k

/-- Linear recurrence bound: if `0 < r ≤ 1`, `0 ≤ d`, and `u (j + 1) ≤ (1 - r) * u j + d` for all
`j ≥ k₀`, then `u k ≤ (1 - r) ^ (k - k₀) * u k₀ + d / r` for all `k ≥ k₀`. -/
theorem affine_recurrence_bound {u : ℕ → ℝ} {r d : ℝ} {k₀ k : ℕ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd : 0 ≤ d) (hstep : ∀ j, k₀ ≤ j → u (j + 1) ≤ (1 - r) * u j + d) (hk : k₀ ≤ k) :
    u k ≤ (1 - r) ^ (k - k₀) * u k₀ + d / r := by
  suffices h : ∀ m : ℕ, u (k₀ + m) ≤ (1 - r) ^ m * u k₀ + d / r by
    simpa [Nat.add_sub_of_le hk] using h (k - k₀)
  intro m
  induction m with
  | zero =>
    have hdiv : 0 ≤ d / r := div_nonneg hd hr0.le
    simp only [Nat.add_zero, pow_zero, one_mul]
    exact le_add_of_nonneg_right hdiv
  | succ m ih =>
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have hmul := mul_le_mul_of_nonneg_left ih h1r
    have hnext := hstep (k₀ + m) (Nat.le_add_right k₀ m)
    have hid : (1 - r) * ((1 - r) ^ m * u k₀ + d / r) + d =
        (1 - r) ^ (m + 1) * u k₀ + d / r := by
      have hrne : r ≠ 0 := hr0.ne'
      field_simp
      ring
    rw [← Nat.add_assoc]
    exact hnext.trans ((add_le_add hmul le_rfl).trans_eq hid)

end HilbertAndElementaryBounds

end Papers.arxiv_2305_08104
