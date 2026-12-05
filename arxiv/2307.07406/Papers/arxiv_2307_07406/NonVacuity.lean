module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2307_07406.FedAvgSystem
public import Papers.arxiv_2307_07406.NoisySGD

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Infinite-Product Non-Vacuity Witnesses for `Noisy-SGD` and `Noisy-FedAvg`

This module constructs genuine infinite-product probability (`MeasureTheory.Measure.infinitePi`)
models on the two-dimensional real Hilbert space `EuclideanSpace ℝ (Fin 2)` inhabiting
`NoisySGDSystem` and `NoisyFedAvgSystem` (`arXiv:2307.07406v1`, Sections II–IV) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), realizing local objectives and gradients from
sample-level `L`-smooth losses via `expectedSampleLoss` and `expectedSampleGrad`.

## Main declarations

* `Papers.arxiv_2307_07406.exists_nontrivial_noisySGDSystem`: two-dimensional infinite-product
  `NoisySGDSystem` on `EuclideanSpace ℝ (Fin 2)` whose objective and gradient arise from an
  `L`-smooth non-negative sample loss via `expectedSampleLoss` and `expectedSampleGrad`, with
  strictly positive initial suboptimality, strictly positive attained stochastic gradient variance,
  strictly active downlink and uplink channel noises at every step, and SNR-controlled schedules
  `U_sq t = 1 / (t + 1)` and `N_sq t = 1 / (t + 1) ^ 2` satisfying the hypotheses of
  `noisySGD_convergence` and `noisySGD_snr_control_rate`.
* `Papers.arxiv_2307_07406.exists_nontrivial_noisyFedAvgSystem`: multi-client (`n = 3`),
  partial-participation (`r = 2`), multi-local-step (`E = 2`) `NoisyFedAvgSystem` on
  `EuclideanSpace ℝ (Fin 2)` over an infinite-product probability space whose client objectives and
  stochastic gradient oracles arise from a single `2`-smooth sample loss `ℓ` via
  `expectedSampleLoss` and `expectedSampleGrad`, simultaneously exhibiting unbounded client
  gradient dissimilarity, strictly positive objective gap and stochastic gradient variance, strictly
  active two-dimensional channel noises across all rounds and clients, and joint satisfaction of the
  round-complexity and SNR-control variance schedules.

## Source correspondence

* Section II,
  and `\label{as-july27}`: sample-level smoothness, non-negativity, `expectedSampleLoss` and
  `expectedSampleGrad` realization, unbiased sample-gradient oracle, and causal channel-noise
  independence in `exists_nontrivial_noisySGDSystem` and `exists_nontrivial_noisyFedAvgSystem`.
* Section III-A, `\label{thm-noisy-SGD}` and unlabelled SNR corollary (`root_one_column.tex`,
  lines 454–456): `exists_nontrivial_noisySGDSystem`.
* Section III-B, Remark 1 (`\label{eq:f_n}`–`\label{eq:bcd-eg}`), and
  Section IV, `\label{coro-noisy-fedavg}` and `\label{sec:snr}` (`root_one_column.tex`,
  lines 639–643): `exists_nontrivial_noisyFedAvgSystem`.

## Formalization Notes

None.
-/

open Finset MeasureTheory ProbabilityTheory Filter

open scoped BigOperators RealInnerProductSpace ENNReal

namespace Papers.arxiv_2307_07406

public section

/-! ### Private two-dimensional Euclidean, Rademacher, and infinite-product helpers -/

private noncomputable def eVec0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def eVec1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • eVec0 + y • eVec1

private lemma vec2_zero : vec2 0 0 = 0 := by simp [vec2]

private lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  simp only [vec2, add_smul]; abel

private lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  simp only [vec2, sub_smul]; abel

private lemma norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : vec2 x y 0 = x := by simp [vec2, eVec0, eVec1]
  have h1 : vec2 x y 1 = y := by simp [vec2, eVec0, eVec1]
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private def rademacher (a : ℝ) (b : Bool) : ℝ := if b then a else -a

private lemma rademacher_sq (a : ℝ) (b : Bool) : (rademacher a b) ^ 2 = a ^ 2 := by
  cases b <;> simp [rademacher]

private noncomputable abbrev boolUnif : Measure Bool :=
  ProbabilityTheory.uniformOn (Set.univ : Set Bool)

private noncomputable abbrev pairUnif : Measure (Bool × Bool) :=
  boolUnif.prod boolUnif

private lemma boolUnif_real_singleton (b : Bool) : boolUnif.real {b} = (1 / 2 : ℝ) := by
  have h1 : boolUnif ({b} : Set Bool) = (1 : ℝ≥0∞) / 2 := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]; norm_num
  rw [measureReal_def, h1]; norm_num

private lemma integrable_of_finite_discrete {α E : Type*} [Finite α] [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (φ : α → E) :
    Integrable φ μ := by
  cases nonempty_fintype α
  refine (integrable_const (∑ a : α, ‖φ a‖)).mono'
    continuous_of_discreteTopology.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  exact Finset.single_le_sum (fun a _ ↦ norm_nonneg (φ a)) (Finset.mem_univ x)

private lemma memLp_two_of_finite_discrete {α E : Type*} [Finite α] [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (φ : α → E) :
    MemLp φ 2 μ := by
  cases nonempty_fintype α
  refine (memLp_const (∑ a : α, ‖φ a‖)).mono'
    continuous_of_discreteTopology.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  exact Finset.single_le_sum (fun a _ ↦ norm_nonneg (φ a)) (Finset.mem_univ x)

private lemma integral_boolUnif {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ b, φ b ∂boolUnif = (1 / 2 : ℝ) • (φ true + φ false) := by
  have hlhs : (∫ b, φ b ∂boolUnif) =
      ∫ b, (({true} : Set Bool).indicator (fun _ ↦ φ true) b +
        ({false} : Set Bool).indicator (fun _ ↦ φ false) b) ∂boolUnif :=
    congrArg (fun g ↦ ∫ b, g b ∂boolUnif) (funext fun b ↦ by cases b <;> simp)
  have hint_t : Integrable (({true} : Set Bool).indicator (fun _ ↦ φ true)) boolUnif :=
    (integrable_const (φ true)).indicator (measurableSet_singleton true)
  have hint_f : Integrable (({false} : Set Bool).indicator (fun _ ↦ φ false)) boolUnif :=
    (integrable_const (φ false)).indicator (measurableSet_singleton false)
  rw [hlhs, integral_add hint_t hint_f,
    integral_indicator_const (φ true) (measurableSet_singleton true),
    integral_indicator_const (φ false) (measurableSet_singleton false),
    boolUnif_real_singleton true, boolUnif_real_singleton false, ← smul_add]

private lemma integral_pairUnif {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool × Bool → E) :
    ∫ p, φ p ∂pairUnif =
      (1 / 4 : ℝ) •
        ((φ (true, true) + φ (true, false)) + (φ (false, true) + φ (false, false))) := by
  rw [integral_prod φ (integrable_of_finite_discrete φ)]
  simp_rw [integral_boolUnif]
  rw [← smul_add, smul_smul]
  norm_num

private noncomputable def radVec2 (a : ℝ) (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (rademacher a p.1) (rademacher a p.2)

private noncomputable def radVec2OfVar (v : ℝ) (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  radVec2 (Real.sqrt (v / 2)) p

private lemma measurable_radVec2OfVar (v : ℝ) : Measurable (radVec2OfVar v) :=
  continuous_of_discreteTopology.measurable

private lemma norm_radVec2OfVar_sq {v : ℝ} (hv : 0 ≤ v) (p : Bool × Bool) :
    ‖radVec2OfVar v p‖ ^ 2 = v := by
  rw [radVec2OfVar, radVec2, norm_vec2_sq, rademacher_sq, rademacher_sq,
    Real.sq_sqrt (by positivity)]
  ring

private lemma integral_radVec2_pairUnif (a : ℝ) : ∫ p, radVec2 a p ∂pairUnif = 0 := by
  rw [integral_pairUnif]
  dsimp only [radVec2, rademacher]
  simp only [↓reduceIte, Bool.false_eq_true, vec2_add]
  have hsum : vec2 ((a + a) + (-a + -a)) ((a + -a) + (a + -a)) = 0 := by
    convert vec2_zero <;> ring
  rw [hsum, smul_zero]

private lemma memLp_two_radVec2OfVar_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 ≤ v)
    {g : Ω → Bool × Bool} (hg : Measurable g) :
    MemLp (fun ω ↦ radVec2OfVar v (g ω)) 2 μ := by
  refine (memLp_const (Real.sqrt v)).mono'
    ((measurable_radVec2OfVar v).comp hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [← Real.sqrt_sq (norm_nonneg _), norm_radVec2OfVar_sq hv]

private lemma integral_radVec2OfVar_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (v : ℝ) {g : Ω → Bool × Bool} (hg : Measurable g) (hmap : μ.map g = pairUnif) :
    ∫ ω, radVec2OfVar v (g ω) ∂μ = 0 := by
  have hsm : StronglyMeasurable (radVec2OfVar v) :=
    continuous_of_discreteTopology.stronglyMeasurable
  calc ∫ ω, radVec2OfVar v (g ω) ∂μ
      = ∫ p, radVec2OfVar v p ∂(μ.map g) :=
        (integral_map hg.aemeasurable hsm.aestronglyMeasurable).symm
    _ = ∫ p, radVec2OfVar v p ∂pairUnif := by rw [hmap]
    _ = 0 := integral_radVec2_pairUnif (Real.sqrt (v / 2))

private lemma integral_norm_radVec2OfVar_sq_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : ℝ} (hv : 0 ≤ v) {g : Ω → Bool × Bool}
    (hg : Measurable g) (hmap : μ.map g = pairUnif) :
    ∫ ω, ‖radVec2OfVar v (g ω)‖ ^ 2 ∂μ = v := by
  have hsm : StronglyMeasurable (fun p : Bool × Bool ↦ ‖radVec2OfVar v p‖ ^ 2) :=
    continuous_of_discreteTopology.stronglyMeasurable
  calc ∫ ω, ‖radVec2OfVar v (g ω)‖ ^ 2 ∂μ
      = ∫ p, ‖radVec2OfVar v p‖ ^ 2 ∂(μ.map g) :=
        (integral_map hg.aemeasurable hsm.aestronglyMeasurable).symm
    _ = ∫ p, ‖radVec2OfVar v p‖ ^ 2 ∂pairUnif := by rw [hmap]
    _ = ∫ _p, v ∂pairUnif :=
        congrArg (fun f ↦ ∫ p, f p ∂pairUnif) (funext fun p ↦ norm_radVec2OfVar_sq hv p)
    _ = v := by rw [integral_const, probReal_univ, one_smul]

private lemma indepFun_compl_infinitePi {ι α : Type*} [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (S : Set ι) {φ : (S → α) → β} {ψ : ((Sᶜ : Set ι) → α) → γ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (fun i ↦ ω i.1)) (fun ω ↦ ψ (fun i ↦ ω i.1)) (Measure.infinitePi P) := by
  have hind : iIndepFun (fun i (ω : ι → α) ↦ ω i) (Measure.infinitePi P) :=
    iIndepFun_infinitePi (P := P) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  exact (hind.indepFun_set S Sᶜ disjoint_compl_right (fun i ↦ measurable_pi_apply i)).comp hφ hψ

private lemma indepFun_singleton_infinitePi {ι α : Type*} [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (i₀ : ι) {φ : α → β} {ψ : (({i₀}ᶜ : Set ι) → α) → γ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (ω i₀)) (fun ω ↦ ψ (fun i ↦ ω i.1)) (Measure.infinitePi P) := by
  let idx0 : ({i₀} : Set ι) := ⟨i₀, Set.mem_singleton i₀⟩
  exact indepFun_compl_infinitePi P {i₀} (φ := fun u ↦ φ (u idx0)) (ψ := ψ)
    (hφ.comp (measurable_pi_apply idx0)) hψ

private lemma indepFun_ne_infinitePi {ι α : Type*} [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {i j : ι} (hij : i ≠ j) {φ : α → β} {ψ : α → γ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (ω i)) (fun ω ↦ ψ (ω j)) (Measure.infinitePi P) := by
  have hind : iIndepFun (fun idx (ω : ι → α) ↦ ω idx) (Measure.infinitePi P) :=
    iIndepFun_infinitePi (P := P) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  exact (hind.indepFun hij).comp hφ hψ

/-! ### Private Hilbert-space quadratic smoothness and SNR telescoping bounds -/

private lemma hasLipschitzGrad_quad_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c L : ℝ} (hc : 0 ≤ c) (hcL : c ≤ L) (z : H) :
    TauCeti.HasLipschitzGrad L (fun w : H ↦ (c / 2) * ‖w - z‖ ^ 2) (fun w : H ↦ c • (w - z)) := by
  refine ⟨hc.trans hcL, fun w ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hδ : 0 < 2 * ε / (c + 1) := div_pos (by positivity) (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : H) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hadd : w + h - z = (w - z) + h := by abel
    have hrem : (c / 2) * ‖w + h - z‖ ^ 2 - (c / 2) * ‖w - z‖ ^ 2 -
          (innerSL ℝ (c • (w - z))) h = (c / 2) * ‖h‖ ^ 2 := by
      rw [hadd, norm_add_sq_real, innerSL_apply_apply, inner_smul_left]
      simp only [conj_trivial]; ring
    rw [hrem, Real.norm_of_nonneg (by positivity)]
    have hcoef : (c / 2) * ‖h‖ ≤ ε := by
      have h1 : ‖h‖ * (c + 1) < 2 * ε := (lt_div_iff₀ (by linarith : (0 : ℝ) < c + 1)).mp hh
      nlinarith [norm_nonneg h]
    calc (c / 2) * ‖h‖ ^ 2 = ((c / 2) * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg h)
  · have hsub : c • (x - z) - c • (y - z) = c • (x - y) := by rw [← smul_sub]; congr 1; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right hcL (norm_nonneg _)

private lemma avg_inv_succ_le_two_rpow_neg_half {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) ≤ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpt : ∀ t : ℕ, 1 / ((t : ℝ) + 1) ≤
      2 * (Real.sqrt ((t : ℝ) + 1) - Real.sqrt (t : ℝ)) := fun t ↦ by
    have hsq1 : Real.sqrt ((t : ℝ) + 1) ≤ (t : ℝ) + 1 := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (t : ℝ) + 1), Real.sqrt_nonneg ((t : ℝ) + 1)]
    have h1 : 1 / ((t : ℝ) + 1) ≤ 1 / Real.sqrt ((t : ℝ) + 1) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq1
    have hdiff : (Real.sqrt ((t : ℝ) + 1) + Real.sqrt (t : ℝ)) *
        (Real.sqrt ((t : ℝ) + 1) - Real.sqrt (t : ℝ)) = 1 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (t : ℝ) + 1),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)]
    have hsum_le : Real.sqrt ((t : ℝ) + 1) + Real.sqrt (t : ℝ) ≤ 2 * Real.sqrt ((t : ℝ) + 1) := by
      linarith [Real.sqrt_le_sqrt (by linarith : (t : ℝ) ≤ (t : ℝ) + 1)]
    refine h1.trans ((div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr ?_)
    nlinarith [sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith : (t : ℝ) ≤ (t : ℝ) + 1))]
  have hsum : ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) ≤ 2 * Real.sqrt (T : ℝ) := by
    calc ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1))
        ≤ ∑ t ∈ Finset.range T, 2 * (Real.sqrt ((t : ℝ) + 1) - Real.sqrt (t : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ hpt t
      _ = 2 * ∑ t ∈ Finset.range T, (Real.sqrt (((t + 1 : ℕ) : ℝ)) - Real.sqrt (t : ℝ)) := by
          rw [← Finset.mul_sum]
          exact congrArg (2 * ·) (Finset.sum_congr rfl fun t _ ↦ by push_cast; rfl)
      _ = 2 * Real.sqrt (T : ℝ) := by
          rw [Finset.sum_range_sub (fun t : ℕ ↦ Real.sqrt (t : ℝ)) T]; simp
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1))
      ≤ (T : ℝ)⁻¹ * (2 * Real.sqrt (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)
    _ = 2 * (Real.sqrt (T : ℝ))⁻¹ := by
        have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
        field_simp [hT_pos.ne', hsqrt_ne]
        linarith [Real.mul_self_sqrt hT_pos.le]
    _ = 2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT_pos.le]

private lemma avg_inv_succ_sq_le_two_rpow_neg_one {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1) ^ 2) ≤
      2 * (T : ℝ) ^ (-((1 / 2 : ℝ) + (1 / 2 : ℝ))) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpt : ∀ t : ℕ, 1 / ((t : ℝ) + 1) ^ 2 ≤
      2 / ((t : ℝ) + 1) - 2 / (((t + 1 : ℕ) : ℝ) + 1) := fun t ↦ by
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    push_cast
    rw [div_sub_div _ _ ht1.ne' (by positivity),
      div_le_div_iff₀ (sq_pos_of_pos ht1) (by positivity)]
    nlinarith
  have hsum : ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1) ^ 2) ≤ 2 := by
    calc ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1) ^ 2)
        ≤ ∑ t ∈ Finset.range T, (2 / ((t : ℝ) + 1) - 2 / (((t + 1 : ℕ) : ℝ) + 1)) :=
          Finset.sum_le_sum fun t _ ↦ hpt t
      _ = 2 - 2 / ((T : ℝ) + 1) := by
          rw [Finset.sum_range_sub' (fun t : ℕ ↦ 2 / ((t : ℝ) + 1)) T]; norm_num
      _ ≤ 2 := by linarith [show 0 ≤ 2 / ((T : ℝ) + 1) by positivity]
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1) ^ 2)
      ≤ (T : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)
    _ = 2 * (T : ℝ) ^ (-((1 / 2 : ℝ) + (1 / 2 : ℝ))) := by
        rw [show -((1 / 2 : ℝ) + (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; ring

/-! ### Part 1: Two-dimensional infinite-product `NoisySGDSystem` witness -/

private abbrev SGDIdx : Type := ℕ × Fin 3

private noncomputable abbrev sgdMeasure : Measure (SGDIdx → Bool × Bool) :=
  Measure.infinitePi (fun _ : SGDIdx ↦ pairUnif)

private noncomputable def sgdSampleLoss (ξ : Bool × Bool) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖w - radVec2OfVar 1 ξ‖ ^ 2

private noncomputable def sgdSampleGrad (ξ : Bool × Bool)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 : ℝ) • (w - radVec2OfVar 1 ξ)

private lemma hasLipschitzGrad_sgdSampleLoss (ξ : Bool × Bool) :
    TauCeti.HasLipschitzGrad 1 (sgdSampleLoss ξ) (sgdSampleGrad ξ) :=
  hasLipschitzGrad_quad_sub (by norm_num) le_rfl (radVec2OfVar 1 ξ)

private lemma sum_radVec2OfVar_one :
    (radVec2OfVar 1 (true, true) + radVec2OfVar 1 (true, false)) +
      (radVec2OfVar 1 (false, true) + radVec2OfVar 1 (false, false)) = 0 := by
  have hint := integral_radVec2_pairUnif (Real.sqrt (1 / 2))
  rw [integral_pairUnif] at hint
  exact (smul_eq_zero.mp hint).resolve_left (by norm_num)

private lemma expectedSampleLoss_sgdSampleLoss (w : EuclideanSpace ℝ (Fin 2)) :
    expectedSampleLoss pairUnif sgdSampleLoss w = (1 / 2 : ℝ) * ‖w‖ ^ 2 + 1 / 2 := by
  rw [expectedSampleLoss_apply, integral_pairUnif]
  have hexp : ∀ p : Bool × Bool, sgdSampleLoss p w =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - ⟪w, radVec2OfVar 1 p⟫ + 1 / 2 := fun p ↦ by
    dsimp only [sgdSampleLoss]; rw [norm_sub_sq_real, norm_radVec2OfVar_sq zero_le_one]; ring
  rw [hexp, hexp, hexp, hexp]
  have hinner_zero : (⟪w, radVec2OfVar 1 (true, true)⟫ + ⟪w, radVec2OfVar 1 (true, false)⟫) +
      (⟪w, radVec2OfVar 1 (false, true)⟫ + ⟪w, radVec2OfVar 1 (false, false)⟫) = 0 := by
    rw [← inner_add_right, ← inner_add_right, ← inner_add_right, sum_radVec2OfVar_one,
      inner_zero_right]
  simp only [smul_eq_mul]; linarith

private lemma expectedSampleGrad_sgdSampleGrad (w : EuclideanSpace ℝ (Fin 2)) :
    expectedSampleGrad pairUnif sgdSampleGrad w = w := by
  rw [expectedSampleGrad_apply, integral_pairUnif]
  simp only [sgdSampleGrad, one_smul]
  have h4w : (4 : ℝ) • w = (w + w) + (w + w) := by
    rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num, add_smul, add_smul, one_smul]
  have hrew : ((w - radVec2OfVar 1 (true, true) + (w - radVec2OfVar 1 (true, false))) +
        (w - radVec2OfVar 1 (false, true) + (w - radVec2OfVar 1 (false, false)))) =
      (4 : ℝ) • w - ((radVec2OfVar 1 (true, true) + radVec2OfVar 1 (true, false)) +
        (radVec2OfVar 1 (false, true) + radVec2OfVar 1 (false, false))) := by
    rw [h4w]; abel
  rw [hrew, sum_radVec2OfVar_one, sub_zero, smul_smul]; norm_num

private lemma integral_sgdSampleGrad_var (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ ξ, ‖sgdSampleGrad ξ w - expectedSampleGrad pairUnif sgdSampleGrad w‖ ^ 2 ∂pairUnif = 1 := by
  rw [expectedSampleGrad_sgdSampleGrad]
  have hpt : (fun ξ : Bool × Bool ↦ ‖sgdSampleGrad ξ w - w‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext ξ; simp only [sgdSampleGrad, one_smul, sub_sub_cancel_left, norm_neg]
    exact norm_radVec2OfVar_sq zero_le_one ξ
  rw [hpt, integral_const, probReal_univ, one_smul]

private noncomputable def sgdHistEntry {S : Set SGDIdx} (s : ℕ)
    (h0 : (s, 0) ∈ S) (h1 : (s, 1) ∈ S) (h2 : (s, 2) ∈ S) (u : S → Bool × Bool) :
    (Bool × Bool) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (u ⟨(s, 0), h0⟩,
   radVec2OfVar (1 / ((s : ℝ) + 1) ^ 2) (u ⟨(s, 1), h1⟩),
   radVec2OfVar (1 / ((s : ℝ) + 1)) (u ⟨(s, 2), h2⟩))

private lemma measurable_sgdHistEntry {S : Set SGDIdx} (s : ℕ)
    (h0 : (s, 0) ∈ S) (h1 : (s, 1) ∈ S) (h2 : (s, 2) ∈ S) :
    Measurable (sgdHistEntry s h0 h1 h2) :=
  (measurable_pi_apply _).prodMk
    (((measurable_radVec2OfVar _).comp (measurable_pi_apply _)).prodMk
      ((measurable_radVec2OfVar _).comp (measurable_pi_apply _)))

private noncomputable def concreteNoisySGDSystem2D :
    NoisySGDSystem (SGDIdx → Bool × Bool) (Bool × Bool) (EuclideanSpace ℝ (Fin 2)) sgdMeasure where
  f := expectedSampleLoss pairUnif sgdSampleLoss
  gradF := expectedSampleGrad pairUnif sgdSampleGrad
  L := 1
  hL := zero_lt_one
  hSmooth := hasLipschitzGrad_expectedSampleLoss pairUnif zero_le_one
    hasLipschitzGrad_sgdSampleLoss
    (fun w ↦ integrable_of_finite_discrete (fun ξ ↦ sgdSampleLoss ξ w))
    (fun w ↦ integrable_of_finite_discrete (fun ξ ↦ sgdSampleGrad ξ w))
  fStar := 1 / 2
  hfStar w := by
    rw [expectedSampleLoss_sgdSampleLoss]; linarith [show 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 by positivity]
  gStoch w ξ := sgdSampleGrad ξ w
  hgStoch_meas :=
    ((continuous_fst.sub
      (continuous_of_discreteTopology.comp continuous_snd)).const_smul (1 : ℝ)).stronglyMeasurable
  σ := 1
  hσ := zero_le_one
  batch t ω := ω (t, 0)
  hBatch_meas t := measurable_pi_apply (t, 0)
  hgStoch_L2 t _ := by rw [Measure.infinitePi_map_eval]; exact memLp_two_of_finite_discrete _
  hgStoch_unbiased t _ := by rw [Measure.infinitePi_map_eval, expectedSampleGrad_apply]
  hgStoch_var t w := by rw [Measure.infinitePi_map_eval, integral_sgdSampleGrad_var]; norm_num
  ν t ω := radVec2OfVar (1 / ((t : ℝ) + 1) ^ 2) (ω (t, 1))
  hν_meas t := (measurable_radVec2OfVar _).comp (measurable_pi_apply (t, 1))
  hν_L2 t := memLp_two_radVec2OfVar_comp (by positivity) (measurable_pi_apply (t, 1))
  hν_mean t := integral_radVec2OfVar_of_map_eq _ (measurable_pi_apply (t, 1))
    (Measure.infinitePi_map_eval _ (t, 1))
  N_sq t := 1 / ((t : ℝ) + 1) ^ 2
  hN_sq t := by positivity
  hν_var t := (integral_norm_radVec2OfVar_sq_of_map_eq (by positivity) (measurable_pi_apply (t, 1))
    (Measure.infinitePi_map_eval _ (t, 1))).le
  e t ω := radVec2OfVar (1 / ((t : ℝ) + 1)) (ω (t, 2))
  he_meas t := (measurable_radVec2OfVar _).comp (measurable_pi_apply (t, 2))
  he_L2 t := memLp_two_radVec2OfVar_comp (by positivity) (measurable_pi_apply (t, 2))
  he_mean t := integral_radVec2OfVar_of_map_eq _ (measurable_pi_apply (t, 2))
    (Measure.infinitePi_map_eval _ (t, 2))
  U_sq t := 1 / ((t : ℝ) + 1)
  hU_sq t := by positivity
  he_var t := (integral_norm_radVec2OfVar_sq_of_map_eq (by positivity) (measurable_pi_apply (t, 2))
    (Measure.infinitePi_map_eval _ (t, 2))).le
  w0 := vec2 1 1
  he_indep t := by
    have hs : ∀ (s : Fin t) (c : Fin 3), ((s.1, c) : SGDIdx) ∈ ({(t, (2 : Fin 3))}ᶜ : Set SGDIdx) :=
      fun s _ h ↦ Nat.ne_of_lt s.2 (Prod.ext_iff.mp h).1
    have ht1 : ((t, (1 : Fin 3)) : SGDIdx) ∈ ({(t, (2 : Fin 3))}ᶜ : Set SGDIdx) :=
      fun h ↦ absurd (congrArg Fin.val (Prod.ext_iff.mp h).2) (by norm_num)
    have ht0 : ((t, (0 : Fin 3)) : SGDIdx) ∈ ({(t, (2 : Fin 3))}ᶜ : Set SGDIdx) :=
      fun h ↦ absurd (congrArg Fin.val (Prod.ext_iff.mp h).2) (by norm_num)
    exact indepFun_singleton_infinitePi (fun _ : SGDIdx ↦ pairUnif) (t, 2)
      (φ := radVec2OfVar (1 / ((t : ℝ) + 1)))
      (ψ := fun u ↦ ((fun s : Fin t ↦ sgdHistEntry s.1 (hs s 0) (hs s 1) (hs s 2) u),
        radVec2OfVar (1 / ((t : ℝ) + 1) ^ 2) (u ⟨(t, 1), ht1⟩), u ⟨(t, 0), ht0⟩))
      (measurable_radVec2OfVar _)
      ((Measurable.of_eval fun (s : Fin t) ↦ measurable_sgdHistEntry s.1 _ _ _).prodMk
        (((measurable_radVec2OfVar _).comp (measurable_pi_apply _)).prodMk (measurable_pi_apply _)))
  hBatch_indep t := by
    have hs : ∀ (s : Fin t) (c : Fin 3), ((s.1, c) : SGDIdx) ∈ ({(t, (0 : Fin 3))}ᶜ : Set SGDIdx) :=
      fun s _ h ↦ Nat.ne_of_lt s.2 (Prod.ext_iff.mp h).1
    have ht1 : ((t, (1 : Fin 3)) : SGDIdx) ∈ ({(t, (0 : Fin 3))}ᶜ : Set SGDIdx) :=
      fun h ↦ absurd (congrArg Fin.val (Prod.ext_iff.mp h).2) (by norm_num)
    exact indepFun_singleton_infinitePi (fun _ : SGDIdx ↦ pairUnif) (t, 0) (φ := id)
      (ψ := fun u ↦ ((fun s : Fin t ↦ sgdHistEntry s.1 (hs s 0) (hs s 1) (hs s 2) u),
        radVec2OfVar (1 / ((t : ℝ) + 1) ^ 2) (u ⟨(t, 1), ht1⟩)))
      measurable_id
      ((Measurable.of_eval fun (s : Fin t) ↦ measurable_sgdHistEntry s.1 _ _ _).prodMk
        ((measurable_radVec2OfVar _).comp (measurable_pi_apply _)))
  hν_indep t := by
    have hs : ∀ (s : Fin t) (c : Fin 3), ((s.1, c) : SGDIdx) ∈ ({(t, (1 : Fin 3))}ᶜ : Set SGDIdx) :=
      fun s _ h ↦ Nat.ne_of_lt s.2 (Prod.ext_iff.mp h).1
    exact indepFun_singleton_infinitePi (fun _ : SGDIdx ↦ pairUnif) (t, 1)
      (φ := radVec2OfVar (1 / ((t : ℝ) + 1) ^ 2))
      (ψ := fun u (s : Fin t) ↦ sgdHistEntry s.1 (hs s 0) (hs s 1) (hs s 2) u)
      (measurable_radVec2OfVar _)
      (Measurable.of_eval fun (s : Fin t) ↦ measurable_sgdHistEntry s.1 _ _ _)

/-- Non-vacuity witness for `NoisySGDSystem` on `EuclideanSpace ℝ (Fin 2)`: there exists an
infinite-product probability space `(Ω, μ)` and a `NoisySGDSystem` on `EuclideanSpace ℝ (Fin 2)`
whose objective and gradient arise via `expectedSampleLoss` and `expectedSampleGrad` from an
`L`-smooth non-negative sample loss, with strictly positive initial suboptimality, strictly
positive attained stochastic gradient variance, strictly positive downlink and uplink noise second
moments at every iteration, and SNR-controlled schedules `U_sq t = 1 / (t + 1)` and
`N_sq t = 1 / (t + 1) ^ 2` satisfying the step-size and average-variance hypotheses of
`noisySGD_convergence` and `noisySGD_snr_control_rate` for all `T ≥ 1`. -/
theorem exists_nontrivial_noisySGDSystem :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Ξ : Type) (_ : MeasurableSpace Ξ)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (sys : NoisySGDSystem Ω Ξ (EuclideanSpace ℝ (Fin 2)) μ)
      (D : Measure Ξ) (_ : IsProbabilityMeasure D)
      (ℓ : Ξ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradL : Ξ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (c_η C_U C_N δ₁ δ₂ : ℝ),
      (∀ t : ℕ, μ.map (sys.batch t) = D) ∧
      (∀ ξ : Ξ, TauCeti.HasLipschitzGrad sys.L (ℓ ξ) (gradL ξ)) ∧
      (∀ ξ : Ξ, ∀ w : EuclideanSpace ℝ (Fin 2), 0 ≤ ℓ ξ w) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), sys.f w = expectedSampleLoss D ℓ w) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), sys.gradF w = expectedSampleGrad D gradL w) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), ∀ ξ : Ξ, sys.gStoch w ξ = gradL ξ w) ∧
      sys.fStar < sys.f sys.w0 ∧
      0 < sys.σ ∧
      (∀ t : ℕ, ∀ w : EuclideanSpace ℝ (Fin 2),
        0 < ∫ ξ, ‖sys.gStoch w ξ - sys.gradF w‖ ^ 2 ∂(μ.map (sys.batch t))) ∧
      (∀ t : ℕ, 0 < ∫ ω, ‖sys.ν t ω‖ ^ 2 ∂μ) ∧
      (∀ t : ℕ, 0 < ∫ ω, ‖sys.e t ω‖ ^ 2 ∂μ) ∧
      (∀ t : ℕ, sys.U_sq t = 1 / ((t : ℝ) + 1)) ∧
      (∀ t : ℕ, sys.N_sq t = 1 / ((t : ℝ) + 1) ^ 2) ∧
      0 < c_η ∧ 0 ≤ C_U ∧ 0 ≤ C_N ∧ 0 < δ₁ ∧ 0 < δ₂ ∧
      ∀ T : ℕ, 1 ≤ T →
        c_η / Real.sqrt (T : ℝ) ≤ sys.L⁻¹ ∧
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.U_sq t ≤ C_U * (T : ℝ) ^ (-δ₁) ∧
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.N_sq t ≤ C_N * (T : ℝ) ^ (-(1 / 2 + δ₂)) := by
  refine ⟨SGDIdx → Bool × Bool, inferInstance, Bool × Bool, inferInstance,
    sgdMeasure, inferInstance, concreteNoisySGDSystem2D, pairUnif, inferInstance,
    sgdSampleLoss, sgdSampleGrad, 1, 2, 2, 1 / 2, 1 / 2,
    fun t ↦ Measure.infinitePi_map_eval _ (t, 0), hasLipschitzGrad_sgdSampleLoss,
    fun _ _ ↦ by dsimp only [sgdSampleLoss]; positivity,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_, zero_lt_one, ?_, ?_, ?_,
    fun _ ↦ rfl, fun _ ↦ rfl, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · change (1 / 2 : ℝ) < expectedSampleLoss pairUnif sgdSampleLoss (vec2 1 1)
    rw [expectedSampleLoss_sgdSampleLoss, norm_vec2_sq]; norm_num
  · intro t w
    change 0 < ∫ ξ, ‖sgdSampleGrad ξ w - expectedSampleGrad pairUnif sgdSampleGrad w‖ ^ 2
      ∂(sgdMeasure.map (fun ω ↦ ω (t, 0)))
    rw [Measure.infinitePi_map_eval, integral_sgdSampleGrad_var]; exact zero_lt_one
  · intro t
    change 0 < ∫ ω, ‖radVec2OfVar (1 / ((t : ℝ) + 1) ^ 2) (ω (t, 1))‖ ^ 2 ∂sgdMeasure
    rw [integral_norm_radVec2OfVar_sq_of_map_eq (by positivity) (measurable_pi_apply (t, 1))
      (Measure.infinitePi_map_eval _ (t, 1))]
    positivity
  · intro t
    change 0 < ∫ ω, ‖radVec2OfVar (1 / ((t : ℝ) + 1)) (ω (t, 2))‖ ^ 2 ∂sgdMeasure
    rw [integral_norm_radVec2OfVar_sq_of_map_eq (by positivity) (measurable_pi_apply (t, 2))
      (Measure.infinitePi_map_eval _ (t, 2))]
    positivity
  · intro T hT
    refine ⟨?_, avg_inv_succ_le_two_rpow_neg_half hT, avg_inv_succ_sq_le_two_rpow_neg_one hT⟩
    change 1 / Real.sqrt (T : ℝ) ≤ (1 : ℝ)⁻¹
    rw [inv_one, div_le_one (by positivity), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hT)

/-! ### Part 2: Two-dimensional infinite-product `NoisyFedAvgSystem` witness -/

private abbrev FedIdx : Type := Fin 4 × ℕ × ℕ × Fin 3

private abbrev sampleIdx (k : ℕ) : FedIdx := (0, k, 0, 0)
private abbrev downlinkIdx (k : ℕ) (i : Fin 3) : FedIdx := (1, k, 0, i)
private abbrev batchIdx (k τ : ℕ) (i : Fin 3) : FedIdx := (2, k, τ, i)
private abbrev uplinkIdx (k : ℕ) (i : Fin 3) : FedIdx := (3, k, 0, i)
private abbrev fedRound (idx : FedIdx) : ℕ := idx.2.1

private lemma fedIdx_ne_of_tag {x y : FedIdx} (h : x.1.1 ≠ y.1.1) : x ≠ y :=
  fun hxy ↦ h (congrArg (fun z : FedIdx ↦ z.1.1) hxy)

private abbrev SubsetCard32 : Type :=
  {B : Finset (Fin 3) // B ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2}

private instance instNonemptySubsetCard32 : Nonempty SubsetCard32 :=
  ⟨⟨{0, 1}, by decide⟩⟩

private abbrev FedCell : Type := SubsetCard32 × Bool × (Bool × Bool)

private abbrev FedSampleSpace : Type := FedIdx → FedCell

private noncomputable abbrev fedCoordMeasure : Measure FedCell :=
  (ProbabilityTheory.uniformOn (Set.univ : Set SubsetCard32)).prod (boolUnif.prod pairUnif)

private noncomputable abbrev fedProductMeasure : Measure FedSampleSpace :=
  Measure.infinitePi (fun _ : FedIdx ↦ fedCoordMeasure)

private lemma map_fst_fedProductMeasure (idx : FedIdx) :
    fedProductMeasure.map (fun ω ↦ (ω idx).1) =
      ProbabilityTheory.uniformOn (Set.univ : Set SubsetCard32) := by
  have hcomp : (fun ω : FedSampleSpace ↦ (ω idx).1) = Prod.fst ∘ (fun ω ↦ ω idx) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply idx),
    Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_fst_fedProductMeasure (idx : FedIdx) :
    fedProductMeasure.map (fun ω ↦ (ω idx).2.1) = boolUnif := by
  have hcomp : (fun ω : FedSampleSpace ↦ (ω idx).2.1) =
      Prod.fst ∘ Prod.snd ∘ (fun ω ↦ ω idx) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_snd.comp (measurable_pi_apply idx)),
    ← Measure.map_map measurable_snd (measurable_pi_apply idx), Measure.infinitePi_map_eval,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_snd_fedProductMeasure (idx : FedIdx) :
    fedProductMeasure.map (fun ω ↦ (ω idx).2.2) = pairUnif := by
  have hcomp : (fun ω : FedSampleSpace ↦ (ω idx).2.2) =
      Prod.snd ∘ Prod.snd ∘ (fun ω ↦ ω idx) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_snd.comp (measurable_pi_apply idx)),
    ← Measure.map_map measurable_snd (measurable_pi_apply idx), Measure.infinitePi_map_eval,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

private noncomputable def fedUnitVec : EuclideanSpace ℝ (Fin 2) := vec2 (3 / 5) (4 / 5)

private lemma norm_fedUnitVec_sq : ‖fedUnitVec‖ ^ 2 = 1 := by
  rw [fedUnitVec, norm_vec2_sq]; norm_num

private noncomputable def fedRadUnit (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  rademacher 1 b • fedUnitVec

private lemma norm_fedRadUnit_sq (b : Bool) : ‖fedRadUnit b‖ ^ 2 = 1 := by
  rw [fedRadUnit, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, rademacher_sq, norm_fedUnitVec_sq]
  norm_num

private def fedClientCurv (i : Fin 3) : ℝ := if i.1 = 2 then 2 else 1

private lemma fedClientCurv_pos (i : Fin 3) : 0 < fedClientCurv i := by
  dsimp only [fedClientCurv]; split_ifs <;> norm_num

private lemma fedClientCurv_le_two (i : Fin 3) : fedClientCurv i ≤ 2 := by
  dsimp only [fedClientCurv]; split_ifs <;> norm_num

private noncomputable def fedAnchor (x : Fin 3 × Bool) : EuclideanSpace ℝ (Fin 2) :=
  (fedClientCurv x.1)⁻¹ • fedRadUnit x.2

private noncomputable def fedSampleLoss (x : Fin 3 × Bool) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (fedClientCurv x.1 / 2) * ‖w - fedAnchor x‖ ^ 2

private noncomputable def fedSampleGrad (x : Fin 3 × Bool)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fedClientCurv x.1 • (w - fedAnchor x)

private lemma hasLipschitzGrad_fedSampleLoss (x : Fin 3 × Bool) :
    TauCeti.HasLipschitzGrad 2 (fedSampleLoss x) (fedSampleGrad x) :=
  hasLipschitzGrad_quad_sub (fedClientCurv_pos x.1).le (fedClientCurv_le_two x.1) (fedAnchor x)

private lemma fedSampleGrad_eq_sub (i : Fin 3) (b : Bool) (w : EuclideanSpace ℝ (Fin 2)) :
    fedSampleGrad (i, b) w = fedClientCurv i • w - fedRadUnit b := by
  dsimp only [fedSampleGrad, fedAnchor]
  rw [smul_sub, smul_smul, mul_inv_cancel₀ (fedClientCurv_pos i).ne', one_smul]

private noncomputable abbrev fedClientDist (i : Fin 3) : Measure (Fin 3 × Bool) :=
  (Measure.dirac i).prod boolUnif

private lemma integral_fedClientDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (i : Fin 3) (Φ : Fin 3 × Bool → E) :
    ∫ x, Φ x ∂(fedClientDist i) = (1 / 2 : ℝ) • (Φ (i, true) + Φ (i, false)) := by
  rw [integral_prod Φ (integrable_of_finite_discrete Φ), integral_dirac, integral_boolUnif]

private lemma expectedSampleGrad_fedSampleGrad (i : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    expectedSampleGrad (fedClientDist i) fedSampleGrad w = fedClientCurv i • w := by
  rw [expectedSampleGrad_apply, integral_fedClientDist, fedSampleGrad_eq_sub, fedSampleGrad_eq_sub]
  dsimp only [fedRadUnit, rademacher]
  simp only [↓reduceIte, Bool.false_eq_true, one_smul, neg_smul, sub_neg_eq_add]
  have hadd : (fedClientCurv i • w - fedUnitVec) + (fedClientCurv i • w + fedUnitVec) =
      (2 : ℝ) • (fedClientCurv i • w) := by rw [two_smul]; abel
  rw [hadd, smul_smul]; norm_num

private lemma integral_fedSampleGrad_var (i : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ b, ‖fedSampleGrad (i, b) w - expectedSampleGrad (fedClientDist i) fedSampleGrad w‖ ^ 2
      ∂boolUnif = 1 := by
  rw [expectedSampleGrad_fedSampleGrad]
  have hpt : (fun b : Bool ↦ ‖fedSampleGrad (i, b) w - fedClientCurv i • w‖ ^ 2) =
      fun _ ↦ (1 : ℝ) := by
    ext b; rw [fedSampleGrad_eq_sub, sub_sub_cancel_left, norm_neg, norm_fedRadUnit_sq]
  rw [hpt, integral_const, probReal_univ, one_smul]

private noncomputable def fedDownlinkVar (k : ℕ) : ℝ := 1 / ((2 : ℝ) ^ 2 * ((k : ℝ) + 1))

private noncomputable def fedUplinkVar (k : ℕ) : ℝ := 1 / Real.sqrt ((k : ℝ) + 1)

private def coordPair (idx : FedIdx) (ω : FedSampleSpace) : Bool × Bool := (ω idx).2.2

private lemma measurable_coordPair (idx : FedIdx) : Measurable (coordPair idx) :=
  measurable_snd.comp (measurable_snd.comp (measurable_pi_apply idx))

private lemma measurable_cell_set {S : Set FedIdx} (idx : S) :
    Measurable (fun u : S → FedCell ↦ (u idx).1.1) :=
  measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply idx))

private lemma measurable_cell_bit {S : Set FedIdx} (idx : S) :
    Measurable (fun u : S → FedCell ↦ (u idx).2.1) :=
  measurable_fst.comp (measurable_snd.comp (measurable_pi_apply idx))

private lemma measurable_cell_radVec2 {S : Set FedIdx} (v : ℝ) (idx : S) :
    Measurable (fun u : S → FedCell ↦ radVec2OfVar v (u idx).2.2) :=
  (measurable_radVec2OfVar v).comp
    (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply idx)))

private noncomputable def readPriorRound {S : Set FedIdx} (s : ℕ)
    (hs : ∀ idx : FedIdx, fedRound idx = s → idx ∈ S)
    (u : S → FedCell) : RoundData 3 Bool (EuclideanSpace ℝ (Fin 2)) :=
  ((u ⟨sampleIdx s, hs _ rfl⟩).1.1,
   (fun i ↦ radVec2OfVar (fedDownlinkVar s) (u ⟨downlinkIdx s i, hs _ rfl⟩).2.2),
   (fun τ i ↦ (u ⟨batchIdx s τ i, hs _ rfl⟩).2.1),
   (fun i ↦ radVec2OfVar (fedUplinkVar s) (u ⟨uplinkIdx s i, hs _ rfl⟩).2.2))

private lemma measurable_readPriorRound {S : Set FedIdx} (s : ℕ)
    (hs : ∀ idx : FedIdx, fedRound idx = s → idx ∈ S) :
    Measurable (readPriorRound s hs) :=
  (measurable_cell_set ⟨sampleIdx s, hs _ rfl⟩).prodMk
    ((Measurable.of_eval fun i ↦
        measurable_cell_radVec2 (fedDownlinkVar s) ⟨downlinkIdx s i, hs _ rfl⟩).prodMk
      ((Measurable.of_eval fun τ ↦ Measurable.of_eval fun i ↦
          measurable_cell_bit ⟨batchIdx s τ i, hs _ rfl⟩).prodMk
        (Measurable.of_eval fun i ↦
          measurable_cell_radVec2 (fedUplinkVar s) ⟨uplinkIdx s i, hs _ rfl⟩)))

private lemma measurable_priorVec {S : Set FedIdx} {k : ℕ}
    (hs : ∀ (s : Fin k) (idx : FedIdx), fedRound idx = s.1 → idx ∈ S) :
    Measurable (fun v : S → FedCell ↦ fun s : Fin k ↦ readPriorRound s.1 (hs s) v) :=
  Measurable.of_eval fun s ↦ measurable_readPriorRound s.1 (hs s)

private lemma measurable_downlinkVec {S : Set FedIdx} (k : ℕ) (hν : ∀ m, downlinkIdx k m ∈ S) :
    Measurable (fun v : S → FedCell ↦
      fun m ↦ radVec2OfVar (fedDownlinkVar k) (v ⟨downlinkIdx k m, hν m⟩).2.2) :=
  Measurable.of_eval fun m ↦
    measurable_cell_radVec2 (S := S) (fedDownlinkVar k) ⟨downlinkIdx k m, hν m⟩

private lemma measurable_uplinkVec {S : Set FedIdx} (k : ℕ) (he : ∀ m, uplinkIdx k m ∈ S) :
    Measurable (fun v : S → FedCell ↦
      fun m ↦ radVec2OfVar (fedUplinkVar k) (v ⟨uplinkIdx k m, he m⟩).2.2) :=
  Measurable.of_eval fun m ↦
    measurable_cell_radVec2 (S := S) (fedUplinkVar k) ⟨uplinkIdx k m, he m⟩

private lemma measurable_batchGrid {S : Set FedIdx} (k : ℕ) (hb : ∀ τ m, batchIdx k τ m ∈ S) :
    Measurable (fun v : S → FedCell ↦ fun τ m ↦ (v ⟨batchIdx k τ m, hb τ m⟩).2.1) :=
  Measurable.of_eval fun τ ↦ Measurable.of_eval fun m ↦
    measurable_cell_bit (S := S) ⟨batchIdx k τ m, hb τ m⟩

private lemma measurable_batchPrefix {S : Set FedIdx} (k τ : ℕ)
    (hb : ∀ (t : Fin τ) m, batchIdx k t.1 m ∈ S) :
    Measurable (fun v : S → FedCell ↦ fun (t : Fin τ) m ↦ (v ⟨batchIdx k t.1 m, hb t m⟩).2.1) :=
  Measurable.of_eval fun t ↦ Measurable.of_eval fun m ↦
    measurable_cell_bit (S := S) ⟨batchIdx k t.1 m, hb t m⟩

private noncomputable def concreteNoisyFedAvgSystem2D :
    NoisyFedAvgSystem FedSampleSpace Bool (EuclideanSpace ℝ (Fin 2)) fedProductMeasure where
  n := 3
  hn := by decide
  r := 2
  hr1 := by decide
  hrn := by decide
  E := 2
  hE := by decide
  f i := expectedSampleLoss (fedClientDist i) fedSampleLoss
  gradF i := expectedSampleGrad (fedClientDist i) fedSampleGrad
  L := 2
  hL := by norm_num
  hSmooth i := hasLipschitzGrad_expectedSampleLoss (fedClientDist i) (by norm_num)
    hasLipschitzGrad_fedSampleLoss
    (fun w ↦ integrable_of_finite_discrete (fun x ↦ fedSampleLoss x w))
    (fun w ↦ integrable_of_finite_discrete (fun x ↦ fedSampleGrad x w))
  hNonneg i w := by
    rw [expectedSampleLoss_apply]
    exact integral_nonneg fun x ↦ mul_nonneg
      (div_nonneg (fedClientCurv_pos x.1).le zero_le_two) (sq_nonneg _)
  gStoch i w b := fedSampleGrad (i, b) w
  hgStoch_meas i := by
    refine Continuous.stronglyMeasurable ?_
    change Continuous (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
      fedClientCurv i • (p.1 - fedAnchor (i, p.2)))
    have h2 : Continuous (fun b : Bool ↦ fedAnchor (i, b)) := continuous_of_discreteTopology
    exact (continuous_fst.sub (h2.comp continuous_snd)).const_smul (fedClientCurv i)
  σ := 1
  hσ := zero_le_one
  batch k τ i ω := (ω (batchIdx k τ i)).2.1
  hBatch_meas k τ i := measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _))
  hgStoch_L2 k τ i _ := by rw [map_snd_fst_fedProductMeasure]; exact memLp_two_of_finite_discrete _
  hgStoch_unbiased k τ i w := by
    rw [map_snd_fst_fedProductMeasure, integral_boolUnif,
      expectedSampleGrad_apply, integral_fedClientDist]
  hgStoch_var k τ i w := by
    rw [map_snd_fst_fedProductMeasure, integral_fedSampleGrad_var]; norm_num
  S k ω := (ω (sampleIdx k)).1.1
  hS_meas k := measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply _))
  hS_card k ω := (ω (sampleIdx k)).1.2
  hS_unif k B hB := by
    let b₀ : SubsetCard32 := ⟨B, hB⟩
    have hm_fst : Measurable (fun ω : FedSampleSpace ↦ (ω (sampleIdx k)).1) :=
      measurable_fst.comp (measurable_pi_apply (sampleIdx k))
    have hpre : {ω : FedSampleSpace | (ω (sampleIdx k)).1.1 = B} =
        (fun ω : FedSampleSpace ↦ (ω (sampleIdx k)).1) ⁻¹' ({b₀} : Set SubsetCard32) := by
      ext ω; simp [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, b₀]
    have hprob : fedProductMeasure {ω | (ω (sampleIdx k)).1.1 = B} =
        (1 : ℝ≥0∞) / (Nat.choose 3 2 : ℝ≥0∞) := by
      rw [hpre, ← Measure.map_apply hm_fst MeasurableSet.of_discrete,
        map_fst_fedProductMeasure (sampleIdx k), ProbabilityTheory.uniformOn_univ,
        Measure.count_singleton, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
    rw [measureReal_def, hprob, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_natCast, one_div]
  ν k i ω := radVec2OfVar (fedDownlinkVar k) (coordPair (downlinkIdx k i) ω)
  hν_meas k i := (measurable_radVec2OfVar _).comp (measurable_coordPair _)
  hν_L2 k i := memLp_two_radVec2OfVar_comp (by dsimp only [fedDownlinkVar]; positivity)
    (measurable_coordPair _)
  hν_mean k i := integral_radVec2OfVar_of_map_eq _ (measurable_coordPair _)
    (map_snd_snd_fedProductMeasure (downlinkIdx k i))
  N_sq k _ := fedDownlinkVar k
  hN_sq k _ := by dsimp only [fedDownlinkVar]; positivity
  hν_var k i := (integral_norm_radVec2OfVar_sq_of_map_eq
    (by dsimp only [fedDownlinkVar]; positivity) (measurable_coordPair _)
    (map_snd_snd_fedProductMeasure (downlinkIdx k i))).le
  e k i ω := radVec2OfVar (fedUplinkVar k) (coordPair (uplinkIdx k i) ω)
  he_meas k i := (measurable_radVec2OfVar _).comp (measurable_coordPair _)
  he_L2 k i := memLp_two_radVec2OfVar_comp (by dsimp only [fedUplinkVar]; positivity)
    (measurable_coordPair _)
  he_mean k i := integral_radVec2OfVar_of_map_eq _ (measurable_coordPair _)
    (map_snd_snd_fedProductMeasure (uplinkIdx k i))
  U_sq k _ := fedUplinkVar k
  hU_sq k _ := by dsimp only [fedUplinkVar]; positivity
  he_var k i := (integral_norm_radVec2OfVar_sq_of_map_eq
    (by dsimp only [fedUplinkVar]; positivity) (measurable_coordPair _)
    (map_snd_snd_fedProductMeasure (uplinkIdx k i))).le
  w0 := vec2 1 1
  hRound_indep k := by
    let Sset : Set FedIdx := {idx | fedRound idx = k}
    have hs : ∀ (s : Fin k) (idx : FedIdx), fedRound idx = s.1 → idx ∈ Ssetᶜ :=
      fun s _ hEq hMem ↦ Nat.ne_of_lt s.2 (hEq.symm.trans hMem)
    exact indepFun_compl_infinitePi (fun _ : FedIdx ↦ fedCoordMeasure) Sset
      (φ := readPriorRound k (fun _ h ↦ h))
      (ψ := fun v (s : Fin k) ↦ readPriorRound s.1 (hs s) v)
      (measurable_readPriorRound k (fun _ h ↦ h)) (measurable_priorVec hs)
  hν_pairwise k {i j} hij :=
    indepFun_ne_infinitePi (fun _ : FedIdx ↦ fedCoordMeasure)
      (fun h ↦ hij (congrArg (fun z : FedIdx ↦ z.2.2.2) h))
      ((measurable_radVec2OfVar _).comp (measurable_snd.comp measurable_snd))
      ((measurable_radVec2OfVar _).comp (measurable_snd.comp measurable_snd))
  he_indep k := by
    let Sset : Set FedIdx := {idx | ∃ i, idx = uplinkIdx k i}
    have hs : ∀ (s : Fin k) (idx : FedIdx), fedRound idx = s.1 → idx ∈ Ssetᶜ := by
      rintro s _ hEq ⟨_, rfl⟩; exact Nat.ne_of_lt s.2 hEq.symm
    have hSk : sampleIdx k ∈ Ssetᶜ := by rintro ⟨_, h⟩; exact fedIdx_ne_of_tag (by norm_num) h
    have hνk : ∀ m, downlinkIdx k m ∈ Ssetᶜ :=
      fun _ ⟨_, h⟩ ↦ fedIdx_ne_of_tag (by norm_num) h
    have hbk : ∀ τ m, batchIdx k τ m ∈ Ssetᶜ :=
      fun _ _ ⟨_, h⟩ ↦ fedIdx_ne_of_tag (by norm_num) h
    exact indepFun_compl_infinitePi (fun _ : FedIdx ↦ fedCoordMeasure) Sset
      (φ := fun u i ↦ radVec2OfVar (fedUplinkVar k) (u ⟨uplinkIdx k i, ⟨i, rfl⟩⟩).2.2)
      (ψ := fun v ↦ ((fun s : Fin k ↦ readPriorRound s.1 (hs s) v), (v ⟨sampleIdx k, hSk⟩).1.1,
        (fun m ↦ radVec2OfVar (fedDownlinkVar k) (v ⟨downlinkIdx k m, hνk m⟩).2.2),
        (fun τ m ↦ (v ⟨batchIdx k τ m, hbk τ m⟩).2.1)))
      (measurable_uplinkVec (S := Sset) k fun i ↦ ⟨i, rfl⟩)
      ((measurable_priorVec hs).prodMk ((measurable_cell_set (S := Ssetᶜ) ⟨sampleIdx k, hSk⟩).prodMk
        ((measurable_downlinkVec k hνk).prodMk (measurable_batchGrid k hbk))))
  he_pairwise k {i j} hij :=
    indepFun_ne_infinitePi (fun _ : FedIdx ↦ fedCoordMeasure)
      (fun h ↦ hij (congrArg (fun z : FedIdx ↦ z.2.2.2) h))
      ((measurable_radVec2OfVar _).comp (measurable_snd.comp measurable_snd))
      ((measurable_radVec2OfVar _).comp (measurable_snd.comp measurable_snd))
  hS_indep k := by
    let Sc : Set FedIdx := {sampleIdx k}ᶜ
    have hs : ∀ (s : Fin k) (idx : FedIdx), fedRound idx = s.1 → idx ∈ Sc := by
      rintro s _ hEq rfl; exact Nat.ne_of_lt s.2 hEq.symm
    have hνk : ∀ m, downlinkIdx k m ∈ Sc := fun _ ↦ fedIdx_ne_of_tag (by norm_num)
    have hbk : ∀ τ m, batchIdx k τ m ∈ Sc := fun _ _ ↦ fedIdx_ne_of_tag (by norm_num)
    have hek : ∀ m, uplinkIdx k m ∈ Sc := fun _ ↦ fedIdx_ne_of_tag (by norm_num)
    exact indepFun_singleton_infinitePi (fun _ : FedIdx ↦ fedCoordMeasure) (sampleIdx k)
      (φ := fun c ↦ c.1.1)
      (ψ := fun v ↦ ((fun s : Fin k ↦ readPriorRound s.1 (hs s) v),
        (fun m ↦ radVec2OfVar (fedDownlinkVar k) (v ⟨downlinkIdx k m, hνk m⟩).2.2),
        (fun τ m ↦ (v ⟨batchIdx k τ m, hbk τ m⟩).2.1),
        (fun m ↦ radVec2OfVar (fedUplinkVar k) (v ⟨uplinkIdx k m, hek m⟩).2.2)))
      (measurable_subtype_coe.comp measurable_fst)
      ((measurable_priorVec hs).prodMk ((measurable_downlinkVec k hνk).prodMk
        ((measurable_batchGrid k hbk).prodMk (measurable_uplinkVec k hek))))
  hBatch_step_indep k τ := by
    let Sset : Set FedIdx := {idx | ∃ i, idx = batchIdx k τ i}
    have hs : ∀ (s : Fin k) (idx : FedIdx), fedRound idx = s.1 → idx ∈ Ssetᶜ := by
      rintro s _ hEq ⟨_, rfl⟩; exact Nat.ne_of_lt s.2 hEq.symm
    have hνk : ∀ m, downlinkIdx k m ∈ Ssetᶜ := fun _ ⟨_, h⟩ ↦ fedIdx_ne_of_tag (by norm_num) h
    have hbt : ∀ (t : Fin τ) m, batchIdx k t.1 m ∈ Ssetᶜ :=
      fun t _ ⟨_, h⟩ ↦ Nat.ne_of_lt t.2 (congrArg (fun z : FedIdx ↦ z.2.2.1) h)
    exact indepFun_compl_infinitePi (fun _ : FedIdx ↦ fedCoordMeasure) Sset
      (φ := fun u i ↦ (u ⟨batchIdx k τ i, ⟨i, rfl⟩⟩).2.1)
      (ψ := fun v ↦ ((fun s : Fin k ↦ readPriorRound s.1 (hs s) v),
        (fun m ↦ radVec2OfVar (fedDownlinkVar k) (v ⟨downlinkIdx k m, hνk m⟩).2.2),
        (fun t : Fin τ ↦ fun m ↦ (v ⟨batchIdx k t.1 m, hbt t m⟩).2.1)))
      (Measurable.of_eval fun i ↦ measurable_cell_bit (S := Sset) ⟨batchIdx k τ i, ⟨i, rfl⟩⟩)
      ((measurable_priorVec hs).prodMk
        ((measurable_downlinkVec k hνk).prodMk (measurable_batchPrefix k τ hbt)))
  hBatch_client_indep k τ i := by
    let Sc : Set FedIdx := {batchIdx k τ i}ᶜ
    have hs : ∀ (s : Fin k) (idx : FedIdx), fedRound idx = s.1 → idx ∈ Sc := by
      rintro s _ hEq rfl; exact Nat.ne_of_lt s.2 hEq.symm
    have hνk : ∀ m, downlinkIdx k m ∈ Sc := fun _ ↦ fedIdx_ne_of_tag (by norm_num)
    have hbt : ∀ (t : Fin τ) m, batchIdx k t.1 m ∈ Sc :=
      fun t _ h ↦ Nat.ne_of_lt t.2 (congrArg (fun z : FedIdx ↦ z.2.2.1) h)
    have hbm : ∀ m : {m : Fin 3 // m ≠ i}, batchIdx k τ m.1 ∈ Sc :=
      fun m h ↦ m.2 (congrArg (fun z : FedIdx ↦ z.2.2.2) h)
    exact indepFun_singleton_infinitePi (fun _ : FedIdx ↦ fedCoordMeasure) (batchIdx k τ i)
      (φ := fun c ↦ c.2.1)
      (ψ := fun v ↦ ((fun s : Fin k ↦ readPriorRound s.1 (hs s) v),
        (fun m ↦ radVec2OfVar (fedDownlinkVar k) (v ⟨downlinkIdx k m, hνk m⟩).2.2),
        (fun t : Fin τ ↦ fun m ↦ (v ⟨batchIdx k t.1 m, hbt t m⟩).2.1),
        (fun m : {m : Fin 3 // m ≠ i} ↦ (v ⟨batchIdx k τ m.1, hbm m⟩).2.1)))
      (measurable_fst.comp measurable_snd)
      ((measurable_priorVec hs).prodMk ((measurable_downlinkVec k hνk).prodMk
        ((measurable_batchPrefix k τ hbt).prodMk
          (Measurable.of_eval fun m ↦ measurable_cell_bit (S := Sc) ⟨batchIdx k τ m.1, hbm m⟩))))

/-- Non-vacuity witness for `NoisyFedAvgSystem` on `EuclideanSpace ℝ (Fin 2)`: there exists an
infinite-product probability space `(Ω, μ)` and a multi-client (`n = 3`), partial-participation
(`r = 2`), multi-local-step (`E = 2`) `NoisyFedAvgSystem` on `EuclideanSpace ℝ (Fin 2)` whose local
objectives and stochastic gradient oracles arise from a single `2`-smooth non-negative sample loss
`ℓ` and client data distributions `D i` via `expectedSampleLoss` and `expectedSampleGrad`,
simultaneously exhibiting unbounded client gradient dissimilarity, strictly positive initial global
objective and attained stochastic gradient variance, strictly positive downlink and uplink noise
second moments across all rounds and clients, and joint satisfaction of the step-size,
round-complexity, and round-variance SNR decay schedules. -/
theorem exists_nontrivial_noisyFedAvgSystem :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Ξ : Type) (_ : MeasurableSpace Ξ)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (sys : NoisyFedAvgSystem Ω Ξ (EuclideanSpace ℝ (Fin 2)) μ)
      (D : Fin sys.n → Measure (Fin sys.n × Ξ))
      (_ : ∀ i : Fin sys.n, IsProbabilityMeasure (D i))
      (ℓ : (Fin sys.n × Ξ) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradL : (Fin sys.n × Ξ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (γ : ℝ) (K : ℕ),
      sys.n = 3 ∧ sys.r = 2 ∧ sys.E = 2 ∧ sys.L = 2 ∧
      (∀ k τ : ℕ, ∀ i : Fin sys.n,
        D i = (Measure.dirac i).prod (μ.map (sys.batch k τ i))) ∧
      (∀ x : Fin sys.n × Ξ, TauCeti.HasLipschitzGrad 2 (ℓ x) (gradL x)) ∧
      (∀ x : Fin sys.n × Ξ, ∀ w : EuclideanSpace ℝ (Fin 2), 0 ≤ ℓ x w) ∧
      (∀ i : Fin sys.n, ∀ w : EuclideanSpace ℝ (Fin 2),
        sys.f i w = expectedSampleLoss (D i) ℓ w) ∧
      (∀ i : Fin sys.n, ∀ w : EuclideanSpace ℝ (Fin 2),
        sys.gradF i w = expectedSampleGrad (D i) gradL w) ∧
      (∀ i : Fin sys.n, ∀ w : EuclideanSpace ℝ (Fin 2), ∀ b : Ξ,
        sys.gStoch i w b = gradL (i, b) w) ∧
      (∀ G : ℝ, ∃ i : Fin sys.n, ∃ w : EuclideanSpace ℝ (Fin 2),
        G ^ 2 < ‖sys.gradF i w - sys.grad w‖ ^ 2) ∧
      0 < sys.obj sys.w0 ∧
      0 < sys.σ ∧
      (∀ k τ : ℕ, ∀ i : Fin sys.n, ∀ w : EuclideanSpace ℝ (Fin 2),
        0 < ∫ ξ, ‖sys.gStoch i w ξ - sys.gradF i w‖ ^ 2 ∂(μ.map (sys.batch k τ i))) ∧
      (∀ k : ℕ, ∀ i : Fin sys.n, 0 < ∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ) ∧
      (∀ k : ℕ, ∀ i : Fin sys.n, 0 < ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) ∧
      4 < γ ∧ 1 ≤ K ∧ fedAvgMinRounds γ sys.r ≤ (K : ℝ) ∧
      (∀ k : ℕ, sys.uplinkRoundVar k ≤ 1 / Real.sqrt ((k : ℝ) + 1)) ∧
      (∀ k : ℕ, sys.downlinkRoundVar k ≤ 1 / ((sys.E : ℝ) ^ 2 * ((k : ℝ) + 1))) := by
  have hD_prob : ∀ i : Fin 3, IsProbabilityMeasure (fedClientDist i) := fun _ ↦ inferInstance
  refine ⟨FedSampleSpace, inferInstance, Bool, inferInstance,
    fedProductMeasure, inferInstance, concreteNoisyFedAvgSystem2D,
    fedClientDist, hD_prob, fedSampleLoss, fedSampleGrad, 5, 2,
    rfl, rfl, rfl, rfl, ?_, hasLipschitzGrad_fedSampleLoss,
    fun x _ ↦ mul_nonneg (div_nonneg (fedClientCurv_pos x.1).le zero_le_two) (sq_nonneg _),
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    ?_, ?_, zero_lt_one, ?_, ?_, ?_, by norm_num, by decide, ?_, ?_, ?_⟩
  · change ∀ k τ : ℕ, ∀ i : Fin 3,
      fedClientDist i =
        (Measure.dirac i).prod (fedProductMeasure.map (fun ω ↦ (ω (batchIdx k τ i)).2.1))
    intro k τ i; rw [map_snd_fst_fedProductMeasure]
  · intro G
    let w : EuclideanSpace ℝ (Fin 2) := ((3 / 2 : ℝ) * (|G| + 1)) • fedUnitVec
    refine ⟨⟨2, by decide⟩, w, ?_⟩
    have hgrad : concreteNoisyFedAvgSystem2D.grad w = (4 / 3 : ℝ) • w := by
      rw [NoisyFedAvgSystem.grad_apply]
      change (3 : ℝ)⁻¹ • ∑ i : Fin 3, expectedSampleGrad (fedClientDist i) fedSampleGrad w =
        (4 / 3 : ℝ) • w
      rw [Fin.sum_univ_three, expectedSampleGrad_fedSampleGrad, expectedSampleGrad_fedSampleGrad,
        expectedSampleGrad_fedSampleGrad]
      change (3 : ℝ)⁻¹ • ((1 : ℝ) • w + (1 : ℝ) • w + (2 : ℝ) • w) = (4 / 3 : ℝ) • w
      rw [← add_smul, ← add_smul, smul_smul]; norm_num
    have hg2 : concreteNoisyFedAvgSystem2D.gradF ⟨2, by decide⟩ w = (2 : ℝ) • w := by
      change expectedSampleGrad (fedClientDist 2) fedSampleGrad w = (2 : ℝ) • w
      rw [expectedSampleGrad_fedSampleGrad]; rfl
    have hdiff : (2 : ℝ) • w - (4 / 3 : ℝ) • w = (|G| + 1) • fedUnitVec := by
      dsimp only [w]; rw [← sub_smul, smul_smul]; congr 1; ring
    rw [hg2, hgrad, hdiff, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity),
      norm_fedUnitVec_sq, mul_one]
    nlinarith [sq_abs G, abs_nonneg G]
  · rw [NoisyFedAvgSystem.obj_apply]
    change 0 < (3 : ℝ)⁻¹ *
      ∑ i : Fin 3, expectedSampleLoss (fedClientDist i) fedSampleLoss (vec2 1 1)
    rw [Fin.sum_univ_three]
    have hf0 : 0 < expectedSampleLoss (fedClientDist 0) fedSampleLoss (vec2 1 1) := by
      rw [expectedSampleLoss_apply, integral_fedClientDist]
      simp only [smul_eq_mul]
      have h0t : 0 < fedSampleLoss (0, true) (vec2 1 1) := by
        dsimp only [fedSampleLoss, fedAnchor, fedClientCurv, fedRadUnit, rademacher, fedUnitVec]
        simp only [Fin.val_zero, OfNat.zero_ne_ofNat, ↓reduceIte, inv_one, one_smul,
          vec2_sub, norm_vec2_sq]
        norm_num
      have h0f : 0 ≤ fedSampleLoss (0, false) (vec2 1 1) :=
        mul_nonneg (div_nonneg (fedClientCurv_pos 0).le zero_le_two) (sq_nonneg _)
      linarith
    have hf1 : 0 ≤ expectedSampleLoss (fedClientDist 1) fedSampleLoss (vec2 1 1) :=
      concreteNoisyFedAvgSystem2D.hNonneg ⟨1, by decide⟩ (vec2 1 1)
    have hf2 : 0 ≤ expectedSampleLoss (fedClientDist 2) fedSampleLoss (vec2 1 1) :=
      concreteNoisyFedAvgSystem2D.hNonneg ⟨2, by decide⟩ (vec2 1 1)
    linarith
  · change ∀ k τ : ℕ, ∀ i : Fin 3, ∀ w : EuclideanSpace ℝ (Fin 2),
      0 < ∫ b, ‖fedSampleGrad (i, b) w - expectedSampleGrad (fedClientDist i) fedSampleGrad w‖ ^ 2
        ∂(fedProductMeasure.map (fun ω ↦ (ω (batchIdx k τ i)).2.1))
    intro k τ i w
    rw [map_snd_fst_fedProductMeasure, integral_fedSampleGrad_var]; exact zero_lt_one
  · change ∀ k : ℕ, ∀ i : Fin 3,
      0 < ∫ ω, ‖radVec2OfVar (fedDownlinkVar k) (coordPair (downlinkIdx k i) ω)‖ ^ 2
        ∂fedProductMeasure
    intro k i
    rw [integral_norm_radVec2OfVar_sq_of_map_eq (by dsimp only [fedDownlinkVar]; positivity)
      (measurable_coordPair _) (map_snd_snd_fedProductMeasure (downlinkIdx k i))]
    dsimp only [fedDownlinkVar]; positivity
  · change ∀ k : ℕ, ∀ i : Fin 3,
      0 < ∫ ω, ‖radVec2OfVar (fedUplinkVar k) (coordPair (uplinkIdx k i) ω)‖ ^ 2
        ∂fedProductMeasure
    intro k i
    rw [integral_norm_radVec2OfVar_sq_of_map_eq (by dsimp only [fedUplinkVar]; positivity)
      (measurable_coordPair _) (map_snd_snd_fedProductMeasure (uplinkIdx k i))]
    dsimp only [fedUplinkVar]; positivity
  · rw [fedAvgMinRounds_apply]
    change max ((1024 * (2 : ℝ) ^ 3 / (9 * 5 ^ 2)) * (1 / (5 ^ 2 - 16)) ^ 2)
      (4 * (2 : ℝ) / 5 ^ 2) ≤ (2 : ℝ)
    norm_num
  · intro k; rw [NoisyFedAvgSystem.uplinkRoundVar_apply]
    change (3 : ℝ)⁻¹ * ∑ _i : Fin 3, fedUplinkVar k ≤ 1 / Real.sqrt ((k : ℝ) + 1)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [fedUplinkVar]; linarith
  · intro k; rw [NoisyFedAvgSystem.downlinkRoundVar_apply]
    change (3 : ℝ)⁻¹ * ∑ _i : Fin 3, fedDownlinkVar k ≤ 1 / ((2 : ℝ) ^ 2 * ((k : ℝ) + 1))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [fedDownlinkVar]; linarith

end

end Papers.arxiv_2307_07406
