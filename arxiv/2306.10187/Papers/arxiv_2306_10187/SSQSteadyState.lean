module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange,
Siva Theja Maguluri, "Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy
Traffic and Large Deviations", arXiv:2306.10187 (v1), https://arxiv.org/abs/2306.10187. Original
paper copyright (c) 2023 Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Invariance

import PaperLib.Probability.MarkovChain.FosterDrift
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import Papers.arxiv_2306_10187.EssentialLemmas

/-!
# Discrete-Time Single-Server Queue: Lindley Recursion and Steady-State MGF

This module formalizes the discrete-time single-server queue (SSQ) model, Lindley queue evolution,
unused-service complementary slackness, finite-time moment-generating-function (MGF) recursion,
Pollaczek–Khinchine-type steady-state MGF identity, and steady-state unused-service bound from
`arXiv:2306.10187v1`.

## Main declarations

- `ssqNext`, `ssqUnused`, `ssqQueue`, `ssqUnusedSeq`: one-step Lindley update `[q + a - s]⁺`,
  unused potential service `[-(q + a - s)]⁺`, complementary slackness
  (`ssqNext_eq_add_unused`, `ssqNext_mul_ssqUnused`, `exp_ssqNext_sub_ssqUnused`), and sample-path
  queue recursion.
- `ssqLindleyKernel`: canonical Markov transition kernel on `ℝ` for the discrete-time SSQ driven
  by arrival law `μa` and potential-service law `μs`, together with `IsMarkovKernel`, integral
  evaluation (`integral_ssqLindleyKernel`), and stationary nonnegativity
  (`ae_nonneg_of_invariant_ssqLindleyKernel`).
- `ssqGamma`, `ssqBetaKernel`, `ssq_mgf_recursive_kernel`, `ssq_mgf_recursive_queue`,
  `integrable_exp_of_invariant_ssqLindleyKernel`, `ssq_mgf_steady_state_mul`,
  `ssq_mgf_steady_state`: finite-time MGF recursion (both on kernel powers and on sample paths)
  and steady-state MGF closed form on `Θ_ε ∪ (-∞, 0)`.
- `integrable_id_of_invariant_ssqLindleyKernel`, `ssq_expected_unused_eq`,
  `ssq_unused_mgf_term_le`: stationary queue-length integrability under negative drift, exact
  expected unused service `ε * μ_ε`, and the steady-state unused-service MGF upper bound.

## Source correspondence

- `SSQ.tex`: `\label{sec: ssq_model}`, and `\label{claim: ssq_uterm_bound}`.
- `SSQ_appendix.tex`: `\label{app: ssq}`, and
  `\label{eq: ssq_mgfeq_finitet_expectation}`.

## Formalization Notes

In `arXiv:2306.10187v1` (`SSQ.tex`, line 126), Equation
`\eqref{eq: ssq_mfg_closed_form}` includes `θ = 0` in the ratio domain `Θ_ε ∪ {θ : θ ≤ 0}`, where
both numerator `1 - 𝔼[e^{-θ ε u}]` and denominator `1 - 𝔼[e^{ε θ (a - s)}]` vanish (`0 / 0`). The
cleared-denominator identity `ssq_mgf_steady_state_mul` holds on all of `Θ_ε ∪ (-∞, 0]` (including
`θ = 0`), and the ratio identity `ssq_mgf_steady_state` holds for all `θ ∈ Θ_ε ∪ (-∞, 0)`.
-/

public section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology ProbabilityTheory

/-! ### 1. Lindley Queue Evolution and Unused Service -/

/-- One-step Lindley queue update `[q + a - s]⁺ = max (q + a - s) 0` for queue length `q`,
arrival `a`, and potential service `s`. -/
def ssqNext (q a s : ℝ) : ℝ := max (q + a - s) 0

/-- Definitional expansion of `ssqNext`. -/
theorem ssqNext_def (q a s : ℝ) : ssqNext q a s = max (q + a - s) 0 := by
  unfold ssqNext; rfl

@[simp]
theorem ssqNext_nonneg (q a s : ℝ) : 0 ≤ ssqNext q a s := by
  rw [ssqNext_def]; exact le_max_right _ _

/-- Unused potential service `[-(q + a - s)]⁺ = max (-(q + a - s)) 0` during a Lindley transition
from queue length `q` with arrival `a` and potential service `s`. -/
def ssqUnused (q a s : ℝ) : ℝ := max (-(q + a - s)) 0

/-- Definitional expansion of `ssqUnused`. -/
theorem ssqUnused_def (q a s : ℝ) : ssqUnused q a s = max (-(q + a - s)) 0 := by
  unfold ssqUnused; rfl

@[simp]
theorem ssqUnused_nonneg (q a s : ℝ) : 0 ≤ ssqUnused q a s := by
  rw [ssqUnused_def]; exact le_max_right _ _

/-- Exact decomposition `[q + a - s]⁺ - [-(q + a - s)]⁺ = q + a - s`. -/
theorem ssqNext_sub_ssqUnused (q a s : ℝ) :
    ssqNext q a s - ssqUnused q a s = q + a - s := by
  rw [ssqNext_def, ssqUnused_def]
  rcases le_total (q + a - s) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- **Lindley queue evolution with unused service.** For all `q, a, s : ℝ`,
`ssqNext q a s = q + a - s + ssqUnused q a s`. -/
theorem ssqNext_eq_add_unused (q a s : ℝ) :
    ssqNext q a s = q + a - s + ssqUnused q a s := by
  linarith [ssqNext_sub_ssqUnused q a s]

/-- **Complementary slackness.** Unused service can be positive only when the next queue length is
zero: `ssqNext q a s * ssqUnused q a s = 0`. -/
@[simp, grind =]
theorem ssqNext_mul_ssqUnused (q a s : ℝ) :
    ssqNext q a s * ssqUnused q a s = 0 := by
  rw [ssqNext_def, ssqUnused_def]
  rcases le_total (q + a - s) 0 with h | h
  · rw [max_eq_right h, zero_mul]
  · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]

/-- Monotonicity of `ssqNext` in the current queue length `q`. -/
theorem ssqNext_mono_left {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (a s : ℝ) :
    ssqNext q₁ a s ≤ ssqNext q₂ a s := by
  rw [ssqNext_def, ssqNext_def]
  exact max_le_max_right 0 (by linarith)

/-- Upper bound on `ssqUnused` when `0 ≤ q` and `0 ≤ a`: unused service never exceeds `max s 0`. -/
theorem ssqUnused_le_of_nonneg {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (s : ℝ) :
    ssqUnused q a s ≤ max s 0 := by
  rw [ssqUnused_def]
  exact max_le ((by linarith : -(q + a - s) ≤ s).trans (le_max_left s 0)) (le_max_right s 0)

/-- When `0 ≤ q`, `0 ≤ a`, and `0 ≤ s`, unused service satisfies `ssqUnused q a s ≤ s`. -/
theorem ssqUnused_le_service {q a s : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ssqUnused q a s ≤ s :=
  (ssqUnused_le_of_nonneg hq ha s).trans_eq (max_eq_left hs)

/-- When `0 ≤ q`, `0 ≤ a`, `0 ≤ A`, and `s ≤ A`, unused service satisfies `ssqUnused q a s ≤ A`. -/
theorem ssqUnused_le_bound {q a s A : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hA : 0 ≤ A) (hsA : s ≤ A) :
    ssqUnused q a s ≤ A :=
  (ssqUnused_le_of_nonneg hq ha s).trans (max_le hsA hA)

/-- **Exponential complementary-slackness identity.** Because `ssqNext q a s * ssqUnused q a s = 0`,
`exp (c * (ssqNext q a s - ssqUnused q a s)) =
  exp (c * ssqNext q a s) + exp (-c * ssqUnused q a s) - 1`. -/
theorem exp_ssqNext_sub_ssqUnused (c q a s : ℝ) :
    Real.exp (c * (ssqNext q a s - ssqUnused q a s)) =
      Real.exp (c * ssqNext q a s) + Real.exp (-c * ssqUnused q a s) - 1 := by
  rw [ssqNext_def, ssqUnused_def]
  rcases le_total (q + a - s) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    simp only [mul_zero, Real.exp_zero, zero_sub, add_sub_cancel_left]
    congr 1; ring
  · rw [max_eq_right (neg_nonpos.mpr h)]
    simp

/-- Sample-path Lindley queue-length process `q(t)` generated from initial state `q₀`, arrival
sequence `a`, and potential-service sequence `s`. -/
def ssqQueue {Ω : Type*} (q₀ : Ω → ℝ) (a s : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => q₀
  | t + 1 => fun ω ↦ ssqNext (ssqQueue q₀ a s t ω) (a t ω) (s t ω)

@[simp, grind =]
theorem ssqQueue_zero {Ω : Type*} (q₀ : Ω → ℝ) (a s : ℕ → Ω → ℝ) :
    ssqQueue q₀ a s 0 = q₀ := by
  rw [ssqQueue]

@[simp, grind =]
theorem ssqQueue_succ {Ω : Type*} (q₀ : Ω → ℝ) (a s : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ssqQueue q₀ a s (t + 1) ω = ssqNext (ssqQueue q₀ a s t ω) (a t ω) (s t ω) := by
  rw [ssqQueue]

/-- Sample-path unused-service process `u(t) = ssqUnused (q(t)) (a(t)) (s(t))`. -/
def ssqUnusedSeq {Ω : Type*} (q₀ : Ω → ℝ) (a s : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ssqUnused (ssqQueue q₀ a s t ω) (a t ω) (s t ω)

/-- Definitional expansion of `ssqUnusedSeq`. -/
theorem ssqUnusedSeq_def {Ω : Type*} (q₀ : Ω → ℝ) (a s : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ssqUnusedSeq q₀ a s t ω = ssqUnused (ssqQueue q₀ a s t ω) (a t ω) (s t ω) := by
  unfold ssqUnusedSeq; rfl

/-- Pointwise nonnegativity of `ssqQueue` from a nonnegative initial queue length. -/
theorem ssqQueue_nonneg {Ω : Type*} {q₀ : Ω → ℝ} (a s : ℕ → Ω → ℝ) {ω : Ω}
    (hq₀ : 0 ≤ q₀ ω) (t : ℕ) :
    0 ≤ ssqQueue q₀ a s t ω := by
  cases t with
  | zero => simpa using hq₀
  | succ t => simp

/-- Almost-everywhere nonnegativity of `ssqQueue` at all times `t : ℕ`. -/
theorem ae_nonneg_ssqQueue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q₀ : Ω → ℝ} (hq₀ : 0 ≤ᵐ[P] q₀) (a s : ℕ → Ω → ℝ) (t : ℕ) :
    0 ≤ᵐ[P] ssqQueue q₀ a s t := by
  filter_upwards [hq₀] with ω hω
  exact ssqQueue_nonneg a s hω t

/-- Sample-path upper bound `q(t) ≤ max (q(0)) 0 + ∑_{k < t} max (a(k) - s(k)) 0`. -/
theorem ssqQueue_le_max_add_sum {Ω : Type*} (q₀ : Ω → ℝ) (a s : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ssqQueue q₀ a s t ω ≤ max (q₀ ω) 0 + ∑ k ∈ Finset.range t, max (a k ω - s k ω) 0 := by
  induction t with
  | zero =>
    simp only [ssqQueue_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    exact le_max_left _ _
  | succ t ih =>
    rw [ssqQueue_succ, ssqNext_def, Finset.sum_range_succ, ← add_assoc]
    have hsum_nn : 0 ≤ max (q₀ ω) 0 + ∑ k ∈ Finset.range t, max (a k ω - s k ω) 0 +
        max (a t ω - s t ω) 0 :=
      add_nonneg (add_nonneg (le_max_right _ _)
        (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)) (le_max_right _ _)
    refine max_le ?_ hsum_nn
    linarith [le_max_left (a t ω - s t ω) 0]

/-- Sample-path upper bound `q(t) ≤ q(0) + ∑_{k < t} max (a(k) - s(k)) 0` when `0 ≤ q(0)`. -/
theorem ssqQueue_le_add_sum {Ω : Type*} {q₀ : Ω → ℝ} (a s : ℕ → Ω → ℝ) {ω : Ω}
    (hq₀ : 0 ≤ q₀ ω) (t : ℕ) :
    ssqQueue q₀ a s t ω ≤ q₀ ω + ∑ k ∈ Finset.range t, max (a k ω - s k ω) 0 := by
  simpa [max_eq_left hq₀] using ssqQueue_le_max_add_sum q₀ a s t ω

/-- Linear sample-path growth bound `q(t) ≤ q(0) + t * A` under bounded arrivals `a(k) ≤ A` and
nonnegative services `0 ≤ s(k)`. -/
theorem ssqQueue_le_add_mul {Ω : Type*} {q₀ : Ω → ℝ} {a s : ℕ → Ω → ℝ} {A : ℝ} {ω : Ω}
    (hq₀ : 0 ≤ q₀ ω) (hA : 0 ≤ A) {t : ℕ}
    (ha : ∀ k < t, a k ω ≤ A) (hs : ∀ k < t, 0 ≤ s k ω) :
    ssqQueue q₀ a s t ω ≤ q₀ ω + (t : ℝ) * A := by
  refine (ssqQueue_le_add_sum a s hq₀ t).trans ?_
  have hsum : ∑ k ∈ Finset.range t, max (a k ω - s k ω) 0 ≤ (t : ℝ) * A := by
    calc ∑ k ∈ Finset.range t, max (a k ω - s k ω) 0
        ≤ ∑ _k ∈ Finset.range t, A := by
          refine Finset.sum_le_sum fun k hk ↦ max_le ?_ hA
          linarith [ha k (Finset.mem_range.mp hk), hs k (Finset.mem_range.mp hk)]
      _ = (t : ℝ) * A := by simp
  linarith

private lemma measurable_ssqNext_uncurry :
    Measurable (fun x : ℝ × (ℝ × ℝ) ↦ ssqNext x.1 x.2.1 x.2.2) := by
  simp only [ssqNext_def]; fun_prop

private lemma measurable_ssqNext_prod (q : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ ssqNext q p.1 p.2) := by
  simp only [ssqNext_def]; fun_prop

private lemma measurable_ssqUnused_uncurry :
    Measurable (fun x : ℝ × (ℝ × ℝ) ↦ ssqUnused x.1 x.2.1 x.2.2) := by
  simp only [ssqUnused_def]; fun_prop

private lemma measurable_ssqUnused_prod (q : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ ssqUnused q p.1 p.2) := by
  simp only [ssqUnused_def]; fun_prop

/-- **Canonical Lindley Markov transition kernel on `ℝ`.** Maps current queue state `q` and
independent `(a, s) ~ μa.prod μs` to `ssqNext q a s = max (q + a - s) 0`. -/
noncomputable def ssqLindleyKernel (μa μs : Measure ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (μa.prod μs)).map
    (fun x : ℝ × (ℝ × ℝ) ↦ ssqNext x.1 x.2.1 x.2.2)

/-- Definitional expansion of `ssqLindleyKernel`. -/
theorem ssqLindleyKernel_def (μa μs : Measure ℝ) :
    ssqLindleyKernel μa μs =
      (Kernel.id ×ₖ Kernel.const ℝ (μa.prod μs)).map
        (fun x : ℝ × (ℝ × ℝ) ↦ ssqNext x.1 x.2.1 x.2.2) := by
  unfold ssqLindleyKernel; rfl

/-- `ssqLindleyKernel μa μs` is a Markov transition kernel whenever `μa` and `μs` are probability
measures. -/
instance instIsMarkovKernelSsqLindleyKernel (μa μs : Measure ℝ) [IsProbabilityMeasure μa]
    [IsProbabilityMeasure μs] : IsMarkovKernel (ssqLindleyKernel μa μs) := by
  rw [ssqLindleyKernel_def]
  exact Kernel.IsMarkovKernel.map _ measurable_ssqNext_uncurry

/-- Explicit evaluation of `ssqLindleyKernel μa μs q` as the pushforward of `μa.prod μs` along
`p ↦ ssqNext q p.1 p.2`. -/
theorem ssqLindleyKernel_apply (μa μs : Measure ℝ) [IsProbabilityMeasure μa]
    [IsProbabilityMeasure μs] (q : ℝ) :
    ssqLindleyKernel μa μs q = (μa.prod μs).map (fun p : ℝ × ℝ ↦ ssqNext q p.1 p.2) := by
  rw [ssqLindleyKernel_def, Kernel.map_apply _ measurable_ssqNext_uncurry]
  ext s hs
  rw [Measure.map_apply measurable_ssqNext_uncurry hs,
    Measure.map_apply (measurable_ssqNext_prod q) hs,
    ← lintegral_indicator_one (measurable_ssqNext_uncurry hs),
    Kernel.lintegral_id_prod (measurable_one.indicator (measurable_ssqNext_uncurry hs)),
    ← lintegral_indicator_one (measurable_ssqNext_prod q hs)]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : ssqNext q p.1 p.2 ∈ s <;> simp [hp]

/-- Lebesgue integral evaluation against `ssqLindleyKernel μa μs q`. -/
theorem lintegral_ssqLindleyKernel (μa μs : Measure ℝ) [IsProbabilityMeasure μa]
    [IsProbabilityMeasure μs] (q : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(ssqLindleyKernel μa μs q) =
      ∫⁻ p, g (ssqNext q p.1 p.2) ∂(μa.prod μs) := by
  rw [ssqLindleyKernel_apply, lintegral_map hg (measurable_ssqNext_prod q)]

/-- Integrability transfer across `ssqLindleyKernel μa μs q` for measurable real functions. -/
theorem integrable_ssqLindleyKernel_iff (μa μs : Measure ℝ) [IsProbabilityMeasure μa]
    [IsProbabilityMeasure μs] (q : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (ssqLindleyKernel μa μs q) ↔
      Integrable (fun p : ℝ × ℝ ↦ g (ssqNext q p.1 p.2)) (μa.prod μs) := by
  rw [ssqLindleyKernel_apply]
  exact integrable_map_measure hg.aestronglyMeasurable (measurable_ssqNext_prod q).aemeasurable

/-- Bochner integral evaluation against `ssqLindleyKernel μa μs q` for measurable `g : ℝ → ℝ`. -/
theorem integral_ssqLindleyKernel (μa μs : Measure ℝ) [IsProbabilityMeasure μa]
    [IsProbabilityMeasure μs] (q : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂(ssqLindleyKernel μa μs q) =
      ∫ p, g (ssqNext q p.1 p.2) ∂(μa.prod μs) := by
  rw [ssqLindleyKernel_apply,
    integral_map (measurable_ssqNext_prod q).aemeasurable hg.aestronglyMeasurable]

/-- Every transition distribution `ssqLindleyKernel μa μs q` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem ssqLindleyKernel_apply_Iio_zero (μa μs : Measure ℝ) [IsProbabilityMeasure μa]
    [IsProbabilityMeasure μs] (q : ℝ) :
    ssqLindleyKernel μa μs q (Set.Iio 0) = 0 := by
  rw [ssqLindleyKernel_apply,
    Measure.map_apply (measurable_ssqNext_prod q) measurableSet_Iio]
  have hempty : (fun p : ℝ × ℝ ↦ ssqNext q p.1 p.2) ⁻¹' Set.Iio 0 = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact ssqNext_nonneg q p.1 p.2
  rw [hempty, measure_empty]

/-- Any invariant measure `π` for `ssqLindleyKernel μa μs` assigns zero mass to `(-∞, 0)`. -/
theorem invariant_ssqLindleyKernel_Iio_zero_eq_zero {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {π : Measure ℝ}
    (hπ : (ssqLindleyKernel μa μs).Invariant π) :
    π {q : ℝ | q < 0} = 0 := by
  change π (Set.Iio 0) = 0
  rw [← hπ.def, Measure.bind_apply measurableSet_Iio (ssqLindleyKernel μa μs).aemeasurable]
  simp

/-- Any invariant measure `π` for `ssqLindleyKernel μa μs` is supported on `[0, ∞)`. -/
theorem ae_nonneg_of_invariant_ssqLindleyKernel {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {π : Measure ℝ}
    (hπ : (ssqLindleyKernel μa μs).Invariant π) :
    ∀ᵐ q ∂π, 0 ≤ q := by
  rw [ae_iff]
  simpa [not_le] using invariant_ssqLindleyKernel_Iio_zero_eq_zero hπ

/-! ### 2. Finite-Time MGF Recursion and Steady-State MGF Identity -/

/-- Net-increment MGF drift rate `γ_ε(θ) = 1 - 𝔼[exp (ε * θ * (a - s))]` under `μa.prod μs`. -/
noncomputable def ssqGamma (μa μs : Measure ℝ) (ε θ : ℝ) : ℝ :=
  1 - ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs)

/-- Definitional expansion of `ssqGamma`. -/
theorem ssqGamma_def (μa μs : Measure ℝ) (ε θ : ℝ) :
    ssqGamma μa μs ε θ = 1 - ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs) := by
  unfold ssqGamma; rfl

/-- Conditional unused-service MGF term `β_ε(q; θ) = 1 - 𝔼[exp (-θ * ε * u) | q]` evaluated at
queue state `q : ℝ`. -/
noncomputable def ssqBetaKernel (μa μs : Measure ℝ) (ε θ q : ℝ) : ℝ :=
  1 - ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)

/-- Definitional expansion of `ssqBetaKernel`. -/
theorem ssqBetaKernel_def (μa μs : Measure ℝ) (ε θ q : ℝ) :
    ssqBetaKernel μa μs ε θ q =
      1 - ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs) := by
  unfold ssqBetaKernel; rfl

private lemma nonneg_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 A) : 0 ≤ A := by
  obtain ⟨x, hx⟩ := h.exists
  exact hx.1.trans hx.2

private lemma ae_prod_mem_Icc {μa μs : Measure ℝ} {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A) :
    ∀ᵐ p ∂(μa.prod μs), p.1 ∈ Set.Icc 0 A ∧ p.2 ∈ Set.Icc 0 A :=
  ((Measure.quasiMeasurePreserving_fst (μ := μa) (ν := μs)).ae ha).and
    ((Measure.quasiMeasurePreserving_snd (μ := μa) (ν := μs)).ae hs)

private lemma integrable_id_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 A) : Integrable id μ := by
  refine Integrable.of_bound aestronglyMeasurable_id A ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, id_eq, abs_of_nonneg hx.1]
  exact hx.2

private lemma integrable_and_integral_sub_prod {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (μa.prod μs) ∧
      ∫ p, (p.1 - p.2) ∂(μa.prod μs) = (∫ a, a ∂μa) - ∫ s, s ∂μs := by
  have h1_int : Integrable (fun p : ℝ × ℝ ↦ p.1) (μa.prod μs) :=
    (integrable_id_of_ae_mem_Icc ha).comp_fst μs
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ p.2) (μa.prod μs) :=
    (integrable_id_of_ae_mem_Icc hs).comp_snd μa
  refine ⟨h1_int.sub h2_int, ?_⟩
  rw [integral_sub h1_int h2_int]
  have h1 : ∫ p : ℝ × ℝ, p.1 ∂(μa.prod μs) = ∫ a, a ∂μa := by
    simpa using integral_prod_mul (μ := μa) (ν := μs) (f := id) (g := fun _ ↦ (1 : ℝ))
  have h2 : ∫ p : ℝ × ℝ, p.2 ∂(μa.prod μs) = ∫ s, s ∂μs := by
    simpa using integral_prod_mul (μ := μa) (ν := μs) (f := fun _ ↦ (1 : ℝ)) (g := id)
  rw [h1, h2]

private lemma integrable_exp_diff_of_ae_mem_Icc {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A) (c : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (c * (p.1 - p.2))) (μa.prod μs) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ Real.exp (c * (p.1 - p.2))) := by fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (|c| * A)) ?_
  filter_upwards [ae_prod_mem_Icc ha hs] with p ⟨hp1, hp2⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have habs : |p.1 - p.2| ≤ A := abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
  calc c * (p.1 - p.2) ≤ |c * (p.1 - p.2)| := le_abs_self _
    _ = |c| * |p.1 - p.2| := abs_mul c (p.1 - p.2)
    _ ≤ |c| * A := mul_le_mul_of_nonneg_left habs (abs_nonneg c)

private lemma integrable_unused_of_ae_mem_Icc {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A) (q : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ ssqUnused q p.1 p.2) (μa.prod μs) := by
  refine Integrable.of_bound (measurable_ssqUnused_prod q).aestronglyMeasurable
    (max (A - q) 0) ?_
  filter_upwards [ae_prod_mem_Icc ha hs] with p ⟨hp1, hp2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (ssqUnused_nonneg q p.1 p.2), ssqUnused_def]
  exact max_le ((by linarith [hp1.1, hp2.2] : -(q + p.1 - p.2) ≤ A - q).trans
    (le_max_left _ _)) (le_max_right _ _)

private lemma integrable_exp_unused_of_ae_mem_Icc {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A) (c q : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (c * ssqUnused q p.1 p.2)) (μa.prod μs) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ Real.exp (c * ssqUnused q p.1 p.2)) := by
    have := measurable_ssqUnused_prod q; fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (|c| * max (A - q) 0)) ?_
  filter_upwards [ae_prod_mem_Icc ha hs] with p ⟨hp1, hp2⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hu_le : ssqUnused q p.1 p.2 ≤ max (A - q) 0 := by
    rw [ssqUnused_def]
    exact max_le ((by linarith [hp1.1, hp2.2] : -(q + p.1 - p.2) ≤ A - q).trans
      (le_max_left _ _)) (le_max_right _ _)
  calc c * ssqUnused q p.1 p.2 ≤ |c * ssqUnused q p.1 p.2| := le_abs_self _
    _ = |c| * ssqUnused q p.1 p.2 := by
        rw [abs_mul, abs_of_nonneg (ssqUnused_nonneg q p.1 p.2)]
    _ ≤ |c| * max (A - q) 0 := mul_le_mul_of_nonneg_left hu_le (abs_nonneg c)

private lemma measurable_ssqBetaKernel (μa μs : Measure ℝ) [IsProbabilityMeasure μa]
    [IsProbabilityMeasure μs] (ε θ : ℝ) :
    Measurable (ssqBetaKernel μa μs ε θ) := by
  have hg : Measurable (fun x : ℝ × (ℝ × ℝ) ↦ Real.exp (-θ * ε * ssqUnused x.1 x.2.1 x.2.2)) := by
    have := measurable_ssqUnused_uncurry; fun_prop
  have hint : Measurable (fun q : ℝ ↦
      ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.sub hint

private lemma integrable_integral_exp_unused_of_invariant {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    (ε θ : ℝ) :
    Integrable (fun q : ℝ ↦ ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) π := by
  have hA := nonneg_of_ae_mem_Icc ha
  have hmeas : Measurable (fun q : ℝ ↦
      ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) := by
    have hg : Measurable (fun x : ℝ × (ℝ × ℝ) ↦
        Real.exp (-θ * ε * ssqUnused x.1 x.2.1 x.2.2)) := by
      have := measurable_ssqUnused_uncurry; fun_prop
    exact hg.stronglyMeasurable.integral_prod_right'.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (|θ * ε| * A)) ?_
  filter_upwards [ae_nonneg_of_invariant_ssqLindleyKernel hπ] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  calc ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)
      ≤ ∫ _p, Real.exp (|θ * ε| * A) ∂(μa.prod μs) := by
        refine integral_mono_ae (integrable_exp_unused_of_ae_mem_Icc ha hs (-θ * ε) q)
          (integrable_const _) ?_
        filter_upwards [ae_prod_mem_Icc ha hs] with p ⟨hp1, hp2⟩
        rw [Real.exp_le_exp]
        calc -θ * ε * ssqUnused q p.1 p.2
            ≤ |-θ * ε * ssqUnused q p.1 p.2| := le_abs_self _
          _ = |θ * ε| * ssqUnused q p.1 p.2 := by
              rw [show -θ * ε = -(θ * ε) by ring, abs_mul, abs_neg,
                abs_of_nonneg (ssqUnused_nonneg q p.1 p.2)]
          _ ≤ |θ * ε| * A :=
              mul_le_mul_of_nonneg_left (ssqUnused_le_bound hq hp1.1 hA hp2.2) (abs_nonneg _)
    _ = Real.exp (|θ * ε| * A) := by simp

private lemma integrable_integral_unused_of_invariant {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π) :
    Integrable (fun q : ℝ ↦ ∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs)) π := by
  have hA := nonneg_of_ae_mem_Icc ha
  have hmeas : Measurable (fun q : ℝ ↦ ∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs)) :=
    measurable_ssqUnused_uncurry.stronglyMeasurable.integral_prod_right'.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable A ?_
  filter_upwards [ae_nonneg_of_invariant_ssqLindleyKernel hπ] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun p ↦ ssqUnused_nonneg q p.1 p.2)]
  calc ∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs)
      ≤ ∫ _p, A ∂(μa.prod μs) := by
        refine integral_mono_ae (integrable_unused_of_ae_mem_Icc ha hs q) (integrable_const A) ?_
        filter_upwards [ae_prod_mem_Icc ha hs] with p ⟨hp1, hp2⟩
        exact ssqUnused_le_bound hq hp1.1 hA hp2.2
    _ = A := by simp

/-- **One-step exponential expectation identity for `ssqLindleyKernel`.** For bounded arrivals and
services in `[0, A]`,
`∫ y, exp (θ * ε * y) ∂(ssqLindleyKernel μa μs q) =
  (1 - ssqGamma μa μs ε θ) * exp (θ * ε * q) + ssqBetaKernel μa μs ε θ q`. -/
theorem integral_exp_ssqLindleyKernel {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (ε θ q : ℝ) :
    ∫ y, Real.exp (θ * ε * y) ∂(ssqLindleyKernel μa μs q) =
      (1 - ssqGamma μa μs ε θ) * Real.exp (θ * ε * q) + ssqBetaKernel μa μs ε θ q := by
  have hint_diff := integrable_exp_diff_of_ae_mem_Icc ha hs (ε * θ)
  have hint_u := integrable_exp_unused_of_ae_mem_Icc ha hs (-θ * ε) q
  have hpt (p : ℝ × ℝ) : Real.exp (θ * ε * ssqNext q p.1 p.2) =
      Real.exp (θ * ε * q) * Real.exp (ε * θ * (p.1 - p.2)) +
        (1 - Real.exp (-θ * ε * ssqUnused q p.1 p.2)) := by
    have hexp := exp_ssqNext_sub_ssqUnused (θ * ε) q p.1 p.2
    rw [ssqNext_sub_ssqUnused] at hexp
    have hsplit : θ * ε * (q + p.1 - p.2) = θ * ε * q + ε * θ * (p.1 - p.2) := by ring
    rw [hsplit, Real.exp_add] at hexp
    have hneg : -(θ * ε) * ssqUnused q p.1 p.2 = -θ * ε * ssqUnused q p.1 p.2 := by ring
    rw [hneg] at hexp
    linarith
  rw [integral_ssqLindleyKernel μa μs q (by fun_prop)]
  simp_rw [hpt]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (θ * ε * q) * Real.exp (ε * θ * (p.1 - p.2))) (μa.prod μs) :=
    hint_diff.const_mul (Real.exp (θ * ε * q))
  have hint2 : Integrable (fun p : ℝ × ℝ ↦
      1 - Real.exp (-θ * ε * ssqUnused q p.1 p.2)) (μa.prod μs) :=
    (integrable_const 1).sub hint_u
  rw [integral_add hint1 hint2, integral_const_mul, integral_sub (integrable_const 1) hint_u]
  have hp1 : (μa.prod μs).real Set.univ = 1 := by simp
  rw [integral_const, hp1, smul_eq_mul, one_mul, ssqGamma_def, ssqBetaKernel_def]
  ring

/-- One-step exponential drift identity for `ssqLindleyKernel`:
`(∫ y, exp (θ * ε * y) ∂(κ q)) - exp (θ * ε * q) = -γ_ε(θ) * exp (θ * ε * q) + β_ε(q; θ)`. -/
theorem drift_exp_ssqLindleyKernel {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (ε θ q : ℝ) :
    (∫ y, Real.exp (θ * ε * y) ∂(ssqLindleyKernel μa μs q)) - Real.exp (θ * ε * q) =
      -ssqGamma μa μs ε θ * Real.exp (θ * ε * q) + ssqBetaKernel μa μs ε θ q := by
  rw [integral_exp_ssqLindleyKernel ha hs ε θ q]
  ring

private lemma pow_succ_comp_ssq (κ : Kernel ℝ ℝ) (ν : Measure ℝ) (t : ℕ) :
    ((κ ^ (t + 1) : Kernel ℝ ℝ) ∘ₘ ν) = κ ∘ₘ ((κ ^ t : Kernel ℝ ℝ) ∘ₘ ν) := by
  rw [Nat.add_comm t 1, Kernel.pow_add, pow_one, Measure.comp_assoc]

/-- **Finite-time exponential integrability (`Condition C1`).** If `exp (θ * ε * q)` is integrable
under the initial probability measure `ν₀` and `μa, μs` are supported in `[0, A]`, then
`exp (θ * ε * q)` is integrable under `((ssqLindleyKernel μa μs) ^ t) ∘ₘ ν₀` for every `t : ℕ`. -/
theorem integrable_exp_ssqLindleyKernel_pow_comp {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] {ε θ : ℝ}
    (hν₀ : Integrable (fun q ↦ Real.exp (θ * ε * q)) ν₀) (t : ℕ) :
    Integrable (fun q ↦ Real.exp (θ * ε * q))
      (((ssqLindleyKernel μa μs) ^ t : Kernel ℝ ℝ) ∘ₘ ν₀) := by
  let κ := ssqLindleyKernel μa μs
  have hmeas_exp : Measurable (fun q : ℝ ↦ Real.exp (θ * ε * q)) := by fun_prop
  induction t with
  | zero =>
    rwa [pow_zero, Kernel.one_def, Measure.id_comp]
  | succ t ih =>
    let μt : Measure ℝ := (κ ^ t : Kernel ℝ ℝ) ∘ₘ ν₀
    rw [pow_succ_comp_ssq]
    rcases le_or_gt (θ * ε) 0 with hα | hα
    · have hae_nn : ∀ᵐ y ∂(κ ∘ₘ μt), 0 ≤ y := by
        rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 by ext y; simp]
        rw [Measure.bind_apply measurableSet_Iio κ.aemeasurable]
        simp [κ]
      refine Integrable.of_bound hmeas_exp.aestronglyMeasurable 1 ?_
      filter_upwards [hae_nn] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hα hy)
    · refine ⟨hmeas_exp.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def,
        Measure.lintegral_bind κ.measurable.aemeasurable hmeas_exp.eNorm.aemeasurable]
      have hstep (q : ℝ) : ∫⁻ y, ‖Real.exp (θ * ε * y)‖ₑ ∂(κ q) ≤
          ENNReal.ofReal (Real.exp (θ * ε * A)) * ‖Real.exp (θ * ε * q)‖ₑ + 1 := by
        rw [lintegral_ssqLindleyKernel μa μs q hmeas_exp.eNorm]
        have hae_le : ∀ᵐ p ∂(μa.prod μs), ‖Real.exp (θ * ε * ssqNext q p.1 p.2)‖ₑ ≤
            ENNReal.ofReal (Real.exp (θ * ε * A)) * ‖Real.exp (θ * ε * q)‖ₑ + 1 := by
          filter_upwards [ae_prod_mem_Icc ha hs] with p ⟨hp1, hp2⟩
          have hnext_le : ssqNext q p.1 p.2 ≤ max (q + A) 0 := by
            rw [ssqNext_def]
            exact max_le_max_right 0 (by linarith [hp1.2, hp2.1])
          have hexp_le : Real.exp (θ * ε * ssqNext q p.1 p.2) ≤
              Real.exp (θ * ε * A) * Real.exp (θ * ε * q) + 1 := by
            rcases le_total (q + A) 0 with hqA | hqA
            · have h0 : ssqNext q p.1 p.2 ≤ 0 := hnext_le.trans_eq (max_eq_right hqA)
              have h1 : Real.exp (θ * ε * ssqNext q p.1 p.2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le h0)
              linarith [mul_pos (Real.exp_pos (θ * ε * A)) (Real.exp_pos (θ * ε * q))]
            · calc Real.exp (θ * ε * ssqNext q p.1 p.2)
                  ≤ Real.exp (θ * ε * (q + A)) := by
                    rw [Real.exp_le_exp]
                    exact mul_le_mul_of_nonneg_left
                      (hnext_le.trans_eq (max_eq_left hqA)) hα.le
                _ = Real.exp (θ * ε * A) * Real.exp (θ * ε * q) := by
                    rw [← Real.exp_add]; ring_nf
                _ ≤ Real.exp (θ * ε * A) * Real.exp (θ * ε * q) + 1 := by linarith
          rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
            Real.eNorm_eq_ofReal (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) zero_le_one]
          exact ENNReal.ofReal_le_ofReal hexp_le
        calc ∫⁻ p, ‖Real.exp (θ * ε * ssqNext q p.1 p.2)‖ₑ ∂(μa.prod μs)
            ≤ ∫⁻ _p, (ENNReal.ofReal (Real.exp (θ * ε * A)) *
                ‖Real.exp (θ * ε * q)‖ₑ + 1) ∂(μa.prod μs) := lintegral_mono_ae hae_le
          _ = ENNReal.ofReal (Real.exp (θ * ε * A)) * ‖Real.exp (θ * ε * q)‖ₑ + 1 := by simp
      calc ∫⁻ q, ∫⁻ y, ‖Real.exp (θ * ε * y)‖ₑ ∂(κ q) ∂μt
          ≤ ∫⁻ q, (ENNReal.ofReal (Real.exp (θ * ε * A)) * ‖Real.exp (θ * ε * q)‖ₑ + 1) ∂μt :=
            lintegral_mono hstep
        _ = ENNReal.ofReal (Real.exp (θ * ε * A)) *
              (∫⁻ q, ‖Real.exp (θ * ε * q)‖ₑ ∂μt) + ∫⁻ _q, (1 : ℝ≥0∞) ∂μt := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul _ hmeas_exp.eNorm]
        _ < ∞ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ih.hasFiniteIntegral, by simp⟩

/-- **Finite-time MGF geometric recursion (kernel-power form).** Iterating the one-step Lindley MGF
identity over `t + 1` steps yields the exact geometric drift recursion on
`((ssqLindleyKernel μa μs) ^ (t + 1)) ∘ₘ ν₀`. -/
theorem ssq_mgf_recursive_kernel {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] {ε θ : ℝ}
    (hν₀ : Integrable (fun q ↦ Real.exp (θ * ε * q)) ν₀) (t : ℕ) :
    ∫ q, Real.exp (θ * ε * q) ∂(((ssqLindleyKernel μa μs) ^ (t + 1) : Kernel ℝ ℝ) ∘ₘ ν₀) =
      (1 - ssqGamma μa μs ε θ) ^ (t + 1) * (∫ q, Real.exp (θ * ε * q) ∂ν₀) +
        ∑ i ∈ Finset.range (t + 1),
          (1 - ssqGamma μa μs ε θ) ^ i *
            ∫ q, ssqBetaKernel μa μs ε θ q
              ∂(((ssqLindleyKernel μa μs) ^ (t - i) : Kernel ℝ ℝ) ∘ₘ ν₀) :=
  integral_pow_succ_comp_eq_geom_sum_of_drift (ssqLindleyKernel μa μs) ν₀
    (integrable_exp_ssqLindleyKernel_pow_comp ha hs ν₀ hν₀)
    (drift_exp_ssqLindleyKernel ha hs ε θ) t

/-- Law of the sample-path queue length `ssqQueue q₀ a s t` at step `t`: if `q₀` has law `ν₀` and
at each step `k < t` the pair `(a k, s k)` has law `μa.prod μs` independent of `ssqQueue q₀ a s k`,
then `ssqQueue q₀ a s t` has law `((ssqLindleyKernel μa μs) ^ t) ∘ₘ ν₀`. -/
theorem hasLaw_ssqQueue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μa μs ν₀ : Measure ℝ} [IsProbabilityMeasure μa] [IsProbabilityMeasure μs]
    {q₀ : Ω → ℝ} {a s : ℕ → Ω → ℝ} (hq₀ : HasLaw q₀ ν₀ P) :
    ∀ t : ℕ,
      (∀ k < t, HasLaw (fun ω ↦ (a k ω, s k ω)) (μa.prod μs) P) →
      (∀ k < t, IndepFun (ssqQueue q₀ a s k) (fun ω ↦ (a k ω, s k ω)) P) →
      HasLaw (ssqQueue q₀ a s t) (((ssqLindleyKernel μa μs) ^ t : Kernel ℝ ℝ) ∘ₘ ν₀) P
  | 0, _, _ => by
    simpa [pow_zero, Kernel.one_def] using hq₀
  | t + 1, hlaw, hindep => by
    have ih := hasLaw_ssqQueue hq₀ t (fun k hk ↦ hlaw k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hindep k (Nat.lt_succ_of_lt hk))
    let μt : Measure ℝ := ((ssqLindleyKernel μa μs) ^ t : Kernel ℝ ℝ) ∘ₘ ν₀
    have hprod : HasLaw (fun ω ↦ (ssqQueue q₀ a s t ω, (a t ω, s t ω)))
        (μt.prod (μa.prod μs)) P :=
      (hindep t (Nat.lt_succ_self t)).hasLaw_prod ih (hlaw t (Nat.lt_succ_self t))
    have hmap : (μt.prod (μa.prod μs)).map (fun x : ℝ × (ℝ × ℝ) ↦ ssqNext x.1 x.2.1 x.2.2) =
        ((ssqLindleyKernel μa μs) ^ (t + 1) : Kernel ℝ ℝ) ∘ₘ ν₀ := by
      have : IsProbabilityMeasure ν₀ := hq₀.isProbabilityMeasure_iff.mp ‹_›
      rw [pow_succ_comp_ssq]
      ext E hE
      rw [Measure.map_apply measurable_ssqNext_uncurry hE,
        Measure.bind_apply hE (ssqLindleyKernel μa μs).aemeasurable,
        Measure.prod_apply (measurable_ssqNext_uncurry hE)]
      refine lintegral_congr fun q ↦ ?_
      rw [ssqLindleyKernel_apply, Measure.map_apply (measurable_ssqNext_prod q) hE]
      rfl
    refine ⟨measurable_ssqNext_uncurry.comp_aemeasurable hprod.aemeasurable, ?_⟩
    change P.map ((fun x : ℝ × (ℝ × ℝ) ↦ ssqNext x.1 x.2.1 x.2.2) ∘
      (fun ω ↦ (ssqQueue q₀ a s t ω, (a t ω, s t ω)))) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_ssqNext_uncurry.aemeasurable
      hprod.aemeasurable, hprod.map_eq, hmap]

/-- **Finite-time MGF geometric recursion on sample paths.**
For a sample-path SSQ `ssqQueue q₀ a s` on `(Ω, P)` with bounded arrivals and services in `[0, A]`
and independent step increments `(a k, s k) ~ μa.prod μs`,
`𝔼[exp (θ * ε * q(t + 1))] = (1 - γ_ε(θ)) ^ (t + 1) * 𝔼[exp (θ * ε * q(0))] +
  ∑_{i = 0}^t (1 - γ_ε(θ)) ^ i * 𝔼[1 - exp (-θ * ε * u(t - i))]`. -/
theorem ssq_mgf_recursive_queue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    {q₀ : Ω → ℝ} {a s : ℕ → Ω → ℝ} (hq₀_meas : AEMeasurable q₀ P) {ε θ : ℝ}
    (hq₀_int : Integrable (fun ω ↦ Real.exp (θ * ε * q₀ ω)) P) {t : ℕ}
    (hlaw : ∀ k ≤ t, HasLaw (fun ω ↦ (a k ω, s k ω)) (μa.prod μs) P)
    (hindep : ∀ k ≤ t, IndepFun (ssqQueue q₀ a s k) (fun ω ↦ (a k ω, s k ω)) P) :
    ∫ ω, Real.exp (θ * ε * ssqQueue q₀ a s (t + 1) ω) ∂P =
      (1 - ssqGamma μa μs ε θ) ^ (t + 1) * (∫ ω, Real.exp (θ * ε * q₀ ω) ∂P) +
        ∑ i ∈ Finset.range (t + 1),
          (1 - ssqGamma μa μs ε θ) ^ i *
            ∫ ω, (1 - Real.exp (-θ * ε * ssqUnusedSeq q₀ a s (t - i) ω)) ∂P := by
  let ν₀ : Measure ℝ := P.map q₀
  have hq₀_law : HasLaw q₀ ν₀ P := hasLaw_map hq₀_meas
  have : IsProbabilityMeasure ν₀ := hq₀_law.isProbabilityMeasure_iff.mp ‹_›
  have hmeas_exp : Measurable (fun q : ℝ ↦ Real.exp (θ * ε * q)) := by fun_prop
  have hν₀_int : Integrable (fun q ↦ Real.exp (θ * ε * q)) ν₀ :=
    (integrable_map_measure hmeas_exp.aestronglyMeasurable hq₀_meas).mpr hq₀_int
  have hqt1_law : HasLaw (ssqQueue q₀ a s (t + 1))
      (((ssqLindleyKernel μa μs) ^ (t + 1) : Kernel ℝ ℝ) ∘ₘ ν₀) P :=
    hasLaw_ssqQueue hq₀_law (t + 1) (fun k hk ↦ hlaw k (Nat.lt_succ_iff.mp hk))
      (fun k hk ↦ hindep k (Nat.lt_succ_iff.mp hk))
  have hlhs : ∫ ω, Real.exp (θ * ε * ssqQueue q₀ a s (t + 1) ω) ∂P =
      ∫ q, Real.exp (θ * ε * q) ∂(((ssqLindleyKernel μa μs) ^ (t + 1) : Kernel ℝ ℝ) ∘ₘ ν₀) :=
    hqt1_law.integral_comp hmeas_exp.aestronglyMeasurable
  have h0_eq : ∫ ω, Real.exp (θ * ε * q₀ ω) ∂P = ∫ q, Real.exp (θ * ε * q) ∂ν₀ :=
    hq₀_law.integral_comp hmeas_exp.aestronglyMeasurable
  rw [hlhs, h0_eq, ssq_mgf_recursive_kernel ha hs ν₀ hν₀_int t]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hti : t - i ≤ t := Nat.sub_le t i
  let μk : Measure ℝ := ((ssqLindleyKernel μa μs) ^ (t - i) : Kernel ℝ ℝ) ∘ₘ ν₀
  have hqk_law : HasLaw (ssqQueue q₀ a s (t - i)) μk P :=
    hasLaw_ssqQueue hq₀_law (t - i) (fun j hj ↦ hlaw j (hj.le.trans hti))
      (fun j hj ↦ hindep j (hj.le.trans hti))
  have hprod_k : HasLaw (fun ω ↦ (ssqQueue q₀ a s (t - i) ω, (a (t - i) ω, s (t - i) ω)))
      (μk.prod (μa.prod μs)) P :=
    (hindep (t - i) hti).hasLaw_prod hqk_law (hlaw (t - i) hti)
  let φ : ℝ × (ℝ × ℝ) → ℝ := fun x ↦ 1 - Real.exp (-θ * ε * ssqUnused x.1 x.2.1 x.2.2)
  have hφ_meas : Measurable φ := by
    have := measurable_ssqUnused_uncurry; fun_prop
  have hφ_int : Integrable φ (μk.prod (μa.prod μs)) := by
    rcases le_or_gt (θ * ε) 0 with hα | hα
    · have hae_ab : ∀ᵐ x ∂(μk.prod (μa.prod μs)),
          ‖φ x‖ ≤ Real.exp (-θ * ε * A) * Real.exp (θ * ε * x.1) + 2 := by
        have hae_p : ∀ᵐ x ∂(μk.prod (μa.prod μs)),
            x.2.1 ∈ Set.Icc 0 A ∧ x.2.2 ∈ Set.Icc 0 A :=
          (Measure.quasiMeasurePreserving_snd (μ := μk) (ν := μa.prod μs)).ae
            (ae_prod_mem_Icc ha hs)
        filter_upwards [hae_p] with x ⟨hx1, hx2⟩
        have hu_le : ssqUnused x.1 x.2.1 x.2.2 ≤ max (A - x.1) 0 := by
          rw [ssqUnused_def]
          exact max_le ((by linarith [hx1.1, hx2.2] : -(x.1 + x.2.1 - x.2.2) ≤ A - x.1).trans
            (le_max_left _ _)) (le_max_right _ _)
        have hnn : 0 ≤ -θ * ε := by linarith
        have hexp_le : Real.exp (-θ * ε * ssqUnused x.1 x.2.1 x.2.2) ≤
            Real.exp (-θ * ε * A) * Real.exp (θ * ε * x.1) + 1 := by
          rcases le_total (A - x.1) 0 with hAx | hAx
          · have h0 : ssqUnused x.1 x.2.1 x.2.2 ≤ 0 := hu_le.trans_eq (max_eq_right hAx)
            have h1 : Real.exp (-θ * ε * ssqUnused x.1 x.2.1 x.2.2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hnn h0)
            linarith [mul_pos (Real.exp_pos (-θ * ε * A)) (Real.exp_pos (θ * ε * x.1))]
          · calc Real.exp (-θ * ε * ssqUnused x.1 x.2.1 x.2.2)
                ≤ Real.exp (-θ * ε * (A - x.1)) :=
                  Real.exp_le_exp.mpr
                    (mul_le_mul_of_nonneg_left (hu_le.trans_eq (max_eq_left hAx)) hnn)
              _ = Real.exp (-θ * ε * A) * Real.exp (θ * ε * x.1) := by
                  rw [← Real.exp_add]; ring_nf
              _ ≤ Real.exp (-θ * ε * A) * Real.exp (θ * ε * x.1) + 1 := by linarith
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [Real.exp_pos (-θ * ε * ssqUnused x.1 x.2.1 x.2.2)],
          by linarith [Real.exp_pos (-θ * ε * ssqUnused x.1 x.2.1 x.2.2),
            mul_pos (Real.exp_pos (-θ * ε * A)) (Real.exp_pos (θ * ε * x.1))]⟩
      have hdom_int : Integrable (fun x : ℝ × (ℝ × ℝ) ↦
          Real.exp (-θ * ε * A) * Real.exp (θ * ε * x.1) + 2) (μk.prod (μa.prod μs)) :=
        (((integrable_exp_ssqLindleyKernel_pow_comp ha hs ν₀ hν₀_int (t - i)).const_mul
          (Real.exp (-θ * ε * A))).comp_fst (μa.prod μs)).add (integrable_const 2)
      exact hdom_int.mono' hφ_meas.aestronglyMeasurable hae_ab
    · refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hexp_le1 : Real.exp (-θ * ε * ssqUnused x.1 x.2.1 x.2.2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (ssqUnused_nonneg _ _ _))
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [Real.exp_pos (-θ * ε * ssqUnused x.1 x.2.1 x.2.2)],
        by linarith [Real.exp_pos (-θ * ε * ssqUnused x.1 x.2.1 x.2.2)]⟩
  have hcomp_eq : ∫ ω, φ (ssqQueue q₀ a s (t - i) ω, (a (t - i) ω, s (t - i) ω)) ∂P =
      ∫ x, φ x ∂(μk.prod (μa.prod μs)) :=
    hprod_k.integral_comp hφ_meas.aestronglyMeasurable
  symm
  calc ∫ ω, (1 - Real.exp (-θ * ε * ssqUnusedSeq q₀ a s (t - i) ω)) ∂P
      = ∫ x, φ x ∂(μk.prod (μa.prod μs)) := by
        simpa only [ssqUnusedSeq_def, φ] using hcomp_eq
    _ = ∫ q, (∫ p, φ (q, p) ∂(μa.prod μs)) ∂μk := integral_prod φ hφ_int
    _ = ∫ q, ssqBetaKernel μa μs ε θ q ∂μk := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
        dsimp [φ]
        rw [integral_sub (integrable_const 1)
          (integrable_exp_unused_of_ae_mem_Icc ha hs (-θ * ε) q)]
        simp [ssqBetaKernel_def]

/-- **Stationary exponential integrability under positive MGF drift `ssqGamma μa μs ε θ > 0`.**
For any invariant probability measure `π` of `ssqLindleyKernel μa μs` with `μa, μs` supported in
`[0, A]`, `0 < ε`, `0 < θ`, and `0 < ssqGamma μa μs ε θ`, the exponential Lyapunov function
`q ↦ exp (θ * ε * q)` is `π`-integrable. -/
theorem integrable_exp_of_invariant_ssqLindleyKernel {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hγ : 0 < ssqGamma μa μs ε θ) :
    Integrable (fun q ↦ Real.exp (θ * ε * q)) π := by
  have hα : 0 < θ * ε := mul_pos hθ hε
  let V : ℝ → ℝ := fun q ↦ Real.exp (θ * ε * max q 0)
  have hV_meas : Measurable V := by fun_prop
  have hV_pos (q : ℝ) : 0 < V q := Real.exp_pos _
  have hf_meas : Measurable (fun q ↦ ssqGamma μa μs ε θ * V q) := hV_meas.const_mul _
  have hstep (q : ℝ) :
      ENNReal.ofReal (ssqGamma μa μs ε θ * V q) +
        (ssqLindleyKernel μa μs).transitionOp (fun y ↦ ENNReal.ofReal (V y)) q ≤
        ENNReal.ofReal (V q) + ENNReal.ofReal 1 := by
    let q' : ℝ := max q 0
    have hqq' : q ≤ q' := le_max_left q 0
    have hVq' : V q = Real.exp (θ * ε * q') := rfl
    have htrans_le : (ssqLindleyKernel μa μs).transitionOp (fun y ↦ ENNReal.ofReal (V y)) q ≤
        ENNReal.ofReal ((1 - ssqGamma μa μs ε θ) * V q + 1) := by
      rw [Kernel.transitionOp_apply,
        lintegral_ssqLindleyKernel μa μs q (by fun_prop : Measurable fun y ↦ ENNReal.ofReal (V y))]
      have hmono_pt (p : ℝ × ℝ) :
          V (ssqNext q p.1 p.2) ≤ Real.exp (θ * ε * ssqNext q' p.1 p.2) := by
        dsimp [V]
        rw [max_eq_left (ssqNext_nonneg q p.1 p.2), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (ssqNext_mono_left hqq' p.1 p.2) hα.le
      have hint_q' : Integrable (fun p : ℝ × ℝ ↦ Real.exp (θ * ε * ssqNext q' p.1 p.2))
          (μa.prod μs) := by
        have hmeas_q' : Measurable (fun p : ℝ × ℝ ↦ Real.exp (θ * ε * ssqNext q' p.1 p.2)) := by
          have := measurable_ssqNext_prod q'; fun_prop
        refine Integrable.of_bound hmeas_q'.aestronglyMeasurable
          (Real.exp (θ * ε * (q' + max A 0))) ?_
        filter_upwards [ae_prod_mem_Icc ha hs] with p ⟨hp1, hp2⟩
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        refine mul_le_mul_of_nonneg_left ?_ hα.le
        rw [ssqNext_def]
        exact max_le (by linarith [hp1.2, hp2.1, le_max_left A 0])
          (add_nonneg (le_max_right q 0) (le_max_right A 0))
      have hint_eq := integral_exp_ssqLindleyKernel ha hs ε θ q'
      rw [integral_ssqLindleyKernel μa μs q' (by fun_prop)] at hint_eq
      have hβ_le_one : ssqBetaKernel μa μs ε θ q' ≤ 1 := by
        rw [ssqBetaKernel_def]
        linarith [integral_nonneg (μ := μa.prod μs)
          (f := fun p ↦ Real.exp (-θ * ε * ssqUnused q' p.1 p.2)) fun _ ↦ (Real.exp_pos _).le]
      calc ∫⁻ p, ENNReal.ofReal (V (ssqNext q p.1 p.2)) ∂(μa.prod μs)
          ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (θ * ε * ssqNext q' p.1 p.2)) ∂(μa.prod μs) :=
            lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hmono_pt p)
        _ = ENNReal.ofReal (∫ p, Real.exp (θ * ε * ssqNext q' p.1 p.2) ∂(μa.prod μs)) :=
            (ofReal_integral_eq_lintegral_ofReal hint_q'
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
        _ ≤ ENNReal.ofReal ((1 - ssqGamma μa μs ε θ) * V q + 1) := by
            rw [hint_eq, ← hVq']
            exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ENNReal.ofReal (ssqGamma μa μs ε θ * V q) +
          (ssqLindleyKernel μa μs).transitionOp (fun y ↦ ENNReal.ofReal (V y)) q
        ≤ ENNReal.ofReal (ssqGamma μa μs ε θ * V q) +
            ENNReal.ofReal ((1 - ssqGamma μa μs ε θ) * V q + 1) := by gcongr
      _ = ENNReal.ofReal (V q) + ENNReal.ofReal 1 := by
          have h1m_nn : 0 ≤ (1 - ssqGamma μa μs ε θ) * V q + 1 := by
            have h1m : 0 ≤ 1 - ssqGamma μa μs ε θ := by
              rw [ssqGamma_def, sub_sub_cancel]
              exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
            exact add_nonneg (mul_nonneg h1m (hV_pos q).le) zero_le_one
          rw [← ENNReal.ofReal_add (mul_nonneg hγ.le (hV_pos q).le) h1m_nn,
            ← ENNReal.ofReal_add (hV_pos q).le zero_le_one]
          congr 1; ring
  have hfoster := Kernel.lintegral_ofReal_le_of_foster_invariant (ssqLindleyKernel μa μs) hπ
    hf_meas hV_meas hstep
  have hV_fin : ∫⁻ q, ENNReal.ofReal (V q) ∂π < ∞ := by
    have hmul : ENNReal.ofReal (ssqGamma μa μs ε θ) * ∫⁻ q, ENNReal.ofReal (V q) ∂π ≤ 1 := by
      calc ENNReal.ofReal (ssqGamma μa μs ε θ) * ∫⁻ q, ENNReal.ofReal (V q) ∂π
          = ∫⁻ q, ENNReal.ofReal (ssqGamma μa μs ε θ * V q) ∂π := by
            rw [← lintegral_const_mul _ (by fun_prop : Measurable fun q ↦ ENNReal.ofReal (V q))]
            exact lintegral_congr fun q ↦ (ENNReal.ofReal_mul hγ.le).symm
        _ ≤ ∫⁻ _q, ENNReal.ofReal 1 ∂π := hfoster
        _ = 1 := by simp
    have hpos_ofReal : (0 : ℝ≥0∞) < ENNReal.ofReal (ssqGamma μa μs ε θ) :=
      ENNReal.ofReal_pos.mpr hγ
    by_contra htop
    push Not at htop
    rw [top_le_iff.mp htop, ENNReal.mul_top hpos_ofReal.ne'] at hmul
    exact absurd hmul (by simp)
  have hV_int : Integrable V π := by
    refine ⟨hV_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ q, ‖V q‖ₑ ∂π) = ∫⁻ q, ENNReal.ofReal (V q) ∂π :=
      lintegral_congr fun q ↦ Real.eNorm_eq_ofReal (hV_pos q).le
    rwa [heq]
  refine hV_int.congr ?_
  filter_upwards [ae_nonneg_of_invariant_ssqLindleyKernel hπ] with q hq
  dsimp [V]
  rw [max_eq_left hq]

/-- Stationary exponential integrability for `θ ≤ 0` and `0 ≤ ε`: since `0 ≤ q` `π`-almost
everywhere, `exp (θ * ε * q) ≤ 1` `π`-almost everywhere. -/
theorem integrable_exp_of_nonpos_of_invariant_ssqLindleyKernel {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs]
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ≤ 0) :
    Integrable (fun q ↦ Real.exp (θ * ε * q)) π := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_of_invariant_ssqLindleyKernel hπ] with q hq
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hθ hε) hq

/-- **Cleared-denominator Pollaczek–Khinchine steady-state MGF identity.** Valid on all of
`{θ > 0 | 𝔼[exp (θ * ε * (a - s))] < 1} ∪ (-∞, 0]` (including `θ = 0`):
`(1 - 𝔼[exp (ε * θ * (a - s))]) * 𝔼_π[exp (θ * ε * q)] = 1 - 𝔼_π[exp (-θ * ε * u)]`. -/
theorem ssq_mgf_steady_state_mul {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    {ε θ : ℝ} (hε : 0 < ε)
    (hθ : (0 < θ ∧ ∫ p, Real.exp (θ * ε * (p.1 - p.2)) ∂(μa.prod μs) < 1) ∨ θ ≤ 0) :
    ssqGamma μa μs ε θ * (∫ q, Real.exp (θ * ε * q) ∂π) =
      1 - ∫ q, (∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) ∂π := by
  have hg_int : Integrable (fun q ↦ Real.exp (θ * ε * q)) π := by
    rcases hθ with ⟨hθ_pos, hlt⟩ | hθ_le
    · refine integrable_exp_of_invariant_ssqLindleyKernel ha hs hπ hε hθ_pos ?_
      rw [ssqGamma_def]
      have hcomm : (fun p : ℝ × ℝ ↦ Real.exp (ε * θ * (p.1 - p.2))) =
          (fun p : ℝ × ℝ ↦ Real.exp (θ * ε * (p.1 - p.2))) := by
        ext p; ring_nf
      rw [hcomm]; linarith
    · exact integrable_exp_of_nonpos_of_invariant_ssqLindleyKernel hπ hε.le hθ_le
  have hu_int_π := integrable_integral_exp_unused_of_invariant ha hs hπ ε θ
  have hβ_int : Integrable (ssqBetaKernel μa μs ε θ) π := by
    have heq : ssqBetaKernel μa μs ε θ =
        fun q ↦ 1 - ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs) := by
      ext q; exact ssqBetaKernel_def μa μs ε θ q
    rw [heq]; exact (integrable_const 1).sub hu_int_π
  have hzero := Kernel.integral_sub_eq_zero_of_invariant (ssqLindleyKernel μa μs) hπ hg_int
  have hdrift_fn : (fun q : ℝ ↦
      (∫ y, Real.exp (θ * ε * y) ∂(ssqLindleyKernel μa μs q)) - Real.exp (θ * ε * q)) =
      (fun q : ℝ ↦ -ssqGamma μa μs ε θ * Real.exp (θ * ε * q) + ssqBetaKernel μa μs ε θ q) := by
    ext q; exact drift_exp_ssqLindleyKernel ha hs ε θ q
  rw [hdrift_fn, integral_add (hg_int.const_mul _) hβ_int, integral_const_mul] at hzero
  have hβ_eval : ∫ q, ssqBetaKernel μa μs ε θ q ∂π =
      1 - ∫ q, (∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) ∂π := by
    simp_rw [ssqBetaKernel_def]
    rw [integral_sub (integrable_const 1) hu_int_π]
    simp
  linarith

/-- Under negative mean drift `∫ a ∂μa < ∫ s ∂μs` and `0 < ε`, every `θ < 0` satisfies
`ssqGamma μa μs ε θ < 0` (hence `1 - 𝔼[exp (ε * θ * (a - s))] ≠ 0`). -/
theorem ssqGamma_neg_of_neg {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hlt : ∫ a, a ∂μa < ∫ s, s ∂μs) {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 0) :
    ssqGamma μa μs ε θ < 0 := by
  obtain ⟨hdiff_int, hdiff_mean⟩ := integrable_and_integral_sub_prod ha hs
  have hlin_int : Integrable (fun p : ℝ × ℝ ↦ 1 + ε * θ * (p.1 - p.2)) (μa.prod μs) :=
    (integrable_const 1).add (hdiff_int.const_mul (ε * θ))
  have hexp_int := integrable_exp_diff_of_ae_mem_Icc ha hs (ε * θ)
  have hle : ∫ p, (1 + ε * θ * (p.1 - p.2)) ∂(μa.prod μs) ≤
      ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs) :=
    integral_mono hlin_int hexp_int fun p ↦ by
      linarith [Real.add_one_le_exp (ε * θ * (p.1 - p.2))]
  rw [integral_add (integrable_const 1) (hdiff_int.const_mul (ε * θ)),
    integral_const_mul, hdiff_mean] at hle
  have hp1 : ∫ _p : ℝ × ℝ, (1 : ℝ) ∂(μa.prod μs) = 1 := by simp
  rw [hp1] at hle
  have hpos : 0 < ε * θ * ((∫ a, a ∂μa) - ∫ s, s ∂μs) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hε hθ) (sub_neg.mpr hlt)
  rw [ssqGamma_def]
  linarith

/-- **Pollaczek–Khinchine steady-state MGF closed form.**
Under negative mean drift `∫ a ∂μa < ∫ s ∂μs`, bounded arrivals and services in `[0, A]`, and
`0 < ε`, for every `θ` with `(0 < θ ∧ 𝔼[exp (θ * ε * (a - s))] < 1) ∨ θ < 0`,
`𝔼_π[exp (θ * ε * q)] = (1 - 𝔼_π[exp (-θ * ε * u)]) / (1 - 𝔼[exp (ε * θ * (a - s))])`. -/
theorem ssq_mgf_steady_state {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hlt : ∫ a, a ∂μa < ∫ s, s ∂μs)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    {ε θ : ℝ} (hε : 0 < ε)
    (hθ : (0 < θ ∧ ∫ p, Real.exp (θ * ε * (p.1 - p.2)) ∂(μa.prod μs) < 1) ∨ θ < 0) :
    ∫ q, Real.exp (θ * ε * q) ∂π =
      (1 - ∫ q, (∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) ∂π) /
        (1 - ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs)) := by
  have hθ' : (0 < θ ∧ ∫ p, Real.exp (θ * ε * (p.1 - p.2)) ∂(μa.prod μs) < 1) ∨ θ ≤ 0 :=
    hθ.imp id le_of_lt
  have hmul := ssq_mgf_steady_state_mul ha hs hπ hε hθ'
  have hγ_ne : ssqGamma μa μs ε θ ≠ 0 := by
    rcases hθ with ⟨_, hlt1⟩ | hθ_neg
    · rw [ssqGamma_def]
      have hcomm : (fun p : ℝ × ℝ ↦ Real.exp (ε * θ * (p.1 - p.2))) =
          (fun p : ℝ × ℝ ↦ Real.exp (θ * ε * (p.1 - p.2))) := by
        ext p; ring_nf
      rw [hcomm]; linarith
    · exact (ssqGamma_neg_of_neg ha hs hlt hε hθ_neg).ne
  rw [← ssqGamma_def, eq_div_iff hγ_ne]
  linarith

/-! ### 3. Stationary Queue Integrability and Steady-State Unused-Service Bound -/

/-- **Unconditional stationary queue-length integrability under negative drift.** For any invariant
probability measure `π` of `ssqLindleyKernel μa μs` with `μa, μs` supported in `[0, A]` and
`∫ a ∂μa < ∫ s ∂μs`, the queue length `id : ℝ → ℝ` is `π`-integrable. -/
theorem integrable_id_of_invariant_ssqLindleyKernel {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hlt : ∫ a, a ∂μa < ∫ s, s ∂μs)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π) :
    Integrable id π := by
  let δ : ℝ := (∫ s, s ∂μs) - ∫ a, a ∂μa
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨hdiff_int, hdiff_mean⟩ := integrable_and_integral_sub_prod ha hs
  let V : ℝ → ℝ := fun q ↦ max q 0 ^ 2
  let f : ℝ → ℝ := fun q ↦ 2 * δ * max q 0
  have hV_meas : Measurable V := by fun_prop
  have hf_meas : Measurable f := by fun_prop
  have hstep (q : ℝ) :
      ENNReal.ofReal (f q) +
        (ssqLindleyKernel μa μs).transitionOp (fun y ↦ ENNReal.ofReal (V y)) q ≤
        ENNReal.ofReal (V q) + ENNReal.ofReal (A ^ 2) := by
    let q' : ℝ := max q 0
    have hq'_nn : 0 ≤ q' := le_max_right q 0
    have hqq' : q ≤ q' := le_max_left q 0
    have hae_quad : ∀ᵐ p ∂(μa.prod μs),
        V (ssqNext q p.1 p.2) ≤ q' ^ 2 + 2 * q' * (p.1 - p.2) + A ^ 2 := by
      filter_upwards [ae_prod_mem_Icc ha hs] with p ⟨hp1, hp2⟩
      dsimp [V]
      rw [max_eq_left (ssqNext_nonneg q p.1 p.2)]
      have hmono : ssqNext q p.1 p.2 ^ 2 ≤ ssqNext q' p.1 p.2 ^ 2 :=
        pow_le_pow_left₀ (ssqNext_nonneg q p.1 p.2) (ssqNext_mono_left hqq' p.1 p.2) 2
      have hsq_max : ssqNext q' p.1 p.2 ^ 2 ≤ (q' + p.1 - p.2) ^ 2 := by
        rw [ssqNext_def]
        rcases le_total (q' + p.1 - p.2) 0 with h | h
        · rw [max_eq_right h, sq, zero_mul]; exact sq_nonneg _
        · rw [max_eq_left h]
      have hdiff_sq : (p.1 - p.2) ^ 2 ≤ A ^ 2 := by
        have habs : |p.1 - p.2| ≤ A :=
          abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
        calc (p.1 - p.2) ^ 2 = |p.1 - p.2| ^ 2 := (sq_abs _).symm
          _ ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ssqNext q p.1 p.2 ^ 2
          ≤ (q' + p.1 - p.2) ^ 2 := hmono.trans hsq_max
        _ = q' ^ 2 + 2 * q' * (p.1 - p.2) + (p.1 - p.2) ^ 2 := by ring
        _ ≤ q' ^ 2 + 2 * q' * (p.1 - p.2) + A ^ 2 := by linarith
    have hd1 : Integrable (fun p : ℝ × ℝ ↦ q' ^ 2 + 2 * q' * (p.1 - p.2)) (μa.prod μs) :=
      (integrable_const (q' ^ 2)).add (hdiff_int.const_mul (2 * q'))
    have hdom_int : Integrable (fun p : ℝ × ℝ ↦ q' ^ 2 + 2 * q' * (p.1 - p.2) + A ^ 2)
        (μa.prod μs) :=
      hd1.add (integrable_const (A ^ 2))
    have hdom_eval : ∫ p, (q' ^ 2 + 2 * q' * (p.1 - p.2) + A ^ 2) ∂(μa.prod μs) =
        V q - f q + A ^ 2 := by
      rw [integral_add hd1 (integrable_const (A ^ 2)),
        integral_add (integrable_const (q' ^ 2)) (hdiff_int.const_mul (2 * q')),
        integral_const_mul, hdiff_mean]
      have hc1 : ∫ _p : ℝ × ℝ, q' ^ 2 ∂(μa.prod μs) = q' ^ 2 := by simp
      have hc2 : ∫ _p : ℝ × ℝ, A ^ 2 ∂(μa.prod μs) = A ^ 2 := by simp
      rw [hc1, hc2]
      dsimp [V, f, q', δ]; ring
    have htrans_le : (ssqLindleyKernel μa μs).transitionOp (fun y ↦ ENNReal.ofReal (V y)) q ≤
        ENNReal.ofReal (V q - f q + A ^ 2) := by
      rw [Kernel.transitionOp_apply,
        lintegral_ssqLindleyKernel μa μs q (by fun_prop : Measurable fun y ↦ ENNReal.ofReal (V y)),
        ← hdom_eval]
      calc ∫⁻ p, ENNReal.ofReal (V (ssqNext q p.1 p.2)) ∂(μa.prod μs)
          ≤ ∫⁻ p, ENNReal.ofReal (q' ^ 2 + 2 * q' * (p.1 - p.2) + A ^ 2) ∂(μa.prod μs) :=
            lintegral_mono_ae (hae_quad.mono fun _ hp ↦ ENNReal.ofReal_le_ofReal hp)
        _ = ENNReal.ofReal (∫ p, (q' ^ 2 + 2 * q' * (p.1 - p.2) + A ^ 2) ∂(μa.prod μs)) :=
            (ofReal_integral_eq_lintegral_ofReal hdom_int
              (hae_quad.mono fun _ hp ↦ (sq_nonneg _).trans hp)).symm
    have hdom_nn : 0 ≤ V q - f q + A ^ 2 := by
      have hint_nn : 0 ≤ ∫ p, (q' ^ 2 + 2 * q' * (p.1 - p.2) + A ^ 2) ∂(μa.prod μs) :=
        integral_nonneg_of_ae (hae_quad.mono fun _ hp ↦ (sq_nonneg _).trans hp)
      linarith [hdom_eval]
    have hf_nn : 0 ≤ f q := mul_nonneg (by positivity) hq'_nn
    calc ENNReal.ofReal (f q) +
          (ssqLindleyKernel μa μs).transitionOp (fun y ↦ ENNReal.ofReal (V y)) q
        ≤ ENNReal.ofReal (f q) + ENNReal.ofReal (V q - f q + A ^ 2) := by gcongr
      _ = ENNReal.ofReal (V q) + ENNReal.ofReal (A ^ 2) := by
          rw [← ENNReal.ofReal_add hf_nn hdom_nn, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
          congr 1; ring
  have hfoster := Kernel.lintegral_ofReal_le_of_foster_invariant (ssqLindleyKernel μa μs) hπ
    hf_meas hV_meas hstep
  have hmax_fin : ∫⁻ q, ENNReal.ofReal (max q 0) ∂π < ∞ := by
    have hmul : ENNReal.ofReal (2 * δ) * ∫⁻ q, ENNReal.ofReal (max q 0) ∂π ≤
        ENNReal.ofReal (A ^ 2) := by
      calc ENNReal.ofReal (2 * δ) * ∫⁻ q, ENNReal.ofReal (max q 0) ∂π
          = ∫⁻ q, ENNReal.ofReal (f q) ∂π := by
            rw [← lintegral_const_mul _
              (by fun_prop : Measurable fun q : ℝ ↦ ENNReal.ofReal (max q 0))]
            exact lintegral_congr fun q ↦ (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ∫⁻ _q, ENNReal.ofReal (A ^ 2) ∂π := hfoster
        _ = ENNReal.ofReal (A ^ 2) := by simp
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * δ) := ENNReal.ofReal_pos.mpr (by positivity)
    by_contra htop
    push Not at htop
    rw [top_le_iff.mp htop, ENNReal.mul_top hpos.ne'] at hmul
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hmul)
  have hmax_int : Integrable (fun q : ℝ ↦ max q 0) π := by
    refine ⟨(measurable_id.max measurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ q, ‖max q 0‖ₑ ∂π) = ∫⁻ q, ENNReal.ofReal (max q 0) ∂π :=
      lintegral_congr fun q ↦ Real.eNorm_eq_ofReal (le_max_right q 0)
    rwa [heq]
  refine hmax_int.congr ?_
  filter_upwards [ae_nonneg_of_invariant_ssqLindleyKernel hπ] with q hq
  exact max_eq_left hq

/-- **Steady-state mean unused service (general drift form).** Equating the stationary drift of `q`
to zero yields `𝔼_π[u] = 𝔼[s] - 𝔼[a]`. -/
theorem ssq_expected_unused_eq_sub {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hlt : ∫ a, a ∂μa < ∫ s, s ∂μs)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π) :
    ∫ q, (∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs)) ∂π = (∫ s, s ∂μs) - ∫ a, a ∂μa := by
  obtain ⟨hdiff_int, hdiff_mean⟩ := integrable_and_integral_sub_prod ha hs
  have hq_int := integrable_id_of_invariant_ssqLindleyKernel ha hs hlt hπ
  have hzero := Kernel.integral_sub_eq_zero_of_invariant (ssqLindleyKernel μa μs) hπ hq_int
  have hpt (q : ℝ) : (∫ y, y ∂(ssqLindleyKernel μa μs q)) - q =
      ((∫ a, a ∂μa) - ∫ s, s ∂μs) + ∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs) := by
    rw [integral_ssqLindleyKernel μa μs q (by fun_prop : Measurable fun y : ℝ ↦ y)]
    simp_rw [ssqNext_eq_add_unused]
    have hqp_int : Integrable (fun p : ℝ × ℝ ↦ q + p.1 - p.2) (μa.prod μs) := by
      simpa [add_sub_assoc] using (integrable_const q).add hdiff_int
    rw [integral_add hqp_int (integrable_unused_of_ae_mem_Icc ha hs q)]
    have hqp_eq : (fun p : ℝ × ℝ ↦ q + p.1 - p.2) = fun p ↦ q + (p.1 - p.2) := by
      ext p; ring
    rw [hqp_eq, integral_add (integrable_const q) hdiff_int, hdiff_mean]
    have hcq : ∫ _p : ℝ × ℝ, q ∂(μa.prod μs) = q := by simp
    rw [hcq]; ring
  have hu_π_int := integrable_integral_unused_of_invariant ha hs hπ
  have hfn : (fun q : ℝ ↦ (∫ y, id y ∂(ssqLindleyKernel μa μs q)) - id q) =
      (fun q : ℝ ↦ ((∫ a, a ∂μa) - ∫ s, s ∂μs) + ∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs)) := by
    ext q; exact hpt q
  rw [hfn, integral_add (integrable_const _) hu_π_int] at hzero
  have hc : ∫ _q : ℝ, ((∫ a, a ∂μa) - ∫ s, s ∂μs) ∂π = (∫ a, a ∂μa) - ∫ s, s ∂μs := by simp
  rw [hc] at hzero
  linarith

/-- **Steady-state mean unused service in heavy-traffic parameterization.** When
`∫ a ∂μa = μ_ε * (1 - ε)` and `∫ s ∂μs = μ_ε` with `0 < ε` and `0 < μ_ε`,
`𝔼_π[u] = ε * μ_ε`. -/
theorem ssq_expected_unused_eq {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε ε : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hε : 0 < ε) (hμ : 0 < μ_ε)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π) :
    ∫ q, (∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs)) ∂π = ε * μ_ε := by
  have hlt : ∫ a, a ∂μa < ∫ s, s ∂μs := by
    rw [hmean_a, hmean_s]; nlinarith
  rw [ssq_expected_unused_eq_sub ha hs hlt hπ, hmean_a, hmean_s]
  ring

/-- **Steady-state unused-service MGF upper bound.** For every `θ : ℝ` under the heavy-traffic SSQ
parameterization `𝔼[a] = μ_ε * (1 - ε)`, `𝔼[s] = μ_ε` (`0 < ε`, `0 < μ_ε`, `a, s ∈ [0, A]` a.s.),
`1 - 𝔼_π[exp (-θ * ε * u)] ≤ ε ^ 2 * θ * μ_ε`. -/
theorem ssq_unused_mgf_term_le {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε ε : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hε : 0 < ε) (hμ : 0 < μ_ε)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    (θ : ℝ) :
    1 - ∫ q, (∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) ∂π ≤
      ε ^ 2 * θ * μ_ε := by
  have hu_mean := ssq_expected_unused_eq ha hs hε hμ hmean_a hmean_s hπ
  have hexp_q_int := integrable_integral_exp_unused_of_invariant ha hs hπ ε θ
  have hu_π_int := integrable_integral_unused_of_invariant ha hs hπ
  have hpt_q (q : ℝ) : 1 - (∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) ≤
      θ * ε * ∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs) := by
    have hu_q := integrable_unused_of_ae_mem_Icc ha hs q
    have hexp_ge : ∫ p, (1 - θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs) ≤
        ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs) :=
      integral_mono ((integrable_const 1).sub (hu_q.const_mul (θ * ε)))
        (integrable_exp_unused_of_ae_mem_Icc ha hs (-θ * ε) q) fun p ↦ by
          linarith [Real.add_one_le_exp (-θ * ε * ssqUnused q p.1 p.2)]
    rw [integral_sub (integrable_const 1) (hu_q.const_mul (θ * ε)), integral_const_mul] at hexp_ge
    have hc1 : ∫ _p : ℝ × ℝ, (1 : ℝ) ∂(μa.prod μs) = 1 := by simp
    linarith
  have hint_le : ∫ q, (1 - ∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) ∂π ≤
      ∫ q, (θ * ε * ∫ p, ssqUnused q p.1 p.2 ∂(μa.prod μs)) ∂π :=
    integral_mono ((integrable_const 1).sub hexp_q_int) (hu_π_int.const_mul (θ * ε)) hpt_q
  rw [integral_sub (integrable_const 1) hexp_q_int, integral_const_mul, hu_mean] at hint_le
  have hc1_π : ∫ _q : ℝ, (1 : ℝ) ∂π = 1 := by simp
  rw [hc1_π] at hint_le
  linarith [show θ * ε * (ε * μ_ε) = ε ^ 2 * θ * μ_ε by ring]

end Papers.arxiv_2306_10187
